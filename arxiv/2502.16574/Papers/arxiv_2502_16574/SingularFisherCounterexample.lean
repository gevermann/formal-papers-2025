module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16574.Asymptotics

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Probability.Independence.InfinitePi

/-!
# Singular-Fisher Full-Regularity Counterexample to Theorem 1 (`"only if"`)

Refutes the literal `"only if \lambda_n \to \infty"` direction of Theorem 1 (`\label{th1}`,
`main.tex:290-292`) of Mouhamed Ndoye and Aba Diop, *"Regularized zero-inflated Bernoulli
regression model"* (`arXiv:2502.16574v1`), under **all** regularity conditions **C1**, **C2**,
**C5**, and strict KL identifiability, with non-zero true parameter $\theta_0 \neq 0$, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_16574.singularFisher_identifiability`
* `Papers.arxiv_2502_16574.consistent_without_minEigenvalue_tendsto_counterexample`

## Source correspondence

* Theorem 1 (`\label{th1}`, `main.tex:290-292`): `singularFisher_identifiability`,
  `consistent_without_minEigenvalue_tendsto_counterexample`.

See `Papers/arxiv_2502_16574/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full discussion of this refutation.
-/

public section

namespace Papers.arxiv_2502_16574

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology InnerProductSpace

/-! ## Real-Analytic Identifiability on the Singular-Fisher Covariate Curve -/

private lemma eq_zero_of_hasDerivAt_eqOn_Ioo {g g' : ℝ → ℝ}
    (hg : ∀ u ∈ Ioo (0 : ℝ) 1, g u = 0)
    (hd : ∀ u, HasDerivAt g (g' u) u) :
    ∀ u ∈ Ioo (0 : ℝ) 1, g' u = 0 := fun u hu ↦ by
  have hev : g =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hg
  exact (hd u).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)

private lemma analyticAt_real_exp (t : ℝ) : AnalyticAt ℝ Real.exp t := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.analyticAt_exp_of_mem_ball t
    ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _)

private lemma analyticAt_sigmoid (t : ℝ) : AnalyticAt ℝ Real.sigmoid t := by
  have heq : Real.sigmoid = fun s : ℝ ↦ (1 + Real.exp (-s))⁻¹ := by
    funext s; rw [Real.sigmoid_def]
  rw [heq]
  have hden : AnalyticAt ℝ (fun s : ℝ ↦ 1 + Real.exp (-s)) t :=
    analyticAt_const.add ((analyticAt_real_exp (-t)).comp analyticAt_id.neg)
  have hne : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  exact hden.inv hne

private lemma tendsto_sigmoid_atBot : Tendsto Real.sigmoid atBot (𝓝 0) := by
  have hfun : Real.sigmoid = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := by
    funext t; rw [Real.sigmoid_def]
  rw [hfun]
  have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  exact tendsto_inv_atTop_zero.comp h1

private lemma tendsto_sigmoid_atTop : Tendsto Real.sigmoid atTop (𝓝 1) := by
  have hfun : Real.sigmoid = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := by
    funext t; rw [Real.sigmoid_def]
  rw [hfun]
  have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  simpa using h1.inv₀ (by norm_num)

private lemma tendsto_affine_atBot_atTop {a b : ℝ} (hb : b < 0) :
    Tendsto (fun t : ℝ ↦ a + b * t) atBot atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [eventually_le_atBot ((M - a) / b)] with t ht
  have h1 : (M - a) / b * b ≤ t * b := by
    nlinarith
  have h2 : (M - a) / b * b = M - a := div_mul_cancel₀ _ hb.ne
  linarith

private lemma tendsto_affine_atBot_atBot {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ a + b * t) atBot atBot := by
  rw [tendsto_atBot]
  intro M
  filter_upwards [eventually_le_atBot ((M - a) / b)] with t ht
  have h1 : t * b ≤ (M - a) / b * b := by
    nlinarith
  have h2 : (M - a) / b * b = M - a := div_mul_cancel₀ _ hb.ne'
  linarith

private lemma tendsto_affine_atTop_atBot {a b : ℝ} (hb : b < 0) :
    Tendsto (fun t : ℝ ↦ a + b * t) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  filter_upwards [eventually_ge_atTop ((M - a) / b)] with t ht
  have h1 : t * b ≤ (M - a) / b * b := by
    nlinarith
  have h2 : (M - a) / b * b = M - a := div_mul_cancel₀ _ hb.ne
  linarith

private lemma tendsto_affine_atTop_atTop {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ a + b * t) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop ((M - a) / b)] with t ht
  have h1 : (M - a) / b * b ≤ t * b := by
    nlinarith
  have h2 : (M - a) / b * b = M - a := div_mul_cancel₀ _ hb.ne'
  linarith

private lemma sigmoid_mul_exp_eq_zero_implies {c k : ℝ}
    (hf : ∀ u ∈ Ioo (0 : ℝ) 1, (1 + c * u) * Real.exp (k * u) - (1 - c * u) = 0) :
    c = 0 ∧ k = 0 := by
  let f : ℝ → ℝ := fun u ↦ (1 + c * u) * Real.exp (k * u) - (1 - c * u)
  let f₁ : ℝ → ℝ := fun u ↦ (c + k * (1 + c * u)) * Real.exp (k * u) + c
  let f₂ : ℝ → ℝ := fun u ↦ k * (2 * c + k * (1 + c * u)) * Real.exp (k * u)
  let f₃ : ℝ → ℝ := fun u ↦ k ^ 2 * (3 * c + k * (1 + c * u)) * Real.exp (k * u)
  have hd_exp : ∀ u : ℝ, HasDerivAt (fun s ↦ Real.exp (k * s)) (k * Real.exp (k * u)) u :=
    fun u ↦ by
      have h : HasDerivAt (fun s ↦ k * s) k u := by
        simpa [mul_one] using (hasDerivAt_id u).const_mul k
      simpa [mul_comm] using h.exp
  have hd_lin : ∀ u : ℝ, HasDerivAt (fun s ↦ 1 + c * s) c u := fun u ↦ by
    simpa [mul_one] using ((hasDerivAt_id u).const_mul c).const_add 1
  have hd1 : ∀ u : ℝ, HasDerivAt f (f₁ u) u := fun u ↦ by
    have hlin2 : HasDerivAt (fun s ↦ 1 - c * s) (-c) u := by
      simpa [mul_one] using ((hasDerivAt_id u).const_mul c).const_sub 1
    have hsub := ((hd_lin u).mul (hd_exp u)).sub hlin2
    convert hsub using 1
    dsimp [f₁]; ring
  have hd2 : ∀ u : ℝ, HasDerivAt f₁ (f₂ u) u := fun u ↦ by
    have hlin : HasDerivAt (fun s ↦ c + k * (1 + c * s)) (k * c) u :=
      ((hd_lin u).const_mul k).const_add c
    have h := (hlin.mul (hd_exp u)).add_const c
    convert h using 1
    dsimp [f₂]; ring
  have hd3 : ∀ u : ℝ, HasDerivAt f₂ (f₃ u) u := fun u ↦ by
    have hlin : HasDerivAt (fun s ↦ k * (2 * c + k * (1 + c * s))) (k ^ 2 * c) u := by
      have h2 := (((hd_lin u).const_mul k).const_add (2 * c)).const_mul k
      convert h2 using 1; ring
    have h := hlin.mul (hd_exp u)
    convert h using 1
    dsimp [f₃]; ring
  have h1 : ∀ u ∈ Ioo (0 : ℝ) 1, f₁ u = 0 := eq_zero_of_hasDerivAt_eqOn_Ioo hf hd1
  have h2 : ∀ u ∈ Ioo (0 : ℝ) 1, f₂ u = 0 := eq_zero_of_hasDerivAt_eqOn_Ioo h1 hd2
  have h3 : ∀ u ∈ Ioo (0 : ℝ) 1, f₃ u = 0 := eq_zero_of_hasDerivAt_eqOn_Ioo h2 hd3
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hk0 : k = 0 := by
    by_contra hk
    have hf2 := h2 (1 / 2) hhalf
    have hf3 := h3 (1 / 2) hhalf
    dsimp [f₂, f₃] at hf2 hf3
    have hexp : Real.exp (k * (1 / 2)) ≠ 0 := (Real.exp_pos _).ne'
    have heq2 : 2 * c + k * (1 + c * (1 / 2)) = 0 := by
      have h := (mul_eq_zero.mp hf2).resolve_right hexp
      exact (mul_eq_zero.mp h).resolve_left hk
    have heq3 : 3 * c + k * (1 + c * (1 / 2)) = 0 := by
      have h := (mul_eq_zero.mp hf3).resolve_right hexp
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hk)
    have hc0 : c = 0 := by linarith
    rw [hc0] at heq2
    norm_num at heq2
    exact hk heq2
  have hc0 : c = 0 := by
    have hf0 := hf (1 / 2) hhalf
    rw [hk0, zero_mul, Real.exp_zero, mul_one] at hf0
    linarith
  exact ⟨hc0, hk0⟩

/-- Strict identifiability on the curved singular-Fisher covariate trajectory
$x(t) = (1, 2\sigma(t))$, $z(t) = (1, t)$ for $t \in [-1, 1]$ at
$\theta_0 = (\beta_0, \gamma_0) = ((0, 0), (0, 1))$: any parameter
$\theta \in \mathrm{ParamSpace}\ 2\ 2$ inducing the same conditional event probability on
$[-1, 1]$ must equal $\theta_0$. -/
theorem singularFisher_identifiability {θ : ParamSpace 2 2}
    (heq : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ziberEventProb θ ![1, 2 * Real.sigmoid t] ![1, t] =
        ziberEventProb (mkParam ![0, 0] ![0, 1]) ![1, 2 * Real.sigmoid t] ![1, t]) :
    θ = mkParam ![0, 0] ![0, 1] := by
  let β₁ : ℝ := paramBeta θ 0
  let β₂ : ℝ := paramBeta θ 1
  let γ₁ : ℝ := paramGamma θ 0
  let γ₂ : ℝ := paramGamma θ 1
  have hIcc : ∀ t ∈ Icc (-1 : ℝ) 1,
      2 * (1 + Real.exp t) =
        (1 + Real.exp (γ₁ + γ₂ * t)) *
          (1 + Real.exp (-β₁ - 2 * β₂ * Real.sigmoid t)) := fun t ht ↦ by
    have hprob := heq t ht
    rw [ziberEventProb_def, ziberEventProb_def, probZeroInflation_def, probZeroInflation_def,
      probSusceptible_def, probSusceptible_def, paramBeta_mkParam, paramGamma_mkParam] at hprob
    have hdot_x : paramBeta θ ⬝ᵥ ![1, 2 * Real.sigmoid t] = β₁ + 2 * β₂ * Real.sigmoid t := by
      simp [dotProduct, Fin.sum_univ_two, β₁, β₂]; ring
    have hdot_z : paramGamma θ ⬝ᵥ ![1, t] = γ₁ + γ₂ * t := by
      simp [dotProduct, Fin.sum_univ_two, γ₁, γ₂]
    have hdot_x0 : (![0, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 2 * Real.sigmoid t] = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hdot_z0 : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, t] = t := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [hdot_x, hdot_z, hdot_x0, hdot_z0] at hprob
    have h1sub : ∀ u : ℝ, 1 - Real.sigmoid u = (1 + Real.exp u)⁻¹ := fun u ↦ by
      rw [sigmoid_eq_exp_div]
      have hpos : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
      field_simp [hpos.ne']
      ring
    rw [h1sub, h1sub, Real.sigmoid_zero, Real.sigmoid_def] at hprob
    have hinv : ((1 + Real.exp (γ₁ + γ₂ * t)) *
        (1 + Real.exp (-(β₁ + 2 * β₂ * Real.sigmoid t))))⁻¹ =
        (2 * (1 + Real.exp t))⁻¹ := by
      rw [mul_inv, mul_inv]
      linarith
    have hEq := inv_injective hinv
    rw [show -(β₁ + 2 * β₂ * Real.sigmoid t) = -β₁ - 2 * β₂ * Real.sigmoid t by ring] at hEq
    exact hEq.symm
  let L : ℝ → ℝ := fun t ↦ 2 * (1 + Real.exp t)
  let R : ℝ → ℝ := fun t ↦
    (1 + Real.exp (γ₁ + γ₂ * t)) * (1 + Real.exp (-β₁ - 2 * β₂ * Real.sigmoid t))
  have hL_an : AnalyticOnNhd ℝ L Set.univ := fun t _ ↦
    analyticAt_const.mul (analyticAt_const.add (analyticAt_real_exp t))
  have hR_an : AnalyticOnNhd ℝ R Set.univ := fun t _ ↦ by
    have h1 : AnalyticAt ℝ (fun s ↦ 1 + Real.exp (γ₁ + γ₂ * s)) t :=
      analyticAt_const.add ((analyticAt_real_exp _).comp
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))
    have h2 : AnalyticAt ℝ (fun s ↦ 1 + Real.exp (-β₁ - 2 * β₂ * Real.sigmoid s)) t :=
      analyticAt_const.add ((analyticAt_real_exp _).comp
        (analyticAt_const.sub (analyticAt_const.mul (analyticAt_sigmoid t))))
    exact h1.mul h2
  have hev0 : L =ᶠ[𝓝 (0 : ℝ)] R :=
    Filter.eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hIcc
  have hall : ∀ t : ℝ, L t = R t := fun t ↦
    hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_univ (mem_univ 0) hev0
      (mem_univ t)
  have hL_bot : Tendsto L atBot (𝓝 2) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * (1 + Real.exp t)) atBot (𝓝 (2 * (1 + 0))) :=
      (tendsto_const_nhds.add Real.tendsto_exp_atBot).const_mul (2 : ℝ)
    simpa [L] using h1
  have hγ₂_pos : 0 < γ₂ := by
    rcases lt_trichotomy γ₂ 0 with hneg | hzero | hpos
    · exfalso
      have harg : Tendsto (fun t : ℝ ↦ γ₁ + γ₂ * t) atBot atTop :=
        tendsto_affine_atBot_atTop hneg
      have hR_top : Tendsto R atBot atTop := by
        have hge : ∀ t : ℝ, 1 + Real.exp (γ₁ + γ₂ * t) ≤ R t := fun t ↦ by
          dsimp [R]
          have h1 : 1 ≤ 1 + Real.exp (-β₁ - 2 * β₂ * Real.sigmoid t) := by
            linarith [Real.exp_pos (-β₁ - 2 * β₂ * Real.sigmoid t)]
          have h2 : 0 ≤ 1 + Real.exp (γ₁ + γ₂ * t) := by
            linarith [Real.exp_pos (γ₁ + γ₂ * t)]
          nlinarith
        exact tendsto_atTop_mono hge (tendsto_atTop_add_const_left atBot 1
          (Real.tendsto_exp_atTop.comp harg))
      have hL_top : Tendsto L atBot atTop := by
        simpa [show L = R from funext hall] using hR_top
      exact not_tendsto_atTop_of_tendsto_nhds hL_bot hL_top
    · exfalso
      have hR_bdd : ∀ t : ℝ, R t ≤ (1 + Real.exp γ₁) * (1 + Real.exp (|β₁| + 2 * |β₂|)) :=
        fun t ↦ by
          dsimp [R]
          rw [hzero, zero_mul, add_zero]
          have hsig0 : 0 ≤ Real.sigmoid t := (Real.sigmoid_pos t).le
          have hsig1 : Real.sigmoid t ≤ 1 := Real.sigmoid_le_one t
          have hexp_le : -β₁ - 2 * β₂ * Real.sigmoid t ≤ |β₁| + 2 * |β₂| := by
            have h1 : -β₁ ≤ |β₁| := neg_le_abs β₁
            have h2 : -(2 * β₂ * Real.sigmoid t) ≤ 2 * |β₂| := by
              have hab : |-(2 * β₂ * Real.sigmoid t)| ≤ 2 * |β₂| := by
                rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hsig0]
                nlinarith [abs_nonneg β₂]
              exact (le_abs_self _).trans hab
            linarith
          have hpos1 : 0 ≤ 1 + Real.exp γ₁ := by linarith [Real.exp_pos γ₁]
          exact mul_le_mul_of_nonneg_left
            (by linarith [Real.exp_le_exp.mpr hexp_le]) hpos1
      have hL_top : Tendsto L atTop atTop :=
        (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)
      obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp
        (hL_top.eventually_gt_atTop ((1 + Real.exp γ₁) * (1 + Real.exp (|β₁| + 2 * |β₂|))))
      have hlt := ht t le_rfl
      linarith [hall t, hR_bdd t]
    · exact hpos
  have hβ₁_zero : β₁ = 0 := by
    have harg : Tendsto (fun t : ℝ ↦ γ₁ + γ₂ * t) atBot atBot :=
      tendsto_affine_atBot_atBot hγ₂_pos
    have hR1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (γ₁ + γ₂ * t)) atBot (𝓝 1) := by
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp harg)
    have hR2 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-β₁ - 2 * β₂ * Real.sigmoid t)) atBot
        (𝓝 (1 + Real.exp (-β₁))) := by
      have hexp : Tendsto (fun t : ℝ ↦ -β₁ - 2 * β₂ * Real.sigmoid t) atBot (𝓝 (-β₁)) := by
        simpa using tendsto_const_nhds.sub (tendsto_sigmoid_atBot.const_mul (2 * β₂))
      exact tendsto_const_nhds.add (Real.continuous_exp.continuousAt.tendsto.comp hexp)
    have hR_lim : Tendsto R atBot (𝓝 (1 + Real.exp (-β₁))) := by
      simpa [R] using hR1.mul hR2
    have hRL : Tendsto L atBot (𝓝 (1 + Real.exp (-β₁))) := by
      simpa [show L = R from funext hall] using hR_lim
    have heq2 : (2 : ℝ) = 1 + Real.exp (-β₁) := tendsto_nhds_unique hL_bot hRL
    have hexp1 : Real.exp (-β₁) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have hneg := Real.exp_injective hexp1
    linarith
  have hγ₂_one : γ₂ = 1 := by
    have hdiv : ∀ t : ℝ, 2 * (Real.exp (-t) + 1) =
        (Real.exp (-t) + Real.exp (γ₁ + (γ₂ - 1) * t)) *
          (1 + Real.exp (-2 * β₂ * Real.sigmoid t)) := fun t ↦ by
      have ht := hall t
      dsimp [L, R] at ht
      rw [hβ₁_zero, neg_zero, zero_sub,
        show -(2 * β₂ * Real.sigmoid t) = -2 * β₂ * Real.sigmoid t by ring] at ht
      have hmul := congrArg (· * Real.exp (-t)) ht
      have he1 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he2 : Real.exp (γ₁ + γ₂ * t) * Real.exp (-t) = Real.exp (γ₁ + (γ₂ - 1) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination hmul - 2 * he1 +
        (1 + Real.exp (-2 * β₂ * Real.sigmoid t)) * he2
    have hLHS : Tendsto (fun t : ℝ ↦ 2 * (Real.exp (-t) + 1)) atTop (𝓝 2) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h1 : Tendsto (fun t : ℝ ↦ 2 * (Real.exp (-t) + 1)) atTop (𝓝 (2 * (0 + 1))) :=
        (h0.add tendsto_const_nhds).const_mul (2 : ℝ)
      simpa using h1
    have hfac2 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-2 * β₂ * Real.sigmoid t)) atTop
        (𝓝 (1 + Real.exp (-2 * β₂))) := by
      have h0 : Tendsto (fun t : ℝ ↦ -2 * β₂ * Real.sigmoid t) atTop (𝓝 (-2 * β₂)) := by
        simpa using tendsto_sigmoid_atTop.const_mul (-2 * β₂)
      exact tendsto_const_nhds.add (Real.continuous_exp.continuousAt.tendsto.comp h0)
    rcases lt_trichotomy γ₂ 1 with hlt | heq1 | hgt
    · exfalso
      have harg : Tendsto (fun t : ℝ ↦ γ₁ + (γ₂ - 1) * t) atTop atBot :=
        tendsto_affine_atTop_atBot (sub_neg.mpr hlt)
      have hfac1 : Tendsto (fun t : ℝ ↦ Real.exp (-t) + Real.exp (γ₁ + (γ₂ - 1) * t)) atTop
          (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa using h1.add (Real.tendsto_exp_atBot.comp harg)
      have hRHS : Tendsto (fun t : ℝ ↦ 2 * (Real.exp (-t) + 1)) atTop (𝓝 0) := by
        simpa [show (fun t : ℝ ↦ 2 * (Real.exp (-t) + 1)) =
          fun t ↦ (Real.exp (-t) + Real.exp (γ₁ + (γ₂ - 1) * t)) *
            (1 + Real.exp (-2 * β₂ * Real.sigmoid t)) from funext hdiv] using hfac1.mul hfac2
      have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique hLHS hRHS
      norm_num at h20
    · exact heq1
    · exfalso
      have harg : Tendsto (fun t : ℝ ↦ γ₁ + (γ₂ - 1) * t) atTop atTop :=
        tendsto_affine_atTop_atTop (sub_pos.mpr hgt)
      have hRHS_top : Tendsto (fun t : ℝ ↦ 2 * (Real.exp (-t) + 1)) atTop atTop := by
        have hge : ∀ t : ℝ, Real.exp (γ₁ + (γ₂ - 1) * t) ≤ 2 * (Real.exp (-t) + 1) := fun t ↦ by
          rw [hdiv t]
          have h1 : 1 ≤ 1 + Real.exp (-2 * β₂ * Real.sigmoid t) := by
            linarith [Real.exp_pos (-2 * β₂ * Real.sigmoid t)]
          have h2 : Real.exp (γ₁ + (γ₂ - 1) * t) ≤
              Real.exp (-t) + Real.exp (γ₁ + (γ₂ - 1) * t) := by
            linarith [Real.exp_pos (-t)]
          have h3 : 0 ≤ Real.exp (γ₁ + (γ₂ - 1) * t) := (Real.exp_pos _).le
          nlinarith
        exact tendsto_atTop_mono hge (Real.tendsto_exp_atTop.comp harg)
      exact not_tendsto_atTop_of_tendsto_nhds hLHS hRHS_top
  have hf_zero : ∀ u ∈ Ioo (0 : ℝ) 1,
      (1 + (Real.exp γ₁ - 1) * u) * Real.exp ((-2 * β₂) * u) -
        (1 - (Real.exp γ₁ - 1) * u) = 0 := fun u hu ↦ by
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have ht := hall (logit u)
    dsimp [L, R] at ht
    rw [hβ₁_zero, hγ₂_one, neg_zero, zero_sub, one_mul, sigmoid_logit hu0 hu1,
      Real.exp_add] at ht
    have hexp_t : Real.exp (logit u) = u / (1 - u) := by
      rw [logit_def, Real.exp_log (div_pos hu0 h1u)]
    rw [hexp_t] at ht
    have hmul := congrArg (· * (1 - u)) ht
    have h1 : (1 + u / (1 - u)) * (1 - u) = 1 := by field_simp [h1u.ne']; ring
    have h2 : (1 + Real.exp γ₁ * (u / (1 - u))) * (1 - u) = 1 + (Real.exp γ₁ - 1) * u := by
      field_simp [h1u.ne']; ring
    have h3 : 2 = (1 + (Real.exp γ₁ - 1) * u) * (1 + Real.exp ((-2 * β₂) * u)) := by
      rw [show -(2 * β₂ * u) = (-2 * β₂) * u by ring] at hmul
      linear_combination hmul - 2 * h1 + (1 + Real.exp ((-2 * β₂) * u)) * h2
    linarith
  obtain ⟨hc0, hk0⟩ := sigmoid_mul_exp_eq_zero_implies hf_zero
  have hβ₂_zero : β₂ = 0 := by linarith
  have hγ₁_zero : γ₁ = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
  rw [paramSpace_ext_iff]
  constructor
  · funext i; fin_cases i
    · simpa [β₁] using hβ₁_zero
    · simpa [β₂] using hβ₂_zero
  · funext j; fin_cases j
    · simpa [γ₁] using hγ₁_zero
    · simpa [γ₂] using hγ₂_one

/-! ## Covariate Measure and Single-Observation ZIBerRM Law on `Icc (-1) 1` -/

private noncomputable def unifIccMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

private lemma isProbabilityMeasure_unifIccMeasure : IsProbabilityMeasure unifIccMeasure := by
  constructor
  simp only [unifIccMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Icc]
  rw [show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

private lemma ae_mem_Icc_unifIccMeasure : ∀ᵐ t ∂unifIccMeasure, t ∈ Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private lemma continuous_eq_zero_on_Icc_of_ae_unifIcc {g : ℝ → ℝ} (hg : Continuous g)
    (hae : ∀ᵐ t ∂unifIccMeasure, g t = 0) : ∀ t ∈ Icc (-1 : ℝ) 1, g t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hopen : IsOpen {t : ℝ | g t ≠ 0} := isOpen_ne.preimage hg
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hne
  let a : ℝ := max (-1) (t₀ - δ / 2)
  let b : ℝ := min 1 (t₀ + δ / 2)
  have hab : a < b := by
    dsimp [a, b]
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : Ioo a b ⊆ Icc (-1 : ℝ) 1 ∩ {t : ℝ | g t ≠ 0} := fun t ht ↦ by
    refine ⟨⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩, ?_⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : t₀ - δ / 2 < t := (le_max_right _ _).trans_lt ht.1
    have h2 : t < t₀ + δ / 2 := ht.2.trans_le (min_le_right _ _)
    constructor <;> linarith
  have hzero : unifIccMeasure {t : ℝ | g t ≠ 0} = 0 := by
    simpa [ae_iff] using hae
  have hpos : 0 < unifIccMeasure {t : ℝ | g t ≠ 0} := by
    have hvol : 0 < volume (Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hle : (2 : ℝ≥0∞)⁻¹ * volume (Ioo a b) ≤ unifIccMeasure {t : ℝ | g t ≠ 0} := by
      rw [unifIccMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply hopen.measurableSet]
      have hsub' : Ioo a b ⊆ {t : ℝ | g t ≠ 0} ∩ Icc (-1 : ℝ) 1 := by
        simpa [inter_comm] using hsub
      exact mul_le_mul_of_nonneg_left (measure_mono hsub') zero_le
    exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hvol.ne') hle
  exact hpos.ne' hzero

private lemma variance_pos_unifIcc_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (hne : g (-1) ≠ g 1) : 0 < variance g unifIccMeasure := by
  have : IsProbabilityMeasure unifIccMeasure := isProbabilityMeasure_unifIccMeasure
  have hnn : 0 ≤ variance g unifIccMeasure := variance_nonneg g unifIccMeasure
  refine lt_of_le_of_ne hnn (fun hzero ↦ hne ?_)
  have hmem : MemLp g 2 unifIccMeasure := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hg).isBounded.subset_closedBall 0
    refine MemLp.of_bound hg.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_Icc_unifIccMeasure] with t ht
    simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨t, ht, rfl⟩
  have hae : ∀ᵐ t ∂unifIccMeasure, g t = ∫ s, g s ∂unifIccMeasure :=
    ae_eq_integral_of_variance_eq_zero hmem hzero.symm
  have hconst : ∀ t ∈ Icc (-1 : ℝ) 1, g t - ∫ s, g s ∂unifIccMeasure = 0 :=
    continuous_eq_zero_on_Icc_of_ae_unifIcc (hg.sub continuous_const)
      (hae.mono fun t ht ↦ sub_eq_zero.mpr ht)
  have hm1 := sub_eq_zero.mp (hconst (-1) (by norm_num))
  have hp1 := sub_eq_zero.mp (hconst 1 (by norm_num))
  exact hm1.trans hp1.symm

private lemma minEigenvalue_eq_zero_of_posSemidef_nullvec {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {v : ι → ℝ} (hv : v ≠ 0)
    (hquad : v ⬝ᵥ (A *ᵥ v) = 0) : hA.isHermitian.minEigenvalue = 0 := by
  have hle0 : hA.isHermitian.minEigenvalue ≤ 0 := by
    have hv_dot : 0 < v ⬝ᵥ v := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    have hbound := hA.isHermitian.minEigenvalue_mul_dotProduct_le v
    rw [hquad] at hbound
    exact nonpos_of_mul_nonpos_left hbound hv_dot
  exact le_antisymm hle0 (hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA)

/-! ## Full-Regularity Counterexample to Theorem 1 (`"only if \lambda_n \to \infty"`) -/

/-- Counterexample to the literal `"only if \lambda_n \to \infty"` direction of Theorem 1
(`\label{th1}`, `main.tex:290-292`) under **all** regularity conditions **C1**, **C2**, **C5**,
and strict KL identifiability, with non-zero true parameter
$\theta_0 = ((0, 0), (0, 1)) \neq 0$ and intercept entries $X_{i1} = Z_{i1} = 1$: taking
$p = q = 2$, $T \sim \mathrm{Unif}[-1, 1]$, $X = (1, 2\sigma(T))$, $Z = (1, T)$, and
$\mathcal{B} = \mathcal{G} = [-2, 2]^2$, every sample expected Fisher information matrix
$I_n(\theta_0)$ annihilates $(0, 1; 1, 0)^T$ so $\lambda_{\min}(I_n(\theta_0)) = 0$ for all $n$
and all $\omega$, yet the LASSO penalized MLE with constant penalty $\lambda_\beta = \lambda_\gamma
= 1$
converges almost surely to $\theta_0$. -/
theorem consistent_without_minEigenvalue_tendsto_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : ℕ → Ω → ObsTuple 2 2) (B : Set (Fin 2 → ℝ)) (G : Set (Fin 2 → ℝ))
      (θ₀ : ParamSpace 2 2) (θHat : ℕ → Ω → ParamSpace 2 2),
      θ₀ ≠ 0 ∧
      (∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1) ∧
      (Pairwise fun i j ↦ IndepFun (W i) (W j) μ) ∧
      (∀ k, IdentDistrib (W k) (W 0) μ μ) ∧
      IsZIBerObservationLaw μ (W 0) θ₀ ∧
      ConditionC1 μ (W 0) ∧
      ConditionC2 B G θ₀ ∧
      IsKLIdentifiableOn (paramBox B G) (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀ ∧
      VanishingNormalizedPenalty (paramBox B G) (fun _ ↦ lassoPenalty 1 1) ∧
      (∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
        (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
          1 1 (paramBeta θ) (paramGamma θ)) (θHat n ω)) ∧
      (∀ n ω, (expectedFisherMatrix_isHermitian
        (fun k : Fin n ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀)).minEigenvalue = 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀)) := by
  have : IsProbabilityMeasure unifIccMeasure := isProbabilityMeasure_unifIccMeasure
  let θ₀ : ParamSpace 2 2 := mkParam ![0, 0] ![0, 1]
  let B : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Icc (-2 : ℝ) 2
  let G : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Icc (-2 : ℝ) 2
  let xMap : ℝ → Fin 2 → ℝ := fun t ↦ ![1, 2 * Real.sigmoid t]
  let zMap : ℝ → Fin 2 → ℝ := fun t ↦ ![1, t]
  let q₀ : ℝ → ℝ := fun t ↦ ziberEventProb θ₀ (xMap t) (zMap t)
  let obsOf : ℝ × Bool → ObsTuple 2 2 := fun u ↦ (if u.2 then (1 : ℝ) else 0, xMap u.1, zMap u.1)
  have hxMap_cont : Continuous xMap := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · simpa [xMap] using continuous_const
    · simpa [xMap] using continuous_sigmoid.const_mul 2
  have hzMap_cont : Continuous zMap := by
    rw [continuous_pi_iff]; intro j; fin_cases j
    · simpa [zMap] using continuous_const
    · simpa [zMap] using continuous_id'
  have hq₀_meas : Measurable q₀ :=
    (measurable_ziberEventProb θ₀).comp (hxMap_cont.measurable.prodMk hzMap_cont.measurable)
  have hobsOf_meas : Measurable obsOf := by
    have hy : Measurable (fun u : ℝ × Bool ↦ if u.2 then (1 : ℝ) else 0) :=
      (measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else 0).comp measurable_snd
    exact hy.prodMk ((hxMap_cont.measurable.comp measurable_fst).prodMk
      (hzMap_cont.measurable.comp measurable_fst))
  let w₀ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 - q₀ t)
  let w₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (q₀ t)
  have hw₀_meas : Measurable w₀ := ENNReal.measurable_ofReal.comp (measurable_const.sub hq₀_meas)
  have hw₁_meas : Measurable w₁ := ENNReal.measurable_ofReal.comp hq₀_meas
  have hw_sum : ∀ t : ℝ, w₀ t + w₁ t = 1 := fun t ↦ by
    dsimp [w₀, w₁]
    rw [← ENNReal.ofReal_add (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le
      (ziberEventProb_pos θ₀ _ _).le, sub_add_cancel, ENNReal.ofReal_one]
  let μ₀ : Measure (ℝ × Bool) :=
    (unifIccMeasure.withDensity w₀).map (fun t ↦ (t, false)) +
      (unifIccMeasure.withDensity w₁).map (fun t ↦ (t, true))
  have hmap_fst_μ₀ : μ₀.map Prod.fst = unifIccMeasure := by
    have hm0 : Measurable (fun t : ℝ ↦ (t, false)) := measurable_id.prodMk measurable_const
    have hm1 : Measurable (fun t : ℝ ↦ (t, true)) := measurable_id.prodMk measurable_const
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hm0,
      Measure.map_map measurable_fst hm1]
    simp only [Function.comp_def, Measure.map_id']
    ext s hs
    rw [FunLike.coe_add, Pi.add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_add_left hw₀_meas]
    simp only [hw_sum, setLIntegral_one]
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := by
    constructor
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hmap_fst_μ₀
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h1
    exact h1.trans measure_univ
  let Ω := ℕ → ℝ × Bool
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let W : ℕ → Ω → ObsTuple 2 2 := fun k ω ↦ obsOf (ω k)
  let proj : Ω → ℝ := fun ω ↦ (ω 0).1
  have hproj_meas : Measurable proj := measurable_fst.comp (measurable_pi_apply 0)
  have hmap_proj : μ.map proj = unifIccMeasure := by
    change Measure.map (Prod.fst ∘ fun ω : Ω ↦ ω 0) μ = unifIccMeasure
    rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), Measure.infinitePi_map_eval,
      hmap_fst_μ₀]
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun θ : ParamSpace 2 2 ↦ paramGamma θ 1) h
    simp [θ₀] at this
  have hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ := fun i j hij ↦
    (iIndepFun_infinitePi (X := fun (_ : ℕ) ↦ obsOf) (fun _ ↦ hobsOf_meas)).indepFun hij
  have hident : ∀ k, IdentDistrib (W k) (W 0) μ μ := fun k ↦ by
    refine ⟨(hobsOf_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hobsOf_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Measure.map (obsOf ∘ fun ω : Ω ↦ ω k) μ = Measure.map (obsOf ∘ fun ω : Ω ↦ ω 0) μ
    rw [← Measure.map_map hobsOf_meas (measurable_pi_apply k),
      ← Measure.map_map hobsOf_meas (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hW0 : IsZIBerObservationLaw μ (W 0) θ₀ := by
    refine isZIBerObservationLaw_iff.mpr ⟨hobsOf_meas.comp (measurable_pi_apply 0), fun f hf ↦ ?_⟩
    have hm0 : Measurable (fun t : ℝ ↦ (t, false)) := measurable_id.prodMk measurable_const
    have hm1 : Measurable (fun t : ℝ ↦ (t, true)) := measurable_id.prodMk measurable_const
    have hmf : Measurable (fun u : ℝ × Bool ↦ f (obsOf u)) := hf.comp hobsOf_meas
    have hL1 : ∫⁻ ω, f (W 0 ω) ∂μ = ∫⁻ u, f (obsOf u) ∂μ₀ := by
      have h := lintegral_map hmf (measurable_pi_apply 0) (μ := μ)
      rw [Measure.infinitePi_map_eval] at h
      exact h.symm
    have hL2 : ∫⁻ u, f (obsOf u) ∂μ₀ =
        ∫⁻ t, (w₀ t * f (0, xMap t, zMap t) + w₁ t * f (1, xMap t, zMap t)) ∂unifIccMeasure := by
      have hmf0 : Measurable (fun a : ℝ ↦ f (obsOf (a, false))) := hmf.comp hm0
      have hmf1 : Measurable (fun a : ℝ ↦ f (obsOf (a, true))) := hmf.comp hm1
      rw [lintegral_add_measure, lintegral_map hmf hm0, lintegral_map hmf hm1,
        lintegral_withDensity_eq_lintegral_mul _ hw₀_meas hmf0,
        lintegral_withDensity_eq_lintegral_mul _ hw₁_meas hmf1,
        ← lintegral_add_left (hw₀_meas.mul hmf0)]
      rfl
    let g_cond : ℝ → ℝ≥0∞ := fun t ↦
      w₀ t * f (0, xMap t, zMap t) + w₁ t * f (1, xMap t, zMap t)
    have hg_meas : Measurable g_cond :=
      (hw₀_meas.mul (hf.comp (measurable_const.prodMk
        (hxMap_cont.measurable.prodMk hzMap_cont.measurable)))).add
      (hw₁_meas.mul (hf.comp (measurable_const.prodMk
        (hxMap_cont.measurable.prodMk hzMap_cont.measurable))))
    have hR : ∫⁻ ω, g_cond (proj ω) ∂μ = ∫⁻ t, g_cond t ∂unifIccMeasure := by
      have h := lintegral_map hg_meas hproj_meas (μ := μ)
      rw [hmap_proj] at h
      exact h.symm
    exact hL1.trans (hL2.trans hR.symm)
  have hae_proj : ∀ᵐ ω ∂μ, proj ω ∈ Icc (-1 : ℝ) 1 := by
    have h1 : ∀ᵐ t ∂(μ.map proj), t ∈ Icc (-1 : ℝ) 1 := by
      rw [hmap_proj]; exact ae_mem_Icc_unifIccMeasure
    exact ae_of_ae_map hproj_meas.aemeasurable h1
  have hC1 : ConditionC1 μ (W 0) := by
    rw [conditionC1_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Set.univ.pi fun _ : Fin 2 ↦ Icc (-2 : ℝ) 2,
        Set.univ.pi fun _ : Fin 2 ↦ Icc (-1 : ℝ) 1,
        isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
      filter_upwards [hae_proj] with ω hω
      refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
      · fin_cases i
        · simp [W, obsOf, xMap]; norm_num
        · change 2 * Real.sigmoid (proj ω) ∈ Icc (-2 : ℝ) 2
          exact ⟨by linarith [Real.sigmoid_pos (proj ω)],
            by linarith [Real.sigmoid_le_one (proj ω)]⟩
      · fin_cases j
        · simp [W, obsOf, zMap]
        · change proj ω ∈ Icc (-1 : ℝ) 1
          exact hω
    · intro j hj
      fin_cases j
      · simp at hj
      · change 0 < variance (fun ω ↦ (W 0 ω).2.1 1) μ
        have hvar_eq : variance (fun ω ↦ (W 0 ω).2.1 1) μ =
            variance (fun t : ℝ ↦ 2 * Real.sigmoid t) unifIccMeasure := by
          rw [← hmap_proj, variance_map (continuous_sigmoid.const_mul 2).aemeasurable
            hproj_meas.aemeasurable]
          rfl
        rw [hvar_eq]
        refine variance_pos_unifIcc_of_continuous (continuous_sigmoid.const_mul 2) ?_
        intro heq_sig
        have h1 : Real.sigmoid (-1) = Real.sigmoid 1 := by linarith
        have h2 : (-1 : ℝ) = 1 := Real.sigmoid_inj.mp h1
        norm_num at h2
    · intro k hk
      fin_cases k
      · simp at hk
      · change 0 < variance (fun ω ↦ (W 0 ω).2.2 1) μ
        have hvar_eq : variance (fun ω ↦ (W 0 ω).2.2 1) μ =
            variance (fun t : ℝ ↦ t) unifIccMeasure := by
          rw [← hmap_proj, variance_map continuous_id'.aemeasurable hproj_meas.aemeasurable]
          rfl
        rw [hvar_eq]
        exact variance_pos_unifIcc_of_continuous continuous_id' (by norm_num)
    · intro a hae
      have hcont : Continuous (fun t : ℝ ↦ a ⬝ᵥ xMap t) := by
        simp only [dotProduct, Fin.sum_univ_two, xMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact continuous_const.add (continuous_const.mul
          (continuous_const.mul continuous_sigmoid))
      have hae_nu : ∀ᵐ t ∂unifIccMeasure, a ⬝ᵥ xMap t = 0 := by
        have hS : MeasurableSet {t : ℝ | a ⬝ᵥ xMap t = 0} :=
          hcont.measurable (measurableSet_singleton 0)
        rw [← hmap_proj, ae_map_iff hproj_meas.aemeasurable hS]
        exact hae
      have hall := continuous_eq_zero_on_Icc_of_ae_unifIcc hcont hae_nu
      have h0 := hall 0 (by norm_num)
      have h1 := hall 1 (by norm_num)
      simp only [dotProduct, Fin.sum_univ_two, xMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one] at h0 h1
      have ha1 : a 1 = 0 := by
        have hdiff : a 1 * (2 * (Real.sigmoid 1 - Real.sigmoid 0)) = 0 := by linarith
        have hne : Real.sigmoid 1 - Real.sigmoid 0 ≠ 0 :=
          sub_ne_zero.mpr (Real.sigmoid_inj.ne.mpr (by norm_num))
        exact (mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero two_ne_zero hne)
      have ha0 : a 0 = 0 := by rw [ha1, zero_mul, add_zero] at h0; exact h0
      funext i; fin_cases i <;> [exact ha0; exact ha1]
    · intro b hae
      have hcont : Continuous (fun t : ℝ ↦ b ⬝ᵥ zMap t) := by
        simp only [dotProduct, Fin.sum_univ_two, zMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact continuous_const.add (continuous_const.mul continuous_id)
      have hae_nu : ∀ᵐ t ∂unifIccMeasure, b ⬝ᵥ zMap t = 0 := by
        have hS : MeasurableSet {t : ℝ | b ⬝ᵥ zMap t = 0} :=
          hcont.measurable (measurableSet_singleton 0)
        rw [← hmap_proj, ae_map_iff hproj_meas.aemeasurable hS]
        exact hae
      have hall := continuous_eq_zero_on_Icc_of_ae_unifIcc hcont hae_nu
      have h0 := hall 0 (by norm_num)
      have h1 := hall 1 (by norm_num)
      simp only [dotProduct, Fin.sum_univ_two, zMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero] at h0 h1
      have hb1 : b 1 = 0 := by linarith
      funext j; fin_cases j <;> [exact h0; exact hb1]
  have hC2 : ConditionC2 B G θ₀ := by
    rw [conditionC2_iff]
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Icc (-2 : ℝ) 2) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hopen : IsOpen (Set.univ.pi fun _ : Fin 2 ↦ Ioo (-2 : ℝ) 2) :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hsub : (Set.univ.pi fun _ : Fin 2 ↦ Ioo (-2 : ℝ) 2) ⊆
        (Set.univ.pi fun _ : Fin 2 ↦ Icc (-2 : ℝ) 2) := fun _ hx i _ ↦
      Ioo_subset_Icc_self (hx i trivial)
    refine ⟨hcomp, hcomp, mem_interior.mpr ⟨_, hsub, hopen, fun i _ ↦ ?_⟩,
      mem_interior.mpr ⟨_, hsub, hopen, fun j _ ↦ ?_⟩⟩
    · fin_cases i <;> simp [θ₀]
    · fin_cases j <;> simp [θ₀]; norm_num
  have hΘ_comp : IsCompact (paramBox B G) :=
    isCompact_paramBox (conditionC2_iff.mp hC2).1 (conditionC2_iff.mp hC2).2.1
  have hθ₀_mem : θ₀ ∈ paramBox B G := interior_subset (mem_interior_paramBox_of_conditionC2 hC2)
  have hW0_meas : Measurable (W 0) := (isZIBerObservationLaw_iff.mp hW0).1
  have hbin : ∀ᵐ ω ∂μ, ((W 0 ω).1 = 0 ∨ (W 0 ω).1 = 1) ∧
      (∀ i, |(W 0 ω).2.1 i| ≤ 2) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ 2) := by
    filter_upwards [hae_proj] with ω hω
    refine ⟨by cases (ω 0).2 <;> simp [W, obsOf], fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · simp [W, obsOf, xMap]
      · change |2 * Real.sigmoid (proj ω)| ≤ 2
        rw [abs_of_nonneg (mul_nonneg zero_le_two (Real.sigmoid_pos _).le)]
        linarith [Real.sigmoid_le_one (proj ω)]
    · fin_cases j
      · simp [W, obsOf, zMap]
      · change |proj ω| ≤ 2
        rw [abs_le]
        exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hint : ∀ θ : ParamSpace 2 2, Integrable (fun ω ↦ obsLogLikKernel (W 0 ω) θ) μ :=
    integrable_obsLogLikKernel_of_binary_ae_bound 2 hW0_meas hbin
  have hKL : IsKLIdentifiableOn (paramBox B G)
      (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀ := by
    rw [isKLIdentifiableOn_populationLogLik_iff hθ₀_mem hW0 (fun θ _ ↦ hint θ)]
    intro θ _ hne hae
    apply hne
    have hcont_diff : Continuous (fun t : ℝ ↦
        ziberEventProb θ (xMap t) (zMap t) - ziberEventProb θ₀ (xMap t) (zMap t)) := by
      have hcp : ∀ θ' : ParamSpace 2 2, Continuous (fun t : ℝ ↦
          ziberEventProb θ' (xMap t) (zMap t)) := fun θ' ↦ by
        simp only [ziberEventProb_def, probZeroInflation_def, probSusceptible_def, dotProduct,
          Fin.sum_univ_two, xMap, zMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd1 : Continuous (fun t : ℝ ↦ paramGamma θ' 0 * 1 + paramGamma θ' 1 * t) :=
          continuous_const.add (continuous_const.mul continuous_id)
        have hd2 : Continuous (fun t : ℝ ↦
            paramBeta θ' 0 * 1 + paramBeta θ' 1 * (2 * Real.sigmoid t)) :=
          continuous_const.add (continuous_const.mul (continuous_const.mul continuous_sigmoid))
        exact (continuous_const.sub (continuous_sigmoid.comp hd1)).mul
          (continuous_sigmoid.comp hd2)
      exact (hcp θ).sub (hcp θ₀)
    have hae_nu : ∀ᵐ t ∂unifIccMeasure,
        ziberEventProb θ (xMap t) (zMap t) - ziberEventProb θ₀ (xMap t) (zMap t) = 0 := by
      have hS : MeasurableSet {t : ℝ |
          ziberEventProb θ (xMap t) (zMap t) - ziberEventProb θ₀ (xMap t) (zMap t) = 0} :=
        hcont_diff.measurable (measurableSet_singleton 0)
      rw [← hmap_proj, ae_map_iff hproj_meas.aemeasurable hS]
      exact hae.mono fun ω hω ↦ sub_eq_zero.mpr hω
    exact singularFisher_identifiability fun t ht ↦
      sub_eq_zero.mp (continuous_eq_zero_on_Icc_of_ae_unifIcc hcont_diff hae_nu t ht)
  have hC5 : VanishingNormalizedPenalty (paramBox B G) (fun _ ↦ lassoPenalty 1 1) :=
    vanishingNormalizedPenalty_lasso hΘ_comp (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  let θHat : ℕ → Ω → ParamSpace 2 2 := fun n ω ↦
    (exists_lassoMLE_on_compact (fun k : Fin n ↦ tupleToObs (W k ω)) 1 1
      hΘ_comp ⟨θ₀, hθ₀_mem⟩).choose
  have hMLE : ∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
      (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        1 1 (paramBeta θ) (paramGamma θ)) (θHat n ω) := fun n ω ↦
    ⟨(exists_lassoMLE_on_compact (fun k : Fin n ↦ tupleToObs (W k ω)) 1 1
        hΘ_comp ⟨θ₀, hθ₀_mem⟩).choose_spec.1,
      (exists_lassoMLE_on_compact (fun k : Fin n ↦ tupleToObs (W k ω)) 1 1
        hΘ_comp ⟨θ₀, hθ₀_mem⟩).choose_spec.2⟩
  have hrank0 : ∀ n ω, (expectedFisherMatrix_isHermitian
      (fun k : Fin n ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀)).minEigenvalue = 0 := by
    intro n ω
    let s : Fin n → Observation 2 2 := fun k ↦ tupleToObs (W k ω)
    have hpsd := expectedFisherMatrix_posSemidef s (paramBeta θ₀) (paramGamma θ₀)
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 1] ![1, 0]
    have hv0 : v ≠ 0 := fun h ↦ by
      have := congrFun h (Sum.inr 0)
      simp [v] at this
    have hquad : v ⬝ᵥ (expectedFisherMatrix s (paramBeta θ₀) (paramGamma θ₀) *ᵥ v) = 0 := by
      dsimp [v]
      rw [dotProduct_expectedFisherMatrix_mulVec]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [expectedFisherQuad_eq_zero_iff]
      simp only [s, tupleToObs_def, W, obsOf, xMap, zMap, θ₀, paramBeta_mkParam, paramGamma_mkParam,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        one_mul, add_zero, zero_add, Real.sigmoid_zero]
      ring
    exact minEigenvalue_eq_zero_of_posSemidef_nullvec hpsd hv0 hquad
  have hcons : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀) :=
    ae_tendsto_lassoMLE_of_isKLIdentifiableOn hindep hident hW0 hC1 hC2 hKL
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) θHat hMLE
  have hint1 : ∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1 := fun _ ↦ ⟨rfl, rfl⟩
  exact ⟨Ω, inferInstance, μ, inferInstance, W, B, G, θ₀, θHat,
    hθ₀_ne, hint1, hindep, hident, hW0, hC1, hC2, hKL, hC5, hMLE, hrank0, hcons⟩

end Papers.arxiv_2502_16574

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LocalHolomorphicDynamics.RationalFixedPoint
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2502_03955.StripBanach
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Julia's Lemma and Parabolic Multiplicity $m = 1$ Autonomous Difference Equations

Formalizes Julia's lemma (`HalburdKLM.tex:96-103`) and the $m = 1$ parabolic fixed-point
existence and uniqueness theorem (`HalburdKLM.tex:172-177, 181-185, 222-520`) for autonomous
rational first-order difference equations
$$y(z + 1) = R(y(z)), \qquad R \in \mathbb{C}(X),$$
around a finite parabolic fixed point $\gamma \in \mathbb{C}$ with $R(\gamma) = \gamma$,
$R'(\gamma) = 1$, and $R''(\gamma) \neq 0$, under standard Lean axioms.

## Main declarations

- `julialemma`, `julialemma_affine`: Julia's lemma on `OnePoint ℂ` and its finite-fixed-point
  specialization (`HalburdKLM.tex:96-103`).
- `paraOneScale`, `paraOneQuot`, `paraOneQ`, `paraOnePhi`, `paraOneBeta`, `paraOnePsi`:
  parabolic $m = 1$ scaling $a_1 = -2 / R''(\gamma)$, logarithmic coefficient $\beta = c_1$,
  and analytic Taylor remainder $\psi$.
- `th2_1_m_eq_one_halfPlane`: half-plane existence and uniqueness on `negHalfPlane ρ` extended
  to a global meromorphic solution `y : TauCeti.RiemannSurface.MeromorphicFunction ℂ`.
- `th2_1_m_eq_one`: Theorem 2.1 for $m = 1$ on `negStrip ρ σ` (`HalburdKLM.tex:172-177`).
- `th2_1_m_eq_one_witness_X_add_X_sq`: non-vacuity witness on $R(X) = X + X^2$ at $\gamma = 0$.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology
open scoped BoundedContinuousFunction Manifold OnePoint Polynomial

section JuliaLemma

/-- Julia's lemma on the Riemann sphere: every complex rational function $R \in \mathbb{C}(X)$
of sphere degree at least $2$ has a fixed point $\gamma \in \widehat{\mathbb{C}}$ whose
multiplier $\mu = R'(\gamma)$ satisfies either $|\mu| > 1$ or $\mu = 1$. -/
theorem julialemma {R : RatFunc ℂ} (hdeg : 2 ≤ R.sphereDegree) :
    let f : OnePoint ℂ → OnePoint ℂ :=
      ⇑(TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
    ∃ γ : OnePoint ℂ, f γ = γ ∧
      (1 < ‖Dynamics.sphereMultiplier f γ‖ ∨ Dynamics.sphereMultiplier f γ = 1) :=
  Dynamics.exists_isRepellingFixedPt_or_multiplier_eq_one_of_ratFunc hdeg

/-- Affine specialization of Julia's lemma: if $\deg(R) \ge 2$ and $\infty$ is not fixed by
`ratFuncEquiv R`, then $R$ has a finite fixed point $\gamma \in \mathbb{C}$ that is either
repelling or has multiplier $1$. -/
theorem julialemma_affine {R : RatFunc ℂ} (hdeg : 2 ≤ R.sphereDegree)
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ ≠ ∞) :
    ∃ γ : ℂ, Dynamics.IsRepellingFixedPt (ValueDistribution.evalRatFunc R) γ ∨
      (Function.IsFixedPt (ValueDistribution.evalRatFunc R) γ ∧
        deriv (ValueDistribution.evalRatFunc R) γ = 1) :=
  Dynamics.exists_isRepellingFixedPt_or_multiplier_eq_one_of_evalRatFunc hdeg hinf

end JuliaLemma

section ParabolicOneTaylor

/-- Parabolic scaling constant $a_1 := -2 / R''(\gamma)$ for multiplicity $m = 1$. -/
noncomputable def paraOneScale (R : RatFunc ℂ) (γ : ℂ) : ℂ :=
  -2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ

/-- Definitional unfolding of `paraOneScale`. -/
theorem paraOneScale_def (R : RatFunc ℂ) (γ : ℂ) :
    paraOneScale R γ = -2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ := by
  rw [paraOneScale]

private lemma paraOneScale_ne_zero {R : RatFunc ℂ} {γ : ℂ}
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0) :
    paraOneScale R γ ≠ 0 := by
  rw [paraOneScale_def]
  exact div_ne_zero (by norm_num) hderiv2

/-- Desingularized rational quotient $(R(\gamma + u) - \gamma) / u$ around $u = 0$. -/
noncomputable def paraOneQuot (R : RatFunc ℂ) (γ u : ℂ) : ℂ :=
  ((ratShiftPolyNum R γ).divX.eval u) / ((ratShiftPolyDen R γ).eval u)

/-- Definitional unfolding of `paraOneQuot`. -/
theorem paraOneQuot_def (R : RatFunc ℂ) (γ u : ℂ) :
    paraOneQuot R γ u =
      ((ratShiftPolyNum R γ).divX.eval u) / ((ratShiftPolyDen R γ).eval u) := by
  rw [paraOneQuot]

/-- Scaled rational quotient $Q(s) := \frac{R(\gamma + a_1 s) - \gamma}{a_1 s}$ extended
analytically to $s = 0$. -/
noncomputable def paraOneQ (R : RatFunc ℂ) (γ s : ℂ) : ℂ :=
  paraOneQuot R γ (paraOneScale R γ * s)

/-- Definitional unfolding of `paraOneQ`. -/
theorem paraOneQ_def (R : RatFunc ℂ) (γ s : ℂ) :
    paraOneQ R γ s = paraOneQuot R γ (paraOneScale R γ * s) := by
  rw [paraOneQ]

/-- Analytic quotient $\varphi(s) = s^{-2}(Q(s)^{-1} - 1 - s)$ around $s = 0$. -/
noncomputable def paraOnePhi (R : RatFunc ℂ) (γ : ℂ) : ℂ → ℂ :=
  dslope (dslope (fun s : ℂ ↦ (paraOneQ R γ s)⁻¹ - (1 + s)) 0) 0

/-- Definitional unfolding of `paraOnePhi`. -/
theorem paraOnePhi_def (R : RatFunc ℂ) (γ : ℂ) :
    paraOnePhi R γ = dslope (dslope (fun s : ℂ ↦ (paraOneQ R γ s)⁻¹ - (1 + s)) 0) 0 := by
  rw [paraOnePhi]

/-- Logarithmic coefficient $\beta = c_1 := \varphi(0)$ cancelling the $z^{-1}$ residual. -/
noncomputable def paraOneBeta (R : RatFunc ℂ) (γ : ℂ) : ℂ :=
  paraOnePhi R γ 0

/-- Definitional unfolding of `paraOneBeta`. -/
theorem paraOneBeta_def (R : RatFunc ℂ) (γ : ℂ) :
    paraOneBeta R γ = paraOnePhi R γ 0 := by
  rw [paraOneBeta]

/-- Analytic remainder $\psi(s) = s^{-1}(\varphi(s) - c_1)$ around $s = 0$. -/
noncomputable def paraOnePsi (R : RatFunc ℂ) (γ : ℂ) : ℂ → ℂ :=
  dslope (paraOnePhi R γ) 0

/-- Definitional unfolding of `paraOnePsi`. -/
theorem paraOnePsi_def (R : RatFunc ℂ) (γ : ℂ) :
    paraOnePsi R γ = dslope (paraOnePhi R γ) 0 := by
  rw [paraOnePsi]

private lemma mul_paraOneQuot_eq {R : RatFunc ℂ} {γ u : ℂ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hu : (ratShiftPolyDen R γ).eval u ≠ 0) :
    u * paraOneQuot R γ u = ValueDistribution.evalRatFunc R (γ + u) - γ := by
  have h0 : (ratShiftPolyNum R γ).eval 0 = 0 := ratShiftPolyNum_eval_zero R hfix hden
  have hpoly : Polynomial.X * (ratShiftPolyNum R γ).divX = ratShiftPolyNum R γ := by
    have h := Polynomial.X_mul_divX_add (ratShiftPolyNum R γ)
    have hcoeff0 : (ratShiftPolyNum R γ).coeff 0 = 0 := by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
    simpa [hcoeff0] using h
  have hev : u * (ratShiftPolyNum R γ).divX.eval u = (ratShiftPolyNum R γ).eval u := by
    simpa [Polynomial.eval_mul, Polynomial.eval_X] using congrArg (Polynomial.eval u) hpoly
  rcases evalRatFunc_add_sub R γ u with heq | hbad
  · rw [heq, paraOneQuot_def, mul_div_assoc', hev]
  · exact absurd hbad hu

private lemma analyticAt_paraOneQuot {R : RatFunc ℂ} {γ : ℂ} (hden : R.denom.eval γ ≠ 0) :
    AnalyticAt ℂ (paraOneQuot R γ) 0 := by
  have hdef : paraOneQuot R γ =
      fun u ↦ ((ratShiftPolyNum R γ).divX.eval u) / ((ratShiftPolyDen R γ).eval u) :=
    funext (paraOneQuot_def R γ)
  rw [hdef]
  exact ((ratShiftPolyNum R γ).divX.differentiable.analyticAt 0).div
    ((ratShiftPolyDen R γ).differentiable.analyticAt 0) (ratShiftPolyDen_eval_zero R hden)

private lemma iteratedDeriv_paraOneQuot_eq {R : RatFunc ℂ} {γ : ℂ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ) (k : ℕ) :
    iteratedDeriv k (paraOneQuot R γ) 0 / k.factorial =
      iteratedDeriv (k + 1) (ValueDistribution.evalRatFunc R) γ / (k + 1).factorial := by
  let Φ := paraOneQuot R γ
  let F : ℂ → ℂ := fun u ↦ ValueDistribution.evalRatFunc R (γ + u) - γ
  have hΦ : AnalyticAt ℂ Φ 0 := analyticAt_paraOneQuot hden
  have hF : AnalyticAt ℂ F 0 :=
    ((analyticAt_evalRatFunc hden).comp_of_eq (analyticAt_const.add analyticAt_id)
      (add_zero γ)).sub analyticAt_const
  let p_mul : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦
      if n = 0 then 0 else iteratedDeriv (n - 1) Φ 0 / (n - 1).factorial
  have hp_mul : HasFPowerSeriesAt (fun u ↦ u * Φ u) p_mul 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hasFPowerSeriesAt_iff.mp hΦ.hasFPowerSeriesAt] with z hz
    rw [zero_add] at hz
    have hmul : HasSum (fun n ↦ z ^ (n + 1) * (iteratedDeriv n Φ 0 / n.factorial))
        (z * Φ z) := by
      refine (hz.mul_left z).congr_fun fun n ↦ ?_
      rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, pow_succ']
      ring
    rw [zero_add, ← hasSum_nat_add_iff' (f := fun n ↦ z ^ n • p_mul.coeff n) 1]
    have h0 : z ^ 0 • p_mul.coeff 0 = 0 := by
      dsimp [p_mul]
      rw [FormalMultilinearSeries.coeff_ofScalars]
      simp
    rw [Finset.sum_range_one, h0, sub_zero]
    refine hmul.congr_fun fun n ↦ ?_
    dsimp [p_mul]
    rw [FormalMultilinearSeries.coeff_ofScalars]
    simp
  have hev : (fun u ↦ u * Φ u) =ᶠ[𝓝 0] F := by
    have hcont : ContinuousAt (fun u ↦ (ratShiftPolyDen R γ).eval u) 0 :=
      (ratShiftPolyDen R γ).continuous.continuousAt
    filter_upwards [hcont.eventually_ne (ratShiftPolyDen_eval_zero R hden)] with u hu
    exact mul_paraOneQuot_eq hden hfix hu
  have heq_series := hp_mul.eq_formalMultilinearSeries_of_eventually hF.hasFPowerSeriesAt hev
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p (k + 1) (fun _ ↦ 1))
    heq_series
  simp only [p_mul, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcoeff
  have hF_deriv : iteratedDeriv (k + 1) F 0 =
      iteratedDeriv (k + 1) (ValueDistribution.evalRatFunc R) γ := by
    have hcd : ContDiffAt ℂ (k + 1) (fun u ↦ ValueDistribution.evalRatFunc R (γ + u)) 0 :=
      ((analyticAt_evalRatFunc hden).comp_of_eq (analyticAt_const.add analyticAt_id)
        (add_zero γ)).contDiffAt
    have hc : ContDiffAt ℂ (k + 1) (fun _ : ℂ ↦ γ) 0 :=
      (analyticAt_const (𝕜 := ℂ) (x := (0 : ℂ)) (v := γ)).contDiffAt
    have hsub : iteratedDeriv (k + 1) F 0 =
        iteratedDeriv (k + 1) (fun u ↦ ValueDistribution.evalRatFunc R (γ + u)) 0 -
        iteratedDeriv (k + 1) (fun _ : ℂ ↦ γ) 0 :=
      iteratedDeriv_sub hcd hc
    rw [hsub, iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      sub_zero, iteratedDeriv_comp_const_add]
    dsimp only
    rw [add_zero]
  rwa [hF_deriv] at hcoeff

private lemma paraOneQ_eval_zero {R : RatFunc ℂ} {γ : ℂ} (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (ValueDistribution.evalRatFunc R) γ = 1) :
    paraOneQ R γ 0 = 1 := by
  have h0 := iteratedDeriv_paraOneQuot_eq hden hfix 0
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
    iteratedDeriv_one, Nat.factorial_one, hderiv] at h0
  simpa [paraOneQ_def, mul_zero] using h0

private lemma hasDerivAt_paraOneQ_zero {R : RatFunc ℂ} {γ : ℂ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0) :
    HasDerivAt (paraOneQ R γ) (-1) 0 := by
  have hΦ : AnalyticAt ℂ (paraOneQuot R γ) 0 := analyticAt_paraOneQuot hden
  have h1 := iteratedDeriv_paraOneQuot_eq hden hfix 1
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
    Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h1
  have hlin : HasDerivAt (fun s : ℂ ↦ paraOneScale R γ * s) (paraOneScale R γ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (paraOneScale R γ)
  have hcomp : HasDerivAt (paraOneQ R γ)
      (deriv (paraOneQuot R γ) 0 * paraOneScale R γ) 0 := by
    have hdef : paraOneQ R γ = fun s ↦ paraOneQuot R γ (paraOneScale R γ * s) :=
      funext (paraOneQ_def R γ)
    rw [hdef]
    exact (hΦ.differentiableAt.hasDerivAt).comp_of_eq 0 hlin (mul_zero _).symm
  have hval : deriv (paraOneQuot R γ) 0 * paraOneScale R γ = -1 := by
    rw [h1, paraOneScale_def]
    field_simp [hderiv2]
  rwa [hval] at hcomp

private lemma exists_radius_paraOnePsi {R : RatFunc ℂ} {γ : ℂ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (ValueDistribution.evalRatFunc R) γ = 1)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0) :
    ∃ rQ > (0 : ℝ),
      (∀ s ∈ Metric.ball (0 : ℂ) rQ,
        R.denom.eval (γ + paraOneScale R γ * s) ≠ 0 ∧
        (ratShiftPolyDen R γ).eval (paraOneScale R γ * s) ≠ 0 ∧
        paraOneQ R γ s ≠ 0) ∧
      AnalyticOnNhd ℂ (paraOnePsi R γ) (Metric.ball 0 rQ) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) rQ, s ≠ 0 →
        ValueDistribution.evalRatFunc R (γ + paraOneScale R γ * s) ≠ γ ∧
        paraOneScale R γ / (ValueDistribution.evalRatFunc R (γ + paraOneScale R γ * s) - γ) =
          s⁻¹ + 1 + paraOneBeta R γ * s + s ^ 2 * paraOnePsi R γ s) := by
  let a₁ := paraOneScale R γ
  let c₁ := paraOneBeta R γ
  let ψ := paraOnePsi R γ
  have ha₁ : a₁ ≠ 0 := paraOneScale_ne_zero hderiv2
  have hQ0 : paraOneQ R γ 0 = 1 := paraOneQ_eval_zero hden hfix hderiv
  have hQ_an0 : AnalyticAt ℂ (paraOneQ R γ) 0 := by
    have hdef : paraOneQ R γ = fun s ↦ paraOneQuot R γ (a₁ * s) := funext (paraOneQ_def R γ)
    rw [hdef]
    exact (analyticAt_paraOneQuot hden).comp_of_eq (analyticAt_const.mul analyticAt_id)
      (mul_zero _)
  have hcont_denR : ContinuousAt (fun s : ℂ ↦ R.denom.eval (γ + a₁ * s)) 0 :=
    (R.denom.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
  have hcont_denS : ContinuousAt (fun s : ℂ ↦ (ratShiftPolyDen R γ).eval (a₁ * s)) 0 :=
    ((ratShiftPolyDen R γ).continuous.comp (continuous_const.mul continuous_id)).continuousAt
  have hev := (hcont_denR.eventually_ne (by simpa [mul_zero] using hden)).and
    ((hcont_denS.eventually_ne (by simpa [mul_zero] using ratShiftPolyDen_eval_zero R hden)).and
      (hQ_an0.continuousAt.eventually_ne (show paraOneQ R γ 0 ≠ 0 by simp [hQ0])))
  obtain ⟨rQ, hrQ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) rQ,
      R.denom.eval (γ + a₁ * s) ≠ 0 ∧ (ratShiftPolyDen R γ).eval (a₁ * s) ≠ 0 ∧
        paraOneQ R γ s ≠ 0 := fun s hs ↦
    hball (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
  have hQ_an : AnalyticOnNhd ℂ (paraOneQ R γ) (Metric.ball 0 rQ) := fun s hs ↦ by
    have hdef : paraOneQ R γ =
        fun u ↦ ((ratShiftPolyNum R γ).divX.eval (a₁ * u)) /
          ((ratShiftPolyDen R γ).eval (a₁ * u)) :=
      funext fun u ↦ (paraOneQ_def R γ u).trans (paraOneQuot_def R γ (a₁ * u))
    rw [hdef]
    have hnum : AnalyticAt ℂ (fun u ↦ (ratShiftPolyNum R γ).divX.eval (a₁ * u)) s :=
      ((ratShiftPolyNum R γ).divX.differentiable.analyticAt _).comp_of_eq
        (analyticAt_const.mul analyticAt_id) rfl
    have hdenS : AnalyticAt ℂ (fun u ↦ (ratShiftPolyDen R γ).eval (a₁ * u)) s :=
      ((ratShiftPolyDen R γ).differentiable.analyticAt _).comp_of_eq
        (analyticAt_const.mul analyticAt_id) rfl
    exact hnum.div hdenS (hmem s hs).2.1
  let G : ℂ → ℂ := fun s ↦ (paraOneQ R γ s)⁻¹ - (1 + s)
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 rQ) := fun s hs ↦
    ((hQ_an s hs).inv (hmem s hs).2.2).sub (analyticAt_const.add analyticAt_id)
  have hPsi_an : AnalyticOnNhd ℂ ψ (Metric.ball 0 rQ) := ((hG_an.dslope 0).dslope 0).dslope 0
  have hG0 : G 0 = 0 := by simp [G, hQ0]
  have hderivG0 : deriv G 0 = 0 := by
    have hdinv : HasDerivAt (fun s ↦ (paraOneQ R γ s)⁻¹) 1 0 := by
      convert (hasDerivAt_paraOneQ_zero hden hfix hderiv2).inv
        (show paraOneQ R γ 0 ≠ 0 by simp [hQ0]) using 1
      rw [hQ0]; norm_num
    have hdlin : HasDerivAt (fun s : ℂ ↦ 1 + s) 1 0 :=
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add (hasDerivAt_id (0 : ℂ))).congr_deriv (by norm_num)
    exact ((hdinv.sub hdlin).deriv).trans (by norm_num)
  have hinv_eq : ∀ s : ℂ,
      (paraOneQ R γ s)⁻¹ = 1 + s + c₁ * s ^ 2 + s ^ 3 * ψ s := fun s ↦ by
    have h1 : G s = s * dslope G 0 s := by
      have h := (sub_smul_dslope G 0 s).symm
      rwa [hG0, sub_zero, sub_zero, smul_eq_mul] at h
    have h2 : dslope G 0 s = s * paraOnePhi R γ s := by
      have hG1_0 : dslope G 0 0 = 0 := by rw [dslope_same, hderivG0]
      have h := (sub_smul_dslope (dslope G 0) 0 s).symm
      rw [hG1_0, sub_zero, sub_zero, smul_eq_mul] at h
      rw [paraOnePhi_def]; exact h
    have h3 : paraOnePhi R γ s - c₁ = s * ψ s := by
      have h := (sub_smul_dslope (paraOnePhi R γ) 0 s).symm
      rwa [sub_zero, smul_eq_mul] at h
    dsimp [G] at h1
    linear_combination h1 + s * h2 + s ^ 2 * h3
  refine ⟨rQ, hrQ, hmem, hPsi_an, fun s hs hs0 ↦ ?_⟩
  have hmul : (a₁ * s) * paraOneQ R γ s =
      ValueDistribution.evalRatFunc R (γ + a₁ * s) - γ := by
    rw [paraOneQ_def]
    exact mul_paraOneQuot_eq hden hfix (hmem s hs).2.1
  have hdiff_ne : ValueDistribution.evalRatFunc R (γ + a₁ * s) - γ ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero (mul_ne_zero ha₁ hs0) (hmem s hs).2.2
  refine ⟨sub_ne_zero.mp hdiff_ne, ?_⟩
  rw [← hmul]
  have hdiv : a₁ / ((a₁ * s) * paraOneQ R γ s) = s⁻¹ * (paraOneQ R γ s)⁻¹ := by
    field_simp [ha₁, hs0, (hmem s hs).2.2]
  rw [hdiv, hinv_eq s]
  field_simp [hs0]
  ring

end ParabolicOneTaylor

section BanachOperatorAndEstimates

private lemma real_log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
  rw [Real.log_rpow hx_pos] at h1
  rw [le_div_iff₀ hε]
  linarith

private lemma exists_lipschitz_on_closedBall {f : ℂ → ℂ} {c : ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R)) (hrR : r < R) :
    ∃ L ≥ (0 : ℝ), ∀ z₁ ∈ Metric.closedBall c r, ∀ z₂ ∈ Metric.closedBall c r,
      ‖f z₁ - f z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  have hsub : Metric.closedBall c r ⊆ Metric.ball c R := Metric.closedBall_subset_ball hrR
  have hdiff : ∀ x ∈ Metric.closedBall c r, DifferentiableAt ℂ f x :=
    fun x hx ↦ (hf x (hsub hx)).differentiableAt
  have hcont_deriv : ContinuousOn (deriv f) (Metric.closedBall c r) := fun x hx ↦
    (hf x (hsub hx)).deriv.continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := isCompact_closedBall c r |>.exists_bound_of_continuousOn hcont_deriv
  refine ⟨max 0 L, le_max_left _ _, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hconv : Convex ℝ (Metric.closedBall c r) := convex_closedBall c r
  have hdiff_R : ∀ x ∈ Metric.closedBall c r, DifferentiableAt ℝ f x :=
    fun x hx ↦ (hdiff x hx).restrictScalars ℝ
  have hbound : ∀ x ∈ Metric.closedBall c r, ‖fderiv ℝ f x‖ ≤ max 0 L := fun x hx ↦ by
    have hfderiv_eq : fderiv ℝ f x =
        ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv f x)).restrictScalars ℝ :=
      ((hdiff x hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hfderiv_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 L) fun v ↦ ?_
    simpa [smul_eq_mul, norm_mul, mul_comm ‖v‖] using
      mul_le_mul_of_nonneg_right ((hL x hx).trans (le_max_right 0 L)) (norm_nonneg v)
  simpa [norm_sub_rev] using
    hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_R hbound hz₂ hz₁

private noncomputable def paraOneQTerm (R : RatFunc ℂ) (γ α : ℂ) (w u : ℂ) : ℂ :=
  α + paraOneBeta R γ * leftLog w + u

private noncomputable def paraOneFErr (R : RatFunc ℂ) (γ α : ℂ) (w u : ℂ) : ℂ :=
  let c₁ := paraOneBeta R γ;
  let q := paraOneQTerm R γ α w u;
  let v := w + q;
  (-c₁) * (Complex.log (1 + w⁻¹) - w⁻¹) - c₁ * (q / (w * v)) +
    (paraOnePsi R γ v⁻¹) / (v ^ 2)

private noncomputable def paraOneTOp (R : RatFunc ℂ) (γ α : ℂ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W (z - ((k + 1 : ℕ) : ℂ)))

private lemma paraOneFErr_eq_sub_model {R : RatFunc ℂ} {γ α : ℂ} {w u : ℂ}
    (hw : w.re < -1) (hv : w + paraOneQTerm R γ α w u ≠ 0) :
    let c₁ := paraOneBeta R γ
    let v := w + paraOneQTerm R γ α w u
    paraOneFErr R γ α w u =
      (v + 1 + c₁ * v⁻¹ + v⁻¹ ^ 2 * paraOnePsi R γ v⁻¹) -
        ((w + 1) + α + c₁ * leftLog (w + 1)) - u := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  simp only [paraOneFErr, paraOneQTerm]
  have hlog : leftLog (w + 1) = leftLog w + Complex.log (1 + w⁻¹) := by
    linear_combination leftLog_add_one_sub hw
  rw [hlog]
  set c₁ := paraOneBeta R γ
  set q := α + c₁ * leftLog w + u
  have hv' : w + q ≠ 0 := hv
  have hid : -(c₁ * (Complex.log (1 + w⁻¹) - w⁻¹)) - c₁ * (q / (w * (w + q))) =
      c₁ * (w + q)⁻¹ - c₁ * Complex.log (1 + w⁻¹) := by
    field_simp [hw0, hv']
    ring
  rw [neg_mul, hid]
  field_simp [hv']
  ring

private structure ParaOneData (R : RatFunc ℂ) (γ α : ℂ) (δ : ℝ) where
  rQ : ℝ
  hrQ : 0 < rQ
  Mψ : ℝ
  hMψ : 0 ≤ Mψ
  Lψ : ℝ
  hLψ : 0 ≤ Lψ
  ρ₀ : ℝ
  hρ₀_ge : 4 ≤ ρ₀
  Kδ : ℝ
  hKδ_nn : 0 ≤ Kδ
  hKδ_sum : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4))
  hKδ_eq : Kδ = ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4)
  Klip : ℝ
  hKlip_nn : 0 ≤ Klip
  hKlip_sum : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  hKlip_eq : Klip = ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  hden_ball : ∀ s ∈ Metric.ball (0 : ℂ) rQ,
    R.denom.eval (γ + paraOneScale R γ * s) ≠ 0 ∧
    (ratShiftPolyDen R γ).eval (paraOneScale R γ * s) ≠ 0 ∧
    paraOneQ R γ s ≠ 0
  hψ_an : AnalyticOnNhd ℂ (paraOnePsi R γ) (Metric.ball 0 rQ)
  hψ_bound : ∀ s ∈ Metric.closedBall (0 : ℂ) (rQ / 2), ‖paraOnePsi R γ s‖ ≤ Mψ
  hψ_lip : ∀ s₁ ∈ Metric.closedBall (0 : ℂ) (rQ / 2),
    ∀ s₂ ∈ Metric.closedBall (0 : ℂ) (rQ / 2),
      ‖paraOnePsi R γ s₁ - paraOnePsi R γ s₂‖ ≤ Lψ * ‖s₁ - s₂‖
  htaylor : ∀ s ∈ Metric.ball (0 : ℂ) rQ, s ≠ 0 →
    ValueDistribution.evalRatFunc R (γ + paraOneScale R γ * s) ≠ γ ∧
    paraOneScale R γ / (ValueDistribution.evalRatFunc R (γ + paraOneScale R γ * s) - γ) =
      s⁻¹ + 1 + paraOneBeta R γ * s + s ^ 2 * paraOnePsi R γ s
  hrQ_thresh : 4 / rQ ≤ ρ₀
  hq_thresh : ∀ x : ℝ, ρ₀ ≤ x →
    ‖α‖ + ‖paraOneBeta R γ‖ * (Real.log x + 3 * Real.pi / 2) + 1 ≤ x ^ (δ / 2)
  hself_thresh : (3 * ‖paraOneBeta R γ‖ + 4 * Mψ) * Kδ * ρ₀ ^ (-δ / 4) ≤ 1 / 2
  hlip_thresh : (4 * ‖paraOneBeta R γ‖ + 16 * Mψ + 16 * Lψ) * Klip * ρ₀ ^ (-1 / 2 : ℝ) ≤ 1 / 2

private lemma exists_paraOneData {R : RatFunc ℂ} {γ : ℂ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (ValueDistribution.evalRatFunc R) γ = 1)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0)
    (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ) :
    Nonempty (ParaOneData R γ α δ) := by
  obtain ⟨rQ, hrQ, hden_ball, hψ_an, htaylor⟩ :=
    exists_radius_paraOnePsi hden hfix hderiv hderiv2
  obtain ⟨Mψ_raw, hMψ_raw⟩ :=
    isCompact_closedBall (0 : ℂ) (rQ / 2) |>.exists_bound_of_continuousOn
      (hψ_an.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hrQ)))
  set Mψ := max 0 Mψ_raw
  obtain ⟨Lψ, hLψ, hψ_lip⟩ := exists_lipschitz_on_closedBall hψ_an (half_lt_self hrQ)
  have hKδ_sum : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4)) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
  have hKlip_sum : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num)).comp_injective Nat.succ_injective
  set Kδ := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4)
  set Klip := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  set C₀ := ‖α‖ + ‖paraOneBeta R γ‖ * (3 * Real.pi / 2) + 1 + ‖paraOneBeta R γ‖ / (δ / 4)
  set Cself := 3 * ‖paraOneBeta R γ‖ + 4 * Mψ
  set Clip := 4 * ‖paraOneBeta R γ‖ + 16 * Mψ + 16 * Lψ
  set ρ₀ := max 4 (max (4 / rQ) (max ((max C₀ 1) ^ (4 / δ))
    (max ((2 * Cself * Kδ) ^ (4 / δ)) ((2 * Clip * Klip) ^ 2))))
  have hρ₀_ge : 4 ≤ ρ₀ := le_max_left _ _
  have hρ₀_pos : 0 < ρ₀ := by linarith
  have hrpow_cancel : ∀ y : ℝ, 0 ≤ y → y = (y ^ (4 / δ)) ^ (δ / 4) := fun y hy ↦ by
    rw [← Real.rpow_mul hy, show (4 / δ) * (δ / 4) = 1 by field_simp [hδ0.ne'], Real.rpow_one]
  have hq_thresh : ∀ x : ℝ, ρ₀ ≤ x →
      ‖α‖ + ‖paraOneBeta R γ‖ * (Real.log x + 3 * Real.pi / 2) + 1 ≤ x ^ (δ / 2) := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hlog := real_log_le_rpow_div hx1 (show 0 < δ / 4 by linarith)
    have hr1 : 1 ≤ x ^ (δ / 4) := Real.one_le_rpow hx1 (by linarith)
    have hx_ρ₁ : (max C₀ 1) ^ (4 / δ) ≤ x := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
    have hC₀_le : C₀ ≤ x ^ (δ / 4) := (le_max_left C₀ 1).trans
      ((hrpow_cancel (max C₀ 1) (by positivity)) ▸
        Real.rpow_le_rpow (by positivity) hx_ρ₁ (by linarith))
    have hmul : C₀ * x ^ (δ / 4) ≤ x ^ (δ / 2) := by
      have hexp : x ^ (δ / 4) * x ^ (δ / 4) = x ^ (δ / 2) := by
        rw [← Real.rpow_add hx_pos, show δ / 4 + δ / 4 = δ / 2 by ring]
      exact (mul_le_mul_of_nonneg_right hC₀_le (by positivity)).trans_eq hexp
    calc
      ‖α‖ + ‖paraOneBeta R γ‖ * (Real.log x + 3 * Real.pi / 2) + 1
          ≤ ‖α‖ + ‖paraOneBeta R γ‖ * (x ^ (δ / 4) / (δ / 4) + 3 * Real.pi / 2) + 1 := by
        gcongr
      _ = (‖α‖ + ‖paraOneBeta R γ‖ * (3 * Real.pi / 2) + 1) * 1 +
            (‖paraOneBeta R γ‖ / (δ / 4)) * x ^ (δ / 4) := by ring
      _ ≤ (‖α‖ + ‖paraOneBeta R γ‖ * (3 * Real.pi / 2) + 1) * x ^ (δ / 4) +
            (‖paraOneBeta R γ‖ / (δ / 4)) * x ^ (δ / 4) := by gcongr
      _ = C₀ * x ^ (δ / 4) := by dsimp [C₀]; ring
      _ ≤ x ^ (δ / 2) := hmul
  have hself_thresh : Cself * Kδ * ρ₀ ^ (-δ / 4) ≤ 1 / 2 := by
    have hρ₂ : (2 * Cself * Kδ) ^ (4 / δ) ≤ ρ₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hle : 2 * Cself * Kδ ≤ ρ₀ ^ (δ / 4) :=
      (hrpow_cancel (2 * Cself * Kδ) (by positivity)) ▸
        Real.rpow_le_rpow (by positivity) hρ₂ (by linarith)
    rw [show -δ / 4 = -(δ / 4) by ring, Real.rpow_neg hρ₀_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hρ₀_pos _)]
    linarith
  have hlip_thresh : Clip * Klip * ρ₀ ^ (-1 / 2 : ℝ) ≤ 1 / 2 := by
    have hρ₃ : (2 * Clip * Klip) ^ 2 ≤ ρ₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hle : 2 * Clip * Klip ≤ ρ₀ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Clip * Klip), Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (by positivity) hρ₃ (by norm_num)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hρ₀_pos.le,
      ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hρ₀_pos _)]
    linarith
  exact ⟨{
    rQ := rQ, hrQ := hrQ, Mψ := Mψ, hMψ := le_max_left _ _, Lψ := Lψ, hLψ := hLψ, ρ₀ := ρ₀,
    hρ₀_ge := hρ₀_ge, Kδ := Kδ, hKδ_nn := tsum_nonneg fun _ ↦ by positivity,
    hKδ_sum := hKδ_sum, hKδ_eq := rfl, Klip := Klip,
    hKlip_nn := tsum_nonneg fun _ ↦ by positivity, hKlip_sum := hKlip_sum, hKlip_eq := rfl,
    hden_ball := hden_ball, hψ_an := hψ_an,
    hψ_bound := fun s hs ↦ (hMψ_raw s hs).trans (le_max_right _ _), hψ_lip := hψ_lip,
    htaylor := htaylor, hrQ_thresh := le_trans (le_max_left _ _) (le_max_right _ _),
    hq_thresh := hq_thresh, hself_thresh := hself_thresh, hlip_thresh := hlip_thresh }⟩

private lemma paraOneData_step_bounds {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ)
    {w u : ℂ} (hw : w ∈ negHalfPlane D.ρ₀) (hu : ‖u‖ ≤ ‖w‖ ^ (-1 + δ)) :
    2 < ‖w‖ ∧ w ≠ 0 ∧ w.re < -1 ∧
      ‖paraOneQTerm R γ α w u‖ ≤ ‖w‖ ^ (δ / 2) ∧
      ‖paraOneQTerm R γ α w u‖ ≤ (1 / 2 : ℝ) * ‖w‖ ∧
      (1 / 2 : ℝ) * ‖w‖ ≤ ‖w + paraOneQTerm R γ α w u‖ ∧
      w + paraOneQTerm R γ α w u ≠ 0 ∧
      (w + paraOneQTerm R γ α w u)⁻¹ ∈ Metric.closedBall (0 : ℂ) (D.rQ / 2) ∧
      ‖paraOneFErr R γ α w u‖ ≤ (3 * ‖paraOneBeta R γ‖ + 4 * D.Mψ) * ‖w‖ ^ (-2 + δ / 2) := by
  have hMψ := D.hMψ
  have hw_gt : D.ρ₀ < ‖w‖ := norm_gt_of_mem_negHalfPlane (by linarith [D.hρ₀_ge]) hw
  have hw_ge4 : 4 ≤ ‖w‖ := by linarith [D.hρ₀_ge]
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw1 : 1 ≤ ‖w‖ := by linarith
  have hw_re : w.re < -1 := by rw [mem_negHalfPlane_iff] at hw; linarith [D.hρ₀_ge]
  have hu1 : ‖u‖ ≤ 1 := hu.trans (Real.rpow_le_one_of_one_le_of_nonpos hw1 (by linarith))
  have hq_rpow : ‖paraOneQTerm R γ α w u‖ ≤ ‖w‖ ^ (δ / 2) := by
    have hlog := norm_leftLog_le (by linarith : w.re < 0) hw1
    have htri : ‖paraOneQTerm R γ α w u‖ ≤
        ‖α‖ + ‖paraOneBeta R γ‖ * (Real.log ‖w‖ + 3 * Real.pi / 2) + 1 := by
      dsimp [paraOneQTerm]
      have h1 := norm_add_le (α + paraOneBeta R γ * leftLog w) u
      have h2 := norm_add_le α (paraOneBeta R γ * leftLog w)
      rw [norm_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left hlog (norm_nonneg (paraOneBeta R γ))
      linarith
    exact htri.trans (D.hq_thresh ‖w‖ hw_gt.le)
  have hq_half : ‖paraOneQTerm R γ α w u‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    have h2_le : (2 : ℝ) ≤ ‖w‖ ^ (1 - δ / 2) :=
      (show (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) by norm_num) ▸
        (Real.rpow_le_rpow (by norm_num) hw_ge4 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hw1 (by linarith))
    have hmul : 2 * ‖w‖ ^ (δ / 2) ≤ ‖w‖ :=
      (mul_le_mul_of_nonneg_right h2_le (by positivity)).trans_eq
        (by rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one])
    linarith
  have hv_half : (1 / 2 : ℝ) * ‖w‖ ≤ ‖w + paraOneQTerm R γ α w u‖ := by
    have h1 := norm_sub_norm_le w (-paraOneQTerm R γ α w u)
    rw [sub_neg_eq_add, norm_neg] at h1; linarith
  have hv0 : w + paraOneQTerm R γ α w u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv_inv_mem : (w + paraOneQTerm R γ α w u)⁻¹ ∈ Metric.closedBall (0 : ℂ) (D.rQ / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    have h2 : ‖w + paraOneQTerm R γ α w u‖⁻¹ ≤ 2 / ‖w‖ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h3 : 2 / ‖w‖ ≤ D.rQ / 2 := by
      have h4 := D.hrQ_thresh.trans hw_gt.le
      rw [div_le_iff₀ D.hrQ] at h4
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact h2.trans h3
  have hlog_err : ‖Complex.log (1 + w⁻¹) - w⁻¹‖ ≤ ‖w‖ ^ (-2 : ℝ) := by
    have hwinv_half : ‖w⁻¹‖ ≤ 1 / 2 := by
      rw [norm_inv, inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    have hbd := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hwinv_half (by norm_num))
    have h1 : (1 - ‖w⁻¹‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : ‖w⁻¹‖ ^ 2 * (1 - ‖w⁻¹‖)⁻¹ / 2 ≤ ‖w⁻¹‖ ^ 2 := by nlinarith [sq_nonneg ‖w⁻¹‖]
    have h3 : ‖w⁻¹‖ ^ 2 = ‖w‖ ^ (-2 : ℝ) := by
      rw [norm_inv, inv_pow, Real.rpow_neg (by linarith), Real.rpow_two]
    linarith
  have hrpow_mono : ‖w‖ ^ (-2 : ℝ) ≤ ‖w‖ ^ (-2 + δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
  have hterm1 : ‖(-paraOneBeta R γ) * (Complex.log (1 + w⁻¹) - w⁻¹)‖ ≤
      ‖paraOneBeta R γ‖ * ‖w‖ ^ (-2 + δ / 2) := by
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (hlog_err.trans hrpow_mono) (norm_nonneg _)
  have hterm2 : ‖paraOneBeta R γ * (paraOneQTerm R γ α w u /
      (w * (w + paraOneQTerm R γ α w u)))‖ ≤
      2 * ‖paraOneBeta R γ‖ * ‖w‖ ^ (-2 + δ / 2) := by
    rw [norm_mul, norm_div, norm_mul]
    have hden_ge : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ‖w‖ * ‖w + paraOneQTerm R γ α w u‖ := by
      nlinarith [norm_nonneg w]
    have hdiv : ‖paraOneQTerm R γ α w u‖ / (‖w‖ * ‖w + paraOneQTerm R γ α w u‖) ≤
        2 * ‖w‖ ^ (-2 + δ / 2) := by
      rw [div_le_iff₀ (mul_pos (by linarith) (norm_pos_iff.mpr hv0))]
      have hpow : ‖w‖ ^ (δ / 2) = (2 * ‖w‖ ^ (-2 + δ / 2)) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by
        rw [← Real.rpow_two ‖w‖,
          show (2 * ‖w‖ ^ (-2 + δ / 2)) * ((1 / 2 : ℝ) * ‖w‖ ^ (2 : ℝ)) =
            ‖w‖ ^ (-2 + δ / 2) * ‖w‖ ^ (2 : ℝ) by ring,
          ← Real.rpow_add (by linarith)]
        congr 1; ring
      calc
        ‖paraOneQTerm R γ α w u‖ ≤ ‖w‖ ^ (δ / 2) := hq_rpow
        _ = (2 * ‖w‖ ^ (-2 + δ / 2)) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := hpow
        _ ≤ (2 * ‖w‖ ^ (-2 + δ / 2)) * (‖w‖ * ‖w + paraOneQTerm R γ α w u‖) := by gcongr
    have hmul := mul_le_mul_of_nonneg_left hdiv (norm_nonneg (paraOneBeta R γ))
    linarith
  have hterm3 : ‖paraOnePsi R γ (w + paraOneQTerm R γ α w u)⁻¹ /
      (w + paraOneQTerm R γ α w u) ^ 2‖ ≤ 4 * D.Mψ * ‖w‖ ^ (-2 + δ / 2) := by
    rw [norm_div, norm_pow]
    have hden_ge : (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ‖w + paraOneQTerm R γ α w u‖ ^ 2 := by
      nlinarith [norm_nonneg w, hv_half]
    have hinv_le : (‖w + paraOneQTerm R γ α w u‖ ^ 2)⁻¹ ≤ 4 * ‖w‖ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv0) 2) (by positivity)]
      linarith
    calc
      ‖paraOnePsi R γ (w + paraOneQTerm R γ α w u)⁻¹‖ / ‖w + paraOneQTerm R γ α w u‖ ^ 2
          = ‖paraOnePsi R γ (w + paraOneQTerm R γ α w u)⁻¹‖ *
              (‖w + paraOneQTerm R γ α w u‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ D.Mψ * (4 * ‖w‖ ^ (-2 : ℝ)) :=
        mul_le_mul (D.hψ_bound _ hv_inv_mem) hinv_le (by positivity) hMψ
      _ ≤ D.Mψ * (4 * ‖w‖ ^ (-2 + δ / 2)) := by gcongr
      _ = 4 * D.Mψ * ‖w‖ ^ (-2 + δ / 2) := by ring
  refine ⟨by linarith, hw0, hw_re, hq_rpow, hq_half, hv_half, hv0, hv_inv_mem, ?_⟩
  have htri : ‖paraOneFErr R γ α w u‖ ≤
      ‖(-paraOneBeta R γ) * (Complex.log (1 + w⁻¹) - w⁻¹)‖ +
      ‖paraOneBeta R γ * (paraOneQTerm R γ α w u / (w * (w + paraOneQTerm R γ α w u)))‖ +
      ‖paraOnePsi R γ (w + paraOneQTerm R γ α w u)⁻¹ /
        (w + paraOneQTerm R γ α w u) ^ 2‖ := by
    dsimp [paraOneFErr]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

private lemma paraOneData_lip_bound {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ)
    {w u₁ u₂ : ℂ} (hw : w ∈ negHalfPlane D.ρ₀)
    (hu₁ : ‖u₁‖ ≤ ‖w‖ ^ (-1 + δ)) (hu₂ : ‖u₂‖ ≤ ‖w‖ ^ (-1 + δ)) :
    ‖paraOneFErr R γ α w u₁ - paraOneFErr R γ α w u₂‖ ≤
      (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ := by
  have hMψ := D.hMψ
  have hLψ := D.hLψ
  obtain ⟨hw2, hw0, _, _, _, hv₁_half, hv₁0, hv₁_mem, _⟩ :=
    paraOneData_step_bounds hδ0 hδ1 D hw hu₁
  obtain ⟨_, _, _, _, _, hv₂_half, hv₂0, hv₂_mem, _⟩ :=
    paraOneData_step_bounds hδ0 hδ1 D hw hu₂
  set c₁ := paraOneBeta R γ
  set v₁ := w + paraOneQTerm R γ α w u₁
  set v₂ := w + paraOneQTerm R γ α w u₂
  have hv_diff : v₁ - v₂ = u₁ - u₂ := by simp only [v₁, v₂, paraOneQTerm]; ring
  have hrew : paraOneFErr R γ α w u₁ - paraOneFErr R γ α w u₂ =
      c₁ * (v₁⁻¹ - v₂⁻¹) +
      ((v₁ ^ 2)⁻¹ - (v₂ ^ 2)⁻¹) * paraOnePsi R γ v₁⁻¹ +
      (v₂ ^ 2)⁻¹ * (paraOnePsi R γ v₁⁻¹ - paraOnePsi R γ v₂⁻¹) := by
    have h1 : paraOneQTerm R γ α w u₁ / (w * v₁) = w⁻¹ - v₁⁻¹ := by
      have hq : paraOneQTerm R γ α w u₁ = v₁ - w := by dsimp [v₁]; ring
      rw [hq]; field_simp [hw0, hv₁0]
    have h2 : paraOneQTerm R γ α w u₂ / (w * v₂) = w⁻¹ - v₂⁻¹ := by
      have hq : paraOneQTerm R γ α w u₂ = v₂ - w := by dsimp [v₂]; ring
      rw [hq]; field_simp [hw0, hv₂0]
    simp only [paraOneFErr]
    change ((-c₁) * (Complex.log (1 + w⁻¹) - w⁻¹) -
        c₁ * (paraOneQTerm R γ α w u₁ / (w * v₁)) + paraOnePsi R γ v₁⁻¹ / v₁ ^ 2) -
      ((-c₁) * (Complex.log (1 + w⁻¹) - w⁻¹) -
        c₁ * (paraOneQTerm R γ α w u₂ / (w * v₂)) + paraOnePsi R γ v₂⁻¹ / v₂ ^ 2) = _
    rw [h1, h2]
    ring
  have hv₁_norm : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁0
  have hv₂_norm : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂0
  have hinv_diff : ‖v₁⁻¹ - v₂⁻¹‖ ≤ 4 * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ := by
    have heq : v₁⁻¹ - v₂⁻¹ = -(v₁ - v₂) / (v₁ * v₂) := by field_simp [hv₁0, hv₂0]; ring
    rw [heq, norm_div, norm_neg, norm_mul, hv_diff, div_le_iff₀ (mul_pos hv₁_norm hv₂_norm)]
    have hden_ge : (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ‖v₁‖ * ‖v₂‖ := by nlinarith
    have hrpow : (4 * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖) * ((1 / 4 : ℝ) * ‖w‖ ^ 2) = ‖u₁ - u₂‖ := by
      rw [← Real.rpow_two ‖w‖, Real.rpow_neg (by linarith)]
      have hne : ‖w‖ ^ (2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    calc
      ‖u₁ - u₂‖ = (4 * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖) * ((1 / 4 : ℝ) * ‖w‖ ^ 2) := hrpow.symm
      _ ≤ (4 * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖) * (‖v₁‖ * ‖v₂‖) := by gcongr
  have hterm1 : ‖c₁ * (v₁⁻¹ - v₂⁻¹)‖ ≤ 4 * ‖c₁‖ * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hinv_diff (norm_nonneg _)).trans_eq (by ring)
  have hsq_diff : ‖(v₁ ^ 2)⁻¹ - (v₂ ^ 2)⁻¹‖ ≤ 16 * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ := by
    rw [← inv_pow, ← inv_pow,
      show v₁⁻¹ ^ 2 - v₂⁻¹ ^ 2 = (v₁⁻¹ - v₂⁻¹) * (v₁⁻¹ + v₂⁻¹) by ring, norm_mul]
    have h1 : ‖v₁⁻¹‖ ≤ 2 / ‖w‖ := by
      rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hv₁_norm (by linarith)]; linarith
    have h2 : ‖v₂⁻¹‖ ≤ 2 / ‖w‖ := by
      rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hv₂_norm (by linarith)]; linarith
    have hsum : ‖v₁⁻¹ + v₂⁻¹‖ ≤ 4 :=
      (norm_add_le _ _).trans ((add_le_add h1 h2).trans
        (by rw [← add_div, div_le_iff₀ (by linarith)]; linarith))
    exact (mul_le_mul hinv_diff hsum (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : ‖((v₁ ^ 2)⁻¹ - (v₂ ^ 2)⁻¹) * paraOnePsi R γ v₁⁻¹‖ ≤
      16 * D.Mψ * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ := by
    rw [norm_mul]
    exact (mul_le_mul hsq_diff (D.hψ_bound _ hv₁_mem) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hterm3 : ‖(v₂ ^ 2)⁻¹ * (paraOnePsi R γ v₁⁻¹ - paraOnePsi R γ v₂⁻¹)‖ ≤
      16 * D.Lψ * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ := by
    rw [norm_mul]
    have hv₂_inv_le : ‖(v₂ ^ 2)⁻¹‖ ≤ 4 := by
      rw [norm_inv, norm_pow, inv_eq_one_div, div_le_iff₀ (pow_pos hv₂_norm 2)]
      nlinarith [show (1 : ℝ) ≤ ‖w‖ ^ 2 by nlinarith]
    have hpsi := (D.hψ_lip _ hv₁_mem _ hv₂_mem).trans (mul_le_mul_of_nonneg_left hinv_diff hLψ)
    exact (mul_le_mul hv₂_inv_le hpsi (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hrew]
  have htri : ‖c₁ * (v₁⁻¹ - v₂⁻¹) + ((v₁ ^ 2)⁻¹ - (v₂ ^ 2)⁻¹) * paraOnePsi R γ v₁⁻¹ +
      (v₂ ^ 2)⁻¹ * (paraOnePsi R γ v₁⁻¹ - paraOnePsi R γ v₂⁻¹)‖ ≤
      ‖c₁ * (v₁⁻¹ - v₂⁻¹)‖ + ‖((v₁ ^ 2)⁻¹ - (v₂ ^ 2)⁻¹) * paraOnePsi R γ v₁⁻¹‖ +
        ‖(v₂ ^ 2)⁻¹ * (paraOnePsi R γ v₁⁻¹ - paraOnePsi R γ v₂⁻¹)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsum_le := add_le_add (add_le_add hterm1 hterm2) hterm3
  have hrhs : 4 * ‖c₁‖ * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ + 16 * D.Mψ * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ +
      16 * D.Lψ * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ =
      (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) * ‖w‖ ^ (-2 : ℝ) * ‖u₁ - u₂‖ := by
    dsimp [c₁]; ring
  exact htri.trans (hsum_le.trans_eq hrhs)

private lemma paraOneData_series_self_bound {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ)
    {W : ℂ → ℂ} {z : ℂ} (hz : z ∈ negHalfPlane D.ρ₀)
    (hW : ∀ k : ℕ, ‖W (z - ((k + 1 : ℕ) : ℂ))‖ ≤ ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ (-1 + δ)) :
    let term := fun k : ℕ ↦
      paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W (z - ((k + 1 : ℕ) : ℂ)))
    (∀ k : ℕ, ‖term k‖ ≤ (3 * ‖paraOneBeta R γ‖ + 4 * D.Mψ) * ‖z‖ ^ (-(1 - 3 * δ / 4)) *
      (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4))) ∧
    Summable term ∧
    ‖∑' k : ℕ, term k‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ (-1 + δ) := by
  intro term
  have hMψ := D.hMψ
  have hKδ := D.hKδ_nn
  have hρ₀_nn : 0 ≤ D.ρ₀ := by linarith [D.hρ₀_ge]
  have hz_gt : D.ρ₀ < ‖z‖ := norm_gt_of_mem_negHalfPlane hρ₀_nn hz
  have hz_pos : 0 < ‖z‖ := by linarith [D.hρ₀_ge]
  have hz_re : z.re < 0 := by rw [mem_negHalfPlane_iff] at hz; linarith [D.hρ₀_ge]
  set e : ℝ := 2 - δ / 2
  have he_pos : 0 < e := by dsimp [e]; linarith
  set p : ℝ := (1 - 3 * δ / 4) / e
  set q : ℝ := (1 + δ / 4) / e
  have hp_nn : 0 ≤ p := div_nonneg (by linarith) he_pos.le
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) he_pos.le
  have hpq : p + q = 1 := by
    dsimp [p, q, e]; rw [← add_div, show (1 - 3 * δ / 4) + (1 + δ / 4) = 2 - δ / 2 by ring,
      div_self he_pos.ne']
  have hpe : p * e = 1 - 3 * δ / 4 := div_mul_cancel₀ _ he_pos.ne'
  have hqe : q * e = 1 + δ / 4 := div_mul_cancel₀ _ he_pos.ne'
  have hterm_k : ∀ k : ℕ, ‖term k‖ ≤
      (3 * ‖paraOneBeta R γ‖ + 4 * D.Mψ) * ‖z‖ ^ (-(1 - 3 * δ / 4)) *
        (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4)) := fun k ↦ by
    have hzk := sub_nat_mem_negHalfPlane hz (k + 1)
    have hstep := (paraOneData_step_bounds hδ0 hδ1 D hzk (hW k)).2.2.2.2.2.2.2.2
    have hgeom := norm_sub_nat_ge_geom hz_re (k + 1) (by omega) hp_nn hq_nn hpq
    have hpow_ge : ‖z‖ ^ (1 - 3 * δ / 4) * ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4) ≤
        ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ e := by
      have h1 := Real.rpow_le_rpow (by positivity) hgeom he_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hz_pos.le, ← Real.rpow_mul (by positivity), hpe, hqe] at h1
      exact h1
    have hzk_pos : 0 < ‖z - ((k + 1 : ℕ) : ℂ)‖ := by
      have hzk_gt := norm_gt_of_mem_negHalfPlane hρ₀_nn hzk
      linarith [D.hρ₀_ge]
    have hinv_le : ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ (-e) ≤
        ‖z‖ ^ (-(1 - 3 * δ / 4)) * (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4)) := by
      rw [Real.rpow_neg hzk_pos.le, Real.rpow_neg hz_pos.le, one_div, ← mul_inv_rev, mul_comm]
      exact inv_anti₀ (by positivity) hpow_ge
    rw [show -2 + δ / 2 = -e by dsimp [e]; ring] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq (by ring))
  have hs_norm : Summable (fun k : ℕ ↦ ‖term k‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_k (D.hKδ_sum.mul_left _)
  refine ⟨hterm_k, .of_norm hs_norm, ?_⟩
  have htsum : ‖∑' k : ℕ, term k‖ ≤
      (3 * ‖paraOneBeta R γ‖ + 4 * D.Mψ) * ‖z‖ ^ (-(1 - 3 * δ / 4)) * D.Kδ := by
    refine (norm_tsum_le_tsum_norm hs_norm).trans
      ((hs_norm.tsum_le_tsum hterm_k (D.hKδ_sum.mul_left _)).trans_eq ?_)
    rw [tsum_mul_left, D.hKδ_eq]
  have hpow_split : ‖z‖ ^ (-(1 - 3 * δ / 4)) = ‖z‖ ^ (-δ / 4) * ‖z‖ ^ (-1 + δ) := by
    rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hpow_le : ‖z‖ ^ (-δ / 4) ≤ D.ρ₀ ^ (-δ / 4) := by
    rw [show (-δ / 4 : ℝ) = -(δ / 4) by ring, Real.rpow_neg hz_pos.le,
      Real.rpow_neg (by linarith [D.hρ₀_ge])]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [D.hρ₀_ge]) _)
      (Real.rpow_le_rpow (by linarith [D.hρ₀_ge]) hz_gt.le (by linarith))
  calc
    ‖∑' k : ℕ, term k‖
        ≤ (3 * ‖paraOneBeta R γ‖ + 4 * D.Mψ) * D.Kδ * ‖z‖ ^ (-δ / 4) * ‖z‖ ^ (-1 + δ) := by
      rw [hpow_split] at htsum; linarith
    _ ≤ (3 * ‖paraOneBeta R γ‖ + 4 * D.Mψ) * D.Kδ * D.ρ₀ ^ (-δ / 4) * ‖z‖ ^ (-1 + δ) := by
      gcongr
    _ ≤ (1 / 2 : ℝ) * ‖z‖ ^ (-1 + δ) :=
      mul_le_mul_of_nonneg_right D.hself_thresh (Real.rpow_nonneg (norm_nonneg _) _)

private lemma paraOneData_series_lip_bound {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ)
    {W₁ W₂ : ℂ → ℂ} {z : ℂ} (hz : z ∈ negHalfPlane D.ρ₀)
    (hW₁ : ∀ k : ℕ, ‖W₁ (z - ((k + 1 : ℕ) : ℂ))‖ ≤ ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ (-1 + δ))
    (hW₂ : ∀ k : ℕ, ‖W₂ (z - ((k + 1 : ℕ) : ℂ))‖ ≤ ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ (-1 + δ))
    {d : ℝ} (hd : 0 ≤ d)
    (hdiff : ∀ k : ℕ, ‖W₁ (z - ((k + 1 : ℕ) : ℂ)) - W₂ (z - ((k + 1 : ℕ) : ℂ))‖ ≤ d) :
    ‖paraOneTOp R γ α W₁ z - paraOneTOp R γ α W₂ z‖ ≤ (1 / 2 : ℝ) * d := by
  have hMψ := D.hMψ
  have hLψ := D.hLψ
  have hKlip := D.hKlip_nn
  have hs1 := (paraOneData_series_self_bound hδ0 hδ1 D hz hW₁).2.1
  have hs2 := (paraOneData_series_self_bound hδ0 hδ1 D hz hW₂).2.1
  rw [paraOneTOp, paraOneTOp, ← hs1.tsum_sub hs2]
  have hρ₀_nn : 0 ≤ D.ρ₀ := by linarith [D.hρ₀_ge]
  have hz_gt : D.ρ₀ < ‖z‖ := norm_gt_of_mem_negHalfPlane hρ₀_nn hz
  have hz_pos : 0 < ‖z‖ := by linarith [D.hρ₀_ge]
  have hz_re : z.re < 0 := by rw [mem_negHalfPlane_iff] at hz; linarith [D.hρ₀_ge]
  have hdiff_k : ∀ k : ℕ,
      ‖paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W₁ (z - ((k + 1 : ℕ) : ℂ))) -
        paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W₂ (z - ((k + 1 : ℕ) : ℂ)))‖ ≤
        (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) * ‖z‖ ^ (-1 / 2 : ℝ) * d *
          (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := fun k ↦ by
    have hzk := sub_nat_mem_negHalfPlane hz (k + 1)
    have hlip := paraOneData_lip_bound hδ0 hδ1 D hzk (hW₁ k) (hW₂ k)
    have hgeom := norm_sub_nat_ge_geom hz_re (k + 1) (by omega)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    have hpow_ge : ‖z‖ ^ (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ 2 := by
      have h1 := Real.rpow_le_rpow (by positivity) hgeom (by norm_num : (0 : ℝ) ≤ 2)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hz_pos.le, ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
        show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num, Real.rpow_two] at h1
      exact h1
    have hzk_pos : 0 < ‖z - ((k + 1 : ℕ) : ℂ)‖ := by
      have hzk_gt := norm_gt_of_mem_negHalfPlane hρ₀_nn hzk
      linarith [D.hρ₀_ge]
    have hinv_le : ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ (-2 : ℝ) ≤
        ‖z‖ ^ (-1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
      have h1 : (‖z - ((k + 1 : ℕ) : ℂ)‖ ^ 2)⁻¹ ≤
          (‖z‖ ^ (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hpow_ge
      rw [mul_inv] at h1
      rw [Real.rpow_neg hzk_pos.le, Real.rpow_two, one_div,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz_pos.le]
      exact h1
    calc
      ‖paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W₁ (z - ((k + 1 : ℕ) : ℂ))) -
          paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W₂ (z - ((k + 1 : ℕ) : ℂ)))‖
          ≤ (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) *
            ‖z - ((k + 1 : ℕ) : ℂ)‖ ^ (-2 : ℝ) * d :=
        hlip.trans (mul_le_mul_of_nonneg_left (hdiff k) (by positivity))
      _ ≤ (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) *
            (‖z‖ ^ (-1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) * d := by gcongr
      _ = (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) * ‖z‖ ^ (-1 / 2 : ℝ) * d *
            (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by ring
  have hs_norm : Summable (fun k : ℕ ↦
      ‖paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W₁ (z - ((k + 1 : ℕ) : ℂ))) -
        paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W₂ (z - ((k + 1 : ℕ) : ℂ)))‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_k (D.hKlip_sum.mul_left _)
  refine (norm_tsum_le_tsum_norm hs_norm).trans
    ((hs_norm.tsum_le_tsum hdiff_k (D.hKlip_sum.mul_left _)).trans ?_)
  rw [tsum_mul_left, ← D.hKlip_eq]
  have hz_rpow : ‖z‖ ^ (-1 / 2 : ℝ) ≤ D.ρ₀ ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
      Real.rpow_neg (by linarith [D.hρ₀_ge])]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [D.hρ₀_ge]) _)
      (Real.rpow_le_rpow (by linarith [D.hρ₀_ge]) hz_gt.le (by norm_num))
  calc
    (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) * ‖z‖ ^ (-1 / 2 : ℝ) * d * D.Klip
        = (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) * D.Klip *
            ‖z‖ ^ (-1 / 2 : ℝ) * d := by ring
    _ ≤ (4 * ‖paraOneBeta R γ‖ + 16 * D.Mψ + 16 * D.Lψ) * D.Klip *
          D.ρ₀ ^ (-1 / 2 : ℝ) * d := by gcongr
    _ ≤ (1 / 2 : ℝ) * d := mul_le_mul_of_nonneg_right D.hlip_thresh hd

private lemma paraOne_fixedPoint_eqOn {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ)
    {U : Set ℂ} (hU_sub : U ⊆ negHalfPlane D.ρ₀) (hU_shift : ∀ z ∈ U, ∀ k : ℕ, z - k ∈ U)
    {W₁ W₂ : ℂ → ℂ} (hW₁_cont : ContinuousOn W₁ U) (hW₂_cont : ContinuousOn W₂ U)
    (hW₁_b : ∀ z ∈ U, ‖W₁ z‖ ≤ ‖z‖ ^ (-1 + δ))
    (hW₂_b : ∀ z ∈ U, ‖W₂ z‖ ≤ ‖z‖ ^ (-1 + δ))
    (hW₁_fix : ∀ z ∈ U, W₁ z = paraOneTOp R γ α W₁ z)
    (hW₂_fix : ∀ z ∈ U, W₂ z = paraOneTOp R γ α W₂ z) :
    Set.EqOn W₁ W₂ U := by
  have hbd : ∀ {W : ℂ → ℂ}, (∀ z ∈ U, ‖W z‖ ≤ ‖z‖ ^ (-1 + δ)) →
      ∀ x y : U, dist (W x.1) (W y.1) ≤ 2 := fun {W} hW x y ↦ by
    have hle : ∀ z : U, ‖W z.1‖ ≤ 1 := fun z ↦ by
      have hz_gt := norm_gt_of_mem_negHalfPlane (by linarith [D.hρ₀_ge]) (hU_sub z.2)
      exact (hW z.1 z.2).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [D.hρ₀_ge]) (by linarith))
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hle x) (hle y)).trans_eq (by norm_num))
  let f₁ : U →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ W₁ z.1, hW₁_cont.comp_continuous continuous_subtype_val fun z ↦ z.2⟩
    2 (hbd hW₁_b)
  let f₂ : U →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ W₂ z.1, hW₂_cont.comp_continuous continuous_subtype_val fun z ↦ z.2⟩
    2 (hbd hW₂_b)
  have hdist : dist f₁ f₂ ≤ 1 / 2 * dist f₁ f₂ := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z ↦ ?_
    change dist (W₁ z.1) (W₂ z.1) ≤ 1 / 2 * dist f₁ f₂
    rw [dist_eq_norm, hW₁_fix z.1 z.2, hW₂_fix z.1 z.2]
    refine paraOneData_series_lip_bound hδ0 hδ1 D (hU_sub z.2)
      (fun k ↦ hW₁_b _ (hU_shift z.1 z.2 (k + 1)))
      (fun k ↦ hW₂_b _ (hU_shift z.1 z.2 (k + 1))) dist_nonneg fun k ↦ ?_
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := f₁) (g := f₂)
      ⟨_, hU_shift z.1 z.2 (k + 1)⟩
  have hfeq : f₁ = f₂ := dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  exact fun z hz ↦ congrArg (fun f : U →ᵇ ℂ ↦ f ⟨z, hz⟩) hfeq

private lemma paraOne_halfPlane_fixedPoint {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ) :
    ∃ W : ℂ → ℂ,
      AnalyticOnNhd ℂ W (negHalfPlane D.ρ₀) ∧
      (∀ z ∈ negHalfPlane D.ρ₀, ‖W z‖ ≤ ‖z‖ ^ (-1 + δ)) ∧
      (∀ z ∈ negHalfPlane D.ρ₀, W z = paraOneTOp R γ α W z) := by
  have hMψ := D.hMψ
  let U := negHalfPlane D.ρ₀
  let S : Set (U →ᵇ ℂ) := {f : U →ᵇ ℂ |
    AnalyticOnNhd ℂ (extendZero U f) U ∧ ∀ z : U, ‖f z - 0‖ ≤ ‖z.1‖ ^ (-1 + δ)}
  have hU_open : IsOpen U := isOpen_negHalfPlane D.ρ₀
  have hS_closed : IsClosed S :=
    isClosed_analytic_weighted_ball hU_open (fun _ ↦ 0) (fun z ↦ ‖z.1‖ ^ (-1 + δ))
  have hS_complete : CompleteSpace S := hS_closed.completeSpace_coe
  have hzero_mem : (0 : U →ᵇ ℂ) ∈ S := ⟨
    (analyticOnNhd_const.differentiableOn.congr fun _ hz ↦ extendZero_apply hz).analyticOnNhd
      hU_open,
    fun z ↦ by simpa using Real.rpow_nonneg (norm_nonneg z.1) (-1 + δ)⟩
  have hS_nonempty : Nonempty S := ⟨⟨0, hzero_mem⟩⟩
  have hT_map : ∀ f : S,
      AnalyticOnNhd ℂ (paraOneTOp R γ α (extendZero U f.1)) U ∧
      ∀ z ∈ U, ‖paraOneTOp R γ α (extendZero U f.1) z‖ ≤ ‖z‖ ^ (-1 + δ) := by
    intro f
    let term : ℕ → ℂ → ℂ := fun k z ↦
      paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ))
        (extendZero U f.1 (z - ((k + 1 : ℕ) : ℂ)))
    have hf_b : ∀ w ∈ U, ‖extendZero U f.1 w‖ ≤ ‖w‖ ^ (-1 + δ) := fun w hw ↦ by
      rw [extendZero_apply hw]; simpa using f.2.2 ⟨w, hw⟩
    have hterm_an : ∀ k : ℕ, AnalyticOnNhd ℂ (term k) U := fun k z hz ↦ by
      let sh : ℂ → ℂ := fun ζ ↦ ζ - ((k + 1 : ℕ) : ℂ)
      let ufn : ℂ → ℂ := fun ζ ↦ extendZero U f.1 (sh ζ)
      let qfn : ℂ → ℂ := fun ζ ↦ paraOneQTerm R γ α (sh ζ) (ufn ζ)
      let vfn : ℂ → ℂ := fun ζ ↦ sh ζ + qfn ζ
      have hzk : sh z ∈ U := sub_nat_mem_negHalfPlane hz (k + 1)
      have hsh_an : AnalyticAt ℂ sh z := analyticAt_id.sub analyticAt_const
      have hu_an : AnalyticAt ℂ ufn z := (f.2.1 _ hzk).comp_of_eq hsh_an rfl
      have hlog_an : AnalyticAt ℂ (fun ζ ↦ leftLog (sh ζ)) z :=
        (analyticOnNhd_leftLog_negHalfPlane D.ρ₀ (by linarith [D.hρ₀_ge]) _ hzk).comp_of_eq
          hsh_an rfl
      have hq_an : AnalyticAt ℂ qfn z :=
        (analyticAt_const.add (analyticAt_const.mul hlog_an)).add hu_an
      have hv_an : AnalyticAt ℂ vfn z := hsh_an.add hq_an
      obtain ⟨_, hw0, _, _, _, _, hv0, hv_inv_mem, _⟩ :=
        paraOneData_step_bounds hδ0 hδ1 D hzk (hf_b _ hzk)
      have hslit : 1 + (sh z)⁻¹ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        have hwinv : ‖(sh z)⁻¹‖ ≤ 1 / 2 := by
          have hgt := norm_gt_of_mem_negHalfPlane (by linarith [D.hρ₀_ge]) hzk
          rw [norm_inv, inv_eq_one_div, div_le_iff₀ (by linarith [D.hρ₀_ge])]
          linarith [D.hρ₀_ge]
        have habs : |((sh z)⁻¹).re| < 1 :=
          ((Complex.abs_re_le_norm _).trans hwinv).trans_lt (by norm_num)
        rw [Complex.add_re, Complex.one_re]; linarith [(abs_lt.mp habs).1]
      have h1 : AnalyticAt ℂ (fun ζ ↦ (-paraOneBeta R γ) *
          (Complex.log (1 + (sh ζ)⁻¹) - (sh ζ)⁻¹)) z :=
        analyticAt_const.mul
          (((analyticAt_clog hslit).comp_of_eq (analyticAt_const.add (hsh_an.inv hw0)) rfl).sub
            (hsh_an.inv hw0))
      have h2 : AnalyticAt ℂ (fun ζ ↦ paraOneBeta R γ * (qfn ζ / (sh ζ * vfn ζ))) z :=
        analyticAt_const.mul (hq_an.div (hsh_an.mul hv_an) (mul_ne_zero hw0 hv0))
      have h3 : AnalyticAt ℂ (fun ζ ↦ paraOnePsi R γ (vfn ζ)⁻¹ / (vfn ζ) ^ 2) z :=
        ((D.hψ_an _ (Metric.closedBall_subset_ball (half_lt_self D.hrQ) hv_inv_mem)).comp_of_eq
          (hv_an.inv hv0) rfl).div (hv_an.pow 2) (pow_ne_zero 2 hv0)
      exact ((h1.sub h2).add h3).congr (Filter.Eventually.of_forall fun ζ ↦ by
        simp only [term, paraOneFErr, sh, ufn, qfn, vfn]; rfl)
    have hM_le : ∀ k : ℕ, ∀ z ∈ U, ‖term k z‖ ≤
        (3 * ‖paraOneBeta R γ‖ + 4 * D.Mψ) * (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4)) := by
      intro k z hz
      have hser := (paraOneData_series_self_bound hδ0 hδ1 D hz
        (fun j ↦ hf_b _ (sub_nat_mem_negHalfPlane hz (j + 1)))).1 k
      have hz_gt := norm_gt_of_mem_negHalfPlane (by linarith [D.hρ₀_ge]) hz
      have hpow_le1 : ‖z‖ ^ (-(1 - 3 * δ / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [D.hρ₀_ge]) (by linarith)
      refine hser.trans ?_
      have hk_nn : 0 ≤ (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ / 4)) := by positivity
      exact (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hpow_le1 (by positivity)).trans_eq (mul_one _)) hk_nn)
    have hunif : TendstoUniformlyOn
        (fun N z ↦ ∑ k ∈ Finset.range N, term k z)
        (fun z ↦ ∑' k : ℕ, term k z) atTop U :=
      tendstoUniformlyOn_tsum_nat (D.hKδ_sum.mul_left _) hM_le
    have hsum_an : AnalyticOnNhd ℂ (fun z ↦ ∑' k : ℕ, term k z) U :=
      (TendstoUniformlyOn.differentiableOn hunif
        (Eventually.of_forall fun N ↦
          (Finset.analyticOnNhd_fun_sum _ fun k _ ↦ hterm_an k).differentiableOn)
        hU_open).analyticOnNhd hU_open
    refine ⟨hsum_an, fun z hz ↦ ?_⟩
    have hser := (paraOneData_series_self_bound hδ0 hδ1 D hz
      (fun j ↦ hf_b _ (sub_nat_mem_negHalfPlane hz (j + 1)))).2.2
    exact hser.trans (by linarith [Real.rpow_nonneg (norm_nonneg z) (-1 + δ)])
  let toS : S → S := fun f ↦ by
    let raw := paraOneTOp R γ α (extendZero U f.1)
    have hraw := hT_map f
    have hle1 : ∀ z : U, ‖raw z.1‖ ≤ 1 := fun z ↦ by
      have hz_gt := norm_gt_of_mem_negHalfPlane (by linarith [D.hρ₀_ge]) z.2
      exact (hraw.2 z.1 z.2).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [D.hρ₀_ge]) (by linarith))
    let g : U →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
      ⟨fun z ↦ raw z.1, hraw.1.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2⟩
      2 fun x y ↦ by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (hle1 x) (hle1 y)).trans_eq (by norm_num))
    refine ⟨g, ⟨(hraw.1.differentiableOn.congr fun z hz ↦ by
      rw [extendZero_apply hz]; rfl).analyticOnNhd hU_open, fun z ↦ by
        change ‖raw z.1 - 0‖ ≤ ‖z.1‖ ^ (-1 + δ); rw [sub_zero]; exact hraw.2 z.1 z.2⟩⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) toS := by
    refine ⟨by norm_num, fun f₁ f₂ ↦ ?_⟩
    change edist (toS f₁).1 (toS f₂).1 ≤ ((1 / 2 : NNReal) : ENNReal) * edist f₁.1 f₂.1
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z ↦ ?_
    change dist (paraOneTOp R γ α (extendZero U f₁.1) z.1)
      (paraOneTOp R γ α (extendZero U f₂.1) z.1) ≤ ((1 / 2 : NNReal) : ℝ) * dist f₁.1 f₂.1
    rw [dist_eq_norm]
    have hfb : ∀ (f : S) (k : ℕ), ‖extendZero U f.1 (z.1 - ((k + 1 : ℕ) : ℂ))‖ ≤
        ‖z.1 - ((k + 1 : ℕ) : ℂ)‖ ^ (-1 + δ) := fun f k ↦ by
      have hzk := sub_nat_mem_negHalfPlane z.2 (k + 1)
      rw [extendZero_apply hzk]; simpa using f.2.2 ⟨_, hzk⟩
    refine paraOneData_series_lip_bound hδ0 hδ1 D z.2 (hfb f₁) (hfb f₂) dist_nonneg fun k ↦ ?_
    have hzk := sub_nat_mem_negHalfPlane z.2 (k + 1)
    rw [extendZero_apply hzk, extendZero_apply hzk, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := f₁.1) (g := f₂.1) ⟨_, hzk⟩
  obtain ⟨w_fp, hw_fix, _⟩ := th3_1 hcontract
  let W : ℂ → ℂ := extendZero U w_fp.1
  refine ⟨W, w_fp.2.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [show W z = w_fp.1 ⟨z, hz⟩ from extendZero_apply hz]
    simpa using w_fp.2.2 ⟨z, hz⟩
  · exact (extendZero_apply hz).trans
      ((congrArg (fun f : S ↦ f.1 ⟨z, hz⟩) hw_fix).symm.trans rfl)

end BanachOperatorAndEstimates

section MainTheorems

private lemma paraOne_telescoping_fixedPoint {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0)
    {U : Set ℂ} (hU_sub : U ⊆ negHalfPlane D.ρ₀)
    (hU_shift : ∀ z ∈ U, ∀ k : ℕ, z - k ∈ U)
    {y : TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    (hy_eq : ∀ z : ℂ, y (z + 1) =
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z))
    {W : ℂ → ℂ} (hW : ∀ z ∈ U,
      ‖W z‖ ≤ ‖z‖ ^ (-1 + δ) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
      (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) *
        (1 / (γ - y.finitePart z)) =
        z + α + paraOneBeta R γ * leftLog z + W z) :
    ContinuousOn W U ∧ ∀ z ∈ U, W z = paraOneTOp R γ α W z := by
  have hρ₀_nn : 0 ≤ D.ρ₀ := by linarith [D.hρ₀_ge]
  have ha₁ : paraOneScale R γ ≠ 0 := paraOneScale_ne_zero hderiv2
  have hscale : 2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ = -paraOneScale R γ := by
    rw [paraOneScale_def]; ring
  have hW_cont : ContinuousOn W U := by
    have heq : Set.EqOn W (fun z ↦
        (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) * (1 / (γ - y.finitePart z)) -
        (z + α + paraOneBeta R γ * leftLog z)) U := fun z hz ↦ by
      linear_combination -(hW z hz).2.2.2
    have hfin_cont : ContinuousOn y.finitePart U := fun z hz ↦
      (y.continuousAt_finitePart (hW z hz).2.1).continuousWithinAt
    have hlog_cont : ContinuousOn leftLog U :=
      (analyticOnNhd_leftLog_negHalfPlane D.ρ₀ hρ₀_nn).continuousOn.mono hU_sub
    exact ((continuousOn_const.mul (continuousOn_const.div (continuousOn_const.sub hfin_cont)
      fun z hz ↦ sub_ne_zero.mpr (hW z hz).2.2.1.symm)).sub
      ((continuousOn_id.add continuousOn_const).add (continuousOn_const.mul hlog_cont))).congr heq
  refine ⟨hW_cont, fun z hz ↦ ?_⟩
  have hstep_k : ∀ k : ℕ, W (z - (k : ℂ)) - W (z - ((k + 1 : ℕ) : ℂ)) =
      paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W (z - ((k + 1 : ℕ) : ℂ))) := fun k ↦ by
    set w := z - ((k + 1 : ℕ) : ℂ)
    have hwU : w ∈ U := hU_shift z hz (k + 1)
    have heq_w1 : w + 1 = z - (k : ℂ) := by dsimp [w]; push_cast; ring
    have hw1U : w + 1 ∈ U := heq_w1 ▸ hU_shift z hz k
    obtain ⟨hWb, hyw_fin, hyw_ne, hyw_model⟩ := hW w hwU
    obtain ⟨_, hyw1_fin, hyw1_ne, hyw1_model⟩ := hW (w + 1) hw1U
    obtain ⟨_, _, hw_re, _, _, _, hv0, hv_mem, _⟩ :=
      paraOneData_step_bounds hδ0 hδ1 D (hU_sub hwU) hWb
    set v := w + paraOneQTerm R γ α w (W w)
    have hv_eq : v = (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) *
        (1 / (γ - y.finitePart w)) := by rw [hyw_model]; simp only [v, paraOneQTerm]; ring
    have hs_mem : v⁻¹ ∈ Metric.ball (0 : ℂ) D.rQ :=
      Metric.closedBall_subset_ball (half_lt_self D.hrQ) hv_mem
    have hyw_fp : y.finitePart w = γ + paraOneScale R γ * v⁻¹ := by
      rw [hscale] at hv_eq
      have hdiff_ne : y.finitePart w - γ ≠ 0 := sub_ne_zero.mpr hyw_ne
      have hdiff_ne' : γ - y.finitePart w ≠ 0 := sub_ne_zero.mpr hyw_ne.symm
      have heq : paraOneScale R γ / (y.finitePart w - γ) = v := by
        rw [hv_eq]; field_simp [hdiff_ne, hdiff_ne']; ring
      rw [← heq]; field_simp [ha₁, hdiff_ne]; ring
    have hden_w : R.denom.eval (y.finitePart w) ≠ 0 := by
      rw [hyw_fp]; exact (D.hden_ball v⁻¹ hs_mem).1
    have hy_step_fp : y.finitePart (w + 1) =
        ValueDistribution.evalRatFunc R (γ + paraOneScale R γ * v⁻¹) := by
      have h1 := hy_eq w
      rw [← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart hyw1_fin,
        ← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart hyw_fin,
        RatFunc.ratFuncEquiv_coe_eq_coe hden_w, hyw_fp] at h1
      exact OnePoint.coe_injective h1
    have htay := (D.htaylor v⁻¹ hs_mem (inv_ne_zero hv0)).2
    rw [← hy_step_fp] at htay
    have hscale_lhs : paraOneScale R γ / (y.finitePart (w + 1) - γ) =
        (w + 1) + α + paraOneBeta R γ * leftLog (w + 1) + W (w + 1) := by
      rw [← hyw1_model, hscale]
      have hdiff_ne : y.finitePart (w + 1) - γ ≠ 0 := sub_ne_zero.mpr hyw1_ne
      have hdiff_ne' : γ - y.finitePart (w + 1) ≠ 0 := sub_ne_zero.mpr hyw1_ne.symm
      field_simp [hdiff_ne, hdiff_ne']; ring
    rw [hscale_lhs, inv_inv] at htay
    have hferr := paraOneFErr_eq_sub_model (R := R) (γ := γ) (α := α) (u := W w) hw_re hv0
    dsimp only at hferr
    change _ = paraOneFErr R γ α w (W w)
    rw [hferr, ← htay, heq_w1]; ring
  have hsum_N : ∀ N : ℕ, W z - W (z - (N : ℂ)) =
      ∑ k ∈ Finset.range N,
        paraOneFErr R γ α (z - ((k + 1 : ℕ) : ℂ)) (W (z - ((k + 1 : ℕ) : ℂ))) := fun N ↦ by
    have htele := Finset.sum_range_sub' (fun k : ℕ ↦ W (z - (k : ℂ))) N
    simp only [Nat.cast_zero, sub_zero] at htele
    rw [← htele]
    exact Finset.sum_congr rfl fun k _ ↦ hstep_k k
  have hs := (paraOneData_series_self_bound hδ0 hδ1 D (hU_sub hz)
    (fun k ↦ (hW _ (hU_shift z hz (k + 1))).1)).2.1
  have hlim_W : Tendsto (fun N : ℕ ↦ W (z - (N : ℂ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_rpow : Tendsto (fun N : ℕ ↦ ((N : ℝ) - ‖z‖) ^ (-1 + δ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - δ)).comp
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := -‖z‖)))).congr fun N ↦ by
        simp [sub_eq_add_neg, add_comm]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend_rpow).2 ε hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (‖z‖ + 1)
    refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
    have hN_gt : ‖z‖ + 1 < N :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
    have hnorm_ge : (N : ℝ) - ‖z‖ ≤ ‖z - (N : ℂ)‖ := by
      simpa [Complex.norm_natCast, norm_sub_rev] using norm_sub_norm_le (N : ℂ) z
    have hdiff_nn : 0 ≤ (N : ℝ) - ‖z‖ := by linarith
    have hrpow_le : ‖z - (N : ℂ)‖ ^ (-1 + δ) ≤ ((N : ℝ) - ‖z‖) ^ (-1 + δ) := by
      rw [show (-1 + δ : ℝ) = -(1 - δ) by ring, Real.rpow_neg (norm_nonneg _),
        Real.rpow_neg hdiff_nn]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow hdiff_nn hnorm_ge (by linarith))
    rw [dist_zero_right]
    exact (((hW _ (hU_shift z hz N)).1).trans hrpow_le).trans_lt
      (hN₀ N (le_trans (le_max_left _ _) hN))
  have hlim_lhs : Tendsto (fun N : ℕ ↦ W z - W (z - (N : ℂ))) atTop (𝓝 (W z)) := by
    simpa using tendsto_const_nhds.sub hlim_W
  exact tendsto_nhds_unique (hlim_lhs.congr hsum_N) hs.hasSum.tendsto_sum_nat

private lemma paraOne_halfPlane_and_strip_construct {R : RatFunc ℂ} {γ : ℂ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (ValueDistribution.evalRatFunc R) γ = 1)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0)
    (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (D : ParaOneData R γ α δ)
      (y : TauCeti.RiemannSurface.MeromorphicFunction ℂ) (W : ℂ → ℂ),
      (∀ z : ℂ, y (z + 1) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) ∧
      AnalyticOnNhd ℂ W (negHalfPlane D.ρ₀) ∧
      (∀ z ∈ negHalfPlane D.ρ₀, W z = paraOneTOp R γ α W z) ∧
      (∀ z ∈ negHalfPlane (D.ρ₀ + 1),
        ‖W z‖ ≤ ‖z‖ ^ (-1 + δ) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
        (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) *
          (1 / (γ - y.finitePart z)) =
          z + α + paraOneBeta R γ * leftLog z + W z) := by
  obtain ⟨D⟩ := exists_paraOneData hden hfix hderiv hderiv2 α hδ0
  obtain ⟨W, hW_an, hW_b, hW_fix⟩ := paraOne_halfPlane_fixedPoint hδ0 hδ1 D
  have ha₁ : paraOneScale R γ ≠ 0 := paraOneScale_ne_zero hderiv2
  have hρ₀_nn : 0 ≤ D.ρ₀ := by linarith [D.hρ₀_ge]
  let y_tilde : ℂ → ℂ := fun z ↦ z + α + paraOneBeta R γ * leftLog z + W z
  let y₀ : ℂ → ℂ := fun z ↦ γ + paraOneScale R γ * (y_tilde z)⁻¹
  have hy_tilde_bds : ∀ z ∈ negHalfPlane D.ρ₀,
      (1 / 2 : ℝ) * ‖z‖ ≤ ‖y_tilde z‖ ∧ y_tilde z ≠ 0 ∧
      (y_tilde z)⁻¹ ∈ Metric.ball (0 : ℂ) D.rQ ∧ (y_tilde z)⁻¹ ≠ 0 := fun z hz ↦ by
    obtain ⟨_, _, _, _, _, hv_half, hv0, hv_mem, _⟩ :=
      paraOneData_step_bounds hδ0 hδ1 D hz (hW_b z hz)
    have hv_eq : y_tilde z = z + paraOneQTerm R γ α z (W z) := by
      simp only [y_tilde, paraOneQTerm]; ring
    rw [← hv_eq] at hv_half hv0 hv_mem
    exact ⟨hv_half, hv0, Metric.closedBall_subset_ball (half_lt_self D.hrQ) hv_mem,
      inv_ne_zero hv0⟩
  have hy₀_an : AnalyticOnNhd ℂ y₀ (negHalfPlane (D.ρ₀ + 1)) := fun z hz ↦ by
    have hz₀ : z ∈ negHalfPlane D.ρ₀ := negHalfPlane_mono (by linarith) hz
    have hlog_an := analyticOnNhd_leftLog_negHalfPlane D.ρ₀ hρ₀_nn z hz₀
    have hyt_an : AnalyticAt ℂ y_tilde z :=
      ((analyticAt_id.add analyticAt_const).add (analyticAt_const.mul hlog_an)).add
        (hW_an z hz₀)
    exact analyticAt_const.add (analyticAt_const.mul (hyt_an.inv (hy_tilde_bds z hz₀).2.1))
  have hy₀_eq : ∀ z ∈ negHalfPlane (D.ρ₀ + 1),
      (y₀ (z + 1) : OnePoint ℂ) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y₀ z : OnePoint ℂ) := by
    intro z hz
    have hz₀ : z ∈ negHalfPlane D.ρ₀ := negHalfPlane_mono (by linarith) hz
    have hz1 : z + 1 ∈ negHalfPlane D.ρ₀ := by
      rw [mem_negHalfPlane_iff] at hz ⊢; simp only [Complex.add_re, Complex.one_re]; linarith
    obtain ⟨_, _, hw_re, _, _, _, hv0, _, _⟩ :=
      paraOneData_step_bounds hδ0 hδ1 D hz₀ (hW_b z hz₀)
    have htsum : W (z + 1) = paraOneFErr R γ α z (W z) + paraOneTOp R γ α W z := by
      have hsum1 := (paraOneData_series_self_bound hδ0 hδ1 D hz1
        (fun k ↦ hW_b _ (sub_nat_mem_negHalfPlane hz1 (k + 1)))).2.1
      rw [hW_fix (z + 1) hz1, paraOneTOp, hsum1.tsum_eq_zero_add]
      have hshift : (∑' k : ℕ, paraOneFErr R γ α (z + 1 - ((k + 1 + 1 : ℕ) : ℂ))
          (W (z + 1 - ((k + 1 + 1 : ℕ) : ℂ)))) = paraOneTOp R γ α W z :=
        tsum_congr fun k ↦ by
          rw [show z + 1 - ((k + 1 + 1 : ℕ) : ℂ) = z - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      rw [show z + 1 - ((0 + 1 : ℕ) : ℂ) = z by simp, hshift]
    have hW_diff : W (z + 1) - W z = paraOneFErr R γ α z (W z) := by
      rw [← hW_fix z hz₀] at htsum; linear_combination htsum
    have hferr := paraOneFErr_eq_sub_model (R := R) (γ := γ) (α := α) (u := W z) hw_re hv0
    dsimp only at hferr
    have hv_eq : z + paraOneQTerm R γ α z (W z) = y_tilde z := by
      simp only [y_tilde, paraOneQTerm]; ring
    rw [hferr, hv_eq] at hW_diff
    have hyt_step : y_tilde (z + 1) =
        (y_tilde z)⁻¹⁻¹ + 1 + paraOneBeta R γ * (y_tilde z)⁻¹ +
          (y_tilde z)⁻¹ ^ 2 * paraOnePsi R γ (y_tilde z)⁻¹ := by
      dsimp [y_tilde]; rw [inv_inv]; linear_combination hW_diff
    obtain ⟨_, hyt_ne, hs_mem, hs_ne0⟩ := hy_tilde_bds z hz₀
    have hyt1_ne : y_tilde (z + 1) ≠ 0 := (hy_tilde_bds (z + 1) hz1).2.1
    have htay := (D.htaylor (y_tilde z)⁻¹ hs_mem hs_ne0).2
    rw [← hyt_step] at htay
    rw [RatFunc.ratFuncEquiv_coe_eq_coe (D.hden_ball (y_tilde z)⁻¹ hs_mem).1]
    congr 1; dsimp [y₀]
    have heval_ne : ValueDistribution.evalRatFunc R (γ + paraOneScale R γ * (y_tilde z)⁻¹) - γ ≠
        0 := sub_ne_zero.mpr (D.htaylor (y_tilde z)⁻¹ hs_mem hs_ne0).1
    have hsolve : paraOneScale R γ * (y_tilde (z + 1))⁻¹ =
        ValueDistribution.evalRatFunc R (γ + paraOneScale R γ * (y_tilde z)⁻¹) - γ := by
      rw [← htay]; field_simp [ha₁, hyt1_ne, heval_ne]
    linear_combination hsolve
  obtain ⟨y, hy_half, hy_eq⟩ :=
    exists_meromorphicFunction_autonomous_of_halfPlane R (D.ρ₀ + 1) hy₀_an hy₀_eq
  refine ⟨D, y, W, hy_eq, hW_an, hW_fix, fun z hz ↦ ?_⟩
  have hz₀ : z ∈ negHalfPlane D.ρ₀ := negHalfPlane_mono (by linarith) hz
  have hyz_coe : y z = (y₀ z : OnePoint ℂ) := hy_half z hz
  have hyz_fp : y.finitePart z = y₀ z :=
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hyz_coe
  have hyt_ne : y_tilde z ≠ 0 := (hy_tilde_bds z hz₀).2.1
  refine ⟨hW_b z hz₀, hyz_coe ▸ OnePoint.coe_ne_infty _, ?_, ?_⟩
  · rw [hyz_fp]; dsimp [y₀]; intro h
    exact (mul_ne_zero ha₁ (inv_ne_zero hyt_ne)) (by linear_combination h)
  · rw [hyz_fp, show (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) =
      -paraOneScale R γ by rw [paraOneScale_def]; ring]
    dsimp [y₀]
    rw [show γ - (γ + paraOneScale R γ * (y_tilde z)⁻¹) = -(paraOneScale R γ * (y_tilde z)⁻¹) by
      ring]
    field_simp [ha₁, hyt_ne]; rfl

private lemma paraOne_eq_of_domain_unique {R : RatFunc ℂ} {γ α : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : ParaOneData R γ α δ)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ negHalfPlane D.ρ₀)
    (hU_shift : ∀ z ∈ U, ∀ k : ℕ, z - k ∈ U)
    {y y' : TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {W : ℂ → ℂ} (hW_an : AnalyticOnNhd ℂ W (negHalfPlane D.ρ₀))
    (hW_fix : ∀ z ∈ negHalfPlane D.ρ₀, W z = paraOneTOp R γ α W z)
    (hy_model : ∀ z ∈ U,
      ‖W z‖ ≤ ‖z‖ ^ (-1 + δ) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
      (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) *
        (1 / (γ - y.finitePart z)) = z + α + paraOneBeta R γ * leftLog z + W z)
    (hy'_eq : ∀ z : ℂ, y' (z + 1) =
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y' z))
    {W' : ℂ → ℂ} (hW'_model : ∀ z ∈ U,
      ‖W' z‖ ≤ ‖z‖ ^ (-1 + δ) ∧ y' z ≠ ∞ ∧ y'.finitePart z ≠ γ ∧
      (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) *
        (1 / (γ - y'.finitePart z)) = z + α + paraOneBeta R γ * leftLog z + W' z) :
    y' = y := by
  obtain ⟨hW'_cont, hW'_fix⟩ :=
    paraOne_telescoping_fixedPoint hδ0 hδ1 D hderiv2 hU_sub hU_shift hy'_eq hW'_model
  have heqW : Set.EqOn W' W U :=
    paraOne_fixedPoint_eqOn hδ0 hδ1 D hU_sub hU_shift hW'_cont (hW_an.continuousOn.mono hU_sub)
      (fun z hz ↦ (hW'_model z hz).1) (fun z hz ↦ (hy_model z hz).1) hW'_fix
      (fun z hz ↦ hW_fix z (hU_sub hz))
  refine meromorphicFunction_eq_of_eqOn_open hU_open hU_ne fun z hz ↦ ?_
  have h1 := (hW'_model z hz).2.2.2
  rw [heqW hz] at h1
  have hinv : (1 / (γ - y'.finitePart z)) = (1 / (γ - y.finitePart z)) :=
    mul_left_cancel₀ (div_ne_zero two_ne_zero hderiv2) (h1.trans (hy_model z hz).2.2.2.symm)
  have hinv' := congrArg Inv.inv (by simpa [one_div] using hinv :
    (γ - y'.finitePart z)⁻¹ = (γ - y.finitePart z)⁻¹)
  rw [inv_inv, inv_inv] at hinv'
  have hfp_eq : y'.finitePart z = y.finitePart z := by linear_combination -hinv'
  rw [← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hW'_model z hz).2.1,
    ← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hy_model z hz).2.1, hfp_eq]

/-- Half-plane form of Theorem 2.1 for multiplicity $m = 1$: given a rational function
$R \in \mathbb{C}(X)$ with a finite parabolic fixed point $\gamma \in \mathbb{C}$ satisfying
$R(\gamma) = \gamma$, $R'(\gamma) = 1$, and $R''(\gamma) \neq 0$, together with
$\alpha \in \mathbb{C}$ and $\delta \in (0, 1)$, there exist $\rho_0 > 0$, $\beta = c_1$,
and a unique global meromorphic solution $y$ of $y(z + 1) = R(y(z))$ such that on
`negHalfPlane ρ₀` the remainder $W$ is analytic and satisfies
$\|W(z)\| \le \|z\|^{-1 + \delta}$. -/
theorem th2_1_m_eq_one_halfPlane {R : RatFunc ℂ} {γ : ℂ}
    (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (ValueDistribution.evalRatFunc R) γ = 1)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0)
    (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ρ₀ > (0 : ℝ), ∃ β : ℂ, ∃! y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (∀ z : ℂ, y (z + 1) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) ∧
      ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (negHalfPlane ρ₀) ∧
        ∀ z ∈ negHalfPlane ρ₀,
          ‖W z‖ ≤ ‖z‖ ^ (-1 + δ) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
          (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) *
            (1 / (γ - y.finitePart z)) =
            z + α + β * leftLog z + W z := by
  obtain ⟨D, y, W, hy_eq, hW_an, hW_fix, hy_half⟩ :=
    paraOne_halfPlane_and_strip_construct hden hfix hderiv hderiv2 α hδ0 hδ1
  refine ⟨D.ρ₀ + 1, by linarith [D.hρ₀_ge], paraOneBeta R γ, y,
    ⟨hy_eq, W, hW_an.mono (negHalfPlane_mono (by linarith)), hy_half⟩, ?_⟩
  rintro y' ⟨hy'_eq, W', _, hW'⟩
  exact paraOne_eq_of_domain_unique hδ0 hδ1 D hderiv2 (isOpen_negHalfPlane (D.ρ₀ + 1))
    (nonempty_negHalfPlane _) (negHalfPlane_mono (by linarith))
    (fun _ hz ↦ sub_nat_mem_negHalfPlane hz) hW_an hW_fix hy_half hy'_eq hW'

/-- Theorem 2.1 for parabolic multiplicity $m = 1$: given $R \in \mathbb{C}(X)$ with a finite
fixed point $\gamma \in \mathbb{C}$ satisfying $R(\gamma) = \gamma$, $R'(\gamma) = 1$, and
$R''(\gamma) \neq 0$, and given $\alpha \in \mathbb{C}$, $\delta \in (0, 1)$, and $\sigma > 0$,
there exist $\rho > 0$, $\beta \in \mathbb{C}$, and a unique global meromorphic solution $y$ of
$y(z + 1) = R(y(z))$ with an analytic remainder $W$ on `negStrip ρ σ` satisfying
$\|W(z)\| \le \|z\|^{-1 + \delta}$ and
$(2 / R''(\gamma))(\gamma - y(z))^{-1} = z + \alpha + \beta \log_{\mathrm{left}} z + W(z)$. -/
theorem th2_1_m_eq_one {R : RatFunc ℂ} {γ : ℂ}
    (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (ValueDistribution.evalRatFunc R) γ = 1)
    (hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ ≠ 0)
    (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ > (0 : ℝ), ∃ β : ℂ, ∃! y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (∀ z : ℂ, y (z + 1) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) ∧
      ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (negStrip ρ σ) ∧
        ∀ z ∈ negStrip ρ σ,
          ‖W z‖ ≤ ‖z‖ ^ (-1 + δ) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
          (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) γ) *
            (1 / (γ - y.finitePart z)) =
            z + α + β * leftLog z + W z := by
  obtain ⟨D, y, W, hy_eq, hW_an, hW_fix, hy_half⟩ :=
    paraOne_halfPlane_and_strip_construct hden hfix hderiv hderiv2 α hδ0 hδ1
  have hsub_half : negStrip (D.ρ₀ + 1) σ ⊆ negHalfPlane (D.ρ₀ + 1) :=
    negStrip_subset_negHalfPlane
  have hsub_D : negStrip (D.ρ₀ + 1) σ ⊆ negHalfPlane D.ρ₀ :=
    hsub_half.trans (negHalfPlane_mono (by linarith))
  refine ⟨D.ρ₀ + 1, by linarith [D.hρ₀_ge], paraOneBeta R γ, y,
    ⟨hy_eq, W, hW_an.mono hsub_D, fun z hz ↦ hy_half z (hsub_half hz)⟩, ?_⟩
  rintro y' ⟨hy'_eq, W', _, hW'⟩
  exact paraOne_eq_of_domain_unique hδ0 hδ1 D hderiv2 (isOpen_negStrip (D.ρ₀ + 1) σ)
    (nonempty_negStrip hσ) hsub_D (fun _ hz ↦ sub_nat_mem_negStrip hz) hW_an hW_fix
    (fun z hz ↦ hy_half z (hsub_half hz)) hy'_eq hW'

/-- Non-vacuity witness on $R(X) = X + X^2$ at the parabolic fixed point $\gamma = 0$: verifies
$\deg(R) = 2$, $R(0) = 0$, $R'(0) = 1$, $R''(0) = 2$, $a_1 = -1$, $\beta = 1$, and applies
`th2_1_m_eq_one` with $\alpha = 0$, $\delta = 1/2$, $\sigma = 1$. -/
theorem th2_1_m_eq_one_witness_X_add_X_sq :
    let R : RatFunc ℂ := RatFunc.X + RatFunc.X ^ 2
    2 ≤ R.sphereDegree ∧
    R.denom.eval 0 ≠ 0 ∧
    R.eval (RingHom.id ℂ) 0 = 0 ∧
    deriv (ValueDistribution.evalRatFunc R) 0 = 1 ∧
    iteratedDeriv 2 (ValueDistribution.evalRatFunc R) 0 = 2 ∧
    paraOneScale R 0 = -1 ∧
    paraOneBeta R 0 = 1 ∧
    (∃ ρ > (0 : ℝ), ∃ β : ℂ, ∃! y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (∀ z : ℂ, y (z + 1) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) ∧
      ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (negStrip ρ 1) ∧
        ∀ z ∈ negStrip ρ 1,
          ‖W z‖ ≤ ‖z‖ ^ (-1 + (1 / 2 : ℝ)) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ 0 ∧
          (2 / iteratedDeriv 2 (ValueDistribution.evalRatFunc R) 0) *
            (1 / (0 - y.finitePart z)) =
            z + 0 + β * leftLog z + W z) := by
  set R : RatFunc ℂ := RatFunc.X + RatFunc.X ^ 2
  have hR_alg : R = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X + Polynomial.X ^ 2) := by
    simp [R, map_add, map_pow]
  have hnum : R.num = Polynomial.X + Polynomial.X ^ 2 := by rw [hR_alg, RatFunc.num_algebraMap]
  have hden_poly : R.denom = 1 := by rw [hR_alg, RatFunc.denom_algebraMap]
  have hdeg : 2 ≤ R.sphereDegree := by
    have hP : R.num.natDegree = 2 := by
      rw [hnum, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simp),
        Polynomial.natDegree_X_pow]
    rw [RatFunc.sphereDegree_def, hP, hden_poly, Polynomial.natDegree_one]; norm_num
  have hden : R.denom.eval 0 ≠ 0 := by simp [hden_poly]
  have hfix : R.eval (RingHom.id ℂ) 0 = 0 := by simp [RatFunc.eval, hnum, hden_poly]
  have heval_fun : ValueDistribution.evalRatFunc R = fun z : ℂ ↦ z + z ^ 2 := by
    funext z; simp [ValueDistribution.evalRatFunc_def, hnum, hden_poly]
  have hderiv_fun : deriv (ValueDistribution.evalRatFunc R) = fun z : ℂ ↦ 1 + 2 * z := by
    funext z; rw [heval_fun]; simp [mul_comm]
  have hderiv : deriv (ValueDistribution.evalRatFunc R) 0 = 1 := by rw [hderiv_fun]; simp
  have hderiv2 : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) 0 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun]; simp
  have hderiv2_ne : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) 0 ≠ 0 := by
    rw [hderiv2]; norm_num
  have hscale : paraOneScale R 0 = -1 := by rw [paraOneScale_def, hderiv2]; norm_num
  have hbeta : paraOneBeta R 0 = 1 := by
    have hcont : ContinuousAt (fun u : ℂ ↦ (ratShiftPolyDen R 0).eval u) 0 :=
      (ratShiftPolyDen R 0).continuous.continuousAt
    have hquot_ev : paraOneQuot R 0 =ᶠ[𝓝 0] fun u : ℂ ↦ 1 + u := by
      have hne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), paraOneQuot R 0 u = 1 + u := by
        filter_upwards
          [nhdsWithin_le_nhds (hcont.eventually_ne (ratShiftPolyDen_eval_zero R hden)),
           self_mem_nhdsWithin] with u hu hu0
        have hm := mul_paraOneQuot_eq hden hfix hu
        rw [heval_fun, zero_add, sub_zero] at hm
        exact mul_left_cancel₀ hu0
          (by linear_combination hm : u * paraOneQuot R 0 u = u * (1 + u))
      rw [eventually_nhdsWithin_iff] at hne
      have h0 : paraOneQuot R 0 0 = 1 + 0 := by
        have h := iteratedDeriv_paraOneQuot_eq hden hfix 0
        simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
          iteratedDeriv_one, Nat.factorial_one, hderiv] at h
        simpa using h
      filter_upwards [hne] with u hu
      rcases eq_or_ne u 0 with rfl | hu0
      · exact h0
      · exact hu hu0
    have hQ_ev : paraOneQ R 0 =ᶠ[𝓝 0] fun s : ℂ ↦ 1 - s := by
      have ht : Tendsto (fun s : ℂ ↦ paraOneScale R 0 * s) (𝓝 0)
          (𝓝 (paraOneScale R 0 * 0)) :=
        (continuousAt_const.mul continuousAt_id).tendsto
      rw [mul_zero] at ht
      filter_upwards [ht.eventually hquot_ev] with s hs
      have hs' : paraOneQ R 0 s = 1 + paraOneScale R 0 * s := (paraOneQ_def R 0 s).trans hs
      rw [hs', hscale]; ring
    have hne1 : ∀ᶠ s : ℂ in 𝓝 0, 1 - s ≠ 0 :=
      (continuous_const.sub continuous_id).continuousAt.eventually_ne (by norm_num)
    have hG_ev : (fun s : ℂ ↦ (paraOneQ R 0 s)⁻¹ - (1 + s)) =ᶠ[𝓝 0]
        fun s : ℂ ↦ s ^ 2 / (1 - s) := by
      filter_upwards [hQ_ev, hne1] with s hs h1s
      rw [hs]; field_simp [h1s]; ring
    have hdden : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1 : ℂ) 0 :=
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))).congr_deriv (by norm_num)
    have hG1_ev : dslope (fun s : ℂ ↦ (paraOneQ R 0 s)⁻¹ - (1 + s)) 0 =ᶠ[𝓝 0]
        fun s : ℂ ↦ s / (1 - s) := by
      have hG0 : (paraOneQ R 0 0)⁻¹ - (1 + 0) = 0 := by
        simp [paraOneQ_eval_zero hden hfix hderiv]
      have hderivG0 : deriv (fun s : ℂ ↦ (paraOneQ R 0 s)⁻¹ - (1 + s)) 0 = 0 := by
        rw [hG_ev.deriv_eq]
        exact (((hasDerivAt_pow 2 (0 : ℂ)).div hdden (by norm_num)).deriv).trans (by norm_num)
      filter_upwards [hG_ev, hne1] with s hs h1s
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [dslope_same, hderivG0]; simp
      · rw [dslope_of_ne _ hs0, slope_def_field, sub_zero, hG0, sub_zero, hs]
        field_simp [hs0, h1s]
    have hPhi0 : paraOnePhi R 0 0 = 1 := by
      rw [paraOnePhi_def, dslope_same, hG1_ev.deriv_eq]
      exact (((hasDerivAt_id (0 : ℂ)).div hdden (by norm_num)).deriv).trans (by norm_num)
    rwa [paraOneBeta_def]
  exact ⟨hdeg, hden, hfix, hderiv, hderiv2, hscale, hbeta,
    th2_1_m_eq_one hden hfix hderiv hderiv2_ne 0 (by norm_num) (by norm_num) zero_lt_one⟩

end MainTheorems

end Papers.arxiv_2502_03955

end

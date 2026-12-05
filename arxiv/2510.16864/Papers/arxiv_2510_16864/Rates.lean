/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilard Csaba Laszlo, "Solving nonconvex optimization problems via a second order dynamical
system with unbounded damping", arXiv:2510.16864 (v1), https://arxiv.org/abs/2510.16864v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_16864.Convergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Łojasiewicz Convergence Rates and Regularization Exponent Transfer

Formalization of Section 5 (`Theorem \ref{th-conv-rate}` and `Corollary \ref{cuse}`) together
with the differentiable Li–Pong Theorem 3.6 exponent transfer
(`HasLojasiewiczExponentAt.regEnergy_diag`) for Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`).

## Main declarations

* `Papers.arxiv_2510_16864.HasLojasiewiczExponentAt.regEnergy_diag`:
  Li–Pong Theorem 3.6 for differentiable potentials: if `g` is differentiable on a neighborhood
  of `xBar` and satisfies `HasLojasiewiczExponentAt g xBar θ` with `θ ∈ [1 / 2, 1)`, then
  `regEnergy g` satisfies `HasLojasiewiczExponentAt (regEnergy g) (xBar, xBar) θ`.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.rate_of_regEnergy_lojasiewicz`:
  `Theorem \ref{th-conv-rate}` establishing finite-time convergence for `θ ∈ (0, 1 / 2)`,
  superlinear decay `a₁ * exp (-a₂ * t ^ 2)` for `θ = 1 / 2`, and polynomial decay
  `(a₃ * t ^ 2 + a₄) ^ (-((1 - θ) / (2 * θ - 1)))` for `θ ∈ (1 / 2, 1)`.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.rate_of_lojasiewicz`:
  `Corollary \ref{cuse}` transferring Łojasiewicz convergence rates directly from `g` for
  `θ ∈ [1 / 2, 1)`.

## Source correspondence

* `correctednewsys.tex`, Section 5:
  - `Theorem \ref{th-conv-rate}` (lines 708–801):
    `IsStrongGlobalSolution.rate_of_regEnergy_lojasiewicz` (generalizing away the redundant
    boundedness and criticality assumptions implied by `Tendsto x atTop (𝓝 xBar)` and
    `IsStrongGlobalSolution.asymptotic_regularity`).
  - Li–Pong Theorem 3.6 bridge (lines 804–805): `HasLojasiewiczExponentAt.regEnergy_diag`.
  - `Corollary \ref{cuse}` (lines 807–813): `IsStrongGlobalSolution.rate_of_lojasiewicz`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section LojasiewiczTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Li–Pong Theorem 3.6 for differentiable objectives**: if `g : H → ℝ` is differentiable near
`xBar` and satisfies the Łojasiewicz inequality at `xBar` with exponent `θ ∈ [1 / 2, 1)`, then
the regularized potential `regEnergy g` satisfies the Łojasiewicz inequality at
`WithLp.toLp 2 (xBar, xBar)` with the same exponent `θ`. -/
theorem HasLojasiewiczExponentAt.regEnergy_diag {g : H → ℝ} {xBar : H}
    (hdiff : ∀ᶠ u in 𝓝 xBar, DifferentiableAt ℝ g u)
    {θ : ℝ} (hθ : θ ∈ Ico (1 / 2 : ℝ) 1) (hloj : HasLojasiewiczExponentAt g xBar θ) :
    HasLojasiewiczExponentAt (regEnergy g) (WithLp.toLp 2 (xBar, xBar)) θ := by
  rcases hloj with ⟨hθ_oo, K, hK, ε, hε, hle⟩
  obtain ⟨r, hr, hdiff_r⟩ := Metric.eventually_nhds_iff.1 hdiff
  let ε' : ℝ := min (min ε r) (1 / 2)
  have hε' : 0 < ε' := lt_min (lt_min hε hr) (by norm_num)
  let K' : ℝ := 2 * K + (2 : ℝ) ^ (-θ)
  have hK' : 0 < K' := add_pos (mul_pos two_pos hK) (Real.rpow_pos_of_pos zero_lt_two _)
  refine ⟨hθ_oo, K', hK', ε', hε', fun z hz ↦ ?_⟩
  have hfst_le : ‖z.fst - xBar‖ ≤ ‖z - WithLp.toLp 2 (xBar, xBar)‖ := by
    have hsq : ‖z.fst - xBar‖ ^ 2 ≤ ‖z - WithLp.toLp 2 (xBar, xBar)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖z.fst - xBar‖ ^ 2 ≤ ‖z.fst - xBar‖ ^ 2 + ‖z.snd - xBar‖ ^ 2
      linarith [sq_nonneg ‖z.snd - xBar‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsnd_le : ‖z.snd - xBar‖ ≤ ‖z - WithLp.toLp 2 (xBar, xBar)‖ := by
    have hsq : ‖z.snd - xBar‖ ^ 2 ≤ ‖z - WithLp.toLp 2 (xBar, xBar)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖z.snd - xBar‖ ^ 2 ≤ ‖z.fst - xBar‖ ^ 2 + ‖z.snd - xBar‖ ^ 2
      linarith [sq_nonneg ‖z.fst - xBar‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hfst_ε : ‖z.fst - xBar‖ < ε :=
    hfst_le.trans_lt (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hfst_r : dist z.fst xBar < r := by
    rw [dist_eq_norm]
    exact hfst_le.trans_lt (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hz_diff : DifferentiableAt ℝ g z.fst := hdiff_r hfst_r
  have hdiff_le_one : ‖z.fst - z.snd‖ ≤ 1 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub z.fst xBar z.snd
    rw [norm_sub_rev xBar z.snd] at htri
    have h1 : ‖z.fst - xBar‖ < 1 / 2 := hfst_le.trans_lt (hz.trans_le (min_le_right _ _))
    have h2 : ‖z.snd - xBar‖ < 1 / 2 := hsnd_le.trans_lt (hz.trans_le (min_le_right _ _))
    linarith
  have hdiff_grad : ‖z.fst - z.snd‖ ≤ ‖gradient (regEnergy g) z‖ := by
    rw [gradient_regEnergy hz_diff]
    have hsq : ‖z.fst - z.snd‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (gradient g z.fst + (z.fst - z.snd), z.snd - z.fst) :
          WithLp 2 (H × H))‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖z.fst - z.snd‖ ^ 2 ≤
        ‖gradient g z.fst + (z.fst - z.snd)‖ ^ 2 + ‖z.snd - z.fst‖ ^ 2
      rw [norm_sub_rev z.snd z.fst]
      linarith [sq_nonneg ‖gradient g z.fst + (z.fst - z.snd)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hfst_grad : ‖gradient g z.fst + (z.fst - z.snd)‖ ≤ ‖gradient (regEnergy g) z‖ := by
    rw [gradient_regEnergy hz_diff]
    have hsq : ‖gradient g z.fst + (z.fst - z.snd)‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (gradient g z.fst + (z.fst - z.snd), z.snd - z.fst) :
          WithLp 2 (H × H))‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖gradient g z.fst + (z.fst - z.snd)‖ ^ 2 ≤
        ‖gradient g z.fst + (z.fst - z.snd)‖ ^ 2 + ‖z.snd - z.fst‖ ^ 2
      linarith [sq_nonneg ‖z.snd - z.fst‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hg_grad : ‖gradient g z.fst‖ ≤ 2 * ‖gradient (regEnergy g) z‖ := by
    have htri : ‖gradient g z.fst‖ ≤
        ‖gradient g z.fst + (z.fst - z.snd)‖ + ‖z.fst - z.snd‖ := by
      simpa using norm_sub_le (gradient g z.fst + (z.fst - z.snd)) (z.fst - z.snd)
    linarith
  have habs_le : |regEnergy g z - regEnergy g (WithLp.toLp 2 (xBar, xBar))| ≤
      |g z.fst - g xBar| + (1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2 := by
    rw [Papers.arxiv_2510_16864.regEnergy_diag, regEnergy_apply, add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2)]
  have hrpow1 : |regEnergy g z - regEnergy g (WithLp.toLp 2 (xBar, xBar))| ^ θ ≤
      |g z.fst - g xBar| ^ θ + ((1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2) ^ θ := by
    have hmono := Real.rpow_le_rpow (abs_nonneg _) habs_le hθ_oo.1.le
    have hsub := Real.rpow_add_le_add_rpow (abs_nonneg (g z.fst - g xBar))
      (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2) hθ_oo.1.le hθ_oo.2.le
    exact hmono.trans hsub
  have hterm1 : |g z.fst - g xBar| ^ θ ≤ 2 * K * ‖gradient (regEnergy g) z‖ :=
    (hle z.fst hfst_ε).trans (by
      have hm := mul_le_mul_of_nonneg_left hg_grad hK.le
      linarith)
  have hterm2 : ((1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2) ^ θ ≤
      (2 : ℝ) ^ (-θ) * ‖gradient (regEnergy g) z‖ := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast ‖z.fst - z.snd‖ 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    have hexp : ‖z.fst - z.snd‖ ^ (2 * θ) ≤ ‖z.fst - z.snd‖ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hdiff_le_one zero_le_one
        (by linarith [hθ.1])
    rw [Real.rpow_one] at hexp
    exact mul_le_mul_of_nonneg_left (hexp.trans hdiff_grad)
      (Real.rpow_nonneg zero_le_two _)
  exact hrpow1.trans (by dsimp only [K']; linarith)

end LojasiewiczTransfer

section ConvergenceRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma antitoneOn_regEnergy_trajUV_rates {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) (hbdd_g : BddBelow (range g))
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta) {u₀ v₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    AntitoneOn (fun t ↦ regEnergy g (trajUV lam gamma beta x t))
      (Ici (lyapunovStartTime t₀ beta)) := by
  obtain ⟨_, _, hH_ac, hH_deriv, _, _, _, _⟩ :=
    hx.regEnergy_properties hg hbdd_g ht₀ hlam hgamma hbeta
  simpa using ODE.antitoneOn_sub_intervalIntegral_posPart_of_ae_deriv_le (G := fun _ ↦ 0)
    hH_ac (locallyIntegrableOn_const 0)
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦
      (hH_deriv t ht).1.trans (hH_deriv t ht).2)

private lemma tendsto_trajUV_of_tendsto {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) (hbdd_g : BddBelow (range g))
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta) {u₀ v₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) {xBar : H}
    (hx_lim : Tendsto x atTop (𝓝 xBar)) :
    Tendsto (trajUV lam gamma beta x) atTop (𝓝 (WithLp.toLp 2 (xBar, xBar))) := by
  obtain ⟨_, h1_lt_t₁, hw_pos, _, _, _, _⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  obtain ⟨_, _, _, _, hdx_div_t_zero, _⟩ := hx.asymptotic_regularity hg hbdd_g ht₀ hlam hgamma
  obtain ⟨hu_diff, hv_diff⟩ :=
    tendsto_trajUV_diff_zero hw_pos (zero_lt_one.trans h1_lt_t₁) x hdx_div_t_zero
  have hu_lim : Tendsto (trajU beta x) atTop (𝓝 xBar) := by
    have h := hu_diff.add hx_lim
    rw [zero_add] at h
    exact h.congr fun t ↦ (trajU_def beta x t).symm
  have hv_lim : Tendsto (trajV lam gamma beta x) atTop (𝓝 xBar) := by
    have h := hv_diff.add hx_lim
    rw [zero_add] at h
    exact h.congr fun t ↦ (trajV_def lam gamma beta x t).symm
  have hprod := ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.tendsto
    (xBar, xBar)).comp (hu_lim.prodMk_nhds hv_lim)
  exact hprod.congr fun t ↦ (trajUV_def lam gamma beta x t).symm

/-- **Convergence rates under Łojasiewicz exponent of `regEnergy g`
(`Theorem \ref{th-conv-rate}`)**: for an `L`-smooth function `g : H → ℝ` bounded from below on
a finite-dimensional real Hilbert space `H` and any strong global solution `x` on `[t₀, ∞)`
(`t₀ > 0`, `λ > 0`, `γ > 0`) converging to `xBar`, if `regEnergy g` satisfies
`HasLojasiewiczExponentAt (regEnergy g) (xBar, xBar) θ`, then there exist `a₁, a₂, a₃, a₄, t' > 0`
such that for all `t ≥ t'`:
1. if `θ ∈ (0, 1 / 2)`, `x t = xBar` (finite-time convergence);
2. if `θ = 1 / 2`, `‖x t - xBar‖ ≤ a₁ * exp (-a₂ * t ^ 2)` (superlinear decay);
3. if `θ ∈ (1 / 2, 1)`, `‖x t - xBar‖ ≤ (a₃ * t ^ 2 + a₄) ^ (-((1 - θ) / (2 * θ - 1)))`
   (polynomial decay). -/
theorem IsStrongGlobalSolution.rate_of_regEnergy_lojasiewicz
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    {xBar : H} (hx_lim : Tendsto x atTop (𝓝 xBar))
    {θ : ℝ} (hloj : HasLojasiewiczExponentAt (regEnergy g) (WithLp.toLp 2 (xBar, xBar)) θ) :
    ∃ a₁ a₂ a₃ a₄ t' : ℝ,
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧ 0 < t' ∧
        (θ ∈ Ioo 0 (1 / 2) → ∀ t ≥ t', x t = xBar) ∧
        (θ = 1 / 2 → ∀ t ≥ t', ‖x t - xBar‖ ≤ a₁ * Real.exp (-a₂ * t ^ 2)) ∧
        (θ ∈ Ioo (1 / 2) 1 → ∀ t ≥ t',
          ‖x t - xBar‖ ≤ (a₃ * t ^ 2 + a₄) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  obtain ⟨beta, hbeta⟩ := exists_validBeta hg.nonneg hlam hgamma
  obtain ⟨ht₀₁, h1_lt_t₁, _, _, _, _, _⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  set t₁ : ℝ := lyapunovStartTime t₀ beta
  set uv : ℝ → WithLp 2 (H × H) := trajUV lam gamma beta x
  obtain ⟨_, _, hH_ac, hH_deriv, ⟨c_inf, hH_lim, _, hH_const⟩, homega_uv, hgrad_H_le, _⟩ :=
    hx.regEnergy_properties hg hbdd_g ht₀ hlam hgamma hbeta
  have hc_eq : regEnergy g (WithLp.toLp 2 (xBar, xBar)) = c_inf := by
    apply hH_const
    rw [homega_uv, mem_ofPred_eq]
    exact ⟨rfl, ODE.mem_omegaLimitSet_of_tendsto hx_lim⟩
  by_cases hcase1 : ∃ tBar ≥ t₁, regEnergy g (uv tBar) = c_inf
  · obtain ⟨tBar, htBar, heq_tBar⟩ := hcase1
    have hconst := hx.eventually_const_of_regEnergy_eq hg hbdd_g ht₀ hlam hgamma hbeta
      hH_lim htBar heq_tBar
    have hx_tBar_eq : x tBar = xBar := by
      have hlim2 : Tendsto x atTop (𝓝 (x tBar)) :=
        tendsto_const_nhds.congr'
          ((eventually_ge_atTop tBar).mono fun t ht ↦ (hconst t ht).2.2.symm)
      exact tendsto_nhds_unique hlim2 hx_lim
    have htBar_pos : 0 < tBar := zero_lt_one.trans_le (h1_lt_t₁.le.trans htBar)
    refine ⟨1, 1, 1, 1, tBar, one_pos, one_pos, one_pos, one_pos, htBar_pos, ?_, ?_, ?_⟩
    · intro _ t ht
      exact (hconst t ht).2.2.trans hx_tBar_eq
    · intro _ t ht
      have hxt : x t = xBar := (hconst t ht).2.2.trans hx_tBar_eq
      rw [hxt, sub_self, norm_zero, one_mul]
      exact (Real.exp_pos _).le
    · intro _ t ht
      have hxt : x t = xBar := (hconst t ht).2.2.trans hx_tBar_eq
      rw [hxt, sub_self, norm_zero]
      exact Real.rpow_nonneg (by positivity) _
  · push Not at hcase1
    have hanti : AntitoneOn (fun t ↦ regEnergy g (uv t)) (Ici t₁) :=
      antitoneOn_regEnergy_trajUV_rates hg hbdd_g ht₀ hlam hgamma hbeta hx
    have hgt_all : ∀ t ≥ t₁, c_inf < regEnergy g (uv t) := fun t ht ↦ by
      have hge : c_inf ≤ regEnergy g (uv t) :=
        le_of_tendsto_of_tendsto hH_lim tendsto_const_nhds
          ((eventually_ge_atTop t).mono fun s hs ↦ hanti ht (ht.trans hs) hs)
      exact lt_of_le_of_ne hge (Ne.symm (hcase1 t ht))
    rcases hloj with ⟨hθ_oo, K, hK, ε, hε, hloj_ineq⟩
    have huv_lim := tendsto_trajUV_of_tendsto hg hbdd_g ht₀ hlam hgamma hbeta hx hx_lim
    obtain ⟨t₂, ht₂⟩ := eventually_atTop.1 (huv_lim.eventually (Metric.ball_mem_nhds _ hε))
    let t' : ℝ := max t₁ t₂
    have ht'_ge_t₁ : t₁ ≤ t' := le_max_left _ _
    have ht'_ge_t₂ : t₂ ≤ t' := le_max_right _ _
    have ht'_gt_1 : 1 < t' := h1_lt_t₁.trans_le ht'_ge_t₁
    have ht'_pos : 0 < t' := zero_lt_one.trans ht'_gt_1
    have ht₀_lt_t' : t₀ < t' := ht₀₁.trans_le ht'_ge_t₁
    let η : ℝ := regEnergy g (uv t') - c_inf + 1
    have hη_pos : 0 < η := by linarith [hgt_all t' ht'_ge_t₁]
    let φ : ℝ → ℝ := TauCeti.lojasiewiczProfile K θ
    have hdes : TauCeti.IsDesingularizingOn η φ :=
      TauCeti.isDesingularizingOn_lojasiewiczProfile hη_pos hK ⟨hθ_oo.1.le, hθ_oo.2⟩
    let Φ : ℝ → ℝ := fun s ↦ φ (regEnergy g (uv s) - c_inf)
    have hkl_on : ∀ s ≥ t', c_inf < regEnergy g (uv s) ∧ regEnergy g (uv s) < c_inf + η ∧
        1 ≤ deriv φ (regEnergy g (uv s) - c_inf) * ‖gradient (regEnergy g) (uv s)‖ := by
      intro s hs
      have hgt := hgt_all s (ht'_ge_t₁.trans hs)
      have hle_t' : regEnergy g (uv s) ≤ regEnergy g (uv t') :=
        hanti ht'_ge_t₁ (ht'_ge_t₁.trans hs) hs
      have hlt : regEnergy g (uv s) < c_inf + η := by
        dsimp only [η]
        exact lt_of_le_of_lt hle_t' (by linarith)
      have hball : ‖uv s - WithLp.toLp 2 (xBar, xBar)‖ < ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using ht₂ s (ht'_ge_t₂.trans hs)
      have hpos : 0 < regEnergy g (uv s) - c_inf := sub_pos.2 hgt
      have h1 := hloj_ineq (uv s) hball
      rw [hc_eq, abs_of_pos hpos] at h1
      rw [TauCeti.deriv_lojasiewiczProfile hθ_oo.2 hpos]
      have hp_pos : 0 < (regEnergy g (uv s) - c_inf) ^ θ := Real.rpow_pos_of_pos hpos θ
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hp_pos).le
      rw [inv_mul_cancel₀ hp_pos.ne'] at hmul
      have hrew : K * (regEnergy g (uv s) - c_inf) ^ (-θ) * ‖gradient (regEnergy g) (uv s)‖ =
          ((regEnergy g (uv s) - c_inf) ^ θ)⁻¹ * (K * ‖gradient (regEnergy g) (uv s)‖) := by
        rw [Real.rpow_neg hpos.le]; ring
      refine ⟨hgt, hlt, ?_⟩
      rw [hrew]
      exact hmul
    obtain ⟨c_m, hcm_pos, c_p, hcp_pos, hratio⟩ :=
      exists_dissipation_ratio_bounds hg.nonneg ht₀ hlam hgamma hbeta
    let tot : ℝ → ℝ := fun s ↦ ‖deriv x s‖ + (1 / s) * ‖deriv (deriv x) s‖
    have htot_cont : ContinuousOn tot (Ici t') :=
      (hx.absCont_deriv.continuousOn.mono (Ici_subset_Ici.2 ht₀_lt_t'.le)).norm.add
        ((continuousOn_const.div continuousOn_id fun s hs ↦ (ht'_pos.trans_le hs).ne').mul
          ((hx.absCont_secondDeriv.continuousOn.mono (Ici_subset_Ici.2 ht₀_lt_t'.le)).norm))
    have hΦ_ac : ∀ a b : ℝ, t' ≤ a → a ≤ b → AbsolutelyContinuousOnInterval Φ a b :=
      fun a b ha hab ↦ by
        have hH_ab := hH_ac a b (ht'_ge_t₁.trans ha) hab
        have hsub_ac :
            AbsolutelyContinuousOnInterval (fun s ↦ regEnergy g (uv s) - c_inf) a b :=
          hH_ab.add (LipschitzWith.const (-c_inf)).lipschitzOnWith.absolutelyContinuousOnInterval
        exact hsub_ac.comp_of_contDiffAt fun r ⟨s, hs, hrs⟩ ↦ by
          rw [uIcc_of_le hab] at hs
          obtain ⟨hgt, hlt, _⟩ := hkl_on s (ha.trans hs.1)
          have hr_mem : r ∈ Ioo 0 η := by rw [← hrs]; exact ⟨sub_pos.2 hgt, by linarith⟩
          exact (VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hdes).contDiffAt
            (isOpen_Ioo.mem_nhds hr_mem)
    have hΦ_deriv_ae : ∀ a b : ℝ, t' ≤ a → a ≤ b →
        ∀ᵐ s ∂volume.restrict (Icc a b), deriv Φ s ≤ -c_m * tot s := by
      intro a b ha hab
      have hdiff_H : ∀ᵐ s ∂volume.restrict (Icc a b),
          DifferentiableAt ℝ (fun τ ↦ regEnergy g (uv τ)) s := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact (hH_ac a b (ht'_ge_t₁.trans ha) hab).ae_differentiableAt.mono fun s hs hsmem ↦
          hs (uIcc_of_le hab ▸ hsmem)
      filter_upwards [hdiff_H, ae_restrict_mem measurableSet_Icc] with s hs_diff hs
      have hs_t' : t' ≤ s := ha.trans hs.1
      have hs_t₁ : t₁ ≤ s := ht'_ge_t₁.trans hs_t'
      obtain ⟨hgt, hlt, hkl_s⟩ := hkl_on s hs_t'
      have hr_mem : regEnergy g (uv s) - c_inf ∈ Ioo 0 η := ⟨sub_pos.2 hgt, by linarith⟩
      have hd_φ := (hdes.differentiableAt hr_mem).hasDerivAt
      have hd_sub : HasDerivAt (fun τ ↦ regEnergy g (uv τ) - c_inf)
          (deriv (fun τ ↦ regEnergy g (uv τ)) s) s := by
        simpa using hs_diff.hasDerivAt.sub_const c_inf
      have hd_Φ : HasDerivAt Φ
          (deriv φ (regEnergy g (uv s) - c_inf) * deriv (fun τ ↦ regEnergy g (uv τ)) s) s := by
        simpa [Φ, Function.comp_def] using HasDerivAt.comp s hd_φ hd_sub
      rw [hd_Φ.deriv]
      have hdφ_pos : 0 < deriv φ (regEnergy g (uv s) - c_inf) := hdes.deriv_pos hr_mem
      have hgrad_pos : 0 < ‖gradient (regEnergy g) (uv s)‖ := by
        by_contra! hle0
        have h0 : ‖gradient (regEnergy g) (uv s)‖ = 0 := le_antisymm hle0 (norm_nonneg _)
        rw [h0, mul_zero] at hkl_s
        linarith
      have hqp_ge := hgrad_H_le s hs_t₁
      set den := gradBoundQ lam s * ‖deriv (deriv x) s‖ +
        gradBoundP L lam gamma beta s * ‖deriv x s‖
      have hden_pos : 0 < den := hgrad_pos.trans_le hqp_ge
      have hdφ_ge : 1 / den ≤ deriv φ (regEnergy g (uv s) - c_inf) := by
        rw [div_le_iff₀ hden_pos]
        calc (1 : ℝ) ≤ deriv φ (regEnergy g (uv s) - c_inf) * ‖gradient (regEnergy g) (uv s)‖ :=
              hkl_s
          _ ≤ deriv φ (regEnergy g (uv s) - c_inf) * den :=
              mul_le_mul_of_nonneg_left hqp_ge hdφ_pos.le
      obtain ⟨hdH_le, hAB_nonpos⟩ := hH_deriv s hs_t₁
      have hrat_le := (hratio s hs_t₁ ‖deriv x s‖ ‖deriv (deriv x) s‖
        (norm_nonneg _) (norm_nonneg _)).2 hden_pos
      calc deriv φ (regEnergy g (uv s) - c_inf) * deriv (fun τ ↦ regEnergy g (uv τ)) s
          ≤ deriv φ (regEnergy g (uv s) - c_inf) *
              (dissipCoeffA L lam beta s * ‖deriv (deriv x) s‖ ^ 2 +
                dissipCoeffB L lam gamma beta s * ‖deriv x s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdH_le hdφ_pos.le
        _ ≤ (1 / den) *
              (dissipCoeffA L lam beta s * ‖deriv (deriv x) s‖ ^ 2 +
                dissipCoeffB L lam gamma beta s * ‖deriv x s‖ ^ 2) :=
            mul_le_mul_of_nonpos_right hdφ_ge hAB_nonpos
        _ = -(-(dissipCoeffA L lam beta s * ‖deriv (deriv x) s‖ ^ 2 +
                dissipCoeffB L lam gamma beta s * ‖deriv x s‖ ^ 2) / den) := by ring
        _ ≤ -(c_m * tot s) := neg_le_neg hrat_le
        _ = -c_m * tot s := by ring
    have hinterval_Φ : ∀ a b : ℝ, t' ≤ a → a ≤ b → c_m * ∫ s in a..b, tot s ≤ Φ a - Φ b := by
      intro a b ha hab
      have hΦab := hΦ_ac a b ha hab
      have hint := intervalIntegral.integral_mono_ae_restrict hab hΦab.intervalIntegrable_deriv
        (((continuousOn_const.mul htot_cont).mono
          (by rw [uIcc_of_le hab]; exact fun s hs ↦ ha.trans hs.1)).neg.intervalIntegrable)
        ((hΦ_deriv_ae a b ha hab).mono fun s hs ↦ by
          change deriv Φ s ≤ -(c_m * tot s)
          linarith)
      rw [hΦab.integral_deriv_eq_sub] at hint
      change Φ b - Φ a ≤ ∫ s in a..b, -(c_m * tot s) at hint
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hint
      linarith
    have htot_int_t' : IntegrableOn tot (Ici t') := by
      have hscaled : IntegrableOn (fun s ↦ c_m * tot s) (Ici t') := by
        refine integrableOn_of_continuousOn_bdd_intervalIntegral (M := Φ t') le_rfl
          ((continuousOn_const.mul htot_cont).congr (fun _ _ ↦ rfl))
          (fun s hs ↦ by have := ht'_pos.trans_le hs; dsimp [tot]; positivity)
          (fun T hT ↦ ?_)
        rw [intervalIntegral.integral_const_mul]
        obtain ⟨hgt_end, hlt_end, _⟩ := hkl_on T hT
        have hΦ_nn : 0 ≤ Φ T := hdes.nonneg ⟨(sub_pos.2 hgt_end).le, by linarith⟩
        linarith [hinterval_Φ t' T le_rfl hT]
      simpa [IntegrableOn, inv_mul_cancel_left₀ hcm_pos.ne'] using hscaled.const_mul c_m⁻¹
    let σ : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, tot s
    have htot_nonneg : ∀ t ≥ t', 0 ≤ tot t := fun t ht ↦ by
      have := ht'_pos.trans_le ht
      dsimp [tot]
      positivity
    have hσ_nn_on : ∀ t ≥ t', 0 ≤ σ t := fun t ht ↦
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦ htot_nonneg s (ht.trans hs.le)
    have hσ_upper : ∀ t ≥ t', c_m * σ t ≤ Φ t := fun t ht ↦ by
      have htot_Ioi : IntegrableOn tot (Ioi t) :=
        htot_int_t'.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht))
      have hlim := intervalIntegral_tendsto_integral_Ioi t htot_Ioi tendsto_id
      dsimp only [id] at hlim
      refine le_of_tendsto (tendsto_const_nhds.mul hlim) ?_
      filter_upwards [eventually_ge_atTop t] with T hT
      obtain ⟨hgt_T, hlt_T, _⟩ := hkl_on T (ht.trans hT)
      have hΦ_nn : 0 ≤ Φ T := hdes.nonneg ⟨(sub_pos.2 hgt_T).le, by linarith⟩
      linarith [hinterval_Φ t T ht hT]
    have hx_le_σ : ∀ t ≥ t', ‖x t - xBar‖ ≤ σ t := fun t ht ↦ by
      have hdx_int_Ici : IntegrableOn (deriv x) (Ici t') := by
        refine htot_int_t'.mono'
          ((hx.absCont_deriv.continuousOn.mono
            (Ici_subset_Ici.2 ht₀_lt_t'.le)).aestronglyMeasurable measurableSet_Ici) ?_
        refine (ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ ?_
        have hs_pos : 0 < s := ht'_pos.trans_le hs
        have hnn : 0 ≤ (1 / s) * ‖deriv (deriv x) s‖ := by positivity
        dsimp [tot]; linarith
      have hdx_int_Ioi : IntegrableOn (deriv x) (Ioi t) :=
        hdx_int_Ici.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht))
      have hlim_int : Tendsto (fun T ↦ ∫ s in t..T, deriv x s) atTop
          (𝓝 (∫ s in Ioi t, deriv x s)) :=
        intervalIntegral_tendsto_integral_Ioi t hdx_int_Ioi tendsto_id
      have hlim_sub : Tendsto (fun T ↦ x T - x t) atTop (𝓝 (xBar - x t)) := hx_lim.sub_const (x t)
      have hlim_sub' : Tendsto (fun T ↦ ∫ s in t..T, deriv x s) atTop (𝓝 (xBar - x t)) := by
        refine hlim_sub.congr' ?_
        filter_upwards [eventually_ge_atTop t] with T hT
        exact ((hx.absCont t T (ht₀_lt_t'.le.trans ht) hT
          ).integral_deriv_eq_sub_of_finiteDimensional).symm
      have heq_int : xBar - x t = ∫ s in Ioi t, deriv x s := tendsto_nhds_unique hlim_sub' hlim_int
      have htot_Ioi : IntegrableOn tot (Ioi t) :=
        htot_int_t'.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht))
      rw [norm_sub_rev, heq_int]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae hdx_int_Ioi.norm htot_Ioi ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
      have hs_pos : 0 < s := ht'_pos.trans_le (ht.trans hs.le)
      have hnn : 0 ≤ (1 / s) * ‖deriv (deriv x) s‖ := by positivity
      dsimp [tot]; linarith
    have hσ_sub_eq : ∀ t ≥ t', σ t = σ t' - ∫ s in t'..t, tot s := fun t ht ↦ by
      have hunion : Ioc t' t ∪ Ioi t = Ioi t' := Set.Ioc_union_Ioi_eq_Ioi ht
      have htot_Ioc : IntegrableOn tot (Ioc t' t) :=
        htot_int_t'.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
      have htot_Ioi_t : IntegrableOn tot (Ioi t) :=
        htot_int_t'.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht))
      have hsum : σ t' = (∫ s in Ioc t' t, tot s) + σ t := by
        dsimp [σ]
        rw [← hunion]
        exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi htot_Ioc htot_Ioi_t
      rw [intervalIntegral.integral_of_le ht]
      linarith
    have hσ_cont : ContinuousOn σ (Ici t') := by
      intro t ht
      let B : ℝ := t + 1
      have hB : t' ≤ B := (mem_Ici.1 ht).trans (by linarith)
      have htot_Icc : IntegrableOn tot (uIcc t' B) := by
        rw [uIcc_of_le hB]
        exact (htot_cont.mono Icc_subset_Ici_self).integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval htot_Icc
      rw [uIcc_of_le hB] at hprim
      have hprim_sub : ContinuousOn (fun s ↦ σ t' - ∫ u in t'..s, tot u) (Icc t' B) :=
        continuousOn_const.sub hprim
      have hmem : Icc t' B ∈ 𝓝[Ici t'] t :=
        mem_of_superset (inter_mem_nhdsWithin (Ici t') (Iio_mem_nhds (by dsimp [B]; linarith)))
          fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      have hcongr : ContinuousOn σ (Icc t' B) :=
        hprim_sub.congr fun s hs ↦ hσ_sub_eq s hs.1
      exact (hcongr t ⟨ht, by dsimp [B]; linarith⟩).mono_of_mem_nhdsWithin hmem
    have hσ_hasDeriv : ∀ t > t', HasDerivAt σ (-tot t) t := fun t ht ↦ by
      have hII : IntervalIntegrable tot volume t' t :=
        ((htot_cont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      have hmeas : StronglyMeasurableAtFilter tot (𝓝 t) :=
        (htot_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
      have hcont_t : ContinuousAt tot t := htot_cont.continuousAt (Ici_mem_nhds ht)
      have hprim_d := (hasDerivAt_const t (σ t')).fun_sub
        (intervalIntegral.integral_hasDerivAt_right hII hmeas hcont_t)
      have hprim_d' : HasDerivAt (fun s ↦ σ t' - ∫ u in t'..s, tot u) (-tot t) t := by
        simpa using hprim_d
      exact hprim_d'.congr_of_eventuallyEq <|
        Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦ hσ_sub_eq s (mem_Ioi.1 hs).le
    let M : ℝ := c_m * (1 - θ) / K
    have hM_pos : 0 < M := div_pos (mul_pos hcm_pos (sub_pos.2 hθ_oo.2)) hK
    let q : ℝ := θ / (1 - θ)
    have hq_pos : 0 < q := div_pos hθ_oo.1 (sub_pos.2 hθ_oo.2)
    let α : ℝ := M ^ q / (K * c_p)
    have hα_pos : 0 < α := div_pos (Real.rpow_pos_of_pos hM_pos q) (mul_pos hK hcp_pos)
    have hσ_diff_ineq : ∀ t > t', deriv σ t ≤ -α * t * (σ t) ^ q := fun t ht ↦ by
      have ht_ge : t' ≤ t := ht.le
      have ht_t₁ : t₁ ≤ t := ht'_ge_t₁.trans ht_ge
      have ht_pos : 0 < t := ht'_pos.trans ht
      obtain ⟨hgt, _, _⟩ := hkl_on t ht_ge
      have hr_pos : 0 < regEnergy g (uv t) - c_inf := sub_pos.2 hgt
      have hσ_M : M * σ t ≤ (regEnergy g (uv t) - c_inf) ^ (1 - θ) := by
        have hup : c_m * σ t ≤ TauCeti.lojasiewiczProfile K θ (regEnergy g (uv t) - c_inf) :=
          hσ_upper t ht_ge
        rw [TauCeti.lojasiewiczProfile_of_pos hr_pos] at hup
        dsimp only [M]
        have h1 : c_m * (1 - θ) * σ t ≤ K * (regEnergy g (uv t) - c_inf) ^ (1 - θ) := by
          have := mul_le_mul_of_nonneg_left hup (sub_pos.2 hθ_oo.2).le
          have hrew : (1 - θ) * (K / (1 - θ) * (regEnergy g (uv t) - c_inf) ^ (1 - θ)) =
              K * (regEnergy g (uv t) - c_inf) ^ (1 - θ) := by
            have hne : 1 - θ ≠ 0 := (sub_pos.2 hθ_oo.2).ne'
            field_simp [hne]
          linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hK]
        linarith
      have hrpow_q : (M * σ t) ^ q ≤ (regEnergy g (uv t) - c_inf) ^ θ := by
        have hmono := Real.rpow_le_rpow (mul_nonneg hM_pos.le (hσ_nn_on t ht_ge)) hσ_M hq_pos.le
        have hexp : ((regEnergy g (uv t) - c_inf) ^ (1 - θ)) ^ q =
            (regEnergy g (uv t) - c_inf) ^ θ := by
          rw [← Real.rpow_mul hr_pos.le]
          have hmul : (1 - θ) * q = θ := by
            dsimp [q]; field_simp [(sub_pos.2 hθ_oo.2).ne']
          rw [hmul]
        rwa [hexp] at hmono
      have hloj_t : (regEnergy g (uv t) - c_inf) ^ θ ≤ K * (c_p / t) * tot t := by
        have hball : ‖uv t - WithLp.toLp 2 (xBar, xBar)‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using ht₂ t (ht'_ge_t₂.trans ht_ge)
        have h1 := hloj_ineq (uv t) hball
        rw [hc_eq, abs_of_pos hr_pos] at h1
        have h2 := hgrad_H_le t ht_t₁
        have h3 := (hratio t ht_t₁ ‖deriv x t‖ ‖deriv (deriv x) t‖
          (norm_nonneg _) (norm_nonneg _)).1
        have h23 : ‖gradient (regEnergy g) (uv t)‖ ≤ (c_p / t) * tot t := h2.trans h3
        calc (regEnergy g (uv t) - c_inf) ^ θ ≤ K * ‖gradient (regEnergy g) (uv t)‖ := h1
          _ ≤ K * ((c_p / t) * tot t) := mul_le_mul_of_nonneg_left h23 hK.le
          _ = K * (c_p / t) * tot t := by ring
      have hprod_tot : M ^ q * (σ t) ^ q ≤ (K * c_p / t) * tot t := by
        rw [← Real.mul_rpow hM_pos.le (hσ_nn_on t ht_ge)]
        have hrhs : K * (c_p / t) * tot t = (K * c_p / t) * tot t := by ring
        linarith
      have hdiv : α * t * (σ t) ^ q ≤ tot t := by
        have hKcp : 0 < K * c_p / t := div_pos (mul_pos hK hcp_pos) ht_pos
        have hm := mul_le_mul_of_nonneg_left hprod_tot (inv_pos.2 hKcp).le
        have hrew1 : (K * c_p / t)⁻¹ * (M ^ q * (σ t) ^ q) = α * t * (σ t) ^ q := by
          dsimp [α]; field_simp [ht_pos.ne', hK.ne', hcp_pos.ne']
        have hrew2 : (K * c_p / t)⁻¹ * ((K * c_p / t) * tot t) = tot t := by
          field_simp [hKcp.ne']
        linarith
      rw [(hσ_hasDeriv t ht).deriv]
      linarith
    let s₀ : ℝ := t' ^ 2
    have hs₀_pos : 0 < s₀ := sq_pos_of_pos ht'_pos
    let σtilde : ℝ → ℝ := fun s ↦ σ (Real.sqrt s)
    have hsqrt_ge : ∀ s ≥ s₀, t' ≤ Real.sqrt s := fun s hs ↦
      Real.sqrt_sq ht'_pos.le ▸ Real.sqrt_le_sqrt hs
    have hsqrt_gt : ∀ s > s₀, t' < Real.sqrt s := fun s hs ↦
      Real.sqrt_sq ht'_pos.le ▸ Real.sqrt_lt_sqrt (sq_nonneg t') hs
    have hσtilde_nonneg : ∀ s ≥ s₀, 0 ≤ σtilde s := fun s hs ↦
      hσ_nn_on (Real.sqrt s) (hsqrt_ge s hs)
    have hσtilde_cont : ContinuousOn σtilde (Ici s₀) :=
      hσ_cont.comp continuousOn_id.sqrt fun s hs ↦ hsqrt_ge s hs
    have hσtilde_hasDeriv : ∀ s > s₀,
        HasDerivAt σtilde (-tot (Real.sqrt s) * (1 / (2 * Real.sqrt s))) s := fun s hs ↦
      (hσ_hasDeriv (Real.sqrt s) (hsqrt_gt s hs)).comp s
        (Real.hasDerivAt_sqrt (hs₀_pos.trans hs).ne')
    have hσtilde_ac : ∀ a b : ℝ, s₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σtilde a b :=
      fun a b ha hab ↦ by
        have hsub : uIcc a b ⊆ Ici s₀ := by
          rw [uIcc_of_le hab]; exact fun s hs ↦ ha.trans hs.1
        have hderiv_cont :
            ContinuousOn (fun s ↦ -tot (Real.sqrt s) * (1 / (2 * Real.sqrt s))) (Ici s₀) := by
          have h1 : ContinuousOn (fun s ↦ -tot (Real.sqrt s)) (Ici s₀) :=
            (htot_cont.comp continuousOn_id.sqrt fun s hs ↦ hsqrt_ge s hs).neg
          have h2 : ContinuousOn (fun s ↦ 1 / (2 * Real.sqrt s)) (Ici s₀) :=
            continuousOn_const.div (continuousOn_const.mul continuousOn_id.sqrt) fun s hs ↦
              mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hs₀_pos.trans_le hs)).ne'
          exact h1.mul h2
        refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
          (s := {s₀}) (hσtilde_cont.mono hsub) (countable_singleton s₀) ?_
          (hderiv_cont.mono hsub).intervalIntegrable
        intro s hs
        have hs_s₀ : s₀ ≤ s := hsub (Ioo_subset_Icc_self hs.1)
        have hs_gt : s₀ < s := lt_of_le_of_ne hs_s₀ (Ne.symm hs.2)
        exact hσtilde_hasDeriv s hs_gt
    have hσtilde_deriv_ae : ∀ᵐ s ∂volume.restrict (Ici s₀),
        deriv σtilde s ≤ -(α / 2) * (σtilde s) ^ q := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
      have hs_gt : s₀ < s := hs
      have hsq_gt : t' < Real.sqrt s := hsqrt_gt s hs_gt
      have hsq_pos : 0 < Real.sqrt s := ht'_pos.trans hsq_gt
      rw [(hσtilde_hasDeriv s hs_gt).deriv]
      have h1 : -tot (Real.sqrt s) ≤ -α * Real.sqrt s * (σ (Real.sqrt s)) ^ q := by
        have hd := hσ_diff_ineq (Real.sqrt s) hsq_gt
        rwa [(hσ_hasDeriv (Real.sqrt s) hsq_gt).deriv] at hd
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Real.sqrt s))
      have hrew : (-α * Real.sqrt s * (σ (Real.sqrt s)) ^ q) * (1 / (2 * Real.sqrt s)) =
          -(α / 2) * (σtilde s) ^ q := by
        dsimp only [σtilde]
        field_simp [hsq_pos.ne']
      linarith
    rcases lt_trichotomy θ (1 / 2) with hlt | rfl | hgt
    · have hq_lt_one : q < 1 := by
        dsimp [q]
        rw [div_lt_one (sub_pos.2 hθ_oo.2)]
        linarith
      obtain ⟨S, hS_ge, hS_zero⟩ := ODE.exists_eq_zero_of_ae_deriv_le_neg_mul_rpow_lt_one
        hσtilde_ac hσtilde_nonneg (half_pos hα_pos) hq_lt_one hσtilde_deriv_ae
      let t_fin : ℝ := max t' (Real.sqrt S)
      have ht_fin_pos : 0 < t_fin := ht'_pos.trans_le (le_max_left _ _)
      refine ⟨1, 1, 1, 1, t_fin, one_pos, one_pos, one_pos, one_pos, ht_fin_pos, ?_, ?_, ?_⟩
      · intro _ t ht
        have ht_ge_t' : t' ≤ t := (le_max_left _ _).trans ht
        have ht_ge_sqrt : Real.sqrt S ≤ t := (le_max_right _ _).trans ht
        have hS_pos : 0 ≤ S := hs₀_pos.le.trans hS_ge
        have hS_le_tsq : S ≤ t ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg S) ht_ge_sqrt 2
          rwa [Real.sq_sqrt hS_pos] at h1
        have hσt0 : σ t = 0 := by
          have heq := hS_zero (t ^ 2) hS_le_tsq
          dsimp [σtilde] at heq
          rwa [Real.sqrt_sq (ht'_pos.le.trans ht_ge_t')] at heq
        have hle := hx_le_σ t ht_ge_t'
        rw [hσt0] at hle
        exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
      · intro heq; linarith
      · intro hgt; linarith [hgt.1]
    · have hq_eq_one : q = 1 := by dsimp [q]; norm_num
      have hσtilde_lin : ∀ᵐ s ∂volume.restrict (Ici s₀),
          deriv σtilde s ≤ -(α / 2) * σtilde s := by
        refine hσtilde_deriv_ae.mono fun s hs ↦ ?_
        rwa [hq_eq_one, Real.rpow_one] at hs
      let a₁ : ℝ := (σtilde s₀ + 1) * Real.exp ((α / 2) * s₀)
      let a₂ : ℝ := α / 2
      have ha₁_pos : 0 < a₁ :=
        mul_pos (by linarith [hσtilde_nonneg s₀ le_rfl]) (Real.exp_pos _)
      have ha₂_pos : 0 < a₂ := half_pos hα_pos
      refine ⟨a₁, a₂, 1, 1, t', ha₁_pos, ha₂_pos, one_pos, one_pos, ht'_pos, ?_, ?_, ?_⟩
      · intro hlt; linarith [hlt.2]
      · intro _ t ht
        have htsq_ge : s₀ ≤ t ^ 2 := by
          dsimp [s₀]
          exact pow_le_pow_left₀ ht'_pos.le ht 2
        have hgron := ODE.le_mul_exp_of_ae_deriv_le_neg_mul hσtilde_ac hσtilde_lin htsq_ge
        have hσeq : σ t = σtilde (t ^ 2) := by
          dsimp [σtilde]
          rw [Real.sqrt_sq (ht'_pos.le.trans ht)]
        have hexp_eq : σtilde s₀ * Real.exp (-(α / 2) * (t ^ 2 - s₀)) =
            (σtilde s₀ * Real.exp ((α / 2) * s₀)) * Real.exp (-a₂ * t ^ 2) := by
          dsimp [a₂]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        have hmul_le : (σtilde s₀ * Real.exp ((α / 2) * s₀)) * Real.exp (-a₂ * t ^ 2) ≤
            a₁ * Real.exp (-a₂ * t ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          dsimp [a₁]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        exact (hx_le_σ t ht).trans (hσeq.symm ▸ (hgron.trans (hexp_eq.symm ▸ hmul_le)))
      · intro hgt; linarith [hgt.1]
    · have hq_gt_one : 1 < q := by
        dsimp [q]
        rw [one_lt_div (sub_pos.2 hθ_oo.2)]
        linarith
      obtain ⟨a₃, a₄, ha₃, ha₄, hpoly⟩ :=
        ODE.exists_polynomial_bound_of_ae_deriv_le_neg_mul_rpow_gt_one
          hσtilde_ac hσtilde_nonneg (half_pos hα_pos) hq_gt_one hσtilde_deriv_ae
      have hexp_eq : -(1 / (q - 1)) = -((1 - θ) / (2 * θ - 1)) := by
        dsimp [q]
        rw [ODE.neg_inv_lojasiewicz_exponent_sub_one ⟨hgt, hθ_oo.2⟩, neg_div]
      refine ⟨1, 1, a₃, a₄, t', one_pos, one_pos, ha₃, ha₄, ht'_pos, ?_, ?_, ?_⟩
      · intro hlt; linarith [hlt.2]
      · intro heq; linarith
      · intro _ t ht
        have htsq_ge : s₀ ≤ t ^ 2 := by
          dsimp [s₀]
          exact pow_le_pow_left₀ ht'_pos.le ht 2
        have hσeq : σ t = σtilde (t ^ 2) := by
          dsimp [σtilde]
          rw [Real.sqrt_sq (ht'_pos.le.trans ht)]
        have hb := (hpoly (t ^ 2) htsq_ge).2
        rw [hexp_eq] at hb
        exact (hx_le_σ t ht).trans (hσeq.symm ▸ hb)

/-- **Łojasiewicz convergence rates from the objective `g` (`Corollary \ref{cuse}`)**:
if `g : H → ℝ` is `L`-smooth and bounded from below, `x` is a strong global solution on
`[t₀, ∞)` (`t₀ > 0`, `λ > 0`, `γ > 0`) converging to `xBar`, and `g` satisfies
`HasLojasiewiczExponentAt g xBar θ` for `θ ∈ [1 / 2, 1)`, then:
1. if `θ = 1 / 2`, `‖x t - xBar‖ ≤ a₁ * exp (-a₂ * t ^ 2)` for all `t ≥ t'`;
2. if `θ ∈ (1 / 2, 1)`, `‖x t - xBar‖ ≤ (a₃ * t ^ 2 + a₄) ^ (-((1 - θ) / (2 * θ - 1)))` for all
   `t ≥ t'`. -/
theorem IsStrongGlobalSolution.rate_of_lojasiewicz
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    {xBar : H} (hx_lim : Tendsto x atTop (𝓝 xBar))
    {θ : ℝ} (hθ : θ ∈ Ico (1 / 2) 1) (hloj : HasLojasiewiczExponentAt g xBar θ) :
    ∃ a₁ a₂ a₃ a₄ t' : ℝ,
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧ 0 < t' ∧
        (θ = 1 / 2 → ∀ t ≥ t', ‖x t - xBar‖ ≤ a₁ * Real.exp (-a₂ * t ^ 2)) ∧
        (θ ∈ Ioo (1 / 2) 1 → ∀ t ≥ t',
          ‖x t - xBar‖ ≤ (a₃ * t ^ 2 + a₄) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have hdiff : ∀ᶠ u in 𝓝 xBar, DifferentiableAt ℝ g u :=
    Eventually.of_forall fun u ↦ (hg.hasFDerivAt u).differentiableAt
  obtain ⟨a₁, a₂, a₃, a₄, t', ha₁, ha₂, ha₃, ha₄, ht', _, hb, hc⟩ :=
    hx.rate_of_regEnergy_lojasiewicz hg hbdd_g ht₀ hlam hgamma hx_lim (hloj.regEnergy_diag hdiff hθ)
  exact ⟨a₁, a₂, a₃, a₄, t', ha₁, ha₂, ha₃, ha₄, ht', hb, hc⟩

end ConvergenceRates

end Papers.arxiv_2510_16864

end

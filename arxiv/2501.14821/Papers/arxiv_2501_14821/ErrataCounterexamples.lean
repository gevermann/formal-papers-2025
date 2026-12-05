module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio Diaz, Jesus Ildefonso Diaz, "A
   bang-bang optimal control for a nonlinear system modeling the Gate Control Theory of Pain",
   arXiv:2501.14821, https://arxiv.org/abs/2501.14821. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_14821/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2501_14821.MonotoneDependence
public import Papers.arxiv_2501_14821.SwitchingCharacterization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Gate Control Theory of Pain: Compiling Counterexamples to Source Statement Discrepancies

This module constructs genuine admissible counterexamples (`IsAdmissibleGateSystem`,
`IsAdmissiblePainObjective`, built from `bcsTanhSystem` and smooth quadratic-rectified firing
rates with hyperbolic-tangent synaptic gains) for Notes 1–6 and 10 documented in
`Papers/arxiv_2501_14821/README.md`, verified under standard Lean axioms.

## Main declarations

* `erratum_theo_phaseplain_threshold`: stationary equilibrium strictly below all three firing
  thresholds (`theo:phaseplain`).
* `erratum_asymptotic_decay_jordan_block`: defective Jacobian Jordan block with triple eigenvalue
  `-1` violating the literal/spectral-abscissa asymptotic decay remark (`L429–434`).
* `erratum_variacionVi_and_propVi_b`: positive dependence of `V_I(∞)` on `x_s` and refutation of
  the minus sign in `eq:variacionVi` and `prop:Vi` part (b).
* `erratum_obser_Vi_negative_vE0`: global strict monotonicity of `x_s ↦ g_{sT}(x_s) +
  G_E(V_{E0} + g_{sE}(x_s))` even when `V_{E0} < 0` (`obser:Vi`).
* `erratum_eq_Vtaci_singleVar_sup`: refutation of the single-variable supremum bound in
  `eq:Vtaci`.
* `erratum_eq_convexity_impossible`: universal impossibility of global convexity of `G_E`, `G_T`
  and concavity of `G_I` (`theo:existenceoptimalcontrol`, `eq:convexity`).
* `erratum_eq_momentE_nonzero`: nonvanishing of `P_E*(0)` when `V_E*(t) > V_{uE}` (`eq:momentE`).
* `erratum_eq_Klarge_unbounded_above`: absence of a switching time `t_* < t_f` despite satisfying
  the literal lower bound `eq:Klarge` when `V_T*(t) ≤ 0`.
* `erratum_characterization_sign`: positive sign `+Q (g_{sT}(\overline{x_s}) -
  g_{sT}(\underline{x_s}))` vs the literal `-Q` term in `eq:characterizationoptimaltimechange`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. Projection and calculus helpers for admissible witness systems -/

section Helpers

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh from
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm] at hdiv
  exact hdiv.congr_deriv (by
    have hsq := Real.cosh_sq_sub_sinh_sq x
    linear_combination hsq / Real.cosh x ^ 2)

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x)]
  exact (div_le_one (Real.cosh_pos x)).mpr <| (sq_le_sq₀ (abs_nonneg _)
    (Real.cosh_pos x).le).mp (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq x])

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (div_lt_one (Real.cosh_pos x)).mpr (Real.sinh_lt_cosh x)

private lemma one_sub_tanh_le_exp_neg (x : ℝ) : 1 - Real.tanh x ≤ Real.exp (-x) := by
  have hnum : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [Real.tanh_eq_sinh_div_cosh, one_sub_div (Real.cosh_pos x).ne', hnum]
  exact div_le_self (Real.exp_pos _).le (Real.one_le_cosh x)

private lemma le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hg_mono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun t _ ↦ ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).differentiableAt
        |>.differentiableWithinAt)
      fun t _ ↦ by
        rw [show deriv (fun s : ℝ ↦ Real.sinh s - s) t = Real.cosh t - 1 from
          ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv]
        linarith [Real.one_le_cosh t]
  have hg0 := hg_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  dsimp only at hg0; rw [Real.sinh_zero, sub_zero] at hg0; linarith

private lemma one_add_sq_div_two_le_cosh {x : ℝ} (hx : 0 ≤ x) :
    1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.cosh s - (1 + s ^ 2 / 2))
      (Real.sinh t - t) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2) t t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by ring)
    exact (Real.hasDerivAt_cosh t).sub hp
  have hf_mono : MonotoneOn (fun s : ℝ ↦ Real.cosh s - (1 + s ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (Real.continuous_cosh.sub (continuous_const.add
        ((continuous_pow 2).div_const 2))).continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hd t).deriv]; linarith [le_sinh_of_nonneg ht.le]
  have hf0 := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  dsimp only at hf0
  rw [Real.cosh_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_self] at hf0
  linarith

private lemma cosh_le_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y :=
  monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) Real.continuous_cosh.continuousOn
    (fun t _ ↦ (Real.hasDerivAt_cosh t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(Real.hasDerivAt_cosh t).deriv]
      exact ht.le.trans (le_sinh_of_nonneg ht.le))
    hx (hx.trans hxy) hxy

private lemma deriv_eq_zero_of_Iic {f : ℝ → ℝ} {vu v : ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf_zero : ∀ x ≤ vu, f x = 0) (hv : v ≤ vu) : deriv f v = 0 := by
  have hlt (u : ℝ) (hu : u < vu) : deriv f u = 0 := by
    rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hu)
      fun _ hx ↦ hf_zero _ hx.le), deriv_const]
  rcases hv.lt_or_eq with h | heq
  · exact hlt v h
  · rw [heq]
    have htend : Tendsto (fun n : ℕ ↦ vu - 1 / ((n : ℝ) + 1)) atTop (𝓝 vu) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_nhds_unique ((hf_cd.continuous_deriv_one.continuousAt.tendsto.comp htend).congr
      fun n ↦ hlt _ (sub_lt_self vu (by positivity))) tendsto_const_nhds

end Helpers

/-! ### 2. Errata 1–4: Stationary threshold, variation signs, single-var sup, convexity -/

section StationaryErrata

/-- **Erratum 1 (`theo:phaseplain`, threshold claim)**: for the physiological `bcsTanhSystem`
with `V_{uE} = V_{uI} = V_{uT} = -55`, `V_{E0} = V_{I0} = V_{T0} = -60`, `\alpha_{cI} = 0`,
`x_l = 0`, and `x_s = 0 ≥ 0`, the unique stationary state lies strictly below every firing
threshold: `V_k(∞) < V_{uk}` for `k ∈ {E, I, T}`. -/
theorem erratum_theo_phaseplain_threshold :
    let p := bcsTanhSystem 1 1 1 (-55) (-55) (-55) (-60) (-60) (-60) 0 0
      1 1 1 1 1 1 1 1 1 1 1
    let xs : ℝ := 0
    ∃ _ : IsAdmissibleGateSystem p, 0 ≤ xs ∧
      statState p xs 0 < p.vuE ∧ statState p xs 1 < p.vuI ∧ statState p xs 2 < p.vuT := by
  intro p xs
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hp : IsAdmissibleGateSystem p := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1
    (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) le_rfl h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
  obtain ⟨_, _, _, hvuE, hvuI, hvuT, hvE0, hvI0, hvT0, hα, hxl⟩ :=
    bcsTanhSystem_scalars 1 1 1 (-55) (-55) (-55) (-60) (-60) (-60) 0 0
      1 1 1 1 1 1 1 1 1 1 1
  have hE : statState p xs 0 < p.vuE := by
    rw [statState_zero, statVE_apply, hvE0, show xs = 0 from rfl, hp.gSE_adm.zero_at_zero, hvuE]
    norm_num
  have hcCI : constCI p = -60 := by
    rw [constCI_apply, hvI0, hxl, hp.gLI_adm.zero_at_zero, hα, zero_mul, add_zero, add_zero]
  have hcCT : constCT p xs = -60 := by
    rw [constCT_apply, hvT0, show xs = 0 from rfl, hp.gST_adm.zero_at_zero, hxl,
      hp.gLT_adm.zero_at_zero, add_zero, add_zero]
  have hrE0 : responseE p (statVE p xs) = 0 :=
    responseE_eq_zero_of_le p (by simpa only [statState_zero] using hE.le)
  have hVT : statState p xs 2 < p.vuT := by
    have hspec := statVT_add_responseI p xs
    have hnn := responseI_nonneg p (constCI p + responseT p (statVT p xs))
    rw [statState_two, hvuT]
    linarith
  have hrT0 : responseT p (statVT p xs) = 0 :=
    responseT_eq_zero_of_le p (by simpa only [statState_two] using hVT.le)
  have hVI : statState p xs 1 < p.vuI := by
    rw [statState_one, statVI_apply, hcCI, hrT0, hvuI]
    norm_num
  exact ⟨hp, le_rfl, hE, hVI, hVT⟩

/-- **Erratum 2 (`eq:variacionVi` sign and `prop:Vi` part (b))**: for a genuine `bcsTanhSystem`
above threshold (`V_{k0} = -50 > -55 = V_{uk}`), `V_I(∞; 0) < V_I(∞; 1)`, contradicting the
reversed monotonicity in `prop:Vi` part (b), and no `d_I, d_T ≥ 0` can satisfy the literal minus
sign in `eq:variacionVi`. -/
theorem erratum_variacionVi_and_propVi_b :
    let p := bcsTanhSystem 1 1 1 (-55) (-55) (-55) (-50) (-50) (-50) 0 0
      1 1 1 1 1 1 1 1 1 1 1
    ∃ _ : IsAdmissibleGateSystem p,
      statVI p 0 < statVI p 1 ∧
      ¬ ∃ dI dT : ℝ, 0 ≤ dI ∧ 0 ≤ dT ∧
        statVI p 1 - statVI p 0 =
          ((constCI p - constCI p) -
            dT * ((constCT p 1 + responseE p (statVE p 1)) -
              (constCT p 0 + responseE p (statVE p 0)))) /
            (1 + dI * dT) := by
  intro p
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hp : IsAdmissibleGateSystem p := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1
    (-55) (-55) (-55) (-50) (-50) (-50) 0 (by norm_num) le_rfl h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
  obtain ⟨_, _, _, _, _, hvuT, _, _, hvT0, _, hxl⟩ :=
    bcsTanhSystem_scalars 1 1 1 (-55) (-55) (-55) (-50) (-50) (-50) 0 0
      1 1 1 1 1 1 1 1 1 1 1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hgIT, _, _⟩ :=
    bcsTanhSystem_maps 1 1 1 (-55) (-55) (-55) (-50) (-50) (-50) 0 0
      1 1 1 1 1 1 1 1 1 1 1
  have hVT0_gt : p.vuT < statVT p 0 := by
    have hspec := statVT_add_responseI p 0
    have hI_le : responseI p (constCI p + responseT p (statVT p 0)) ≤ 1 := by
      rw [responseI_apply, hgIT]; dsimp only; rw [one_mul]
      exact (abs_le.mp (abs_tanh_le_one _)).2
    have hCT : constCT p 0 = -50 := by
      rw [constCT_apply, hvT0, hp.gST_adm.zero_at_zero, hxl, hp.gLT_adm.zero_at_zero]; ring
    have hE_nn := responseE_nonneg p (statVE p 0)
    rw [hCT] at hspec; rw [hvuT]; linarith
  have hVT_lt : statVT p 0 < statVT p 1 :=
    statVT_strictMonoOn_xs p (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (by norm_num) zero_lt_one
  have hfT_lt : p.fT (statVT p 0) < p.fT (statVT p 1) :=
    hp.fT_adm.strictMonoOn hVT0_gt (hVT0_gt.trans hVT_lt) hVT_lt
  have hφ_lt : p.varphi (p.fT (statVT p 0)) < p.varphi (p.fT (statVT p 1)) :=
    hp.varphi_adm.strictMono hfT_lt
  have hT_lt : responseT p (statVT p 0) < responseT p (statVT p 1) := by
    rw [responseT_apply, responseT_apply]
    exact hp.gDI_adm.strictMonoOn (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg _))
      (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg _)) hφ_lt
  have hVI_lt : statVI p 0 < statVI p 1 := by
    rw [statVI_apply, statVI_apply]; linarith
  refine ⟨hp, hVI_lt, ?_⟩
  rintro ⟨dI, dT, hdI, hdT, heq⟩
  have hD_pos : 0 < (constCT p 1 + responseE p (statVE p 1)) -
      (constCT p 0 + responseE p (statVE p 0)) := by
    have hs := strictMonoOn_gST_add_responseE p (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (by norm_num) zero_lt_one
    simp only [constCT_apply, statVE_apply] at hs ⊢; linarith
  have hden : 0 < 1 + dI * dT := by positivity
  have hle0 : ((constCI p - constCI p) -
      dT * ((constCT p 1 + responseE p (statVE p 1)) -
        (constCT p 0 + responseE p (statVE p 0)))) / (1 + dI * dT) ≤ 0 := by
    rw [sub_self, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hdT hD_pos.le)) hden.le
  linarith

/-- **Erratum 2 (`obser:Vi`, negative `V_{E0}`)**: for every admissible `GateControlSystem`
(and in particular a concrete `bcsTanhSystem` with `vE0 = -60 < 0`), the map
`x_s ↦ g_{sT}(x_s) + G_E(V_{E0} + g_{sE}(x_s))` is strictly increasing on `[0, ∞)` and hence
never strictly decreasing on `[0, ∞)`. -/
theorem erratum_obser_Vi_negative_vE0 :
    (∀ (p : GateControlSystem) [IsAdmissibleGateSystem p],
      StrictMonoOn (fun xs ↦ p.gST xs + responseE p (p.vE0 + p.gSE xs)) (Set.Ici 0) ∧
      ¬ StrictAntiOn (fun xs ↦ p.gST xs + responseE p (p.vE0 + p.gSE xs)) (Set.Ici 0)) ∧
    let p := bcsTanhSystem 1 1 1 (-55) (-55) (-55) (-60) (-60) (-60) 0 0
      1 1 1 1 1 1 1 1 1 1 1
    ∃ _ : IsAdmissibleGateSystem p, p.vE0 < 0 ∧
      StrictMonoOn (fun xs ↦ p.gST xs + responseE p (p.vE0 + p.gSE xs)) (Set.Ici 0) := by
  refine ⟨fun p _ ↦ ⟨strictMonoOn_gST_add_responseE p, fun hanti ↦ ?_⟩, ?_⟩
  · have hlt := strictMonoOn_gST_add_responseE p (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (by norm_num) zero_lt_one
    have hgt := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (by norm_num) zero_lt_one
    linarith
  · have h1 : (0 : ℝ) < 1 := zero_lt_one
    have hp := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1 (-55) (-55) (-55) (-60) (-60) (-60)
      0 (by norm_num) le_rfl h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
    obtain ⟨_, _, _, _, _, _, hvE0, _, _, _, _⟩ := bcsTanhSystem_scalars 1 1 1 (-55) (-55) (-55)
      (-60) (-60) (-60) 0 0 1 1 1 1 1 1 1 1 1 1 1
    exact ⟨hp, by rw [hvE0]; norm_num, strictMonoOn_gST_add_responseE _⟩

/-- **Erratum 3 (`eq:Vtaci`, single-variable vs two-variable supremum)**: on a concrete
`bcsTanhSystem`, every single-variable diagonal ratio `G_I'(θ) / (1 + G_I'(θ) G_T'(θ))` for
`θ > V_{uI}` is bounded above by `0.8` (so its `sSup` is `≤ 0.8`), yet for `α₁ = 0.005 > 0 = α₂`,
`[V_T(∞; α₁) - V_T(∞; α₂)]_- > 0.8 * g_{cI}(\psi(x_l)) * [α₁ - α₂]_+`. -/
theorem erratum_eq_Vtaci_singleVar_sup :
    let p := bcsTanhSystem 1 1 1 0 0 0 0 (-9999.995) 10 0 1
      1 1 10 1 1 (1 / 10000) (1 / 10000) 10000 1 1 1
    ∃ (_hp : IsAdmissibleGateSystem p)
      (hα₁ : (0.005 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (hα₂ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1),
      let _ := isAdmissibleGateSystem_withAlpha p hα₁
      let _ := isAdmissibleGateSystem_withAlpha p hα₂
      let S₁ := sSup { r : ℝ | ∃ θ ∈ Set.Ioi p.vuI,
        r = deriv (responseI p) θ / (1 + deriv (responseI p) θ * deriv (responseT p) θ) }
      (∀ θ ∈ Set.Ioi p.vuI,
        deriv (responseI p) θ / (1 + deriv (responseI p) θ * deriv (responseT p) θ) ≤ 0.8) ∧
      S₁ ≤ 0.8 ∧
      (0.8 : ℝ) * p.gCI (p.psi p.xl) * max ((0.005 : ℝ) - 0) 0 <
        max (-(statVT (withAlpha p 0.005) 0 - statVT (withAlpha p 0) 0)) 0 := by
  intro p
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hp : IsAdmissibleGateSystem p := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1 0 0 0
    0 (-9999.995) 10 0 (by norm_num) zero_le_one h1 h1 (by norm_num) h1 h1 (by norm_num)
    (by norm_num) (by norm_num) h1 h1 h1
  have hα₁ : (0.005 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hα₂ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  let _ := isAdmissibleGateSystem_withAlpha p hα₁
  let _ := isAdmissibleGateSystem_withAlpha p hα₂
  obtain ⟨_, _, _, _, hvuI, _, hvE0, hvI0, hvT0, _, hxl⟩ :=
    bcsTanhSystem_scalars 1 1 1 0 0 0 0 (-9999.995) 10 0 1
      1 1 10 1 1 (1 / 10000) (1 / 10000) 10000 1 1 1
  obtain ⟨_, hfI, hfT, _, _, hgLI, hgLT, hgDI, hgCI, _, hgIT, hφ, hψ⟩ :=
    bcsTanhSystem_maps 1 1 1 0 0 0 0 (-9999.995) 10 0 1
      1 1 10 1 1 (1 / 10000) (1 / 10000) 10000 1 1 1
  have hdI_eq {θ : ℝ} (hθ : 0 < θ) : deriv (responseI p) θ = 1 / Real.cosh θ ^ 2 := by
    have hev : responseI p =ᶠ[𝓝 θ] Real.tanh := by
      filter_upwards [isOpen_Ioi.mem_nhds hθ] with x hx
      rw [responseI_apply, hgIT, hfI]; dsimp only
      rw [sub_zero, max_eq_left hx.le, one_mul, one_mul]
    rw [hev.deriv_eq, (hasDerivAt_tanh θ).deriv]
  have hdT_eq {θ : ℝ} (hθ : 0 < θ) :
      deriv (responseT p) θ = 100000 / Real.cosh (10 * θ) ^ 2 := by
    have hev : responseT p =ᶠ[𝓝 θ] fun x ↦ 10000 * Real.tanh (10 * x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hθ] with x hx
      rw [responseT_apply, hgDI, hφ, id_eq, hfT]; dsimp only
      rw [sub_zero, max_eq_left hx.le]
    have hd : HasDerivAt (fun x ↦ 10000 * Real.tanh (10 * x))
        (100000 / Real.cosh (10 * θ) ^ 2) θ := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 10 * x) 10 θ := by
        simpa using (hasDerivAt_id θ).const_mul (10 : ℝ)
      exact (((hasDerivAt_tanh (10 * θ)).comp θ hlin).const_mul 10000).congr_deriv (by ring)
    rw [hev.deriv_eq, hd.deriv]
  have hsingle : ∀ θ ∈ Set.Ioi p.vuI,
      deriv (responseI p) θ / (1 + deriv (responseI p) θ * deriv (responseT p) θ) ≤ 0.8 := by
    intro θ hθ
    rw [hvuI, Set.mem_Ioi] at hθ
    rw [hdI_eq hθ, hdT_eq hθ, show (0.8 : ℝ) = 4 / 5 by norm_num]
    set dI := 1 / Real.cosh θ ^ 2
    set dT := 100000 / Real.cosh (10 * θ) ^ 2
    have hdI_pos : 0 < dI := by dsimp [dI]; positivity
    have hcsq1 : (1 : ℝ) ≤ Real.cosh θ ^ 2 := by
      simpa using pow_le_pow_left₀ zero_le_one (Real.one_le_cosh θ) 2
    have hdI_le1 : dI ≤ 1 := div_le_one_of_le₀ hcsq1 (by positivity)
    have hdT_pos : 0 < dT := by dsimp [dT]; positivity
    have hden_pos : 0 < 1 + dI * dT := by positivity
    rcases le_or_gt (3 / 5 : ℝ) θ with hge | hlt
    · have hsq : (3 / 5 : ℝ) ^ 2 ≤ θ ^ 2 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 5) hge 2
      have hc_ge : (59 / 50 : ℝ) ≤ Real.cosh θ := by
        linarith [one_add_sq_div_two_le_cosh hθ.le, hsq]
      have hc_sq : (59 / 50 : ℝ) ^ 2 ≤ Real.cosh θ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hc_ge 2
      have hdI_le : dI ≤ 4 / 5 := by
        dsimp [dI]; rw [div_le_iff₀ (by positivity)]; linarith
      have h1_le : 1 ≤ 1 + dI * dT := by linarith [mul_pos hdI_pos hdT_pos]
      exact (div_le_self hdI_pos.le h1_le).trans hdI_le
    · have hle_inv : dI / (1 + dI * dT) ≤ 1 / (1 + dT) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hdI_le1 hdT_pos.le]
      have hc6_le : Real.cosh 6 ≤ 365 := by
        have hexp6 : Real.exp 6 < 729 := by
          rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact lt_of_lt_of_le (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le
            (by norm_num)) (by norm_num)
        have hexp_n6 : Real.exp (-6) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        rw [Real.cosh_eq]; linarith
      have hc10_le : Real.cosh (10 * θ) ≤ 365 :=
        (cosh_le_cosh_of_nonneg (by linarith) (by linarith)).trans hc6_le
      have hc10_sq : Real.cosh (10 * θ) ^ 2 ≤ 365 ^ 2 :=
        pow_le_pow_left₀ (Real.cosh_pos _).le hc10_le 2
      have hdT_ge : (1 / 4 : ℝ) ≤ dT := by
        dsimp [dT]; rw [le_div_iff₀ (by positivity)]; linarith
      exact hle_inv.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hsSup_le : sSup { r : ℝ | ∃ θ ∈ Set.Ioi p.vuI,
      r = deriv (responseI p) θ / (1 + deriv (responseI p) θ * deriv (responseT p) θ) } ≤ 0.8 :=
    csSup_le ⟨_, ⟨p.vuI + 1, lt_add_one _, rfl⟩⟩ fun _ ⟨θ, hθ, h⟩ ↦ h ▸ hsingle θ hθ
  refine ⟨hp, hα₁, hα₂, hsingle, hsSup_le, ?_⟩
  let p₁ := withAlpha p 0.005
  let p₂ := withAlpha p 0
  have htanh1 : (3 / 5 : ℝ) < Real.tanh 1 ∧ Real.tanh 1 < 4 / 5 := by
    have heq : Real.tanh 1 = 1 - 2 / (Real.exp 1 ^ 2 + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have hne := (Real.exp_pos 1).ne'
      field_simp [hne]; ring
    have he2 := Real.exp_one_gt_two
    have he3 := Real.exp_one_lt_three
    have hden1 : (5 : ℝ) < Real.exp 1 ^ 2 + 1 := by nlinarith
    have hden2 : Real.exp 1 ^ 2 + 1 < 10 := by nlinarith
    rw [heq]
    exact ⟨by linarith [div_lt_div_of_pos_left two_pos (by positivity) hden1],
      by linarith [div_lt_div_of_pos_left two_pos (by positivity) hden2]⟩
  have hgCI_eq : p.gCI (p.psi p.xl) = Real.tanh 1 := by
    rw [hgCI, hψ, id_eq, hxl]; dsimp only; rw [one_mul]
  have h99 : (-9999.995 : ℝ) = -1999999 / 200 := by norm_num
  have h005 : (0.005 : ℝ) = 1 / 200 := by norm_num
  have hcCI₂ : constCI p₂ = -1999999 / 200 + (1 / 10000) * Real.tanh 1 := by
    rw [constCI_withAlpha, hvI0, h99, hxl, hgLI, hψ, id_eq]; dsimp only; ring
  have hcCI₁ : constCI p₁ = constCI p₂ + (1 / 200 : ℝ) * Real.tanh 1 := by
    rw [constCI_withAlpha, hcCI₂, hvI0, h99, hxl, hgLI, hgCI, hψ, id_eq, h005]; dsimp only; ring
  have hcCT_eq : constCT p 0 = 10 + (1 / 10000) * Real.tanh 1 := by
    rw [constCT_apply, hvT0, hxl, hgLT, hp.gST_adm.zero_at_zero]; dsimp only; ring
  have hrE0 : responseE p (statVE p 0) = 0 := by
    refine responseE_eq_zero_of_le p ?_
    rw [statVE_apply, hvE0, hp.gSE_adm.zero_at_zero, add_zero,
      (bcsTanhSystem_scalars 1 1 1 0 0 0 0 (-9999.995) 10 0 1
        1 1 10 1 1 (1 / 10000) (1 / 10000) 10000 1 1 1).2.2.2.1]
  have hrI_le1 (y : ℝ) : responseI p y ≤ 1 := by
    rw [responseI_apply, hgIT]; dsimp only; rw [one_mul]; exact (tanh_lt_one _).le
  have hVT_ge9 (q : GateControlSystem) [hq : IsAdmissibleGateSystem q]
      (hqI : responseI q = responseI p) (hqE : responseE q = responseE p)
      (hqCT : constCT q 0 = constCT p 0) (hqVE : statVE q 0 = statVE p 0) :
      9 ≤ statVT q 0 := by
    have hsp := statVT_add_responseI q 0
    rw [hqI, hqCT, hqE, hqVE, hcCT_eq, hrE0] at hsp
    have h1r := hrI_le1 (constCI q + responseT q (statVT q 0))
    have htl := htanh1.1
    linarith
  have hVT₁_ge9 : 9 ≤ statVT p₁ 0 :=
    hVT_ge9 p₁ (responseI_withAlpha p _) (responseE_withAlpha p _)
      (constCT_withAlpha p _ 0) (statVE_withAlpha p _ 0)
  have hVT₂_ge9 : 9 ≤ statVT p₂ 0 :=
    hVT_ge9 p₂ (responseI_withAlpha p _) (responseE_withAlpha p _)
      (constCT_withAlpha p _ 0) (statVE_withAlpha p _ 0)
  have hexp90 : Real.exp (-90) ≤ 1 / 10000000000 := by
    have h2e : (2 : ℝ) ^ 90 ≤ Real.exp 90 := by
      rw [show (90 : ℝ) = (90 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le 90
    have hpow : (10000000000 : ℝ) ≤ (2 : ℝ) ^ 90 := by norm_num
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hpow.trans h2e)
  have hrespT_bd {v : ℝ} (hv : 9 ≤ v) :
      10000 - 1 / 1000000 ≤ responseT p v ∧ responseT p v ≤ 10000 := by
    rw [responseT_apply, hgDI, hφ, id_eq, hfT]; dsimp only
    rw [sub_zero, max_eq_left (by linarith)]
    have h1m : 1 - Real.tanh (10 * v) ≤ 1 - Real.tanh 90 := by
      have hm := hp.gDI_adm.monotoneOn (by norm_num : (0 : ℝ) ≤ 90)
        (by linarith : (0 : ℝ) ≤ 10 * v) (by linarith)
      rw [hgDI] at hm; linarith
    have h90_bd := one_sub_tanh_le_exp_neg 90
    have ht_le := (tanh_lt_one (10 * v)).le
    exact ⟨by linarith, by linarith⟩
  have hVI₂_pos : 0 < statVI p₂ 0 := by
    rw [statVI_apply, responseT_withAlpha, hcCI₂]
    linarith [(hrespT_bd hVT₂_ge9).1, htanh1.1]
  have hVI₁_le : statVI p₁ 0 ≤ 1 / 100 := by
    rw [statVI_apply, responseT_withAlpha, hcCI₁, hcCI₂]
    linarith [(hrespT_bd hVT₁_ge9).2, htanh1.2]
  have hVI_le : statVI p₂ 0 ≤ statVI p₁ 0 :=
    statVI_le_of_alpha_le p 0 hα₂ hα₁ (by norm_num)
  have hT_diff : responseT p (statVT p₂ 0) - responseT p (statVT p₁ 0) ≤ 1 / 1000000 := by
    linarith [(hrespT_bd hVT₁_ge9).1, (hrespT_bd hVT₂_ge9).2]
  have hVI_diff : (1 / 200 : ℝ) * Real.tanh 1 - 1 / 1000000 ≤ statVI p₁ 0 - statVI p₂ 0 := by
    rw [statVI_apply, statVI_apply, responseT_withAlpha, responseT_withAlpha, hcCI₁]
    linarith
  have hc01 : Real.cosh (1 / 100 : ℝ) ≤ 199 / 198 := by
    have h1e : Real.exp (1 / 100 : ℝ) ≤ 100 / 99 := by
      have h := Real.add_one_le_exp (-(1 / 100 : ℝ))
      rw [Real.exp_neg] at h
      have hle : (Real.exp (1 / 100 : ℝ))⁻¹⁻¹ ≤ (99 / 100 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num : (0 : ℝ) < 99 / 100) (by linarith)
      rw [inv_inv] at hle; linarith
    have hn1e : Real.exp (-(1 / 100 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [Real.cosh_eq]; linarith
  have hc01_sq : Real.cosh (1 / 100 : ℝ) ^ 2 ≤ (199 / 198) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hc01 2
  have hdI_ge : (98 / 100 : ℝ) ≤ 1 / Real.cosh (1 / 100 : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hI_mv : (98 / 100 : ℝ) * (statVI p₁ 0 - statVI p₂ 0) ≤
      responseI p (statVI p₁ 0) - responseI p (statVI p₂ 0) := by
    have hd_ge : ∀ x ∈ Set.Icc (statVI p₂ 0) (statVI p₁ 0),
        (98 / 100 : ℝ) ≤ deriv (responseI p) x := fun x hx ↦ by
      have hx_pos : 0 < x := hVI₂_pos.trans_le hx.1
      rw [hdI_eq hx_pos]
      have hcx := cosh_le_cosh_of_nonneg hx_pos.le (hx.2.trans hVI₁_le)
      exact hdI_ge.trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (Real.cosh_pos x).le hcx 2))
    have hdiff : ∀ x ∈ Set.Ioo (statVI p₂ 0) (statVI p₁ 0),
        HasDerivAt (responseI p) (deriv (responseI p) x) x := fun x hx ↦ by
      have hx_pos : 0 < x := hVI₂_pos.trans hx.1
      rw [hdI_eq hx_pos]
      exact (hasDerivAt_tanh x).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with y hy
        rw [responseI_apply, hgIT, hfI]; dsimp only
        rw [sub_zero, max_eq_left hy.le, one_mul, one_mul]
    rcases hVI_le.eq_or_lt with heq | hlt
    · rw [heq, sub_self, sub_self, mul_zero]
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (responseI p) (deriv (responseI p))
        hlt (continuous_responseI p).continuousOn hdiff
      have hmul := mul_le_mul_of_nonneg_right (hd_ge c ⟨hc.1.le, hc.2.le⟩) (sub_pos.mpr hlt).le
      rwa [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
  have hVT_eq : -(statVT p₁ 0 - statVT p₂ 0) =
      responseI p (statVI p₁ 0) - responseI p (statVI p₂ 0) := by
    have h1s := statVT_add_responseI p₁ 0
    have h2s := statVT_add_responseI p₂ 0
    rw [responseI_withAlpha, ← statVI_apply, constCT_withAlpha, responseE_withAlpha,
      statVE_withAlpha] at h1s h2s
    linarith
  have hneg_gt : (4 / 5 : ℝ) * Real.tanh 1 * (1 / 200 : ℝ) < -(statVT p₁ 0 - statVT p₂ 0) := by
    linarith [htanh1.1]
  rw [hgCI_eq, show (0.8 : ℝ) = 4 / 5 by norm_num,
    show max ((0.005 : ℝ) - 0) 0 = 1 / 200 by norm_num]
  exact hneg_gt.trans_le (le_max_left _ _)

private lemma not_convexOn_of_zero_pos_bddAbove {f : ℝ → ℝ} {a b M : ℝ}
    (ha : f a = 0) (hb : 0 < f b) (hM : ∀ x, f x ≤ M) :
    ¬ ConvexOn ℝ Set.univ f := by
  intro hconv
  let k : ℝ := max 2 ((max M 0 + 1) / f b)
  have hk_ge2 : 2 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := by linarith
  have hk_ge : (max M 0 + 1) / f b ≤ k := le_max_right _ _
  let x : ℝ := a + k * (b - a)
  let t₁ : ℝ := 1 - 1 / k
  let t₂ : ℝ := 1 / k
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; rw [sub_nonneg, div_le_one hk_pos]; linarith
  have ht₂ : 0 ≤ t₂ := by dsimp [t₂]; positivity
  have ht12 : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; ring
  have hcomb : t₁ • a + t₂ • x = b := by
    dsimp [t₁, t₂, x]; field_simp [hk_pos.ne']; ring
  have hineq := hconv.2 (mem_univ a) (mem_univ x) ht₁ ht₂ ht12
  rw [hcomb, smul_eq_mul, smul_eq_mul, ha, mul_zero, zero_add] at hineq
  have hfx_le : f x ≤ max M 0 := (hM x).trans (le_max_left M 0)
  have hk_mul : max M 0 + 1 ≤ k * f b := (div_le_iff₀ hb).mp hk_ge
  have hle_M : k * f b ≤ max M 0 := by
    calc k * f b ≤ k * (t₂ * f x) := mul_le_mul_of_nonneg_left hineq hk_pos.le
      _ = f x := by dsimp [t₂]; field_simp [hk_pos.ne']
      _ ≤ max M 0 := hfx_le
  linarith

/-- **Erratum 4 (`theo:existenceoptimalcontrol`, `eq:convexity`)**: for EVERY admissible
`GateControlSystem`, neither `responseE p` nor `responseT p` is globally convex on `ℝ`, and
`responseI p` is never globally concave on `ℝ` (including on concrete `bcsTanhSystem`). -/
theorem erratum_eq_convexity_impossible :
    (∀ (p : GateControlSystem) [IsAdmissibleGateSystem p],
      ¬ ConvexOn ℝ Set.univ (responseE p) ∧
      ¬ ConvexOn ℝ Set.univ (responseT p) ∧
      ¬ ConcaveOn ℝ Set.univ (responseI p)) ∧
    let p := bcsTanhSystem 1 1 1 (-55) (-55) (-55) (-60) (-60) (-60) 0 0
      1 1 1 1 1 1 1 1 1 1 1
    ∃ _ : IsAdmissibleGateSystem p,
      ¬ ConvexOn ℝ Set.univ (responseE p) ∧
      ¬ ConvexOn ℝ Set.univ (responseT p) ∧
      ¬ ConcaveOn ℝ Set.univ (responseI p) := by
  have hgen : ∀ (p : GateControlSystem) [IsAdmissibleGateSystem p],
      ¬ ConvexOn ℝ Set.univ (responseE p) ∧
      ¬ ConvexOn ℝ Set.univ (responseT p) ∧
      ¬ ConcaveOn ℝ Set.univ (responseI p) := by
    intro p _
    obtain ⟨ME, hME⟩ := exists_bound_responseE p
    obtain ⟨MT, hMT⟩ := exists_bound_responseT p
    refine ⟨not_convexOn_of_zero_pos_bddAbove
        (responseE_eq_zero_of_le p le_rfl) (responseE_pos_of_gt p (lt_add_one p.vuE)) hME,
      not_convexOn_of_zero_pos_bddAbove
        (responseT_eq_zero_of_le p le_rfl) (responseT_pos_of_gt p (lt_add_one p.vuT)) hMT,
      fun hconc ↦ ?_⟩
    have hmid := hconc.2 (mem_univ (p.vuI - 1)) (mem_univ (p.vuI + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (p.vuI - 1) + (1 / 2 : ℝ) • (p.vuI + 1) = p.vuI by
      simp only [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul, responseI_eq_zero_of_le p (by linarith),
      responseI_eq_zero_of_le p le_rfl, mul_zero, zero_add] at hmid
    linarith [responseI_pos_of_gt p (lt_add_one p.vuI)]
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hp := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1 (-55) (-55) (-55) (-60) (-60) (-60)
    0 (by norm_num) le_rfl h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
  exact ⟨hgen, hp, hgen _⟩

end StationaryErrata

/-! ### 3. Errata 5 & 6: Adjoint `P_E*`, `eq:Klarge`, and switching-time sign -/

section OptimalControlErrata

private noncomputable def smoothRect (vu x : ℝ) : ℝ :=
  (max (x - vu) 0) ^ 2 / (1 + (max (x - vu) 0) ^ 2)

private lemma hasDerivAt_smoothRect (vu x : ℝ) :
    HasDerivAt (smoothRect vu) (2 * max (x - vu) 0 / (1 + max (x - vu) 0 ^ 2) ^ 2) x := by
  have hz {a y : ℝ} (hy : y ≤ a) : smoothRect a y = 0 := by
    dsimp only [smoothRect]; rw [max_eq_right (sub_nonpos.mpr hy)]; ring
  rcases lt_trichotomy x vu with hlt | rfl | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero, zero_div]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hy ↦ hz hy.le
  · rw [sub_self, max_self, mul_zero, zero_div, hasDerivAt_iff_tendsto_slope_zero,
      Metric.tendsto_nhdsWithin_nhds]
    refine fun ε hε ↦ ⟨ε, hε, fun t hne ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht ⊢
    rw [show smoothRect x x = 0 from hz le_rfl, sub_zero, smul_eq_mul, abs_mul, abs_inv,
      inv_mul_eq_div]
    have hbd : |smoothRect x (x + t)| ≤ |t| ^ 2 := by
      rw [abs_of_nonneg (by dsimp only [smoothRect]; positivity)]
      rcases le_or_gt t 0 with hle | hlt
      · rw [hz (by linarith)]; positivity
      dsimp only [smoothRect]; rw [show x + t - x = t by ring, max_eq_left hlt.le]
      exact (div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])).trans (by rw [sq_abs])
    exact ((div_le_div_of_nonneg_right hbd (abs_nonneg _)).trans_eq
      (by rw [sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hne)])).trans_lt ht
  · have hd : HasDerivAt (fun t ↦ (t - vu) ^ 2) (2 * (x - vu)) x := by
      simpa [id_eq] using ((hasDerivAt_id x).sub_const vu).fun_pow 2
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    exact ((hd.div (hd.const_add 1) (by positivity)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦ by
        dsimp only [smoothRect, Pi.div_apply]
        rw [max_eq_left (sub_nonneg.mpr hy.le)]).congr_deriv (by ring)

private lemma contDiff_smoothRect (vu : ℝ) : ContDiff ℝ 1 (smoothRect vu) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_smoothRect vu x).differentiableAt, by
    rw [show deriv (smoothRect vu) = fun x ↦ 2 * max (x - vu) 0 /
        (1 + max (x - vu) 0 ^ 2) ^ 2 from funext fun x ↦ (hasDerivAt_smoothRect vu x).deriv]
    have hc : Continuous (fun x : ℝ ↦ max (x - vu) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact (continuous_const.mul hc).div ((continuous_const.add (hc.pow 2)).pow 2)
      fun _ ↦ by positivity⟩

private lemma isAdmissibleFiringRate_smoothRect (vu : ℝ) :
    IsAdmissibleFiringRate (smoothRect vu) vu where
  continuous := (contDiff_smoothRect vu).continuous
  zero_of_lt _ hs := by dsimp only [smoothRect]; rw [max_eq_right (sub_nonpos.mpr hs.le)]; ring
  nonneg _ := by dsimp only [smoothRect]; positivity
  contDiffOn := (contDiff_smoothRect vu).contDiffOn
  strictMonoOn _ hx _ hy hxy := by
    dsimp only [smoothRect]
    rw [max_eq_left (sub_pos.mpr hx).le, max_eq_left (sub_pos.mpr hy).le,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sub_pos.mpr hx, sub_pos.mpr hy, sub_lt_sub_right hxy vu]

private lemma isAdmissibleSynapticGain_tanh : IsAdmissibleSynapticGain Real.tanh where
  contDiffOn := by
    have htanh : ContDiff ℝ 1 Real.tanh := by
      rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from
        funext Real.tanh_eq_sinh_div_cosh]
      exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
    exact htanh.contDiffOn
  zero_at_zero := Real.tanh_zero
  strictMonoOn _ _ _ _ hxy :=
    strictMono_of_deriv_pos (fun z ↦ by rw [(hasDerivAt_tanh z).deriv]; positivity) hxy
  nonneg _ hx := by
    rw [← Real.tanh_zero]
    exact (strictMono_of_deriv_pos
      (fun z ↦ by rw [(hasDerivAt_tanh z).deriv]; positivity)).monotone hx
  bounded := ⟨1, fun x _ ↦ (tanh_lt_one x).le⟩

private noncomputable def smoothRectTanhSystem (vuE vuI vuT vE0 vI0 vT0 : ℝ) :
    GateControlSystem where
  tauE := 1; tauI := 1; tauT := 1
  vuE := vuE; vuI := vuI; vuT := vuT
  vE0 := vE0; vI0 := vI0; vT0 := vT0
  alphaCI := 0; xl := 0
  fE := smoothRect vuE; fI := smoothRect vuI; fT := smoothRect vuT
  gSE := Real.tanh; gST := Real.tanh; gLI := Real.tanh; gLT := Real.tanh
  gDI := Real.tanh; gCI := Real.tanh; gET := Real.tanh; gIT := Real.tanh
  varphi := id; psi := id

private lemma smoothRectTanhSystem_fields (vuE vuI vuT vE0 vI0 vT0 : ℝ) :
    let p := smoothRectTanhSystem vuE vuI vuT vE0 vI0 vT0
    p.tauE = 1 ∧ p.tauI = 1 ∧ p.tauT = 1 ∧
    p.vuE = vuE ∧ p.vuI = vuI ∧ p.vuT = vuT ∧
    p.vE0 = vE0 ∧ p.vI0 = vI0 ∧ p.vT0 = vT0 ∧
    p.alphaCI = 0 ∧ p.xl = 0 ∧
    p.fE = smoothRect vuE ∧ p.fI = smoothRect vuI ∧ p.fT = smoothRect vuT ∧
    p.gSE = Real.tanh ∧ p.gST = Real.tanh ∧ p.gET = Real.tanh ∧ p.gIT = Real.tanh ∧
    p.gDI = Real.tanh ∧ p.varphi = id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

private lemma isAdmissibleGateSystem_smoothRectTanh (vuE vuI vuT vE0 vI0 vT0 : ℝ) :
    IsAdmissibleGateSystem (smoothRectTanhSystem vuE vuI vuT vE0 vI0 vT0) :=
  ⟨zero_lt_one, zero_lt_one, zero_lt_one, show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num,
    le_rfl, isAdmissibleFiringRate_smoothRect vuE, isAdmissibleFiringRate_smoothRect vuI,
    isAdmissibleFiringRate_smoothRect vuT, isAdmissibleSynapticGain_tanh,
    isAdmissibleSynapticGain_tanh, isAdmissibleSynapticGain_tanh, isAdmissibleSynapticGain_tanh,
    isAdmissibleSynapticGain_tanh, isAdmissibleSynapticGain_tanh, isAdmissibleSynapticGain_tanh,
    isAdmissibleSynapticGain_tanh, isAdmissibleControlResponse_id, isAdmissibleControlResponse_id⟩

private lemma smoothRectTanh_reg (vuE vuI vuT vE0 vI0 vT0 : ℝ) :
    let p := smoothRectTanhSystem vuE vuI vuT vE0 vI0 vT0
    let _ := isAdmissibleGateSystem_smoothRectTanh vuE vuI vuT vE0 vI0 vT0
    LipschitzWith 1 (responseE p) ∧ LipschitzWith 1 (responseI p) ∧
    LipschitzWith 1 (responseT p) ∧ ContDiff ℝ 1 (responseE p) ∧
    ContDiff ℝ 1 (responseI p) ∧ ContDiff ℝ 1 (responseT p) := by
  intro p _
  have hrect_d (vu s : ℝ) : ‖deriv (smoothRect vu) s‖ ≤ (1 : ℝ≥0) := by
    change |deriv (smoothRect vu) s| ≤ 1
    rw [(hasDerivAt_smoothRect vu s).deriv]
    set u := max (s - vu) 0
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2)]) (by positivity)
  have htanh_d (x : ℝ) : ‖deriv Real.tanh x‖ ≤ (1 : ℝ≥0) := by
    change |deriv Real.tanh x| ≤ 1
    rw [(hasDerivAt_tanh x).deriv, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh x])
  have htanh_cd : ContDiff ℝ 1 Real.tanh := by
    rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfE, hfI, hfT, _, _, hgET, hgIT, hgDI, hφ⟩ :=
    smoothRectTanhSystem_fields vuE vuI vuT vE0 vI0 vT0
  have hE_lip : LipschitzWith (1 * 1) (responseE p) :=
    lipschitzWith_responseE_of_bounds p (fun s _ ↦ hrect_d _ s) fun x _ ↦ htanh_d x
  have hI_lip : LipschitzWith (1 * 1) (responseI p) :=
    lipschitzWith_responseI_of_bounds p (fun s _ ↦ hrect_d _ s) fun x _ ↦ htanh_d x
  have hT_lip : LipschitzWith (1 * 1 * 1) (responseT p) :=
    lipschitzWith_responseT_of_bounds p (fun s _ ↦ hrect_d _ s)
      (fun x _ ↦ by rw [hφ, (hasDerivAt_id x).deriv, Real.norm_eq_abs, abs_one]; exact le_rfl)
      fun x _ ↦ htanh_d x
  rw [mul_one] at hE_lip hI_lip
  rw [mul_one, mul_one] at hT_lip
  refine ⟨hE_lip, hI_lip, hT_lip, ?_, ?_, ?_⟩
  · rw [show responseE p = fun v ↦ Real.tanh (smoothRect vuE v) from
      funext fun v ↦ by rw [responseE_apply, hgET, hfE]]
    exact htanh_cd.comp (contDiff_smoothRect vuE)
  · rw [show responseI p = fun v ↦ Real.tanh (smoothRect vuI v) from
      funext fun v ↦ by rw [responseI_apply, hgIT, hfI]]
    exact htanh_cd.comp (contDiff_smoothRect vuI)
  · rw [show responseT p = fun v ↦ Real.tanh (smoothRect vuT v) from
      funext fun v ↦ by rw [responseT_apply, hgDI, hφ, id_eq, hfT]]
    exact htanh_cd.comp (contDiff_smoothRect vuT)

private noncomputable def smoothRectObj : PainControlObjective := ⟨1, 0, 1, 2, id, 1, 1⟩

private lemma isAdmissible_smoothRectObj : IsAdmissiblePainObjective smoothRectObj :=
  ⟨zero_lt_one, le_rfl, zero_le_one, two_pos, contDiff_id, zero_lt_one,
    fun v ↦ by change (1 : ℝ) ≤ deriv id v ∧ deriv id v ≤ 1; simp⟩

private lemma coord_abs_sub_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) (k : Fin 3) (τ M c : ℝ)
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (hbd : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
      |τ * gateField p (xs s) (controlledTrajectory p hE hI hT obj v₀ xs hxs s) k +
        (controlledTrajectory p hE hI hT obj v₀ xs hxs s k - c)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 obj.tf) :
    |controlledTrajectory p hE hI hT obj v₀ xs hxs t k - c| ≤ |v₀ k - c - M| + M := by
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
  have hV_ac : AbsolutelyContinuousOnInterval (fun s ↦ V s k - c) 0 obj.tf := by
    rw [show V = gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀ from
      controlledTrajectory_def p hE hI hT obj v₀ xs hxs]
    exact (proj.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1
        hxs.ae_nonneg v₀)).sub
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hV_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
      HasDerivAt (fun r ↦ V r k - c) (gateField p (xs s) (V s) k) s := by
    have hae := ae_hasDerivAt_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀
    rw [← controlledTrajectory_def p hE hI hT obj v₀ xs hxs] at hae
    exact hae.mono fun s hs ↦ ((proj.hasFDerivAt.comp_hasDerivAt s hs).sub_const c)
  have hres := (abs_le_abs_sub_mul_exp_add_of_deriv_add_le hτ hM hobj.tf_pos.le
    hV_ac hV_deriv hbd t ht).2
  have hy0 := congrArg (· k) (controlledTrajectory_zero p hE hI hT obj v₀ xs hxs)
  exact (by simpa [V, hy0] using hres : |V t k - c| ≤ |v₀ k - c - M| + M)

private lemma adjoint_one_eq_zero_of_deriv_I_eq_zero (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] {V P : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hP_ac : AbsolutelyContinuousOnInterval P 0 obj.tf)
    (hP_tf : P obj.tf 1 = 0) (hP_ode : IsPainAdjointODE p obj V P)
    (hI0 : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseI p) (V t 1) = 0) :
    ∀ t ∈ Icc 0 obj.tf, P t 1 = 0 := by
  let proj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let e : ℝ → ℝ := fun t ↦ Real.exp (-t / p.tauI)
  let w : ℝ → ℝ := fun t ↦ P t 1 * e t
  have he_cd : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_id.neg.div_const p.tauI)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 obj.tf :=
    (proj1.lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac).mul
      he_cd.contDiffOn.absolutelyContinuousOnInterval
  have hw_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv w t = 0 := by
    rw [isPainAdjointODE_def] at hP_ode
    filter_upwards [hP_ode, hI0] with t ht hIt
    have he_d : HasDerivAt e (-(1 / p.tauI) * e t) t :=
      ((hasDerivAt_id t).fun_neg.div_const p.tauI).exp.congr_deriv (by dsimp [e]; ring)
    have hP1 : HasDerivAt (fun s ↦ P s 1) (P t 1 / p.tauI) t := by
      simpa [hIt] using ht.2.1
    exact ((hP1.fun_mul he_d).congr_deriv
      (by dsimp [e]; field_simp [hp.tauI_pos.ne']; ring)).deriv
  intro t ht
  have hw_sub : AbsolutelyContinuousOnInterval w t obj.tf := hw_ac.mono (by
    rw [uIcc_of_le ht.2, uIcc_of_le hobj.tf_pos.le]; exact Icc_subset_Icc_left ht.1)
  have hint0 : (∫ s in t..obj.tf, deriv w s) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw_deriv] with s hs hsm
    rw [uIoc_of_le ht.2] at hsm
    exact hs ⟨ht.1.trans hsm.1.le, hsm.2⟩
  have hsub := hw_sub.integral_deriv_eq_sub
  rw [hint0] at hsub
  have hwt : w t = 0 := by
    have hwtf : w obj.tf = 0 := by dsimp [w]; rw [hP_tf, zero_mul]
    linarith
  exact mul_eq_zero.mp hwt |>.resolve_right (Real.exp_pos _).ne'

private lemma adjoint_two_mul_exp_deriv (p : GateControlSystem) (obj : PainControlObjective)
    {V P : ℝ → EuclideanSpace ℝ (Fin 3)} (htT : p.tauT = 1)
    (hP_ac : AbsolutelyContinuousOnInterval P 0 obj.tf)
    (hP_ode : IsPainAdjointODE p obj V P) (hP1 : ∀ t ∈ Icc 0 obj.tf, P t 1 = 0) :
    let q : ℝ → ℝ := fun t ↦ P t 2 * Real.exp (-t)
    AbsolutelyContinuousOnInterval q 0 obj.tf ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv q t = V t 2 * Real.exp (-t) := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  let e : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have he_cd : ContDiff ℝ 1 e := Real.contDiff_exp.comp contDiff_id.neg
  refine ⟨(proj2.lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac).mul
    he_cd.contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  rw [isPainAdjointODE_def] at hP_ode
  filter_upwards [hP_ode, ae_restrict_mem measurableSet_Icc] with t ht hm
  have he_d : HasDerivAt e (-e t) t :=
    (hasDerivAt_id t).fun_neg.exp.congr_deriv (by dsimp [e]; ring)
  have hP2 : HasDerivAt (fun s ↦ P s 2) (P t 2 + V t 2) t := by
    have h2 := ht.2.2
    rw [htT, hP1 t hm, mul_zero, zero_div, sub_zero, div_one] at h2
    exact h2
  exact ((hP2.fun_mul he_d).congr_deriv (by dsimp [e]; ring)).deriv

/-- **Erratum 5a (`eq:momentE`, nonvanishing of `P_E*`)**: on a genuine `C^1` admissible
`GateControlSystem` and optimal control `x_s^*` where `V_E*(t) > V_{uE}` and `P_T*(t) < 0` on
`[0, t_f]`, the true backward transpose adjoint `P` satisfies `P_E*(0) < 0` and hence
`P_E*(0) ≠ 0`, refuting `eq:momentE` (`P_E* ≡ 0`). -/
theorem erratum_eq_momentE_nonzero :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p) (KE KI KT : ℝ≥0)
      (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
      (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
      (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
      (obj : PainControlObjective) (_hobj : IsAdmissiblePainObjective obj)
      (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
      (hxs_star : IsAdmissibleControl obj xs_star),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      P obj.tf = WithLp.toLp 2 ![0, 0, -deriv obj.S (V_star obj.tf 2)] ∧
      IsPainAdjointIntegral p obj V_star P ∧ IsPainAdjointODE p obj V_star P ∧
      (∀ t ∈ Icc 0 obj.tf, p.vuE < V_star t 0) ∧
      (∀ t ∈ Icc 0 obj.tf, P t 2 < 0) ∧
      P 0 0 < 0 ∧ P 0 0 ≠ 0 := by
  let p := smoothRectTanhSystem (-50) 0 0 0 (-20) 10
  have hp := isAdmissibleGateSystem_smoothRectTanh (-50) 0 0 0 (-20) 10
  obtain ⟨hE, hI, hT, hE_cd, hI_cd, hT_cd⟩ := smoothRectTanh_reg (-50) 0 0 0 (-20) 10
  obtain ⟨htE, htI, htT, hvuE, hvuI, _, hvE0, hvI0, hvT0, hα, hxl, hfE, hfI, _,
    hgSE, hgST, hgET, hgIT, hgDI, hφ⟩ := smoothRectTanhSystem_fields (-50) 0 0 0 (-20) 10
  let obj := smoothRectObj
  have hobj : IsAdmissiblePainObjective obj := isAdmissible_smoothRectObj
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -20, 10]
  obtain ⟨xs_star, hxs_star, hopt⟩ := exists_optimalControl p hE hI hT obj
    (convex_gainPairImage_of_proportional p obj ⟨1, fun a _ ↦ by rw [hgSE, hgST, one_mul]⟩) v₀
  let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
  have hV_cont := continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
    hxs_star.ae_nonneg v₀
  let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star hV_cont
  obtain ⟨hP_ac, hP_pb, hP_int, hP_ode, _⟩ :=
    painAdjoint_spec p hE_cd hI_cd hT_cd obj V_star hV_cont
  have hV0_gt : ∀ t ∈ Icc 0 obj.tf, p.vuE < V_star t 0 := fun t ht ↦ by
    have hbd := coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 0 1 1 0 zero_lt_one
      zero_le_one (Eventually.of_forall fun s ↦ by
        rw [one_mul, show gateField p (xs_star s) (V_star s) 0 + (V_star s 0 - 0) =
            Real.tanh (xs_star s) by
          rw [gateField_zero, htE, hvE0, hgSE, div_one]; ring]
        exact abs_tanh_le_one _) ht
    have h0 : v₀ 0 = 0 := rfl
    rw [h0] at hbd; norm_num at hbd; rw [hvuE]; linarith [(abs_le.mp hbd).1]
  have hV1_le : ∀ t ∈ Icc 0 obj.tf, V_star t 1 ≤ p.vuI := fun t ht ↦ by
    have hbd := coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 1 1 1 (-20) zero_lt_one
      zero_le_one (Eventually.of_forall fun s ↦ by
        rw [one_mul, show gateField p (xs_star s) (V_star s) 1 + (V_star s 1 - -20) =
            responseT p (V_star s 2) by
          rw [gateField_one, htI, hvI0, hxl, hp.gLI_adm.zero_at_zero, hα, zero_mul, add_zero,
            div_one]; ring]
        rw [responseT_apply, hgDI, hφ, id_eq]; exact abs_tanh_le_one _) ht
    have h1 : v₀ 1 = -20 := rfl
    rw [h1] at hbd; norm_num at hbd; rw [hvuI]; linarith [(abs_le.mp hbd).2]
  have hV2_ge : ∀ t ∈ Icc 0 obj.tf, 4 ≤ V_star t 2 := fun t ht ↦ by
    have hbd := coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 2 1 3 10 zero_lt_one
      (by norm_num) (Eventually.of_forall fun s ↦ by
        rw [one_mul, show gateField p (xs_star s) (V_star s) 2 + (V_star s 2 - 10) =
            Real.tanh (xs_star s) + Real.tanh (smoothRect (-50) (V_star s 0)) -
              Real.tanh (smoothRect 0 (V_star s 1)) by
          rw [gateField_two, responseE_apply, responseI_apply, htT, hvT0, hxl,
            hp.gLT_adm.zero_at_zero, hgST, hgET, hgIT, hfE, hfI, div_one]; ring]
        have ha := abs_sub (Real.tanh (xs_star s) + Real.tanh (smoothRect (-50) (V_star s 0)))
          (Real.tanh (smoothRect 0 (V_star s 1)))
        have hb := abs_add_le (Real.tanh (xs_star s)) (Real.tanh (smoothRect (-50) (V_star s 0)))
        linarith [abs_tanh_le_one (xs_star s), abs_tanh_le_one (smoothRect (-50) (V_star s 0)),
          abs_tanh_le_one (smoothRect 0 (V_star s 1))]) ht
    have h2 : v₀ 2 = 10 := rfl
    rw [h2] at hbd; norm_num at hbd; linarith [(abs_le.mp hbd).1]
  have hP1_tf : P obj.tf 1 = 0 := (congrArg (· (1 : Fin 3)) hP_pb).trans (by simp)
  have hP1_zero : ∀ t ∈ Icc 0 obj.tf, P t 1 = 0 :=
    adjoint_one_eq_zero_of_deriv_I_eq_zero p obj hP_ac hP1_tf hP_ode <|
      (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        deriv_eq_zero_of_Iic hI_cd (fun _ hv ↦ responseI_eq_zero_of_le p hv) (hV1_le t ht)
  obtain ⟨hq_ac, hq_deriv⟩ := adjoint_two_mul_exp_deriv p obj htT hP_ac hP_ode hP1_zero
  let q : ℝ → ℝ := fun t ↦ P t 2 * Real.exp (-t)
  have hP2_neg : ∀ t ∈ Icc 0 obj.tf, P t 2 < 0 := fun t ht ↦ by
    have hq_sub : AbsolutelyContinuousOnInterval q t obj.tf := hq_ac.mono (by
      rw [uIcc_of_le ht.2, uIcc_of_le hobj.tf_pos.le]; exact Icc_subset_Icc_left ht.1)
    have hint_nn : 0 ≤ ∫ s in t..obj.tf, deriv q s := by
      rw [intervalIntegral.integral_of_le ht.2]
      exact setIntegral_nonneg_ae measurableSet_Ioc (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hq_deriv] with s hs hsm
        have hmem : s ∈ Icc 0 obj.tf := ⟨ht.1.trans hsm.1.le, hsm.2⟩
        rw [hs hmem]
        exact mul_nonneg (by linarith [hV2_ge s hmem]) (Real.exp_pos _).le)
    have hsub := hq_sub.integral_deriv_eq_sub
    have hp2 : P obj.tf 2 = -1 := by
      have h := congrArg (· (2 : Fin 3)) hP_pb
      dsimp only at h; rw [h]
      change -deriv id (V_star obj.tf 2) = -1; rw [(hasDerivAt_id _).deriv]
    have hq_tf : q obj.tf < 0 := by
      dsimp only [q]; rw [hp2]; exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
    exact neg_of_mul_neg_left (by dsimp only [q] at hsub hq_tf; linarith) (Real.exp_pos _).le
  have hE_deriv_pos : ∀ t ∈ Icc 0 obj.tf, 0 < deriv (responseE p) (V_star t 0) := fun t ht ↦ by
    have hv : -50 < V_star t 0 := hvuE ▸ hV0_gt t ht
    have hd_r : HasDerivAt (smoothRect (-50))
        (2 * (V_star t 0 - -50) / (1 + (V_star t 0 - -50) ^ 2) ^ 2) (V_star t 0) := by
      simpa only [max_eq_left (sub_nonneg.mpr hv.le)] using
        hasDerivAt_smoothRect (-50) (V_star t 0)
    have hd_E : HasDerivAt (responseE p) ((1 / Real.cosh (smoothRect (-50) (V_star t 0)) ^ 2) *
        (2 * (V_star t 0 - -50) / (1 + (V_star t 0 - -50) ^ 2) ^ 2)) (V_star t 0) := by
      rw [show responseE p = fun v ↦ Real.tanh (smoothRect (-50) v) from
        funext fun v ↦ by rw [responseE_apply, hgET, hfE]]
      exact (hasDerivAt_tanh _).comp (V_star t 0) hd_r
    rw [hd_E.deriv]
    exact mul_pos (by positivity) (div_pos (by linarith) (by positivity))
  let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let e : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have he_cd : ContDiff ℝ 1 e := Real.contDiff_exp.comp contDiff_id.neg
  let r : ℝ → ℝ := fun t ↦ P t 0 * e t
  have hr_ac : AbsolutelyContinuousOnInterval r 0 obj.tf :=
    (proj0.lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac).mul
      he_cd.contDiffOn.absolutelyContinuousOnInterval
  have hr_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), 0 < deriv r t := by
    rw [isPainAdjointODE_def] at hP_ode
    filter_upwards [hP_ode, ae_restrict_mem measurableSet_Icc] with t ht hm
    have he_d : HasDerivAt e (-e t) t :=
      (hasDerivAt_id t).fun_neg.exp.congr_deriv (by dsimp [e]; ring)
    have hP0 :
        HasDerivAt (fun s ↦ P s 0) (P t 0 - deriv (responseE p) (V_star t 0) * P t 2) t := by
      have h0 := ht.1
      rw [htE, htT, div_one, div_one] at h0
      exact h0
    have hrd : HasDerivAt r (deriv (responseE p) (V_star t 0) * (-P t 2) * e t) t :=
      (hP0.fun_mul he_d).congr_deriv (by dsimp [e]; ring)
    rw [hrd.deriv]
    exact mul_pos (mul_pos (hE_deriv_pos t hm) (neg_pos.mpr (hP2_neg t hm))) (Real.exp_pos _)
  have hint_pos : 0 < ∫ s in (0 : ℝ)..obj.tf, deriv r s := by
    rw [intervalIntegral.integral_of_le hobj.tf_pos.le]
    have hd_ioc := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hr_deriv
    refine (setIntegral_pos_iff_support_of_nonneg_ae (hd_ioc.mono fun _ h ↦ h.le)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hobj.tf_pos.le).mp
        (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hr_ac))).mpr ?_
    exact lt_of_lt_of_le
      (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_pos.mpr hobj.tf_pos)
      (measure_mono_ae <| (ae_restrict_iff' measurableSet_Ioc).mp hd_ioc |>.mono
        fun s hs hmem ↦ ⟨(hs hmem).ne', hmem⟩)
  have hsub := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hr_ac
  have hr_tf : r obj.tf = 0 := by
    have hp0 : P obj.tf 0 = 0 := (congrArg (· (0 : Fin 3)) hP_pb).trans (by simp)
    dsimp only [r]; rw [hp0, zero_mul]
  have hP00_lt : P 0 0 < 0 := by
    have hr0 : r 0 < 0 := by linarith
    simpa [r, e] using hr0
  exact ⟨p, hp, 1, 1, 1, hE, hI, hT, hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star,
    hopt, hP_pb, hP_int, hP_ode, hV0_gt, hP2_neg, hP00_lt, hP00_lt.ne⟩

/-- **Erratum 5b (`eq:Klarge` lacking upper bound)**: on a concrete `C^1` admissible system
satisfying `S'_+ < \tau_T Q` with `V_T*(t) ≤ 0` everywhere on `[0, t_f]`, there exists `K`
strictly above every lower-bound term in `eq:Klarge` (and satisfying `eq:compatibility`) for
which BOTH `K < \tau_T \dot{P_T*} - P_T*` fails a.e. AND `P_T*(t) > -\tau_T Q` everywhere on
`[0, t_f]`, so no switching time exists. -/
theorem erratum_eq_Klarge_unbounded_above :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p) (KE KI KT : ℝ≥0)
      (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
      (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
      (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
      (obj : PainControlObjective) (_hobj : IsAdmissiblePainObjective obj)
      (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
      (hxs_star : IsAdmissibleControl obj xs_star) (K : ℝ),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      obj.dSMax < p.tauT * obj.Q ∧
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      (∀ t ∈ Icc 0 obj.tf, V_star t 2 ≤ 0) ∧
      (∀ t ∈ Icc 0 obj.tf, -(deriv (responseE p) (V_star t 0) * P t 1 + V_star t 2) < K) ∧
      obj.dSMin < K ∧ p.tauT * obj.Q < K ∧
      (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
        (Real.exp (obj.tf / p.tauT) - 1) < K ∧
      tHat p.tauT obj.Q obj.dSMin obj.tf K ∈ Set.Ioo 0 obj.tf ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), ∀ PT' : ℝ,
        HasDerivAt (fun s ↦ P s 2) PT' t → ¬ (K < p.tauT * PT' - P t 2)) ∧
      (∀ t ∈ Icc 0 obj.tf, -p.tauT * obj.Q < P t 2) ∧
      (¬ ∃ t ∈ Icc 0 obj.tf, P t 2 = -p.tauT * obj.Q) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs_star t = obj.xsMax) := by
  let p := smoothRectTanhSystem 0 0 0 (-20) (-20) (-10)
  have hp := isAdmissibleGateSystem_smoothRectTanh 0 0 0 (-20) (-20) (-10)
  obtain ⟨hE, hI, hT, hE_cd, hI_cd, hT_cd⟩ := smoothRectTanh_reg 0 0 0 (-20) (-20) (-10)
  obtain ⟨htE, htI, htT, hvuE, hvuI, _, hvE0, hvI0, hvT0, hα, hxl, _, _, _,
    hgSE, hgST, _, _, hgDI, hφ⟩ := smoothRectTanhSystem_fields 0 0 0 (-20) (-20) (-10)
  let obj := smoothRectObj
  have hobj : IsAdmissiblePainObjective obj := isAdmissible_smoothRectObj
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-20, -20, -10]
  obtain ⟨xs_star, hxs_star, hopt⟩ := exists_optimalControl p hE hI hT obj
    (convex_gainPairImage_of_proportional p obj ⟨1, fun a _ ↦ by rw [hgSE, hgST, one_mul]⟩) v₀
  let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
  have hV_cont := continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
    hxs_star.ae_nonneg v₀
  let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star hV_cont
  obtain ⟨hP_ac, hP_pb, hP_int, hP_ode, hmax⟩ :=
    pontryagin_adjoint_and_maximization p hE hI hT hE_cd hI_cd hT_cd obj v₀ xs_star hxs_star hopt
  have hV0_le : ∀ t ∈ Icc 0 obj.tf, V_star t 0 ≤ p.vuE := fun t ht ↦ by
    have hbd := coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 0 1 1 (-20) zero_lt_one
      zero_le_one (Eventually.of_forall fun s ↦ by
        rw [one_mul, show gateField p (xs_star s) (V_star s) 0 + (V_star s 0 - -20) =
            Real.tanh (xs_star s) by
          rw [gateField_zero, htE, hvE0, hgSE, div_one]; ring]
        exact abs_tanh_le_one _) ht
    have h0 : v₀ 0 = -20 := rfl
    rw [h0] at hbd; norm_num at hbd; rw [hvuE]; linarith [(abs_le.mp hbd).2]
  have hV1_le : ∀ t ∈ Icc 0 obj.tf, V_star t 1 ≤ p.vuI := fun t ht ↦ by
    have hbd := coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 1 1 1 (-20) zero_lt_one
      zero_le_one (Eventually.of_forall fun s ↦ by
        rw [one_mul, show gateField p (xs_star s) (V_star s) 1 + (V_star s 1 - -20) =
            responseT p (V_star s 2) by
          rw [gateField_one, htI, hvI0, hxl, hp.gLI_adm.zero_at_zero, hα, zero_mul, add_zero,
            div_one]; ring]
        rw [responseT_apply, hgDI, hφ, id_eq]; exact abs_tanh_le_one _) ht
    have h1 : v₀ 1 = -20 := rfl
    rw [h1] at hbd; norm_num at hbd; rw [hvuI]; linarith [(abs_le.mp hbd).2]
  have hV2_bd : ∀ t ∈ Icc 0 obj.tf, V_star t 2 ∈ Icc (-12) (-8) := fun t ht ↦ by
    have hbd := coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 2 1 1 (-10) zero_lt_one
      zero_le_one (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsm
        have hrE := responseE_eq_zero_of_le p (hV0_le s hsm)
        have hrI := responseI_eq_zero_of_le p (hV1_le s hsm)
        rw [one_mul, show gateField p (xs_star s) (V_star s) 2 + (V_star s 2 - -10) =
            Real.tanh (xs_star s) by
          rw [gateField_two, htT, hvT0, hxl, hp.gLT_adm.zero_at_zero, hgST, hrE, hrI,
            div_one]; ring]
        exact abs_tanh_le_one _) ht
    have h2 : v₀ 2 = -10 := rfl
    rw [h2] at hbd; norm_num at hbd
    exact ⟨by linarith [(abs_le.mp hbd).1], by linarith [(abs_le.mp hbd).2]⟩
  have hE_zero_ae : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      deriv (responseE p) (V_star t 0) = 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      deriv_eq_zero_of_Iic hE_cd (fun _ hv ↦ responseE_eq_zero_of_le p hv) (hV0_le t ht)
  have hP0_zero : ∀ t ∈ Icc 0 obj.tf, P t 0 = 0 := by
    let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
    have hP_cont : ContinuousOn P (Icc 0 obj.tf) := uIcc_of_le hobj.tf_pos.le ▸ hP_ac.continuousOn
    exact adjoint_zero_eq_zero_of_deriv_E_eq_zero p obj
      (proj0.continuous.comp_continuousOn hP_cont) hP_int hE_zero_ae
  have hP1_tf : P obj.tf 1 = 0 := (congrArg (· (1 : Fin 3)) hP_pb).trans (by simp)
  have hP1_zero : ∀ t ∈ Icc 0 obj.tf, P t 1 = 0 :=
    adjoint_one_eq_zero_of_deriv_I_eq_zero p obj hP_ac hP1_tf hP_ode <|
      (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        deriv_eq_zero_of_Iic hI_cd (fun _ hv ↦ responseI_eq_zero_of_le p hv) (hV1_le t ht)
  obtain ⟨hq_ac, hq_deriv⟩ := adjoint_two_mul_exp_deriv p obj htT hP_ac hP_ode hP1_zero
  let q : ℝ → ℝ := fun t ↦ P t 2 * Real.exp (-t)
  have hPT_gt : ∀ t ∈ Icc 0 obj.tf, -p.tauT * obj.Q < P t 2 := fun t ht ↦ by
    have hq_sub : AbsolutelyContinuousOnInterval q t obj.tf := hq_ac.mono (by
      rw [uIcc_of_le ht.2, uIcc_of_le hobj.tf_pos.le]; exact Icc_subset_Icc_left ht.1)
    have hint_np : ∫ s in t..obj.tf, deriv q s ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.2]
      exact setIntegral_nonpos_ae measurableSet_Ioc (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hq_deriv] with s hs hsm
        have hmem : s ∈ Icc 0 obj.tf := ⟨ht.1.trans hsm.1.le, hsm.2⟩
        rw [hs hmem]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hV2_bd s hmem).2])
          (Real.exp_pos _).le)
    have hsub := hq_sub.integral_deriv_eq_sub
    have hp2 : P obj.tf 2 = -1 := by
      have h := congrArg (· (2 : Fin 3)) hP_pb
      dsimp only at h; rw [h]
      change -deriv id (V_star obj.tf 2) = -1; rw [(hasDerivAt_id _).deriv]
    have hqt : -Real.exp (-1) ≤ P t 2 * Real.exp (-t) := by
      have hqtf : q obj.tf = -Real.exp (-1) := by
        dsimp only [q]; rw [hp2, show obj.tf = 1 from rfl]; ring
      dsimp only [q] at hsub hqtf; linarith
    have hexp_le : Real.exp (t - 1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by change 0 ≤ t ∧ t ≤ 1 at ht; linarith [ht.2])
    have hP2_ge : -1 ≤ P t 2 := by
      have hmul := mul_le_mul_of_nonneg_right hqt (Real.exp_pos t).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
        neg_mul, ← Real.exp_add, neg_add_eq_sub] at hmul
      linarith
    rw [htT]; change -1 * (2 : ℝ) < P t 2; linarith
  have htf_eq : obj.tf = 1 := rfl
  have hdSMax_eq : obj.dSMax = 1 := rfl
  have hdSMin_eq : obj.dSMin = 1 := rfl
  have hQ_eq : obj.Q = 2 := rfl
  have hfinal : obj.dSMax < p.tauT * obj.Q := by rw [htT, hdSMax_eq, hQ_eq]; norm_num
  have hKQ : p.tauT * obj.Q < (20 : ℝ) := by rw [htT, hQ_eq]; norm_num
  have hKexp : (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
      (Real.exp (obj.tf / p.tauT) - 1) < (20 : ℝ) := by
    rw [htT, htf_eq, hQ_eq, hdSMin_eq, div_one]
    rw [div_lt_iff₀ (by linarith [Real.exp_one_gt_two])]
    linarith [Real.exp_one_gt_two]
  have htHat_mem : tHat p.tauT obj.Q obj.dSMin obj.tf 20 ∈ Set.Ioo 0 obj.tf :=
    (tHat_mem_Ioo_of_K_gt hp.tauT_pos hobj.tf_pos hfinal hKQ hKexp).2.2
  have hnot_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), ∀ PT' : ℝ,
      HasDerivAt (fun s ↦ P s 2) PT' t → ¬ ((20 : ℝ) < p.tauT * PT' - P t 2) := by
    rw [isPainAdjointODE_def] at hP_ode
    filter_upwards [hP_ode, ae_restrict_mem measurableSet_Icc] with t ht hm PT' hPT'
    have huniq : PT' = P t 2 + V_star t 2 := by
      have h := hPT'.unique ht.2.2
      rw [hP1_zero t hm, mul_zero, zero_div, sub_zero, htT, div_one] at h
      exact h
    rw [huniq, htT]; linarith [(hV2_bd t hm).2]
  have hae_max : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs_star t = obj.xsMax := by
    filter_upwards [ae_eq_xsMax_of_gt_adjoint p obj hxs_star hP0_zero hmax,
      ae_restrict_mem measurableSet_Icc] with t ht hm
    exact ht (hPT_gt t hm)
  exact ⟨p, hp, 1, 1, 1, hE, hI, hT, hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star, 20,
    hfinal, hopt, fun t ht ↦ by linarith [(hV2_bd t ht).2],
    fun t ht ↦ by rw [hP1_zero t ht, mul_zero, zero_add]; linarith [(hV2_bd t ht).1],
    by rw [hdSMin_eq]; norm_num, hKQ, hKexp, htHat_mem, hnot_deriv, hPT_gt,
    fun ⟨t, ht, heq⟩ ↦ absurd heq (hPT_gt t ht).ne', hae_max⟩

/-- **Erratum 6 (`eq:characterizationoptimaltimechange`, `-Q` sign)**: on an actual global
optimal switching trajectory of a `C^1` admissible `GateControlSystem` and `PainControlObjective`
satisfying all Theorem 5 hypotheses with `x_s_min < x_s_max` and `0 < Q`, the derivative of
`-∫_0^{t_f} Q g_{sT}(x_s^*(\sigma; s)) d\sigma` at the optimal switching time `t_*` is
`+Q (g_{sT}(\overline{x_s}) - g_{sT}(\underline{x_s})) > 0`, so the true stationarity equation
holds (`= 0`) while the literal `-Q` expression in `eq:characterizationoptimaltimechange` equals
`-2 Q (g_{sT}(\overline{x_s}) - g_{sT}(\underline{x_s})) < 0`. -/
theorem erratum_characterization_sign :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p) (KE KI KT : ℝ≥0)
      (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
      (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
      (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
      (obj : PainControlObjective) (_hobj : IsAdmissiblePainObjective obj)
      (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
      (hxs_star : IsAdmissibleControl obj xs_star) (K t_star : ℝ),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      let V_bang := bangBangTrajectory p hE hI hT obj v₀ t_star
      let z := bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star
      obj.dSMax < p.tauT * obj.Q ∧ p.tauT * obj.Q < K ∧
      (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
        (Real.exp (obj.tf / p.tauT) - 1) < K ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
        K < p.tauT * V_star t 2 - (p.tauT / p.tauI) * deriv (responseT p) (V_star t 2) * P t 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseE p) (V_star t 0) = 0) ∧
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      t_star ∈ Set.Ioo 0 obj.tf ∧ P t_star 2 = -p.tauT * obj.Q ∧
      tHat p.tauT obj.Q obj.dSMin obj.tf K < t_star ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs_star t = bangBangControl obj t_star t) ∧
      EqOn V_star V_bang (Icc 0 obj.tf) ∧
      IsMinOn (bangBangCost p hE hI hT obj v₀) (Icc 0 obj.tf) t_star ∧
      p.gST obj.xsMin < p.gST obj.xsMax ∧
      0 < obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) ∧
      deriv (fun s ↦ -∫ σ in (0 : ℝ)..obj.tf, obj.Q * p.gST (bangBangControl obj s σ)) t_star =
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) ∧
      (∫ σ in t_star..obj.tf, V_bang σ 2 * z σ 2) +
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
        deriv obj.S (V_bang obj.tf 2) * z obj.tf 2 = 0 ∧
      (∫ σ in t_star..obj.tf, V_bang σ 2 * z σ 2) -
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
        deriv obj.S (V_bang obj.tf 2) * z obj.tf 2 =
        -2 * obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) ∧
      (∫ σ in t_star..obj.tf, V_bang σ 2 * z σ 2) -
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
        deriv obj.S (V_bang obj.tf 2) * z obj.tf 2 < 0 := by
  obtain ⟨p, hp, KE, KI, KT, hE, hI, hT, hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star,
    K, _, hxs_lt, hfinal, hKQ, hKexp, hK_upper, hE_zero, hopt, _, _, _, _, _, _⟩ :=
    exists_bangBang_switching_witness
  obtain ⟨t_star, hts_ioo, hPT_ts, hth_lt, hae, hEq, hmin, hchar⟩ :=
    optimalControl_switching_characterization p hE hI hT hE_cd hI_cd hT_cd obj hfinal v₀
      xs_star hxs_star hopt hE_zero hKQ hKexp hK_upper
  have hg_lt : p.gST obj.xsMin < p.gST obj.xsMax :=
    hp.gST_adm.strictMonoOn hobj.xsMin_nonneg (hobj.xsMin_nonneg.trans hobj.xs_le) hxs_lt
  have hQdiff_pos : 0 < obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) :=
    mul_pos hobj.Q_pos (sub_pos.mpr hg_lt)
  have hderiv :
      deriv (fun s ↦ -∫ σ in (0 : ℝ)..obj.tf, obj.Q * p.gST (bangBangControl obj s σ)) t_star =
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) :=
    (hasDerivAt_neg_Q_integral_bangBang p obj hts_ioo).deriv
  have hlit_eq :
      (∫ σ in t_star..obj.tf,
          bangBangTrajectory p hE hI hT obj v₀ t_star σ 2 *
            bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star σ 2) -
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
        deriv obj.S (bangBangTrajectory p hE hI hT obj v₀ t_star obj.tf 2) *
          bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star obj.tf 2 =
        -2 * obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) := by
    linarith [hchar]
  exact ⟨p, hp, KE, KI, KT, hE, hI, hT, hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star,
    K, t_star, hfinal, hKQ, hKexp, hK_upper, hE_zero, hopt, hts_ioo, hPT_ts, hth_lt, hae, hEq,
    hmin, hg_lt, hQdiff_pos, hderiv, hchar, hlit_eq, by linarith⟩

end OptimalControlErrata

/-! ### 4. Erratum 10: Defective Jordan-block counterexample to Section 3 asymptotic decay -/

section AsymptoticDecayErrata

/-- **Erratum 10 (Section 3, asymptotic decay remark, lines 429–434)**: the remark claims
`\limsup_{t→∞} e^{\min\{\mathrm{Re} λ_1,\mathrm{Re} λ_2,\mathrm{Re} λ_2\} t}`
`‖V(t) - V(∞)‖ ∈ ℝ_+`, printing un-negated real parts (and repeating `λ_2`), and even under
the intended spectral abscissa `-max_i \mathrm{Re} λ_i = 1` fails at a defective Jordan
block. For Remark 2's admissible `bcsTanhSystem` with `τ_k = 1`, `v_{E0} = v_{I0} = -10`,
`v_{T0} = 1`, `V_{uk} = 0`, `α_{cI} = 0`, `x_l = 0`, and `x_s = 0`,
`statState p 0 = (-10, -10 + tanh 1, 1)` avoids all thresholds and the Jacobian has triple
eigenvalue `-1` (`charpoly = (X + C 1) ^ 3`), yet arbitrarily close `gateTrajectory`
perturbations satisfy `exp (1 * t) * ‖V t - statState p 0‖ → ∞` (unbounded above) while
`exp ((-1) * t) * ‖V t - statState p 0‖ → 0`. -/
theorem erratum_asymptotic_decay_jordan_block :
    let p := bcsTanhSystem 1 1 1 0 0 0 (-10) (-10) 1 0 0
      1 1 1 1 1 1 1 1 1 1 1
    ∃ (_hp : IsAdmissibleGateSystem p) (hE : LipschitzWith 1 (responseE p))
      (hI : LipschitzWith 1 (responseI p)) (hT : LipschitzWith 1 (responseT p)),
      let dE := deriv (responseE p) (statState p 0 0)
      let dI := deriv (responseI p) (statState p 0 1)
      let dT := deriv (responseT p) (statState p 0 2)
      statState p 0 = WithLp.toLp 2 ![-10, -10 + Real.tanh 1, 1] ∧
      statState p 0 0 ≠ p.vuE ∧ statState p 0 1 ≠ p.vuI ∧ statState p 0 2 ≠ p.vuT ∧
      dE = 0 ∧ dI = 0 ∧ dT = 1 / Real.cosh 1 ^ 2 ∧ 0 < dT ∧
      (gateJacobianMatrix p dE dI dT).charpoly = (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 3 ∧
      (∀ z : ℂ, Polynomial.aeval z (gateJacobianMatrix p dE dI dT).charpoly = 0 →
        z = -1 ∧ z.re < 0) ∧
      ∀ δ > (0 : ℝ), ∃ V : ℝ → EuclideanSpace ℝ (Fin 3),
        ‖V 0 - statState p 0‖ < δ ∧ (∀ t ≥ (0 : ℝ), -10 ≤ V t 1 ∧ V t 1 < -9) ∧
        ContinuousOn V (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (gateField p 0 (V t)) (Set.Ici 0) t) ∧
        (∀ {tf : ℝ} (htf : 0 ≤ tf)
          (hxs_m : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℝ)) (volume.restrict (Icc 0 tf)))
          (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) t),
          EqOn (gateTrajectory p hE hI hT htf (fun _ ↦ 0) hxs_m hxs_nn (V 0)) V (Icc 0 tf)) ∧
        Tendsto (fun t ↦ Real.exp (1 * t) * ‖V t - statState p 0‖) atTop atTop ∧
        ¬ BddAbove ((fun t ↦ Real.exp (1 * t) * ‖V t - statState p 0‖) '' Set.Ici 0) ∧
        Tendsto (fun t ↦ Real.exp ((-1) * t) * ‖V t - statState p 0‖) atTop (𝓝 0) := by
  intro p
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have ha : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hp : IsAdmissibleGateSystem p := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1 0 0 0
    (-10) (-10) 1 0 ha le_rfl h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
  have hE : LipschitzWith 1 (responseE p) :=
    (lipschitzWith_responseE_bcsTanhSystem h1 h1 h1 0 0 0 (-10) (-10) 1 0 ha le_rfl
      h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1).weaken (le_of_eq (by change (1 : ℝ≥0) * 1 = 1; simp))
  have hI : LipschitzWith 1 (responseI p) :=
    (lipschitzWith_responseI_bcsTanhSystem h1 h1 h1 0 0 0 (-10) (-10) 1 0 ha le_rfl
      h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1).weaken (le_of_eq (by change (1 : ℝ≥0) * 1 = 1; simp))
  have hT : LipschitzWith 1 (responseT p) :=
    (lipschitzWith_responseT_bcsTanhSystem h1 h1 h1 0 0 0 (-10) (-10) 1 0 ha le_rfl
      h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1).weaken
        (le_of_eq (by change (1 : ℝ≥0) * 1 * 1 = 1; simp))
  obtain ⟨htE, htI, htT, hvuE, hvuI, hvuT, hvE0, hvI0, hvT0, hα, hxl⟩ :=
    bcsTanhSystem_scalars 1 1 1 0 0 0 (-10) (-10) 1 0 0 1 1 1 1 1 1 1 1 1 1 1
  obtain ⟨hfE, hfI, hfT, _, _, _, _, hgDI, _, hgET, hgIT, hφ, _⟩ :=
    bcsTanhSystem_maps 1 1 1 0 0 0 (-10) (-10) 1 0 0 1 1 1 1 1 1 1 1 1 1 1
  have hrE_neg : ∀ u ≤ 0, responseE p u = 0 := fun u hu ↦ by
    rw [responseE_apply, hgET, hfE]; simp [max_eq_right hu]
  have hrI_neg : ∀ u ≤ 0, responseI p u = 0 := fun u hu ↦ by
    rw [responseI_apply, hgIT, hfI]; simp [max_eq_right hu]
  have hrT_pos : ∀ u ≥ 0, responseT p u = Real.tanh u := fun u hu ↦ by
    rw [responseT_apply, hgDI, hφ, hfT]; simp [max_eq_left hu]
  have hVE0 : statVE p 0 = -10 := by
    rw [statVE_apply, hvE0, hp.gSE_adm.zero_at_zero, add_zero]
  have hcCI : constCI p = -10 := by
    rw [constCI_apply, hvI0, hxl, hp.gLI_adm.zero_at_zero, hα, zero_mul, add_zero, add_zero]
  have hcCT : constCT p 0 = 1 := by
    rw [constCT_apply, hvT0, hp.gST_adm.zero_at_zero, hxl, hp.gLT_adm.zero_at_zero,
      add_zero, add_zero]
  have hVT0 : statVT p 0 = 1 := by
    refine (strictMono_statEquilibriumMap p 0).injective ?_
    rw [statVT_spec, statEquilibriumMap_apply, hcCI, hcCT, hVE0, hrE_neg (-10) (by norm_num),
      hrT_pos 1 zero_le_one, hrI_neg (-10 + Real.tanh 1) (by linarith [tanh_lt_one 1])]
  have hVI0 : statVI p 0 = -10 + Real.tanh 1 := by
    rw [statVI_apply, hcCI, hVT0, hrT_pos 1 zero_le_one]
  have hstat : statState p 0 = WithLp.toLp 2 ![-10, -10 + Real.tanh 1, 1] := by
    ext i; fin_cases i <;> [exact hVE0; exact hVI0; exact hVT0]
  have hdE : deriv (responseE p) (statState p 0 0) = 0 := by
    rw [statState_zero, hVE0, EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (Iio_mem_nhds (by norm_num : (-10 : ℝ) < 0)) fun u hu ↦ hrE_neg u hu.le), deriv_const]
  have hdI : deriv (responseI p) (statState p 0 1) = 0 := by
    rw [statState_one, hVI0, EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (Iio_mem_nhds (by linarith [tanh_lt_one 1] : -10 + Real.tanh 1 < 0))
      fun u hu ↦ hrI_neg u hu.le), deriv_const]
  have hdT : deriv (responseT p) (statState p 0 2) = 1 / Real.cosh 1 ^ 2 := by
    rw [statState_two, hVT0, EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (Ioi_mem_nhds zero_lt_one) fun u hu ↦ hrT_pos u hu.le), (hasDerivAt_tanh 1).deriv]
  have hchar : (gateJacobianMatrix p (deriv (responseE p) (statState p 0 0))
      (deriv (responseI p) (statState p 0 1)) (deriv (responseT p) (statState p 0 2))).charpoly =
      (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 3 := by
    rw [charpoly_gateJacobianMatrix, hdI, htE, htI, htT]
    simp only [div_one, mul_one, zero_mul, add_zero, map_add, Polynomial.C_1]; ring
  have hroots : ∀ z : ℂ, Polynomial.aeval z (gateJacobianMatrix p
      (deriv (responseE p) (statState p 0 0)) (deriv (responseI p) (statState p 0 1))
      (deriv (responseT p) (statState p 0 2))).charpoly = 0 → z = -1 ∧ z.re < 0 := fun z hz ↦ by
    rw [hchar, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      pow_eq_zero_iff (by norm_num : 3 ≠ 0), map_one, add_eq_zero_iff_eq_neg] at hz
    subst hz; exact ⟨rfl, by simp⟩
  refine ⟨hp, hE, hI, hT, hstat, by rw [statState_zero, hVE0, hvuE]; norm_num,
    by rw [statState_one, hVI0, hvuI]; linarith [tanh_lt_one 1],
    by rw [statState_two, hVT0, hvuT]; norm_num, hdE, hdI, hdT,
    hdT ▸ div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos 1)), hchar, hroots, ?_⟩
  intro δ hδ
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ) zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hcont_tanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh x).continuousAt
  let φ : ℝ → ℝ := fun s ↦ Real.exp s * Real.tanh (1 + η * Real.exp (-s))
  have hφ_cont : Continuous φ := Real.continuous_exp.mul (hcont_tanh.comp
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg))))
  let Ifun : ℝ → ℝ := fun t ↦ Real.tanh 1 + ∫ s in (0 : ℝ)..t, φ s
  have hI_deriv (t : ℝ) : HasDerivAt Ifun (φ t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 t)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφ_cont.continuousAt).const_add _
  have hexp_int (t : ℝ) : (∫ s in (0 : ℝ)..t, Real.exp s) = Real.exp t - 1 := by
    simpa only [Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable 0 t)
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let V : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    (-10 : ℝ) • e₀ + (-10 + Real.exp (-t) * Ifun t) • e₁ + (1 + η * Real.exp (-t)) • e₂
  have hVc : ∀ t : ℝ, V t 0 = -10 ∧ V t 1 = -10 + Real.exp (-t) * Ifun t ∧
      V t 2 = 1 + η * Real.exp (-t) := fun t ↦ ⟨by simp [V, e₀, e₁, e₂],
    by simp [V, e₀, e₁, e₂], by simp [V, e₀, e₁, e₂]⟩
  have ht1_nn : 0 ≤ Real.tanh 1 := isAdmissibleSynapticGain_tanh.nonneg 1 zero_le_one
  have hV1_bd : ∀ t ≥ (0 : ℝ), -10 ≤ V t 1 ∧ V t 1 < -9 := fun t ht ↦ by
    have hφ_bd : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ Real.exp s := fun s ↦
      ⟨mul_nonneg (Real.exp_pos s).le (isAdmissibleSynapticGain_tanh.nonneg _ (by positivity)),
       mul_le_of_le_one_right (Real.exp_pos s).le (tanh_lt_one _).le⟩
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, φ s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ (hφ_bd s).1
    have hint_le : (∫ s in (0 : ℝ)..t, φ s) ≤ Real.exp t - 1 :=
      (intervalIntegral.integral_mono_on ht (hφ_cont.intervalIntegrable 0 t)
        (Real.continuous_exp.intervalIntegrable 0 t) fun s _ ↦ (hφ_bd s).2).trans_eq (hexp_int t)
    have hI_lt : Ifun t < Real.exp t := by dsimp only [Ifun]; linarith [tanh_lt_one 1]
    have hexp_mul : Real.exp (-t) * Ifun t < 1 :=
      (mul_lt_mul_of_pos_left hI_lt (Real.exp_pos (-t))).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    rw [(hVc t).2.1]
    exact ⟨by linarith [mul_nonneg (Real.exp_pos (-t)).le (add_nonneg ht1_nn hint_nn)], by linarith⟩
  have hV0_norm : ‖V 0 - statState p 0‖ < δ := by
    have hsq : ‖V 0 - statState p 0‖ ^ 2 = η ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (V 0 0 - statState p 0 0) ^ 2 + (V 0 1 - statState p 0 1) ^ 2 +
        (V 0 2 - statState p 0 2) ^ 2 = η ^ 2
      rw [(hVc 0).1, (hVc 0).2.1, (hVc 0).2.2, statState_zero, statState_one, statState_two,
        hVE0, hVI0, hVT0]; simp [Ifun]
    have hlt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    rwa [sq_eq_sq₀ (norm_nonneg _) hη_pos.le |>.mp hsq]
  have hVd (t : ℝ) : HasDerivAt V ((0 : ℝ) • e₀ +
      (-Real.exp (-t) * Ifun t + Real.exp (-t) * φ t) • e₁ + (-(η * Real.exp (-t))) • e₂) t := by
    have he_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      (hasDerivAt_id t).fun_neg.exp.congr_deriv (by simp)
    have hd1 : HasDerivAt (fun s : ℝ ↦ -10 + Real.exp (-s) * Ifun s)
        (-Real.exp (-t) * Ifun t + Real.exp (-t) * φ t) t :=
      ((he_d.mul (hI_deriv t)).const_add (-10 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + η * Real.exp (-s)) (-(η * Real.exp (-t))) t :=
      ((he_d.const_mul η).const_add (1 : ℝ)).congr_deriv (by ring)
    exact (((hasDerivAt_const t (-10 : ℝ)).smul_const e₀).add (hd1.smul_const e₁)).add
      (hd2.smul_const e₂)
  have hV_cont_global : Continuous V :=
    continuous_iff_continuousAt.mpr fun t ↦ (hVd t).continuousAt
  have hV_deriv_all : ∀ t ≥ (0 : ℝ), HasDerivAt V (gateField p 0 (V t)) t := fun t ht ↦ by
    have hlhs : (0 : ℝ) • e₀ + (-Real.exp (-t) * Ifun t + Real.exp (-t) * φ t) • e₁ +
        (-(η * Real.exp (-t))) • e₂ = WithLp.toLp 2
          ![0, -Real.exp (-t) * Ifun t + Real.exp (-t) * φ t, -(η * Real.exp (-t))] := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂]
    have hfield : (0 : ℝ) • e₀ + (-Real.exp (-t) * Ifun t + Real.exp (-t) * φ t) • e₁ +
        (-(η * Real.exp (-t))) • e₂ = gateField p 0 (V t) := by
      rw [hlhs]; ext i; fin_cases i
      · change 0 = gateField p 0 (V t) 0
        rw [gateField_zero, (hVc t).1, htE, hvE0, hp.gSE_adm.zero_at_zero]; ring
      · change -Real.exp (-t) * Ifun t + Real.exp (-t) * φ t = gateField p 0 (V t) 1
        have hV2_pos : 0 ≤ V t 2 := by rw [(hVc t).2.2]; positivity
        rw [gateField_one, (hVc t).2.1, htI, hvI0, hxl, hp.gLI_adm.zero_at_zero, hα, zero_mul,
          hrT_pos (V t 2) hV2_pos, (hVc t).2.2]
        dsimp only [φ]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; ring
      · change -(η * Real.exp (-t)) = gateField p 0 (V t) 2
        rw [gateField_two, (hVc t).2.2, htT, hvT0, hxl, hp.gST_adm.zero_at_zero,
          hp.gLT_adm.zero_at_zero, (hVc t).1, hrE_neg (-10) (by norm_num),
          hrI_neg (V t 1) (by linarith [(hV1_bd t ht).2])]; ring
    exact (hVd t).congr_deriv hfield
  have hV_eq_gate : ∀ {tf : ℝ} (htf : 0 ≤ tf)
      (hxs_m : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℝ)) (volume.restrict (Icc 0 tf)))
      (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) t),
      EqOn (gateTrajectory p hE hI hT htf (fun _ ↦ 0) hxs_m hxs_nn (V 0)) V (Icc 0 tf) := by
    intro tf htf hxs_m hxs_nn
    have hg_cont : Continuous (fun s ↦ gateField p 0 (V s)) :=
      (lipschitzWith_gateField p hE hI hT 0).continuous.comp hV_cont_global
    refine ((isCaratheodoryLipschitzOn_gateField p hE hI hT htf (fun _ ↦ 0) hxs_m
      hxs_nn).eqOn_forwardSol_of_eq_add_intervalIntegral hV_cont_global.continuousOn
      fun t ht ↦ ?_).symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hV_deriv_all s (uIcc_of_le ht.1 ▸ hs).1) (hg_cont.intervalIntegrable 0 t),
      add_sub_cancel]
  let c₀ : ℝ := η / Real.cosh 2 ^ 2
  have hc₀ : 0 < c₀ := by positivity
  have hlow_exp : ∀ t ≥ (0 : ℝ), c₀ * t ≤ Real.exp (1 * t) * ‖V t - statState p 0‖ := fun t ht ↦ by
    have hmvt : ∀ s ≥ (0 : ℝ),
        c₀ ≤ Real.exp s * (Real.tanh (1 + η * Real.exp (-s)) - Real.tanh 1) := fun s hs ↦ by
      have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x ↦ 1 / Real.cosh x ^ 2)
        (by linarith [mul_pos hη_pos (Real.exp_pos (-s))] : (1 : ℝ) < 1 + η * Real.exp (-s))
        hcont_tanh.continuousOn fun x _ ↦ hasDerivAt_tanh x
      have hderiv_ge : 1 / Real.cosh 2 ^ 2 ≤ 1 / Real.cosh c ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos (Real.cosh_pos c)) (pow_le_pow_left₀
          (Real.cosh_pos c).le (cosh_le_cosh_of_nonneg (by linarith [hc.1])
            (hc.2.le.trans (by nlinarith))) 2)
      rw [show (1 + η * Real.exp (-s)) - 1 = η * Real.exp (-s) by ring] at hslope
      have hsub_ge : (1 / Real.cosh 2 ^ 2) * (η * Real.exp (-s)) ≤
          Real.tanh (1 + η * Real.exp (-s)) - Real.tanh 1 :=
        (mul_le_mul_of_nonneg_right hderiv_ge (by positivity)).trans
          (by rw [hslope, div_mul_cancel₀ _ (mul_pos hη_pos (Real.exp_pos (-s))).ne'])
      have hexp_inv : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he_id : c₀ = Real.exp s * ((1 / Real.cosh 2 ^ 2) * (η * Real.exp (-s))) := by
        dsimp only [c₀]; linear_combination -(η / Real.cosh 2 ^ 2) * hexp_inv
      exact he_id ▸ mul_le_mul_of_nonneg_left hsub_ge (Real.exp_pos s).le
    have hdiff_cont : Continuous (fun s : ℝ ↦ Real.exp s *
        (Real.tanh (1 + η * Real.exp (-s)) - Real.tanh 1)) :=
      Real.continuous_exp.mul ((hcont_tanh.comp (continuous_const.add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))).sub continuous_const)
    have hV1_diff : V t 1 - statState p 0 1 = Real.exp (-t) *
        ∫ s in (0 : ℝ)..t, Real.exp s * (Real.tanh (1 + η * Real.exp (-s)) - Real.tanh 1) := by
      have hint_sub := intervalIntegral.integral_sub (hφ_cont.intervalIntegrable (μ := volume) 0 t)
        ((Real.continuous_exp.mul_const (Real.tanh 1)).intervalIntegrable (μ := volume) 0 t)
      rw [intervalIntegral.integral_congr
          (g := fun s ↦ Real.exp s * (Real.tanh (1 + η * Real.exp (-s)) - Real.tanh 1))
          (fun s _ ↦ by dsimp only [φ]; ring),
        intervalIntegral.integral_mul_const, hexp_int] at hint_sub
      rw [(hVc t).2.1, statState_one, hVI0, hint_sub]; dsimp only [Ifun]
      have hmul : Real.exp (-t) * (Real.tanh 1 * Real.exp t) = Real.tanh 1 := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hint_ge : c₀ * t ≤
        ∫ s in (0 : ℝ)..t, Real.exp s * (Real.tanh (1 + η * Real.exp (-s)) - Real.tanh 1) := by
      have hm := intervalIntegral.integral_mono_on ht
        (continuous_const.intervalIntegrable (μ := volume) 0 t)
        (hdiff_cont.intervalIntegrable (μ := volume) 0 t) fun s hs ↦ hmvt s hs.1
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t c₀] using hm
    have hnorm_ge : |V t 1 - statState p 0 1| ≤ ‖V t - statState p 0‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (V t - statState p 0) 1
    calc c₀ * t ≤ Real.exp (1 * t) * (V t 1 - statState p 0 1) := by
          rw [one_mul, hV1_diff, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            one_mul]; exact hint_ge
      _ ≤ Real.exp (1 * t) * ‖V t - statState p 0‖ := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans hnorm_ge) (Real.exp_pos _).le
  have htend_top : Tendsto (fun t ↦ Real.exp (1 * t) * ‖V t - statState p 0‖) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hlow_exp)
      (tendsto_id.const_mul_atTop hc₀)
  have hnot_bdd :
      ¬ BddAbove ((fun t ↦ Real.exp (1 * t) * ‖V t - statState p 0‖) '' Set.Ici 0) := by
    rintro ⟨B, hB⟩
    obtain ⟨T, hT_mem⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_top (B + 1))
    linarith [hB ⟨max T 0, le_max_right _ _, rfl⟩, hT_mem (max T 0) (le_max_left _ _)]
  have htend_zero : Tendsto (fun t ↦ Real.exp ((-1) * t) * ‖V t - statState p 0‖) atTop (𝓝 0) := by
    have hbd_all : ∀ t ≥ (0 : ℝ), ‖V t - statState p 0‖ ≤ 3 := fun t ht ↦ by
      have h0 : |(V t - statState p 0) 0| = 0 := by
        rw [PiLp.sub_apply, (hVc t).1, statState_zero, hVE0]; norm_num
      have h1_abs : |(V t - statState p 0) 1| ≤ 2 := by
        have hbd := hV1_bd t ht; rw [PiLp.sub_apply, statState_one, hVI0, abs_le]
        constructor <;> linarith [tanh_lt_one 1]
      have h2_abs : |(V t - statState p 0) 2| ≤ 1 := by
        rw [PiLp.sub_apply, (hVc t).2.2, statState_two, hVT0, add_sub_cancel_left,
          abs_of_nonneg (by positivity)]
        exact (mul_le_mul hη_le1 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_abs ((V t - statState p 0) 0),
        ← sq_abs ((V t - statState p 0) 1), ← sq_abs ((V t - statState p 0) 2)]
      nlinarith [h0, h1_abs, h2_abs, abs_nonneg ((V t - statState p 0) 0),
        abs_nonneg ((V t - statState p 0) 1), abs_nonneg ((V t - statState p 0) 2)]
    refine squeeze_zero' (g := fun t : ℝ ↦ 3 * Real.exp (-t))
      (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      ((eventually_ge_atTop 0).mono fun t ht ↦ by
        rw [neg_one_mul, mul_comm (Real.exp (-t)) _]
        exact mul_le_mul_of_nonneg_right (hbd_all t ht) (Real.exp_pos _).le)
      (by simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (3 : ℝ))
  exact ⟨V, hV0_norm, hV1_bd, hV_cont_global.continuousOn,
    fun t ht ↦ (hV_deriv_all t ht).hasDerivWithinAt, hV_eq_gate, htend_top, hnot_bdd, htend_zero⟩

end AsymptoticDecayErrata

end Papers.arxiv_2501_14821

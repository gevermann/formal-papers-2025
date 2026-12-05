module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.LyapunovCore
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Error-Energy Decay and Pointwise `L∞` Transport Regulation

Proves `error_energy_deriv_le`, `error_L2_tendsto_zero`, the explicit characteristic formulas
`\eqref{eq:alpha_solution}`–`\eqref{eq:alpha_solution_2}` for the cascaded transport system,
and pointwise `L∞` error regulation for `arXiv:2505.07353v1` (`IFAC_TrafficFlow.tex`, Section 4).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology

section ErrorLyapunov

theorem error_energy_deriv_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) :
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let p := lyapV3Weight P
    let d := min (P.gamma * P.lam) (P.gamma * P.mu)
    ∃ E' : ℝ → ℝ, ContinuousOn E' (Ici (0 : ℝ)) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (errorEnergy P e eps) (E' t) (Ici (0 : ℝ)) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        E' t ≤ -(d * errorEnergy P e eps t) +
          2 * p * Real.exp P.gamma * (2 * P.cBar) *
            spatialL2Norm (fun x ↦ eps x t) * spatialL2Norm (fun x ↦ sol.u x t)) := by
  intro e eps p d
  rcases errorEnergy_hasDerivWithinAt_and_bound sol with ⟨hE'_cont, hE'_d, hE'_le⟩
  refine ⟨_, hE'_cont, hE'_d, fun t ht ↦ ?_⟩
  have heps_s := intervalIntegral.continuousOn_slice_left
    ((isC1OnStrip_iff _ _ _).mp (sol.hv_c1.sub sol.hvHat_c1)).1 ht
  have hu_s := intervalIntegral.continuousOn_slice_left ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1 ht
  have hcHat_s := intervalIntegral.continuousOn_slice_left
    ((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).1 ht
  have hexp_pos : ContinuousOn (fun x ↦ Real.exp (P.gamma * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hcross : ∫ x in (0 : ℝ)..1,
      Real.exp (P.gamma * x) * eps x t * (c x - sol.cHat x t) * sol.u x t ≤
      Real.exp P.gamma * (2 * P.cBar) *
        (spatialL2Norm (fun x ↦ eps x t) * spatialL2Norm (fun x ↦ sol.u x t)) := by
    have hmono : ∫ x in (0 : ℝ)..1,
        Real.exp (P.gamma * x) * eps x t * (c x - sol.cHat x t) * sol.u x t ≤
        Real.exp P.gamma * (2 * P.cBar) * ∫ x in (0 : ℝ)..1, |eps x t| * |sol.u x t| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((((hexp_pos.mul heps_s).mul (sol.hc_cont.sub hcHat_s)).mul
          hu_s).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul (heps_s.abs.mul hu_s.abs)).intervalIntegrable_of_Icc zero_le_one)
        fun x hx ↦ ?_
      have hc_diff : |c x - sol.cHat x t| ≤ 2 * P.cBar :=
        (abs_sub _ _).trans (by linarith [sol.hc_bound x hx, sol.hcHat_bound x hx t ht])
      have hexp_le : Real.exp (P.gamma * x) ≤ Real.exp P.gamma :=
        Real.exp_le_exp.mpr (by nlinarith [P.hgamma, hx.2])
      calc Real.exp (P.gamma * x) * eps x t * (c x - sol.cHat x t) * sol.u x t
          ≤ |Real.exp (P.gamma * x) * eps x t * (c x - sol.cHat x t) * sol.u x t| := le_abs_self _
        _ = Real.exp (P.gamma * x) * |c x - sol.cHat x t| * (|eps x t| * |sol.u x t|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
        _ ≤ Real.exp P.gamma * (2 * P.cBar) * (|eps x t| * |sol.u x t|) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hexp_le hc_diff (abs_nonneg _) (Real.exp_pos _).le)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcs_sqrt : ∫ x in (0 : ℝ)..1, |eps x t| * |sol.u x t| ≤
        spatialL2Norm (fun x ↦ eps x t) * spatialL2Norm (fun x ↦ sol.u x t) := by
      rw [spatialL2Norm_def, spatialL2Norm_def, spatialL2Sq_def, spatialL2Sq_def,
        ← Real.sqrt_mul (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le (intervalIntegral_cauchy_schwarz zero_le_one heps_s hu_s)
    exact hmono.trans (mul_le_mul_of_nonneg_left hcs_sqrt
      (mul_nonneg (Real.exp_pos _).le (by linarith [P.hcBar])))
  have hp := lyapV3Weight_pos P
  have h1_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h2_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hd_le : d * errorEnergy P e eps t ≤
      P.gamma * P.lam * (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2) +
        p * P.mu * P.gamma * (∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2) := by
    rw [errorEnergy_def, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) h1_nn)
      (mul_le_mul_of_nonneg_right (by
        have := mul_le_mul_of_nonneg_right (min_le_right (P.gamma * P.lam) (P.gamma * P.mu)) hp.le
        linarith) h2_nn)
  have hvn : 0 ≤ varpiNormSq sol.u sol.v t := by
    rw [varpiNormSq_def]; exact add_nonneg (spatialL2Sq_nonneg _) (spatialL2Sq_nonneg _)
  have h_e1 : 0 ≤ P.lam * Real.exp (-P.gamma) * (e 1 t) ^ 2 :=
    mul_nonneg (mul_nonneg P.hlam.le (Real.exp_pos _).le) (sq_nonneg _)
  have h_re : 0 ≤ 2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) *
      varpiNormSq sol.u sol.v t :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le P.hrho.le) (Real.exp_pos _).le)
      (spatialL2Sq_nonneg _)) hvn
  have h_reps : 0 ≤ 2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.le) P.hrho.le)
      (spatialL2Sq_nonneg _)) hvn
  have hc_mul := mul_le_mul_of_nonneg_left hcross (mul_nonneg two_pos.le hp.le)
  have h_assoc : 2 * p * (Real.exp P.gamma * (2 * P.cBar) *
      (spatialL2Norm (fun x ↦ eps x t) * spatialL2Norm (fun x ↦ sol.u x t))) =
      2 * p * Real.exp P.gamma * (2 * P.cBar) *
        spatialL2Norm (fun x ↦ eps x t) * spatialL2Norm (fun x ↦ sol.u x t) := by ring
  linarith [hE'_le t ht, hd_le, hc_mul, h_assoc, sq_nonneg (eps 0 t)]

theorem error_L2_tendsto_zero {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat)
    (hu_L2 : IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.u x t))) (Δ : ℝ) (hΔ : 0 < Δ) :
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    Tendsto (errorEnergy P e eps) atTop (𝓝 0) ∧
    IntegrableOn (fun t ↦ sSup (errorEnergy P e eps '' Icc (t - Δ) t)) (Ici (2 * Δ)) volume := by
  intro e eps
  let E := errorEnergy P e eps
  let p := lyapV3Weight P
  let d := min (P.gamma * P.lam) (P.gamma * P.mu)
  have hd : 0 < d := lt_min (mul_pos P.hgamma P.hlam) (mul_pos P.hgamma P.hmu)
  rcases error_energy_deriv_le sol with ⟨E', hE'_cont, hE'_d, hE'_le⟩
  let C := 2 * p * Real.exp P.gamma * (2 * P.cBar)
  let hE : ℝ → ℝ := fun t ↦ C * spatialL2Norm (fun x ↦ eps x t) * spatialL2Norm (fun x ↦ sol.u x t)
  have h_cont_norm : ∀ {f fx ft : ℝ → ℝ → ℝ}, IsC1OnStrip f fx ft →
      ContinuousOn (fun t ↦ spatialL2Norm (fun x ↦ f x t)) (Ici (0 : ℝ)) := fun hf ↦
    ((continuousOn_strip_integral (((isC1OnStrip_iff _ _ _).mp hf).1.pow 2)).sqrt).congr
      fun s _ ↦ by rw [spatialL2Norm_def, spatialL2Sq_def]; rfl
  have hh_cont : ContinuousOn hE (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (h_cont_norm (sol.hv_c1.sub sol.hvHat_c1))).mul
      (h_cont_norm sol.hu_c1)
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (lyapV3Weight_pos P).le) (Real.exp_pos _).le)
      (mul_nonneg two_pos.le P.hcBar)
  have hh_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ hE t := fun t _ ↦ by
    dsimp only [hE]; rw [spatialL2Norm_def, spatialL2Norm_def]
    exact mul_nonneg (mul_nonneg hC_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rcases lyapV3_integrals_le sol with ⟨_, _, ⟨heps_int, _⟩, _⟩
  rw [isL2InTime_iff] at hu_L2
  have hu_sq_int : IntegrableOn (fun t ↦ spatialL2Sq (fun x ↦ sol.u x t)) (Ici (0 : ℝ)) volume :=
    hu_L2.congr_fun (fun t _ ↦ by
      dsimp only; rw [spatialL2Norm_def, Real.sq_sqrt (spatialL2Sq_nonneg _)])
      measurableSet_Ici
  have hh_int : IntegrableOn hE (Ici (0 : ℝ)) volume := by
    refine ((heps_int.add hu_sq_int).const_mul (C / 2)).mono'
      (hh_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (hh_nn t ht)]
    have ha : spatialL2Norm (fun x ↦ eps x t) ^ 2 = spatialL2Sq (fun x ↦ eps x t) := by
      rw [spatialL2Norm_def, Real.sq_sqrt (spatialL2Sq_nonneg _)]
    have hb : spatialL2Norm (fun x ↦ sol.u x t) ^ 2 = spatialL2Sq (fun x ↦ sol.u x t) := by
      rw [spatialL2Norm_def, Real.sq_sqrt (spatialL2Sq_nonneg _)]
    have h2ab : 2 * (spatialL2Norm (fun x ↦ eps x t) * spatialL2Norm (fun x ↦ sol.u x t)) ≤
        spatialL2Sq (fun x ↦ eps x t) + spatialL2Sq (fun x ↦ sol.u x t) := by
      nlinarith [sq_nonneg (spatialL2Norm (fun x ↦ eps x t) - spatialL2Norm (fun x ↦ sol.u x t))]
    have hmul := mul_le_mul_of_nonneg_left h2ab (div_nonneg hC_nn two_pos.le)
    have hE_eq : hE t = (C / 2) * (2 * (spatialL2Norm (fun x ↦ eps x t) *
        spatialL2Norm (fun x ↦ sol.u x t))) := by dsimp [hE]; ring
    exact hE_eq.le.trans hmul
  have hE_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ E t := fun t _ ↦ errorEnergy_nonneg P e eps t
  have hineq : ∀ t ∈ Ici (0 : ℝ), E' t ≤ -(d * E t) + 0 * E t + hE t := fun t ht ↦ by
    simpa [E, hE, C] using hE'_le t ht
  have h_tend : Tendsto E atTop (𝓝 0) :=
    lyapunov_tendsto_zero hd hE_nn hE'_d hE'_cont continuousOn_const hh_cont
      (fun _ _ ↦ le_rfl) hh_nn integrableOn_zero hh_int hineq
  have h_L1 : IntegrableOn E (Ici (0 : ℝ)) volume :=
    (lyapunov_L1_integral_le hd hE_nn hE'_d hE'_cont continuousOn_const hh_cont
      (fun _ _ ↦ le_rfl) hh_nn integrableOn_zero hh_int hineq).1
  exact ⟨h_tend, window_sup_integrable_of_deriv_le hΔ hE_nn hE'_d hE'_cont h_L1 hh_cont hh_nn
    hh_int fun t ht ↦ by linarith [hE'_le t ht, mul_nonneg hd.le (hE_nn t ht)]⟩

end ErrorLyapunov

/-! ## Section 3: Cascaded Transport Characteristics and Pointwise `L∞` Regulation -/

section TransportCharacteristics

private lemma isC1OnStrip_comp_line {f fx ft : ℝ → ℝ → ℝ} (hf : IsC1OnStrip f fx ft)
    {a x₀ t₀ S : ℝ}
    (hx_mem : ∀ s ∈ Icc (0 : ℝ) S, x₀ + a * s ∈ Icc (0 : ℝ) 1)
    (ht_mem : ∀ s ∈ Icc (0 : ℝ) S, t₀ - s ∈ Ici (0 : ℝ)) :
    ∀ s ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt (fun τ ↦ f (x₀ + a * τ) (t₀ - τ))
        (a * fx (x₀ + a * s) (t₀ - s) - ft (x₀ + a * s) (t₀ - s)) (Icc (0 : ℝ) S) s := by
  intro s hs
  let γ : ℝ → ℝ × ℝ := fun τ ↦ (x₀ + a * τ, t₀ - τ)
  have hfd := ((isC1OnStrip_iff _ _ _).mp hf).2.2.2 (γ s).1 (hx_mem s hs) (γ s).2 (ht_mem s hs)
  have hx_d : HasDerivWithinAt (fun τ : ℝ ↦ x₀ + a * τ) a (Icc (0 : ℝ) S) s :=
    ((hasDerivWithinAt_const s _ x₀).add ((hasDerivWithinAt_id s _).const_mul a)).congr_deriv
      (by ring)
  have ht_d : HasDerivWithinAt (fun τ : ℝ ↦ t₀ - τ) (-1) (Icc (0 : ℝ) S) s :=
    ((hasDerivWithinAt_const s _ t₀).sub (hasDerivWithinAt_id s _)).congr_deriv (by ring)
  have hγ_d : HasDerivWithinAt γ (a, -1) (Icc (0 : ℝ) S) s := HasDerivWithinAt.prodMk hx_d ht_d
  have hmap : MapsTo γ (Icc (0 : ℝ) S) spaceTimeStrip := fun τ hτ ↦ ⟨hx_mem τ hτ, ht_mem τ hτ⟩
  have hcomp : HasDerivWithinAt (Function.uncurry f ∘ γ)
      ((fx (γ s).1 (γ s).2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft (γ s).1 (γ s).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, -1)) (Icc (0 : ℝ) S) s :=
    hfd.comp_hasDerivWithinAt s hγ_d hmap
  refine hcomp.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, γ]
  ring

private lemma eq_of_hasDerivWithinAt_zero {g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hg : ∀ s ∈ Icc (0 : ℝ) S, HasDerivWithinAt g 0 (Icc (0 : ℝ) S) s) :
    g 0 = g S := by
  have hcont : ContinuousOn g (Icc (0 : ℝ) S) := fun s hs ↦ (hg s hs).continuousWithinAt
  have hanti : AntitoneOn g (Icc (0 : ℝ) S) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 S) hcont (fun s hs ↦ (hg s (interior_subset hs)).mono interior_subset)
    (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn g (Icc (0 : ℝ) S) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 S) hcont (fun s hs ↦ (hg s (interior_subset hs)).mono interior_subset)
    (fun _ _ ↦ le_rfl)
  exact le_antisymm (hmono ⟨le_rfl, hS⟩ ⟨hS, le_rfl⟩ hS) (hanti ⟨le_rfl, hS⟩ ⟨hS, le_rfl⟩ hS)

theorem transport_beta_eq {β βx βt : ℝ → ℝ → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hβ : IsC1OnStrip β βx βt)
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), βt x t = mu * βx x t)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : (1 - x) / mu ≤ t) :
    β x t = β 1 (t - (1 - x) / mu) := by
  let S : ℝ := (1 - x) / mu
  have hS : 0 ≤ S := div_nonneg (sub_nonneg.mpr hx.2) hmu.le
  have hx_mem : ∀ s ∈ Icc (0 : ℝ) S, x + mu * s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨by linarith [hx.1, mul_nonneg hmu.le hs.1],
      by have := mul_le_mul_of_nonneg_left hs.2 hmu.le
         rw [mul_div_cancel₀ _ hmu.ne'] at this; linarith⟩
  have ht_mem : ∀ s ∈ Icc (0 : ℝ) S, t - s ∈ Ici (0 : ℝ) := fun s hs ↦
    mem_Ici.mpr (by linarith [hs.2])
  have h0S := eq_of_hasDerivWithinAt_zero hS (g := fun s ↦ β (x + mu * s) (t - s)) fun s hs ↦ by
    have hd := isC1OnStrip_comp_line hβ hx_mem ht_mem s hs
    rwa [hpde _ (hx_mem s hs) _ (ht_mem s hs), sub_self] at hd
  have h1 : x + mu * S = 1 := by dsimp [S]; rw [mul_div_cancel₀ _ hmu.ne']; ring
  simpa [h1] using h0S

theorem transport_alpha_eq {α αx αt β : ℝ → ℝ → ℝ} {lam r : ℝ} (hlam : 0 < lam)
    (hα : IsC1OnStrip α αx αt)
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), αt x t = -(lam * αx x t))
    (hbc0 : ∀ t ∈ Ici (0 : ℝ), α 0 t = r * β 0 t)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : x / lam ≤ t) :
    α x t = r * β 0 (t - x / lam) := by
  let S : ℝ := x / lam
  have hS : 0 ≤ S := div_nonneg hx.1 hlam.le
  have hx_mem : ∀ s ∈ Icc (0 : ℝ) S, x + (-lam) * s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨by have := mul_le_mul_of_nonneg_left hs.2 hlam.le
        rw [mul_div_cancel₀ _ hlam.ne'] at this; linarith,
      by linarith [hx.2, mul_nonneg hlam.le hs.1]⟩
  have ht_mem : ∀ s ∈ Icc (0 : ℝ) S, t - s ∈ Ici (0 : ℝ) := fun s hs ↦
    mem_Ici.mpr (by linarith [hs.2])
  have h0S := eq_of_hasDerivWithinAt_zero hS (g := fun s ↦ α (x + (-lam) * s) (t - s)) fun s hs ↦ by
    have hd := isC1OnStrip_comp_line hα hx_mem ht_mem s hs
    rw [hpde _ (hx_mem s hs) _ (ht_mem s hs)] at hd
    exact hd.congr_deriv (by ring)
  have h0 : x + (-lam) * S = 0 := by dsimp [S]; rw [neg_mul, mul_div_cancel₀ _ hlam.ne']; ring
  rw [mul_zero, add_zero, sub_zero, h0, hbc0 (t - S) (ht_mem S ⟨hS, le_rfl⟩)] at h0S
  exact h0S

theorem transport_alpha_eq_of_beta {α αx αt β βx βt : ℝ → ℝ → ℝ} {lam mu r : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hα : IsC1OnStrip α αx αt) (hβ : IsC1OnStrip β βx βt)
    (hpde_α : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), αt x t = -(lam * αx x t))
    (hpde_β : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), βt x t = mu * βx x t)
    (hbc0 : ∀ t ∈ Ici (0 : ℝ), α 0 t = r * β 0 t)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 1 / lam + 1 / mu ≤ t) :
    α x t = r * β 1 (t - 1 / mu - x / lam) := by
  have hx_lam : x / lam ≤ 1 / lam := div_le_div_of_nonneg_right hx.2 hlam.le
  rw [transport_alpha_eq hlam hα hpde_α hbc0 hx (by linarith [div_pos one_pos hmu]),
    transport_beta_eq hmu hβ hpde_β ⟨le_rfl, zero_le_one⟩ (by linarith : (1 - (0 : ℝ)) / mu ≤
      t - x / lam)]
  ring_nf

private lemma integrating_factor_along_char {P : SystemParams} {c : ℝ → ℝ}
    {KuHat KvHat : ℝ × ℝ → ℝ → ℝ} (sol : ClosedLoopSol P c KuHat KvHat) (t S : ℝ)
    (htS : S ≤ t) :
    let Ψ : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..(t - s), P.rho * varpiNormSq sol.u sol.v τ)
    (∀ s ∈ Icc (0 : ℝ) S, HasDerivWithinAt Ψ
      (-(P.rho * varpiNormSq sol.u sol.v (t - s)) * Ψ s) (Icc (0 : ℝ) S) s) ∧
    (∀ s ∈ Icc (0 : ℝ) S, 0 < Ψ s ∧ Ψ s ≤ Ψ 0) := by
  intro Ψ
  have hcont_L2 : ∀ {f fx ft : ℝ → ℝ → ℝ}, IsC1OnStrip f fx ft →
      ContinuousOn (fun τ ↦ spatialL2Sq (fun x ↦ f x τ)) (Ici (0 : ℝ)) := fun hf ↦
    (continuousOn_strip_integral (((isC1OnStrip_iff _ _ _).mp hf).1.pow 2)).congr
      fun s _ ↦ by rw [spatialL2Sq_def]; rfl
  have hf_cont : ContinuousOn (fun τ ↦ P.rho * varpiNormSq sol.u sol.v τ) (Ici (0 : ℝ)) :=
    continuousOn_const.mul
      (((hcont_L2 sol.hu_c1).add (hcont_L2 sol.hv_c1)).congr fun τ _ ↦ by
        rw [varpiNormSq_def]; rfl)
  have hf_nn : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ P.rho * varpiNormSq sol.u sol.v τ := fun τ _ ↦
    mul_nonneg P.hrho.le
      (by rw [varpiNormSq_def]; exact add_nonneg (spatialL2Sq_nonneg _) (spatialL2Sq_nonneg _))
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩⟩
  · have hts : 0 ≤ t - s := by linarith [hs.2]
    let fExt : ℝ → ℝ := fun u ↦ P.rho * varpiNormSq sol.u sol.v (max 0 u)
    have hfExt_cont : Continuous fExt :=
      hf_cont.comp_continuous (continuous_const.max continuous_id) fun u ↦ le_max_left 0 u
    have hI_d : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, fExt u) (fExt (t - s)) (t - s) :=
      intervalIntegral.integral_hasDerivAt_right (hfExt_cont.intervalIntegrable 0 (t - s))
        (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
    have hI_eq : ∀ σ ∈ Icc (0 : ℝ) S,
        (∫ u in (0 : ℝ)..(t - σ), P.rho * varpiNormSq sol.u sol.v u) =
        ∫ u in (0 : ℝ)..(t - σ), fExt u := fun σ hσ ↦
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by linarith [hσ.2])] at hu
        dsimp only [fExt]; rw [max_eq_right hu.1]
    have hts_d : HasDerivWithinAt (fun σ : ℝ ↦ t - σ) (-1) (Icc (0 : ℝ) S) s :=
      ((hasDerivWithinAt_const s _ t).sub (hasDerivWithinAt_id s _)).congr_deriv (by ring)
    have hcomp := (HasDerivAt.exp hI_d).comp_hasDerivWithinAt s hts_d
    have hcongr : EqOn Ψ (fun σ ↦ Real.exp (∫ u in (0 : ℝ)..(t - σ), fExt u)) (Icc (0 : ℝ) S) :=
      fun σ hσ ↦ congrArg Real.exp (hI_eq σ hσ)
    refine (hcomp.congr hcongr (hcongr hs)).congr_deriv ?_
    have hfExt_eq : fExt (t - s) = P.rho * varpiNormSq sol.u sol.v (t - s) := by
      dsimp only [fExt]; rw [max_eq_right hts]
    rw [hfExt_eq, ← hI_eq s hs]
    dsimp only [Ψ]; ring
  · have h1 : IntervalIntegrable (fun u ↦ P.rho * varpiNormSq sol.u sol.v u) volume 0 (t - s) :=
      (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith [hs.2])
    have h2 : IntervalIntegrable (fun u ↦ P.rho * varpiNormSq sol.u sol.v u) volume (t - s) t :=
      (hf_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (by linarith [hs.2])))).intervalIntegrable_of_Icc (by linarith [hs.1])
    rw [sub_zero, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith [hs.1]) fun τ hτ ↦
      hf_nn τ (mem_Ici.mpr (by linarith [hs.2, hτ.1])))

theorem error_eps_pointwise_bound {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : 1 / P.mu ≤ t) :
    |sol.v x t - sol.vHat x t| ≤
      2 * P.cBar * ∫ τ in (t - 1 / P.mu)..t, spatialLinfNorm (fun y ↦ sol.u y τ) := by
  let eps := fun y s ↦ sol.v y s - sol.vHat y s
  let S : ℝ := (1 - x) / P.mu
  have hS : 0 ≤ S := div_nonneg (sub_nonneg.mpr hx.2) P.hmu.le
  have htS : S ≤ t := (div_le_div_of_nonneg_right (by linarith [hx.1]) P.hmu.le).trans ht
  have hx_mem : ∀ s ∈ Icc (0 : ℝ) S, x + P.mu * s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨by linarith [hx.1, mul_nonneg P.hmu.le hs.1],
      by have := mul_le_mul_of_nonneg_left hs.2 P.hmu.le
         rw [mul_div_cancel₀ _ P.hmu.ne'] at this; linarith⟩
  have ht_mem : ∀ s ∈ Icc (0 : ℝ) S, t - s ∈ Ici (0 : ℝ) := fun s hs ↦
    mem_Ici.mpr (by linarith [hs.2, htS])
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..(t - s), P.rho * varpiNormSq sol.u sol.v τ)
  rcases integrating_factor_along_char sol t S htS with ⟨hΨ_d, hΨ_b⟩
  let q : ℝ → ℝ := fun s ↦ eps (x + P.mu * s) (t - s)
  let G : ℝ → ℝ := fun s ↦ Ψ s * q s
  let G' : ℝ → ℝ := fun s ↦
    -(Ψ s * (c (x + P.mu * s) - sol.cHat (x + P.mu * s) (t - s)) * sol.u (x + P.mu * s) (t - s))
  have hq_d : ∀ s ∈ Icc (0 : ℝ) S, HasDerivWithinAt q
      (P.rho * varpiNormSq sol.u sol.v (t - s) * q s -
        (c (x + P.mu * s) - sol.cHat (x + P.mu * s) (t - s)) * sol.u (x + P.mu * s) (t - s))
      (Icc (0 : ℝ) S) s := fun s hs ↦
    (isC1OnStrip_comp_line (sol.hv_c1.sub sol.hvHat_c1) hx_mem ht_mem s hs).congr_deriv
      (by rw [error_pde_eps sol (hx_mem s hs) (ht_mem s hs)]; ring)
  have hG_d : ∀ s ∈ Icc (0 : ℝ) S, HasDerivWithinAt G (G' s) (Icc (0 : ℝ) S) s := fun s hs ↦
    ((hΨ_d s hs).mul (hq_d s hs)).congr_deriv (by dsimp [G']; ring)
  have hpath_cont : ContinuousOn (fun s ↦ (x + P.mu * s, t - s)) (Icc (0 : ℝ) S) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_const.sub continuous_id)).continuousOn
  have hΨ_cont : ContinuousOn Ψ (Icc (0 : ℝ) S) := fun s hs ↦ (hΨ_d s hs).continuousWithinAt
  have hG'_cont : ContinuousOn G' (Icc (0 : ℝ) S) :=
    ((hΨ_cont.mul ((sol.hc_cont.comp (continuous_const.add
        (continuous_const.mul continuous_id)).continuousOn hx_mem).sub
      (((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).1.comp hpath_cont
        fun s hs ↦ ⟨hx_mem s hs, ht_mem s hs⟩))).mul
      (((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1.comp hpath_cont
        fun s hs ↦ ⟨hx_mem s hs, ht_mem s hs⟩)).neg
  have hftc : ∫ s in (0 : ℝ)..S, G' s = G S - G 0 := by
    rcases eq_or_lt_of_le hS with hS0 | _
    · simp [← hS0]
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
        (fun s hs ↦ (hG_d s hs).continuousWithinAt)
        (fun s hs ↦ (hG_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
        (hG'_cont.intervalIntegrable_of_Icc hS)
  have hGS : G S = 0 := by
    have h1 : x + P.mu * S = 1 := by dsimp [S]; rw [mul_div_cancel₀ _ P.hmu.ne']; ring
    simp [G, q, eps, h1, error_bc1 sol (ht_mem S ⟨hS, le_rfl⟩)]
  have hΨ0_pos : 0 < Ψ 0 := (hΨ_b 0 ⟨le_rfl, hS⟩).1
  have hq0_eq : q 0 = ∫ s in (0 : ℝ)..S,
      (Ψ s / Ψ 0) * (c (x + P.mu * s) - sol.cHat (x + P.mu * s) (t - s)) *
        sol.u (x + P.mu * s) (t - s) := by
    have hneg : G 0 = ∫ s in (0 : ℝ)..S, (-G' s) := by
      rw [intervalIntegral.integral_neg, hftc, hGS]; ring
    rw [show q 0 = (Ψ 0)⁻¹ * G 0 from by dsimp [G]; rw [inv_mul_cancel_left₀ hΨ0_pos.ne'],
      hneg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [G']; ring
  have hu_inf_cont : ContinuousOn (fun τ ↦ spatialLinfNorm (fun y ↦ sol.u y τ)) (Ici (0 : ℝ)) :=
    continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1
  have h_abs_int : |q 0| ≤
      ∫ s in (0 : ℝ)..S, 2 * P.cBar * spatialLinfNorm (fun y ↦ sol.u y (t - s)) := by
    rw [hq0_eq]
    have h_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun s ↦
      (Ψ s / Ψ 0) * (c (x + P.mu * s) - sol.cHat (x + P.mu * s) (t - s)) *
        sol.u (x + P.mu * s) (t - s)) hS
    have h_int_lhs : IntervalIntegrable (fun s ↦ |(Ψ s / Ψ 0) *
          (c (x + P.mu * s) - sol.cHat (x + P.mu * s) (t - s)) *
          sol.u (x + P.mu * s) (t - s)|) volume 0 S :=
      (((hG'_cont.neg.const_mul (Ψ 0)⁻¹).abs).congr fun s _ ↦ by
        dsimp [G']; ring_nf).intervalIntegrable_of_Icc hS
    refine h_abs.trans (intervalIntegral.integral_mono_on hS h_int_lhs
      ((continuousOn_const.mul (hu_inf_cont.comp (continuous_const.sub continuous_id).continuousOn
        ht_mem)).intervalIntegrable_of_Icc hS) fun s hs ↦ ?_)
    have hc_diff : |c (x + P.mu * s) - sol.cHat (x + P.mu * s) (t - s)| ≤ 2 * P.cBar :=
      (abs_sub _ _).trans (by
        linarith [sol.hc_bound _ (hx_mem s hs), sol.hcHat_bound _ (hx_mem s hs) _ (ht_mem s hs)])
    have hu_le : |sol.u (x + P.mu * s) (t - s)| ≤ spatialLinfNorm (fun y ↦ sol.u y (t - s)) :=
      abs_le_spatialLinfNorm (intervalIntegral.continuousOn_slice_left
        ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1 (ht_mem s hs)) (hx_mem s hs)
    rw [abs_mul, abs_mul, abs_of_pos (div_pos (hΨ_b s hs).1 hΨ0_pos)]
    calc (Ψ s / Ψ 0) * |c (x + P.mu * s) - sol.cHat (x + P.mu * s) (t - s)| *
          |sol.u (x + P.mu * s) (t - s)|
        ≤ 1 * (2 * P.cBar) * spatialLinfNorm (fun y ↦ sol.u y (t - s)) :=
          mul_le_mul (mul_le_mul ((div_le_one hΨ0_pos).mpr (hΨ_b s hs).2) hc_diff
            (abs_nonneg _) zero_le_one)
            hu_le (abs_nonneg _) (by linarith [P.hcBar])
      _ = 2 * P.cBar * spatialLinfNorm (fun y ↦ sol.u y (t - s)) := by ring
  have hcomp : ∫ s in (0 : ℝ)..S, spatialLinfNorm (fun y ↦ sol.u y (t - s)) =
      ∫ τ in (t - S)..t, spatialLinfNorm (fun y ↦ sol.u y τ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun τ ↦ spatialLinfNorm (fun y ↦ sol.u y τ)) t]
    simp
  have hsub_le : ∫ τ in (t - S)..t, spatialLinfNorm (fun y ↦ sol.u y τ) ≤
      ∫ τ in (t - 1 / P.mu)..t, spatialLinfNorm (fun y ↦ sol.u y τ) := by
    have hS_le : S ≤ 1 / P.mu := div_le_div_of_nonneg_right (by linarith [hx.1]) P.hmu.le
    have hIcc : Icc (t - 1 / P.mu) t ⊆ Ici (0 : ℝ) :=
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))
    have hi1 := (hu_inf_cont.mono ((Icc_subset_Icc_right (by linarith : t - S ≤ t)).trans
      hIcc)).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi2 := (hu_inf_cont.mono ((Icc_subset_Icc_left (by linarith : t - 1 / P.mu ≤ t - S)).trans
      hIcc)).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
      spatialLinfNorm_nonneg _)
  rw [intervalIntegral.integral_const_mul, hcomp] at h_abs_int
  have hq0_val : q 0 = sol.v x t - sol.vHat x t := by simp [q, eps]
  rw [← hq0_val]
  exact h_abs_int.trans (mul_le_mul_of_nonneg_left hsub_le (by linarith [P.hcBar]))

theorem error_e_pointwise_bound {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : 1 / P.lam + 1 / P.mu ≤ t) :
    |sol.u x t - sol.uHat x t| ≤
      |P.r| * (2 * P.cBar * ∫ τ in (t - 1 / P.lam - 1 / P.mu)..t,
        spatialLinfNorm (fun y ↦ sol.u y τ)) := by
  let e := fun y s ↦ sol.u y s - sol.uHat y s
  let S : ℝ := x / P.lam
  have hS : 0 ≤ S := div_nonneg hx.1 P.hlam.le
  have hS_le : S ≤ 1 / P.lam := div_le_div_of_nonneg_right hx.2 P.hlam.le
  have htS : S ≤ t := by linarith [div_pos one_pos P.hmu]
  have hx_mem : ∀ s ∈ Icc (0 : ℝ) S, x + (-P.lam) * s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨by have := mul_le_mul_of_nonneg_left hs.2 P.hlam.le
        rw [mul_div_cancel₀ _ P.hlam.ne'] at this; linarith,
      by linarith [hx.2, mul_nonneg P.hlam.le hs.1]⟩
  have ht_mem : ∀ s ∈ Icc (0 : ℝ) S, t - s ∈ Ici (0 : ℝ) := fun s hs ↦
    mem_Ici.mpr (by linarith [hs.2, htS])
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..(t - s), P.rho * varpiNormSq sol.u sol.v τ)
  rcases integrating_factor_along_char sol t S htS with ⟨hΨ_d, hΨ_b⟩
  let q : ℝ → ℝ := fun s ↦ e (x + (-P.lam) * s) (t - s)
  have h0S := eq_of_hasDerivWithinAt_zero hS (g := fun s ↦ Ψ s * q s) fun s hs ↦ by
    have hq_d : HasDerivWithinAt q (P.rho * varpiNormSq sol.u sol.v (t - s) * q s)
        (Icc (0 : ℝ) S) s :=
      (isC1OnStrip_comp_line (sol.hu_c1.sub sol.huHat_c1) hx_mem ht_mem s hs).congr_deriv
        (by rw [error_pde_e sol (hx_mem s hs) (ht_mem s hs)]; ring)
    exact ((hΨ_d s hs).mul hq_d).congr_deriv (by ring)
  have hx0 : x + (-P.lam) * S = 0 := by
    dsimp [S]; rw [neg_mul, mul_div_cancel₀ _ P.hlam.ne']; ring
  have hΨ0_pos : 0 < Ψ 0 := (hΨ_b 0 ⟨le_rfl, hS⟩).1
  have hq0_eq : q 0 = (Ψ S / Ψ 0) * (P.r * (sol.v 0 (t - S) - sol.vHat 0 (t - S))) := by
    have hGS : Ψ S * q S = Ψ S * (P.r * (sol.v 0 (t - S) - sol.vHat 0 (t - S))) := by
      dsimp [q, e]; rw [hx0, error_bc0 sol (ht_mem S ⟨hS, le_rfl⟩)]
    have hprod : Ψ 0 * q 0 = Ψ S * (P.r * (sol.v 0 (t - S) - sol.vHat 0 (t - S))) :=
      h0S.trans hGS
    rw [div_mul_eq_mul_div, eq_div_iff hΨ0_pos.ne']
    linarith
  have h_eps_b :=
    error_eps_pointwise_bound sol ⟨le_rfl, zero_le_one⟩ (by linarith : 1 / P.mu ≤ t - S)
  have hu_inf_cont : ContinuousOn (fun τ ↦ spatialLinfNorm (fun y ↦ sol.u y τ)) (Ici (0 : ℝ)) :=
    continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1
  have hint_le : ∫ τ in (t - S - 1 / P.mu)..(t - S), spatialLinfNorm (fun y ↦ sol.u y τ) ≤
      ∫ τ in (t - 1 / P.lam - 1 / P.mu)..t, spatialLinfNorm (fun y ↦ sol.u y τ) := by
    have hmu_pos : 0 < 1 / P.mu := div_pos one_pos P.hmu
    have hIcc : Icc (t - 1 / P.lam - 1 / P.mu) t ⊆ Ici (0 : ℝ) :=
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))
    have hi1 := (hu_inf_cont.mono ((Icc_subset_Icc_right (by linarith : t - S - 1 / P.mu ≤ t)).trans
      hIcc)).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi2 := (hu_inf_cont.mono ((Icc_subset_Icc (by linarith : t - 1 / P.lam - 1 / P.mu ≤
      t - S - 1 / P.mu) (by linarith : t - S ≤ t)).trans hIcc)).intervalIntegrable_of_Icc
      (μ := volume) (by linarith)
    have hi3 := (hu_inf_cont.mono ((Icc_subset_Icc_left (by linarith : t - 1 / P.lam - 1 / P.mu ≤
      t - S)).trans hIcc)).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hstep1 : ∫ τ in (t - S - 1 / P.mu)..(t - S), spatialLinfNorm (fun y ↦ sol.u y τ) ≤
        ∫ τ in (t - 1 / P.lam - 1 / P.mu)..(t - S), spatialLinfNorm (fun y ↦ sol.u y τ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
        spatialLinfNorm_nonneg _)
    have hstep2 : ∫ τ in (t - 1 / P.lam - 1 / P.mu)..(t - S), spatialLinfNorm (fun y ↦ sol.u y τ) ≤
        ∫ τ in (t - 1 / P.lam - 1 / P.mu)..t, spatialLinfNorm (fun y ↦ sol.u y τ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
        spatialLinfNorm_nonneg _)
    exact hstep1.trans hstep2
  have hq0_val : q 0 = sol.u x t - sol.uHat x t := by simp [q, e]
  rw [← hq0_val, hq0_eq, abs_mul, abs_mul, abs_of_pos (div_pos (hΨ_b S ⟨hS, le_rfl⟩).1 hΨ0_pos)]
  calc (Ψ S / Ψ 0) * (|P.r| * |sol.v 0 (t - S) - sol.vHat 0 (t - S)|)
      ≤ 1 * (|P.r| * (2 * P.cBar * ∫ τ in (t - S - 1 / P.mu)..(t - S),
          spatialLinfNorm (fun y ↦ sol.u y τ))) :=
        mul_le_mul ((div_le_one hΨ0_pos).mpr (hΨ_b S ⟨hS, le_rfl⟩).2)
          (mul_le_mul_of_nonneg_left h_eps_b (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ ≤ |P.r| * (2 * P.cBar * ∫ τ in (t - 1 / P.lam - 1 / P.mu)..t,
          spatialLinfNorm (fun y ↦ sol.u y τ)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hint_le (by linarith [P.hcBar])) (abs_nonneg _)

private lemma regulation_of_window_bound {g f : ℝ → ℝ} {C a : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hg_cont : ContinuousOn g (Ici (0 : ℝ))) (hg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t)
    (hf_cont : ContinuousOn f (Ici (0 : ℝ))) (hf_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hbound : ∀ t ≥ a, g t ≤ C * ∫ τ in (t - a)..t, f τ)
    (hf_L2 : IsL2InTime f) (hf_Linf : IsLinfInTime f) (hf_tend : Tendsto f atTop (𝓝 0)) :
    IsL2InTime g ∧ IsLinfInTime g ∧ Tendsto g atTop (𝓝 0) := by
  have h_win_sq := window_integral_integrableOn ha (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
    ((isL2InTime_iff _).mp hf_L2)
  have hg_L2 : IsL2InTime g := by
    rw [isL2InTime_iff]
    have h0a : IntegrableOn (fun t ↦ (g t) ^ 2) (Icc (0 : ℝ) a) volume :=
      ((hg_cont.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc
    have ha_top : IntegrableOn (fun t ↦ (g t) ^ 2) (Ici a) volume := by
      refine (h_win_sq.1.const_mul (C ^ 2 * a)).mono'
        (((hg_cont.pow 2).mono (Ici_subset_Ici.mpr ha.le)).aestronglyMeasurable
          measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hIcc : Icc (t - a) t ⊆ Ici (0 : ℝ) :=
        Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith [mem_Ici.mp ht]))
      have hcs := intervalIntegral_cauchy_schwarz (by linarith : t - a ≤ t)
        (continuousOn_const (c := (1 : ℝ))) (hf_cont.mono hIcc)
      have h1_eq : ∫ _ in (t - a)..t, (1 : ℝ) ^ 2 = a := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hf_eq : ∫ τ in (t - a)..t, |(1 : ℝ)| * |f τ| = ∫ τ in (t - a)..t, f τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le (by linarith)] at hτ
          rw [abs_one, one_mul,
            abs_of_nonneg (hf_nn τ (mem_Ici.mpr (by linarith [mem_Ici.mp ht, hτ.1])))]
      rw [h1_eq, hf_eq] at hcs
      have hbt := pow_le_pow_left₀ (hg_nn t (ha.le.trans ht)) (hbound t ht) 2
      rw [mul_pow] at hbt
      exact hbt.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg C)).trans_eq (by
        rw [← mul_assoc]; rfl))
    have h_union : Ici (0 : ℝ) = Icc (0 : ℝ) a ∪ Ici a := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t a).imp (fun h ↦ ⟨ht, h⟩) id, fun h ↦ h.elim And.left ha.le.trans⟩
    rw [h_union]; exact h0a.union ha_top
  have hg_Linf : IsLinfInTime g := by
    rw [isLinfInTime_iff] at hf_Linf ⊢
    rcases hf_Linf with ⟨Mf, hMf⟩
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ha.le⟩
      (hg_cont.mono Icc_subset_Ici_self)
    refine ⟨max (g t₀) (C * a * max Mf 0), fun t ht ↦ ?_⟩
    rw [abs_of_nonneg (hg_nn t ht)]
    rcases le_total t a with hta | hat
    · exact (isMaxOn_iff.mp ht₀ t ⟨ht, hta⟩).trans (le_max_left _ _)
    · have hf_le : ∫ τ in (t - a)..t, f τ ≤ a * max Mf 0 := by
        have hIcc : Icc (t - a) t ⊆ Ici (0 : ℝ) :=
          Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))
        have h1 := intervalIntegral.integral_mono_on (by linarith : t - a ≤ t)
          ((hf_cont.mono hIcc).intervalIntegrable_of_Icc (μ := volume) (by linarith))
          (intervalIntegrable_const (c := max Mf 0)) fun τ hτ ↦
            (le_abs_self _).trans
              ((hMf τ (mem_Ici.mpr (by linarith [hτ.1]))).trans (le_max_left _ _))
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
      exact ((hbound t hat).trans (mul_le_mul_of_nonneg_left hf_le hC)).trans
        (by rw [mul_assoc]; exact le_max_right _ _)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := ε / (2 * (C * a + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hf_tend δ hδ
    refine ⟨max T₀ 0 + a, fun t ht ↦ ?_⟩
    have hat : a ≤ t := by linarith [le_max_right T₀ 0]
    have h_int_le : ∫ τ in (t - a)..t, f τ ≤ a * δ := by
      have hIcc : Icc (t - a) t ⊆ Ici (0 : ℝ) :=
        Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))
      have h1 := intervalIntegral.integral_mono_on (by linarith : t - a ≤ t)
        ((hf_cont.mono hIcc).intervalIntegrable_of_Icc (μ := volume) (by linarith))
        (intervalIntegrable_const (c := δ)) fun τ hτ ↦ by
          have hd := Real.dist_eq (f τ) 0 ▸ hT₀ τ (by linarith [hτ.1, le_max_left T₀ 0])
          rw [sub_zero] at hd; exact (le_abs_self _).trans hd.le
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    have hCa : C * (a * δ) < ε := by
      have hpos : 0 < C * a + 1 := by positivity
      calc C * (a * δ) = (C * a) * (ε / (2 * (C * a + 1))) := by ring
        _ ≤ (C * a + 1) * (ε / (2 * (C * a + 1))) := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε / 2 := by field_simp [hpos.ne']
        _ < ε := half_lt_self hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn t (ha.le.trans hat))]
    exact ((hbound t hat).trans (mul_le_mul_of_nonneg_left h_int_le hC)).trans_lt hCa
  exact ⟨hg_L2, hg_Linf, hg_tend⟩

theorem error_Linf_regulation {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat)
    (hu_L2 : IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)))
    (hu_Linf : IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)))
    (hu_tend : Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) atTop (𝓝 0)) :
    (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t - sol.vHat x t)) ∧
      IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t - sol.vHat x t)) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t - sol.vHat x t)) atTop (𝓝 0)) ∧
    (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t - sol.uHat x t)) ∧
      IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t - sol.uHat x t)) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t - sol.uHat x t)) atTop (𝓝 0)) := by
  have hu_cont := continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1
  have heps_cont := continuousOn_spatialLinfNorm
    ((isC1OnStrip_iff _ _ _).mp (sol.hv_c1.sub sol.hvHat_c1)).1
  have he_cont := continuousOn_spatialLinfNorm
    ((isC1OnStrip_iff _ _ _).mp (sol.hu_c1.sub sol.huHat_c1)).1
  refine ⟨regulation_of_window_bound (div_pos one_pos P.hmu) (by linarith [P.hcBar])
      heps_cont (fun _ _ ↦ spatialLinfNorm_nonneg _) hu_cont (fun _ _ ↦ spatialLinfNorm_nonneg _)
      (fun t ht ↦ spatialLinfNorm_le_of_forall fun x hx ↦ error_eps_pointwise_bound sol hx ht)
      hu_L2 hu_Linf hu_tend,
    regulation_of_window_bound (C := |P.r| * (2 * P.cBar))
      (add_pos (div_pos one_pos P.hlam) (div_pos one_pos P.hmu))
      (mul_nonneg (abs_nonneg _) (by linarith [P.hcBar]))
      he_cont (fun _ _ ↦ spatialLinfNorm_nonneg _) hu_cont (fun _ _ ↦ spatialLinfNorm_nonneg _)
      (fun t ht ↦ spatialLinfNorm_le_of_forall fun x hx ↦ by
        have h := error_e_pointwise_bound sol hx ht
        rw [sub_sub, ← mul_assoc] at h
        exact h)
      hu_L2 hu_Linf hu_tend⟩

end TransportCharacteristics

end

end

end Papers.arxiv_2505_07353


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Papers.arxiv_2503_07134.StandardAppliedExamples
public import Papers.arxiv_2503_07134.VolterraControlDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.7: Optimal Advertising Strategies as a Volterra Control Problem

Formalization of Section 5.7 (`5-7-Werbestrategien.tex:1-74`, `AbschnittWerbungIGL`) of Nico
Tauchnitz's monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`)
under standard Lean axioms:

* Equivalence of the Volterra advertising problem `volterraAdvertisingProblem`
  (`WerbungIGL1`–`WerbungIGL3`) with the ODE advertising problem `advertisingProblem` (`1-6`) in
  admissibility, objective, strong local optimality, and global optimality
  (`5-7-Werbestrategien.tex`, lines 38–46), for all `α ≥ 0`, `δ ≥ 0`, `ϱ > 0`.
* Exact formula for the continuous-adjoint Pontryagin function `volterraContinuousPontryagin`
  (`WerbungIGL4`, lines 18–20) and link `p(t) = -∫_t^T e^{-δ(τ - t)} q'(τ) dτ + e^{-δ(T - t)} q(T)`
  between the ODE adjoint `p` (`WerbungIGL7`–`WerbungIGL8`) and the Volterra adjoint
  `q(t) = q(T) + ∫_T^t (α p(s) - π e^{-ϱ s}) ds` (`5-7-Werbestrategien.tex:62-70`).
* Refutation of the sign/variable slip in `WerbungIGL5` (`5-7-Werbestrategien.tex:24`, which prints
  `+ π e^{-ϱ t}` instead of `- π e^{-ϱ t}` and `q'(s)` instead of `q'(t)`).
* Full Volterra PMP and Arrow optimality for both zero salvage (`S = 0`) and concave `C¹` salvage
  `S` (`5-7-Werbestrategien.tex:14-74`), including `μ'(u_*(t)) = 1 / (p(t) e^{ϱ t})` and
  `μ'(u_*(T)) = 1 / S'(x_*(T))`, together with the unconditional non-degenerate witness
  `volterraAdvertising_nonvacuity`.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

section Helpers

private lemma hd_exp_va (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp

private lemma pwDeriv_eq_of_hasDerivAt_va {f : ℝ → ℝ} {b t d : ℝ} (ht : t ≤ b)
    (h : HasDerivAt f d t) : pwDeriv f b t = d := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [pwDeriv_of_ge le_rfl]; exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)
  · rw [pwDeriv_of_lt hlt]; exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)

private lemma pc_exp_mul_va (a t₀ t₁ : ℝ) :
    IsPiecewiseContinuousOn (fun s : ℝ ↦ Real.exp (a * s)) t₀ t₁ :=
  isPiecewiseContinuousOn_of_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma nonneg_state_of_ode_va {T x₀ ϱ α δ π : ℝ} {u μ S : ℝ → ℝ} (hT : 0 < T)
    (hx₀ : 0 ≤ x₀) (hδ : 0 ≤ δ) (hμnn : ∀ v ≥ 0, 0 ≤ μ v) {x : ℝ → ℝ}
    (hadm : (advertisingProblem T x₀ ϱ α δ π μ S).IsAdmissible x u) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t := by
  obtain ⟨_, hx_pc1, _, hu_mem, hx0, hx_ode⟩ :=
    (advertisingProblem T x₀ ϱ α δ π μ S |>.isAdmissible_iff x u).mp hadm
  simp only [advertisingProblem_t₀, advertisingProblem_t₁, advertisingProblem_U,
    advertisingProblem_x₀] at hx_pc1 hu_mem hx0 hx_ode
  let e : ℝ → ℝ := fun s ↦ Real.exp ((α + δ) * s)
  have he_pc1 : TauCeti.IsPiecewiseC1On e 0 T :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_const.mul contDiff_id).exp.contDiffOn
  intro t ht
  have hint_z : e t * x t - x₀ = ∫ s in (0 : ℝ)..t, e s * (δ * x₀ + μ (u s)) := by
    rw [show e t * x t - x₀ = ⟪e t, x t⟫_ℝ - ⟪e 0, x 0⟫_ℝ by simp [e, hx0, mul_comm],
      ← intervalIntegral_inner_pwDeriv_eq_sub_of_mem he_pc1 hx_pc1 hT.le
        (left_mem_Icc.mpr hT.le) ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hode := hx_ode s hsT
    simp only [advertisingProblem_φ, max_eq_left (show 0 ≤ u s from hu_mem hsT)] at hode
    rw [pwDeriv_eq_of_hasDerivAt_va hsT.2 (hd_exp_va (α + δ) s), hode]
    simp only [RCLike.inner_apply, conj_trivial, e]; ring
  have hlo : 0 ≤ e t * x t - x₀ := hint_z ▸ intervalIntegral.integral_nonneg ht.1 fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hδ hx₀)
      (hμnn (u s) (hu_mem ⟨hs.1, hs.2.trans ht.2⟩)))
  exact nonneg_of_mul_nonneg_right (by linarith) (Real.exp_pos _)

private lemma volterra_integral_delta_x0 (δ x₀ t : ℝ) :
    Real.exp (-δ * t) * x₀ +
      ∫ s in (0 : ℝ)..t, Real.exp (-δ * (t - s)) * (δ * x₀) = x₀ := by
  have hder (s : ℝ) : HasDerivAt (fun r : ℝ ↦ Real.exp (-δ * (t - r)) * x₀)
      (Real.exp (-δ * (t - s)) * (δ * x₀)) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -δ * (t - r)) δ s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-δ)
    convert (h1.exp.mul_const x₀) using 1; ring
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-δ * (t - s)) * (δ * x₀)) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s) hint
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero] at hftc
  linarith

private lemma eff_spec_va {μ : ℝ → ℝ} {γ : ℝ} (hμ : IsAdvertisingEffectiveness μ γ) :
    ContinuousOn (deriv μ) (Ioi 0) ∧ StrictAntiOn (deriv μ) (Ioi 0) ∧
      (∀ u ∈ Ioi 0, 0 < deriv μ u) ∧ Tendsto (deriv μ) (𝓝[>] 0) atTop ∧
      Tendsto (deriv μ) atTop (𝓝 0) ∧ (∀ u ∈ Ioi 0, HasDerivAt μ (deriv μ u) u) ∧
      (∀ u ≥ (0 : ℝ), 0 ≤ μ u ∧ μ u < γ ∧ (0 < u → 0 < μ u)) := by
  obtain ⟨_, hμc, hμ0, hμinf, hμ1, hpos, hanti, h0, hinf⟩ :=
    (isAdvertisingEffectiveness_iff μ γ).mp hμ
  have hd u (hu : u ∈ Ioi 0) : HasDerivAt μ (deriv μ u) u :=
    ((hμ1.differentiableOn one_ne_zero u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hm : StrictMonoOn μ (Ici 0) := fun a ha b _ hab ↦ by
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) hab
      (hμc.mono fun z hz ↦ ha.trans hz.1) fun z hz ↦ hd z (lt_of_le_of_lt ha hz.1)
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hsl; nlinarith [hpos c (lt_of_le_of_lt ha hc.1)]
  refine ⟨hμ1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl, hanti, hpos, h0, hinf, hd,
    fun u hu ↦ ?_⟩
  have hnn : 0 ≤ μ u := by
    rcases hu.eq_or_lt with rfl | hup
    · exact hμ0.ge
    · exact (hμ0 ▸ hm self_mem_Ici hu hup).le
  have hpos_u : 0 < u → 0 < μ u := fun hup ↦ hμ0 ▸ hm self_mem_Ici hu hup
  have hlt_γ : μ u < γ :=
    (hm hu (mem_Ici.mpr (by linarith)) (lt_add_one u)).trans_le (ge_of_tendsto hμinf
      ((eventually_ge_atTop (u + 1)).mono fun z hz ↦ hm.monotoneOn
        (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hz))
  exact ⟨hnn, hlt_γ, hpos_u⟩

private noncomputable abbrev invMargVa (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {u : ℝ | 0 < u ∧ y ≤ g u}

private lemma invMargVa_spec {g : ℝ → ℝ}
    (hc : ContinuousOn g (Ioi 0)) (ha : StrictAntiOn g (Ioi 0)) (_hp : ∀ u ∈ Ioi 0, 0 < g u)
    (h0 : Tendsto g (𝓝[>] 0) atTop) (hi : Tendsto g atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    0 < invMargVa g y ∧ g (invMargVa g y) = y ∧ ∀ u ∈ Ioi 0, g u = y → invMargVa g y = u := by
  obtain ⟨δ, hδ, hδg⟩ := Metric.mem_nhdsWithin_iff.mp (h0.eventually (eventually_gt_atTop y))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hi.eventually (eventually_lt_nhds hy))
  obtain ⟨u₀, hu₀m, hu₀e⟩ := intermediate_value_Icc' ((lt_add_one (δ / 2)).trans_le
    (le_max_right b _)).le (hc.mono fun u hu ↦ (half_pos hδ).trans_le hu.1)
    ⟨(hb _ (le_max_left _ _)).le, (hδg ⟨by
      simpa [Metric.mem_ball, Real.norm_of_nonneg (half_pos hδ).le] using half_lt_self hδ,
      half_pos hδ⟩).le⟩
  have hu₀ := (half_pos hδ).trans_le hu₀m.1
  have hs : invMargVa g y = u₀ := by
    rw [invMargVa, show {u : ℝ | 0 < u ∧ y ≤ g u} = Ioc 0 u₀ from Set.ext fun u ↦ ⟨fun ⟨hup, hle⟩ ↦
      ⟨hup, by_contra fun h ↦ ((ha hu₀ hup (lt_of_not_ge h)).trans_eq hu₀e).not_ge hle⟩,
      fun ⟨hup, hle⟩ ↦ ⟨hup, hle.eq_or_lt.elim (fun h ↦ h ▸ hu₀e.ge)
        fun h ↦ hu₀e ▸ (ha hup hu₀ h).le⟩⟩, csSup_Ioc hu₀]
  refine ⟨hs ▸ hu₀, hs ▸ hu₀e, fun u hup hue ↦ hs.trans ?_⟩
  rcases lt_trichotomy u₀ u with h | rfl | h
  exacts [((ha hu₀ hup h).ne (hue.trans hu₀e.symm)).elim, rfl,
    ((ha hup hu₀ h).ne (hu₀e.trans hue.symm)).elim]

private lemma invMargVa_props {g : ℝ → ℝ}
    (hc : ContinuousOn g (Ioi 0)) (ha : StrictAntiOn g (Ioi 0)) (hp : ∀ u ∈ Ioi 0, 0 < g u)
    (h0 : Tendsto g (𝓝[>] 0) atTop) (hi : Tendsto g atTop (𝓝 0)) :
    StrictAntiOn (invMargVa g) (Ioi 0) ∧ ContinuousOn (invMargVa g) (Ioi 0) ∧
    Tendsto (invMargVa g) atTop (𝓝 0) := by
  have hinv u (hu : 0 < u) : invMargVa g (g u) = u :=
    (invMargVa_spec hc ha hp h0 hi (hp u hu)).2.2 u hu rfl
  have hanti : StrictAntiOn (invMargVa g) (Ioi 0) := fun y₁ hy₁ y₂ hy₂ _ ↦ by
    obtain ⟨hu₁, h1, _⟩ := invMargVa_spec hc ha hp h0 hi hy₁
    obtain ⟨hu₂, h2, _⟩ := invMargVa_spec hc ha hp h0 hi hy₂
    by_contra hle; rcases (not_lt.mp hle).eq_or_lt with e | hgt
    exacts [by rw [e, h2] at h1; linarith, by linarith [ha hu₁ hu₂ hgt]]
  refine ⟨hanti, Metric.continuousOn_iff.mpr fun y₀ hy₀ ε hε ↦ ?_, Metric.tendsto_atTop.mpr ?_⟩
  · obtain ⟨u₀, hu₀e, _⟩ := invMargVa_spec hc ha hp h0 hi hy₀
    let u₁ := max (invMargVa g y₀ / 2) (invMargVa g y₀ - ε / 2)
    let u₂ := invMargVa g y₀ + ε / 2
    have hu₁ : 0 < u₁ := lt_max_of_lt_left (half_pos u₀); have hu₂ := add_pos u₀ (half_pos hε)
    refine ⟨min (g u₁ - y₀) (y₀ - g u₂), lt_min (sub_pos.mpr (hu₀e ▸ ha hu₁ u₀
      (max_lt (half_lt_self u₀) (by linarith)))) (sub_pos.mpr (hu₀e ▸ ha u₀ hu₂
      (lt_add_of_pos_right _ (half_pos hε)))), fun y hy hd ↦ ?_⟩
    have h1 : invMargVa g y < u₂ := hinv u₂ hu₂ ▸ hanti (hp u₂ hu₂) hy
      (by linarith [(abs_lt.mp hd).1, min_le_right (g u₁ - y₀) (y₀ - g u₂)])
    have h2 : u₁ < invMargVa g y := hinv u₁ hu₁ ▸ hanti hy (hp u₁ hu₁)
      (by linarith [(abs_lt.mp hd).2, min_le_left (g u₁ - y₀) (y₀ - g u₂)])
    rw [Real.dist_eq, abs_lt]; dsimp only [u₁, u₂] at h1 h2
    exact ⟨by linarith [le_max_right (invMargVa g y₀ / 2) (invMargVa g y₀ - ε / 2)], by linarith⟩
  · intro ε hε; refine ⟨g (ε / 2) + 1, fun y hy ↦ ?_⟩
    have hyp : 0 < y := by linarith [hp (ε / 2) (half_pos hε)]
    have hlt := hinv (ε / 2) (half_pos hε) ▸ hanti (hp _ (half_pos hε)) hyp (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos (invMargVa_spec hc ha hp h0 hi hyp).1]; linarith

private lemma concaveOn_derivWithin_subgradient_va {S : ℝ → ℝ} (hSc : ContDiffOn ℝ 1 S (Ici 0))
    (hS : ConcaveOn ℝ (Ici 0) S) : (∀ x ∈ Ici 0, ∀ z ∈ Ici 0,
      S z - S x ≤ derivWithin S (Ici 0) x * (z - x)) ∧
    AntitoneOn (derivWithin S (Ici 0)) (Ici 0) :=
  let hd := hSc.differentiableOn one_ne_zero
  ⟨fun x hx z hz ↦ (lt_trichotomy x z).elim
    (fun h ↦ by rw [← div_le_iff₀ (sub_pos.mpr h), ← slope_def_field]
                exact hS.slope_le_derivWithin hx hz h (hd x hx))
    (Or.elim · (fun h ↦ h ▸ by simp) fun h ↦ by
      have hs := hS.derivWithin_le_slope hz hx h (hd x hx)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs; linarith),
    hS.antitoneOn_derivWithin hd⟩

private lemma max_u_of_marginal_va {μ : ℝ → ℝ} (hμc : ContinuousOn μ (Ici 0))
    (hμd : ∀ u ∈ Ioi 0, HasDerivAt μ (deriv μ u) u) (hμanti : StrictAntiOn (deriv μ) (Ioi 0))
    {ϱ t p uStar : ℝ} (hp : 0 < p) (huStar : 0 < uStar)
    (hder : deriv μ uStar = 1 / (p * Real.exp (ϱ * t))) {u : ℝ} (hu : 0 ≤ u) :
    p * μ u - Real.exp (-ϱ * t) * u ≤ p * μ uStar - Real.exp (-ϱ * t) * uStar := by
  have hpos w (hw : 0 < w) : μ w - deriv μ uStar * w ≤ μ uStar - deriv μ uStar * uStar := by
    rcases lt_trichotomy w uStar with h | rfl | h
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) h
        (hμc.mono fun _ hz ↦ hw.le.trans hz.1) fun _ hz ↦ hμd _ (hw.trans hz.1)
      rw [eq_div_iff (sub_pos.mpr h).ne'] at hsl; nlinarith [hμanti (hw.trans hc.1) huStar hc.2]
    · exact le_rfl
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) h
        (hμc.mono fun _ hz ↦ huStar.le.trans hz.1) fun _ hz ↦ hμd _ (huStar.trans hz.1)
      rw [eq_div_iff (sub_pos.mpr h).ne'] at hsl; nlinarith [hμanti huStar (huStar.trans hc.1) hc.1]
  have hmax := hu.eq_or_lt.elim (fun h ↦ h ▸ le_of_tendsto (((hμc 0 self_mem_Ici).sub
    (continuous_const.mul continuous_id).continuousWithinAt).tendsto.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall hpos)) (hpos u)
  have hmul := mul_le_mul_of_nonneg_left (hder ▸ hmax) hp.le
  have hring (v : ℝ) : p * (1 / (p * Real.exp (ϱ * t)) * v) = Real.exp (-ϱ * t) * v := by
    rw [show -ϱ * t = -(ϱ * t) by ring, Real.exp_neg]
    field_simp [hp.ne', (Real.exp_pos (ϱ * t)).ne']
  simpa only [mul_sub, hring] using hmul

private lemma linear_ode_sol_va {c T x₀ : ℝ} {b : ℝ → ℝ} (hT : 0 < T)
    (hb : ContinuousOn b (Icc 0 T)) :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (c * s) * b s)
    TauCeti.IsPiecewiseC1On x 0 T ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, pwDeriv x T t = b t - c * x t) := by
  intro x; let cl (s : ℝ) : ℝ := min (max s 0) T
  have hcl s (hs : s ∈ Icc 0 T) : cl s = s := by simp [cl, max_eq_left hs.1, min_eq_left hs.2]
  let b₁ (s : ℝ) : ℝ := b (cl s)
  have hb₁ : Continuous b₁ := hb.comp_continuous ((continuous_id.max continuous_const).min
    continuous_const) fun s ↦ ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩
  let x₁ (t : ℝ) : ℝ := Real.exp (-c * t) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (c * s) * b₁ s)
  have hx₁ t : HasDerivAt x₁ (b₁ t - c * x₁ t) t := by
    convert (hd_exp_va (-c) t).mul (((by fun_prop : Continuous fun s ↦
      Real.exp (c * s) * b₁ s).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀) using 1
    simp only [x₁]; rw [← mul_assoc (Real.exp (-c * t)),
      show Real.exp (-c * t) * Real.exp (c * t) = 1 by rw [← Real.exp_add]; simp, one_mul]; ring
  have hC1 : ContDiff ℝ 1 x₁ := contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hx₁ t).differentiableAt,
    (show deriv x₁ = fun t ↦ b₁ t - c * x₁ t from funext fun t ↦ (hx₁ t).deriv) ▸
      hb₁.sub (continuous_const.mul (continuous_iff_continuousAt.mpr
        fun t ↦ (hx₁ t).continuousAt))⟩
  have heq : EqOn x x₁ (Icc 0 T) := fun t ht ↦ by
    dsimp only [x, x₁]; congr 2; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; simp only [b₁, hcl s ⟨hs.1, hs.2.trans ht.2⟩]
  refine ⟨(TauCeti.IsPiecewiseC1On.of_contDiffOn hC1.contDiffOn).congr (uIcc_of_le hT.le ▸ heq),
    by simp [x], fun t ht ↦ ?_⟩
  rw [pwDeriv_congr hT heq ht, pwDeriv_eq_of_hasDerivAt_va ht.2 (hx₁ t), heq ht]
  simp [b₁, hcl t ht]

end Helpers

/-! ### Volterra Advertising Problem, Admissibility Equivalence, and Adjoint Link -/

section SetupAndEquivalence

/-- Volterra integral optimal advertising problem (`5-7-Werbestrategien.tex`,
`(WerbungIGL1)`–`(WerbungIGL3)`), formulated as minimization of `-J` in `VolterraControlProblem`. -/
noncomputable def volterraAdvertisingProblem (T x₀ ϱ α δ π : ℝ) (μ S : ℝ → ℝ) :
    VolterraControlProblem ℝ ℝ where
  t₀ := 0
  t₁ := T
  x₀ := x₀
  U := Ici 0
  f := fun t x u ↦ -(Real.exp (-ϱ * t) * (π * x - u))
  φ := fun t s x u ↦ Real.exp (-δ * (t - s)) * (μ (max u 0) - α * x)
  S := fun x ↦ -(Real.exp (-ϱ * T) * S x)

section
variable (T x₀ ϱ α δ π : ℝ) (μ S : ℝ → ℝ)

lemma volterraAdvertisingProblem_def :
    volterraAdvertisingProblem T x₀ ϱ α δ π μ S = ⟨0, T, x₀, Ici 0,
      (fun t x u ↦ -(Real.exp (-ϱ * t) * (π * x - u))),
      (fun t s x u ↦ Real.exp (-δ * (t - s)) * (μ (max u 0) - α * x)),
      (fun x ↦ -(Real.exp (-ϱ * T) * S x))⟩ := by rfl

@[simp] lemma volterraAdvertisingProblem_t₀ :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).t₀ = 0 := by rfl

@[simp] lemma volterraAdvertisingProblem_t₁ :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).t₁ = T := by rfl

@[simp] lemma volterraAdvertisingProblem_x₀ :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).x₀ = x₀ := by rfl

@[simp] lemma volterraAdvertisingProblem_U :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).U = Ici 0 := by rfl

@[simp] lemma volterraAdvertisingProblem_f (t x u : ℝ) :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).f t x u =
      -(Real.exp (-ϱ * t) * (π * x - u)) := by rfl

@[simp] lemma volterraAdvertisingProblem_φ (t s x u : ℝ) :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).φ t s x u =
      Real.exp (-δ * (t - s)) * (μ (max u 0) - α * x) := by rfl

@[simp] lemma volterraAdvertisingProblem_S (x : ℝ) :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).S x =
      -(Real.exp (-ϱ * T) * S x) := by rfl

end

/-- Exact objective agreement between the Volterra and ODE advertising problems. -/
theorem volterraAdvertising_objective_eq (T x₀ ϱ α δ π : ℝ) (μ S : ℝ → ℝ)
    (x u : ℝ → ℝ) :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).objective x u =
      (advertisingProblem T x₀ ϱ α δ π μ S).objective x u := by
  simp only [VolterraControlProblem.objective_apply, StandardControlProblem.objective_apply,
    volterraAdvertisingProblem_t₀, volterraAdvertisingProblem_t₁, volterraAdvertisingProblem_f,
    volterraAdvertisingProblem_S, advertisingProblem_t₀, advertisingProblem_t₁,
    advertisingProblem_f, advertisingProblem_S]

/-- **Section 5.7 admissibility equivalence (`5-7-Werbestrategien.tex:38-46`)**:
when `μ` is continuous on `[0, ∞)`, a pair `(x, u)` is admissible for the Volterra advertising
problem (`WerbungIGL2`–`WerbungIGL3`) if and only if it is admissible for the ODE advertising
problem (`WerbungDGL2`–`WerbungDGL3`). -/
theorem volterraAdvertising_admissible_iff_ode {T x₀ ϱ α δ π : ℝ} {μ S : ℝ → ℝ}
    (hμc : ContinuousOn μ (Ici 0)) {x u : ℝ → ℝ} :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).IsAdmissible x u ↔
      (advertisingProblem T x₀ ϱ α δ π μ S).IsAdmissible x u := by
  rw [VolterraControlProblem.isAdmissible_iff, StandardControlProblem.isAdmissible_iff]
  simp only [volterraAdvertisingProblem_t₀, volterraAdvertisingProblem_t₁,
    volterraAdvertisingProblem_U, volterraAdvertisingProblem_x₀, volterraAdvertisingProblem_φ,
    advertisingProblem_t₀, advertisingProblem_t₁, advertisingProblem_U, advertisingProblem_x₀,
    advertisingProblem_φ]
  constructor
  · rintro ⟨hT, hx_cont, hu_pc, hu_mem, hx_int⟩
    have hx_0 : x 0 = x₀ := by simpa using hx_int 0 (left_mem_Icc.mpr hT.le)
    let g : ℝ → ℝ := fun s ↦ Real.exp (δ * s) * (μ (u s) - α * x s)
    have hμu_pc : IsPiecewiseContinuousOn (fun s ↦ μ (u s)) 0 T :=
      hu_pc.comp_continuousOn_of_isClosed hμc isClosed_Ici hu_mem
    have hg_pc : IsPiecewiseContinuousOn g 0 T :=
      (pc_exp_mul_va δ 0 T).smul (hμu_pc.sub (isPiecewiseContinuousOn_of_continuousOn
        (continuousOn_const.mul hx_cont)))
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    have hF_pc1 : TauCeti.IsPiecewiseC1On F 0 T :=
      intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hg_pc hT.le
    have hx_eq : EqOn x (fun t ↦ x₀ + Real.exp (-δ * t) * F t) (Icc 0 T) := by
      intro t ht
      rw [hx_int t ht]
      congr 1
      have hcongr : ∫ s in (0 : ℝ)..t, Real.exp (-δ * (t - s)) * (μ (max (u s) 0) - α * x s) =
          ∫ s in (0 : ℝ)..t, Real.exp (-δ * t) * g s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [max_eq_left (show 0 ≤ u s from hu_mem hsT)]
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add]
        congr 1; ring_nf
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hx_eq_uIcc : EqOn x (fun t ↦ x₀ + Real.exp (-δ * t) * F t) (uIcc 0 T) :=
      uIcc_of_le hT.le ▸ hx_eq
    have hx_pc1 : TauCeti.IsPiecewiseC1On x 0 T := by
      obtain ⟨pF, hpF, hFC1⟩ := hF_pc1.exists_breakpoints
      have haux_cont : ContinuousOn (fun t ↦ x₀ + Real.exp (-δ * t) * F t) (uIcc 0 T) :=
        continuousOn_const.add ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn.mul
          (uIcc_of_le hT.le ▸ hF_pc1.continuousOn))
      refine (TauCeti.IsPiecewiseC1On.of_breakpoints haux_cont pF hpF fun c d hcd hdisj ↦
        contDiffOn_const.add
          ((contDiff_const.mul contDiff_id).exp.contDiffOn.mul (hFC1 c d hcd hdisj))).congr
        hx_eq_uIcc
    refine ⟨hT, hx_pc1, hu_pc, hu_mem, hx_0, fun t ht ↦ ?_⟩
    rw [pwDeriv_congr hT hx_eq ht]
    rcases ht.2.eq_or_lt with ht_eq | htT
    · subst t
      have hF_der : HasDerivWithinAt F (g T) (Iic T) T := by
        have hint : IntervalIntegrable g volume 0 T := hg_pc.intervalIntegrable hT.le
        have hL : ContinuousWithinAt g (Iic T) T := by
          obtain ⟨S, hS, hg_cont, _⟩ := hg_pc
          refine (hg_cont T ⟨right_mem_Icc.mpr hT.le,
            fun h ↦ (hS h).2.ne rfl⟩).mono_of_mem_nhdsWithin ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin]
            with s hs1 hs2
          exact ⟨hs1.le, hs2⟩
        have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] T) :=
          ⟨Ioc 0 T, Ioc_mem_nhdsLE hT,
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint).aestronglyMeasurable⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hL
      have he_der : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-δ * t))
          (-δ * Real.exp (-δ * T)) (Iic T) T := (hd_exp_va (-δ) T).hasDerivWithinAt
      have htot := ((he_der.mul hF_der).const_add x₀).derivWithin (uniqueDiffWithinAt_Iic T)
      dsimp only [Pi.mul_apply] at htot
      rw [pwDeriv_of_ge le_rfl, htot]
      have hxT := hx_eq (right_mem_Icc.mpr hT.le)
      have hexp : Real.exp (-δ * T) * Real.exp (δ * T) = 1 := by rw [← Real.exp_add]; simp
      rw [max_eq_left (show 0 ≤ u T from hu_mem (right_mem_Icc.mpr hT.le))]
      dsimp only [g]
      calc (-δ * Real.exp (-δ * T)) * F T + Real.exp (-δ * T) *
            (Real.exp (δ * T) * (μ (u T) - α * x T))
          = -δ * (Real.exp (-δ * T) * F T) +
              (Real.exp (-δ * T) * Real.exp (δ * T)) * (μ (u T) - α * x T) := by ring
        _ = -δ * (x T - x₀) + 1 * (μ (u T) - α * x T) := by rw [hxT, hexp]; ring
        _ = -(α + δ) * x T + δ * x₀ + μ (u T) := by ring
    · have hF_der : HasDerivWithinAt F (g t) (Ici t) t := by
        have hint : IntervalIntegrable g volume 0 t :=
          (hg_pc.intervalIntegrable hT.le).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht))
        have hint_tb : IntervalIntegrable g volume t T :=
          (hg_pc.intervalIntegrable hT.le).mono_set
            (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ ht) right_mem_uIcc)
        obtain ⟨S, _, hg_cont, hg_jump⟩ := hg_pc
        have hR : ContinuousWithinAt g (Ici t) t := by
          by_cases htS : t ∈ S
          · exact (hg_jump t htS).1
          · refine (hg_cont t ⟨ht, htS⟩).mono_of_mem_nhdsWithin ?_
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT), self_mem_nhdsWithin]
              with s hs1 hs2
            exact ⟨ht.1.trans hs2, hs1.le⟩
        have hmeas : StronglyMeasurableAtFilter g (𝓝[>] t) :=
          ⟨Ioc t T, Ioc_mem_nhdsGT htT,
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le htT.le).mp
              hint_tb).aestronglyMeasurable⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
          (hR.mono Ioi_subset_Ici_self)
      have he_der : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-δ * s))
          (-δ * Real.exp (-δ * t)) (Ici t) t := (hd_exp_va (-δ) t).hasDerivWithinAt
      have htot := ((he_der.mul hF_der).const_add x₀).derivWithin (uniqueDiffWithinAt_Ici t)
      dsimp only [Pi.mul_apply] at htot
      rw [pwDeriv_of_lt htT, htot]
      have hxt := hx_eq ht
      have hexp : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by rw [← Real.exp_add]; simp
      rw [max_eq_left (show 0 ≤ u t from hu_mem ht)]
      dsimp only [g]
      calc (-δ * Real.exp (-δ * t)) * F t + Real.exp (-δ * t) *
            (Real.exp (δ * t) * (μ (u t) - α * x t))
          = -δ * (Real.exp (-δ * t) * F t) +
              (Real.exp (-δ * t) * Real.exp (δ * t)) * (μ (u t) - α * x t) := by ring
        _ = -δ * (x t - x₀) + 1 * (μ (u t) - α * x t) := by rw [hxt, hexp]; ring
        _ = -(α + δ) * x t + δ * x₀ + μ (u t) := by ring
  · rintro ⟨hT, hx_pc1, hu_pc, hu_mem, hx_0, hx_ode⟩
    refine ⟨hT, uIcc_of_le hT.le ▸ hx_pc1.continuousOn, hu_pc, hu_mem, fun t ht ↦ ?_⟩
    have hμu_pc : IsPiecewiseContinuousOn (fun s ↦ μ (max (u s) 0)) 0 T :=
      (hu_pc.comp_continuousOn_of_isClosed hμc isClosed_Ici hu_mem).congr fun s hs ↦ by
        simp [Function.comp_apply, max_eq_left (hu_mem hs)]
    have he_pc1 : TauCeti.IsPiecewiseC1On (fun s ↦ Real.exp (δ * s)) 0 T :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_const.mul contDiff_id).exp.contDiffOn
    have hint_z : Real.exp (δ * t) * x t - x₀ =
        ∫ s in (0 : ℝ)..t, Real.exp (δ * s) * (δ * x₀ + μ (max (u s) 0) - α * x s) := by
      rw [show Real.exp (δ * t) * x t - x₀ =
            ⟪Real.exp (δ * t), x t⟫_ℝ - ⟪Real.exp (δ * 0), x 0⟫_ℝ by simp [hx_0, mul_comm],
        ← intervalIntegral_inner_pwDeriv_eq_sub_of_mem he_pc1 hx_pc1 hT.le
          (left_mem_Icc.mpr hT.le) ht]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [pwDeriv_eq_of_hasDerivAt_va hsT.2 (hd_exp_va δ s), hx_ode s hsT]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have hmul := congrArg (fun y ↦ Real.exp (-δ * t) * y) hint_z
    have hexp0 : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by rw [← Real.exp_add]; simp
    have hmul_lhs : Real.exp (-δ * t) * (Real.exp (δ * t) * x t - x₀) =
        x t - Real.exp (-δ * t) * x₀ := by
      rw [mul_sub, ← mul_assoc, hexp0, one_mul]
    rw [hmul_lhs, ← intervalIntegral.integral_const_mul] at hmul
    have hsplit : ∫ s in (0 : ℝ)..t, Real.exp (-δ * t) *
          (Real.exp (δ * s) * (δ * x₀ + μ (max (u s) 0) - α * x s)) =
        (∫ s in (0 : ℝ)..t, Real.exp (-δ * (t - s)) * (δ * x₀)) +
        (∫ s in (0 : ℝ)..t, Real.exp (-δ * (t - s)) * (μ (max (u s) 0) - α * x s)) := by
      have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-δ * (t - s)) * (δ * x₀)) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable 0 t
      have h_integrand : IsPiecewiseContinuousOn
          (fun s ↦ Real.exp (-δ * (t - s)) * (μ (max (u s) 0) - α * x s)) 0 T :=
        (isPiecewiseContinuousOn_of_continuousOn
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).smul
          (hμu_pc.sub (isPiecewiseContinuousOn_of_continuousOn
            (continuousOn_const.mul (uIcc_of_le hT.le ▸ hx_pc1.continuousOn))))
      have hint2 : IntervalIntegrable
          (fun s ↦ Real.exp (-δ * (t - s)) * (μ (max (u s) 0) - α * x s)) volume 0 t :=
        (h_integrand.intervalIntegrable hT.le).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht))
      rw [← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hexps : Real.exp (-δ * t) * Real.exp (δ * s) = Real.exp (-δ * (t - s)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, hexps]; ring
    rw [hsplit] at hmul
    linarith [volterra_integral_delta_x0 δ x₀ t]

/-- Global optimality equivalence between the Volterra and ODE advertising problems. -/
theorem volterraAdvertising_isGlobalMin_iff_ode {T x₀ ϱ α δ π : ℝ} {μ S : ℝ → ℝ}
    (hμc : ContinuousOn μ (Ici 0)) {x u : ℝ → ℝ} :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).IsGlobalMin x u ↔
      (advertisingProblem T x₀ ϱ α δ π μ S).IsGlobalMin x u := by
  simp only [VolterraControlProblem.isGlobalMin_iff, StandardControlProblem.isGlobalMin_iff,
    volterraAdvertising_admissible_iff_ode hμc, volterraAdvertising_objective_eq]

/-- Strong local optimality equivalence between the Volterra and ODE advertising problems. -/
theorem volterraAdvertising_isStrongLocalMin_iff_ode {T x₀ ϱ α δ π : ℝ} {μ S : ℝ → ℝ}
    (hμc : ContinuousOn μ (Ici 0)) {x u : ℝ → ℝ} :
    (volterraAdvertisingProblem T x₀ ϱ α δ π μ S).IsStrongLocalMin x u ↔
      (advertisingProblem T x₀ ϱ α δ π μ S).IsStrongLocalMin x u := by
  simp only [VolterraControlProblem.isStrongLocalMin_iff,
    StandardControlProblem.isStrongLocalMin_iff, volterraAdvertising_admissible_iff_ode hμc,
    volterraAdvertising_objective_eq, volterraAdvertisingProblem_t₀,
    volterraAdvertisingProblem_t₁, advertisingProblem_t₀, advertisingProblem_t₁]

/-- Volterra adjoint `q(t)` (`5-7-Werbestrategien.tex:70`), defined explicitly in terms of the ODE
adjoint `p = advertisingSalvageAdjoint`:
`q(t) = e^{-ϱ T} θ + ∫_T^t (α p(s) - π e^{-ϱ s}) ds`. -/
noncomputable def volterraAdvertisingAdjoint (T ϱ α δ π θ t : ℝ) : ℝ :=
  Real.exp (-ϱ * T) * θ +
    ∫ s in T..t, (α * advertisingSalvageAdjoint T ϱ α δ π θ s - π * Real.exp (-ϱ * s))

lemma volterraAdvertisingAdjoint_def (T ϱ α δ π θ : ℝ) :
    volterraAdvertisingAdjoint T ϱ α δ π θ = fun t ↦ Real.exp (-ϱ * T) * θ +
      ∫ s in T..t, (α * advertisingSalvageAdjoint T ϱ α δ π θ s - π * Real.exp (-ϱ * s)) := by
  rfl

@[simp, grind =] lemma volterraAdvertisingAdjoint_apply (T ϱ α δ π θ t : ℝ) :
    volterraAdvertisingAdjoint T ϱ α δ π θ t = Real.exp (-ϱ * T) * θ +
      ∫ s in T..t, (α * advertisingSalvageAdjoint T ϱ α δ π θ s - π * Real.exp (-ϱ * s)) := by
  rfl

/-- **Section 5.7 continuous-adjoint Pontryagin formula (`WerbungIGL4`,
`5-7-Werbestrategien.tex:18-20`)**: for `u ≥ 0`, `volterraContinuousPontryagin` matches the
displayed expression in `WerbungIGL4`. -/
theorem volterraAdvertising_continuousPontryagin_eq (T x₀ ϱ α δ π : ℝ) (μ S q : ℝ → ℝ)
    (t x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    volterraContinuousPontryagin (volterraAdvertisingProblem T x₀ ϱ α δ π μ S) t x u q =
      -(∫ τ in t..T, Real.exp (-δ * (τ - t)) * (μ u - α * x) * pwDeriv q T τ) +
        Real.exp (-δ * (T - t)) * (μ u - α * x) * q T + Real.exp (-ϱ * t) * (π * x - u) := by
  rw [volterraContinuousPontryagin_apply]
  simp only [volterraAdvertisingProblem_t₁, volterraAdvertisingProblem_φ,
    volterraAdvertisingProblem_f, max_eq_left hu, RCLike.inner_apply, conj_trivial, sub_neg_eq_add]
  simp_rw [mul_comm (pwDeriv q T _)]; ring

/-- Exact link between `p = advertisingSalvageAdjoint` and `q = volterraAdvertisingAdjoint`
(`5-7-Werbestrategien.tex:48-70`):
1. `q` is `C¹` on `ℝ` with `q'(t) = α p(t) - π e^{-ϱ t}` and `q(T) = e^{-ϱ T} θ = p(T)`;
2. `p(t) = -∫_t^T e^{-δ(τ - t)} q'(τ) dτ + e^{-δ(T - t)} q(T)`;
3. `p'(t) = δ p(t) + q'(t)`;
4. `q` solves the true Volterra adjoint equation (`5-7-Werbestrategien.tex:24` with `- π e^{-ϱ t}`);
5. `H₀^ℐ(t, x, u, q) = p(t)(μ(max u 0) - α x) + e^{-ϱ t}(π x - u)` for `t ≤ T`. -/
theorem volterraAdvertising_link_p_q {T x₀ ϱ α δ π θ : ℝ} {μ S : ℝ → ℝ}
    (hsum : α + δ + ϱ ≠ 0) :
    let P := volterraAdvertisingProblem T x₀ ϱ α δ π μ S
    let p := advertisingSalvageAdjoint T ϱ α δ π θ
    let q := volterraAdvertisingAdjoint T ϱ α δ π θ
    ContDiff ℝ 1 q ∧
    (∀ t : ℝ, HasDerivAt q (α * p t - π * Real.exp (-ϱ * t)) t) ∧
    q T = Real.exp (-ϱ * T) * θ ∧
    (∀ t : ℝ, p t = -(∫ τ in t..T, Real.exp (-δ * (τ - t)) * deriv q τ) +
      Real.exp (-δ * (T - t)) * q T) ∧
    (∀ t : ℝ, HasDerivAt p (δ * p t + deriv q t) t) ∧
    (∀ t : ℝ, deriv q t = -(∫ τ in t..T, α * Real.exp (-δ * (τ - t)) * deriv q τ) +
      α * Real.exp (-δ * (T - t)) * q T - π * Real.exp (-ϱ * t)) ∧
    (∀ t ≤ T, ∀ x u, volterraContinuousPontryagin P t x u q =
      p t * (μ (max u 0) - α * x) + Real.exp (-ϱ * t) * (π * x - u)) := by
  intro P p q
  have hp_cont : Continuous p := by simp only [p, advertisingSalvageAdjoint_def]; fun_prop
  have hg_cont : Continuous (fun s ↦ α * p s - π * Real.exp (-ϱ * s)) := by fun_prop
  have hq_der : ∀ t : ℝ, HasDerivAt q (α * p t - π * Real.exp (-ϱ * t)) t := fun t ↦ by
    dsimp only [q]; rw [volterraAdvertisingAdjoint_def]
    exact (hg_cont.integral_hasStrictDerivAt T t).hasDerivAt.const_add (Real.exp (-ϱ * T) * θ)
  have hq_c1 : ContDiff ℝ 1 q := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hq_der t).differentiableAt,
      (show deriv q = fun t ↦ α * p t - π * Real.exp (-ϱ * t) from
        funext fun t ↦ (hq_der t).deriv) ▸ hg_cont⟩
  have hq_T : q T = Real.exp (-ϱ * T) * θ := by simp [q]
  have hp_eq : p = fun s ↦ (Real.exp (-ϱ * T) * θ - π * Real.exp (-ϱ * T) / (α + δ + ϱ)) *
      Real.exp ((α + δ) * (s - T)) + π / (α + δ + ϱ) * Real.exp (-ϱ * s) :=
    funext fun s ↦ by simp only [p, advertisingSalvageAdjoint_apply]; ring
  have hp_der : ∀ t : ℝ, HasDerivAt p ((α + δ) * p t - π * Real.exp (-ϱ * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp ((α + δ) * (s - T)))
        ((α + δ) * Real.exp ((α + δ) * (t - T))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const T).const_mul (α + δ)).exp
    rw [hp_eq]
    convert (h1.const_mul _).add ((hd_exp_va (-ϱ) t).const_mul _) using 1
    field_simp [hsum]; ring
  have hp_T : p T = Real.exp (-ϱ * T) * θ := by simp [p]
  have hp_deriv_q : ∀ t : ℝ, HasDerivAt p (δ * p t + deriv q t) t := fun t ↦ by
    rw [(hq_der t).deriv]
    convert hp_der t using 1; ring
  have hp_rep : ∀ t : ℝ, p t = -(∫ τ in t..T, Real.exp (-δ * (τ - t)) * deriv q τ) +
      Real.exp (-δ * (T - t)) * q T := fun t ↦ by
    have hftc_der : ∀ τ : ℝ, HasDerivAt (fun s ↦ Real.exp (-δ * (s - t)) * p s)
        (Real.exp (-δ * (τ - t)) * deriv q τ) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-δ * (s - t)))
          (-δ * Real.exp (-δ * (τ - t))) τ := by
        simpa [mul_comm] using (((hasDerivAt_id τ).sub_const t).const_mul (-δ)).exp
      convert h1.mul (hp_deriv_q τ) using 1; ring
    have hint : IntervalIntegrable (fun τ ↦ Real.exp (-δ * (τ - t)) * deriv q τ) volume t T :=
      ((by fun_prop : Continuous fun τ ↦ Real.exp (-δ * (τ - t))).mul
        (hq_c1.continuous_deriv le_rfl)).intervalIntegrable t T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hftc_der τ) hint
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, hp_T] at hftc
    rw [hq_T]; linarith
  have hq_int : ∀ t : ℝ, deriv q t =
      -(∫ τ in t..T, α * Real.exp (-δ * (τ - t)) * deriv q τ) +
        α * Real.exp (-δ * (T - t)) * q T - π * Real.exp (-ϱ * t) := fun t ↦ by
    have hcongr : ∫ τ in t..T, α * Real.exp (-δ * (τ - t)) * deriv q τ =
        α * ∫ τ in t..T, Real.exp (-δ * (τ - t)) * deriv q τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [(hq_der t).deriv, hp_rep t, hcongr]; ring
  have hH_eq : ∀ t ≤ T, ∀ x u, volterraContinuousPontryagin P t x u q =
      p t * (μ (max u 0) - α * x) + Real.exp (-ϱ * t) * (π * x - u) := fun t ht x u ↦ by
    rw [volterraContinuousPontryagin_apply]
    simp only [P, volterraAdvertisingProblem_t₁, volterraAdvertisingProblem_φ,
      volterraAdvertisingProblem_f, RCLike.inner_apply, conj_trivial, sub_neg_eq_add]
    have hpw : ∫ τ in t..T, pwDeriv q T τ * (Real.exp (-δ * (τ - t)) * (μ (max u 0) - α * x)) =
        (μ (max u 0) - α * x) * ∫ τ in t..T, Real.exp (-δ * (τ - t)) * deriv q τ := by
      have hint_eq : ∫ τ in t..T,
            pwDeriv q T τ * (Real.exp (-δ * (τ - t)) * (μ (max u 0) - α * x)) =
          ∫ τ in t..T,
            (μ (max u 0) - α * x) * (Real.exp (-δ * (τ - t)) * deriv q τ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ τ ∂volume, τ ≠ T by simp [ae_iff, measure_singleton]] with
          τ hτ hmem
        rw [uIoc_of_le ht] at hmem
        have hlt : τ < T := hmem.2.lt_of_ne hτ
        rw [pwDeriv_of_lt hlt, (hq_der τ).hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Ici τ), (hq_der τ).deriv]
        ring
      rw [hint_eq, intervalIntegral.integral_const_mul]
    rw [hpw, hp_rep t]; ring
  exact ⟨hq_c1, hq_der, hq_T, hp_rep, hp_deriv_q, hq_int, hH_eq⟩

/-- **Refutation of the sign erratum in `WerbungIGL5` (`5-7-Werbestrategien.tex:24`)**:
`5-7-Werbestrategien.tex:24` prints
`q'(s) = -∫_t^T α e^{-δ(τ - t)} q'(τ) dτ + α e^{-δ(T - t)} q(T) + π e^{-ϱ t}`,
which has `+ π e^{-ϱ t}` instead of `- π e^{-ϱ t}` (and `q'(s)` instead of `q'(t)`).
Evaluating at `t = T`, `q` violates the printed `+ π e^{-ϱ t}` identity whenever `π ≠ 0`. -/
theorem volterraAdvertising_l24_adjoint_sign_erratum {T ϱ α δ π θ : ℝ} (hπ : π ≠ 0) :
    let q := volterraAdvertisingAdjoint T ϱ α δ π θ
    deriv q T ≠ -(∫ τ in T..T, α * Real.exp (-δ * (τ - T)) * deriv q τ) +
      α * Real.exp (-δ * (T - T)) * q T + π * Real.exp (-ϱ * T) := by
  intro q
  let p := advertisingSalvageAdjoint T ϱ α δ π θ
  have hq_derT : deriv q T = α * p T - π * Real.exp (-ϱ * T) := by
    have hg_cont : Continuous (fun s ↦ α * p s - π * Real.exp (-ϱ * s)) := by
      simp only [p, advertisingSalvageAdjoint_def]; fun_prop
    exact ((hg_cont.integral_hasStrictDerivAt T T).hasDerivAt.const_add
      (Real.exp (-ϱ * T) * θ)).deriv
  have hqT : q T = Real.exp (-ϱ * T) * θ := by simp [q]
  have hpT : p T = Real.exp (-ϱ * T) * θ := by simp [p]
  simp only [intervalIntegral.integral_same, neg_zero, zero_add, sub_self, mul_zero,
    Real.exp_zero, mul_one, hq_derT, hqT, hpT]
  intro heq
  have hzero : π * Real.exp (-ϱ * T) = 0 := by linarith
  exact (mul_ne_zero hπ (Real.exp_pos _).ne') hzero

end SetupAndEquivalence

/-! ### Full Volterra PMP & Arrow Optimality for Zero-Salvage and Salvage Cases -/

section Optimality

private structure VolterraAdvertisingCoreResult (T : ℝ) (P : VolterraControlProblem ℝ ℝ)
    (xStar uStar q : ℝ → ℝ) : Prop where
  admissible : P.IsAdmissible xStar uStar
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ xStar t
  adjoint_pc1 : TauCeti.IsPiecewiseC1On q 0 T
  transversality : q T = -gradient P.S (xStar T)
  adjoint_ode : ∀ t ∈ Icc 0 T, pwDeriv q T t = -gradient
    (fun y ↦ volterraContinuousPontryagin P t y (uStar t) q) (xStar t)
  max_cond : ∀ t ∈ Icc 0 T, ∀ u ∈ P.U, volterraContinuousPontryagin P t (xStar t) u q ≤
    volterraContinuousPontryagin P t (xStar t) (uStar t) q
  strong_local_min : P.IsStrongLocalMin xStar uStar
  global_min : P.IsGlobalMin xStar uStar

private lemma volterraAdvertising_arrow_core {T x₀ ϱ α δ π θ : ℝ} {μ S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : 0 ≤ x₀) (hϱ : 0 < ϱ) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hμc : ContinuousOn μ (Ici 0)) (hμnn : ∀ v ≥ 0, 0 ≤ μ v)
    {xStar uStar : ℝ → ℝ}
    (hu_cont : ContinuousOn uStar (Icc 0 T)) (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ uStar t)
    (hx_eq : xStar = fun t ↦ Real.exp (-(α + δ) * t) * (x₀ + ∫ s in (0 : ℝ)..t,
      Real.exp ((α + δ) * s) * (δ * x₀ + μ (uStar s))))
    (hS_der : HasDerivAt S θ (xStar T))
    (hS_sub : ∀ z ∈ Ici 0, S z - S (xStar T) ≤ θ * (z - xStar T))
    (hmax_u : ∀ t ∈ Icc 0 T, ∀ u ≥ (0 : ℝ),
      advertisingSalvageAdjoint T ϱ α δ π θ t * μ u - Real.exp (-ϱ * t) * u ≤
        advertisingSalvageAdjoint T ϱ α δ π θ t * μ (uStar t) - Real.exp (-ϱ * t) * uStar t) :
    VolterraAdvertisingCoreResult T (volterraAdvertisingProblem T x₀ ϱ α δ π μ S) xStar uStar
      (volterraAdvertisingAdjoint T ϱ α δ π θ) := by
  let P := volterraAdvertisingProblem T x₀ ϱ α δ π μ S
  let q := volterraAdvertisingAdjoint T ϱ α δ π θ
  have hsum : 0 < α + δ + ϱ := by linarith
  let p := advertisingSalvageAdjoint T ϱ α δ π θ
  let P_ode := advertisingProblem T x₀ ϱ α δ π μ S
  obtain ⟨hq_c1, hq_der, hq_T, _, hp_deriv_q, _, hH_eq⟩ :=
    volterraAdvertising_link_p_q (T := T) (x₀ := x₀) (ϱ := ϱ) (α := α) (δ := δ) (π := π)
      (θ := θ) (μ := μ) (S := S) hsum.ne'
  have hp_der : ∀ t : ℝ, HasDerivAt p ((α + δ) * p t - π * Real.exp (-ϱ * t)) t := fun t ↦ by
    have hp := hp_deriv_q t; rw [(hq_der t).deriv] at hp; convert hp using 1; ring
  have hp_T : p T = Real.exp (-ϱ * T) * θ := by simp [p]
  have hb_cont : ContinuousOn (fun s ↦ δ * x₀ + μ (uStar s)) (Icc 0 T) :=
    continuousOn_const.add (hμc.comp hu_cont hu_nn)
  obtain ⟨hx_pc1, hx_zero, hx_pw⟩ := linear_ode_sol_va (c := α + δ) hT hb_cont
  rw [← hx_eq] at hx_pc1 hx_zero hx_pw
  have hadm_ode : P_ode.IsAdmissible xStar uStar := by
    rw [P_ode.isAdmissible_iff]
    simp only [P_ode, advertisingProblem_t₀, advertisingProblem_t₁, advertisingProblem_U,
      advertisingProblem_x₀, advertisingProblem_φ]
    exact ⟨hT, hx_pc1, isPiecewiseContinuousOn_of_continuousOn hu_cont, hu_nn, hx_zero,
      fun t ht ↦ by rw [hx_pw t ht, max_eq_left (hu_nn t ht)]; ring⟩
  have hadm : P.IsAdmissible xStar uStar :=
    (volterraAdvertising_admissible_iff_ode hμc).mpr hadm_ode
  have hx_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ xStar t :=
    nonneg_state_of_ode_va hT hx₀ hδ hμnn hadm_ode
  have hq_pc1 : TauCeti.IsPiecewiseC1On q 0 T :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn hq_c1.contDiffOn
  have hp_pc1 : TauCeti.IsPiecewiseC1On p 0 T := by
    have hp_c : Continuous p := by simp only [p, advertisingSalvageAdjoint_def]; fun_prop
    have hp_c1 : ContDiff ℝ 1 p := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hp_der t).differentiableAt,
        (show deriv p = fun t ↦ (α + δ) * p t - π * Real.exp (-ϱ * t) from
          funext fun t ↦ (hp_der t).deriv) ▸
          ((continuous_const.mul hp_c).sub (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))))⟩
    exact TauCeti.IsPiecewiseC1On.of_contDiffOn hp_c1.contDiffOn
  have hq_trans : q T = -gradient P.S (xStar T) := by
    have hPS : HasDerivAt P.S (-(Real.exp (-ϱ * T) * θ)) (xStar T) := by
      change HasDerivAt (fun x ↦ -(Real.exp (-ϱ * T) * S x)) _ (xStar T)
      exact (hS_der.const_mul (Real.exp (-ϱ * T))).neg
    dsimp only [q]
    rw [hq_T, hPS.hasGradientAt.gradient]; simp
  have hq_pw t (ht : t ∈ Icc 0 T) : pwDeriv q T t = -gradient
      (fun y ↦ volterraContinuousPontryagin P t y (uStar t) q) (xStar t) := by
    have hfun : (fun y ↦ volterraContinuousPontryagin P t y (uStar t) q) =
        fun y ↦ (π * Real.exp (-ϱ * t) - α * p t) * y +
          (p t * μ (uStar t) - Real.exp (-ϱ * t) * uStar t) := funext fun y ↦ by
      rw [hH_eq t ht.2 y (uStar t), max_eq_left (hu_nn t ht)]; ring
    have hd : HasDerivAt (fun y ↦ volterraContinuousPontryagin P t y (uStar t) q)
        (π * Real.exp (-ϱ * t) - α * p t) (xStar t) := by
      rw [hfun]
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (xStar t)).const_mul
        (π * Real.exp (-ϱ * t) - α * p t)).add_const
        (p t * μ (uStar t) - Real.exp (-ϱ * t) * uStar t)
    rw [pwDeriv_eq_of_hasDerivAt_va ht.2 (hq_der t), hd.hasGradientAt.gradient]
    simp only [RCLike.conj_to_real]; dsimp only [p]; ring
  have hmax_all t (ht : t ∈ Icc 0 T) u (hu : u ∈ P.U) :
      volterraContinuousPontryagin P t (xStar t) u q ≤
        volterraContinuousPontryagin P t (xStar t) (uStar t) q := by
    simp only [P, volterraAdvertisingProblem_U, mem_Ici] at hu
    rw [hH_eq t ht.2 (xStar t) u, hH_eq t ht.2 (xStar t) (uStar t),
      max_eq_left hu, max_eq_left (hu_nn t ht)]
    linarith [hmax_u t ht u hu]
  have hglob_ode : P_ode.IsGlobalMin xStar uStar := by
    rw [P_ode.isGlobalMin_iff]
    refine ⟨hadm_ode, fun x u hx_ode ↦ ?_⟩
    have hx' := (P_ode.isAdmissible_iff _ _).mp hx_ode
    simp only [P_ode, advertisingProblem_t₀, advertisingProblem_t₁, advertisingProblem_x₀,
      advertisingProblem_U] at hx'
    have hadm' := (P_ode.isAdmissible_iff _ _).mp hadm_ode
    simp only [P_ode, advertisingProblem_t₀, advertisingProblem_t₁, advertisingProblem_x₀,
      advertisingProblem_U] at hadm'
    have hxT_nn : 0 ≤ x T :=
      nonneg_state_of_ode_va hT hx₀ hδ hμnn hx_ode T (right_mem_Icc.mpr hT.le)
    have hS : P_ode.S (xStar T) - P_ode.S (x T) ≤ p T * (x T - xStar T) := by
      simp only [P_ode, advertisingProblem_S, hp_T]
      linarith [mul_le_mul_of_nonneg_left (hS_sub (x T) hxT_nn) (Real.exp_pos (-ϱ * T)).le]
    have hpc_sub := hx'.2.1.sub hadm'.2.1
    have hibp := intervalIntegral_inner_pwDeriv_eq_sub hp_pc1 hpc_sub hT.le
    simp only [RCLike.inner_apply, conj_trivial, hx'.2.2.2.2.1, hadm'.2.2.2.2.1, sub_self,
      zero_mul, sub_zero] at hibp
    have hf_c : Continuous fun q : ℝ × ℝ × ℝ ↦ P_ode.f q.1 q.2.1 q.2.2 := by
      simp only [P_ode, advertisingProblem_f]; fun_prop
    have hfp {y v} (hy : P_ode.IsAdmissible y v) :
        IntervalIntegrable (fun t ↦ P_ode.f t (y t) (v t)) volume 0 T := by
      have hy' := (P_ode.isAdmissible_iff _ _).mp hy
      simp only [P_ode, advertisingProblem_t₀, advertisingProblem_t₁] at hy'
      exact (((isPiecewiseContinuousOn_of_continuousOn continuousOn_id).prodMk
        ((isPiecewiseContinuousOn_of_continuousOn
          (uIcc_of_le hT.le ▸ hy'.2.1.continuousOn)).prodMk hy'.2.2.1)).comp_continuous
        hf_c).intervalIntegrable hT.le
    have hint := intervalIntegral.integral_mono_on hT.le
      ((((isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le hT.le ▸ hpc_sub.continuousOn)).smul
        (isPiecewiseContinuousOn_pwDeriv hp_pc1 hT.le)).add
        ((isPiecewiseContinuousOn_pwDeriv hpc_sub hT.le).smul
          (isPiecewiseContinuousOn_of_continuousOn
            (uIcc_of_le hT.le ▸ hp_pc1.continuousOn)))).intervalIntegrable hT.le)
      ((hfp hx_ode).sub (hfp hadm_ode)) fun t ht ↦ by
        rw [pwDeriv_sub_of_isPiecewiseC1On hT hx'.2.1 hadm'.2.1 ht, hx'.2.2.2.2.2 t ht,
          hadm'.2.2.2.2.2 t ht, pwDeriv_eq_of_hasDerivAt_va ht.2 (hp_der t)]
        have hux := hx'.2.2.2.1 ht
        simp only [P_ode, advertisingProblem_f, advertisingProblem_φ, smul_eq_mul,
          max_eq_left hux, max_eq_left (hu_nn t ht)]
        linarith [hmax_u t ht (u t) hux]
    simp only [smul_eq_mul] at hint
    rw [hibp, intervalIntegral.integral_sub (hfp hx_ode) (hfp hadm_ode)] at hint
    simp only [StandardControlProblem.objective_apply, P_ode, advertisingProblem_t₀,
      advertisingProblem_t₁]
    linarith
  have hglob : P.IsGlobalMin xStar uStar :=
    (volterraAdvertising_isGlobalMin_iff_ode hμc).mpr hglob_ode
  exact ⟨hadm, hx_nonneg, hq_pc1, hq_trans, hq_pw, hmax_all, hglob.isStrongLocalMin, hglob⟩

/-- **Zero-salvage Volterra advertising optimality (`5-7-Werbestrategien.tex:14-74`)** for all
`T > 0`, `x₀ ∈ [0, 1]`, `ϱ > 0`, `α ≥ 0`, `δ ≥ 0`, `π > 0`. -/
theorem volterraAdvertisingZeroScrap_optimality {T x₀ ϱ α δ π γ : ℝ} {μ : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hπ : 0 < π)
    (hμ : IsAdvertisingEffectiveness μ γ) :
    let P := volterraAdvertisingProblem T x₀ ϱ α δ π μ (fun _ ↦ 0)
    let xStar := advertisingZeroScrapXStar T x₀ ϱ α δ π μ
    let uStar := advertisingZeroScrapUStar T ϱ α δ π μ
    let p := advertisingZeroScrapAdjoint T ϱ α δ π
    let q := volterraAdvertisingAdjoint T ϱ α δ π 0
    P.IsAdmissible xStar uStar ∧ (∀ t ∈ Icc 0 T, 0 ≤ xStar t) ∧
    ContinuousOn uStar (Icc 0 T) ∧ uStar T = 0 ∧
    (∀ t ∈ Ico 0 T, 0 < uStar t ∧ deriv μ (uStar t) = 1 / (p t * Real.exp (ϱ * t))) ∧
    TauCeti.IsPiecewiseC1On q 0 T ∧ q T = -gradient P.S (xStar T) ∧
    (∀ t ∈ Icc 0 T, pwDeriv q T t = -gradient
      (fun y ↦ volterraContinuousPontryagin P t y (uStar t) q) (xStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ u ∈ P.U, volterraContinuousPontryagin P t (xStar t) u q ≤
      volterraContinuousPontryagin P t (xStar t) (uStar t) q) ∧
    P.IsStrongLocalMin xStar uStar ∧ P.IsGlobalMin xStar uStar := by
  intro P xStar uStar p q
  have hμc := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.2.1
  obtain ⟨hdc, hanti, hpos, h0, hinf, hμd, hμ_bd⟩ := eff_spec_va hμ
  have hsum : 0 < α + δ + ϱ := by linarith
  have hp_eq0 : p = advertisingSalvageAdjoint T ϱ α δ π 0 := by ext t; simp [p]
  have hpe_eq (t : ℝ) : p t * Real.exp (ϱ * t) =
      π / (α + δ + ϱ) * (1 - Real.exp ((α + δ + ϱ) * (t - T))) := by
    have h1 : Real.exp (-ϱ * T) * Real.exp ((α + δ) * (t - T)) * Real.exp (ϱ * t) =
        Real.exp ((α + δ + ϱ) * (t - T)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-ϱ * t) * Real.exp (ϱ * t) = 1 := by rw [← Real.exp_add]; simp
    simp only [p, advertisingZeroScrapAdjoint_apply]
    linear_combination -(π / (α + δ + ϱ)) * h1 + (π / (α + δ + ϱ)) * h2
  have hp_lt (t : ℝ) (ht : t < T) : 0 < p t ∧
      advertisingPsi T α δ π ϱ t = 1 / (p t * Real.exp (ϱ * t)) ∧
      0 < advertisingPsi T α δ π ϱ t := by
    have hexp := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hsum (sub_neg.mpr ht))
    have hpe : 0 < p t * Real.exp (ϱ * t) := by rw [hpe_eq t]; positivity
    have hψ : advertisingPsi T α δ π ϱ t = 1 / (p t * Real.exp (ϱ * t)) := by
      rw [advertisingPsi_apply, hpe_eq t]; field_simp [hsum.ne', hπ.ne', (sub_pos.mpr hexp).ne']
    exact ⟨pos_of_mul_pos_left hpe (Real.exp_pos _).le, hψ,
      by rw [advertisingPsi_apply]; exact div_pos hsum (mul_pos hπ (sub_pos.mpr hexp))⟩
  have hu_T : uStar T = 0 := by simp [uStar]
  have hu_lt (t : ℝ) (ht : t ∈ Ico 0 T) :
      0 < uStar t ∧ deriv μ (uStar t) = 1 / (p t * Real.exp (ϱ * t)) := by
    have hsp := invMargVa_spec hdc hanti hpos h0 hinf (hp_lt t ht.2).2.2
    simp only [uStar, advertisingZeroScrapUStar_apply, ite_eq_left ht.2]
    exact ⟨hsp.1, hsp.2.1.trans (hp_lt t ht.2).2.1⟩
  have hψ_cont : ContinuousOn (advertisingPsi T α δ π ϱ) (Ico 0 T) := by
    simp only [advertisingPsi_def]
    exact continuousOn_const.div (by fun_prop) fun t (ht : t ∈ Ico 0 T) ↦
      mul_ne_zero hπ.ne' (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg hsum (sub_neg.mpr ht.2)))).ne'
  have hψ_lim : Tendsto (advertisingPsi T α δ π ϱ) (𝓝[<] T) atTop := by
    have hden : Tendsto (fun t ↦ π * (1 - Real.exp ((α + δ + ϱ) * (t - T)))) (𝓝[<] T) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (by fun_prop : ContinuousAt (fun t ↦
          π * (1 - Real.exp ((α + δ + ϱ) * (t - T)))) T).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < T) ↦ mul_pos hπ (sub_pos.mpr
          (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hsum (sub_neg.mpr ht))))⟩
    exact ((tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop hsum).congr
      fun t ↦ by simp [advertisingPsi_apply, div_eq_mul_inv]
  have hinv_props := invMargVa_props hdc hanti hpos h0 hinf
  have hu_cont : ContinuousOn uStar (Icc 0 T) := fun t ht ↦ by
    rcases ht.2.eq_or_lt with heq | htT
    · rw [heq, continuousWithinAt_Icc_iff_Iic hT, ← insert_Iio, continuousWithinAt_insert_self,
        ContinuousWithinAt, hu_T]
      exact (hinv_props.2.2.comp hψ_lim).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : s < T) ↦ by
          simp [uStar, advertisingPsi_apply, ite_eq_left hs])
    · refine ((hinv_props.2.1.comp hψ_cont fun t ht ↦ (hp_lt t ht.2).2.2).congr
        (fun s hs ↦ by simp [uStar, ite_eq_left hs.2]) t ⟨ht.1, htT⟩).mono_of_mem_nhdsWithin ?_
      rw [show Ico 0 T = Icc 0 T ∩ Iio T from Set.ext fun x ↦ ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩,
        fun h ↦ ⟨h.1.1, h.2⟩⟩]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds htT)
  have hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ uStar t := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | htT
    · exact hu_T.ge
    · exact (hu_lt t ⟨ht.1, htT⟩).1.le
  have hmax_u (t : ℝ) (ht : t ∈ Icc 0 T) (u : ℝ) (hu : 0 ≤ u) :
      advertisingSalvageAdjoint T ϱ α δ π 0 t * μ u - Real.exp (-ϱ * t) * u ≤
        advertisingSalvageAdjoint T ϱ α δ π 0 t * μ (uStar t) -
          Real.exp (-ϱ * t) * uStar t := by
    rw [← hp_eq0]
    rcases ht.2.eq_or_lt with heq | htT
    · have hpT0 : p T = 0 := by simp [p]
      rw [heq, hpT0, hu_T]
      simp only [zero_mul, zero_sub, mul_zero, sub_zero, neg_nonpos]
      exact mul_nonneg (Real.exp_pos _).le hu
    · exact max_u_of_marginal_va hμc hμd hanti (hp_lt t htT).1 (hu_lt t ⟨ht.1, htT⟩).1
        (hu_lt t ⟨ht.1, htT⟩).2 hu
  have hx_eq : xStar = fun t ↦ Real.exp (-(α + δ) * t) * (x₀ + ∫ s in (0 : ℝ)..t,
      Real.exp ((α + δ) * s) * (δ * x₀ + μ (uStar s))) :=
    advertisingZeroScrapXStar_def T x₀ ϱ α δ π μ
  obtain ⟨hadm, hx_nn, hq_pc1, hq_trans, hq_pw, hmax, hloc, hglob⟩ :=
    volterraAdvertising_arrow_core hT hx₀.1 hϱ hα hδ hμc (fun v hv ↦ (hμ_bd v hv).1)
      hu_cont hu_nn hx_eq (hasDerivAt_const _ _) (fun _ _ ↦ by simp) hmax_u
  exact ⟨hadm, hx_nn, hu_cont, hu_T, hu_lt, hq_pc1, hq_trans, hq_pw, hmax, hloc, hglob⟩

private lemma salvage_pair_props_va {T x₀ ϱ α δ π γ θ : ℝ} {μ _S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : 0 ≤ x₀) (hϱ : 0 < ϱ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hπ : 0 < π)
    (hμ : IsAdvertisingEffectiveness μ γ) (hθ : 0 < θ) :
    let p := advertisingSalvageAdjoint T ϱ α δ π θ
    let u := advertisingSalvageU T ϱ α δ π θ μ
    let x := advertisingSalvageX T x₀ ϱ α δ π θ μ
    (∀ t ≤ T, min (π / (α + δ + ϱ)) θ ≤ p t * Real.exp (ϱ * t) ∧ 0 < p t) ∧
    ContinuousOn u (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, 0 < u t ∧ deriv μ (u t) = 1 / (p t * Real.exp (ϱ * t))) ∧
    0 < x T ∧ x T ≤ x₀ + T * (δ * x₀ + γ) := by
  intro p u x
  have hμc := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.2.1
  obtain ⟨hγ_pos, _, _, _, _, _, _⟩ := (isAdvertisingEffectiveness_iff μ γ).mp hμ
  obtain ⟨hdc, hanti, hpos, h0, hinf, _, hμ_bd⟩ := eff_spec_va hμ
  have hsum : 0 < α + δ + ϱ := by linarith
  have hpe_eq (t : ℝ) : p t * Real.exp (ϱ * t) =
      π / (α + δ + ϱ) * (1 - Real.exp ((α + δ + ϱ) * (t - T))) +
        θ * Real.exp ((α + δ + ϱ) * (t - T)) := by
    have h1 : Real.exp (-ϱ * T) * Real.exp ((α + δ) * (t - T)) * Real.exp (ϱ * t) =
        Real.exp ((α + δ + ϱ) * (t - T)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-ϱ * t) * Real.exp (ϱ * t) = 1 := by rw [← Real.exp_add]; simp
    simp only [p, advertisingSalvageAdjoint_apply]
    linear_combination (θ - π / (α + δ + ϱ)) * h1 + (π / (α + δ + ϱ)) * h2
  have hpe_lb (t : ℝ) (ht : t ≤ T) :
      min (π / (α + δ + ϱ)) θ ≤ p t * Real.exp (ϱ * t) ∧ 0 < p t := by
    have he1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hsum.le (sub_nonpos.mpr ht))
    have he0 : 0 < Real.exp ((α + δ + ϱ) * (t - T)) := Real.exp_pos _
    have hlb : min (π / (α + δ + ϱ)) θ ≤ p t * Real.exp (ϱ * t) := by
      rw [hpe_eq t]
      nlinarith [min_le_left (π / (α + δ + ϱ)) θ, min_le_right (π / (α + δ + ϱ)) θ]
    exact ⟨hlb,
      pos_of_mul_pos_left ((lt_min (div_pos hπ hsum) hθ).trans_le hlb) (Real.exp_pos _).le⟩
  have hr_pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < 1 / (p t * Real.exp (ϱ * t)) :=
    div_pos one_pos (mul_pos (hpe_lb t ht.2).2 (Real.exp_pos _))
  have hp_cont : Continuous p := by simp only [p, advertisingSalvageAdjoint_def]; fun_prop
  have hu_cont : ContinuousOn u (Icc 0 T) := by
    simp only [u, advertisingSalvageU_def]
    exact (invMargVa_props hdc hanti hpos h0 hinf).2.1.comp (continuousOn_const.div
      (hp_cont.continuousOn.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn)
      fun t (ht : t ∈ Icc 0 T) ↦ (mul_pos (hpe_lb t ht.2).2 (Real.exp_pos _)).ne') hr_pos
  have hu_eq (t : ℝ) (ht : t ∈ Icc 0 T) :
      0 < u t ∧ deriv μ (u t) = 1 / (p t * Real.exp (ϱ * t)) := by
    simp only [u, advertisingSalvageU_apply]
    exact ⟨(invMargVa_spec hdc hanti hpos h0 hinf (hr_pos t ht)).1,
      (invMargVa_spec hdc hanti hpos h0 hinf (hr_pos t ht)).2.1⟩
  have hb_cont : ContinuousOn (fun s ↦ δ * x₀ + μ (u s)) (Icc 0 T) :=
    continuousOn_const.add (hμc.comp hu_cont fun s hs ↦ (hu_eq s hs).1.le)
  have hpos_s (s : ℝ) (hs : s ∈ Icc 0 T) :
      0 < Real.exp ((α + δ) * s) * (δ * x₀ + μ (u s)) :=
    mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (mul_nonneg hδ hx₀)
      ((hμ_bd (u s) (hu_eq s hs).1.le).2.2 (hu_eq s hs).1))
  have hint_pos : 0 < ∫ s in (0 : ℝ)..T, Real.exp ((α + δ) * s) * (δ * x₀ + μ (u s)) :=
    intervalIntegral.integral_pos hT ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul hb_cont)
      (fun s hs ↦ (hpos_s s (Ioc_subset_Icc_self hs)).le)
      ⟨T / 2, ⟨by linarith, by linarith⟩, hpos_s (T / 2) ⟨by linarith, by linarith⟩⟩
  have hxT_pos : 0 < x T := by
    simp only [x, advertisingSalvageX_apply]
    exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hx₀ hint_pos)
  have hxT_ub : x T ≤ x₀ + T * (δ * x₀ + γ) := by
    have hmul_int : x T = Real.exp (-(α + δ) * T) * x₀ +
        ∫ s in (0 : ℝ)..T, Real.exp (-(α + δ) * (T - s)) * (δ * x₀ + μ (u s)) := by
      dsimp only [x, u]
      rw [advertisingSalvageX_apply, mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hint_le : ∫ s in (0 : ℝ)..T, Real.exp (-(α + δ) * (T - s)) * (δ * x₀ + μ (u s)) ≤
        ∫ _ in (0 : ℝ)..T, (δ * x₀ + γ) := by
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(α + δ) * (T - s))) (uIcc 0 T) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousOn
      refine intervalIntegral.integral_mono_on hT.le
        ((hexp_cont.mul (uIcc_of_le hT.le ▸ hb_cont)).intervalIntegrable)
        intervalIntegrable_const fun s hs ↦ ?_
      have hexp_le : Real.exp (-(α + δ) * (T - s)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith)) (sub_nonneg.mpr hs.2))
      have hbd_s : δ * x₀ + μ (u s) ≤ δ * x₀ + γ :=
        add_le_add_right (hμ_bd (u s) (hu_eq s hs).1.le).2.1.le (δ * x₀)
      have hnn_s : 0 ≤ δ * x₀ + μ (u s) :=
        add_nonneg (mul_nonneg hδ hx₀) (hμ_bd (u s) (hu_eq s hs).1.le).1
      calc Real.exp (-(α + δ) * (T - s)) * (δ * x₀ + μ (u s))
          ≤ 1 * (δ * x₀ + μ (u s)) := mul_le_mul_of_nonneg_right hexp_le hnn_s
        _ = δ * x₀ + μ (u s) := one_mul _
        _ ≤ δ * x₀ + γ := hbd_s
    have hconst : ∫ _ in (0 : ℝ)..T, (δ * x₀ + γ) = T * (δ * x₀ + γ) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hx0_le : Real.exp (-(α + δ) * T) * x₀ ≤ x₀ := by
      have hexp_le : Real.exp (-(α + δ) * T) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith)) hT.le)
      nlinarith
    linarith [hmul_int, hint_le, hconst, hx0_le]
  exact ⟨hpe_lb, hu_cont, hu_eq, hxT_pos, hxT_ub⟩

/-- Existence of a fixed point `θ = S'(x_θ(T))` for the Volterra salvage-value advertising model
(`5-7-Werbestrategien.tex:25, 68-73`) for all `T > 0`, `x₀ ∈ [0, 1]`, `ϱ > 0`, `α, δ ≥ 0`, `π > 0`.
-/
theorem volterraAdvertisingSalvage_exists_fixedPoint {T x₀ ϱ α δ π γ : ℝ} {μ S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hπ : 0 < π)
    (hμ : IsAdvertisingEffectiveness μ γ) (hS : IsAdvertisingSalvage S) :
    ∃ θ : ℝ, 0 < θ ∧ 0 < advertisingSalvageX T x₀ ϱ α δ π θ μ T ∧
      deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T) = θ := by
  have hμc := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.2.1
  obtain ⟨hdc, hanti, hpos, h0, hinf, _, _⟩ := eff_spec_va hμ
  rw [isAdvertisingSalvage_iff] at hS; obtain ⟨hSc, hSconv, _, hSpos⟩ := hS
  obtain ⟨_, hSanti⟩ := concaveOn_derivWithin_subgradient_va hSc hSconv
  let B : ℝ := x₀ + T * (δ * x₀ + γ)
  have hB : 0 ≤ B := by
    have hx₀0 := hx₀.1
    have hγ := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.1
    positivity
  let a : ℝ := derivWithin S (Ici 0) B
  let b : ℝ := derivWithin S (Ici 0) 0
  have ha : 0 < a := hSpos B hB
  have hab : a ≤ b := hSanti (by norm_num : (0 : ℝ) ∈ Ici 0) hB hB
  have hden_pos q (hq : q ∈ Icc a b ×ˢ Icc 0 T) :
      0 < advertisingSalvageAdjoint T ϱ α δ π q.1 q.2 * Real.exp (ϱ * q.2) :=
    (lt_min (div_pos hπ (by linarith)) (ha.trans_le hq.1.1)).trans_le
      ((salvage_pair_props_va (_S := S) hT hx₀.1 hϱ hα hδ hπ hμ
        (ha.trans_le hq.1.1)).1 q.2 hq.2.2).1
  have hu_joint : ContinuousOn (fun q : ℝ × ℝ ↦ advertisingSalvageU T ϱ α δ π q.1 μ q.2)
      (Icc a b ×ˢ Icc 0 T) := by
    simp only [advertisingSalvageU_def]
    exact (invMargVa_props hdc hanti hpos h0 hinf).2.1.comp
      (continuousOn_const.div (by simp_rw [advertisingSalvageAdjoint_apply]; fun_prop)
        fun q hq ↦ (hden_pos q hq).ne') fun q hq ↦ div_pos one_pos (hden_pos q hq)
  let g : ℝ × ℝ → ℝ := fun q ↦ Real.exp ((α + δ) * q.2) *
    (δ * x₀ + μ (advertisingSalvageU T ϱ α δ π q.1 μ q.2))
  have hg_cont : ContinuousOn g (Icc a b ×ˢ Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      (continuousOn_const.add (hμc.comp hu_joint fun q hq ↦ by
        rw [advertisingSalvageU_apply]
        exact (invMargVa_spec hdc hanti hpos h0 hinf (div_pos one_pos (hden_pos q hq))).1.le))
  let clθ (θ : ℝ) : ℝ := min (max θ a) b; let cls (s : ℝ) : ℝ := min (max s 0) T
  have hg₁ : Continuous (fun q : ℝ × ℝ ↦ g (clθ q.1, cls q.2)) := hg_cont.comp_continuous
    (((continuous_fst.max continuous_const).min continuous_const).prodMk
      ((continuous_snd.max continuous_const).min continuous_const)) fun q ↦
      ⟨⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩,
       ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩⟩
  have hi : Continuous fun θ ↦ ∫ s in (0 : ℝ)..T, g (clθ θ, cls s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ s ↦ g (clθ θ, cls s)) hg₁ 0 T
  have hx_cont : ContinuousOn (fun θ ↦ advertisingSalvageX T x₀ ϱ α δ π θ μ T) (Icc a b) :=
    ((continuousOn_const (c := Real.exp (-(α + δ) * T))).mul
      ((continuousOn_const (c := x₀)).add hi.continuousOn)).congr fun θ hθ ↦ by
      simp only [advertisingSalvageX_apply]; congr 2
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs
        simp [g, clθ, cls, max_eq_left hθ.1, min_eq_left hθ.2, max_eq_left hs.1, min_eq_left hs.2]
  have hmem θ (hθ : θ ∈ Icc a b) : advertisingSalvageX T x₀ ϱ α δ π θ μ T ∈ Ioc 0 B :=
    let pr := salvage_pair_props_va (_S := S) hT hx₀.1 hϱ hα hδ hπ hμ (ha.trans_le hθ.1)
    ⟨pr.2.2.2.1, pr.2.2.2.2⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc' hab (((hSc.continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl).comp hx_cont fun θ hθ ↦ (hmem θ hθ).1.le).sub continuousOn_id)
    ⟨sub_nonpos.mpr (hSanti (by norm_num : (0 : ℝ) ∈ Ici 0)
      (hmem b ⟨hab, le_rfl⟩).1.le (hmem b ⟨hab, le_rfl⟩).1.le),
     sub_nonneg.mpr (hSanti (hmem a ⟨le_rfl, hab⟩).1.le hB (hmem a ⟨le_rfl, hab⟩).2)⟩
  have hxT := hmem θ hθ_mem
  have hder : deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T) =
      derivWithin S (Ici 0) (advertisingSalvageX T x₀ ϱ α δ π θ μ T) :=
    ((hSc.contDiffAt (Ici_mem_nhds hxT.1)).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt
      |>.derivWithin (uniqueDiffOn_Ici 0 _ hxT.1.le) |>.symm
  exact ⟨θ, ha.trans_le hθ_mem.1, hxT.1, hder.trans (sub_eq_zero.mp hθ_eq)⟩

/-- **Salvage-value Volterra advertising optimality (`5-7-Werbestrategien.tex:14-74`)** for all
`T > 0`, `x₀ ∈ [0, 1]`, `ϱ > 0`, `α ≥ 0`, `δ ≥ 0`, `π > 0`, and fixed point
`θ = S'(x_θ(T)) > 0`. -/
theorem volterraAdvertisingSalvage_optimality {T x₀ ϱ α δ π γ θ : ℝ} {μ S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hπ : 0 < π)
    (hμ : IsAdvertisingEffectiveness μ γ) (hS : IsAdvertisingSalvage S)
    (hθ : 0 < θ) (hfp : deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T) = θ) :
    let P := volterraAdvertisingProblem T x₀ ϱ α δ π μ S
    let xStar := advertisingSalvageX T x₀ ϱ α δ π θ μ
    let uStar := advertisingSalvageU T ϱ α δ π θ μ
    let p := advertisingSalvageAdjoint T ϱ α δ π θ
    let q := volterraAdvertisingAdjoint T ϱ α δ π θ
    P.IsAdmissible xStar uStar ∧ (∀ t ∈ Icc 0 T, 0 ≤ xStar t) ∧ 0 < xStar T ∧
    ContinuousOn uStar (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, 0 < uStar t ∧ deriv μ (uStar t) = 1 / (p t * Real.exp (ϱ * t))) ∧
    (0 < uStar T ∧ deriv μ (uStar T) = 1 / deriv S (xStar T)) ∧
    TauCeti.IsPiecewiseC1On q 0 T ∧ q T = -gradient P.S (xStar T) ∧
    (∀ t ∈ Icc 0 T, pwDeriv q T t = -gradient
      (fun y ↦ volterraContinuousPontryagin P t y (uStar t) q) (xStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ u ∈ P.U, volterraContinuousPontryagin P t (xStar t) u q ≤
      volterraContinuousPontryagin P t (xStar t) (uStar t) q) ∧
    P.IsStrongLocalMin xStar uStar ∧ P.IsGlobalMin xStar uStar := by
  intro P xStar uStar p q
  have hμc := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.2.1
  obtain ⟨_, hanti, _, _, _, hμd, hμ_bd⟩ := eff_spec_va hμ
  rw [isAdvertisingSalvage_iff] at hS; obtain ⟨hSc, hSconv, _, _⟩ := hS
  obtain ⟨hpe_lb, hu_cont, hu_eq, hxT_pos, _⟩ :=
    salvage_pair_props_va (_S := S) hT hx₀.1 hϱ hα hδ hπ hμ hθ
  have huT := hu_eq T (right_mem_Icc.mpr hT.le)
  have hderT : deriv μ (uStar T) = 1 / deriv S (xStar T) := by
    rw [huT.2, hfp]
    have hpT_val : advertisingSalvageAdjoint T ϱ α δ π θ T = Real.exp (-ϱ * T) * θ := by simp
    rw [hpT_val, show Real.exp (-ϱ * T) * θ * Real.exp (ϱ * T) = θ by
      rw [mul_assoc, mul_comm θ, ← mul_assoc, ← Real.exp_add]; simp]
  have hS_c1_S : ContDiffAt ℝ 1 S (xStar T) := hSc.contDiffAt (Ici_mem_nhds hxT_pos)
  have hS_der : HasDerivAt S θ (xStar T) := hfp ▸ (hS_c1_S.differentiableAt one_ne_zero).hasDerivAt
  have hS_sub : ∀ z ∈ Ici 0, S z - S (xStar T) ≤ θ * (z - xStar T) := fun z hz ↦ by
    have hsub := (concaveOn_derivWithin_subgradient_va hSc hSconv).1 (xStar T) hxT_pos.le z hz
    rwa [hS_der.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ hxT_pos.le)] at hsub
  have hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ uStar t := fun t ht ↦ (hu_eq t ht).1.le
  have hmax_u (t : ℝ) (ht : t ∈ Icc 0 T) (u : ℝ) (hu : 0 ≤ u) :
      p t * μ u - Real.exp (-ϱ * t) * u ≤ p t * μ (uStar t) - Real.exp (-ϱ * t) * uStar t :=
    max_u_of_marginal_va hμc hμd hanti (hpe_lb t ht.2).2 (hu_eq t ht).1 (hu_eq t ht).2 hu
  have hx_eq : xStar = fun t ↦ Real.exp (-(α + δ) * t) * (x₀ + ∫ s in (0 : ℝ)..t,
      Real.exp ((α + δ) * s) * (δ * x₀ + μ (uStar s))) :=
    advertisingSalvageX_def T x₀ ϱ α δ π θ μ
  obtain ⟨hadm, hx_nn, hq_pc1, hq_trans, hq_pw, hmax, hloc, hglob⟩ :=
    volterraAdvertising_arrow_core hT hx₀.1 hϱ hα hδ hμc (fun v hv ↦ (hμ_bd v hv).1)
      hu_cont hu_nn hx_eq hS_der hS_sub hmax_u
  exact ⟨hadm, hx_nn, hxT_pos, hu_cont, hu_eq, ⟨huT.1, hderT⟩, hq_pc1, hq_trans, hq_pw,
    hmax, hloc, hglob⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`volterraAdvertisingZeroScrap_optimality`, `volterraAdvertisingSalvage_exists_fixedPoint`,
`volterraAdvertisingSalvage_optimality`, and `volterraAdvertising_l24_adjoint_sign_erratum` with
`T = 1`, `x₀ = 1 / 2`, `ϱ = 1`, `α = 1`, `δ = 1`, `π = 1`, `γ = 1`,
`μ(u) = u ^ (1 / 2) / (1 + u ^ (1 / 2))`, and `S(x) = log (1 + x)`. -/
theorem volterraAdvertising_nonvacuity :
    let μ : ℝ → ℝ := fun u ↦ 1 * (u ^ (1 / 2 : ℝ) / (1 + u ^ (1 / 2 : ℝ)))
    let S : ℝ → ℝ := fun x ↦ Real.log (1 + x)
    let P₀ := volterraAdvertisingProblem 1 (1 / 2) 1 1 1 1 μ (fun _ ↦ 0)
    let x₀Star := advertisingZeroScrapXStar 1 (1 / 2) 1 1 1 1 μ
    let u₀Star := advertisingZeroScrapUStar 1 1 1 1 1 μ
    let q₀ := volterraAdvertisingAdjoint 1 1 1 1 1 0
    IsAdvertisingEffectiveness μ 1 ∧ IsAdvertisingSalvage S ∧
    P₀.IsAdmissible x₀Star u₀Star ∧
    TauCeti.IsPiecewiseC1On q₀ 0 1 ∧
    P₀.IsStrongLocalMin x₀Star u₀Star ∧
    P₀.IsGlobalMin x₀Star u₀Star ∧
    (∃ θ : ℝ, 0 < θ ∧ 0 < advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ 1 ∧
      deriv S (advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ 1) = θ ∧
      let P := volterraAdvertisingProblem 1 (1 / 2) 1 1 1 1 μ S
      let xStar := advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ
      let uStar := advertisingSalvageU 1 1 1 1 1 θ μ
      let q := volterraAdvertisingAdjoint 1 1 1 1 1 θ
      P.IsAdmissible xStar uStar ∧
      TauCeti.IsPiecewiseC1On q 0 1 ∧
      q 1 = -gradient P.S (xStar 1) ∧
      P.IsStrongLocalMin xStar uStar ∧
      P.IsGlobalMin xStar uStar ∧
      deriv q 1 ≠ -(∫ τ in (1 : ℝ)..1, 1 * Real.exp (-1 * (τ - 1)) * deriv q τ) +
        1 * Real.exp (-1 * (1 - 1)) * q 1 + 1 * Real.exp (-1 * 1)) := by
  intro μ S P₀ x₀Star u₀Star q₀
  have hμ : IsAdvertisingEffectiveness μ 1 :=
    rpow_isAdvertisingEffectiveness (γ := 1) (σ := 1 / 2) one_pos (by norm_num) (by norm_num)
  have hS : IsAdvertisingSalvage S := log_one_add_isAdvertisingSalvage
  have hx₀ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hadm₀, _, _, _, _, hq₀_pc1, _, _, _, hloc₀, hglob₀⟩ :=
    volterraAdvertisingZeroScrap_optimality one_pos hx₀ one_pos zero_le_one zero_le_one one_pos hμ
  obtain ⟨θ, hθ, hxT, hfp⟩ :=
    volterraAdvertisingSalvage_exists_fixedPoint (S := S) one_pos hx₀ one_pos zero_le_one
      zero_le_one one_pos hμ hS
  obtain ⟨hadm, _, _, _, _, _, hq_pc1, hq_trans, _, _, hloc, hglob⟩ :=
    volterraAdvertisingSalvage_optimality one_pos hx₀ one_pos zero_le_one zero_le_one one_pos hμ
      hS hθ hfp
  have herr :=
    volterraAdvertising_l24_adjoint_sign_erratum (T := 1) (ϱ := 1) (α := 1) (δ := 1) (θ := θ)
      one_ne_zero
  exact ⟨hμ, hS, hadm₀, hq₀_pc1, hloc₀, hglob₀,
    ⟨θ, hθ, hxT, hfp, hadm, hq_pc1, hq_trans, hloc, hglob, herr⟩⟩

end Optimality

end Papers.arxiv_2503_07134

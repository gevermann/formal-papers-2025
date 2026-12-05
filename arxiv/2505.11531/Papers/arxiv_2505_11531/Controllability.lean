/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, Wei-Shih Du,
   "Control of semilinear differential equations with moving singularities", arXiv:2505.11531
   (v1), https://arxiv.org/abs/2505.11531v1, DOI: https://doi.org/10.3390/fractalfract9040198.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11531.Convergence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuity of the Control Functional, Controllability, Bisection Algorithm, and $L^q$ Extensions

This module formalizes Sections 2.2 and 3 of Precup, Stan, and Du (`arXiv:2505.11531v1`), proving
uniform small-tail bounds near the moving singularity `θ(λ_k)` under `(h3)` (Lemma 2.4),
integrability of `u_λ` on `[0, θ(λ))` and continuity of the control functional
`φ(λ) = ∫_0^{θ(λ)} u_λ(s) ds` on `(0, ∞)` (Theorem 2.5), existence of a control parameter `λ*`
between sub- and supersolutions (Theorem 2.6), convergence of the bisection algorithm (Theorem 3.1),
and the extension to `L^q` functionals under `(h3')` (Remark 3.1).

## Main declarations

* `Papers.arxiv_2505_11531.singularIntegral`: singular integral functional
  `ψ_λ(u) = ∫_0^{θ(λ)} u(s) ds` (eq. (1.2)), with improper-limit characterization
  `tendsto_intervalIntegral_singularIntegral`.
* `Papers.arxiv_2505_11531.controlFunctional`: control functional `φ(λ) = ψ_λ(u_λ)` (eq. (1.4)).
* `Papers.arxiv_2505_11531.exists_delta_abs_tail_integral_lt`: uniform tail integral bound near
  `θ(λ_k)` under `(h1)`–`(h3)` (Lemma 2.4).
* `Papers.arxiv_2505_11531.integrableOn_singularIVPSol`,
  `Papers.arxiv_2505_11531.continuousOn_controlFunctional`: well-definedness and continuity of
  `φ` on `(0, ∞)` (Theorem 2.5).
* `Papers.arxiv_2505_11531.exists_control_between`: controllability via lower and upper
  solutions (Theorem 2.6).
* `Papers.arxiv_2505_11531.bisectionStep`, `Papers.arxiv_2505_11531.bisectionSeq`,
  `Papers.arxiv_2505_11531.bisectionSeq_converges_to_control`: bisection algorithm and
  convergence to a control solution `λ*` (Section 3, Theorem 3.1).
* `Papers.arxiv_2505_11531.lpSingularIntegral`,
  `Papers.arxiv_2505_11531.lpControlFunctional`,
  `Papers.arxiv_2505_11531.continuousOn_lpControlFunctional`: `L^q` control functionals and
  continuity on `(0, ∞)` under `(h3')` (Remark 3.1).

## Source correspondence (`main.tex`)

* Functional `ψ_λ` (eq. (1.2)): `singularIntegral`,
  `tendsto_intervalIntegral_singularIntegral`.
* Control functional `φ` (eq. (1.4)): `controlFunctional`.
* Lemma 2.4: `exists_delta_abs_tail_integral_lt`.
* Theorem 2.5: `integrableOn_singularIVPSol`, `continuousOn_controlFunctional`.
* Theorem 2.6: `exists_control_between`.
* Section 3 Bisection Algorithm & Theorem 3.1: `bisectionStep`, `bisectionSeq`,
  `bisectionSeq_converges_to_control`.
* Remark 3.1: `lpSingularIntegral`, `lpControlFunctional`,
  `continuousOn_lpControlFunctional`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_11531

open Filter MeasureTheory Metric Set Topology

/-! ### Singular Integral Functional `ψ_λ` and Control Functional `φ` -/

/-- Singular integral functional `ψ_λ(u) = ∫_0^{θ(λ)} u(s) ds` over `[0, θ(λ))` (eq. (1.2)). -/
noncomputable def singularIntegral (θ : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ s in Ico 0 (θ lam), u s

theorem singularIntegral_def (θ : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    singularIntegral θ lam u = ∫ s in Ico 0 (θ lam), u s :=
  rfl

/-- Improper-limit characterization of `ψ_λ(u)` as `lim_{t → θ(λ)⁻} ∫_0^t u(s) ds` (eq. (1.2)). -/
theorem tendsto_intervalIntegral_singularIntegral {θ : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hθ : 0 < θ lam) (hu : IntegrableOn u (Ico 0 (θ lam))) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, u s) (𝓝[<] (θ lam)) (𝓝 (singularIntegral θ lam u)) := by
  have hseq : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 (θ lam)) → (∀ n, t n < θ lam) →
      Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t n), u s) atTop (𝓝 (singularIntegral θ lam u)) := by
    intro t ht_tendsto ht_lt
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht_tendsto).1 0 hθ)
    have hlim : Tendsto (fun n ↦ ∫ s in Ico 0 (θ lam), (Ico 0 (t n)).indicator u s)
        atTop (𝓝 (∫ s in Ico 0 (θ lam), u s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖u s‖)
        (Eventually.of_forall fun n ↦ hu.aestronglyMeasurable.indicator measurableSet_Ico)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _)
        hu.norm ?_
      rw [ae_restrict_iff' measurableSet_Ico]
      refine Eventually.of_forall fun s hs ↦ ?_
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp ht_tendsto).1 s hs.2)
      refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn ↦ ?_
      rw [indicator_of_mem (show s ∈ Ico 0 (t n) from ⟨hs.1, hM n hn⟩)]
    refine Filter.Tendsto.congr' ?_ hlim
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    dsimp only
    have ht0 : 0 ≤ t n := (hN n hn).le
    rw [setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (Ico_subset_Ico_right (ht_lt n).le),
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ t : ℝ, t < θ lam ∧ dist t (θ lam) < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (∫ s in (0 : ℝ)..t, u s) (singularIntegral θ lam u) := by
    intro n
    obtain ⟨t, ht_lt, ht_dist, ht_far⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨t, ht_lt, ht_dist, ht_far⟩
  choose t ht_lt ht_dist ht_far using hex
  have ht_tendsto : Tendsto t atTop (𝓝 (θ lam)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ (ht_dist n).trans ?_⟩
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn1]
    have hN' : 1 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have h1 : 1 < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hN'
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq t ht_tendsto ht_lt) ε hε
  exact not_lt_of_ge (ht_far N) (hN N le_rfl)

/-- Control functional `φ(λ) := ψ_λ(u_λ) = ∫_0^{θ(λ)} u_λ(s) ds` (eq. (1.4)). -/
noncomputable def controlFunctional (f : ℝ → ℝ → ℝ → ℝ) (θ u₀ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  singularIntegral θ lam (singularIVPSol f θ u₀ lam)

theorem controlFunctional_def (f : ℝ → ℝ → ℝ → ℝ) (θ u₀ : ℝ → ℝ) (lam : ℝ) :
    controlFunctional f θ u₀ lam = singularIntegral θ lam (singularIVPSol f θ u₀ lam) :=
  rfl

/-! ### Power-Singularity Grönwall and Tail Integrability Estimates under `(h3')` -/

section SingularityGrowthBounds

private lemma integral_inv_sub_eq_log {b t : ℝ} (ht0 : 0 ≤ t) (htb : t < b) :
    ∫ s in (0 : ℝ)..t, (b - s)⁻¹ = Real.log (b / (b - t)) := by
  have hb0 : 0 < b := lt_of_le_of_lt ht0 htb
  have hbt0 : 0 < b - t := sub_pos.mpr htb
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun x ↦ -Real.log (b - x)) ((b - s)⁻¹) s := by
    intro s hs
    rw [uIcc_of_le ht0] at hs
    have hbs : b - s ≠ 0 := ne_of_gt (by linarith [hs.2])
    have hd1 : HasDerivAt (fun x ↦ b - x) (-1) s := by
      have h := (hasDerivAt_const s b).sub (hasDerivAt_id s)
      rw [zero_sub] at h
      exact h
    have hd2 : HasDerivAt (fun x ↦ Real.log (b - x)) ((b - s)⁻¹ * (-1)) s :=
      (Real.hasDerivAt_log hbs).comp s hd1
    convert hd2.neg using 1
    ring
  have hint : IntervalIntegrable (fun s ↦ (b - s)⁻¹) volume 0 t := by
    have hc : ContinuousOn (fun s ↦ (b - s)⁻¹) (Icc 0 t) :=
      ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun s hs ↦
        ne_of_gt (by linarith [hs.2])
    exact hc.intervalIntegrable_of_Icc ht0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_zero,
    Real.log_div (ne_of_gt hb0) (ne_of_gt hbt0)]
  ring

private lemma abs_singularIVPSol_le_rpow_of_growth {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {q : ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hq : 0 < q) (hg : SingularityGrowthHyp f θ q) :
    ∃ a > q, ∃ C : ℝ → ℝ,
      (∀ ⦃lam⦄, 0 < lam → 0 ≤ C lam) ∧
      ContinuousOn C (Ioi 0) ∧
      ∀ ⦃lam⦄, 0 < lam → ∀ ⦃t⦄, t ∈ Ico 0 (θ lam) →
        |singularIVPSol f θ u₀ lam t| ≤
          (|u₀ lam| + θ lam * C lam + 1) * θ lam ^ (1 / a) * (θ lam - t) ^ (-(1 / a)) := by
  obtain ⟨a, haq, C, hC_nonneg, hC_cont, hC_bound⟩ := hg
  have ha_pos : 0 < a := lt_trans hq haq
  refine ⟨a, haq, C, hC_nonneg, hC_cont, fun lam hlam t ht ↦ ?_⟩
  have hθ : 0 < θ lam := hf.theta_pos hlam
  have hsub : Icc 0 t ⊆ Ico 0 (θ lam) := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hcont_u : ContinuousOn (singularIVPSol f θ u₀ lam) (Icc 0 t) :=
    (continuousOn_singularIVPSol hf hlam).mono hsub
  let c : ℝ := |u₀ lam| + θ lam * C lam + 1
  have hc_pos : 0 < c := by
    have := hC_nonneg hlam
    dsimp [c]
    positivity
  let v : ℝ → ℝ := fun s ↦ 1 / (a * (θ lam - s))
  have hv_cont : ContinuousOn v (Icc 0 t) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun s hs ↦ ne_of_gt (mul_pos ha_pos (by linarith [(hsub hs).2]))
  have hgron : ∀ r ∈ Icc 0 t,
      |singularIVPSol f θ u₀ lam r| ≤
        c + ∫ s in (0 : ℝ)..r, |singularIVPSol f θ u₀ lam s| * |v s| := by
    intro r hr
    have hr_θ : r ∈ Ico 0 (θ lam) := hsub hr
    have heq := singularIVPSol_integral_eq hf hlam hr_θ
    have hsub_r : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
    have hf_cont : ContinuousOn (fun s ↦ f s (singularIVPSol f θ u₀ lam s) lam) (Icc 0 r) :=
      hf.continuousOn_f.comp (continuousOn_id.prodMk ((hcont_u.mono hsub_r).prodMk
        continuousOn_const)) fun s hs ↦ ⟨hlam, hsub (hsub_r hs)⟩
    have hdiv_cont :
        ContinuousOn (fun s ↦ |singularIVPSol f θ u₀ lam s| / (a * (θ lam - s))) (Icc 0 r) :=
      (continuous_abs.comp_continuousOn (hcont_u.mono hsub_r)).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun s hs ↦ ne_of_gt (mul_pos ha_pos (by linarith [(hsub (hsub_r hs)).2]))
    have hrhs_cont :
        ContinuousOn (fun s ↦ |singularIVPSol f θ u₀ lam s| / (a * (θ lam - s)) + C lam)
          (Icc 0 r) :=
      hdiv_cont.add continuousOn_const
    have h1 : |singularIVPSol f θ u₀ lam r| ≤
        |u₀ lam| + ∫ s in (0 : ℝ)..r, |f s (singularIVPSol f θ u₀ lam s) lam| := by
      rw [heq]
      exact (abs_add_le _ _).trans
        (add_le_add le_rfl (intervalIntegral.abs_integral_le_integral_abs hr.1))
    have h2 : ∫ s in (0 : ℝ)..r, |f s (singularIVPSol f θ u₀ lam s) lam| ≤
        ∫ s in (0 : ℝ)..r, (|singularIVPSol f θ u₀ lam s| / (a * (θ lam - s)) + C lam) :=
      intervalIntegral.integral_mono_on hr.1
        ((continuous_abs.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hr.1)
        (hrhs_cont.intervalIntegrable_of_Icc hr.1)
        fun s hs ↦ hC_bound hlam (hsub (hsub_r hs)) (singularIVPSol f θ u₀ lam s)
    rw [intervalIntegral.integral_add
      (hdiv_cont.intervalIntegrable_of_Icc hr.1) intervalIntegrable_const] at h2
    have hC_int : ∫ s in (0 : ℝ)..r, C lam ≤ θ lam * C lam := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact mul_le_mul_of_nonneg_right (hsub hr).2.le (hC_nonneg hlam)
    have hv_eq : ∫ s in (0 : ℝ)..r, |singularIVPSol f θ u₀ lam s| / (a * (θ lam - s)) =
        ∫ s in (0 : ℝ)..r, |singularIVPSol f θ u₀ lam s| * |v s| := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      have hv_nn : 0 ≤ v s := by
        dsimp [v]
        exact one_div_nonneg.mpr (mul_nonneg ha_pos.le (by linarith [(hsub (hsub_r hs)).2]))
      rw [abs_of_nonneg hv_nn]
      dsimp [v]
      ring
    dsimp [c]
    linarith
  have hbound := gronwall_ineq_continuous hcont_u hv_cont hc_pos hgron t ⟨ht.1, le_rfl⟩
  have hint_v : ∫ s in (0 : ℝ)..t, |v s| = (1 / a) * Real.log (θ lam / (θ lam - t)) := by
    have hcongr : ∫ s in (0 : ℝ)..t, |v s| = ∫ s in (0 : ℝ)..t, (1 / a) * (θ lam - s)⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hv_nn : 0 ≤ v s := by
        dsimp [v]
        exact one_div_nonneg.mpr (mul_nonneg ha_pos.le (by linarith [(hsub hs).2]))
      rw [abs_of_nonneg hv_nn]
      dsimp [v]
      rw [one_div, mul_inv, one_div]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_sub_eq_log ht.1 ht.2]
  rw [hint_v, mul_comm (1 / a), Real.exp_mul, Real.exp_log (div_pos hθ (sub_pos.mpr ht.2)),
    Real.div_rpow hθ.le (sub_pos.mpr ht.2).le, div_eq_mul_inv,
    ← Real.rpow_neg (sub_pos.mpr ht.2).le] at hbound
  simpa only [mul_assoc] using hbound

private lemma integrableOn_rpow_sub_Ico {b δ α : ℝ} (hδ : 0 < δ) (hα1 : α < 1) :
    IntegrableOn (fun s ↦ (b - s) ^ (-α)) (Ico (b - δ) b) ∧
      ∫ s in Ico (b - δ) b, (b - s) ^ (-α) ≤ δ ^ (1 - α) / (1 - α) := by
  let g : ℝ → ℝ := fun s ↦ (b - s) ^ (-α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let u : ℕ → ℝ := fun n ↦ b - δ / ((n : ℝ) + 2)
  have hu_gt : ∀ n : ℕ, b - δ < u n := by
    intro n
    have hdiv : δ / ((n : ℝ) + 2) < δ := div_lt_self hδ (by linarith)
    dsimp [u]
    linarith
  have hu_lt : ∀ n : ℕ, u n < b := by
    intro n
    have : 0 < δ / ((n : ℝ) + 2) := by positivity
    dsimp [u]
    linarith
  have hu_tendsto : Tendsto u atTop (𝓝 b) := by
    have hdiv : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.sub hdiv
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc (b - δ) b)) := by
    have hc : ContinuousOn g (Ioo (b - δ) b) := by
      refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_
      exact Or.inl (ne_of_gt (sub_pos.mpr hs.2))
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hc.aestronglyMeasurable measurableSet_Ioo
  have hbound_int : ∀ n : ℕ, ∫ s in (b - δ)..(u n), ‖g s‖ ≤ δ ^ (1 - α) / (1 - α) := by
    intro n
    have hle : b - δ ≤ u n := (hu_gt n).le
    have hcongr : ∫ s in (b - δ)..(u n), ‖g s‖ = ∫ s in (b - δ)..(u n), (b - s) ^ (-α) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hle] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2, hu_lt n]) _)]
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc (b - δ) (u n),
        HasDerivAt (fun x ↦ -((b - x) ^ (1 - α) / (1 - α))) ((b - s) ^ (-α)) s := by
      intro s hs
      rw [uIcc_of_le hle] at hs
      have hbs : 0 < b - s := by linarith [hs.2, hu_lt n]
      have hd1 : HasDerivAt (fun x ↦ b - x) (-1) s := by
        have h := (hasDerivAt_const s b).sub (hasDerivAt_id s)
        rw [zero_sub] at h
        exact h
      have hd2 : HasDerivAt (fun x ↦ (b - x) ^ (1 - α))
          ((1 - α) * (b - s) ^ (1 - α - 1) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hbs))).comp s hd1
      have hd3 := (hd2.div_const (1 - α)).neg
      convert hd3 using 1
      have hexp : 1 - α - 1 = -α := by ring
      rw [hexp]
      field_simp [ne_of_gt h1α]
    have hint : IntervalIntegrable (fun s ↦ (b - s) ^ (-α)) volume (b - δ) (u n) := by
      have hc : ContinuousOn (fun s ↦ (b - s) ^ (-α)) (Icc (b - δ) (u n)) :=
        ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
          Or.inl (ne_of_gt (by linarith [hs.2, hu_lt n]))
      exact hc.intervalIntegrable_of_Icc hle
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsub1 : b - (b - δ) = δ := by ring
    rw [hsub1]
    have hnn : 0 ≤ (b - u n) ^ (1 - α) / (1 - α) :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr (hu_lt n)).le _) h1α.le
    linarith
  have hint_Ioc : IntegrableOn g (Ioc (b - δ) b) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := δ ^ (1 - α) / (1 - α))
      (a := fun _ ↦ b - δ) (b := u) (a₀ := b - δ) (b₀ := b)
      (fun n ↦ by
        have hc : ContinuousOn g (Icc (b - δ) (u n)) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
            Or.inl (ne_of_gt (by linarith [hs.2, hu_lt n]))
        exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_const_nhds hu_tendsto
      (Eventually.of_forall fun n ↦ by
        rw [← intervalIntegral.integral_of_le (hu_gt n).le]
        exact hbound_int n)
  have hint_Ico : IntegrableOn g (Ico (b - δ) b) :=
    hint_Ioc.congr_set_ae Ico_ae_eq_Ioc
  refine ⟨hint_Ico, ?_⟩
  rw [integral_Ico_eq_integral_Ioc]
  have hlim_ind :
      Tendsto (fun n ↦ ∫ s in Ioc (b - δ) b, (Ioc (b - δ) (u n)).indicator g s)
        atTop (𝓝 (∫ s in Ioc (b - δ) b, g s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
      (Eventually.of_forall fun n ↦ hint_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _)
      hint_Ioc.norm ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with s hsb hs
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_order.mp hu_tendsto).1 s (lt_of_le_of_ne hs.2 hsb))
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn ↦ ?_
    rw [indicator_of_mem (show s ∈ Ioc (b - δ) (u n) from ⟨hs.1, (hM n hn).le⟩)]
  have hlim_int :
      Tendsto (fun n ↦ ∫ s in (b - δ)..(u n), g s) atTop (𝓝 (∫ s in Ioc (b - δ) b, g s)) := by
    refine hlim_ind.congr fun n ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (hu_lt n).le),
      ← intervalIntegral.integral_of_le (hu_gt n).le]
  refine le_of_tendsto hlim_int (Eventually.of_forall fun n ↦ ?_)
  have hnn : ∀ s ∈ uIcc (b - δ) (u n), 0 ≤ g s := by
    intro s hs
    rw [uIcc_of_le (hu_gt n).le] at hs
    exact Real.rpow_nonneg (by linarith [hs.2, hu_lt n]) _
  calc ∫ s in (b - δ)..(u n), g s
      = ∫ s in (b - δ)..(u n), ‖g s‖ := intervalIntegral.integral_congr fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn s hs)]
    _ ≤ δ ^ (1 - α) / (1 - α) := hbound_int n

private lemma rpow_tail_bound_of_growth {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {q : ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hq : 1 ≤ q) (hg : SingularityGrowthHyp f θ q) :
    ∃ a > q, ∃ C : ℝ → ℝ,
      (∀ ⦃lam⦄, 0 < lam → 0 ≤ C lam) ∧
      ContinuousOn C (Ioi 0) ∧
      ∀ ⦃lam δ⦄, 0 < lam → 0 < δ → δ ≤ θ lam →
        IntegrableOn (fun s ↦ |singularIVPSol f θ u₀ lam s| ^ q) (Ico (θ lam - δ) (θ lam)) ∧
        ∫ s in Ico (θ lam - δ) (θ lam), |singularIVPSol f θ u₀ lam s| ^ q ≤
          ((|u₀ lam| + θ lam * C lam + 1) * θ lam ^ (1 / a)) ^ q *
            (a / (a - q)) * δ ^ ((a - q) / a) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨a, haq, C, hC_nn, hC_cont, hpt⟩ := abs_singularIVPSol_le_rpow_of_growth hf hq0 hg
  have ha0 : 0 < a := lt_trans hq0 haq
  refine ⟨a, haq, C, hC_nn, hC_cont, fun lam δ hlam hδ _ ↦ ?_⟩
  let K : ℝ := (|u₀ lam| + θ lam * C lam + 1) * θ lam ^ (1 / a)
  have hK_nn : 0 ≤ K := by
    have := hC_nn hlam
    have := hf.theta_pos hlam
    dsimp [K]
    positivity
  have hα1 : q / a < 1 := (div_lt_one ha0).mpr haq
  obtain ⟨hint_base, hval_base⟩ := integrableOn_rpow_sub_Ico (b := θ lam) hδ hα1
  have hdom : IntegrableOn (fun s ↦ K ^ q * (θ lam - s) ^ (-(q / a))) (Ico (θ lam - δ) (θ lam)) :=
    hint_base.const_mul (K ^ q)
  have hmeas : AEStronglyMeasurable (fun s ↦ |singularIVPSol f θ u₀ lam s| ^ q)
      (volume.restrict (Ico (θ lam - δ) (θ lam))) := by
    have hsub : Ico (θ lam - δ) (θ lam) ⊆ Ico 0 (θ lam) := Ico_subset_Ico_left (by linarith)
    have hc : ContinuousOn (fun s ↦ |singularIVPSol f θ u₀ lam s| ^ q) (Ico (θ lam - δ) (θ lam)) :=
      ((continuous_abs.comp_continuousOn
        ((continuousOn_singularIVPSol hf hlam).mono hsub)).rpow_const fun _ _ ↦ Or.inr hq0.le)
    exact hc.aestronglyMeasurable measurableSet_Ico
  have hae : ∀ᵐ s ∂volume.restrict (Ico (θ lam - δ) (θ lam)),
      ‖|singularIVPSol f θ u₀ lam s| ^ q‖ ≤ K ^ q * (θ lam - s) ^ (-(q / a)) := by
    rw [ae_restrict_iff' measurableSet_Ico]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_θ : s ∈ Ico 0 (θ lam) := ⟨by linarith [hs.1], hs.2⟩
    have h1 := hpt hlam hs_θ
    have h2 : |singularIVPSol f θ u₀ lam s| ^ q ≤ (K * (θ lam - s) ^ (-(1 / a))) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hq0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine h2.trans_eq ?_
    rw [Real.mul_rpow hK_nn (Real.rpow_nonneg (sub_pos.mpr hs.2).le _),
      ← Real.rpow_mul (sub_pos.mpr hs.2).le]
    congr 2
    ring
  have hint_u :
      IntegrableOn (fun s ↦ |singularIVPSol f θ u₀ lam s| ^ q) (Ico (θ lam - δ) (θ lam)) :=
    hdom.mono' hmeas hae
  refine ⟨hint_u, ?_⟩
  have hmono_int : ∫ s in Ico (θ lam - δ) (θ lam), |singularIVPSol f θ u₀ lam s| ^ q ≤
      ∫ s in Ico (θ lam - δ) (θ lam), K ^ q * (θ lam - s) ^ (-(q / a)) := by
    refine setIntegral_mono_on hint_u hdom measurableSet_Ico fun s hs ↦ ?_
    have hs_θ : s ∈ Ico 0 (θ lam) := ⟨by linarith [hs.1], hs.2⟩
    have h1 := hpt hlam hs_θ
    have h2 : |singularIVPSol f θ u₀ lam s| ^ q ≤ (K * (θ lam - s) ^ (-(1 / a))) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hq0.le
    rw [Real.mul_rpow hK_nn (Real.rpow_nonneg (sub_pos.mpr hs.2).le _),
      ← Real.rpow_mul (sub_pos.mpr hs.2).le] at h2
    convert h2 using 3
    ring
  rw [integral_const_mul] at hmono_int
  have h1α_eq : 1 - q / a = (a - q) / a := by field_simp [ne_of_gt ha0]
  have hdiv_eq : δ ^ (1 - q / a) / (1 - q / a) = (a / (a - q)) * δ ^ ((a - q) / a) := by
    rw [h1α_eq]
    field_simp [ne_of_gt ha0, ne_of_gt (sub_pos.mpr haq)]
  calc ∫ s in Ico (θ lam - δ) (θ lam), |singularIVPSol f θ u₀ lam s| ^ q
      ≤ K ^ q * ∫ s in Ico (θ lam - δ) (θ lam), (θ lam - s) ^ (-(q / a)) := hmono_int
    _ ≤ K ^ q * (δ ^ (1 - q / a) / (1 - q / a)) :=
        mul_le_mul_of_nonneg_left hval_base (Real.rpow_nonneg hK_nn _)
    _ = K ^ q * (a / (a - q)) * δ ^ ((a - q) / a) := by rw [hdiv_eq]; ring

private lemma continuousOn_of_seq_tendsto_realSet {S : Set ℝ} {g : ℝ → ℝ}
    (h : ∀ (lamSeq : ℕ → S) (lamStar : S), Tendsto lamSeq atTop (𝓝 lamStar) →
      Tendsto (fun k ↦ g (lamSeq k : ℝ)) atTop (𝓝 (g (lamStar : ℝ)))) :
    ContinuousOn g S := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro lamSeq lamStar hlam_tendsto
  exact h lamSeq lamStar hlam_tendsto

end SingularityGrowthBounds

/-! ### Section 2.2: Lemma 2.4, Theorem 2.5, and Theorem 2.6 -/

/-- **Lemma 2.4**: under `(h1)`–`(h3)`, for any sequence `(λ_k)` of positive real
numbers converging to `λ* > 0` and every `ε > 0`, there exist `δ > 0` and `k₀ ∈ ℕ` such that for
all `k ≥ k₀`, `δ < θ(λ_k)` and `|∫_{θ(λ_k) - δ}^{θ(λ_k)} u_{λ_k}(s) ds| < ε`. -/
theorem exists_delta_abs_tail_integral_lt {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hh3 : SubcriticalSingularityHyp f θ)
    {lam : ℕ → ℝ} {lamStar ε : ℝ} (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_tendsto : Tendsto lam atTop (𝓝 lamStar)) (hlamStar : 0 < lamStar) (hε : 0 < ε) :
    ∃ δ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      δ < θ (lam k) ∧
      |∫ s in Ico (θ (lam k) - δ) (θ (lam k)), singularIVPSol f θ u₀ (lam k) s| < ε := by
  obtain ⟨a, ha1, C, hC_nn, hC_cont, htail⟩ := rpow_tail_bound_of_growth hf le_rfl hh3
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have hθ_star : 0 < θ lamStar := hf.theta_pos hlamStar
  have hθ_tendsto : Tendsto (fun k ↦ θ (lam k)) atTop (𝓝 (θ lamStar)) :=
    (hf.continuousOn_theta.continuousAt (Ioi_mem_nhds hlamStar)).tendsto.comp hlam_tendsto
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).1 (θ lamStar / 2) (half_lt_self hθ_star))
  let lamShift : ℕ → ℝ := fun n ↦ lam (k₀ + n)
  have hlamShift_tendsto : Tendsto lamShift atTop (𝓝 lamStar) :=
    hlam_tendsto.comp ((tendsto_add_atTop_nat k₀).congr fun n ↦ Nat.add_comm n k₀)
  let K_lam : Set ℝ := insert lamStar (range lamShift)
  have hK_compact : IsCompact K_lam := hlamShift_tendsto.isCompact_insert_range
  have hK_pos : ∀ l ∈ K_lam, 0 < l := by
    rintro l (rfl | ⟨n, rfl⟩)
    · exact hlamStar
    · exact hlam_pos (k₀ + n)
  let Φ : ℝ → ℝ := fun l ↦ (|u₀ l| + θ l * C l + 1) * θ l ^ (1 / a) * (a / (a - 1))
  have hΦ_cont : ContinuousOn Φ K_lam := by
    refine (((continuous_abs.comp_continuousOn (hf.continuousOn_u₀.mono hK_pos)).add
      ((hf.continuousOn_theta.mono hK_pos).mul (hC_cont.mono hK_pos))).add continuousOn_const).mul
      ((hf.continuousOn_theta.mono hK_pos).rpow_const fun l hl ↦
        Or.inl (ne_of_gt (hf.theta_pos (hK_pos l hl)))) |>.mul continuousOn_const
  obtain ⟨B₀, hB₀⟩ := hK_compact.exists_bound_of_continuousOn hΦ_cont
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let exp_a : ℝ := (a - 1) / a
  have hexp_pos : 0 < exp_a := div_pos (sub_pos.mpr ha1) ha0
  let δ : ℝ := min (θ lamStar / 4) ((ε / (2 * B)) ^ (1 / exp_a))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < θ lamStar / 4 := by positivity
    have h2 : 0 < (ε / (2 * B)) ^ (1 / exp_a) := Real.rpow_pos_of_pos (by positivity) _
    exact lt_min h1 h2
  refine ⟨δ, hδ_pos, k₀, fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hθ_ge : θ lamStar / 2 < θ (lam (k₀ + n)) := hk₀ (k₀ + n) hk
  have hδ_lt : δ < θ (lam (k₀ + n)) := by
    have : δ ≤ θ lamStar / 4 := min_le_left _ _
    linarith
  refine ⟨hδ_lt, ?_⟩
  obtain ⟨hint_k, hval_k⟩ := htail (hlam_pos (k₀ + n)) hδ_pos hδ_lt.le
  simp only [Real.rpow_one] at hval_k
  have hΦ_le : Φ (lam (k₀ + n)) ≤ B := by
    have hnn : 0 ≤ Φ (lam (k₀ + n)) := by
      have := hC_nn (hlam_pos (k₀ + n))
      have := hf.theta_pos (hlam_pos (k₀ + n))
      dsimp [Φ]
      positivity
    have h1 : |Φ (lam (k₀ + n))| ≤ B₀ :=
      by simpa [Real.norm_eq_abs] using hB₀ (lam (k₀ + n)) (Or.inr ⟨n, rfl⟩)
    rw [abs_of_nonneg hnn] at h1
    exact h1.trans (le_max_left _ _)
  have hδ_pow : δ ^ exp_a ≤ ε / (2 * B) := by
    have hle : δ ≤ (ε / (2 * B)) ^ (1 / exp_a) := min_le_right _ _
    calc δ ^ exp_a ≤ ((ε / (2 * B)) ^ (1 / exp_a)) ^ exp_a :=
          Real.rpow_le_rpow hδ_pos.le hle hexp_pos.le
      _ = ε / (2 * B) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hexp_pos),
            Real.rpow_one]
  have habs_int : |∫ s in Ico (θ (lam (k₀ + n)) - δ) (θ (lam (k₀ + n))),
      singularIVPSol f θ u₀ (lam (k₀ + n)) s| ≤
      ∫ s in Ico (θ (lam (k₀ + n)) - δ) (θ (lam (k₀ + n))),
        |singularIVPSol f θ u₀ (lam (k₀ + n)) s| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := singularIVPSol f θ u₀ (lam (k₀ + n)))
        (μ := volume.restrict (Ico (θ (lam (k₀ + n)) - δ) (θ (lam (k₀ + n)))))
  calc |∫ s in Ico (θ (lam (k₀ + n)) - δ) (θ (lam (k₀ + n))),
          singularIVPSol f θ u₀ (lam (k₀ + n)) s|
      ≤ Φ (lam (k₀ + n)) * δ ^ exp_a := hval_k.trans' habs_int
    _ ≤ B * (ε / (2 * B)) :=
        mul_le_mul hΦ_le hδ_pow (Real.rpow_nonneg hδ_pos.le _) hB_pos.le
    _ = ε / 2 := by field_simp [ne_of_gt hB_pos]
    _ < ε := half_lt_self hε

/-- **Theorem 2.5 (part 1)**: under `(h1)`–`(h3)`, for every `λ > 0`, `u_λ` is
integrable on `[0, θ(λ))` (so `φ(λ) = ψ_λ(u_λ)` is well-defined and finite). -/
theorem integrableOn_singularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hh3 : SubcriticalSingularityHyp f θ)
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (singularIVPSol f θ u₀ lam) (Ico 0 (θ lam)) := by
  obtain ⟨_, _, _, _, _, htail⟩ := rpow_tail_bound_of_growth hf le_rfl hh3
  have hθ : 0 < θ lam := hf.theta_pos hlam
  obtain ⟨hint_abs, _⟩ := htail hlam hθ le_rfl
  simp only [sub_self, Real.rpow_one] at hint_abs
  have hmeas : AEStronglyMeasurable (singularIVPSol f θ u₀ lam) (volume.restrict (Ico 0 (θ lam))) :=
    (continuousOn_singularIVPSol hf hlam).aestronglyMeasurable measurableSet_Ico
  exact hint_abs.mono' hmeas (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs])

/-- **Theorem 2.5 (part 2)**: under `(h1)`–`(h3)`, the control functional
`φ : (0, ∞) → ℝ`, `φ(λ) = ∫_0^{θ(λ)} u_λ(s) ds`, is continuous on `(0, ∞)`. -/
theorem continuousOn_controlFunctional {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hh3 : SubcriticalSingularityHyp f θ) :
    ContinuousOn (controlFunctional f θ u₀) (Ioi 0) := by
  refine continuousOn_of_seq_tendsto_realSet fun lamSeq lamStar hlam_tendsto ↦ ?_
  let lam : ℕ → ℝ := fun k ↦ (lamSeq k : ℝ)
  have hlam_val_tendsto : Tendsto lam atTop (𝓝 (lamStar : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlam_tendsto
  have hlamStar_pos : 0 < (lamStar : ℝ) := lamStar.2
  have hθ_star_pos : 0 < θ (lamStar : ℝ) := hf.theta_pos hlamStar_pos
  have hint_star : IntegrableOn (singularIVPSol f θ u₀ (lamStar : ℝ)) (Ico 0 (θ (lamStar : ℝ))) :=
    integrableOn_singularIVPSol hf hh3 hlamStar_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_star_tendsto :
      Tendsto (fun δ ↦ ∫ s in Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ)),
          singularIVPSol f θ u₀ (lamStar : ℝ) s) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun δ ↦ ∫ s in Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ)),
          singularIVPSol f θ u₀ (lamStar : ℝ) s) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ ↦ controlFunctional f θ u₀ (lamStar : ℝ) -
          ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ), singularIVPSol f θ u₀ (lamStar : ℝ) s) := by
      filter_upwards [Ioo_mem_nhdsGT hθ_star_pos] with δ hδ
      have hsplit : Ico 0 (θ (lamStar : ℝ) - δ) ∪ Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ)) =
          Ico 0 (θ (lamStar : ℝ)) :=
        Ico_union_Ico_eq_Ico (by linarith [hδ.2]) (by linarith [hδ.1])
      have hdisj : Disjoint (Ico 0 (θ (lamStar : ℝ) - δ))
          (Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ))) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
      have hint_eq := setIntegral_union hdisj measurableSet_Ico
        (hint_star.mono_set (by rw [← hsplit]; exact subset_union_left))
        (hint_star.mono_set (by rw [← hsplit]; exact subset_union_right))
      have hleft :
          ∫ s in Ico 0 (θ (lamStar : ℝ) - δ), singularIVPSol f θ u₀ (lamStar : ℝ) s =
          ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ), singularIVPSol f θ u₀ (lamStar : ℝ) s := by
        rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hδ.2])]
      rw [hsplit, hleft] at hint_eq
      rw [controlFunctional_def, singularIntegral_def]
      linarith
    refine Tendsto.congr' heq.symm ?_
    have hcomp : Tendsto (fun δ ↦ θ (lamStar : ℝ) - δ) (𝓝[>] 0) (𝓝[<] (θ (lamStar : ℝ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun δ : ℝ ↦ θ (lamStar : ℝ) - δ) (𝓝[>] 0)
            (𝓝 (θ (lamStar : ℝ) - 0)) :=
          (tendsto_const_nhds (x := θ (lamStar : ℝ))).sub
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        rwa [sub_zero] at h1
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        simp only [mem_Iio]
        linarith
    have hlim := (tendsto_intervalIntegral_singularIntegral hθ_star_pos hint_star).comp hcomp
    simpa [controlFunctional_def] using
      (tendsto_const_nhds (x := controlFunctional f θ u₀ (lamStar : ℝ))).sub hlim
  obtain ⟨r, hr, hr_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp htail_star_tendsto (ε / 3) (by positivity)
  have hθ_tendsto : Tendsto (fun k ↦ θ (lam k)) atTop (𝓝 (θ (lamStar : ℝ))) :=
    (hf.continuousOn_theta.continuousAt (Ioi_mem_nhds hlamStar_pos)).tendsto.comp hlam_val_tendsto
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).1 (θ (lamStar : ℝ) / 2) (half_lt_self hθ_star_pos))
  obtain ⟨a, ha1, C, hC_nn, hC_cont, htail_q1⟩ := rpow_tail_bound_of_growth hf le_rfl hh3
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  let K_lam : Set ℝ := insert (lamStar : ℝ) (range fun n ↦ lam (k₁ + n))
  have hK_compact : IsCompact K_lam :=
    (hlam_val_tendsto.comp
      ((tendsto_add_atTop_nat k₁).congr fun n ↦ Nat.add_comm n k₁)).isCompact_insert_range
  have hK_pos : ∀ l ∈ K_lam, 0 < l := by
    rintro l (rfl | ⟨n, rfl⟩)
    · exact hlamStar_pos
    · exact (lamSeq (k₁ + n)).2
  let Φ : ℝ → ℝ := fun l ↦ (|u₀ l| + θ l * C l + 1) * θ l ^ (1 / a) * (a / (a - 1))
  have hΦ_cont : ContinuousOn Φ K_lam :=
    (((continuous_abs.comp_continuousOn (hf.continuousOn_u₀.mono hK_pos)).add
      ((hf.continuousOn_theta.mono hK_pos).mul (hC_cont.mono hK_pos))).add continuousOn_const).mul
      ((hf.continuousOn_theta.mono hK_pos).rpow_const fun l hl ↦
        Or.inl (ne_of_gt (hf.theta_pos (hK_pos l hl)))) |>.mul continuousOn_const
  obtain ⟨B₀, hB₀⟩ := hK_compact.exists_bound_of_continuousOn hΦ_cont
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let exp_a : ℝ := (a - 1) / a
  have hexp_pos : 0 < exp_a := div_pos (sub_pos.mpr ha1) ha0
  let δ₀ : ℝ := min (min (r / 2) (θ (lamStar : ℝ) / 4)) ((ε / (3 * B)) ^ (1 / exp_a))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min (half_pos hr) (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  have hcut₀_cont := continuousOn_cutoffIntegral hf (half_pos hδ₀_pos)
  have hstar_cut₀ : (lamStar : ℝ) ∈ cutoffDomain θ (δ₀ / 2) := by
    have : δ₀ ≤ θ (lamStar : ℝ) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨hlamStar_pos, by linarith⟩
  have hk_cut₀ : ∀ k ≥ k₁, lam k ∈ cutoffDomain θ (δ₀ / 2) := fun k hk ↦
    ⟨(lamSeq k).2, by
      have := hk₁ k hk
      have : δ₀ ≤ θ (lamStar : ℝ) / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith⟩
  have hcut₀_tendsto : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..(θ (lam k) - δ₀ / 2),
      singularIVPSol f θ u₀ (lam k) s) atTop
      (𝓝 (∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), singularIVPSol f θ u₀ (lamStar : ℝ) s)) := by
    have hwithin : Tendsto (fun n ↦ lam (k₁ + n)) atTop
        (𝓝[cutoffDomain θ (δ₀ / 2)] (lamStar : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlam_val_tendsto.comp ((tendsto_add_atTop_nat k₁).congr fun n ↦ Nat.add_comm n k₁))
        (Eventually.of_forall fun n ↦ hk_cut₀ (k₁ + n) (Nat.le_add_right k₁ n))
    have hshift := (hcut₀_cont (lamStar : ℝ) hstar_cut₀).tendsto.comp hwithin
    exact (tendsto_add_atTop_iff_nat k₁
      (f := fun k ↦ ∫ s in (0 : ℝ)..(θ (lam k) - δ₀ / 2), singularIVPSol f θ u₀ (lam k) s)).mp
      (hshift.congr fun n ↦ by simp only [Function.comp_apply, Nat.add_comm])
  obtain ⟨k₃, hk₃⟩ := Metric.tendsto_atTop.mp hcut₀_tendsto (ε / 3) (by positivity)
  refine ⟨max k₁ k₃, fun k hk ↦ ?_⟩
  have hk_1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk_3 : k₃ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk_1
  have hint_k := integrableOn_singularIVPSol hf hh3 (lamSeq (k₁ + n)).2
  have hθk_ge : θ (lamStar : ℝ) / 2 < θ (lam (k₁ + n)) := hk₁ (k₁ + n) hk_1
  have hδ₀_le_star4 : δ₀ ≤ θ (lamStar : ℝ) / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀2_lt_k : δ₀ / 2 < θ (lam (k₁ + n)) := by linarith
  have hδ₀2_lt_star : δ₀ / 2 < θ (lamStar : ℝ) := by linarith
  have hdecomp_k : controlFunctional f θ u₀ (lam (k₁ + n)) =
      (∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), singularIVPSol f θ u₀ (lam (k₁ + n)) s) +
        ∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
          singularIVPSol f θ u₀ (lam (k₁ + n)) s := by
    have hsplit : Ico 0 (θ (lam (k₁ + n)) - δ₀ / 2) ∪
        Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))) = Ico 0 (θ (lam (k₁ + n))) :=
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    have hdisj : Disjoint (Ico 0 (θ (lam (k₁ + n)) - δ₀ / 2))
        (Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n)))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have h1 := setIntegral_union hdisj measurableSet_Ico
      (hint_k.mono_set (by rw [← hsplit]; exact subset_union_left))
      (hint_k.mono_set (by rw [← hsplit]; exact subset_union_right))
    have hleft :
        (∫ s in Ico 0 (θ (lam (k₁ + n)) - δ₀ / 2), singularIVPSol f θ u₀ (lam (k₁ + n)) s) =
        ∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), singularIVPSol f θ u₀ (lam (k₁ + n)) s := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [controlFunctional_def, singularIntegral_def, ← hsplit, h1, hleft]
  have hdecomp_star : controlFunctional f θ u₀ (lamStar : ℝ) =
      (∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), singularIVPSol f θ u₀ (lamStar : ℝ) s) +
        ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
          singularIVPSol f θ u₀ (lamStar : ℝ) s := by
    have hsplit : Ico 0 (θ (lamStar : ℝ) - δ₀ / 2) ∪
        Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)) = Ico 0 (θ (lamStar : ℝ)) :=
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    have hdisj : Disjoint (Ico 0 (θ (lamStar : ℝ) - δ₀ / 2))
        (Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have h1 := setIntegral_union hdisj measurableSet_Ico
      (hint_star.mono_set (by rw [← hsplit]; exact subset_union_left))
      (hint_star.mono_set (by rw [← hsplit]; exact subset_union_right))
    have hleft :
        (∫ s in Ico 0 (θ (lamStar : ℝ) - δ₀ / 2), singularIVPSol f θ u₀ (lamStar : ℝ) s) =
        ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), singularIVPSol f θ u₀ (lamStar : ℝ) s := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [controlFunctional_def, singularIntegral_def, ← hsplit, h1, hleft]
  have htail_k_lt : |∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
      singularIVPSol f θ u₀ (lam (k₁ + n)) s| < ε / 3 := by
    obtain ⟨_, hval_k⟩ := htail_q1 (lamSeq (k₁ + n)).2 (half_pos hδ₀_pos) hδ₀2_lt_k.le
    simp only [Real.rpow_one] at hval_k
    have hΦ_le : Φ (lam (k₁ + n)) ≤ B := by
      have hnn : 0 ≤ Φ (lam (k₁ + n)) := by
        have := hC_nn (lamSeq (k₁ + n)).2
        have := hf.theta_pos (lamSeq (k₁ + n)).2
        dsimp [Φ]
        positivity
      have h1 : |Φ (lam (k₁ + n))| ≤ B₀ :=
        by simpa [Real.norm_eq_abs] using hB₀ (lam (k₁ + n)) (Or.inr ⟨n, rfl⟩)
      rw [abs_of_nonneg hnn] at h1
      exact h1.trans (le_max_left _ _)
    have hδ_pow : (δ₀ / 2) ^ exp_a ≤ ε / (3 * B) := by
      have hle : δ₀ / 2 ≤ (ε / (3 * B)) ^ (1 / exp_a) :=
        le_trans (half_le_self hδ₀_pos.le) (min_le_right _ _)
      calc (δ₀ / 2) ^ exp_a ≤ ((ε / (3 * B)) ^ (1 / exp_a)) ^ exp_a :=
            Real.rpow_le_rpow (half_pos hδ₀_pos).le hle hexp_pos.le
        _ = ε / (3 * B) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hexp_pos),
              Real.rpow_one]
    have habs_int : |∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
        singularIVPSol f θ u₀ (lam (k₁ + n)) s| ≤
        ∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
          |singularIVPSol f θ u₀ (lam (k₁ + n)) s| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (f := singularIVPSol f θ u₀ (lam (k₁ + n)))
          (μ := volume.restrict (Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n)))))
    have hlt_exp : (δ₀ / 2) ^ exp_a < δ₀ ^ exp_a :=
      Real.rpow_lt_rpow (half_pos hδ₀_pos).le (half_lt_self hδ₀_pos) hexp_pos
    have hδ₀_pow : δ₀ ^ exp_a ≤ ε / (3 * B) := by
      have hle : δ₀ ≤ (ε / (3 * B)) ^ (1 / exp_a) := min_le_right _ _
      calc δ₀ ^ exp_a ≤ ((ε / (3 * B)) ^ (1 / exp_a)) ^ exp_a :=
            Real.rpow_le_rpow hδ₀_pos.le hle hexp_pos.le
        _ = ε / (3 * B) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hexp_pos),
              Real.rpow_one]
    calc |∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
            singularIVPSol f θ u₀ (lam (k₁ + n)) s|
        ≤ Φ (lam (k₁ + n)) * (δ₀ / 2) ^ exp_a := hval_k.trans' habs_int
      _ ≤ B * (δ₀ / 2) ^ exp_a :=
          mul_le_mul_of_nonneg_right hΦ_le (Real.rpow_nonneg (half_pos hδ₀_pos).le _)
      _ < B * δ₀ ^ exp_a :=
          mul_lt_mul_of_pos_left hlt_exp hB_pos
      _ ≤ B * (ε / (3 * B)) :=
          mul_le_mul_of_nonneg_left hδ₀_pow hB_pos.le
      _ = ε / 3 := by field_simp [ne_of_gt hB_pos]
  have htail_star₀_lt : |∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
      singularIVPSol f θ u₀ (lamStar : ℝ) s| < ε / 3 := by
    have hdist : dist (δ₀ / 2) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀_pos)]
      have hle_r2 : δ₀ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    simpa [Real.dist_eq] using hr_bound (half_pos hδ₀_pos) hdist
  have hcut_diff : |(∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2),
      singularIVPSol f θ u₀ (lam (k₁ + n)) s) -
      ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2),
        singularIVPSol f θ u₀ (lamStar : ℝ) s| < ε / 3 := by
    rw [← Real.dist_eq]
    exact hk₃ (k₁ + n) hk_3
  rw [Real.dist_eq, hdecomp_k, hdecomp_star]
  have hsplit_diff :
      ((∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), singularIVPSol f θ u₀ (lam (k₁ + n)) s) +
        ∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
          singularIVPSol f θ u₀ (lam (k₁ + n)) s) -
      ((∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), singularIVPSol f θ u₀ (lamStar : ℝ) s) +
        ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
          singularIVPSol f θ u₀ (lamStar : ℝ) s) =
      ((∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), singularIVPSol f θ u₀ (lam (k₁ + n)) s) -
        ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), singularIVPSol f θ u₀ (lamStar : ℝ) s) +
      ((∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
          singularIVPSol f θ u₀ (lam (k₁ + n)) s) -
        ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
          singularIVPSol f θ u₀ (lamStar : ℝ) s) := by ring
  rw [hsplit_diff]
  have htri1 := abs_add_le
    ((∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), singularIVPSol f θ u₀ (lam (k₁ + n)) s) -
      ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), singularIVPSol f θ u₀ (lamStar : ℝ) s)
    ((∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
        singularIVPSol f θ u₀ (lam (k₁ + n)) s) -
      ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
        singularIVPSol f θ u₀ (lamStar : ℝ) s)
  have htri2 := abs_sub
    (∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
      singularIVPSol f θ u₀ (lam (k₁ + n)) s)
    (∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
      singularIVPSol f θ u₀ (lamStar : ℝ) s)
  linarith

/-- **Theorem 2.6**: under `(h1)`–`(h3)`, if `λ̲, λ̄ > 0` satisfy
`φ(λ̲) < p` and `φ(λ̄) > p`, then there exists `λ*` strictly between `λ̲` and `λ̄` such that
`ψ_{λ*}(u_{λ*}) = p`. -/
theorem exists_control_between {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hh3 : SubcriticalSingularityHyp f θ)
    {lamLow lamHigh p : ℝ} (hLow_pos : 0 < lamLow) (hHigh_pos : 0 < lamHigh)
    (hLow : controlFunctional f θ u₀ lamLow < p) (hHigh : p < controlFunctional f θ u₀ lamHigh) :
    ∃ lamStar ∈ Ioo (min lamLow lamHigh) (max lamLow lamHigh),
      singularIntegral θ lamStar (singularIVPSol f θ u₀ lamStar) = p := by
  have hcont : ContinuousOn (controlFunctional f θ u₀)
      (Icc (min lamLow lamHigh) (max lamLow lamHigh)) :=
    (continuousOn_controlFunctional hf hh3).mono fun _ h ↦
      lt_of_lt_of_le (lt_min hLow_pos hHigh_pos) h.1
  rcases lt_trichotomy lamLow lamHigh with hlt | rfl | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hcont ⊢
    exact intermediate_value_Ioo hlt.le hcont ⟨hLow, hHigh⟩
  · linarith
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hcont ⊢
    exact intermediate_value_Ioo' hgt.le hcont ⟨hLow, hHigh⟩

/-! ### Section 3: Bisection Algorithm and Convergence Theorem -/

/-- Single step of the bisection algorithm (Section 3): given current bracket `(l, r)` for
`φ(λ) = p`, tests the midpoint `mid = (l + r) / 2` and updates the sub- or supersolution. -/
noncomputable def bisectionStep (φ : ℝ → ℝ) (p : ℝ) (bracket : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (bracket.1 + bracket.2) / 2
  if φ mid = p then (mid, mid)
  else if φ mid < p then (mid, bracket.2)
  else (bracket.1, mid)

/-- Sequence of lower/upper brackets `(λ̲_k, λ̄_k)` generated by the bisection algorithm starting
from `(lamLow, lamHigh)` (Section 3). -/
noncomputable def bisectionSeq (φ : ℝ → ℝ) (p lamLow lamHigh : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lamLow, lamHigh)
  | k + 1 => bisectionStep φ p (bisectionSeq φ p lamLow lamHigh k)

theorem bisectionSeq_zero (φ : ℝ → ℝ) (p lamLow lamHigh : ℝ) :
    bisectionSeq φ p lamLow lamHigh 0 = (lamLow, lamHigh) :=
  rfl

theorem bisectionSeq_succ (φ : ℝ → ℝ) (p lamLow lamHigh : ℝ) (k : ℕ) :
    bisectionSeq φ p lamLow lamHigh (k + 1) =
      bisectionStep φ p (bisectionSeq φ p lamLow lamHigh k) :=
  rfl

theorem bisectionSeq_mem_Icc (φ : ℝ → ℝ) (p lamLow lamHigh : ℝ) (k : ℕ) :
    (bisectionSeq φ p lamLow lamHigh k).1 ∈ Icc (min lamLow lamHigh) (max lamLow lamHigh) ∧
    (bisectionSeq φ p lamLow lamHigh k).2 ∈ Icc (min lamLow lamHigh) (max lamLow lamHigh) := by
  induction k with
  | zero =>
    exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [bisectionSeq_succ, bisectionStep]
    have hmid : ((bisectionSeq φ p lamLow lamHigh k).1 +
        (bisectionSeq φ p lamLow lamHigh k).2) / 2 ∈
        Icc (min lamLow lamHigh) (max lamLow lamHigh) :=
      ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    split_ifs
    · exact ⟨hmid, hmid⟩
    · exact ⟨hmid, h2⟩
    · exact ⟨h1, hmid⟩

theorem bisectionSeq_bracket_ineq {φ : ℝ → ℝ} {p lamLow lamHigh : ℝ}
    (hLow : φ lamLow ≤ p) (hHigh : p ≤ φ lamHigh) (k : ℕ) :
    φ (bisectionSeq φ p lamLow lamHigh k).1 ≤ p ∧
    p ≤ φ (bisectionSeq φ p lamLow lamHigh k).2 := by
  induction k with
  | zero => exact ⟨hLow, hHigh⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [bisectionSeq_succ, bisectionStep]
    split_ifs with heq hlt
    · exact ⟨le_of_eq heq, ge_of_eq heq⟩
    · exact ⟨hlt.le, h2⟩
    · exact ⟨h1, le_of_not_gt hlt⟩

theorem bisectionSeq_dist_le (φ : ℝ → ℝ) (p lamLow lamHigh : ℝ) (k : ℕ) :
    |(bisectionSeq φ p lamLow lamHigh k).2 - (bisectionSeq φ p lamLow lamHigh k).1| ≤
      |lamHigh - lamLow| / 2 ^ k := by
  induction k with
  | zero => simp [bisectionSeq_zero]
  | succ k ih =>
    rw [bisectionSeq_succ, bisectionStep]
    let l := (bisectionSeq φ p lamLow lamHigh k).1
    let r := (bisectionSeq φ p lamLow lamHigh k).2
    have hstep_le : ∀ a b : ℝ, |b - a| ≤ |r - l| / 2 →
        |b - a| ≤ |lamHigh - lamLow| / 2 ^ (k + 1) := by
      intro a b hab
      calc |b - a| ≤ |r - l| / 2 := hab
        _ ≤ (|lamHigh - lamLow| / 2 ^ k) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = |lamHigh - lamLow| / 2 ^ (k + 1) := by rw [pow_succ]; ring
    split_ifs
    · apply hstep_le
      simp only [sub_self, abs_zero]
      positivity
    · apply hstep_le
      have hsub : r - (l + r) / 2 = (r - l) / 2 := by ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · apply hstep_le
      have hsub : (l + r) / 2 - l = (r - l) / 2 := by ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Theorem 3.1**: under `(h1)`–`(h3)`, starting from `λ̲, λ̄ > 0` with `φ(λ̲) < p < φ(λ̄)`,
the bisection algorithm sequences `(λ̲_k)` and `(λ̄_k)` converge to a common limit
`λ* ∈ [min(λ̲, λ̄), max(λ̲, λ̄)]` (`λ* > 0`) solving the control problem `φ(λ*) = p`, and for every
tolerance `ε > 0` the stop criterion `|φ(mid_k) - p| ≤ ε` is reached in finitely many steps. -/
theorem bisectionSeq_converges_to_control {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hh3 : SubcriticalSingularityHyp f θ)
    {lamLow lamHigh p : ℝ} (hLow_pos : 0 < lamLow) (hHigh_pos : 0 < lamHigh)
    (hLow : controlFunctional f θ u₀ lamLow < p) (hHigh : p < controlFunctional f θ u₀ lamHigh) :
    ∃ lamStar ∈ Icc (min lamLow lamHigh) (max lamLow lamHigh),
      0 < lamStar ∧
      Tendsto (fun k ↦ (bisectionSeq (controlFunctional f θ u₀) p lamLow lamHigh k).1)
        atTop (𝓝 lamStar) ∧
      Tendsto (fun k ↦ (bisectionSeq (controlFunctional f θ u₀) p lamLow lamHigh k).2)
        atTop (𝓝 lamStar) ∧
      controlFunctional f θ u₀ lamStar = p ∧
      ∀ ε > 0, ∃ k : ℕ,
        |controlFunctional f θ u₀
          (((bisectionSeq (controlFunctional f θ u₀) p lamLow lamHigh k).1 +
            (bisectionSeq (controlFunctional f θ u₀) p lamLow lamHigh k).2) / 2) - p| ≤ ε := by
  let φ := controlFunctional f θ u₀
  let seq := bisectionSeq φ p lamLow lamHigh
  -- Show `(seq k).1` is Cauchy by verifying `(seq n).1` stays between `(seq m).1` and `(seq m).2`
  have hnest : ∀ m n : ℕ, m ≤ n →
      (seq n).1 ∈ uIcc (seq m).1 (seq m).2 ∧ (seq n).2 ∈ uIcc (seq m).1 (seq m).2 := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨h1, h2⟩ := ih (Nat.le_add_right m d)
      dsimp only [seq]
      rw [← Nat.add_assoc, bisectionSeq_succ, bisectionStep]
      have hmid : ((bisectionSeq φ p lamLow lamHigh (m + d)).1 +
          (bisectionSeq φ p lamLow lamHigh (m + d)).2) / 2 ∈
          uIcc (bisectionSeq φ p lamLow lamHigh m).1 (bisectionSeq φ p lamLow lamHigh m).2 := by
        rw [mem_uIcc] at h1 h2 ⊢
        rcases le_total (seq m).1 (seq m).2 with hlr | hrl
        · left
          have h1' : (seq m).1 ≤ (seq (m + d)).1 ∧ (seq (m + d)).1 ≤ (seq m).2 := by
            rcases h1 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
          have h2' : (seq m).1 ≤ (seq (m + d)).2 ∧ (seq (m + d)).2 ≤ (seq m).2 := by
            rcases h2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
          exact ⟨by linarith [h1'.1, h2'.1], by linarith [h1'.2, h2'.2]⟩
        · right
          have h1' : (seq m).2 ≤ (seq (m + d)).1 ∧ (seq (m + d)).1 ≤ (seq m).1 := by
            rcases h1 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
          have h2' : (seq m).2 ≤ (seq (m + d)).2 ∧ (seq (m + d)).2 ≤ (seq m).1 := by
            rcases h2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
          exact ⟨by linarith [h1'.1, h2'.1], by linarith [h1'.2, h2'.2]⟩
      split_ifs
      · exact ⟨hmid, hmid⟩
      · exact ⟨hmid, h2⟩
      · exact ⟨h1, hmid⟩
  have huIcc_sub_le : ∀ a b x y : ℝ, x ∈ uIcc a b → y ∈ uIcc a b → |x - y| ≤ |b - a| := by
    intro a b x y hx hy
    rw [mem_uIcc] at hx hy
    rcases le_total a b with hab | hba
    · have hx' : a ≤ x ∧ x ≤ b := hx.elim id fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
      have hy' : a ≤ y ∧ y ≤ b := hy.elim id fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hx' : b ≤ x ∧ x ≤ a := hx.elim (fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩) id
      have hy' : b ≤ y ∧ y ≤ a := hy.elim (fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩) id
      rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hwidth_tendsto : Tendsto (fun k : ℕ ↦ |lamHigh - lamLow| / 2 ^ k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hpow
  have hcauchy : CauchySeq (fun k ↦ (seq k).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp ((tendsto_order.mp hwidth_tendsto).2 (ε / 2) (half_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_m : dist (seq m).1 (seq N).1 ≤ |lamHigh - lamLow| / 2 ^ N := by
      rw [Real.dist_eq]
      exact (huIcc_sub_le _ _ _ _ (hnest N m hm).1 (left_mem_uIcc)).trans
        (bisectionSeq_dist_le φ p lamLow lamHigh N)
    have hdist_n : dist (seq n).1 (seq N).1 ≤ |lamHigh - lamLow| / 2 ^ N := by
      rw [Real.dist_eq]
      exact (huIcc_sub_le _ _ _ _ (hnest N n hn).1 (left_mem_uIcc)).trans
        (bisectionSeq_dist_le φ p lamLow lamHigh N)
    have hN_lt : |lamHigh - lamLow| / 2 ^ N < ε / 2 := hN N le_rfl
    calc dist (seq m).1 (seq n).1 ≤ dist (seq m).1 (seq N).1 + dist (seq n).1 (seq N).1 :=
          dist_triangle_right _ _ _
      _ ≤ |lamHigh - lamLow| / 2 ^ N + |lamHigh - lamLow| / 2 ^ N := add_le_add hdist_m hdist_n
      _ < ε / 2 + ε / 2 := add_lt_add hN_lt hN_lt
      _ = ε := add_halves ε
  obtain ⟨lamStar, hlim1⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdiff_tendsto : Tendsto (fun k ↦ (seq k).2 - (seq k).1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using bisectionSeq_dist_le φ p lamLow lamHigh k)
      hwidth_tendsto
  have hlim2 : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 lamStar) := by
    simpa using hlim1.add hdiff_tendsto
  have hmem_star : lamStar ∈ Icc (min lamLow lamHigh) (max lamLow lamHigh) :=
    isClosed_Icc.mem_of_tendsto hlim1 (Eventually.of_forall fun k ↦
      (bisectionSeq_mem_Icc φ p lamLow lamHigh k).1)
  have hstar_pos : 0 < lamStar := lt_of_lt_of_le (lt_min hLow_pos hHigh_pos) hmem_star.1
  have hφ_cont : ContinuousAt φ lamStar :=
    (continuousOn_controlFunctional hf hh3).continuousAt (Ioi_mem_nhds hstar_pos)
  have hφ1 : Tendsto (fun k ↦ φ (seq k).1) atTop (𝓝 (φ lamStar)) := hφ_cont.tendsto.comp hlim1
  have hφ2 : Tendsto (fun k ↦ φ (seq k).2) atTop (𝓝 (φ lamStar)) := hφ_cont.tendsto.comp hlim2
  have hle_p : φ lamStar ≤ p :=
    le_of_tendsto hφ1
      (Eventually.of_forall fun k ↦ (bisectionSeq_bracket_ineq hLow.le hHigh.le k).1)
  have hge_p : p ≤ φ lamStar :=
    ge_of_tendsto hφ2
      (Eventually.of_forall fun k ↦ (bisectionSeq_bracket_ineq hLow.le hHigh.le k).2)
  have hφ_star : φ lamStar = p := le_antisymm hle_p hge_p
  refine ⟨lamStar, hmem_star, hstar_pos, hlim1, hlim2, hφ_star, fun ε hε ↦ ?_⟩
  have hmid_tendsto : Tendsto (fun k ↦ ((seq k).1 + (seq k).2) / 2) atTop (𝓝 lamStar) := by
    have : (lamStar + lamStar) / 2 = lamStar := by ring
    rw [← this]
    exact (hlim1.add hlim2).div_const 2
  have hφ_mid : Tendsto (fun k ↦ φ (((seq k).1 + (seq k).2) / 2)) atTop (𝓝 p) := by
    rw [← hφ_star]
    exact hφ_cont.tendsto.comp hmid_tendsto
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφ_mid ε hε
  exact ⟨k, by rw [← Real.dist_eq]; exact (hk k le_rfl).le⟩

/-! ### Remark 3.1: Extension to $L^q$ Functionals under `(h3')` -/

/-- `L^q`-type singular functional `ψ̃_λ(u) = (∫_0^{θ(λ)} |u(s)|^q ds)^{1/q}` (Remark 3.1). -/
noncomputable def lpSingularIntegral (θ : ℝ → ℝ) (q lam : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ s in Ico 0 (θ lam), |u s| ^ q) ^ (1 / q)

theorem lpSingularIntegral_def (θ : ℝ → ℝ) (q lam : ℝ) (u : ℝ → ℝ) :
    lpSingularIntegral θ q lam u = (∫ s in Ico 0 (θ lam), |u s| ^ q) ^ (1 / q) :=
  rfl

/-- `L^q`-type control functional `φ̃(λ) = (∫_0^{θ(λ)} |u_λ(s)|^q ds)^{1/q}` (Remark 3.1). -/
noncomputable def lpControlFunctional (f : ℝ → ℝ → ℝ → ℝ) (θ u₀ : ℝ → ℝ) (q lam : ℝ) : ℝ :=
  lpSingularIntegral θ q lam (singularIVPSol f θ u₀ lam)

theorem lpControlFunctional_def (f : ℝ → ℝ → ℝ → ℝ) (θ u₀ : ℝ → ℝ) (q lam : ℝ) :
    lpControlFunctional f θ u₀ q lam = lpSingularIntegral θ q lam (singularIVPSol f θ u₀ lam) :=
  rfl

/-- **Remark 3.1 (integrability)**: under `(h1)`, `(h2)`, and `(h3')` with `1 ≤ q`,
`|u_λ|^q` is integrable on `[0, θ(λ))` for every `λ > 0`. -/
theorem integrableOn_rpow_singularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {q : ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hq : 1 ≤ q) (hg : SingularityGrowthHyp f θ q)
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s ↦ |singularIVPSol f θ u₀ lam s| ^ q) (Ico 0 (θ lam)) := by
  obtain ⟨_, _, _, _, _, htail⟩ := rpow_tail_bound_of_growth hf hq hg
  have hθ : 0 < θ lam := hf.theta_pos hlam
  obtain ⟨hint, _⟩ := htail hlam hθ le_rfl
  simpa only [sub_self] using hint

private lemma continuousOn_rpow_cutoffIntegral {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {q : ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun lam ↦ ∫ s in (0 : ℝ)..(θ lam - ε), |singularIVPSol f θ u₀ lam s| ^ q)
      (cutoffDomain θ ε) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  refine continuousOn_of_seq_tendsto_realSet fun lamSeq lamStar hlam_tendsto ↦ ?_
  let lam : ℕ → ℝ := fun k ↦ (lamSeq k : ℝ)
  have hlam_val_tendsto : Tendsto lam atTop (𝓝 (lamStar : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlam_tendsto
  have hlamStar_pos : 0 < (lamStar : ℝ) := lamStar.2.1
  have hθ_star_ge : 2 * ε ≤ θ (lamStar : ℝ) := lamStar.2.2
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε2_lt_star : ε / 2 < θ (lamStar : ℝ) := by linarith
  have hε2_lt_inf : ε / 2 < ⨅ k : ℕ, θ (lam k) := by
    have hbdd : BddBelow (range (θ ∘ lam)) :=
      ⟨2 * ε, by rintro _ ⟨k, rfl⟩; exact (lamSeq k).2.2⟩
    have hle_inf : 2 * ε ≤ ⨅ k : ℕ, θ (lam k) := le_ciInf fun k ↦ (lamSeq k).2.2
    linarith
  have hunif := tendstoUniformlyOn_singularIVPSol hf (fun k ↦ (lamSeq k).2.1)
    hlam_val_tendsto hlamStar_pos hε2_pos hε2_lt_star hε2_lt_inf
  obtain ⟨τ, hτ_cont, hτ_pos, hτ_bound⟩ :=
    exists_continuousOn_bound_singularIVPSol hf (show 0 < ε / 4 by positivity)
  have hcut_sub : cutoffDomain θ ε ⊆ cutoffDomain θ (ε / 4) :=
    fun l hl ↦ ⟨hl.1, by linarith [hl.2]⟩
  have hθ_tendsto : Tendsto (fun k ↦ θ (lam k)) atTop (𝓝 (θ (lamStar : ℝ))) :=
    (hf.continuousOn_theta.continuousAt (Ioi_mem_nhds hlamStar_pos)).tendsto.comp hlam_val_tendsto
  have hτ_tendsto : Tendsto (fun k ↦ τ (lam k)) atTop (𝓝 (τ (lamStar : ℝ))) :=
    (hτ_cont.mono hcut_sub).domRestrict.continuousAt.tendsto.comp hlam_tendsto
  obtain ⟨Cτ, hCτ⟩ := hτ_tendsto.isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hCτ
  obtain ⟨k₁, hk₁⟩ := hCτ
  let Mτ : ℝ := max (max Cτ (Finset.sup' (Finset.range (k₁ + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦ τ (lam k))) 1
  have hMτ_pos : 0 < Mτ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hτ_le_Mτ : ∀ k : ℕ, τ (lam k) ≤ Mτ := by
    intro k
    by_cases hk : k₁ ≤ k
    · exact (hk₁ k hk).trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hk
      have hmem : k ∈ Finset.range (k₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
      exact (Finset.le_sup' (fun j ↦ τ (lam j)) hmem).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  let bStar : ℝ := θ (lamStar : ℝ) - ε
  have hbStar_pos : 0 < bStar := by dsimp [bStar]; linarith
  let bBig : ℝ := θ (lamStar : ℝ) - ε / 2
  have hbStar_lt_bBig : bStar < bBig := by dsimp [bStar, bBig]; linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).1 (θ (lamStar : ℝ) - ε / 4) (by linarith))
  obtain ⟨k₀', hk₀'⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).2 (θ (lamStar : ℝ) + ε / 2) (by linarith))
  -- Uniform continuity of `x ↦ |x| ^ q` on `[-Mτ - 1, Mτ + 1]`
  have hrpow_uc : UniformContinuousOn (fun x : ℝ ↦ |x| ^ q) (Icc (-(Mτ + 1)) (Mτ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn)
  rw [Metric.uniformContinuousOn_iff] at hrpow_uc
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ_uc, hδ_uc, hδ_uc_bound⟩ := hrpow_uc (η / (2 * (bStar + 1))) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (min δ_uc 1) (lt_min hδ_uc zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hθ_tendsto (η / (2 * Mτ ^ q)) (by positivity)
  refine ⟨max (max k₀ k₀') (max N₁ N₂), fun k hk ↦ ?_⟩
  have hk_k0 : k₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_k0' : k₀' ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk_N1 : N₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk_N2 : N₂ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  let bk : ℝ := θ (lam k) - ε
  have hbk_nn : 0 ≤ bk := by dsimp [bk]; linarith [(lamSeq k).2.2]
  have hbk_le_bBig : bk ≤ bBig := by
    have := hk₀' k hk_k0'
    dsimp [bk, bBig]
    linarith
  have hsub_star : Icc 0 bStar ⊆ Icc 0 bBig := Icc_subset_Icc_right hbStar_lt_bBig.le
  have hsub_bBig : Icc 0 bBig ⊆ Ico 0 (θ (lam k)) := by
    intro s hs
    have hlt := hk₀ k hk_k0
    exact ⟨hs.1, by dsimp [bBig] at hs; linarith [hs.2]⟩
  have hu_k_cont : ContinuousOn (fun s ↦ |singularIVPSol f θ u₀ (lam k) s| ^ q) (Icc 0 bBig) :=
    ((continuous_abs.comp_continuousOn
      ((continuousOn_singularIVPSol hf (lamSeq k).2.1).mono hsub_bBig)).rpow_const
      fun _ _ ↦ Or.inr hq0.le)
  have hu_star_cont :
      ContinuousOn (fun s ↦ |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) (Icc 0 bStar) :=
    ((continuous_abs.comp_continuousOn
      ((continuousOn_singularIVPSol hf hlamStar_pos).mono fun s hs ↦ by
        have hs' : 0 ≤ s ∧ s ≤ bStar := hs
        exact ⟨hs'.1, by dsimp [bStar] at hs'; linarith [hs'.2]⟩)).rpow_const
      fun _ _ ↦ Or.inr hq0.le)
  have hint_split :
      (∫ s in (0 : ℝ)..bk, |singularIVPSol f θ u₀ (lam k) s| ^ q) -
        (∫ s in (0 : ℝ)..bStar, |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) =
      (∫ s in (0 : ℝ)..bStar,
          (|singularIVPSol f θ u₀ (lam k) s| ^ q - |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)) +
        ∫ s in bStar..bk, |singularIVPSol f θ u₀ (lam k) s| ^ q := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hu_k_cont.mono hsub_star).intervalIntegrable_of_Icc hbStar_pos.le)
      ((hu_k_cont.mono (uIcc_subset_Icc ⟨hbStar_pos.le, hbStar_lt_bBig.le⟩
        ⟨hbk_nn, hbk_le_bBig⟩)).intervalIntegrable (μ := volume))
    have h2 := intervalIntegral.integral_sub (μ := volume)
      ((hu_k_cont.mono hsub_star).intervalIntegrable_of_Icc hbStar_pos.le)
      (hu_star_cont.intervalIntegrable_of_Icc hbStar_pos.le)
    linarith
  have hterm1 : |∫ s in (0 : ℝ)..bStar,
      (|singularIVPSol f θ u₀ (lam k) s| ^ q -
        |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)| < η / 2 := by
    have hle_s : ∀ s ∈ uIcc 0 bStar,
        abs (|singularIVPSol f θ u₀ (lam k) s| ^ q -
          |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) ≤
          η / (2 * (bStar + 1)) := by
      intro s hs
      rw [uIcc_of_le hbStar_pos.le] at hs
      have hdist_u := hN₁ k hk_N1 s (hsub_star hs)
      have hs_star4 : s ∈ Icc 0 (θ (lamStar : ℝ) - ε / 4) :=
        ⟨hs.1, by dsimp [bStar] at hs; linarith [hs.2]⟩
      have hstar_mem : singularIVPSol f θ u₀ (lamStar : ℝ) s ∈ Icc (-(Mτ + 1)) (Mτ + 1) := by
        have h1 : |singularIVPSol f θ u₀ (lamStar : ℝ) s| ≤ Mτ :=
          (hτ_bound (lamStar : ℝ) (hcut_sub lamStar.2) s hs_star4).trans
            (le_of_tendsto hτ_tendsto (Eventually.of_forall hτ_le_Mτ))
        exact abs_le.mp (h1.trans (by linarith))
      have hk_mem : singularIVPSol f θ u₀ (lam k) s ∈ Icc (-(Mτ + 1)) (Mτ + 1) := by
        have h1 :
            |singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s| < 1 := by
          rw [abs_sub_comm, ← Real.dist_eq]
          exact lt_of_lt_of_le hdist_u (min_le_right _ _)
        have h2 : |singularIVPSol f θ u₀ (lamStar : ℝ) s| ≤ Mτ :=
          (hτ_bound (lamStar : ℝ) (hcut_sub lamStar.2) s hs_star4).trans
            (le_of_tendsto hτ_tendsto (Eventually.of_forall hτ_le_Mτ))
        have h3 : |singularIVPSol f θ u₀ (lam k) s| ≤ Mτ + 1 := by
          have := abs_add_le
            (singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s)
            (singularIVPSol f θ u₀ (lamStar : ℝ) s)
          simpa using this.trans (by linarith)
        exact abs_le.mp h3
      have hdist_lt : dist (singularIVPSol f θ u₀ (lam k) s)
          (singularIVPSol f θ u₀ (lamStar : ℝ) s) < δ_uc := by
        rw [dist_comm]
        exact lt_of_lt_of_le hdist_u (min_le_left _ _)
      rw [← Real.dist_eq]
      exact (hδ_uc_bound _ hk_mem _ hstar_mem hdist_lt).le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * (bStar + 1)))
      fun s hs ↦ by rw [Real.norm_eq_abs]; exact hle_s s (uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hbStar_pos] at h1
    have h3 : η / (2 * (bStar + 1)) * bStar < η / (2 * (bStar + 1)) * (bStar + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h4 : η / (2 * (bStar + 1)) * (bStar + 1) = η / 2 := by
      field_simp [show bStar + 1 ≠ 0 by linarith]
    linarith
  have hterm2 : |∫ s in bStar..bk, |singularIVPSol f θ u₀ (lam k) s| ^ q| < η / 2 := by
    have hle_s : ∀ s ∈ uIcc bStar bk, abs (|singularIVPSol f θ u₀ (lam k) s| ^ q) ≤ Mτ ^ q := by
      intro s hs
      have hs_bBig : s ∈ Icc 0 bBig :=
        uIcc_subset_Icc ⟨hbStar_pos.le, hbStar_lt_bBig.le⟩ ⟨hbk_nn, hbk_le_bBig⟩ hs
      have hs_k4 : s ∈ Icc 0 (θ (lam k) - ε / 4) := by
        have hlt := hk₀ k hk_k0
        exact ⟨hs_bBig.1, by dsimp [bBig] at hs_bBig; linarith [hs_bBig.2]⟩
      have hu_le : |singularIVPSol f θ u₀ (lam k) s| ≤ Mτ :=
        (hτ_bound (lam k) (hcut_sub (lamSeq k).2) s hs_k4).trans (hτ_le_Mτ k)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) hu_le hq0.le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mτ ^ q)
      fun s hs ↦ by rw [Real.norm_eq_abs]; exact hle_s s (uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs] at h1
    have hdiff : |bk - bStar| < η / (2 * Mτ ^ q) := by
      have hsub : bk - bStar = θ (lam k) - θ (lamStar : ℝ) := by dsimp [bk, bStar]; ring
      rw [hsub, ← Real.dist_eq]
      exact hN₂ k hk_N2
    have hMq_pos : 0 < Mτ ^ q := Real.rpow_pos_of_pos hMτ_pos q
    calc |∫ s in bStar..bk, |singularIVPSol f θ u₀ (lam k) s| ^ q|
        ≤ Mτ ^ q * |bk - bStar| := h1
      _ < Mτ ^ q * (η / (2 * Mτ ^ q)) := mul_lt_mul_of_pos_left hdiff hMq_pos
      _ = η / 2 := by field_simp [ne_of_gt hMq_pos]
  rw [Real.dist_eq]
  dsimp only [bk, bStar] at hint_split hterm1 hterm2
  rw [hint_split]
  have habs := abs_add_le
    (∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - ε),
      (|singularIVPSol f θ u₀ (lam k) s| ^ q - |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q))
    (∫ s in (θ (lamStar : ℝ) - ε)..(θ (lam k) - ε), |singularIVPSol f θ u₀ (lam k) s| ^ q)
  linarith

/-- **Remark 3.1 (continuity)**: under `(h1)`, `(h2)`, and `(h3')` with `1 ≤ q`, the `L^q`
control functional `φ̃(λ) = (∫_0^{θ(λ)} |u_λ(s)|^q ds)^{1/q}` is continuous on `(0, ∞)`. -/
theorem continuousOn_lpControlFunctional {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {q : ℝ}
    (hf : MovingSingularityHyp f θ u₀) (hq : 1 ≤ q) (hg : SingularityGrowthHyp f θ q) :
    ContinuousOn (lpControlFunctional f θ u₀ q) (Ioi 0) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  suffices hint_cont :
      ContinuousOn (fun lam ↦ ∫ s in Ico 0 (θ lam), |singularIVPSol f θ u₀ lam s| ^ q) (Ioi 0) by
    exact hint_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)
  refine continuousOn_of_seq_tendsto_realSet fun lamSeq lamStar hlam_tendsto ↦ ?_
  let lam : ℕ → ℝ := fun k ↦ (lamSeq k : ℝ)
  have hlam_val_tendsto : Tendsto lam atTop (𝓝 (lamStar : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlam_tendsto
  have hlamStar_pos : 0 < (lamStar : ℝ) := lamStar.2
  have hθ_star_pos : 0 < θ (lamStar : ℝ) := hf.theta_pos hlamStar_pos
  have hint_star : IntegrableOn (fun s ↦ |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)
      (Ico 0 (θ (lamStar : ℝ))) :=
    integrableOn_rpow_singularIVPSol hf hq hg hlamStar_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a, haq, C, hC_nn, hC_cont, htail_q⟩ := rpow_tail_bound_of_growth hf hq hg
  have ha0 : 0 < a := lt_trans hq0 haq
  have hθ_tendsto : Tendsto (fun k ↦ θ (lam k)) atTop (𝓝 (θ (lamStar : ℝ))) :=
    (hf.continuousOn_theta.continuousAt (Ioi_mem_nhds hlamStar_pos)).tendsto.comp hlam_val_tendsto
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).1 (θ (lamStar : ℝ) / 2) (half_lt_self hθ_star_pos))
  let K_lam : Set ℝ := insert (lamStar : ℝ) (range fun n ↦ lam (k₁ + n))
  have hK_compact : IsCompact K_lam :=
    (hlam_val_tendsto.comp
      ((tendsto_add_atTop_nat k₁).congr fun n ↦ Nat.add_comm n k₁)).isCompact_insert_range
  have hK_pos : ∀ l ∈ K_lam, 0 < l := by
    rintro l (rfl | ⟨n, rfl⟩)
    · exact hlamStar_pos
    · exact (lamSeq (k₁ + n)).2
  let Φ : ℝ → ℝ := fun l ↦ ((|u₀ l| + θ l * C l + 1) * θ l ^ (1 / a)) ^ q * (a / (a - q))
  have hΦ_cont : ContinuousOn Φ K_lam :=
    (((((continuous_abs.comp_continuousOn (hf.continuousOn_u₀.mono hK_pos)).add
      ((hf.continuousOn_theta.mono hK_pos).mul (hC_cont.mono hK_pos))).add continuousOn_const).mul
      ((hf.continuousOn_theta.mono hK_pos).rpow_const fun l hl ↦
        Or.inl (ne_of_gt (hf.theta_pos (hK_pos l hl))))).rpow_const fun _ _ ↦ Or.inr hq0.le).mul
      continuousOn_const
  obtain ⟨B₀, hB₀⟩ := hK_compact.exists_bound_of_continuousOn hΦ_cont
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let exp_a : ℝ := (a - q) / a
  have hexp_pos : 0 < exp_a := div_pos (sub_pos.mpr haq) ha0
  have htail_star_tendsto :
      Tendsto (fun δ ↦ ∫ s in Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ)),
          |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun δ ↦ ∫ s in Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ)),
          |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ ↦ (∫ s in Ico 0 (θ (lamStar : ℝ)), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) -
          ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) := by
      filter_upwards [Ioo_mem_nhdsGT hθ_star_pos] with δ hδ
      have hsplit : Ico 0 (θ (lamStar : ℝ) - δ) ∪ Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ)) =
          Ico 0 (θ (lamStar : ℝ)) :=
        Ico_union_Ico_eq_Ico (by linarith [hδ.2]) (by linarith [hδ.1])
      have hdisj : Disjoint (Ico 0 (θ (lamStar : ℝ) - δ))
          (Ico (θ (lamStar : ℝ) - δ) (θ (lamStar : ℝ))) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
      have hint_eq := setIntegral_union hdisj measurableSet_Ico
        (hint_star.mono_set (by rw [← hsplit]; exact subset_union_left))
        (hint_star.mono_set (by rw [← hsplit]; exact subset_union_right))
      have hleft :
          ∫ s in Ico 0 (θ (lamStar : ℝ) - δ), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q =
          ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q := by
        rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hδ.2])]
      rw [hsplit, hleft] at hint_eq
      linarith
    refine Tendsto.congr' heq.symm ?_
    have hcomp : Tendsto (fun δ ↦ θ (lamStar : ℝ) - δ) (𝓝[>] 0) (𝓝[<] (θ (lamStar : ℝ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun δ : ℝ ↦ θ (lamStar : ℝ) - δ) (𝓝[>] 0)
            (𝓝 (θ (lamStar : ℝ) - 0)) :=
          (tendsto_const_nhds (x := θ (lamStar : ℝ))).sub
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        rwa [sub_zero] at h1
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        simp only [mem_Iio]
        linarith
    have hlim := (tendsto_intervalIntegral_singularIntegral hθ_star_pos hint_star).comp hcomp
    dsimp [singularIntegral] at hlim
    simpa using
      (tendsto_const_nhds (x := ∫ s in Ico 0 (θ (lamStar : ℝ)),
        |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)).sub hlim
  obtain ⟨r, hr, hr_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp htail_star_tendsto (ε / 3) (by positivity)
  let δ₀ : ℝ := min (min (r / 2) (θ (lamStar : ℝ) / 4)) ((ε / (3 * B)) ^ (1 / exp_a))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min (half_pos hr) (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  have hcut₀_cont := continuousOn_rpow_cutoffIntegral hf hq (half_pos hδ₀_pos)
  have hstar_cut₀ : (lamStar : ℝ) ∈ cutoffDomain θ (δ₀ / 2) :=
    ⟨hlamStar_pos, by
      have : δ₀ ≤ θ (lamStar : ℝ) / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith⟩
  have hk_cut₀ : ∀ k ≥ k₁, lam k ∈ cutoffDomain θ (δ₀ / 2) := fun k hk ↦
    ⟨(lamSeq k).2, by
      have := hk₁ k hk
      have : δ₀ ≤ θ (lamStar : ℝ) / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith⟩
  have hcut₀_tendsto : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..(θ (lam k) - δ₀ / 2),
      |singularIVPSol f θ u₀ (lam k) s| ^ q) atTop
      (𝓝 (∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2),
        |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)) := by
    have hwithin : Tendsto (fun n ↦ lam (k₁ + n)) atTop
        (𝓝[cutoffDomain θ (δ₀ / 2)] (lamStar : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlam_val_tendsto.comp ((tendsto_add_atTop_nat k₁).congr fun n ↦ Nat.add_comm n k₁))
        (Eventually.of_forall fun n ↦ hk_cut₀ (k₁ + n) (Nat.le_add_right k₁ n))
    have hshift := (hcut₀_cont (lamStar : ℝ) hstar_cut₀).tendsto.comp hwithin
    exact (tendsto_add_atTop_iff_nat k₁
      (f := fun k ↦ ∫ s in (0 : ℝ)..(θ (lam k) - δ₀ / 2),
        |singularIVPSol f θ u₀ (lam k) s| ^ q)).mp
      (hshift.congr fun n ↦ by simp only [Function.comp_apply, Nat.add_comm])
  obtain ⟨k₃, hk₃⟩ := Metric.tendsto_atTop.mp hcut₀_tendsto (ε / 3) (by positivity)
  refine ⟨max k₁ k₃, fun k hk ↦ ?_⟩
  have hk_1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk_3 : k₃ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk_1
  have hint_k := integrableOn_rpow_singularIVPSol hf hq hg (lamSeq (k₁ + n)).2
  have hθk_ge : θ (lamStar : ℝ) / 2 < θ (lam (k₁ + n)) := hk₁ (k₁ + n) hk_1
  have hδ₀_le_star4 : δ₀ ≤ θ (lamStar : ℝ) / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀2_lt_k : δ₀ / 2 < θ (lam (k₁ + n)) := by linarith
  have hδ₀2_lt_star : δ₀ / 2 < θ (lamStar : ℝ) := by linarith
  have hdecomp_k : (∫ s in Ico 0 (θ (lam (k₁ + n))), |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) =
      (∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) +
        ∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
          |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q := by
    have hsplit : Ico 0 (θ (lam (k₁ + n)) - δ₀ / 2) ∪
        Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))) = Ico 0 (θ (lam (k₁ + n))) :=
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    have hdisj : Disjoint (Ico 0 (θ (lam (k₁ + n)) - δ₀ / 2))
        (Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n)))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have h1 := setIntegral_union hdisj measurableSet_Ico
      (hint_k.mono_set (by rw [← hsplit]; exact subset_union_left))
      (hint_k.mono_set (by rw [← hsplit]; exact subset_union_right))
    have hleft :
        (∫ s in Ico 0 (θ (lam (k₁ + n)) - δ₀ / 2), |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) =
        ∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2),
          |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [← hsplit, h1, hleft]
  have hdecomp_star :
      (∫ s in Ico 0 (θ (lamStar : ℝ)), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) =
      (∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) +
        ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
          |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q := by
    have hsplit : Ico 0 (θ (lamStar : ℝ) - δ₀ / 2) ∪
        Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)) = Ico 0 (θ (lamStar : ℝ)) :=
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    have hdisj : Disjoint (Ico 0 (θ (lamStar : ℝ) - δ₀ / 2))
        (Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have h1 := setIntegral_union hdisj measurableSet_Ico
      (hint_star.mono_set (by rw [← hsplit]; exact subset_union_left))
      (hint_star.mono_set (by rw [← hsplit]; exact subset_union_right))
    have hleft :
        (∫ s in Ico 0 (θ (lamStar : ℝ) - δ₀ / 2), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) =
        ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2),
          |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [← hsplit, h1, hleft]
  have htail_k_lt : |∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
      |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q| < ε / 3 := by
    obtain ⟨_, hval_k⟩ := htail_q (lamSeq (k₁ + n)).2 (half_pos hδ₀_pos) hδ₀2_lt_k.le
    have hΦ_le : Φ (lam (k₁ + n)) ≤ B := by
      have hnn : 0 ≤ Φ (lam (k₁ + n)) := by
        have := hC_nn (lamSeq (k₁ + n)).2
        have := hf.theta_pos (lamSeq (k₁ + n)).2
        dsimp [Φ]
        positivity
      have h1 : |Φ (lam (k₁ + n))| ≤ B₀ :=
        by simpa [Real.norm_eq_abs] using hB₀ (lam (k₁ + n)) (Or.inr ⟨n, rfl⟩)
      rw [abs_of_nonneg hnn] at h1
      exact h1.trans (le_max_left _ _)
    have hlt_exp : (δ₀ / 2) ^ exp_a < δ₀ ^ exp_a :=
      Real.rpow_lt_rpow (half_pos hδ₀_pos).le (half_lt_self hδ₀_pos) hexp_pos
    have hδ₀_pow : δ₀ ^ exp_a ≤ ε / (3 * B) := by
      have hle : δ₀ ≤ (ε / (3 * B)) ^ (1 / exp_a) := min_le_right _ _
      calc δ₀ ^ exp_a ≤ ((ε / (3 * B)) ^ (1 / exp_a)) ^ exp_a :=
            Real.rpow_le_rpow hδ₀_pos.le hle hexp_pos.le
        _ = ε / (3 * B) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hexp_pos),
              Real.rpow_one]
    have hnn_int : 0 ≤ ∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
        |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q :=
      setIntegral_nonneg measurableSet_Ico fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [abs_of_nonneg hnn_int]
    calc ∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
            |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q
        ≤ Φ (lam (k₁ + n)) * (δ₀ / 2) ^ exp_a := hval_k
      _ ≤ B * (δ₀ / 2) ^ exp_a :=
          mul_le_mul_of_nonneg_right hΦ_le (Real.rpow_nonneg (half_pos hδ₀_pos).le _)
      _ < B * δ₀ ^ exp_a :=
          mul_lt_mul_of_pos_left hlt_exp hB_pos
      _ ≤ B * (ε / (3 * B)) :=
          mul_le_mul_of_nonneg_left hδ₀_pow hB_pos.le
      _ = ε / 3 := by field_simp [ne_of_gt hB_pos]
  have htail_star₀_lt : |∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
      |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q| < ε / 3 := by
    have hdist : dist (δ₀ / 2) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀_pos)]
      have hle_r2 : δ₀ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    simpa [Real.dist_eq] using hr_bound (half_pos hδ₀_pos) hdist
  have hcut_diff : |(∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2),
      |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) -
      ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2),
        |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q| < ε / 3 := by
    rw [← Real.dist_eq]
    exact hk₃ (k₁ + n) hk_3
  rw [Real.dist_eq, hdecomp_k, hdecomp_star]
  have hsplit_diff :
      ((∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) +
        ∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
          |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) -
      ((∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) +
        ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
          |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) =
      ((∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) -
        ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) +
      ((∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
          |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) -
        ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
          |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q) := by ring
  rw [hsplit_diff]
  have htri1 := abs_add_le
    ((∫ s in (0 : ℝ)..(θ (lam (k₁ + n)) - δ₀ / 2), |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) -
      ∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - δ₀ / 2), |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)
    ((∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
        |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q) -
      ∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
        |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)
  have htri2 := abs_sub
    (∫ s in Ico (θ (lam (k₁ + n)) - δ₀ / 2) (θ (lam (k₁ + n))),
      |singularIVPSol f θ u₀ (lam (k₁ + n)) s| ^ q)
    (∫ s in Ico (θ (lamStar : ℝ) - δ₀ / 2) (θ (lamStar : ℝ)),
      |singularIVPSol f θ u₀ (lamStar : ℝ) s| ^ q)
  linarith

end Papers.arxiv_2505_11531

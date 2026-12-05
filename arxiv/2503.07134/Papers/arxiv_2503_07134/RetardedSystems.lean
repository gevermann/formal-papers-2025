module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.RetardedDefs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.NonlinearIntegralEquations
import Papers.arxiv_2503_07134.PiecewiseSpaces
import Papers.arxiv_2503_07134.RetardedNeedle
import Papers.arxiv_2503_07134.RetardedVariation

/-!
# Pontryagin's Maximum Principle for Retarded Optimal Control Systems

This module formalizes Pontryagin's Maximum Principle (`SatzRetPMP`) in Sections 4.2 and 4.3
(`4-2-PMP.tex:53-107` and `4-3-Beweis.tex:11-153`) of Nico Tauchnitz's monograph *Optimal control
problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms, building on
the problem definitions, time-shift identities, backward adjoint existence theorem, variational
equation, and needle perturbation estimates in `RetardedDefs`, `RetardedVariation`, and
`RetardedNeedle`.

## Main declarations

* `retarded_pontryagin_maximum_principle`: Pontryagin's Maximum Principle (`SatzRetPMP`) for
  strong local minima of retarded optimal control problems.

## Source correspondence

* `4-2-PMP.tex` (`SatzRetPMP`, lines 53–106) & `4-3-Beweis.tex` (`BeweisRet1`–`BeweisRet7`,
  lines 11–153): `retarded_pontryagin_maximum_principle`.

## Formalization notes

None in Sections 4.0–4.3. The delayed Arrow sufficiency erratum in Section 4.4
(`4-4-Arrow.tex:14-25`, line 90) is documented and repaired separately.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Pontryagin's Maximum Principle -/

section MaximumPrinciple

private lemma ae_hasDerivAt_of_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y dy : ℝ → E} {a b : ℝ} {F : Finset ℝ}
    (hF : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (dy t) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (dy t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hzero : volume ((F : Set ℝ) ∪ ({a, b} : Set ℝ)) = 0 :=
    (F.finite_toSet.union (Set.toFinite {a, b})).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hzero] with t ht ht_m
  exact hF t ⟨⟨ht_m.1.lt_of_ne' fun h ↦ ht (Or.inr (by simp [h])),
    ht_m.2.lt_of_ne fun h ↦ ht (Or.inr (by simp [h]))⟩, fun h ↦ ht (Or.inl h)⟩

private lemma pc1_integrable_and_integral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {y dy : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hy : TauCeti.IsPiecewiseC1On y a b) {F : Finset ℝ}
    (hF : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (dy t) t) :
    IntervalIntegrable dy volume a b ∧ ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, dy s := by
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo a b → HasDerivAt y (dy t) t := by
    have hzero : volume ((F : Set ℝ) ∪ ({a, b} : Set ℝ)) = 0 :=
      (F.finite_toSet.union (Set.toFinite {a, b})).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with t ht ht_m
    exact hF t ⟨ht_m, fun h ↦ ht (Or.inl h)⟩
  have hint : IntervalIntegrable dy volume a b := by
    refine hy.intervalIntegrable_deriv.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
    filter_upwards [hae, show ∀ᵐ t ∂volume, t ≠ b by simp [ae_iff, measure_singleton]]
      with t ht htb hm
    exact (ht ⟨hm.1, hm.2.lt_of_ne htb⟩).deriv
  refine ⟨hint, fun t ht_m ↦ ?_⟩
  have hderiv := intervalIntegral_deriv_eq_sub_pc1 hy hab (left_mem_Icc.mpr hab) ht_m
  have hcongr : ∫ s in a..t, deriv y s = ∫ s in a..t, dy s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae, show ∀ᵐ s ∂volume, s ≠ t by simp [ae_iff, measure_singleton]]
      with s hs hst hm
    rw [uIoc_of_le ht_m.1] at hm
    exact (hs ⟨hm.1, (hm.2.lt_of_ne hst).trans_le ht_m.2⟩).deriv
  rw [← hcongr, hderiv]; abel

private lemma delayed_step_integrand_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T₁ T₂ : E →L[ℝ] F}
    {val_lam val_star : F} {lam err L b₁ b₂ ind : ℝ} {q₁ q₂ y₁ y₂ : E}
    (hrem : ‖lam⁻¹ • (val_lam - val_star) - T₁ q₁ - T₂ q₂‖ ≤ err)
    (hT₁ : ‖T₁‖ ≤ L) (hT₂ : ‖T₂‖ ≤ L) (hL : 0 ≤ L)
    (hb₁ : ‖q₁ - y₁‖ ≤ b₁) (hb₂ : ‖q₂ - y₂‖ ≤ b₂ + ind) :
    ‖lam⁻¹ • (val_lam - val_star) - (T₁ y₁ + T₂ y₂)‖ ≤ err + L * b₁ + L * b₂ + L * ind := by
  have hdecomp : lam⁻¹ • (val_lam - val_star) - (T₁ y₁ + T₂ y₂) =
      (lam⁻¹ • (val_lam - val_star) - T₁ q₁ - T₂ q₂) + (T₁ (q₁ - y₁) + T₂ (q₂ - y₂)) := by
    rw [map_sub, map_sub]; abel
  have h1 : ‖T₁ (q₁ - y₁)‖ ≤ L * b₁ :=
    (T₁.le_opNorm _).trans (mul_le_mul hT₁ hb₁ (norm_nonneg _) hL)
  have h2 : ‖T₂ (q₂ - y₂)‖ ≤ L * b₂ + L * ind :=
    ((T₂.le_opNorm _).trans (mul_le_mul hT₂ hb₂ (norm_nonneg _) hL)).trans_eq (mul_add _ _ _)
  rw [hdecomp]
  linarith [norm_add_le (lam⁻¹ • (val_lam - val_star) - T₁ q₁ - T₂ q₂)
    (T₁ (q₁ - y₁) + T₂ (q₂ - y₂)), norm_add_le (T₁ (q₁ - y₁)) (T₂ (q₂ - y₂))]

private lemma sub_uIcc_of_le {a b c d : ℝ} (h1 : a ≤ c) (h2 : c ≤ d) (h3 : d ≤ b) :
    uIcc c d ⊆ uIcc a b := by
  rw [uIcc_of_le h2, uIcc_of_le (h1.trans (h2.trans h3))]
  exact Icc_subset_Icc h1 h3

private lemma ae_ne_point (a : ℝ) : ∀ᵐ s ∂volume, s ≠ a := by simp [ae_iff, measure_singleton]

private lemma retarded_pmp_short_core {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : RetardedControlProblem E X)
    (_ht : P.t₀ < P.t₁) (_hΔ : 0 < P.Δ) {xStar p : ℝ → E} {uStar : ℝ → X} {v : X}
    {τ CK δ_min L b₁ : ℝ} (hτ : τ ∈ Ioo P.t₀ P.t₁) (hshort : P.t₁ < τ + P.Δ)
    (hCK : 0 < CK) (hδ_min : 0 < δ_min) (hL : 0 < L)
    (vStar : ℝ → X) (A_lin : ℝ → E →L[ℝ] E) (Dx_f Dy_f : ℝ → E →L[ℝ] ℝ)
    (q_lam : ℝ → ℝ → E) (y y₁ : ℝ → E) (f_lam : ℝ → ℝ → ℝ) (f_star : ℝ → ℝ)
    (hb₁_eq : b₁ = P.t₁) (hp_pc1 : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hy₁_pc1 : TauCeti.IsPiecewiseC1On y₁ τ b₁)
    {Fy₁ : Finset ℝ} (hFy₁_ode : ∀ t ∈ Ioo τ b₁ \ (Fy₁ : Set ℝ), HasDerivAt y₁ (A_lin t (y₁ t)) t)
    (hy_eq : y = y₁) (hlam_del_short : ∀ {lam}, lam ∈ Ioo 0 δ_min → P.t₁ ≤ τ + P.Δ - lam)
    (hbefore_unif : ∀ ε > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ d : ℝ, τ ≤ d → d ≤ b₁ →
      d ≤ τ + P.Δ - lam → ∀ t ∈ Icc τ d, ‖q_lam lam t - y₁ t‖ < ε)
    (hspike_τ_f : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in (τ - lam)..τ, (f_lam lam s - f_star s))
      (𝓝[>] 0) (𝓝 (P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ)))
    (hf_fo_err : ∀ ε > 0, ∃ δ > 0, ∀ {lam} {s : ℝ} {x₁ y₁' : E},
      lam ∈ Ioo 0 δ_min → s ∈ Ico P.t₀ P.t₁ → CK * lam < δ →
      ‖x₁ - xStar s‖ ≤ CK * lam → ‖y₁' - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam →
      ‖lam⁻¹ • (P.f s x₁ y₁' (uStar s) (vStar s) - f_star s) - Dx_f s (lam⁻¹ • (x₁ - xStar s)) -
        Dy_f s (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε * CK)
    (hf_before_bound : ∀ {lam d ε₁ ε_sub : ℝ}, lam ∈ Ioo 0 δ_min → 0 ≤ ε₁ → 0 ≤ ε_sub →
      (∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁' : E, ‖x₁ - xStar s‖ ≤ CK * lam →
        ‖y₁' - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam →
        ‖lam⁻¹ • (P.f s x₁ y₁' (uStar s) (vStar s) - f_star s) -
          Dx_f s (lam⁻¹ • (x₁ - xStar s)) -
          Dy_f s (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε₁ * CK) →
      τ ≤ d → d ≤ b₁ → d ≤ τ + P.Δ - lam → (∀ t ∈ Icc τ d, ‖q_lam lam t - y₁ t‖ ≤ ε_sub) →
      ‖(lam⁻¹ * ∫ s in τ..d, (f_lam lam s - f_star s)) - ∫ s in τ..d, Dx_f s (y₁ s)‖ ≤
        (2 * ε₁ * CK + L * ε_sub) * (P.t₁ - P.t₀))
    (hf_split_t₀ : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s) =
      (∫ s in (τ - lam)..τ, (f_lam lam s - f_star s)) + ∫ s in τ..P.t₁, (f_lam lam s - f_star s))
    (hadj_x_inner : ∀ s ∈ Icc P.t₀ P.t₁, ∀ v_e : E,
      ⟪-gradient (fun z ↦ P.retardedPontryagin s z (P.delayedState xStar (s - P.Δ))
        (uStar s) (P.delayedControl uStar (s - P.Δ)) (p s)) (xStar s), v_e⟫ =
        -⟪p s, A_lin s v_e⟫ + Dx_f s v_e)
    (h_ode_p : ∀ᵐ s ∂volume.restrict (Icc τ P.t₁),
      HasDerivAt p (P.retardedAdjointRHS xStar uStar p s) s) :
    Tendsto (fun lam ↦ q_lam lam P.t₁) (𝓝[>] 0) (𝓝 (y P.t₁)) ∧
    Tendsto (fun lam ↦ lam⁻¹ * ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s)) (𝓝[>] 0)
      (𝓝 ((P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ) +
        (if τ + P.Δ < P.t₁ then
          P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
            P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ) else 0) +
        (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s)) ∧
    ⟪p P.t₁, y P.t₁⟫ - ⟪p τ, y₁ τ⟫ -
      (if τ + P.Δ < P.t₁ then ⟪p (τ + P.Δ),
        P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
          P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)⟫ else 0) =
      (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s := by
  have hunif_short : TendstoUniformlyOn q_lam y (𝓝[>] 0) (Icc τ P.t₁) := by
    rw [Metric.tendstoUniformlyOn_iff, hy_eq]; intro ε hε
    filter_upwards [hbefore_unif ε hε, Ioo_mem_nhdsGT hδ_min] with lam hl hlam t ht_m
    rw [dist_comm, dist_eq_norm]
    exact hl P.t₁ hτ.2.le hb₁_eq.symm.le (hlam_del_short hlam) t ht_m
  have hq_t₁ : Tendsto (fun lam ↦ q_lam lam P.t₁) (𝓝[>] 0) (𝓝 (y P.t₁)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_short) ε hε] with lam hl
    rw [dist_comm]; exact hl P.t₁ (right_mem_Icc.mpr hτ.2.le)
  have hf_tail : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in τ..P.t₁, (f_lam lam s - f_star s))
      (𝓝[>] 0) (𝓝 (∫ s in τ..P.t₁, Dx_f s (y s))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let ε₁ := ε / (4 * CK * max 1 (P.t₁ - P.t₀))
    let ε_sub := ε / (4 * L * max 1 (P.t₁ - P.t₀))
    have hε₁_nn : 0 ≤ ε₁ := div_nonneg hε.le (by positivity)
    have hε_sub_nn : 0 ≤ ε_sub := div_nonneg hε.le (by positivity)
    obtain ⟨δ_eq, hδ_eq, herr⟩ := hf_fo_err ε₁ (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ_min, Ioo_mem_nhdsGT (div_pos hδ_eq hCK),
      (Metric.tendstoUniformlyOn_iff.mp hunif_short) ε_sub (by positivity)]
      with lam hlam hlam_δ hun_ball
    have hCK_lt : CK * lam < δ_eq := by rw [mul_comm]; exact (lt_div_iff₀ hCK).mp hlam_δ.2
    have hbd := hf_before_bound hlam hε₁_nn hε_sub_nn
      (fun s hs x₁ y₁' hx₁ hy₁' ↦ herr hlam hs hCK_lt hx₁ hy₁') hτ.2.le hb₁_eq.symm.le
      (hlam_del_short hlam) fun t ht_m ↦ by
        have := hun_ball t ht_m; rw [dist_comm, dist_eq_norm, hy_eq] at this; exact this.le
    rw [hy_eq, dist_eq_norm]; refine hbd.trans_lt ?_
    have hm_pos : 0 < max 1 (P.t₁ - P.t₀) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc (2 * ε₁ * CK + L * ε_sub) * (P.t₁ - P.t₀)
        ≤ (2 * ε₁ * CK + L * ε_sub) * max 1 (P.t₁ - P.t₀) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = ε / 2 + ε / 4 := by
          dsimp only [ε₁, ε_sub]; field_simp [hCK.ne', hL.ne', hm_pos.ne']; ring
      _ < ε := by linarith
  have hf_all : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s))
      (𝓝[>] 0) (𝓝 ((P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ) +
        (if τ + P.Δ < P.t₁ then
          P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
            P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ) else 0) +
        (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s)) := by
    rw [ite_eq_right hshort.not_gt, add_zero, Icc_eq_empty_of_lt hshort]
    simp only [indicator_empty, intervalIntegral.integral_zero, add_zero]
    refine (hspike_τ_f.add hf_tail).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
    rw [hf_split_t₀ hlam, mul_add]
  have h_adj : ⟪p P.t₁, y P.t₁⟫ - ⟪p τ, y₁ τ⟫ -
      (if τ + P.Δ < P.t₁ then ⟪p (τ + P.Δ),
        P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
          P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)⟫ else 0) =
      (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s := by
    rw [ite_eq_right hshort.not_gt, sub_zero, Icc_eq_empty_of_lt hshort]
    simp only [indicator_empty, intervalIntegral.integral_zero, add_zero]
    have hp_m := hp_pc1.mono (sub_uIcc_of_le hτ.1.le hτ.2.le le_rfl)
    have hdy_ae : ∀ᵐ s ∂volume.restrict (Icc τ P.t₁), HasDerivAt y (A_lin s (y s)) s :=
      ae_hasDerivAt_of_finset fun s hs ↦ by
        rw [hy_eq]; exact hFy₁_ode s ⟨⟨hs.1.1, hb₁_eq ▸ hs.1.2⟩, hs.2⟩
    have hibp := intervalIntegral_inner_deriv_eq_sub_pc1 hτ.2.le hp_m
      (hy_eq ▸ hb₁_eq ▸ hy₁_pc1) h_ode_p hdy_ae
    rw [← hy_eq, ← hibp]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs_m
    rw [uIoc_of_le hτ.2.le] at hs_m
    have hs_cc : s ∈ Icc P.t₀ P.t₁ := ⟨hτ.1.le.trans hs_m.1.le, hs_m.2⟩
    have hnot_ind : s ∉ Icc P.t₀ (P.t₁ - P.Δ) := fun hm ↦ by linarith [hm.2, hs_m.1]
    rw [RetardedControlProblem.retardedAdjointRHS_apply, indicator_of_notMem hnot_ind, sub_zero,
      hadj_x_inner s hs_cc (y s)]; ring
  exact ⟨hq_t₁, hf_all, h_adj⟩

private lemma retarded_pmp_long_unif {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : RetardedControlProblem E X)
    (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ) {xStar : ℝ → E} {uStar : ℝ → X}
    {τ CK δ_min L R_exp B_y b₁ : ℝ} (hτ : τ ∈ Ioo P.t₀ P.t₁) (hlong : τ + P.Δ < P.t₁)
    (hCK : 0 < CK) (hδ_min : 0 < δ_min) (hL : 0 < L) (hR_pos : 0 < R_exp)
    (hBy_pos : 0 < B_y) (hb₁_eq : b₁ = τ + P.Δ)
    (hR_exp : Real.exp (L * (P.t₁ - P.t₀)) ≤ R_exp)
    (vStar : ℝ → X) (A_lin B_lin : ℝ → E →L[ℝ] E) (x_lam y_lam : ℝ → ℝ → E)
    (q_lam : ℝ → ℝ → E) (y y₁ : ℝ → E) (φ_lam : ℝ → ℝ → E) (φ_star : ℝ → E)
    (hy_on_Ico : EqOn y y₁ (Ico τ (τ + P.Δ)))
    (hy₂_pc1 : TauCeti.IsPiecewiseC1On y (τ + P.Δ) P.t₁)
    {Fy₂ : Finset ℝ}
    (hFy₂_ode : ∀ t ∈ Ioo (τ + P.Δ) P.t₁ \ (Fy₂ : Set ℝ),
      HasDerivAt y (A_lin t (y t) + B_lin t (y (t - P.Δ))) t)
    (hq_τΔ : Tendsto (fun lam ↦ q_lam lam (τ + P.Δ)) (𝓝[>] 0) (𝓝 (y (τ + P.Δ))))
    (hlam_Δ : ∀ {lam}, lam ∈ Ioo 0 δ_min → lam < P.Δ / 2)
    (hx_bd_all : ∀ lam ∈ Ioo 0 δ_min, ∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - xStar t‖ ≤ CK * lam)
    (hy_lam_bd : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ s ∈ Icc P.t₀ P.t₁,
      ‖y_lam lam s - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam)
    (hφ_lam_int : ∀ {lam}, lam ∈ Ioo 0 δ_min → IntervalIntegrable (φ_lam lam) volume P.t₀ P.t₁)
    (href_rhs_int : IntervalIntegrable φ_star volume P.t₀ P.t₁)
    (hq_diff : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ {a b : ℝ}, P.t₀ ≤ a → a ≤ b → b ≤ P.t₁ →
      q_lam lam b - q_lam lam a = lam⁻¹ • ∫ s in a..b, (φ_lam lam s - φ_star s))
    (hq_bd : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ t ∈ Icc P.t₀ P.t₁, ‖q_lam lam t‖ ≤ CK)
    (hq_cont : ∀ {lam}, lam ∈ Ioo 0 δ_min → ContinuousOn (q_lam lam) (Icc P.t₀ P.t₁))
    (hBy_bd : ∀ s ∈ Icc τ P.t₁, ‖y s‖ ≤ B_y)
    (hbd_Ax : ∀ s ∈ Ico P.t₀ P.t₁, ‖A_lin s‖ ≤ L)
    (hbd_By : ∀ s ∈ Ico P.t₀ P.t₁, ‖B_lin s‖ ≤ L)
    (hbefore_unif : ∀ ε > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ d : ℝ, τ ≤ d → d ≤ b₁ →
      d ≤ τ + P.Δ - lam → ∀ t ∈ Icc τ d, ‖q_lam lam t - y₁ t‖ < ε)
    (hφ_fo_err : ∀ ε > 0, ∃ δ > 0, ∀ {lam} {s : ℝ} {x₁ y₁' : E},
      lam ∈ Ioo 0 δ_min → s ∈ Ico P.t₀ P.t₁ → CK * lam < δ →
      ‖x₁ - xStar s‖ ≤ CK * lam → ‖y₁' - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam →
      ‖lam⁻¹ • (P.φ s x₁ y₁' (uStar s) (vStar s) - φ_star s) -
        A_lin s (lam⁻¹ • (x₁ - xStar s)) -
        B_lin s (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε * CK)
    (hq_def : ∀ lam t, q_lam lam t = lam⁻¹ • (x_lam lam t - xStar t))
    (h_after_φ : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
      P.φ s (x_lam lam s) (y_lam lam s) (uStar s) (vStar s) = φ_lam lam s)
    (hq_del_eq : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
      lam⁻¹ • (y_lam lam s - P.delayedState xStar (s - P.Δ)) = q_lam lam (s - P.Δ)) :
    (∀ {lam ε_b b_prev : ℝ}, lam ∈ Ioo 0 δ_min → 0 ≤ ε_b →
      (∀ t ∈ Icc τ (τ + P.Δ - lam), ‖q_lam lam t - y₁ t‖ ≤ ε_b) →
      (∀ t ∈ Icc (τ + P.Δ) b_prev, ‖q_lam lam t - y t‖ ≤ ε_b) →
      ∀ {s : ℝ}, τ + P.Δ ≤ s → s - P.Δ ≤ b_prev → s ≤ P.t₁ →
      ‖q_lam lam (s - P.Δ) - y (s - P.Δ)‖ ≤
        ε_b + (Ico (τ + 2 * P.Δ - lam) (τ + 2 * P.Δ)).indicator (fun _ ↦ CK + B_y) s) ∧
    ContinuousOn y (Icc (τ + P.Δ) P.t₁) ∧
    TendstoUniformlyOn q_lam y (𝓝[>] 0) (Icc (τ + P.Δ) P.t₁) ∧
    Tendsto (fun lam ↦ q_lam lam P.t₁) (𝓝[>] 0) (𝓝 (y P.t₁)) := by
  have hy₂_cont : ContinuousOn y (Icc (τ + P.Δ) P.t₁) :=
    uIcc_of_le hlong.le ▸ hy₂_pc1.continuousOn
  obtain ⟨hAB_y₂_int, hy₂_int⟩ := pc1_integrable_and_integral_eq hlong.le hy₂_pc1 hFy₂_ode
  have hdel_bd_gen : ∀ {lam ε_b b_prev : ℝ}, lam ∈ Ioo 0 δ_min → 0 ≤ ε_b →
      (∀ t ∈ Icc τ (τ + P.Δ - lam), ‖q_lam lam t - y₁ t‖ ≤ ε_b) →
      (∀ t ∈ Icc (τ + P.Δ) b_prev, ‖q_lam lam t - y t‖ ≤ ε_b) →
      ∀ {s : ℝ}, τ + P.Δ ≤ s → s - P.Δ ≤ b_prev → s ≤ P.t₁ →
      ‖q_lam lam (s - P.Δ) - y (s - P.Δ)‖ ≤
        ε_b + (Ico (τ + 2 * P.Δ - lam) (τ + 2 * P.Δ)).indicator (fun _ ↦ CK + B_y) s := by
    intro lam ε_b b_prev hlam hε_b hbef hprev s hs_lo hs_prev hs_t₁
    have hgt_s : P.t₀ < s - P.Δ := by linarith [hτ.1, hs_lo]
    by_cases h1 : s - P.Δ < τ + P.Δ - lam
    · have hy_1 : y (s - P.Δ) = y₁ (s - P.Δ) :=
        hy_on_Ico ⟨by linarith [hs_lo], by linarith [hlam.1]⟩
      rw [hy_1]
      exact (hbef _ ⟨by linarith [hs_lo], h1.le⟩).trans
        (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ by positivity) s))
    · by_cases h2 : τ + P.Δ ≤ s - P.Δ
      · exact (hprev _ ⟨h2, hs_prev⟩).trans
          (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ by positivity) s))
      · have hs_ind : s ∈ Ico (τ + 2 * P.Δ - lam) (τ + 2 * P.Δ) :=
          ⟨by linarith [not_lt.mp h1], by linarith [not_le.mp h2]⟩
        rw [indicator_of_mem hs_ind]
        exact ((norm_sub_le _ _).trans (add_le_add (hq_bd hlam _ ⟨hgt_s.le, by linarith⟩)
          (hBy_bd _ ⟨by linarith [hs_lo], by linarith⟩))).trans (le_add_of_nonneg_left hε_b)
  let n_steps : ℕ → ℝ := fun k ↦ min P.t₁ (τ + ((k : ℝ) + 1) * P.Δ)
  have hn0 : n_steps 0 = τ + P.Δ := by simp [n_steps, hlong.le]
  have hn_ge : ∀ k, τ + P.Δ ≤ n_steps k := fun k ↦ le_min hlong.le (by
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith)
  have hn_ind : ∀ k : ℕ, TendstoUniformlyOn q_lam y (𝓝[>] 0) (Icc (τ + P.Δ) (n_steps k)) := by
    intro k; induction k with
    | zero =>
      rw [hn0, Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [hq_τΔ.eventually (Metric.ball_mem_nhds _ hε)] with lam hl t ht_m
      have hteq : t = τ + P.Δ := le_antisymm ht_m.2 ht_m.1
      simpa [hteq, dist_comm] using hl
    | succ k ih =>
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      let C_err : ℝ := max 1 (2 * CK + L) * max 1 (P.t₁ - P.t₀) * R_exp
      let ε_sub : ℝ := ε / (4 * C_err)
      obtain ⟨δ_eq, hδ_eq, herr⟩ := hφ_fo_err ε_sub (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ_min, Ioo_mem_nhdsGT (div_pos hδ_eq hCK),
        Ioo_mem_nhdsGT (div_pos hε (by positivity : 0 < 4 * L * (CK + B_y) * R_exp)),
        hq_τΔ.eventually (Metric.ball_mem_nhds _ (div_pos hε (by positivity : 0 < 4 * R_exp))),
        hbefore_unif ε_sub (by positivity),
        (Metric.tendstoUniformlyOn_iff.mp ih) ε_sub (by positivity)]
        with lam hlam hlam_δ hlam_ind hτΔ_ball hbef_unif hih_ball t ht_m
      have hCK_lt : CK * lam < δ_eq := by rw [mul_comm]; exact (lt_div_iff₀ hCK).mp hlam_δ.2
      let u : ℝ → ℝ := fun s ↦ ‖q_lam lam s - y s‖
      have hu_cont : ContinuousOn u (Icc (τ + P.Δ) (n_steps (k + 1))) :=
        continuous_norm.comp_continuousOn (((hq_cont hlam).mono (Icc_subset_Icc
          (by linarith [hτ.1]) (min_le_left _ _))).sub
          (hy₂_cont.mono (Icc_subset_Icc_right (min_le_left _ _))))
      let δ_gr : ℝ := ‖q_lam lam (τ + P.Δ) - y (τ + P.Δ)‖ +
        (2 * ε_sub * CK + L * ε_sub) * (P.t₁ - P.t₀) + L * (CK + B_y) * lam
      have hδ_gr : 0 ≤ δ_gr := add_nonneg (add_nonneg (norm_nonneg _)
        (mul_nonneg (by positivity) (sub_nonneg.mpr ht.le))) (mul_nonneg (by positivity) hlam.1.le)
      have hgron := gronwall_integral_nonneg_right (hn_ge (k + 1)) hu_cont
        (fun _ _ ↦ norm_nonneg _) hδ_gr hL.le (fun r hr ↦ by
          have hr_t₁ : r ≤ P.t₁ := hr.2.trans (min_le_left _ _)
          have hi1 : IntervalIntegrable (fun s ↦ lam⁻¹ • (φ_lam lam s - φ_star s))
              volume (τ + P.Δ) r :=
            (((hφ_lam_int hlam).sub href_rhs_int).mono_set
              (sub_uIcc_of_le (by linarith [hτ.1]) hr.1 hr_t₁)).smul lam⁻¹
          have hi2 : IntervalIntegrable (fun s ↦ A_lin s (y s) + B_lin s (y (s - P.Δ)))
              volume (τ + P.Δ) r := hAB_y₂_int.mono_set (sub_uIcc_of_le le_rfl hr.1 hr_t₁)
          have hdiff_r : q_lam lam r - y r = (q_lam lam (τ + P.Δ) - y (τ + P.Δ)) +
              ∫ s in (τ + P.Δ)..r, (lam⁻¹ • (φ_lam lam s - φ_star s) -
                (A_lin s (y s) + B_lin s (y (s - P.Δ)))) := by
            have hq_r := hq_diff hlam (by linarith [hτ.1]) hr.1 hr_t₁
            rw [← intervalIntegral.integral_smul] at hq_r
            rw [sub_eq_iff_eq_add.mp hq_r, hy₂_int r ⟨hr.1, hr_t₁⟩,
              intervalIntegral.integral_sub hi1 hi2]
            abel
          let ind_f : ℝ → ℝ :=
            (Ico (τ + 2 * P.Δ - lam) (τ + 2 * P.Δ)).indicator (fun _ ↦ CK + B_y)
          have hi3 : IntervalIntegrable (fun s ↦ (2 * ε_sub * CK + L * ε_sub) +
              L * ind_f s + L * u s) volume (τ + P.Δ) r :=
            (intervalIntegrable_const.add (intervalIntegrable_indicator_const.const_mul L)).add
              ((hu_cont.mono (Icc_subset_Icc_right hr.2)
                |>.intervalIntegrable_of_Icc hr.1).const_mul L)
          have hint_le : ‖∫ s in (τ + P.Δ)..r, (lam⁻¹ • (φ_lam lam s - φ_star s) -
                (A_lin s (y s) + B_lin s (y (s - P.Δ))))‖ ≤
              ∫ s in (τ + P.Δ)..r, ((2 * ε_sub * CK + L * ε_sub) + L * ind_f s + L * u s) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hi3
            filter_upwards [ae_ne_point P.t₁] with s hsp hs
            have hs_n : s ∈ Icc (τ + P.Δ) (n_steps (k + 1)) := ⟨hs.1.le, hs.2.trans hr.2⟩
            have hs_t₀₁ : s ∈ Ico P.t₀ P.t₁ :=
              ⟨by linarith [hτ.1, hs_n.1], (hs_n.2.trans (min_le_left _ _)).lt_of_ne hsp⟩
            have hrem := herr hlam hs_t₀₁ hCK_lt
              (hx_bd_all lam hlam s (Ico_subset_Icc_self hs_t₀₁))
              (hy_lam_bd hlam s (Ico_subset_Icc_self hs_t₀₁))
            rw [← hq_def lam s, hq_del_eq hs_n.1, h_after_φ hs_n.1] at hrem
            have hdel_bd := hdel_bd_gen (b_prev := n_steps k) hlam (by positivity)
              (fun z hz ↦ (hbef_unif _ (by linarith [hlam_Δ hlam])
                (show τ + P.Δ - lam ≤ b₁ by linarith [hlam.1, hb₁_eq]) le_rfl z hz).le)
              (fun z hz ↦ (by simpa [dist_comm, dist_eq_norm] using (hih_ball z hz).le))
              hs_n.1 (le_min (by linarith [hs_n.2.trans (min_le_left _ _), hΔ])
                (by have := hs_n.2.trans (min_le_right _ _); push_cast at this; linarith))
              (hs.2.trans hr_t₁)
            have hstep := delayed_step_integrand_le hrem (hbd_Ax s hs_t₀₁)
              (hbd_By s hs_t₀₁) hL.le (le_rfl : ‖q_lam lam s - y s‖ ≤ u s) hdel_bd
            linarith
          have hint_ind : L * ∫ s in (τ + P.Δ)..r, ind_f s ≤ L * (CK + B_y) * lam :=
            (mul_le_mul_of_nonneg_left (intervalIntegral_indicator_Ico_const_le hr.1
              (by linarith [hlam.1]) (by positivity)) hL.le).trans_eq (by ring)
          have hint_eq : ∫ s in (τ + P.Δ)..r,
                ((2 * ε_sub * CK + L * ε_sub) + L * ind_f s + L * u s) =
              (2 * ε_sub * CK + L * ε_sub) * (r - (τ + P.Δ)) +
                L * (∫ s in (τ + P.Δ)..r, ind_f s) + L * ∫ s in (τ + P.Δ)..r, u s := by
            have h_ci : IntervalIntegrable (fun _ ↦ 2 * ε_sub * CK + L * ε_sub)
                volume (τ + P.Δ) r := intervalIntegrable_const
            have h_ui : IntervalIntegrable (fun s ↦ L * u s) volume (τ + P.Δ) r :=
              (hu_cont.mono (Icc_subset_Icc_right hr.2)
                |>.intervalIntegrable_of_Icc hr.1).const_mul L
            rw [intervalIntegral.integral_add (h_ci.add
                  (intervalIntegrable_indicator_const.const_mul L)) h_ui,
              intervalIntegral.integral_add h_ci (intervalIntegrable_indicator_const.const_mul L),
              intervalIntegral.integral_const, smul_eq_mul,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
          have hrt : r - (τ + P.Δ) ≤ P.t₁ - P.t₀ := by linarith [hτ.1, hr_t₁]
          calc u r
              ≤ ‖q_lam lam (τ + P.Δ) - y (τ + P.Δ)‖ +
                  ‖∫ s in (τ + P.Δ)..r, (lam⁻¹ • (φ_lam lam s - φ_star s) -
                    (A_lin s (y s) + B_lin s (y (s - P.Δ))))‖ := by
                dsimp only [u]; rw [hdiff_r]; exact norm_add_le _ _
            _ ≤ ‖q_lam lam (τ + P.Δ) - y (τ + P.Δ)‖ +
                  ((2 * ε_sub * CK + L * ε_sub) * (r - (τ + P.Δ)) +
                    L * (CK + B_y) * lam + L * ∫ s in (τ + P.Δ)..r, u s) := by
                linarith [hint_le.trans_eq hint_eq, hint_ind]
            _ ≤ δ_gr + L * ∫ s in (τ + P.Δ)..r, u s := by
                dsimp only [δ_gr]
                linarith [mul_le_mul_of_nonneg_left hrt
                  (by positivity : 0 ≤ 2 * ε_sub * CK + L * ε_sub)])
        t ht_m
      have hgron' : u t ≤ δ_gr * R_exp := hgron.trans (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
          have ht₁_le : t ≤ P.t₁ := ht_m.2.trans (min_le_left _ _)
          linarith [ht₁_le, hτ.1]) hL.le)).trans hR_exp) hδ_gr)
      have h1 : ‖q_lam lam (τ + P.Δ) - y (τ + P.Δ)‖ * R_exp < ε / 4 := by
        have hb : ‖q_lam lam (τ + P.Δ) - y (τ + P.Δ)‖ < ε / (4 * R_exp) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hτΔ_ball
        exact (mul_lt_mul_of_pos_right hb hR_pos).trans_eq (by field_simp [hR_pos.ne'])
      have hC_pos : 0 < C_err := by positivity
      have h2 : (2 * ε_sub * CK + L * ε_sub) * (P.t₁ - P.t₀) * R_exp ≤ ε / 4 :=
        calc (2 * ε_sub * CK + L * ε_sub) * (P.t₁ - P.t₀) * R_exp
            = ε_sub * ((2 * CK + L) * (P.t₁ - P.t₀) * R_exp) := by ring
          _ ≤ ε_sub * C_err := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) (le_max_right _ _)
                (by linarith) (by positivity)) hR_pos.le) (by positivity)
          _ = ε / 4 := by dsimp only [ε_sub]; field_simp [hC_pos.ne']
      have h3 : L * (CK + B_y) * lam * R_exp < ε / 4 :=
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlam_ind.2 (by positivity))
          hR_pos).trans_eq (by field_simp [hL.ne', (add_pos hCK hBy_pos).ne', hR_pos.ne'])
      rw [dist_comm, dist_eq_norm]
      calc u t ≤ δ_gr * R_exp := hgron'
        _ < ε := by dsimp only [δ_gr]; linarith
  obtain ⟨Ky, hKy⟩ := exists_nat_gt ((P.t₁ - τ) / P.Δ)
  have hnKy : n_steps Ky = P.t₁ := min_eq_left (by have := (div_lt_iff₀ hΔ).mp hKy; linarith)
  have hunif_long : TendstoUniformlyOn q_lam y (𝓝[>] 0) (Icc (τ + P.Δ) P.t₁) :=
    hnKy ▸ hn_ind Ky
  have hq_t₁ : Tendsto (fun lam ↦ q_lam lam P.t₁) (𝓝[>] 0) (𝓝 (y P.t₁)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_long) ε hε] with lam hl
    rw [dist_comm]; exact hl P.t₁ (right_mem_Icc.mpr hlong.le)
  exact ⟨hdel_bd_gen, hy₂_cont, hunif_long, hq_t₁⟩

private lemma retarded_pmp_long_f {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : RetardedControlProblem E X)
    (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ) {xStar : ℝ → E} {uStar : ℝ → X} {v : X}
    {τ CK δ_min L B_y b₁ : ℝ} (hτ : τ ∈ Ioo P.t₀ P.t₁) (hlong : τ + P.Δ < P.t₁)
    (hCK : 0 < CK) (hδ_min : 0 < δ_min) (hL : 0 < L) (hBy_pos : 0 < B_y) (hb₁_eq : b₁ = τ + P.Δ)
    (vStar : ℝ → X) (Dx_f Dy_f : ℝ → E →L[ℝ] ℝ) (x_lam y_lam : ℝ → ℝ → E)
    (q_lam : ℝ → ℝ → E) (y y₁ : ℝ → E) (f_lam : ℝ → ℝ → ℝ) (f_star : ℝ → ℝ)
    (hy₁_cont : ContinuousOn y₁ (Icc τ (τ + P.Δ))) (hy₂_cont : ContinuousOn y (Icc (τ + P.Δ) P.t₁))
    (hy_on_Ico : EqOn y y₁ (Ico τ (τ + P.Δ)))
    (hDx_apc : IsAlmostPiecewiseContinuousOn Dx_f P.t₀ P.t₁)
    (hDy_apc : IsAlmostPiecewiseContinuousOn Dy_f P.t₀ P.t₁)
    (hDx_y₁_int : IntervalIntegrable (fun s ↦ Dx_f s (y₁ s)) volume τ (τ + P.Δ))
    (hunif_long : TendstoUniformlyOn q_lam y (𝓝[>] 0) (Icc (τ + P.Δ) P.t₁))
    (hbefore_unif : ∀ ε > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ d : ℝ, τ ≤ d → d ≤ b₁ →
      d ≤ τ + P.Δ - lam → ∀ t ∈ Icc τ d, ‖q_lam lam t - y₁ t‖ < ε)
    (hdel_bd_gen : ∀ {lam ε_b b_prev : ℝ}, lam ∈ Ioo 0 δ_min → 0 ≤ ε_b →
      (∀ t ∈ Icc τ (τ + P.Δ - lam), ‖q_lam lam t - y₁ t‖ ≤ ε_b) →
      (∀ t ∈ Icc (τ + P.Δ) b_prev, ‖q_lam lam t - y t‖ ≤ ε_b) →
      ∀ {s : ℝ}, τ + P.Δ ≤ s → s - P.Δ ≤ b_prev → s ≤ P.t₁ →
      ‖q_lam lam (s - P.Δ) - y (s - P.Δ)‖ ≤
        ε_b + (Ico (τ + 2 * P.Δ - lam) (τ + 2 * P.Δ)).indicator (fun _ ↦ CK + B_y) s)
    (hlam_Δ : ∀ {lam}, lam ∈ Ioo 0 δ_min → lam < P.Δ / 2)
    (hx_bd_all : ∀ lam ∈ Ioo 0 δ_min, ∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - xStar t‖ ≤ CK * lam)
    (hy_lam_bd : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ s ∈ Icc P.t₀ P.t₁,
      ‖y_lam lam s - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam)
    (hBy_bd : ∀ s ∈ Icc τ P.t₁, ‖y s‖ ≤ B_y)
    (hbd_fx : ∀ s ∈ Ico P.t₀ P.t₁, ‖Dx_f s‖ ≤ L)
    (hbd_fy : ∀ s ∈ Ico P.t₀ P.t₁, ‖Dy_f s‖ ≤ L)
    (hf_fo_err : ∀ ε > 0, ∃ δ > 0, ∀ {lam} {s : ℝ} {x₁ y₁' : E},
      lam ∈ Ioo 0 δ_min → s ∈ Ico P.t₀ P.t₁ → CK * lam < δ →
      ‖x₁ - xStar s‖ ≤ CK * lam → ‖y₁' - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam →
      ‖lam⁻¹ • (P.f s x₁ y₁' (uStar s) (vStar s) - f_star s) - Dx_f s (lam⁻¹ • (x₁ - xStar s)) -
        Dy_f s (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε * CK)
    (hf_before_bound : ∀ {lam d ε₁ ε_sub : ℝ}, lam ∈ Ioo 0 δ_min → 0 ≤ ε₁ → 0 ≤ ε_sub →
      (∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁' : E, ‖x₁ - xStar s‖ ≤ CK * lam →
        ‖y₁' - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam →
        ‖lam⁻¹ • (P.f s x₁ y₁' (uStar s) (vStar s) - f_star s) -
          Dx_f s (lam⁻¹ • (x₁ - xStar s)) -
          Dy_f s (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε₁ * CK) →
      τ ≤ d → d ≤ b₁ → d ≤ τ + P.Δ - lam → (∀ t ∈ Icc τ d, ‖q_lam lam t - y₁ t‖ ≤ ε_sub) →
      ‖(lam⁻¹ * ∫ s in τ..d, (f_lam lam s - f_star s)) - ∫ s in τ..d, Dx_f s (y₁ s)‖ ≤
        (2 * ε₁ * CK + L * ε_sub) * (P.t₁ - P.t₀))
    (hf_lam_int : ∀ {lam}, lam ∈ Ioo 0 δ_min → IntervalIntegrable (f_lam lam) volume P.t₀ P.t₁)
    (hf_star_int : IntervalIntegrable f_star volume P.t₀ P.t₁)
    (hf_split_t₀ : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s) =
      (∫ s in (τ - lam)..τ, (f_lam lam s - f_star s)) + ∫ s in τ..P.t₁, (f_lam lam s - f_star s))
    (hspike_τ_f : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in (τ - lam)..τ, (f_lam lam s - f_star s))
      (𝓝[>] 0) (𝓝 (P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ)))
    (h_jump_f : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in (τ + P.Δ - lam)..(τ + P.Δ),
        (f_lam lam s - f_star s)) (𝓝[>] 0)
      (𝓝 (P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
        P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ))))
    (hq_def : ∀ lam t, q_lam lam t = lam⁻¹ • (x_lam lam t - xStar t))
    (h_after_f : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
      P.f s (x_lam lam s) (y_lam lam s) (uStar s) (vStar s) = f_lam lam s)
    (hq_del_eq : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
      lam⁻¹ • (y_lam lam s - P.delayedState xStar (s - P.Δ)) = q_lam lam (s - P.Δ)) :
    IntervalIntegrable (fun s ↦ Dx_f s (y s)) volume τ P.t₁ ∧
    IsAlmostPiecewiseContinuousOn (fun s ↦ y (s - P.Δ)) (τ + P.Δ) P.t₁ ∧
    IntervalIntegrable (fun s ↦ Dy_f s (y (s - P.Δ))) volume (τ + P.Δ) P.t₁ ∧
    IntervalIntegrable ((Icc (τ + P.Δ) P.t₁).indicator
      (fun r ↦ Dy_f r (y (r - P.Δ)))) volume τ P.t₁ ∧
    Tendsto (fun lam ↦ lam⁻¹ * ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s)) (𝓝[>] 0)
      (𝓝 ((P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ) +
        (if τ + P.Δ < P.t₁ then
          P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
            P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ) else 0) +
        (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s)) := by
  have hDx_y2_int : IntervalIntegrable (fun s ↦ Dx_f s (y s)) volume (τ + P.Δ) P.t₁ :=
    ((hDx_apc.mono hlong (Icc_subset_Icc_left (by linarith [hτ.1]))).clm_apply
      (isAlmostPiecewiseContinuousOn_of_pc
        (isPiecewiseContinuousOn_of_continuousOn hy₂_cont))).intervalIntegrable hlong.le
  have hDx_y_int : IntervalIntegrable (fun s ↦ Dx_f s (y s)) volume τ P.t₁ := by
    have hp1 : IntervalIntegrable (fun s ↦ Dx_f s (y s)) volume τ (τ + P.Δ) := by
      refine hDx_y₁_int.congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by linarith)]
      filter_upwards [ae_ne_point (τ + P.Δ)] with s hsn hs_m
      exact congrArg (Dx_f s) (hy_on_Ico ⟨hs_m.1.le, hs_m.2.lt_of_ne hsn⟩).symm
    exact hp1.trans hDx_y2_int
  let m₂ : ℝ := min P.t₁ (τ + 2 * P.Δ)
  have hm₂_ge : τ + P.Δ < m₂ := lt_min hlong (by linarith)
  have hy_del_apc : IsAlmostPiecewiseContinuousOn (fun s ↦ y (s - P.Δ)) (τ + P.Δ) P.t₁ := by
    rcases (min_le_left P.t₁ (τ + 2 * P.Δ)).eq_or_lt with heq | hlt_m₂
    · refine (isAlmostPiecewiseContinuousOn_iff _ _ _).mpr ⟨fun s ↦ y₁ (s - P.Δ),
        isPiecewiseContinuousOn_of_continuousOn (hy₁_cont.comp
          (continuous_sub_right P.Δ).continuousOn fun s hs ↦ ⟨by linarith [hs.1],
            by linarith [hs.2, heq ▸ min_le_right P.t₁ (τ + 2 * P.Δ)]⟩),
        fun s hs ↦ hy_on_Ico ⟨by linarith [hs.1],
          by linarith [hs.2, heq ▸ min_le_right P.t₁ (τ + 2 * P.Δ)]⟩⟩
    · have hm₂_eq : m₂ = τ + 2 * P.Δ :=
        min_eq_right (le_of_not_ge fun hle ↦ hlt_m₂.ne (min_eq_left hle))
      have h1 : IsPiecewiseContinuousOn (fun s ↦ y₁ (s - P.Δ)) (τ + P.Δ) m₂ :=
        isPiecewiseContinuousOn_of_continuousOn (hy₁_cont.comp
          (continuous_sub_right P.Δ).continuousOn fun s hs ↦
            ⟨by linarith [hs.1], by have := hs.2.trans (min_le_right P.t₁ (τ + 2 * P.Δ)); linarith⟩)
      have h2 : IsPiecewiseContinuousOn (fun s ↦ y (s - P.Δ)) m₂ P.t₁ :=
        isPiecewiseContinuousOn_of_continuousOn (hy₂_cont.comp
          (continuous_sub_right P.Δ).continuousOn fun s hs ↦
            ⟨by linarith [hs.1, hm₂_eq], by linarith [hs.2, hΔ]⟩)
      refine (isAlmostPiecewiseContinuousOn_iff _ _ _).mpr
        ⟨fun s ↦ if s < m₂ then y₁ (s - P.Δ) else y (s - P.Δ),
          h1.piecewise_lt_split h2 ⟨hm₂_ge, hlt_m₂⟩, fun s hs ↦ ?_⟩
      by_cases hlt : s < m₂
      · dsimp only; rw [ite_eq_left hlt]
        exact hy_on_Ico ⟨by linarith [hs.1], by linarith [hm₂_eq, hlt]⟩
      · dsimp only; rw [ite_eq_right hlt]
  have hDy_y_int : IntervalIntegrable (fun s ↦ Dy_f s (y (s - P.Δ))) volume (τ + P.Δ) P.t₁ :=
    ((hDy_apc.mono hlong (Icc_subset_Icc_left (by linarith [hτ.1]))).clm_apply
      hy_del_apc).intervalIntegrable hlong.le
  have hDy_ind_int : IntervalIntegrable ((Icc (τ + P.Δ) P.t₁).indicator
      (fun r ↦ Dy_f r (y (r - P.Δ)))) volume τ P.t₁ :=
    intervalIntegrable_indicator_Icc_of_le (by linarith) hlong.le le_rfl hDy_y_int
  have hf_tail : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in τ..P.t₁, (f_lam lam s - f_star s))
      (𝓝[>] 0) (𝓝 ((P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
          P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)) +
        ((∫ s in τ..P.t₁, Dx_f s (y s)) +
          ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s))) := by
    have hrem_tend : Tendsto (fun lam ↦
        ((lam⁻¹ * ∫ s in τ..(τ + P.Δ - lam), (f_lam lam s - f_star s)) +
          lam⁻¹ * ∫ s in (τ + P.Δ)..P.t₁, (f_lam lam s - f_star s)) -
        ((∫ s in τ..P.t₁, Dx_f s (y s)) +
          ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s))
        (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let C_f : ℝ := max 1 (4 * CK + 3 * L) * max 1 (P.t₁ - P.t₀)
      let ε₁ := ε / (4 * C_f)
      obtain ⟨δ_eq, hδ_eq, herr⟩ := hf_fo_err ε₁ (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ_min, Ioo_mem_nhdsGT (div_pos hδ_eq hCK),
        Ioo_mem_nhdsGT (div_pos hε (by positivity : 0 < 4 * L * (CK + 2 * B_y))),
        hbefore_unif ε₁ (by positivity),
        (Metric.tendstoUniformlyOn_iff.mp hunif_long) ε₁ (by positivity)]
        with lam hlam hlam_δ hlam_ind hbef_unif hlong_ball
      have hCK_lt : CK * lam < δ_eq := by rw [mul_comm]; exact (lt_div_iff₀ hCK).mp hlam_δ.2
      have hbd1 := hf_before_bound hlam (by positivity) (by positivity)
        (fun s hs x₁ y₁' hx₁ hy₁' ↦ herr hlam hs hCK_lt hx₁ hy₁') (by linarith [hlam_Δ hlam])
        (show τ + P.Δ - lam ≤ b₁ by linarith [hlam.1, hb₁_eq]) le_rfl
        fun t ht_m ↦ (hbef_unif (τ + P.Δ - lam) (by linarith [hlam_Δ hlam])
          (show τ + P.Δ - lam ≤ b₁ by linarith [hlam.1, hb₁_eq]) le_rfl t ht_m).le
      have h_split_Dx : ∫ s in τ..P.t₁, Dx_f s (y s) =
          (∫ s in τ..(τ + P.Δ - lam), Dx_f s (y₁ s)) +
          (∫ s in (τ + P.Δ - lam)..(τ + P.Δ), Dx_f s (y₁ s)) +
          ∫ s in (τ + P.Δ)..P.t₁, Dx_f s (y s) := by
        have h12 := intervalIntegral.integral_add_adjacent_intervals
          (hDx_y_int.mono_set (sub_uIcc_of_le (a := τ) (b := P.t₁) (c := τ) (d := τ + P.Δ - lam)
            le_rfl (by linarith [hlam_Δ hlam]) (by linarith [hlam.1, hlong])))
          (hDx_y_int.mono_set (sub_uIcc_of_le (a := τ) (b := P.t₁) (c := τ + P.Δ - lam)
            (d := τ + P.Δ) (by linarith [hlam_Δ hlam]) (by linarith [hlam.1]) hlong.le))
        have h123 := intervalIntegral.integral_add_adjacent_intervals
          (hDx_y_int.mono_set (sub_uIcc_of_le (a := τ) (b := P.t₁) (c := τ) (d := τ + P.Δ)
            le_rfl (by linarith) hlong.le))
          (hDx_y_int.mono_set (sub_uIcc_of_le (a := τ) (b := P.t₁) (c := τ + P.Δ) (d := P.t₁)
            (by linarith) hlong.le le_rfl))
        have hc1 : ∫ s in τ..(τ + P.Δ - lam), Dx_f s (y s) =
            ∫ s in τ..(τ + P.Δ - lam), Dx_f s (y₁ s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le (by linarith [hlam_Δ hlam])] at hs
            exact congrArg (Dx_f s) (hy_on_Ico ⟨hs.1, by linarith [hs.2, hlam.1]⟩)
        have hc2 : ∫ s in (τ + P.Δ - lam)..(τ + P.Δ), Dx_f s (y s) =
            ∫ s in (τ + P.Δ - lam)..(τ + P.Δ), Dx_f s (y₁ s) :=
          intervalIntegral.integral_congr_ae (by
            filter_upwards [ae_ne_point (τ + P.Δ)] with s hsn hs_m
            rw [uIoc_of_le (by linarith [hlam.1] : τ + P.Δ - lam ≤ τ + P.Δ)] at hs_m
            exact congrArg (Dx_f s)
              (hy_on_Ico ⟨by linarith [hs_m.1, hlam_Δ hlam], hs_m.2.lt_of_ne hsn⟩))
        rw [← hc1, ← hc2, h12, h123]
      have h_split_Dy : ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator
          (fun r ↦ Dy_f r (y (r - P.Δ))) s = ∫ s in (τ + P.Δ)..P.t₁, Dy_f s (y (s - P.Δ)) :=
        intervalIntegral_indicator_Icc_eq_of_subset (by linarith) hlong.le le_rfl
      have hbd2 : ‖(lam⁻¹ * ∫ s in (τ + P.Δ)..P.t₁, (f_lam lam s - f_star s)) -
          ((∫ s in (τ + P.Δ)..P.t₁, Dx_f s (y s)) +
            ∫ s in (τ + P.Δ)..P.t₁, Dy_f s (y (s - P.Δ)))‖ ≤
          (2 * ε₁ * CK + 2 * L * ε₁) * (P.t₁ - P.t₀) + L * (CK + B_y) * lam := by
        have hi_f2 : IntervalIntegrable (fun s ↦ lam⁻¹ * (f_lam lam s - f_star s))
            volume (τ + P.Δ) P.t₁ :=
          (((hf_lam_int hlam).sub hf_star_int).mono_set
            (sub_uIcc_of_le (by linarith [hτ.1]) hlong.le le_rfl)).const_mul lam⁻¹
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hDx_y2_int hDy_y_int,
          ← intervalIntegral.integral_sub hi_f2 (hDx_y2_int.add hDy_y_int)]
        let ind_f : ℝ → ℝ :=
          (Ico (τ + 2 * P.Δ - lam) (τ + 2 * P.Δ)).indicator (fun _ ↦ CK + B_y)
        have hint_le : ‖∫ s in (τ + P.Δ)..P.t₁, (lam⁻¹ * (f_lam lam s - f_star s) -
              (Dx_f s (y s) + Dy_f s (y (s - P.Δ))))‖ ≤
            ∫ s in (τ + P.Δ)..P.t₁, ((2 * ε₁ * CK + 2 * L * ε₁) + L * ind_f s) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hlong.le ?_
            (intervalIntegrable_const.add (intervalIntegrable_indicator_const.const_mul L))
          filter_upwards [ae_ne_point P.t₁] with s hsp hs
          have hs_2 : s ∈ Icc (τ + P.Δ) P.t₁ := ⟨hs.1.le, hs.2⟩
          have hs_t₀₁ : s ∈ Ico P.t₀ P.t₁ := ⟨by linarith [hτ.1, hs_2.1], hs.2.lt_of_ne hsp⟩
          have hrem := herr hlam hs_t₀₁ hCK_lt (hx_bd_all lam hlam s (Ico_subset_Icc_self hs_t₀₁))
            (hy_lam_bd hlam s (Ico_subset_Icc_self hs_t₀₁))
          rw [← hq_def lam s, hq_del_eq hs_2.1, h_after_f hs_2.1] at hrem
          have h1_bd : ‖q_lam lam s - y s‖ ≤ ε₁ := by
            have := hlong_ball s hs_2; rw [dist_comm, dist_eq_norm] at this; exact this.le
          have hdel_bd := hdel_bd_gen (b_prev := P.t₁) hlam (by positivity)
            (fun z hz ↦ (hbef_unif _ (by linarith [hlam_Δ hlam])
              (show τ + P.Δ - lam ≤ b₁ by linarith [hlam.1, hb₁_eq]) le_rfl z hz).le)
            (fun z hz ↦ (by simpa [dist_comm, dist_eq_norm] using (hlong_ball z hz).le))
            hs_2.1 (by linarith [hs_2.2]) hs_2.2
          have hstep := delayed_step_integrand_le hrem (hbd_fx s hs_t₀₁)
            (hbd_fy s hs_t₀₁) hL.le h1_bd hdel_bd
          rw [smul_eq_mul] at hstep; linarith
        have hint_ind : L * ∫ s in (τ + P.Δ)..P.t₁, ind_f s ≤ L * (CK + B_y) * lam :=
          (mul_le_mul_of_nonneg_left (intervalIntegral_indicator_Ico_const_le hlong.le
            (by linarith [hlam.1]) (by positivity)) hL.le).trans_eq (by ring)
        have hint_eq : ∫ s in (τ + P.Δ)..P.t₁, ((2 * ε₁ * CK + 2 * L * ε₁) + L * ind_f s) =
            (2 * ε₁ * CK + 2 * L * ε₁) * (P.t₁ - (τ + P.Δ)) +
              L * ∫ s in (τ + P.Δ)..P.t₁, ind_f s := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
              (intervalIntegrable_indicator_const.const_mul L),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
          dsimp only [ind_f]; ring
        have hrt : P.t₁ - (τ + P.Δ) ≤ P.t₁ - P.t₀ := by linarith [hτ.1]
        linarith [hint_le.trans_eq hint_eq, hint_ind,
          mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 2 * ε₁ * CK + 2 * L * ε₁)]
      have hbd3 : ‖∫ s in (τ + P.Δ - lam)..(τ + P.Δ), Dx_f s (y₁ s)‖ ≤ L * B_y * lam := by
        refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith [hlam.1]) ?_
          (intervalIntegrable_const (μ := volume) (a := τ + P.Δ - lam)
            (b := τ + P.Δ) (c := L * B_y))).trans_eq (by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
        filter_upwards [ae_ne_point (τ + P.Δ)] with s hsn hs_m
        have hs_Ico : s ∈ Ico τ (τ + P.Δ) :=
          ⟨by linarith [hs_m.1, hlam_Δ hlam], hs_m.2.lt_of_ne hsn⟩
        have hy_bd_s : ‖y₁ s‖ ≤ B_y := by
          rw [← hy_on_Ico hs_Ico]; exact hBy_bd s ⟨hs_Ico.1, hs_Ico.2.le.trans hlong.le⟩
        exact ((Dx_f s).le_opNorm _).trans (mul_le_mul
          (hbd_fx s ⟨hτ.1.le.trans hs_Ico.1, hs_Ico.2.trans hlong⟩) hy_bd_s (norm_nonneg _) hL.le)
      let d₁ := (lam⁻¹ * ∫ s in τ..(τ + P.Δ - lam), (f_lam lam s - f_star s)) -
        ∫ s in τ..(τ + P.Δ - lam), Dx_f s (y₁ s)
      let d₂ := (lam⁻¹ * ∫ s in (τ + P.Δ)..P.t₁, (f_lam lam s - f_star s)) -
        ((∫ s in (τ + P.Δ)..P.t₁, Dx_f s (y s)) + ∫ s in (τ + P.Δ)..P.t₁, Dy_f s (y (s - P.Δ)))
      let d₃ := ∫ s in (τ + P.Δ - lam)..(τ + P.Δ), Dx_f s (y₁ s)
      have htri : |((lam⁻¹ * ∫ s in τ..(τ + P.Δ - lam), (f_lam lam s - f_star s)) +
            lam⁻¹ * ∫ s in (τ + P.Δ)..P.t₁, (f_lam lam s - f_star s)) -
          (((∫ s in τ..(τ + P.Δ - lam), Dx_f s (y₁ s)) +
            ∫ s in (τ + P.Δ - lam)..(τ + P.Δ), Dx_f s (y₁ s)) +
            (∫ s in (τ + P.Δ)..P.t₁, Dx_f s (y s)) +
            ∫ s in (τ + P.Δ)..P.t₁, Dy_f s (y (s - P.Δ)))| ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ := by
        have hsub : ((lam⁻¹ * ∫ s in τ..(τ + P.Δ - lam), (f_lam lam s - f_star s)) +
            lam⁻¹ * ∫ s in (τ + P.Δ)..P.t₁, (f_lam lam s - f_star s)) -
          (((∫ s in τ..(τ + P.Δ - lam), Dx_f s (y₁ s)) +
            ∫ s in (τ + P.Δ - lam)..(τ + P.Δ), Dx_f s (y₁ s)) +
            (∫ s in (τ + P.Δ)..P.t₁, Dx_f s (y s)) +
            ∫ s in (τ + P.Δ)..P.t₁, Dy_f s (y (s - P.Δ))) = d₁ + d₂ - d₃ := by
          dsimp only [d₁, d₂, d₃]; ring
        simp only [Real.norm_eq_abs] at *; rw [hsub]
        exact (abs_sub (d₁ + d₂) d₃).trans (add_le_add (abs_add_le d₁ d₂) le_rfl)
      rw [dist_zero_right, Real.norm_eq_abs, h_split_Dx, h_split_Dy]
      have hCf_pos : 0 < C_f := by positivity
      have hA : (4 * ε₁ * CK + 3 * L * ε₁) * (P.t₁ - P.t₀) ≤ ε / 4 := calc
        (4 * ε₁ * CK + 3 * L * ε₁) * (P.t₁ - P.t₀) =
            ε₁ * ((4 * CK + 3 * L) * (P.t₁ - P.t₀)) := by ring
        _ ≤ ε₁ * C_f := mul_le_mul_of_nonneg_left
            (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by linarith) (by positivity))
            (by positivity)
        _ = ε / 4 := by dsimp only [ε₁]; field_simp [hCf_pos.ne']
      have hB : L * (CK + 2 * B_y) * lam < ε / 4 :=
        (mul_lt_mul_of_pos_left hlam_ind.2 (by positivity)).trans_eq
          (by field_simp [hL.ne', (by positivity : 0 < CK + 2 * B_y).ne'])
      linarith [htri, hbd1, hbd2, hbd3]
    refine (h_jump_f.add (by
      simpa only [zero_add] using (hrem_tend.add (tendsto_const_nhds (x :=
        (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator
          (fun r ↦ Dy_f r (y (r - P.Δ))) s))).congr (fun _ ↦ sub_add_cancel _ _))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
    have hi_d := (hf_lam_int hlam).sub hf_star_int
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (sub_uIcc_of_le (a := P.t₀) (b := P.t₁) (c := τ) (d := τ + P.Δ - lam)
        hτ.1.le (by linarith [hΔ, hlam_Δ hlam]) (by linarith [hlam.1, hlong])))
      (hi_d.mono_set (sub_uIcc_of_le (a := P.t₀) (b := P.t₁) (c := τ + P.Δ - lam) (d := τ + P.Δ)
        (by linarith [hτ.1, hΔ, hlam_Δ hlam]) (by linarith [hlam.1]) hlong.le))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (sub_uIcc_of_le (a := P.t₀) (b := P.t₁) (c := τ) (d := τ + P.Δ)
        hτ.1.le (by linarith [hΔ]) hlong.le))
      (hi_d.mono_set (sub_uIcc_of_le (a := P.t₀) (b := P.t₁) (c := τ + P.Δ) (d := P.t₁)
        (by linarith [hτ.1, hΔ]) hlong.le le_rfl))
    rw [← h123, ← h12]; ring
  have hf_all : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s))
      (𝓝[>] 0) (𝓝 ((P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ) +
        (if τ + P.Δ < P.t₁ then
          P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
            P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ) else 0) +
        (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s)) := by
    rw [ite_eq_left hlong, add_assoc, add_assoc]
    refine (hspike_τ_f.add hf_tail).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
    rw [hf_split_t₀ hlam, mul_add]
  exact ⟨hDx_y_int, hy_del_apc, hDy_y_int, hDy_ind_int, hf_all⟩

private lemma retarded_pmp_long_adj {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : RetardedControlProblem E X)
    (hΔ : 0 < P.Δ) {xStar p : ℝ → E} {uStar : ℝ → X} {v : X} {τ : ℝ}
    (hτ : τ ∈ Ioo P.t₀ P.t₁) (hlong : τ + P.Δ < P.t₁)
    (A_lin B_lin : ℝ → E →L[ℝ] E) (Dx_f Dy_f : ℝ → E →L[ℝ] ℝ)
    (y y₁ : ℝ → E) (hp_pc1 : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hy₁_pc1 : TauCeti.IsPiecewiseC1On y₁ τ (τ + P.Δ))
    {Fy₁ : Finset ℝ}
    (hFy₁_ode : ∀ t ∈ Ioo τ (τ + P.Δ) \ (Fy₁ : Set ℝ), HasDerivAt y₁ (A_lin t (y₁ t)) t)
    (hy₂_pc1 : TauCeti.IsPiecewiseC1On y (τ + P.Δ) P.t₁)
    (hy₂_start : y (τ + P.Δ) = y₁ (τ + P.Δ) +
      (P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
       P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)))
    {Fy₂ : Finset ℝ}
    (hFy₂_ode : ∀ t ∈ Ioo (τ + P.Δ) P.t₁ \ (Fy₂ : Set ℝ),
      HasDerivAt y (A_lin t (y t) + B_lin t (y (t - P.Δ))) t)
    (hy_on_Ico : EqOn y y₁ (Ico τ (τ + P.Δ)))
    (hB_apc : IsAlmostPiecewiseContinuousOn B_lin P.t₀ P.t₁)
    (_hAB_y₂_int : IntervalIntegrable (fun s ↦ A_lin s (y s) + B_lin s (y (s - P.Δ)))
      volume (τ + P.Δ) P.t₁)
    (hDx_y_int : IntervalIntegrable (fun s ↦ Dx_f s (y s)) volume τ P.t₁)
    (hy_del_apc : IsAlmostPiecewiseContinuousOn (fun s ↦ y (s - P.Δ)) (τ + P.Δ) P.t₁)
    (hDy_y_int : IntervalIntegrable (fun s ↦ Dy_f s (y (s - P.Δ))) volume (τ + P.Δ) P.t₁)
    (hDy_ind_int : IntervalIntegrable ((Icc (τ + P.Δ) P.t₁).indicator
      (fun r ↦ Dy_f r (y (r - P.Δ)))) volume τ P.t₁)
    (h_ode_p : ∀ᵐ s ∂volume.restrict (Icc τ P.t₁),
      HasDerivAt p (P.retardedAdjointRHS xStar uStar p s) s)
    (hadj_x_inner : ∀ s ∈ Icc P.t₀ P.t₁, ∀ v_e : E,
      ⟪-gradient (fun z ↦ P.retardedPontryagin s z (P.delayedState xStar (s - P.Δ))
        (uStar s) (P.delayedControl uStar (s - P.Δ)) (p s)) (xStar s), v_e⟫ =
        -⟪p s, A_lin s v_e⟫ + Dx_f s v_e)
    (hadj_y_inner : ∀ s ∈ Icc P.t₀ (P.t₁ - P.Δ), ∀ v_e : E,
      ⟪-gradient (fun z ↦ P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) z
        (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) (xStar s), v_e⟫ =
        -⟪p (s + P.Δ), B_lin (s + P.Δ) v_e⟫ + Dy_f (s + P.Δ) v_e) :
    ⟪p P.t₁, y P.t₁⟫ - ⟪p τ, y₁ τ⟫ -
      (if τ + P.Δ < P.t₁ then ⟪p (τ + P.Δ),
        P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
          P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)⟫ else 0) =
      (∫ s in τ..P.t₁, Dx_f s (y s)) +
        ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s := by
  rw [ite_eq_left hlong]
  have hp_1 := hp_pc1.mono (sub_uIcc_of_le hτ.1.le (by linarith) hlong.le)
  have hp_2 := hp_pc1.mono (sub_uIcc_of_le (by linarith [hτ.1]) hlong.le le_rfl)
  have hode_1 : ∀ᵐ s ∂volume.restrict (Icc τ (τ + P.Δ)),
      HasDerivAt p (P.retardedAdjointRHS xStar uStar p s) s := by
    rw [ae_restrict_iff' measurableSet_Icc] at h_ode_p ⊢
    filter_upwards [h_ode_p] with s hs hm; exact hs ⟨hm.1, hm.2.trans hlong.le⟩
  have hode_2 : ∀ᵐ s ∂volume.restrict (Icc (τ + P.Δ) P.t₁),
      HasDerivAt p (P.retardedAdjointRHS xStar uStar p s) s := by
    rw [ae_restrict_iff' measurableSet_Icc] at h_ode_p ⊢
    filter_upwards [h_ode_p] with s hs hm; exact hs ⟨by linarith [hm.1], hm.2⟩
  have hdy_1 : ∀ᵐ s ∂volume.restrict (Icc τ (τ + P.Δ)), HasDerivAt y₁ (A_lin s (y₁ s)) s :=
    ae_hasDerivAt_of_finset hFy₁_ode
  have hdy_2 : ∀ᵐ s ∂volume.restrict (Icc (τ + P.Δ) P.t₁),
      HasDerivAt y (A_lin s (y s) + B_lin s (y (s - P.Δ))) s := ae_hasDerivAt_of_finset hFy₂_ode
  have hibp1 := intervalIntegral_inner_deriv_eq_sub_pc1 (by linarith) hp_1 hy₁_pc1 hode_1 hdy_1
  have hibp2 := intervalIntegral_inner_deriv_eq_sub_pc1 hlong.le hp_2 hy₂_pc1 hode_2 hdy_2
  have hp_cont_2 : ContinuousOn p (Icc (τ + P.Δ) P.t₁) := uIcc_of_le hlong.le ▸ hp_2.continuousOn
  have hPB_int_2 : IntervalIntegrable (fun s ↦ ⟪p s, B_lin s (y (s - P.Δ))⟫)
      volume (τ + P.Δ) P.t₁ := by
    have hp_apc := isAlmostPiecewiseContinuousOn_of_pc
      (isPiecewiseContinuousOn_of_continuousOn hp_cont_2)
    have hBy_apc := (hB_apc.mono hlong
      (Icc_subset_Icc_left (by linarith [hτ.1]))).clm_apply hy_del_apc
    exact ((hp_apc.prodMk hBy_apc).comp_continuous continuous_inner).intervalIntegrable hlong.le
  have h_diff_ind_2 : IntervalIntegrable
      (fun s ↦ ⟪p s, B_lin s (y (s - P.Δ))⟫ - Dy_f s (y (s - P.Δ))) volume (τ + P.Δ) P.t₁ :=
    hPB_int_2.sub hDy_y_int
  have h_ind_A : IntervalIntegrable ((Icc (τ + P.Δ) P.t₁).indicator
      (fun s ↦ ⟪p s, B_lin s (y (s - P.Δ))⟫ - Dy_f s (y (s - P.Δ)))) volume τ P.t₁ :=
    intervalIntegrable_indicator_Icc_of_le (by linarith [hΔ]) hlong.le le_rfl h_diff_ind_2
  have h_ind_B : IntervalIntegrable ((Icc τ (P.t₁ - P.Δ)).indicator
      (fun s ↦ ⟪p (s + P.Δ), B_lin (s + P.Δ) (y s)⟫ - Dy_f (s + P.Δ) (y s))) volume τ P.t₁ := by
    have h_comp := h_diff_ind_2.comp_add_right P.Δ
    simp only [add_sub_cancel_right] at h_comp
    exact intervalIntegrable_indicator_Icc_of_le le_rfl (by linarith) (by linarith [hΔ]) h_comp
  let corr : ℝ → ℝ := fun s ↦
    (Icc (τ + P.Δ) P.t₁).indicator
      (fun r ↦ ⟪p r, B_lin r (y (r - P.Δ))⟫ - Dy_f r (y (r - P.Δ))) s -
    (Icc τ (P.t₁ - P.Δ)).indicator
      (fun r ↦ ⟪p (r + P.Δ), B_lin (r + P.Δ) (y r)⟫ - Dy_f (r + P.Δ) (y r)) s
  have h_zero_shift : ∫ s in τ..P.t₁, corr s = 0 := by
    rw [intervalIntegral.integral_sub h_ind_A h_ind_B]
    have heq := intervalIntegral_indicator_shift_eq (Δ := P.Δ) hτ.2.le
      (Icc_subset_Icc_left (by linarith [hΔ])) (Icc_subset_Icc_right (by linarith [hΔ]))
      (fun s ↦ ⟪p s, B_lin s (y (s - P.Δ))⟫ - Dy_f s (y (s - P.Δ)))
    simp only [add_sub_cancel_right] at heq; rw [heq, sub_self]
  have hadj_pt : ∀ s ∈ Icc τ P.t₁,
      ⟪P.retardedAdjointRHS xStar uStar p s, y s⟫ + ⟪p s, A_lin s (y s)⟫ +
        (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ ⟪p r, B_lin r (y (r - P.Δ))⟫) s =
      Dx_f s (y s) +
        (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s + corr s := by
    intro s hs
    have hs_cc : s ∈ Icc P.t₀ P.t₁ := ⟨hτ.1.le.trans hs.1, hs.2⟩
    rw [RetardedControlProblem.retardedAdjointRHS_apply, inner_sub_left, hadj_x_inner s hs_cc (y s)]
    dsimp only [corr]
    by_cases hm : s ∈ Icc P.t₀ (P.t₁ - P.Δ)
    · have hm' : s ∈ Icc τ (P.t₁ - P.Δ) := ⟨hs.1, hm.2⟩
      have hy_adj := hadj_y_inner s hm (y s)
      rw [inner_neg_left] at hy_adj
      have hy_pos : ⟪gradient (fun z ↦ P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) z
          (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) (xStar s), y s⟫ =
          ⟪p (s + P.Δ), B_lin (s + P.Δ) (y s)⟫ - Dy_f (s + P.Δ) (y s) := by linarith
      rw [indicator_of_mem hm, indicator_of_mem hm', hy_pos]
      by_cases h₂ : s ∈ Icc (τ + P.Δ) P.t₁ <;>
        [simp only [indicator_of_mem h₂]; simp only [indicator_of_notMem h₂]] <;> ring
    · have hm' : s ∉ Icc τ (P.t₁ - P.Δ) := fun h ↦ hm ⟨hs_cc.1, h.2⟩
      rw [indicator_of_notMem hm, indicator_of_notMem hm']
      by_cases h₂ : s ∈ Icc (τ + P.Δ) P.t₁ <;>
        [simp only [indicator_of_mem h₂, inner_zero_left];
          simp only [indicator_of_notMem h₂, inner_zero_left]] <;> ring
  have h_lhs1 : ∫ s in τ..(τ + P.Δ),
      (⟪P.retardedAdjointRHS xStar uStar p s, y₁ s⟫ + ⟪p s, A_lin s (y₁ s)⟫) =
      ∫ s in τ..(τ + P.Δ), (Dx_f s (y s) +
        (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s + corr s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_point (τ + P.Δ)] with s hsn hs_m
    rw [uIoc_of_le (by linarith)] at hs_m
    have hs_Ico : s ∈ Ico τ (τ + P.Δ) := ⟨hs_m.1.le, hs_m.2.lt_of_ne hsn⟩
    have hnot : s ∉ Icc (τ + P.Δ) P.t₁ := fun hm ↦ hs_Ico.2.not_ge hm.1
    have hpt := hadj_pt s ⟨hs_Ico.1, hs_Ico.2.le.trans hlong.le⟩
    conv_lhs at hpt => rw [hy_on_Ico hs_Ico]
    rw [indicator_of_notMem hnot, add_zero] at hpt; exact hpt
  have h_lhs2 : ∫ s in (τ + P.Δ)..P.t₁,
      (⟪P.retardedAdjointRHS xStar uStar p s, y s⟫ +
        ⟪p s, A_lin s (y s) + B_lin s (y (s - P.Δ))⟫) =
      ∫ s in (τ + P.Δ)..P.t₁, (Dx_f s (y s) +
        (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s + corr s) := by
    refine intervalIntegral.integral_congr fun s hs_m ↦ ?_
    rw [uIcc_of_le hlong.le] at hs_m
    have hpt := hadj_pt s ⟨by linarith [hs_m.1], hs_m.2⟩
    rw [indicator_of_mem hs_m] at hpt; rw [inner_add_right, ← add_assoc, hpt]
  have hsum_int : IntervalIntegrable (fun s ↦ Dx_f s (y s) +
      (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s + corr s) volume τ P.t₁ :=
    (hDx_y_int.add hDy_ind_int).add (h_ind_A.sub h_ind_B)
  have h_adj_sum := intervalIntegral.integral_add_adjacent_intervals
    (hsum_int.mono_set (sub_uIcc_of_le le_rfl (by linarith) hlong.le))
    (hsum_int.mono_set (sub_uIcc_of_le (by linarith) hlong.le le_rfl))
  have h_split_all : ∫ s in τ..P.t₁, (Dx_f s (y s) +
      (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s + corr s) =
      (∫ s in τ..P.t₁, Dx_f s (y s)) +
      ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s := by
    rw [intervalIntegral.integral_add (hDx_y_int.add hDy_ind_int) (h_ind_A.sub h_ind_B),
      intervalIntegral.integral_add hDx_y_int hDy_ind_int, h_zero_shift, add_zero]
  rw [← h_split_all, ← h_adj_sum, ← h_lhs1, ← h_lhs2, hibp1, hibp2, hy₂_start, inner_add_right]
  ring

/-- **Pontryagin's Maximum Principle for retarded optimal control problems** (`SatzRetPMP`,
`4-2-PMP.tex:53-80`): if `t₀ < t₁`, `0 < Δ`, and `(xStar, uStar)` is a strong local minimum
satisfying Lipschitz tube regularity `IsLipRegular P xStar`, then there exists a piecewise `C¹`
adjoint trajectory `p` on `[t₀, t₁]` satisfying (a) the retarded adjoint equation a.e. on
`[t₀, t₁]`, (b) `p(t₁) = -∇ S(xStar(t₁))`, and (c) the coupled maximum condition at all points in
`Ioo t₀ t₁` outside a finite set (and hence a.e. on `[t₀, t₁]`). -/
theorem retarded_pontryagin_maximum_principle {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    (P : RetardedControlProblem E X) (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    {xStar : ℝ → E} {uStar : ℝ → X} (hmin : P.IsStrongLocalMin xStar uStar)
    (hlip : P.IsLipRegular xStar) :
    ∃ p : ℝ → E, TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
      (∀ᵐ t ∂volume.restrict (Icc P.t₀ P.t₁), deriv p t = P.retardedAdjointRHS xStar uStar p t) ∧
      p P.t₁ = -gradient P.S (xStar P.t₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc P.t₀ P.t₁), P.IsRetardedPMPMaximum xStar uStar p t) := by
  classical
  have hae_ne : ∀ a : ℝ, ∀ᵐ s ∂volume, s ≠ a := ae_ne_point
  have hsub_uIcc : ∀ {a b c d : ℝ}, a ≤ c → c ≤ d → d ≤ b → uIcc c d ⊆ uIcc a b :=
    fun h1 h2 h3 ↦ sub_uIcc_of_le h1 h2 h3
  obtain ⟨hadm, ε_min, hε_min, hmin_prop⟩ := (P.isStrongLocalMin_iff xStar uStar).mp hmin
  have hadm_copy := hadm
  obtain ⟨hx_pc1, hu_pc, hu_maps, hu₀_mem, hx₀, F_x, hFx_sub, hFx_ode⟩ :=
    (P.isAdmissible_iff xStar uStar).mp hadm
  obtain ⟨γ, hlip_w⟩ := (P.isLipRegular_iff xStar).mp hlip
  obtain ⟨hγ, hf_cont, hφ_cont, hdiff, hfx_cont, hfy_cont, hφx_cont, hφy_cont, hS_diff⟩ :=
    (P.isLipRegularWith_iff xStar γ).mp hlip_w
  obtain ⟨p, hp_pc1, hp_t₁, ⟨F_p, hFp_sub, hFp_ode⟩, hp_ae, _⟩ :=
    existsUnique_retarded_adjoint P ht hΔ hadm_copy hlip
  have hx_cont : ContinuousOn xStar (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  have hy_cont := P.continuousOn_delayedState_sub hx_cont hx₀ hΔ.le
  have href_int := hadm_copy.integral_eq ht.le
  let γ₀ : ℝ := min (γ / 2) (ε_min / 2)
  have hγ₀ : 0 < γ₀ := lt_min (half_pos hγ) (half_pos hε_min)
  have hγ₀_lt : γ₀ < γ := (min_le_left _ _).trans_lt (half_lt_self hγ)
  have hγ₀_eps : γ₀ < ε_min := (min_le_right _ _).trans_lt (half_lt_self hε_min)
  let S_u : Finset ℝ := hu_pc.choose
  let F_bad : Finset ℝ := S_u ∪ S_u.image (· + P.Δ) ∪ S_u.image (· - P.Δ) ∪
    {P.t₀ + P.Δ, P.t₁ - P.Δ}
  suffices hpt : ∀ τ ∈ Ioo P.t₀ P.t₁ \ (F_bad : Set ℝ), P.IsRetardedPMPMaximum xStar uStar p τ by
    refine ⟨p, hp_pc1, hp_ae, hp_t₁, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hzero : volume ((F_bad : Set ℝ) ∪ ({P.t₀, P.t₁} : Set ℝ)) = 0 :=
      (F_bad.finite_toSet.union (Set.toFinite {P.t₀, P.t₁})).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with t ht_not ht_mem
    exact hpt t ⟨⟨ht_mem.1.lt_of_ne' fun h ↦ ht_not (Or.inr (by simp [h])),
      ht_mem.2.lt_of_ne fun h ↦ ht_not (Or.inr (by simp [h]))⟩, fun h ↦ ht_not (Or.inl h)⟩
  intro τ hτ_mem
  rw [RetardedControlProblem.isRetardedPMPMaximum_iff]
  intro v hv_mem
  have hτ : τ ∈ Ioo P.t₀ P.t₁ := hτ_mem.1
  have hτ_not : τ ∉ (F_bad : Set ℝ) := hτ_mem.2
  have hu_cont_τ : ContinuousAt uStar τ := hu_pc.continuousAt_compl hτ fun h ↦ hτ_not
    (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h))))))
  let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
  have hv_apc : IsAlmostPiecewiseContinuousOn vStar P.t₀ P.t₁ :=
    isAlmostPiecewiseContinuousOn_delayedControl P hu_pc ht hΔ
  have hv_cont_τ : ContinuousAt vStar τ := by
    have hne : τ ≠ P.t₀ + P.Δ := fun h ↦ hτ_not (by simp [F_bad, h])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact continuousAt_const.congr (by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact (P.delayedControl_of_lt (by linarith [mem_Iio.mp hs])).symm)
    · have hnot_sub : τ - P.Δ ∉ S_u := fun h ↦ hτ_not <|
        Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_image.mpr ⟨τ - P.Δ, h, by ring⟩))))))
      exact ((hu_pc.continuousAt_compl ⟨by linarith, by linarith [hτ.2]⟩ hnot_sub).comp
        (continuous_id.sub continuous_const).continuousAt (x := τ)).congr (by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          exact (P.delayedControl_of_ge (s := s - P.Δ) (by linarith [mem_Ioi.mp hs])).symm)
  let w₀ : ℝ → X × X := fun s ↦ (uStar s, vStar s)
  let w₁ : ℝ → X × X := fun s ↦ (v, vStar s)
  let w₂ : ℝ → X × X := fun s ↦ (uStar s, v)
  have hw₀_apc : IsAlmostPiecewiseContinuousOn w₀ P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_of_pc hu_pc).prodMk hv_apc
  have hw₁_apc : IsAlmostPiecewiseContinuousOn w₁ P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_const v _ _).prodMk hv_apc
  have hw₂_apc : IsAlmostPiecewiseContinuousOn w₂ P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_of_pc hu_pc).prodMk (isAlmostPiecewiseContinuousOn_const v _ _)
  obtain ⟨M, L, hM, hL, hb_φ, hbd_all, hlip_φ₀, heq_derivs⟩ :=
    exists_retarded_tube_bounds P ht hΔ hx_cont hx₀ hu_pc hγ₀ hγ₀_lt hlip_w v
  have hτ_ne_delay : τ + P.Δ ≠ P.t₁ := fun h ↦ hτ_not <|
    Finset.mem_union.mpr (.inr (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
      (by linarith)))))
  obtain ⟨CK, δ_min, hCK, hδ_min, hlam_props, x_lam, hx_adm, hx_eq0, hx_bd_all⟩ :=
    exists_needle_state_retarded P ht hΔ hadm_copy hγ₀ hγ₀_lt hlip_w hτ hτ_ne_delay hv_mem
      hu_cont_τ hM hL hb_φ (fun s hs x y hx hy ↦
        ⟨(hbd_all s hs x y hx hy).1, (hbd_all s hs x y hx hy).2.1,
          (hbd_all s hs x y hx hy).2.2.1⟩) hlip_φ₀
  let u_lam : ℝ → ℝ → X := retardedNeedle uStar τ v
  let v_lam : ℝ → ℝ → X := fun lam s ↦ P.delayedControl (u_lam lam) (s - P.Δ)
  let A_lin : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun z ↦ P.φ t z
    (P.delayedState xStar (t - P.Δ)) (uStar t) (vStar t)) (xStar t)
  let B_lin : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun z ↦ P.φ t (xStar t) z
    (uStar t) (vStar t)) (P.delayedState xStar (t - P.Δ))
  have hA_apc : IsAlmostPiecewiseContinuousOn A_lin P.t₀ P.t₁ :=
    isAlmostPiecewiseContinuousOn_lipTube_comp P hφx_cont hx_cont hy_cont hw₀_apc
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩
  have hB_apc : IsAlmostPiecewiseContinuousOn B_lin P.t₀ P.t₁ :=
    isAlmostPiecewiseContinuousOn_lipTube_comp P hφy_cont hx_cont hy_cont hw₀_apc
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩
  obtain ⟨y, y₁, hy₁_pc1, hy₁_τ, ⟨Fy₁, _, hFy₁_ode⟩, hy_on_Ico, hy_short, hy_long,
      _, B_y, hBy_pos, hBy_bd⟩ :=
    exists_varSol_retarded P ht hΔ xStar uStar hτ hτ_ne_delay v hA_apc hB_apc
  let Dx_f : ℝ → E →L[ℝ] ℝ := fun t ↦ fderiv ℝ (fun z ↦ P.f t z
    (P.delayedState xStar (t - P.Δ)) (uStar t) (vStar t)) (xStar t)
  let Dy_f : ℝ → E →L[ℝ] ℝ := fun t ↦ fderiv ℝ (fun z ↦ P.f t (xStar t) z
    (uStar t) (vStar t)) (P.delayedState xStar (t - P.Δ))
  have hbd_Ax : ∀ s ∈ Ico P.t₀ P.t₁, ‖A_lin s‖ ≤ L := fun s hs ↦
    (hbd_all s hs (xStar s) _ (by simp [hγ₀.le]) (by simp [hγ₀.le])).1
  have hbd_By : ∀ s ∈ Ico P.t₀ P.t₁, ‖B_lin s‖ ≤ L := fun s hs ↦
    (hbd_all s hs (xStar s) _ (by simp [hγ₀.le]) (by simp [hγ₀.le])).2.2.2.1
  have hbd_fx : ∀ s ∈ Ico P.t₀ P.t₁, ‖Dx_f s‖ ≤ L := fun s hs ↦
    (hbd_all s hs (xStar s) _ (by simp [hγ₀.le]) (by simp [hγ₀.le])).2.2.2.2.1
  have hbd_fy : ∀ s ∈ Ico P.t₀ P.t₁, ‖Dy_f s‖ ≤ L := fun s hs ↦
    (hbd_all s hs (xStar s) _ (by simp [hγ₀.le]) (by simp [hγ₀.le])).2.2.2.2.2
  have hDx_apc : IsAlmostPiecewiseContinuousOn Dx_f P.t₀ P.t₁ :=
    isAlmostPiecewiseContinuousOn_lipTube_comp P hfx_cont hx_cont hy_cont hw₀_apc
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩
  have hDy_apc : IsAlmostPiecewiseContinuousOn Dy_f P.t₀ P.t₁ :=
    isAlmostPiecewiseContinuousOn_lipTube_comp P hfy_cont hx_cont hy_cont hw₀_apc
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩
  let q_lam : ℝ → ℝ → E := fun lam t ↦ lam⁻¹ • (x_lam lam t - xStar t)
  let y_lam : ℝ → ℝ → E := fun lam s ↦ P.delayedState (x_lam lam) (s - P.Δ)
  let φ_lam : ℝ → ℝ → E := fun lam s ↦
    P.φ s (x_lam lam s) (y_lam lam s) (u_lam lam s) (v_lam lam s)
  let φ_star : ℝ → E := fun s ↦
    P.φ s (xStar s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s)
  let f_lam : ℝ → ℝ → ℝ := fun lam s ↦
    P.f s (x_lam lam s) (y_lam lam s) (u_lam lam s) (v_lam lam s)
  let f_star : ℝ → ℝ := fun s ↦
    P.f s (xStar s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s)
  have href_rhs_int : IntervalIntegrable φ_star volume P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_lipTube_comp P hφ_cont hx_cont hy_cont hw₀_apc
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩).intervalIntegrable ht.le
  have hf_star_int : IntervalIntegrable f_star volume P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_lipTube_comp P hf_cont hx_cont hy_cont hw₀_apc
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩).intervalIntegrable ht.le
  have hlam_τ0 : ∀ {lam}, lam ∈ Ioo 0 δ_min → P.t₀ < τ - lam := fun h ↦ (hlam_props _ h).1
  have hlam_Δ : ∀ {lam}, lam ∈ Ioo 0 δ_min → lam < P.Δ / 2 := fun h ↦ (hlam_props _ h).2.2.1
  have hlam_CK : ∀ {lam}, lam ∈ Ioo 0 δ_min → CK * lam ≤ γ₀ / 2 :=
    fun h ↦ (hlam_props _ h).2.2.2.2
  have hx_lam_cont : ∀ {lam}, lam ∈ Ioo 0 δ_min → ContinuousOn (x_lam lam) (Icc P.t₀ P.t₁) :=
    fun hlam ↦ uIcc_of_le ht.le ▸ ((P.isAdmissible_iff _ _).mp (hx_adm _ hlam)).1.continuousOn
  have hy_lam_cont : ∀ {lam}, lam ∈ Ioo 0 δ_min → ContinuousOn (y_lam lam) (Icc P.t₀ P.t₁) :=
    fun hlam ↦ P.continuousOn_delayedState_sub (hx_lam_cont hlam)
      ((P.isAdmissible_iff _ _).mp (hx_adm _ hlam)).2.2.2.2.1 hΔ.le
  have hy_lam_bd : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ s ∈ Icc P.t₀ P.t₁,
      ‖y_lam lam s - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam := fun hlam s hs ↦
    delayedState_sub_norm_le P (mul_nonneg hCK.le hlam.1.le) (hx_bd_all _ hlam) hs.2 hΔ.le
  have hy_lam_eq_before : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ s ∈ Icc P.t₀ (τ + P.Δ - lam),
      y_lam lam s = P.delayedState xStar (s - P.Δ) := fun hlam _ hs ↦
    delayedState_eqOn_before P (hx_eq0 _ hlam) hs.2
  have hw_lam_apc : ∀ {lam}, lam ∈ Ioo 0 δ_min →
      IsAlmostPiecewiseContinuousOn (fun s ↦ (u_lam lam s, v_lam lam s)) P.t₀ P.t₁ :=
    fun hlam ↦
      have hu_l := ((P.isAdmissible_iff _ _).mp (hx_adm _ hlam)).2.1
      (isAlmostPiecewiseContinuousOn_of_pc hu_l).prodMk
        (isAlmostPiecewiseContinuousOn_delayedControl P hu_l ht hΔ)
  have hφ_lam_int : ∀ {lam}, lam ∈ Ioo 0 δ_min → IntervalIntegrable (φ_lam lam) volume P.t₀ P.t₁ :=
    fun hlam ↦ (isAlmostPiecewiseContinuousOn_lipTube_comp P hφ_cont (hx_lam_cont hlam)
      (hy_lam_cont hlam) (hw_lam_apc hlam) fun s hs ↦ ⟨hs,
        ((hx_bd_all _ hlam s hs).trans_lt ((hlam_CK hlam).trans_lt (half_lt_self hγ₀))).trans
          hγ₀_lt,
        ((hy_lam_bd hlam s hs).trans_lt ((hlam_CK hlam).trans_lt (half_lt_self hγ₀))).trans
          hγ₀_lt⟩).intervalIntegrable ht.le
  have hf_lam_int : ∀ {lam}, lam ∈ Ioo 0 δ_min → IntervalIntegrable (f_lam lam) volume P.t₀ P.t₁ :=
    fun hlam ↦ (isAlmostPiecewiseContinuousOn_lipTube_comp P hf_cont (hx_lam_cont hlam)
      (hy_lam_cont hlam) (hw_lam_apc hlam) fun s hs ↦ ⟨hs,
        ((hx_bd_all _ hlam s hs).trans_lt ((hlam_CK hlam).trans_lt (half_lt_self hγ₀))).trans
          hγ₀_lt,
        ((hy_lam_bd hlam s hs).trans_lt ((hlam_CK hlam).trans_lt (half_lt_self hγ₀))).trans
          hγ₀_lt⟩).intervalIntegrable ht.le
  have hq_diff : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ {a b : ℝ}, P.t₀ ≤ a → a ≤ b → b ≤ P.t₁ →
      q_lam lam b - q_lam lam a = lam⁻¹ • ∫ s in a..b, (φ_lam lam s - φ_star s) :=
    fun hlam a b ha hab hb ↦ needle_q_diff P ht.le (hx_adm _ hlam) hadm_copy
      (hφ_lam_int hlam) href_rhs_int _ ha hab hb
  have hq_bd : ∀ {lam}, lam ∈ Ioo 0 δ_min → ∀ t ∈ Icc P.t₀ P.t₁, ‖q_lam lam t‖ ≤ CK :=
    fun {lam} hlam t ht_m ↦ by
      dsimp only [q_lam]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.1.le)]
      calc lam⁻¹ * ‖x_lam lam t - xStar t‖ ≤ lam⁻¹ * (CK * lam) :=
            mul_le_mul_of_nonneg_left (hx_bd_all lam hlam t ht_m) (inv_nonneg.mpr hlam.1.le)
        _ = CK := by field_simp [hlam.1.ne']
  have hq_cont : ∀ {lam}, lam ∈ Ioo 0 δ_min → ContinuousOn (q_lam lam) (Icc P.t₀ P.t₁) :=
    fun hlam ↦ continuousOn_const.smul ((hx_lam_cont hlam).sub hx_cont)
  have hx_lam_x0 : ∀ lam ∈ Ioo 0 δ_min, x_lam lam P.t₀ = P.x₀ :=
    fun lam hlam ↦ ((P.isAdmissible_iff _ _).mp (hx_adm lam hlam)).2.2.2.2.1
  have hu_eq_τ : ∀ lam ∈ Ioo 0 δ_min, ∀ s ∈ Ico (τ - lam) τ, u_lam lam s = v :=
    fun _ _ _ hs ↦ by simp [u_lam, hs]
  have hv_eq_τ : ∀ lam ∈ Ioo 0 δ_min, ∀ s ∈ Ico (τ - lam) τ, v_lam lam s = vStar s :=
    fun lam hlam s hs ↦ delayedControl_retardedNeedle_of_notMem P uStar τ v
      fun hm ↦ by linarith [hs.2, hm.1, hlam_Δ hlam]
  have hspike_τ_φ : Tendsto (fun lam ↦ q_lam lam τ) (𝓝[>] 0) (𝓝 (y₁ τ)) := by
    have hlim := tendsto_needle_spike P ht hΔ hγ hγ₀ hγ₀_lt hCK hδ_min hτ
      (fun _ hlam ↦ (hlam_τ0 hlam).le) (fun _ hlam ↦ hlam_CK hlam) hx_cont hy_cont hu_pc
      hu_cont_τ hv_cont_τ (fun _ hlam ↦ hx_lam_cont hlam) hx_lam_x0 hx_bd_all hw₁_apc
      continuousAt_const hv_cont_τ hu_eq_τ hv_eq_τ hφ_cont
    rw [hy₁_τ]; refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
    have h0 : q_lam lam (τ - lam) = 0 := by
      simp [q_lam, hx_eq0 lam hlam ⟨(hlam_τ0 hlam).le, le_rfl⟩]
    rw [← sub_zero (q_lam lam τ), ← h0,
      hq_diff hlam (hlam_τ0 hlam).le (by linarith [hlam.1]) hτ.2.le]
  have hspike_τ_f : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in (τ - lam)..τ, (f_lam lam s - f_star s))
      (𝓝[>] 0) (𝓝 (P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ)) := by
    have hlim := tendsto_needle_spike P ht hΔ hγ hγ₀ hγ₀_lt hCK hδ_min hτ
      (fun _ hlam ↦ (hlam_τ0 hlam).le) (fun _ hlam ↦ hlam_CK hlam) hx_cont hy_cont hu_pc
      hu_cont_τ hv_cont_τ (fun _ hlam ↦ hx_lam_cont hlam) hx_lam_x0 hx_bd_all hw₁_apc
      continuousAt_const hv_cont_τ hu_eq_τ hv_eq_τ hf_cont
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam _; rw [smul_eq_mul]
  have h_fo_err := needle_tube_fo_err P hγ₀ hγ₀_lt hCK.le
    (fun _ hlam ↦ hlam_CK hlam) hdiff heq_derivs
  have hf_split_t₀ : ∀ {lam}, lam ∈ Ioo 0 δ_min →
      ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s) =
        (∫ s in (τ - lam)..τ, (f_lam lam s - f_star s)) +
          ∫ s in τ..P.t₁, (f_lam lam s - f_star s) := fun {lam} hlam ↦ by
    have hi_d := (hf_lam_int hlam).sub hf_star_int
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (hsub_uIcc le_rfl (hlam_τ0 hlam).le (by linarith [hlam.1, hτ.2])))
      (hi_d.mono_set (hsub_uIcc (hlam_τ0 hlam).le (by linarith [hlam.1]) hτ.2.le))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (hsub_uIcc le_rfl hτ.1.le hτ.2.le))
      (hi_d.mono_set (hsub_uIcc hτ.1.le hτ.2.le le_rfl))
    have hz : ∫ s in P.t₀..(τ - lam), (f_lam lam s - f_star s) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [hae_ne (τ - lam)] with s hsn hs_m
      rw [uIoc_of_le (hlam_τ0 hlam).le] at hs_m
      have hlt_s : s < τ - lam := hs_m.2.lt_of_ne hsn
      have hu_eq : u_lam lam s = uStar s := by simp [u_lam, hlt_s.not_ge]
      have hv_eq : v_lam lam s = vStar s := delayedControl_retardedNeedle_of_notMem P uStar τ v
        fun hm ↦ by linarith [hlt_s, hm.1, hΔ]
      have hy_eq' := hy_lam_eq_before hlam s ⟨hs_m.1.le, by linarith [hlt_s, hΔ]⟩
      simp [f_lam, f_star, hx_eq0 lam hlam ⟨hs_m.1.le, hlt_s.le⟩, hy_eq', hu_eq, hv_eq]
    rw [← h2, ← h1, hz, zero_add]
  let b₁ : ℝ := min P.t₁ (τ + P.Δ)
  have hb₁_gt : τ < b₁ := lt_min hτ.2 (by linarith)
  have hb₁_le : b₁ ≤ P.t₁ := min_le_left _ _
  have hy₁_cont : ContinuousOn y₁ (Icc τ b₁) := uIcc_of_le hb₁_gt.le ▸ hy₁_pc1.continuousOn
  obtain ⟨hA_y₁_int, hy₁_int⟩ := pc1_integrable_and_integral_eq hb₁_gt.le hy₁_pc1 hFy₁_ode
  let R_exp : ℝ := Real.exp (L * (P.t₁ - P.t₀))
  have hR_pos : 0 < R_exp := Real.exp_pos _
  have hbefore_unif : ∀ ε > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ d : ℝ, τ ≤ d → d ≤ b₁ → d ≤ τ + P.Δ - lam →
      ∀ t ∈ Icc τ d, ‖q_lam lam t - y₁ t‖ < ε := by
    intro ε hε
    let ε₁ : ℝ := ε / (4 * CK * max 1 (P.t₁ - P.t₀) * R_exp)
    obtain ⟨δ_eq, hδ_eq, herr⟩ := h_fo_err ε₁ (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ_min, Ioo_mem_nhdsGT (div_pos hδ_eq hCK),
      hspike_τ_φ.eventually (Metric.ball_mem_nhds _ (div_pos hε (by positivity : 0 < 2 * R_exp)))]
      with lam hlam hlam_δ hτ_ball d hτd hd_b₁ hd_del t ht_m
    have hCK_lt : CK * lam < δ_eq := by
      rw [mul_comm]; exact (lt_div_iff₀ hCK).mp hlam_δ.2
    let u : ℝ → ℝ := fun s ↦ ‖q_lam lam s - y₁ s‖
    have hu_cont : ContinuousOn u (Icc τ d) :=
      continuous_norm.comp_continuousOn (((hq_cont hlam).mono (Icc_subset_Icc hτ.1.le
        (hd_b₁.trans hb₁_le))).sub (hy₁_cont.mono (Icc_subset_Icc_right hd_b₁)))
    have hgron := gronwall_integral_nonneg_right hτd hu_cont (fun _ _ ↦ norm_nonneg _)
      (by positivity : 0 ≤ ‖q_lam lam τ - y₁ τ‖ + 2 * ε₁ * CK * (P.t₁ - P.t₀)) hL.le
      (fun r hr ↦ by
        have hr_b₁ : r ∈ Icc τ b₁ := ⟨hr.1, hr.2.trans hd_b₁⟩
        have hi1 : IntervalIntegrable (fun s ↦ lam⁻¹ • (φ_lam lam s - φ_star s)) volume τ r :=
          (((hφ_lam_int hlam).sub href_rhs_int).mono_set
            (hsub_uIcc hτ.1.le hr.1 (hr_b₁.2.trans hb₁_le))).smul lam⁻¹
        have hi2 : IntervalIntegrable (fun s ↦ A_lin s (y₁ s)) volume τ r :=
          hA_y₁_int.mono_set (hsub_uIcc le_rfl hr.1 hr_b₁.2)
        have hdiff_r : q_lam lam r - y₁ r = (q_lam lam τ - y₁ τ) +
            ∫ s in τ..r, (lam⁻¹ • (φ_lam lam s - φ_star s) - A_lin s (y₁ s)) := by
          have hq_r := hq_diff hlam hτ.1.le hr.1 (hr_b₁.2.trans hb₁_le)
          rw [← intervalIntegral.integral_smul] at hq_r
          rw [sub_eq_iff_eq_add.mp hq_r, hy₁_int r hr_b₁, intervalIntegral.integral_sub hi1 hi2]
          abel
        have hu_int : IntervalIntegrable (fun s ↦ L * u s) volume τ r :=
          (hu_cont.mono (Icc_subset_Icc_right hr.2) |>.intervalIntegrable_of_Icc hr.1).const_mul L
        have hint_le : ‖∫ s in τ..r, (lam⁻¹ • (φ_lam lam s - φ_star s) - A_lin s (y₁ s))‖ ≤
            ∫ s in τ..r, (2 * ε₁ * CK + L * u s) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_
            (intervalIntegrable_const.add hu_int)
          filter_upwards [hae_ne d] with s hsd hs
          have hs_d : s ∈ Ico τ d := ⟨hs.1.le, (hs.2.trans hr.2).lt_of_ne hsd⟩
          have hs_t₀₁ : s ∈ Ico P.t₀ P.t₁ :=
            ⟨hτ.1.le.trans hs_d.1, hs_d.2.trans_le (hd_b₁.trans hb₁_le)⟩
          have hu_eq : u_lam lam s = uStar s := by
            dsimp only [u_lam]; rw [retardedNeedle_apply, ite_eq_right fun hm ↦ hs_d.1.not_gt hm.2]
          have hv_eq : v_lam lam s = vStar s := delayedControl_retardedNeedle_of_notMem P uStar τ v
            fun hm ↦ by linarith [hm.1, hs_d.2, hd_del]
          have hy_eq : y_lam lam s = P.delayedState xStar (s - P.Δ) :=
            hy_lam_eq_before hlam s ⟨hs_t₀₁.1, hs_d.2.le.trans hd_del⟩
          have hrem := (herr hlam hs_t₀₁ hCK_lt (hx_bd_all lam hlam s (Ico_subset_Icc_self hs_t₀₁))
            (by rw [sub_self, norm_zero]; exact mul_nonneg hCK.le hlam.1.le)).1
          rw [sub_self, smul_zero, map_zero, sub_zero] at hrem
          have hdecomp : lam⁻¹ • (φ_lam lam s - φ_star s) - A_lin s (y₁ s) =
              (lam⁻¹ • (P.φ s (x_lam lam s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s) -
                φ_star s) - A_lin s (q_lam lam s)) + A_lin s (q_lam lam s - y₁ s) := by
            dsimp only [φ_lam, q_lam]; rw [hu_eq, hv_eq, hy_eq, map_sub]; abel
          rw [hdecomp]
          exact (norm_add_le _ _).trans (add_le_add hrem (((A_lin s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hbd_Ax s hs_t₀₁) (norm_nonneg _))))
        have hint_eq : ∫ s in τ..r, (2 * ε₁ * CK + L * u s) =
            2 * ε₁ * CK * (r - τ) + L * ∫ s in τ..r, u s := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hu_int,
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]; ring
        have hrt : r - τ ≤ P.t₁ - P.t₀ := by linarith [hτ.1, hr_b₁.2, hb₁_le]
        calc u r
            ≤ ‖q_lam lam τ - y₁ τ‖ +
                ‖∫ s in τ..r, (lam⁻¹ • (φ_lam lam s - φ_star s) - A_lin s (y₁ s))‖ := by
              dsimp only [u]; rw [hdiff_r]; exact norm_add_le _ _
          _ ≤ ‖q_lam lam τ - y₁ τ‖ + (2 * ε₁ * CK * (r - τ) + L * ∫ s in τ..r, u s) :=
              add_le_add le_rfl (hint_le.trans_eq hint_eq)
          _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 2 * ε₁ * CK)])
      t ht_m
    have hgron' : u t ≤ (‖q_lam lam τ - y₁ τ‖ + 2 * ε₁ * CK * (P.t₁ - P.t₀)) * R_exp :=
      hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [ht_m.2, hd_b₁, hb₁_le, hτ.1]) hL.le)) (by positivity))
    have h1 : ‖q_lam lam τ - y₁ τ‖ < ε / (2 * R_exp) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hτ_ball
    have hmax_pos : 0 < max 1 (P.t₁ - P.t₀) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : 2 * ε₁ * CK * (P.t₁ - P.t₀) ≤ ε / (2 * R_exp) :=
      (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) _) (by positivity)).trans_eq
        (by dsimp only [ε₁]; field_simp [hCK.ne', hmax_pos.ne', hR_pos.ne']; ring)
    calc u t ≤ (‖q_lam lam τ - y₁ τ‖ + 2 * ε₁ * CK * (P.t₁ - P.t₀)) * R_exp := hgron'
      _ < (ε / (2 * R_exp) + ε / (2 * R_exp)) * R_exp :=
        mul_lt_mul_of_pos_right (add_lt_add_of_lt_of_le h1 h2) hR_pos
      _ = ε := by field_simp [hR_pos.ne']; ring
  have hDx_y₁_int : IntervalIntegrable (fun s ↦ Dx_f s (y₁ s)) volume τ b₁ :=
    ((hDx_apc.mono hb₁_gt (Icc_subset_Icc hτ.1.le hb₁_le)).clm_apply
      (isAlmostPiecewiseContinuousOn_of_pc
        (isPiecewiseContinuousOn_of_continuousOn hy₁_cont))).intervalIntegrable hb₁_gt.le
  have hf_before_bound : ∀ {lam d ε₁ ε_sub : ℝ}, lam ∈ Ioo 0 δ_min → 0 ≤ ε₁ → 0 ≤ ε_sub →
      (∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁' : E,
        ‖x₁ - xStar s‖ ≤ CK * lam → ‖y₁' - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam →
        ‖lam⁻¹ • (P.f s x₁ y₁' (uStar s) (vStar s) - f_star s) -
          Dx_f s (lam⁻¹ • (x₁ - xStar s)) -
          Dy_f s (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε₁ * CK) →
      τ ≤ d → d ≤ b₁ → d ≤ τ + P.Δ - lam → (∀ t ∈ Icc τ d, ‖q_lam lam t - y₁ t‖ ≤ ε_sub) →
      ‖(lam⁻¹ * ∫ s in τ..d, (f_lam lam s - f_star s)) - ∫ s in τ..d, Dx_f s (y₁ s)‖ ≤
        (2 * ε₁ * CK + L * ε_sub) * (P.t₁ - P.t₀) := by
    intro lam d ε₁ ε_sub hlam hε₁ hε_sub herr_f hτd hd_b₁ hd_del hq_sub
    have hi1 : IntervalIntegrable (fun s ↦ lam⁻¹ * (f_lam lam s - f_star s)) volume τ d :=
      (((hf_lam_int hlam).sub hf_star_int).mono_set
        (hsub_uIcc hτ.1.le hτd (hd_b₁.trans hb₁_le))).const_mul lam⁻¹
    have hi2 : IntervalIntegrable (fun s ↦ Dx_f s (y₁ s)) volume τ d :=
      hDx_y₁_int.mono_set (hsub_uIcc le_rfl hτd hd_b₁)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.norm_integral_le_of_norm_le hτd ?_
      intervalIntegrable_const).trans (by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [hτ.1, hd_b₁, hb₁_le]) (by positivity))
    filter_upwards [hae_ne d] with s hsd hs
    have hs_d : s ∈ Ico τ d := ⟨hs.1.le, hs.2.lt_of_ne hsd⟩
    have hs_t₀₁ : s ∈ Ico P.t₀ P.t₁ := ⟨hτ.1.le.trans hs_d.1, hs_d.2.trans_le (hd_b₁.trans hb₁_le)⟩
    have hu_eq : u_lam lam s = uStar s := by
      dsimp only [u_lam]; rw [retardedNeedle_apply, ite_eq_right fun hm ↦ hs_d.1.not_gt hm.2]
    have hv_eq : v_lam lam s = vStar s := delayedControl_retardedNeedle_of_notMem P uStar τ v
      fun hm ↦ by linarith [hm.1, hs_d.2, hd_del]
    have hy_eq : y_lam lam s = P.delayedState xStar (s - P.Δ) :=
      hy_lam_eq_before hlam s ⟨hs_t₀₁.1, hs_d.2.le.trans hd_del⟩
    have hrem := herr_f s hs_t₀₁ (x_lam lam s) (P.delayedState xStar (s - P.Δ))
      (hx_bd_all lam hlam s (Ico_subset_Icc_self hs_t₀₁))
      (by rw [sub_self, norm_zero]; exact mul_nonneg hCK.le hlam.1.le)
    rw [sub_self, smul_zero, map_zero, sub_zero, smul_eq_mul] at hrem
    have hdecomp : lam⁻¹ * (f_lam lam s - f_star s) - Dx_f s (y₁ s) =
        (lam⁻¹ * (P.f s (x_lam lam s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s) -
          f_star s) - Dx_f s (q_lam lam s)) + Dx_f s (q_lam lam s - y₁ s) := by
      dsimp only [f_lam, q_lam]; rw [hu_eq, hv_eq, hy_eq, map_sub]; ring
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hrem (((Dx_f s).le_opNorm _).trans
      (mul_le_mul (hbd_fx s hs_t₀₁) (hq_sub s (Ico_subset_Icc_self hs_d)) (norm_nonneg _) hL.le)))
  have hadj_x_inner : ∀ s ∈ Icc P.t₀ P.t₁, ∀ v_e : E,
      ⟪-gradient (fun z ↦ P.retardedPontryagin s z (P.delayedState xStar (s - P.Δ))
        (uStar s) (vStar s) (p s)) (xStar s), v_e⟫ = -⟪p s, A_lin s v_e⟫ + Dx_f s v_e := by
    intro s hs v_e
    obtain ⟨hf_dx, _, hφ_dx, _⟩ := hdiff s hs (xStar s) (P.delayedState xStar (s - P.Δ))
      (by simp [hγ]) (by simp [hγ]) (uStar s) (vStar s)
    rw [(P.hasGradientAt_retardedPontryagin_x hf_dx hφ_dx).gradient, neg_sub, sub_eq_neg_add,
      inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
      InnerProductSpace.toDual_symm_apply]
  have hadj_y_inner : ∀ s ∈ Icc P.t₀ (P.t₁ - P.Δ), ∀ v_e : E,
      ⟪-gradient (fun z ↦ P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) z
        (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) (xStar s), v_e⟫ =
        -⟪p (s + P.Δ), B_lin (s + P.Δ) v_e⟫ + Dy_f (s + P.Δ) v_e := by
    intro s hs v_e
    have hdel_s : P.delayedState xStar ((s + P.Δ) - P.Δ) = xStar s := by
      rw [add_sub_cancel_right]; exact P.delayedState_eq_of_ge hx₀ hs.1
    have hv_s : vStar (s + P.Δ) = uStar s := by
      dsimp only [vStar]; rw [add_sub_cancel_right]; exact P.delayedControl_of_ge hs.1
    obtain ⟨_, hf_dy, _, hφ_dy⟩ := hdiff (s + P.Δ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (xStar (s + P.Δ)) (xStar s) (by simp [hγ]) (by rw [hdel_s]; simp [hγ])
      (uStar (s + P.Δ)) (uStar s)
    rw [(P.hasGradientAt_retardedPontryagin_y hf_dy hφ_dy).gradient, neg_sub, sub_eq_neg_add,
      inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
      InnerProductSpace.toDual_symm_apply]
    simp only [B_lin, Dy_f, hdel_s, hv_s]
  have h_ode_p : ∀ᵐ s ∂volume.restrict (Icc τ P.t₁),
      HasDerivAt p (P.retardedAdjointRHS xStar uStar p s) s :=
    ae_hasDerivAt_of_finset fun s hs ↦ hFp_ode s ⟨⟨hτ.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
  have h_core : Tendsto (fun lam ↦ q_lam lam P.t₁) (𝓝[>] 0) (𝓝 (y P.t₁)) ∧
      Tendsto (fun lam ↦ lam⁻¹ * ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s)) (𝓝[>] 0)
        (𝓝 ((P.f τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) - f_star τ) +
          (if τ + P.Δ < P.t₁ then
            P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
              P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ) else 0) +
          (∫ s in τ..P.t₁, Dx_f s (y s)) +
          ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s)) ∧
      ⟪p P.t₁, y P.t₁⟫ - ⟪p τ, y₁ τ⟫ -
        (if τ + P.Δ < P.t₁ then ⟪p (τ + P.Δ),
          P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
            P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)⟫ else 0) =
        (∫ s in τ..P.t₁, Dx_f s (y s)) +
          ∫ s in τ..P.t₁, (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ Dy_f r (y (r - P.Δ))) s := by
    rcases lt_or_gt_of_ne hτ_ne_delay.symm with hshort | hlong
    · exact retarded_pmp_short_core P ht hΔ hτ hshort hCK hδ_min hL vStar A_lin Dx_f Dy_f
        q_lam y y₁ f_lam f_star (min_eq_left hshort.le) hp_pc1 hy₁_pc1 hFy₁_ode
        (hy_short hshort) (fun hlam ↦ (hlam_props _ hlam).2.2.2.1 hshort) hbefore_unif
        hspike_τ_f (fun ε hε ↦ let ⟨δ, hδ, h⟩ := h_fo_err ε hε
          ⟨δ, hδ, fun hlam hs hlt hx hy ↦ (h hlam hs hlt hx hy).2⟩)
        hf_before_bound hf_split_t₀
        (fun s hs v_e ↦ by dsimp only [vStar] at hadj_x_inner; exact hadj_x_inner s hs v_e)
        h_ode_p
    · have hb₁_eq : b₁ = τ + P.Δ := min_eq_right hlong.le
      have hy₁_pc1' : TauCeti.IsPiecewiseC1On y₁ τ (τ + P.Δ) := hb₁_eq ▸ hy₁_pc1
      have hFy₁_ode' : ∀ t ∈ Ioo τ (τ + P.Δ) \ (Fy₁ : Set ℝ), HasDerivAt y₁ (A_lin t (y₁ t)) t :=
        hb₁_eq ▸ hFy₁_ode
      have hy_on_Ico' : EqOn y y₁ (Ico τ (τ + P.Δ)) := hb₁_eq ▸ hy_on_Ico
      have hDx_y₁_int' : IntervalIntegrable (fun s ↦ Dx_f s (y₁ s)) volume τ (τ + P.Δ) :=
        hb₁_eq ▸ hDx_y₁_int
      have hy₁_cont' : ContinuousOn y₁ (Icc τ (τ + P.Δ)) := hb₁_eq ▸ hy₁_cont
      have h_before_pt : Tendsto (fun lam ↦ q_lam lam (τ + P.Δ - lam)) (𝓝[>] 0)
          (𝓝 (y₁ (τ + P.Δ))) := by
        have hlim_y : Tendsto (fun lam ↦ y₁ (τ + P.Δ - lam)) (𝓝[>] 0) (𝓝 (y₁ (τ + P.Δ))) :=
          (hy₁_cont' (τ + P.Δ) (right_mem_Icc.mpr (by linarith))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
                |>.trans_eq (by simp))
              (by filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
                  exact ⟨by linarith [hlam_Δ hlam], by linarith [hlam.1]⟩))
        have hdiff_0 : Tendsto (fun lam ↦ q_lam lam (τ + P.Δ - lam) - y₁ (τ + P.Δ - lam))
            (𝓝[>] 0) (𝓝 0) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          filter_upwards [hbefore_unif ε hε, Ioo_mem_nhdsGT hδ_min] with lam hl hlam
          simpa [dist_eq_norm] using hl (τ + P.Δ - lam) (by linarith [hlam_Δ hlam])
            (show τ + P.Δ - lam ≤ b₁ by linarith [hlam.1, hb₁_eq]) le_rfl (τ + P.Δ - lam)
            ⟨by linarith [hlam_Δ hlam], le_rfl⟩
        simpa using hdiff_0.add hlim_y
      have hu_cont_τΔ : ContinuousAt uStar (τ + P.Δ) :=
        hu_pc.continuousAt_compl ⟨by linarith [hτ.1], hlong⟩
          fun h ↦ hτ_not (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
            (.inr (Finset.mem_image.mpr ⟨τ + P.Δ, h, by ring⟩)))))
      have hv_cont_τΔ : ContinuousAt vStar (τ + P.Δ) :=
        (hu_cont_τ.comp_of_eq (continuous_id.sub continuous_const).continuousAt
          (add_sub_cancel_right τ P.Δ)).congr (by
            filter_upwards [Ioi_mem_nhds (by linarith [hτ.1] : P.t₀ + P.Δ < τ + P.Δ)] with s hs
            exact (P.delayedControl_of_ge (s := s - P.Δ) (by linarith [mem_Ioi.mp hs])).symm)
      have hdel_τΔ : P.delayedState xStar ((τ + P.Δ) - P.Δ) = xStar τ := by
        rw [add_sub_cancel_right]; exact P.delayedState_eq_of_ge hx₀ hτ.1.le
      have hv_τΔ : P.delayedControl uStar ((τ + P.Δ) - P.Δ) = uStar τ := by
        rw [add_sub_cancel_right]; exact P.delayedControl_of_ge hτ.1.le
      have hu_eq_Δ : ∀ lam ∈ Ioo 0 δ_min, ∀ s ∈ Ico (τ + P.Δ - lam) (τ + P.Δ),
          u_lam lam s = uStar s := fun lam hlam s hs ↦ by
        dsimp only [u_lam]
        rw [retardedNeedle_apply, ite_eq_right fun hm ↦ by linarith [hs.1, hm.2, hlam_Δ hlam]]
      have hv_eq_Δ : ∀ lam ∈ Ioo 0 δ_min, ∀ s ∈ Ico (τ + P.Δ - lam) (τ + P.Δ),
          v_lam lam s = v := fun lam hlam s hs ↦
        delayedControl_retardedNeedle_of_mem P uStar τ v
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hlam_τ0 hlam).le
      have h_jump_φ : Tendsto (fun lam ↦ q_lam lam (τ + P.Δ) - q_lam lam (τ + P.Δ - lam))
          (𝓝[>] 0) (𝓝 (P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
            P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ))) := by
        have hlim := tendsto_needle_spike P ht hΔ hγ hγ₀ hγ₀_lt hCK hδ_min
          ⟨by linarith [hτ.1], hlong⟩ (fun _ hlam ↦ by linarith [hτ.1, hlam_Δ hlam])
          (fun _ hlam ↦ hlam_CK hlam) hx_cont hy_cont hu_pc hu_cont_τΔ hv_cont_τΔ
          (fun _ hlam ↦ hx_lam_cont hlam) hx_lam_x0 hx_bd_all hw₂_apc hu_cont_τΔ
          continuousAt_const hu_eq_Δ hv_eq_Δ hφ_cont
        rw [hdel_τΔ, hv_τΔ] at hlim; refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
        exact (hq_diff hlam (by linarith [hτ.1, hlam_Δ hlam]) (by linarith [hlam.1])
          hlong.le).symm
      have h_jump_f : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in (τ + P.Δ - lam)..(τ + P.Δ),
            (f_lam lam s - f_star s)) (𝓝[>] 0)
          (𝓝 (P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
            P.f (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ))) := by
        have hlim := tendsto_needle_spike P ht hΔ hγ hγ₀ hγ₀_lt hCK hδ_min
          ⟨by linarith [hτ.1], hlong⟩ (fun _ hlam ↦ by linarith [hτ.1, hlam_Δ hlam])
          (fun _ hlam ↦ hlam_CK hlam) hx_cont hy_cont hu_pc hu_cont_τΔ hv_cont_τΔ
          (fun _ hlam ↦ hx_lam_cont hlam) hx_lam_x0 hx_bd_all hw₂_apc hu_cont_τΔ
          continuousAt_const hu_eq_Δ hv_eq_Δ hf_cont
        rw [hdel_τΔ, hv_τΔ] at hlim; refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam _; rw [smul_eq_mul]
      obtain ⟨hy₂_pc1, hy₂_start, ⟨Fy₂, _, hFy₂_ode⟩⟩ := hy_long hlong
      have hq_τΔ : Tendsto (fun lam ↦ q_lam lam (τ + P.Δ)) (𝓝[>] 0) (𝓝 (y (τ + P.Δ))) := by
        simpa [hy₂_start, add_comm] using h_jump_φ.add h_before_pt
      obtain ⟨hAB_y₂_int, _⟩ := pc1_integrable_and_integral_eq hlong.le hy₂_pc1 hFy₂_ode
      have h_after_eqs : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
          u_lam lam s = uStar s ∧ v_lam lam s = vStar s ∧
          y_lam lam s = x_lam lam (s - P.Δ) ∧ P.delayedState xStar (s - P.Δ) = xStar (s - P.Δ) :=
        fun {lam s} hs ↦
          ⟨by dsimp only [u_lam]
              rw [retardedNeedle_apply, ite_eq_right fun hm ↦ by linarith [hs, hm.2]],
           delayedControl_retardedNeedle_of_notMem P uStar τ v fun hm ↦ by linarith [hs, hm.2],
           P.delayedState_of_gt (by linarith [hτ.1, hs]),
           P.delayedState_of_gt (by linarith [hτ.1, hs])⟩
      have h_after_φ : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
          P.φ s (x_lam lam s) (y_lam lam s) (uStar s) (vStar s) = φ_lam lam s := fun hs ↦ by
        obtain ⟨hu, hv, _, _⟩ := h_after_eqs hs; dsimp only [φ_lam]; rw [hu, hv]
      have h_after_f : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
          P.f s (x_lam lam s) (y_lam lam s) (uStar s) (vStar s) = f_lam lam s := fun hs ↦ by
        obtain ⟨hu, hv, _, _⟩ := h_after_eqs hs; dsimp only [f_lam]; rw [hu, hv]
      have hq_del_eq : ∀ {lam s : ℝ}, τ + P.Δ ≤ s →
          lam⁻¹ • (y_lam lam s - P.delayedState xStar (s - P.Δ)) = q_lam lam (s - P.Δ) :=
        fun hs ↦ by
          obtain ⟨_, _, hy1, hy2⟩ := h_after_eqs hs; dsimp only [q_lam]; rw [hy1, hy2]
      obtain ⟨hdel_bd_gen, hy₂_cont, hunif_long, hq_t₁⟩ :=
        retarded_pmp_long_unif P ht hΔ hτ hlong hCK hδ_min hL hR_pos hBy_pos hb₁_eq le_rfl
          vStar A_lin B_lin x_lam y_lam q_lam y y₁ φ_lam φ_star hy_on_Ico' hy₂_pc1 hFy₂_ode
          hq_τΔ hlam_Δ hx_bd_all hy_lam_bd hφ_lam_int href_rhs_int hq_diff hq_bd hq_cont
          hBy_bd hbd_Ax hbd_By hbefore_unif
          (fun ε hε ↦ let ⟨δ, hδ, h⟩ := h_fo_err ε hε
            ⟨δ, hδ, fun hlam hs hlt hx hy ↦ (h hlam hs hlt hx hy).1⟩)
          (fun _ _ ↦ rfl) h_after_φ hq_del_eq
      obtain ⟨hDx_y_int, hy_del_apc, hDy_y_int, hDy_ind_int, hf_all⟩ :=
        retarded_pmp_long_f P ht hΔ hτ hlong hCK hδ_min hL hBy_pos hb₁_eq vStar Dx_f Dy_f
          x_lam y_lam q_lam y y₁ f_lam f_star hy₁_cont' hy₂_cont hy_on_Ico' hDx_apc hDy_apc
          hDx_y₁_int' hunif_long hbefore_unif hdel_bd_gen hlam_Δ hx_bd_all hy_lam_bd hBy_bd
          hbd_fx hbd_fy (fun ε hε ↦ let ⟨δ, hδ, h⟩ := h_fo_err ε hε
            ⟨δ, hδ, fun hlam hs hlt hx hy ↦ (h hlam hs hlt hx hy).2⟩)
          hf_before_bound hf_lam_int hf_star_int hf_split_t₀ hspike_τ_f h_jump_f
          (fun _ _ ↦ rfl) h_after_f hq_del_eq
      have h_adj := retarded_pmp_long_adj P hΔ hτ hlong A_lin B_lin Dx_f Dy_f y y₁ hp_pc1
        hy₁_pc1' hFy₁_ode' hy₂_pc1 hy₂_start hFy₂_ode hy_on_Ico' hB_apc hAB_y₂_int hDx_y_int
        hy_del_apc hDy_y_int hDy_ind_int h_ode_p
        (fun s hs v_e ↦ by dsimp only [vStar] at hadj_x_inner; exact hadj_x_inner s hs v_e)
        hadj_y_inner
      exact ⟨hq_t₁, hf_all, h_adj⟩
  obtain ⟨hq_t₁, hf_all, h_adj⟩ := h_core
  have hS_lim : Tendsto (fun lam ↦ lam⁻¹ * (P.S (x_lam lam P.t₁) - P.S (xStar P.t₁)))
      (𝓝[>] 0) (𝓝 ⟪gradient P.S (xStar P.t₁), y P.t₁⟫) := by
    let gS : ℝ → E := fun r ↦ if r ∈ Ioo 0 δ_min then x_lam r P.t₁ else xStar P.t₁
    have hgS0 : gS 0 = xStar P.t₁ := by simp [gS]
    have hgS_hd : HasDerivWithinAt gS (y P.t₁) (Ioi 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)]
      refine hq_t₁.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ_min] with r hr
      rw [slope_def_module, sub_zero, hgS0]; simp [gS, q_lam, hr.1, hr.2]
    have hS_fderiv : HasFDerivAt P.S
        (InnerProductSpace.toDual ℝ E (gradient P.S (xStar P.t₁))) (gS 0) := by
      rw [hgS0]; exact hasGradientAt_iff_hasFDerivAt.mp hS_diff.hasGradientAt
    have hS_hd := hS_fderiv.comp_hasDerivWithinAt 0 hgS_hd
    rw [InnerProductSpace.toDual_apply_apply] at hS_hd
    refine ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hS_hd).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
    change slope (fun r ↦ P.S (gS r)) 0 lam = _
    rw [slope_def_field, sub_zero, hgS0, div_eq_inv_mul]; simp [gS, hlam.1, hlam.2]
  have hJ_lim := hf_all.add hS_lim
  have hJ_nn : ∀ᶠ lam in 𝓝[>] 0,
      (0 : ℝ) ≤ (lam⁻¹ * ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s)) +
        lam⁻¹ * (P.S (x_lam lam P.t₁) - P.S (xStar P.t₁)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
    have hmin_lam := hmin_prop (x_lam lam) (u_lam lam) (hx_adm lam hlam) fun t ht_m ↦
      (hx_bd_all lam hlam t ht_m).trans_lt (((hlam_CK hlam).trans_lt (half_lt_self hγ₀)).trans
        hγ₀_eps)
    have hsub_int : (∫ s in P.t₀..P.t₁, f_lam lam s) - ∫ s in P.t₀..P.t₁, f_star s =
        ∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s) :=
      (intervalIntegral.integral_sub (hf_lam_int hlam) hf_star_int).symm
    have hobj_diff : P.objective (x_lam lam) (u_lam lam) - P.objective xStar uStar =
        (∫ s in P.t₀..P.t₁, (f_lam lam s - f_star s)) +
          (P.S (x_lam lam P.t₁) - P.S (xStar P.t₁)) := by
      rw [P.objective_apply, P.objective_apply]; dsimp only [f_lam, f_star] at hsub_int; linarith
    have hmul : 0 ≤ lam⁻¹ * (P.objective (x_lam lam) (u_lam lam) - P.objective xStar uStar) :=
      mul_nonneg (inv_nonneg.mpr hlam.1.le) (sub_nonneg.mpr hmin_lam)
    rw [hobj_diff, mul_add] at hmul; exact hmul
  have h_ineq : (0 : ℝ) ≤ _ := ge_of_tendsto hJ_lim hJ_nn
  rw [hp_t₁, inner_neg_left] at h_adj
  rcases lt_or_gt_of_ne hτ_ne_delay.symm with hshort | hlong
  · have hnot : τ ∉ Icc P.t₀ (P.t₁ - P.Δ) := fun hm ↦ by linarith [hm.2]
    simp only [ite_eq_right hshort.not_gt, add_zero, sub_zero, Icc_eq_empty_of_lt hshort,
      indicator_empty, intervalIntegral.integral_zero] at h_ineq h_adj
    rw [RetardedControlProblem.retardedPontryagin_apply,
      RetardedControlProblem.retardedPontryagin_apply,
      indicator_of_notMem hnot, indicator_of_notMem hnot, add_zero, add_zero]
    rw [hy₁_τ, inner_sub_right] at h_adj; dsimp only [f_star, vStar] at h_ineq h_adj; linarith
  · have hmem : τ ∈ Icc P.t₀ (P.t₁ - P.Δ) := ⟨hτ.1.le, by linarith⟩
    rw [ite_eq_left hlong] at h_ineq h_adj
    simp only [RetardedControlProblem.retardedPontryagin_apply, indicator_of_mem hmem]
    rw [hy₁_τ, inner_sub_right, inner_sub_right] at h_adj
    dsimp only [f_star, vStar] at h_ineq h_adj; linarith
end MaximumPrinciple
end Papers.arxiv_2503_07134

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

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_16864.Dissipation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite-Length Kurdyka–Łojasiewicz Trajectory Convergence and Semialgebraic / Coercive Corollaries

Formalization of `Theorem \ref{convergence}`, `Corollary \ref{sa}`, and
`Remark \ref{cond-x-bound}` (Section 4) of Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`).

## Main declarations

* `Papers.arxiv_2510_16864.exists_dissipation_ratio_bounds`: quantitative ratio lower bound
  `c_m * (‖x'‖ + (1 / t) ‖x''‖) ≤ -(A(t) ‖x''‖² + B(t) ‖x'‖²) / (q(t) ‖x''‖ + p(t) ‖x'‖)` and
  gradient-bound comparison `q(t) ‖x''‖ + p(t) ‖x'‖ ≤ (c_p / t) * (‖x'‖ + (1 / t) ‖x''‖)`.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.eventually_const_of_regEnergy_eq`:
  finite-time stationarity when `regEnergy g (trajUV tBar) = c_inf` (`Case I` of
  `Theorem \ref{convergence}`).
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.converges_of_isKLPotential`:
  `Theorem \ref{convergence}` (`x' ∈ L¹`, `(1 / t) • x'' ∈ L¹`, and
  `x(t) → xBar ∈ criticalPoints g`).
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.converges_of_isSemialgebraic`:
  `Corollary \ref{sa}` on `EuclideanSpace ℝ (Fin n)` via Bolte–Daniilidis–Lewis semialgebraic KL.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.bddBelow_and_isBounded_of_coercive`:
  `Remark \ref{cond-x-bound}` showing coercivity of `g` implies both boundedness from below of `g`
  and boundedness of every strong global trajectory `x` on `[t₀, ∞)`.

## Source correspondence

* `correctednewsys.tex`, Section 4:
  - `Theorem \ref{convergence}` (lines 595–670):
    `IsStrongGlobalSolution.eventually_const_of_regEnergy_eq`,
    `IsStrongGlobalSolution.converges_of_isKLPotential`.
  - `Corollary \ref{sa}` (lines 674–680): `IsStrongGlobalSolution.converges_of_isSemialgebraic`.
  - `Remark \ref{cond-x-bound}` (lines 684–694):
    `IsStrongGlobalSolution.bddBelow_and_isBounded_of_coercive`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section Helpers

private lemma antitoneOn_regEnergy_trajUV {H : Type*} [NormedAddCommGroup H]
    {g : H → ℝ} {t₁ : ℝ} {uv : ℝ → WithLp 2 (H × H)}
    (hH_ac : IsLocallyAbsContOn t₁ (fun t ↦ regEnergy g (uv t)))
    (hH_deriv : ∀ t ≥ t₁, deriv (fun s ↦ regEnergy g (uv s)) t ≤ 0) :
    AntitoneOn (fun t ↦ regEnergy g (uv t)) (Ici t₁) := by
  have h0 := ODE.antitoneOn_sub_intervalIntegral_posPart_of_ae_deriv_le (G := fun _ ↦ 0)
    hH_ac (locallyIntegrableOn_const 0)
    ((ae_restrict_mem measurableSet_Ici).mono hH_deriv)
  simpa using h0

end Helpers

section GlobalKLConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Ratio lower bound from the proofs of `Theorem \ref{convergence}` and
`Theorem \ref{th-conv-rate}` (`\eqref{e18}`): above `t₁ = lyapunovStartTime t₀ beta`, there exists
`c_m > 0` such that whenever `q(t) ‖x''‖ + p(t) ‖x'‖ > 0`,
`-(A(t) ‖x''‖² + B(t) ‖x'‖²) / (q(t) ‖x''‖ + p(t) ‖x'‖) ≥ c_m * (‖x'‖ + (1 / t) ‖x''‖)`,
and `q(t) ‖x''‖ + p(t) ‖x'‖ ≤ (c_p / t) * (‖x'‖ + (1 / t) ‖x''‖)`. -/
theorem exists_dissipation_ratio_bounds {L t₀ lam gamma beta : ℝ}
    (hL : 0 ≤ L) (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta) :
    let t₁ := lyapunovStartTime t₀ beta
    ∃ c_m > (0 : ℝ), ∃ c_p > (0 : ℝ), ∀ t ≥ t₁, ∀ d1 d2 : ℝ, 0 ≤ d1 → 0 ≤ d2 →
      gradBoundQ lam t * d2 + gradBoundP L lam gamma beta t * d1 ≤
        (c_p / t) * (d1 + (1 / t) * d2) ∧
      (0 < gradBoundQ lam t * d2 + gradBoundP L lam gamma beta t * d1 →
        c_m * (d1 + (1 / t) * d2) ≤
          -(dissipCoeffA L lam beta t * d2 ^ 2 + dissipCoeffB L lam gamma beta t * d1 ^ 2) /
            (gradBoundQ lam t * d2 + gradBoundP L lam gamma beta t * d1)) := by
  intro t₁
  obtain ⟨_, h1_lt_t₁, hw_pos, hA_le, hcA_pos, hB_le, hcB_pos⟩ :=
    lyapunov_coeff_bounds hL ht₀ hlam hgamma hbeta
  let M_p : ℝ := L * beta + gamma + 2 * Real.sqrt (beta * gamma + lam)
  have hMp_pos : 0 < M_p := by
    have hs : 0 < Real.sqrt (beta * gamma + lam) :=
      Real.sqrt_pos.2 (add_pos (mul_pos hbeta.1 hgamma) hlam)
    have h1 : 0 ≤ L * beta := mul_nonneg hL hbeta.1.le
    dsimp [M_p]; linarith
  let c_p : ℝ := max lam M_p
  have hcp_pos : 0 < c_p := lt_of_lt_of_le hlam (le_max_left _ _)
  set cA : ℝ := beta * lam - L * beta ^ 3 / 2
  set cB : ℝ := gamma - 3 * L * beta / 2
  let D1 : ℝ := (3 / 2 : ℝ) * lam + M_p / 2
  let D2 : ℝ := (3 / 2 : ℝ) * M_p + lam / 2
  have hD1_pos : 0 < D1 := by dsimp [D1]; positivity
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  let c_m : ℝ := min (cA / D1) (cB / D2)
  have hcm_pos : 0 < c_m := lt_min (div_pos hcA_pos hD1_pos) (div_pos hcB_pos hD2_pos)
  refine ⟨c_m, hcm_pos, c_p, hcp_pos, fun t ht d1 d2 hd1 hd2 ↦ ?_⟩
  have ht1 : 1 ≤ t := h1_lt_t₁.le.trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hp_le : gradBoundP L lam gamma beta t ≤ M_p / t := by
    rw [gradBoundP_def]
    have hsqrt_le : Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) ≤
        Real.sqrt (beta * gamma + lam) / t := by
      have hbl : 0 ≤ beta * lam := mul_nonneg hbeta.1.le hlam.le
      have hdiv_nonneg : 0 ≤ beta * lam / t ^ 4 := div_nonneg hbl (by positivity)
      have hbg : 0 ≤ beta * gamma + lam := by nlinarith [hbeta.1, hgamma]
      rw [← Real.sqrt_sq ht_pos.le, ← Real.sqrt_div hbg, Real.sqrt_sq ht_pos.le]
      refine Real.sqrt_le_sqrt ?_
      linarith
    have hsum : L * beta / t + gamma / t + 2 * (Real.sqrt (beta * gamma + lam) / t) = M_p / t := by
      dsimp [M_p]; ring
    linarith
  have hp_pos : 0 < gradBoundP L lam gamma beta t := by
    rw [gradBoundP_def]
    have := Real.sqrt_pos.2 (hw_pos t ht)
    have := hbeta.1
    positivity
  have hq_pos : 0 < gradBoundQ lam t := by rw [gradBoundQ_def]; positivity
  refine ⟨?_, fun hden_pos ↦ ?_⟩
  · rw [gradBoundQ_def]
    have h1 : lam / t ^ 2 ≤ (c_p / t) * (1 / t) := by
      have : lam ≤ c_p := le_max_left _ _
      calc lam / t ^ 2 ≤ c_p / t ^ 2 := div_le_div_of_nonneg_right this (by positivity)
        _ = (c_p / t) * (1 / t) := by ring
    have h2 : gradBoundP L lam gamma beta t ≤ c_p / t :=
      hp_le.trans (div_le_div_of_nonneg_right (le_max_right _ _) ht_pos.le)
    nlinarith [mul_le_mul_of_nonneg_right h1 hd2, mul_le_mul_of_nonneg_right h2 hd1]
  · rw [le_div_iff₀ hden_pos]
    set q := gradBoundQ lam t
    set p := gradBoundP L lam gamma beta t
    have hprod_expand :
        (d1 + (1 / t) * d2) * (q * d2 + p * d1) ≤
          ((3 / 2 : ℝ) * (q / t) + p / (2 * t ^ 2)) * d2 ^ 2 +
            ((3 / 2 : ℝ) * p + t * q / 2) * d1 ^ 2 := by
      have ham : (t * q + p) * (d1 * ((1 / t) * d2)) ≤
          ((t * q + p) / 2) * (d1 ^ 2 + ((1 / t) * d2) ^ 2) := by
        have hsq : 0 ≤ (d1 - (1 / t) * d2) ^ 2 := sq_nonneg _
        have htp : 0 ≤ t * q + p := by positivity
        nlinarith [mul_nonneg htp hsq]
      have hid : (d1 + (1 / t) * d2) * (q * d2 + p * d1) =
          (q / t) * d2 ^ 2 + p * d1 ^ 2 + (t * q + p) * (d1 * ((1 / t) * d2)) := by
        field_simp [ht_pos.ne']; ring
      have hrhs : (q / t) * d2 ^ 2 + p * d1 ^ 2 +
          ((t * q + p) / 2) * (d1 ^ 2 + ((1 / t) * d2) ^ 2) =
          ((3 / 2 : ℝ) * (q / t) + p / (2 * t ^ 2)) * d2 ^ 2 +
            ((3 / 2 : ℝ) * p + t * q / 2) * d1 ^ 2 := by
        field_simp [ht_pos.ne']; ring
      linarith
    have hc1 : (3 / 2 : ℝ) * (q / t) + p / (2 * t ^ 2) ≤ D1 / t ^ 3 := by
      dsimp [q]; rw [gradBoundQ_def]
      have hp_t2 : p / (2 * t ^ 2) ≤ (M_p / 2) / t ^ 3 := by
        calc p / (2 * t ^ 2) ≤ (M_p / t) / (2 * t ^ 2) :=
              div_le_div_of_nonneg_right hp_le (by positivity)
          _ = (M_p / 2) / t ^ 3 := by field_simp [ht_pos.ne']
      have hq_t : (3 / 2 : ℝ) * ((lam / t ^ 2) / t) = ((3 / 2 : ℝ) * lam) / t ^ 3 := by
        field_simp [ht_pos.ne']
      have hsum : ((3 / 2 : ℝ) * lam) / t ^ 3 + (M_p / 2) / t ^ 3 = D1 / t ^ 3 := by
        dsimp [D1]; ring
      linarith
    have hc2 : (3 / 2 : ℝ) * p + t * q / 2 ≤ D2 / t := by
      dsimp [q]; rw [gradBoundQ_def]
      have hp3 : (3 / 2 : ℝ) * p ≤ ((3 / 2 : ℝ) * M_p) / t := by
        calc (3 / 2 : ℝ) * p ≤ (3 / 2 : ℝ) * (M_p / t) := by linarith
          _ = ((3 / 2 : ℝ) * M_p) / t := by ring
      have hqt : t * (lam / t ^ 2) / 2 = (lam / 2) / t := by field_simp [ht_pos.ne']
      have hsum : ((3 / 2 : ℝ) * M_p) / t + (lam / 2) / t = D2 / t := by
        dsimp [D2]; ring
      linarith
    have hcm1 : c_m * (D1 / t ^ 3) ≤ -dissipCoeffA L lam beta t := by
      have h1 : c_m * D1 ≤ cA :=
        (le_div_iff₀ hD1_pos).1 (min_le_left (cA / D1) (cB / D2))
      calc c_m * (D1 / t ^ 3) = (c_m * D1) / t ^ 3 := by ring
        _ ≤ cA / t ^ 3 := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ -dissipCoeffA L lam beta t := by linarith [hA_le t ht]
    have hcm2 : c_m * (D2 / t) ≤ -dissipCoeffB L lam gamma beta t := by
      have h1 : c_m * D2 ≤ cB :=
        (le_div_iff₀ hD2_pos).1 (min_le_right (cA / D1) (cB / D2))
      calc c_m * (D2 / t) = (c_m * D2) / t := by ring
        _ ≤ cB / t := div_le_div_of_nonneg_right h1 ht_pos.le
        _ ≤ -dissipCoeffB L lam gamma beta t := by linarith [hB_le t ht]
    calc c_m * (d1 + (1 / t) * d2) * (q * d2 + p * d1)
        = c_m * ((d1 + (1 / t) * d2) * (q * d2 + p * d1)) := by ring
      _ ≤ c_m * (((3 / 2 : ℝ) * (q / t) + p / (2 * t ^ 2)) * d2 ^ 2 +
            ((3 / 2 : ℝ) * p + t * q / 2) * d1 ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_expand hcm_pos.le
      _ ≤ c_m * ((D1 / t ^ 3) * d2 ^ 2 + (D2 / t) * d1 ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)))
            hcm_pos.le
      _ = (c_m * (D1 / t ^ 3)) * d2 ^ 2 + (c_m * (D2 / t)) * d1 ^ 2 := by ring
      _ ≤ (-dissipCoeffA L lam beta t) * d2 ^ 2 + (-dissipCoeffB L lam gamma beta t) * d1 ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hcm1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hcm2 (sq_nonneg _))
      _ = -(dissipCoeffA L lam beta t * d2 ^ 2 + dissipCoeffB L lam gamma beta t * d1 ^ 2) := by
          ring

/-- If `regEnergy g (trajUV tBar) = c_inf` at some `tBar ≥ t₁` where `c_inf` is the limit of
`regEnergy g (trajUV t)`, then `deriv x t = 0`, `deriv (deriv x) t = 0`, and `x` is constant on
`[tBar, ∞)` (`Case I` of `Theorem \ref{convergence}`). -/
theorem IsStrongGlobalSolution.eventually_const_of_regEnergy_eq
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    {c_inf tBar : ℝ}
    (hH_lim : Tendsto (fun t ↦ regEnergy g (trajUV lam gamma beta x t)) atTop (𝓝 c_inf))
    (htBar : lyapunovStartTime t₀ beta ≤ tBar)
    (heq_tBar : regEnergy g (trajUV lam gamma beta x tBar) = c_inf) :
    ∀ t ≥ tBar, deriv x t = 0 ∧ deriv (deriv x) t = 0 ∧ x t = x tBar := by
  obtain ⟨_, _, hH_ac, hH_deriv, _, _, _, _⟩ :=
    hx.regEnergy_properties hg hbdd_g ht₀ hlam hgamma hbeta
  obtain ⟨ht₀₁, h1_lt_t₁, _, hA_le, hcA_pos, hB_le, hcB_pos⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  set t₁ := lyapunovStartTime t₀ beta
  set uv := trajUV lam gamma beta x
  have hanti : AntitoneOn (fun t ↦ regEnergy g (uv t)) (Ici t₁) :=
    antitoneOn_regEnergy_trajUV hH_ac fun t ht ↦ (hH_deriv t ht).1.trans (hH_deriv t ht).2
  have hge_lim : ∀ t ≥ t₁, c_inf ≤ regEnergy g (uv t) := fun t ht ↦
    le_of_tendsto_of_tendsto hH_lim tendsto_const_nhds
      ((eventually_ge_atTop t).mono fun s hs ↦ hanti ht (ht.trans hs) hs)
  have hconst_on : ∀ t ≥ tBar, regEnergy g (uv t) = c_inf := fun t ht ↦
    le_antisymm ((hanti htBar (htBar.trans ht) ht).trans_eq heq_tBar) (hge_lim t (htBar.trans ht))
  have hderiv_zero : ∀ t > tBar, deriv (fun s ↦ regEnergy g (uv s)) t = 0 := fun t ht ↦ by
    have hev : (fun s ↦ regEnergy g (uv s)) =ᶠ[𝓝 t] fun _ ↦ c_inf :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦ hconst_on s (mem_Ioi.1 hs).le
    rw [hev.deriv_eq, deriv_const]
  have hzero_gt : ∀ t > tBar, deriv x t = 0 ∧ deriv (deriv x) t = 0 := fun t ht ↦ by
    have ht_t₁ : t₁ ≤ t := htBar.trans ht.le
    have ht_pos : 0 < t := zero_lt_one.trans_le (h1_lt_t₁.le.trans ht_t₁)
    have hdle := (hH_deriv t ht_t₁).1
    rw [hderiv_zero t ht] at hdle
    have hA_bound := mul_le_mul_of_nonneg_right (hA_le t ht_t₁) (sq_nonneg ‖deriv (deriv x) t‖)
    have hB_bound := mul_le_mul_of_nonneg_right (hB_le t ht_t₁) (sq_nonneg ‖deriv x t‖)
    have hsum_zero : (beta * lam - L * beta ^ 3 / 2) / t ^ 3 * ‖deriv (deriv x) t‖ ^ 2 +
        (gamma - 3 * L * beta / 2) / t * ‖deriv x t‖ ^ 2 ≤ 0 := by linarith
    have hc1_pos : 0 < (beta * lam - L * beta ^ 3 / 2) / t ^ 3 := div_pos hcA_pos (by positivity)
    have hc2_pos : 0 < (gamma - 3 * L * beta / 2) / t := div_pos hcB_pos ht_pos
    have hn1_nn : 0 ≤ (beta * lam - L * beta ^ 3 / 2) / t ^ 3 * ‖deriv (deriv x) t‖ ^ 2 :=
      mul_nonneg hc1_pos.le (sq_nonneg _)
    have hn2_nn : 0 ≤ (gamma - 3 * L * beta / 2) / t * ‖deriv x t‖ ^ 2 :=
      mul_nonneg hc2_pos.le (sq_nonneg _)
    have hdx0 : deriv x t = 0 := by
      have hsq0 : ‖deriv x t‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    have hddx0 : deriv (deriv x) t = 0 := by
      have hsq0 : ‖deriv (deriv x) t‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    exact ⟨hdx0, hddx0⟩
  have hzero_ge : ∀ t ≥ tBar, deriv x t = 0 ∧ deriv (deriv x) t = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · let seq : ℕ → ℝ := fun n ↦ tBar + 1 / ((n : ℝ) + 1)
      have hseq_gt : ∀ n : ℕ, tBar < seq n := fun n ↦ by
        dsimp [seq]
        exact lt_add_of_pos_right tBar (one_div_pos.2 (Nat.cast_add_one_pos n))
      have hseq_nhds : Tendsto seq atTop (𝓝[Ici t₀] tBar) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ (ht₀₁.le.trans htBar).trans (hseq_gt n).le⟩
        simpa [seq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hdx_lim1 : Tendsto (deriv x ∘ seq) atTop (𝓝 (deriv x tBar)) :=
        (hx.absCont_deriv.continuousOn tBar (ht₀₁.le.trans htBar)).tendsto.comp hseq_nhds
      have hdx_lim2 : Tendsto (deriv x ∘ seq) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n ↦ ((hzero_gt (seq n) (hseq_gt n)).1).symm
      have hddx_lim1 : Tendsto (deriv (deriv x) ∘ seq) atTop (𝓝 (deriv (deriv x) tBar)) :=
        (hx.absCont_secondDeriv.continuousOn tBar (ht₀₁.le.trans htBar)).tendsto.comp hseq_nhds
      have hddx_lim2 : Tendsto (deriv (deriv x) ∘ seq) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n ↦ ((hzero_gt (seq n) (hseq_gt n)).2).symm
      exact ⟨tendsto_nhds_unique hdx_lim1 hdx_lim2, tendsto_nhds_unique hddx_lim1 hddx_lim2⟩
    · exact hzero_gt t hgt
  intro t ht
  refine ⟨(hzero_ge t ht).1, (hzero_ge t ht).2, ?_⟩
  have hftc :=
    (hx.absCont tBar t (ht₀₁.le.trans htBar) ht).integral_deriv_eq_sub_of_finiteDimensional
  have hint_zero : ∫ s in tBar..t, deriv x s = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      (hzero_ge s (by rw [uIcc_of_le ht] at hs; exact hs.1)).1]
    simp
  rw [hint_zero] at hftc
  exact sub_eq_zero.1 hftc.symm

/-- **Main global finite-length convergence theorem (`Theorem \ref{convergence}`)**:
for an `L`-smooth function `g : H → ℝ` bounded from below on a finite-dimensional real Hilbert
space `H` and any strong global solution `x` on `[t₀, ∞)` (`t₀ > 0`, `λ > 0`, `γ > 0`), if `x`
is bounded on `[t₀, ∞)` and the regularized potential `regEnergy g` satisfies `IsKLPotential`,
then:
1. `deriv x ∈ L¹([t₀, ∞), H)` (`(a)`);
2. `t ↦ (1 / t) • deriv (deriv x) t ∈ L¹([t₀, ∞), H)` (`(b)`);
3. there exists `xBar ∈ criticalPoints g` such that `lim_{t → +∞} x(t) = xBar` (`(c)`). -/
theorem IsStrongGlobalSolution.converges_of_isKLPotential
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    (hbdd_x : Bornology.IsBounded (x '' Ici t₀))
    (hKL : IsKLPotential (regEnergy g)) :
    IntegrableOn (deriv x) (Ici t₀) ∧
      IntegrableOn (fun t ↦ (1 / t) • deriv (deriv x) t) (Ici t₀) ∧
      ∃ xBar ∈ criticalPoints g, Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨beta, hbeta⟩ := exists_validBeta hg.nonneg hlam hgamma
  obtain ⟨ht₀₁, _, _, _, _, _, _⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  set t₁ := lyapunovStartTime t₀ beta
  set uv := trajUV lam gamma beta x
  obtain ⟨_, _, hH_ac, hH_deriv, ⟨c_inf, hH_lim, _, hH_const⟩, _, hgrad_H_le, _⟩ :=
    hx.regEnergy_properties hg hbdd_g ht₀ hlam hgamma hbeta
  obtain ⟨hΩ_ne, hΩ_comp, hdist_Ω⟩ :=
    hx.regEnergy_compact_omegaLimitSet hg hbdd_g ht₀ hlam hgamma hbeta hbdd_x
  obtain ⟨_, _, _, _, _, homega_crit⟩ := hx.asymptotic_regularity hg hbdd_g ht₀ hlam hgamma
  have hdx_cont : ContinuousOn (deriv x) (Ici t₀) := hx.absCont_deriv.continuousOn
  have hddx_t_cont : ContinuousOn (fun t ↦ (1 / t) • deriv (deriv x) t) (Ici t₀) :=
    (continuousOn_const.div continuousOn_id fun t ht ↦ (ht₀.trans_le ht).ne').smul
      hx.absCont_secondDeriv.continuousOn
  have htotal_int : IntegrableOn
      (fun t ↦ ‖deriv x t‖ + (1 / t) * ‖deriv (deriv x) t‖) (Ici t₀) := by
    have htot_cont : ContinuousOn
        (fun t ↦ ‖deriv x t‖ + (1 / t) * ‖deriv (deriv x) t‖) (Ici t₀) :=
      hdx_cont.norm.add
        ((continuousOn_const.div continuousOn_id fun t ht ↦ (ht₀.trans_le ht).ne').mul
          hx.absCont_secondDeriv.continuousOn.norm)
    by_cases hcase1 : ∃ tBar ≥ t₁, regEnergy g (uv tBar) = c_inf
    · obtain ⟨tBar, htBar, heq_tBar⟩ := hcase1
      have hconst := hx.eventually_const_of_regEnergy_eq hg hbdd_g ht₀ hlam hgamma hbeta
        hH_lim htBar heq_tBar
      refine integrableOn_of_continuousOn_tail (ht₀₁.le.trans htBar) htot_cont ?_
      exact IntegrableOn.congr_fun (integrable_zero ℝ ℝ (volume.restrict (Ici tBar)))
        (fun t ht ↦ by
          obtain ⟨h1, h2, _⟩ := hconst t ht
          simp [h1, h2])
        measurableSet_Ici
    · push Not at hcase1
      have hanti : AntitoneOn (fun t ↦ regEnergy g (uv t)) (Ici t₁) :=
        antitoneOn_regEnergy_trajUV hH_ac fun t ht ↦ (hH_deriv t ht).1.trans (hH_deriv t ht).2
      have hgt_all : ∀ t ≥ t₁, c_inf < regEnergy g (uv t) := fun t ht ↦ by
        have hge : c_inf ≤ regEnergy g (uv t) :=
          le_of_tendsto_of_tendsto hH_lim tendsto_const_nhds
            ((eventually_ge_atTop t).mono fun s hs ↦ hanti ht (ht.trans hs) hs)
        exact lt_of_le_of_ne hge (Ne.symm (hcase1 t ht))
      obtain ⟨ε, hε, η, hη, φ, hdes, hunif⟩ :=
        exists_uniform_kl_of_isCompact hΩ_comp hΩ_ne hH_const (fun z _ ↦ hKL z)
      obtain ⟨t₂, ht₂⟩ := eventually_atTop.1 (hdist_Ω.eventually (Iio_mem_nhds hε))
      obtain ⟨t₃, ht₃⟩ := eventually_atTop.1
        (hH_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_inf hη)))
      let T : ℝ := max t₁ (max t₂ t₃)
      have hT_ge_t₁ : t₁ ≤ T := le_max_left _ _
      have hT_ge_t₂ : t₂ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
      have hT_ge_t₃ : t₃ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
      obtain ⟨c_m, hcm_pos, _, _, hratio⟩ :=
        exists_dissipation_ratio_bounds hg.nonneg ht₀ hlam hgamma hbeta
      let Φ : ℝ → ℝ := fun t ↦ φ (regEnergy g (uv t) - c_inf)
      have hkl_on_T : ∀ t ≥ T,
          c_inf < regEnergy g (uv t) ∧ regEnergy g (uv t) < c_inf + η ∧
            1 ≤ deriv φ (regEnergy g (uv t) - c_inf) * ‖gradient (regEnergy g) (uv t)‖ := by
        intro t ht
        have hgt := hgt_all t (hT_ge_t₁.trans ht)
        have hlt := ht₃ t (hT_ge_t₃.trans ht)
        have hdist := ht₂ t (hT_ge_t₂.trans ht)
        exact ⟨hgt, hlt, hunif (uv t) hdist hgt hlt⟩
      have hΦ_ac : ∀ T_end ≥ T, AbsolutelyContinuousOnInterval Φ T T_end := fun T_end hTend ↦ by
        have hH_T := hH_ac T T_end hT_ge_t₁ hTend
        have hsub_ac :
            AbsolutelyContinuousOnInterval (fun s ↦ regEnergy g (uv s) - c_inf) T T_end :=
          hH_T.add (LipschitzWith.const (-c_inf)).lipschitzOnWith.absolutelyContinuousOnInterval
        exact hsub_ac.comp_of_contDiffAt fun r ⟨s, hs, hrs⟩ ↦ by
          rw [uIcc_of_le hTend] at hs
          obtain ⟨hgt, hlt, _⟩ := hkl_on_T s hs.1
          have hr_mem : r ∈ Ioo 0 η := by rw [← hrs]; exact ⟨sub_pos.2 hgt, by linarith⟩
          exact (VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hdes).contDiffAt
            (isOpen_Ioo.mem_nhds hr_mem)
      have hΦ_deriv_ae : ∀ T_end ≥ T, ∀ᵐ s ∂volume.restrict (Icc T T_end),
          deriv Φ s ≤ -c_m * (‖deriv x s‖ + (1 / s) * ‖deriv (deriv x) s‖) := by
        intro T_end hTend
        have hdiff_H : ∀ᵐ s ∂volume.restrict (Icc T T_end),
            DifferentiableAt ℝ (fun τ ↦ regEnergy g (uv τ)) s := by
          rw [ae_restrict_iff' measurableSet_Icc]
          exact (hH_ac T T_end hT_ge_t₁ hTend).ae_differentiableAt.mono fun s hs hsmem ↦
            hs (uIcc_of_le hTend ▸ hsmem)
        filter_upwards [hdiff_H, ae_restrict_mem measurableSet_Icc] with s hs_diff hs
        have hs_T : T ≤ s := hs.1
        have hs_t₁ : t₁ ≤ s := hT_ge_t₁.trans hs_T
        obtain ⟨hgt, hlt, hkl_s⟩ := hkl_on_T s hs_T
        have hr_mem : regEnergy g (uv s) - c_inf ∈ Ioo 0 η := ⟨sub_pos.2 hgt, by linarith⟩
        have hd_φ := (hdes.differentiableAt hr_mem).hasDerivAt
        have hd_sub : HasDerivAt (fun τ ↦ regEnergy g (uv τ) - c_inf)
            (deriv (fun τ ↦ regEnergy g (uv τ)) s) s := by
          simpa using hs_diff.hasDerivAt.sub_const c_inf
        have hd_Φ : HasDerivAt Φ
            (deriv φ (regEnergy g (uv s) - c_inf) * deriv (fun τ ↦ regEnergy g (uv τ)) s) s :=
          hd_φ.comp s hd_sub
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
          _ ≤ -(c_m * (‖deriv x s‖ + (1 / s) * ‖deriv (deriv x) s‖)) := neg_le_neg hrat_le
          _ = -c_m * (‖deriv x s‖ + (1 / s) * ‖deriv (deriv x) s‖) := by ring
      have hscaled_tail : IntegrableOn
          (fun s ↦ c_m * (‖deriv x s‖ + (1 / s) * ‖deriv (deriv x) s‖)) (Ici t₀) := by
        refine integrableOn_of_continuousOn_bdd_intervalIntegral (M := Φ T) (ht₀₁.le.trans hT_ge_t₁)
          ((continuousOn_const.mul htot_cont).congr (fun _ _ ↦ rfl))
          (fun s hs ↦ by
            have hs_pos : 0 < s := ht₀.trans_le ((ht₀₁.le.trans hT_ge_t₁).trans hs)
            positivity)
          (fun T_end hTend ↦ ?_)
        have hΦac := hΦ_ac T_end hTend
        have hint := intervalIntegral.integral_mono_ae_restrict hTend hΦac.intervalIntegrable_deriv
          (((continuousOn_const.mul htot_cont).mono
            (by rw [uIcc_of_le hTend]; exact fun s hs ↦
              (ht₀₁.le.trans hT_ge_t₁).trans hs.1)).neg.intervalIntegrable)
          ((hΦ_deriv_ae T_end hTend).mono fun s hs ↦ by
            change deriv Φ s ≤
              -((fun s ↦ c_m * (‖deriv x s‖ + 1 / s * ‖deriv (deriv x) s‖)) s)
            linarith)
        rw [hΦac.integral_deriv_eq_sub] at hint
        change Φ T_end - Φ T ≤
          ∫ s in T..T_end, -(c_m * (‖deriv x s‖ + 1 / s * ‖deriv (deriv x) s‖)) at hint
        rw [intervalIntegral.integral_neg] at hint
        obtain ⟨hgt_end, hlt_end, _⟩ := hkl_on_T T_end hTend
        have hΦ_nonneg : 0 ≤ Φ T_end :=
          hdes.nonneg ⟨(sub_pos.2 hgt_end).le, by linarith⟩
        linarith
      simpa [IntegrableOn, inv_mul_cancel_left₀ hcm_pos.ne'] using hscaled_tail.const_mul c_m⁻¹
  have hdx_int_L1 : IntegrableOn (deriv x) (Ici t₀) := by
    refine htotal_int.mono' (hdx_cont.aestronglyMeasurable measurableSet_Ici) ?_
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hnn : 0 ≤ (1 / t) * ‖deriv (deriv x) t‖ := by positivity
    linarith
  have hddx_int_L1 : IntegrableOn (fun t ↦ (1 / t) • deriv (deriv x) t) (Ici t₀) := by
    refine htotal_int.mono' (hddx_t_cont.aestronglyMeasurable measurableSet_Ici) ?_
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₀.trans_le ht
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_nonneg (deriv x t)]
  have hx_tendsto : ∃ xBar ∈ criticalPoints g, Tendsto x atTop (𝓝 xBar) := by
    have hlim_int : Tendsto (fun t ↦ ∫ s in t₀..t, deriv x s) atTop
        (𝓝 (∫ s in Ioi t₀, deriv x s)) :=
      intervalIntegral_tendsto_integral_Ioi t₀ (hdx_int_L1.mono_set Ioi_subset_Ici_self) tendsto_id
    let xBar : H := x t₀ + ∫ s in Ioi t₀, deriv x s
    have hx_lim : Tendsto x atTop (𝓝 xBar) := by
      refine (tendsto_const_nhds.add hlim_int).congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hftc := (hx.absCont t₀ t le_rfl ht).integral_deriv_eq_sub_of_finiteDimensional
      rw [hftc, add_sub_cancel]
    have hxBar_omega : xBar ∈ ODE.omegaLimitSet x := ODE.mem_omegaLimitSet_of_tendsto hx_lim
    exact ⟨xBar, homega_crit hxBar_omega, hx_lim⟩
  exact ⟨hdx_int_L1, hddx_int_L1, hx_tendsto⟩

end GlobalKLConvergence

section SemialgebraicAndCoercive

/-- **Semialgebraic global convergence (`Corollary \ref{sa}`)**:
if `g : EuclideanSpace ℝ (Fin n) → ℝ` is `L`-smooth, bounded from below, and semialgebraic in the
sense of `TauCeti.IsSemialgebraicMap` (in standard coordinates `(Fin n → ℝ) → (Unit → ℝ)`), then
every bounded strong global solution `x` on `[t₀, ∞)` (`t₀ > 0`, `λ > 0`, `γ > 0`) satisfies all
conclusions of `Theorem \ref{convergence}`: `x' ∈ L¹`, `(1 / t) • x'' ∈ L¹`, and `x(t)` converges
to a critical point of `g`. -/
theorem IsStrongGlobalSolution.converges_of_isSemialgebraic {n : ℕ}
    {L : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : TauCeti.HasLipschitzGrad L g grad)
    (hsa : TauCeti.IsSemialgebraicMap
      (fun u : Fin n → ℝ ↦ fun (_ : Unit) ↦ g (WithLp.toLp 2 u)))
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    (hbdd_x : Bornology.IsBounded (x '' Ici t₀)) :
    IntegrableOn (deriv x) (Ici t₀) ∧
      IntegrableOn (fun t ↦ (1 / t) • deriv (deriv x) t) (Ici t₀) ∧
      ∃ xBar ∈ criticalPoints g, Tendsto x atTop (𝓝 xBar) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e1 : (Fin n → ℝ) ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm
  let eSum : (Fin (n + n) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun f ↦ (fun i ↦ f (finSumFinEquiv (Sum.inl i)),
        fun i ↦ f (finSumFinEquiv (Sum.inr i)))
      invFun := fun p k ↦ Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
      left_inv := fun f ↦ by
        ext k
        change Sum.elim (fun i ↦ f (finSumFinEquiv (Sum.inl i)))
          (fun i ↦ f (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv.symm k) = f k
        rcases h : finSumFinEquiv.symm k with i | i
        · have hk : k = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).1 h
          rw [hk]; rfl
        · have hk : k = finSumFinEquiv (Sum.inr i) := (Equiv.symm_apply_eq finSumFinEquiv).1 h
          rw [hk]; rfl
      right_inv := fun p ↦ by
        ext i
        · change Sum.elim p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = p.1 i
          rw [Equiv.symm_apply_apply]; rfl
        · change Sum.elim p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = p.2 i
          rw [Equiv.symm_apply_apply]; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_apply (finSumFinEquiv (Sum.inl i))).prodMk
          (continuous_pi fun i ↦ continuous_apply (finSumFinEquiv (Sum.inr i)))
      continuous_invFun := continuous_pi fun k ↦ by
        cases finSumFinEquiv.symm k with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr i => exact (continuous_apply i).comp continuous_snd }
  let eProd : ((Fin n → ℝ) × (Fin n → ℝ)) ≃L[ℝ] WithLp 2 (E × E) :=
    (e1.prodCongr e1).trans (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let e : (Fin (n + n) → ℝ) ≃L[ℝ] WithLp 2 (E × E) := eSum.trans eProd
  let projLeft : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w i ↦ w (finSumFinEquiv (Sum.inl i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hg_sa : VariationalAnalysis.IsSemialgebraicEReal
      (fun w : Fin (n + n) → ℝ ↦ (g (WithLp.toLp 2 (projLeft w)) : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_comp_linearMap
      (VariationalAnalysis.isSemialgebraicEReal_coe hsa) projLeft
  let P_quad : MvPolynomial (Fin (n + n)) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * ∑ i : Fin n,
      (MvPolynomial.X (finSumFinEquiv (Sum.inl i)) -
        MvPolynomial.X (finSumFinEquiv (Sum.inr i))) ^ 2
  have hquad_sa : VariationalAnalysis.IsSemialgebraicEReal
      (fun w : Fin (n + n) → ℝ ↦ (MvPolynomial.eval w P_quad : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P_quad
  have hH_sa : VariationalAnalysis.IsSemialgebraicEReal
      ((fun z : WithLp 2 (E × E) ↦ (regEnergy g z : EReal)) ∘ e) := by
    convert VariationalAnalysis.isSemialgebraicEReal_add hg_sa hquad_sa using 1
    ext w
    have he_fst : (e w).fst = WithLp.toLp 2 (projLeft w) := rfl
    have he_snd : (e w).snd = WithLp.toLp 2 (fun i ↦ w (finSumFinEquiv (Sum.inr i))) := rfl
    have hnorm_sq : ‖(e w).fst - (e w).snd‖ ^ 2 =
        ∑ i : Fin n, (w (finSumFinEquiv (Sum.inl i)) - w (finSumFinEquiv (Sum.inr i))) ^ 2 := by
      rw [he_fst, he_snd, EuclideanSpace.real_norm_sq_eq]
      rfl
    simp only [Function.comp_apply, regEnergy_apply]
    rw [hnorm_sq, he_fst]
    simp only [P_quad, map_mul, MvPolynomial.eval_C, map_sum, map_pow, map_sub,
      MvPolynomial.eval_X, EReal.coe_add]
  have hsub_kl : VariationalAnalysis.IsSubdiffKLFun
      (fun z : WithLp 2 (E × E) ↦ (regEnergy g z : EReal)) :=
    VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e hH_sa
  have hKL : IsKLPotential (regEnergy g) :=
    isKLPotential_of_isSubdiffKLFun (contDiff_one_regEnergy hg) hsub_kl
  exact hx.converges_of_isKLPotential hg hbdd_g ht₀ hlam hgamma hbdd_x hKL

/-- **Coercivity implies lower boundedness and trajectory boundedness
(`Remark \ref{cond-x-bound}`)**:
if `g : H → ℝ` is `L`-smooth on a finite-dimensional real Hilbert space `H` and coercive
(`lim_{‖u‖ → +∞} g(u) = +∞`, encoded canonically via `Tendsto g (Bornology.cobounded H) atTop`),
then `g` is bounded from below on `H` and every strong global solution `x` on `[t₀, ∞)`
(`t₀ > 0`, `λ > 0`, `γ > 0`) is bounded on `[t₀, ∞)`. -/
theorem IsStrongGlobalSolution.bddBelow_and_isBounded_of_coercive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hcoerc : Tendsto g (Bornology.cobounded H) atTop)
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    BddBelow (range g) ∧ Bornology.IsBounded (x '' Ici t₀) := by
  have hsublevel_bdd : ∀ c : ℝ, Bornology.IsBounded {u : H | g u ≤ c} := fun c ↦ by
    have hev : ∀ᶠ u in Bornology.cobounded H, c < g u :=
      hcoerc.eventually (eventually_gt_atTop c)
    rw [Metric.cobounded_eq_cocompact] at hev
    obtain ⟨K, hK_comp, hK⟩ := mem_cocompact.1 hev
    refine hK_comp.isBounded.subset fun u (hu : g u ≤ c) ↦ ?_
    by_contra huK
    exact (not_le_of_gt (hK huK)) hu
  have hbdd_g : BddBelow (range g) := by
    let S : Set H := {u : H | g u ≤ g 0}
    have hS_comp : IsCompact S :=
      (hsublevel_bdd (g 0)).isCompact_closure.of_isClosed_subset
        (isClosed_le hg.continuous continuous_const) subset_closure
    obtain ⟨m, hm⟩ := hS_comp.bddBelow_image hg.continuous.continuousOn
    refine ⟨min m (g 0), ?_⟩
    rintro _ ⟨u, rfl⟩
    by_cases hu : g u ≤ g 0
    · exact (min_le_left _ _).trans (hm ⟨u, hu, rfl⟩)
    · exact (min_le_right _ _).trans (le_of_not_ge hu)
  refine ⟨hbdd_g, ?_⟩
  obtain ⟨beta, hbeta⟩ := exists_validBeta hg.nonneg hlam hgamma
  obtain ⟨ht₀₁, _, hw_pos, _, _, _, _⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  set t₁ := lyapunovStartTime t₀ beta
  obtain ⟨_, _, hH_ac, hH_deriv, _, _, _, _⟩ :=
    hx.regEnergy_properties hg hbdd_g ht₀ hlam hgamma hbeta
  obtain ⟨_, _, _, _, hdx_div_t_zero, _⟩ := hx.asymptotic_regularity hg hbdd_g ht₀ hlam hgamma
  have hanti : AntitoneOn (fun t ↦ regEnergy g (trajUV lam gamma beta x t)) (Ici t₁) :=
    antitoneOn_regEnergy_trajUV hH_ac fun t ht ↦ (hH_deriv t ht).1.trans (hH_deriv t ht).2
  let C_top : ℝ := regEnergy g (trajUV lam gamma beta x t₁)
  have hu_in_sublevel : ∀ t ≥ t₁, trajU beta x t ∈ {u : H | g u ≤ C_top} := fun t ht ↦ by
    have hle : regEnergy g (trajUV lam gamma beta x t) ≤ C_top := hanti le_rfl ht ht
    rw [regEnergy_trajUV_eq x (hw_pos t ht).le] at hle
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) *
        ‖deriv x t‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hw_pos t ht).le) (sq_nonneg _)
    change g (trajU beta x t) ≤ C_top
    linarith
  obtain ⟨R_u, hR_u⟩ := isBounded_iff_forall_norm_le.1 (hsublevel_bdd C_top)
  have hu_diff_zero : Tendsto (fun t ↦ (beta / t) • deriv x t) atTop (𝓝 0) := by
    have h := hdx_div_t_zero.const_smul beta
    rw [smul_zero] at h
    exact h.congr fun t ↦ by rw [smul_smul, mul_one_div]
  obtain ⟨T_d, hT_d⟩ := eventually_atTop.1
    (hu_diff_zero.eventually (Metric.closedBall_mem_nhds 0 one_pos))
  let T_cut : ℝ := max t₁ T_d
  have hT_cut_ge : t₀ ≤ T_cut := ht₀₁.le.trans (le_max_left _ _)
  have hx_init_bdd : Bornology.IsBounded (x '' Icc t₀ T_cut) :=
    (isCompact_Icc.image_of_continuousOn
      (hx.absCont.continuousOn.mono Icc_subset_Ici_self)).isBounded
  have hx_tail_bdd : Bornology.IsBounded (x '' Ici T_cut) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R_u + 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hu_norm : ‖trajU beta x t‖ ≤ R_u :=
      hR_u (trajU beta x t) (hu_in_sublevel t ((le_max_left t₁ T_d).trans ht))
    have hd_norm : ‖(beta / t) • deriv x t‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hT_d t ((le_max_right t₁ T_d).trans ht)
    have hx_eq : x t = trajU beta x t - (beta / t) • deriv x t := by
      rw [trajU_def, add_sub_cancel_left]
    rw [hx_eq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hunion : x '' Ici t₀ = x '' Icc t₀ T_cut ∪ x '' Ici T_cut := by
    rw [← image_union]
    congr 1
    ext t
    simp only [mem_Ici, mem_union, mem_Icc]
    exact ⟨fun ht ↦ (le_total t T_cut).imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim And.left fun hge ↦ hT_cut_ge.trans hge⟩
  rw [hunion]
  exact hx_init_bdd.union hx_tail_bdd

end SemialgebraicAndCoercive

end Papers.arxiv_2510_16864

end

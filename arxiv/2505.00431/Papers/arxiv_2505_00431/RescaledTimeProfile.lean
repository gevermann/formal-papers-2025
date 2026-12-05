module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Path.MountainClimbing.PiecewiseMono
public import Papers.arxiv_2505_00431.RescaledTimeMap

import PaperLib.Topology.Path.MountainClimbing.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2505_00431.RescaledTimeAsymptotics

/-!
# Mountain-Climbing Profile Landmarks for `rescaledTimeMap` (`LGMHZ_25`, Section 5)

Formalizes the large-radius profile landmarks $\phi_M(R)$, $\theta_M(R, \varepsilon)$,
$\theta_m(R, \varepsilon)$, $\phi_m(R, \varepsilon)$, and $\bar{\theta}(R, \varepsilon)$ of the
rescaled nonlinear half-orbit time map $\phi(R, \theta)$, uniform radial decay
$\lim_{R \to +\infty} \phi_M(R) = 0$, Proposition `\ref{prop5.1}`, piecewise strict monotonicity on
$[\theta_m, \bar{\theta}]$, and the equal-altitude mountain-climbing parameterization of Lemma
`\ref{le5.3}` in `LGMHZ_25.tex` (`arXiv:2505.00431`, lines
1672--1783).

## Main declarations

* `rescaledTimeMax`, `exists_isMaxOn_rescaledTimeMax`, `tendsto_rescaledTimeMax_atTop`:
  global maximum $\phi_M(R) = \sup_{\theta \in [0, \pi / 2]} \phi(R, \theta)$ and its convergence
  $\lim_{R \to +\infty} \phi_M(R) = 0$.
* `rescaledTimeMaxAngle`, `rescaledTimeMinAngle`, `rescaledTimeMinVal`, `rescaledTimeRightAngle`:
  profile angles $\theta_M, \theta_m, \bar{\theta}$ and base level $\phi_m = \phi(R, \theta_m)$.
* `exists_Ioo_zero_deriv_rescaledTimeMap_neg`, `rescaledTimeMinAngle_pos_of_strictMonoOn`,
  `isLocalMin_and_deriv_eq_zero_rescaledTimeMinAngle`: negative derivative near `0⁺`, positivity
  `0 < θ_m`, and critical-point / local-minimum properties of `θ_m ∈ (0, ε)`.
* `rescaledTimeProfile_of_strictMonoOn`, `exists_threshold_rescaledTimeProfile`:
  hypothesis-driven and large-radius threshold versions of the profile inequalities on
  $[\theta_m, \bar{\theta}]$.
* `isPiecewiseStrictMonoOn_rescaledTimeMap_profile`,
  `exists_mountain_climbing_rescaledTimeMap`,
  `exists_threshold_mountain_climbing_rescaledTimeMap`,
  `exists_mountain_climbing_rescaledTimeMap_strict`: piecewise strict monotonicity on
  $[\theta_m, \bar{\theta}]$ and unconditional / strict-interior mountain-climbing paths.
* `quarticTwoPeakProfile`, `not_exists_strict_left_climber_quarticTwoPeakProfile`:
  real-analytic counterexample showing that $\gamma_1(s) \in (\theta_m, \theta_M]$ cannot be
  strengthened to $(\theta_m, \theta_M)$ without uniqueness of $\theta_M$ on
  $[\pi / 2 - \varepsilon, \bar{\theta})$.

## Source correspondence

- `LGMHZ_25.tex` (`arXiv:2505.00431`):
  - Lines 1675--1689 and eq. `\label{5.19}` (line 1869): `rescaledTimeMax`,
    `tendsto_rescaledTimeMax_atTop`, `rescaledTimeMaxAngle`, `rescaledTimeMinAngle`,
    `rescaledTimeMinVal`, `rescaledTimeRightAngle`.
  - Proposition `\ref{prop5.1}` (lines 1692--1703): `rescaledTimeProfile_of_strictMonoOn`,
    `exists_threshold_rescaledTimeProfile`.
  - Lemma `\ref{le5.3}` (lines 1738--1755): `isPiecewiseStrictMonoOn_rescaledTimeMap_profile`,
    `exists_mountain_climbing_rescaledTimeMap`,
    `exists_threshold_mountain_climbing_rescaledTimeMap`,
    `exists_mountain_climbing_rescaledTimeMap_strict`.

## Formalization Notes

* Lemma `\ref{le5.3}`(a) states $\gamma_1(s) \in (\theta_m, \theta_M)$ for all $s \in (0, 1)$,
  while lines 1705--1709 leave open whether $\theta_M$ is the unique global maximizer in
  $[\pi / 2 - \varepsilon, \bar{\theta})$. If a second global maximizer occurs in
  $(\theta_M, \bar{\theta})$, every continuous equal-altitude pair from $(\theta_m, \bar{\theta})$
  to $(\theta_M, \theta_M)$ must hit $\gamma_1(s_0) = \theta_M$ at some $s_0 \in (0, 1)$, as
  demonstrated by `not_exists_strict_left_climber_quarticTwoPeakProfile`. Unconditionally,
  $\gamma_1(s) \in (\theta_m, \theta_M]$ and $\gamma_2(s) \in (\theta_M, \bar{\theta})$ (which
  still guarantees $\gamma_1(s) < \gamma_2(s)$ throughout $(0, 1)$), and strict membership holds
  under uniqueness of $\theta_M$ (`exists_mountain_climbing_rescaledTimeMap_strict`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2505_00431

/-! ### 1. Profile Landmarks and Uniform Radial Decay of `rescaledTimeMax` -/

/-- Global maximum value `φ_M(R) = sup_{θ ∈ [0, π / 2]} φ(R, θ)` of `rescaledTimeMap p lam R` on
`[0, π / 2]`. -/
noncomputable def rescaledTimeMax (p lam R : ℝ) : ℝ :=
  sSup (rescaledTimeMap p lam R '' Icc 0 (Real.pi / 2))

theorem rescaledTimeMax_def (p lam R : ℝ) :
    rescaledTimeMax p lam R = sSup (rescaledTimeMap p lam R '' Icc 0 (Real.pi / 2)) := by
  rfl

/-- For `1 < p`, `0 < lam`, and `0 < R`, `rescaledTimeMax p lam R` is attained at some point of
`[0, π / 2]`. -/
theorem exists_isMaxOn_rescaledTimeMax {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam) (hR : 0 < R) :
    ∃ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θ ∧
      rescaledTimeMap p lam R θ = rescaledTimeMax p lam R := by
  have hne : (Icc (0 : ℝ) (Real.pi / 2)).Nonempty := ⟨0, le_rfl, Real.pi_div_two_pos.le⟩
  obtain ⟨θ₀, hθ₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_rescaledTimeMap_theta hp hlam hR)
  have hbdd : BddAbove (rescaledTimeMap p lam R '' Icc 0 (Real.pi / 2)) :=
    ⟨rescaledTimeMap p lam R θ₀, by rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ⟩
  refine ⟨θ₀, hθ₀, hmax, le_antisymm ?_ ?_⟩
  · exact le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ)

theorem le_rescaledTimeMax {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam) (hR : 0 < R)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    rescaledTimeMap p lam R θ ≤ rescaledTimeMax p lam R := by
  obtain ⟨θ₀, _, hmax, heq⟩ := exists_isMaxOn_rescaledTimeMax hp hlam hR
  exact heq ▸ hmax hθ

theorem rescaledTimeMax_eq_of_isMaxOn {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam) (hR : 0 < R)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2))
    (hmax : IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θ) :
    rescaledTimeMax p lam R = rescaledTimeMap p lam R θ := by
  obtain ⟨θ₀, hθ₀, hmax₀, heq⟩ := exists_isMaxOn_rescaledTimeMax hp hlam hR
  exact heq.symm.trans (le_antisymm (hmax hθ₀) (hmax₀ hθ))

theorem rescaledTimeMax_pos {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam) (hR : 0 < R) :
    0 < rescaledTimeMax p lam R :=
  (rescaledTimeMap_pos hp hlam hR.le ⟨le_rfl, Real.pi_div_two_pos⟩).trans_le
    (le_rescaledTimeMax hp hlam hR ⟨le_rfl, Real.pi_div_two_pos.le⟩)

/-- Uniform radial decay `lim_{R → +∞} sup_{θ ∈ [0, π / 2]} φ(R, θ) = 0` for `1 < p` and
`0 < lam`. -/
theorem tendsto_rescaledTimeMax_atTop {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    Tendsto (rescaledTimeMax p lam) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let θδ : ℝ := max (Real.pi / 4) (Real.pi / 2 - δ / 4)
  have hθδ_pos : 0 < θδ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hθδ_lt : θδ < Real.pi / 2 :=
    max_lt (by linarith [Real.pi_pos]) (by linarith)
  have hpi_sub : Real.pi - 2 * θδ ≤ δ / 2 := by
    have : Real.pi / 2 - δ / 4 ≤ θδ := le_max_right _ _
    linarith
  have hcδ : 0 < Real.cos θδ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθδ_lt⟩
  let B : ℝ → ℝ := fun R ↦ R ^ (-((p - 1) / 2)) * rescaledTimeLimit p lam θδ
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < (p - 1) / 2)).mul_const
        (rescaledTimeLimit p lam θδ)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((hB_lim.eventually (gt_mem_nhds (half_pos hδ))).and (eventually_gt_atTop 0))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨hBR, hR_pos⟩ := hR₀ R hR
  obtain ⟨θ₀, hθ₀, _, heq⟩ := exists_isMaxOn_rescaledTimeMax hp hlam hR_pos
  have hpos : 0 < rescaledTimeMax p lam R := rescaledTimeMax_pos hp hlam hR_pos
  have hval_le : rescaledTimeMap p lam R θ₀ ≤ δ / 2 := by
    by_cases hge : θδ ≤ θ₀
    · rcases eq_or_lt_of_le hθ₀.2 with rfl | hlt
      · rw [rescaledTimeMap_pi_div_two]; positivity
      · exact ((rescaledTimeMap_lt_pi_sub_two_mul hp hlam hR_pos ⟨hθ₀.1, hlt⟩).le.trans
          (by linarith)).trans hpi_sub
    · push Not at hge
      have hθ₀_ico : θ₀ ∈ Ico 0 (Real.pi / 2) := ⟨hθ₀.1, hge.trans hθδ_lt⟩
      have hc₀ : 0 < Real.cos θ₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ₀.1], hθ₀_ico.2⟩
      have hcos_ge : Real.cos θδ ≤ Real.cos θ₀ :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hθ₀.1, by linarith [Real.pi_pos, hθ₀_ico.2]⟩
          ⟨hθδ_pos.le, by linarith [Real.pi_pos, hθδ_lt]⟩ hge.le
      have hlim_le : rescaledTimeLimit p lam θ₀ ≤ rescaledTimeLimit p lam θδ := by
        rw [rescaledTimeLimit_def, rescaledTimeLimit_def]
        have hpow_le : Real.cos θ₀ ^ (-(p - 1) / 2) ≤ Real.cos θδ ^ (-(p - 1) / 2) := by
          rw [show (-(p - 1) / 2 : ℝ) = -((p - 1) / 2) by ring, Real.rpow_neg hc₀.le,
            Real.rpow_neg hcδ.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hcδ _)
            (Real.rpow_le_rpow hcδ.le hcos_ge (by linarith))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _))
          (beta_inv_add_one_half_pos (by linarith)).le
      have hprod := (rpow_mul_rescaledTimeMap_le_limit hp hlam hR_pos hθ₀_ico).trans hlim_le
      have hmul := mul_le_mul_of_nonneg_left hprod
        (Real.rpow_nonneg hR_pos.le (-((p - 1) / 2)))
      have hcancel : R ^ (-((p - 1) / 2)) * (R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ₀) =
          rescaledTimeMap p lam R θ₀ := by
        rw [← mul_assoc, ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      exact hmul.trans hBR.le
  rw [dist_zero_right, Real.norm_of_nonneg hpos.le, ← heq]
  linarith

/-- Leftmost global maximizer `θ_M(R, ε)` of `rescaledTimeMap p lam R` in `[π / 2 - ε, π / 2)`. -/
noncomputable def rescaledTimeMaxAngle (p lam R ε : ℝ) : ℝ :=
  sInf {θ ∈ Ico (Real.pi / 2 - ε) (Real.pi / 2) |
    rescaledTimeMap p lam R θ = rescaledTimeMax p lam R}

theorem rescaledTimeMaxAngle_def (p lam R ε : ℝ) :
    rescaledTimeMaxAngle p lam R ε =
      sInf {θ ∈ Ico (Real.pi / 2 - ε) (Real.pi / 2) |
        rescaledTimeMap p lam R θ = rescaledTimeMax p lam R} := by
  rfl

/-- Left endpoint `θ_m(R, ε) ∈ [0, ε]` of the maximal monotonicity interval
`[θ_m, π / 2 - ε]` of `rescaledTimeMap p lam R` starting in `[0, ε]`. -/
noncomputable def rescaledTimeMinAngle (p lam R ε : ℝ) : ℝ :=
  sInf {θ₀ ∈ Icc 0 ε | StrictMonoOn (rescaledTimeMap p lam R) (Icc θ₀ (Real.pi / 2 - ε))}

theorem rescaledTimeMinAngle_def (p lam R ε : ℝ) :
    rescaledTimeMinAngle p lam R ε =
      sInf {θ₀ ∈ Icc 0 ε | StrictMonoOn (rescaledTimeMap p lam R) (Icc θ₀ (Real.pi / 2 - ε))} := by
  rfl

/-- Base altitude `φ_m(R, ε) = φ(R, θ_m(R, ε))` of the mountain-climbing profile. -/
noncomputable def rescaledTimeMinVal (p lam R ε : ℝ) : ℝ :=
  rescaledTimeMap p lam R (rescaledTimeMinAngle p lam R ε)

theorem rescaledTimeMinVal_def (p lam R ε : ℝ) :
    rescaledTimeMinVal p lam R ε = rescaledTimeMap p lam R (rescaledTimeMinAngle p lam R ε) := by
  rfl

@[simp, grind =]
theorem rescaledTimeMap_rescaledTimeMinAngle (p lam R ε : ℝ) :
    rescaledTimeMap p lam R (rescaledTimeMinAngle p lam R ε) = rescaledTimeMinVal p lam R ε := by
  rfl

/-- Right base angle `θ_bar(R, ε) = inf {θ ∈ [π / 2 - ε, π / 2) | φ(R, θ) = φ_m(R, ε)}`. -/
noncomputable def rescaledTimeRightAngle (p lam R ε : ℝ) : ℝ :=
  sInf {θ ∈ Ico (Real.pi / 2 - ε) (Real.pi / 2) |
    rescaledTimeMap p lam R θ = rescaledTimeMinVal p lam R ε}

theorem rescaledTimeRightAngle_def (p lam R ε : ℝ) :
    rescaledTimeRightAngle p lam R ε =
      sInf {θ ∈ Ico (Real.pi / 2 - ε) (Real.pi / 2) |
        rescaledTimeMap p lam R θ = rescaledTimeMinVal p lam R ε} := by
  rfl

/-! ### 2. Profile Inequalities and Large-Radius Threshold -/

private lemma sInf_mem_Ico_and_eq_of_continuousOn {f : ℝ → ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ Real.pi / 2) (hcont : ContinuousOn f (Icc 0 (Real.pi / 2)))
    (hfb : f b ≠ c) (hne : {θ ∈ Ico a b | f θ = c}.Nonempty) :
    let x₀ := sInf {θ ∈ Ico a b | f θ = c}
    x₀ ∈ Ico a b ∧ f x₀ = c ∧ ∀ θ ∈ Ico a x₀, f θ ≠ c := by
  let S := {θ ∈ Ico a b | f θ = c}
  have hbdd : BddBelow S := ⟨a, fun _ hθ ↦ hθ.1.1⟩
  let x₀ := sInf S
  have hcl : x₀ ∈ closure S := csInf_mem_closure hne hbdd
  have hsub : S ⊆ Icc a b := fun _ hθ ↦ Ico_subset_Icc_self hθ.1
  have hx₀_icc : x₀ ∈ Icc a b := isClosed_Icc.closure_subset_iff.mpr hsub hcl
  have hx₀_0pi : x₀ ∈ Icc 0 (Real.pi / 2) := ⟨ha.trans hx₀_icc.1, hx₀_icc.2.trans hb⟩
  have hS_0pi : S ⊆ Icc 0 (Real.pi / 2) :=
    hsub.trans (Icc_subset_Icc ha hb)
  have hneBot : (𝓝[S] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend1 : Tendsto f (𝓝[S] x₀) (𝓝 (f x₀)) := (hcont x₀ hx₀_0pi).mono hS_0pi
  have htend2 : Tendsto f (𝓝[S] x₀) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hθ ↦ hθ.2.symm)
  have hfx₀ : f x₀ = c := tendsto_nhds_unique htend1 htend2
  have hx₀_lt : x₀ < b := lt_of_le_of_ne hx₀_icc.2 fun h ↦ hfb (h ▸ hfx₀)
  refine ⟨⟨hx₀_icc.1, hx₀_lt⟩, hfx₀, fun θ hθ hfc ↦ ?_⟩
  exact hθ.2.not_ge (csInf_le hbdd ⟨⟨hθ.1, hθ.2.trans hx₀_lt⟩, hfc⟩)

private lemma strictMonoOn_Icc_trans {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Icc a b)) (h2 : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · push Not at hyb
    by_cases hxb : b ≤ x
    · exact h2 ⟨hxb, hxy.le.trans hy.2⟩ ⟨hxb.trans hxy.le, hy.2⟩ hxy
    · push Not at hxb
      exact (h1 ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb).trans
        (h2 ⟨le_rfl, hbc⟩ ⟨hyb.le, hy.2⟩ hyb)

/-- When `rescaledTimeMap p lam R` is strictly increasing on `[ε, π / 2 - ε]`,
`rescaledTimeMinAngle p lam R ε` lies in `[0, ε]` and `rescaledTimeMap p lam R` is strictly
increasing on `[θ_m, π / 2 - ε]`. -/
theorem strictMonoOn_rescaledTimeMap_of_minAngle {p lam R ε : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hmono : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε))) :
    rescaledTimeMinAngle p lam R ε ∈ Icc 0 ε ∧
      StrictMonoOn (rescaledTimeMap p lam R)
        (Icc (rescaledTimeMinAngle p lam R ε) (Real.pi / 2 - ε)) := by
  let f := rescaledTimeMap p lam R
  let S := {θ₀ ∈ Icc 0 ε | StrictMonoOn f (Icc θ₀ (Real.pi / 2 - ε))}
  have hε_mem : ε ∈ S := ⟨⟨hε.1.le, le_rfl⟩, hmono⟩
  have hbdd : BddBelow S := ⟨0, fun _ hθ ↦ hθ.1.1⟩
  have h0_le : 0 ≤ rescaledTimeMinAngle p lam R ε :=
    le_csInf ⟨ε, hε_mem⟩ fun _ hθ ↦ hθ.1.1
  have hle_ε : rescaledTimeMinAngle p lam R ε ≤ ε := csInf_le hbdd hε_mem
  refine ⟨⟨h0_le, hle_ε⟩, ?_⟩
  have hgt_th : ∀ {u v : ℝ}, rescaledTimeMinAngle p lam R ε < u →
      u < v → v ≤ Real.pi / 2 - ε → f u < f v := by
    intro u v hu huv hv
    obtain ⟨θ₀, hθ₀, hlt⟩ := exists_lt_of_csInf_lt ⟨ε, hε_mem⟩ hu
    exact hθ₀.2 ⟨hlt.le, huv.le.trans hv⟩ ⟨(hlt.trans huv).le, hv⟩ huv
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · set θm := rescaledTimeMinAngle p lam R ε
    let z := (θm + y) / 2
    have hθm_z : θm < z := by dsimp [z]; linarith
    have hz_y : z < y := by dsimp [z]; linarith
    have hzy_lt : f z < f y := hgt_th hθm_z hz_y hy.2
    have hcont : ContinuousOn f (Icc 0 (Real.pi / 2)) :=
      continuousOn_rescaledTimeMap_theta hp hlam hR
    have hθm_0pi : θm ∈ Icc 0 (Real.pi / 2) := ⟨h0_le, by linarith [hle_ε, hε.1, hε.2]⟩
    have hsub : Ioo θm z ⊆ Icc 0 (Real.pi / 2) :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc h0_le (by linarith [hy.2, hε.1]))
    have hneBot : (𝓝[Ioo θm z] θm).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hθm_z.ne]; exact left_mem_Icc.mpr hθm_z.le)
    have hle_fz : f θm ≤ f z := le_of_tendsto ((hcont θm hθm_0pi).mono hsub)
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hgt_th hw.1 hw.2 (hz_y.le.trans hy.2)).le)
    exact hle_fz.trans_lt hzy_lt
  · exact hgt_th hgt hxy hy.2

private lemma one_sub_rpow_le_mul_one_sub {p s : ℝ} (hp : 0 ≤ p) (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - s ^ (p + 1) ≤ (p + 1) * (1 - s) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p + 1)) (Icc s 1) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have hderiv : ∀ t ∈ Ioo s 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (p + 1)) ((p + 1) * t ^ p) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hs.1 ht.1
      refine ((hasDerivAt_id t).rpow_const (p := p + 1) (Or.inl ht_pos.ne')).congr_deriv ?_
      rw [add_sub_cancel_right]
      dsimp only [id]
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p + 1))
      (fun t ↦ (p + 1) * t ^ p) hs_lt hcont hderiv
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hc.1.le, hc.2.le⟩
    have hcp : c ^ p ≤ 1 := Real.rpow_le_one hc_mem.1 hc_mem.2 hp
    have h1_sub : 0 < 1 - s := sub_pos.mpr hs_lt
    have hnum : 1 ^ (p + 1) - s ^ (p + 1) = ((p + 1) * c ^ p) * (1 - s) := by
      rw [hslope, div_mul_cancel₀ _ h1_sub.ne']
    rw [Real.one_rpow] at hnum
    have hmul : (p + 1) * c ^ p ≤ p + 1 := by
      calc (p + 1) * c ^ p ≤ (p + 1) * 1 := mul_le_mul_of_nonneg_left hcp (by linarith)
        _ = p + 1 := mul_one _
    nlinarith

/-- For every `1 < p`, `0 < lam`, and `0 < R`, `deriv (rescaledTimeMap p lam R)` is strictly
negative on `(0, δ)` for some `δ ∈ (0, π / 4]`. -/
theorem exists_Ioo_zero_deriv_rescaledTimeMap_neg {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) :
    ∃ δ > 0, δ ≤ Real.pi / 4 ∧ ∀ θ ∈ Ioo (0 : ℝ) δ, deriv (rescaledTimeMap p lam R) θ < 0 := by
  have hp1 : 0 < p + 1 := by linarith
  have hRpow : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR _
  let C₀ : ℝ := (p - 1) * R ^ (p - 1) / (lam * (p + 1))
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let Mpos : ℝ := 4 * C₀ * (p + 1)
  have hMpos_pos : 0 < Mpos := by dsimp [Mpos]; positivity
  let K : ℝ := 2 + 2 * R ^ (p - 1) / lam
  have hK_gt2 : 2 < K := by dsimp [K]; linarith [div_pos (mul_pos two_pos hRpow) hlam]
  have hK_pos : 0 < K := by linarith
  let cNeg : ℝ := 2 / (K * (2 : ℝ) ^ (3 / 2 : ℝ))
  have hcNeg_pos : 0 < cNeg := by dsimp [cNeg]; positivity
  let δ : ℝ := min (Real.pi / 4) (cNeg / (2 * Mpos))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, min_le_left _ _, fun θ hθ ↦ ?_⟩
  have hθ_lt_pi4 : θ < Real.pi / 4 := hθ.2.trans_le (min_le_left _ _)
  have hθ_ioo : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨hθ.1, hθ_lt_pi4.trans (by linarith [Real.pi_pos])⟩
  have hsθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 (hθ_ioo.2.trans (by linarith [Real.pi_pos]))
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_ioo.1], hθ_ioo.2⟩
  have hcθ_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsθ_lt : Real.sin θ < 1 := by
    have hsq : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcθ]
    nlinarith
  let cθ : ℝ := (p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1))
  have hcθ_coeff_nn : 0 ≤ cθ := by dsimp [cθ]; positivity
  have hcθ_coeff_le : cθ ≤ C₀ := by
    dsimp [cθ, C₀]
    have hcp : Real.cos θ ^ (p + 1) ≤ 1 := Real.rpow_le_one hcθ.le hcθ_le hp1.le
    calc (p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1))
        ≤ (p - 1) * R ^ (p - 1) * 1 / (lam * (p + 1)) := by gcongr
      _ = (p - 1) * R ^ (p - 1) / (lam * (p + 1)) := by rw [mul_one]
  let D : ℝ → ℝ := fun s ↦ 1 - Real.cos θ ^ 2 * s ^ 2 +
    2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < D s := fun s hs ↦ by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hsp : 0 ≤ 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 hp1.le
      linarith
    have h1 : Real.sin θ ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have h2 : 0 ≤ 2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) *
        (1 - s ^ (p + 1)) := by positivity
    dsimp [D]; linarith [sq_pos_of_pos hsθ]
  have hD_cont : ContinuousOn D (Icc 0 1) :=
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).add
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le)))
  let fPos : ℝ → ℝ := fun s ↦ cθ * (1 - s ^ (p + 1)) / D s ^ (3 / 2 : ℝ)
  let fNeg : ℝ → ℝ := fun s ↦ 1 / D s ^ (3 / 2 : ℝ)
  have hfPos_cont : ContinuousOn fPos (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le))).div
      (hD_cont.rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne'
  have hfNeg_cont : ContinuousOn fNeg (Icc 0 1) :=
    continuousOn_const.div
      (hD_cont.rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne'
  let gDom : ℝ → ℝ := fun s ↦ C₀ * (p + 1) * (1 - s) ^ (-1 / 2 : ℝ)
  have hgDom_int : IntervalIntegrable gDom volume 0 1 := by
    have hbase : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume (0 : ℝ) 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcomp := (hbase.comp_sub_left 1).symm
    simp only [sub_self, sub_zero] at hcomp
    exact hcomp.const_mul (C₀ * (p + 1))
  have hgDom_eq : ∫ s in (0 : ℝ)..1, gDom s = 2 * C₀ * (p + 1) := by
    dsimp [gDom]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) 1,
      sub_self, sub_zero, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have hfPos_le : ∀ s ∈ Icc (0 : ℝ) 1, fPos s ≤ gDom s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp [fPos, gDom]
    · have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
      have hsub : 1 - s ^ (p + 1) ≤ (p + 1) * (1 - s) :=
        one_sub_rpow_le_mul_one_sub (by linarith) hs
      have hsp_nn : 0 ≤ 1 - s ^ (p + 1) := by
        have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 hp1.le
        linarith
      have h1s_le_D : 1 - s ≤ D s := by
        have h1 : 1 - s ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have h2 : 1 - s ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
          nlinarith [Real.cos_sq_le_one θ, sq_nonneg s]
        have h3 : 0 ≤ 2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) *
            (1 - s ^ (p + 1)) := by positivity
        dsimp [D]; linarith
      have hpow_ge : (1 - s) ^ (3 / 2 : ℝ) ≤ D s ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow h1s_pos.le h1s_le_D (by norm_num)
      have hnum_le : cθ * (1 - s ^ (p + 1)) ≤ C₀ * ((p + 1) * (1 - s)) :=
        mul_le_mul hcθ_coeff_le hsub hsp_nn hC₀_pos.le
      have hdiv : fPos s ≤ C₀ * ((p + 1) * (1 - s)) / (1 - s) ^ (3 / 2 : ℝ) := by
        dsimp [fPos]
        exact div_le_div₀ (by positivity) hnum_le
          (Real.rpow_pos_of_pos h1s_pos _) hpow_ge
      have hrpow_eq : (1 - s) / (1 - s) ^ (3 / 2 : ℝ) = (1 - s) ^ (-1 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (1 - s)]
        rw [← Real.rpow_sub h1s_pos]
        norm_num
      refine hdiv.trans_eq ?_
      dsimp [gDom]
      rw [← mul_assoc C₀ (p + 1) (1 - s), mul_div_assoc, hrpow_eq]
  have hfPos_int_le : (∫ s in (0 : ℝ)..1, fPos s) ≤ 2 * C₀ * (p + 1) := by
    rw [← hgDom_eq]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hfPos_cont.intervalIntegrable_of_Icc zero_le_one) hgDom_int hfPos_le
  let a₀ : ℝ := 1 - Real.sin θ ^ 2 / K
  have ha₀_pos : 0 < a₀ := by
    have hsq : Real.sin θ ^ 2 < 1 := by nlinarith
    have hdiv : Real.sin θ ^ 2 / K < 1 := (div_lt_one hK_pos).mpr (by linarith)
    dsimp [a₀]; linarith
  have ha₀_lt : a₀ < 1 := by
    have : 0 < Real.sin θ ^ 2 / K := div_pos (sq_pos_of_pos hsθ) hK_pos
    dsimp [a₀]; linarith
  have hD_le : ∀ s ∈ Icc a₀ 1, D s ≤ 2 * Real.sin θ ^ 2 := by
    intro s hs
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨ha₀_pos.le.trans hs.1, hs.2⟩
    have hsub1 : 1 - s ^ (p + 1) ≤ (p + 1) * (1 - s) :=
      one_sub_rpow_le_mul_one_sub (by linarith) hs_mem
    have h1 : 1 - Real.cos θ ^ 2 * s ^ 2 ≤ Real.sin θ ^ 2 + 2 * (1 - s) := by
      have htrig : 1 - Real.cos θ ^ 2 * s ^ 2 =
          Real.sin θ ^ 2 + Real.cos θ ^ 2 * (1 - s ^ 2) := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have h1s2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs_mem.1, hs_mem.2]
      have hsq : 1 - s ^ 2 ≤ 2 * (1 - s) := by nlinarith [hs_mem.1, hs_mem.2]
      have hcos_sq : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
      have hprod : Real.cos θ ^ 2 * (1 - s ^ 2) ≤ 1 * (1 - s ^ 2) :=
        mul_le_mul_of_nonneg_right hcos_sq h1s2
      linarith
    have h2 : 2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) *
        (1 - s ^ (p + 1)) ≤ 2 * R ^ (p - 1) / lam * (1 - s) := by
      have hcp : Real.cos θ ^ (p + 1) ≤ 1 := Real.rpow_le_one hcθ.le hcθ_le hp1.le
      calc 2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))
          ≤ 2 * R ^ (p - 1) * 1 / (lam * (p + 1)) * ((p + 1) * (1 - s)) := by
            refine mul_le_mul ?_ hsub1 ?_ (by positivity)
            · gcongr
            · have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs_mem.1 hs_mem.2 hp1.le
              linarith
        _ = 2 * R ^ (p - 1) / lam * (1 - s) := by
            field_simp [hlam.ne', hp1.ne']
    have h3 : K * (1 - s) ≤ Real.sin θ ^ 2 := by
      have hs_ge : 1 - Real.sin θ ^ 2 / K ≤ s := hs.1
      have hsub_le : 1 - s ≤ Real.sin θ ^ 2 / K := by linarith
      calc K * (1 - s) ≤ K * (Real.sin θ ^ 2 / K) :=
            mul_le_mul_of_nonneg_left hsub_le hK_pos.le
        _ = Real.sin θ ^ 2 := mul_div_cancel₀ _ hK_pos.ne'
    dsimp [D, K] at *
    linarith
  have hfNeg_ge_sub : 1 / (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) * (1 - a₀) ≤
      ∫ s in a₀..1, fNeg s := by
    have hconst_int : ∫ _ in a₀..1, 1 / (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) =
        1 / (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) * (1 - a₀) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst_int]
    refine intervalIntegral.integral_mono_on ha₀_lt.le intervalIntegrable_const
      (hfNeg_cont.mono (Icc_subset_Icc_left ha₀_pos.le) |>.intervalIntegrable_of_Icc ha₀_lt.le)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨ha₀_pos.le.trans hs.1, hs.2⟩
    have hpow_le : D s ^ (3 / 2 : ℝ) ≤ (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (hD_pos s hs_mem).le (hD_le s hs) (by norm_num)
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (hD_pos s hs_mem) _) hpow_le
  have hfNeg_split : (∫ s in (0 : ℝ)..a₀, fNeg s) + ∫ s in a₀..1, fNeg s =
      ∫ s in (0 : ℝ)..1, fNeg s :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hfNeg_cont.mono (Icc_subset_Icc_right ha₀_lt.le)).intervalIntegrable_of_Icc ha₀_pos.le)
      ((hfNeg_cont.mono (Icc_subset_Icc_left ha₀_pos.le)).intervalIntegrable_of_Icc ha₀_lt.le)
  have hfNeg_head_nn : 0 ≤ ∫ s in (0 : ℝ)..a₀, fNeg s :=
    intervalIntegral.integral_nonneg ha₀_pos.le fun s hs ↦ by
      dsimp [fNeg]; exact div_nonneg zero_le_one
        (Real.rpow_nonneg (hD_pos s ⟨hs.1, hs.2.trans ha₀_lt.le⟩).le _)
  have hfNeg_ge : cNeg ≤ 2 * Real.sin θ * ∫ s in (0 : ℝ)..1, fNeg s := by
    have hpow_eq : (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sin θ ^ 3 := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (Real.sin θ) 2,
        ← Real.rpow_mul hsθ.le, show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hcNeg_eq : 2 * Real.sin θ * (1 / (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) * (1 - a₀)) =
        cNeg := by
      rw [hpow_eq]
      have hsub_eq : 1 - a₀ = Real.sin θ ^ 2 / K := by dsimp [a₀]; ring
      rw [hsub_eq]
      dsimp [cNeg]
      field_simp [hsθ.ne', hK_pos.ne']
    have hle_int : 1 / (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) * (1 - a₀) ≤
        ∫ s in (0 : ℝ)..1, fNeg s := by linarith
    calc cNeg = 2 * Real.sin θ * (1 / (2 * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) * (1 - a₀)) :=
          hcNeg_eq.symm
      _ ≤ 2 * Real.sin θ * ∫ s in (0 : ℝ)..1, fNeg s :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
  have hderiv_eq : deriv (rescaledTimeMap p lam R) θ =
      2 * Real.sin θ * (∫ s in (0 : ℝ)..1, fPos s) -
        2 * Real.sin θ * (∫ s in (0 : ℝ)..1, fNeg s) := by
    rw [(hasDerivAt_rescaledTimeMap_theta hp hlam hR.le hθ_ioo).deriv,
      rescaledTimeMapDerivTheta_def]
    have hcongr : (∫ s in (0 : ℝ)..1,
        (cθ * (1 - s ^ (p + 1)) - 1) / D s ^ (3 / 2 : ℝ)) =
        ∫ s in (0 : ℝ)..1, (fPos s - fNeg s) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp [fPos, fNeg]; ring
    change 2 * Real.sin θ * (∫ s in (0 : ℝ)..1,
        (cθ * (1 - s ^ (p + 1)) - 1) / D s ^ (3 / 2 : ℝ)) = _
    rw [hcongr, intervalIntegral.integral_sub
      (hfPos_cont.intervalIntegrable_of_Icc zero_le_one)
      (hfNeg_cont.intervalIntegrable_of_Icc zero_le_one)]
    ring
  have hsin_lt_cNeg : Mpos * Real.sin θ < cNeg := by
    have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ.1.le
    have hθ_lt : θ < cNeg / (2 * Mpos) := hθ.2.trans_le (min_le_right _ _)
    have hM_lt : Mpos * Real.sin θ < Mpos * (cNeg / (2 * Mpos)) :=
      mul_lt_mul_of_pos_left (hsin_le.trans_lt hθ_lt) hMpos_pos
    have hhalf : Mpos * (cNeg / (2 * Mpos)) = cNeg / 2 := by
      field_simp [hMpos_pos.ne']
    linarith [hcNeg_pos]
  have hfPos_mul : 2 * Real.sin θ * (∫ s in (0 : ℝ)..1, fPos s) ≤ Mpos * Real.sin θ := by
    have hm := mul_le_mul_of_nonneg_left hfPos_int_le (by positivity : 0 ≤ 2 * Real.sin θ)
    dsimp [Mpos]; linarith
  linarith

/-- Whenever `rescaledTimeMap p lam R` is strictly increasing on `[ε, π / 2 - ε]`, the minimum
angle `rescaledTimeMinAngle p lam R ε` is strictly positive (`0 < θ_m`). -/
theorem rescaledTimeMinAngle_pos_of_strictMonoOn {p lam R ε : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hmono : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε))) :
    0 < rescaledTimeMinAngle p lam R ε := by
  obtain ⟨δ, hδ_pos, hδ_le, hderiv_neg⟩ :=
    exists_Ioo_zero_deriv_rescaledTimeMap_neg hp hlam hR
  obtain ⟨hmem, hmono_θm⟩ := strictMonoOn_rescaledTimeMap_of_minAngle hp hlam hR hε hmono
  set θm := rescaledTimeMinAngle p lam R ε
  let m : ℝ := min δ ε
  have hm_pos : 0 < m := lt_min hδ_pos hε.1
  have hm_le_δ : m ≤ δ := min_le_left _ _
  have hm_le_ε : m ≤ ε := min_le_right _ _
  have hm_le_b : m ≤ Real.pi / 2 - ε := hm_le_ε.trans (by linarith [hε.2])
  have hanti_0m : StrictAntiOn (rescaledTimeMap p lam R) (Icc 0 m) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 m)
      ((continuousOn_rescaledTimeMap_theta hp hlam hR).mono
        (Icc_subset_Icc le_rfl (hm_le_δ.trans (hδ_le.trans (by linarith [Real.pi_pos])))))
      fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    exact hderiv_neg θ ⟨hθ.1, hθ.2.trans_le hm_le_δ⟩
  by_contra hle0
  push Not at hle0
  have hθm_eq0 : θm = 0 := le_antisymm hle0 hmem.1
  have hlt1 : rescaledTimeMap p lam R m < rescaledTimeMap p lam R 0 :=
    hanti_0m ⟨le_rfl, hm_pos.le⟩ ⟨hm_pos.le, le_rfl⟩ hm_pos
  have hlt2 : rescaledTimeMap p lam R 0 < rescaledTimeMap p lam R m := by
    rw [← hθm_eq0]
    exact hmono_θm ⟨le_rfl, by linarith [hmem.2, hε.2]⟩
      ⟨by linarith [hθm_eq0, hm_pos], hm_le_b⟩ (by linarith [hθm_eq0, hm_pos])
  linarith

/-- When `rescaledTimeMinAngle p lam R ε < ε` and `rescaledTimeMap p lam R` is strictly
increasing on `[ε, π / 2 - ε]`, `rescaledTimeMinAngle p lam R ε` is strictly positive, a local
minimum, and a critical point of `rescaledTimeMap p lam R`. -/
theorem isLocalMin_and_deriv_eq_zero_rescaledTimeMinAngle {p lam R ε : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hmono : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε)))
    (hlt : rescaledTimeMinAngle p lam R ε < ε) :
    IsLocalMin (rescaledTimeMap p lam R) (rescaledTimeMinAngle p lam R ε) ∧
      deriv (rescaledTimeMap p lam R) (rescaledTimeMinAngle p lam R ε) = 0 := by
  let f := rescaledTimeMap p lam R
  set θm := rescaledTimeMinAngle p lam R ε
  have hpos : 0 < θm := rescaledTimeMinAngle_pos_of_strictMonoOn hp hlam hR hε hmono
  obtain ⟨_, hmono_θm⟩ := strictMonoOn_rescaledTimeMap_of_minAngle hp hlam hR hε hmono
  have hlt_b : θm < Real.pi / 2 - ε := by linarith [hε.2]
  have hnc : ¬ ∃ c, EqOn f (fun _ : ℝ ↦ c) (Ioo 0 (Real.pi / 2)) := by
    rintro ⟨c, hc⟩
    have h1 : f θm = c := hc ⟨hpos, by linarith [hε.1, hε.2]⟩
    have h2 : f (Real.pi / 2 - ε) = c := hc ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩
    have hstrict := hmono_θm ⟨le_rfl, hlt_b.le⟩ ⟨hlt_b.le, le_rfl⟩ hlt_b
    linarith
  have hpm : MountainClimbing.IsPiecewiseStrictMonoOn f (θm / 2) θm :=
    MountainClimbing.isPiecewiseStrictMonoOn_of_analyticOnNhd
      (analyticOnNhd_rescaledTimeMap_theta hp hlam hR.le) isPreconnected_Ioo
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, hε.1, hε.2]⟩)
      (by linarith) hnc
  rcases hpm with ⟨_, _, n, hn, t, ht0, htn, ht, hpiece⟩
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsucc : iLast.succ = Fin.last n := by ext; dsimp [iLast, Fin.succ]; omega
  let a₀ := t iLast.castSucc
  have ha₀_lt : a₀ < θm := by
    dsimp [a₀]; rw [← htn, ← hsucc]; exact ht (Fin.castSucc_lt_succ)
  have ha₀_ge : 0 ≤ a₀ := by
    have : t 0 ≤ a₀ := ht.monotone (Fin.zero_le _)
    linarith [ht0]
  have hanti : StrictAntiOn f (Icc a₀ θm) := by
    have hp_i := hpiece iLast
    rw [hsucc, htn] at hp_i
    rcases hp_i with hm | ha
    · exfalso
      have hm_ext : StrictMonoOn f (Icc a₀ (Real.pi / 2 - ε)) :=
        strictMonoOn_Icc_trans ha₀_lt.le hlt_b.le hm hmono_θm
      have hle : θm ≤ a₀ := csInf_le ⟨0, fun _ hθ ↦ hθ.1.1⟩
        ⟨⟨ha₀_ge, ha₀_lt.le.trans hlt.le⟩, hm_ext⟩
      linarith
    · exact ha
  have hloc : IsLocalMin f θm := by
    filter_upwards [Icc_mem_nhds ha₀_lt hlt_b] with x hx
    rcases le_or_gt x θm with hxle | hxgt
    · rcases eq_or_lt_of_le hxle with rfl | hxlt
      · exact le_rfl
      · exact (hanti ⟨hx.1, hxlt.le⟩ ⟨ha₀_lt.le, le_rfl⟩ hxlt).le
    · exact (hmono_θm ⟨le_rfl, hlt_b.le⟩ ⟨hxgt.le, hx.2⟩ hxgt).le
  exact ⟨hloc, hloc.deriv_eq_zero⟩

/-- Profile properties of `rescaledTimeMap p lam R` on `[θ_m, θ_bar]` whenever `rescaledTimeMap`
is strictly increasing on `[ε, π / 2 - ε]` and attains its global maximum on `[0, π / 2]` in
`(π / 2 - ε, π / 2)`. -/
theorem rescaledTimeProfile_of_strictMonoOn {p lam R ε : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hmono : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε)))
    (hmax : ∃ θStar ∈ Ioo (Real.pi / 2 - ε) (Real.pi / 2),
      IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θStar) :
    let θm := rescaledTimeMinAngle p lam R ε
    let φm := rescaledTimeMinVal p lam R ε
    let θM := rescaledTimeMaxAngle p lam R ε
    let θbar := rescaledTimeRightAngle p lam R ε
    (θm ∈ Icc 0 ε ∧ θbar ∈ Ioo (Real.pi / 2 - ε) (Real.pi / 2)) ∧
      (rescaledTimeMap p lam R θm = φm ∧ rescaledTimeMap p lam R θbar = φm ∧ 0 < φm ∧
        ∀ θ ∈ Ioo θm θbar, φm < rescaledTimeMap p lam R θ) ∧
      StrictMonoOn (rescaledTimeMap p lam R) (Icc θm (Real.pi / 2 - ε)) ∧
      (θM ∈ Ico (Real.pi / 2 - ε) (Real.pi / 2) ∧
        rescaledTimeMap p lam R θM = rescaledTimeMax p lam R ∧
        IsMaxOn (rescaledTimeMap p lam R) (Icc θm θM) θM ∧
        (∀ θ ∈ Ico θm θM, rescaledTimeMap p lam R θ < rescaledTimeMap p lam R θM) ∧
        φm < rescaledTimeMap p lam R (Real.pi / 2 - ε) ∧
        rescaledTimeMap p lam R (Real.pi / 2 - ε) ≤ rescaledTimeMap p lam R θM) := by
  dsimp only
  let f := rescaledTimeMap p lam R
  set θm := rescaledTimeMinAngle p lam R ε
  set φm := rescaledTimeMinVal p lam R ε
  set θM := rescaledTimeMaxAngle p lam R ε
  set θbar := rescaledTimeRightAngle p lam R ε
  have hcont : ContinuousOn f (Icc 0 (Real.pi / 2)) :=
    continuousOn_rescaledTimeMap_theta hp hlam hR
  obtain ⟨hθm_mem, hmono_θm⟩ := strictMonoOn_rescaledTimeMap_of_minAngle hp hlam hR hε hmono
  have hθm_lt_b : θm < Real.pi / 2 - ε := by linarith [hθm_mem.2, hε.2]
  have hφm_pos : 0 < φm :=
    rescaledTimeMap_pos hp hlam hR.le ⟨hθm_mem.1, by linarith [hθm_mem.2, hε.1, hε.2]⟩
  have hφm_lt_b : φm < f (Real.pi / 2 - ε) :=
    hmono_θm ⟨le_rfl, hθm_lt_b.le⟩ ⟨hθm_lt_b.le, le_rfl⟩ hθm_lt_b
  have hf_pi : f (Real.pi / 2) = 0 := rescaledTimeMap_pi_div_two p lam R
  -- Existence in [π/2 - ε, π/2) of a solution to f θ = φm via IVT
  have hS_bar_ne : {θ ∈ Ico (Real.pi / 2 - ε) (Real.pi / 2) | f θ = φm}.Nonempty := by
    obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := intermediate_value_Icc' (by linarith [hε.1])
      (hcont.mono (Icc_subset_Icc (by linarith [hε.1, hε.2]) le_rfl))
      ⟨by rw [hf_pi]; exact hφm_pos.le, hφm_lt_b.le⟩
    have hne_pi : θ₁ ≠ Real.pi / 2 := fun h ↦ by rw [h, hf_pi] at hθ₁_eq; linarith
    exact ⟨θ₁, ⟨hθ₁_mem.1, lt_of_le_of_ne hθ₁_mem.2 hne_pi⟩, hθ₁_eq⟩
  obtain ⟨hθbar_ico, hf_θbar, hθbar_first⟩ :=
    sInf_mem_Ico_and_eq_of_continuousOn (by linarith [hε.1, hε.2]) le_rfl hcont
      (by rw [hf_pi]; exact hφm_pos.ne) hS_bar_ne
  have hθbar_gt_b : Real.pi / 2 - ε < θbar :=
    lt_of_le_of_ne hθbar_ico.1 fun h ↦ (h ▸ hf_θbar : f (Real.pi / 2 - ε) = φm) ▸ hφm_lt_b |>.false
  -- Strict positivity f θ > φm on (θm, θbar)
  have hgt_φm : ∀ θ ∈ Ioo θm θbar, φm < f θ := by
    intro θ hθ
    by_cases hle_b : θ ≤ Real.pi / 2 - ε
    · exact hmono_θm ⟨le_rfl, hθm_lt_b.le⟩ ⟨hθ.1.le, hle_b⟩ hθ.1
    · push Not at hle_b
      by_contra hnot
      push Not at hnot
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hle_b.le
        (hcont.mono (Icc_subset_Icc (by linarith [hε.1, hε.2])
          (hθ.2.le.trans hθbar_ico.2.le)))
        ⟨hnot, hφm_lt_b.le⟩
      exact hθbar_first t ⟨ht_mem.1, ht_mem.2.trans_lt hθ.2⟩ ht_eq
  -- Properties of θM
  obtain ⟨θStar, hθStar_mem, hθStar_max⟩ := hmax
  have hθStar_eq : f θStar = rescaledTimeMax p lam R :=
    (rescaledTimeMax_eq_of_isMaxOn hp hlam hR
      ⟨by linarith [hε.1, hε.2, hθStar_mem.1], hθStar_mem.2.le⟩ hθStar_max).symm
  have hS_M_ne : {θ ∈ Ico (Real.pi / 2 - ε) (Real.pi / 2) |
      f θ = rescaledTimeMax p lam R}.Nonempty :=
    ⟨θStar, ⟨hθStar_mem.1.le, hθStar_mem.2⟩, hθStar_eq⟩
  obtain ⟨hθM_ico, hf_θM, hθM_first⟩ :=
    sInf_mem_Ico_and_eq_of_continuousOn (by linarith [hε.1, hε.2]) le_rfl hcont
      (by rw [hf_pi]; exact (rescaledTimeMax_pos hp hlam hR).ne) hS_M_ne
  have hb_le_θM : f (Real.pi / 2 - ε) ≤ f θM :=
    hf_θM.symm ▸ le_rescaledTimeMax hp hlam hR ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩
  have hmax_sub : IsMaxOn f (Icc θm θM) θM := fun θ hθ ↦
    hf_θM.symm ▸ le_rescaledTimeMax hp hlam hR
      ⟨hθm_mem.1.trans hθ.1, hθ.2.trans hθM_ico.2.le⟩
  have hlt_θM : ∀ θ ∈ Ico θm θM, f θ < f θM := by
    intro θ hθ
    have hle_max : f θ ≤ f θM := hmax_sub ⟨hθ.1, hθ.2.le⟩
    by_cases hlt_b : θ < Real.pi / 2 - ε
    · exact (hmono_θm ⟨hθ.1, hlt_b.le⟩ ⟨hθm_lt_b.le, le_rfl⟩ hlt_b).trans_le hb_le_θM
    · push Not at hlt_b
      exact lt_of_le_of_ne hle_max (hf_θM ▸ hθM_first θ ⟨hlt_b, hθ.2⟩)
  exact ⟨⟨hθm_mem, ⟨hθbar_gt_b, hθbar_ico.2⟩⟩,
    ⟨rfl, hf_θbar, hφm_pos, hgt_φm⟩,
    hmono_θm,
    ⟨hθM_ico, hf_θM, hmax_sub, hlt_θM, hφm_lt_b, hb_le_θM⟩⟩

private lemma deriv_rescaledTimeMap_neg_of_rpow_mul_cos_rpow_le {p lam R θ : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hle : R ^ (p - 1) * Real.cos θ ^ (p + 1) ≤ lam * (p + 1) / (p - 1)) :
    deriv (rescaledTimeMap p lam R) θ < 0 := by
  have hsθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  rw [(hasDerivAt_rescaledTimeMap_theta hp hlam hR.le hθ).deriv, rescaledTimeMapDerivTheta_def]
  let c : ℝ := (p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1))
  have hc_le : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ p - 1)
    have hrhs : (p - 1) * (lam * (p + 1) / (p - 1)) = lam * (p + 1) := by
      field_simp [(by linarith : p - 1 ≠ 0)]
    linarith
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  let den : ℝ → ℝ := fun s ↦ 1 - Real.cos θ ^ 2 * s ^ 2 +
    2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))
  have hden_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < den s := by
    intro s hs
    have h1 : Real.sin θ ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
      have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have h2 : 0 ≤ 2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) *
        (1 - s ^ (p + 1)) := by
      have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by linarith)
      positivity
    dsimp [den]; linarith [sq_pos_of_pos hsθ]
  let g : ℝ → ℝ := fun s ↦ (1 - c * (1 - s ^ (p + 1))) / den s ^ (3 / 2 : ℝ)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    refine ContinuousOn.div ?_ (ContinuousOn.rpow_const ?_ fun s hs ↦
        Or.inl (hden_pos s hs).ne') fun s hs ↦
        (Real.rpow_pos_of_pos (hden_pos s hs) _).ne'
    · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub
        (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))))
    · exact (continuousOn_const.sub
        (continuousOn_const.mul (continuous_id.continuousOn.pow 2))).add
        (continuousOn_const.mul (continuousOn_const.sub
          (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))))
  have hg_pos : 0 < ∫ s in (0 : ℝ)..1, g s := by
    refine intervalIntegral.integral_pos zero_lt_one hg_cont (fun s hs ↦ ?_)
      ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    · have hs_icc := Ioc_subset_Icc_self hs
      have hsp_le : 1 - s ^ (p + 1) ≤ 1 := by linarith [Real.rpow_nonneg hs_icc.1 (p + 1)]
      have hsp_nn : 0 ≤ 1 - s ^ (p + 1) := by
        have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs_icc.1 hs_icc.2 (by linarith)
        linarith
      have hnum : 0 ≤ 1 - c * (1 - s ^ (p + 1)) := by nlinarith
      exact div_nonneg hnum (Real.rpow_pos_of_pos (hden_pos s hs_icc) _).le
    · dsimp [g]
      rw [Real.one_rpow, sub_self, mul_zero, sub_zero]
      exact div_pos one_pos (Real.rpow_pos_of_pos (hden_pos 1 ⟨zero_le_one, le_rfl⟩) _)
  have heq : (∫ s in (0 : ℝ)..1,
      (c * (1 - s ^ (p + 1)) - 1) / den s ^ (3 / 2 : ℝ)) = -∫ s in (0 : ℝ)..1, g s := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; ring
  change 2 * Real.sin θ * ∫ s in (0 : ℝ)..1,
    (c * (1 - s ^ (p + 1)) - 1) / den s ^ (3 / 2 : ℝ) < 0
  rw [heq]
  nlinarith

private lemma rescaledTimeMap_ge_of_rpow_mul_cos_rpow_ge {p lam R θ : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2))
    (hge : lam * (p + 1) / (p - 1) ≤ R ^ (p - 1) * Real.cos θ ^ (p + 1)) :
    2 * Real.sqrt lam * R ^ (-(p - 1) / 2) * Real.cos θ ^ (-(p - 1) / 2) ≤
      rescaledTimeMap p lam R θ := by
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  let Y : ℝ := R ^ (p - 1) * Real.cos θ ^ (p + 1)
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have h1_le : 1 ≤ (p - 1) * Y / (lam * (p + 1)) := by
    rw [one_le_div (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hge (by linarith : 0 ≤ p - 1)
    have hlhs : (p - 1) * (lam * (p + 1) / (p - 1)) = lam * (p + 1) := by
      field_simp [(by linarith : p - 1 ≠ 0)]
    dsimp [Y]; linarith
  have hden_le : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 2),
      rescaledTimeDenom p lam R θ u ≤ Y / lam := by
    intro u hu
    rw [rescaledTimeDenom_def, abs_of_pos hcθ,
      show 2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) = 2 * Y by dsimp [Y]; ring]
    have hsp_le : 1 - Real.sin u ^ (p + 1) ≤ 1 := by
      have hs0 : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (by linarith [Real.pi_pos]))
      linarith [Real.rpow_nonneg hs0 (p + 1)]
    have h2 : 2 * Y / (lam * (p + 1)) * (1 - Real.sin u ^ (p + 1)) ≤
        2 * Y / (lam * (p + 1)) :=
      mul_le_of_le_one_right (by positivity) hsp_le
    have hsum : (p - 1) * Y / (lam * (p + 1)) + 2 * Y / (lam * (p + 1)) = Y / lam := by
      field_simp [(by linarith : p + 1 ≠ 0), hlam.ne']; ring
    have hsq : 0 ≤ Real.cos θ ^ 2 * Real.sin u ^ 2 := by positivity
    linarith
  have hJ_ge : 1 / Real.sqrt (Y / lam) ≤
      ∫ u in (0 : ℝ)..Real.pi / 2, Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u) := by
    have hmono := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
      ((Real.continuous_cos.div_const (Real.sqrt (Y / lam))).intervalIntegrable 0 (Real.pi / 2))
      (intervalIntegrable_rescaledTime_kernel hp hlam hR.le (Ico_subset_Icc_self hθ))
      fun u hu ↦ by
        have hcu : 0 ≤ Real.cos u :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
        by_cases hu_pi : u = Real.pi / 2
        · subst hu_pi; simp
        · have hpos := rescaledTimeDenom_pos_of_mem_Ico hp hlam hR.le (Or.inl hcθ.ne')
            ⟨hu.1, lt_of_le_of_ne hu.2 hu_pi⟩
          exact div_le_div_of_nonneg_left hcu (Real.sqrt_pos.mpr hpos)
            (Real.sqrt_le_sqrt (hden_le u hu))
    have hcos_int : (∫ u in (0 : ℝ)..Real.pi / 2, Real.cos u / Real.sqrt (Y / lam)) =
        1 / Real.sqrt (Y / lam) := by
      rw [intervalIntegral.integral_div, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    linarith
  rw [rescaledTimeMap_def]
  have hmul := mul_le_mul_of_nonneg_left hJ_ge (by positivity : 0 ≤ 2 * Real.cos θ)
  refine le_trans ?_ hmul
  have hsqY : Real.sqrt (Y / lam) =
      R ^ ((p - 1) / 2) * Real.cos θ ^ ((p + 1) / 2) / Real.sqrt lam := by
    dsimp [Y]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Real.rpow_nonneg hR.le _),
      Real.sqrt_eq_rpow (R ^ (p - 1)), Real.sqrt_eq_rpow (Real.cos θ ^ (p + 1)),
      ← Real.rpow_mul hR.le, ← Real.rpow_mul hcθ.le]
    ring_nf
  rw [hsqY]
  have hR_pow : R ^ (-(p - 1) / 2) * R ^ ((p - 1) / 2) = 1 := by
    rw [← Real.rpow_add hR, show -(p - 1) / 2 + (p - 1) / 2 = 0 by ring, Real.rpow_zero]
  have hc_pow : Real.cos θ ^ (-(p - 1) / 2) * Real.cos θ ^ ((p + 1) / 2) = Real.cos θ := by
    rw [← Real.rpow_add hcθ, show -(p - 1) / 2 + (p + 1) / 2 = 1 by ring, Real.rpow_one]
  have hsq_pos : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hden_ne : R ^ ((p - 1) / 2) * Real.cos θ ^ ((p + 1) / 2) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hcθ _)).ne'
  rw [one_div_div, mul_div_assoc', le_div_iff₀ (by positivity)]
  exact le_of_eq <|
    calc 2 * Real.sqrt lam * R ^ (-(p - 1) / 2) * Real.cos θ ^ (-(p - 1) / 2) *
          (R ^ ((p - 1) / 2) * Real.cos θ ^ ((p + 1) / 2))
        = 2 * Real.sqrt lam * (R ^ (-(p - 1) / 2) * R ^ ((p - 1) / 2)) *
            (Real.cos θ ^ (-(p - 1) / 2) * Real.cos θ ^ ((p + 1) / 2)) := by ring
      _ = 2 * Real.cos θ * Real.sqrt lam := by rw [hR_pow, hc_pow]; ring

/-- For any `1 < p`, `0 < lam`, and `ε ∈ (0, π / 4)`, there exists `RStar > 0` such that for all
`R > RStar`, the profile landmarks satisfy `θ_m ∈ [0, ε)`, `θ_M ∈ (π / 2 - ε, θ_bar)`,
`θ_bar ∈ (π / 2 - ε, π / 2)`, and all positivity, monotonicity, and global-maximum properties on
`[θ_m, θ_bar]`. -/
theorem exists_threshold_rescaledTimeProfile {p lam ε : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4)) :
    ∃ RStar > 0, ∀ R > RStar,
      let θm := rescaledTimeMinAngle p lam R ε
      let φm := rescaledTimeMinVal p lam R ε
      let θM := rescaledTimeMaxAngle p lam R ε
      let θbar := rescaledTimeRightAngle p lam R ε
      θm ∈ Ico 0 ε ∧
        θM ∈ Ioo (Real.pi / 2 - ε) θbar ∧
        θbar < Real.pi / 2 ∧
        (rescaledTimeMap p lam R θm = φm ∧ rescaledTimeMap p lam R θbar = φm ∧ 0 < φm ∧
          ∀ θ ∈ Ioo θm θbar, φm < rescaledTimeMap p lam R θ) ∧
        StrictMonoOn (rescaledTimeMap p lam R) (Icc θm (Real.pi / 2 - ε)) ∧
        rescaledTimeMap p lam R θM = rescaledTimeMax p lam R ∧
        IsMaxOn (rescaledTimeMap p lam R) (Icc θm θM) θM ∧
        (∀ θ ∈ Ico θm θM, rescaledTimeMap p lam R θ < rescaledTimeMap p lam R θM) ∧
        φm < rescaledTimeMap p lam R (Real.pi / 2 - ε) ∧
        rescaledTimeMap p lam R (Real.pi / 2 - ε) < rescaledTimeMap p lam R θM := by
  have hc_b0 : 0 < Real.cos (Real.pi / 2 - ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hε.2], by linarith [hε.1]⟩
  let Lε : ℝ := rescaledTimeLimit p lam ε + 1
  have hLε_pos : 0 < Lε := by
    dsimp [Lε]
    rw [rescaledTimeLimit_def]
    have hcε : 0 < Real.cos ε :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hε.1], by linarith [hε.2, Real.pi_pos]⟩
    have hbpos := beta_inv_add_one_half_pos (by linarith : -1 < p)
    positivity
  let target : ℝ := (2 * Real.sqrt lam / Lε) ^ (2 / (p - 1))
  have htarget_pos : 0 < target := Real.rpow_pos_of_pos (by positivity) _
  let δcos : ℝ := min (Real.cos (Real.pi / 2 - ε)) target / 2
  have hδcos_pos : 0 < δcos := by positivity
  have hδcos_lt_b0 : δcos < Real.cos (Real.pi / 2 - ε) :=
    (half_lt_self (by positivity)).trans_le (min_le_left _ _)
  have hδcos_lt_target : δcos < target :=
    (half_lt_self (by positivity)).trans_le (min_le_right _ _)
  have hδcos_le_one : δcos ≤ 1 := hδcos_lt_b0.le.trans (Real.cos_le_one _)
  let b₁ : ℝ := Real.arccos δcos
  have hb₁_cos : Real.cos b₁ = δcos := Real.cos_arccos (by linarith) hδcos_le_one
  have hb₁_gt : Real.pi / 2 - ε < b₁ := by
    have harc := Real.arccos_lt_arccos (by linarith) hδcos_lt_b0 (Real.cos_le_one _)
    rwa [Real.arccos_cos (by linarith [hε.1, hε.2]) (by linarith [hε.1, Real.pi_pos])] at harc
  have hb₁_lt : b₁ < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hδcos_pos hδcos_le_one
  have hb₁_large : rescaledTimeLimit p lam ε <
      2 * Real.sqrt lam * Real.cos b₁ ^ (-(p - 1) / 2) := by
    rw [hb₁_cos]
    have hpow_lt : δcos ^ ((p - 1) / 2) < 2 * Real.sqrt lam / Lε := by
      calc δcos ^ ((p - 1) / 2) < target ^ ((p - 1) / 2) :=
            Real.rpow_lt_rpow hδcos_pos.le hδcos_lt_target (by linarith)
        _ = 2 * Real.sqrt lam / Lε := by
            dsimp [target]
            rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.sqrt lam / Lε),
              show 2 / (p - 1) * ((p - 1) / 2) = 1 by field_simp [(by linarith : p - 1 ≠ 0)],
              Real.rpow_one]
    have hinv_gt : Lε / (2 * Real.sqrt lam) < (δcos ^ ((p - 1) / 2))⁻¹ := by
      have := inv_strictAnti₀ (Real.rpow_pos_of_pos hδcos_pos _) hpow_lt
      rwa [inv_div] at this
    have hneg_eq : (δcos ^ ((p - 1) / 2))⁻¹ = δcos ^ (-(p - 1) / 2) := by
      rw [← Real.rpow_neg hδcos_pos.le]; congr 1; ring
    rw [hneg_eq, div_lt_iff₀ (by positivity)] at hinv_gt
    dsimp [Lε] at hinv_gt
    linarith
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := exists_threshold_rescaledTimeMap (p := p) (lam := lam)
    (a := ε / 2) (b := b₁) hp hlam (half_pos hε.1) (by linarith [hε.1, hε.2]) hb₁_lt
  let C₀ : ℝ := lam * (p + 1) / (p - 1)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let R₂ : ℝ := (C₀ / δcos ^ (p + 1)) ^ (1 / (p - 1)) + 1
  have hR₂_pos : 0 < R₂ := by positivity
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁_pos (le_max_left _ _), fun R hR ↦ ?_⟩
  dsimp only
  have hR_gt1 : R₁ < R := (le_max_left R₁ R₂).trans_lt hR
  have hR_gt2 : R₂ < R := (le_max_right R₁ R₂).trans_lt hR
  have hR_pos : 0 < R := hR₁_pos.trans hR_gt1
  obtain ⟨hmono_half_b1, ⟨θStar, hθStar_b1, hθStar_max⟩, _, _⟩ := hR₁ R hR_gt1
  have hmono_ε : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε)) :=
    hmono_half_b1.mono (Icc_subset_Icc (by linarith [hε.1]) hb₁_gt.le)
  have hθStar_ioo : θStar ∈ Ioo (Real.pi / 2 - ε) (Real.pi / 2) :=
    ⟨hb₁_gt.trans hθStar_b1.1, hθStar_b1.2⟩
  obtain ⟨⟨hθm_icc, hθbar_ioo⟩, hpart_a, hpart_b,
    ⟨hθM_ico, hf_θM, hmax_sub, hlt_θM, hφm_lt_b, _⟩⟩ :=
    rescaledTimeProfile_of_strictMonoOn hp hlam hR_pos hε hmono_ε ⟨θStar, hθStar_ioo, hθStar_max⟩
  set θm := rescaledTimeMinAngle p lam R ε
  set φm := rescaledTimeMinVal p lam R ε
  set θM := rescaledTimeMaxAngle p lam R ε
  set θbar := rescaledTimeRightAngle p lam R ε
  -- Show θm ≤ ε / 2 < ε
  have hθm_le_half : θm ≤ ε / 2 := by
    refine csInf_le ⟨0, fun _ hθ ↦ hθ.1.1⟩ ⟨⟨(half_pos hε.1).le, by linarith [hε.1]⟩, ?_⟩
    exact hmono_half_b1.mono (Icc_subset_Icc_right hb₁_gt.le)
  have hθm_lt_ε : θm < ε := by linarith [hε.1]
  -- Show θM > π/2 - ε because φ is strictly increasing on [π/2 - ε, b₁]
  have hb_lt_b1 : rescaledTimeMap p lam R (Real.pi / 2 - ε) < rescaledTimeMap p lam R b₁ :=
    hmono_half_b1 ⟨by linarith [hε.1, hε.2], hb₁_gt.le⟩ ⟨by linarith [hε.1, hε.2], le_rfl⟩ hb₁_gt
  have hb1_le_max : rescaledTimeMap p lam R b₁ ≤ rescaledTimeMap p lam R θM :=
    hf_θM.symm ▸ le_rescaledTimeMax hp hlam hR_pos ⟨by linarith [hε.1, hε.2, hb₁_gt], hb₁_lt.le⟩
  have hb_lt_θM_val : rescaledTimeMap p lam R (Real.pi / 2 - ε) < rescaledTimeMap p lam R θM :=
    hb_lt_b1.trans_le hb1_le_max
  have hθM_gt_b : Real.pi / 2 - ε < θM :=
    lt_of_le_of_ne hθM_ico.1 fun h ↦ (h ▸ hb_lt_θM_val).false
  -- Use θ_crit to show θM ≤ θ_crit < θbar
  have hR_b1_gt : C₀ < R ^ (p - 1) * δcos ^ (p + 1) := by
    have h1 : (C₀ / δcos ^ (p + 1)) ^ (1 / (p - 1)) < R := by dsimp [R₂] at hR_gt2; linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (by linarith : 0 < p - 1)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p - 1 ≠ 0),
      Real.rpow_one, div_lt_iff₀ (by positivity)] at h2
    exact h2
  let cR : ℝ := (C₀ / R ^ (p - 1)) ^ (1 / (p + 1))
  have hcR_pos : 0 < cR := Real.rpow_pos_of_pos (by positivity) _
  have hcR_lt_δ : cR < δcos := by
    have hdiv : C₀ / R ^ (p - 1) < δcos ^ (p + 1) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hR_pos _)).mpr (by linarith)
    calc cR < (δcos ^ (p + 1)) ^ (1 / (p + 1)) :=
          Real.rpow_lt_rpow (by positivity) hdiv (by positivity)
      _ = δcos := by
          rw [← Real.rpow_mul hδcos_pos.le, mul_one_div_cancel (by linarith : p + 1 ≠ 0),
            Real.rpow_one]
  let θcrit : ℝ := Real.arccos cR
  have hcR_le_one : cR ≤ 1 := hcR_lt_δ.le.trans hδcos_le_one
  have hcos_crit : Real.cos θcrit = cR := Real.cos_arccos (by linarith) hcR_le_one
  have hb1_lt_crit : b₁ < θcrit :=
    Real.arccos_lt_arccos (by linarith) hcR_lt_δ hδcos_le_one
  have hcrit_lt_pi : θcrit < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hcR_pos hcR_le_one
  have hcrit_pos : 0 < θcrit := by linarith [hε.1, hε.2, hb₁_gt, hb1_lt_crit]
  have hcrit_eq : R ^ (p - 1) * Real.cos θcrit ^ (p + 1) = C₀ := by
    rw [hcos_crit]
    dsimp [cR]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p + 1 ≠ 0),
      Real.rpow_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hR_pos _).ne']
  -- Strictly decreasing on [θcrit, π/2]
  have hanti_crit : StrictAntiOn (rescaledTimeMap p lam R) (Icc θcrit (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc θcrit (Real.pi / 2))
      ((continuousOn_rescaledTimeMap_theta hp hlam hR_pos).mono
        (Icc_subset_Icc hcrit_pos.le le_rfl)) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    have hθ_ioo : θ ∈ Ioo 0 (Real.pi / 2) := ⟨hcrit_pos.trans hθ.1, hθ.2⟩
    have hcθ_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_ioo.1], hθ_ioo.2⟩
    have hcos_lt : Real.cos θ < Real.cos θcrit :=
      Real.strictAntiOn_cos ⟨hcrit_pos.le, hcrit_lt_pi.le.trans (by linarith [Real.pi_pos])⟩
        ⟨hθ_ioo.1.le, hθ_ioo.2.le.trans (by linarith [Real.pi_pos])⟩ hθ.1
    refine deriv_rescaledTimeMap_neg_of_rpow_mul_cos_rpow_le hp hlam hR_pos hθ_ioo ?_
    calc R ^ (p - 1) * Real.cos θ ^ (p + 1)
        ≤ R ^ (p - 1) * Real.cos θcrit ^ (p + 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hcθ_pos.le hcos_lt.le (by linarith))
            (Real.rpow_nonneg hR_pos.le _)
      _ = C₀ := hcrit_eq
  -- Hence θM ≤ θcrit
  have hθM_le_crit : θM ≤ θcrit := by
    by_contra hgt_crit
    push Not at hgt_crit
    have hlt_val := hanti_crit ⟨le_rfl, hcrit_lt_pi.le⟩ ⟨hgt_crit.le, hθM_ico.2.le⟩ hgt_crit
    have hle_val : rescaledTimeMap p lam R θcrit ≤ rescaledTimeMap p lam R θM :=
      hf_θM.symm ▸ le_rescaledTimeMax hp hlam hR_pos ⟨hcrit_pos.le, hcrit_lt_pi.le⟩
    linarith
  -- Show φ(R, θ) > φm on [b₁, θcrit], hence θbar > θcrit
  have hφm_le_lim : φm ≤ R ^ (-(p - 1) / 2) * rescaledTimeLimit p lam ε := by
    have hθm_ico : θm ∈ Ico 0 (Real.pi / 2) := ⟨hθm_icc.1, by linarith [hθm_lt_ε, hε.1, hε.2]⟩
    have hc_θm : 0 < Real.cos θm :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθm_icc.1], hθm_ico.2⟩
    have hc_ε : 0 < Real.cos ε :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hε.1], by linarith [hε.2, Real.pi_pos]⟩
    have hcos_ge : Real.cos ε ≤ Real.cos θm :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hθm_icc.1, by linarith [Real.pi_pos, hθm_ico.2]⟩
        ⟨hε.1.le, by linarith [Real.pi_pos, hε.2]⟩ hθm_lt_ε.le
    have hlim_le : rescaledTimeLimit p lam θm ≤ rescaledTimeLimit p lam ε := by
      rw [rescaledTimeLimit_def, rescaledTimeLimit_def]
      have hpow_le : Real.cos θm ^ (-(p - 1) / 2) ≤ Real.cos ε ^ (-(p - 1) / 2) := by
        rw [show (-(p - 1) / 2 : ℝ) = -((p - 1) / 2) by ring, Real.rpow_neg hc_θm.le,
          Real.rpow_neg hc_ε.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_ε _)
          (Real.rpow_le_rpow hc_ε.le hcos_ge (by linarith))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _))
        (beta_inv_add_one_half_pos (by linarith)).le
    have hprod := (rpow_mul_rescaledTimeMap_le_limit hp hlam hR_pos hθm_ico).trans hlim_le
    have hm := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hR_pos.le (-(p - 1) / 2))
    have hcancel : R ^ (-(p - 1) / 2) * (R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θm) = φm := by
      rw [← mul_assoc, ← Real.rpow_add hR_pos,
        show -(p - 1) / 2 + (p - 1) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      rfl
    rwa [hcancel] at hm
  have hgt_on_b1_crit : ∀ θ ∈ Icc b₁ θcrit, φm < rescaledTimeMap p lam R θ := by
    intro θ hθ
    have hθ_ico : θ ∈ Ico 0 (Real.pi / 2) :=
      ⟨by linarith [hε.1, hε.2, hb₁_gt, hθ.1], hθ.2.trans_lt hcrit_lt_pi⟩
    have hcθ : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_ico.1], hθ_ico.2⟩
    have hcos_ge_crit : Real.cos θcrit ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hθ_ico.1, hθ_ico.2.le.trans (by linarith [Real.pi_pos])⟩
        ⟨hcrit_pos.le, hcrit_lt_pi.le.trans (by linarith [Real.pi_pos])⟩ hθ.2
    have hcos_le_b1 : Real.cos θ ≤ Real.cos b₁ :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hε.1, hε.2, hb₁_gt], hb₁_lt.le.trans (by linarith [Real.pi_pos])⟩
        ⟨hθ_ico.1, hθ_ico.2.le.trans (by linarith [Real.pi_pos])⟩ hθ.1
    have hge_C0 : C₀ ≤ R ^ (p - 1) * Real.cos θ ^ (p + 1) := by
      rw [← hcrit_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hcos_crit ▸ hcR_pos.le) hcos_ge_crit (by linarith))
        (Real.rpow_nonneg hR_pos.le _)
    have hlb := rescaledTimeMap_ge_of_rpow_mul_cos_rpow_ge hp hlam hR_pos hθ_ico hge_C0
    have hpow_ge : Real.cos b₁ ^ (-(p - 1) / 2) ≤ Real.cos θ ^ (-(p - 1) / 2) := by
      rw [show (-(p - 1) / 2 : ℝ) = -((p - 1) / 2) by ring, Real.rpow_neg (hb₁_cos ▸ hδcos_pos.le),
        Real.rpow_neg hcθ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hcθ _)
        (Real.rpow_le_rpow hcθ.le hcos_le_b1 (by linarith))
    have hstrict : R ^ (-(p - 1) / 2) * rescaledTimeLimit p lam ε <
        2 * Real.sqrt lam * R ^ (-(p - 1) / 2) * Real.cos b₁ ^ (-(p - 1) / 2) := by
      have hm := mul_lt_mul_of_pos_left hb₁_large (Real.rpow_pos_of_pos hR_pos (-(p - 1) / 2))
      linarith
    have hle_step : 2 * Real.sqrt lam * R ^ (-(p - 1) / 2) * Real.cos b₁ ^ (-(p - 1) / 2) ≤
        2 * Real.sqrt lam * R ^ (-(p - 1) / 2) * Real.cos θ ^ (-(p - 1) / 2) :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    exact (hφm_le_lim.trans_lt hstrict).trans_le (hle_step.trans hlb)
  have hcrit_lt_bar : θcrit < θbar := by
    by_contra hle_crit
    push Not at hle_crit
    by_cases hle_b1 : θbar ≤ b₁
    · have hgt := hmono_half_b1 ⟨by linarith [hε.1, hε.2], hb₁_gt.le⟩
        ⟨by linarith [hε.1, hε.2, hθbar_ioo.1], hle_b1⟩ hθbar_ioo.1
      have : φm < rescaledTimeMap p lam R θbar := hφm_lt_b.trans hgt
      linarith [hpart_a.2.1]
    · push Not at hle_b1
      have : φm < rescaledTimeMap p lam R θbar := hgt_on_b1_crit θbar ⟨hle_b1.le, hle_crit⟩
      linarith [hpart_a.2.1]
  exact ⟨⟨hθm_icc.1, hθm_lt_ε⟩, ⟨hθM_gt_b, hθM_le_crit.trans_lt hcrit_lt_bar⟩, hθbar_ioo.2,
    hpart_a, hpart_b, hf_θM, hmax_sub, hlt_θM, hφm_lt_b, hb_lt_θM_val⟩

/-! ### 3. Piecewise Monotonicity, Mountain Climbing, and Real-Analytic Counterexample -/

/-- Piecewise strict monotonicity of `rescaledTimeMap p lam R` on `[θ_m, θ_bar]`, obtained by
concatenating strict monotonicity on `[θ_m, π / 2 - ε]` with real-analyticity on
`[π / 2 - ε, θ_bar] ⊆ (0, π / 2)`. -/
theorem isPiecewiseStrictMonoOn_rescaledTimeMap_profile {p lam R ε : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hmono : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε)))
    (hmax : ∃ θStar ∈ Ioo (Real.pi / 2 - ε) (Real.pi / 2),
      IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θStar) :
    MountainClimbing.IsPiecewiseStrictMonoOn (rescaledTimeMap p lam R)
      (rescaledTimeMinAngle p lam R ε) (rescaledTimeRightAngle p lam R ε) := by
  obtain ⟨⟨hθm_icc, hθbar_ioo⟩, ⟨_, hf_θbar, _, _⟩, hmono_θm, ⟨_, _, _, _, hφm_lt_b, _⟩⟩ :=
    rescaledTimeProfile_of_strictMonoOn hp hlam hR hε hmono hmax
  have hcont : ContinuousOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) :=
    continuousOn_rescaledTimeMap_theta hp hlam hR
  have hlt1 : rescaledTimeMinAngle p lam R ε < Real.pi / 2 - ε := by
    linarith [hθm_icc.2, hε.2]
  have hpm1 : MountainClimbing.IsPiecewiseStrictMonoOn (rescaledTimeMap p lam R)
      (rescaledTimeMinAngle p lam R ε) (Real.pi / 2 - ε) :=
    hmono_θm.isPiecewiseStrictMonoOn hlt1
      (hcont.mono (Icc_subset_Icc hθm_icc.1 (by linarith [hε.1])))
  have hnc : ¬ ∃ c, EqOn (rescaledTimeMap p lam R) (fun _ : ℝ ↦ c) (Ioo 0 (Real.pi / 2)) := by
    rintro ⟨c, hc⟩
    have h1 : rescaledTimeMap p lam R (Real.pi / 2 - ε) = c :=
      hc ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩
    have h2 : rescaledTimeMap p lam R (rescaledTimeRightAngle p lam R ε) = c :=
      hc ⟨by linarith [hε.1, hε.2, hθbar_ioo.1], hθbar_ioo.2⟩
    linarith
  have hpm2 : MountainClimbing.IsPiecewiseStrictMonoOn (rescaledTimeMap p lam R)
      (Real.pi / 2 - ε) (rescaledTimeRightAngle p lam R ε) :=
    MountainClimbing.isPiecewiseStrictMonoOn_of_analyticOnNhd
      (analyticOnNhd_rescaledTimeMap_theta hp hlam hR.le) isPreconnected_Ioo
      (fun x hx ↦ ⟨by linarith [hε.1, hε.2, hx.1], hx.2.trans_lt hθbar_ioo.2⟩)
      hθbar_ioo.1 hnc
  exact hpm1.trans hpm2

/-- Equal-altitude mountain-climbing parameterization on `[θ_m, θ_bar]` whenever `θ_M < θ_bar`:
there exist continuous paths `γ₁, γ₂ : [0, 1] → ℝ` climbing from `(θ_m, θ_bar)` to `(θ_M, θ_M)`
with `γ₁ s ∈ (θ_m, θ_M]` and `γ₂ s ∈ (θ_M, θ_bar)` for all `s ∈ (0, 1)`. -/
theorem exists_mountain_climbing_rescaledTimeMap {p lam R ε : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hmono : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε)))
    (hmax : ∃ θStar ∈ Ioo (Real.pi / 2 - ε) (Real.pi / 2),
      IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θStar)
    (hM_lt_bar : rescaledTimeMaxAngle p lam R ε < rescaledTimeRightAngle p lam R ε) :
    let θm := rescaledTimeMinAngle p lam R ε
    let θM := rescaledTimeMaxAngle p lam R ε
    let θbar := rescaledTimeRightAngle p lam R ε
    ∃ γ₁ γ₂ : ℝ → ℝ,
      ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = θm ∧ γ₂ 0 = θbar ∧ γ₁ 1 = θM ∧ γ₂ 1 = θM ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioc θm θM ∧ γ₂ s ∈ Ioo θM θbar) ∧
      (∀ s ∈ Icc 0 1, rescaledTimeMap p lam R (γ₁ s) = rescaledTimeMap p lam R (γ₂ s)) := by
  dsimp only
  obtain ⟨⟨hθm_icc, hθbar_ioo⟩, ⟨hf_θm, hf_θbar, _, hgt_φm⟩, _,
    ⟨hθM_ico, hf_θM, _, hlt_θM, _, _⟩⟩ :=
    rescaledTimeProfile_of_strictMonoOn hp hlam hR hε hmono hmax
  have hpm := isPiecewiseStrictMonoOn_rescaledTimeMap_profile hp hlam hR hε hmono hmax
  have hθM_ioo : rescaledTimeMaxAngle p lam R ε ∈
      Ioo (rescaledTimeMinAngle p lam R ε) (rescaledTimeRightAngle p lam R ε) :=
    ⟨by linarith [hθm_icc.2, hε.2, hθM_ico.1], hM_lt_bar⟩
  refine MountainClimbing.exists_mountain_climbing_peak hpm hθM_ioo (hf_θm.trans hf_θbar.symm)
    (fun θ hθ ↦ ⟨hf_θm.symm ▸ hgt_φm θ hθ, ?_⟩) hlt_θM
  exact hf_θM.symm ▸ le_rescaledTimeMax hp hlam hR
    ⟨hθm_icc.1.trans hθ.1.le, hθ.2.le.trans hθbar_ioo.2.le⟩

/-- Large-radius threshold mountain-climbing theorem: for any `1 < p`, `0 < lam`, and
`ε ∈ (0, π / 4)`, there exists `RStar > 0` such that for every `R > RStar`, both the profile
bounds and the equal-altitude mountain-climbing parameterization hold on `[θ_m, θ_bar]`. -/
theorem exists_threshold_mountain_climbing_rescaledTimeMap {p lam ε : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4)) :
    ∃ RStar > 0, ∀ R > RStar,
      let θm := rescaledTimeMinAngle p lam R ε
      let φm := rescaledTimeMinVal p lam R ε
      let θM := rescaledTimeMaxAngle p lam R ε
      let θbar := rescaledTimeRightAngle p lam R ε
      θm ∈ Ico 0 ε ∧
        θM ∈ Ioo (Real.pi / 2 - ε) θbar ∧
        θbar < Real.pi / 2 ∧
        rescaledTimeMap p lam R θm = φm ∧
        rescaledTimeMap p lam R θbar = φm ∧
        0 < φm ∧
        φm < rescaledTimeMax p lam R ∧
        rescaledTimeMap p lam R θM = rescaledTimeMax p lam R ∧
        (∃ γ₁ γ₂ : ℝ → ℝ,
          ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
          γ₁ 0 = θm ∧ γ₂ 0 = θbar ∧ γ₁ 1 = θM ∧ γ₂ 1 = θM ∧
          (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioc θm θM ∧ γ₂ s ∈ Ioo θM θbar) ∧
          (∀ s ∈ Icc 0 1, rescaledTimeMap p lam R (γ₁ s) = rescaledTimeMap p lam R (γ₂ s))) := by
  obtain ⟨RStar, hRStar_pos, hprof⟩ := exists_threshold_rescaledTimeProfile hp hlam hε
  refine ⟨RStar, hRStar_pos, fun R hR ↦ ?_⟩
  dsimp only
  have hR_pos : 0 < R := hRStar_pos.trans hR
  obtain ⟨hθm, hθM, hθbar, ⟨hf_θm, hf_θbar, hφm_pos, _⟩, hmono_θm,
    hf_θM, _, _, hφm_lt_b, hb_lt_M⟩ := hprof R hR
  have hmono_ε : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε)) :=
    hmono_θm.mono (Icc_subset_Icc hθm.2.le le_rfl)
  have hmax_θM : ∃ θStar ∈ Ioo (Real.pi / 2 - ε) (Real.pi / 2),
      IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θStar :=
    ⟨rescaledTimeMaxAngle p lam R ε, ⟨hθM.1, hθM.2.trans hθbar⟩,
      fun θ hθ ↦ hf_θM.symm ▸ le_rescaledTimeMax hp hlam hR_pos hθ⟩
  exact ⟨hθm, hθM, hθbar, hf_θm, hf_θbar, hφm_pos, hf_θM ▸ hφm_lt_b.trans hb_lt_M, hf_θM,
    exists_mountain_climbing_rescaledTimeMap hp hlam hR_pos hε hmono_ε hmax_θM hθM.2⟩

/-- Conditional strict-interior mountain-climbing parameterization: if `θ_M` is the unique global
maximizer of `rescaledTimeMap p lam R` in `[θ_m, θ_bar]` (so `φ(R, θ) < φ(R, θ_M)` on
`(θ_M, θ_bar]`), then the first climber stays strictly inside `(θ_m, θ_M)` for all `s ∈ (0, 1)`. -/
theorem exists_mountain_climbing_rescaledTimeMap_strict {p lam R ε : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hmono : StrictMonoOn (rescaledTimeMap p lam R) (Icc ε (Real.pi / 2 - ε)))
    (hmax : ∃ θStar ∈ Ioo (Real.pi / 2 - ε) (Real.pi / 2),
      IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θStar)
    (hM_lt_bar : rescaledTimeMaxAngle p lam R ε < rescaledTimeRightAngle p lam R ε)
    (huniq_right : ∀ θ ∈ Ioc (rescaledTimeMaxAngle p lam R ε) (rescaledTimeRightAngle p lam R ε),
      rescaledTimeMap p lam R θ < rescaledTimeMap p lam R (rescaledTimeMaxAngle p lam R ε)) :
    let θm := rescaledTimeMinAngle p lam R ε
    let θM := rescaledTimeMaxAngle p lam R ε
    let θbar := rescaledTimeRightAngle p lam R ε
    ∃ γ₁ γ₂ : ℝ → ℝ,
      ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = θm ∧ γ₂ 0 = θbar ∧ γ₁ 1 = θM ∧ γ₂ 1 = θM ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo θm θM ∧ γ₂ s ∈ Ioo θM θbar) ∧
      (∀ s ∈ Icc 0 1, rescaledTimeMap p lam R (γ₁ s) = rescaledTimeMap p lam R (γ₂ s)) := by
  dsimp only
  obtain ⟨⟨hθm_icc, hθbar_ioo⟩, ⟨hf_θm, hf_θbar, _, hgt_φm⟩, _,
    ⟨hθM_ico, hf_θM, _, hlt_θM, _, _⟩⟩ :=
    rescaledTimeProfile_of_strictMonoOn hp hlam hR hε hmono hmax
  have hpm := isPiecewiseStrictMonoOn_rescaledTimeMap_profile hp hlam hR hε hmono hmax
  have hθM_ioo : rescaledTimeMaxAngle p lam R ε ∈
      Ioo (rescaledTimeMinAngle p lam R ε) (rescaledTimeRightAngle p lam R ε) :=
    ⟨by linarith [hθm_icc.2, hε.2, hθM_ico.1], hM_lt_bar⟩
  refine MountainClimbing.exists_mountain_climbing_peak_strict hpm hθM_ioo
    (hf_θm.trans hf_θbar.symm) (fun θ hθ ↦ ⟨hf_θm.symm ▸ hgt_φm θ hθ, ?_⟩) hlt_θM huniq_right
  exact hf_θM.symm ▸ le_rescaledTimeMax hp hlam hR
    ⟨hθm_icc.1.trans hθ.1.le, hθ.2.le.trans hθbar_ioo.2.le⟩

/-- Real-analytic two-peak polynomial `x ↦ 9 + 2 x^2 - x^4` on `[-2, 2]`: equals `1 > 0` at both
endpoints `±2`, stays strictly above `1` on `(-2, 2)`, is strictly increasing on `[-2, -1]`, and
attains its global maximum `10` at both `x = -1` (the leftmost maximizer) and `x = 1`. -/
def quarticTwoPeakProfile (x : ℝ) : ℝ :=
  9 + 2 * x ^ 2 - x ^ 4

theorem quarticTwoPeakProfile_def (x : ℝ) :
    quarticTwoPeakProfile x = 9 + 2 * x ^ 2 - x ^ 4 := by
  rfl

@[simp, grind =]
theorem quarticTwoPeakProfile_apply (x : ℝ) :
    quarticTwoPeakProfile x = 9 + 2 * x ^ 2 - x ^ 4 := by
  rfl

/-- Real-analytic counterexample to strict left-interior membership without peak uniqueness:
`quarticTwoPeakProfile` is real-analytic on `ℝ`, satisfies `f(-2) = f(2) = 1 > 0`,
`1 < f(x) ≤ 10 = f(-1)` on `(-2, 2)`, `StrictMonoOn f [-2, -1]`, and `f(x) < f(-1)` on `[-2, -1)`,
yet because `f(1) = 10` is a second global maximum in `(-1, 2)`, no continuous equal-altitude pair
`γ₁, γ₂ : [0, 1] → ℝ` from `(-2, 2)` to `(-1, -1)` can satisfy `γ₁ s ∈ (-2, -1)` for all
`s ∈ (0, 1)`. -/
theorem not_exists_strict_left_climber_quarticTwoPeakProfile :
    AnalyticOnNhd ℝ quarticTwoPeakProfile univ ∧
      quarticTwoPeakProfile (-2) = 1 ∧
      quarticTwoPeakProfile 2 = 1 ∧
      quarticTwoPeakProfile (-1) = 10 ∧
      quarticTwoPeakProfile 1 = 10 ∧
      StrictMonoOn quarticTwoPeakProfile (Icc (-2) (-1)) ∧
      (∀ x ∈ Ioo (-2 : ℝ) 2, 1 < quarticTwoPeakProfile x ∧ quarticTwoPeakProfile x ≤ 10) ∧
      (∀ x ∈ Ico (-2 : ℝ) (-1), quarticTwoPeakProfile x < quarticTwoPeakProfile (-1)) ∧
      ¬ ∃ γ₁ γ₂ : ℝ → ℝ,
        ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
        γ₁ 0 = -2 ∧ γ₂ 0 = 2 ∧ γ₁ 1 = -1 ∧ γ₂ 1 = -1 ∧
        (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo (-2) (-1)) ∧
        (∀ s ∈ Icc 0 1, quarticTwoPeakProfile (γ₁ s) = quarticTwoPeakProfile (γ₂ s)) := by
  have han : AnalyticOnNhd ℝ quarticTwoPeakProfile univ :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2))).sub
      (analyticOnNhd_id.pow 4)
  refine ⟨han, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [quarticTwoPeakProfile_apply]
    have hdiff : (9 + 2 * y ^ 2 - y ^ 4) - (9 + 2 * x ^ 2 - x ^ 4) =
        (x - y) * (x + y) * (x ^ 2 + y ^ 2 - 2) := by ring
    have h1 : x - y < 0 := by linarith
    have h2 : x + y < 0 := by linarith [hx.2, hy.2]
    have h3 : 0 < x ^ 2 + y ^ 2 - 2 := by nlinarith [hx.2, hy.2, hxy]
    have hprod : 0 < (x - y) * (x + y) * (x ^ 2 + y ^ 2 - 2) :=
      mul_pos (mul_pos_of_neg_of_neg h1 h2) h3
    linarith
  · intro x hx
    simp only [quarticTwoPeakProfile_apply]
    have hx2 : x ^ 2 < 4 := by nlinarith [hx.1, hx.2]
    have h1 : 9 + 2 * x ^ 2 - x ^ 4 - 1 = (4 - x ^ 2) * (x ^ 2 + 2) := by ring
    have h2 : 10 - (9 + 2 * x ^ 2 - x ^ 4) = (x ^ 2 - 1) ^ 2 := by ring
    exact ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg (x ^ 2 - 1)]⟩
  · intro x hx
    simp only [quarticTwoPeakProfile_apply]
    have h1 : (9 + 2 * (-1 : ℝ) ^ 2 - (-1 : ℝ) ^ 4) - (9 + 2 * x ^ 2 - x ^ 4) =
        (x ^ 2 - 1) ^ 2 := by ring
    have hx2 : 1 < x ^ 2 := by nlinarith [hx.2]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx2)]
  · rintro ⟨γ₁, γ₂, _, hc₂, _, hγ₂0, _, hγ₂1, hmem₁, heq⟩
    have h1_mem : (1 : ℝ) ∈ Icc (γ₂ 1) (γ₂ 0) := by rw [hγ₂1, hγ₂0]; norm_num
    obtain ⟨s₀, hs₀_icc, hs₀_eq⟩ := intermediate_value_Icc' zero_le_one hc₂ h1_mem
    have hs₀_ne0 : s₀ ≠ 0 := by rintro rfl; linarith [hγ₂0, hs₀_eq]
    have hs₀_ne1 : s₀ ≠ 1 := by rintro rfl; linarith [hγ₂1, hs₀_eq]
    have hs₀_ioo : s₀ ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne hs₀_icc.1 hs₀_ne0.symm, lt_of_le_of_ne hs₀_icc.2 hs₀_ne1⟩
    have hγ₁_ioo := hmem₁ s₀ hs₀_ioo
    have heq_s₀ := heq s₀ hs₀_icc
    rw [hs₀_eq] at heq_s₀
    simp only [quarticTwoPeakProfile_apply] at heq_s₀
    have hsq : ((γ₁ s₀) ^ 2 - 1) ^ 2 = 0 := by linarith
    have hγ₁_sq : (γ₁ s₀) ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    nlinarith [hγ₁_ioo.1, hγ₁_ioo.2]

/-- Concrete intended-domain non-vacuity witness at `p = 3`, `lam = 6`, `ε = 1 / 4`: for
sufficiently large `R > 0`, `rescaledTimeMap 3 6 R` admits continuous equal-altitude
mountain-climbing paths on `[θ_m, θ_bar]` with `0 < φ_m < φ_M`. -/
theorem exists_rescaledTimeProfile_witness :
    ∃ R > 0,
      0 < rescaledTimeMinVal 3 6 R (1 / 4) ∧
      rescaledTimeMinVal 3 6 R (1 / 4) < rescaledTimeMax 3 6 R ∧
      ∃ γ₁ γ₂ : ℝ → ℝ,
        ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
        (∀ s ∈ Ioo 0 1, γ₁ s < γ₂ s) ∧
        (∀ s ∈ Icc 0 1, rescaledTimeMap 3 6 R (γ₁ s) = rescaledTimeMap 3 6 R (γ₂ s)) := by
  have hε : (1 / 4 : ℝ) ∈ Ioo 0 (Real.pi / 4) :=
    ⟨by norm_num, by linarith [Real.two_le_pi]⟩
  obtain ⟨RStar, hRStar_pos, hth⟩ :=
    exists_threshold_mountain_climbing_rescaledTimeMap (p := 3) (lam := 6)
      (by norm_num) (by norm_num) hε
  obtain ⟨_, _, _, _, _, hφm_pos, hφm_lt_M, _, γ₁, γ₂, hc₁, hc₂, _, _, _, _, hmem, heq⟩ :=
    hth (RStar + 1) (lt_add_one RStar)
  exact ⟨RStar + 1, by linarith, hφm_pos, hφm_lt_M, γ₁, γ₂, hc₁, hc₂,
    fun s hs ↦ (hmem s hs).1.2.trans_lt (hmem s hs).2.1, heq⟩

end Papers.arxiv_2505_00431

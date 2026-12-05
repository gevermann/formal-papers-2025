module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.QuasistaticEnergyRate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# External Power and Crack-Face Dissipation

Middle part of Section 3 of arXiv:2512.04479 (v2) under standard Lean axioms: specialization of
the subinterval energy rate to `IsMeasureEquilibrium` states (`\eqref{ud3}`), external power `P(t)`
from inverse boundary work rate (`\eqref{p0}`–`\eqref{p1}`, `\eqref{ras}`) and compatibility with
Section 2.2 `externalWorkForward`, material crack velocity `V` (`\eqref{Vdef}`), and the
crack-face dissipation identity `D = -ε^2 ⟦H''⟧ V = ⟦dμ/dy⟧ V` (`\eqref{diss}`–`\eqref{ear}`).

## Main declarations

* `Papers.arxiv_2512_04479.invDefVal_eq_of_Icc_subset_brokenSet`,
  `Papers.arxiv_2512_04479.deriv_subintervalInvEnergy_of_isMeasureEquilibrium`.
* `Papers.arxiv_2512_04479.invBoundaryWorkRate`,
  `Papers.arxiv_2512_04479.externalPower`,
  `Papers.arxiv_2512_04479.invBoundaryWorkRate_eq_externalPower_of_strainRate`,
  `Papers.arxiv_2512_04479.externalPower_eq_invBoundaryWorkRate`,
  `Papers.arxiv_2512_04479.externalPower_eq_externalWorkForward`.
* `Papers.arxiv_2512_04479.materialVelocity`,
  `Papers.arxiv_2512_04479.hasDerivAt_crackPosition`,
  `Papers.arxiv_2512_04479.dissipationRate`,
  `Papers.arxiv_2512_04479.jumpAt_iteratedDeriv_three_mul_strain_eq_zero`,
  `Papers.arxiv_2512_04479.dissipationRate_eq_neg_jump_curv_mul_velocity`,
  `Papers.arxiv_2512_04479.dissipationRate_eq_jump_measureDensity_mul_materialVelocity`.

## Source correspondence

* `1D_Dissipation.tex` (Section 3, lines 408–509):
  * Measure-equilibrium subinterval rate `\eqref{ud3}`:
    `deriv_subintervalInvEnergy_of_isMeasureEquilibrium`.
  * External power `\eqref{p0}`–`\eqref{p1}`, `\eqref{ras}`: `invBoundaryWorkRate`,
    `externalPower`, `invBoundaryWorkRate_eq_externalPower_of_strainRate`,
    `externalPower_eq_invBoundaryWorkRate`, `externalPower_eq_externalWorkForward`.
  * Material velocity & entropic admissibility `\eqref{Vdef}`–`\eqref{ear}`: `materialVelocity`,
    `hasDerivAt_crackPosition`, `dissipationRate`,
    `jumpAt_iteratedDeriv_three_mul_strain_eq_zero`,
    `dissipationRate_eq_neg_jump_curv_mul_velocity`,
    `dissipationRate_eq_jump_measureDensity_mul_materialVelocity`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 1. Measure-Equilibrium Subinterval Energy Rate, External Power, and Dissipation -/

section QuasistaticDissipation

/-- On any closed subinterval `[a, b] ⊆ brokenSet hlam h`, `invDefVal hlam h` is constant. -/
theorem invDefVal_eq_of_Icc_subset_brokenSet {lam : ℝ} (hlam : 0 < lam) {h : BarH2 lam}
    {a b : ℝ} (hab : a ≤ b) (hB : Icc a b ⊆ brokenSet hlam h) :
    invDefVal hlam h b = invDefVal hlam h a := by
  have hftc := integral_invDefStrain_eq_sub hlam h
    ((mem_brokenSet_iff hlam h a).1 (hB (left_mem_Icc.2 hab))).1
    ((mem_brokenSet_iff hlam h b).1 (hB (right_mem_Icc.2 hab))).1
  rw [intervalIntegral.integral_congr fun ξ hξ ↦
    ((mem_brokenSet_iff hlam h ξ).1 (hB (uIcc_of_le hab ▸ hξ))).2,
    intervalIntegral.integral_zero] at hftc
  linarith

private lemma measureEquilibrium_right_broken_facts {ε lam₀ : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam₀ : 0 < lam₀)
    {h₀ : BarH2 lam₀} {μ₀ : Measure ℝ} (hm₀ : IsMeasureEquilibrium ε W_star hlam₀ h₀ μ₀)
    {d₁ yc d₂ a b : ℝ} (hord : d₁ < yc ∧ yc < d₂) (hsub₀ : Icc d₁ d₂ ⊆ Ioo 0 lam₀)
    (hG₀ : a < d₁ ∧ Ioo a yc ⊆ goodSet hlam₀ h₀)
    (hB₀ : d₂ < b ∧ Ico yc b ⊆ brokenSet hlam₀ h₀) :
    let u := invDefVal hlam₀ h₀
    (∀ y ∈ Ioo d₁ yc, ContDiffAt ℝ 4 u y) ∧
    (∀ y ∈ Ioo yc d₂, ContDiffAt ℝ 4 u y) ∧
    iteratedDeriv 2 u yc = 0 ∧
    (∃ H''L H''R,
      Tendsto (iteratedDeriv 3 u) (𝓝[<] yc) (𝓝 H''L) ∧
      Tendsto (iteratedDeriv 3 u) (𝓝[>] yc) (𝓝 H''R)) ∧
    (∀ y ∈ Ioo d₁ yc,
      deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 u z - invStress W_star (deriv u z)) y = 0) ∧
    (∀ y ∈ Ioo yc d₂,
      deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 u z - invStress W_star (deriv u z)) y = 0) ∧
    invCauchyStress ε W_star (deriv u d₁) (iteratedDeriv 2 u d₁) (iteratedDeriv 3 u d₁) =
      W_star 0 ∧
    invCauchyStress ε W_star (deriv u d₂) (iteratedDeriv 2 u d₂) (iteratedDeriv 3 u d₂) =
      W_star 0 := by
  dsimp only
  obtain ⟨ha_lt, haG⟩ := hG₀; obtain ⟨hb_gt, hbB⟩ := hB₀
  have hd₁_pos : 0 < d₁ := (hsub₀ (left_mem_Icc.2 (hord.1.trans hord.2).le)).1
  have hd₂_lt : d₂ < lam₀ := (hsub₀ (right_mem_Icc.2 (hord.1.trans hord.2).le)).2
  have hb_le_lam : b ≤ lam₀ := by
    by_contra hgt; push Not at hgt
    let w := (lam₀ + min b (lam₀ + 1)) / 2
    have := lt_min hgt (by linarith : lam₀ < lam₀ + 1); have := min_le_left b (lam₀ + 1)
    have hw_le := ((mem_brokenSet_iff hlam₀ h₀ w).1
      (hbB ⟨by dsimp [w]; linarith [hord.2, hd₂_lt], by dsimp [w]; linarith⟩)).1.2
    dsimp [w] at hw_le; linarith
  have hyc_B : yc ∈ brokenSet hlam₀ h₀ := hbB ⟨le_rfl, hord.2.trans hb_gt⟩
  have hyc_cf : yc ∈ crackFaces hlam₀ h₀ := by
    rw [crackFaces_eq_brokenSet_inter_closure_goodSet]
    refine ⟨hyc_B, mem_closure_iff_nhds.2 fun U hU ↦ ?_⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 isOpen_interior yc (mem_interior_iff_mem_nhds.2 hU)
    let z := yc - min (r / 2) ((yc - a) / 2)
    have hmin_pos : 0 < min (r / 2) ((yc - a) / 2) := lt_min (half_pos hr) (by linarith [hord.1])
    refine ⟨z, interior_subset (hrU ?_), haG ⟨?_, by dsimp [z]; linarith⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left (r / 2) ((yc - a) / 2); dsimp [z]; constructor <;> linarith
    · have := min_le_right (r / 2) ((yc - a) / 2); dsimp [z]; linarith [hord.1]
  have hc4_G := contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam₀ hm₀ haG
    isOpen_Ioo isPreconnected_Ioo
  have hsubB : Ioo yc b ⊆ brokenSet hlam₀ h₀ := Ioo_subset_Ico_self.trans hbB
  have hα_pos : 0 < min (yc - a) (b - yc) := lt_min (by linarith [hord.1]) (by linarith [hord.2])
  have hα1 := min_le_left (yc - a) (b - yc)
  have hα2 := min_le_right (yc - a) (b - yc)
  have hlim := tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken hε hWs hlam₀ hm₀
    hyc_cf hα_pos (fun z hz ↦ hbB ⟨hz.1, hz.2.trans_le (by linarith)⟩)
    (fun z hz ↦ haG ⟨lt_of_le_of_lt (by linarith) hz.1, hz.2⟩)
  refine ⟨fun y hy ↦ (hc4_G y ⟨ha_lt.trans hy.1, hy.2⟩).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨ha_lt.trans hy.1, hy.2⟩),
    fun y hy ↦ contDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hy.1, hy.2.trans hb_gt⟩] with z hz
      rcases le_total y z with hyz | hzy
      · exact invDefVal_eq_of_Icc_subset_brokenSet hlam₀ hyz fun w hw ↦
          hsubB ⟨hy.1.trans_le hw.1, hw.2.trans_lt hz.2⟩
      · exact (invDefVal_eq_of_Icc_subset_brokenSet hlam₀ hzy fun w hw ↦
          hsubB ⟨hz.1.trans_le hw.1, hw.2.trans_lt (hy.2.trans hb_gt)⟩).symm),
    by rw [iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam₀ h₀ (hsub₀ ⟨hord.1.le, hord.2.le⟩)]
       exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam₀
         hm₀.isEquilibrium hyc_B,
    ⟨_, _, hlim.2.1, hlim.1⟩, fun y hy ↦ ?_, fun y hy ↦ ?_,
    invCauchyStress_eq_on_goodSet_of_broken_endpoint hε hWs hlam₀ hm₀
      (ha_lt.trans hord.1) haG (Or.inr hyc_B) ⟨ha_lt, hord.1⟩,
    invCauchyStress_eq_on_brokenSet ε W_star hlam₀ hsubB ⟨hord.2, hb_gt⟩⟩
  · have hev : (fun z ↦ ε ^ 2 * iteratedDeriv 3 (invDefVal hlam₀ h₀) z -
        invStress W_star (deriv (invDefVal hlam₀ h₀) z)) =ᶠ[𝓝 y]
        fun _ ↦ -duBoisReymondConst W_star hlam₀ h₀ μ₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show y ∈ Ioo (max 0 a) yc from ⟨max_lt (hd₁_pos.trans hy.1) (ha_lt.trans hy.1), hy.2⟩)]
        with z hz
      have hid := iteratedDeriv_three_eq_on_goodSet hε hWs hlam₀ hm₀ haG isOpen_Ioo
        isPreconnected_Ioo ⟨(le_max_right 0 a).trans_lt hz.1, hz.2⟩
      rw [(hasDerivAt_invDefVal hlam₀ h₀ ⟨(le_max_left 0 a).trans_lt hz.1,
        hz.2.trans (hord.2.trans hd₂_lt)⟩).deriv]; linarith
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun z ↦ ε ^ 2 * iteratedDeriv 3 (invDefVal hlam₀ h₀) z -
        invStress W_star (deriv (invDefVal hlam₀ h₀) z)) =ᶠ[𝓝 y]
        fun _ ↦ -invStress W_star 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hy.1, hy.2.trans hb_gt⟩] with z hz
      have hzIoo : z ∈ Ioo 0 lam₀ := ⟨(hd₁_pos.trans hord.1).trans hz.1, hz.2.trans_le hb_le_lam⟩
      rw [iteratedDeriv_three_eq_zero_of_subset_brokenSet hlam₀ hsubB hz,
        (hasDerivAt_invDefVal hlam₀ h₀ hzIoo).deriv,
        ((mem_brokenSet_iff hlam₀ h₀ z).1 (hsubB hz)).2]; ring
    rw [hev.deriv_eq, deriv_const]

/-- Specialization of `deriv_subintervalInvEnergy` to a `IsMeasureEquilibrium` state at `t₀` on a
right-broken subinterval `(Δ₁(t₀), y_c(t₀)) ⊆ goodSet`, `[y_c(t₀), Δ₂(t₀)] ⊆ brokenSet`
(Figure `\ref{quasi}`). Here `σ = W_star 0` automatically on both sides of `y_c(t₀)`. -/
theorem deriv_subintervalInvEnergy_of_isMeasureEquilibrium {ε lam₀ : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam₀ : 0 < lam₀)
    {h₀ : BarH2 lam₀} {μ₀ : Measure ℝ} (hm₀ : IsMeasureEquilibrium ε W_star hlam₀ h₀ μ₀)
    {t₀ x₁ x₂ : ℝ} {I : Set ℝ} (hI_open : IsOpen I) (ht₀ : t₀ ∈ I)
    {Δ₁ y_c Δ₂ : ℝ → ℝ}
    (hΔ₁ : ContDiffOn ℝ 1 Δ₁ I) (hyc : ContDiffOn ℝ 1 y_c I) (hΔ₂ : ContDiffOn ℝ 1 Δ₂ I)
    (hord : ∀ t ∈ I, Δ₁ t < y_c t ∧ y_c t < Δ₂ t)
    {h : ℝ → ℝ → ℝ} (hh₀ : h t₀ = invDefVal hlam₀ h₀)
    (hsub₀ : Icc (Δ₁ t₀) (Δ₂ t₀) ⊆ Ioo 0 lam₀)
    (hG₀ : ∃ a < Δ₁ t₀, Ioo a (y_c t₀) ⊆ goodSet hlam₀ h₀)
    (hB₀ : ∃ b > Δ₂ t₀, Ico (y_c t₀) b ⊆ brokenSet hlam₀ h₀)
    (hh_c2 : ∀ t ∈ I, ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), ContDiffAt ℝ 2 (h t) y)
    (hL_c3 : ∀ t ∈ I, ∀ y ∈ Ico (Δ₁ t) (y_c t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hR_c3 : ∀ t ∈ I, ∀ y ∈ Ioc (y_c t) (Δ₂ t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hv_cont : ContinuousOn (timeVelocity h t₀) (Icc (Δ₁ t₀) (Δ₂ t₀)))
    (hv'_lim : ∃ v'L v'R,
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[<] (y_c t₀)) (𝓝 v'L) ∧
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[>] (y_c t₀)) (𝓝 v'R))
    (hmat₁ : ∀ᶠ t in 𝓝 t₀, h t (Δ₁ t) = x₁) (hmat₂ : ∀ᶠ t in 𝓝 t₀, h t (Δ₂ t) = x₂)
    (hbdd : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ I ∧ ∃ M : ℝ,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), y ≠ y_c t →
        |deriv (h t) y| ≤ M ∧ |iteratedDeriv 2 (h t) y| ≤ M ∧
        |iteratedDeriv 3 (h t) y| ≤ M ∧ |deriv (timeVelocity h t) y| ≤ M ∧
        |iteratedDeriv 2 (timeVelocity h t) y| ≤ M) :
    let H' := iteratedDeriv 2 (h t₀)
    let H'' := iteratedDeriv 3 (h t₀)
    let v := timeVelocity h t₀
    let v' := deriv v
    deriv (fun t ↦ subintervalInvEnergy ε W_star (Δ₁ t) (Δ₂ t) (h t)) t₀ =
      ε ^ 2 * jumpAt H'' (y_c t₀) * v (y_c t₀) + W_star 0 * (deriv Δ₂ t₀ - deriv Δ₁ t₀) +
        ε ^ 2 * H' (Δ₂ t₀) * (v' (Δ₂ t₀) + H' (Δ₂ t₀) * deriv Δ₂ t₀) -
        ε ^ 2 * H' (Δ₁ t₀) * (v' (Δ₁ t₀) + H' (Δ₁ t₀) * deriv Δ₁ t₀) := by
  dsimp only
  obtain ⟨a, ha_lt, haG⟩ := hG₀; obtain ⟨b, hb_gt, hbB⟩ := hB₀
  obtain ⟨hL4, hR4, hc2, hlim, hEL1, hEL2, hσ1, hσ2⟩ :=
    measureEquilibrium_right_broken_facts hε hWs hlam₀ hm₀ (hord t₀ ht₀) hsub₀
      ⟨ha_lt, haG⟩ ⟨hb_gt, hbB⟩
  exact deriv_subintervalInvEnergy hWs hI_open ht₀ hΔ₁ hyc hΔ₂ hord hh_c2 hL_c3 hR_c3
    (hh₀ ▸ hL4) (hh₀ ▸ hR4) (hh₀ ▸ hc2) hv_cont hv'_lim (hh₀ ▸ hlim)
    (hh₀ ▸ hEL1) (hh₀ ▸ hEL2) hmat₁ hmat₂ (hh₀ ▸ hσ1) (hh₀ ▸ hσ2) hbdd

/-- Inverse-variable boundary work rate on `[Δ₁, Δ₂]` from Section 2.2 (`ExternalWork.lean`)
with endpoint displacement rates `Δ̇₁, Δ̇₂` and stretch rates `υ₁, υ₂` (`\eqref{p0}`). -/
def invBoundaryWorkRate (ε : ℝ) (H₁ H'₁ H₂ H'₂ σ Δdot₁ Δdot₂ υ₁ υ₂ : ℝ) : ℝ :=
  -ε ^ 2 * H'₂ * H₂ ^ 2 * υ₂ + ε ^ 2 * H'₁ * H₁ ^ 2 * υ₁ + σ * (Δdot₂ - Δdot₁)

theorem invBoundaryWorkRate_def (ε : ℝ) (H₁ H'₁ H₂ H'₂ σ Δdot₁ Δdot₂ υ₁ υ₂ : ℝ) :
    invBoundaryWorkRate ε H₁ H'₁ H₂ H'₂ σ Δdot₁ Δdot₂ υ₁ υ₂ =
      -ε ^ 2 * H'₂ * H₂ ^ 2 * υ₂ + ε ^ 2 * H'₁ * H₁ ^ 2 * υ₁ + σ * (Δdot₂ - Δdot₁) := by rfl

/-- Quasistatic external power `P(t₀)` on `[Δ₁(t), Δ₂(t)]` (`\eqref{p1}` via `\eqref{dbc}`). -/
def externalPower (ε σ : ℝ) (h : ℝ → ℝ → ℝ) (Δ₁ Δ₂ : ℝ → ℝ) (t₀ : ℝ) : ℝ :=
  ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₂ t₀) *
      (deriv (timeVelocity h t₀) (Δ₂ t₀) + iteratedDeriv 2 (h t₀) (Δ₂ t₀) * deriv Δ₂ t₀) -
    ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₁ t₀) *
      (deriv (timeVelocity h t₀) (Δ₁ t₀) + iteratedDeriv 2 (h t₀) (Δ₁ t₀) * deriv Δ₁ t₀) +
    σ * (deriv Δ₂ t₀ - deriv Δ₁ t₀)

theorem externalPower_def (ε σ : ℝ) (h : ℝ → ℝ → ℝ) (Δ₁ Δ₂ : ℝ → ℝ) (t₀ : ℝ) :
    externalPower ε σ h Δ₁ Δ₂ t₀ =
      ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₂ t₀) *
          (deriv (timeVelocity h t₀) (Δ₂ t₀) + iteratedDeriv 2 (h t₀) (Δ₂ t₀) * deriv Δ₂ t₀) -
        ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₁ t₀) *
          (deriv (timeVelocity h t₀) (Δ₁ t₀) + iteratedDeriv 2 (h t₀) (Δ₁ t₀) * deriv Δ₁ t₀) +
        σ * (deriv Δ₂ t₀ - deriv Δ₁ t₀) := by rfl

/-- **External power from general strain rates (`\eqref{p0}`, `\eqref{ras}`, `\eqref{dbc}`,
`\eqref{p1}`)**: for any strain rates `υ₁, υ₂` and material velocity gradients `u'₁, u'₂` satisfying
`H(t₀, Δᵢ(t₀)) * υᵢ = u'ᵢ` and `v'(t₀, Δᵢ(t₀)) = -H'(t₀, Δᵢ(t₀)) * Δ̇ᵢ(t₀) - H(t₀, Δᵢ(t₀)) * u'ᵢ`
without dividing by `H`, `invBoundaryWorkRate` equals `externalPower`. -/
theorem invBoundaryWorkRate_eq_externalPower_of_strainRate (ε σ : ℝ) {h : ℝ → ℝ → ℝ}
    {Δ₁ Δ₂ : ℝ → ℝ} {t₀ υ₁ υ₂ u'₁ u'₂ : ℝ}
    (hHυ₁ : deriv (h t₀) (Δ₁ t₀) * υ₁ = u'₁)
    (hHυ₂ : deriv (h t₀) (Δ₂ t₀) * υ₂ = u'₂)
    (hdbc₁ : deriv (timeVelocity h t₀) (Δ₁ t₀) =
      -iteratedDeriv 2 (h t₀) (Δ₁ t₀) * deriv Δ₁ t₀ - deriv (h t₀) (Δ₁ t₀) * u'₁)
    (hdbc₂ : deriv (timeVelocity h t₀) (Δ₂ t₀) =
      -iteratedDeriv 2 (h t₀) (Δ₂ t₀) * deriv Δ₂ t₀ - deriv (h t₀) (Δ₂ t₀) * u'₂) :
    invBoundaryWorkRate ε
        (deriv (h t₀) (Δ₁ t₀)) (iteratedDeriv 2 (h t₀) (Δ₁ t₀))
        (deriv (h t₀) (Δ₂ t₀)) (iteratedDeriv 2 (h t₀) (Δ₂ t₀))
        σ (deriv Δ₁ t₀) (deriv Δ₂ t₀) υ₁ υ₂ =
      externalPower ε σ h Δ₁ Δ₂ t₀ := by
  rw [invBoundaryWorkRate_def, externalPower_def]
  have h1 : deriv (h t₀) (Δ₁ t₀) ^ 2 * υ₁ =
      -(deriv (timeVelocity h t₀) (Δ₁ t₀) + iteratedDeriv 2 (h t₀) (Δ₁ t₀) * deriv Δ₁ t₀) := by
    calc deriv (h t₀) (Δ₁ t₀) ^ 2 * υ₁
        = deriv (h t₀) (Δ₁ t₀) * (deriv (h t₀) (Δ₁ t₀) * υ₁) := by ring
      _ = deriv (h t₀) (Δ₁ t₀) * u'₁ := by rw [hHυ₁]
      _ = -(deriv (timeVelocity h t₀) (Δ₁ t₀) +
          iteratedDeriv 2 (h t₀) (Δ₁ t₀) * deriv Δ₁ t₀) := by linarith [hdbc₁]
  have h2 : deriv (h t₀) (Δ₂ t₀) ^ 2 * υ₂ =
      -(deriv (timeVelocity h t₀) (Δ₂ t₀) + iteratedDeriv 2 (h t₀) (Δ₂ t₀) * deriv Δ₂ t₀) := by
    calc deriv (h t₀) (Δ₂ t₀) ^ 2 * υ₂
        = deriv (h t₀) (Δ₂ t₀) * (deriv (h t₀) (Δ₂ t₀) * υ₂) := by ring
      _ = deriv (h t₀) (Δ₂ t₀) * u'₂ := by rw [hHυ₂]
      _ = -(deriv (timeVelocity h t₀) (Δ₂ t₀) +
          iteratedDeriv 2 (h t₀) (Δ₂ t₀) * deriv Δ₂ t₀) := by linarith [hdbc₂]
  calc -ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₂ t₀) * deriv (h t₀) (Δ₂ t₀) ^ 2 * υ₂ +
        ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₁ t₀) * deriv (h t₀) (Δ₁ t₀) ^ 2 * υ₁ +
        σ * (deriv Δ₂ t₀ - deriv Δ₁ t₀)
      = -ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₂ t₀) * (deriv (h t₀) (Δ₂ t₀) ^ 2 * υ₂) +
          ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₁ t₀) * (deriv (h t₀) (Δ₁ t₀) ^ 2 * υ₁) +
          σ * (deriv Δ₂ t₀ - deriv Δ₁ t₀) := by ring
    _ = ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₂ t₀) *
          (deriv (timeVelocity h t₀) (Δ₂ t₀) + iteratedDeriv 2 (h t₀) (Δ₂ t₀) * deriv Δ₂ t₀) -
        ε ^ 2 * iteratedDeriv 2 (h t₀) (Δ₁ t₀) *
          (deriv (timeVelocity h t₀) (Δ₁ t₀) + iteratedDeriv 2 (h t₀) (Δ₁ t₀) * deriv Δ₁ t₀) +
        σ * (deriv Δ₂ t₀ - deriv Δ₁ t₀) := by rw [h1, h2]; ring

/-- **External power from boundary work rate (`\eqref{p0}`–`\eqref{p1}`, `\eqref{ras}`)**:
substituting `υ_i = d/dt (1 / H(t, Δ_i(t)))` at unbroken endpoints (`H ≠ 0`) yields
`externalPower` identically. -/
theorem externalPower_eq_invBoundaryWorkRate (ε σ : ℝ) {h : ℝ → ℝ → ℝ} {Δ₁ Δ₂ : ℝ → ℝ} {t₀ : ℝ}
    (hh₁ : ContDiffAt ℝ 2 (Function.uncurry h) (t₀, Δ₁ t₀))
    (hh₂ : ContDiffAt ℝ 2 (Function.uncurry h) (t₀, Δ₂ t₀))
    (hΔ₁ : HasDerivAt Δ₁ (deriv Δ₁ t₀) t₀) (hΔ₂ : HasDerivAt Δ₂ (deriv Δ₂ t₀) t₀)
    (h₁ : deriv (h t₀) (Δ₁ t₀) ≠ 0) (h₂ : deriv (h t₀) (Δ₂ t₀) ≠ 0) :
    invBoundaryWorkRate ε
        (deriv (h t₀) (Δ₁ t₀)) (iteratedDeriv 2 (h t₀) (Δ₁ t₀))
        (deriv (h t₀) (Δ₂ t₀)) (iteratedDeriv 2 (h t₀) (Δ₂ t₀))
        σ (deriv Δ₁ t₀) (deriv Δ₂ t₀)
        (deriv (fun t ↦ 1 / deriv (h t) (Δ₁ t)) t₀)
        (deriv (fun t ↦ 1 / deriv (h t) (Δ₂ t)) t₀) =
      externalPower ε σ h Δ₁ Δ₂ t₀ := by
  have hterm : ∀ {Δ : ℝ → ℝ} (hh : ContDiffAt ℝ 2 (Function.uncurry h) (t₀, Δ t₀))
      (hΔ : HasDerivAt Δ (deriv Δ t₀) t₀) (hne : deriv (h t₀) (Δ t₀) ≠ 0),
      deriv (timeVelocity h t₀) (Δ t₀) =
        -iteratedDeriv 2 (h t₀) (Δ t₀) * deriv Δ t₀ -
          deriv (h t₀) (Δ t₀) * (deriv (h t₀) (Δ t₀) *
            deriv (fun t ↦ 1 / deriv (h t) (Δ t)) t₀) := fun {Δ} hh hΔ hne ↦ by
    rw [(hasDerivAt_one_div_strain_along hh hΔ hne).deriv]
    field_simp [hne]; ring
  exact invBoundaryWorkRate_eq_externalPower_of_strainRate ε σ rfl rfl
    (hterm hh₁ hΔ₁ h₁) (hterm hh₂ hΔ₂ h₂)

/-- Compatibility with `externalWorkForward` from Section 2.2 (`ExternalWork.lean`) when `f` and
`h t₀` are smooth inverses on `[0, 1]` and `[0, lam]` with interior endpoints `Δ_i(t₀) = f x_i`. -/
theorem externalPower_eq_externalWorkForward (ε : ℝ) {W W_star : ℝ → ℝ}
    (hWs : IsSmoothInversePotential W W_star) (hW : DifferentiableOn ℝ W (Ioi 0))
    {lam σ t₀ x₁ x₂ : ℝ} {f : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {Δ₁ Δ₂ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn (h t₀) f (Icc 0 1) (Icc 0 lam))
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hΔ₁_eq : Δ₁ t₀ = f x₁) (hΔ₂_eq : Δ₂ t₀ = f x₂)
    (hh₁ : ContDiffAt ℝ 2 (Function.uncurry h) (t₀, Δ₁ t₀))
    (hh₂ : ContDiffAt ℝ 2 (Function.uncurry h) (t₀, Δ₂ t₀))
    (hΔ₁ : HasDerivAt Δ₁ (deriv Δ₁ t₀) t₀) (hΔ₂ : HasDerivAt Δ₂ (deriv Δ₂ t₀) t₀)
    (hσ₁ : invCauchyStress ε W_star (derivWithin (h t₀) (Icc 0 lam) (f x₁))
      (iteratedDerivWithin 2 (h t₀) (Icc 0 lam) (f x₁))
      (iteratedDerivWithin 3 (h t₀) (Icc 0 lam) (f x₁)) = σ)
    (hσ₂ : invCauchyStress ε W_star (derivWithin (h t₀) (Icc 0 lam) (f x₂))
      (iteratedDerivWithin 2 (h t₀) (Icc 0 lam) (f x₂))
      (iteratedDerivWithin 3 (h t₀) (Icc 0 lam) (f x₂)) = σ) :
    externalWorkForward ε W f x₁ x₂ (deriv Δ₁ t₀) (deriv Δ₂ t₀)
        (deriv (fun t ↦ 1 / deriv (h t) (Δ₁ t)) t₀)
        (deriv (fun t ↦ 1 / deriv (h t) (Δ₂ t)) t₀) =
      externalPower ε σ h Δ₁ Δ₂ t₀ := by
  have hmono : StrictMonoOn f (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hf' x (Ioo_subset_Icc_self hx)
  have hlam : 0 < lam := by
    simpa [hf0, hf1] using
      hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hh_c2 : ContDiffOn ℝ 2 (h t₀) (Icc 0 lam) :=
    contDiffOn_inv_Icc (n := 1) (hf.of_le (by norm_num)) hf0 hf1 hf' hinv
  have hpt : ∀ {x : ℝ} {Δ : ℝ → ℝ}, x ∈ Ioo 0 1 → Δ t₀ = f x →
      derivWithin (h t₀) (Icc 0 lam) (f x) = deriv (h t₀) (Δ t₀) ∧
      iteratedDerivWithin 2 (h t₀) (Icc 0 lam) (f x) = iteratedDeriv 2 (h t₀) (Δ t₀) ∧
      0 < deriv (h t₀) (Δ t₀) := by
    intro x Δ hx hΔeq
    have hy : f x ∈ Ioo 0 lam :=
      ⟨by simpa [hf0] using hmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hx) hx.1,
        by simpa [hf1] using hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2⟩
    refine ⟨by rw [hΔeq, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)], ?_, ?_⟩
    · rw [hΔeq]
      exact iteratedDerivWithin_eq_iteratedDeriv (𝕜 := ℝ) (uniqueDiffOn_Icc hlam)
        ((hh_c2 (f x) (Ioo_subset_Icc_self hy)).contDiffAt (Icc_mem_nhds hy.1 hy.2))
        (Ioo_subset_Icc_self hy)
    · rw [hΔeq, deriv_inv_Ioo (hf.of_le (by norm_num)) hf0 hf1 hf' hinv hy,
        hinv.left (Ioo_subset_Icc_self hx), ← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact one_div_pos.2 (hf' x (Ioo_subset_Icc_self hx))
  obtain ⟨hd1_1, hd2_1, hH₁_pos⟩ := hpt (Δ := Δ₁) hx₁ hΔ₁_eq
  obtain ⟨hd1_2, hd2_2, hH₂_pos⟩ := hpt (Δ := Δ₂) hx₂ hΔ₂_eq
  rw [externalWorkForward_eq_inverse_of_const_stress ε hWs hW hf hf0 hf1 hf' hinv
    (Ioo_subset_Icc_self hx₁) (Ioo_subset_Icc_self hx₂) hσ₁ hσ₂, hd1_1, hd1_2, hd2_1, hd2_2,
    ← externalPower_eq_invBoundaryWorkRate ε σ hh₁ hh₂ hΔ₁ hΔ₂ hH₁_pos.ne' hH₂_pos.ne',
    invBoundaryWorkRate_def]

/-- Material velocity `V(t) = v(t, y_c(t)) + H(t, y_c(t)) * ẏ_c(t)` of a moving crack face `y_c(t)`
(`\eqref{Vdef}`). -/
def materialVelocity (h : ℝ → ℝ → ℝ) (y_c : ℝ → ℝ) (t : ℝ) : ℝ :=
  timeVelocity h t (y_c t) + deriv (h t) (y_c t) * deriv y_c t

theorem materialVelocity_def (h : ℝ → ℝ → ℝ) (y_c : ℝ → ℝ) (t : ℝ) :
    materialVelocity h y_c t = timeVelocity h t (y_c t) + deriv (h t) (y_c t) * deriv y_c t := by
  rfl

/-- Total time derivative of the crack material position `x_c(t) = h(t, y_c(t))` equals
`materialVelocity h y_c t` (`\eqref{Vdef}`). -/
theorem hasDerivAt_crackPosition {h : ℝ → ℝ → ℝ} {y_c : ℝ → ℝ} {t₀ : ℝ}
    (hh : ContDiffAt ℝ 1 (Function.uncurry h) (t₀, y_c t₀))
    (hyc : HasDerivAt y_c (deriv y_c t₀) t₀) :
    HasDerivAt (fun t ↦ h t (y_c t)) (materialVelocity h y_c t₀) t₀ := by
  have hd := hh.differentiableAt one_ne_zero
  refine (hd.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk hyc)).congr_deriv ?_
  have hv : timeVelocity h t₀ (y_c t₀) = fderiv ℝ (Function.uncurry h) (t₀, y_c t₀) (1, 0) := by
    rw [timeVelocity_def]
    exact (hd.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (y_c t₀))) :).deriv
  have hH : deriv (h t₀) (y_c t₀) = fderiv ℝ (Function.uncurry h) (t₀, y_c t₀) (0, 1) :=
    (hd.hasFDerivAt.comp_hasDerivAt (y_c t₀)
      ((hasDerivAt_const (y_c t₀) t₀).prodMk (hasDerivAt_id (y_c t₀))) :).deriv
  have hvec : ((1 : ℝ), deriv y_c t₀) = ((1 : ℝ), (0 : ℝ)) + deriv y_c t₀ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, smul_eq_mul, materialVelocity_def, hv, hH]; ring

/-- Entropy dissipation rate `D(t₀) = P(t₀) - d/dt U*_ε(t₀)` (`\eqref{diss}`). -/
def dissipationRate (ε : ℝ) (W_star : ℝ → ℝ) (σ : ℝ) (h : ℝ → ℝ → ℝ) (Δ₁ Δ₂ : ℝ → ℝ)
    (t₀ : ℝ) : ℝ :=
  externalPower ε σ h Δ₁ Δ₂ t₀ -
    deriv (fun t ↦ subintervalInvEnergy ε W_star (Δ₁ t) (Δ₂ t) (h t)) t₀

theorem dissipationRate_def (ε : ℝ) (W_star : ℝ → ℝ) (σ : ℝ) (h : ℝ → ℝ → ℝ) (Δ₁ Δ₂ : ℝ → ℝ)
    (t₀ : ℝ) :
    dissipationRate ε W_star σ h Δ₁ Δ₂ t₀ =
      externalPower ε σ h Δ₁ Δ₂ t₀ -
        deriv (fun t ↦ subintervalInvEnergy ε W_star (Δ₁ t) (Δ₂ t) (h t)) t₀ := by rfl

/-- At any crack face `y_c` where `H(y_c) = 0`, `H` is continuous, and `H''` has finite one-sided
limits, `⟦H'' * H⟧(y_c) = 0`. -/
theorem jumpAt_iteratedDeriv_three_mul_strain_eq_zero {h₀ : ℝ → ℝ} {y_c H''L H''R : ℝ}
    (hc : ContinuousAt (deriv h₀) y_c) (h0 : deriv h₀ y_c = 0)
    (hL : Tendsto (iteratedDeriv 3 h₀) (𝓝[<] y_c) (𝓝 H''L))
    (hR : Tendsto (iteratedDeriv 3 h₀) (𝓝[>] y_c) (𝓝 H''R)) :
    jumpAt (fun y ↦ iteratedDeriv 3 h₀ y * deriv h₀ y) y_c = 0 := by
  rw [jumpAt_eq_of_tendsto (by simpa [h0] using hR.mul (hc.tendsto.mono_left nhdsWithin_le_nhds))
    (by simpa [h0] using hL.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)), sub_self]

/-- **Crack-face dissipation identity (`\eqref{diss}`–`\eqref{dissIneq}`)**: cancelling all
boundary stress and hyperstress terms between `externalPower` and `deriv_subintervalInvEnergy`
gives `D(t₀) = -ε^2 * ⟦H''⟧(y_c) * v(t₀, y_c) = -ε^2 * ⟦H''⟧(y_c) * V(t₀)`. -/
theorem dissipationRate_eq_neg_jump_curv_mul_velocity {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) {t₀ x₁ x₂ σ : ℝ} {I : Set ℝ} (hI_open : IsOpen I) (ht₀ : t₀ ∈ I)
    {Δ₁ y_c Δ₂ : ℝ → ℝ}
    (hΔ₁ : ContDiffOn ℝ 1 Δ₁ I) (hyc : ContDiffOn ℝ 1 y_c I) (hΔ₂ : ContDiffOn ℝ 1 Δ₂ I)
    (hord : ∀ t ∈ I, Δ₁ t < y_c t ∧ y_c t < Δ₂ t)
    {h : ℝ → ℝ → ℝ}
    (hh_c2 : ∀ t ∈ I, ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), ContDiffAt ℝ 2 (h t) y)
    (hL_c3 : ∀ t ∈ I, ∀ y ∈ Ico (Δ₁ t) (y_c t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hR_c3 : ∀ t ∈ I, ∀ y ∈ Ioc (y_c t) (Δ₂ t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hL_c4 : ∀ y ∈ Ioo (Δ₁ t₀) (y_c t₀), ContDiffAt ℝ 4 (h t₀) y)
    (hR_c4 : ∀ y ∈ Ioo (y_c t₀) (Δ₂ t₀), ContDiffAt ℝ 4 (h t₀) y)
    (hyc_strain : deriv (h t₀) (y_c t₀) = 0)
    (hyc_curv : iteratedDeriv 2 (h t₀) (y_c t₀) = 0)
    (hv_cont : ContinuousOn (timeVelocity h t₀) (Icc (Δ₁ t₀) (Δ₂ t₀)))
    (hv'_lim : ∃ v'L v'R,
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[<] (y_c t₀)) (𝓝 v'L) ∧
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[>] (y_c t₀)) (𝓝 v'R))
    (hH''_lim : ∃ H''L H''R,
      Tendsto (iteratedDeriv 3 (h t₀)) (𝓝[<] (y_c t₀)) (𝓝 H''L) ∧
      Tendsto (iteratedDeriv 3 (h t₀)) (𝓝[>] (y_c t₀)) (𝓝 H''R))
    (hEL_L : ∀ y ∈ Ioo (Δ₁ t₀) (y_c t₀),
      deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z - invStress W_star (deriv (h t₀) z)) y = 0)
    (hEL_R : ∀ y ∈ Ioo (y_c t₀) (Δ₂ t₀),
      deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z - invStress W_star (deriv (h t₀) z)) y = 0)
    (hmat₁ : ∀ᶠ t in 𝓝 t₀, h t (Δ₁ t) = x₁) (hmat₂ : ∀ᶠ t in 𝓝 t₀, h t (Δ₂ t) = x₂)
    (hσ₁ : invCauchyStress ε W_star (deriv (h t₀) (Δ₁ t₀)) (iteratedDeriv 2 (h t₀) (Δ₁ t₀))
      (iteratedDeriv 3 (h t₀) (Δ₁ t₀)) = σ)
    (hσ₂ : invCauchyStress ε W_star (deriv (h t₀) (Δ₂ t₀)) (iteratedDeriv 2 (h t₀) (Δ₂ t₀))
      (iteratedDeriv 3 (h t₀) (Δ₂ t₀)) = σ)
    (hbdd : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ I ∧ ∃ M : ℝ,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), y ≠ y_c t →
        |deriv (h t) y| ≤ M ∧ |iteratedDeriv 2 (h t) y| ≤ M ∧
        |iteratedDeriv 3 (h t) y| ≤ M ∧ |deriv (timeVelocity h t) y| ≤ M ∧
        |iteratedDeriv 2 (timeVelocity h t) y| ≤ M) :
    dissipationRate ε W_star σ h Δ₁ Δ₂ t₀ =
        -ε ^ 2 * jumpAt (iteratedDeriv 3 (h t₀)) (y_c t₀) * timeVelocity h t₀ (y_c t₀) ∧
      dissipationRate ε W_star σ h Δ₁ Δ₂ t₀ =
        -ε ^ 2 * jumpAt (iteratedDeriv 3 (h t₀)) (y_c t₀) * materialVelocity h y_c t₀ := by
  have hd := deriv_subintervalInvEnergy hWs hI_open ht₀ hΔ₁ hyc hΔ₂ hord hh_c2 hL_c3 hR_c3
    hL_c4 hR_c4 hyc_curv hv_cont hv'_lim hH''_lim hEL_L hEL_R hmat₁ hmat₂ hσ₁ hσ₂ hbdd
  have h1 : dissipationRate ε W_star σ h Δ₁ Δ₂ t₀ =
      -ε ^ 2 * jumpAt (iteratedDeriv 3 (h t₀)) (y_c t₀) * timeVelocity h t₀ (y_c t₀) := by
    rw [dissipationRate_def, externalPower_def, hd]; ring
  exact ⟨h1, by rw [h1, materialVelocity_def, hyc_strain, zero_mul, add_zero]⟩

/-- **Entropic admissibility condition (`\eqref{ear}`)**: for a nondegenerate crack face `y_c(t₀)`
of a `IsMeasureEquilibrium` state, `-ε^2 * ⟦H''⟧(y_c) * V = ⟦measureDensity⟧(y_c) * V`, so
`0 ≤ D` iff `0 ≤ ⟦measureDensity⟧(y_c) * V`. -/
theorem dissipationRate_eq_jump_measureDensity_mul_materialVelocity {ε lam₀ : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam₀ : 0 < lam₀)
    {h₀ : BarH2 lam₀} {μ₀ : Measure ℝ} (hm₀ : IsMeasureEquilibrium ε W_star hlam₀ h₀ μ₀)
    (hnd : HasNondegenerateCracks hlam₀ h₀)
    {h : ℝ → ℝ → ℝ} {y_c : ℝ → ℝ} {t₀ : ℝ}
    (hh₀ : h t₀ = invDefVal hlam₀ h₀) (hyc : y_c t₀ ∈ crackFaces hlam₀ h₀) :
    -ε ^ 2 * jumpAt (iteratedDeriv 3 (h t₀)) (y_c t₀) * materialVelocity h y_c t₀ =
        jumpAt (measureDensity W_star hlam₀ h₀ μ₀) (y_c t₀) * materialVelocity h y_c t₀ ∧
      (0 ≤ -ε ^ 2 * jumpAt (iteratedDeriv 3 (h t₀)) (y_c t₀) * materialVelocity h y_c t₀ ↔
        0 ≤ jumpAt (measureDensity W_star hlam₀ h₀ μ₀) (y_c t₀) * materialVelocity h y_c t₀) := by
  have heq : -ε ^ 2 * jumpAt (iteratedDeriv 3 (h t₀)) (y_c t₀) =
      jumpAt (measureDensity W_star hlam₀ h₀ μ₀) (y_c t₀) := by
    rw [hh₀]
    linarith [jumpAt_iteratedDeriv_three_eq_neg_jumpAt_measureDensity hε hWs hlam₀ hm₀ hnd hyc]
  exact ⟨by rw [heq], by rw [heq]⟩

end QuasistaticDissipation

end Papers.arxiv_2512_04479

end

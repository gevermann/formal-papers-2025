module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2509_23227.ReducedEnergy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Diffusion ($m = 2$): Degenerate Bifurcation and Global Energy Minimizers

This module formalizes Section 5 for the quadratic diffusion exponent $m = 2$
and every dimension $d \ge 1$ under standard Lean axioms: explicit closed-form evaluations of
$\lambda_{\mathrm{uni}}$, $\kappa_1$, $H(\eta)$, and $F(\phi)$, the unique cap-supported
equilibrium branch $\rho_\kappa$ for $\kappa > \kappa_1$, the complete equilibrium classification
(Proposition 5.1), the degenerate bifurcation limit as $\kappa \searrow \kappa_1$ (Remark 5.2),
and the full classification of global energy minimizers on $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$
together with strict monotonicity of the energy gap $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$
(Theorem 5.1).

## Main declarations

* **Explicit $m = 2$ formulas & Remark 5.1**: `lambdaUni_two`, `kappa1_two`, `transitionF_two_eq`,
  `hasDerivAt_transitionF_two_general`, `deriv_transitionF_two_general_pos`,
  `strictMonoOn_transitionF_two`, `transitionF_two_pi`, `rmk_kappa1_m2`.
* **Cap-supported branch for $\kappa \ge \kappa_1$**: `quadCsPhi`, `quadCsS`, `quadCsLam`,
  `quadCsEquil`, `bijOn_transitionF_two`, `quadCsPhi_mem_Ioc`, `quadCsPhi_mem_Ioo`,
  `transitionF_quadCsPhi`, `eq_quadCsPhi_iff`, `quadCsPhi_kappa1`, `strictAntiOn_quadCsPhi`,
  `continuousOn_quadCsPhi`, `tendsto_quadCsPhi_nhdsGT_kappa1`, `tendsto_quadCsPhi_atTop`,
  `quadCsS_eq`.
* **Equilibrium classification (Proposition 5.1)**: `isEquilibrium_iff_quad_lt_kappa1`,
  `isProbDensity_quadFsProfile`, `centerOfMass_quadFsProfile`, `isEquilibrium_quadFsProfile`,
  `isEquilibrium_iff_quad_eq_kappa1`, `isEquilibrium_quadCsEquil`,
  `support_quadCsEquil_ssubset_univ`, `isEquilibrium_iff_quad_gt_kappa1`, `prop_bif_m2`.
* **Degenerate bifurcation limit (Remark 5.2)**: `tendsto_quadCsS_nhdsGT_kappa1`,
  `tendsto_quadCsLam_nhdsGT_kappa1`, `tendsto_quadCsEquil_uniform_nhdsGT_kappa1`,
  `quadFsProfile_critical_ne_uniformDensity`.
* **Global energy minimizers (Theorem 5.1)**: `freeEnergy_quadFsProfile_eq`,
  `freeEnergy_quadFsProfile_eq_uniform`, `strictAntiOn_csG1_mul_csG2_two`,
  `strictMonoOn_quad_energyDiff`, `freeEnergy_quadCsEquil_lt_uniform`,
  `isGlobalMinimizer_iff_quad_lt_kappa1`, `isGlobalMinimizer_iff_quad_eq_kappa1`,
  `isGlobalMinimizer_iff_quad_gt_kappa1`, `thm_gminimizers_m2`, `thm_gminimizers_m2_measure`.

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - `\label{eqn:lambda-m2}`, `\label{eqn:Fm2}`: `lambdaUni_two`, `kappa1_two`,
    `transitionF_two_eq`, `quadCsS_eq`.
  - `\label{rmk:kappa1-m2}`: `rmk_kappa1_m2`.
  - `\label{prop:bif-m2}`, `\label{eqn:rhok-cs-m2}`: `prop_bif_m2`.
  - `\label{rmk:bif-m2}`: `tendsto_quadCsS_nhdsGT_kappa1`, `tendsto_quadCsLam_nhdsGT_kappa1`,
    `tendsto_quadCsEquil_uniform_nhdsGT_kappa1`, `quadFsProfile_critical_ne_uniformDensity`.
  - `\label{thm:gminimizers-m2}`: `thm_gminimizers_m2`, `thm_gminimizers_m2_measure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

/-! ### Explicit $m = 2$ formulas and Remark 5.1 -/

/-- Explicit Euler-Lagrange multiplier $\lambda_{\mathrm{uni}} = \frac{2}{|\mathbb{S}^d|}$ for
$m = 2$. -/
theorem lambdaUni_two (d : ℕ) : lambdaUni d 2 = 2 / TauCeti.roundSphereVolume d := by
  rw [lambdaUni_def]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one]
  ring

/-- Explicit critical interaction strength $\kappa_1 = \frac{2(d + 1)}{|\mathbb{S}^d|}$ for
$m = 2$. -/
theorem kappa1_two (d : ℕ) : kappa1 d 2 = 2 * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d := by
  rw [kappa1_def]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- Explicit integral formula
$F(\phi) = \frac{w_d}{2}\int_0^\phi \sin^{d+1}\theta\,\mathrm{d}\theta$ for $m = 2$, $d \ge 1$,
and $\phi \in (0, \pi]$. -/
theorem transitionF_two_eq {d : ℕ} (hd : 1 ≤ d) {φ : ℝ} (hφ : φ ∈ Ioc 0 Real.pi) :
    transitionF d 2 φ =
      (Metric.unitBallVolume d / 2) * ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ (d + 1) := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [transitionF_def, csKernel1_eq_ibp hd one_lt_two hφ]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
    div_one, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
  field_simp [hd_ne]

/-- Exact derivative $F'(\phi) = \frac{w_d}{2}\sin^{d+1}\phi$ for $m = 2$, $d \ge 1$, and
$\phi \in (0, \pi)$. -/
theorem hasDerivAt_transitionF_two_general {d : ℕ} (hd : 1 ≤ d) {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (transitionF d 2) ((Metric.unitBallVolume d / 2) * Real.sin φ ^ (d + 1)) φ := by
  have hcont : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d + 1) := Real.continuous_sin.pow (d + 1)
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 φ) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hmul := hint.const_mul (Metric.unitBallVolume d / 2)
  have hloc : transitionF d 2 =ᶠ[𝓝 φ]
      fun x ↦ (Metric.unitBallVolume d / 2) * ∫ θ in (0 : ℝ)..x, Real.sin θ ^ (d + 1) := by
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with x hx
    exact transitionF_two_eq hd ⟨hx.1, hx.2.le⟩
  exact hmul.congr_of_eventuallyEq hloc

/-- Strict positivity of $F'(\phi)$ on $(0, \pi)$ for $m = 2$ and $d \ge 1$. -/
theorem deriv_transitionF_two_general_pos {d : ℕ} (hd : 1 ≤ d) {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < deriv (transitionF d 2) φ := by
  rw [(hasDerivAt_transitionF_two_general hd hφ).deriv]
  exact mul_pos (div_pos (Metric.unitBallVolume_pos d) two_pos)
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) (d + 1))

/-- Strict monotonicity of $F(\phi)$ on $(0, \pi]$ for $m = 2$ and $d \ge 1$. -/
theorem strictMonoOn_transitionF_two {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (transitionF d 2) (Ioc 0 Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 Real.pi)
    (continuousOn_transitionF hd one_lt_two) ?_
  rw [interior_Ioc]
  exact fun φ hφ ↦ deriv_transitionF_two_general_pos hd hφ

/-- Endpoint evaluation $F(\pi) = \kappa_1^{-1}$ for $m = 2$ and $d \ge 1$. -/
theorem transitionF_two_pi {d : ℕ} (hd : 1 ≤ d) :
    transitionF d 2 Real.pi = (kappa1 d 2)⁻¹ := by
  rw [transitionF_pi, transitionH_eq_inv_kappa1_of_two hd]

/-- Degeneracy of the full-support transition function for $m = 2$ and $d \ge 1$: $H(\eta)$ is
identically equal to $\kappa_1^{-1}$ and therefore $\kappa_2 = \kappa_1$. -/
theorem rmk_kappa1_m2 {d : ℕ} (hd : 1 ≤ d) :
    (∀ η : ℝ, transitionH d 2 η = (kappa1 d 2)⁻¹) ∧ kappa2 d 2 = kappa1 d 2 :=
  ⟨transitionH_eq_inv_kappa1_of_two hd, kappa2_eq_kappa1_of_two hd⟩

/-! ### Cap-supported equilibrium branch for $m = 2$ and $\kappa \ge \kappa_1$ -/

/-- Unique cap angle $\phi_\kappa \in (0, \pi]$ solving $F(\phi_\kappa) = \kappa^{-1}$ for
$m = 2$ and $\kappa \ge \kappa_1$. -/
def quadCsPhi (d : ℕ) (κ : ℝ) : ℝ :=
  Function.invFunOn (transitionF d 2) (Ioc 0 Real.pi) κ⁻¹

/-- Definitional unfolding of `quadCsPhi`. -/
theorem quadCsPhi_def (d : ℕ) (κ : ℝ) :
    quadCsPhi d κ = Function.invFunOn (transitionF d 2) (Ioc 0 Real.pi) κ⁻¹ := by rfl

/-- Center-of-mass norm $s_\kappa = s(\phi_\kappa)$ along the quadratic cap-supported branch. -/
def quadCsS (d : ℕ) (κ : ℝ) : ℝ :=
  csCenterRatio d 2 (quadCsPhi d κ)

/-- Definitional unfolding of `quadCsS`. -/
theorem quadCsS_def (d : ℕ) (κ : ℝ) :
    quadCsS d κ = csCenterRatio d 2 (quadCsPhi d κ) := by rfl

/-- Euler-Lagrange multiplier $\lambda_\kappa = -\kappa s_\kappa \cos\phi_\kappa$ along the
quadratic cap-supported branch. -/
def quadCsLam (d : ℕ) (κ : ℝ) : ℝ :=
  -κ * quadCsS d κ * Real.cos (quadCsPhi d κ)

/-- Definitional unfolding of `quadCsLam`. -/
theorem quadCsLam_def (d : ℕ) (κ : ℝ) :
    quadCsLam d κ = -κ * quadCsS d κ * Real.cos (quadCsPhi d κ) := by rfl

/-- Cap-supported equilibrium density $\rho_\kappa(\cdot; x_0)$ for $m = 2$ and
$\kappa \ge \kappa_1$. -/
def quadCsEquil (d : ℕ) (κ : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  csProfile d 2 κ (quadCsLam d κ) (quadCsS d κ) x₀

/-- Definitional unfolding of `quadCsEquil`. -/
theorem quadCsEquil_def (d : ℕ) (κ : ℝ) (x₀ : UnitSphere d) :
    quadCsEquil d κ x₀ = csProfile d 2 κ (quadCsLam d κ) (quadCsS d κ) x₀ := by rfl

/-- Pointwise evaluation of `quadCsEquil`. -/
@[simp]
theorem quadCsEquil_apply (d : ℕ) (κ : ℝ) (x₀ x : UnitSphere d) :
    quadCsEquil d κ x₀ x = csProfile d 2 κ (quadCsLam d κ) (quadCsS d κ) x₀ x := by rfl

/-- For $m = 2$ and $d \ge 1$, `transitionF d 2` maps $(0, \pi]$ bijectively onto
$(0, \kappa_1^{-1}]$. -/
theorem bijOn_transitionF_two {d : ℕ} (hd : 1 ≤ d) :
    BijOn (transitionF d 2) (Ioc 0 Real.pi) (Ioc 0 (kappa1 d 2)⁻¹) := by
  have hpi : Real.pi ∈ Ioc 0 Real.pi := ⟨Real.pi_pos, le_rfl⟩
  refine ⟨fun φ hφ ↦ ⟨transitionF_pos hd one_lt_two hφ, ?_⟩,
    (strictMonoOn_transitionF_two hd).injOn, fun y hy ↦ ?_⟩
  · rw [← transitionF_two_pi hd]
    exact (strictMonoOn_transitionF_two hd).monotoneOn hφ hpi hφ.2
  · rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · exact ⟨Real.pi, hpi, transitionF_two_pi hd⟩
    · obtain ⟨φ₀, hφ₀_mem, hφ₀_lt⟩ :=
        ((show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 Real.pi from Ioo_mem_nhdsGT Real.pi_pos).and
          ((tendsto_transitionF_nhdsGT_zero hd one_lt_two).eventually (Iio_mem_nhds hy.1))).exists
      have hmem : y ∈ Icc (transitionF d 2 φ₀) (transitionF d 2 Real.pi) := by
        rw [transitionF_two_pi hd]
        exact ⟨hφ₀_lt.le, hlt.le⟩
      obtain ⟨φ, hφ_Icc, hφ_eq⟩ := intermediate_value_Icc hφ₀_mem.2.le
        ((continuousOn_transitionF hd one_lt_two).mono
          fun _ hx ↦ ⟨hφ₀_mem.1.trans_le hx.1, hx.2⟩) hmem
      exact ⟨φ, ⟨hφ₀_mem.1.trans_le hφ_Icc.1, hφ_Icc.2⟩, hφ_eq⟩

private lemma inv_mem_Ioc_kappa1 {d : ℕ} {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    κ⁻¹ ∈ Ioc 0 (kappa1 d 2)⁻¹ := by
  have hk1 : 0 < kappa1 d 2 := kappa1_pos two_pos
  exact ⟨inv_pos.mpr (hk1.trans_le hκ), inv_anti₀ hk1 hκ⟩

/-- For $d \ge 1$ and $\kappa \ge \kappa_1$, `quadCsPhi d κ` lies in $(0, \pi]$. -/
theorem quadCsPhi_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    quadCsPhi d κ ∈ Ioc 0 Real.pi := by
  rw [quadCsPhi_def]
  exact Function.invFunOn_mem ((bijOn_transitionF_two hd).surjOn (inv_mem_Ioc_kappa1 hκ))

/-- Right-inverse identity $F(\phi_\kappa) = \kappa^{-1}$ for $d \ge 1$ and $\kappa \ge \kappa_1$.
-/
theorem transitionF_quadCsPhi {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    transitionF d 2 (quadCsPhi d κ) = κ⁻¹ := by
  rw [quadCsPhi_def]
  exact Function.invFunOn_eq ((bijOn_transitionF_two hd).surjOn (inv_mem_Ioc_kappa1 hκ))

/-- Uniqueness characterization of `quadCsPhi d κ` on $(0, \pi]$ for $\kappa \ge \kappa_1$. -/
theorem eq_quadCsPhi_iff {d : ℕ} (hd : 1 ≤ d) {κ φ : ℝ} (hκ : kappa1 d 2 ≤ κ)
    (hφ : φ ∈ Ioc 0 Real.pi) :
    φ = quadCsPhi d κ ↔ transitionF d 2 φ = κ⁻¹ := by
  refine ⟨fun h ↦ h ▸ transitionF_quadCsPhi hd hκ, fun h ↦ ?_⟩
  exact (bijOn_transitionF_two hd).injOn hφ (quadCsPhi_mem_Ioc hd hκ)
    (h.trans (transitionF_quadCsPhi hd hκ).symm)

/-- At $\kappa = \kappa_1$, the cap angle satisfies $\phi_{\kappa_1} = \pi$. -/
theorem quadCsPhi_kappa1 {d : ℕ} (hd : 1 ≤ d) : quadCsPhi d (kappa1 d 2) = Real.pi :=
  ((eq_quadCsPhi_iff hd le_rfl ⟨Real.pi_pos, le_rfl⟩).mpr (transitionF_two_pi hd)).symm

/-- For $d \ge 1$, the cap angle $\kappa \mapsto \phi_\kappa$ is strictly decreasing on
$[\kappa_1, \infty)$. -/
theorem strictAntiOn_quadCsPhi {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (quadCsPhi d) (Ici (kappa1 d 2)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  have hκ₁_pos : 0 < κ₁ := (kappa1_pos two_pos).trans_le hκ₁
  have hinv_lt : κ₂⁻¹ < κ₁⁻¹ := inv_strictAnti₀ hκ₁_pos hlt
  by_contra hnot
  have hmono := (strictMonoOn_transitionF_two hd).monotoneOn
    (quadCsPhi_mem_Ioc hd hκ₁) (quadCsPhi_mem_Ioc hd hκ₂) (le_of_not_gt hnot)
  rw [transitionF_quadCsPhi hd hκ₁, transitionF_quadCsPhi hd hκ₂] at hmono
  exact not_lt_of_ge hmono hinv_lt

/-- For $d \ge 1$ and $\kappa > \kappa_1$, `quadCsPhi d κ` lies strictly inside $(0, \pi)$. -/
theorem quadCsPhi_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 < κ) :
    quadCsPhi d κ ∈ Ioo 0 Real.pi :=
  ⟨(quadCsPhi_mem_Ioc hd hκ.le).1, by
    simpa only [quadCsPhi_kappa1 hd] using strictAntiOn_quadCsPhi hd le_rfl hκ.le hκ⟩

/-- Continuity of $\kappa \mapsto \phi_\kappa$ on $[\kappa_1, \infty)$ for $d \ge 1$. -/
theorem continuousOn_quadCsPhi {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (quadCsPhi d) (Ici (kappa1 d 2)) := by
  intro κ₀ hκ₀
  have hφ₀ := quadCsPhi_mem_Ioc hd hκ₀
  have hk1_pos : 0 < kappa1 d 2 := kappa1_pos two_pos
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      exact ha0.trans_lt (quadCsPhi_mem_Ioc hd hκ).1
    · have ha_mem : a ∈ Ioc 0 Real.pi := ⟨ha0, ha.le.trans hφ₀.2⟩
      have hFa := (bijOn_transitionF_two hd).mapsTo ha_mem
      have hκa_ge : kappa1 d 2 ≤ (transitionF d 2 a)⁻¹ := by
        simpa only [inv_inv] using inv_anti₀ hFa.1 hFa.2
      have hκa_gt : κ₀ < (transitionF d 2 a)⁻¹ := by
        have hltF : transitionF d 2 a < κ₀⁻¹ := by
          rw [← transitionF_quadCsPhi hd hκ₀]
          exact strictMonoOn_transitionF_two hd ha_mem hφ₀ ha
        simpa only [inv_inv] using inv_strictAnti₀ hFa.1 hltF
      have hφ_eq : quadCsPhi d (transitionF d 2 a)⁻¹ = a :=
        ((eq_quadCsPhi_iff hd hκa_ge ha_mem).mpr (inv_inv _).symm).symm
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hκa_gt), self_mem_nhdsWithin] with κ hκ₁ hκ₂
      simpa only [hφ_eq] using strictAntiOn_quadCsPhi hd hκ₂ hκa_ge hκ₁
  · rcases lt_or_ge Real.pi b with hbπ | hbπ
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      exact (quadCsPhi_mem_Ioc hd hκ).2.trans_lt hbπ
    · have hb_mem : b ∈ Ioc 0 Real.pi := ⟨hφ₀.1.trans hb, hbπ⟩
      have hFb := (bijOn_transitionF_two hd).mapsTo hb_mem
      have hκb_ge : kappa1 d 2 ≤ (transitionF d 2 b)⁻¹ := by
        simpa only [inv_inv] using inv_anti₀ hFb.1 hFb.2
      have hκb_lt : (transitionF d 2 b)⁻¹ < κ₀ := by
        have hltF : κ₀⁻¹ < transitionF d 2 b := by
          rw [← transitionF_quadCsPhi hd hκ₀]
          exact strictMonoOn_transitionF_two hd hφ₀ hb_mem hb
        simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (hk1_pos.trans_le hκ₀)) hltF
      have hφ_eq : quadCsPhi d (transitionF d 2 b)⁻¹ = b :=
        ((eq_quadCsPhi_iff hd hκb_ge hb_mem).mpr (inv_inv _).symm).symm
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hκb_lt), self_mem_nhdsWithin] with κ hκ₁ hκ₂
      simpa only [hφ_eq] using strictAntiOn_quadCsPhi hd hκb_ge hκ₂ hκ₁

/-- As $\kappa \searrow \kappa_1$, the cap angle $\phi_\kappa$ tends to $\pi$. -/
theorem tendsto_quadCsPhi_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (quadCsPhi d) (𝓝[>] kappa1 d 2) (𝓝 Real.pi) := by
  have hc := (continuousOn_quadCsPhi hd (kappa1 d 2) le_rfl).tendsto
  rw [quadCsPhi_kappa1 hd] at hc
  exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- As $\kappa \to +\infty$, the cap angle $\phi_\kappa$ converges to $0$. -/
theorem tendsto_quadCsPhi_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (quadCsPhi d) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ici_mem_atTop (kappa1 d 2)] with κ hκ
    exact ha.trans (quadCsPhi_mem_Ioc hd hκ).1
  · let φb : ℝ := min (b / 2) (Real.pi / 2)
    have hφb : φb ∈ Ioc 0 Real.pi :=
      ⟨lt_min (half_pos hb) (half_pos Real.pi_pos),
        (min_le_right _ _).trans (by linarith [Real.pi_pos])⟩
    have hFb := (bijOn_transitionF_two hd).mapsTo hφb
    have hκb_ge : kappa1 d 2 ≤ (transitionF d 2 φb)⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hFb.1 hFb.2
    have hφ_eq : quadCsPhi d (transitionF d 2 φb)⁻¹ = φb :=
      ((eq_quadCsPhi_iff hd hκb_ge hφb).mpr (inv_inv _).symm).symm
    filter_upwards [Ioi_mem_atTop (transitionF d 2 φb)⁻¹] with κ hκ
    have hlt := strictAntiOn_quadCsPhi hd hκb_ge (hκb_ge.trans (mem_Ioi.mp hκ).le) hκ
    rw [hφ_eq] at hlt
    exact hlt.trans_le ((min_le_left _ _).trans (by linarith))

/-- Explicit moment formula for $s_\kappa$ in terms of $\kappa$ and $\phi_\kappa$ for $m = 2$,
$d \ge 1$, and $\kappa \ge \kappa_1$. -/
theorem quadCsS_eq {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    quadCsS d κ =
      (2 / ((d : ℝ) * Metric.unitBallVolume d * κ)) * (csKernel0 d 2 (quadCsPhi d κ))⁻¹ := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hw_ne : Metric.unitBallVolume d ≠ 0 := (Metric.unitBallVolume_pos d).ne'
  have hκ_ne : κ ≠ 0 := ((kappa1_pos two_pos).trans_le hκ).ne'
  have hF := transitionF_quadCsPhi hd hκ
  rw [transitionF_def] at hF
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
    Real.rpow_one, Real.rpow_zero, mul_one] at hF
  have hk1 : csKernel1 d 2 (quadCsPhi d κ) = 2 / ((d : ℝ) * Metric.unitBallVolume d * κ) := by
    field_simp [hd_ne, hw_ne, hκ_ne] at hF ⊢
    linarith
  rw [quadCsS_def, csCenterRatio_def, hk1, div_eq_mul_inv]

/-! ### Identification of quadratic profiles with `canonicalProfile` and Proposition 5.1 -/

private lemma effectiveKappa_two_gt_kappa1 {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ∈ Ioo (criticalS d 2) 1) : kappa1 d 2 < effectiveKappa d 2 s := by
  rw [effectiveKappa_of_mem_Ico hd one_lt_two ⟨hs.1.le, hs.2⟩]
  have hφ := csPhiOfS_mem_Ioo hd one_lt_two hs
  have hlt : transitionF d 2 (csPhiOfS d 2 s) < (kappa1 d 2)⁻¹ := by
    rw [← transitionF_two_pi hd]
    exact strictMonoOn_transitionF_two hd ⟨hφ.1, hφ.2.le⟩ ⟨Real.pi_pos, le_rfl⟩ hφ.2
  have hpos := transitionF_pos hd one_lt_two ⟨hφ.1, hφ.2.le⟩
  simpa only [inv_inv] using inv_strictAnti₀ hpos hlt

private lemma quadCsS_mem_Ico {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    quadCsS d κ ∈ Ico (criticalS d 2) 1 := by
  rw [quadCsS_def]
  exact (bijOn_csCenterRatio hd one_lt_two).mapsTo (quadCsPhi_mem_Ioc hd hκ)

private lemma quadCsS_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    quadCsS d κ ∈ Ioo 0 1 := by
  have hmem := quadCsS_mem_Ico hd hκ
  exact ⟨(criticalS_mem_Ioo one_lt_two).1.trans_le hmem.1, hmem.2⟩

private lemma csPhiOfS_quadCsS {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    csPhiOfS d 2 (quadCsS d κ) = quadCsPhi d κ := by
  rw [quadCsS_def]
  exact csPhiOfS_csCenterRatio hd one_lt_two (quadCsPhi_mem_Ioc hd hκ)

private lemma effectiveKappa_quadCsS {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    effectiveKappa d 2 (quadCsS d κ) = κ := by
  rw [effectiveKappa_of_mem_Ico hd one_lt_two (quadCsS_mem_Ico hd hκ),
    csPhiOfS_quadCsS hd hκ, transitionF_quadCsPhi hd hκ, inv_inv]

private lemma canonicalLambda_quadCsS {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 ≤ κ) :
    canonicalLambda d 2 (quadCsS d κ) = quadCsLam d κ := by
  have hs_pos : 0 < quadCsS d κ := (quadCsS_mem_Ioo hd hκ).1
  have hs_ge : criticalS d 2 ≤ quadCsS d κ := (quadCsS_mem_Ico hd hκ).1
  rcases eq_or_lt_of_le hs_ge with heq | hgt
  · have hφ_pi : quadCsPhi d κ = Real.pi := by
      rw [← csPhiOfS_quadCsS hd hκ, ← heq, csPhiOfS_criticalS hd one_lt_two]
    rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_pos),
      ite_eq_left_iff.mpr fun h ↦ absurd heq.symm.le h, effectiveKappa_quadCsS hd hκ, ← heq,
      fsEtaOfS_criticalS one_lt_two, quadCsLam_def, ← heq, hφ_pi, Real.cos_pi]
  · rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_pos),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt), effectiveKappa_quadCsS hd hκ,
      csPhiOfS_quadCsS hd hκ, quadCsLam_def]

private lemma canonicalProfile_quadCsS_eq_quadCsEquil {d : ℕ} (hd : 1 ≤ d) {κ : ℝ}
    (hκ : kappa1 d 2 ≤ κ) (x₀ : UnitSphere d) :
    canonicalProfile d 2 (quadCsS d κ) x₀ = quadCsEquil d κ x₀ := by
  rw [canonicalProfile_eq_csProfile hd one_lt_two (quadCsS_mem_Ico hd hκ) x₀,
    effectiveKappa_quadCsS hd hκ, canonicalLambda_quadCsS hd hκ, quadCsEquil_def]

private lemma quadCsEquil_kappa1_eq_quadFsProfile {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    quadCsEquil d (kappa1 d 2) x₀ = quadFsProfile d (1 / ((d : ℝ) + 1)) x₀ := by
  have hs_eq : quadCsS d (kappa1 d 2) = criticalS d 2 := by
    rw [quadCsS_def, quadCsPhi_kappa1 hd, csCenterRatio_pi_eq_criticalS]
  rw [← canonicalProfile_quadCsS_eq_quadCsEquil hd le_rfl x₀, hs_eq,
    canonicalProfile_two_eq_quadFsProfile hd ⟨(criticalS_mem_Ioo one_lt_two).1.le, le_rfl⟩ x₀,
    criticalS_two hd]

private lemma quadFsProfile_zero (d : ℕ) (x₀ : UnitSphere d) :
    quadFsProfile d 0 x₀ = uniformDensity d := by
  ext x
  rw [quadFsProfile_apply, uniformDensity_apply]
  ring

/-- For $m = 2$, $d \ge 1$, and $0 \le \kappa < \kappa_1$, the uniform density is the unique
equilibrium (up to a.e. equality). -/
theorem isEquilibrium_iff_quad_lt_kappa1 {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ < kappa1 d 2) {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d 2 κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d := by
  rw [isEquilibrium_iff_canonicalProfile hd one_lt_two hκ0]
  refine ⟨fun h ↦ h.elim id fun ⟨s, hs, _, heff, _⟩ ↦ False.elim ?_, Or.inl⟩
  rcases le_or_gt s (criticalS d 2) with hle | hgt
  · rw [effectiveKappa_two_of_le_criticalS hd hle] at heff
    linarith
  · have hlt := effectiveKappa_two_gt_kappa1 hd ⟨hgt, hs.2⟩
    linarith

/-- For $d \ge 1$ and $s \in [0, \frac{1}{d+1}]$, `quadFsProfile d s x₀` is a probability density
on $\mathbb{S}^d$. -/
theorem isProbDensity_quadFsProfile {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1))) (x₀ : UnitSphere d) :
    IsProbDensity d (quadFsProfile d s x₀) := by
  rw [← criticalS_two hd] at hs
  rw [← canonicalProfile_two_eq_quadFsProfile hd hs x₀]
  exact isProbDensity_canonicalProfile hd one_lt_two
    ⟨hs.1, hs.2.trans_lt (criticalS_mem_Ioo one_lt_two).2⟩ x₀

/-- For $d \ge 1$ and $s \in [0, \frac{1}{d+1}]$, the center of mass of `quadFsProfile d s x₀`
equals $s x_0$. -/
theorem centerOfMass_quadFsProfile {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1))) (x₀ : UnitSphere d) :
    centerOfMass d (quadFsProfile d s x₀) = s • (x₀ : AmbientSpace d) := by
  rw [← criticalS_two hd] at hs
  rw [← canonicalProfile_two_eq_quadFsProfile hd hs x₀]
  exact centerOfMass_canonicalProfile hd one_lt_two
    ⟨hs.1, hs.2.trans_lt (criticalS_mem_Ioo one_lt_two).2⟩ x₀

/-- For $d \ge 1$ and $s \in [0, \frac{1}{d+1}]$, `quadFsProfile d s x₀` is a variational
equilibrium at $\kappa = \kappa_1$. -/
theorem isEquilibrium_quadFsProfile {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1))) (x₀ : UnitSphere d) :
    IsEquilibrium d 2 (kappa1 d 2) (quadFsProfile d s x₀) := by
  rw [isEquilibrium_iff_canonicalProfile hd one_lt_two (kappa1_pos two_pos).le]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · exact Or.inl (by rw [quadFsProfile_zero])
  · rw [← criticalS_two hd] at hs
    refine Or.inr ⟨s, ⟨hs0, hs.2.trans_lt (criticalS_mem_Ioo one_lt_two).2⟩, x₀,
      effectiveKappa_two_of_le_criticalS hd hs.2, ?_⟩
    rw [canonicalProfile_two_eq_quadFsProfile hd hs x₀]

/-- Complete equilibrium classification at the critical threshold $\kappa = \kappa_1$ for $m = 2$
and $d \ge 1$. -/
theorem isEquilibrium_iff_quad_eq_kappa1 {d : ℕ} (hd : 1 ≤ d) {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d 2 (kappa1 d 2) ρ ↔
      ∃ s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1)), ∃ x₀ : UnitSphere d,
        ρ =ᵐ[sphereMeasure d] quadFsProfile d s x₀ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases (isEquilibrium_iff_canonicalProfile hd one_lt_two (kappa1_pos two_pos).le).mp heq with
        huni | ⟨s, hs, x₀, heff, hae⟩
    · refine ⟨0, ⟨le_rfl, by positivity⟩, defaultPole d, ?_⟩
      simpa only [quadFsProfile_zero] using huni
    · have hs_le : s ≤ criticalS d 2 := by
        by_contra hnot
        linarith [effectiveKappa_two_gt_kappa1 hd ⟨lt_of_not_ge hnot, hs.2⟩]
      have hs_Icc : s ∈ Icc (0 : ℝ) (criticalS d 2) := ⟨hs.1.le, hs_le⟩
      rw [canonicalProfile_two_eq_quadFsProfile hd hs_Icc x₀] at hae
      rw [criticalS_two hd] at hs_Icc
      exact ⟨s, hs_Icc, x₀, hae⟩
  · rintro ⟨s, hs, x₀, hae⟩
    exact (isEquilibrium_congr_ae hae).mpr (isEquilibrium_quadFsProfile hd hs x₀)

/-- For $m = 2$, $d \ge 1$, and $\kappa > \kappa_1$, `quadCsEquil d κ x₀` is a variational
equilibrium. -/
theorem isEquilibrium_quadCsEquil {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 < κ)
    (x₀ : UnitSphere d) : IsEquilibrium d 2 κ (quadCsEquil d κ x₀) := by
  have hκ0 : 0 ≤ κ := ((kappa1_pos two_pos).trans hκ).le
  rw [isEquilibrium_iff_canonicalProfile hd one_lt_two hκ0]
  exact Or.inr ⟨quadCsS d κ, quadCsS_mem_Ioo hd hκ.le, x₀, effectiveKappa_quadCsS hd hκ.le,
    by rw [canonicalProfile_quadCsS_eq_quadCsEquil hd hκ.le x₀]⟩

/-- For $m = 2$, $d \ge 1$, and $\kappa > \kappa_1$, the support of `quadCsEquil d κ x₀` is
strictly contained in $\mathbb{S}^d$. -/
theorem support_quadCsEquil_ssubset_univ {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 < κ)
    (x₀ : UnitSphere d) : Function.support (quadCsEquil d κ x₀) ⊂ Set.univ := by
  have hφ := quadCsPhi_mem_Ioo hd hκ
  have hks : 0 < κ * quadCsS d κ :=
    mul_pos ((kappa1_pos two_pos).trans hκ) (quadCsS_mem_Ioo hd hκ.le).1
  have hcos : Real.cos (quadCsPhi d κ) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by simpa only [Real.cos_pi] using
        Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2,
      by simpa only [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1⟩
  rw [quadCsEquil_def]
  exact support_csProfile_ssubset_univ one_lt_two hks
    (by rw [quadCsLam_def]; nlinarith [hcos.2])
    (by rw [quadCsLam_def]; nlinarith [hcos.1]) x₀

/-- Complete equilibrium classification for $m = 2$, $d \ge 1$, and $\kappa > \kappa_1$: every
equilibrium is a.e. equal either to `uniformDensity d` or to `quadCsEquil d κ x₀` for some
pole $x_0 \in \mathbb{S}^d$. -/
theorem isEquilibrium_iff_quad_gt_kappa1 {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 < κ)
    {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d 2 κ ρ ↔
      ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] quadCsEquil d κ x₀ := by
  have hκ0 : 0 ≤ κ := ((kappa1_pos two_pos).trans hκ).le
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases (isEquilibrium_iff_canonicalProfile hd one_lt_two hκ0).mp heq with
        huni | ⟨s, hs, x₀, heff, hae⟩
    · exact Or.inl huni
    · have hs_gt : criticalS d 2 < s := by
        by_contra hnot
        rw [effectiveKappa_two_of_le_criticalS hd (le_of_not_gt hnot)] at heff
        linarith
      have hmem : s ∈ Ico (criticalS d 2) 1 := ⟨hs_gt.le, hs.2⟩
      have hF : transitionF d 2 (csPhiOfS d 2 s) = κ⁻¹ := by
        rw [effectiveKappa_of_mem_Ico hd one_lt_two hmem] at heff
        rw [← heff, inv_inv]
      have hφ_eq : csPhiOfS d 2 s = quadCsPhi d κ :=
        (eq_quadCsPhi_iff hd hκ.le (csPhiOfS_mem_Ioc hd one_lt_two hmem)).mpr hF
      have hs_eq : s = quadCsS d κ := by
        rw [quadCsS_def, ← hφ_eq, csCenterRatio_csPhiOfS hd one_lt_two hmem]
      rw [hs_eq, canonicalProfile_quadCsS_eq_quadCsEquil hd hκ.le x₀] at hae
      exact Or.inr ⟨x₀, hae⟩
  · rintro (huni | ⟨x₀, hae⟩)
    · exact (isEquilibrium_congr_ae huni).mpr (isEquilibrium_uniformDensity one_lt_two)
    · exact (isEquilibrium_congr_ae hae).mpr (isEquilibrium_quadCsEquil hd hκ x₀)

/-- Proposition 5.1: complete classification of variational equilibria for
$m = 2$ and $d \ge 1$ across the regimes $0 \le \kappa < \kappa_1$, $\kappa = \kappa_1$, and
$\kappa > \kappa_1$. -/
theorem prop_bif_m2 {d : ℕ} (hd : 1 ≤ d) :
    (∀ κ : ℝ, 0 ≤ κ → κ < kappa1 d 2 →
      ∀ ρ : UnitSphere d → ℝ,
        IsEquilibrium d 2 κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d) ∧
    (∀ ρ : UnitSphere d → ℝ,
      IsEquilibrium d 2 (kappa1 d 2) ρ ↔
        ∃ s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1)), ∃ x₀ : UnitSphere d,
          ρ =ᵐ[sphereMeasure d] quadFsProfile d s x₀) ∧
    (∀ κ : ℝ, kappa1 d 2 < κ →
      (∀ x₀ : UnitSphere d,
        IsEquilibrium d 2 κ (quadCsEquil d κ x₀) ∧
          Function.support (quadCsEquil d κ x₀) ⊂ Set.univ) ∧
      ∀ ρ : UnitSphere d → ℝ,
        IsEquilibrium d 2 κ ρ ↔
          ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
            ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] quadCsEquil d κ x₀) :=
  ⟨fun _ hκ0 hκ _ ↦ isEquilibrium_iff_quad_lt_kappa1 hd hκ0 hκ,
    fun _ ↦ isEquilibrium_iff_quad_eq_kappa1 hd,
    fun _ hκ ↦ ⟨fun x₀ ↦ ⟨isEquilibrium_quadCsEquil hd hκ x₀,
        support_quadCsEquil_ssubset_univ hd hκ x₀⟩,
      fun _ ↦ isEquilibrium_iff_quad_gt_kappa1 hd hκ⟩⟩

/-! ### Degenerate bifurcation limit as $\kappa \searrow \kappa_1$ (Remark 5.2) -/

/-- As $\kappa \searrow \kappa_1$, the cap center-of-mass norm $s_\kappa$ converges to
$\frac{1}{d+1}$ (rather than $0$). -/
theorem tendsto_quadCsS_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (quadCsS d) (𝓝[>] kappa1 d 2) (𝓝 (1 / ((d : ℝ) + 1))) := by
  have hφ_within : Tendsto (quadCsPhi d) (𝓝[>] kappa1 d 2) (𝓝[Ioc 0 Real.pi] Real.pi) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_quadCsPhi_nhdsGT_kappa1 hd) <|
      eventually_of_mem self_mem_nhdsWithin fun κ hκ ↦ quadCsPhi_mem_Ioc hd (mem_Ioi.mp hκ).le
  have hcs := (continuousOn_csCenterRatio hd one_lt_two Real.pi ⟨Real.pi_pos, le_rfl⟩).tendsto
  rw [csCenterRatio_pi_eq_criticalS, criticalS_two hd] at hcs
  exact (hcs.comp hφ_within).congr fun κ ↦ (quadCsS_def d κ).symm

/-- As $\kappa \searrow \kappa_1$, the cap Euler-Lagrange multiplier $\lambda_\kappa$ converges to
$\frac{2}{|\mathbb{S}^d|}$. -/
theorem tendsto_quadCsLam_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (quadCsLam d) (𝓝[>] kappa1 d 2) (𝓝 (2 / TauCeti.roundSphereVolume d)) := by
  have hκ : Tendsto (fun κ : ℝ ↦ -κ) (𝓝[>] kappa1 d 2) (𝓝 (-kappa1 d 2)) :=
    (continuous_neg.tendsto (kappa1 d 2)).mono_left nhdsWithin_le_nhds
  have hcos : Tendsto (fun κ ↦ Real.cos (quadCsPhi d κ)) (𝓝[>] kappa1 d 2) (𝓝 (-1)) := by
    have h := (Real.continuous_cos.tendsto Real.pi).comp (tendsto_quadCsPhi_nhdsGT_kappa1 hd)
    rw [Real.cos_pi] at h
    exact h.congr fun _ ↦ Function.comp_apply
  have hprod := (hκ.mul (tendsto_quadCsS_nhdsGT_kappa1 hd)).mul hcos
  have hval : -kappa1 d 2 * (1 / ((d : ℝ) + 1)) * (-1) = 2 / TauCeti.roundSphereVolume d := by
    rw [kappa1_two]
    field_simp [(by positivity : (d : ℝ) + 1 ≠ 0), (TauCeti.roundSphereVolume_pos d).ne']
  rw [hval] at hprod
  exact hprod.congr fun κ ↦ (quadCsLam_def d κ).symm

/-- Remark 5.2: as $\kappa \searrow \kappa_1$, the cap-supported
equilibrium $\rho_\kappa(\cdot; x_0)$ converges uniformly on $\mathbb{S}^d$ to the boundary
full-support equilibrium $\rho_{\kappa_1}(\cdot; \frac{1}{d+1}, x_0)$. -/
theorem tendsto_quadCsEquil_uniform_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    TendstoUniformly (fun κ ↦ quadCsEquil d κ x₀)
      (quadFsProfile d (1 / ((d : ℝ) + 1)) x₀) (𝓝[>] kappa1 d 2) := by
  rw [Metric.tendstoUniformly_iff]
  set lam₀ : ℝ := 2 / TauCeti.roundSphereVolume d
  set s₀ : ℝ := 1 / ((d : ℝ) + 1)
  have hks₀ : kappa1 d 2 * s₀ = lam₀ := by
    dsimp [s₀, lam₀]
    rw [kappa1_two]
    field_simp [(by positivity : (d : ℝ) + 1 ≠ 0), (TauCeti.roundSphereVolume_pos d).ne']
  have hlim_lam : Tendsto (fun κ ↦ |lam₀ - quadCsLam d κ|) (𝓝[>] kappa1 d 2) (𝓝 0) := by
    have hlam : Tendsto (quadCsLam d) (𝓝[>] kappa1 d 2) (𝓝 lam₀) :=
      tendsto_quadCsLam_nhdsGT_kappa1 hd
    simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := lam₀)).sub hlam).abs
  have hlim_ks :
      Tendsto (fun κ ↦ |kappa1 d 2 * s₀ - κ * quadCsS d κ|) (𝓝[>] kappa1 d 2) (𝓝 0) := by
    have hid : Tendsto (fun κ : ℝ ↦ κ) (𝓝[>] kappa1 d 2) (𝓝 (kappa1 d 2)) :=
      ((continuous_id.tendsto (kappa1 d 2)).mono_left nhdsWithin_le_nhds).congr fun _ ↦ id_eq _
    have hs : Tendsto (quadCsS d) (𝓝[>] kappa1 d 2) (𝓝 s₀) :=
      tendsto_quadCsS_nhdsGT_kappa1 hd
    have hmul := hid.mul hs
    simpa only [sub_self, abs_zero] using
      ((tendsto_const_nhds (x := kappa1 d 2 * s₀)).sub hmul).abs
  have hlim_bound : Tendsto (fun κ ↦ (1 / 2 : ℝ) *
      (|lam₀ - quadCsLam d κ| + |kappa1 d 2 * s₀ - κ * quadCsS d κ|)) (𝓝[>] kappa1 d 2) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hlim_lam.add hlim_ks).const_mul (1 / 2 : ℝ)
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hlim_bound.eventually (Iio_mem_nhds hε)] with κ hκ hbd x
  have hκ_ge : kappa1 d 2 ≤ κ := (mem_Ioi.mp hκ).le
  have hcs_eq : quadCsEquil d κ x₀ x =
      (1 / 2 : ℝ) * max (quadCsLam d κ + κ * quadCsS d κ * ⟪(x₀ : AmbientSpace d), x⟫) 0 := by
    rw [← canonicalProfile_quadCsS_eq_quadCsEquil hd hκ_ge x₀, canonicalProfile_apply,
      effectiveKappa_quadCsS hd hκ_ge, canonicalLambda_quadCsS hd hκ_ge, kktProfile_apply,
      real_inner_smul_left]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one]
  have hfs_nn : 0 ≤ lam₀ + kappa1 d 2 * s₀ * ⟪(x₀ : AmbientSpace d), x⟫ := by
    have hlam₀_pos : 0 < lam₀ := div_pos two_pos (TauCeti.roundSphereVolume_pos d)
    nlinarith [(inner_mem_Icc_unitSphere x₀ x).1]
  have hfs_eq : quadFsProfile d s₀ x₀ x =
      (1 / 2 : ℝ) * max (lam₀ + kappa1 d 2 * s₀ * ⟪(x₀ : AmbientSpace d), x⟫) 0 := by
    rw [quadFsProfile_apply, cos_colatitude, max_eq_left hfs_nn]
  rw [Real.dist_eq, hfs_eq, hcs_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hmax_le : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp [ha, hb, abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hinner_le : |⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫| ≤ 1 :=
    abs_le.mpr (inner_mem_Icc_unitSphere x₀ x)
  have hdiff_le : |(lam₀ + kappa1 d 2 * s₀ * ⟪(x₀ : AmbientSpace d), x⟫) -
      (quadCsLam d κ + κ * quadCsS d κ * ⟪(x₀ : AmbientSpace d), x⟫)| ≤
      |lam₀ - quadCsLam d κ| + |kappa1 d 2 * s₀ - κ * quadCsS d κ| := by
    have halg : (lam₀ + kappa1 d 2 * s₀ * ⟪(x₀ : AmbientSpace d), x⟫) -
        (quadCsLam d κ + κ * quadCsS d κ * ⟪(x₀ : AmbientSpace d), x⟫) =
        (lam₀ - quadCsLam d κ) +
          (kappa1 d 2 * s₀ - κ * quadCsS d κ) * ⟪(x₀ : AmbientSpace d), x⟫ := by ring
    rw [halg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg (kappa1 d 2 * s₀ - κ * quadCsS d κ)) hinner_le]
  exact ((mul_le_mul_of_nonneg_left ((hmax_le _ _).trans hdiff_le) (by norm_num)).trans_lt hbd)

/-- The limiting critical profile $\rho_{\kappa_1}(\cdot; \frac{1}{d+1}, x_0)$ is distinct from
the uniform distribution $\rho_{\mathrm{uni}}$. -/
theorem quadFsProfile_critical_ne_uniformDensity {d : ℕ} (x₀ : UnitSphere d) :
    quadFsProfile d (1 / ((d : ℝ) + 1)) x₀ ≠ uniformDensity d := by
  intro heq
  have hpt := congrFun heq x₀
  rw [quadFsProfile_apply, uniformDensity_apply, colatitude_self, Real.cos_zero, mul_one,
    kappa1_two] at hpt
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hV : (0 : ℝ) < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  field_simp [hd1, hV.ne'] at hpt
  linarith

/-! ### Global energy minimizers for $m = 2$ (Theorem 5.1) -/

/-- Constant free energy along the degenerate critical equilibrium family at $\kappa = \kappa_1$:
for all $d \ge 1$, $s \in [0, \frac{1}{d+1}]$, and $x_0 \in \mathbb{S}^d$,
$E[\rho_{\kappa_1}(\cdot; s, x_0)] = \frac{\kappa_1 (d + 2)}{2(d + 1)}$. -/
theorem freeEnergy_quadFsProfile_eq {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1))) (x₀ : UnitSphere d) :
    freeEnergy d 2 (kappa1 d 2) (quadFsProfile d s x₀) =
      kappa1 d 2 * ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) := by
  have hprob := isProbDensity_quadFsProfile hd hs x₀
  have hcm := centerOfMass_quadFsProfile hd hs x₀
  have hnorm : ‖centerOfMass d (quadFsProfile d s x₀)‖ = s := by
    rw [hcm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
      norm_eq_of_mem_sphere x₀, mul_one]
  set V : ℝ := TauCeti.roundSphereVolume d
  have hV : 0 < V := TauCeti.roundSphereVolume_pos d
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  set c : ℝ := kappa1 d 2 * s / 2
  have hexp : (fun x : UnitSphere d ↦ quadFsProfile d s x₀ x ^ (2 : ℝ)) =
      fun x : UnitSphere d ↦
        (1 / V) ^ 2 + (2 * (1 / V) * c) * ⟪(x₀ : AmbientSpace d), x⟫ +
          c ^ 2 * ⟪(x₀ : AmbientSpace d), x⟫ ^ 2 := by
    ext x
    rw [Real.rpow_two, quadFsProfile_apply, cos_colatitude]
    dsimp [V, c]
    ring
  have hint_const : Integrable (fun _ : UnitSphere d ↦ (1 / V) ^ 2) (sphereMeasure d) :=
    integrable_const _
  have hint_lin : Integrable
      (fun x : UnitSphere d ↦ (2 * (1 / V) * c) * ⟪(x₀ : AmbientSpace d), x⟫)
      (sphereMeasure d) :=
    ((continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have hint_sq : Integrable
      (fun x : UnitSphere d ↦ c ^ 2 * ⟪(x₀ : AmbientSpace d), x⟫ ^ 2)
      (sphereMeasure d) :=
    (((continuous_const.inner continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have hint_12 : Integrable
      (fun x : UnitSphere d ↦ (1 / V) ^ 2 + (2 * (1 / V) * c) * ⟪(x₀ : AmbientSpace d), x⟫)
      (sphereMeasure d) :=
    (hint_const.add hint_lin).congr (Filter.Eventually.of_forall fun _ ↦ Pi.add_apply _ _ _)
  have hentropy : ∫ x, quadFsProfile d s x₀ x ^ (2 : ℝ) ∂sphereMeasure d =
      kappa1 d 2 / (2 * ((d : ℝ) + 1)) + kappa1 d 2 * s ^ 2 / 2 := by
    rw [hexp, integral_add hint_12 hint_sq, integral_add hint_const hint_lin,
      integral_const, sphereMeasure_real_univ, smul_eq_mul, integral_const_mul,
      integral_inner_sphereMeasure, mul_zero, add_zero, integral_const_mul,
      integral_inner_sq_sphereMeasure hd (x₀ : AmbientSpace d), norm_eq_of_mem_sphere x₀,
      one_pow, mul_one]
    change V * (1 / V) ^ 2 + c ^ 2 * (V / ((d : ℝ) + 1)) = _
    dsimp [c]
    rw [kappa1_two]
    change V * (1 / V) ^ 2 + (2 * ((d : ℝ) + 1) / V * s / 2) ^ 2 * (V / ((d : ℝ) + 1)) =
      2 * ((d : ℝ) + 1) / V / (2 * ((d : ℝ) + 1)) + 2 * ((d : ℝ) + 1) / V * s ^ 2 / 2
    field_simp [hV.ne', hd1]
  rw [freeEnergy_eq_entropy_sub_centerOfMass_sq hprob, hnorm, hentropy]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, one_mul]
  field_simp [hd1]
  ring

/-- At $\kappa = \kappa_1$, every member of the critical equilibrium family `quadFsProfile` has the
same free energy as `uniformDensity d`. -/
theorem freeEnergy_quadFsProfile_eq_uniform {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1))) (x₀ : UnitSphere d) :
    freeEnergy d 2 (kappa1 d 2) (quadFsProfile d s x₀) =
      freeEnergy d 2 (kappa1 d 2) (uniformDensity d) := by
  rw [freeEnergy_quadFsProfile_eq hd hs x₀, ← quadFsProfile_zero d x₀,
    freeEnergy_quadFsProfile_eq hd ⟨le_rfl, by positivity⟩ x₀]

/-- For $m = 2$ and $d \ge 1$, the cap energy-comparison product
$\bar{g}_1(\phi)\bar{g}_2(\phi)$ is strictly decreasing on $(0, \pi]$. -/
theorem strictAntiOn_csG1_mul_csG2_two {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun φ ↦ csG1 d 2 φ * csG2 d 2 φ) (Ioc 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi)
    (continuousOn_csG1_mul_csG2 hd one_lt_two) ?_
  rw [interior_Ioc]
  intro φ hφ
  have hFp := deriv_transitionF_two_general_pos hd hφ
  nlinarith [deriv_csG1_mul_csG2_mul_deriv_transitionF_neg hd one_lt_two hφ hFp.ne']

/-- For $m = 2$ and $d \ge 1$, the energy gap $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ is
strictly increasing on $[\kappa_1, \infty)$. -/
theorem strictMonoOn_quad_energyDiff {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    StrictMonoOn
      (fun κ ↦ freeEnergy d 2 κ (uniformDensity d) - freeEnergy d 2 κ (quadCsEquil d κ x₀))
      (Ici (kappa1 d 2)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  dsimp only
  have hκ₁_pos : 0 < κ₁ := (kappa1_pos two_pos).trans_le hκ₁
  have hκ₂_pos : 0 < κ₂ := (kappa1_pos two_pos).trans_le hκ₂
  have hd1 := freeEnergy_uniformDensity_sub_csProfile hd one_lt_two hκ₁_pos
    (quadCsPhi_mem_Ioc hd hκ₁) (transitionF_quadCsPhi hd hκ₁) x₀
  have hd2 := freeEnergy_uniformDensity_sub_csProfile hd one_lt_two hκ₂_pos
    (quadCsPhi_mem_Ioc hd hκ₂) (transitionF_quadCsPhi hd hκ₂) x₀
  rw [quadCsEquil_def, quadCsLam_def, quadCsS_def, quadCsEquil_def, quadCsLam_def, quadCsS_def,
    hd1, hd2]
  have hφ_lt : quadCsPhi d κ₂ < quadCsPhi d κ₁ := strictAntiOn_quadCsPhi hd hκ₁ hκ₂ hlt
  have hg_lt := strictAntiOn_csG1_mul_csG2_two hd
    (quadCsPhi_mem_Ioc hd hκ₂) (quadCsPhi_mem_Ioc hd hκ₁) hφ_lt
  linarith

/-- For $m = 2$, $d \ge 1$, and $\kappa > \kappa_1$, the cap-supported equilibrium strictly
improves upon the uniform distribution: $E[\rho_\kappa] < E[\rho_{\mathrm{uni}}]$. -/
theorem freeEnergy_quadCsEquil_lt_uniform {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 < κ)
    (x₀ : UnitSphere d) :
    freeEnergy d 2 κ (quadCsEquil d κ x₀) < freeEnergy d 2 κ (uniformDensity d) := by
  have hlt := strictMonoOn_quad_energyDiff hd x₀ le_rfl hκ.le hκ
  have h0 : freeEnergy d 2 (kappa1 d 2) (uniformDensity d) -
      freeEnergy d 2 (kappa1 d 2) (quadCsEquil d (kappa1 d 2) x₀) = 0 := by
    rw [quadCsEquil_kappa1_eq_quadFsProfile hd x₀,
      freeEnergy_quadFsProfile_eq_uniform hd ⟨by positivity, le_rfl⟩ x₀, sub_self]
  linarith

/-- Global energy minimizers for $m = 2$, $d \ge 1$, and $0 \le \kappa < \kappa_1$: uniquely the
uniform distribution (up to a.e. equality). -/
theorem isGlobalMinimizer_iff_quad_lt_kappa1 {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ < kappa1 d 2) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d 2 κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d := by
  rw [isGlobalMinimizer_iff_min_among_equilibria hd one_lt_two hκ0]
  refine ⟨fun ⟨heq, _⟩ ↦ (isEquilibrium_iff_quad_lt_kappa1 hd hκ0 hκ).mp heq, fun hae ↦
    ⟨(isEquilibrium_iff_quad_lt_kappa1 hd hκ0 hκ).mpr hae, fun ν hν ↦ ?_⟩⟩
  have hν_ae := (isEquilibrium_iff_quad_lt_kappa1 hd hκ0 hκ).mp hν
  rw [freeEnergy_congr_ae hae, freeEnergy_congr_ae hν_ae]

/-- Global energy minimizers for $m = 2$, $d \ge 1$, and $\kappa = \kappa_1$: precisely the
degenerate full-support family `quadFsProfile d s x₀` for $s \in [0, \frac{1}{d+1}]$ and
$x_0 \in \mathbb{S}^d$ (up to a.e. equality). -/
theorem isGlobalMinimizer_iff_quad_eq_kappa1 {d : ℕ} (hd : 1 ≤ d) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d 2 (kappa1 d 2) ρ ↔
      ∃ s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1)), ∃ x₀ : UnitSphere d,
        ρ =ᵐ[sphereMeasure d] quadFsProfile d s x₀ := by
  rw [isGlobalMinimizer_iff_min_among_equilibria hd one_lt_two (kappa1_pos two_pos).le]
  refine ⟨fun ⟨heq, _⟩ ↦ (isEquilibrium_iff_quad_eq_kappa1 hd).mp heq, fun hex ↦
    ⟨(isEquilibrium_iff_quad_eq_kappa1 hd).mpr hex, fun ν hν ↦ ?_⟩⟩
  rcases hex with ⟨s, hs, x₀, hae⟩
  rcases (isEquilibrium_iff_quad_eq_kappa1 hd).mp hν with ⟨t, ht, y₀, hν_ae⟩
  rw [freeEnergy_congr_ae hae, freeEnergy_congr_ae hν_ae,
    freeEnergy_quadFsProfile_eq_uniform hd hs x₀, freeEnergy_quadFsProfile_eq_uniform hd ht y₀]

/-- Global energy minimizers for $m = 2$, $d \ge 1$, and $\kappa > \kappa_1$: precisely the
cap-supported equilibrium family `quadCsEquil d κ x₀` for $x_0 \in \mathbb{S}^d$ (up to a.e.
equality). -/
theorem isGlobalMinimizer_iff_quad_gt_kappa1 {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : kappa1 d 2 < κ)
    {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d 2 κ ρ ↔
      ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] quadCsEquil d κ x₀ := by
  have hκ_pos : 0 < κ := (kappa1_pos two_pos).trans hκ
  rw [isGlobalMinimizer_iff_min_among_equilibria hd one_lt_two hκ_pos.le]
  refine ⟨fun ⟨heq, hmin⟩ ↦ ?_, ?_⟩
  · rcases (isEquilibrium_iff_quad_gt_kappa1 hd hκ).mp heq with huni | hex
    · exfalso
      have hle := hmin (quadCsEquil d κ (defaultPole d))
        (isEquilibrium_quadCsEquil hd hκ (defaultPole d))
      rw [freeEnergy_congr_ae huni] at hle
      exact not_lt_of_ge hle (freeEnergy_quadCsEquil_lt_uniform hd hκ (defaultPole d))
    · exact hex
  · rintro ⟨x₀, hae⟩
    refine ⟨(isEquilibrium_iff_quad_gt_kappa1 hd hκ).mpr (Or.inr ⟨x₀, hae⟩), fun ν hν ↦ ?_⟩
    rw [freeEnergy_congr_ae hae]
    rcases (isEquilibrium_iff_quad_gt_kappa1 hd hκ).mp hν with huni | ⟨y₀, hν_ae⟩
    · rw [freeEnergy_congr_ae huni]
      exact (freeEnergy_quadCsEquil_lt_uniform hd hκ x₀).le
    · rw [freeEnergy_congr_ae hν_ae, quadCsEquil_def, quadCsLam_def, quadCsS_def,
        quadCsEquil_def, quadCsLam_def, quadCsS_def,
        freeEnergy_csProfile_eq hd one_lt_two hκ_pos (quadCsPhi_mem_Ioc hd hκ.le)
          (transitionF_quadCsPhi hd hκ.le) x₀,
        freeEnergy_csProfile_eq hd one_lt_two hκ_pos (quadCsPhi_mem_Ioc hd hκ.le)
          (transitionF_quadCsPhi hd hκ.le) y₀]

/-- Theorem 5.1: complete classification of density-level global
energy minimizers on $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$ for $m = 2$ and $d \ge 1$, together
with strict monotonicity of the energy gap $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ for
$\kappa \ge \kappa_1$. -/
theorem thm_gminimizers_m2 {d : ℕ} (hd : 1 ≤ d) :
    (∀ κ : ℝ, 0 ≤ κ → κ < kappa1 d 2 →
      ∀ ρ : UnitSphere d → ℝ,
        IsGlobalMinimizer d 2 κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d) ∧
    (∀ ρ : UnitSphere d → ℝ,
      IsGlobalMinimizer d 2 (kappa1 d 2) ρ ↔
        ∃ s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1)), ∃ x₀ : UnitSphere d,
          ρ =ᵐ[sphereMeasure d] quadFsProfile d s x₀) ∧
    (∀ κ : ℝ, kappa1 d 2 < κ →
      ∀ ρ : UnitSphere d → ℝ,
        IsGlobalMinimizer d 2 κ ρ ↔
          ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] quadCsEquil d κ x₀) ∧
    (∀ x₀ : UnitSphere d,
      StrictMonoOn
        (fun κ ↦ freeEnergy d 2 κ (uniformDensity d) - freeEnergy d 2 κ (quadCsEquil d κ x₀))
        (Ici (kappa1 d 2))) :=
  ⟨fun _ hκ0 hκ _ ↦ isGlobalMinimizer_iff_quad_lt_kappa1 hd hκ0 hκ,
    fun _ ↦ isGlobalMinimizer_iff_quad_eq_kappa1 hd,
    fun _ hκ _ ↦ isGlobalMinimizer_iff_quad_gt_kappa1 hd hκ,
    fun x₀ ↦ strictMonoOn_quad_energyDiff hd x₀⟩

private lemma densityMeasure_congr_ae {d : ℕ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (hae : ρ₁ =ᵐ[sphereMeasure d] ρ₂) : densityMeasure d ρ₁ = densityMeasure d ρ₂ := by
  rw [densityMeasure_def, densityMeasure_def]
  exact withDensity_congr_ae (hae.mono fun _ h ↦ by dsimp only; rw [h])

/-- Measure-level version of Theorem 5.1 over
$\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$ for $m = 2$ and $d \ge 1$. -/
theorem thm_gminimizers_m2_measure {d : ℕ} (hd : 1 ≤ d) :
    (∀ κ : ℝ, 0 ≤ κ → κ < kappa1 d 2 →
      ∀ μ : Measure (UnitSphere d),
        IsMeasureGlobalMinimizer d 2 κ μ ↔ μ = densityMeasure d (uniformDensity d)) ∧
    (∀ μ : Measure (UnitSphere d),
      IsMeasureGlobalMinimizer d 2 (kappa1 d 2) μ ↔
        ∃ s ∈ Icc (0 : ℝ) (1 / ((d : ℝ) + 1)), ∃ x₀ : UnitSphere d,
          μ = densityMeasure d (quadFsProfile d s x₀)) ∧
    (∀ κ : ℝ, kappa1 d 2 < κ →
      ∀ μ : Measure (UnitSphere d),
        IsMeasureGlobalMinimizer d 2 κ μ ↔
          ∃ x₀ : UnitSphere d, μ = densityMeasure d (quadCsEquil d κ x₀)) := by
  refine ⟨fun κ hκ0 hκ μ ↦ ?_, fun μ ↦ ?_, fun κ hκ μ ↦ ?_⟩
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun hμ ↦ ⟨uniformDensity d,
      (isGlobalMinimizer_iff_quad_lt_kappa1 hd hκ0 hκ).mpr EventuallyEq.rfl, hμ⟩⟩
    rw [hμ, densityMeasure_congr_ae ((isGlobalMinimizer_iff_quad_lt_kappa1 hd hκ0 hκ).mp hρ)]
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun ⟨s, hs, x₀, hμ⟩ ↦ ⟨quadFsProfile d s x₀,
      (isGlobalMinimizer_iff_quad_eq_kappa1 hd).mpr ⟨s, hs, x₀, EventuallyEq.rfl⟩, hμ⟩⟩
    rcases (isGlobalMinimizer_iff_quad_eq_kappa1 hd).mp hρ with ⟨s, hs, x₀, hae⟩
    exact ⟨s, hs, x₀, hμ.trans (densityMeasure_congr_ae hae)⟩
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun ⟨x₀, hμ⟩ ↦ ⟨quadCsEquil d κ x₀,
      (isGlobalMinimizer_iff_quad_gt_kappa1 hd hκ).mpr ⟨x₀, EventuallyEq.rfl⟩, hμ⟩⟩
    rcases (isGlobalMinimizer_iff_quad_gt_kappa1 hd hκ).mp hρ with ⟨x₀, hae⟩
    exact ⟨x₀, hμ.trans (densityMeasure_congr_ae hae)⟩

end Papers.arxiv_2509_23227

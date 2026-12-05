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

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subquadratic Equilibria, Bifurcation Branches, and Global Energy Minimizers

This module formalizes the complete subquadratic ($1 < m < 2$, $d \ge 1$) bifurcation diagram and
global energy minimization theory on $\mathbb{S}^d$ under standard Lean axioms: bijectivity and
monotonicity of the full-support transition branch $H : (-\infty, -1] \to [\kappa_2^{-1},
\kappa_1^{-1})$ and the cap-supported transition branch $F : (0, \pi] \to (0, \kappa_2^{-1}]$,
bifurcation of the full-support branch from $\rho_{\mathrm{uni}}$ at $\kappa = \kappa_1$,
classification of all variational equilibria across $[0, \kappa_1]$, $(\kappa_1, \kappa_2)$,
$\{\kappa_2\}$, and $(\kappa_2, \infty)$, strict monotonicity and positivity of the energy
difference $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ for $\kappa > \kappa_1$, complete
classification of global energy minimizers on both densities and absolutely continuous probability
measures, and the general $m > 1$ opposite-sign derivative extension.

## Main declarations

* **Full-support inverse branch ($\kappa \in (\kappa_1, \kappa_2]$)**:
  `Papers.arxiv_2509_23227.subquadEta`, `Papers.arxiv_2509_23227.subquadFsS`,
  `Papers.arxiv_2509_23227.subquadFsLam`, `Papers.arxiv_2509_23227.subquadFsEquil`,
  `Papers.arxiv_2509_23227.bijOn_transitionH_subquad`,
  `Papers.arxiv_2509_23227.strictMonoOn_subquadEta`,
  `Papers.arxiv_2509_23227.tendsto_subquadEta_nhdsGT_kappa1`,
  `Papers.arxiv_2509_23227.tendsto_subquadFsS_nhdsGT_kappa1`,
  `Papers.arxiv_2509_23227.tendsto_subquadFsLam_nhdsGT_kappa1`,
  `Papers.arxiv_2509_23227.tendsto_subquadFsEquil_uniform_nhdsGT_kappa1`.
* **Cap-supported inverse branch ($\kappa \ge \kappa_2$)**:
  `Papers.arxiv_2509_23227.subquadPhi`, `Papers.arxiv_2509_23227.subquadCsS`,
  `Papers.arxiv_2509_23227.subquadCsLam`, `Papers.arxiv_2509_23227.subquadCsEquil`,
  `Papers.arxiv_2509_23227.subquadEquil`,
  `Papers.arxiv_2509_23227.bijOn_transitionF_subquad`,
  `Papers.arxiv_2509_23227.strictAntiOn_subquadPhi`,
  `Papers.arxiv_2509_23227.tendsto_subquadPhi_atTop`.
* **Equilibrium classification**:
  `Papers.arxiv_2509_23227.isEquilibrium_iff_subquad_le_kappa1`,
  `Papers.arxiv_2509_23227.isEquilibrium_subquadFsEquil`,
  `Papers.arxiv_2509_23227.subquadFsEquil_pos`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_subquad_Ioo`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_subquad_kappa2`,
  `Papers.arxiv_2509_23227.isEquilibrium_subquadCsEquil`,
  `Papers.arxiv_2509_23227.support_subquadCsEquil_ssubset_univ`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_subquad_gt_kappa2`,
  `Papers.arxiv_2509_23227.prop_bif_mg1`,
  `Papers.arxiv_2509_23227.rmk_kappa2`.
* **Global energy minimizers & general $m > 1$ extension**:
  `Papers.arxiv_2509_23227.freeEnergy_uniformDensity_sub_subquadFsEquil`,
  `Papers.arxiv_2509_23227.freeEnergy_uniformDensity_sub_subquadCsEquil`,
  `Papers.arxiv_2509_23227.strictMonoOn_subquad_energyDiff`,
  `Papers.arxiv_2509_23227.freeEnergy_subquadEquil_lt_uniform`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_subquad_le_kappa1`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_subquad_Ioo`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_subquad_kappa2`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_subquad_gt_kappa2`,
  `Papers.arxiv_2509_23227.thm_gminimizers`,
  `Papers.arxiv_2509_23227.thm_gminimizers_measure`,
  `Papers.arxiv_2509_23227.rmk_calc_extend`.

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - `\label{sect:bifurcations-mg1}`,
    `\label{eqn:skappa-eta}`: `subquadEta`, `subquadFsS`, `subquadFsLam`, `subquadFsEquil`,
    `bijOn_transitionH_subquad`, `strictMonoOn_subquadEta`, `tendsto_subquadEta_nhdsGT_kappa1`.
  - `\label{rmk:kappac}`: `tendsto_subquadFsS_nhdsGT_kappa1`, `tendsto_subquadFsLam_nhdsGT_kappa1`,
    `tendsto_subquadFsEquil_uniform_nhdsGT_kappa1`.
  - `\label{subsect:cs}`, `\label{eqn:skappa-phi}`: `subquadPhi`,
    `subquadCsS`, `subquadCsLam`, `subquadCsEquil`, `subquadEquil`, `bijOn_transitionF_subquad`,
    `strictAntiOn_subquadPhi`, `tendsto_subquadPhi_atTop`.
  - `\label{prop:bif-mg1}`, `\label{eqn:rhok-cs}`:
    `isEquilibrium_iff_subquad_le_kappa1`, `isEquilibrium_iff_subquad_Ioo`,
    `isEquilibrium_iff_subquad_kappa2`, `isEquilibrium_iff_subquad_gt_kappa2`, `prop_bif_mg1`.
  - `\label{rmk:kappa2}`, `\label{appendix:kappa2}`: `rmk_kappa2`
    (combining `kappa2_eq_gamma`, `log_Gamma_ineq_kappa2`, `one_lt_gamma_ratio_rpow_kappa2`,
    and `tendsto_kappa2_nhdsGT_one` from `AppendixD`).
  - `\label{subsect:energy-mg1}`, `\label{eqn:energy-phi}`:
    `freeEnergy_uniformDensity_sub_subquadFsEquil`,
    `freeEnergy_uniformDensity_sub_subquadCsEquil`, `strictMonoOn_subquad_energyDiff`,
    `freeEnergy_subquadEquil_lt_uniform`, `thm_gminimizers`, `thm_gminimizers_measure`.
  - `\label{rmk:calc-extend}`: `rmk_calc_extend`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Full-support inverse branch on $(\kappa_1, \kappa_2]$ -/

/-- Inverse parameter $\eta_\kappa \le -1$ solving $H(\eta_\kappa) = \kappa^{-1}$ for
$1 < m < 2$ and $\kappa \in (\kappa_1, \kappa_2]$. -/
def subquadEta (d : ℕ) (m κ : ℝ) : ℝ :=
  Function.invFunOn (transitionH d m) (Iic (-1)) κ⁻¹

/-- Definitional unfolding of `subquadEta`. -/
theorem subquadEta_def (d : ℕ) (m κ : ℝ) :
    subquadEta d m κ = Function.invFunOn (transitionH d m) (Iic (-1)) κ⁻¹ := by rfl

/-- Center-of-mass norm $s_\kappa = s(\eta_\kappa)$ along the subquadratic full-support branch. -/
def subquadFsS (d : ℕ) (m κ : ℝ) : ℝ :=
  fsCenterRatio d m (subquadEta d m κ)

/-- Definitional unfolding of `subquadFsS`. -/
theorem subquadFsS_def (d : ℕ) (m κ : ℝ) :
    subquadFsS d m κ = fsCenterRatio d m (subquadEta d m κ) := by rfl

/-- Euler-Lagrange multiplier $\lambda_\kappa = -\kappa s_\kappa \eta_\kappa$ along the
subquadratic full-support branch. -/
def subquadFsLam (d : ℕ) (m κ : ℝ) : ℝ :=
  -κ * subquadFsS d m κ * subquadEta d m κ

/-- Definitional unfolding of `subquadFsLam`. -/
theorem subquadFsLam_def (d : ℕ) (m κ : ℝ) :
    subquadFsLam d m κ = -κ * subquadFsS d m κ * subquadEta d m κ := by rfl

/-- Full-support subquadratic equilibrium profile $\rho_\kappa$ centered at pole
$x_0 \in \mathbb{S}^d$ for $\kappa \in (\kappa_1, \kappa_2]$. -/
def subquadFsEquil (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  fsProfile d m κ (subquadFsLam d m κ) (subquadFsS d m κ) x₀

/-- Definitional unfolding of `subquadFsEquil`. -/
theorem subquadFsEquil_def (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) :
    subquadFsEquil d m κ x₀ = fsProfile d m κ (subquadFsLam d m κ) (subquadFsS d m κ) x₀ := by rfl

/-- Pointwise evaluation of `subquadFsEquil`. -/
@[simp]
theorem subquadFsEquil_apply (d : ℕ) (m κ : ℝ) (x₀ x : UnitSphere d) :
    subquadFsEquil d m κ x₀ x =
      fsProfile d m κ (subquadFsLam d m κ) (subquadFsS d m κ) x₀ x := by rfl

private lemma inv_mem_Ico_of_mem_Ioc {d : ℕ} {m κ : ℝ} (hm1 : 1 < m)
    (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) :
    κ⁻¹ ∈ Ico (kappa2 d m)⁻¹ (kappa1 d m)⁻¹ := by
  have hk1 : 0 < kappa1 d m := kappa1_pos (by linarith)
  have hκ0 : 0 < κ := hk1.trans hκ.1
  exact ⟨inv_anti₀ hκ0 hκ.2, inv_strictAnti₀ hk1 hκ.1⟩

/-- For $d \ge 1$ and $1 < m < 2$, `transitionH d m` maps $(-\infty, -1]$ bijectively onto
$[\kappa_2^{-1}, \kappa_1^{-1})$. -/
theorem bijOn_transitionH_subquad {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    BijOn (transitionH d m) (Iic (-1)) (Ico (kappa2 d m)⁻¹ (kappa1 d m)⁻¹) := by
  have hanti := strictAntiOn_transitionH hd hm1 hm2
  refine ⟨fun η hη ↦ ⟨?_, ?_⟩, hanti.injOn, fun y hy ↦ ?_⟩
  · rw [kappa2_def, inv_inv]
    exact hanti.antitoneOn hη le_rfl hη
  · have hlt : transitionH d m η < transitionH d m (η - 1) :=
      hanti (mem_Iic.mpr (by linarith [mem_Iic.mp hη])) hη (by linarith)
    have hle : transitionH d m (η - 1) ≤ (kappa1 d m)⁻¹ := by
      refine ge_of_tendsto (tendsto_transitionH_atBot hd hm1) ?_
      filter_upwards [Iic_mem_atBot (η - 1)] with t ht
      exact hanti.antitoneOn (mem_Iic.mpr (by linarith [mem_Iic.mp ht, mem_Iic.mp hη]))
        (mem_Iic.mpr (by linarith [mem_Iic.mp hη])) ht
    exact hlt.trans_le hle
  · rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · exact ⟨-1, le_rfl, by rw [kappa2_def, inv_inv]⟩
    · obtain ⟨η₀, hη₀_le, hη₀_gt⟩ := ((eventually_le_atBot (-1)).and
        ((tendsto_transitionH_atBot hd hm1).eventually (Ioi_mem_nhds hy.2))).exists
      have hmem : y ∈ Icc (transitionH d m (-1)) (transitionH d m η₀) := by
        rw [← inv_inv (transitionH d m (-1)), ← kappa2_def]
        exact ⟨hgt.le, hη₀_gt.le⟩
      obtain ⟨η, hη_Icc, hη_eq⟩ := intermediate_value_Icc' hη₀_le
        ((continuousOn_transitionH hm1).mono Icc_subset_Iic_self) hmem
      exact ⟨η, hη_Icc.2, hη_eq⟩

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \in (\kappa_1, \kappa_2]$, `subquadEta d m κ ≤ -1`. -/
theorem subquadEta_le_neg_one {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) : subquadEta d m κ ≤ -1 :=
  Function.invFunOn_mem ((bijOn_transitionH_subquad hd hm1 hm2).surjOn
    (inv_mem_Ico_of_mem_Ioc hm1 hκ))

/-- Right-inverse identity `transitionH d m (subquadEta d m κ) = κ⁻¹` on $(\kappa_1, \kappa_2]$. -/
@[simp]
theorem transitionH_subquadEta {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) : transitionH d m (subquadEta d m κ) = κ⁻¹ :=
  Function.invFunOn_eq ((bijOn_transitionH_subquad hd hm1 hm2).surjOn
    (inv_mem_Ico_of_mem_Ioc hm1 hκ))

/-- Left-inverse identity `subquadEta d m (transitionH d m η)⁻¹ = η` on $(-\infty, -1]$. -/
theorem subquadEta_inv_transitionH {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hη : η ≤ -1) : subquadEta d m (transitionH d m η)⁻¹ = η := by
  rw [subquadEta_def, inv_inv]
  exact (bijOn_transitionH_subquad hd hm1 hm2).invOn_invFunOn.1 hη

/-- Uniqueness characterization of `subquadEta d m κ` on $(-\infty, -1]$. -/
theorem eq_subquadEta_iff {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) (hη : η ≤ -1) :
    η = subquadEta d m κ ↔ transitionH d m η = κ⁻¹ := by
  refine ⟨fun h ↦ h ▸ transitionH_subquadEta hd hm1 hm2 hκ, fun h ↦ ?_⟩
  rw [subquadEta_def, ← h]
  exact ((bijOn_transitionH_subquad hd hm1 hm2).invOn_invFunOn.1 hη).symm

/-- At $\kappa = \kappa_2$, `subquadEta` evaluates to $-1$. -/
@[simp]
theorem subquadEta_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    subquadEta d m (kappa2 d m) = -1 := by
  rw [kappa2_def]
  exact subquadEta_inv_transitionH hd hm1 hm2 le_rfl

/-- For $d \ge 1$ and $1 < m < 2$, `subquadEta d m` is strictly increasing on
$(\kappa_1, \kappa_2]$. -/
theorem strictMonoOn_subquadEta {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    StrictMonoOn (subquadEta d m) (Ioc (kappa1 d m) (kappa2 d m)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  by_contra hnot
  have hanti := (strictAntiOn_transitionH hd hm1 hm2).antitoneOn
    (subquadEta_le_neg_one hd hm1 hm2 hκ₂) (subquadEta_le_neg_one hd hm1 hm2 hκ₁)
    (le_of_not_gt hnot)
  rw [transitionH_subquadEta hd hm1 hm2 hκ₁, transitionH_subquadEta hd hm1 hm2 hκ₂] at hanti
  have hk₁0 : 0 < κ₁ := (kappa1_pos (by linarith)).trans hκ₁.1
  exact not_lt_of_ge hanti (inv_strictAnti₀ hk₁0 hlt)

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \in (\kappa_1, \kappa_2)$, `subquadEta d m κ < -1`. -/
theorem subquadEta_lt_neg_one {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) : subquadEta d m κ < -1 := by
  simpa only [subquadEta_kappa2 hd hm1 hm2] using
    strictMonoOn_subquadEta hd hm1 hm2 ⟨hκ.1, hκ.2.le⟩ ⟨kappa1_lt_kappa2 hd hm1 hm2, le_rfl⟩ hκ.2

/-- As $\kappa \to \kappa_1^+$, `subquadEta d m κ` diverges to $-\infty$. -/
theorem tendsto_subquadEta_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    Tendsto (subquadEta d m) (𝓝[>] kappa1 d m) atBot := by
  rw [tendsto_atBot]
  intro B
  let ηB := min B (-1) - 1
  have hηB_lt : ηB < -1 := by dsimp [ηB]; linarith [min_le_right B (-1)]
  have hH_mem := (bijOn_transitionH_subquad hd hm1 hm2).mapsTo hηB_lt.le
  have hH_pos : 0 < transitionH d m ηB := transitionH_pos hd hm1 hηB_lt.le
  let κB := (transitionH d m ηB)⁻¹
  have hκB_gt : kappa1 d m < κB := by
    simpa only [κB, inv_inv] using inv_strictAnti₀ hH_pos hH_mem.2
  have hκB_le : κB ≤ kappa2 d m := by
    have hk2_inv : 0 < (kappa2 d m)⁻¹ := inv_pos.mpr (kappa2_pos hd hm1)
    simpa only [κB, inv_inv] using inv_anti₀ hk2_inv hH_mem.1
  filter_upwards [Ioo_mem_nhdsGT hκB_gt] with κ hκ
  have hlt := strictMonoOn_subquadEta hd hm1 hm2 ⟨hκ.1, hκ.2.le.trans hκB_le⟩ ⟨hκB_gt, hκB_le⟩ hκ.2
  rw [subquadEta_inv_transitionH hd hm1 hm2 hηB_lt.le] at hlt
  dsimp [ηB] at hlt
  linarith [min_le_left B (-1)]

/-! ### Bifurcation limit at $\kappa = \kappa_1^+$ -/

/-- As $\kappa \to \kappa_1^+$, the full-support center-of-mass norm $s_\kappa$ vanishes. -/
theorem tendsto_subquadFsS_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    Tendsto (subquadFsS d m) (𝓝[>] kappa1 d m) (𝓝 0) :=
  (tendsto_fsCenterRatio_atBot (d := d) (m := m)).comp
    (tendsto_subquadEta_nhdsGT_kappa1 hd hm1 hm2)

private lemma fsProfile_const_rpow_lambdaUni {d : ℕ} {m : ℝ} (hm : 1 < m) :
    ((m - 1) / m) ^ (1 / (m - 1)) * lambdaUni d m ^ (1 / (m - 1)) =
      1 / TauCeti.roundSphereVolume d := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hV := TauCeti.roundSphereVolume_pos d
  have hlu : 0 ≤ lambdaUni d m := by rw [lambdaUni_def]; positivity
  rw [← Real.mul_rpow (div_nonneg hm1.le hm0.le) hlu, lambdaUni_def]
  have hprod : ((m - 1) / m) * (m / (m - 1) * (1 / TauCeti.roundSphereVolume d ^ (m - 1))) =
      ((TauCeti.roundSphereVolume d)⁻¹) ^ (m - 1) := by
    rw [Real.inv_rpow hV.le, one_div]
    field_simp [hm1.ne', hm0.ne']
  rw [hprod, ← Real.rpow_mul (inv_nonneg.mpr hV.le), mul_one_div_cancel hm1.ne',
    Real.rpow_one, one_div]

private lemma abs_subquadFsLam_sub_lambdaUni_le {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) :
    |subquadFsLam d m κ - lambdaUni d m| ≤ κ * subquadFsS d m κ := by
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
  have hm0 : 0 < m := by linarith
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr hm1_pos
  have hκ0 : 0 < κ := (kappa1_pos hm0).trans hκ.1
  have hη : subquadEta d m κ ≤ -1 := subquadEta_le_neg_one hd hm1 hm2 hκ
  have hH : transitionH d m (subquadEta d m κ) = κ⁻¹ := transitionH_subquadEta hd hm1 hm2 hκ
  have hs_pos : 0 < subquadFsS d m κ := (fsCenterRatio_mem_Ioo hm1 hη).1
  have hks_pos : 0 < κ * subquadFsS d m κ := mul_pos hκ0 hs_pos
  have hlam_ge : κ * subquadFsS d m κ ≤ subquadFsLam d m κ := by
    rw [subquadFsLam_def]; nlinarith
  set x₀ := defaultPole d
  set ρ := subquadFsEquil d m κ x₀
  have hprob : IsProbDensity d ρ :=
    isProbDensity_fsProfile_of_transitionH hd hm1 hκ0 hη hH x₀
  rcases isProbDensity_iff.mp hprob with ⟨hρ_int, -, hρ_mass⟩
  set c : ℝ := ((m - 1) / m) ^ (1 / (m - 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hm1_pos hm0) _
  have hV_pos : 0 < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  have hlu_pos : 0 < lambdaUni d m := by rw [lambdaUni_def]; positivity
  have hlow_pt : ∀ x : UnitSphere d,
      c * (subquadFsLam d m κ - κ * subquadFsS d m κ) ^ (1 / (m - 1)) ≤ ρ x := fun x ↦ by
    dsimp only [ρ]
    rw [subquadFsEquil_apply, fsProfile_apply]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    exact Real.rpow_le_rpow (sub_nonneg.mpr hlam_ge)
      (by nlinarith [Real.neg_one_le_cos (colatitude x₀ x)]) hα.le
  have hhigh_pt : ∀ x : UnitSphere d,
      ρ x ≤ c * (subquadFsLam d m κ + κ * subquadFsS d m κ) ^ (1 / (m - 1)) := fun x ↦ by
    dsimp only [ρ]
    rw [subquadFsEquil_apply, fsProfile_apply]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    exact Real.rpow_le_rpow (by nlinarith [Real.neg_one_le_cos (colatitude x₀ x)])
      (by nlinarith [Real.cos_le_one (colatitude x₀ x)]) hα.le
  have hlow_int := integral_mono (integrable_const _) hρ_int hlow_pt
  have hhigh_int := integral_mono hρ_int (integrable_const _) hhigh_pt
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul, hρ_mass] at hlow_int hhigh_int
  have hunit : TauCeti.roundSphereVolume d * (c * lambdaUni d m ^ (1 / (m - 1))) = 1 := by
    dsimp only [c]
    rw [fsProfile_const_rpow_lambdaUni hm1, one_div, mul_inv_cancel₀ hV_pos.ne']
  have hr1 : (subquadFsLam d m κ - κ * subquadFsS d m κ) ^ (1 / (m - 1)) ≤
      lambdaUni d m ^ (1 / (m - 1)) :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left (hlow_int.trans_eq hunit.symm) hV_pos) hc_pos
  have hr2 : lambdaUni d m ^ (1 / (m - 1)) ≤
      (subquadFsLam d m κ + κ * subquadFsS d m κ) ^ (1 / (m - 1)) :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left (hunit.trans_le hhigh_int) hV_pos) hc_pos
  have h1 : subquadFsLam d m κ - κ * subquadFsS d m κ ≤ lambdaUni d m :=
    (Real.rpow_le_rpow_iff (sub_nonneg.mpr hlam_ge) hlu_pos.le hα).mp hr1
  have h2 : lambdaUni d m ≤ subquadFsLam d m κ + κ * subquadFsS d m κ :=
    (Real.rpow_le_rpow_iff hlu_pos.le (by linarith) hα).mp hr2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- As $\kappa \to \kappa_1^+$, the Euler-Lagrange constant $\lambda_\kappa$ converges to
$\lambda_{\mathrm{uni}}$. -/
theorem tendsto_subquadFsLam_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) : Tendsto (subquadFsLam d m) (𝓝[>] kappa1 d m) (𝓝 (lambdaUni d m)) := by
  have hid : Tendsto (fun κ : ℝ ↦ κ) (𝓝[>] kappa1 d m) (𝓝 (kappa1 d m)) :=
    continuousWithinAt_id.tendsto
  have hks0 : Tendsto (fun κ ↦ κ * subquadFsS d m κ) (𝓝[>] kappa1 d m) (𝓝 0) := by
    simpa only [mul_zero] using hid.mul (tendsto_subquadFsS_nhdsGT_kappa1 hd hm1 hm2)
  have hlow : Tendsto (fun κ ↦ lambdaUni d m - κ * subquadFsS d m κ) (𝓝[>] kappa1 d m)
      (𝓝 (lambdaUni d m)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hks0
  have hhigh : Tendsto (fun κ ↦ lambdaUni d m + κ * subquadFsS d m κ) (𝓝[>] kappa1 d m)
      (𝓝 (lambdaUni d m)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hks0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT (kappa1_lt_kappa2 hd hm1 hm2)] with κ hκ
  · linarith [(abs_le.mp (abs_subquadFsLam_sub_lambdaUni_le hd hm1 hm2 ⟨hκ.1, hκ.2.le⟩)).1]
  · linarith [(abs_le.mp (abs_subquadFsLam_sub_lambdaUni_le hd hm1 hm2 ⟨hκ.1, hκ.2.le⟩)).2]

/-- As $\kappa \to \kappa_1^+$, the full-support equilibrium $\rho_\kappa$ converges uniformly on
$\mathbb{S}^d$ to the uniform distribution $\rho_{\mathrm{uni}}$. -/
theorem tendsto_subquadFsEquil_uniform_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (x₀ : UnitSphere d) :
    TendstoUniformly (fun κ ↦ subquadFsEquil d m κ x₀) (uniformDensity d) (𝓝[>] kappa1 d m) := by
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr hm1_pos
  let g : ℝ → ℝ := fun u ↦ ((m - 1) / m) ^ (1 / (m - 1)) * u ^ (1 / (m - 1))
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_rpow_const hα.le)
  have hg_uni : g (lambdaUni d m) = 1 / TauCeti.roundSphereVolume d :=
    fsProfile_const_rpow_lambdaUni hm1
  have hid : Tendsto (fun κ : ℝ ↦ κ) (𝓝[>] kappa1 d m) (𝓝 (kappa1 d m)) :=
    continuousWithinAt_id.tendsto
  have h2ks0 : Tendsto (fun κ ↦ 2 * (κ * subquadFsS d m κ)) (𝓝[>] kappa1 d m) (𝓝 0) := by
    simpa only [mul_zero] using
      (hid.mul (tendsto_subquadFsS_nhdsGT_kappa1 hd hm1 hm2)).const_mul 2
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := lambdaUni d m))
    ε hε
  filter_upwards [Ioo_mem_nhdsGT (kappa1_lt_kappa2 hd hm1 hm2),
    h2ks0.eventually (Iio_mem_nhds hδ)] with κ hκ hsmall x
  have hκ_mem : κ ∈ Ioc (kappa1 d m) (kappa2 d m) := ⟨hκ.1, hκ.2.le⟩
  have hκ0 : 0 < κ := (kappa1_pos (by linarith)).trans hκ.1
  have hs0 : 0 < subquadFsS d m κ :=
    (fsCenterRatio_mem_Ioo hm1 (subquadEta_le_neg_one hd hm1 hm2 hκ_mem)).1
  have hdist_arg : dist (subquadFsLam d m κ + κ * subquadFsS d m κ * Real.cos (colatitude x₀ x))
      (lambdaUni d m) < δ := by
    rw [Real.dist_eq]
    have htri := abs_add_le (subquadFsLam d m κ - lambdaUni d m)
      (κ * subquadFsS d m κ * Real.cos (colatitude x₀ x))
    have hrew : subquadFsLam d m κ + κ * subquadFsS d m κ * Real.cos (colatitude x₀ x) -
        lambdaUni d m = (subquadFsLam d m κ - lambdaUni d m) +
          κ * subquadFsS d m κ * Real.cos (colatitude x₀ x) := by ring
    have hcos_bd : |κ * subquadFsS d m κ * Real.cos (colatitude x₀ x)| ≤ κ * subquadFsS d m κ := by
      rw [abs_mul, abs_of_pos (mul_pos hκ0 hs0)]
      exact mul_le_of_le_one_right (mul_pos hκ0 hs0).le (Real.abs_cos_le_one _)
    have hlam_bd := abs_subquadFsLam_sub_lambdaUni_le hd hm1 hm2 hκ_mem
    rw [hrew]; linarith
  rw [dist_comm, subquadFsEquil_apply, fsProfile_apply, uniformDensity_apply, ← hg_uni]
  exact hδ_prop hdist_arg

/-! ### Cap-supported inverse branch on $[\kappa_2, \infty)$ -/

/-- Inverse cap radius $\phi_\kappa \in (0, \pi]$ solving $F(\phi_\kappa) = \kappa^{-1}$ for
$1 < m < 2$ and $\kappa \ge \kappa_2$. -/
def subquadPhi (d : ℕ) (m κ : ℝ) : ℝ :=
  Function.invFunOn (transitionF d m) (Ioc 0 Real.pi) κ⁻¹

/-- Definitional unfolding of `subquadPhi`. -/
theorem subquadPhi_def (d : ℕ) (m κ : ℝ) :
    subquadPhi d m κ = Function.invFunOn (transitionF d m) (Ioc 0 Real.pi) κ⁻¹ := by rfl

/-- Center-of-mass norm $s_\kappa = s(\phi_\kappa)$ along the subquadratic cap-supported
branch. -/
def subquadCsS (d : ℕ) (m κ : ℝ) : ℝ :=
  csCenterRatio d m (subquadPhi d m κ)

/-- Definitional unfolding of `subquadCsS`. -/
theorem subquadCsS_def (d : ℕ) (m κ : ℝ) :
    subquadCsS d m κ = csCenterRatio d m (subquadPhi d m κ) := by rfl

/-- Euler-Lagrange multiplier $\lambda_\kappa = -\kappa s_\kappa \cos\phi_\kappa$ along the
subquadratic cap-supported branch. -/
def subquadCsLam (d : ℕ) (m κ : ℝ) : ℝ :=
  -κ * subquadCsS d m κ * Real.cos (subquadPhi d m κ)

/-- Definitional unfolding of `subquadCsLam`. -/
theorem subquadCsLam_def (d : ℕ) (m κ : ℝ) :
    subquadCsLam d m κ = -κ * subquadCsS d m κ * Real.cos (subquadPhi d m κ) := by rfl

/-- Strictly-supported cap equilibrium profile $\rho_\kappa$ centered at pole $x_0 \in \mathbb{S}^d$
for $\kappa \ge \kappa_2$. -/
def subquadCsEquil (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  csProfile d m κ (subquadCsLam d m κ) (subquadCsS d m κ) x₀

/-- Definitional unfolding of `subquadCsEquil`. -/
theorem subquadCsEquil_def (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) :
    subquadCsEquil d m κ x₀ = csProfile d m κ (subquadCsLam d m κ) (subquadCsS d m κ) x₀ := by rfl

/-- Pointwise evaluation of `subquadCsEquil`. -/
@[simp]
theorem subquadCsEquil_apply (d : ℕ) (m κ : ℝ) (x₀ x : UnitSphere d) :
    subquadCsEquil d m κ x₀ x =
      csProfile d m κ (subquadCsLam d m κ) (subquadCsS d m κ) x₀ x := by rfl

/-- Unified non-uniform subquadratic equilibrium profile $\rho_\kappa$ for $\kappa > \kappa_1$:
full-support for $\kappa \le \kappa_2$ and cap-supported for $\kappa > \kappa_2$. -/
def subquadEquil (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  if κ ≤ kappa2 d m then subquadFsEquil d m κ x₀ else subquadCsEquil d m κ x₀

/-- Definitional unfolding of `subquadEquil`. -/
theorem subquadEquil_def (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) :
    subquadEquil d m κ x₀ =
      if κ ≤ kappa2 d m then subquadFsEquil d m κ x₀ else subquadCsEquil d m κ x₀ := by rfl

private lemma inv_mem_Ioc_of_ge_kappa2 {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hκ : kappa2 d m ≤ κ) : κ⁻¹ ∈ Ioc 0 (kappa2 d m)⁻¹ := by
  have hk2 : 0 < kappa2 d m := kappa2_pos hd hm1
  exact ⟨inv_pos.mpr (hk2.trans_le hκ), inv_anti₀ hk2 hκ⟩

/-- For $d \ge 1$ and $1 < m < 2$, `transitionF d m` maps $(0, \pi]$ bijectively onto
$(0, \kappa_2^{-1}]$. -/
theorem bijOn_transitionF_subquad {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    BijOn (transitionF d m) (Ioc 0 Real.pi) (Ioc 0 (kappa2 d m)⁻¹) := by
  have hmono := strictMonoOn_transitionF hd hm1 hm2
  have hpi : Real.pi ∈ Ioc 0 Real.pi := ⟨Real.pi_pos, le_rfl⟩
  refine ⟨fun φ hφ ↦ ⟨transitionF_pos hd hm1 hφ, ?_⟩, hmono.injOn, fun y hy ↦ ?_⟩
  · rw [kappa2_def, inv_inv, ← transitionF_pi]
    exact hmono.monotoneOn hφ hpi hφ.2
  · rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · exact ⟨Real.pi, hpi, by rw [transitionF_pi, kappa2_def, inv_inv]⟩
    · obtain ⟨φ₀, hφ₀_mem, hφ₀_lt⟩ :=
        ((show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 Real.pi from Ioo_mem_nhdsGT Real.pi_pos).and
          ((tendsto_transitionF_nhdsGT_zero hd hm1).eventually (Iio_mem_nhds hy.1))).exists
      have hmem : y ∈ Icc (transitionF d m φ₀) (transitionF d m Real.pi) := by
        rw [transitionF_pi, ← inv_inv (transitionH d m (-1)), ← kappa2_def]
        exact ⟨hφ₀_lt.le, hlt.le⟩
      obtain ⟨φ, hφ_Icc, hφ_eq⟩ := intermediate_value_Icc hφ₀_mem.2.le
        ((continuousOn_transitionF hd hm1).mono fun _ hx ↦ ⟨hφ₀_mem.1.trans_le hx.1, hx.2⟩) hmem
      exact ⟨φ, ⟨hφ₀_mem.1.trans_le hφ_Icc.1, hφ_Icc.2⟩, hφ_eq⟩

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \ge \kappa_2$, `subquadPhi d m κ ∈ (0, \pi]`. -/
theorem subquadPhi_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m ≤ κ) : subquadPhi d m κ ∈ Ioc 0 Real.pi :=
  Function.invFunOn_mem ((bijOn_transitionF_subquad hd hm1 hm2).surjOn
    (inv_mem_Ioc_of_ge_kappa2 hd hm1 hκ))

/-- Right-inverse identity `transitionF d m (subquadPhi d m κ) = κ⁻¹` on $[\kappa_2, \infty)$. -/
@[simp]
theorem transitionF_subquadPhi {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m ≤ κ) : transitionF d m (subquadPhi d m κ) = κ⁻¹ :=
  Function.invFunOn_eq ((bijOn_transitionF_subquad hd hm1 hm2).surjOn
    (inv_mem_Ioc_of_ge_kappa2 hd hm1 hκ))

/-- Left-inverse identity `subquadPhi d m (transitionF d m φ)⁻¹ = φ` on $(0, \pi]$. -/
theorem subquadPhi_inv_transitionF {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hφ : φ ∈ Ioc 0 Real.pi) : subquadPhi d m (transitionF d m φ)⁻¹ = φ := by
  rw [subquadPhi_def, inv_inv]
  exact (bijOn_transitionF_subquad hd hm1 hm2).invOn_invFunOn.1 hφ

/-- Uniqueness characterization of `subquadPhi d m κ` on $(0, \pi]$. -/
theorem eq_subquadPhi_iff {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m ≤ κ) (hφ : φ ∈ Ioc 0 Real.pi) :
    φ = subquadPhi d m κ ↔ transitionF d m φ = κ⁻¹ := by
  refine ⟨fun h ↦ h ▸ transitionF_subquadPhi hd hm1 hm2 hκ, fun h ↦ ?_⟩
  rw [subquadPhi_def, ← h]
  exact ((bijOn_transitionF_subquad hd hm1 hm2).invOn_invFunOn.1 hφ).symm

/-- At $\kappa = \kappa_2$, `subquadPhi` evaluates to $\pi$. -/
@[simp]
theorem subquadPhi_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    subquadPhi d m (kappa2 d m) = Real.pi := by
  rw [kappa2_def, ← transitionF_pi]
  exact subquadPhi_inv_transitionF hd hm1 hm2 ⟨Real.pi_pos, le_rfl⟩

/-- For $d \ge 1$ and $1 < m < 2$, `subquadPhi d m` is strictly decreasing on
$[\kappa_2, \infty)$. -/
theorem strictAntiOn_subquadPhi {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    StrictAntiOn (subquadPhi d m) (Ici (kappa2 d m)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  by_contra hnot
  have hmono := (strictMonoOn_transitionF hd hm1 hm2).monotoneOn
    (subquadPhi_mem_Ioc hd hm1 hm2 hκ₁) (subquadPhi_mem_Ioc hd hm1 hm2 hκ₂) (le_of_not_gt hnot)
  rw [transitionF_subquadPhi hd hm1 hm2 hκ₁, transitionF_subquadPhi hd hm1 hm2 hκ₂] at hmono
  have hk₁0 : 0 < κ₁ := (kappa2_pos hd hm1).trans_le hκ₁
  exact not_lt_of_ge hmono (inv_strictAnti₀ hk₁0 hlt)

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa > \kappa_2$, `subquadPhi d m κ ∈ (0, \pi)`. -/
theorem subquadPhi_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m < κ) : subquadPhi d m κ ∈ Ioo 0 Real.pi :=
  ⟨(subquadPhi_mem_Ioc hd hm1 hm2 hκ.le).1, by
    simpa only [subquadPhi_kappa2 hd hm1 hm2] using
      strictAntiOn_subquadPhi hd hm1 hm2 le_rfl hκ.le hκ⟩

/-- As $\kappa \to +\infty$, the cap radius `subquadPhi d m κ` converges to $0$. -/
theorem tendsto_subquadPhi_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    Tendsto (subquadPhi d m) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ici_mem_atTop (kappa2 d m)] with κ hκ
    exact ha.trans (subquadPhi_mem_Ioc hd hm1 hm2 hκ).1
  · let φb := min (b / 2) (Real.pi / 2)
    have hφb : φb ∈ Ioc 0 Real.pi := ⟨lt_min (half_pos hb) (half_pos Real.pi_pos),
      (min_le_right _ _).trans (by linarith [Real.pi_pos])⟩
    have hF_mem := (bijOn_transitionF_subquad hd hm1 hm2).mapsTo hφb
    let κb := (transitionF d m φb)⁻¹
    have hκb_ge : kappa2 d m ≤ κb := by
      have hk2_inv : 0 < (kappa2 d m)⁻¹ := inv_pos.mpr (kappa2_pos hd hm1)
      simpa only [κb, inv_inv] using inv_anti₀ hF_mem.1 hF_mem.2
    filter_upwards [Ioi_mem_atTop κb] with κ hκ
    have hlt := strictAntiOn_subquadPhi hd hm1 hm2 hκb_ge (hκb_ge.trans (mem_Ioi.mp hκ).le) hκ
    rw [subquadPhi_inv_transitionF hd hm1 hm2 hφb] at hlt
    exact hlt.trans_le ((min_le_left _ _).trans (by linarith))

/-- At the critical transition $\kappa = \kappa_2$, the full-support and cap-supported equilibrium
branches coincide identically. -/
theorem subquadFsEquil_kappa2_eq_csEquil {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (x₀ : UnitSphere d) :
    subquadFsEquil d m (kappa2 d m) x₀ = subquadCsEquil d m (kappa2 d m) x₀ := by
  have hs_eq : subquadFsS d m (kappa2 d m) = subquadCsS d m (kappa2 d m) := by
    rw [subquadFsS_def, subquadCsS_def, subquadEta_kappa2 hd hm1 hm2, subquadPhi_kappa2 hd hm1 hm2,
      csCenterRatio_pi]
  have hlam_eq : subquadFsLam d m (kappa2 d m) = subquadCsLam d m (kappa2 d m) := by
    rw [subquadFsLam_def, subquadCsLam_def, subquadEta_kappa2 hd hm1 hm2,
      subquadPhi_kappa2 hd hm1 hm2, Real.cos_pi, hs_eq]
  have hks_pos : 0 < kappa2 d m * subquadCsS d m (kappa2 d m) := by
    rw [subquadCsS_def, subquadPhi_kappa2 hd hm1 hm2]
    exact mul_pos (kappa2_pos hd hm1) (csCenterRatio_mem_Ioo hd hm1 ⟨Real.pi_pos, le_rfl⟩).1
  have hdiv : -subquadCsLam d m (kappa2 d m) / (kappa2 d m * subquadCsS d m (kappa2 d m)) = -1 := by
    rw [subquadCsLam_def, subquadPhi_kappa2 hd hm1 hm2, Real.cos_pi]
    have hrew : -(-kappa2 d m * subquadCsS d m (kappa2 d m) * -1) =
        -(kappa2 d m * subquadCsS d m (kappa2 d m)) := by ring
    rw [hrew, neg_div, div_self hks_pos.ne']
  ext x
  have hcol := colatitude_mem_Icc x₀ x
  rw [subquadFsEquil_apply, subquadCsEquil_apply, fsProfile_apply, csProfile_apply,
    hdiv, Real.arccos_neg_one, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcol.1, hcol.2⟩ h,
    hs_eq, hlam_eq]

/-! ### Canonical-profile bridge and classification of subquadratic equilibria -/

private lemma canonicalProfile_subquadFsS {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) (x₀ : UnitSphere d) :
    let s := subquadFsS d m κ
    s ∈ Ioc 0 (criticalS d m) ∧ effectiveKappa d m s = κ ∧
      canonicalProfile d m s x₀ = subquadFsEquil d m κ x₀ := by
  intro s
  have hη : subquadEta d m κ ≤ -1 := subquadEta_le_neg_one hd hm1 hm2 hκ
  have hs_mem : s ∈ Ioc 0 (criticalS d m) := (bijOn_fsCenterRatio (d := d) hm1).mapsTo hη
  have hη_s : fsEtaOfS d m s = subquadEta d m κ := fsEtaOfS_fsCenterRatio hm1 hη
  have heff : effectiveKappa d m s = κ := by
    rw [effectiveKappa_of_mem_Ioc hs_mem, hη_s, transitionH_subquadEta hd hm1 hm2 hκ, inv_inv]
  have hlam : canonicalLambda d m s = subquadFsLam d m κ := by
    rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_mem.1),
      ite_eq_left_iff.mpr fun h ↦ absurd hs_mem.2 h, heff, hη_s, subquadFsLam_def]
  refine ⟨hs_mem, heff, ?_⟩
  rw [canonicalProfile_eq_fsProfile hd hm1 hs_mem x₀, heff, hlam, subquadFsEquil_def]

private lemma canonicalProfile_subquadCsS {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m ≤ κ) (x₀ : UnitSphere d) :
    let s := subquadCsS d m κ
    s ∈ Ico (criticalS d m) 1 ∧ effectiveKappa d m s = κ ∧
      canonicalProfile d m s x₀ = subquadCsEquil d m κ x₀ := by
  intro s
  have hφ : subquadPhi d m κ ∈ Ioc 0 Real.pi := subquadPhi_mem_Ioc hd hm1 hm2 hκ
  have hs_mem : s ∈ Ico (criticalS d m) 1 := (bijOn_csCenterRatio hd hm1).mapsTo hφ
  have hφ_s : csPhiOfS d m s = subquadPhi d m κ := csPhiOfS_csCenterRatio hd hm1 hφ
  have heff : effectiveKappa d m s = κ := by
    rw [effectiveKappa_of_mem_Ico hd hm1 hs_mem, hφ_s, transitionF_subquadPhi hd hm1 hm2 hκ,
      inv_inv]
  have hsc := criticalS_mem_Ioo (d := d) hm1
  have hlam : canonicalLambda d m s = subquadCsLam d m κ := by
    rcases eq_or_lt_of_le hs_mem.1 with hsc_eq | hsc_lt
    · have hκ_eq : κ = kappa2 d m := by
        rw [← heff, ← hsc_eq, effectiveKappa_criticalS hm1]
      rw [← hsc_eq, canonicalLambda_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsc.1),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, effectiveKappa_criticalS hm1,
        fsEtaOfS_criticalS hm1, subquadCsLam_def, hκ_eq, subquadPhi_kappa2 hd hm1 hm2, Real.cos_pi,
        subquadCsS_def, subquadPhi_kappa2 hd hm1 hm2, csCenterRatio_pi, criticalS_def]
    · rw [canonicalLambda_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hsc.1.trans hsc_lt)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsc_lt), heff, hφ_s, subquadCsLam_def]
  refine ⟨hs_mem, heff, ?_⟩
  rw [canonicalProfile_eq_csProfile hd hm1 hs_mem x₀, heff, hlam, subquadCsEquil_def]

private lemma effectiveKappa_gt_kappa1_of_subquad {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hs : s ∈ Ioo (0 : ℝ) 1) : kappa1 d m < effectiveKappa d m s := by
  rcases le_or_gt s (criticalS d m) with hsc | hsc
  · have hη := fsEtaOfS_le_neg_one hm1 ⟨hs.1, hsc⟩
    have hH_mem := (bijOn_transitionH_subquad hd hm1 hm2).mapsTo hη
    rw [effectiveKappa_of_mem_Ioc ⟨hs.1, hsc⟩]
    simpa only [inv_inv] using inv_strictAnti₀ (transitionH_pos hd hm1 hη) hH_mem.2
  · have hφ := csPhiOfS_mem_Ioc hd hm1 ⟨hsc.le, hs.2⟩
    have hF_mem := (bijOn_transitionF_subquad hd hm1 hm2).mapsTo hφ
    rw [effectiveKappa_of_mem_Ico hd hm1 ⟨hsc.le, hs.2⟩]
    have hge : kappa2 d m ≤ (transitionF d m (csPhiOfS d m s))⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hF_mem.1 hF_mem.2
    exact (kappa1_lt_kappa2 hd hm1 hm2).trans_le hge

private lemma effectiveKappa_lt_kappa2_of_lt_criticalS {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hs : s ∈ Ioo 0 (criticalS d m)) : effectiveKappa d m s < kappa2 d m := by
  have hη_lt : fsEtaOfS d m s < -1 := by
    simpa only [fsEtaOfS_criticalS hm1] using
      strictMonoOn_fsEtaOfS hm1 ⟨hs.1, hs.2.le⟩ ⟨(criticalS_mem_Ioo hm1).1, le_rfl⟩ hs.2
  have hH_gt : transitionH d m (-1) < transitionH d m (fsEtaOfS d m s) :=
    strictAntiOn_transitionH hd hm1 hm2 hη_lt.le le_rfl hη_lt
  rw [effectiveKappa_of_mem_Ioc ⟨hs.1, hs.2.le⟩, kappa2_def]
  exact inv_strictAnti₀ (transitionH_pos hd hm1 le_rfl) hH_gt

private lemma kappa2_lt_effectiveKappa_of_gt_criticalS {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hs : s ∈ Ioo (criticalS d m) 1) : kappa2 d m < effectiveKappa d m s := by
  have hφ := csPhiOfS_mem_Ioo hd hm1 hs
  have hF_lt : transitionF d m (csPhiOfS d m s) < transitionF d m Real.pi :=
    strictMonoOn_transitionF hd hm1 hm2 ⟨hφ.1, hφ.2.le⟩ ⟨Real.pi_pos, le_rfl⟩ hφ.2
  rw [effectiveKappa_of_mem_Ico hd hm1 ⟨hs.1.le, hs.2⟩, kappa2_def, ← transitionF_pi]
  exact inv_strictAnti₀ (transitionF_pos hd hm1 ⟨hφ.1, hφ.2.le⟩) hF_lt

/-- For $d \ge 1$, $1 < m < 2$, and $0 \le \kappa \le \kappa_1$, the uniform distribution
$\rho_{\mathrm{uni}}$ is the unique variational equilibrium (up to a.e. equality). -/
theorem isEquilibrium_iff_subquad_le_kappa1 {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ kappa1 d m) {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d m κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d := by
  rw [isEquilibrium_iff_canonicalProfile hd hm1 hκ0]
  refine ⟨fun h ↦ h.elim id fun ⟨s, hs, _, heff, _⟩ ↦ ?_, Or.inl⟩
  have hgt : kappa1 d m < effectiveKappa d m s := effectiveKappa_gt_kappa1_of_subquad hd hm1 hm2 hs
  exact absurd (heff ▸ hgt) (not_lt_of_ge hκ1)

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \in (\kappa_1, \kappa_2]$, `subquadFsEquil d m κ x₀`
is a variational equilibrium. -/
theorem isEquilibrium_subquadFsEquil {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) (x₀ : UnitSphere d) :
    IsEquilibrium d m κ (subquadFsEquil d m κ x₀) := by
  have hκ0 : 0 ≤ κ := ((kappa1_pos (by linarith)).trans hκ.1).le
  obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_subquadFsS hd hm1 hm2 hκ x₀
  rw [isEquilibrium_iff_canonicalProfile hd hm1 hκ0]
  exact Or.inr ⟨subquadFsS d m κ, ⟨hs_mem.1, hs_mem.2.trans_lt (criticalS_mem_Ioo hm1).2⟩, x₀,
    heff, hprof ▸ EventuallyEq.rfl⟩

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \in (\kappa_1, \kappa_2)$, the full-support equilibrium
`subquadFsEquil d m κ x₀` is strictly positive everywhere on $\mathbb{S}^d$. -/
theorem subquadFsEquil_pos {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) (x₀ x : UnitSphere d) :
    0 < subquadFsEquil d m κ x₀ x := by
  have hκ_mem : κ ∈ Ioc (kappa1 d m) (kappa2 d m) := ⟨hκ.1, hκ.2.le⟩
  have hη : subquadEta d m κ < -1 := subquadEta_lt_neg_one hd hm1 hm2 hκ
  have hκ0 : 0 < κ := (kappa1_pos (by linarith)).trans hκ.1
  have hs0 : 0 < subquadFsS d m κ := (fsCenterRatio_mem_Ioo hm1 hη.le).1
  have harg : 0 < subquadFsLam d m κ + κ * subquadFsS d m κ * Real.cos (colatitude x₀ x) := by
    rw [subquadFsLam_def]
    have hcos : -1 ≤ Real.cos (colatitude x₀ x) := Real.neg_one_le_cos _
    have : 0 < κ * subquadFsS d m κ * (Real.cos (colatitude x₀ x) - subquadEta d m κ) :=
      mul_pos (mul_pos hκ0 hs0) (by linarith)
    linarith
  rw [subquadFsEquil_apply, fsProfile_apply]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hm1) (by linarith)) _)
    (Real.rpow_pos_of_pos harg _)

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \in (\kappa_1, \kappa_2)$, every variational equilibrium
is a.e. equal either to $\rho_{\mathrm{uni}}$ or to `subquadFsEquil d m κ x₀` for some pole
$x_0 \in \mathbb{S}^d$. -/
theorem isEquilibrium_iff_subquad_Ioo {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d m κ ρ ↔
      ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m κ x₀ := by
  have hκ_mem : κ ∈ Ioc (kappa1 d m) (kappa2 d m) := ⟨hκ.1, hκ.2.le⟩
  have hκ0 : 0 ≤ κ := ((kappa1_pos (by linarith)).trans hκ.1).le
  rw [isEquilibrium_iff_canonicalProfile hd hm1 hκ0]
  refine ⟨Or.imp id fun ⟨s, hs, x₀, heff, hae⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hsc : s ≤ criticalS d m := by
      by_contra hnot
      have hgt := kappa2_lt_effectiveKappa_of_gt_criticalS hd hm1 hm2 ⟨lt_of_not_ge hnot, hs.2⟩
      linarith [hκ.2]
    have hη_eq : fsEtaOfS d m s = subquadEta d m κ := by
      refine (eq_subquadEta_iff hd hm1 hm2 hκ_mem (fsEtaOfS_le_neg_one hm1 ⟨hs.1, hsc⟩)).mpr ?_
      rw [effectiveKappa_of_mem_Ioc ⟨hs.1, hsc⟩] at heff
      rw [← heff, inv_inv]
    have hs_eq : s = subquadFsS d m κ := by
      rw [subquadFsS_def, ← hη_eq, fsCenterRatio_fsEtaOfS hm1 ⟨hs.1, hsc⟩]
    refine ⟨x₀, hae.trans ?_⟩
    rw [hs_eq, (canonicalProfile_subquadFsS hd hm1 hm2 hκ_mem x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_subquadFsS hd hm1 hm2 hκ_mem x₀
      exact Or.inr ⟨subquadFsS d m κ, ⟨hs_mem.1, hs_mem.2.trans_lt (criticalS_mem_Ioo hm1).2⟩,
        x₀, heff, hprof ▸ hae⟩

/-- For $d \ge 1$ and $1 < m < 2$, every variational equilibrium at $\kappa = \kappa_2$ is a.e.
equal either to $\rho_{\mathrm{uni}}$ or to `subquadFsEquil d m (kappa2 d m) x₀` (equivalently
`subquadCsEquil d m (kappa2 d m) x₀`) for some pole $x_0 \in \mathbb{S}^d$. -/
theorem isEquilibrium_iff_subquad_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d m (kappa2 d m) ρ ↔
      ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m (kappa2 d m) x₀ := by
  have hk2_mem : kappa2 d m ∈ Ioc (kappa1 d m) (kappa2 d m) :=
    ⟨kappa1_lt_kappa2 hd hm1 hm2, le_rfl⟩
  have hk2_0 : 0 ≤ kappa2 d m := (kappa2_pos hd hm1).le
  rw [isEquilibrium_iff_canonicalProfile hd hm1 hk2_0]
  refine ⟨Or.imp id fun ⟨s, hs, x₀, heff, hae⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hs_eq : s = criticalS d m := by
      rcases lt_trichotomy s (criticalS d m) with hlt | rfl | hgt
      · exact absurd heff (effectiveKappa_lt_kappa2_of_lt_criticalS hd hm1 hm2 ⟨hs.1, hlt⟩).ne
      · rfl
      · exact absurd heff (kappa2_lt_effectiveKappa_of_gt_criticalS hd hm1 hm2 ⟨hgt, hs.2⟩).ne'
    have hs_fs : subquadFsS d m (kappa2 d m) = criticalS d m := by
      rw [subquadFsS_def, subquadEta_kappa2 hd hm1 hm2, criticalS_def]
    refine ⟨x₀, hae.trans ?_⟩
    rw [hs_eq, ← hs_fs, (canonicalProfile_subquadFsS hd hm1 hm2 hk2_mem x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_subquadFsS hd hm1 hm2 hk2_mem x₀
      exact Or.inr ⟨subquadFsS d m (kappa2 d m),
        ⟨hs_mem.1, hs_mem.2.trans_lt (criticalS_mem_Ioo hm1).2⟩, x₀, heff, hprof ▸ hae⟩

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \ge \kappa_2$, `subquadCsEquil d m κ x₀` is a
variational equilibrium. -/
theorem isEquilibrium_subquadCsEquil {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m ≤ κ) (x₀ : UnitSphere d) :
    IsEquilibrium d m κ (subquadCsEquil d m κ x₀) := by
  have hκ0 : 0 ≤ κ := (kappa2_pos hd hm1).le.trans hκ
  obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_subquadCsS hd hm1 hm2 hκ x₀
  rw [isEquilibrium_iff_canonicalProfile hd hm1 hκ0]
  exact Or.inr ⟨subquadCsS d m κ, ⟨(criticalS_mem_Ioo hm1).1.trans_le hs_mem.1, hs_mem.2⟩, x₀,
    heff, hprof ▸ EventuallyEq.rfl⟩

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa > \kappa_2$, the cap-supported equilibrium
`subquadCsEquil d m κ x₀` has support strictly contained in $\mathbb{S}^d$. -/
theorem support_subquadCsEquil_ssubset_univ {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m < κ) (x₀ : UnitSphere d) :
    Function.support (subquadCsEquil d m κ x₀) ⊂ Set.univ := by
  have hφ := subquadPhi_mem_Ioo hd hm1 hm2 hκ
  have hκ0 : 0 < κ := (kappa2_pos hd hm1).trans hκ
  have hs0 : 0 < subquadCsS d m κ := (csCenterRatio_mem_Ioo hd hm1 ⟨hφ.1, hφ.2.le⟩).1
  have hks : 0 < κ * subquadCsS d m κ := mul_pos hκ0 hs0
  have hcos_gt : -1 < Real.cos (subquadPhi d m κ) := by
    have h := Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
    rwa [Real.cos_pi] at h
  have hcos_lt : Real.cos (subquadPhi d m κ) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1
    rwa [Real.cos_zero] at h
  rw [subquadCsEquil_def]
  exact support_csProfile_ssubset_univ hm1 hks
    (by rw [subquadCsLam_def]; nlinarith) (by rw [subquadCsLam_def]; nlinarith) x₀

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa > \kappa_2$, every variational equilibrium is a.e. equal
either to $\rho_{\mathrm{uni}}$ or to `subquadCsEquil d m κ x₀` for some pole
$x_0 \in \mathbb{S}^d$. -/
theorem isEquilibrium_iff_subquad_gt_kappa2 {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m < κ) {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d m κ ρ ↔
      ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadCsEquil d m κ x₀ := by
  have hκ0 : 0 ≤ κ := ((kappa2_pos hd hm1).trans hκ).le
  rw [isEquilibrium_iff_canonicalProfile hd hm1 hκ0]
  refine ⟨Or.imp id fun ⟨s, hs, x₀, heff, hae⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hsc : criticalS d m ≤ s := by
      by_contra hnot
      have hlt := effectiveKappa_lt_kappa2_of_lt_criticalS hd hm1 hm2 ⟨hs.1, lt_of_not_ge hnot⟩
      linarith
    have hφ_eq : csPhiOfS d m s = subquadPhi d m κ := by
      refine (eq_subquadPhi_iff hd hm1 hm2 hκ.le (csPhiOfS_mem_Ioc hd hm1 ⟨hsc, hs.2⟩)).mpr ?_
      rw [effectiveKappa_of_mem_Ico hd hm1 ⟨hsc, hs.2⟩] at heff
      rw [← heff, inv_inv]
    have hs_eq : s = subquadCsS d m κ := by
      rw [subquadCsS_def, ← hφ_eq, csCenterRatio_csPhiOfS hd hm1 ⟨hsc, hs.2⟩]
    refine ⟨x₀, hae.trans ?_⟩
    rw [hs_eq, (canonicalProfile_subquadCsS hd hm1 hm2 hκ.le x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_subquadCsS hd hm1 hm2 hκ.le x₀
      exact Or.inr ⟨subquadCsS d m κ, ⟨(criticalS_mem_Ioo hm1).1.trans_le hs_mem.1, hs_mem.2⟩,
        x₀, heff, hprof ▸ hae⟩

/-- Complete classification of critical interaction thresholds and variational equilibria in the
subquadratic regime $1 < m < 2$ and $d \ge 1$: $\kappa_1 < \kappa_2$, uniqueness of the uniform
equilibrium for $0 \le \kappa \le \kappa_1$, bifurcation of a unique (up to rotation) strictly
positive full-support equilibrium branch on $(\kappa_1, \kappa_2)$ converging uniformly to
$\rho_{\mathrm{uni}}$ as $\kappa \to \kappa_1^+$, continuous transition at $\kappa = \kappa_2$,
and a unique (up to rotation) strictly-supported cap equilibrium branch on $(\kappa_2, \infty)$. -/
theorem prop_bif_mg1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    kappa1 d m < kappa2 d m ∧
      (∀ κ ∈ Icc 0 (kappa1 d m), ∀ ρ : UnitSphere d → ℝ,
        IsEquilibrium d m κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d) ∧
      (∀ x₀ : UnitSphere d,
        TendstoUniformly (fun κ ↦ subquadFsEquil d m κ x₀) (uniformDensity d)
          (𝓝[>] kappa1 d m)) ∧
      (∀ κ ∈ Ioo (kappa1 d m) (kappa2 d m),
        (∀ x₀ x : UnitSphere d, 0 < subquadFsEquil d m κ x₀ x) ∧
        ∀ ρ : UnitSphere d → ℝ, IsEquilibrium d m κ ρ ↔
          ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
            ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m κ x₀) ∧
      ((∀ x₀ : UnitSphere d,
          subquadFsEquil d m (kappa2 d m) x₀ = subquadCsEquil d m (kappa2 d m) x₀) ∧
        ∀ ρ : UnitSphere d → ℝ, IsEquilibrium d m (kappa2 d m) ρ ↔
          ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
            ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m (kappa2 d m) x₀) ∧
      (∀ κ > kappa2 d m,
        (∀ x₀ : UnitSphere d, Function.support (subquadCsEquil d m κ x₀) ⊂ Set.univ) ∧
        ∀ ρ : UnitSphere d → ℝ, IsEquilibrium d m κ ρ ↔
          ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
            ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadCsEquil d m κ x₀) :=
  ⟨kappa1_lt_kappa2 hd hm1 hm2,
   fun _ hκ _ ↦ isEquilibrium_iff_subquad_le_kappa1 hd hm1 hm2 hκ.1 hκ.2,
   fun x₀ ↦ tendsto_subquadFsEquil_uniform_nhdsGT_kappa1 hd hm1 hm2 x₀,
   fun _ hκ ↦ ⟨fun x₀ x ↦ subquadFsEquil_pos hd hm1 hm2 hκ x₀ x,
     fun _ ↦ isEquilibrium_iff_subquad_Ioo hd hm1 hm2 hκ⟩,
   ⟨fun x₀ ↦ subquadFsEquil_kappa2_eq_csEquil hd hm1 hm2 x₀,
     fun _ ↦ isEquilibrium_iff_subquad_kappa2 hd hm1 hm2⟩,
   fun _ hκ ↦ ⟨fun x₀ ↦ support_subquadCsEquil_ssubset_univ hd hm1 hm2 hκ x₀,
     fun _ ↦ isEquilibrium_iff_subquad_gt_kappa2 hd hm1 hm2 hκ⟩⟩

/-- Explicit Gamma-function formula for $\kappa_2(d, m)$, strict log-convexity inequality for its
Gamma ratio factor, lower bound $> 1$ (in particular $\ge 1$), and linear-diffusion divergence
$\lim_{m \to 1^+} \kappa_2(d, m) = +\infty$ for $d \ge 1$. -/
theorem rmk_kappa2 {d : ℕ} (hd : 1 ≤ d) :
    (∀ {m : ℝ}, 1 < m →
      kappa2 d m =
        (m * (1 + (d : ℝ) * (m - 1)) /
            ((m - 1) * (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
              TauCeti.roundSphereVolume d ^ (m - 1))) *
          ((Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ))) /
            (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) *
              Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m - 1)) ∧
    (∀ {m : ℝ}, 1 < m →
      Real.log (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2)) +
          Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) <
        Real.log (Real.Gamma (1 / 2)) + Real.log (Real.Gamma (1 / (m - 1) + (d : ℝ)))) ∧
    (∀ {m : ℝ}, 1 < m →
      1 < ((Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ))) /
        (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) *
          Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m - 1)) ∧
    Tendsto (kappa2 d) (𝓝[>] 1) atTop :=
  ⟨fun hm ↦ kappa2_eq_gamma hd hm,
   fun hm ↦ log_Gamma_ineq_kappa2 hd hm,
   fun hm ↦ one_lt_gamma_ratio_rpow_kappa2 hd hm,
   tendsto_kappa2_nhdsGT_one hd⟩

/-! ### Energy comparison, global minimizers, and general $m > 1$ sign extension -/

/-- Exact energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ along the subquadratic
full-support branch $\kappa \in (\kappa_1, \kappa_2]$. -/
theorem freeEnergy_uniformDensity_sub_subquadFsEquil {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) (x₀ : UnitSphere d) :
    freeEnergy d m κ (uniformDensity d) - freeEnergy d m κ (subquadFsEquil d m κ x₀) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) +
        fsG1 d m (subquadEta d m κ) * fsG2 d m (subquadEta d m κ) := by
  have hκ0 : 0 < κ := (kappa1_pos (by linarith)).trans hκ.1
  rw [subquadFsEquil_def, subquadFsLam_def, subquadFsS_def]
  exact freeEnergy_uniformDensity_sub_fsProfile hd hm1 hκ0
    (subquadEta_le_neg_one hd hm1 hm2 hκ) (transitionH_subquadEta hd hm1 hm2 hκ) x₀

/-- Exact energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ along the subquadratic
cap-supported branch $\kappa \ge \kappa_2$. -/
theorem freeEnergy_uniformDensity_sub_subquadCsEquil {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m ≤ κ) (x₀ : UnitSphere d) :
    freeEnergy d m κ (uniformDensity d) - freeEnergy d m κ (subquadCsEquil d m κ x₀) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) +
        csG1 d m (subquadPhi d m κ) * csG2 d m (subquadPhi d m κ) := by
  have hκ0 : 0 < κ := (kappa2_pos hd hm1).trans_le hκ
  rw [subquadCsEquil_def, subquadCsLam_def, subquadCsS_def]
  exact freeEnergy_uniformDensity_sub_csProfile hd hm1 hκ0
    (subquadPhi_mem_Ioc hd hm1 hm2 hκ) (transitionF_subquadPhi hd hm1 hm2 hκ) x₀

private lemma subquadEquil_eq_fsEquil {d : ℕ} {m κ : ℝ} (hκ : κ ≤ kappa2 d m) (x₀ : UnitSphere d) :
    subquadEquil d m κ x₀ = subquadFsEquil d m κ x₀ := by
  rw [subquadEquil_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h]

private lemma subquadEquil_eq_csEquil {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m ≤ κ) (x₀ : UnitSphere d) :
    subquadEquil d m κ x₀ = subquadCsEquil d m κ x₀ := by
  rcases eq_or_lt_of_le hκ with rfl | hgt
  · rw [subquadEquil_eq_fsEquil le_rfl, subquadFsEquil_kappa2_eq_csEquil hd hm1 hm2 x₀]
  · rw [subquadEquil_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]

/-- For $d \ge 1$ and $1 < m < 2$, the energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$
is strictly increasing in $\kappa$ on $(\kappa_1, \infty)$. -/
theorem strictMonoOn_subquad_energyDiff {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (x₀ : UnitSphere d) :
    StrictMonoOn
      (fun κ ↦ freeEnergy d m κ (uniformDensity d) - freeEnergy d m κ (subquadEquil d m κ x₀))
      (Ioi (kappa1 d m)) := by
  have hfs_mono : StrictMonoOn
      (fun κ ↦ freeEnergy d m κ (uniformDensity d) - freeEnergy d m κ (subquadEquil d m κ x₀))
      (Ioc (kappa1 d m) (kappa2 d m)) := by
    intro κ₁ hκ₁ κ₂ hκ₂ hlt
    dsimp only
    rw [subquadEquil_eq_fsEquil hκ₁.2, subquadEquil_eq_fsEquil hκ₂.2,
      freeEnergy_uniformDensity_sub_subquadFsEquil hd hm1 hm2 hκ₁ x₀,
      freeEnergy_uniformDensity_sub_subquadFsEquil hd hm1 hm2 hκ₂ x₀]
    have hlt' : fsG1 d m (subquadEta d m κ₁) * fsG2 d m (subquadEta d m κ₁) <
        fsG1 d m (subquadEta d m κ₂) * fsG2 d m (subquadEta d m κ₂) :=
      strictMonoOn_fsG1_mul_fsG2 hd hm1 hm2 (subquadEta_le_neg_one hd hm1 hm2 hκ₁)
        (subquadEta_le_neg_one hd hm1 hm2 hκ₂) (strictMonoOn_subquadEta hd hm1 hm2 hκ₁ hκ₂ hlt)
    linarith
  have hcs_mono : StrictMonoOn
      (fun κ ↦ freeEnergy d m κ (uniformDensity d) - freeEnergy d m κ (subquadEquil d m κ x₀))
      (Ici (kappa2 d m)) := by
    intro κ₁ hκ₁ κ₂ hκ₂ hlt
    dsimp only
    rw [subquadEquil_eq_csEquil hd hm1 hm2 hκ₁, subquadEquil_eq_csEquil hd hm1 hm2 hκ₂,
      freeEnergy_uniformDensity_sub_subquadCsEquil hd hm1 hm2 hκ₁ x₀,
      freeEnergy_uniformDensity_sub_subquadCsEquil hd hm1 hm2 hκ₂ x₀]
    have hlt' : csG1 d m (subquadPhi d m κ₁) * csG2 d m (subquadPhi d m κ₁) <
        csG1 d m (subquadPhi d m κ₂) * csG2 d m (subquadPhi d m κ₂) :=
      strictAntiOn_csG1_mul_csG2 hd hm1 hm2 (subquadPhi_mem_Ioc hd hm1 hm2 hκ₂)
        (subquadPhi_mem_Ioc hd hm1 hm2 hκ₁) (strictAntiOn_subquadPhi hd hm1 hm2 hκ₁ hκ₂ hlt)
    linarith
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  rcases le_or_gt κ₂ (kappa2 d m) with h₂ | h₂
  · exact hfs_mono ⟨hκ₁, hlt.le.trans h₂⟩ ⟨hκ₂, h₂⟩ hlt
  · rcases le_or_gt (kappa2 d m) κ₁ with h₁ | h₁
    · exact hcs_mono h₁ (h₁.trans hlt.le) hlt
    · exact (hfs_mono ⟨hκ₁, h₁.le⟩ ⟨kappa1_lt_kappa2 hd hm1 hm2, le_rfl⟩ h₁).trans
        (hcs_mono le_rfl h₂.le h₂)

/-- As $\kappa \to \kappa_1^+$, the energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$
converges to $0$. -/
theorem tendsto_subquad_energyDiff_nhdsGT_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (x₀ : UnitSphere d) :
    Tendsto
      (fun κ ↦ freeEnergy d m κ (uniformDensity d) - freeEnergy d m κ (subquadEquil d m κ x₀))
      (𝓝[>] kappa1 d m) (𝓝 0) := by
  set C := (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1))
  have hlim : Tendsto (fun κ ↦ C + fsG1 d m (subquadEta d m κ) * fsG2 d m (subquadEta d m κ))
      (𝓝[>] kappa1 d m) (𝓝 0) := by
    have hprod := (tendsto_fsG1_mul_fsG2_atBot hd hm1).comp
      (tendsto_subquadEta_nhdsGT_kappa1 hd hm1 hm2)
    have hsum := tendsto_const_nhds (x := C) |>.add hprod
    have hm1_ne : m - 1 ≠ 0 := (sub_pos.mpr hm1).ne'
    have hV_ne : TauCeti.roundSphereVolume d ^ (m - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _).ne'
    have hz : C + -1 / ((m - 1) * TauCeti.roundSphereVolume d ^ (m - 1)) = 0 := by
      dsimp only [C]; field_simp [hm1_ne, hV_ne]; ring
    rwa [hz] at hsum
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (kappa1_lt_kappa2 hd hm1 hm2)] with κ hκ
  rw [subquadEquil_eq_fsEquil hκ.2.le,
    freeEnergy_uniformDensity_sub_subquadFsEquil hd hm1 hm2 ⟨hκ.1, hκ.2.le⟩ x₀]

/-- For $d \ge 1$, $1 < m < 2$, and every $\kappa > \kappa_1$, the non-uniform equilibrium
`subquadEquil d m κ x₀` has strictly smaller free energy than the uniform distribution. -/
theorem freeEnergy_subquadEquil_lt_uniform {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa1 d m < κ) (x₀ : UnitSphere d) :
    freeEnergy d m κ (subquadEquil d m κ x₀) < freeEnergy d m κ (uniformDensity d) := by
  let κ₀ := (kappa1 d m + κ) / 2
  have hκ₀_gt : kappa1 d m < κ₀ := by dsimp [κ₀]; linarith
  have hκ₀_lt : κ₀ < κ := by dsimp [κ₀]; linarith
  have hmono := strictMonoOn_subquad_energyDiff hd hm1 hm2 x₀
  have h0_le : 0 ≤ freeEnergy d m κ₀ (uniformDensity d) -
      freeEnergy d m κ₀ (subquadEquil d m κ₀ x₀) := by
    refine le_of_tendsto (tendsto_subquad_energyDiff_nhdsGT_kappa1 hd hm1 hm2 x₀) ?_
    filter_upwards [Ioo_mem_nhdsGT hκ₀_gt] with t ht
    exact (hmono ht.1 hκ₀_gt ht.2).le
  have hlt := hmono hκ₀_gt hκ hκ₀_lt
  linarith

private lemma freeEnergy_subquadEquil_indep {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa1 d m < κ) (x₀ y₀ : UnitSphere d) :
    freeEnergy d m κ (subquadEquil d m κ x₀) = freeEnergy d m κ (subquadEquil d m κ y₀) := by
  rcases le_or_gt κ (kappa2 d m) with hle | hgt
  · have h1 := freeEnergy_uniformDensity_sub_subquadFsEquil hd hm1 hm2 ⟨hκ, hle⟩ x₀
    have h2 := freeEnergy_uniformDensity_sub_subquadFsEquil hd hm1 hm2 ⟨hκ, hle⟩ y₀
    rw [subquadEquil_eq_fsEquil hle, subquadEquil_eq_fsEquil hle]; linarith
  · have h1 := freeEnergy_uniformDensity_sub_subquadCsEquil hd hm1 hm2 hgt.le x₀
    have h2 := freeEnergy_uniformDensity_sub_subquadCsEquil hd hm1 hm2 hgt.le y₀
    rw [subquadEquil_eq_csEquil hd hm1 hm2 hgt.le, subquadEquil_eq_csEquil hd hm1 hm2 hgt.le]
    linarith

/-- For $d \ge 1$, $1 < m < 2$, and $0 \le \kappa \le \kappa_1$, the uniform distribution
$\rho_{\mathrm{uni}}$ is the unique global energy minimizer (up to a.e. equality). -/
theorem isGlobalMinimizer_iff_subquad_le_kappa1 {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ kappa1 d m) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d := by
  rw [isGlobalMinimizer_iff_min_among_equilibria hd hm1 hκ0,
    isEquilibrium_iff_subquad_le_kappa1 hd hm1 hm2 hκ0 hκ1]
  refine ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, fun ν hν ↦ ?_⟩⟩
  have hν_uni := (isEquilibrium_iff_subquad_le_kappa1 hd hm1 hm2 hκ0 hκ1).mp hν
  rw [freeEnergy_congr_ae hρ, freeEnergy_congr_ae hν_uni]

private lemma isGlobalMinimizer_iff_subquad_gt_kappa1 {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa1 d m < κ) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔
      ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadEquil d m κ x₀ := by
  have hκ0 : 0 ≤ κ := ((kappa1_pos (by linarith)).trans hκ).le
  have heq_iff : ∀ σ : UnitSphere d → ℝ, IsEquilibrium d m κ σ ↔
      σ =ᵐ[sphereMeasure d] uniformDensity d ∨
        ∃ x₀ : UnitSphere d, σ =ᵐ[sphereMeasure d] subquadEquil d m κ x₀ := fun σ ↦ by
    rcases lt_trichotomy κ (kappa2 d m) with hlt | rfl | hgt
    · simp_rw [subquadEquil_eq_fsEquil hlt.le]
      exact isEquilibrium_iff_subquad_Ioo hd hm1 hm2 ⟨hκ, hlt⟩
    · simp_rw [subquadEquil_eq_fsEquil le_rfl]
      exact isEquilibrium_iff_subquad_kappa2 hd hm1 hm2
    · simp_rw [subquadEquil_eq_csEquil hd hm1 hm2 hgt.le]
      exact isEquilibrium_iff_subquad_gt_kappa2 hd hm1 hm2 hgt
  rw [isGlobalMinimizer_iff_min_among_equilibria hd hm1 hκ0]
  refine ⟨fun ⟨hρ_eq, hρ_min⟩ ↦ ?_, fun ⟨x₀, hρ_ae⟩ ↦ ⟨(heq_iff ρ).mpr (Or.inr ⟨x₀, hρ_ae⟩),
    fun ν hν_eq ↦ ?_⟩⟩
  · rcases (heq_iff ρ).mp hρ_eq with huni | hsub
    · exfalso
      have hsub_eq : IsEquilibrium d m κ (subquadEquil d m κ (defaultPole d)) :=
        (heq_iff _).mpr (Or.inr ⟨defaultPole d, EventuallyEq.rfl⟩)
      have hle := hρ_min _ hsub_eq
      rw [freeEnergy_congr_ae huni] at hle
      exact not_lt_of_ge hle (freeEnergy_subquadEquil_lt_uniform hd hm1 hm2 hκ (defaultPole d))
    · exact hsub
  · rw [freeEnergy_congr_ae hρ_ae]
    rcases (heq_iff ν).mp hν_eq with huni | ⟨y₀, hy₀⟩
    · rw [freeEnergy_congr_ae huni]
      exact (freeEnergy_subquadEquil_lt_uniform hd hm1 hm2 hκ x₀).le
    · rw [freeEnergy_congr_ae hy₀, freeEnergy_subquadEquil_indep hd hm1 hm2 hκ x₀ y₀]

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa \in (\kappa_1, \kappa_2)$, the global energy
minimizers are precisely the rotated full-support equilibria `subquadFsEquil d m κ x₀`
(up to a.e. equality). -/
theorem isGlobalMinimizer_iff_subquad_Ioo {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔
      ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m κ x₀ := by
  simpa only [subquadEquil_eq_fsEquil hκ.2.le] using
    isGlobalMinimizer_iff_subquad_gt_kappa1 hd hm1 hm2 hκ.1 (ρ := ρ)

/-- For $d \ge 1$ and $1 < m < 2$, the global energy minimizers at $\kappa = \kappa_2$ are
precisely the rotated critical equilibria `subquadFsEquil d m (kappa2 d m) x₀` (equivalently
`subquadCsEquil d m (kappa2 d m) x₀`, up to a.e. equality). -/
theorem isGlobalMinimizer_iff_subquad_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m (kappa2 d m) ρ ↔
      ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m (kappa2 d m) x₀ := by
  simpa only [subquadEquil_eq_fsEquil le_rfl] using
    isGlobalMinimizer_iff_subquad_gt_kappa1 hd hm1 hm2 (kappa1_lt_kappa2 hd hm1 hm2) (ρ := ρ)

/-- For $d \ge 1$, $1 < m < 2$, and $\kappa > \kappa_2$, the global energy minimizers are
precisely the rotated cap-supported equilibria `subquadCsEquil d m κ x₀` (up to a.e.
equality). -/
theorem isGlobalMinimizer_iff_subquad_gt_kappa2 {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m < κ) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔
      ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadCsEquil d m κ x₀ := by
  simpa only [subquadEquil_eq_csEquil hd hm1 hm2 hκ.le] using
    isGlobalMinimizer_iff_subquad_gt_kappa1 hd hm1 hm2
      ((kappa1_lt_kappa2 hd hm1 hm2).trans hκ) (ρ := ρ)

/-- Global energy minimizers on $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$ (density level) for
$1 < m < 2$ and $d \ge 1$: $\rho_{\mathrm{uni}}$ for $0 \le \kappa \le \kappa_1$, the rotated
full-support equilibria `subquadFsEquil d m κ x₀` for $\kappa \in (\kappa_1, \kappa_2]$, and the
rotated cap-supported equilibria `subquadCsEquil d m κ x₀` for $\kappa > \kappa_2$, together with
strict monotonicity of $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ for $\kappa > \kappa_1$. -/
theorem thm_gminimizers {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    (∀ κ ∈ Icc 0 (kappa1 d m), ∀ ρ : UnitSphere d → ℝ,
      IsGlobalMinimizer d m κ ρ ↔ ρ =ᵐ[sphereMeasure d] uniformDensity d) ∧
    (∀ κ ∈ Ioo (kappa1 d m) (kappa2 d m), ∀ ρ : UnitSphere d → ℝ,
      IsGlobalMinimizer d m κ ρ ↔
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m κ x₀) ∧
    (∀ ρ : UnitSphere d → ℝ,
      IsGlobalMinimizer d m (kappa2 d m) ρ ↔
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadFsEquil d m (kappa2 d m) x₀) ∧
    (∀ κ > kappa2 d m, ∀ ρ : UnitSphere d → ℝ,
      IsGlobalMinimizer d m κ ρ ↔
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] subquadCsEquil d m κ x₀) ∧
    (∀ x₀ : UnitSphere d, StrictMonoOn
      (fun κ ↦ freeEnergy d m κ (uniformDensity d) - freeEnergy d m κ (subquadEquil d m κ x₀))
      (Ioi (kappa1 d m))) :=
  ⟨fun _ hκ _ ↦ isGlobalMinimizer_iff_subquad_le_kappa1 hd hm1 hm2 hκ.1 hκ.2,
   fun _ hκ _ ↦ isGlobalMinimizer_iff_subquad_Ioo hd hm1 hm2 hκ,
   fun _ ↦ isGlobalMinimizer_iff_subquad_kappa2 hd hm1 hm2,
   fun _ hκ _ ↦ isGlobalMinimizer_iff_subquad_gt_kappa2 hd hm1 hm2 hκ,
   fun x₀ ↦ strictMonoOn_subquad_energyDiff hd hm1 hm2 x₀⟩

private lemma densityMeasure_congr_ae {d : ℕ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (hae : ρ₁ =ᵐ[sphereMeasure d] ρ₂) : densityMeasure d ρ₁ = densityMeasure d ρ₂ := by
  rw [densityMeasure_def, densityMeasure_def]
  exact withDensity_congr_ae (hae.mono fun _ h ↦ congrArg ENNReal.ofReal h)

/-- Measure-level characterization of global energy minimizers on
$\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$ for $1 < m < 2$ and $d \ge 1$. -/
theorem thm_gminimizers_measure {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    (∀ κ ∈ Icc 0 (kappa1 d m), ∀ μ : Measure (UnitSphere d),
      IsMeasureGlobalMinimizer d m κ μ ↔ μ = densityMeasure d (uniformDensity d)) ∧
    (∀ κ ∈ Ioo (kappa1 d m) (kappa2 d m), ∀ μ : Measure (UnitSphere d),
      IsMeasureGlobalMinimizer d m κ μ ↔
        ∃ x₀ : UnitSphere d, μ = densityMeasure d (subquadFsEquil d m κ x₀)) ∧
    (∀ μ : Measure (UnitSphere d),
      IsMeasureGlobalMinimizer d m (kappa2 d m) μ ↔
        ∃ x₀ : UnitSphere d, μ = densityMeasure d (subquadFsEquil d m (kappa2 d m) x₀)) ∧
    (∀ κ > kappa2 d m, ∀ μ : Measure (UnitSphere d),
      IsMeasureGlobalMinimizer d m κ μ ↔
        ∃ x₀ : UnitSphere d, μ = densityMeasure d (subquadCsEquil d m κ x₀)) := by
  refine ⟨fun κ hκ μ ↦ ?_, fun κ hκ μ ↦ ?_, fun μ ↦ ?_, fun κ hκ μ ↦ ?_⟩
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun hμ ↦ ⟨uniformDensity d,
      (isGlobalMinimizer_iff_subquad_le_kappa1 hd hm1 hm2 hκ.1 hκ.2).mpr EventuallyEq.rfl, hμ⟩⟩
    rw [hμ]
    exact densityMeasure_congr_ae
      ((isGlobalMinimizer_iff_subquad_le_kappa1 hd hm1 hm2 hκ.1 hκ.2).mp hρ)
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun ⟨x₀, hμ⟩ ↦ ⟨subquadFsEquil d m κ x₀,
      (isGlobalMinimizer_iff_subquad_Ioo hd hm1 hm2 hκ).mpr ⟨x₀, EventuallyEq.rfl⟩, hμ⟩⟩
    obtain ⟨x₀, hx₀⟩ := (isGlobalMinimizer_iff_subquad_Ioo hd hm1 hm2 hκ).mp hρ
    exact ⟨x₀, hμ.trans (densityMeasure_congr_ae hx₀)⟩
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun ⟨x₀, hμ⟩ ↦ ⟨subquadFsEquil d m (kappa2 d m) x₀,
      (isGlobalMinimizer_iff_subquad_kappa2 hd hm1 hm2).mpr ⟨x₀, EventuallyEq.rfl⟩, hμ⟩⟩
    obtain ⟨x₀, hx₀⟩ := (isGlobalMinimizer_iff_subquad_kappa2 hd hm1 hm2).mp hρ
    exact ⟨x₀, hμ.trans (densityMeasure_congr_ae hx₀)⟩
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun ⟨x₀, hμ⟩ ↦ ⟨subquadCsEquil d m κ x₀,
      (isGlobalMinimizer_iff_subquad_gt_kappa2 hd hm1 hm2 hκ).mpr ⟨x₀, EventuallyEq.rfl⟩, hμ⟩⟩
    obtain ⟨x₀, hx₀⟩ := (isGlobalMinimizer_iff_subquad_gt_kappa2 hd hm1 hm2 hκ).mp hρ
    exact ⟨x₀, hμ.trans (densityMeasure_congr_ae hx₀)⟩

/-- General $m > 1$ opposite-sign derivative extension for the energy-comparison products:
(a) on $\eta < -1$, $(g_1 g_2)'(\eta)$ and $H'(\eta)$ satisfy the negative-proportionality
identity and have strictly opposite signs whenever $H'(\eta) \ne 0$ (in particular for all
$m \ne 2$), and (b) on $\phi \in (0, \pi)$, $(\bar{g}_1 \bar{g}_2)'(\phi)$ and $F'(\phi)$ satisfy
the negative-proportionality identity and have strictly opposite signs whenever
$F'(\phi) \ne 0$. -/
theorem rmk_calc_extend {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    (∀ η < -1,
      HasDerivAt (fun x ↦ fsG1 d m x * fsG2 d m x)
        (fsAuxH d m η * (-(m - 1) * (deriv (transitionH d m) η / transitionH d m η))) η ∧
      0 < fsAuxH d m η ∧ 0 < transitionH d m η ∧
      (deriv (transitionH d m) η ≠ 0 →
        deriv (fun x ↦ fsG1 d m x * fsG2 d m x) η * deriv (transitionH d m) η < 0)) ∧
    (∀ φ ∈ Ioo 0 Real.pi,
      HasDerivAt (fun x ↦ csG1 d m x * csG2 d m x)
        (csAuxH d m φ * (-(m - 1) * (deriv (transitionF d m) φ / transitionF d m φ))) φ ∧
      0 < csAuxH d m φ ∧ 0 < transitionF d m φ ∧
      (deriv (transitionF d m) φ ≠ 0 →
        deriv (fun x ↦ csG1 d m x * csG2 d m x) φ * deriv (transitionF d m) φ < 0)) := by
  refine ⟨fun η hη ↦ ⟨hasDerivAt_fsG1_mul_fsG2 hd hm hη, fsAuxH_pos hd hm hη.le,
    transitionH_pos hd hm hη.le, fun hne ↦ ?_⟩,
    fun φ hφ ↦ ⟨hasDerivAt_csG1_mul_csG2 hd hm hφ, csAuxH_pos hd hm ⟨hφ.1, hφ.2.le⟩,
      transitionF_pos hd hm ⟨hφ.1, hφ.2.le⟩,
      fun hne ↦ deriv_csG1_mul_csG2_mul_deriv_transitionF_neg hd hm hφ hne⟩⟩
  have hh := fsAuxH_pos hd hm hη.le
  have hH := transitionH_pos hd hm hη.le
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hsq : 0 < deriv (transitionH d m) η ^ 2 := sq_pos_of_ne_zero hne
  rw [(hasDerivAt_fsG1_mul_fsG2 hd hm hη).deriv,
    show fsAuxH d m η * (-(m - 1) * (deriv (transitionH d m) η / transitionH d m η)) *
        deriv (transitionH d m) η =
      -(fsAuxH d m η * (m - 1) / transitionH d m η * deriv (transitionH d m) η ^ 2) by ring]
  exact neg_lt_zero.mpr (by positivity)

end Papers.arxiv_2509_23227

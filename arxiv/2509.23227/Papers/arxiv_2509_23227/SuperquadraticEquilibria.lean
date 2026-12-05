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
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Superquadratic Equilibria and Bifurcation Branches on $\mathbb{S}^2$

This module formalizes Section 6.1 of the paper for $m > 2$ and
$d = 2$ under standard Lean axioms: unimodality of $F(\phi)$ about $\bar{\phi}(m)$, the critical
thresholds $\kappa_3 < \kappa_2 < \kappa_1$, the two non-uniform equilibrium branches
$\rho_{\kappa,1}$ and $\rho_{\kappa,2}$, continuous transition of $\rho_{\kappa,2}$ from
cap-supported to full-support at $\kappa = \kappa_2$, uniform convergence to $\rho_{\mathrm{uni}}$
as $\kappa \to \kappa_1^-$, Dirac-delta concentration of $\rho_{\kappa,1}$ as $\kappa \to \infty$,
branch distinctness, and complete classification of variational equilibria (`prop_bif_mg2`).

## Main declarations

* `Papers.arxiv_2509_23227.lem_F_monotone_mg2`, `Papers.arxiv_2509_23227.rmk_kappa3`
* `Papers.arxiv_2509_23227.superquadS1`, `Papers.arxiv_2509_23227.superquadLam1`,
  `Papers.arxiv_2509_23227.superquadEquil1`
* `Papers.arxiv_2509_23227.superquadCsS2`, `Papers.arxiv_2509_23227.superquadCsLam2`,
  `Papers.arxiv_2509_23227.superquadCsEquil2`, `Papers.arxiv_2509_23227.superquadFsS2`,
  `Papers.arxiv_2509_23227.superquadFsLam2`, `Papers.arxiv_2509_23227.superquadFsEquil2`,
  `Papers.arxiv_2509_23227.superquadS2`, `Papers.arxiv_2509_23227.superquadEquil2`
* `Papers.arxiv_2509_23227.tendsto_superquadFsEquil2_uniform_nhdsLT_kappa1`,
  `Papers.arxiv_2509_23227.tendsto_integral_mul_superquadEquil1_atTop`,
  `Papers.arxiv_2509_23227.tendsto_integral_densityMeasure_superquadEquil1_atTop`
* `Papers.arxiv_2509_23227.isEquilibrium_iff_superquad_lt_kappa3`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_superquad_kappa3`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_superquad_Ioo_kappa3_kappa2`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_superquad_kappa2`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_superquad_Ioo_kappa2_kappa1`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_superquad_ge_kappa1`,
  `Papers.arxiv_2509_23227.isEquilibrium_iff_superquad_Ioo_kappa3_kappa1`,
  `Papers.arxiv_2509_23227.prop_bif_mg2`

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - `\label{sect:bifurcations-mg2}`, `\label{subsect:mg2:existence}`
  - `\label{lem:F-monotone-mg2}`: `lem_F_monotone_mg2`
  - `\label{rmk:kappa3}`, `\label{eqn:kappa3}`: `rmk_kappa3`
  - `\label{prop:bif-mg2}`, `\label{eqn:rhok-fs-mg2}`:
    `superquadEquil1`, `superquadCsEquil2`, `superquadFsEquil2`, `superquadEquil2`,
    `tendsto_superquadFsEquil2_uniform_nhdsLT_kappa1`,
    `tendsto_integral_mul_superquadEquil1_atTop`, `prop_bif_mg2`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Unimodality of $F(\phi)$ and critical threshold $\kappa_3$ -/

/-- Lemma 6.1: for $m > 2$ and $d = 2$, there exists a turning
angle $\bar{\phi}(m) \in (0, \pi)$ such that $F(\phi)$ is strictly increasing on
$(0, \bar{\phi}(m))$, strictly decreasing on $(\bar{\phi}(m), \pi)$, and attains its strict global
maximum on $(0, \pi]$ at $\bar{\phi}(m)$. -/
theorem lem_F_monotone_mg2 {m : ℝ} (hm : 2 < m) :
    barPhi m ∈ Ioo 0 Real.pi ∧
      StrictMonoOn (transitionF 2 m) (Ioo 0 (barPhi m)) ∧
      StrictAntiOn (transitionF 2 m) (Ioo (barPhi m) Real.pi) ∧
      ∀ φ ∈ Ioc 0 Real.pi, φ ≠ barPhi m → transitionF 2 m φ < transitionF 2 m (barPhi m) :=
  ⟨barPhi_mem_Ioo_zero_pi hm,
   (strictMonoOn_transitionF_two_left hm).mono Ioo_subset_Ioc_self,
   (strictAntiOn_transitionF_two_right hm).mono Ioo_subset_Icc_self,
   fun _ hφ hne ↦ transitionF_two_lt_barPhi hm hφ hne⟩

/-- Remark 6.1: ordering $\kappa_3 < \kappa_2 <
\kappa_1$, solution classification of $F(\phi) = \kappa^{-1}$ on $(0, \pi]$ at $\kappa = \kappa_3$,
for $\kappa \in (\kappa_3, \kappa_2)$, and for $\kappa > \kappa_2$, and strict decrease of
$\phi_{\kappa,1}$ to $0$ as $\kappa \to \infty$. -/
theorem rmk_kappa3 {m : ℝ} (hm : 2 < m) :
    kappa3 m < kappa2 2 m ∧ kappa2 2 m < kappa1 2 m ∧
      (∀ φ : ℝ, φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = (kappa3 m)⁻¹ ↔ φ = barPhi m) ∧
      (∀ κ ∈ Ioo (kappa3 m) (kappa2 2 m),
        phiBranch1 m κ ∈ Ioo 0 (barPhi m) ∧
        phiBranch2 m κ ∈ Ioo (barPhi m) Real.pi ∧
        phiBranch1 m κ < phiBranch2 m κ ∧
        ∀ φ : ℝ, φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = κ⁻¹ ↔
          φ = phiBranch1 m κ ∨ φ = phiBranch2 m κ) ∧
      (∀ κ > kappa2 2 m,
        phiBranch1 m κ ∈ Ioo 0 (barPhi m) ∧
        ∀ φ : ℝ, φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = κ⁻¹ ↔ φ = phiBranch1 m κ) ∧
      StrictAntiOn (phiBranch1 m) (Ici (kappa3 m)) ∧
      Tendsto (phiBranch1 m) atTop (𝓝 0) :=
  ⟨kappa3_lt_kappa2 hm,
   kappa2_lt_kappa1 (by norm_num) hm,
   fun _ ↦ transitionF_two_eq_inv_kappa3_iff hm,
   fun κ hκ ↦ ⟨phiBranch1_mem_Ioo hm hκ.1, phiBranch2_mem_Ioo hm hκ,
     phiBranch1_lt_phiBranch2 hm ⟨hκ.1, hκ.2.le⟩,
     fun _ ↦ transitionF_two_eq_inv_iff_of_mem_Ioo hm hκ⟩,
   fun κ hκ ↦ ⟨phiBranch1_mem_Ioo hm ((kappa3_lt_kappa2 hm).trans hκ),
     fun _ ↦ transitionF_two_eq_inv_iff_of_gt_kappa2 hm hκ⟩,
   strictAntiOn_phiBranch1 hm,
   tendsto_phiBranch1_atTop hm⟩

/-! ### Superquadratic equilibrium branches $\rho_{\kappa,1}$ and $\rho_{\kappa,2}$ -/

/-- Center-of-mass norm $s_{\kappa,1} = s(\phi_{\kappa,1})$ along the first superquadratic
cap-supported branch for $d = 2$, $m > 2$, and $\kappa \ge \kappa_3(m)$. -/
def superquadS1 (m κ : ℝ) : ℝ :=
  csCenterRatio 2 m (phiBranch1 m κ)

/-- Definitional unfolding of `superquadS1`. -/
theorem superquadS1_def (m κ : ℝ) :
    superquadS1 m κ = csCenterRatio 2 m (phiBranch1 m κ) := by rfl

/-- Euler-Lagrange multiplier $\lambda_{\kappa,1} = -\kappa s_{\kappa,1} \cos\phi_{\kappa,1}$
along the first superquadratic branch for $d = 2$ and $m > 2$. -/
def superquadLam1 (m κ : ℝ) : ℝ :=
  -κ * superquadS1 m κ * Real.cos (phiBranch1 m κ)

/-- Definitional unfolding of `superquadLam1`. -/
theorem superquadLam1_def (m κ : ℝ) :
    superquadLam1 m κ = -κ * superquadS1 m κ * Real.cos (phiBranch1 m κ) := by rfl

/-- First superquadratic cap-supported equilibrium profile $\rho_{\kappa,1}$ centered at pole
$x_0 \in \mathbb{S}^2$ for $m > 2$ and $\kappa \ge \kappa_3(m)$. -/
def superquadEquil1 (m κ : ℝ) (x₀ : UnitSphere 2) : UnitSphere 2 → ℝ :=
  csProfile 2 m κ (superquadLam1 m κ) (superquadS1 m κ) x₀

/-- Definitional unfolding of `superquadEquil1`. -/
theorem superquadEquil1_def (m κ : ℝ) (x₀ : UnitSphere 2) :
    superquadEquil1 m κ x₀ = csProfile 2 m κ (superquadLam1 m κ) (superquadS1 m κ) x₀ := by rfl

/-- Pointwise evaluation of `superquadEquil1`. -/
@[simp]
theorem superquadEquil1_apply (m κ : ℝ) (x₀ x : UnitSphere 2) :
    superquadEquil1 m κ x₀ x =
      csProfile 2 m κ (superquadLam1 m κ) (superquadS1 m κ) x₀ x := by rfl

/-- Center-of-mass norm $s_{\kappa,2} = s(\phi_{\kappa,2})$ along the cap-supported segment
$\kappa \in [\kappa_3(m), \kappa_2(2, m)]$ of the second superquadratic branch. -/
def superquadCsS2 (m κ : ℝ) : ℝ :=
  csCenterRatio 2 m (phiBranch2 m κ)

/-- Definitional unfolding of `superquadCsS2`. -/
theorem superquadCsS2_def (m κ : ℝ) :
    superquadCsS2 m κ = csCenterRatio 2 m (phiBranch2 m κ) := by rfl

/-- Euler-Lagrange multiplier $\lambda_{\kappa,2} = -\kappa s_{\kappa,2} \cos\phi_{\kappa,2}$
along the cap-supported segment of the second superquadratic branch. -/
def superquadCsLam2 (m κ : ℝ) : ℝ :=
  -κ * superquadCsS2 m κ * Real.cos (phiBranch2 m κ)

/-- Definitional unfolding of `superquadCsLam2`. -/
theorem superquadCsLam2_def (m κ : ℝ) :
    superquadCsLam2 m κ = -κ * superquadCsS2 m κ * Real.cos (phiBranch2 m κ) := by rfl

/-- Cap-supported segment of the second superquadratic equilibrium profile $\rho_{\kappa,2}$
centered at pole $x_0 \in \mathbb{S}^2$ for $\kappa \in [\kappa_3(m), \kappa_2(2, m)]$. -/
def superquadCsEquil2 (m κ : ℝ) (x₀ : UnitSphere 2) : UnitSphere 2 → ℝ :=
  csProfile 2 m κ (superquadCsLam2 m κ) (superquadCsS2 m κ) x₀

/-- Definitional unfolding of `superquadCsEquil2`. -/
theorem superquadCsEquil2_def (m κ : ℝ) (x₀ : UnitSphere 2) :
    superquadCsEquil2 m κ x₀ =
      csProfile 2 m κ (superquadCsLam2 m κ) (superquadCsS2 m κ) x₀ := by rfl

/-- Pointwise evaluation of `superquadCsEquil2`. -/
@[simp]
theorem superquadCsEquil2_apply (m κ : ℝ) (x₀ x : UnitSphere 2) :
    superquadCsEquil2 m κ x₀ x =
      csProfile 2 m κ (superquadCsLam2 m κ) (superquadCsS2 m κ) x₀ x := by rfl

/-- Center-of-mass norm $s_{\kappa,2} = s(\eta_\kappa)$ along the full-support segment
$\kappa \in [\kappa_2(2, m), \kappa_1(2, m))$ of the second superquadratic branch. -/
def superquadFsS2 (m κ : ℝ) : ℝ :=
  fsCenterRatio 2 m (etaBranch 2 m κ)

/-- Definitional unfolding of `superquadFsS2`. -/
theorem superquadFsS2_def (m κ : ℝ) :
    superquadFsS2 m κ = fsCenterRatio 2 m (etaBranch 2 m κ) := by rfl

/-- Euler-Lagrange multiplier $\lambda_{\kappa,2} = -\kappa s_{\kappa,2} \eta_\kappa$ along
the full-support segment of the second superquadratic branch. -/
def superquadFsLam2 (m κ : ℝ) : ℝ :=
  -κ * superquadFsS2 m κ * etaBranch 2 m κ

/-- Definitional unfolding of `superquadFsLam2`. -/
theorem superquadFsLam2_def (m κ : ℝ) :
    superquadFsLam2 m κ = -κ * superquadFsS2 m κ * etaBranch 2 m κ := by rfl

/-- Full-support segment of the second superquadratic equilibrium profile $\rho_{\kappa,2}$
centered at pole $x_0 \in \mathbb{S}^2$ for $\kappa \in [\kappa_2(2, m), \kappa_1(2, m))$. -/
def superquadFsEquil2 (m κ : ℝ) (x₀ : UnitSphere 2) : UnitSphere 2 → ℝ :=
  fsProfile 2 m κ (superquadFsLam2 m κ) (superquadFsS2 m κ) x₀

/-- Definitional unfolding of `superquadFsEquil2`. -/
theorem superquadFsEquil2_def (m κ : ℝ) (x₀ : UnitSphere 2) :
    superquadFsEquil2 m κ x₀ =
      fsProfile 2 m κ (superquadFsLam2 m κ) (superquadFsS2 m κ) x₀ := by rfl

/-- Pointwise evaluation of `superquadFsEquil2`. -/
@[simp]
theorem superquadFsEquil2_apply (m κ : ℝ) (x₀ x : UnitSphere 2) :
    superquadFsEquil2 m κ x₀ x =
      fsProfile 2 m κ (superquadFsLam2 m κ) (superquadFsS2 m κ) x₀ x := by rfl

/-- Unified center-of-mass norm $s_{\kappa,2}$ along the second superquadratic branch on
$\kappa \in [\kappa_3(m), \kappa_1(2, m))$. -/
def superquadS2 (m κ : ℝ) : ℝ :=
  if κ ≤ kappa2 2 m then superquadCsS2 m κ else superquadFsS2 m κ

/-- Definitional unfolding of `superquadS2`. -/
theorem superquadS2_def (m κ : ℝ) :
    superquadS2 m κ = if κ ≤ kappa2 2 m then superquadCsS2 m κ else superquadFsS2 m κ := by rfl

/-- Unified second superquadratic equilibrium profile $\rho_{\kappa,2}$ on
$\kappa \in [\kappa_3(m), \kappa_1(2, m))$: cap-supported for $\kappa \le \kappa_2(2, m)$ and
full-support for $\kappa > \kappa_2(2, m)$. -/
def superquadEquil2 (m κ : ℝ) (x₀ : UnitSphere 2) : UnitSphere 2 → ℝ :=
  if κ ≤ kappa2 2 m then superquadCsEquil2 m κ x₀ else superquadFsEquil2 m κ x₀

/-- Definitional unfolding of `superquadEquil2`. -/
theorem superquadEquil2_def (m κ : ℝ) (x₀ : UnitSphere 2) :
    superquadEquil2 m κ x₀ =
      if κ ≤ kappa2 2 m then superquadCsEquil2 m κ x₀ else superquadFsEquil2 m κ x₀ := by rfl

/-- Pointwise evaluation of `superquadEquil2`. -/
@[simp]
theorem superquadEquil2_apply (m κ : ℝ) (x₀ x : UnitSphere 2) :
    superquadEquil2 m κ x₀ x =
      if κ ≤ kappa2 2 m then superquadCsEquil2 m κ x₀ x else superquadFsEquil2 m κ x₀ x := by
  rw [superquadEquil2_def]; split_ifs <;> rfl

/-! ### Branch transitions, regularity, concentration, and bifurcation limits -/

/-- At $\kappa = \kappa_3(m)$, the two cap-supported equilibrium branches $\rho_{\kappa,1}$ and
$\rho_{\kappa,2}$ coincide identically. -/
theorem superquadEquil1_kappa3_eq_csEquil2 {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2) :
    superquadEquil1 m (kappa3 m) x₀ = superquadCsEquil2 m (kappa3 m) x₀ := by
  have hs : superquadS1 m (kappa3 m) = superquadCsS2 m (kappa3 m) := by
    rw [superquadS1_def, superquadCsS2_def, phiBranch1_kappa3 hm, phiBranch2_kappa3 hm]
  have hlam : superquadLam1 m (kappa3 m) = superquadCsLam2 m (kappa3 m) := by
    rw [superquadLam1_def, superquadCsLam2_def, phiBranch1_kappa3 hm, phiBranch2_kappa3 hm, hs]
  rw [superquadEquil1_def, superquadCsEquil2_def, hs, hlam]

/-- At $\kappa = \kappa_2(2, m)$, the cap-supported and full-support descriptions of
$\rho_{\kappa,2}$ coincide identically. -/
theorem superquadCsEquil2_kappa2_eq_fsEquil2 {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2) :
    superquadCsEquil2 m (kappa2 2 m) x₀ = superquadFsEquil2 m (kappa2 2 m) x₀ := by
  have hm1 : 1 < m := by linarith
  have hs : superquadCsS2 m (kappa2 2 m) = superquadFsS2 m (kappa2 2 m) := by
    rw [superquadCsS2_def, superquadFsS2_def, phiBranch2_kappa2 hm,
      etaBranch_kappa2 (by norm_num) hm, csCenterRatio_pi]
  have hlam : superquadCsLam2 m (kappa2 2 m) = superquadFsLam2 m (kappa2 2 m) := by
    rw [superquadCsLam2_def, superquadFsLam2_def, phiBranch2_kappa2 hm,
      etaBranch_kappa2 (by norm_num) hm, Real.cos_pi, hs]
  have hks : 0 < kappa2 2 m * superquadCsS2 m (kappa2 2 m) := by
    rw [superquadCsS2_def, phiBranch2_kappa2 hm]
    exact mul_pos (kappa2_pos (by norm_num) hm1)
      (csCenterRatio_mem_Ioo (by norm_num) hm1 ⟨Real.pi_pos, le_rfl⟩).1
  have hdiv : -superquadCsLam2 m (kappa2 2 m) /
      (kappa2 2 m * superquadCsS2 m (kappa2 2 m)) = -1 := by
    rw [superquadCsLam2_def, phiBranch2_kappa2 hm, Real.cos_pi]
    have hrew : -(-kappa2 2 m * superquadCsS2 m (kappa2 2 m) * -1) =
        -(kappa2 2 m * superquadCsS2 m (kappa2 2 m)) := by ring
    rw [hrew, neg_div, div_self hks.ne']
  ext x
  have hcol := colatitude_mem_Icc x₀ x
  rw [superquadCsEquil2_apply, superquadFsEquil2_apply, csProfile_apply, fsProfile_apply,
    hdiv, Real.arccos_neg_one, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcol.1, hcol.2⟩ h,
    hs, hlam]

/-- Restriction of `superquadEquil2` to $\kappa \le \kappa_2(2, m)$. -/
theorem superquadEquil2_eq_csEquil2 {m κ : ℝ} (hκ : κ ≤ kappa2 2 m) (x₀ : UnitSphere 2) :
    superquadEquil2 m κ x₀ = superquadCsEquil2 m κ x₀ := by
  rw [superquadEquil2_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h]

/-- Restriction of `superquadEquil2` to $\kappa \ge \kappa_2(2, m)$ for $m > 2$. -/
theorem superquadEquil2_eq_fsEquil2 {m κ : ℝ} (hm : 2 < m) (hκ : kappa2 2 m ≤ κ)
    (x₀ : UnitSphere 2) : superquadEquil2 m κ x₀ = superquadFsEquil2 m κ x₀ := by
  rcases eq_or_lt_of_le hκ with rfl | hgt
  · rw [superquadEquil2_eq_csEquil2 le_rfl, superquadCsEquil2_kappa2_eq_fsEquil2 hm x₀]
  · rw [superquadEquil2_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]

private lemma phiBranch1_mem_Ioo_pi {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ) :
    phiBranch1 m κ ∈ Ioo 0 Real.pi :=
  ⟨(phiBranch1_mem_Ioc hm hκ).1, (phiBranch1_mem_Ioc hm hκ).2.trans_lt (barPhi_mem_Ioo hm).2⟩

private lemma phiBranch2_mem_Ioo_pi {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappa2 2 m)) : phiBranch2 m κ ∈ Ioo 0 Real.pi := by
  have hk32 := (kappa3_lt_kappa2 hm).le
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hmem := phiBranch2_mem_Icc hm ⟨hκ.1, hκ.2.le⟩
  refine ⟨hb.1.trans_le hmem.1, ?_⟩
  simpa only [phiBranch2_kappa2 hm] using
    strictMonoOn_phiBranch2 hm ⟨hκ.1, hκ.2.le⟩ ⟨hk32, le_rfl⟩ hκ.2

/-- Probability density property of `superquadEquil1 m κ x₀` for $m > 2$ and $\kappa \ge \kappa_3$.
-/
theorem isProbDensity_superquadEquil1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ : UnitSphere 2) : IsProbDensity 2 (superquadEquil1 m κ x₀) := by
  have hφ := phiBranch1_mem_Ioo_pi hm hκ
  rw [superquadEquil1_def, superquadLam1_def, superquadS1_def]
  exact isProbDensity_csProfile_of_transitionF (by norm_num) (by linarith)
    ((kappa3_pos hm).trans_le hκ) ⟨hφ.1, hφ.2.le⟩ (transitionF_phiBranch1 hm hκ) x₀

/-- Center of mass of `superquadEquil1 m κ x₀` equals `superquadS1 m κ • x₀` for $m > 2$ and
$\kappa \ge \kappa_3$. -/
theorem centerOfMass_superquadEquil1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ : UnitSphere 2) :
    centerOfMass 2 (superquadEquil1 m κ x₀) = superquadS1 m κ • (x₀ : AmbientSpace 2) := by
  have hφ := phiBranch1_mem_Ioo_pi hm hκ
  rw [superquadEquil1_def, superquadLam1_def, superquadS1_def]
  exact centerOfMass_csProfile_of_transitionF (by norm_num) (by linarith)
    ((kappa3_pos hm).trans_le hκ) ⟨hφ.1, hφ.2.le⟩ (transitionF_phiBranch1 hm hκ) x₀

/-- For $m > 2$ and $\kappa \ge \kappa_3$, `superquadEquil1 m κ x₀` has support strictly
contained in $\mathbb{S}^2$. -/
theorem support_superquadEquil1_ssubset_univ {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ : UnitSphere 2) : Function.support (superquadEquil1 m κ x₀) ⊂ Set.univ := by
  have hm1 : 1 < m := by linarith
  have hφ := phiBranch1_mem_Ioo_pi hm hκ
  have hκ0 : 0 < κ := (kappa3_pos hm).trans_le hκ
  have hs0 : 0 < superquadS1 m κ := (csCenterRatio_mem_Ioo (by norm_num) hm1 ⟨hφ.1, hφ.2.le⟩).1
  have hks : 0 < κ * superquadS1 m κ := mul_pos hκ0 hs0
  have hcos_gt : -1 < Real.cos (phiBranch1 m κ) := by
    have h := Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
    rwa [Real.cos_pi] at h
  have hcos_lt : Real.cos (phiBranch1 m κ) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1
    rwa [Real.cos_zero] at h
  rw [superquadEquil1_def]
  exact support_csProfile_ssubset_univ hm1 hks
    (by rw [superquadLam1_def]; nlinarith) (by rw [superquadLam1_def]; nlinarith) x₀

/-- Probability density property of `superquadCsEquil2 m κ x₀` for $m > 2$ and
$\kappa \in [\kappa_3, \kappa_2]$. -/
theorem isProbDensity_superquadCsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) (x₀ : UnitSphere 2) :
    IsProbDensity 2 (superquadCsEquil2 m κ x₀) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hmem := phiBranch2_mem_Icc hm hκ
  rw [superquadCsEquil2_def, superquadCsLam2_def, superquadCsS2_def]
  exact isProbDensity_csProfile_of_transitionF (by norm_num) (by linarith)
    ((kappa3_pos hm).trans_le hκ.1) ⟨hb.1.trans_le hmem.1, hmem.2⟩
    (transitionF_phiBranch2 hm hκ) x₀

/-- Center of mass of `superquadCsEquil2 m κ x₀` equals `superquadCsS2 m κ • x₀` for $m > 2$
and $\kappa \in [\kappa_3, \kappa_2]$. -/
theorem centerOfMass_superquadCsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) (x₀ : UnitSphere 2) :
    centerOfMass 2 (superquadCsEquil2 m κ x₀) = superquadCsS2 m κ • (x₀ : AmbientSpace 2) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hmem := phiBranch2_mem_Icc hm hκ
  rw [superquadCsEquil2_def, superquadCsLam2_def, superquadCsS2_def]
  exact centerOfMass_csProfile_of_transitionF (by norm_num) (by linarith)
    ((kappa3_pos hm).trans_le hκ.1) ⟨hb.1.trans_le hmem.1, hmem.2⟩
    (transitionF_phiBranch2 hm hκ) x₀

/-- For $m > 2$ and $\kappa \in [\kappa_3, \kappa_2)$, `superquadCsEquil2 m κ x₀` has support
strictly contained in $\mathbb{S}^2$. -/
theorem support_superquadCsEquil2_ssubset_univ {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappa2 2 m)) (x₀ : UnitSphere 2) :
    Function.support (superquadCsEquil2 m κ x₀) ⊂ Set.univ := by
  have hm1 : 1 < m := by linarith
  have hφ := phiBranch2_mem_Ioo_pi hm hκ
  have hκ0 : 0 < κ := (kappa3_pos hm).trans_le hκ.1
  have hs0 : 0 < superquadCsS2 m κ := (csCenterRatio_mem_Ioo (by norm_num) hm1 ⟨hφ.1, hφ.2.le⟩).1
  have hks : 0 < κ * superquadCsS2 m κ := mul_pos hκ0 hs0
  have hcos_gt : -1 < Real.cos (phiBranch2 m κ) := by
    have h := Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
    rwa [Real.cos_pi] at h
  have hcos_lt : Real.cos (phiBranch2 m κ) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1
    rwa [Real.cos_zero] at h
  rw [superquadCsEquil2_def]
  exact support_csProfile_ssubset_univ hm1 hks
    (by rw [superquadCsLam2_def]; nlinarith) (by rw [superquadCsLam2_def]; nlinarith) x₀

/-- Probability density property of `superquadFsEquil2 m κ x₀` for $m > 2$ and
$\kappa \in [\kappa_2, \kappa_1)$. -/
theorem isProbDensity_superquadFsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 2 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    IsProbDensity 2 (superquadFsEquil2 m κ x₀) := by
  rw [superquadFsEquil2_def, superquadFsLam2_def, superquadFsS2_def]
  exact isProbDensity_fsProfile_of_transitionH (by norm_num) (by linarith)
    ((kappa2_pos (by norm_num) (by linarith)).trans_le hκ.1)
    (etaBranch_le_neg_one (by norm_num) hm hκ) (transitionH_etaBranch (by norm_num) hm hκ) x₀

/-- Center of mass of `superquadFsEquil2 m κ x₀` equals `superquadFsS2 m κ • x₀` for $m > 2$
and $\kappa \in [\kappa_2, \kappa_1)$. -/
theorem centerOfMass_superquadFsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 2 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    centerOfMass 2 (superquadFsEquil2 m κ x₀) = superquadFsS2 m κ • (x₀ : AmbientSpace 2) := by
  rw [superquadFsEquil2_def, superquadFsLam2_def, superquadFsS2_def]
  exact centerOfMass_fsProfile_of_transitionH (by norm_num) (by linarith)
    ((kappa2_pos (by norm_num) (by linarith)).trans_le hκ.1)
    (etaBranch_le_neg_one (by norm_num) hm hκ) (transitionH_etaBranch (by norm_num) hm hκ) x₀

/-- Probability density property of `superquadEquil2 m κ x₀` for $m > 2$ and
$\kappa \in [\kappa_3, \kappa_1)$. -/
theorem isProbDensity_superquadEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    IsProbDensity 2 (superquadEquil2 m κ x₀) := by
  rcases le_or_gt κ (kappa2 2 m) with hle | hgt
  · rw [superquadEquil2_eq_csEquil2 hle]
    exact isProbDensity_superquadCsEquil2 hm ⟨hκ.1, hle⟩ x₀
  · rw [superquadEquil2_eq_fsEquil2 hm hgt.le]
    exact isProbDensity_superquadFsEquil2 hm ⟨hgt.le, hκ.2⟩ x₀

/-- Center of mass of `superquadEquil2 m κ x₀` equals `superquadS2 m κ • x₀` for $m > 2$ and
$\kappa \in [\kappa_3, \kappa_1)$. -/
theorem centerOfMass_superquadEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    centerOfMass 2 (superquadEquil2 m κ x₀) = superquadS2 m κ • (x₀ : AmbientSpace 2) := by
  rcases le_or_gt κ (kappa2 2 m) with hle | hgt
  · rw [superquadEquil2_eq_csEquil2 hle, superquadS2_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    exact centerOfMass_superquadCsEquil2 hm ⟨hκ.1, hle⟩ x₀
  · rw [superquadEquil2_eq_fsEquil2 hm hgt.le, superquadS2_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]
    exact centerOfMass_superquadFsEquil2 hm ⟨hgt.le, hκ.2⟩ x₀

/-- For $m > 2$ and $\kappa \in (\kappa_2, \kappa_1)$, the full-support equilibrium
`superquadFsEquil2 m κ x₀` is strictly positive everywhere on $\mathbb{S}^2$. -/
theorem superquadFsEquil2_pos {m κ : ℝ} (hm : 2 < m) (hκ : κ ∈ Ioo (kappa2 2 m) (kappa1 2 m))
    (x₀ x : UnitSphere 2) : 0 < superquadFsEquil2 m κ x₀ x := by
  have hm1 : 1 < m := by linarith
  have hη : etaBranch 2 m κ < -1 := etaBranch_lt_neg_one (by norm_num) hm hκ
  have hκ0 : 0 < κ := (kappa2_pos (by norm_num) hm1).trans hκ.1
  have hs0 : 0 < superquadFsS2 m κ := (fsCenterRatio_mem_Ioo hm1 hη.le).1
  have harg : 0 < superquadFsLam2 m κ + κ * superquadFsS2 m κ * Real.cos (colatitude x₀ x) := by
    rw [superquadFsLam2_def]
    have hcos : -1 ≤ Real.cos (colatitude x₀ x) := Real.neg_one_le_cos _
    have hpos : 0 < κ * superquadFsS2 m κ * (Real.cos (colatitude x₀ x) - etaBranch 2 m κ) :=
      mul_pos (mul_pos hκ0 hs0) (by linarith)
    linarith
  rw [superquadFsEquil2_apply, fsProfile_apply]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hm1) (by linarith)) _)
    (Real.rpow_pos_of_pos harg _)

/-- As $\kappa \to \kappa_1^-$, the center-of-mass norm $s_{\kappa,2}$ vanishes. -/
theorem tendsto_superquadFsS2_nhdsLT_kappa1 {m : ℝ} (hm : 2 < m) :
    Tendsto (superquadFsS2 m) (𝓝[<] kappa1 2 m) (𝓝 0) :=
  (tendsto_fsCenterRatio_atBot (d := 2) (m := m)).comp
    (tendsto_etaBranch_nhdsLT_kappa1 (by norm_num) hm)

private lemma fsProfile_const_rpow_lambdaUni_two {m : ℝ} (hm : 1 < m) :
    ((m - 1) / m) ^ (1 / (m - 1)) * lambdaUni 2 m ^ (1 / (m - 1)) =
      1 / TauCeti.roundSphereVolume 2 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hV := TauCeti.roundSphereVolume_pos 2
  have hlu : 0 ≤ lambdaUni 2 m := by rw [lambdaUni_def]; positivity
  have hmul : ((m - 1) / m) * lambdaUni 2 m = (TauCeti.roundSphereVolume 2)⁻¹ ^ (m - 1) := by
    rw [lambdaUni_def, Real.inv_rpow hV.le, one_div]; field_simp [hm1.ne', hm0.ne']
  rw [← Real.mul_rpow (div_nonneg hm1.le hm0.le) hlu, hmul,
    ← Real.rpow_mul (inv_nonneg.mpr hV.le), mul_one_div_cancel hm1.ne', Real.rpow_one, one_div]

private lemma abs_superquadFsLam2_sub_lambdaUni_le {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 2 m) (kappa1 2 m)) :
    |superquadFsLam2 m κ - lambdaUni 2 m| ≤ κ * superquadFsS2 m κ := by
  have hm1 : 1 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
  have hm0 : 0 < m := by linarith
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr hm1_pos
  have hκ0 : 0 < κ := (kappa2_pos (by norm_num) hm1).trans_le hκ.1
  have hη : etaBranch 2 m κ ≤ -1 := etaBranch_le_neg_one (by norm_num) hm hκ
  have hs_pos : 0 < superquadFsS2 m κ := (fsCenterRatio_mem_Ioo hm1 hη).1
  have hks_pos : 0 < κ * superquadFsS2 m κ := mul_pos hκ0 hs_pos
  have hlam_ge : κ * superquadFsS2 m κ ≤ superquadFsLam2 m κ := by
    rw [superquadFsLam2_def]; nlinarith
  set x₀ := defaultPole 2
  set ρ := superquadFsEquil2 m κ x₀
  have hprob := isProbDensity_superquadFsEquil2 hm hκ x₀
  rcases isProbDensity_iff.mp hprob with ⟨hρ_int, -, hρ_mass⟩
  set c : ℝ := ((m - 1) / m) ^ (1 / (m - 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hm1_pos hm0) _
  have hV_pos : 0 < TauCeti.roundSphereVolume 2 := TauCeti.roundSphereVolume_pos 2
  have hlu_pos : 0 < lambdaUni 2 m := by rw [lambdaUni_def]; positivity
  have hlow_pt : ∀ x : UnitSphere 2,
      c * (superquadFsLam2 m κ - κ * superquadFsS2 m κ) ^ (1 / (m - 1)) ≤ ρ x := fun x ↦ by
    dsimp only [ρ]
    rw [superquadFsEquil2_apply, fsProfile_apply]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    exact Real.rpow_le_rpow (sub_nonneg.mpr hlam_ge)
      (by nlinarith [Real.neg_one_le_cos (colatitude x₀ x)]) hα.le
  have hhigh_pt : ∀ x : UnitSphere 2,
      ρ x ≤ c * (superquadFsLam2 m κ + κ * superquadFsS2 m κ) ^ (1 / (m - 1)) := fun x ↦ by
    dsimp only [ρ]
    rw [superquadFsEquil2_apply, fsProfile_apply]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    exact Real.rpow_le_rpow (by nlinarith [Real.neg_one_le_cos (colatitude x₀ x)])
      (by nlinarith [Real.cos_le_one (colatitude x₀ x)]) hα.le
  have hlow_int := integral_mono (integrable_const _) hρ_int hlow_pt
  have hhigh_int := integral_mono hρ_int (integrable_const _) hhigh_pt
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul, hρ_mass] at hlow_int hhigh_int
  have hunit : TauCeti.roundSphereVolume 2 * (c * lambdaUni 2 m ^ (1 / (m - 1))) = 1 := by
    dsimp only [c]
    rw [fsProfile_const_rpow_lambdaUni_two hm1, one_div, mul_inv_cancel₀ hV_pos.ne']
  have hlow_int' := hlow_int.trans_eq hunit.symm
  have hhigh_int' := hunit.le.trans hhigh_int
  have hr1 : (superquadFsLam2 m κ - κ * superquadFsS2 m κ) ^ (1 / (m - 1)) ≤
      lambdaUni 2 m ^ (1 / (m - 1)) :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left hlow_int' hV_pos) hc_pos
  have hr2 : lambdaUni 2 m ^ (1 / (m - 1)) ≤
      (superquadFsLam2 m κ + κ * superquadFsS2 m κ) ^ (1 / (m - 1)) :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left hhigh_int' hV_pos) hc_pos
  have h1 : superquadFsLam2 m κ - κ * superquadFsS2 m κ ≤ lambdaUni 2 m :=
    (Real.rpow_le_rpow_iff (sub_nonneg.mpr hlam_ge) hlu_pos.le hα).mp hr1
  have h2 : lambdaUni 2 m ≤ superquadFsLam2 m κ + κ * superquadFsS2 m κ :=
    (Real.rpow_le_rpow_iff hlu_pos.le (by linarith) hα).mp hr2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- As $\kappa \to \kappa_1^-$, the Euler-Lagrange multiplier $\lambda_{\kappa,2}$ converges to
$\lambda_{\mathrm{uni}}$. -/
theorem tendsto_superquadFsLam2_nhdsLT_kappa1 {m : ℝ} (hm : 2 < m) :
    Tendsto (superquadFsLam2 m) (𝓝[<] kappa1 2 m) (𝓝 (lambdaUni 2 m)) := by
  have hks0 : Tendsto (fun κ ↦ κ * superquadFsS2 m κ) (𝓝[<] kappa1 2 m) (𝓝 0) := by
    have hid : Tendsto (fun κ : ℝ ↦ κ) (𝓝[<] kappa1 2 m) (𝓝 (kappa1 2 m)) :=
      continuous_id.continuousWithinAt
    simpa only [mul_zero] using hid.mul (tendsto_superquadFsS2_nhdsLT_kappa1 hm)
  have hlow : Tendsto (fun κ ↦ lambdaUni 2 m - κ * superquadFsS2 m κ) (𝓝[<] kappa1 2 m)
      (𝓝 (lambdaUni 2 m)) := by simpa only [sub_zero] using tendsto_const_nhds.sub hks0
  have hhigh : Tendsto (fun κ ↦ lambdaUni 2 m + κ * superquadFsS2 m κ) (𝓝[<] kappa1 2 m)
      (𝓝 (lambdaUni 2 m)) := by simpa only [add_zero] using tendsto_const_nhds.add hks0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsLT (kappa2_lt_kappa1 (by norm_num) hm)] with κ hκ
  · linarith [(abs_le.mp (abs_superquadFsLam2_sub_lambdaUni_le hm ⟨hκ.1.le, hκ.2⟩)).1]
  · linarith [(abs_le.mp (abs_superquadFsLam2_sub_lambdaUni_le hm ⟨hκ.1.le, hκ.2⟩)).2]

/-- As $\kappa \to \kappa_1^-$, the full-support equilibrium $\rho_{\kappa,2}$ converges
uniformly on $\mathbb{S}^2$ to the uniform distribution $\rho_{\mathrm{uni}}$. -/
theorem tendsto_superquadFsEquil2_uniform_nhdsLT_kappa1 {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2) :
    TendstoUniformly (fun κ ↦ superquadFsEquil2 m κ x₀) (uniformDensity 2) (𝓝[<] kappa1 2 m) := by
  have hm1 : 1 < m := by linarith
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm1)
  let g : ℝ → ℝ := fun u ↦ ((m - 1) / m) ^ (1 / (m - 1)) * u ^ (1 / (m - 1))
  have hg_cont : Continuous g := continuous_const.mul (Real.continuous_rpow_const hα.le)
  have hg_uni : g (lambdaUni 2 m) = 1 / TauCeti.roundSphereVolume 2 :=
    fsProfile_const_rpow_lambdaUni_two hm1
  have h2ks0 : Tendsto (fun κ ↦ 2 * (κ * superquadFsS2 m κ)) (𝓝[<] kappa1 2 m) (𝓝 0) := by
    have hid : Tendsto (fun κ : ℝ ↦ κ) (𝓝[<] kappa1 2 m) (𝓝 (kappa1 2 m)) :=
      continuous_id.continuousWithinAt
    simpa only [mul_zero] using (hid.mul (tendsto_superquadFsS2_nhdsLT_kappa1 hm)).const_mul 2
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := lambdaUni 2 m)) ε hε
  filter_upwards [Ioo_mem_nhdsLT (kappa2_lt_kappa1 (by norm_num) hm),
    h2ks0.eventually (Iio_mem_nhds hδ)] with κ hκ hsmall x
  have hκ_mem : κ ∈ Ico (kappa2 2 m) (kappa1 2 m) := ⟨hκ.1.le, hκ.2⟩
  have hκ0 : 0 < κ := (kappa2_pos (by norm_num) hm1).trans hκ.1
  have hs0 : 0 < superquadFsS2 m κ :=
    (fsCenterRatio_mem_Ioo hm1 (etaBranch_le_neg_one (by norm_num) hm hκ_mem)).1
  have hdist_arg : dist (superquadFsLam2 m κ + κ * superquadFsS2 m κ * Real.cos (colatitude x₀ x))
      (lambdaUni 2 m) < δ := by
    rw [Real.dist_eq]
    have htri := abs_add_le (superquadFsLam2 m κ - lambdaUni 2 m)
      (κ * superquadFsS2 m κ * Real.cos (colatitude x₀ x))
    have hrew : superquadFsLam2 m κ + κ * superquadFsS2 m κ * Real.cos (colatitude x₀ x) -
        lambdaUni 2 m = (superquadFsLam2 m κ - lambdaUni 2 m) +
          κ * superquadFsS2 m κ * Real.cos (colatitude x₀ x) := by ring
    have hcos_bd : |κ * superquadFsS2 m κ * Real.cos (colatitude x₀ x)| ≤ κ * superquadFsS2 m κ :=
      by
      rw [abs_mul, abs_of_pos (mul_pos hκ0 hs0)]
      exact mul_le_of_le_one_right (mul_pos hκ0 hs0).le (Real.abs_cos_le_one _)
    have hlam_bd := abs_superquadFsLam2_sub_lambdaUni_le hm hκ_mem
    rw [hrew]; linarith
  rw [dist_comm, superquadFsEquil2_apply, fsProfile_apply, uniformDensity_apply, ← hg_uni]
  exact hδ_prop hdist_arg

/-- As $\kappa \to \kappa_1^-$, the unified second branch $\rho_{\kappa,2}$ converges uniformly
on $\mathbb{S}^2$ to the uniform distribution $\rho_{\mathrm{uni}}$. -/
theorem tendsto_superquadEquil2_uniform_nhdsLT_kappa1 {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2) :
    TendstoUniformly (fun κ ↦ superquadEquil2 m κ x₀) (uniformDensity 2) (𝓝[<] kappa1 2 m) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards
    [Metric.tendstoUniformly_iff.mp (tendsto_superquadFsEquil2_uniform_nhdsLT_kappa1 hm x₀) ε hε,
     Ioo_mem_nhdsLT (kappa2_lt_kappa1 (by norm_num) hm)] with κ hdist hκ x
  rw [superquadEquil2_eq_fsEquil2 hm hκ.1.le x₀]
  exact hdist x

private lemma superquadEquil1_eq_zero_of_lt_colatitude {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ x : UnitSphere 2) (hx : phiBranch1 m κ < colatitude x₀ x) :
    superquadEquil1 m κ x₀ x = 0 := by
  have hm1 : 1 < m := by linarith
  have hφ := phiBranch1_mem_Ioo_pi hm hκ
  have hκ0 : 0 < κ := (kappa3_pos hm).trans_le hκ
  have hs0 : 0 < superquadS1 m κ := (csCenterRatio_mem_Ioo (by norm_num) hm1 ⟨hφ.1, hφ.2.le⟩).1
  have hks : 0 < κ * superquadS1 m κ := mul_pos hκ0 hs0
  have hdiv : -superquadLam1 m κ / (κ * superquadS1 m κ) = Real.cos (phiBranch1 m κ) := by
    rw [superquadLam1_def, show -(-κ * superquadS1 m κ * Real.cos (phiBranch1 m κ)) =
      (κ * superquadS1 m κ) * Real.cos (phiBranch1 m κ) by ring, mul_div_cancel_left₀ _ hks.ne']
  rw [superquadEquil1_apply, csProfile_apply, hdiv, Real.arccos_cos hφ.1.le hφ.2.le,
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hx)]

/-- Weak convergence of $\rho_{\kappa,1}$ to the Dirac delta at $x_0$ as $\kappa \to \infty$: for
every continuous test function $f : \mathbb{S}^2 \to \mathbb{R}$,
$\int_{\mathbb{S}^2} f(x)\,\rho_{\kappa,1}(x)\,\mathrm{d}S(x) \to f(x_0)$. -/
theorem tendsto_integral_mul_superquadEquil1_atTop {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2)
    {f : UnitSphere 2 → ℝ} (hf : Continuous f) :
    Tendsto (fun κ ↦ ∫ x, f x * superquadEquil1 m κ x₀ x ∂sphereMeasure 2) atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x₀)) (ε / 2)
    (half_pos hε)
  have hsqrt_cont : Continuous fun θ : ℝ ↦ Real.sqrt (2 - 2 * Real.cos θ) := by fun_prop
  have hsqrt0 : Real.sqrt (2 - 2 * Real.cos 0) = 0 := by simp
  obtain ⟨η, hη, hη_prop⟩ :=
    Metric.continuousAt_iff.mp (hsqrt_cont.continuousAt (x := 0)) δ hδ
  simp only [Real.dist_eq, sub_zero, hsqrt0] at hη_prop
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_phiBranch1_atTop hm)) η hη
  refine ⟨max K (kappa3 m), fun κ hκ ↦ ?_⟩
  have hκK : K ≤ κ := (le_max_left _ _).trans hκ
  have hκ3 : kappa3 m ≤ κ := (le_max_right _ _).trans hκ
  have hφ_lt : phiBranch1 m κ < η := by
    have hd := hK κ hκK
    rw [Real.dist_eq, sub_zero, abs_of_pos (phiBranch1_mem_Ioc hm hκ3).1] at hd
    exact hd
  have hprob := isProbDensity_superquadEquil1 hm hκ3 x₀
  rcases isProbDensity_iff.mp hprob with ⟨hρ_int, hρ_nn, hρ_mass⟩
  have hf_bdd : ∃ M : ℝ, ∀ x : UnitSphere 2, |f x| ≤ M := by
    obtain ⟨x_max, -, hx_max⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, mem_univ x₀⟩
      hf.abs.continuousOn
    exact ⟨|f x_max|, fun x ↦ hx_max (mem_univ x)⟩
  obtain ⟨M, hM⟩ := hf_bdd
  have hfρ_int : Integrable (fun x ↦ f x * superquadEquil1 m κ x₀ x) (sphereMeasure 2) :=
    (hρ_int.norm.const_mul M).mono'
      (hf.aestronglyMeasurable.mul hρ_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _))
  have hcρ_int : Integrable (fun x ↦ f x₀ * superquadEquil1 m κ x₀ x) (sphereMeasure 2) :=
    hρ_int.const_mul _
  have hdiff_eq : (∫ x, f x * superquadEquil1 m κ x₀ x ∂sphereMeasure 2) - f x₀ =
      ∫ x, (f x - f x₀) * superquadEquil1 m κ x₀ x ∂sphereMeasure 2 := by
    have hc_val : ∫ x, f x₀ * superquadEquil1 m κ x₀ x ∂sphereMeasure 2 = f x₀ := by
      rw [integral_const_mul, hρ_mass, mul_one]
    calc (∫ x, f x * superquadEquil1 m κ x₀ x ∂sphereMeasure 2) - f x₀
        = (∫ x, f x * superquadEquil1 m κ x₀ x ∂sphereMeasure 2) -
            ∫ x, f x₀ * superquadEquil1 m κ x₀ x ∂sphereMeasure 2 := by rw [hc_val]
      _ = ∫ x, (f x * superquadEquil1 m κ x₀ x -
            f x₀ * superquadEquil1 m κ x₀ x) ∂sphereMeasure 2 :=
            (integral_sub hfρ_int hcρ_int).symm
      _ = ∫ x, (f x - f x₀) * superquadEquil1 m κ x₀ x ∂sphereMeasure 2 :=
            integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hpt : ∀ᵐ x ∂sphereMeasure 2,
      ‖(f x - f x₀) * superquadEquil1 m κ x₀ x‖ ≤ (ε / 2) * superquadEquil1 m κ x₀ x := by
    filter_upwards [hρ_nn] with x hx_nn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx_nn]
    rcases le_or_gt (colatitude x₀ x) (phiBranch1 m κ) with hle | hgt
    · have hθ_abs : |colatitude x₀ x| < η := by
        rw [abs_of_nonneg (colatitude_mem_Icc x₀ x).1]
        exact hle.trans_lt hφ_lt
      have hdist_lt : dist x x₀ < δ := by
        have hsq : ‖(x : AmbientSpace 2) - (x₀ : AmbientSpace 2)‖ ^ 2 =
            2 - 2 * Real.cos (colatitude x₀ x) := by
          rw [norm_sub_sq_unitSphere, real_inner_comm, cos_colatitude]
        have hsqrt_eq : dist x x₀ = Real.sqrt (2 - 2 * Real.cos (colatitude x₀ x)) := by
          rw [Subtype.dist_eq, dist_eq_norm, ← hsq, Real.sqrt_sq (norm_nonneg _)]
        have hbd := hη_prop hθ_abs
        rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hbd
        rwa [hsqrt_eq]
      exact mul_le_mul_of_nonneg_right (hδ_prop hdist_lt).le hx_nn
    · rw [superquadEquil1_eq_zero_of_lt_colatitude hm hκ3 x₀ x hgt, mul_zero, mul_zero]
  have hnorm_le : ‖∫ x, (f x - f x₀) * superquadEquil1 m κ x₀ x ∂sphereMeasure 2‖ ≤ ε / 2 := by
    calc ‖∫ x, (f x - f x₀) * superquadEquil1 m κ x₀ x ∂sphereMeasure 2‖
        ≤ ∫ x, ‖(f x - f x₀) * superquadEquil1 m κ x₀ x‖ ∂sphereMeasure 2 :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, (ε / 2) * superquadEquil1 m κ x₀ x ∂sphereMeasure 2 :=
          integral_mono_ae (hfρ_int.sub hcρ_int |>.congr
              (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)).norm
            (hρ_int.const_mul _) hpt
      _ = ε / 2 := by rw [integral_const_mul, hρ_mass, mul_one]
  rw [Real.dist_eq, hdiff_eq]
  exact hnorm_le.trans_lt (half_lt_self hε)

/-- Measure-integral form of Dirac-delta concentration of $\rho_{\kappa,1}\,\mathrm{d}S$ at
$x_0$ as $\kappa \to \infty$. -/
theorem tendsto_integral_densityMeasure_superquadEquil1_atTop {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere 2) {f : UnitSphere 2 → ℝ} (hf : Continuous f) :
    Tendsto (fun κ ↦ ∫ x, f x ∂densityMeasure 2 (superquadEquil1 m κ x₀)) atTop (𝓝 (f x₀)) := by
  refine (tendsto_integral_mul_superquadEquil1_atTop hm x₀ hf).congr' ?_
  filter_upwards [Ici_mem_atTop (kappa3 m)] with κ hκ
  have hprob := isProbDensity_superquadEquil1 hm hκ x₀
  rcases isProbDensity_iff.mp hprob with ⟨hρ_int, hρ_nn, -⟩
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hρ_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hρ_nn.mono fun x hx ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

/-! ### Canonical-profile bridge, branch distinctness, and equilibrium classification -/

private lemma canonicalProfile_superquadS1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ : UnitSphere 2) :
    let s := superquadS1 m κ
    s ∈ Ioo (criticalS 2 m) 1 ∧ effectiveKappa 2 m s = κ ∧
      canonicalProfile 2 m s x₀ = superquadEquil1 m κ x₀ := by
  intro s
  have hm1 : 1 < m := by linarith
  have hφ := phiBranch1_mem_Ioo_pi hm hκ
  have hφ_Ioc : phiBranch1 m κ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
  have hs_lt1 : s < 1 := (csCenterRatio_mem_Ioo (by norm_num) hm1 hφ_Ioc).2
  have hs_gt : criticalS 2 m < s := by
    rw [← csCenterRatio_pi_eq_criticalS]
    exact strictAntiOn_csCenterRatio (by norm_num) hm1 hφ_Ioc ⟨Real.pi_pos, le_rfl⟩ hφ.2
  have hs_Ico : s ∈ Ico (criticalS 2 m) 1 := ⟨hs_gt.le, hs_lt1⟩
  have hφ_s : csPhiOfS 2 m s = phiBranch1 m κ := csPhiOfS_csCenterRatio (by norm_num) hm1 hφ_Ioc
  have heff : effectiveKappa 2 m s = κ := by
    rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 hs_Ico, hφ_s, transitionF_phiBranch1 hm hκ,
      inv_inv]
  have hsc := criticalS_mem_Ioo (d := 2) hm1
  have hlam : canonicalLambda 2 m s = superquadLam1 m κ := by
    rw [canonicalLambda_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hsc.1.trans hs_gt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_gt), heff, hφ_s, superquadLam1_def]
  refine ⟨⟨hs_gt, hs_lt1⟩, heff, ?_⟩
  rw [canonicalProfile_eq_csProfile (by norm_num) hm1 hs_Ico x₀, heff, hlam, superquadEquil1_def]

private lemma canonicalProfile_superquadCsS2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) (x₀ : UnitSphere 2) :
    let s := superquadCsS2 m κ
    s ∈ Ico (criticalS 2 m) 1 ∧ effectiveKappa 2 m s = κ ∧
      canonicalProfile 2 m s x₀ = superquadCsEquil2 m κ x₀ := by
  intro s
  have hm1 : 1 < m := by linarith
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hφ_Icc := phiBranch2_mem_Icc hm hκ
  have hφ_Ioc : phiBranch2 m κ ∈ Ioc 0 Real.pi := ⟨hb.1.trans_le hφ_Icc.1, hφ_Icc.2⟩
  have hs_mem : s ∈ Ico (criticalS 2 m) 1 := (bijOn_csCenterRatio (by norm_num) hm1).mapsTo hφ_Ioc
  have hφ_s : csPhiOfS 2 m s = phiBranch2 m κ := csPhiOfS_csCenterRatio (by norm_num) hm1 hφ_Ioc
  have heff : effectiveKappa 2 m s = κ := by
    rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 hs_mem, hφ_s, transitionF_phiBranch2 hm hκ,
      inv_inv]
  have hsc := criticalS_mem_Ioo (d := 2) hm1
  have hlam : canonicalLambda 2 m s = superquadCsLam2 m κ := by
    rcases eq_or_lt_of_le hs_mem.1 with hsc_eq | hsc_lt
    · have hκ_eq : κ = kappa2 2 m := by
        rw [← heff, ← hsc_eq, effectiveKappa_criticalS hm1]
      rw [← hsc_eq, canonicalLambda_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsc.1),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, effectiveKappa_criticalS hm1,
        fsEtaOfS_criticalS hm1, superquadCsLam2_def, hκ_eq, phiBranch2_kappa2 hm, Real.cos_pi,
        superquadCsS2_def, phiBranch2_kappa2 hm, csCenterRatio_pi, criticalS_def]
    · rw [canonicalLambda_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hsc.1.trans hsc_lt)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsc_lt), heff, hφ_s,
        superquadCsLam2_def]
  refine ⟨hs_mem, heff, ?_⟩
  rw [canonicalProfile_eq_csProfile (by norm_num) hm1 hs_mem x₀, heff, hlam, superquadCsEquil2_def]

private lemma canonicalProfile_superquadFsS2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 2 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    let s := superquadFsS2 m κ
    s ∈ Ioc 0 (criticalS 2 m) ∧ effectiveKappa 2 m s = κ ∧
      canonicalProfile 2 m s x₀ = superquadFsEquil2 m κ x₀ := by
  intro s
  have hm1 : 1 < m := by linarith
  have hη : etaBranch 2 m κ ≤ -1 := etaBranch_le_neg_one (by norm_num) hm hκ
  have hs_mem : s ∈ Ioc 0 (criticalS 2 m) := (bijOn_fsCenterRatio (d := 2) hm1).mapsTo hη
  have hη_s : fsEtaOfS 2 m s = etaBranch 2 m κ := fsEtaOfS_fsCenterRatio hm1 hη
  have heff : effectiveKappa 2 m s = κ := by
    rw [effectiveKappa_of_mem_Ioc hs_mem, hη_s, transitionH_etaBranch (by norm_num) hm hκ, inv_inv]
  have hlam : canonicalLambda 2 m s = superquadFsLam2 m κ := by
    rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_mem.1),
      ite_eq_left_iff.mpr fun h ↦ absurd hs_mem.2 h, heff, hη_s, superquadFsLam2_def]
  refine ⟨hs_mem, heff, ?_⟩
  rw [canonicalProfile_eq_fsProfile (by norm_num) hm1 hs_mem x₀, heff, hlam, superquadFsEquil2_def]

private lemma effectiveKappa_Ioo_of_lt_criticalS {m s : ℝ} (hm : 2 < m)
    (hs : s ∈ Ioo 0 (criticalS 2 m)) :
    effectiveKappa 2 m s ∈ Ioo (kappa2 2 m) (kappa1 2 m) := by
  have hm1 : 1 < m := by linarith
  have hη_lt : fsEtaOfS 2 m s < -1 := by
    simpa only [fsEtaOfS_criticalS hm1] using
      strictMonoOn_fsEtaOfS hm1 ⟨hs.1, hs.2.le⟩ ⟨(criticalS_mem_Ioo hm1).1, le_rfl⟩ hs.2
  have hH_pos : 0 < transitionH 2 m (fsEtaOfS 2 m s) :=
    transitionH_pos (by norm_num) hm1 hη_lt.le
  have hk1_pos : 0 < (kappa1 2 m)⁻¹ := inv_pos.mpr (kappa1_pos (by linarith))
  have hH_lt : transitionH 2 m (fsEtaOfS 2 m s) < (kappa2 2 m)⁻¹ := by
    rw [kappa2_def, inv_inv]
    exact strictMonoOn_transitionH (by norm_num) hm hη_lt.le le_rfl hη_lt
  have hH_gt : (kappa1 2 m)⁻¹ < transitionH 2 m (fsEtaOfS 2 m s) := by
    have hmono := strictMonoOn_transitionH (d := 2) (by norm_num) hm
    have hge : (kappa1 2 m)⁻¹ ≤ transitionH 2 m (fsEtaOfS 2 m s - 1) := by
      refine le_of_tendsto (tendsto_transitionH_atBot (by norm_num) hm1) ?_
      filter_upwards [Iic_mem_atBot (fsEtaOfS 2 m s - 1)] with t ht
      have ht' : t ≤ fsEtaOfS 2 m s - 1 := ht
      exact hmono.monotoneOn (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by linarith)) ht'
    exact hge.trans_lt (hmono (mem_Iic.mpr (by linarith)) hη_lt.le (by linarith))
  rw [effectiveKappa_of_mem_Ioc ⟨hs.1, hs.2.le⟩]
  exact ⟨by simpa only [inv_inv] using inv_strictAnti₀ hH_pos hH_lt,
    by simpa only [inv_inv] using inv_strictAnti₀ hk1_pos hH_gt⟩

private lemma kappa3_le_effectiveKappa_of_ge_criticalS {m s : ℝ} (hm : 2 < m)
    (hs : s ∈ Ico (criticalS 2 m) 1) : kappa3 m ≤ effectiveKappa 2 m s := by
  have hm1 : 1 < m := by linarith
  have hφ := csPhiOfS_mem_Ioc (by norm_num) hm1 hs
  have hF_le : transitionF 2 m (csPhiOfS 2 m s) ≤ (kappa3 m)⁻¹ := by
    rw [kappa3_def, inv_inv]
    by_cases heq : csPhiOfS 2 m s = barPhi m
    · rw [heq]
    · exact (transitionF_two_lt_barPhi hm hφ heq).le
  rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 hs]
  simpa only [inv_inv] using
    inv_anti₀ (transitionF_pos (by norm_num) hm1 hφ) hF_le

/-- For $m > 2$ and $\kappa \ge \kappa_3$, `superquadEquil1 m κ x₀` is a variational
equilibrium. -/
theorem isEquilibrium_superquadEquil1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ : UnitSphere 2) : IsEquilibrium 2 m κ (superquadEquil1 m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ0 : 0 ≤ κ := ((kappa3_pos hm).trans_le hκ).le
  obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadS1 hm hκ x₀
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hκ0]
  exact Or.inr ⟨superquadS1 m κ, ⟨(criticalS_mem_Ioo hm1).1.trans hs_mem.1, hs_mem.2⟩, x₀,
    heff, hprof ▸ EventuallyEq.rfl⟩

/-- For $m > 2$ and $\kappa \in [\kappa_3, \kappa_2]$, `superquadCsEquil2 m κ x₀` is a
variational equilibrium. -/
theorem isEquilibrium_superquadCsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) (x₀ : UnitSphere 2) :
    IsEquilibrium 2 m κ (superquadCsEquil2 m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ0 : 0 ≤ κ := ((kappa3_pos hm).trans_le hκ.1).le
  obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadCsS2 hm hκ x₀
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hκ0]
  exact Or.inr ⟨superquadCsS2 m κ, ⟨(criticalS_mem_Ioo hm1).1.trans_le hs_mem.1, hs_mem.2⟩, x₀,
    heff, hprof ▸ EventuallyEq.rfl⟩

/-- For $m > 2$ and $\kappa \in [\kappa_2, \kappa_1)$, `superquadFsEquil2 m κ x₀` is a
variational equilibrium. -/
theorem isEquilibrium_superquadFsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 2 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    IsEquilibrium 2 m κ (superquadFsEquil2 m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ0 : 0 ≤ κ := ((kappa2_pos (by norm_num) hm1).trans_le hκ.1).le
  obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadFsS2 hm hκ x₀
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hκ0]
  exact Or.inr ⟨superquadFsS2 m κ, ⟨hs_mem.1, hs_mem.2.trans_lt (criticalS_mem_Ioo hm1).2⟩, x₀,
    heff, hprof ▸ EventuallyEq.rfl⟩

/-- For $m > 2$ and $\kappa \in [\kappa_3, \kappa_1)$, `superquadEquil2 m κ x₀` is a
variational equilibrium. -/
theorem isEquilibrium_superquadEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    IsEquilibrium 2 m κ (superquadEquil2 m κ x₀) := by
  rcases le_or_gt κ (kappa2 2 m) with hle | hgt
  · rw [superquadEquil2_eq_csEquil2 hle]
    exact isEquilibrium_superquadCsEquil2 hm ⟨hκ.1, hle⟩ x₀
  · rw [superquadEquil2_eq_fsEquil2 hm hgt.le]
    exact isEquilibrium_superquadFsEquil2 hm ⟨hgt.le, hκ.2⟩ x₀

/-- For $m > 2$, $d = 2$, and $0 \le \kappa < \kappa_3$, the uniform distribution
$\rho_{\mathrm{uni}}$ is the unique variational equilibrium (up to a.e. equality). -/
theorem isEquilibrium_iff_superquad_lt_kappa3 {m κ : ℝ} (hm : 2 < m) (hκ0 : 0 ≤ κ)
    (hκ3 : κ < kappa3 m) {ρ : UnitSphere 2 → ℝ} :
    IsEquilibrium 2 m κ ρ ↔ ρ =ᵐ[sphereMeasure 2] uniformDensity 2 := by
  have hm1 : 1 < m := by linarith
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hκ0]
  refine ⟨fun h ↦ h.elim id fun ⟨s, hs, _, heff, _⟩ ↦ ?_, Or.inl⟩
  rcases lt_or_ge s (criticalS 2 m) with hlt | hge
  · have hk := (kappa3_lt_kappa2 hm).trans (effectiveKappa_Ioo_of_lt_criticalS hm ⟨hs.1, hlt⟩).1
    linarith [heff ▸ hk]
  · have hk := kappa3_le_effectiveKappa_of_ge_criticalS hm ⟨hge, hs.2⟩
    linarith [heff ▸ hk]

/-- For $m > 2$, $d = 2$, and $\kappa = \kappa_3$, every variational equilibrium is a.e. equal
either to $\rho_{\mathrm{uni}}$ or to `superquadEquil1 m (kappa3 m) x₀` (which coincides with
`superquadCsEquil2 m (kappa3 m) x₀`) for some pole $x_0 \in \mathbb{S}^2$. -/
theorem isEquilibrium_iff_superquad_kappa3 {m : ℝ} (hm : 2 < m) {ρ : UnitSphere 2 → ℝ} :
    IsEquilibrium 2 m (kappa3 m) ρ ↔
      ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
        ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m (kappa3 m) x₀ := by
  have hm1 : 1 < m := by linarith
  have hk30 : 0 < kappa3 m := kappa3_pos hm
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hk30.le]
  refine ⟨Or.imp id fun ⟨s, hs, x₀, heff, hae⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hge : criticalS 2 m ≤ s := by
      by_contra hlt
      have hk := (kappa3_lt_kappa2 hm).trans
        (effectiveKappa_Ioo_of_lt_criticalS hm ⟨hs.1, lt_of_not_ge hlt⟩).1
      linarith [heff ▸ hk]
    have hφ_Ioc := csPhiOfS_mem_Ioc (by norm_num) hm1 ⟨hge, hs.2⟩
    have hF : transitionF 2 m (csPhiOfS 2 m s) = (kappa3 m)⁻¹ := by
      rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 ⟨hge, hs.2⟩] at heff
      rw [← heff, inv_inv]
    have hφ_eq := (transitionF_two_eq_inv_kappa3_iff hm).mp ⟨hφ_Ioc, hF⟩
    have hs_eq : s = superquadS1 m (kappa3 m) := by
      rw [superquadS1_def, phiBranch1_kappa3 hm, ← hφ_eq,
        csCenterRatio_csPhiOfS (by norm_num) hm1 ⟨hge, hs.2⟩]
    refine ⟨x₀, hae.trans ?_⟩
    rw [hs_eq, (canonicalProfile_superquadS1 hm le_rfl x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadS1 hm le_rfl x₀
      exact Or.inr ⟨superquadS1 m (kappa3 m),
        ⟨(criticalS_mem_Ioo hm1).1.trans hs_mem.1, hs_mem.2⟩, x₀, heff, hprof ▸ hae⟩

/-- For $m > 2$, $d = 2$, and $\kappa \in (\kappa_3, \kappa_2)$, every variational equilibrium is
a.e. equal to $\rho_{\mathrm{uni}}$, `superquadEquil1 m κ x₀`, or `superquadCsEquil2 m κ x₀`
for some pole $x_0 \in \mathbb{S}^2$. -/
theorem isEquilibrium_iff_superquad_Ioo_kappa3_kappa2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 m) (kappa2 2 m)) {ρ : UnitSphere 2 → ℝ} :
    IsEquilibrium 2 m κ ρ ↔
      ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀) ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadCsEquil2 m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ0 : 0 ≤ κ := ((kappa3_pos hm).trans hκ.1).le
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hκ0]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with huni | ⟨s, hs, x₀, heff, hae⟩
    · exact Or.inl huni
    · have hgt : criticalS 2 m < s := by
        by_contra hle
        rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt | rfl
        · linarith [(effectiveKappa_Ioo_of_lt_criticalS hm ⟨hs.1, hlt⟩).1, heff, hκ.2]
        · rw [effectiveKappa_criticalS hm1] at heff; linarith [hκ.2]
      have hφ_Ioc := csPhiOfS_mem_Ioc (by norm_num) hm1 ⟨hgt.le, hs.2⟩
      have hF : transitionF 2 m (csPhiOfS 2 m s) = κ⁻¹ := by
        rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 ⟨hgt.le, hs.2⟩] at heff
        rw [← heff, inv_inv]
      rcases (transitionF_two_eq_inv_iff_of_mem_Ioo hm hκ).mp ⟨hφ_Ioc, hF⟩ with hφ1 | hφ2
      · have hs_eq : s = superquadS1 m κ := by
          rw [superquadS1_def, ← hφ1, csCenterRatio_csPhiOfS (by norm_num) hm1 ⟨hgt.le, hs.2⟩]
        refine Or.inr (Or.inl ⟨x₀, hae.trans ?_⟩)
        rw [hs_eq, (canonicalProfile_superquadS1 hm hκ.1.le x₀).2.2]
      · have hs_eq : s = superquadCsS2 m κ := by
          rw [superquadCsS2_def, ← hφ2, csCenterRatio_csPhiOfS (by norm_num) hm1 ⟨hgt.le, hs.2⟩]
        refine Or.inr (Or.inr ⟨x₀, hae.trans ?_⟩)
        rw [hs_eq, (canonicalProfile_superquadCsS2 hm ⟨hκ.1.le, hκ.2.le⟩ x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩ | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadS1 hm hκ.1.le x₀
      exact Or.inr ⟨superquadS1 m κ,
        ⟨(criticalS_mem_Ioo hm1).1.trans hs_mem.1, hs_mem.2⟩, x₀, heff, hprof ▸ hae⟩
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadCsS2 hm ⟨hκ.1.le, hκ.2.le⟩ x₀
      exact Or.inr ⟨superquadCsS2 m κ,
        ⟨(criticalS_mem_Ioo hm1).1.trans_le hs_mem.1, hs_mem.2⟩, x₀, heff, hprof ▸ hae⟩

/-- For $m > 2$, $d = 2$, and $\kappa = \kappa_2(2, m)$, every variational equilibrium is a.e.
equal to $\rho_{\mathrm{uni}}$, `superquadEquil1 m (kappa2 2 m) x₀`, or
`superquadCsEquil2 m (kappa2 2 m) x₀` (equivalently `superquadFsEquil2 m (kappa2 2 m) x₀`) for some
pole $x_0 \in \mathbb{S}^2$. -/
theorem isEquilibrium_iff_superquad_kappa2 {m : ℝ} (hm : 2 < m) {ρ : UnitSphere 2 → ℝ} :
    IsEquilibrium 2 m (kappa2 2 m) ρ ↔
      ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m (kappa2 2 m) x₀) ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadCsEquil2 m (kappa2 2 m) x₀) := by
  have hm1 : 1 < m := by linarith
  have hk32 := kappa3_lt_kappa2 hm
  have hk20 : 0 < kappa2 2 m := kappa2_pos (by norm_num) hm1
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hk20.le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with huni | ⟨s, hs, x₀, heff, hae⟩
    · exact Or.inl huni
    · have hge : criticalS 2 m ≤ s := by
        by_contra hlt
        linarith [(effectiveKappa_Ioo_of_lt_criticalS hm ⟨hs.1, lt_of_not_ge hlt⟩).1, heff]
      have hφ_Ioc := csPhiOfS_mem_Ioc (by norm_num) hm1 ⟨hge, hs.2⟩
      have hF : transitionF 2 m (csPhiOfS 2 m s) = (kappa2 2 m)⁻¹ := by
        rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 ⟨hge, hs.2⟩] at heff
        rw [← heff, inv_inv]
      rcases (transitionF_two_eq_inv_kappa2_iff hm).1.mp ⟨hφ_Ioc, hF⟩ with hφ1 | hφ2
      · have hs_eq : s = superquadS1 m (kappa2 2 m) := by
          rw [superquadS1_def, ← hφ1, csCenterRatio_csPhiOfS (by norm_num) hm1 ⟨hge, hs.2⟩]
        refine Or.inr (Or.inl ⟨x₀, hae.trans ?_⟩)
        rw [hs_eq, (canonicalProfile_superquadS1 hm hk32.le x₀).2.2]
      · have hs_eq : s = superquadCsS2 m (kappa2 2 m) := by
          rw [superquadCsS2_def, phiBranch2_kappa2 hm, ← hφ2,
            csCenterRatio_csPhiOfS (by norm_num) hm1 ⟨hge, hs.2⟩]
        refine Or.inr (Or.inr ⟨x₀, hae.trans ?_⟩)
        rw [hs_eq, (canonicalProfile_superquadCsS2 hm ⟨hk32.le, le_rfl⟩ x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩ | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadS1 hm hk32.le x₀
      exact Or.inr ⟨superquadS1 m (kappa2 2 m),
        ⟨(criticalS_mem_Ioo hm1).1.trans hs_mem.1, hs_mem.2⟩, x₀, heff, hprof ▸ hae⟩
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadCsS2 hm ⟨hk32.le, le_rfl⟩ x₀
      exact Or.inr ⟨superquadCsS2 m (kappa2 2 m),
        ⟨(criticalS_mem_Ioo hm1).1.trans_le hs_mem.1, hs_mem.2⟩, x₀, heff, hprof ▸ hae⟩

/-- For $m > 2$, $d = 2$, and $\kappa \in (\kappa_2, \kappa_1)$, every variational equilibrium is
a.e. equal to $\rho_{\mathrm{uni}}$, `superquadEquil1 m κ x₀`, or `superquadFsEquil2 m κ x₀`
for some pole $x_0 \in \mathbb{S}^2$. -/
theorem isEquilibrium_iff_superquad_Ioo_kappa2_kappa1 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 2 m) (kappa1 2 m)) {ρ : UnitSphere 2 → ℝ} :
    IsEquilibrium 2 m κ ρ ↔
      ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀) ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadFsEquil2 m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hk3 := (kappa3_lt_kappa2 hm).trans hκ.1
  have hκ0 : 0 ≤ κ := ((kappa3_pos hm).trans hk3).le
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hκ0]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with huni | ⟨s, hs, x₀, heff, hae⟩
    · exact Or.inl huni
    · rcases lt_trichotomy s (criticalS 2 m) with hlt | rfl | hgt
      · have hη_lt := fsEtaOfS_le_neg_one hm1 ⟨hs.1, hlt.le⟩
        have hH : transitionH 2 m (fsEtaOfS 2 m s) = κ⁻¹ := by
          rw [effectiveKappa_of_mem_Ioc ⟨hs.1, hlt.le⟩] at heff
          rw [← heff, inv_inv]
        have hη_eq := (eq_etaBranch_iff (by norm_num) hm ⟨hκ.1.le, hκ.2⟩ hη_lt).mp hH
        have hs_eq : s = superquadFsS2 m κ := by
          rw [superquadFsS2_def, ← hη_eq, fsCenterRatio_fsEtaOfS hm1 ⟨hs.1, hlt.le⟩]
        refine Or.inr (Or.inr ⟨x₀, hae.trans ?_⟩)
        rw [hs_eq, (canonicalProfile_superquadFsS2 hm ⟨hκ.1.le, hκ.2⟩ x₀).2.2]
      · rw [effectiveKappa_criticalS hm1] at heff; exact absurd hκ.1 (by linarith)
      · have hφ_Ioc := csPhiOfS_mem_Ioc (by norm_num) hm1 ⟨hgt.le, hs.2⟩
        have hF : transitionF 2 m (csPhiOfS 2 m s) = κ⁻¹ := by
          rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 ⟨hgt.le, hs.2⟩] at heff
          rw [← heff, inv_inv]
        have hφ_eq := (transitionF_two_eq_inv_iff_of_gt_kappa2 hm hκ.1).mp ⟨hφ_Ioc, hF⟩
        have hs_eq : s = superquadS1 m κ := by
          rw [superquadS1_def, ← hφ_eq, csCenterRatio_csPhiOfS (by norm_num) hm1 ⟨hgt.le, hs.2⟩]
        refine Or.inr (Or.inl ⟨x₀, hae.trans ?_⟩)
        rw [hs_eq, (canonicalProfile_superquadS1 hm hk3.le x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩ | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadS1 hm hk3.le x₀
      exact Or.inr ⟨superquadS1 m κ,
        ⟨(criticalS_mem_Ioo hm1).1.trans hs_mem.1, hs_mem.2⟩, x₀, heff, hprof ▸ hae⟩
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadFsS2 hm ⟨hκ.1.le, hκ.2⟩ x₀
      exact Or.inr ⟨superquadFsS2 m κ,
        ⟨hs_mem.1, hs_mem.2.trans_lt (criticalS_mem_Ioo hm1).2⟩, x₀, heff, hprof ▸ hae⟩

/-- Unified equilibrium classification on $\kappa \in (\kappa_3, \kappa_1)$ for $m > 2$ and
$d = 2$. -/
theorem isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 m) (kappa1 2 m)) {ρ : UnitSphere 2 → ℝ} :
    IsEquilibrium 2 m κ ρ ↔
      ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀) ∨
        (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil2 m κ x₀) := by
  rcases lt_trichotomy κ (kappa2 2 m) with hlt | rfl | hgt
  · simp_rw [superquadEquil2_eq_csEquil2 hlt.le]
    exact isEquilibrium_iff_superquad_Ioo_kappa3_kappa2 hm ⟨hκ.1, hlt⟩
  · simp_rw [superquadEquil2_eq_csEquil2 le_rfl]
    exact isEquilibrium_iff_superquad_kappa2 hm
  · simp_rw [superquadEquil2_eq_fsEquil2 hm hgt.le]
    exact isEquilibrium_iff_superquad_Ioo_kappa2_kappa1 hm ⟨hgt, hκ.2⟩

/-- For $m > 2$, $d = 2$, and $\kappa \ge \kappa_1(2, m)$, every variational equilibrium is a.e.
equal either to $\rho_{\mathrm{uni}}$ or to `superquadEquil1 m κ x₀` for some pole
$x_0 \in \mathbb{S}^2$. -/
theorem isEquilibrium_iff_superquad_ge_kappa1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa1 2 m ≤ κ)
    {ρ : UnitSphere 2 → ℝ} :
    IsEquilibrium 2 m κ ρ ↔
      ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
        ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀ := by
  have hm1 : 1 < m := by linarith
  have hk2 := (kappa2_lt_kappa1 (by norm_num) hm).trans_le hκ
  have hk3 := (kappa3_lt_kappa2 hm).trans hk2
  have hκ0 : 0 ≤ κ := ((kappa3_pos hm).trans hk3).le
  rw [isEquilibrium_iff_canonicalProfile (by norm_num) hm1 hκ0]
  refine ⟨Or.imp id fun ⟨s, hs, x₀, heff, hae⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hgt : criticalS 2 m < s := by
      by_contra hle
      rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt | rfl
      · linarith [(effectiveKappa_Ioo_of_lt_criticalS hm ⟨hs.1, hlt⟩).2, heff, hκ]
      · rw [effectiveKappa_criticalS hm1] at heff; linarith
    have hφ_Ioc := csPhiOfS_mem_Ioc (by norm_num) hm1 ⟨hgt.le, hs.2⟩
    have hF : transitionF 2 m (csPhiOfS 2 m s) = κ⁻¹ := by
      rw [effectiveKappa_of_mem_Ico (by norm_num) hm1 ⟨hgt.le, hs.2⟩] at heff
      rw [← heff, inv_inv]
    have hφ_eq := (transitionF_two_eq_inv_iff_of_gt_kappa2 hm hk2).mp ⟨hφ_Ioc, hF⟩
    have hs_eq : s = superquadS1 m κ := by
      rw [superquadS1_def, ← hφ_eq, csCenterRatio_csPhiOfS (by norm_num) hm1 ⟨hgt.le, hs.2⟩]
    refine ⟨x₀, hae.trans ?_⟩
    rw [hs_eq, (canonicalProfile_superquadS1 hm hk3.le x₀).2.2]
  · rcases h with huni | ⟨x₀, hae⟩
    · exact Or.inl huni
    · obtain ⟨hs_mem, heff, hprof⟩ := canonicalProfile_superquadS1 hm hk3.le x₀
      exact Or.inr ⟨superquadS1 m κ,
        ⟨(criticalS_mem_Ioo hm1).1.trans hs_mem.1, hs_mem.2⟩, x₀, heff, hprof ▸ hae⟩

private lemma centerOfMass_congr_ae {d : ℕ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (hae : ρ₁ =ᵐ[sphereMeasure d] ρ₂) : centerOfMass d ρ₁ = centerOfMass d ρ₂ := by
  rw [centerOfMass_def, centerOfMass_def]
  exact integral_congr_ae (hae.mono fun _ h ↦ by dsimp only; rw [h])

/-- No first-branch equilibrium `superquadEquil1 m κ x₀` ($\kappa \ge \kappa_3$) is a.e. equal
to `uniformDensity 2`. -/
theorem superquadEquil1_not_ae_eq_uniformDensity {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ : UnitSphere 2) : ¬ superquadEquil1 m κ x₀ =ᵐ[sphereMeasure 2] uniformDensity 2 := by
  intro hae
  have hcm := congrArg (‖·‖) (centerOfMass_congr_ae hae)
  rw [centerOfMass_uniformDensity, norm_zero, centerOfMass_superquadEquil1 hm hκ x₀,
    norm_smul, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_eq_abs] at hcm
  have hm1 : 1 < m := by linarith
  have hs := (canonicalProfile_superquadS1 hm hκ x₀).1
  linarith [(criticalS_mem_Ioo (d := 2) hm1).1, hs.1, le_abs_self (superquadS1 m κ)]

/-- No second-branch equilibrium `superquadEquil2 m κ x₀` ($\kappa \in [\kappa_3, \kappa_1)$) is
a.e. equal to `uniformDensity 2`. -/
theorem superquadEquil2_not_ae_eq_uniformDensity {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    ¬ superquadEquil2 m κ x₀ =ᵐ[sphereMeasure 2] uniformDensity 2 := by
  intro hae
  have hcm := congrArg (‖·‖) (centerOfMass_congr_ae hae)
  rw [centerOfMass_uniformDensity, norm_zero, centerOfMass_superquadEquil2 hm hκ x₀,
    norm_smul, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_eq_abs] at hcm
  have hm1 : 1 < m := by linarith
  have hs_pos : 0 < superquadS2 m κ := by
    rcases le_or_gt κ (kappa2 2 m) with hle | hgt
    · rw [superquadS2_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact (criticalS_mem_Ioo (d := 2) hm1).1.trans_le
        (canonicalProfile_superquadCsS2 hm ⟨hκ.1, hle⟩ x₀).1.1
    · rw [superquadS2_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]
      exact (canonicalProfile_superquadFsS2 hm ⟨hgt.le, hκ.2⟩ x₀).1.1
  linarith [le_abs_self (superquadS2 m κ)]

/-- For $m > 2$ and $\kappa \in (\kappa_3, \kappa_1)$, the two non-uniform equilibrium branches
$\rho_{\kappa,1}$ and $\rho_{\kappa,2}$ are distinct (not a.e. equal for any pair of poles). -/
theorem superquadEquil1_not_ae_eq_superquadEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 m) (kappa1 2 m)) (x₀ y₀ : UnitSphere 2) :
    ¬ superquadEquil1 m κ x₀ =ᵐ[sphereMeasure 2] superquadEquil2 m κ y₀ := by
  intro hae
  have hm1 : 1 < m := by linarith
  have hcm := congrArg (‖·‖) (centerOfMass_congr_ae hae)
  rw [centerOfMass_superquadEquil1 hm hκ.1.le x₀,
    centerOfMass_superquadEquil2 hm ⟨hκ.1.le, hκ.2⟩ y₀,
    norm_smul, norm_smul, norm_eq_of_mem_sphere x₀, norm_eq_of_mem_sphere y₀,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at hcm
  have hs1 := (canonicalProfile_superquadS1 hm hκ.1.le x₀).1
  rcases le_or_gt κ (kappa2 2 m) with hle | hgt
  · have hcs := (canonicalProfile_superquadCsS2 hm ⟨hκ.1.le, hle⟩ y₀).1
    have hlt : superquadCsS2 m κ < superquadS1 m κ := by
      rw [superquadCsS2_def, superquadS1_def]
      have hφ1 := phiBranch1_mem_Ioo_pi hm hκ.1.le
      have hb := barPhi_mem_Ioo_zero_pi hm
      have hφ2 := phiBranch2_mem_Icc hm ⟨hκ.1.le, hle⟩
      exact strictAntiOn_csCenterRatio (by norm_num) hm1 ⟨hφ1.1, hφ1.2.le⟩
        ⟨hb.1.trans_le hφ2.1, hφ2.2⟩ (phiBranch1_lt_phiBranch2 hm ⟨hκ.1, hle⟩)
    rw [superquadS2_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hcm
    have hs2_pos : 0 < superquadCsS2 m κ := (criticalS_mem_Ioo (d := 2) hm1).1.trans_le hcs.1
    rw [abs_of_pos ((criticalS_mem_Ioo (d := 2) hm1).1.trans hs1.1), abs_of_pos hs2_pos] at hcm
    linarith
  · have hfs := (canonicalProfile_superquadFsS2 hm ⟨hgt.le, hκ.2⟩ y₀).1
    rw [superquadS2_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)] at hcm
    rw [abs_of_pos ((criticalS_mem_Ioo (d := 2) hm1).1.trans hs1.1), abs_of_pos hfs.1] at hcm
    linarith [hs1.1, hfs.2]

/-- Proposition 6.1: complete classification of critical thresholds and
variational equilibria for $m > 2$ and $d = 2$ across $[0, \kappa_3)$, $\{\kappa_3\}$,
$(\kappa_3, \kappa_2)$, $\{\kappa_2\}$, $(\kappa_2, \kappa_1)$, and $[\kappa_1, \infty)$, together
with branch continuity, distinctness, uniform convergence of $\rho_{\kappa,2}$ to
$\rho_{\mathrm{uni}}$ as $\kappa \to \kappa_1^-$, and Dirac concentration of $\rho_{\kappa,1}$
as $\kappa \to \infty$. -/
theorem prop_bif_mg2 {m : ℝ} (hm : 2 < m) :
    kappa3 m < kappa2 2 m ∧ kappa2 2 m < kappa1 2 m ∧
      (∀ κ ∈ Ico 0 (kappa3 m), ∀ ρ : UnitSphere 2 → ℝ,
        IsEquilibrium 2 m κ ρ ↔ ρ =ᵐ[sphereMeasure 2] uniformDensity 2) ∧
      ((∀ x₀ : UnitSphere 2,
          superquadEquil1 m (kappa3 m) x₀ = superquadCsEquil2 m (kappa3 m) x₀) ∧
        ∀ ρ : UnitSphere 2 → ℝ, IsEquilibrium 2 m (kappa3 m) ρ ↔
          ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
            ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m (kappa3 m) x₀) ∧
      (∀ κ ∈ Ioo (kappa3 m) (kappa2 2 m),
        phiBranch1 m κ < phiBranch2 m κ ∧
        (∀ x₀ : UnitSphere 2,
          Function.support (superquadEquil1 m κ x₀) ⊂ Set.univ ∧
          Function.support (superquadCsEquil2 m κ x₀) ⊂ Set.univ ∧
          ¬ superquadEquil1 m κ x₀ =ᵐ[sphereMeasure 2] superquadCsEquil2 m κ x₀) ∧
        ∀ ρ : UnitSphere 2 → ℝ, IsEquilibrium 2 m κ ρ ↔
          ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
            (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀) ∨
            (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadCsEquil2 m κ x₀)) ∧
      ((∀ x₀ : UnitSphere 2,
          superquadCsEquil2 m (kappa2 2 m) x₀ = superquadFsEquil2 m (kappa2 2 m) x₀ ∧
          Function.support (superquadEquil1 m (kappa2 2 m) x₀) ⊂ Set.univ) ∧
        ∀ ρ : UnitSphere 2 → ℝ, IsEquilibrium 2 m (kappa2 2 m) ρ ↔
          ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
            (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m (kappa2 2 m) x₀) ∨
            (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadCsEquil2 m (kappa2 2 m) x₀)) ∧
      (∀ κ ∈ Ioo (kappa2 2 m) (kappa1 2 m),
        (∀ x₀ : UnitSphere 2,
          Function.support (superquadEquil1 m κ x₀) ⊂ Set.univ ∧
          (∀ x : UnitSphere 2, 0 < superquadFsEquil2 m κ x₀ x) ∧
          ¬ superquadEquil1 m κ x₀ =ᵐ[sphereMeasure 2] superquadFsEquil2 m κ x₀) ∧
        ∀ ρ : UnitSphere 2 → ℝ, IsEquilibrium 2 m κ ρ ↔
          ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
            (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀) ∨
            (∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadFsEquil2 m κ x₀)) ∧
      (∀ κ ≥ kappa1 2 m,
        (∀ x₀ : UnitSphere 2, Function.support (superquadEquil1 m κ x₀) ⊂ Set.univ) ∧
        ∀ ρ : UnitSphere 2 → ℝ, IsEquilibrium 2 m κ ρ ↔
          ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
            ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀) ∧
      (∀ x₀ : UnitSphere 2,
        TendstoUniformly (fun κ ↦ superquadFsEquil2 m κ x₀) (uniformDensity 2)
          (𝓝[<] kappa1 2 m)) ∧
      Tendsto (phiBranch1 m) atTop (𝓝 0) ∧
      (∀ x₀ : UnitSphere 2, ∀ f : UnitSphere 2 → ℝ, Continuous f →
        Tendsto (fun κ ↦ ∫ x, f x * superquadEquil1 m κ x₀ x ∂sphereMeasure 2) atTop
          (𝓝 (f x₀))) :=
  ⟨kappa3_lt_kappa2 hm,
   kappa2_lt_kappa1 (by norm_num) hm,
   fun _ hκ _ ↦ isEquilibrium_iff_superquad_lt_kappa3 hm hκ.1 hκ.2,
   ⟨fun x₀ ↦ superquadEquil1_kappa3_eq_csEquil2 hm x₀,
    fun _ ↦ isEquilibrium_iff_superquad_kappa3 hm⟩,
   fun κ hκ ↦ ⟨phiBranch1_lt_phiBranch2 hm ⟨hκ.1, hκ.2.le⟩,
     fun x₀ ↦ ⟨support_superquadEquil1_ssubset_univ hm hκ.1.le x₀,
       support_superquadCsEquil2_ssubset_univ hm ⟨hκ.1.le, hκ.2⟩ x₀, by
         simpa only [superquadEquil2_eq_csEquil2 hκ.2.le] using
           superquadEquil1_not_ae_eq_superquadEquil2 hm ⟨hκ.1, hκ.2.trans (kappa2_lt_kappa1
             (by norm_num) hm)⟩ x₀ x₀⟩,
     fun _ ↦ isEquilibrium_iff_superquad_Ioo_kappa3_kappa2 hm hκ⟩,
   ⟨fun x₀ ↦ ⟨superquadCsEquil2_kappa2_eq_fsEquil2 hm x₀,
      support_superquadEquil1_ssubset_univ hm (kappa3_lt_kappa2 hm).le x₀⟩,
    fun _ ↦ isEquilibrium_iff_superquad_kappa2 hm⟩,
   fun κ hκ ↦ ⟨fun x₀ ↦ ⟨support_superquadEquil1_ssubset_univ hm
        ((kappa3_lt_kappa2 hm).trans hκ.1).le x₀,
      fun x ↦ superquadFsEquil2_pos hm hκ x₀ x, by
        simpa only [superquadEquil2_eq_fsEquil2 hm hκ.1.le] using
          superquadEquil1_not_ae_eq_superquadEquil2 hm
            ⟨(kappa3_lt_kappa2 hm).trans hκ.1, hκ.2⟩ x₀ x₀⟩,
    fun _ ↦ isEquilibrium_iff_superquad_Ioo_kappa2_kappa1 hm hκ⟩,
   fun κ hκ ↦ ⟨fun x₀ ↦ support_superquadEquil1_ssubset_univ hm
       ((kappa3_lt_kappa1 hm).le.trans hκ) x₀,
     fun _ ↦ isEquilibrium_iff_superquad_ge_kappa1 hm hκ⟩,
   fun x₀ ↦ tendsto_superquadFsEquil2_uniform_nhdsLT_kappa1 hm x₀,
   tendsto_phiBranch1_atTop hm,
   fun x₀ _ hf ↦ tendsto_integral_mul_superquadEquil1_atTop hm x₀ hf⟩

end Papers.arxiv_2509_23227

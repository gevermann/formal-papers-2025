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

public import Papers.arxiv_2509_23227.SuperquadraticEquilibria

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Superquadratic Energy Comparisons, Critical Threshold $\kappa_c$, and Global Minimizers

This module formalizes Section 6.2 of the paper for $m > 2$ and
$d = 2$ under standard Lean axioms: exact energy difference formulas along $\rho_{\kappa,1}$ and
$\rho_{\kappa,2}$, strict monotonicity and $\kappa \to \infty$ divergence of
$E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}]$, strict monotonicity of
$E[\rho_{\kappa,2}] - E[\rho_{\kappa,1}]$ via the chain-rule auxiliary weight inequalities
leading to $E[\rho_{\kappa,1}] < E[\rho_{\kappa,2}]$ on $(\kappa_3, \kappa_1)$, existence and
uniqueness of the fourth critical threshold $\kappa_c \in (\kappa_3, \kappa_1)$, and complete
density- and measure-level classifications of global energy minimizers (`thm_gminimizers_mg2`,
`thm_gminimizers_mg2_measure`).

## Main declarations

* `Papers.arxiv_2509_23227.superquadEnergyDiff1`,
  `Papers.arxiv_2509_23227.strictMonoOn_superquadEnergyDiff1`,
  `Papers.arxiv_2509_23227.continuousOn_superquadEnergyDiff1`,
  `Papers.arxiv_2509_23227.tendsto_superquadEnergyDiff1_atTop`
* `Papers.arxiv_2509_23227.freeEnergy_uniformDensity_lt_superquadEquil2`,
  `Papers.arxiv_2509_23227.freeEnergy_superquadEquil1_lt_superquadEquil2`
* `Papers.arxiv_2509_23227.kappaC`, `Papers.arxiv_2509_23227.kappaC_mem_Ioo`,
  `Papers.arxiv_2509_23227.superquadEnergyDiff1_kappaC`,
  `Papers.arxiv_2509_23227.eq_kappaC_iff`
* `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_superquad_lt_kappaC`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_superquad_kappaC`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_superquad_gt_kappaC`,
  `Papers.arxiv_2509_23227.thm_gminimizers_mg2`,
  `Papers.arxiv_2509_23227.thm_gminimizers_mg2_measure`

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - `\label{subsect:gmin-mg2}`, `\label{eqn:dEdiff_dk-fs}`:
    `superquadEnergyDiff1`, `freeEnergy_superquadEquil1_lt_superquadEquil2`, `kappaC`,
    `thm_gminimizers_mg2`, `thm_gminimizers_mg2_measure`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Exact energy differences and pole independence along superquadratic branches -/

/-- Energy gap $E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}]$ along the first superquadratic
branch at $d = 2$. -/
def superquadEnergyDiff1 (m κ : ℝ) : ℝ :=
  freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil1 m κ (defaultPole 2))

/-- Definitional unfolding of `superquadEnergyDiff1`. -/
theorem superquadEnergyDiff1_def (m κ : ℝ) :
    superquadEnergyDiff1 m κ =
      freeEnergy 2 m κ (uniformDensity 2) -
        freeEnergy 2 m κ (superquadEquil1 m κ (defaultPole 2)) := by rfl

/-- Exact energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}]$ for $m > 2$ and
$\kappa \ge \kappa_3(m)$. -/
theorem freeEnergy_uniformDensity_sub_superquadEquil1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ : UnitSphere 2) :
    freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil1 m κ x₀) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume 2 ^ (m - 1)) +
        csG1 2 m (phiBranch1 m κ) * csG2 2 m (phiBranch1 m κ) := by
  have hm1 : 1 < m := by linarith
  have hκ0 : 0 < κ := (kappa3_pos hm).trans_le hκ
  have hφ := phiBranch1_mem_Ioc hm hκ
  have hφ_Ioc : phiBranch1 m κ ∈ Ioc 0 Real.pi :=
    ⟨hφ.1, hφ.2.trans (barPhi_mem_Ioo_zero_pi hm).2.le⟩
  rw [superquadEquil1_def, superquadLam1_def, superquadS1_def]
  exact freeEnergy_uniformDensity_sub_csProfile (by norm_num) hm1 hκ0 hφ_Ioc
    (transitionF_phiBranch1 hm hκ) x₀

/-- Pole independence of `freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil1 m
κ x₀)` and identification with `superquadEnergyDiff1 m κ`. -/
theorem freeEnergy_uniformDensity_sub_superquadEquil1_eq {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 m ≤ κ) (x₀ : UnitSphere 2) :
    freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil1 m κ x₀) =
      superquadEnergyDiff1 m κ := by
  rw [superquadEnergyDiff1_def, freeEnergy_uniformDensity_sub_superquadEquil1 hm hκ x₀,
    freeEnergy_uniformDensity_sub_superquadEquil1 hm hκ (defaultPole 2)]

private lemma freeEnergy_superquadEquil1_indep {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (x₀ y₀ : UnitSphere 2) :
    freeEnergy 2 m κ (superquadEquil1 m κ x₀) = freeEnergy 2 m κ (superquadEquil1 m κ y₀) := by
  have h1 := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hκ x₀
  have h2 := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hκ y₀
  linarith

/-- Exact energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,2}]$ along the cap-supported
segment $\kappa \in [\kappa_3(m), \kappa_2(2, m)]$. -/
theorem freeEnergy_uniformDensity_sub_superquadCsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) (x₀ : UnitSphere 2) :
    freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadCsEquil2 m κ x₀) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume 2 ^ (m - 1)) +
        csG1 2 m (phiBranch2 m κ) * csG2 2 m (phiBranch2 m κ) := by
  have hm1 : 1 < m := by linarith
  have hκ0 : 0 < κ := (kappa3_pos hm).trans_le hκ.1
  have hφ := phiBranch2_mem_Icc hm hκ
  have hφ_Ioc : phiBranch2 m κ ∈ Ioc 0 Real.pi :=
    ⟨(barPhi_mem_Ioo_zero_pi hm).1.trans_le hφ.1, hφ.2⟩
  rw [superquadCsEquil2_def, superquadCsLam2_def, superquadCsS2_def]
  exact freeEnergy_uniformDensity_sub_csProfile (by norm_num) hm1 hκ0 hφ_Ioc
    (transitionF_phiBranch2 hm hκ) x₀

/-- Exact energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,2}]$ along the full-support
segment $\kappa \in [\kappa_2(2, m), \kappa_1(2, m))$. -/
theorem freeEnergy_uniformDensity_sub_superquadFsEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 2 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadFsEquil2 m κ x₀) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume 2 ^ (m - 1)) +
        fsG1 2 m (etaBranch 2 m κ) * fsG2 2 m (etaBranch 2 m κ) := by
  have hm1 : 1 < m := by linarith
  have hκ0 : 0 < κ := (kappa2_pos (by norm_num) hm1).trans_le hκ.1
  rw [superquadFsEquil2_def, superquadFsLam2_def, superquadFsS2_def]
  exact freeEnergy_uniformDensity_sub_fsProfile (by norm_num) hm1 hκ0
    (etaBranch_le_neg_one (by norm_num) hm hκ) (transitionH_etaBranch (by norm_num) hm hκ) x₀

/-! ### Monotonicity, continuity, and asymptotics of branch energy differences -/

/-- Strict monotonicity of $\kappa \mapsto E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}]$ on
$[\kappa_3(m), \infty)$ for $m > 2$. -/
theorem strictMonoOn_superquadEnergyDiff1 {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (superquadEnergyDiff1 m) (Ici (kappa3 m)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  rw [superquadEnergyDiff1_def, superquadEnergyDiff1_def,
    freeEnergy_uniformDensity_sub_superquadEquil1 hm hκ₁ (defaultPole 2),
    freeEnergy_uniformDensity_sub_superquadEquil1 hm hκ₂ (defaultPole 2)]
  have hlt' := strictAntiOn_csG1_mul_csG2_two_left hm (phiBranch1_mem_Ioc hm hκ₂)
    (phiBranch1_mem_Ioc hm hκ₁) (strictAntiOn_phiBranch1 hm hκ₁ hκ₂ hlt)
  linarith

/-- Continuity of $\kappa \mapsto E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}]$ on
$[\kappa_3(m), \infty)$ for $m > 2$. -/
theorem continuousOn_superquadEnergyDiff1 {m : ℝ} (hm : 2 < m) :
    ContinuousOn (superquadEnergyDiff1 m) (Ici (kappa3 m)) := by
  set C := (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume 2 ^ (m - 1))
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hcont : ContinuousOn (fun κ ↦ C + csG1 2 m (phiBranch1 m κ) * csG2 2 m (phiBranch1 m κ))
      (Ici (kappa3 m)) :=
    continuousOn_const.add ((continuousOn_csG1_mul_csG2 (d := 2) (by norm_num)
      (by linarith)).comp (continuousOn_phiBranch1 hm) fun κ hκ ↦
      ⟨(phiBranch1_mem_Ioc hm hκ).1, (phiBranch1_mem_Ioc hm hκ).2.trans hb.2.le⟩)
  refine hcont.congr fun κ hκ ↦ ?_
  rw [superquadEnergyDiff1_def,
    freeEnergy_uniformDensity_sub_superquadEquil1 hm hκ (defaultPole 2)]

/-- Asymptotic divergence $\lim_{\kappa \to \infty} (E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}])
= +\infty$ for $m > 2$. -/
theorem tendsto_superquadEnergyDiff1_atTop {m : ℝ} (hm : 2 < m) :
    Tendsto (superquadEnergyDiff1 m) atTop atTop := by
  set C := (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume 2 ^ (m - 1))
  have hφ_within : Tendsto (phiBranch1 m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_phiBranch1_atTop hm) <| by
      filter_upwards [Ici_mem_atTop (kappa3 m)] with κ hκ
      exact (phiBranch1_mem_Ioc hm hκ).1
  have hlim : Tendsto (fun κ ↦ C + csG1 2 m (phiBranch1 m κ) * csG2 2 m (phiBranch1 m κ))
      atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_csG1_mul_csG2_nhdsGT_zero hm).comp hφ_within)
  refine hlim.congr' ?_
  filter_upwards [Ici_mem_atTop (kappa3 m)] with κ hκ
  rw [superquadEnergyDiff1_def,
    freeEnergy_uniformDensity_sub_superquadEquil1 hm hκ (defaultPole 2)]

/-- Strict monotonicity of $\kappa \mapsto E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,2}]$ on
$[\kappa_3(m), \kappa_1(2, m))$ for $m > 2$. -/
theorem strictMonoOn_superquad_energyDiff2 {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2) :
    StrictMonoOn
      (fun κ ↦ freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil2 m κ x₀))
      (Ico (kappa3 m) (kappa1 2 m)) := by
  have hcs_mono : StrictMonoOn
      (fun κ ↦ freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil2 m κ x₀))
      (Icc (kappa3 m) (kappa2 2 m)) := by
    intro κ₁ hκ₁ κ₂ hκ₂ hlt
    dsimp only
    rw [superquadEquil2_eq_csEquil2 hκ₁.2, superquadEquil2_eq_csEquil2 hκ₂.2,
      freeEnergy_uniformDensity_sub_superquadCsEquil2 hm hκ₁ x₀,
      freeEnergy_uniformDensity_sub_superquadCsEquil2 hm hκ₂ x₀]
    have hlt' := strictMonoOn_csG1_mul_csG2_two_right hm (phiBranch2_mem_Icc hm hκ₁)
      (phiBranch2_mem_Icc hm hκ₂) (strictMonoOn_phiBranch2 hm hκ₁ hκ₂ hlt)
    linarith
  have hfs_mono : StrictMonoOn
      (fun κ ↦ freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil2 m κ x₀))
      (Ico (kappa2 2 m) (kappa1 2 m)) := by
    intro κ₁ hκ₁ κ₂ hκ₂ hlt
    dsimp only
    rw [superquadEquil2_eq_fsEquil2 hm hκ₁.1, superquadEquil2_eq_fsEquil2 hm hκ₂.1,
      freeEnergy_uniformDensity_sub_superquadFsEquil2 hm hκ₁ x₀,
      freeEnergy_uniformDensity_sub_superquadFsEquil2 hm hκ₂ x₀]
    have hlt' := strictAntiOn_fsG1_mul_fsG2 (d := 2) (by norm_num) hm
      (etaBranch_le_neg_one (by norm_num) hm hκ₂) (etaBranch_le_neg_one (by norm_num) hm hκ₁)
      (strictAntiOn_etaBranch (by norm_num) hm hκ₁ hκ₂ hlt)
    linarith
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  rcases le_or_gt κ₂ (kappa2 2 m) with h₂ | h₂
  · exact hcs_mono ⟨hκ₁.1, hlt.le.trans h₂⟩ ⟨hκ₂.1, h₂⟩ hlt
  · rcases le_or_gt (kappa2 2 m) κ₁ with h₁ | h₁
    · exact hfs_mono ⟨h₁, hκ₁.2⟩ ⟨h₁.trans hlt.le, hκ₂.2⟩ hlt
    · exact (hcs_mono ⟨hκ₁.1, h₁.le⟩ ⟨(kappa3_lt_kappa2 hm).le, le_rfl⟩ h₁).trans
        (hfs_mono ⟨le_rfl, kappa2_lt_kappa1 (by norm_num) hm⟩ ⟨h₂.le, hκ₂.2⟩ h₂)

/-- Convergence $\lim_{\kappa \to \kappa_1^-} (E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,2}]) = 0$
for $m > 2$. -/
theorem tendsto_superquad_energyDiff2_nhdsLT_kappa1 {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere 2) :
    Tendsto
      (fun κ ↦ freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil2 m κ x₀))
      (𝓝[<] kappa1 2 m) (𝓝 0) := by
  have hm1 : 1 < m := by linarith
  set C := (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume 2 ^ (m - 1))
  have hlim : Tendsto (fun κ ↦ C + fsG1 2 m (etaBranch 2 m κ) * fsG2 2 m (etaBranch 2 m κ))
      (𝓝[<] kappa1 2 m) (𝓝 0) := by
    have hprod := (tendsto_fsG1_mul_fsG2_atBot (d := 2) (by norm_num) hm1).comp
      (tendsto_etaBranch_nhdsLT_kappa1 (d := 2) (by norm_num) hm)
    have hsum := tendsto_const_nhds (x := C) |>.add hprod
    have hm1_ne : m - 1 ≠ 0 := (sub_pos.mpr hm1).ne'
    have hV_ne : TauCeti.roundSphereVolume 2 ^ (m - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos 2) _).ne'
    have hz : C + -1 / ((m - 1) * TauCeti.roundSphereVolume 2 ^ (m - 1)) = 0 := by
      dsimp only [C]; field_simp [hm1_ne, hV_ne]; ring
    rwa [hz] at hsum
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (kappa2_lt_kappa1 (by norm_num) hm)] with κ hκ
  rw [superquadEquil2_eq_fsEquil2 hm hκ.1.le,
    freeEnergy_uniformDensity_sub_superquadFsEquil2 hm ⟨hκ.1.le, hκ.2⟩ x₀]

/-- For $m > 2$ and all $\kappa \in [\kappa_3(m), \kappa_1(2, m))$, the uniform distribution has
strictly lower free energy than the second branch $\rho_{\kappa,2}$. -/
theorem freeEnergy_uniformDensity_lt_superquadEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappa1 2 m)) (x₀ : UnitSphere 2) :
    freeEnergy 2 m κ (uniformDensity 2) < freeEnergy 2 m κ (superquadEquil2 m κ x₀) := by
  let κ' := (κ + kappa1 2 m) / 2
  have hκ'_gt : κ < κ' := by dsimp [κ']; linarith [hκ.2]
  have hκ'_lt : κ' < kappa1 2 m := by dsimp [κ']; linarith [hκ.2]
  have hκ'_mem : κ' ∈ Ico (kappa3 m) (kappa1 2 m) := ⟨hκ.1.trans hκ'_gt.le, hκ'_lt⟩
  have hmono := strictMonoOn_superquad_energyDiff2 hm x₀
  have h0_le : freeEnergy 2 m κ' (uniformDensity 2) -
      freeEnergy 2 m κ' (superquadEquil2 m κ' x₀) ≤ 0 := by
    refine ge_of_tendsto (tendsto_superquad_energyDiff2_nhdsLT_kappa1 hm x₀) ?_
    filter_upwards [Ioo_mem_nhdsLT hκ'_lt] with t ht
    exact (hmono hκ'_mem ⟨hκ'_mem.1.trans ht.1.le, ht.2⟩ ht.1).le
  have hlt := hmono hκ hκ'_mem hκ'_gt
  linarith

/-- At $\kappa = \kappa_3(m)$, `superquadEnergyDiff1 m (kappa3 m) < 0`. -/
theorem superquadEnergyDiff1_kappa3_neg {m : ℝ} (hm : 2 < m) :
    superquadEnergyDiff1 m (kappa3 m) < 0 := by
  have hlt := freeEnergy_uniformDensity_lt_superquadEquil2 hm
    ⟨le_rfl, kappa3_lt_kappa1 hm⟩ (defaultPole 2)
  rw [superquadEquil2_eq_csEquil2 (kappa3_lt_kappa2 hm).le,
    ← superquadEquil1_kappa3_eq_csEquil2 hm (defaultPole 2)] at hlt
  rw [superquadEnergyDiff1_def]
  linarith

/-! ### Comparison $E[\rho_{\kappa,1}] < E[\rho_{\kappa,2}]$ and fourth threshold $\kappa_c$ -/

private lemma strictMonoOn_superquad_energyDiff12 {m : ℝ} (hm : 2 < m) (x₀ y₀ : UnitSphere 2) :
    StrictMonoOn
      (fun κ ↦ freeEnergy 2 m κ (superquadEquil2 m κ x₀) -
        freeEnergy 2 m κ (superquadEquil1 m κ y₀))
      (Ico (kappa3 m) (kappa1 2 m)) := by
  have hm1 : 1 < m := by linarith
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hcs_eq : ∀ κ ∈ Icc (kappa3 m) (kappa2 2 m),
      freeEnergy 2 m κ (superquadEquil2 m κ x₀) - freeEnergy 2 m κ (superquadEquil1 m κ y₀) =
        csG1 2 m (phiBranch1 m κ) * csG2 2 m (phiBranch1 m κ) -
          csG1 2 m (phiBranch2 m κ) * csG2 2 m (phiBranch2 m κ) := fun κ hκ ↦ by
    have h1 := freeEnergy_uniformDensity_sub_superquadEquil1 hm hκ.1 y₀
    have h2 := freeEnergy_uniformDensity_sub_superquadCsEquil2 hm hκ x₀
    rw [superquadEquil2_eq_csEquil2 hκ.2]; linarith
  have hfs_eq : ∀ κ ∈ Ico (kappa2 2 m) (kappa1 2 m),
      freeEnergy 2 m κ (superquadEquil2 m κ x₀) - freeEnergy 2 m κ (superquadEquil1 m κ y₀) =
        csG1 2 m (phiBranch1 m κ) * csG2 2 m (phiBranch1 m κ) -
          fsG1 2 m (etaBranch 2 m κ) * fsG2 2 m (etaBranch 2 m κ) := fun κ hκ ↦ by
    have hk3 := (kappa3_lt_kappa2 hm).le.trans hκ.1
    have h1 := freeEnergy_uniformDensity_sub_superquadEquil1 hm hk3 y₀
    have h2 := freeEnergy_uniformDensity_sub_superquadFsEquil2 hm hκ x₀
    rw [superquadEquil2_eq_fsEquil2 hm hκ.1]; linarith
  have hcs_mono : StrictMonoOn
      (fun κ ↦ freeEnergy 2 m κ (superquadEquil2 m κ x₀) -
        freeEnergy 2 m κ (superquadEquil1 m κ y₀))
      (Icc (kappa3 m) (kappa2 2 m)) := by
    let gcs : ℝ → ℝ := fun κ ↦
      csG1 2 m (phiBranch1 m κ) * csG2 2 m (phiBranch1 m κ) -
        csG1 2 m (phiBranch2 m κ) * csG2 2 m (phiBranch2 m κ)
    have hcont : ContinuousOn gcs (Icc (kappa3 m) (kappa2 2 m)) :=
      ((continuousOn_csG1_mul_csG2 (d := 2) (by norm_num) hm1).comp
        ((continuousOn_phiBranch1 hm).mono
          (fun _ (h : _ ∈ Icc (kappa3 m) (kappa2 2 m)) ↦ h.1))
        fun κ (hκ : _ ∈ Icc (kappa3 m) (kappa2 2 m)) ↦
          ⟨(phiBranch1_mem_Ioc hm hκ.1).1, (phiBranch1_mem_Ioc hm hκ.1).2.trans hb.2.le⟩).sub
      ((continuousOn_csG1_mul_csG2 (d := 2) (by norm_num) hm1).comp (continuousOn_phiBranch2 hm)
        fun κ hκ ↦ ⟨hb.1.trans_le (phiBranch2_mem_Icc hm hκ).1, (phiBranch2_mem_Icc hm hκ).2⟩)
    have hmono : StrictMonoOn gcs (Icc (kappa3 m) (kappa2 2 m)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (kappa3 m) (kappa2 2 m)) hcont fun κ hκ ↦ ?_
      rw [interior_Icc] at hκ
      have hd := (hasDerivAt_csG1_mul_csG2_comp_phiBranch1 hm hκ.1).sub
        (hasDerivAt_csG1_mul_csG2_comp_phiBranch2 hm hκ)
      change HasDerivAt gcs _ κ at hd
      rw [hd.deriv, show (m - 1) * csAuxH 2 m (phiBranch1 m κ) * κ⁻¹ -
          (m - 1) * csAuxH 2 m (phiBranch2 m κ) * κ⁻¹ =
          (m - 1) * (csAuxH 2 m (phiBranch1 m κ) - csAuxH 2 m (phiBranch2 m κ)) * κ⁻¹ by ring]
      have hκ_pos : 0 < κ := (kappa3_pos hm).trans hκ.1
      have hdiff := sub_pos.mpr (csAuxH_phiBranch2_lt_phiBranch1 hm ⟨hκ.1, hκ.2.le⟩)
      exact mul_pos (mul_pos (sub_pos.mpr hm1) hdiff) (inv_pos.mpr hκ_pos)
    exact fun κ₁ hκ₁ κ₂ hκ₂ hlt ↦ by
      dsimp only; rw [hcs_eq κ₁ hκ₁, hcs_eq κ₂ hκ₂]; exact hmono hκ₁ hκ₂ hlt
  have hfs_mono : StrictMonoOn
      (fun κ ↦ freeEnergy 2 m κ (superquadEquil2 m κ x₀) -
        freeEnergy 2 m κ (superquadEquil1 m κ y₀))
      (Ico (kappa2 2 m) (kappa1 2 m)) := by
    let gfs : ℝ → ℝ := fun κ ↦
      csG1 2 m (phiBranch1 m κ) * csG2 2 m (phiBranch1 m κ) -
        fsG1 2 m (etaBranch 2 m κ) * fsG2 2 m (etaBranch 2 m κ)
    have hcont : ContinuousOn gfs (Ico (kappa2 2 m) (kappa1 2 m)) :=
      ((continuousOn_csG1_mul_csG2 (d := 2) (by norm_num) hm1).comp
        ((continuousOn_phiBranch1 hm).mono
          (fun _ (h : _ ∈ Ico (kappa2 2 m) (kappa1 2 m)) ↦ (kappa3_lt_kappa2 hm).le.trans h.1))
        fun κ (hκ : _ ∈ Ico (kappa2 2 m) (kappa1 2 m)) ↦
          let hk3 := (kappa3_lt_kappa2 hm).le.trans hκ.1
          ⟨(phiBranch1_mem_Ioc hm hk3).1, (phiBranch1_mem_Ioc hm hk3).2.trans hb.2.le⟩).sub
      ((continuousOn_fsG1_mul_fsG2 (d := 2) hm1).comp (continuousOn_etaBranch (by norm_num) hm)
        fun κ hκ ↦ etaBranch_le_neg_one (by norm_num) hm hκ)
    have hmono : StrictMonoOn gfs (Ico (kappa2 2 m) (kappa1 2 m)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico (kappa2 2 m) (kappa1 2 m)) hcont fun κ hκ ↦ ?_
      rw [interior_Ico] at hκ
      have hk3 := (kappa3_lt_kappa2 hm).trans hκ.1
      have hd := (hasDerivAt_csG1_mul_csG2_comp_phiBranch1 hm hk3).sub
        (hasDerivAt_fsG1_mul_fsG2_comp_etaBranch (d := 2) (by norm_num) hm hκ)
      change HasDerivAt gfs _ κ at hd
      rw [hd.deriv, show (m - 1) * csAuxH 2 m (phiBranch1 m κ) * κ⁻¹ -
          (m - 1) * fsAuxH 2 m (etaBranch 2 m κ) * κ⁻¹ =
          (m - 1) * (csAuxH 2 m (phiBranch1 m κ) - fsAuxH 2 m (etaBranch 2 m κ)) * κ⁻¹ by ring]
      have hκ_pos : 0 < κ := (kappa3_pos hm).trans hk3
      have hdiff := sub_pos.mpr (fsAuxH_etaBranch_lt_csAuxH_phiBranch1 hm hκ)
      exact mul_pos (mul_pos (sub_pos.mpr hm1) hdiff) (inv_pos.mpr hκ_pos)
    exact fun κ₁ hκ₁ κ₂ hκ₂ hlt ↦ by
      dsimp only; rw [hfs_eq κ₁ hκ₁, hfs_eq κ₂ hκ₂]; exact hmono hκ₁ hκ₂ hlt
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  rcases le_or_gt κ₂ (kappa2 2 m) with h₂ | h₂
  · exact hcs_mono ⟨hκ₁.1, hlt.le.trans h₂⟩ ⟨hκ₂.1, h₂⟩ hlt
  · rcases le_or_gt (kappa2 2 m) κ₁ with h₁ | h₁
    · exact hfs_mono ⟨h₁, hκ₁.2⟩ ⟨h₁.trans hlt.le, hκ₂.2⟩ hlt
    · exact (hcs_mono ⟨hκ₁.1, h₁.le⟩ ⟨(kappa3_lt_kappa2 hm).le, le_rfl⟩ h₁).trans
        (hfs_mono ⟨le_rfl, kappa2_lt_kappa1 (by norm_num) hm⟩ ⟨h₂.le, hκ₂.2⟩ h₂)

/-- Strict energy ordering $E[\rho_{\kappa,1}] < E[\rho_{\kappa,2}]$ for $m > 2$, $d = 2$,
and all $\kappa \in (\kappa_3(m), \kappa_1(2, m))$. -/
theorem freeEnergy_superquadEquil1_lt_superquadEquil2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 m) (kappa1 2 m)) (x₀ y₀ : UnitSphere 2) :
    freeEnergy 2 m κ (superquadEquil1 m κ y₀) < freeEnergy 2 m κ (superquadEquil2 m κ x₀) := by
  have hmono := strictMonoOn_superquad_energyDiff12 hm x₀ y₀
  have hlt := hmono ⟨le_rfl, kappa3_lt_kappa1 hm⟩ ⟨hκ.1.le, hκ.2⟩ hκ.1
  have hzero : freeEnergy 2 m (kappa3 m) (superquadEquil2 m (kappa3 m) x₀) -
      freeEnergy 2 m (kappa3 m) (superquadEquil1 m (kappa3 m) y₀) = 0 := by
    rw [superquadEquil2_eq_csEquil2 (kappa3_lt_kappa2 hm).le,
      ← superquadEquil1_kappa3_eq_csEquil2 hm x₀,
      freeEnergy_superquadEquil1_indep hm le_rfl x₀ y₀, sub_self]
  linarith

/-- Strict positivity `0 < superquadEnergyDiff1 m (kappa1 2 m)` for $m > 2$. -/
theorem superquadEnergyDiff1_kappa1_pos {m : ℝ} (hm : 2 < m) :
    0 < superquadEnergyDiff1 m (kappa1 2 m) := by
  set κ₀ := (kappa2 2 m + kappa1 2 m) / 2
  have hk21 := kappa2_lt_kappa1 (d := 2) (by norm_num) hm
  have hk32 := kappa3_lt_kappa2 hm
  have hκ₀_mem : κ₀ ∈ Ioo (kappa3 m) (kappa1 2 m) := by
    dsimp [κ₀]; exact ⟨by linarith, by linarith⟩
  set x₀ := defaultPole 2
  set δ := freeEnergy 2 m κ₀ (superquadEquil2 m κ₀ x₀) -
    freeEnergy 2 m κ₀ (superquadEquil1 m κ₀ x₀)
  have hδ_pos : 0 < δ :=
    sub_pos.mpr (freeEnergy_superquadEquil1_lt_superquadEquil2 hm hκ₀_mem x₀ x₀)
  have hcont_at : ContinuousWithinAt (superquadEnergyDiff1 m) (Iio (kappa1 2 m)) (kappa1 2 m) :=
    ((continuousOn_superquadEnergyDiff1 hm).continuousAt
      (Ici_mem_nhds (kappa3_lt_kappa1 hm))).continuousWithinAt
  have hmono12 := strictMonoOn_superquad_energyDiff12 hm x₀ x₀
  have hle_diff1 : ∀ᶠ κ in 𝓝[<] kappa1 2 m,
      (freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil2 m κ x₀)) + δ ≤
        superquadEnergyDiff1 m κ := by
    filter_upwards [Ioo_mem_nhdsLT hκ₀_mem.2] with κ hκ
    have h12_ge : δ ≤ freeEnergy 2 m κ (superquadEquil2 m κ x₀) -
        freeEnergy 2 m κ (superquadEquil1 m κ x₀) :=
      (hmono12 ⟨hκ₀_mem.1.le, hκ₀_mem.2⟩ ⟨(hκ₀_mem.1.trans hκ.1).le, hκ.2⟩ hκ.1).le
    rw [superquadEnergyDiff1_def]; linarith
  have hlim_low : Tendsto
      (fun κ ↦ (freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil2 m κ x₀)) +
        δ) (𝓝[<] kappa1 2 m) (𝓝 δ) := by
    simpa only [zero_add] using (tendsto_superquad_energyDiff2_nhdsLT_kappa1 hm x₀).add
      (tendsto_const_nhds (x := δ))
  exact hδ_pos.trans_le (le_of_tendsto_of_tendsto hlim_low hcont_at hle_diff1)

/-- Fourth critical interaction threshold $\kappa_c(m) \in (\kappa_3(m), \kappa_1(2, m))$ for
$m > 2$ and $d = 2$, the unique threshold at which $E[\rho_{\mathrm{uni}}] = E[\rho_{\kappa,1}]$. -/
def kappaC (m : ℝ) : ℝ :=
  Function.invFunOn (superquadEnergyDiff1 m) (Icc (kappa3 m) (kappa1 2 m)) 0

/-- Definitional unfolding of `kappaC`. -/
theorem kappaC_def (m : ℝ) :
    kappaC m = Function.invFunOn (superquadEnergyDiff1 m) (Icc (kappa3 m) (kappa1 2 m)) 0 := by rfl

private lemma zero_mem_image_superquadEnergyDiff1 {m : ℝ} (hm : 2 < m) :
    (0 : ℝ) ∈ superquadEnergyDiff1 m '' Icc (kappa3 m) (kappa1 2 m) :=
  intermediate_value_Icc (kappa3_lt_kappa1 hm).le
    ((continuousOn_superquadEnergyDiff1 hm).mono Icc_subset_Ici_self)
    ⟨(superquadEnergyDiff1_kappa3_neg hm).le, (superquadEnergyDiff1_kappa1_pos hm).le⟩

/-- At $\kappa = \kappa_c(m)$, $E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa_c,1}] = 0$ for $m > 2$. -/
theorem superquadEnergyDiff1_kappaC {m : ℝ} (hm : 2 < m) :
    superquadEnergyDiff1 m (kappaC m) = 0 :=
  kappaC_def m ▸ Function.invFunOn_eq (zero_mem_image_superquadEnergyDiff1 hm)

/-- Strict localization $\kappa_c(m) \in (\kappa_3(m), \kappa_1(2, m))$ for $m > 2$. -/
theorem kappaC_mem_Ioo {m : ℝ} (hm : 2 < m) : kappaC m ∈ Ioo (kappa3 m) (kappa1 2 m) := by
  have hmem : kappaC m ∈ Icc (kappa3 m) (kappa1 2 m) :=
    kappaC_def m ▸ Function.invFunOn_mem (zero_mem_image_superquadEnergyDiff1 hm)
  refine ⟨lt_of_le_of_ne hmem.1 fun h ↦ ?_, lt_of_le_of_ne hmem.2 fun h ↦ ?_⟩
  · have := superquadEnergyDiff1_kappaC hm; rw [← h] at this
    linarith [superquadEnergyDiff1_kappa3_neg hm]
  · have := superquadEnergyDiff1_kappaC hm; rw [h] at this
    linarith [superquadEnergyDiff1_kappa1_pos hm]

/-- Uniqueness characterization of $\kappa_c(m)$ on $[\kappa_3(m), \infty)$ for $m > 2$. -/
theorem eq_kappaC_iff {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ) :
    superquadEnergyDiff1 m κ = 0 ↔ κ = kappaC m :=
  ⟨fun h ↦ (strictMonoOn_superquadEnergyDiff1 hm).injOn hκ (kappaC_mem_Ioo hm).1.le
    (h.trans (superquadEnergyDiff1_kappaC hm).symm), fun h ↦ h ▸ superquadEnergyDiff1_kappaC hm⟩

private lemma superquadEnergyDiff1_neg_of_lt_kappaC {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa3 m) (kappaC m)) : superquadEnergyDiff1 m κ < 0 := by
  simpa only [superquadEnergyDiff1_kappaC hm] using
    strictMonoOn_superquadEnergyDiff1 hm hκ.1 (kappaC_mem_Ioo hm).1.le hκ.2

private lemma superquadEnergyDiff1_pos_of_gt_kappaC {m κ : ℝ} (hm : 2 < m) (hκ : kappaC m < κ) :
    0 < superquadEnergyDiff1 m κ := by
  simpa only [superquadEnergyDiff1_kappaC hm] using
    strictMonoOn_superquadEnergyDiff1 hm (kappaC_mem_Ioo hm).1.le
      ((kappaC_mem_Ioo hm).1.le.trans hκ.le) hκ

/-! ### Global energy minimizers for $m > 2$ and $d = 2$ (Theorem 6.1) -/

/-- For $m > 2$, $d = 2$, and $0 \le \kappa < \kappa_c(m)$, the uniform distribution
$\rho_{\mathrm{uni}}$ is the unique global energy minimizer (up to a.e. equality). -/
theorem isGlobalMinimizer_iff_superquad_lt_kappaC {m κ : ℝ} (hm : 2 < m) (hκ0 : 0 ≤ κ)
    (hκc : κ < kappaC m) {ρ : UnitSphere 2 → ℝ} :
    IsGlobalMinimizer 2 m κ ρ ↔ ρ =ᵐ[sphereMeasure 2] uniformDensity 2 := by
  have hm1 : 1 < m := by linarith
  have hk_c1 := (kappaC_mem_Ioo hm).2
  rw [isGlobalMinimizer_iff_min_among_equilibria (by norm_num) hm1 hκ0]
  rcases lt_trichotomy κ (kappa3 m) with hlt | rfl | hgt
  · rw [isEquilibrium_iff_superquad_lt_kappa3 hm hκ0 hlt]
    refine ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, fun ν hν ↦ ?_⟩⟩
    rw [freeEnergy_congr_ae hρ,
      freeEnergy_congr_ae ((isEquilibrium_iff_superquad_lt_kappa3 hm hκ0 hlt).mp hν)]
  · rw [isEquilibrium_iff_superquad_kappa3 hm]
    refine ⟨fun ⟨hρ_eq, hρ_min⟩ ↦ hρ_eq.resolve_right ?_, fun hρ ↦ ⟨Or.inl hρ, fun ν hν ↦ ?_⟩⟩
    · rintro ⟨x₀, hx₀⟩
      have hle := hρ_min (uniformDensity 2)
        ((isEquilibrium_iff_superquad_kappa3 hm).mpr (Or.inl EventuallyEq.rfl))
      rw [freeEnergy_congr_ae hx₀] at hle
      have hdiff := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm le_rfl x₀
      linarith [superquadEnergyDiff1_kappa3_neg hm]
    · rw [freeEnergy_congr_ae hρ]
      rcases (isEquilibrium_iff_superquad_kappa3 hm).mp hν with huni | ⟨x₀, hx₀⟩
      · rw [freeEnergy_congr_ae huni]
      · rw [freeEnergy_congr_ae hx₀]
        have hdiff := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm le_rfl x₀
        linarith [superquadEnergyDiff1_kappa3_neg hm]
  · have hκ_Ioo : κ ∈ Ioo (kappa3 m) (kappa1 2 m) := ⟨hgt, hκc.trans hk_c1⟩
    rw [isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo]
    refine ⟨fun ⟨hρ_eq, hρ_min⟩ ↦ ?_, fun hρ ↦ ⟨Or.inl hρ, fun ν hν ↦ ?_⟩⟩
    · rcases hρ_eq with huni | ⟨x₀, hx₀⟩ | ⟨x₀, hx₀⟩
      · exact huni
      · exfalso
        have hle := hρ_min (uniformDensity 2)
          ((isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo).mpr (Or.inl EventuallyEq.rfl))
        rw [freeEnergy_congr_ae hx₀] at hle
        have hdiff := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hgt.le x₀
        linarith [superquadEnergyDiff1_neg_of_lt_kappaC hm ⟨hgt.le, hκc⟩]
      · exfalso
        have hle := hρ_min (uniformDensity 2)
          ((isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo).mpr (Or.inl EventuallyEq.rfl))
        rw [freeEnergy_congr_ae hx₀] at hle
        linarith [freeEnergy_uniformDensity_lt_superquadEquil2 hm ⟨hgt.le, hκ_Ioo.2⟩ x₀]
    · rw [freeEnergy_congr_ae hρ]
      rcases (isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo).mp hν with
          huni | ⟨x₀, hx₀⟩ | ⟨x₀, hx₀⟩
      · rw [freeEnergy_congr_ae huni]
      · rw [freeEnergy_congr_ae hx₀]
        have hdiff := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hgt.le x₀
        linarith [superquadEnergyDiff1_neg_of_lt_kappaC hm ⟨hgt.le, hκc⟩]
      · rw [freeEnergy_congr_ae hx₀]
        exact (freeEnergy_uniformDensity_lt_superquadEquil2 hm ⟨hgt.le, hκ_Ioo.2⟩ x₀).le

/-- For $m > 2$, $d = 2$, and $\kappa = \kappa_c(m)$, the global energy minimizers are precisely
$\rho_{\mathrm{uni}}$ and the rotated first-branch equilibria `superquadEquil1 m (kappaC m) x₀`
(up to a.e. equality). -/
theorem isGlobalMinimizer_iff_superquad_kappaC {m : ℝ} (hm : 2 < m) {ρ : UnitSphere 2 → ℝ} :
    IsGlobalMinimizer 2 m (kappaC m) ρ ↔
      ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
        ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m (kappaC m) x₀ := by
  have hm1 : 1 < m := by linarith
  have hk_mem := kappaC_mem_Ioo hm
  have hk0 : 0 ≤ kappaC m := ((kappa3_pos hm).trans hk_mem.1).le
  rw [isGlobalMinimizer_iff_min_among_equilibria (by norm_num) hm1 hk0,
    isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hk_mem]
  have huni_eq_e1 : ∀ x₀ : UnitSphere 2,
      freeEnergy 2 m (kappaC m) (superquadEquil1 m (kappaC m) x₀) =
        freeEnergy 2 m (kappaC m) (uniformDensity 2) := fun x₀ ↦ by
    have hdiff := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hk_mem.1.le x₀
    linarith [superquadEnergyDiff1_kappaC hm]
  refine ⟨fun ⟨hρ_eq, hρ_min⟩ ↦ ?_, fun hρ ↦ ?_⟩
  · rcases hρ_eq with huni | hex | ⟨x₀, hx₀⟩
    · exact Or.inl huni
    · exact Or.inr hex
    · exfalso
      have hle := hρ_min (uniformDensity 2)
        ((isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hk_mem).mpr (Or.inl EventuallyEq.rfl))
      rw [freeEnergy_congr_ae hx₀] at hle
      linarith [freeEnergy_uniformDensity_lt_superquadEquil2 hm ⟨hk_mem.1.le, hk_mem.2⟩ x₀]
  · refine ⟨hρ.elim Or.inl (Or.inr ∘ Or.inl), fun ν hν ↦ ?_⟩
    have hEρ : freeEnergy 2 m (kappaC m) ρ = freeEnergy 2 m (kappaC m) (uniformDensity 2) := by
      rcases hρ with huni | ⟨x₀, hx₀⟩
      · exact freeEnergy_congr_ae huni
      · rw [freeEnergy_congr_ae hx₀, huni_eq_e1 x₀]
    rw [hEρ]
    rcases (isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hk_mem).mp hν with
        huni | ⟨y₀, hy₀⟩ | ⟨y₀, hy₀⟩
    · rw [freeEnergy_congr_ae huni]
    · rw [freeEnergy_congr_ae hy₀, huni_eq_e1 y₀]
    · rw [freeEnergy_congr_ae hy₀]
      exact (freeEnergy_uniformDensity_lt_superquadEquil2 hm ⟨hk_mem.1.le, hk_mem.2⟩ y₀).le

/-- For $m > 2$, $d = 2$, and $\kappa > \kappa_c(m)$, the global energy minimizers are precisely
the rotated first-branch cap equilibria `superquadEquil1 m κ x₀` (up to a.e. equality). -/
theorem isGlobalMinimizer_iff_superquad_gt_kappaC {m κ : ℝ} (hm : 2 < m) (hκ : kappaC m < κ)
    {ρ : UnitSphere 2 → ℝ} :
    IsGlobalMinimizer 2 m κ ρ ↔
      ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀ := by
  have hm1 : 1 < m := by linarith
  have hk3 : kappa3 m < κ := (kappaC_mem_Ioo hm).1.trans hκ
  have hκ0 : 0 ≤ κ := ((kappa3_pos hm).trans hk3).le
  have huni_gt : ∀ x₀ : UnitSphere 2,
      freeEnergy 2 m κ (superquadEquil1 m κ x₀) < freeEnergy 2 m κ (uniformDensity 2) := fun x₀ ↦ by
    have hdiff := freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hk3.le x₀
    linarith [superquadEnergyDiff1_pos_of_gt_kappaC hm hκ]
  rw [isGlobalMinimizer_iff_min_among_equilibria (by norm_num) hm1 hκ0]
  rcases lt_or_ge κ (kappa1 2 m) with hlt1 | hge1
  · have hκ_Ioo : κ ∈ Ioo (kappa3 m) (kappa1 2 m) := ⟨hk3, hlt1⟩
    rw [isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo]
    refine ⟨fun ⟨hρ_eq, hρ_min⟩ ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ ⟨Or.inr (Or.inl ⟨x₀, hx₀⟩), fun ν hν ↦ ?_⟩⟩
    · rcases hρ_eq with huni | hex | ⟨x₀, hx₀⟩
      · exfalso
        have hle := hρ_min (superquadEquil1 m κ (defaultPole 2))
          ((isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo).mpr
            (Or.inr (Or.inl ⟨defaultPole 2, EventuallyEq.rfl⟩)))
        rw [freeEnergy_congr_ae huni] at hle
        exact not_lt_of_ge hle (huni_gt (defaultPole 2))
      · exact hex
      · exfalso
        have hle := hρ_min (superquadEquil1 m κ (defaultPole 2))
          ((isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo).mpr
            (Or.inr (Or.inl ⟨defaultPole 2, EventuallyEq.rfl⟩)))
        rw [freeEnergy_congr_ae hx₀] at hle
        exact not_lt_of_ge hle
          (freeEnergy_superquadEquil1_lt_superquadEquil2 hm hκ_Ioo x₀ (defaultPole 2))
    · rw [freeEnergy_congr_ae hx₀]
      rcases (isEquilibrium_iff_superquad_Ioo_kappa3_kappa1 hm hκ_Ioo).mp hν with
          huni | ⟨y₀, hy₀⟩ | ⟨y₀, hy₀⟩
      · rw [freeEnergy_congr_ae huni]; exact (huni_gt x₀).le
      · rw [freeEnergy_congr_ae hy₀, freeEnergy_superquadEquil1_indep hm hk3.le x₀ y₀]
      · rw [freeEnergy_congr_ae hy₀]
        exact (freeEnergy_superquadEquil1_lt_superquadEquil2 hm hκ_Ioo y₀ x₀).le
  · rw [isEquilibrium_iff_superquad_ge_kappa1 hm hge1]
    refine ⟨fun ⟨hρ_eq, hρ_min⟩ ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ ⟨Or.inr ⟨x₀, hx₀⟩, fun ν hν ↦ ?_⟩⟩
    · rcases hρ_eq with huni | hex
      · exfalso
        have hle := hρ_min (superquadEquil1 m κ (defaultPole 2))
          ((isEquilibrium_iff_superquad_ge_kappa1 hm hge1).mpr
            (Or.inr ⟨defaultPole 2, EventuallyEq.rfl⟩))
        rw [freeEnergy_congr_ae huni] at hle
        exact not_lt_of_ge hle (huni_gt (defaultPole 2))
      · exact hex
    · rw [freeEnergy_congr_ae hx₀]
      rcases (isEquilibrium_iff_superquad_ge_kappa1 hm hge1).mp hν with huni | ⟨y₀, hy₀⟩
      · rw [freeEnergy_congr_ae huni]; exact (huni_gt x₀).le
      · rw [freeEnergy_congr_ae hy₀, freeEnergy_superquadEquil1_indep hm hk3.le x₀ y₀]

/-- Theorem 6.1: complete classification of density-level global
energy minimizers on $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^2)$ for $m > 2$ and $d = 2$ across
$[0, \kappa_c)$, $\{\kappa_c\}$, and $(\kappa_c, \infty)$ with $\kappa_3 < \kappa_c < \kappa_1$,
together with strict monotonicity of $E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}]$ for
$\kappa \ge \kappa_3$. -/
theorem thm_gminimizers_mg2 {m : ℝ} (hm : 2 < m) :
    (kappa3 m < kappaC m ∧ kappaC m < kappa1 2 m) ∧
    (∀ κ : ℝ, 0 ≤ κ → κ < kappaC m →
      ∀ ρ : UnitSphere 2 → ℝ,
        IsGlobalMinimizer 2 m κ ρ ↔ ρ =ᵐ[sphereMeasure 2] uniformDensity 2) ∧
    (∀ ρ : UnitSphere 2 → ℝ,
      IsGlobalMinimizer 2 m (kappaC m) ρ ↔
        ρ =ᵐ[sphereMeasure 2] uniformDensity 2 ∨
          ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m (kappaC m) x₀) ∧
    (∀ κ : ℝ, kappaC m < κ →
      ∀ ρ : UnitSphere 2 → ℝ,
        IsGlobalMinimizer 2 m κ ρ ↔
          ∃ x₀ : UnitSphere 2, ρ =ᵐ[sphereMeasure 2] superquadEquil1 m κ x₀) ∧
    (∀ x₀ : UnitSphere 2,
      StrictMonoOn
        (fun κ ↦ freeEnergy 2 m κ (uniformDensity 2) - freeEnergy 2 m κ (superquadEquil1 m κ x₀))
        (Ici (kappa3 m))) :=
  ⟨kappaC_mem_Ioo hm,
   fun _ hκ0 hκ _ ↦ isGlobalMinimizer_iff_superquad_lt_kappaC hm hκ0 hκ,
   fun _ ↦ isGlobalMinimizer_iff_superquad_kappaC hm,
   fun _ hκ _ ↦ isGlobalMinimizer_iff_superquad_gt_kappaC hm hκ,
   fun x₀ ↦ by
     refine fun κ₁ hκ₁ κ₂ hκ₂ hlt ↦ ?_
     dsimp only
     rw [freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hκ₁ x₀,
       freeEnergy_uniformDensity_sub_superquadEquil1_eq hm hκ₂ x₀]
     exact strictMonoOn_superquadEnergyDiff1 hm hκ₁ hκ₂ hlt⟩

private lemma densityMeasure_congr_ae {d : ℕ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (hae : ρ₁ =ᵐ[sphereMeasure d] ρ₂) : densityMeasure d ρ₁ = densityMeasure d ρ₂ := by
  rw [densityMeasure_def, densityMeasure_def]
  exact withDensity_congr_ae (hae.mono fun _ h ↦ by dsimp only; rw [h])

/-- Measure-level version of Theorem 6.1 over
$\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^2)$ for $m > 2$ and $d = 2$. -/
theorem thm_gminimizers_mg2_measure {m : ℝ} (hm : 2 < m) :
    (kappa3 m < kappaC m ∧ kappaC m < kappa1 2 m) ∧
    (∀ κ : ℝ, 0 ≤ κ → κ < kappaC m →
      ∀ μ : Measure (UnitSphere 2),
        IsMeasureGlobalMinimizer 2 m κ μ ↔ μ = densityMeasure 2 (uniformDensity 2)) ∧
    (∀ μ : Measure (UnitSphere 2),
      IsMeasureGlobalMinimizer 2 m (kappaC m) μ ↔
        μ = densityMeasure 2 (uniformDensity 2) ∨
          ∃ x₀ : UnitSphere 2, μ = densityMeasure 2 (superquadEquil1 m (kappaC m) x₀)) ∧
    (∀ κ : ℝ, kappaC m < κ →
      ∀ μ : Measure (UnitSphere 2),
        IsMeasureGlobalMinimizer 2 m κ μ ↔
          ∃ x₀ : UnitSphere 2, μ = densityMeasure 2 (superquadEquil1 m κ x₀)) := by
  refine ⟨kappaC_mem_Ioo hm, fun κ hκ0 hκ μ ↦ ?_, fun μ ↦ ?_, fun κ hκ μ ↦ ?_⟩
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun hμ ↦ ⟨uniformDensity 2,
      (isGlobalMinimizer_iff_superquad_lt_kappaC hm hκ0 hκ).mpr EventuallyEq.rfl, hμ⟩⟩
    rw [hμ, densityMeasure_congr_ae ((isGlobalMinimizer_iff_superquad_lt_kappaC hm hκ0 hκ).mp hρ)]
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun hμ ↦ ?_⟩
    · rcases (isGlobalMinimizer_iff_superquad_kappaC hm).mp hρ with huni | ⟨x₀, hae⟩
      · exact Or.inl (hμ.trans (densityMeasure_congr_ae huni))
      · exact Or.inr ⟨x₀, hμ.trans (densityMeasure_congr_ae hae)⟩
    · rcases hμ with huni | ⟨x₀, hx₀⟩
      · exact ⟨uniformDensity 2,
          (isGlobalMinimizer_iff_superquad_kappaC hm).mpr (Or.inl EventuallyEq.rfl), huni⟩
      · exact ⟨superquadEquil1 m (kappaC m) x₀,
          (isGlobalMinimizer_iff_superquad_kappaC hm).mpr (Or.inr ⟨x₀, EventuallyEq.rfl⟩), hx₀⟩
  · rw [isMeasureGlobalMinimizer_iff_exists_density]
    refine ⟨fun ⟨ρ, hρ, hμ⟩ ↦ ?_, fun ⟨x₀, hμ⟩ ↦ ⟨superquadEquil1 m κ x₀,
      (isGlobalMinimizer_iff_superquad_gt_kappaC hm hκ).mpr ⟨x₀, EventuallyEq.rfl⟩, hμ⟩⟩
    rcases (isGlobalMinimizer_iff_superquad_gt_kappaC hm hκ).mp hρ with ⟨x₀, hae⟩
    exact ⟨x₀, hμ.trans (densityMeasure_congr_ae hae)⟩

end Papers.arxiv_2509_23227

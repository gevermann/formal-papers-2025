module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.EnergyComparison
public import Papers.arxiv_2512_18358.ProfileDuality

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Energy Minimizers on `P(S^d)` and Disproof of Printed Case iii Range

Formalization of the global energy minimization theorem on `P(S^d)` for the fast-diffusion
aggregation model on the unit sphere under standard Lean axioms: 1-D monotonicity and minimization
of `profileEnergy d m κ` on `[0, 1]` across Cases i–iii, global minimization on `P(S^d)` for both
parts a) and b) (with the repaired Case iii exponent range `0 < m < 1 - 2 / (d - 1)`), disproofs
of the literally printed Case iii exponent range and reversed critical interval `(κ₁, κ₃)`, and
genuine-domain non-vacuity witnesses across all three parameter regimes.

## Main declarations

* `Papers.arxiv_2512_18358.profileEnergy_eq_sphereFastDiffusionEnergy_eqDensityKappa`,
  `Papers.arxiv_2512_18358.profileEnergy_eq_sphereFastDiffusionEnergy_mixedEqMeasure`,
  `Papers.arxiv_2512_18358.hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha`:
  profile-energy bridge identities and signed derivative on `(s̄, 1)`.
* `Papers.arxiv_2512_18358.profileEnergy_zero_le_case_i`,
  `Papers.arxiv_2512_18358.profileEnergy_sKappa_le_case_i`,
  `Papers.arxiv_2512_18358.profileEnergy_zero_le_case_ii`,
  `Papers.arxiv_2512_18358.profileEnergy_sKappa_le_case_ii`,
  `Papers.arxiv_2512_18358.profileEnergy_mixedEqKappa_le_case_ii`,
  `Papers.arxiv_2512_18358.profileEnergy_zero_le_of_le_kappa3_case_iii`,
  `Papers.arxiv_2512_18358.profileEnergy_min_le_case_iii`,
  `Papers.arxiv_2512_18358.profileEnergy_mixedEqKappa_le_of_ge_kappa1_case_iii`:
  exact 1-D minimization of `profileEnergy d m κ` on `[0, 1]` across Cases i–iii.
* `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_uniform_case_i`,
  `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_uniform_case_ii`,
  `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_eqDensityKappa_case_i`,
  `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_eqDensityKappa_case_ii`,
  `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_mixedEqKappa_case_ii`,
  `Papers.arxiv_2512_18358.global_energy_minimizers_part_a_case_i`,
  `Papers.arxiv_2512_18358.global_energy_minimizers_part_a_case_ii`,
  `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_uniform_case_iii`,
  `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_mixedEqKappa_case_iii`,
  `Papers.arxiv_2512_18358.global_energy_minimizers_part_b`:
  global energy minimizers on `P(S^d)` and strict monotonicity of energy differences.
* `Papers.arxiv_2512_18358.not_thm_global_min_part_b_literal_d3_quarter`,
  `Papers.arxiv_2512_18358.Ioo_kappa1_kappa3_eq_empty_case_iii`,
  `Papers.arxiv_2512_18358.nonvacuity_global_minimizers_cases`:
  erratum disproofs and concrete domain witnesses.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  `\label{thm:global-min}` (Section 4) and `\label{fig:m03-se}` caption.

## Formalization Notes

* In `\label{thm:global-min}` part b), the printed Case iii exponent range repeats the Case ii
  inequality `1 - 2 / (d - 1) < m < 1 - 2 / d` rather than `0 < m < 1 - 2 / (d - 1)`. The literal
  printed range is refuted at `(d, m) = (3, 1 / 4)` in
  `not_thm_global_min_part_b_literal_d3_quarter`, and the sharp repaired range
  `0 < m < 1 - 2 / (d - 1)` (`d ≥ 4`) is proved in `global_energy_minimizers_part_b`.
* In the caption of `\label{fig:m03-se}`, the critical threshold interval is printed as `(κ₁, κ₃)`
  despite `κ₃ < κ₁`; `Ioo_kappa1_kappa3_eq_empty_case_iii` proves
  `Ioo (kappa1 d m) (kappa3 d m) = ∅`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-! ### Private arithmetic, calculus, and monotonicity helpers -/

private lemma m_pos_case_ii' {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) :
    0 < m := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hle : 2 / ((d : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

private lemma m_lt_crit_case_iii' {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : m < 1 - 2 / (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt : 2 / (d : ℝ) < 2 / ((d : ℝ) - 1) :=
    div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  linarith

private lemma m_lt_one_of_lt_crit' {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    m < 1 := by
  linarith [div_pos two_pos (Nat.cast_pos.mpr hd : (0 : ℝ) < (d : ℝ))]

private lemma case_iii_param_bounds {d : ℕ} (hd : 4 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    1 ≤ d ∧ m < 1 - 2 / (d : ℝ) ∧ m < 1 ∧ 0 < sBar d m ∧ sBar d m < 1 := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii' (by omega) hm
  have hm_lt1 := m_lt_one_of_lt_crit' hd1 hm₂
  exact ⟨hd1, hm₂, hm_lt1, sBar_pos hd1 hm₂, sBar_lt_one hd1 hm₂⟩

private lemma case_ii_param_bounds {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    1 ≤ d ∧ 0 < m ∧ m < 1 ∧ 0 < sBar d m ∧ sBar d m < 1 := by
  have hd1 : 1 ≤ d := by omega
  exact ⟨hd1, m_pos_case_ii' hd hm₁, m_lt_one_of_lt_crit' hd1 hm₂,
    sBar_pos hd1 hm₂, sBar_lt_one hd1 hm₂⟩

private lemma A_neg_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm_gt : 1 - 2 / (d : ℝ) < m)
    (hm₁ : m < 1) : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0 := by
  by_cases hd1 : d = 1
  · subst hd1; simp only [Nat.cast_one, sub_self, zero_div, add_zero]
    exact div_neg_of_pos_of_neg one_pos (by linarith)
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    have hlt : 2 / (d : ℝ) < 2 / ((d : ℝ) - 1) :=
      div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
    have h2 : (1 - m) * ((d : ℝ) - 1) < 2 := (lt_div_iff₀ (by linarith)).mp (by linarith)
    have h3 : 1 / (m - 1) < -(((d : ℝ) - 1) / 2) := by
      rw [div_lt_iff_of_neg (by linarith)]; linarith
    linarith

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, ∃ f', HasDerivAt f f' x ∧ 0 ≤ f') :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ let ⟨_, hd, _⟩ := hderiv x hx; hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨f', hd, hnn⟩ := hderiv x hx
    rwa [hd.deriv]

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, ∃ f', HasDerivAt f f' x ∧ f' ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ let ⟨_, hd, _⟩ := hderiv x hx; hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨f', hd, hnp⟩ := hderiv x hx
    rwa [hd.deriv]

private lemma monotoneOn_profileEnergy_Icc_zero_sBar {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hge : ∀ η > 1, κ ≤ (HFun d m η)⁻¹) :
    MonotoneOn (profileEnergy d m κ) (Icc 0 (sBar d m)) := by
  have hm_lt1 := m_lt_one_of_lt_crit' hd hm₂
  refine monotoneOn_Icc_of_hasDerivAt_nonneg
    ((continuousOn_profileEnergy hd κ hm₀ hm_lt1).mono
      (Icc_subset_Icc_right (sBar_lt_one hd hm₂).le)) fun s hs ↦ ?_
  have hs_max : s < sMax d m := by rw [sMax_of_lt hm₂]; exact hs.2
  refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd κ hm₀ hm_lt1 hs.1 hs_max, ?_⟩
  have hgt := hge _ (one_lt_etaOfS hd hm_lt1 hs.1 hs_max)
  exact mul_nonneg hs.1.le (by linarith)

private lemma kappa1_lt_inv_HFun_of_strictMono {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hmono : StrictMonoOn (HFun d m) (Ioi 1)) (hη : 1 < η) :
    kappa1 d m < (HFun d m η)⁻¹ := by
  have hlt : HFun d m η < (kappa1 d m)⁻¹ := by
    have hη' : η < η + 1 := by linarith
    have h1 : HFun d m η < HFun d m (η + 1) :=
      hmono hη (show (1 : ℝ) < η + 1 by linarith) hη'
    have h2 : HFun d m (η + 1) ≤ (kappa1 d m)⁻¹ :=
      ge_of_tendsto (tendsto_HFun_atTop hd hm₀ hm₁)
        (eventually_ge_atTop (η + 1) |>.mono fun t ht ↦
          hmono.monotoneOn (show (1 : ℝ) < η + 1 by linarith)
            (show (1 : ℝ) < t by linarith) ht)
    exact h1.trans_le h2
  have hH_pos := HFun_pos hd hm₀ hm₁ hη
  have h1 := inv_strictAnti₀ hH_pos hlt
  rwa [inv_inv] at h1

private lemma inv_HFun_lt_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m η : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hη : 1 < η) :
    (HFun d m η)⁻¹ < kappa2 d m := by
  have hH1 : 0 < HFun d m 1 := HFun_one_pos (by omega) (m_pos_case_ii' hd hm₁) hm₂
  have hlt : HFun d m 1 < HFun d m η :=
    HFun_strictMonoOn_Ici hd hm₁ hm₂ self_mem_Ici hη.le hη
  rw [kappa2_def]
  exact inv_strictAnti₀ hH1 hlt

private lemma inv_HFun_bounds_case_iii {d : ℕ} (hd : 4 ≤ d) {m η : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hη : 1 < η) :
    kappa2 d m < (HFun d m η)⁻¹ ∧ (HFun d m η)⁻¹ < kappa1 d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii' (by omega) hm
  have hm₁ := m_lt_one_of_lt_crit' hd1 hm₂
  have hanti := HFun_strictAntiOn_Ici (by omega) hm₀ hm
  have hH_pos := HFun_pos hd1 hm₀ hm₁ hη
  have hlt2 : HFun d m η < HFun d m 1 := hanti self_mem_Ici hη.le hη
  have hgt1 : (kappa1 d m)⁻¹ < HFun d m η := by
    have h1 : HFun d m (η + 1) < HFun d m η :=
      hanti hη.le (show (1 : ℝ) ≤ η + 1 by linarith) (by linarith)
    have h2 : (kappa1 d m)⁻¹ ≤ HFun d m (η + 1) :=
      le_of_tendsto (tendsto_HFun_atTop hd1 hm₀ hm₁)
        (eventually_ge_atTop (η + 1) |>.mono fun t ht ↦
          hanti.antitoneOn (show (1 : ℝ) ≤ η + 1 by linarith)
            (show (1 : ℝ) ≤ t by linarith) ht)
    exact h2.trans_lt h1
  refine ⟨?_, ?_⟩
  · rw [kappa2_def]; exact inv_strictAnti₀ hH_pos hlt2
  · have h := inv_strictAnti₀ (inv_pos.mpr (kappa1_pos d hm₀)) hgt1
    rwa [inv_inv] at h

private lemma inv_HFun_etaOfS_strictMonoOn_of_HFun_strictMono {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hmono : StrictMonoOn (HFun d m) (Ioi 1)) :
    StrictMonoOn (fun s ↦ (HFun d m (etaOfS d m s))⁻¹) (Ioo 0 (sMax d m)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hη₁ := one_lt_etaOfS hd hm₁ hs₁.1 hs₁.2
  have hη₂ := one_lt_etaOfS hd hm₁ hs₂.1 hs₂.2
  have hη_lt : etaOfS d m s₂ < etaOfS d m s₁ := etaOfS_strictAntiOn hd hm₁ hs₁ hs₂ hlt
  have hH_lt : HFun d m (etaOfS d m s₂) < HFun d m (etaOfS d m s₁) := hmono hη₂ hη₁ hη_lt
  exact inv_strictAnti₀ (HFun_pos hd hm₀ hm₁ hη₂) hH_lt

private lemma inv_HFun_etaOfS_strictAntiOn_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictAntiOn (fun s ↦ (HFun d m (etaOfS d m s))⁻¹) (Ioo 0 (sMax d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₁ := m_lt_one_of_lt_crit' hd1 (m_lt_crit_case_iii' (by omega) hm)
  intro s₁ hs₁ s₂ hs₂ hlt
  have hη₁ := one_lt_etaOfS hd1 hm₁ hs₁.1 hs₁.2
  have hη₂ := one_lt_etaOfS hd1 hm₁ hs₂.1 hs₂.2
  have hη_lt : etaOfS d m s₂ < etaOfS d m s₁ := etaOfS_strictAntiOn hd1 hm₁ hs₁ hs₂ hlt
  have hH_lt : HFun d m (etaOfS d m s₁) < HFun d m (etaOfS d m s₂) :=
    HFun_strictAntiOn_Ioi (by omega) hm₀ hm hη₂ hη₁ hη_lt
  exact inv_strictAnti₀ (HFun_pos hd1 hm₀ hm₁ hη₁) hH_lt

private lemma alphaOfS_strictMono {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    StrictMono (alphaOfS d m) := by
  intro s₁ s₂ hlt
  rw [alphaOfS_def, alphaOfS_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt _) (sub_pos.mpr (sBar_lt_one hd hm))

private lemma isProbabilityMeasure_uniformSphere (d : ℕ) :
    IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  rw [uniformSphereMeasure_eq_acSphereMeasure d]
  exact isProbabilityMeasure_acSphereMeasure d (isSphereProbDensity_unif d)

/-! ### Section 1: 1-D profile bridge identities, signed derivative, and minimization -/

section ProfileMinimization

/-- On the AC equilibrium branch `H(η_κ) = κ⁻¹` (`η_κ > 1`), `profileEnergy d m κ (s_κ)` equals
the free energy of `ρ_κ dS` for every axis `x₀ ∈ S^d`. -/
theorem profileEnergy_eq_sphereFastDiffusionEnergy_eqDensityKappa {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hη : 1 < etaKappa d m κ)
    (hH : HFun d m (etaKappa d m κ) = κ⁻¹) (x₀ : S(d)) :
    profileEnergy d m κ (sKappa d m κ) =
      sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) := by
  have hdens : acProfileDensity d m (etaKappa d m κ) x₀ = eqDensityKappa d m κ x₀ := by
    ext x
    rw [acProfileDensity_eq_acEqDensity hd hm₀ hm₁ hη hH x₀ x, eqDensityKappa_def, lambdaKappa_def,
      sKappa_def]
  rw [sKappa_def, profileEnergy_sFun hd κ hm₁ hη x₀, hdens]

/-- On the mixed singular-regular branch (`0 ≤ α < 1`, `m < 1 - 2 / d`), `profileEnergy` at
`α + (1 - α) s̄` equals the free energy of `mixedEqMeasure d m α x₀` for every axis `x₀ ∈ S^d`. -/
theorem profileEnergy_eq_sphereFastDiffusionEnergy_mixedEqMeasure {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (κ : ℝ) {α : ℝ} (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x₀ : S(d)) :
    profileEnergy d m κ (α + (1 - α) * sBar d m) =
      sphereFastDiffusionEnergy d m κ (mixedEqMeasure d m α x₀) := by
  rw [mixedEqMeasure_def]
  exact profileEnergy_mixed hd κ hm hα₀ hα₁ x₀

/-- Signed form of the 1-D derivative of `profileEnergy d m κ` on `(s̄, 1)`:
`E_prof'(s) = s * (κ(α(s)) - κ)`. -/
theorem hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ)
    {s : ℝ} (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) (hs₀ : sBar d m < s) (hs₁ : s < 1) :
    HasDerivAt (profileEnergy d m κ) (s * (kappaOfAlpha d m (alphaOfS d m s) - κ)) s := by
  have hs_pos : 0 < s := (sBar_pos hd hm).trans hs₀
  have hden : sBar d m + alphaOfS d m s * (1 - sBar d m) = s := by
    have h := alphaOfS_convex_comb hd hm (s := s)
    linarith
  refine (hasDerivAt_profileEnergy_Ioo_sBar hd κ hm₀ hm hs₀ hs₁).congr_deriv ?_
  rw [kappaOfAlpha_def, hden]
  field_simp [hs_pos.ne']

/-- Case i subcritical (`κ ≤ κ₁`): `s = 0` minimizes `profileEnergy d m κ` on `[0, 1]`. -/
theorem profileEnergy_zero_le_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : κ ≤ kappa1 d m) :
    ∀ s ∈ Icc (0 : ℝ) 1, profileEnergy d m κ 0 ≤ profileEnergy d m κ s := by
  have hmono_H := HFun_strictMonoOn_Ioi hd hm₀ hm₁ (A_neg_case_i hd hm_gt hm₁)
  have hmono : MonotoneOn (profileEnergy d m κ) (Icc 0 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (continuousOn_profileEnergy hd κ hm₀ hm₁)
      fun s hs ↦ ?_
    have hs_max : s < sMax d m := by rw [sMax_of_ge hm_gt.le]; exact hs.2
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd κ hm₀ hm₁ hs.1 hs_max, ?_⟩
    have hgt := kappa1_lt_inv_HFun_of_strictMono hd hm₀ hm₁ hmono_H
      (one_lt_etaOfS hd hm₁ hs.1 hs_max)
    exact mul_nonneg hs.1.le (by linarith)
  intro s hs
  exact hmono ⟨le_rfl, zero_le_one⟩ hs hs.1

/-- Case i supercritical (`κ > κ₁`): `s = s_κ` minimizes `profileEnergy d m κ` on `[0, 1]`. -/
theorem profileEnergy_sKappa_le_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) :
    ∀ s ∈ Icc (0 : ℝ) 1, profileEnergy d m κ (sKappa d m κ) ≤ profileEnergy d m κ s := by
  have hη := one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ
  have hH := HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ
  set s₀ := sKappa d m κ
  have hs₀_pos : 0 < s₀ := by
    rw [show s₀ = sFun d m (etaKappa d m κ) from sKappa_def d m κ]
    exact sFun_pos d hm₁ hη
  have hs₀_lt1 : s₀ < 1 := by
    rw [show s₀ = sFun d m (etaKappa d m κ) from sKappa_def d m κ]
    exact sFun_lt_one d m hη
  have hmax : sMax d m = 1 := sMax_of_ge hm_gt.le
  have hinv_s₀ : (HFun d m (etaOfS d m s₀))⁻¹ = κ := by
    rw [show s₀ = sFun d m (etaKappa d m κ) from sKappa_def d m κ, etaOfS_sFun hd hm₁ hη, hH,
      inv_inv]
  have hmono_inv := inv_HFun_etaOfS_strictMonoOn_of_HFun_strictMono hd hm₀ hm₁
    (HFun_strictMonoOn_Ioi hd hm₀ hm₁ (A_neg_case_i hd hm_gt hm₁))
  have hcont := continuousOn_profileEnergy hd κ hm₀ hm₁
  have hanti : AntitoneOn (profileEnergy d m κ) (Icc 0 s₀) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos (hcont.mono (Icc_subset_Icc_right hs₀_lt1.le))
      fun s hs ↦ ?_
    have hs_max : s < sMax d m := by rw [hmax]; exact hs.2.trans hs₀_lt1
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd κ hm₀ hm₁ hs.1 hs_max, ?_⟩
    have hlt := hmono_inv ⟨hs.1, hs_max⟩ ⟨hs₀_pos, by rwa [hmax]⟩ hs.2
    dsimp only at hlt; rw [hinv_s₀] at hlt
    exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (by linarith)
  have hmono : MonotoneOn (profileEnergy d m κ) (Icc s₀ 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (hcont.mono (Icc_subset_Icc_left hs₀_pos.le))
      fun s hs ↦ ?_
    have hs_max : s < sMax d m := by rw [hmax]; exact hs.2
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd κ hm₀ hm₁ (hs₀_pos.trans hs.1) hs_max, ?_⟩
    have hlt := hmono_inv ⟨hs₀_pos, by rwa [hmax]⟩ ⟨hs₀_pos.trans hs.1, hs_max⟩ hs.1
    dsimp only at hlt; rw [hinv_s₀] at hlt
    exact mul_nonneg (hs₀_pos.trans hs.1).le (by linarith)
  intro s hs
  rcases le_total s s₀ with hle | hge
  · exact hanti ⟨hs.1, hle⟩ ⟨hs₀_pos.le, le_rfl⟩ hle
  · exact hmono ⟨le_rfl, hs₀_lt1.le⟩ ⟨hge, hs.2⟩ hge

/-- Case ii subcritical (`κ ≤ κ₁`): `s = 0` minimizes `profileEnergy d m κ` on `[0, 1]`. -/
theorem profileEnergy_zero_le_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : κ ≤ kappa1 d m) :
    ∀ s ∈ Icc (0 : ℝ) 1, profileEnergy d m κ 0 ≤ profileEnergy d m κ s := by
  obtain ⟨hd1, hm₀, hm_lt1, hsBar0, hsBar1⟩ := case_ii_param_bounds hd hm₁ hm₂
  have hcont := continuousOn_profileEnergy hd1 κ hm₀ hm_lt1
  have hmono_H := (HFun_strictMonoOn_Ici hd hm₁ hm₂).mono Ioi_subset_Ici_self
  have hmono1 : MonotoneOn (profileEnergy d m κ) (Icc 0 (sBar d m)) :=
    monotoneOn_profileEnergy_Icc_zero_sBar hd1 hm₀ hm₂ fun η hη ↦
      hκ.trans (kappa1_lt_inv_HFun_of_strictMono hd1 hm₀ hm_lt1 hmono_H hη).le
  have hmono2 : MonotoneOn (profileEnergy d m κ) (Icc (sBar d m) 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (hcont.mono (Icc_subset_Icc_left hsBar0.le))
      fun s hs ↦ ?_
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂ hs.1 hs.2, ?_⟩
    have hα0 : 0 < alphaOfS d m s := by
      rw [← alphaOfS_sBar d m]; exact alphaOfS_strictMono hd1 hm₂ hs.1
    have hα1 : alphaOfS d m s < 1 := alphaOfS_lt_one hd1 hm₂ hs.2
    have hk_gt : kappa2 d m < kappaOfAlpha d m (alphaOfS d m s) := by
      rw [← kappaOfAlpha_zero hd1 hm₂]
      exact kappaOfAlpha_strictMonoOn_case_ii hd hm₁ hm₂ ⟨le_rfl, one_pos⟩ ⟨hα0.le, hα1⟩ hα0
    have h12 := kappa1_lt_kappa2 hd hm₁ hm₂
    exact mul_nonneg (hsBar0.trans hs.1).le (by linarith)
  intro s hs
  rcases le_total s (sBar d m) with hle | hge
  · exact hmono1 ⟨le_rfl, hsBar0.le⟩ ⟨hs.1, hle⟩ hs.1
  · exact (hmono1 ⟨le_rfl, hsBar0.le⟩ ⟨hsBar0.le, le_rfl⟩ hsBar0.le).trans
      (hmono2 ⟨le_rfl, hsBar1.le⟩ ⟨hge, hs.2⟩ hge)

/-- Case ii AC regime (`κ₁ < κ < κ₂`): `s = s_κ` minimizes `profileEnergy d m κ` on `[0, 1]`. -/
theorem profileEnergy_sKappa_le_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) :
    ∀ s ∈ Icc (0 : ℝ) 1, profileEnergy d m κ (sKappa d m κ) ≤ profileEnergy d m κ s := by
  obtain ⟨hd1, hm₀, hm_lt1, hsBar0, hsBar1⟩ := case_ii_param_bounds hd hm₁ hm₂
  have hη := one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  have hH := HFun_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  set s₀ := sKappa d m κ
  have hs₀_pos : 0 < s₀ := by
    rw [show s₀ = sFun d m (etaKappa d m κ) from sKappa_def d m κ]
    exact sFun_pos d hm_lt1 hη
  have hs₀_lt : s₀ < sBar d m := sKappa_lt_sBar_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  have hmax : sMax d m = sBar d m := sMax_of_lt hm₂
  have hinv_s₀ : (HFun d m (etaOfS d m s₀))⁻¹ = κ := by
    rw [show s₀ = sFun d m (etaKappa d m κ) from sKappa_def d m κ, etaOfS_sFun hd1 hm_lt1 hη, hH,
      inv_inv]
  have hmono_inv := inv_HFun_etaOfS_strictMonoOn_of_HFun_strictMono hd1 hm₀ hm_lt1
    ((HFun_strictMonoOn_Ici hd hm₁ hm₂).mono Ioi_subset_Ici_self)
  have hcont := continuousOn_profileEnergy hd1 κ hm₀ hm_lt1
  have hanti1 : AntitoneOn (profileEnergy d m κ) (Icc 0 s₀) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos
      (hcont.mono (Icc_subset_Icc_right (hs₀_lt.trans hsBar1).le)) fun s hs ↦ ?_
    have hs_max : s < sMax d m := by rw [hmax]; exact hs.2.trans hs₀_lt
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd1 κ hm₀ hm_lt1 hs.1 hs_max, ?_⟩
    have hlt := hmono_inv ⟨hs.1, hs_max⟩ ⟨hs₀_pos, by rwa [hmax]⟩ hs.2
    dsimp only at hlt; rw [hinv_s₀] at hlt
    exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (by linarith)
  have hmono1 : MonotoneOn (profileEnergy d m κ) (Icc s₀ (sBar d m)) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg
      (hcont.mono (Icc_subset_Icc hs₀_pos.le hsBar1.le)) fun s hs ↦ ?_
    have hs_max : s < sMax d m := by rw [hmax]; exact hs.2
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd1 κ hm₀ hm_lt1 (hs₀_pos.trans hs.1) hs_max, ?_⟩
    have hlt := hmono_inv ⟨hs₀_pos, by rwa [hmax]⟩ ⟨hs₀_pos.trans hs.1, hs_max⟩ hs.1
    dsimp only at hlt; rw [hinv_s₀] at hlt
    exact mul_nonneg (hs₀_pos.trans hs.1).le (by linarith)
  have hmono2 : MonotoneOn (profileEnergy d m κ) (Icc (sBar d m) 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (hcont.mono (Icc_subset_Icc_left hsBar0.le))
      fun s hs ↦ ?_
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂ hs.1 hs.2, ?_⟩
    have hα0 : 0 < alphaOfS d m s := by
      rw [← alphaOfS_sBar d m]; exact alphaOfS_strictMono hd1 hm₂ hs.1
    have hα1 : alphaOfS d m s < 1 := alphaOfS_lt_one hd1 hm₂ hs.2
    have hk_gt : kappa2 d m < kappaOfAlpha d m (alphaOfS d m s) := by
      rw [← kappaOfAlpha_zero hd1 hm₂]
      exact kappaOfAlpha_strictMonoOn_case_ii hd hm₁ hm₂ ⟨le_rfl, one_pos⟩ ⟨hα0.le, hα1⟩ hα0
    exact mul_nonneg (hsBar0.trans hs.1).le (by linarith)
  intro s hs
  rcases le_total s s₀ with hle | hge
  · exact hanti1 ⟨hs.1, hle⟩ ⟨hs₀_pos.le, le_rfl⟩ hle
  · rcases le_total s (sBar d m) with hle' | hge'
    · exact hmono1 ⟨le_rfl, hs₀_lt.le⟩ ⟨hge, hle'⟩ hge
    · exact (hmono1 ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le).trans
        (hmono2 ⟨le_rfl, hsBar1.le⟩ ⟨hge', hs.2⟩ hge')

/-- Case ii singular-regular regime (`κ ≥ κ₂`): `α_κ + (1 - α_κ) s̄` minimizes
`profileEnergy d m κ` on `[0, 1]`. -/
theorem profileEnergy_mixedEqKappa_le_of_ge_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m ≤ κ) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      profileEnergy d m κ (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ≤
        profileEnergy d m κ s := by
  obtain ⟨hd1, hm₀, hm_lt1, hsBar0, hsBar1⟩ := case_ii_param_bounds hd hm₁ hm₂
  set α₀ := alphaKappa d m κ
  set s₀ := α₀ + (1 - α₀) * sBar d m
  have hα₀_mem : α₀ ∈ Ico (0 : ℝ) 1 := by
    rcases hκ.eq_or_lt with rfl | hgt
    · rw [show α₀ = 0 from alphaKappa_kappa2_case_ii hd hm₁ hm₂]; exact ⟨le_rfl, one_pos⟩
    · have h := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hgt; exact ⟨h.1.le, h.2⟩
  have hs₀_ge : sBar d m ≤ s₀ := by dsimp only [s₀]; nlinarith [hα₀_mem.1, hsBar1]
  have hs₀_lt1 : s₀ < 1 := by dsimp only [s₀]; nlinarith [hα₀_mem.2, hsBar1]
  have hα_s₀ : alphaOfS d m s₀ = α₀ := alphaOfS_convex_comb_inv hd1 hm₂
  have hk_α₀ : kappaOfAlpha d m α₀ = κ := kappaOfAlpha_alphaKappa_case_ii hd hm₁ hm₂ hκ
  have hmono_k := kappaOfAlpha_strictMonoOn_case_ii hd hm₁ hm₂
  have hcont := continuousOn_profileEnergy hd1 κ hm₀ hm_lt1
  have hanti1 : AntitoneOn (profileEnergy d m κ) (Icc 0 (sBar d m)) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos (hcont.mono (Icc_subset_Icc_right hsBar1.le))
      fun s hs ↦ ?_
    have hs_max : s < sMax d m := by rw [sMax_of_lt hm₂]; exact hs.2
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd1 κ hm₀ hm_lt1 hs.1 hs_max, ?_⟩
    have hlt := inv_HFun_lt_kappa2_case_ii hd hm₁ hm₂ (one_lt_etaOfS hd1 hm_lt1 hs.1 hs_max)
    exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (by linarith)
  have hanti2 : AntitoneOn (profileEnergy d m κ) (Icc (sBar d m) s₀) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos
      (hcont.mono (Icc_subset_Icc hsBar0.le hs₀_lt1.le)) fun s hs ↦ ?_
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂ hs.1
      (hs.2.trans hs₀_lt1), ?_⟩
    have hα_pos : 0 < alphaOfS d m s := by
      rw [← alphaOfS_sBar d m]; exact alphaOfS_strictMono hd1 hm₂ hs.1
    have hα_lt : alphaOfS d m s < α₀ := by
      rw [← hα_s₀]; exact alphaOfS_strictMono hd1 hm₂ hs.2
    have hk_lt : kappaOfAlpha d m (alphaOfS d m s) < κ := by
      rw [← hk_α₀]
      exact hmono_k ⟨hα_pos.le, hα_lt.trans hα₀_mem.2⟩ hα₀_mem hα_lt
    exact mul_nonpos_of_nonneg_of_nonpos (hsBar0.trans hs.1).le (by linarith)
  have hmono3 : MonotoneOn (profileEnergy d m κ) (Icc s₀ 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg
      (hcont.mono (Icc_subset_Icc_left (hsBar0.trans_le hs₀_ge).le)) fun s hs ↦ ?_
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂
      (hs₀_ge.trans_lt hs.1) hs.2, ?_⟩
    have hα_gt : α₀ < alphaOfS d m s := by
      rw [← hα_s₀]; exact alphaOfS_strictMono hd1 hm₂ hs.1
    have hα_lt1 : alphaOfS d m s < 1 := alphaOfS_lt_one hd1 hm₂ hs.2
    have hk_gt : κ < kappaOfAlpha d m (alphaOfS d m s) := by
      rw [← hk_α₀]
      exact hmono_k hα₀_mem ⟨hα₀_mem.1.trans hα_gt.le, hα_lt1⟩ hα_gt
    exact mul_nonneg (hsBar0.trans (hs₀_ge.trans_lt hs.1)).le (by linarith)
  intro s hs
  rcases le_total s (sBar d m) with hle | hge
  · exact (hanti2 ⟨le_rfl, hs₀_ge⟩ ⟨hs₀_ge, le_rfl⟩ hs₀_ge).trans
      (hanti1 ⟨hs.1, hle⟩ ⟨hsBar0.le, le_rfl⟩ hle)
  · rcases le_total s s₀ with hle' | hge'
    · exact hanti2 ⟨hge, hle'⟩ ⟨hs₀_ge, le_rfl⟩ hle'
    · exact hmono3 ⟨le_rfl, hs₀_lt1.le⟩ ⟨hge', hs.2⟩ hge'

/-- Case ii singular-regular regime (`κ > κ₂`): `α_κ + (1 - α_κ) s̄` minimizes
`profileEnergy d m κ` on `[0, 1]`. -/
theorem profileEnergy_mixedEqKappa_le_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m < κ) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      profileEnergy d m κ (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ≤
        profileEnergy d m κ s :=
  profileEnergy_mixedEqKappa_le_of_ge_kappa2_case_ii hd hm₁ hm₂ hκ.le

/-- Private helper for Case iii on `[s̄, 1]` when `κ ≥ κ₂`: `profileEnergy` is antitone on
`[s̄, s_hi]` and monotone on `[s_hi, 1]`, where `s_hi = α_κ + (1 - α_κ) s̄`. -/
private lemma profileEnergy_mixed_ge_kappa2_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa2 d m ≤ κ) :
    let s_hi := alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m
    sBar d m < s_hi ∧ s_hi < 1 ∧
      AntitoneOn (profileEnergy d m κ) (Icc (sBar d m) s_hi) ∧
      MonotoneOn (profileEnergy d m κ) (Icc s_hi 1) := by
  obtain ⟨hd1, hm₂, hm_lt1, hsBar0, hsBar1⟩ := case_iii_param_bounds hd hm
  have hκ₃ : kappa3 d m < κ := (kappa3_lt_kappa2 (by omega) hm₀ hm).trans_le hκ
  have hab0 := alphaBar_pos (by omega) hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  set α_hi := alphaKappa d m κ
  set s_hi := α_hi + (1 - α_hi) * sBar d m
  have hα_hi : α_hi ∈ Ioo (alphaBar d m) 1 := alphaKappa_mem_Ioo_case_iii (by omega) hm₀ hm hκ₃
  have hs_hi_gt : sBar d m < s_hi := by dsimp only [s_hi]; nlinarith [hab0, hα_hi.1, hsBar1]
  have hs_hi_lt1 : s_hi < 1 := by dsimp only [s_hi]; nlinarith [hα_hi.2, hsBar1]
  have hα_shi : alphaOfS d m s_hi = α_hi := alphaOfS_convex_comb_inv hd1 hm₂
  have hk_hi : kappaOfAlpha d m α_hi = κ :=
    kappaOfAlpha_alphaKappa_case_iii (by omega) hm₀ hm hκ₃.le
  have hanti_k := kappaOfAlpha_strictAntiOn_Icc (by omega) hm₀ hm
  have hmono_k := kappaOfAlpha_strictMonoOn_Ico (by omega) hm₀ hm
  have hcont := continuousOn_profileEnergy hd1 κ hm₀ hm_lt1
  refine ⟨hs_hi_gt, hs_hi_lt1, ?_, ?_⟩
  · refine antitoneOn_Icc_of_hasDerivAt_nonpos
      (hcont.mono (Icc_subset_Icc hsBar0.le hs_hi_lt1.le)) fun s hs ↦ ?_
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂ hs.1
      (hs.2.trans hs_hi_lt1), ?_⟩
    have hα_pos : 0 < alphaOfS d m s := by
      rw [← alphaOfS_sBar d m]; exact alphaOfS_strictMono hd1 hm₂ hs.1
    have hα_lt : alphaOfS d m s < α_hi := by
      rw [← hα_shi]; exact alphaOfS_strictMono hd1 hm₂ hs.2
    have hk_lt : kappaOfAlpha d m (alphaOfS d m s) < κ := by
      rcases le_or_gt (alphaOfS d m s) (alphaBar d m) with hle | hgt
      · have h1 := hanti_k ⟨le_rfl, hab0.le⟩ ⟨hα_pos.le, hle⟩ hα_pos
        rw [kappaOfAlpha_zero hd1 hm₂] at h1
        exact h1.trans_le hκ
      · have h1 := hmono_k ⟨hgt.le, hα_lt.trans hα_hi.2⟩ ⟨hα_hi.1.le, hα_hi.2⟩ hα_lt
        rwa [hk_hi] at h1
    exact mul_nonpos_of_nonneg_of_nonpos (hsBar0.trans hs.1).le (by linarith)
  · refine monotoneOn_Icc_of_hasDerivAt_nonneg
      (hcont.mono (Icc_subset_Icc_left (hsBar0.trans hs_hi_gt).le)) fun s hs ↦ ?_
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂
      (hs_hi_gt.trans hs.1) hs.2, ?_⟩
    have hα_gt : α_hi < alphaOfS d m s := by
      rw [← hα_shi]; exact alphaOfS_strictMono hd1 hm₂ hs.1
    have hα_lt1 : alphaOfS d m s < 1 := alphaOfS_lt_one hd1 hm₂ hs.2
    have hk_gt : κ < kappaOfAlpha d m (alphaOfS d m s) := by
      rw [← hk_hi]
      exact hmono_k ⟨hα_hi.1.le, hα_hi.2⟩ ⟨(hα_hi.1.trans hα_gt).le, hα_lt1⟩ hα_gt
    exact mul_nonneg (hsBar0.trans (hs_hi_gt.trans hs.1)).le (by linarith)

/-- Case iii subcritical (`κ ≤ κ₃`): `s = 0` minimizes `profileEnergy d m κ` on `[0, 1]`. -/
theorem profileEnergy_zero_le_of_le_kappa3_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : κ ≤ kappa3 d m) :
    ∀ s ∈ Icc (0 : ℝ) 1, profileEnergy d m κ 0 ≤ profileEnergy d m κ s := by
  obtain ⟨hd1, hm₂, hm_lt1, hsBar0, hsBar1⟩ := case_iii_param_bounds hd hm
  have h32 := kappa3_lt_kappa2 (by omega) hm₀ hm
  have hab0 := alphaBar_pos (by omega) hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  have hcont := continuousOn_profileEnergy hd1 κ hm₀ hm_lt1
  have hmono1 : MonotoneOn (profileEnergy d m κ) (Icc 0 (sBar d m)) :=
    monotoneOn_profileEnergy_Icc_zero_sBar hd1 hm₀ hm₂ fun η hη ↦
      (hκ.trans h32.le).trans (inv_HFun_bounds_case_iii hd hm₀ hm hη).1.le
  have hmono2 : MonotoneOn (profileEnergy d m κ) (Icc (sBar d m) 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (hcont.mono (Icc_subset_Icc_left hsBar0.le))
      fun s hs ↦ ?_
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂ hs.1 hs.2, ?_⟩
    have hα0 : 0 ≤ alphaOfS d m s := alphaOfS_nonneg hd1 hm₂ hs.1.le
    have hα1 : alphaOfS d m s < 1 := alphaOfS_lt_one hd1 hm₂ hs.2
    have hk_ge : kappa3 d m ≤ kappaOfAlpha d m (alphaOfS d m s) := by
      rw [← kappaOfAlpha_alphaBar hd1 hm₂]
      rcases le_or_gt (alphaOfS d m s) (alphaBar d m) with hle | hgt
      · exact (kappaOfAlpha_strictAntiOn_Icc (by omega) hm₀ hm).antitoneOn
          ⟨hα0, hle⟩ ⟨hab0.le, le_rfl⟩ hle
      · exact (kappaOfAlpha_strictMonoOn_Ico (by omega) hm₀ hm).monotoneOn
          ⟨le_rfl, hab1⟩ ⟨hgt.le, hα1⟩ hgt.le
    exact mul_nonneg (hsBar0.trans hs.1).le (by linarith)
  intro s hs
  rcases le_total s (sBar d m) with hle | hge
  · exact hmono1 ⟨le_rfl, hsBar0.le⟩ ⟨hs.1, hle⟩ hs.1
  · exact (hmono1 ⟨le_rfl, hsBar0.le⟩ ⟨hsBar0.le, le_rfl⟩ hsBar0.le).trans
      (hmono2 ⟨le_rfl, hsBar1.le⟩ ⟨hge, hs.2⟩ hge)

/-- Case iii intermediate regime (`κ₃ < κ < κ₁`): every value of `profileEnergy d m κ` on `[0, 1]`
is bounded below by `min (profileEnergy d m κ 0) (profileEnergy d m κ (α_κ + (1 - α_κ) s̄))`. -/
theorem profileEnergy_min_le_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ) (hκ₁ : κ < kappa1 d m) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      min (profileEnergy d m κ 0)
        (profileEnergy d m κ (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m)) ≤
        profileEnergy d m κ s := by
  obtain ⟨hd1, hm₂, hm_lt1, hsBar0, hsBar1⟩ := case_iii_param_bounds hd hm
  have hcont := continuousOn_profileEnergy hd1 κ hm₀ hm_lt1
  set s_hi := alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m
  rcases lt_trichotomy κ (kappa2 d m) with hκ₂ | rfl | hκ₂
  · -- Subcase κ₃ < κ < κ₂
    have hab0 := alphaBar_pos (by omega) hm
    obtain ⟨hlo0, hlo_ab, hab_hi, hhi1⟩ :=
      alphaTildeKappa_lt_alphaBar_lt_alphaKappa_case_iii (by omega) hm₀ hm hκ₃ hκ₂
    set α_lo := alphaTildeKappa d m κ
    set α_hi := alphaKappa d m κ
    set s_lo := α_lo + (1 - α_lo) * sBar d m
    have hs_lo_gt : sBar d m < s_lo := by dsimp only [s_lo]; nlinarith [hlo0, hsBar1]
    have hs_lo_lt_hi : s_lo < s_hi := by
      dsimp only [s_lo, s_hi]; nlinarith [hlo_ab.trans hab_hi, hsBar1]
    have hs_hi_lt1 : s_hi < 1 := by dsimp only [s_hi]; nlinarith [hhi1, hsBar1]
    have hα_slo : alphaOfS d m s_lo = α_lo := alphaOfS_convex_comb_inv hd1 hm₂
    have hα_shi : alphaOfS d m s_hi = α_hi := alphaOfS_convex_comb_inv hd1 hm₂
    have hk_lo : kappaOfAlpha d m α_lo = κ :=
      kappaOfAlpha_alphaTildeKappa_case_iii (by omega) hm₀ hm hκ₃.le hκ₂.le
    have hk_hi : kappaOfAlpha d m α_hi = κ :=
      kappaOfAlpha_alphaKappa_case_iii (by omega) hm₀ hm hκ₃.le
    have hanti_k := kappaOfAlpha_strictAntiOn_Icc (by omega) hm₀ hm
    have hmono_k := kappaOfAlpha_strictMonoOn_Ico (by omega) hm₀ hm
    have hmono1 : MonotoneOn (profileEnergy d m κ) (Icc 0 (sBar d m)) :=
      monotoneOn_profileEnergy_Icc_zero_sBar hd1 hm₀ hm₂ fun η hη ↦
        hκ₂.le.trans (inv_HFun_bounds_case_iii hd hm₀ hm hη).1.le
    have hmono2 : MonotoneOn (profileEnergy d m κ) (Icc (sBar d m) s_lo) := by
      refine monotoneOn_Icc_of_hasDerivAt_nonneg
        (hcont.mono (Icc_subset_Icc hsBar0.le (hs_lo_lt_hi.trans hs_hi_lt1).le)) fun s hs ↦ ?_
      refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂ hs.1
        (hs.2.trans (hs_lo_lt_hi.trans hs_hi_lt1)), ?_⟩
      have hα_pos : 0 < alphaOfS d m s := by
        rw [← alphaOfS_sBar d m]; exact alphaOfS_strictMono hd1 hm₂ hs.1
      have hα_lt : alphaOfS d m s < α_lo := by
        rw [← hα_slo]; exact alphaOfS_strictMono hd1 hm₂ hs.2
      have hk_gt : κ < kappaOfAlpha d m (alphaOfS d m s) := by
        rw [← hk_lo]
        exact hanti_k ⟨hα_pos.le, (hα_lt.trans hlo_ab).le⟩ ⟨hlo0.le, hlo_ab.le⟩ hα_lt
      exact mul_nonneg (hsBar0.trans hs.1).le (by linarith)
    have hanti3 : AntitoneOn (profileEnergy d m κ) (Icc s_lo s_hi) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos
        (hcont.mono (Icc_subset_Icc (hsBar0.trans hs_lo_gt).le hs_hi_lt1.le)) fun s hs ↦ ?_
      refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂
        (hs_lo_gt.trans hs.1) (hs.2.trans hs_hi_lt1), ?_⟩
      have hα_gt : α_lo < alphaOfS d m s := by
        rw [← hα_slo]; exact alphaOfS_strictMono hd1 hm₂ hs.1
      have hα_lt : alphaOfS d m s < α_hi := by
        rw [← hα_shi]; exact alphaOfS_strictMono hd1 hm₂ hs.2
      have hk_lt : kappaOfAlpha d m (alphaOfS d m s) < κ := by
        rcases le_or_gt (alphaOfS d m s) (alphaBar d m) with hle | hgt
        · rw [← hk_lo]; exact hanti_k ⟨hlo0.le, hlo_ab.le⟩ ⟨(hlo0.trans hα_gt).le, hle⟩ hα_gt
        · rw [← hk_hi]; exact hmono_k ⟨hgt.le, hα_lt.trans hhi1⟩ ⟨hab_hi.le, hhi1⟩ hα_lt
      exact mul_nonpos_of_nonneg_of_nonpos (hsBar0.trans (hs_lo_gt.trans hs.1)).le (by linarith)
    have hmono4 : MonotoneOn (profileEnergy d m κ) (Icc s_hi 1) := by
      refine monotoneOn_Icc_of_hasDerivAt_nonneg
        (hcont.mono (Icc_subset_Icc_left (hsBar0.trans (hs_lo_gt.trans hs_lo_lt_hi)).le))
        fun s hs ↦ ?_
      refine ⟨_, hasDerivAt_profileEnergy_Ioo_sBar_kappaOfAlpha hd1 κ hm₀ hm₂
        ((hs_lo_gt.trans hs_lo_lt_hi).trans hs.1) hs.2, ?_⟩
      have hα_gt : α_hi < alphaOfS d m s := by
        rw [← hα_shi]; exact alphaOfS_strictMono hd1 hm₂ hs.1
      have hα_lt1 : alphaOfS d m s < 1 := alphaOfS_lt_one hd1 hm₂ hs.2
      have hk_gt : κ < kappaOfAlpha d m (alphaOfS d m s) := by
        rw [← hk_hi]
        exact hmono_k ⟨hab_hi.le, hhi1⟩ ⟨(hab_hi.trans hα_gt).le, hα_lt1⟩ hα_gt
      exact mul_nonneg (hsBar0.trans ((hs_lo_gt.trans hs_lo_lt_hi).trans hs.1)).le (by linarith)
    intro s hs
    rcases le_total s (sBar d m) with h1 | h1
    · exact (min_le_left _ _).trans (hmono1 ⟨le_rfl, hsBar0.le⟩ ⟨hs.1, h1⟩ hs.1)
    · rcases le_total s s_lo with h2 | h2
      · exact (min_le_left _ _).trans
          ((hmono1 ⟨le_rfl, hsBar0.le⟩ ⟨hsBar0.le, le_rfl⟩ hsBar0.le).trans
            (hmono2 ⟨le_rfl, hs_lo_gt.le⟩ ⟨h1, h2⟩ h1))
      · rcases le_total s s_hi with h3 | h3
        · exact (min_le_right _ _).trans (hanti3 ⟨h2, h3⟩ ⟨hs_lo_lt_hi.le, le_rfl⟩ h3)
        · exact (min_le_right _ _).trans (hmono4 ⟨le_rfl, hs_hi_lt1.le⟩ ⟨h3, hs.2⟩ h3)
  · -- Subcase κ = κ₂
    obtain ⟨hs_hi_gt, hs_hi_lt1, hanti2, hmono3⟩ :=
      profileEnergy_mixed_ge_kappa2_case_iii hd hm₀ hm le_rfl
    have hmono1 : MonotoneOn (profileEnergy d m (kappa2 d m)) (Icc 0 (sBar d m)) :=
      monotoneOn_profileEnergy_Icc_zero_sBar hd1 hm₀ hm₂ fun η hη ↦
        (inv_HFun_bounds_case_iii hd hm₀ hm hη).1.le
    intro s hs
    rcases le_total s (sBar d m) with h1 | h1
    · exact (min_le_left _ _).trans (hmono1 ⟨le_rfl, hsBar0.le⟩ ⟨hs.1, h1⟩ hs.1)
    · rcases le_total s s_hi with h2 | h2
      · exact (min_le_right _ _).trans (hanti2 ⟨h1, h2⟩ ⟨hs_hi_gt.le, le_rfl⟩ h2)
      · exact (min_le_right _ _).trans (hmono3 ⟨le_rfl, hs_hi_lt1.le⟩ ⟨h2, hs.2⟩ h2)
  · -- Subcase κ₂ < κ < κ₁
    obtain ⟨hs_hi_gt, hs_hi_lt1, hanti3, hmono4⟩ :=
      profileEnergy_mixed_ge_kappa2_case_iii hd hm₀ hm hκ₂.le
    have hη := one_lt_etaKappa_case_iii hd hm₀ hm hκ₂ hκ₁
    have hH := HFun_etaKappa_case_iii hd hm₀ hm hκ₂ hκ₁
    set s_ac := sKappa d m κ
    have hs_ac_pos : 0 < s_ac := by
      rw [show s_ac = sFun d m (etaKappa d m κ) from sKappa_def d m κ]; exact sFun_pos d hm_lt1 hη
    have hs_ac_lt : s_ac < sBar d m := sKappa_lt_sBar_case_iii hd hm₀ hm hκ₂ hκ₁
    have hmax : sMax d m = sBar d m := sMax_of_lt hm₂
    have hinv_ac : (HFun d m (etaOfS d m s_ac))⁻¹ = κ := by
      rw [show s_ac = sFun d m (etaKappa d m κ) from sKappa_def d m κ, etaOfS_sFun hd1 hm_lt1 hη,
        hH, inv_inv]
    have hanti_inv := inv_HFun_etaOfS_strictAntiOn_case_iii hd hm₀ hm
    have hmono1 : MonotoneOn (profileEnergy d m κ) (Icc 0 s_ac) := by
      refine monotoneOn_Icc_of_hasDerivAt_nonneg
        (hcont.mono (Icc_subset_Icc_right (hs_ac_lt.trans hsBar1).le)) fun s hs ↦ ?_
      have hs_max : s < sMax d m := by rw [hmax]; exact hs.2.trans hs_ac_lt
      refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd1 κ hm₀ hm_lt1 hs.1 hs_max, ?_⟩
      have hgt := hanti_inv ⟨hs.1, hs_max⟩ ⟨hs_ac_pos, by rwa [hmax]⟩ hs.2
      dsimp only at hgt; rw [hinv_ac] at hgt
      exact mul_nonneg hs.1.le (by linarith)
    have hanti2 : AntitoneOn (profileEnergy d m κ) (Icc s_ac (sBar d m)) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos
        (hcont.mono (Icc_subset_Icc hs_ac_pos.le hsBar1.le)) fun s hs ↦ ?_
      have hs_max : s < sMax d m := by rw [hmax]; exact hs.2
      refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd1 κ hm₀ hm_lt1 (hs_ac_pos.trans hs.1) hs_max,
        ?_⟩
      have hlt := hanti_inv ⟨hs_ac_pos, by rwa [hmax]⟩ ⟨hs_ac_pos.trans hs.1, hs_max⟩ hs.1
      dsimp only at hlt; rw [hinv_ac] at hlt
      exact mul_nonpos_of_nonneg_of_nonpos (hs_ac_pos.trans hs.1).le (by linarith)
    intro s hs
    rcases le_total s s_ac with h1 | h1
    · exact (min_le_left _ _).trans (hmono1 ⟨le_rfl, hs_ac_pos.le⟩ ⟨hs.1, h1⟩ hs.1)
    · rcases le_total s (sBar d m) with h2 | h2
      · exact (min_le_right _ _).trans
          ((hanti3 ⟨le_rfl, hs_hi_gt.le⟩ ⟨hs_hi_gt.le, le_rfl⟩ hs_hi_gt.le).trans
            (hanti2 ⟨h1, h2⟩ ⟨hs_ac_lt.le, le_rfl⟩ h2))
      · rcases le_total s s_hi with h3 | h3
        · exact (min_le_right _ _).trans (hanti3 ⟨h2, h3⟩ ⟨hs_hi_gt.le, le_rfl⟩ h3)
        · exact (min_le_right _ _).trans (hmono4 ⟨le_rfl, hs_hi_lt1.le⟩ ⟨h3, hs.2⟩ h3)

/-- Case iii supercritical (`κ ≥ κ₁`): `α_κ + (1 - α_κ) s̄` minimizes `profileEnergy d m κ`
on `[0, 1]`. -/
theorem profileEnergy_mixedEqKappa_le_of_ge_kappa1_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa1 d m ≤ κ) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      profileEnergy d m κ (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ≤
        profileEnergy d m κ s := by
  obtain ⟨hd1, hm₂, hm_lt1, hsBar0, hsBar1⟩ := case_iii_param_bounds hd hm
  have hκ₂ : kappa2 d m ≤ κ := (kappa2_lt_kappa1 hd hm₀ hm).le.trans hκ
  obtain ⟨hs_hi_gt, hs_hi_lt1, hanti2, hmono3⟩ :=
    profileEnergy_mixed_ge_kappa2_case_iii hd hm₀ hm hκ₂
  have hcont := continuousOn_profileEnergy hd1 κ hm₀ hm_lt1
  have hanti1 : AntitoneOn (profileEnergy d m κ) (Icc 0 (sBar d m)) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos (hcont.mono (Icc_subset_Icc_right hsBar1.le))
      fun s hs ↦ ?_
    have hs_max : s < sMax d m := by rw [sMax_of_lt hm₂]; exact hs.2
    refine ⟨_, hasDerivAt_profileEnergy_Ioo_sMax hd1 κ hm₀ hm_lt1 hs.1 hs_max, ?_⟩
    have hlt := (inv_HFun_bounds_case_iii hd hm₀ hm (one_lt_etaOfS hd1 hm_lt1 hs.1 hs_max)).2
    exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (by linarith)
  set s_hi := alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m
  intro s hs
  rcases le_total s (sBar d m) with h1 | h1
  · exact (hanti2 ⟨le_rfl, hs_hi_gt.le⟩ ⟨hs_hi_gt.le, le_rfl⟩ hs_hi_gt.le).trans
      (hanti1 ⟨hs.1, h1⟩ ⟨hsBar0.le, le_rfl⟩ h1)
  · rcases le_total s s_hi with h2 | h2
    · exact hanti2 ⟨h1, h2⟩ ⟨hs_hi_gt.le, le_rfl⟩ h2
    · exact hmono3 ⟨le_rfl, hs_hi_lt1.le⟩ ⟨h2, hs.2⟩ h2

end ProfileMinimization

/-! ### Section 2: Global energy minimizers on `P(S^d)` -/

section GlobalMinimizers

/-- Case i (`κ ≤ κ₁`): the uniform distribution is a global energy minimizer on `P(S^d)`. -/
theorem isGlobalEnergyMinimizer_uniform_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : κ ≤ kappa1 d m) :
    IsGlobalEnergyMinimizer d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  rw [isGlobalEnergyMinimizer_iff]
  refine ⟨isProbabilityMeasure_uniformSphere d, fun ν hν ↦ ?_⟩
  rw [← profileEnergy_zero d m κ]
  exact (profileEnergy_zero_le_case_i hd hm₀ hm_gt hm₁ hκ _
    ⟨norm_nonneg _, @norm_sphereBarycenter_le_one d ν hν⟩).trans
    (@profileEnergy_le_sphereFastDiffusionEnergy d hd m κ hm₀ hm₁ ν hν)

/-- Case ii (`κ ≤ κ₁`): the uniform distribution is a global energy minimizer on `P(S^d)`. -/
theorem isGlobalEnergyMinimizer_uniform_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : κ ≤ kappa1 d m) :
    IsGlobalEnergyMinimizer d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ := m_pos_case_ii' hd hm₁
  have hm_lt1 := m_lt_one_of_lt_crit' hd1 hm₂
  rw [isGlobalEnergyMinimizer_iff]
  refine ⟨isProbabilityMeasure_uniformSphere d, fun ν hν ↦ ?_⟩
  rw [← profileEnergy_zero d m κ]
  exact (profileEnergy_zero_le_case_ii hd hm₁ hm₂ hκ _
    ⟨norm_nonneg _, @norm_sphereBarycenter_le_one d ν hν⟩).trans
    (@profileEnergy_le_sphereFastDiffusionEnergy d hd1 m κ hm₀ hm_lt1 ν hν)

/-- Case i (`κ > κ₁`): the AC equilibrium `ρ_κ dS` is a global energy minimizer on `P(S^d)`
for every symmetry axis `x₀ ∈ S^d`. -/
theorem isGlobalEnergyMinimizer_eqDensityKappa_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) (x₀ : S(d)) :
    IsGlobalEnergyMinimizer d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) := by
  have hη := one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ
  have hH := HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ
  rw [isGlobalEnergyMinimizer_iff]
  refine ⟨isProbabilityMeasure_acSphereMeasure d
    (isSphereProbDensity_eqDensityKappa hd hm₀ hm₁ ((kappa1_pos d hm₀).trans hκ) hη hH x₀),
    fun ν hν ↦ ?_⟩
  rw [← profileEnergy_eq_sphereFastDiffusionEnergy_eqDensityKappa hd hm₀ hm₁ hη hH x₀]
  exact (profileEnergy_sKappa_le_case_i hd hm₀ hm_gt hm₁ hκ _
    ⟨norm_nonneg _, @norm_sphereBarycenter_le_one d ν hν⟩).trans
    (@profileEnergy_le_sphereFastDiffusionEnergy d hd m κ hm₀ hm₁ ν hν)

/-- Case ii (`κ₁ < κ < κ₂`): the AC equilibrium `ρ_κ dS` is a global energy minimizer on `P(S^d)`
for every symmetry axis `x₀ ∈ S^d`. -/
theorem isGlobalEnergyMinimizer_eqDensityKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) (x₀ : S(d)) :
    IsGlobalEnergyMinimizer d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ := m_pos_case_ii' hd hm₁
  have hm_lt1 := m_lt_one_of_lt_crit' hd1 hm₂
  have hη := one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  have hH := HFun_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  rw [isGlobalEnergyMinimizer_iff]
  refine ⟨isProbabilityMeasure_acSphereMeasure d
    (isSphereProbDensity_eqDensityKappa hd1 hm₀ hm_lt1 ((kappa1_pos d hm₀).trans hκ₁) hη hH x₀),
    fun ν hν ↦ ?_⟩
  rw [← profileEnergy_eq_sphereFastDiffusionEnergy_eqDensityKappa hd1 hm₀ hm_lt1 hη hH x₀]
  exact (profileEnergy_sKappa_le_case_ii hd hm₁ hm₂ hκ₁ hκ₂ _
    ⟨norm_nonneg _, @norm_sphereBarycenter_le_one d ν hν⟩).trans
    (@profileEnergy_le_sphereFastDiffusionEnergy d hd1 m κ hm₀ hm_lt1 ν hν)

/-- Case ii (`κ > κ₂`): the measure-valued equilibrium `μ_{α_κ}` is a global energy minimizer on
`P(S^d)` for every symmetry axis `x₀ ∈ S^d`. -/
theorem isGlobalEnergyMinimizer_mixedEqKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m < κ)
    (x₀ : S(d)) : IsGlobalEnergyMinimizer d m κ (mixedEqKappa d m κ x₀) := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ := m_pos_case_ii' hd hm₁
  have hm_lt1 := m_lt_one_of_lt_crit' hd1 hm₂
  have hα := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hκ
  rw [isGlobalEnergyMinimizer_iff]
  refine ⟨isProbabilityMeasure_mixedEqKappa hd hm₀ hm₂ (Or.inl ⟨hm₁, hκ⟩) x₀, fun ν hν ↦ ?_⟩
  rw [mixedEqKappa_def,
    ← profileEnergy_eq_sphereFastDiffusionEnergy_mixedEqMeasure hd1 κ hm₂ hα.1.le hα.2 x₀]
  exact (profileEnergy_mixedEqKappa_le_case_ii hd hm₁ hm₂ hκ _
    ⟨norm_nonneg _, @norm_sphereBarycenter_le_one d ν hν⟩).trans
    (@profileEnergy_le_sphereFastDiffusionEnergy d hd1 m κ hm₀ hm_lt1 ν hν)

/-- Global energy minimizers and strict monotonicity of `E[ρ_uni] - E[ρ_κ]` in Case i. -/
theorem global_energy_minimizers_part_a_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) :
    (∀ κ ≤ kappa1 d m,
      IsGlobalEnergyMinimizer d m κ (TauCeti.Probability.uniformSphereMeasure E(d))) ∧
    (∀ κ > kappa1 d m, ∀ x₀ : S(d),
      IsGlobalEnergyMinimizer d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀))) ∧
    (∀ x₀ : S(d), StrictMonoOn
      (fun κ ↦ sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)))
      (Ioi (kappa1 d m))) :=
  ⟨fun _ hκ ↦ isGlobalEnergyMinimizer_uniform_case_i hd hm₀ hm_gt hm₁ hκ,
    fun _ hκ x₀ ↦ isGlobalEnergyMinimizer_eqDensityKappa_case_i hd hm₀ hm_gt hm₁ hκ x₀,
    fun x₀ ↦ strictMonoOn_energy_unif_sub_eqDensityKappa_case_i hd hm₀ hm_gt hm₁ x₀⟩

/-- Global energy minimizers and strict monotonicity of `E[ρ_uni] - E[ρ_κ]` and
`E[ρ_uni] - E[μ_{α_κ}]` in Case ii. -/
theorem global_energy_minimizers_part_a_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    (∀ κ ≤ kappa1 d m,
      IsGlobalEnergyMinimizer d m κ (TauCeti.Probability.uniformSphereMeasure E(d))) ∧
    (∀ κ ∈ Ioo (kappa1 d m) (kappa2 d m), ∀ x₀ : S(d),
      IsGlobalEnergyMinimizer d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀))) ∧
    (∀ κ > kappa2 d m, ∀ x₀ : S(d),
      IsGlobalEnergyMinimizer d m κ (mixedEqKappa d m κ x₀)) ∧
    (∀ x₀ : S(d), StrictMonoOn
      (fun κ ↦ sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)))
      (Ioo (kappa1 d m) (kappa2 d m))) ∧
    (∀ x₀ : S(d), StrictMonoOn
      (fun κ ↦ sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀))
      (Ioi (kappa2 d m))) :=
  ⟨fun _ hκ ↦ isGlobalEnergyMinimizer_uniform_case_ii hd hm₁ hm₂ hκ,
    fun _ hκ x₀ ↦ isGlobalEnergyMinimizer_eqDensityKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2 x₀,
    fun _ hκ x₀ ↦ isGlobalEnergyMinimizer_mixedEqKappa_case_ii hd hm₁ hm₂ hκ x₀,
    fun x₀ ↦ strictMonoOn_energy_unif_sub_eqDensityKappa_case_ii hd hm₁ hm₂ x₀,
    fun x₀ ↦ strictMonoOn_energy_unif_sub_mixedEqKappa_Ioi_case_ii hd hm₁ hm₂ x₀⟩

/-- Case iii (`κ ≤ κ_c`): the uniform distribution is a global energy minimizer on `P(S^d)`. -/
theorem isGlobalEnergyMinimizer_uniform_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : κ ≤ kappaC d m) :
    IsGlobalEnergyMinimizer d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii' (by omega) hm
  have hm_lt1 := m_lt_one_of_lt_crit' hd1 hm₂
  rw [isGlobalEnergyMinimizer_iff]
  refine ⟨isProbabilityMeasure_uniformSphere d, fun ν hν ↦ ?_⟩
  have hmem : ‖sphereBarycenter d ν‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, @norm_sphereBarycenter_le_one d ν hν⟩
  have hprof := @profileEnergy_le_sphereFastDiffusionEnergy d hd1 m κ hm₀ hm_lt1 ν hν
  rcases le_or_gt κ (kappa3 d m) with hκ₃ | hκ₃
  · rw [← profileEnergy_zero d m κ]
    exact (profileEnergy_zero_le_of_le_kappa3_case_iii hd hm₀ hm hκ₃ _ hmem).trans hprof
  · have hκ₁ : κ < kappa1 d m := hκ.trans_lt (kappaC_lt_kappa1 hd hm₀ hm)
    let x₀ : S(d) := ⟨EuclideanSpace.single (0 : Fin (d + 1)) 1, by simp⟩
    have hα := alphaKappa_mem_Ioo_case_iii (by omega) hm₀ hm hκ₃
    have hle_mix :
        profileEnergy d m κ 0 ≤
          profileEnergy d m κ (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) := by
      rw [profileEnergy_zero,
        profileEnergy_eq_sphereFastDiffusionEnergy_mixedEqMeasure hd1 κ hm₂
          ((alphaBar_pos (by omega) hm).trans hα.1).le hα.2 x₀, ← mixedEqKappa_def]
      rcases hκ.eq_or_lt with rfl | hlt
      · exact (energy_unif_eq_mixedEqKappa_at_kappaC hd hm₀ hm x₀).le
      · exact (energy_unif_lt_mixedEqKappa_of_lt_kappaC hd hm₀ hm hκ₃.le hlt x₀).le
    rw [← profileEnergy_zero d m κ, ← min_eq_left hle_mix]
    exact (profileEnergy_min_le_case_iii hd hm₀ hm hκ₃ hκ₁ _ hmem).trans hprof

/-- Case iii (`κ ≥ κ_c`): the measure-valued equilibrium `μ_{α_κ}` is a global energy minimizer on
`P(S^d)` for every symmetry axis `x₀ ∈ S^d`. -/
theorem isGlobalEnergyMinimizer_mixedEqKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappaC d m ≤ κ) (x₀ : S(d)) :
    IsGlobalEnergyMinimizer d m κ (mixedEqKappa d m κ x₀) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii' (by omega) hm
  have hm_lt1 := m_lt_one_of_lt_crit' hd1 hm₂
  have hκ₃ : kappa3 d m < κ := (kappa3_lt_kappaC hd hm₀ hm).trans_le hκ
  have hα := alphaKappa_mem_Ioo_case_iii (by omega) hm₀ hm hκ₃
  have hα₀ : 0 ≤ alphaKappa d m κ := ((alphaBar_pos (by omega) hm).trans hα.1).le
  rw [isGlobalEnergyMinimizer_iff]
  refine ⟨isProbabilityMeasure_mixedEqKappa (by omega) hm₀ hm₂ (Or.inr ⟨hm, hκ₃.le⟩) x₀,
    fun ν hν ↦ ?_⟩
  have hmem : ‖sphereBarycenter d ν‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, @norm_sphereBarycenter_le_one d ν hν⟩
  have hprof := @profileEnergy_le_sphereFastDiffusionEnergy d hd1 m κ hm₀ hm_lt1 ν hν
  rw [mixedEqKappa_def,
    ← profileEnergy_eq_sphereFastDiffusionEnergy_mixedEqMeasure hd1 κ hm₂ hα₀ hα.2 x₀]
  rcases le_or_gt (kappa1 d m) κ with hκ₁ | hκ₁
  · exact (profileEnergy_mixedEqKappa_le_of_ge_kappa1_case_iii hd hm₀ hm hκ₁ _ hmem).trans hprof
  · have hle_unif :
        profileEnergy d m κ (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ≤
          profileEnergy d m κ 0 := by
      rw [profileEnergy_zero,
        profileEnergy_eq_sphereFastDiffusionEnergy_mixedEqMeasure hd1 κ hm₂ hα₀ hα.2 x₀,
        ← mixedEqKappa_def]
      rcases hκ.eq_or_lt with rfl | hgt
      · exact (energy_unif_eq_mixedEqKappa_at_kappaC hd hm₀ hm x₀).symm.le
      · exact (energy_mixedEqKappa_lt_unif_of_kappaC_lt hd hm₀ hm hgt x₀).le
    rw [← min_eq_right hle_unif]
    exact (profileEnergy_min_le_case_iii hd hm₀ hm hκ₃ hκ₁ _ hmem).trans hprof

/-- Global energy minimizers and strict monotonicity of `E[ρ_uni] - E[μ_{α_κ}]` in repaired
Case iii (`d ≥ 4`, `0 < m < 1 - 2 / (d - 1)`): there exists `κ_c ∈ (κ₃, κ₁)` separating the
uniform minimizer (`κ < κ_c`) from the measure-valued ground state `μ_{α_κ}` (`κ > κ_c`). -/
theorem global_energy_minimizers_part_b {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    ∃ κ_c, kappa3 d m < κ_c ∧ κ_c < kappa1 d m ∧
      (∀ κ < κ_c,
        IsGlobalEnergyMinimizer d m κ (TauCeti.Probability.uniformSphereMeasure E(d))) ∧
      (∀ κ > κ_c, ∀ x₀ : S(d),
        IsGlobalEnergyMinimizer d m κ (mixedEqKappa d m κ x₀)) ∧
      (∀ x₀ : S(d), StrictMonoOn
        (fun κ ↦ sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) -
          sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀))
        (Ioi (kappa3 d m))) :=
  ⟨kappaC d m, kappa3_lt_kappaC hd hm₀ hm, kappaC_lt_kappa1 hd hm₀ hm,
    fun _ hκ ↦ isGlobalEnergyMinimizer_uniform_case_iii hd hm₀ hm hκ.le,
    fun _ hκ x₀ ↦ isGlobalEnergyMinimizer_mixedEqKappa_case_iii hd hm₀ hm hκ.le x₀,
    fun x₀ ↦ strictMonoOn_energy_unif_sub_mixedEqKappa_Ioi_case_iii (by omega) hm₀ hm x₀⟩

end GlobalMinimizers

/-! ### Section 3: Erratum disproofs and genuine-domain non-vacuity witnesses -/

section ErrataAndNonVacuity

/-- Disproof of the literally printed Case iii exponent range `1 - 2 / (d - 1) < m < 1 - 2 / d`
at `(d, m) = (3, 1 / 4)`: the printed inequality holds, yet `κ₁ < κ₂`, no threshold `κ_c < κ₁`
admits a measure-valued equilibrium solving `f_κ(α) = g(α)` for all `κ > κ_c`, and the uniform
measure fails to minimize `E` on `(κ₁, κ₂)`. -/
theorem not_thm_global_min_part_b_literal_d3_quarter :
    (1 - 2 / ((3 : ℝ) - 1) < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 - 2 / (3 : ℝ)) ∧
    kappa1 3 (1 / 4) < kappa2 3 (1 / 4) ∧
    (¬ ∃ κ_c < kappa1 3 (1 / 4), ∀ κ > κ_c,
      ∃ α ∈ Ioo (0 : ℝ) 1, fKappa 3 (1 / 4) κ α = gSing 3 (1 / 4) α) ∧
    (∀ κ ∈ Ioo (kappa1 3 (1 / 4)) (kappa2 3 (1 / 4)),
      ¬ IsGlobalEnergyMinimizer 3 (1 / 4) κ (TauCeti.Probability.uniformSphereMeasure E(3))) := by
  have hm₁ : 1 - 2 / ((3 : ℝ) - 1) < (1 / 4 : ℝ) := by norm_num
  have hm₂ : (1 / 4 : ℝ) < 1 - 2 / (3 : ℝ) := by norm_num
  have h12 : kappa1 3 (1 / 4) < kappa2 3 (1 / 4) := kappa1_lt_kappa2 (d := 3) (by omega) hm₁ hm₂
  refine ⟨⟨hm₁, hm₂⟩, h12, ?_, ?_⟩
  · rintro ⟨κ_c, hκc, hall⟩
    exact not_exists_fKappa_eq_gSing_of_le_kappa2_case_ii (d := 3) (by omega) hm₁ hm₂ le_rfl
      (hall (kappa2 3 (1 / 4)) (hκc.trans h12))
  · intro κ hκ hmin
    let x₀ : S(3) := ⟨EuclideanSpace.single (0 : Fin 4) 1, by simp⟩
    have hprob : IsProbabilityMeasure (acSphereMeasure 3 (eqDensityKappa 3 (1 / 4) κ x₀)) :=
      isProbabilityMeasure_acSphereMeasure 3 (isSphereProbDensity_eqDensityKappa (d := 3)
        (by omega) (by norm_num) (by norm_num) ((kappa1_pos 3 (by norm_num)).trans hκ.1)
        (one_lt_etaKappa_case_ii (d := 3) (by omega) hm₁ hm₂ hκ.1 hκ.2)
        (HFun_etaKappa_case_ii (d := 3) (by omega) hm₁ hm₂ hκ.1 hκ.2) x₀)
    have hle := ((isGlobalEnergyMinimizer_iff 3 (1 / 4) κ).mp hmin).2 _ hprob
    have hlt := energy_eqDensityKappa_lt_unif_case_ii (d := 3) (by omega) hm₁ hm₂ hκ.1 hκ.2 x₀
    linarith

/-- In Case iii (`d ≥ 4`, `0 < m < 1 - 2 / (d - 1)`), `κ₃ < κ₁`, so the reversed open interval
`Ioo (kappa1 d m) (kappa3 d m)` is empty. -/
theorem Ioo_kappa1_kappa3_eq_empty_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    kappa3 d m < kappa1 d m ∧ Ioo (kappa1 d m) (kappa3 d m) = ∅ := by
  have h31 : kappa3 d m < kappa1 d m :=
    (kappa3_lt_kappa2 (by omega) hm₀ hm).trans (kappa2_lt_kappa1 hd hm₀ hm)
  exact ⟨h31, Ioo_eq_empty_of_le h31.le⟩

/-- Concrete genuine-domain non-vacuity witnesses for Cases i, ii, and iii on `S(2)`, `S(3)`, and
`S(5)` with explicit unit axes `x₀ ∈ S(d)` inhabiting all theorem hypotheses and minimizers. -/
theorem nonvacuity_global_minimizers_cases :
    (∃ x₀ : S(2), 1 ≤ 2 ∧ (0 : ℝ) < 1 / 2 ∧ 1 - 2 / (2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      IsGlobalEnergyMinimizer 2 (1 / 2) (kappa1 2 (1 / 2))
        (TauCeti.Probability.uniformSphereMeasure E(2)) ∧
      IsGlobalEnergyMinimizer 2 (1 / 2) (kappa1 2 (1 / 2) + 1)
        (acSphereMeasure 2 (eqDensityKappa 2 (1 / 2) (kappa1 2 (1 / 2) + 1) x₀))) ∧
    (∃ x₀ : S(3), 3 ≤ 3 ∧ 1 - 2 / ((3 : ℝ) - 1) < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 - 2 / (3 : ℝ) ∧
      IsGlobalEnergyMinimizer 3 (1 / 4) (kappa1 3 (1 / 4))
        (TauCeti.Probability.uniformSphereMeasure E(3)) ∧
      IsGlobalEnergyMinimizer 3 (1 / 4) ((kappa1 3 (1 / 4) + kappa2 3 (1 / 4)) / 2)
        (acSphereMeasure 3 (eqDensityKappa 3 (1 / 4)
          ((kappa1 3 (1 / 4) + kappa2 3 (1 / 4)) / 2) x₀)) ∧
      IsGlobalEnergyMinimizer 3 (1 / 4) (kappa2 3 (1 / 4) + 1)
        (mixedEqKappa 3 (1 / 4) (kappa2 3 (1 / 4) + 1) x₀)) ∧
    (∃ x₀ : S(5), 4 ≤ 5 ∧ (0 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) < 1 - 2 / ((5 : ℝ) - 1) ∧
      kappa3 5 (3 / 10) < kappaC 5 (3 / 10) ∧ kappaC 5 (3 / 10) < kappa1 5 (3 / 10) ∧
      IsGlobalEnergyMinimizer 5 (3 / 10) (kappa3 5 (3 / 10))
        (TauCeti.Probability.uniformSphereMeasure E(5)) ∧
      IsGlobalEnergyMinimizer 5 (3 / 10) (kappa1 5 (3 / 10))
        (mixedEqKappa 5 (3 / 10) (kappa1 5 (3 / 10)) x₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩, by omega, by norm_num, by norm_num,
      by norm_num, ?_, ?_⟩
    · exact isGlobalEnergyMinimizer_uniform_case_i (by omega) (by norm_num) (by norm_num)
        (by norm_num) le_rfl
    · exact isGlobalEnergyMinimizer_eqDensityKappa_case_i (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by linarith) _
  · have hm₁ : 1 - 2 / ((3 : ℝ) - 1) < (1 / 4 : ℝ) := by norm_num
    have hm₂ : (1 / 4 : ℝ) < 1 - 2 / (3 : ℝ) := by norm_num
    have h12 : kappa1 3 (1 / 4) < kappa2 3 (1 / 4) := kappa1_lt_kappa2 (d := 3) (by omega) hm₁ hm₂
    refine ⟨⟨EuclideanSpace.single (0 : Fin 4) 1, by simp⟩, by omega, hm₁, hm₂, ?_, ?_, ?_⟩
    · exact isGlobalEnergyMinimizer_uniform_case_ii (d := 3) (by omega) hm₁ hm₂ le_rfl
    · exact isGlobalEnergyMinimizer_eqDensityKappa_case_ii (d := 3) (by omega) hm₁ hm₂
        (by linarith) (by linarith) _
    · exact isGlobalEnergyMinimizer_mixedEqKappa_case_ii (d := 3) (by omega) hm₁ hm₂
        (by linarith) _
  · have hm₀ : (0 : ℝ) < 3 / 10 := by norm_num
    have hm : (3 / 10 : ℝ) < 1 - 2 / ((5 : ℝ) - 1) := by norm_num
    have h3c := kappa3_lt_kappaC (d := 5) (by omega) hm₀ hm
    have hc1 := kappaC_lt_kappa1 (d := 5) (by omega) hm₀ hm
    refine ⟨⟨EuclideanSpace.single (0 : Fin 6) 1, by simp⟩, by omega, hm₀, hm, h3c, hc1, ?_, ?_⟩
    · exact isGlobalEnergyMinimizer_uniform_case_iii (d := 5) (by omega) hm₀ hm h3c.le
    · exact isGlobalEnergyMinimizer_mixedEqKappa_case_iii (d := 5) (by omega) hm₀ hm hc1.le _

end ErrataAndNonVacuity

end Papers.arxiv_2512_18358

end

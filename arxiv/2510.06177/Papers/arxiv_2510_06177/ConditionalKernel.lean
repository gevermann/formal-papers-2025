module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.CopulaDensity
public import PaperLib.Probability.Copula.Measure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Conditional CDF Kernel and Bivariate Simulation for Power-Divergence Copulas

This module constructs the explicit regular conditional CDF kernel `pdCondCdf` for the
bivariate power-divergence copula $C_\lambda$ across all $\lambda \in \mathbb{R}$, verifies the
regular conditional CDF axioms `IsCopulaKernel`, and proves exactness of Supplement S4
Algorithm S1 (`simBivariatePD`) as a measure-preserving pushforward of
`unitUniformMeasure.prod unitUniformMeasure` onto `(pdCopula lam).measure`.

## Main declarations

* `Papers.arxiv_2510_06177.pdCondCdf`,
  `Papers.arxiv_2510_06177.pdCondCdf_mem_Icc`,
  `Papers.arxiv_2510_06177.pdCondCdf_monotone_right`,
  `Papers.arxiv_2510_06177.pdCondCdf_continuousWithinAt_right`,
  `Papers.arxiv_2510_06177.isUnitCdf_pdCondCdf`,
  `Papers.arxiv_2510_06177.measurable_pdCondCdf_left`,
  `Papers.arxiv_2510_06177.isCopulaKernel_pdCondCdf`:
  explicit regular conditional CDF kernel for `pdCopula lam` across all $\lambda \in \mathbb{R}$.
* `Papers.arxiv_2510_06177.simBivariatePD`,
  `Papers.arxiv_2510_06177.simBivariatePD_eq_unitQuantile`,
  `Papers.arxiv_2510_06177.measurable_simBivariatePD`,
  `Papers.arxiv_2510_06177.jointCdf_map_simBivariatePD`,
  `Papers.arxiv_2510_06177.map_simBivariatePD_eq_pdCopula_measure`:
  conditional-distribution bivariate simulation map, quantile identification, joint CDF
  verification, and pushforward law identity.

## Source correspondence

* Section 4.3 (`\label{sec:simulate_from_copula}`) and Supplement S4
  (`\label{sec:bivariate_simulation}`, `\label{alg:sim_bivariate}`) in
  `PearseBondell_ArchCopula_Arxiv.tex`: `pdCondCdf`,
  `isCopulaKernel_pdCondCdf`, `simBivariatePD`, `simBivariatePD_eq_unitQuantile`,
  `jointCdf_map_simBivariatePD`, `map_simBivariatePD_eq_pdCopula_measure`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Explicit Regular Conditional CDF Kernel -/

private theorem coe_add_lt_coe {a b c : ℝ} :
    (a : EReal) + (b : EReal) < (c : EReal) ↔ a + b < c := by
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]

private theorem coe_lt_coe_add {a b c : ℝ} :
    (c : EReal) < (a : EReal) + (b : EReal) ↔ c < a + b := by
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]

private theorem coe_add_eq_coe {a b c : ℝ} :
    (a : EReal) + (b : EReal) = (c : EReal) ↔ a + b = c := by
  rw [← EReal.coe_add, EReal.coe_eq_coe_iff]

private theorem div_le_div_of_neg_left {a b₁ b₂ : ℝ} (ha : a < 0) (hb₁ : b₁ < 0)
    (hb₂ : b₂ < 0) (h12 : b₁ ≤ b₂) : a / b₁ ≤ a / b₂ := by
  have hmul : (a / b₂) * b₁ = (a * b₁) / b₂ := by ring
  rw [div_le_iff_of_neg hb₁, hmul, div_le_iff_of_neg hb₂]
  nlinarith

private theorem div_lt_div_of_neg_left {a b₁ b₂ : ℝ} (ha : a < 0) (hb₁ : b₁ < 0)
    (hb₂ : b₂ < 0) (h12 : b₁ < b₂) : a / b₁ < a / b₂ := by
  have hmul : (a / b₂) * b₁ = (a * b₁) / b₂ := by ring
  rw [div_lt_iff_of_neg hb₁, hmul, div_lt_iff_of_neg hb₂]
  nlinarith

/-- Explicit regular conditional cumulative distribution function $C_\lambda(v \mid u)$ of the
bivariate power-divergence copula $C_\lambda$. -/
def pdCondCdf (lam u v : ℝ) : ℝ :=
  if v < 0 then 0
  else if 1 ≤ v then 1
  else if u ≤ 0 then 1
  else if 1 ≤ u then v
  else if v = 0 then 0
  else if (pdGen lam u + pdGen lam v : EReal) > pdGenZero lam then 0
  else if (pdGen lam u + pdGen lam v : EReal) = pdGenZero lam then
    (if 0 < lam then 1 - u ^ lam else 0)
  else pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v))

/-- Definitional unfolding of `pdCondCdf`. -/
theorem pdCondCdf_def (lam u v : ℝ) :
    pdCondCdf lam u v =
      if v < 0 then 0
      else if 1 ≤ v then 1
      else if u ≤ 0 then 1
      else if 1 ≤ u then v
      else if v = 0 then 0
      else if (pdGen lam u + pdGen lam v : EReal) > pdGenZero lam then 0
      else if (pdGen lam u + pdGen lam v : EReal) = pdGenZero lam then
        (if 0 < lam then 1 - u ^ lam else 0)
      else pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v)) :=
  (rfl)

private theorem pdCondCdf_of_neg {lam u v : ℝ} (hv : v < 0) : pdCondCdf lam u v = 0 := by
  simp [pdCondCdf_def, hv]

private theorem pdCondCdf_of_one_le {lam u v : ℝ} (hv : 1 ≤ v) : pdCondCdf lam u v = 1 := by
  simp [pdCondCdf_def, (by linarith : ¬ v < 0), hv]

private theorem pdCondCdf_of_nonpos_left {lam u v : ℝ} (hu : u ≤ 0)
    (hv0 : 0 ≤ v) (hv1 : v < 1) : pdCondCdf lam u v = 1 := by
  simp [pdCondCdf_def, not_lt.mpr hv0, not_le.mpr hv1, hu]

private theorem pdCondCdf_of_one_le_left {lam u v : ℝ} (hu : 1 ≤ u)
    (hv0 : 0 ≤ v) (hv1 : v < 1) : pdCondCdf lam u v = v := by
  simp [pdCondCdf_def, not_lt.mpr hv0, not_le.mpr hv1, (by linarith : ¬ u ≤ 0), hu]

private theorem pdCondCdf_of_zero_right {lam u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    pdCondCdf lam u 0 = 0 := by
  simp [pdCondCdf_def, not_le.mpr hu0, not_le.mpr hu1]

private theorem pdCondCdf_of_mem_Ioo {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    pdCondCdf lam u v =
      if (pdGen lam u + pdGen lam v : EReal) > pdGenZero lam then 0
      else if (pdGen lam u + pdGen lam v : EReal) = pdGenZero lam then
        (if 0 < lam then 1 - u ^ lam else 0)
      else pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v)) := by
  simp [pdCondCdf_def, not_lt.mpr hv.1.le, not_le.mpr hv.2, not_le.mpr hu.1,
    not_le.mpr hu.2, hv.1.ne']

private theorem pdCondCdf_of_mem_Ioo_gt {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : pdGenZero lam < (pdGen lam u + pdGen lam v : EReal)) :
    pdCondCdf lam u v = 0 := by
  rw [pdCondCdf_of_mem_Ioo hu hv, ite_eq_left hgt]

private theorem pdCondCdf_of_mem_Ioo_eq {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (heq : (pdGen lam u + pdGen lam v : EReal) = pdGenZero lam) :
    pdCondCdf lam u v = if 0 < lam then 1 - u ^ lam else 0 := by
  rw [pdCondCdf_of_mem_Ioo hu hv, ite_eq_right (not_lt.mpr heq.le), ite_eq_left heq]

private theorem pdCondCdf_of_mem_Ioo_lt {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u + pdGen lam v : EReal) < pdGenZero lam) :
    pdCondCdf lam u v =
      pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v)) := by
  rw [pdCondCdf_of_mem_Ioo hu hv, ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hlt.ne]

private theorem pdCondCdf_interior_mem_Ioo {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u + pdGen lam v : EReal) < pdGenZero lam) :
    pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v)) ∈
      Set.Ioo (0 : ℝ) 1 := by
  set t : ℝ := pdGen lam u + pdGen lam v
  have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo hu) (pdGen_pos_of_mem_Ioo hv)
  set c : ℝ := pdPseudoInv lam t
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht_pos hlt
  have hdu : pdGenDeriv lam u < 0 := pdGenDeriv_neg_of_mem_Ioo lam hu
  have hdc : pdGenDeriv lam c < 0 := pdGenDeriv_neg_of_mem_Ioo lam hc_mem
  have hc_lt_u : c < u := by
    have hlt_t : pdGen lam u < t := lt_add_of_pos_right _ (pdGen_pos_of_mem_Ioo hv)
    have hlt_zero : (pdGen lam u : EReal) < pdGenZero lam :=
      lt_trans (EReal.coe_lt_coe_iff.mpr hlt_t) hlt
    have hanti := strictAntiOn_pdPseudoInv lam
      ⟨(pdGen_pos_of_mem_Ioo hu).le, hlt_zero.le⟩ ⟨ht_pos.le, hlt.le⟩ hlt_t
    rwa [pdPseudoInv_pdGen ⟨hu.1, hu.2.le⟩] at hanti
  refine ⟨div_pos_of_neg_of_neg hdu hdc, ?_⟩
  rw [div_lt_one_of_neg hdc]
  exact strictMonoOn_pdGenDeriv_Ioi lam hc_mem.1 hu.1 hc_lt_u

/-- Unit-interval range bound `pdCondCdf lam u v ∈ [0, 1]` for all $\lambda, u, v \in \mathbb{R}$.
-/
theorem pdCondCdf_mem_Icc (lam u v : ℝ) : pdCondCdf lam u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pdCondCdf_def]
  split_ifs with hv0 hv1 hu0 hu1 hv_eq hgt heq hlam
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨not_lt.mp hv0, (not_le.mp hv1).le⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hu0, lt_of_not_ge hu1⟩
    exact ⟨sub_nonneg.mpr (Real.rpow_le_one hu.1.le hu.2.le hlam.le),
      by linarith [Real.rpow_pos_of_pos hu.1 lam]⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hu0, lt_of_not_ge hu1⟩
    have hv : v ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (not_lt.mp hv0) (Ne.symm hv_eq), lt_of_not_ge hv1⟩
    have hlt : (pdGen lam u + pdGen lam v : EReal) < pdGenZero lam :=
      lt_of_le_of_ne (not_lt.mp hgt) heq
    have hmem := pdCondCdf_interior_mem_Ioo hu hv hlt
    exact ⟨hmem.1.le, hmem.2.le⟩

/-- Monotonicity of `pdCondCdf lam u` in its second argument $v$ for all
$\lambda, u \in \mathbb{R}$. -/
theorem pdCondCdf_monotone_right (lam u : ℝ) : Monotone (pdCondCdf lam u) := by
  intro v₁ v₂ h12
  rcases lt_or_ge v₁ 0 with hv1 | hv1
  · rw [pdCondCdf_of_neg hv1]; exact (pdCondCdf_mem_Icc lam u v₂).1
  · rcases le_or_gt 1 v₂ with hv2 | hv2
    · rw [pdCondCdf_of_one_le hv2]; exact (pdCondCdf_mem_Icc lam u v₁).2
    · have hv1_lt : v₁ < 1 := h12.trans_lt hv2
      have hv2_nn : 0 ≤ v₂ := hv1.trans h12
      rcases le_or_gt u 0 with hu0 | hu0
      · rw [pdCondCdf_of_nonpos_left hu0 hv1 hv1_lt, pdCondCdf_of_nonpos_left hu0 hv2_nn hv2]
      · rcases le_or_gt 1 u with hu1 | hu1
        · rw [pdCondCdf_of_one_le_left hu1 hv1 hv1_lt, pdCondCdf_of_one_le_left hu1 hv2_nn hv2]
          exact h12
        · have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
          rcases eq_or_lt_of_le hv1 with rfl | hv1_pos
          · rw [pdCondCdf_of_zero_right hu0 hu1]; exact (pdCondCdf_mem_Icc lam u v₂).1
          · have hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv1_pos, hv1_lt⟩
            have hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv1_pos.trans_le h12, hv2⟩
            set t₁ : ℝ := pdGen lam u + pdGen lam v₁
            set t₂ : ℝ := pdGen lam u + pdGen lam v₂
            have ht₂_le : t₂ ≤ t₁ := by
              dsimp [t₁, t₂]
              linarith [(strictAntiOn_pdGen_Ioc lam).antitoneOn
                ⟨hv₁.1, hv₁.2.le⟩ ⟨hv₂.1, hv₂.2.le⟩ h12]
            have ht₂_pos : 0 < t₂ :=
              add_pos (pdGen_pos_of_mem_Ioo hu) (pdGen_pos_of_mem_Ioo hv₂)
            have ht₁_pos : 0 < t₁ := ht₂_pos.trans_le ht₂_le
            rcases lt_trichotomy (t₁ : EReal) (pdGenZero lam) with h1 | h1 | h1
            · have h2 : (t₂ : EReal) < pdGenZero lam :=
                lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht₂_le) h1
              rw [pdCondCdf_of_mem_Ioo_lt hu hv₁ h1, pdCondCdf_of_mem_Ioo_lt hu hv₂ h2]
              have hc₁ := pdPseudoInv_mem_Ioo ht₁_pos h1
              have hc₂ := pdPseudoInv_mem_Ioo ht₂_pos h2
              have hc_le : pdPseudoInv lam t₁ ≤ pdPseudoInv lam t₂ :=
                antitoneOn_pdPseudoInv lam ht₂_pos.le ht₁_pos.le ht₂_le
              have hd_le : pdGenDeriv lam (pdPseudoInv lam t₁) ≤
                  pdGenDeriv lam (pdPseudoInv lam t₂) :=
                (strictMonoOn_pdGenDeriv_Ioi lam).monotoneOn hc₁.1 hc₂.1 hc_le
              exact div_le_div_of_neg_left (pdGenDeriv_neg_of_mem_Ioo lam hu)
                (pdGenDeriv_neg_of_mem_Ioo lam hc₁) (pdGenDeriv_neg_of_mem_Ioo lam hc₂) hd_le
            · rcases lt_trichotomy (t₂ : EReal) (pdGenZero lam) with h2 | h2 | h2
              · rw [pdCondCdf_of_mem_Ioo_eq hu hv₁ h1, pdCondCdf_of_mem_Ioo_lt hu hv₂ h2]
                by_cases hlam : 0 < lam
                · rw [ite_eq_left hlam]
                  have hlt1 : (-1 : ℝ) < lam := by linarith
                  have hc₂ := pdPseudoInv_mem_Ioo ht₂_pos h2
                  rw [pdGenDeriv_of_ne hlam.ne' hlt1.ne', pdGenDeriv_of_ne hlam.ne' hlt1.ne']
                  have hden_pos : 0 < 1 - pdPseudoInv lam t₂ ^ lam :=
                    sub_pos.mpr (Real.rpow_lt_one hc₂.1.le hc₂.2 hlam)
                  have hden_ne : pdPseudoInv lam t₂ ^ lam - 1 ≠ 0 := by linarith
                  have hdiv_eq : ((u ^ lam - 1) / lam) / ((pdPseudoInv lam t₂ ^ lam - 1) / lam) =
                      (1 - u ^ lam) / (1 - pdPseudoInv lam t₂ ^ lam) := by
                    field_simp [hlam.ne', hden_pos.ne', hden_ne]
                    ring
                  rw [hdiv_eq]
                  have hden_le : 1 - pdPseudoInv lam t₂ ^ lam ≤ 1 :=
                    sub_le_self 1 (Real.rpow_pos_of_pos hc₂.1 lam).le
                  have hnum_nn : 0 ≤ 1 - u ^ lam :=
                    sub_nonneg.mpr (Real.rpow_le_one hu.1.le hu.2.le hlam.le)
                  exact (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right hnum_nn hden_le)
                · rw [ite_eq_right hlam]
                  exact (pdCondCdf_interior_mem_Ioo hu hv₂ h2).1.le
              · rw [pdCondCdf_of_mem_Ioo_eq hu hv₁ h1, pdCondCdf_of_mem_Ioo_eq hu hv₂ h2]
              · exfalso
                exact h2.not_ge (h1 ▸ EReal.coe_le_coe_iff.mpr ht₂_le)
            · rw [pdCondCdf_of_mem_Ioo_gt hu hv₁ h1]; exact (pdCondCdf_mem_Icc lam u v₂).1

private theorem tendsto_inv_pdGenDeriv_nhdsGT_zero_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    Tendsto (fun c ↦ (pdGenDeriv lam c)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt_neg1
  · have hfun : (fun c ↦ (pdGenDeriv (-1) c)⁻¹) = fun c ↦ (1 - c⁻¹)⁻¹ := by
      ext c; rw [pdGenDeriv_neg_one_param]
    rw [hfun]
    have hsub : Tendsto (fun c : ℝ ↦ 1 - c⁻¹) (𝓝[>] 0) atBot := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        tendsto_atBot_add_const_left _ (1 : ℝ)
          (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    exact tendsto_inv_atBot_zero.comp hsub
  · have h0 : lam ≠ 0 := by linarith
    have hfun : (fun c ↦ (pdGenDeriv lam c)⁻¹) = fun c ↦ lam / (c ^ lam - 1) := by
      ext c; rw [pdGenDeriv_of_ne h0 hlt_neg1.ne, inv_div]
    rw [hfun]
    have hsub : Tendsto (fun c : ℝ ↦ c ^ lam - 1) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by linarith)).atTop_add tendsto_const_nhds
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsub).const_mul lam

/-- Right-continuity of `pdCondCdf lam u` at every $v \in \mathbb{R}$. -/
theorem pdCondCdf_continuousWithinAt_right (lam u v : ℝ) :
    ContinuousWithinAt (pdCondCdf lam u) (Set.Ici v) v := by
  rcases lt_or_ge v 0 with hv0 | hv0
  · exact (continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds hv0)
      fun y hy ↦ (pdCondCdf_of_neg hy).symm)).continuousWithinAt
  · rcases le_or_gt 1 v with hv1 | hv1
    · exact continuousWithinAt_const.congr
        (fun y hy ↦ pdCondCdf_of_one_le (hv1.trans hy)) (pdCondCdf_of_one_le hv1)
    · rcases le_or_gt u 0 with hu0 | hu0
      · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
          pdCondCdf_of_nonpos_left hu0 hv0 hv1]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hv1] with y hy
        exact (pdCondCdf_of_nonpos_left hu0 (hv0.trans hy.1.le) hy.2).symm
      · rcases le_or_gt 1 u with hu1 | hu1
        · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
            pdCondCdf_of_one_le_left hu1 hv0 hv1]
          refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hv1] with y hy
          exact (pdCondCdf_of_one_le_left hu1 (hv0.trans hy.1.le) hy.2).symm
        · have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
          rcases eq_or_lt_of_le hv0 with rfl | hv_pos
          · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
              pdCondCdf_of_zero_right hu0 hu1]
            rcases lt_or_ge (-1) lam with hlam | hlam
            · have hpos : 0 < pdGen lam u := pdGen_pos_of_mem_Ioo hu
              have htend : Tendsto (fun y ↦ pdGen lam u + pdGen lam y) (𝓝[>] 0)
                  (𝓝 (pdGen lam u + 1 / (lam + 1))) :=
                (tendsto_pdGen_nhdsGT_zero_of_lt hlam).const_add (pdGen lam u)
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [htend.eventually (lt_mem_nhds (lt_add_of_pos_left _ hpos)),
                Ioo_mem_nhdsGT zero_lt_one] with y hy_gt hy_mem
              have hgt_e : pdGenZero lam < (pdGen lam u + pdGen lam y : EReal) := by
                rw [pdGenZero_of_lt hlam, coe_lt_coe_add]; exact hy_gt
              exact (pdCondCdf_of_mem_Ioo_gt hu hy_mem hgt_e).symm
            · have htop : Tendsto (fun y ↦ pdGen lam u + pdGen lam y) (𝓝[>] 0) atTop :=
                tendsto_const_nhds.add_atTop (tendsto_pdGen_nhdsGT_zero_of_le hlam)
              have hc_gt : Tendsto (fun y ↦ pdPseudoInv lam (pdGen lam u + pdGen lam y))
                  (𝓝[>] 0) (𝓝[>] 0) := by
                refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  ((tendsto_pdPseudoInv_atTop lam).comp htop) ?_
                filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
                have ht_pos : 0 < pdGen lam u + pdGen lam y :=
                  add_pos (pdGen_pos_of_mem_Ioo hu) (pdGen_pos_of_mem_Ioo hy)
                have hlt_e : (pdGen lam u + pdGen lam y : EReal) < pdGenZero lam := by
                  rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
                exact (pdPseudoInv_mem_Ioo ht_pos hlt_e).1
              have hlim_prod : Tendsto
                  (fun y ↦ pdGenDeriv lam u /
                    pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y)))
                  (𝓝[>] 0) (𝓝 0) := by
                simpa [div_eq_mul_inv] using
                  ((tendsto_inv_pdGenDeriv_nhdsGT_zero_of_le hlam).comp hc_gt).const_mul
                    (pdGenDeriv lam u)
              refine hlim_prod.congr' ?_
              filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
              have hlt_e : (pdGen lam u + pdGen lam y : EReal) < pdGenZero lam := by
                rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
              exact (pdCondCdf_of_mem_Ioo_lt hu hy hlt_e).symm
          · have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv_pos, hv1⟩
            set t₀ : ℝ := pdGen lam u + pdGen lam v
            have ht₀_pos : 0 < t₀ := add_pos (pdGen_pos_of_mem_Ioo hu) (pdGen_pos_of_mem_Ioo hv)
            rcases lt_trichotomy (t₀ : EReal) (pdGenZero lam) with hlt_e | heq_e | hgt_e
            · set c₀ : ℝ := pdPseudoInv lam t₀
              have hc₀_mem : c₀ ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht₀_pos hlt_e
              have hcont_t : ContinuousAt (fun y ↦ pdGen lam u + pdGen lam y) v :=
                (hasDerivAt_pdGen lam hv.1).continuousAt.const_add (pdGen lam u)
              have hcont_c : ContinuousAt (pdPseudoInv lam) t₀ :=
                (continuousOn_pdPseudoInv lam).continuousAt
                  (Filter.mem_of_superset (Ioi_mem_nhds ht₀_pos) Ioi_subset_Ici_self)
              have hcont_dc : ContinuousAt (pdGenDeriv lam) c₀ :=
                (hasDerivAt_pdGenDeriv lam hc₀_mem.1).continuousAt
              have hcont_q : ContinuousAt
                  (fun y ↦ pdGenDeriv lam u /
                    pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y))) v :=
                continuousAt_const.div
                  (ContinuousAt.comp (g := pdGenDeriv lam) hcont_dc
                    (ContinuousAt.comp (g := pdPseudoInv lam) hcont_c hcont_t))
                  (pdGenDeriv_neg_of_mem_Ioo lam hc₀_mem).ne
              have hev : (fun y ↦ pdGenDeriv lam u /
                    pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y))) =ᶠ[𝓝 v]
                  pdCondCdf lam u := by
                filter_upwards [eventually_pdGen_add_lt_pdGenZero lam u hv hlt_e] with y ⟨hy, hlt_y⟩
                exact (pdCondCdf_of_mem_Ioo_lt hu hy hlt_y).symm
              exact (hcont_q.congr hev).continuousWithinAt
            · have hlam : -1 < lam := by
                by_contra hle
                push Not at hle
                rw [pdGenZero_of_le hle] at heq_e
                exact EReal.coe_ne_top t₀ heq_e
              have hzero : pdGen lam u + pdGen lam v = 1 / (lam + 1) := by
                rw [pdGenZero_of_lt hlam, EReal.coe_eq_coe_iff] at heq_e; exact heq_e
              rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
                pdCondCdf_of_mem_Ioo_eq hu hv heq_e]
              have hmul_lim := ((tendsto_inv_pdGenDeriv_nhdsGT_zero hlam).comp
                (tendsto_pdPseudoInv_add_nhdsGT hlam hu hv hzero)).const_mul (pdGenDeriv lam u)
              have hlim_eq : pdGenDeriv lam u * (if 0 < lam then -lam else 0) =
                  if 0 < lam then 1 - u ^ lam else 0 := by
                by_cases hpos : 0 < lam
                · simp only [hpos, ↓reduceIte, pdGenDeriv_of_ne hpos.ne' hlam.ne']
                  field_simp [hpos.ne']; ring
                · simp [hpos]
              rw [hlim_eq] at hmul_lim
              refine hmul_lim.congr' ?_
              filter_upwards [Ioo_mem_nhdsGT hv.2] with y hy
              have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv.1.trans hy.1, hy.2⟩
              have hanti : pdGen lam y < pdGen lam v :=
                strictAntiOn_pdGen_Ioc lam ⟨hv.1, hv.2.le⟩ ⟨hy_mem.1, hy.2.le⟩ hy.1
              have hlt_y : (pdGen lam u + pdGen lam y : EReal) < pdGenZero lam := by
                rw [pdGenZero_of_lt hlam, coe_add_lt_coe]; linarith
              simp only [Function.comp_apply, div_eq_mul_inv,
                pdCondCdf_of_mem_Ioo_lt hu hy_mem hlt_y]
            · have hlam : -1 < lam := by
                by_contra hle
                push Not at hle
                rw [pdGenZero_of_le hle] at hgt_e
                exact not_top_lt hgt_e
              rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff] at hgt_e
              have hcont_t : ContinuousAt (fun y ↦ pdGen lam u + pdGen lam y) v :=
                (hasDerivAt_pdGen lam hv.1).continuousAt.const_add (pdGen lam u)
              have hev : ∀ᶠ y in 𝓝 v,
                  y ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 / (lam + 1) < pdGen lam u + pdGen lam y :=
                Filter.inter_mem (Ioo_mem_nhds hv.1 hv.2) (hcont_t.tendsto (lt_mem_nhds hgt_e))
              have hev0 : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 v] pdCondCdf lam u := by
                filter_upwards [hev] with y ⟨hy, hy_gt⟩
                have hgt_y : pdGenZero lam < (pdGen lam u + pdGen lam y : EReal) := by
                  rw [pdGenZero_of_lt hlam, coe_lt_coe_add]; exact hy_gt
                exact (pdCondCdf_of_mem_Ioo_gt hu hy hgt_y).symm
              exact (continuousAt_const.congr hev0).continuousWithinAt

/-- Every slice `pdCondCdf lam u` is a unit-interval CDF (`IsUnitCdf`). -/
theorem isUnitCdf_pdCondCdf (lam u : ℝ) : IsUnitCdf (pdCondCdf lam u) := by
  rw [isUnitCdf_iff]
  exact ⟨pdCondCdf_monotone_right lam u, pdCondCdf_continuousWithinAt_right lam u,
    fun _ hv ↦ pdCondCdf_of_neg hv, fun _ hv ↦ pdCondCdf_of_one_le hv⟩

private theorem measurable_pdGen (lam : ℝ) : Measurable (pdGen lam) := by
  by_cases h0 : lam = 0
  · subst h0
    rw [show pdGen 0 = fun x : ℝ ↦ 1 - x + x * Real.log x from funext pdGen_zero_param]
    exact (measurable_const.sub measurable_id).add (measurable_id.mul Real.measurable_log)
  · by_cases h1 : lam = -1
    · subst h1
      rw [show pdGen (-1) = fun x : ℝ ↦ x - 1 - Real.log x from funext pdGen_neg_one_param]
      exact (measurable_id.sub measurable_const).sub Real.measurable_log
    · rw [show pdGen lam = fun x : ℝ ↦ (x ^ (lam + 1) - x + lam * (1 - x)) / (lam * (lam + 1))
        from funext (pdGen_of_ne h0 h1)]
      exact (((measurable_id.pow_const (lam + 1)).sub measurable_id).add
        (measurable_const.mul (measurable_const.sub measurable_id))).div_const _

private theorem measurable_pdGenDeriv (lam : ℝ) : Measurable (pdGenDeriv lam) := by
  by_cases h0 : lam = 0
  · subst h0
    rw [show pdGenDeriv 0 = Real.log from funext pdGenDeriv_zero_param]
    exact Real.measurable_log
  · by_cases h1 : lam = -1
    · subst h1
      rw [show pdGenDeriv (-1) = fun x : ℝ ↦ 1 - x⁻¹ from funext pdGenDeriv_neg_one_param]
      exact measurable_const.sub measurable_id.inv
    · rw [show pdGenDeriv lam = fun x : ℝ ↦ (x ^ lam - 1) / lam from
        funext (pdGenDeriv_of_ne h0 h1)]
      exact ((measurable_id.pow_const lam).sub measurable_const).div_const lam

private theorem pdPseudoInv_of_neg {lam t : ℝ} (ht : t < 0) : pdPseudoInv lam t = 0 := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdPseudoInv_def, ite_eq_left hlam, archimedeanPseudoInv_def]
    have hemp : {u ∈ Set.Icc (0 : ℝ) 1 | pdGen lam u ≤ t} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u ⟨hu, hut⟩ ↦ ?_
      have hanti := (strictAntiOn_pdGen_Icc hlam).antitoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2
      rw [pdGen_one] at hanti; linarith
    rw [hemp, Real.sInf_empty]
  · rw [pdPseudoInv_def, ite_eq_right (not_lt.mpr hlam)]
    have hemp : {u ∈ Set.Ioc (0 : ℝ) 1 | pdGen lam u ≤ t} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u ⟨hu, hut⟩ ↦ ?_
      have hnn := pdGen_nonneg lam hu.1; linarith
    rw [hemp, Real.sInf_empty]

private theorem measurable_pdPseudoInv (lam : ℝ) : Measurable (pdPseudoInv lam) := by
  let g : ℝ → ℝ := fun t ↦ pdPseudoInv lam (max t 0)
  have hg_anti : Antitone g := fun t₁ t₂ h12 ↦
    antitoneOn_pdPseudoInv lam (le_max_right t₁ 0) (le_max_right t₂ 0) (max_le_max h12 le_rfl)
  have heq : pdPseudoInv lam = fun t ↦ if 0 ≤ t then g t else 0 := by
    ext t
    split_ifs with ht
    · simp [g, max_eq_left ht]
    · exact pdPseudoInv_of_neg (lt_of_not_ge ht)
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    hg_anti.measurable measurable_const

/-- Borel measurability of `u ↦ pdCondCdf lam u v` for all $\lambda, v \in \mathbb{R}$. -/
theorem measurable_pdCondCdf_left (lam v : ℝ) : Measurable (fun u ↦ pdCondCdf lam u v) := by
  by_cases hv0 : v < 0
  · simp [pdCondCdf_of_neg hv0]
  · by_cases hv1 : 1 ≤ v
    · simp [pdCondCdf_of_one_le hv1]
    · by_cases hv_eq : v = 0
      · subst hv_eq
        have heq : (fun u ↦ pdCondCdf lam u 0) = fun u ↦ if u ≤ 0 then 1 else 0 := by
          ext u
          by_cases hu0 : u ≤ 0
          · simp [pdCondCdf_of_nonpos_left hu0 le_rfl zero_lt_one, hu0]
          · by_cases hu1 : 1 ≤ u
            · simp [pdCondCdf_of_one_le_left hu1 le_rfl zero_lt_one, hu0]
            · simp [pdCondCdf_of_zero_right (lt_of_not_ge hu0) (lt_of_not_ge hu1), hu0]
        rw [heq]
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
      · have ht_meas : Measurable (fun u ↦ pdGen lam u + pdGen lam v) :=
          (measurable_pdGen lam).add measurable_const
        have hratio_meas : Measurable (fun u ↦ pdGenDeriv lam u /
            pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v))) :=
          (measurable_pdGenDeriv lam).div ((measurable_pdGenDeriv lam).comp
            ((measurable_pdPseudoInv lam).comp ht_meas))
        have hzero_meas : Measurable (fun u : ℝ ↦ if 0 < lam then 1 - u ^ lam else 0) := by
          split_ifs
          · exact measurable_const.sub (measurable_id.pow_const lam)
          · exact measurable_const
        rcases lt_or_ge (-1) lam with hlam | hlam
        · have heq : (fun u ↦ pdCondCdf lam u v) = fun u ↦
              if u ≤ 0 then 1
              else if 1 ≤ u then v
              else if 1 / (lam + 1) < pdGen lam u + pdGen lam v then 0
              else if pdGen lam u + pdGen lam v = 1 / (lam + 1) then
                (if 0 < lam then 1 - u ^ lam else 0)
              else pdGenDeriv lam u /
                pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v)) := by
            ext u
            simp only [pdCondCdf_def, hv0, ↓reduceIte, hv1, hv_eq, pdGenZero_of_lt hlam,
              gt_iff_lt, coe_lt_coe_add, coe_add_eq_coe]
          rw [heq]
          exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
            (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
              (Measurable.ite (measurableSet_lt measurable_const ht_meas) measurable_const
                (Measurable.ite (measurableSet_eq_fun ht_meas measurable_const)
                  hzero_meas hratio_meas)))
        · have heq : (fun u ↦ pdCondCdf lam u v) = fun u ↦
              if u ≤ 0 then 1
              else if 1 ≤ u then v
              else pdGenDeriv lam u /
                pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v)) := by
            ext u
            have hnot_gt : ¬ ((pdGen lam u + pdGen lam v : EReal) > pdGenZero lam) := by
              rw [pdGenZero_of_le hlam]; exact not_top_lt
            have hnot_eq : (pdGen lam u + pdGen lam v : EReal) ≠ pdGenZero lam := by
              rw [pdGenZero_of_le hlam]; exact EReal.coe_ne_top _
            simp only [pdCondCdf_def, hv0, ↓reduceIte, hv1, hv_eq, hnot_gt, hnot_eq]
          rw [heq]
          exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
            (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
              hratio_meas)

private theorem hasDerivAt_pdCopula_cdf_left_of_ne (lam : ℝ) {x v : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hne : (pdGen lam x + pdGen lam v : EReal) ≠ pdGenZero lam) :
    HasDerivAt (fun y ↦ (pdCopula lam).cdf y v) (pdCondCdf lam x v) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [pdCondCdf_of_mem_Ioo_lt hx hv hlt]
    exact hasDerivAt_pdCopula_cdf_left lam hx hv hlt
  · rw [pdCondCdf_of_mem_Ioo_gt hx hv hgt]
    have hlam : -1 < lam := by
      by_contra hle
      push Not at hle
      rw [pdGenZero_of_le hle] at hgt
      exact not_top_lt hgt
    rw [pdGenZero_of_lt hlam, coe_lt_coe_add] at hgt
    have hcont : ContinuousAt (fun y ↦ pdGen lam y + pdGen lam v) x :=
      (hasDerivAt_pdGen lam hx.1).continuousAt.add_const (pdGen lam v)
    have hev : ∀ᶠ y in 𝓝 x, y ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 / (lam + 1) < pdGen lam y + pdGen lam v :=
      Filter.inter_mem (Ioo_mem_nhds hx.1 hx.2) (hcont.tendsto (lt_mem_nhds hgt))
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y ⟨hy, hy_gt⟩
    rw [pdCopula_cdf_eq_pdPseudoInv hy hv]
    exact pdPseudoInv_eq_zero_of_ge hlam hy_gt.le

private theorem intervalIntegrable_pdCondCdf (lam : ℝ) {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    IntervalIntegrable (fun x ↦ pdCondCdf lam x v) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (measurable_pdCondCdf_left lam v).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  have hmem := pdCondCdf_mem_Icc lam x v
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Verification that `pdCondCdf lam` is a regular conditional CDF kernel (`IsCopulaKernel`) for
`pdCopula lam` for every $\lambda \in \mathbb{R}$. -/
theorem isCopulaKernel_pdCondCdf (lam : ℝ) : IsCopulaKernel (pdCopula lam) (pdCondCdf lam) := by
  rw [isCopulaKernel_iff]
  refine ⟨fun u _ ↦ isUnitCdf_pdCondCdf lam u, measurable_pdCondCdf_left lam, fun u hu v hv ↦ ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [(pdCopula lam).cdf_of_nonpos_left le_rfl]
  · rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · rw [(pdCopula lam).cdf_of_nonpos_right u le_rfl, intervalIntegral.integral_of_le hu.1]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rcases eq_or_lt_of_le (hx.2.trans hu.2) with hx1_eq | hx1
      · exact pdCondCdf_of_one_le_left hx1_eq.ge le_rfl zero_lt_one
      · exact pdCondCdf_of_zero_right hx.1 hx1
    · rcases eq_or_lt_of_le hv.2 with rfl | hv1
      · rw [(pdCopula lam).cdf_of_one_le_right u le_rfl, Set.projIcc_of_mem zero_le_one hu]
        have hone : EqOn (fun x ↦ pdCondCdf lam x 1) (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 u) :=
          fun x _ ↦ pdCondCdf_of_one_le le_rfl
        rw [intervalIntegral.integral_congr hone]
        simp
      · have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv_pos, hv1⟩
        set F : ℝ → ℝ := fun x ↦ (pdCopula lam).cdf x v
        have hF_cont : Continuous F :=
          (pdCopula lam).continuous_uncurry_cdf.comp (continuous_id.prodMk continuous_const)
        have hF_zero : F 0 = 0 := (pdCopula lam).cdf_of_nonpos_left le_rfl v
        by_cases hex : ∃ c ∈ Set.Ioo (0 : ℝ) u,
            (pdGen lam c + pdGen lam v : EReal) = pdGenZero lam
        · obtain ⟨c, hc_mem, hc_eq⟩ := hex
          have hne_of_ne : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ c →
              (pdGen lam x + pdGen lam v : EReal) ≠ pdGenZero lam := by
            intro x hx hxc heq
            have hinj : pdGen lam x = pdGen lam c := by
              have hcoe : ((pdGen lam x + pdGen lam v : ℝ) : EReal) =
                  ((pdGen lam c + pdGen lam v : ℝ) : EReal) := heq.trans hc_eq.symm
              rw [EReal.coe_eq_coe_iff] at hcoe
              linarith
            exact hxc ((strictAntiOn_pdGen_Ioc lam).injOn
              ⟨hx.1, hx.2.le⟩ ⟨hc_mem.1, hc_mem.2.le.trans hu.2⟩ hinj)
          have h1 : (∫ x in (0 : ℝ)..c, pdCondCdf lam x v) = F c - F 0 := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc_mem.1.le
              hF_cont.continuousOn (fun x hx ↦ ?_)
              (intervalIntegrable_pdCondCdf lam hc_mem.1.le v)
            have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨hx.1, hx.2.trans (hc_mem.2.trans_le hu.2)⟩
            exact hasDerivAt_pdCopula_cdf_left_of_ne lam hx_mem hv_mem
              (hne_of_ne x hx_mem hx.2.ne)
          have h2 : (∫ x in c..u, pdCondCdf lam x v) = F u - F c := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc_mem.2.le
              hF_cont.continuousOn (fun x hx ↦ ?_)
              (intervalIntegrable_pdCondCdf lam hc_mem.2.le v)
            have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨hc_mem.1.trans hx.1, hx.2.trans_le hu.2⟩
            exact hasDerivAt_pdCopula_cdf_left_of_ne lam hx_mem hv_mem
              (hne_of_ne x hx_mem hx.1.ne')
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_pdCondCdf lam hc_mem.1.le v)
            (intervalIntegrable_pdCondCdf lam hc_mem.2.le v)
          rw [h1, h2] at hadd
          linarith [hF_zero]
        · push Not at hex
          have hint : (∫ x in (0 : ℝ)..u, pdCondCdf lam x v) = F u - F 0 := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
              hF_cont.continuousOn (fun x hx ↦ ?_)
              (intervalIntegrable_pdCondCdf lam hu.1 v)
            exact hasDerivAt_pdCopula_cdf_left_of_ne lam ⟨hx.1, hx.2.trans_le hu.2⟩ hv_mem
              (hex x hx)
          linarith [hF_zero]

/-! ### 2. Bivariate Simulation Algorithm S1 and Copula Measure Pushforward -/

/-- Bivariate conditional-distribution simulation map sending $(u_1, t) \in (0, 1)^2$ to the
conditional quantile $u_2 = C_\lambda^{-1}(t \mid u_1)$ of `pdCopula lam`. -/
def simBivariatePD (lam u₁ t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if 1 ≤ t then 1
  else if u₁ ≤ 0 ∨ 1 ≤ u₁ then t
  else if lam = 0 then pdPseudoInv 0 (pdGen 0 (u₁ ^ (1 / t)) - pdGen 0 u₁)
  else if 1 + t⁻¹ * (u₁ ^ lam - 1) < 0 then pdPseudoInv lam (1 / (lam + 1) - pdGen lam u₁)
  else pdPseudoInv lam (pdGen lam ((1 + t⁻¹ * (u₁ ^ lam - 1)) ^ (1 / lam)) - pdGen lam u₁)

/-- Definitional unfolding of `simBivariatePD`. -/
theorem simBivariatePD_def (lam u₁ t : ℝ) :
    simBivariatePD lam u₁ t =
      if t ≤ 0 then 0
      else if 1 ≤ t then 1
      else if u₁ ≤ 0 ∨ 1 ≤ u₁ then t
      else if lam = 0 then pdPseudoInv 0 (pdGen 0 (u₁ ^ (1 / t)) - pdGen 0 u₁)
      else if 1 + t⁻¹ * (u₁ ^ lam - 1) < 0 then pdPseudoInv lam (1 / (lam + 1) - pdGen lam u₁)
      else pdPseudoInv lam (pdGen lam ((1 + t⁻¹ * (u₁ ^ lam - 1)) ^ (1 / lam)) - pdGen lam u₁) :=
  (rfl)

private theorem unitQuantile_eq_of_le_of_lt {F : ℝ → ℝ} (hF : IsUnitCdf F)
    {t v : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hle : t ≤ F v) (hlt : ∀ y : ℝ, y < v → F y < t) :
    v = unitQuantile F t := by
  refine le_antisymm ?_ ((unitQuantile_le_iff_of_real hF ht0 ht1 v).mpr hle)
  by_contra hlt_q
  push Not at hlt_q
  exact (hlt _ hlt_q).not_ge (le_apply_unitQuantile hF ht1)

private theorem eq_unitQuantile_zeroCurve {lam u₁ t : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : 0 < lam) (ht_le : t ≤ 1 - u₁ ^ lam) :
    pdPseudoInv lam (1 / (lam + 1) - pdGen lam u₁) = unitQuantile (pdCondCdf lam u₁) t := by
  have hcdf : IsUnitCdf (pdCondCdf lam u₁) := isUnitCdf_pdCondCdf lam u₁
  have hlt1 : (-1 : ℝ) < lam := by linarith
  have hu₁_gen : 0 < pdGen lam u₁ := pdGen_pos_of_mem_Ioo hu₁
  set s : ℝ := 1 / (lam + 1) - pdGen lam u₁
  have hs_pos : 0 < s := by
    have hanti := strictAntiOn_pdGen_Icc hlt1 ⟨le_rfl, zero_le_one⟩ ⟨hu₁.1.le, hu₁.2.le⟩ hu₁.1
    rw [pdGen_zero_eq hlt1] at hanti
    linarith
  have hs_lt : (s : EReal) < pdGenZero lam := by
    rw [pdGenZero_of_lt hlt1, EReal.coe_lt_coe_iff]
    linarith
  set v : ℝ := pdPseudoInv lam s
  have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo hs_pos hs_lt
  have hv_gen : pdGen lam u₁ + pdGen lam v = 1 / (lam + 1) := by
    dsimp [v]; rw [pdGen_pdPseudoInv hs_pos.le hs_lt]; ring
  have heq_e : (pdGen lam u₁ + pdGen lam v : EReal) = pdGenZero lam := by
    rw [pdGenZero_of_lt hlt1, coe_add_eq_coe]; exact hv_gen
  have hcond_v : pdCondCdf lam u₁ v = 1 - u₁ ^ lam := by
    rw [pdCondCdf_of_mem_Ioo_eq hu₁ hv_mem heq_e, ite_eq_left hlam]
  refine unitQuantile_eq_of_le_of_lt hcdf ht.1 ht.2.le (hcond_v ▸ ht_le) fun y hy ↦ ?_
  rcases le_or_gt y 0 with hy0 | hy0
  · rcases lt_or_eq_of_le hy0 with hy_neg | rfl
    · rw [pdCondCdf_of_neg hy_neg]; exact ht.1
    · rw [pdCondCdf_of_zero_right hu₁.1 hu₁.2]; exact ht.1
  · have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy0, hy.trans hv_mem.2⟩
    have hanti : pdGen lam v < pdGen lam y :=
      strictAntiOn_pdGen_Ioc lam ⟨hy_mem.1, hy_mem.2.le⟩ ⟨hv_mem.1, hv_mem.2.le⟩ hy
    have hgt_e : pdGenZero lam < (pdGen lam u₁ + pdGen lam y : EReal) := by
      rw [pdGenZero_of_lt hlt1, coe_lt_coe_add]; linarith
    rw [pdCondCdf_of_mem_Ioo_gt hu₁ hy_mem hgt_e]
    exact ht.1

private theorem eq_unitQuantile_interior {lam u₁ t w v : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hw_lt : (pdGen lam w : EReal) < pdGenZero lam)
    (hv_gen : pdGen lam u₁ + pdGen lam v = pdGen lam w)
    (hcond_v : pdCondCdf lam u₁ v = t)
    (hzero_lt : 0 < lam → 1 - u₁ ^ lam < t) :
    v = unitQuantile (pdCondCdf lam u₁) t := by
  have hcdf : IsUnitCdf (pdCondCdf lam u₁) := isUnitCdf_pdCondCdf lam u₁
  have hlt_v : (pdGen lam u₁ + pdGen lam v : EReal) < pdGenZero lam := by
    rw [← EReal.coe_add, hv_gen]; exact hw_lt
  have hcond_v' : pdGenDeriv lam u₁ / pdGenDeriv lam w = t := by
    have h2 : pdCondCdf lam u₁ v = pdGenDeriv lam u₁ / pdGenDeriv lam w := by
      rw [pdCondCdf_of_mem_Ioo_lt hu₁ hv hlt_v, hv_gen, pdPseudoInv_pdGen ⟨hw.1, hw.2.le⟩]
    exact h2.symm.trans hcond_v
  refine unitQuantile_eq_of_le_of_lt hcdf ht.1 ht.2.le hcond_v.ge fun y hy ↦ ?_
  rcases le_or_gt y 0 with hy0 | hy0
  · rcases lt_or_eq_of_le hy0 with hy_neg | rfl
    · rw [pdCondCdf_of_neg hy_neg]; exact ht.1
    · rw [pdCondCdf_of_zero_right hu₁.1 hu₁.2]; exact ht.1
  · have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy0, hy.trans hv.2⟩
    have hanti_y : pdGen lam v < pdGen lam y :=
      strictAntiOn_pdGen_Ioc lam ⟨hy_mem.1, hy_mem.2.le⟩ ⟨hv.1, hv.2.le⟩ hy
    set ty : ℝ := pdGen lam u₁ + pdGen lam y
    have hty_gt : pdGen lam w < ty := by linarith
    rcases lt_trichotomy (ty : EReal) (pdGenZero lam) with hty_lt | hty_eq | hty_gt_e
    · have hty_pos : 0 < ty := (pdGen_pos_of_mem_Ioo hw).trans hty_gt
      set cy : ℝ := pdPseudoInv lam ty
      have hcy_mem : cy ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo hty_pos hty_lt
      have hcy_lt : cy < w := by
        have hanti := strictAntiOn_pdPseudoInv lam
          ⟨(pdGen_pos_of_mem_Ioo hw).le, hw_lt.le⟩ ⟨hty_pos.le, hty_lt.le⟩ hty_gt
        rwa [pdPseudoInv_pdGen ⟨hw.1, hw.2.le⟩] at hanti
      rw [pdCondCdf_of_mem_Ioo_lt hu₁ hy_mem hty_lt, ← hcond_v']
      exact div_lt_div_of_neg_left (pdGenDeriv_neg_of_mem_Ioo lam hu₁)
        (pdGenDeriv_neg_of_mem_Ioo lam hcy_mem) (pdGenDeriv_neg_of_mem_Ioo lam hw)
        (strictMonoOn_pdGenDeriv_Ioi lam hcy_mem.1 hw.1 hcy_lt)
    · rw [pdCondCdf_of_mem_Ioo_eq hu₁ hy_mem hty_eq]
      split_ifs with hlam_pos
      · exact hzero_lt hlam_pos
      · exact ht.1
    · rw [pdCondCdf_of_mem_Ioo_gt hu₁ hy_mem hty_gt_e]; exact ht.1

/-- For all $\lambda \in \mathbb{R}$ and $u_1, t \in (0, 1)$, `simBivariatePD lam u₁ t` equals the
conditional quantile `unitQuantile (pdCondCdf lam u₁) t`. -/
theorem simBivariatePD_eq_unitQuantile (lam : ℝ) {u₁ t : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    simBivariatePD lam u₁ t = unitQuantile (pdCondCdf lam u₁) t := by
  have hsimp : simBivariatePD lam u₁ t =
      if lam = 0 then pdPseudoInv 0 (pdGen 0 (u₁ ^ (1 / t)) - pdGen 0 u₁)
      else if 1 + t⁻¹ * (u₁ ^ lam - 1) < 0 then pdPseudoInv lam (1 / (lam + 1) - pdGen lam u₁)
      else pdPseudoInv lam (pdGen lam ((1 + t⁻¹ * (u₁ ^ lam - 1)) ^ (1 / lam)) - pdGen lam u₁) := by
    simp [simBivariatePD_def, not_le.mpr ht.1, not_le.mpr ht.2, not_le.mpr hu₁.1,
      not_le.mpr hu₁.2]
  rw [hsimp]
  by_cases h0 : lam = 0
  · subst h0
    rw [ite_eq_left rfl]
    have hlt0 : (-1 : ℝ) < 0 := by norm_num
    set w : ℝ := u₁ ^ (1 / t)
    have h1t : 1 < 1 / t := one_lt_one_div ht.1 ht.2
    have hw_lt : w < u₁ := by
      simpa [w] using Real.rpow_lt_rpow_of_exponent_gt hu₁.1 hu₁.2 h1t
    have hw_mem : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos hu₁.1 _, hw_lt.trans hu₁.2⟩
    set s : ℝ := pdGen 0 w - pdGen 0 u₁
    have hs_pos : 0 < s := sub_pos.mpr
      (strictAntiOn_pdGen_Ioc 0 ⟨hw_mem.1, hw_mem.2.le⟩ ⟨hu₁.1, hu₁.2.le⟩ hw_lt)
    have hw_lt_e : (pdGen 0 w : EReal) < pdGenZero 0 := by
      rw [pdGenZero_of_lt hlt0, EReal.coe_lt_coe_iff, ← pdGen_zero_eq hlt0]
      exact strictAntiOn_pdGen_Icc hlt0 ⟨le_rfl, zero_le_one⟩ ⟨hw_mem.1.le, hw_mem.2.le⟩ hw_mem.1
    have hs_lt : (s : EReal) < pdGenZero 0 := by
      have hw_lt_real : pdGen 0 w < 1 := by
        have h' := hw_lt_e
        rw [pdGenZero_of_lt hlt0, EReal.coe_lt_coe_iff] at h'
        simpa using h'
      rw [pdGenZero_of_lt hlt0, EReal.coe_lt_coe_iff]
      have hs1 : s < 1 := by linarith [pdGen_pos_of_mem_Ioo (lam := 0) hu₁]
      simpa using hs1
    set v : ℝ := pdPseudoInv 0 s
    have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo hs_pos hs_lt
    have hv_gen : pdGen 0 u₁ + pdGen 0 v = pdGen 0 w := by
      dsimp [v]; rw [pdGen_pdPseudoInv hs_pos.le hs_lt]; ring
    have hlt_v : (pdGen 0 u₁ + pdGen 0 v : EReal) < pdGenZero 0 := by
      rw [← EReal.coe_add, hv_gen]; exact hw_lt_e
    have hlog_u₁ : Real.log u₁ < 0 := Real.log_neg hu₁.1 hu₁.2
    have hcond_v : pdCondCdf 0 u₁ v = t := by
      rw [pdCondCdf_of_mem_Ioo_lt hu₁ hv_mem hlt_v, hv_gen,
        pdPseudoInv_pdGen ⟨hw_mem.1, hw_mem.2.le⟩, pdGenDeriv_zero_param, pdGenDeriv_zero_param,
        Real.log_rpow hu₁.1]
      field_simp [hlog_u₁.ne, ht.1.ne']
    exact eq_unitQuantile_interior hu₁ ht hw_mem hv_mem hw_lt_e hv_gen hcond_v
      fun h ↦ absurd h (by norm_num)
  · rw [ite_eq_right h0]
    set A : ℝ := 1 + t⁻¹ * (u₁ ^ lam - 1)
    have hA_nonpos : A ≤ 0 → 0 < lam ∧ t ≤ 1 - u₁ ^ lam := by
      intro hle
      have hlam_pos : 0 < lam := by
        by_contra hle_lam
        have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hle_lam) h0
        have hpow : 1 < u₁ ^ lam := by
          have hinv : 1 < u₁⁻¹ := by simpa only [one_div] using one_lt_one_div hu₁.1 hu₁.2
          have hp : 1 < (u₁⁻¹) ^ (-lam) := Real.one_lt_rpow hinv (neg_pos.mpr hneg)
          rwa [Real.inv_rpow hu₁.1.le, ← Real.rpow_neg hu₁.1.le, neg_neg] at hp
        have hmul : 0 < t⁻¹ * (u₁ ^ lam - 1) := mul_pos (inv_pos.mpr ht.1) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle ht.1.le
      have heq : t * A = t + (u₁ ^ lam - 1) := by dsimp [A]; field_simp [ht.1.ne']
      exact ⟨hlam_pos, by linarith⟩
    by_cases hA_neg : A < 0
    · rw [ite_eq_left hA_neg]
      obtain ⟨hlam_pos, ht_le⟩ := hA_nonpos hA_neg.le
      exact eq_unitQuantile_zeroCurve hu₁ ht hlam_pos ht_le
    · rw [ite_eq_right hA_neg]
      rcases eq_or_lt_of_le (not_lt.mp hA_neg) with hA0 | hA_pos
      · obtain ⟨hlam_pos, ht_le⟩ := hA_nonpos hA0.symm.le
        have hlt1 : (-1 : ℝ) < lam := by linarith
        rw [← hA0, Real.zero_rpow (one_div_ne_zero hlam_pos.ne'), pdGen_zero_eq hlt1]
        exact eq_unitQuantile_zeroCurve hu₁ ht hlam_pos ht_le
      · set w : ℝ := A ^ (1 / lam)
        have hw_pow : w ^ lam = A := by
          dsimp [w]
          rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel h0, Real.rpow_one]
        have hw_lt : w < u₁ := by
          have ht_inv : 1 < t⁻¹ := by simpa only [one_div] using one_lt_one_div ht.1 ht.2
          rcases lt_or_gt_of_ne h0 with hneg | hpos
          · have hpow_gt : 1 < u₁ ^ lam := by
              have hinv : 1 < u₁⁻¹ := by simpa only [one_div] using one_lt_one_div hu₁.1 hu₁.2
              have hp : 1 < (u₁⁻¹) ^ (-lam) := Real.one_lt_rpow hinv (neg_pos.mpr hneg)
              rwa [Real.inv_rpow hu₁.1.le, ← Real.rpow_neg hu₁.1.le, neg_neg] at hp
            have hA_gt : u₁ ^ lam < A := by
              have hmul : 1 * (u₁ ^ lam - 1) < t⁻¹ * (u₁ ^ lam - 1) :=
                mul_lt_mul_of_pos_right ht_inv (by linarith)
              dsimp [A]; linarith
            have hinv_lt : A⁻¹ < (u₁ ^ lam)⁻¹ :=
              inv_strictAnti₀ (Real.rpow_pos_of_pos hu₁.1 lam) hA_gt
            have hp : (A⁻¹) ^ (-1 / lam) < ((u₁ ^ lam)⁻¹) ^ (-1 / lam) :=
              Real.rpow_lt_rpow (inv_pos.mpr hA_pos).le hinv_lt
                (by rw [neg_div, neg_pos]; exact one_div_neg.mpr hneg)
            have hrew1 : (A⁻¹) ^ (-1 / lam) = w := by
              dsimp [w]; rw [Real.inv_rpow hA_pos.le, ← Real.rpow_neg hA_pos.le]; ring_nf
            have hrew2 : ((u₁ ^ lam)⁻¹) ^ (-1 / lam) = u₁ := by
              have hu_pow_pos : 0 < u₁ ^ lam := Real.rpow_pos_of_pos hu₁.1 lam
              rw [Real.inv_rpow hu_pow_pos.le, ← Real.rpow_neg hu_pow_pos.le,
                ← Real.rpow_mul hu₁.1.le]
              have hexp : lam * -(-1 / lam) = 1 := by field_simp [h0]
              rw [hexp, Real.rpow_one]
            rwa [hrew1, hrew2] at hp
          · have hpow_lt : u₁ ^ lam < 1 := Real.rpow_lt_one hu₁.1.le hu₁.2 hpos
            have hA_lt : A < u₁ ^ lam := by
              have hmul : t⁻¹ * (u₁ ^ lam - 1) < 1 * (u₁ ^ lam - 1) :=
                mul_lt_mul_of_neg_right ht_inv (by linarith)
              dsimp [A]; linarith
            have hp : A ^ (1 / lam) < (u₁ ^ lam) ^ (1 / lam) :=
              Real.rpow_lt_rpow hA_pos.le hA_lt (one_div_pos.mpr hpos)
            have hrew2 : (u₁ ^ lam) ^ (1 / lam) = u₁ := by
              rw [← Real.rpow_mul hu₁.1.le, mul_one_div_cancel h0, Real.rpow_one]
            rwa [hrew2] at hp
        have hw_mem : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos hA_pos _, hw_lt.trans hu₁.2⟩
        set s : ℝ := pdGen lam w - pdGen lam u₁
        have hs_pos : 0 < s := sub_pos.mpr
          (strictAntiOn_pdGen_Ioc lam ⟨hw_mem.1, hw_mem.2.le⟩ ⟨hu₁.1, hu₁.2.le⟩ hw_lt)
        have hw_lt_e : (pdGen lam w : EReal) < pdGenZero lam := by
          rcases lt_or_ge (-1) lam with hlam | hlam
          · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff, ← pdGen_zero_eq hlam]
            exact strictAntiOn_pdGen_Icc hlam ⟨le_rfl, zero_le_one⟩ ⟨hw_mem.1.le, hw_mem.2.le⟩
              hw_mem.1
          · rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
        have hs_lt : (s : EReal) < pdGenZero lam := by
          rcases lt_or_ge (-1) lam with hlam | hlam
          · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff] at hw_lt_e ⊢
            linarith [pdGen_pos_of_mem_Ioo (lam := lam) hu₁]
          · rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
        set v : ℝ := pdPseudoInv lam s
        have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo hs_pos hs_lt
        have hv_gen : pdGen lam u₁ + pdGen lam v = pdGen lam w := by
          dsimp [v]; rw [pdGen_pdPseudoInv hs_pos.le hs_lt]; ring
        have hlt_v : (pdGen lam u₁ + pdGen lam v : EReal) < pdGenZero lam := by
          rw [← EReal.coe_add, hv_gen]; exact hw_lt_e
        have hcond_v : pdCondCdf lam u₁ v = t := by
          rw [pdCondCdf_of_mem_Ioo_lt hu₁ hv_mem hlt_v, hv_gen,
            pdPseudoInv_pdGen ⟨hw_mem.1, hw_mem.2.le⟩]
          by_cases h1 : lam = -1
          · subst h1
            rw [pdGenDeriv_neg_one_param, pdGenDeriv_neg_one_param]
            have hw_inv : w⁻¹ = 1 + t⁻¹ * (u₁⁻¹ - 1) := by
              have heq1 : w⁻¹ = w ^ (-1 : ℝ) := (Real.rpow_neg_one w).symm
              have heq2 : u₁⁻¹ = u₁ ^ (-1 : ℝ) := (Real.rpow_neg_one u₁).symm
              rw [heq1, heq2, hw_pow]
            rw [hw_inv]
            have hu_ne : 1 - u₁⁻¹ ≠ 0 := (pdGenDeriv_neg_one_param u₁ ▸
              (pdGenDeriv_neg_of_mem_Ioo (-1) hu₁).ne)
            field_simp [ht.1.ne', hu_ne]
            ring
          · rw [pdGenDeriv_of_ne h0 h1, pdGenDeriv_of_ne h0 h1, hw_pow]
            have hu_ne : u₁ ^ lam - 1 ≠ 0 := by
              have hdu := pdGenDeriv_neg_of_mem_Ioo lam hu₁
              rw [pdGenDeriv_of_ne h0 h1] at hdu
              intro heq; apply hdu.ne; simp [heq]
            dsimp [A]
            field_simp [h0, ht.1.ne', hu_ne]
            ring
        refine eq_unitQuantile_interior hu₁ ht hw_mem hv_mem hw_lt_e hv_gen hcond_v fun _ ↦ ?_
        have heq : t * A = t + (u₁ ^ lam - 1) := by dsimp [A]; field_simp [ht.1.ne']
        have hmul : 0 < t * A := mul_pos ht.1 hA_pos
        linarith

/-- Joint Borel measurability of `(u₁, t) ↦ simBivariatePD lam u₁ t` for all
$\lambda \in \mathbb{R}$. -/
theorem measurable_simBivariatePD (lam : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ simBivariatePD lam p.1 p.2) := by
  have hpow1 : Measurable (fun p : ℝ × ℝ ↦ Real.exp (Real.log p.1 * (1 / p.2))) :=
    Real.measurable_exp.comp
      ((Real.measurable_log.comp measurable_fst).mul (measurable_const.div measurable_snd))
  have hb1 : Measurable
      (fun p : ℝ × ℝ ↦
        pdPseudoInv 0 (pdGen 0 (Real.exp (Real.log p.1 * (1 / p.2))) - pdGen 0 p.1)) :=
    (measurable_pdPseudoInv 0).comp
      (((measurable_pdGen 0).comp hpow1).sub ((measurable_pdGen 0).comp measurable_fst))
  have hA : Measurable (fun p : ℝ × ℝ ↦ 1 + p.2⁻¹ * (p.1 ^ lam - 1)) :=
    measurable_const.add
      (measurable_snd.inv.mul ((measurable_fst.pow_const lam).sub measurable_const))
  have hb2 : Measurable (fun p : ℝ × ℝ ↦ pdPseudoInv lam (1 / (lam + 1) - pdGen lam p.1)) :=
    (measurable_pdPseudoInv lam).comp
      (measurable_const.sub ((measurable_pdGen lam).comp measurable_fst))
  have hb3 : Measurable
      (fun p : ℝ × ℝ ↦
        pdPseudoInv lam (pdGen lam ((1 + p.2⁻¹ * (p.1 ^ lam - 1)) ^ (1 / lam)) - pdGen lam p.1)) :=
    (measurable_pdPseudoInv lam).comp
      (((measurable_pdGen lam).comp (hA.pow_const (1 / lam))).sub
        ((measurable_pdGen lam).comp measurable_fst))
  have heq : (fun p : ℝ × ℝ ↦ simBivariatePD lam p.1 p.2) = fun p : ℝ × ℝ ↦
      if p.2 ≤ 0 then 0
      else if 1 ≤ p.2 then 1
      else if p.1 ≤ 0 ∨ 1 ≤ p.1 then p.2
      else if lam = 0 then
        pdPseudoInv 0 (pdGen 0 (Real.exp (Real.log p.1 * (1 / p.2))) - pdGen 0 p.1)
      else if 1 + p.2⁻¹ * (p.1 ^ lam - 1) < 0 then
        pdPseudoInv lam (1 / (lam + 1) - pdGen lam p.1)
      else pdPseudoInv lam (pdGen lam ((1 + p.2⁻¹ * (p.1 ^ lam - 1)) ^ (1 / lam)) -
        pdGen lam p.1) := by
    ext p
    rw [simBivariatePD_def]
    split_ifs with hp2_0 hp2_1 hp1_bd h0'
    · rfl
    · rfl
    · rfl
    · have hp1_pos : 0 < p.1 := lt_of_not_ge fun hle ↦ hp1_bd (Or.inl hle)
      rw [Real.rpow_def_of_pos hp1_pos]
    · rfl
    · rfl
  rw [heq]
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const
      (Measurable.ite ((measurableSet_le measurable_fst measurable_const).union
        (measurableSet_le measurable_const measurable_fst)) measurable_snd ?_))
  by_cases h0 : lam = 0
  · simp only [h0, ↓reduceIte]; exact hb1
  · simp only [h0, ↓reduceIte]; exact Measurable.ite (measurableSet_lt hA measurable_const) hb2 hb3

/-- Joint CDF of the simulated bivariate distribution equals `(pdCopula lam).cdf` everywhere on
$\mathbb{R}^2$. -/
theorem jointCdf_map_simBivariatePD (lam x y : ℝ) :
    jointCdf ((unitUniformMeasure.prod unitUniformMeasure).map
      fun p : ℝ × ℝ ↦ (p.1, simBivariatePD lam p.1 p.2)) x y = (pdCopula lam).cdf x y := by
  let μ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  have hp1 : ∀ᵐ p ∂μ, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_Ioo_unitUniformMeasure
  have hp2 : ∀ᵐ p ∂μ, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitUniformMeasure
  have hae : (fun p : ℝ × ℝ ↦ (p.1, simBivariatePD lam p.1 p.2)) =ᵐ[μ]
      fun p : ℝ × ℝ ↦ (p.1, unitQuantile (pdCondCdf lam p.1) p.2) := by
    filter_upwards [hp1, hp2] with p h1 h2
    rw [simBivariatePD_eq_unitQuantile lam h1 h2]
  rw [Measure.map_congr hae]
  exact jointCdf_map_condQuantile_of_isCopulaKernel (isCopulaKernel_pdCondCdf lam) x y

/-- Pushing `unitUniformMeasure.prod unitUniformMeasure` forward along
`(u₁, t) ↦ (u₁, simBivariatePD lam u₁ t)` yields the canonical power-divergence copula probability
measure `(pdCopula lam).measure` for every $\lambda \in \mathbb{R}$. -/
theorem map_simBivariatePD_eq_pdCopula_measure (lam : ℝ) :
    (unitUniformMeasure.prod unitUniformMeasure).map
      (fun p : ℝ × ℝ ↦ (p.1, simBivariatePD lam p.1 p.2)) = (pdCopula lam).measure := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1, simBivariatePD lam p.1 p.2)) :=
    measurable_fst.prodMk (measurable_simBivariatePD lam)
  have hprob : IsProbabilityMeasure
      ((unitUniformMeasure.prod unitUniformMeasure).map
        fun p : ℝ × ℝ ↦ (p.1, simBivariatePD lam p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [Copula.eq_measure_iff_jointCdf]
  exact jointCdf_map_simBivariatePD lam

end Papers.arxiv_2510_06177

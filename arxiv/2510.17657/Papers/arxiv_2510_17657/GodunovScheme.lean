module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmaria Viola, Alessandro Della Pia,
   Ioannis Kevrekidis, Lucia Russo, Constantinos Siettos, "PDE-Free Mass-Constrained Learning of
   Complex Systems with Hidden States", arXiv:2510.17657v3,
   https://arxiv.org/abs/2510.17657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17657.DiffusionMapsKnn
public import Papers.arxiv_2510_17657.HughesCrowdModel
public import Papers.arxiv_2510_17657.MvarWasserstein
public import Papers.arxiv_2510_17657.PodMassConservation

import Mathlib.Topology.Order.Compact

/-!
# Godunov Finite-Volume Discretization, CFL Stability, and End-to-End Crowd ROM Pipeline

This module formalizes under standard Lean axioms the conservative 2D Godunov finite-volume
scheme for the continuum Hughes–Eikonal crowd model and the end-to-end reduced-order modeling
(ROM) pipeline instantiation from `arXiv:2510.17657v3`:

1. **Scalar Godunov intercell flux (`godunovFlux`, `godunovFlux_greenshields`)**: variational
   definition via `sInf`/`sSup` on `Set.Icc`, monotonicity (`godunovFlux_mono_left_on`,
   `godunovFlux_anti_right_on`), Lipschitz continuity (`abs_godunovFlux_sub_le`), upwind/downwind
   reductions on monotone intervals, and closed-form evaluation for the concave Greenshields
   flux `ρ v_f (1 - ρ / ρ_m)` across the critical density `ρ_m / 2`.
2. **2D conservative finite-volume updates and CFL invariant-domain stability (`fvUpdate2D`,
   `sum_fvUpdate2D_eq`, `fvGodunovUpdate2D`, `cfl_quarter_implies_monotone_bound`,
   `fvGodunovUpdate2D_mem_Icc_of_cfl`)**: periodic `x`-interfaces, reflecting `y`-walls, exact
   discrete mass conservation, Courant number `CFL = 0.25`, and invariant-domain preservation on
   `[0, ρ_m]`.
3. **End-to-end intended-domain ROM pipeline (`flattenGrid2D`,
   `exists_end_to_end_crowd_rom_pipeline`)**: concrete 2D Godunov trajectory normalized by total
   crowd mass simultaneously inhabiting centered SVD POD (`PodMassConservation`), Diffusion Maps
   and `k`-NN lifting (`DiffusionMapsKnn`), latent MVAR dynamics, and Borel Wasserstein-1
   (`MvarWasserstein`).

## Main declarations

- `Papers.«arxiv-2510.17657».godunovFlux`, `Papers.«arxiv-2510.17657».godunovFlux_mono_left_on`,
  `Papers.«arxiv-2510.17657».godunovFlux_anti_right_on`,
  `Papers.«arxiv-2510.17657».abs_godunovFlux_sub_le`,
  `Papers.«arxiv-2510.17657».godunovFlux_greenshields`
- `Papers.«arxiv-2510.17657».periodicShiftEquiv`, `Papers.«arxiv-2510.17657».fvUpdate2D`,
  `Papers.«arxiv-2510.17657».sum_fvUpdate2D_eq`, `Papers.«arxiv-2510.17657».fvGodunovUpdate2D`,
  `Papers.«arxiv-2510.17657».sum_fvGodunovUpdate2D_eq`,
  `Papers.«arxiv-2510.17657».cfl_quarter_implies_monotone_bound`,
  `Papers.«arxiv-2510.17657».fvGodunovUpdate2D_mem_Icc_of_cfl`
- `Papers.«arxiv-2510.17657».flattenGrid2D`,
  `Papers.«arxiv-2510.17657».exists_end_to_end_crowd_rom_pipeline`

## Source correspondence

- `main_revised.tex` (`arXiv:2510.17657v3`), Appendix A (`\label{app:numerical_scheme}`),
  Eq. `\label{eq:fv_update}` (Eq. (46)) and Eqs. (47)–(51): `godunovFlux`,
  `godunovFlux_greenshields`, `fvUpdate2D`, `sum_fvUpdate2D_eq`, `fvGodunovUpdate2D`,
  `cfl_quarter_implies_monotone_bound`, `fvGodunovUpdate2D_mem_Icc_of_cfl`,
  `exists_end_to_end_crowd_rom_pipeline`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2510_17657

/-! ### 3. Godunov Intercell Flux, 2D Finite-Volume Conservation, and CFL Stability -/

/-- Scalar Godunov intercell numerical flux across interface states `(ρL, ρR)`. -/
noncomputable def godunovFlux (F : ℝ → ℝ) (ρL ρR : ℝ) : ℝ :=
  if ρL ≤ ρR then sInf (F '' Set.Icc ρL ρR) else sSup (F '' Set.Icc ρR ρL)

theorem godunovFlux_def (F : ℝ → ℝ) (ρL ρR : ℝ) :
    godunovFlux F ρL ρR =
      if ρL ≤ ρR then sInf (F '' Set.Icc ρL ρR) else sSup (F '' Set.Icc ρR ρL) := by rfl

@[simp, grind =]
theorem godunovFlux_self (F : ℝ → ℝ) (ρ : ℝ) : godunovFlux F ρ ρ = F ρ := by
  simp [godunovFlux_def]

private lemma image_Icc_compact_nonempty {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) :
    IsCompact (F '' Set.Icc a b) ∧ (F '' Set.Icc a b).Nonempty :=
  ⟨isCompact_Icc.image_of_continuousOn hF, (Set.nonempty_Icc.mpr hab).image F⟩

private lemma exists_mem_Icc_eq_sInf {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) : ∃ θ ∈ Set.Icc a b, F θ = sInf (F '' Set.Icc a b) := by
  obtain ⟨hc, hne⟩ := image_Icc_compact_nonempty hab hF
  exact (Set.mem_image _ _ _).mp (hc.sInf_mem hne)

private lemma exists_mem_Icc_eq_sSup {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) : ∃ θ ∈ Set.Icc a b, F θ = sSup (F '' Set.Icc a b) := by
  obtain ⟨hc, hne⟩ := image_Icc_compact_nonempty hab hF
  exact (Set.mem_image _ _ _).mp (hc.sSup_mem hne)

private lemma sInf_eq_neg_sSup_neg {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) :
    sInf (F '' Set.Icc a b) = -sSup ((fun θ ↦ -F θ) '' Set.Icc a b) := by
  have hFn : ContinuousOn (fun θ ↦ -F θ) (Set.Icc a b) := hF.neg
  obtain ⟨θ₁, hθ₁, hv₁⟩ := exists_mem_Icc_eq_sInf hab hF
  obtain ⟨θ₂, hθ₂, hv₂⟩ := exists_mem_Icc_eq_sSup hab hFn
  have h1 : sInf (F '' Set.Icc a b) ≤ F θ₂ :=
    csInf_le (image_Icc_compact_nonempty hab hF).1.bddBelow (Set.mem_image_of_mem F hθ₂)
  have h2 : -F θ₁ ≤ sSup ((fun θ ↦ -F θ) '' Set.Icc a b) :=
    le_csSup (image_Icc_compact_nonempty hab hFn).1.bddAbove
      (Set.mem_image_of_mem (fun θ ↦ -F θ) hθ₁)
  linarith

private lemma godunovFlux_neg_swap {F : ℝ → ℝ} {lo hi : ℝ}
    (hF : ContinuousOn F (Set.Icc lo hi)) {ρL ρR : ℝ}
    (hL : ρL ∈ Set.Icc lo hi) (hR : ρR ∈ Set.Icc lo hi) :
    godunovFlux F ρL ρR = -godunovFlux (fun θ ↦ -F θ) ρR ρL := by
  rcases lt_trichotomy ρL ρR with hlt | rfl | hgt
  · simp only [godunovFlux_def, hlt.le, not_le.mpr hlt, ↓reduceIte]
    exact sInf_eq_neg_sSup_neg hlt.le (hF.mono (Set.Icc_subset_Icc hL.1 hR.2))
  · simp
  · simp only [godunovFlux_def, hgt.le, not_le.mpr hgt, ↓reduceIte]
    have hneg := sInf_eq_neg_sSup_neg (F := fun θ ↦ -F θ) hgt.le
      ((hF.mono (Set.Icc_subset_Icc hR.1 hL.2)).neg)
    rw [show (fun θ ↦ - -F θ) = F from funext fun _ ↦ neg_neg _] at hneg; linarith

/-- **Left-argument monotonicity of Godunov's flux** on `[lo, hi]`. -/
theorem godunovFlux_mono_left_on {F : ℝ → ℝ} {lo hi : ℝ}
    (hF : ContinuousOn F (Set.Icc lo hi)) {ρL₁ ρL₂ ρR : ℝ}
    (hL₁ : ρL₁ ∈ Set.Icc lo hi) (hL₂ : ρL₂ ∈ Set.Icc lo hi) (hR : ρR ∈ Set.Icc lo hi)
    (hle : ρL₁ ≤ ρL₂) : godunovFlux F ρL₁ ρR ≤ godunovFlux F ρL₂ ρR := by
  rw [godunovFlux_def, godunovFlux_def]
  by_cases h₂ : ρL₂ ≤ ρR
  · have h₁ : ρL₁ ≤ ρR := hle.trans h₂
    simp only [h₁, h₂, ↓reduceIte]
    exact csInf_le_csInf
      (image_Icc_compact_nonempty h₁ (hF.mono (Set.Icc_subset_Icc hL₁.1 hR.2))).1.bddBelow
      (image_Icc_compact_nonempty h₂ (hF.mono (Set.Icc_subset_Icc hL₂.1 hR.2))).2
      (Set.image_mono (Set.Icc_subset_Icc_left hle))
  · have hRlt₂ : ρR ≤ ρL₂ := le_of_not_ge h₂
    have hc₂ := (image_Icc_compact_nonempty hRlt₂
      (hF.mono (Set.Icc_subset_Icc hR.1 hL₂.2))).1.bddAbove
    by_cases h₁ : ρL₁ ≤ ρR
    · simp only [h₁, h₂, ↓reduceIte]
      have hc₁ := (image_Icc_compact_nonempty h₁
        (hF.mono (Set.Icc_subset_Icc hL₁.1 hR.2))).1.bddBelow
      exact (csInf_le hc₁ (Set.mem_image_of_mem F ⟨h₁, le_rfl⟩)).trans
        (le_csSup hc₂ (Set.mem_image_of_mem F ⟨le_rfl, hRlt₂⟩))
    · simp only [h₁, h₂, ↓reduceIte]
      have hRlt₁ : ρR ≤ ρL₁ := le_of_not_ge h₁
      exact csSup_le_csSup hc₂
        (image_Icc_compact_nonempty hRlt₁ (hF.mono (Set.Icc_subset_Icc hR.1 hL₁.2))).2
        (Set.image_mono (Set.Icc_subset_Icc_right hle))

/-- **Global left-argument monotonicity of Godunov's flux** for continuous `F : ℝ → ℝ`. -/
theorem godunovFlux_mono_left {F : ℝ → ℝ} (hF : Continuous F) (ρR : ℝ) :
    Monotone (fun ρL ↦ godunovFlux F ρL ρR) := fun a b hab ↦
  godunovFlux_mono_left_on (lo := min (min a b) ρR) (hi := max (max a b) ρR) hF.continuousOn
    ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ hab

/-- **Right-argument antitonicity of Godunov's flux** on `[lo, hi]`. -/
theorem godunovFlux_anti_right_on {F : ℝ → ℝ} {lo hi : ℝ}
    (hF : ContinuousOn F (Set.Icc lo hi)) {ρL ρR₁ ρR₂ : ℝ}
    (hL : ρL ∈ Set.Icc lo hi) (hR₁ : ρR₁ ∈ Set.Icc lo hi) (hR₂ : ρR₂ ∈ Set.Icc lo hi)
    (hle : ρR₁ ≤ ρR₂) : godunovFlux F ρL ρR₂ ≤ godunovFlux F ρL ρR₁ := by
  rw [godunovFlux_neg_swap hF hL hR₂, godunovFlux_neg_swap hF hL hR₁, neg_le_neg_iff]
  exact godunovFlux_mono_left_on hF.neg hR₁ hR₂ hL hle

/-- **Global right-argument antitonicity of Godunov's flux** for continuous `F : ℝ → ℝ`. -/
theorem godunovFlux_anti_right {F : ℝ → ℝ} (hF : Continuous F) (ρL : ℝ) :
    Antitone (fun ρR ↦ godunovFlux F ρL ρR) := fun a b hab ↦
  godunovFlux_anti_right_on (lo := min ρL (min a b)) (hi := max ρL (max a b)) hF.continuousOn
    ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩ hab

private lemma continuousOn_of_lipschitzOn {F : ℝ → ℝ} {lo hi L : ℝ}
    (hlip : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, |F a - F b| ≤ L * |a - b|) :
    ContinuousOn F (Set.Icc lo hi) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (max L 0 + 1), div_pos hε (by positivity), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |F y - F x| ≤ L * |y - x| := hlip y hy x hx
    _ ≤ (max L 0 + 1) * |y - x| :=
        mul_le_mul_of_nonneg_right ((le_max_left L 0).trans (by linarith)) (abs_nonneg _)
    _ < (max L 0 + 1) * (ε / (max L 0 + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma godunovFlux_sub_le_left_of_le {F : ℝ → ℝ} {lo hi L : ℝ} (hL_nn : 0 ≤ L)
    (hlip : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, |F a - F b| ≤ L * |a - b|)
    {a₁ a₂ b : ℝ} (ha₁ : a₁ ∈ Set.Icc lo hi) (ha₂ : a₂ ∈ Set.Icc lo hi)
    (hb : b ∈ Set.Icc lo hi) (hle : a₁ ≤ a₂) :
    godunovFlux F a₂ b - godunovFlux F a₁ b ≤ L * (a₂ - a₁) := by
  have hcont := continuousOn_of_lipschitzOn hlip
  have hL_nonneg : 0 ≤ L * (a₂ - a₁) := mul_nonneg hL_nn (by linarith)
  rw [godunovFlux_def, godunovFlux_def]
  by_cases h₂ : a₂ ≤ b
  · have h₁ : a₁ ≤ b := hle.trans h₂
    simp only [h₂, h₁, ↓reduceIte]
    obtain ⟨θ₁, hθ₁, hval₁⟩ :=
      exists_mem_Icc_eq_sInf h₁ (hcont.mono (Set.Icc_subset_Icc ha₁.1 hb.2))
    have hc₂ := (image_Icc_compact_nonempty h₂
      (hcont.mono (Set.Icc_subset_Icc ha₂.1 hb.2))).1.bddBelow
    rw [← hval₁]
    by_cases hθ₁_ge : a₂ ≤ θ₁
    · linarith [csInf_le hc₂ (Set.mem_image_of_mem F ⟨hθ₁_ge, hθ₁.2⟩)]
    · have hle_fa₂ := csInf_le hc₂ (Set.mem_image_of_mem F ⟨le_rfl, h₂⟩)
      have hlip_step := (le_abs_self _).trans
        (hlip a₂ ha₂ θ₁ ⟨ha₁.1.trans hθ₁.1, hθ₁.2.trans hb.2⟩)
      rw [abs_of_nonneg (by linarith)] at hlip_step
      linarith [mul_le_mul_of_nonneg_left (show a₂ - θ₁ ≤ a₂ - a₁ by linarith [hθ₁.1]) hL_nn]
  · have hb₂ : b ≤ a₂ := le_of_not_ge h₂
    obtain ⟨θ₂, hθ₂, hval₂⟩ := exists_mem_Icc_eq_sSup hb₂
      (hcont.mono (Set.Icc_subset_Icc hb.1 ha₂.2))
    by_cases h₁ : a₁ ≤ b
    · simp only [h₂, h₁, ↓reduceIte, ← hval₂]
      obtain ⟨θ₁, hθ₁, hval₁⟩ := exists_mem_Icc_eq_sInf h₁
        (hcont.mono (Set.Icc_subset_Icc ha₁.1 hb.2))
      rw [← hval₁]
      have hlip_step := (le_abs_self _).trans
        (hlip θ₂ ⟨hb.1.trans hθ₂.1, hθ₂.2.trans ha₂.2⟩ θ₁ ⟨ha₁.1.trans hθ₁.1, hθ₁.2.trans hb.2⟩)
      rw [abs_of_nonneg (by linarith [hθ₁.2, hθ₂.1])] at hlip_step
      linarith [mul_le_mul_of_nonneg_left (show θ₂ - θ₁ ≤ a₂ - a₁ by linarith [hθ₁.1, hθ₂.2]) hL_nn]
    · simp only [h₂, h₁, ↓reduceIte, ← hval₂]
      have hb₁ : b ≤ a₁ := le_of_not_ge h₁
      have hc₁ := (image_Icc_compact_nonempty hb₁
        (hcont.mono (Set.Icc_subset_Icc hb.1 ha₁.2))).1.bddAbove
      by_cases hθ₂_le : θ₂ ≤ a₁
      · linarith [le_csSup hc₁ (Set.mem_image_of_mem F ⟨hθ₂.1, hθ₂_le⟩)]
      · have hle_fa₁ := le_csSup hc₁ (Set.mem_image_of_mem F ⟨hb₁, le_rfl⟩)
        have hlip_step := (le_abs_self _).trans
          (hlip θ₂ ⟨hb.1.trans hθ₂.1, hθ₂.2.trans ha₂.2⟩ a₁ ha₁)
        rw [abs_of_nonneg (by linarith)] at hlip_step
        linarith [mul_le_mul_of_nonneg_left (show θ₂ - a₁ ≤ a₂ - a₁ by linarith [hθ₂.2]) hL_nn]

private lemma godunovFlux_sub_le_right_of_le {F : ℝ → ℝ} {lo hi L : ℝ} (hL_nn : 0 ≤ L)
    (hlip : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, |F a - F b| ≤ L * |a - b|)
    {a b₁ b₂ : ℝ} (ha : a ∈ Set.Icc lo hi) (hb₁ : b₁ ∈ Set.Icc lo hi)
    (hb₂ : b₂ ∈ Set.Icc lo hi) (hle : b₁ ≤ b₂) :
    godunovFlux F a b₁ - godunovFlux F a b₂ ≤ L * (b₂ - b₁) := by
  have hcont := continuousOn_of_lipschitzOn hlip
  rw [godunovFlux_neg_swap hcont ha hb₁, godunovFlux_neg_swap hcont ha hb₂, neg_sub_neg]
  refine godunovFlux_sub_le_left_of_le hL_nn (fun x hx y hy ↦ ?_) hb₁ hb₂ ha hle
  rw [neg_sub_neg, abs_sub_comm]; exact hlip x hx y hy

/-- **Lipschitz continuity of Godunov's numerical flux** on `[lo, hi]`. -/
theorem abs_godunovFlux_sub_le {F : ℝ → ℝ} {lo hi L : ℝ} (hL_nn : 0 ≤ L)
    (hlip : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, |F a - F b| ≤ L * |a - b|)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ Set.Icc lo hi) (ha₂ : a₂ ∈ Set.Icc lo hi)
    (hb₁ : b₁ ∈ Set.Icc lo hi) (hb₂ : b₂ ∈ Set.Icc lo hi) :
    |godunovFlux F a₁ b₁ - godunovFlux F a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|) := by
  have hcont := continuousOn_of_lipschitzOn hlip
  have hleft : |godunovFlux F a₁ b₁ - godunovFlux F a₂ b₁| ≤ L * |a₁ - a₂| := by
    rcases le_total a₁ a₂ with hle | hle
    · have hm := godunovFlux_mono_left_on hcont ha₁ ha₂ hb₁ hle
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      exact godunovFlux_sub_le_left_of_le hL_nn hlip ha₁ ha₂ hb₁ hle
    · have hm := godunovFlux_mono_left_on hcont ha₂ ha₁ hb₁ hle
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact godunovFlux_sub_le_left_of_le hL_nn hlip ha₂ ha₁ hb₁ hle
  have hright : |godunovFlux F a₂ b₁ - godunovFlux F a₂ b₂| ≤ L * |b₁ - b₂| := by
    rcases le_total b₁ b₂ with hle | hle
    · have hm := godunovFlux_anti_right_on hcont ha₂ hb₁ hb₂ hle
      rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      exact godunovFlux_sub_le_right_of_le hL_nn hlip ha₂ hb₁ hb₂ hle
    · have hm := godunovFlux_anti_right_on hcont ha₂ hb₂ hb₁ hle
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact godunovFlux_sub_le_right_of_le hL_nn hlip ha₂ hb₂ hb₁ hle
  calc |godunovFlux F a₁ b₁ - godunovFlux F a₂ b₂|
      ≤ |godunovFlux F a₁ b₁ - godunovFlux F a₂ b₁| +
          |godunovFlux F a₂ b₁ - godunovFlux F a₂ b₂| := abs_sub_le _ _ _
    _ ≤ L * |a₁ - a₂| + L * |b₁ - b₂| := add_le_add hleft hright
    _ = L * (|a₁ - a₂| + |b₁ - b₂|) := (mul_add _ _ _).symm

/-- Upwind reduction of `godunovFlux` on `[lo, hi]` when `MonotoneOn F (Set.Icc lo hi)`. -/
theorem godunovFlux_of_monotoneOn {F : ℝ → ℝ} {lo hi : ℝ}
    (hmono : MonotoneOn F (Set.Icc lo hi)) {ρL ρR : ℝ}
    (hL : ρL ∈ Set.Icc lo hi) (hR : ρR ∈ Set.Icc lo hi) : godunovFlux F ρL ρR = F ρL := by
  rw [godunovFlux_def]; split_ifs with h
  · refine le_antisymm ?_ (le_csInf ((Set.nonempty_Icc.mpr h).image F) ?_)
    · exact csInf_le ⟨F ρL, by
        rintro _ ⟨θ, hθ, rfl⟩; exact hmono hL ⟨hL.1.trans hθ.1, hθ.2.trans hR.2⟩ hθ.1⟩
        (Set.mem_image_of_mem F ⟨le_rfl, h⟩)
    · rintro _ ⟨θ, hθ, rfl⟩; exact hmono hL ⟨hL.1.trans hθ.1, hθ.2.trans hR.2⟩ hθ.1
  · have hRL : ρR ≤ ρL := le_of_not_ge h
    refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hRL).image F) ?_) ?_
    · rintro _ ⟨θ, hθ, rfl⟩; exact hmono ⟨hR.1.trans hθ.1, hθ.2.trans hL.2⟩ hL hθ.2
    · exact le_csSup ⟨F ρL, by
        rintro _ ⟨θ, hθ, rfl⟩; exact hmono ⟨hR.1.trans hθ.1, hθ.2.trans hL.2⟩ hL hθ.2⟩
        (Set.mem_image_of_mem F ⟨hRL, le_rfl⟩)

/-- Global upwind reduction for monotone nondecreasing `F`: `godunovFlux F ρL ρR = F ρL`. -/
theorem godunovFlux_of_monotone {F : ℝ → ℝ} (hmono : Monotone F) (ρL ρR : ℝ) :
    godunovFlux F ρL ρR = F ρL :=
  godunovFlux_of_monotoneOn (lo := min ρL ρR) (hi := max ρL ρR) (hmono.monotoneOn _)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

/-- Global downwind reduction for antitone `F`: `godunovFlux F ρL ρR = F ρR`. -/
theorem godunovFlux_of_antitone {F : ℝ → ℝ} (hanti : Antitone F) (ρL ρR : ℝ) :
    godunovFlux F ρL ρR = F ρR := by
  rw [godunovFlux_def]; split_ifs with h
  · refine le_antisymm ?_ (le_csInf ((Set.nonempty_Icc.mpr h).image F) ?_)
    · exact csInf_le ⟨F ρR, by rintro _ ⟨θ, hθ, rfl⟩; exact hanti hθ.2⟩
        (Set.mem_image_of_mem F ⟨h, le_rfl⟩)
    · rintro _ ⟨θ, hθ, rfl⟩; exact hanti hθ.2
  · have hRL : ρR ≤ ρL := le_of_not_ge h
    refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hRL).image F) ?_) ?_
    · rintro _ ⟨θ, hθ, rfl⟩; exact hanti hθ.1
    · exact le_csSup ⟨F ρR, by rintro _ ⟨θ, hθ, rfl⟩; exact hanti hθ.1⟩
        (Set.mem_image_of_mem F ⟨le_rfl, hRL⟩)

/-- **Closed-form Godunov flux for the concave Greenshields directional flux**
`F(θ) = c * hughesFundamentalFlux vf ρm θ` (`0 ≤ c`, `0 ≤ vf`, `0 < ρm`). -/
theorem godunovFlux_greenshields {c vf ρm : ℝ} (hc : 0 ≤ c) (hvf : 0 ≤ vf) (hρm : 0 < ρm)
    (ρL ρR : ℝ) :
    let F := fun θ ↦ c * hughesFundamentalFlux vf ρm θ
    godunovFlux F ρL ρR =
      if ρL ≤ ρR then min (F ρL) (F ρR)
      else if ρm / 2 ∈ Set.Icc ρR ρL then c * (vf * ρm / 4) else max (F ρR) (F ρL) := by
  intro F
  have hF_cont : Continuous F := by
    simp only [F, hughesFundamentalFlux_def, hughesSpeed_def]; fun_prop
  have hF_quad : ∀ θ : ℝ, F θ = c * (vf * ρm / 4) - (c * vf / ρm) * (θ - ρm / 2) ^ 2 := fun θ ↦ by
    dsimp only [F]; rw [hughesFundamentalFlux_eq_max_sub_sq vf hρm.ne' θ]; ring
  have hcoeff_nn : 0 ≤ c * vf / ρm := by positivity
  rw [godunovFlux_def]
  by_cases h : ρL ≤ ρR
  · simp only [h, ↓reduceIte]
    have hcmp := (image_Icc_compact_nonempty h hF_cont.continuousOn).1.bddBelow
    refine le_antisymm ?_ (le_csInf ((Set.nonempty_Icc.mpr h).image F) ?_)
    · rcases min_cases (F ρL) (F ρR) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
      · exact csInf_le hcmp (Set.mem_image_of_mem F ⟨le_rfl, h⟩)
      · exact csInf_le hcmp (Set.mem_image_of_mem F ⟨h, le_rfl⟩)
    · rintro _ ⟨θ, hθ, rfl⟩
      by_cases hEq : ρL = ρR
      · subst hEq; simp [le_antisymm hθ.2 hθ.1]
      · have hlt : ρL < ρR := lt_of_le_of_ne h hEq
        let a := (ρR - θ) / (ρR - ρL)
        let b := (θ - ρL) / (ρR - ρL)
        have ha : 0 ≤ a := div_nonneg (by linarith [hθ.2]) (by linarith)
        have hb : 0 ≤ b := div_nonneg (by linarith [hθ.1]) (by linarith)
        have hab : a + b = 1 := by dsimp [a, b]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hcomb : a * ρL + b * ρR = θ := by
          dsimp [a, b]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hconc := (concaveOn_hughesFundamentalFlux hvf hρm).2 (Set.mem_univ ρL)
          (Set.mem_univ ρR) ha hb hab
        simp only [smul_eq_mul, hcomb] at hconc
        have hF_conc : a * F ρL + b * F ρR ≤ F θ := by
          dsimp only [F]
          calc a * (c * hughesFundamentalFlux vf ρm ρL) + b * (c * hughesFundamentalFlux vf ρm ρR)
              = c * (a * hughesFundamentalFlux vf ρm ρL + b * hughesFundamentalFlux vf ρm ρR) := by
                ring
            _ ≤ c * hughesFundamentalFlux vf ρm θ := mul_le_mul_of_nonneg_left hconc hc
        calc min (F ρL) (F ρR) = (a + b) * min (F ρL) (F ρR) := by rw [hab, one_mul]
          _ = a * min (F ρL) (F ρR) + b * min (F ρL) (F ρR) := add_mul a b _
          _ ≤ a * F ρL + b * F ρR :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
          _ ≤ F θ := hF_conc
  · have hRL : ρR ≤ ρL := le_of_not_ge h
    have hcmp := (image_Icc_compact_nonempty hRL hF_cont.continuousOn).1.bddAbove
    by_cases hmid : ρm / 2 ∈ Set.Icc ρR ρL
    · simp only [h, hmid, ↓reduceIte]
      refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hRL).image F) ?_) ?_
      · rintro _ ⟨θ, _, rfl⟩; rw [hF_quad θ]; nlinarith [sq_nonneg (θ - ρm / 2)]
      · have hpeak : F (ρm / 2) = c * (vf * ρm / 4) := by rw [hF_quad]; ring
        rw [← hpeak]; exact le_csSup hcmp (Set.mem_image_of_mem F hmid)
    · simp only [h, hmid, ↓reduceIte]
      refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hRL).image F) ?_) ?_
      · rintro _ ⟨θ, hθ, rfl⟩
        have hside : ρL < ρm / 2 ∨ ρm / 2 < ρR := by
          by_contra hnot; push Not at hnot; exact hmid ⟨hnot.2, hnot.1⟩
        rcases hside with hleft | hright
        · have hsq : (ρL - ρm / 2) ^ 2 ≤ (θ - ρm / 2) ^ 2 := by nlinarith [hθ.2]
          have hle_L : F θ ≤ F ρL := by
            rw [hF_quad θ, hF_quad ρL]; nlinarith [mul_le_mul_of_nonneg_left hsq hcoeff_nn]
          exact hle_L.trans (le_max_right _ _)
        · have hsq : (ρR - ρm / 2) ^ 2 ≤ (θ - ρm / 2) ^ 2 := by nlinarith [hθ.1]
          have hle_R : F θ ≤ F ρR := by
            rw [hF_quad θ, hF_quad ρR]; nlinarith [mul_le_mul_of_nonneg_left hsq hcoeff_nn]
          exact hle_R.trans (le_max_left _ _)
      · rcases max_cases (F ρR) (F ρL) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
        · exact le_csSup hcmp (Set.mem_image_of_mem F ⟨le_rfl, hRL⟩)
        · exact le_csSup hcmp (Set.mem_image_of_mem F ⟨hRL, le_rfl⟩)

/-- Lipschitz bound `|Q(a) - Q(b)| ≤ vf * |a - b|` on `[0, ρm]` for `hughesFundamentalFlux`. -/
theorem abs_hughesFundamentalFlux_sub_le {vf ρm : ℝ} (hvf : 0 ≤ vf) (hρm : 0 < ρm)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 ρm) (hb : b ∈ Set.Icc 0 ρm) :
    |hughesFundamentalFlux vf ρm a - hughesFundamentalFlux vf ρm b| ≤ vf * |a - b| := by
  have hfac : hughesFundamentalFlux vf ρm a - hughesFundamentalFlux vf ρm b =
      vf * (1 - (a + b) / ρm) * (a - b) := by
    simp only [hughesFundamentalFlux_def, hughesSpeed_def]; field_simp [hρm.ne']; ring
  have hsum_lo : 0 ≤ (a + b) / ρm := div_nonneg (by linarith [ha.1, hb.1]) hρm.le
  have hsum_hi : (a + b) / ρm ≤ 2 := by rw [div_le_iff₀ hρm]; linarith [ha.2, hb.2]
  have habs_mid : |1 - (a + b) / ρm| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg hvf]
  calc vf * |1 - (a + b) / ρm| * |a - b|
      ≤ vf * 1 * |a - b| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_mid hvf) (abs_nonneg _)
    _ = vf * |a - b| := by ring

/-- Periodic one-cell shift `i ↦ i + 1` as a bijection on `Fin Nx` (`[NeZero Nx]`). -/
def periodicShiftEquiv (Nx : ℕ) [NeZero Nx] : Fin Nx ≃ Fin Nx := Equiv.addRight (1 : Fin Nx)

theorem periodicShiftEquiv_def (Nx : ℕ) [NeZero Nx] :
    periodicShiftEquiv Nx = Equiv.addRight (1 : Fin Nx) := by rfl

private def topWallFlux {Nx Ny : ℕ} (Fyhat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if (j : ℕ) + 1 < Ny then Fyhat i j else 0

private def botWallFlux {Nx Ny : ℕ} (Fyhat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if h : 0 < (j : ℕ) then Fyhat i ⟨(j : ℕ) - 1, by omega⟩ else 0

private lemma sum_wallFlux_sub_eq_zero {Nx Ny : ℕ} (Fyhat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) :
    ∑ j : Fin Ny, (topWallFlux Fyhat i j - botWallFlux Fyhat i j) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  cases Ny with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have htop_last : topWallFlux Fyhat i (Fin.last m) = 0 := by simp [topWallFlux]
    have hbot_zero : botWallFlux Fyhat i 0 = 0 := by simp [botWallFlux]
    rw [htop_last, add_zero, hbot_zero, zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs_lt : (Fin.castSucc s : ℕ) + 1 < m + 1 := by
      rw [Fin.val_castSucc]; exact Nat.succ_lt_succ s.2
    have hs_pos : 0 < (Fin.succ s : ℕ) := Nat.succ_pos _
    dsimp only [topWallFlux, botWallFlux]
    split_ifs; exact congrArg (Fyhat i) (Fin.ext (by simp))

/-- Two-dimensional conservative finite-volume density update on `Fin Nx × Fin Ny` with periodic
`x`-interfaces and zero-flux horizontal walls at `j = 0` and `j + 1 = Ny`. -/
noncomputable def fvUpdate2D {Nx Ny : ℕ} [NeZero Nx] (Δt Δx Δy : ℝ)
    (Fxhat Fyhat : Fin Nx → Fin Ny → ℝ) (ρ : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  ρ i j - (Δt / Δx) * (Fxhat i j - Fxhat ((periodicShiftEquiv Nx).symm i) j) -
    (Δt / Δy) * (topWallFlux Fyhat i j - botWallFlux Fyhat i j)

theorem fvUpdate2D_def {Nx Ny : ℕ} [NeZero Nx] (Δt Δx Δy : ℝ)
    (Fxhat Fyhat : Fin Nx → Fin Ny → ℝ) (ρ : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    fvUpdate2D Δt Δx Δy Fxhat Fyhat ρ i j =
      ρ i j - (Δt / Δx) * (Fxhat i j - Fxhat ((periodicShiftEquiv Nx).symm i) j) -
        (Δt / Δy) * ((if (j : ℕ) + 1 < Ny then Fyhat i j else 0) -
          (if h : 0 < (j : ℕ) then Fyhat i ⟨(j : ℕ) - 1, by omega⟩ else 0)) := by rfl

/-- **Exact discrete mass conservation of `fvUpdate2D`** across periodic `x` and reflecting `y`. -/
theorem sum_fvUpdate2D_eq {Nx Ny : ℕ} [NeZero Nx] (Δt Δx Δy : ℝ)
    (Fxhat Fyhat : Fin Nx → Fin Ny → ℝ) (ρ : Fin Nx → Fin Ny → ℝ) :
    (∑ i : Fin Nx, ∑ j : Fin Ny, fvUpdate2D Δt Δx Δy Fxhat Fyhat ρ i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, ρ i j := by
  simp only [fvUpdate2D, Finset.sum_sub_distrib]
  have hx0 : ∑ i : Fin Nx, ∑ j : Fin Ny,
      (Δt / Δx) * (Fxhat i j - Fxhat ((periodicShiftEquiv Nx).symm i) j) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Equiv.sum_comp (periodicShiftEquiv Nx).symm (fun i ↦ Fxhat i j), sub_self, mul_zero]
  have hy0 : ∑ i : Fin Nx, ∑ j : Fin Ny,
      (Δt / Δy) * (topWallFlux Fyhat i j - botWallFlux Fyhat i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, sum_wallFlux_sub_eq_zero, mul_zero]
  rw [hx0, hy0, sub_zero, sub_zero]

/-- Two-dimensional Godunov finite-volume update with `godunovFlux Fx` in `x` and `godunovFlux Fy`
in `y`. -/
noncomputable def fvGodunovUpdate2D {Nx Ny : ℕ} [NeZero Nx] (Δt Δx Δy : ℝ)
    (Fx Fy : ℝ → ℝ) (ρ : Fin Nx → Fin Ny → ℝ) : Fin Nx → Fin Ny → ℝ :=
  fvUpdate2D Δt Δx Δy (fun i j ↦ godunovFlux Fx (ρ i j) (ρ (periodicShiftEquiv Nx i) j))
    (fun i j ↦
      if h : (j : ℕ) + 1 < Ny then godunovFlux Fy (ρ i j) (ρ i ⟨(j : ℕ) + 1, h⟩) else 0) ρ

theorem fvGodunovUpdate2D_def {Nx Ny : ℕ} [NeZero Nx] (Δt Δx Δy : ℝ)
    (Fx Fy : ℝ → ℝ) (ρ : Fin Nx → Fin Ny → ℝ) :
    fvGodunovUpdate2D Δt Δx Δy Fx Fy ρ =
      fvUpdate2D Δt Δx Δy (fun i j ↦ godunovFlux Fx (ρ i j) (ρ (periodicShiftEquiv Nx i) j))
        (fun i j ↦
          if h : (j : ℕ) + 1 < Ny then godunovFlux Fy (ρ i j) (ρ i ⟨(j : ℕ) + 1, h⟩) else 0)
        ρ := by rfl

theorem sum_fvGodunovUpdate2D_eq {Nx Ny : ℕ} [NeZero Nx] (Δt Δx Δy : ℝ)
    (Fx Fy : ℝ → ℝ) (ρ : Fin Nx → Fin Ny → ℝ) :
    (∑ i : Fin Nx, ∑ j : Fin Ny, fvGodunovUpdate2D Δt Δx Δy Fx Fy ρ i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, ρ i j := sum_fvUpdate2D_eq Δt Δx Δy _ _ ρ

/-- **Courant number `CFL = 0.25` implies the 2D monotone 5-point CFL bound `≤ 1 / 2`**. -/
theorem cfl_quarter_implies_monotone_bound {Δt Δx Δy UxMax UyMax : ℝ}
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hUx : 0 < UxMax) (hUy : 0 < UyMax)
    (hcfl : Δt ≤ (1 / 4 : ℝ) * min (Δx / UxMax) (Δy / UyMax)) :
    (Δt / Δx) * UxMax + (Δt / Δy) * UyMax ≤ 1 / 2 := by
  have h1 := hcfl.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have h2 := hcfl.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hx : (Δt / Δx) * UxMax ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hΔx]
    exact (mul_le_mul_of_nonneg_right h1 hUx.le).trans_eq (by field_simp [hUx.ne'])
  have hy : (Δt / Δy) * UyMax ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hΔy]
    exact (mul_le_mul_of_nonneg_right h2 hUy.le).trans_eq (by field_simp [hUy.ne'])
  linarith

/-- **2D Godunov CFL invariant-domain and positivity preservation**: if `Fx` is `UxMax`-Lipschitz
and `Fy` is `UyMax`-Lipschitz on `[0, ρm]` (`0 ≤ ρm`, `Fy 0 = 0`, `Fy ρm = 0`), `0 ≤ Δt`,
`0 < Δx`, `0 < Δy`, and `(Δt / Δx) * UxMax + (Δt / Δy) * UyMax ≤ 1 / 2`, then
`fvGodunovUpdate2D Δt Δx Δy Fx Fy ρ` preserves `[0, ρm]`. -/
theorem fvGodunovUpdate2D_mem_Icc_of_cfl {Nx Ny : ℕ} [NeZero Nx]
    {Δt Δx Δy UxMax UyMax ρm : ℝ} {Fx Fy : ℝ → ℝ}
    (hρm : 0 ≤ ρm) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (hUx_nn : 0 ≤ UxMax) (hUy_nn : 0 ≤ UyMax)
    (hlipx : ∀ a ∈ Set.Icc 0 ρm, ∀ b ∈ Set.Icc 0 ρm, |Fx a - Fx b| ≤ UxMax * |a - b|)
    (hlipy : ∀ a ∈ Set.Icc 0 ρm, ∀ b ∈ Set.Icc 0 ρm, |Fy a - Fy b| ≤ UyMax * |a - b|)
    (hFy0 : Fy 0 = 0) (hFym : Fy ρm = 0)
    (hcfl : (Δt / Δx) * UxMax + (Δt / Δy) * UyMax ≤ 1 / 2)
    {ρ : Fin Nx → Fin Ny → ℝ} (hρ : ∀ i j, ρ i j ∈ Set.Icc 0 ρm) (i : Fin Nx) (j : Fin Ny) :
    fvGodunovUpdate2D Δt Δx Δy Fx Fy ρ i j ∈ Set.Icc 0 ρm := by
  have hcx := continuousOn_of_lipschitzOn hlipx
  have hcy := continuousOn_of_lipschitzOn hlipy
  have hrx : 0 ≤ Δt / Δx := div_nonneg hΔt hΔx.le
  have hry : 0 ≤ Δt / Δy := div_nonneg hΔt hΔy.le
  let hasTop : Prop := (j : ℕ) + 1 < Ny
  let hasBot : Prop := 0 < (j : ℕ)
  classical
  let step5 (c e w n s : ℝ) : ℝ :=
    c - (Δt / Δx) * (godunovFlux Fx c e - godunovFlux Fx w c) -
      (Δt / Δy) * ((if hasTop then godunovFlux Fy c n else 0) -
        (if hasBot then godunovFlux Fy s c else 0))
  have hstep_mono : ∀ {c₁ c₂ e₁ e₂ w₁ w₂ n₁ n₂ s₁ s₂ : ℝ},
      c₁ ∈ Set.Icc 0 ρm → c₂ ∈ Set.Icc 0 ρm → e₁ ∈ Set.Icc 0 ρm → e₂ ∈ Set.Icc 0 ρm →
      w₁ ∈ Set.Icc 0 ρm → w₂ ∈ Set.Icc 0 ρm → n₁ ∈ Set.Icc 0 ρm → n₂ ∈ Set.Icc 0 ρm →
      s₁ ∈ Set.Icc 0 ρm → s₂ ∈ Set.Icc 0 ρm →
      c₁ ≤ c₂ → e₁ ≤ e₂ → w₁ ≤ w₂ → n₁ ≤ n₂ → s₁ ≤ s₂ →
      step5 c₁ e₁ w₁ n₁ s₁ ≤ step5 c₂ e₂ w₂ n₂ s₂ := by
    intro c₁ c₂ e₁ e₂ w₁ w₂ n₁ n₂ s₁ s₂ hc₁ hc₂ he₁ he₂ hw₁ hw₂ hn₁ hn₂ hs₁ hs₂
      hc_le he_le hw_le hn_le hs_le
    have h_center : step5 c₁ e₁ w₁ n₁ s₁ ≤ step5 c₂ e₁ w₁ n₁ s₁ := by
      have hx_r := godunovFlux_sub_le_left_of_le hUx_nn hlipx hc₁ hc₂ he₁ hc_le
      have hx_l := godunovFlux_sub_le_right_of_le hUx_nn hlipx hw₁ hc₁ hc₂ hc_le
      have hy_t : (if hasTop then godunovFlux Fy c₂ n₁ else 0) -
          (if hasTop then godunovFlux Fy c₁ n₁ else 0) ≤ UyMax * (c₂ - c₁) := by
        split_ifs
        · exact godunovFlux_sub_le_left_of_le hUy_nn hlipy hc₁ hc₂ hn₁ hc_le
        · rw [sub_self]; exact mul_nonneg hUy_nn (by linarith)
      have hy_b : (if hasBot then godunovFlux Fy s₁ c₁ else 0) -
          (if hasBot then godunovFlux Fy s₁ c₂ else 0) ≤ UyMax * (c₂ - c₁) := by
        split_ifs
        · exact godunovFlux_sub_le_right_of_le hUy_nn hlipy hs₁ hc₁ hc₂ hc_le
        · rw [sub_self]; exact mul_nonneg hUy_nn (by linarith)
      have hbx := (mul_le_mul_of_nonneg_left (add_le_add hx_r hx_l) hrx).trans_eq
        (by ring : (Δt / Δx) * (UxMax * (c₂ - c₁) + UxMax * (c₂ - c₁)) =
          2 * ((Δt / Δx) * UxMax) * (c₂ - c₁))
      have hby := (mul_le_mul_of_nonneg_left (add_le_add hy_t hy_b) hry).trans_eq
        (by ring : (Δt / Δy) * (UyMax * (c₂ - c₁) + UyMax * (c₂ - c₁)) =
          2 * ((Δt / Δy) * UyMax) * (c₂ - c₁))
      have hnn : 0 ≤ (1 - 2 * ((Δt / Δx) * UxMax + (Δt / Δy) * UyMax)) * (c₂ - c₁) :=
        mul_nonneg (by linarith) (by linarith)
      dsimp only [step5]; linarith
    have h_neigh : step5 c₂ e₁ w₁ n₁ s₁ ≤ step5 c₂ e₂ w₂ n₂ s₂ := by
      have he_m := godunovFlux_anti_right_on hcx hc₂ he₁ he₂ he_le
      have hw_m := godunovFlux_mono_left_on hcx hw₁ hw₂ hc₂ hw_le
      have hn_m : (if hasTop then godunovFlux Fy c₂ n₂ else 0) ≤
          (if hasTop then godunovFlux Fy c₂ n₁ else 0) := by
        split_ifs; exacts [godunovFlux_anti_right_on hcy hc₂ hn₁ hn₂ hn_le, le_rfl]
      have hs_m : (if hasBot then godunovFlux Fy s₁ c₂ else 0) ≤
          (if hasBot then godunovFlux Fy s₂ c₂ else 0) := by
        split_ifs; exacts [godunovFlux_mono_left_on hcy hs₁ hs₂ hc₂ hs_le, le_rfl]
      dsimp only [step5]
      linarith [mul_le_mul_of_nonneg_left (show godunovFlux Fx c₂ e₂ - godunovFlux Fx w₂ c₂ ≤
          godunovFlux Fx c₂ e₁ - godunovFlux Fx w₁ c₂ by linarith) hrx,
        mul_le_mul_of_nonneg_left (show (if hasTop then godunovFlux Fy c₂ n₂ else 0) -
            (if hasBot then godunovFlux Fy s₂ c₂ else 0) ≤
          (if hasTop then godunovFlux Fy c₂ n₁ else 0) -
            (if hasBot then godunovFlux Fy s₁ c₂ else 0) by linarith) hry]
    exact h_center.trans h_neigh
  let c := ρ i j; let e := ρ (periodicShiftEquiv Nx i) j
  let w := ρ ((periodicShiftEquiv Nx).symm i) j
  let n := if h : (j : ℕ) + 1 < Ny then ρ i ⟨(j : ℕ) + 1, h⟩ else ρ i j
  let s := if h : 0 < (j : ℕ) then ρ i ⟨(j : ℕ) - 1, by omega⟩ else ρ i j
  have hval : fvGodunovUpdate2D Δt Δx Δy Fx Fy ρ i j = step5 c e w n s := by
    simp only [fvGodunovUpdate2D, fvUpdate2D, step5, topWallFlux, botWallFlux, hasTop, hasBot,
      c, e, w, n, s, (periodicShiftEquiv Nx).apply_symm_apply i]
    congr 2; congr 1
    · by_cases ht : (j : ℕ) + 1 < Ny <;> simp [ht]
    · by_cases hb : 0 < (j : ℕ)
      · have hlt : (j : ℕ) - 1 + 1 < Ny := by omega
        have hj_eq : (⟨(j : ℕ) - 1 + 1, hlt⟩ : Fin Ny) = j := by ext; simp; omega
        simp [hb, hlt, hj_eq]
      · simp [hb]
  have hc_mem := hρ i j; have he_mem := hρ (periodicShiftEquiv Nx i) j
  have hw_mem := hρ ((periodicShiftEquiv Nx).symm i) j
  have hn_mem : n ∈ Set.Icc 0 ρm := by dsimp [n]; split_ifs; exacts [hρ i _, hρ i j]
  have hs_mem : s ∈ Set.Icc 0 ρm := by dsimp [s]; split_ifs; exacts [hρ i _, hρ i j]
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 ρm := ⟨le_rfl, hρm⟩
  have hm_mem : ρm ∈ Set.Icc 0 ρm := ⟨hρm, le_rfl⟩
  have hstep0 : step5 0 0 0 0 0 = 0 := by simp [step5, hFy0]
  have hstepm : step5 ρm ρm ρm ρm ρm = ρm := by simp [step5, hFym]
  rw [hval]
  exact ⟨hstep0 ▸ hstep_mono h0_mem hc_mem h0_mem he_mem h0_mem hw_mem h0_mem hn_mem h0_mem hs_mem
      hc_mem.1 he_mem.1 hw_mem.1 hn_mem.1 hs_mem.1,
    hstepm ▸ hstep_mono hc_mem hm_mem he_mem hm_mem hw_mem hm_mem hn_mem hm_mem hs_mem hm_mem
      hc_mem.2 he_mem.2 hw_mem.2 hn_mem.2 hs_mem.2⟩

/-! ### 4. End-to-End Intended-Domain ROM Pipeline -/

/-- Row-major flattening of a 2D grid field `Fin Nx → Fin Ny → ℝ` into `Fin (Nx * Ny) → ℝ`. -/
def flattenGrid2D {Nx Ny : ℕ} (ρ : Fin Nx → Fin Ny → ℝ) : Fin (Nx * Ny) → ℝ :=
  fun idx ↦ ρ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

theorem flattenGrid2D_def {Nx Ny : ℕ} (ρ : Fin Nx → Fin Ny → ℝ) :
    flattenGrid2D ρ = fun idx ↦ ρ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

theorem sum_flattenGrid2D {Nx Ny : ℕ} (ρ : Fin Nx → Fin Ny → ℝ) :
    ∑ idx : Fin (Nx * Ny), flattenGrid2D ρ idx = ∑ i : Fin Nx, ∑ j : Fin Ny, ρ i j :=
  (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin Nx × Fin Ny ↦ ρ p.1 p.2)).trans
    (Fintype.sum_prod_type _)

private lemma monotoneOn_greenshields_subcritical :
    MonotoneOn (hughesFundamentalFlux 1 5) (Set.Icc 0 (5 / 2 : ℝ)) := fun a ha b hb hab ↦ by
  have hdiff : hughesFundamentalFlux 1 5 b - hughesFundamentalFlux 1 5 a =
      (1 - (a + b) / 5) * (b - a) := by simp only [hughesFundamentalFlux_def, hughesSpeed_def]; ring
  linarith [mul_nonneg (show 0 ≤ 1 - (a + b) / 5 by linarith [ha.2, hb.2])
    (show 0 ≤ b - a by linarith)]

/-- **End-to-end joint intended-domain non-vacuity across all four paper modules**: starting from a
genuinely 2D crowd density on `Fin 3 × Fin 2` (`N = 6` cells) evolved over `M = 4` time steps by
the nonlinear Greenshields Godunov finite-volume scheme `fvGodunovUpdate2D` under `CFL = 0.25`,
normalizing by total crowd mass produces a snapshot matrix `X : Matrix (Fin 6) (Fin 4) ℝ` that
simultaneously inhabits centered SVD POD (`PodMassConservation`), Diffusion Maps + `k`-NN lifting
(`DiffusionMapsKnn`), latent MVAR forecasting, and Borel Wasserstein-1 (`MvarWasserstein`). -/
theorem exists_end_to_end_crowd_rom_pipeline :
    ∃ (X : Matrix (Fin 6) (Fin 4) ℝ) (grid : Fin 6 → EuclideanSpace ℝ (Fin 2)),
      (∀ (idx : Fin 6) (m : Fin 4), 0 ≤ X idx m) ∧ IsMassNormalized X ∧
      Function.Injective (fun m : Fin 4 ↦ WithLp.toLp 2 (fun idx ↦ X idx m)) ∧
      2 ≤ (centeredSnapshots X).rank ∧
      (∃ U : Matrix (Fin 6) (Fin 6) ℝ,
        IsLeftSingularBasis (centeredSnapshots X) U ∧
        IsMassNormalized (podReconstruct X U (by decide : 2 ≤ 6)) ∧
        ∀ yStar : Fin 2 → ℝ, snapshotMass (podDecode X U (by decide : 2 ≤ 6) yStar) = 1) ∧
      (let xCloud : Fin 4 → EuclideanSpace ℝ (Fin 6) :=
        fun m ↦ WithLp.toLp 2 (fun idx ↦ X idx m)
       Matrix.PosDef (dmAffinityMatrix 1 xCloud) ∧
       (∀ m : Fin 4, ∑ j : Fin 4, dmMarkovMatrix 1 xCloud m j = 1) ∧
       ∀ (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ),
         let Y : Fin 4 → EuclideanSpace ℝ (Fin 2) := dmEmbed 1 xCloud 1 (by decide : 2 + 1 ≤ 4)
         let ySeq : ℕ → Fin 2 → ℝ := fun s k ↦ Y ⟨s % 4, Nat.mod_lt _ (by decide)⟩ k
         let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (mvarLagStep C ySeq t)
         ∃ S : Fin 2 ↪ Fin 4,
           IsKNearestNeighbors Y yStar S ∧
           let xHat := knnDecode X S (knnKernelWeights Y yStar S (1 / 10 : ℝ))
           (∀ idx : Fin 6, 0 ≤ xHat idx) ∧ snapshotMass xHat = 1 ∧
           IsProbabilityMeasure (gridMeasure grid xHat) ∧
           ∀ m : Fin 4,
             IsProbabilityMeasure (gridMeasure grid (fun idx ↦ X idx m)) ∧
             wasserstein1EDist (gridMeasure grid (fun idx ↦ X idx m))
               (gridMeasure grid xHat) ≠ ⊤) := by
  let Q := hughesFundamentalFlux 1 5
  let step := fvGodunovUpdate2D (Nx := 3) (Ny := 2) (1 / 4 : ℝ) 1 1 Q (fun _ ↦ 0)
  let ρ₀ : Fin 3 → Fin 2 → ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 / 2 else 0
  obtain ⟨ρSeq, hρSeq⟩ : ∃ f : ℕ → Fin 3 → Fin 2 → ℝ, f = fun n ↦ step^[n] ρ₀ := ⟨_, rfl⟩
  have hseq0 : ρSeq 0 = ρ₀ := by rw [hρSeq]; rfl
  have hseq_succ : ∀ n, ρSeq (n + 1) = step (ρSeq n) := fun n ↦ by
    rw [hρSeq]; exact Function.iterate_succ_apply' step n ρ₀
  have hlipQ : ∀ a ∈ Set.Icc (0 : ℝ) 5, ∀ b ∈ Set.Icc (0 : ℝ) 5, |Q a - Q b| ≤ 1 * |a - b| :=
    fun a ha b hb ↦ by simpa using abs_hughesFundamentalFlux_sub_le zero_le_one (by norm_num) ha hb
  have hlip0 : ∀ a ∈ Set.Icc (0 : ℝ) 5, ∀ b ∈ Set.Icc (0 : ℝ) 5, |(0 : ℝ) - 0| ≤ 0 * |a - b| :=
    fun _ _ _ _ ↦ by simp
  have hstep_Icc : ∀ {ρ : Fin 3 → Fin 2 → ℝ}, (∀ i j, ρ i j ∈ Set.Icc (0 : ℝ) 5) →
      ∀ i j, step ρ i j ∈ Set.Icc (0 : ℝ) 5 := fun hρ i j ↦
    fvGodunovUpdate2D_mem_Icc_of_cfl (by norm_num) (by norm_num) zero_lt_one zero_lt_one
      zero_le_one le_rfl hlipQ hlip0 rfl rfl (by norm_num) hρ i j
  have hρ_Icc : ∀ n i j, ρSeq n i j ∈ Set.Icc (0 : ℝ) 5 := by
    intro n; induction n with
    | zero => intro i j; rw [hseq0]; fin_cases i <;> fin_cases j <;> norm_num [ρ₀]
    | succ n ih => intro i j; rw [hseq_succ]; exact hstep_Icc ih i j
  have hρ_sum : ∀ n, (∑ i : Fin 3, ∑ j : Fin 2, ρSeq n i j) = 5 / 2 := by
    intro n; induction n with
    | zero => rw [hseq0]; simp [ρ₀, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
    | succ n ih => rw [hseq_succ, sum_fvGodunovUpdate2D_eq, ih]
  have hrow0_step : ∀ {ρ : Fin 3 → Fin 2 → ℝ},
      (∀ i : Fin 3, ρ i 0 ∈ Set.Icc (0 : ℝ) (5 / 2)) → ∀ i : Fin 3,
      step ρ i 0 = ρ i 0 - (1 / 4 : ℝ) * (Q (ρ i 0) - Q (ρ (i - 1) 0)) := by
    intro ρ hsub i
    have htop0 : topWallFlux (Nx := 3) (Ny := 2)
        (fun i' j' ↦ if h : (j' : ℕ) + 1 < 2 then
          godunovFlux (fun _ ↦ 0) (ρ i' j') (ρ i' ⟨(j' : ℕ) + 1, h⟩) else 0) i 0 = 0 := by
      simp [topWallFlux, godunovFlux_of_monotone monotone_const]
    have hbot0 : botWallFlux (Nx := 3) (Ny := 2)
        (fun i' j' ↦ if h : (j' : ℕ) + 1 < 2 then
          godunovFlux (fun _ ↦ 0) (ρ i' j') (ρ i' ⟨(j' : ℕ) + 1, h⟩) else 0) i 0 = 0 := by
      simp [botWallFlux]
    dsimp only [step, fvGodunovUpdate2D, fvUpdate2D]
    rw [htop0, hbot0, sub_self, mul_zero, sub_zero, (periodicShiftEquiv 3).apply_symm_apply i]
    have h1 : godunovFlux Q (ρ i 0) (ρ (periodicShiftEquiv 3 i) 0) = Q (ρ i 0) :=
      godunovFlux_of_monotoneOn monotoneOn_greenshields_subcritical (hsub i)
        (hsub (periodicShiftEquiv 3 i))
    have h2 : godunovFlux Q (ρ ((periodicShiftEquiv 3).symm i) 0) (ρ i 0) =
        Q (ρ ((periodicShiftEquiv 3).symm i) 0) :=
      godunovFlux_of_monotoneOn monotoneOn_greenshields_subcritical
        (hsub ((periodicShiftEquiv 3).symm i)) (hsub i)
    have hprev : (periodicShiftEquiv 3).symm i = i - 1 := by
      simp [periodicShiftEquiv, sub_eq_add_neg]
    rw [h1, h2, hprev]; ring
  have h0_vals : ρSeq 0 0 0 = 2 ∧ ρSeq 0 1 0 = 0 ∧ ρSeq 0 2 0 = 0 := by rw [hseq0]; simp [ρ₀]
  have h0_sub : ∀ i : Fin 3, ρSeq 0 i 0 ∈ Set.Icc (0 : ℝ) (5 / 2) := by
    intro i; fin_cases i <;> simp [h0_vals] <;> norm_num
  have h1_vals : ρSeq 1 0 0 = 17 / 10 ∧ ρSeq 1 1 0 = 3 / 10 ∧ ρSeq 1 2 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hseq_succ 0, hrow0_step h0_sub]
    · change ρSeq 0 0 0 - (1 / 4 : ℝ) * (Q (ρSeq 0 0 0) - Q (ρSeq 0 2 0)) = 17 / 10
      rw [h0_vals.1, h0_vals.2.2]; norm_num [Q, hughesFundamentalFlux_def, hughesSpeed_def]
    · change ρSeq 0 1 0 - (1 / 4 : ℝ) * (Q (ρSeq 0 1 0) - Q (ρSeq 0 0 0)) = 3 / 10
      rw [h0_vals.2.1, h0_vals.1]; norm_num [Q, hughesFundamentalFlux_def, hughesSpeed_def]
    · change ρSeq 0 2 0 - (1 / 4 : ℝ) * (Q (ρSeq 0 2 0) - Q (ρSeq 0 1 0)) = 0
      rw [h0_vals.2.2, h0_vals.2.1]; norm_num [Q, hughesFundamentalFlux_def, hughesSpeed_def]
  have h1_sub : ∀ i : Fin 3, ρSeq 1 i 0 ∈ Set.Icc (0 : ℝ) (5 / 2) := by
    intro i; fin_cases i <;> simp [h1_vals] <;> norm_num
  have h2_vals :
      ρSeq 2 0 0 = 2839 / 2000 ∧ ρSeq 2 1 0 = 51 / 100 ∧ ρSeq 2 2 0 = 141 / 2000 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hseq_succ 1, hrow0_step h1_sub]
    · change ρSeq 1 0 0 - (1 / 4 : ℝ) * (Q (ρSeq 1 0 0) - Q (ρSeq 1 2 0)) = 2839 / 2000
      rw [h1_vals.1, h1_vals.2.2]; norm_num [Q, hughesFundamentalFlux_def, hughesSpeed_def]
    · change ρSeq 1 1 0 - (1 / 4 : ℝ) * (Q (ρSeq 1 1 0) - Q (ρSeq 1 0 0)) = 51 / 100
      rw [h1_vals.2.1, h1_vals.1]; norm_num [Q, hughesFundamentalFlux_def, hughesSpeed_def]
    · change ρSeq 1 2 0 - (1 / 4 : ℝ) * (Q (ρSeq 1 2 0) - Q (ρSeq 1 1 0)) = 141 / 2000
      rw [h1_vals.2.2, h1_vals.2.1]; norm_num [Q, hughesFundamentalFlux_def, hughesSpeed_def]
  have h2_sub : ∀ i : Fin 3, ρSeq 2 i 0 ∈ Set.Icc (0 : ℝ) (5 / 2) := by
    intro i; fin_cases i <;> simp [h2_vals] <;> norm_num
  have h3_lt : ρSeq 3 0 0 < 2839 / 2000 := by
    rw [hseq_succ 2, hrow0_step h2_sub 0]
    change ρSeq 2 0 0 - (1 / 4 : ℝ) * (Q (ρSeq 2 0 0) - Q (ρSeq 2 2 0)) < 2839 / 2000
    rw [h2_vals.1, h2_vals.2.2]; norm_num [Q, hughesFundamentalFlux_def, hughesSpeed_def]
  let X : Matrix (Fin 6) (Fin 4) ℝ :=
    Matrix.of fun idx (m : Fin 4) ↦ (2 / 5 : ℝ) * flattenGrid2D (ρSeq m.1) idx
  let grid : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun idx ↦
    let ij := (finProdFinEquiv (m := 3) (n := 2)).symm idx
    WithLp.toLp 2 ![(ij.1 : ℝ), (ij.2 : ℝ)]
  have hX_nn : ∀ (idx : Fin 6) (m : Fin 4), 0 ≤ X idx m := fun idx m ↦
    mul_nonneg (by norm_num) (hρ_Icc m.1 _ _).1
  have hX_sum : ∀ m : Fin 4, ∑ idx : Fin 6, X idx m = 1 := fun m ↦ by
    simp only [X, Matrix.of_apply, ← Finset.mul_sum]
    rw [sum_flattenGrid2D (Nx := 3) (Ny := 2) (ρSeq m.1), hρ_sum m.1]; norm_num
  have hX_mass : IsMassNormalized X := isMassNormalized_iff.mpr hX_sum
  have hsymm0 : (finProdFinEquiv (m := 3) (n := 2)).symm (0 : Fin 6) = (0, 0) := by decide
  have hsymm2 : (finProdFinEquiv (m := 3) (n := 2)).symm (2 : Fin 6) = (1, 0) := by decide
  have hsymm4 : (finProdFinEquiv (m := 3) (n := 2)).symm (4 : Fin 6) = (2, 0) := by decide
  have hX0_anti : StrictAnti (fun m : Fin 4 ↦ X 0 m) := by
    have ha0 : X 0 0 = 4 / 5 := by simp [X, flattenGrid2D, hsymm0, h0_vals.1]; norm_num
    have ha1 : X 0 1 = 17 / 25 := by simp [X, flattenGrid2D, hsymm0, h1_vals.1]; norm_num
    have ha2 : X 0 2 = 2839 / 5000 := by simp [X, flattenGrid2D, hsymm0, h2_vals.1]; norm_num
    have ha3 : X 0 3 < 2839 / 5000 := by
      change (2 / 5 : ℝ) * ρSeq 3 0 0 < 2839 / 5000; linarith
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hab ⊢ <;>
      try { exact absurd hab (by decide) } <;> linarith
  have hX_inj : Function.Injective (fun m : Fin 4 ↦ WithLp.toLp 2 (fun idx ↦ X idx m)) :=
    fun a b hab ↦ hX0_anti.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) hab)
  have hrank_X : 3 ≤ X.rank := by
    let P : Matrix (Fin 3) (Fin 6) ℝ :=
      Matrix.of fun r idx ↦ if idx = ⟨2 * r.1, by omega⟩ then 1 else 0
    let R : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun m c ↦ if m.1 = c.1 then 1 else 0
    let M3 : Matrix (Fin 3) (Fin 3) ℝ := P * X * R
    have hM3_eq : M3 = Matrix.of
        ![![4 / 5, 17 / 25, 2839 / 5000], ![0, 3 / 25, 51 / 250], ![0, 0, 141 / 5000]] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [M3, P, R, X, Matrix.mul_apply, Fin.sum_univ_four, flattenGrid2D, hsymm0, hsymm2,
          hsymm4, h0_vals.1, h0_vals.2.1, h0_vals.2.2, h1_vals.1, h1_vals.2.1, h1_vals.2.2,
          h2_vals.1, h2_vals.2.1, h2_vals.2.2] <;> norm_num
    have hM3_surj : LinearMap.range M3.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]; intro b
      let z2 := (5000 / 141 : ℝ) * b 2
      let z1 := (25 / 3 : ℝ) * (b 1 - (51 / 250 : ℝ) * z2)
      let z0 := (5 / 4 : ℝ) * (b 0 - (17 / 25 : ℝ) * z1 - (2839 / 5000 : ℝ) * z2)
      refine ⟨![z0, z1, z2], ?_⟩; rw [hM3_eq]; ext r; fin_cases r <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, z0, z1, z2] <;> ring
    have hM3_rank : M3.rank = 3 := by
      change Module.finrank ℝ (LinearMap.range M3.mulVecLin) = 3; rw [hM3_surj, finrank_top]; simp
    have hle : M3.rank ≤ X.rank :=
      (Matrix.rank_mul_le_left _ R).trans (Matrix.rank_mul_le_right P X)
    omega
  have hcrank : 2 ≤ (centeredSnapshots X).rank := by
    have hr := rank_centeredSnapshots_add_one hX_mass (by decide : 0 < 4); omega
  obtain ⟨U, hU⟩ := exists_isLeftSingularBasis (centeredSnapshots X)
  refine ⟨X, grid, hX_nn, hX_mass, hX_inj, hcrank,
    ⟨U, hU, isMassNormalized_podReconstruct hX_mass hU (by decide),
      snapshotMass_podDecode hX_mass (by decide) hU (by decide) hcrank⟩, ?_⟩
  let xCloud : Fin 4 → EuclideanSpace ℝ (Fin 6) := fun m ↦ WithLp.toLp 2 (fun idx ↦ X idx m)
  refine ⟨posDef_dmAffinityMatrix zero_lt_one hX_inj, dmMarkovMatrix_row_sum 1 xCloud, ?_⟩
  intro C t Y ySeq yStar
  obtain ⟨S, hS⟩ := exists_isKNearestNeighbors (by decide : 2 ≤ 4) Y yStar
  have hb := isConvexWeights_knnKernelWeights (by decide : 0 < 2) Y yStar S
    (by norm_num : (0 : ℝ) < 1 / 10)
  let xHat := knnDecode X S (knnKernelWeights Y yStar S (1 / 10 : ℝ))
  have hxHat_nn : ∀ idx : Fin 6, 0 ≤ xHat idx := knnDecode_nonneg S hX_nn hb
  have hxHat_sum : ∑ idx : Fin 6, xHat idx = 1 := knnDecode_sum_eq_one X S hX_sum hb
  refine ⟨S, hS, hxHat_nn, (snapshotMass_def xHat).symm ▸ hxHat_sum,
    isProbabilityMeasure_gridMeasure grid hxHat_nn hxHat_sum,
    fun m ↦ ⟨isProbabilityMeasure_gridMeasure grid (fun idx ↦ hX_nn idx m) (hX_sum m),
      wasserstein1EDist_gridMeasure_ne_top grid (fun idx ↦ hX_nn idx m) (hX_sum m)
        hxHat_nn hxHat_sum⟩⟩

end Papers.arxiv_2510_17657

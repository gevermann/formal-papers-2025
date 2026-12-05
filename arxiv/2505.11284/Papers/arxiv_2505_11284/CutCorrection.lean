module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.Model

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 4 Cut-and-Correction Curves, Vertical Drifts, and Correction Lemma

Formalizes the cut-and-correction curve family (`main.tex:617–686`), exact vertical drift
identities (`\label{eq:errk}`, `\label{eq:errQ}`, `main.tex:707–748`), and **Lemma 4.1**
(`\label{lem:correction}`, `\label{eq:correction}`, `main.tex:694–748`) of `arXiv:2505.11284`:

- **Curves**: `Papers.«arxiv-2505.11284».cutPlanarCurve`,
  `Papers.«arxiv-2505.11284».rectPlanarCurve`, `Papers.«arxiv-2505.11284».cutRectPlanarCurve`,
  `Papers.«arxiv-2505.11284».cutRectSlope`, `Papers.«arxiv-2505.11284».cutRectHorizCurve`,
  Lipschitz/AC regularity, and `L²`-horizontality.
- **Drifts**: `Papers.«arxiv-2505.11284».cutDriftConst`, `Papers.«arxiv-2505.11284».rectDriftPoly`,
  and exact vertical drifts over `[0, 2]`, `[2, 3]`, and `[3, 7]`.
- **Correction lemma**: `Papers.«arxiv-2505.11284».existsUnique_correction_delta_ambient`,
  `Papers.«arxiv-2505.11284».not_exists_uniform_xi_competingCurve_modelManifoldOpens`, and
  `Papers.«arxiv-2505.11284».existsUnique_correction_delta_modelManifoldOpens`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Cut-and-Correction Planar and Horizontal Curves -/

/-- Planar cut curve `κ : [0, 2] → ℝ²` from `(0, 0)` through `(h, ρ)` to `(0, 2 * ρ)`. -/
def cutPlanarCurve (ρ h : ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then t • (h, ρ) else ((2 - t) * h, t * ρ)

/-- Clockwise boundary parameterization `σ : [0, 4] → ℝ²` of `[0, δ] × [ε, ε * (1 + δ)]`
starting and ending at `(0, ε)`. -/
def rectPlanarCurve (ε δ : ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (0, ε + t * (ε * δ)) else if t ≤ 2 then ((t - 1) * δ, ε * (1 + δ))
  else if t ≤ 3 then (δ, ε * (1 + δ) - (t - 2) * (ε * δ)) else ((4 - t) * δ, ε)

/-- Concatenated planar curve `κ * γ|_{[2ρ, ε]} * σ` parameterized on `[0, 7]`. -/
def cutRectPlanarCurve (ε ρ h δ : ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 2 then cutPlanarCurve ρ h t
  else if t ≤ 3 then (0, 2 * ρ + (t - 2) * (ε - 2 * ρ)) else rectPlanarCurve ε δ (t - 3)

theorem cutRectPlanarCurve_eq_piece0 {ε ρ h δ t : ℝ} (ht : t ≤ 1) :
    cutRectPlanarCurve ε ρ h δ t = (t * h, t * ρ) := by
  simp [cutRectPlanarCurve, cutPlanarCurve, ht, show t ≤ 2 by linarith, Prod.smul_mk]
theorem cutRectPlanarCurve_eq_piece1 {ε ρ h δ t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    cutRectPlanarCurve ε ρ h δ t = ((2 - t) * h, t * ρ) := by
  rcases ht1.eq_or_lt with rfl | hlt
  · rw [cutRectPlanarCurve_eq_piece0 le_rfl]; ext <;> ring
  · simp [cutRectPlanarCurve, cutPlanarCurve, ht2, hlt.not_ge]
theorem cutRectPlanarCurve_eq_piece2 {ε ρ h δ t : ℝ} (ht2 : 2 ≤ t) (ht3 : t ≤ 3) :
    cutRectPlanarCurve ε ρ h δ t = (0, 2 * ρ + (t - 2) * (ε - 2 * ρ)) := by
  rcases ht2.eq_or_lt with rfl | hlt
  · rw [cutRectPlanarCurve_eq_piece1 one_le_two le_rfl]; norm_num
  · simp [cutRectPlanarCurve, hlt.not_ge, ht3]
theorem cutRectPlanarCurve_eq_piece3 {ε ρ h δ t : ℝ} (ht3 : 3 ≤ t) (ht4 : t ≤ 4) :
    cutRectPlanarCurve ε ρ h δ t = (0, ε + (t - 3) * (ε * δ)) := by
  rcases ht3.eq_or_lt with rfl | hlt
  · rw [cutRectPlanarCurve_eq_piece2 (by norm_num) le_rfl]; ext <;> ring
  · simp [cutRectPlanarCurve, rectPlanarCurve, show ¬ t ≤ 2 by linarith, hlt.not_ge,
      show t - 3 ≤ 1 by linarith]
theorem cutRectPlanarCurve_eq_piece4 {ε ρ h δ t : ℝ} (ht4 : 4 ≤ t) (ht5 : t ≤ 5) :
    cutRectPlanarCurve ε ρ h δ t = ((t - 4) * δ, ε * (1 + δ)) := by
  rcases ht4.eq_or_lt with rfl | hlt
  · rw [cutRectPlanarCurve_eq_piece3 (by norm_num) le_rfl]; ext <;> ring
  · simp only [cutRectPlanarCurve, rectPlanarCurve, show ¬ t ≤ 2 by linarith,
      show ¬ t ≤ 3 by linarith, show ¬ t - 3 ≤ 1 by linarith, show t - 3 ≤ 2 by linarith,
      ↓reduceIte]; ext <;> ring
theorem cutRectPlanarCurve_eq_piece5 {ε ρ h δ t : ℝ} (ht5 : 5 ≤ t) (ht6 : t ≤ 6) :
    cutRectPlanarCurve ε ρ h δ t = (δ, ε * (1 + δ) - (t - 5) * (ε * δ)) := by
  rcases ht5.eq_or_lt with rfl | hlt
  · rw [cutRectPlanarCurve_eq_piece4 (by norm_num) le_rfl]; ext <;> ring
  · simp only [cutRectPlanarCurve, rectPlanarCurve, show ¬ t ≤ 2 by linarith,
      show ¬ t ≤ 3 by linarith, show ¬ t - 3 ≤ 1 by linarith, show ¬ t - 3 ≤ 2 by linarith,
      show t - 3 ≤ 3 by linarith, ↓reduceIte]; ext <;> ring
theorem cutRectPlanarCurve_eq_piece6 {ε ρ h δ t : ℝ} (ht6 : 6 ≤ t) :
    cutRectPlanarCurve ε ρ h δ t = ((7 - t) * δ, ε) := by
  rcases ht6.eq_or_lt with rfl | hlt
  · rw [cutRectPlanarCurve_eq_piece5 (by norm_num) le_rfl]; ext <;> ring
  · simp only [cutRectPlanarCurve, rectPlanarCurve, show ¬ t ≤ 2 by linarith,
      show ¬ t ≤ 3 by linarith, show ¬ t - 3 ≤ 1 by linarith, show ¬ t - 3 ≤ 2 by linarith,
      show ¬ t - 3 ≤ 3 by linarith, ↓reduceIte]; ext <;> ring
@[simp, grind =] theorem cutRectPlanarCurve_five (ε ρ h δ : ℝ) :
    cutRectPlanarCurve ε ρ h δ 5 = (δ, ε * (1 + δ)) := by
  rw [cutRectPlanarCurve_eq_piece4 (by norm_num) le_rfl]; ext <;> ring
@[simp, grind =] theorem cutRectPlanarCurve_seven (ε ρ h δ : ℝ) :
    cutRectPlanarCurve ε ρ h δ 7 = (0, ε) := by
  rw [cutRectPlanarCurve_eq_piece6 (by norm_num)]; ext <;> ring

/-- Piecewise-constant planar velocity control of `cutRectPlanarCurve` on `[0, 7]`. -/
def cutRectSlope (ε ρ h δ : ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (h, ρ) else if t ≤ 2 then (-h, ρ) else if t ≤ 3 then (0, ε - 2 * ρ)
  else if t ≤ 4 then (0, ε * δ) else if t ≤ 5 then (δ, 0)
  else if t ≤ 6 then (0, -(ε * δ)) else (-δ, 0)
theorem cutRectSlope_eq_piece0 {ε ρ h δ t : ℝ} (ht : t ≤ 1) :
    cutRectSlope ε ρ h δ t = (h, ρ) := by simp [cutRectSlope, ht]
theorem cutRectSlope_eq_piece1 {ε ρ h δ t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) :
    cutRectSlope ε ρ h δ t = (-h, ρ) := by simp [cutRectSlope, ht1.not_ge, ht2]
theorem cutRectSlope_eq_piece2 {ε ρ h δ t : ℝ} (ht2 : 2 < t) (ht3 : t ≤ 3) :
    cutRectSlope ε ρ h δ t = (0, ε - 2 * ρ) := by
  simp [cutRectSlope, show ¬ t ≤ 1 by linarith, ht2.not_ge, ht3]
theorem cutRectSlope_eq_piece3 {ε ρ h δ t : ℝ} (ht3 : 3 < t) (ht4 : t ≤ 4) :
    cutRectSlope ε ρ h δ t = (0, ε * δ) := by
  simp [cutRectSlope, show ¬ t ≤ 1 by linarith, show ¬ t ≤ 2 by linarith, ht3.not_ge, ht4]
theorem cutRectSlope_eq_piece4 {ε ρ h δ t : ℝ} (ht4 : 4 < t) (ht5 : t ≤ 5) :
    cutRectSlope ε ρ h δ t = (δ, 0) := by
  simp [cutRectSlope, show ¬ t ≤ 1 by linarith, show ¬ t ≤ 2 by linarith, show ¬ t ≤ 3 by linarith,
    ht4.not_ge, ht5]
theorem cutRectSlope_eq_piece5 {ε ρ h δ t : ℝ} (ht5 : 5 < t) (ht6 : t ≤ 6) :
    cutRectSlope ε ρ h δ t = (0, -(ε * δ)) := by
  simp [cutRectSlope, show ¬ t ≤ 1 by linarith, show ¬ t ≤ 2 by linarith, show ¬ t ≤ 3 by linarith,
    show ¬ t ≤ 4 by linarith, ht5.not_ge, ht6]
theorem cutRectSlope_eq_piece6 {ε ρ h δ t : ℝ} (ht6 : 6 < t) :
    cutRectSlope ε ρ h δ t = (-δ, 0) := by
  simp [cutRectSlope, show ¬ t ≤ 1 by linarith, show ¬ t ≤ 2 by linarith, show ¬ t ≤ 3 by linarith,
    show ¬ t ≤ 4 by linarith, show ¬ t ≤ 5 by linarith, ht6.not_ge]

private lemma norm_cutRectSlope_le (ε ρ h δ t : ℝ) :
    ‖cutRectSlope ε ρ h δ t‖ ≤ max (max |h| |ρ|) (max |ε - 2 * ρ| (max |ε * δ| |δ|)) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, cutRectSlope]
  split_ifs <;> simp only [abs_neg, abs_zero, max_le_iff] <;>
    exact ⟨by simp [le_max_iff, abs_nonneg], by simp [le_max_iff, abs_nonneg]⟩

private lemma ae_not_mem_finite {S : Set ℝ} (hS : S.Finite) : ∀ᵐ t ∂volume, t ∉ S := by
  rw [ae_iff, show {a | ¬a ∉ S} = S by ext; simp]; exact hS.measure_zero volume

/-- Any point in an open unit subinterval `(k, k + 1)` avoids `{0, 1, 2, 3, 4, 5, 6, 7}`. -/
theorem not_mem_cutRectNodes_of_sub_Ioo {k : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) : t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ) := by
  have hk : ∀ m : ℕ, t ≠ (m : ℝ) := fun m hm ↦ by
    subst hm; have : k < m := by exact_mod_cast ht.1
    have : m < k + 1 := by exact_mod_cast ht.2
    omega
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨by simpa using hk 0, by simpa using hk 1, by simpa using hk 2, by simpa using hk 3,
    by simpa using hk 4, by simpa using hk 5, by simpa using hk 6, by simpa using hk 7⟩

private lemma open_subinterval_of_cutRect {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 7) (hne : t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ)) :
    ∃ k : ℕ, k < 7 ∧ t ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  rcases hne with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr (lt_of_le_of_ne ht.2 h7),
    lt_of_le_of_ne (Nat.floor_le ht.1) (Ne.symm ?_), Nat.lt_floor_add_one t⟩
  have hk : ⌊t⌋₊ < 7 := (Nat.floor_lt ht.1).mpr (lt_of_le_of_ne ht.2 h7)
  rcases (by omega : ⌊t⌋₊ = 0 ∨ ⌊t⌋₊ = 1 ∨ ⌊t⌋₊ = 2 ∨ ⌊t⌋₊ = 3 ∨ ⌊t⌋₊ = 4 ∨ ⌊t⌋₊ = 5 ∨
    ⌊t⌋₊ = 6) with h | h | h | h | h | h | h <;> (rw [h]; norm_num; assumption)

/-- On each open unit subinterval `(k, k + 1)` (`k < 7`), `cutRectSlope` equals its value at
the midpoint `k + 1 / 2`. -/
theorem cutRectSlope_eq_mid {ε ρ h δ : ℝ} {k : ℕ} (hk : k < 7) {t : ℝ}
    (ht : t ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) :
    cutRectSlope ε ρ h δ t = cutRectSlope ε ρ h δ ((k : ℝ) + 1 / 2) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at ht ⊢
  · rw [cutRectSlope_eq_piece0 ht.2.le, cutRectSlope_eq_piece0 (by norm_num)]
  · rw [cutRectSlope_eq_piece1 ht.1 ht.2.le, cutRectSlope_eq_piece1 (by norm_num) (by norm_num)]
  · rw [cutRectSlope_eq_piece2 ht.1 ht.2.le, cutRectSlope_eq_piece2 (by norm_num) (by norm_num)]
  · rw [cutRectSlope_eq_piece3 ht.1 ht.2.le, cutRectSlope_eq_piece3 (by norm_num) (by norm_num)]
  · rw [cutRectSlope_eq_piece4 ht.1 ht.2.le, cutRectSlope_eq_piece4 (by norm_num) (by norm_num)]
  · rw [cutRectSlope_eq_piece5 ht.1 ht.2.le, cutRectSlope_eq_piece5 (by norm_num) (by norm_num)]
  · rw [cutRectSlope_eq_piece6 ht.1, cutRectSlope_eq_piece6 (by norm_num)]

private lemma cutRectPlanarCurve_eq_affine_nat {ε ρ h δ : ℝ} {k : ℕ} (hk : k < 7) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    cutRectPlanarCurve ε ρ h δ t =
      cutRectPlanarCurve ε ρ h δ k + (t - k) • cutRectSlope ε ρ h δ ((k : ℝ) + 1 / 2) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at ht ⊢
  · rw [cutRectPlanarCurve_eq_piece0 ht.2, cutRectPlanarCurve_eq_piece0 zero_le_one,
      cutRectSlope_eq_piece0 (by norm_num)]; ext <;> simp
  · rw [cutRectPlanarCurve_eq_piece1 ht.1 ht.2, cutRectPlanarCurve_eq_piece0 le_rfl,
      cutRectSlope_eq_piece1 (by norm_num) (by norm_num)]; ext <;> simp <;> ring
  · rw [cutRectPlanarCurve_eq_piece2 ht.1 ht.2, cutRectPlanarCurve_eq_piece1 one_le_two le_rfl,
      cutRectSlope_eq_piece2 (by norm_num) (by norm_num)]; ext <;> simp
  · rw [cutRectPlanarCurve_eq_piece3 ht.1 ht.2, cutRectPlanarCurve_eq_piece2 (by norm_num) le_rfl,
      cutRectSlope_eq_piece3 (by norm_num) (by norm_num)]; ext <;> simp; ring
  · rw [cutRectPlanarCurve_eq_piece4 ht.1 ht.2, cutRectPlanarCurve_eq_piece3 (by norm_num) le_rfl,
      cutRectSlope_eq_piece4 (by norm_num) (by norm_num)]; ext <;> simp; ring
  · rw [cutRectPlanarCurve_eq_piece5 ht.1 ht.2,
      cutRectSlope_eq_piece5 (by norm_num) (by norm_num)]; ext <;> simp; ring
  · rw [cutRectPlanarCurve_eq_piece6 ht.1, cutRectPlanarCurve_eq_piece5 (by norm_num) le_rfl,
      cutRectSlope_eq_piece6 (by norm_num)]; ext <;> simp <;> ring

/-- Under `0 < ε`, `0 ≤ ρ`, `2 * ρ ≤ ε`, `0 ≤ h < 1 / 2`, `0 ≤ δ < 1 / 2`, and `ε * (1 + δ) < 1`,
`cutRectPlanarCurve` stays in `modelBaseOpens = (-1/2, 1/2) × (-1, 1)` on `[0, 7]`. -/
theorem cutRectPlanarCurve_mem_modelBaseOpens {ε ρ h δ : ℝ}
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ ε) (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htop : ε * (1 + δ) < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 7) :
    cutRectPlanarCurve ε ρ h δ t ∈ modelBaseOpens := by
  rw [mem_modelBaseOpens_iff]; have hεd : 0 ≤ ε * δ := mul_nonneg hε.le hδ0
  have hbox : 0 ≤ (cutRectPlanarCurve ε ρ h δ t).1 ∧ (cutRectPlanarCurve ε ρ h δ t).1 ≤ max h δ ∧
      0 ≤ (cutRectPlanarCurve ε ρ h δ t).2 ∧ (cutRectPlanarCurve ε ρ h δ t).2 ≤ ε * (1 + δ) := by
    by_cases h1 : t ≤ 1
    · rw [cutRectPlanarCurve_eq_piece0 h1]
      exact ⟨by nlinarith [ht.1], (by nlinarith [ht.1] : t * h ≤ h).trans (le_max_left _ _),
        by nlinarith [ht.1], by nlinarith⟩
    · by_cases h2 : t ≤ 2
      · rw [cutRectPlanarCurve_eq_piece1 (le_of_not_ge h1) h2]
        exact ⟨by nlinarith, (by nlinarith : (2 - t) * h ≤ h).trans (le_max_left _ _),
          by nlinarith, by nlinarith⟩
      · by_cases h3 : t ≤ 3
        · rw [cutRectPlanarCurve_eq_piece2 (le_of_not_ge h2) h3]
          exact ⟨le_rfl, le_max_of_le_left hh0, by nlinarith, by nlinarith⟩
        · by_cases h4 : t ≤ 4
          · rw [cutRectPlanarCurve_eq_piece3 (le_of_not_ge h3) h4]
            exact ⟨le_rfl, le_max_of_le_left hh0, by nlinarith, by nlinarith⟩
          · by_cases h5 : t ≤ 5
            · rw [cutRectPlanarCurve_eq_piece4 (le_of_not_ge h4) h5]
              exact ⟨by nlinarith, (by nlinarith : (t - 4) * δ ≤ δ).trans (le_max_right _ _),
                by nlinarith, le_rfl⟩
            · by_cases h6 : t ≤ 6
              · rw [cutRectPlanarCurve_eq_piece5 (le_of_not_ge h5) h6]
                exact ⟨hδ0, le_max_right _ _, by nlinarith, by nlinarith⟩
              · rw [cutRectPlanarCurve_eq_piece6 (le_of_not_ge h6)]
                exact ⟨by nlinarith [ht.2], (by nlinarith : (7 - t) * δ ≤ δ).trans
                  (le_max_right _ _), hε.le, by linarith⟩
  exact ⟨⟨by linarith, lt_of_le_of_lt hbox.2.1 (max_lt hh hδ)⟩,
    ⟨by linarith, lt_of_le_of_lt hbox.2.2.2 htop⟩⟩

private lemma hasDerivAt_cutRectPlanarCurve_Ioo {ε ρ h δ t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 7) (hne : t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ)) :
    HasDerivAt (cutRectPlanarCurve ε ρ h δ) (cutRectSlope ε ρ h δ t) t := by
  obtain ⟨k, hk, htk⟩ := open_subinterval_of_cutRect ht hne; rw [cutRectSlope_eq_mid hk htk]
  set v := cutRectSlope ε ρ h δ ((k : ℝ) + 1 / 2)
  have hd : HasDerivAt (fun s : ℝ ↦ cutRectPlanarCurve ε ρ h δ k + (s - k) • v) v t := by
    simpa using (((hasDerivAt_id t).sub_const (k : ℝ)).smul_const v).const_add
      (cutRectPlanarCurve ε ρ h δ k)
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htk) fun s hs ↦
    cutRectPlanarCurve_eq_affine_nat hk ⟨hs.1.le, hs.2.le⟩)

/-- `cutRectPlanarCurve ε ρ h δ` is Lipschitz on `[0, 7]`. -/
theorem lipschitzOnWith_cutRectPlanarCurve (ε ρ h δ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (cutRectPlanarCurve ε ρ h δ) (Icc (0 : ℝ) 7) := by
  let K : ℝ≥0 := ⟨max (max |h| |ρ|) (max |ε - 2 * ρ| (max |ε * δ| |δ|)),
    le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))⟩
  have hrec : ∀ n : ℕ, n ≤ 7 → LipschitzOnWith K (cutRectPlanarCurve ε ρ h δ) (Icc (0 : ℝ) n) := by
    intro n; induction n with
    | zero =>
      intro _; rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
      rw [Nat.cast_zero] at hx hy
      obtain rfl : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
      simp
    | succ m ih =>
      intro hm; rw [Nat.cast_add, Nat.cast_one, lipschitzOnWith_iff_dist_le_mul]
      have h1 := lipschitzOnWith_iff_dist_le_mul.mp (ih (by omega))
      have h2 : ∀ t₁ ∈ Icc (m : ℝ) ((m : ℝ) + 1), ∀ t₂ ∈ Icc (m : ℝ) ((m : ℝ) + 1),
          dist (cutRectPlanarCurve ε ρ h δ t₁) (cutRectPlanarCurve ε ρ h δ t₂) ≤
            (K : ℝ) * dist t₁ t₂ := fun t₁ ht₁ t₂ ht₂ ↦ by
        rw [cutRectPlanarCurve_eq_affine_nat (by omega) ht₁,
          cutRectPlanarCurve_eq_affine_nat (by omega) ht₂, dist_eq_norm, add_sub_add_left_eq_sub,
          ← sub_smul, norm_smul, Real.norm_eq_abs, show (t₁ - m) - (t₂ - m) = t₁ - t₂ by ring,
          mul_comm, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_right (norm_cutRectSlope_le ε ρ h δ _) dist_nonneg
      intro x hx y hy; wlog hxy : x ≤ y generalizing x y
      · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
      by_cases hym : y ≤ (m : ℝ)
      · exact h1 x ⟨hx.1, hym.trans' hxy⟩ y ⟨hx.1.trans hxy, hym⟩
      · by_cases hmx : (m : ℝ) ≤ x
        · exact h2 x ⟨hmx, hx.2⟩ y ⟨hmx.trans hxy, hy.2⟩
        · have hxm : x ≤ (m : ℝ) := le_of_not_ge hmx; have hmy : (m : ℝ) ≤ y := le_of_not_ge hym
          calc dist _ _ ≤ dist (cutRectPlanarCurve ε ρ h δ x) (cutRectPlanarCurve ε ρ h δ (m : ℝ)) +
                  dist (cutRectPlanarCurve ε ρ h δ (m : ℝ)) (cutRectPlanarCurve ε ρ h δ y) :=
                dist_triangle _ _ _
            _ ≤ (K : ℝ) * dist x (m : ℝ) + (K : ℝ) * dist (m : ℝ) y := add_le_add
                (h1 x ⟨hx.1, hxm⟩ (m : ℝ) ⟨by positivity, le_rfl⟩)
                (h2 (m : ℝ) ⟨le_rfl, by linarith⟩ y ⟨hmy, hy.2⟩)
            _ = (K : ℝ) * dist x y := by
                rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxm),
                  abs_of_nonpos (sub_nonpos.mpr hmy), abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  exact ⟨K, by simpa using hrec 7 le_rfl⟩

/-- `cutRectPlanarCurve ε ρ h δ` is continuous on `[0, 7]`. -/
theorem cutRectPlanarCurve_continuousOn_Icc (ε ρ h δ : ℝ) :
    ContinuousOn (cutRectPlanarCurve ε ρ h δ) (Icc (0 : ℝ) 7) :=
  (lipschitzOnWith_cutRectPlanarCurve ε ρ h δ).choose_spec.continuousOn

private def cutRectDriftIntegrand (b : ℕ) (ε ρ h δ : ℝ) (s : ℝ) : ℝ :=
  (deriv (cutRectPlanarCurve ε ρ h δ) s).2 *
    (cutRectPlanarCurve ε ρ h δ s).1 ^ 2 * (cutRectPlanarCurve ε ρ h δ s).2 ^ b

/-- Interval integrability on `[a, b]` from agreement on `(a, b)` with a continuous function. -/
theorem intervalIntegrable_of_eqOn_Ioo {f : ℝ → ℝ} (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (heq : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b := by
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢; refine hi.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (ae_not_mem_finite (Set.finite_singleton b))] with t ht htb
  exact (heq t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩).symm

/-- Equality of interval integrals on `[a, b]` from pointwise agreement on `(a, b)`. -/
theorem integral_eq_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : ∀ t ∈ Ioo a b, f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae'
    (by filter_upwards [ae_not_mem_finite (Set.finite_singleton b)] with t htb ht
        exact heq t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩)
    (by filter_upwards with _ ht; exact absurd (ht.1.trans_le ht.2) (not_lt.mpr hab))

/-- Restriction of interval integrability to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b : ℝ} (c d : ℝ)
    (hf : IntervalIntegrable f volume a b) (ha : a ≤ c) (hcd : c ≤ d) (hb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le (ha.trans (hcd.trans hb))]; exact Icc_subset_Icc ha hb)

private lemma cutRectDriftIntegrand_eq_of_Ioo_nat {b k : ℕ} (hk : k < 7) {ε ρ h δ t : ℝ}
    (ht : t ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) :
    cutRectDriftIntegrand b ε ρ h δ t = (cutRectSlope ε ρ h δ ((k : ℝ) + 1 / 2)).2 *
      (cutRectPlanarCurve ε ρ h δ t).1 ^ 2 * (cutRectPlanarCurve ε ρ h δ t).2 ^ b := by
  rw [cutRectDriftIntegrand, (hasDerivAt_cutRectPlanarCurve_Ioo
    ⟨le_trans (by positivity) ht.1.le, le_trans ht.2.le (by exact_mod_cast hk)⟩
    (not_mem_cutRectNodes_of_sub_Ioo ht)).deriv, cutRectSlope_eq_mid hk ht]

private lemma intervalIntegrable_cutRectDriftIntegrand (b : ℕ) (ε ρ h δ : ℝ) :
    IntervalIntegrable (cutRectDriftIntegrand b ε ρ h δ) volume 0 7 := by
  have hp : ∀ k : ℕ, k < 7 →
      IntervalIntegrable (cutRectDriftIntegrand b ε ρ h δ) volume (k : ℝ) ((k : ℝ) + 1) := by
    intro k hk
    have hk_sub : Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Icc (0 : ℝ) 7 :=
      Icc_subset_Icc (by positivity) (by exact_mod_cast hk)
    have hcont := (cutRectPlanarCurve_continuousOn_Icc ε ρ h δ).mono hk_sub
    exact intervalIntegrable_of_eqOn_Ioo (fun t ↦ (cutRectSlope ε ρ h δ ((k : ℝ) + 1 / 2)).2 *
        (cutRectPlanarCurve ε ρ h δ t).1 ^ 2 * (cutRectPlanarCurve ε ρ h δ t).2 ^ b)
      (by linarith) ((continuousOn_const.mul ((continuous_fst.comp_continuousOn hcont).pow 2)).mul
        ((continuous_snd.comp_continuousOn hcont).pow b))
      fun t ht ↦ cutRectDriftIntegrand_eq_of_Ioo_nat hk ht
  simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ ↦ (k : ℝ)) (n := 7)
    fun k hk ↦ by simpa [Nat.cast_add, Nat.cast_one] using hp k hk

/-- Unique horizontal lift `ω : [0, 7] → ℝ³` of `cutRectPlanarCurve ε ρ h δ` starting at
`(0, 0, 0)` in the frame `(X₁, X₂)` with `ψ = modelPsi b`. -/
def cutRectHorizCurve (b : ℕ) (ε ρ h δ : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  let p := cutRectPlanarCurve ε ρ h δ t
  (p.1, p.2, ∫ s in (0 : ℝ)..t,
    (deriv (cutRectPlanarCurve ε ρ h δ) s).2 *
      (cutRectPlanarCurve ε ρ h δ s).1 ^ 2 * (cutRectPlanarCurve ε ρ h δ s).2 ^ b)
@[simp, grind =] theorem cutRectHorizCurve_zero (b : ℕ) (ε ρ h δ : ℝ) :
    cutRectHorizCurve b ε ρ h δ 0 = (0, 0, 0) := by
  simp [cutRectHorizCurve, cutRectPlanarCurve_eq_piece0 zero_le_one]
theorem cutRectHorizCurve_zero_eq_modelGamma (b : ℕ) (ε ρ h δ : ℝ) :
    cutRectHorizCurve b ε ρ h δ 0 = modelGamma 0 := by simp [modelGamma_apply]
@[simp, grind =] theorem cutRectHorizCurve_fst (b : ℕ) (ε ρ h δ t : ℝ) :
    (cutRectHorizCurve b ε ρ h δ t).1 = (cutRectPlanarCurve ε ρ h δ t).1 := by rfl
@[simp, grind =] theorem cutRectHorizCurve_snd_fst (b : ℕ) (ε ρ h δ t : ℝ) :
    (cutRectHorizCurve b ε ρ h δ t).2.1 = (cutRectPlanarCurve ε ρ h δ t).2 := by rfl

/-- Domain containment of `cutRectHorizCurve b ε ρ h δ` in `modelManifoldOpens` on `[0, 7]`. -/
theorem cutRectHorizCurve_mem_modelManifoldOpens {b : ℕ} {ε ρ h δ : ℝ}
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ ε) (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htop : ε * (1 + δ) < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 7) :
    cutRectHorizCurve b ε ρ h δ t ∈ modelManifoldOpens := by
  rw [mem_cylinderOpens_iff]
  exact cutRectPlanarCurve_mem_modelBaseOpens hε hρ h2ρ hh0 hh hδ0 hδ htop ht

/-- `cutRectHorizCurve b ε ρ h δ` is Lipschitz on `[0, 7]`. -/
theorem lipschitzOnWith_cutRectHorizCurve (b : ℕ) (ε ρ h δ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (cutRectHorizCurve b ε ρ h δ) (Icc (0 : ℝ) 7) := by
  obtain ⟨Kp, hKp⟩ := lipschitzOnWith_cutRectPlanarCurve ε ρ h δ
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cutRectPlanarCurve_continuousOn_Icc ε ρ h δ)
  let Ms : ℝ := max (max |h| |ρ|) (max |ε - 2 * ρ| (max |ε * δ| |δ|))
  let Cz : ℝ := Ms * Cp ^ 2 * Cp ^ b
  have hMs_nn : 0 ≤ Ms := le_trans (abs_nonneg _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hCp_nn : 0 ≤ Cp := le_trans (norm_nonneg _) (hCp 0 ⟨by norm_num, by norm_num⟩)
  let Kz : ℝ≥0 := ⟨Cz, by positivity⟩
  refine ⟨max Kp Kz, lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hp12 : dist (cutRectPlanarCurve ε ρ h δ t₁) (cutRectPlanarCurve ε ρ h δ t₂) ≤
      (max Kp Kz : ℝ) * dist t₁ t₂ := ((lipschitzOnWith_iff_dist_le_mul.mp hKp) t₁ ht₁ t₂ ht₂).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left Kp Kz) dist_nonneg)
  have hint := intervalIntegrable_cutRectDriftIntegrand b ε ρ h δ
  have hz : dist (cutRectHorizCurve b ε ρ h δ t₁).2.2 (cutRectHorizCurve b ε ρ h δ t₂).2.2 ≤
      (max Kp Kz : ℝ) * dist t₁ t₂ := by
    rw [Real.dist_eq, show (cutRectHorizCurve b ε ρ h δ t₁).2.2 -
        (cutRectHorizCurve b ε ρ h δ t₂).2.2 = ∫ s in t₂..t₁, cutRectDriftIntegrand b ε ρ h δ s by
      exact intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_mono_Icc 0 t₁ hint le_rfl ht₁.1 ht₁.2)
        (intervalIntegrable_mono_Icc 0 t₂ hint le_rfl ht₂.1 ht₂.2), ← Real.norm_eq_abs]
    have hbd_ae : ∀ᵐ s, s ∈ Ι t₂ t₁ → ‖cutRectDriftIntegrand b ε ρ h δ s‖ ≤ Cz := by
      filter_upwards [ae_not_mem_finite (by simp : ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ).Finite)]
        with s hs hmem
      have hs07 : s ∈ Icc (0 : ℝ) 7 := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₂ ht₁)) hmem
      rw [cutRectDriftIntegrand, (hasDerivAt_cutRectPlanarCurve_Ioo hs07 hs).deriv,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
      have h1 : |(cutRectSlope ε ρ h δ s).2| ≤ Ms :=
        (le_max_right _ _).trans (by
          simpa only [Prod.norm_def, Real.norm_eq_abs] using norm_cutRectSlope_le ε ρ h δ s)
      have hxs : |(cutRectPlanarCurve ε ρ h δ s).1| ≤ Cp :=
        (le_max_left _ _).trans (by
          simpa only [Prod.norm_def, Real.norm_eq_abs] using hCp s hs07)
      have hys : |(cutRectPlanarCurve ε ρ h δ s).2| ≤ Cp :=
        (le_max_right _ _).trans (by
          simpa only [Prod.norm_def, Real.norm_eq_abs] using hCp s hs07)
      exact show _ ≤ Ms * Cp ^ 2 * Cp ^ b by gcongr
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbd_ae
    rw [← Real.dist_eq] at hnorm
    exact hnorm.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right Kp Kz) dist_nonneg)
  rw [Prod.dist_eq, Prod.dist_eq]
  have hp12' : max
      (dist (cutRectPlanarCurve ε ρ h δ t₁).1 (cutRectPlanarCurve ε ρ h δ t₂).1)
      (dist (cutRectPlanarCurve ε ρ h δ t₁).2 (cutRectPlanarCurve ε ρ h δ t₂).2) ≤
        (max Kp Kz : ℝ) * dist t₁ t₂ := by
    simpa only [Prod.dist_eq] using hp12
  exact max_le ((le_max_left _ _).trans hp12')
    (max_le ((le_max_right _ _).trans hp12') hz)

/-- `cutRectHorizCurve b ε ρ h δ` is absolutely continuous on `[0, 7]`. -/
theorem absolutelyContinuousOnInterval_cutRectHorizCurve (b : ℕ) (ε ρ h δ : ℝ) :
    AbsolutelyContinuousOnInterval (cutRectHorizCurve b ε ρ h δ) 0 7 := by
  obtain ⟨_, hK⟩ := lipschitzOnWith_cutRectHorizCurve b ε ρ h δ
  rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7)] at hK; exact hK.absolutelyContinuousOnInterval

/-- Derivative of `cutRectHorizCurve b ε ρ h δ` away from `{0, 1, 2, 3, 4, 5, 6, 7}`. -/
theorem hasDerivAt_cutRectHorizCurve_Ioo {b : ℕ} {ε ρ h δ t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 7) (hne : t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ)) :
    HasDerivAt (cutRectHorizCurve b ε ρ h δ)
      ((cutRectSlope ε ρ h δ t).1, (cutRectSlope ε ρ h δ t).2,
        (cutRectSlope ε ρ h δ t).2 * modelPsi b (cutRectHorizCurve b ε ρ h δ t)) t := by
  have hp_deriv := hasDerivAt_cutRectPlanarCurve_Ioo (ε := ε) (ρ := ρ) (h := h) (δ := δ) ht hne
  have hint := intervalIntegrable_mono_Icc 0 t (intervalIntegrable_cutRectDriftIntegrand b ε ρ h δ)
    le_rfl ht.1 ht.2
  obtain ⟨k, hk, htk⟩ := open_subinterval_of_cutRect ht hne
  have hcont := (cutRectPlanarCurve_continuousOn_Icc ε ρ h δ).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (Nat.cast_nonneg k)
      (show (k : ℝ) + 1 ≤ 7 by exact_mod_cast (by omega : k + 1 ≤ 7))))
  have hf_cont : ContinuousOn (cutRectDriftIntegrand b ε ρ h δ) (Ioo (k : ℝ) ((k : ℝ) + 1)) :=
    ((continuousOn_const.mul ((continuous_fst.comp_continuousOn hcont).pow 2)).mul
      ((continuous_snd.comp_continuousOn hcont).pow b)).congr fun s hs ↦
      cutRectDriftIntegrand_eq_of_Ioo_nat hk hs
  have h3_raw := intervalIntegral.integral_hasDerivAt_right hint
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t htk)
    (hf_cont.continuousAt (isOpen_Ioo.mem_nhds htk))
  rw [show cutRectDriftIntegrand b ε ρ h δ t =
      (cutRectSlope ε ρ h δ t).2 * modelPsi b (cutRectHorizCurve b ε ρ h δ t) by
    rw [cutRectDriftIntegrand, hp_deriv.deriv, modelPsi_apply, cutRectHorizCurve_fst,
      cutRectHorizCurve_snd_fst]; ring] at h3_raw
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp_deriv).prodMk
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp_deriv).prodMk h3_raw)
/-- `cutRectHorizCurve b ε ρ h δ` is an `L²`-horizontal curve on `[0, 7]` in ambient `ℝ³` (`⊤`). -/
theorem isL2HorizontalCurveOn_cutRectHorizCurve_top (b : ℕ) (ε ρ h δ : ℝ) :
    IsL2HorizontalCurveOn ⊤ (modelPsi b) (cutRectHorizCurve b ε ρ h δ) 0 7 := by
  have hmeas : Measurable (cutRectSlope ε ρ h δ) := by
    unfold cutRectSlope
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  rw [isL2HorizontalCurveOn_iff]
  refine ⟨cutRectSlope ε ρ h δ, isHorizontalCurveWithControlOn_iff.mpr
    ⟨by norm_num, fun _ _ ↦ by rw [mem_cylinderOpens_iff]; trivial,
      absolutelyContinuousOnInterval_cutRectHorizCurve b ε ρ h δ,
      MemLp.of_bound hmeas.aestronglyMeasurable _
        (Eventually.of_forall (norm_cutRectSlope_le ε ρ h δ)), ?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (ae_not_mem_finite (by simp : ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ).Finite))]
    with t ht hne
  rw [(hasDerivAt_cutRectHorizCurve_Ioo ht hne).deriv]; ext <;> simp [mul_comm]
/-- `cutRectHorizCurve b ε ρ h δ` is an `L²`-horizontal curve on `[0, 7]` inside
`modelManifoldOpens` under domain containment bounds. -/
theorem isL2HorizontalCurveOn_cutRectHorizCurve_modelBaseOpens {b : ℕ} {ε ρ h δ : ℝ}
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ ε) (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htop : ε * (1 + δ) < 1) :
    IsL2HorizontalCurveOn modelBaseOpens (modelPsi b) (cutRectHorizCurve b ε ρ h δ) 0 7 := by
  obtain ⟨u, hu⟩ :=
    isL2HorizontalCurveOn_iff.mp (isL2HorizontalCurveOn_cutRectHorizCurve_top b ε ρ h δ)
  rw [isHorizontalCurveWithControlOn_iff] at hu
  exact isL2HorizontalCurveOn_iff.mpr ⟨u, isHorizontalCurveWithControlOn_iff.mpr
    ⟨hu.1, fun _ ht ↦ cutRectHorizCurve_mem_modelManifoldOpens hε hρ h2ρ hh0 hh hδ0 hδ htop ht,
      hu.2.2⟩⟩

/-! ### Section 2: Exact Vertical Drift Formulas -/

/-- Positive geometric drift constant `C₁(b) = ∫₀¹ t^{2+b} dt + ∫₁² (2 - t)² t^b dt`. -/
def cutDriftConst (b : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, t ^ (2 + b)) + ∫ t in (1 : ℝ)..2, (2 - t) ^ 2 * t ^ b
/-- `cutDriftConst b > 0` for every `b : ℕ`. -/
theorem cutDriftConst_pos (b : ℕ) : 0 < cutDriftConst b := by
  rw [cutDriftConst, show ∫ t in (0 : ℝ)..1, t ^ (2 + b) = 1 / ((b : ℝ) + 3) by
    rw [integral_pow]; norm_num; ring]
  have h2 : 0 ≤ ∫ t in (1 : ℝ)..2, (2 - t) ^ 2 * t ^ b :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [ht.1]) b)
  linarith [show (0 : ℝ) < 1 / ((b : ℝ) + 3) by positivity]
/-- Polynomial factor `g_b(δ) = δ² ((1 + δ)^{b+1} - 1)` governing the rectangle correction. -/
def rectDriftPoly (b : ℕ) (δ : ℝ) : ℝ := δ ^ 2 * ((1 + δ) ^ (b + 1) - 1)
@[simp, grind =] theorem rectDriftPoly_apply (b : ℕ) (δ : ℝ) :
    rectDriftPoly b δ = δ ^ 2 * ((1 + δ) ^ (b + 1) - 1) := by rfl
/-- Bernoulli-type lower bound `(b + 1) * δ³ ≤ rectDriftPoly b δ` for `δ ≥ 0`. -/
theorem mul_cube_le_rectDriftPoly (b : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((b : ℝ) + 1) * δ ^ 3 ≤ rectDriftPoly b δ := by
  have hbern : 1 + ((b : ℝ) + 1) * δ ≤ (1 + δ) ^ (b + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (b + 1)
  rw [rectDriftPoly_apply]
  nlinarith [mul_le_mul_of_nonneg_left (show ((b : ℝ) + 1) * δ ≤ (1 + δ) ^ (b + 1) - 1 by linarith)
    (sq_nonneg δ)]
/-- `rectDriftPoly b` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_rectDriftPoly (b : ℕ) : StrictMonoOn (rectDriftPoly b) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy; rw [rectDriftPoly_apply, rectDriftPoly_apply]
  have hsq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx (by norm_num)
  have hpow : (1 + x) ^ (b + 1) < (1 + y) ^ (b + 1) :=
    pow_lt_pow_left₀ (by linarith) (by linarith [show (0 : ℝ) ≤ x from hx]) (Nat.succ_ne_zero b)
  have h1x : 1 ≤ (1 + x) ^ (b + 1) := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ x from hx])
  nlinarith [sq_nonneg x, sq_nonneg y]
/-- `rectDriftPoly b δ → +∞` as `δ → +∞`. -/
theorem tendsto_rectDriftPoly_atTop (b : ℕ) : Tendsto (rectDriftPoly b) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with δ hδ1
  have hcb : δ ≤ δ ^ 3 := by nlinarith [show 1 ≤ δ ^ 2 by nlinarith]
  have hb1 : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ b by positivity]
  exact (by nlinarith : δ ≤ ((b : ℝ) + 1) * δ ^ 3).trans (mul_cube_le_rectDriftPoly b (by linarith))
/-- For every `y > 0`, there is a unique `δ > 0` solving `rectDriftPoly b δ = y`. -/
theorem existsUnique_rectDriftPoly_eq (b : ℕ) {y : ℝ} (hy : 0 < y) :
    ∃! δ : ℝ, 0 < δ ∧ rectDriftPoly b δ = y := by
  have hcont : ContinuousOn (rectDriftPoly b) (Ici (0 : ℝ)) :=
    ((continuous_pow 2).mul
      (((continuous_const.add continuous_id).pow (b + 1)).sub continuous_const)).continuousOn
  have hiv := intermediate_value_Ioi hcont (tendsto_rectDriftPoly_atTop b)
  rw [show rectDriftPoly b 0 = 0 by simp] at hiv; obtain ⟨δ, hδ0, hδeq⟩ := hiv hy
  exact ⟨δ, ⟨hδ0, hδeq⟩, fun δ' ⟨hδ'0, hδ'eq⟩ ↦
    (strictMonoOn_rectDriftPoly b).injOn hδ'0.le hδ0.le (hδ'eq.trans hδeq.symm)⟩
/-- Exact vertical drift of the cut curve on `[0, 2]`. -/
theorem cutRectHorizCurve_two_snd_snd (b : ℕ) (ε ρ h δ : ℝ) :
    (cutRectHorizCurve b ε ρ h δ 2).2.2 = cutDriftConst b * h ^ 2 * ρ ^ (b + 1) := by
  have hint := intervalIntegrable_cutRectDriftIntegrand b ε ρ h δ
  have hd01 : ∫ s in (0 : ℝ)..1, cutRectDriftIntegrand b ε ρ h δ s =
      h ^ 2 * ρ ^ (b + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 + b) := by
    rw [integral_eq_of_eqOn_Ioo zero_le_one fun t ht ↦ ?_, intervalIntegral.integral_const_mul]
    rw [cutRectDriftIntegrand_eq_of_Ioo_nat (k := 0) (by omega) (by simpa using ht),
      cutRectPlanarCurve_eq_piece0 ht.2.le, cutRectSlope_eq_piece0 (by norm_num)]
    simp only [mul_pow, pow_add, pow_succ]; ring
  have hd12 : ∫ s in (1 : ℝ)..2, cutRectDriftIntegrand b ε ρ h δ s =
      h ^ 2 * ρ ^ (b + 1) * ∫ t in (1 : ℝ)..2, (2 - t) ^ 2 * t ^ b := by
    rw [integral_eq_of_eqOn_Ioo one_le_two fun t ht ↦ ?_, intervalIntegral.integral_const_mul]
    rw [cutRectDriftIntegrand_eq_of_Ioo_nat (k := 1) (by omega) (by norm_num; exact ht),
      cutRectPlanarCurve_eq_piece1 ht.1.le ht.2.le,
      cutRectSlope_eq_piece1 (by norm_num) (by norm_num)]
    simp only [mul_pow, pow_succ]; ring
  change ∫ s in (0 : ℝ)..2, cutRectDriftIntegrand b ε ρ h δ s = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc 0 1 hint le_rfl zero_le_one (by norm_num))
    (intervalIntegrable_mono_Icc 1 2 hint zero_le_one one_le_two (by norm_num)),
    hd01, hd12, cutDriftConst]; ring
private lemma cutRectDrift_zero_Ioo {b : ℕ} {ε ρ h δ : ℝ} (u v : ℝ) (huv : u ≤ v)
    (hz : ∀ t ∈ Ioo u v, cutRectDriftIntegrand b ε ρ h δ t = 0) :
    ∫ s in u..v, cutRectDriftIntegrand b ε ρ h δ s = 0 := by
  rw [integral_eq_of_eqOn_Ioo huv hz, intervalIntegral.integral_zero]
/-- The middle segment `[2, 3]` along the `x₂`-axis produces zero vertical drift. -/
theorem cutRectHorizCurve_three_snd_snd_eq_two (b : ℕ) (ε ρ h δ : ℝ) :
    (cutRectHorizCurve b ε ρ h δ 3).2.2 = (cutRectHorizCurve b ε ρ h δ 2).2.2 := by
  have hint := intervalIntegrable_cutRectDriftIntegrand b ε ρ h δ
  change ∫ s in (0 : ℝ)..3, cutRectDriftIntegrand b ε ρ h δ s =
    ∫ s in (0 : ℝ)..2, cutRectDriftIntegrand b ε ρ h δ s
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc 0 2 hint le_rfl (by norm_num) (by norm_num))
    (intervalIntegrable_mono_Icc 2 3 hint (by norm_num) (by norm_num) (by norm_num)),
    cutRectDrift_zero_Ioo 2 3 (by norm_num) fun t ht ↦ ?_, add_zero]
  rw [cutRectDriftIntegrand_eq_of_Ioo_nat (k := 2) (by omega) (by norm_num; exact ht),
    cutRectPlanarCurve_eq_piece2 ht.1.le ht.2.le]; simp
/-- Exact vertical drift of the clockwise rectangle over `[3, 7]`. -/
theorem cutRectHorizCurve_seven_sub_three_snd_snd (b : ℕ) (ε ρ h δ : ℝ) :
    (cutRectHorizCurve b ε ρ h δ 7).2.2 - (cutRectHorizCurve b ε ρ h δ 3).2.2 =
      -(ε ^ (b + 1) / ((b : ℝ) + 1)) * δ ^ 2 * ((1 + δ) ^ (b + 1) - 1) := by
  have hint := intervalIntegrable_cutRectDriftIntegrand b ε ρ h δ
  have h56_val : ∫ s in (5 : ℝ)..6, cutRectDriftIntegrand b ε ρ h δ s =
      -(ε ^ (b + 1) / ((b : ℝ) + 1)) * rectDriftPoly b δ := by
    let g : ℝ → ℝ := fun s ↦ (ε * (1 + δ) - (s - 5) * (ε * δ)) ^ (b + 1) / ((b : ℝ) + 1)
    let g' : ℝ → ℝ := fun s ↦ (-(ε * δ)) * (ε * (1 + δ) - (s - 5) * (ε * δ)) ^ b
    rw [integral_eq_of_eqOn_Ioo (by norm_num) (g := fun t ↦ δ ^ 2 * g' t) fun t ht ↦ by
      rw [cutRectDriftIntegrand_eq_of_Ioo_nat (k := 5) (by omega) (by norm_num; exact ht),
        cutRectPlanarCurve_eq_piece5 ht.1.le ht.2.le,
        cutRectSlope_eq_piece5 (by norm_num) (by norm_num)]; dsimp [g']; ring,
      intervalIntegral.integral_const_mul]
    have hd : ∀ s ∈ uIcc (5 : ℝ) 6, HasDerivAt g (g' s) s := fun s _ ↦ by
      have hin : HasDerivAt (fun u : ℝ ↦ ε * (1 + δ) - (u - 5) * (ε * δ)) (-(ε * δ)) s := by
        simpa using (((hasDerivAt_id s).sub_const 5).mul_const (ε * δ)).const_sub (ε * (1 + δ))
      convert (hin.pow (b + 1)).div_const ((b : ℝ) + 1) using 1
      have hb0 : (b : ℝ) + 1 ≠ 0 := by positivity
      dsimp [g']; field_simp [hb0]; simp [Nat.cast_add, Nat.cast_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul ((continuous_const.sub ((continuous_id.sub continuous_const).mul
        continuous_const)).pow b)).continuousOn).intervalIntegrable)]
    dsimp [g]; rw [rectDriftPoly_apply, show ε * (1 + δ) - (6 - 5) * (ε * δ) = ε by ring,
      show ε * (1 + δ) - (5 - 5) * (ε * δ) = ε * (1 + δ) by ring, mul_pow]; ring
  have h34 := intervalIntegrable_mono_Icc 3 4 hint (by norm_num) (by norm_num) (by norm_num)
  have h45 := intervalIntegrable_mono_Icc 4 5 hint (by norm_num) (by norm_num) (by norm_num)
  have h56 := intervalIntegrable_mono_Icc 5 6 hint (by norm_num) (by norm_num) (by norm_num)
  have h67 := intervalIntegrable_mono_Icc 6 7 hint (by norm_num) (by norm_num) le_rfl
  change (∫ s in (0 : ℝ)..7, cutRectDriftIntegrand b ε ρ h δ s) -
      ∫ s in (0 : ℝ)..3, cutRectDriftIntegrand b ε ρ h δ s = _
  rw [intervalIntegral.integral_interval_sub_left hint
      (intervalIntegrable_mono_Icc 0 3 hint le_rfl (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals h34 (h45.trans (h56.trans h67)),
    ← intervalIntegral.integral_add_adjacent_intervals h45 (h56.trans h67),
    ← intervalIntegral.integral_add_adjacent_intervals h56 h67,
    cutRectDrift_zero_Ioo 3 4 (by norm_num) (fun t ht ↦ by
      rw [cutRectDriftIntegrand_eq_of_Ioo_nat (k := 3) (by omega) (by norm_num; exact ht),
        cutRectPlanarCurve_eq_piece3 ht.1.le ht.2.le]; simp),
    cutRectDrift_zero_Ioo 4 5 (by norm_num) (fun t ht ↦ by
      rw [cutRectDriftIntegrand_eq_of_Ioo_nat (k := 4) (by omega) (by norm_num; exact ht),
        cutRectSlope_eq_piece4 (by norm_num) (by norm_num)]; simp),
    h56_val,
    cutRectDrift_zero_Ioo 6 7 (by norm_num) (fun t ht ↦ by
      rw [cutRectDriftIntegrand_eq_of_Ioo_nat (k := 6) (by omega) (by norm_num; exact ht),
        cutRectSlope_eq_piece6 (by norm_num)]; simp),
    rectDriftPoly_apply]; ring
/-- Total vertical coordinate of `cutRectHorizCurve b ε ρ h δ` at `t = 7`. -/
theorem cutRectHorizCurve_seven_snd_snd (b : ℕ) (ε ρ h δ : ℝ) :
    (cutRectHorizCurve b ε ρ h δ 7).2.2 =
      cutDriftConst b * h ^ 2 * ρ ^ (b + 1) -
        (ε ^ (b + 1) / ((b : ℝ) + 1)) * δ ^ 2 * ((1 + δ) ^ (b + 1) - 1) := by
  linarith [cutRectHorizCurve_two_snd_snd b ε ρ h δ,
    cutRectHorizCurve_three_snd_snd_eq_two b ε ρ h δ,
    cutRectHorizCurve_seven_sub_three_snd_snd b ε ρ h δ]
/-- Characterization of when `cutRectHorizCurve b ε ρ h δ 7 = modelGamma ε`. -/
theorem cutRectHorizCurve_seven_eq_modelGamma_iff {b : ℕ} {ε ρ h δ : ℝ} (hε : ε ≠ 0) :
    cutRectHorizCurve b ε ρ h δ 7 = modelGamma ε ↔
      rectDriftPoly b δ = ((b : ℝ) + 1) * cutDriftConst b / ε ^ (b + 1) * h ^ 2 * ρ ^ (b + 1) := by
  rw [modelGamma_apply, Prod.ext_iff, Prod.ext_iff, cutRectHorizCurve_fst,
    cutRectHorizCurve_snd_fst, cutRectPlanarCurve_seven]
  simp only [true_and]
  rw [cutRectHorizCurve_seven_snd_snd, sub_eq_zero, mul_assoc (ε ^ (b + 1) / ((b : ℝ) + 1)),
    ← rectDriftPoly_apply]
  have hεp : ε ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) hε; have hb0 : (b : ℝ) + 1 ≠ 0 := by positivity
  constructor <;> intro heq <;> (field_simp [hεp, hb0] at heq ⊢; linarith)

/-! ### Section 3: Correction Lemma -/

/-- Unconditional ambient `ℝ³` correction lemma: for every `b : ℕ`, there exist `C > 0` and
`ξ > 0` such that for every `ε > 0` and `ρ, h ∈ (0, min ξ ε)`, there exists a unique `δ > 0`
making `cutRectHorizCurve b ε ρ h δ` an `L²`-competing curve for `modelGamma|_{[0, ε]}` in
`ℝ³` (`⊤`), with `δ ^ 3 ≤ (C / ε ^ (b + 1)) * h ^ 2 * ρ ^ (b + 1)`. -/
theorem existsUnique_correction_delta_ambient (b : ℕ) :
    ∃ C > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {ε ρ h : ℝ}, 0 < ε → ρ ∈ Ioo 0 (min ξ ε) → h ∈ Ioo 0 (min ξ ε) →
        (∃! δ : ℝ, 0 < δ ∧
          IsL2CompetingCurveFor ⊤ (modelPsi b) modelGamma 0 ε
            (cutRectHorizCurve b ε ρ h δ) 7) ∧
        (∀ {δ : ℝ}, 0 < δ →
          IsL2CompetingCurveFor ⊤ (modelPsi b) modelGamma 0 ε
            (cutRectHorizCurve b ε ρ h δ) 7 →
          δ ^ 3 ≤ (C / ε ^ (b + 1)) * h ^ 2 * ρ ^ (b + 1)) := by
  refine ⟨cutDriftConst b, cutDriftConst_pos b, 1, zero_lt_one, fun {ε ρ h} hε hρ hh ↦ ?_⟩
  let y : ℝ := ((b : ℝ) + 1) * cutDriftConst b / ε ^ (b + 1) * h ^ 2 * ρ ^ (b + 1)
  have hy : 0 < y := by have := cutDriftConst_pos b; have := hρ.1; have := hh.1; positivity
  obtain ⟨δ, ⟨hδ0, hδeq⟩, hδuniq⟩ := existsUnique_rectDriftPoly_eq b hy
  have hiff : ∀ δ' : ℝ,
      IsL2CompetingCurveFor ⊤ (modelPsi b) modelGamma 0 ε (cutRectHorizCurve b ε ρ h δ') 7 ↔
        rectDriftPoly b δ' = y := fun δ' ↦ by
    rw [isL2CompetingCurveFor_iff, cutRectHorizCurve_zero_eq_modelGamma]
    exact ⟨fun hcomp ↦ (cutRectHorizCurve_seven_eq_modelGamma_iff hε.ne').mp hcomp.2.2.2,
      fun heq ↦ ⟨by norm_num, isL2HorizontalCurveOn_cutRectHorizCurve_top b ε ρ h δ', rfl,
        (cutRectHorizCurve_seven_eq_modelGamma_iff hε.ne').mpr heq⟩⟩
  refine ⟨⟨δ, ⟨hδ0, (hiff δ).mpr hδeq⟩, fun δ' ⟨hδ'0, hδ'comp⟩ ↦
      hδuniq δ' ⟨hδ'0, (hiff δ').mp hδ'comp⟩⟩, fun {δ'} hδ'0 hδ'comp ↦ ?_⟩
  have hmc := mul_cube_le_rectDriftPoly b hδ'0.le; rw [(hiff δ').mp hδ'comp] at hmc
  have hb0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  exact ((le_div_iff₀' hb0).mpr hmc).trans_eq (by dsimp [y]; field_simp [hb0.ne'])
/-- Counterexample to an `ε`-independent `ξ > 0` keeping the `δ > 0` correction curve inside
`modelManifoldOpens` uniformly over `ε ∈ (0, 1)` and `ρ, h ∈ (0, min ξ ε)`. -/
theorem not_exists_uniform_xi_competingCurve_modelManifoldOpens (b : ℕ) :
    ¬ ∃ C > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {ε ρ h : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → ρ ∈ Ioo 0 (min ξ ε) → h ∈ Ioo 0 (min ξ ε) →
        ∃ δ > (0 : ℝ),
          IsL2CompetingCurveFor modelBaseOpens (modelPsi b) modelGamma 0 ε
            (cutRectHorizCurve b ε ρ h δ) 7 ∧
          cutRectHorizCurve b ε ρ h δ '' Icc (0 : ℝ) 7 ⊆
            (modelManifoldOpens : Set (ℝ × ℝ × ℝ)) ∧
          δ ^ 3 ≤ (C / ε ^ (b + 1)) * h ^ 2 * ρ ^ (b + 1) := by
  rintro ⟨_, _, ξ, hξ, hprop⟩
  let r : ℝ := (1 / 2 : ℝ) * min ξ (1 / 2)
  have hr_pos : 0 < r := by have : 0 < min ξ (1 / 2 : ℝ) := lt_min hξ (by norm_num); positivity
  let y₀ : ℝ := ((b : ℝ) + 1) * cutDriftConst b * r ^ (b + 3)
  have hy₀ : 0 < y₀ := by have := cutDriftConst_pos b; positivity
  obtain ⟨δ₀, ⟨hδ₀, hδ₀_eq⟩, _⟩ := existsUnique_rectDriftPoly_eq b hy₀
  let ε : ℝ := max (3 / 4 : ℝ) (1 / (1 + δ₀ / 2))
  have hε_gt_half : 1 / 2 < ε := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hε_pos : 0 < ε := by linarith
  have hε_lt_one : ε < 1 := max_lt (by norm_num) ((div_lt_one (by linarith)).mpr (by linarith))
  have hr_mem : r ∈ Ioo 0 (min ξ ε) := ⟨hr_pos, lt_min
    (by have : min ξ (1 / 2 : ℝ) ≤ ξ := min_le_left _ _; dsimp [r]; linarith)
    (by have : min ξ (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _; dsimp [r]; linarith)⟩
  obtain ⟨δ, hδ_pos, hcomp, him, _⟩ := hprop ⟨hε_pos, hε_lt_one⟩ hr_mem hr_mem
  have hlt_poly : rectDriftPoly b δ₀ < rectDriftPoly b δ := by
    rw [hδ₀_eq, (cutRectHorizCurve_seven_eq_modelGamma_iff hε_pos.ne').mp
      (isL2CompetingCurveFor_iff.mp hcomp).2.2.2,
      show ((b : ℝ) + 1) * cutDriftConst b / ε ^ (b + 1) * r ^ 2 * r ^ (b + 1) =
        y₀ / ε ^ (b + 1) by dsimp [y₀]; rw [show b + 3 = 2 + (b + 1) by omega, pow_add]; ring,
      lt_div_iff₀ (pow_pos hε_pos (b + 1))]
    exact mul_lt_of_lt_one_right hy₀ (pow_lt_one₀ hε_pos.le hε_lt_one (Nat.succ_ne_zero b))
  have hδ₀_lt_δ : δ₀ < δ := by
    by_contra hle; exact absurd hlt_poly (not_lt.mpr
      ((strictMonoOn_rectDriftPoly b).monotoneOn hδ_pos.le hδ₀.le (le_of_not_gt hle)))
  have h5_mem : cutRectHorizCurve b ε r r δ 5 ∈ modelManifoldOpens :=
    him ⟨5, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [mem_cylinderOpens_iff, mem_modelBaseOpens_iff, cutRectHorizCurve_snd_fst,
    cutRectPlanarCurve_five] at h5_mem
  have hden : 0 < 1 + δ₀ / 2 := by linarith
  have hmul : 1 ≤ ε * (1 + δ₀ / 2) :=
    (show (1 : ℝ) = (1 / (1 + δ₀ / 2)) * (1 + δ₀ / 2) by field_simp [hden.ne']).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hden.le)
  linarith [mul_lt_mul_of_pos_left (by linarith : 1 + δ₀ / 2 < 1 + δ) hε_pos, h5_mem.2.2]
/-- Sharp repaired `M`-valued correction lemma: for every `b : ℕ`, there exists `C > 0`
independent of `ε` such that for every `ε ∈ (0, 1)`, there exists `ξ > 0` such that for all
`ρ, h ∈ (0, min ξ ε)`, `2 * ρ < ε` and there exists a unique `δ > 0` making
`cutRectHorizCurve b ε ρ h δ` an `L²`-competing curve for `modelGamma|_{[0, ε]}` inside
`modelManifoldOpens`, with `0 < δ < ε`, `δ < 1 / 2`, `ε * (1 + δ) < 1`, and
`δ ^ 3 ≤ (C / ε ^ (b + 1)) * h ^ 2 * ρ ^ (b + 1)`. -/
theorem existsUnique_correction_delta_modelManifoldOpens (b : ℕ) :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → ∃ ξ > (0 : ℝ),
      ∀ {ρ h : ℝ}, ρ ∈ Ioo 0 (min ξ ε) → h ∈ Ioo 0 (min ξ ε) →
        2 * ρ < ε ∧
        (∃! δ : ℝ, 0 < δ ∧
          IsL2CompetingCurveFor modelBaseOpens (modelPsi b) modelGamma 0 ε
            (cutRectHorizCurve b ε ρ h δ) 7) ∧
        (∀ {δ : ℝ}, 0 < δ →
          IsL2CompetingCurveFor modelBaseOpens (modelPsi b) modelGamma 0 ε
            (cutRectHorizCurve b ε ρ h δ) 7 →
          δ < ε ∧ δ < 1 / 2 ∧ ε * (1 + δ) < 1 ∧
          (∀ t ∈ Icc (0 : ℝ) 7, cutRectHorizCurve b ε ρ h δ t ∈ modelManifoldOpens) ∧
          δ ^ 3 ≤ (C / ε ^ (b + 1)) * h ^ 2 * ρ ^ (b + 1)) := by
  refine ⟨cutDriftConst b, cutDriftConst_pos b, fun {ε} hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; let δmax : ℝ := min (min ε (1 / 2)) ((1 - ε) / ε)
  have hδmax_pos : 0 < δmax := lt_min (lt_min hε0 (by norm_num)) (div_pos (by linarith [hε.2]) hε0)
  let ξ : ℝ := min (min (ε / 2) (1 / 2)) ((1 / 2) * δmax ^ 3 * ε ^ (b + 1) / cutDriftConst b)
  have hξ_pos : 0 < ξ := by have := cutDriftConst_pos b; positivity
  refine ⟨ξ, hξ_pos, fun {ρ h} hρ hh ↦ ?_⟩
  have hρ_lt_ξ : ρ < ξ := lt_of_lt_of_le hρ.2 (min_le_left _ _)
  have hh_lt_ξ : h < ξ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hξ_eps : ξ ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hξ_half : ξ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h2ρ : 2 * ρ < ε := by linarith
  have hh_half : h < 1 / 2 := lt_of_lt_of_le hh_lt_ξ hξ_half
  have hδ_bd : ∀ {δ : ℝ}, 0 < δ → cutRectHorizCurve b ε ρ h δ 7 = modelGamma ε →
      δ ^ 3 ≤ (cutDriftConst b / ε ^ (b + 1)) * h ^ 2 * ρ ^ (b + 1) ∧ δ < δmax :=
    fun {δ} hδ0 h7 ↦ by
    have hmc := mul_cube_le_rectDriftPoly b hδ0.le
    rw [(cutRectHorizCurve_seven_eq_modelGamma_iff hε0.ne').mp h7] at hmc
    have hb0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hcube : δ ^ 3 ≤ (cutDriftConst b / ε ^ (b + 1)) * h ^ 2 * ρ ^ (b + 1) :=
      ((le_div_iff₀' hb0).mpr hmc).trans_eq (by field_simp [hb0.ne'])
    have hhr_lt : h ^ 2 * ρ ^ (b + 1) < ξ ^ (b + 3) :=
      (mul_lt_mul' (pow_lt_pow_left₀ hh_lt_ξ hh.1.le (by norm_num : 2 ≠ 0)).le
        (pow_lt_pow_left₀ hρ_lt_ξ hρ.1.le (Nat.succ_ne_zero b)) (pow_nonneg hρ.1.le _)
        (by positivity)).trans_eq (by rw [← pow_add, add_comm 2 (b + 1)])
    have hξ_pow : ξ ^ (b + 3) ≤ ξ := by
      simpa using pow_le_pow_of_le_one hξ_pos.le (by linarith : ξ ≤ 1) (by omega : 1 ≤ b + 3)
    have hC_pos : 0 < cutDriftConst b / ε ^ (b + 1) := div_pos (cutDriftConst_pos b) (pow_pos hε0 _)
    have hcube_lt : δ ^ 3 < δmax ^ 3 := calc
      δ ^ 3 ≤ (cutDriftConst b / ε ^ (b + 1)) * (h ^ 2 * ρ ^ (b + 1)) := by rwa [← mul_assoc]
      _ < (cutDriftConst b / ε ^ (b + 1)) * ξ ^ (b + 3) := mul_lt_mul_of_pos_left hhr_lt hC_pos
      _ ≤ (cutDriftConst b / ε ^ (b + 1)) * ξ := mul_le_mul_of_nonneg_left hξ_pow hC_pos.le
      _ ≤ (cutDriftConst b / ε ^ (b + 1)) * ((1 / 2) * δmax ^ 3 * ε ^ (b + 1) / cutDriftConst b) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = (1 / 2) * δmax ^ 3 := by
          field_simp [(cutDriftConst_pos b).ne', pow_ne_zero (b + 1) hε0.ne']
      _ < δmax ^ 3 := by linarith [pow_pos hδmax_pos 3]
    exact ⟨hcube, lt_of_pow_lt_pow_left₀ 3 hδmax_pos.le hcube_lt⟩
  have h_unpack : ∀ {δ : ℝ}, δ < δmax → δ < ε ∧ δ < 1 / 2 ∧ ε * (1 + δ) < 1 := fun {δ} hlt ↦ by
    have hle : δ < (1 - ε) / ε := lt_of_lt_of_le hlt (min_le_right _ _); rw [lt_div_iff₀ hε0] at hle
    exact ⟨lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _)),
      lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_right _ _)), by linarith⟩
  let y : ℝ := ((b : ℝ) + 1) * cutDriftConst b / ε ^ (b + 1) * h ^ 2 * ρ ^ (b + 1)
  have hy : 0 < y := by have := cutDriftConst_pos b; have := hρ.1; have := hh.1; positivity
  obtain ⟨δ₀, ⟨hδ₀_pos, hδ₀_eq⟩, hδ₀_uniq⟩ := existsUnique_rectDriftPoly_eq b hy
  have hδ₀_7 := (cutRectHorizCurve_seven_eq_modelGamma_iff hε0.ne').mpr hδ₀_eq
  obtain ⟨_, hδ₀_half, hδ₀_top⟩ := h_unpack (hδ_bd hδ₀_pos hδ₀_7).2
  refine ⟨h2ρ, ⟨δ₀, ⟨hδ₀_pos, isL2CompetingCurveFor_iff.mpr ⟨by norm_num,
      isL2HorizontalCurveOn_cutRectHorizCurve_modelBaseOpens hε0 hρ.1.le h2ρ.le hh.1.le hh_half
        hδ₀_pos.le hδ₀_half hδ₀_top,
      cutRectHorizCurve_zero_eq_modelGamma b ε ρ h δ₀, hδ₀_7⟩⟩, fun δ' ⟨hδ'0, hδ'comp⟩ ↦
        hδ₀_uniq δ' ⟨hδ'0, (cutRectHorizCurve_seven_eq_modelGamma_iff hε0.ne').mp
          (isL2CompetingCurveFor_iff.mp hδ'comp).2.2.2⟩⟩, fun {δ'} hδ'0 hδ'comp ↦ ?_⟩
  obtain ⟨hcube', hlt_max'⟩ := hδ_bd hδ'0 (isL2CompetingCurveFor_iff.mp hδ'comp).2.2.2
  obtain ⟨hδ'eps, hδ'half, hδ'top⟩ := h_unpack hlt_max'
  exact ⟨hδ'eps, hδ'half, hδ'top, fun t ht ↦ cutRectHorizCurve_mem_modelManifoldOpens hε0 hρ.1.le
    h2ρ.le hh.1.le hh_half hδ'0.le hδ'half hδ'top ht, hcube'⟩

end Papers.arxiv_2505_11284

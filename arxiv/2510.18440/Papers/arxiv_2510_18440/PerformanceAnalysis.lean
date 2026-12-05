module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bach Hung Luu, Samuel Harry Gardner, Sinh
   Cong Lam, Trong Minh Hoang, "Performance of Modified Fractional Frequency Reuse Algorithm in
   Random Ultra Dense Networks", arXiv:2510.18440 (v1), https://arxiv.org/abs/2510.18440.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18440.CoverageAnalysis

/-!
# Performance Analysis, Stretched Exponential Path Loss, and Non-Vacuity (Section 4, Figures 1–4)

This module formalizes the analytical performance model and parameter-monotonicity properties of
Section 4 and Figures 1–4 of `arXiv:2510.18440v1` (*Performance of Modified Fractional Frequency
Reuse Algorithm in Random Ultra Dense Networks*, Bach Hung Luu, Samuel Harry Gardner, Sinh Cong
Lam, and Trong Minh Hoang):

- **Sub-band interference coefficient (Figure 2, `simmode.pdf`):** `interferenceCoeff N Nu`,
  modeling the fraction of sub-bands occupied by interfering transmissions (`min (Nu / N) 1`).
- **Stretched exponential path loss (Section 4, Figures 1, 3, and 4):**
  `stretchedPathLoss α β r = exp (-α r^β)` for `r ≥ 0`, exact closed-form CEU probability
  `ceuClassProb_stretchedPathLoss_eq`, strict `< 1/2` bounds at `T = 1` (`0 dB`, Figure 1
  `ceudens.png`), strict monotonicity of desired-to-interferer path-loss isolation in `α` and `β`
  (`stretchedPathLoss_ratio_strictMono_alpha`, `stretchedPathLoss_ratio_strictMono_beta`,
  Figure 4 `Figure_10.PNG`), and strict antitonicity of the CEU probability in `α` and `β`
  (`ceuClassProb_stretchedPathLoss_strictAnti_alpha`,
  `ceuClassProb_stretchedPathLoss_strictAnti_beta`, clarifying the prose typo on line 140 of
  `manuscript.tex` against Figure 1).
- **Intended-domain joint non-vacuity witnesses:** both a fixed-scenario 3-channel exponential
  witness (`intended_domain_nonvacuity_witness`) and a full planar homogeneous Poisson Point
  Process witness (`planar_ppp_nonvacuity_witness`) exercising the genuine planar PPP distance
  law, Proposition 2, Proposition 3, and Equation 18 simultaneously.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18440

/-! ### Section 4 & Figure 2 (`simmode.pdf`): Sub-Band Interference Coefficient -/

/-- Sub-band interference coefficient `Intercoe` from the simulation flowchart (Figure 2,
`simmode.pdf`): equals `1` when the number of users `Nu` per base station is at least the number
of sub-bands `N`, and `Nu / N` otherwise. -/
noncomputable def interferenceCoeff (N Nu : ℝ) : ℝ :=
  if N ≤ Nu then 1 else Nu / N

/-- Defining equation for `interferenceCoeff`. -/
theorem interferenceCoeff_def (N Nu : ℝ) :
    interferenceCoeff N Nu = if N ≤ Nu then 1 else Nu / N := by
  rfl

/-- `interferenceCoeff N Nu = 1` whenever `N ≤ Nu` (saturated sub-band occupancy). -/
@[simp]
theorem interferenceCoeff_of_le {N Nu : ℝ} (h : N ≤ Nu) :
    interferenceCoeff N Nu = 1 := by
  simp [interferenceCoeff_def, h]

/-- `interferenceCoeff N Nu = Nu / N` whenever `Nu < N` (partial sub-band occupancy). -/
@[simp]
theorem interferenceCoeff_of_lt {N Nu : ℝ} (h : Nu < N) :
    interferenceCoeff N Nu = Nu / N := by
  simp [interferenceCoeff_def, not_le.mpr h]

/-- For `N > 0`, `interferenceCoeff N Nu = min (Nu / N) 1`. -/
theorem interferenceCoeff_eq_min {N Nu : ℝ} (hN : 0 < N) :
    interferenceCoeff N Nu = min (Nu / N) 1 := by
  rw [interferenceCoeff_def]
  split_ifs with h
  · exact (min_eq_right ((one_le_div hN).mpr h)).symm
  · exact (min_eq_left ((div_le_one hN).mpr (le_of_not_ge h))).symm

/-- For `N > 0` and `Nu ≥ 0`, `interferenceCoeff N Nu ∈ [0, 1]`. -/
theorem interferenceCoeff_bounds {N Nu : ℝ} (hN : 0 < N) (hNu : 0 ≤ Nu) :
    0 ≤ interferenceCoeff N Nu ∧ interferenceCoeff N Nu ≤ 1 := by
  rw [interferenceCoeff_eq_min hN]
  exact ⟨le_min (div_nonneg hNu hN.le) zero_le_one, min_le_right _ _⟩

/-- For `N > 0`, `interferenceCoeff N Nu` is monotone nondecreasing in the user count `Nu`. -/
theorem interferenceCoeff_mono {N Nu₁ Nu₂ : ℝ} (hN : 0 < N) (h : Nu₁ ≤ Nu₂) :
    interferenceCoeff N Nu₁ ≤ interferenceCoeff N Nu₂ := by
  rw [interferenceCoeff_eq_min hN, interferenceCoeff_eq_min hN]
  exact min_le_min_right 1 (div_le_div_of_nonneg_right h hN.le)

/-! ### Section 4 & Figures 1, 3, 4: Stretched Exponential Path Loss -/

/-- Stretched exponential path-loss function `L(r) = \exp(-\alpha r^\beta)` for `r ≥ 0` (and `0`
for `r < 0`), used throughout the numerical analysis of Section 4 and Figures 1–4. -/
noncomputable def stretchedPathLoss (α β r : ℝ) : ℝ :=
  if 0 ≤ r then Real.exp (-(α * r ^ β)) else 0

/-- Defining equation for `stretchedPathLoss`. -/
theorem stretchedPathLoss_def (α β r : ℝ) :
    stretchedPathLoss α β r = if 0 ≤ r then Real.exp (-(α * r ^ β)) else 0 := by
  rfl

/-- Evaluation of `stretchedPathLoss` at `r ≥ 0`. -/
@[simp]
theorem stretchedPathLoss_of_nonneg {α β r : ℝ} (hr : 0 ≤ r) :
    stretchedPathLoss α β r = Real.exp (-(α * r ^ β)) := by
  simp [stretchedPathLoss_def, hr]

/-- Positivity of `stretchedPathLoss` for all `r ≥ 0`. -/
theorem stretchedPathLoss_pos {α β r : ℝ} (hr : 0 ≤ r) :
    0 < stretchedPathLoss α β r := by
  rw [stretchedPathLoss_of_nonneg hr]
  exact Real.exp_pos _

/-- Measurability of `stretchedPathLoss α β`. -/
theorem measurable_stretchedPathLoss (α β : ℝ) :
    Measurable (stretchedPathLoss α β) := by
  have hrew : stretchedPathLoss α β = fun r ↦ if 0 ≤ r then Real.exp (-(α * r ^ β)) else 0 :=
    funext fun r ↦ stretchedPathLoss_def α β r
  rw [hrew]
  exact Measurable.ite (measurableSet_Ici : MeasurableSet {r : ℝ | 0 ≤ r})
    (Real.measurable_exp.comp ((measurable_const.mul (measurable_id.pow_const β)).neg))
    measurable_const

/-- For `α > 0` and `β > 0`, `stretchedPathLoss α β` is strictly decreasing on `[0, ∞)`. -/
theorem stretchedPathLoss_strictAntiOn_dist {α β r₁ r₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    stretchedPathLoss α β r₂ < stretchedPathLoss α β r₁ := by
  rw [stretchedPathLoss_of_nonneg (hr₁.trans h.le), stretchedPathLoss_of_nonneg hr₁]
  refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁ h hβ) hα

/-- For any `r > 0` and any exponent `β`, `stretchedPathLoss α β r` is strictly decreasing in the
attenuation parameter `α`. -/
theorem stretchedPathLoss_strictAnti_alpha {α₁ α₂ β r : ℝ}
    (hr : 0 < r) (hα : α₁ < α₂) :
    stretchedPathLoss α₂ β r < stretchedPathLoss α₁ β r := by
  rw [stretchedPathLoss_of_nonneg hr.le, stretchedPathLoss_of_nonneg hr.le]
  refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
  exact mul_lt_mul_of_pos_right hα (Real.rpow_pos_of_pos hr β)

/-- Closed-form scenario CEU probability under stretched exponential path loss:
`p_e(r_1, r_2) = T / (\exp(\alpha (r_2^\beta - r_1^\beta)) + T)` for `r_1, r_2 ≥ 0`. -/
theorem ceuClassProb_stretchedPathLoss_eq (α β : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (T : ℝ) :
    ceuClassProb (stretchedPathLoss α β) r₁ r₂ T =
      T / (Real.exp (α * (r₂ ^ β - r₁ ^ β)) + T) := by
  rw [ceuClassProb_def, stretchedPathLoss_of_nonneg hr₁, stretchedPathLoss_of_nonneg hr₂]
  have hpos : 0 < Real.exp (-(α * r₂ ^ β)) := Real.exp_pos _
  have hexp : Real.exp (-(α * r₁ ^ β)) =
      Real.exp (α * (r₂ ^ β - r₁ ^ β)) * Real.exp (-(α * r₂ ^ β)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    T * Real.exp (-(α * r₂ ^ β)) /
        (Real.exp (-(α * r₁ ^ β)) + T * Real.exp (-(α * r₂ ^ β)))
      = (T * Real.exp (-(α * r₂ ^ β))) /
          ((Real.exp (α * (r₂ ^ β - r₁ ^ β)) + T) * Real.exp (-(α * r₂ ^ β))) := by
        rw [hexp, add_mul]
    _ = T / (Real.exp (α * (r₂ ^ β - r₁ ^ β)) + T) :=
        mul_div_mul_right T (Real.exp (α * (r₂ ^ β - r₁ ^ β)) + T) hpos.ne'

/-- At `T = 1` (`0 dB`), under stretched exponential path loss with `α > 0`, `β > 0`, and
`0 ≤ r₁ < r₂`, the scenario CEU probability satisfies `p_e < 1 / 2`. -/
theorem ceuClassProb_stretchedPathLoss_one_lt_half {α β r₁ r₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    ceuClassProb (stretchedPathLoss α β) r₁ r₂ 1 < 1 / 2 := by
  rw [ceuClassProb_stretchedPathLoss_eq α β hr₁ (hr₁.trans h.le) 1]
  have hdiff : 0 < α * (r₂ ^ β - r₁ ^ β) :=
    mul_pos hα (sub_pos.mpr (Real.rpow_lt_rpow hr₁ h hβ))
  have hexp : 1 < Real.exp (α * (r₂ ^ β - r₁ ^ β)) := Real.one_lt_exp_iff.mpr hdiff
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- **Figure 1 (`ceudens.png`) Benchmark Bound (`T = 0 dB`):**
Under stretched exponential path loss with `α > 0` and `β > 0`, the unconditional CEU
classification probability satisfies `\overline{p}_e < 1 / 2` at `T = 1` (`0 dB`). -/
theorem overallCEUClassProb_stretchedPathLoss_one_lt_half {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    overallCEUClassProb lam (stretchedPathLoss α β) 1 < 1 / 2 := by
  let _ : IsProbabilityMeasure (jointNearestDistMeasure lam) :=
    isProbabilityMeasure_jointNearestDistMeasure hlam
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ceuClassProb (stretchedPathLoss α β) p.1 p.2 1) := by
    simp_rw [ceuClassProb_def]
    exact (measurable_const.mul ((measurable_stretchedPathLoss α β).comp measurable_snd)).div
      (((measurable_stretchedPathLoss α β).comp measurable_fst).add
        (measurable_const.mul ((measurable_stretchedPathLoss α β).comp measurable_snd)))
  have hlt_ae : ∀ᵐ p ∂jointNearestDistMeasure lam,
      ceuClassProb (stretchedPathLoss α β) p.1 p.2 1 < 1 / 2 := by
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp1, hp12⟩
    exact ceuClassProb_stretchedPathLoss_one_lt_half hα hβ hp1.le hp12
  have hle_ae : ∀ᵐ p ∂jointNearestDistMeasure lam,
      ‖ceuClassProb (stretchedPathLoss α β) p.1 p.2 1‖ ≤ 1 := by
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp1, hp12⟩
    have hL1 : 0 < stretchedPathLoss α β p.1 := stretchedPathLoss_pos hp1.le
    have hL2 : 0 < stretchedPathLoss α β p.2 := stretchedPathLoss_pos (hp1.trans hp12).le
    rw [Real.norm_of_nonneg (ceuClassProb_nonneg hL1 hL2.le zero_le_one)]
    exact (ceuClassProb_lt_one hL1 hL2.le zero_le_one).le
  have hint : Integrable (fun p : ℝ × ℝ ↦ ceuClassProb (stretchedPathLoss α β) p.1 p.2 1)
      (jointNearestDistMeasure lam) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 hle_ae
  rw [overallCEUClassProb_eq_integral_jointNearestDistMeasure hlam
    (measurable_stretchedPathLoss α β) (fun r hr ↦ stretchedPathLoss_pos hr.le) zero_le_one]
  let g : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) - ceuClassProb (stretchedPathLoss α β) p.1 p.2 1
  have hg_pos : ∀ᵐ p ∂jointNearestDistMeasure lam, 0 < g p :=
    hlt_ae.mono fun _ h ↦ sub_pos.mpr h
  have hg_nn : 0 ≤ᵐ[jointNearestDistMeasure lam] g := hg_pos.mono fun _ h ↦ h.le
  have hg_int : Integrable g (jointNearestDistMeasure lam) := (integrable_const _).sub hint
  have hsupp : (Function.support g : Set (ℝ × ℝ)) =ᵐ[jointNearestDistMeasure lam] Set.univ := by
    filter_upwards [hg_pos] with p hp
    simp only [Function.mem_support, mem_univ, iff_true]
    exact hp.ne'
  have hpos_int : 0 < ∫ p, g p ∂jointNearestDistMeasure lam := by
    rw [integral_pos_iff_support_of_nonneg_ae hg_nn hg_int, measure_congr hsupp, measure_univ]
    exact zero_lt_one
  have hsub_int : ∫ p, g p ∂jointNearestDistMeasure lam =
      1 / 2 - ∫ p, ceuClassProb (stretchedPathLoss α β) p.1 p.2 1
        ∂jointNearestDistMeasure lam := by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  linarith

/-- **Figure 4 (`Figure_10.PNG`) Attenuation Isolation Monotonicity in `α`:**
For any `β > 0` and distances `0 ≤ r₁ < rk`, the desired-to-interferer path-loss ratio
`L(r_1) / L(r_k)` is strictly increasing in the attenuation parameter `α`. -/
theorem stretchedPathLoss_ratio_strictMono_alpha {α₁ α₂ β r₁ rk : ℝ}
    (hβ : 0 < β) (hr₁ : 0 ≤ r₁) (h : r₁ < rk) (hα : α₁ < α₂) :
    stretchedPathLoss α₁ β r₁ / stretchedPathLoss α₁ β rk <
      stretchedPathLoss α₂ β r₁ / stretchedPathLoss α₂ β rk := by
  rw [stretchedPathLoss_of_nonneg hr₁, stretchedPathLoss_of_nonneg (hr₁.trans h.le),
    stretchedPathLoss_of_nonneg hr₁, stretchedPathLoss_of_nonneg (hr₁.trans h.le),
    ← Real.exp_sub, ← Real.exp_sub]
  refine Real.exp_lt_exp.mpr ?_
  have hdiff : 0 < rk ^ β - r₁ ^ β := sub_pos.mpr (Real.rpow_lt_rpow hr₁ h hβ)
  have hmul : α₁ * (rk ^ β - r₁ ^ β) < α₂ * (rk ^ β - r₁ ^ β) :=
    mul_lt_mul_of_pos_right hα hdiff
  linarith

private lemma rpow_sub_rpow_strictMono_exp {r₁ rk β₁ β₂ : ℝ}
    (hr₁ : 0 < r₁) (h : r₁ < rk) (hrk : 1 ≤ rk) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    rk ^ β₁ - r₁ ^ β₁ < rk ^ β₂ - r₁ ^ β₂ := by
  by_cases h1 : 1 ≤ r₁
  · have hδ : 0 < β₂ - β₁ := sub_pos.mpr hβ
    have hp1 : r₁ ^ β₁ < rk ^ β₁ := Real.rpow_lt_rpow hr₁.le h hβ₁
    have hp1_pos : 0 < r₁ ^ β₁ := Real.rpow_pos_of_pos hr₁ β₁
    have hδ_ge : 1 ≤ r₁ ^ (β₂ - β₁) := Real.one_le_rpow h1 hδ.le
    have hδ_lt : r₁ ^ (β₂ - β₁) < rk ^ (β₂ - β₁) := Real.rpow_lt_rpow hr₁.le h hδ
    have hrk_add : rk ^ β₁ * rk ^ (β₂ - β₁) = rk ^ β₂ := by
      rw [← Real.rpow_add (hr₁.trans h), add_sub_cancel]
    have hr₁_add : r₁ ^ β₁ * r₁ ^ (β₂ - β₁) = r₁ ^ β₂ := by
      rw [← Real.rpow_add hr₁, add_sub_cancel]
    have hmul : r₁ ^ β₁ * (r₁ ^ (β₂ - β₁) - 1) < rk ^ β₁ * (rk ^ (β₂ - β₁) - 1) := by
      nlinarith
    nlinarith
  · push Not at h1
    have hdec : r₁ ^ β₂ < r₁ ^ β₁ := Real.rpow_lt_rpow_of_exponent_gt hr₁ h1 hβ
    have hinc : rk ^ β₁ ≤ rk ^ β₂ := Real.rpow_le_rpow_of_exponent_le hrk hβ.le
    linarith

/-- **Figure 4 (`Figure_10.PNG`) Path-Loss Exponent Isolation Monotonicity in `β`:**
For `α > 0`, `0 < r₁ < rk` with `1 ≤ rk`, and `0 < β₁ < β₂`, the desired-to-interferer
path-loss ratio `L(r_1) / L(r_k)` is strictly increasing in the path-loss exponent `β`. -/
theorem stretchedPathLoss_ratio_strictMono_beta {α β₁ β₂ r₁ rk : ℝ}
    (hα : 0 < α) (hr₁ : 0 < r₁) (h : r₁ < rk) (hrk : 1 ≤ rk)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    stretchedPathLoss α β₁ r₁ / stretchedPathLoss α β₁ rk <
      stretchedPathLoss α β₂ r₁ / stretchedPathLoss α β₂ rk := by
  rw [stretchedPathLoss_of_nonneg hr₁.le, stretchedPathLoss_of_nonneg (hr₁.le.trans h.le),
    stretchedPathLoss_of_nonneg hr₁.le, stretchedPathLoss_of_nonneg (hr₁.le.trans h.le),
    ← Real.exp_sub, ← Real.exp_sub]
  refine Real.exp_lt_exp.mpr ?_
  have hsub := rpow_sub_rpow_strictMono_exp hr₁ h hrk hβ₁ hβ
  have hmul : α * (rk ^ β₁ - r₁ ^ β₁) < α * (rk ^ β₂ - r₁ ^ β₂) :=
    mul_lt_mul_of_pos_left hsub hα
  linarith

/-- **Strict Antitonicity of CEU Probability in `α`:**
Under stretched exponential path loss with `β > 0`, `T > 0`, and `0 ≤ r₁ < r₂`, the scenario CEU
classification probability `p_e` is strictly decreasing in the attenuation parameter `α`. -/
theorem ceuClassProb_stretchedPathLoss_strictAnti_alpha {α₁ α₂ β r₁ r₂ T : ℝ}
    (hβ : 0 < β) (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) (hT : 0 < T) (hα : α₁ < α₂) :
    ceuClassProb (stretchedPathLoss α₂ β) r₁ r₂ T <
      ceuClassProb (stretchedPathLoss α₁ β) r₁ r₂ T := by
  rw [ceuClassProb_stretchedPathLoss_eq α₂ β hr₁ (hr₁.trans h.le) T,
    ceuClassProb_stretchedPathLoss_eq α₁ β hr₁ (hr₁.trans h.le) T]
  have hdiff : 0 < r₂ ^ β - r₁ ^ β := sub_pos.mpr (Real.rpow_lt_rpow hr₁ h hβ)
  have hexp : Real.exp (α₁ * (r₂ ^ β - r₁ ^ β)) < Real.exp (α₂ * (r₂ ^ β - r₁ ^ β)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hα hdiff)
  have hd1 : 0 < Real.exp (α₁ * (r₂ ^ β - r₁ ^ β)) + T := by
    linarith [Real.exp_pos (α₁ * (r₂ ^ β - r₁ ^ β))]
  exact div_lt_div_of_pos_left hT hd1 (by linarith)

/-- **Strict Antitonicity of CEU Probability in `β` (Figure 1, `ceudens.png`):**
Under stretched exponential path loss with `α > 0`, `T > 0`, `0 < r₁ < r₂`, and `1 ≤ r₂`, the
scenario CEU probability `p_e` is strictly decreasing in `β > 0`. This formally corroborates
Figure 1 (`ceudens.png`) and clarifies the prose typo on line 140 of `manuscript.tex`. -/
theorem ceuClassProb_stretchedPathLoss_strictAnti_beta {α β₁ β₂ r₁ r₂ T : ℝ}
    (hα : 0 < α) (hr₁ : 0 < r₁) (h : r₁ < r₂) (hr₂ : 1 ≤ r₂)
    (hT : 0 < T) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    ceuClassProb (stretchedPathLoss α β₂) r₁ r₂ T <
      ceuClassProb (stretchedPathLoss α β₁) r₁ r₂ T := by
  rw [ceuClassProb_stretchedPathLoss_eq α β₂ hr₁.le (hr₁.le.trans h.le) T,
    ceuClassProb_stretchedPathLoss_eq α β₁ hr₁.le (hr₁.le.trans h.le) T]
  have hsub := rpow_sub_rpow_strictMono_exp hr₁ h hr₂ hβ₁ hβ
  have hexp : Real.exp (α * (r₂ ^ β₁ - r₁ ^ β₁)) < Real.exp (α * (r₂ ^ β₂ - r₁ ^ β₂)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hsub hα)
  have hd1 : 0 < Real.exp (α * (r₂ ^ β₁ - r₁ ^ β₁)) + T := by
    linarith [Real.exp_pos (α * (r₂ ^ β₁ - r₁ ^ β₁))]
  exact div_lt_div_of_pos_left hT hd1 (by linarith)

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

/-- **Fixed-Scenario Intended-Domain Joint Non-Vacuity Witness:**
Instantiates all fixed-scenario theorems (Equations 2–8, 11–19, Propositions 1 and 3, and
Section 4 stretched exponential path loss with paper parameters `a = 5`, `P = 1`, `α = 0.01`,
`β = 1.5`, `r₁ = 1`, `r₂ = 2`, `T = 1`, `T_hat = 1`, `I₀ = 1`) on the canonical 3-channel
independent unit-mean exponential probability space `(expMeasure 1)³`. -/
theorem intended_domain_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (g g₁ g₂ : Ω → ℝ),
      IsProbabilityMeasure P₀ ∧
      HasLaw g (expMeasure 1) P₀ ∧
      HasLaw g₁ (expMeasure 1) P₀ ∧
      HasLaw g₂ (expMeasure 1) P₀ ∧
      IndepFun g₁ g₂ P₀ ∧
      IndepFun g (fun ω ↦ (g₁ ω, g₂ ω)) P₀ ∧
      let L := stretchedPathLoss (1 / 100) (3 / 2)
      let r₁ : ℝ := 1
      let r₂ : ℝ := 2
      let a : ℝ := 5
      let P : ℝ := 1
      let T : ℝ := 1
      let T_hat : ℝ := 1
      let I₀ : ℝ := 1
      P₀.real {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} = ceuClassProb L r₁ r₂ T ∧
      P₀.real {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} ≠ T * L r₂ / (1 + T * L r₂) ∧
      (∫ ω, txPowerRV P a L r₁ r₂ T (g₁ ω) (g₂ ω) ∂P₀) = avgTxPower P a L r₁ r₂ T ∧
      coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ (fun _ ↦ I₀) =
        rayleighCoverageFormula a P L r₁ r₂ T T_hat I₀ ∧
      0 < coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ (fun _ ↦ I₀) ∧
      coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ (fun _ ↦ I₀) < 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ₂ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  let P₀ : Measure (ℝ × (ℝ × ℝ)) := (expMeasure 1).prod μ₂
  let g : ℝ × (ℝ × ℝ) → ℝ := Prod.fst
  let g₁ : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.1
  let g₂ : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.2
  have hg : HasLaw g (expMeasure 1) P₀ :=
    ⟨measurable_fst.aemeasurable, by simp [g, P₀, μ₂, Measure.map_fst_prod]⟩
  have h2_law : HasLaw (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2) μ₂ P₀ :=
    ⟨measurable_snd.aemeasurable, by simp [P₀, μ₂, Measure.map_snd_prod]⟩
  have hg₁ : HasLaw g₁ (expMeasure 1) P₀ := by
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
    rw [show g₁ = Prod.fst ∘ Prod.snd from rfl, ← Measure.map_map measurable_fst measurable_snd]
    simp [P₀, μ₂, Measure.map_snd_prod, Measure.map_fst_prod]
  have hg₂ : HasLaw g₂ (expMeasure 1) P₀ := by
    refine ⟨(measurable_snd.comp measurable_snd).aemeasurable, ?_⟩
    rw [show g₂ = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd]
    simp [P₀, μ₂, Measure.map_snd_prod]
  have hindep_g : IndepFun g (fun ω ↦ (g₁ ω, g₂ ω)) P₀ :=
    indepFun_prod_fst_snd (expMeasure 1) μ₂
  have hindep₁₂ : IndepFun g₁ g₂ P₀ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hg₁.aemeasurable hg₂.aemeasurable]
    rw [hg₁.map_eq, hg₂.map_eq]
    have hmap : P₀.map (fun ω ↦ (g₁ ω, g₂ ω)) = μ₂ := h2_law.map_eq
    simpa [μ₂] using hmap
  let L := stretchedPathLoss (1 / 100) (3 / 2)
  have hL₁ : 0 < L 1 := stretchedPathLoss_pos (by norm_num)
  have hL₂ : 0 < L 2 := stretchedPathLoss_pos (by norm_num)
  have hL₁_ne : L 1 ≠ 1 := by
    dsimp [L]
    rw [stretchedPathLoss_of_nonneg (by norm_num), Real.one_rpow, mul_one]
    exact ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hcov_eq := coverageProb_eq_rayleighCoverageFormula hg hg₁ hg₂ hindep₁₂ hindep_g
    (a := 5) (P := 1) (by norm_num) (by norm_num) hL₁ hL₂ (T := 1) (T_hat := 1) (I₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hpe_pos : 0 < ceuClassProb L 1 2 1 := ceuClassProb_pos hL₁ hL₂ (by norm_num)
  have hpc_pos : 0 < ccuClassProb L 1 2 1 := ccuClassProb_pos hL₁ hL₂.le (by norm_num)
  have hsum_pc_pe : ccuClassProb L 1 2 1 + ceuClassProb L 1 2 1 = 1 := by
    rw [add_comm, ceuClassProb_add_ccuClassProb (by positivity)]
  have hexp_c_lt : Real.exp (-(1 * 1 / (1 * L 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by norm_num) (by linarith)))
  have hexp_e_lt : Real.exp (-(1 * 1 / (5 * 1 * L 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by norm_num) (by linarith)))
  have hcov_pos : 0 < rayleighCoverageFormula 5 1 L 1 2 1 1 1 := by
    rw [rayleighCoverageFormula_def]
    exact add_pos (mul_pos hpc_pos (Real.exp_pos _)) (mul_pos hpe_pos (Real.exp_pos _))
  have hcov_lt : rayleighCoverageFormula 5 1 L 1 2 1 1 1 < 1 := by
    rw [rayleighCoverageFormula_def]
    nlinarith
  refine ⟨ℝ × (ℝ × ℝ), inferInstance, P₀, g, g₁, g₂, inferInstance, hg, hg₁, hg₂,
    hindep₁₂, hindep_g,
    measureReal_isCEUGainRatio_eq hg₁ hg₂ hindep₁₂ hL₁ hL₂ (by norm_num),
    measureReal_isCEUGainRatio_ne_printedEq5 hg₁ hg₂ hindep₁₂ hL₁ hL₂ one_pos hL₁_ne,
    integral_txPowerRV_eq_avgTxPower hg₁ hg₂ hindep₁₂ 1 5 hL₁ hL₂ (by norm_num),
    hcov_eq, hcov_eq ▸ hcov_pos, hcov_eq ▸ hcov_lt⟩

/-- **Planar Homogeneous PPP Intended-Domain Joint Non-Vacuity Witness:**
Constructs a genuine probability space carrying a homogeneous 2D base-station Poisson Point
Process `N` of unit intensity `1 • volume` on `Plane2D = EuclideanSpace ℝ (Fin 2)` together with
independent unit-mean exponential fading gains `g, g₁, g₂`, and jointly witnesses:
- the exact joint nearest- and second-nearest-base-station distance law (`Equation 1`),
- the unconditional planar PPP CEU classification probability (`Proposition 2`, strictly in
  `(0, 1/2)` at `T = 0 dB`),
- the unconditional planar PPP expected serving transmission power (`Proposition 3`), and
- the unconditional planar PPP Bayes' rule coverage decomposition (`Equation 18`). -/
theorem planar_ppp_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω)
      (N : Ω → Measure Plane2D) (g g₁ g₂ : Ω → ℝ),
      IsProbabilityMeasure P₀ ∧
      TauCeti.Probability.IsPoissonRandomMeasure P₀ N
        (((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure Plane2D)) ∧
      HasLaw g (expMeasure 1) P₀ ∧
      HasLaw g₁ (expMeasure 1) P₀ ∧
      HasLaw g₂ (expMeasure 1) P₀ ∧
      IndepFun g₁ g₂ P₀ ∧
      IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P₀ ∧
      HasLaw (fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal))
        (jointNearestDistMeasure 1) P₀ ∧
      let L := stretchedPathLoss (1 / 100) (3 / 2)
      let a : ℝ := 5
      let P : ℝ := 1
      let T : ℝ := 1
      let T_hat : ℝ := 1
      let I : Ω → ℝ := fun _ ↦ 1
      P₀.real {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} =
        overallCEUClassProb 1 L T ∧
      overallCEUClassProb 1 L T < 1 / 2 ∧
      (∫ ω, txPowerRV P a L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω) ∂P₀) =
        overallAvgTxPower P a 1 L T ∧
      overallCoverageProb P₀ N a P L T T_hat g g₁ g₂ I =
        overallCCUCondCoverageProb P₀ N P L T T_hat g g₁ g₂ I *
          overallCCUClassProb 1 L T +
        overallCEUCondCoverageProb P₀ N a P L T T_hat g g₁ g₂ I *
          overallCEUClassProb 1 L T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Λ : Measure Plane2D := ((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure Plane2D)
  let _ : SigmaFinite Λ := by
    have hΛ : Λ = (volume : Measure Plane2D) := by simp [Λ]
    rw [hΛ]; infer_instance
  let μN : Measure (Measure Plane2D) := Λ.poissonLaw
  let μF : Measure (ℝ × (ℝ × ℝ)) := (expMeasure 1).prod ((expMeasure 1).prod (expMeasure 1))
  let P₀ : Measure (Measure Plane2D × (ℝ × (ℝ × ℝ))) := μN.prod μF
  let N : Measure Plane2D × (ℝ × (ℝ × ℝ)) → Measure Plane2D := Prod.fst
  let g : Measure Plane2D × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.2.1
  let g₁ : Measure Plane2D × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.2.2.1
  let g₂ : Measure Plane2D × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.2.2.2
  have hN_law : TauCeti.Probability.IsPoissonRandomMeasure μN id Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hN_map : P₀.map N = μN := by simp [N, P₀, μF, Measure.map_fst_prod]
  have hN : TauCeti.Probability.IsPoissonRandomMeasure P₀ N Λ :=
    hN_law.of_identDistrib measurable_fst
      ⟨measurable_id.aemeasurable, measurable_fst.aemeasurable, by simp [hN_map]⟩
  have hF_map : P₀.map Prod.snd = μF := by simp [P₀, μN, Measure.map_snd_prod]
  have hg : HasLaw g (expMeasure 1) P₀ := by
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
    rw [show g = Prod.fst ∘ Prod.snd from rfl, ← Measure.map_map measurable_fst measurable_snd,
      hF_map]
    simp [μF, Measure.map_fst_prod]
  have h12_map : P₀.map (fun ω ↦ (g₁ ω, g₂ ω)) = (expMeasure 1).prod (expMeasure 1) := by
    rw [show (fun ω ↦ (g₁ ω, g₂ ω)) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd, hF_map]
    simp [μF, Measure.map_snd_prod]
  have h12_meas : Measurable (fun ω : Measure Plane2D × (ℝ × (ℝ × ℝ)) ↦ (g₁ ω, g₂ ω)) :=
    measurable_snd.comp measurable_snd
  have hg₁ : HasLaw g₁ (expMeasure 1) P₀ := by
    refine ⟨(measurable_fst.comp h12_meas).aemeasurable, ?_⟩
    rw [show g₁ = Prod.fst ∘ (fun ω ↦ (g₁ ω, g₂ ω)) from rfl,
      ← Measure.map_map measurable_fst h12_meas, h12_map]
    simp [Measure.map_fst_prod]
  have hg₂ : HasLaw g₂ (expMeasure 1) P₀ := by
    refine ⟨(measurable_snd.comp h12_meas).aemeasurable, ?_⟩
    rw [show g₂ = Prod.snd ∘ (fun ω ↦ (g₁ ω, g₂ ω)) from rfl,
      ← Measure.map_map measurable_snd h12_meas, h12_map]
    simp [Measure.map_snd_prod]
  have hindep₁₂ : IndepFun g₁ g₂ P₀ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hg₁.aemeasurable hg₂.aemeasurable,
      hg₁.map_eq, hg₂.map_eq]
    exact h12_map
  have hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P₀ :=
    (indepFun_prod_fst_snd μN μF).comp measurable_id measurable_snd
  let L := stretchedPathLoss (1 / 100) (3 / 2)
  have hL_meas : Measurable L := measurable_stretchedPathLoss _ _
  have hL_pos : ∀ r > 0, 0 < L r := fun r hr ↦ stretchedPathLoss_pos hr.le
  refine ⟨Measure Plane2D × (ℝ × (ℝ × ℝ)), inferInstance, P₀, N, g, g₁, g₂,
    inferInstance, hN, hg, hg₁, hg₂, hindep₁₂, hindepN,
    hasLaw_nearestBSDist_secondNearestBSDist hN one_pos,
    measureReal_overall_isCEUGainRatio_planar_ppp hN one_pos hg₁ hg₂ hindep₁₂ hindepN
      hL_meas hL_pos zero_le_one,
    overallCEUClassProb_stretchedPathLoss_one_lt_half one_pos (by norm_num) (by norm_num),
    integral_txPowerRV_planar_ppp_eq_overallAvgTxPower hN one_pos hg₁ hg₂ hindep₁₂ hindepN
      1 5 hL_meas hL_pos zero_le_one,
    overallCoverageProb_eq_cond_mul_classProb hN one_pos hg₁ hg₂ hindep₁₂ hindepN
      5 1 hL_meas hL_pos 1 zero_le_one⟩

end Papers.arxiv_2510_18440

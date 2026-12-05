module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "On the
   difference of the two initial logarithmic coefficients for Bazilevic class of univalent
   functions", arXiv:2504.09928, https://arxiv.org/abs/2504.09928v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Papers.arxiv_2504_09928.Realization

import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Upper and Lower Extremal Realizations in `IsBazilevic α`

Constructs the normalized Carathéodory kernels and corresponding Bazilevic integral realizations
attaining both sharp bounds on `‖logCoeff f 2‖ - ‖logCoeff f 1‖` across `IsBazilevic α` for every
`0 < α`, all proved under standard Lean axioms:
- Upper extremal: `upperExtremalH z = (1 + z ^ 2) / (1 - z ^ 2)` and
  `upperExtremalF α = bazilevicRealize α upperExtremalH`, satisfying `γ₁ = 0` and
  `γ₂ = 1 / (α + 2)`.
- Lower extremal: `lowerExtremalH α θ` (rational Carathéodory kernel with parameter
  `lowerExtremalRadius α = (α + 1) / √((α + 1)² + 1) ∈ (0, 1)`) and
  `lowerExtremalF α θ = bazilevicRealize α (lowerExtremalH α θ)`, satisfying
  `‖γ₁‖ = 1 / √((α + 1)² + 1)` and `γ₂ = 0` for all `0 < α`.

## Main declarations

- `Papers.arxiv_2504_09928.upperExtremalH`, `Papers.arxiv_2504_09928.upperExtremalF`,
  `Papers.arxiv_2504_09928.isBazilevic_upperExtremalF`,
  `Papers.arxiv_2504_09928.logCoeff_upperExtremalF_one`,
  `Papers.arxiv_2504_09928.logCoeff_upperExtremalF_two`.
- `Papers.arxiv_2504_09928.lowerExtremalRadius`, `Papers.arxiv_2504_09928.lowerExtremalH`,
  `Papers.arxiv_2504_09928.lowerExtremalF`,
  `Papers.arxiv_2504_09928.isBazilevic_lowerExtremalF`,
  `Papers.arxiv_2504_09928.logCoeff_lowerExtremalF_one`,
  `Papers.arxiv_2504_09928.norm_logCoeff_lowerExtremalF_one`,
  `Papers.arxiv_2504_09928.logCoeff_lowerExtremalF_two`.

## Source correspondence

Anchored to `arXiv:2504.09928v1` (`main.tex`):
- Lines 177–181 (`\label{eq7}` specialization `h(z) = (1 + z^2) / (1 - z^2)`): `upperExtremalH`,
  `upperExtremalF`, `logCoeff_upperExtremalF_one`, `logCoeff_upperExtremalF_two`.
- Lines 123–125 and 231–258 (repaired rational Carathéodory extremal for all `0 < α`):
  `lowerExtremalRadius`, `lowerExtremalH`, `lowerExtremalF`, `logCoeff_lowerExtremalF_one`,
  `norm_logCoeff_lowerExtremalF_one`, `logCoeff_lowerExtremalF_two`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on why `lowerExtremalF` replaces
the cubic polynomial ansatz of `main.tex` (lines 231–258) and
establishes sharpness of the lower bound for all `0 < α`.
-/

public section

namespace Papers.arxiv_2504_09928

open Complex Metric Set Filter Topology

/-! ### Shared Taylor coefficient helper and upper extremal realization -/

section UpperExtremal

private lemma differentiableOn_caratheodory {h : ℂ → ℂ} (hh : IsNormalizedCaratheodory h) :
    DifferentiableOn ℂ h (Metric.ball 0 1) :=
  (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hh).1).1

private lemma map_zero_caratheodory {h : ℂ → ℂ} (hh : IsNormalizedCaratheodory h) : h 0 = 1 :=
  (isNormalizedCaratheodory_iff.mp hh).2

private lemma deriv_one_two_of_mul_eq_poly {h : ℂ → ℂ} {c₁ c₂ d₁ d₂ : ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 1)
    (heq : (fun z ↦ h z * (1 + c₁ * z + c₂ * z ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 1 + d₁ * z + d₂ * z ^ 2) :
    deriv h 0 = d₁ - c₁ ∧
      iteratedDeriv 2 h 0 / 2 = d₂ - c₂ - c₁ * (d₁ - c₁) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh1 : DifferentiableOn ℂ (deriv h) (Metric.ball 0 1) := hh.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hD_deriv : ∀ z : ℂ,
      HasDerivAt (fun w : ℂ ↦ 1 + c₁ * w + c₂ * w ^ 2) (c₁ + 2 * c₂ * z) z := fun z ↦ by
    have h1 := ((hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_id' z).const_mul c₁)).fun_add
      ((hasDerivAt_pow 2 z).const_mul c₂)
    refine h1.congr_deriv ?_
    ring
  have hN_deriv : ∀ z : ℂ,
      HasDerivAt (fun w : ℂ ↦ 1 + d₁ * w + d₂ * w ^ 2) (d₁ + 2 * d₂ * z) z := fun z ↦ by
    have h1 := ((hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_id' z).const_mul d₁)).fun_add
      ((hasDerivAt_pow 2 z).const_mul d₂)
    refine h1.congr_deriv ?_
    ring
  have hderiv_ev : (fun z ↦ deriv h z * (1 + c₁ * z + c₂ * z ^ 2) +
      h z * (c₁ + 2 * c₂ * z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ d₁ + 2 * d₂ * z := by
    filter_upwards [isOpen_ball.mem_nhds h0, heq.eventuallyEq_nhds] with z hz hev
    exact (((hd hh z hz).fun_mul (hD_deriv z)).deriv.symm.trans hev.deriv_eq).trans
      (hN_deriv z).deriv
  have h1 : deriv h 0 = d₁ - c₁ := by
    have hs := hderiv_ev.self_of_nhds
    dsimp only at hs
    rw [hh0, mul_zero, zero_pow two_ne_zero, mul_zero, add_zero, add_zero, one_mul, mul_one] at hs
    linear_combination hs
  refine ⟨h1, ?_⟩
  have hD1_0 : HasDerivAt (fun w : ℂ ↦ 1 + c₁ * w + c₂ * w ^ 2) c₁ 0 := by
    simpa using hD_deriv 0
  have hD2_0 : HasDerivAt (fun w : ℂ ↦ c₁ + 2 * c₂ * w) (2 * c₂) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) c₁).fun_add
      ((hasDerivAt_id' (0 : ℂ)).const_mul (2 * c₂))
  have hN2_0 : HasDerivAt (fun w : ℂ ↦ d₁ + 2 * d₂ * w) (2 * d₂) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) d₁).fun_add
      ((hasDerivAt_id' (0 : ℂ)).const_mul (2 * d₂))
  have hl1 := (hd hh1 0 h0).fun_mul hD1_0
  have hl2 := (hd hh 0 h0).fun_mul hD2_0
  have h2 := ((hl1.fun_add hl2).deriv.symm.trans hderiv_ev.deriv_eq).trans hN2_0.deriv
  simp only [mul_zero, zero_pow two_ne_zero, add_zero, mul_one, hh0, one_mul] at h2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h1] at h2
  linear_combination h2 / 2

/-- Upper-bound Carathéodory extremal function `h(z) = (1 + z ^ 2) / (1 - z ^ 2)`. -/
noncomputable def upperExtremalH (z : ℂ) : ℂ := (1 + z ^ 2) / (1 - z ^ 2)

/-- Definitional formula for `upperExtremalH` as a function `ℂ → ℂ`. -/
theorem upperExtremalH_def : upperExtremalH = fun z ↦ (1 + z ^ 2) / (1 - z ^ 2) := by
  funext z
  rw [upperExtremalH]

/-- Pointwise evaluation formula for `upperExtremalH`. -/
@[simp, grind =]
theorem upperExtremalH_apply (z : ℂ) : upperExtremalH z = (1 + z ^ 2) / (1 - z ^ 2) := by
  rw [upperExtremalH]

/-- The upper extremal Carathéodory function `upperExtremalH` belongs to
`IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_upperExtremalH : IsNormalizedCaratheodory upperExtremalH := by
  refine isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨fun z ↦ z ^ 2, differentiableOn_id.pow 2, by simp, fun z hz ↦ ?_,
      fun z _ ↦ upperExtremalH_apply z⟩
  rw [norm_pow, sq]
  exact mul_le_of_le_one_left (norm_nonneg z) (mem_ball_zero_iff.mp hz).le

/-- Upper-bound extremal Bazilevic function `upperExtremalF α = bazilevicRealize α upperExtremalH`.
-/
noncomputable def upperExtremalF (α : ℝ) : ℂ → ℂ := bazilevicRealize α upperExtremalH

/-- Definitional formula for `upperExtremalF` as a function `ℝ → ℂ → ℂ`. -/
theorem upperExtremalF_def : upperExtremalF = fun α ↦ bazilevicRealize α upperExtremalH := by
  funext α
  rw [upperExtremalF]

/-- Pointwise evaluation formula for `upperExtremalF`. -/
@[simp, grind =]
theorem upperExtremalF_apply (α : ℝ) (z : ℂ) :
    upperExtremalF α z = bazilevicRealize α upperExtremalH z := by
  rw [upperExtremalF]

/-- For `0 < α`, `upperExtremalF α` belongs to `IsBazilevic α`. -/
theorem isBazilevic_upperExtremalF {α : ℝ} (hα : 0 < α) : IsBazilevic α (upperExtremalF α) := by
  rw [show upperExtremalF α = bazilevicRealize α upperExtremalH from
    funext (upperExtremalF_apply α)]
  exact isBazilevic_bazilevicRealize hα isNormalizedCaratheodory_upperExtremalH

private lemma deriv_one_two_upperExtremalH :
    deriv upperExtremalH 0 = 0 ∧ iteratedDeriv 2 upperExtremalH 0 / 2 = 2 := by
  have heq : (fun z ↦ upperExtremalH z * (1 + 0 * z + (-1) * z ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 1 + 0 * z + 1 * z ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hlt : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hden : 1 - z ^ 2 ≠ 0 := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    rw [upperExtremalH_apply, show (1 + 0 * z + (-1) * z ^ 2 : ℂ) = 1 - z ^ 2 by ring,
      div_mul_cancel₀ _ hden]
    ring
  have hpair := deriv_one_two_of_mul_eq_poly
    (differentiableOn_caratheodory isNormalizedCaratheodory_upperExtremalH)
    (map_zero_caratheodory isNormalizedCaratheodory_upperExtremalH) heq
  norm_num at hpair
  exact hpair

/-- First logarithmic coefficient of `upperExtremalF α`: `γ₁ = 0`. -/
theorem logCoeff_upperExtremalF_one {α : ℝ} (hα : 0 < α) :
    logCoeff (upperExtremalF α) 1 = 0 := by
  have hf := isBazilevic_upperExtremalF hα
  have heq : upperExtremalF α = bazilevicRealize α upperExtremalH :=
    funext (upperExtremalF_apply α)
  rw [hf.isNormalizedAnalytic.logCoeff_one, heq,
    coeff_two_bazilevicRealize hα isNormalizedCaratheodory_upperExtremalH,
    deriv_one_two_upperExtremalH.1]
  simp

/-- Second logarithmic coefficient of `upperExtremalF α`: `γ₂ = 1 / (α + 2)`. -/
theorem logCoeff_upperExtremalF_two {α : ℝ} (hα : 0 < α) :
    logCoeff (upperExtremalF α) 2 = 1 / ((α + 2 : ℝ) : ℂ) := by
  have hf := isBazilevic_upperExtremalF hα
  have heq : upperExtremalF α = bazilevicRealize α upperExtremalH :=
    funext (upperExtremalF_apply α)
  rw [hf.isNormalizedAnalytic.logCoeff_two, heq,
    coeff_two_bazilevicRealize hα isNormalizedCaratheodory_upperExtremalH,
    coeff_three_bazilevicRealize hα isNormalizedCaratheodory_upperExtremalH,
    deriv_one_two_upperExtremalH.1, deriv_one_two_upperExtremalH.2]
  have hα2 : ((α + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  field_simp [hα2]
  ring

end UpperExtremal

/-! ### Rational lower extremal realization for all `α > 0` -/

section LowerExtremal

/-- Extremal Möbius parameter `r(α) = (α + 1) / √((α + 1)² + 1)` used for the lower-bound
Carathéodory realization. -/
noncomputable def lowerExtremalRadius (α : ℝ) : ℝ :=
  (α + 1) / Real.sqrt ((α + 1) ^ 2 + 1)

/-- Definitional formula for `lowerExtremalRadius` as a function `ℝ → ℝ`. -/
theorem lowerExtremalRadius_def :
    lowerExtremalRadius = fun α : ℝ ↦ (α + 1) / Real.sqrt ((α + 1) ^ 2 + 1) := by
  funext α
  rw [lowerExtremalRadius]

/-- Pointwise evaluation formula for `lowerExtremalRadius`. -/
@[simp, grind =]
theorem lowerExtremalRadius_apply (α : ℝ) :
    lowerExtremalRadius α = (α + 1) / Real.sqrt ((α + 1) ^ 2 + 1) := by
  rw [lowerExtremalRadius]

private lemma lowerExtremalRadius_pos {α : ℝ} (hα : 0 < α) : 0 < lowerExtremalRadius α := by
  rw [lowerExtremalRadius_apply]
  exact div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))

private lemma lowerExtremalRadius_lt_one {α : ℝ} (hα : 0 < α) : lowerExtremalRadius α < 1 := by
  rw [lowerExtremalRadius_apply]
  have hsq_pos : 0 < Real.sqrt ((α + 1) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one hsq_pos]
  have hpow : (α + 1) ^ 2 < (Real.sqrt ((α + 1) ^ 2 + 1)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hsq_pos.le hpow

/-- Lower-bound rational Carathéodory extremal function valid for all `α > 0`. -/
noncomputable def lowerExtremalH (α θ : ℝ) (z : ℂ) : ℂ :=
  (1 - (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ 2) /
    (1 - 2 * (lowerExtremalRadius α : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * z) +
      (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ 2)

/-- Definitional formula for `lowerExtremalH α θ` as a function `ℂ → ℂ`. -/
theorem lowerExtremalH_def (α θ : ℝ) :
    lowerExtremalH α θ = fun z ↦
      (1 - (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ 2) /
        (1 - 2 * (lowerExtremalRadius α : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * z) +
          (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ 2) := by
  funext z
  rw [lowerExtremalH]

/-- Pointwise evaluation formula for `lowerExtremalH`. -/
@[simp, grind =]
theorem lowerExtremalH_apply (α θ : ℝ) (z : ℂ) :
    lowerExtremalH α θ z =
      (1 - (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ 2) /
        (1 - 2 * (lowerExtremalRadius α : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * z) +
          (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ 2) := by
  rw [lowerExtremalH]

private lemma lowerExtremalH_schwarz_repr {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    let r : ℝ := lowerExtremalRadius α
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let G : ℂ → ℂ := fun z ↦ (u * z) * (((r : ℂ) - u * z) / (1 - (r : ℂ) * (u * z)))
    DifferentiableOn ℂ G (Metric.ball 0 1) ∧ G 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ ‖z‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 - 2 * (r : ℂ) * (u * z) + (u * z) ^ 2 ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, lowerExtremalH α θ z = (1 + G z) / (1 - G z) := by
  intro r u G
  have hr_pos : 0 < r := lowerExtremalRadius_pos hα
  have hr_lt : r < 1 := lowerExtremalRadius_lt_one hα
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hmaps_rot : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp hz
  have hdiff_rot : DifferentiableOn ℂ (fun z : ℂ ↦ u * z) (Metric.ball 0 1) :=
    (differentiableOn_const u).mul differentiableOn_id
  let φ : ℂ → ℂ := fun w ↦ (w - (r : ℂ)) / (1 - starRingEnd ℂ (r : ℂ) * w)
  have hφ_maps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hr_norm
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hr_norm
  have hG_eq : G = fun z ↦ (u * z) * (-φ (u * z)) := funext fun z ↦ by
    dsimp [G, φ]
    rw [Complex.conj_ofReal]
    ring
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    rw [hG_eq]
    exact hdiff_rot.mul (hφ_diff.comp hdiff_rot hmaps_rot).neg
  have hG0 : G 0 = 0 := by simp [G]
  have hG_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ ‖z‖ := fun z hz ↦ by
    rw [hG_eq]
    dsimp only
    rw [norm_mul, norm_neg, norm_mul, hu_norm, one_mul]
    have hlt1 : ‖φ (u * z)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hmaps_rot hz))
    exact mul_le_of_le_one_right (norm_nonneg z) hlt1.le
  have hden_r : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (r : ℂ) * (u * z) ≠ 0 := fun z hz ↦ by
    have hlt1 : ‖(r : ℂ) * (u * z)‖ < 1 := by
      rw [norm_mul, norm_mul, hu_norm, one_mul]
      calc
        ‖(r : ℂ)‖ * ‖z‖ < 1 * 1 :=
          mul_lt_mul'' hr_norm (mem_ball_zero_iff.mp hz) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    exact (isUnit_one_sub_of_norm_lt_one hlt1).ne_zero
  have hden_G : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - G z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one
      ((hG_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero
  have hden_poly : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - 2 * (r : ℂ) * (u * z) + (u * z) ^ 2 ≠ 0 := fun z hz ↦ by
    have hden_rz := hden_r z hz
    have hfac : 1 - 2 * (r : ℂ) * (u * z) + (u * z) ^ 2 =
        (1 - G z) * (1 - (r : ℂ) * (u * z)) := by
      have hG_val : G z = (u * z) * ((r : ℂ) - u * z) / (1 - (r : ℂ) * (u * z)) := by
        dsimp [G]
        ring
      rw [hG_val, sub_mul, one_mul, div_mul_cancel₀ _ hden_rz]
      ring
    rw [hfac]
    exact mul_ne_zero (hden_G z hz) hden_rz
  refine ⟨hG_diff, hG0, hG_norm, hden_poly, fun z hz ↦ ?_⟩
  rw [lowerExtremalH_apply]
  change (1 - (u * z) ^ 2) / (1 - 2 * (r : ℂ) * (u * z) + (u * z) ^ 2) = (1 + G z) / (1 - G z)
  have hden_rz := hden_r z hz
  have hG_mul : G z * (1 - (r : ℂ) * (u * z)) = (u * z) * ((r : ℂ) - u * z) := by
    dsimp [G]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hden_rz]
  have h1p : (1 + G z) * (1 - (r : ℂ) * (u * z)) = 1 - (u * z) ^ 2 := by
    calc
      (1 + G z) * (1 - (r : ℂ) * (u * z))
          = (1 - (r : ℂ) * (u * z)) + G z * (1 - (r : ℂ) * (u * z)) := by ring
      _ = (1 - (r : ℂ) * (u * z)) + (u * z) * ((r : ℂ) - u * z) := by rw [hG_mul]
      _ = 1 - (u * z) ^ 2 := by ring
  have h1m : (1 - G z) * (1 - (r : ℂ) * (u * z)) =
      1 - 2 * (r : ℂ) * (u * z) + (u * z) ^ 2 := by
    calc
      (1 - G z) * (1 - (r : ℂ) * (u * z))
          = (1 - (r : ℂ) * (u * z)) - G z * (1 - (r : ℂ) * (u * z)) := by ring
      _ = (1 - (r : ℂ) * (u * z)) - (u * z) * ((r : ℂ) - u * z) := by rw [hG_mul]
      _ = 1 - 2 * (r : ℂ) * (u * z) + (u * z) ^ 2 := by ring
  rw [← h1p, ← h1m, mul_div_mul_right _ _ hden_rz]

/-- For `0 < α`, `lowerExtremalH α θ` belongs to `IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_lowerExtremalH {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    IsNormalizedCaratheodory (lowerExtremalH α θ) := by
  obtain ⟨hG_diff, hG0, hG_norm, _, h_eq⟩ := lowerExtremalH_schwarz_repr hα θ
  exact isNormalizedCaratheodory_iff_exists_schwarz.mpr ⟨_, hG_diff, hG0, hG_norm, h_eq⟩

/-- Lower-bound extremal Bazilevic function `lowerExtremalF α θ = bazilevicRealize α
(lowerExtremalH α θ)`. -/
noncomputable def lowerExtremalF (α θ : ℝ) : ℂ → ℂ := bazilevicRealize α (lowerExtremalH α θ)

/-- Definitional formula for `lowerExtremalF` as a function `ℝ → ℝ → ℂ → ℂ`. -/
theorem lowerExtremalF_def :
    lowerExtremalF = fun α θ ↦ bazilevicRealize α (lowerExtremalH α θ) := by
  funext α θ
  rw [lowerExtremalF]

/-- Pointwise evaluation formula for `lowerExtremalF`. -/
@[simp, grind =]
theorem lowerExtremalF_apply (α θ : ℝ) (z : ℂ) :
    lowerExtremalF α θ z = bazilevicRealize α (lowerExtremalH α θ) z := by
  rw [lowerExtremalF]

/-- For `0 < α`, `lowerExtremalF α θ` belongs to `IsBazilevic α`. -/
theorem isBazilevic_lowerExtremalF {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    IsBazilevic α (lowerExtremalF α θ) := by
  rw [show lowerExtremalF α θ = bazilevicRealize α (lowerExtremalH α θ) from
    funext (lowerExtremalF_apply α θ)]
  exact isBazilevic_bazilevicRealize hα (isNormalizedCaratheodory_lowerExtremalH hα θ)

private lemma deriv_one_two_lowerExtremalH {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    let r : ℂ := (lowerExtremalRadius α : ℂ)
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    deriv (lowerExtremalH α θ) 0 = 2 * r * u ∧
      iteratedDeriv 2 (lowerExtremalH α θ) 0 / 2 = (4 * r ^ 2 - 2) * u ^ 2 := by
  intro r u
  have hh := isNormalizedCaratheodory_lowerExtremalH hα θ
  obtain ⟨_, _, _, hden_poly, _⟩ := lowerExtremalH_schwarz_repr hα θ
  have heq : (fun z ↦ lowerExtremalH α θ z * (1 + (-2 * r * u) * z + u ^ 2 * z ^ 2)) =ᶠ[𝓝 0]
      fun z ↦ 1 + 0 * z + (-u ^ 2) * z ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hden := hden_poly z hz
    rw [lowerExtremalH_apply,
      show 1 + (-2 * r * u) * z + u ^ 2 * z ^ 2 =
        1 - 2 * r * (u * z) + (u * z) ^ 2 by dsimp [r, u]; ring,
      div_mul_cancel₀ _ hden]
    dsimp [u]
    ring
  obtain ⟨h1, h2⟩ := deriv_one_two_of_mul_eq_poly (differentiableOn_caratheodory hh)
    (map_zero_caratheodory hh) heq
  refine ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- First logarithmic coefficient of `lowerExtremalF α θ`. -/
theorem logCoeff_lowerExtremalF_one {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    logCoeff (lowerExtremalF α θ) 1 =
      Complex.exp ((θ : ℂ) * Complex.I) / (Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) := by
  have hf := isBazilevic_lowerExtremalF hα θ
  have hh := isNormalizedCaratheodory_lowerExtremalH hα θ
  have heq : lowerExtremalF α θ = bazilevicRealize α (lowerExtremalH α θ) :=
    funext (lowerExtremalF_apply α θ)
  rw [hf.isNormalizedAnalytic.logCoeff_one, heq, coeff_two_bazilevicRealize hα hh,
    (deriv_one_two_lowerExtremalH hα θ).1, lowerExtremalRadius_apply]
  have hα1 : (α : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : α + 1 ≠ 0)
  have hsq : (Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  push_cast
  field_simp [hα1, hsq]

/-- Modulus of the first logarithmic coefficient of `lowerExtremalF α θ`:
`‖γ₁‖ = 1 / √((α + 1)² + 1)`. -/
theorem norm_logCoeff_lowerExtremalF_one {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    ‖logCoeff (lowerExtremalF α θ) 1‖ = 1 / Real.sqrt ((α + 1) ^ 2 + 1) := by
  rw [logCoeff_lowerExtremalF_one hα θ, norm_div, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Second logarithmic coefficient of `lowerExtremalF α θ`: `γ₂ = 0`. -/
theorem logCoeff_lowerExtremalF_two {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    logCoeff (lowerExtremalF α θ) 2 = 0 := by
  have hf := isBazilevic_lowerExtremalF hα θ
  have hh := isNormalizedCaratheodory_lowerExtremalH hα θ
  have heq : lowerExtremalF α θ = bazilevicRealize α (lowerExtremalH α θ) :=
    funext (lowerExtremalF_apply α θ)
  rw [hf.isNormalizedAnalytic.logCoeff_two, heq, coeff_two_bazilevicRealize hα hh,
    coeff_three_bazilevicRealize hα hh, (deriv_one_two_lowerExtremalH hα θ).1,
    (deriv_one_two_lowerExtremalH hα θ).2, lowerExtremalRadius_apply]
  have hα1 : (α : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : α + 1 ≠ 0)
  have hα2 : (α : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : α + 2 ≠ 0)
  have hsq_pos : 0 < (α + 1) ^ 2 + 1 := by positivity
  have hsq : (Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hsq_pos)
  have hsq_eq : (Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) ^ 2 = ((α : ℂ) + 1) ^ 2 + 1 := by
    exact_mod_cast Real.sq_sqrt hsq_pos.le
  push_cast
  field_simp [hα1, hα2, hsq]
  rw [hsq_eq]
  ring

end LowerExtremal

end Papers.arxiv_2504_09928

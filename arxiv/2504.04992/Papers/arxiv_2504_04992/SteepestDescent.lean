module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Error bound for the asymptotic
   expansion of the Hartman-Watson integral", arXiv:2504.04992,
   https://arxiv.org/abs/2504.04992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04992.SaddlePoints

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Steepest-Descent Contour Parametrization for the Hartman–Watson Integral

This module constructs and analyzes the steepest-descent contour `ξ(τ)` for the Hartman–Watson
phase `hwPhase ρ` across all `ρ > 0`:

1. **Implicit curve parametrization**:
   - `phi y = sin y / (π - y)` is strictly increasing on `(0, π)` and maps `(0, π)` bijectively
     onto `(0, 1)` (`bijOn_phi`), with continuous strictly increasing inverse `phiInv`
     (`hasDerivAt_phiInv`).
   - For `ρ > 0` and `x > xStart ρ` (`xStart ρ = x₁` for `ρ < 1` and `0` for `1 ≤ ρ`),
     `psi ρ x = x / (ρ sinh x) ∈ (0, 1)`, and `steepestDescentY ρ x = phiInv (psi ρ x)` uniquely
     solves `Im hwPhase ρ (x + i y) = 0`.
2. **Phase parametrization along the contour**:
   - `tauOfX ρ x = Re hwPhase ρ (x + i steepestDescentY ρ x) - leadingExponent ρ` vanishes at
     `xStart ρ`, has strictly positive derivative `‖h'(ξ)‖^2 / Re h'(ξ)`, and maps
     `[xStart ρ, ∞)` bijectively onto `[0, ∞)` (`bijOn_tauOfX`) with inverse `steepestDescentX`.
   - `steepestDescentPath ρ τ` gives the unified steepest-descent contour `ξ(τ)` starting at
     `saddlePoint ρ` (`τ = 0`), satisfying `hwPhase ρ (ξ(τ)) = leadingExponent ρ + τ` and
     `ξ'(τ) = 1 / deriv (hwPhase ρ) (ξ(τ))` for `τ > 0`.

## Main declarations

- `phi`, `strictMonoOn_phi`, `bijOn_phi`, `phiInv`, `phiInv_mem_Ioo`, `phi_phiInv`, `phiInv_phi`,
  `strictMonoOn_phiInv`, `continuousOn_phiInv`, `hasDerivAt_phiInv`
- `xStart`, `psi`, `psi_mem_Ioo`, `steepestDescentY`, `steepestDescentY_mem_Ioo`,
  `steepestDescentY_spec`, `strictAntiOn_steepestDescentY`, `continuousOn_steepestDescentY`,
  `tendsto_steepestDescentY_atTop`
- `tauOfX`, `tauOfX_xStart`, `hasDerivAt_tauOfX`, `strictMonoOn_tauOfX`, `tendsto_tauOfX_atTop`,
  `bijOn_tauOfX`
- `steepestDescentX`, `steepestDescentX_spec`, `strictMonoOn_steepestDescentX`,
  `continuousOn_steepestDescentX`, `tendsto_steepestDescentX_atTop`
- `steepestDescentPath`, `steepestDescentPath_zero`, `hwPhase_steepestDescentPath`,
  `steepestDescentPath_quadrant`, `steepestDescentPath_one_sub_quadrant`,
  `deriv_hwPhase_steepestDescentPath_ne_zero`, `continuousOn_steepestDescentPath`,
  `hasDerivAt_steepestDescentPath`, `steepestDescentPath_re`, `steepestDescentPath_im`,
  `steepestDescentPath_one_sub_eq`

## Source correspondence

Formalizes Section 2 (`\label{HWint}` and steepest-descent contour `\mathcal{C}`) of Dan Pirjol,
*Error bound for the asymptotic expansion of the Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_04992

open Filter MeasureTheory Topology

@[expose] public section

/-! ### Section 1: Steepest-Descent Curve Parametrization -/

private lemma strictMonoOn_Ioo_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) : StrictMonoOn f (Set.Ioo a b) := by
  intro u hu v hv huv
  have hsub : Set.Icc u v ⊆ Set.Ioo a b := fun _ ht ↦ ⟨lt_of_lt_of_le hu.1 ht.1,
    lt_of_le_of_lt ht.2 hv.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' huv (hcont.mono hsub)
    (fun t ht ↦ hderiv t (hsub (Set.Ioo_subset_Icc_self ht)))
  have hvu : 0 < v - u := sub_pos.mpr huv
  rw [eq_div_iff hvu.ne'] at hslope
  linarith [show 0 < f v - f u from
    hslope ▸ mul_pos (hpos c (hsub (Set.Ioo_subset_Icc_self hc))) hvu]

private lemma strictAntiOn_Ioo_of_deriv_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioo a b, f' x < 0) : StrictAntiOn f (Set.Ioo a b) := by
  intro u hu v hv huv
  have hmono := strictMonoOn_Ioo_of_deriv_pos hcont.neg (fun x hx ↦ (hderiv x hx).neg)
    (fun x hx ↦ neg_pos.mpr (hneg x hx)) hu hv huv
  simp only [Pi.neg_apply, neg_lt_neg_iff] at hmono
  exact hmono

/-- Function `φ(y) = sin y / (π - y)` relating the imaginary and real parts along the
steepest-descent curve. -/
noncomputable def phi (y : ℝ) : ℝ :=
  Real.sin y / (Real.pi - y)

/-- Unfolding lemma for `phi`. -/
theorem phi_def (y : ℝ) : phi y = Real.sin y / (Real.pi - y) := rfl

private lemma hasDerivAt_phi {y : ℝ} (hy : y ≠ Real.pi) :
    HasDerivAt phi ((Real.sin y + (Real.pi - y) * Real.cos y) / (Real.pi - y) ^ 2) y := by
  have hden : Real.pi - y ≠ 0 := sub_ne_zero.mpr hy.symm
  convert (Real.hasDerivAt_sin y).div ((hasDerivAt_const y Real.pi).sub (hasDerivAt_id' y))
    hden using 1
  · ext t; rfl
  · simp only [Pi.sub_apply]; field_simp; ring

private lemma deriv_phi_pos {y : ℝ} (hy0 : 0 < y) (hypi : y < Real.pi) :
    0 < (Real.sin y + (Real.pi - y) * Real.cos y) / (Real.pi - y) ^ 2 := by
  set u : ℝ := Real.pi - y
  have hu0 : 0 < u := sub_pos.mpr hypi
  have hupi : u < Real.pi := sub_lt_self Real.pi hy0
  have hy_eq : y = Real.pi - u := by ring
  have hnum : Real.sin y + (Real.pi - y) * Real.cos y = Real.sin u - u * Real.cos u := by
    rw [hy_eq, Real.sin_pi_sub, Real.cos_pi_sub]
    ring
  rw [hnum]
  exact div_pos (sub_pos.mpr (mul_cos_lt_sin hu0 hupi)) (sq_pos_of_pos hu0)

/-- Strict monotonicity of `phi` on `(0, π)`. -/
theorem strictMonoOn_phi : StrictMonoOn phi (Set.Ioo 0 Real.pi) :=
  strictMonoOn_Ioo_of_deriv_pos
    (ContinuousOn.div Real.continuous_sin.continuousOn
      (continuousOn_const.sub continuousOn_id) fun _ hy ↦ sub_ne_zero.mpr hy.2.ne')
    (fun _ hy ↦ hasDerivAt_phi hy.2.ne)
    (fun _ hy ↦ deriv_phi_pos hy.1 hy.2)

private lemma phi_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 Real.pi) : phi y ∈ Set.Ioo 0 1 := by
  have hpi_sub : 0 < Real.pi - y := sub_pos.mpr hy.2
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hsin_lt : Real.sin y < Real.pi - y := by
    rw [← Real.sin_pi_sub]
    exact Real.sin_lt hpi_sub
  exact ⟨div_pos hsin_pos hpi_sub, (div_lt_one hpi_sub).mpr hsin_lt⟩

private lemma existsUnique_phi {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    ∃! y ∈ Set.Ioo 0 Real.pi, phi y = w := by
  set a : ℝ := min (Real.pi / 4) (w * Real.pi / 4)
  have ha0 : 0 < a := lt_min (by positivity) (by positivity [hw.1])
  have ha_pi4 : a ≤ Real.pi / 4 := min_le_left _ _
  have ha_w : a ≤ w * Real.pi / 4 := min_le_right _ _
  have ha_lt_pi : a < Real.pi := lt_of_le_of_lt ha_pi4 (by linarith [Real.pi_pos])
  have hpi_sub_a : Real.pi / 2 ≤ Real.pi - a := by linarith
  have hphi_a : phi a < w := by
    rw [phi_def]
    have h1 : Real.sin a / (Real.pi - a) ≤ a / (Real.pi / 2) :=
      div_le_div₀ ha0.le (Real.sin_le ha0.le) (by positivity) hpi_sub_a
    have h2 : a / (Real.pi / 2) ≤ (w * Real.pi / 4) / (Real.pi / 2) :=
      div_le_div_of_nonneg_right ha_w (by positivity)
    have h3 : (w * Real.pi / 4) / (Real.pi / 2) = w / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith [hw.1]
  set u : ℝ := min ((Real.pi - a) / 2) (Real.sqrt (1 - w))
  have h1w_pos : 0 < 1 - w := sub_pos.mpr hw.2
  have hu0 : 0 < u := lt_min (by linarith) (Real.sqrt_pos.mpr h1w_pos)
  have hu_le1 : u ≤ (Real.pi - a) / 2 := min_le_left _ _
  have hu_le2 : u ≤ Real.sqrt (1 - w) := min_le_right _ _
  have hu_lt_pi : u < Real.pi := by linarith
  set b : ℝ := Real.pi - u
  have hab : a < b := by dsimp [b]; linarith
  have hb_lt_pi : b < Real.pi := sub_lt_self Real.pi hu0
  have hphi_b : w < phi b := by
    have hu_sq : u ^ 2 ≤ 1 - w := by
      calc u ^ 2 ≤ Real.sqrt (1 - w) ^ 2 := pow_le_pow_left₀ hu0.le hu_le2 2
        _ = 1 - w := Real.sq_sqrt h1w_pos.le
    have hcos_lt : Real.cos u < Real.sin u / u :=
      (lt_div_iff₀' hu0).mpr (mul_cos_lt_sin hu0 hu_lt_pi)
    have hcos_ge : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
    have hphi_eq : phi b = Real.sin u / u := by
      rw [phi_def, show b = Real.pi - u from rfl, Real.sin_pi_sub, sub_sub_cancel]
    linarith
  have hcont : ContinuousOn phi (Set.Icc a b) :=
    ContinuousOn.div Real.continuous_sin.continuousOn (continuousOn_const.sub continuousOn_id)
      fun y hy ↦ sub_ne_zero.mpr (lt_of_le_of_lt hy.2 hb_lt_pi).ne'
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hab.le hcont ⟨hphi_a.le, hphi_b.le⟩
  have hy_ioo : y ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_lt_of_le ha0 hy_mem.1, lt_of_le_of_lt hy_mem.2 hb_lt_pi⟩
  exact ⟨y, ⟨hy_ioo, hy_eq⟩, fun y' ⟨hy'_ioo, hy'_eq⟩ ↦
    strictMonoOn_phi.injOn hy'_ioo hy_ioo (hy'_eq.trans hy_eq.symm)⟩

/-- Bijection `Set.BijOn phi (Set.Ioo 0 Real.pi) (Set.Ioo 0 1)`. -/
theorem bijOn_phi : Set.BijOn phi (Set.Ioo 0 Real.pi) (Set.Ioo 0 1) :=
  ⟨fun _ hy ↦ phi_mem_Ioo hy, strictMonoOn_phi.injOn, fun _ hw ↦
    let ⟨y, hy, _⟩ := existsUnique_phi hw
    ⟨y, hy.1, hy.2⟩⟩

/-- Inverse function `phiInv : ℝ → ℝ` of `phi` on `(0, 1)` (extended by `0` outside `(0, 1)`). -/
noncomputable def phiInv (w : ℝ) : ℝ :=
  if hw : w ∈ Set.Ioo 0 1 then (bijOn_phi.surjOn hw).choose else 0

/-- Unfolding lemma for `phiInv`. -/
theorem phiInv_def (w : ℝ) :
    phiInv w = if hw : w ∈ Set.Ioo 0 1 then (bijOn_phi.surjOn hw).choose else 0 := rfl

/-- Membership `phiInv w ∈ (0, π)` for `w ∈ (0, 1)`. -/
theorem phiInv_mem_Ioo {w : ℝ} (hw : w ∈ Set.Ioo 0 1) : phiInv w ∈ Set.Ioo 0 Real.pi := by
  rw [phiInv_def, dite_eq_left hw]
  exact (bijOn_phi.surjOn hw).choose_spec.1

/-- Right inverse property `phi (phiInv w) = w` for `w ∈ (0, 1)`. -/
theorem phi_phiInv {w : ℝ} (hw : w ∈ Set.Ioo 0 1) : phi (phiInv w) = w := by
  rw [phiInv_def, dite_eq_left hw]
  exact (bijOn_phi.surjOn hw).choose_spec.2

/-- Left inverse property `phiInv (phi y) = y` for `y ∈ (0, π)`. -/
theorem phiInv_phi {y : ℝ} (hy : y ∈ Set.Ioo 0 Real.pi) : phiInv (phi y) = y :=
  strictMonoOn_phi.injOn (phiInv_mem_Ioo (phi_mem_Ioo hy)) hy (phi_phiInv (phi_mem_Ioo hy))

/-- Strict monotonicity of `phiInv` on `(0, 1)`. -/
theorem strictMonoOn_phiInv : StrictMonoOn phiInv (Set.Ioo 0 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  by_contra! hle
  have hphi_le : phi (phiInv w₂) ≤ phi (phiInv w₁) :=
    strictMonoOn_phi.monotoneOn (phiInv_mem_Ioo hw₂) (phiInv_mem_Ioo hw₁) hle
  rw [phi_phiInv hw₂, phi_phiInv hw₁] at hphi_le
  linarith

private lemma continuousOn_strictMonoOn_inv {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : StrictMonoOn f (Set.Ioo a b))
    (hg_mem : ∀ w ∈ Set.Ioo c d, g w ∈ Set.Ioo a b)
    (hfg : ∀ w ∈ Set.Ioo c d, f (g w) = w) : ContinuousOn g (Set.Ioo c d) := by
  intro w hw
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set y := g w
  have hy : y ∈ Set.Ioo a b := hg_mem w hw
  set δy : ℝ := min (ε / 2) (min ((y - a) / 2) ((b - y) / 2))
  have hδy : 0 < δy := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr hy.1)) (half_pos (sub_pos.mpr hy.2)))
  have hy1 : y - δy ∈ Set.Ioo a b :=
    ⟨by linarith [min_le_right (ε / 2) (min ((y - a) / 2) ((b - y) / 2)),
        min_le_left ((y - a) / 2) ((b - y) / 2)],
     by linarith [hy.2]⟩
  have hy2 : y + δy ∈ Set.Ioo a b :=
    ⟨by linarith [hy.1],
     by linarith [min_le_right (ε / 2) (min ((y - a) / 2) ((b - y) / 2)),
        min_le_right ((y - a) / 2) ((b - y) / 2)]⟩
  have hw1 : f (y - δy) < w := by
    simpa [y, hfg w hw] using hf hy1 hy (sub_lt_self y hδy)
  have hw2 : w < f (y + δy) := by
    simpa [y, hfg w hw] using hf hy hy2 (lt_add_of_pos_right y hδy)
  refine ⟨min (w - f (y - δy)) (f (y + δy) - w), lt_min (sub_pos.mpr hw1) (sub_pos.mpr hw2),
    fun w' hw' hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hlt1 : f (y - δy) < f (g w') := by
    rw [hfg w' hw']
    linarith [min_le_left (w - f (y - δy)) (f (y + δy) - w)]
  have hlt2 : f (g w') < f (y + δy) := by
    rw [hfg w' hw']
    linarith [min_le_right (w - f (y - δy)) (f (y + δy) - w)]
  have hg1 : y - δy < g w' := by
    by_contra! hle
    exact hlt1.not_ge (hf.monotoneOn (hg_mem w' hw') hy1 hle)
  have hg2 : g w' < y + δy := by
    by_contra! hle
    exact hlt2.not_ge (hf.monotoneOn hy2 (hg_mem w' hw') hle)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (min ((y - a) / 2) ((b - y) / 2))],
    by linarith [min_le_left (ε / 2) (min ((y - a) / 2) ((b - y) / 2))]⟩

/-- Continuity of `phiInv` on `(0, 1)`. -/
theorem continuousOn_phiInv : ContinuousOn phiInv (Set.Ioo 0 1) :=
  continuousOn_strictMonoOn_inv strictMonoOn_phi
    (fun _ hw ↦ phiInv_mem_Ioo hw) (fun _ hw ↦ phi_phiInv hw)

/-- Derivative of `phiInv` on `(0, 1)`. -/
theorem hasDerivAt_phiInv {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    HasDerivAt phiInv
      ((Real.sin (phiInv w) + (Real.pi - phiInv w) * Real.cos (phiInv w)) /
        (Real.pi - phiInv w) ^ 2)⁻¹ w := by
  have hy : phiInv w ∈ Set.Ioo 0 Real.pi := phiInv_mem_Ioo hw
  exact HasDerivAt.of_local_left_inverse
    (continuousOn_phiInv.continuousAt (isOpen_Ioo.mem_nhds hw))
    (hasDerivAt_phi hy.2.ne) (deriv_phi_pos hy.1 hy.2).ne'
    (eventually_of_mem (isOpen_Ioo.mem_nhds hw) fun w' hw' ↦ phi_phiInv hw')

private lemma tendsto_phiInv_zero_right : Tendsto phiInv (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set y₀ : ℝ := min (ε / 2) (Real.pi / 2)
  have hy₀ : y₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_min (half_pos hε) (half_pos Real.pi_pos),
     lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)⟩
  have hw₀ : phi y₀ ∈ Set.Ioo 0 1 := phi_mem_Ioo hy₀
  refine ⟨phi y₀, hw₀.1, fun w hw hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  have hw_ioo : w ∈ Set.Ioo 0 1 := ⟨hw, lt_trans hdist.2 hw₀.2⟩
  have hlt : phiInv w < phiInv (phi y₀) := strictMonoOn_phiInv hw_ioo hw₀ hdist.2
  rw [phiInv_phi hy₀] at hlt
  have hpos : 0 < phiInv w := (phiInv_mem_Ioo hw_ioo).1
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith [min_le_left (ε / 2) (Real.pi / 2)]

private lemma tendsto_phiInv_one_left : Tendsto phiInv (𝓝[<] 1) (𝓝 Real.pi) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set y₀ : ℝ := Real.pi - min (ε / 2) (Real.pi / 2)
  have hmin_pos : 0 < min (ε / 2) (Real.pi / 2) := lt_min (half_pos hε) (half_pos Real.pi_pos)
  have hy₀ : y₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [min_le_right (ε / 2) (Real.pi / 2)], sub_lt_self Real.pi hmin_pos⟩
  have hw₀ : phi y₀ ∈ Set.Ioo 0 1 := phi_mem_Ioo hy₀
  refine ⟨1 - phi y₀, sub_pos.mpr hw₀.2, fun w hw hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hw_ioo : w ∈ Set.Ioo 0 1 := ⟨lt_trans hw₀.1 (by linarith), hw⟩
  have hlt : phiInv (phi y₀) < phiInv w := strictMonoOn_phiInv hw₀ hw_ioo (by linarith)
  rw [phiInv_phi hy₀] at hlt
  have hlt_pi : phiInv w < Real.pi := (phiInv_mem_Ioo hw_ioo).2
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt_pi)]
  linarith [min_le_left (ε / 2) (Real.pi / 2)]

/-- Starting real coordinate `xStart ρ` of the steepest-descent branch: `saddleX1 ρ` for `ρ < 1`
and `0` for `1 ≤ ρ`. -/
noncomputable def xStart (ρ : ℝ) : ℝ :=
  if ρ < 1 then saddleX1 ρ else 0

/-- Unfolding lemma for `xStart`. -/
theorem xStart_def (ρ : ℝ) : xStart ρ = if ρ < 1 then saddleX1 ρ else 0 := rfl

private lemma xStart_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ xStart ρ := by
  rw [xStart_def]
  split_ifs with h
  · exact (saddleX1_pos hρ h).le
  · exact le_rfl

private lemma saddlePoint_re_eq {ρ : ℝ} (hρ : 0 < ρ) : (saddlePoint ρ).re = xStart ρ := by
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · rw [saddlePoint_of_lt_one hlt, saddlePointA_def, xStart_def, ite_eq_left hlt]
    simp
  · rw [saddlePoint_one, xStart_def, ite_eq_right (lt_irrefl 1)]
    simp
  · rw [saddlePoint_of_one_lt hgt, saddlePointS_def, xStart_def, ite_eq_right (not_lt.mpr hgt.le)]
    simp

/-- Ratio `ψ(ρ, x) = x / (ρ sinh x)` along the steepest-descent curve. -/
noncomputable def psi (ρ x : ℝ) : ℝ :=
  x / (ρ * Real.sinh x)

/-- Unfolding lemma for `psi`. -/
theorem psi_def (ρ x : ℝ) : psi ρ x = x / (ρ * Real.sinh x) := rfl

private lemma id_lt_sinh {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.sinh t - t)
    (fun t ↦ Real.cosh t - 1) hx (by fun_prop)
    (fun t _ ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t))
  rw [Real.sinh_zero, sub_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at hslope
  linarith [mul_pos (sub_pos.mpr (Real.one_lt_cosh.mpr hc.1.ne')) hx]

/-- Membership `psi ρ x ∈ (0, 1)` for `ρ > 0` and `x > xStart ρ`. -/
theorem psi_mem_Ioo {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) : psi ρ x ∈ Set.Ioo 0 1 := by
  have hx0 : 0 < x := lt_of_le_of_lt (xStart_nonneg hρ) hx
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
  have hden_pos : 0 < ρ * Real.sinh x := mul_pos hρ hsinh_pos
  refine ⟨div_pos hx0 hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  rcases lt_or_ge ρ 1 with hρ1 | hρ1
  · rw [xStart_def, ite_eq_left hρ1] at hx
    set x₁ := saddleX1 ρ
    have hx₁ : 0 < x₁ := saddleX1_pos hρ hρ1
    have hq_lt : Real.sinh x₁ / x₁ < Real.sinh x / x := by
      simpa only [Pi.div_apply] using strictMonoOn_Ioo_of_deriv_pos (a := 0) (b := x + 1)
        (ContinuousOn.div (f := Real.sinh) (g := fun t : ℝ ↦ t)
          Real.continuous_sinh.continuousOn continuousOn_id fun _ ht ↦ ht.1.ne')
        (fun t ht ↦ by
          convert (Real.hasDerivAt_sinh t).div (hasDerivAt_id' t) ht.1.ne' using 1
          ring)
        (fun _ ht ↦ div_pos (sub_pos.mpr (sinh_lt_mul_cosh ht.1)) (sq_pos_of_pos ht.1))
        ⟨hx₁, by linarith⟩ ⟨lt_trans hx₁ hx, by linarith⟩ hx
    have hspec : ρ * (Real.sinh x₁ / x₁) = 1 := saddleX1_spec hρ hρ1
    have hmul : 1 < ρ * (Real.sinh x / x) := by
      calc 1 = ρ * (Real.sinh x₁ / x₁) := hspec.symm
        _ < ρ * (Real.sinh x / x) := mul_lt_mul_of_pos_left hq_lt hρ
    rwa [mul_div_assoc', one_lt_div hx0] at hmul
  · calc x < Real.sinh x := id_lt_sinh hx0
      _ = 1 * Real.sinh x := (one_mul _).symm
      _ ≤ ρ * Real.sinh x := mul_le_mul_of_nonneg_right hρ1 hsinh_pos.le

private lemma hasDerivAt_psi {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    HasDerivAt (psi ρ) ((Real.sinh x - x * Real.cosh x) / (ρ * Real.sinh x ^ 2)) x := by
  have hsinh_ne : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hden_ne : ρ * Real.sinh x ≠ 0 := mul_ne_zero hρ.ne' hsinh_ne
  convert (hasDerivAt_id' x).div ((Real.hasDerivAt_sinh x).const_mul ρ) hden_ne using 1
  · ext t; rfl
  · field_simp

private lemma strictAntiOn_psi {ρ : ℝ} (hρ : 0 < ρ) : StrictAntiOn (psi ρ) (Set.Ioi 0) := by
  intro u hu v hv huv
  exact strictAntiOn_Ioo_of_deriv_neg (a := 0) (b := v + 1)
    (ContinuousOn.div continuousOn_id (continuousOn_const.mul Real.continuous_sinh.continuousOn)
      fun _ ht ↦ mul_ne_zero hρ.ne' (Real.sinh_pos_iff.mpr ht.1).ne')
    (fun _ ht ↦ hasDerivAt_psi hρ ht.1)
    (fun _ ht ↦ div_neg_of_neg_of_pos (sub_neg.mpr (sinh_lt_mul_cosh ht.1))
      (mul_pos hρ (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht.1))))
    ⟨hu, lt_trans huv (lt_add_one v)⟩ ⟨hv, lt_add_one v⟩ huv

private lemma sinh_ge_sq_div_four {x : ℝ} (hx : 1 ≤ x) : x ^ 2 / 4 ≤ Real.sinh x := by
  have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg (by linarith) 3
  have hexp_neg_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith

private lemma tendsto_psi_atTop {ρ : ℝ} (hρ : 0 < ρ) : Tendsto (psi ρ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 4 / ρ)).div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_pos hx (mul_pos hρ (Real.sinh_pos_iff.mpr hx))).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hsinh : x ^ 2 / 4 ≤ Real.sinh x := sinh_ge_sq_div_four hx
    rw [psi_def]
    calc x / (ρ * Real.sinh x)
      _ ≤ x / (ρ * (x ^ 2 / 4)) :=
          div_le_div_of_nonneg_left hx0.le (by positivity) (mul_le_mul_of_nonneg_left hsinh hρ.le)
      _ = (4 / ρ) / x := by field_simp

/-- Imaginary coordinate `y(x)` along the steepest-descent curve for `x ≥ xStart ρ`. -/
noncomputable def steepestDescentY (ρ x : ℝ) : ℝ :=
  if xStart ρ < x then phiInv (psi ρ x) else (saddlePoint ρ).im

/-- Unfolding lemma for `steepestDescentY`. -/
theorem steepestDescentY_def (ρ x : ℝ) :
    steepestDescentY ρ x = if xStart ρ < x then phiInv (psi ρ x) else (saddlePoint ρ).im := rfl

private lemma steepestDescentY_of_lt {ρ x : ℝ} (hx : xStart ρ < x) :
    steepestDescentY ρ x = phiInv (psi ρ x) := by
  rw [steepestDescentY_def, ite_eq_left hx]

private lemma steepestDescentY_xStart (ρ : ℝ) :
    steepestDescentY ρ (xStart ρ) = (saddlePoint ρ).im := by
  rw [steepestDescentY_def, ite_eq_right (lt_irrefl _)]

/-- Membership `steepestDescentY ρ x ∈ (0, π)` for `ρ > 0` and `x > xStart ρ`. -/
theorem steepestDescentY_mem_Ioo {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) :
    steepestDescentY ρ x ∈ Set.Ioo 0 Real.pi := by
  rw [steepestDescentY_of_lt hx]
  exact phiInv_mem_Ioo (psi_mem_Ioo hρ hx)

/-- Defining equation `sin y / (π - y) = x / (ρ sinh x)` for `y = steepestDescentY ρ x`. -/
theorem steepestDescentY_spec {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) :
    Real.sin (steepestDescentY ρ x) / (Real.pi - steepestDescentY ρ x) =
      x / (ρ * Real.sinh x) := by
  rw [steepestDescentY_of_lt hx]
  exact phi_phiInv (psi_mem_Ioo hρ hx)

/-- Strict antitonicity of `steepestDescentY ρ` on `[xStart ρ, ∞)`. -/
theorem strictAntiOn_steepestDescentY {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (steepestDescentY ρ) (Set.Ici (xStart ρ)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rcases eq_or_lt_of_le hx₁ with rfl | hx₁_lt
  · have hx₂_lt : xStart ρ < x₂ := hlt
    rw [steepestDescentY_xStart, steepestDescentY_of_lt hx₂_lt]
    rcases le_or_gt ρ 1 with hρ1 | hρ1
    · have him : (saddlePoint ρ).im = Real.pi := by
        rcases lt_or_eq_of_le hρ1 with hlt1 | rfl
        · rw [saddlePoint_of_lt_one hlt1, saddlePointA_def]; simp
        · rw [saddlePoint_one]; simp
      rw [him]
      exact (phiInv_mem_Ioo (psi_mem_Ioo hρ hx₂_lt)).2
    · rw [saddlePoint_of_one_lt hρ1, saddlePointS_def]
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add]
      have hx₂_pos : 0 < x₂ := by
        rwa [xStart_def, ite_eq_right (not_lt.mpr hρ1.le)] at hx₂_lt
      have hpsi_lt : psi ρ x₂ < 1 / ρ := by
        rw [psi_def, div_lt_div_iff₀ (mul_pos hρ (Real.sinh_pos_iff.mpr hx₂_pos)) hρ]
        nlinarith [id_lt_sinh hx₂_pos]
      have h1ρ_ioo : 1 / ρ ∈ Set.Ioo 0 1 := ⟨div_pos one_pos hρ, (div_lt_one hρ).mpr hρ1⟩
      have hy₁_eq : saddleY1 ρ = phiInv (1 / ρ) := by
        have hy₁_ioo := saddleY1_mem_Ioo hρ1
        have hspec : phi (saddleY1 ρ) = 1 / ρ := by
          rw [phi_def]
          have h := saddleY1_spec hρ1
          field_simp [hρ.ne', (sub_pos.mpr hy₁_ioo.2).ne']
          linarith
        rw [← hspec, phiInv_phi hy₁_ioo]
      rw [hy₁_eq]
      exact strictMonoOn_phiInv (psi_mem_Ioo hρ hx₂_lt) h1ρ_ioo hpsi_lt
  · have hx₂_lt : xStart ρ < x₂ := lt_trans hx₁_lt hlt
    rw [steepestDescentY_of_lt hx₁_lt, steepestDescentY_of_lt hx₂_lt]
    exact strictMonoOn_phiInv (psi_mem_Ioo hρ hx₂_lt) (psi_mem_Ioo hρ hx₁_lt)
      (strictAntiOn_psi hρ (lt_of_le_of_lt (xStart_nonneg hρ) hx₁_lt)
        (lt_of_le_of_lt (xStart_nonneg hρ) hx₂_lt) hlt)

private lemma tendsto_sinh_div_id_zero :
    Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  simpa [Real.sinh_zero, div_eq_inv_mul] using hd.tendsto_slope_zero

/-- Continuity of `steepestDescentY ρ` on `[xStart ρ, ∞)`. -/
theorem continuousOn_steepestDescentY {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (steepestDescentY ρ) (Set.Ici (xStart ρ)) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · have hinsert : Set.Ici (xStart ρ) = insert (xStart ρ) (Set.Ioi (xStart ρ)) := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [hinsert, continuousWithinAt_insert_self]
    change Tendsto (steepestDescentY ρ) (𝓝[>] (xStart ρ)) (𝓝 (steepestDescentY ρ (xStart ρ)))
    rw [steepestDescentY_xStart]
    have htend : Tendsto (fun t ↦ phiInv (psi ρ t)) (𝓝[>] (xStart ρ))
        (𝓝 ((saddlePoint ρ).im)) := by
      rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
      · have him : (saddlePoint ρ).im = Real.pi := by
          rw [saddlePoint_of_lt_one hlt, saddlePointA_def]; simp
        rw [him]
        refine tendsto_phiInv_one_left.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ ?_ (eventually_mem_nhdsWithin.mono fun t ht ↦ (psi_mem_Ioo hρ ht).2))
        have hx₁_pos : 0 < xStart ρ := by
          rw [xStart_def, ite_eq_left hlt]; exact saddleX1_pos hρ hlt
        have hcont_psi : Tendsto (psi ρ) (𝓝 (xStart ρ)) (𝓝 (psi ρ (xStart ρ))) :=
          (hasDerivAt_psi hρ hx₁_pos).continuousAt
        have hpsi_one : psi ρ (xStart ρ) = 1 := by
          rw [psi_def, xStart_def, ite_eq_left hlt]
          have h := saddleX1_spec hρ hlt
          have hx₁ := saddleX1_pos hρ hlt
          field_simp [hρ.ne', hx₁.ne', (Real.sinh_pos_iff.mpr hx₁).ne'] at h ⊢
          linarith
        rw [hpsi_one] at hcont_psi
        exact hcont_psi.mono_left nhdsWithin_le_nhds
      · have him : (saddlePoint 1).im = Real.pi := by rw [saddlePoint_one]; simp
        rw [him]
        refine tendsto_phiInv_one_left.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ ?_ (eventually_mem_nhdsWithin.mono fun t ht ↦ (psi_mem_Ioo zero_lt_one ht).2))
        have hx0 : xStart 1 = 0 := by rw [xStart_def, ite_eq_right (lt_irrefl 1)]
        rw [hx0]
        have hinv : Tendsto (fun t : ℝ ↦ (Real.sinh t / t)⁻¹) (𝓝[>] 0) (𝓝 1⁻¹) :=
          (tendsto_sinh_div_id_zero.mono_left
            (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr fun t ↦ ?_
        rw [psi_def, inv_div]; ring
      · have hx0 : xStart ρ = 0 := by
          rw [xStart_def, ite_eq_right (not_lt.mpr hgt.le)]
        rw [hx0, saddlePoint_of_one_lt hgt, saddlePointS_def]
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add]
        have h1ρ_ioo : 1 / ρ ∈ Set.Ioo 0 1 := ⟨div_pos one_pos hρ, (div_lt_one hρ).mpr hgt⟩
        have hy₁_eq : phiInv (1 / ρ) = saddleY1 ρ := by
          have hy₁_ioo := saddleY1_mem_Ioo hgt
          have hspec : phi (saddleY1 ρ) = 1 / ρ := by
            rw [phi_def]
            have h := saddleY1_spec hgt
            field_simp [hρ.ne', (sub_pos.mpr hy₁_ioo.2).ne']
            linarith
          rw [← hspec, phiInv_phi hy₁_ioo]
        rw [← hy₁_eq]
        refine (continuousOn_phiInv.continuousAt (isOpen_Ioo.mem_nhds h1ρ_ioo)).tendsto.comp ?_
        have hlim : Tendsto (fun t : ℝ ↦ (1 / ρ) * (Real.sinh t / t)⁻¹) (𝓝[>] 0)
            (𝓝 ((1 / ρ) * 1⁻¹)) :=
          tendsto_const_nhds.mul ((tendsto_sinh_div_id_zero.mono_left
            (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).inv₀ one_ne_zero)
        rw [inv_one, mul_one] at hlim
        refine hlim.congr fun t ↦ ?_
        rw [psi_def, inv_div]; ring
    refine htend.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
    exact (steepestDescentY_of_lt ht).symm
  · have hx0 : 0 < x := lt_of_le_of_lt (xStart_nonneg hρ) hx_lt
    have hcont_comp : ContinuousAt (fun t ↦ phiInv (psi ρ t)) x :=
      (continuousOn_phiInv.continuousAt (isOpen_Ioo.mem_nhds (psi_mem_Ioo hρ hx_lt))).comp
        (hasDerivAt_psi hρ hx0).continuousAt
    have heq : (fun t ↦ phiInv (psi ρ t)) =ᶠ[𝓝 x] steepestDescentY ρ :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hx_lt) fun t ht ↦ (steepestDescentY_of_lt ht).symm
    exact (hcont_comp.congr_of_eventuallyEq heq.symm).continuousWithinAt

private lemma exists_deriv_steepestDescentY {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) :
    ∃ y' : ℝ, HasDerivAt (steepestDescentY ρ) y' x := by
  have hx0 : 0 < x := lt_of_le_of_lt (xStart_nonneg hρ) hx
  have hcomp := (hasDerivAt_phiInv (psi_mem_Ioo hρ hx)).comp x (hasDerivAt_psi hρ hx0)
  have heq : (fun t ↦ phiInv (psi ρ t)) =ᶠ[𝓝 x] steepestDescentY ρ :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ (steepestDescentY_of_lt ht).symm
  exact ⟨_, hcomp.congr_of_eventuallyEq heq.symm⟩

/-- Limit `steepestDescentY ρ x → 0` as `x → ∞` for `ρ > 0`. -/
theorem tendsto_steepestDescentY_atTop {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (steepestDescentY ρ) atTop (𝓝 0) := by
  have hpsi : Tendsto (psi ρ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_psi_atTop hρ) ?_
    filter_upwards [eventually_gt_atTop (xStart ρ)] with x hx
    exact (psi_mem_Ioo hρ hx).1
  refine (tendsto_phiInv_zero_right.comp hpsi).congr' ?_
  filter_upwards [eventually_gt_atTop (xStart ρ)] with x hx
  exact (steepestDescentY_of_lt hx).symm

/-! ### Section 2: Phase Along the Curve `tauOfX`, `steepestDescentX`, and `steepestDescentPath` -/

private lemma hwPhase_ofReal_add_I_mul_ofReal (ρ x y : ℝ) :
    hwPhase ρ ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((x ^ 2 / 2 - y ^ 2 / 2 + ρ * Real.cosh x * Real.cos y + Real.pi * y : ℝ) : ℂ) +
      Complex.I * ((x * y + ρ * Real.sinh x * Real.sin y - Real.pi * x : ℝ) : ℂ) := by
  rw [hwPhase_def, Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    mul_comm Complex.I (y : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_im, sq] <;>
    norm_num <;> ring

private lemma deriv_hwPhase_ofReal_add_I_mul_ofReal (ρ x y : ℝ) :
    deriv (hwPhase ρ) ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((x + ρ * Real.sinh x * Real.cos y : ℝ) : ℂ) +
      Complex.I * ((y + ρ * Real.cosh x * Real.sin y - Real.pi : ℝ) : ℂ) := by
  rw [deriv_hwPhase, Complex.sinh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    mul_comm Complex.I (y : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma hwPhase_neg_conj (ρ : ℝ) (ξ : ℂ) :
    hwPhase ρ (-star ξ) = star (hwPhase ρ ξ) := by
  have hξ : ξ = (ξ.re : ℂ) + Complex.I * (ξ.im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im ξ).symm
  have hconj : -star ξ = ((-ξ.re : ℝ) : ℂ) + Complex.I * (ξ.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hconj, hwPhase_ofReal_add_I_mul_ofReal, hξ, hwPhase_ofReal_add_I_mul_ofReal]
  apply Complex.ext
  · simp [Real.cosh_neg]
  · simp [Real.sinh_neg]; ring

private lemma hwPhase_im_steepestDescentY {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ ≤ x) :
    (hwPhase ρ ((x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))).im = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · rw [steepestDescentY_xStart, ← saddlePoint_re_eq hρ]
    have hsp : ((saddlePoint ρ).re : ℂ) + Complex.I * ((saddlePoint ρ).im : ℂ) =
        saddlePoint ρ := by
      simpa [mul_comm] using Complex.re_add_im (saddlePoint ρ)
    rw [hsp]
    exact hwPhase_saddlePoint_im hρ
  · set y := steepestDescentY ρ x
    have hy : y ∈ Set.Ioo 0 Real.pi := steepestDescentY_mem_Ioo hρ hx_lt
    have hx0 : 0 < x := lt_of_le_of_lt (xStart_nonneg hρ) hx_lt
    have hspec : Real.sin y / (Real.pi - y) = x / (ρ * Real.sinh x) :=
      steepestDescentY_spec hρ hx_lt
    have hpi_y : Real.pi - y ≠ 0 := (sub_pos.mpr hy.2).ne'
    have hden : ρ * Real.sinh x ≠ 0 := mul_ne_zero hρ.ne' (Real.sinh_pos_iff.mpr hx0).ne'
    have him : x * y + ρ * Real.sinh x * Real.sin y - Real.pi * x = 0 := by
      field_simp [hpi_y, hden] at hspec
      linarith
    rw [hwPhase_ofReal_add_I_mul_ofReal]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    linarith

private lemma deriv_hwPhase_re_pos {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) :
    0 < (deriv (hwPhase ρ) ((x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))).re := by
  set y := steepestDescentY ρ x
  have hy : y ∈ Set.Ioo 0 Real.pi := steepestDescentY_mem_Ioo hρ hx
  have hx0 : 0 < x := lt_of_le_of_lt (xStart_nonneg hρ) hx
  have hspec : Real.sin y / (Real.pi - y) = x / (ρ * Real.sinh x) :=
    steepestDescentY_spec hρ hx
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hpi_y : 0 < Real.pi - y := sub_pos.mpr hy.2
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
  have hmul_eq : ρ * Real.sinh x = x * (Real.pi - y) / Real.sin y := by
    field_simp [hpi_y.ne', hsin_pos.ne', hρ.ne', hsinh_pos.ne'] at hspec ⊢
    linarith
  rw [deriv_hwPhase_ofReal_add_I_mul_ofReal]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
  have hid : x + ρ * Real.sinh x * Real.cos y =
      (x / Real.sin y) * (Real.sin y + (Real.pi - y) * Real.cos y) := by
    rw [hmul_eq]; field_simp [hsin_pos.ne']
  rw [hid]
  set u := Real.pi - y
  have hu0 : 0 < u := hpi_y
  have hupi : u < Real.pi := sub_lt_self Real.pi hy.1
  have htrig : Real.sin y + (Real.pi - y) * Real.cos y = Real.sin u - u * Real.cos u := by
    rw [show y = Real.pi - u from by ring, Real.sin_pi_sub, Real.cos_pi_sub]; ring
  rw [htrig]
  exact mul_pos (div_pos hx0 hsin_pos) (sub_pos.mpr (mul_cos_lt_sin hu0 hupi))

private lemma deriv_hwPhase_im_pos {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) :
    0 < (deriv (hwPhase ρ) ((x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))).im := by
  set y := steepestDescentY ρ x
  have hy : y ∈ Set.Ioo 0 Real.pi := steepestDescentY_mem_Ioo hρ hx
  have hx0 : 0 < x := lt_of_le_of_lt (xStart_nonneg hρ) hx
  have hspec : Real.sin y / (Real.pi - y) = x / (ρ * Real.sinh x) :=
    steepestDescentY_spec hρ hx
  have hpi_y : 0 < Real.pi - y := sub_pos.mpr hy.2
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
  have hmul_eq : ρ * Real.sin y = x * (Real.pi - y) / Real.sinh x := by
    field_simp [hpi_y.ne', hρ.ne', hsinh_pos.ne'] at hspec ⊢
    linarith
  rw [deriv_hwPhase_ofReal_add_I_mul_ofReal]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
  have hid : y + ρ * Real.cosh x * Real.sin y - Real.pi =
      ((Real.pi - y) / Real.sinh x) * (x * Real.cosh x - Real.sinh x) := by
    calc y + ρ * Real.cosh x * Real.sin y - Real.pi
      _ = Real.cosh x * (ρ * Real.sin y) - (Real.pi - y) := by ring
      _ = Real.cosh x * (x * (Real.pi - y) / Real.sinh x) - (Real.pi - y) := by rw [hmul_eq]
      _ = ((Real.pi - y) / Real.sinh x) * (x * Real.cosh x - Real.sinh x) := by
          field_simp [hsinh_pos.ne']
  rw [hid]
  exact mul_pos (div_pos hpi_y hsinh_pos) (sub_pos.mpr (sinh_lt_mul_cosh hx0))

/-- Phase increment `τ(x) = Re hwPhase ρ (x + i y(x)) - leadingExponent ρ` along the
steepest-descent curve. -/
noncomputable def tauOfX (ρ x : ℝ) : ℝ :=
  (hwPhase ρ ((x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))).re - leadingExponent ρ

/-- Unfolding lemma for `tauOfX`. -/
theorem tauOfX_def (ρ x : ℝ) :
    tauOfX ρ x =
      (hwPhase ρ ((x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))).re - leadingExponent ρ :=
  rfl

/-- Vanishing `tauOfX ρ (xStart ρ) = 0` at the saddle point for `ρ > 0`. -/
theorem tauOfX_xStart {ρ : ℝ} (hρ : 0 < ρ) : tauOfX ρ (xStart ρ) = 0 := by
  rw [tauOfX_def, steepestDescentY_xStart, ← saddlePoint_re_eq hρ]
  have hsp : ((saddlePoint ρ).re : ℂ) + Complex.I * ((saddlePoint ρ).im : ℂ) =
      saddlePoint ρ := by
    simpa [mul_comm] using Complex.re_add_im (saddlePoint ρ)
  rw [hsp, leadingExponent_def, sub_self]

private lemma hasDerivAt_curve_and_tauOfX {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) :
    let ξ : ℂ := (x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ)
    let w : ℂ := deriv (hwPhase ρ) ξ
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (steepestDescentY ρ t : ℂ))
      (((w.re : ℂ) - Complex.I * (w.im : ℂ)) / (w.re : ℂ)) x ∧
    HasDerivAt (tauOfX ρ) (‖w‖ ^ 2 / w.re) x := by
  obtain ⟨y', hy'⟩ := exists_deriv_steepestDescentY hρ hx
  set γ : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * (steepestDescentY ρ t : ℂ)
  have hγ : HasDerivAt γ ((1 : ℂ) + Complex.I * (y' : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.I * (steepestDescentY ρ t : ℂ))
        (Complex.I * (y' : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt.scomp x hy').const_mul Complex.I
    exact h1.add h2
  set w : ℂ := deriv (hwPhase ρ) (γ x)
  have hcomp0 := HasDerivAt.scomp x (differentiable_hwPhase ρ (γ x)).hasDerivAt hγ
  rw [smul_eq_mul] at hcomp0
  have hcomp : HasDerivAt (fun t : ℝ ↦ hwPhase ρ (γ t))
      (((1 : ℂ) + Complex.I * (y' : ℂ)) * w) x := hcomp0
  have him_deriv : HasDerivAt (fun t : ℝ ↦ (hwPhase ρ (γ t)).im)
      ((((1 : ℂ) + Complex.I * (y' : ℂ)) * w).im) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hcomp
  have him_zero : (fun t : ℝ ↦ (hwPhase ρ (γ t)).im) =ᶠ[𝓝 x] 0 :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ hwPhase_im_steepestDescentY hρ ht.le
  have him_eq0 : (((1 : ℂ) + Complex.I * (y' : ℂ)) * w).im = 0 := by
    rw [← him_deriv.deriv, him_zero.deriv_eq]
    simp
  have him_alg : w.im + y' * w.re = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using him_eq0
  have hwre_pos : 0 < w.re := deriv_hwPhase_re_pos hρ hx
  have hwre_ne : w.re ≠ 0 := hwre_pos.ne'
  have hy'_eq : y' = -w.im / w.re := by
    field_simp [hwre_ne]
    linarith
  have hre_deriv : HasDerivAt (tauOfX ρ)
      ((((1 : ℂ) + Complex.I * (y' : ℂ)) * w).re) x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp).sub_const (leadingExponent ρ)
  have hre_alg : (((1 : ℂ) + Complex.I * (y' : ℂ)) * w).re = ‖w‖ ^ 2 / w.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, Complex.ofReal_re, one_mul, zero_add]
    rw [hy'_eq]
    field_simp [hwre_ne]
    ring
  have hγ_alg : (1 : ℂ) + Complex.I * (y' : ℂ) =
      ((w.re : ℂ) - Complex.I * (w.im : ℂ)) / (w.re : ℂ) := by
    rw [hy'_eq]
    push_cast
    have hwreC : (w.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwre_ne
    field_simp [hwreC]
    ring
  exact ⟨hγ_alg ▸ hγ, hre_alg ▸ hre_deriv⟩

/-- Derivative of `tauOfX ρ` for `x > xStart ρ`. -/
theorem hasDerivAt_tauOfX {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ < x) :
    HasDerivAt (tauOfX ρ)
      (‖deriv (hwPhase ρ) ((x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))‖ ^ 2 /
        (deriv (hwPhase ρ) ((x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))).re) x :=
  (hasDerivAt_curve_and_tauOfX hρ hx).2

private lemma continuousOn_tauOfX {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (tauOfX ρ) (Set.Ici (xStart ρ)) := by
  have hphase : Continuous (hwPhase ρ) := (differentiable_hwPhase ρ).continuous
  have hcurve : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ))
      (Set.Ici (xStart ρ)) :=
    Complex.continuous_ofReal.continuousOn.add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_steepestDescentY hρ)))
  exact (Complex.continuous_re.comp_continuousOn (hphase.comp_continuousOn hcurve)).sub
    continuousOn_const

/-- Strict monotonicity of `tauOfX ρ` on `[xStart ρ, ∞)`. -/
theorem strictMonoOn_tauOfX {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (tauOfX ρ) (Set.Ici (xStart ρ)) := by
  intro u hu v hv huv
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (tauOfX ρ)
    (fun t ↦ ‖deriv (hwPhase ρ) ((t : ℂ) + Complex.I * (steepestDescentY ρ t : ℂ))‖ ^ 2 /
      (deriv (hwPhase ρ) ((t : ℂ) + Complex.I * (steepestDescentY ρ t : ℂ))).re)
    huv ((continuousOn_tauOfX hρ).mono (fun t ht ↦ le_trans hu ht.1))
    (fun t ht ↦ hasDerivAt_tauOfX hρ (lt_of_le_of_lt hu ht.1))
  have hct : xStart ρ < c := lt_of_le_of_lt hu hc.1
  have hre_pos : 0 < (deriv (hwPhase ρ) ((c : ℂ) + Complex.I * (steepestDescentY ρ c : ℂ))).re :=
    deriv_hwPhase_re_pos hρ hct
  have hderiv_pos : 0 < ‖deriv (hwPhase ρ) ((c : ℂ) + Complex.I * (steepestDescentY ρ c : ℂ))‖ ^ 2 /
      (deriv (hwPhase ρ) ((c : ℂ) + Complex.I * (steepestDescentY ρ c : ℂ))).re :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at hre_pos))) hre_pos
  have hvu : 0 < v - u := sub_pos.mpr huv
  rw [eq_div_iff hvu.ne'] at hslope
  linarith [show 0 < tauOfX ρ v - tauOfX ρ u from hslope ▸ mul_pos hderiv_pos hvu]

/-- Limit `tauOfX ρ x → ∞` as `x → ∞` for `ρ > 0`. -/
theorem tendsto_tauOfX_atTop {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (tauOfX ρ) atTop atTop := by
  have hy_lt : ∀ᶠ x in atTop, steepestDescentY ρ x < Real.pi / 2 :=
    (tendsto_steepestDescentY_atTop hρ).eventually (eventually_lt_nhds Real.pi_div_two_pos)
  have hquad : Tendsto (fun x : ℝ ↦ x ^ 2 / 2 - Real.pi ^ 2 / 2 - leadingExponent ρ) atTop atTop :=
    Tendsto.atTop_add (Tendsto.atTop_add ((tendsto_pow_atTop (by norm_num : 2 ≠ 0) :
      Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop).atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
      (tendsto_const_nhds (x := -(Real.pi ^ 2 / 2))))
      (tendsto_const_nhds (x := -leadingExponent ρ)) |>.congr fun x ↦ by ring
  refine tendsto_atTop_mono' atTop ?_ hquad
  filter_upwards [eventually_gt_atTop (xStart ρ), hy_lt] with x hx hlt
  have hy : steepestDescentY ρ x ∈ Set.Ioo 0 Real.pi := steepestDescentY_mem_Ioo hρ hx
  have hcos_nonneg : 0 ≤ Real.cos (steepestDescentY ρ x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], hlt.le⟩
  have hcosh_nonneg : 0 ≤ ρ * Real.cosh x * Real.cos (steepestDescentY ρ x) :=
    mul_nonneg (mul_nonneg hρ.le (Real.cosh_pos x).le) hcos_nonneg
  have hpiy_nonneg : 0 ≤ Real.pi * steepestDescentY ρ x := mul_nonneg Real.pi_pos.le hy.1.le
  have hysq_le : steepestDescentY ρ x ^ 2 / 2 ≤ Real.pi ^ 2 / 2 := by
    have hsq : steepestDescentY ρ x ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ hy.1.le hy.2.le 2
    linarith
  rw [tauOfX_def, hwPhase_ofReal_add_I_mul_ofReal]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
  linarith

private lemma exists_tauOfX {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    ∃ x ∈ Set.Ici (xStart ρ), tauOfX ρ x = τ := by
  obtain ⟨b, hb_tau, hb_ge⟩ := ((tendsto_tauOfX_atTop hρ).eventually
    (eventually_ge_atTop τ)).and (eventually_ge_atTop (xStart ρ)) |>.exists
  have htau_a : tauOfX ρ (xStart ρ) ≤ τ := by rw [tauOfX_xStart hρ]; exact hτ
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hb_ge
    ((continuousOn_tauOfX hρ).mono (fun _ ht ↦ ht.1)) ⟨htau_a, hb_tau⟩
  exact ⟨x, hx_mem.1, hx_eq⟩

/-- Bijection `Set.BijOn (tauOfX ρ) (Set.Ici (xStart ρ)) (Set.Ici 0)` for `ρ > 0`. -/
theorem bijOn_tauOfX {ρ : ℝ} (hρ : 0 < ρ) :
    Set.BijOn (tauOfX ρ) (Set.Ici (xStart ρ)) (Set.Ici 0) := by
  refine ⟨fun x hx ↦ ?_, (strictMonoOn_tauOfX hρ).injOn, fun τ hτ ↦ exists_tauOfX hρ hτ⟩
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [Set.mem_Ici, tauOfX_xStart hρ]
  · exact Set.mem_Ici.mpr (tauOfX_xStart hρ ▸
      strictMonoOn_tauOfX hρ Set.self_mem_Ici hx hlt).le

/-- Real coordinate `x(τ)` along the steepest-descent contour for `τ ≥ 0`. -/
noncomputable def steepestDescentX (ρ τ : ℝ) : ℝ :=
  if h : 0 < ρ ∧ 0 ≤ τ then ((bijOn_tauOfX h.1).surjOn h.2).choose else xStart ρ

/-- Unfolding lemma for `steepestDescentX`. -/
theorem steepestDescentX_def (ρ τ : ℝ) :
    steepestDescentX ρ τ =
      if h : 0 < ρ ∧ 0 ≤ τ then ((bijOn_tauOfX h.1).surjOn h.2).choose else xStart ρ := rfl

private lemma xStart_le_steepestDescentX (ρ τ : ℝ) :
    xStart ρ ≤ steepestDescentX ρ τ := by
  rw [steepestDescentX_def]
  split_ifs with h
  · exact ((bijOn_tauOfX h.1).surjOn h.2).choose_spec.1
  · exact le_rfl

/-- Defining equation `tauOfX ρ (steepestDescentX ρ τ) = τ` for `ρ > 0` and `0 ≤ τ`. -/
theorem steepestDescentX_spec {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    tauOfX ρ (steepestDescentX ρ τ) = τ := by
  rw [steepestDescentX_def, dite_eq_left ⟨hρ, hτ⟩]
  exact ((bijOn_tauOfX hρ).surjOn hτ).choose_spec.2

private lemma steepestDescentX_tauOfX {ρ x : ℝ} (hρ : 0 < ρ) (hx : xStart ρ ≤ x) :
    steepestDescentX ρ (tauOfX ρ x) = x := by
  have hτ : 0 ≤ tauOfX ρ x := by
    rcases eq_or_lt_of_le hx with h_eq | hlt
    · rw [← h_eq, tauOfX_xStart hρ]
    · exact (tauOfX_xStart hρ ▸ strictMonoOn_tauOfX hρ Set.self_mem_Ici hx hlt).le
  exact (strictMonoOn_tauOfX hρ).injOn (xStart_le_steepestDescentX ρ _) hx
    (steepestDescentX_spec hρ hτ)

private lemma steepestDescentX_zero {ρ : ℝ} (hρ : 0 < ρ) :
    steepestDescentX ρ 0 = xStart ρ := by
  simpa [tauOfX_xStart hρ] using steepestDescentX_tauOfX hρ (le_refl (xStart ρ))

private lemma xStart_lt_steepestDescentX {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    xStart ρ < steepestDescentX ρ τ := by
  have hle : xStart ρ ≤ steepestDescentX ρ τ := xStart_le_steepestDescentX ρ _
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have h0 := steepestDescentX_spec hρ hτ.le
    rw [← heq, tauOfX_xStart hρ] at h0
    linarith
  · exact hlt

/-- Strict monotonicity of `steepestDescentX ρ` on `[0, ∞)`. -/
theorem strictMonoOn_steepestDescentX {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (steepestDescentX ρ) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  by_contra! hle
  have htau : tauOfX ρ (steepestDescentX ρ τ₂) ≤ tauOfX ρ (steepestDescentX ρ τ₁) :=
    (strictMonoOn_tauOfX hρ).monotoneOn (xStart_le_steepestDescentX ρ _)
      (xStart_le_steepestDescentX ρ _) hle
  rw [steepestDescentX_spec hρ hτ₂, steepestDescentX_spec hρ hτ₁] at htau
  linarith

/-- Continuity of `steepestDescentX ρ` on `[0, ∞)`. -/
theorem continuousOn_steepestDescentX {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (steepestDescentX ρ) (Set.Ici 0) := by
  intro τ hτ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x := steepestDescentX ρ τ
  have hx : xStart ρ ≤ x := xStart_le_steepestDescentX ρ _
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hx0 : x = xStart ρ := steepestDescentX_zero hρ
    set b := tauOfX ρ (xStart ρ + ε)
    have hb : 0 < b := by
      rw [← tauOfX_xStart hρ]
      exact strictMonoOn_tauOfX hρ Set.self_mem_Ici (by simp [hε.le]) (by linarith)
    refine ⟨b, hb, fun τ' hτ' hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ'] at hdist
    have hle : xStart ρ ≤ steepestDescentX ρ τ' := xStart_le_steepestDescentX ρ _
    have hlt : steepestDescentX ρ τ' < xStart ρ + ε := by
      by_contra! hge
      have htau : b ≤ tauOfX ρ (steepestDescentX ρ τ') :=
        (strictMonoOn_tauOfX hρ).monotoneOn (by simp [hε.le]) hle hge
      rw [steepestDescentX_spec hρ hτ'] at htau
      linarith
    rw [steepestDescentX_zero hρ, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hx_lt : xStart ρ < x := xStart_lt_steepestDescentX hρ hτ_pos
    set δx := min (ε / 2) ((x - xStart ρ) / 2)
    have hδx : 0 < δx := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx_lt))
    have hx1 : xStart ρ < x - δx := by
      linarith [min_le_right (ε / 2) ((x - xStart ρ) / 2)]
    set a := tauOfX ρ (x - δx)
    set b := tauOfX ρ (x + δx)
    have ha : a < τ := by
      simpa [a, x, steepestDescentX_spec hρ hτ] using
        strictMonoOn_tauOfX hρ hx1.le hx (sub_lt_self x hδx)
    have hb : τ < b := by
      simpa [b, x, steepestDescentX_spec hρ hτ] using
        strictMonoOn_tauOfX hρ hx (le_trans hx (by linarith)) (lt_add_of_pos_right x hδx)
    refine ⟨min (τ - a) (b - τ), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun τ' hτ' hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hlt1 : a < tauOfX ρ (steepestDescentX ρ τ') := by
      rw [steepestDescentX_spec hρ hτ']
      linarith [min_le_left (τ - a) (b - τ)]
    have hlt2 : tauOfX ρ (steepestDescentX ρ τ') < b := by
      rw [steepestDescentX_spec hρ hτ']
      linarith [min_le_right (τ - a) (b - τ)]
    have hx' : xStart ρ ≤ steepestDescentX ρ τ' := xStart_le_steepestDescentX ρ _
    have hg1 : x - δx < steepestDescentX ρ τ' := by
      by_contra! hle
      exact hlt1.not_ge ((strictMonoOn_tauOfX hρ).monotoneOn hx' hx1.le hle)
    have hg2 : steepestDescentX ρ τ' < x + δx := by
      by_contra! hle
      exact hlt2.not_ge ((strictMonoOn_tauOfX hρ).monotoneOn (le_trans hx (by linarith)) hx' hle)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left (ε / 2) ((x - xStart ρ) / 2)],
      by linarith [min_le_left (ε / 2) ((x - xStart ρ) / 2)]⟩

/-- Limit `steepestDescentX ρ τ → ∞` as `τ → ∞` for `ρ > 0`. -/
theorem tendsto_steepestDescentX_atTop {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (steepestDescentX ρ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set x := max (xStart ρ) M
  have hx : xStart ρ ≤ x := le_max_left _ _
  have hτ : 0 ≤ tauOfX ρ x := by
    rcases eq_or_lt_of_le hx with h_eq | hlt
    · rw [← h_eq, tauOfX_xStart hρ]
    · exact (tauOfX_xStart hρ ▸ strictMonoOn_tauOfX hρ Set.self_mem_Ici hx hlt).le
  refine ⟨tauOfX ρ x, fun τ' hτ' ↦ ?_⟩
  have hmono := (strictMonoOn_steepestDescentX hρ).monotoneOn hτ (le_trans hτ hτ') hτ'
  rw [steepestDescentX_tauOfX hρ hx] at hmono
  exact le_trans (le_max_right _ _) hmono

/-- Steepest-descent contour `ξ(τ)` in `ℂ`, equal to `saddlePoint ρ` for `τ ≤ 0` and
`steepestDescentX ρ τ + i steepestDescentY ρ (steepestDescentX ρ τ)` for `τ > 0`. -/
noncomputable def steepestDescentPath (ρ τ : ℝ) : ℂ :=
  if τ ≤ 0 then saddlePoint ρ else
    (steepestDescentX ρ τ : ℂ) + Complex.I * (steepestDescentY ρ (steepestDescentX ρ τ) : ℂ)

/-- Unfolding lemma for `steepestDescentPath`. -/
theorem steepestDescentPath_def (ρ τ : ℝ) :
    steepestDescentPath ρ τ =
      if τ ≤ 0 then saddlePoint ρ else
        (steepestDescentX ρ τ : ℂ) + Complex.I * (steepestDescentY ρ (steepestDescentX ρ τ) : ℂ) :=
  rfl

/-- Starting point `steepestDescentPath ρ 0 = saddlePoint ρ`. -/
theorem steepestDescentPath_zero (ρ : ℝ) : steepestDescentPath ρ 0 = saddlePoint ρ := by
  rw [steepestDescentPath_def, ite_eq_left le_rfl]

private lemma steepestDescentPath_eq {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    steepestDescentPath ρ τ =
      (steepestDescentX ρ τ : ℂ) + Complex.I * (steepestDescentY ρ (steepestDescentX ρ τ) : ℂ) := by
  rw [steepestDescentPath_def]
  split_ifs with h
  · have h0 : τ = 0 := le_antisymm h hτ
    subst h0
    rw [steepestDescentX_zero hρ, steepestDescentY_xStart, ← saddlePoint_re_eq hρ]
    simpa [mul_comm] using (Complex.re_add_im (saddlePoint ρ)).symm
  · rfl

/-- Real part of `steepestDescentPath ρ τ` for `ρ > 0` and `0 ≤ τ`. -/
theorem steepestDescentPath_re {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    (steepestDescentPath ρ τ).re = steepestDescentX ρ τ := by
  rw [steepestDescentPath_eq hρ hτ]
  simp

/-- Imaginary part of `steepestDescentPath ρ τ` for `ρ > 0` and `0 ≤ τ`. -/
theorem steepestDescentPath_im {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    (steepestDescentPath ρ τ).im = steepestDescentY ρ (steepestDescentX ρ τ) := by
  rw [steepestDescentPath_eq hρ hτ]
  simp

/-- Phase evaluation `hwPhase ρ (steepestDescentPath ρ τ) = leadingExponent ρ + τ` for `ρ > 0`
and `0 ≤ τ`. -/
theorem hwPhase_steepestDescentPath {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    hwPhase ρ (steepestDescentPath ρ τ) = ((leadingExponent ρ + τ : ℝ) : ℂ) := by
  rw [steepestDescentPath_eq hρ hτ]
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    linarith [steepestDescentX_spec hρ hτ, tauOfX_def ρ (steepestDescentX ρ τ)]
  · simp only [Complex.ofReal_im]
    exact hwPhase_im_steepestDescentY hρ (xStart_le_steepestDescentX ρ _)

/-- Quadrant containment for `steepestDescentPath ρ τ` when `ρ > 0` and `τ > 0`. -/
theorem steepestDescentPath_quadrant {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    0 < (steepestDescentPath ρ τ).re ∧ (steepestDescentPath ρ τ).im ∈ Set.Ioo 0 Real.pi := by
  rw [steepestDescentPath_re hρ hτ.le, steepestDescentPath_im hρ hτ.le]
  have hx : xStart ρ < steepestDescentX ρ τ := xStart_lt_steepestDescentX hρ hτ
  exact ⟨lt_of_le_of_lt (xStart_nonneg hρ) hx, steepestDescentY_mem_Ioo hρ hx⟩

/-- Quadrant containment for the shifted path `steepestDescentPath 1 τ - i π` when `τ > 0`. -/
theorem steepestDescentPath_one_sub_quadrant {τ : ℝ} (hτ : 0 < τ) :
    0 < (steepestDescentPath 1 τ - Complex.I * Real.pi).re ∧
      (steepestDescentPath 1 τ - Complex.I * Real.pi).im ∈ Set.Ioo (-Real.pi) 0 := by
  have hq := steepestDescentPath_quadrant zero_lt_one hτ
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
    Complex.mul_im, one_mul, zero_add]
  exact ⟨hq.1, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩

/-- Non-vanishing of `deriv (hwPhase ρ)` along `steepestDescentPath ρ τ` for `ρ > 0` and `τ > 0`. -/
theorem deriv_hwPhase_steepestDescentPath_ne_zero {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    deriv (hwPhase ρ) (steepestDescentPath ρ τ) ≠ 0 := by
  rw [steepestDescentPath_eq hρ hτ.le]
  have hre := deriv_hwPhase_re_pos hρ (xStart_lt_steepestDescentX hρ hτ)
  intro h0
  simp [h0] at hre

/-- Continuity of `steepestDescentPath ρ` on `[0, ∞)`. -/
theorem continuousOn_steepestDescentPath {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (steepestDescentPath ρ) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun τ : ℝ ↦
      (steepestDescentX ρ τ : ℂ) + Complex.I * (steepestDescentY ρ (steepestDescentX ρ τ) : ℂ))
      (Set.Ici 0) := by
    refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_steepestDescentX hρ)).add ?_
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact (continuousOn_steepestDescentY hρ).comp (continuousOn_steepestDescentX hρ)
      (fun τ _ ↦ xStart_le_steepestDescentX ρ _)
  exact hcont.congr (fun τ hτ ↦ steepestDescentPath_eq hρ hτ)

/-- Derivative `HasDerivAt (steepestDescentPath ρ)` equal to `1 / deriv (hwPhase ρ) (ξ(τ))`
for `ρ > 0` and `τ > 0`. -/
theorem hasDerivAt_steepestDescentPath {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    HasDerivAt (steepestDescentPath ρ)
      (1 / deriv (hwPhase ρ) (steepestDescentPath ρ τ)) τ := by
  let x := steepestDescentX ρ τ
  have hx : xStart ρ < x := xStart_lt_steepestDescentX hρ hτ
  obtain ⟨hγ, htau⟩ := hasDerivAt_curve_and_tauOfX hρ hx
  set ξ := (x : ℂ) + Complex.I * (steepestDescentY ρ x : ℂ)
  set w := deriv (hwPhase ρ) ξ
  have hwre_pos : 0 < w.re := deriv_hwPhase_re_pos hρ hx
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at hwre_pos)
  have htau'_ne : ‖w‖ ^ 2 / w.re ≠ 0 := div_ne_zero (pow_ne_zero 2 hwnorm_pos.ne') hwre_pos.ne'
  have hcontX : ContinuousAt (steepestDescentX ρ) τ :=
    (continuousOn_steepestDescentX hρ).continuousAt
      (mem_of_superset (isOpen_Ioi.mem_nhds hτ) Set.Ioi_subset_Ici_self)
  have hleft : ∀ᶠ σ in 𝓝 τ, tauOfX ρ (steepestDescentX ρ σ) = σ :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hτ) fun σ hσ ↦ steepestDescentX_spec hρ hσ.le
  have hX : HasDerivAt (steepestDescentX ρ) (‖w‖ ^ 2 / w.re)⁻¹ τ :=
    HasDerivAt.of_local_left_inverse hcontX htau htau'_ne hleft
  have hγ' : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (steepestDescentY ρ t : ℂ))
      (((w.re : ℂ) - Complex.I * (w.im : ℂ)) / (w.re : ℂ)) x := hγ
  have hcomp := HasDerivAt.scomp τ hγ' hX
  have heq : (fun σ : ℝ ↦ (steepestDescentX ρ σ : ℂ) +
      Complex.I * (steepestDescentY ρ (steepestDescentX ρ σ) : ℂ)) =ᶠ[𝓝 τ]
      steepestDescentPath ρ :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hτ) fun σ hσ ↦ (steepestDescentPath_eq hρ hσ.le).symm
  have hpath := hcomp.congr_of_eventuallyEq heq.symm
  have hderiv_eq : (‖w‖ ^ 2 / w.re)⁻¹ •
      (((w.re : ℂ) - Complex.I * (w.im : ℂ)) / (w.re : ℂ)) =
      1 / deriv (hwPhase ρ) (steepestDescentPath ρ τ) := by
    rw [steepestDescentPath_eq hρ hτ.le]
    have hsmul : (‖w‖ ^ 2 / w.re)⁻¹ •
        (((w.re : ℂ) - Complex.I * (w.im : ℂ)) / (w.re : ℂ)) =
        (((w.re / ‖w‖ ^ 2 : ℝ) : ℂ)) *
          (((w.re : ℂ) - Complex.I * (w.im : ℂ)) / (w.re : ℂ)) := by
      rw [inv_div]; rfl
    rw [hsmul]
    have hprod : w * ((w.re : ℂ) - Complex.I * (w.im : ℂ)) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      apply Complex.ext <;> simp; ring
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hwre_pos
    have hwreC : (w.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwre_pos.ne'
    have hnormC : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hwnorm_pos.ne')
    calc (((w.re / ‖w‖ ^ 2 : ℝ) : ℂ)) * (((w.re : ℂ) - Complex.I * (w.im : ℂ)) / (w.re : ℂ))
      _ = ((w.re : ℂ) - Complex.I * (w.im : ℂ)) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; field_simp [hwreC, hnormC]
      _ = 1 / w := by
          rw [div_eq_div_iff hnormC hw_ne, one_mul, mul_comm, hprod]
  exact hderiv_eq ▸ hpath

/-- Shifted phase equation `(ξ(τ) - i π)^2 / 2 - cosh(ξ(τ) - i π) + 1 = τ` for `ρ = 1` and
`0 ≤ τ`. -/
theorem steepestDescentPath_one_sub_eq {τ : ℝ} (hτ : 0 ≤ τ) :
    (steepestDescentPath 1 τ - Complex.I * Real.pi) ^ 2 / 2 -
      Complex.cosh (steepestDescentPath 1 τ - Complex.I * Real.pi) + 1 = (τ : ℂ) := by
  set ζ := steepestDescentPath 1 τ - Complex.I * Real.pi
  have h1 := hwPhase_one_add_I_mul_pi_sub ζ
  have hadd : ζ + Complex.I * Real.pi = steepestDescentPath 1 τ := sub_add_cancel _ _
  rw [hadd, hwPhase_steepestDescentPath zero_lt_one hτ, hwPhase_one_I_mul_pi,
    leadingExponent_one] at h1
  push_cast at h1
  linear_combination -h1


end

end Papers.arxiv_2504_04992

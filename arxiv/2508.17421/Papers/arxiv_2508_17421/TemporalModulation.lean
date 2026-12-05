module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.Ermakov

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Involutory Temporal Modulation Transformation and Time-Reparametrization Maps

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
involutory temporal modulation transformation `T^*` in Section 3 (`lines 292–296`, Eq. `(21)`) of
Colin Rogers and Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction:
nonlinear superposition principle and reciprocal transformation applications*
(`arXiv:2508.17421v2`), given by `dt^* = ρ(t)^{-2} dt`, `x^* = x`, `u^* = ρ(t)^{-1} u` augmented
by `ρ^* = ρ^{-1}`, establishing the involutory law `T^{**} = I` both at the integral coordinate
level and for mutually inverse time-reparametrization diffeomorphism pairs.

## Main declarations

* `Papers.arxiv_2508_17421.modulatedTimeCoord`,
  `Papers.arxiv_2508_17421.hasDerivAt_modulatedTimeCoord`,
  `Papers.arxiv_2508_17421.deriv_modulatedTimeCoord`,
  `Papers.arxiv_2508_17421.strictMono_modulatedTimeCoord`,
  `Papers.arxiv_2508_17421.modulatedTimeCoord_dual_involutive`: the integral time-modulation
  coordinate `t^*(t) = t^*_0 + ∫_{t_0}^t ρ(s)^{-2} ds`, its differentiation and strict monotonicity
  for continuous positive `ρ`, and the integral involutory identity `T^{**} = I` under
  `ρ^*(t^*(t)) = ρ(t)^{-1}`.
* `Papers.arxiv_2508_17421.IsTemporalModulationMapOn`,
  `Papers.arxiv_2508_17421.IsTemporalModulationMap`,
  `Papers.arxiv_2508_17421.dualTemporalModulation`,
  `Papers.arxiv_2508_17421.temporalModulationField`,
  `Papers.arxiv_2508_17421.temporalModulationDomain`,
  `Papers.arxiv_2508_17421.IsTemporalModulationMapOn.dual`,
  `Papers.arxiv_2508_17421.IsTemporalModulationMap.dual`,
  `Papers.arxiv_2508_17421.dualTemporalModulation_involutive_on`,
  `Papers.arxiv_2508_17421.dualTemporalModulation_involutive`,
  `Papers.arxiv_2508_17421.temporalModulationField_involutive_on`,
  `Papers.arxiv_2508_17421.temporalModulationField_involutive`,
  `Papers.arxiv_2508_17421.temporalModulationDomain_involutive`: mutually inverse
  time-reparametrization diffeomorphism pairs `(τ, τInv)` with `τ'(t) = ρ(t)^{-2}` and
  `(τInv)'(t^*) = ρ(τInv(t^*))^2`, the dual modulation `ρ^*(t^*) = ρ(τInv(t^*))^{-1}`, the
  gauge-rescaled field `u^*(x^*, t^*) = ρ(τInv(t^*))^{-1} u(x^*, τInv(t^*))`, and their involutory
  laws.

## Source correspondence

- `OCNMP__3_.tex`, Section 3 (`lines 292–296`, Eq. `(21)`):
  - Transformation `T^*` (`dt^* = ρ^{-2}(t) dt`, `x^* = x`, `u^* = ρ^{-1}(t) u`) and involutory law
    `T^{**} = I` under `ρ^* = ρ^{-1}`:
    `Papers.arxiv_2508_17421.modulatedTimeCoord`,
    `Papers.arxiv_2508_17421.continuous_zpow_neg_two_of_pos`,
    `Papers.arxiv_2508_17421.hasStrictDerivAt_modulatedTimeCoord`,
    `Papers.arxiv_2508_17421.hasDerivAt_modulatedTimeCoord`,
    `Papers.arxiv_2508_17421.differentiable_modulatedTimeCoord`,
    `Papers.arxiv_2508_17421.deriv_modulatedTimeCoord`,
    `Papers.arxiv_2508_17421.strictMono_modulatedTimeCoord`,
    `Papers.arxiv_2508_17421.modulatedTimeCoord_dual_involutive`,
    `Papers.arxiv_2508_17421.IsTemporalModulationMapOn`,
    `Papers.arxiv_2508_17421.IsTemporalModulationMap`,
    `Papers.arxiv_2508_17421.dualTemporalModulation`,
    `Papers.arxiv_2508_17421.hasDerivAt_dualTemporalModulation`,
    `Papers.arxiv_2508_17421.deriv_dualTemporalModulation`,
    `Papers.arxiv_2508_17421.differentiableAt_dualTemporalModulation_iff`,
    `Papers.arxiv_2508_17421.temporalModulationField`,
    `Papers.arxiv_2508_17421.temporalModulationField_eq_ermakovGaugeScale`,
    `Papers.arxiv_2508_17421.temporalModulationDomain`,
    `Papers.arxiv_2508_17421.IsTemporalModulationMapOn.dual`,
    `Papers.arxiv_2508_17421.IsTemporalModulationMap.dual`,
    `Papers.arxiv_2508_17421.dualTemporalModulation_involutive_on`,
    `Papers.arxiv_2508_17421.dualTemporalModulation_involutive`,
    `Papers.arxiv_2508_17421.temporalModulationField_involutive_on`,
    `Papers.arxiv_2508_17421.temporalModulationField_involutive`,
    `Papers.arxiv_2508_17421.temporalModulationDomain_involutive`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Integral Time-Modulation Coordinate, Diffeomorphism Action, and Involution -/

/-- Integral time-modulation coordinate `t^*(t) = t^*_0 + ∫_{t_0}^t ρ(s)^{-2} ds` integrating the
differential relation `dt^* = ρ(t)^{-2} dt` from `t_0` to `t` with anchor value `t^*(t_0) = t^*_0`.
-/
noncomputable def modulatedTimeCoord (ρ : ℝ → ℝ) (t₀ tStar₀ t : ℝ) : ℝ :=
  tStar₀ + ∫ s in t₀..t, (ρ s) ^ (-2 : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.modulatedTimeCoord`. -/
theorem modulatedTimeCoord_def (ρ : ℝ → ℝ) (t₀ tStar₀ : ℝ) :
    modulatedTimeCoord ρ t₀ tStar₀ = fun t ↦ tStar₀ + ∫ s in t₀..t, (ρ s) ^ (-2 : ℤ) := by rfl

@[simp, grind =] theorem modulatedTimeCoord_apply (ρ : ℝ → ℝ) (t₀ tStar₀ t : ℝ) :
    modulatedTimeCoord ρ t₀ tStar₀ t = tStar₀ + ∫ s in t₀..t, (ρ s) ^ (-2 : ℤ) := by rfl

/-- Evaluation of `Papers.arxiv_2508_17421.modulatedTimeCoord` at the anchor time `t = t₀`. -/
@[grind =] theorem modulatedTimeCoord_self (ρ : ℝ → ℝ) (t₀ tStar₀ : ℝ) :
    modulatedTimeCoord ρ t₀ tStar₀ t₀ = tStar₀ := by
  simp [modulatedTimeCoord_apply]

/-- Global continuity of `s ↦ (ρ s) ^ (-2 : ℤ)` for continuous everywhere strictly positive
`ρ : ℝ → ℝ`. -/
theorem continuous_zpow_neg_two_of_pos {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) : Continuous (fun s ↦ (ρ s) ^ (-2 : ℤ)) := by
  have heq : (fun s ↦ (ρ s) ^ (-2 : ℤ)) = fun s ↦ ((ρ s) ^ 2)⁻¹ := by
    ext s; rw [zpow_neg, zpow_ofNat]
  rw [heq]
  exact (hρ_cont.pow 2).inv₀ fun s ↦ pow_ne_zero 2 (hρ_pos s).ne'

/-- Strict derivative `dt^*/dt = ρ(t)^{-2}` of `Papers.arxiv_2508_17421.modulatedTimeCoord` for
continuous everywhere strictly positive modulation `ρ`. -/
theorem hasStrictDerivAt_modulatedTimeCoord {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (t₀ tStar₀ t : ℝ) :
    HasStrictDerivAt (modulatedTimeCoord ρ t₀ tStar₀) ((ρ t) ^ (-2 : ℤ)) t :=
  ((continuous_zpow_neg_two_of_pos hρ_cont hρ_pos).integral_hasStrictDerivAt t₀ t).const_add tStar₀

/-- Pointwise derivative `HasDerivAt` of `Papers.arxiv_2508_17421.modulatedTimeCoord` for
continuous everywhere strictly positive `ρ`. -/
theorem hasDerivAt_modulatedTimeCoord {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (t₀ tStar₀ t : ℝ) :
    HasDerivAt (modulatedTimeCoord ρ t₀ tStar₀) ((ρ t) ^ (-2 : ℤ)) t :=
  (hasStrictDerivAt_modulatedTimeCoord hρ_cont hρ_pos t₀ tStar₀ t).hasDerivAt

/-- Global differentiability of `Papers.arxiv_2508_17421.modulatedTimeCoord` for continuous
everywhere strictly positive `ρ`. -/
theorem differentiable_modulatedTimeCoord {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (t₀ tStar₀ : ℝ) :
    Differentiable ℝ (modulatedTimeCoord ρ t₀ tStar₀) :=
  fun t ↦ (hasDerivAt_modulatedTimeCoord hρ_cont hρ_pos t₀ tStar₀ t).differentiableAt

/-- Explicit `deriv` formula `deriv (modulatedTimeCoord ρ t₀ tStar₀) t = (ρ t) ^ (-2 : ℤ)` for
continuous everywhere strictly positive `ρ`. -/
theorem deriv_modulatedTimeCoord {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (t₀ tStar₀ t : ℝ) :
    deriv (modulatedTimeCoord ρ t₀ tStar₀) t = (ρ t) ^ (-2 : ℤ) :=
  (hasDerivAt_modulatedTimeCoord hρ_cont hρ_pos t₀ tStar₀ t).deriv

/-- Strict monotonicity of `Papers.arxiv_2508_17421.modulatedTimeCoord` on `ℝ` for continuous
everywhere strictly positive `ρ`. -/
theorem strictMono_modulatedTimeCoord {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (t₀ tStar₀ : ℝ) :
    StrictMono (modulatedTimeCoord ρ t₀ tStar₀) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [deriv_modulatedTimeCoord hρ_cont hρ_pos t₀ tStar₀ t, zpow_neg, zpow_ofNat]
  exact inv_pos.mpr (sq_pos_of_pos (hρ_pos t))

/-- **Integral-level involutory law `T^{**} = I` for
`Papers.arxiv_2508_17421.modulatedTimeCoord`.** If `ρ` is continuous and strictly positive on `ℝ`,
and `ρStar` is continuous on `ℝ` and satisfies the dual modulation relation
`ρStar (modulatedTimeCoord ρ t₀ tStar₀ t) = (ρ t)⁻¹` for every `t : ℝ`, then composing
`modulatedTimeCoord ρStar tStar₀ t₀` with `modulatedTimeCoord ρ t₀ tStar₀` recovers the identity
everywhere on `ℝ`. -/
theorem modulatedTimeCoord_dual_involutive {ρ ρStar : ℝ → ℝ} {t₀ tStar₀ : ℝ}
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ t : ℝ, 0 < ρ t) (hρStar_cont : Continuous ρStar)
    (hρStar : ∀ t : ℝ, ρStar (modulatedTimeCoord ρ t₀ tStar₀ t) = (ρ t)⁻¹) (t : ℝ) :
    modulatedTimeCoord ρStar tStar₀ t₀ (modulatedTimeCoord ρ t₀ tStar₀ t) = t := by
  let τ : ℝ → ℝ := modulatedTimeCoord ρ t₀ tStar₀
  have hτ_diff : Differentiable ℝ τ := differentiable_modulatedTimeCoord hρ_cont hρ_pos t₀ tStar₀
  have hτ_mono : StrictMono τ := strictMono_modulatedTimeCoord hρ_cont hρ_pos t₀ tStar₀
  let g : ℝ → ℝ := fun w ↦ modulatedTimeCoord ρStar tStar₀ t₀ (τ w) - w
  have hg_deriv : ∀ w : ℝ, HasDerivAt g 0 w := by
    intro w
    let a₁ : ℝ := min t₀ w - 1
    let b₁ : ℝ := max t₀ w + 1
    have ha₁_le_b₁ : a₁ ≤ b₁ := by
      dsimp only [a₁, b₁]; linarith [min_le_left t₀ w, le_max_left t₀ w]
    have himg : Icc (τ a₁) (τ b₁) ⊆ τ '' Icc a₁ b₁ :=
      intermediate_value_Icc ha₁_le_b₁ hτ_diff.continuous.continuousOn
    have hne_on : ∀ s ∈ Icc (τ a₁) (τ b₁), ρStar s ≠ 0 := by
      intro s hs
      rcases himg hs with ⟨r, _, rfl⟩
      exact (show 0 < ρStar (τ r) by rw [hρStar r]; exact inv_pos.mpr (hρ_pos r)).ne'
    have hcontOn : ContinuousOn (fun s ↦ (ρStar s) ^ (-2 : ℤ)) (Icc (τ a₁) (τ b₁)) := by
      have heq : EqOn (fun s ↦ ((ρStar s) ^ 2)⁻¹) (fun s ↦ (ρStar s) ^ (-2 : ℤ))
          (Icc (τ a₁) (τ b₁)) := fun s _ ↦ by dsimp only; rw [zpow_neg, zpow_ofNat]
      exact ((hρStar_cont.continuousOn.pow 2).inv₀
        fun s hs ↦ pow_ne_zero 2 (hne_on s hs)).congr heq.symm
    have ht₀_mem : τ t₀ ∈ Icc (τ a₁) (τ b₁) :=
      ⟨(hτ_mono (by dsimp only [a₁]; linarith [min_le_left t₀ w])).le,
        (hτ_mono (by dsimp only [b₁]; linarith [le_max_left t₀ w])).le⟩
    have hw_ioo : τ w ∈ Ioo (τ a₁) (τ b₁) :=
      ⟨hτ_mono (by dsimp only [a₁]; linarith [min_le_right t₀ w]),
        hτ_mono (by dsimp only [b₁]; linarith [le_max_right t₀ w])⟩
    have huIcc : uIcc tStar₀ (τ w) ⊆ Icc (τ a₁) (τ b₁) := by
      have h0 : tStar₀ = τ t₀ := (modulatedTimeCoord_self ρ t₀ tStar₀).symm
      rw [h0]
      exact OrdConnected.uIcc_subset ordConnected_Icc ht₀_mem (Ioo_subset_Icc_self hw_ioo)
    have hint : IntervalIntegrable (fun s ↦ (ρStar s) ^ (-2 : ℤ)) volume tStar₀ (τ w) :=
      (hcontOn.mono huIcc).intervalIntegrable
    have hcontAt : ContinuousAt (fun s ↦ (ρStar s) ^ (-2 : ℤ)) (τ w) :=
      (hcontOn.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hw_ioo)
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ (ρStar s) ^ (-2 : ℤ)) (𝓝 (τ w)) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hcontOn.mono Ioo_subset_Icc_self) (τ w) hw_ioo
    have hd_outer : HasDerivAt (modulatedTimeCoord ρStar tStar₀ t₀)
        ((ρStar (τ w)) ^ (-2 : ℤ)) (τ w) :=
      (intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt).const_add t₀
    have hd_comp := hd_outer.comp w (hasDerivAt_modulatedTimeCoord hρ_cont hρ_pos t₀ tStar₀ w)
    refine (hd_comp.sub (hasDerivAt_id w)).congr_deriv ?_
    have hne : ρ w ≠ 0 := (hρ_pos w).ne'
    rw [hρStar w, inv_zpow, ← zpow_neg, neg_neg, zpow_ofNat, zpow_neg, zpow_ofNat,
      mul_inv_cancel₀ (pow_ne_zero 2 hne), sub_self]
  have hg_const : g t = g t₀ :=
    is_const_of_deriv_eq_zero (fun w ↦ (hg_deriv w).differentiableAt)
      (fun w ↦ (hg_deriv w).deriv) t t₀
  have hg_zero : g t₀ = 0 := by
    dsimp only [g, τ]; rw [modulatedTimeCoord_self, modulatedTimeCoord_self, sub_self]
  linarith [hg_const, hg_zero]

/-- Mutually inverse time-reparametrization diffeomorphism pair `(τ, τInv)` between open time
domains `T` and `TStar` associated with a positive modulation `ρ`, satisfying `τ'(t) = ρ(t)^{-2}` on
`T` and `(τInv)'(t^*) = ρ(τInv(t^*))^2` on `TStar`. -/
def IsTemporalModulationMapOn (ρ τ τInv : ℝ → ℝ) (T TStar : Set ℝ) : Prop :=
  IsOpen T ∧ IsOpen TStar ∧
  (∀ t ∈ T, τ t ∈ TStar ∧ τInv (τ t) = t ∧ 0 < ρ t ∧ HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t) ∧
  (∀ tStar ∈ TStar, τInv tStar ∈ T ∧ τ (τInv tStar) = tStar ∧
    HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem isTemporalModulationMapOn_def (ρ τ τInv : ℝ → ℝ) (T TStar : Set ℝ) :
    IsTemporalModulationMapOn ρ τ τInv T TStar =
      (IsOpen T ∧ IsOpen TStar ∧
        (∀ t ∈ T, τ t ∈ TStar ∧ τInv (τ t) = t ∧ 0 < ρ t ∧ HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t) ∧
        (∀ tStar ∈ TStar, τInv tStar ∈ T ∧ τ (τInv tStar) = tStar ∧
          HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar)) := by rfl

@[grind =] theorem isTemporalModulationMapOn_iff {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ} :
    IsTemporalModulationMapOn ρ τ τInv T TStar ↔
      IsOpen T ∧ IsOpen TStar ∧
      (∀ t ∈ T, τ t ∈ TStar ∧ τInv (τ t) = t ∧ 0 < ρ t ∧ HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t) ∧
      (∀ tStar ∈ TStar, τInv tStar ∈ T ∧ τ (τInv tStar) = tStar ∧
        HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar) := by rfl

section TemporalModulationMapOnProjections

variable {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}

/-- Openness of the source time domain `T` under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.isOpen_source
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) : IsOpen T :=
  (isTemporalModulationMapOn_iff.mp h).1

/-- Openness of the target time domain `TStar` under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.isOpen_target
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) : IsOpen TStar :=
  (isTemporalModulationMapOn_iff.mp h).2.1

/-- Forward mapping `t ∈ T → τ t ∈ TStar` from
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.mapsTo
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {t : ℝ} (ht : t ∈ T) :
    τ t ∈ TStar := ((isTemporalModulationMapOn_iff.mp h).2.2.1 t ht).1

/-- Inverse mapping `tStar ∈ TStar → τInv tStar ∈ T` from
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.mapsTo_inv
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar) :
    τInv tStar ∈ T := ((isTemporalModulationMapOn_iff.mp h).2.2.2 tStar htStar).1

/-- Left-inverse law `τInv (τ t) = t` on `T` from
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.left_inv
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {t : ℝ} (ht : t ∈ T) :
    τInv (τ t) = t := ((isTemporalModulationMapOn_iff.mp h).2.2.1 t ht).2.1

/-- Right-inverse law `τ (τInv tStar) = tStar` on `TStar` from
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.right_inv
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar) :
    τ (τInv tStar) = tStar := ((isTemporalModulationMapOn_iff.mp h).2.2.2 tStar htStar).2.1

/-- Strict positivity `0 < ρ t` on `T` from
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.rho_pos
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {t : ℝ} (ht : t ∈ T) :
    0 < ρ t := ((isTemporalModulationMapOn_iff.mp h).2.2.1 t ht).2.2.1

/-- Forward derivative `HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t` on `T` from
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.hasDerivAt
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t := ((isTemporalModulationMapOn_iff.mp h).2.2.1 t ht).2.2.2

/-- Inverse derivative `HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar` on `TStar` from
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.hasDerivAt_inv
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar) :
    HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar :=
  ((isTemporalModulationMapOn_iff.mp h).2.2.2 tStar htStar).2.2

end TemporalModulationMapOnProjections

/-- The identity time reparametrization on any open set `T ⊆ ℝ` satisfies
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn` with unit modulation `ρ = 1`. -/
theorem isTemporalModulationMapOn_const_one_id {T : Set ℝ} (hT : IsOpen T) :
    IsTemporalModulationMapOn (fun _ ↦ 1) id id T T :=
  isTemporalModulationMapOn_iff.mpr
    ⟨hT, hT, fun t ht ↦ ⟨ht, rfl, zero_lt_one, by simpa using hasDerivAt_id t⟩,
      fun tStar htStar ↦ ⟨htStar, rfl, by simpa using hasDerivAt_id tStar⟩⟩

/-- Global time-reparametrization diffeomorphism pair `(τ, τInv)` on `ℝ` associated with a positive
modulation `ρ`, satisfying `τ'(t) = ρ(t)^{-2}` and `(τInv)'(t^*) = ρ(τInv(t^*))^2` everywhere. -/
def IsTemporalModulationMap (ρ τ τInv : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, τInv (τ t) = t ∧ 0 < ρ t ∧ HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t) ∧
  (∀ tStar : ℝ, τ (τInv tStar) = tStar ∧ HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem isTemporalModulationMap_def (ρ τ τInv : ℝ → ℝ) :
    IsTemporalModulationMap ρ τ τInv =
      ((∀ t : ℝ, τInv (τ t) = t ∧ 0 < ρ t ∧ HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t) ∧
        (∀ tStar : ℝ, τ (τInv tStar) = tStar ∧
          HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar)) := by rfl

@[grind =] theorem isTemporalModulationMap_iff {ρ τ τInv : ℝ → ℝ} :
    IsTemporalModulationMap ρ τ τInv ↔
      (∀ t : ℝ, τInv (τ t) = t ∧ 0 < ρ t ∧ HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t) ∧
      (∀ tStar : ℝ, τ (τInv tStar) = tStar ∧
        HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar) := by rfl

section TemporalModulationMapProjections

variable {ρ τ τInv : ℝ → ℝ}

/-- Left-inverse law `τInv (τ t) = t` on `ℝ` from
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem IsTemporalModulationMap.left_inv
    (h : IsTemporalModulationMap ρ τ τInv) (t : ℝ) :
    τInv (τ t) = t := ((isTemporalModulationMap_iff.mp h).1 t).1

/-- Right-inverse law `τ (τInv tStar) = tStar` on `ℝ` from
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem IsTemporalModulationMap.right_inv
    (h : IsTemporalModulationMap ρ τ τInv) (tStar : ℝ) :
    τ (τInv tStar) = tStar := ((isTemporalModulationMap_iff.mp h).2 tStar).1

/-- Global strict positivity `0 < ρ t` from
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem IsTemporalModulationMap.rho_pos
    (h : IsTemporalModulationMap ρ τ τInv) (t : ℝ) :
    0 < ρ t := ((isTemporalModulationMap_iff.mp h).1 t).2.1

/-- Forward derivative `HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t` on `ℝ` from
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem IsTemporalModulationMap.hasDerivAt
    (h : IsTemporalModulationMap ρ τ τInv) (t : ℝ) :
    HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t := ((isTemporalModulationMap_iff.mp h).1 t).2.2

/-- Inverse derivative `HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar` on `ℝ` from
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem IsTemporalModulationMap.hasDerivAt_inv
    (h : IsTemporalModulationMap ρ τ τInv) (tStar : ℝ) :
    HasDerivAt τInv ((ρ (τInv tStar)) ^ 2) tStar :=
  ((isTemporalModulationMap_iff.mp h).2 tStar).2

end TemporalModulationMapProjections

/-- `Papers.arxiv_2508_17421.IsTemporalModulationMapOn` on `Set.univ` is equivalent to
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem isTemporalModulationMapOn_univ {ρ τ τInv : ℝ → ℝ} :
    IsTemporalModulationMapOn ρ τ τInv Set.univ Set.univ ↔ IsTemporalModulationMap ρ τ τInv := by
  simp [isTemporalModulationMapOn_iff, isTemporalModulationMap_iff]

/-- The global identity time reparametrization satisfies
`Papers.arxiv_2508_17421.IsTemporalModulationMap` with unit modulation `ρ = 1`. -/
theorem isTemporalModulationMap_const_one_id :
    IsTemporalModulationMap (fun _ ↦ 1) id id :=
  isTemporalModulationMapOn_univ.mp (isTemporalModulationMapOn_const_one_id isOpen_univ)

/-- Constructs `Papers.arxiv_2508_17421.IsTemporalModulationMap` from a positive modulation `ρ`,
forward derivative `HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t`, and mutual inverse identities
`τInv (τ t) = t` and `τ (τInv tStar) = tStar`, deriving `HasDerivAt τInv` via
`ODE.hasDerivAt_inv_reparam_of_ermakovDualModulation`. -/
theorem isTemporalModulationMap_of_leftInverse_rightInverse {ρ τ τInv : ℝ → ℝ}
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (hτ : ∀ t : ℝ, HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t)
    (hleft : ∀ t : ℝ, τInv (τ t) = t) (hright : ∀ tStar : ℝ, τ (τInv tStar) = tStar) :
    IsTemporalModulationMap ρ τ τInv := by
  refine isTemporalModulationMap_iff.mpr
    ⟨fun t ↦ ⟨hleft t, hρ_pos t, hτ t⟩, fun tStar ↦ ⟨hright tStar, ?_⟩⟩
  have hd := ODE.hasDerivAt_inv_reparam_of_ermakovDualModulation
    (fun t ↦ (hρ_pos t).ne') (fun t ↦ (hτ t).differentiableAt) (fun t ↦ (hτ t).deriv)
    hleft hright tStar
  simpa only [ODE.ermakovDualModulation_apply, inv_zpow, ← zpow_neg, neg_neg, zpow_ofNat] using hd

/-- Strict monotonicity of `τ` for any global `Papers.arxiv_2508_17421.IsTemporalModulationMap`.
-/
theorem IsTemporalModulationMap.strictMono {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) : StrictMono τ := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(h.hasDerivAt t).deriv, zpow_neg, zpow_ofNat]
  exact inv_pos.mpr (sq_pos_of_pos (h.rho_pos t))

/-- Strict monotonicity of `τInv` for any global
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem IsTemporalModulationMap.strictMono_inv {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) : StrictMono τInv := by
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [(h.hasDerivAt_inv s).deriv]
  exact sq_pos_of_pos (h.rho_pos (τInv s))

/-- Restriction of a global `Papers.arxiv_2508_17421.IsTemporalModulationMap` to upper open
half-lines `(t₀, ∞)` and `(τ t₀, ∞)` for any anchor `t₀ : ℝ`. -/
theorem IsTemporalModulationMap.isTemporalModulationMapOn_Ioi {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) (t₀ : ℝ) :
    IsTemporalModulationMapOn ρ τ τInv (Set.Ioi t₀) (Set.Ioi (τ t₀)) := by
  refine isTemporalModulationMapOn_iff.mpr ⟨isOpen_Ioi, isOpen_Ioi,
    fun t ht ↦ ⟨h.strictMono ht, h.left_inv t, h.rho_pos t, h.hasDerivAt t⟩,
    fun tStar htStar ↦ ⟨?_, h.right_inv tStar, h.hasDerivAt_inv tStar⟩⟩
  have hlt : τInv (τ t₀) < τInv tStar := h.strictMono_inv htStar
  rwa [h.left_inv t₀] at hlt

/-- Global `C^n` smoothness (`n ≠ 0`) of the inverse reparametrization `τInv` whenever `τ` is `C^n`
smooth and `(ρ, τ, τInv)` forms a `Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem IsTemporalModulationMap.contDiff_inv {n : WithTop ℕ∞} {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) (hτ : ContDiff ℝ n τ) (hn : n ≠ 0) :
    ContDiff ℝ n τInv := by
  rw [contDiff_iff_contDiffAt]
  intro s
  let t : ℝ := τInv s
  have hts : τ t = s := h.right_inv s
  have hne : (ρ t) ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2) (h.rho_pos t).ne'
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ((ρ t) ^ (-2 : ℤ)) hne)
  have hf_at : ContDiffAt ℝ n τ t := hτ.contDiffAt
  have hf_deriv : HasFDerivAt τ (f' : ℝ →L[ℝ] ℝ) t :=
    (h.hasDerivAt t).hasFDerivAt.congr_fderiv
      (by ext; simp [f', ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm])
  have hloc : ContDiffAt ℝ n (hf_at.localInverse hf_deriv hn) (τ t) :=
    hf_at.to_localInverse hf_deriv hn
  have hev_right : ∀ᶠ y in 𝓝 (τ t), τ (hf_at.localInverse hf_deriv hn y) = y :=
    (hf_at.hasStrictFDerivAt hf_deriv hn).eventually_right_inverse
  have hev : τInv =ᶠ[𝓝 (τ t)] hf_at.localInverse hf_deriv hn := by
    filter_upwards [hev_right] with y hy
    calc τInv y = τInv (τ (hf_at.localInverse hf_deriv hn y)) := congrArg τInv hy.symm
      _ = hf_at.localInverse hf_deriv hn y := h.left_inv _
  rw [← hts]
  exact hloc.congr_of_eventuallyEq hev

/-- Dual modulation profile `ρ^*(t^*) = ρ(τInv(t^*))⁻¹` in transformed time coordinates `t^*`,
realizing the relation `ρ^* = ρ^{-1}` via `ODE.ermakovDualModulation`. -/
noncomputable def dualTemporalModulation (ρ τInv : ℝ → ℝ) (tStar : ℝ) : ℝ :=
  ODE.ermakovDualModulation ρ (τInv tStar)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.dualTemporalModulation`. -/
theorem dualTemporalModulation_def (ρ τInv : ℝ → ℝ) :
    dualTemporalModulation ρ τInv = fun tStar ↦ ODE.ermakovDualModulation ρ (τInv tStar) := by rfl

@[simp, grind =] theorem dualTemporalModulation_apply (ρ τInv : ℝ → ℝ) (tStar : ℝ) :
    dualTemporalModulation ρ τInv tStar = (ρ (τInv tStar))⁻¹ :=
  ODE.ermakovDualModulation_apply ρ (τInv tStar)

/-- Strict positivity of `Papers.arxiv_2508_17421.dualTemporalModulation` on `TStar` under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem dualTemporalModulation_pos {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar) :
    0 < dualTemporalModulation ρ τInv tStar := by
  rw [dualTemporalModulation_apply]
  exact inv_pos.mpr (h.rho_pos (h.mapsTo_inv htStar))

/-- **Dual modulation derivative identity `(ρ^*)'(t^*) = -ρ'(t)`.** Under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`, if `ρ` is differentiable at `t = τInv tStar`,
then `dualTemporalModulation ρ τInv` has derivative `-deriv ρ (τInv tStar)` at `tStar`. -/
theorem hasDerivAt_dualTemporalModulation {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar)
    (hρ : DifferentiableAt ℝ ρ (τInv tStar)) :
    HasDerivAt (dualTemporalModulation ρ τInv) (-deriv ρ (τInv tStar)) tStar := by
  have hne : ρ (τInv tStar) ≠ 0 := (h.rho_pos (h.mapsTo_inv htStar)).ne'
  have hd := (hρ.hasDerivAt.comp tStar (h.hasDerivAt_inv htStar)).inv hne
  have hev : dualTemporalModulation ρ τInv =ᶠ[𝓝 tStar] (ρ ∘ τInv)⁻¹ :=
    Eventually.of_forall fun s ↦ dualTemporalModulation_apply ρ τInv s
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Function.comp_apply]
  field_simp [hne]

/-- Explicit `deriv` formula `deriv (dualTemporalModulation ρ τInv) tStar = -deriv ρ (τInv tStar)`.
-/
theorem deriv_dualTemporalModulation {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar)
    (hρ : DifferentiableAt ℝ ρ (τInv tStar)) :
    deriv (dualTemporalModulation ρ τInv) tStar = -deriv ρ (τInv tStar) :=
  (hasDerivAt_dualTemporalModulation h htStar hρ).deriv

/-- Differentiability equivalence between `Papers.arxiv_2508_17421.dualTemporalModulation ρ τInv`
at `tStar ∈ TStar` and `ρ` at `τInv tStar` under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem differentiableAt_dualTemporalModulation_iff {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar) :
    DifferentiableAt ℝ (dualTemporalModulation ρ τInv) tStar ↔
      DifferentiableAt ℝ ρ (τInv tStar) := by
  refine ⟨fun hd ↦ ?_, fun hρ ↦ (hasDerivAt_dualTemporalModulation h htStar hρ).differentiableAt⟩
  let t : ℝ := τInv tStar
  have ht : t ∈ T := h.mapsTo_inv htStar
  have hts : τ t = tStar := h.right_inv htStar
  have hev : ρ =ᶠ[𝓝 t] fun r ↦ (dualTemporalModulation ρ τInv (τ r))⁻¹ := by
    filter_upwards [h.isOpen_source.mem_nhds ht] with r hr
    rw [dualTemporalModulation_apply, h.left_inv hr, inv_inv]
  have hne : dualTemporalModulation ρ τInv (τ t) ≠ 0 := by
    rw [hts]; exact (dualTemporalModulation_pos h htStar).ne'
  have hd_comp : DifferentiableAt ℝ (fun r ↦ (dualTemporalModulation ρ τInv (τ r))⁻¹) t :=
    ((hts ▸ hd).comp t (h.hasDerivAt ht).differentiableAt).inv hne
  exact hd_comp.congr_of_eventuallyEq hev

/-- Temporally modulated scalar field `u^*(x^*, t^*) = ρ(τInv(t^*))⁻¹ * u(x^*, τInv(t^*))` under
the transformation `T^*` (`x^* = x`, `u^* = ρ^{-1}(t) u`). -/
noncomputable def temporalModulationField (ρ τInv : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (xStar tStar : ℝ) : ℝ :=
  (ρ (τInv tStar))⁻¹ * u xStar (τInv tStar)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.temporalModulationField`. -/
theorem temporalModulationField_def (ρ τInv : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    temporalModulationField ρ τInv u =
      fun xStar tStar ↦ (ρ (τInv tStar))⁻¹ * u xStar (τInv tStar) := by rfl

@[simp, grind =] theorem temporalModulationField_apply (ρ τInv : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (xStar tStar : ℝ) :
    temporalModulationField ρ τInv u xStar tStar = (ρ (τInv tStar))⁻¹ * u xStar (τInv tStar) := by
  rfl

/-- Identifies `Papers.arxiv_2508_17421.temporalModulationField` at each spatial point `xStar`
with the Ermakov gauge scaling `ODE.ermakovGaugeScale ρ (u xStar)` composed with `τInv`. -/
theorem temporalModulationField_eq_ermakovGaugeScale (ρ τInv : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (xStar tStar : ℝ) :
    temporalModulationField ρ τInv u xStar tStar =
      ODE.ermakovGaugeScale ρ (u xStar) (τInv tStar) := by
  rw [temporalModulationField_apply, ODE.ermakovGaugeScale_apply]

/-- Transformed space-time domain `{(x^*, t^*) | t^* ∈ TStar ∧ (x^*, τInv t^*) ∈ D}` under `T^*`. -/
def temporalModulationDomain (τInv : ℝ → ℝ) (TStar : Set ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 ∈ TStar ∧ (q.1, τInv q.2) ∈ D}

/-- Definitional unfolding of `Papers.arxiv_2508_17421.temporalModulationDomain`. -/
theorem temporalModulationDomain_def (τInv : ℝ → ℝ) (TStar : Set ℝ) (D : Set (ℝ × ℝ)) :
    temporalModulationDomain τInv TStar D = {q : ℝ × ℝ | q.2 ∈ TStar ∧ (q.1, τInv q.2) ∈ D} := by
  rfl

@[simp, grind =] theorem mem_temporalModulationDomain_iff {τInv : ℝ → ℝ} {TStar : Set ℝ}
    {D : Set (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ temporalModulationDomain τInv TStar D ↔ q.2 ∈ TStar ∧ (q.1, τInv q.2) ∈ D := by rfl

/-- **Diffeomorphism duality of `Papers.arxiv_2508_17421.IsTemporalModulationMapOn` (`T^*`
symmetry).** Swapping `(τ, τInv)` and `(T, TStar)` while replacing `ρ` by
`Papers.arxiv_2508_17421.dualTemporalModulation ρ τInv` preserves
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem IsTemporalModulationMapOn.dual {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) :
    IsTemporalModulationMapOn (dualTemporalModulation ρ τInv) τInv τ TStar T := by
  refine isTemporalModulationMapOn_iff.mpr ⟨h.isOpen_target, h.isOpen_source, ?_, ?_⟩
  · intro tStar htStar
    refine ⟨h.mapsTo_inv htStar, h.right_inv htStar, dualTemporalModulation_pos h htStar, ?_⟩
    refine (h.hasDerivAt_inv htStar).congr_deriv ?_
    rw [dualTemporalModulation_apply, inv_zpow, ← zpow_neg, neg_neg, zpow_ofNat]
  · intro t ht
    refine ⟨h.mapsTo ht, h.left_inv ht, ?_⟩
    refine (h.hasDerivAt ht).congr_deriv ?_
    rw [dualTemporalModulation_apply, h.left_inv ht, inv_pow, zpow_neg, zpow_ofNat]

/-- **Global diffeomorphism duality of `Papers.arxiv_2508_17421.IsTemporalModulationMap`.** -/
theorem IsTemporalModulationMap.dual {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) :
    IsTemporalModulationMap (dualTemporalModulation ρ τInv) τInv τ :=
  isTemporalModulationMapOn_univ.mp (isTemporalModulationMapOn_univ.mpr h).dual

/-- **Pointwise involutory law `(ρ^*)^* = ρ` on `T`** under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem dualTemporalModulation_involutive_on {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) {t : ℝ} (ht : t ∈ T) :
    dualTemporalModulation (dualTemporalModulation ρ τInv) τ t = ρ t := by
  rw [dualTemporalModulation_apply, dualTemporalModulation_apply, h.left_inv ht, inv_inv]

/-- **Global involutory law `(ρ^*)^* = ρ`** under
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem dualTemporalModulation_involutive {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) :
    dualTemporalModulation (dualTemporalModulation ρ τInv) τ = ρ := by
  ext t
  exact dualTemporalModulation_involutive_on (isTemporalModulationMapOn_univ.mpr h) (mem_univ t)

/-- **Pointwise involutory field law `T^{**} u = u` on `T`** under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem temporalModulationField_involutive_on {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) (u : ℝ → ℝ → ℝ) (x : ℝ) {t : ℝ}
    (ht : t ∈ T) :
    temporalModulationField (dualTemporalModulation ρ τInv) τ
        (temporalModulationField ρ τInv u) x t = u x t := by
  rw [temporalModulationField_apply, dualTemporalModulation_apply, temporalModulationField_apply,
    h.left_inv ht, inv_inv, mul_inv_cancel_left₀ (h.rho_pos ht).ne']

/-- **Global involutory field law `T^{**} u = u`** under
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem temporalModulationField_involutive {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) (u : ℝ → ℝ → ℝ) :
    temporalModulationField (dualTemporalModulation ρ τInv) τ
        (temporalModulationField ρ τInv u) = u := by
  ext x t
  exact temporalModulationField_involutive_on
    (isTemporalModulationMapOn_univ.mpr h) u x (mem_univ t)

/-- **Involutory domain law** for `Papers.arxiv_2508_17421.temporalModulationDomain` when
`D ⊆ ℝ × T`. -/
theorem temporalModulationDomain_involutive {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    {D : Set (ℝ × ℝ)} (h : IsTemporalModulationMapOn ρ τ τInv T TStar)
    (hDT : ∀ p ∈ D, p.2 ∈ T) :
    temporalModulationDomain τ T (temporalModulationDomain τInv TStar D) = D := by
  ext ⟨x, t⟩
  rw [mem_temporalModulationDomain_iff, mem_temporalModulationDomain_iff]
  refine ⟨fun ⟨ht, _, hmem⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · dsimp only at ht hmem ⊢; rwa [h.left_inv ht] at hmem
  · have ht : t ∈ T := hDT (x, t) hmem
    exact ⟨ht, h.mapsTo ht, by dsimp only; rwa [h.left_inv ht]⟩

end Papers.arxiv_2508_17421

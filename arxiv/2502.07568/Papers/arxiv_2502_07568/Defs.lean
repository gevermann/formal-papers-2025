module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Algebra.Order.Field.Pointwise
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Preliminaries: Young Functions, Fractional Orlicz Energies, and Limit Functionals

Foundational definitions and Section 2 preliminaries for the $\Gamma$-convergence of fractional
Orlicz energy functionals $\mathcal{J}_s$ toward the local Orlicz-Sobolev energy $\mathcal{J}$
beyond the $\Delta_2$ condition.

## Main declarations

* `isNFunction_mul_le_of_le_one`, `isNFunction_le_mul_of_one_le`,
  `youngOfRightDeriv`, `youngOfRightDeriv_def`,
  `youngOfRightDeriv_zero`, `youngOfRightDeriv_neg`,
  `youngOfRightDeriv_abs`, `youngOfRightDeriv_bounds`,
  `isNFunction_youngOfRightDeriv`: convexity inequalities and right-derivative
  integral representation of $N$-functions.
* `fracDiffQuot`, `fracDiffQuot_def`,
  `fracDiffQuot_apply`, `fracEnergyDensity`,
  `fracEnergyDensity_def`, `fracEnergy`,
  `fracEnergy_def`, `fracEnergy_congr_ae`,
  `fracEnergy_eq_lintegral_shift`: fractional Hölder quotient, energy density
  $\mathcal{F}_s$, fractional energy $\mathcal{J}_s$, a.e.-invariance, and shift representation.
* `limitYoungFuncVec`, `limitYoungFuncVec_def`,
  `limitYoungFuncVec_zero`, `limitYoungFunc`,
  `limitYoungFunc_def`, `limitYoungFunc_zero`,
  `limitYoungFunc_neg`, `limitYoungFunc_abs`,
  `limitYoungFuncVec_eq_limitYoungFunc`, `limitYoungFunc_eq_integral_Ioo_one`,
  `isNFunction_limitYoungFunc`, `limitYoungFuncVec_nonneg`, `limitYoungFuncVec_convexOn`,
  `limitYoungFuncVec_continuous`, `limitYoungFuncVec_eq_integral_toSphere_Ioo`,
  `toSphere_univ_eq_finrank_mul_ball`,
  `toSphere_real_univ_eq_finrank_mul_ball`: directional and scalar limit Young
  functions $A_0$ and spherical-measure normalization $n \omega_n$.
* `limitEnergyClassical`, `limitEnergyClassical_def`,
  `limitEnergy`, `limitEnergy_def`,
  `limitEnergy_congr_ae`, `limitEnergy_eq_of_hasWeakFDerivOn`,
  `limitEnergy_eq_classical_of_contDiff`: classical and weak-gradient limit
  energy functionals $\mathcal{J}$.
* `ec2Norm`, `ec2Norm_def`, `enorm_le_ec2Norm`,
  `enorm_fderiv_le_ec2Norm`, `enorm_iteratedFDeriv_two_le_ec2Norm`,
  `norm_le_of_ec2Norm_le`, `norm_fderiv_le_of_ec2Norm_le`,
  `norm_iteratedFDeriv_two_le_of_ec2Norm_le`: extended $C^2$ norm.

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 1 (`\eqref{func}`, `\eqref{G_0}`, lines 112–131): `fracDiffQuot`, `fracEnergy`,
  `limitYoungFunc`, `limitEnergy`.
* Section 2.1 (`\eqref{convexidad}`, lines 235–276): `isNFunction_mul_le_of_le_one`,
  `isNFunction_le_mul_of_one_le`, `youngOfRightDeriv`, `youngOfRightDeriv_bounds`,
  `isNFunction_youngOfRightDeriv`.
* Section 2.4 (`\eqref{G_0.bis}`, `Lemma \ref{lema.A0}`, lines 425–437):
  `isNFunction_limitYoungFunc`, `limitYoungFuncVec_convexOn`, `toSphere_univ_eq_finrank_mul_ball`.
* Section 3 (`\eqref{func}`, lines 534–537): `fracEnergyDensity`,
  `fracEnergy_eq_lintegral_shift`, `ec2Norm`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2502_07568

/-! ### Young function inequalities and integral representation -/

section YoungInequalities

/-- Convex scaling inequality for $N$-functions at factors in `[0, 1]`:
`A (τ * t) ≤ τ * A t` whenever `0 ≤ τ ≤ 1` and `0 ≤ t`. -/
theorem isNFunction_mul_le_of_le_one {A : ℝ → ℝ} (hA : IsNFunction A) {τ t : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ht : 0 ≤ t) : A (τ * t) ≤ τ * A t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hA.map_zero]
  · have hle := hA.le_div_mul_of_le (mul_nonneg hτ0 ht_pos.le)
      (mul_le_of_le_one_left ht_pos.le hτ1) ht_pos
    rwa [mul_div_cancel_right₀ _ ht_pos.ne'] at hle

/-- Superlinear convex scaling inequality for $N$-functions at factors `1 ≤ τ`:
`τ * A t ≤ A (τ * t)` whenever `1 ≤ τ` and `0 ≤ t`. -/
theorem isNFunction_le_mul_of_one_le {A : ℝ → ℝ} (hA : IsNFunction A) {τ t : ℝ}
    (hτ : 1 ≤ τ) (ht : 0 ≤ t) : τ * A t ≤ A (τ * t) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hle := isNFunction_mul_le_of_le_one hA (inv_nonneg.2 hτ_pos.le) (inv_le_one_of_one_le₀ hτ)
    (mul_nonneg hτ_pos.le ht)
  rw [← mul_assoc, inv_mul_cancel₀ hτ_pos.ne', one_mul] at hle
  calc
    τ * A t ≤ τ * (τ⁻¹ * A (τ * t)) := mul_le_mul_of_nonneg_left hle hτ_pos.le
    _ = A (τ * t) := by rw [← mul_assoc, mul_inv_cancel₀ hτ_pos.ne', one_mul]

/-- The real Young function generated by a right-derivative profile `a : ℝ → ℝ`:
`youngOfRightDeriv a t = ∫ τ in (0 : ℝ)..|t|, a τ`. -/
def youngOfRightDeriv (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..|t|, a τ

/-- Definitional unfolding of `youngOfRightDeriv`. -/
theorem youngOfRightDeriv_def (a : ℝ → ℝ) (t : ℝ) :
    youngOfRightDeriv a t = ∫ τ in (0 : ℝ)..|t|, a τ := (rfl)

@[simp, grind =]
theorem youngOfRightDeriv_zero (a : ℝ → ℝ) : youngOfRightDeriv a 0 = 0 := by
  simp [youngOfRightDeriv_def]

@[simp, grind =]
theorem youngOfRightDeriv_neg (a : ℝ → ℝ) (t : ℝ) :
    youngOfRightDeriv a (-t) = youngOfRightDeriv a t := by
  simp [youngOfRightDeriv_def]

@[simp, grind =]
theorem youngOfRightDeriv_abs (a : ℝ → ℝ) (t : ℝ) :
    youngOfRightDeriv a |t| = youngOfRightDeriv a t := by
  simp [youngOfRightDeriv_def]

private lemma intervalIntegrable_of_monotoneOn_Ici {a : ℝ → ℝ} (ha : MonotoneOn a (Ici 0))
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : IntervalIntegrable a volume u v := by
  have hsub : uIcc u v ⊆ Ici 0 := fun _ hx ↦ le_trans (le_min hu hv) hx.1
  exact (ha.mono hsub).intervalIntegrable

/-- Two-sided derivative bounds for `youngOfRightDeriv a`: if `a` is monotone on `[0, ∞)` and
`a 0 = 0`, then for every `t ≥ 0`,
`youngOfRightDeriv a t ≤ t * a t` and `t * a t ≤ youngOfRightDeriv a (2 * t)`. -/
theorem youngOfRightDeriv_bounds {a : ℝ → ℝ} (ha_mono : MonotoneOn a (Ici 0))
    (ha_zero : a 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    youngOfRightDeriv a t ≤ t * a t ∧ t * a t ≤ youngOfRightDeriv a (2 * t) := by
  have hint0t := intervalIntegrable_of_monotoneOn_Ici ha_mono 0 t le_rfl ht
  have hintt2 := intervalIntegrable_of_monotoneOn_Ici ha_mono t (2 * t) ht (by linarith)
  constructor
  · rw [youngOfRightDeriv_def, abs_of_nonneg ht]
    refine (intervalIntegral.integral_mono_on ht hint0t intervalIntegrable_const
      fun τ hτ ↦ ha_mono hτ.1 ht hτ.2).trans_eq ?_
    simp [smul_eq_mul]
  · rw [youngOfRightDeriv_def, abs_of_nonneg (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals hint0t hintt2]
    have h0t_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, a τ :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦ ha_zero ▸ ha_mono le_rfl hτ.1 hτ.1
    have hta_le : t * a t ≤ ∫ τ in t..(2 * t), a τ := by
      calc
        t * a t = ∫ _ in t..(2 * t), a t := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ τ in t..(2 * t), a τ :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hintt2
            fun τ hτ ↦ ha_mono ht (le_trans ht hτ.1) hτ.1
    linarith

private lemma youngOfRightDeriv_monotoneOn_Ici {a : ℝ → ℝ} (ha_mono : MonotoneOn a (Ici 0))
    (ha_zero : a 0 = 0) : MonotoneOn (youngOfRightDeriv a) (Ici 0) := by
  intro x hx y hy hxy
  rw [youngOfRightDeriv_def, abs_of_nonneg hx, youngOfRightDeriv_def, abs_of_nonneg hy,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_monotoneOn_Ici ha_mono 0 x le_rfl hx)
      (intervalIntegrable_of_monotoneOn_Ici ha_mono x y hx hy)]
  have hnn : 0 ≤ ∫ τ in x..y, a τ :=
    intervalIntegral.integral_nonneg hxy fun τ hτ ↦ ha_zero ▸
      ha_mono le_rfl (le_trans hx hτ.1) (le_trans hx hτ.1)
  linarith

private lemma youngOfRightDeriv_convex_Ici_ordered {a : ℝ → ℝ} (ha_mono : MonotoneOn a (Ici 0))
    {x y α β : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    youngOfRightDeriv a (α * x + β * y) ≤
      α * youngOfRightDeriv a x + β * youngOfRightDeriv a y := by
  set z := α * x + β * y
  have hxz : x ≤ z := by
    calc
      x = (α + β) * x := by rw [hαβ, one_mul]
      _ = α * x + β * x := add_mul α β x
      _ ≤ α * x + β * y := by gcongr
  have hzy : z ≤ y := by
    calc
      α * x + β * y ≤ α * y + β * y := by gcongr
      _ = (α + β) * y := (add_mul α β y).symm
      _ = y := by rw [hαβ, one_mul]
  have hz : 0 ≤ z := le_trans hx hxz
  have hy : 0 ≤ y := le_trans hz hzy
  have hint0x := intervalIntegrable_of_monotoneOn_Ici ha_mono 0 x le_rfl hx
  have hint0z := intervalIntegrable_of_monotoneOn_Ici ha_mono 0 z le_rfl hz
  have hintxz := intervalIntegrable_of_monotoneOn_Ici ha_mono x z hx hz
  have hintzy := intervalIntegrable_of_monotoneOn_Ici ha_mono z y hz hy
  have hAzx : youngOfRightDeriv a z - youngOfRightDeriv a x = ∫ τ in x..z, a τ := by
    rw [youngOfRightDeriv_def, abs_of_nonneg hz, youngOfRightDeriv_def, abs_of_nonneg hx,
      ← intervalIntegral.integral_add_adjacent_intervals hint0x hintxz]
    ring
  have hAyz : youngOfRightDeriv a y - youngOfRightDeriv a z = ∫ τ in z..y, a τ := by
    rw [youngOfRightDeriv_def, abs_of_nonneg hy, youngOfRightDeriv_def, abs_of_nonneg hz,
      ← intervalIntegral.integral_add_adjacent_intervals hint0z hintzy]
    ring
  have h1 : ∫ τ in x..z, a τ ≤ (z - x) * a z := by
    refine (intervalIntegral.integral_mono_on hxz hintxz intervalIntegrable_const
      fun τ hτ ↦ ha_mono (le_trans hx hτ.1) hz hτ.2).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have h2 : (y - z) * a z ≤ ∫ τ in z..y, a τ := by
    refine (?_ : (y - z) * a z = ∫ _ in z..y, a z).trans_le
      (intervalIntegral.integral_mono_on hzy intervalIntegrable_const hintzy
        fun τ hτ ↦ ha_mono hz (le_trans hz hτ.1) hτ.1)
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hzx_eq : z - x = β * (y - x) := by
    calc
      z - x = α * x + β * y - (α + β) * x := by rw [hαβ, one_mul]
      _ = β * (y - x) := by ring
  have hyz_eq : y - z = α * (y - x) := by
    calc
      y - z = (α + β) * y - (α * x + β * y) := by rw [hαβ, one_mul]
      _ = α * (y - x) := by ring
  have hdiff1 := mul_le_mul_of_nonneg_left (hAzx ▸ h1) hα
  have hdiff2 := mul_le_mul_of_nonneg_left (hAyz ▸ h2) hβ
  rw [hzx_eq] at hdiff1
  rw [hyz_eq] at hdiff2
  have hcomb : α * (youngOfRightDeriv a z - youngOfRightDeriv a x) ≤
      β * (youngOfRightDeriv a y - youngOfRightDeriv a z) := by
    linarith [show α * (β * (y - x) * a z) = β * (α * (y - x) * a z) by ring]
  have hAz_eq : (α + β) * youngOfRightDeriv a z = youngOfRightDeriv a z := by rw [hαβ, one_mul]
  linarith

/-- If `a : ℝ → ℝ` is monotone on `[0, ∞)`, satisfies `a 0 = 0`, `a t > 0` for `t > 0`,
`Tendsto a (𝓝[>] 0) (𝓝 0)`, and `Tendsto a atTop atTop`, then `youngOfRightDeriv a` is an
$N$-function. -/
theorem isNFunction_youngOfRightDeriv {a : ℝ → ℝ} (ha_mono : MonotoneOn a (Ici 0))
    (ha_zero : a 0 = 0) (ha_pos : ∀ t > 0, 0 < a t)
    (ha_rc : Tendsto a (𝓝[>] 0) (𝓝 0)) (ha_top : Tendsto a atTop atTop) :
    IsNFunction (youngOfRightDeriv a) := by
  refine isNFunction_iff.2 ⟨youngOfRightDeriv_neg a,
    ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩, ?_, ?_, ?_⟩
  · simp only [smul_eq_mul]
    have htri : |α * x + β * y| ≤ α * |x| + β * |y| := by
      calc
        |α * x + β * y| ≤ |α * x| + |β * y| := abs_add_le _ _
        _ = α * |x| + β * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    have hmono := youngOfRightDeriv_monotoneOn_Ici ha_mono ha_zero (abs_nonneg _)
      (add_nonneg (mul_nonneg hα (abs_nonneg x)) (mul_nonneg hβ (abs_nonneg y))) htri
    rw [youngOfRightDeriv_abs] at hmono
    refine hmono.trans ?_
    rw [← youngOfRightDeriv_abs a x, ← youngOfRightDeriv_abs a y]
    rcases le_total |x| |y| with hxy | hyx
    · exact youngOfRightDeriv_convex_Ici_ordered ha_mono (abs_nonneg x) hxy hα hβ hαβ
    · rw [add_comm (α * |x|), add_comm (α * youngOfRightDeriv a |x|)]
      exact youngOfRightDeriv_convex_Ici_ordered ha_mono (abs_nonneg y) hyx hβ hα
        (by linarith)
  · intro t
    refine ⟨fun h0 ↦ by_contra fun ht ↦ ?_, fun h ↦ by rw [h, youngOfRightDeriv_zero]⟩
    have ht_pos : 0 < |t| := abs_pos.2 ht
    have ht2 : 0 < |t| / 2 := half_pos ht_pos
    have hint1 := intervalIntegrable_of_monotoneOn_Ici ha_mono 0 (|t| / 2) le_rfl ht2.le
    have hint2 := intervalIntegrable_of_monotoneOn_Ici ha_mono (|t| / 2) |t| ht2.le ht_pos.le
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..(|t| / 2), a τ :=
      intervalIntegral.integral_nonneg ht2.le fun τ hτ ↦ ha_zero ▸ ha_mono le_rfl hτ.1 hτ.1
    have hlow : |t| / 2 * a (|t| / 2) ≤ ∫ τ in (|t| / 2)..|t|, a τ := by
      calc
        |t| / 2 * a (|t| / 2) = ∫ _ in (|t| / 2)..|t|, a (|t| / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ τ in (|t| / 2)..|t|, a τ :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2
            fun τ hτ ↦ ha_mono ht2.le (le_trans ht2.le hτ.1) hτ.1
    have hsum : youngOfRightDeriv a t =
        (∫ τ in (0 : ℝ)..(|t| / 2), a τ) + ∫ τ in (|t| / 2)..|t|, a τ := by
      rw [youngOfRightDeriv_def, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpos_rhs : 0 < |t| / 2 * a (|t| / 2) := mul_pos ht2 (ha_pos _ ht2)
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha_rc
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    · have hnn := youngOfRightDeriv_monotoneOn_Ici ha_mono ha_zero le_rfl ht.le ht.le
      rw [youngOfRightDeriv_zero] at hnn
      exact div_nonneg hnn ht.le
    · exact (div_le_iff₀ ht).2 (by
        simpa [mul_comm] using (youngOfRightDeriv_bounds ha_mono ha_zero ht.le).1)
  · have htend_half : Tendsto (fun t : ℝ ↦ a (t / 2) / 2) atTop atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ a (t / 2)) atTop atTop :=
        ha_top.comp (tendsto_id.atTop_div_const zero_lt_two)
      exact Filter.tendsto_atTop.2 fun B ↦ (Filter.tendsto_atTop.1 h1 (2 * B)).mono
        fun t ht ↦ by linarith
    refine tendsto_atTop_mono' atTop ?_ htend_half
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht2 : 0 < t / 2 := half_pos ht
    have hint1 := intervalIntegrable_of_monotoneOn_Ici ha_mono 0 (t / 2) le_rfl ht2.le
    have hint2 := intervalIntegrable_of_monotoneOn_Ici ha_mono (t / 2) t ht2.le ht.le
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..(t / 2), a τ :=
      intervalIntegral.integral_nonneg ht2.le fun τ hτ ↦ ha_zero ▸ ha_mono le_rfl hτ.1 hτ.1
    have hlow : t / 2 * a (t / 2) ≤ ∫ τ in (t / 2)..t, a τ := by
      calc
        t / 2 * a (t / 2) = ∫ _ in (t / 2)..t, a (t / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ τ in (t / 2)..t, a τ :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2
            fun τ hτ ↦ ha_mono ht2.le (le_trans ht2.le hτ.1) hτ.1
    have hsum : youngOfRightDeriv a t =
        (∫ τ in (0 : ℝ)..(t / 2), a τ) + ∫ τ in (t / 2)..t, a τ := by
      rw [youngOfRightDeriv_def, abs_of_nonneg ht.le,
        intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    rw [le_div_iff₀ ht]
    nlinarith

end YoungInequalities

/-! ### Fractional difference quotients and nonlocal energies -/

section FractionalEnergy

section Quotient
variable {E : Type*} [NormedAddCommGroup E]

/-- Fractional Hölder difference quotient `(u x - u y) / ‖x - y‖ ^ s` of order `s`. -/
def fracDiffQuot (s : ℝ) (u : E → ℝ) (x y : E) : ℝ := (u x - u y) / ‖x - y‖ ^ s

/-- Definitional unfolding of `MeasureTheory.fracDiffQuot`. -/
theorem fracDiffQuot_def (s : ℝ) (u : E → ℝ) :
    fracDiffQuot s u = fun x y ↦ (u x - u y) / ‖x - y‖ ^ s := (rfl)

@[simp, grind =]
theorem fracDiffQuot_apply (s : ℝ) (u : E → ℝ) (x y : E) :
    fracDiffQuot s u x y = (u x - u y) / ‖x - y‖ ^ s := (rfl)

end Quotient

section Energy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Fractional Orlicz energy density at `x : E`:
`ENNReal.ofReal (1 - s) * ∫⁻ y, ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-d)) ∂μ`,
where `d = Module.finrank ℝ E`. -/
def fracEnergyDensity (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - s) *
    ∫⁻ y, ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) *
      ‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ

/-- Definitional unfolding of `MeasureTheory.fracEnergyDensity`. -/
theorem fracEnergyDensity_def (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) (x : E) :
    fracEnergyDensity A μ s u x =
      ENNReal.ofReal (1 - s) *
        ∫⁻ y, ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) *
          ‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ := (rfl)

/-- Fractional Orlicz energy functional
`∫⁻ x, fracEnergyDensity A μ s u x ∂μ`. -/
def fracEnergy (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, fracEnergyDensity A μ s u x ∂μ

/-- Definitional unfolding of `MeasureTheory.fracEnergy`. -/
theorem fracEnergy_def (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) :
    fracEnergy A μ s u = ∫⁻ x, fracEnergyDensity A μ s u x ∂μ := (rfl)

/-- Almost-everywhere equal functions have identical fractional Orlicz energy. -/
theorem fracEnergy_congr_ae (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) {u v : E → ℝ}
    (huv : u =ᵐ[μ] v) : fracEnergy A μ s u = fracEnergy A μ s v := by
  refine lintegral_congr_ae (huv.mono fun x hx ↦ ?_)
  rw [fracEnergyDensity_def, fracEnergyDensity_def]
  congr 1
  refine lintegral_congr_ae (huv.mono fun y hy ↦ ?_)
  dsimp only
  rw [hx, hy]

/-- Translation and Tonelli reformulation of `fracEnergy` for an additive Haar measure:
`fracEnergy A μ s u` equals
`ENNReal.ofReal (1 - s) * ∫⁻ h, (∫⁻ x, ENNReal.ofReal (A (|u (x + h) - u x| / ‖h‖ ^ s)) ∂μ) *`
`ENNReal.ofReal (‖h‖ ^ (-d)) ∂μ`. -/
theorem fracEnergy_eq_lintegral_shift [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : ℝ} {u : E → ℝ} (hu : AEMeasurable u μ) :
    fracEnergy A μ s u =
      ENNReal.ofReal (1 - s) *
        ∫⁻ h, (∫⁻ x, ENNReal.ofReal (A (|u (x + h) - u x| / ‖h‖ ^ s)) ∂μ) *
          ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ := by
  have hm_add : AEMeasurable (fun p : E × E ↦ u (p.1 + p.2)) (μ.prod μ) :=
    hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_add μ μ)
  have hm_fst : AEMeasurable (fun p : E × E ↦ u p.1) (μ.prod μ) :=
    hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm_norm : Measurable (fun p : E × E ↦ ‖p.2‖) :=
    continuous_norm.measurable.comp measurable_snd
  have hm_integrand : AEMeasurable
      (fun p : E × E ↦
        ENNReal.ofReal (A (|u (p.1 + p.2) - u p.1| / ‖p.2‖ ^ s)) *
          ENNReal.ofReal (‖p.2‖ ^ (-(Module.finrank ℝ E : ℝ)))) (μ.prod μ) := by
    have hq : AEMeasurable (fun p : E × E ↦ |u (p.1 + p.2) - u p.1| / ‖p.2‖ ^ s)
        (μ.prod μ) := by
      refine AEMeasurable.div ?_ (hm_norm.pow_const s).aemeasurable
      exact continuous_abs.measurable.comp_aemeasurable (hm_add.sub hm_fst)
    exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hA.continuous.measurable.comp_aemeasurable hq)).mul
      (ENNReal.continuous_ofReal.measurable.comp (hm_norm.pow_const _)).aemeasurable
  calc
    fracEnergy A μ s u
        = ∫⁻ x, ENNReal.ofReal (1 - s) *
            ∫⁻ h, ENNReal.ofReal (A (|u x - u (x + h)| / ‖x - (x + h)‖ ^ s) *
              ‖x - (x + h)‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ∂μ := by
          rw [fracEnergy_def]
          refine lintegral_congr fun x ↦ ?_
          rw [fracEnergyDensity_def, ← lintegral_add_left_eq_self _ x]
    _ = ENNReal.ofReal (1 - s) *
          ∫⁻ x, ∫⁻ h,
            ENNReal.ofReal (A (|u (x + h) - u x| / ‖h‖ ^ s)) *
              ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun x ↦ lintegral_congr fun h ↦ ?_
          have hsub : x - (x + h) = -h := by abel
          rw [hsub, norm_neg, abs_sub_comm, ENNReal.ofReal_mul (hA.nonneg _)]
    _ = ENNReal.ofReal (1 - s) *
          ∫⁻ h, ∫⁻ x,
            ENNReal.ofReal (A (|u (x + h) - u x| / ‖h‖ ^ s)) *
              ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ∂μ := by
          rw [lintegral_lintegral_swap hm_integrand]
    _ = ENNReal.ofReal (1 - s) *
          ∫⁻ h, (∫⁻ x, ENNReal.ofReal (A (|u (x + h) - u x| / ‖h‖ ^ s)) ∂μ) *
            ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ := by
          congr 1
          refine lintegral_congr fun h ↦ ?_
          exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

end Energy

end FractionalEnergy

/-! ### Limit Young function `A₀` -/

section LimitYoungFunction

section Defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Vector-argument limit Young profile associated to `A` and `μ`:
`limitYoungFuncVec A μ v = ∫ r in Ioo 0 1, (∫ ω : sphere 0 1, A (r * |⟪ω, v⟫|) ∂μ.toSphere) / r`. -/
def limitYoungFuncVec (A : ℝ → ℝ) (μ : Measure E) (v : E) : ℝ :=
  ∫ r in Set.Ioo (0 : ℝ) 1,
    (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) v|) ∂μ.toSphere) / r

/-- Definitional unfolding of `MeasureTheory.limitYoungFuncVec`. -/
theorem limitYoungFuncVec_def (A : ℝ → ℝ) (μ : Measure E) (v : E) :
    limitYoungFuncVec A μ v =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        (∫ ω : Metric.sphere (0 : E) 1,
          A (r * |inner ℝ (ω : E) v|) ∂μ.toSphere) / r := (rfl)

/-- Evaluation of `limitYoungFuncVec` at `0` when `A 0 = 0`. -/
theorem limitYoungFuncVec_zero (A : ℝ → ℝ) (μ : Measure E) (hA : A 0 = 0) :
    limitYoungFuncVec A μ 0 = 0 := by
  simp [limitYoungFuncVec_def, hA]

/-- Scalar limit Young function `A₀(t)` relative to a direction `e : E`:
`∫ r in Ioo 0 |t|, (∫ ω : sphere 0 1, A (r * |⟪ω, e⟫|) ∂μ.toSphere) / r`. -/
def limitYoungFunc (A : ℝ → ℝ) (μ : Measure E) (e : E) (t : ℝ) : ℝ :=
  ∫ r in Set.Ioo (0 : ℝ) |t|,
    (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r

/-- Definitional unfolding of `MeasureTheory.limitYoungFunc`. -/
theorem limitYoungFunc_def (A : ℝ → ℝ) (μ : Measure E) (e : E) (t : ℝ) :
    limitYoungFunc A μ e t =
      ∫ r in Set.Ioo (0 : ℝ) |t|,
        (∫ ω : Metric.sphere (0 : E) 1,
          A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r := (rfl)

@[simp, grind =]
theorem limitYoungFunc_zero (A : ℝ → ℝ) (μ : Measure E) (e : E) :
    limitYoungFunc A μ e 0 = 0 := by
  simp [limitYoungFunc_def]

@[simp, grind =]
theorem limitYoungFunc_neg (A : ℝ → ℝ) (μ : Measure E) (e : E) (t : ℝ) :
    limitYoungFunc A μ e (-t) = limitYoungFunc A μ e t := by
  simp [limitYoungFunc_def]

@[simp, grind =]
theorem limitYoungFunc_abs (A : ℝ → ℝ) (μ : Measure E) (e : E) (t : ℝ) :
    limitYoungFunc A μ e |t| = limitYoungFunc A μ e t := by
  simp [limitYoungFunc_def]

/-- Nonnegativity of `limitYoungFuncVec` for every $N$-function `A`. -/
theorem limitYoungFuncVec_nonneg {A : ℝ → ℝ} (hA : IsNFunction A) (μ : Measure E) (v : E) :
    0 ≤ limitYoungFuncVec A μ v := by
  rw [limitYoungFuncVec_def]
  refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
  exact div_nonneg (integral_nonneg fun _ ↦ hA.nonneg _) hr.1.le

end Defs

section Properties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

private lemma integrable_sphere_apply [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure] (r : ℝ) (v : E) :
    Integrable (fun ω : Metric.sphere (0 : E) 1 ↦ A (r * |inner ℝ (ω : E) v|)) μ.toSphere := by
  have hcont : Continuous (fun ω : Metric.sphere (0 : E) 1 ↦ A (r * |inner ℝ (ω : E) v|)) :=
    hA.continuous.comp (continuous_const.mul (continuous_abs.comp
      (continuous_subtype_val.inner continuous_const)))
  refine Integrable.mono' (integrable_const (A (|r| * ‖v‖))) hcont.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hA.nonneg _)]
  have hle : |r * abs (inner ℝ (ω : E) v)| ≤ |r| * ‖v‖ := by
    rw [abs_mul, abs_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    calc
      |inner ℝ (ω : E) v| ≤ ‖(ω : E)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ := by simp [norm_eq_of_mem_sphere ω]
  rw [← hA.abs (r * |inner ℝ (ω : E) v|)]
  exact hA.strictMonoOn_Ici.monotoneOn (abs_nonneg _)
    (mul_nonneg (abs_nonneg r) (norm_nonneg v)) hle

private lemma linearIsometryEquiv_measurePreserving [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (R : E ≃ₗᵢ[ℝ] E) (hdet : |LinearMap.det R.toLinearMap| = 1) :
    MeasurePreserving R μ μ := by
  refine ⟨R.continuous.measurable, ?_⟩
  have hne : LinearMap.det R.toLinearMap ≠ 0 := by
    intro h0
    simp [h0] at hdet
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hne
  rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at hmap
  exact hmap

private lemma limitYoungFunc_congr_unit [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (t : ℝ) :
    limitYoungFunc A μ e₁ t = limitYoungFunc A μ e₂ t := by
  let K : Submodule ℝ E := (ℝ ∙ (e₁ - e₂))ᗮ
  let R : E ≃ₗᵢ[ℝ] E := K.reflection
  have hRe : R e₁ = e₂ := Submodule.reflection_sub (he₁.trans he₂.symm)
  have hdet : |LinearMap.det R.toLinearMap| = 1 := by
    rw [Submodule.det_reflection, abs_pow, abs_neg, abs_one, one_pow]
  have hmp : MeasurePreserving R μ μ := linearIsometryEquiv_measurePreserving R hdet
  have hRs : ∀ x ∈ Metric.sphere (0 : E) 1, R x ∈ Metric.sphere (0 : E) 1 :=
    fun x hx ↦ by simpa using hx
  have hRss : ∀ x ∈ Metric.sphere (0 : E) 1, R.symm x ∈ Metric.sphere (0 : E) 1 :=
    fun x hx ↦ by simpa using hx
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 := Subtype.map R hRs
  have hg_cont : Continuous g := Continuous.subtype_map R.continuous hRs
  have hg_mp : MeasurePreserving g μ.toSphere μ.toSphere := by
    refine ⟨hg_cont.measurable, ?_⟩
    rw [LinearIsometryEquiv.map_toSphere R μ, hmp.map_eq]
  let gEquiv : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
    { toFun := g
      invFun := Subtype.map R.symm hRss
      left_inv := fun ω ↦ by ext; simp [g]
      right_inv := fun ω ↦ by ext; simp [g]
      measurable_toFun := hg_cont.measurable
      measurable_invFun := (Continuous.subtype_map R.symm.continuous hRss).measurable }
  rw [limitYoungFunc_def, limitYoungFunc_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  congr 1
  calc
    ∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e₁|) ∂μ.toSphere
        = ∫ ω : Metric.sphere (0 : E) 1,
            A (r * |inner ℝ ((gEquiv ω : Metric.sphere (0 : E) 1) : E) e₂|) ∂μ.toSphere := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          have hin : inner ℝ ((gEquiv ω : Metric.sphere (0 : E) 1) : E) e₂ =
              inner ℝ (ω : E) e₁ := by
            change inner ℝ (R (ω : E)) e₂ = inner ℝ (ω : E) e₁
            rw [← hRe, R.inner_map_map]
          dsimp only
          rw [hin]
    _ = ∫ ω' : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω' : E) e₂|) ∂μ.toSphere :=
          hg_mp.integral_comp' (f := gEquiv)
            (fun ω' : Metric.sphere (0 : E) 1 ↦ A (r * |inner ℝ (ω' : E) e₂|))

/-- Rotational identification of the vector-argument limit Young function with the scalar limit
Young function along any unit vector `e : E`:
`limitYoungFuncVec A μ v = limitYoungFunc A μ e ‖v‖`. -/
theorem limitYoungFuncVec_eq_limitYoungFunc [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {e : E} (he : ‖e‖ = 1) (v : E) :
    limitYoungFuncVec A μ v = limitYoungFunc A μ e ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv, limitYoungFuncVec_zero A μ hA.map_zero]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv]
  have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  rw [← limitYoungFunc_congr_unit hu he ‖v‖, limitYoungFuncVec_def, limitYoungFunc_def,
    abs_of_nonneg hv_pos.le]
  let g : ℝ → ℝ := fun ρ ↦
    (∫ ω : Metric.sphere (0 : E) 1, A (ρ * |inner ℝ (ω : E) u|) ∂μ.toSphere) / ρ
  have h1 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) v|) ∂μ.toSphere) / r =
        ‖v‖ * g (‖v‖ * r) := fun r hr ↦ by
    have hin : ∀ ω : Metric.sphere (0 : E) 1,
        r * |inner ℝ (ω : E) v| = (‖v‖ * r) * |inner ℝ (ω : E) u| := fun ω ↦ by
      calc
        r * |inner ℝ (ω : E) v| = r * |inner ℝ (ω : E) (‖v‖ • u)| := by rw [← hv_eq]
        _ = r * (‖v‖ * |inner ℝ (ω : E) u|) := by
          rw [real_inner_smul_right, abs_mul, abs_of_nonneg hv_pos.le]
        _ = (‖v‖ * r) * |inner ℝ (ω : E) u| := by ring
    simp only [g, hin]
    have hmul : ‖v‖ * r ≠ 0 := (mul_pos hv_pos hr.1).ne'
    field_simp [hv_pos.ne', hr.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul]
  have hscale := Measure.setIntegral_comp_smul_of_pos volume g (Set.Ioo (0 : ℝ) 1) hv_pos
  simp only [Module.finrank_self, pow_one, smul_eq_mul, LinearOrderedField.smul_Ioo hv_pos,
    mul_zero, mul_one] at hscale
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]

/-- Rescaled integral representation `\eqref{G_0.bis}` (`CFBS_arxiv.tex`, line 427):
`limitYoungFunc A μ e t` equals the `[0, 1]` rescaled integral of `A (|t| * r * |⟪ω, e⟫|) / r`. -/
theorem limitYoungFunc_eq_integral_Ioo_one {A : ℝ → ℝ} (hA : IsNFunction A) (μ : Measure E)
    (e : E) (t : ℝ) :
    limitYoungFunc A μ e t =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        (∫ ω : Metric.sphere (0 : E) 1,
          A (|t| * r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r := by
  by_cases ht : t = 0
  · simp [ht, limitYoungFunc_zero, hA.map_zero]
  have ht_pos : 0 < |t| := abs_pos.2 ht
  rw [limitYoungFunc_def]
  let g : ℝ → ℝ := fun ρ ↦
    (∫ ω : Metric.sphere (0 : E) 1, A (ρ * |inner ℝ (ω : E) e|) ∂μ.toSphere) / ρ
  have h1 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫ ω : Metric.sphere (0 : E) 1, A (|t| * r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r =
        |t| * g (|t| * r) := fun r hr ↦ by
    dsimp only [g]
    field_simp [ht_pos.ne', hr.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul]
  have hscale := Measure.setIntegral_comp_smul_of_pos volume g (Set.Ioo (0 : ℝ) 1) ht_pos
  simp only [Module.finrank_self, pow_one, smul_eq_mul, LinearOrderedField.smul_Ioo ht_pos,
    mul_zero, mul_one] at hscale
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]

/-- The scalar limit Young function `limitYoungFunc A μ e` is an $N$-function for any
$N$-function `A` and unit vector `e`. -/
theorem isNFunction_limitYoungFunc [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {e : E} (he : ‖e‖ = 1) :
    IsNFunction (limitYoungFunc A μ e) := by
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  have : Nontrivial E := ⟨⟨e, 0, he0⟩⟩
  let a₀ : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else
    (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r
  have h_eq : limitYoungFunc A μ e = youngOfRightDeriv a₀ := by
    ext t
    rw [limitYoungFunc_def, youngOfRightDeriv_def,
      intervalIntegral.integral_of_le (abs_nonneg t),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp [a₀, not_le.2 hr.1]
  rw [h_eq]
  refine isNFunction_youngOfRightDeriv ?_ (by simp [a₀]) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ _ hr₁₂
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · by_cases hr₂ : r₂ ≤ 0
      · simp [a₀, hr₂]
      · simp only [a₀, le_refl, ↓reduceIte, hr₂]
        exact div_nonneg (integral_nonneg fun _ ↦ hA.nonneg _) (lt_of_not_ge hr₂).le
    · have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hr₁₂
      simp only [a₀, not_le.2 hr₁_pos, not_le.2 hr₂_pos, ↓reduceIte]
      rw [← integral_div, ← integral_div]
      refine integral_mono ((integrable_sphere_apply hA r₁ e).div_const r₁)
        ((integrable_sphere_apply hA r₂ e).div_const r₂) fun ω ↦ ?_
      have hsc := isNFunction_mul_le_of_le_one hA (div_nonneg hr₁_pos.le hr₂_pos.le)
        ((div_le_one hr₂_pos).2 hr₁₂) (mul_nonneg hr₂_pos.le (abs_nonneg (inner ℝ (ω : E) e)))
      have hmul : r₁ / r₂ * (r₂ * |inner ℝ (ω : E) e|) = r₁ * |inner ℝ (ω : E) e| := by
        field_simp [hr₂_pos.ne']
      rw [hmul] at hsc
      calc
        A (r₁ * |inner ℝ (ω : E) e|) / r₁ ≤ (r₁ / r₂ * A (r₂ * |inner ℝ (ω : E) e|)) / r₁ :=
          div_le_div_of_nonneg_right hsc hr₁_pos.le
        _ = A (r₂ * |inner ℝ (ω : E) e|) / r₂ := by field_simp [hr₁_pos.ne', hr₂_pos.ne']
  · intro r hr
    simp only [a₀, not_le.2 hr, ↓reduceIte]
    refine div_pos ?_ hr
    let e' : Metric.sphere (0 : E) 1 := ⟨e, by simp [he]⟩
    have hcont : Continuous (fun ω : Metric.sphere (0 : E) 1 ↦ A (r * |inner ℝ (ω : E) e|)) :=
      hA.continuous.comp (continuous_const.mul (continuous_abs.comp
        (continuous_subtype_val.inner continuous_const)))
    refine integral_pos_of_integrable_nonneg_ne_zero (x := e') hcont
      (integrable_sphere_apply hA r e) (fun _ ↦ hA.nonneg _) ?_
    have he'_val : A (r * |inner ℝ (e' : E) e|) = A r := by
      have hin : inner ℝ (e' : E) e = 1 := by
        simp [e', he]
      rw [hin, abs_one, mul_one]
    rw [he'_val]
    exact mt hA.eq_zero_iff.1 hr.ne'
  · have h_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 ≤ a₀ r ∧ a₀ r ≤ μ.toSphere.real univ * (A r / r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp only [a₀, not_le.2 hr, ↓reduceIte]
      refine ⟨div_nonneg (integral_nonneg fun _ ↦ hA.nonneg _) hr.le, ?_⟩
      rw [← integral_div]
      calc
        ∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) / r ∂μ.toSphere
            ≤ ∫ _ : Metric.sphere (0 : E) 1, A r / r ∂μ.toSphere := by
              refine integral_mono ((integrable_sphere_apply hA r e).div_const r)
                (integrable_const _) fun ω ↦ ?_
              refine div_le_div_of_nonneg_right ?_ hr.le
              have hin : |inner ℝ (ω : E) e| ≤ 1 := by
                calc
                  |inner ℝ (ω : E) e| ≤ ‖(ω : E)‖ * ‖e‖ := abs_real_inner_le_norm _ _
                  _ = 1 := by simp [norm_eq_of_mem_sphere ω, he]
              exact hA.strictMonoOn_Ici.monotoneOn (mul_nonneg hr.le (abs_nonneg _)) hr.le
                (mul_le_of_le_one_right hr.le hin)
        _ = μ.toSphere.real univ * (A r / r) := by
              rw [integral_const, smul_eq_mul]
    have htend_hi : Tendsto (fun r ↦ μ.toSphere.real univ * (A r / r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hA.tendsto_div_nhdsWithin_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi
      (h_bound.mono fun _ h ↦ h.1) (h_bound.mono fun _ h ↦ h.2)
  · let U : Set (Metric.sphere (0 : E) 1) := {ω | 1 / 2 < |inner ℝ (ω : E) e|}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (continuous_abs.comp
        (continuous_subtype_val.inner continuous_const))
    let e' : Metric.sphere (0 : E) 1 := ⟨e, by simp [he]⟩
    have he'_mem : e' ∈ U := by
      change (1 / 2 : ℝ) < |inner ℝ e e|
      rw [real_inner_self_eq_norm_sq, he]
      norm_num
    have hU_pos : 0 < μ.toSphere.real U :=
      ENNReal.toReal_pos (hU_open.measure_pos μ.toSphere ⟨e', he'_mem⟩).ne'
        (measure_lt_top μ.toSphere U).ne
    have h_low : ∀ᶠ r in atTop,
        (μ.toSphere.real U / 2) * (A (r / 2) / (r / 2)) ≤ a₀ r := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [a₀, not_le.2 hr, ↓reduceIte]
      have hint_sph := integrable_sphere_apply hA (μ := μ) r e
      have hset : ∫ ω in U, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere ≤
          ∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere :=
        setIntegral_le_integral hint_sph (ae_of_all _ fun _ ↦ hA.nonneg _)
      have hset_low : μ.toSphere.real U * A (r / 2) ≤
          ∫ ω in U, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere := by
        calc
          μ.toSphere.real U * A (r / 2) = ∫ _ in U, A (r / 2) ∂μ.toSphere := by
            rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ ω in U, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere := by
            refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
              hint_sph.integrableOn hU_open.measurableSet fun ω hω ↦ ?_
            refine hA.strictMonoOn_Ici.monotoneOn (half_pos hr).le
              (mul_nonneg hr.le (abs_nonneg _)) ?_
            have hω' : 1 / 2 < |inner ℝ (ω : E) e| := hω
            nlinarith
      have hdiv : μ.toSphere.real U * A (r / 2) / r ≤
          (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r :=
        div_le_div_of_nonneg_right (le_trans hset_low hset) hr.le
      refine le_trans ?_ hdiv
      have hr2 : r / 2 ≠ 0 := (half_pos hr).ne'
      rw [show (μ.toSphere.real U / 2) * (A (r / 2) / (r / 2)) =
        μ.toSphere.real U * A (r / 2) / r by field_simp [hr.ne', hr2]]
    have htend_low : Tendsto (fun r : ℝ ↦ (μ.toSphere.real U / 2) * (A (r / 2) / (r / 2)))
        atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hU_pos)
        (hA.tendsto_div_atTop.comp (tendsto_id.atTop_div_const zero_lt_two))
    exact tendsto_atTop_mono' atTop h_low htend_low

/-- Convexity of the vector-argument limit Young function `v ↦ limitYoungFuncVec A μ v` on `E`
(`CFBS_arxiv.tex`, `Lemma \ref{lema.A0}`, lines 431–437). -/
theorem limitYoungFuncVec_convexOn [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure] :
    ConvexOn ℝ Set.univ (limitYoungFuncVec A μ) := by
  by_cases hE : Subsingleton E
  · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, Subsingleton.elim x 0, Subsingleton.elim y 0,
      Subsingleton.elim (a • (0 : E) + b • (0 : E)) 0,
      limitYoungFuncVec_zero A μ hA.map_zero]
    norm_num
  · rw [not_subsingleton_iff_nontrivial] at hE
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let e : E := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hw]
    have hA₀ : IsNFunction (limitYoungFunc A μ e) := isNFunction_limitYoungFunc hA he
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, limitYoungFuncVec_eq_limitYoungFunc hA he]
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hmono := hA₀.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
      (add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))) hnorm
    have hconv := hA₀.convexOn.2 (mem_univ ‖x‖) (mem_univ ‖y‖) ha hb hab
    simp only [smul_eq_mul] at hconv
    exact hmono.trans hconv

/-- Continuity of the vector-argument limit Young function `limitYoungFuncVec A μ`. -/
theorem limitYoungFuncVec_continuous [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure] :
    Continuous (limitYoungFuncVec A μ) := by
  by_cases hE : Subsingleton E
  · have hconst : limitYoungFuncVec A μ = fun _ ↦ 0 := by
      ext v
      rw [Subsingleton.elim v 0, limitYoungFuncVec_zero A μ hA.map_zero]
    rw [hconst]
    exact continuous_const
  · rw [not_subsingleton_iff_nontrivial] at hE
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let e : E := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hw]
    have heq : limitYoungFuncVec A μ = fun v ↦ limitYoungFunc A μ e ‖v‖ :=
      funext (limitYoungFuncVec_eq_limitYoungFunc hA he)
    rw [heq]
    exact (isNFunction_limitYoungFunc hA he).continuous.comp continuous_norm

/-- Fubini swap for `limitYoungFuncVec`:
`limitYoungFuncVec A μ v = ∫ ω : sphere 0 1, (∫ r in Ioo 0 1, A (r * |⟪ω, v⟫|) / r) ∂μ.toSphere`. -/
theorem limitYoungFuncVec_eq_integral_toSphere_Ioo [FiniteDimensional ℝ E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure] (v : E) :
    limitYoungFuncVec A μ v =
      ∫ ω : Metric.sphere (0 : E) 1,
        (∫ r in Set.Ioo (0 : ℝ) 1, A (r * |inner ℝ (ω : E) v|) / r) ∂μ.toSphere := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let F : ℝ × Metric.sphere (0 : E) 1 → ℝ := fun p ↦ A (p.1 * |inner ℝ (p.2 : E) v|) / p.1
  have hF_meas : Measurable F := by
    have hcont : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        A (p.1 * |inner ℝ (p.2 : E) v|)) :=
      hA.continuous.comp (continuous_fst.mul (continuous_abs.comp
        ((continuous_subtype_val.comp continuous_snd).inner continuous_const)))
    exact hcont.measurable.div measurable_fst
  have hF_bound : ∀ᵐ p ∂(ν.prod μ.toSphere), ‖F p‖ ≤ A ‖v‖ := by
    have hae_fst : ∀ᵐ p ∂(ν.prod μ.toSphere), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact ae_of_all _ fun _ ↦ hr)
    filter_upwards [hae_fst] with p hp
    have hr_pos : 0 < p.1 := hp.1
    have hr_lt : p.1 < 1 := hp.2
    rw [Real.norm_of_nonneg (div_nonneg (hA.nonneg _) hr_pos.le)]
    have hle1 : A (p.1 * |inner ℝ (p.2 : E) v|) ≤ p.1 * A |inner ℝ (p.2 : E) v| :=
      isNFunction_mul_le_of_le_one hA hr_pos.le hr_lt.le (abs_nonneg _)
    have hle2 : A |inner ℝ (p.2 : E) v| ≤ A ‖v‖ := by
      refine hA.strictMonoOn_Ici.monotoneOn (abs_nonneg _) (norm_nonneg v) ?_
      calc
        |inner ℝ (p.2 : E) v| ≤ ‖(p.2 : E)‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖v‖ := by simp [norm_eq_of_mem_sphere p.2]
    exact (div_le_iff₀ hr_pos).2
      ((hle1.trans (mul_le_mul_of_nonneg_left hle2 hr_pos.le)).trans_eq (mul_comm _ _))
  have hF_int : Integrable F (ν.prod μ.toSphere) :=
    Integrable.mono' (integrable_const (A ‖v‖)) hF_meas.aestronglyMeasurable hF_bound
  rw [limitYoungFuncVec_def]
  calc
    ∫ r in Set.Ioo (0 : ℝ) 1,
        (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) v|) ∂μ.toSphere) / r
        = ∫ r, (∫ ω : Metric.sphere (0 : E) 1, F (r, ω) ∂μ.toSphere) ∂ν := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
          exact (integral_div r _).symm
    _ = ∫ z, F z ∂(ν.prod μ.toSphere) := (integral_prod F hF_int).symm
    _ = ∫ ω : Metric.sphere (0 : E) 1, (∫ r, F (r, ω) ∂ν) ∂μ.toSphere :=
          integral_prod_symm F hF_int

/-- Spherical surface measure `μ.toSphere Set.univ` equals `n * μ (ball 0 1)` (`n = finrank ℝ E`)
for any additive Haar measure `μ` on a nontrivial finite-dimensional real inner product space. -/
theorem toSphere_univ_eq_finrank_mul_ball [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] :
    μ.toSphere Set.univ = (Module.finrank ℝ E : ℝ≥0∞) * μ (Metric.ball (0 : E) 1) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hmeas : Measurable ((Metric.ball (0 : E) 1).indicator (1 : E → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  have hball : μ (Metric.ball (0 : E) 1) =
      μ.toSphere Set.univ * ENNReal.ofReal (1 / (d : ℝ)) := by
    rw [← lintegral_indicator_one measurableSet_ball,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas]
    have hray : ∀ ω : Metric.sphere (0 : E) 1,
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
          (Metric.ball (0 : E) 1).indicator (1 : E → ℝ≥0∞) (r • (ω : E))) =
        ENNReal.ofReal (1 / (d : ℝ)) := fun ω ↦ by
      have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
      have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            (Metric.ball (0 : E) 1).indicator (1 : E → ℝ≥0∞) (r • (ω : E)) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1))) r :=
        fun r hr ↦ by
          have hnorm : ‖r • (ω : E)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hω, mul_one]
          by_cases hr1 : r < 1
          · have hmem : r • (ω : E) ∈ Metric.ball (0 : E) 1 := by
              rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
            simp [hmem, Set.mem_Ioo, show (0 : ℝ) < r from hr, hr1]
          · have hnot : r • (ω : E) ∉ Metric.ball (0 : E) 1 := by
              rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
            simp [hnot, Set.mem_Ioo, hr1]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 Set.Ioo_subset_Ioi_self]
      have hint : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1)) (Set.Ioo (0 : ℝ) 1) :=
        ((continuous_pow (d - 1)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.1 hd_pos
      have hftc : ∫ r in (0 : ℝ)..1, r ^ (d - 1) = 1 / (d : ℝ) := by
        have hpow_deriv : ∀ (k : ℕ) (r : ℝ),
            HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * r ^ (k - 1)) r := by
          intro k r
          induction k with
          | zero => simpa using hasDerivAt_const r (1 : ℝ)
          | succ m ih =>
            have hm := ih.mul (hasDerivAt_id r)
            have hfun : (fun t : ℝ ↦ t ^ (m + 1)) = fun t : ℝ ↦ t ^ m * t := by
              ext t; simp [pow_succ]
            rw [hfun]
            refine hm.congr_deriv ?_
            cases m with
            | zero => simp
            | succ p =>
              simp only [Nat.succ_sub_one, id_eq, Nat.cast_add, Nat.cast_one]
              rw [show r ^ (p + 1) = r ^ p * r by simp [pow_succ]]
              ring
        have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ t ^ d / (d : ℝ)) (r ^ (d - 1)) r := fun r _ ↦ by
          convert (hpow_deriv d r).div_const (d : ℝ) using 1
          rw [mul_div_cancel_left₀ _ hd_real.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_pow (d - 1)).intervalIntegrable 0 1)]
        simp [zero_pow hd_ne]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact pow_nonneg hr.1.le _),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hftc]
    rw [lintegral_congr hray, lintegral_const, mul_comm]
  rw [hball, mul_left_comm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hd_real.le, mul_one_div_cancel hd_real.ne', ENNReal.ofReal_one,
    mul_one]

/-- Real-valued version of `toSphere_univ_eq_finrank_mul_ball`: `μ.toSphere.real univ = n * ω_n`. -/
theorem toSphere_real_univ_eq_finrank_mul_ball [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] :
    μ.toSphere.real Set.univ = (Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1) := by
  simp [Measure.real_def, toSphere_univ_eq_finrank_mul_ball (μ := μ), ENNReal.toReal_mul]

end Properties

end LimitYoungFunction

/-! ### Limit energy functional `𝓙` -/

section LimitEnergy

section ClassicalDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Classical limit Orlicz-Sobolev energy functional
`limitEnergyClassical A μ u = ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (∇ u x)) ∂μ`. -/
def limitEnergyClassical (A : ℝ → ℝ) (μ : Measure E) (u : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (gradient u x)) ∂μ

/-- Definitional unfolding of `MeasureTheory.limitEnergyClassical`. -/
theorem limitEnergyClassical_def (A : ℝ → ℝ) (μ : Measure E) (u : E → ℝ) :
    limitEnergyClassical A μ u =
      ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (gradient u x)) ∂μ := (rfl)

end ClassicalDef

section WeakDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Weak-gradient limit Orlicz-Sobolev energy functional `limitEnergy A μ u`, defined as the
infimum of `∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) ∂μ` over weak gradients `g`. -/
def limitEnergy (A : ℝ → ℝ) (μ : Measure E) (u : E → ℝ) : ℝ≥0∞ :=
  ⨅ (g : E → E) (_ : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))),
    ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) ∂μ

/-- Definitional unfolding of `MeasureTheory.limitEnergy`. -/
theorem limitEnergy_def (A : ℝ → ℝ) (μ : Measure E) (u : E → ℝ) :
    limitEnergy A μ u =
      ⨅ (g : E → E) (_ : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))),
        ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) ∂μ := (rfl)

/-- Almost-everywhere equal functions have the same weak-gradient limit energy `limitEnergy`. -/
theorem limitEnergy_congr_ae (A : ℝ → ℝ) (μ : Measure E) {u v : E → ℝ} (huv : u =ᵐ[μ] v) :
    limitEnergy A μ u = limitEnergy A μ v := by
  have huv_top : u =ᵐ[μ.restrict (⊤ : TopologicalSpace.Opens E)] v := by
    simpa [TopologicalSpace.Opens.coe_top] using huv
  have hiff : ∀ g : E → E,
      TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x)) ↔
        TauCeti.HasWeakFDerivOn μ ⊤ v (fun x ↦ innerSL ℝ (g x)) := fun g ↦
    ⟨fun hg ↦ hg.congr_ae huv_top, fun hg ↦ hg.congr_ae huv_top.symm⟩
  simp only [limitEnergy_def, hiff]

end WeakDef

section Comparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Whenever `u` admits a weak gradient `g` on the whole space, `limitEnergy A μ u` equals the
modular integral of `limitYoungFuncVec A μ (g x)`. -/
theorem limitEnergy_eq_of_hasWeakFDerivOn (A : ℝ → ℝ) {μ : Measure E} {u : E → ℝ} {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) :
    limitEnergy A μ u = ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) ∂μ := by
  rw [limitEnergy_def]
  refine le_antisymm (iInf₂_le g hg) (le_iInf₂ fun g' hg' ↦ ?_)
  have hae : (fun x ↦ innerSL ℝ (g x)) =ᵐ[μ.restrict (⊤ : TopologicalSpace.Opens E)]
      fun x ↦ innerSL ℝ (g' x) := hg.ae_eq hg'
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hae
  have hae_g : g =ᵐ[μ] g' := hae.mono fun x hx ↦ by
    have hdiff : innerSL ℝ (g x - g' x) (g x - g' x) = 0 := by
      simp [map_sub, hx]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hdiff
    exact sub_eq_zero.1 hdiff
  exact le_of_eq (lintegral_congr_ae (hae_g.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- For any `C¹` function `u : E → ℝ`, the weak-gradient limit energy coincides with the
classical gradient energy `limitEnergyClassical A μ u`. -/
theorem limitEnergy_eq_classical_of_contDiff (A : ℝ → ℝ) {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    limitEnergy A μ u = limitEnergyClassical A μ u := by
  rw [limitEnergyClassical_def]
  exact limitEnergy_eq_of_hasWeakFDerivOn A
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu.contDiffOn)

end Comparison

end LimitEnergy

/-! ### Extended `C²` norm -/

section EC2Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended $C^2$ norm of `u : E → ℝ` valued in `ℝ≥0∞`:
`ec2Norm u = (⨆ x, ‖u x‖ₑ) + (⨆ x, ‖fderiv ℝ u x‖ₑ) + (⨆ x, ‖iteratedFDeriv ℝ 2 u x‖ₑ)`. -/
def ec2Norm (u : E → ℝ) : ℝ≥0∞ :=
  (⨆ x : E, ‖u x‖ₑ) + (⨆ x : E, ‖fderiv ℝ u x‖ₑ) + (⨆ x : E, ‖iteratedFDeriv ℝ 2 u x‖ₑ)

/-- Definitional unfolding of `MeasureTheory.ec2Norm`. -/
theorem ec2Norm_def (u : E → ℝ) :
    ec2Norm u =
      (⨆ x : E, ‖u x‖ₑ) + (⨆ x : E, ‖fderiv ℝ u x‖ₑ) +
        (⨆ x : E, ‖iteratedFDeriv ℝ 2 u x‖ₑ) := (rfl)

/-- Pointwise value bound in `ℝ≥0∞` by `ec2Norm`. -/
theorem enorm_le_ec2Norm (u : E → ℝ) (x : E) : ‖u x‖ₑ ≤ ec2Norm u := by
  rw [ec2Norm_def]
  exact (le_iSup (fun y : E ↦ ‖u y‖ₑ) x).trans (le_trans le_self_add le_self_add)

/-- Pointwise first-derivative bound in `ℝ≥0∞` by `ec2Norm`. -/
theorem enorm_fderiv_le_ec2Norm (u : E → ℝ) (x : E) : ‖fderiv ℝ u x‖ₑ ≤ ec2Norm u := by
  rw [ec2Norm_def]
  exact (le_iSup (fun y : E ↦ ‖fderiv ℝ u y‖ₑ) x).trans (le_trans le_add_self le_self_add)

/-- Pointwise second-derivative bound in `ℝ≥0∞` by `ec2Norm`. -/
theorem enorm_iteratedFDeriv_two_le_ec2Norm (u : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 u x‖ₑ ≤ ec2Norm u := by
  rw [ec2Norm_def]
  exact (le_iSup (fun y : E ↦ ‖iteratedFDeriv ℝ 2 u y‖ₑ) x).trans le_add_self

/-- Pointwise real-norm bound on `u x` from `ec2Norm u ≤ ENNReal.ofReal C` (`0 ≤ C`). -/
theorem norm_le_of_ec2Norm_le {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ec2Norm u ≤ ENNReal.ofReal C) (x : E) : ‖u x‖ ≤ C := by
  have hle : ENNReal.ofReal ‖u x‖ ≤ ENNReal.ofReal C := by
    rw [ofReal_norm]
    exact (enorm_le_ec2Norm u x).trans hu
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hle

/-- Pointwise real-norm bound on `fderiv ℝ u x` from `ec2Norm u ≤ ENNReal.ofReal C` (`0 ≤ C`). -/
theorem norm_fderiv_le_of_ec2Norm_le {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ec2Norm u ≤ ENNReal.ofReal C) (x : E) : ‖fderiv ℝ u x‖ ≤ C := by
  have hle : ENNReal.ofReal ‖fderiv ℝ u x‖ ≤ ENNReal.ofReal C := by
    rw [ofReal_norm]
    exact (enorm_fderiv_le_ec2Norm u x).trans hu
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hle

/-- Pointwise real-norm bound on `iteratedFDeriv ℝ 2 u x` from `ec2Norm u ≤ ENNReal.ofReal C`
(`0 ≤ C`). -/
theorem norm_iteratedFDeriv_two_le_of_ec2Norm_le {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ec2Norm u ≤ ENNReal.ofReal C) (x : E) : ‖iteratedFDeriv ℝ 2 u x‖ ≤ C := by
  have hle : ENNReal.ofReal ‖iteratedFDeriv ℝ 2 u x‖ ≤ ENNReal.ofReal C := by
    rw [ofReal_norm]
    exact (enorm_iteratedFDeriv_two_le_ec2Norm u x).trans hu
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hle

end EC2Norm

end Papers.arxiv_2502_07568

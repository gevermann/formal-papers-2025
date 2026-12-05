module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_05783.Definitions
public import Papers.arxiv_2511_05783.MaximumPrinciple

import PaperLib.Analysis.SturmLiouville.WeightedHardy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $L^\infty$ and $L^2$ Estimates and Stability Upper Bounds for Nondegenerate Systems

This module formalizes Section 2.1 (`Proposition \ref{l2.3}` and `Remark 2.2`) and the upper
decay bounds of Section 2.2 (`Theorem \ref{cor2}` (i), (ii), and (iii) Case 1) from Lingyang
Liu, *"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`).

## Main declarations

- `Papers.arxiv_2511_05783.nondegenerateWeight`: the exponential weight
  `α(t) = ∫_0^t l(τ)^{-2} dτ`.
- `Papers.arxiv_2511_05783.noncylindrical_max_norm_antitone`: monotonicity of
  `M(t) = sup_{x ∈ (0, l(t))} |y(x, t)|` (`\eqref{e3.1}`).
- `Papers.arxiv_2511_05783.noncylindrical_max_norm_sq_le`: Poincaré–Sobolev bound
  `M(t)^2 ≤ l(t) ∫_0^{l(t)} |y_x(x, t)|^2 dx` (`\eqref{M2(t)}`).
- `Papers.arxiv_2511_05783.noncylindrical_weighted_energy_deriv_le`: weighted energy
  dissipation inequality (`\eqref{e3.2}`, `\eqref{e3.5}`).
- `Papers.arxiv_2511_05783.nondegenerate_linfty_estimate`: weighted `L∞`-norm estimate
  (`Proposition \ref{l2.3}`, `\eqref{2.2}`).
- `Papers.arxiv_2511_05783.nondegenerate_l2_estimate`: weighted `L²`-norm decay estimate
  (`Remark 2.2`).
- `Papers.arxiv_2511_05783.movingBoundary_inv_sq_integral`: closed-form evaluation of
  `∫_0^t l(τ)^{-2} dτ` for `l(t) = L₀ (1 + k t)^γ` (`\eqref{3.4}`).
- `Papers.arxiv_2511_05783.nondegenerate_exponential_stable`: `L∞` exponential stability for
  `γ ≤ 0` (`Theorem \ref{cor2} (i)`).
- `Papers.arxiv_2511_05783.nondegenerate_subexponential_stable`: `L∞` subexponential stability
  for `0 < γ < 1 / 2` (`Theorem \ref{cor2} (ii)`).
- `Papers.arxiv_2511_05783.nondegenerate_polynomial_stable_at_half`: `L∞` polynomial stability
  for `γ = 1 / 2` (`Theorem \ref{cor2} (iii)` Case 1, `\eqref{4.3}`).

## Source correspondence

- `Manuscript.tex`, Section 2.1:
  - Proposition 2.1 (`\label{l2.3}`, lines 431–493): `nondegenerateWeight`,
    `noncylindrical_max_norm_antitone`, `noncylindrical_max_norm_sq_le`,
    `noncylindrical_weighted_energy_deriv_le`, `nondegenerate_linfty_estimate`.
  - Remark 2.2 (lines 497–511): `nondegenerate_l2_estimate`.
- `Manuscript.tex`, Section 2.2:
  - Equation `\eqref{3.4}` (lines 528–533): `movingBoundary_inv_sq_integral`.
  - Theorem 1.1 (i) (lines 535–559): `nondegenerate_exponential_stable`.
  - Theorem 1.1 (ii) (lines 562–584): `nondegenerate_subexponential_stable`.
  - Theorem 1.1 (iii) Case 1 (lines 586–604):
    `nondegenerate_polynomial_stable_at_half`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Real Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2511_05783

/-! ### Exponential Weight Function and Calculus Helpers -/

/-- The exponential weight function `α(t) = ∫_0^t l(τ)^{-2} dτ` from Proposition 2.1. -/
noncomputable def nondegenerateWeight (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, (l τ)⁻¹ ^ 2

theorem nondegenerateWeight_def (l : ℝ → ℝ) (t : ℝ) :
    nondegenerateWeight l t = ∫ τ in (0 : ℝ)..t, (l τ)⁻¹ ^ 2 :=
  rfl

@[simp]
theorem nondegenerateWeight_zero (l : ℝ → ℝ) :
    nondegenerateWeight l 0 = 0 := by
  simp [nondegenerateWeight]

private theorem continuousOn_inv_sq_of_pos {l : ℝ → ℝ} {a b : ℝ}
    (hl_cont : ContinuousOn l (Icc a b)) (hl_pos : ∀ t ∈ Icc a b, 0 < l t) :
    ContinuousOn (fun τ ↦ (l τ)⁻¹ ^ 2) (Icc a b) :=
  (hl_cont.inv₀ fun t ht ↦ (hl_pos t ht).ne').pow 2

theorem hasDerivAt_nondegenerateWeight {l : ℝ → ℝ} {T t : ℝ} (_hT : 0 < T)
    (hl_cont : ContinuousOn l (Icc 0 T)) (hl_pos : ∀ s ∈ Icc 0 T, 0 < l s)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (nondegenerateWeight l) ((l t)⁻¹ ^ 2) t := by
  have hcont := continuousOn_inv_sq_of_pos hl_cont hl_pos
  have hint : IntervalIntegrable (fun τ ↦ (l τ)⁻¹ ^ 2) volume 0 t :=
    (hcont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hcontAt : ContinuousAt (fun τ ↦ (l τ)⁻¹ ^ 2) t :=
    (hcont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ (l τ)⁻¹ ^ 2) (𝓝 t) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun τ hτ ↦ (hcont τ (Ioo_subset_Icc_self hτ)).continuousAt (Icc_mem_nhds hτ.1 hτ.2)) t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

theorem deriv_nondegenerateWeight {l : ℝ → ℝ} {T t : ℝ} (hT : 0 < T)
    (hl_cont : ContinuousOn l (Icc 0 T)) (hl_pos : ∀ s ∈ Icc 0 T, 0 < l s)
    (ht : t ∈ Ioo 0 T) :
    deriv (nondegenerateWeight l) t = (l t)⁻¹ ^ 2 :=
  (hasDerivAt_nondegenerateWeight hT hl_cont hl_pos ht).deriv

private theorem continuousOn_nondegenerateWeight {l : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hl_cont : ContinuousOn l (Icc 0 T)) (hl_pos : ∀ s ∈ Icc 0 T, 0 < l s) :
    ContinuousOn (nondegenerateWeight l) (Icc 0 T) := by
  have hint : IntervalIntegrable (fun τ ↦ (l τ)⁻¹ ^ 2) volume 0 T :=
    (continuousOn_inv_sq_of_pos hl_cont hl_pos).intervalIntegrable_of_Icc hT.le
  have hmem0 : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩
  exact (intervalIntegral.continuousOn_primitive_interval' hint hmem0).mono
    (by rw [uIcc_of_le hT.le])

/-- Relating the squared `Lp` norm `‖f‖ ^ 2` on `(0, L₀)` to the Lebesgue integral of `g ^ 2`
for any representative `g` equal a.e. to `f`. -/
private theorem lp_norm_sq_eq_integral_sq {L₀ : ℝ}
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) {g : ℝ → ℝ}
    (hf_ae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] g) :
    ‖f‖ ^ 2 = ∫ x in Ioo 0 L₀, g x ^ 2 := by
  have hmem : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioo 0 L₀)) := Lp.memLp f
  have hnorm : ‖f‖ = (eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (Ioo 0 L₀))).toReal := rfl
  rw [hnorm, hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, rpow_two]
  simp_rw [sq_abs]
  have hint_nonneg : 0 ≤ ∫ x in Ioo 0 L₀, (f : ℝ → ℝ) x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hrpow_nonneg : 0 ≤ (∫ x in Ioo 0 L₀, (f : ℝ → ℝ) x ^ 2) ^ (2 : ℝ)⁻¹ :=
    rpow_nonneg hint_nonneg _
  rw [ENNReal.toReal_ofReal hrpow_nonneg, ← rpow_natCast, ← rpow_mul hint_nonneg]
  norm_num
  exact integral_congr_ae (hf_ae.mono fun x hx ↦ by simp [hx])

/-- Time-shifting a classical nondegenerate parabolic solution from `[t₁, t₂]` to `[0, t₂ - t₁]`. -/
private theorem shiftTime_noncylindrical {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (_ht₁t₂ : t₁ < t₂) (ht₂T : t₂ ≤ T)
    (hysol : IsNoncylindricalParabolicSol l a T y) :
    IsNoncylindricalParabolicSol (fun s ↦ l (t₁ + s)) (fun x s ↦ a x (t₁ + s)) (t₂ - t₁)
      (fun x s ↦ y x (t₁ + s)) := by
  obtain ⟨hy_cont, hypde, hy_int, hy_en⟩ := hysol
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, t₁ + p.2))
        (closedNonCylindricalDomain (fun s ↦ l (t₁ + s)) (t₂ - t₁)) :=
      continuous_fst.continuousOn.prodMk (continuous_const.add continuous_snd).continuousOn
    refine hy_cont.comp hmap fun p hp ↦ ?_
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  · intro p hp
    have hp' : (p.1, t₁ + p.2) ∈ nonCylindricalDomain l T :=
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    obtain ⟨hc2, htd, hax, heq⟩ := hypde (p.1, t₁ + p.2) hp'
    have hshift : HasDerivAt (fun s : ℝ ↦ t₁ + s) 1 p.2 := by
      simpa using (hasDerivAt_id p.2).const_add t₁
    have htd' : HasDerivAt (fun s ↦ y p.1 (t₁ + s))
        (deriv (fun t ↦ y p.1 t) (t₁ + p.2)) p.2 :=
      (HasDerivAt.comp p.2 htd.hasDerivAt hshift).congr_deriv (mul_one _)
    refine ⟨hc2, htd'.differentiableAt, hax, ?_⟩
    rw [htd'.deriv]
    exact heq
  · intro s hs
    exact hy_int (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    have hs' : t₁ + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hdE, hderivE⟩ := hy_en (t₁ + s) hs'
    have hshift : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₁
    have hdE' : HasDerivAt (fun r ↦ ∫ x in Ioo 0 (l (t₁ + r)), y x (t₁ + r) ^ 2)
        (deriv (fun t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2) (t₁ + s)) s :=
      (HasDerivAt.comp s hdE.hasDerivAt hshift).congr_deriv (mul_one _)
    refine ⟨hdE'.differentiableAt, ?_⟩
    rw [hdE'.deriv]
    exact hderivE

/-! ### Section 2.1: $L^\infty$ and $L^2$ Estimates (`Proposition \ref{l2.3}`, `Remark 2.2`) -/

/-- **Equation `\eqref{e3.1}`**: for a classical solution `y` to `\eqref{e2.1}` with homogeneous
Dirichlet boundary conditions `y(0, t) = y(l(t), t) = 0`, the spatial supremum norm
`M(t) = sup_{x ∈ (0, l(t))} |y(x, t)|` is antitone (nonincreasing) on `[0, T]`. -/
theorem noncylindrical_max_norm_antitone {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T ρ : ℝ} (_hT : 0 < T) (hρ : 0 < ρ)
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hl_pos : ∀ t ∈ Icc 0 T, 0 < l t)
    (ha_low : ∀ p ∈ nonCylindricalDomain l T, ρ ≤ a p.1 p.2)
    (ha_cont : ∀ p ∈ nonCylindricalDomain l T, ContinuousAt (fun x ↦ a x p.2) p.1)
    (hysol : IsNoncylindricalParabolicSol l a T y)
    (hlateral : ∀ t ∈ Icc 0 T, y 0 t = 0 ∧ y (l t) t = 0) :
    AntitoneOn (spatialSupNorm l y) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ ht₁t₂
  rcases ht₁t₂.eq_or_lt with rfl | ht₁_lt
  · exact le_rfl
  have ⟨hy_cont, _, _, _⟩ := hysol
  set M₁ := spatialSupNorm l y t₁
  have hM₁_nonneg : 0 ≤ M₁ := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hbdd₁ : BddAbove (range (fun x : Ioo 0 (l t₁) ↦ |y x.1 t₁|)) := by
    have hcont₁ : ContinuousOn (fun x ↦ |y x t₁|) (Icc 0 (l t₁)) :=
      (hy_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨ht₁, hx⟩).abs
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont₁
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hC (mem_image_of_mem _ (Ioo_subset_Icc_self x.2))
  have hinit_bound : ∀ x ∈ Icc 0 (l t₁), -M₁ ≤ y x t₁ ∧ y x t₁ ≤ M₁ := by
    intro x hx
    rw [← abs_le]
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [(hlateral t₁ ht₁).1, abs_zero]; exact hM₁_nonneg
    · rcases hx.2.eq_or_lt with hxl | hxl
      · rw [hxl, (hlateral t₁ ht₁).2, abs_zero]; exact hM₁_nonneg
      · exact le_ciSup hbdd₁ ⟨x, ⟨hx0, hxl⟩⟩
  have hshift_sol := shiftTime_noncylindrical ht₁.1 ht₁_lt ht₂.2 hysol
  have hl_shift_cont : ContinuousOn (fun s ↦ l (t₁ + s)) (Icc 0 (t₂ - t₁)) :=
    hl_cont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩
  have hext := noncylindrical_extremum_principle (sub_pos.mpr ht₁_lt) hρ
    hl_shift_cont
    (fun s hs ↦ hl_pos (t₁ + s) ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩)
    (fun p hp ↦ ha_low (p.1, t₁ + p.2)
      ⟨⟨by linarith [ht₁.1, hp.1.1], by linarith [ht₂.2, hp.1.2]⟩, hp.2⟩)
    (fun p hp ↦ ha_cont (p.1, t₁ + p.2)
      ⟨⟨by linarith [ht₁.1, hp.1.1], by linarith [ht₂.2, hp.1.2]⟩, hp.2⟩)
    hshift_sol
    (fun x hx ↦ by rw [add_zero] at hx ⊢; exact hinit_bound x hx)
    (fun s hs ↦ by
      have hs' : t₁ + s ∈ Icc 0 T := ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩
      rw [(hlateral (t₁ + s) hs').1, (hlateral (t₁ + s) hs').2]
      exact ⟨neg_nonpos.mpr hM₁_nonneg, hM₁_nonneg, neg_nonpos.mpr hM₁_nonneg, hM₁_nonneg⟩)
  have hne₂ : Nonempty (Ioo 0 (l t₂)) :=
    ⟨⟨l t₂ / 2, half_pos (hl_pos t₂ ht₂), half_lt_self (hl_pos t₂ ht₂)⟩⟩
  refine ciSup_le fun x ↦ ?_
  have hx2 : x.1 ∈ Ioo 0 (l (t₁ + (t₂ - t₁))) := by rw [add_sub_cancel]; exact x.2
  have hpt := hext (t₂ - t₁) ⟨sub_nonneg.mpr ht₁_lt.le, le_rfl⟩ x.1 (Ioo_subset_Icc_self hx2)
  rw [add_sub_cancel] at hpt
  exact abs_le.mpr hpt

/-- **Equation `\eqref{M2(t)}`**: for `t ∈ (0, T)`,
`M(t)^2 ≤ l(t) ∫_0^{l(t)} |y_x(x, t)|^2 dx`. -/
theorem noncylindrical_max_norm_sq_le {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T t : ℝ} (hl_pos : ∀ s ∈ Icc 0 T, 0 < l s)
    (hysol : IsNoncylindricalParabolicSol l a T y)
    (hlateral : ∀ s ∈ Icc 0 T, y 0 s = 0 ∧ y (l s) s = 0)
    (ht : t ∈ Ioo 0 T) :
    spatialSupNorm l y t ^ 2 ≤ l t * ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 := by
  obtain ⟨hy_cont, hypde, hy_int, _⟩ := hysol
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hlt_pos : 0 < l t := hl_pos t ht_icc
  have hcont_t : ContinuousOn (fun x ↦ y x t) (Icc 0 (l t)) :=
    hy_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨ht_icc, hx⟩
  have hderiv_t : ∀ x ∈ Ioo 0 (l t), HasDerivAt (fun ξ ↦ y ξ t) (deriv (fun ξ ↦ y ξ t) x) x := by
    intro x hx
    obtain ⟨hc2, _, _, _⟩ := hypde (x, t) ⟨ht, hx⟩
    exact (hc2.differentiableAt two_ne_zero).hasDerivAt
  have hne : Nonempty (Ioo 0 (l t)) := ⟨⟨l t / 2, half_pos hlt_pos, half_lt_self hlt_pos⟩⟩
  set R := l t * ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg hlt_pos.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have hsup_le : spatialSupNorm l y t ≤ Real.sqrt R := by
    refine ciSup_le fun x ↦ ?_
    have hsq := MeasureTheory.sq_le_mul_integral_sq_of_left_zero hlt_pos hcont_t
      (hlateral t ht_icc).1 hderiv_t (hy_int t ht).2 (Ioo_subset_Icc_self x.2)
    rw [← sq_abs] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hsup_nonneg : 0 ≤ spatialSupNorm l y t := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  exact calc spatialSupNorm l y t ^ 2 ≤ Real.sqrt R ^ 2 := (by gcongr)
    _ = R := Real.sq_sqrt hR_nonneg

/-- **Equations `\eqref{e3.2}` and `\eqref{e3.5}`**: weighted energy dissipation inequality
`d/dt (e^{ρ α(t)} ∫_0^{l(t)} y(x, t)^2 dx) ≤ -ρ e^{ρ α(t)} ∫_0^{l(t)} |y_x(x, t)|^2 dx`
for `t ∈ (0, T)`. -/
theorem noncylindrical_weighted_energy_deriv_le {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T ρ t : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hl_pos : ∀ s ∈ Icc 0 T, 0 < l s)
    (ha_low : ∀ p ∈ nonCylindricalDomain l T, ρ ≤ a p.1 p.2)
    (ha_cont : ∀ s ∈ Ioo 0 T, ContinuousOn (fun x ↦ a x s) (Icc 0 (l s)))
    (hysol : IsNoncylindricalParabolicSol l a T y)
    (hlateral : ∀ s ∈ Icc 0 T, y 0 s = 0 ∧ y (l s) s = 0)
    (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ Real.exp (ρ * nondegenerateWeight l s) * ∫ x in Ioo 0 (l s), y x s ^ 2) t ≤
      -ρ * Real.exp (ρ * nondegenerateWeight l t) *
        ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 := by
  obtain ⟨hy_cont, hypde, hy_int, hy_en⟩ := hysol
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hlt_pos : 0 < l t := hl_pos t ht_icc
  set α := nondegenerateWeight l
  set E := fun s ↦ ∫ x in Ioo 0 (l s), y x s ^ 2
  have hd_α : HasDerivAt α ((l t)⁻¹ ^ 2) t :=
    hasDerivAt_nondegenerateWeight hT hl_cont hl_pos ht
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (ρ * α s))
      (Real.exp (ρ * α t) * (ρ * (l t)⁻¹ ^ 2)) t :=
    HasDerivAt.exp (hd_α.const_mul ρ)
  obtain ⟨hd_E, hderiv_E⟩ := hy_en t ht
  have hd_prod : HasDerivAt (fun s ↦ Real.exp (ρ * α s) * E s)
      (Real.exp (ρ * α t) * (ρ * (l t)⁻¹ ^ 2) * E t + Real.exp (ρ * α t) * deriv E t) t :=
    hd_exp.mul hd_E.hasDerivAt
  rw [hd_prod.deriv, hderiv_E]
  have hcont_t : ContinuousOn (fun x ↦ y x t) (Icc 0 (l t)) :=
    hy_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨ht_icc, hx⟩
  have hderiv_t : ∀ x ∈ Ioo 0 (l t), HasDerivAt (fun ξ ↦ y ξ t) (deriv (fun ξ ↦ y ξ t) x) x := by
    intro x hx
    obtain ⟨hc2, _, _, _⟩ := hypde (x, t) ⟨ht, hx⟩
    exact (hc2.differentiableAt two_ne_zero).hasDerivAt
  have hpoincare : E t ≤ l t ^ 2 * ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 :=
    MeasureTheory.integral_sq_le_sq_mul_integral_sq_of_left_zero hlt_pos hcont_t
      (hlateral t ht_icc).1 hderiv_t (hy_int t ht).2
  have hpoincare' : (l t)⁻¹ ^ 2 * E t ≤ ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpoincare (sq_nonneg (l t)⁻¹)
    have hcancel : (l t)⁻¹ ^ 2 * (l t ^ 2 * ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2) =
        ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 := by
      have hne : l t ≠ 0 := hlt_pos.ne'
      field_simp [hne]
    linarith
  have ha_int : IntegrableOn (fun x ↦ a x t * deriv (fun ξ ↦ y ξ t) x ^ 2) (Ioo 0 (l t)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (ha_cont t ht).norm
    refine (hy_int t ht).2.bdd_mul (c := C)
      (((ha_cont t ht).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC (mem_image_of_mem _ (Ioo_subset_Icc_self hx))
  have ha_ge : ρ * ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 ≤
      ∫ x in Ioo 0 (l t), a x t * deriv (fun ξ ↦ y ξ t) x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hy_int t ht).2.const_mul ρ) ha_int measurableSet_Ioo fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (ha_low (x, t) ⟨ht, hx⟩) (sq_nonneg _)
  have hexp_pos : 0 < Real.exp (ρ * α t) := Real.exp_pos _
  set G := ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2
  have hterm1 : Real.exp (ρ * α t) * (ρ * (l t)⁻¹ ^ 2) * E t ≤ Real.exp (ρ * α t) * (ρ * G) := by
    have h1 : ρ * ((l t)⁻¹ ^ 2 * E t) ≤ ρ * G := mul_le_mul_of_nonneg_left hpoincare' hρ.le
    calc Real.exp (ρ * α t) * (ρ * (l t)⁻¹ ^ 2) * E t
        = Real.exp (ρ * α t) * (ρ * ((l t)⁻¹ ^ 2 * E t)) := (by ring)
      _ ≤ Real.exp (ρ * α t) * (ρ * G) := mul_le_mul_of_nonneg_left h1 hexp_pos.le
  have hterm2 :
      Real.exp (ρ * α t) * (-2 * ∫ x in Ioo 0 (l t), a x t * deriv (fun ξ ↦ y ξ t) x ^ 2) ≤
        Real.exp (ρ * α t) * (-2 * (ρ * G)) :=
    mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
  dsimp [α, E, G] at hterm1 hterm2 ⊢
  linarith

/-- Continuity of the spatial `L²` energy `t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2` on `[0, T]`. -/
private theorem continuousOn_spatialEnergy {l : ℝ → ℝ} {y : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hl_pos : ∀ s ∈ Icc 0 T, 0 < l s)
    (hy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) (closedNonCylindricalDomain l T)) :
    ContinuousOn (fun t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2) (Icc 0 T) := by
  obtain ⟨Lmax, hLmax⟩ := isCompact_Icc.bddAbove_image hl_cont
  have hD_comp : IsCompact (closedNonCylindricalDomain l T) := by
    have hD_eq : closedNonCylindricalDomain l T =
        (fun q : ℝ × ℝ ↦ (l q.2 * q.1, q.2)) '' (Icc 0 1 ×ˢ Icc 0 T) := by
      ext p
      change p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc 0 (l p.2) ↔
        ∃ q ∈ Icc 0 1 ×ˢ Icc 0 T, (l q.2 * q.1, q.2) = p
      simp only [mem_prod]
      constructor
      · rintro ⟨hp2, hp1⟩
        have hlt_pos : 0 < l p.2 := hl_pos p.2 hp2
        refine ⟨(p.1 / l p.2, p.2), ⟨⟨div_nonneg hp1.1 hlt_pos.le,
          (div_le_one hlt_pos).mpr hp1.2⟩, hp2⟩, ?_⟩
        ext
        · exact mul_div_cancel₀ p.1 hlt_pos.ne'
        · rfl
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hlt_pos : 0 < l q.2 := hl_pos q.2 hq2
        exact ⟨hq2, ⟨mul_nonneg hlt_pos.le hq1.1, mul_le_of_le_one_right hlt_pos.le hq1.2⟩⟩
    rw [hD_eq]
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    exact (hl_cont.comp continuous_snd.continuousOn
      fun _ hq ↦ (Set.mem_prod.mp hq).2).mul continuous_fst.continuousOn
  obtain ⟨My, hMy⟩ := hD_comp.bddAbove_image hy_cont.abs
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ closedNonCylindricalDomain l T :=
    ⟨⟨le_rfl, hT.le⟩, ⟨le_rfl, (hl_pos 0 ⟨le_rfl, hT.le⟩).le⟩⟩
  have hMy_nonneg : 0 ≤ My := le_trans (abs_nonneg _) (hMy (mem_image_of_mem _ h0_mem))
  set μ := volume.restrict (Ioo 0 Lmax)
  have heq_ind : ∀ t ∈ Icc 0 T,
      (∫ x in Ioo 0 (l t), y x t ^ 2) =
        ∫ x, (Ioo 0 (l t)).indicator (fun ξ ↦ y ξ t ^ 2) x ∂μ := by
    intro t ht
    have hsub : Ioo 0 (l t) ⊆ Ioo 0 Lmax :=
      Ioo_subset_Ioo_right (hLmax (mem_image_of_mem _ ht))
    dsimp [μ]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
  intro t₀ ht₀
  rw [ContinuousWithinAt]
  have hlim : Tendsto (fun t ↦ ∫ x, (Ioo 0 (l t)).indicator (fun ξ ↦ y ξ t ^ 2) x ∂μ)
      (𝓝[Icc 0 T] t₀) (𝓝 (∫ x, (Ioo 0 (l t₀)).indicator (fun ξ ↦ y ξ t₀ ^ 2) x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ My ^ 2) ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hcont_t : ContinuousOn (fun x ↦ y x t ^ 2) (Ioo 0 (l t)) :=
        (hy_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ ⟨ht, Ioo_subset_Icc_self hx⟩).pow 2
      have hmeas_vol :
          AEStronglyMeasurable ((Ioo 0 (l t)).indicator (fun ξ ↦ y ξ t ^ 2)) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hcont_t.aestronglyMeasurable measurableSet_Ioo)
      exact hmeas_vol.restrict
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      by_cases hx : x ∈ Ioo 0 (l t)
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_sq]
        have hmem_xt : (x, t) ∈ closedNonCylindricalDomain l T := ⟨ht, Ioo_subset_Icc_self hx⟩
        have hb : |y x t| ≤ My := hMy (mem_image_of_mem _ hmem_xt)
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg hMy_nonneg])
      · rw [indicator_of_notMem hx, norm_zero]
        exact sq_nonneg My
    · have hne : ∀ᵐ x ∂μ, x ≠ l t₀ := by
        rw [ae_iff]
        have hsub : {x | ¬ x ≠ l t₀} ⊆ {l t₀} := fun x hx ↦ by simpa using hx
        exact measure_mono_null hsub (measure_singleton _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with x hx hx_ne
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hev_lt : ∀ᶠ t in 𝓝[Icc 0 T] t₀, x < l t :=
          (hl_cont t₀ ht₀).tendsto.eventually (lt_mem_nhds hlt)
        have hlim_y : Tendsto (fun t ↦ y x t ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 (y x t₀ ^ 2)) := by
          have hy_ev : Tendsto (fun t ↦ y x t) (𝓝[Icc 0 T] t₀) (𝓝 (y x t₀)) := by
            have h1 : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[Icc 0 T] t₀)
                (𝓝[closedNonCylindricalDomain l T] (x, t₀)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨(continuous_const.prodMk continuous_id).continuousWithinAt, ?_⟩
              filter_upwards [self_mem_nhdsWithin, hev_lt] with t ht hxt
              exact ⟨ht, ⟨hx.1.le, hxt.le⟩⟩
            exact (hy_cont (x, t₀) ⟨ht₀, ⟨hx.1.le, hlt.le⟩⟩).tendsto.comp h1
          exact hy_ev.pow 2
        have hx0_mem : x ∈ Ioo 0 (l t₀) := ⟨hx.1, hlt⟩
        rw [indicator_of_mem hx0_mem]
        refine hlim_y.congr' ?_
        filter_upwards [hev_lt] with t hxt
        have hxt_mem : x ∈ Ioo 0 (l t) := ⟨hx.1, hxt⟩
        exact (indicator_of_mem hxt_mem (fun ξ ↦ y ξ t ^ 2)).symm
      · have hev_gt : ∀ᶠ t in 𝓝[Icc 0 T] t₀, l t < x :=
          (hl_cont t₀ ht₀).tendsto.eventually (gt_mem_nhds hgt)
        have hx0_not : x ∉ Ioo 0 (l t₀) := fun h ↦ not_lt.mpr h.2.le hgt
        rw [indicator_of_notMem hx0_not]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_gt] with t hxt
        have hxt_not : x ∉ Ioo 0 (l t) := fun h ↦ not_lt.mpr h.2.le hxt
        exact (indicator_of_notMem hxt_not (fun ξ ↦ y ξ t ^ 2)).symm
  rw [heq_ind t₀ ht₀]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heq_ind t ht).symm

/-- Monotonicity of the Lyapunov functional
`H(t) = e^{ρ α(t)} ∫_0^{l(t)} y(x, t)^2 dx + ρ M(T)^2 ∫_0^t e^{ρ α(τ)} / l(τ) dτ` on `[0, T]`. -/
private lemma nondegenerate_linfty_lyapunov_antitone {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hl_pos : ∀ t ∈ Icc 0 T, 0 < l t)
    (ha_low : ∀ p ∈ nonCylindricalDomain l T, ρ ≤ a p.1 p.2)
    (ha_cont : ∀ t ∈ Ioo 0 T, ContinuousOn (fun x ↦ a x t) (Icc 0 (l t)))
    (hysol : IsNoncylindricalParabolicSol l a T y)
    (hlateral : ∀ t ∈ Icc 0 T, y 0 t = 0 ∧ y (l t) t = 0) :
    AntitoneOn
      (fun t ↦ Real.exp (ρ * nondegenerateWeight l t) * (∫ x in Ioo 0 (l t), y x t ^ 2) +
        ρ * spatialSupNorm l y T ^ 2 *
          ∫ τ in (0 : ℝ)..t, Real.exp (ρ * nondegenerateWeight l τ) / l τ)
      (Icc 0 T) := by
  have ha_cont_pt : ∀ p ∈ nonCylindricalDomain l T, ContinuousAt (fun x ↦ a x p.2) p.1 := fun p hp ↦
    (ha_cont p.2 hp.1 p.1 (Ioo_subset_Icc_self hp.2)).continuousAt (Icc_mem_nhds hp.2.1 hp.2.2)
  have hanti :=
    noncylindrical_max_norm_antitone hT hρ hl_cont hl_pos ha_low ha_cont_pt hysol hlateral
  set MT := spatialSupNorm l y T
  have hMT_nonneg : 0 ≤ MT := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  set α := nondegenerateWeight l
  set E := fun t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2
  set F := fun t ↦ Real.exp (ρ * α t) * E t
  set g := fun t ↦ Real.exp (ρ * α t) / l t
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_nondegenerateWeight hT hl_cont hl_pos).const_mul ρ)).div hl_cont
      fun t ht ↦ (hl_pos t ht).ne'
  have hG_cont : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 T) := by
    have hint : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT.le
    have hmem0 : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩
    exact (intervalIntegral.continuousOn_primitive_interval' hint hmem0).mono
      (by rw [uIcc_of_le hT.le])
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_nondegenerateWeight hT hl_cont hl_pos).const_mul ρ)).mul
      (continuousOn_spatialEnergy hT hl_cont hl_pos hysol.1)
  have hH_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ F s + ρ * MT ^ 2 * ∫ τ in (0 : ℝ)..s, g τ)
        (deriv F t + ρ * MT ^ 2 * g t) t := by
    intro t ht
    have hd_α := hasDerivAt_nondegenerateWeight hT hl_cont hl_pos ht
    have hd_E := (hysol.2.2.2 t ht).1.hasDerivAt
    have hd_F : HasDerivAt F (deriv F t) t :=
      ((HasDerivAt.exp (hd_α.const_mul ρ)).mul hd_E).congr_deriv
        ((HasDerivAt.exp (hd_α.const_mul ρ)).mul hd_E).deriv.symm
    have hint_t : IntervalIntegrable g volume 0 t :=
      (hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hg_at : ContinuousAt g t :=
      (hg_cont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun τ hτ ↦ (hg_cont τ (Ioo_subset_Icc_self hτ)).continuousAt (Icc_mem_nhds hτ.1 hτ.2))
        t ht
    have hd_G : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right hint_t hg_meas hg_at
    exact hd_F.add (hd_G.const_mul (ρ * MT ^ 2))
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (hF_cont.add (hG_cont.const_mul (ρ * MT ^ 2))) ?_ ?_
  · rw [interior_Icc]
    intro t ht
    exact (hH_deriv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    dsimp [F, E, α, g]
    rw [(hH_deriv t ht).deriv]
    have hdF := noncylindrical_weighted_energy_deriv_le hT hρ hl_cont hl_pos ha_low ha_cont
      hysol hlateral ht
    have hM2 := noncylindrical_max_norm_sq_le hl_pos hysol hlateral ht
    have hMT_le : MT ^ 2 ≤ spatialSupNorm l y t ^ 2 := by
      have hle := hanti (Ioo_subset_Icc_self ht) ⟨hT.le, le_rfl⟩ ht.2.le
      have hst_nonneg : 0 ≤ spatialSupNorm l y t := Real.iSup_nonneg fun _ ↦ abs_nonneg _
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hMT_nonneg, abs_of_nonneg hst_nonneg])
    have hlt_pos : 0 < l t := hl_pos t (Ioo_subset_Icc_self ht)
    have hexp_pos : 0 < Real.exp (ρ * α t) := Real.exp_pos _
    have h1 : -ρ * Real.exp (ρ * α t) * ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 ≤
        -ρ * Real.exp (ρ * α t) * (spatialSupNorm l y t ^ 2 / l t) := by
      have hdiv : spatialSupNorm l y t ^ 2 / l t ≤
          ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 :=
        (div_le_iff₀' hlt_pos).mpr hM2
      exact mul_le_mul_of_nonpos_left hdiv (by nlinarith)
    have h2 : -ρ * Real.exp (ρ * α t) * (spatialSupNorm l y t ^ 2 / l t) ≤
        -ρ * MT ^ 2 * g t := by
      dsimp [g]
      have hstep : MT ^ 2 / l t ≤ spatialSupNorm l y t ^ 2 / l t :=
        div_le_div_of_nonneg_right hMT_le hlt_pos.le
      have hring1 : -ρ * Real.exp (ρ * α t) * (spatialSupNorm l y t ^ 2 / l t) =
          -(ρ * Real.exp (ρ * α t)) * (spatialSupNorm l y t ^ 2 / l t) := by ring
      have hring2 : -ρ * MT ^ 2 * (Real.exp (ρ * α t) / l t) =
          -(ρ * Real.exp (ρ * α t)) * (MT ^ 2 / l t) := by ring
      rw [hring1, hring2]
      exact mul_le_mul_of_nonpos_left hstep (neg_nonpos.mpr (by positivity))
    dsimp [F, E, α, g] at hdF h1 h2
    linarith

/-- **Proposition 2.1 (`\label{l2.3}`, `\eqref{2.2}`)**: weighted `L∞`-norm decay estimate for a
classical solution `y` to `\eqref{e2.1}` with homogeneous lateral Dirichlet boundary conditions
and initial datum `y₀ ∈ L²(0, l(0))`. -/
theorem nondegenerate_linfty_estimate {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hl_pos : ∀ t ∈ Icc 0 T, 0 < l t)
    (ha_low : ∀ p ∈ nonCylindricalDomain l T, ρ ≤ a p.1 p.2)
    (ha_cont : ∀ t ∈ Ioo 0 T, ContinuousOn (fun x ↦ a x t) (Icc 0 (l t)))
    (hysol : IsNoncylindricalParabolicSol l a T y)
    (hlateral : ∀ t ∈ Icc 0 T, y 0 t = 0 ∧ y (l t) t = 0)
    (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 (l 0))))
    (hinit : (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (l 0))] fun x ↦ y x 0) :
    spatialSupNorm l y T ≤
      ‖y₀‖ * (∫ t in (0 : ℝ)..T, ρ * Real.exp (ρ * nondegenerateWeight l t) / l t) ^
        (-(1 / 2 : ℝ)) := by
  set MT := spatialSupNorm l y T
  have hMT_nonneg : 0 ≤ MT := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  set α := nondegenerateWeight l
  set g := fun t ↦ Real.exp (ρ * α t) / l t
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_nondegenerateWeight hT hl_cont hl_pos).const_mul ρ)).div hl_cont
      fun t ht ↦ (hl_pos t ht).ne'
  have hH_anti := nondegenerate_linfty_lyapunov_antitone hT hρ hl_cont hl_pos ha_low ha_cont
    hysol hlateral
  have hHT_le_H0 := hH_anti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  dsimp only at hHT_le_H0
  have hH0 : Real.exp (ρ * α 0) * (∫ x in Ioo 0 (l 0), y x 0 ^ 2) +
      ρ * MT ^ 2 * (∫ τ in (0 : ℝ)..0, g τ) = ‖y₀‖ ^ 2 := by
    dsimp [α]
    simp only [nondegenerateWeight_zero, mul_zero, Real.exp_zero, one_mul,
      intervalIntegral.integral_same, add_zero]
    exact (lp_norm_sq_eq_integral_sq y₀ hinit).symm
  have hFT_nonneg : 0 ≤ Real.exp (ρ * α T) * ∫ x in Ioo 0 (l T), y x T ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  set I := ∫ t in (0 : ℝ)..T, ρ * Real.exp (ρ * nondegenerateWeight l t) / l t
  have hI_eq : I = ρ * ∫ τ in (0 : ℝ)..T, g τ := by
    dsimp [I, g]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hI_pos : 0 < I := by
    rw [hI_eq]
    refine mul_pos hρ ?_
    obtain ⟨tmin, htmin_mem, htmin_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hT.le⟩⟩ hg_cont
    have hm_pos : 0 < g tmin := div_pos (Real.exp_pos _) (hl_pos tmin htmin_mem)
    have hconst_le : ∫ _ in (0 : ℝ)..T, g tmin ≤ ∫ τ in (0 : ℝ)..T, g τ :=
      intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
        (hg_cont.intervalIntegrable_of_Icc hT.le) fun t ht ↦ htmin_min ht
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hconst_le
    linarith [mul_pos hT hm_pos]
  have hsq_bound : MT ^ 2 ≤ ‖y₀‖ ^ 2 * I⁻¹ := by
    have h1 : MT ^ 2 * I ≤ ‖y₀‖ ^ 2 := by
      have h2 : ρ * MT ^ 2 * ∫ τ in (0 : ℝ)..T, g τ ≤ ‖y₀‖ ^ 2 := by linarith
      linarith [show MT ^ 2 * I = ρ * MT ^ 2 * ∫ τ in (0 : ℝ)..T, g τ by rw [hI_eq]; ring]
    exact (le_mul_inv_iff₀ hI_pos).mpr h1
  have hrpow : (‖y₀‖ ^ 2 * I⁻¹) ^ (1 / 2 : ℝ) = ‖y₀‖ * I ^ (-(1 / 2 : ℝ)) := by
    rw [mul_rpow (sq_nonneg _) (inv_nonneg.mpr hI_pos.le),
      ← rpow_natCast ‖y₀‖ 2, ← rpow_mul (norm_nonneg _), inv_rpow hI_pos.le,
      rpow_neg hI_pos.le]
    norm_num
  exact calc MT = (MT ^ 2) ^ (1 / 2 : ℝ) :=
        (by rw [← rpow_natCast MT 2, ← rpow_mul hMT_nonneg]; norm_num)
    _ ≤ (‖y₀‖ ^ 2 * I⁻¹) ^ (1 / 2 : ℝ) := rpow_le_rpow (sq_nonneg _) hsq_bound (by norm_num)
    _ = ‖y₀‖ * I ^ (-(1 / 2 : ℝ)) := hrpow

/-- **Remark 2.2**: exponential `L²`-norm decay estimate
`∫_0^{l(T)} y(x, T)^2 dx ≤ e^{-ρ α(T)} ‖y₀‖_{L²(0, l(0))}^2`. -/
theorem nondegenerate_l2_estimate {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hl_pos : ∀ t ∈ Icc 0 T, 0 < l t)
    (ha_low : ∀ p ∈ nonCylindricalDomain l T, ρ ≤ a p.1 p.2)
    (ha_cont : ∀ t ∈ Ioo 0 T, ContinuousOn (fun x ↦ a x t) (Icc 0 (l t)))
    (hysol : IsNoncylindricalParabolicSol l a T y)
    (hlateral : ∀ t ∈ Icc 0 T, y 0 t = 0 ∧ y (l t) t = 0)
    (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 (l 0))))
    (hinit : (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (l 0))] fun x ↦ y x 0) :
    ∫ x in Ioo 0 (l T), y x T ^ 2 ≤
      Real.exp (-ρ * nondegenerateWeight l T) * ‖y₀‖ ^ 2 := by
  set α := nondegenerateWeight l
  set E := fun t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2
  set F := fun t ↦ Real.exp (ρ * α t) * E t
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_nondegenerateWeight hT hl_cont hl_pos).const_mul ρ)).mul
      (continuousOn_spatialEnergy hT hl_cont hl_pos hysol.1)
  have hF_anti : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have hd_α := hasDerivAt_nondegenerateWeight hT hl_cont hl_pos ht
      have hd_E := (hysol.2.2.2 t ht).1.hasDerivAt
      exact ((HasDerivAt.exp (hd_α.const_mul ρ)).mul hd_E).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hdF := noncylindrical_weighted_energy_deriv_le hT hρ hl_cont hl_pos ha_low ha_cont
        hysol hlateral ht
      have hderiv_le : deriv F t ≤
          -ρ * Real.exp (ρ * α t) * ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 := hdF
      have hgrad_nonneg : 0 ≤ ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hexp_pos : 0 < Real.exp (ρ * α t) := Real.exp_pos _
      have hnonpos : -ρ * Real.exp (ρ * α t) *
          ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 ≤ 0 := by
        have h1 : 0 ≤ ρ * Real.exp (ρ * α t) *
            ∫ x in Ioo 0 (l t), deriv (fun ξ ↦ y ξ t) x ^ 2 := by positivity
        linarith
      exact hderiv_le.trans hnonpos
  have hFT_le_F0 : F T ≤ F 0 := hF_anti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  have hF0 : F 0 = ‖y₀‖ ^ 2 := by
    dsimp [F, E, α]
    simp only [nondegenerateWeight_zero, mul_zero, Real.exp_zero, one_mul]
    exact (lp_norm_sq_eq_integral_sq y₀ hinit).symm
  have hmul := mul_le_mul_of_nonneg_left (hFT_le_F0.trans_eq hF0)
    (Real.exp_pos (-ρ * α T)).le
  have hcancel : Real.exp (-ρ * α T) * F T = E T := by
    dsimp [F]
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -ρ * α T + ρ * α T = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  linarith

/-! ### Section 2.2: Explicit Weight Evaluation (`\eqref{3.4}`) and Decay Upper Bounds -/

/-- Time-shift invariance of the power-law boundary `movingBoundary L₀ k γ`:
`l(t₁ + s) = L₁ (1 + k₁ s)^γ` with `L₁ = L₀ (1 + k t₁)^γ` and `k₁ = k / (1 + k t₁)`. -/
private theorem movingBoundary_shift {L₀ k γ t₁ s : ℝ} (hk : 0 < k) (ht₁ : 0 ≤ t₁) (hs : 0 ≤ s) :
    movingBoundary L₀ k γ (t₁ + s) =
      movingBoundary (L₀ * (1 + k * t₁) ^ γ) (k / (1 + k * t₁)) γ s := by
  have hb₁ : 0 < 1 + k * t₁ := by nlinarith
  have hb₂ : 0 < 1 + k / (1 + k * t₁) * s := by positivity
  rw [movingBoundary_def, movingBoundary_def, mul_assoc, ← mul_rpow hb₁.le hb₂.le]
  congr 2
  field_simp [hb₁.ne']
  ring

/-- **Equation `\eqref{3.4}` (case `γ ≠ 1 / 2`)**: explicit formula for
`α(t) = ∫_0^t l(τ)^{-2} dτ` when `l(τ) = L₀ (1 + k τ)^γ` and `γ ≠ 1 / 2`. -/
theorem movingBoundary_inv_sq_integral_of_ne_half {L₀ k γ t : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : γ ≠ 1 / 2) (ht : 0 ≤ t) :
    nondegenerateWeight (movingBoundary L₀ k γ) t =
      (L₀ ^ 2 * (1 - 2 * γ) * k)⁻¹ * ((1 + k * t) ^ (1 - 2 * γ) - 1) := by
  have h12γ : 1 - 2 * γ ≠ 0 := by intro h; apply hγ; linarith
  set F : ℝ → ℝ := fun τ ↦ (L₀ ^ 2 * (1 - 2 * γ) * k)⁻¹ * ((1 + k * τ) ^ (1 - 2 * γ) - 1)
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt F ((movingBoundary L₀ k γ τ)⁻¹ ^ 2) τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hbase_pos : 0 < 1 + k * τ := by nlinarith [hτ.1]
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k τ := by
      simpa using ((hasDerivAt_id τ).const_mul k).const_add 1
    have hrpow := (HasDerivAt.rpow_const hbase (p := 1 - 2 * γ) (Or.inl hbase_pos.ne')).sub_const 1
    have hF := hrpow.const_mul (L₀ ^ 2 * (1 - 2 * γ) * k)⁻¹
    refine hF.congr_deriv ?_
    have hpow2 : ((1 + k * τ) ^ γ) ^ 2 = (1 + k * τ) ^ (2 * γ) := by
      rw [← rpow_natCast ((1 + k * τ) ^ γ) 2, ← rpow_mul hbase_pos.le]
      congr 1; ring
    have hexp : (1 + k * τ) ^ (1 - 2 * γ - 1) = ((1 + k * τ) ^ (2 * γ))⁻¹ := by
      have h1 : 1 - 2 * γ - 1 = -(2 * γ) := by ring
      rw [h1, rpow_neg hbase_pos.le]
    have hsq : (movingBoundary L₀ k γ τ)⁻¹ ^ 2 = (L₀ ^ 2 * (1 + k * τ) ^ (2 * γ))⁻¹ := by
      rw [movingBoundary_def, sq, ← mul_inv, ← sq, mul_pow, hpow2]
    rw [hsq, hexp]
    field_simp [hL₀.ne', h12γ, hk.ne']
  have hint : IntervalIntegrable (fun τ ↦ (movingBoundary L₀ k γ τ)⁻¹ ^ 2) volume 0 t := by
    refine (continuousOn_inv_sq_of_pos ?_ ?_).intervalIntegrable_of_Icc ht
    · intro τ hτ
      exact (differentiableAt_movingBoundary hk hτ.1).continuousAt.continuousWithinAt
    · intro τ hτ
      exact movingBoundary_pos hL₀ hk hτ.1
  rw [nondegenerateWeight_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- **Equation `\eqref{3.4}` (case `γ = 1 / 2`)**: explicit formula for
`α(t) = ∫_0^t l(τ)^{-2} dτ` when `l(τ) = L₀ (1 + k τ)^{1/2}`. -/
theorem movingBoundary_inv_sq_integral_half {L₀ k t : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 ≤ t) :
    nondegenerateWeight (movingBoundary L₀ k (1 / 2)) t =
      (L₀ ^ 2 * k)⁻¹ * Real.log (1 + k * t) := by
  set F : ℝ → ℝ := fun τ ↦ (L₀ ^ 2 * k)⁻¹ * Real.log (1 + k * τ)
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt F ((movingBoundary L₀ k (1 / 2) τ)⁻¹ ^ 2) τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hbase_pos : 0 < 1 + k * τ := by nlinarith [hτ.1]
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k τ := by
      simpa using ((hasDerivAt_id τ).const_mul k).const_add 1
    have hF := (HasDerivAt.log hbase hbase_pos.ne').const_mul (L₀ ^ 2 * k)⁻¹
    refine hF.congr_deriv ?_
    have hpow2 : ((1 + k * τ) ^ (1 / 2 : ℝ)) ^ 2 = 1 + k * τ := by
      rw [← rpow_natCast ((1 + k * τ) ^ (1 / 2 : ℝ)) 2, ← rpow_mul hbase_pos.le]
      norm_num
    have hsq : (movingBoundary L₀ k (1 / 2) τ)⁻¹ ^ 2 = (L₀ ^ 2 * (1 + k * τ))⁻¹ := by
      rw [movingBoundary_def, sq, ← mul_inv, ← sq, mul_pow, hpow2]
    rw [hsq]
    field_simp [hL₀.ne', hk.ne']
  have hint : IntervalIntegrable (fun τ ↦ (movingBoundary L₀ k (1 / 2) τ)⁻¹ ^ 2) volume 0 t := by
    refine (continuousOn_inv_sq_of_pos ?_ ?_).intervalIntegrable_of_Icc ht
    · intro τ hτ
      exact (differentiableAt_movingBoundary hk hτ.1).continuousAt.continuousWithinAt
    · intro τ hτ
      exact movingBoundary_pos hL₀ hk hτ.1
  rw [nondegenerateWeight_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- **Equation `\eqref{3.4}`**: combined closed-form evaluation of
`∫_0^t (movingBoundary L₀ k γ τ)^{-2} dτ` for all `γ ∈ ℝ`. -/
theorem movingBoundary_inv_sq_integral {L₀ k γ t : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 ≤ t) :
    nondegenerateWeight (movingBoundary L₀ k γ) t =
      if γ = 1 / 2 then (L₀ ^ 2 * k)⁻¹ * Real.log (1 + k * t)
      else (L₀ ^ 2 * (1 - 2 * γ) * k)⁻¹ * ((1 + k * t) ^ (1 - 2 * γ) - 1) := by
  split_ifs with hγ
  · subst hγ
    exact movingBoundary_inv_sq_integral_half hL₀ hk ht
  · exact movingBoundary_inv_sq_integral_of_ne_half hL₀ hk hγ ht

/-- Shifting a global system solution `IsSystemSolution 0 L₀ k γ` to `[t₁, T]` produces a
classical nondegenerate parabolic solution `IsNoncylindricalParabolicSol` on `[0, T - t₁]`. -/
private lemma shift_systemSolution_to_noncylindrical {L₀ k γ t₁ T : ℝ}
    (hk : 0 < k) (ht₁ : 0 < t₁) (ht₁T : t₁ < T)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution 0 L₀ k γ y₀ y) :
    IsNoncylindricalParabolicSol
      (movingBoundary (L₀ * (1 + k * t₁) ^ γ) (k / (1 + k * t₁)) γ)
      (fun _ _ ↦ 1) (T - t₁) (fun x s ↦ y x (t₁ + s)) := by
  obtain ⟨hcont_sys, _, hpde_sys, hen_sys, _, _⟩ := hsol
  set l := movingBoundary L₀ k γ
  set l₁ := movingBoundary (L₀ * (1 + k * t₁) ^ γ) (k / (1 + k * t₁)) γ
  set S := T - t₁
  have hl_shift : ∀ s ≥ 0, l (t₁ + s) = l₁ s := fun s hs ↦ movingBoundary_shift hk ht₁.le hs
  set y₁ : ℝ → ℝ → ℝ := fun x s ↦ y x (t₁ + s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, t₁ + p.2))
        (closedNonCylindricalDomain l₁ S) :=
      continuous_fst.continuousOn.prodMk (continuous_const.add continuous_snd).continuousOn
    refine (hcont_sys t₁ T ht₁ ht₁T.le).comp hmap fun p hp ↦ ?_
    have hlp : l₁ p.2 = l (t₁ + p.2) := (hl_shift p.2 hp.1.1).symm
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hlp ▸ hp.2⟩
  · intro p hp
    have hp' : (p.1, t₁ + p.2) ∈ nonCylindricalRegion l := by
      have hlp : l₁ p.2 = l (t₁ + p.2) := (hl_shift p.2 hp.1.1.le).symm
      exact ⟨by linarith [hp.1.1], hlp ▸ hp.2⟩
    obtain ⟨hc2, htd, _, heq⟩ := hpde_sys (p.1, t₁ + p.2) hp'
    have hshift : HasDerivAt (fun s : ℝ ↦ t₁ + s) 1 p.2 := by
      simpa using (hasDerivAt_id p.2).const_add t₁
    have htd' : HasDerivAt (fun s ↦ y p.1 (t₁ + s))
        (deriv (fun t ↦ y p.1 t) (t₁ + p.2)) p.2 :=
      (HasDerivAt.comp p.2 htd.hasDerivAt hshift).congr_deriv (mul_one _)
    have hax : DifferentiableAt ℝ (fun x ↦ (1 : ℝ) * deriv (fun ξ ↦ y ξ (t₁ + p.2)) x) p.1 :=
      ((hc2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).const_mul 1
    refine ⟨hc2, htd'.differentiableAt, hax, ?_⟩
    rw [htd'.deriv]
    simpa using heq
  · intro s hs
    have hs_pos : 0 < t₁ + s := by linarith [hs.1]
    obtain ⟨hint2, _, _⟩ := hen_sys (t₁ + s) hs_pos
    have hlp : l₁ s = l (t₁ + s) := (hl_shift s hs.1.le).symm
    have hint2' : IntegrableOn (fun x ↦ deriv (fun ξ ↦ y₁ ξ s) x ^ 2) (Ioo 0 (l₁ s)) := by
      rw [hlp]
      simpa [y₁] using hint2
    refine ⟨?_, hint2'⟩
    have hdom : IntegrableOn (fun x ↦ (1 + deriv (fun ξ ↦ y₁ ξ s) x ^ 2) / 2) (Ioo 0 (l₁ s)) :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hint2').div_const 2
    refine hdom.mono' (aestronglyMeasurable_deriv _ _) (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|deriv (fun ξ ↦ y₁ ξ s) x| - 1),
      sq_abs (deriv (fun ξ ↦ y₁ ξ s) x)]
  · intro s hs
    have hs_pos : 0 < t₁ + s := by linarith [hs.1]
    obtain ⟨_, hdE, hderivE⟩ := hen_sys (t₁ + s) hs_pos
    have hshift : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₁
    have heq_fn : (fun r ↦ ∫ x in Ioo 0 (l₁ r), y₁ x r ^ 2) =ᶠ[𝓝 s]
        fun r ↦ ∫ x in Ioo 0 (l (t₁ + r)), y x (t₁ + r) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      rw [hl_shift r hr.le]
    have hdE' : HasDerivAt (fun r ↦ ∫ x in Ioo 0 (l (t₁ + r)), y x (t₁ + r) ^ 2)
        (deriv (fun t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2) (t₁ + s)) s :=
      (HasDerivAt.comp s hdE.hasDerivAt hshift).congr_deriv (mul_one _)
    have hdE'' : HasDerivAt (fun r ↦ ∫ x in Ioo 0 (l₁ r), y₁ x r ^ 2)
        (deriv (fun t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2) (t₁ + s)) s :=
      hdE'.congr_of_eventuallyEq heq_fn
    refine ⟨hdE''.differentiableAt, ?_⟩
    rw [hdE''.deriv, hderivE, hl_shift s hs.1.le]
    simp [y₁]

/-- Applying `nondegenerate_linfty_estimate` to a global system solution `IsSystemSolution 0 L₀ k γ`
on `[t₁, T]` (`0 < t₁ < T`), bypassing initial regularity at `t = 0`. -/
private theorem spatialSupNorm_le_of_systemSolution_shift {L₀ k γ t₁ T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (ht₁T : t₁ < T)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution 0 L₀ k γ y₀ y) :
    let L₁ := L₀ * (1 + k * t₁) ^ γ
    let k₁ := k / (1 + k * t₁)
    spatialSupNorm (movingBoundary L₀ k γ) y T ≤
      ‖y₀‖ * (∫ s in (0 : ℝ)..(T - t₁),
        1 * Real.exp (1 * nondegenerateWeight (movingBoundary L₁ k₁ γ) s) /
          movingBoundary L₁ k₁ γ s) ^ (-(1 / 2 : ℝ)) := by
  intro L₁ k₁
  have ⟨_, hlat_sys, _, _, hl2_sys, _⟩ := hsol
  set l := movingBoundary L₀ k γ
  set l₁ := movingBoundary L₁ k₁ γ
  set S := T - t₁
  have hS : 0 < S := sub_pos.mpr ht₁T
  have hL₁ : 0 < L₁ := mul_pos hL₀ (rpow_pos_of_pos (by nlinarith) γ)
  have hk₁ : 0 < k₁ := div_pos hk (by nlinarith)
  have hl_shift : ∀ s ≥ 0, l (t₁ + s) = l₁ s := fun s hs ↦ movingBoundary_shift hk ht₁.le hs
  set y₁ : ℝ → ℝ → ℝ := fun x s ↦ y x (t₁ + s)
  have hy₁_sol := shift_systemSolution_to_noncylindrical hk ht₁ ht₁T hsol
  have hcont_init : ContinuousOn (fun x ↦ y₁ x 0) (Icc 0 (l₁ 0)) :=
    hy₁_sol.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨⟨le_rfl, hS.le⟩, hx⟩
  have hmem_init : MemLp (fun x ↦ y₁ x 0) 2 (volume.restrict (Ioo 0 (l₁ 0))) := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 (l₁ 0))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image hcont_init.norm
    refine MemLp.of_bound
      ((hcont_init.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C₀ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC₀ (mem_image_of_mem _ (Ioo_subset_Icc_self hx))
  set y_init : Lp ℝ 2 (volume.restrict (Ioo 0 (l₁ 0))) := hmem_init.toLp (fun x ↦ y₁ x 0)
  have hy_init_ae : (y_init : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (l₁ 0))] fun x ↦ y₁ x 0 :=
    MemLp.coeFn_toLp hmem_init
  have hnorm_init : ‖y_init‖ ≤ ‖y₀‖ := by
    have hsq1 : ‖y_init‖ ^ 2 = ∫ x in Ioo 0 (l₁ 0), y₁ x 0 ^ 2 :=
      lp_norm_sq_eq_integral_sq y_init hy_init_ae
    have hsq2 : ∫ x in Ioo 0 (l₁ 0), y₁ x 0 ^ 2 ≤ ‖y₀‖ ^ 2 := by
      have hl10 : l₁ 0 = l t₁ := by simpa using (hl_shift 0 le_rfl).symm
      rw [hl10]
      simpa [y₁] using hl2_sys t₁ ht₁
    nlinarith [norm_nonneg y_init, norm_nonneg y₀]
  have hest := nondegenerate_linfty_estimate hS zero_lt_one
    (fun s hs ↦ (differentiableAt_movingBoundary hk₁ hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ movingBoundary_pos hL₁ hk₁ hs.1)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ continuousOn_const)
    hy₁_sol
    (fun s hs ↦ by
      have hs_pos : 0 < t₁ + s := by linarith [hs.1]
      have hl_eq : movingBoundary L₁ k₁ γ s = l (t₁ + s) := (hl_shift s hs.1).symm
      rw [hl_eq]
      exact hlat_sys (t₁ + s) hs_pos)
    y_init hy_init_ae
  have hsup_eq : spatialSupNorm l y T = spatialSupNorm l₁ y₁ S := by
    have hST : t₁ + S = T := add_sub_cancel t₁ T
    have hlST : l T = l₁ S := by rw [← hST]; exact hl_shift S hS.le
    change (⨆ x : Ioo 0 (l T), |y x.1 T|) = ⨆ x : Ioo 0 (l₁ S), |y x.1 (t₁ + S)|
    rw [hST, hlST]
  rw [hsup_eq]
  set R := (∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s) ^ (-(1 / 2 : ℝ))
  have hR_nonneg : 0 ≤ R := by
    refine rpow_nonneg (intervalIntegral.integral_nonneg hS.le fun s hs ↦ ?_) _
    exact div_nonneg (mul_nonneg zero_le_one (Real.exp_pos _).le)
      (movingBoundary_pos hL₁ hk₁ hs.1).le
  exact hest.trans (mul_le_mul_of_nonneg_right hnorm_init hR_nonneg)

/-- Elementary Bernoulli lower bound: `(1 + x)^r ≥ 1 + r * x` for `r ≥ 1` and `x ≥ 0`. -/
private theorem one_add_mul_le_rpow_of_one_le {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    1 + r * x ≤ (1 + x) ^ r := by
  set f : ℝ → ℝ := fun s ↦ 1 + r * s - (1 + s) ^ r
  have hf_cont : ContinuousOn f (Icc 0 x) := by
    refine (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.sub ?_
    intro s hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    exact (DifferentiableAt.rpow_const (differentiableAt_id.const_add 1)
      (Or.inl hpos.ne')).continuousAt.continuousWithinAt
  have hf_anti : AntitoneOn f (Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) hf_cont ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have hpos : 0 < 1 + s := by linarith [hs.1]
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + r * u) r s := by
        simpa using ((hasDerivAt_id s).const_mul r).const_add 1
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) (r * (1 + s) ^ (r - 1)) s := by
        simpa using HasDerivAt.rpow_const ((hasDerivAt_id s).const_add 1) (p := r)
          (Or.inl hpos.ne')
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hpos : 0 < 1 + s := by linarith [hs.1]
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + r * u) r s := by
        simpa using ((hasDerivAt_id s).const_mul r).const_add 1
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) (r * (1 + s) ^ (r - 1)) s := by
        simpa using HasDerivAt.rpow_const ((hasDerivAt_id s).const_add 1) (p := r)
          (Or.inl hpos.ne')
      have hsub_deriv : HasDerivAt f (r - r * (1 + s) ^ (r - 1)) s := hd1.sub hd2
      rw [hsub_deriv.deriv]
      have hpow_ge : 1 ≤ (1 + s) ^ (r - 1) := one_le_rpow (by linarith [hs.1]) (by linarith)
      nlinarith
  have hfx_le_f0 : f x ≤ f 0 := hf_anti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, mul_zero, add_zero, one_rpow, sub_self] at hfx_le_f0
  linarith

/-- Lower bound on the weight integral `∫_0^S e^{α(s)} / l₁(s) ds` when `γ ≤ 0`. -/
private lemma exponential_weight_integral_lower {L₁ k₁ γ S : ℝ}
    (hL₁ : 0 < L₁) (hk₁ : 0 < k₁) (hγ : γ ≤ 0) (hS_pos : 0 < S) :
    (L₁ * (L₁ ^ 2)⁻¹)⁻¹ * (Real.exp ((L₁ ^ 2)⁻¹ * S) - 1) ≤
      ∫ s in (0 : ℝ)..S,
        1 * Real.exp (1 * nondegenerateWeight (movingBoundary L₁ k₁ γ) s) /
          movingBoundary L₁ k₁ γ s := by
  set c := (L₁ ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hL₁)
  have h12γ_pos : 0 < 1 - 2 * γ := by linarith
  have h12γ : 1 - 2 * γ ≠ 0 := h12γ_pos.ne'
  have hweight_low : ∀ s ≥ 0, c * s ≤ nondegenerateWeight (movingBoundary L₁ k₁ γ) s := by
    intro s hs
    rw [movingBoundary_inv_sq_integral_of_ne_half hL₁ hk₁ (by linarith) hs]
    have hbern := one_add_mul_le_rpow_of_one_le (r := 1 - 2 * γ) (x := k₁ * s)
      (by linarith) (mul_nonneg hk₁.le hs)
    have hden_pos : 0 < L₁ ^ 2 * (1 - 2 * γ) * k₁ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (show (1 - 2 * γ) * (k₁ * s) ≤
      (1 + k₁ * s) ^ (1 - 2 * γ) - 1 by linarith) (inv_nonneg.mpr hden_pos.le)
    have hid : (L₁ ^ 2 * (1 - 2 * γ) * k₁)⁻¹ * ((1 - 2 * γ) * (k₁ * s)) = c * s := by
      dsimp [c]
      field_simp [hL₁.ne', h12γ, hk₁.ne']
    linarith
  set l₁ := movingBoundary L₁ k₁ γ
  have hmono : ∫ s in (0 : ℝ)..S, L₁⁻¹ * Real.exp (c * s) ≤
      ∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s := by
    refine intervalIntegral.integral_mono_on hS_pos.le ?_ ?_ fun s hs ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        L₁⁻¹).intervalIntegrable 0 S
    · have hl₁_cont : ContinuousOn l₁ (Icc 0 S) :=
        fun r hr ↦ (differentiableAt_movingBoundary hk₁ hr.1).continuousAt.continuousWithinAt
      have hl₁_pos : ∀ r ∈ Icc 0 S, 0 < l₁ r := fun r hr ↦ movingBoundary_pos hL₁ hk₁ hr.1
      have hnum_cont : ContinuousOn (fun s ↦ 1 * Real.exp (1 * nondegenerateWeight l₁ s))
          (Icc 0 S) :=
        continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((continuousOn_nondegenerateWeight hS_pos hl₁_cont hl₁_pos).const_mul 1))
      exact (hnum_cont.div hl₁_cont fun r hr ↦ (hl₁_pos r hr).ne').intervalIntegrable_of_Icc
        hS_pos.le
    · have hl₁_le : l₁ s ≤ L₁ := movingBoundary_le_initial hL₁ hk₁ hγ hs.1
      have hl₁_pos : 0 < l₁ s := movingBoundary_pos hL₁ hk₁ hs.1
      have hexp_le : Real.exp (c * s) ≤ Real.exp (1 * nondegenerateWeight l₁ s) := by
        rw [one_mul]; exact Real.exp_le_exp.mpr (hweight_low s hs.1)
      exact calc L₁⁻¹ * Real.exp (c * s) = Real.exp (c * s) / L₁ := (by rw [div_eq_inv_mul])
        _ ≤ Real.exp (1 * nondegenerateWeight l₁ s) / L₁ :=
            div_le_div_of_nonneg_right hexp_le hL₁.le
        _ ≤ 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s := by
            rw [one_mul, one_mul]
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le hl₁_pos hl₁_le
  have heval : ∫ s in (0 : ℝ)..S, L₁⁻¹ * Real.exp (c * s) =
      (L₁ * c)⁻¹ * (Real.exp (c * S) - 1) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) S,
        HasDerivAt (fun r ↦ (L₁ * c)⁻¹ * Real.exp (c * r)) (L₁⁻¹ * Real.exp (c * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun r ↦ (L₁ * c)⁻¹ * Real.exp (c * r))
          ((L₁ * c)⁻¹ * (Real.exp (c * s) * c)) s := by
        simpa using (HasDerivAt.exp ((hasDerivAt_id s).const_mul c)).const_mul (L₁ * c)⁻¹
      refine h1.congr_deriv ?_
      field_simp [hL₁.ne', hc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        L₁⁻¹).intervalIntegrable 0 S)]
    simp only [mul_zero, Real.exp_zero]
    ring
  linarith

/-- **Theorem 1.1 (i)**: for `0 < L₀`, `0 < k`, and `γ ≤ 0`, system `\eqref{e1}`
in the nondegenerate case `α = 0` is exponentially stable in the `L∞` sense. -/
theorem nondegenerate_exponential_stable {L₀ k γ : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : γ ≤ 0) :
    IsExponentiallyStable 0 L₀ k γ := by
  set L₁ := L₀ * (1 + k) ^ γ
  set k₁ := k / (1 + k)
  have hL₁ : 0 < L₁ := mul_pos hL₀ (rpow_pos_of_pos (by linarith) γ)
  have hk₁ : 0 < k₁ := div_pos hk (by linarith)
  set c := (L₁ ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hL₁)
  set S₀ := Real.log 2 / c + 1
  have hS₀ : 1 ≤ S₀ := by
    have : 0 < Real.log 2 / c := div_pos (Real.log_pos one_lt_two) hc
    linarith
  refine ⟨Real.sqrt (2 * L₁ * c), Real.sqrt_pos.mpr (by positivity), c / 4, by positivity,
    1 + S₀, by linarith, 1, le_rfl, ?_⟩
  intro y₀ y hsol T hT
  set S := T - 1
  have hS_ge : S₀ ≤ S := by dsimp [S]; linarith
  have hS_pos : 0 < S := by linarith
  have hint_low := exponential_weight_integral_lower hL₁ hk₁ hγ hS_pos
  have hexp_half : (1 / 2 : ℝ) * Real.exp (c * S) ≤ Real.exp (c * S) - 1 := by
    have hlog2 : Real.log 2 ≤ c * S := by
      have : Real.log 2 / c ≤ S := by linarith
      exact (div_le_iff₀' hc).mp this
    have h2_le : (2 : ℝ) ≤ Real.exp (c * S) := by
      exact calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (c * S) := Real.exp_le_exp.mpr hlog2
    linarith
  have hexp_T : Real.exp ((c / 2) * T) ≤ Real.exp (c * S) := by
    apply Real.exp_le_exp.mpr
    have hT_le : T ≤ 2 * S := by dsimp [S]; linarith
    have h1 : (c / 2) * T ≤ (c / 2) * (2 * S) := mul_le_mul_of_nonneg_left hT_le (by positivity)
    linarith [show (c / 2) * (2 * S) = c * S by ring]
  set l₁ := movingBoundary L₁ k₁ γ
  set I := ∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s
  have hI_low : (2 * L₁ * c)⁻¹ * Real.exp ((c / 2) * T) ≤ I := by
    exact calc (2 * L₁ * c)⁻¹ * Real.exp ((c / 2) * T)
        ≤ (2 * L₁ * c)⁻¹ * Real.exp (c * S) :=
          mul_le_mul_of_nonneg_left hexp_T (by positivity)
      _ = (L₁ * c)⁻¹ * ((1 / 2 : ℝ) * Real.exp (c * S)) := (by ring)
      _ ≤ (L₁ * c)⁻¹ * (Real.exp (c * S) - 1) :=
          mul_le_mul_of_nonneg_left hexp_half (by positivity)
      _ ≤ I := hint_low
  have hI_low_pos : 0 < (2 * L₁ * c)⁻¹ * Real.exp ((c / 2) * T) := by positivity
  have hrpow_le : I ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt (2 * L₁ * c) * Real.exp (-(c / 4) * T ^ (1 : ℝ)) := by
    have h1 : I ^ (-(1 / 2 : ℝ)) ≤ ((2 * L₁ * c)⁻¹ * Real.exp ((c / 2) * T)) ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos hI_low_pos hI_low (by norm_num)
    have h2 : ((2 * L₁ * c)⁻¹ * Real.exp ((c / 2) * T)) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt (2 * L₁ * c) * Real.exp (-(c / 4) * T ^ (1 : ℝ)) := by
      rw [mul_rpow (by positivity) (Real.exp_pos _).le, inv_rpow (by positivity),
        rpow_neg (by positivity), inv_inv, ← Real.sqrt_eq_rpow,
        ← Real.exp_mul, rpow_one]
      congr 2
      ring
    linarith
  have h1T : 1 < T := by linarith
  have hmain := spatialSupNorm_le_of_systemSolution_shift (T := T) hL₀ hk zero_lt_one h1T hsol
  dsimp only at hmain
  have hL₁_eq : L₀ * (1 + k * 1) ^ γ = L₁ := by dsimp [L₁]; ring_nf
  have hk₁_eq : k / (1 + k * 1) = k₁ := by dsimp [k₁]; ring_nf
  rw [hL₁_eq, hk₁_eq] at hmain
  exact calc spatialSupNorm (movingBoundary L₀ k γ) y T
      ≤ ‖y₀‖ * I ^ (-(1 / 2 : ℝ)) := hmain
    _ ≤ ‖y₀‖ * (Real.sqrt (2 * L₁ * c) * Real.exp (-(c / 4) * T ^ (1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
    _ = Real.sqrt (2 * L₁ * c) * ‖y₀‖ * Real.exp (-(c / 4) * T ^ (1 : ℝ)) := (by ring)

/-- Lower bound `L₁ * (e^{α(S)} - 1) ≤ ∫_0^S e^{α(s)} / l₁(s) ds` when `0 ≤ γ`. -/
private lemma subexponential_weight_integral_lower {L₁ k₁ γ S : ℝ}
    (hL₁ : 0 < L₁) (hk₁ : 0 < k₁) (hγ0 : 0 ≤ γ) (hS_pos : 0 < S) :
    L₁ * (Real.exp (nondegenerateWeight (movingBoundary L₁ k₁ γ) S) - 1) ≤
      ∫ s in (0 : ℝ)..S,
        1 * Real.exp (1 * nondegenerateWeight (movingBoundary L₁ k₁ γ) s) /
          movingBoundary L₁ k₁ γ s := by
  set l₁ := movingBoundary L₁ k₁ γ
  have hl₁_cont : ContinuousOn l₁ (Icc 0 S) :=
    fun r hr ↦ (differentiableAt_movingBoundary hk₁ hr.1).continuousAt.continuousWithinAt
  have hl₁_pos : ∀ r ∈ Icc 0 S, 0 < l₁ r := fun r hr ↦ movingBoundary_pos hL₁ hk₁ hr.1
  have hmono : ∫ s in (0 : ℝ)..S, L₁ * (Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ ^ 2) ≤
      ∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s := by
    refine intervalIntegral.integral_mono_on hS_pos.le ?_ ?_ fun s hs ↦ ?_
    · exact ((Real.continuous_exp.comp_continuousOn
        (continuousOn_nondegenerateWeight hS_pos hl₁_cont hl₁_pos)).mul
        (continuousOn_inv_sq_of_pos hl₁_cont hl₁_pos)).const_mul L₁
        |>.intervalIntegrable_of_Icc hS_pos.le
    · have hnum_cont : ContinuousOn (fun s ↦ 1 * Real.exp (1 * nondegenerateWeight l₁ s))
          (Icc 0 S) :=
        continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((continuousOn_nondegenerateWeight hS_pos hl₁_cont hl₁_pos).const_mul 1))
      exact (hnum_cont.div hl₁_cont fun r hr ↦ (hl₁_pos r hr).ne').intervalIntegrable_of_Icc
        hS_pos.le
    · have hL₁_le : L₁ ≤ l₁ s := initial_le_movingBoundary hL₁ hk₁ hγ0 hs.1
      have hs_pos : 0 < l₁ s := hl₁_pos s hs
      rw [one_mul, one_mul, div_eq_mul_inv, sq, ← mul_assoc]
      have hmul : L₁ * Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ ≤
          l₁ s * Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ := by gcongr
      have hcancel : l₁ s * Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ =
          Real.exp (nondegenerateWeight l₁ s) := by field_simp [hs_pos.ne']
      calc L₁ * Real.exp (nondegenerateWeight l₁ s) * ((l₁ s)⁻¹ * (l₁ s)⁻¹)
          = (L₁ * Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹) * (l₁ s)⁻¹ := by ring
        _ ≤ Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ :=
            mul_le_mul_of_nonneg_right (hmul.trans_eq hcancel) (inv_nonneg.mpr hs_pos.le)
  have heval : ∫ s in (0 : ℝ)..S, L₁ * (Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ ^ 2) =
      L₁ * (Real.exp (nondegenerateWeight l₁ S) - 1) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) S,
        HasDerivAt (fun r ↦ L₁ * Real.exp (nondegenerateWeight l₁ r))
          (L₁ * (Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ ^ 2)) s := by
      intro s hs
      rw [uIcc_of_le hS_pos.le] at hs
      have hcont_at : ContinuousAt (fun τ ↦ (l₁ τ)⁻¹ ^ 2) s :=
        ((differentiableAt_movingBoundary hk₁ hs.1).continuousAt.inv₀
          (movingBoundary_pos hL₁ hk₁ hs.1).ne').pow 2
      have hint_s : IntervalIntegrable (fun τ ↦ (l₁ τ)⁻¹ ^ 2) volume 0 s :=
        ((continuousOn_inv_sq_of_pos hl₁_cont hl₁_pos).mono
          (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hmeas_s : StronglyMeasurableAtFilter (fun τ ↦ (l₁ τ)⁻¹ ^ 2) (𝓝 s) volume :=
        ContinuousAt.stronglyMeasurableAtFilter (isOpen_Ioi : IsOpen (Ioi (-k₁⁻¹)))
          (fun τ hτ ↦ by
            have hτ0 : 0 < 1 + k₁ * τ := by
              have h1 : -k₁⁻¹ < τ := hτ
              have h2 : -1 < k₁ * τ := by
                have := mul_lt_mul_of_pos_left h1 hk₁
                rwa [mul_neg, mul_inv_cancel₀ hk₁.ne'] at this
              linarith
            have hd_τ : DifferentiableAt ℝ l₁ τ := by
              have hb : HasDerivAt (fun r : ℝ ↦ 1 + k₁ * r) k₁ τ := by
                simpa using ((hasDerivAt_id τ).const_mul k₁).const_add 1
              exact ((HasDerivAt.rpow_const hb (p := γ)
                (Or.inl hτ0.ne')).const_mul L₁).differentiableAt
            have hl_pos_τ : 0 < l₁ τ := mul_pos hL₁ (rpow_pos_of_pos hτ0 γ)
            exact (hd_τ.continuousAt.inv₀ hl_pos_τ.ne').pow 2)
          s (by
            have hneg : -k₁⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hk₁)
            exact hneg.trans_le hs.1)
      have hd_α : HasDerivAt (nondegenerateWeight l₁) ((l₁ s)⁻¹ ^ 2) s :=
        intervalIntegral.integral_hasDerivAt_right hint_s hmeas_s hcont_at
      exact (HasDerivAt.exp hd_α).const_mul L₁
    have hint_f : IntervalIntegrable
        (fun s ↦ L₁ * (Real.exp (nondegenerateWeight l₁ s) * (l₁ s)⁻¹ ^ 2)) volume 0 S :=
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_nondegenerateWeight hS_pos hl₁_cont hl₁_pos)).mul
        (continuousOn_inv_sq_of_pos hl₁_cont hl₁_pos)).const_mul L₁
        |>.intervalIntegrable_of_Icc hS_pos.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_f]
    simp only [nondegenerateWeight_zero, Real.exp_zero]
    ring
  linarith

/-- Subexponential lower bound on `nondegenerateWeight (movingBoundary L₁ k₁ γ) S` for
`0 < γ < 1 / 2` and large `T = S + 1`. -/
private lemma subexponential_weight_lower {L₁ k₁ γ T : ℝ}
    (hL₁ : 0 < L₁) (hk₁ : 0 < k₁) (hγhalf : γ < 1 / 2)
    (hT2 : 2 ≤ T) (hTS₁ : 1 + (2 / k₁ ^ (1 - 2 * γ)) ^ (1 - 2 * γ)⁻¹ ≤ T) :
    (((L₁ ^ 2 * (1 - 2 * γ) * k₁)⁻¹ * k₁ ^ (1 - 2 * γ)) / 2) * (1 / 2 : ℝ) ^ (1 - 2 * γ) *
      T ^ (1 - 2 * γ) ≤
      nondegenerateWeight (movingBoundary L₁ k₁ γ) (T - 1) := by
  set σ := 1 - 2 * γ
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hS₁_pos : 0 < (2 / k₁ ^ σ) ^ σ⁻¹ := rpow_pos_of_pos (by positivity) _
  set S := T - 1
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have hS₁_le : (2 / k₁ ^ σ) ^ σ⁻¹ ≤ S := by dsimp [S]; linarith
  have hS_ge_halfT : T / 2 ≤ S := by dsimp [S]; linarith
  have hγ_ne : γ ≠ 1 / 2 := by dsimp [σ] at hσ_pos; linarith
  rw [movingBoundary_inv_sq_integral_of_ne_half hL₁ hk₁ hγ_ne hS_pos.le]
  have hpow1 : k₁ ^ σ * S ^ σ ≤ (1 + k₁ * S) ^ σ := by
    rw [← mul_rpow hk₁.le hS_pos.le]
    exact rpow_le_rpow (by positivity) (by linarith) hσ_pos.le
  have h2_le : 2 ≤ k₁ ^ σ * S ^ σ := by
    have hr : (2 / k₁ ^ σ) ≤ S ^ σ := by
      exact calc 2 / k₁ ^ σ = ((2 / k₁ ^ σ) ^ σ⁻¹) ^ σ :=
            (by rw [← rpow_mul (by positivity), inv_mul_cancel₀ hσ_pos.ne', rpow_one])
        _ ≤ S ^ σ := rpow_le_rpow (by positivity) hS₁_le hσ_pos.le
    exact (div_le_iff₀' (rpow_pos_of_pos hk₁ σ)).mp hr
  have hsub_ge : (1 / 2 : ℝ) * (k₁ ^ σ * S ^ σ) ≤ (1 + k₁ * S) ^ σ - 1 := by linarith
  have hden_pos : 0 < L₁ ^ 2 * σ * k₁ := by positivity
  set c₁ := (L₁ ^ 2 * σ * k₁)⁻¹ * k₁ ^ σ
  have hw1 : (c₁ / 2) * S ^ σ ≤ (L₁ ^ 2 * σ * k₁)⁻¹ * ((1 + k₁ * S) ^ σ - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr hden_pos.le)
    have hid : (L₁ ^ 2 * σ * k₁)⁻¹ * ((1 / 2 : ℝ) * (k₁ ^ σ * S ^ σ)) = (c₁ / 2) * S ^ σ := by
      dsimp [c₁]; ring
    linarith
  have hST_pow : (1 / 2 : ℝ) ^ σ * T ^ σ ≤ S ^ σ := by
    rw [← mul_rpow (by norm_num) (by linarith)]
    exact rpow_le_rpow (by positivity) (by linarith) hσ_pos.le
  exact calc (c₁ / 2) * (1 / 2 : ℝ) ^ σ * T ^ σ
      = (c₁ / 2) * ((1 / 2 : ℝ) ^ σ * T ^ σ) := (by ring)
    _ ≤ (c₁ / 2) * S ^ σ := mul_le_mul_of_nonneg_left hST_pow (by positivity)
    _ ≤ (L₁ ^ 2 * σ * k₁)⁻¹ * ((1 + k₁ * S) ^ σ - 1) := hw1

/-- **Theorem 1.1 (ii)**: for `0 < L₀`, `0 < k`, and `0 < γ < 1 / 2`, system
`\eqref{e1}` in the nondegenerate case `α = 0` is subexponentially stable in the `L∞` sense
with exponent `σ = 1 - 2 γ ∈ (0, 1)`. -/
theorem nondegenerate_subexponential_stable {L₀ k γ : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    IsSubexponentiallyStable 0 L₀ k γ := by
  set σ := 1 - 2 * γ
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hσ_lt1 : σ < 1 := by dsimp [σ]; linarith
  set L₁ := L₀ * (1 + k) ^ γ
  set k₁ := k / (1 + k)
  have hL₁ : 0 < L₁ := mul_pos hL₀ (rpow_pos_of_pos (by linarith) γ)
  have hk₁ : 0 < k₁ := div_pos hk (by linarith)
  set c₁ := (L₁ ^ 2 * σ * k₁)⁻¹ * k₁ ^ σ
  have hc₁ : 0 < c₁ := by positivity
  set c₂ := (c₁ / 2) * (1 / 2 : ℝ) ^ σ
  have hc₂ : 0 < c₂ := by positivity
  set S₁ := (2 / k₁ ^ σ) ^ σ⁻¹
  set S₂ := (Real.log 2 / c₂) ^ σ⁻¹
  set t₀ := max 2 (max (1 + S₁) S₂)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  refine ⟨Real.sqrt (2 / L₁), Real.sqrt_pos.mpr (by positivity), c₂ / 2, by positivity,
    t₀, ht₀_pos, σ, ⟨hσ_pos, hσ_lt1⟩, ?_⟩
  intro y₀ y hsol T hT
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTS₁ : 1 + S₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTS₂ : S₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  set S := T - 1
  have hS_pos : 0 < S := by dsimp [S]; linarith
  set l₁ := movingBoundary L₁ k₁ γ
  have hint_low := subexponential_weight_integral_lower hL₁ hk₁ hγ0.le hS_pos
  have hweight_S : c₂ * T ^ σ ≤ nondegenerateWeight l₁ S :=
    subexponential_weight_lower hL₁ hk₁ hγhalf hT2 hTS₁
  have hexp_half : (1 / 2 : ℝ) * Real.exp (c₂ * T ^ σ) ≤
      Real.exp (nondegenerateWeight l₁ S) - 1 := by
    have hlog2 : Real.log 2 ≤ c₂ * T ^ σ := by
      have hr : Real.log 2 / c₂ ≤ T ^ σ := by
        exact calc Real.log 2 / c₂ = ((Real.log 2 / c₂) ^ σ⁻¹) ^ σ :=
              (by rw [← rpow_mul (by positivity), inv_mul_cancel₀ hσ_pos.ne', rpow_one])
          _ ≤ T ^ σ := rpow_le_rpow (by positivity) hTS₂ hσ_pos.le
      exact (div_le_iff₀' hc₂).mp hr
    have h2_le : (2 : ℝ) ≤ Real.exp (c₂ * T ^ σ) := by
      exact calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (c₂ * T ^ σ) := Real.exp_le_exp.mpr hlog2
    have hexp_mono : Real.exp (c₂ * T ^ σ) ≤ Real.exp (nondegenerateWeight l₁ S) :=
      Real.exp_le_exp.mpr hweight_S
    linarith
  set I := ∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s
  have hI_low : (L₁ / 2) * Real.exp (c₂ * T ^ σ) ≤ I := by
    exact calc (L₁ / 2) * Real.exp (c₂ * T ^ σ)
        = L₁ * ((1 / 2 : ℝ) * Real.exp (c₂ * T ^ σ)) := (by ring)
      _ ≤ L₁ * (Real.exp (nondegenerateWeight l₁ S) - 1) :=
          mul_le_mul_of_nonneg_left hexp_half hL₁.le
      _ ≤ I := hint_low
  have hI_low_pos : 0 < (L₁ / 2) * Real.exp (c₂ * T ^ σ) := by positivity
  have hrpow_le : I ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt (2 / L₁) * Real.exp (-(c₂ / 2) * T ^ σ) := by
    have h1 : I ^ (-(1 / 2 : ℝ)) ≤ ((L₁ / 2) * Real.exp (c₂ * T ^ σ)) ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos hI_low_pos hI_low (by norm_num)
    have h2 : ((L₁ / 2) * Real.exp (c₂ * T ^ σ)) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt (2 / L₁) * Real.exp (-(c₂ / 2) * T ^ σ) := by
      rw [mul_rpow (by positivity) (Real.exp_pos _).le, rpow_neg (by positivity),
        ← inv_rpow (by positivity), inv_div, ← Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 2
      ring
    linarith
  have h1T : 1 < T := by linarith
  have hmain := spatialSupNorm_le_of_systemSolution_shift (T := T) hL₀ hk zero_lt_one h1T hsol
  dsimp only at hmain
  have hL₁_eq : L₀ * (1 + k * 1) ^ γ = L₁ := by dsimp [L₁]; ring_nf
  have hk₁_eq : k / (1 + k * 1) = k₁ := by dsimp [k₁]; ring_nf
  rw [hL₁_eq, hk₁_eq] at hmain
  exact calc spatialSupNorm (movingBoundary L₀ k γ) y T
      ≤ ‖y₀‖ * I ^ (-(1 / 2 : ℝ)) := hmain
    _ ≤ ‖y₀‖ * (Real.sqrt (2 / L₁) * Real.exp (-(c₂ / 2) * T ^ σ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
    _ = Real.sqrt (2 / L₁) * ‖y₀‖ * Real.exp (-(c₂ / 2) * T ^ σ) := (by ring)

/-- Exact evaluation of `∫_0^S e^{α(s)} / l₁(s) ds` in the critical case `γ = 1 / 2`. -/
private lemma half_weight_integral_eval {L₁ k₁ S : ℝ}
    (hL₁ : 0 < L₁) (hk₁ : 0 < k₁) (hS_pos : 0 < S) :
    ∫ s in (0 : ℝ)..S,
      1 * Real.exp (1 * nondegenerateWeight (movingBoundary L₁ k₁ (1 / 2)) s) /
        movingBoundary L₁ k₁ (1 / 2) s =
      (L₁ * k₁ * ((L₁ ^ 2 * k₁)⁻¹ + 1 / 2))⁻¹ *
        ((1 + k₁ * S) ^ ((L₁ ^ 2 * k₁)⁻¹ + 1 / 2) - 1) := by
  set p := (L₁ ^ 2 * k₁)⁻¹
  set q := p + 1 / 2
  have hq : 0 < q := by dsimp [q, p]; positivity
  set l₁ := movingBoundary L₁ k₁ (1 / 2)
  have hcongr : ∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s =
      ∫ s in (0 : ℝ)..S, L₁⁻¹ * (1 + k₁ * s) ^ (p - 1 / 2) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hS_pos.le] at hs
    have hb_pos : 0 < 1 + k₁ * s := by nlinarith [hs.1]
    dsimp [l₁]
    rw [one_mul, one_mul, movingBoundary_inv_sq_integral_half hL₁ hk₁ hs.1,
      mul_comm p _, Real.exp_mul, Real.exp_log hb_pos,
      movingBoundary_def, div_eq_mul_inv, mul_inv,
      ← rpow_neg hb_pos.le, ← mul_assoc, mul_comm ((1 + k₁ * s) ^ p) L₁⁻¹,
      mul_assoc, ← rpow_add hb_pos]
    ring_nf
  rw [hcongr]
  have hd : ∀ s ∈ uIcc (0 : ℝ) S,
      HasDerivAt (fun r ↦ (L₁ * k₁ * q)⁻¹ * ((1 + k₁ * r) ^ q - 1))
        (L₁⁻¹ * (1 + k₁ * s) ^ (p - 1 / 2)) s := by
    intro s hs
    rw [uIcc_of_le hS_pos.le] at hs
    have hb_pos : 0 < 1 + k₁ * s := by nlinarith [hs.1]
    have hbase : HasDerivAt (fun r : ℝ ↦ 1 + k₁ * r) k₁ s := by
      simpa using ((hasDerivAt_id s).const_mul k₁).const_add 1
    have hrpow := ((HasDerivAt.rpow_const hbase (p := q) (Or.inl hb_pos.ne')).sub_const 1).const_mul
      (L₁ * k₁ * q)⁻¹
    refine hrpow.congr_deriv ?_
    have hq1 : q - 1 = p - 1 / 2 := by dsimp [q]; ring
    rw [hq1]
    field_simp [hL₁.ne', hk₁.ne', hq.ne']
  have hint : IntervalIntegrable (fun s ↦ L₁⁻¹ * (1 + k₁ * s) ^ (p - 1 / 2)) volume 0 S := by
    refine ContinuousOn.intervalIntegrable_of_Icc hS_pos.le fun s hs ↦ ?_
    have hb_pos : 0 < 1 + k₁ * s := by nlinarith [hs.1]
    exact (DifferentiableAt.rpow_const ((differentiableAt_id.const_mul k₁).const_add 1)
      (Or.inl hb_pos.ne')).continuousAt.continuousWithinAt.const_mul L₁⁻¹
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [mul_zero, add_zero, one_rpow, sub_self, mul_zero, sub_zero]

/-- **Theorem 1.1 (iii) Case 1 (`\eqref{4.3}`)**: for `0 < L₀`, `0 < k`, and
`γ = 1 / 2`, system `\eqref{e1}` in the nondegenerate case `α = 0` is polynomially stable in the
`L∞` sense. -/
theorem nondegenerate_polynomial_stable_at_half {L₀ k : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) :
    IsPolynomiallyStable 0 L₀ k (1 / 2) := by
  set L₁ := L₀ * (1 + k) ^ (1 / 2 : ℝ)
  set k₁ := k / (1 + k)
  have hL₁ : 0 < L₁ := mul_pos hL₀ (rpow_pos_of_pos (by linarith) _)
  have hk₁ : 0 < k₁ := div_pos hk (by linarith)
  set p := (L₁ ^ 2 * k₁)⁻¹
  have hp : 0 < p := by positivity
  set q := p + 1 / 2
  have hq : 0 < q := by dsimp [q]; linarith
  set C := Real.sqrt (2 * L₁ * k₁ * q * (1 + k) ^ q)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  set S₀ := (2 ^ q⁻¹ - 1) / k₁
  set t₀ := max 2 (1 + S₀)
  have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  set ψ : ℝ[X] := Polynomial.C 1 + Polynomial.C k * X
  have hψ_deg : 0 < ψ.natDegree := by
    have hdeg : ψ.natDegree = 1 := by
      dsimp [ψ]
      rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X k hk.ne']
    omega
  have hψ_pos : ∀ t ≥ t₀, 0 < ψ.eval t := by
    intro t ht
    have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
    simp only [ψ, eval_add, eval_C, eval_mul, eval_X]
    nlinarith
  refine ⟨C, hC, q / 2, by positivity, t₀, ht₀, ψ, hψ_deg, hψ_pos, ?_⟩
  intro y₀ y hsol T hT
  have hTS₀ : 1 + S₀ ≤ T := (le_max_right _ _).trans hT
  set S := T - 1
  have hS_pos : 0 < S := by
    have : 2 ≤ T := (le_max_left _ _).trans hT
    dsimp [S]; linarith
  set l₁ := movingBoundary L₁ k₁ (1 / 2)
  have heval : ∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s =
      (L₁ * k₁ * q)⁻¹ * ((1 + k₁ * S) ^ q - 1) :=
    half_weight_integral_eval hL₁ hk₁ hS_pos
  have h2_le : 2 ≤ (1 + k₁ * S) ^ q := by
    have hS_ge : S₀ ≤ S := by dsimp [S]; linarith
    have hbase : 2 ^ q⁻¹ ≤ 1 + k₁ * S := by
      have : 2 ^ q⁻¹ - 1 ≤ k₁ * S := (div_le_iff₀' hk₁).mp hS_ge
      linarith
    exact calc (2 : ℝ) = (2 ^ q⁻¹) ^ q :=
          (by rw [← rpow_mul zero_le_two, inv_mul_cancel₀ hq.ne', rpow_one])
      _ ≤ (1 + k₁ * S) ^ q := rpow_le_rpow (by positivity) hbase hq.le
  have hsub_ge : (1 / 2 : ℝ) * (1 + k₁ * S) ^ q ≤ (1 + k₁ * S) ^ q - 1 := by linarith
  have hbase_shift : 1 + k₁ * S = (1 + k * T) * (1 + k)⁻¹ := by
    dsimp [k₁, S]
    have hne : (1 + k) ≠ 0 := by linarith
    field_simp [hne]
    ring
  set I := ∫ s in (0 : ℝ)..S, 1 * Real.exp (1 * nondegenerateWeight l₁ s) / l₁ s
  have hI_low : C ^ (-2 : ℝ) * (1 + k * T) ^ q ≤ I := by
    have h1k_pos : 0 < 1 + k := by linarith
    have h1kT_nonneg : 0 ≤ 1 + k * T := by
      have := hψ_pos T hT
      simp only [ψ, eval_add, eval_C, eval_mul, eval_X] at this
      linarith
    have hpow_shift : (1 + k₁ * S) ^ q = (1 + k * T) ^ q * (1 + k) ^ (-q) := by
      rw [hbase_shift, mul_rpow h1kT_nonneg (inv_nonneg.mpr h1k_pos.le),
        inv_rpow h1k_pos.le, ← rpow_neg h1k_pos.le]
    have hC_sq : C ^ (-2 : ℝ) = (2 * L₁ * k₁ * q * (1 + k) ^ q)⁻¹ := by
      dsimp [C]
      rw [rpow_neg (Real.sqrt_nonneg _), ← inv_rpow (Real.sqrt_nonneg _)]
      norm_num
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hrpow_inv : (1 + k) ^ (-q) = ((1 + k) ^ q)⁻¹ := rpow_neg h1k_pos.le q
    have hstep1 : C ^ (-2 : ℝ) * (1 + k * T) ^ q =
        (L₁ * k₁ * q)⁻¹ * ((1 / 2 : ℝ) * ((1 + k * T) ^ q * (1 + k) ^ (-q))) := by
      rw [hC_sq, hrpow_inv]
      field_simp [hL₁.ne', hk₁.ne', hq.ne', (rpow_pos_of_pos h1k_pos q).ne']
    exact calc C ^ (-2 : ℝ) * (1 + k * T) ^ q
        = (L₁ * k₁ * q)⁻¹ * ((1 / 2 : ℝ) * ((1 + k * T) ^ q * (1 + k) ^ (-q))) := hstep1
      _ = (L₁ * k₁ * q)⁻¹ * ((1 / 2 : ℝ) * (1 + k₁ * S) ^ q) := (by rw [← hpow_shift])
      _ ≤ (L₁ * k₁ * q)⁻¹ * ((1 + k₁ * S) ^ q - 1) :=
          mul_le_mul_of_nonneg_left hsub_ge (by positivity)
      _ = I := heval.symm
  have hψ_eval : ψ.eval T = 1 + k * T := by simp [ψ]
  have hlow_pos : 0 < C ^ (-2 : ℝ) * (1 + k * T) ^ q := by
    have : 0 < 1 + k * T := hψ_eval ▸ hψ_pos T hT
    positivity
  have hrpow_le : I ^ (-(1 / 2 : ℝ)) ≤ C * (ψ.eval T) ^ (-(q / 2)) := by
    have h1 : I ^ (-(1 / 2 : ℝ)) ≤ (C ^ (-2 : ℝ) * (1 + k * T) ^ q) ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos hlow_pos hI_low (by norm_num)
    have h2 : (C ^ (-2 : ℝ) * (1 + k * T) ^ q) ^ (-(1 / 2 : ℝ)) =
        C * (ψ.eval T) ^ (-(q / 2)) := by
      have h1kT_pos : 0 < 1 + k * T := hψ_eval ▸ hψ_pos T hT
      have hneg : (-2 : ℝ) * -(1 / 2 : ℝ) = 1 := by norm_num
      rw [mul_rpow (by positivity) (rpow_nonneg h1kT_pos.le _),
        ← rpow_mul hC.le, ← rpow_mul h1kT_pos.le, hneg, rpow_one, hψ_eval]
      congr 2
      ring
    linarith
  have h1T : 1 < T := by
    have : 2 ≤ T := (le_max_left _ _).trans hT
    linarith
  have hmain := spatialSupNorm_le_of_systemSolution_shift (T := T) hL₀ hk zero_lt_one h1T hsol
  dsimp only at hmain
  have hL₁_eq : L₀ * (1 + k * 1) ^ (1 / 2 : ℝ) = L₁ := by dsimp [L₁]; ring_nf
  have hk₁_eq : k / (1 + k * 1) = k₁ := by dsimp [k₁]; ring_nf
  rw [hL₁_eq, hk₁_eq] at hmain
  exact calc spatialSupNorm (movingBoundary L₀ k (1 / 2)) y T
      ≤ ‖y₀‖ * I ^ (-(1 / 2 : ℝ)) := hmain
    _ ≤ ‖y₀‖ * (C * (ψ.eval T) ^ (-(q / 2))) :=
        mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
    _ = C * ‖y₀‖ * (ψ.eval T) ^ (-(q / 2)) := (by ring)

end Papers.arxiv_2511_05783

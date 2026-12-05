module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.Solutions

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2505_00431.PhasePlaneShootingSymm
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Order.ProjIcc

/-!
# Existence and Uniqueness of Symmetric Positive Solutions for the Moore–Nehari BVP

Establishes Cauchy uniqueness for the weak `C¹([0, 1])` Moore–Nehari Dirichlet problem (`1 < p`),
autonomous shadow existence (`h = 0`, eq. `(1.5)`), unified symmetric positive existence for all
`h ∈ [0, 1)` and `λ < π²`, global uniqueness of the symmetric positive solution,
automatic reflection symmetry and unconditional uniqueness of positive solutions at `h = 0`,
necessary-and-sufficient spectral criteria `λ < π²`, the canonical symmetric positive solution
family `symmPosSol`, and locally uniform decay to `0` on
`((1 - h) / 2, (1 + h) / 2)` as `λ → -∞`.

## Main declarations

* **Cauchy uniqueness (`1 < p`)**:
  `eqOn_of_isMooreNehariSol_of_derivWithin_eq`.
* **Autonomous (`h = 0`) and unified (`h ∈ [0, 1)`) symmetric existence**:
  `exists_isSymmPosMooreNehariSol_zero_of_pos_lam`,
  `exists_isSymmPosMooreNehariSol_zero_of_neg_lam`,
  `exists_isSymmPosMooreNehariSol`,
  `exists_isSymmPosMooreNehariSolC0`.
* **Uniqueness of symmetric positive solutions & spectral criteria**:
  `eqOn_of_isSymmPosMooreNehariSol`,
  `existsUnique_isSymmPosMooreNehariSolC0`,
  `isSymmetricIcc01_of_isPosMooreNehariSol_zero`,
  `eqOn_of_isPosMooreNehariSol_zero`,
  `existsUnique_isPosMooreNehariSolC0_zero`,
  `exists_isPosMooreNehariSol_iff_lt_pi_sq`,
  `exists_isPosMooreNehariSolC0_iff_lt_pi_sq`,
  `exists_isSymmPosMooreNehariSol_iff_lt_pi_sq`,
  `exists_isSymmPosMooreNehariSolC0_iff_lt_pi_sq`.
* **Canonical symmetric solution family & central-zone decay**:
  `symmPosSol`, `symmPosSol_def`,
  `symmPosSol_of_ge_pi_sq`, `symmPosSol_of_le_one`,
  `symmPosSol_of_notMem_Ico`,
  `isSymmPosMooreNehariSolC0_symmPosSol`,
  `isPosMooreNehariSolC0_symmPosSol`,
  `eq_symmPosSol_of_isSymmPosMooreNehariSolC0`,
  `symmPosSol_pos_on_Ioo`, `symmPosSol_symm`,
  `symmPosSol_zero_left`, `symmPosSol_one_right`,
  `tendstoUniformlyOn_symmPosSol_zero_atBot`,
  `exists_symmPosSol_witnesses`.

## Source correspondence

- `LGMHZ_25.tex`:
  - Section 1: `isSymmetricIcc01_of_isPosMooreNehariSol_zero`,
    `eqOn_of_isPosMooreNehariSol_zero`,
    `existsUnique_isPosMooreNehariSolC0_zero`.
  - Section 2.1: `tendstoUniformlyOn_symmPosSol_zero_atBot`.
  - Section 2.3: `eqOn_of_isSymmPosMooreNehariSol`,
    `existsUnique_isSymmPosMooreNehariSolC0`,
    `exists_isPosMooreNehariSol_iff_lt_pi_sq`,
    `exists_isSymmPosMooreNehariSol_iff_lt_pi_sq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Cauchy Uniqueness for `IsMooreNehariSol` (`1 < p`) -/

private lemma hasDerivAt_superlinearPow {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (superlinearPow p) (p * |u| ^ (p - 1)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hneg : 0 < -u := neg_pos.mpr hu
    have hrp : HasDerivAt (fun x : ℝ ↦ -((-x) ^ p)) (p * (-u) ^ (p - 1)) u :=
      (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hneg.ne')).comp u
        ((hasDerivAt_id u).neg)).neg).congr_deriv (by ring)
    have hev : superlinearPow p =ᶠ[𝓝 u] fun x ↦ -((-x) ^ p) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      rw [superlinearPow_def, abs_of_neg hx]
      have hxp : (-x) ^ p = (-x) ^ (p - 1) * (-x) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add (neg_pos.mpr hx), Real.rpow_one]
      rw [hxp]; ring
    rw [abs_of_neg hu]; exact hrp.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have heq : slope (superlinearPow p) 0 =ᶠ[𝓝[≠] 0] fun x ↦ |x| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, superlinearPow_zero, sub_zero, sub_zero, superlinearPow_def,
        mul_div_cancel_right₀ _ hx]
    rw [tendsto_congr' heq]
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).tendsto 0).mono_left
        nhdsWithin_le_nhds
  · rw [abs_of_pos hu]
    refine (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact superlinearPow_of_nonneg hp hx.le

private lemma abs_superlinearPow_sub_le {p M u₁ u₂ : ℝ} (hp : 1 < p)
    (hu₁ : |u₁| ≤ M) (hu₂ : |u₂| ≤ M) :
    |superlinearPow p u₁ - superlinearPow p u₂| ≤ p * M ^ (p - 1) * |u₁ - u₂| := by
  have hbound : ∀ x ∈ Icc (-M) M, ‖p * |x| ^ (p - 1)‖ ≤ p * M ^ (p - 1) := fun x hx ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg x) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) (sub_pos.mpr hp).le) (by linarith)
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := superlinearPow p) (f' := fun x ↦ p * |x| ^ (p - 1)) (s := Icc (-M) M)
    (C := p * M ^ (p - 1)) (fun x _ ↦ (hasDerivAt_superlinearPow hp x).hasDerivWithinAt)
    hbound (convex_Icc (-M) M) (abs_le.mp hu₂) (abs_le.mp hu₁)

private lemma eq_on_Icc_of_second_order_integral {a b x₀ K₀ : ℝ}
    {u₁ v₁ r₁ u₂ v₂ r₂ : ℝ → ℝ} (hx₀ : x₀ ∈ Icc a b) (hK₀ : 0 ≤ K₀)
    (hu₁c : ContinuousOn u₁ (Icc a b)) (hv₁c : ContinuousOn v₁ (Icc a b))
    (hu₂c : ContinuousOn u₂ (Icc a b)) (hv₂c : ContinuousOn v₂ (Icc a b))
    (hdu₁ : ∀ s ∈ Ioo a b, HasDerivAt u₁ (v₁ s) s)
    (hdu₂ : ∀ s ∈ Ioo a b, HasDerivAt u₂ (v₂ s) s)
    (hr₁ : IntervalIntegrable r₁ volume a b) (hr₂ : IntervalIntegrable r₂ volume a b)
    (hv₁_sub : ∀ x ∈ Icc a b, v₁ x - v₁ a = -∫ s in a..x, r₁ s)
    (hv₂_sub : ∀ x ∈ Icc a b, v₂ x - v₂ a = -∫ s in a..x, r₂ s)
    (hr_lip : ∀ s ∈ Icc a b, |r₁ s - r₂ s| ≤ K₀ * |u₁ s - u₂ s|)
    (hval : u₁ x₀ = u₂ x₀) (hderiv : v₁ x₀ = v₂ x₀) :
    ∀ x ∈ Icc a b, u₁ x = u₂ x ∧ v₁ x = v₂ x := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  have hab_u : uIcc a b = Icc a b := uIcc_of_le hab
  let w : ℝ → ℝ := fun x ↦ u₁ x - u₂ x
  let z : ℝ → ℝ := fun x ↦ v₁ x - v₂ x
  have hwc : ContinuousOn w (Icc a b) := hu₁c.sub hu₂c
  have hzc : ContinuousOn z (Icc a b) := hv₁c.sub hv₂c
  have hw_inc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |w y - w x| ≤ ∫ s in x..y, |z s| :=
    fun x hx y hy hxy ↦ by
      have hftc : w y - w x = ∫ s in x..y, z s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
          (hwc.mono (Icc_subset_Icc hx.1 hy.2))
          (fun s hs ↦ (hdu₁ s ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩).sub
            (hdu₂ s ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩))
          (hzc.mono (uIcc_of_le hxy ▸ Icc_subset_Icc hx.1 hy.2)).intervalIntegrable).symm
      exact hftc ▸ intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hxy
  have hz_inc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |z y - z x| ≤ K₀ * ∫ s in x..y, |w s| :=
    fun x hx y hy hxy ↦ by
      have hax₁ := hr₁.mono_set (hab_u ▸ uIcc_subset_Icc ⟨le_rfl, hab⟩ hx)
      have hxy₁ := hr₁.mono_set (hab_u ▸ uIcc_subset_Icc hx hy)
      have hax₂ := hr₂.mono_set (hab_u ▸ uIcc_subset_Icc ⟨le_rfl, hab⟩ hx)
      have hxy₂ := hr₂.mono_set (hab_u ▸ uIcc_subset_Icc hx hy)
      have hftc : z y - z x = -∫ s in x..y, (r₁ s - r₂ s) := by
        have := intervalIntegral.integral_sub hxy₁ hxy₂
        dsimp [z]
        linarith [hv₁_sub x hx, hv₁_sub y hy, hv₂_sub x hx, hv₂_sub y hy,
          intervalIntegral.integral_add_adjacent_intervals hax₁ hxy₁,
          intervalIntegral.integral_add_adjacent_intervals hax₂ hxy₂]
      rw [hftc, abs_neg]
      calc |∫ s in x..y, (r₁ s - r₂ s)|
          ≤ ∫ s in x..y, |r₁ s - r₂ s| :=
            intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hxy
        _ ≤ ∫ s in x..y, K₀ * |w s| :=
            intervalIntegral.integral_mono_on hxy (hxy₁.sub hxy₂).abs
              ((continuousOn_const.mul (continuous_abs.comp_continuousOn hwc)).mono
                (uIcc_of_le hxy ▸ Icc_subset_Icc hx.1 hy.2)).intervalIntegrable
              fun s hs ↦ hr_lip s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩
        _ = K₀ * ∫ s in x..y, |w s| := intervalIntegral.integral_const_mul _ _
  let K : ℝ := 1 + K₀
  have hK_nn : 0 ≤ K := by linarith
  let Φ : ℝ → ℝ := fun x ↦ |w x| + |z x|
  have hΦc : ContinuousOn Φ (Icc a b) :=
    (continuous_abs.comp_continuousOn hwc).add (continuous_abs.comp_continuousOn hzc)
  have hwx₀ : w x₀ = 0 := sub_eq_zero.mpr hval
  have hzx₀ : z x₀ = 0 := sub_eq_zero.mpr hderiv
  have hΦ_fwd : ∀ x ∈ Icc x₀ b, Φ x ≤ 0 + K * ∫ s in x₀..x, Φ s := fun x hx ↦ by
    have hxab : x ∈ Icc a b := ⟨hx₀.1.trans hx.1, hx.2⟩
    have h1 := hw_inc x₀ hx₀ x hxab hx.1; rw [hwx₀, sub_zero] at h1
    have h2 := hz_inc x₀ hx₀ x hxab hx.1; rw [hzx₀, sub_zero] at h2
    have hwi : IntervalIntegrable (fun s ↦ |w s|) volume x₀ x :=
      ((continuous_abs.comp_continuousOn hwc).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable
    have hzi : IntervalIntegrable (fun s ↦ |z s|) volume x₀ x :=
      ((continuous_abs.comp_continuousOn hzc).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable
    have h_iw := intervalIntegral.integral_mono_on hx.1 hwi (hwi.add hzi) fun _ _ ↦
      le_add_of_nonneg_right (abs_nonneg _)
    have h_iz := intervalIntegral.integral_mono_on hx.1 hzi (hwi.add hzi) fun _ _ ↦
      le_add_of_nonneg_left (abs_nonneg _)
    calc Φ x ≤ (∫ s in x₀..x, |z s|) + K₀ * ∫ s in x₀..x, |w s| := add_le_add h1 h2
      _ ≤ (∫ s in x₀..x, Φ s) + K₀ * ∫ s in x₀..x, Φ s :=
          add_le_add h_iz (mul_le_mul_of_nonneg_left h_iw hK₀)
      _ = 0 + K * ∫ s in x₀..x, Φ s := by dsimp [K]; ring
  have hgr_fwd := TauCeti.le_mul_exp_of_le_add_mul_integral
    (hΦc.mono (Icc_subset_Icc_left hx₀.1)) hK_nn hΦ_fwd
  let Ψ : ℝ → ℝ := fun y ↦ Φ (-y)
  have hΨc : ContinuousOn Ψ (Icc (-x₀) (-a)) :=
    hΦc.comp continuous_neg.continuousOn fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1, hx₀.2]⟩
  have hΨ_bwd : ∀ y ∈ Icc (-x₀) (-a), Ψ y ≤ 0 + K * ∫ s in (-x₀)..y, Ψ s := fun y hy ↦ by
    have hnyab : -y ∈ Icc a b := ⟨by linarith [hy.2], by linarith [hy.1, hx₀.2]⟩
    have hny_le : -y ≤ x₀ := by linarith [hy.1]
    have h1 := hw_inc (-y) hnyab x₀ hx₀ hny_le; rw [hwx₀, zero_sub, abs_neg] at h1
    have h2 := hz_inc (-y) hnyab x₀ hx₀ hny_le; rw [hzx₀, zero_sub, abs_neg] at h2
    have hwi : IntervalIntegrable (fun s ↦ |w s|) volume (-y) x₀ :=
      ((continuous_abs.comp_continuousOn hwc).mono
        (uIcc_of_le hny_le ▸ Icc_subset_Icc hnyab.1 hx₀.2)).intervalIntegrable
    have hzi : IntervalIntegrable (fun s ↦ |z s|) volume (-y) x₀ :=
      ((continuous_abs.comp_continuousOn hzc).mono
        (uIcc_of_le hny_le ▸ Icc_subset_Icc hnyab.1 hx₀.2)).intervalIntegrable
    have h_swap : ∫ s in (-y)..x₀, Φ s = ∫ s in (-x₀)..y, Ψ s := by
      have hc := intervalIntegral.integral_comp_neg Φ (a := -x₀) (b := y); simp [Ψ]
    have h_iw : ∫ s in (-y)..x₀, |w s| ≤ ∫ s in (-x₀)..y, Ψ s :=
      h_swap ▸ intervalIntegral.integral_mono_on hny_le hwi (hwi.add hzi) fun _ _ ↦
        le_add_of_nonneg_right (abs_nonneg _)
    have h_iz : ∫ s in (-y)..x₀, |z s| ≤ ∫ s in (-x₀)..y, Ψ s :=
      h_swap ▸ intervalIntegral.integral_mono_on hny_le hzi (hwi.add hzi) fun _ _ ↦
        le_add_of_nonneg_left (abs_nonneg _)
    calc Ψ y ≤ (∫ s in (-y)..x₀, |z s|) + K₀ * ∫ s in (-y)..x₀, |w s| := add_le_add h1 h2
      _ ≤ (∫ s in (-x₀)..y, Ψ s) + K₀ * ∫ s in (-x₀)..y, Ψ s :=
          add_le_add h_iz (mul_le_mul_of_nonneg_left h_iw hK₀)
      _ = 0 + K * ∫ s in (-x₀)..y, Ψ s := by dsimp [K]; ring
  have hgr_bwd := TauCeti.le_mul_exp_of_le_add_mul_integral hΨc hK_nn hΨ_bwd
  intro x hx
  have hΦ_zero : Φ x = 0 := by
    rcases le_total x₀ x with hle | hle
    · have hle0 := hgr_fwd x ⟨hle, hx.2⟩; rw [zero_mul] at hle0
      exact le_antisymm hle0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    · have hle0 := hgr_bwd (-x) ⟨by linarith, by linarith [hx.1]⟩; rw [zero_mul] at hle0
      exact le_antisymm (by simpa [Ψ] using hle0) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (by linarith [abs_nonneg (z x)]) (abs_nonneg _))),
    sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (by linarith [abs_nonneg (w x)]) (abs_nonneg _)))⟩

/-- **Cauchy uniqueness for Moore–Nehari solutions (`1 < p`)**: if two weak `C¹([0, 1])` solutions
`u₁` and `u₂` share the same value and within-interval derivative at some `x₀ ∈ [0, 1]`, then they
coincide everywhere on `[0, 1]`. -/
theorem eqOn_of_isMooreNehariSol_of_derivWithin_eq {p lam h x₀ : ℝ} (hp : 1 < p)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : IsMooreNehariSol p lam h u₁) (hu₂ : IsMooreNehariSol p lam h u₂)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hval : u₁ x₀ = u₂ x₀)
    (hderiv : derivWithin u₁ (Icc 0 1) x₀ = derivWithin u₂ (Icc 0 1) x₀) :
    EqOn u₁ u₂ (Icc 0 1) := by
  have hu₁c := hu₁.contDiffOn.continuousOn
  have hu₂c := hu₂.contDiffOn.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₁c
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₂c
  let M : ℝ := max (max M₁ M₂) 0
  have hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, |u₁ t| ≤ M := fun t ht ↦
    ((by simpa [Real.norm_eq_abs] using hM₁ t ht : |u₁ t| ≤ M₁).trans (le_max_left M₁ M₂)).trans
      (le_max_left _ 0)
  have hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, |u₂ t| ≤ M := fun t ht ↦
    ((by simpa [Real.norm_eq_abs] using hM₂ t ht : |u₂ t| ≤ M₂).trans (le_max_right M₁ M₂)).trans
      (le_max_left _ 0)
  let K₀ : ℝ := |lam| + p * M ^ (p - 1)
  have hK₀_nn : 0 ≤ K₀ :=
    add_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right _ _) _))
  have heq := eq_on_Icc_of_second_order_integral hx₀ hK₀_nn hu₁c
    (ContDiffOn.continuousOn_derivWithin hu₁.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl) hu₂c
    (ContDiffOn.continuousOn_derivWithin hu₂.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    (fun s hs ↦ ((hu₁.contDiffOn.differentiableOn one_ne_zero s
      (Ioo_subset_Icc_self hs)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun s hs ↦ ((hu₂.contDiffOn.differentiableOn one_ne_zero s
      (Ioo_subset_Icc_self hs)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (IsMooreNehariSol.intervalIntegrable_rhs hp.le hu₁c)
    (IsMooreNehariSol.intervalIntegrable_rhs hp.le hu₂c)
    (fun _ hx ↦ hu₁.derivWithin_sub hx) (fun _ hx ↦ hu₂.derivWithin_sub hx)
    (fun t ht ↦ by
      have hpow : |mooreNehariWeight h t * (superlinearPow p (u₁ t) - superlinearPow p (u₂ t))| ≤
          p * M ^ (p - 1) * |u₁ t - u₂ t| := by
        rw [abs_mul, abs_of_nonneg (mooreNehariWeight_nonneg h t)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (mooreNehariWeight_le_one h t)).trans
          (abs_superlinearPow_sub_le hp (hb₁ t ht) (hb₂ t ht))
      rw [show (lam * u₁ t + mooreNehariWeight h t * superlinearPow p (u₁ t)) -
          (lam * u₂ t + mooreNehariWeight h t * superlinearPow p (u₂ t)) =
          lam * (u₁ t - u₂ t) +
            mooreNehariWeight h t * (superlinearPow p (u₁ t) - superlinearPow p (u₂ t)) by ring]
      calc |lam * (u₁ t - u₂ t) +
            mooreNehariWeight h t * (superlinearPow p (u₁ t) - superlinearPow p (u₂ t))|
          ≤ |lam * (u₁ t - u₂ t)| +
              |mooreNehariWeight h t * (superlinearPow p (u₁ t) - superlinearPow p (u₂ t))| :=
            abs_add_le _ _
        _ ≤ |lam| * |u₁ t - u₂ t| + p * M ^ (p - 1) * |u₁ t - u₂ t| := by
            rw [abs_mul]; exact add_le_add_right hpow _
        _ = K₀ * |u₁ t - u₂ t| := by dsimp [K₀]; ring)
    hval hderiv
  exact fun x hx ↦ (heq x hx).1

/-! ### 2. Autonomous Shadow (`h = 0`) and Unified Symmetric Positive Existence -/

private lemma exists_isSymmPosMooreNehariSol_zero_of_halfTime {p lam u₀ : ℝ} (hp : 1 < p)
    (hu₀ : 0 < u₀) (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀)
    (hT : nonlinearHalfTime p lam u₀ = 1 / 2) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam 0 u := by
  obtain ⟨_, _, _, huT, _, hduT, _, _⟩ := nonlinearOrbitByPeak_properties hp hu₀ hdom
  have hhalf : ((1 : ℝ) - 0) / 2 = 1 / 2 := by norm_num
  exact isSymmPosMooreNehariSol_of_symm_glue hp ⟨le_rfl, zero_lt_one⟩ hu₀ hdom rfl
    (by linarith [hT]) (fun _ ↦ u₀) contDiff_const
    (fun _ hx ↦ False.elim (by linarith [hx.1, hx.2]))
    (fun _ _ ↦ hu₀) (fun _ _ ↦ rfl)
    (by rw [hhalf, ← hT, huT]) (by rw [hhalf, ← hT, huT])
    (by rw [deriv_const, hhalf, ← hT, hduT])
    (by rw [deriv_const, hhalf, ← hT, hduT, neg_zero])

/-- Autonomous symmetric positive existence (`h = 0`) for `1 < p` and `0 < lam < π²`, obtained
from `nonlinearOrbitByPeak p lam u₀` at `nonlinearHalfTime p lam u₀ = 1 / 2`. -/
theorem exists_isSymmPosMooreNehariSol_zero_of_pos_lam {p lam : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hlt : lam < Real.pi ^ 2) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam 0 u := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq_lt : Real.sqrt lam < Real.pi :=
    Real.sqrt_sq Real.pi_pos.le ▸ Real.sqrt_lt_sqrt hlam.le hlt
  have hlim_gt : 1 / 2 < Real.pi / (2 * Real.sqrt lam) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hcont : ContinuousOn (nonlinearHalfTime p lam) (Ioi 0) :=
    (continuousOn_nonlinearHalfTime hp).mono fun _ hu ↦ ⟨hu, Or.inl hlam.le⟩
  obtain ⟨u₁, hu₁_gt, hu₁_pos⟩ :=
    (((tendsto_nonlinearHalfTime_nhdsGT_zero hp hlam).eventually (lt_mem_nhds hlim_gt)).and
      self_mem_nhdsWithin).exists
  obtain ⟨u₂, hu₂_lt, hu₂_pos⟩ :=
    (((tendsto_nonlinearHalfTime_atTop (lam := lam) hp).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop 0)).exists
  rcases le_total u₁ u₂ with h12 | h21
  · obtain ⟨u₀, hu₀, heq⟩ := intermediate_value_Icc' h12
      (hcont.mono fun _ hx ↦ hu₁_pos.trans_le hx.1) ⟨hu₂_lt.le, hu₁_gt.le⟩
    exact exists_isSymmPosMooreNehariSol_zero_of_halfTime hp (hu₁_pos.trans_le hu₀.1)
      (Or.inl hlam.le) heq
  · obtain ⟨u₀, hu₀, heq⟩ := intermediate_value_Icc h21
      (hcont.mono fun _ hx ↦ hu₂_pos.trans_le hx.1) ⟨hu₂_lt.le, hu₁_gt.le⟩
    exact exists_isSymmPosMooreNehariSol_zero_of_halfTime hp (hu₂_pos.trans_le hu₀.1)
      (Or.inl hlam.le) heq

/-- Autonomous symmetric positive existence (`h = 0`) for `1 < p` and `lam < 0`, obtained from
`nonlinearOrbitByPeak p lam u₀` with `u₀ > homoclinicPeak p lam` and
`nonlinearHalfTime p lam u₀ = 1 / 2`. -/
theorem exists_isSymmPosMooreNehariSol_zero_of_neg_lam {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < 0) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam 0 u := by
  have hho_pos : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  have hcont : ContinuousOn (nonlinearHalfTime p lam) (Ioi (homoclinicPeak p lam)) :=
    (continuousOn_nonlinearHalfTime hp).mono fun _ hu ↦ ⟨hho_pos.trans hu, Or.inr hu⟩
  obtain ⟨u₁, hu₁_ge, hu₁_gt⟩ :=
    (((tendsto_nonlinearHalfTime_nhdsGT_homoclinicPeak hp hlam).eventually
      (eventually_ge_atTop (1 / 2 : ℝ))).and self_mem_nhdsWithin).exists
  obtain ⟨u₂, hu₂_lt, hu₂_gt⟩ :=
    (((tendsto_nonlinearHalfTime_atTop (lam := lam) hp).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_gt_atTop (homoclinicPeak p lam))).exists
  rcases le_total u₁ u₂ with h12 | h21
  · obtain ⟨u₀, hu₀, heq⟩ := intermediate_value_Icc' h12
      (hcont.mono fun _ hx ↦ hu₁_gt.trans_le hx.1) ⟨hu₂_lt.le, hu₁_ge⟩
    have hu₀_gt : homoclinicPeak p lam < u₀ := hu₁_gt.trans_le hu₀.1
    exact exists_isSymmPosMooreNehariSol_zero_of_halfTime hp (hho_pos.trans hu₀_gt)
      (Or.inr hu₀_gt) heq
  · obtain ⟨u₀, hu₀, heq⟩ := intermediate_value_Icc h21
      (hcont.mono fun _ hx ↦ hu₂_gt.trans_le hx.1) ⟨hu₂_lt.le, hu₁_ge⟩
    have hu₀_gt : homoclinicPeak p lam < u₀ := hu₂_gt.trans_le hu₀.1
    exact exists_isSymmPosMooreNehariSol_zero_of_halfTime hp (hho_pos.trans hu₀_gt)
      (Or.inr hu₀_gt) heq

/-- Unified symmetric positive existence for all `1 < p`, `h ∈ [0, 1)`, and `lam < π²`. -/
theorem exists_isSymmPosMooreNehariSol {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Ico (0 : ℝ) 1)
    (hlam : lam < Real.pi ^ 2) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h u := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · rcases eq_or_lt_of_le hh.1 with h0 | hh_pos
    · subst h0; exact exists_isSymmPosMooreNehariSol_zero_of_neg_lam hp hneg
    · exact exists_isSymmPosMooreNehariSol_of_neg_lam hp hneg ⟨hh_pos, hh.2⟩
  · exact exists_isSymmPosMooreNehariSol_of_zero_lam hp hh
  · rcases eq_or_lt_of_le hh.1 with h0 | hh_pos
    · subst h0; exact exists_isSymmPosMooreNehariSol_zero_of_pos_lam hp hpos hlam
    · exact exists_isSymmPosMooreNehariSol_of_pos_lam hp hpos ⟨hh_pos, hh.2⟩ hlam

private lemma isMooreNehariSol_congr_Icc {p lam h : ℝ} {u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc 0 1)) (hu₁ : IsMooreNehariSol p lam h u₁) :
    IsMooreNehariSol p lam h u₂ := by
  refine ⟨hu₁.contDiffOn.congr heq.symm, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← heq zero_mem_Icc01, hu₁.eq_zero_left]
  · rw [← heq ⟨zero_le_one, le_rfl⟩, hu₁.eq_zero_right]
  · rw [derivWithin_congr heq.symm (heq hx).symm,
      derivWithin_congr heq.symm (heq zero_mem_Icc01).symm, hu₁.derivWithin_sub hx]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx.1] at ht
    rw [heq ⟨ht.1, ht.2.trans hx.2⟩]

private lemma isSymmPosMooreNehariSol_congr_Icc {p lam h : ℝ} {u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc 0 1)) (hu₁ : IsSymmPosMooreNehariSol p lam h u₁) :
    IsSymmPosMooreNehariSol p lam h u₂ := by
  obtain ⟨x₀, hx₀, hpos⟩ := hu₁.1.exists_pos
  refine ⟨⟨isMooreNehariSol_congr_Icc heq hu₁.1.isSol,
    fun x hx ↦ heq hx ▸ hu₁.1.nonneg hx, ⟨x₀, hx₀, heq hx₀ ▸ hpos⟩⟩, fun x hx ↦ ?_⟩
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [← heq h1x, ← heq hx, hu₁.2 x hx]

/-- Bundle-level unified symmetric positive existence in `C([0, 1], ℝ)` for `1 < p`,
`h ∈ [0, 1)`, and `lam < π²`. -/
theorem exists_isSymmPosMooreNehariSolC0 {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Ico (0 : ℝ) 1)
    (hlam : lam < Real.pi ^ 2) :
    ∃ u : C(Set.Icc (0 : ℝ) 1, ℝ), IsSymmPosMooreNehariSolC0 p lam h u := by
  obtain ⟨u, hu⟩ := exists_isSymmPosMooreNehariSol hp hh hlam
  let uc : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ u x.1, hu.1.isSol.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ x.2⟩
  exact ⟨uc, isSymmPosMooreNehariSol_congr_Icc
    (fun x hx ↦ by simp [uc, Set.projIcc_of_mem zero_le_one hx]) hu⟩

/-! ### 3. Uniqueness of Symmetric Positive Solutions & Spectral Criteria -/

private lemma derivWithin_comp_one_sub_Icc01 {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t ↦ u (1 - t)) (Icc 0 1) x = -derivWithin u (Icc 0 1) (1 - x) := by
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd_u := (hu.differentiableOn one_ne_zero (1 - x) h1x).hasDerivWithinAt
  have hd_sub : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Icc 0 1) x := by
    simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).hasDerivWithinAt
  exact ((hd_u.comp x hd_sub fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr_deriv
    (by ring)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma derivWithin_midpoint_eq_zero_of_symm {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 1))
    (hsym : IsSymmetricIcc01 u) :
    derivWithin u (Icc 0 1) (1 / 2) = 0 := by
  have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq : EqOn (fun t ↦ u (1 - t)) u (Icc 0 1) := fun t ht ↦ hsym t ht
  have hd := derivWithin_comp_one_sub_Icc01 hu hmid
  rw [derivWithin_congr heq (heq hmid), show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hd
  linarith

private lemma linear_ode_unique_midpoint {p lam h : ℝ} (hp : 1 ≤ p) (hh : h ∈ Ioo (0 : ℝ) 1)
    {u g : ℝ → ℝ} (hu : IsMooreNehariSol p lam h u) (hg_c1 : ContDiff ℝ 1 g)
    (hg_d2 : ∀ x, HasDerivAt (deriv g) (-lam * g x) x)
    (hval : u (1 / 2) = g (1 / 2))
    (hderiv : derivWithin u (Icc 0 1) (1 / 2) = deriv g (1 / 2)) :
    ∀ x ∈ Icc ((1 - h) / 2) ((1 + h) / 2),
      u x = g x ∧ derivWithin u (Icc 0 1) x = deriv g x := by
  let a := (1 - h) / 2
  let b := (1 + h) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [hh.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [hh.2]
  have hmid : (1 / 2 : ℝ) ∈ Icc a b := ⟨by dsimp [a]; linarith [hh.1],
    by dsimp [b]; linarith [hh.1]⟩
  have hsub01 : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0.le hb1.le
  have hu_c := hu.contDiffOn.continuousOn
  have hrhs_int := IsMooreNehariSol.intervalIntegrable_rhs (lam := lam) (h := h) hp hu_c
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  exact eq_on_Icc_of_second_order_integral (r₁ := fun s ↦ lam * u s) (r₂ := fun s ↦ lam * g s)
    hmid (abs_nonneg lam)
    (hu_c.mono hsub01)
    ((ContDiffOn.continuousOn_derivWithin hu.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono hsub01)
    hg_c1.continuous.continuousOn (hg_c1.continuous_deriv le_rfl).continuousOn
    (fun s hs ↦ ((hu.contDiffOn.differentiableOn one_ne_zero s
      (hsub01 (Ioo_subset_Icc_self hs))).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (ha0.trans hs.1) (hs.2.trans hb1)))
    (fun s _ ↦ (hg_c1.differentiable one_ne_zero s).hasDerivAt)
    (((continuousOn_const.mul (hu_c.mono hsub01)).mono
      (uIcc_of_le (hmid.1.trans hmid.2) ▸ Subset.rfl)).intervalIntegrable)
    ((continuous_const.mul hg_c1.continuous).intervalIntegrable a b)
    (fun x hx ↦ by
      have ha01 := hsub01 ⟨le_rfl, hmid.1.trans hmid.2⟩
      have hx01 := hsub01 hx
      have h0a := hrhs_int.mono_set (h01 ▸ uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ha01)
      have hax := hrhs_int.mono_set (h01 ▸ uIcc_subset_Icc ha01 hx01)
      have hax_val : ∫ s in a..x,
          (lam * u s + mooreNehariWeight h s * superlinearPow p (u s)) =
          ∫ s in a..x, lam * u s := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp [mooreNehariWeight_of_mem_mid ⟨hs.1, hs.2.trans_le hx.2⟩]
      have h1 := hu.derivWithin_sub ha01
      have h2 := hu.derivWithin_sub hx01
      have h3 := intervalIntegral.integral_add_adjacent_intervals h0a hax
      dsimp only [a] at h1 hax_val h3
      linarith)
    (fun x hx ↦ by
      have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hg_c1.continuous_deriv le_rfl).continuousOn (fun s _ ↦ hg_d2 s)
        ((continuous_const.mul hg_c1.continuous).intervalIntegrable a x)).symm
      have hneg : (fun s ↦ -lam * g s) = fun s ↦ -(lam * g s) := funext fun _ ↦ by ring
      rw [hneg, intervalIntegral.integral_neg] at hftc
      linarith)
    (fun s _ ↦ by rw [← mul_sub, abs_mul])
    hval hderiv

private lemma exists_symm_matching_slope {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) (hlam : lam < Real.pi ^ 2) :
    ∃ c : ℝ, ∀ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h u →
      derivWithin u (Icc 0 1) ((1 - h) / 2) = c * u ((1 - h) / 2) := by
  rcases eq_or_lt_of_le hh.1 with h0 | hh_pos
  · subst h0
    refine ⟨0, fun u hu ↦ ?_⟩
    rw [zero_mul, show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num]
    exact derivWithin_midpoint_eq_zero_of_symm hu.1.isSol.contDiffOn hu.2
  · have hh_oo : h ∈ Ioo (0 : ℝ) 1 := ⟨hh_pos, hh.2⟩
    have ha_ab : (1 - h) / 2 ∈ Icc ((1 - h) / 2) ((1 + h) / 2) := ⟨le_rfl, by linarith [hh_pos]⟩
    rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · refine ⟨-linearNegSymmSlope lam h, fun u hu ↦ ?_⟩
      let uPlus := u (1 / 2)
      let g := linearNegSymmOrbit lam uPlus
      have hg_c1 : ContDiff ℝ 1 g :=
        contDiff_const.mul
          (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      obtain ⟨hu_a, hdu_a⟩ := linear_ode_unique_midpoint hp.le hh_oo hu.1.isSol hg_c1
        (linearNegSymmOrbit_second_hasDerivAt hneg uPlus)
        (linearNegSymmOrbit_midpoint lam uPlus).symm
        (by rw [derivWithin_midpoint_eq_zero_of_symm hu.1.isSol.contDiffOn hu.2,
              linearNegSymmOrbit_deriv_midpoint])
        ((1 - h) / 2) ha_ab
      dsimp only [g] at hu_a hdu_a
      obtain ⟨hL, _, hdL, _⟩ := linearNegSymmOrbit_endpoints (uPlus := uPlus) hneg hh_pos.le
      rw [hdu_a, hdL, ← hL, ← hu_a]; ring
    · refine ⟨0, fun u hu ↦ ?_⟩
      let g : ℝ → ℝ := fun _ ↦ u (1 / 2)
      obtain ⟨_, hdu_a⟩ := linear_ode_unique_midpoint hp.le hh_oo hu.1.isSol contDiff_const
        (fun x ↦ by
          have : deriv g = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
          rw [this]; simpa using hasDerivAt_const x (0 : ℝ))
        rfl
        (by rw [derivWithin_midpoint_eq_zero_of_symm hu.1.isSol.contDiffOn hu.2, deriv_const])
        ((1 - h) / 2) ha_ab
      rw [hdu_a, deriv_const, zero_mul]
    · let θ := h * Real.sqrt lam / 2
      have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hpos
      have hsq_lt : Real.sqrt lam < Real.pi :=
        Real.sqrt_sq Real.pi_pos.le ▸ Real.sqrt_lt_sqrt hpos.le hlam
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ]; nlinarith [Real.pi_pos, hh_pos, hsq_pos],
          by dsimp [θ]; nlinarith [Real.pi_pos, hh.2, hsq_pos]⟩
      refine ⟨Real.sqrt lam * Real.tan θ, fun u hu ↦ ?_⟩
      let R := u (1 / 2)
      let g := linearPosOrbit lam R (1 / 2)
      have hg_c1 : ContDiff ℝ 1 g :=
        contDiff_const.mul
          (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hg_mid : u (1 / 2) = g (1 / 2) := by simp [g, R]
      have hdg_mid : deriv g (1 / 2) = 0 := by
        rw [(linearPosOrbit_hasDerivAt lam R (1 / 2) (1 / 2)).deriv]; simp
      obtain ⟨hu_a, hdu_a⟩ := linear_ode_unique_midpoint hp.le hh_oo hu.1.isSol hg_c1
        (linearPosOrbit_second_hasDerivAt hpos R (1 / 2)) hg_mid
        (by rw [derivWithin_midpoint_eq_zero_of_symm hu.1.isSol.contDiffOn hu.2, hdg_mid])
        ((1 - h) / 2) ha_ab
      dsimp only [g] at hu_a hdu_a
      have hconn := linearPosOrbit_connection (lam := lam) (h := h) (R := R) (theta0 := θ)
        (theta1 := θ) hpos (by dsimp [θ]; ring)
      have hxm : (1 - h) / 2 + θ / Real.sqrt lam = 1 / 2 := by
        dsimp [θ]; field_simp [hsq_pos.ne']; ring
      rw [hxm] at hconn
      obtain ⟨hcL, hdcL, _, _⟩ := hconn
      rw [hdu_a, hdcL, hu_a, hcL, Real.tan_eq_sin_div_cos]
      field_simp [hcos_pos.ne']

private lemma hasDerivAt_deriv_of_weight_one {p lam h a b : ℝ} (hp : 1 < p)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    (hwt : ∀ t ∈ Ioo a b, mooreNehariWeight h t = 1) :
    ∀ x ∈ Ioo a b,
      HasDerivAt u (derivWithin u (Icc 0 1) x) x ∧
      HasDerivAt (derivWithin u (Icc 0 1)) (-lam * u x - u x ^ p) x := by
  intro x hx
  have hx01_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hx.1, hx.2.trans_le hb1⟩
  have hx01 : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx01_oo
  have hdu : HasDerivAt u (derivWithin u (Icc 0 1) x) x :=
    ((hu.isSol.contDiffOn.differentiableOn one_ne_zero x hx01).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx01_oo.1 hx01_oo.2)
  let f : ℝ → ℝ := fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t)
  have hf_int := IsMooreNehariSol.intervalIntegrable_rhs (lam := lam) (h := h) hp.le
    hu.isSol.contDiffOn.continuousOn
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hb1)
  have heq : EqOn f (fun t ↦ lam * u t + superlinearPow p (u t)) (Ioo a b) :=
    fun t ht ↦ by simp [f, hwt t ht]
  have hf_cont : ContinuousOn f (Ioo a b) :=
    ((continuousOn_const.mul (hu.isSol.contDiffOn.continuousOn.mono hsub)).add
      ((continuous_superlinearPow hp.le).comp_continuousOn
        (hu.isSol.contDiffOn.continuousOn.mono hsub))).congr heq
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hprim := (intervalIntegral.integral_hasDerivAt_right
    (hf_int.mono_set (h01 ▸ uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx01))
    (hf_cont.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo x hx)
    (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hx))).const_sub (derivWithin u (Icc 0 1) 0)
  have hev : derivWithin u (Icc 0 1) =ᶠ[𝓝 x]
      fun z ↦ derivWithin u (Icc 0 1) 0 - ∫ t in (0 : ℝ)..z, f t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx01_oo] with z hz
    linarith [hu.isSol.derivWithin_sub (Ioo_subset_Icc_self hz)]
  have hfx : -f x = -lam * u x - u x ^ p := by
    simp only [f, hwt x hx, one_mul, superlinearPow_of_nonneg hp (hu.nonneg hx01)]; ring
  exact ⟨hdu, (hprim.congr_of_eventuallyEq hev).congr_deriv hfx⟩

private lemma energy_on_left_piece {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Ico (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) ((1 - h) / 2)) :
    nonlinearEnergy p lam (u x) (derivWithin u (Icc 0 1) x) =
      derivWithin u (Icc 0 1) 0 ^ 2 / 2 := by
  have hsub : Icc (0 : ℝ) ((1 - h) / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith [hh.1])
  have hconst := nonlinearEnergy_eq_const_of_ode hp
    (hasDerivAt_deriv_of_weight_one hp le_rfl (by linarith [hh.1]) hu
      fun _ ht ↦ mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self ht))
    (hu.isSol.contDiffOn.continuousOn.mono hsub)
    ((ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono hsub)
    x hx 0 ⟨le_rfl, by linarith [hh.2]⟩
  rw [hconst, nonlinearEnergy_apply, hu.isSol.eq_zero_left,
    Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  ring

private lemma lt_of_energy_lt_on_ray {p A u₁ u₂ : ℝ} (hp : 1 < p) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hE₂ : 0 < A * u₂ ^ 2 + u₂ ^ (p + 1) / (p + 1))
    (hlt : A * u₂ ^ 2 + u₂ ^ (p + 1) / (p + 1) < A * u₁ ^ 2 + u₁ ^ (p + 1) / (p + 1)) :
    u₂ < u₁ := by
  have hp1 : 0 < p + 1 := by linarith
  have hpow₁ : u₁ ^ (p + 1) = u₁ ^ 2 * u₁ ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hu₁, Real.rpow_two]
  have hpow₂ : u₂ ^ (p + 1) = u₂ ^ 2 * u₂ ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hu₂, Real.rpow_two]
  have hf₂_pos : 0 < A + u₂ ^ (p - 1) / (p + 1) := by
    have : A * u₂ ^ 2 + u₂ ^ (p + 1) / (p + 1) = u₂ ^ 2 * (A + u₂ ^ (p - 1) / (p + 1)) := by
      rw [hpow₂]; ring
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hu₂)).mp (this ▸ hE₂)
  by_contra hge
  push Not at hge
  have hrp : u₁ ^ (p - 1) ≤ u₂ ^ (p - 1) := Real.rpow_le_rpow hu₁.le hge (sub_pos.mpr hp).le
  have hf_le : A + u₁ ^ (p - 1) / (p + 1) ≤ A + u₂ ^ (p - 1) / (p + 1) :=
    add_le_add_right (div_le_div_of_nonneg_right hrp hp1.le) A
  have hsq_le : u₁ ^ 2 ≤ u₂ ^ 2 := by nlinarith
  have hprod_le : u₁ ^ 2 * (A + u₁ ^ (p - 1) / (p + 1)) ≤
      u₂ ^ 2 * (A + u₂ ^ (p - 1) / (p + 1)) := by
    rcases le_or_gt 0 (A + u₁ ^ (p - 1) / (p + 1)) with hnn | hneg
    · exact mul_le_mul hsq_le hf_le hnn (sq_nonneg u₂)
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u₁) hneg.le).trans
        (mul_nonneg (sq_nonneg u₂) hf₂_pos.le)
  have hid₁ : A * u₁ ^ 2 + u₁ ^ (p + 1) / (p + 1) = u₁ ^ 2 * (A + u₁ ^ (p - 1) / (p + 1)) := by
    rw [hpow₁]; ring
  have hid₂ : A * u₂ ^ 2 + u₂ ^ (p + 1) / (p + 1) = u₂ ^ 2 * (A + u₂ ^ (p - 1) / (p + 1)) := by
    rw [hpow₂]; ring
  linarith

private lemma first_root_right {f f' : ℝ → ℝ} {a b : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hfa_pos : 0 < f a) (hex_le : ∃ x ∈ Ioc a b, f x ≤ 0) :
    ∃ c ∈ Ioc a b, (∀ x ∈ Ico a c, 0 < f x) ∧ f c = 0 ∧ (c < b → f' c ≤ 0) := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' Iic 0
  obtain ⟨x₁, hx₁, hfx₁⟩ := hex_le
  have hS_ne : S.Nonempty := ⟨x₁, Ioc_subset_Icc_self hx₁, hfx₁⟩
  have hS_bdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1⟩
  let c := sInf S
  have hc_mem : c ∈ S :=
    (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem hS_ne hS_bdd
  have hc_gt : a < c := lt_of_le_of_ne hc_mem.1.1 fun heq ↦ by
    have : f c ≤ 0 := hc_mem.2; linarith [heq ▸ hfa_pos]
  have hpos_on : ∀ x ∈ Ico a c, 0 < f x := fun x hx ↦ by
    by_contra hle; push Not at hle
    exact absurd (csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hc_mem.1.2⟩, hle⟩) (not_le.mpr hx.2)
  have hfc_ge : 0 ≤ f c := by
    have hcont_c : ContinuousWithinAt f (Ico a c) c :=
      (hfc c hc_mem.1).mono fun x hx ↦ ⟨hx.1, hx.2.le.trans hc_mem.1.2⟩
    have hne : (𝓝[Ico a c] c).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hc_gt.ne]; exact ⟨hc_gt.le, le_rfl⟩)
    exact ge_of_tendsto hcont_c
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hpos_on x hx).le)
  have hfc_eq : f c = 0 := le_antisymm hc_mem.2 hfc_ge
  refine ⟨c, ⟨hc_gt, hc_mem.1.2⟩, hpos_on, hfc_eq, fun hcb ↦ ?_⟩
  have hdc := (hasDerivAt_iff_tendsto_slope.mp (hf_deriv c ⟨hc_gt, hcb⟩)).mono_left
    (nhdsWithin_mono c fun x (hx : x ∈ Ioo a c) ↦ hx.2.ne)
  have hne : (𝓝[Ioo a c] c).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hc_gt.ne]; exact ⟨hc_gt.le, le_rfl⟩)
  refine le_of_tendsto hdc ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, hfc_eq, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos_on x ⟨hx.1.le, hx.2⟩).le (by linarith [hx.2])

private lemma lt_on_left_piece_of_init_deriv_lt {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) (hlam : lam < Real.pi ^ 2) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsSymmPosMooreNehariSol p lam h v₁) (hv₂ : IsSymmPosMooreNehariSol p lam h v₂)
    (hd0_lt : derivWithin v₂ (Icc 0 1) 0 < derivWithin v₁ (Icc 0 1) 0) :
    ∀ x ∈ Ioc 0 ((1 - h) / 2), v₂ x < v₁ x := by
  have hstr₁ := (isPosMooreNehariSol_iff_strong hp).mp hv₁.1
  have hstr₂ := (isPosMooreNehariSol_iff_strong hp).mp hv₂.1
  let d₁ : ℝ → ℝ := derivWithin v₁ (Icc 0 1)
  let d₂ : ℝ → ℝ := derivWithin v₂ (Icc 0 1)
  have hd₂0_pos : 0 < d₂ 0 := hstr₂.2.2.1
  let ah : ℝ := (1 - h) / 2
  have hah_pos : 0 < ah := by dsimp [ah]; linarith [hh.2]
  have hah_oo : ah ∈ Ioo (0 : ℝ) 1 := ⟨hah_pos, by dsimp [ah]; linarith [hh.1]⟩
  obtain ⟨c, hc_slope⟩ := exists_symm_matching_slope hp hh hlam
  have hE₁_eq := fun x hx ↦ energy_on_left_piece hp hh hv₁.1 (x := x) hx
  have hE₂_eq := fun x hx ↦ energy_on_left_piece hp hh hv₂.1 (x := x) hx
  have hE₂_pos : 0 < d₂ 0 ^ 2 / 2 := by positivity
  have hE_lt : d₂ 0 ^ 2 / 2 < d₁ 0 ^ 2 / 2 := by nlinarith
  have hv_ah_lt : v₂ ah < v₁ ah := by
    have h1 := hE₁_eq ah ⟨hah_pos.le, le_rfl⟩
    have h2 := hE₂_eq ah ⟨hah_pos.le, le_rfl⟩
    rw [nonlinearEnergy_apply, hc_slope v₁ hv₁] at h1
    rw [nonlinearEnergy_apply, hc_slope v₂ hv₂] at h2
    have hid₁ : (c * v₁ ah) ^ 2 / 2 + lam * v₁ ah ^ 2 / 2 + v₁ ah ^ (p + 1) / (p + 1) =
        ((c ^ 2 + lam) / 2) * v₁ ah ^ 2 + v₁ ah ^ (p + 1) / (p + 1) := by ring
    have hid₂ : (c * v₂ ah) ^ 2 / 2 + lam * v₂ ah ^ 2 / 2 + v₂ ah ^ (p + 1) / (p + 1) =
        ((c ^ 2 + lam) / 2) * v₂ ah ^ 2 + v₂ ah ^ (p + 1) / (p + 1) := by ring
    dsimp only [ah, d₁, d₂] at h1 h2 hid₁ hid₂ hE₂_pos hE_lt ⊢
    exact lt_of_energy_lt_on_ray (A := (c ^ 2 + lam) / 2) hp
      (hstr₁.2.1 ah hah_oo) (hstr₂.2.1 ah hah_oo) (by linarith) (by linarith)
  let w : ℝ → ℝ := fun x ↦ v₁ x - v₂ x
  let dw : ℝ → ℝ := fun x ↦ d₁ x - d₂ x
  have hsub_ah : Icc 0 ah ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hah_oo.2.le
  have hwc : ContinuousOn w (Icc 0 ah) :=
    (hv₁.1.isSol.contDiffOn.continuousOn.sub hv₂.1.isSol.contDiffOn.continuousOn).mono hsub_ah
  have hode₁ := hasDerivAt_deriv_of_weight_one hp le_rfl hah_oo.2.le hv₁.1
    fun _ ht ↦ mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self ht)
  have hode₂ := hasDerivAt_deriv_of_weight_one hp le_rfl hah_oo.2.le hv₂.1
    fun _ ht ↦ mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self ht)
  have hdw_deriv : ∀ x ∈ Ioo 0 ah, HasDerivAt w (dw x) x := fun x hx ↦
    (hode₁ x hx).1.sub (hode₂ x hx).1
  have hw0 : w 0 = 0 := by simp [w, hv₁.1.isSol.eq_zero_left, hv₂.1.isSol.eq_zero_left]
  have hdw0_pos : 0 < dw 0 := sub_pos.mpr hd0_lt
  have hw_pos_small : ∃ x₀ ∈ Ioo 0 ah, ∀ x ∈ Ioc 0 x₀, 0 < w x := by
    have hd_at0 : HasDerivWithinAt w (dw 0) (Icc 0 1) 0 :=
      ((hv₁.1.isSol.contDiffOn.differentiableOn one_ne_zero 0 zero_mem_Icc01).hasDerivWithinAt
        ).sub
        ((hv₂.1.isSol.contDiffOn.differentiableOn one_ne_zero 0 zero_mem_Icc01).hasDerivWithinAt)
    have h_sl := (hasDerivWithinAt_iff_tendsto_slope.mp hd_at0).mono_left
      (nhdsWithin_mono 0 fun y (hy : y ∈ Ioo 0 ah) ↦
        ⟨⟨hy.1.le, (hy.2.trans hah_oo.2).le⟩, hy.1.ne'⟩)
    obtain ⟨r, hr, hr_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (h_sl.eventually (lt_mem_nhds hdw0_pos))
    let x₀ := min (r / 2) (ah / 2)
    have hx₀_oo : x₀ ∈ Ioo 0 ah := ⟨lt_min (half_pos hr) (half_pos hah_pos),
      (min_le_right _ _).trans_lt (half_lt_self hah_pos)⟩
    refine ⟨x₀, hx₀_oo, fun x hx ↦ ?_⟩
    have hx_lt_r : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact (hx.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
    have hsl_pos := hr_prop ⟨hx_lt_r, ⟨hx.1, hx.2.trans_lt hx₀_oo.2⟩⟩
    rw [slope_def_field, hw0, sub_zero, sub_zero] at hsl_pos
    exact (div_pos_iff_of_pos_right hx.1).mp hsl_pos
  intro x hx
  apply sub_pos.mp
  by_contra hwx_le; push Not at hwx_le
  obtain ⟨x₀, hx₀_oo, hpos_init⟩ := hw_pos_small
  have hx₀_lt_x : x₀ < x := by
    by_contra hle; push Not at hle; linarith [hpos_init x ⟨hx.1, hle⟩]
  obtain ⟨η, hη_mem, _, hwη_zero, hdwη_le⟩ := first_root_right
    (hwc.mono (Icc_subset_Icc_left hx₀_oo.1.le))
    (fun t ht ↦ hdw_deriv t ⟨hx₀_oo.1.trans ht.1, ht.2⟩)
    (hpos_init x₀ ⟨hx₀_oo.1, le_rfl⟩) ⟨x, ⟨hx₀_lt_x, hx.2⟩, hwx_le⟩
  have hη_lt_ah : η < ah := lt_of_le_of_ne hη_mem.2 fun heq ↦
    by linarith [sub_pos.mpr hv_ah_lt, heq ▸ hwη_zero]
  have hη_oo : η ∈ Ioo 0 ah := ⟨hx₀_oo.1.trans hη_mem.1, hη_lt_ah⟩
  have hdη_sq_gt : d₂ η ^ 2 < d₁ η ^ 2 := by
    have h1 := hE₁_eq η (Ioo_subset_Icc_self hη_oo)
    have h2 := hE₂_eq η (Ioo_subset_Icc_self hη_oo)
    rw [nonlinearEnergy_apply] at h1 h2
    rw [sub_eq_zero.mp hwη_zero] at h1; linarith
  have hdwη_np : dw η ≤ 0 := hdwη_le hη_lt_ah
  have hd₁η_neg : d₁ η < 0 := by nlinarith [hdwη_np, show d₁ η - d₂ η = dw η from rfl]
  have hdwη_neg : dw η < 0 := lt_of_le_of_ne hdwη_np fun heq ↦ by
    have : d₁ η = d₂ η := by linarith [show d₁ η - d₂ η = dw η from rfl]
    exact lt_irrefl _ (this ▸ hdη_sq_gt)
  have hw_neg_after_η : ∃ x₁ ∈ Ioo η ah, w x₁ < 0 := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hdw_deriv η hη_oo)).mono_left
      (nhdsWithin_mono η fun y (hy : y ∈ Ioo η ah) ↦ ne_of_gt hy.1)
    have hne : (𝓝[Ioo η ah] η).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hη_lt_ah.ne]; exact ⟨le_rfl, hη_lt_ah.le⟩)
    obtain ⟨x₁, hsl_lt, hx₁_oo⟩ :=
      ((hsl.eventually (gt_mem_nhds hdwη_neg)).and self_mem_nhdsWithin).exists
    rw [slope_def_field, hwη_zero, sub_zero, div_lt_iff₀ (sub_pos.mpr hx₁_oo.1),
      zero_mul] at hsl_lt
    exact ⟨x₁, hx₁_oo, hsl_lt⟩
  obtain ⟨x₁, hx₁_oo, hwx₁_neg⟩ := hw_neg_after_η
  obtain ⟨δ, hδ_mem, _, hwδ_neg_zero, hdwδ_neg_le⟩ := first_root_right
    (f := fun t ↦ -w t) (f' := fun t ↦ -dw t)
    (hwc.neg.mono (Icc_subset_Icc_left (hη_oo.1.trans hx₁_oo.1).le))
    (fun t ht ↦ (hdw_deriv t ⟨(hη_oo.1.trans hx₁_oo.1).trans ht.1, ht.2⟩).neg)
    (neg_pos.mpr hwx₁_neg) ⟨ah, ⟨hx₁_oo.2, le_rfl⟩, neg_nonpos.mpr (sub_pos.mpr hv_ah_lt).le⟩
  have hδ_lt_ah : δ < ah := lt_of_le_of_ne hδ_mem.2 fun heq ↦
    by linarith [sub_pos.mpr hv_ah_lt, heq ▸ hwδ_neg_zero]
  have hδ_oo : δ ∈ Ioo 0 ah := ⟨(hη_oo.1.trans hx₁_oo.1).trans hδ_mem.1, hδ_lt_ah⟩
  have hdδ_sq_gt : d₂ δ ^ 2 < d₁ δ ^ 2 := by
    have h1 := hE₁_eq δ (Ioo_subset_Icc_self hδ_oo)
    have h2 := hE₂_eq δ (Ioo_subset_Icc_self hδ_oo)
    rw [nonlinearEnergy_apply] at h1 h2
    rw [sub_eq_zero.mp (neg_eq_zero.mp hwδ_neg_zero)] at h1; linarith
  have hdwδ_nn : 0 ≤ dw δ := neg_nonpos.mp (hdwδ_neg_le hδ_lt_ah)
  have hd₁δ_pos : 0 < d₁ δ := by nlinarith [hdwδ_nn, show d₁ δ - d₂ δ = dw δ from rfl]
  have hd₁c : ContinuousOn d₁ (Icc η δ) :=
    (ContDiffOn.continuousOn_derivWithin hv₁.1.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono (Icc_subset_Icc hη_oo.1.le (hδ_oo.2.le.trans hah_oo.2.le))
  obtain ⟨ξ, hξ_mem, _, hd₁ξ_neg_zero, hdd₁ξ_neg_le⟩ := first_root_right
    (f := fun t ↦ -d₁ t) (f' := fun t ↦ -(-lam * v₁ t - v₁ t ^ p)) hd₁c.neg
    (fun t ht ↦ (hode₁ t ⟨hη_oo.1.trans ht.1, ht.2.trans hδ_oo.2⟩).2.neg)
    (neg_pos.mpr hd₁η_neg) ⟨δ, ⟨hx₁_oo.1.trans hδ_mem.1, le_rfl⟩, neg_nonpos.mpr hd₁δ_pos.le⟩
  have hξ_lt_δ : ξ < δ := lt_of_le_of_ne hξ_mem.2 fun heq ↦
    by linarith [heq ▸ hd₁ξ_neg_zero, hd₁δ_pos]
  have hξ_oo : ξ ∈ Ioo 0 ah := ⟨hη_oo.1.trans hξ_mem.1, hξ_lt_δ.trans hδ_oo.2⟩
  have hd₁ξ_zero : derivWithin v₁ (Icc 0 1) ξ = 0 := neg_eq_zero.mp hd₁ξ_neg_zero
  have hdd₁ξ_nn : 0 ≤ -lam * v₁ ξ - v₁ ξ ^ p := neg_nonpos.mp (hdd₁ξ_neg_le hξ_lt_δ)
  have hv₁ξ_pos : 0 < v₁ ξ := hstr₁.2.1 ξ ⟨hξ_oo.1, hξ_oo.2.trans hah_oo.2⟩
  have hE₁ξ := hE₁_eq ξ (Ioo_subset_Icc_self hξ_oo)
  rw [nonlinearEnergy_apply, hd₁ξ_zero] at hE₁ξ
  have hv₁ξ_pow1 : v₁ ξ ^ (p + 1) = v₁ ξ ^ 2 * v₁ ξ ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hv₁ξ_pos, Real.rpow_two]
  have hv₁ξ_pow2 : v₁ ξ ^ p = v₁ ξ * v₁ ξ ^ (p - 1) := by
    conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hv₁ξ_pos, Real.rpow_one]
  have hE₁_pos : 0 < v₁ ξ ^ 2 * (lam / 2 + v₁ ξ ^ (p - 1) / (p + 1)) := by
    have hid : 0 ^ 2 / 2 + lam * v₁ ξ ^ 2 / 2 + v₁ ξ ^ (p + 1) / (p + 1) =
        v₁ ξ ^ 2 * (lam / 2 + v₁ ξ ^ (p - 1) / (p + 1)) := by rw [hv₁ξ_pow1]; ring
    linarith [hE₂_pos, hE_lt]
  have hcoef_pos : 0 < lam / 2 + v₁ ξ ^ (p - 1) / (p + 1) :=
    (mul_pos_iff_of_pos_left (sq_pos_of_pos hv₁ξ_pos)).mp hE₁_pos
  have h2p : v₁ ξ ^ (p - 1) / (p + 1) < v₁ ξ ^ (p - 1) / 2 :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos hv₁ξ_pos _) (by norm_num) (by linarith)
  have hprod_pos : 0 < v₁ ξ * (lam + v₁ ξ ^ (p - 1)) := mul_pos hv₁ξ_pos (by linarith)
  rw [hv₁ξ_pow2] at hdd₁ξ_nn
  linarith [show -lam * v₁ ξ - v₁ ξ * v₁ ξ ^ (p - 1) = -(v₁ ξ * (lam + v₁ ξ ^ (p - 1))) by ring]

/-- **Global uniqueness of symmetric positive Moore–Nehari solutions**: for `1 < p`,
`h ∈ [0, 1)`, and `lam < π²`, any two symmetric positive solutions coincide on `[0, 1]`. -/
theorem eqOn_of_isSymmPosMooreNehariSol {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Ico (0 : ℝ) 1)
    (hlam : lam < Real.pi ^ 2) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsSymmPosMooreNehariSol p lam h u₁) (hu₂ : IsSymmPosMooreNehariSol p lam h u₂) :
    EqOn u₁ u₂ (Icc 0 1) := by
  suffices haux : ∀ {v₁ v₂ : ℝ → ℝ},
      IsSymmPosMooreNehariSol p lam h v₁ → IsSymmPosMooreNehariSol p lam h v₂ →
      derivWithin v₂ (Icc 0 1) 0 < derivWithin v₁ (Icc 0 1) 0 → False by
    rcases lt_trichotomy (derivWithin u₁ (Icc 0 1) 0) (derivWithin u₂ (Icc 0 1) 0) with
      hlt | heq | hgt
    · exact False.elim (haux hu₂ hu₁ hlt)
    · exact eqOn_of_isMooreNehariSol_of_derivWithin_eq hp hu₁.1.isSol hu₂.1.isSol zero_mem_Icc01
        (hu₁.1.isSol.eq_zero_left.trans hu₂.1.isSol.eq_zero_left.symm) heq
    · exact False.elim (haux hu₁ hu₂ hgt)
  intro v₁ v₂ hv₁ hv₂ hd0_lt
  have hstr₁ := (isPosMooreNehariSol_iff_strong hp).mp hv₁.1
  have hstr₂ := (isPosMooreNehariSol_iff_strong hp).mp hv₂.1
  let ah : ℝ := (1 - h) / 2
  have hah_pos : 0 < ah := by dsimp [ah]; linarith [hh.2]
  have hah_oo : ah ∈ Ioo (0 : ℝ) 1 := ⟨hah_pos, by dsimp [ah]; linarith [hh.1]⟩
  have hlt_left := lt_on_left_piece_of_init_deriv_lt hp hh hlam hv₁ hv₂ hd0_lt
  have hibp₁ := integral_rhs_mul_eq_integral_derivWithin_mul hp.le hv₁.1.isSol
    hv₂.1.isSol.contDiffOn hv₂.1.isSol.eq_zero_left hv₂.1.isSol.eq_zero_right
  have hibp₂ := integral_rhs_mul_eq_integral_derivWithin_mul hp.le hv₂.1.isSol
    hv₁.1.isSol.contDiffOn hv₁.1.isSol.eq_zero_left hv₁.1.isSol.eq_zero_right
  have hderiv_comm :
      (∫ x in (0 : ℝ)..1, derivWithin v₁ (Icc 0 1) x * derivWithin v₂ (Icc 0 1) x) =
        ∫ x in (0 : ℝ)..1, derivWithin v₂ (Icc 0 1) x * derivWithin v₁ (Icc 0 1) x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  let G : ℝ → ℝ := fun x ↦
    mooreNehariWeight h x * (superlinearPow p (v₁ x) * v₂ x - superlinearPow p (v₂ x) * v₁ x)
  have hG_int_zero : ∫ x in (0 : ℝ)..1, G x = 0 := by
    have hrhs₁_i := (IsMooreNehariSol.intervalIntegrable_rhs (lam := lam) (h := h) hp.le
      hv₁.1.isSol.contDiffOn.continuousOn).mul_continuousOn
      (hv₂.1.isSol.contDiffOn.continuousOn.mono (by simp))
    have hrhs₂_i := (IsMooreNehariSol.intervalIntegrable_rhs (lam := lam) (h := h) hp.le
      hv₂.1.isSol.contDiffOn.continuousOn).mul_continuousOn
      (hv₁.1.isSol.contDiffOn.continuousOn.mono (by simp))
    have hdiff := (intervalIntegral.integral_sub hrhs₁_i hrhs₂_i).symm
    have hcongr : ∫ x in (0 : ℝ)..1,
        ((lam * v₁ x + mooreNehariWeight h x * superlinearPow p (v₁ x)) * v₂ x -
          (lam * v₂ x + mooreNehariWeight h x * superlinearPow p (v₂ x)) * v₁ x) =
        ∫ x in (0 : ℝ)..1, G x :=
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp [G]; ring
    linarith
  have hG_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ G x := fun x hx ↦ by
    dsimp [G]; rw [mooreNehariWeight_def]; split_ifs with hmem
    · rw [one_mul, superlinearPow_of_nonneg hp (hv₁.1.nonneg hx),
        superlinearPow_of_nonneg hp (hv₂.1.nonneg hx)]
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp [hv₁.1.isSol.eq_zero_left, hv₂.1.isSol.eq_zero_left]
      · rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · simp [hv₁.1.isSol.eq_zero_right, hv₂.1.isSol.eq_zero_right]
        · have hv₁_pos := hstr₁.2.1 x ⟨hx0, hx1⟩
          have hv₂_pos := hstr₂.2.1 x ⟨hx0, hx1⟩
          have hv₂_lt_v₁ : v₂ x < v₁ x := by
            rcases hmem with hL | hR
            · exact hlt_left x ⟨hx0, hL.2⟩
            · have h1x : 1 - x ∈ Ioc 0 ah := ⟨by linarith [hx1], by dsimp [ah]; linarith [hR.1]⟩
              linarith [hv₁.2 x hx, hv₂.2 x hx, hlt_left (1 - x) h1x]
          have hp₁ : v₁ x ^ p = v₁ x * v₁ x ^ (p - 1) := by
            conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
            rw [Real.rpow_add hv₁_pos, Real.rpow_one]
          have hp₂ : v₂ x ^ p = v₂ x * v₂ x ^ (p - 1) := by
            conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
            rw [Real.rpow_add hv₂_pos, Real.rpow_one]
          rw [hp₁, hp₂, show v₁ x * v₁ x ^ (p - 1) * v₂ x - v₂ x * v₂ x ^ (p - 1) * v₁ x =
            v₁ x * v₂ x * (v₁ x ^ (p - 1) - v₂ x ^ (p - 1)) by ring]
          exact mul_nonneg (mul_pos hv₁_pos hv₂_pos).le
            (sub_nonneg.mpr (Real.rpow_le_rpow hv₂_pos.le hv₂_lt_v₁.le (sub_pos.mpr hp).le))
    · simp
  have hbase_c : ContinuousOn
      (fun x ↦ superlinearPow p (v₁ x) * v₂ x - superlinearPow p (v₂ x) * v₁ x) (Icc 0 1) :=
    (((continuous_superlinearPow hp.le).comp_continuousOn hv₁.1.isSol.contDiffOn.continuousOn
      ).mul hv₂.1.isSol.contDiffOn.continuousOn).sub
      (((continuous_superlinearPow hp.le).comp_continuousOn hv₂.1.isSol.contDiffOn.continuousOn
        ).mul hv₁.1.isSol.contDiffOn.continuousOn)
  have hG_int : IntervalIntegrable G volume 0 1 :=
    intervalIntegrable_mooreNehariWeight_mul (hbase_c.mono (by simp)).intervalIntegrable
  have hsub_ah : Icc 0 ah ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hah_oo.2.le
  have hG_left_pos : 0 < ∫ x in (0 : ℝ)..ah, G x := by
    have heq_l : EqOn G
        (fun x ↦ superlinearPow p (v₁ x) * v₂ x - superlinearPow p (v₂ x) * v₁ x) (Icc 0 ah) :=
      fun x hx ↦ by dsimp [G]; rw [mooreNehariWeight_of_mem_left hx, one_mul]
    refine intervalIntegral.integral_pos hah_pos ((hbase_c.mono hsub_ah).congr heq_l |>.mono
      (by simp)) (fun x hx ↦ hG_nonneg x (hsub_ah (Ioc_subset_Icc_self hx))) ?_
    let xm := ah / 2
    have hxm : xm ∈ Ioo 0 ah := ⟨half_pos hah_pos, half_lt_self hah_pos⟩
    have hxm01 : xm ∈ Ioo (0 : ℝ) 1 := ⟨hxm.1, hxm.2.trans hah_oo.2⟩
    refine ⟨xm, Ioo_subset_Icc_self hxm, ?_⟩
    dsimp [G]
    rw [mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self hxm), one_mul,
      superlinearPow_of_nonneg hp (hv₁.1.nonneg (Ioo_subset_Icc_self hxm01)),
      superlinearPow_of_nonneg hp (hv₂.1.nonneg (Ioo_subset_Icc_self hxm01))]
    have hv₁_m := hstr₁.2.1 xm hxm01
    have hv₂_m := hstr₂.2.1 xm hxm01
    have hp₁ : v₁ xm ^ p = v₁ xm * v₁ xm ^ (p - 1) := by
      conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hv₁_m, Real.rpow_one]
    have hp₂ : v₂ xm ^ p = v₂ xm * v₂ xm ^ (p - 1) := by
      conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hv₂_m, Real.rpow_one]
    rw [hp₁, hp₂, show v₁ xm * v₁ xm ^ (p - 1) * v₂ xm - v₂ xm * v₂ xm ^ (p - 1) * v₁ xm =
      v₁ xm * v₂ xm * (v₁ xm ^ (p - 1) - v₂ xm ^ (p - 1)) by ring]
    exact mul_pos (mul_pos hv₁_m hv₂_m)
      (sub_pos.mpr (Real.rpow_lt_rpow hv₂_m.le (hlt_left xm ⟨hxm.1, hxm.2.le⟩) (sub_pos.mpr hp)))
  have hG_right_nn : 0 ≤ ∫ x in ah..1, G x :=
    intervalIntegral.integral_nonneg hah_oo.2.le fun x hx ↦
      hG_nonneg x ⟨hah_pos.le.trans hx.1, hx.2⟩
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hG_int.mono_set (h01 ▸ uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hah_oo)))
    (hG_int.mono_set (h01 ▸ uIcc_subset_Icc (Ioo_subset_Icc_self hah_oo) ⟨zero_le_one, le_rfl⟩))
  linarith

/-- Unique existence of the symmetric positive solution in `C([0, 1], ℝ)` for all `1 < p`,
`h ∈ [0, 1)`, and `lam < π²`. -/
theorem existsUnique_isSymmPosMooreNehariSolC0 {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) (hlam : lam < Real.pi ^ 2) :
    ∃! u : C(Set.Icc (0 : ℝ) 1, ℝ), IsSymmPosMooreNehariSolC0 p lam h u := by
  obtain ⟨u, hu⟩ := exists_isSymmPosMooreNehariSolC0 hp hh hlam
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  ext x
  simpa [Set.projIcc_of_mem zero_le_one x.2] using
    eqOn_of_isSymmPosMooreNehariSol hp hh hlam hv hu x.2

/-- For `h = 0` (the autonomous problem `-u'' = λ u + u^p`, `u(0) = u(1) = 0`), every positive
solution is automatically symmetric with respect to `x = 1 / 2`. -/
theorem isSymmetricIcc01_of_isPosMooreNehariSol_zero {p lam : ℝ} (hp : 1 < p)
    {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam 0 u) :
    IsSymmetricIcc01 u := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  have hode_ioo := hasDerivAt_deriv_of_weight_one hp le_rfl le_rfl hu fun t ht ↦ by
    rcases le_or_gt t (1 / 2) with hL | hR
    · exact mooreNehariWeight_of_mem_left ⟨ht.1.le, by linarith⟩
    · exact mooreNehariWeight_of_mem_right ⟨by linarith, ht.2.le⟩
  have hE01 := nonlinearEnergy_eq_const_of_ode hp hode_ioo hu.isSol.contDiffOn.continuousOn
    (ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    0 zero_mem_Icc01 1 ⟨zero_le_one, le_rfl⟩
  rw [nonlinearEnergy_apply, nonlinearEnergy_apply, hu.isSol.eq_zero_left, hu.isSol.eq_zero_right,
    Real.zero_rpow (by linarith : p + 1 ≠ 0)] at hE01
  have hd_eq : derivWithin u (Icc 0 1) 0 = -derivWithin u (Icc 0 1) 1 :=
    (sq_eq_sq₀ hstr.2.2.1.le (neg_pos.mpr hstr.2.2.2).le).mp (by linarith)
  have href_d0 : derivWithin (fun x ↦ u (1 - x)) (Icc 0 1) 0 = derivWithin u (Icc 0 1) 0 := by
    rw [derivWithin_comp_one_sub_Icc01 hu.isSol.contDiffOn zero_mem_Icc01, sub_zero, hd_eq]
  exact eqOn_of_isMooreNehariSol_of_derivWithin_eq hp
    ((isMooreNehariSol_comp_one_sub hp.le).mpr hu.isSol) hu.isSol zero_mem_Icc01
    (by simp [hu.isSol.eq_zero_right, hu.isSol.eq_zero_left]) href_d0

/-- Unconditional uniqueness of positive solutions on `[0, 1]` for the autonomous shadow problem
(`h = 0`, `1 < p`). -/
theorem eqOn_of_isPosMooreNehariSol_zero {p lam : ℝ} (hp : 1 < p) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsPosMooreNehariSol p lam 0 u₁) (hu₂ : IsPosMooreNehariSol p lam 0 u₂) :
    EqOn u₁ u₂ (Icc 0 1) :=
  eqOn_of_isSymmPosMooreNehariSol hp ⟨le_rfl, zero_lt_one⟩
    (lt_pi_sq_of_isPosMooreNehariSol hp ⟨le_rfl, zero_lt_one⟩ hu₁)
    ⟨hu₁, isSymmetricIcc01_of_isPosMooreNehariSol_zero hp hu₁⟩
    ⟨hu₂, isSymmetricIcc01_of_isPosMooreNehariSol_zero hp hu₂⟩

/-- For the autonomous shadow problem (`h = 0`), `1 < p`, and `lam < π²`, there exists a unique
positive solution in `C([0, 1], ℝ)` (with no symmetry assumption required). -/
theorem existsUnique_isPosMooreNehariSolC0_zero {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) :
    ∃! u : C(Set.Icc (0 : ℝ) 1, ℝ), IsPosMooreNehariSolC0 p lam 0 u := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_isSymmPosMooreNehariSolC0 hp ⟨le_rfl, zero_lt_one⟩ hlam
  exact ⟨u, hu.1, fun v hv ↦ hu_uniq v ⟨hv, isSymmetricIcc01_of_isPosMooreNehariSol_zero hp hv⟩⟩

/-- Spectral characterization of positive Moore–Nehari solutions (`1 < p`, `h ∈ [0, 1)`):
a positive solution exists if and only if `lam < π²`. -/
theorem exists_isPosMooreNehariSol_iff_lt_pi_sq {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) :
    (∃ u : ℝ → ℝ, IsPosMooreNehariSol p lam h u) ↔ lam < Real.pi ^ 2 :=
  ⟨fun ⟨_, hu⟩ ↦ lt_pi_sq_of_isPosMooreNehariSol hp hh hu,
    fun hlam ↦ let ⟨u, hu⟩ := exists_isSymmPosMooreNehariSol hp hh hlam; ⟨u, hu.1⟩⟩

/-- Spectral characterization of `C([0, 1], ℝ)` positive Moore–Nehari solutions (`1 < p`,
`h ∈ [0, 1)`): `IsPosMooreNehariSolC0 p lam h` is inhabited if and only if `lam < π²`. -/
theorem exists_isPosMooreNehariSolC0_iff_lt_pi_sq {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) :
    (∃ u : C(Set.Icc (0 : ℝ) 1, ℝ), IsPosMooreNehariSolC0 p lam h u) ↔ lam < Real.pi ^ 2 :=
  ⟨fun ⟨_, hu⟩ ↦ lt_pi_sq_of_isPosMooreNehariSol hp hh hu,
    fun hlam ↦ let ⟨u, hu⟩ := exists_isSymmPosMooreNehariSolC0 hp hh hlam; ⟨u, hu.1⟩⟩

/-- Spectral characterization of symmetric positive Moore–Nehari solutions (`1 < p`, `h ∈ [0, 1)`):
a symmetric positive solution exists if and only if `lam < π²`. -/
theorem exists_isSymmPosMooreNehariSol_iff_lt_pi_sq {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) :
    (∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h u) ↔ lam < Real.pi ^ 2 :=
  ⟨fun ⟨_, hu⟩ ↦ lt_pi_sq_of_isPosMooreNehariSol hp hh hu.1,
    exists_isSymmPosMooreNehariSol hp hh⟩

/-- Spectral characterization of `C([0, 1], ℝ)` symmetric positive Moore–Nehari solutions (`1 < p`,
`h ∈ [0, 1)`): `IsSymmPosMooreNehariSolC0 p lam h` is inhabited if and only if `lam < π²`. -/
theorem exists_isSymmPosMooreNehariSolC0_iff_lt_pi_sq {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) :
    (∃ u : C(Set.Icc (0 : ℝ) 1, ℝ), IsSymmPosMooreNehariSolC0 p lam h u) ↔ lam < Real.pi ^ 2 :=
  ⟨fun ⟨_, hu⟩ ↦ lt_pi_sq_of_isPosMooreNehariSol hp hh hu.1,
    exists_isSymmPosMooreNehariSolC0 hp hh⟩

/-! ### 4. Canonical Symmetric Solution Family `symmPosSol` and Central Decay as `λ → -∞` -/

/-- Canonical symmetric positive Moore–Nehari solution `u_λ ∈ C([0, 1], ℝ)` when `1 < p`,
`h ∈ [0, 1)`, and `lam < π²`, extended by `0` outside that parameter domain (in particular at the
bifurcation point `lam = π²`). -/
def symmPosSol (p lam h : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  if hdom : 1 < p ∧ h ∈ Ico (0 : ℝ) 1 ∧ lam < Real.pi ^ 2 then
    (existsUnique_isSymmPosMooreNehariSolC0 hdom.1 hdom.2.1 hdom.2.2).choose
  else 0

/-- Definitional unfolding of `symmPosSol`. -/
theorem symmPosSol_def (p lam h : ℝ) :
    symmPosSol p lam h =
      if hdom : 1 < p ∧ h ∈ Ico (0 : ℝ) 1 ∧ lam < Real.pi ^ 2 then
        (existsUnique_isSymmPosMooreNehariSolC0 hdom.1 hdom.2.1 hdom.2.2).choose
      else 0 := rfl

/-- `symmPosSol p lam h` vanishes when `π² ≤ lam`. -/
@[simp, grind =]
theorem symmPosSol_of_ge_pi_sq {p lam h : ℝ} (hlam : Real.pi ^ 2 ≤ lam) :
    symmPosSol p lam h = 0 := by
  rw [symmPosSol_def]; split_ifs with hdom
  · linarith [hdom.2.2]
  · rfl

/-- `symmPosSol p lam h` vanishes outside the superlinear regime (`p ≤ 1`). -/
@[simp, grind =]
theorem symmPosSol_of_le_one {p lam h : ℝ} (hp : p ≤ 1) :
    symmPosSol p lam h = 0 := by
  rw [symmPosSol_def]; split_ifs with hdom
  · linarith [hdom.1]
  · rfl

/-- `symmPosSol p lam h` vanishes when `h ∉ [0, 1)`. -/
@[simp, grind =]
theorem symmPosSol_of_notMem_Ico {p lam h : ℝ} (hh : h ∉ Ico (0 : ℝ) 1) :
    symmPosSol p lam h = 0 := by
  rw [symmPosSol_def]; split_ifs with hdom
  · exact False.elim (hh hdom.2.1)
  · rfl

/-- For `1 < p`, `h ∈ [0, 1)`, and `lam < π²`, `symmPosSol p lam h` is a symmetric positive
Moore–Nehari solution. -/
theorem isSymmPosMooreNehariSolC0_symmPosSol {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) (hlam : lam < Real.pi ^ 2) :
    IsSymmPosMooreNehariSolC0 p lam h (symmPosSol p lam h) := by
  rw [symmPosSol_def]; split_ifs with hdom
  · exact (existsUnique_isSymmPosMooreNehariSolC0 hdom.1 hdom.2.1 hdom.2.2).choose_spec.1
  · exact False.elim (hdom ⟨hp, hh, hlam⟩)

/-- For `1 < p`, `h ∈ [0, 1)`, and `lam < π²`, `symmPosSol p lam h` is a positive Moore–Nehari
solution. -/
theorem isPosMooreNehariSolC0_symmPosSol {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) (hlam : lam < Real.pi ^ 2) :
    IsPosMooreNehariSolC0 p lam h (symmPosSol p lam h) :=
  (isSymmPosMooreNehariSolC0_symmPosSol hp hh hlam).1

/-- Any symmetric positive solution `u ∈ C([0, 1], ℝ)` for `1 < p` and `h ∈ [0, 1)` equals
`symmPosSol p lam h`. -/
theorem eq_symmPosSol_of_isSymmPosMooreNehariSolC0 {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : IsSymmPosMooreNehariSolC0 p lam h u) :
    u = symmPosSol p lam h := by
  have hlam : lam < Real.pi ^ 2 := lt_pi_sq_of_isPosMooreNehariSol hp hh hu.1
  exact (existsUnique_isSymmPosMooreNehariSolC0 hp hh hlam).unique hu
    (isSymmPosMooreNehariSolC0_symmPosSol hp hh hlam)

/-- Pointwise strict positivity of `symmPosSol p lam h` on `(0, 1)` for `1 < p`, `h ∈ [0, 1)`,
and `lam < π²`. -/
theorem symmPosSol_pos_on_Ioo {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Ico (0 : ℝ) 1)
    (hlam : lam < Real.pi ^ 2) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < symmPosSol p lam h ⟨x, Ioo_subset_Icc_self hx⟩ := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp
    (isPosMooreNehariSolC0_symmPosSol hp hh hlam)
  simpa [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] using hstr.2.1 x hx

/-- Reflection symmetry `(symmPosSol p lam h)(1 - x) = (symmPosSol p lam h)(x)` for all
`x ∈ [0, 1]` and all parameters `(p, lam, h)`. -/
theorem symmPosSol_symm (p lam h : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    symmPosSol p lam h ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩ =
      symmPosSol p lam h ⟨x, hx⟩ := by
  by_cases hdom : 1 < p ∧ h ∈ Ico (0 : ℝ) 1 ∧ lam < Real.pi ^ 2
  · have hsym := (isSymmPosMooreNehariSolC0_symmPosSol hdom.1 hdom.2.1 hdom.2.2).2 x hx
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one h1x] using hsym
  · have hz : symmPosSol p lam h = 0 := by rw [symmPosSol_def]; split_ifs; rfl
    simp [hz]

/-- Left Dirichlet boundary value `(symmPosSol p lam h)(0) = 0`. -/
@[simp, grind =]
theorem symmPosSol_zero_left (p lam h : ℝ) :
    symmPosSol p lam h 0 = 0 := by
  by_cases hdom : 1 < p ∧ h ∈ Ico (0 : ℝ) 1 ∧ lam < Real.pi ^ 2
  · have h0 := (isPosMooreNehariSolC0_symmPosSol hdom.1 hdom.2.1 hdom.2.2).isSol.eq_zero_left
    simpa [Set.projIcc_of_mem zero_le_one zero_mem_Icc01] using h0
  · have hz : symmPosSol p lam h = 0 := by rw [symmPosSol_def]; split_ifs; rfl
    simp [hz]

/-- Right Dirichlet boundary value `(symmPosSol p lam h)(1) = 0`. -/
@[simp, grind =]
theorem symmPosSol_one_right (p lam h : ℝ) :
    symmPosSol p lam h 1 = 0 := by
  have hsym := symmPosSol_symm p lam h (x := 0) zero_mem_Icc01
  simpa using hsym

private lemma exists_peak_orbit_eqOn_left {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hlam : lam < 0) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) :
    ∃ u₀ > homoclinicPeak p lam,
      EqOn u (nonlinearOrbitByPeak p lam u₀) (Icc 0 ((1 - h) / 2)) := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  let ah := (1 - h) / 2
  have hah_pos : 0 < ah := by dsimp [ah]; linarith [hh.2]
  have hah_oo : ah ∈ Ioo (0 : ℝ) 1 := ⟨hah_pos, by dsimp [ah]; linarith [hh.1]⟩
  let du : ℝ → ℝ := derivWithin u (Icc 0 1)
  have hdu0_pos : 0 < du 0 := hstr.2.2.1
  let E : ℝ := du 0 ^ 2 / 2
  have hE_pos : 0 < E := by dsimp [E]; positivity
  let g0 : ℝ → ℝ := fun r ↦ nonlinearEnergy p lam r 0
  have hg0_cont : ContinuousOn g0 (Ici 0) := fun r _ ↦ by
    have hc : ContinuousAt (fun t : ℝ ↦ lam * t ^ 2 / 2 + t ^ (p + 1) / (p + 1)) r :=
      ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const _).add
        ((Real.continuousAt_rpow_const r (p + 1) (Or.inr (by linarith))).div_const _)
    exact (hc.congr (by filter_upwards with t; simp [g0, nonlinearEnergy_apply])).continuousWithinAt
  have hg0_ho : g0 (homoclinicPeak p lam) = 0 := nonlinearEnergy_homoclinicPeak_zero hp hlam
  have hg0_lim : Tendsto g0 atTop atTop := by
    have hfac : Tendsto (fun r : ℝ ↦ lam / 2 + r ^ (p - 1) / (p + 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ (lam / 2)
        ((tendsto_rpow_atTop (sub_pos.mpr hp)).atTop_div_const (by linarith : 0 < p + 1))
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    filter_upwards [eventually_gt_atTop 0, hfac.eventually_ge_atTop 1] with r hr hge1
    have hpow : r ^ (p + 1) = r ^ 2 * r ^ (p - 1) := by
      conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hr, Real.rpow_two]
    change r ^ 2 ≤ nonlinearEnergy p lam r 0
    rw [nonlinearEnergy_apply, hpow, zero_pow two_ne_zero,
      show 0 / 2 + lam * r ^ 2 / 2 + r ^ 2 * r ^ (p - 1) / (p + 1) =
        r ^ 2 * (lam / 2 + r ^ (p - 1) / (p + 1)) by ring]
    nlinarith [sq_nonneg r]
  obtain ⟨B, hB_ge, hB_gt⟩ :=
    ((hg0_lim.eventually (eventually_ge_atTop E)).and
      (eventually_gt_atTop (homoclinicPeak p lam))).exists
  obtain ⟨u₀, hu₀_mem, hu₀_E⟩ := intermediate_value_Icc hB_gt.le
    (hg0_cont.mono fun _ hx ↦ (homoclinicPeak_pos hp hlam).le.trans hx.1)
    ⟨by rw [hg0_ho]; exact hE_pos.le, hB_ge⟩
  have hu₀_gt_ho : homoclinicPeak p lam < u₀ := lt_of_le_of_ne hu₀_mem.1 fun heq ↦ by
    rw [← heq, hg0_ho] at hu₀_E; linarith
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀_gt_ho
  let o := nonlinearOrbitByPeak p lam u₀
  let do_ := nonlinearOrbitByPeakDeriv p lam u₀
  let T := nonlinearHalfTime p lam u₀
  obtain ⟨ho_ode, ho_mem, ho0, hoT, _, hdoT, ho_pos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀_pos (Or.inr hu₀_gt_ho)
  have hT_pos : 0 < T := by
    dsimp [T]; rw [nonlinearHalfTime_def]
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀_pos (Or.inr hu₀_gt_ho)
      le_rfl zero_le_one
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun s hs ↦ inv_pos.mpr
      (Real.sqrt_pos.mpr ((mul_pos (nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀_gt_ho))
        (by nlinarith [hs.1, hs.2])).trans_le
        (nonlinearKernel_lb_of_one_lt hp hu₀_pos (Ioo_subset_Icc_self hs))))) zero_lt_one
  have hdo0_nn : 0 ≤ do_ 0 := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (ho_ode 0).1).mono_left
      (nhdsWithin_mono 0 fun y (hy : y ∈ Ioo 0 (2 * T)) ↦ hy.1.ne')
    have hne : (𝓝[Ioo 0 (2 * T)] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo (by linarith : (0 : ℝ) ≠ 2 * T)]; exact ⟨le_rfl, by linarith⟩)
    refine ge_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, ho0, sub_zero, sub_zero]
    exact div_nonneg (ho_pos_oo y hy).le hy.1.le
  have hdo0_eq : do_ 0 = du 0 := by
    have hEo := nonlinearEnergy_eq_const_of_ode hp (a := 0) (b := T)
      (fun t ht ↦ by
        have hd := ho_ode t
        have hd2 := hd.2
        rw [nonlinearForce_apply, superlinearPow_of_nonneg hp
          (ho_pos_oo t ⟨ht.1, by linarith [ht.2]⟩).le] at hd2
        exact ⟨hd.1, by convert hd2 using 1; ring⟩)
      (continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).1.continuousAt).continuousOn
      (continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).2.continuousAt).continuousOn
      0 ⟨le_rfl, hT_pos.le⟩ T ⟨hT_pos.le, le_rfl⟩
    rw [ho0, hoT, hdoT] at hEo
    change nonlinearEnergy p lam 0 (do_ 0) = g0 u₀ at hEo
    rw [hu₀_E, nonlinearEnergy_apply, zero_pow two_ne_zero, Real.zero_rpow (by linarith)] at hEo
    simp only [mul_zero, zero_div, add_zero] at hEo
    exact (sq_eq_sq₀ hdo0_nn hdu0_pos.le).mp (by dsimp [E] at hEo; linarith)
  have hsub01 : Icc 0 ah ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hah_oo.2.le
  have huc : ContinuousOn u (Icc 0 ah) := hu.isSol.contDiffOn.continuousOn.mono hsub01
  have hoc : Continuous o := continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).1.continuousAt
  have hdoc : Continuous do_ := continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).2.continuousAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  let M : ℝ := max (max M₁ u₀) 0
  have hbu : ∀ t ∈ Icc 0 ah, |u t| ≤ M := fun t ht ↦
    ((by simpa [Real.norm_eq_abs] using hM₁ t ht : |u t| ≤ M₁).trans
      (le_max_left M₁ u₀)).trans (le_max_left _ 0)
  have hbo : ∀ t : ℝ, |o t| ≤ M := fun t ↦
    ((abs_le.mpr (ho_mem t)).trans (le_max_right M₁ u₀)).trans (le_max_left _ 0)
  let K₀ : ℝ := |lam| + p * M ^ (p - 1)
  have hK₀_nn : 0 ≤ K₀ :=
    add_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right _ _) _))
  have heq := eq_on_Icc_of_second_order_integral (a := 0) (b := ah) (x₀ := 0)
    (r₁ := fun s ↦ lam * u s + superlinearPow p (u s))
    (r₂ := fun s ↦ lam * o s + superlinearPow p (o s))
    ⟨le_rfl, hah_pos.le⟩ hK₀_nn huc
    ((ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono hsub01)
    hoc.continuousOn hdoc.continuousOn
    (fun s hs ↦ (hasDerivAt_deriv_of_weight_one hp le_rfl hah_oo.2.le hu
      (fun _ ht ↦ mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self ht)) s hs).1)
    (fun s _ ↦ (ho_ode s).1)
    ((((continuousOn_const.mul huc).add
      ((continuous_superlinearPow hp.le).comp_continuousOn huc)).mono
      (uIcc_of_le hah_pos.le ▸ Subset.rfl)).intervalIntegrable)
    (((continuous_const.mul hoc).add
      ((continuous_superlinearPow hp.le).comp hoc)).intervalIntegrable 0 ah)
    (fun x hx ↦ by
      have hdu_x := hu.isSol.derivWithin_sub (hsub01 hx)
      have hc : ∫ s in (0 : ℝ)..x, (lam * u s + mooreNehariWeight h s * superlinearPow p (u s)) =
          ∫ s in (0 : ℝ)..x, (lam * u s + superlinearPow p (u s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hx.1] at hs
          simp [mooreNehariWeight_of_mem_left ⟨hs.1, hs.2.trans hx.2⟩]
      linarith)
    (fun x hx ↦ by
      have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        hdoc.continuousOn (fun s _ ↦ (ho_ode s).2)
        ((continuous_nonlinearForce hp.le lam).comp hoc |>.intervalIntegrable 0 x)).symm
      have : (fun s ↦ nonlinearForce p lam (o s)) =
          fun s ↦ -(lam * o s + superlinearPow p (o s)) := funext fun _ ↦ rfl
      rw [this, intervalIntegral.integral_neg] at hftc; linarith)
    (fun s hs ↦ by
      have hlip := abs_superlinearPow_sub_le hp (hbu s hs) (hbo s)
      rw [show (lam * u s + superlinearPow p (u s)) - (lam * o s + superlinearPow p (o s)) =
          lam * (u s - o s) + (superlinearPow p (u s) - superlinearPow p (o s)) by ring]
      calc |lam * (u s - o s) + (superlinearPow p (u s) - superlinearPow p (o s))|
          ≤ |lam * (u s - o s)| + |superlinearPow p (u s) - superlinearPow p (o s)| :=
            abs_add_le _ _
        _ ≤ |lam| * |u s - o s| + p * M ^ (p - 1) * |u s - o s| := by
            rw [abs_mul]; exact add_le_add_right hlip _
        _ = K₀ * |u s - o s| := by dsimp [K₀]; ring)
    (hu.isSol.eq_zero_left.trans ho0.symm) hdo0_eq.symm
  exact ⟨u₀, hu₀_gt_ho, fun x hx ↦ (heq x hx).1⟩

private lemma symmPosSol_mid_bound_of_neg_lam {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hlam : lam < 0) :
    ∃ u₀ > 0,
      u₀ ^ (p - 1) ≤ (p + 1) / 2 * (-lam + (2 * Real.pi / (1 - h)) ^ 2) ∧
      ∀ x ∈ Icc ((1 - h) / 2) ((1 + h) / 2),
        symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x) ≤
          u₀ * Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) /
            Real.cosh (h / 2 * Real.sqrt (-lam)) := by
  let u : ℝ → ℝ := fun x ↦ symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x)
  have hu : IsSymmPosMooreNehariSol p lam h u :=
    isSymmPosMooreNehariSolC0_symmPosSol hp ⟨hh.1.le, hh.2⟩ (hlam.trans (by positivity))
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu.1
  let ah := (1 - h) / 2
  have hah_pos : 0 < ah := by dsimp [ah]; linarith [hh.2]
  have hah_oo : ah ∈ Ioo (0 : ℝ) 1 := ⟨hah_pos, by dsimp [ah]; linarith [hh.1]⟩
  have hah_ab : ah ∈ Icc ((1 - h) / 2) ((1 + h) / 2) := ⟨le_rfl, by dsimp [ah]; linarith [hh.1]⟩
  let uPlus := u (1 / 2)
  let g := linearNegSymmOrbit lam uPlus
  have hg_c1 : ContDiff ℝ 1 g :=
    contDiff_const.mul
      (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have heq_mid := linear_ode_unique_midpoint hp.le hh hu.1.isSol hg_c1
    (linearNegSymmOrbit_second_hasDerivAt hlam uPlus)
    (linearNegSymmOrbit_midpoint lam uPlus).symm
    (by rw [derivWithin_midpoint_eq_zero_of_symm hu.1.isSol.contDiffOn hu.2,
          linearNegSymmOrbit_deriv_midpoint])
  have hu_ah_eq : u ah = uPlus * Real.cosh (h / 2 * Real.sqrt (-lam)) := by
    obtain ⟨hL, _, _, _⟩ := linearNegSymmOrbit_endpoints (uPlus := uPlus) hlam hh.1.le
    exact (heq_mid ah hah_ab).1.trans hL
  obtain ⟨u₀, hu₀_gt_ho, heq_left⟩ := exists_peak_orbit_eqOn_left hp hh hlam hu.1
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀_gt_ho
  let T := nonlinearHalfTime p lam u₀
  obtain ⟨_, ho_mem, _, _, ho2T, _, _, _⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀_pos (Or.inr hu₀_gt_ho)
  have hT_pos : 0 < T := by
    dsimp [T]; rw [nonlinearHalfTime_def]
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀_pos (Or.inr hu₀_gt_ho)
      le_rfl zero_le_one
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun s hs ↦ inv_pos.mpr
      (Real.sqrt_pos.mpr ((mul_pos (nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀_gt_ho))
        (by nlinarith [hs.1, hs.2])).trans_le
        (nonlinearKernel_lb_of_one_lt hp hu₀_pos (Ioo_subset_Icc_self hs))))) zero_lt_one
  have hu_ah_le : u ah ≤ u₀ := heq_left ⟨hah_pos.le, le_rfl⟩ ▸ (ho_mem ah).2
  have hah_lt_2T : ah < 2 * T := by
    by_contra hge; push Not at hge
    have hu_pos_2T : 0 < u (2 * T) := hstr.2.1 (2 * T) ⟨by linarith, hge.trans_lt hah_oo.2⟩
    have hu_eq_0 : u (2 * T) = 0 := (heq_left ⟨by linarith, hge⟩).trans ho2T
    linarith
  let C : ℝ := lam + 2 / (p + 1) * u₀ ^ (p - 1)
  have hC_pos : 0 < C := nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀_gt_ho)
  have hT_ub : T ≤ Real.pi / (2 * Real.sqrt C) := by
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀_pos (Or.inr hu₀_gt_ho)
      le_rfl zero_le_one
    have hdom_i : IntervalIntegrable (fun s ↦ (Real.sqrt C)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹)
        volume 0 1 := intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _
    have hisin : ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ = Real.pi / 2 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        Real.continuous_arcsin.continuousOn
        (fun s hs ↦ by simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hs.1]) hs.2.ne)
        intervalIntegrable_inv_sqrt_one_sub_sq_01
    dsimp [T]; rw [nonlinearHalfTime_def]
    calc ∫ s in (0 : ℝ)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹
        ≤ ∫ s in (0 : ℝ)..1, (Real.sqrt C)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹ := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi hdom_i ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs hmem
          have hlt_s : s < 1 := lt_of_le_of_ne hmem.2 hs
          rw [← mul_inv, ← Real.sqrt_mul hC_pos.le]
          exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC_pos (by nlinarith [hmem.1, hlt_s])))
            (Real.sqrt_le_sqrt (nonlinearKernel_lb_of_one_lt hp hu₀_pos ⟨hmem.1, hlt_s.le⟩))
      _ = Real.pi / (2 * Real.sqrt C) := by rw [intervalIntegral.integral_const_mul, hisin]; ring
  have hsqC_le : Real.sqrt C ≤ 2 * Real.pi / (1 - h) := by
    have hsqC_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC_pos
    have hlt1 : (1 - h) / 4 < Real.pi / (2 * Real.sqrt C) := by dsimp [ah] at hah_lt_2T; linarith
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hlt1
    rw [le_div_iff₀ (sub_pos.mpr hh.2)]; linarith
  have hC_le : C ≤ (2 * Real.pi / (1 - h)) ^ 2 :=
    Real.sq_sqrt hC_pos.le ▸ pow_le_pow_left₀ (Real.sqrt_nonneg C) hsqC_le 2
  have hu₀_pow_le : u₀ ^ (p - 1) ≤ (p + 1) / 2 * (-lam + (2 * Real.pi / (1 - h)) ^ 2) := by
    have hp1 : 0 < p + 1 := by linarith
    dsimp [C] at hC_le
    have hmul : (p + 1) / 2 * (2 / (p + 1) * u₀ ^ (p - 1)) ≤
        (p + 1) / 2 * (-lam + (2 * Real.pi / (1 - h)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hid : (p + 1) / 2 * (2 / (p + 1) * u₀ ^ (p - 1)) = u₀ ^ (p - 1) := by field_simp [hp1.ne']
    rwa [hid] at hmul
  refine ⟨u₀, hu₀_pos, hu₀_pow_le, fun x hx ↦ ?_⟩
  have hch_pos : 0 < Real.cosh (h / 2 * Real.sqrt (-lam)) := Real.cosh_pos _
  change u x ≤ _
  rw [(heq_mid x hx).1]; dsimp only [g]; rw [linearNegSymmOrbit_apply]
  have huPlus_eq : uPlus = u ah / Real.cosh (h / 2 * Real.sqrt (-lam)) := by
    rw [hu_ah_eq, mul_div_cancel_right₀ _ hch_pos.ne']
  rw [huPlus_eq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu_ah_le (Real.cosh_pos _).le) hch_pos.le

/-- Locally uniform convergence to `0` on compact subintervals `[a, b] ⊆ ((1 - h) / 2, (1 + h) / 2)`
for the canonical symmetric positive solution family `symmPosSol p lam h` as `lam → -∞`
(`1 < p`, `h ∈ (0, 1)`). -/
theorem tendstoUniformlyOn_symmPosSol_zero_atBot {p h a b : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hsub : Icc a b ⊆ Ioo ((1 - h) / 2) ((1 + h) / 2)) :
    TendstoUniformlyOn
      (fun lam (x : ℝ) ↦ symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x)) 0 atBot (Icc a b) := by
  have ha_mem : a ∈ Ioo ((1 - h) / 2) ((1 + h) / 2) := hsub ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Ioo ((1 - h) / 2) ((1 + h) / 2) := hsub ⟨hab, le_rfl⟩
  let δ : ℝ := min (a - (1 - h) / 2) ((1 + h) / 2 - b)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ha_mem.1) (sub_pos.mpr hb_mem.2)
  let P₀ : ℝ := (2 * Real.pi / (1 - h)) ^ 2
  have hP₀_nn : 0 ≤ P₀ := sq_nonneg _
  let K : ℝ := 2 * ((p + 1) * (1 + P₀) / 2) ^ (1 / (p - 1))
  let s : ℝ := 2 / (p - 1)
  let B : ℝ → ℝ := fun lam ↦ K * Real.sqrt (-lam) ^ s * Real.exp (-δ * Real.sqrt (-lam))
  have hB_tend : Tendsto B atBot (𝓝 0) := by
    have hsq_top : Tendsto (fun lam : ℝ ↦ Real.sqrt (-lam)) atBot atTop :=
      (tendsto_atTop_atTop.mpr fun M ↦ ⟨max M 0 ^ 2, fun _ hy ↦
        (le_max_left M 0).trans (Real.le_sqrt_of_sq_le hy)⟩).comp tendsto_neg_atBot_atTop
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s δ hδ_pos).comp hsq_top
    simpa [B, Function.comp_def, mul_assoc] using hbase.const_mul K
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_le_atBot (-1 : ℝ), hB_tend.eventually (gt_mem_nhds hε)]
    with lam hlam_le hB_lt x hx
  have hlam : lam < 0 := by linarith
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨u₀, hu₀_pos, hu₀_pow, hmid_ub⟩ := symmPosSol_mid_bound_of_neg_lam hp hh hlam
  have hx_mid : x ∈ Icc ((1 - h) / 2) ((1 + h) / 2) := Ioo_subset_Icc_self (hsub hx)
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh.2, hx_mid.1], by linarith [hh.2, hx_mid.2]⟩
  have hu_nn : 0 ≤ symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x) :=
    (isPosMooreNehariSolC0_symmPosSol hp ⟨hh.1.le, hh.2⟩ (hlam.trans (by positivity))).nonneg hx01
  have hu₀_bound : u₀ ≤ ((p + 1) * (1 + P₀) / 2) ^ (1 / (p - 1)) * Real.sqrt (-lam) ^ s := by
    have hrhs_le : (p + 1) / 2 * (-lam + P₀) ≤ (p + 1) * (1 + P₀) / 2 * (-lam) := by
      have hid : (p + 1) * (1 + P₀) / 2 * (-lam) - (p + 1) / 2 * (-lam + P₀) =
          (p + 1) / 2 * P₀ * (-lam - 1) := by ring
      have hnn : 0 ≤ (p + 1) / 2 * P₀ * (-lam - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hpow_le : u₀ ^ (p - 1) ≤ (p + 1) * (1 + P₀) / 2 * (-lam) := hu₀_pow.trans hrhs_le
    have hexp_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hu₀_pos.le _) hpow_le hexp_pos.le
    rw [← Real.rpow_mul hu₀_pos.le, mul_one_div_cancel (sub_pos.mpr hp).ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg (mul_nonneg hp1.le (by linarith)) zero_le_two)
        (neg_nonneg.mpr hlam.le)] at hr
    have hsq_pow : Real.sqrt (-lam) ^ s = (-lam) ^ (1 / (p - 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (neg_nonneg.mpr hlam.le)]
      congr 1; dsimp [s]; ring
    rwa [← hsq_pow] at hr
  have hcosh_ratio : Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) /
      Real.cosh (h / 2 * Real.sqrt (-lam)) ≤ 2 * Real.exp (-δ * Real.sqrt (-lam)) := by
    have hsq_nn : 0 ≤ Real.sqrt (-lam) := Real.sqrt_nonneg _
    have habs_x : |x - 1 / 2| ≤ h / 2 - δ := by
      rw [abs_le]
      exact ⟨by linarith [hx.1, min_le_left (a - (1 - h) / 2) ((1 + h) / 2 - b)],
        by linarith [hx.2, min_le_right (a - (1 - h) / 2) ((1 + h) / 2 - b)]⟩
    let A := Real.sqrt (-lam) * |x - 1 / 2|
    let C := h / 2 * Real.sqrt (-lam)
    have hA_nn : 0 ≤ A := mul_nonneg hsq_nn (abs_nonneg _)
    have hAC : A ≤ C - δ * Real.sqrt (-lam) := by
      have hm := mul_le_mul_of_nonneg_left habs_x hsq_nn; dsimp [A, C]; linarith
    have hcosh_A : Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) ≤ Real.exp A := by
      have hch_abs : Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) = Real.cosh A := by
        dsimp [A]
        rcases le_total 0 (x - 1 / 2) with hnn | hnp
        · rw [abs_of_nonneg hnn]
        · rw [abs_of_nonpos hnp, mul_neg, Real.cosh_neg]
      rw [hch_abs, Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -A ≤ A)]
    have hcosh_C : Real.exp C / 2 ≤ Real.cosh C := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-C)]
    rw [div_le_iff₀ (Real.cosh_pos C)]
    calc Real.cosh (Real.sqrt (-lam) * (x - 1 / 2))
        ≤ Real.exp A := hcosh_A
      _ ≤ Real.exp (C - δ * Real.sqrt (-lam)) := Real.exp_le_exp.mpr hAC
      _ = 2 * Real.exp (-δ * Real.sqrt (-lam)) * (Real.exp C / 2) := by
          rw [show C - δ * Real.sqrt (-lam) = C + (-δ * Real.sqrt (-lam)) by ring, Real.exp_add]
          ring
      _ ≤ 2 * Real.exp (-δ * Real.sqrt (-lam)) * Real.cosh C :=
          mul_le_mul_of_nonneg_left hcosh_C (by positivity)
  have hval_le : symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x) ≤ B lam := by
    calc symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x)
        ≤ u₀ * (Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) /
            Real.cosh (h / 2 * Real.sqrt (-lam))) := by
          simpa [mul_div_assoc] using hmid_ub x hx_mid
      _ ≤ (((p + 1) * (1 + P₀) / 2) ^ (1 / (p - 1)) * Real.sqrt (-lam) ^ s) *
            (2 * Real.exp (-δ * Real.sqrt (-lam))) :=
          mul_le_mul hu₀_bound hcosh_ratio (by positivity) (by positivity)
      _ = B lam := by dsimp [B, K]; ring
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg hu_nn]
  exact hval_le.trans_lt hB_lt

/-- Explicit `[Nontrivial]` positive and negative witnesses for `symmPosSol`: at
`(p, lam, h) = (2, 0, 1 / 2)` the solution is strictly positive at `1 / 2` (hence nonzero), whereas
at `lam = π²` it vanishes identically. -/
theorem exists_symmPosSol_witnesses :
    symmPosSol 2 0 (1 / 2) ≠ 0 ∧ symmPosSol 2 (Real.pi ^ 2) (1 / 2) = 0 := by
  refine ⟨fun h0 ↦ ?_, symmPosSol_of_ge_pi_sq le_rfl⟩
  have hpos := symmPosSol_pos_on_Ioo (p := 2) (lam := 0) (h := 1 / 2) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by positivity) (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [h0, ContinuousMap.zero_apply] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2505_00431

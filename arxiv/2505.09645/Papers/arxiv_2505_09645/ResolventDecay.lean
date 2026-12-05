module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_09645.AltDigammaDefs
public import Papers.arxiv_2505_09645.VolterraResolvent

import PaperLib.Analysis.MellinTransform.Inversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Decay of the Volterra Resolvent and the Volterra--Mellin Transfer Theorem

This module formalizes Sections 2.4--2.5
of Benoit Cloitre's *On the Orthorecursive Expansion of Unity* (`arXiv:2505.09645`), entirely within
`namespace Papers.arxiv_2505_09645`:
1. **Resolvent decay**: if `g^*(z)`
   has no zeros in `Re(z) < α₁` (`α₁ > 0`), subtracting the pole-regularized comparison kernel
   `(1 / 2) y^{-(α₁ + 1)} 1_{[1, ∞)}(y)` removes the simple pole of `1 - 1 / g^*(-s)` at `s = 0`
   while preserving `O(|s|⁻²)` vertical decay. Mellin inversion and vertical contour shifting
   (`MeasureTheory.mellinInv_eq_of_differentiableOn_strip`) yield `R(y) = O_ε(y^{-α₁ + ε})` for
   every `ε > 0`.
2. **Volterra--Mellin transfer**: for
   `A_g(x) = κ x^{-β} + O(x^{-c})` (`β > 0`, `c ∈ ℝ`) and `λ := min(c, α₁)`, resolvent inversion
   `A = A_g - A_g ⋆ R` yields `A(x) = (κ / g^*(β)) x^{-β} + O_ε(x^{-λ + ε})` when `β < α₁` and
   `A(x) = O_ε(x^{-λ + ε})` when `β ≥ α₁`.

## Main declarations

- `Papers.arxiv_2505_09645.one_sub_inv_orthorecursiveMellin_neg_zero`,
  `Papers.arxiv_2505_09645.analyticAt_one_sub_inv_orthorecursiveMellin_neg_zero`: unconditional
  origin regularity `\widetilde{R}(0) = 1 / 2`.
- `Papers.arxiv_2505_09645.analyticOnNhd_inv_orthorecursiveMellin_of_zeroFree`: holomorphy of
  `1 / g^*(z)` across simple poles on `Re(z) < α₁`.
- `Papers.arxiv_2505_09645.volterraResolvent_isBigO_rpow`: resolvent decay
  `\label{thm:resolvent_decay}`.
- `Papers.arxiv_2505_09645.halfLineMellin_volterraResolvent_eq_of_zeroFree`: analytic continuation
  `\widetilde{R}(s) = 1 - 1 / g^*(-s)` to `Re(s) > -α₁`.
- `Papers.arxiv_2505_09645.partialSumStep_transfer_of_lt`,
  `partialSumStep_transfer_of_ge`, `partialSumStep_transfer`: Volterra--Mellin transfer theorem
  `\label{thm:transfer}`.

## Source correspondence

- Section 2.1 / 2.4: `one_sub_inv_orthorecursiveMellin_neg_zero`,
  `analyticAt_one_sub_inv_orthorecursiveMellin_neg_zero`.
- Section 2.4:
  `volterraResolvent_isBigO_rpow`.
- Section 2.5:
  `partialSumStep_transfer_of_lt`, `partialSumStep_transfer_of_ge`, `partialSumStep_transfer`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_09645

/-! ### 1. Analyticity and vertical decay of `1 - 1 / g^*(-s)` -/

/-- Unconditional origin value `\widetilde{R}(0) = 1 - 1 / g^*(0) = 1 / 2`. -/
theorem one_sub_inv_orthorecursiveMellin_neg_zero :
    (1 : ℂ) - 1 / orthorecursiveMellin (-0) = 1 / 2 := by
  rw [neg_zero, orthorecursiveMellin_zero]
  norm_num

/-- Unconditional regularity at `s = 0`: `s ↦ 1 - 1 / g^*(-s)` is complex
analytic in a neighborhood of the origin. -/
@[fun_prop]
theorem analyticAt_one_sub_inv_orthorecursiveMellin_neg_zero :
    AnalyticAt ℂ (fun s : ℂ ↦ 1 - 1 / orthorecursiveMellin (-s)) 0 := by
  have hg_an : AnalyticAt ℂ (fun s : ℂ ↦ orthorecursiveMellin (-s)) 0 := by
    refine (analyticAt_orthorecursiveMellin fun n h0 ↦ ?_).comp_of_eq analyticAt_id.neg rfl
    have hre := congrArg Complex.re h0
    simp only [neg_zero, zero_re, add_re, natCast_re, one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine analyticAt_const.sub (analyticAt_const.div hg_an ?_)
  rw [neg_zero, orthorecursiveMellin_zero]
  norm_num

private theorem differentiableOn_one_sub_inv_orthorecursiveMellin_neg {α₁ : ℝ}
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet) :
    DifferentiableOn ℂ (fun s : ℂ ↦ 1 - 1 / orthorecursiveMellin (-s)) {s : ℂ | -α₁ < s.re} := by
  intro s hs
  have hre : (-s).re < α₁ := by simp at hs ⊢; linarith
  by_cases hpole : ∃ n : ℕ, -s = (n : ℂ) + 1
  · rcases hpole with ⟨n, hn⟩
    let z₀ : ℂ := (n : ℂ) + 1
    have hnf0 := meromorphicNFOn_orthorecursiveMellin (Set.mem_univ z₀)
    have hord0 : meromorphicOrderAt orthorecursiveMellin z₀ = (-1 : ℤ) :=
      meromorphicOrderAt_orthorecursiveMellin_nat_add_one n
    obtain ⟨g, hg_an, hg_ne, hev⟩ :=
      (meromorphicOrderAt_eq_int_iff hnf0.meromorphicAt).mp hord0
    have hloc : (fun w : ℂ ↦ 1 - 1 / orthorecursiveMellin (-w)) =ᶠ[𝓝 s]
        fun w : ℂ ↦ 1 - (-w - z₀) / g (-w) := by
      have hev' : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → orthorecursiveMellin z = (z - z₀) ^ (-1 : ℤ) • g z :=
        eventually_nhdsWithin_iff.mp hev
      have hneg_tendsto : Tendsto Neg.neg (𝓝 s) (𝓝 z₀) := by
        rw [show z₀ = -s from hn.symm]; exact continuous_neg.continuousAt
      filter_upwards [hneg_tendsto.eventually hev'] with w hw
      by_cases hws : w = s
      · subst hws
        rw [hn, show z₀ - z₀ = 0 by ring, zero_div, sub_zero, orthorecursiveMellin_nat_add_one,
          div_zero, sub_zero]
      · have hwz : -w ≠ z₀ := fun h ↦ hws (neg_injective (h.trans hn.symm))
        rw [hw hwz, zpow_neg_one, smul_eq_mul, one_div, mul_inv, inv_inv, ← div_eq_mul_inv]
    have han_loc : AnalyticAt ℂ (fun w : ℂ ↦ 1 - (-w - z₀) / g (-w)) s :=
      analyticAt_const.sub (((analyticAt_id.neg.sub analyticAt_const).div
        (hg_an.comp_of_eq analyticAt_id.neg hn) (by rwa [hn])))
    exact (han_loc.congr hloc.symm).differentiableAt.differentiableWithinAt
  · push Not at hpole
    have han0 : AnalyticAt ℂ (fun w : ℂ ↦ orthorecursiveMellin (-w)) s :=
      (analyticAt_orthorecursiveMellin hpole).comp_of_eq analyticAt_id.neg rfl
    have hne0 : orthorecursiveMellin (-s) ≠ 0 := fun hz0 ↦
      hzero (-s) hre (mem_orthorecursiveZeroSet_iff.mpr ⟨hpole, hz0⟩)
    exact (analyticAt_const.sub
      (analyticAt_const.div han0 hne0)).differentiableAt.differentiableWithinAt

/-- When `g^*(z)` has no genuine zeros in `{Re(z) < α₁}`, its meromorphic reciprocal
`z ↦ 1 / g^*(z)` is complex-analytic on the entire open half-plane `{Re(z) < α₁}` (vanishing at any
simple pole `z = n + 1 < α₁`). -/
theorem analyticOnNhd_inv_orthorecursiveMellin_of_zeroFree {α₁ : ℝ}
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 / orthorecursiveMellin z) {z : ℂ | z.re < α₁} := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / orthorecursiveMellin z) {z : ℂ | z.re < α₁} := by
    have hsub := (differentiableOn_const (1 : ℂ) (s := {z : ℂ | z.re < α₁})).sub
      ((differentiableOn_one_sub_inv_orthorecursiveMellin_neg hzero).comp
        (differentiable_neg.differentiableOn (s := {z : ℂ | z.re < α₁}))
        fun z (hz : z.re < α₁) ↦ by simp; linarith)
    exact hsub.congr fun z _ ↦ by simp
  exact hdiff.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const)

private theorem one_sub_inv_orthorecursiveMellin_neg_sub_asymp_isBigO (α₁ σ₁ σ₂ : ℝ) :
    (fun s : ℂ ↦ (1 - 1 / orthorecursiveMellin (-s)) - 1 / (2 * (s + (α₁ : ℂ) + 1)))
      =O[Filter.cocompact ℂ ⊓ Filter.principal {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂}]
        (fun s : ℂ ↦ ‖s‖ ^ (-2 : ℝ)) := by
  have h1 := orthorecursiveMellin_neg_sub_asymp_isBigO σ₁ σ₂
  let F := Filter.cocompact ℂ ⊓ Filter.principal {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂}
  have hnorm_top : Tendsto (fun s : ℂ ↦ ‖s‖) F atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have hnum : ‖(α₁ : ℂ) + 1‖ ≤ |α₁| + 1 :=
    (norm_add_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs, norm_one])
  have h2 : (fun s : ℂ ↦ 1 / (2 * s) - 1 / (2 * (s + (α₁ : ℂ) + 1)))
      =O[F] (fun s : ℂ ↦ ‖s‖ ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound (|α₁| + 1) ?_
    filter_upwards [hnorm_top.eventually_gt_atTop (2 * (|α₁| + 1) + 2)] with s hs
    have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith [abs_nonneg α₁])
    have hsα : s + (α₁ : ℂ) + 1 ≠ 0 := fun h ↦ by
      have htri := norm_sub_norm_le s (-((α₁ : ℂ) + 1))
      rw [show s - -((α₁ : ℂ) + 1) = s + (α₁ : ℂ) + 1 by ring, h, norm_zero, norm_neg] at htri
      linarith [hnum, abs_nonneg α₁]
    have halg : 1 / (2 * s) - 1 / (2 * (s + (α₁ : ℂ) + 1)) =
        ((α₁ : ℂ) + 1) / (2 * s * (s + (α₁ : ℂ) + 1)) := by field_simp [hs0, hsα]; ring
    rw [halg, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg s) _),
      Real.rpow_neg (norm_nonneg s), Real.rpow_two, ← div_eq_mul_inv]
    have hlow : ‖s‖ / 2 ≤ ‖s + (α₁ : ℂ) + 1‖ := by
      have htri := norm_sub_norm_le s (-((α₁ : ℂ) + 1))
      rw [show s - -((α₁ : ℂ) + 1) = s + (α₁ : ℂ) + 1 by ring, norm_neg] at htri
      linarith [hnum]
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hden : ‖s‖ ^ 2 ≤ 2 * ‖s‖ * ‖s + (α₁ : ℂ) + 1‖ := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  obtain ⟨C₁, hC₁⟩ := h1.bound
  have h1' : (fun s : ℂ ↦ (1 - 1 / orthorecursiveMellin (-s)) - 1 / (2 * s))
      =O[F] (fun s : ℂ ↦ ‖s‖ ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound (2 * C₁ + 1) ?_
    filter_upwards [hC₁, hnorm_top.eventually_gt_atTop (max (2 * C₁ + 2) 2)] with s hs1 hs_norm
    have h1_lt : ‖orthorecursiveMellin (-s) - (1 + 1 / (2 * s))‖ ≤ C₁ / ‖s‖ ^ 2 := by
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg s) _),
        Real.rpow_neg (norm_nonneg s), Real.rpow_two, div_eq_mul_inv] using hs1
    have hs_pos : 0 < ‖s‖ := by linarith [le_max_right (2 * C₁ + 2) (2 : ℝ)]
    have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
    have hC1_nn : 0 ≤ C₁ := by
      have : 0 ≤ C₁ / ‖s‖ ^ 2 := (norm_nonneg _).trans h1_lt
      exact (div_nonneg_iff.mp this).elim And.left fun h ↦ by linarith [sq_pos_of_pos hs_pos]
    have h2s_le : ‖1 / (2 * s)‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, norm_one,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_max_right (2 * C₁ + 2) (2 : ℝ)]
    have herr_le : C₁ / ‖s‖ ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by norm_num)]
      nlinarith [le_max_left (2 * C₁ + 2) (2 : ℝ), le_max_right (2 * C₁ + 2) (2 : ℝ)]
    have hg_ge : 1 / 2 ≤ ‖orthorecursiveMellin (-s)‖ := by
      have htri := norm_sub_norm_le (1 + 1 / (2 * s)) (1 + 1 / (2 * s) - orthorecursiveMellin (-s))
      rw [sub_sub_cancel, norm_sub_rev] at htri
      have htri2 := norm_sub_norm_le (1 : ℂ) (-(1 / (2 * s)))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri2
      linarith
    have hg_ne : orthorecursiveMellin (-s) ≠ 0 := norm_pos_iff.mp (by linarith)
    have h2sg_ge : ‖s‖ ≤ ‖2 * s * orthorecursiveMellin (-s)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      nlinarith
    have h1g_le : ‖1 - orthorecursiveMellin (-s)‖ ≤ 1 / ‖s‖ := by
      have htri := norm_sub_norm_le (1 - orthorecursiveMellin (-s))
        (-(orthorecursiveMellin (-s) - (1 + 1 / (2 * s))))
      rw [norm_neg, show (1 - orthorecursiveMellin (-s)) -
        -(orthorecursiveMellin (-s) - (1 + 1 / (2 * s))) = -(1 / (2 * s)) by ring, norm_neg] at htri
      have h2s_eq : ‖1 / (2 * s)‖ = 1 / (2 * ‖s‖) := by
        rw [norm_div, norm_mul, Complex.norm_ofNat, norm_one]
      have hC1_le : C₁ / ‖s‖ ^ 2 ≤ 1 / (2 * ‖s‖) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by positivity)]
        nlinarith [le_max_left (2 * C₁ + 2) (2 : ℝ)]
      have hhalf : 1 / (2 * ‖s‖) + 1 / (2 * ‖s‖) = 1 / ‖s‖ := by ring
      linarith
    have halg : (1 - 1 / orthorecursiveMellin (-s)) - 1 / (2 * s) =
        (orthorecursiveMellin (-s) - (1 + 1 / (2 * s))) / orthorecursiveMellin (-s) +
          (1 - orthorecursiveMellin (-s)) / (2 * s * orthorecursiveMellin (-s)) := by
      field_simp [hg_ne, hs0]; ring
    rw [halg, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg s) _),
      Real.rpow_neg (norm_nonneg s), Real.rpow_two, ← div_eq_mul_inv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div]
    have ht1 : ‖orthorecursiveMellin (-s) - (1 + 1 / (2 * s))‖ / ‖orthorecursiveMellin (-s)‖ ≤
        2 * C₁ / ‖s‖ ^ 2 := by
      calc ‖orthorecursiveMellin (-s) - (1 + 1 / (2 * s))‖ / ‖orthorecursiveMellin (-s)‖
          ≤ (C₁ / ‖s‖ ^ 2) / (1 / 2) := div_le_div₀ (by positivity) h1_lt (by norm_num) hg_ge
        _ = 2 * C₁ / ‖s‖ ^ 2 := by ring
    have ht2 : ‖1 - orthorecursiveMellin (-s)‖ / ‖2 * s * orthorecursiveMellin (-s)‖ ≤
        1 / ‖s‖ ^ 2 := by
      calc ‖1 - orthorecursiveMellin (-s)‖ / ‖2 * s * orthorecursiveMellin (-s)‖
          ≤ (1 / ‖s‖) / ‖s‖ := div_le_div₀ (by positivity) h1g_le hs_pos h2sg_ge
        _ = 1 / ‖s‖ ^ 2 := by ring
    calc ‖orthorecursiveMellin (-s) - (1 + 1 / (2 * s))‖ / ‖orthorecursiveMellin (-s)‖ +
          ‖1 - orthorecursiveMellin (-s)‖ / ‖2 * s * orthorecursiveMellin (-s)‖
        ≤ 2 * C₁ / ‖s‖ ^ 2 + 1 / ‖s‖ ^ 2 := add_le_add ht1 ht2
      _ = (2 * C₁ + 1) / ‖s‖ ^ 2 := by ring
  exact (h1'.add h2).congr'
    (Eventually.of_forall fun s ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-! ### 2. Decay of the Volterra resolvent -/

private theorem verticalIntegrable_of_continuousOn_of_isBigO_norm_rpow_neg_two
    {φ : ℂ → ℂ} {σ : ℝ} (hcont : ContinuousOn φ {s : ℂ | s.re = σ})
    (hbig : φ =O[Filter.cocompact ℂ ⊓ Filter.principal {s : ℂ | σ ≤ s.re ∧ s.re ≤ σ}]
      (fun s : ℂ ↦ ‖s‖ ^ (-2 : ℝ))) :
    Complex.VerticalIntegrable φ σ := by
  rw [Complex.VerticalIntegrable]
  have hline_cont : Continuous (fun t : ℝ ↦ φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    hcont.comp_continuous (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      fun t ↦ by simp
  obtain ⟨C, hC⟩ := hbig.bound
  rw [eventually_inf_principal, Filter.hasBasis_cocompact.eventually_iff] at hC
  obtain ⟨K, hK_comp, hK⟩ := hC
  obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  let R' : ℝ := max (max R 1) 0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hline_cont.continuousOn (s := Set.Icc (-R') R'))
  let M : ℝ := max (max (|C| + 1) (|B| + 1)) (R' + 1)
  have hM1 : 1 ≤ M := by
    have : 1 ≤ R' + 1 := by dsimp [R']; linarith [le_max_right R (1 : ℝ), le_max_left (max R 1) 0]
    exact this.trans (le_max_right _ _)
  have hint_dom : Integrable (fun t : ℝ ↦ M ^ 3 / (1 + t ^ 2)) volume :=
    (integrable_inv_one_add_sq.const_mul (M ^ 3)).congr (Eventually.of_forall fun t ↦ by ring)
  refine hint_dom.mono' hline_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have ht_le : |t| ≤ ‖s‖ := by
    have : s.im = t := by simp [s]
    rw [← this]; exact Complex.abs_im_le_norm s
  by_cases htR : R' < |t|
  · have hs_gt : R < ‖s‖ := by
      have : R ≤ R' := (le_max_left R 1).trans (le_max_left _ _)
      linarith
    have hnotK : s ∈ Kᶜ := fun hsK ↦ absurd (hKR hsK) (by simp [not_le.mpr hs_gt])
    have hbd := hK hnotK ⟨hs_re.ge, hs_re.le⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg s) _),
      Real.rpow_neg (norm_nonneg s), Real.rpow_two, ← div_eq_mul_inv] at hbd
    have hden : 1 + t ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
      have h1 : 1 ≤ |t| ^ 2 := one_le_pow₀ (by
        have : 1 ≤ R' := (le_max_right R 1).trans (le_max_left _ _)
        linarith)
      rw [sq_abs] at h1
      have h2 : t ^ 2 ≤ ‖s‖ ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht_le 2
      linarith
    have hC_le : C ≤ M ^ 3 / 2 := by
      have hCM : |C| + 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have h2M : 2 * (M - 1) ≤ M ^ 3 := by
        have hsq : 2 * (M - 1) ≤ M ^ 2 := by nlinarith
        calc 2 * (M - 1) ≤ M ^ 2 := hsq
          _ = M ^ 2 * 1 := by ring
          _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_left hM1 (sq_nonneg M)
          _ = M ^ 3 := by ring
      linarith [le_abs_self C]
    calc ‖φ s‖ ≤ C / ‖s‖ ^ 2 := hbd
      _ ≤ (M ^ 3 / 2) / ((1 + t ^ 2) / 2) :=
          div_le_div₀ (by positivity) hC_le (by positivity) (by linarith)
      _ = M ^ 3 / (1 + t ^ 2) := by field_simp
  · push Not at htR
    have ht_mem : t ∈ Set.Icc (-R') R' := abs_le.mp htR
    have h1t : 1 + t ^ 2 ≤ M ^ 2 := by
      have htM : |t| ≤ M :=
        htR.trans (by linarith [le_max_right (max (|C| + 1) (|B| + 1)) (R' + 1)])
      have hsq : t ^ 2 ≤ |t| * M := by
        rw [← sq_abs t, sq]; exact mul_le_mul_of_nonneg_left htM (abs_nonneg _)
      have : |t| * M ≤ R' * M := mul_le_mul_of_nonneg_right htR (by positivity)
      have hRM : R' + 1 ≤ M := le_max_right _ _
      nlinarith [le_max_left (max R 1) (0 : ℝ), le_max_right R (1 : ℝ)]
    have hBM : ‖φ s‖ ≤ M :=
      (hB t ht_mem).trans ((le_abs_self _).trans ((by linarith : |B| ≤ |B| + 1).trans
        ((le_max_right _ _).trans (le_max_left _ _))))
    rw [le_div_iff₀ (by positivity)]
    calc ‖φ s‖ * (1 + t ^ 2) ≤ M * M ^ 2 :=
          mul_le_mul hBM h1t (by positivity) (by positivity)
      _ = M ^ 3 := by ring

/-- **Resolvent decay**: if
`g^*(z)` has no genuine zeros in `Re(z) < α₁` (`α₁ > 0`), then for every `ε > 0`,
`R(y) = O_ε(y^{-α₁ + ε})` as `y → ∞`. -/
theorem volterraResolvent_isBigO_rpow {α₁ ε : ℝ} (hα₁ : 0 < α₁)
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet) (hε : 0 < ε) :
    volterraResolvent =O[atTop] fun y : ℝ ↦ y ^ (-α₁ + ε) := by
  let η : ℝ := min (ε / 2) (α₁ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hα₁)
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hη_lt_α : η < α₁ := (min_le_right _ _).trans_lt (half_lt_self hα₁)
  let Φ : ℂ → ℂ := fun s ↦
    (1 - 1 / orthorecursiveMellin (-s)) - 1 / (2 * (s + (α₁ : ℂ) + 1))
  have hΦ_diff : DifferentiableOn ℂ Φ {s : ℂ | -α₁ < s.re} := by
    refine (differentiableOn_one_sub_inv_orthorecursiveMellin_neg hzero).sub ?_
    have hden : DifferentiableOn ℂ (fun s : ℂ ↦ 2 * (s + (α₁ : ℂ) + 1)) {s : ℂ | -α₁ < s.re} :=
      ((differentiableOn_id.add (differentiableOn_const ((α₁ : ℂ) + 1))).const_mul 2).congr
        fun _ _ ↦ by simp only [Pi.add_apply, id_eq]; ring
    refine DifferentiableOn.div (differentiableOn_const 1) hden fun s hs ↦ ?_
    have hre : 0 < (s + (α₁ : ℂ) + 1).re := by simp at hs ⊢; linarith
    exact mul_ne_zero two_ne_zero fun h ↦ by simp [h] at hre
  let Ψ : ℂ → ℂ := fun w ↦ Φ (-w)
  have hΨ_diff : DifferentiableOn ℂ Ψ {w : ℂ | w.re < α₁} :=
    hΦ_diff.comp differentiable_neg.differentiableOn fun w hw ↦ by simp at hw ⊢; linarith
  have hΨ_big (σ₁ σ₂ : ℝ) :
      Ψ =O[Filter.cocompact ℂ ⊓ Filter.principal {w : ℂ | σ₁ ≤ w.re ∧ w.re ≤ σ₂}]
        (fun w : ℂ ↦ ‖w‖ ^ (-2 : ℝ)) := by
    have hcomp : Tendsto Neg.neg
        (Filter.cocompact ℂ ⊓ Filter.principal {w : ℂ | σ₁ ≤ w.re ∧ w.re ≤ σ₂})
        (Filter.cocompact ℂ ⊓ Filter.principal {s : ℂ | -σ₂ ≤ s.re ∧ s.re ≤ -σ₁}) := by
      refine tendsto_inf.mpr ⟨?_, ?_⟩
      · refine (Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun K hK ↦ ?_).mono_left inf_le_left
        exact Filter.hasBasis_cocompact.eventually_iff.mpr
          ⟨Neg.neg ⁻¹' K, (Homeomorph.neg ℂ).isClosedEmbedding.isCompact_preimage hK,
            fun _ h ↦ h⟩
      · rw [Filter.tendsto_principal, Filter.eventually_inf_principal]
        filter_upwards with w hw
        simp; constructor <;> linarith [hw.1, hw.2]
    exact ((one_sub_inv_orthorecursiveMellin_neg_sub_asymp_isBigO α₁ (-σ₂) (-σ₁)).comp_tendsto
      hcomp).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ by simp [norm_neg])
  have hΨ_vert (σ : ℝ) (hσ : σ < α₁) : Complex.VerticalIntegrable Ψ σ :=
    verticalIntegrable_of_continuousOn_of_isBigO_norm_rpow_neg_two
      (hΨ_diff.continuousOn.mono fun w hw ↦ by simp at hw ⊢; linarith) (hΨ_big σ σ)
  have hΨ_decay (σ₁ σ₂ : ℝ) (hσ₂ : σ₂ < α₁) (δ : ℝ) (hδ : 0 < δ) :
      ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Set.Icc σ₁ σ₂,
        ‖Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ δ := by
    obtain ⟨C, hC⟩ := (hΨ_big σ₁ σ₂).bound
    rw [eventually_inf_principal, Filter.hasBasis_cocompact.eventually_iff] at hC
    obtain ⟨K, hK_comp, hK⟩ := hC
    obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
    let T₀ : ℝ := max (max (R + 1) 1) (Real.sqrt (|C| / δ + 1))
    refine ⟨T₀, fun t ht σ hσ ↦ ?_⟩
    let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hw_re : w.re = σ := by simp [w]
    have ht_le : |t| ≤ ‖w‖ := by
      have : w.im = t := by simp [w]
      rw [← this]; exact Complex.abs_im_le_norm w
    have hR1_le : R + 1 ≤ ‖w‖ :=
      ((le_max_left (R + 1) 1).trans (le_max_left _ _)).trans (ht.trans ht_le)
    have hw_gt : R < ‖w‖ := by linarith
    have hnotK : w ∈ Kᶜ := fun hwK ↦ absurd (hKR hwK) (by simp [not_le.mpr hw_gt])
    have hbd := hK hnotK ⟨hw_re ▸ hσ.1, hw_re ▸ hσ.2⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _),
      Real.rpow_neg (norm_nonneg w), Real.rpow_two, ← div_eq_mul_inv] at hbd
    have hsq : |C| / δ + 1 ≤ ‖w‖ ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (|C| / δ + 1) := Real.sqrt_nonneg _
      have h1 : Real.sqrt (|C| / δ + 1) ≤ ‖w‖ := (le_max_right _ _).trans (ht.trans ht_le)
      have hnonneg : 0 ≤ |C| / δ + 1 := by linarith [div_nonneg (abs_nonneg C) hδ.le]
      calc |C| / δ + 1 = Real.sqrt (|C| / δ + 1) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ h0 h1 2
    have hw1 : 1 ≤ ‖w‖ :=
      ((le_max_right (R + 1) 1).trans (le_max_left _ _)).trans (ht.trans ht_le)
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (by linarith)
    calc ‖Ψ w‖ ≤ C / ‖w‖ ^ 2 := hbd
      _ ≤ |C| / ‖w‖ ^ 2 := div_le_div_of_nonneg_right (le_abs_self C) hw_pos.le
      _ ≤ δ := by
          rw [div_le_iff₀ hw_pos, mul_comm δ, ← div_le_iff₀ hδ]
          linarith
  let H : ℝ → ℂ := fun y ↦
    if y < 1 then 0 else volterraResolvent y - (1 / 2 : ℂ) * (y : ℂ) ^ (-(α₁ : ℂ) - 1)
  have hH_mellin : ∀ y > 1, H y = mellinInv (-2 : ℝ) Ψ y := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hH_cont : ContinuousAt H y := by
      have heq : H =ᶠ[𝓝 y]
          fun t : ℝ ↦ volterraResolvent t - (1 / 2 : ℂ) * (t : ℂ) ^ (-(α₁ : ℂ) - 1) := by
        filter_upwards [Ioi_mem_nhds hy] with t ht
        simp [H, not_lt.mpr (le_of_lt ht)]
      refine ContinuousAt.congr ?_ heq.symm
      exact (continuousOn_volterraResolvent.continuousAt (Ici_mem_nhds hy)).sub
        (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const y _ (Or.inr hy0.ne')))
    have hH_conv : MellinConvergent H ((-2 : ℝ) : ℂ) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (((-2 : ℝ) : ℂ) - 1) • H t)
          (volume.restrict (Set.Ioi 0)) := by
        have hH_eq_exp : H = fun t : ℝ ↦ if t < 1 then 0 else
            volterraResolvent t -
              (1 / 2 : ℂ) * Complex.exp (Complex.log (t : ℂ) * (-(α₁ : ℂ) - 1)) := by
          ext t; by_cases ht : t < 1
          · simp [H, ht]
          · push Not at ht
            have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
            simp [H, not_lt.mpr ht, Complex.cpow_def_of_ne_zero htc]
        have hmeasH : Measurable H := by
          rw [hH_eq_exp]
          exact Measurable.ite measurableSet_Iio measurable_const
            (measurable_volterraResolvent.sub (measurable_const.mul
              (Complex.measurable_exp.comp
                ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
                  measurable_const))))
        exact ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
          Complex.ofReal_mem_slitPlane.mpr (Set.mem_Ioi.mp ht)).aestronglyMeasurable
          measurableSet_Ioi).smul hmeasH.aestronglyMeasurable
      have hae : (fun t : ℝ ↦ (t : ℂ) ^ (((-2 : ℝ) : ℂ) - 1) • H t) =ᵐ[volume.restrict (Set.Ioi 0)]
          ((Set.Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-3 : ℂ) • H t)) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t hne _
        rcases lt_trichotomy t 1 with ht1 | rfl | ht1
        · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr ht1.le)]
          dsimp [H]; simp [ht1]
        · exact absurd rfl hne
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht1)]; congr 2; norm_num
      rw [MellinConvergent, integrableOn_congr_fun_ae hae,
        integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
      refine
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 3).mono'
        ((hmeas.congr (Eventually.of_forall fun t ↦ by norm_num)).mono_set
          (Set.Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have hnot : ¬ t < 1 := not_lt.mpr ht1
      dsimp only [H]; simp only [hnot, ↓reduceIte, smul_eq_mul]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre3 : (-3 : ℂ).re = -3 := by simp
      rw [hre3]
      have hH_bd : ‖volterraResolvent t - (1 / 2 : ℂ) * (t : ℂ) ^ (-(α₁ : ℂ) - 1)‖ ≤ 3 * t := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        have hreα : (-(α₁ : ℂ) - 1).re = -α₁ - 1 := by simp
        rw [hreα]
        have hrp : t ^ (-α₁ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
        linarith [norm_volterraResolvent_le_two_mul ht1]
      calc t ^ (-3 : ℝ) * ‖volterraResolvent t - (1 / 2 : ℂ) * (t : ℂ) ^ (-(α₁ : ℂ) - 1)‖
          ≤ t ^ (-3 : ℝ) * (3 * t) := by gcongr
        _ = 3 * (t ^ (-3 : ℝ) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 3 * t ^ (-2 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hmellin_line : ∀ t : ℝ, mellin H (((-2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        Ψ (((-2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      intro t
      let s : ℂ := -(((-2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      have hs_re : 1 < s.re := by simp [s]
      have hs0 : 0 < s.re + α₁ + 1 := by linarith
      have hH_eq : mellin H (-s) = halfLineMellin H s :=
        (halfLineMellin_eq_mellin_neg (fun _ hy ↦ by simp [H, hy.2]) s).symm
      have h1 : halfLineMellin H s = halfLineMellin volterraResolvent s -
          (1 / 2 : ℂ) * ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s - (α₁ : ℂ) - 2) := by
        rw [halfLineMellin_def, halfLineMellin_def, integral_Ici_eq_integral_Ioi,
          integral_Ici_eq_integral_Ioi]
        have hintR : IntegrableOn (fun u : ℝ ↦ volterraResolvent u * (u : ℂ) ^ (-s - 1))
            (Set.Ioi 1) := by
          refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul
            2).mono'
            (((continuousOn_volterraResolvent.mono Set.Ioi_subset_Ici_self).mul
              (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hu ↦
                Complex.ofReal_mem_slitPlane.mpr
                  (by linarith [Set.mem_Ioi.mp hu]))).aestronglyMeasurable
              measurableSet_Ioi)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
          have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
          have hre : (-s - 1).re = -s.re - 1 := by simp
          rw [hre]
          calc ‖volterraResolvent u‖ * u ^ (-s.re - 1)
              ≤ (2 * u) * u ^ (-s.re - 1) := by gcongr; exact norm_volterraResolvent_le_two_mul hu1
            _ = 2 * (u ^ (1 : ℝ) * u ^ (-s.re - 1)) := by rw [Real.rpow_one]; ring
            _ = 2 * u ^ (-s.re) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
        have hintP : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℂ) * (u : ℂ) ^ (-s - (α₁ : ℂ) - 2))
            (Set.Ioi 1) :=
          ((integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s - (α₁ : ℂ) - 2).re < -1)
            zero_lt_one).const_mul (1 / 2 : ℂ))
        have hcongr : Set.EqOn (fun u : ℝ ↦ H u * (u : ℂ) ^ (-s - 1))
            (fun u : ℝ ↦ volterraResolvent u * (u : ℂ) ^ (-s - 1) -
              (1 / 2 : ℂ) * (u : ℂ) ^ (-s - (α₁ : ℂ) - 2)) (Set.Ioi 1) := by
          intro u hu
          have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
          have hnot : ¬ u < 1 := not_lt.mpr hu1
          dsimp only [H]; simp only [hnot, ↓reduceIte]
          rw [sub_mul, mul_assoc,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
          congr 3; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hintR hintP,
          integral_const_mul]
      have hint_val : (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s - (α₁ : ℂ) - 2)) =
          1 / (s + (α₁ : ℂ) + 1) := by
        have hne : -s - (α₁ : ℂ) - 2 + 1 ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, Complex.ofReal_one,
          Complex.one_cpow]
        have hden : -s - (α₁ : ℂ) - 2 + 1 = -(s + (α₁ : ℂ) + 1) := by ring
        rw [hden]; field_simp [hne]
      have hneg_s : -s = ((-2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
      rw [← hneg_s, hH_eq, h1, hint_val, halfLineMellin_volterraResolvent_eq hs_re]
      dsimp only [Ψ, Φ, s]
      have hne2 : 1 - ((-2 : ℝ) : ℂ) - (t : ℂ) * Complex.I + (α₁ : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      field_simp [hne2]
    have hinv := mellinInv_mellin_eq (-2 : ℝ) H hy0 hH_conv
      ((hΨ_vert (-2 : ℝ) (by linarith)).congr (Eventually.of_forall fun t ↦ (hmellin_line t).symm))
      hH_cont
    have hinv_eq : mellinInv (-2 : ℝ) (mellin H) y = mellinInv (-2 : ℝ) Ψ y := by
      dsimp only [mellinInv]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [hmellin_line t]
    rw [← hinv, hinv_eq]
  have hshift : ∀ y > 1, mellinInv (-2 : ℝ) Ψ y = mellinInv (α₁ - η) Ψ y := by
    intro y hy
    refine mellinInv_eq_of_differentiableOn_strip (a := -3) (b := α₁)
      (hc₁ := ⟨by norm_num, by linarith⟩) (hc₂ := ⟨by linarith, by linarith⟩)
      (hx := by linarith) (hdiff := hΨ_diff.mono fun w hw ↦ hw.2)
      (hint₁ := hΨ_vert (-2 : ℝ) (by linarith)) (hint₂ := hΨ_vert (α₁ - η) (by linarith))
      fun δ hδ ↦ hΨ_decay _ _ (max_lt (by linarith) (by linarith)) δ hδ
  let C_int : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖Ψ (((α₁ - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
  refine IsBigO.of_bound (C_int + 1 / 2) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  have hy1 : 1 ≤ y := hy.le
  have hnot : ¬ y < 1 := not_lt.mpr hy1
  have hHy : H y = volterraResolvent y - (1 / 2 : ℂ) * (y : ℂ) ^ (-(α₁ : ℂ) - 1) := by
    dsimp [H]; simp [hnot]
  have hH_norm : ‖H y‖ ≤ C_int * y ^ (-α₁ + η) := by
    rw [hH_mellin y hy, hshift y hy]
    have hnb := norm_mellinInv_le (α₁ - η) Ψ (by linarith : 0 < y)
    rw [show -(α₁ - η) = -α₁ + η by ring] at hnb
    simpa [C_int, mul_comm, mul_left_comm, mul_assoc] using hnb
  have hR_split : volterraResolvent y = H y + (1 / 2 : ℂ) * (y : ℂ) ^ (-(α₁ : ℂ) - 1) := by
    rw [hHy]; ring
  rw [hR_split, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  have hreα : (-(α₁ : ℂ) - 1).re = -α₁ - 1 := by simp
  rw [hreα]
  have h1 : y ^ (-α₁ + η) ≤ y ^ (-α₁ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have h2 : y ^ (-α₁ - 1) ≤ y ^ (-α₁ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hC_nn : 0 ≤ C_int := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  nlinarith

/-! ### 3. Analytic continuation of `\widetilde{R}(s)` and Volterra--Mellin transfer -/

/-- Analytic continuation `\widetilde{R}(s) = 1 - 1 / g^*(-s)` of the half-line Mellin transform
of `volterraResolvent` to the entire open half-plane `Re(s) > -α₁` whenever `g^*(z)` has no
genuine zeros in `Re(z) < α₁` (`α₁ > 0`). -/
theorem halfLineMellin_volterraResolvent_eq_of_zeroFree {α₁ : ℝ} (hα₁ : 0 < α₁)
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet) {s : ℂ} (hs : -α₁ < s.re) :
    halfLineMellin volterraResolvent s = 1 - 1 / orthorecursiveMellin (-s) := by
  obtain ⟨η, hη0, hηs⟩ : ∃ η : ℝ, 0 < η ∧ -α₁ + η < s.re :=
    ⟨(s.re + α₁) / 2, by linarith, by linarith⟩
  have hloc : LocallyIntegrableOn volterraResolvent (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    refine ⟨Set.Ioo 0 (x + 1), inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith)), ?_⟩
    refine (integrableOn_const (C := 2 * (x + 1)) measure_Ioo_lt_top.ne).mono'
      measurable_volterraResolvent.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
    by_cases hy1 : y < 1
    · rw [volterraResolvent_of_lt_one hy1, norm_zero]; positivity
    · push Not at hy1
      exact (norm_volterraResolvent_le_two_mul hy1).trans (by linarith [hy.2])
  have hbig : volterraResolvent =O[atTop] fun y : ℝ ↦ y ^ (-(α₁ - η)) := by
    convert volterraResolvent_isBigO_rpow hα₁ hzero hη0 using 3
    ring
  have hbot : volterraResolvent =O[𝓝[>] (0 : ℝ)] (fun y : ℝ ↦ y ^ (-((-2 : ℝ)))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    simp [volterraResolvent_of_lt_one hy.2]
  have han_mellin : AnalyticOnNhd ℂ (mellin volterraResolvent)
      (Complex.HadamardThreeLines.verticalStrip (-2) (α₁ - η)) :=
    analyticOnNhd_mellin_verticalStrip hloc hbig hbot
  let U : Set ℂ := {w : ℂ | -α₁ + η < w.re ∧ w.re < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, Complex.real_smul, Complex.ofReal_re, mul_re,
      ofReal_im, zero_mul, sub_zero] at hw₁ hw₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hw₂.1, hw₂.2]
    · have h1 := mul_lt_mul_of_pos_left hw₁.1 ha_pos
      have h2 := mul_le_mul_of_nonneg_left hw₂.1.le hb
      have h3 := mul_lt_mul_of_pos_left hw₁.2 ha_pos
      have h4 := mul_le_mul_of_nonneg_left hw₂.2.le hb
      have ha1 : a * (-α₁ + η) + b * (-α₁ + η) = -α₁ + η := by linear_combination (-α₁ + η) * hab
      have ha2 : a * 2 + b * 2 = 2 := by linear_combination 2 * hab
      constructor <;> linarith
  have han_lhs : AnalyticOnNhd ℂ (halfLineMellin volterraResolvent) U := by
    intro w hw
    have hmap : -w ∈ Complex.HadamardThreeLines.verticalStrip (-2) (α₁ - η) := by
      simp only [Complex.HadamardThreeLines.verticalStrip, Set.mem_preimage, Set.mem_Ioo,
        Complex.neg_re, U, Set.mem_ofPred_eq] at hw ⊢
      constructor <;> linarith [hw.1, hw.2]
    refine ((han_mellin (-w) hmap).comp analyticAt_id.neg).congr ?_
    exact Eventually.of_forall fun z ↦
      (halfLineMellin_eq_mellin_neg (fun _ hy ↦ volterraResolvent_of_lt_one hy.2) z).symm
  have han_rhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ 1 - 1 / orthorecursiveMellin (-w)) U :=
    (differentiableOn_one_sub_inv_orthorecursiveMellin_neg hzero).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re) |>.mono fun w hw ↦ by
        simp only [U, Set.mem_ofPred_eq] at hw ⊢; linarith [hw.1]
  by_cases hs2 : s.re < 2
  · let x₀ : ℝ := (max (-α₁ + η) 1 + 2) / 2
    have hx₀_gt : max (-α₁ + η) 1 < x₀ := by
      have hmax_lt : max (-α₁ + η) 1 < 2 := max_lt (by linarith) (by norm_num)
      dsimp [x₀]; linarith
    have hw₀ : (x₀ : ℂ) ∈ U := by
      simp only [U, Set.mem_ofPred_eq, Complex.ofReal_re]
      refine ⟨(le_max_left _ _).trans_lt hx₀_gt, ?_⟩
      have hmax_lt : max (-α₁ + η) 1 < 2 := max_lt (by linarith) (by norm_num)
      dsimp [x₀]; linarith
    have heq_nhds : halfLineMellin volterraResolvent =ᶠ[𝓝 (x₀ : ℂ)]
        fun w : ℂ ↦ 1 - 1 / orthorecursiveMellin (-w) := by
      have hx₀_one : 1 < (x₀ : ℂ).re := by
        rw [Complex.ofReal_re]; exact (le_max_right _ _).trans_lt hx₀_gt
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx₀_one] with
        w hw
      exact halfLineMellin_volterraResolvent_eq hw
    exact han_lhs.eqOn_of_preconnected_of_frequently_eq han_rhs hU_conn hw₀
      (heq_nhds.filter_mono nhdsWithin_le_nhds).frequently ⟨hηs, hs2⟩
  · push Not at hs2
    exact halfLineMellin_volterraResolvent_eq (by linarith)

private theorem isBigO_atTop_of_forall_one_le {f : ℝ → ℂ} {γ : ℝ}
    (h : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * x ^ γ) :
    f =O[atTop] fun x : ℝ ↦ x ^ γ := by
  obtain ⟨C, hC⟩ := h
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hC x hx

private theorem exists_bound_one_le_of_isBigO_atTop {f : ℝ → ℂ} {γ : ℝ}
    (hloc : ∀ X : ℝ, ∃ M : ℝ, ∀ x ∈ Set.Icc 1 X, ‖f x‖ ≤ M)
    (hbig : f =O[atTop] fun x : ℝ ↦ x ^ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * x ^ γ := by
  obtain ⟨C₀, hC₀⟩ := hbig.bound
  rw [eventually_atTop] at hC₀
  obtain ⟨X₀, hX₀⟩ := hC₀
  let X : ℝ := max X₀ 1
  obtain ⟨M, hM⟩ := hloc X
  let C : ℝ := max (|C₀| + 1) ((|M| + 1) * max (X ^ (-γ)) 1)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  by_cases hxX : X ≤ x
  · have hbd := hX₀ x ((le_max_left X₀ 1).trans hxX)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbd
    have hCC : C₀ ≤ C :=
      (le_abs_self C₀).trans ((by linarith : |C₀| ≤ |C₀| + 1).trans (le_max_left _ _))
    exact hbd.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (by linarith) _))
  · push Not at hxX
    have hMx : ‖f x‖ ≤ |M| + 1 := (hM x ⟨hx, hxX.le⟩).trans ((le_abs_self _).trans (by linarith))
    have hpow_ge : 1 ≤ x ^ γ * max (X ^ (-γ)) 1 := by
      rcases le_total 0 γ with hγ | hγ
      · have h1 : 1 ≤ x ^ γ := Real.one_le_rpow hx hγ
        nlinarith [le_max_right (X ^ (-γ)) 1]
      · have h1 : X ^ γ ≤ x ^ γ := Real.rpow_le_rpow_of_nonpos (by linarith) hxX.le hγ
        have hXpos : 0 < X := by dsimp [X]; linarith [le_max_right X₀ 1]
        have hmul : X ^ γ * X ^ (-γ) = 1 := by
          rw [← Real.rpow_add hXpos, add_neg_cancel, Real.rpow_zero]
        have h2 : X ^ (-γ) ≤ max (X ^ (-γ)) 1 := le_max_left _ _
        nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) γ, Real.rpow_nonneg hXpos.le (-γ)]
    have hC_ge : (|M| + 1) * max (X ^ (-γ)) 1 ≤ C := le_max_right _ _
    calc ‖f x‖ ≤ |M| + 1 := hMx
      _ = (|M| + 1) * 1 := by ring
      _ ≤ (|M| + 1) * (x ^ γ * max (X ^ (-γ)) 1) := by gcongr
      _ = ((|M| + 1) * max (X ^ (-γ)) 1) * x ^ γ := by ring
      _ ≤ C * x ^ γ := by gcongr

private theorem weightedSumStep_bdd_Icc (a : ℕ → ℂ) (X : ℝ) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc 1 X, ‖weightedSumStep orthorecursiveKernel a x‖ ≤ M := by
  refine ⟨∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ * 2, fun x hx ↦ ?_⟩
  rw [weightedSumStep_of_one_le hx.1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n * orthorecursiveKernel ((n : ℝ) / x)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖ * 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hq : 0 ≤ (n : ℝ) / x := div_nonneg (Nat.cast_nonneg n) (by linarith [hx.1])
        rw [norm_mul, norm_orthorecursiveKernel_of_nonneg hq]
        exact mul_le_mul_of_nonneg_left (div_le_self (by norm_num) (by linarith)) (norm_nonneg _)
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ * 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hx.2))
          fun _ _ _ ↦ by positivity

private theorem integral_Icc_rpow_sub_one_le {x γ δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    ∫ y in Set.Icc (1 : ℝ) x, y ^ (γ - 1) ≤ (1 / δ + 1 / |γ| + 1) * x ^ (max γ 0 + δ) := by
  have hx0 : 0 < x := by linarith
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (γ - 1)) (Set.Icc 1 x) :=
    ((continuousOn_id.rpow_const fun y hy ↦ by
      have hy1 : 1 ≤ y := (Set.mem_Icc.mp hy).1
      dsimp only [id_eq]; exact Or.inl (ne_of_gt (by linarith))).integrableOn_Icc)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  by_cases hγ : γ ≤ 0
  · have hle : ∫ y in (1 : ℝ)..x, y ^ (γ - 1) ≤ ∫ y in (1 : ℝ)..x, y⁻¹ := by
      refine intervalIntegral.integral_mono_on hx
        ((continuousOn_id.rpow_const fun y hy ↦ by
          have hy1 : 1 ≤ y := (Set.mem_Icc.mp hy).1
          dsimp only [id_eq]; exact Or.inl (ne_of_gt (by linarith))).intervalIntegrable_of_Icc hx)
        ((continuousOn_id.inv₀ fun y hy ↦ by
          have hy1 : 1 ≤ y := (Set.mem_Icc.mp hy).1
          dsimp only [id_eq]; exact ne_of_gt (by linarith)).intervalIntegrable_of_Icc hx)
        fun y hy ↦ ?_
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hy.1 (by linarith)
    rw [integral_inv_of_pos zero_lt_one hx0, div_one] at hle
    have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ x) hδ
    have hpow : x ^ δ ≤ x ^ (max γ 0 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith [le_max_right γ 0])
    have h1 : 1 / δ ≤ 1 / δ + 1 / |γ| + 1 := by
      have : 0 ≤ 1 / |γ| := by positivity
      linarith
    calc ∫ y in (1 : ℝ)..x, y ^ (γ - 1)
        ≤ Real.log x := hle
      _ ≤ x ^ δ / δ := hlog
      _ = (1 / δ) * x ^ δ := by ring
      _ ≤ (1 / δ + 1 / |γ| + 1) * x ^ (max γ 0 + δ) := by gcongr
  · push Not at hγ
    have hval := integral_rpow (a := (1 : ℝ)) (b := x) (r := γ - 1) (Or.inl (by linarith))
    simp only [sub_add_cancel, Real.one_rpow] at hval
    rw [hval]
    have hle : (x ^ γ - 1) / γ ≤ (1 / |γ|) * x ^ γ := by
      rw [abs_of_pos hγ, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hγ.le
    have hpow : x ^ γ ≤ x ^ (max γ 0 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith [le_max_left γ 0])
    have h1 : 1 / |γ| ≤ 1 / δ + 1 / |γ| + 1 := by
      have : 0 ≤ 1 / δ := by positivity
      linarith
    calc (x ^ γ - 1) / γ ≤ (1 / |γ|) * x ^ γ := hle
      _ ≤ (1 / δ + 1 / |γ| + 1) * x ^ (max γ 0 + δ) := by gcongr

private theorem multConv_error_isBigO {E : ℝ → ℂ} (hE_meas : Measurable E)
    {α₁ c ε : ℝ} (hα₁ : 0 < α₁)
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet) (hε : 0 < ε)
    (hE_loc : ∀ X : ℝ, ∃ M : ℝ, ∀ u ∈ Set.Icc 1 X, ‖E u‖ ≤ M)
    (hE_big : E =O[atTop] fun u : ℝ ↦ u ^ (-c)) :
    multConv E volterraResolvent =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨CE, hCE_pos, hCE⟩ := exists_bound_one_le_of_isBigO_atTop hE_loc hE_big
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_bound_one_le_of_isBigO_atTop
    (fun X ↦ isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_volterraResolvent.mono Set.Icc_subset_Ici_self))
    (volterraResolvent_isBigO_rpow hα₁ hzero hδ)
  let γ : ℝ := c - α₁ + δ
  let K : ℝ := CE * CR * (1 / δ + 1 / |γ| + 1)
  refine isBigO_atTop_of_forall_one_le ⟨K, fun x hx ↦ ?_⟩
  rw [multConv_eq_setIntegral_Icc hx]
  have hint_dom : IntegrableOn (fun y : ℝ ↦ CE * CR * x ^ (-c) * y ^ (γ - 1)) (Set.Icc 1 x) :=
    ((continuousOn_id.rpow_const fun y hy ↦ by
      have hy1 : 1 ≤ y := (Set.mem_Icc.mp hy).1
      dsimp only [id_eq]; exact Or.inl (ne_of_gt (by linarith))).integrableOn_Icc).const_mul _
  have hmeas_int : AEStronglyMeasurable
      (fun y : ℝ ↦ E (x / y) * volterraResolvent y / (y : ℂ)) (volume.restrict (Set.Icc 1 x)) :=
    (((hE_meas.comp (measurable_const.div measurable_id)).mul measurable_volterraResolvent).div
      Complex.continuous_ofReal.measurable).aestronglyMeasurable
  have hbound : ∀ y ∈ Set.Icc (1 : ℝ) x,
      ‖E (x / y) * volterraResolvent y / (y : ℂ)‖ ≤ CE * CR * x ^ (-c) * y ^ (γ - 1) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hxy1 : 1 ≤ x / y := (one_le_div hy0).mpr hy.2
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    have hE_xy : ‖E (x / y)‖ ≤ CE * (x ^ (-c) * y ^ c) := by
      refine (hCE (x / y) hxy1).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (inv_nonneg.mpr hy0.le),
        Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le, neg_neg]
    have hR_y : ‖volterraResolvent y‖ ≤ CR * y ^ (-α₁ + δ) := hCR y hy.1
    calc ‖E (x / y)‖ * ‖volterraResolvent y‖ / y
        ≤ (CE * (x ^ (-c) * y ^ c)) * (CR * y ^ (-α₁ + δ)) * y ^ (-1 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
          gcongr
      _ = CE * CR * x ^ (-c) * (y ^ c * (y ^ (-α₁ + δ) * y ^ (-1 : ℝ))) := by ring
      _ = CE * CR * x ^ (-c) * y ^ (γ - 1) := by
          rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; dsimp [γ]; congr 2; ring
  have hint_norm : IntegrableOn
      (fun y : ℝ ↦ ‖E (x / y) * volterraResolvent y / (y : ℂ)‖) (Set.Icc 1 x) :=
    hint_dom.mono' hmeas_int.norm
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound y hy)
  have hexp_le : -c + (max γ 0 + δ) ≤ -min c α₁ + ε := by
    have h1 : -c + (0 + δ) ≤ -min c α₁ + ε := by
      have : min c α₁ ≤ c := min_le_left c α₁; dsimp [δ]; linarith
    have h2 : -c + (γ + δ) ≤ -min c α₁ + ε := by
      have : min c α₁ ≤ α₁ := min_le_right c α₁; dsimp [γ, δ]; linarith
    rcases le_total γ 0 with hle | hge
    · rw [max_eq_right hle]; exact h1
    · rw [max_eq_left hge]; exact h2
  calc ‖∫ y in Set.Icc (1 : ℝ) x, E (x / y) * volterraResolvent y / (y : ℂ)‖
      ≤ ∫ y in Set.Icc (1 : ℝ) x, ‖E (x / y) * volterraResolvent y / (y : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Icc (1 : ℝ) x, CE * CR * x ^ (-c) * y ^ (γ - 1) :=
        setIntegral_mono_on hint_norm hint_dom measurableSet_Icc hbound
    _ = CE * CR * x ^ (-c) * ∫ y in Set.Icc (1 : ℝ) x, y ^ (γ - 1) :=
        integral_const_mul _ _
    _ ≤ CE * CR * x ^ (-c) * ((1 / δ + 1 / |γ| + 1) * x ^ (max γ 0 + δ)) := by
        gcongr; exact integral_Icc_rpow_sub_one_le hx hδ
    _ = K * (x ^ (-c) * x ^ (max γ 0 + δ)) := by dsimp [K]; ring
    _ = K * x ^ (-c + (max γ 0 + δ)) := by rw [← Real.rpow_add (by linarith)]
    _ ≤ K * x ^ (-min c α₁ + ε) := by gcongr

private theorem measurable_weightedSumStep_orthorecursiveKernel (a : ℕ → ℂ) :
    Measurable (weightedSumStep orthorecursiveKernel a) := by
  have hsum : Measurable fun x : ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * orthorecursiveKernel ((n : ℝ) / x) := by
    let F : ℕ → ℝ → ℂ := fun m x ↦
      ∑ n ∈ Finset.Icc 1 m, a n * orthorecursiveKernel ((n : ℝ) / x)
    have hF_meas (m : ℕ) : Measurable (F m) :=
      Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (by
        simp_rw [orthorecursiveKernel_def]
        exact Complex.continuous_ofReal.measurable.comp
          (measurable_const.div (measurable_const.add (measurable_const.div measurable_id))))
    have htsum : Measurable fun x : ℝ ↦
        ∑' m : ℕ, ({z : ℝ | ⌊z⌋₊ = m}).indicator (F m) x :=
      Measurable.tsum fun m ↦
        (hF_meas m).indicator (Nat.floor_mono.measurable (measurableSet_singleton m))
    have heq : (fun x : ℝ ↦ ∑' m : ℕ, ({z : ℝ | ⌊z⌋₊ = m}).indicator (F m) x) =
        fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * orthorecursiveKernel ((n : ℝ) / x) := by
      ext x
      rw [tsum_eq_single ⌊x⌋₊ (fun m hm ↦ Set.indicator_of_notMem (by simp [Ne.symm hm]) _),
        Set.indicator_of_mem rfl]
    exact heq ▸ htsum
  have hw_eq : weightedSumStep orthorecursiveKernel a = fun x : ℝ ↦
      if x < 1 then 0 else ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * orthorecursiveKernel ((n : ℝ) / x) :=
    funext fun x ↦ weightedSumStep_def _ _ x
  exact hw_eq ▸ Measurable.ite measurableSet_Iio measurable_const hsum

private theorem partialSumStep_decomp (a : ℕ → ℂ) (β : ℝ) (κ : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    let E : ℝ → ℂ := fun u ↦
      if u < 1 then 0 else weightedSumStep orthorecursiveKernel a u - κ * (u : ℂ) ^ (-β : ℂ)
    partialSumStep a x =
      κ * (x : ℂ) ^ (-β : ℂ) *
          (1 - ∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) +
        (E x - multConv E volterraResolvent x) := by
  intro E
  have hAg_split : ∀ u : ℝ, 1 ≤ u →
      weightedSumStep orthorecursiveKernel a u = κ * (u : ℂ) ^ (-β : ℂ) + E u := by
    intro u hu
    have hnot : ¬ u < 1 := not_lt.mpr hu
    dsimp [E]; simp [hnot]
  have hconv : multConv (weightedSumStep orthorecursiveKernel a) volterraResolvent x =
      κ * (x : ℂ) ^ (-β : ℂ) *
          (∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) +
        multConv E volterraResolvent x := by
    rw [multConv_eq_setIntegral_Icc hx, multConv_eq_setIntegral_Icc hx]
    have hcongr : Set.EqOn
        (fun y : ℝ ↦ weightedSumStep orthorecursiveKernel a (x / y) * volterraResolvent y / (y : ℂ))
        (fun y : ℝ ↦ κ * (x : ℂ) ^ (-β : ℂ) * ((y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) +
          E (x / y) * volterraResolvent y / (y : ℂ)) (Set.Icc 1 x) := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      dsimp only
      rw [hAg_split (x / y) ((one_le_div hy0).mpr hy.2), add_mul, add_div]
      congr 1
      have hcpow : ((x / y : ℝ) : ℂ) ^ (-β : ℂ) / (y : ℂ) =
          (x : ℂ) ^ (-β : ℂ) * (y : ℂ) ^ ((β : ℂ) - 1) := by
        have hb1 : ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
        have hb0 : (-β : ℂ) = ((-β : ℝ) : ℂ) := by push_cast; rfl
        rw [hb0, hb1,
          ← Complex.ofReal_cpow (div_nonneg (by linarith) hy0.le),
          ← Complex.ofReal_cpow (by linarith),
          ← Complex.ofReal_cpow hy0.le,
          Real.div_rpow (by linarith) hy0.le, Complex.ofReal_div,
          div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        congr 2
        rw [← Real.rpow_neg hy0.le, ← Real.rpow_neg_one, ← Real.rpow_add hy0]
        congr 1; ring
      calc κ * ((x / y : ℝ) : ℂ) ^ (-β : ℂ) * volterraResolvent y / (y : ℂ)
          = κ * (((x / y : ℝ) : ℂ) ^ (-β : ℂ) / (y : ℂ)) * volterraResolvent y := by ring
        _ = κ * (x : ℂ) ^ (-β : ℂ) * ((y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) := by
            rw [hcpow]; ring
    have hint1 : IntegrableOn
        (fun y : ℝ ↦ κ * (x : ℂ) ^ (-β : ℂ) * ((y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y))
        (Set.Icc 1 x) :=
      (((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hy ↦
        Complex.ofReal_mem_slitPlane.mpr (by linarith [(Set.mem_Icc.mp hy).1])).mul
        (continuousOn_volterraResolvent.mono Set.Icc_subset_Ici_self)).integrableOn_Icc).const_mul _
    have hint2 : IntegrableOn (fun y : ℝ ↦ E (x / y) * volterraResolvent y / (y : ℂ))
        (Set.Icc 1 x) := by
      have hE_eq_exp : E = fun u : ℝ ↦ if u < 1 then 0 else
          weightedSumStep orthorecursiveKernel a u -
            κ * Complex.exp (Complex.log (u : ℂ) * (-β : ℂ)) := by
        ext u; by_cases hu : u < 1
        · simp [E, hu]
        · push Not at hu
          have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          simp [E, not_lt.mpr hu, Complex.cpow_def_of_ne_zero huc]
      have hmeasE : Measurable E := by
        rw [hE_eq_exp]
        exact Measurable.ite measurableSet_Iio measurable_const
          ((measurable_weightedSumStep_orthorecursiveKernel a).sub (measurable_const.mul
            (Complex.measurable_exp.comp
              ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
                measurable_const))))
      have hmeas_int : AEStronglyMeasurable
          (fun y : ℝ ↦ E (x / y) * volterraResolvent y / (y : ℂ)) (volume.restrict (Set.Icc 1 x)) :=
        (((hmeasE.comp (measurable_const.div measurable_id)).mul measurable_volterraResolvent).div
          Complex.continuous_ofReal.measurable).aestronglyMeasurable
      obtain ⟨ME, hME⟩ := weightedSumStep_bdd_Icc a x
      refine (integrableOn_const (C := (ME + ‖κ‖ * max (x ^ (-β)) 1) * (2 * x))
        measure_Icc_lt_top.ne).mono' hmeas_int
        (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
      have hy0 : 0 < y := by linarith [hy.1]
      have hxy1 : 1 ≤ x / y := (one_le_div hy0).mpr hy.2
      have hxy_le : x / y ≤ x := div_le_self (by linarith) hy.1
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      have hE_bd : ‖E (x / y)‖ ≤ ME + ‖κ‖ * max (x ^ (-β)) 1 := by
        have hnot : ¬ x / y < 1 := not_lt.mpr hxy1
        dsimp [E]; simp only [hnot, ↓reduceIte]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        have hre : (-β : ℂ).re = -β := by simp
        rw [hre]
        have hrp : (x / y) ^ (-β) ≤ max (x ^ (-β)) 1 := by
          rcases le_total 0 (-β) with h | h
          · exact (Real.rpow_le_rpow (by linarith) hxy_le h).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hxy1 h).trans
              (by rw [Real.one_rpow]; exact le_max_right _ _)
        gcongr
        exact hME (x / y) ⟨hxy1, hxy_le⟩
      have hnn : 0 ≤ ME + ‖κ‖ * max (x ^ (-β)) 1 :=
        (norm_nonneg (E (x / y))).trans hE_bd
      calc ‖E (x / y)‖ * ‖volterraResolvent y‖ / y
          ≤ (ME + ‖κ‖ * max (x ^ (-β)) 1) * (2 * y) / y := by
            gcongr; exact norm_volterraResolvent_le_two_mul hy.1
        _ = (ME + ‖κ‖ * max (x ^ (-β)) 1) * (2 * y / y) := by ring
        _ ≤ (ME + ‖κ‖ * max (x ^ (-β)) 1) * (2 * x) := by
            have hy1' : 2 * y / y ≤ 2 * x := by
              rw [mul_div_cancel_right₀ _ hy0.ne']; linarith [hy.2]
            exact mul_le_mul_of_nonneg_left hy1' hnn
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_add hint1 hint2,
      integral_const_mul]
  rw [partialSumStep_eq_weightedSumStep_sub_multConv a hx, hAg_split x hx, hconv]
  ring

private theorem errorStep_props (a : ℕ → ℂ) {β c : ℝ} (hβ : 0 < β) (κ : ℂ)
    (hAg : (fun x : ℝ ↦ weightedSumStep orthorecursiveKernel a x - κ * (x : ℂ) ^ (-β : ℂ))
      =O[atTop] fun x : ℝ ↦ x ^ (-c)) :
    let E : ℝ → ℂ := fun u ↦
      if u < 1 then 0 else weightedSumStep orthorecursiveKernel a u - κ * (u : ℂ) ^ (-β : ℂ)
    Measurable E ∧
      (∀ X : ℝ, ∃ M : ℝ, ∀ u ∈ Set.Icc 1 X, ‖E u‖ ≤ M) ∧
      (E =O[atTop] fun u : ℝ ↦ u ^ (-c)) := by
  intro E
  have hE_eq_exp : E = fun u : ℝ ↦ if u < 1 then 0 else
      weightedSumStep orthorecursiveKernel a u -
        κ * Complex.exp (Complex.log (u : ℂ) * (-β : ℂ)) := by
    ext u; by_cases hu : u < 1
    · simp [E, hu]
    · push Not at hu
      have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simp [E, not_lt.mpr hu, Complex.cpow_def_of_ne_zero huc]
  refine ⟨by
      rw [hE_eq_exp]
      exact Measurable.ite measurableSet_Iio measurable_const
        ((measurable_weightedSumStep_orthorecursiveKernel a).sub (measurable_const.mul
          (Complex.measurable_exp.comp
            ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
              measurable_const)))), ?_, ?_⟩
  · intro X
    obtain ⟨MAg, hMAg⟩ := weightedSumStep_bdd_Icc a X
    refine ⟨|MAg| + 1 + ‖κ‖ * max (X ^ (-β)) 1, fun u hu ↦ ?_⟩
    have hnot : ¬ u < 1 := not_lt.mpr hu.1
    dsimp [E]; simp only [hnot, ↓reduceIte]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
    have hre : (-β : ℂ).re = -β := by simp
    rw [hre]
    have hβ_neg : -β ≤ 0 := by linarith
    have hrp : u ^ (-β) ≤ max (X ^ (-β)) 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hu.1 hβ_neg).trans
        (by rw [Real.one_rpow]; exact le_max_right _ _)
    have hM1 : ‖weightedSumStep orthorecursiveKernel a u‖ ≤ |MAg| + 1 :=
      (hMAg u hu).trans ((le_abs_self _).trans (by linarith))
    gcongr
  · refine hAg.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    dsimp [E]; simp [not_lt.mpr hu]

/-- **Volterra--Mellin transfer theorem (`\label{thm:transfer}`, case `β < α₁`)**:
if `g^*(z)` has no genuine zeros in `Re(z) < α₁` (`α₁ > 0`) and
`A_g(x) = κ x^{-β} + O(x^{-c})` with `0 < β < α₁` and `c ∈ ℝ`, then for every `ε > 0`,
`A(x) = (κ / g^*(β)) x^{-β} + O_ε(x^{-min(c, α₁) + ε})`. -/
theorem partialSumStep_transfer_of_lt (a : ℕ → ℂ) {α₁ β c ε : ℝ} (hα₁ : 0 < α₁)
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet)
    (hβ : 0 < β) (hβα : β < α₁) (κ : ℂ)
    (hAg : (fun x : ℝ ↦ weightedSumStep orthorecursiveKernel a x - κ * (x : ℂ) ^ (-β : ℂ))
      =O[atTop] fun x : ℝ ↦ x ^ (-c))
    (hε : 0 < ε) :
    (fun x : ℝ ↦ partialSumStep a x - (κ / orthorecursiveMellin (β : ℂ)) * (x : ℂ) ^ (-β : ℂ))
      =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
  let δ : ℝ := min (ε / 2) ((α₁ - β) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hβα))
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_lt_gap : δ < α₁ - β := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hβα))
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_bound_one_le_of_isBigO_atTop
    (fun X ↦ isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_volterraResolvent.mono Set.Icc_subset_Ici_self))
    (volterraResolvent_isBigO_rpow hα₁ hzero hδ_pos)
  let γ : ℝ := β - α₁ + δ
  have hγ_neg : γ < 0 := by dsimp [γ]; linarith
  have hint_full : IntegrableOn
      (fun y : ℝ ↦ (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : γ - 1 < -1) zero_lt_one).const_mul
      CR).mono'
      (((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hy ↦
        Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hy])).mul
        (continuousOn_volterraResolvent.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hy1 : 1 ≤ y := (Set.mem_Ioi.mp hy).le
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hre : ((β : ℂ) - 1).re = β - 1 := by simp
    rw [hre]
    calc y ^ (β - 1) * ‖volterraResolvent y‖
        ≤ y ^ (β - 1) * (CR * y ^ (-α₁ + δ)) := by gcongr; exact hCR y hy1
      _ = CR * (y ^ (β - 1) * y ^ (-α₁ + δ)) := by ring
      _ = CR * y ^ (γ - 1) := by rw [← Real.rpow_add (by linarith)]; dsimp [γ]; congr 2; ring
  have hmellin_val : (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) =
      1 - 1 / orthorecursiveMellin (β : ℂ) := by
    have h1 : (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) =
        halfLineMellin volterraResolvent (-β : ℂ) := by
      rw [halfLineMellin_def, integral_Ici_eq_integral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [neg_neg, mul_comm]
    rw [h1, halfLineMellin_volterraResolvent_eq_of_zeroFree hα₁ hzero (by simp; linarith), neg_neg]
  let E : ℝ → ℂ := fun u ↦
    if u < 1 then 0 else weightedSumStep orthorecursiveKernel a u - κ * (u : ℂ) ^ (-β : ℂ)
  obtain ⟨hE_meas, hE_loc, hE_big⟩ := errorStep_props a hβ κ hAg
  have hE_conv := multConv_error_isBigO hE_meas hα₁ hzero hε hE_loc hE_big
  have hE_eps : E =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
    refine hE_big.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hx (by have := min_le_left c α₁; linarith)
  let C_tail : ℝ := ‖κ‖ * CR / (-γ)
  have htail_big : (fun x : ℝ ↦ κ * (x : ℂ) ^ (-β : ℂ) *
      ∫ y in Set.Ioi x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y)
      =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
    refine isBigO_atTop_of_forall_one_le ⟨C_tail, fun x hx ↦ ?_⟩
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hre : (-β : ℂ).re = -β := by simp
    rw [hre]
    have hint_x : IntegrableOn (fun y : ℝ ↦ CR * y ^ (γ - 1)) (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : γ - 1 < -1) (by linarith : 0 < x)).const_mul CR
    have htail_le : ‖∫ y in Set.Ioi x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y‖ ≤
        CR * x ^ γ / (-γ) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on (hint_full.mono_set (Set.Ioi_subset_Ioi hx)).norm
        hint_x measurableSet_Ioi fun y hy ↦ ?_).trans_eq ?_
      · have hyx : x ≤ y := (Set.mem_Ioi.mp hy).le
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        have hre' : ((β : ℂ) - 1).re = β - 1 := by simp
        rw [hre']
        calc y ^ (β - 1) * ‖volterraResolvent y‖
            ≤ y ^ (β - 1) * (CR * y ^ (-α₁ + δ)) :=
              mul_le_mul_of_nonneg_left (hCR y (hx.trans hyx)) (Real.rpow_nonneg (by linarith) _)
          _ = CR * (y ^ (β - 1) * y ^ (-α₁ + δ)) := by ring
          _ = CR * y ^ (γ - 1) := by rw [← Real.rpow_add (by linarith)]; dsimp [γ]; congr 2; ring
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : γ - 1 < -1) (by linarith),
          sub_add_cancel]
        field_simp [hγ_neg.ne]
    have hC_tail_nn : 0 ≤ C_tail := by
      dsimp [C_tail]
      exact div_nonneg (mul_nonneg (norm_nonneg _) hCR_pos.le) (neg_pos.mpr hγ_neg).le
    calc ‖κ‖ * x ^ (-β) * ‖∫ y in Set.Ioi x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y‖
        ≤ ‖κ‖ * x ^ (-β) * (CR * x ^ γ / (-γ)) := by gcongr
      _ = C_tail * (x ^ (-β) * x ^ γ) := by dsimp [C_tail]; ring
      _ = C_tail * x ^ (-α₁ + δ) := by rw [← Real.rpow_add (by linarith)]; dsimp [γ]; congr 2; ring
      _ ≤ C_tail * x ^ (-min c α₁ + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by have := min_le_right c α₁; linarith))
            hC_tail_nn
  refine (htail_big.add (hE_eps.sub hE_conv)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx1 : 1 ≤ x := hx.le
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 x ∪ Set.Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx1).symm
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) x) (Set.Ioi x) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt.mpr (Set.mem_Ioc.mp hy1).2 (Set.mem_Ioi.mp hy2)
  have hsplit_Ioi : (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) =
      (∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) +
        ∫ y in Set.Ioi x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_full.mono_set (Set.Ioc_subset_Ioi_self))
        (hint_full.mono_set (Set.Ioi_subset_Ioi hx1)),
      ← hunion]
  have hdecomp := partialSumStep_decomp a β κ hx1
  dsimp only at hdecomp
  rw [hdecomp, show (∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) =
      (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y) -
        ∫ y in Set.Ioi x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y by
      linear_combination -hsplit_Ioi,
    hmellin_val]
  have hlead : κ * (x : ℂ) ^ (-β : ℂ) *
      (1 - (1 - 1 / orthorecursiveMellin (β : ℂ) -
        ∫ y in Set.Ioi x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y)) =
      (κ / orthorecursiveMellin (β : ℂ)) * (x : ℂ) ^ (-β : ℂ) +
        κ * (x : ℂ) ^ (-β : ℂ) *
          ∫ y in Set.Ioi x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y := by
    simp only [div_eq_mul_inv]; ring
  rw [hlead]; ring

/-- **Volterra--Mellin transfer theorem (`\label{thm:transfer}`, case `β ≥ α₁`)**:
if `g^*(z)` has no genuine zeros in `Re(z) < α₁` (`α₁ > 0`) and
`A_g(x) = κ x^{-β} + O(x^{-c})` with `β ≥ α₁` and `c ∈ ℝ`, then for every `ε > 0`,
`A(x) = O_ε(x^{-min(c, α₁) + ε})`. -/
theorem partialSumStep_transfer_of_ge (a : ℕ → ℂ) {α₁ β c ε : ℝ} (hα₁ : 0 < α₁)
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet)
    (hαβ : α₁ ≤ β) (κ : ℂ)
    (hAg : (fun x : ℝ ↦ weightedSumStep orthorecursiveKernel a x - κ * (x : ℂ) ^ (-β : ℂ))
      =O[atTop] fun x : ℝ ↦ x ^ (-c))
    (hε : 0 < ε) :
    partialSumStep a =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
  have hβ : 0 < β := hα₁.trans_le hαβ
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_bound_one_le_of_isBigO_atTop
    (fun X ↦ isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_volterraResolvent.mono Set.Icc_subset_Ici_self))
    (volterraResolvent_isBigO_rpow hα₁ hzero hδ)
  let γ : ℝ := β - α₁ + δ
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let K_lead : ℝ := ‖κ‖ * (1 + CR * (1 / δ + 1 / |γ| + 1))
  have hlead_big : (fun x : ℝ ↦ κ * (x : ℂ) ^ (-β : ℂ) *
      (1 - ∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y))
      =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
    refine isBigO_atTop_of_forall_one_le ⟨K_lead, fun x hx ↦ ?_⟩
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hre : (-β : ℂ).re = -β := by simp
    rw [hre]
    have hint_dom : IntegrableOn (fun y : ℝ ↦ CR * y ^ (γ - 1)) (Set.Icc 1 x) :=
      ((continuousOn_id.rpow_const fun y hy ↦ by
        have hy1 : 1 ≤ y := (Set.mem_Icc.mp hy).1
        dsimp only [id_eq]; exact Or.inl (ne_of_gt (by linarith))).integrableOn_Icc).const_mul CR
    have hint_f : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y)
        (Set.Icc 1 x) :=
      ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hy ↦
        Complex.ofReal_mem_slitPlane.mpr (by linarith [(Set.mem_Icc.mp hy).1])).mul
        (continuousOn_volterraResolvent.mono Set.Icc_subset_Ici_self)).integrableOn_Icc
    have hint_le : ‖∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y‖ ≤
        CR * ((1 / δ + 1 / |γ| + 1) * x ^ (γ + δ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on hint_f.norm hint_dom measurableSet_Icc fun y hy ↦ ?_).trans ?_
      · have hy0 : 0 < y := by linarith [hy.1]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        have hre' : ((β : ℂ) - 1).re = β - 1 := by simp
        rw [hre']
        calc y ^ (β - 1) * ‖volterraResolvent y‖
            ≤ y ^ (β - 1) * (CR * y ^ (-α₁ + δ)) := by gcongr; exact hCR y hy.1
          _ = CR * (y ^ (β - 1) * y ^ (-α₁ + δ)) := by ring
          _ = CR * y ^ (γ - 1) := by rw [← Real.rpow_add hy0]; dsimp [γ]; congr 2; ring
      · rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hCR_pos.le
        have hbase := integral_Icc_rpow_sub_one_le (γ := γ) hx hδ
        rw [max_eq_left hγ_pos.le] at hbase
        exact hbase
    have h1_le_x : 1 ≤ x ^ (γ + δ) := Real.one_le_rpow hx (by positivity)
    have hbr : ‖(1 : ℂ) - ∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y‖ ≤
        (1 + CR * (1 / δ + 1 / |γ| + 1)) * x ^ (γ + δ) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      have hpos_c : 0 ≤ CR * (1 / δ + 1 / |γ| + 1) := by positivity
      calc 1 + ‖∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y‖
          ≤ 1 * x ^ (γ + δ) + (CR * (1 / δ + 1 / |γ| + 1)) * x ^ (γ + δ) := by linarith
        _ = (1 + CR * (1 / δ + 1 / |γ| + 1)) * x ^ (γ + δ) := by ring
    calc ‖κ‖ * x ^ (-β) *
          ‖(1 : ℂ) - ∫ y in Set.Icc (1 : ℝ) x, (y : ℂ) ^ ((β : ℂ) - 1) * volterraResolvent y‖
        ≤ ‖κ‖ * x ^ (-β) * ((1 + CR * (1 / δ + 1 / |γ| + 1)) * x ^ (γ + δ)) := by gcongr
      _ = K_lead * (x ^ (-β) * x ^ (γ + δ)) := by dsimp [K_lead]; ring
      _ = K_lead * x ^ (-α₁ + ε) := by
          rw [← Real.rpow_add (by linarith)]; dsimp [γ, δ]; congr 2; ring
      _ ≤ K_lead * x ^ (-min c α₁ + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by have := min_le_right c α₁; linarith))
            (by positivity)
  let E : ℝ → ℂ := fun u ↦
    if u < 1 then 0 else weightedSumStep orthorecursiveKernel a u - κ * (u : ℂ) ^ (-β : ℂ)
  obtain ⟨hE_meas, hE_loc, hE_big⟩ := errorStep_props a hβ κ hAg
  have hE_conv := multConv_error_isBigO hE_meas hα₁ hzero hε hE_loc hE_big
  have hE_eps : E =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
    refine hE_big.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hx (by have := min_le_left c α₁; linarith)
  refine (hlead_big.add (hE_eps.sub hE_conv)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (partialSumStep_decomp a β κ hx).symm

/-- **Volterra--Mellin transfer theorem**:
unified piecewise statement covering both `β < α₁` and `β ≥ α₁` for arbitrary error exponent
`c ∈ ℝ`. -/
theorem partialSumStep_transfer (a : ℕ → ℂ) {α₁ β c ε : ℝ} (hα₁ : 0 < α₁)
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet)
    (hβ : 0 < β) (κ : ℂ)
    (hAg : (fun x : ℝ ↦ weightedSumStep orthorecursiveKernel a x - κ * (x : ℂ) ^ (-β : ℂ))
      =O[atTop] fun x : ℝ ↦ x ^ (-c))
    (hε : 0 < ε) :
    (fun x : ℝ ↦ partialSumStep a x -
      if β < α₁ then (κ / orthorecursiveMellin (β : ℂ)) * (x : ℂ) ^ (-β : ℂ) else 0)
      =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) := by
  by_cases hβα : β < α₁
  · simp only [hβα, ↓reduceIte]
    exact partialSumStep_transfer_of_lt a hα₁ hzero hβ hβα κ hAg hε
  · simp only [hβα, ↓reduceIte, sub_zero]
    exact partialSumStep_transfer_of_ge a hα₁ hzero (not_lt.mp hβα) κ hAg hε

end Papers.arxiv_2505_09645



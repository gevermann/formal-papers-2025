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

public import Papers.arxiv_2505_00431.NegativeShootingCurve

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Hyperbolic Linear Flow and Section 4 Asymptotic Bounds (`LGMHZ_25`, Section 4)

Formalizes a two-dimensional Poincaré–Miranda fixed-point lemma via Brouwer's fixed-point theorem,
the hyperbolic linear flow `linearNegFlow` for `-u'' = lam * u` (`lam < 0`), its light-cone
expansion/contraction laws, the hyperbola crossing `(d.15)`
(`exists_mem_backwardShootingCurve_linearEnergy_eq`), and the asymptotic linear connection-time
and light-cone threshold `(d.16)`–`(d.18)` (`exists_threshold_neg_lam_linearTime_lt`).

## Main declarations

* `exists_zero_of_poincare_miranda_rect`: two-dimensional Poincaré–Miranda theorem on a rectangle.
* `linearNegFlow`, `linearNegFlow_def`, `linearNegFlow_lightCone_add`,
  `linearNegFlow_lightCone_sub`: hyperbolic linear flow and light-cone coordinates.
* `exists_mem_backwardShootingCurve_linearEnergy_eq`: hyperbola crossing `(d.15)` and linear
  connection-time formula `(d.16)`.
* `exists_threshold_neg_lam_linearTime_lt`: asymptotic threshold `(d.18)` for `lam ≤ lamStar < 0`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`), Section 4
(`\label{d.15}`–`\label{d.18}`, lines 1380–1444).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Two-Dimensional Poincaré–Miranda Lemma on a Rectangle -/

/-- Two-dimensional Poincaré–Miranda fixed-point theorem on a compact rectangle `[a, b] × [c, d]`:
if `f, g` are continuous on `[a, b] × [c, d]`, `f(a, y) ≤ 0 ≤ f(b, y)` for `y ∈ [c, d]`, and
`g(x, c) ≤ 0 ≤ g(x, d)` for `x ∈ [a, b]`, then `f` and `g` have a common zero in
`[a, b] × [c, d]`. -/
theorem exists_zero_of_poincare_miranda_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hf_left : ∀ y ∈ Icc c d, f (a, y) ≤ 0)
    (hf_right : ∀ y ∈ Icc c d, 0 ≤ f (b, y))
    (hg_bot : ∀ x ∈ Icc a b, g (x, c) ≤ 0)
    (hg_top : ∀ x ∈ Icc a b, 0 ≤ g (x, d)) :
    ∃ q ∈ Icc a b ×ˢ Icc c d, f q = 0 ∧ g q = 0 := by
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  let T : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (max a (min b (q.1 - f q)), max c (min d (q.2 - g q)))
  have hT_cont : ContinuousOn T R := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ max a (min b (q.1 - f q))) R :=
      (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
        (continuousOn_fst.sub hf)
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ max c (min d (q.2 - g q))) R :=
      (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
        (continuousOn_snd.sub hg)
    exact h1.prodMk h2
  have hT_maps : MapsTo T R R := by
    rintro ⟨x, y⟩ _
    refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩⟩
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_conv : Convex ℝ R := (convex_Icc a b).prod (convex_Icc c d)
  have hR_ne : R.Nonempty := ⟨(a, c), ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩
  let selfMap : C(R, R) :=
    ⟨fun q ↦ ⟨T q.1, hT_maps q.2⟩,
      Continuous.subtype_mk (hT_cont.comp_continuous continuous_subtype_val fun q ↦ q.2)
        fun q ↦ hT_maps q.2⟩
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hfix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex hR_comp hR_conv hR_ne selfMap
  have hfx : max a (min b (x - f (x, y))) = x := congrArg (fun z : R ↦ z.1.1) hfix
  have hfy : max c (min d (y - g (x, y))) = y := congrArg (fun z : R ↦ z.1.2) hfix
  have hf0 : f (x, y) = 0 := by
    rcases lt_trichotomy (f (x, y)) 0 with hneg | hzero | hpos
    · rcases eq_or_lt_of_le hxy.1.2 with rfl | hlt_b
      · linarith [hf_right y hxy.2]
      · linarith [lt_min hlt_b (by linarith : x < x - f (x, y)),
          le_max_right a (min b (x - f (x, y)))]
    · exact hzero
    · rcases eq_or_lt_of_le hxy.1.1 with rfl | hgt_a
      · linarith [hf_left y hxy.2]
      · linarith [max_lt hgt_a ((min_le_right b (x - f (x, y))).trans_lt (by linarith))]
  have hg0 : g (x, y) = 0 := by
    rcases lt_trichotomy (g (x, y)) 0 with hneg | hzero | hpos
    · rcases eq_or_lt_of_le hxy.2.2 with rfl | hlt_d
      · linarith [hg_top x hxy.1]
      · linarith [lt_min hlt_d (by linarith : y < y - g (x, y)),
          le_max_right c (min d (y - g (x, y)))]
    · exact hzero
    · rcases eq_or_lt_of_le hxy.2.1 with rfl | hgt_c
      · linarith [hg_bot x hxy.1]
      · linarith [max_lt hgt_c ((min_le_right d (y - g (x, y))).trans_lt (by linarith))]
  exact ⟨(x, y), hxy, hf0, hg0⟩

/-! ### 2. Hyperbolic Linear Flow and Section 4 `(d.15)`–`(d.18)` Bounds -/

/-- Autonomous linear flow map of `-u'' = lam * u` (`lam < 0`) over elapsed time `t`. -/
@[expose] def linearNegFlow (lam t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let μ := Real.sqrt (-lam)
  (q.1 * Real.cosh (μ * t) + q.2 / μ * Real.sinh (μ * t),
    q.1 * μ * Real.sinh (μ * t) + q.2 * Real.cosh (μ * t))

theorem linearNegFlow_def (lam t : ℝ) (q : ℝ × ℝ) :
    linearNegFlow lam t q =
      (q.1 * Real.cosh (Real.sqrt (-lam) * t) +
          q.2 / Real.sqrt (-lam) * Real.sinh (Real.sqrt (-lam) * t),
        q.1 * Real.sqrt (-lam) * Real.sinh (Real.sqrt (-lam) * t) +
          q.2 * Real.cosh (Real.sqrt (-lam) * t)) := rfl

/-- Light-cone expansion identity along the unstable coordinate `w + √(-lam) * u`. -/
theorem linearNegFlow_lightCone_add {lam t : ℝ} (hlam : lam < 0) (q : ℝ × ℝ) :
    let μ := Real.sqrt (-lam)
    (linearNegFlow lam t q).2 + μ * (linearNegFlow lam t q).1 =
      Real.exp (μ * t) * (q.2 + μ * q.1) := by
  dsimp only
  set μ := Real.sqrt (-lam)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  rw [linearNegFlow_def, ← Real.cosh_add_sinh (μ * t)]
  dsimp only
  have hmul : μ * (q.2 / μ * Real.sinh (μ * t)) = q.2 * Real.sinh (μ * t) := by
    field_simp [hμ.ne']
  linarith [show (Real.cosh (μ * t) + Real.sinh (μ * t)) * (q.2 + μ * q.1) =
    q.1 * μ * Real.sinh (μ * t) + q.2 * Real.cosh (μ * t) +
      μ * q.1 * Real.cosh (μ * t) + q.2 * Real.sinh (μ * t) by ring]

/-- Light-cone contraction identity along the stable coordinate `w - √(-lam) * u`. -/
theorem linearNegFlow_lightCone_sub {lam t : ℝ} (hlam : lam < 0) (q : ℝ × ℝ) :
    let μ := Real.sqrt (-lam)
    (linearNegFlow lam t q).2 - μ * (linearNegFlow lam t q).1 =
      Real.exp (-(μ * t)) * (q.2 - μ * q.1) := by
  dsimp only
  set μ := Real.sqrt (-lam)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  rw [linearNegFlow_def, Real.exp_neg, ← Real.cosh_add_sinh (μ * t)]
  dsimp only
  have hcosh_sub : Real.cosh (μ * t) ^ 2 - Real.sinh (μ * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (μ * t)
  have hne : Real.cosh (μ * t) + Real.sinh (μ * t) ≠ 0 :=
    (Real.cosh_add_sinh (μ * t) ▸ Real.exp_pos (μ * t)).ne'
  have hinv : (Real.cosh (μ * t) + Real.sinh (μ * t))⁻¹ =
      Real.cosh (μ * t) - Real.sinh (μ * t) := by
    have hmul : (Real.cosh (μ * t) - Real.sinh (μ * t)) *
        (Real.cosh (μ * t) + Real.sinh (μ * t)) = 1 := by
      linarith [hcosh_sub, show (Real.cosh (μ * t) - Real.sinh (μ * t)) *
        (Real.cosh (μ * t) + Real.sinh (μ * t)) =
        Real.cosh (μ * t) ^ 2 - Real.sinh (μ * t) ^ 2 by ring]
    rw [← one_div]
    exact div_eq_of_eq_mul hne hmul.symm
  rw [hinv]
  have hmul : μ * (q.2 / μ * Real.sinh (μ * t)) = q.2 * Real.sinh (μ * t) := by
    field_simp [hμ.ne']
  linarith [show (Real.cosh (μ * t) - Real.sinh (μ * t)) * (q.2 - μ * q.1) =
    q.1 * μ * Real.sinh (μ * t) + q.2 * Real.cosh (μ * t) -
      μ * q.1 * Real.cosh (μ * t) - q.2 * Real.sinh (μ * t) by ring]

private lemma nonlinearHalfTime_pos_negShoot {p lam u₀ : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu₀ : homoclinicPeak p lam < u₀) :
    0 < nonlinearHalfTime p lam u₀ := by
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀
  have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀_pos (Or.inr hu₀) le_rfl zero_le_one
  rw [nonlinearHalfTime_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun s hs ↦ ?_) zero_lt_one
  have hK : 0 < nonlinearKernel p lam u₀ s :=
    (mul_pos (nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀))
      (by nlinarith [hs.1, hs.2])).trans_le
      (nonlinearKernel_lb_of_one_lt hp hu₀_pos (Ioo_subset_Icc_self hs))
  exact inv_pos.mpr (Real.sqrt_pos.mpr hK)

private lemma nonlinearOrbitByPeak_energy_eq_negShoot {p lam u₀ : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu₀_ho : homoclinicPeak p lam < u₀) {x : ℝ}
    (hx : x ∈ Icc 0 (2 * nonlinearHalfTime p lam u₀)) :
    nonlinearEnergy p lam (nonlinearOrbitByPeak p lam u₀ x)
      (nonlinearOrbitByPeakDeriv p lam u₀ x) = nonlinearEnergy p lam u₀ 0 := by
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀_ho
  set T := nonlinearHalfTime p lam u₀
  have hT_pos : 0 < T := nonlinearHalfTime_pos_negShoot hp hlam hu₀_ho
  obtain ⟨hode, _, _, huT, _, hdT, hpos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀_pos (Or.inr hu₀_ho)
  have hconst := nonlinearEnergy_eq_const_of_ode hp (a := 0) (b := 2 * T)
    (fun t ht ↦ by
      have hd2 := (hode t).2
      rw [nonlinearForce_apply, superlinearPow_of_nonneg hp (hpos_oo t ht).le] at hd2
      exact ⟨(hode t).1, by convert hd2 using 1; ring⟩)
    (continuous_iff_continuousAt.mpr fun t ↦ (hode t).1.continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.continuousAt).continuousOn
    x hx T ⟨hT_pos.le, by linarith⟩
  rwa [huT, hdT] at hconst

private lemma nonlinearHalfTime_sub_le_of_le {p lam u₁ u₂ : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hu₁ : homoclinicPeak p lam < u₁) (hle : u₁ ≤ u₂) :
    nonlinearHalfTime p lam u₁ - nonlinearHalfTime p lam u₂ ≤
      (p + 2) / ((p + 1) * (lam + 2 / (p + 1) * u₁ ^ (p - 1)) ^ (3 / 2 : ℝ)) *
        (Real.pi / 2) * (u₂ ^ (p - 1) - u₁ ^ (p - 1)) := by
  have hu₁_pos : 0 < u₁ := (homoclinicPeak_pos hp hlam).trans hu₁
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans_le hle
  have hu₂_ho : homoclinicPeak p lam < u₂ := hu₁.trans_le hle
  let C₁ : ℝ := lam + 2 / (p + 1) * u₁ ^ (p - 1)
  have hC₁ : 0 < C₁ := nonlinearKernel_peak_coeff_pos hp hu₁_pos (Or.inr hu₁)
  have hC₂ : 0 < lam + 2 / (p + 1) * u₂ ^ (p - 1) :=
    nonlinearKernel_peak_coeff_pos hp hu₂_pos (Or.inr hu₂_ho)
  have hi₁ := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₁_pos (Or.inr hu₁) le_rfl zero_le_one
  have hi₂ := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₂_pos (Or.inr hu₂_ho)
    le_rfl zero_le_one
  have hisin : ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ = Real.pi / 2 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      Real.continuous_arcsin.continuousOn
      (fun s hs ↦ by simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hs.1]) hs.2.ne)
      intervalIntegrable_inv_sqrt_one_sub_sq_01
  let K_const : ℝ := (p + 2) / ((p + 1) * C₁ ^ (3 / 2 : ℝ)) * (u₂ ^ (p - 1) - u₁ ^ (p - 1))
  have hK_nn : 0 ≤ K_const := by
    have hp1 : 0 < p + 1 := by linarith
    have hp2 : 0 < p + 2 := by linarith
    have hpow : u₁ ^ (p - 1) ≤ u₂ ^ (p - 1) :=
      Real.rpow_le_rpow hu₁_pos.le hle (sub_pos.mpr hp).le
    have hC3 : 0 < C₁ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hC₁ _
    dsimp [K_const]; positivity
  have hdom_i : IntervalIntegrable (fun s : ℝ ↦ K_const * (Real.sqrt (1 - s ^ 2))⁻¹)
      volume 0 1 := intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul K_const
  rw [nonlinearHalfTime_def, nonlinearHalfTime_def, ← intervalIntegral.integral_sub hi₁ hi₂]
  calc ∫ s in (0 : ℝ)..1,
          ((Real.sqrt (nonlinearKernel p lam u₁ s))⁻¹ -
            (Real.sqrt (nonlinearKernel p lam u₂ s))⁻¹)
      ≤ ∫ s in (0 : ℝ)..1, K_const * (Real.sqrt (1 - s ^ 2))⁻¹ := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hi₁.sub hi₂) hdom_i ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs hmem
        have hs_lt : s < 1 := lt_of_le_of_ne hmem.2 hs
        have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hmem.1, hs_lt]
        have hK1_lb : C₁ * (1 - s ^ 2) ≤ nonlinearKernel p lam u₁ s :=
          nonlinearKernel_lb_of_one_lt hp hu₁_pos ⟨hmem.1, hs_lt.le⟩
        have hK1_pos : 0 < nonlinearKernel p lam u₁ s := (mul_pos hC₁ h1s2).trans_le hK1_lb
        have hK2_lb : (lam + 2 / (p + 1) * u₂ ^ (p - 1)) * (1 - s ^ 2) ≤
            nonlinearKernel p lam u₂ s :=
          nonlinearKernel_lb_of_one_lt hp hu₂_pos ⟨hmem.1, hs_lt.le⟩
        have hK2_pos : 0 < nonlinearKernel p lam u₂ s := (mul_pos hC₂ h1s2).trans_le hK2_lb
        have hp1 : 0 < p + 1 := by linarith
        have hK1_le_K2 : nonlinearKernel p lam u₁ s ≤ nonlinearKernel p lam u₂ s := by
          rw [nonlinearKernel_apply, nonlinearKernel_apply]
          have hpow : u₁ ^ (p - 1) ≤ u₂ ^ (p - 1) :=
            Real.rpow_le_rpow hu₁_pos.le hle (sub_pos.mpr hp).le
          have hs_pow : 0 ≤ 1 - s ^ (p + 1) :=
            sub_nonneg.mpr (Real.rpow_le_one hmem.1 hs_lt.le (by linarith))
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (div_nonneg zero_le_two hp1.le)) hs_pow
          exact add_le_add_right (by simpa only [mul_assoc] using hm) _
        have hdiff_K : nonlinearKernel p lam u₂ s - nonlinearKernel p lam u₁ s ≤
            2 / (p + 1) * (u₂ ^ (p - 1) - u₁ ^ (p - 1)) * ((p + 2) * (1 - s ^ 2)) := by
          have heq : nonlinearKernel p lam u₂ s - nonlinearKernel p lam u₁ s =
              2 / (p + 1) * (u₂ ^ (p - 1) - u₁ ^ (p - 1)) * (1 - s ^ (p + 1)) := by
            rw [nonlinearKernel_apply, nonlinearKernel_apply]; ring
          rw [heq]
          have hpow : 0 ≤ u₂ ^ (p - 1) - u₁ ^ (p - 1) :=
            sub_nonneg.mpr (Real.rpow_le_rpow hu₁_pos.le hle (sub_pos.mpr hp).le)
          have hrpow_ub : 1 - s ^ (p + 1) ≤ (p + 2) * (1 - s ^ 2) := by
            rcases le_or_gt s (1 / 2) with hs_half | hs_half
            · have hs_nn : 0 ≤ s ^ (p + 1) := Real.rpow_nonneg hmem.1 _
              have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hmem.1]
              have hp_nn : 0 ≤ p * (1 - s ^ 2) := mul_nonneg (by linarith) h1s2.le
              linarith
            · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                (f := fun t : ℝ ↦ t ^ (p + 1))
                (f' := fun t : ℝ ↦ (p + 1) * t ^ p)
                (s := Icc (1 / 2) 1) (C := p + 1)
                (fun t ht ↦ by
                  have hd := (Real.hasDerivAt_rpow_const (p := p + 1)
                    (Or.inl (by linarith [ht.1] : t ≠ 0))).hasDerivWithinAt
                    (s := Icc (1 / 2) 1)
                  rwa [show p + 1 - 1 = p by ring] at hd)
                (fun t ht ↦ by
                  rw [Real.norm_of_nonneg (mul_nonneg hp1.le
                    (Real.rpow_nonneg (by linarith [ht.1]) _))]
                  exact mul_le_of_le_one_right hp1.le
                    (Real.rpow_le_one (by linarith [ht.1]) ht.2 (by linarith)))
                (convex_Icc (1 / 2) 1) ⟨hs_half.le, hs_lt.le⟩ ⟨by norm_num, le_rfl⟩
              rw [Real.one_rpow, Real.norm_of_nonneg (sub_nonneg.mpr
                (Real.rpow_le_one hmem.1 hs_lt.le hp1.le)),
                Real.norm_of_nonneg (sub_nonneg.mpr hs_lt.le)] at hmvt
              have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs_lt.le
              have hprod : (p + 1) * (1 - s) ≤ (p + 2) * ((1 - s) * (1 + s)) :=
                (mul_le_mul_of_nonneg_left (by nlinarith [hmem.1, h1s_nn]) hp1.le).trans
                  (mul_le_mul_of_nonneg_right (by linarith)
                    (mul_nonneg h1s_nn (by linarith [hmem.1])))
              calc 1 - s ^ (p + 1) ≤ (p + 1) * (1 - s) := hmvt
                _ ≤ (p + 2) * ((1 - s) * (1 + s)) := hprod
                _ = (p + 2) * (1 - s ^ 2) := by ring
          exact mul_le_mul_of_nonneg_left hrpow_ub
            (mul_nonneg (div_nonneg zero_le_two hp1.le) hpow)
        have hsq1 : 0 < Real.sqrt (nonlinearKernel p lam u₁ s) := Real.sqrt_pos.mpr hK1_pos
        have hsq2 : 0 < Real.sqrt (nonlinearKernel p lam u₂ s) := Real.sqrt_pos.mpr hK2_pos
        have hsq_le : Real.sqrt (nonlinearKernel p lam u₁ s) ≤
            Real.sqrt (nonlinearKernel p lam u₂ s) := Real.sqrt_le_sqrt hK1_le_K2
        have hsq_diff : Real.sqrt (nonlinearKernel p lam u₂ s) -
            Real.sqrt (nonlinearKernel p lam u₁ s) =
            (nonlinearKernel p lam u₂ s - nonlinearKernel p lam u₁ s) /
              (Real.sqrt (nonlinearKernel p lam u₂ s) +
                Real.sqrt (nonlinearKernel p lam u₁ s)) := by
          apply eq_div_of_mul_eq (by linarith)
          have hmul_sq : (Real.sqrt (nonlinearKernel p lam u₂ s) -
              Real.sqrt (nonlinearKernel p lam u₁ s)) *
              (Real.sqrt (nonlinearKernel p lam u₂ s) +
                Real.sqrt (nonlinearKernel p lam u₁ s)) =
              Real.sqrt (nonlinearKernel p lam u₂ s) ^ 2 -
                Real.sqrt (nonlinearKernel p lam u₁ s) ^ 2 := by ring
          rw [hmul_sq, Real.sq_sqrt hK2_pos.le, Real.sq_sqrt hK1_pos.le]
        have hinv_eq : (Real.sqrt (nonlinearKernel p lam u₁ s))⁻¹ -
            (Real.sqrt (nonlinearKernel p lam u₂ s))⁻¹ =
            (nonlinearKernel p lam u₂ s - nonlinearKernel p lam u₁ s) /
              (Real.sqrt (nonlinearKernel p lam u₁ s) * Real.sqrt (nonlinearKernel p lam u₂ s) *
                (Real.sqrt (nonlinearKernel p lam u₂ s) +
                  Real.sqrt (nonlinearKernel p lam u₁ s))) := by
          have hsum_ne : Real.sqrt (nonlinearKernel p lam u₂ s) +
              Real.sqrt (nonlinearKernel p lam u₁ s) ≠ 0 := by linarith
          rw [inv_sub_inv hsq1.ne' hsq2.ne', hsq_diff]
          field_simp [hsq1.ne', hsq2.ne', hsum_ne]
        rw [hinv_eq]
        have hdenom_lb : 2 * (C₁ * (1 - s ^ 2)) ^ (3 / 2 : ℝ) ≤
            Real.sqrt (nonlinearKernel p lam u₁ s) * Real.sqrt (nonlinearKernel p lam u₂ s) *
              (Real.sqrt (nonlinearKernel p lam u₂ s) +
                Real.sqrt (nonlinearKernel p lam u₁ s)) := by
          have hA : Real.sqrt (C₁ * (1 - s ^ 2)) ≤ Real.sqrt (nonlinearKernel p lam u₁ s) :=
            Real.sqrt_le_sqrt hK1_lb
          have hB : Real.sqrt (C₁ * (1 - s ^ 2)) ≤ Real.sqrt (nonlinearKernel p lam u₂ s) :=
            hA.trans hsq_le
          have hA_pos : 0 < Real.sqrt (C₁ * (1 - s ^ 2)) :=
            Real.sqrt_pos.mpr (mul_pos hC₁ h1s2)
          have hcube : (C₁ * (1 - s ^ 2)) ^ (3 / 2 : ℝ) =
              Real.sqrt (C₁ * (1 - s ^ 2)) * Real.sqrt (C₁ * (1 - s ^ 2)) *
                Real.sqrt (C₁ * (1 - s ^ 2)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add (mul_pos hC₁ h1s2),
              ← Real.rpow_add (mul_pos hC₁ h1s2)]
            norm_num
          rw [hcube]
          have hm1 := mul_le_mul hA hB hA_pos.le hsq1.le
          have hm2 : 2 * Real.sqrt (C₁ * (1 - s ^ 2)) ≤
              Real.sqrt (nonlinearKernel p lam u₂ s) + Real.sqrt (nonlinearKernel p lam u₁ s) := by
            linarith
          calc 2 * (Real.sqrt (C₁ * (1 - s ^ 2)) * Real.sqrt (C₁ * (1 - s ^ 2)) *
                  Real.sqrt (C₁ * (1 - s ^ 2)))
              = (Real.sqrt (C₁ * (1 - s ^ 2)) * Real.sqrt (C₁ * (1 - s ^ 2))) *
                  (2 * Real.sqrt (C₁ * (1 - s ^ 2))) := by ring
            _ ≤ (Real.sqrt (nonlinearKernel p lam u₁ s) *
                  Real.sqrt (nonlinearKernel p lam u₂ s)) *
                  (Real.sqrt (nonlinearKernel p lam u₂ s) +
                    Real.sqrt (nonlinearKernel p lam u₁ s)) :=
                mul_le_mul hm1 hm2 (by positivity) (by positivity)
        have hdenom_pos : 0 < 2 * (C₁ * (1 - s ^ 2)) ^ (3 / 2 : ℝ) := by positivity
        have hdiv_le : (nonlinearKernel p lam u₂ s - nonlinearKernel p lam u₁ s) /
            (Real.sqrt (nonlinearKernel p lam u₁ s) * Real.sqrt (nonlinearKernel p lam u₂ s) *
              (Real.sqrt (nonlinearKernel p lam u₂ s) +
                Real.sqrt (nonlinearKernel p lam u₁ s))) ≤
            (2 / (p + 1) * (u₂ ^ (p - 1) - u₁ ^ (p - 1)) * ((p + 2) * (1 - s ^ 2))) /
              (2 * (C₁ * (1 - s ^ 2)) ^ (3 / 2 : ℝ)) :=
          div_le_div₀
            (mul_nonneg (mul_nonneg (div_nonneg zero_le_two hp1.le)
              (sub_nonneg.mpr (Real.rpow_le_rpow hu₁_pos.le hle (sub_pos.mpr hp).le)))
              (mul_nonneg (by linarith) h1s2.le))
            hdiff_K hdenom_pos hdenom_lb
        refine hdiv_le.trans_eq ?_
        rw [Real.mul_rpow hC₁.le h1s2.le]
        have hpow_split : (1 - s ^ 2) ^ (3 / 2 : ℝ) = (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) := by
          conv_lhs =>
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1s2, Real.rpow_one,
              ← Real.sqrt_eq_rpow]
        rw [hpow_split]
        have hp1_ne : p + 1 ≠ 0 := hp1.ne'
        have hC1_ne : C₁ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hC₁ _).ne'
        have h1s_ne : 1 - s ^ 2 ≠ 0 := h1s2.ne'
        have hsq_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1s2).ne'
        dsimp [K_const]
        field_simp [hp1_ne, hC1_ne, h1s_ne, hsq_ne]
    _ = K_const * (Real.pi / 2) := by rw [intervalIntegral.integral_const_mul, hisin]
    _ = (p + 2) / ((p + 1) * C₁ ^ (3 / 2 : ℝ)) * (Real.pi / 2) *
          (u₂ ^ (p - 1) - u₁ ^ (p - 1)) := by dsimp [K_const]; ring

/-- Hyperbola crossing `(d.15)` and linear connection-time formula `(d.16)`: there exists a point
`(uHat, vHat) ∈ backwardShootingCurve p lam h` in the open first quadrant with `u₁ < uHat < u₀`
and `linearEnergy lam uHat vHat = linearEnergy lam u₁ 0`, and its linear connection time from
`(u₁, 0)` equals `log (uHat / u₁ + √((uHat / u₁)^2 - 1)) / √(-lam)`. -/
theorem exists_mem_backwardShootingCurve_linearEnergy_eq {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    let u₁ := halfTurnPeak p lam h
    let u₀ := fullTurnPeak p lam h
    ∃ uHat vHat : ℝ,
      (uHat, vHat) ∈ backwardShootingCurve p lam h ∧
      0 < uHat ∧ 0 < vHat ∧ u₁ < uHat ∧ uHat < u₀ ∧
      linearEnergy lam uHat vHat = linearEnergy lam u₁ 0 ∧
      linearNegTime lam u₁ uHat =
        Real.log (uHat / u₁ + Real.sqrt ((uHat / u₁) ^ 2 - 1)) / Real.sqrt (-lam) := by
  dsimp only
  set u₁ := halfTurnPeak p lam h
  set u₀ := fullTurnPeak p lam h
  set v₁ := halfTurnVel p lam h
  set v₀ := fullTurnVel p lam h
  set a := (1 - h) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
  have hu₁_pos : 0 < u₁ := halfTurnPeak_pos hp hlam hh
  have hu₀_pos : 0 < u₀ := fullTurnPeak_pos hp hlam hh
  have hu₁_lt_u₀ : u₁ < u₀ := halfTurnPeak_lt_fullTurnPeak hp hlam hh
  have hv₁_lt_v₀ : v₁ < v₀ := halfTurnVel_lt_fullTurnVel hp hlam hh
  obtain ⟨hv₁_pos, hv₁_sq⟩ := halfTurnVel_spec hp hlam hh
  obtain ⟨hv₀_pos, _⟩ := fullTurnVel_spec hp hlam hh
  obtain ⟨hu₁_ho, ht₁⟩ := halfTurnPeak_spec hp hlam hh
  obtain ⟨hu₀_ho, ht₀⟩ := fullTurnPeak_spec hp hlam hh
  obtain ⟨_, _, hv₁_eq, hQ4, hv₀_eq⟩ := forwardShootingMap_quadrants hp hlam hh
  let uFwd : ℝ → ℝ := fun v ↦ (forwardShootingMap p lam a v).1
  let wFwd : ℝ → ℝ := fun v ↦ (forwardShootingMap p lam a v).2
  let g : ℝ → ℝ := fun v ↦ linearEnergy lam (uFwd v) (-wFwd v) - linearEnergy lam u₁ 0
  have hg_cont : ContinuousOn g (Icc v₁ v₀) := by
    have hmap : ContinuousOn (forwardShootingMap p lam a) (Icc v₁ v₀) :=
      (continuousOn_forwardShootingMap hp hlam hh ha_pos.le).mono
        (Icc_subset_Icc_left hv₁_pos.le)
    have hu_c : ContinuousOn uFwd (Icc v₁ v₀) := continuous_fst.comp_continuousOn hmap
    have hw_c : ContinuousOn wFwd (Icc v₁ v₀) := continuous_snd.comp_continuousOn hmap
    exact (((hw_c.neg.pow 2).div_const 2).add
      ((continuousOn_const.mul (hu_c.pow 2)).div_const 2)).sub continuousOn_const
  have hg_v₀ : 0 < g v₀ := by
    dsimp [g, uFwd, wFwd]
    rw [hv₀_eq]
    dsimp only
    have hlam_neg : lam * u₁ ^ 2 / 2 < 0 := by
      have : 0 < (-lam) * u₁ ^ 2 := mul_pos (neg_pos.mpr hlam) (sq_pos_of_pos hu₁_pos)
      linarith
    linarith [sq_pos_of_pos hv₀_pos]
  have hpk_v₁ : peakOfEnergy p lam (v₁ ^ 2 / 2) = u₁ := peakOfEnergy_halfTurnVel hp hlam hh
  have hpk_v₀ : peakOfEnergy p lam (v₀ ^ 2 / 2) = u₀ := peakOfEnergy_fullTurnVel hp hlam hh
  have hex_neg : ∃ vStar ∈ Ioo v₁ v₀, g vStar < 0 := by
    let C₁ : ℝ := lam + 2 / (p + 1) * u₁ ^ (p - 1)
    have hC₁ : 0 < C₁ := nonlinearKernel_peak_coeff_pos hp hu₁_pos (Or.inr hu₁_ho)
    let M_t : ℝ := (p + 2) / ((p + 1) * C₁ ^ (3 / 2 : ℝ)) * (Real.pi / 2)
    have hM_t_nn : 0 ≤ M_t := by
      have hp1 : 0 < p + 1 := by linarith
      have hp2 : 0 < p + 2 := by linarith
      dsimp [M_t]; positivity
    let M_p : ℝ := max ((p - 1) * u₁ ^ (p - 2)) ((p - 1) * u₀ ^ (p - 2))
    have hrpow_lip : ∀ u ∈ Icc u₁ u₀, u ^ (p - 1) - u₁ ^ (p - 1) ≤ M_p * (u - u₁) := by
      intro u hu
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ s ^ (p - 1))
        (f' := fun s : ℝ ↦ (p - 1) * s ^ (p - 2))
        (s := Icc u₁ u₀) (C := M_p)
        (fun s hs ↦ by
          have hd := (Real.hasDerivAt_rpow_const (p := p - 1)
            (Or.inl (hu₁_pos.trans_le hs.1).ne')).hasDerivWithinAt (s := Icc u₁ u₀)
          rwa [show p - 1 - 1 = p - 2 by ring] at hd)
        (fun s hs ↦ by
          have hs_pos : 0 < s := hu₁_pos.trans_le hs.1
          rw [Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hp).le (Real.rpow_nonneg hs_pos.le _))]
          rcases le_or_gt (p - 2) 0 with hp2_le | hp2_gt
          · have hle_u1 : s ^ (p - 2) ≤ u₁ ^ (p - 2) :=
              Real.rpow_le_rpow_of_nonpos hu₁_pos hs.1 hp2_le
            exact (mul_le_mul_of_nonneg_left hle_u1 (sub_pos.mpr hp).le).trans (le_max_left _ _)
          · have hle_u0 : s ^ (p - 2) ≤ u₀ ^ (p - 2) :=
              Real.rpow_le_rpow hs_pos.le hs.2 hp2_gt.le
            exact (mul_le_mul_of_nonneg_left hle_u0 (sub_pos.mpr hp).le).trans (le_max_right _ _))
        (convex_Icc u₁ u₀) ⟨le_rfl, hu₁_lt_u₀.le⟩ hu
      rw [Real.norm_of_nonneg (sub_nonneg.mpr
            (Real.rpow_le_rpow hu₁_pos.le hu.1 (sub_pos.mpr hp).le)),
        Real.norm_of_nonneg (sub_nonneg.mpr hu.1)] at hmvt
      exact hmvt
    let K_drop : ℝ := u₀ ^ (2 * p) * (M_t * M_p) ^ 2 + 1
    have hK_drop_pos : 0 < K_drop := by dsimp [K_drop]; positivity
    have hnl : 0 < -lam := neg_pos.mpr hlam
    let δ : ℝ := min ((u₀ - u₁) / 2) ((-lam) * u₁ / (2 * K_drop))
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hu₁_lt_u₀))
      (div_pos (mul_pos hnl hu₁_pos) (by positivity))
    let uTarget : ℝ := u₁ + δ
    have huTarget_ioo : uTarget ∈ Ioo u₁ u₀ :=
      ⟨by dsimp [uTarget]; linarith,
        by dsimp [uTarget]; linarith [min_le_left ((u₀ - u₁) / 2) ((-lam) * u₁ / (2 * K_drop))]⟩
    have hpk_cont : ContinuousOn (fun v ↦ peakOfEnergy p lam (v ^ 2 / 2)) (Icc v₁ v₀) :=
      (continuousOn_peakOfEnergy hp hlam).comp
        ((continuousOn_id.pow 2).div_const 2) fun v _ ↦ by
          rw [mem_Ici]; positivity
    have hmem_iv : uTarget ∈ (fun v ↦ peakOfEnergy p lam (v ^ 2 / 2)) '' Icc v₁ v₀ :=
      intermediate_value_Icc hv₁_lt_v₀.le hpk_cont
        ⟨hpk_v₁.symm ▸ huTarget_ioo.1.le, hpk_v₀.symm ▸ huTarget_ioo.2.le⟩
    obtain ⟨vStar, hvStar_icc, hvStar_pk⟩ := hmem_iv
    have hvStar_ioo : vStar ∈ Ioo v₁ v₀ := by
      refine ⟨lt_of_le_of_ne hvStar_icc.1 ?_, lt_of_le_of_ne hvStar_icc.2 ?_⟩
      · rintro rfl; dsimp only at hvStar_pk; rw [hpk_v₁] at hvStar_pk; linarith [huTarget_ioo.1]
      · rintro rfl; dsimp only at hvStar_pk; rw [hpk_v₀] at hvStar_pk; linarith [huTarget_ioo.2]
    refine ⟨vStar, hvStar_ioo, ?_⟩
    have hvStar_pos : 0 < vStar := hv₁_pos.trans hvStar_ioo.1
    set uPk := peakOfEnergy p lam (vStar ^ 2 / 2)
    have huPk_eq : uPk = uTarget := hvStar_pk
    have hu₁_lt_uPk : u₁ < uPk := huPk_eq ▸ huTarget_ioo.1
    have huPk_lt_u₀ : uPk < u₀ := huPk_eq ▸ huTarget_ioo.2
    have huPk_ho : homoclinicPeak p lam < uPk := hu₁_ho.trans hu₁_lt_uPk
    have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
    set T := nonlinearHalfTime p lam uPk
    have hT_pos : 0 < T := nonlinearHalfTime_pos_negShoot hp hlam huPk_ho
    have hT_lt_a : T < a := by
      rw [show a = nonlinearHalfTime p lam u₁ from ht₁.symm]
      exact strictAntiOn_nonlinearHalfTime hp ⟨hu₁_pos, Or.inr hu₁_ho⟩
        ⟨huPk_pos, Or.inr huPk_ho⟩ hu₁_lt_uPk
    have ha_lt_2T : a < 2 * T := by
      have hlt := strictAntiOn_nonlinearHalfTime hp ⟨huPk_pos, Or.inr huPk_ho⟩
        ⟨hu₀_pos, Or.inr hu₀_ho⟩ huPk_lt_u₀
      dsimp [a]; linarith [ht₀]
    have hu_eq : uFwd vStar = nonlinearOrbitByPeak p lam uPk a := by
      dsimp [uFwd]; rw [forwardShootingMap_of_pos hvStar_pos]
    have hw_eq : wFwd vStar = nonlinearOrbitByPeakDeriv p lam uPk a := by
      dsimp [wFwd]; rw [forwardShootingMap_of_pos hvStar_pos]
    have hu_pos : 0 < uFwd vStar := (hQ4 vStar hvStar_ioo).1
    have hu_le_uPk : uFwd vStar ≤ uPk := by
      obtain ⟨_, hmem, _, _, _, _, _, _⟩ :=
        nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)
      rw [hu_eq]; exact (hmem a).2
    obtain ⟨hode, _, _, huT, _, hdT, hpos_oo, _⟩ :=
      nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)
    have hdu_lb : ∀ t ∈ Icc T a, -u₀ ^ p * (t - T) ≤ nonlinearOrbitByPeakDeriv p lam uPk t := by
      intro t ht
      have hforce_cont :
          Continuous (fun s ↦ nonlinearForce p lam (nonlinearOrbitByPeak p lam uPk s)) :=
        (continuous_nonlinearForce hp.le lam).comp
          (continuous_iff_continuousAt.mpr fun s ↦ (hode s).1.continuousAt)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (continuous_iff_continuousAt.mpr fun s ↦ (hode s).2.continuousAt).continuousOn
        (fun s _ ↦ (hode s).2) (hforce_cont.intervalIntegrable T t)
      rw [hdT, sub_zero] at hftc
      have hint_lb : ∫ _ in T..t, (-u₀ ^ p) ≤
          ∫ s in T..t, nonlinearForce p lam (nonlinearOrbitByPeak p lam uPk s) := by
        refine intervalIntegral.integral_mono_on ht.1
          intervalIntegrable_const (hforce_cont.intervalIntegrable T t) fun s hs ↦ ?_
        have hs_oo : s ∈ Ioo 0 (2 * T) :=
          ⟨hT_pos.trans_le hs.1, (hs.2.trans ht.2).trans_lt ha_lt_2T⟩
        have hs_pos : 0 < nonlinearOrbitByPeak p lam uPk s := hpos_oo s hs_oo
        have hs_le : nonlinearOrbitByPeak p lam uPk s ≤ u₀ :=
          ((nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)).2.1 s).2.trans
            huPk_lt_u₀.le
        rw [nonlinearForce_apply, superlinearPow_of_nonneg hp hs_pos.le]
        have hlam_term : 0 ≤ (-lam) * nonlinearOrbitByPeak p lam uPk s :=
          mul_nonneg hnl.le hs_pos.le
        have hpow_le : nonlinearOrbitByPeak p lam uPk s ^ p ≤ u₀ ^ p :=
          Real.rpow_le_rpow hs_pos.le hs_le (by linarith)
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_lb
      linarith
    have hdrop_le : uPk - uFwd vStar ≤ u₀ ^ p * (a - T) ^ 2 := by
      have hderiv_cont : Continuous (nonlinearOrbitByPeakDeriv p lam uPk) :=
        continuous_iff_continuousAt.mpr fun s ↦ (hode s).2.continuousAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_lt_a.le
        (continuous_iff_continuousAt.mpr fun s ↦ (hode s).1.continuousAt).continuousOn
        (fun s _ ↦ (hode s).1) (hderiv_cont.intervalIntegrable T a)
      rw [huT, ← hu_eq] at hftc
      have hint_lb : ∫ _ in T..a, (-u₀ ^ p * (a - T)) ≤
          ∫ t in T..a, nonlinearOrbitByPeakDeriv p lam uPk t := by
        refine intervalIntegral.integral_mono_on hT_lt_a.le intervalIntegrable_const
          (hderiv_cont.intervalIntegrable T a) fun t ht ↦ ?_
        have h1 := hdu_lb t ht
        have h2 : -u₀ ^ p * (a - T) ≤ -u₀ ^ p * (t - T) :=
          mul_le_mul_of_nonpos_left (by linarith [ht.2])
            (neg_nonpos.mpr (Real.rpow_nonneg hu₀_pos.le p))
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_lb
      linarith
    have haT_le : a - T ≤ M_t * M_p * δ := by
      have h1 : a - T ≤ M_t * (uPk ^ (p - 1) - u₁ ^ (p - 1)) := by
        rw [show a = nonlinearHalfTime p lam u₁ from ht₁.symm]
        exact nonlinearHalfTime_sub_le_of_le hp hlam hu₁_ho hu₁_lt_uPk.le
      have h2 := hrpow_lip uPk ⟨hu₁_lt_uPk.le, huPk_lt_u₀.le⟩
      have hδ_eq : uPk - u₁ = δ := by dsimp [uTarget] at huPk_eq; linarith
      rw [hδ_eq] at h2
      calc a - T ≤ M_t * (uPk ^ (p - 1) - u₁ ^ (p - 1)) := h1
        _ ≤ M_t * (M_p * δ) := mul_le_mul_of_nonneg_left h2 hM_t_nn
        _ = M_t * M_p * δ := by ring
    have hdrop_δ : uPk - uFwd vStar ≤ u₀ ^ p * (M_t * M_p) ^ 2 * δ ^ 2 := by
      have hsq : (a - T) ^ 2 ≤ (M_t * M_p * δ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) haT_le 2
      calc uPk - uFwd vStar ≤ u₀ ^ p * (a - T) ^ 2 := hdrop_le
        _ ≤ u₀ ^ p * (M_t * M_p * δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hu₀_pos.le _)
        _ = u₀ ^ p * (M_t * M_p) ^ 2 * δ ^ 2 := by ring
    have hE_orb := nonlinearOrbitByPeak_energy_eq_negShoot hp hlam huPk_ho ⟨ha_pos.le, ha_lt_2T.le⟩
    rw [← hu_eq, ← hw_eq] at hE_orb
    have hE_uPk : nonlinearEnergy p lam uPk 0 = vStar ^ 2 / 2 :=
      (peakOfEnergy_spec hp hlam (by positivity)).2
    have hg_id : g vStar =
        lam / 2 * (uPk ^ 2 - u₁ ^ 2) + 1 / (p + 1) * (uPk ^ (p + 1) - uFwd vStar ^ (p + 1)) := by
      dsimp [g]
      rw [nonlinearEnergy_apply, nonlinearEnergy_apply] at hE_orb
      simp only [zero_pow two_ne_zero, zero_div, zero_add] at hE_orb
      have h1 : lam / 2 * (uPk ^ 2 - u₁ ^ 2) = lam * uPk ^ 2 / 2 - lam * u₁ ^ 2 / 2 := by ring
      have h2 : 1 / (p + 1) * (uPk ^ (p + 1) - uFwd vStar ^ (p + 1)) =
          uPk ^ (p + 1) / (p + 1) - uFwd vStar ^ (p + 1) / (p + 1) := by ring
      rw [h1, h2]
      linarith [show (-wFwd vStar) ^ 2 / 2 = wFwd vStar ^ 2 / 2 by ring]
    have hpow_diff : 1 / (p + 1) * (uPk ^ (p + 1) - uFwd vStar ^ (p + 1)) ≤
        u₀ ^ p * (uPk - uFwd vStar) := by
      have hp1 : 0 < p + 1 := by linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ s ^ (p + 1))
        (f' := fun s : ℝ ↦ (p + 1) * s ^ p)
        (s := Icc (uFwd vStar) uPk) (C := (p + 1) * u₀ ^ p)
        (fun s hs ↦ by
          have hd := (Real.hasDerivAt_rpow_const (p := p + 1)
            (Or.inl (hu_pos.trans_le hs.1).ne')).hasDerivWithinAt
            (s := Icc (uFwd vStar) uPk)
          rwa [show p + 1 - 1 = p by ring] at hd)
        (fun s hs ↦ by
          have hs_pos : 0 < s := hu_pos.trans_le hs.1
          rw [Real.norm_of_nonneg (mul_nonneg hp1.le (Real.rpow_nonneg hs_pos.le _))]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hs_pos.le (hs.2.trans huPk_lt_u₀.le) (by linarith)) hp1.le)
        (convex_Icc (uFwd vStar) uPk) ⟨le_rfl, hu_le_uPk⟩ ⟨hu_le_uPk, le_rfl⟩
      rw [Real.norm_of_nonneg (sub_nonneg.mpr
            (Real.rpow_le_rpow hu_pos.le hu_le_uPk hp1.le)),
        Real.norm_of_nonneg (sub_nonneg.mpr hu_le_uPk)] at hmvt
      have hdiv := div_le_div_of_nonneg_right hmvt hp1.le
      have hid1 : (uPk ^ (p + 1) - uFwd vStar ^ (p + 1)) / (p + 1) =
          1 / (p + 1) * (uPk ^ (p + 1) - uFwd vStar ^ (p + 1)) := by ring
      have hid2 : (p + 1) * u₀ ^ p * (uPk - uFwd vStar) / (p + 1) =
          u₀ ^ p * (uPk - uFwd vStar) := by field_simp [hp1.ne']
      rwa [hid1, hid2] at hdiv
    have hterm2 : 1 / (p + 1) * (uPk ^ (p + 1) - uFwd vStar ^ (p + 1)) ≤
        K_drop * δ ^ 2 := by
      calc 1 / (p + 1) * (uPk ^ (p + 1) - uFwd vStar ^ (p + 1))
          ≤ u₀ ^ p * (uPk - uFwd vStar) := hpow_diff
        _ ≤ u₀ ^ p * (u₀ ^ p * (M_t * M_p) ^ 2 * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hdrop_δ (Real.rpow_nonneg hu₀_pos.le _)
        _ = (u₀ ^ p * u₀ ^ p) * (M_t * M_p) ^ 2 * δ ^ 2 := by ring
        _ = u₀ ^ (2 * p) * (M_t * M_p) ^ 2 * δ ^ 2 := by
            rw [← Real.rpow_add hu₀_pos, show p + p = 2 * p by ring]
        _ ≤ K_drop * δ ^ 2 := by
            have hadd : u₀ ^ (2 * p) * (M_t * M_p) ^ 2 * δ ^ 2 + δ ^ 2 = K_drop * δ ^ 2 := by
              dsimp [K_drop]; ring
            linarith [sq_nonneg δ]
    have hterm1 : lam / 2 * (uPk ^ 2 - u₁ ^ 2) ≤ -((-lam) * u₁) * δ := by
      have hδ_eq : uPk - u₁ = δ := by dsimp [uTarget] at huPk_eq; linarith
      have hprod : 2 * u₁ * δ ≤ uPk ^ 2 - u₁ ^ 2 := by
        have : uPk ^ 2 - u₁ ^ 2 = (uPk + u₁) * (uPk - u₁) := by ring
        rw [this, hδ_eq]
        have hsum : 2 * u₁ ≤ uPk + u₁ := by linarith
        exact mul_le_mul_of_nonneg_right hsum hδ_pos.le
      have hm := mul_le_mul_of_nonpos_left hprod (by linarith : lam / 2 ≤ 0)
      linarith
    have hδ_small : K_drop * δ ^ 2 < (-lam) * u₁ * δ := by
      have hle : δ ≤ (-lam) * u₁ / (2 * K_drop) :=
        min_le_right ((u₀ - u₁) / 2) ((-lam) * u₁ / (2 * K_drop))
      have h1 : δ * (2 * K_drop) ≤ (-lam) * u₁ := (le_div_iff₀ (by positivity)).mp hle
      have h2 : K_drop * δ < (-lam) * u₁ := by linarith [mul_pos hK_drop_pos hδ_pos]
      calc K_drop * δ ^ 2 = (K_drop * δ) * δ := by ring
        _ < ((-lam) * u₁) * δ := mul_lt_mul_of_pos_right h2 hδ_pos
    rw [hg_id]
    linarith
  obtain ⟨vStar, hvStar_ioo, hvStar_neg⟩ := hex_neg
  obtain ⟨vHat, hvHat_sub, hg_zero⟩ := intermediate_value_Icc hvStar_ioo.2.le
    (hg_cont.mono (Icc_subset_Icc_left hvStar_ioo.1.le)) ⟨hvStar_neg.le, hg_v₀.le⟩
  have hvHat_ioo : vHat ∈ Ioo v₁ v₀ := by
    refine ⟨hvStar_ioo.1.trans_le hvHat_sub.1, lt_of_le_of_ne hvHat_sub.2 ?_⟩
    rintro rfl; linarith [hg_v₀, hg_zero]
  set uHat := uFwd vHat
  set vHat_y := -wFwd vHat
  have huHat_pos : 0 < uHat := (hQ4 vHat hvHat_ioo).1
  have hvHat_y_pos : 0 < vHat_y := neg_pos.mpr (hQ4 vHat hvHat_ioo).2
  have hvHat_pos : 0 < vHat := hv₁_pos.trans hvHat_ioo.1
  have huHat_lt_u₀ : uHat < u₀ := by
    set uPk := peakOfEnergy p lam (vHat ^ 2 / 2)
    have huPk_lt : uPk < u₀ := by
      rw [← hpk_v₀]
      exact strictMonoOn_peakOfEnergy hp hlam
        (show (0 : ℝ) ≤ vHat ^ 2 / 2 by positivity)
        (show (0 : ℝ) ≤ v₀ ^ 2 / 2 by positivity)
        (div_lt_div_of_pos_right ((sq_lt_sq₀ hvHat_pos.le hv₀_pos.le).mpr hvHat_ioo.2)
          zero_lt_two)
    have huPk_ho : homoclinicPeak p lam < uPk := by
      refine hu₁_ho.trans ?_
      rw [← peakOfEnergy_halfTurnVel hp hlam hh]
      exact strictMonoOn_peakOfEnergy hp hlam
        (show (0 : ℝ) ≤ v₁ ^ 2 / 2 by positivity)
        (show (0 : ℝ) ≤ vHat ^ 2 / 2 by positivity)
        (div_lt_div_of_pos_right ((sq_lt_sq₀ hv₁_pos.le hvHat_pos.le).mpr hvHat_ioo.1)
          zero_lt_two)
    have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
    have hu_le : uHat ≤ uPk := by
      dsimp [uHat, uFwd]
      rw [forwardShootingMap_of_pos hvHat_pos]
      exact ((nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)).2.1 a).2
    exact hu_le.trans_lt huPk_lt
  have hE_eq : linearEnergy lam uHat vHat_y = linearEnergy lam u₁ 0 := sub_eq_zero.mp hg_zero
  have hu₁_lt_uHat : u₁ < uHat := by
    have hE_expand := hE_eq
    simp only [linearEnergy_apply, zero_pow two_ne_zero, zero_div, zero_add] at hE_expand
    have hnl : 0 < -lam := neg_pos.mpr hlam
    have hsq_lt : u₁ ^ 2 < uHat ^ 2 := by nlinarith [sq_pos_of_pos hvHat_y_pos]
    exact (sq_lt_sq₀ hu₁_pos.le huHat_pos.le).mp hsq_lt
  have hmem_back : (uHat, vHat_y) ∈ backwardShootingCurve p lam h := by
    rw [mem_backwardShootingCurve_iff]
    dsimp [uHat, vHat_y]
    rw [neg_neg]
    exact mem_forwardShootingCurve_iff.mpr ⟨vHat, ⟨hvHat_pos.le, hvHat_ioo.2.le⟩, rfl⟩
  exact ⟨uHat, vHat_y, hmem_back, huHat_pos, hvHat_y_pos, hu₁_lt_uHat, huHat_lt_u₀,
    hE_eq, linearNegTime_eq_log hlam hu₁_pos hu₁_lt_uHat.le⟩

/-- Asymptotic threshold `(d.18)` + `(d.16)`: for `1 < p` and `h ∈ (0, 1)`, there exists
`lamStar < 0` such that for all `lam ≤ lamStar`, both `linearNegTime lam u₁ u₀ < h` and the
hyperbolic expansion factor `exp (√(-lam) * h)` exceeds the backward-curve light-cone ratio bound
on `[halfTurnVel p lam h, fullTurnVel p lam h]`. -/
theorem exists_threshold_neg_lam_linearTime_lt {p h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ lamStar < (0 : ℝ), ∀ lam ≤ lamStar,
      linearNegTime lam (halfTurnPeak p lam h) (fullTurnPeak p lam h) < h ∧
      ∀ vTilde ∈ Icc (halfTurnVel p lam h) (fullTurnVel p lam h),
        (let q := forwardShootingMap p lam ((1 - h) / 2) vTilde;
        -q.2 + Real.sqrt (-lam) * q.1 <
          Real.exp (Real.sqrt (-lam) * h) * (Real.sqrt (-lam) * halfTurnPeak p lam h)) := by
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_upper_bound_rescaledFullPeak hp hh (lamStar := -1)
    (by norm_num)
  have hp1 : 0 < p + 1 := by linarith
  let Q₀ : ℝ := M * (2 / (p + 1)) ^ (1 / (p - 1))
  have hQ₀_pos : 0 < Q₀ := by dsimp [Q₀]; positivity
  let K : ℝ := 2 * ((Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) + 1) * Q₀) + 2
  have hK_gt2 : 2 < K := by
    have hnn : 0 < 2 * ((Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) + 1) * Q₀) := by positivity
    dsimp [K]; linarith
  have hK_gt1 : 1 < K := by linarith
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt1
  let B_mu : ℝ := (Real.log K + 1) / h
  let lamStar : ℝ := -max 1 (B_mu ^ 2)
  have hlamStar_neg : lamStar < 0 := by
    dsimp [lamStar]; linarith [le_max_left (1 : ℝ) (B_mu ^ 2)]
  refine ⟨lamStar, hlamStar_neg, fun lam hlam_le ↦ ?_⟩
  have hlam_le_neg1 : lam ≤ -1 := by
    have : 1 ≤ max 1 (B_mu ^ 2) := le_max_left 1 (B_mu ^ 2)
    dsimp [lamStar] at hlam_le; linarith
  have hlam : lam < 0 := hlam_le_neg1.trans_lt (by norm_num)
  have hnl : 0 < -lam := neg_pos.mpr hlam
  set μ := Real.sqrt (-lam)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hnl
  have hB_le_μ : B_mu ≤ μ := by
    have hsq : B_mu ^ 2 ≤ -lam := by
      have : B_mu ^ 2 ≤ max 1 (B_mu ^ 2) := le_max_right 1 (B_mu ^ 2)
      dsimp [lamStar] at hlam_le; linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hlogK_lt : Real.log K < μ * h := by
    have hm := (div_le_iff₀ hh.1).mp hB_le_μ
    linarith
  have hK_lt_exp : K < Real.exp (μ * h) := by
    rw [← Real.exp_log hK_pos]
    exact Real.exp_lt_exp.mpr hlogK_lt
  obtain ⟨hκ_lt_M, hquot_lt_Q₀⟩ := hM_bound lam hlam_le_neg1
  set u₁ := halfTurnPeak p lam h
  set u₀ := fullTurnPeak p lam h
  set v₁ := halfTurnVel p lam h
  set v₀ := fullTurnVel p lam h
  have hu₁_pos : 0 < u₁ := halfTurnPeak_pos hp hlam hh
  have hu₀_pos : 0 < u₀ := fullTurnPeak_pos hp hlam hh
  have hu₁_lt_u₀ : u₁ < u₀ := halfTurnPeak_lt_fullTurnPeak hp hlam hh
  have hv₁_pos : 0 < v₁ := (halfTurnVel_spec hp hlam hh).1
  obtain ⟨hv₀_pos, hv₀_sq⟩ := fullTurnVel_spec hp hlam hh
  obtain ⟨hu₀_ho, ht₀⟩ := fullTurnPeak_spec hp hlam hh
  have hu₀_lt_Q₀ : u₀ < Q₀ * u₁ := (div_lt_iff₀ hu₁_pos).mp hquot_lt_Q₀
  refine ⟨?_, fun vTilde hvTilde ↦ ?_⟩
  · rw [linearNegTime_eq_arcosh hlam hu₁_pos hu₁_lt_u₀.le, div_lt_iff₀ hμ_pos]
    have harg_lt : u₀ / u₁ < Real.cosh (μ * h) := by
      have hQ₀_le_K2 : Q₀ < K / 2 := by
        have hnn : 0 ≤ Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) * Q₀ := by positivity
        dsimp [K]; linarith
      have hcosh_lb : Real.exp (μ * h) / 2 < Real.cosh (μ * h) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(μ * h))]
      linarith
    have h1_le : 1 ≤ u₀ / u₁ := (one_le_div hu₁_pos).mpr hu₁_lt_u₀.le
    calc Real.arcosh (u₀ / u₁)
        < Real.arcosh (Real.cosh (μ * h)) :=
          (Real.arcosh_lt_arcosh (zero_lt_one.trans_le h1_le)
            (zero_lt_one.trans (h1_le.trans_lt harg_lt))).mpr harg_lt
      _ = h * μ := by rw [Real.arcosh_cosh (mul_nonneg hμ_pos.le hh.1.le), mul_comm]
  · dsimp only
    set a := (1 - h) / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
    have hvTilde_pos : 0 < vTilde := hv₁_pos.trans_le hvTilde.1
    set uPk := peakOfEnergy p lam (vTilde ^ 2 / 2)
    have huPk_le_u₀ : uPk ≤ u₀ := by
      change uPk ≤ fullTurnPeak p lam h
      rw [← peakOfEnergy_fullTurnVel hp hlam hh]
      exact (strictMonoOn_peakOfEnergy hp hlam).monotoneOn
        (show (0 : ℝ) ≤ vTilde ^ 2 / 2 by positivity)
        (show (0 : ℝ) ≤ v₀ ^ 2 / 2 by positivity)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hvTilde_pos.le hvTilde.2 2)
          zero_le_two)
    have huPk_ho : homoclinicPeak p lam < uPk := by
      refine (halfTurnPeak_spec hp hlam hh).1.trans_le ?_
      rw [← peakOfEnergy_halfTurnVel hp hlam hh]
      exact (strictMonoOn_peakOfEnergy hp hlam).monotoneOn
        (show (0 : ℝ) ≤ v₁ ^ 2 / 2 by positivity)
        (show (0 : ℝ) ≤ vTilde ^ 2 / 2 by positivity)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv₁_pos.le hvTilde.1 2)
          zero_le_two)
    have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
    have ha_le_2T : a ≤ 2 * nonlinearHalfTime p lam uPk := by
      have hle := (strictAntiOn_nonlinearHalfTime hp).antitoneOn
        ⟨huPk_pos, Or.inr huPk_ho⟩ ⟨hu₀_pos, Or.inr hu₀_ho⟩ huPk_le_u₀
      linarith [show 2 * nonlinearHalfTime p lam u₀ = a from ht₀]
    set q := forwardShootingMap p lam a vTilde
    have hq_eq : q =
        (nonlinearOrbitByPeak p lam uPk a, nonlinearOrbitByPeakDeriv p lam uPk a) := by
      dsimp [q]; rw [forwardShootingMap_of_pos hvTilde_pos]
    have hq1_le : q.1 ≤ u₀ := by
      rw [hq_eq]
      exact ((nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)).2.1 a).2.trans
        huPk_le_u₀
    have hE_q := nonlinearOrbitByPeak_energy_eq_negShoot hp hlam huPk_ho ⟨ha_pos.le, ha_le_2T⟩
    have hE_uPk : nonlinearEnergy p lam uPk 0 = vTilde ^ 2 / 2 :=
      (peakOfEnergy_spec hp hlam (by positivity)).2
    have hq2_sq : q.2 ^ 2 ≤ 2 / (p + 1) * u₀ ^ (p + 1) := by
      have h1 : q.2 ^ 2 / 2 + lam * q.1 ^ 2 / 2 + q.1 ^ (p + 1) / (p + 1) = vTilde ^ 2 / 2 := by
        rw [hq_eq, ← hE_uPk, ← nonlinearEnergy_apply]
        exact hE_q
      have hq1_nn : 0 ≤ q.1 := by
        obtain ⟨_, _, hv₁_eq, hQ4, hv₀_eq⟩ := forwardShootingMap_quadrants hp hlam hh
        rcases eq_or_lt_of_le hvTilde.1 with heq | hgt
        · dsimp [q]; rw [← heq, hv₁_eq]; exact hu₁_pos.le
        · rcases eq_or_lt_of_le hvTilde.2 with heq | hlt
          · dsimp [q]; rw [heq, hv₀_eq]
          · exact (hQ4 vTilde ⟨hgt, hlt⟩).1.le
      have hvTilde_sq : vTilde ^ 2 / 2 ≤ lam * u₀ ^ 2 / 2 + u₀ ^ (p + 1) / (p + 1) := by
        have hv₀_eq' : v₀ ^ 2 / 2 = lam * u₀ ^ 2 / 2 + u₀ ^ (p + 1) / (p + 1) := by
          simpa [u₀, v₀, nonlinearEnergy_apply] using hv₀_sq
        linarith [div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hvTilde_pos.le hvTilde.2 2) zero_le_two]
      have hq1_sq : (-lam) * q.1 ^ 2 / 2 ≤ (-lam) * u₀ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq1_nn hq1_le 2) hnl.le
        linarith
      have hq1_pow_nn : 0 ≤ q.1 ^ (p + 1) / (p + 1) :=
        div_nonneg (Real.rpow_nonneg hq1_nn _) hp1.le
      have hq2_half : q.2 ^ 2 / 2 ≤ u₀ ^ (p + 1) / (p + 1) := by linarith
      linarith [show 2 / (p + 1) * u₀ ^ (p + 1) = 2 * (u₀ ^ (p + 1) / (p + 1)) by ring]
    have hu₀_pow : u₀ ^ (p + 1) = rescaledFullPeak p lam h ^ (p - 1) * (μ * u₀) ^ 2 := by
      have hκ_eq : rescaledFullPeak p lam h ^ (p - 1) = u₀ ^ (p - 1) / (-lam) := by
        rw [rescaledFullPeak_apply, Real.mul_rpow hu₀_pos.le (Real.rpow_nonneg hnl.le _),
          ← Real.rpow_mul hnl.le, show -1 / (p - 1) * (p - 1) = -1 by
            field_simp [(sub_pos.mpr hp).ne'],
          Real.rpow_neg_one, div_eq_mul_inv]
      have hμ_sq : μ ^ 2 = -lam := Real.sq_sqrt hnl.le
      have hu₀_split : u₀ ^ (p + 1) = u₀ ^ (p - 1) * u₀ ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hu₀_pos]
        congr 1; ring
      rw [hu₀_split, hκ_eq, mul_pow, hμ_sq]
      field_simp [hlam.ne]
    have hκ_pow_le : rescaledFullPeak p lam h ^ (p - 1) ≤ M ^ (p - 1) :=
      Real.rpow_le_rpow (by rw [rescaledFullPeak_apply]; positivity)
        hκ_lt_M.le (sub_pos.mpr hp).le
    have hq2_abs : -q.2 ≤ (Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2)) * (μ * u₀) := by
      have hsq_ub : q.2 ^ 2 ≤ ((Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2)) * (μ * u₀)) ^ 2 := by
        have hM_sq : (M ^ ((p - 1) / 2)) ^ 2 = M ^ (p - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
          congr 1; norm_num
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hM_sq]
        rw [hu₀_pow] at hq2_sq
        have hm := mul_le_mul_of_nonneg_left hκ_pow_le
          (by positivity : 0 ≤ 2 / (p + 1) * (μ * u₀) ^ 2)
        linarith
      have hrhs_nn : 0 ≤ (Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2)) * (μ * u₀) := by
        positivity
      by_contra! hlt
      have hpow_lt :
          ((Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2)) * (μ * u₀)) ^ 2 < (-q.2) ^ 2 :=
        pow_lt_pow_left₀ hlt hrhs_nn two_ne_zero
      linarith [neg_sq q.2]
    have hsum_le : -q.2 + μ * q.1 < K * (μ * u₁) := by
      have h1 : -q.2 + μ * q.1 ≤
          (Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) + 1) * (μ * u₀) := by
        have := mul_le_mul_of_nonneg_left hq1_le hμ_pos.le
        linarith
      have h2 : μ * u₀ < Q₀ * (μ * u₁) := by
        have := mul_lt_mul_of_pos_left hu₀_lt_Q₀ hμ_pos
        linarith
      have hfac_pos : 0 < Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) + 1 := by positivity
      have h3 : (Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) + 1) * (μ * u₀) <
          ((Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) + 1) * Q₀) * (μ * u₁) := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left h2 hfac_pos
      have hK_gt : (Real.sqrt (2 / (p + 1)) * M ^ ((p - 1) / 2) + 1) * Q₀ < K := by
        dsimp [K]; linarith
      exact h1.trans_lt (h3.trans (mul_lt_mul_of_pos_right hK_gt (mul_pos hμ_pos hu₁_pos)))
    exact hsum_le.trans (mul_lt_mul_of_pos_right hK_lt_exp (mul_pos hμ_pos hu₁_pos))

end Papers.arxiv_2505_00431

end

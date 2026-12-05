module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.SpacetimeNormalMode

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compactly Supported Tangential Regularity and Operator Product Identities

This module provides reusable compact-support regularity, Fourier–Laplace product, and separated
differential-operator lemmas for `TangentialFourierReg`, `TangentialConvectiveReg`,
`NormalParametricFourierReg`, `dampedTimeOp`, `dampedConvectiveOp`, and `spatialLaplacian_xz`
supporting Section 2–3 classical counterexamples in
`Papers/arxiv_2504_18303/Section3Counterexamples.lean`, under standard Lean axioms.

## Main declarations

- **Compactly supported tangential regularity**: `hasCompactSupport_tangentialFourierReg`,
  `hasCompactSupport_tangentialConvectiveReg`, `compactSupport2d_normalParametricFourierReg`,
  `exists_compactSupport_unitBump_pair`.
- **Separated-variable differential and Fourier identities**: `contDiff_infty_deriv_t`,
  `contDiff_infty_deriv_x`, `contDiff_dampedTimeOp_liftFront1D`,
  `dampedTimeOp_liftFront1D_zero_outside`, `contDiff_dampedTimeOp_iter2_liftFront1D`,
  `dampedTimeOp_iter2_liftFront1D_zero_outside`, `product_spatialLaplacian_xz`,
  `dampedConvectiveOp_iter2_const_mul`, `product_dampedConvectiveOp_iter2`,
  `product_tangentialFourier2D`, `contDiff_infty_dampedConvective_const`,
  `dampedConvective_const_zero_outside`, `deriv_t_zero_outside_box`, `deriv_x_zero_outside_box`,
  `boundedSupport_zero_outside_box`.

## Source correspondence

Supporting compact-support regularity and product-operator bridge for the Section 2–3 system
`(3.5*)`–`(3.10*)` and `(4.1*)`–`(4.14)` of `main.tex`
(`arXiv:2504.18303v1`).

## Formalization Notes

None; see `Papers/arxiv_2504_18303/Section3Counterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Complex Filter MeasureTheory Set Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Compact-Support Vanishing, Smoothness, and Tangential Regularity -/

/-- Any function $u(t, x_1)$ vanishing outside $[-R, R]^2$ has compact support on $\mathbb{R}^2$.
-/
theorem boundedSupport_zero_outside_box {R : ℝ} {u : ℝ → ℝ → ℝ}
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → u t x₁ = 0) :
    HasCompactSupport (Function.uncurry u) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) ?_
  intro ⟨t, x₁⟩ ht
  rw [Function.mem_support] at ht
  have htR : |t| ≤ R := by
    by_contra h
    exact ht (hsupp t x₁ (Or.inl (lt_of_not_ge h)))
  have hxR : |x₁| ≤ R := by
    by_contra h
    exact ht (hsupp t x₁ (Or.inr (lt_of_not_ge h)))
  exact ⟨abs_le.mp htR, abs_le.mp hxR⟩

/-- Time derivative of a function vanishing outside $[-R, R]^2$ vanishes outside $[-R, R]^2$. -/
theorem deriv_t_zero_outside_box {R : ℝ} {u : ℝ → ℝ → ℝ}
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → u t x₁ = 0) :
    ∀ t x₁, |t| > R ∨ |x₁| > R → deriv (fun s ↦ u s x₁) t = 0 := by
  intro t x₁ h
  rcases h with ht | hx
  · have hev : (fun s ↦ u s x₁) =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
      exact hsupp s x₁ (Or.inl hs)
    rw [hev.deriv_eq]; simp
  · have hfn : (fun s ↦ u s x₁) = 0 := funext fun s ↦ hsupp s x₁ (Or.inr hx)
    rw [hfn]; simp

/-- Spatial $x_1$-derivative of a function vanishing outside $[-R, R]^2$ vanishes outside
$[-R, R]^2$. -/
theorem deriv_x_zero_outside_box {R : ℝ} {u : ℝ → ℝ → ℝ}
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → u t x₁ = 0) :
    ∀ t x₁, |t| > R ∨ |x₁| > R → deriv (u t) x₁ = 0 := by
  intro t x₁ h
  rcases h with ht | hx
  · have hfn : u t = 0 := funext fun r ↦ hsupp t r (Or.inl ht)
    rw [hfn]; simp
  · have hev : u t =ᶠ[𝓝 x₁] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with r hr
      exact hsupp t r (Or.inr hr)
    rw [hev.deriv_eq]; simp

private lemma partialDeriv_t_apply {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t x₁ : ℝ) :
    deriv (fun s ↦ u s x₁) t = fderiv ℝ (Function.uncurry u) (t, x₁) (1, 0) := by
  have hd : DifferentiableAt ℝ (Function.uncurry u) (t, x₁) :=
    hu.differentiable one_ne_zero (t, x₁)
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x₁)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x₁)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hp).deriv

private lemma partialDeriv_x_apply {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t x₁ : ℝ) :
    deriv (u t) x₁ = fderiv ℝ (Function.uncurry u) (t, x₁) (0, 1) := by
  have hd : DifferentiableAt ℝ (Function.uncurry u) (t, x₁) :=
    hu.differentiable one_ne_zero (t, x₁)
  have hp : HasDerivAt (fun r : ℝ ↦ (t, r)) (0, 1) x₁ :=
    (hasDerivAt_const x₁ t).prodMk (hasDerivAt_id x₁)
  exact (hd.hasFDerivAt.comp_hasDerivAt x₁ hp).deriv

/-- Smoothness ($C^\infty$) of the time partial derivative $\partial_t u$ for $u \in C^\infty$. -/
theorem contDiff_infty_deriv_t {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦ deriv (fun s ↦ u s x₁) t) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by simp)
  rw [show (Function.uncurry fun t x₁ ↦ deriv (fun s ↦ u s x₁) t) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
    funext fun p ↦ partialDeriv_t_apply h1 p.1 p.2]
  exact (hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Smoothness ($C^\infty$) of the spatial partial derivative $\partial_1 u$ for $u \in C^\infty$.
-/
theorem contDiff_infty_deriv_x {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦ deriv (u t) x₁) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by simp)
  rw [show (Function.uncurry fun t x₁ ↦ deriv (u t) x₁) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1) from
    funext fun p ↦ partialDeriv_x_apply h1 p.1 p.2]
  exact (hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Every $C^2$ function vanishing outside $[-R, R]^2$ satisfies `TangentialFourierReg`. -/
theorem hasCompactSupport_tangentialFourierReg {u : ℝ → ℝ → ℝ} {R : ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → u t x₁ = 0) :
    TangentialFourierReg u := by
  have hc : HasCompactSupport (Function.uncurry u) := boundedSupport_zero_outside_box hsupp
  have hdt_zero := deriv_t_zero_outside_box hsupp
  have hdx_zero := deriv_x_zero_outside_box hsupp
  have hdtt_zero : ∀ t x₁, |t| > R ∨ |x₁| > R → deriv (deriv fun s ↦ u s x₁) t = 0 := by
    intro t x₁ h
    rcases h with ht | hx
    · have hev : (deriv fun s ↦ u s x₁) =ᶠ[𝓝 t] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        exact hdt_zero s x₁ (Or.inl hs)
      rw [hev.deriv_eq]; simp
    · have hfn : (deriv fun s ↦ u s x₁) = 0 := funext fun s ↦ hdt_zero s x₁ (Or.inr hx)
      rw [hfn]; simp
  have hdxx_zero : ∀ t x₁, |t| > R ∨ |x₁| > R → deriv (deriv (u t)) x₁ = 0 := by
    intro t x₁ h
    rcases h with ht | hx
    · have hfn : deriv (u t) = 0 := funext fun r ↦ hdx_zero t r (Or.inl ht)
      rw [hfn]; simp
    · have hev : deriv (u t) =ᶠ[𝓝 x₁] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with r hr
        exact hdx_zero t r (Or.inr hr)
      rw [hev.deriv_eq]; simp
  have hdt_c1 : ContDiff ℝ 1 (Function.uncurry fun t x₁ ↦ deriv (fun s ↦ u s x₁) t) := by
    have hdu := hu.fderiv_right (m := 1) (by norm_num)
    have h1 := hu.of_le one_le_two
    rw [show (Function.uncurry fun t x₁ ↦ deriv (fun s ↦ u s x₁) t) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
      funext fun p ↦ partialDeriv_t_apply h1 p.1 p.2]
    exact hdu.clm_apply contDiff_const
  have hdx_c1 : ContDiff ℝ 1 (Function.uncurry fun t x₁ ↦ deriv (u t) x₁) := by
    have hdu := hu.fderiv_right (m := 1) (by norm_num)
    have h1 := hu.of_le one_le_two
    rw [show (Function.uncurry fun t x₁ ↦ deriv (u t) x₁) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1) from
      funext fun p ↦ partialDeriv_x_apply h1 p.1 p.2]
    exact hdu.clm_apply contDiff_const
  have hdtt_cont : Continuous (Function.uncurry fun t x₁ ↦ deriv (deriv fun s ↦ u s x₁) t) := by
    have hdf := hdt_c1.fderiv_right (m := 0) (by norm_num)
    rw [show (Function.uncurry fun t x₁ ↦ deriv (deriv fun s ↦ u s x₁) t) =
        fun p ↦ fderiv ℝ (Function.uncurry fun s r ↦ deriv (fun w ↦ u w r) s) p (1, 0) from
      funext fun p ↦ partialDeriv_t_apply hdt_c1 p.1 p.2]
    exact (hdf.clm_apply contDiff_const).continuous
  have hdxx_cont : Continuous (Function.uncurry fun t x₁ ↦ deriv (deriv (u t)) x₁) := by
    have hdf := hdx_c1.fderiv_right (m := 0) (by norm_num)
    rw [show (Function.uncurry fun t x₁ ↦ deriv (deriv (u t)) x₁) =
        fun p ↦ fderiv ℝ (Function.uncurry fun s r ↦ deriv (u s) r) p (0, 1) from
      funext fun p ↦ partialDeriv_x_apply hdx_c1 p.1 p.2]
    exact (hdf.clm_apply contDiff_const).continuous
  have htend_zero_at : ∀ (w : ℝ → ℝ) (hw : ∀ z, |z| > R → w z = 0),
      Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0) := by
    intro w hw
    refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [eventually_gt_atTop (max R 0)] with z hz
      have hpos : 0 < z := lt_of_le_of_lt (le_max_right R 0) hz
      exact (hw z (by rw [abs_of_pos hpos]; exact lt_of_le_of_lt (le_max_left R 0) hz)).symm
    · filter_upwards [eventually_lt_atBot (-max R 0)] with z hz
      have hneg : z < 0 := lt_of_lt_of_le hz (neg_nonpos.mpr (le_max_right R 0))
      have hab : |z| > R := by
        rw [abs_of_neg hneg]
        exact lt_of_le_of_lt (le_max_left R 0) (by linarith)
      exact (hw z hab).symm
  refine
    { contDiff2 := hu
      int_u := hu.continuous.integrable_of_hasCompactSupport hc
      int_dt := hdt_c1.continuous.integrable_of_hasCompactSupport
        (boundedSupport_zero_outside_box hdt_zero)
      int_dx := hdx_c1.continuous.integrable_of_hasCompactSupport
        (boundedSupport_zero_outside_box hdx_zero)
      int_dtt := hdtt_cont.integrable_of_hasCompactSupport
        (boundedSupport_zero_outside_box hdtt_zero)
      int_dxx := hdxx_cont.integrable_of_hasCompactSupport
        (boundedSupport_zero_outside_box hdxx_zero)
      tendsto_t := fun x₁ ↦ htend_zero_at _ fun t ht ↦ hsupp t x₁ (Or.inl ht)
      tendsto_x := fun t ↦ htend_zero_at _ fun x₁ hx ↦ hsupp t x₁ (Or.inr hx)
      tendsto_dt := fun x₁ ↦ htend_zero_at _ fun t ht ↦ hdt_zero t x₁ (Or.inl ht)
      tendsto_dx := fun t ↦ htend_zero_at _ fun x₁ hx ↦ hdx_zero t x₁ (Or.inr hx) }

/-- Every $C^3$ function vanishing outside $[-R, R]^2$ satisfies `TangentialConvectiveReg`. -/
theorem hasCompactSupport_tangentialConvectiveReg {u : ℝ → ℝ → ℝ} {R : ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → u t x₁ = 0) :
    TangentialConvectiveReg u := by
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
  have h1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hdt_c2 : ContDiff ℝ 2 (Function.uncurry fun t x₁ ↦ deriv (fun s ↦ u s x₁) t) := by
    have hdu := hu.fderiv_right (m := 2) (by norm_num)
    rw [show (Function.uncurry fun t x₁ ↦ deriv (fun s ↦ u s x₁) t) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
      funext fun p ↦ partialDeriv_t_apply h1 p.1 p.2]
    exact hdu.clm_apply contDiff_const
  have hdx_c2 : ContDiff ℝ 2 (Function.uncurry fun t x₁ ↦ deriv (u t) x₁) := by
    have hdu := hu.fderiv_right (m := 2) (by norm_num)
    rw [show (Function.uncurry fun t x₁ ↦ deriv (u t) x₁) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1) from
      funext fun p ↦ partialDeriv_x_apply h1 p.1 p.2]
    exact hdu.clm_apply contDiff_const
  exact
    { base := hasCompactSupport_tangentialFourierReg hu2 hsupp
      deriv_t := hasCompactSupport_tangentialFourierReg hdt_c2 (deriv_t_zero_outside_box hsupp)
      deriv_x := hasCompactSupport_tangentialFourierReg hdx_c2 (deriv_x_zero_outside_box hsupp) }

/-- Existence of a smooth nonnegative compactly supported bump function $b$ identically $1$ on
$[-1, 1]$ and $0$ outside $[-2, 2]$ with nonzero 2D integral and nonvanishing derivative. -/
theorem exists_compactSupport_unitBump_pair :
    ∃ (b : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) b ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, |x| ≤ 1 → b x = 1) ∧
      (∀ x, |x| > 2 → b x = 0) ∧
      Integrable (fun p : ℝ × ℝ ↦ b p.1 * b p.2) volume ∧
      (∫ p : ℝ × ℝ, ((b p.1 * b p.2 : ℝ) : ℂ) ∂volume) ≠ 0 ∧
      ∃ x₁ : ℝ, deriv b x₁ ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_int : Integrable (b : ℝ → ℝ) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ (b : ℝ → ℝ) p.1 * (b : ℝ → ℝ) p.2) volume :=
    hb_int.mul_prod hb_int
  have hpos_int : 0 < ∫ x : ℝ, (b : ℝ → ℝ) x := by
    have hle : ∀ x : ℝ, (0 : ℝ) ≤ (b : ℝ → ℝ) x := fun x ↦ b.nonneg' x
    have h1 : (0 : ℝ) < ∫ x in Set.Ioo (-1 : ℝ) 1, (b : ℝ → ℝ) x := by
      have heq : Set.EqOn (b : ℝ → ℝ) (fun _ ↦ 1) (Set.Ioo (-1 : ℝ) 1) := fun x hx ↦
        b.one_of_mem_closedBall (by simpa [Real.norm_eq_abs] using abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
      rw [setIntegral_congr_fun measurableSet_Ioo heq]
      simp
    exact lt_of_lt_of_le h1 (setIntegral_le_integral hb_int (.of_forall hle))
  have h2_pos : 0 < ∫ p : ℝ × ℝ, (b : ℝ → ℝ) p.1 * (b : ℝ → ℝ) p.2 ∂volume := by
    have hmp : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hmp, integral_prod_mul (b : ℝ → ℝ) (b : ℝ → ℝ)]
    exact mul_pos hpos_int hpos_int
  have hdiff_b : Differentiable ℝ (b : ℝ → ℝ) := (b.contDiff (n := 1)).differentiable one_ne_zero
  have hb1 : b 1 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hb2 : b 2 = 0 := b.zero_of_le_dist (by simp [b])
  obtain ⟨xStar, _, hxStar⟩ := exists_deriv_eq_slope (b : ℝ → ℝ) one_lt_two
    (fun z _ ↦ (hdiff_b z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hdiff_b z).differentiableWithinAt)
  have hxStar_nz : deriv b xStar ≠ 0 := by
    rw [hb1, hb2] at hxStar; intro h0; rw [h0] at hxStar; norm_num at hxStar
  refine ⟨b, b.contDiff, b.nonneg', fun x hx ↦ ?_, fun x hx ↦ ?_, h2_int, ?_, xStar, hxStar_nz⟩
  · exact b.one_of_mem_closedBall (by simpa [Real.norm_eq_abs] using hx)
  · exact b.zero_of_le_dist (by simpa [Real.dist_eq] using hx.le)
  · have heq : (fun p : ℝ × ℝ ↦ ((b p.1 * b p.2 : ℝ) : ℂ)) =
        fun p : ℝ × ℝ ↦ (((b : ℝ → ℝ) p.1 * (b : ℝ → ℝ) p.2 : ℝ) : ℂ) := rfl
    rw [heq, integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr h2_pos.ne'

/-- Product fields $q(t, x_1) \psi(y)$ with compactly supported $C^2$ tangential factor $q$ and
smooth normal factor $\psi$ satisfy `NormalParametricFourierReg`. -/
theorem compactSupport2d_normalParametricFourierReg {ψ : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {R : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → q t x₁ = 0) :
    NormalParametricFourierReg (fun t x₁ y ↦ q t x₁ * ψ y) Set.univ := by
  have hq_cont : Continuous (Function.uncurry q) := hq.continuous
  have hq_int : Integrable (fun p : ℝ × ℝ ↦ q p.1 p.2) volume :=
    hq_cont.integrable_of_hasCompactSupport (boundedSupport_zero_outside_box hsupp)
  have hψ1 : Differentiable ℝ ψ :=
    (hψ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero
  have hψ_deriv_infty : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by
    rw [show deriv ψ = fun z ↦ fderiv ℝ ψ z 1 from funext fun _ ↦ rfl]
    exact (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hψ2 : ContDiff ℝ 2 (deriv ψ) := hψ_deriv_infty.of_le (by simp)
  have hdψ1 : Differentiable ℝ (deriv ψ) := (hψ2.of_le one_le_two).differentiable one_ne_zero
  have hdz_eq : ∀ t x₁ y, deriv (fun z ↦ q t x₁ * ψ z) y = q t x₁ * deriv ψ y :=
    fun t x₁ y ↦ ((hψ1 y).hasDerivAt.const_mul (q t x₁)).deriv
  have hddz_eq : ∀ t x₁ y,
      deriv (deriv fun z ↦ q t x₁ * ψ z) y = q t x₁ * deriv (deriv ψ) y := by
    intro t x₁ y
    rw [show (deriv fun z ↦ q t x₁ * ψ z) = fun z ↦ q t x₁ * deriv ψ z from
      funext fun z ↦ hdz_eq t x₁ z]
    exact ((hdψ1 y).hasDerivAt.const_mul (q t x₁)).deriv
  have hmeas_c : ∀ c : ℝ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q p.1 p.2 * c) volume :=
    fun c ↦ (hq_cont.mul continuous_const).aestronglyMeasurable
  have hlocal : ∀ (w : ℝ → ℝ) (hw : Continuous w) (y : ℝ),
      ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ, Integrable bound volume ∧
        ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖q p.1 p.2 * w z‖ ≤ bound p := by
    intro w hw y
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hw y 1 zero_lt_one
    refine ⟨Metric.ball y δ, Metric.ball_mem_nhds y hδ_pos,
      fun p ↦ |q p.1 p.2| * (|w y| + 1), hq_int.abs.mul_const _, fun p z hz ↦ ?_⟩
    have hwz : |w z| ≤ |w y| + 1 := by
      have hd : dist (w z) (w y) < 1 := hδ z (Metric.mem_ball.mp hz)
      rw [Real.dist_eq] at hd
      have h1 : |w z| - |w y| ≤ |w z - w y| := abs_sub_abs_le_abs_sub _ _
      linarith
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hwz (abs_nonneg _)
  refine
    { isOpen := isOpen_univ
      smooth_z := fun t x₁ ↦ contDiff_const.mul (hψ.of_le (by simp))
      tanReg := fun y _ ↦ hasCompactSupport_tangentialFourierReg (R := R) (hq.mul contDiff_const)
        fun t x₁ h ↦ by simp [hsupp t x₁ h]
      meas_z := fun y ↦ hmeas_c (ψ y)
      meas_dz := fun y ↦ by simpa [hdz_eq] using hmeas_c (deriv ψ y)
      meas_ddz := fun y ↦ by simpa [hddz_eq] using hmeas_c (deriv (deriv ψ) y)
      int_dz := fun y _ ↦ by simpa [hdz_eq] using hq_int.mul_const (deriv ψ y)
      int_ddz := fun y _ ↦ by simpa [hddz_eq] using hq_int.mul_const (deriv (deriv ψ) y)
      localBound_z := fun y _ ↦ by
        obtain ⟨s, hs, bnd, hbi, hble⟩ := hlocal (deriv ψ) hdψ1.continuous y
        refine ⟨s, hs, bnd, hbi, fun p z hz ↦ ?_⟩
        rw [hdz_eq p.1 p.2 z]; exact hble p z hz
      localBound_dz := fun y _ ↦ by
        obtain ⟨s, hs, bnd, hbi, hble⟩ := hlocal (deriv (deriv ψ))
          ((contDiff_one_iff_deriv.mp (hψ2.of_le one_le_two)).2) y
        refine ⟨s, hs, bnd, hbi, fun p z hz ↦ ?_⟩
        rw [hddz_eq p.1 p.2 z]; exact hble p z hz }

/-! ### 2. Separated-Variable Differential and Fourier Identities -/

/-- Smoothness ($C^\infty$) of `dampedTimeOp γ (liftFront1D f₀)` along $(t, x_1)$. -/
theorem contDiff_dampedTimeOp_liftFront1D (γ : ℝ) {f₀ : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₀)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦
      dampedTimeOp γ (liftFront1D f₀) t (vec2 x₁ 0)) := by
  have heq : (Function.uncurry fun t x₁ ↦ dampedTimeOp γ (liftFront1D f₀) t (vec2 x₁ 0)) =
      fun p ↦ γ * Function.uncurry f₀ p +
        Function.uncurry (fun t x₁ ↦ deriv (fun s ↦ f₀ s x₁) t) p := by
    ext ⟨t, x₁⟩; simp [dampedTimeOp_apply, liftFront1D_apply]
  rw [heq]
  exact (contDiff_const.mul hf).add (contDiff_infty_deriv_t hf)

/-- Vanishing outside $[-R, R]^2$ of `dampedTimeOp γ (liftFront1D f₀)`. -/
theorem dampedTimeOp_liftFront1D_zero_outside (γ : ℝ) {R : ℝ} {f₀ : ℝ → ℝ → ℝ}
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → f₀ t x₁ = 0) :
    ∀ t x₁, |t| > R ∨ |x₁| > R → dampedTimeOp γ (liftFront1D f₀) t (vec2 x₁ 0) = 0 := by
  intro t x₁ h
  simp [dampedTimeOp_apply, liftFront1D_apply, hsupp t x₁ h,
    deriv_t_zero_outside_box hsupp t x₁ h]

/-- Smoothness ($C^\infty$) of the iterated `dampedTimeOp` along $(t, x_1)$. -/
theorem contDiff_dampedTimeOp_iter2_liftFront1D (γ : ℝ) {f₀ : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₀)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦
      dampedTimeOp γ (dampedTimeOp γ (liftFront1D f₀)) t (vec2 x₁ 0)) := by
  let g₀ : ℝ → ℝ → ℝ := fun t x₁ ↦ dampedTimeOp γ (liftFront1D f₀) t (vec2 x₁ 0)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g₀) :=
    contDiff_dampedTimeOp_liftFront1D γ hf
  have heq : (Function.uncurry fun t x₁ ↦
        dampedTimeOp γ (dampedTimeOp γ (liftFront1D f₀)) t (vec2 x₁ 0)) =
      fun p ↦ γ * Function.uncurry g₀ p +
        Function.uncurry (fun t x₁ ↦ deriv (fun s ↦ g₀ s x₁) t) p := by
    ext ⟨t, x₁⟩
    simp [dampedTimeOp_apply, g₀]
  rw [heq]
  exact (contDiff_const.mul hg).add (contDiff_infty_deriv_t hg)

/-- Vanishing outside $[-R, R]^2$ of the iterated `dampedTimeOp` on `liftFront1D`. -/
theorem dampedTimeOp_iter2_liftFront1D_zero_outside (γ : ℝ) {R : ℝ} {f₀ : ℝ → ℝ → ℝ}
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → f₀ t x₁ = 0) :
    ∀ t x₁, |t| > R ∨ |x₁| > R →
      dampedTimeOp γ (dampedTimeOp γ (liftFront1D f₀)) t (vec2 x₁ 0) = 0 := by
  intro t x₁ h
  let g₀ : ℝ → ℝ → ℝ := fun s r ↦ dampedTimeOp γ (liftFront1D f₀) s (vec2 r 0)
  have hg_zero : ∀ s r, |s| > R ∨ |r| > R → g₀ s r = 0 :=
    dampedTimeOp_liftFront1D_zero_outside γ hsupp
  rw [dampedTimeOp_apply]
  change γ * g₀ t x₁ + deriv (fun s ↦ g₀ s x₁) t = 0
  rw [hg_zero t x₁ h, deriv_t_zero_outside_box hg_zero t x₁ h, mul_zero, add_zero]

/-- Product-rule evaluation of `spatialLaplacian_xz` on separated fields $q(t, x_1) \psi(y)$. -/
theorem product_spatialLaplacian_xz (q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (hψ : ContDiff ℝ 2 ψ) (t x₁ y : ℝ) :
    spatialLaplacian_xz (liftScalar2D (fun s r z ↦ q s r * ψ z) t) (vec3 x₁ 0 y) =
      deriv (deriv (q t)) x₁ * ψ y + q t x₁ * deriv (deriv ψ) y := by
  have h1 : deriv (deriv fun r ↦ q t r * ψ y) x₁ = deriv (deriv (q t)) x₁ * ψ y := by
    have hdiff_q : Differentiable ℝ (q t) :=
      ((hq.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    have hdiff_dq : Differentiable ℝ (deriv (q t)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp
        (hq.comp (contDiff_const.prodMk contDiff_id))).2.2.differentiable one_ne_zero
    rw [show (deriv fun r ↦ q t r * ψ y) = fun r ↦ deriv (q t) r * ψ y from
        funext fun r ↦ ((hdiff_q r).hasDerivAt.mul_const (ψ y)).deriv]
    exact ((hdiff_dq x₁).hasDerivAt.mul_const (ψ y)).deriv
  have h2 : deriv (deriv fun z ↦ q t x₁ * ψ z) y = q t x₁ * deriv (deriv ψ) y := by
    have hdiff_ψ : Differentiable ℝ ψ := (hψ.of_le one_le_two).differentiable one_ne_zero
    have hdiff_dψ : Differentiable ℝ (deriv ψ) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hψ).2.2.differentiable one_ne_zero
    rw [show (deriv fun z ↦ q t x₁ * ψ z) = fun z ↦ q t x₁ * deriv ψ z from
        funext fun z ↦ ((hdiff_ψ z).hasDerivAt.const_mul (q t x₁)).deriv]
    exact ((hdiff_dψ y).hasDerivAt.const_mul (q t x₁)).deriv
  have hpx : partialDeriv 0 (partialDeriv 0 (liftScalar2D (fun s r z ↦ q s r * ψ z) t))
      (vec3 x₁ 0 y) = deriv (deriv fun r ↦ q t r * ψ y) x₁ := by
    have hp0 : partialDeriv 0 (liftScalar2D (fun s r z ↦ q s r * ψ z) t) =
        fun w ↦ deriv (fun r ↦ q t r * ψ (w 2)) (w 0) :=
      funext fun w ↦ by simp [partialDeriv_zero_liftScalar2D]
    have hfn : (fun s : ℝ ↦ partialDeriv 0 (liftScalar2D (fun s r z ↦ q s r * ψ z) t)
          (vec3 x₁ 0 y + s • EuclideanSpace.single 0 1)) =
        fun s ↦ deriv (fun r ↦ q t r * ψ y) (x₁ + s) := by
      ext s; rw [hp0]; simp
    rw [partialDeriv_def, hfn, deriv_comp_const_add (a := x₁), add_zero]
  have hpz : partialDeriv 2 (partialDeriv 2 (liftScalar2D (fun s r z ↦ q s r * ψ z) t))
      (vec3 x₁ 0 y) = deriv (deriv fun z ↦ q t x₁ * ψ z) y := by
    have hp2 : partialDeriv 2 (liftScalar2D (fun s r z ↦ q s r * ψ z) t) =
        fun w ↦ deriv (fun z ↦ q t (w 0) * ψ z) (w 2) :=
      funext fun w ↦ by simp [partialDeriv_two_liftScalar2D]
    have hfn : (fun s : ℝ ↦ partialDeriv 2 (liftScalar2D (fun s r z ↦ q s r * ψ z) t)
          (vec3 x₁ 0 y + s • EuclideanSpace.single 2 1)) =
        fun s ↦ deriv (fun z ↦ q t x₁ * ψ z) (y + s) := by
      ext s; rw [hp2]; simp
    rw [partialDeriv_def, hfn, deriv_comp_const_add (a := y), add_zero]
  rw [spatialLaplacian_xz_apply, hpx, hpz, h1, h2]

private lemma deriv_const_mul_real (c : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    deriv (fun s ↦ c * u s) r = c * deriv u r := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hu : DifferentiableAt ℝ u r
    · exact (hu.hasDerivAt.const_mul c).deriv
    · have hcu : ¬ DifferentiableAt ℝ (fun s ↦ c * u s) r := fun h ↦
        hu (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      rw [deriv_zero_of_not_differentiableAt hcu, deriv_zero_of_not_differentiableAt hu, mul_zero]

/-- Scalar homogeneity of the iterated `dampedConvectiveOp`. -/
theorem dampedConvectiveOp_iter2_const_mul (γ v₁ c : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (fun s y ↦ c * Φ s y)) t x =
      c * dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ Φ) t x := by
  have h1 : dampedConvectiveOp γ v₁ (fun s y ↦ c * Φ s y) =
      fun s y ↦ c * dampedConvectiveOp γ v₁ Φ s y := by
    ext s y
    rw [dampedConvectiveOp_apply, dampedConvectiveOp_apply, linearConvectiveOp_apply,
      linearConvectiveOp_apply, smul_eq_mul, smul_eq_mul, partialDeriv_def, partialDeriv_def,
      deriv_const_mul_real, deriv_const_mul_real]
    ring
  rw [h1, dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul, partialDeriv_def,
    deriv_const_mul_real, deriv_const_mul_real,
    dampedConvectiveOp_apply γ v₁ (dampedConvectiveOp γ v₁ Φ) t x,
    linearConvectiveOp_apply, smul_eq_mul, partialDeriv_def]
  ring

/-- Product-rule evaluation of the iterated `dampedConvectiveOp` on separated fields
$q(t, x_1) \psi(y)$. -/
theorem product_dampedConvectiveOp_iter2 (γ v₁ : ℝ) (q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (t x₁ y : ℝ) :
    dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁
      (liftScalar2D fun s r z ↦ q s r * ψ z)) t (vec3 x₁ 0 y) =
      dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁
        (liftScalar2D fun s r _ ↦ q s r)) t (vec3 x₁ 0 0) * ψ y := by
  have hd_t : ∀ r, Differentiable ℝ (fun s ↦ q s r) := fun r ↦
    ((hq.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
  have hd_x : ∀ s, Differentiable ℝ (q s) := fun s ↦
    ((hq.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have hdt_q : ContDiff ℝ 1 (Function.uncurry fun s r ↦ deriv (fun a ↦ q a r) s) := by
    have hdu := hq.fderiv_right (m := 1) (by norm_num)
    have h1 : ContDiff ℝ 1 (Function.uncurry q) := hq.of_le one_le_two
    rw [show (Function.uncurry fun s r ↦ deriv (fun a ↦ q a r) s) =
        fun p ↦ fderiv ℝ (Function.uncurry q) p (1, 0) from
      funext fun p ↦ partialDeriv_t_apply h1 p.1 p.2]
    exact hdu.clm_apply contDiff_const
  have hdx_q : ContDiff ℝ 1 (Function.uncurry fun s r ↦ deriv (q s) r) := by
    have hdu := hq.fderiv_right (m := 1) (by norm_num)
    have h1 : ContDiff ℝ 1 (Function.uncurry q) := hq.of_le one_le_two
    rw [show (Function.uncurry fun s r ↦ deriv (q s) r) =
        fun p ↦ fderiv ℝ (Function.uncurry q) p (0, 1) from
      funext fun p ↦ partialDeriv_x_apply h1 p.1 p.2]
    exact hdu.clm_apply contDiff_const
  let P : ℝ → ℝ → ℝ := fun s r ↦
    γ * q s r + deriv (fun a ↦ q a r) s + v₁ * deriv (q s) r
  have hP_c1 : ContDiff ℝ 1 (Function.uncurry P) := by
    have heq : Function.uncurry P = fun p : ℝ × ℝ ↦ γ * Function.uncurry q p +
        (Function.uncurry (fun s r ↦ deriv (fun a ↦ q a r) s) p +
          v₁ * Function.uncurry (fun s r ↦ deriv (q s) r) p) := by
      ext ⟨s, r⟩; simp [P]; ring
    rw [heq]
    exact (contDiff_const.mul (hq.of_le one_le_two)).add (hdt_q.add (contDiff_const.mul hdx_q))
  have h1_const : ∀ (s : ℝ) (w : ℝ × ℝ),
      dampedConvectiveOp γ v₁ (liftScalar2D fun s r _ ↦ q s r) s (vec3 w.1 0 w.2) =
        P s w.1 := fun s w ↦ by
    simp [P, dampedConvectiveOp_apply, linearConvectiveOp_apply,
      partialDeriv_zero_liftScalar2D, smul_eq_mul]; ring
  have h1_mul : ∀ (s : ℝ) (w : ℝ × ℝ),
      dampedConvectiveOp γ v₁ (liftScalar2D fun s r z ↦ q s r * ψ z) s (vec3 w.1 0 w.2) =
        P s w.1 * ψ w.2 := fun s w ↦ by
    have hdt : deriv (fun a ↦ liftScalar2D (fun a b c ↦ q a b * ψ c) a (vec3 w.1 0 w.2)) s =
        deriv (fun a ↦ q a w.1) s * ψ w.2 := by
      rw [show (fun a ↦ liftScalar2D (fun a b c ↦ q a b * ψ c) a (vec3 w.1 0 w.2)) =
          fun a ↦ q a w.1 * ψ w.2 from funext fun a ↦ by simp [liftScalar2D_apply]]
      exact ((hd_t w.1 s).hasDerivAt.mul_const (ψ w.2)).deriv
    have hdx : partialDeriv 0 (liftScalar2D (fun a b c ↦ q a b * ψ c) s)
        (vec3 w.1 0 w.2) = deriv (q s) w.1 * ψ w.2 := by
      rw [partialDeriv_zero_liftScalar2D]
      exact ((hd_x s w.1).hasDerivAt.mul_const (ψ w.2)).deriv
    rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul, liftScalar2D_apply]
    dsimp only [vec3_zero, vec3_two]
    rw [hdt, hdx]
    dsimp only [P]; ring
  have hline_t_mul : (fun s ↦ dampedConvectiveOp γ v₁
        (liftScalar2D fun a b c ↦ q a b * ψ c) s (vec3 x₁ 0 y)) =
      fun s ↦ P s x₁ * ψ y := funext fun s ↦ h1_mul s (x₁, y)
  have hline_t_const : (fun s ↦ dampedConvectiveOp γ v₁
        (liftScalar2D fun a b _ ↦ q a b) s (vec3 x₁ 0 0)) =
      fun s ↦ P s x₁ := funext fun s ↦ h1_const s (x₁, 0)
  have hdiff_Pt : DifferentiableAt ℝ (fun s ↦ P s x₁) t :=
    (hP_c1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t
  have hdiff_Px : DifferentiableAt ℝ (P t) x₁ :=
    (hP_c1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero x₁
  have hdx_mul : partialDeriv 0 (dampedConvectiveOp γ v₁
        (liftScalar2D fun s r z ↦ q s r * ψ z) t) (vec3 x₁ 0 y) =
      deriv (P t) x₁ * ψ y := by
    rw [partialDeriv_def]
    have hline : (fun s : ℝ ↦ dampedConvectiveOp γ v₁
          (liftScalar2D fun a b c ↦ q a b * ψ c) t (vec3 x₁ 0 y + s • EuclideanSpace.single 0 1)) =
        fun s ↦ P t (x₁ + s) * ψ y := by
      ext s
      rw [show vec3 x₁ 0 y + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = vec3 (x₁ + s) 0 y by
        ext i; fin_cases i <;> simp]
      exact h1_mul t (x₁ + s, y)
    rw [hline]
    have hcomp : HasDerivAt (fun s ↦ P t (x₁ + s) * ψ y) (deriv (P t) x₁ * ψ y) 0 := by
      have hp0 : HasDerivAt (fun s : ℝ ↦ x₁ + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add x₁
      have hd0 : HasDerivAt (P t) (deriv (P t) x₁) (x₁ + 0) := by
        simpa using hdiff_Px.hasDerivAt
      have hd1 : HasDerivAt (fun s ↦ P t (x₁ + s)) (deriv (P t) x₁ * 1) 0 :=
        hd0.comp (0 : ℝ) hp0
      simpa using hd1.mul_const (ψ y)
    exact hcomp.deriv
  have hdx_const : partialDeriv 0 (dampedConvectiveOp γ v₁
        (liftScalar2D fun s r _ ↦ q s r) t) (vec3 x₁ 0 0) =
      deriv (P t) x₁ := by
    rw [partialDeriv_def]
    have hline : (fun s : ℝ ↦ dampedConvectiveOp γ v₁
          (liftScalar2D fun a b _ ↦ q a b) t (vec3 x₁ 0 0 + s • EuclideanSpace.single 0 1)) =
        fun s ↦ P t (x₁ + s) := by
      ext s
      rw [show vec3 x₁ 0 0 + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = vec3 (x₁ + s) 0 0 by
        ext i; fin_cases i <;> simp]
      exact h1_const t (x₁ + s, 0)
    rw [hline, deriv_comp_const_add (a := x₁), add_zero]
  rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul, hline_t_mul,
    h1_mul t (x₁, y), (hdiff_Pt.hasDerivAt.mul_const (ψ y)).deriv, hdx_mul,
    dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul, hline_t_const,
    h1_const t (x₁, 0), hdx_const]
  ring

/-- Tangential Fourier factorization of a separated product $q(t, x_1) \psi(y)$. -/
theorem product_tangentialFourier2D (q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (hq_int : Integrable (fun p : ℝ × ℝ ↦ q p.1 p.2) volume) (δ η y : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((q t x₁ * ψ y : ℝ) : ℂ)) δ η =
      (ψ y : ℂ) * tangentialFourier2D (fun t x₁ ↦ (q t x₁ : ℂ)) δ η := by
  have heq : (fun t x₁ ↦ ((q t x₁ * ψ y : ℝ) : ℂ)) =
      fun t x₁ ↦ ((ψ y * q t x₁ : ℝ) : ℂ) := by
    ext t x₁; simp [mul_comm]
  rw [heq, tangentialFourier2D_const_mul (ψ y) hq_int δ η]

/-- Smoothness ($C^\infty$) of the iterated `dampedConvectiveOp` on a $x_3$-constant lift. -/
theorem contDiff_infty_dampedConvective_const {γ v₁ : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry q)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦
      dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁
        (liftScalar2D fun s r _ ↦ q s r)) t (vec3 x₁ 0 0)) := by
  have hdt := contDiff_infty_deriv_t hq
  have hdx := contDiff_infty_deriv_x hq
  have hdtt := contDiff_infty_deriv_t hdt
  have hdxx := contDiff_infty_deriv_x hdx
  have hdxt := contDiff_infty_deriv_t hdx
  have hdtx := contDiff_infty_deriv_x hdt
  have hq2 := hq.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have heq : (Function.uncurry fun t x₁ ↦ dampedConvectiveOp γ v₁
        (dampedConvectiveOp γ v₁ (liftScalar2D fun s r _ ↦ q s r)) t (vec3 x₁ 0 0)) =
      fun p : ℝ × ℝ ↦
        γ ^ 2 * Function.uncurry q p +
          2 * γ * Function.uncurry (fun s r ↦ deriv (fun a ↦ q a r) s) p +
          Function.uncurry (fun s r ↦ deriv (deriv fun a ↦ q a r) s) p +
          2 * γ * v₁ * Function.uncurry (fun s r ↦ deriv (q s) r) p +
          v₁ * Function.uncurry (fun s r ↦ deriv (fun a ↦ deriv (q a) r) s) p +
          v₁ * Function.uncurry (fun s r ↦ deriv (fun b ↦ deriv (fun a ↦ q a b) s) r) p +
          v₁ ^ 2 * Function.uncurry (fun s r ↦ deriv (deriv (q s)) r) p := by
    ext ⟨t, x₁⟩
    have hψ_eq : ∀ s r,
        dampedConvectiveOp γ v₁ (liftScalar2D fun a b _ ↦ q a b) s (vec3 r 0 0) =
          γ * q s r + deriv (fun a ↦ q a r) s + v₁ * deriv (q s) r := fun s r ↦ by
      simp [dampedConvectiveOp_apply, linearConvectiveOp_apply, partialDeriv_zero_liftScalar2D,
        smul_eq_mul]; ring
    have hline_t : (fun s ↦ dampedConvectiveOp γ v₁
          (liftScalar2D fun a b _ ↦ q a b) s (vec3 x₁ 0 0)) =
        fun s ↦ γ * q s x₁ + deriv (fun a ↦ q a x₁) s + v₁ * deriv (q s) x₁ :=
      funext fun s ↦ hψ_eq s x₁
    have hdx_l : partialDeriv 0 (dampedConvectiveOp γ v₁
          (liftScalar2D fun a b _ ↦ q a b) t) (vec3 x₁ 0 0) =
        deriv (fun r ↦ γ * q t r + deriv (fun a ↦ q a r) t + v₁ * deriv (q t) r) x₁ := by
      rw [partialDeriv_def]
      have hfn : (fun s : ℝ ↦ dampedConvectiveOp γ v₁
            (liftScalar2D fun a b _ ↦ q a b) t (vec3 x₁ 0 0 + s • EuclideanSpace.single 0 1)) =
          fun s ↦ (fun r ↦ γ * q t r + deriv (fun a ↦ q a r) t + v₁ * deriv (q t) r)
            (x₁ + s) := by
        ext s
        rw [show vec3 x₁ 0 0 + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
            vec3 (x₁ + s) 0 0 by ext i; fin_cases i <;> simp]
        exact hψ_eq t (x₁ + s)
      rw [hfn]
      exact (deriv_comp_const_add (fun r ↦ γ * q t r + deriv (fun a ↦ q a r) t +
        v₁ * deriv (q t) r) x₁ 0).trans (by rw [add_zero])
    have hd_t_val : deriv (fun s ↦ γ * q s x₁ + deriv (fun a ↦ q a x₁) s +
          v₁ * deriv (q s) x₁) t =
        γ * deriv (fun a ↦ q a x₁) t + deriv (deriv fun a ↦ q a x₁) t +
          v₁ * deriv (fun s ↦ deriv (q s) x₁) t := by
      have h1 := ((hq2.comp ((contDiff_id : ContDiff ℝ 2 fun s : ℝ ↦ s).prodMk
        (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ x₁))).differentiable
        (by norm_num) t).hasDerivAt.const_mul γ
      have h2 := (((contDiff_succ_iff_deriv (n := 1)).mp
        (hq2.comp ((contDiff_id : ContDiff ℝ 2 fun s : ℝ ↦ s).prodMk
          (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ x₁)))).2.2.differentiable
        one_ne_zero t).hasDerivAt
      have h3 := ((hdx.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        ((contDiff_id : ContDiff ℝ 2 fun s : ℝ ↦ s).prodMk
          (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ x₁))).differentiable (by norm_num) t
      exact ((h1.add h2).add (h3.hasDerivAt.const_mul v₁)).deriv
    have hd_x_val : deriv (fun r ↦ γ * q t r + deriv (fun a ↦ q a r) t +
          v₁ * deriv (q t) r) x₁ =
        γ * deriv (q t) x₁ + deriv (fun r ↦ deriv (fun a ↦ q a r) t) x₁ +
          v₁ * deriv (deriv (q t)) x₁ := by
      have h1 := ((hq2.comp ((contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ t).prodMk
        (contDiff_id : ContDiff ℝ 2 fun r : ℝ ↦ r))).differentiable
        (by norm_num) x₁).hasDerivAt.const_mul γ
      have h2 := ((hdt.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        ((contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ t).prodMk
          (contDiff_id : ContDiff ℝ 2 fun r : ℝ ↦ r))).differentiable (by norm_num) x₁
      have h3 := (((contDiff_succ_iff_deriv (n := 1)).mp
        (hq2.comp ((contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ t).prodMk
          (contDiff_id : ContDiff ℝ 2 fun r : ℝ ↦ r)))).2.2.differentiable
        one_ne_zero x₁).hasDerivAt
      exact ((h1.add h2.hasDerivAt).add (h3.const_mul v₁)).deriv
    dsimp only [Function.uncurry_apply_pair]
    rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul, hline_t, hψ_eq t x₁,
      hdx_l, hd_t_val, hd_x_val]
    ring
  rw [show (Function.uncurry fun t x₁ ↦ dampedConvectiveOp γ v₁
        (dampedConvectiveOp γ v₁ (liftScalar2D fun s r _ ↦ q s r)) t (vec3 x₁ 0 0)) =
      fun p : ℝ × ℝ ↦ _ from heq]
  exact (((((((contDiff_const.mul hq).add (contDiff_const.mul hdt)).add hdtt).add
    (contDiff_const.mul hdx)).add (contDiff_const.mul hdxt)).add
    (contDiff_const.mul hdtx)).add (contDiff_const.mul hdxx))

/-- Vanishing outside $[-R, R]^2$ of the iterated `dampedConvectiveOp` on a $x_3$-constant lift.
-/
theorem dampedConvective_const_zero_outside {γ v₁ R : ℝ} {q : ℝ → ℝ → ℝ}
    (hsupp : ∀ t x₁, |t| > R ∨ |x₁| > R → q t x₁ = 0) :
    ∀ t x₁, |t| > R ∨ |x₁| > R →
      dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁
        (liftScalar2D fun s r _ ↦ q s r)) t (vec3 x₁ 0 0) = 0 := by
  intro t x₁ h
  let P : ℝ → ℝ → ℝ := fun s r ↦
    γ * q s r + deriv (fun a ↦ q a r) s + v₁ * deriv (q s) r
  have hP_eq : ∀ s r, P s r = γ * q s r + deriv (fun a ↦ q a r) s + v₁ * deriv (q s) r :=
    fun s r ↦ rfl
  have hop_eq : ∀ s r,
      dampedConvectiveOp γ v₁ (liftScalar2D fun a b _ ↦ q a b) s (vec3 r 0 0) = P s r := by
    intro s r
    simp [P, dampedConvectiveOp_apply, linearConvectiveOp_apply, partialDeriv_zero_liftScalar2D,
      smul_eq_mul]
    ring
  have hP_zero : ∀ s r, |s| > R ∨ |r| > R → P s r = 0 := fun s r hs ↦ by
    rw [hP_eq s r, hsupp s r hs, deriv_t_zero_outside_box hsupp s r hs,
      deriv_x_zero_outside_box hsupp s r hs]
    ring
  have hline_t : (fun s ↦ dampedConvectiveOp γ v₁
      (liftScalar2D fun a b _ ↦ q a b) s (vec3 x₁ 0 0)) = fun s ↦ P s x₁ :=
    funext fun s ↦ hop_eq s x₁
  have hdx : partialDeriv 0 (dampedConvectiveOp γ v₁ (liftScalar2D fun a b _ ↦ q a b) t)
      (vec3 x₁ 0 0) = deriv (P t) x₁ := by
    rw [partialDeriv_def]
    have hfn : (fun s : ℝ ↦ dampedConvectiveOp γ v₁
          (liftScalar2D fun a b _ ↦ q a b) t (vec3 x₁ 0 0 + s • EuclideanSpace.single 0 1)) =
        fun s ↦ P t (x₁ + s) := by
      ext s
      have heqv : vec3 x₁ 0 0 + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
          vec3 (x₁ + s) 0 0 := by
        ext i; fin_cases i <;> simp
      rw [heqv, hop_eq t (x₁ + s)]
    rw [hfn, deriv_comp_const_add (a := x₁), add_zero]
  rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul, hline_t, hdx,
    hop_eq t x₁, hP_zero t x₁ h, deriv_t_zero_outside_box hP_zero t x₁ h,
    deriv_x_zero_outside_box hP_zero t x₁ h]
  ring

end Papers.arxiv_2504_18303

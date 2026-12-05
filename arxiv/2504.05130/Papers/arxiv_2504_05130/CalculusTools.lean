module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Calculus, Poincaré, and Grönwall Inequalities

Analytic building blocks on $[-1, 1]$ and $[0, \infty)$ supporting the energy, pointwise, and
higher-order regularity estimates in Sections 2 and 3 of Xin Liu, *Viscous pressureless flows with
free boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.

## Main declarations

- **Integration by parts & Cauchy–Schwarz on $[-1, 1]$**:
  `integral_mul_deriv_Icc`, `integral_mul_deriv_eq_zero_of_boundary_zero`,
  `sq_integral_mul_le_integral_sq_mul`, `weighted_cauchy_schwarz_Ioc`,
  `weighted_cauchy_schwarz_Icc`.
- **Poincaré inequalities**:
  `weighted_poincare_Icc` (zero-weighted-mean Poincaré inequality on $[-1, 1]$),
  `dirichlet_sup_sq_le_two_mul_integral_deriv_sq`, `dirichlet_poincare_Icc` (Dirichlet Poincaré
  inequality on $[-1, 1]$).
- **Differentiation under the integral sign**:
  `hasDerivWithinAt_integral_Ioc_left`, `hasDerivWithinAt_integral_Icc`, `hasDerivWithinAt_div_Ici`.
- **Grönwall and continuity bootstrap inequalities on $[0, \infty)$**:
  `exp_decay_of_deriv_add_mul_le`, `gronwall_exp_inhomog_of_deriv_le`,
  `sqrt_gronwall_of_deriv_sq_le`, `bootstrap_lt_of_continuousOn`.

## Source correspondence

`main.tex`:
- Section 2.2, `\label{ineq:poincare-type}` (lines 244–246): `weighted_poincare_Icc`.
- Section 2.2–2.3, `\label{cnt-vis:110}`
  (lines 248–254, 302–311, 326–332): `exp_decay_of_deriv_add_mul_le`,
  `gronwall_exp_inhomog_of_deriv_le`, `sqrt_gronwall_of_deriv_sq_le`.
- Section 3.2, `\label{nsf:0082}` (lines 449–451):
  `dirichlet_sup_sq_le_two_mul_integral_deriv_sq`, `dirichlet_poincare_Icc`.
- Section 3.3, `\label{nsf:032}` (lines 651–669): `bootstrap_lt_of_continuousOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2504_05130

private lemma intervalIntegrable_of_continuousOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [Set.uIcc_of_le hab]

/-! ### 1. Integration by Parts and Cauchy–Schwarz on `[-1, 1]` -/

/-- Integration by parts on $[-1, 1]$ for functions differentiable on $[-1, 1]$ with continuous
derivatives. -/
theorem integral_mul_deriv_Icc {u v u' v' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Set.Icc (-1) 1))
    (hv' : ContinuousOn v' (Set.Icc (-1) 1)) :
    ∫ x in (-1 : ℝ)..1, u x * v' x =
      u 1 * v 1 - u (-1) * v (-1) - ∫ x in (-1 : ℝ)..1, u' x * v x := by
  have hu_cont : ContinuousOn u (Set.Icc (-1) 1) :=
    fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc (-1) 1) :=
    fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hu_ab : ContinuousOn u [[-1, 1]] := by rwa [Set.uIcc_of_le (by norm_num)]
  have hv_ab : ContinuousOn v [[-1, 1]] := by rwa [Set.uIcc_of_le (by norm_num)]
  have hu'_int : IntervalIntegrable u' volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) hu'
  have hv'_int : IntervalIntegrable v' volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) hv'
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_ab hv_ab
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hu'_int hv'_int
  · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    exact hu x ⟨hx.1.le, hx.2.le⟩
  · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    exact hv x ⟨hx.1.le, hx.2.le⟩

/-- Homogeneous integration by parts on $[-1, 1]$ when the boundary product $u v$ vanishes at
$x = -1$ and $x = 1$. -/
theorem integral_mul_deriv_eq_zero_of_boundary_zero {u v u' v' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Set.Icc (-1) 1))
    (hv' : ContinuousOn v' (Set.Icc (-1) 1))
    (hbc_neg : u (-1) * v (-1) = 0) (hbc_pos : u 1 * v 1 = 0) :
    ∫ x in (-1 : ℝ)..1, u x * v' x = -∫ x in (-1 : ℝ)..1, u' x * v x := by
  rw [integral_mul_deriv_Icc hu hv hu' hv', hbc_pos, hbc_neg]
  ring

/-- Cauchy–Schwarz inequality on an interval $[a, b]$ with $a \le b$ for continuous functions:
$(\int_a^b f(x)\,g(x)\,dx)^2 \le (\int_a^b f(x)^2\,dx)(\int_a^b g(x)^2\,dx)$. -/
theorem sq_integral_mul_le_integral_sq_mul {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hint_f2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    intervalIntegrable_of_continuousOn_Icc hab (hf.pow 2)
  have hint_g2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    intervalIntegrable_of_continuousOn_Icc hab (hg.pow 2)
  have hint_fg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    intervalIntegrable_of_continuousOn_Icc hab (hf.mul hg)
  let A : ℝ := ∫ x in a..b, f x ^ 2
  let B : ℝ := ∫ x in a..b, f x * g x
  let C : ℝ := ∫ x in a..b, g x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (f x)
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnonneg : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hexp : ∫ x in a..b, (t * f x + g x) ^ 2 = A * t ^ 2 + 2 * B * t + C := by
      have h1 : (fun x ↦ (t * f x + g x) ^ 2) =
          fun x ↦ t ^ 2 * f x ^ 2 + (2 * t * (f x * g x) + g x ^ 2) := by
        ext x
        ring
      rw [h1, intervalIntegral.integral_add (hint_f2.const_mul _)
          ((hint_fg.const_mul _).add hint_g2),
        intervalIntegral.integral_add (hint_fg.const_mul _) hint_g2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A, B, C]
      ring
    linarith
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := by
      intro t
      simpa [hA0] using hquad t
    have hB0 : B = 0 := by
      by_contra hBne
      have hbad := hlin (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
      have hval : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp
        ring
      linarith
    change B ^ 2 ≤ A * C
    simp [hB0, hA0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have heval := hquad (-B / A)
    have hval : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp
      ring
    rw [hval] at heval
    have hnum : 0 ≤ A * C - B ^ 2 :=
      ((div_nonneg_iff.mp heval).resolve_right fun h ↦ not_lt_of_ge h.2 hApos).1
    change B ^ 2 ≤ A * C
    linarith

/-- Weighted Cauchy–Schwarz inequality on a subinterval $[-1, x] \subseteq [-1, 1]$: for
continuous $\rho_0 \ge 0$ and continuous $w$ on $[-1, 1]$,
$\left(\int_{-1}^x \rho_0(y)\,w(y)\,dy\right)^2 \le \left(\int_{-1}^1 \rho_0(y)\,dy\right)
\left(\int_{-1}^1 \rho_0(y)\,w(y)^2\,dy\right)$. -/
theorem weighted_cauchy_schwarz_Ioc {ρ₀ w : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ₀ (Set.Icc (-1) 1)) (hρ_nonneg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρ₀ y)
    (hw_cont : ContinuousOn w (Set.Icc (-1) 1)) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∫ y in (-1 : ℝ)..x, ρ₀ y * w y) ^ 2 ≤
      (∫ y in (-1 : ℝ)..1, ρ₀ y) * (∫ y in (-1 : ℝ)..1, ρ₀ y * w y ^ 2) := by
  have hsub : Set.Icc (-1 : ℝ) x ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc_right hx.2
  have hsqrt_cont : ContinuousOn (fun y ↦ Real.sqrt (ρ₀ y)) (Set.Icc (-1) x) :=
    (hρ_cont.mono hsub).sqrt
  have hsw_cont : ContinuousOn (fun y ↦ Real.sqrt (ρ₀ y) * w y) (Set.Icc (-1) x) :=
    hsqrt_cont.mul (hw_cont.mono hsub)
  have hcs := sq_integral_mul_le_integral_sq_mul hx.1 hsqrt_cont hsw_cont
  have hleft : ∫ y in (-1 : ℝ)..x, Real.sqrt (ρ₀ y) * (Real.sqrt (ρ₀ y) * w y) =
      ∫ y in (-1 : ℝ)..x, ρ₀ y * w y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    dsimp only
    rw [← mul_assoc, Real.mul_self_sqrt (hρ_nonneg y (hsub hy))]
  have h1 : ∫ y in (-1 : ℝ)..x, Real.sqrt (ρ₀ y) ^ 2 = ∫ y in (-1 : ℝ)..x, ρ₀ y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    dsimp only
    exact Real.sq_sqrt (hρ_nonneg y (hsub hy))
  have h2 : ∫ y in (-1 : ℝ)..x, (Real.sqrt (ρ₀ y) * w y) ^ 2 =
      ∫ y in (-1 : ℝ)..x, ρ₀ y * w y ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    dsimp only
    rw [mul_pow, Real.sq_sqrt (hρ_nonneg y (hsub hy))]
  rw [hleft, h1, h2] at hcs
  have hint_ρ : IntervalIntegrable ρ₀ volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) hρ_cont
  have hint_ρw2 : IntervalIntegrable (fun y ↦ ρ₀ y * w y ^ 2) volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) (hρ_cont.mul (hw_cont.pow 2))
  have hm1 : ∫ y in (-1 : ℝ)..x, ρ₀ y ≤ ∫ y in (-1 : ℝ)..1, ρ₀ y := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.setIntegral_mono_set hint_ρ.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hρ_nonneg y ⟨hy.1.le, hy.2⟩)
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right hx.2))
  have hm2 : ∫ y in (-1 : ℝ)..x, ρ₀ y * w y ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ρ₀ y * w y ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.setIntegral_mono_set hint_ρw2.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
        mul_nonneg (hρ_nonneg y ⟨hy.1.le, hy.2⟩) (sq_nonneg _))
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right hx.2))
  have hn1 : 0 ≤ ∫ y in (-1 : ℝ)..x, ρ₀ y :=
    intervalIntegral.integral_nonneg hx.1 fun y hy ↦ hρ_nonneg y (hsub hy)
  have hn2 : 0 ≤ ∫ y in (-1 : ℝ)..x, ρ₀ y * w y ^ 2 :=
    intervalIntegral.integral_nonneg hx.1 fun y hy ↦
      mul_nonneg (hρ_nonneg y (hsub hy)) (sq_nonneg _)
  exact hcs.trans (mul_le_mul hm1 hm2 hn2 (hn1.trans hm1))

/-- Full-interval weighted Cauchy–Schwarz inequality on $[-1, 1]$:
$\left(\int_{-1}^1 \rho_0(y)\,w(y)\,dy\right)^2 \le \left(\int_{-1}^1 \rho_0(y)\,dy\right)
\left(\int_{-1}^1 \rho_0(y)\,w(y)^2\,dy\right)$. -/
theorem weighted_cauchy_schwarz_Icc {ρ₀ w : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ₀ (Set.Icc (-1) 1)) (hρ_nonneg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρ₀ y)
    (hw_cont : ContinuousOn w (Set.Icc (-1) 1)) :
    (∫ y in (-1 : ℝ)..1, ρ₀ y * w y) ^ 2 ≤
      (∫ y in (-1 : ℝ)..1, ρ₀ y) * (∫ y in (-1 : ℝ)..1, ρ₀ y * w y ^ 2) :=
  weighted_cauchy_schwarz_Ioc hρ_cont hρ_nonneg hw_cont ⟨by norm_num, le_rfl⟩

/-! ### 2. Weighted and Dirichlet Poincaré Inequalities on `[-1, 1]` -/

private lemma sq_sub_le_two_mul_integral_deriv_sq {w w' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc (-1) 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (w x - w y) ^ 2 ≤ 2 * ∫ z in (-1 : ℝ)..1, w' z ^ 2 := by
  have hsub_uIcc : Set.uIcc y x ⊆ Set.Icc (-1) 1 :=
    (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset hy hx
  have hint_w' : IntervalIntegrable w' volume y x :=
    (hw'.mono hsub_uIcc).intervalIntegrable
  have hftc : ∫ z in y..x, w' z = w x - w y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ hw z (hsub_uIcc hz)) hint_w'
  have hint_w'2 : IntervalIntegrable (fun z ↦ w' z ^ 2) volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) (hw'.pow 2)
  rcases le_total y x with hyx | hxy
  · have hsub : Set.Icc y x ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc hy.1 hx.2
    have hcs := sq_integral_mul_le_integral_sq_mul hyx
      (continuousOn_const (c := (1 : ℝ))) (hw'.mono hsub)
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    rw [hftc] at hcs
    have hlen : x - y ≤ 2 := by linarith [hx.2, hy.1]
    have hsub_len : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hmono : ∫ z in y..x, w' z ^ 2 ≤ ∫ z in (-1 : ℝ)..1, w' z ^ 2 := by
      rw [intervalIntegral.integral_of_le hyx, intervalIntegral.integral_of_le (by norm_num)]
      exact MeasureTheory.setIntegral_mono_set hint_w'2.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc hy.1 hx.2))
    have hnonneg : 0 ≤ ∫ z in y..x, w' z ^ 2 :=
      intervalIntegral.integral_nonneg hyx fun _ _ ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul hlen hmono hnonneg (by norm_num))
  · have hsub : Set.Icc x y ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc hx.1 hy.2
    have hftc2 : ∫ z in x..y, w' z = w y - w x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz ↦ hw z ((convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset hx hy hz))
        hint_w'.symm
    have hcs := sq_integral_mul_le_integral_sq_mul hxy
      (continuousOn_const (c := (1 : ℝ))) (hw'.mono hsub)
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    rw [hftc2] at hcs
    have hsq_eq : (w x - w y) ^ 2 = (w y - w x) ^ 2 := by ring
    rw [hsq_eq]
    have hlen : y - x ≤ 2 := by linarith [hy.2, hx.1]
    have hmono : ∫ z in x..y, w' z ^ 2 ≤ ∫ z in (-1 : ℝ)..1, w' z ^ 2 := by
      rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le (by norm_num)]
      exact MeasureTheory.setIntegral_mono_set hint_w'2.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc hx.1 hy.2))
    have hnonneg : 0 ≤ ∫ z in x..y, w' z ^ 2 :=
      intervalIntegral.integral_nonneg hxy fun _ _ ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul hlen hmono hnonneg (by norm_num))

/-- **Weighted Poincaré inequality**: if $\rho_0 \ge 0$ is
continuous on $[-1, 1]$ with positive total mass $M_\rho = \int_{-1}^1 \rho_0(x)\,dx > 0$ and
$w \in C^1([-1, 1])$ has zero weighted mean $\int_{-1}^1 \rho_0(x)\,w(x)\,dx = 0$, then
$$\int_{-1}^1 \rho_0(x)\,w(x)^2\,dx \le 2 \left(\int_{-1}^1 \rho_0(x)\,dx\right)
\int_{-1}^1 w'(x)^2\,dx.$$ -/
theorem weighted_poincare_Icc {ρ₀ w w' : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ₀ (Set.Icc (-1) 1)) (hρ_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρ₀ x)
    (hρ_mass : 0 < ∫ x in (-1 : ℝ)..1, ρ₀ x)
    (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc (-1) 1))
    (hmean : ∫ x in (-1 : ℝ)..1, ρ₀ x * w x = 0) :
    ∫ x in (-1 : ℝ)..1, ρ₀ x * w x ^ 2 ≤
      2 * (∫ x in (-1 : ℝ)..1, ρ₀ x) * ∫ x in (-1 : ℝ)..1, w' x ^ 2 := by
  let M : ℝ := ∫ x in (-1 : ℝ)..1, ρ₀ x
  let D : ℝ := ∫ x in (-1 : ℝ)..1, w' x ^ 2
  have hw_cont : ContinuousOn w (Set.Icc (-1) 1) :=
    fun x hx ↦ (hw x hx).continuousAt.continuousWithinAt
  have hint_ρ : IntervalIntegrable ρ₀ volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) hρ_cont
  have hint_ρw : IntervalIntegrable (fun y ↦ ρ₀ y * w y) volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) (hρ_cont.mul hw_cont)
  have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, w x ^ 2 ≤ 2 * D := by
    intro x hx
    have hdiff_id : M * w x = ∫ y in (-1 : ℝ)..1, ρ₀ y * (w x - w y) := by
      have hsub : (fun y ↦ ρ₀ y * (w x - w y)) = fun y ↦ ρ₀ y * w x - ρ₀ y * w y := by
        ext y
        ring
      rw [hsub, intervalIntegral.integral_sub (hint_ρ.mul_const _) hint_ρw,
        intervalIntegral.integral_mul_const, hmean, sub_zero]
    have hcs := weighted_cauchy_schwarz_Icc hρ_cont hρ_nonneg
      ((continuousOn_const (c := w x)).sub hw_cont)
    dsimp only [Pi.sub_apply] at hcs
    rw [← hdiff_id, mul_pow] at hcs
    have hbd : ∫ y in (-1 : ℝ)..1, ρ₀ y * (w x - w y) ^ 2 ≤ M * (2 * D) := by
      calc
        ∫ y in (-1 : ℝ)..1, ρ₀ y * (w x - w y) ^ 2
            ≤ ∫ y in (-1 : ℝ)..1, ρ₀ y * (2 * D) := by
              apply intervalIntegral.integral_mono_on (by norm_num)
                (intervalIntegrable_of_continuousOn_Icc (by norm_num)
                  (hρ_cont.mul ((continuousOn_const.sub hw_cont).pow 2)))
                (intervalIntegrable_of_continuousOn_Icc (by norm_num)
                  (hρ_cont.mul continuousOn_const))
              intro y hy
              exact mul_le_mul_of_nonneg_left
                (sq_sub_le_two_mul_integral_deriv_sq hw hw' hx hy) (hρ_nonneg y hy)
        _ = M * (2 * D) := by
              rw [intervalIntegral.integral_mul_const]
    have hM2 : M ^ 2 * w x ^ 2 ≤ M ^ 2 * (2 * D) := by
      calc
        M ^ 2 * w x ^ 2 ≤ M * ∫ y in (-1 : ℝ)..1, ρ₀ y * (w x - w y) ^ 2 := hcs
        _ ≤ M * (M * (2 * D)) := mul_le_mul_of_nonneg_left hbd hρ_mass.le
        _ = M ^ 2 * (2 * D) := by ring
    exact le_of_mul_le_mul_left hM2 (sq_pos_of_pos hρ_mass)
  calc
    ∫ x in (-1 : ℝ)..1, ρ₀ x * w x ^ 2
        ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * (2 * D) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_of_continuousOn_Icc (by norm_num) (hρ_cont.mul (hw_cont.pow 2)))
            (intervalIntegrable_of_continuousOn_Icc (by norm_num)
              (hρ_cont.mul continuousOn_const))
          intro x hx
          exact mul_le_mul_of_nonneg_left (hpt x hx) (hρ_nonneg x hx)
    _ = 2 * M * D := by
          rw [intervalIntegral.integral_mul_const]
          ring

/-- Pointwise $L^\infty$ bound in terms of $H^1_0(-1, 1)$ seminorm: if
$w \in C^1([-1, 1])$ vanishes at $x = -1$, then $w(x)^2 \le 2 \int_{-1}^1 w'(y)^2\,dy$ for all
$x \in [-1, 1]$. -/
theorem dirichlet_sup_sq_le_two_mul_integral_deriv_sq {w w' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc (-1) 1)) (hw0 : w (-1) = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    w x ^ 2 ≤ 2 * ∫ y in (-1 : ℝ)..1, w' y ^ 2 := by
  have h := sq_sub_le_two_mul_integral_deriv_sq hw hw' hx ⟨le_rfl, by norm_num⟩
  simpa [hw0] using h

/-- **Dirichlet Poincaré inequality**: if $w \in C^1([-1, 1])$ vanishes at
$x = -1$, then $\int_{-1}^1 w(x)^2\,dx \le 4 \int_{-1}^1 w'(x)^2\,dx$. -/
theorem dirichlet_poincare_Icc {w w' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc (-1) 1)) (hw0 : w (-1) = 0) :
    ∫ x in (-1 : ℝ)..1, w x ^ 2 ≤ 4 * ∫ x in (-1 : ℝ)..1, w' x ^ 2 := by
  have hw_cont : ContinuousOn w (Set.Icc (-1) 1) :=
    fun x hx ↦ (hw x hx).continuousAt.continuousWithinAt
  have hint_w2 : IntervalIntegrable (fun x ↦ w x ^ 2) volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) (hw_cont.pow 2)
  calc
    ∫ x in (-1 : ℝ)..1, w x ^ 2
        ≤ ∫ _ in (-1 : ℝ)..1, (2 * ∫ y in (-1 : ℝ)..1, w' y ^ 2) := by
          apply intervalIntegral.integral_mono_on (by norm_num) hint_w2 intervalIntegrable_const
          intro x hx
          exact dirichlet_sup_sq_le_two_mul_integral_deriv_sq hw hw' hw0 hx
    _ = 4 * ∫ x in (-1 : ℝ)..1, w' x ^ 2 := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          ring

/-! ### 3. Differentiation Under the Integral Sign on `[-1, x]` and `[-1, 1]` -/

/-- Leibniz differentiation under the integral sign on $[-1, x]$ ($x \in [-1, 1]$) for a function
$F(t, y)$ continuous in $y$ with continuous partial derivative $F_t(t, y)$ on
$[0, \infty) \times [-1, 1]$. -/
theorem hasDerivWithinAt_integral_Ioc_left {F Ft : ℝ → ℝ → ℝ}
    (hF_cont : ∀ s ≥ 0, ContinuousOn (F s) (Set.Icc (-1) 1))
    (hFt_cont : ContinuousOn Ft.uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1))
    (hF_deriv : ∀ t ≥ 0, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ F s y) (Ft t y) (Set.Ici 0) t)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ y in (-1 : ℝ)..x, F t y)
      (∫ y in (-1 : ℝ)..x, Ft t₀ y) (Set.Ici 0) t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1 :=
    Set.prod_mono (fun _ ht ↦ ht.1) Subset.rfl
  have hunif := hK_compact.uniformContinuousOn_of_continuous (hFt_cont.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀, hmod⟩ := hunif (ε / 4) (by linarith)
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  refine Filter.mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici 0 \ {t₀}) (Metric.ball_mem_nhds t₀ hδ)) ?_
  intro t ⟨ht_sdiff, ht_ball⟩
  obtain ⟨ht_ge, ht_ne⟩ := ht_sdiff
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) (t₀ + 1) := by
    rw [Metric.mem_ball, Real.dist_eq] at ht_ball
    have hlt1 : |t - t₀| < 1 := lt_of_lt_of_le ht_ball (min_le_right _ _)
    exact ⟨ht_ge, by linarith [(abs_lt.mp hlt1).2]⟩
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) (t₀ + 1) := ⟨ht₀, by linarith⟩
  have huIcc_sub : Set.uIcc t₀ t ⊆ Set.Icc (0 : ℝ) (t₀ + 1) :=
    (convex_Icc (0 : ℝ) (t₀ + 1)).ordConnected.uIcc_subset ht₀_Icc ht_Icc
  have hpt_err : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |F t y - F t₀ y - (t - t₀) * Ft t₀ y| ≤ (ε / 4) * |t - t₀| := by
    intro y hy
    let g : ℝ → ℝ := fun s ↦ F s y - s * Ft t₀ y
    have hg_deriv : ∀ s ∈ Set.uIcc t₀ t,
        HasDerivWithinAt g (Ft s y - Ft t₀ y) (Set.uIcc t₀ t) s := by
      intro s hs
      have hs0 : 0 ≤ s := (huIcc_sub hs).1
      have hd1 := (hF_deriv s hs0 y hy).mono (fun w (hw : w ∈ Set.uIcc t₀ t) ↦ (huIcc_sub hw).1)
      have hd2 : HasDerivWithinAt (fun r : ℝ ↦ r * Ft t₀ y) (Ft t₀ y) (Set.uIcc t₀ t) s := by
        simpa using ((hasDerivAt_id s).mul_const (Ft t₀ y)).hasDerivWithinAt
      exact hd1.sub hd2
    have hg_bd : ∀ s ∈ Set.uIcc t₀ t, ‖Ft s y - Ft t₀ y‖ ≤ ε / 4 := by
      intro s hs
      have hdist_s : dist (s, y) (t₀, y) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have hst : dist s t₀ ≤ dist t t₀ := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total t₀ t with hle | hge
          · rw [Set.uIcc_of_le hle] at hs
            rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
            linarith [hs.2]
          · rw [Set.uIcc_of_ge hge] at hs
            rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
            linarith [hs.1]
        exact lt_of_le_of_lt hst
          (lt_of_lt_of_le (Metric.mem_ball.mp ht_ball) (min_le_left _ _))
      exact (hmod (s, y) ⟨huIcc_sub hs, hy⟩ (t₀, y) ⟨ht₀_Icc, hy⟩ hdist_s).le
    have hmvt := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bd left_mem_uIcc right_mem_uIcc
    have hg_diff : g t - g t₀ = F t y - F t₀ y - (t - t₀) * Ft t₀ y := by
      dsimp only [g]
      ring
    simpa only [hg_diff, Real.norm_eq_abs, Real.dist_eq] using hmvt
  have hsub_Icc : Set.Icc (-1 : ℝ) x ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc_right hx.2
  have hFt_slice : ContinuousOn (Ft t₀) (Set.Icc (-1) x) :=
    hFt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨ht₀, hsub_Icc hy⟩
  have hint_Ft : IntervalIntegrable (Ft t₀) volume (-1) x :=
    intervalIntegrable_of_continuousOn_Icc hx.1 hFt_slice
  have hint_Ft_t : IntervalIntegrable (F t) volume (-1) x :=
    intervalIntegrable_of_continuousOn_Icc hx.1 ((hF_cont t ht_ge).mono hsub_Icc)
  have hint_Ft₀ : IntervalIntegrable (F t₀) volume (-1) x :=
    intervalIntegrable_of_continuousOn_Icc hx.1 ((hF_cont t₀ ht₀).mono hsub_Icc)
  have hint_diff : IntervalIntegrable (fun y ↦ F t y - F t₀ y - (t - t₀) * Ft t₀ y) volume (-1) x :=
    (hint_Ft_t.sub hint_Ft₀).sub (hint_Ft.const_mul (t - t₀))
  have hnum_eq : (∫ y in (-1 : ℝ)..x, F t y) - (∫ y in (-1 : ℝ)..x, F t₀ y) -
      (t - t₀) • (∫ y in (-1 : ℝ)..x, Ft t₀ y) =
      ∫ y in (-1 : ℝ)..x, (F t y - F t₀ y - (t - t₀) * Ft t₀ y) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_Ft_t hint_Ft₀,
      ← intervalIntegral.integral_sub (hint_Ft_t.sub hint_Ft₀) (hint_Ft.const_mul _)]
  have hnum_bd : ‖(∫ y in (-1 : ℝ)..x, F t y) - (∫ y in (-1 : ℝ)..x, F t₀ y) -
      (t - t₀) • (∫ y in (-1 : ℝ)..x, Ft t₀ y)‖ ≤ (ε / 2) * |t - t₀| := by
    rw [hnum_eq, Real.norm_eq_abs]
    calc
      |∫ y in (-1 : ℝ)..x, (F t y - F t₀ y - (t - t₀) * Ft t₀ y)|
          ≤ ∫ y in (-1 : ℝ)..x, |F t y - F t₀ y - (t - t₀) * Ft t₀ y| :=
            intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ _ in (-1 : ℝ)..x, ((ε / 4) * |t - t₀|) := by
            apply intervalIntegral.integral_mono_on hx.1 hint_diff.abs intervalIntegrable_const
            intro y hy
            exact hpt_err y (hsub_Icc hy)
      _ = (x - (-1)) * ((ε / 4) * |t - t₀|) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * ((ε / 4) * |t - t₀|) :=
            mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)
      _ = (ε / 2) * |t - t₀| := by ring
  change dist (slope (fun t ↦ ∫ y in (-1 : ℝ)..x, F t y) t₀ t) (∫ y in (-1 : ℝ)..x, Ft t₀ y) < ε
  have hne_sub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
  have hslope_eq : slope (fun t ↦ ∫ y in (-1 : ℝ)..x, F t y) t₀ t -
      ∫ y in (-1 : ℝ)..x, Ft t₀ y =
      (t - t₀)⁻¹ • ((∫ y in (-1 : ℝ)..x, F t y) - (∫ y in (-1 : ℝ)..x, F t₀ y) -
        (t - t₀) • (∫ y in (-1 : ℝ)..x, Ft t₀ y)) := by
    rw [slope_def_field]
    simp only [smul_eq_mul]
    field_simp
  rw [dist_eq_norm, hslope_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  have hne_abs : |t - t₀| ≠ 0 := abs_ne_zero.mpr hne_sub
  calc
    |t - t₀|⁻¹ * ‖(∫ y in (-1 : ℝ)..x, F t y) - (∫ y in (-1 : ℝ)..x, F t₀ y) -
        (t - t₀) • (∫ y in (-1 : ℝ)..x, Ft t₀ y)‖
        ≤ |t - t₀|⁻¹ * ((ε / 2) * |t - t₀|) :=
          mul_le_mul_of_nonneg_left hnum_bd (inv_nonneg.mpr (abs_nonneg _))
    _ = ε / 2 := by
          field_simp
    _ < ε := by linarith

/-- Leibniz differentiation under the integral sign on $[-1, 1]$. -/
theorem hasDerivWithinAt_integral_Icc {F Ft : ℝ → ℝ → ℝ}
    (hF_cont : ∀ s ≥ 0, ContinuousOn (F s) (Set.Icc (-1) 1))
    (hFt_cont : ContinuousOn Ft.uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1))
    (hF_deriv : ∀ t ≥ 0, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ F s y) (Ft t y) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ y in (-1 : ℝ)..1, F t y)
      (∫ y in (-1 : ℝ)..1, Ft t₀ y) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Ioc_left hF_cont hFt_cont hF_deriv ⟨by norm_num, le_rfl⟩ ht₀

/-! ### 4. Differential Grönwall and Continuity Bootstrap Inequalities on `[0, ∞)` -/

private lemma hasDerivWithinAt_integral_right_Ici {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ ∫ τ in (0 : ℝ)..r, g τ) (g s) (Set.Ici 0) s := by
  have hint : IntervalIntegrable g volume 0 s :=
    intervalIntegrable_of_continuousOn_Icc hs (hg_cont.mono fun _ hx ↦ hx.1)
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hmeas : StronglyMeasurableAtFilter g (𝓝[>] 0) volume :=
      ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
        (hg_cont.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
          measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
      ((hg_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
      (hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hg_cont.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt

/-- Exponential decay from $E'(t) + c\,E(t) \le 0$ on $[0, \infty)$:
$E(t) \le E(0)\,e^{-c t}$ for all $t \ge 0$. -/
theorem exp_decay_of_deriv_add_mul_le {E E' : ℝ → ℝ} {c : ℝ}
    (hE : ∀ t ≥ 0, HasDerivWithinAt E (E' t) (Set.Ici 0) t)
    (hineq : ∀ t ≥ 0, E' t + c * E t ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (-c * t) := by
  let g : ℝ → ℝ := fun s ↦ E s * Real.exp (c * s)
  let g' : ℝ → ℝ := fun s ↦ (E' s + c * E s) * Real.exp (c * s)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' s) (Set.Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (c * r))
        (c * Real.exp (c * s)) (Set.Ici 0) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp.hasDerivWithinAt
    convert (hE s hs).mul hexp using 1
    dsimp only [g']
    ring
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  have hg_nonpos : ∀ s ∈ interior (Set.Ici (0 : ℝ)), g' s ≤ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := interior_subset hs
    exact mul_nonpos_of_nonpos_of_nonneg (hineq s hs0) (Real.exp_pos _).le
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset) hg_nonpos
  have hle : g t ≤ g 0 := hanti self_mem_Ici ht ht
  dsimp only [g] at hle
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  calc
    E t = (E t * Real.exp (c * t)) * Real.exp (-c * t) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
          simp
    _ ≤ E 0 * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Integrating factor Grönwall inequality on $[0, \infty)$: if $E'(t) + c\,E(t) \le b(t)\,E(t)
+ f(t)$ for $t \ge 0$ with $b, f$ continuous
on $[0, \infty)$, then
$$e^{c t - \int_0^t b(s)\,ds} E(t) \le E(0) +
\int_0^t e^{c s - \int_0^s b(\tau)\,d\tau} f(s)\,ds.$$ -/
theorem gronwall_exp_inhomog_of_deriv_le {E E' b f : ℝ → ℝ} {c : ℝ}
    (hE : ∀ t ≥ 0, HasDerivWithinAt E (E' t) (Set.Ici 0) t)
    (hb_cont : ContinuousOn b (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hineq : ∀ t ≥ 0, E' t + c * E t ≤ b t * E t + f t) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (c * t - ∫ s in (0 : ℝ)..t, b s) * E t ≤
      E 0 + ∫ s in (0 : ℝ)..t, Real.exp (c * s - ∫ τ in (0 : ℝ)..s, b τ) * f s := by
  let B : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, b τ
  have hB_deriv : ∀ s ≥ 0, HasDerivWithinAt B (b s) (Set.Ici 0) s :=
    fun _ hs ↦ hasDerivWithinAt_integral_right_Ici hb_cont hs
  let W : ℝ → ℝ := fun s ↦ Real.exp (c * s - B s)
  have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W ((c - b s) * W s) (Set.Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ c * r - B r) (c - b s) (Set.Ici 0) s := by
      have hd1 : HasDerivWithinAt (fun r : ℝ ↦ c * r) c (Set.Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
      exact hd1.sub (hB_deriv s hs)
    convert hexp.exp using 1
    dsimp only [W]
    ring
  let G : ℝ → ℝ := fun s ↦ W s * E s - ∫ τ in (0 : ℝ)..s, W τ * f τ
  let G' : ℝ → ℝ := fun s ↦ W s * (E' s + c * E s - b s * E s - f s)
  have hW_cont : ContinuousOn W (Set.Ici 0) :=
    fun s hs ↦ (hW_deriv s hs).continuousWithinAt
  have hWf_cont : ContinuousOn (fun s ↦ W s * f s) (Set.Ici 0) := hW_cont.mul hf_cont
  have hG_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt G (G' s) (Set.Ici 0) s := by
    intro s hs
    have hint_d := hasDerivWithinAt_integral_right_Ici hWf_cont hs
    convert ((hW_deriv s hs).mul (hE s hs)).sub hint_d using 1
    dsimp only [G']
    ring
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    fun s hs ↦ (hG_deriv s hs).continuousWithinAt
  have hG_nonpos : ∀ s ∈ interior (Set.Ici (0 : ℝ)), G' s ≤ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := interior_subset hs
    have hsub : E' s + c * E s - b s * E s - f s ≤ 0 := by linarith [hineq s hs0]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub
  have hanti : AntitoneOn G (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hG_cont
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).mono interior_subset) hG_nonpos
  have hle : G t ≤ G 0 := hanti self_mem_Ici ht ht
  dsimp only [G, W, B] at hle
  simp only [mul_zero, intervalIntegral.integral_same, sub_self, Real.exp_zero, one_mul,
    sub_zero] at hle
  linarith

/-- Quadratic-to-linear Grönwall inequality: if $Y(t) \ge 0$ satisfies
$\frac{d}{dt} \left(\frac{\mu}{2} Y(t)^2\right) \le \alpha(t)\,Y(t)^2 + \beta(t)\,Y(t)$ on
$[0, \infty)$ with $\mu > 0$ and $\alpha, \beta \ge 0$ continuous, then
$$Y(t) \le \left(Y(0) + \frac{1}{\mu}\int_0^t \beta(s)\,ds\right)
\exp\left(\frac{1}{\mu}\int_0^t \alpha(s)\,ds\right).$$ -/
theorem sqrt_gronwall_of_deriv_sq_le {Y Y' α β : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hY_nonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hY : ∀ t ≥ 0, HasDerivWithinAt Y (Y' t) (Set.Ici 0) t)
    (hα_cont : ContinuousOn α (Set.Ici 0)) (hβ_cont : ContinuousOn β (Set.Ici 0))
    (hα_nonneg : ∀ t ≥ 0, 0 ≤ α t) (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t)
    (hineq : ∀ t ≥ 0, μ * (Y t * Y' t) ≤ α t * Y t ^ 2 + β t * Y t) {t : ℝ} (ht : 0 ≤ t) :
    Y t ≤ (Y 0 + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
      Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) := by
  have h_eps : ∀ ε > 0, Real.sqrt (Y t ^ 2 + ε) ≤
      (Real.sqrt (Y 0 ^ 2 + ε) + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
        Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) := by
    intro ε hε
    let Z : ℝ → ℝ := fun s ↦ Real.sqrt (Y s ^ 2 + ε)
    let Z' : ℝ → ℝ := fun s ↦ Y s * Y' s / Z s
    have hZ_pos : ∀ s ≥ 0, 0 < Z s := fun s _ ↦ Real.sqrt_pos.mpr (by positivity)
    have hZ_sq : ∀ s ≥ 0, Z s ^ 2 = Y s ^ 2 + ε := fun s _ ↦ Real.sq_sqrt (by positivity)
    have hY_le_Z : ∀ s ≥ 0, Y s ≤ Z s := by
      intro s hs
      have hsq : Y s ^ 2 ≤ Z s ^ 2 := by linarith [hZ_sq s hs]
      nlinarith [hY_nonneg s hs, (hZ_pos s hs).le]
    have hZ_deriv : ∀ s ≥ 0, HasDerivWithinAt Z (Z' s) (Set.Ici 0) s := by
      intro s hs
      have hsq_d : HasDerivWithinAt (fun r ↦ Y r ^ 2 + ε) (2 * Y s * Y' s) (Set.Ici 0) s := by
        convert HasDerivWithinAt.pow (hY s hs) 2 |>.add_const ε using 1
        ring
      have hne : Y s ^ 2 + ε ≠ 0 := by positivity
      convert HasDerivWithinAt.sqrt hsq_d hne using 1
      dsimp only [Z', Z]
      field_simp
    have hZ_ineq : ∀ s ≥ 0, Z' s + 0 * Z s ≤ (α s / μ) * Z s + β s / μ := by
      intro s hs
      rw [zero_mul, add_zero]
      have hZs := hZ_pos s hs
      have hmul : μ * Z s * Z' s = μ * (Y s * Y' s) := by
        dsimp only [Z']
        field_simp
      have hbd : μ * (Y s * Y' s) ≤ α s * Z s ^ 2 + β s * Z s := by
        have h1 : α s * Y s ^ 2 ≤ α s * Z s ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [hZ_sq s hs]) (hα_nonneg s hs)
        have h2 : β s * Y s ≤ β s * Z s :=
          mul_le_mul_of_nonneg_left (hY_le_Z s hs) (hβ_nonneg s hs)
        linarith [hineq s hs]
      have hdiv_pos : 0 < μ * Z s := mul_pos hμ hZs
      have hrhs : (α s / μ) * Z s + β s / μ = (α s * Z s ^ 2 + β s * Z s) / (μ * Z s) := by
        field_simp
      rw [hrhs, le_div_iff₀ hdiv_pos]
      linarith [hmul]
    have hgr := gronwall_exp_inhomog_of_deriv_le hZ_deriv
      (hα_cont.div_const μ) (hβ_cont.div_const μ) hZ_ineq ht
    simp only [zero_mul, zero_sub] at hgr
    have hA_int : ∫ s in (0 : ℝ)..t, α s / μ = (1 / μ) * ∫ s in (0 : ℝ)..t, α s := by
      simp_rw [div_eq_mul_inv, mul_comm _ μ⁻¹]
      rw [intervalIntegral.integral_const_mul]
      ring
    have hB_int : ∫ s in (0 : ℝ)..t, β s / μ = (1 / μ) * ∫ s in (0 : ℝ)..t, β s := by
      simp_rw [div_eq_mul_inv, mul_comm _ μ⁻¹]
      rw [intervalIntegral.integral_const_mul]
      ring
    have hA_cont_int : ContinuousOn (fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, α τ / μ)) (Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn (ContinuousOn.neg fun s hs ↦
        (hasDerivWithinAt_integral_right_Ici (hα_cont.div_const μ) hs).continuousWithinAt)
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, α τ / μ) * (β s / μ) ≤
        (1 / μ) * ∫ s in (0 : ℝ)..t, β s := by
      rw [← hB_int]
      apply intervalIntegral.integral_mono_on ht
        (intervalIntegrable_of_continuousOn_Icc ht
          ((hA_cont_int.mul (hβ_cont.div_const μ)).mono fun _ h ↦ h.1))
        (intervalIntegrable_of_continuousOn_Icc ht
          ((hβ_cont.div_const μ).mono fun _ h ↦ h.1))
      intro s hs
      dsimp only [Pi.mul_apply]
      have hnonneg_int : 0 ≤ ∫ τ in (0 : ℝ)..s, α τ / μ :=
        intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
          div_nonneg (hα_nonneg τ hτ.1) hμ.le
      have hexp_le : Real.exp (-∫ τ in (0 : ℝ)..s, α τ / μ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have hβs : 0 ≤ β s / μ := div_nonneg (hβ_nonneg s hs.1) hμ.le
      nlinarith
    have hZ_bd : Real.exp (-(1 / μ) * ∫ s in (0 : ℝ)..t, α s) * Z t ≤
        Z 0 + (1 / μ) * ∫ s in (0 : ℝ)..t, β s := by
      have hrew : -(1 / μ) * ∫ s in (0 : ℝ)..t, α s = -∫ s in (0 : ℝ)..t, α s / μ := by
        rw [hA_int]
        ring
      rw [hrew]
      linarith
    have hmul_exp := mul_le_mul_of_nonneg_left hZ_bd
      (Real.exp_pos ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)).le
    have hexp_cancel :
        Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) *
          (Real.exp (-(1 / μ) * ∫ s in (0 : ℝ)..t, α s) * Z t) = Z t := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    rw [hexp_cancel, mul_comm] at hmul_exp
    exact hmul_exp
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      (Real.sqrt (Y 0 ^ 2 + ε) + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
        Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)) (𝓝[>] 0)
      (𝓝 ((Y 0 + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
        Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s))) := by
    have hsq0 : Real.sqrt (Y 0 ^ 2 + 0) = Y 0 := by
      rw [add_zero, Real.sqrt_sq (hY_nonneg 0 le_rfl)]
    have hc : Continuous (fun ε : ℝ ↦
        (Real.sqrt (Y 0 ^ 2 + ε) + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
          Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)) := by fun_prop
    simpa only [hsq0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (Y t ^ 2 + ε)) (𝓝[>] 0) (𝓝 (Y t)) := by
    have hsqt : Real.sqrt (Y t ^ 2 + 0) = Y t := by
      rw [add_zero, Real.sqrt_sq (hY_nonneg t ht)]
    have hc : Continuous (fun ε : ℝ ↦ Real.sqrt (Y t ^ 2 + ε)) := by fun_prop
    simpa only [hsqt] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

/-- **Continuity bootstrap principle on $[0, \infty)$**:
if $\Phi : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, \infty)$ with $\Phi(0) < B$, and every
$t \ge 0$ satisfying $\Phi(t) \le B$ automatically satisfies the strict bound $\Phi(t) < B$, then
$\Phi(t) < B$ holds for all $t \ge 0$. -/
theorem bootstrap_lt_of_continuousOn {Φ : ℝ → ℝ} {B : ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (h0 : Φ 0 < B)
    (hstep : ∀ t ≥ 0, Φ t ≤ B → Φ t < B) {t : ℝ} (ht : 0 ≤ t) :
    Φ t < B := by
  by_contra! hge
  let S : Set ℝ := Set.Ici 0 ∩ Φ ⁻¹' Set.Ici B
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hS_ne : S.Nonempty := ⟨t, ht, hge⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0eq
    have hB : B ≤ Φ 0 := by simpa [t₀, h0eq, S] using ht₀_mem.2
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht₀_ne)
  have hleft : ∀ s ∈ Set.Ioo (0 : ℝ) t₀, Φ s ≤ B := by
    intro s hs
    by_contra! hgt
    have hs_mem : s ∈ S := ⟨hs.1.le, hgt.le⟩
    have hle_s : t₀ ≤ s := csInf_le hS_bdd hs_mem
    linarith [hs.2]
  have ht₀_le : Φ t₀ ≤ B := by
    have htend_id : Tendsto (fun s : ℝ ↦ s) (𝓝[<] t₀) (𝓝 t₀) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have htend_within : Tendsto (fun s : ℝ ↦ s) (𝓝[<] t₀) (𝓝[Set.Ici 0] t₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨htend_id, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      exact hs.1.le
    have htend_Φ : Tendsto Φ (𝓝[<] t₀) (𝓝 (Φ t₀)) :=
      (hcont t₀ ht₀_mem.1).tendsto.comp htend_within
    refine isClosed_Iic.mem_of_tendsto htend_Φ ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
    exact hleft s hs
  have ht₀_lt : Φ t₀ < B := hstep t₀ ht₀_mem.1 ht₀_le
  have ht₀_ge : B ≤ Φ t₀ := ht₀_mem.2
  linarith

/-! ### 5. Interior Integration by Parts, Mixed-Partial Commutativity, and Uniqueness Tools -/

/-- Quotient rule for `HasDerivWithinAt` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_div_Ici {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici 0) s)
    (hg : HasDerivWithinAt g g' (Set.Ici 0) s) (hg0 : g s ≠ 0) :
    HasDerivWithinAt (fun r ↦ f r / g r) ((f' * g s - f s * g') / g s ^ 2) (Set.Ici 0) s :=
  HasDerivWithinAt.div hf hg hg0

/-- Integration by parts on $[-1, 1]$ requiring interior spatial derivatives on $(-1, 1)$ and
continuity up to $[-1, 1]$. -/
theorem integral_mul_deriv_Icc_of_Ioo {u v u' v' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (-1) 1))
    (hv_cont : ContinuousOn v (Set.Icc (-1) 1))
    (hu : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Set.Icc (-1) 1))
    (hv' : ContinuousOn v' (Set.Icc (-1) 1)) :
    ∫ x in (-1 : ℝ)..1, u x * v' x =
      u 1 * v 1 - u (-1) * v (-1) - ∫ x in (-1 : ℝ)..1, u' x * v x := by
  have hu_ab : ContinuousOn u [[-1, 1]] := by rwa [Set.uIcc_of_le (by norm_num)]
  have hv_ab : ContinuousOn v [[-1, 1]] := by rwa [Set.uIcc_of_le (by norm_num)]
  have hu'_int : IntervalIntegrable u' volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) hu'
  have hv'_int : IntervalIntegrable v' volume (-1) 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) hv'
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_ab hv_ab
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hu'_int hv'_int
  · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    exact hu x hx
  · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    exact hv x hx

/-- Homogeneous integration by parts on $[-1, 1]$ from interior derivatives on $(-1, 1)$. -/
theorem integral_mul_deriv_eq_zero_of_Ioo {u v u' v' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (-1) 1))
    (hv_cont : ContinuousOn v (Set.Icc (-1) 1))
    (hu : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Set.Icc (-1) 1))
    (hv' : ContinuousOn v' (Set.Icc (-1) 1))
    (hbc_neg : u (-1) * v (-1) = 0) (hbc_pos : u 1 * v 1 = 0) :
    ∫ x in (-1 : ℝ)..1, u x * v' x = -∫ x in (-1 : ℝ)..1, u' x * v x := by
  rw [integral_mul_deriv_Icc_of_Ioo hu_cont hv_cont hu hv hu' hv', hbc_pos, hbc_neg]
  ring

/-- **1D Schwarz commutativity of mixed space-time derivatives** on $[-1, 1] \times [0, \infty)$:
if $\partial_x F = F_x$, $\partial_t F = F_t$, and $\partial_t F_x = F_{xt}$ with $F_x(\cdot, s)$
continuous on $[-1, 1]$ and $F_{xt}$ jointly continuous on $[-1, 1] \times [0, \infty)$, then
$\partial_x F_t(x, t) = F_{xt}(x, t)$ for all $x \in (-1, 1)$ and $t \ge 0$. -/
theorem hasDerivAt_comm_of_hasDerivWithinAt_Ioo {F Fx Ft Fxt : ℝ → ℝ → ℝ}
    (hFx_cont : ∀ s ≥ 0, ContinuousOn (fun ξ ↦ Fx ξ s) (Set.Icc (-1) 1))
    (hFxt_cont : ContinuousOn Fxt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hF_x : ∀ s ≥ 0, ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun z ↦ F z s) (Fx ξ s) ξ)
    (hF_t : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ s ≥ 0,
      HasDerivWithinAt (fun r ↦ F ξ r) (Ft ξ s) (Set.Ici 0) s)
    (hFx_t : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ s ≥ 0,
      HasDerivWithinAt (fun r ↦ Fx ξ r) (Fxt ξ s) (Set.Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun ξ ↦ Ft ξ t) (Fxt x t) x := by
  have hFxt_swap : ContinuousOn (fun s ξ ↦ Fxt ξ s).uncurry
      (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have heq : (fun s ξ ↦ Fxt ξ s).uncurry = Fxt.uncurry ∘ Prod.swap := by ext ⟨_, _⟩; rfl
    rw [heq]
    exact hFxt_cont.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hftc_id : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1,
      Ft ξ t = Ft (-1) t + ∫ z in (-1 : ℝ)..ξ, Fxt z t := by
    intro ξ hξ
    have hd_int := hasDerivWithinAt_integral_Ioc_left
      (F := fun s z ↦ Fx z s) (Ft := fun s z ↦ Fxt z s)
      hFx_cont hFxt_swap (fun s hs z hz ↦ hFx_t z hz s hs) hξ ht
    have hev_s : (fun s ↦ ∫ z in (-1 : ℝ)..ξ, Fx z s) =ᶠ[𝓝[Set.Ici 0] t]
        fun s ↦ F ξ s - F (-1) s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hsub : Set.uIcc (-1 : ℝ) ξ ⊆ Set.Icc (-1) 1 := by
        rw [Set.uIcc_of_le hξ.1]
        exact Set.Icc_subset_Icc_right hξ.2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz ↦ hF_x s hs z (hsub hz))
        (intervalIntegrable_of_continuousOn_Icc hξ.1 ((hFx_cont s hs).mono
          (Set.Icc_subset_Icc_right hξ.2)))
    have h0_val : ∫ z in (-1 : ℝ)..ξ, Fx z t = F ξ t - F (-1) t := by
      have hsub : Set.uIcc (-1 : ℝ) ξ ⊆ Set.Icc (-1) 1 := by
        rw [Set.uIcc_of_le hξ.1]
        exact Set.Icc_subset_Icc_right hξ.2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz ↦ hF_x t ht z (hsub hz))
        (intervalIntegrable_of_continuousOn_Icc hξ.1 ((hFx_cont t ht).mono
          (Set.Icc_subset_Icc_right hξ.2)))
    have hd1 : HasDerivWithinAt (fun s ↦ F ξ s - F (-1) s)
        (∫ z in (-1 : ℝ)..ξ, Fxt z t) (Set.Ici 0) t :=
      hd_int.congr_of_eventuallyEq hev_s.symm h0_val.symm
    have hd2 : HasDerivWithinAt (fun s ↦ F ξ s - F (-1) s)
        (Ft ξ t - Ft (-1) t) (Set.Ici 0) t :=
      (hF_t ξ hξ t ht).sub (hF_t (-1) ⟨le_rfl, by norm_num⟩ t ht)
    have heq_d := (hd2.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      (hd1.derivWithin (uniqueDiffOn_Ici 0 t ht))
    linarith
  have hslice : ContinuousOn (fun z ↦ Fxt z t) (Set.Icc (-1) 1) :=
    hFxt_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz ↦ ⟨hz, ht⟩
  have hint : IntervalIntegrable (fun z ↦ Fxt z t) volume (-1) x :=
    intervalIntegrable_of_continuousOn_Icc hx.1.le (hslice.mono (Set.Icc_subset_Icc_right hx.2.le))
  have hmeas : StronglyMeasurableAtFilter (fun z ↦ Fxt z t) (𝓝 x) volume :=
    (hslice.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hcont_at : ContinuousAt (fun z ↦ Fxt z t) x :=
    hslice.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hd_prim : HasDerivAt (fun ξ ↦ Ft (-1) t + ∫ z in (-1 : ℝ)..ξ, Fxt z t) (Fxt x t) x :=
    (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at).const_add (Ft (-1) t)
  refine hd_prim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
  exact hftc_id ξ ⟨hξ.1.le, hξ.2.le⟩

/-- Homogeneous Grönwall uniqueness lemma on $[0, T]$: if $E(t) \ge 0$, $E(0) = 0$, and
$E'(t) \le K\,E(t)$ on $[0, T]$, then $E(t) = 0$ for all $t \in [0, T]$. -/
theorem gronwall_eq_zero_of_deriv_le {E E' : ℝ → ℝ} {K T : ℝ}
    (hE_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ E t)
    (hE0 : E 0 = 0)
    (hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt E (E' t) (Set.Icc 0 T) t)
    (hineq : ∀ t ∈ Set.Icc (0 : ℝ) T, E' t ≤ K * E t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    E t = 0 := by
  let g : ℝ → ℝ := fun s ↦ E s * Real.exp (-K * s)
  let g' : ℝ → ℝ := fun s ↦ (E' s - K * E s) * Real.exp (-K * s)
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt g (g' s) (Set.Icc 0 T) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-K * r))
        (-K * Real.exp (-K * s)) (Set.Icc 0 T) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-K)).exp.hasDerivWithinAt
    convert (hE_deriv s hs).mul hexp using 1
    dsimp only [g']
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  have hanti : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
        (by linarith [hineq s (interior_subset hs)]) (Real.exp_pos _).le)
  have hle : g t ≤ g 0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [g] at hle
  rw [hE0, zero_mul] at hle
  have hge : 0 ≤ E t * Real.exp (-K * t) :=
    mul_nonneg (hE_nonneg t ht) (Real.exp_pos _).le
  have hprod0 : E t * Real.exp (-K * t) = 0 := le_antisymm hle hge
  exact (mul_eq_zero.mp hprod0).resolve_right (Real.exp_pos _).ne'

/-- Vanishing of a continuous function on $[-1, 1]$ from vanishing of its strictly positively
weighted $L^2$ integral. -/
theorem eq_zero_on_Icc_of_integral_mul_sq_eq_zero {ρ₀ g : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ₀ (Set.Icc (-1) 1))
    (hρ_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < ρ₀ x)
    (hg_cont : ContinuousOn g (Set.Icc (-1) 1))
    (hint0 : ∫ x in (-1 : ℝ)..1, ρ₀ x * g x ^ 2 = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    g x = 0 := by
  by_contra hne
  have hpos : 0 < ρ₀ x * g x ^ 2 := mul_pos (hρ_pos x hx) (sq_pos_of_ne_zero hne)
  have hint_pos : 0 < ∫ y in (-1 : ℝ)..1, ρ₀ y * g y ^ 2 :=
    intervalIntegral.integral_pos (by norm_num) (hρ_cont.mul (hg_cont.pow 2))
      (fun y hy ↦ mul_nonneg (hρ_pos y ⟨hy.1.le, hy.2⟩).le (sq_nonneg _))
      ⟨x, hx, hpos⟩
  linarith

end Papers.arxiv_2504_05130

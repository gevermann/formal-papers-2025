module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar,
   "Arnol'd's limit and the Lagrange inversion", arXiv:2507.22743 (v1),
   https://arxiv.org/abs/2507.22743v1 (2025). Original paper copyright (c) 2025 Martin Klazar,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Analytic Taylor Composition, Trigonometric Analyticity, and Degree-7 Expansions

Formalizes the analytic Taylor-series composition and quotient-limit calculus, real-analyticity of
trigonometric and inverse-trigonometric functions and their compositions, Klazar's $\pi/2$
boundary-limit proof that $\sin(\tan x)$ and $\tan(\sin x)$ have distinct Taylor series at $0$, and
the explicit degree-$7$ Taylor expansion of $\sin(\tan x) - \tan(\sin x)$ for Martin Klazar,
*Arnol'd's limit and the Lagrange inversion* (`arXiv:2507.22743v1`).

## Main declarations

* **Formal Taylor series composition and quotient-limit calculus**:
  - `Papers.arxiv_2507_22743.taylorSeries_id_zero`,
    `Papers.arxiv_2507_22743.coeff_one_taylorSeries_zero`,
    `Papers.arxiv_2507_22743.taylorSeries_comp_zero`: identity, linear coefficient, and
    composition-substitution laws for `TauCeti.taylorSeries` at `0`.
  - `Papers.arxiv_2507_22743.eventually_ne_zero_nhdsNE_of_taylorSeries_ne_zero`,
    `Papers.arxiv_2507_22743.tendsto_div_pow_order_taylorSeries`,
    `Papers.arxiv_2507_22743.isLittleO_sub_coeff_order_mul_pow_of_taylorSeries_ne_zero`,
    `Papers.arxiv_2507_22743.tendsto_div_of_taylorSeries_order_eq`: isolated-zero nonvanishing,
    leading-monomial asymptotics, and equal-order quotient limits from `TauCeti.taylorSeries` at
    `0`.
* **Real trigonometric and inverse-trigonometric analyticity**:
  - `Papers.arxiv_2507_22743.analyticAt_tan_of_cos_ne_zero`,
    `Papers.arxiv_2507_22743.analyticAt_tan_zero`,
    `Papers.arxiv_2507_22743.analyticAt_arcsin_zero`,
    `Papers.arxiv_2507_22743.analyticAt_arctan_zero`,
    `Papers.arxiv_2507_22743.analyticAt_sin_comp_tan_zero`,
    `Papers.arxiv_2507_22743.analyticAt_tan_comp_sin_zero`,
    `Papers.arxiv_2507_22743.analyticAt_arctan_comp_arcsin_zero`,
    `Papers.arxiv_2507_22743.analyticAt_arcsin_comp_arctan_zero`,
    `Papers.arxiv_2507_22743.analyticOnNhd_sin_comp_tan_Ioo`,
    `Papers.arxiv_2507_22743.analyticOnNhd_tan_comp_sin_Ioo`.
* **Boundary-limit contrast at $\pi/2$ and distinctness of Taylor series**:
  - `Papers.arxiv_2507_22743.tendsto_tan_comp_sin_pi_div_two`,
    `Papers.arxiv_2507_22743.tendsto_tan_comp_sin_nhdsNE_pi_div_two`,
    `Papers.arxiv_2507_22743.not_exists_tendsto_sin_comp_tan_nhdsLT_pi_div_two`,
    `Papers.arxiv_2507_22743.not_exists_tendsto_sin_comp_tan_nhdsNE_pi_div_two`,
    `Papers.arxiv_2507_22743.taylorSeries_sin_comp_tan_ne_taylorSeries_tan_comp_sin`.
* **Degree-$7$ Taylor expansion of $\sin(\tan x) - \tan(\sin x)$**:
  - `Papers.arxiv_2507_22743.order_taylorSeries_sin_tan_sub_tan_sin`,
    `Papers.arxiv_2507_22743.coeff_seven_taylorSeries_sin_tan_sub_tan_sin`.

## Source correspondence

* `arXiv:2507.22743v1`, `\label{sec_limi}` (lines 63--67, asymptotic expansion
  $-\frac{1}{30} x^7 + o(x^7)$ as $x \to 0$):
  `Papers.arxiv_2507_22743.order_taylorSeries_sin_tan_sub_tan_sin`,
  `Papers.arxiv_2507_22743.coeff_seven_taylorSeries_sin_tan_sub_tan_sin`,
  `Papers.arxiv_2507_22743.isLittleO_sub_coeff_order_mul_pow_of_taylorSeries_ne_zero`.
* `arXiv:2507.22743v1`, Section 2 application to Arnol'd's limit (lines 162--168, formal power
  series composition and the $\pi/2$ distinctness argument):
  `Papers.arxiv_2507_22743.taylorSeries_id_zero`,
  `Papers.arxiv_2507_22743.coeff_one_taylorSeries_zero`,
  `Papers.arxiv_2507_22743.taylorSeries_comp_zero`,
  `Papers.arxiv_2507_22743.eventually_ne_zero_nhdsNE_of_taylorSeries_ne_zero`,
  `Papers.arxiv_2507_22743.tendsto_div_pow_order_taylorSeries`,
  `Papers.arxiv_2507_22743.tendsto_div_of_taylorSeries_order_eq`,
  `Papers.arxiv_2507_22743.analyticAt_tan_of_cos_ne_zero`,
  `Papers.arxiv_2507_22743.analyticAt_tan_zero`,
  `Papers.arxiv_2507_22743.analyticAt_arcsin_zero`,
  `Papers.arxiv_2507_22743.analyticAt_arctan_zero`,
  `Papers.arxiv_2507_22743.analyticAt_sin_comp_tan_zero`,
  `Papers.arxiv_2507_22743.analyticAt_tan_comp_sin_zero`,
  `Papers.arxiv_2507_22743.analyticAt_arctan_comp_arcsin_zero`,
  `Papers.arxiv_2507_22743.analyticAt_arcsin_comp_arctan_zero`,
  `Papers.arxiv_2507_22743.analyticOnNhd_sin_comp_tan_Ioo`,
  `Papers.arxiv_2507_22743.analyticOnNhd_tan_comp_sin_Ioo`,
  `Papers.arxiv_2507_22743.tendsto_tan_comp_sin_pi_div_two`,
  `Papers.arxiv_2507_22743.tendsto_tan_comp_sin_nhdsNE_pi_div_two`,
  `Papers.arxiv_2507_22743.not_exists_tendsto_sin_comp_tan_nhdsLT_pi_div_two`,
  `Papers.arxiv_2507_22743.not_exists_tendsto_sin_comp_tan_nhdsNE_pi_div_two`,
  `Papers.arxiv_2507_22743.taylorSeries_sin_comp_tan_ne_taylorSeries_tan_comp_sin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22743

open Filter Function Set Asymptotics
open scoped Topology

/-! ### 1. Formal Taylor Series Composition and Quotient-Limit Calculus -/

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The formal Taylor series of the identity function `x ↦ x` at `0` is `PowerSeries.X`. -/
theorem taylorSeries_id_zero :
    TauCeti.taylorSeries (fun x : 𝕜 ↦ x) 0 = PowerSeries.X := by
  simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (𝕜 := 𝕜) (a := (0 : 𝕜))

/-- The linear coefficient `[X^1]` of `TauCeti.taylorSeries f 0` equals `deriv f 0`. -/
theorem coeff_one_taylorSeries_zero {f : 𝕜 → 𝕜} :
    PowerSeries.coeff 1 (TauCeti.taylorSeries f 0) = deriv f 0 := by
  rw [TauCeti.coeff_taylorSeries, iterate_one]
  exact dslope_same f 0

/-- **Formal Taylor series of a composition at `0`.** If `g` and `u` are analytic at `0` with
`u 0 = 0`, then the Taylor series of `g ∘ u` at `0` is the formal power-series substitution of
`taylorSeries u 0` into `taylorSeries g 0`. -/
theorem taylorSeries_comp_zero {g u : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g 0) (hu : AnalyticAt 𝕜 u 0)
    (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (g ∘ u) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) := by
  let U := TauCeti.taylorSeries u 0
  let V := TauCeti.taylorSeries (dslope u 0) 0
  have hUV : U = PowerSeries.X * V := by
    simpa [U, V, hu0] using TauCeti.taylorSeries_eq_const_add_X_mul_dslope u 0
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    exact hu0
  have hU : PowerSeries.HasSubst U := .of_constantCoeff_zero' hU0
  suffices ∀ n : ℕ, ∀ {g : 𝕜 → 𝕜}, AnalyticAt 𝕜 g 0 →
      PowerSeries.coeff n (TauCeti.taylorSeries (g ∘ u) 0) =
        PowerSeries.coeff n ((TauCeti.taylorSeries g 0).subst U) by
    ext n
    exact this n hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hg
    rcases n with _ | n
    · rw [PowerSeries.coeff_subst_eq_sum_range _ hU0 0, Finset.sum_range_one, pow_zero,
        TauCeti.coeff_taylorSeries, TauCeti.coeff_taylorSeries]
      simp [Function.comp_apply, hu0]
    · have hgu_eq : g ∘ u = (fun _ : 𝕜 ↦ g 0) + u * (dslope g 0 ∘ u) := by
        ext x
        have hd := sub_smul_dslope g 0 (u x)
        simp only [sub_zero, smul_eq_mul] at hd
        simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
        linear_combination -hd
      have hdgu : AnalyticAt 𝕜 (dslope g 0 ∘ u) 0 := (hg.dslope 0).comp_of_eq hu hu0
      have hlhs : TauCeti.taylorSeries (g ∘ u) 0 =
          PowerSeries.C (g 0) + PowerSeries.X * (V * TauCeti.taylorSeries (dslope g 0 ∘ u) 0) := by
        rw [hgu_eq, TauCeti.taylorSeries_add analyticAt_const (hu.mul hdgu),
          TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul hu hdgu, ← mul_assoc, ← hUV]
      have hrhs : (TauCeti.taylorSeries g 0).subst U =
          PowerSeries.C (g 0) +
            PowerSeries.X * (V * (TauCeti.taylorSeries (dslope g 0) 0).subst U) := by
        conv_lhs => rw [TauCeti.taylorSeries_eq_const_add_X_mul_dslope g 0]
        rw [PowerSeries.subst_add hU, PowerSeries.subst_C, PowerSeries.subst_mul hU,
          PowerSeries.subst_X hU, hUV, mul_assoc]
        rfl
      rw [hlhs, hrhs, map_add, map_add, PowerSeries.coeff_succ_C, zero_add, zero_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 < n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [ih p.2 hp2 (hg.dslope 0)]

private lemma eq_pow_order_mul_iterate_dslope {f : 𝕜 → 𝕜}
    (h0 : TauCeti.taylorSeries f 0 ≠ 0) (x : 𝕜) :
    f x = x ^ (TauCeti.taylorSeries f 0).order.toNat *
      (swap dslope 0)^[(TauCeti.taylorSeries f 0).order.toNat] f x := by
  have hj : ∀ j < (TauCeti.taylorSeries f 0).order.toNat, (swap dslope 0)^[j] f 0 = 0 := by
    intro j hj
    rw [← TauCeti.coeff_taylorSeries]
    refine PowerSeries.coeff_of_lt_order j ?_
    rwa [← PowerSeries.coe_toNat_order h0, ENat.natCast_lt_natCast]
  simpa only [sub_zero, smul_eq_mul] using
    (pow_sub_smul_iterate_dslope_of_zero (TauCeti.taylorSeries f 0).order.toNat hj x).symm

/-- If `f : 𝕜 → 𝕜` is analytic at `0` with nonzero Taylor series at `0`, then `f x ≠ 0` on a
punctured neighborhood of `0`. -/
theorem eventually_ne_zero_nhdsNE_of_taylorSeries_ne_zero {f : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) (h0 : TauCeti.taylorSeries f 0 ≠ 0) :
    ∀ᶠ x in 𝓝[≠] (0 : 𝕜), f x ≠ 0 := by
  let k := (TauCeti.taylorSeries f 0).order.toNat
  let gk := (swap dslope 0)^[k] f
  have hgk_cont : ContinuousAt gk 0 := (hf.iterate_dslope k).continuousAt
  have hgk0 : gk 0 ≠ 0 := by
    rw [show gk 0 = PowerSeries.coeff k (TauCeti.taylorSeries f 0) from
      (TauCeti.coeff_taylorSeries f 0 k).symm]
    exact PowerSeries.coeff_order h0
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hgk_cont.eventually_ne hgk0),
    self_mem_nhdsWithin] with x hgx hx
  rw [eq_pow_order_mul_iterate_dslope h0 x]
  exact mul_ne_zero (pow_ne_zero k hx) hgx

/-- If `f : 𝕜 → 𝕜` is analytic at `0` with nonzero Taylor series at `0` of order `k`, then
`f x / x ^ k` tends to the leading Taylor coefficient `[X^k] (taylorSeries f 0)` along `𝓝[≠] 0`. -/
theorem tendsto_div_pow_order_taylorSeries {f : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) (h0 : TauCeti.taylorSeries f 0 ≠ 0) :
    Filter.Tendsto (fun x : 𝕜 ↦ f x / x ^ (TauCeti.taylorSeries f 0).order.toNat) (𝓝[≠] 0)
      (𝓝 (PowerSeries.coeff (TauCeti.taylorSeries f 0).order.toNat
        (TauCeti.taylorSeries f 0))) := by
  let k := (TauCeti.taylorSeries f 0).order.toNat
  let gk := (swap dslope 0)^[k] f
  have hgk : Filter.Tendsto gk (𝓝[≠] 0)
      (𝓝 (PowerSeries.coeff k (TauCeti.taylorSeries f 0))) := by
    rw [TauCeti.coeff_taylorSeries]
    exact (hf.iterate_dslope k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hgk.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change gk x = f x / x ^ k
  rw [eq_pow_order_mul_iterate_dslope h0 x, mul_div_cancel_left₀ _ (pow_ne_zero k hx)]

/-- If `f : 𝕜 → 𝕜` is analytic at `0` with nonzero Taylor series at `0` of order `k` and leading
coefficient `c`, then `f x - c * x ^ k = o(x ^ k)` as `x → 0`. -/
theorem isLittleO_sub_coeff_order_mul_pow_of_taylorSeries_ne_zero {f : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) (h0 : TauCeti.taylorSeries f 0 ≠ 0) :
    (fun x : 𝕜 ↦ f x -
      PowerSeries.coeff (TauCeti.taylorSeries f 0).order.toNat (TauCeti.taylorSeries f 0) *
        x ^ (TauCeti.taylorSeries f 0).order.toNat) =o[𝓝 0]
      (fun x : 𝕜 ↦ x ^ (TauCeti.taylorSeries f 0).order.toNat) := by
  let k := (TauCeti.taylorSeries f 0).order.toNat
  let c := PowerSeries.coeff k (TauCeti.taylorSeries f 0)
  let gk := (swap dslope 0)^[k] f
  have hdiff : (fun x : 𝕜 ↦ gk x - c) =o[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
    rw [isLittleO_one_iff]
    have hcont : Filter.Tendsto gk (𝓝 0) (𝓝 c) := by
      simpa only [c, TauCeti.coeff_taylorSeries] using (hf.iterate_dslope k).continuousAt.tendsto
    simpa only [sub_self] using hcont.sub (tendsto_const_nhds (x := c))
  have hmul := hdiff.mul_isBigO (isBigO_refl (fun x : 𝕜 ↦ x ^ k) (𝓝 0))
  refine (hmul.congr_left fun x ↦ ?_).congr_right fun x ↦ one_mul (x ^ k)
  change (gk x - c) * x ^ k = f x - c * x ^ k
  rw [eq_pow_order_mul_iterate_dslope h0 x]
  ring

/-- **Quotient limit for analytic germs of equal Taylor order.** If `f, g : 𝕜 → 𝕜` are analytic at
`0` with nonzero Taylor series of the same order at `0`, then `f x / g x` tends along `𝓝[≠] 0` to
the ratio of their leading Taylor coefficients. -/
theorem tendsto_div_of_taylorSeries_order_eq {f g : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0)
    (hf0 : TauCeti.taylorSeries f 0 ≠ 0) (hg0 : TauCeti.taylorSeries g 0 ≠ 0)
    (hord : (TauCeti.taylorSeries f 0).order = (TauCeti.taylorSeries g 0).order) :
    Filter.Tendsto (fun x : 𝕜 ↦ f x / g x) (𝓝[≠] 0)
      (𝓝 (PowerSeries.coeff (TauCeti.taylorSeries f 0).order.toNat (TauCeti.taylorSeries f 0) /
        PowerSeries.coeff (TauCeti.taylorSeries g 0).order.toNat (TauCeti.taylorSeries g 0))) := by
  have hord_nat :
      (TauCeti.taylorSeries f 0).order.toNat = (TauCeti.taylorSeries g 0).order.toNat :=
    congrArg ENat.toNat hord
  have htf := tendsto_div_pow_order_taylorSeries hf hf0
  have htg := tendsto_div_pow_order_taylorSeries hg hg0
  rw [← hord_nat] at htg
  have hcg : PowerSeries.coeff (TauCeti.taylorSeries f 0).order.toNat
      (TauCeti.taylorSeries g 0) ≠ 0 := by
    rw [hord_nat]
    exact PowerSeries.coeff_order hg0
  have hquot := htf.div htg hcg
  rw [hord_nat] at hquot ⊢
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_div_div_cancel_right₀ (a := f x) (b := g x)
    (pow_ne_zero (TauCeti.taylorSeries g 0).order.toNat hx)

end Field

/-! ### 2. Real Trigonometric and Inverse-Trigonometric Analyticity -/

/-- The real tangent function is real-analytic at every `x : ℝ` with `cos x ≠ 0`. -/
theorem analyticAt_tan_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    AnalyticAt ℝ Real.tan x := by
  have hdiv : AnalyticAt ℝ (fun y ↦ Real.sin y / Real.cos y) x :=
    Real.analyticAt_sin.div Real.analyticAt_cos hx
  exact hdiv.congr (Filter.Eventually.of_forall fun y ↦ (Real.tan_eq_sin_div_cos y).symm)

/-- The real tangent function is real-analytic at `0`. -/
theorem analyticAt_tan_zero : AnalyticAt ℝ Real.tan 0 :=
  analyticAt_tan_of_cos_ne_zero (by simp)

/-- The real inverse sine function `arcsin` is real-analytic at `0`. -/
theorem analyticAt_arcsin_zero : AnalyticAt ℝ Real.arcsin 0 := by
  have hf : AnalyticAt ℝ Real.sin 0 := Real.analyticAt_sin
  have hf' : deriv Real.sin 0 ≠ 0 := by simp
  let r := hf.hasStrictDerivAt.localInverse Real.sin (deriv Real.sin 0) 0 hf'
  have hr_an : AnalyticAt ℝ r 0 := by
    have h := hf.analyticAt_localInverse hf'
    rwa [Real.sin_zero] at h
  have hr0 : r 0 = 0 := by
    have h := (HasStrictDerivAt.eventually_left_inverse hf.hasStrictDerivAt hf').self_of_nhds
    rwa [Real.sin_zero] at h
  have hr_right : ∀ᶠ y in 𝓝 0, Real.sin (r y) = y := by
    have h := HasStrictDerivAt.eventually_right_inverse hf.hasStrictDerivAt hf'
    rwa [Real.sin_zero] at h
  have hr_mem : ∀ᶠ y in 𝓝 0, r y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    hr_an.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simp [hr0, Real.pi_pos]))
  refine hr_an.congr ?_
  filter_upwards [hr_right, hr_mem] with y hy hmem
  exact (Real.arcsin_sin hmem.1.le hmem.2.le).symm.trans (congrArg Real.arcsin hy)

/-- The real inverse tangent function `arctan` is real-analytic at `0`. -/
theorem analyticAt_arctan_zero : AnalyticAt ℝ Real.arctan 0 := by
  have hf : AnalyticAt ℝ Real.tan 0 := analyticAt_tan_zero
  have hf' : deriv Real.tan 0 ≠ 0 := by simp [Real.deriv_tan]
  let r := hf.hasStrictDerivAt.localInverse Real.tan (deriv Real.tan 0) 0 hf'
  have hr_an : AnalyticAt ℝ r 0 := by
    have h := hf.analyticAt_localInverse hf'
    rwa [Real.tan_zero] at h
  have hr0 : r 0 = 0 := by
    have h := (HasStrictDerivAt.eventually_left_inverse hf.hasStrictDerivAt hf').self_of_nhds
    rwa [Real.tan_zero] at h
  have hr_right : ∀ᶠ y in 𝓝 0, Real.tan (r y) = y := by
    have h := HasStrictDerivAt.eventually_right_inverse hf.hasStrictDerivAt hf'
    rwa [Real.tan_zero] at h
  have hr_mem : ∀ᶠ y in 𝓝 0, r y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    hr_an.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simp [hr0, Real.pi_pos]))
  refine hr_an.congr ?_
  filter_upwards [hr_right, hr_mem] with y hy hmem
  exact (Real.arctan_tan hmem.1 hmem.2).symm.trans (congrArg Real.arctan hy)

/-- The composition `x ↦ sin (tan x)` is real-analytic at `0`. -/
theorem analyticAt_sin_comp_tan_zero : AnalyticAt ℝ (fun x ↦ Real.sin (Real.tan x)) 0 :=
  Real.analyticAt_sin.comp analyticAt_tan_zero

/-- The composition `x ↦ tan (sin x)` is real-analytic at `0`. -/
theorem analyticAt_tan_comp_sin_zero : AnalyticAt ℝ (fun x ↦ Real.tan (Real.sin x)) 0 :=
  analyticAt_tan_zero.comp_of_eq Real.analyticAt_sin Real.sin_zero

/-- The composition `x ↦ arctan (arcsin x)` is real-analytic at `0`. -/
theorem analyticAt_arctan_comp_arcsin_zero :
    AnalyticAt ℝ (fun x ↦ Real.arctan (Real.arcsin x)) 0 :=
  analyticAt_arctan_zero.comp_of_eq analyticAt_arcsin_zero Real.arcsin_zero

/-- The composition `x ↦ arcsin (arctan x)` is real-analytic at `0`. -/
theorem analyticAt_arcsin_comp_arctan_zero :
    AnalyticAt ℝ (fun x ↦ Real.arcsin (Real.arctan x)) 0 :=
  analyticAt_arcsin_zero.comp_of_eq analyticAt_arctan_zero Real.arctan_zero

/-- The composition `x ↦ sin (tan x)` is real-analytic on `(-π / 2, π / 2)`. -/
theorem analyticOnNhd_sin_comp_tan_Ioo :
    AnalyticOnNhd ℝ (fun x ↦ Real.sin (Real.tan x)) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  intro x hx
  have hx' : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hx.1], hx.2⟩
  exact Real.analyticAt_sin.comp (analyticAt_tan_of_cos_ne_zero (Real.cos_pos_of_mem_Ioo hx').ne')

private lemma analyticAt_tan_comp_sin (x : ℝ) :
    AnalyticAt ℝ (fun y ↦ Real.tan (Real.sin y)) x := by
  have hmem : Real.sin x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_gt_three, Real.neg_one_le_sin x],
      by linarith [Real.pi_gt_three, Real.sin_le_one x]⟩
  exact (analyticAt_tan_of_cos_ne_zero (Real.cos_pos_of_mem_Ioo hmem).ne').comp Real.analyticAt_sin

/-- The composition `x ↦ tan (sin x)` is real-analytic on `(-π / 2, π / 2)`. -/
theorem analyticOnNhd_tan_comp_sin_Ioo :
    AnalyticOnNhd ℝ (fun x ↦ Real.tan (Real.sin x)) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
  fun x _ ↦ analyticAt_tan_comp_sin x

/-! ### 3. Klazar's $\pi/2$ Distinctness Argument -/

/-- As `x → π / 2`, `tan (sin x)` converges to `tan 1`. -/
theorem tendsto_tan_comp_sin_pi_div_two :
    Filter.Tendsto (fun x ↦ Real.tan (Real.sin x)) (𝓝 (Real.pi / 2)) (𝓝 (Real.tan 1)) := by
  simpa only [Real.sin_pi_div_two] using
    (analyticAt_tan_comp_sin (Real.pi / 2)).continuousAt.tendsto

/-- Along the punctured neighborhood `𝓝[≠] (π / 2)`, `tan (sin x)` converges to `tan 1`. -/
theorem tendsto_tan_comp_sin_nhdsNE_pi_div_two :
    Filter.Tendsto (fun x ↦ Real.tan (Real.sin x)) (𝓝[≠] (Real.pi / 2)) (𝓝 (Real.tan 1)) :=
  tendsto_tan_comp_sin_pi_div_two.mono_left nhdsWithin_le_nhds

/-- As `x → (π / 2)⁻`, `sin (tan x)` oscillates between `0` and `1` and hence has no limit. -/
theorem not_exists_tendsto_sin_comp_tan_nhdsLT_pi_div_two :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun x ↦ Real.sin (Real.tan x)) (𝓝[<] (Real.pi / 2)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hu : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hv : Filter.Tendsto (fun n : ℕ ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_const_nhds.add_atTop hu
  have h0 : Filter.Tendsto
      (fun n : ℕ ↦ Real.sin (Real.tan (Real.arctan ((n : ℝ) * (2 * Real.pi))))) atTop (𝓝 L) :=
    hL.comp (Real.tendsto_arctan_atTop.comp hu)
  have h1 : Filter.Tendsto
      (fun n : ℕ ↦ Real.sin (Real.tan (Real.arctan (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)))))
      atTop (𝓝 L) :=
    hL.comp (Real.tendsto_arctan_atTop.comp hv)
  have h0' : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) := by
    refine h0.congr fun n ↦ ?_
    rw [Real.tan_arctan, show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi]
  have h1' : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) := by
    refine h1.congr fun n ↦ ?_
    rw [Real.tan_arctan, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hL0 : L = 0 := tendsto_nhds_unique h0' tendsto_const_nhds
  have hL1 : L = 1 := tendsto_nhds_unique h1' tendsto_const_nhds
  exact zero_ne_one (hL0.symm.trans hL1)

/-- Along the punctured neighborhood `𝓝[≠] (π / 2)`, `sin (tan x)` has no finite limit. -/
theorem not_exists_tendsto_sin_comp_tan_nhdsNE_pi_div_two :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun x ↦ Real.sin (Real.tan x)) (𝓝[≠] (Real.pi / 2)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_exists_tendsto_sin_comp_tan_nhdsLT_pi_div_two
    ⟨L, hL.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)⟩

/-- **Klazar's distinctness argument (`limiLagr.tex`, lines 165--168).** The formal Taylor series
of `sin ∘ tan` and `tan ∘ sin` at `0` are distinct: equality of their Taylor series at `0` would
force equality of the two analytic functions on `(-π / 2, π / 2)` by the identity principle,
contradicting their distinct boundary behavior as `x → (π / 2)⁻`. -/
theorem taylorSeries_sin_comp_tan_ne_taylorSeries_tan_comp_sin :
    TauCeti.taylorSeries (fun x : ℝ ↦ Real.sin (Real.tan x)) 0 ≠
      TauCeti.taylorSeries (fun x : ℝ ↦ Real.tan (Real.sin x)) 0 := by
  intro heq
  have hev : (fun x ↦ Real.sin (Real.tan x)) =ᶠ[𝓝 0] (fun x ↦ Real.tan (Real.sin x)) :=
    (analyticAt_sin_comp_tan_zero.taylorSeries_eq_taylorSeries_iff
      analyticAt_tan_comp_sin_zero).mp heq
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heqOn := analyticOnNhd_sin_comp_tan_Ioo.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_tan_comp_sin_Ioo isPreconnected_Ioo h0_mem hev
  have hIoo_mem : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
    Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
  have htend : Filter.Tendsto (fun x ↦ Real.sin (Real.tan x))
      (𝓝[<] (Real.pi / 2)) (𝓝 (Real.tan 1)) := by
    refine (tendsto_tan_comp_sin_pi_div_two.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hIoo_mem] with x hx using (heqOn hx).symm
  exact not_exists_tendsto_sin_comp_tan_nhdsLT_pi_div_two ⟨Real.tan 1, htend⟩

/-! ### 4. Degree-7 Taylor Expansion of $\sin(\tan x) - \tan(\sin x)$ -/

private lemma derivative_taylorSeries_sin :
    PowerSeries.derivative (TauCeti.taylorSeries Real.sin 0) =
      TauCeti.taylorSeries Real.cos 0 := by
  rw [Real.analyticAt_sin.derivative_taylorSeries, Real.deriv_sin]

private lemma derivative_taylorSeries_cos :
    PowerSeries.derivative (TauCeti.taylorSeries Real.cos 0) =
      -TauCeti.taylorSeries Real.sin 0 := by
  rw [Real.analyticAt_cos.derivative_taylorSeries, Real.deriv_cos']
  exact TauCeti.taylorSeries_neg Real.sin 0

private lemma taylorSeries_tan_mul_cos :
    TauCeti.taylorSeries Real.tan 0 * TauCeti.taylorSeries Real.cos 0 =
      TauCeti.taylorSeries Real.sin 0 := by
  rw [← TauCeti.taylorSeries_mul analyticAt_tan_zero Real.analyticAt_cos]
  refine TauCeti.taylorSeries_congr ?_
  have hc0 : Real.cos 0 ≠ 0 := by simp
  filter_upwards [Real.analyticAt_cos.continuousAt.eventually_ne hc0] with x hx
  simp only [Pi.mul_apply, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hx]

private lemma coeff_succ_of_derivative {F G : PowerSeries ℝ} (h : PowerSeries.derivative F = G)
    (n : ℕ) :
    PowerSeries.coeff (n + 1) F = PowerSeries.coeff n G / (n + 1 : ℝ) := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_derivative] at hc
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hn hc

private lemma coeff_sin_zero : PowerSeries.coeff 0 (TauCeti.taylorSeries Real.sin 0) = 0 := by
  rw [TauCeti.coeff_taylorSeries]; exact Real.sin_zero

private lemma coeff_even_sin_and_odd_cos (k : ℕ) :
    PowerSeries.coeff (2 * k) (TauCeti.taylorSeries Real.sin 0) = 0 ∧
      PowerSeries.coeff (2 * k + 1) (TauCeti.taylorSeries Real.cos 0) = 0 := by
  induction k with
  | zero =>
    refine ⟨coeff_sin_zero, ?_⟩
    rw [coeff_succ_of_derivative derivative_taylorSeries_cos 0, map_neg, coeff_sin_zero,
      neg_zero, zero_div]
  | succ k ih =>
    have hs : PowerSeries.coeff (2 * (k + 1)) (TauCeti.taylorSeries Real.sin 0) = 0 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        coeff_succ_of_derivative derivative_taylorSeries_sin, ih.2, zero_div]
    have hc : PowerSeries.coeff (2 * (k + 1) + 1) (TauCeti.taylorSeries Real.cos 0) = 0 := by
      rw [coeff_succ_of_derivative derivative_taylorSeries_cos, map_neg, hs, neg_zero, zero_div]
    exact ⟨hs, hc⟩

private lemma coeff_cos_zero : PowerSeries.coeff 0 (TauCeti.taylorSeries Real.cos 0) = 1 := by
  rw [TauCeti.coeff_taylorSeries]; exact Real.cos_zero

private lemma coeff_sin_one : PowerSeries.coeff 1 (TauCeti.taylorSeries Real.sin 0) = 1 := by
  rw [coeff_succ_of_derivative derivative_taylorSeries_sin 0, coeff_cos_zero]; norm_num

private lemma coeff_cos_two :
    PowerSeries.coeff 2 (TauCeti.taylorSeries Real.cos 0) = -1 / 2 := by
  rw [coeff_succ_of_derivative derivative_taylorSeries_cos 1, map_neg, coeff_sin_one]; norm_num

private lemma coeff_sin_three :
    PowerSeries.coeff 3 (TauCeti.taylorSeries Real.sin 0) = -1 / 6 := by
  rw [coeff_succ_of_derivative derivative_taylorSeries_sin 2, coeff_cos_two]; norm_num

private lemma coeff_cos_four :
    PowerSeries.coeff 4 (TauCeti.taylorSeries Real.cos 0) = 1 / 24 := by
  rw [coeff_succ_of_derivative derivative_taylorSeries_cos 3, map_neg, coeff_sin_three]; norm_num

private lemma coeff_sin_five :
    PowerSeries.coeff 5 (TauCeti.taylorSeries Real.sin 0) = 1 / 120 := by
  rw [coeff_succ_of_derivative derivative_taylorSeries_sin 4, coeff_cos_four]; norm_num

private lemma coeff_cos_six :
    PowerSeries.coeff 6 (TauCeti.taylorSeries Real.cos 0) = -1 / 720 := by
  rw [coeff_succ_of_derivative derivative_taylorSeries_cos 5, map_neg, coeff_sin_five]; norm_num

private lemma coeff_sin_seven :
    PowerSeries.coeff 7 (TauCeti.taylorSeries Real.sin 0) = -1 / 5040 := by
  rw [coeff_succ_of_derivative derivative_taylorSeries_sin 6, coeff_cos_six]; norm_num

private lemma coeff_mul_range (P Q : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (P * Q) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i P * PowerSeries.coeff (n - i) Q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma coeff_even_tan (k : ℕ) :
    PowerSeries.coeff (2 * k) (TauCeti.taylorSeries Real.tan 0) = 0 := by
  refine Nat.strong_induction_on k fun k ih ↦ ?_
  have hmul := congrArg (PowerSeries.coeff (2 * k)) taylorSeries_tan_mul_cos
  rw [coeff_mul_range, (coeff_even_sin_and_odd_cos k).1] at hmul
  have hsplit : ∑ i ∈ Finset.range (2 * k + 1),
      PowerSeries.coeff i (TauCeti.taylorSeries Real.tan 0) *
        PowerSeries.coeff (2 * k - i) (TauCeti.taylorSeries Real.cos 0) =
      PowerSeries.coeff (2 * k) (TauCeti.taylorSeries Real.tan 0) *
        PowerSeries.coeff 0 (TauCeti.taylorSeries Real.cos 0) := by
    refine Finset.sum_eq_single (2 * k) (fun i hi hne ↦ ?_) (fun h ↦ absurd
      (Finset.mem_range.mpr (Nat.lt_succ_self (2 * k))) h) |>.trans (by simp)
    have hle : i < 2 * k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [ih m (by omega), zero_mul]
    · rw [show 2 * k - (2 * m + 1) = 2 * (k - m - 1) + 1 by omega,
        (coeff_even_sin_and_odd_cos _).2, mul_zero]
  rw [hsplit, coeff_cos_zero, mul_one] at hmul
  exact hmul

private lemma coeff_tan_rel (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i (TauCeti.taylorSeries Real.tan 0) *
        PowerSeries.coeff (n - i) (TauCeti.taylorSeries Real.cos 0) =
      PowerSeries.coeff n (TauCeti.taylorSeries Real.sin 0) := by
  rw [← coeff_mul_range, taylorSeries_tan_mul_cos]

private lemma coeff_tan_one : PowerSeries.coeff 1 (TauCeti.taylorSeries Real.tan 0) = 1 := by
  have h := coeff_tan_rel 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    coeff_even_tan 0, (coeff_even_sin_and_odd_cos 0).2, coeff_cos_zero, coeff_sin_one] at h
  linarith

private lemma coeff_tan_three :
    PowerSeries.coeff 3 (TauCeti.taylorSeries Real.tan 0) = 1 / 3 := by
  have h := coeff_tan_rel 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    coeff_even_tan 0, coeff_even_tan (1 : ℕ), (coeff_even_sin_and_odd_cos 0).2,
    (coeff_even_sin_and_odd_cos 1).2, coeff_tan_one, coeff_cos_zero, coeff_cos_two,
    coeff_sin_three] at h
  linarith

private lemma coeff_tan_five :
    PowerSeries.coeff 5 (TauCeti.taylorSeries Real.tan 0) = 2 / 15 := by
  have h := coeff_tan_rel 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    coeff_even_tan 0, coeff_even_tan 1, coeff_even_tan 2, (coeff_even_sin_and_odd_cos 0).2,
    (coeff_even_sin_and_odd_cos 1).2, (coeff_even_sin_and_odd_cos 2).2, coeff_tan_one,
    coeff_tan_three, coeff_cos_zero, coeff_cos_two, coeff_cos_four, coeff_sin_five] at h
  linarith

private lemma coeff_tan_seven :
    PowerSeries.coeff 7 (TauCeti.taylorSeries Real.tan 0) = 17 / 315 := by
  have h := coeff_tan_rel 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    coeff_even_tan 0, coeff_even_tan 1, coeff_even_tan 2, coeff_even_tan 3,
    (coeff_even_sin_and_odd_cos 0).2, (coeff_even_sin_and_odd_cos 1).2,
    (coeff_even_sin_and_odd_cos 2).2, (coeff_even_sin_and_odd_cos 3).2, coeff_tan_one,
    coeff_tan_three, coeff_tan_five, coeff_cos_zero, coeff_cos_two, coeff_cos_four,
    coeff_cos_six, coeff_sin_seven] at h
  linarith

private lemma coeff_pow_parity_of_even_zero {B : PowerSeries ℝ}
    (hB : ∀ k, PowerSeries.coeff (2 * k) B = 0) :
    ∀ d k : ℕ,
      (Even d → PowerSeries.coeff (2 * k + 1) (B ^ d) = 0) ∧
      (Odd d → PowerSeries.coeff (2 * k) (B ^ d) = 0) := by
  intro d
  induction d with
  | zero =>
    intro k
    refine ⟨fun _ ↦ by simp, fun h ↦ absurd h (by decide)⟩
  | succ d ih =>
    intro k
    refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
    · have hod : Odd d := by rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      rw [pow_succ, coeff_mul_range]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : i ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · rw [(ih m).2 hod, zero_mul]
      · rw [show 2 * k + 1 - (2 * m + 1) = 2 * (k - m) by omega, hB, mul_zero]
    · have hed : Even d := by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩
      rw [pow_succ, coeff_mul_range]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · rw [show 2 * k - 2 * m = 2 * (k - m) by omega, hB, mul_zero]
      · rw [(ih m).1 hed, zero_mul]

private lemma coeff_even_subst_of_even_zero {A B : PowerSeries ℝ}
    (hA : ∀ k, PowerSeries.coeff (2 * k) A = 0)
    (hB : ∀ k, PowerSeries.coeff (2 * k) B = 0) (k : ℕ) :
    PowerSeries.coeff (2 * k) (A.subst B) = 0 := by
  have hB0 : PowerSeries.constantCoeff B = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa using hB 0
  rw [PowerSeries.coeff_subst_eq_sum_range A hB0 (2 * k)]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · rw [hA m, zero_smul]
  · rw [(coeff_pow_parity_of_even_zero hB (2 * m + 1) k).2 ⟨m, rfl⟩, smul_zero]

private lemma odd_subst_jets {A B : PowerSeries ℝ}
    (hA : ∀ k, PowerSeries.coeff (2 * k) A = 0) (hA1 : PowerSeries.coeff 1 A = 1)
    (hB : ∀ k, PowerSeries.coeff (2 * k) B = 0) (hB1 : PowerSeries.coeff 1 B = 1) :
    PowerSeries.coeff 1 (A.subst B) = 1 ∧
      PowerSeries.coeff 3 (A.subst B) = PowerSeries.coeff 3 B + PowerSeries.coeff 3 A ∧
      PowerSeries.coeff 5 (A.subst B) =
        PowerSeries.coeff 5 B + 3 * PowerSeries.coeff 3 A * PowerSeries.coeff 3 B +
          PowerSeries.coeff 5 A ∧
      PowerSeries.coeff 7 (A.subst B) =
        PowerSeries.coeff 7 B +
          PowerSeries.coeff 3 A * (3 * PowerSeries.coeff 5 B + 3 * PowerSeries.coeff 3 B ^ 2) +
          5 * PowerSeries.coeff 5 A * PowerSeries.coeff 3 B + PowerSeries.coeff 7 A := by
  have hB0 : PowerSeries.constantCoeff B = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simpa using hB 0
  have hb0 : PowerSeries.coeff 0 B = 0 := hB 0
  have hb2 : PowerSeries.coeff 2 B = 0 := hB 1
  have hb4 : PowerSeries.coeff 4 B = 0 := hB 2
  have hb6 : PowerSeries.coeff 6 B = 0 := hB 3
  have ha0 : PowerSeries.coeff 0 A = 0 := hA 0
  have ha2 : PowerSeries.coeff 2 A = 0 := hA 1
  have ha4 : PowerSeries.coeff 4 A = 0 := hA 2
  have ha6 : PowerSeries.coeff 6 A = 0 := hA 3
  have hB2_0 : PowerSeries.coeff 0 (B ^ 2) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hB0, zero_pow two_ne_zero]
  have hB2_1 : PowerSeries.coeff 1 (B ^ 2) = 0 :=
    (coeff_pow_parity_of_even_zero hB 2 0).1 ⟨1, rfl⟩
  have hB2_3 : PowerSeries.coeff 3 (B ^ 2) = 0 :=
    (coeff_pow_parity_of_even_zero hB 2 1).1 ⟨1, rfl⟩
  have hB2_5 : PowerSeries.coeff 5 (B ^ 2) = 0 :=
    (coeff_pow_parity_of_even_zero hB 2 2).1 ⟨1, rfl⟩
  have hB2_2 : PowerSeries.coeff 2 (B ^ 2) = 1 := by
    simp only [sq, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hb0, hB1, hb2]; ring
  have hB2_4 : PowerSeries.coeff 4 (B ^ 2) = 2 * PowerSeries.coeff 3 B := by
    simp only [sq, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hb0, hB1, hb2, hb4]; ring
  have hB2_6 : PowerSeries.coeff 6 (B ^ 2) =
      2 * PowerSeries.coeff 5 B + PowerSeries.coeff 3 B ^ 2 := by
    simp only [sq, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hb0, hB1, hb2, hb4, hb6]; ring
  have hB3_0 : PowerSeries.coeff 0 (B ^ 3) = 0 :=
    (coeff_pow_parity_of_even_zero hB 3 0).2 ⟨1, rfl⟩
  have hB3_1 : PowerSeries.coeff 1 (B ^ 3) = 0 := by
    rw [show B ^ 3 = B ^ 2 * B by ring, coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hB2_0, hB2_1, hb0]; ring
  have hB3_2 : PowerSeries.coeff 2 (B ^ 3) = 0 :=
    (coeff_pow_parity_of_even_zero hB 3 1).2 ⟨1, rfl⟩
  have hB3_4 : PowerSeries.coeff 4 (B ^ 3) = 0 :=
    (coeff_pow_parity_of_even_zero hB 3 2).2 ⟨1, rfl⟩
  have hB3_6 : PowerSeries.coeff 6 (B ^ 3) = 0 :=
    (coeff_pow_parity_of_even_zero hB 3 3).2 ⟨1, rfl⟩
  have hB3_3 : PowerSeries.coeff 3 (B ^ 3) = 1 := by
    rw [show B ^ 3 = B ^ 2 * B by ring, coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hB2_0, hB2_1, hB2_2, hB2_3, hb0, hB1, hb2]; ring
  have hB3_5 : PowerSeries.coeff 5 (B ^ 3) = 3 * PowerSeries.coeff 3 B := by
    rw [show B ^ 3 = B ^ 2 * B by ring, coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hB2_0, hB2_1, hB2_2, hB2_3, hB2_4, hB2_5, hb0, hB1, hb2, hb4]; ring
  have hB3_7 : PowerSeries.coeff 7 (B ^ 3) =
      3 * PowerSeries.coeff 5 B + 3 * PowerSeries.coeff 3 B ^ 2 := by
    rw [show B ^ 3 = B ^ 2 * B by ring, coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hB2_0, hB2_1, hB2_2, hB2_3, hB2_4, hB2_5, hB2_6,
      (coeff_pow_parity_of_even_zero hB 2 3).1 ⟨1, rfl⟩, hb0, hB1, hb2, hb4, hb6]; ring
  have hB5_3 : PowerSeries.coeff 3 (B ^ 5) = 0 := by
    refine PowerSeries.coeff_of_lt_order 3 (lt_of_lt_of_le (by decide : (3 : ℕ∞) < 5)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero 5 hB0))
  have hB5_5 : PowerSeries.coeff 5 (B ^ 5) = 1 := by
    rw [show B ^ 5 = B ^ 3 * B ^ 2 by ring, coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hB3_0, hB3_1, hB3_2, hB3_3, hB3_4, hB3_5, hB2_0, hB2_1, hB2_2, hB2_3, hB2_4, hB2_5]; ring
  have hB5_7 : PowerSeries.coeff 7 (B ^ 5) = 5 * PowerSeries.coeff 3 B := by
    rw [show B ^ 5 = B ^ 3 * B ^ 2 by ring, coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hB3_0, hB3_1, hB3_2, hB3_3, hB3_4, hB3_5, hB3_6, hB3_7,
      hB2_0, hB2_1, hB2_2, hB2_3, hB2_4, hB2_5, hB2_6,
      (coeff_pow_parity_of_even_zero hB 2 3).1 ⟨1, rfl⟩]; ring
  have hB7_7 : PowerSeries.coeff 7 (B ^ 7) = 1 := by
    rw [show B ^ 7 = B ^ 5 * B ^ 2 by ring, coeff_mul_range]
    have hB5_0 : PowerSeries.coeff 0 (B ^ 5) = 0 :=
      (coeff_pow_parity_of_even_zero hB 5 0).2 ⟨2, rfl⟩
    have hB5_1 : PowerSeries.coeff 1 (B ^ 5) = 0 :=
      PowerSeries.coeff_of_lt_order 1 (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 5)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero 5 hB0))
    have hB5_2 : PowerSeries.coeff 2 (B ^ 5) = 0 :=
      (coeff_pow_parity_of_even_zero hB 5 1).2 ⟨2, rfl⟩
    have hB5_4 : PowerSeries.coeff 4 (B ^ 5) = 0 :=
      (coeff_pow_parity_of_even_zero hB 5 2).2 ⟨2, rfl⟩
    have hB5_6 : PowerSeries.coeff 6 (B ^ 5) = 0 :=
      (coeff_pow_parity_of_even_zero hB 5 3).2 ⟨2, rfl⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hB5_0, hB5_1, hB5_2, hB5_3, hB5_4, hB5_5, hB5_6, hB5_7,
      hB2_0, hB2_1, hB2_2, hB2_3, hB2_4, hB2_5, hB2_6,
      (coeff_pow_parity_of_even_zero hB 2 3).1 ⟨1, rfl⟩]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_subst_eq_sum_range A hB0 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      ha0, hA1, pow_one, hB1]; ring
  · rw [PowerSeries.coeff_subst_eq_sum_range A hB0 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      ha0, hA1, ha2, pow_one, hB3_3]; ring
  · rw [PowerSeries.coeff_subst_eq_sum_range A hB0 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      ha0, hA1, ha2, ha4, pow_one, hB3_5, hB5_5]; ring
  · rw [PowerSeries.coeff_subst_eq_sum_range A hB0 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      ha0, hA1, ha2, ha4, ha6, pow_one, hB3_7, hB5_7, hB7_7]; ring

private lemma taylorSeries_sin_tan_sub_tan_sin_eq :
    TauCeti.taylorSeries (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0 =
      (TauCeti.taylorSeries Real.sin 0).subst (TauCeti.taylorSeries Real.tan 0) -
        (TauCeti.taylorSeries Real.tan 0).subst (TauCeti.taylorSeries Real.sin 0) := by
  change TauCeti.taylorSeries ((fun x ↦ Real.sin (Real.tan x)) -
    (fun x ↦ Real.tan (Real.sin x))) 0 = _
  rw [TauCeti.taylorSeries_sub analyticAt_sin_comp_tan_zero analyticAt_tan_comp_sin_zero]
  change TauCeti.taylorSeries (Real.sin ∘ Real.tan) 0 -
    TauCeti.taylorSeries (Real.tan ∘ Real.sin) 0 = _
  rw [taylorSeries_comp_zero Real.analyticAt_sin analyticAt_tan_zero Real.tan_zero,
    taylorSeries_comp_zero analyticAt_tan_zero Real.analyticAt_sin Real.sin_zero]

/-- **Degree-$7$ Taylor coefficient of $\sin(\tan x) - \tan(\sin x)$ (`limiLagr.tex`, lines
63--67).** The coefficient of $X^7$ in the formal Taylor series of
$x \mapsto \sin(\tan x) - \tan(\sin x)$ at $0$ equals $-1 / 30$. -/
theorem coeff_seven_taylorSeries_sin_tan_sub_tan_sin :
    PowerSeries.coeff 7
      (TauCeti.taylorSeries (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0) =
      -1 / 30 := by
  have hST := (odd_subst_jets (fun k ↦ (coeff_even_sin_and_odd_cos k).1) coeff_sin_one
    coeff_even_tan coeff_tan_one).2.2.2
  have hTS := (odd_subst_jets coeff_even_tan coeff_tan_one
    (fun k ↦ (coeff_even_sin_and_odd_cos k).1) coeff_sin_one).2.2.2
  rw [taylorSeries_sin_tan_sub_tan_sin_eq, map_sub, hST, hTS,
    coeff_sin_three, coeff_sin_five, coeff_sin_seven,
    coeff_tan_three, coeff_tan_five, coeff_tan_seven]
  norm_num

/-- **Order of vanishing of $\sin(\tan x) - \tan(\sin x)$ (`limiLagr.tex`, lines 63--67).** The
formal Taylor series of $x \mapsto \sin(\tan x) - \tan(\sin x)$ at $0$ has order $7$. -/
theorem order_taylorSeries_sin_tan_sub_tan_sin :
    (TauCeti.taylorSeries
      (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0).order = 7 := by
  rw [show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [coeff_seven_taylorSeries_sin_tan_sub_tan_sin]; norm_num
  · rw [taylorSeries_sin_tan_sub_tan_sin_eq, map_sub]
    have hST := odd_subst_jets (fun k ↦ (coeff_even_sin_and_odd_cos k).1) coeff_sin_one
      coeff_even_tan coeff_tan_one
    have hTS := odd_subst_jets coeff_even_tan coeff_tan_one
      (fun k ↦ (coeff_even_sin_and_odd_cos k).1) coeff_sin_one
    have heven (k : ℕ) :
        PowerSeries.coeff (2 * k)
          ((TauCeti.taylorSeries Real.sin 0).subst (TauCeti.taylorSeries Real.tan 0)) -
        PowerSeries.coeff (2 * k)
          ((TauCeti.taylorSeries Real.tan 0).subst (TauCeti.taylorSeries Real.sin 0)) = 0 := by
      rw [coeff_even_subst_of_even_zero (fun m ↦ (coeff_even_sin_and_odd_cos m).1)
        coeff_even_tan k,
        coeff_even_subst_of_even_zero coeff_even_tan
          (fun m ↦ (coeff_even_sin_and_odd_cos m).1) k, sub_self]
    interval_cases i
    · simpa using heven 0
    · rw [hST.1, hTS.1, sub_self]
    · simpa using heven 1
    · rw [hST.2.1, hTS.2.1]; ring
    · simpa using heven 2
    · rw [hST.2.2.1, hTS.2.2.1]; ring
    · simpa using heven 3

end Papers.arxiv_2507_22743

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan and Madan Mohan Soren,
   "Weighted approximation By Max-product Kantrovich type Exponential Sampling Series",
   arXiv:2504.19668 (2025-04-28), https://arxiv.org/abs/2504.19668.
   Original paper copyright (c) 2025 Satyaranjan Pradhan and Madan Mohan Soren, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Papers.arxiv_2504_19668.Convergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Normalized Sinc, Section 4 Test Signals, and Mellin B-Spline Kernels

This module formalizes the normalized sinc kernel, the Section 4 test signals, and the centered
cardinal and Mellin B-spline kernels from Section 4 (Subsection 4.1) of
Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted approximation By Max-product Kantrovich type
Exponential Sampling Series"* (`arXiv:2504.19668v1`), together with direct instantiations of
Theorems 3.1, 3.2, and 3.3 on the Mellin B-spline family:

1. **Normalized sinc**: $\mathrm{sinc}(x) = \sin(\pi x) / (\pi x)$ (`normalizedSinc`), uniform
   interpolated decay bounds (`abs_normalizedSinc_mul_rpow_le`), and strict positivity on `(-1, 1)`.
2. **Section 4 test signals**: $h_1(z) = e^{-z}\cos(2\pi z)$ (`testFuncOne`),
   $h_2(z) = \log(1 + z)$ (`testFuncTwo`), and $h_3(z) = \sin(z)/(1 + z^2)$ (`testFuncThree`),
   their membership in `𝓑^w(ℝ₊)`, `𝓥^w(ℝ₊)`, and `𝓥^w_+(ℝ₊)`, and nonnegatively shifted variants
   `testFuncOneShift` and `testFuncThreeShift` in `𝓥^w_+(ℝ₊)`.
3. **Centered cardinal and Mellin B-splines (Subsection 4.1)**: `cardinalBSpline`,
   `cardinalBSpline_succ_eq_integral`, `mellinBSpline`, arbitrary-order discrete moments
   (`hasFiniteDiscreteMoment_mellinBSpline`), strict positivity on $[1, e]$ for $n \ge 3$
   (`kernelIccInf_mellinBSpline_pos`, sharp at $n = 2$), closed-form evaluation and exact infimum
   $1 / 8$ at $n = 3$ (`mellinBSpline_three_eq`, `kernelIccInf_mellinBSpline_three`), discrete
   algebraic sum-moments at $n = 3$, and convergence/rate instantiations
   (`tendsto_weightedNorm_maxProdKantorovich_mellinBSpline`,
   `weightedNorm_maxProdKantorovich_mellinBSpline_three_sub_le`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2504_19668

/-! ### 1. Normalized Sinc Function and Section 4 Test Signals -/

/-- The $\pi$-normalized sinc function $\mathrm{sinc}(x) = \sin(\pi x) / (\pi x)$ for $x \ne 0$
and $1$ at $x = 0$, defined via `Real.sinc (Real.pi * x)`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedSinc (x : ℝ) : ℝ := Real.sinc (Real.pi * x)

theorem normalizedSinc_def (x : ℝ) : normalizedSinc x = Real.sinc (Real.pi * x) := by rfl

@[simp, grind =] theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by simp [normalizedSinc]
@[simp, grind =] theorem normalizedSinc_one : normalizedSinc 1 = 0 := by simp [normalizedSinc]

/-- Explicit quotient formula `normalizedSinc x = sin (π * x) / (π * x)` away from `0`. -/
theorem normalizedSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normalizedSinc x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)

@[simp, grind =]
theorem normalizedSinc_neg (x : ℝ) : normalizedSinc (-x) = normalizedSinc x := by
  rw [normalizedSinc, mul_neg, Real.sinc_neg, ← normalizedSinc]

/-- `normalizedSinc` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_normalizedSinc : Continuous normalizedSinc :=
  Real.continuous_sinc.comp (continuous_const.mul continuous_id)

/-- `normalizedSinc` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_normalizedSinc : Measurable normalizedSinc :=
  continuous_normalizedSinc.measurable

/-- Global bound `|normalizedSinc x| ≤ 1` for all `x : ℝ`. -/
theorem abs_normalizedSinc_le_one (x : ℝ) : |normalizedSinc x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

/-- Tail bound `|normalizedSinc x| ≤ 1 / (π * |x|)` for `x ≠ 0`. -/
theorem abs_normalizedSinc_le_inv_pi_mul_abs {x : ℝ} (hx : x ≠ 0) :
    |normalizedSinc x| ≤ 1 / (Real.pi * |x|) := by
  rw [normalizedSinc_of_ne_zero hx, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity [Real.pi_pos])

/-- Uniform interpolated decay `|normalizedSinc (x / a)| * |x| ^ θ ≤ a ^ θ` for `a > 0` and
`θ ∈ [0, 1]`. -/
theorem abs_normalizedSinc_mul_rpow_le {a : ℝ} (ha : 0 < a) (x : ℝ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    |normalizedSinc (x / a)| * |x| ^ θ ≤ a ^ θ := by
  rcases le_or_gt |x| a with hxa | hxa
  · exact (mul_le_mul (abs_normalizedSinc_le_one _)
      (Real.rpow_le_rpow (abs_nonneg x) hxa hθ₀) (by positivity) zero_le_one).trans_eq (one_mul _)
  · have hx_pos : 0 < |x| := ha.trans hxa
    have hsinc : |normalizedSinc (x / a)| ≤ a / |x| := by
      calc
        |normalizedSinc (x / a)| ≤ 1 / (Real.pi * |x / a|) :=
          abs_normalizedSinc_le_inv_pi_mul_abs (div_ne_zero (abs_pos.mp hx_pos) ha.ne')
        _ = a / (Real.pi * |x|) := by
          rw [abs_div, abs_of_pos ha]; field_simp [Real.pi_ne_zero, hx_pos.ne']
        _ ≤ a / (1 * |x|) := by gcongr; linarith [Real.two_le_pi]
        _ = a / |x| := by rw [one_mul]
    have hrpow : a * |x| ^ θ ≤ |x| * a ^ θ := by
      have h1 := Real.rpow_le_rpow ha.le hxa.le (sub_nonneg.mpr hθ₁)
      have h2 : a ^ (1 - θ) * a ^ θ * |x| ^ θ ≤ |x| ^ (1 - θ) * |x| ^ θ * a ^ θ := by
        calc
          a ^ (1 - θ) * a ^ θ * |x| ^ θ = a ^ (1 - θ) * (a ^ θ * |x| ^ θ) := by ring
          _ ≤ |x| ^ (1 - θ) * (a ^ θ * |x| ^ θ) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = |x| ^ (1 - θ) * |x| ^ θ * a ^ θ := by ring
      rwa [← Real.rpow_add ha, ← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one,
        Real.rpow_one] at h2
    calc
      |normalizedSinc (x / a)| * |x| ^ θ ≤ (a / |x|) * |x| ^ θ :=
        mul_le_mul_of_nonneg_right hsinc (by positivity)
      _ = (a * |x| ^ θ) / |x| := by ring
      _ ≤ (|x| * a ^ θ) / |x| := div_le_div_of_nonneg_right hrpow hx_pos.le
      _ = a ^ θ := mul_div_cancel_left₀ _ hx_pos.ne'

/-- Even-power discrete-moment decay bound `normalizedSinc (x / a) ^ (2 * m) * |x| ^ κ ≤ a ^ κ`
for `a > 0`, `m ≥ 1`, and `0 ≤ κ ≤ 2 * m`. -/
theorem normalizedSinc_even_pow_mul_rpow_le {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m)
    (x : ℝ) {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκm : κ ≤ 2 * (m : ℝ)) :
    normalizedSinc (x / a) ^ (2 * m) * |x| ^ κ ≤ a ^ κ := by
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let θ : ℝ := κ / (2 * (m : ℝ))
  have hb := abs_normalizedSinc_mul_rpow_le ha x (div_nonneg hκ₀ h2m_pos.le)
    ((div_le_one h2m_pos).mpr hκm)
  have h1 := pow_le_pow_left₀ (by positivity) hb (2 * m)
  have habs_pow : |normalizedSinc (x / a)| ^ (2 * m) = normalizedSinc (x / a) ^ (2 * m) := by
    rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (even_two_mul m) _)]
  rw [mul_pow, habs_pow, ← Real.rpow_natCast (|x| ^ θ) (2 * m), ← Real.rpow_mul (abs_nonneg x),
    ← Real.rpow_natCast (a ^ θ) (2 * m), ← Real.rpow_mul ha.le] at h1
  have hmul : θ * ((2 * m : ℕ) : ℝ) = κ := by push_cast; exact div_mul_cancel₀ κ h2m_pos.ne'
  rwa [hmul] at h1

/-- Strict positivity `0 < normalizedSinc x` on `(-1, 1)`. -/
theorem normalizedSinc_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < normalizedSinc x := by
  apply Real.sinc_pos; rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]

/-- Helper establishing strict positivity of the infimum of a continuous kernel on `[1, e]`
whenever `0 < K z` for `0 ≤ log z ≤ 1`. -/
theorem sInf_Icc_one_exp_one_pos {K : ℝ → ℝ} (hcont : ContinuousOn K (Ioi 0))
    (hpos : ∀ z ∈ Icc (1 : ℝ) (Real.exp 1), 0 ≤ Real.log z → Real.log z ≤ 1 → 0 < K z) :
    0 < sInf (K '' Icc 1 (Real.exp 1)) := by
  have hne : (Icc (1 : ℝ) (Real.exp 1)).Nonempty := nonempty_Icc.mpr (Real.one_le_exp zero_le_one)
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (hcont.mono fun _ hz ↦ zero_lt_one.trans_le hz.1)
  have hp := hpos z₀ hz₀ (Real.log_nonneg hz₀.1)
    ((Real.log_le_log (zero_lt_one.trans_le hz₀.1) hz₀.2).trans_eq (Real.log_exp 1))
  exact hp.trans_le (le_csInf (hne.image _) (forall_mem_image.mpr fun _ hz ↦ hmin hz))

/-- Helper characterizing the exact infimum of `K` on `[1, e]` when attained at `z₀ ∈ [1, e]`. -/
theorem sInf_Icc_one_exp_one_eq {K : ℝ → ℝ} {v z₀ : ℝ} (hz₀ : z₀ ∈ Icc 1 (Real.exp 1))
    (heval : K z₀ = v) (hlb : ∀ z ∈ Icc 1 (Real.exp 1), v ≤ K z) :
    sInf (K '' Icc 1 (Real.exp 1)) = v := by
  have hmem : v ∈ K '' Icc 1 (Real.exp 1) := ⟨z₀, hz₀, heval⟩
  have hb : ∀ y ∈ K '' Icc 1 (Real.exp 1), v ≤ y := forall_mem_image.mpr hlb
  exact le_antisymm (csInf_le ⟨v, hb⟩ hmem) (le_csInf ⟨v, hmem⟩ hb)

private lemma one_add_abs_le_two_mul_one_add_sq (u : ℝ) : 1 + |u| ≤ 2 * (1 + u ^ 2) := by
  nlinarith [sq_nonneg (|u| - 1), sq_abs u]

private lemma uniformContinuous_weighted_of_sublinear {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x : ℝ, |g x| ≤ C * (1 + |x|)) :
    UniformContinuous (fun x : ℝ ↦ (1 / (1 + x ^ 2)) * g x) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 / (1 + x ^ 2)) * g x) :=
    (Continuous.div continuous_const (continuous_const.add (continuous_id.pow 2))
      fun x ↦ by dsimp; positivity).mul hg
  refine hcont.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
  have hnorm : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop⟩
  have hmaj : Tendsto (fun x : ℝ ↦ (2 * C) / |x|) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hnorm.eventually_ge_atTop 1, (Metric.tendsto_nhds.mp hmaj) ε hε] with x hx1 hlt
  rw [Real.dist_eq, sub_zero] at hlt ⊢
  have hx_pos : 0 < |x| := zero_lt_one.trans_le hx1
  have hnum_nn : 0 ≤ 2 * C * |x| := mul_nonneg (mul_nonneg zero_le_two hC) hx_pos.le
  have hle : |(1 / (1 + x ^ 2)) * g x| ≤ (2 * C) / |x| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + x ^ 2))]
    calc
      (1 / (1 + x ^ 2)) * |g x| ≤ (1 / (1 + x ^ 2)) * (C * (1 + |x|)) :=
        mul_le_mul_of_nonneg_left (hbound x) (by positivity)
      _ ≤ (1 / (1 + x ^ 2)) * (C * (2 * |x|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC) (by positivity)
      _ = (2 * C * |x|) / (1 + x ^ 2) := by ring
      _ ≤ (2 * C * |x|) / |x| ^ 2 :=
        div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hx_pos) (by rw [sq_abs]; linarith)
      _ = (2 * C) / |x| := by rw [sq]; field_simp [hx_pos.ne']
  exact hle.trans_lt ((le_abs_self _).trans_lt hlt)

private lemma isWeightedLogUnifCont_of_sublinear {h : ℝ → ℝ}
    (hcont_exp : Continuous (fun x : ℝ ↦ h (Real.exp x)))
    (hwb : IsWeightedBounded h) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |h (Real.exp x)| ≤ C * (1 + |x|)) :
    IsWeightedLogUnifCont h := by
  refine ⟨?_, ?_⟩
  · rw [isLogUniformContinuous_iff_uniformContinuous_comp_exp]
    have heq : (fun x : ℝ ↦ logWeight (Real.exp x) * h (Real.exp x)) =
        fun x : ℝ ↦ (1 / (1 + x ^ 2)) * h (Real.exp x) := by
      ext x; rw [logWeight_exp]
    rw [heq]
    exact uniformContinuous_weighted_of_sublinear hcont_exp hC hbound
  · obtain ⟨K, hK, hb⟩ := hwb
    refine ⟨K, hK, fun z hz ↦ ?_⟩
    rw [abs_mul, abs_of_pos (logWeight_pos z)]
    exact hb z hz

/-- First test function $h_1(z) = e^{-z} \cos(2\pi z)$ from Section 4. -/
@[nolint defsWithUnderscore]
noncomputable def testFuncOne (z : ℝ) : ℝ := Real.exp (-z) * Real.cos (2 * Real.pi * z)

theorem testFuncOne_def : testFuncOne = fun z ↦ Real.exp (-z) * Real.cos (2 * Real.pi * z) := by
  rfl

@[simp, grind =]
theorem testFuncOne_apply (z : ℝ) :
    testFuncOne z = Real.exp (-z) * Real.cos (2 * Real.pi * z) := by rfl

/-- `testFuncOne` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_testFuncOne : Continuous testFuncOne := by rw [testFuncOne_def]; fun_prop

/-- `testFuncOne` is continuous on `(0, ∞)`. -/
theorem continuousOn_testFuncOne : ContinuousOn testFuncOne (Ioi 0) :=
  continuous_testFuncOne.continuousOn

private lemma abs_testFuncOne_le_one {z : ℝ} (hz : 0 ≤ z) : |testFuncOne z| ≤ 1 := by
  rw [testFuncOne_apply, abs_mul, abs_of_pos (Real.exp_pos (-z))]
  nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz), Real.abs_cos_le_one (2 * Real.pi * z),
    abs_nonneg (Real.cos (2 * Real.pi * z))]

/-- `testFuncOne` belongs to `𝓑^w(ℝ₊)`. -/
theorem isWeightedBounded_testFuncOne : IsWeightedBounded testFuncOne := by
  refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
  have hw : logWeight z ≤ 1 := logWeight_le_one z
  nlinarith [abs_testFuncOne_le_one hz.le, abs_nonneg (testFuncOne z), (logWeight_pos z).le]

/-- `testFuncOne` belongs to `𝓥^w(ℝ₊)`. -/
theorem isWeightedLogUnifCont_testFuncOne : IsWeightedLogUnifCont testFuncOne :=
  isWeightedLogUnifCont_of_sublinear (continuous_testFuncOne.comp Real.continuous_exp)
    isWeightedBounded_testFuncOne zero_le_one fun x ↦
      (abs_testFuncOne_le_one (Real.exp_pos x).le).trans (by linarith [abs_nonneg x])

/-- Nonnegatively shifted first test function $h_1(z) + 1 = e^{-z}\cos(2\pi z) + 1 \in
\mathcal{V}^w_+(\mathbb{R}_+)$. -/
@[nolint defsWithUnderscore]
noncomputable def testFuncOneShift (z : ℝ) : ℝ := testFuncOne z + 1

/-- `testFuncOneShift` belongs to `𝓥^w_+(ℝ₊)`. -/
theorem isWeightedLogUnifContNonneg_testFuncOneShift :
    IsWeightedLogUnifContNonneg testFuncOneShift := by
  refine ⟨isWeightedLogUnifCont_of_sublinear
    ((continuous_testFuncOne.comp Real.continuous_exp).add continuous_const)
    ⟨2, zero_lt_two, fun z hz ↦ ?_⟩ (by norm_num : (0 : ℝ) ≤ 2) fun x ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 := abs_testFuncOne_le_one hz.le
    have htri : |testFuncOneShift z| ≤ 2 := by
      dsimp only [testFuncOneShift]
      linarith [abs_add_le (testFuncOne z) 1, (abs_one : |(1 : ℝ)| = 1)]
    nlinarith [logWeight_le_one z, (logWeight_pos z).le, abs_nonneg (testFuncOneShift z)]
  · dsimp only [testFuncOneShift]
    linarith [abs_add_le (testFuncOne (Real.exp x)) 1, (abs_one : |(1 : ℝ)| = 1),
      abs_testFuncOne_le_one (Real.exp_pos x).le, abs_nonneg x]
  · dsimp only [testFuncOneShift]
    linarith [neg_abs_le (testFuncOne z), abs_testFuncOne_le_one hz.le]

/-- Second test function $h_2(z) = \log(1 + z)$ from Section 4. -/
@[nolint defsWithUnderscore]
noncomputable def testFuncTwo (z : ℝ) : ℝ := Real.log (1 + z)

theorem testFuncTwo_def : testFuncTwo = fun z ↦ Real.log (1 + z) := by rfl

@[simp, grind =]
theorem testFuncTwo_apply (z : ℝ) : testFuncTwo z = Real.log (1 + z) := by rfl

/-- `testFuncTwo` is continuous on `(0, ∞)`. -/
theorem continuousOn_testFuncTwo : ContinuousOn testFuncTwo (Ioi 0) := by
  rw [testFuncTwo_def]
  exact Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
    fun z hz ↦ (by linarith [mem_Ioi.mp hz] : 0 < 1 + z).ne'

/-- Nonnegativity `0 ≤ testFuncTwo z` on `(0, ∞)`. -/
theorem testFuncTwo_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ testFuncTwo z :=
  Real.log_nonneg (by linarith)

private lemma abs_testFuncTwo_exp_le (x : ℝ) : |testFuncTwo (Real.exp x)| ≤ 1 * (1 + |x|) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [testFuncTwo_apply, abs_of_nonneg (Real.log_nonneg (by linarith)), one_mul]
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have h2 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : 1 + Real.exp x ≤ Real.exp (1 + |x|) := by
    calc
      1 + Real.exp x ≤ 2 * Real.exp |x| := by linarith
      _ ≤ Real.exp 1 * Real.exp |x| := mul_le_mul_of_nonneg_right h3 (Real.exp_pos |x|).le
      _ = Real.exp (1 + |x|) := (Real.exp_add 1 |x|).symm
  exact (Real.log_le_log (by linarith) hsum).trans_eq (Real.log_exp _)

/-- `testFuncTwo` belongs to `𝓑^w(ℝ₊)`. -/
theorem isWeightedBounded_testFuncTwo : IsWeightedBounded testFuncTwo := by
  refine ⟨2, zero_lt_two, fun z hz ↦ ?_⟩
  have hb := abs_testFuncTwo_exp_le (Real.log z)
  rw [Real.exp_log hz, one_mul] at hb
  have hden : 0 < 1 + Real.log z ^ 2 := by positivity
  rw [logWeight_apply]
  calc
    (1 / (1 + Real.log z ^ 2)) * |testFuncTwo z|
        ≤ (1 / (1 + Real.log z ^ 2)) * (2 * (1 + Real.log z ^ 2)) :=
      mul_le_mul_of_nonneg_left (hb.trans (one_add_abs_le_two_mul_one_add_sq _)) (by positivity)
    _ = 2 := by field_simp [hden.ne']

/-- `testFuncTwo` belongs to `𝓥^w_+(ℝ₊)`. -/
theorem isWeightedLogUnifContNonneg_testFuncTwo : IsWeightedLogUnifContNonneg testFuncTwo := by
  have hcont : Continuous (fun x : ℝ ↦ testFuncTwo (Real.exp x)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ by
      simp_rw [testFuncTwo_apply]
      exact (Real.continuousAt_log (by positivity)).comp
        (continuous_const.add Real.continuous_exp).continuousAt
  exact ⟨isWeightedLogUnifCont_of_sublinear hcont isWeightedBounded_testFuncTwo
    zero_le_one abs_testFuncTwo_exp_le, fun _ hz ↦ testFuncTwo_nonneg hz⟩

/-- Third test function $h_3(z) = \sin(z) / (1 + z^2)$ from Section 4. -/
@[nolint defsWithUnderscore]
noncomputable def testFuncThree (z : ℝ) : ℝ := Real.sin z / (1 + z ^ 2)

theorem testFuncThree_def : testFuncThree = fun z ↦ Real.sin z / (1 + z ^ 2) := by rfl

@[simp, grind =]
theorem testFuncThree_apply (z : ℝ) : testFuncThree z = Real.sin z / (1 + z ^ 2) := by rfl

/-- `testFuncThree` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_testFuncThree : Continuous testFuncThree := by
  rw [testFuncThree_def]
  exact Real.continuous_sin.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity

/-- `testFuncThree` is continuous on `(0, ∞)`. -/
theorem continuousOn_testFuncThree : ContinuousOn testFuncThree (Ioi 0) :=
  continuous_testFuncThree.continuousOn

private lemma abs_testFuncThree_le_one (z : ℝ) : |testFuncThree z| ≤ 1 := by
  rw [testFuncThree_apply, abs_div, abs_of_pos (by positivity : 0 < 1 + z ^ 2)]
  exact div_le_one_of_le₀ ((Real.abs_sin_le_one z).trans (by linarith [sq_nonneg z]))
    (by positivity)

/-- `testFuncThree` belongs to `𝓑^w(ℝ₊)`. -/
theorem isWeightedBounded_testFuncThree : IsWeightedBounded testFuncThree := by
  refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
  nlinarith [abs_testFuncThree_le_one z, abs_nonneg (testFuncThree z),
    logWeight_le_one z, (logWeight_pos z).le]

/-- `testFuncThree` belongs to `𝓥^w(ℝ₊)`. -/
theorem isWeightedLogUnifCont_testFuncThree : IsWeightedLogUnifCont testFuncThree :=
  isWeightedLogUnifCont_of_sublinear (continuous_testFuncThree.comp Real.continuous_exp)
    isWeightedBounded_testFuncThree zero_le_one fun x ↦
      (abs_testFuncThree_le_one (Real.exp x)).trans (by linarith [abs_nonneg x])

/-- Nonnegatively shifted third test function $h_3(z) + 1 = \sin(z)/(1 + z^2) + 1 \in
\mathcal{V}^w_+(\mathbb{R}_+)$. -/
@[nolint defsWithUnderscore]
noncomputable def testFuncThreeShift (z : ℝ) : ℝ := testFuncThree z + 1

/-- `testFuncThreeShift` belongs to `𝓥^w_+(ℝ₊)`. -/
theorem isWeightedLogUnifContNonneg_testFuncThreeShift :
    IsWeightedLogUnifContNonneg testFuncThreeShift := by
  refine ⟨isWeightedLogUnifCont_of_sublinear
    ((continuous_testFuncThree.comp Real.continuous_exp).add continuous_const)
    ⟨2, zero_lt_two, fun z _ ↦ ?_⟩ (by norm_num : (0 : ℝ) ≤ 2) fun x ↦ ?_, fun z _ ↦ ?_⟩
  · have htri : |testFuncThreeShift z| ≤ 2 := by
      dsimp only [testFuncThreeShift]
      linarith [abs_add_le (testFuncThree z) 1, (abs_one : |(1 : ℝ)| = 1),
        abs_testFuncThree_le_one z]
    nlinarith [logWeight_le_one z, (logWeight_pos z).le, abs_nonneg (testFuncThreeShift z)]
  · dsimp only [testFuncThreeShift]
    linarith [abs_add_le (testFuncThree (Real.exp x)) 1, (abs_one : |(1 : ℝ)| = 1),
      abs_testFuncThree_le_one (Real.exp x), abs_nonneg x]
  · dsimp only [testFuncThreeShift]
    linarith [neg_abs_le (testFuncThree z), abs_testFuncThree_le_one z]

/-! ### 2. Centered Cardinal and Mellin B-Spline Kernels (Subsection 4.1) -/

/-- Centered cardinal B-spline $M_n(x)$ of order `n : ℕ` on `ℝ`: `0` at `n = 0`, the open unit-box
indicator `if |x| < 1 / 2 then 1 else 0` at `n = 1`, and the truncated-power alternating sum of
degree `n - 1` for `n ≥ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def cardinalBSpline (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then (if |x| < 1 / 2 then 1 else 0)
  else
    (1 / (Nat.factorial (n - 1) : ℝ)) *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * max ((n : ℝ) / 2 + x - (k : ℝ)) 0 ^ (n - 1)

theorem cardinalBSpline_def (n : ℕ) (x : ℝ) :
    cardinalBSpline n x =
      if n = 0 then 0
      else if n = 1 then (if |x| < 1 / 2 then 1 else 0)
      else
        (1 / (Nat.factorial (n - 1) : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * max ((n : ℝ) / 2 + x - (k : ℝ)) 0 ^ (n - 1) := by
  rfl

@[simp, grind =] theorem cardinalBSpline_zero (x : ℝ) : cardinalBSpline 0 x = 0 := by rfl

/-- Evaluation of `cardinalBSpline` at order `1`. -/
theorem cardinalBSpline_one (x : ℝ) :
    cardinalBSpline 1 x = if |x| < 1 / 2 then 1 else 0 := by rfl

/-- Truncated-power sum formula for `cardinalBSpline n x` when `2 ≤ n`. -/
theorem cardinalBSpline_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    cardinalBSpline n x =
      (1 / (Nat.factorial (n - 1) : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * max ((n : ℝ) / 2 + x - (k : ℝ)) 0 ^ (n - 1) := by
  simp [cardinalBSpline, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- Hat-function formula `cardinalBSpline 2 x = max (1 - |x|) 0` at order `2`. -/
theorem cardinalBSpline_two_eq (x : ℝ) : cardinalBSpline 2 x = max (1 - |x|) 0 := by
  rw [cardinalBSpline_of_two_le le_rfl]
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, div_self one_ne_zero, one_mul,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_ofNat, Nat.cast_zero]
  rw [show (2 : ℝ) / 2 + x - 0 = 1 + x by ring, show (2 : ℝ) / 2 + x - 1 = x by ring,
    show (2 : ℝ) / 2 + x - 2 = x - 1 by ring]
  rcases le_or_gt x (-1) with hx1 | hx1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [max_eq_left (by linarith), max_eq_right hx0, max_eq_right (by linarith),
        abs_of_nonpos hx0, max_eq_left (by linarith)]; ring
    · rcases le_or_gt x 1 with hx2 | hx2
      · rw [max_eq_left (by linarith), max_eq_left hx0.le, max_eq_right (by linarith),
          abs_of_pos hx0, max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_left hx0.le, max_eq_left (by linarith),
          abs_of_pos hx0, max_eq_right (by linarith)]; ring

private lemma hasDerivAt_truncPow {m : ℕ} (hm : 1 ≤ m) (c u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max (c + s) 0 ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
      (max (c + u) 0 ^ m) u := by
  have hm0 : m ≠ 0 := by omega
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rcases lt_trichotomy (c + u) 0 with ht | ht | ht
  · have hmem : {s : ℝ | c + s < 0} ∈ 𝓝 u :=
      (isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds ht
    have heq : (fun s : ℝ ↦ max (c + s) 0 ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [hmem] with s hs
      rw [max_eq_right (le_of_lt hs), zero_pow (Nat.succ_ne_zero m), zero_div]
    rw [max_eq_right ht.le, zero_pow hm0]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [ht, max_self, zero_pow hm0, hasDerivAt_iff_tendsto_slope_zero]
    have hpow : Tendsto (fun h : ℝ ↦ |h| ^ m) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ |h| ^ m) := by fun_prop
      simpa [zero_pow hm0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun h ↦ ?_) hpow
    have hcu : c + (u + h) = h := by linarith
    simp only [hcu, ht, max_self, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero,
      Real.norm_eq_abs, smul_eq_mul]
    rcases le_or_gt h 0 with hh | hh
    · rw [max_eq_right hh, zero_pow (Nat.succ_ne_zero m), zero_div, mul_zero, abs_zero]; positivity
    · rw [max_eq_left hh.le, pow_succ', ← mul_div_assoc, inv_mul_cancel_left₀ hh.ne',
        abs_div, abs_pow, abs_of_pos hm1_pos]
      exact div_le_self (by positivity) (by exact_mod_cast Nat.le_add_left 1 m)
  · have hmem : {s : ℝ | 0 < c + s} ∈ 𝓝 u :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds ht
    have heq : (fun s : ℝ ↦ max (c + s) 0 ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =ᶠ[𝓝 u]
        fun s ↦ (c + s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      filter_upwards [hmem] with s hs using by rw [max_eq_left (le_of_lt hs)]
    rw [max_eq_left ht.le]
    have hd : HasDerivAt (fun s : ℝ ↦ (c + s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
        ((c + u) ^ m) u := by
      convert (((hasDerivAt_id' u).const_add c).pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ) using 1
      simp only [Nat.add_sub_cancel, mul_one]; field_simp [hm1_pos.ne']
    exact hd.congr_of_eventuallyEq heq

/-- **Convolution recurrence for centered cardinal B-splines**: for every `n ≥ 2` and `x : ℝ`,
`cardinalBSpline (n + 1) x = ∫ u in x - 1 / 2..x + 1 / 2, cardinalBSpline n u`. -/
theorem cardinalBSpline_succ_eq_integral {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    cardinalBSpline (n + 1) x = ∫ u in x - 1 / 2..x + 1 / 2, cardinalBSpline n u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  rw [cardinalBSpline_of_two_le (by omega)]
  simp_rw [cardinalBSpline_of_two_le hn]
  simp only [Nat.add_sub_cancel]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ ↦ by
      apply Continuous.intervalIntegrable; fun_prop]
  have heval : ∀ k : ℕ,
      (∫ u in x - 1 / 2..x + 1 / 2,
          (-1 : ℝ) ^ k * (Nat.choose (m + 1) k : ℝ) *
            max (((m + 1 : ℕ) : ℝ) / 2 + u - (k : ℝ)) 0 ^ m) =
        ((-1 : ℝ) ^ k * (Nat.choose (m + 1) k : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          (max (((m + 1 + 1 : ℕ) : ℝ) / 2 + x - (k : ℝ)) 0 ^ (m + 1) -
            max (((m + 1 + 1 : ℕ) : ℝ) / 2 + x - ((k + 1 : ℕ) : ℝ)) 0 ^ (m + 1)) := fun k ↦ by
    have hrew : (fun u : ℝ ↦ max (((m + 1 : ℕ) : ℝ) / 2 + u - (k : ℝ)) 0 ^ m) =
        fun u : ℝ ↦ max ((((m + 1 : ℕ) : ℝ) / 2 - (k : ℝ)) + u) 0 ^ m := by ext u; ring_nf
    rw [intervalIntegral.integral_const_mul, hrew,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hasDerivAt_truncPow hm (((m + 1 : ℕ) : ℝ) / 2 - (k : ℝ)) u)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [show ((m + 1 : ℕ) : ℝ) / 2 - (k : ℝ) + (x + 1 / 2) =
        ((m + 1 + 1 : ℕ) : ℝ) / 2 + x - (k : ℝ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) / 2 - (k : ℝ) + (x - 1 / 2) =
        ((m + 1 + 1 : ℕ) : ℝ) / 2 + x - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    ring
  simp_rw [heval]
  let T : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * max (((m + 1 + 1 : ℕ) : ℝ) / 2 + x - (j : ℝ)) 0 ^ (m + 1)
  have hsplit : ∀ k : ℕ,
      ((-1 : ℝ) ^ k * (Nat.choose (m + 1) k : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          (max (((m + 1 + 1 : ℕ) : ℝ) / 2 + x - (k : ℝ)) 0 ^ (m + 1) -
            max (((m + 1 + 1 : ℕ) : ℝ) / 2 + x - ((k + 1 : ℕ) : ℝ)) 0 ^ (m + 1)) =
        (1 / ((m + 1 : ℕ) : ℝ)) *
          ((Nat.choose (m + 1) k : ℝ) * T k + (Nat.choose (m + 1) k : ℝ) * T (k + 1)) :=
    fun k ↦ by dsimp [T]; rw [pow_succ]; ring
  simp_rw [hsplit, ← Finset.mul_sum, ← mul_assoc]
  rw [show (1 / (Nat.factorial (m + 1) : ℝ)) =
      (1 / (Nat.factorial m : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) by
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp]
  congr 1
  simp_rw [show ∀ k : ℕ, (-1 : ℝ) ^ k * (Nat.choose (m + 1 + 1) k : ℝ) *
      max (((m + 1 + 1 : ℕ) : ℝ) / 2 + x - (k : ℝ)) 0 ^ (m + 1) =
    (Nat.choose (m + 1 + 1) k : ℝ) * T k from fun k ↦ by dsimp [T]; ring]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ (m + 1),
    Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ _ (m + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
  have hmid :
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) (k + 1) : ℝ) * T (k + 1)) +
        (∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) k : ℝ) * T (k + 1)) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1 + 1) (k + 1) : ℝ) * T (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_mul, ← Nat.cast_add, add_comm (Nat.choose (m + 1) (k + 1)), ← Nat.choose_succ_succ]
  linarith [hmid]

/-- For every `n ≥ 2`, `cardinalBSpline n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_cardinalBSpline {n : ℕ} (hn : 2 ≤ n) : Continuous (cardinalBSpline n) := by
  rw [funext (cardinalBSpline_of_two_le hn)]; fun_prop

/-- For every `n : ℕ`, `cardinalBSpline n` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_cardinalBSpline (n : ℕ) : Measurable (cardinalBSpline n) := by
  rcases n with _ | _ | n
  · exact measurable_const
  · rw [funext cardinalBSpline_one]
    exact measurable_const.ite
      (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const
  · exact (continuous_cardinalBSpline (by omega)).measurable

/-- Global nonnegativity `0 ≤ cardinalBSpline n x` for all `n ≥ 2` and `x : ℝ`. -/
theorem cardinalBSpline_nonneg {n : ℕ} (hn : 2 ≤ n) (x : ℝ) : 0 ≤ cardinalBSpline n x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => rw [cardinalBSpline_two_eq]; exact le_max_right _ _
  | succ n hn ih =>
    rw [cardinalBSpline_succ_eq_integral hn]
    exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ ih u

/-- Upper bound `cardinalBSpline n x ≤ 1` for all `n ≥ 2` and `x : ℝ`. -/
theorem cardinalBSpline_le_one {n : ℕ} (hn : 2 ≤ n) (x : ℝ) : cardinalBSpline n x ≤ 1 := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => rw [cardinalBSpline_two_eq]; exact max_le (by linarith [abs_nonneg x]) zero_le_one
  | succ n hn ih =>
    rw [cardinalBSpline_succ_eq_integral hn]
    exact (intervalIntegral.integral_mono_on (by linarith)
      ((continuous_cardinalBSpline hn).intervalIntegrable _ _) intervalIntegrable_const
      fun u _ ↦ ih u).trans_eq (by simp; norm_num)

@[simp, grind =]
theorem cardinalBSpline_neg (n : ℕ) (x : ℝ) : cardinalBSpline n (-x) = cardinalBSpline n x := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [cardinalBSpline_one]
  · induction n, hn using Nat.le_induction generalizing x with
    | base => simp [cardinalBSpline_two_eq]
    | succ n hn ih =>
      rw [cardinalBSpline_succ_eq_integral hn, cardinalBSpline_succ_eq_integral hn]
      have hcomp := intervalIntegral.integral_comp_neg (cardinalBSpline n)
        (a := x - 1 / 2) (b := x + 1 / 2)
      simp only [ih] at hcomp
      exact (by convert hcomp.symm using 2 <;> ring)

/-- Vanishing of `cardinalBSpline n x` outside `(-n / 2, n / 2)` for `n ≥ 2`. -/
theorem cardinalBSpline_eq_zero_of_le_abs {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : (n : ℝ) / 2 ≤ |x|) : cardinalBSpline n x = 0 := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => rw [cardinalBSpline_two_eq, max_eq_right]; norm_num at hx; linarith
  | succ n hn ih =>
    rw [cardinalBSpline_succ_eq_integral hn]
    have heq : EqOn (cardinalBSpline n) (fun _ ↦ (0 : ℝ)) (uIcc (x - 1 / 2) (x + 1 / 2)) :=
      fun u hu ↦ by
        rw [uIcc_of_le (by linarith)] at hu
        apply ih
        have hsub : |x - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
        push_cast at hx; linarith [abs_sub_abs_le_abs_sub x u]
    rw [intervalIntegral.integral_congr heq]; simp

/-- Compact topological support of `cardinalBSpline n` for every `n : ℕ`. -/
theorem hasCompactSupport_cardinalBSpline (n : ℕ) : HasCompactSupport (cardinalBSpline n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(n : ℝ) / 2) (b := (n : ℝ) / 2)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact absurd rfl hx
    · rw [cardinalBSpline_one] at hx
      split_ifs at hx with habs
      · rw [abs_lt] at habs; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      · exact absurd rfl hx
  · by_contra hnot
    refine hx (cardinalBSpline_eq_zero_of_le_abs hn ?_)
    by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; exact hnot ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < cardinalBSpline n x` on `(-n / 2, n / 2)` for `n ≥ 2`. -/
theorem cardinalBSpline_pos_of_abs_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : |x| < (n : ℝ) / 2) : 0 < cardinalBSpline n x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => rw [cardinalBSpline_two_eq]; norm_num at hx; exact lt_max_of_lt_left (by linarith)
  | succ n hn ih =>
    rw [cardinalBSpline_succ_eq_integral hn,
      intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall (cardinalBSpline_nonneg hn))
        ((continuous_cardinalBSpline hn).intervalIntegrable _ _)]
    refine ⟨by linarith, ?_⟩
    rw [abs_lt] at hx; push_cast at hx
    let a' : ℝ := max (x - 1 / 2) (-((n : ℝ) / 2))
    let b' : ℝ := min (x + 1 / 2) ((n : ℝ) / 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hab' : a' < b' := by
      simp only [a', b', lt_min_iff, max_lt_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub : Ioo a' b' ⊆ Function.support (cardinalBSpline n) ∩ Ioc (x - 1 / 2) (x + 1 / 2) :=
      fun u hu ↦ ⟨Function.mem_support.mpr (ih (abs_lt.mpr
        ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans_le (min_le_right _ _)⟩)).ne',
        ⟨(le_max_left _ _).trans_lt hu.1, (hu.2.trans_le (min_le_left _ _)).le⟩⟩
    exact ((Measure.measure_Ioo_pos volume).mpr hab').trans_le (measure_mono hsub)

/-- Explicit piecewise quadratic formula for `cardinalBSpline 3`. -/
theorem cardinalBSpline_three_eq (x : ℝ) :
    cardinalBSpline 3 x =
      if |x| ≤ 1 / 2 then 3 / 4 - x ^ 2
      else if |x| ≤ 3 / 2 then (1 / 2) * (3 / 2 - |x|) ^ 2
      else 0 := by
  wlog hx0 : 0 ≤ x generalizing x
  · push Not at hx0; simpa [abs_neg] using this (-x) (by linarith)
  rw [cardinalBSpline_of_two_le (by decide)]
  simp only [Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, Nat.cast_zero, sub_zero, pow_zero, pow_one]
  have hc2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose]
  have hc3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num [Nat.choose]
  have h0 : max ((3 : ℝ) / 2 + x) 0 = 3 / 2 + x := max_eq_left (by linarith)
  have h1 : max ((3 : ℝ) / 2 + x - 1) 0 = 1 / 2 + x := by rw [max_eq_left (by linarith)]; ring
  rw [hc2, hc3, abs_of_nonneg hx0, h0, h1]
  split_ifs with hle1 hle2
  · rw [max_eq_right (by linarith : (3 : ℝ) / 2 + x - 2 ≤ 0),
      max_eq_right (by linarith : (3 : ℝ) / 2 + x - 3 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 0 ≤ (3 : ℝ) / 2 + x - 2),
      max_eq_right (by linarith : (3 : ℝ) / 2 + x - 3 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 0 ≤ (3 : ℝ) / 2 + x - 2),
      max_eq_left (by linarith : 0 ≤ (3 : ℝ) / 2 + x - 3)]; ring

private lemma cardinalBSpline_three_Icc_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    cardinalBSpline 3 x = 3 / 4 - x ^ 2 := by
  rw [cardinalBSpline_three_eq, abs_of_nonneg h0]; simp only [h1, ↓reduceIte]

private lemma cardinalBSpline_three_Icc_mid {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 3 / 2) :
    cardinalBSpline 3 x = (1 / 2) * (3 / 2 - x) ^ 2 := by
  rw [cardinalBSpline_three_eq, abs_of_nonneg (by linarith)]
  rcases h0.eq_or_lt with rfl | hgt
  · norm_num
  · have hnot : ¬ (x ≤ 1 / 2) := not_le.mpr hgt
    simp only [hnot, h1, ↓reduceIte]

private lemma cardinalBSpline_three_of_ge {x : ℝ} (h0 : 3 / 2 ≤ x) : cardinalBSpline 3 x = 0 :=
  cardinalBSpline_eq_zero_of_le_abs (by decide) (by rw [abs_of_nonneg (by linarith)]; exact h0)

/-- Canonical Mellin B-spline kernel $B_n(z) = M_n(\log z)$ of order `n : ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mellinBSpline (n : ℕ) (z : ℝ) : ℝ := cardinalBSpline n (Real.log z)

theorem mellinBSpline_def (n : ℕ) : mellinBSpline n = fun z ↦ cardinalBSpline n (Real.log z) := by
  rfl

@[simp, grind =]
theorem mellinBSpline_apply (n : ℕ) (z : ℝ) :
    mellinBSpline n z = cardinalBSpline n (Real.log z) := by rfl

/-- `mellinBSpline n` is Borel measurable for every `n : ℕ`. -/
@[fun_prop]
theorem measurable_mellinBSpline (n : ℕ) : Measurable (mellinBSpline n) :=
  (measurable_cardinalBSpline n).comp Real.measurable_log

/-- For `n ≥ 2`, `mellinBSpline n` is continuous on `(0, ∞)`. -/
theorem continuousOn_mellinBSpline {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (mellinBSpline n) (Ioi 0) :=
  (continuous_cardinalBSpline hn).comp_continuousOn
    (Real.continuousOn_log.mono fun _ hz ↦ (mem_Ioi.mp hz).ne')

/-- Global nonnegativity `0 ≤ mellinBSpline n z` for `n ≥ 2`. -/
theorem mellinBSpline_nonneg {n : ℕ} (hn : 2 ≤ n) (z : ℝ) : 0 ≤ mellinBSpline n z :=
  cardinalBSpline_nonneg hn (Real.log z)

/-- Global upper bound `mellinBSpline n z ≤ 1` for `n ≥ 2`. -/
theorem mellinBSpline_le_one {n : ℕ} (hn : 2 ≤ n) (z : ℝ) : mellinBSpline n z ≤ 1 :=
  cardinalBSpline_le_one hn (Real.log z)

/-- Uniform bound `|mellinBSpline n z| ≤ 1` for `n ≥ 2`. -/
theorem abs_mellinBSpline_le_one {n : ℕ} (hn : 2 ≤ n) (z : ℝ) : |mellinBSpline n z| ≤ 1 := by
  rw [abs_of_nonneg (mellinBSpline_nonneg hn z)]; exact mellinBSpline_le_one hn z

/-- Boundedness below of `mellinBSpline n '' Icc 1 (Real.exp 1)` for `n ≥ 2`. -/
theorem bddBelow_mellinBSpline_Icc {n : ℕ} (hn : 2 ≤ n) :
    BddBelow (mellinBSpline n '' Icc 1 (Real.exp 1)) :=
  ⟨0, forall_mem_image.mpr fun z _ ↦ mellinBSpline_nonneg hn z⟩

/-- Pointwise discrete moment bound of arbitrary order `κ ≥ 0` for `mellinBSpline n` (`n ≥ 2`). -/
theorem abs_mellinBSpline_mul_rpow_le {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (j : ℤ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    |mellinBSpline n (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤ ((n : ℝ) / 2) ^ κ := by
  have hlog : Real.log (Real.exp (-j) * s) = -((j : ℝ) - Real.log s) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; ring
  rw [mellinBSpline_apply, hlog, cardinalBSpline_neg]
  rcases le_or_gt ((n : ℝ) / 2) |(j : ℝ) - Real.log s| with hge | hlt
  · rw [cardinalBSpline_eq_zero_of_le_abs hn hge, abs_zero, zero_mul]; positivity
  · have hb : |cardinalBSpline n ((j : ℝ) - Real.log s)| ≤ 1 := by
      rw [abs_of_nonneg (cardinalBSpline_nonneg hn _)]; exact cardinalBSpline_le_one hn _
    exact (mul_le_mul hb (Real.rpow_le_rpow (abs_nonneg _) hlt.le hκ)
      (by positivity) zero_le_one).trans_eq (one_mul _)

/-- Kernel condition `(ϰ₁)` of every order `κ ≥ 0` for `mellinBSpline n` (`n ≥ 2`). -/
theorem hasFiniteDiscreteMoment_mellinBSpline {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    HasFiniteDiscreteMoment (mellinBSpline n) κ :=
  ⟨((n : ℝ) / 2) ^ κ, fun _ hs j ↦ abs_mellinBSpline_mul_rpow_le hn hs j hκ⟩

/-- Kernel condition `(ϰ₂)` (`0 < kernelIccInf (mellinBSpline n)`) for all `n ≥ 3`. -/
theorem kernelIccInf_mellinBSpline_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < kernelIccInf (mellinBSpline n) :=
  sInf_Icc_one_exp_one_pos (continuousOn_mellinBSpline (n := n) (by omega)) fun _ _ h0 h1 ↦ by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact cardinalBSpline_pos_of_abs_lt (by omega) (by rw [abs_of_nonneg h0]; linarith)

/-- Sharpness witness at `n = 2`: `kernelIccInf (mellinBSpline 2) = 0`. -/
theorem kernelIccInf_mellinBSpline_two : kernelIccInf (mellinBSpline 2) = 0 :=
  sInf_Icc_one_exp_one_eq ⟨Real.one_le_exp zero_le_one, le_rfl⟩
    (by simp [cardinalBSpline_two_eq])
    fun z _ ↦ mellinBSpline_nonneg le_rfl z

/-- Closed-form piecewise evaluation of `mellinBSpline 3` on `(0, ∞)`. -/
theorem mellinBSpline_three_eq {z : ℝ} (hz : 0 < z) :
    mellinBSpline 3 z =
      if z ∈ Icc (Real.exp (-1 / 2)) (Real.exp (1 / 2)) then 3 / 4 - Real.log z ^ 2
      else if z ∈ Icc (Real.exp (-3 / 2)) (Real.exp (3 / 2)) then
        (1 / 2) * (3 / 2 - |Real.log z|) ^ 2
      else 0 := by
  have hiff (r : ℝ) : (|Real.log z| ≤ r) ↔ z ∈ Icc (Real.exp (-r)) (Real.exp r) := by
    rw [abs_le, mem_Icc, Real.le_log_iff_exp_le hz, Real.log_le_iff_le_exp hz]
  rw [mellinBSpline_apply, cardinalBSpline_three_eq,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring]
  by_cases hc1 : |Real.log z| ≤ 1 / 2
  · have hm1 := (hiff (1 / 2)).mp hc1
    simp only [hc1, hm1, ↓reduceIte]
  · have hm1 := mt (hiff (1 / 2)).mpr hc1
    by_cases hc2 : |Real.log z| ≤ 3 / 2
    · have hm2 := (hiff (3 / 2)).mp hc2
      simp only [hc1, hm1, hc2, hm2, ↓reduceIte]
    · have hm2 := mt (hiff (3 / 2)).mpr hc2
      simp only [hc1, hm1, hc2, hm2, ↓reduceIte]

/-- Exact infimum `kernelIccInf (mellinBSpline 3) = 1 / 8` attained at `z = exp 1`. -/
theorem kernelIccInf_mellinBSpline_three : kernelIccInf (mellinBSpline 3) = 1 / 8 :=
  sInf_Icc_one_exp_one_eq ⟨Real.one_le_exp zero_le_one, le_rfl⟩
    (by rw [mellinBSpline_apply, Real.log_exp, cardinalBSpline_three_eq]; norm_num)
    fun z hz ↦ by
      rw [mellinBSpline_apply, cardinalBSpline_three_eq, abs_of_nonneg (Real.log_nonneg hz.1)]
      have hlog1 : Real.log z ≤ 1 :=
        (Real.log_le_log (zero_lt_one.trans_le hz.1) hz.2).trans_eq (Real.log_exp 1)
      split_ifs <;> nlinarith [Real.log_nonneg hz.1]

private lemma mellinBSpline_three_support_finset {s : ℝ} (hs : 0 < s) (j : ℤ)
    (hj : j ∉ ({⌊Real.log s⌋ - 1, ⌊Real.log s⌋, ⌊Real.log s⌋ + 1, ⌊Real.log s⌋ + 2} :
      Finset ℤ)) :
    mellinBSpline 3 (Real.exp (-j) * s) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rcases hj with ⟨hj1, _, _, _⟩
  have hlog : Real.log (Real.exp (-j) * s) = -((j : ℝ) - Real.log s) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; ring
  rw [mellinBSpline_apply, hlog, cardinalBSpline_neg]
  apply cardinalBSpline_eq_zero_of_le_abs (by decide)
  have hfl1 : (⌊Real.log s⌋ : ℝ) ≤ Real.log s := Int.floor_le (Real.log s)
  have hfl2 : Real.log s < (⌊Real.log s⌋ : ℝ) + 1 := Int.lt_floor_add_one (Real.log s)
  rcases lt_or_gt_of_ne hj1 with hlt | hgt
  · have hcast : (j : ℝ) ≤ (⌊Real.log s⌋ : ℝ) - 2 := by
      exact_mod_cast (by omega : j ≤ ⌊Real.log s⌋ - 2)
    rw [abs_of_neg (by linarith)]; linarith
  · have hcast : (⌊Real.log s⌋ : ℝ) + 3 ≤ (j : ℝ) := by
      exact_mod_cast (by omega : ⌊Real.log s⌋ + 3 ≤ j)
    rw [abs_of_pos (by linarith)]; linarith

private lemma tsum_mellinBSpline_three_pow_eq {s : ℝ} (hs : 0 < s) (p : ℕ) :
    (∑' j : ℤ, mellinBSpline 3 (Real.exp (-j) * s) * ((j : ℝ) - Real.log s) ^ p) =
      let t := Real.log s - (⌊Real.log s⌋ : ℝ)
      if t ≤ 1 / 2 then
        (1 / 2) * (1 / 2 - t) ^ 2 * (-1 - t) ^ p + (3 / 4 - t ^ 2) * (-t) ^ p +
          (1 / 2) * (1 / 2 + t) ^ 2 * (1 - t) ^ p
      else
        (1 / 2) * (3 / 2 - t) ^ 2 * (-t) ^ p + (3 / 4 - (1 - t) ^ 2) * (1 - t) ^ p +
          (1 / 2) * (t - 1 / 2) ^ 2 * (2 - t) ^ p := by
  let k : ℤ := ⌊Real.log s⌋
  let t : ℝ := Real.log s - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le (Real.log s))
  have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (Real.log s))
  let S : Finset ℤ := {k - 1, k, k + 1, k + 2}
  rw [tsum_eq_sum (s := S) fun j hj ↦ by
    rw [mellinBSpline_three_support_finset hs j hj, zero_mul]]
  have h1 : k - 1 ∉ ({k, k + 1, k + 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : k ∉ ({k + 1, k + 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : k + 1 ∉ ({k + 2} : Finset ℤ) := by simp
  dsimp only [S]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  have hsh (d : ℤ) : mellinBSpline 3 (Real.exp (-(k + d : ℤ)) * s) =
      cardinalBSpline 3 |(d : ℝ) - t| := by
    have hlog : Real.log (Real.exp (-(k + d : ℤ)) * s) = -((d : ℝ) - t) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; dsimp [t]; push_cast; ring
    rw [mellinBSpline_apply, hlog, cardinalBSpline_neg]
    rcases le_total 0 ((d : ℝ) - t) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, cardinalBSpline_neg]
  have e0 : mellinBSpline 3 (Real.exp (-(k - 1 : ℤ)) * s) = cardinalBSpline 3 (1 + t) := by
    have := hsh (-1)
    rw [show k + -1 = k - 1 by ring, show |((-1 : ℤ) : ℝ) - t| = 1 + t by
      push_cast; rw [← abs_neg]; ring_nf; exact abs_of_nonneg (by linarith)] at this
    exact this
  have e1 : mellinBSpline 3 (Real.exp (-k) * s) = cardinalBSpline 3 t := by
    simpa [abs_of_nonneg ht0] using hsh 0
  have e2 : mellinBSpline 3 (Real.exp (-(k + 1 : ℤ)) * s) = cardinalBSpline 3 (1 - t) := by
    simpa [abs_of_nonneg (by linarith : 0 ≤ 1 - t)] using hsh 1
  have e3 : mellinBSpline 3 (Real.exp (-(k + 2 : ℤ)) * s) = cardinalBSpline 3 (2 - t) := by
    have := hsh 2; rw [Int.cast_ofNat, abs_of_nonneg (by linarith : 0 ≤ 2 - t)] at this; exact this
  rw [e0, e1, e2, e3,
    show ((k - 1 : ℤ) : ℝ) - Real.log s = -1 - t by dsimp [t]; push_cast; ring,
    show (k : ℝ) - Real.log s = -t by dsimp [t]; ring,
    show ((k + 1 : ℤ) : ℝ) - Real.log s = 1 - t by dsimp [t]; push_cast; ring,
    show ((k + 2 : ℤ) : ℝ) - Real.log s = 2 - t by dsimp [t]; push_cast; ring]
  change _ = if t ≤ 1 / 2 then _ else _
  split_ifs with hle
  · rw [cardinalBSpline_three_Icc_mid (by linarith) (by linarith),
      cardinalBSpline_three_Icc_zero ht0 hle,
      cardinalBSpline_three_Icc_mid (by linarith) (by linarith),
      cardinalBSpline_three_of_ge (by linarith)]; ring
  · push Not at hle
    rw [cardinalBSpline_three_of_ge (by linarith),
      cardinalBSpline_three_Icc_mid hle.le (by linarith),
      cardinalBSpline_three_Icc_zero (by linarith) (by linarith),
      cardinalBSpline_three_Icc_mid (by linarith) (by linarith)]; ring

/-- Zeroth discrete algebraic sum-moment (partition of unity) of `mellinBSpline 3` on `(0, ∞)`. -/
theorem tsum_mellinBSpline_three {s : ℝ} (hs : 0 < s) :
    (∑' j : ℤ, mellinBSpline 3 (Real.exp (-j) * s)) = 1 := by
  have h := tsum_mellinBSpline_three_pow_eq hs 0
  simp only [pow_zero, mul_one] at h; rw [h]; split_ifs <;> ring

/-- First discrete algebraic sum-moment of `mellinBSpline 3` vanishes identically on `(0, ∞)`. -/
theorem tsum_mellinBSpline_three_mul_sub {s : ℝ} (hs : 0 < s) :
    (∑' j : ℤ, mellinBSpline 3 (Real.exp (-j) * s) * ((j : ℝ) - Real.log s)) = 0 := by
  have h := tsum_mellinBSpline_three_pow_eq hs 1
  simp only [pow_one] at h; rw [h]; split_ifs <;> ring

/-- Second discrete algebraic sum-moment of `mellinBSpline 3` equals `1 / 4` on `(0, ∞)`. -/
theorem tsum_mellinBSpline_three_mul_sub_sq {s : ℝ} (hs : 0 < s) :
    (∑' j : ℤ, mellinBSpline 3 (Real.exp (-j) * s) * ((j : ℝ) - Real.log s) ^ 2) = 1 / 4 := by
  rw [tsum_mellinBSpline_three_pow_eq hs 2]; dsimp only; split_ifs <;> ring

/-- **Theorem 3.2 applied to Mellin B-splines**: For every `n ≥ 3` and every `h ∈ 𝓥^w_+(ℝ₊)`,
the max-product Kantorovich series with kernel `mellinBSpline n` converges uniformly in `‖·‖_w`
to `h`. -/
theorem tendsto_weightedNorm_maxProdKantorovich_mellinBSpline {n : ℕ} (hn : 3 ≤ n)
    {h : ℝ → ℝ} (hh : IsWeightedLogUnifContNonneg h) :
    Tendsto
      (fun m : ℝ ↦ weightedNorm (fun z : ℝ ↦ maxProdKantorovich (mellinBSpline n) h m z - h z))
      atTop (𝓝 0) :=
  tendsto_weightedNorm_maxProdKantorovich
    (fun u _ ↦ mellinBSpline_nonneg (by omega) u)
    (bddBelow_mellinBSpline_Icc (by omega))
    (kernelIccInf_mellinBSpline_pos hn)
    (hasFiniteDiscreteMoment_mellinBSpline (by omega) le_rfl)
    (hasFiniteDiscreteMoment_mellinBSpline (by omega) (by norm_num))
    hh

/-- **Theorem 3.3 applied to cubic Mellin B-spline `B_3` and `h_2(z) = log(1 + z)`**:
explicit quantitative convergence rate using `ζ_{B_3} = 1 / 8`. -/
theorem weightedNorm_maxProdKantorovich_mellinBSpline_three_sub_le {m : ℝ} (hm : 1 ≤ m) :
    weightedNorm (fun z : ℝ ↦ maxProdKantorovich (mellinBSpline 3) testFuncTwo m z -
        testFuncTwo z) ≤
      2048 * weightedLogModulus testFuncTwo (1 / m) *
        (discreteAbsMoment (mellinBSpline 3) 0 + 4 * discreteAbsMoment (mellinBSpline 3) 5) := by
  have h := weightedNorm_maxProdKantorovich_sub_le_modulus
    (fun u _ ↦ mellinBSpline_nonneg (by decide : 2 ≤ 3) u)
    (bddBelow_mellinBSpline_Icc (by decide : 2 ≤ 3))
    (by rw [kernelIccInf_mellinBSpline_three]; norm_num)
    (hasFiniteDiscreteMoment_mellinBSpline (by decide : 2 ≤ 3) le_rfl)
    (hasFiniteDiscreteMoment_mellinBSpline (by decide : 2 ≤ 3) (by norm_num))
    isWeightedLogUnifContNonneg_testFuncTwo
    hm
  rw [kernelIccInf_mellinBSpline_three] at h
  refine h.trans_eq ?_
  ring

end Papers.arxiv_2504_19668

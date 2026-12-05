module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, Armin Mohammadioroojeh,
   "Approximating functions on ${\mathbb R}^+$ by exponential sums", arXiv:2508.19095,
   https://arxiv.org/abs/2508.19095, DOI: https://doi.org/10.1016/j.cam.2026.117756. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.Analysis.SpecialFunctions.LogBarnesG
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Holomorphic Logarithm of the Barnes $G$-Function and Binet-Type Integral Representations

This module develops, under standard Lean axioms, the special-function and Binet-remainder
foundations for Section 3.2 (`\label{subsection_Gamma}`) of Alexey Kuznetsov and Armin
Mohammadioroojeh, *Approximating functions on $\mathbb{R}^+$ by exponential sums*
(`arXiv:2508.19095v2`):

1. **Complex Barnes $G$-function recurrence (`AutomorphicForm`)**: normalization $G(1) = G(2) = 1$
   and complex shift equation $G(z + 1) = \Gamma(z) G(z)$ away from nonpositive integers,
   complementing the canonical holomorphic branch `_root_.Complex.logBarnesG` on `Complex.slitPlane`
   from `PaperLib.Analysis.SpecialFunctions.LogBarnesG`.
2. **Smooth Binet remainder kernel (`LaplaceTransform.gammaBarnesKernel`,
   `LaplaceTransform.complexGammaBarnesKernel`)**: the target profile
   $f(x) = \frac{\mathrm{e}^{-x}}{x^3}\bigl[\frac{1}{2}\coth(\frac{x}{2}) - \frac{1}{x} -
   \frac{x}{12}\bigr]$ extended across its removable singularity at $x = 0$ by
   $f(0) = -1 / 720$, its exact algebraic bridge to `Real.binetKernelRem 1`, $C^\infty$ smoothness
   on $\mathbb{R}$ and $[0, \infty)$, right-hand limit at $0^+$, global exponential-decay bound
   $|f(x)| \le \frac{1}{720}\mathrm{e}^{-x}$ for all $x \in \mathbb{R}$, canonical complex
   partial-fraction extension `LaplaceTransform.complexGammaBarnesKernel` matching the closed-form
   $\coth$ formula on $\{z \in \mathbb{C} : |z| < 2\pi, z \ne 0\}$, complex analyticity on the
   maximal open disk $|z| < 2\pi$, and non-existence of any holomorphic extension to $|z| < 4\pi$.
3. **Exact complex Binet-type integral representations**: analytic continuation from $(0, \infty)$
   to the open right half-plane $\mathrm{Re}(z) > 0$ of the Binet-type remainder formulas for
   `TauCeti.logGamma` and `_root_.Complex.logBarnesG`.

## Main declarations

- `AutomorphicForm.barnesG_one`, `AutomorphicForm.barnesG_two`, `AutomorphicForm.barnesG_add_one`
- `LaplaceTransform.gammaBarnesKernel`, `LaplaceTransform.contDiff_gammaBarnesKernel`,
  `LaplaceTransform.gammaBarnesKernel_eq_exp_div_sq_mul_binetKernelRem`,
  `LaplaceTransform.contDiffOn_gammaBarnesKernel_Ici`, `LaplaceTransform.abs_gammaBarnesKernel_le`,
  `LaplaceTransform.tendsto_gammaBarnesKernel_nhdsGT_zero`,
  `LaplaceTransform.exists_abs_deriv_gammaBarnesKernel_le`,
  `LaplaceTransform.integrableOn_gammaBarnesKernel_Ioi`
- `LaplaceTransform.complexGammaBarnesKernel`, `LaplaceTransform.complexGammaBarnesKernel_ofReal`,
  `LaplaceTransform.complexGammaBarnesKernel_ofReal_of_pos`,
  `LaplaceTransform.complexGammaBarnesKernel_eq_coth_of_mem_ball`,
  `LaplaceTransform.analyticOnNhd_complexGammaBarnesKernel_ball_two_pi`,
  `LaplaceTransform.not_exists_analyticOnNhd_ball_four_pi_extending_gammaBarnesKernel_Ioo`,
  `LaplaceTransform.not_exists_analyticOnNhd_ball_four_pi_extending_gammaBarnesKernel`
- `LaplaceTransform.logGamma_eq_stirling_add_integral_gammaBarnesKernel`,
  `LaplaceTransform.logBarnesG_eq_asymptotic_add_integral_gammaBarnesKernel`

## Source correspondence

- `revised_version.tex`, Section 3.2 (`\label{subsection_Gamma}`,
  `\label{def:f(x)}`): `AutomorphicForm.barnesG_one`, `AutomorphicForm.barnesG_add_one`,
  `LaplaceTransform.gammaBarnesKernel`, `LaplaceTransform.gammaBarnesKernel_of_pos`,
  `LaplaceTransform.contDiff_gammaBarnesKernel`,
  `LaplaceTransform.gammaBarnesKernel_eq_exp_div_sq_mul_binetKernelRem`,
  `LaplaceTransform.continuousOn_gammaBarnesKernel_Ici`,
  `LaplaceTransform.abs_gammaBarnesKernel_le`,
  `LaplaceTransform.differentiableOn_gammaBarnesKernel_Ioi`,
  `LaplaceTransform.tendsto_gammaBarnesKernel_nhdsGT_zero`,
  `LaplaceTransform.integrableOn_gammaBarnesKernel_Ioi`,
  `LaplaceTransform.complexGammaBarnesKernel`,
  `LaplaceTransform.complexGammaBarnesKernel_eq_coth_of_mem_ball`,
  `LaplaceTransform.analyticOnNhd_complexGammaBarnesKernel_ball_two_pi`,
  `LaplaceTransform.logGamma_eq_stirling_add_integral_gammaBarnesKernel`,
  `LaplaceTransform.logBarnesG_eq_asymptotic_add_integral_gammaBarnesKernel`.
-/

public section

namespace Papers.arxiv_2508_19095

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology BigOperators

private lemma frequently_nhdsNE_one_of_forall_Ioo {b : ℝ} (hb : 1 < b) (P : ℂ → Prop)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) b, P (t : ℂ)) :
    ∃ᶠ w in 𝓝[≠] (1 : ℂ), P w := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hV_open, h1V, hV_sub⟩ := mem_nhdsWithin.mp hU
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
  let δ : ℝ := min (ε / 2) ((b - 1) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hb))
  let t : ℝ := 1 + δ
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) b :=
    ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [min_le_right (ε / 2) ((b - 1) / 2)]⟩
  have ht_ne : (t : ℂ) ≠ 1 := fun heq ↦ by
    have h' : t = 1 := Complex.ofReal_inj.mp heq; dsimp [t] at h'; linarith
  have ht_V : (t : ℂ) ∈ V := hball (by
    rw [Metric.mem_ball, Complex.dist_eq, show (t : ℂ) - 1 = (δ : ℂ) by dsimp [t]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos))
  exact ⟨(t : ℂ), hV_sub ⟨ht_V, ht_ne⟩, h t ht_Ioo⟩

private lemma frequently_nhdsNE_one_of_forall_pos (P : ℂ → Prop)
    (h : ∀ t : ℝ, 0 < t → P (t : ℂ)) :
    ∃ᶠ w in 𝓝[≠] (1 : ℂ), P w :=
  frequently_nhdsNE_one_of_forall_Ioo one_lt_two P fun t ht ↦ h t ht.1

/-! ### 1. Complex Barnes $G$-Function Functional Equation -/

namespace AutomorphicForm

open _root_.AutomorphicForm

/-- Normalization $G(1) = 1$ for the complex Barnes $G$-function. -/
theorem barnesG_one : barnesG 1 = 1 := by simpa using (Real.ofReal_barnesG 1).symm

/-- Normalization $G(2) = 1$ for the complex Barnes $G$-function. -/
theorem barnesG_two : barnesG 2 = 1 := by simpa using (Real.ofReal_barnesG 2).symm

private lemma barnesG_add_one_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    barnesG (z + 1) = Complex.Gamma z * barnesG z := by
  have hpole : ∀ {w : ℂ}, w ∈ Complex.slitPlane → ∀ n : ℕ, w ≠ -(n : ℂ) := by
    intro w hw n; rintro rfl
    exact (Nat.cast_nonneg n).not_gt ((Complex.neg_ofReal_mem_slitPlane (x := (n : ℝ))).mp hw)
  have hf_an : AnalyticOnNhd ℂ (fun w ↦ barnesG (w + 1)) Complex.slitPlane :=
    (differentiable_barnesG.comp (differentiable_id.add_const 1)).differentiableOn.analyticOnNhd
      Complex.isOpen_slitPlane
  have hg_an : AnalyticOnNhd ℂ (fun w ↦ Complex.Gamma w * barnesG w) Complex.slitPlane :=
    (DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (Complex.differentiableAt_Gamma w (hpole hw)).differentiableWithinAt)
      Complex.isOpen_slitPlane).mul
      (differentiable_barnesG.differentiableOn.analyticOnNhd Complex.isOpen_slitPlane)
  have hfreq := frequently_nhdsNE_one_of_forall_pos
    (fun w ↦ barnesG (w + 1) = Complex.Gamma w * barnesG w) fun t ht ↦ by
      simpa [Real.ofReal_barnesG, Complex.Gamma_ofReal] using
        congrArg Complex.ofReal (Real.barnesG_add_one ht.ne')
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
    Complex.one_mem_slitPlane hfreq hz

/-- Complex functional equation $G(z + 1) = \Gamma(z) G(z)$ for all $z \in \mathbb{C}$ away from
the nonpositive integers $\{0, -1, -2, \dots\}$. -/
theorem barnesG_add_one {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    barnesG (z + 1) = Complex.Gamma z * barnesG z := by
  by_cases hslit : z ∈ Complex.slitPlane
  · exact barnesG_add_one_slitPlane hslit
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hslit
    have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hslit.2]
    have hz_re_ne : z.re ≠ 0 := fun h0 ↦ hz 0 (by rw [hz_eq, h0]; simp)
    rw [hz_eq]
    simpa [Real.ofReal_barnesG, Complex.Gamma_ofReal] using
      congrArg Complex.ofReal (Real.barnesG_add_one hz_re_ne)

end AutomorphicForm

/-! ### 2. Smooth Target Kernel `gammaBarnesKernel` and Bridge to `Real.binetKernelRem 1` -/

namespace LaplaceTransform

section GammaBarnesKernel

/-- Target profile $f(x) = \frac{\mathrm{e}^{-x}}{x^3}\bigl[\frac{1}{2}\coth(\frac{x}{2}) -
\frac{1}{x} - \frac{x}{12}\bigr]$ of `\eqref{def:f(x)}`, extended across its removable singularity
at $x = 0$ by $f(0) = -1 / 720$. -/
noncomputable def gammaBarnesKernel (x : ℝ) : ℝ :=
  if x = 0 then -(1 / 720 : ℝ)
  else Real.exp (-x) / x ^ 3 * (1 / 2 * (Real.cosh (x / 2) / Real.sinh (x / 2)) - 1 / x - x / 12)

/-- Definitional unfolding of `LaplaceTransform.gammaBarnesKernel`. -/
theorem gammaBarnesKernel_def (x : ℝ) :
    gammaBarnesKernel x =
      if x = 0 then -(1 / 720 : ℝ)
      else Real.exp (-x) / x ^ 3 *
        (1 / 2 * (Real.cosh (x / 2) / Real.sinh (x / 2)) - 1 / x - x / 12) := by
  rfl

@[simp, grind =]
theorem gammaBarnesKernel_zero : gammaBarnesKernel 0 = -(1 / 720 : ℝ) := by
  simp [gammaBarnesKernel_def]

/-- Formula for `gammaBarnesKernel x` at any nonzero real argument $x \ne 0$. -/
theorem gammaBarnesKernel_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    gammaBarnesKernel x =
      Real.exp (-x) / x ^ 3 *
        (1 / 2 * (Real.cosh (x / 2) / Real.sinh (x / 2)) - 1 / x - x / 12) := by
  simp [gammaBarnesKernel_def, hx]

/-- Formula `\eqref{def:f(x)}` for `gammaBarnesKernel x` on $x > 0$. -/
theorem gammaBarnesKernel_of_pos {x : ℝ} (hx : 0 < x) :
    gammaBarnesKernel x =
      Real.exp (-x) / x ^ 3 *
        (1 / 2 * (Real.cosh (x / 2) / Real.sinh (x / 2)) - 1 / x - x / 12) :=
  gammaBarnesKernel_of_ne_zero hx.ne'

/-- Exact algebraic bridge between `gammaBarnesKernel` and the first truncated Binet kernel
remainder `Real.binetKernelRem 1`: for every $x \ne 0$,
`gammaBarnesKernel x = Real.exp (-x) / x ^ 2 * Real.binetKernelRem 1 x`. -/
theorem gammaBarnesKernel_eq_exp_div_sq_mul_binetKernelRem {x : ℝ} (hx : x ≠ 0) :
    gammaBarnesKernel x = Real.exp (-x) / x ^ 2 * Real.binetKernelRem 1 x := by
  rw [gammaBarnesKernel_of_ne_zero hx, Real.binetKernelRem_def, Finset.sum_range_one,
    Real.binetKernel_def]
  have hber : (bernoulli (2 * (0 + 1)) : ℝ) / ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * 0) =
      1 / 12 := by simp [bernoulli_two, Nat.factorial_two]; norm_num
  have hexp_ne : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [Real.exp_eq_one_iff] using hx)
  have he2 : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsinh_eq : Real.sinh (x / 2) = (Real.exp x - 1) / (2 * Real.exp (x / 2)) := by
    rw [Real.sinh_eq]; field_simp [he2]; linear_combination hmul - hneg
  have hcosh_eq : Real.cosh (x / 2) = (Real.exp x + 1) / (2 * Real.exp (x / 2)) := by
    rw [Real.cosh_eq]; field_simp [he2]; linear_combination hmul + hneg
  rw [hber, hcosh_eq, hsinh_eq, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero he2)]
  field_simp [hx, hexp_ne]; ring

private noncomputable def binetSeriesTerm (n : ℕ) (x : ℝ) : ℝ :=
  -2 / ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 *
    (x ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2))

private noncomputable def binetSeriesSum (x : ℝ) : ℝ := ∑' n : ℕ, binetSeriesTerm n x

private lemma summable_inv_two_pi_succ_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ p) := by
  have h := ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)).mul_left
    ((1 : ℝ) / (2 * Real.pi) ^ p)
  exact h.congr fun n ↦ by rw [mul_pow]; ring

private lemma abs_binetSeriesTerm_le (n : ℕ) (x : ℝ) :
    |binetSeriesTerm n x| ≤ 2 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 4 := by
  let a : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  dsimp only [binetSeriesTerm]
  rw [abs_div, abs_neg, abs_of_pos zero_lt_two,
    abs_of_pos (mul_pos (sq_pos_of_pos ha) (by positivity))]
  exact div_le_div_of_nonneg_left zero_le_two (pow_pos ha 4)
    (by nlinarith [sq_nonneg x, sq_pos_of_pos ha])

private lemma summable_binetSeriesTerm_bound :
    Summable (fun n : ℕ ↦ (2 : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 4) := by
  simpa only [mul_one_div] using (summable_inv_two_pi_succ_pow (p := 4) (by norm_num)).mul_left 2

private lemma hasSum_binetSeriesTerm_zero :
    HasSum (fun n : ℕ ↦ binetSeriesTerm n 0) (-(1 / 720 : ℝ)) := by
  have hz4 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have hscaled := hz4.mul_left (-2 / (2 * Real.pi) ^ 4)
  rw [show -2 / (2 * Real.pi) ^ 4 * (Real.pi ^ 4 / 90) = -(1 / 720 : ℝ) by
    field_simp [Real.pi_ne_zero]; ring] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  dsimp only [binetSeriesTerm]
  rw [zero_pow two_ne_zero, zero_add, ← pow_add, mul_pow]; ring

private lemma binetSeriesSum_eq_div_sq_binetKernelRem {x : ℝ} (hx : x ≠ 0) :
    binetSeriesSum x = Real.binetKernelRem 1 x / x ^ 2 := by
  have hscaled := (Real.hasSum_neg_one_pow_mul_binetKernelRem 1 (abs_pos.mpr hx)).mul_left
    (-(1 / x ^ 2))
  have heven : Real.binetKernelRem 1 |x| = Real.binetKernelRem 1 x := by
    rcases abs_cases x with ⟨habs, _⟩ | ⟨habs, _⟩
    · rw [habs]
    · rw [habs, Real.binetKernelRem_def, Real.binetKernelRem_def, Finset.sum_range_one,
        Real.binetKernel_neg]; simp
  rw [heven, show -(1 / x ^ 2) * ((-1 : ℝ) ^ 1 * Real.binetKernelRem 1 x) =
      Real.binetKernelRem 1 x / x ^ 2 by ring] at hscaled
  refine (hscaled.congr_fun fun n ↦ ?_).tsum_eq
  dsimp only [binetSeriesTerm]; rw [sq_abs]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hden : ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 *
      (x ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2)) ≠ 0 := by positivity
  field_simp [hx2, hden]; ring

private lemma gammaBarnesKernel_eq_exp_mul_binetSeriesSum (x : ℝ) :
    gammaBarnesKernel x = Real.exp (-x) * binetSeriesSum x := by
  by_cases hx : x = 0
  · subst hx; dsimp only [binetSeriesSum]; simpa using hasSum_binetSeriesTerm_zero.tsum_eq.symm
  · rw [gammaBarnesKernel_eq_exp_div_sq_mul_binetKernelRem hx,
      binetSeriesSum_eq_div_sq_binetKernelRem hx]; ring

private lemma abs_binetSeriesSum_le (x : ℝ) : |binetSeriesSum x| ≤ 1 / 720 := by
  have hsum : Summable (fun n : ℕ ↦ binetSeriesTerm n x) :=
    Summable.of_norm_bounded summable_binetSeriesTerm_bound fun n ↦ by
      rw [Real.norm_eq_abs]; exact abs_binetSeriesTerm_le n x
  calc |binetSeriesSum x|
      ≤ ∑' n : ℕ, ‖binetSeriesTerm n x‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (2 : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 4 :=
        Summable.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_binetSeriesTerm_le n x)
          hsum.norm summable_binetSeriesTerm_bound
    _ = 1 / 720 := by
        have h := hasSum_binetSeriesTerm_zero.neg
        have heq : (fun n : ℕ ↦ -binetSeriesTerm n 0) =
            fun n : ℕ ↦ (2 : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 4 := by
          ext n; dsimp only [binetSeriesTerm]; rw [zero_pow two_ne_zero, zero_add, ← pow_add]; ring
        rw [heq, neg_neg] at h; exact h.tsum_eq

private noncomputable def complexBinetSeriesTerm (n : ℕ) (z : ℂ) : ℂ :=
  (-2 : ℂ) / ((2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 *
    (z ^ 2 + (2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2))

private lemma summable_and_differentiableOn_tsum_complexBinetSeriesTerm_add (k : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr : r < 2 * Real.pi * ((k + 1 : ℕ) : ℝ)) :
    (∀ w : ℂ, |w.im| < r → Summable (fun n : ℕ ↦ complexBinetSeriesTerm (n + k) w)) ∧
      DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, complexBinetSeriesTerm (n + k) w)
        {w : ℂ | |w.im| < r} := by
  let U : Set ℂ := {w : ℂ | |w.im| < r}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  let ck : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ)
  have hck_pos : 0 < ck := by dsimp [ck]; positivity
  let δ : ℝ := 1 - r / ck
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hck_pos).mpr hr)
  let u : ℕ → ℝ := fun n ↦ (2 / δ ^ 2) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 4
  have hu : Summable u := by
    simpa only [u, mul_one_div] using
      (summable_inv_two_pi_succ_pow (p := 4) (by norm_num)).mul_left (2 / δ ^ 2)
  have hden_bound : ∀ (n : ℕ) {w : ℂ}, w ∈ U →
      (δ * (2 * Real.pi * ((n + k + 1 : ℕ) : ℝ))) ^ 2 ≤
        ‖w ^ 2 + (2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ)) ^ 2‖ := by
    intro n w (hw : |w.im| < r)
    let a : ℝ := 2 * Real.pi * ((n + k + 1 : ℕ) : ℝ)
    have hck_le_a : ck ≤ a :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left (k + 1) n) (by positivity)
    have ha_pos : 0 < a := hck_pos.trans_le hck_le_a
    have hr_le : r ≤ (1 - δ) * a :=
      (le_mul_of_one_le_right hr0.le ((one_le_div hck_pos).mpr hck_le_a)).trans_eq
        (by dsimp [δ]; ring)
    have hfac : w ^ 2 + (2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ)) ^ 2 =
        (w - (a : ℂ) * Complex.I) * (w + (a : ℂ) * Complex.I) := by
      rw [show 2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ) = (a : ℂ) by dsimp [a]; push_cast; rfl]
      ring_nf; rw [Complex.I_sq]; ring
    have h := abs_le.mp (le_rfl : |w.im| ≤ |w.im|)
    have hm1 : δ * a ≤ ‖w - (a : ℂ) * Complex.I‖ :=
      (by linarith [h.2] : δ * a ≤ a - w.im).trans ((by
        simp [abs_of_neg (by linarith [h.2, mul_pos hδ_pos ha_pos] : w.im - a < 0)] :
          a - w.im ≤ |(w - (a : ℂ) * Complex.I).im|).trans (Complex.abs_im_le_norm _))
    have hm2 : δ * a ≤ ‖w + (a : ℂ) * Complex.I‖ :=
      (by linarith [h.1] : δ * a ≤ w.im + a).trans ((by
        simp [abs_of_pos (by linarith [h.1, mul_pos hδ_pos ha_pos] : 0 < w.im + a)] :
          w.im + a ≤ |(w + (a : ℂ) * Complex.I).im|).trans (Complex.abs_im_le_norm _))
    rw [hfac, norm_mul, sq]
    exact mul_le_mul hm1 hm2 (mul_pos hδ_pos ha_pos).le (norm_nonneg _)
  have hgC_bound : ∀ n : ℕ, ∀ w ∈ U, ‖complexBinetSeriesTerm (n + k) w‖ ≤ u n := fun n w hw ↦ by
    let a : ℝ := 2 * Real.pi * ((n + k + 1 : ℕ) : ℝ)
    let a₀ : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
    have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
    have ha₀_le_a : a₀ ≤ a := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_right n k) 1) (by positivity)
    have ha_pos : 0 < a := ha₀_pos.trans_le ha₀_le_a
    have ha_norm : ‖(2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ)) ^ 2‖ = a ^ 2 := by
      rw [show 2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ) = (a : ℂ) by dsimp [a]; push_cast; rfl,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    dsimp only [complexBinetSeriesTerm, u]
    rw [norm_div, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul, ha_norm]
    exact ((div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left (hden_bound n hw) (sq_nonneg a))).trans_eq
        (by field_simp [ha_pos.ne', hδ_pos.ne']; dsimp [a]; ring)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos ha₀_pos 4)
        (pow_le_pow_left₀ ha₀_pos.le ha₀_le_a 4))
  have hgC_diff : ∀ n : ℕ, DifferentiableOn ℂ (complexBinetSeriesTerm (n + k)) U := fun n w hw ↦ by
    let a : ℝ := 2 * Real.pi * ((n + k + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hden_ne : (2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ)) ^ 2 *
        (w ^ 2 + (2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ)) ^ 2) ≠ 0 := by
      refine mul_ne_zero ?_ fun h0 ↦ ?_
      · rw [show 2 * (Real.pi : ℂ) * ((n + k + 1 : ℕ) : ℂ) = (a : ℂ) by dsimp [a]; push_cast; rfl]
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha_pos.ne')
      · have hb := hden_bound n hw; rw [h0, norm_zero] at hb
        linarith [show 0 < (δ * a) ^ 2 by positivity]
    exact ((differentiableAt_const (-2 : ℂ)).div
      ((((differentiableAt_fun_id (x := w)).fun_pow 2).add_const _).const_mul _)
      hden_ne).differentiableWithinAt
  refine ⟨fun w hw ↦ Summable.of_norm_bounded hu fun n ↦ hgC_bound n w hw,
    (tendstoUniformlyOn_tsum_nat hu hgC_bound).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun n _ ↦ hgC_diff n) hU_open⟩

private lemma differentiableOn_tsum_complexBinetSeriesTerm_strip :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, complexBinetSeriesTerm n w)
      {w : ℂ | |w.im| < 2 * Real.pi} := by
  intro z (hz : |z.im| < 2 * Real.pi)
  let r : ℝ := (|z.im| + 2 * Real.pi) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg z.im, Real.pi_pos]
  have hr : r < 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) := by dsimp [r]; push_cast; linarith
  have hopen : IsOpen {w : ℂ | |w.im| < r} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  simpa only [add_zero] using ((summable_and_differentiableOn_tsum_complexBinetSeriesTerm_add 0
    hr0 hr).2.differentiableAt (hopen.mem_nhds (by change |z.im| < r; dsimp [r]; linarith))
    ).differentiableWithinAt

private lemma contDiff_binetSeriesSum : ContDiff ℝ ∞ binetSeriesSum := by
  let U : Set ℂ := {w : ℂ | |w.im| < 2 * Real.pi}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hSC_smooth : ContDiffOn ℝ ∞ (fun w ↦ ∑' n : ℕ, complexBinetSeriesTerm n w) U :=
    (differentiableOn_tsum_complexBinetSeriesTerm_strip.contDiffOn
      (n := ∞) hU_open).restrict_scalars ℝ
  have hcomp_eq : binetSeriesSum =
      fun x : ℝ ↦ Complex.reCLM (∑' n : ℕ, complexBinetSeriesTerm n (Complex.ofRealCLM x)) := by
    ext x; dsimp only [binetSeriesSum, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    have hterm_eq : ∀ n : ℕ, complexBinetSeriesTerm n (x : ℂ) = (binetSeriesTerm n x : ℂ) :=
      fun n ↦ by dsimp only [complexBinetSeriesTerm, binetSeriesTerm]; push_cast; rfl
    simp_rw [hterm_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hcomp_eq]
  exact Complex.reCLM.contDiff.comp
    (hSC_smooth.comp_contDiff Complex.ofRealCLM.contDiff fun x ↦ by simp [U, Real.pi_pos])

/-- `LaplaceTransform.gammaBarnesKernel` is $C^\infty$ smooth on the entire real line. -/
theorem contDiff_gammaBarnesKernel : ContDiff ℝ ∞ gammaBarnesKernel := by
  rw [funext gammaBarnesKernel_eq_exp_mul_binetSeriesSum]
  exact (Real.contDiff_exp.comp contDiff_neg).mul contDiff_binetSeriesSum

/-- `LaplaceTransform.gammaBarnesKernel` is $C^\infty$ smooth on $[0, \infty)$. -/
theorem contDiffOn_gammaBarnesKernel_Ici :
    ContDiffOn ℝ ∞ gammaBarnesKernel (Set.Ici 0) :=
  contDiff_gammaBarnesKernel.contDiffOn

/-- `LaplaceTransform.gammaBarnesKernel` is continuous on $[0, \infty)$. -/
theorem continuousOn_gammaBarnesKernel_Ici :
    ContinuousOn gammaBarnesKernel (Set.Ici 0) :=
  contDiff_gammaBarnesKernel.continuous.continuousOn

/-- `LaplaceTransform.gammaBarnesKernel` is differentiable on $(0, \infty)$. -/
theorem differentiableOn_gammaBarnesKernel_Ioi :
    DifferentiableOn ℝ gammaBarnesKernel (Set.Ioi 0) :=
  (contDiff_gammaBarnesKernel.differentiable (by simp)).differentiableOn

/-- Right-hand limit at the removable singularity $x = 0$:
$\lim_{x \to 0^+} f(x) = -1 / 720$. -/
theorem tendsto_gammaBarnesKernel_nhdsGT_zero :
    Tendsto gammaBarnesKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 720 : ℝ))) := by
  simpa only [gammaBarnesKernel_zero] using
    (contDiff_gammaBarnesKernel.continuous.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Global exponential decay bound $|f(x)| \le \frac{1}{720} \mathrm{e}^{-x}$ for all
$x \in \mathbb{R}$. -/
theorem abs_gammaBarnesKernel_le (x : ℝ) :
    |gammaBarnesKernel x| ≤ (1 / 720 : ℝ) * Real.exp (-x) := by
  rw [gammaBarnesKernel_eq_exp_mul_binetSeriesSum, abs_mul, abs_of_pos (Real.exp_pos (-x)),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_binetSeriesSum_le x) (Real.exp_pos (-x)).le

/-- Global exponential decay bound $|f'(x)| \le K \mathrm{e}^{-x}$ for the derivative of
`gammaBarnesKernel` on $\mathbb{R}$. -/
theorem exists_abs_deriv_gammaBarnesKernel_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |deriv gammaBarnesKernel x| ≤ K * Real.exp (-x) := by
  let g' : ℕ → ℝ → ℝ := fun n x ↦
    4 * x / ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 *
      (x ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ 2)
  let u : ℕ → ℝ := fun n ↦ 2 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 5
  have hu : Summable u := by
    simpa only [u, mul_one_div] using
      (summable_inv_two_pi_succ_pow (p := 5) (by norm_num)).mul_left 2
  have hg_deriv : ∀ n x, HasDerivAt (binetSeriesTerm n) (g' n x) x := fun n x ↦ by
    let a : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
    refine ((hasDerivAt_const x (-2 : ℝ)).div (hp.const_mul (a ^ 2)) (by positivity)).congr_deriv ?_
    dsimp only [g', a]; field_simp [ha_pos.ne']; ring
  have hg'_bound : ∀ n x, ‖g' n x‖ ≤ u n := fun n x ↦ by
    let a : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hden_pos : 0 < a ^ 2 * (x ^ 2 + a ^ 2) ^ 2 := by positivity
    have hnum : 4 * |x| ≤ 2 * (x ^ 2 + a ^ 2) / a := by
      rw [le_div_iff₀ ha_pos]; nlinarith [sq_nonneg (|x| - a), sq_abs x]
    change ‖4 * x / (a ^ 2 * (x ^ 2 + a ^ 2) ^ 2)‖ ≤ 2 / a ^ 5
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hden_pos]
    refine ((div_le_div_of_nonneg_right hnum hden_pos.le).trans_eq
      (show _ = 2 / (a ^ 3 * (x ^ 2 + a ^ 2)) by
        field_simp [ha_pos.ne', (show 0 < x ^ 2 + a ^ 2 by positivity).ne'])).trans ?_
    rw [show a ^ 5 = a ^ 3 * a ^ 2 by ring]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (by positivity))
  let K₀ : ℝ := ∑' n : ℕ, u n
  have hK₀_nn : 0 ≤ K₀ := tsum_nonneg fun n ↦ by dsimp [u]; positivity
  refine ⟨K₀ + 1 / 720, by positivity, fun x ↦ ?_⟩
  have hd_prod : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * binetSeriesSum t)
      (Real.exp (-x) * (-1) * binetSeriesSum x + Real.exp (-x) * ∑' n : ℕ, g' n x) x :=
    (hasDerivAt_neg x).exp.mul
      (hasDerivAt_tsum hu hg_deriv hg'_bound hasSum_binetSeriesTerm_zero.summable x)
  rw [funext gammaBarnesKernel_eq_exp_mul_binetSeriesSum, hd_prod.deriv]
  have hsum_g' : Summable (fun n : ℕ ↦ g' n x) := Summable.of_norm_bounded hu (hg'_bound · x)
  have htsum_le : |∑' n : ℕ, g' n x| ≤ K₀ := (norm_tsum_le_tsum_norm hsum_g'.norm).trans
    (Summable.tsum_le_tsum (hg'_bound · x) hsum_g'.norm hu)
  rw [show Real.exp (-x) * -1 * binetSeriesSum x + Real.exp (-x) * ∑' n : ℕ, g' n x =
      Real.exp (-x) * (-binetSeriesSum x + ∑' n : ℕ, g' n x) by ring,
    abs_mul, abs_of_pos (Real.exp_pos (-x))]
  exact (mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans_eq (by rw [abs_neg])).trans
    (add_le_add (abs_binetSeriesSum_le x) htsum_le)) (Real.exp_pos (-x)).le).trans_eq (by ring)

/-- `LaplaceTransform.gammaBarnesKernel` belongs to $L^1(0, \infty)$. -/
theorem integrableOn_gammaBarnesKernel_Ioi :
    IntegrableOn gammaBarnesKernel (Set.Ioi 0) volume := by
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (1 / 720)).mono'
    contDiff_gammaBarnesKernel.continuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, neg_one_mul]; exact abs_gammaBarnesKernel_le x

private lemma integrableOn_cexp_sub_one_pow_mul_of_exp_bound {h : ℝ → ℝ}
    (hh_cont : Continuous h) {K : ℝ} (hh_le : ∀ x : ℝ, |h x| ≤ K * Real.exp (-x))
    {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ k * (h x : ℂ))
      (Set.Ioi 0) volume := by
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(z.re * x))) (Set.Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hz).congr_fun
      (fun x _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]) measurableSet_Ioi
  refine (hpow.const_mul K).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
    Complex.sub_re, Complex.one_re, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hh_le x) (by positivity)).trans_eq ?_
  rw [show Real.exp (-(z.re - 1) * x) * x ^ k * (K * Real.exp (-x)) =
      K * (x ^ k * (Real.exp (-(z.re - 1) * x) * Real.exp (-x))) by ring, ← Real.exp_add]
  congr 3; ring

/-- For $\mathrm{Re}(z) > 0$, $x \mapsto \mathrm{e}^{-(z - 1) x} x f(x)$ is Bochner integrable on
$(0, \infty)$. -/
theorem integrableOn_mul_gammaBarnesKernel_cexp_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) * (gammaBarnesKernel x : ℂ))
      (Set.Ioi 0) volume := by
  simpa only [pow_one] using integrableOn_cexp_sub_one_pow_mul_of_exp_bound
    contDiff_gammaBarnesKernel.continuous abs_gammaBarnesKernel_le hz 1

/-- For $\mathrm{Re}(z) > 0$, $x \mapsto \mathrm{e}^{-(z - 1) x} x^2 f(x)$ is Bochner integrable
on $(0, \infty)$. -/
theorem integrableOn_sq_mul_gammaBarnesKernel_cexp_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ))
      (Set.Ioi 0) volume :=
  integrableOn_cexp_sub_one_pow_mul_of_exp_bound
    contDiff_gammaBarnesKernel.continuous abs_gammaBarnesKernel_le hz 2

/-- For $\mathrm{Re}(z) > 0$, $x \mapsto \mathrm{e}^{-(z - 1) x} x^2 f'(x)$ is Bochner integrable
on $(0, \infty)$. -/
theorem integrableOn_sq_mul_deriv_gammaBarnesKernel_cexp_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 *
        Complex.ofReal (deriv gammaBarnesKernel x))
      (Set.Ioi 0) volume := by
  obtain ⟨K, _, hK⟩ := exists_abs_deriv_gammaBarnesKernel_le
  exact integrableOn_cexp_sub_one_pow_mul_of_exp_bound
    (contDiff_gammaBarnesKernel.continuous_deriv (by simp)) hK hz 2

/-- Canonical holomorphic extension of `gammaBarnesKernel` via its partial-fraction series
$f(z) = \mathrm{e}^{-z} \sum_{n=0}^\infty \frac{-2}{(2\pi(n+1))^2 (z^2 + (2\pi(n+1))^2)}$. -/
noncomputable def complexGammaBarnesKernel (z : ℂ) : ℂ :=
  Complex.exp (-z) * ∑' n : ℕ,
    (-2 : ℂ) / ((2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 *
      (z ^ 2 + (2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2))

/-- Definitional unfolding of `LaplaceTransform.complexGammaBarnesKernel`. -/
theorem complexGammaBarnesKernel_def (z : ℂ) :
    complexGammaBarnesKernel z =
      Complex.exp (-z) * ∑' n : ℕ,
        (-2 : ℂ) / ((2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 *
          (z ^ 2 + (2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2)) := by
  rfl

/-- On the real axis, `complexGammaBarnesKernel` agrees with `gammaBarnesKernel`. -/
@[simp, grind =]
theorem complexGammaBarnesKernel_ofReal (x : ℝ) :
    complexGammaBarnesKernel (x : ℂ) = (gammaBarnesKernel x : ℂ) := by
  rw [complexGammaBarnesKernel_def, gammaBarnesKernel_eq_exp_mul_binetSeriesSum,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  congr 1; dsimp only [binetSeriesSum]; rw [Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by dsimp only [binetSeriesTerm]; push_cast; rfl

/-- Value of `complexGammaBarnesKernel` at the removable singularity $z = 0$. -/
@[simp, grind =]
theorem complexGammaBarnesKernel_zero : complexGammaBarnesKernel 0 = -(1 / 720 : ℂ) := by
  simpa using complexGammaBarnesKernel_ofReal 0

/-- Closed-form hyperbolic cotangent representation of `complexGammaBarnesKernel` on
$(0, \infty)$. -/
theorem complexGammaBarnesKernel_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    complexGammaBarnesKernel (x : ℂ) =
      Complex.exp (-(x : ℂ)) / (x : ℂ) ^ 3 *
        (1 / 2 * (Complex.cosh ((x : ℂ) / 2) / Complex.sinh ((x : ℂ) / 2)) -
          1 / (x : ℂ) - (x : ℂ) / 12) := by
  rw [complexGammaBarnesKernel_ofReal, gammaBarnesKernel_of_pos hx]
  push_cast [Complex.ofReal_exp, Complex.ofReal_cosh, Complex.ofReal_sinh]; rfl

/-- `complexGammaBarnesKernel` is complex analytic on neighborhoods of the maximal open disk
`Metric.ball 0 (2 * Real.pi)` around the origin. -/
theorem analyticOnNhd_complexGammaBarnesKernel_ball_two_pi :
    AnalyticOnNhd ℂ complexGammaBarnesKernel (Metric.ball 0 (2 * Real.pi)) := by
  have hsub : Metric.ball (0 : ℂ) (2 * Real.pi) ⊆ {w : ℂ | |w.im| < 2 * Real.pi} :=
    fun w hw ↦ (Complex.abs_im_le_norm w).trans_lt (by simpa using hw)
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  rw [funext complexGammaBarnesKernel_def]
  exact (Complex.differentiable_exp.comp differentiable_neg).differentiableOn.mul
    (differentiableOn_tsum_complexBinetSeriesTerm_strip.mono hsub)

/-- On the punctured open disk $\{z \in \mathbb{C} : |z| < 2\pi, z \ne 0\}$,
`complexGammaBarnesKernel` agrees with the closed-form hyperbolic cotangent expression
$\frac{\mathrm{e}^{-z}}{z^3}\bigl[\frac{1}{2}\coth(\frac{z}{2}) - \frac{1}{z} -
\frac{z}{12}\bigr]$. -/
theorem complexGammaBarnesKernel_eq_coth_of_mem_ball {z : ℂ}
    (hz : z ∈ Metric.ball 0 (2 * Real.pi)) (hz0 : z ≠ 0) :
    complexGammaBarnesKernel z =
      Complex.exp (-z) / z ^ 3 *
        (1 / 2 * (Complex.cosh (z / 2) / Complex.sinh (z / 2)) - 1 / z - z / 12) := by
  have hsinh_ne : Complex.sinh (z / 2) ≠ 0 := fun h0 ↦ by
    have hexp_eq : Complex.exp (z / 2) = Complex.exp (-(z / 2)) :=
      sub_eq_zero.mp (by rw [← Complex.two_sinh, h0, mul_zero])
    have hexp1 : Complex.exp z = 1 := by
      rw [show z = z / 2 + z / 2 by ring, Complex.exp_add]
      nth_rw 1 [hexp_eq]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
      exact_mod_cast Int.one_le_abs fun hm0 ↦ hz0 (by simp [hm, hm0])
    have hnorm : 2 * Real.pi ≤ ‖z‖ := by
      rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_intCast,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
      nlinarith [Real.pi_pos]
    exact hnorm.not_gt (by simpa using hz)
  let B : Set ℂ := Metric.ball 0 (2 * Real.pi)
  let L : ℂ → ℂ := fun w ↦ w ^ 4 * Complex.sinh (w / 2) * complexGammaBarnesKernel w
  let R : ℂ → ℂ := fun w ↦ Complex.exp (-w) *
    (1 / 2 * w * Complex.cosh (w / 2) - Complex.sinh (w / 2) - w ^ 2 / 12 * Complex.sinh (w / 2))
  have hsh : Differentiable ℂ (fun w : ℂ ↦ Complex.sinh (w / 2)) :=
    Complex.differentiable_sinh.comp (differentiable_id.div_const 2)
  have hch : Differentiable ℂ (fun w : ℂ ↦ Complex.cosh (w / 2)) :=
    Complex.differentiable_cosh.comp (differentiable_id.div_const 2)
  have hL_an : AnalyticOnNhd ℂ L B :=
    (((differentiable_id.pow 4).mul hsh).differentiableOn.analyticOnNhd Metric.isOpen_ball).mul
      analyticOnNhd_complexGammaBarnesKernel_ball_two_pi
  have hR_an : AnalyticOnNhd ℂ R B :=
    ((Complex.differentiable_exp.comp differentiable_neg).mul
      ((((differentiable_const (1 / 2 : ℂ)).mul differentiable_id).mul hch).sub hsh |>.sub
        (((differentiable_id.pow 2).div_const 12).mul hsh))).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have h1B : (1 : ℂ) ∈ B := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith [Real.two_le_pi]
  have hfreq := frequently_nhdsNE_one_of_forall_pos (fun w ↦ L w = R w) fun t ht ↦ by
    have hpos : 0 < Real.sinh (t / 2) := by
      rw [Real.sinh_eq]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) zero_lt_two
    have htsinh : Complex.sinh ((t : ℂ) / 2) ≠ 0 := by
      rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    dsimp only [L, R]; rw [complexGammaBarnesKernel_ofReal_of_pos ht]; field_simp [ht0, htsinh]
  have heq : L z = R z := hL_an.eqOn_of_preconnected_of_frequently_eq hR_an
    (convex_ball 0 (2 * Real.pi)).isPreconnected h1B hfreq hz
  have htarget : z ^ 4 * Complex.sinh (z / 2) *
      (Complex.exp (-z) / z ^ 3 *
        (1 / 2 * (Complex.cosh (z / 2) / Complex.sinh (z / 2)) - 1 / z - z / 12)) = R z := by
    dsimp only [R]; field_simp [hz0, hsinh_ne]
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hz0) hsinh_ne) (heq.trans htarget.symm)

/-- No complex-analytic function on the open disk `Metric.ball 0 (4 * Real.pi)` agrees with
`gammaBarnesKernel` on $(0, 2\pi)$, because the pole at $z = 2\pi\mathrm{i}$ lies inside
$|z| < 4\pi$. -/
theorem not_exists_analyticOnNhd_ball_four_pi_extending_gammaBarnesKernel_Ioo :
    ¬ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (4 * Real.pi)) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), H (x : ℂ) = (gammaBarnesKernel x : ℂ) := by
  rintro ⟨H, hH_an, hext⟩
  let B₂ : Set ℂ := Metric.ball 0 (2 * Real.pi)
  have h1B₂ : (1 : ℂ) ∈ B₂ := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith [Real.two_le_pi]
  have hEq : EqOn H complexGammaBarnesKernel B₂ :=
    (hH_an.mono (Metric.ball_subset_ball (by linarith [Real.pi_pos]))
      ).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_complexGammaBarnesKernel_ball_two_pi
      (convex_ball 0 (2 * Real.pi)).isPreconnected h1B₂
      (frequently_nhdsNE_one_of_forall_Ioo (by linarith [Real.two_le_pi]) _ fun t ht ↦
        (hext t ht).trans (complexGammaBarnesKernel_ofReal t).symm)
  let zstar : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hzstar_norm : ‖zstar‖ = 2 * Real.pi := by
    dsimp only [zstar]; rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hzstar_B4 : zstar ∈ Metric.ball (0 : ℂ) (4 * Real.pi) := by
    rw [Metric.mem_ball, dist_zero_right, hzstar_norm]; linarith [Real.pi_pos]
  have hzstar_ne : zstar ≠ 0 := fun h0 ↦ by
    have hn := hzstar_norm; rw [h0, norm_zero] at hn; linarith [Real.pi_pos]
  let zk : ℕ → ℂ := fun k ↦ ((2 * Real.pi - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hinv (k : ℕ) : 0 < (1 : ℝ) / ((k : ℝ) + 1) ∧ (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
  have hzk_norm (k : ℕ) : ‖zk k‖ = 2 * Real.pi - 1 / ((k : ℝ) + 1) := by
    dsimp only [zk]; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith [(hinv k).2, Real.two_le_pi])]
  have hzk_B2 (k : ℕ) : zk k ∈ B₂ := by
    rw [Metric.mem_ball, dist_zero_right, hzk_norm k]; linarith [(hinv k).1]
  have hzk_ne (k : ℕ) : zk k - zstar ≠ 0 := by
    rw [show zk k - zstar = ((-1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I by
      dsimp [zk, zstar]; push_cast; ring]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (by positivity)))
      Complex.I_ne_zero
  have hzk_tend : Tendsto zk atTop (𝓝 zstar) := by
    have hr : Tendsto (fun k : ℕ ↦ 2 * Real.pi - 1 / ((k : ℝ) + 1)) atTop (𝓝 (2 * Real.pi)) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const Complex.I
  have hlim_lhs : Tendsto (fun k : ℕ ↦ (zk k - zstar) * H (zk k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, zero_mul] using
      (hzk_tend.sub_const zstar).mul ((hH_an zstar hzstar_B4).continuousAt.tendsto.comp hzk_tend)
  obtain ⟨htail_sum, htail_diff⟩ := summable_and_differentiableOn_tsum_complexBinetSeriesTerm_add 1
    (r := 3 * Real.pi) (by positivity) (by push_cast; linarith [Real.pi_pos])
  let tail : ℂ → ℂ := fun w ↦ ∑' n : ℕ, complexBinetSeriesTerm (n + 1) w
  have htail_cont : ContinuousAt tail zstar := htail_diff.continuousOn.continuousAt
    ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
      (by change |zstar.im| < 3 * Real.pi; linarith [Complex.abs_im_le_norm zstar, hzstar_norm,
        Real.pi_pos]))
  let Lstar : ℂ := Complex.exp (-zstar) * ((-2 : ℂ) / ((2 * (Real.pi : ℂ)) ^ 2 * (zstar + zstar)))
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hden_ne : (2 * (Real.pi : ℂ)) ^ 2 * (zstar + zstar) ≠ 0 :=
    mul_ne_zero h2pi_ne (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hzstar_ne)
  have hLstar_ne : Lstar ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (by norm_num) hden_ne)
  have hlim_first : Tendsto (fun k : ℕ ↦
      Complex.exp (-zk k) * ((-2 : ℂ) / ((2 * (Real.pi : ℂ)) ^ 2 * (zk k + zstar))))
      atTop (𝓝 Lstar) := by
    simpa only [Function.comp_def, Pi.div_apply] using
      (Complex.continuous_exp.continuousAt.tendsto.comp hzk_tend.neg).mul
        (tendsto_const_nhds.div ((hzk_tend.add_const zstar).const_mul _) hden_ne)
  have hlim_tail : Tendsto (fun k : ℕ ↦ (zk k - zstar) * Complex.exp (-zk k) * tail (zk k))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, zero_mul] using
      ((hzk_tend.sub_const zstar).mul
        (Complex.continuous_exp.continuousAt.tendsto.comp hzk_tend.neg)).mul
        (htail_cont.tendsto.comp hzk_tend)
  have hsum_tend : Tendsto (fun k : ℕ ↦
      Complex.exp (-zk k) * ((-2 : ℂ) / ((2 * (Real.pi : ℂ)) ^ 2 * (zk k + zstar))) +
        (zk k - zstar) * Complex.exp (-zk k) * tail (zk k)) atTop (𝓝 Lstar) := by
    simpa only [add_zero] using hlim_first.add hlim_tail
  have hlim_rhs : Tendsto (fun k : ℕ ↦ (zk k - zstar) * H (zk k)) atTop (𝓝 Lstar) := by
    refine hsum_tend.congr fun k ↦ ?_
    rw [hEq (hzk_B2 k), complexGammaBarnesKernel_def]
    have hzk_im : |(zk k).im| < 3 * Real.pi :=
      (Complex.abs_im_le_norm (zk k)).trans_lt (by linarith [hzk_norm k, (hinv k).1, Real.pi_pos])
    have hsplit : (∑' n : ℕ,
        (-2 : ℂ) / ((2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 *
          ((zk k) ^ 2 + (2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2))) =
        complexBinetSeriesTerm 0 (zk k) + tail (zk k) :=
      tsum_eq_zero_add' (htail_sum (zk k) hzk_im)
    rw [hsplit]
    have hfac0 : (zk k) ^ 2 + (2 * (Real.pi : ℂ) * ((0 + 1 : ℕ) : ℂ)) ^ 2 =
        (zk k - zstar) * (zk k + zstar) := by
      dsimp only [zstar]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hterm0 : (zk k - zstar) * complexBinetSeriesTerm 0 (zk k) =
        (-2 : ℂ) / ((2 * (Real.pi : ℂ)) ^ 2 * (zk k + zstar)) := by
      dsimp only [complexBinetSeriesTerm]; rw [hfac0]; push_cast; rw [mul_one]
      by_cases hsum0 : zk k + zstar = 0
      · simp [hsum0]
      · field_simp [hzk_ne k, h2pi_ne, hsum0]
    linear_combination Complex.exp (-zk k) * hterm0.symm
  exact hLstar_ne (tendsto_nhds_unique hlim_rhs hlim_lhs)

/-- No complex-analytic function on the open disk `Metric.ball 0 (4 * Real.pi)` agrees with
`gammaBarnesKernel` on $(0, \infty)$. -/
theorem not_exists_analyticOnNhd_ball_four_pi_extending_gammaBarnesKernel :
    ¬ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (4 * Real.pi)) ∧
      ∀ x : ℝ, 0 < x → H (x : ℂ) = (gammaBarnesKernel x : ℂ) := by
  rintro ⟨H, hH, hext⟩
  exact not_exists_analyticOnNhd_ball_four_pi_extending_gammaBarnesKernel_Ioo
    ⟨H, hH, fun x hx ↦ hext x hx.1⟩

/-- Dominated differentiation of Laplace integrals $w \mapsto \int_0^\infty \mathrm{e}^{-w x}
\psi(x)\,\mathrm{d}x$ on $\mathrm{Re}(w) > 0$ for continuous bounded amplitudes $\psi$. -/
theorem hasDerivAt_integral_cexp_neg_mul_of_bound {ψ : ℝ → ℂ}
    (hψ_cont : Continuous ψ) {A : ℝ} (hA : ∀ x : ℝ, 0 ≤ x → ‖ψ x‖ ≤ A)
    {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w₀ * (x : ℂ)) * ((x : ℂ) * ψ x))
        (Set.Ioi 0) volume ∧
      HasDerivAt (fun w : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * ψ x)
        (-∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w₀ * (x : ℂ)) * ((x : ℂ) * ψ x)) w₀ := by
  let s : Set ℂ := {w : ℂ | w₀.re / 2 < w.re}
  have hs : s ∈ 𝓝 w₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hw₀)
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℂ → ℝ → ℂ := fun w x ↦ Complex.exp (-w * (x : ℂ)) * ψ x
  let F' : ℂ → ℝ → ℂ := fun w x ↦ -(Complex.exp (-w * (x : ℂ)) * ((x : ℂ) * ψ x))
  let bound : ℝ → ℝ := fun x ↦ A * (x * Real.exp (-(w₀.re / 2 * x)))
  have hF_int : Integrable (F w₀) μ := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw₀) 0).const_mul A).mono'
      (Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    dsimp only [F]; rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm]
    exact mul_le_mul_of_nonneg_right (hA x hx.le) (Real.exp_pos _).le
  have hbound_int : Integrable bound μ :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) zero_lt_two (half_pos hw₀)).congr_fun
      (fun x _ ↦ by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one])
      measurableSet_Ioi).const_mul A
  have h_bound : ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F' w x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) w (hw : w₀.re / 2 < w.re)
    dsimp only [F', bound]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
      Complex.norm_real, Real.norm_of_nonneg hx.le]
    exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith : -w.re * x ≤ -(w₀.re / 2) * x))
      (mul_le_mul_of_nonneg_left (hA x hx.le) hx.le) (by positivity) (Real.exp_pos _).le).trans_eq
      (by rw [show -(w₀.re / 2) * x = -(w₀.re / 2 * x) by ring]; ring)
  have h_diff : ∀ᵐ x ∂μ, ∀ w ∈ s, HasDerivAt (F · x) (F' w x) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ w _
    have hlin : HasDerivAt (fun u : ℂ ↦ -u * (x : ℂ)) (-(x : ℂ)) w := by
      simpa using (hasDerivAt_id' w).neg.mul_const (x : ℂ)
    exact (hlin.cexp.mul_const (ψ x)).congr_deriv (by dsimp only [F']; ring)
  obtain ⟨hint', hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop))
    hF_int (Continuous.aestronglyMeasurable (by dsimp [F']; fun_prop)) h_bound hbound_int h_diff
  refine ⟨hint'.neg.congr (Eventually.of_forall fun x ↦ by
    dsimp only [Pi.neg_apply, F']; rw [neg_neg]), ?_⟩
  rwa [show (∫ x, F' w₀ x ∂μ) =
      -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w₀ * (x : ℂ)) * ((x : ℂ) * ψ x) from
      integral_neg _] at hderiv

end GammaBarnesKernel

/-! ### 3. Exact Complex Binet-Type Integral Representations on $\mathrm{Re}(z) > 0$ -/

section BinetRepresentations

private lemma abs_sq_mul_exp_mul_gammaBarnesKernel_le (x : ℝ) (hx : 0 ≤ x) :
    |x ^ 2 * Real.exp x * gammaBarnesKernel x| ≤ 1 / 12 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [gammaBarnesKernel_eq_exp_div_sq_mul_binetKernelRem hx_pos.ne']
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show x ^ 2 * Real.exp x * (Real.exp (-x) / x ^ 2 * Real.binetKernelRem 1 x) =
        Real.binetKernelRem 1 x by
        field_simp [hx2]; linear_combination Real.binetKernelRem 1 x * hexp,
      Real.binetKernelRem_def, Finset.sum_range_one]
    have hber : (bernoulli (2 * (0 + 1)) : ℝ) / ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * 0) =
        1 / 12 := by simp [bernoulli_two, Nat.factorial_two]; norm_num
    rw [hber, abs_le]
    exact ⟨by linarith [Real.binetKernel_pos hx_pos], by linarith [Real.binetKernel_le hx_pos]⟩

private lemma abs_mul_exp_mul_gammaBarnesKernel_le (x : ℝ) (hx : 0 ≤ x) :
    |x * Real.exp x * gammaBarnesKernel x| ≤ 1 / 12 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [gammaBarnesKernel_eq_exp_mul_binetSeriesSum]
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show x * Real.exp x * (Real.exp (-x) * binetSeriesSum x) = x * binetSeriesSum x by
        linear_combination (x * binetSeriesSum x) * hexp, abs_mul, abs_of_nonneg hx]
    exact (mul_le_mul hx1 (abs_binetSeriesSum_le x) (abs_nonneg _) zero_le_one).trans (by norm_num)
  · have hx_pos : 0 < x := zero_lt_one.trans hx1
    rw [show x * Real.exp x * gammaBarnesKernel x =
        (x ^ 2 * Real.exp x * gammaBarnesKernel x) / x by field_simp [hx_pos.ne'],
      abs_div, abs_of_pos hx_pos]
    exact (div_le_div₀ (by norm_num) (abs_sq_mul_exp_mul_gammaBarnesKernel_le x hx)
      zero_lt_one hx1.le).trans_eq (by norm_num)

private lemma differentiableOn_integral_pow_mul_gammaBarnesKernel (k : ℕ) (hk : k = 1 ∨ k = 2) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ k * (gammaBarnesKernel x : ℂ))
      {z : ℂ | 0 < z.re} := by
  let ψ : ℝ → ℂ := fun x ↦ ((x ^ k * Real.exp x * gammaBarnesKernel x : ℝ) : ℂ)
  have hψ_bdd : ∀ x ∈ Set.Ici (0 : ℝ), ‖ψ x‖ ≤ 1 / 12 := fun x hx ↦ by
    dsimp only [ψ]; rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hk with rfl | rfl
    · simpa [pow_one] using abs_mul_exp_mul_gammaBarnesKernel_le x hx
    · exact abs_sq_mul_exp_mul_gammaBarnesKernel_le x hx
  refine (TauCeti.differentiableOn_integral_mul_cexp_neg_mul (f := ψ) (M := 1 / 12) hψ_bdd).congr
    fun z _ ↦ ?_
  rw [integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  dsimp only [ψ]; push_cast
  rw [← show Complex.exp (-z * (x : ℂ)) * Complex.exp (x : ℂ) =
      Complex.exp (-(z - 1) * (x : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]
  ring

private lemma real_log_Gamma_eq_stirling_add_integral {w : ℝ} (hw : 0 < w) :
    Real.log (Real.Gamma w) =
      (w - 1 / 2) * Real.log w - w + 1 / 2 * Real.log (2 * Real.pi) + 1 / (12 * w) +
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(w - 1) * x) * x ^ 2 * gammaBarnesKernel x := by
  have hbinet := Real.log_Gamma_eq_binetMu hw
  have hrem := Real.binetMu_sub_sum_eq_integral_binetKernelRem hw 1
  rw [Finset.sum_range_one, show (bernoulli (2 * (0 + 1)) : ℝ) /
      (2 * (((0 : ℕ) : ℝ) + 1) * (2 * ((0 : ℕ) : ℝ) + 1) * w ^ (2 * 0 + 1)) = 1 / (12 * w) by
    simp [bernoulli_two]; ring] at hrem
  have hint_eq : (∫ x in Set.Ioi (0 : ℝ), Real.binetKernelRem 1 x * Real.exp (-w * x)) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(w - 1) * x) * x ^ 2 * gammaBarnesKernel x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [gammaBarnesKernel_eq_exp_div_sq_mul_binetKernelRem hx.ne',
      ← show Real.exp (-(w - 1) * x) * Real.exp (-x) = Real.exp (-w * x) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [pow_ne_zero 2 hx.ne']
  linarith

/-- Exact complex Binet-type integral representation of `TauCeti.logGamma z` on the open right
half-plane $\mathrm{Re}(z) > 0$. -/
theorem logGamma_eq_stirling_add_integral_gammaBarnesKernel {z : ℂ} (hz : 0 < z.re) :
    TauCeti.logGamma z =
      (z - 1 / 2) * Complex.log z - z + 1 / 2 * (Real.log (2 * Real.pi) : ℂ) + 1 / (12 * z) +
        ∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ) := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  let rhs : ℂ → ℂ := fun w ↦
    (w - 1 / 2) * Complex.log w - w + 1 / 2 * (Real.log (2 * Real.pi) : ℂ) + 1 / (12 * w) +
      ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(w - 1) * (x : ℂ)) * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ)
  have hlhs_an : AnalyticOnNhd ℂ TauCeti.logGamma Ω :=
    (TauCeti.differentiableOn_logGamma.mono fun _ hw ↦ Or.inl hw).analyticOnNhd hΩ_open
  have hrhs_an : AnalyticOnNhd ℂ rhs Ω := by
    refine DifferentiableOn.analyticOnNhd
      (DifferentiableOn.add ?_ (differentiableOn_integral_pow_mul_gammaBarnesKernel 2 (Or.inr rfl)))
      hΩ_open
    intro w (hw : 0 < w.re)
    exact (((((differentiableAt_id.sub (differentiableAt_const _)).mul
      (differentiableAt_id.clog (Or.inl hw))).sub differentiableAt_id).add
        (differentiableAt_const _)).add
        ((differentiableAt_const _).div (differentiableAt_id.const_mul _)
          (mul_ne_zero (by norm_num) fun h ↦ by simp [h] at hw))).differentiableWithinAt
  have hfreq := frequently_nhdsNE_one_of_forall_pos (fun w ↦ TauCeti.logGamma w = rhs w)
    fun t ht ↦ by
      rw [TauCeti.logGamma_ofReal ht, real_log_Gamma_eq_stirling_add_integral ht]
      dsimp only [rhs]; push_cast; rw [Complex.ofReal_log ht.le]; congr 1
      change Complex.ofRealLI (∫ x in Set.Ioi (0 : ℝ), _) = _
      rw [← Complex.ofRealLI.integral_comp_comm]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [Complex.ofRealLI_apply, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
        push_cast; rfl
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [Ω] : (1 : ℂ) ∈ Ω) hfreq hz

private lemma hasDerivAt_real_barnes_integral_I {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(v - 1) * x) * x * gammaBarnesKernel x)
      (-(∫ x in Set.Ioi (0 : ℝ), Real.exp (-(u - 1) * x) * x ^ 2 * gammaBarnesKernel x)) u := by
  let ψ : ℝ → ℂ := fun x ↦ ((x * Real.exp x * gammaBarnesKernel x : ℝ) : ℂ)
  have hψ_cont : Continuous ψ := Complex.continuous_ofReal.comp
    ((continuous_id.mul Real.continuous_exp).mul contDiff_gammaBarnesKernel.continuous)
  have hψ_bdd : ∀ x : ℝ, 0 ≤ x → ‖ψ x‖ ≤ 1 / 12 := fun x hx ↦ by
    dsimp only [ψ]; rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_mul_exp_mul_gammaBarnesKernel_le x hx
  have hC := (hasDerivAt_integral_cexp_neg_mul_of_bound hψ_cont hψ_bdd
    (w₀ := (u : ℂ)) (by simpa using hu)).2
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hC.comp_ofReal
  have hre_int (v : ℝ) (k : ℕ) :
      (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(v : ℂ) * (x : ℂ)) * ((x : ℂ) ^ k * ψ x)).re =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(v - 1) * x) * x ^ (k + 1) * gammaBarnesKernel x := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(v : ℂ) * (x : ℂ)) * ((x : ℂ) ^ k * ψ x)) =
        ∫ x in Set.Ioi (0 : ℝ),
          Complex.ofRealLI (Real.exp (-(v - 1) * x) * x ^ (k + 1) * gammaBarnesKernel x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [ψ]; rw [Complex.ofRealLI_apply]; push_cast
      rw [← show Complex.exp (-(v : ℂ) * (x : ℂ)) * Complex.exp (x : ℂ) =
          Complex.exp (-((v : ℂ) - 1) * (x : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]
      ring
    rw [hcongr, Complex.ofRealLI.integral_comp_comm, Complex.ofRealLI_apply, Complex.ofReal_re]
  refine (hreal.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_deriv ?_
  · simpa only [Function.comp_apply, Complex.reCLM_apply, pow_zero, one_mul, zero_add, pow_one]
      using (hre_int v 0).symm
  · simpa only [Complex.reCLM_apply, Complex.neg_re, neg_inj, pow_one] using hre_int u 1

private lemma integrableOn_real_pow_mul_gammaBarnesKernel {R : ℝ} (hR : 0 < R) (k : ℕ)
    (hk : k = 1 ∨ k = 2) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(R - 1) * x) * x ^ k * gammaBarnesKernel x)
      (Set.Ioi 0) volume := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0).const_mul (1 / 12)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow k)).mul contDiff_gammaBarnesKernel.continuous).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, show Real.exp (-(R - 1) * x) = Real.exp x * Real.exp (-R * x) by
      rw [← Real.exp_add]; congr 1; ring,
    show Real.exp x * Real.exp (-R * x) * x ^ k * gammaBarnesKernel x =
      (x ^ k * Real.exp x * gammaBarnesKernel x) * Real.exp (-R * x) by ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases hk with rfl | rfl
  · simpa [pow_one] using abs_mul_exp_mul_gammaBarnesKernel_le x hx.le
  · exact abs_sq_mul_exp_mul_gammaBarnesKernel_le x hx.le

private lemma real_log_barnesG_eq_asymptotic_add_integral {w : ℝ} (hw : 0 < w) :
    Real.log (Real.barnesG w) =
      (w ^ 2 / 2 - w + 5 / 12) * Real.log w - 3 / 4 * w ^ 2 +
        1 / 2 * Real.log (2 * Real.pi) * (w - 1) + w + 1 / 12 -
        Real.log Real.glaisherKinkelinConstant - 1 / (12 * w) +
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(w - 1) * x) *
          (x * gammaBarnesKernel x + (w - 1) * x ^ 2 * gammaBarnesKernel x) := by
  let SΓ : ℝ → ℝ := fun u ↦
    (u - 1 / 2) * Real.log u - u + 1 / 2 * Real.log (2 * Real.pi) + 1 / (12 * u)
  let SG : ℝ → ℝ := fun u ↦
    (u ^ 2 / 2 - u + 5 / 12) * Real.log u - 3 / 4 * u ^ 2 +
      1 / 2 * Real.log (2 * Real.pi) * (u - 1) + u + 1 / 12 -
      Real.log Real.glaisherKinkelinConstant - 1 / (12 * u)
  let I : ℝ → ℝ := fun u ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(u - 1) * x) * x * gammaBarnesKernel x
  let J : ℝ → ℝ := fun u ↦
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(u - 1) * x) * x ^ 2 * gammaBarnesKernel x
  let D : ℝ → ℝ := fun u ↦ Real.log (Real.barnesG u) - (SG u + I u + (u - 1) * J u)
  have hD_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt D 0 u := fun {u} hu ↦ by
    have hu_ne : u ≠ 0 := hu.ne'
    have hnp : ∀ m : ℕ, u ≠ -(m : ℝ) := fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hLG : HasDerivAt (fun v : ℝ ↦ Real.log (Real.barnesG v))
        (Real.log (2 * Real.pi) / 2 - 1 / 2 - (u - 1) + (u - 1) * Real.digamma u) u :=
      (((Real.hasDerivAt_log_barnesG_add_one (x := u - 1) (by linarith)).comp u
        ((hasDerivAt_id' u).sub_const 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by dsimp; rw [sub_add_cancel])).congr_deriv
        (by rw [sub_add_cancel]; ring)
    have hSΓ : HasDerivAt SΓ (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2)) u :=
      (((((hasDerivAt_id' u).sub_const (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hu_ne)).sub
        (hasDerivAt_id' u)).add (hasDerivAt_const u _)).add
        ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id' u).const_mul 12)
          (mul_ne_zero (by norm_num) hu_ne)) |>.congr_deriv (by field_simp [hu_ne]; ring)
    have hJ_deriv :
        HasDerivAt J (Real.digamma u - (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2))) u :=
      ((Real.hasDerivAt_log_Gamma hnp).fun_sub hSΓ).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hu) fun v (hv : 0 < v) ↦ by
          have hv_eq := real_log_Gamma_eq_stirling_add_integral hv
          dsimp only [J, SΓ, Function.comp_apply]; linarith)
    have hpoly1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2 - v + 5 / 12) (u - 1) u :=
      ((((hasDerivAt_pow 2 u).div_const 2).sub (hasDerivAt_id' u)).add
        (hasDerivAt_const u _)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v : ℝ ↦ (3 / 4 : ℝ) * v ^ 2) ((3 / 2 : ℝ) * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun v : ℝ ↦ (1 / 2 * Real.log (2 * Real.pi)) * (v - 1))
        (1 / 2 * Real.log (2 * Real.pi)) u := by
      simpa using ((hasDerivAt_id' u).sub_const (1 : ℝ)).const_mul (1 / 2 * Real.log (2 * Real.pi))
    have hSG : HasDerivAt SG ((u - 1) * Real.log u - u + 1 / 2 * Real.log (2 * Real.pi) +
        5 / (12 * u) + 1 / (12 * u ^ 2)) u :=
      (((((((hpoly1.mul (Real.hasDerivAt_log hu_ne)).sub h2).add h3).add (hasDerivAt_id' u)).add
        (hasDerivAt_const u _)).sub (hasDerivAt_const u _)).sub
        ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id' u).const_mul 12)
          (mul_ne_zero (by norm_num) hu_ne))).congr_deriv (by field_simp [hu_ne]; ring)
    refine (hLG.sub ((hSG.add (hasDerivAt_real_barnes_integral_I hu)).add
      (((hasDerivAt_id' u).sub_const 1).mul hJ_deriv))).congr_deriv ?_
    change Real.log (2 * Real.pi) / 2 - 1 / 2 - (u - 1) + (u - 1) * Real.digamma u -
        (((u - 1) * Real.log u - u + 1 / 2 * Real.log (2 * Real.pi) +
            5 / (12 * u) + 1 / (12 * u ^ 2) + -J u) +
          (1 * J u + (u - 1) *
            (Real.digamma u - (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2))))) = 0
    field_simp [hu_ne]; ring
  have hD_const : ∀ {R : ℝ}, w ≤ R → D R = D w := fun {R} hR ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hD_deriv (hw.trans_le ((uIcc_of_le hR) ▸ hu).1)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc; linarith
  have hlim_asymp : Tendsto (fun R : ℝ ↦ Real.log (Real.barnesG R) - SG R) atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun R : ℝ ↦ Real.log (Real.barnesG R) - (SG R + 1 / (12 * R)))
        atTop (𝓝 0) :=
      ((Real.isBigO_log_barnesG_add_sub 0).trans_tendsto tendsto_inv_atTop_zero).congr fun R ↦ by
        dsimp only [SG]; rw [add_zero, Real.zetaPrimeNegOne_eq_one_twelfth_sub_log]; ring
    have hlim2 : Tendsto (fun R : ℝ ↦ 1 / (12 * R)) atTop (𝓝 0) := by
      simpa [one_div, mul_inv_rev] using tendsto_inv_atTop_zero.mul_const (12 : ℝ)⁻¹
    simpa only [zero_add] using (hlim1.add hlim2).congr fun R ↦ by ring
  have hlim_I : Tendsto I atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ (1 / 12 : ℝ) / R) ?_
      (by simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (1 / 12 : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hintI : IntegrableOn (fun x : ℝ ↦ Real.exp (-(R - 1) * x) * x * gammaBarnesKernel x)
        (Set.Ioi 0) volume := by
      simpa only [pow_one] using integrableOn_real_pow_mul_gammaBarnesKernel hR 1 (Or.inl rfl)
    refine ((norm_integral_le_integral_norm _).trans (integral_mono_ae hintI.norm
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0).const_mul (1 / 12)) ?_)).trans_eq
      (show _ = (1 / 12 : ℝ) / R by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hR) 0]; simp; ring)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, show Real.exp (-(R - 1) * x) = Real.exp x * Real.exp (-R * x) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp x * Real.exp (-R * x) * x * gammaBarnesKernel x =
        (x * Real.exp x * gammaBarnesKernel x) * Real.exp (-R * x) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr; exact abs_mul_exp_mul_gammaBarnesKernel_le x hx.le
  have hlim_uJ : Tendsto (fun R : ℝ ↦ (R - 1) * J R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ R⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hstirl := Real.abs_log_Gamma_sub_stirling_sum_le hR_pos 1
    have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]; norm_num
    rw [Finset.sum_range_one, show (bernoulli (2 * (0 + 1)) : ℝ) /
        (2 * (((0 : ℕ) : ℝ) + 1) * (2 * ((0 : ℕ) : ℝ) + 1) * R ^ (2 * 0 + 1)) = 1 / (12 * R) by
          simp [bernoulli_two]; ring,
      show |(bernoulli (2 * (1 + 1)) : ℝ)| /
        (2 * (((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) * R ^ (2 * 1 + 1)) =
        1 / (360 * R ^ 3) by simp only [Nat.reduceAdd, Nat.reduceMul, hb4]; norm_num; ring,
      ← show J R = Real.log (Real.Gamma R) -
        ((R - 1 / 2) * Real.log R - R + Real.log (2 * Real.pi) / 2 + 1 / (12 * R)) by
          have h := real_log_Gamma_eq_stirling_add_integral hR_pos; dsimp only [J]; linarith]
      at hstirl
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hR1)]
    refine (mul_le_mul (by linarith) hstirl (abs_nonneg _) hR_pos.le).trans ?_
    rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) hR_pos]
    nlinarith [sq_nonneg R]
  have hDw0 : D w = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop w).mono fun R hR ↦ (hD_const hR).symm))
    (by simpa using ((hlim_asymp.sub hlim_I).sub hlim_uJ).congr fun R ↦ by dsimp [D]; ring)
  have hcomb : I w + (w - 1) * J w = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(w - 1) * x) *
      (x * gammaBarnesKernel x + (w - 1) * x ^ 2 * gammaBarnesKernel x) := by
    have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(w - 1) * x) * x * gammaBarnesKernel x)
        (Set.Ioi 0) volume := by
      simpa only [pow_one] using integrableOn_real_pow_mul_gammaBarnesKernel hw 1 (Or.inl rfl)
    have hint2 := integrableOn_real_pow_mul_gammaBarnesKernel hw 2 (Or.inr rfl)
    dsimp only [I, J]; rw [← integral_const_mul, ← integral_add hint1 (hint2.const_mul (w - 1))]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  dsimp only [D, SG] at hDw0; linarith

/-- Exact complex Binet-type integral representation of `Complex.logBarnesG z` on
$\mathrm{Re}(z) > 0$. -/
theorem logBarnesG_eq_asymptotic_add_integral_gammaBarnesKernel {z : ℂ} (hz : 0 < z.re) :
    Complex.logBarnesG z =
      (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - 3 / 4 * z ^ 2 +
        1 / 2 * (Real.log (2 * Real.pi) : ℂ) * (z - 1) + z + 1 / 12 -
        (Real.log Real.glaisherKinkelinConstant : ℂ) - 1 / (12 * z) +
        ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) *
          ((x : ℂ) * (gammaBarnesKernel x : ℂ) +
            (z - 1) * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ)) := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  let SG_C : ℂ → ℂ := fun w ↦
    (w ^ 2 / 2 - w + 5 / 12) * Complex.log w - 3 / 4 * w ^ 2 +
      1 / 2 * (Real.log (2 * Real.pi) : ℂ) * (w - 1) + w + 1 / 12 -
      (Real.log Real.glaisherKinkelinConstant : ℂ) - 1 / (12 * w)
  let rhs : ℂ → ℂ := fun w ↦ SG_C w + ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(w - 1) * (x : ℂ)) *
    ((x : ℂ) * (gammaBarnesKernel x : ℂ) + (w - 1) * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ))
  have hlhs_an : AnalyticOnNhd ℂ Complex.logBarnesG Ω :=
    (Complex.differentiableOn_logBarnesG.mono fun _ hw ↦ Or.inl hw).analyticOnNhd hΩ_open
  have hrhs_an : AnalyticOnNhd ℂ rhs Ω := by
    refine DifferentiableOn.analyticOnNhd ?_ hΩ_open
    have hSG_diff : DifferentiableOn ℂ SG_C Ω := fun w (hw : 0 < w.re) ↦
      (((((((((((differentiableAt_fun_id.pow 2).div_const 2).sub differentiableAt_fun_id).add
        (differentiableAt_const _)).mul (differentiableAt_fun_id.clog (Or.inl hw))).sub
        ((differentiableAt_const _).mul (differentiableAt_fun_id.pow 2))).add
        ((differentiableAt_const _).mul
          (differentiableAt_fun_id.sub (differentiableAt_const _)))).add
        differentiableAt_fun_id).add (differentiableAt_const _)).sub
        (differentiableAt_const _)).sub
        ((differentiableAt_const _).div (differentiableAt_fun_id.const_mul _)
          (mul_ne_zero (by norm_num) fun h ↦ by simp [h] at hw))).differentiableWithinAt
    refine (hSG_diff.add ((differentiableOn_integral_pow_mul_gammaBarnesKernel 1 (Or.inl rfl)).add
      ((differentiable_id.sub_const 1).differentiableOn.mul
        (differentiableOn_integral_pow_mul_gammaBarnesKernel 2 (Or.inr rfl))))).congr
      fun w (hw : 0 < w.re) ↦ ?_
    dsimp only [rhs, Pi.add_apply, Pi.mul_apply, id_eq]; congr 1; simp only [pow_one]
    rw [← integral_const_mul, ← integral_add (integrableOn_mul_gammaBarnesKernel_cexp_Ioi hw)
      ((integrableOn_sq_mul_gammaBarnesKernel_cexp_Ioi hw).const_mul (w - 1))]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hfreq := frequently_nhdsNE_one_of_forall_pos (fun w ↦ Complex.logBarnesG w = rhs w)
    fun t ht ↦ by
      rw [Complex.logBarnesG_ofReal ht, real_log_barnesG_eq_asymptotic_add_integral ht]
      dsimp only [rhs, SG_C]; push_cast; rw [Complex.ofReal_log ht.le]; congr 1
      change Complex.ofRealLI (∫ x in Set.Ioi (0 : ℝ), _) = _
      rw [← Complex.ofRealLI.integral_comp_comm]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [Complex.ofRealLI_apply, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; rfl
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [Ω] : (1 : ℂ) ∈ Ω) hfreq hz

end BinetRepresentations

end LaplaceTransform

end Papers.arxiv_2508_19095

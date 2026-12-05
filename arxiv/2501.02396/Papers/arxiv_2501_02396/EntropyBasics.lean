module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.Defs

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Basic Properties of Relative Entropy and Boundary Divergence (Sections 3–4)

This module formalizes the foundational analytic and variational properties of the entropy
generator $\varphi(x) = x \ln x$ and its inverse derivative $\psi(y) = e^{y - 1}$ from Sections 3–4
of Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in the
exponential Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`):

1. **Analytic properties of $\varphi(x) = x \ln x$ and $\psi(y) = e^{y - 1}$**: lower bound
   $\varphi(x) \ge -e^{-1}$ attained at $x = e^{-1}$, strict convexity on $[0, \infty)$,
   differentiability $\varphi'(x) = \ln x + 1$ for $x > 0$, inverse-derivative identities
   $\psi(\ln x + 1) = x$ and $\ln \psi(y) + 1 = y$, and tangent/secant convexity bounds.
2. **Kullback–Leibler divergence and relative entropy bridge**: for a probability measure $P$
   and $Q = Z \cdot P$ with $Z \in \mathcal{Z}_\varphi$, $D_{\mathrm{KL}}(Q \| P) =
   \mathrm{ofReal}(\mathbb{E}_P[\varphi(Z)])$ and $I(Q, P) = \mathbb{E}_P[\varphi(Z)]$.
3. **Log-plus integrability bound**: for $Z, \tilde{Z} \in \mathcal{Z}_\varphi$,
   $\mathbb{E}[Z \ln^+ \tilde{Z}] \le \mathbb{E}[\varphi(Z)] + \mathbb{E}[\varphi(\tilde{Z})] +
   2e^{-1} < \infty$.
4. **Directional derivative and boundary divergence (Lemma 4.1)**: right-hand derivative
   $F'_0 = \mathbb{E}[Z \ln \tilde{Z}] - \mathbb{E}[\varphi(\tilde{Z})]$ along convex
   interpolations $t \mapsto t Z + (1 - t)\tilde{Z}$, and strict entropy decrease when $Z_0$
   vanishes on a set of positive probability.
5. **Strict positivity of a global minimizer (Lemma 4.2)**: if $\widehat{J}^o =
   \mathbb{E}[\varphi(Z^o)]$ for $Z^o \in \mathcal{Z}_\varphi$ and $\mathcal{Z}^e \cap
   \mathcal{Z}_\varphi \ne \emptyset$, then $Z^o \in \mathcal{Z}^e$ and $\widehat{J}^o = J^o$.

## Main declarations

* `Papers.«arxiv-2501.02396».neg_exp_neg_one_le_entropyPhi`
* `Papers.«arxiv-2501.02396».strictConvexOn_entropyPhi`
* `Papers.«arxiv-2501.02396».hasDerivAt_entropyPhi`
* `Papers.«arxiv-2501.02396».klDiv_withDensity_eq`
* `Papers.«arxiv-2501.02396».relativeEntropy_withDensity_eq`
* `Papers.«arxiv-2501.02396».integrable_mul_log_pos_of_mem_finiteEntropy`
* `Papers.«arxiv-2501.02396».integral_mul_log_pos_le`
* `Papers.«arxiv-2501.02396».hasDerivWithinAt_entropyInterp`
* `Papers.«arxiv-2501.02396».not_ae_pos_not_isMin_entropy`
* `Papers.«arxiv-2501.02396».ae_pos_of_isMin_entropy`

## Source correspondence

* Section 3 (lines 263–264) in `Sonin_03.01.2025.tex`: `klDiv_withDensity_eq`,
  `relativeEntropy_withDensity_eq`.
* Section 4 (lines 281–283) in `Sonin_03.01.2025.tex`: `neg_exp_neg_one_le_entropyPhi`,
  `strictConvexOn_entropyPhi`, `hasDerivAt_entropyPhi`, `entropyPsi_log_add_one`,
  `log_entropyPsi_add_one`.
* Section 4 (lines 291–295) in `Sonin_03.01.2025.tex`:
  `integrable_mul_log_pos_of_mem_finiteEntropy`, `integral_mul_log_pos_le`.
* Section 4, Lemma 4.1 (lines 297–298) in `Sonin_03.01.2025.tex`:
  `hasDerivWithinAt_entropyInterp`, `not_ae_pos_not_isMin_entropy`.
* Section 4, Lemma 4.2 (lines 312–314) in `Sonin_03.01.2025.tex`: `ae_pos_of_isMin_entropy`.

## Formalization Notes

* On line 295 of `Sonin_03.01.2025.tex`, the bound
  $\mathbb{E} Z \ln^+ \tilde{Z} \le \mathbb{E}\varphi(Z) + \mathbb{E}\varphi(\tilde{Z})$ omits the
  additive constant $2e^{-1}$ already derived on line 293 (for example, $Z = \tilde{Z} = e^{-1}$
  gives $0$ on the left and $-2e^{-1}$ without the constant). `integral_mul_log_pos_le`
  formalizes the valid bound with $+ 2e^{-1}$.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Analytic Properties of $\varphi(x) = x \ln x$ and $\psi(y) = e^{y - 1}$ -/

/-- Minimum value $\varphi(e^{-1}) = -e^{-1}$ of $\varphi(x) = x \ln x$. -/
theorem entropyPhi_exp_neg_one : entropyPhi (Real.exp (-1)) = -Real.exp (-1) := by
  simp [entropyPhi_apply, Real.log_exp]

/-- Global lower bound $\varphi(x) \ge -e^{-1}$ for all $x \ge 0$. -/
theorem neg_exp_neg_one_le_entropyPhi {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ entropyPhi x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.exp_nonneg]
  · have hlog : Real.log (Real.exp (-1) / x) ≤ Real.exp (-1) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos _) hx_pos)
    rw [Real.log_div (Real.exp_ne_zero _) hx_pos.ne', Real.log_exp] at hlog
    have h1 : -Real.log x ≤ Real.exp (-1) / x := by linarith
    have h2 : -Real.log x * x ≤ Real.exp (-1) := (le_div_iff₀ hx_pos).mp h1
    simp only [entropyPhi_apply]
    linarith

/-- Strict convexity of $\varphi(x) = x \ln x$ on $[0, \infty)$. -/
theorem strictConvexOn_entropyPhi : StrictConvexOn ℝ (Ici (0 : ℝ)) entropyPhi :=
  Real.strictConvexOn_mul_log

/-- Convexity of $\varphi(x) = x \ln x$ on $[0, \infty)$. -/
theorem convexOn_entropyPhi : ConvexOn ℝ (Ici (0 : ℝ)) entropyPhi :=
  strictConvexOn_entropyPhi.convexOn

/-- Continuity of $\varphi(x) = x \ln x$ on $\mathbb{R}$. -/
theorem continuous_entropyPhi : Continuous entropyPhi :=
  Real.continuous_mul_log

/-- Measurability of $\varphi(x) = x \ln x$. -/
theorem measurable_entropyPhi : Measurable entropyPhi :=
  continuous_entropyPhi.measurable

/-- Derivative $\varphi'(x) = \ln x + 1$ for $x > 0$. -/
theorem hasDerivAt_entropyPhi {x : ℝ} (hx : 0 < x) :
    HasDerivAt entropyPhi (Real.log x + 1) x :=
  Real.hasDerivAt_mul_log hx.ne'

/-- Strict positivity $\psi(y) = e^{y - 1} > 0$. -/
theorem entropyPsi_pos (y : ℝ) : 0 < entropyPsi y :=
  Real.exp_pos _

/-- Left inverse identity $\psi(\ln x + 1) = x$ for $x > 0$. -/
theorem entropyPsi_log_add_one {x : ℝ} (hx : 0 < x) :
    entropyPsi (Real.log x + 1) = x := by
  simp [entropyPsi_apply, Real.exp_log hx]

/-- Right inverse identity $\ln \psi(y) + 1 = y$ for all $y \in \mathbb{R}$. -/
theorem log_entropyPsi_add_one (y : ℝ) :
    Real.log (entropyPsi y) + 1 = y := by
  simp [entropyPsi_apply, Real.log_exp]

/-- Tangent supporting-line inequality $\varphi(a) + (\ln a + 1)(b - a) \le \varphi(b)$ for
$a > 0$ and $b \ge 0$. -/
lemma entropyPhi_add_deriv_mul_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    entropyPhi a + (Real.log a + 1) * (b - a) ≤ entropyPhi b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [entropyPhi_apply, Real.log_zero, mul_zero, zero_sub]
    linarith
  · have hlog : Real.log (a / b) ≤ a / b - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha hb_pos)
    rw [Real.log_div ha.ne' hb_pos.ne'] at hlog
    have hmul : (Real.log a - Real.log b) * b ≤ (a / b - 1) * b :=
      mul_le_mul_of_nonneg_right hlog hb
    have hdiv_eq : (a / b - 1) * b = a - b := by field_simp [hb_pos.ne']
    have hnonneg : 0 ≤ (Real.log b - Real.log a) * b - (b - a) := by linarith
    calc entropyPhi a + (Real.log a + 1) * (b - a)
        = b * Real.log b - ((Real.log b - Real.log a) * b - (b - a)) := by
            simp only [entropyPhi_apply]; ring
      _ ≤ entropyPhi b := by
            simp only [entropyPhi_apply]; exact sub_le_self _ hnonneg

/-- Two-point Jensen convexity inequality for $\varphi(x) = x \ln x$ on $[0, \infty)$. -/
lemma entropyPhi_interp_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    entropyPhi (t * a + (1 - t) * b) ≤ t * entropyPhi a + (1 - t) * entropyPhi b := by
  have h := convexOn_entropyPhi.2 ha hb ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  simpa [smul_eq_mul] using h

/-- Monotonicity of secant slopes $t \mapsto (\varphi(t a + (1 - t) b) - \varphi(b)) / t$ on
$(0, 1]$ for $a, b \ge 0$. -/
lemma entropyPhi_slope_mono {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    (entropyPhi (s * a + (1 - s) * b) - entropyPhi b) / s ≤
      (entropyPhi (t * a + (1 - t) * b) - entropyPhi b) / t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · let g : ℝ → ℝ := fun r ↦ entropyPhi (r * a + (1 - r) * b)
    have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
      refine ⟨convex_Icc 0 1, fun x hx y hy u v hu hv huv ↦ ?_⟩
      have hx_mem : x * a + (1 - x) * b ∈ Ici (0 : ℝ) :=
        add_nonneg (mul_nonneg hx.1 ha) (mul_nonneg (sub_nonneg.mpr hx.2) hb)
      have hy_mem : y * a + (1 - y) * b ∈ Ici (0 : ℝ) :=
        add_nonneg (mul_nonneg hy.1 ha) (mul_nonneg (sub_nonneg.mpr hy.2) hb)
      have hlin : (u * x + v * y) * a + (1 - (u * x + v * y)) * b =
          u * (x * a + (1 - x) * b) + v * (y * a + (1 - y) * b) := by
        calc (u * x + v * y) * a + (1 - (u * x + v * y)) * b
            = (u * x + v * y) * a + ((u + v) - (u * x + v * y)) * b := by rw [huv]
          _ = u * (x * a + (1 - x) * b) + v * (y * a + (1 - y) * b) := by ring
      simpa [g, smul_eq_mul, hlin] using convexOn_entropyPhi.2 hx_mem hy_mem hu hv huv
    have hsec := hg_conv.secant_mono_aux2 (left_mem_Icc.mpr zero_le_one)
      ⟨hs.le.trans hlt.le, ht⟩ hs hlt
    simpa [g, sub_zero] using hsec

private lemma entropyPhi_deriv_le_slope {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (Real.log b + 1) * (a - b) ≤
      (entropyPhi (t * a + (1 - t) * b) - entropyPhi b) / t := by
  have h1 := entropyPhi_add_deriv_mul_sub_le hb
    (add_nonneg (mul_nonneg ht0.le ha) (mul_nonneg (sub_nonneg.mpr ht1) hb.le))
  have hdiff : t * a + (1 - t) * b - b = t * (a - b) := by ring
  rw [hdiff] at h1
  rw [le_div_iff₀ ht0]
  linarith

/-! ### 2. Kullback–Leibler Divergence and Relative Entropy Bridge (Section 3) -/

/-- Kullback–Leibler divergence $D_{\mathrm{KL}}(Q \| P) =
\mathrm{ofReal}(\mathbb{E}_P[\varphi(Z)])$ for $Q = Z \cdot P$ with
$Z \in \mathcal{Z}_\varphi$. -/
theorem klDiv_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {Q : Measure Ω}
    (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) (hZ_int : Integrable Z P)
    (hZ_one : ∫ ω, Z ω ∂P = 1) (hPhi_int : Integrable (fun ω ↦ entropyPhi (Z ω)) P)
    (hQ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) :
    InformationTheory.klDiv Q P = ENNReal.ofReal (∫ ω, entropyPhi (Z ω) ∂P) := by
  subst hQ
  have hQ_prob : IsProbabilityMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nonneg, hZ_one, ENNReal.ofReal_one]⟩
  have hQP : P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) ≪ P :=
    withDensity_absolutelyContinuous P _
  have hrn : ((P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))).rnDeriv P) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (Z ω) :=
    Measure.rnDeriv_withDensity₀ P hZ_int.aemeasurable.ennreal_ofReal
  have hklFun_ae : (fun ω ↦ InformationTheory.klFun
      (((P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))).rnDeriv P ω).toReal)) =ᵐ[P]
      fun ω ↦ entropyPhi (Z ω) + 1 - Z ω := by
    filter_upwards [hrn, hZ_nonneg] with ω hω hω0
    rw [hω, ENNReal.toReal_ofReal hω0, InformationTheory.klFun_apply, entropyPhi_apply]
  have hrhs_int : Integrable (fun ω ↦ entropyPhi (Z ω) + 1 - Z ω) P :=
    (hPhi_int.add (integrable_const (1 : ℝ))).sub hZ_int
  have hklFun_int : Integrable (fun ω ↦ InformationTheory.klFun
      (((P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))).rnDeriv P ω).toReal)) P :=
    hrhs_int.congr hklFun_ae.symm
  have hllr_int : Integrable
      (MeasureTheory.llr (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) P)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hQP).mp hklFun_int
  rw [InformationTheory.klDiv_eq_integral_klFun, ite_eq_left ⟨hQP, hllr_int⟩,
    integral_congr_ae hklFun_ae,
    integral_sub (f := fun ω ↦ entropyPhi (Z ω) + 1) (g := Z)
      (hPhi_int.add (integrable_const (1 : ℝ))) hZ_int,
    integral_add (f := fun ω ↦ entropyPhi (Z ω)) (g := fun _ ↦ (1 : ℝ))
      hPhi_int (integrable_const (1 : ℝ)),
    integral_const, smul_eq_mul, probReal_univ, one_mul, hZ_one, add_sub_cancel_right]

/-- Relative entropy $I(Q, P) = \mathbb{E}_P[\varphi(Z)]$ for $Q = Z \cdot P$ with
$Z \in \mathcal{Z}_\varphi$. -/
theorem relativeEntropy_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {Q : Measure Ω}
    (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) (hZ_int : Integrable Z P)
    (hZ_one : ∫ ω, Z ω ∂P = 1) (hPhi_int : Integrable (fun ω ↦ entropyPhi (Z ω)) P)
    (hQ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) :
    relativeEntropy Q P = ∫ ω, entropyPhi (Z ω) ∂P := by
  have h_nonneg : 0 ≤ ∫ ω, entropyPhi (Z ω) ∂P := by
    have hae : 0 ≤ᵐ[P] fun ω ↦ entropyPhi (Z ω) + 1 - Z ω := by
      filter_upwards [hZ_nonneg] with ω h0
      simpa [InformationTheory.klFun_apply, entropyPhi_apply] using
        InformationTheory.klFun_nonneg h0
    have hint := integral_nonneg_of_ae hae
    rw [integral_sub (f := fun ω ↦ entropyPhi (Z ω) + 1) (g := Z)
        (hPhi_int.add (integrable_const (1 : ℝ))) hZ_int,
      integral_add (f := fun ω ↦ entropyPhi (Z ω)) (g := fun _ ↦ (1 : ℝ))
        hPhi_int (integrable_const (1 : ℝ)),
      integral_const, smul_eq_mul, probReal_univ, one_mul, hZ_one, add_sub_cancel_right] at hint
    exact hint
  rw [relativeEntropy_def, klDiv_withDensity_eq hZ_nonneg hZ_int hZ_one hPhi_int hQ,
    ENNReal.toReal_ofReal h_nonneg]

/-! ### 3. Log-Plus Integrability Bound (Section 4, lines 291–295) -/

private lemma mul_log_max_one_nonneg {x y : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * Real.log (max 1 y) :=
  mul_nonneg hx (Real.log_nonneg (le_max_left 1 y))

private lemma mul_log_max_one_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * Real.log (max 1 y) ≤ entropyPhi x + entropyPhi y + 2 * Real.exp (-1) := by
  have hφx : 0 ≤ entropyPhi x + Real.exp (-1) := by linarith [neg_exp_neg_one_le_entropyPhi hx]
  have hφy : 0 ≤ entropyPhi y + Real.exp (-1) := by linarith [neg_exp_neg_one_le_entropyPhi hy]
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  simp only [entropyPhi_apply] at hφx hφy ⊢
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [max_eq_left hy1, Real.log_one, mul_zero]
    linarith
  · rw [max_eq_right hy1.le]
    rcases le_or_gt x y with hxy | hyx
    · have h1 : x * Real.log y ≤ y * Real.log y :=
        mul_le_mul_of_nonneg_right hxy (Real.log_nonneg hy1.le)
      linarith
    · have hlog : Real.log y ≤ Real.log x := Real.log_le_log (zero_lt_one.trans hy1) hyx.le
      have h1 : x * Real.log y ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlog hx
      linarith

/-- For $Z, \tilde{Z} \in \mathcal{Z}_\varphi$, $Z \ln^+ \tilde{Z} = Z \ln(\max(1, \tilde{Z}))$
is integrable under $P$. -/
theorem integrable_mul_log_pos_of_mem_finiteEntropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z Z_tilde : Ω → ℝ}
    (hZ : Z ∈ finiteEntropyDensitySet P Zset)
    (hZ_tilde : Z_tilde ∈ finiteEntropyDensitySet P Zset) :
    Integrable (fun ω ↦ Z ω * Real.log (max 1 (Z_tilde ω))) P := by
  rcases hZset.2.2 Z hZ.1 with ⟨hZ_meas, hZ_nn, _⟩
  rcases hZset.2.2 Z_tilde hZ_tilde.1 with ⟨hZt_meas, hZt_nn, _⟩
  have hdom_int : Integrable (fun ω ↦ entropyPhi (Z ω) + entropyPhi (Z_tilde ω) +
      2 * Real.exp (-1)) P :=
    (hZ.2.add hZ_tilde.2).add (integrable_const _)
  have hmeas : AEStronglyMeasurable (fun ω ↦ Z ω * Real.log (max 1 (Z_tilde ω))) P := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 * Real.log (max 1 p.2)) := by
      refine continuous_fst.mul (Real.continuousOn_log.comp_continuous ?_ ?_)
      · exact continuous_const.max continuous_snd
      · intro p
        exact (zero_lt_one.trans_le (le_max_left 1 p.2)).ne'
    exact hcont.comp_aestronglyMeasurable (hZ_meas.prodMk hZt_meas)
  refine hdom_int.mono' hmeas ?_
  filter_upwards [hZ_nn, hZt_nn] with ω hω1 hω2
  rw [Real.norm_of_nonneg (mul_log_max_one_nonneg hω1)]
  exact mul_log_max_one_le hω1 hω2

/-- Log-plus integral bound $\mathbb{E}[Z \ln^+ \tilde{Z}] \le \mathbb{E}[\varphi(Z)] +
\mathbb{E}[\varphi(\tilde{Z})] + 2e^{-1}$ for $Z, \tilde{Z} \in \mathcal{Z}_\varphi$. -/
theorem integral_mul_log_pos_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z Z_tilde : Ω → ℝ}
    (hZ : Z ∈ finiteEntropyDensitySet P Zset)
    (hZ_tilde : Z_tilde ∈ finiteEntropyDensitySet P Zset) :
    ∫ ω, Z ω * Real.log (max 1 (Z_tilde ω)) ∂P ≤
      ∫ ω, entropyPhi (Z ω) ∂P + ∫ ω, entropyPhi (Z_tilde ω) ∂P + 2 * Real.exp (-1) := by
  rcases hZset.2.2 Z hZ.1 with ⟨_, hZ_nn, _⟩
  rcases hZset.2.2 Z_tilde hZ_tilde.1 with ⟨_, hZt_nn, _⟩
  have hdom_int : Integrable (fun ω ↦ entropyPhi (Z ω) + entropyPhi (Z_tilde ω) +
      2 * Real.exp (-1)) P :=
    (hZ.2.add hZ_tilde.2).add (integrable_const _)
  have hle : ∫ ω, Z ω * Real.log (max 1 (Z_tilde ω)) ∂P ≤
      ∫ ω, (entropyPhi (Z ω) + entropyPhi (Z_tilde ω) + 2 * Real.exp (-1)) ∂P := by
    refine integral_mono_ae
      (integrable_mul_log_pos_of_mem_finiteEntropy hZset hZ hZ_tilde) hdom_int ?_
    filter_upwards [hZ_nn, hZt_nn] with ω hω1 hω2
    exact mul_log_max_one_le hω1 hω2
  rw [integral_add (f := fun ω ↦ entropyPhi (Z ω) + entropyPhi (Z_tilde ω))
      (g := fun _ ↦ 2 * Real.exp (-1)) (hZ.2.add hZ_tilde.2) (integrable_const _),
    integral_add (f := fun ω ↦ entropyPhi (Z ω)) (g := fun ω ↦ entropyPhi (Z_tilde ω))
      hZ.2 hZ_tilde.2,
    integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
  exact hle

/-! ### 4. Lemma 4.1: Directional Derivative and Boundary Divergence (lines 297–298) -/

/-- Every density $Z \in \mathcal{Z}$ in a probability density family is $P$-integrable. -/
lemma integrable_of_mem_probDensitySet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Zset : Set (Ω → ℝ)} (hZset : IsProbDensitySet P Zset)
    {Z : Ω → ℝ} (hZ : Z ∈ Zset) : Integrable Z P := by
  rcases hZset.2.2 Z hZ with ⟨_, _, hZ_one⟩
  exact Integrable.of_integral_ne_zero (by rw [hZ_one]; exact one_ne_zero)

/-- Convex combinations $t Z + (1 - t) \tilde{Z}$ ($t \in [0, 1]$) of finite-entropy densities
have integrable $\varphi(t Z + (1 - t) \tilde{Z})$. -/
lemma integrable_entropyPhi_interp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z Z_tilde : Ω → ℝ}
    (hZ : Z ∈ finiteEntropyDensitySet P Zset)
    (hZ_tilde : Z_tilde ∈ finiteEntropyDensitySet P Zset)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Integrable (fun ω ↦ entropyPhi (t * Z ω + (1 - t) * Z_tilde ω)) P := by
  rcases hZset.2.2 Z hZ.1 with ⟨hZ_meas, hZ_nn, _⟩
  rcases hZset.2.2 Z_tilde hZ_tilde.1 with ⟨hZt_meas, hZt_nn, _⟩
  have hdom : Integrable (fun ω ↦ max (Real.exp (-1))
      (|t * entropyPhi (Z ω) + (1 - t) * entropyPhi (Z_tilde ω)|)) P :=
    (integrable_const _).sup ((hZ.2.const_mul t).add (hZ_tilde.2.const_mul (1 - t))).norm
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ entropyPhi (t * Z ω + (1 - t) * Z_tilde ω)) P :=
    continuous_entropyPhi.comp_aestronglyMeasurable
      ((hZ_meas.const_mul t).add (hZt_meas.const_mul (1 - t)))
  refine hdom.mono' hmeas ?_
  filter_upwards [hZ_nn, hZt_nn] with ω hω1 hω2
  have hnn : 0 ≤ t * Z ω + (1 - t) * Z_tilde ω :=
    add_nonneg (mul_nonneg ht0 hω1) (mul_nonneg (sub_nonneg.mpr ht1) hω2)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_exp_neg_one_le_entropyPhi hnn,
      le_max_left (Real.exp (-1)) (|t * entropyPhi (Z ω) + (1 - t) * entropyPhi (Z_tilde ω)|)]
  · exact (entropyPhi_interp_le hω1 hω2 ht0 ht1).trans
      ((le_abs_self _).trans (le_max_right _ _))

/-- Convex combinations $t Z + (1 - t) \tilde{Z}$ ($t \in [0, 1]$) preserve membership in
$\mathcal{Z}_\varphi$. -/
lemma convexCombo_mem_finiteEntropyDensitySet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z Z_tilde : Ω → ℝ}
    (hZ : Z ∈ finiteEntropyDensitySet P Zset)
    (hZ_tilde : Z_tilde ∈ finiteEntropyDensitySet P Zset)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun ω ↦ t * Z ω + (1 - t) * Z_tilde ω) ∈ finiteEntropyDensitySet P Zset :=
  ⟨hZset.2.1 hZ.1 hZ_tilde.1 ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1),
    integrable_entropyPhi_interp hZset hZ hZ_tilde ht0 ht1⟩

/-- Pointwise limit of secant slopes $(\varphi(t_n a + (1 - t_n) b) - \varphi(b)) / t_n$ as
$t_n \downarrow 0$ for $b > 0$. -/
lemma tendsto_slope_entropyPhi_interp {a b : ℝ} (hb : 0 < b)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (ht_lim : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ (entropyPhi (t n * a + (1 - t n) * b) - entropyPhi b) / t n)
      atTop (𝓝 (a - b + a * Real.log b - entropyPhi b)) := by
  let φ_ab : ℝ → ℝ := fun r ↦ entropyPhi (r * a + (1 - r) * b)
  have haff : HasDerivAt (fun r : ℝ ↦ r * a + (1 - r) * b) (a - b) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).mul_const a).add
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const b)).congr_deriv ?_
    ring
  have hb' : 0 < 0 * a + (1 - 0) * b := by simpa using hb
  have hcomp : HasDerivAt φ_ab ((Real.log b + 1) * (a - b)) 0 := by
    simpa only [φ_ab, Function.comp_def, zero_mul, sub_zero, one_mul, zero_add] using
      (hasDerivAt_entropyPhi hb').comp (0 : ℝ) haff
  have hsl : Tendsto (slope φ_ab 0) (𝓝[≠] 0) (𝓝 ((Real.log b + 1) * (a - b))) :=
    hasDerivAt_iff_tendsto_slope.mp hcomp
  have ht_nhds : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
      (Eventually.of_forall fun n ↦ (ht_pos n).ne')
  have hlin : (Real.log b + 1) * (a - b) = a - b + a * Real.log b - entropyPhi b := by
    simp only [entropyPhi_apply]
    ring
  rw [hlin] at hsl
  exact (hsl.comp ht_nhds).congr fun n ↦ by simp [φ_ab, slope_def_field, div_eq_inv_mul]

/-- Right-hand derivative $F'_0 = \mathbb{E}[Z \ln \tilde{Z}] - \mathbb{E}[\varphi(\tilde{Z})]$
of $F(t) = \mathbb{E}[\varphi(t Z + (1 - t)\tilde{Z})]$ at $t = 0$. -/
theorem hasDerivWithinAt_entropyInterp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z Z_tilde : Ω → ℝ}
    (hZ : Z ∈ finiteEntropyDensitySet P Zset)
    (hZ_tilde : Z_tilde ∈ finiteEntropyDensitySet P Zset)
    (hZ_tilde_pos : Z_tilde ∈ equivDensitySet P Zset)
    (hint : Integrable (fun ω ↦ Z ω * Real.log (Z_tilde ω)) P) :
    HasDerivWithinAt
      (fun t : ℝ ↦ ∫ ω, entropyPhi (t * Z ω + (1 - t) * Z_tilde ω) ∂P)
      (∫ ω, Z ω * Real.log (Z_tilde ω) ∂P - ∫ ω, entropyPhi (Z_tilde ω) ∂P)
      (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff_s : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff_s, tendsto_iff_seq_tendsto]
  intro t ht_lim
  rcases hZset.2.2 Z hZ.1 with ⟨hZ_meas, hZ_nn, hZ_one⟩
  rcases hZset.2.2 Z_tilde hZ_tilde.1 with ⟨hZt_meas, hZt_nn, hZt_one⟩
  have hZ_int := integrable_of_mem_probDensitySet hZset hZ.1
  have hZt_int := integrable_of_mem_probDensitySet hZset hZ_tilde.1
  have ht_pos_ev : ∀ᶠ n in atTop, 0 < t n := eventually_mem_of_tendsto_nhdsWithin ht_lim
  have ht_lim0 : Tendsto t atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin ht_lim
  let t' : ℕ → ℝ := fun n ↦ if 0 < t n then min (t n) 1 else 1 / ((n : ℝ) + 2)
  have ht'_pos : ∀ n, 0 < t' n := fun n ↦ by
    dsimp [t']
    split_ifs with h
    · exact lt_min h zero_lt_one
    · positivity
  have ht'_le1 : ∀ n, t' n ≤ 1 := fun n ↦ by
    dsimp [t']
    split_ifs
    · exact min_le_right _ _
    · rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have ht'_lim : Tendsto t' atTop (𝓝 0) := by
    have hev : t' =ᶠ[atTop] fun n ↦ min (t n) 1 := by
      filter_upwards [ht_pos_ev] with n hn
      simp [t', hn]
    have hmin0 : Tendsto (fun n ↦ min (t n) 1) atTop (𝓝 0) := by
      simpa using ht_lim0.min (tendsto_const_nhds (x := (1 : ℝ)))
    exact hmin0.congr' hev.symm
  let g : ℕ → Ω → ℝ := fun n ω ↦
    (entropyPhi (t' n * Z ω + (1 - t' n) * Z_tilde ω) - entropyPhi (Z_tilde ω)) / t' n
  let glim : Ω → ℝ := fun ω ↦
    Z ω - Z_tilde ω + Z ω * Real.log (Z_tilde ω) - entropyPhi (Z_tilde ω)
  let bound : Ω → ℝ := fun ω ↦ max (|entropyPhi (Z ω) - entropyPhi (Z_tilde ω)|) (|glim ω|)
  have hbound_int : Integrable bound P :=
    (hZ.2.sub hZ_tilde.2).norm.sup (((hZ_int.sub hZt_int).add hint).sub hZ_tilde.2).norm
  have hev_eq : ∀ᶠ n in atTop,
      slope (fun r : ℝ ↦ ∫ ω, entropyPhi (r * Z ω + (1 - r) * Z_tilde ω) ∂P) 0 (t n) =
        ∫ ω, g n ω ∂P := by
    filter_upwards [ht_pos_ev, ht_lim0.eventually (Iic_mem_nhds zero_lt_one)] with n hn0 hn1
    have ht'eq : t' n = t n := by simp [t', hn0, min_eq_left hn1]
    rw [slope_def_field, sub_zero, div_eq_inv_mul]
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    rw [← integral_sub
          (f := fun ω ↦ entropyPhi (t n * Z ω + (1 - t n) * Z_tilde ω))
          (g := fun ω ↦ entropyPhi (Z_tilde ω))
          (integrable_entropyPhi_interp hZset hZ hZ_tilde hn0.le hn1) hZ_tilde.2,
      ← integral_const_mul]
    congr 1 with ω
    simp [g, ht'eq, div_eq_inv_mul]
  have hdom : Tendsto (fun n ↦ ∫ ω, g n ω ∂P) atTop (𝓝 (∫ ω, glim ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence bound (fun n ↦ ?_) hbound_int (fun n ↦ ?_) ?_
    · simp only [g, div_eq_mul_inv]
      exact ((continuous_entropyPhi.comp_aestronglyMeasurable
          ((hZ_meas.const_mul (t' n)).add (hZt_meas.const_mul (1 - t' n)))).sub
          (continuous_entropyPhi.comp_aestronglyMeasurable hZt_meas)).mul_const (t' n)⁻¹
    · filter_upwards [hZ_nn, hZt_nn, hZ_tilde_pos.2] with ω hω1 hω2 hω2_pos
      have hlow : glim ω ≤ g n ω := by
        have h1 := entropyPhi_deriv_le_slope hω1 hω2_pos (ht'_pos n) (ht'_le1 n)
        have hlin : (Real.log (Z_tilde ω) + 1) * (Z ω - Z_tilde ω) = glim ω := by
          dsimp only [glim]; simp only [entropyPhi_apply]; ring
        rwa [hlin] at h1
      have hhigh : g n ω ≤ entropyPhi (Z ω) - entropyPhi (Z_tilde ω) := by
        have h1 := entropyPhi_interp_le hω1 hω2 (ht'_pos n).le (ht'_le1 n)
        dsimp only [g] at h1 ⊢
        rw [div_le_iff₀ (ht'_pos n)]
        linarith
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (glim ω),
        le_max_right (|entropyPhi (Z ω) - entropyPhi (Z_tilde ω)|) (|glim ω|)],
        hhigh.trans ((le_abs_self _).trans (le_max_left _ _))⟩
    · filter_upwards [hZ_tilde_pos.2] with ω hω2_pos
      exact tendsto_slope_entropyPhi_interp hω2_pos ht'_pos ht'_lim
  have hint_glim : ∫ ω, glim ω ∂P =
      ∫ ω, Z ω * Real.log (Z_tilde ω) ∂P - ∫ ω, entropyPhi (Z_tilde ω) ∂P := by
    dsimp only [glim]
    rw [integral_sub
          (f := fun ω ↦ Z ω - Z_tilde ω + Z ω * Real.log (Z_tilde ω))
          (g := fun ω ↦ entropyPhi (Z_tilde ω))
          ((hZ_int.sub hZt_int).add hint) hZ_tilde.2,
      integral_add
          (f := fun ω ↦ Z ω - Z_tilde ω)
          (g := fun ω ↦ Z ω * Real.log (Z_tilde ω))
          (hZ_int.sub hZt_int) hint,
      integral_sub (f := Z) (g := Z_tilde) hZ_int hZt_int,
      hZ_one, hZt_one, sub_self, zero_add]
  rw [hint_glim] at hdom
  exact hdom.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Boundary divergence (Lemma 4.1): if $Z_0 \in \mathcal{Z}_\varphi$ is not $P$-a.s. strictly
positive and $Z \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi$, then some convex combination
$t Z + (1 - t) Z_0$ ($0 < t < 1$) achieves strictly smaller expected entropy than $Z_0$. -/
theorem not_ae_pos_not_isMin_entropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z Z₀ : Ω → ℝ}
    (hZ : Z ∈ equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset)
    (hZ₀ : Z₀ ∈ finiteEntropyDensitySet P Zset)
    (hnot_pos : ¬ ∀ᵐ ω ∂P, 0 < Z₀ ω) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      ∫ ω, entropyPhi (t * Z ω + (1 - t) * Z₀ ω) ∂P < ∫ ω, entropyPhi (Z₀ ω) ∂P := by
  rcases hZset.2.2 Z hZ.1.1 with ⟨hZ_meas, hZ_nn, _⟩
  rcases hZset.2.2 Z₀ hZ₀.1 with ⟨hZ₀_meas, hZ₀_nn, _⟩
  let Z' : Ω → ℝ := hZ_meas.mk Z
  let Z₀' : Ω → ℝ := hZ₀_meas.mk Z₀
  have hZ_eq : Z =ᵐ[P] Z' := hZ_meas.ae_eq_mk
  have hZ₀_eq : Z₀ =ᵐ[P] Z₀' := hZ₀_meas.ae_eq_mk
  let B : Set Ω := {ω | Z₀' ω = 0 ∧ 0 < Z' ω}
  have hB_meas : MeasurableSet B :=
    (hZ₀_meas.measurable_mk (measurableSet_singleton 0)).inter
      (measurableSet_lt measurable_const hZ_meas.measurable_mk)
  have hPB_ne_zero : P B ≠ 0 := by
    intro hPB0
    have hnotB : ∀ᵐ ω ∂P, ω ∉ B := ae_iff.mpr (by simp [hPB0])
    apply hnot_pos
    filter_upwards [hZ₀_nn, hZ.1.2, hZ_eq, hZ₀_eq, hnotB] with ω h0 hpos h1 h2 hnb
    by_contra hle
    exact hnb ⟨by rw [← h2]; exact le_antisymm (not_lt.mp hle) h0, h1 ▸ hpos⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by positivity
  have ht_lt1 : ∀ n, t n < 1 := fun n ↦ by
    dsimp [t]; rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1) using 2
    funext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  let diff : ℕ → Ω → ℝ := fun n ω ↦
    (entropyPhi (Z ω) - entropyPhi (Z₀ ω)) -
      (entropyPhi (t n * Z ω + (1 - t n) * Z₀ ω) - entropyPhi (Z₀ ω)) / t n
  let diff' : ℕ → Ω → ℝ := fun n ω ↦
    (entropyPhi (Z' ω) - entropyPhi (Z₀' ω)) -
      (entropyPhi (t n * Z' ω + (1 - t n) * Z₀' ω) - entropyPhi (Z₀' ω)) / t n
  have hdiff_meas : ∀ n, Measurable (diff' n) := fun n ↦
    ((measurable_entropyPhi.comp hZ_meas.measurable_mk).sub
      (measurable_entropyPhi.comp hZ₀_meas.measurable_mk)).sub
      (((measurable_entropyPhi.comp ((hZ_meas.measurable_mk.const_mul (t n)).add
        (hZ₀_meas.measurable_mk.const_mul (1 - t n)))).sub
        (measurable_entropyPhi.comp hZ₀_meas.measurable_mk)).div_const _)
  have hdiff_ae_eq : ∀ n, diff n =ᵐ[P] diff' n := fun n ↦ by
    filter_upwards [hZ_eq, hZ₀_eq] with ω h1 h2; simp [diff, diff', h1, h2]
  have hdiff_nn : ∀ n, 0 ≤ᵐ[P] diff' n := fun n ↦ by
    filter_upwards [hZ_nn, hZ₀_nn, hZ_eq, hZ₀_eq] with ω h1 h2 h3 h4
    have hsl := entropyPhi_slope_mono (h3 ▸ h1) (h4 ▸ h2) (ht_pos n) (ht_lt1 n).le le_rfl
    simp only [one_mul, sub_self, zero_mul, add_zero, div_one] at hsl
    exact sub_nonneg.mpr hsl
  have hB_tendsto : ∀ ω ∈ B, Tendsto (fun n ↦ ENNReal.ofReal (diff' n ω)) atTop (𝓝 ⊤) := by
    intro ω ⟨hω0, hωpos⟩
    have hmul_lim : Tendsto (fun n ↦ t n * Z' ω) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ht_lim.mul_const (Z' ω))
        (Eventually.of_forall fun n ↦ mul_pos (ht_pos n) hωpos)
    have hprod_bot : Tendsto (fun n ↦ Z' ω * Real.log (t n * Z' ω)) atTop atBot :=
      Tendsto.const_mul_atBot hωpos (Real.tendsto_log_nhdsGT_zero.comp hmul_lim)
    have hdiff_top : Tendsto (fun n ↦ diff' n ω) atTop atTop := by
      have heq : (fun n ↦ diff' n ω) =
          fun n ↦ entropyPhi (Z' ω) + (-(Z' ω * Real.log (t n * Z' ω))) := by
        ext n
        dsimp only [diff']
        simp only [entropyPhi_apply, hω0, Real.log_zero, mul_zero, add_zero, sub_zero]
        have htn_ne : t n ≠ 0 := (ht_pos n).ne'
        field_simp [htn_ne]
        ring
      rw [heq]
      exact tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hprod_bot)
    exact ENNReal.tendsto_ofReal_nhds_top.mpr hdiff_top
  have hliminf_top : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (diff' n ω)) atTop ∂P = ⊤ := by
    have hge : ∫⁻ _ in B, (⊤ : ℝ≥0∞) ∂P ≤
        ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (diff' n ω)) atTop ∂P :=
      (setLIntegral_mono' hB_meas fun ω hω ↦ by rw [(hB_tendsto ω hω).liminf_eq]).trans
        (setLIntegral_le_lintegral B _)
    rw [setLIntegral_const, ENNReal.top_mul hPB_ne_zero] at hge
    exact top_unique hge
  have hfatou : liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (diff' n ω) ∂P) atTop = ⊤ := by
    have h := lintegral_liminf_le (μ := P) (u := atTop) fun n ↦ (hdiff_meas n).ennreal_ofReal
    rw [hliminf_top] at h
    exact top_unique h
  have hlint_top : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (diff' n ω) ∂P) atTop (𝓝 ⊤) :=
    tendsto_order.mpr ⟨fun a ha ↦ eventually_lt_of_lt_liminf (hfatou ▸ ha),
      fun _ ha ↦ absurd ha not_top_lt⟩
  let C : ℝ := |∫ ω, (entropyPhi (Z ω) - entropyPhi (Z₀ ω)) ∂P| + 1
  rcases ((tendsto_order.mp hlint_top).1 (ENNReal.ofReal C) ENNReal.ofReal_lt_top).exists
    with ⟨N, hN⟩
  have hdiffN_int : Integrable (diff N) P :=
    (hZ.2.2.sub hZ₀.2).sub
      (((integrable_entropyPhi_interp hZset hZ.2 hZ₀ (ht_pos N).le (ht_lt1 N).le).sub
        hZ₀.2).div_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hdiffN_int.congr (hdiff_ae_eq N)) (hdiff_nn N),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp [C]; positivity),
    ← integral_congr_ae (hdiff_ae_eq N)] at hN
  dsimp only [diff] at hN
  rw [integral_sub
        (f := fun ω ↦ entropyPhi (Z ω) - entropyPhi (Z₀ ω))
        (g := fun ω ↦ (entropyPhi (t N * Z ω + (1 - t N) * Z₀ ω) - entropyPhi (Z₀ ω)) / t N)
        (hZ.2.2.sub hZ₀.2)
        (((integrable_entropyPhi_interp hZset hZ.2 hZ₀ (ht_pos N).le (ht_lt1 N).le).sub
          hZ₀.2).div_const _),
      integral_div,
      integral_sub
        (f := fun ω ↦ entropyPhi (t N * Z ω + (1 - t N) * Z₀ ω))
        (g := fun ω ↦ entropyPhi (Z₀ ω))
        (integrable_entropyPhi_interp hZset hZ.2 hZ₀ (ht_pos N).le (ht_lt1 N).le) hZ₀.2]
    at hN
  have hdiv_neg :
      (∫ ω, entropyPhi (t N * Z ω + (1 - t N) * Z₀ ω) ∂P - ∫ ω, entropyPhi (Z₀ ω) ∂P) /
        t N < 0 := by
    linarith [le_abs_self (∫ ω, (entropyPhi (Z ω) - entropyPhi (Z₀ ω)) ∂P)]
  have hnum_neg : ∫ ω, entropyPhi (t N * Z ω + (1 - t N) * Z₀ ω) ∂P -
      ∫ ω, entropyPhi (Z₀ ω) ∂P < 0 := by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hdiv_neg (div_nonneg hge (ht_pos N).le)
  exact ⟨t N, ⟨ht_pos N, ht_lt1 N⟩, sub_lt_zero.mp hnum_neg⟩

/-! ### 5. Lemma 4.2: Strict Positivity of a Global Minimizer (lines 312–314) -/

/-- Uniform lower bound $\mathbb{E}[\varphi(Z)] \ge -e^{-1}$ for every finite-entropy density
$Z \in \mathcal{Z}_\varphi$. -/
lemma neg_exp_neg_one_le_integral_entropyPhi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z : Ω → ℝ}
    (hZ : Z ∈ finiteEntropyDensitySet P Zset) :
    -Real.exp (-1) ≤ ∫ ω, entropyPhi (Z ω) ∂P := by
  rcases hZset.2.2 Z hZ.1 with ⟨_, hZ_nn, _⟩
  have h1 : ∫ ω, (-Real.exp (-1)) ∂P ≤ ∫ ω, entropyPhi (Z ω) ∂P := by
    refine integral_mono_ae (integrable_const _) hZ.2 ?_
    filter_upwards [hZ_nn] with ω hω
    exact neg_exp_neg_one_le_entropyPhi hω
  rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1

/-- Boundedness below of the expected entropy image on any subset of $\mathcal{Z}_\varphi$. -/
lemma bddBelow_entropy_image {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) (S : Set (Ω → ℝ))
    (hS : S ⊆ finiteEntropyDensitySet P Zset) :
    BddBelow ((fun Z ↦ ∫ ω, entropyPhi (Z ω) ∂P) '' S) :=
  ⟨-Real.exp (-1), by
    rintro _ ⟨Z, hZ, rfl⟩
    exact neg_exp_neg_one_le_integral_entropyPhi hZset (hS hZ)⟩

/-- Strict positivity of a global minimizer (Lemma 4.2): if $Z^o \in \mathcal{Z}_\varphi$
minimizes $\mathbb{E}[\varphi(Z)]$ over $\mathcal{Z}_\varphi$ and $\mathcal{Z}^e \cap
\mathcal{Z}_\varphi \ne \emptyset$, then $Z^o \in \mathcal{Z}^e$ and $\widehat{J}^o = J^o$. -/
theorem ae_pos_of_isMin_entropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset)
    (heq_ne : (equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset).Nonempty)
    {Z₀ : Ω → ℝ} (hZ₀ : Z₀ ∈ finiteEntropyDensitySet P Zset)
    (hmin : ∀ Z ∈ finiteEntropyDensitySet P Zset,
      ∫ ω, entropyPhi (Z₀ ω) ∂P ≤ ∫ ω, entropyPhi (Z ω) ∂P) :
    Z₀ ∈ equivDensitySet P Zset ∧
      minEntropyOverAll P Zset = minEntropyOverEquiv P Zset ∧
      ∫ ω, entropyPhi (Z₀ ω) ∂P = minEntropyOverEquiv P Zset := by
  have hZ₀_pos : ∀ᵐ ω ∂P, 0 < Z₀ ω := by
    by_contra hnot
    rcases heq_ne with ⟨Z, hZ⟩
    rcases not_ae_pos_not_isMin_entropy hZset hZ hZ₀ hnot with ⟨t, ht, hlt⟩
    linarith [hmin _ (convexCombo_mem_finiteEntropyDensitySet hZset hZ.2 hZ₀ ht.1.le ht.2.le)]
  have hZ₀_equiv : Z₀ ∈ equivDensitySet P Zset := ⟨hZ₀.1, hZ₀_pos⟩
  have hmin_all : minEntropyOverAll P Zset = ∫ ω, entropyPhi (Z₀ ω) ∂P :=
    le_antisymm (csInf_le (bddBelow_entropy_image hZset _ Subset.rfl) ⟨Z₀, hZ₀, rfl⟩)
      (le_csInf ⟨_, ⟨Z₀, hZ₀, rfl⟩⟩ (by rintro _ ⟨Z, hZ, rfl⟩; exact hmin Z hZ))
  have hmin_equiv : minEntropyOverEquiv P Zset = ∫ ω, entropyPhi (Z₀ ω) ∂P :=
    le_antisymm
      (csInf_le (bddBelow_entropy_image hZset _ inter_subset_right) ⟨Z₀, ⟨hZ₀_equiv, hZ₀⟩, rfl⟩)
      (le_csInf (heq_ne.image _) (by rintro _ ⟨Z, hZ, rfl⟩; exact hmin Z hZ.2))
  exact ⟨hZ₀_equiv, hmin_all.trans hmin_equiv.symm, hmin_equiv.symm⟩

end Papers.arxiv_2501_02396

end

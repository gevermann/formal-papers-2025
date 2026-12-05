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

public import PaperLib.Probability.Distributions.GompertzMakeham
public import Papers.arxiv_2508_19095.ExponentialSumLaplace
public import TauCeti.Probability.Distributions.Gompertz.PDF
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Takahasi–Mori Quadrature and Analytical Benchmark Densities

This module formalizes the double-exponential Laplace quadrature of Takahasi and Mori together with
the Gaussian and Gompertz–Makeham benchmark models in Sections 3, 3.1, and 3.3 of Alexey Kuznetsov
and Armin Mohammadioroojeh, *Approximating functions on $\mathbb{R}^+$ by exponential sums*
(`arXiv:2508.19095v2`), proved under standard Lean axioms:
1. The Takahasi–Mori transformation $x = \exp(u - \mathrm{e}^{-u})$
   (`LaplaceTransform.takahasiMoriMap`), its diffeomorphism onto $(0, \infty)$, the exact Laplace
   change-of-variables identity `LaplaceTransform.realLaplace_eq_integral_takahasiMori`, and rapid
   absolute summability of `LaplaceTransform.takahasiMoriLaplaceSum` on $\mathrm{Re}(z) > 0$.
2. The Gaussian profile $f(x) = \mathrm{e}^{-x^2}$ (`LaplaceTransform.gaussianTarget`), $C^\infty$
   smoothness (`ContDiff ℝ ∞`), $L^1(0, \infty)$ integrability, small-$x$ quadratic asymptotic, and
   quadrature summability.
3. The Gompertz–Makeham mortality density `LaplaceTransform.gompertzMakehamPdf` and survival
   function `LaplaceTransform.gompertzMakehamSurvival`, strict positivity, unit normalization on
   $(0, \infty)$, nonvanishing at $0$, canonical identification for general $a \ge 0$ with
   `ProbabilityTheory.gompertzMakehamPDFReal` and `ProbabilityTheory.gompertzMakehamMeasure`
   (`LaplaceTransform.gompertzMakehamPdf_eq_gompertzMakehamPDFReal`,
   `LaplaceTransform.gompertzMakehamSurvival_eq_survivalFun_gompertzMakehamMeasure`) as well as
   `TauCeti.Probability.gompertzPDFReal` at $a = 0$, quadrature summability, and instantiation at
   the literature benchmark parameters `LaplaceTransform.gompertzMakehamBenchmark`.

## Main declarations

- `LaplaceTransform.takahasiMoriMap`, `LaplaceTransform.surjective_takahasiMoriMap_Ioi`,
  `LaplaceTransform.realLaplace_eq_integral_takahasiMori`, `LaplaceTransform.takahasiMoriNode`,
  `LaplaceTransform.takahasiMoriTerm`, `LaplaceTransform.takahasiMoriLaplaceSum`,
  `LaplaceTransform.summable_norm_takahasiMoriTerm_of_poly_bound`,
  `LaplaceTransform.summable_norm_takahasiMoriTerm_of_bdd`
- `LaplaceTransform.gaussianTarget`, `LaplaceTransform.contDiff_gaussianTarget`,
  `LaplaceTransform.isBigO_gaussianTarget_sub_one`,
  `LaplaceTransform.summable_norm_takahasiMoriTerm_gaussianTarget`
- `LaplaceTransform.gompertzMakehamPdf`, `LaplaceTransform.gompertzMakehamSurvival`,
  `LaplaceTransform.gompertzMakehamPdf_eq_gompertzMakehamPDFReal`,
  `LaplaceTransform.gompertzMakehamSurvival_eq_survivalFun_gompertzMakehamMeasure`,
  `LaplaceTransform.gompertzMakehamPdf_zero_eq_gompertzPDFReal`,
  `LaplaceTransform.integral_gompertzMakehamPdf_Ioi`, `LaplaceTransform.gompertzMakehamBenchmark`,
  `LaplaceTransform.gompertzMakehamBenchmark_eq_gompertzMakehamPDFReal`

## Source correspondence

- `revised_version.tex`, Section 3
  (`\label{section_Numerical_results}`, `\label{double_exp_quadrature}`):
  `LaplaceTransform.takahasiMoriMap`, `LaplaceTransform.hasDerivAt_takahasiMoriMap`,
  `LaplaceTransform.surjective_takahasiMoriMap_Ioi`,
  `LaplaceTransform.realLaplace_eq_integral_takahasiMori`, `LaplaceTransform.takahasiMoriNode`,
  `LaplaceTransform.takahasiMoriTerm`, `LaplaceTransform.takahasiMoriLaplaceSum`,
  `LaplaceTransform.summable_norm_takahasiMoriTerm_of_poly_bound`.
- `revised_version.tex`, Section 3.1 (`\label{subsection_Gaussian}`):
  `LaplaceTransform.gaussianTarget`, `LaplaceTransform.contDiff_gaussianTarget`,
  `LaplaceTransform.integrableOn_gaussianTarget_Ioi`,
  `LaplaceTransform.isBigO_gaussianTarget_sub_one`,
  `LaplaceTransform.summable_norm_takahasiMoriTerm_gaussianTarget`.
- `revised_version.tex`, Section 3.3 (`\label{subsection_Gompertz}`):
  `LaplaceTransform.gompertzMakehamPdf`, `LaplaceTransform.gompertzMakehamSurvival`,
  `LaplaceTransform.gompertzMakehamPdf_pos`,
  `LaplaceTransform.gompertzMakehamPdf_eq_gompertzMakehamPDFReal`,
  `LaplaceTransform.gompertzMakehamSurvival_eq_survivalFun_gompertzMakehamMeasure`,
  `LaplaceTransform.gompertzMakehamPdf_zero_eq_gompertzPDFReal`,
  `LaplaceTransform.hasDerivAt_gompertzMakehamSurvival`,
  `LaplaceTransform.integrableOn_gompertzMakehamPdf_Ioi`,
  `LaplaceTransform.integral_gompertzMakehamPdf_Ioi`, `LaplaceTransform.gompertzMakehamBenchmark`,
  `LaplaceTransform.gompertzMakehamBenchmark_eq_gompertzMakehamPDFReal`.
-/

public section

namespace Papers.arxiv_2508_19095

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff ENNReal Topology

namespace LaplaceTransform

open _root_.LaplaceTransform

/-! ### 1. Takahasi–Mori Double-Exponential Quadrature -/

section TakahasiMori

/-- Takahasi–Mori double-exponential change of variables $u \mapsto \exp(u - \mathrm{e}^{-u})$
mapping $\mathbb{R}$ onto $(0, \infty)$. -/
noncomputable def takahasiMoriMap (u : ℝ) : ℝ := Real.exp (u - Real.exp (-u))

/-- Definitional unfolding of `LaplaceTransform.takahasiMoriMap`. -/
lemma takahasiMoriMap_def (u : ℝ) : takahasiMoriMap u = Real.exp (u - Real.exp (-u)) := by rfl

/-- `takahasiMoriMap u` is strictly positive for every $u \in \mathbb{R}$. -/
theorem takahasiMoriMap_pos (u : ℝ) : 0 < takahasiMoriMap u := by exact Real.exp_pos _

/-- `takahasiMoriMap` is continuous on $\mathbb{R}$. -/
theorem continuous_takahasiMoriMap : Continuous takahasiMoriMap := by
  unfold takahasiMoriMap; fun_prop

/-- `takahasiMoriMap` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_takahasiMoriMap : StrictMono takahasiMoriMap := fun u v huv ↦ by
  rw [takahasiMoriMap_def, takahasiMoriMap_def]
  exact Real.exp_strictMono (by linarith [Real.exp_strictMono (neg_lt_neg huv)])

/-- Pointwise derivative of `takahasiMoriMap`:
$\frac{\mathrm{d}}{\mathrm{d}u}\exp(u - \mathrm{e}^{-u}) =
\exp(u - \mathrm{e}^{-u})(1 + \mathrm{e}^{-u})$. -/
theorem hasDerivAt_takahasiMoriMap (u : ℝ) :
    HasDerivAt takahasiMoriMap (takahasiMoriMap u * (1 + Real.exp (-u))) u := by
  unfold takahasiMoriMap
  have hneg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    convert (hasDerivAt_id' u).fun_neg.exp using 1; ring
  have hinner : HasDerivAt (fun t : ℝ ↦ t - Real.exp (-t)) (1 + Real.exp (-u)) u := by
    convert (hasDerivAt_id' u).fun_sub hneg using 1; ring
  exact hinner.exp

/-- As $u \to -\infty$, `takahasiMoriMap u` tends to $0$. -/
theorem tendsto_takahasiMoriMap_atBot : Tendsto takahasiMoriMap atBot (𝓝 0) := by
  unfold takahasiMoriMap
  exact Real.tendsto_exp_atBot.comp
    (tendsto_atBot_mono (fun u : ℝ ↦ sub_le_self u (Real.exp_pos (-u)).le) tendsto_id)

/-- As $u \to +\infty$, `takahasiMoriMap u` tends to $+\infty$. -/
theorem tendsto_takahasiMoriMap_atTop : Tendsto takahasiMoriMap atTop atTop := by
  unfold takahasiMoriMap
  refine Real.tendsto_exp_atTop.comp ?_
  have hlin : Tendsto (fun u : ℝ ↦ u + (-1 : ℝ)) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine Filter.tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  linarith

/-- The range of `takahasiMoriMap` equals the open positive half-line $(0, \infty)$. -/
theorem surjective_takahasiMoriMap_Ioi : Set.range takahasiMoriMap = Ioi 0 := by
  ext y; simp only [mem_range, mem_Ioi]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ takahasiMoriMap_pos u, fun hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := ((tendsto_order.mp tendsto_takahasiMoriMap_atBot).2 y hy).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp tendsto_takahasiMoriMap_atTop y).exists
  have hlow : takahasiMoriMap (min a b) ≤ y :=
    (strictMono_takahasiMoriMap.monotone (min_le_left a b)).trans ha.le
  have hhigh : y ≤ takahasiMoriMap (max a b) :=
    hb.trans (strictMono_takahasiMoriMap.monotone (le_max_right a b))
  obtain ⟨u, _, rfl⟩ := intermediate_value_Icc (min_le_max (a := a) (b := b))
    continuous_takahasiMoriMap.continuousOn ⟨hlow, hhigh⟩
  exact ⟨u, rfl⟩

private lemma integrable_comp_takahasiMori_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    IntegrableOn g (Ioi 0) volume ↔
      Integrable (fun u : ℝ ↦ (takahasiMoriMap u * (1 + Real.exp (-u))) • g (takahasiMoriMap u))
        volume := by
  rw [← integrableOn_univ, ← surjective_takahasiMoriMap_Ioi, ← image_univ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun u _ ↦ (hasDerivAt_takahasiMoriMap u).hasDerivWithinAt)
      strictMono_takahasiMoriMap.injective.injOn g]
  refine integrableOn_congr_fun (fun u _ ↦ ?_) MeasurableSet.univ
  rw [abs_of_pos (mul_pos (takahasiMoriMap_pos u) (by positivity))]

private lemma integral_comp_takahasiMori {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x in Ioi (0 : ℝ), g x =
      ∫ u : ℝ, (takahasiMoriMap u * (1 + Real.exp (-u))) • g (takahasiMoriMap u) := by
  rw [← surjective_takahasiMoriMap_Ioi, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun u _ ↦ (hasDerivAt_takahasiMoriMap u).hasDerivWithinAt)
      strictMono_takahasiMoriMap.injective.injOn g, setIntegral_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [abs_of_pos (mul_pos (takahasiMoriMap_pos u) (by positivity))]

/-- Equivalence of Laplace integrability on $(0, \infty)$ with integrability over $\mathbb{R}$
under the Takahasi–Mori substitution $x = \exp(u - \mathrm{e}^{-u})$ for $f : \mathbb{R} \to
\mathbb{C}$. -/
theorem integrableOn_mul_cexp_Ioi_iff_takahasiMori (f : ℝ → ℂ) (z : ℂ) :
    IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume ↔
      Integrable (fun u : ℝ ↦ (takahasiMoriMap u : ℂ) * f (takahasiMoriMap u) *
        Complex.exp (-z * (takahasiMoriMap u : ℂ)) * ((1 + Real.exp (-u) : ℝ) : ℂ)) volume := by
  rw [integrable_comp_takahasiMori_iff]
  refine integrable_congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [Complex.real_smul]; push_cast; ring

/-- Equivalence of Laplace integrability on $(0, \infty)$ with integrability over $\mathbb{R}$
under the Takahasi–Mori substitution for a real-valued function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem integrableOn_ofReal_mul_cexp_Ioi_iff_takahasiMori (f : ℝ → ℝ) (z : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume ↔
      Integrable (fun u : ℝ ↦ (takahasiMoriMap u : ℂ) * (f (takahasiMoriMap u) : ℂ) *
        Complex.exp (-z * (takahasiMoriMap u : ℂ)) * ((1 + Real.exp (-u) : ℝ) : ℂ)) volume :=
  integrableOn_mul_cexp_Ioi_iff_takahasiMori (fun x ↦ (f x : ℂ)) z

/-- Exact change-of-variables representation of `complexLaplace f z` over $\mathbb{R}$ via
`takahasiMoriMap`. -/
theorem complexLaplace_eq_integral_takahasiMori (f : ℝ → ℂ) (z : ℂ) :
    complexLaplace f z =
      ∫ u : ℝ, (takahasiMoriMap u : ℂ) * f (takahasiMoriMap u) *
        Complex.exp (-z * (takahasiMoriMap u : ℂ)) * ((1 + Real.exp (-u) : ℝ) : ℂ) := by
  rw [complexLaplace_def, integral_comp_takahasiMori]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [Complex.real_smul]; push_cast; ring

/-- Exact change-of-variables representation of `realLaplace f z` over $\mathbb{R}$ via
`takahasiMoriMap`. -/
theorem realLaplace_eq_integral_takahasiMori (f : ℝ → ℝ) (z : ℂ) :
    realLaplace f z =
      ∫ u : ℝ, (takahasiMoriMap u : ℂ) * (f (takahasiMoriMap u) : ℂ) *
        Complex.exp (-z * (takahasiMoriMap u : ℂ)) * ((1 + Real.exp (-u) : ℝ) : ℂ) :=
  complexLaplace_eq_integral_takahasiMori (fun x ↦ (f x : ℂ)) z

/-- Takahasi–Mori quadrature node $x_n = \exp(n h - \mathrm{e}^{-n h})$. -/
noncomputable def takahasiMoriNode (h : ℝ) (n : ℤ) : ℝ :=
  Real.exp ((n : ℝ) * h - Real.exp (-(n : ℝ) * h))

/-- Definitional unfolding of `LaplaceTransform.takahasiMoriNode`. -/
lemma takahasiMoriNode_def (h : ℝ) (n : ℤ) :
    takahasiMoriNode h n = Real.exp ((n : ℝ) * h - Real.exp (-(n : ℝ) * h)) := by rfl

/-- `takahasiMoriNode h n` equals `takahasiMoriMap (n * h)`. -/
theorem takahasiMoriNode_eq_map (h : ℝ) (n : ℤ) :
    takahasiMoriNode h n = takahasiMoriMap ((n : ℝ) * h) := by
  rw [takahasiMoriNode_def, takahasiMoriMap_def, neg_mul]

/-- Every Takahasi–Mori quadrature node $x_n$ is strictly positive. -/
theorem takahasiMoriNode_pos (h : ℝ) (n : ℤ) : 0 < takahasiMoriNode h n :=
  takahasiMoriNode_eq_map h n ▸ takahasiMoriMap_pos _

/-- The $n$-th summand $h x_n f(x_n) \mathrm{e}^{-z x_n} (1 + \mathrm{e}^{-n h})$ of the
Takahasi–Mori double-exponential quadrature formula for `realLaplace f z`. -/
noncomputable def takahasiMoriTerm (f : ℝ → ℝ) (h : ℝ) (z : ℂ) (n : ℤ) : ℂ :=
  (h : ℂ) * (takahasiMoriNode h n : ℂ) * (f (takahasiMoriNode h n) : ℂ) *
    Complex.exp (-z * (takahasiMoriNode h n : ℂ)) * ((1 + Real.exp (-(n : ℝ) * h) : ℝ) : ℂ)

/-- Definitional unfolding of `LaplaceTransform.takahasiMoriTerm`. -/
lemma takahasiMoriTerm_def (f : ℝ → ℝ) (h : ℝ) (z : ℂ) (n : ℤ) :
    takahasiMoriTerm f h z n =
      (h : ℂ) * (takahasiMoriNode h n : ℂ) * (f (takahasiMoriNode h n) : ℂ) *
        Complex.exp (-z * (takahasiMoriNode h n : ℂ)) *
        ((1 + Real.exp (-(n : ℝ) * h) : ℝ) : ℂ) := by rfl

/-- Bi-infinite Takahasi–Mori trapezoidal quadrature sum approximating `realLaplace f z`. -/
noncomputable def takahasiMoriLaplaceSum (f : ℝ → ℝ) (h : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, takahasiMoriTerm f h z n

/-- Definitional unfolding of `LaplaceTransform.takahasiMoriLaplaceSum`. -/
lemma takahasiMoriLaplaceSum_def (f : ℝ → ℝ) (h : ℝ) (z : ℂ) :
    takahasiMoriLaplaceSum f h z = ∑' n : ℤ, takahasiMoriTerm f h z n := by rfl

private lemma pow_mul_exp_neg_le (r : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ r * Real.exp (-y) ≤ (r : ℝ) ^ r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [pow_zero, one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have h2 : y / (r : ℝ) ≤ Real.exp (y / (r : ℝ)) := by linarith [Real.add_one_le_exp (y / r)]
    have hstep : y ≤ (r : ℝ) * Real.exp (y / (r : ℝ)) := by
      calc y = (r : ℝ) * (y / (r : ℝ)) := (mul_div_cancel₀ y hr_pos.ne').symm
        _ ≤ (r : ℝ) * Real.exp (y / (r : ℝ)) := mul_le_mul_of_nonneg_left h2 hr_pos.le
    calc y ^ r * Real.exp (-y)
      _ ≤ ((r : ℝ) * Real.exp (y / (r : ℝ))) ^ r * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hstep r) (Real.exp_nonneg _)
      _ = (r : ℝ) ^ r * (Real.exp ((r : ℝ) * (y / (r : ℝ))) * Real.exp (-y)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]
      _ = (r : ℝ) ^ r := by
        rw [mul_div_cancel₀ y hr_pos.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma x_mul_one_add_pow_mul_exp_le {σ : ℝ} (hσ : 0 < σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    x * (1 + x ^ k) * Real.exp (-σ * x) ≤
      (2 / σ + (2 / σ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) * Real.exp (-(σ / 2) * x) := by
  let s : ℝ := σ / 2
  have hs : 0 < s := half_pos hσ
  have hy : 0 ≤ s * x := mul_nonneg hs.le hx.le
  have h1 : x * Real.exp (-s * x) ≤ 2 / σ := by
    have hb := pow_mul_exp_neg_le 1 hy
    simp only [pow_one, Nat.cast_one] at hb
    rw [show (s * x) * Real.exp (-(s * x)) = s * (x * Real.exp (-s * x)) by
      rw [← neg_mul]; ring] at hb
    refine ((le_div_iff₀' hs).mpr hb).trans_eq ?_
    dsimp [s]; rw [one_div_div]
  have hk : x ^ (k + 1) * Real.exp (-s * x) ≤
      (2 / σ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
    have hb := pow_mul_exp_neg_le (k + 1) hy
    rw [show (s * x) ^ (k + 1) * Real.exp (-(s * x)) =
      s ^ (k + 1) * (x ^ (k + 1) * Real.exp (-s * x)) by rw [mul_pow, ← neg_mul]; ring] at hb
    refine ((le_div_iff₀' (pow_pos hs _)).mpr hb).trans_eq ?_
    dsimp [s]; rw [div_eq_inv_mul, ← inv_pow, inv_div]
  have hsplit : x * (1 + x ^ k) * Real.exp (-σ * x) =
      (x * Real.exp (-s * x) + x ^ (k + 1) * Real.exp (-s * x)) * Real.exp (-s * x) := by
    have hexp : Real.exp (-σ * x) = Real.exp (-s * x) * Real.exp (-s * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [s]; ring
    rw [hexp]; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (add_le_add h1 hk) (Real.exp_nonneg _)

/-- Absolute convergence of the Takahasi–Mori Laplace quadrature series whenever $h > 0$,
$\mathrm{Re}(z) > 0$, and $f$ satisfies a polynomial bound $|f(x)| \le C (1 + x^k)$ on $(0,
\infty)$. -/
theorem summable_norm_takahasiMoriTerm_of_poly_bound {f : ℝ → ℝ} {h : ℝ} {z : ℂ} {k : ℕ}
    (hh : 0 < h) (hz : 0 < z.re) (hf : ∃ C ≥ 0, ∀ x > 0, |f x| ≤ C * (1 + x ^ k)) :
    Summable (fun n : ℤ ↦ ‖takahasiMoriTerm f h z n‖) := by
  rcases hf with ⟨C, hC, hfb⟩
  have hnorm_le : ∀ n : ℤ, ‖takahasiMoriTerm f h z n‖ ≤
      h * C * (takahasiMoriNode h n * (1 + takahasiMoriNode h n ^ k) *
        Real.exp (-z.re * takahasiMoriNode h n)) * (1 + Real.exp (-(n : ℝ) * h)) := fun n ↦ by
    have hxn : 0 < takahasiMoriNode h n := takahasiMoriNode_pos h n
    have h1pos : 0 < 1 + Real.exp (-(n : ℝ) * h) := by positivity
    rw [takahasiMoriTerm_def]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      abs_of_pos hh, abs_of_pos hxn, abs_of_pos h1pos]
    rw [show (-z * (takahasiMoriNode h n : ℂ)).re = -z.re * takahasiMoriNode h n by simp]
    calc h * takahasiMoriNode h n * |f (takahasiMoriNode h n)| *
          Real.exp (-z.re * takahasiMoriNode h n) * (1 + Real.exp (-(n : ℝ) * h))
      _ ≤ h * takahasiMoriNode h n * (C * (1 + takahasiMoriNode h n ^ k)) *
          Real.exp (-z.re * takahasiMoriNode h n) * (1 + Real.exp (-(n : ℝ) * h)) := by
        gcongr; exact hfb _ hxn
      _ = h * C * (takahasiMoriNode h n * (1 + takahasiMoriNode h n ^ k) *
          Real.exp (-z.re * takahasiMoriNode h n)) * (1 + Real.exp (-(n : ℝ) * h)) := by ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · let K : ℝ := 2 / z.re + (2 / z.re) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)
    let r : ℝ := Real.exp (-(z.re * h / (2 * Real.exp 1)))
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * h * C * K))
    have hxm_pos : 0 < takahasiMoriNode h (m : ℤ) := takahasiMoriNode_pos h m
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) * h := by positivity
    have h1_le : 1 + Real.exp (-((m : ℤ) : ℝ) * h) ≤ 2 := by
      linarith [Real.exp_le_one_iff.mpr (show -((m : ℤ) : ℝ) * h ≤ 0 by push_cast; linarith)]
    have hxm_ge : (m : ℝ) * h / Real.exp 1 ≤ takahasiMoriNode h (m : ℤ) := by
      rw [takahasiMoriNode_def]; push_cast
      have hexp_le : Real.exp (-(m : ℝ) * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hlin : (m : ℝ) * h ≤ Real.exp ((m : ℝ) * h) := by
        linarith [Real.add_one_le_exp ((m : ℝ) * h)]
      calc (m : ℝ) * h / Real.exp 1
        _ ≤ Real.exp ((m : ℝ) * h) / Real.exp 1 :=
          div_le_div_of_nonneg_right hlin (Real.exp_pos 1).le
        _ = Real.exp ((m : ℝ) * h - 1) := (Real.exp_sub _ _).symm
        _ ≤ Real.exp ((m : ℝ) * h - Real.exp (-(m : ℝ) * h)) :=
          Real.exp_le_exp.mpr (by linarith)
    have hexp_r : Real.exp (-(z.re / 2) * takahasiMoriNode h (m : ℤ)) ≤ r ^ m := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hxm_ge (half_pos hz).le
      have hr_eq : (m : ℝ) * -(z.re * h / (2 * Real.exp 1)) =
          -(z.re / 2 * ((m : ℝ) * h / Real.exp 1)) := by ring
      linarith
    have hK_nn : 0 ≤ K := by positivity
    calc ‖takahasiMoriTerm f h z (m : ℤ)‖
      _ ≤ h * C * (K * Real.exp (-(z.re / 2) * takahasiMoriNode h (m : ℤ))) * 2 :=
        (hnorm_le m).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (x_mul_one_add_pow_mul_exp_le hz k hxm_pos)
            (mul_nonneg hh.le hC)) h1_le (by positivity) (by positivity))
      _ ≤ 2 * h * C * K * r ^ m := by
        linarith [mul_le_mul_of_nonneg_left hexp_r (show 0 ≤ 2 * h * C * K by positivity)]
  · let r : ℝ := Real.exp (-h)
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (4 * h * C))
    let u : ℝ := (m : ℝ) * h
    have hu : 0 ≤ u := by positivity
    let idx : ℤ := -(m : ℤ)
    have hx_eq : takahasiMoriNode h idx = Real.exp (-u - Real.exp u) := by
      rw [takahasiMoriNode_def]; dsimp [idx, u]; push_cast; ring_nf
    have hx_le_one : takahasiMoriNode h idx ≤ 1 :=
      hx_eq ▸ Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos u])
    have hx_pos : 0 < takahasiMoriNode h idx := takahasiMoriNode_pos h idx
    have hpow_le : 1 + takahasiMoriNode h idx ^ k ≤ 2 := by
      linarith [pow_le_one₀ hx_pos.le hx_le_one (n := k)]
    have hexp_z_le : Real.exp (-z.re * takahasiMoriNode h idx) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) hx_pos.le)
    have hprod_le : takahasiMoriNode h idx * (1 + Real.exp (-(idx : ℝ) * h)) ≤ 2 * r ^ m := by
      have harg : -(idx : ℝ) * h = u := by dsimp [idx, u]; push_cast; ring
      rw [hx_eq, harg]
      have h1 : Real.exp (-u - Real.exp u) * (1 + Real.exp u) =
          Real.exp (-Real.exp u) * (Real.exp (-u) + 1) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (-u)), mul_assoc]
        congr 1; rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-u) + 1 ≤ 2 := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
      have h3 : Real.exp (-Real.exp u) ≤ r ^ m := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hrm : (m : ℝ) * (-h) = -u := by dsimp [u]; ring
        linarith [Real.add_one_le_exp u]
      rw [h1]
      calc Real.exp (-Real.exp u) * (Real.exp (-u) + 1)
        _ ≤ Real.exp (-Real.exp u) * 2 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
        _ ≤ r ^ m * 2 := mul_le_mul_of_nonneg_right h3 (by norm_num)
        _ = 2 * r ^ m := by ring
    have hinner : takahasiMoriNode h idx * (1 + takahasiMoriNode h idx ^ k) *
        Real.exp (-z.re * takahasiMoriNode h idx) ≤ takahasiMoriNode h idx * 2 := by
      calc takahasiMoriNode h idx * (1 + takahasiMoriNode h idx ^ k) *
            Real.exp (-z.re * takahasiMoriNode h idx)
        _ ≤ takahasiMoriNode h idx * (1 + takahasiMoriNode h idx ^ k) * 1 :=
          mul_le_mul_of_nonneg_left hexp_z_le (by positivity)
        _ = takahasiMoriNode h idx * (1 + takahasiMoriNode h idx ^ k) := mul_one _
        _ ≤ takahasiMoriNode h idx * 2 := mul_le_mul_of_nonneg_left hpow_le hx_pos.le
    calc ‖takahasiMoriTerm f h z idx‖
      _ ≤ h * C * (takahasiMoriNode h idx * 2) * (1 + Real.exp (-(idx : ℝ) * h)) :=
        (hnorm_le idx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner (mul_nonneg hh.le hC)) (by positivity))
      _ = 2 * h * C * (takahasiMoriNode h idx * (1 + Real.exp (-(idx : ℝ) * h))) := by ring
      _ ≤ 2 * h * C * (2 * r ^ m) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 4 * h * C * r ^ m := by ring

/-- Summability in $\mathbb{C}$ of `takahasiMoriTerm f h z` under a polynomial growth bound on
$(0, \infty)$. -/
theorem summable_takahasiMoriTerm_of_poly_bound {f : ℝ → ℝ} {h : ℝ} {z : ℂ} {k : ℕ}
    (hh : 0 < h) (hz : 0 < z.re) (hf : ∃ C ≥ 0, ∀ x > 0, |f x| ≤ C * (1 + x ^ k)) :
    Summable (takahasiMoriTerm f h z) :=
  (summable_norm_takahasiMoriTerm_of_poly_bound hh hz hf).of_norm

/-- Absolute convergence of `takahasiMoriTerm f h z` when $f$ is uniformly bounded on $(0,
\infty)$, $h > 0$, and $\mathrm{Re}(z) > 0$. -/
theorem summable_norm_takahasiMoriTerm_of_bdd {f : ℝ → ℝ} {h : ℝ} {z : ℂ} {C : ℝ}
    (hh : 0 < h) (hz : 0 < z.re) (hf : ∀ x > 0, |f x| ≤ C) :
    Summable (fun n : ℤ ↦ ‖takahasiMoriTerm f h z n‖) := by
  have hC : 0 ≤ C := (abs_nonneg (f 1)).trans (hf 1 zero_lt_one)
  refine summable_norm_takahasiMoriTerm_of_poly_bound (k := 0) hh hz ⟨C, hC, fun x hx ↦ ?_⟩
  simp only [pow_zero]; linarith [hf x hx]

end TakahasiMori

/-! ### 2. Section 3.1: Gaussian Target Profile -/

section GaussianModel

/-- Half-line Gaussian target function $f(x) = \mathrm{e}^{-x^2}$. -/
noncomputable def gaussianTarget (x : ℝ) : ℝ := Real.exp (-x ^ 2)

/-- Definitional unfolding of `LaplaceTransform.gaussianTarget`. -/
lemma gaussianTarget_def (x : ℝ) : gaussianTarget x = Real.exp (-x ^ 2) := by rfl

@[simp, grind =]
lemma gaussianTarget_zero : gaussianTarget 0 = 1 := by simp [gaussianTarget_def]

/-- `gaussianTarget 0` is nonzero ($\xi_0 = 1 \ne 0$). -/
theorem gaussianTarget_zero_ne_zero : gaussianTarget 0 ≠ 0 := by simp

/-- `gaussianTarget` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_gaussianTarget : ContDiff ℝ ∞ gaussianTarget := by
  unfold gaussianTarget; fun_prop

/-- `gaussianTarget` is integrable on $(0, \infty)$. -/
theorem integrableOn_gaussianTarget_Ioi : IntegrableOn gaussianTarget (Ioi 0) volume :=
  (integrable_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun
    (fun x _ ↦ by simp [gaussianTarget_def]) measurableSet_Ioi

/-- Pointwise derivative of `gaussianTarget`: $f'(x) = -2 x \mathrm{e}^{-x^2}$. -/
theorem hasDerivAt_gaussianTarget (x : ℝ) :
    HasDerivAt gaussianTarget (-2 * x * Real.exp (-x ^ 2)) x := by
  unfold gaussianTarget
  have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_pow 2 x).fun_neg using 1; ring
  convert hsq.exp using 1; ring

@[simp, grind =]
lemma deriv_gaussianTarget_zero : deriv gaussianTarget 0 = 0 := by
  rw [(hasDerivAt_gaussianTarget 0).deriv]; ring

/-- Small-$x$ asymptotic expansion $\mathrm{e}^{-x^2} - 1 = O(x^2)$ as $x \to 0^+$. -/
theorem isBigO_gaussianTarget_sub_one :
    (fun x : ℝ ↦ gaussianTarget x - 1) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ 2) := by
  refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [gaussianTarget_def, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x),
    abs_le]
  exact ⟨by linarith [Real.add_one_le_exp (-x ^ 2)],
    by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x)), sq_nonneg x]⟩

/-- Absolute convergence of the Takahasi–Mori quadrature series for `gaussianTarget` on
$\mathrm{Re}(z) > 0$ for any step size $h > 0$. -/
theorem summable_norm_takahasiMoriTerm_gaussianTarget {h : ℝ} {z : ℂ}
    (hh : 0 < h) (hz : 0 < z.re) :
    Summable (fun n : ℤ ↦ ‖takahasiMoriTerm gaussianTarget h z n‖) :=
  summable_norm_takahasiMoriTerm_of_bdd (C := 1) hh hz fun x _ ↦ by
    rw [gaussianTarget_def, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))

end GaussianModel

/-! ### 3. Section 3.3: Gompertz–Makeham Mortality Density -/

section GompertzMakeham

/-- Probability density function of the Gompertz–Makeham law of mortality:
$f(x) = (a + b c^{x_0 + x}) \exp\bigl(-a x - \frac{b}{\ln c} c^{x_0} (c^x - 1)\bigr)$. -/
noncomputable def gompertzMakehamPdf (a b c x₀ x : ℝ) : ℝ :=
  (a + b * c ^ (x₀ + x)) * Real.exp (-a * x - b / Real.log c * c ^ x₀ * (c ^ x - 1))

/-- Definitional unfolding of `LaplaceTransform.gompertzMakehamPdf`. -/
lemma gompertzMakehamPdf_def (a b c x₀ x : ℝ) :
    gompertzMakehamPdf a b c x₀ x =
      (a + b * c ^ (x₀ + x)) * Real.exp (-a * x - b / Real.log c * c ^ x₀ * (c ^ x - 1)) := by rfl

/-- Survival function $S(x) = \exp\bigl(-a x - \frac{b}{\ln c} c^{x_0} (c^x - 1)\bigr)$ of the
Gompertz–Makeham distribution. -/
noncomputable def gompertzMakehamSurvival (a b c x₀ x : ℝ) : ℝ :=
  Real.exp (-a * x - b / Real.log c * c ^ x₀ * (c ^ x - 1))

/-- Definitional unfolding of `LaplaceTransform.gompertzMakehamSurvival`. -/
lemma gompertzMakehamSurvival_def (a b c x₀ x : ℝ) :
    gompertzMakehamSurvival a b c x₀ x =
      Real.exp (-a * x - b / Real.log c * c ^ x₀ * (c ^ x - 1)) := by rfl

@[simp, grind =]
lemma gompertzMakehamSurvival_zero (a b c x₀ : ℝ) :
    gompertzMakehamSurvival a b c x₀ 0 = 1 := by simp [gompertzMakehamSurvival_def]

/-- For general Gompertz–Makeham parameters $a \ge 0$, $b > 0$, $c > 1$, `gompertzMakehamPdf`
agrees on $(0, \infty)$ with the canonical Gompertz–Makeham probability density
`ProbabilityTheory.gompertzMakehamPDFReal` with shape $\eta = \frac{b}{\ln c} c^{x_0}$, rate
$b_{\mathrm{GM}} = \ln c$, and Makeham background hazard $a$. -/
theorem gompertzMakehamPdf_eq_gompertzMakehamPDFReal {a b c x₀ x : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 1 < c) (hx : 0 < x) :
    gompertzMakehamPdf a b c x₀ x =
      ProbabilityTheory.gompertzMakehamPDFReal (b / Real.log c * c ^ x₀) (Real.log c) a x := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  have hη : 0 < b / Real.log c * c ^ x₀ :=
    mul_pos (div_pos hb hlog) (Real.rpow_pos_of_pos hc0 x₀)
  rw [ProbabilityTheory.gompertzMakehamPDFReal_of_pos hη hlog ha hx, gompertzMakehamPdf_def,
    ← Real.rpow_def_of_pos hc0 x, Real.rpow_add hc0]
  have hfac : b / Real.log c * c ^ x₀ * Real.log c * c ^ x + a =
      a + b * (c ^ x₀ * c ^ x) := by
    field_simp [hlog.ne']
    ring
  rw [hfac]
  congr 1; congr 1; ring

/-- For general Gompertz–Makeham parameters $a \ge 0$, $b > 0$, $c > 1$, `gompertzMakehamSurvival`
agrees on $[0, \infty)$ with `ProbabilityTheory.survivalFun` of the canonical Gompertz–Makeham
probability measure `ProbabilityTheory.gompertzMakehamMeasure`. -/
theorem gompertzMakehamSurvival_eq_survivalFun_gompertzMakehamMeasure {a b c x₀ x : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 1 < c) (hx : 0 ≤ x) :
    gompertzMakehamSurvival a b c x₀ x =
      ProbabilityTheory.survivalFun
        (ProbabilityTheory.gompertzMakehamMeasure (b / Real.log c * c ^ x₀) (Real.log c) a) x := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  have hη : 0 < b / Real.log c * c ^ x₀ :=
    mul_pos (div_pos hb hlog) (Real.rpow_pos_of_pos hc0 x₀)
  rw [ProbabilityTheory.survivalFun_gompertzMakehamMeasure_of_nonneg hη hlog ha hx,
    gompertzMakehamSurvival_def, ← Real.rpow_def_of_pos hc0 x]
  congr 1; ring

/-- In the pure Gompertz specialization $a = 0$ ($b > 0$, $c > 1$), `gompertzMakehamPdf`
agrees on $(0, \infty)$ with the canonical Gompertz probability density
`TauCeti.Probability.gompertzPDFReal` of shape $\frac{b}{\ln c} c^{x_0}$ and scale $\ln c$. -/
theorem gompertzMakehamPdf_zero_eq_gompertzPDFReal {b c x₀ x : ℝ} (hb : 0 < b) (hc : 1 < c)
    (hx : 0 < x) :
    gompertzMakehamPdf 0 b c x₀ x =
      TauCeti.Probability.gompertzPDFReal (b / Real.log c * c ^ x₀) (Real.log c) x := by
  rw [gompertzMakehamPdf_eq_gompertzMakehamPDFReal le_rfl hb hc hx,
    ProbabilityTheory.gompertzMakehamPDFReal_zero_makeham]

/-- Strict positivity of `gompertzMakehamPdf a b c x₀ x` when $a \ge 0$, $b \ge 0$, $a + b > 0$,
and $c > 1$. -/
theorem gompertzMakehamPdf_pos {a b c x₀ x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hc : 1 < c) : 0 < gompertzMakehamPdf a b c x₀ x := by
  rw [gompertzMakehamPdf_def]
  have hcpow : 0 < c ^ (x₀ + x) := Real.rpow_pos_of_pos (zero_lt_one.trans hc) _
  have hsum : 0 < a + b * c ^ (x₀ + x) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab ⊢; exact mul_pos hab hcpow
    · exact add_pos_of_pos_of_nonneg ha_pos (mul_nonneg hb hcpow.le)
  exact mul_pos hsum (Real.exp_pos _)

/-- Value of `gompertzMakehamPdf` at $0$: $f(0) = a + b c^{x_0}$. -/
@[simp, grind =]
theorem gompertzMakehamPdf_zero (a b c x₀ : ℝ) :
    gompertzMakehamPdf a b c x₀ 0 = a + b * c ^ x₀ := by simp [gompertzMakehamPdf_def]

/-- Strict positivity of `gompertzMakehamPdf a b c x₀ 0` under $a \ge 0$, $b \ge 0$, $a + b > 0$,
and $c > 1$. -/
theorem gompertzMakehamPdf_zero_pos {a b c x₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hc : 1 < c) : 0 < gompertzMakehamPdf a b c x₀ 0 :=
  gompertzMakehamPdf_pos ha hb hab hc

/-- Nonvanishing $\xi_0 = f(0) \ne 0$ for `gompertzMakehamPdf` under $a \ge 0$, $b \ge 0$,
$a + b > 0$, and $c > 1$. -/
theorem gompertzMakehamPdf_zero_ne_zero {a b c x₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hc : 1 < c) : gompertzMakehamPdf a b c x₀ 0 ≠ 0 :=
  (gompertzMakehamPdf_zero_pos ha hb hab hc).ne'

/-- For $c > 1$, the Gompertz–Makeham survival function has derivative $S'(x) = -f(x)$ everywhere
on $\mathbb{R}$. -/
theorem hasDerivAt_gompertzMakehamSurvival {a b c x₀ x : ℝ} (hc : 1 < c) :
    HasDerivAt (gompertzMakehamSurvival a b c x₀) (-gompertzMakehamPdf a b c x₀ x) x := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlog : Real.log c ≠ 0 := (Real.log_pos hc).ne'
  unfold gompertzMakehamSurvival
  have hpow : HasDerivAt (fun t : ℝ ↦ c ^ t) (c ^ x * Real.log c) x := by
    have heq : (fun t : ℝ ↦ c ^ t) = fun t : ℝ ↦ Real.exp (t * Real.log c) := by
      ext t; rw [Real.rpow_def_of_pos hc0, mul_comm]
    rw [heq, Real.rpow_def_of_pos hc0, mul_comm (Real.log c) x]
    convert ((hasDerivAt_id' x).mul_const (Real.log c)).exp using 1; ring
  have hlin : HasDerivAt (fun t : ℝ ↦ -a * t - b / Real.log c * c ^ x₀ * (c ^ t - 1))
      (-(a + b * c ^ (x₀ + x))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) x := by
      simpa using (hasDerivAt_id' x).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ ↦ b / Real.log c * c ^ x₀ * (c ^ t - 1))
        (b / Real.log c * c ^ x₀ * (c ^ x * Real.log c)) x :=
      (hpow.sub_const 1).const_mul (b / Real.log c * c ^ x₀)
    convert h1.fun_sub h2 using 1
    rw [Real.rpow_add hc0]; field_simp [hlog]; ring
  convert hlin.exp using 1
  rw [gompertzMakehamPdf_def]; ring

private lemma tendsto_gompertzMakehamSurvival_atTop {a b c x₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hc : 1 < c) :
    Tendsto (gompertzMakehamSurvival a b c x₀) atTop (𝓝 0) := by
  unfold gompertzMakehamSurvival
  refine Real.tendsto_exp_atBot.comp ?_
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [zero_div, zero_mul, sub_zero]
    exact tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (by linarith))
  · have hk : 0 < b / Real.log c * c ^ x₀ :=
      mul_pos (div_pos hb_pos hlog) (Real.rpow_pos_of_pos hc0 x₀)
    have hpow_top : Tendsto (fun x : ℝ ↦ c ^ x - 1) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one c hc).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hneg_top : Tendsto (fun x : ℝ ↦ -(b / Real.log c * c ^ x₀ * (c ^ x - 1))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (hpow_top.const_mul_atTop hk)
    refine tendsto_atBot_mono' atTop ?_ hneg_top
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hx]

/-- The Gompertz–Makeham density `gompertzMakehamPdf a b c x₀` is integrable on $(0, \infty)$ when
$a \ge 0$, $b \ge 0$, $a + b > 0$, and $c > 1$. -/
theorem integrableOn_gompertzMakehamPdf_Ioi {a b c x₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hc : 1 < c) :
    IntegrableOn (gompertzMakehamPdf a b c x₀) (Ioi 0) volume := by
  have hneg := integrableOn_Ioi_deriv_of_nonpos' (a := (0 : ℝ))
    (fun _ _ ↦ hasDerivAt_gompertzMakehamSurvival (x₀ := x₀) hc)
    (fun _ _ ↦ neg_nonpos.mpr (gompertzMakehamPdf_pos ha hb hab hc).le)
    (tendsto_gompertzMakehamSurvival_atTop ha hb hab hc)
  simpa using hneg.neg

/-- Probability density normalization $\int_0^\infty f(x)\,\mathrm{d}x = 1$ for
`gompertzMakehamPdf a b c x₀`. -/
theorem integral_gompertzMakehamPdf_Ioi {a b c x₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hc : 1 < c) :
    ∫ x in Ioi (0 : ℝ), gompertzMakehamPdf a b c x₀ x = 1 := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonpos' (a := (0 : ℝ))
    (fun _ _ ↦ hasDerivAt_gompertzMakehamSurvival (x₀ := x₀) hc)
    (fun _ _ ↦ neg_nonpos.mpr (gompertzMakehamPdf_pos ha hb hab hc).le)
    (tendsto_gompertzMakehamSurvival_atTop ha hb hab hc)
  rw [gompertzMakehamSurvival_zero, zero_sub, integral_neg] at hint
  linarith

/-- Absolute convergence of the Takahasi–Mori quadrature series for `gompertzMakehamPdf` on
$\mathrm{Re}(z) > 0$. -/
theorem summable_norm_takahasiMoriTerm_gompertzMakehamPdf {a b c x₀ h : ℝ} {z : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 < c) (hh : 0 < h) (hz : 0 < z.re) :
    Summable (fun n : ℤ ↦ ‖takahasiMoriTerm (gompertzMakehamPdf a b c x₀) h z n‖) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  refine summable_norm_takahasiMoriTerm_of_bdd (C := a + b * c ^ x₀ + Real.log c) hh hz
    fun x hx ↦ ?_
  have hcx_ge : 1 ≤ c ^ x := Real.one_le_rpow hc.le hx.le
  let k : ℝ := b / Real.log c * c ^ x₀
  have hk_nn : 0 ≤ k := mul_nonneg (div_nonneg hb hlog.le) (Real.rpow_pos_of_pos hc0 x₀).le
  have hu_nn : 0 ≤ c ^ x - 1 := sub_nonneg.mpr hcx_ge
  have hexp_ax : Real.exp (-a * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hx.le)
  have hexp_ku : Real.exp (-(k * (c ^ x - 1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk_nn hu_nn))
  have hku_exp : k * (c ^ x - 1) * Real.exp (-(k * (c ^ x - 1))) ≤ 1 := by
    simpa using pow_mul_exp_neg_le 1 (mul_nonneg hk_nn hu_nn)
  have hval_nn : 0 ≤ gompertzMakehamPdf a b c x₀ x := by
    rw [gompertzMakehamPdf_def]
    exact mul_nonneg (add_nonneg ha (mul_nonneg hb (Real.rpow_pos_of_pos hc0 _).le))
      (Real.exp_nonneg _)
  rw [abs_of_nonneg hval_nn, gompertzMakehamPdf_def, Real.rpow_add hc0]
  have hbc : b * (c ^ x₀ * c ^ x) = b * c ^ x₀ + Real.log c * (k * (c ^ x - 1)) := by
    dsimp [k]; field_simp [hlog.ne']; ring
  have hexp_split : Real.exp (-a * x - b / Real.log c * c ^ x₀ * (c ^ x - 1)) =
      Real.exp (-a * x) * Real.exp (-(k * (c ^ x - 1))) := by
    dsimp [k]; rw [sub_eq_add_neg, Real.exp_add]
  rw [hbc, hexp_split]
  have hab0 : 0 ≤ a + b * c ^ x₀ := add_nonneg ha (mul_nonneg hb (Real.rpow_pos_of_pos hc0 _).le)
  calc (a + (b * c ^ x₀ + Real.log c * (k * (c ^ x - 1)))) *
        (Real.exp (-a * x) * Real.exp (-(k * (c ^ x - 1))))
    _ = Real.exp (-a * x) * ((a + b * c ^ x₀) * Real.exp (-(k * (c ^ x - 1))) +
          Real.log c * (k * (c ^ x - 1) * Real.exp (-(k * (c ^ x - 1))))) := by ring
    _ ≤ 1 * ((a + b * c ^ x₀) * 1 + Real.log c * 1) := by
      refine mul_le_mul hexp_ax (add_le_add (mul_le_mul_of_nonneg_left hexp_ku hab0)
        (mul_le_mul_of_nonneg_left hku_exp hlog.le)) (by positivity) zero_le_one
    _ = a + b * c ^ x₀ + Real.log c := by ring

/-- Literature Gompertz–Makeham benchmark profile with $x_0 = 65$, $a = 0.0007$, $b = 0.00005$,
and $c = 10^{0.04}$. -/
noncomputable def gompertzMakehamBenchmark (x : ℝ) : ℝ :=
  gompertzMakehamPdf (7 / 10000) (5 / 100000) ((10 : ℝ) ^ (4 / 100 : ℝ)) 65 x

/-- Definitional unfolding of `LaplaceTransform.gompertzMakehamBenchmark`. -/
lemma gompertzMakehamBenchmark_def (x : ℝ) :
    gompertzMakehamBenchmark x =
      gompertzMakehamPdf (7 / 10000) (5 / 100000) ((10 : ℝ) ^ (4 / 100 : ℝ)) 65 x := by rfl

private lemma one_lt_benchmark_c : 1 < (10 : ℝ) ^ (4 / 100 : ℝ) :=
  Real.one_lt_rpow (by norm_num) (by norm_num)

/-- Strict positivity of `gompertzMakehamBenchmark`. -/
theorem gompertzMakehamBenchmark_pos (x : ℝ) : 0 < gompertzMakehamBenchmark x := by
  exact gompertzMakehamPdf_pos (by norm_num) (by norm_num) (by norm_num) one_lt_benchmark_c

/-- `gompertzMakehamBenchmark` is integrable on $(0, \infty)$ with total integral $1$, and is
nonzero at $0$. -/
theorem integral_and_ne_zero_gompertzMakehamBenchmark :
    IntegrableOn gompertzMakehamBenchmark (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), gompertzMakehamBenchmark x = 1) ∧
      gompertzMakehamBenchmark 0 ≠ 0 := by
  exact ⟨integrableOn_gompertzMakehamPdf_Ioi (by norm_num) (by norm_num) (by norm_num)
      one_lt_benchmark_c,
    integral_gompertzMakehamPdf_Ioi (by norm_num) (by norm_num) (by norm_num)
      one_lt_benchmark_c,
    gompertzMakehamPdf_zero_ne_zero (by norm_num) (by norm_num) (by norm_num)
      one_lt_benchmark_c⟩

/-- Identification of the literature benchmark `gompertzMakehamBenchmark` on $(0, \infty)$ with
the canonical `ProbabilityTheory.gompertzMakehamPDFReal` density ($a = 7/10000 > 0$). -/
theorem gompertzMakehamBenchmark_eq_gompertzMakehamPDFReal {x : ℝ} (hx : 0 < x) :
    gompertzMakehamBenchmark x =
      ProbabilityTheory.gompertzMakehamPDFReal
        (5 / 100000 / Real.log ((10 : ℝ) ^ (4 / 100 : ℝ)) *
          ((10 : ℝ) ^ (4 / 100 : ℝ)) ^ (65 : ℝ))
        (Real.log ((10 : ℝ) ^ (4 / 100 : ℝ))) (7 / 10000) x := by
  rw [gompertzMakehamBenchmark_def]
  exact gompertzMakehamPdf_eq_gompertzMakehamPDFReal (by norm_num) (by norm_num)
    one_lt_benchmark_c hx

end GompertzMakeham

end LaplaceTransform

end Papers.arxiv_2508_19095

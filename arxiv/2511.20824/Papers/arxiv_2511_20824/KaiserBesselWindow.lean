module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Kaiser–Bessel Blending Window, Truncation Geometry, and Spectral Decay

This module formalizes the three-dimensional cubical truncation geometry and the Kaiser–Bessel
blending window underlying the truncated-kernel windowed Fourier projection method for the
free-space wave equation.

First, we define the unit computational cube $B = [-1, 1]^3 \subset \mathbb{R}^3$, the difference
cube $[-2, 2]^3$, and the minimal radial/temporal truncation horizon $A = 2\sqrt{3} + \delta$,
proving compactness, Euclidean volume $8$, diameter $2\sqrt{3}$, and sharpness of
$A \ge 2\sqrt{3} + \delta$ for $\phi(A - \|x - y\|) = 1$ across $x, y \in B$.

Second, we define the Kaiser–Bessel shape parameter $b = \ln(1/\varepsilon)$, the compactly
supported bump $\phi'$ on $[0, \delta]$ normalized by $b / (\delta \sinh b)$, its globally
real-analytic interior core via ${}_0F_1(; 1; \cdot)$, its interior derivative $\phi''$, and its
antiderivative blending ramp $\phi(t) = \int_0^t \phi'(\tau)\,d\tau$.

Third, we establish the closed-form cosine integral
$\int_{-1}^1 I_0(b\sqrt{1 - s^2})\cos(a s)\,ds = 2\,\mathrm{Re}(\mathrm{sinc}\,\sqrt{a^2 - b^2})$,
deduce unit normalization $\int_0^\delta \phi'(\tau)\,d\tau = 1$ and the transition/symmetry API of
$\phi$, derive the analytical 1D forward Fourier transform of $\phi'$, and prove the super-bandlimit
spectral decay bounds together with counterexamples for the phase sign and the
$(1 - \varepsilon^2)^{-1}$ reciprocal factor.

## Main declarations

* `Papers.arxiv_2511_20824.compBox`, `Papers.arxiv_2511_20824.doubleBox`,
  `Papers.arxiv_2511_20824.truncationHorizon`, `Papers.arxiv_2511_20824.volume_real_compBox`,
  `Papers.arxiv_2511_20824.diam_compBox`: 3D cubes and minimal horizon $A = 2\sqrt{3} + \delta$.
* `Papers.arxiv_2511_20824.kbShape`, `Papers.arxiv_2511_20824.kbWindowDeriv`,
  `Papers.arxiv_2511_20824.kbWindowSmoothCore`, `Papers.arxiv_2511_20824.kbWindowSecondDeriv`,
  `Papers.arxiv_2511_20824.kbWindow`: Kaiser–Bessel window functions and smooth interior core.
* `Papers.arxiv_2511_20824.integral_kbWindowDeriv`,
  `Papers.arxiv_2511_20824.kbWindow_sub_self`,
  `Papers.arxiv_2511_20824.kbWindow_truncation_eq_one_on_doubleBox_iff`,
  `Papers.arxiv_2511_20824.kbWindow_truncation_eq_one_on_compBox_iff`: unit normalization,
  reflection symmetry, and horizon sharpness.
* `Papers.arxiv_2511_20824.forwardFourier1D`, `Papers.arxiv_2511_20824.kbFreqArg`,
  `Papers.arxiv_2511_20824.forwardFourier1D_kbWindowDeriv`,
  `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv`: analytical 1D forward Fourier
  transform of $\phi'$ and its modulus.
* `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv_le`,
  `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv_lt_weak`,
  `Papers.arxiv_2511_20824.norm_forwardFourier1D_kbWindowDeriv_le_small_eps`,
  `Papers.arxiv_2511_20824.counterexample_windowFT_neg_phase`,
  `Papers.arxiv_2511_20824.counterexample_windowFourierLem_unrepaired`: super-bandlimit decay
  bounds and errata counterexample witnesses.

## Source correspondence

* `main.tex` (`arXiv:2511.20824v1`):
  - `\label{Gmatch}`, `\label{A}`: `compBox`, `doubleBox`, `truncationHorizon`, `diam_compBox`,
    `kbWindow_truncation_eq_one_on_doubleBox_iff`, `kbWindow_truncation_eq_one_on_compBox_iff`.
  - `\label{sec:blending}`, `\label{eq:KBblending}`: `kbShape`, `kbWindowDeriv`,
    `kbWindowSmoothCore`, `kbWindowSecondDeriv`, `kbWindow`, `integral_kbWindowDeriv`,
    `strictMonoOn_kbWindow`, `kbWindow_sub_self`.
  - `\label{eq:windowFT}`: `forwardFourier1D`, `kbFreqArg`, `forwardFourier1D_kbWindowDeriv`,
    `norm_forwardFourier1D_kbWindowDeriv`, `counterexample_windowFT_neg_phase`.
  - `\label{thm:windowFourierLem}`, `\label{sec:windowFourierProof}`:
    `norm_forwardFourier1D_kbWindowDeriv_le_inv_sqrt`,
    `norm_forwardFourier1D_kbWindowDeriv_le`,
    `norm_forwardFourier1D_kbWindowDeriv_lt_weak`,
    `norm_forwardFourier1D_kbWindowDeriv_le_small_eps`,
    `counterexample_windowFourierLem_unrepaired`.

## Formalization Notes

* In `\label{eq:windowFT}` of `arXiv:2511.20824v1`, the forward Fourier integral
  $\int_{\mathbb{R}} \phi'(t) e^{i\omega t}\,dt$ over $[0, \delta]$ carries the midpoint phase
  factor $e^{+i\delta\omega/2}$ rather than $e^{-i\delta\omega/2}$
  (`forwardFourier1D_kbWindowDeriv`, witnessed at $b = 1$, $\delta = 2$, $\omega = \pi/2$ in
  `counterexample_windowFT_neg_phase`); the modulus $|\widehat{\phi'}(\omega)|$ is unchanged.
* In `\label{thm:windowFourierLem}` and `\label{sec:windowFourierProof}`
  of `arXiv:2511.20824v1`, taking reciprocals in $\sinh b = (1 - \varepsilon^2)/(2\varepsilon) <
  1/(2\varepsilon)$ gives $1/\sinh b = 2\varepsilon/(1 - \varepsilon^2) > 2\varepsilon$, so the
  bound without $(1 - \varepsilon^2)^{-1}$ fails as $\varepsilon \to 1^-$
  (`counterexample_windowFourierLem_unrepaired`). We formalize the exact $(1 - \varepsilon^2)^{-1}$
  form (`norm_forwardFourier1D_kbWindowDeriv_le`), the strict bound with $2(2b + 1)$ via
  $2b/(1 - e^{-2b}) < 2b + 1$ (`norm_forwardFourier1D_kbWindowDeriv_lt_weak`), and the $8b$ bound
  for $\varepsilon \le 1/\sqrt{2}$ (`norm_forwardFourier1D_kbWindowDeriv_le_small_eps`).
-/

public section

noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped Interval Nat Topology

namespace Papers.arxiv_2511_20824

/-! ### Three-dimensional computational cubes and minimal truncation horizon -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit computational cube $B = [-1, 1]^3 \subset \mathbb{R}^3$. -/
def compBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `compBox`. -/
theorem compBox_def :
    compBox = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Coordinatewise membership characterization for `compBox`. -/
@[simp, grind =]
theorem mem_compBox_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ compBox ↔ ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- The origin belongs to the computational cube $[-1, 1]^3$. -/
theorem zero_mem_compBox : (0 : EuclideanSpace ℝ (Fin 3)) ∈ compBox :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- The computational cube $[-1, 1]^3$ is compact in $\mathbb{R}^3$. -/
theorem isCompact_compBox : IsCompact compBox := by
  have heq : compBox = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ''
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i trivial⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ : Fin 3 ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The Euclidean volume of the computational cube $B = [-1, 1]^3$ equals $8$. -/
theorem volume_real_compBox : MeasureTheory.volume.real compBox = 8 := by
  have hpre : compBox = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    exact ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i trivial⟩
  have hmeas : NullMeasurableSet (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) volume :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  have hvol : volume compBox = ENNReal.ofReal 8 := by
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hmeas,
      MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (by norm_num)]

/-- Every point $x \in [-1, 1]^3$ has Euclidean norm at most $\sqrt{3}$. -/
theorem norm_le_sqrt_three_of_mem_compBox {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ compBox) :
    ‖x‖ ≤ Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin 3, (x i) ^ 2
      ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by nlinarith [(hx i).1, (hx i).2]
    _ = 3 := by norm_num

/-- Any two points $x, y \in [-1, 1]^3$ lie at Euclidean distance at most $2\sqrt{3}$. -/
theorem norm_sub_le_two_sqrt_three_of_mem_compBox {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ compBox) (hy : y ∈ compBox) :
    ‖x - y‖ ≤ 2 * Real.sqrt 3 := by
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ Real.sqrt 3 + Real.sqrt 3 :=
      add_le_add (norm_le_sqrt_three_of_mem_compBox hx) (norm_le_sqrt_three_of_mem_compBox hy)
    _ = 2 * Real.sqrt 3 := by ring

/-- Opposite corners $(1, 1, 1)$ and $(-1, -1, -1)$ of `compBox` realize distance $2\sqrt{3}$. -/
theorem exists_mem_compBox_norm_sub_eq :
    ∃ x ∈ compBox, ∃ y ∈ compBox, ‖x - y‖ = 2 * Real.sqrt 3 := by
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  refine ⟨p, fun _ ↦ ⟨by norm_num, by norm_num⟩, q, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have hsq : ‖p - q‖ ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
    have hcoord : ∀ i : Fin 3, (p - q) i = 2 := fun _ ↦ by simp [p, q]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    simp_rw [hcoord]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The Euclidean diameter of the computational cube $B = [-1, 1]^3$ is $2\sqrt{3}$. -/
theorem diam_compBox : Metric.diam compBox = 2 * Real.sqrt 3 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_) ?_
  · rw [dist_eq_norm]
    exact norm_sub_le_two_sqrt_three_of_mem_compBox hx hy
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_compBox_norm_sub_eq
    rw [← hxy, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem isCompact_compBox.isBounded hx hy

/-- The double-sized difference cube $[-2, 2]^3 \subset \mathbb{R}^3$. -/
def doubleBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (-2 : ℝ) 2}

/-- Definitional unfolding of `doubleBox`. -/
theorem doubleBox_def :
    doubleBox = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-2 : ℝ) 2} := by
  rfl

/-- Coordinatewise membership characterization for `doubleBox`. -/
@[simp, grind =]
theorem mem_doubleBox_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ doubleBox ↔ ∀ i : Fin 3, x i ∈ Set.Icc (-2 : ℝ) 2 := by
  rfl

/-- Differences of points in $[-1, 1]^3$ lie in $[-2, 2]^3$. -/
theorem sub_mem_doubleBox_of_mem_compBox {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ compBox) (hy : y ∈ compBox) :
    x - y ∈ doubleBox := fun i ↦ by
  change x i - y i ∈ Set.Icc (-2 : ℝ) 2
  exact ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩

/-- Every point $x \in [-2, 2]^3$ has Euclidean norm at most $2\sqrt{3}$. -/
theorem norm_le_two_sqrt_three_of_mem_doubleBox {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ doubleBox) :
    ‖x‖ ≤ 2 * Real.sqrt 3 := by
  have hsq : ‖x‖ ^ 2 ≤ (2 * Real.sqrt 3) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ∑ i : Fin 3, (x i) ^ 2
        ≤ ∑ _ : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by nlinarith [(hx i).1, (hx i).2]
      _ = 2 ^ 2 * 3 := by norm_num
  exact le_of_sq_le_sq hsq (by positivity)

/-- The corner $(2, 2, 2) \in [-2, 2]^3$ attains the maximal Euclidean norm $2\sqrt{3}$. -/
theorem exists_mem_doubleBox_norm_eq :
    ∃ x ∈ doubleBox, ‖x‖ = 2 * Real.sqrt 3 := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  refine ⟨v, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have hsq : ‖v‖ ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
    have hcoord : ∀ i : Fin 3, v i = 2 := fun _ ↦ rfl
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    simp_rw [hcoord]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Minimal spatial/history truncation horizon $A = 2\sqrt{3} + \delta$ for blending width
$\delta$. -/
def truncationHorizon (δ : ℝ) : ℝ := 2 * Real.sqrt 3 + δ

/-- Definitional unfolding of `truncationHorizon`. -/
theorem truncationHorizon_def (δ : ℝ) : truncationHorizon δ = 2 * Real.sqrt 3 + δ := by
  rfl

/-- Subtracting $\delta$ from `truncationHorizon δ` recovers the cube diameter $2\sqrt{3}$. -/
@[simp, grind =]
theorem truncationHorizon_sub_self (δ : ℝ) : truncationHorizon δ - δ = 2 * Real.sqrt 3 := by
  unfold truncationHorizon; ring

/-- For $\delta \ge 0$, the truncation horizon $2\sqrt{3} + \delta$ is strictly positive. -/
theorem truncationHorizon_pos {δ : ℝ} (hδ : 0 ≤ δ) : 0 < truncationHorizon δ := by
  unfold truncationHorizon; positivity

/-! ### Kaiser–Bessel shape parameter, derivative bump, and smooth interior core -/

/-- The Kaiser–Bessel shape parameter $b = \ln(1 / \varepsilon)$ associated with tolerance
$\varepsilon$. -/
def kbShape (ε : ℝ) : ℝ := Real.log (1 / ε)

/-- Definitional unfolding of `kbShape`. -/
theorem kbShape_def (ε : ℝ) : kbShape ε = Real.log (1 / ε) := by
  rfl

/-- For $0 < \varepsilon < 1$, the shape parameter $b = \ln(1 / \varepsilon)$ is strictly
positive. -/
theorem kbShape_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < kbShape ε :=
  Real.log_pos (one_lt_one_div hε0 hε1)

/-- Identity $e^{-b} = \varepsilon$ for $b = \ln(1 / \varepsilon)$ and $\varepsilon > 0$. -/
theorem exp_neg_kbShape {ε : ℝ} (hε0 : 0 < ε) : Real.exp (-kbShape ε) = ε := by
  rw [kbShape_def, one_div, Real.log_inv, neg_neg, Real.exp_log hε0]

/-- Exact hyperbolic sine $\sinh(\ln(1 / \varepsilon)) = (1 - \varepsilon^2) / (2\varepsilon)$ for
$\varepsilon > 0$. -/
theorem sinh_kbShape {ε : ℝ} (hε0 : 0 < ε) :
    Real.sinh (kbShape ε) = (1 - ε ^ 2) / (2 * ε) := by
  rw [Real.sinh_eq, exp_neg_kbShape hε0, kbShape_def, Real.exp_log (one_div_pos.mpr hε0)]
  field_simp [hε0.ne']

/-- The Kaiser–Bessel window derivative bump $\phi'(t)$, equal to
$\frac{b}{\delta \sinh b} I_0\bigl(b\sqrt{1 - (2t/\delta - 1)^2}\bigr)$ on $[0, \delta]$ and $0$
outside $[0, \delta]$. -/
def kbWindowDeriv (b δ t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ δ then
    (b / (δ * Real.sinh b)) * Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2))
  else
    0

/-- Definitional unfolding of `kbWindowDeriv`. -/
theorem kbWindowDeriv_def (b δ t : ℝ) :
    kbWindowDeriv b δ t =
      if 0 ≤ t ∧ t ≤ δ then
        (b / (δ * Real.sinh b)) * Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2))
      else
        0 := by
  rfl

/-- Formula for `kbWindowDeriv` on the support interval $[0, \delta]$. -/
theorem kbWindowDeriv_of_mem_Icc {b δ t : ℝ} (ht : t ∈ Set.Icc 0 δ) :
    kbWindowDeriv b δ t =
      (b / (δ * Real.sinh b)) * Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2)) := by
  rw [kbWindowDeriv_def]
  split_ifs with h
  · rfl
  · exact absurd ht h

/-- `kbWindowDeriv` vanishes for $t < 0$. -/
theorem kbWindowDeriv_of_lt_zero {b δ t : ℝ} (ht : t < 0) : kbWindowDeriv b δ t = 0 := by
  rw [kbWindowDeriv_def]
  split_ifs with h
  · linarith [h.1]
  · rfl

/-- `kbWindowDeriv` vanishes for $t > \delta$. -/
theorem kbWindowDeriv_of_gt {b δ t : ℝ} (ht : δ < t) : kbWindowDeriv b δ t = 0 := by
  rw [kbWindowDeriv_def]
  split_ifs with h
  · linarith [h.2]
  · rfl

/-- Endpoint value $\phi'(0) = b / (\delta \sinh b)$ for $\delta > 0$, exhibiting the jump at
$t = 0$. -/
theorem kbWindowDeriv_zero_left {b δ : ℝ} (hδ : 0 < δ) :
    kbWindowDeriv b δ 0 = b / (δ * Real.sinh b) := by
  rw [kbWindowDeriv_of_mem_Icc ⟨le_rfl, hδ.le⟩]; simp

/-- Endpoint value $\phi'(\delta) = b / (\delta \sinh b)$ for $\delta > 0$, exhibiting the jump at
$t = \delta$. -/
theorem kbWindowDeriv_self {b δ : ℝ} (hδ : 0 < δ) :
    kbWindowDeriv b δ δ = b / (δ * Real.sinh b) := by
  rw [kbWindowDeriv_of_mem_Icc ⟨hδ.le, le_rfl⟩]
  have hdiv : 2 * δ / δ - 1 = 1 := by field_simp [hδ.ne']; ring
  simp [hdiv]

/-- Midpoint reflection symmetry $\phi'(\delta - t) = \phi'(t)$ for all real $b, \delta, t$. -/
theorem kbWindowDeriv_sub_self (b δ t : ℝ) :
    kbWindowDeriv b δ (δ - t) = kbWindowDeriv b δ t := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp [kbWindowDeriv_def]
  · simp only [kbWindowDeriv_def]
    have hmem : (0 ≤ δ - t ∧ δ - t ≤ δ) ↔ (0 ≤ t ∧ t ≤ δ) :=
      ⟨fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩,
       fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩
    have hsq : (2 * (δ - t) / δ - 1) ^ 2 = (2 * t / δ - 1) ^ 2 := by field_simp [hδ]; ring
    simp only [hmem, hsq]

/-- Strict positivity of `kbWindowDeriv b δ` on $[0, \delta]$ when $b > 0$ and $\delta > 0$. -/
theorem kbWindowDeriv_pos_of_mem_Icc {b δ t : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc 0 δ) :
    0 < kbWindowDeriv b δ t := by
  rw [kbWindowDeriv_of_mem_Icc ht]
  have hsinh : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hbessel : 0 < Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2)) :=
    Real.besselI_zero_left_pos _
  positivity

/-- Nonnegativity of `kbWindowDeriv b δ t` on all of $\mathbb{R}$ when $b \ge 0$ and
$\delta \ge 0$. -/
theorem kbWindowDeriv_nonneg {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (t : ℝ) :
    0 ≤ kbWindowDeriv b δ t := by
  rw [kbWindowDeriv_def]
  split_ifs with ht
  · have hsinh : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
    have hbessel : 0 < Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2)) :=
      Real.besselI_zero_left_pos _
    positivity
  · exact le_rfl

/-- `kbWindowDeriv b δ` is continuous on the closed interval $[0, \delta]$. -/
theorem continuousOn_kbWindowDeriv_Icc (b δ : ℝ) :
    ContinuousOn (kbWindowDeriv b δ) (Set.Icc 0 δ) := by
  have hb0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcont : Continuous fun t : ℝ ↦
      (b / (δ * Real.sinh b)) * Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2)) := by
    fun_prop
  exact hcont.continuousOn.congr fun t ht ↦ kbWindowDeriv_of_mem_Icc ht

/-- `kbWindowDeriv b δ` has compact support contained in $[0, \delta]$. -/
theorem hasCompactSupport_kbWindowDeriv (b δ : ℝ) :
    HasCompactSupport (kbWindowDeriv b δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc 0 δ) isCompact_Icc
    fun t ht ↦ ?_
  rw [Function.mem_support, kbWindowDeriv_def] at ht
  split_ifs at ht with h
  · exact h
  · exact absurd rfl ht

/-- `kbWindowDeriv b δ` is Bochner integrable on all of $\mathbb{R}$. -/
theorem integrable_kbWindowDeriv (b δ : ℝ) :
    MeasureTheory.Integrable (kbWindowDeriv b δ) := by
  have hb0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcont : Continuous fun t : ℝ ↦
      (b / (δ * Real.sinh b)) * Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2)) := by
    fun_prop
  have hind : kbWindowDeriv b δ = (Set.Icc 0 δ).indicator (fun t : ℝ ↦
      (b / (δ * Real.sinh b)) * Real.besselI 0 (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2))) := by
    ext t; simp [kbWindowDeriv_def, Set.indicator_apply, Set.mem_Icc]
  rw [hind, MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  exact hcont.integrableOn_Icc

/-- `kbWindowDeriv b δ` is interval-integrable on every interval $[u, v] \subset \mathbb{R}$. -/
theorem intervalIntegrable_kbWindowDeriv (b δ u v : ℝ) :
    IntervalIntegrable (kbWindowDeriv b δ) MeasureTheory.volume u v :=
  (integrable_kbWindowDeriv b δ).intervalIntegrable

/-- Globally $C^\infty$ (real-analytic) extension of the interior formula of `kbWindowDeriv`,
obtained from $I_0(w) = {}_0F_1(; 1; w^2 / 4)$ so that the square root cancels identically on
$[0, \delta]$. -/
def kbWindowSmoothCore (b δ t : ℝ) : ℝ :=
  (b / (δ * Real.sinh b)) *
    (Complex.regularizedHGFun 0 {(1 : ℂ)}
      (((b ^ 2 * (1 - (2 * t / δ - 1) ^ 2) / 4 : ℝ)) : ℂ)).re

/-- Definitional unfolding of `kbWindowSmoothCore`. -/
theorem kbWindowSmoothCore_def (b δ t : ℝ) :
    kbWindowSmoothCore b δ t =
      (b / (δ * Real.sinh b)) *
        (Complex.regularizedHGFun 0 {(1 : ℂ)}
          (((b ^ 2 * (1 - (2 * t / δ - 1) ^ 2) / 4 : ℝ)) : ℂ)).re := by
  rfl

open scoped ContDiff in
/-- `kbWindowSmoothCore b δ` is $C^\infty$-smooth on all of $\mathbb{R}$. -/
theorem contDiff_kbWindowSmoothCore (b δ : ℝ) :
    ContDiff ℝ ∞ (kbWindowSmoothCore b δ) := by
  have hF_c : ContDiff ℂ ∞ (Complex.regularizedHGFun 0 {(1 : ℂ)}) :=
    contDiff_iff_contDiffAt.mpr fun z ↦ (Complex.analyticAt_regularizedHGFun_zero z).contDiffAt
  have hF_r : ContDiff ℝ ∞ (Complex.regularizedHGFun 0 {(1 : ℂ)}) := hF_c.restrict_scalars ℝ
  have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ b ^ 2 * (1 - (2 * t / δ - 1) ^ 2) / 4) := by fun_prop
  exact contDiff_const.mul
    (Complex.reCLM.contDiff.comp (hF_r.comp (Complex.ofRealCLM.contDiff.comp hpoly)))

/-- On $[0, \delta]$ with $\delta > 0$, `kbWindowDeriv b δ` coincides pointwise with
`kbWindowSmoothCore b δ`. -/
theorem kbWindowDeriv_eq_smoothCore_on_Icc {b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc 0 δ) :
    kbWindowDeriv b δ t = kbWindowSmoothCore b δ t := by
  rw [kbWindowDeriv_of_mem_Icc ht, kbWindowSmoothCore_def, Real.besselI_eq_rpow_mul]
  have hnonneg : 0 ≤ 1 - (2 * t / δ - 1) ^ 2 := by
    have h1 : 0 ≤ 2 * t / δ := div_nonneg (by linarith [ht.1]) hδ.le
    have h2 : 2 * t / δ ≤ 2 := (div_le_iff₀ hδ).mpr (by linarith [ht.2])
    nlinarith
  have harg : (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2) / 2) ^ 2 =
      b ^ 2 * (1 - (2 * t / δ - 1) ^ 2) / 4 := by
    calc (b * Real.sqrt (1 - (2 * t / δ - 1) ^ 2) / 2) ^ 2
        = b ^ 2 * (Real.sqrt (1 - (2 * t / δ - 1) ^ 2)) ^ 2 / 4 := by ring
      _ = b ^ 2 * (1 - (2 * t / δ - 1) ^ 2) / 4 := by rw [Real.sq_sqrt hnonneg]
  simp [harg]

/-- Interior derivative $\phi''(t)$ of `kbWindowDeriv` on $[0, \delta]$, extended by $0$ outside
$[0, \delta]$. -/
def kbWindowSecondDeriv (b δ t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ δ then deriv (kbWindowSmoothCore b δ) t else 0

/-- Definitional unfolding of `kbWindowSecondDeriv`. -/
theorem kbWindowSecondDeriv_def (b δ t : ℝ) :
    kbWindowSecondDeriv b δ t =
      if 0 ≤ t ∧ t ≤ δ then deriv (kbWindowSmoothCore b δ) t else 0 := by
  rfl

/-- At every interior point $t \in (0, \delta)$, `kbWindowDeriv b δ` has derivative
`kbWindowSecondDeriv b δ t`. -/
theorem hasDerivAt_kbWindowDeriv_on_Ioo {b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Ioo 0 δ) :
    HasDerivAt (kbWindowDeriv b δ) (kbWindowSecondDeriv b δ t) t := by
  have hev : kbWindowDeriv b δ =ᶠ[𝓝 t] kbWindowSmoothCore b δ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      kbWindowDeriv_eq_smoothCore_on_Icc hδ ⟨hs.1.le, hs.2.le⟩
  have hdiff : DifferentiableAt ℝ (kbWindowSmoothCore b δ) t :=
    ((contDiff_kbWindowSmoothCore b δ).differentiable (by simp)).differentiableAt
  have hd : kbWindowSecondDeriv b δ t = deriv (kbWindowSmoothCore b δ) t := by
    rw [kbWindowSecondDeriv_def]
    split_ifs with h
    · rfl
    · exact absurd ⟨ht.1.le, ht.2.le⟩ h
  rw [hd]
  exact hdiff.hasDerivAt.congr_of_eventuallyEq hev

/-- `kbWindowSecondDeriv b δ` is continuous on the closed interval $[0, \delta]$, including both
endpoints. -/
theorem continuousOn_kbWindowSecondDeriv_Icc (b δ : ℝ) :
    ContinuousOn (kbWindowSecondDeriv b δ) (Set.Icc 0 δ) := by
  have hcont : Continuous (deriv (kbWindowSmoothCore b δ)) :=
    (contDiff_kbWindowSmoothCore b δ).continuous_deriv (by simp)
  exact hcont.continuousOn.congr fun t ht ↦ by
    rw [kbWindowSecondDeriv_def]
    split_ifs with h
    · rfl
    · exact absurd ht h

/-- The Kaiser–Bessel blending function $\phi(t) = \int_0^t \phi'(\tau)\,d\tau$. -/
def kbWindow (b δ t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, kbWindowDeriv b δ τ

/-- Definitional unfolding of `kbWindow`. -/
theorem kbWindow_def (b δ t : ℝ) :
    kbWindow b δ t = ∫ τ in (0 : ℝ)..t, kbWindowDeriv b δ τ := by
  rfl

/-! ### Closed-form Kaiser–Bessel cosine and Fourier integrals -/

/-- One-dimensional forward Fourier transform $\widehat{f}(\omega) = \int_{\mathbb{R}} f(t)
e^{i\omega t}\,dt$ following the sign convention of the source paper. -/
def forwardFourier1D (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

/-- Definitional unfolding of `forwardFourier1D`. -/
theorem forwardFourier1D_def (f : ℝ → ℂ) (ω : ℝ) :
    forwardFourier1D f ω = ∫ t : ℝ, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rfl

/-- Complex frequency argument $\sqrt{(\delta\omega/2)^2 - b^2}$ of the Kaiser–Bessel Fourier
transform, real outside $(-2|b|/|\delta|, 2|b|/|\delta|)$ and purely imaginary inside. -/
def kbFreqArg (b δ ω : ℝ) : ℂ :=
  if |b| ≤ |δ * ω / 2| then
    (Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2) : ℂ)
  else
    Complex.I * (Real.sqrt (b ^ 2 - (δ * ω / 2) ^ 2) : ℂ)

/-- Definitional unfolding of `kbFreqArg`. -/
theorem kbFreqArg_def (b δ ω : ℝ) :
    kbFreqArg b δ ω =
      if |b| ≤ |δ * ω / 2| then
        (Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2) : ℂ)
      else
        Complex.I * (Real.sqrt (b ^ 2 - (δ * ω / 2) ^ 2) : ℂ) := by
  rfl

/-- Algebraic square identity $(\mathrm{kbFreqArg}(b, \delta, \omega))^2 = (\delta\omega/2)^2 - b^2$
across both real and imaginary branches. -/
theorem kbFreqArg_sq (b δ ω : ℝ) :
    (kbFreqArg b δ ω) ^ 2 = (((δ * ω / 2) ^ 2 - b ^ 2 : ℝ) : ℂ) := by
  rw [kbFreqArg_def]
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr h))]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (le_of_not_ge h)))]
    push_cast; ring

private lemma hasSum_sinc_of_sq_eq_ofReal {z : ℂ} {r : ℝ} (hz : z ^ 2 = (r : ℂ)) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ n * r ^ n / (Nat.factorial (2 * n + 1) : ℝ) : ℝ) : ℂ))
      (Complex.sinc z) := by
  refine (Complex.hasSum_sinc z).congr_fun fun n ↦ ?_
  rw [pow_mul, hz, ← Complex.ofReal_pow]
  push_cast; rfl

private lemma sinc_im_eq_zero_of_sq_eq_ofReal {z : ℂ} {r : ℝ} (hz : z ^ 2 = (r : ℂ)) :
    (Complex.sinc z).im = 0 := by
  refine (Complex.hasSum_im (hasSum_sinc_of_sq_eq_ofReal hz)).unique ?_
  simpa only [Complex.ofReal_im] using hasSum_zero

private lemma hasSum_sinc_re_of_sq_eq_ofReal {z : ℂ} {r : ℝ} (hz : z ^ 2 = (r : ℂ)) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * r ^ n / (Nat.factorial (2 * n + 1) : ℝ))
      (Complex.sinc z).re := by
  simpa only [Complex.ofReal_re] using Complex.hasSum_re (hasSum_sinc_of_sq_eq_ofReal hz)

/-- Because `Complex.sinc` is an even entire function with real Maclaurin coefficients, its value at
`kbFreqArg b δ ω` is always real. -/
@[simp]
theorem sinc_kbFreqArg_im (b δ ω : ℝ) : (Complex.sinc (kbFreqArg b δ ω)).im = 0 :=
  sinc_im_eq_zero_of_sq_eq_ofReal (kbFreqArg_sq b δ ω)

private lemma integral_one_sub_sq_pow_mul_pow_even (k : ℕ) :
    ∀ m : ℕ, ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ k * s ^ (2 * m) =
      2 * (4 : ℝ) ^ k * (k ! : ℝ) * ((2 * m)! : ℝ) * ((m + k)! : ℝ) /
        ((m ! : ℝ) * ((2 * (m + k) + 1)! : ℝ)) := by
  induction k with
  | zero =>
    intro m
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [one_pow, hodd, Nat.factorial_succ (2 * m)]
    have hm1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm2 : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
    have hm3 : ((2 * m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hm1, hm2, hm3]; ring
  | succ k ih =>
    intro m
    let u : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (k + 1)
    let u' : ℝ → ℝ := fun s ↦ -(2 * (k + 1 : ℝ)) * ((1 - s ^ 2) ^ k * s)
    let v : ℝ → ℝ := fun s ↦ s ^ (2 * m + 1) / (2 * m + 1 : ℝ)
    let v' : ℝ → ℝ := fun s ↦ s ^ (2 * m)
    have hu : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt u (u' s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_sub 1
      convert h1.pow (k + 1) using 1
      simp only [u']; push_cast; ring
    have hv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt v (v' s) s := fun s _ ↦ by
      have hpos : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      convert (hasDerivAt_pow (2 * m + 1) s).div_const (2 * m + 1 : ℝ) using 1
      simp only [v', add_tsub_cancel_right]; push_cast; field_simp [hpos]
    have hu' : IntervalIntegrable u' volume (-1) 1 :=
      (by fun_prop : Continuous u').intervalIntegrable _ _
    have hv' : IntervalIntegrable v' volume (-1) 1 :=
      (by fun_prop : Continuous v').intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hu_end : u 1 * v 1 - u (-1) * v (-1) = 0 := by simp [u, zero_pow (Nat.succ_ne_zero k)]
    have hprod : (fun s : ℝ ↦ u' s * v s) = fun s : ℝ ↦
        -(2 * (k + 1 : ℝ) / (2 * m + 1 : ℝ)) * ((1 - s ^ 2) ^ k * s ^ (2 * (m + 1))) := by
      ext s
      have hexp : s * s ^ (2 * m + 1) = s ^ (2 * (m + 1)) := by
        rw [← pow_succ', show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      calc u' s * v s
          = -(2 * (k + 1 : ℝ) / (2 * m + 1 : ℝ)) * ((1 - s ^ 2) ^ k * (s * s ^ (2 * m + 1))) := by
            simp only [u', v]; ring
        _ = -(2 * (k + 1 : ℝ) / (2 * m + 1 : ℝ)) * ((1 - s ^ 2) ^ k * s ^ (2 * (m + 1))) := by
            rw [hexp]
    change ∫ s in (-1 : ℝ)..1, u s * v' s = _
    rw [hibp, hu_end, zero_sub, hprod, intervalIntegral.integral_const_mul, ih (m + 1)]
    rw [show m + 1 + k = m + (k + 1) by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ m, Nat.factorial_succ k]
    have h1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : ((2 * (m + (k + 1)) + 1)! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (2 * (m + (k + 1)) + 1).factorial_ne_zero
    push_cast; field_simp [h1, h2, h3, h4]; ring

private lemma integral_besselI_zero_sqrt_mul_pow_even (b : ℝ) (m : ℕ) :
    ∫ s in (-1 : ℝ)..1, Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * s ^ (2 * m) =
      ∑' k : ℕ, 2 * (b ^ 2) ^ k * ((2 * m)! : ℝ) * ((m + k)! : ℝ) /
        ((k ! : ℝ) * (m ! : ℝ) * ((2 * (m + k) + 1)! : ℝ)) := by
  let f : ℕ → ℝ → ℝ := fun k s ↦
    ((b ^ 2 / 4) ^ k / ((k ! : ℝ) * (k ! : ℝ))) * ((1 - s ^ 2) ^ k * s ^ (2 * m))
  let bound : ℕ → ℝ := fun k ↦ (b ^ 2 / 4) ^ k / (k ! : ℝ)
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) (volume.restrict (Ι (-1 : ℝ) 1)) :=
    fun k ↦ (by fun_prop : Continuous (f k)).aestronglyMeasurable
  have hf_bound : ∀ k : ℕ, ∀ᵐ s ∂volume, s ∈ Ι (-1 : ℝ) 1 → ‖f k s‖ ≤ bound k := fun k ↦ by
    refine ae_of_all _ fun s hs ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have h1 : 0 ≤ 1 - s ^ 2 := by linarith
    have h2 : 1 - s ^ 2 ≤ 1 := by linarith [sq_nonneg s]
    have hp1 : (1 - s ^ 2) ^ k ≤ 1 := pow_le_one₀ h1 h2
    have hp2_nn : 0 ≤ s ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) m
    have hp2 : s ^ (2 * m) ≤ 1 := by rw [pow_mul]; exact pow_le_one₀ (sq_nonneg s) hs2
    have hp_nonneg : 0 ≤ (1 - s ^ 2) ^ k * s ^ (2 * m) := mul_nonneg (pow_nonneg h1 k) hp2_nn
    have hp_le : (1 - s ^ 2) ^ k * s ^ (2 * m) ≤ 1 := by
      calc (1 - s ^ 2) ^ k * s ^ (2 * m) ≤ 1 * 1 := mul_le_mul hp1 hp2 hp2_nn zero_le_one
        _ = 1 := mul_one 1
    have hfac : (k ! : ℝ) ≤ (k ! : ℝ) * (k ! : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_le_of_lt k.factorial_pos)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hp_nonneg)]
    calc ((b ^ 2 / 4) ^ k / ((k ! : ℝ) * (k ! : ℝ))) * ((1 - s ^ 2) ^ k * s ^ (2 * m))
        ≤ ((b ^ 2 / 4) ^ k / ((k ! : ℝ) * (k ! : ℝ))) * 1 := by gcongr
      _ = (b ^ 2 / 4) ^ k / ((k ! : ℝ) * (k ! : ℝ)) := mul_one _
      _ ≤ (b ^ 2 / 4) ^ k / (k ! : ℝ) := by gcongr
  have hbound_sum : ∀ᵐ s ∂volume, s ∈ Ι (-1 : ℝ) 1 → Summable bound :=
    ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial (b ^ 2 / 4)
  have hf_sum : ∀ᵐ s ∂volume, s ∈ Ι (-1 : ℝ) 1 →
      HasSum (fun k ↦ f k s) (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * s ^ (2 * m)) := by
    refine ae_of_all _ fun s hs ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hbessel := (Real.hasSum_besselI_natCast 0 (b * Real.sqrt (1 - s ^ 2))).mul_right
      (s ^ (2 * m))
    rw [Nat.cast_zero] at hbessel
    refine hbessel.congr_fun fun k ↦ ?_
    simp only [f, add_zero]
    have hpow : (b * Real.sqrt (1 - s ^ 2) / 2) ^ (2 * k) = (b ^ 2 / 4) ^ k * (1 - s ^ 2) ^ k := by
      rw [pow_mul, ← mul_pow]
      congr 1
      calc (b * Real.sqrt (1 - s ^ 2) / 2) ^ 2
          = (b ^ 2 / 4) * (Real.sqrt (1 - s ^ 2)) ^ 2 := by ring
        _ = (b ^ 2 / 4) * (1 - s ^ 2) := by rw [Real.sq_sqrt h1]
    rw [hpow]; ring
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ bound k)
    hf_meas hf_bound hbound_sum intervalIntegrable_const hf_sum
  rw [← hint.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [f, intervalIntegral.integral_const_mul, integral_one_sub_sq_pow_mul_pow_even]
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hmk : ((2 * (m + k) + 1)! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * (m + k) + 1).factorial_ne_zero
  have hpow4 : (b ^ 2 / 4) ^ k * (4 : ℝ) ^ k = (b ^ 2) ^ k := by rw [← mul_pow]; ring
  calc ((b ^ 2 / 4) ^ k / ((k ! : ℝ) * (k ! : ℝ))) *
        (2 * (4 : ℝ) ^ k * (k ! : ℝ) * ((2 * m)! : ℝ) * ((m + k)! : ℝ) /
          ((m ! : ℝ) * ((2 * (m + k) + 1)! : ℝ)))
      = 2 * ((b ^ 2 / 4) ^ k * (4 : ℝ) ^ k) * ((2 * m)! : ℝ) * ((m + k)! : ℝ) /
          ((k ! : ℝ) * (m ! : ℝ) * ((2 * (m + k) + 1)! : ℝ)) := by field_simp [hk, hm, hmk]
    _ = 2 * (b ^ 2) ^ k * ((2 * m)! : ℝ) * ((m + k)! : ℝ) /
          ((k ! : ℝ) * (m ! : ℝ) * ((2 * (m + k) + 1)! : ℝ)) := by rw [hpow4]

private lemma tsum_bessel_cos_double (a b : ℝ) :
    (∑' m : ℕ, ∑' k : ℕ, 2 * (-1 : ℝ) ^ m * (a ^ 2) ^ m * (b ^ 2) ^ k *
      ((m + k)! : ℝ) / ((m ! : ℝ) * (k ! : ℝ) * ((2 * (m + k) + 1)! : ℝ))) =
      2 * ∑' n : ℕ, (-1 : ℝ) ^ n * (a ^ 2 - b ^ 2) ^ n / ((2 * n + 1)! : ℝ) := by
  let F : ℕ × ℕ → ℝ := fun mk ↦
    2 * (-1 : ℝ) ^ mk.1 * (a ^ 2) ^ mk.1 * (b ^ 2) ^ mk.2 * ((mk.1 + mk.2)! : ℝ) /
      ((mk.1 ! : ℝ) * (mk.2 ! : ℝ) * ((2 * (mk.1 + mk.2) + 1)! : ℝ))
  have hf1 : Summable (fun m : ℕ ↦ ‖2 * (a ^ 2) ^ m / (m ! : ℝ)‖) :=
    ((Real.summable_pow_div_factorial (a ^ 2)).mul_left 2).congr fun m ↦ by
      rw [← mul_div_assoc, Real.norm_of_nonneg (by positivity)]
  have hf2 : Summable (fun k : ℕ ↦ ‖(b ^ 2) ^ k / (k ! : ℝ)‖) :=
    (Real.summable_pow_div_factorial (b ^ 2)).congr fun k ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
  have hF_summable : Summable F := by
    refine (summable_mul_of_summable_norm hf1 hf2).of_norm_bounded fun mk ↦ ?_
    have hfac : ((mk.1 + mk.2)! : ℝ) ≤ ((2 * (mk.1 + mk.2) + 1)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hdiv_le : ((mk.1 + mk.2)! : ℝ) / ((2 * (mk.1 + mk.2) + 1)! : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hfac
    have hsign : |(-1 : ℝ) ^ mk.1| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [Real.norm_eq_abs]
    have habs : |F mk| = (2 * (a ^ 2) ^ mk.1 / (mk.1 ! : ℝ)) * ((b ^ 2) ^ mk.2 / (mk.2 ! : ℝ)) *
        (((mk.1 + mk.2)! : ℝ) / ((2 * (mk.1 + mk.2) + 1)! : ℝ)) := by
      simp only [F]
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, hsign, mul_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a ^ 2) ^ mk.1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b ^ 2) ^ mk.2),
        Nat.abs_cast, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast]
      ring
    rw [habs]
    exact mul_le_of_le_one_right (by positivity) hdiv_le
  change (∑' m : ℕ, ∑' k : ℕ, F (m, k)) = _
  have hsig :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_summable).tsum_sigma'
      fun n ↦ (hasSum_fintype _).summable
  dsimp only [Function.comp_def] at hsig
  rw [← hF_summable.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F,
    hsig]
  have hdiag : ∀ n : ℕ, (∑ x : Finset.antidiagonal n, F x.val) =
      2 * ((-1 : ℝ) ^ n * (a ^ 2 - b ^ 2) ^ n / ((2 * n + 1)! : ℝ)) := fun n ↦ by
    rw [Finset.sum_coe_sort (Finset.antidiagonal n) F,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m k ↦ F (m, k))]
    have hterm : ∀ m ∈ Finset.range (n + 1), F (m, n - m) =
        (2 * (-1 : ℝ) ^ n / ((2 * n + 1)! : ℝ)) *
          ((a ^ 2) ^ m * (-b ^ 2) ^ (n - m) * (n.choose m : ℝ)) := fun m hm ↦ by
      have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hadd : m + (n - m) = n := Nat.add_sub_of_le hle
      have hchoose : ((n.choose m : ℕ) : ℝ) * (m ! : ℝ) * ((n - m)! : ℝ) = (n ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hsign : (-1 : ℝ) ^ n * (-b ^ 2) ^ (n - m) = (-1 : ℝ) ^ m * (b ^ 2) ^ (n - m) := by
        have hneg : (-b ^ 2 : ℝ) ^ (n - m) = (-1 : ℝ) ^ (n - m) * (b ^ 2) ^ (n - m) := by
          rw [← mul_pow]; ring_nf
        rw [hneg, ← mul_assoc, ← pow_add, show n + (n - m) = 2 * (n - m) + m by omega,
          pow_add, pow_mul]
        norm_num
      simp only [F, hadd]
      have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hnm_ne : ((n - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
      have hn_ne : ((2 * n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n + 1).factorial_ne_zero
      calc 2 * (-1 : ℝ) ^ m * (a ^ 2) ^ m * (b ^ 2) ^ (n - m) * (n ! : ℝ) /
            ((m ! : ℝ) * ((n - m)! : ℝ) * ((2 * n + 1)! : ℝ))
          = 2 * ((-1 : ℝ) ^ m * (b ^ 2) ^ (n - m)) * (a ^ 2) ^ m *
              ((n.choose m : ℝ) * (m ! : ℝ) * ((n - m)! : ℝ)) /
              ((m ! : ℝ) * ((n - m)! : ℝ) * ((2 * n + 1)! : ℝ)) := by rw [hchoose]; ring
        _ = (2 * (-1 : ℝ) ^ n / ((2 * n + 1)! : ℝ)) *
              ((a ^ 2) ^ m * (-b ^ 2) ^ (n - m) * (n.choose m : ℝ)) := by
            rw [← hsign]; field_simp [hm_ne, hnm_ne, hn_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (a ^ 2) (-b ^ 2) n]; ring
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype (L := .unconditional _)]
  exact hdiag n

/-- **Closed-form Kaiser–Bessel cosine integral.** For any real $a, b$ and any $z \in \mathbb{C}$
with $z^2 = a^2 - b^2$,
$\int_{-1}^1 I_0(b\sqrt{1 - s^2}) \cos(a s)\,ds = 2\,\mathrm{Re}(\mathrm{sinc}\,z)$. -/
theorem integral_besselI_zero_sqrt_mul_cos (a b : ℝ) {z : ℂ}
    (hz : z ^ 2 = (((a ^ 2 - b ^ 2 : ℝ)) : ℂ)) :
    ∫ s in (-1 : ℝ)..1, Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.cos (a * s) =
      2 * (Complex.sinc z).re := by
  have hb_bound : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) ≤ Real.besselI 0 b := fun s hs ↦ by
    have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h2 : 1 - s ^ 2 ≤ 1 := by linarith [sq_nonneg s]
    have hs1 := Real.hasSum_besselI_natCast 0 (b * Real.sqrt (1 - s ^ 2))
    have hs2 := Real.hasSum_besselI_natCast 0 b
    rw [Nat.cast_zero] at hs1 hs2
    refine hasSum_le (fun k ↦ ?_) hs1 hs2
    simp only [add_zero]
    have hle : (b * Real.sqrt (1 - s ^ 2) / 2) ^ (2 * k) ≤ (b / 2) ^ (2 * k) := by
      rw [pow_mul, pow_mul]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
      calc (b * Real.sqrt (1 - s ^ 2) / 2) ^ 2
          = (b / 2) ^ 2 * (Real.sqrt (1 - s ^ 2)) ^ 2 := by ring
        _ = (b / 2) ^ 2 * (1 - s ^ 2) := by rw [Real.sq_sqrt h1]
        _ ≤ (b / 2) ^ 2 * 1 := by gcongr
        _ = (b / 2) ^ 2 := mul_one _
    gcongr
  let g : ℕ → ℝ → ℝ := fun m s ↦
    ((-1 : ℝ) ^ m * a ^ (2 * m) / ((2 * m)! : ℝ)) *
      (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * s ^ (2 * m))
  let gbound : ℕ → ℝ := fun m ↦ Real.besselI 0 b * (|a| ^ (2 * m) / ((2 * m)! : ℝ))
  have hb0_cont : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hg_meas : ∀ m : ℕ, AEStronglyMeasurable (g m) (volume.restrict (Ι (-1 : ℝ) 1)) :=
    fun m ↦ (by fun_prop : Continuous (g m)).aestronglyMeasurable
  have hg_bound : ∀ m : ℕ, ∀ᵐ s ∂volume, s ∈ Ι (-1 : ℝ) 1 → ‖g m s‖ ≤ gbound m := fun m ↦ by
    refine ae_of_all _ fun s hs ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hs_Icc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hs_pow : |s ^ (2 * m)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) (abs_le.mpr hs_Icc)
    have hb_pos : 0 < Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) := Real.besselI_zero_left_pos _
    have habs_a : |(-1 : ℝ) ^ m * a ^ (2 * m)| = |a| ^ (2 * m) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
    have hprod_le : Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * |s ^ (2 * m)| ≤
        Real.besselI 0 b * 1 :=
      mul_le_mul (hb_bound s hs_Icc) hs_pow (abs_nonneg _) (Real.besselI_zero_left_pos b).le
    rw [Real.norm_eq_abs, abs_mul, abs_div, habs_a, Nat.abs_cast, abs_mul, abs_of_pos hb_pos]
    calc (|a| ^ (2 * m) / ((2 * m)! : ℝ)) *
          (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * |s ^ (2 * m)|)
        ≤ (|a| ^ (2 * m) / ((2 * m)! : ℝ)) * (Real.besselI 0 b * 1) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = gbound m := by simp only [gbound]; ring
  have hgbound_sum : ∀ᵐ s ∂volume, s ∈ Ι (-1 : ℝ) 1 → Summable gbound :=
    ae_of_all _ fun _ _ ↦ (Real.hasSum_cosh |a|).summable.mul_left (Real.besselI 0 b)
  have hg_sum : ∀ᵐ s ∂volume, s ∈ Ι (-1 : ℝ) 1 →
      HasSum (fun m ↦ g m s) (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.cos (a * s)) := by
    refine ae_of_all _ fun s _ ↦ ?_
    refine ((Real.hasSum_cos (a * s)).mul_left
      (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)))).congr_fun fun m ↦ ?_
    simp only [g, mul_pow]; ring
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ ↦ gbound m)
    hg_meas hg_bound hgbound_sum intervalIntegrable_const hg_sum
  rw [← hint.tsum_eq]
  have hrow : ∀ m : ℕ, ∫ s in (-1 : ℝ)..1, g m s =
      ∑' k : ℕ, 2 * (-1 : ℝ) ^ m * (a ^ 2) ^ m * (b ^ 2) ^ k *
        ((m + k)! : ℝ) / ((m ! : ℝ) * (k ! : ℝ) * ((2 * (m + k) + 1)! : ℝ)) := fun m ↦ by
    simp only [g, intervalIntegral.integral_const_mul, integral_besselI_zero_sqrt_mul_pow_even,
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_mul]
    have h2m : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
    have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hmk : ((2 * (m + k) + 1)! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (2 * (m + k) + 1).factorial_ne_zero
    field_simp [h2m, hk, hm, hmk]
  simp_rw [hrow, tsum_bessel_cos_double, (hasSum_sinc_re_of_sq_eq_ofReal hz).tsum_eq]

private lemma sinc_I_mul_ofReal {b : ℝ} (hb : b ≠ 0) :
    Complex.sinc (Complex.I * (b : ℂ)) = ((Real.sinh b / b : ℝ) : ℂ) := by
  have hne : Complex.I * (b : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)
  rw [Complex.sinc_of_ne_zero hne, mul_comm Complex.I (b : ℂ), Complex.sin_mul_I,
    ← Complex.ofReal_sinh]
  push_cast
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hb]

private lemma integral_besselI_zero_sqrt (b : ℝ) (hb : b ≠ 0) :
    ∫ s in (-1 : ℝ)..1, Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) = 2 * Real.sinh b / b := by
  have hz : (Complex.I * (b : ℂ)) ^ 2 = (((0 ^ 2 - b ^ 2 : ℝ)) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hcos := integral_besselI_zero_sqrt_mul_cos 0 b hz
  simp only [zero_mul, Real.cos_zero, mul_one, sinc_I_mul_ofReal hb, Complex.ofReal_re] at hcos
  rw [hcos]; ring

/-- **Unit-integral normalization of `kbWindowDeriv`.** For $\delta > 0$ and $b \ne 0$,
$\int_0^\delta \phi'(\tau)\,d\tau = 1$. -/
theorem integral_kbWindowDeriv {b δ : ℝ} (hδ : 0 < δ) (hb : b ≠ 0) :
    ∫ τ in (0 : ℝ)..δ, kbWindowDeriv b δ τ = 1 := by
  have hcongr : ∫ τ in (0 : ℝ)..δ, kbWindowDeriv b δ τ =
      ∫ τ in (0 : ℝ)..δ, (b / (δ * Real.sinh b)) *
        Real.besselI 0 (b * Real.sqrt (1 - ((2 / δ) * τ - 1) ^ 2)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hδ.le] at hτ
    rw [kbWindowDeriv_of_mem_Icc hτ, show 2 * τ / δ - 1 = 2 / δ * τ - 1 by ring]
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (fun s : ℝ ↦ Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)))
    (div_ne_zero two_ne_zero hδ.ne') (a := 0) (b := δ) 1
  have hend1 : 2 / δ * 0 - 1 = (-1 : ℝ) := by ring
  have hend2 : 2 / δ * δ - 1 = (1 : ℝ) := by field_simp [hδ.ne']; ring
  rw [hend1, hend2, smul_eq_mul] at hsub
  rw [hsub, integral_besselI_zero_sqrt b hb]
  have hsinh : Real.sinh b ≠ 0 := Real.sinh_ne_zero.mpr hb
  field_simp [hδ.ne', hb, hsinh]

/-! ### Properties of the Kaiser–Bessel blending ramp `kbWindow` -/

/-- `kbWindow b δ t = 0` for all $t \le 0$. -/
theorem kbWindow_of_nonpos {b δ t : ℝ} (ht : t ≤ 0) : kbWindow b δ t = 0 := by
  rw [kbWindow_def]
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · have hae : ∀ᵐ τ ∂volume, τ ∈ Ι (0 : ℝ) t → kbWindowDeriv b δ τ = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ))] with τ hτ0 hτ
      rw [Set.uIoc_of_ge hlt.le] at hτ
      exact kbWindowDeriv_of_lt_zero (lt_of_le_of_ne hτ.2 hτ0)
    rw [intervalIntegral.integral_congr_ae hae]
    simp

/-- `kbWindow b δ t = 1` for all $t \ge \delta$ when $\delta > 0$ and $b \ne 0$. -/
theorem kbWindow_of_ge {b δ t : ℝ} (hδ : 0 < δ) (hb : b ≠ 0) (ht : δ ≤ t) :
    kbWindow b δ t = 1 := by
  have hzero : ∫ τ in Set.Ioc δ t, kbWindowDeriv b δ τ = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Set.Ioc δ t) ↦
      kbWindowDeriv_of_gt hτ.1
  rw [kbWindow_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_kbWindowDeriv b δ 0 δ) (intervalIntegrable_kbWindowDeriv b δ δ t),
    integral_kbWindowDeriv hδ hb, intervalIntegral.integral_of_le ht, hzero, add_zero]

/-- `kbWindow b δ` is strictly increasing on $[0, \delta]$ when $b > 0$ and $\delta > 0$. -/
theorem strictMonoOn_kbWindow {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    StrictMonoOn (kbWindow b δ) (Set.Icc 0 δ) := by
  intro x hx y hy hxy
  have hsplit : kbWindow b δ y - kbWindow b δ x = ∫ τ in x..y, kbWindowDeriv b δ τ := by
    rw [kbWindow_def, kbWindow_def, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kbWindowDeriv b δ 0 x) (intervalIntegrable_kbWindowDeriv b δ x y)]
    ring
  have hsub : Set.Icc x y ⊆ Set.Icc 0 δ := fun τ hτ ↦ ⟨hx.1.trans hτ.1, hτ.2.trans hy.2⟩
  have hpos : 0 < ∫ τ in x..y, kbWindowDeriv b δ τ :=
    intervalIntegral.integral_pos hxy ((continuousOn_kbWindowDeriv_Icc b δ).mono hsub)
      (fun τ hτ ↦ (kbWindowDeriv_pos_of_mem_Icc hb hδ (hsub ⟨hτ.1.le, hτ.2⟩)).le)
      ⟨x, ⟨le_rfl, hxy.le⟩, kbWindowDeriv_pos_of_mem_Icc hb hδ hx⟩
  linarith

/-- `kbWindow b δ` is monotone nondecreasing on all of $\mathbb{R}$ when $b > 0$ and
$\delta > 0$. -/
theorem monotone_kbWindow {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    Monotone (kbWindow b δ) := by
  intro x y hxy
  have hsplit : kbWindow b δ y - kbWindow b δ x = ∫ τ in x..y, kbWindowDeriv b δ τ := by
    rw [kbWindow_def, kbWindow_def, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kbWindowDeriv b δ 0 x) (intervalIntegrable_kbWindowDeriv b δ x y)]
    ring
  have hnn : 0 ≤ ∫ τ in x..y, kbWindowDeriv b δ τ :=
    intervalIntegral.integral_nonneg hxy fun τ _ ↦ kbWindowDeriv_nonneg hb.le hδ.le τ
  linarith

/-- `kbWindow b δ` is nonnegative everywhere on $\mathbb{R}$ for $b > 0$ and $\delta > 0$. -/
theorem kbWindow_nonneg {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ kbWindow b δ t := by
  rcases le_total t 0 with ht | ht
  · rw [kbWindow_of_nonpos ht]
  · simpa [kbWindow_of_nonpos le_rfl] using monotone_kbWindow hb hδ ht

/-- `kbWindow b δ` is bounded above by $1$ everywhere on $\mathbb{R}$ for $b > 0$ and
$\delta > 0$. -/
theorem kbWindow_le_one {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (t : ℝ) :
    kbWindow b δ t ≤ 1 := by
  rcases le_total δ t with ht | ht
  · rw [kbWindow_of_ge hδ hb.ne' ht]
  · simpa [kbWindow_of_ge hδ hb.ne' le_rfl] using monotone_kbWindow hb hδ ht

/-- For $b > 0$ and $\delta > 0$, `kbWindow b δ t = 0` if and only if $t \le 0$. -/
theorem kbWindow_eq_zero_iff {b δ t : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    kbWindow b δ t = 0 ↔ t ≤ 0 := by
  refine ⟨fun h0 ↦ ?_, kbWindow_of_nonpos⟩
  by_contra hnot
  push Not at hnot
  let u := min t δ
  have hu_pos : 0 < u := lt_min hnot hδ
  have hlt : 0 < kbWindow b δ u := by
    simpa [kbWindow_of_nonpos le_rfl] using
      strictMonoOn_kbWindow hb hδ ⟨le_rfl, hδ.le⟩ ⟨hu_pos.le, min_le_right t δ⟩ hu_pos
  have hle : kbWindow b δ u ≤ kbWindow b δ t := monotone_kbWindow hb hδ (min_le_left t δ)
  linarith

/-- For $b > 0$ and $\delta > 0$, `kbWindow b δ t = 1` if and only if $\delta \le t$. -/
theorem kbWindow_eq_one_iff {b δ t : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    kbWindow b δ t = 1 ↔ δ ≤ t := by
  refine ⟨fun h1 ↦ ?_, kbWindow_of_ge hδ hb.ne'⟩
  by_contra hnot
  push Not at hnot
  let u := max t 0
  have hu_lt : u < δ := max_lt hnot hδ
  have hlt : kbWindow b δ u < 1 := by
    simpa [kbWindow_of_ge hδ hb.ne' le_rfl] using
      strictMonoOn_kbWindow hb hδ ⟨le_max_right t 0, hu_lt.le⟩ ⟨hδ.le, le_rfl⟩ hu_lt
  have hle : kbWindow b δ t ≤ kbWindow b δ u := monotone_kbWindow hb hδ (le_max_left t 0)
  linarith

/-- Reflection identity $\phi(\delta - t) = 1 - \phi(t)$ for all $t \in \mathbb{R}$ when
$\delta > 0$ and $b \ne 0$. -/
theorem kbWindow_sub_self {b δ : ℝ} (hδ : 0 < δ) (hb : b ≠ 0) (t : ℝ) :
    kbWindow b δ (δ - t) = 1 - kbWindow b δ t := by
  have hsub := intervalIntegral.integral_comp_sub_left (kbWindowDeriv b δ) δ (a := t) (b := δ)
  rw [sub_self] at hsub
  simp_rw [kbWindowDeriv_sub_self] at hsub
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_kbWindowDeriv b δ 0 t) (intervalIntegrable_kbWindowDeriv b δ t δ)
  rw [integral_kbWindowDeriv hδ hb] at hadj
  rw [kbWindow_def, ← hsub, kbWindow_def]
  linarith

/-- `kbWindow b δ` is continuous on all of $\mathbb{R}$. -/
theorem continuous_kbWindow (b δ : ℝ) : Continuous (kbWindow b δ) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_kbWindowDeriv b δ) 0

/-- At every interior point $t \in (0, \delta)$, `kbWindow b δ` has derivative
`kbWindowDeriv b δ t`. -/
theorem hasDerivAt_kbWindow_on_Ioo {b δ t : ℝ} (ht : t ∈ Set.Ioo 0 δ) :
    HasDerivAt (kbWindow b δ) (kbWindowDeriv b δ t) t :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_kbWindowDeriv b δ 0 t)
    (integrable_kbWindowDeriv b δ).aestronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousOn_kbWindowDeriv_Icc b δ).continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- **Sharpness of the truncation horizon on `doubleBox`.** For $b > 0$ and $\delta > 0$,
$\phi(A - \|x\|) = 1$ holds for every $x \in [-2, 2]^3$ if and only if
$2\sqrt{3} + \delta \le A$. -/
theorem kbWindow_truncation_eq_one_on_doubleBox_iff {b δ A : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    (∀ x ∈ doubleBox, kbWindow b δ (A - ‖x‖) = 1) ↔ truncationHorizon δ ≤ A := by
  simp_rw [kbWindow_eq_one_iff hb hδ, truncationHorizon_def]
  refine ⟨fun hall ↦ ?_, fun hA x hx ↦ ?_⟩
  · obtain ⟨v, hv, hnorm⟩ := exists_mem_doubleBox_norm_eq
    linarith [hall v hv]
  · linarith [norm_le_two_sqrt_three_of_mem_doubleBox hx]

/-- **Sharpness of the truncation horizon on `compBox` pairs.** For $b > 0$ and $\delta > 0$,
$\phi(A - \|x - y\|) = 1$ holds for all $x, y \in [-1, 1]^3$ if and only if
$2\sqrt{3} + \delta \le A$. -/
theorem kbWindow_truncation_eq_one_on_compBox_iff {b δ A : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    (∀ x ∈ compBox, ∀ y ∈ compBox, kbWindow b δ (A - ‖x - y‖) = 1) ↔ truncationHorizon δ ≤ A := by
  refine ⟨fun hall ↦ ?_, fun hA x hx y hy ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hnorm⟩ := exists_mem_compBox_norm_sub_eq
    have h1 := (kbWindow_eq_one_iff hb hδ).mp (hall x hx y hy)
    rw [truncationHorizon_def]; linarith
  · exact (kbWindow_truncation_eq_one_on_doubleBox_iff hb hδ).mpr hA (x - y)
      (sub_mem_doubleBox_of_mem_compBox hx hy)

/-! ### Analytical 1D forward Fourier transform of `kbWindowDeriv` -/

/-- **Analytical forward Fourier transform of `kbWindowDeriv`.** For $\delta > 0$ and $b \ne 0$,
$\int_{\mathbb{R}} \phi'(t) e^{i\omega t}\,dt = \frac{b e^{i\delta\omega/2}}{\sinh b}\,
\mathrm{sinc}\sqrt{(\delta\omega/2)^2 - b^2}$. -/
theorem forwardFourier1D_kbWindowDeriv {b δ : ℝ} (hδ : 0 < δ) (hb : b ≠ 0) (ω : ℝ) :
    forwardFourier1D (fun t ↦ (kbWindowDeriv b δ t : ℂ)) ω =
      ((b / Real.sinh b : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((δ * ω / 2 : ℝ) : ℂ)) *
          Complex.sinc (kbFreqArg b δ ω) := by
  rw [forwardFourier1D_def]
  have hsupp : ∫ t : ℝ, (kbWindowDeriv b δ t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      ∫ t in (0 : ℝ)..δ, (kbWindowDeriv b δ t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le hδ.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have h0 : kbWindowDeriv b δ t = 0 := by
      rw [kbWindowDeriv_def]
      split_ifs with h
      · exact absurd h ht
      · rfl
    simp [h0]
  rw [hsupp]
  have hcongr : ∫ t in (0 : ℝ)..δ, (kbWindowDeriv b δ t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      (((b / (δ * Real.sinh b) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((δ * ω / 2 : ℝ) : ℂ))) *
        ∫ t in (0 : ℝ)..δ, (Real.besselI 0 (b * Real.sqrt (1 - ((2 / δ) * t - 1) ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((δ * ω / 2 : ℝ) : ℂ) * (((2 / δ) * t - 1 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hδ.le] at ht
    rw [kbWindowDeriv_of_mem_Icc ht]
    have hexp : Complex.I * (ω : ℂ) * (t : ℂ) =
        Complex.I * ((δ * ω / 2 : ℝ) : ℂ) +
          Complex.I * ((δ * ω / 2 : ℝ) : ℂ) * (((2 / δ) * t - 1 : ℝ) : ℂ) := by
      push_cast; field_simp [hδ.ne']; ring
    rw [hexp, Complex.exp_add, show 2 * t / δ - 1 = (2 / δ) * t - 1 by ring]
    push_cast; ring
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (fun s : ℝ ↦ (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) : ℂ) *
      Complex.exp (Complex.I * ((δ * ω / 2 : ℝ) : ℂ) * (s : ℂ)))
    (div_ne_zero two_ne_zero hδ.ne') (a := 0) (b := δ) 1
  have hend1 : 2 / δ * 0 - 1 = (-1 : ℝ) := by ring
  have hend2 : 2 / δ * δ - 1 = (1 : ℝ) := by field_simp [hδ.ne']; ring
  rw [hend1, hend2, Complex.real_smul] at hsub
  rw [hsub]
  set a : ℝ := δ * ω / 2
  have hb0_cont : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have heuler : ∫ s in (-1 : ℝ)..1, (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) : ℂ) *
        Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) =
      ((∫ s in (-1 : ℝ)..1, Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.cos (a * s) : ℝ) : ℂ)
        + Complex.I *
      ((∫ s in (-1 : ℝ)..1,
        Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.sin (a * s) : ℝ) : ℂ) := by
    have hfun : (fun s : ℝ ↦ (Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) : ℂ) *
          Complex.exp (Complex.I * (a : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦
          (((Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.cos (a * s) : ℝ)) : ℂ) +
            Complex.I *
              (((Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.sin (a * s) : ℝ)) : ℂ) := by
      ext s
      rw [show Complex.I * (a : ℂ) * (s : ℂ) = ((a * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hfun, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦
        (((Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.cos (a * s) : ℝ)) : ℂ))
          |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I *
        (((Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.sin (a * s) : ℝ)) : ℂ))
          |>.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hodd : ∫ s in (-1 : ℝ)..1, Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.sin (a * s) =
      0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun s : ℝ ↦ Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.sin (a * s))
      (a := -1) (b := 1)
    rw [neg_neg] at hneg
    have hcongr_neg : (∫ s in (-1 : ℝ)..1,
          Real.besselI 0 (b * Real.sqrt (1 - (-s) ^ 2)) * Real.sin (a * (-s))) =
        -(∫ s in (-1 : ℝ)..1, Real.besselI 0 (b * Real.sqrt (1 - s ^ 2)) * Real.sin (a * s)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [mul_neg, Real.sin_neg]
    linarith
  have hsinc_real : (((Complex.sinc (kbFreqArg b δ ω)).re : ℝ) : ℂ) =
      Complex.sinc (kbFreqArg b δ ω) := by
    apply Complex.ext <;> simp [sinc_kbFreqArg_im]
  rw [heuler, hodd, Complex.ofReal_zero, mul_zero, add_zero,
    integral_besselI_zero_sqrt_mul_cos a b (kbFreqArg_sq b δ ω), Complex.ofReal_mul, hsinc_real]
  have hsinh : (Real.sinh b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hb)
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  push_cast; field_simp [hsinh, hδC]

/-- Counterexample showing that at $b = 1 = \ln(1 / e^{-1})$, $\delta = 2$, and $\omega = \pi/2$,
the forward Fourier transform $\int_{\mathbb{R}} \phi'(t) e^{i\omega t}\,dt$ does not equal the
expression with negative phase factor $e^{-i\delta\omega/2}$. -/
theorem counterexample_windowFT_neg_phase :
    forwardFourier1D (fun t ↦ (kbWindowDeriv 1 2 t : ℂ)) (Real.pi / 2) ≠
      ((1 / Real.sinh 1 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ)) *
          Complex.sinc (kbFreqArg 1 2 (Real.pi / 2)) := by
  rw [forwardFourier1D_kbWindowDeriv (by norm_num) one_ne_zero (Real.pi / 2)]
  intro heq
  have hsinh : ((1 / Real.sinh 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sinh_ne_zero.mpr one_ne_zero))
  have harg : kbFreqArg 1 2 (Real.pi / 2) = (Real.sqrt ((Real.pi / 2) ^ 2 - 1) : ℂ) := by
    rw [kbFreqArg_def]
    have hcond : |(1 : ℝ)| ≤ |2 * (Real.pi / 2) / 2| := by
      rw [abs_of_pos zero_lt_one, abs_of_pos (by positivity)]
      linarith [Real.pi_gt_three]
    split_ifs
    congr 1; congr 1; ring
  set r : ℝ := Real.sqrt ((Real.pi / 2) ^ 2 - 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [Real.pi_gt_three])
  have hr_lt_pi : r < Real.pi := by
    have hpi_pos : 0 < Real.pi / 2 := by positivity
    have hlt : r < Real.pi / 2 := by
      rw [← Real.sqrt_sq hpi_pos.le]
      exact Real.sqrt_lt_sqrt (by nlinarith [Real.pi_gt_three]) (by linarith)
    linarith [Real.pi_gt_three]
  have hsinc_ne : Complex.sinc (kbFreqArg 1 2 (Real.pi / 2)) ≠ 0 := by
    rw [harg, Complex.sinc_ofReal]
    refine Complex.ofReal_ne_zero.mpr ?_
    rw [Real.sinc_of_ne_zero hr_pos.ne']
    exact div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hr_pos hr_lt_pi).ne' hr_pos.ne'
  have hexp_eq : Complex.exp (Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ)) :=
    mul_left_cancel₀ hsinh (mul_right_cancel₀ hsinc_ne heq)
  have hp : Complex.exp (Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [show -Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ) =
      -(Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ)) by ring,
    Complex.exp_neg, hp] at hexp_eq
  have hI_sq : Complex.I * Complex.I = 1 := by
    calc Complex.I * Complex.I
        = Complex.I * Complex.I⁻¹ := congrArg (Complex.I * ·) hexp_eq
      _ = 1 := mul_inv_cancel₀ Complex.I_ne_zero
  rw [Complex.I_mul_I] at hI_sq
  norm_num at hI_sq

/-- Exact modulus of the forward Fourier transform of `kbWindowDeriv` for $\delta > 0$ and
$b > 0$. -/
theorem norm_forwardFourier1D_kbWindowDeriv {b δ : ℝ} (hδ : 0 < δ) (hb : 0 < b) (ω : ℝ) :
    ‖forwardFourier1D (fun t ↦ (kbWindowDeriv b δ t : ℂ)) ω‖ =
      (b / Real.sinh b) * ‖Complex.sinc (kbFreqArg b δ ω)‖ := by
  rw [forwardFourier1D_kbWindowDeriv hδ hb.ne' ω, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * ((δ * ω / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (δ * ω / 2)
  have hpos : 0 < b / Real.sinh b := div_pos hb (Real.sinh_pos_iff.mpr hb)
  rw [hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-! ### Super-bandlimit spectral decay bounds for `kbWindowDeriv` -/

/-- Above the bandlimit $2b / \delta < |\omega|$, the Fourier transform modulus satisfies
$\|\widehat{\phi'}(\omega)\| \le \frac{b}{\sinh b} \bigl((\delta\omega/2)^2 - b^2\bigr)^{-1/2}$. -/
theorem norm_forwardFourier1D_kbWindowDeriv_le_inv_sqrt {b δ ω : ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hω : 2 * b / δ < |ω|) :
    ‖forwardFourier1D (fun t ↦ (kbWindowDeriv b δ t : ℂ)) ω‖ ≤
      (b / Real.sinh b) / Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2) := by
  rw [norm_forwardFourier1D_kbWindowDeriv hδ hb ω]
  have hlt : b < |δ * ω / 2| := by
    rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(div_lt_iff₀ hδ).mp hω]
  have hcond : |b| ≤ |δ * ω / 2| := (abs_of_pos hb).symm ▸ hlt.le
  have harg : kbFreqArg b δ ω = (Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2) : ℂ) := by
    rw [kbFreqArg_def]
    split_ifs
    rfl
  set r : ℝ := Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2)
  have hr_pos : 0 < r :=
    Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq.mpr ((abs_of_pos hb).symm ▸ hlt)))
  have hsinc_le : ‖Complex.sinc (kbFreqArg b δ ω)‖ ≤ 1 / r := by
    rw [harg, Complex.sinc_ofReal, Complex.norm_real, Real.norm_eq_abs,
      Real.sinc_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one r) hr_pos.le
  have hcoeff : 0 ≤ b / Real.sinh b := (div_pos hb (Real.sinh_pos_iff.mpr hb)).le
  calc (b / Real.sinh b) * ‖Complex.sinc (kbFreqArg b δ ω)‖
      ≤ (b / Real.sinh b) * (1 / r) := mul_le_mul_of_nonneg_left hsinc_le hcoeff
    _ = (b / Real.sinh b) / r := by ring

/-- Strict elementary inequality $2b / (1 - e^{-2b}) < 2b + 1$ for every $b > 0$. -/
theorem two_mul_div_one_sub_exp_neg_two_lt {b : ℝ} (hb : 0 < b) :
    2 * b / (1 - Real.exp (-2 * b)) < 2 * b + 1 := by
  have hexp_gt : 2 * b + 1 < Real.exp (2 * b) := Real.add_one_lt_exp (by positivity)
  have hprod : (2 * b + 1) * Real.exp (-2 * b) < 1 := by
    calc (2 * b + 1) * Real.exp (-2 * b)
        < Real.exp (2 * b) * Real.exp (-2 * b) :=
          mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-2 * b))
      _ = 1 := by rw [← Real.exp_add]; simp
  have hden_pos : 0 < 1 - Real.exp (-2 * b) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * b < 0)]
  exact (div_lt_iff₀ hden_pos).mpr (by linarith)

/-- Strict bound $b / \sinh b < (2b + 1)\varepsilon$ for $b = \ln(1 / \varepsilon)$ and
$0 < \varepsilon < 1$. -/
theorem kbShape_div_sinh_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    kbShape ε / Real.sinh (kbShape ε) < (2 * kbShape ε + 1) * ε := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  have hexp2 : ε ^ 2 = Real.exp (-2 * kbShape ε) := by
    calc ε ^ 2 = (Real.exp (-kbShape ε)) ^ 2 := by rw [exp_neg_kbShape hε0]
      _ = Real.exp (-kbShape ε + -kbShape ε) := by rw [sq, ← Real.exp_add]
      _ = Real.exp (-2 * kbShape ε) := by congr 1; ring
  have hden : 1 - ε ^ 2 ≠ 0 := by nlinarith
  have hrew : kbShape ε / Real.sinh (kbShape ε) =
      (2 * kbShape ε / (1 - Real.exp (-2 * kbShape ε))) * ε := by
    rw [sinh_kbShape hε0, ← hexp2]
    field_simp [hε0.ne', hden]
  rw [hrew]
  exact mul_lt_mul_of_pos_right (two_mul_div_one_sub_exp_neg_two_lt hb) hε0

private lemma kb_bandlimit_sqrt_bound {b δ θ ω : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hθ : 1 < θ)
    (hω : 2 * b / (δ * Real.sqrt (1 - 1 / θ ^ 2)) ≤ |ω|) :
    2 * b / δ < |ω| ∧
      1 / Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2) ≤ 2 * θ / (δ * |ω|) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hθ2_gt : 1 < θ ^ 2 := one_lt_pow₀ hθ two_ne_zero
  have hsub_pos : 0 < 1 - 1 / θ ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hθ2_gt)
  have hsub_lt : 1 - 1 / θ ^ 2 < 1 := by linarith [show (0 : ℝ) < 1 / θ ^ 2 by positivity]
  have hsqrt_pos : 0 < Real.sqrt (1 - 1 / θ ^ 2) := Real.sqrt_pos.mpr hsub_pos
  have hsqrt_lt : Real.sqrt (1 - 1 / θ ^ 2) < 1 := by
    calc Real.sqrt (1 - 1 / θ ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt hsub_pos.le hsub_lt
      _ = 1 := Real.sqrt_one
  have hω_gt : 2 * b / δ < |ω| := by
    refine lt_of_lt_of_le ?_ hω
    have hmul_lt : δ * Real.sqrt (1 - 1 / θ ^ 2) < δ := by
      simpa using mul_lt_mul_of_pos_left hsqrt_lt hδ
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hmul_lt
  have hω_pos : 0 < |ω| := lt_trans (by positivity) hω_gt
  have hb_le : b ≤ (δ * |ω| / 2) * Real.sqrt (1 - 1 / θ ^ 2) := by
    linarith [(div_le_iff₀ (mul_pos hδ hsqrt_pos)).mp hω]
  have hbsq : b ^ 2 ≤ (δ * ω / 2) ^ 2 * (1 - 1 / θ ^ 2) := by
    have h2 := pow_le_pow_left₀ hb.le hb_le 2
    rw [mul_pow, Real.sq_sqrt hsub_pos.le, div_pow, mul_pow, sq_abs, ← mul_pow, ← div_pow] at h2
    exact h2
  have hbsq' : b ^ 2 ≤ (δ * ω / 2) ^ 2 - (δ * ω / 2) ^ 2 / θ ^ 2 := by
    have hdist : (δ * ω / 2) ^ 2 * (1 - 1 / θ ^ 2) =
        (δ * ω / 2) ^ 2 - (δ * ω / 2) ^ 2 / θ ^ 2 := by ring
    linarith
  have hdiff_ge : (δ * |ω| / (2 * θ)) ^ 2 ≤ (δ * ω / 2) ^ 2 - b ^ 2 := by
    have hsq_abs : (δ * |ω| / (2 * θ)) ^ 2 = (δ * ω / 2) ^ 2 / θ ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [hsq_abs]; linarith
  have hpos_lhs : 0 < δ * |ω| / (2 * θ) := by positivity
  have hsqrt_ge : δ * |ω| / (2 * θ) ≤ Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2) := by
    rw [← Real.sqrt_sq hpos_lhs.le]; exact Real.sqrt_le_sqrt hdiff_ge
  refine ⟨hω_gt, ?_⟩
  calc 1 / Real.sqrt ((δ * ω / 2) ^ 2 - b ^ 2)
      ≤ 1 / (δ * |ω| / (2 * θ)) := one_div_le_one_div_of_le hpos_lhs hsqrt_ge
    _ = 2 * θ / (δ * |ω|) := by field_simp [hδ.ne', hω_pos.ne', hθ_pos.ne']

/-- **Super-bandlimit Fourier decay bound (exact $(1 - \varepsilon^2)^{-1}$ form).**
For $\delta > 0$, $0 < \varepsilon < 1$, $\theta > 1$, and
$|\omega| \ge \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}$ with $b = \ln(1 / \varepsilon)$,
$\|\widehat{\phi'}(\omega)\| \le \frac{4b\theta}{\delta(1 - \varepsilon^2)} \cdot
\frac{\varepsilon}{|\omega|}$. -/
theorem norm_forwardFourier1D_kbWindowDeriv_le {δ ε θ ω : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hθ : 1 < θ)
    (hω : 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) ≤ |ω|) :
    ‖forwardFourier1D (fun t ↦ (kbWindowDeriv (kbShape ε) δ t : ℂ)) ω‖ ≤
      (4 * kbShape ε * θ / (δ * (1 - ε ^ 2))) * (ε / |ω|) := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  obtain ⟨hω_gt, hinv⟩ := kb_bandlimit_sqrt_bound hb hδ hθ hω
  have hω_pos : 0 < |ω| := lt_trans (by positivity) hω_gt
  have hbase := norm_forwardFourier1D_kbWindowDeriv_le_inv_sqrt hδ hb hω_gt
  have hcoeff_pos : 0 ≤ kbShape ε / Real.sinh (kbShape ε) :=
    (div_pos hb (Real.sinh_pos_iff.mpr hb)).le
  have hden : 1 - ε ^ 2 ≠ 0 := by nlinarith
  calc ‖forwardFourier1D (fun t ↦ (kbWindowDeriv (kbShape ε) δ t : ℂ)) ω‖
      ≤ (kbShape ε / Real.sinh (kbShape ε)) *
          (1 / Real.sqrt ((δ * ω / 2) ^ 2 - (kbShape ε) ^ 2)) := by
        simpa [div_eq_mul_inv] using hbase
    _ ≤ (kbShape ε / Real.sinh (kbShape ε)) * (2 * θ / (δ * |ω|)) :=
        mul_le_mul_of_nonneg_left hinv hcoeff_pos
    _ = (4 * kbShape ε * θ / (δ * (1 - ε ^ 2))) * (ε / |ω|) := by
        rw [sinh_kbShape hε0]; field_simp [hδ.ne', hε0.ne', hden, hω_pos.ne']; ring

/-- **Super-bandlimit Fourier decay bound (strict $\varepsilon$-independent prefactor form).**
For $\delta > 0$, $0 < \varepsilon < 1$, $\theta > 1$, and
$|\omega| \ge \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}$ with $b = \ln(1 / \varepsilon)$,
$\|\widehat{\phi'}(\omega)\| < \frac{2(2b + 1)\theta}{\delta} \cdot
\frac{\varepsilon}{|\omega|}$. -/
theorem norm_forwardFourier1D_kbWindowDeriv_lt_weak {δ ε θ ω : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hθ : 1 < θ)
    (hω : 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) ≤ |ω|) :
    ‖forwardFourier1D (fun t ↦ (kbWindowDeriv (kbShape ε) δ t : ℂ)) ω‖ <
      (2 * (2 * kbShape ε + 1) * θ / δ) * (ε / |ω|) := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  obtain ⟨hω_gt, hinv⟩ := kb_bandlimit_sqrt_bound hb hδ hθ hω
  have hω_pos : 0 < |ω| := lt_trans (by positivity) hω_gt
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hbase := norm_forwardFourier1D_kbWindowDeriv_le_inv_sqrt hδ hb hω_gt
  have hcoeff_pos : 0 ≤ kbShape ε / Real.sinh (kbShape ε) :=
    (div_pos hb (Real.sinh_pos_iff.mpr hb)).le
  calc ‖forwardFourier1D (fun t ↦ (kbWindowDeriv (kbShape ε) δ t : ℂ)) ω‖
      ≤ (kbShape ε / Real.sinh (kbShape ε)) *
          (1 / Real.sqrt ((δ * ω / 2) ^ 2 - (kbShape ε) ^ 2)) := by
        simpa [div_eq_mul_inv] using hbase
    _ ≤ (kbShape ε / Real.sinh (kbShape ε)) * (2 * θ / (δ * |ω|)) :=
        mul_le_mul_of_nonneg_left hinv hcoeff_pos
    _ < ((2 * kbShape ε + 1) * ε) * (2 * θ / (δ * |ω|)) :=
        mul_lt_mul_of_pos_right (kbShape_div_sinh_lt hε0 hε1) (by positivity)
    _ = (2 * (2 * kbShape ε + 1) * θ / δ) * (ε / |ω|) := by
        field_simp [hδ.ne', hω_pos.ne']

/-- **Super-bandlimit Fourier decay bound for small tolerance $\varepsilon \le 1 / \sqrt{2}$.**
Under the mild tolerance bound $\varepsilon \le 1 / \sqrt{2}$ (so $1 - \varepsilon^2 \ge 1/2$),
$\|\widehat{\phi'}(\omega)\| \le \frac{8b\theta}{\delta} \cdot \frac{\varepsilon}{|\omega|}$. -/
theorem norm_forwardFourier1D_kbWindowDeriv_le_small_eps {δ ε θ ω : ℝ} (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / Real.sqrt 2) (hθ : 1 < θ)
    (hω : 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) ≤ |ω|) :
    ‖forwardFourier1D (fun t ↦ (kbWindowDeriv (kbShape ε) δ t : ℂ)) ω‖ ≤
      (8 * kbShape ε * θ / δ) * (ε / |ω|) := by
  have hε1 : ε < 1 := by
    refine lt_of_le_of_lt hε2 ((div_lt_one (by positivity)).mpr ?_)
    simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  obtain ⟨hω_gt, _⟩ := kb_bandlimit_sqrt_bound hb hδ hθ hω
  have hω_pos : 0 < |ω| := lt_trans (by positivity) hω_gt
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hsq : ε ^ 2 ≤ 1 / 2 := by
    calc ε ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hε0.le hε2 2
      _ = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hden : 1 - ε ^ 2 ≠ 0 := by linarith
  have hinv_le : 1 / (1 - ε ^ 2) ≤ 2 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 1 / 2 ≤ 1 - ε ^ 2)
    rw [one_div_one_div] at h1; exact h1
  calc ‖forwardFourier1D (fun t ↦ (kbWindowDeriv (kbShape ε) δ t : ℂ)) ω‖
      ≤ (4 * kbShape ε * θ / (δ * (1 - ε ^ 2))) * (ε / |ω|) :=
        norm_forwardFourier1D_kbWindowDeriv_le hδ hε0 hε1 hθ hω
    _ = (1 / (1 - ε ^ 2)) * ((4 * kbShape ε * θ / δ) * (ε / |ω|)) := by
        field_simp [hδ.ne', hden, hω_pos.ne']
    _ ≤ 2 * ((4 * kbShape ε * θ / δ) * (ε / |ω|)) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = (8 * kbShape ε * θ / δ) * (ε / |ω|) := by ring

/-- Counterexample showing that at $\delta = 2$, $\varepsilon = 9/10$, $\theta = 2$, and
$\omega = \sqrt{(\pi/2)^2 + (\ln(10/9))^2}$, all hypotheses of the bandlimit decay lemma hold
while $\|\widehat{\phi'}(\omega)\| > \frac{4b\theta}{\delta} \cdot \frac{\varepsilon}{|\omega|}$
when the $(1 - \varepsilon^2)^{-1}$ factor is omitted. -/
theorem counterexample_windowFourierLem_unrepaired :
    let δ : ℝ := 2
    let ε : ℝ := 9 / 10
    let θ : ℝ := 2
    let ω : ℝ := Real.sqrt ((Real.pi / 2) ^ 2 + (kbShape ε) ^ 2)
    0 < δ ∧ 0 < ε ∧ ε < 1 ∧ 1 < θ ∧
      2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) ≤ |ω| ∧
      (4 * kbShape ε * θ / δ) * (ε / |ω|) <
        ‖forwardFourier1D (fun t ↦ (kbWindowDeriv (kbShape ε) δ t : ℂ)) ω‖ := by
  dsimp only
  set b : ℝ := kbShape (9 / 10)
  set ω : ℝ := Real.sqrt ((Real.pi / 2) ^ 2 + b ^ 2)
  have hε0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hε1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hb_pos : 0 < b := kbShape_pos hε0 hε1
  have hb_le : b ≤ 1 / 9 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
    have heq : b = Real.log (10 / 9) := by
      rw [show b = kbShape (9 / 10) from rfl, kbShape_def]; norm_num
    linarith
  have hω_ge_pi2 : Real.pi / 2 ≤ ω := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / 2)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hω_gt_32 : (3 / 2 : ℝ) < ω := by linarith [Real.pi_gt_three]
  have hω_pos : 0 < ω := by linarith
  have hsqrt34 : (1 / 2 : ℝ) < Real.sqrt (1 - 1 / (2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hthresh : 2 * b / (2 * Real.sqrt (1 - 1 / (2 : ℝ) ^ 2)) ≤ |ω| := by
    rw [abs_of_pos hω_pos]
    have h1 : 2 * b / (2 * Real.sqrt (1 - 1 / (2 : ℝ) ^ 2)) < 2 * b / 1 :=
      div_lt_div_of_pos_left (by positivity) zero_lt_one (by linarith)
    linarith
  refine ⟨by norm_num, hε0, hε1, by norm_num, hthresh, ?_⟩
  rw [norm_forwardFourier1D_kbWindowDeriv (by norm_num) hb_pos ω]
  have harg : kbFreqArg b 2 ω = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [kbFreqArg_def]
    have h2ω : 2 * ω / 2 = ω := by ring
    have hle : |b| ≤ |2 * ω / 2| := by
      rw [h2ω, abs_of_pos hb_pos, abs_of_pos hω_pos]
      have hsq : b ^ 2 ≤ ω ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (Real.pi / 2)]
      exact le_of_sq_le_sq hsq hω_pos.le
    split_ifs
    rw [h2ω, Real.sq_sqrt (by positivity), add_sub_cancel_right,
      Real.sqrt_sq (by positivity : 0 ≤ Real.pi / 2)]
  have hsinc : ‖Complex.sinc (kbFreqArg b 2 ω)‖ = 2 / Real.pi := by
    have hpi2_pos : 0 < Real.pi / 2 := by positivity
    rw [harg, Complex.sinc_ofReal, Complex.norm_real, Real.norm_eq_abs,
      Real.sinc_of_ne_zero hpi2_pos.ne', Real.sin_pi_div_two, abs_div, abs_one,
      abs_of_pos hpi2_pos]
    ring
  have hsinh : b / Real.sinh b = (180 / 19 : ℝ) * b := by
    rw [show b = kbShape (9 / 10) from rfl, sinh_kbShape hε0]; norm_num; ring
  rw [hsinc, hsinh, abs_of_pos hω_pos]
  have hlhs_lt : (4 * b * 2 / 2) * ((9 / 10 : ℝ) / ω) < (12 / 5 : ℝ) * b := by
    have hdiv : (9 / 10 : ℝ) / ω < (9 / 10) / (3 / 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hω_gt_32
    calc (4 * b * 2 / 2) * ((9 / 10 : ℝ) / ω)
        = 4 * b * ((9 / 10 : ℝ) / ω) := by ring
      _ < 4 * b * ((9 / 10 : ℝ) / (3 / 2)) := mul_lt_mul_of_pos_left hdiv (by positivity)
      _ = (12 / 5 : ℝ) * b := by ring
  have hrhs_gt : (90 / 19 : ℝ) * b < (180 / 19 : ℝ) * b * (2 / Real.pi) := by
    have hpi_lt : 2 / (4 : ℝ) < 2 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_four
    calc (90 / 19 : ℝ) * b
        = ((180 / 19 : ℝ) * b) * (2 / 4) := by ring
      _ < ((180 / 19 : ℝ) * b) * (2 / Real.pi) := mul_lt_mul_of_pos_left hpi_lt (by positivity)
  linarith

end Papers.arxiv_2511_20824

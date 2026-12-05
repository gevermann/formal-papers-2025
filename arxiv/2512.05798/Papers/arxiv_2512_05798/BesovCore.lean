module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Besov Spaces $B_p$, Polynomial Density, and Multiplier Bounds

Develops the analytic Besov spaces $B_p$ ($1 < p < \infty$) on the open unit disc
$\mathbb{D} = B(0, 1) \subset \mathbb{C}$ under standard Lean axioms, establishing their exact
Banach space norms, monomial Beta-function norm identities and decay, polynomial norm density,
continuous inclusion into the Bloch space $\mathcal{B}$ and bounded interior point-evaluation
functionals, weighted area integrability of elements of $B_p$, and multiplication by bounded
analytic functions with bounded derivatives (and by polynomials).

## Main declarations

* `Papers.arxiv_2512_05798.AnalyticBesovSpace`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.derivBergman`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.norm_eq_add_integral_rpow`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.instCompleteSpace`:
  the analytic Besov Banach space $B_p$ ($1 < p < \infty$) with exact norm
  $\|f\|_{B_p} = |f(0)| + (\int_{\mathbb{D}} (1 - |z|^2)^{p-2} |f'(z)|^p\,\mathrm{d}A)^{1/p}$.
* `Papers.arxiv_2512_05798.AnalyticBesovSpace.monomial`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.ofPolynomial`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.norm_monomial_div_rpow_eq_beta`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.tendsto_norm_monomial_div_atTop`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.dense_range_ofPolynomial`:
  monomials, polynomials, the Beta-function norm formula and decay $\|z^n / n\|_{B_p} \to 0$, and
  norm density of polynomials in $B_p$.
* `Papers.arxiv_2512_05798.AnalyticBesovSpace.toBlochCLM`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.evalCLM`:
  continuous inclusion $B_p \hookrightarrow \mathcal{B}$ and bounded point-evaluation functionals.
* `Papers.arxiv_2512_05798.AnalyticBesovSpace.integrable_besov_weight_norm_rpow`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.mem_besov_mul_of_isBoundedHolomorphicOn`,
  `Papers.arxiv_2512_05798.AnalyticBesovSpace.exists_mul_polynomial_besov`:
  weighted $L^p$ integrability of $B_p$ functions and multiplier theorems for $H^\infty$ symbols
  with $H^\infty$ derivatives and for polynomials.

## Source correspondence

* `Multiplicative_operators_5-12-2025.tex`:
  - Section 3 (`\label{almultbesovsec}`, lines 408--416): `AnalyticBesovSpace`,
    `AnalyticBesovSpace.norm_eq_add_integral_rpow`.
  - Remark 3.2: `AnalyticBesovSpace.one_sub_sq_mul_norm_deriv_le`,
    `AnalyticBesovSpace.toBlochCLM`, `AnalyticBesovSpace.evalCLM`.
  - Theorem 3.3 (`\label{almultbesov}`, lines 461--489):
    `AnalyticBesovSpace.norm_monomial_div_rpow_eq_beta`,
    `AnalyticBesovSpace.tendsto_norm_monomial_div_atTop`,
    `AnalyticBesovSpace.dense_range_ofPolynomial`.
  - Lemma 6.4: `AnalyticBesovSpace.integrable_besov_weight_norm_rpow`,
    `AnalyticBesovSpace.memLp_weightedDiskAreaMeasure`.
  - Theorem 6.5:
    `AnalyticBesovSpace.mem_besov_mul_of_isBoundedHolomorphicOn`.
  - Remark 6.6: `AnalyticBesovSpace.exists_mul_polynomial_besov`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2512_05798

/-! ### Private Radial Integration Helpers on the Open Unit Disc -/

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma deriv_indicator_ball_eq {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z :=
  Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using indicator_of_mem hw f

private lemma hasDerivAt_comp_ofReal_mul {f : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hf : HasDerivAt f (deriv f ((t : ℂ) * z)) ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp := ((hf.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
  have hval : ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv f ((t : ℂ) * z)))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv f ((t : ℂ) * z) := by simp
  rwa [hval] at hcomp

private lemma sub_apply_zero_eq_integral_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_ofReal_mul
      (hf.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv f ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((DifferentiableOn.deriv hf isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun _ ht ↦ real_mul_mem_ball ht hz)
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

private lemma hasDerivAt_radialPrimitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) (g z) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hmem_nhds : ball (0 : ℂ) R ∈ 𝓝 z :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by dsimp only [R]; linarith))
  have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) := DifferentiableOn.deriv hg isOpen_ball
  let K : Set ℂ := closedBall (0 : ℂ) R
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hg.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hdg.continuousOn.mono hK_sub)
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * g ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ g ((t : ℂ) * w) + (t : ℂ) * w * deriv g ((t : ℂ) * w)
  have htw_mem : ∀ {w : ℂ} {t : ℝ}, w ∈ ball (0 : ℂ) R → t ∈ Icc (0 : ℝ) 1 →
      (t : ℂ) * w ∈ K := fun {w t} hw ht ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans (mem_ball_zero_iff.mp hw).le
  have hF_cont : ∀ w ∈ ball (0 : ℂ) 1, ContinuousOn (F w) (Icc (0 : ℝ) 1) := fun w hw ↦
    continuousOn_const.mul (hg.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun _ ht ↦ real_mul_mem_ball ht hw)
  have hF'_cont : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun _ ht ↦ real_mul_mem_ball ht hz
    exact (hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      hmap).add (((Complex.continuous_ofReal.mul continuous_const).continuousOn).mul
      (hdg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap))
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (F w) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ((hF_cont w hw).mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) 1 := by
    rw [← uIcc_of_le zero_le_one] at hF_cont; exact (hF_cont z hz).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (hF'_cont.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      ‖F' w t‖ ≤ max M₁ 0 + max M₂ 0 := Eventually.of_forall fun t ht w hw ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    have htwK : (t : ℂ) * w ∈ K := htw_mem hw (Ioc_subset_Icc_self ht)
    have htw_le : ‖(t : ℂ) * w‖ ≤ 1 := (mem_closedBall_zero_iff.mp htwK).trans hR_lt.le
    calc ‖F' w t‖ ≤ ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w‖ * ‖deriv g ((t : ℂ) * w)‖ := by
          simpa only [norm_mul] using norm_add_le (g ((t : ℂ) * w))
            ((t : ℂ) * w * deriv g ((t : ℂ) * w))
      _ ≤ max M₁ 0 + 1 * max M₂ 0 := add_le_add ((hM₁ _ htwK).trans (le_max_left _ _))
          (mul_le_mul htw_le ((hM₂ _ htwK).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one)
      _ = max M₁ 0 + max M₂ 0 := by rw [one_mul]
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' w t) w := Eventually.of_forall fun t ht w hw ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    have htwB : (t : ℂ) * w ∈ ball (0 : ℂ) 1 := hK_sub (htw_mem hw (Ioc_subset_Icc_self ht))
    have hcomp := (hg.differentiableAt (isOpen_ball.mem_nhds htwB)).hasDerivAt.comp w
      (by simpa using (hasDerivAt_id w).const_mul (t : ℂ))
    have hmul : HasDerivAt (fun u : ℂ ↦ u * g ((t : ℂ) * u))
        (1 * g ((t : ℂ) * w) + w * (deriv g ((t : ℂ) * w) * (t : ℂ))) w :=
      (hasDerivAt_id' w).mul hcomp
    exact hmul.congr_deriv (by ring)
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hmem_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' z t = g z := by
    have ht_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z)) (F' z t) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hcomp := hasDerivAt_comp_ofReal_mul
        (hg.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt
      exact ((Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp).congr_deriv
        (by
          simp only [F', Complex.ofRealCLM_apply]
          rw [Complex.ofReal_one, one_mul, add_comm]
          ring)
    rw [← uIcc_of_le zero_le_one] at hF'_cont
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt ht_deriv hF'_cont.intervalIntegrable
  rwa [hval] at hleib

/-! ### 1. The Analytic Besov Space $B_p$ ($1 < p < \infty$) -/

/-- The analytic Besov space $B_p$ ($1 < p < \infty$) of holomorphic functions on the open unit
disc `Metric.ball (0 : ℂ) 1` (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) whose derivative
belongs to $L^p(\mathbb{D}, (1 - |z|^2)^{p-2}\,\mathrm{d}A(z))$. -/
structure AnalyticBesovSpace (p : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Weighted $L^p$ integrability of `deriv toFun` against `weightedDiskAreaMeasure (p - 2)`. -/
  memLp_deriv' : MemLp (deriv toFun) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2))
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace AnalyticBesovSpace

section BasicAPI

variable {p : ℝ}

/-- `FunLike` instance viewing an element of `AnalyticBesovSpace p` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (AnalyticBesovSpace p) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Coercion of an explicitly constructed `AnalyticBesovSpace p` element. -/
@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2)))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : AnalyticBesovSpace p) z = f z := rfl

/-- Every element of `AnalyticBesovSpace p` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : AnalyticBesovSpace p) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `AnalyticBesovSpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : AnalyticBesovSpace p) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `AnalyticBesovSpace p` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : AnalyticBesovSpace p) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- The derivative of `f : AnalyticBesovSpace p` belongs to
`MemLp _ (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2))`. -/
theorem memLp_deriv (f : AnalyticBesovSpace p) :
    MemLp (deriv f) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2)) := f.memLp_deriv'

/-- Every element of `AnalyticBesovSpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : AnalyticBesovSpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `AnalyticBesovSpace p` are equal iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : AnalyticBesovSpace p} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `AnalyticBesovSpace p` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` whose derivative lies in `L^p(weightedDiskAreaMeasure (p - 2))`. -/
def mkOfDifferentiableOn (p : ℝ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2))) :
    AnalyticBesovSpace p where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := by exact hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp_deriv' := by
    exact hm.ae_eq <| (Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun _ hz ↦
      (deriv_indicator_ball_eq hz).symm
  eq_zero_of_notMem' := by exact fun _ hz ↦ indicator_of_notMem hz f

/-- Definitional expansion of `AnalyticBesovSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2))) (z : ℂ) :
    mkOfDifferentiableOn p f hf hm z = (ball (0 : ℂ) 1).indicator f z := rfl

/-- Evaluation of `mkOfDifferentiableOn` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hm z = f z := indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2)))
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hm z = 0 := indicator_of_notMem hz f

/-- Inside `Metric.ball (0 : ℂ) 1`, the derivative of `mkOfDifferentiableOn` equals `deriv f`. -/
@[simp]
theorem deriv_mkOfDifferentiableOn_of_mem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (mkOfDifferentiableOn p f hf hm) z = deriv f z := by
  change deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z
  exact deriv_indicator_ball_eq hz

/-- The derivative of `f : AnalyticBesovSpace p` viewed as an element of
`Complex.DiskWeightedBergmanSpace p (p - 2)`. -/
def derivBergman (f : AnalyticBesovSpace p) : Complex.DiskWeightedBergmanSpace p (p - 2) :=
  Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p (p - 2) (deriv f)
    (DifferentiableOn.deriv f.differentiableOn isOpen_ball) f.memLp_deriv

/-- Definitional expansion of `AnalyticBesovSpace.derivBergman`. -/
theorem derivBergman_def (f : AnalyticBesovSpace p) :
    f.derivBergman =
      Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p (p - 2) (deriv f)
        (DifferentiableOn.deriv f.differentiableOn isOpen_ball) f.memLp_deriv := rfl

/-- Inside `Metric.ball (0 : ℂ) 1`, `f.derivBergman z` equals `deriv f z`. -/
@[simp, grind =]
theorem derivBergman_apply_of_mem (f : AnalyticBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.derivBergman z = deriv f z :=
  Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p (p - 2) _ _ _ hz

/-- Radial fundamental theorem of calculus for `f : AnalyticBesovSpace p` on `ball 0 1`. -/
theorem sub_apply_zero_eq_integral (f : AnalyticBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * f.derivBergman ((t : ℂ) * z) := by
  rw [sub_apply_zero_eq_integral_radial f.differentiableOn hz]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [f.derivBergman_apply_of_mem (real_mul_mem_ball ht hz)]

/-- Two elements of `AnalyticBesovSpace p` with the same value at `0` and the same `derivBergman`
are equal. -/
theorem ext_of_eval_zero_derivBergman {f g : AnalyticBesovSpace p} (h0 : f 0 = g 0)
    (hd : f.derivBergman = g.derivBergman) : f = g := by
  ext z hz
  have hf := f.sub_apply_zero_eq_integral hz
  have hg := g.sub_apply_zero_eq_integral hz
  rw [h0, hd] at hf
  exact sub_left_inj.mp (hf.trans hg.symm)

/-- Construct the unique element of `AnalyticBesovSpace p` with value `c` at `0` and derivative
`g : Complex.DiskWeightedBergmanSpace p (p - 2)` via radial integration. -/
def ofZeroDeriv (c : ℂ) (g : Complex.DiskWeightedBergmanSpace p (p - 2)) :
    AnalyticBesovSpace p :=
  mkOfDifferentiableOn p (fun z ↦ c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z))
    (by exact fun _ hz ↦ ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add
      c).differentiableAt.differentiableWithinAt)
    (by
      refine g.memLp.ae_eq ?_
      exact (Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun _ hz ↦
        ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c).deriv.symm)

/-- Evaluation of `ofZeroDeriv c g` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem ofZeroDeriv_apply_of_mem (c : ℂ) (g : Complex.DiskWeightedBergmanSpace p (p - 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofZeroDeriv c g z = c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) :=
  mkOfDifferentiableOn_apply_of_mem p _ _ _ hz

/-- Value of `ofZeroDeriv c g` at the origin equals `c`. -/
@[grind =]
theorem ofZeroDeriv_apply_zero (c : ℂ) (g : Complex.DiskWeightedBergmanSpace p (p - 2)) :
    ofZeroDeriv c g 0 = c := by
  simp [ofZeroDeriv_apply_of_mem c g (mem_ball_self zero_lt_one)]

/-- The weighted Bergman derivative of `ofZeroDeriv c g` is `g`. -/
@[simp, grind =]
theorem derivBergman_ofZeroDeriv (c : ℂ) (g : Complex.DiskWeightedBergmanSpace p (p - 2)) :
    (ofZeroDeriv c g).derivBergman = g := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, ofZeroDeriv, deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz]
  exact ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c).deriv

/-- Zero element of `AnalyticBesovSpace p`. -/
instance instZero : Zero (AnalyticBesovSpace p) where
  zero := ⟨0, differentiableOn_const 0,
    by exact MemLp.zero.ae_eq (Eventually.of_forall fun _ ↦ by simp), fun _ _ ↦ rfl⟩

/-- Pointwise addition on `AnalyticBesovSpace p`. -/
instance instAdd : Add (AnalyticBesovSpace p) where
  add f g :=
    ⟨f + g, f.differentiableOn.add g.differentiableOn,
      by exact (f.memLp_deriv.add g.memLp_deriv).ae_eq <|
        (Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦
          (deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
            (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))).symm,
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise negation on `AnalyticBesovSpace p`. -/
instance instNeg : Neg (AnalyticBesovSpace p) where
  neg f :=
    ⟨-f, f.differentiableOn.neg,
      by exact f.memLp_deriv.neg.ae_eq (Eventually.of_forall fun _ ↦ deriv.neg.symm),
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Pointwise subtraction on `AnalyticBesovSpace p`. -/
instance instSub : Sub (AnalyticBesovSpace p) where
  sub f g :=
    ⟨f - g, f.differentiableOn.sub g.differentiableOn,
      by exact (f.memLp_deriv.sub g.memLp_deriv).ae_eq <|
        (Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦
          (deriv_sub (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
            (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))).symm,
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise complex scalar multiplication on `AnalyticBesovSpace p`. -/
instance instSMulComplex : SMul ℂ (AnalyticBesovSpace p) where
  smul c f :=
    ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
      by exact (f.memLp_deriv.const_smul c).ae_eq <|
        (Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦ by
          change c * deriv f z = deriv (fun w ↦ c * f w) z
          exact (deriv_const_mul c
            (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))).symm,
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Pointwise real scalar multiplication on `AnalyticBesovSpace p`. -/
instance instSMulReal : SMul ℝ (AnalyticBesovSpace p) where smul r f := (r : ℂ) • f

/-- Pointwise evaluation of `(0 : AnalyticBesovSpace p)`. -/
@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : AnalyticBesovSpace p) z = 0 := rfl
/-- Pointwise evaluation of addition in `AnalyticBesovSpace p`. -/
@[simp, grind =] theorem add_apply (f g : AnalyticBesovSpace p) (z : ℂ) : (f + g) z = f z + g z :=
  rfl
/-- Pointwise evaluation of negation in `AnalyticBesovSpace p`. -/
@[simp, grind =] theorem neg_apply (f : AnalyticBesovSpace p) (z : ℂ) : (-f) z = -f z := rfl
/-- Pointwise evaluation of subtraction in `AnalyticBesovSpace p`. -/
@[simp, grind =] theorem sub_apply (f g : AnalyticBesovSpace p) (z : ℂ) : (f - g) z = f z - g z :=
  rfl
/-- Pointwise evaluation of complex scalar multiplication in `AnalyticBesovSpace p`. -/
@[simp, grind =] theorem smul_apply (c : ℂ) (f : AnalyticBesovSpace p) (z : ℂ) :
    (c • f) z = c * f z := rfl
/-- Pointwise evaluation of real scalar multiplication in `AnalyticBesovSpace p`. -/
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : AnalyticBesovSpace p) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := rfl

/-- `derivBergman` maps `0` to `0`. -/
@[simp, grind =] theorem derivBergman_zero : (0 : AnalyticBesovSpace p).derivBergman = 0 := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.zero_apply]
  change deriv (0 : ℂ → ℂ) z = 0; simp

/-- `derivBergman` preserves addition. -/
@[simp, grind =] theorem derivBergman_add (f g : AnalyticBesovSpace p) :
    (f + g).derivBergman = f.derivBergman + g.derivBergman := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.add_apply,
    derivBergman_apply_of_mem _ hz, derivBergman_apply_of_mem _ hz]
  exact deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
    (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))

/-- `derivBergman` commutes with negation. -/
@[simp, grind =] theorem derivBergman_neg (f : AnalyticBesovSpace p) :
    (-f).derivBergman = -f.derivBergman := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.neg_apply,
    derivBergman_apply_of_mem _ hz]
  exact deriv.neg

/-- `derivBergman` preserves subtraction. -/
@[simp, grind =] theorem derivBergman_sub (f g : AnalyticBesovSpace p) :
    (f - g).derivBergman = f.derivBergman - g.derivBergman := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.sub_apply,
    derivBergman_apply_of_mem _ hz, derivBergman_apply_of_mem _ hz]
  exact deriv_sub (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
    (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))

/-- `derivBergman` commutes with complex scalar multiplication. -/
@[simp, grind =] theorem derivBergman_smul (c : ℂ) (f : AnalyticBesovSpace p) :
    (c • f).derivBergman = c • f.derivBergman := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.smul_apply,
    derivBergman_apply_of_mem _ hz]
  exact deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))

/-- Additive commutative group structure on `AnalyticBesovSpace p`. -/
instance instAddCommGroup : AddCommGroup (AnalyticBesovSpace p) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Complex module structure on `AnalyticBesovSpace p`. -/
instance instModuleComplex : Module ℂ (AnalyticBesovSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real module structure on `AnalyticBesovSpace p`. -/
instance instModuleReal : Module ℝ (AnalyticBesovSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → AnalyticBesovSpace p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (AnalyticBesovSpace p) where
  smul_assoc _ _ _ := by ext z _; simp [mul_assoc]

/-- Canonical `ℂ`-linear map into `WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2))`
sending `f` to `(f 0, f.derivBergman)`. -/
def toWithLpLinearMap (p : ℝ) :
    AnalyticBesovSpace p →ₗ[ℂ]
      WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace p (p - 2)) where
  toFun f := WithLp.toLp 1 (f 0, f.derivBergman)
  map_add' f g := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (derivBergman_add f g)
  map_smul' c f := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (derivBergman_smul c f)

/-- Injectivity of `toWithLpLinearMap p`. -/
theorem toWithLpLinearMap_injective (p : ℝ) : Function.Injective (toWithLpLinearMap p) := by
  intro f g hfg
  have hpair : (f 0, f.derivBergman) = (g 0, g.derivBergman) := congrArg WithLp.ofLp hfg
  exact ext_of_eval_zero_derivBergman (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

end BasicAPI

/-! ### Banach Space Structure and Exact Norm Formula on $B_p$ -/

section NormedStructure

section Instances

variable {p : ℝ} [Fact (1 < p)]

/-- Lift `Fact (1 < p)` to `Fact (1 ≤ p)`. -/
instance instFactOneLe : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩

/-- Lift `Fact (1 < p)` to `Fact (-1 < p - 2)`. -/
instance instFactNegOneLtSubTwo : Fact (-1 < p - 2) := ⟨by linarith [(Fact.out : 1 < p)]⟩

private lemma p_pos : 0 < p := zero_lt_one.trans (Fact.out : 1 < p)
private lemma p_sub_one_pos : 0 < p - 1 := sub_pos.mpr (Fact.out : 1 < p)

/-- `NormedAddCommGroup` structure on `AnalyticBesovSpace p` with exact norm
`‖f‖ = ‖f 0‖ + ‖f.derivBergman‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AnalyticBesovSpace p) :=
  NormedAddCommGroup.induced (AnalyticBesovSpace p)
    (WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace p (p - 2)))
    (toWithLpLinearMap p).toAddMonoidHom (toWithLpLinearMap_injective p)

/-- Complex `NormedSpace` structure on `AnalyticBesovSpace p`. -/
instance instNormedSpace : NormedSpace ℂ (AnalyticBesovSpace p) :=
  NormedSpace.induced ℂ (AnalyticBesovSpace p)
    (WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace p (p - 2)))
    (toWithLpLinearMap p)

/-- Real `NormedSpace` structure on `AnalyticBesovSpace p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (AnalyticBesovSpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (AnalyticBesovSpace p)

end Instances

/-- Linear isometric equivalence between `AnalyticBesovSpace p` and
`WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace p (p - 2))`. -/
def toWithLpEquiv (p : ℝ) [Fact (1 < p)] :
    AnalyticBesovSpace p ≃ₗᵢ[ℂ]
      WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace p (p - 2)) where
  toLinearMap := toWithLpLinearMap p
  invFun x := ofZeroDeriv x.fst x.snd
  left_inv f := ext_of_eval_zero_derivBergman (ofZeroDeriv_apply_zero _ _)
    (derivBergman_ofZeroDeriv _ _)
  right_inv x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (ofZeroDeriv_apply_zero _ _) (derivBergman_ofZeroDeriv _ _)
  norm_map' _ := rfl

section NormFormula

variable {p : ℝ} [Fact (1 < p)]

/-- `AnalyticBesovSpace p` ($1 < p < \infty$) is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace (AnalyticBesovSpace p) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      ((toWithLpEquiv p).isometry.uniformContinuous.comp_cauchySeq hf)
    refine ⟨(toWithLpEquiv p).symm u, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      ((toWithLpEquiv p).symm.continuous.tendsto u).comp hu

/-- Exact Besov norm decomposition `‖f‖ = ‖f 0‖ + ‖f.derivBergman‖`. -/
theorem norm_eq_add_norm_derivBergman (f : AnalyticBesovSpace p) :
    ‖f‖ = ‖f 0‖ + ‖f.derivBergman‖ := by
  change ‖toWithLpLinearMap p f‖ = _
  rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp [toWithLpLinearMap]

/-- Exact Besov norm formula matching the defining area integral on the unit disc:
`‖f‖ = ‖f 0‖ + (∫ z, (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖deriv f z‖ ^ p ∂diskAreaMeasure) ^ (1 / p)`. -/
theorem norm_eq_add_integral_rpow (f : AnalyticBesovSpace p) :
    ‖f‖ = ‖f 0‖ +
      (∫ z, (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖deriv f z‖ ^ p ∂Complex.diskAreaMeasure) ^ (1 / p) := by
  have hp : 0 < p := p_pos
  rw [norm_eq_add_norm_derivBergman]
  congr 1
  have hrpow := f.derivBergman.norm_rpow_eq_integral_diskAreaMeasure
  have hcongr : ∫ z, ‖f.derivBergman z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂Complex.diskAreaMeasure =
      ∫ z, (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖deriv f z‖ ^ p ∂Complex.diskAreaMeasure :=
    integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only; rw [f.derivBergman_apply_of_mem hz, mul_comm])
  rw [hcongr] at hrpow
  rw [← hrpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Evaluation at the origin is bounded by the Besov norm: `‖f 0‖ ≤ ‖f‖`. -/
theorem norm_apply_zero_le (f : AnalyticBesovSpace p) : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_eq_add_norm_derivBergman]; linarith [norm_nonneg f.derivBergman]

/-- The weighted Bergman norm of the derivative is bounded by the Besov norm:
`‖f.derivBergman‖ ≤ ‖f‖`. -/
theorem norm_derivBergman_le (f : AnalyticBesovSpace p) : ‖f.derivBergman‖ ≤ ‖f‖ := by
  rw [norm_eq_add_norm_derivBergman]; linarith [norm_nonneg (f 0)]

end NormFormula

end NormedStructure

/-! ### 2. Monomials, Polynomials, Beta Norm Decay, and Density in $B_p$ -/

section MonomialsAndPolynomials

/-- The monomial $z \mapsto z^n$ in `AnalyticBesovSpace p`. -/
def monomial (p : ℝ) [Fact (1 < p)] (n : ℕ) : AnalyticBesovSpace p :=
  mkOfDifferentiableOn p (fun z ↦ z ^ n) (differentiableOn_pow n) <| by
    cases n with
    | zero => exact MemLp.zero.ae_eq (Eventually.of_forall fun _ ↦ by simp)
    | succ k =>
      exact ((Complex.DiskWeightedBergmanSpace.monomial p (p - 2) k).memLp.const_smul
        ((k + 1 : ℂ))).ae_eq ((Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono
          fun _ hz ↦ by simp [hz])

/-- Definitional expansion of `AnalyticBesovSpace.monomial`. -/
theorem monomial_def (p : ℝ) [Fact (1 < p)] (n : ℕ) (z : ℂ) :
    monomial p n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := rfl

/-- Evaluation of `monomial p n` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem monomial_apply_of_mem {p : ℝ} [Fact (1 < p)] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : monomial p n z = z ^ n :=
  mkOfDifferentiableOn_apply_of_mem p _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `monomial p n` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem {p : ℝ} [Fact (1 < p)] (n : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : monomial p n z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem p _ _ _ hz

/-- `AnalyticBesovSpace p` is nontrivial (witnessed by `monomial p 0 ≠ 0`). -/
instance instNontrivial (p : ℝ) [Fact (1 < p)] : Nontrivial (AnalyticBesovSpace p) :=
  ⟨⟨monomial p 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- Weighted Bergman derivative of the constant monomial `monomial p 0`. -/
@[simp, grind =]
theorem derivBergman_monomial_zero (p : ℝ) [Fact (1 < p)] : (monomial p 0).derivBergman = 0 := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, monomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz]
  simp

/-- Weighted Bergman derivative of `monomial p (n + 1)`. -/
@[simp, grind =]
theorem derivBergman_monomial_succ (p : ℝ) [Fact (1 < p)] (n : ℕ) :
    (monomial p (n + 1)).derivBergman =
      ((n + 1 : ℂ)) • Complex.DiskWeightedBergmanSpace.monomial p (p - 2) n := by
  ext z hz
  rw [derivBergman_apply_of_mem _ hz, monomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz]
  simp [hz]

/-- Embedding of complex polynomials `P : Polynomial ℂ` into `AnalyticBesovSpace p`. -/
def ofPolynomial (p : ℝ) [Fact (1 < p)] (P : Polynomial ℂ) : AnalyticBesovSpace p :=
  mkOfDifferentiableOn p (fun z ↦ P.eval z) P.differentiableOn <| by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      P.derivative.continuous.continuousOn
    exact (MemLp.of_bound P.derivative.continuous.aestronglyMeasurable C
      ((Complex.ae_norm_lt_one_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦
        hC z (mem_closedBall_zero_iff.mpr hz.le))).ae_eq
      (Eventually.of_forall fun _ ↦ P.deriv.symm)

/-- Definitional expansion of `AnalyticBesovSpace.ofPolynomial`. -/
theorem ofPolynomial_def (p : ℝ) [Fact (1 < p)] (P : Polynomial ℂ) (z : ℂ) :
    ofPolynomial p P z = (ball (0 : ℂ) 1).indicator (fun w ↦ P.eval w) z := rfl

/-- Evaluation of `ofPolynomial p P` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem ofPolynomial_apply_of_mem {p : ℝ} [Fact (1 < p)] (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofPolynomial p P z = P.eval z :=
  mkOfDifferentiableOn_apply_of_mem p _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `ofPolynomial p P` vanishes. -/
@[grind =]
theorem ofPolynomial_apply_of_notMem {p : ℝ} [Fact (1 < p)] (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : ofPolynomial p P z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem p _ _ _ hz

/-- `ofPolynomial p` preserves addition. -/
@[simp]
theorem ofPolynomial_add (p : ℝ) [Fact (1 < p)] (P Q : Polynomial ℂ) :
    ofPolynomial p (P + Q) = ofPolynomial p P + ofPolynomial p Q := by
  ext z hz; simp [hz]

/-- `ofPolynomial p` commutes with scalar multiplication. -/
@[simp]
theorem ofPolynomial_smul (p : ℝ) [Fact (1 < p)] (c : ℂ) (P : Polynomial ℂ) :
    ofPolynomial p (c • P) = c • ofPolynomial p P := by
  ext z hz; simp [hz]

/-- `ofPolynomial p` maps `Polynomial.monomial n c` to `c • monomial p n`. -/
@[simp]
theorem ofPolynomial_monomial (p : ℝ) [Fact (1 < p)] (n : ℕ) (c : ℂ) :
    ofPolynomial p (Polynomial.monomial n c) = c • monomial p n := by
  ext z hz; simp [hz]

/-- Pointwise evaluation of `(ofPolynomial p P).derivBergman` on `Metric.ball (0 : ℂ) 1`. -/
theorem derivBergman_ofPolynomial_apply {p : ℝ} [Fact (1 < p)] (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (ofPolynomial p P).derivBergman z = P.derivative.eval z := by
  rw [derivBergman_apply_of_mem _ hz, ofPolynomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz,
    P.deriv]

/-- Exact Beta-function identity for the $B_p$ norm of normalized monomials $z^n / n$ ($n \ge 1$):
`‖((n : ℂ))⁻¹ • monomial p n‖ ^ p = ProbabilityTheory.beta (((n - 1 : ℝ) * p) / 2 + 1) (p - 1)`. -/
theorem norm_monomial_div_rpow_eq_beta {p : ℝ} [Fact (1 < p)] {n : ℕ} (hn : 1 ≤ n) :
    ‖((n : ℂ))⁻¹ • monomial p n‖ ^ p =
      ProbabilityTheory.beta (((n : ℝ) - 1) * p / 2 + 1) (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have h0 : (((k + 1 : ℕ) : ℂ)⁻¹ • monomial p (k + 1)) 0 = 0 := by
    simp [mem_ball_self zero_lt_one]
  have hd : (((k + 1 : ℕ) : ℂ)⁻¹ • monomial p (k + 1)).derivBergman =
      Complex.DiskWeightedBergmanSpace.monomial p (p - 2) k := by
    rw [derivBergman_smul, derivBergman_monomial_succ, smul_smul]
    have hne : ((k + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hcast : (((k + 1 : ℕ) : ℂ)) = (k : ℂ) + 1 := by push_cast; ring
    rw [hcast, inv_mul_cancel₀ hne, one_smul]
  rw [norm_eq_add_norm_derivBergman, h0, norm_zero, zero_add, hd,
    Complex.DiskWeightedBergmanSpace.norm_monomial_rpow, ProbabilityTheory.beta]
  push_cast
  have h1 : (k + 1 - 1) * p / 2 + 1 = k * p / 2 + 1 := by ring
  have h2 : p - 2 + 1 = p - 1 := by ring
  have h3 : k * p / 2 + (p - 2) + 2 = (k * p / 2 + 1) + (p - 1) := by ring
  rw [h1, h2, h3]

/-- The normalized monomials $z^{n+1} / (n + 1)$ tend to `0` in `AnalyticBesovSpace p` norm as
$n \to \infty$. -/
theorem tendsto_norm_monomial_div_atTop {p : ℝ} [Fact (1 < p)] :
    Tendsto (fun n : ℕ ↦ ‖((n + 1 : ℂ))⁻¹ • monomial p (n + 1)‖) atTop (𝓝 0) := by
  have hp : 0 < p := p_pos
  have hnorm : ∀ n : ℕ, ‖((n + 1 : ℂ))⁻¹ • monomial p (n + 1)‖ =
      ‖Complex.DiskWeightedBergmanSpace.monomial p (p - 2) n‖ := fun n ↦ by
    have h0 : (((n + 1 : ℂ))⁻¹ • monomial p (n + 1)) 0 = 0 := by simp [mem_ball_self zero_lt_one]
    have hd : (((n + 1 : ℂ))⁻¹ • monomial p (n + 1)).derivBergman =
        Complex.DiskWeightedBergmanSpace.monomial p (p - 2) n := by
      rw [derivBergman_smul, derivBergman_monomial_succ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]
    rw [norm_eq_add_norm_derivBergman, h0, norm_zero, zero_add, hd]
  simp_rw [hnorm]
  have hrpow_lim : Tendsto
      (fun n : ℕ ↦ ‖Complex.DiskWeightedBergmanSpace.monomial p (p - 2) n‖ ^ p)
      atTop (𝓝 0) := by
    simp_rw [Complex.DiskWeightedBergmanSpace.norm_rpow_eq_integral]
    have hint_lim : Tendsto
        (fun n : ℕ ↦ ∫ z,
          ‖Complex.DiskWeightedBergmanSpace.monomial p (p - 2) n z‖ ^ p
            ∂Complex.weightedDiskAreaMeasure (p - 2))
        atTop (𝓝 (∫ _z, (0 : ℝ) ∂Complex.weightedDiskAreaMeasure (p - 2))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Complex.DiskWeightedBergmanSpace.monomial p (p - 2)
          n).integrable_norm_rpow.aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun n ↦ ?_) ?_
      · filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)] with z hz
        rw [Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_pow]
        exact (Real.rpow_le_rpow (pow_nonneg (norm_nonneg z) n)
          (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le) hp.le).trans_eq
          (Real.one_rpow p)
      · filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)] with z hz
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (norm_nonneg z) p)
          (Real.rpow_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz) hp)).congr fun n ↦ ?_
        rw [Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz, norm_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), mul_comm,
          Real.rpow_mul (norm_nonneg z), Real.rpow_natCast]
    simpa using hint_lim
  have hcont : Continuous (fun x : ℝ ↦ x ^ (1 / p)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le)
  have hlim := (hcont.tendsto 0).comp hrpow_lim
  rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at hlim
  exact hlim.congr fun _ ↦ by
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Polynomials `Set.range (ofPolynomial p)` are dense in `AnalyticBesovSpace p`. -/
theorem dense_range_ofPolynomial {p : ℝ} [Fact (1 < p)] :
    Dense (Set.range (ofPolynomial p)) := by
  have hprim : ∀ q ∈ Submodule.span ℂ
      (Set.range (Complex.DiskWeightedBergmanSpace.monomial p (p - 2))),
      ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧ (ofPolynomial p P).derivBergman = q := fun q hq ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨n, rfl⟩
      refine ⟨((n + 1 : ℂ))⁻¹ • Polynomial.X ^ (n + 1), by simp, ?_⟩
      have heq : ofPolynomial p (((n + 1 : ℂ))⁻¹ • Polynomial.X ^ (n + 1)) =
          ((n + 1 : ℂ))⁻¹ • monomial p (n + 1) := by ext z hz; simp [hz]
      rw [heq, derivBergman_smul, derivBergman_monomial_succ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]
    · refine ⟨0, by simp, ?_⟩
      rw [show ofPolynomial p 0 = 0 by ext z hz; simp [hz], derivBergman_zero]
    · rintro _ _ _ _ ⟨P₁, hP₁0, hP₁d⟩ ⟨P₂, hP₂0, hP₂d⟩
      exact ⟨P₁ + P₂, by simp [hP₁0, hP₂0], by rw [ofPolynomial_add, derivBergman_add, hP₁d, hP₂d]⟩
    · rintro c _ _ ⟨P, hP0, hPd⟩
      exact ⟨c • P, by simp [hP0], by rw [ofPolynomial_smul, derivBergman_smul, hPd]⟩
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨q, hq_ball, hq_mem⟩ := Metric.dense_iff.mp
    (Complex.DiskWeightedBergmanSpace.dense_span_monomial (p := p) (α := p - 2))
    f.derivBergman ε hε
  obtain ⟨P, hP0, hPd⟩ := hprim q hq_mem
  let Q : Polynomial ℂ := Polynomial.C (f 0) + P
  refine ⟨ofPolynomial p Q, ?_, ⟨Q, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hq_ball ⊢
  have hQ0 : (ofPolynomial p Q - f) 0 = 0 := by simp [Q, hP0, mem_ball_self zero_lt_one]
  have hC : (ofPolynomial p (Polynomial.C (f 0))).derivBergman = 0 := by
    ext z hz
    rw [derivBergman_apply_of_mem _ hz, ofPolynomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz]
    simp
  rw [norm_eq_add_norm_derivBergman, hQ0, norm_zero, zero_add, derivBergman_sub,
    ofPolynomial_add, derivBergman_add, hC, zero_add, hPd]
  exact hq_ball

/-- The set of elements of `AnalyticBesovSpace p` represented by complex polynomials on
`Metric.ball (0 : ℂ) 1` is dense in `AnalyticBesovSpace p`. -/
theorem dense_polynomialSubspace {p : ℝ} [Fact (1 < p)] :
    Dense
      {f : AnalyticBesovSpace p | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} := by
  refine dense_range_ofPolynomial.mono ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨P, fun _ hz ↦ ofPolynomial_apply_of_mem P hz⟩

end MonomialsAndPolynomials

/-! ### 3. Bloch Space Inclusion and Bounded Point Evaluation (Remark 3.2) -/

section BlochInclusionAndEval

section BlochBounds

variable {p : ℝ} [Fact (1 < p)]

/-- Weighted derivative estimate on `AnalyticBesovSpace p`: for every `z ∈ ball 0 1`,
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ (p - 1) ^ (1 / p) * ‖f.derivBergman‖`. -/
theorem one_sub_sq_mul_norm_deriv_le (f : AnalyticBesovSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ (p - 1) ^ (1 / p) * ‖f.derivBergman‖ := by
  have hp : 0 < p := p_pos
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hev := f.derivBergman.norm_eval_le hz
  rw [f.derivBergman_apply_of_mem hz, show p - 2 + 1 = p - 1 by ring,
    show -((p - 2 + 2) / p) = (-1 : ℝ) by field_simp [hp.ne']; ring, Real.rpow_neg_one] at hev
  calc (1 - ‖z‖ ^ 2) * ‖deriv f z‖
      ≤ (1 - ‖z‖ ^ 2) * ((p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹ * ‖f.derivBergman‖) :=
        mul_le_mul_of_nonneg_left hev h1z.le
    _ = (p - 1) ^ (1 / p) * ‖f.derivBergman‖ := by field_simp [h1z.ne']

/-- Every `f : AnalyticBesovSpace p` satisfies `Complex.SatisfiesBlochBound`. -/
theorem satisfiesBlochBound (f : AnalyticBesovSpace p) : Complex.SatisfiesBlochBound f :=
  ⟨(p - 1) ^ (1 / p) * ‖f.derivBergman‖, fun _ hz ↦ f.one_sub_sq_mul_norm_deriv_le hz⟩

end BlochBounds

/-- Continuous complex-linear inclusion `AnalyticBesovSpace p →L[ℂ] Complex.DiskBlochSpace`. -/
def toBlochCLM (p : ℝ) [Fact (1 < p)] : AnalyticBesovSpace p →L[ℂ] Complex.DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f, f.differentiableOn, fun _ hz ↦ f.apply_of_notMem hz, f.satisfiesBlochBound⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (max 1 ((p - 1) ^ (1 / p)))
    (fun f ↦ by
      let B : Complex.DiskBlochSpace :=
        ⟨f, f.differentiableOn, fun _ hz ↦ f.apply_of_notMem hz, f.satisfiesBlochBound⟩
      have hsem : B.seminorm ≤ (p - 1) ^ (1 / p) * ‖f.derivBergman‖ :=
        B.seminorm_le_iff.mpr fun _ hz ↦ f.one_sub_sq_mul_norm_deriv_le hz
      change ‖B‖ ≤ max 1 ((p - 1) ^ (1 / p)) * ‖f‖
      rw [Complex.DiskBlochSpace.norm_eq_norm_zero_add_seminorm, norm_eq_add_norm_derivBergman,
        mul_add]
      have hB0 : B 0 = f 0 := rfl
      rw [hB0]
      linarith [(one_mul ‖f 0‖).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_left 1 ((p - 1) ^ (1 / p))) (norm_nonneg (f 0))),
        mul_le_mul_of_nonneg_right (le_max_right 1 ((p - 1) ^ (1 / p)))
          (norm_nonneg f.derivBergman)])

/-- Pointwise evaluation of `toBlochCLM p f` coincides with `f`. -/
@[simp, grind =]
theorem toBlochCLM_apply {p : ℝ} [Fact (1 < p)] (f : AnalyticBesovSpace p) (z : ℂ) :
    toBlochCLM p f z = f z := rfl

/-- Bounded point-evaluation continuous linear functional `f ↦ f a` on `AnalyticBesovSpace p`
for `a ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (p : ℝ) [Fact (1 < p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    AnalyticBesovSpace p →L[ℂ] ℂ :=
  (Complex.DiskBlochSpace.evalCLM ha).comp (toBlochCLM p)

/-- Evaluation formula for `AnalyticBesovSpace.evalCLM`. -/
@[simp, grind =]
theorem evalCLM_apply {p : ℝ} [Fact (1 < p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : AnalyticBesovSpace p) : evalCLM p ha f = f a := rfl

/-- Point evaluation at any `a ∈ Metric.ball (0 : ℂ) 1` is continuous on `AnalyticBesovSpace p`. -/
theorem continuous_eval {p : ℝ} [Fact (1 < p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    Continuous (fun f : AnalyticBesovSpace p ↦ f a) := (evalCLM p ha).continuous

end BlochInclusionAndEval

/-! ### 4. Weighted Integrability and Bounded Holomorphic / Polynomial Multipliers -/

section Multipliers

section Integrability

variable {p : ℝ} [Fact (1 < p)]

private lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)
  rw [Real.log_rpow hx0] at h1
  exact (le_div_iff₀' hδ).mpr (by linarith)

/-- Weighted area integrability of elements of `AnalyticBesovSpace p`: for $1 < p < \infty$ and
`f : AnalyticBesovSpace p`, the function `z ↦ (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖f z‖ ^ p` is integrable
with respect to `Complex.diskAreaMeasure`. -/
theorem integrable_besov_weight_norm_rpow (f : AnalyticBesovSpace p) :
    Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖f z‖ ^ p) Complex.diskAreaMeasure := by
  have hp : 0 < p := p_pos
  have hp1 : 0 < p - 1 := p_sub_one_pos
  let δ : ℝ := (p - 1) / (2 * p)
  have hδ : 0 < δ := by positivity
  let B : Complex.DiskBlochSpace := toBlochCLM p f
  have hmeas : AEStronglyMeasurable (fun z ↦ (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖f z‖ ^ p)
      Complex.diskAreaMeasure :=
    Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
        Or.inl (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z] : 0 < 1 - ‖z‖ ^ 2).ne').mul
        (f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le))
  let M : ℝ := (1 + (1 / 2 : ℝ) * ((4 : ℝ) ^ δ / δ)) * ‖B‖
  have hM_nn : 0 ≤ M := by positivity
  let α₀ : ℝ := (p - 3) / 2
  have _ : Fact (-1 < α₀) := ⟨by dsimp only [α₀]; linarith [(Fact.out : 1 < p)]⟩
  refine ((Complex.integrable_one_sub_norm_sq_rpow_diskAreaMeasure α₀).const_mul (M ^ p)).mono'
    hmeas ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_le_one : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  have h1z_lin : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hbloch := B.norm_apply_le_log_mul_norm hz
  have hquot_le : (1 + ‖z‖) / (1 - ‖z‖) ≤ 4 / (1 - ‖z‖ ^ 2) := by
    rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring,
      div_le_div_iff₀ h1z_lin (mul_pos h1z_lin (by linarith [norm_nonneg z]))]
    nlinarith [norm_nonneg z, hz1]
  have hlog_le : Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤
      ((4 : ℝ) ^ δ / δ) * (1 - ‖z‖ ^ 2) ^ (-δ) := by
    have h1 := Real.log_le_log (div_pos (by linarith [norm_nonneg z]) h1z_lin) hquot_le
    have h2 := log_le_rpow_div (x := 4 / (1 - ‖z‖ ^ 2)) (δ := δ)
      (by rw [one_le_div h1z_pos]; linarith) hδ
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) h1z_pos.le] at h2
    calc Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ (4 : ℝ) ^ δ / (1 - ‖z‖ ^ 2) ^ δ / δ := h1.trans h2
      _ = ((4 : ℝ) ^ δ / δ) * ((1 - ‖z‖ ^ 2) ^ δ)⁻¹ := by ring
      _ = ((4 : ℝ) ^ δ / δ) * (1 - ‖z‖ ^ 2) ^ (-δ) := by rw [Real.rpow_neg h1z_pos.le]
  have h1_le_negδ : (1 : ℝ) ≤ (1 - ‖z‖ ^ 2) ^ (-δ) := by
    rw [Real.rpow_neg h1z_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos h1z_pos δ)]
    exact Real.rpow_le_one h1z_pos.le h1z_le_one hδ.le
  have hfz_M : ‖f z‖ ≤ M * (1 - ‖z‖ ^ 2) ^ (-δ) := by
    set Cδ : ℝ := (4 : ℝ) ^ δ / δ
    have hCδ : 0 ≤ Cδ := by positivity
    have hstep : 1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤
        (1 + (1 / 2 : ℝ) * Cδ) * (1 - ‖z‖ ^ 2) ^ (-δ) := by nlinarith [hlog_le, h1_le_negδ]
    exact hbloch.trans ((mul_le_mul_of_nonneg_right hstep (norm_nonneg B)).trans_eq
      (by dsimp only [M, Cδ]; ring))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1z_pos.le _)
    (Real.rpow_nonneg (norm_nonneg _) _))]
  calc (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖f z‖ ^ p
      ≤ (1 - ‖z‖ ^ 2) ^ (p - 2) * (M * (1 - ‖z‖ ^ 2) ^ (-δ)) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hfz_M hp.le)
          (Real.rpow_nonneg h1z_pos.le _)
    _ = M ^ p * ((1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖z‖ ^ 2) ^ (-δ * p)) := by
        rw [Real.mul_rpow hM_nn (Real.rpow_nonneg h1z_pos.le _), ← Real.rpow_mul h1z_pos.le]; ring
    _ = M ^ p * (1 - ‖z‖ ^ 2) ^ α₀ := by
        rw [← Real.rpow_add h1z_pos]; congr 2; dsimp only [δ, α₀]
        have hexp : p - 2 + -((p - 1) / (2 * p)) * p = (p - 3) / 2 := by field_simp [hp.ne']; ring
        exact hexp

/-- Every `f : AnalyticBesovSpace p` ($1 < p < \infty$) belongs to
`MemLp f (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2))`. -/
theorem memLp_weightedDiskAreaMeasure (f : AnalyticBesovSpace p) :
    MemLp f (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (p - 2)) := by
  have hp : 0 < p := p_pos
  have hmeas : AEStronglyMeasurable (f : ℂ → ℂ) (Complex.weightedDiskAreaMeasure (p - 2)) :=
    Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn f.continuousOn
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, Complex.integrable_weightedDiskAreaMeasure_iff]
  simpa only [smul_eq_mul] using f.integrable_besov_weight_norm_rpow

end Integrability

/-- If $g \in H^\infty(\mathbb{D})$ and $g' \in H^\infty(\mathbb{D})$, then for every
$f \in B_p$ ($1 < p < \infty$) the pointwise product $f g$ belongs to $B_p$. -/
theorem mem_besov_mul_of_isBoundedHolomorphicOn {p : ℝ} [Fact (1 < p)]
    {g : ℂ → ℂ} (hg : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g)
    (hdg : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (deriv g))
    (f : AnalyticBesovSpace p) :
    ∃ fg : AnalyticBesovSpace p, ∀ z ∈ ball (0 : ℂ) 1, fg z = f z * g z := by
  rcases hg.2 with ⟨Mg, _, hMg⟩
  rcases hdg.2 with ⟨Mdg, _, hMdg⟩
  have hmem1 : MemLp (fun z ↦ deriv f z * g z) (ENNReal.ofReal p)
      (Complex.weightedDiskAreaMeasure (p - 2)) :=
    MemLp.of_le_mul f.memLp_deriv (c := Mg)
      (Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        ((DifferentiableOn.deriv f.differentiableOn isOpen_ball).continuousOn.mul
          hg.1.continuousOn))
      ((Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦ by
        rw [norm_mul, mul_comm Mg]; exact mul_le_mul_of_nonneg_left (hMg z hz) (norm_nonneg _))
  have hmem2 : MemLp (fun z ↦ f z * deriv g z) (ENNReal.ofReal p)
      (Complex.weightedDiskAreaMeasure (p - 2)) :=
    MemLp.of_le_mul f.memLp_weightedDiskAreaMeasure (c := Mdg)
      (Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (f.continuousOn.mul hdg.1.continuousOn))
      ((Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦ by
        rw [norm_mul, mul_comm Mdg]; exact mul_le_mul_of_nonneg_left (hMdg z hz) (norm_nonneg _))
  have hmem_deriv : MemLp (deriv (fun z ↦ f z * g z)) (ENNReal.ofReal p)
      (Complex.weightedDiskAreaMeasure (p - 2)) :=
    (hmem1.add hmem2).ae_eq <|
      (Complex.ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦
        (deriv_mul (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
          (hg.1.differentiableAt (isOpen_ball.mem_nhds hz))).symm
  exact ⟨mkOfDifferentiableOn p (fun z ↦ f z * g z) (f.differentiableOn.mul hg.1) hmem_deriv,
    fun z hz ↦ mkOfDifferentiableOn_apply_of_mem p _ _ _ hz⟩

/-- Every complex polynomial `P : Polynomial ℂ` is a multiplier of `AnalyticBesovSpace p`
($1 < p < \infty$). -/
theorem exists_mul_polynomial_besov {p : ℝ} [Fact (1 < p)] (P : Polynomial ℂ)
    (f : AnalyticBesovSpace p) :
    ∃ Pf : AnalyticBesovSpace p, ∀ z ∈ ball (0 : ℂ) 1, Pf z = P.eval z * f z := by
  obtain ⟨MP, hMP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  obtain ⟨MP', hMP'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.derivative.continuous.continuousOn
  have hg : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ P.eval z) :=
    ⟨P.differentiableOn, max MP 0, le_max_right _ _, fun z hz ↦
      (hMP z (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz).le)).trans (le_max_left _ _)⟩
  have hdg : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (deriv (fun z ↦ P.eval z)) :=
    ⟨DifferentiableOn.deriv P.differentiableOn isOpen_ball,
      max MP' 0, le_max_right _ _, fun z hz ↦ by
        rw [P.deriv]
        exact (hMP' z (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz).le)).trans
          (le_max_left _ _)⟩
  obtain ⟨fg, hfg⟩ := mem_besov_mul_of_isBoundedHolomorphicOn hg hdg f
  exact ⟨fg, fun z hz ↦ (hfg z hz).trans (mul_comm _ _)⟩

end Multipliers

end AnalyticBesovSpace

end Papers.arxiv_2512_05798

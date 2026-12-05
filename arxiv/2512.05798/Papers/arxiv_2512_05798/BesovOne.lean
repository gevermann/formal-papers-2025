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

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Analytic Besov Space $B_1$

Develops the analytic Besov space $B_1$ on the open unit disc $\mathbb{D} = B(0, 1) \subset
\mathbb{C}$ under standard Lean axioms, establishing its Banach space structure, exact norm
$\|f\|_{B_1} = |f(0)| + |f'(0)| + \int_{\mathbb{D}} |f''(z)|\,\mathrm{d}A(z)$, polynomial density,
and bounded interior point-evaluation functionals.

## Main declarations

* `Papers.arxiv_2512_05798.AnalyticBesovOneSpace`:
  the analytic Besov space $B_1$ of holomorphic functions on `Metric.ball (0 : ℂ) 1` (normalized
  to vanish outside `Metric.ball (0 : ℂ) 1`) with `deriv (deriv f) ∈ L¹(diskAreaMeasure)`.
* `Papers.arxiv_2512_05798.AnalyticBesovOneSpace.secondDerivBergman`:
  the second derivative `deriv (deriv f)` viewed in `Complex.DiskWeightedBergmanSpace 1 0`.
* `Papers.arxiv_2512_05798.AnalyticBesovOneSpace.instCompleteSpace`,
  `Papers.arxiv_2512_05798.AnalyticBesovOneSpace.norm_eq_add_integral`:
  Banach space structure and exact norm formula
  $\|f\|_{B_1} = |f(0)| + |f'(0)| + \int_{\mathbb{D}} |f''(z)|\,\mathrm{d}A(z)$.
* `Papers.arxiv_2512_05798.AnalyticBesovOneSpace.ofPolynomial`,
  `Papers.arxiv_2512_05798.AnalyticBesovOneSpace.dense_range_ofPolynomial`,
  `Papers.arxiv_2512_05798.AnalyticBesovOneSpace.evalCLM`:
  polynomial embedding, norm density of polynomials, and continuous point evaluations on $B_1$.

## Source correspondence

* `Multiplicative_operators_5-12-2025.tex`:
  - Section 3 (`\label{almultbesovsec}`, lines 412--416): `AnalyticBesovOneSpace`,
    `AnalyticBesovOneSpace.norm_eq_add_integral`, `AnalyticBesovOneSpace.instCompleteSpace`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2512_05798

/-! ### Private Radial Primitive Helpers -/

private lemma real_mul_mem_ball_one {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma deriv_indicator_ball_eq_one {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z :=
  Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using indicator_of_mem hw f

private lemma deriv_deriv_indicator_ball_eq {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv ((ball (0 : ℂ) 1).indicator f)) z = deriv (deriv f) z :=
  Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using deriv_indicator_ball_eq_one hw

private lemma hasDerivAt_comp_ofReal_mul_one {f : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hf : HasDerivAt f (deriv f ((t : ℂ) * z)) ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp := ((hf.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
  have hval : ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv f ((t : ℂ) * z)))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv f ((t : ℂ) * z) := by simp
  rwa [hval] at hcomp

private lemma sub_apply_zero_eq_integral_radial_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_ofReal_mul_one
      (hf.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball_one ht hz))).hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv f ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((DifferentiableOn.deriv hf isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun _ ht ↦ real_mul_mem_ball_one ht hz)
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

private lemma hasDerivAt_radialPrimitive_one {g : ℂ → ℂ}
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
      fun _ ht ↦ real_mul_mem_ball_one ht hw)
  have hF'_cont : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun _ ht ↦ real_mul_mem_ball_one ht hz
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
      have hcomp := hasDerivAt_comp_ofReal_mul_one
        (hg.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball_one ht hz))).hasDerivAt
      exact ((Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp).congr_deriv
        (by
          simp only [F', Complex.ofRealCLM_apply]
          rw [Complex.ofReal_one, one_mul, add_comm]
          ring)
    rw [← uIcc_of_le zero_le_one] at hF'_cont
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt ht_deriv hF'_cont.intervalIntegrable
  rwa [hval] at hleib

/-! ### The Analytic Besov Space $B_1$ -/

/-- The analytic Besov space $B_1$ of holomorphic functions on `Metric.ball (0 : ℂ) 1` (normalized
to vanish outside `Metric.ball (0 : ℂ) 1`) whose second derivative `deriv (deriv f)` lies in
`L¹(Complex.diskAreaMeasure)`. -/
structure AnalyticBesovOneSpace where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- `L¹` integrability of the second derivative `deriv (deriv toFun)` on the unit disc. -/
  memLp_secondDeriv' : MemLp (deriv (deriv toFun)) 1 Complex.diskAreaMeasure
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace AnalyticBesovOneSpace

/-- `FunLike` instance viewing an element of `AnalyticBesovOneSpace` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike AnalyticBesovOneSpace ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Coercion of an explicitly constructed `AnalyticBesovOneSpace` element. -/
@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : AnalyticBesovOneSpace) z = f z := rfl

/-- Every element of `AnalyticBesovOneSpace` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : AnalyticBesovOneSpace) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `AnalyticBesovOneSpace` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : AnalyticBesovOneSpace) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- The second derivative of `f : AnalyticBesovOneSpace` belongs to `MemLp _ 1 diskAreaMeasure`. -/
theorem memLp_secondDeriv (f : AnalyticBesovOneSpace) :
    MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure := f.memLp_secondDeriv'

/-- Every element of `AnalyticBesovOneSpace` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : AnalyticBesovOneSpace) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `AnalyticBesovOneSpace` are equal iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : AnalyticBesovOneSpace} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `AnalyticBesovOneSpace` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` whose second derivative is `L¹` against `Complex.diskAreaMeasure`. -/
def mkOfDifferentiableOn (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure) : AnalyticBesovOneSpace where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := by exact hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp_secondDeriv' := by
    exact hm.ae_eq <| Complex.ae_mem_ball_diskAreaMeasure.mono fun _ hz ↦
      (deriv_deriv_indicator_ball_eq hz).symm
  eq_zero_of_notMem' := by exact fun _ hz ↦ indicator_of_notMem hz f

/-- Definitional expansion of `AnalyticBesovOneSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure) (z : ℂ) :
    mkOfDifferentiableOn f hf hm z = (ball (0 : ℂ) 1).indicator f z := rfl

/-- Evaluation of `mkOfDifferentiableOn` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hm z = f z := indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hm z = 0 := indicator_of_notMem hz f

/-- Inside `Metric.ball (0 : ℂ) 1`, the first derivative of `mkOfDifferentiableOn` agrees with
`deriv f`. -/
@[simp]
theorem deriv_mkOfDifferentiableOn_of_mem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (mkOfDifferentiableOn f hf hm) z = deriv f z := by
  change deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z
  exact deriv_indicator_ball_eq_one hz

/-- Inside `Metric.ball (0 : ℂ) 1`, the second derivative of `mkOfDifferentiableOn` agrees with
`deriv (deriv f)`. -/
@[simp]
theorem secondDeriv_mkOfDifferentiableOn_of_mem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv (deriv f)) 1 Complex.diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv (mkOfDifferentiableOn f hf hm)) z = deriv (deriv f) z := by
  change deriv (deriv ((ball (0 : ℂ) 1).indicator f)) z = deriv (deriv f) z
  exact deriv_deriv_indicator_ball_eq hz

/-- The second derivative of `f : AnalyticBesovOneSpace` viewed as an element of the unweighted
Bergman space `Complex.DiskWeightedBergmanSpace 1 0`. -/
def secondDerivBergman (f : AnalyticBesovOneSpace) :
    Complex.DiskWeightedBergmanSpace 1 0 :=
  Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn 1 0 (deriv (deriv f))
    (DifferentiableOn.deriv (DifferentiableOn.deriv f.differentiableOn isOpen_ball) isOpen_ball)
    (by
      rw [ENNReal.ofReal_one, Complex.weightedDiskAreaMeasure_zero]
      exact f.memLp_secondDeriv)

/-- Definitional expansion of `AnalyticBesovOneSpace.secondDerivBergman`. -/
theorem secondDerivBergman_def (f : AnalyticBesovOneSpace) :
    f.secondDerivBergman =
      Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn 1 0 (deriv (deriv f))
        (DifferentiableOn.deriv (DifferentiableOn.deriv f.differentiableOn isOpen_ball)
          isOpen_ball)
        (by
          rw [ENNReal.ofReal_one, Complex.weightedDiskAreaMeasure_zero]
          exact f.memLp_secondDeriv) := rfl

/-- Inside `Metric.ball (0 : ℂ) 1`, `f.secondDerivBergman z` equals `deriv (deriv f) z`. -/
@[simp, grind =]
theorem secondDerivBergman_apply_of_mem (f : AnalyticBesovOneSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    f.secondDerivBergman z = deriv (deriv f) z :=
  Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 1 0 _ _ _ hz

/-- Radial fundamental theorem of calculus for `deriv f` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_sub_deriv_zero_eq_integral (f : AnalyticBesovOneSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv f z - deriv f 0 = ∫ t in (0 : ℝ)..1, z * f.secondDerivBergman ((t : ℂ) * z) := by
  rw [sub_apply_zero_eq_integral_radial_one
    (DifferentiableOn.deriv f.differentiableOn isOpen_ball) hz]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [f.secondDerivBergman_apply_of_mem (real_mul_mem_ball_one ht hz)]

/-- Two elements of `AnalyticBesovOneSpace` sharing `f 0`, `deriv f 0`, and `secondDerivBergman`
are equal. -/
theorem ext_of_eval_zero_deriv_zero_secondDerivBergman {f g : AnalyticBesovOneSpace}
    (h0 : f 0 = g 0) (h1 : deriv f 0 = deriv g 0)
    (h2 : f.secondDerivBergman = g.secondDerivBergman) : f = g := by
  have hd : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = deriv g z := fun z hz ↦ by
    have hf := f.deriv_sub_deriv_zero_eq_integral hz
    have hg := g.deriv_sub_deriv_zero_eq_integral hz
    rw [h1, h2] at hf
    exact sub_left_inj.mp (hf.trans hg.symm)
  ext z hz
  have hf := sub_apply_zero_eq_integral_radial_one f.differentiableOn hz
  have hg := sub_apply_zero_eq_integral_radial_one g.differentiableOn hz
  have hint : ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) =
      ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hd _ (real_mul_mem_ball_one ht hz)]
  rw [h0, hint] at hf
  exact sub_left_inj.mp (hf.trans hg.symm)

private lemma deriv_neg_fun (f : ℂ → ℂ) (z : ℂ) :
    deriv (fun w ↦ -f w) z = -deriv f z := deriv.neg

/-- Canonical `Fact ((1 : ℝ) ≤ 1)` instance so `DiskWeightedBergmanSpace 1 0` has its Banach space
API in `AnalyticBesovOneSpace`. -/
instance instFactOneLeOne : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

/-- Canonical `Fact ((-1 : ℝ) < 0)` instance so `DiskWeightedBergmanSpace 1 0` has polynomial
density in `AnalyticBesovOneSpace`. -/
instance instFactNegOneLtZero : Fact ((-1 : ℝ) < 0) := ⟨by norm_num⟩

/-- Construct the unique element of `AnalyticBesovOneSpace` with `f 0 = c₀`, `deriv f 0 = c₁`,
and `f.secondDerivBergman = g` by applying two radial primitives. -/
def ofZeroDerivSecondDeriv (c₀ c₁ : ℂ) (g : Complex.DiskWeightedBergmanSpace 1 0) :
    AnalyticBesovOneSpace :=
  let h : ℂ → ℂ := fun w ↦ c₁ + ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)
  let f : ℂ → ℂ := fun z ↦ c₀ + ∫ t in (0 : ℝ)..1, z * h ((t : ℂ) * z)
  mkOfDifferentiableOn f
    (by
      have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun _ hw ↦
        ((hasDerivAt_radialPrimitive_one g.differentiableOn hw).const_add
          c₁).differentiableAt.differentiableWithinAt
      exact fun _ hz ↦ ((hasDerivAt_radialPrimitive_one hh_diff hz).const_add
        c₀).differentiableAt.differentiableWithinAt)
    (by
      have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun _ hw ↦
        ((hasDerivAt_radialPrimitive_one g.differentiableOn hw).const_add
          c₁).differentiableAt.differentiableWithinAt
      have hh_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv h w = g w := fun _ hw ↦
        ((hasDerivAt_radialPrimitive_one g.differentiableOn hw).const_add c₁).deriv
      have hf_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = h z := fun _ hz ↦
        ((hasDerivAt_radialPrimitive_one hh_diff hz).const_add c₀).deriv
      have hf_deriv2 : ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv f) z = g z := fun z hz ↦ by
        have heq : deriv (deriv f) z = deriv h z := Filter.EventuallyEq.deriv_eq <| by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hf_deriv w hw
        exact heq.trans (hh_deriv z hz)
      have hmem : MemLp (g : ℂ → ℂ) 1 Complex.diskAreaMeasure := by
        have hg := g.memLp
        rwa [ENNReal.ofReal_one, Complex.weightedDiskAreaMeasure_zero] at hg
      exact hmem.ae_eq (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ (hf_deriv2 z hz).symm))

/-- Value of `ofZeroDerivSecondDeriv c₀ c₁ g` at the origin equals `c₀`. -/
@[simp, grind =]
theorem ofZeroDerivSecondDeriv_apply_zero (c₀ c₁ : ℂ)
    (g : Complex.DiskWeightedBergmanSpace 1 0) :
    ofZeroDerivSecondDeriv c₀ c₁ g 0 = c₀ := by
  simp [ofZeroDerivSecondDeriv, mem_ball_self zero_lt_one]

/-- First derivative of `ofZeroDerivSecondDeriv c₀ c₁ g` at the origin equals `c₁`. -/
@[simp, grind =]
theorem deriv_ofZeroDerivSecondDeriv_zero (c₀ c₁ : ℂ)
    (g : Complex.DiskWeightedBergmanSpace 1 0) :
    deriv (ofZeroDerivSecondDeriv c₀ c₁ g) 0 = c₁ := by
  let h : ℂ → ℂ := fun w ↦ c₁ + ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun _ hw ↦
    ((hasDerivAt_radialPrimitive_one g.differentiableOn hw).const_add
      c₁).differentiableAt.differentiableWithinAt
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rw [ofZeroDerivSecondDeriv, deriv_mkOfDifferentiableOn_of_mem _ _ _ hz0]
  have hd := ((hasDerivAt_radialPrimitive_one hh_diff hz0).const_add c₀).deriv
  simpa [h] using hd

/-- Second-derivative Bergman component of `ofZeroDerivSecondDeriv c₀ c₁ g` equals `g`. -/
@[simp, grind =]
theorem secondDerivBergman_ofZeroDerivSecondDeriv (c₀ c₁ : ℂ)
    (g : Complex.DiskWeightedBergmanSpace 1 0) :
    (ofZeroDerivSecondDeriv c₀ c₁ g).secondDerivBergman = g := by
  let h : ℂ → ℂ := fun w ↦ c₁ + ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun _ hw ↦
    ((hasDerivAt_radialPrimitive_one g.differentiableOn hw).const_add
      c₁).differentiableAt.differentiableWithinAt
  ext z hz
  rw [secondDerivBergman_apply_of_mem _ hz, ofZeroDerivSecondDeriv,
    secondDeriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
  have hf_deriv : ∀ w ∈ ball (0 : ℂ) 1,
      deriv (fun u : ℂ ↦ c₀ + ∫ t in (0 : ℝ)..1, u * h ((t : ℂ) * u)) w = h w := fun _ hw ↦
    ((hasDerivAt_radialPrimitive_one hh_diff hw).const_add c₀).deriv
  have heq : deriv (deriv (fun u : ℂ ↦ c₀ + ∫ t in (0 : ℝ)..1, u * h ((t : ℂ) * u))) z =
      deriv h z := Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hf_deriv w hw
  rw [heq]
  exact ((hasDerivAt_radialPrimitive_one g.differentiableOn hz).const_add c₁).deriv

/-- Zero element of `AnalyticBesovOneSpace`. -/
instance instZero : Zero AnalyticBesovOneSpace where
  zero := ⟨0, differentiableOn_const 0,
    by exact MemLp.zero.ae_eq (Eventually.of_forall fun _ ↦ by simp), fun _ _ ↦ rfl⟩

/-- Pointwise addition on `AnalyticBesovOneSpace`. -/
instance instAdd : Add AnalyticBesovOneSpace where
  add f g :=
    ⟨f + g, f.differentiableOn.add g.differentiableOn,
      by
        refine (f.memLp_secondDeriv.add g.memLp_secondDeriv).ae_eq ?_
        filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
        have hf1 : DifferentiableAt ℂ (deriv f) z :=
          (DifferentiableOn.deriv f.differentiableOn isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hz)
        have hg1 : DifferentiableAt ℂ (deriv g) z :=
          (DifferentiableOn.deriv g.differentiableOn isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hz)
        have h_eq : deriv (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ deriv f w + deriv g w := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
            (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
        exact (h_eq.deriv_eq.trans (deriv_add hf1 hg1)).symm,
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise negation on `AnalyticBesovOneSpace`. -/
instance instNeg : Neg AnalyticBesovOneSpace where
  neg f :=
    ⟨-f, f.differentiableOn.neg,
      by
        refine f.memLp_secondDeriv.neg.ae_eq (Eventually.of_forall fun z ↦ ?_)
        have h1 : deriv (fun w : ℂ ↦ -f w) = fun w ↦ -deriv f w := by
          ext w; exact deriv_neg_fun f w
        change -deriv (deriv f) z = deriv (deriv (fun w ↦ -f w)) z
        rw [h1, deriv_neg_fun],
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Pointwise subtraction on `AnalyticBesovOneSpace`. -/
instance instSub : Sub AnalyticBesovOneSpace where
  sub f g :=
    ⟨f - g, f.differentiableOn.sub g.differentiableOn,
      by
        refine (f.memLp_secondDeriv.sub g.memLp_secondDeriv).ae_eq ?_
        filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
        have hf1 : DifferentiableAt ℂ (deriv f) z :=
          (DifferentiableOn.deriv f.differentiableOn isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hz)
        have hg1 : DifferentiableAt ℂ (deriv g) z :=
          (DifferentiableOn.deriv g.differentiableOn isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hz)
        have h_eq : deriv (fun w ↦ f w - g w) =ᶠ[𝓝 z] fun w ↦ deriv f w - deriv g w := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact deriv_sub (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
            (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
        exact (h_eq.deriv_eq.trans (deriv_sub hf1 hg1)).symm,
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise complex scalar multiplication on `AnalyticBesovOneSpace`. -/
instance instSMulComplex : SMul ℂ AnalyticBesovOneSpace where
  smul c f :=
    ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
      by
        refine (f.memLp_secondDeriv.const_smul c).ae_eq ?_
        filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
        have hf1 : DifferentiableAt ℂ (deriv f) z :=
          (DifferentiableOn.deriv f.differentiableOn isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hz)
        have h_eq : deriv (fun w ↦ c * f w) =ᶠ[𝓝 z] fun w ↦ c * deriv f w := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
        change c * deriv (deriv f) z = deriv (deriv (fun w ↦ c * f w)) z
        exact (h_eq.deriv_eq.trans (deriv_const_mul c hf1)).symm,
      by exact fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Pointwise real scalar multiplication on `AnalyticBesovOneSpace`. -/
instance instSMulReal : SMul ℝ AnalyticBesovOneSpace where smul r f := (r : ℂ) • f

/-- Pointwise evaluation of `(0 : AnalyticBesovOneSpace)`. -/
@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : AnalyticBesovOneSpace) z = 0 := rfl
/-- Pointwise evaluation of addition in `AnalyticBesovOneSpace`. -/
@[simp, grind =] theorem add_apply (f g : AnalyticBesovOneSpace) (z : ℂ) :
    (f + g) z = f z + g z := rfl
/-- Pointwise evaluation of negation in `AnalyticBesovOneSpace`. -/
@[simp, grind =] theorem neg_apply (f : AnalyticBesovOneSpace) (z : ℂ) : (-f) z = -f z := rfl
/-- Pointwise evaluation of subtraction in `AnalyticBesovOneSpace`. -/
@[simp, grind =] theorem sub_apply (f g : AnalyticBesovOneSpace) (z : ℂ) :
    (f - g) z = f z - g z := rfl
/-- Pointwise evaluation of complex scalar multiplication in `AnalyticBesovOneSpace`. -/
@[simp, grind =] theorem smul_apply (c : ℂ) (f : AnalyticBesovOneSpace) (z : ℂ) :
    (c • f) z = c * f z := rfl
/-- Pointwise evaluation of real scalar multiplication in `AnalyticBesovOneSpace`. -/
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : AnalyticBesovOneSpace) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := rfl

/-- Additive commutative group structure on `AnalyticBesovOneSpace`. -/
instance instAddCommGroup : AddCommGroup AnalyticBesovOneSpace where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Complex module structure on `AnalyticBesovOneSpace`. -/
instance instModuleComplex : Module ℂ AnalyticBesovOneSpace where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real module structure on `AnalyticBesovOneSpace`. -/
instance instModuleReal : Module ℝ AnalyticBesovOneSpace where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → AnalyticBesovOneSpace`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ AnalyticBesovOneSpace where
  smul_assoc _ _ _ := by ext z _; simp [mul_assoc]

@[simp, grind =] theorem secondDerivBergman_zero :
    (0 : AnalyticBesovOneSpace).secondDerivBergman = 0 := by
  ext z hz
  rw [secondDerivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.zero_apply]
  change deriv (deriv (0 : ℂ → ℂ)) z = 0; simp

@[simp, grind =] theorem secondDerivBergman_add (f g : AnalyticBesovOneSpace) :
    (f + g).secondDerivBergman = f.secondDerivBergman + g.secondDerivBergman := by
  ext z hz
  rw [secondDerivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.add_apply,
    secondDerivBergman_apply_of_mem _ hz, secondDerivBergman_apply_of_mem _ hz]
  have h_eq : deriv (f + g : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ deriv f w + deriv g w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
      (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
  exact h_eq.deriv_eq.trans
    (deriv_add ((DifferentiableOn.deriv f.differentiableOn isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz))
      ((DifferentiableOn.deriv g.differentiableOn isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)))

@[simp, grind =] theorem secondDerivBergman_neg (f : AnalyticBesovOneSpace) :
    (-f).secondDerivBergman = -f.secondDerivBergman := by
  ext z hz
  rw [secondDerivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.neg_apply,
    secondDerivBergman_apply_of_mem _ hz]
  have h1 : deriv (fun w : ℂ ↦ -f w) = fun w ↦ -deriv f w := by
    ext w; exact deriv_neg_fun f w
  change deriv (deriv (fun w ↦ -f w)) z = -deriv (deriv f) z
  rw [h1, deriv_neg_fun]

@[simp, grind =] theorem secondDerivBergman_sub (f g : AnalyticBesovOneSpace) :
    (f - g).secondDerivBergman = f.secondDerivBergman - g.secondDerivBergman := by
  ext z hz
  rw [secondDerivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.sub_apply,
    secondDerivBergman_apply_of_mem _ hz, secondDerivBergman_apply_of_mem _ hz]
  have h_eq : deriv (f - g : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ deriv f w - deriv g w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_sub (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
      (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
  exact h_eq.deriv_eq.trans
    (deriv_sub ((DifferentiableOn.deriv f.differentiableOn isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz))
      ((DifferentiableOn.deriv g.differentiableOn isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)))

@[simp, grind =] theorem secondDerivBergman_smul (c : ℂ) (f : AnalyticBesovOneSpace) :
    (c • f).secondDerivBergman = c • f.secondDerivBergman := by
  ext z hz
  rw [secondDerivBergman_apply_of_mem _ hz, Complex.DiskWeightedBergmanSpace.smul_apply,
    secondDerivBergman_apply_of_mem _ hz]
  have h_eq : deriv (c • (f : ℂ → ℂ)) =ᶠ[𝓝 z] fun w ↦ c * deriv f w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
  exact h_eq.deriv_eq.trans
    (deriv_const_mul c ((DifferentiableOn.deriv f.differentiableOn isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz)))

/-- Canonical `ℂ`-linear map from `AnalyticBesovOneSpace` into
`WithLp 1 (ℂ × WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace 1 0))`. -/
def toWithLpLinearMap :
    AnalyticBesovOneSpace →ₗ[ℂ]
      WithLp 1 (ℂ × WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace 1 0)) where
  toFun f := WithLp.toLp 1 (f 0, WithLp.toLp 1 (deriv f 0, f.secondDerivBergman))
  map_add' f g := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hderiv : deriv (f + g : AnalyticBesovOneSpace) 0 = deriv f 0 + deriv g 0 :=
      deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0))
        (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0))
    have hsec : (f + g).secondDerivBergman = f.secondDerivBergman + g.secondDerivBergman :=
      secondDerivBergman_add f g
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    apply WithLp.ofLp_injective
    exact Prod.ext hderiv hsec
  map_smul' c f := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hderiv : deriv (c • f : AnalyticBesovOneSpace) 0 = c * deriv f 0 :=
      deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0))
    have hsec : (c • f).secondDerivBergman = c • f.secondDerivBergman :=
      secondDerivBergman_smul c f
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    apply WithLp.ofLp_injective
    exact Prod.ext hderiv hsec

/-- Injectivity of `AnalyticBesovOneSpace.toWithLpLinearMap`. -/
theorem toWithLpLinearMap_injective : Function.Injective toWithLpLinearMap := by
  intro f g hfg
  have h1 := congrArg WithLp.ofLp hfg
  have h2 := congrArg WithLp.ofLp (congrArg Prod.snd h1)
  exact ext_of_eval_zero_deriv_zero_secondDerivBergman (congrArg Prod.fst h1)
    (congrArg Prod.fst h2) (congrArg Prod.snd h2)

/-- `NormedAddCommGroup` structure on `AnalyticBesovOneSpace` with exact norm
`‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + ‖f.secondDerivBergman‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup AnalyticBesovOneSpace :=
  NormedAddCommGroup.induced AnalyticBesovOneSpace
    (WithLp 1 (ℂ × WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace 1 0)))
    toWithLpLinearMap.toAddMonoidHom toWithLpLinearMap_injective

/-- Complex `NormedSpace` structure on `AnalyticBesovOneSpace`. -/
instance instNormedSpace : NormedSpace ℂ AnalyticBesovOneSpace :=
  NormedSpace.induced ℂ AnalyticBesovOneSpace
    (WithLp 1 (ℂ × WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace 1 0)))
    toWithLpLinearMap

/-- Real `NormedSpace` structure on `AnalyticBesovOneSpace`. -/
instance instNormedSpaceReal : NormedSpace ℝ AnalyticBesovOneSpace :=
  NormedSpace.restrictScalars ℝ ℂ AnalyticBesovOneSpace

private noncomputable def toWithLpEquivAux :
    AnalyticBesovOneSpace ≃ₗᵢ[ℂ]
      WithLp 1 (ℂ × WithLp 1 (ℂ × Complex.DiskWeightedBergmanSpace 1 0)) where
  toLinearMap := toWithLpLinearMap
  invFun x := ofZeroDerivSecondDeriv x.fst x.snd.fst x.snd.snd
  left_inv f := ext_of_eval_zero_deriv_zero_secondDerivBergman
    (ofZeroDerivSecondDeriv_apply_zero _ _ _) (deriv_ofZeroDerivSecondDeriv_zero _ _ _)
    (secondDerivBergman_ofZeroDerivSecondDeriv _ _ _)
  right_inv x := by
    apply WithLp.ofLp_injective
    refine Prod.ext (ofZeroDerivSecondDeriv_apply_zero _ _ _) ?_
    apply WithLp.ofLp_injective
    exact Prod.ext (deriv_ofZeroDerivSecondDeriv_zero _ _ _)
      (secondDerivBergman_ofZeroDerivSecondDeriv _ _ _)
  norm_map' _ := rfl

/-- `AnalyticBesovOneSpace` ($B_1$) is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace AnalyticBesovOneSpace :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      (toWithLpEquivAux.isometry.uniformContinuous.comp_cauchySeq hf)
    refine ⟨toWithLpEquivAux.symm u, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (toWithLpEquivAux.symm.continuous.tendsto u).comp hu

/-- Decomposition `‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + ‖f.secondDerivBergman‖`. -/
theorem norm_eq_add_norm_secondDerivBergman (f : AnalyticBesovOneSpace) :
    ‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + ‖f.secondDerivBergman‖ := by
  change ‖toWithLpLinearMap f‖ = _
  rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1]
  change ‖f 0‖ + (‖deriv f 0‖ + ‖f.secondDerivBergman‖) = _
  rw [add_assoc]

/-- Exact Besov $B_1$ norm formula:
`‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + ∫ z, ‖deriv (deriv f) z‖ ∂Complex.diskAreaMeasure`. -/
theorem norm_eq_add_integral (f : AnalyticBesovOneSpace) :
    ‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + ∫ z, ‖deriv (deriv f) z‖ ∂Complex.diskAreaMeasure := by
  rw [norm_eq_add_norm_secondDerivBergman]
  have h2 : ‖f.secondDerivBergman‖ = ∫ z, ‖deriv (deriv f) z‖ ∂Complex.diskAreaMeasure := by
    have hrpow := f.secondDerivBergman.norm_rpow_eq_integral_diskAreaMeasure
    simp only [Real.rpow_one, Real.rpow_zero, mul_one] at hrpow
    rw [hrpow]
    refine integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    dsimp only
    rw [f.secondDerivBergman_apply_of_mem hz]
  rw [h2]

/-- The monomial $z \mapsto z^n$ in `AnalyticBesovOneSpace`. -/
def monomial (n : ℕ) : AnalyticBesovOneSpace :=
  mkOfDifferentiableOn (fun z ↦ z ^ n) (differentiableOn_pow n) <| by
    have heq : deriv (deriv (fun z : ℂ ↦ z ^ n)) =
        fun z : ℂ ↦ (n : ℂ) * ((n : ℂ) - 1) * z ^ (n - 2) := by
      ext z
      cases n with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp
        | succ m =>
          have hd1 : deriv (fun w : ℂ ↦ w ^ (m + 2)) =
              fun w : ℂ ↦ ((m + 2 : ℂ)) * w ^ (m + 1) := by
            ext w
            have h := (hasDerivAt_pow (m + 2) w).deriv
            rw [h, Nat.add_sub_cancel (m + 1) 1]
            push_cast
            rfl
          have hd2 : deriv (fun w : ℂ ↦ ((m + 2 : ℂ)) * w ^ (m + 1)) z =
              ((m + 2 : ℂ)) * (((m + 1 : ℂ)) * z ^ m) := by
            have h := ((hasDerivAt_pow (m + 1) z).const_mul ((m + 2 : ℂ))).deriv
            rw [h, Nat.add_sub_cancel m 1]
            push_cast
            rfl
          rw [hd1, hd2]
          push_cast
          ring
    rw [heq]
    have hcont : Continuous (fun z : ℂ ↦ (n : ℂ) * ((n : ℂ) - 1) * z ^ (n - 2)) :=
      continuous_const.mul (continuous_pow (n - 2))
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
        hC z (ball_subset_closedBall hz))

/-- Evaluation of `monomial n` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial n z = z ^ n := mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- `AnalyticBesovOneSpace` is nontrivial. -/
instance instNontrivial : Nontrivial AnalyticBesovOneSpace :=
  ⟨⟨monomial 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- Embedding of complex polynomials `P : Polynomial ℂ` into `AnalyticBesovOneSpace`. -/
def ofPolynomial (P : Polynomial ℂ) : AnalyticBesovOneSpace :=
  mkOfDifferentiableOn (fun z ↦ P.eval z) P.differentiableOn <| by
    have heq : deriv (deriv (fun z ↦ P.eval z)) = fun z ↦ P.derivative.derivative.eval z := by
      ext z
      have h1 : deriv (fun w ↦ P.eval w) = fun w ↦ P.derivative.eval w := by
        ext w; exact P.deriv
      rw [h1, P.derivative.deriv]
    rw [heq]
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      P.derivative.derivative.continuous.continuousOn
    exact MemLp.of_bound P.derivative.derivative.continuous.aestronglyMeasurable C
      (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
        hC z (ball_subset_closedBall hz))

/-- Evaluation of `ofPolynomial P` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem ofPolynomial_apply_of_mem (P : Polynomial ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofPolynomial P z = P.eval z := mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- `ofPolynomial` preserves addition. -/
@[simp]
theorem ofPolynomial_add (P Q : Polynomial ℂ) :
    ofPolynomial (P + Q) = ofPolynomial P + ofPolynomial Q := by
  ext z hz; simp [hz]

/-- `ofPolynomial` commutes with scalar multiplication. -/
@[simp]
theorem ofPolynomial_smul (c : ℂ) (P : Polynomial ℂ) :
    ofPolynomial (c • P) = c • ofPolynomial P := by
  ext z hz; simp [hz]

/-- Pointwise evaluation of `(ofPolynomial P).secondDerivBergman` inside `ball 0 1`. -/
theorem secondDerivBergman_ofPolynomial_apply (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (ofPolynomial P).secondDerivBergman z = P.derivative.derivative.eval z := by
  rw [secondDerivBergman_apply_of_mem _ hz, ofPolynomial,
    secondDeriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
  have h1 : deriv (fun w ↦ P.eval w) = fun w ↦ P.derivative.eval w := by ext w; exact P.deriv
  rw [h1, P.derivative.deriv]

/-- Polynomials `Set.range ofPolynomial` are dense in `AnalyticBesovOneSpace`. -/
theorem dense_range_ofPolynomial : Dense (Set.range ofPolynomial) := by
  have hprim : ∀ q ∈ Submodule.span ℂ
      (Set.range (Complex.DiskWeightedBergmanSpace.monomial 1 0)),
      ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧ P.derivative.eval 0 = 0 ∧
        (ofPolynomial P).secondDerivBergman = q := fun q hq ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨n, rfl⟩
      refine ⟨Polynomial.C (((n + 2 : ℂ))⁻¹ * ((n + 1 : ℂ))⁻¹) * Polynomial.X ^ (n + 2),
        by simp, by simp, ?_⟩
      ext z hz
      rw [secondDerivBergman_ofPolynomial_apply _ hz,
        Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz,
        Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hn1 : ((n + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hn2 : ((n + 2 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      push_cast
      field_simp [hn1, hn2]
    · refine ⟨0, by simp, by simp, ?_⟩
      ext z hz
      rw [secondDerivBergman_ofPolynomial_apply _ hz,
        Complex.DiskWeightedBergmanSpace.zero_apply]
      simp
    · rintro _ _ _ _ ⟨P₁, hP₁0, hP₁1, hP₁d⟩ ⟨P₂, hP₂0, hP₂1, hP₂d⟩
      refine ⟨P₁ + P₂, by simp [hP₁0, hP₂0], by simp [hP₁1, hP₂1], ?_⟩
      ext z hz
      rw [secondDerivBergman_ofPolynomial_apply _ hz, Polynomial.derivative_add,
        Polynomial.derivative_add, Polynomial.eval_add,
        Complex.DiskWeightedBergmanSpace.add_apply, ← secondDerivBergman_ofPolynomial_apply P₁ hz,
        ← secondDerivBergman_ofPolynomial_apply P₂ hz, hP₁d, hP₂d]
    · rintro c _ _ ⟨P, hP0, hP1, hPd⟩
      refine ⟨c • P, by simp [hP0], by simp [hP1], ?_⟩
      ext z hz
      rw [secondDerivBergman_ofPolynomial_apply _ hz, Polynomial.derivative_smul,
        Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul,
        Complex.DiskWeightedBergmanSpace.smul_apply,
        ← secondDerivBergman_ofPolynomial_apply P hz, hPd]
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨q, hq_ball, hq_mem⟩ := Metric.dense_iff.mp
    (Complex.DiskWeightedBergmanSpace.dense_span_monomial (p := 1) (α := 0))
    f.secondDerivBergman ε hε
  obtain ⟨P, hP0, hP1, hPd⟩ := hprim q hq_mem
  let Q : Polynomial ℂ := Polynomial.C (f 0) + Polynomial.C (deriv f 0) * Polynomial.X + P
  refine ⟨ofPolynomial Q, ?_, ⟨Q, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hq_ball ⊢
  have hQ0 : (ofPolynomial Q - f) 0 = 0 := by
    simp [Q, hP0, mem_ball_self zero_lt_one]
  have hQ1 : deriv (ofPolynomial Q - f) 0 = 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    rw [show deriv (ofPolynomial Q - f) 0 = deriv (ofPolynomial Q) 0 - deriv f 0 from
      deriv_sub ((ofPolynomial Q).differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0))
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)),
      ofPolynomial, deriv_mkOfDifferentiableOn_of_mem _ _ _ h0, Q.deriv]
    simp [Q, hP1]
  have hQ2 : (ofPolynomial Q - f).secondDerivBergman = q - f.secondDerivBergman := by
    ext z hz
    rw [secondDerivBergman_sub, Complex.DiskWeightedBergmanSpace.sub_apply,
      secondDerivBergman_ofPolynomial_apply Q hz,
      show Q.derivative.derivative = P.derivative.derivative by
        simp [Q, Polynomial.derivative_add, Polynomial.derivative_mul],
      ← secondDerivBergman_ofPolynomial_apply P hz, hPd]
    rfl
  rw [norm_eq_add_norm_secondDerivBergman, hQ0, hQ1, norm_zero, add_zero, zero_add, hQ2]
  exact hq_ball

/-- Continuous linear point-evaluation functional `f ↦ f a` on `AnalyticBesovOneSpace` for
`a ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : AnalyticBesovOneSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : AnalyticBesovOneSpace ↦ f a
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : AnalyticBesovOneSpace →ₗ[ℂ] ℂ)
    ((1 - ‖a‖ ^ 2) ^ (-2 : ℝ))
    (fun f ↦ by
      have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have h1a_ge1 : (1 : ℝ) ≤ (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg h1a.le, one_le_inv₀ (Real.rpow_pos_of_pos h1a 2)]
        exact Real.rpow_le_one h1a.le (by nlinarith [sq_nonneg ‖a‖]) (by norm_num)
      have h2_bound : ∀ w ∈ closedBall (0 : ℂ) ‖a‖,
          ‖f.secondDerivBergman w‖ ≤ (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f.secondDerivBergman‖ :=
        fun w hw ↦ by
          have hw1 : ‖w‖ ≤ ‖a‖ := mem_closedBall_zero_iff.mp hw
          have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw1.trans_lt ha1)
          have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hw1.trans_lt ha1]
          have hev := f.secondDerivBergman.norm_eval_le hw_ball
          simp only [zero_add, Real.one_rpow, one_mul, div_one] at hev
          have hpow : (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) ≤ (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos h1a (by nlinarith [norm_nonneg w]) (by norm_num)
          exact hev.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
      have hd_bound : ∀ w ∈ closedBall (0 : ℂ) ‖a‖,
          ‖deriv f w‖ ≤ (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖) :=
        fun w hw ↦ by
          have hw1 : ‖w‖ ≤ ‖a‖ := mem_closedBall_zero_iff.mp hw
          have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw1.trans_lt ha1)
          have hsub := f.deriv_sub_deriv_zero_eq_integral hw_ball
          have htri : ‖deriv f w‖ ≤ ‖deriv f 0‖ +
              ‖∫ t in (0 : ℝ)..1, w * f.secondDerivBergman ((t : ℂ) * w)‖ := by
            have h1 := norm_add_le (deriv f 0) (deriv f w - deriv f 0)
            rw [add_sub_cancel, hsub] at h1
            exact h1
          have hint_le : ‖∫ t in (0 : ℝ)..1, w * f.secondDerivBergman ((t : ℂ) * w)‖ ≤
              (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f.secondDerivBergman‖ := by
            have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := 1) (C := (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f.secondDerivBergman‖)
              (f := fun t : ℝ ↦ w * f.secondDerivBergman ((t : ℂ) * w)) fun t ht ↦ by
                rw [uIoc_of_le zero_le_one] at ht
                have htw_mem : (t : ℂ) * w ∈ closedBall (0 : ℂ) ‖a‖ := by
                  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1.le]
                  exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw1
                rw [norm_mul]
                calc ‖w‖ * ‖f.secondDerivBergman ((t : ℂ) * w)‖
                    ≤ 1 * ((1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f.secondDerivBergman‖) :=
                      mul_le_mul (hw1.trans ha1.le) (h2_bound _ htw_mem) (norm_nonneg _) zero_le_one
                  _ = (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f.secondDerivBergman‖ := one_mul _
            simpa using hnorm_le
          calc ‖deriv f w‖ ≤ ‖deriv f 0‖ + (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f.secondDerivBergman‖ :=
                htri.trans (add_le_add_right hint_le _)
            _ ≤ (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖deriv f 0‖ +
                  (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f.secondDerivBergman‖ := by
                gcongr
                exact le_mul_of_one_le_left (norm_nonneg _) h1a_ge1
            _ = (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖) := by ring
      have hf_sub := sub_apply_zero_eq_integral_radial_one f.differentiableOn ha
      have htri : ‖f a‖ ≤ ‖f 0‖ + ‖∫ t in (0 : ℝ)..1, a * deriv f ((t : ℂ) * a)‖ := by
        have h1 := norm_add_le (f 0) (f a - f 0)
        rw [add_sub_cancel, hf_sub] at h1
        exact h1
      have hint_le : ‖∫ t in (0 : ℝ)..1, a * deriv f ((t : ℂ) * a)‖ ≤
          (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖) := by
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := 1) (C := (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖))
          (f := fun t : ℝ ↦ a * deriv f ((t : ℂ) * a)) fun t ht ↦ by
            rw [uIoc_of_le zero_le_one] at ht
            have hta_mem : (t : ℂ) * a ∈ closedBall (0 : ℂ) ‖a‖ := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1.le]
              exact mul_le_of_le_one_left (norm_nonneg a) ht.2
            rw [norm_mul]
            calc ‖a‖ * ‖deriv f ((t : ℂ) * a)‖
                ≤ 1 * ((1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖)) :=
                  mul_le_mul ha1.le (hd_bound _ hta_mem) (norm_nonneg _) zero_le_one
              _ = (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖) := one_mul _
        simpa using hnorm_le
      change ‖f a‖ ≤ (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f‖
      rw [norm_eq_add_norm_secondDerivBergman]
      calc ‖f a‖ ≤ ‖f 0‖ + (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖) :=
            htri.trans (add_le_add_right hint_le _)
        _ ≤ (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * ‖f 0‖ +
              (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖deriv f 0‖ + ‖f.secondDerivBergman‖) := by
            gcongr
            exact le_mul_of_one_le_left (norm_nonneg _) h1a_ge1
        _ = (1 - ‖a‖ ^ 2) ^ (-2 : ℝ) * (‖f 0‖ + ‖deriv f 0‖ + ‖f.secondDerivBergman‖) := by ring)

/-- Evaluation formula for `AnalyticBesovOneSpace.evalCLM`. -/
@[simp, grind =]
theorem evalCLM_apply {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (f : AnalyticBesovOneSpace) :
    evalCLM ha f = f a := rfl

/-- Point evaluation at any `a ∈ Metric.ball (0 : ℂ) 1` is continuous on `AnalyticBesovOneSpace`. -/
theorem continuous_eval {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    Continuous (fun f : AnalyticBesovOneSpace ↦ f a) := (evalCLM ha).continuous

end AnalyticBesovOneSpace

end Papers.arxiv_2512_05798

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Jakimiuk, Colin Tang, Tomasz Tkocz,
   "Khinchin inequalities for uniforms on spheres with a deficit", arXiv:2506.22040,
   https://arxiv.org/abs/2506.22040, DOI: https://doi.org/10.1007/s00209-026-04016-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SphericalKhinchin.ShiftedMomentTaylor
public import Papers.arxiv_2506_22040.DeficitDefs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Quantitative Pointwise Spherical-vs-Gaussian Deficit Lower Bounds

This module proves the radial monotonicity and rotational invariance of shifted spherical moments
from the Claim in the proof of Lemma 4, the
quantitative lower bounds on the pointwise spherical-vs-Gaussian moment deficit
$D_p(a, v) = \mathbb{E}\|a Z + v\|^p - \mathbb{E}\|a \xi + v\|^p$ for $p \ge 2$ in dimension
$d \ge 2$ (Lemma 4, covering both $2 \le p \le 4$ via double Jensen inequality and $\chi^2(d)$
moments and $p > 4$ via radial monotonicity), and the Section 2.1 nonnegativity $D_p(a, v) \ge 0$.

## Main declarations

* `Papers.arxiv_2506_22040.shiftedSphereMoment_monotoneOn`: radial monotonicity of
  $t \mapsto \mathbb{E}\|v + \sqrt{t}\,\xi\|^q$ on $(0, \infty)$ for $q > 0$ and $d \ge 2$.
* `Papers.arxiv_2506_22040.norm_rpow_le_shiftedSphereMoment_of_pos`: radial lower bound
  $\|v\|^q \le \mathbb{E}\|v + \sqrt{t}\,\xi\|^q$ for $q > 0$, $t > 0$, and $d \ge 2$.
* `Papers.arxiv_2506_22040.shiftedSphereMoment_eq_two_sphere_norm`,
  `Papers.arxiv_2506_22040.hasLaw_shiftedSphereMoment_eq_two_sphere_norm`: rotational invariance
  $\mathbb{E}\|v + \sqrt{t}\,\xi\|^q = \mathbb{E}\|\|v\|\xi' + \sqrt{t}\,\xi\|^q$ for independent
  uniform spherical vectors $\xi, \xi'$.
* `Papers.arxiv_2506_22040.shiftedSphereMoment_mono_norm_and_time`: bimonotonicity of
  $\mathbb{E}\|v + \sqrt{t}\,\xi\|^q$ in both $\|v\|$ and $t \ge 0$ for $q > 0$ and $d \ge 2$.
* `Papers.arxiv_2506_22040.sphericalGaussianDeficit_ge_of_le_four`: quantitative pointwise
  deficit lower bound $D_p(a, v) \ge \kappa_{p,d} a^4 (\|v\|^2 + 2 a^2)^{(p - 4) / 2}$ for
  $2 \le p \le 4$ and $d \ge 2$.
* `Papers.arxiv_2506_22040.sphericalGaussianDeficit_ge_of_four_lt`: quantitative pointwise
  deficit lower bound $D_p(a, v) \ge \kappa_{p,d} a^4 \|v\|^{p - 4}$ for $p > 4$ and
  $d \ge 2$.
* `Papers.arxiv_2506_22040.sphericalGaussianDeficit_ge`: combined quantitative pointwise
  deficit lower bound for all $p \ge 2$ and $d \ge 2$.
* `Papers.arxiv_2506_22040.sphericalGaussianDeficit_nonneg`: nonnegativity $D_p(a, v) \ge 0$
  for all $p \ge 2$ and $d \ge 2$.

## Source correspondence

Corresponds to `khinchin-spheres-stab.tex` (`arXiv:2506.22040`):
* Section 2.1 (nonnegativity of $D_p(a, v)$) —
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_nonneg`.
* Claim inside `\label{lm:Dp}` —
  `Papers.arxiv_2506_22040.shiftedSphereMoment_monotoneOn`,
  `Papers.arxiv_2506_22040.norm_rpow_le_shiftedSphereMoment_of_pos`,
  `Papers.arxiv_2506_22040.shiftedSphereMoment_eq_two_sphere_norm`,
  `Papers.arxiv_2506_22040.hasLaw_shiftedSphereMoment_eq_two_sphere_norm`,
  `Papers.arxiv_2506_22040.shiftedSphereMoment_mono_norm_and_time`.
* `\label{lm:Dp}` — `Papers.arxiv_2506_22040.sphericalGaussianDeficit_ge_of_le_four`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_ge_of_four_lt`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_22040

/-! ### 3. Quantitative Pointwise Deficit Lower Bounds -/

section PointwiseLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Elementary subadditivity bound `(a + b) ^ q ≤ (2 * a) ^ q + (2 * b) ^ q` for `a, b, q ≥ 0`. -/
private lemma rpow_add_le_rpow_two_mul_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 * a) ^ q + (2 * b) ^ q := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ q
      ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hmax hq
    _ = (max (2 * a) (2 * b)) ^ q := by
        congr 1
        rw [mul_max_of_nonneg _ _ zero_le_two]
    _ ≤ (2 * a) ^ q + (2 * b) ^ q := by
        rcases le_total (2 * a) (2 * b) with h | h
        · rw [max_eq_right h]
          linarith [Real.rpow_nonneg (mul_nonneg zero_le_two ha) q]
        · rw [max_eq_left h]
          linarith [Real.rpow_nonneg (mul_nonneg zero_le_two hb) q]

/-- Integer radial powers `‖z‖ ^ n` are integrable under `isotropicSphereGaussian E`. -/
private lemma integrable_pow_norm_gaussian [Nontrivial E] (n : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ n) (isotropicSphereGaussian E) := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) (n : ℝ)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Regularized deficit at $a = 1$:
$D_{p,\delta}(1, v) = \int_E (\|z + v\|^2 + \delta)^{p/2}\,\mathrm{d}\gamma_{S(E)}(z) -
g_{v,p,\delta}(1)$. -/
private def regDeficit (p δ : ℝ) (v : E) : ℝ :=
  (∫ z : E, (‖z + v‖ ^ 2 + δ) ^ (p / 2) ∂isotropicSphereGaussian E) -
    shiftedSphereRegMoment v p δ 1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound on `(‖z + v‖ ^ 2 + δ) ^ (p / 2)` for `p ≥ 0` and `0 ≤ δ ≤ M`. -/
private lemma regShift_le_bound {p δ M : ℝ} (hp : 0 ≤ p) (hδ0 : 0 ≤ δ) (hδM : δ ≤ M) (v z : E) :
    (‖z + v‖ ^ 2 + δ) ^ (p / 2) ≤
      4 ^ (p / 2) * ‖z‖ ^ p + (2 * (2 * ‖v‖ ^ 2 + M)) ^ (p / 2) := by
  have hhp : 0 ≤ p / 2 := by positivity
  have htri : ‖z + v‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 : ‖z + v‖ ≤ ‖z‖ + ‖v‖ := norm_add_le z v
    have h2 : ‖z + v‖ ^ 2 ≤ (‖z‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖z‖ - ‖v‖)]
  have hstep : ‖z + v‖ ^ 2 + δ ≤ 2 * ‖z‖ ^ 2 + (2 * ‖v‖ ^ 2 + M) := by linarith
  have hM : 0 ≤ M := hδ0.trans hδM
  calc (‖z + v‖ ^ 2 + δ) ^ (p / 2)
      ≤ (2 * ‖z‖ ^ 2 + (2 * ‖v‖ ^ 2 + M)) ^ (p / 2) :=
        Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hδ0) hstep hhp
    _ ≤ (2 * (2 * ‖z‖ ^ 2)) ^ (p / 2) + (2 * (2 * ‖v‖ ^ 2 + M)) ^ (p / 2) :=
        rpow_add_le_rpow_two_mul_add (by positivity) (by positivity) hhp
    _ = 4 ^ (p / 2) * ‖z‖ ^ p + (2 * (2 * ‖v‖ ^ 2 + M)) ^ (p / 2) := by
        congr 1
        rw [show 2 * (2 * ‖z‖ ^ 2) = 4 * ‖z‖ ^ 2 by ring,
          Real.mul_rpow (by norm_num) (sq_nonneg ‖z‖), ← Real.rpow_natCast ‖z‖ 2,
          ← Real.rpow_mul (norm_nonneg z), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]

/-- Integrability of `z ↦ (‖z + v‖ ^ 2 + δ) ^ (p / 2)` under `isotropicSphereGaussian E`. -/
private lemma integrable_regShift_gaussian [Nontrivial E] {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    (v : E) :
    Integrable (fun z : E ↦ (‖z + v‖ ^ 2 + δ) ^ (p / 2)) (isotropicSphereGaussian E) := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have hint_p : Integrable (fun z : E ↦ ‖z‖ ^ p) (isotropicSphereGaussian E) :=
    (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) p).mpr (by linarith)
  have hdom : Integrable (fun z : E ↦ 4 ^ (p / 2) * ‖z‖ ^ p + (2 * (2 * ‖v‖ ^ 2 + δ)) ^ (p / 2))
      (isotropicSphereGaussian E) :=
    (hint_p.const_mul _).add (integrable_const _)
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun z ↦ ?_)
  · exact (Continuous.rpow_const (f := fun z : E ↦ ‖z + v‖ ^ 2 + δ) (by fun_prop)
      fun z ↦ Or.inl (by linarith [hδ, sq_nonneg ‖z + v‖])).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.le) _)]
    exact regShift_le_bound hp hδ.le le_rfl v z

/-- Convergence of `regDeficit p δ v` to `sphericalGaussianDeficit p 1 v` as `δ → 0⁺`. -/
private lemma tendsto_regDeficit_nhdsGT_zero [Nontrivial E] {p : ℝ} (hp : 0 ≤ p) (v : E) :
    Tendsto (fun δ ↦ regDeficit p δ v) (𝓝[>] 0) (𝓝 (sphericalGaussianDeficit p 1 v)) := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have hhp : 0 ≤ p / 2 := by positivity
  have hint_p : Integrable (fun z : E ↦ ‖z‖ ^ p) (isotropicSphereGaussian E) :=
    (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) p).mpr (by linarith)
  have hdom : Integrable (fun z : E ↦ 4 ^ (p / 2) * ‖z‖ ^ p + (2 * (2 * ‖v‖ ^ 2 + 1)) ^ (p / 2))
      (isotropicSphereGaussian E) :=
    (hint_p.const_mul _).add (integrable_const _)
  have hgauss : Tendsto
      (fun δ ↦ ∫ z : E, (‖z + v‖ ^ 2 + δ) ^ (p / 2) ∂isotropicSphereGaussian E) (𝓝[>] 0)
      (𝓝 (∫ z : E, ‖(1 : ℝ) • z + v‖ ^ p ∂isotropicSphereGaussian E)) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (μ := isotropicSphereGaussian E)
      (bound := fun z : E ↦ 4 ^ (p / 2) * ‖z‖ ^ p + (2 * (2 * ‖v‖ ^ 2 + 1)) ^ (p / 2))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        (Continuous.rpow_const (f := fun z : E ↦ ‖z + v‖ ^ 2 + δ) (by fun_prop)
          fun z ↦ Or.inl (by linarith [hδ.1, sq_nonneg ‖z + v‖])).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _)]
          exact regShift_le_bound hp hδ.1.le hδ.2.le v z)
      hdom
        (ae_of_all _ fun z ↦ by
          exact (ContinuousAt.rpow_const (f := fun δ : ℝ ↦ ‖z + v‖ ^ 2 + δ) (by fun_prop)
            (Or.inr hhp)).tendsto.mono_left nhdsWithin_le_nhds)
    have h0_eq : (fun z : E ↦ (‖z + v‖ ^ 2 + 0) ^ (p / 2)) = fun z ↦ ‖(1 : ℝ) • z + v‖ ^ p := by
      ext z
      rw [add_zero, one_smul, ← Real.rpow_natCast ‖z + v‖ 2,
        ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
    rwa [h0_eq] at hlim
  have hsph : Tendsto (fun δ ↦ shiftedSphereRegMoment v p δ 1) (𝓝[>] 0)
      (𝓝 (∫ u : sphere (0 : E) 1, ‖(1 : ℝ) • (u : E) + v‖ ^ p ∂uniformSphereMeasure E)) := by
    have heq : shiftedSphereMoment v p 1 =
        ∫ u : sphere (0 : E) 1, ‖(1 : ℝ) • (u : E) + v‖ ^ p ∂uniformSphereMeasure E := by
      rw [shiftedSphereMoment_def]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp [add_comm]
    simpa only [heq] using tendsto_shiftedSphereRegMoment_nhdsGT_zero v hp 1
  simpa only [regDeficit, sphericalGaussianDeficit_def] using hgauss.sub hsph

/-- Continuity of the iterated ball integral `u ↦ ∫ r ∈ (0, 1), r^(d+1) ∫_B f(v + r√u x)` for
continuous `f : E → ℝ`. -/
private lemma continuous_biharmonicBallIntegral {f : E → ℝ} (hf : Continuous f)
    (v : E) :
    Continuous fun u : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
      ∫ x, f (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  let G : ℝ × ℝ → ℝ := fun q ↦
    ∫ x, f (v + (q.1 * Real.sqrt q.2) • x) ∂uniformBallMeasure (0 : E) 1
  have hG_cont : Continuous G := by
    have hjoint : Continuous (fun (q : ℝ × ℝ) (x : E) ↦
        f (v + (q.1 * Real.sqrt q.2) • x)).uncurry :=
      hf.comp (continuous_const.add
        (((continuous_fst.comp continuous_fst).mul
          (Real.continuous_sqrt.comp (continuous_snd.comp continuous_fst))).smul continuous_snd))
    have hG_eq : G = fun q : ℝ × ℝ ↦
        ∫ x in closedBall (0 : E) 1, f (v + (q.1 * Real.sqrt q.2) • x)
          ∂uniformBallMeasure (0 : E) 1 := by
      ext q
      dsimp [G]
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_closedBall_uniformBallMeasure (0 : E) 1)]
    rw [hG_eq]
    exact continuous_parametric_integral_of_continuous hjoint (isCompact_closedBall (0 : E) 1)
  have houter_joint : Continuous (fun (u : ℝ) (r : ℝ) ↦
      r ^ (finrank ℝ E + 1) * G (r, u)).uncurry :=
    (continuous_snd.pow (finrank ℝ E + 1)).mul
      (hG_cont.comp (continuous_snd.prodMk continuous_fst))
  have houter_eq : (fun u : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) * G (r, u)) =
      fun u : ℝ ↦ ∫ r in Icc (0 : ℝ) 1, r ^ (finrank ℝ E + 1) * G (r, u) := by
    ext u
    exact setIntegral_congr_set Ioo_ae_eq_Icc
  change Continuous fun u : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) * G (r, u)
  rw [houter_eq]
  exact continuous_parametric_integral_of_continuous houter_joint isCompact_Icc

/-- Integrability of the Taylor integrand `τ ↦ (1 - τ) * g''(1 + τ (‖z‖² - 1))` on `(0, 1)`. -/
private lemma integrableOn_taylor_integrand_shiftedSphereRegMoment [Nontrivial E] (v : E) (p : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (z : E) :
    IntegrableOn (fun τ : ℝ ↦
        (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (1 + τ * (‖z‖ ^ 2 - 1)))
      (Ioo (0 : ℝ) 1) := by
  have hΨ4 : ContDiff ℝ 4 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hΔ2_cont : Continuous (Δ (Δ (regRadialPow p δ : E → ℝ))) :=
    (hΨ4.laplacian (m := 2) (by norm_num)).continuous_laplacian
  let g₂ : ℝ → ℝ := fun u ↦ (1 / (4 * (finrank ℝ E : ℝ))) *
    ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
      ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
        ∂uniformBallMeasure (0 : E) 1
  have hg₂_cont : Continuous g₂ :=
    continuous_const.mul (continuous_biharmonicBallIntegral hΔ2_cont v)
  have hint_g₂ : IntegrableOn (fun τ : ℝ ↦ (1 - τ) * g₂ (1 + τ * (‖z‖ ^ 2 - 1)))
      (Ioo (0 : ℝ) 1) := by
    have hc : Continuous fun τ : ℝ ↦ (1 - τ) * g₂ (1 + τ * (‖z‖ ^ 2 - 1)) :=
      (continuous_const.sub continuous_id).mul
        (hg₂_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hint_g₂.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
  have hu : 0 < 1 + τ * (‖z‖ ^ 2 - 1) := by
    have hdecomp : 1 + τ * (‖z‖ ^ 2 - 1) = (1 - τ) + τ * ‖z‖ ^ 2 := by ring
    rw [hdecomp]
    nlinarith [hτ.1, hτ.2, sq_nonneg ‖z‖]
  have hg_eq : shiftedSphereRegMoment v p δ = fun w ↦
      ∫ u : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt w • (u : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v p δ)
  dsimp only [g₂]
  rw [hg_eq, iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hu]

/-- Exact integral Taylor representation of `regDeficit p δ v`, together with integrability of its
outer integrand under `isotropicSphereGaussian E`. -/
private lemma regDeficit_eq_taylor_integral [Nontrivial E] {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    (v : E) :
    regDeficit p δ v =
        ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 *
          (∫ τ in Ioo (0 : ℝ) 1,
            (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (1 + τ * (‖z‖ ^ 2 - 1)))
          ∂isotropicSphereGaussian E ∧
      Integrable (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 *
        ∫ τ in Ioo (0 : ℝ) 1,
          (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (1 + τ * (‖z‖ ^ 2 - 1)))
        (isotropicSphereGaussian E) := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  set s := ((finrank ℝ E : ℝ)⁻¹).sqrt
  have hchi_prob : IsProbabilityMeasure (chiMeasure (finrank ℝ E) s) :=
    isProbabilityMeasure_chiMeasure hd_pos.le (Real.sqrt_pos.mpr (inv_pos.mpr hd_pos))
  have hsmul_meas : Measurable (fun q : ℝ × sphere (0 : E) 1 ↦ q.1 • (q.2 : E)) :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
  have hF_int_gauss : Integrable (fun z : E ↦ (‖z + v‖ ^ 2 + δ) ^ (p / 2))
      (isotropicSphereGaussian E) := integrable_regShift_gaussian hp hδ v
  have hF_int_prod : Integrable
      (fun q : ℝ × sphere (0 : E) 1 ↦ (‖q.1 • (q.2 : E) + v‖ ^ 2 + δ) ^ (p / 2))
      ((chiMeasure (finrank ℝ E) s).prod (uniformSphereMeasure E)) := by
    have hmap := map_smul_prod_chiMeasure_uniformSphereMeasure (E := E)
    have h1 : Integrable (fun z : E ↦ (‖z + v‖ ^ 2 + δ) ^ (p / 2))
        (((chiMeasure (finrank ℝ E) s).prod (uniformSphereMeasure E)).map
          (fun q : ℝ × sphere (0 : E) 1 ↦ q.1 • (q.2 : E))) := by
      rwa [hmap]
    exact (integrable_map_measure h1.aestronglyMeasurable hsmul_meas.aemeasurable).mp h1
  have hinner_ae : (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1,
        (‖r • (u : E) + v‖ ^ 2 + δ) ^ (p / 2) ∂uniformSphereMeasure E)
        =ᵐ[chiMeasure (finrank ℝ E) s]
      fun r : ℝ ↦ shiftedSphereRegMoment v p δ (r ^ 2) := by
    filter_upwards [ae_pos_chiMeasure (s := s) hd_pos] with r hr
    rw [shiftedSphereRegMoment_def, Real.sqrt_sq hr.le]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [add_comm (r • (u : E)) v]
  have hg_chi_int : Integrable (fun r : ℝ ↦ shiftedSphereRegMoment v p δ (r ^ 2))
      (chiMeasure (finrank ℝ E) s) :=
    hF_int_prod.integral_prod_left.congr hinner_ae
  have hg_gauss_int : Integrable (fun z : E ↦ shiftedSphereRegMoment v p δ (‖z‖ ^ 2))
      (isotropicSphereGaussian E) := by
    have h1 : Integrable (fun r : ℝ ↦ shiftedSphereRegMoment v p δ (r ^ 2))
        ((isotropicSphereGaussian E).map (fun z : E ↦ ‖z‖)) := by
      rwa [map_norm_isotropicSphereGaussian]
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_norm.aemeasurable).mp h1
  have hpolar : ∫ z : E, (‖z + v‖ ^ 2 + δ) ^ (p / 2) ∂isotropicSphereGaussian E =
      ∫ z : E, shiftedSphereRegMoment v p δ (‖z‖ ^ 2) ∂isotropicSphereGaussian E := by
    calc ∫ z : E, (‖z + v‖ ^ 2 + δ) ^ (p / 2) ∂isotropicSphereGaussian E
        = ∫ q : ℝ × sphere (0 : E) 1, (‖q.1 • (q.2 : E) + v‖ ^ 2 + δ) ^ (p / 2)
            ∂(chiMeasure (finrank ℝ E) s).prod (uniformSphereMeasure E) := by
          conv_lhs => rw [← map_smul_prod_chiMeasure_uniformSphereMeasure (E := E)]
          exact integral_map hsmul_meas.aemeasurable (by
            rw [map_smul_prod_chiMeasure_uniformSphereMeasure]
            exact hF_int_gauss.aestronglyMeasurable)
      _ = ∫ r : ℝ, (∫ u : sphere (0 : E) 1, (‖r • (u : E) + v‖ ^ 2 + δ) ^ (p / 2)
            ∂uniformSphereMeasure E) ∂chiMeasure (finrank ℝ E) s := integral_prod _ hF_int_prod
      _ = ∫ r : ℝ, shiftedSphereRegMoment v p δ (r ^ 2) ∂chiMeasure (finrank ℝ E) s :=
          integral_congr_ae hinner_ae
      _ = ∫ z : E, shiftedSphereRegMoment v p δ (‖z‖ ^ 2) ∂isotropicSphereGaussian E := by
          rw [← map_norm_isotropicSphereGaussian (E := E)]
          exact integral_map measurable_norm.aemeasurable
            (f := fun r : ℝ ↦ shiftedSphereRegMoment v p δ (r ^ 2))
            ((continuous_shiftedSphereRegMoment v p hδ).comp
              (continuous_pow 2)).aestronglyMeasurable
  have hlin_int : Integrable
      (fun z : E ↦ (‖z‖ ^ 2 - 1) * deriv (shiftedSphereRegMoment v p δ) 1)
      (isotropicSphereGaussian E) :=
    ((integrable_pow_norm_gaussian 2).sub (integrable_const 1)).mul_const _
  have hlin_zero : ∫ z : E, (‖z‖ ^ 2 - 1) * deriv (shiftedSphereRegMoment v p δ) 1
      ∂isotropicSphereGaussian E = 0 := by
    rw [integral_mul_const, integral_sub (integrable_pow_norm_gaussian 2) (integrable_const 1),
      integral_norm_sq_isotropicSphereGaussian, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self, zero_mul]
  have htaylor_pt : (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 *
        ∫ τ in Ioo (0 : ℝ) 1,
          (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (1 + τ * (‖z‖ ^ 2 - 1))) =
      fun z : E ↦ shiftedSphereRegMoment v p δ (‖z‖ ^ 2) - shiftedSphereRegMoment v p δ 1 -
        (‖z‖ ^ 2 - 1) * deriv (shiftedSphereRegMoment v p δ) 1 := by
    funext z
    exact (shiftedSphereRegMoment_taylor_remainder v p hδ one_pos (sq_nonneg ‖z‖)).symm
  have hrem_int : Integrable (fun z : E ↦
      shiftedSphereRegMoment v p δ (‖z‖ ^ 2) - shiftedSphereRegMoment v p δ 1 -
        (‖z‖ ^ 2 - 1) * deriv (shiftedSphereRegMoment v p δ) 1)
      (isotropicSphereGaussian E) :=
    (hg_gauss_int.sub (integrable_const _)).sub hlin_int
  refine ⟨?_, by rwa [htaylor_pt]⟩
  rw [htaylor_pt,
    integral_sub (f := fun z : E ↦
      shiftedSphereRegMoment v p δ (‖z‖ ^ 2) - shiftedSphereRegMoment v p δ 1)
      (hg_gauss_int.sub (integrable_const _)) hlin_int,
    hlin_zero, sub_zero,
    integral_sub (f := fun z : E ↦ shiftedSphereRegMoment v p δ (‖z‖ ^ 2))
      hg_gauss_int (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, regDeficit, hpolar]

/-- Integral of `1 - τ` over `(0, 1)` equals `1 / 2`. -/
private lemma integral_one_sub_Ioo : ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) = 1 / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Convexity of `y ↦ y ^ q` on `[δ, ∞)` for `q ≤ 0` and `δ > 0`. -/
private lemma convexOn_rpow_Ici_of_nonpos {q δ : ℝ} (hq : q ≤ 0) (hδ : 0 < δ) :
    ConvexOn ℝ (Ici δ) (fun y : ℝ ↦ y ^ q) := by
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ y ^ q) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne')
      (f' := fun y ↦ q * y ^ (q - 1))
      (f'' := fun y ↦ q * (q - 1) * y ^ (q - 2))
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact (((hasDerivAt_id y).rpow_const (p := q) (Or.inl hy.ne')).congr_deriv
          (by simp)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        have hd1 : HasDerivAt (fun w : ℝ ↦ q * w ^ (q - 1))
            (q * (q - 1) * y ^ (q - 2)) y :=
          (((hasDerivAt_id y).rpow_const (p := q - 1) (Or.inl hy.ne')).const_mul q).congr_deriv (by
            have hsub : q - 1 - 1 = q - 2 := by ring
            simp only [id, one_mul, hsub]
            ring)
        exact hd1.hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hq (by linarith))
          (Real.rpow_nonneg hy.le _))
  exact hconv.subset (Ici_subset_Ioi.mpr hδ) (convex_Ici δ)

/-- Sub-quartic (`2 ≤ p ≤ 4`) pointwise deficit lower bound at $a = 1$. -/
private lemma sphericalGaussianDeficit_one_ge_of_le_four (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (v : E) :
    sphericalKappaConst p (finrank ℝ E) * (‖v‖ ^ 2 + 2) ^ ((p - 4) / 2) ≤
      sphericalGaussianDeficit p 1 v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  set q := (p - 4) / 2
  have hq : q ≤ 0 := by dsimp [q]; linarith
  have hstep_delta : ∀ δ : ℝ, 0 < δ →
      sphericalKappaConst p d * (‖v‖ ^ 2 + δ + 2) ^ q ≤ regDeficit p δ v := by
    intro δ hδ
    obtain ⟨hrep, hrem_int⟩ := regDeficit_eq_taylor_integral (by linarith : 0 ≤ p) hδ v
    set c_d : ℝ := (d : ℝ) / ((d : ℝ) + 4)
    let arg : E → ℝ := fun z ↦ ‖v‖ ^ 2 + δ + c_d * (1 + ‖z‖ ^ 2)
    have harg_ge_δ : ∀ z : E, δ ≤ arg z := fun z ↦ by
      dsimp [arg, c_d]
      have : 0 ≤ ((d : ℝ) / ((d : ℝ) + 4)) * (1 + ‖z‖ ^ 2) := by positivity
      linarith [sq_nonneg ‖v‖]
    have hpt_z : ∀ z : E,
        (1 / 2) * sphericalBetaConst p d * ((‖z‖ ^ 2 - 1) ^ 2 * (arg z) ^ q) ≤
          (‖z‖ ^ 2 - 1) ^ 2 * ∫ τ in Ioo (0 : ℝ) 1,
            (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (1 + τ * (‖z‖ ^ 2 - 1)) := by
      intro z
      have hinner : (1 / 2) * (sphericalBetaConst p d * (arg z) ^ q) ≤
          ∫ τ in Ioo (0 : ℝ) 1,
            (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (1 + τ * (‖z‖ ^ 2 - 1)) := by
        have hlhs : (1 / 2) * (sphericalBetaConst p d * (arg z) ^ q) =
            ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * (sphericalBetaConst p d * (arg z) ^ q) := by
          rw [integral_mul_const, integral_one_sub_Ioo]
        rw [hlhs]
        refine setIntegral_mono_on
          (((continuous_const.sub continuous_id).mul continuous_const).continuousOn.integrableOn_Icc
            |>.mono_set Ioo_subset_Icc_self)
          (integrableOn_taylor_integrand_shiftedSphereRegMoment v p hδ z)
          measurableSet_Ioo fun τ hτ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [hτ.2])
        have hu_pos : 0 < 1 + τ * (‖z‖ ^ 2 - 1) := by
          have : 1 + τ * (‖z‖ ^ 2 - 1) = (1 - τ) + τ * ‖z‖ ^ 2 := by ring
          rw [this]; nlinarith [hτ.1, hτ.2, sq_nonneg ‖z‖]
        have hu_le : 1 + τ * (‖z‖ ^ 2 - 1) ≤ 1 + ‖z‖ ^ 2 := by
          nlinarith [hτ.1, hτ.2, sq_nonneg ‖z‖]
        have harg_le : ‖v‖ ^ 2 + δ + c_d * (1 + τ * (‖z‖ ^ 2 - 1)) ≤ arg z := by
          dsimp [arg, c_d]
          gcongr
        have hrpow_le : (arg z) ^ q ≤ (‖v‖ ^ 2 + δ + c_d * (1 + τ * (‖z‖ ^ 2 - 1))) ^ q :=
          Real.rpow_le_rpow_of_nonpos (by positivity) harg_le hq
        have hderiv_ge := le_iteratedDeriv_two_shiftedSphereRegMoment_of_le_four hd v hp2 hp4 hδ
          hu_pos
        calc sphericalBetaConst p d * (arg z) ^ q
            ≤ sphericalBetaConst p d *
                (‖v‖ ^ 2 + δ + c_d * (1 + τ * (‖z‖ ^ 2 - 1))) ^ q :=
              mul_le_mul_of_nonneg_left hrpow_le (sphericalBetaConst_nonneg hd hp2)
          _ ≤ iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (1 + τ * (‖z‖ ^ 2 - 1)) := by
              simpa only [sphericalBetaConst_def, c_d, q] using hderiv_ge
      calc (1 / 2) * sphericalBetaConst p d * ((‖z‖ ^ 2 - 1) ^ 2 * (arg z) ^ q)
          = (‖z‖ ^ 2 - 1) ^ 2 * ((1 / 2) * (sphericalBetaConst p d * (arg z) ^ q)) := by ring
        _ ≤ (‖z‖ ^ 2 - 1) ^ 2 * ∫ τ in Ioo (0 : ℝ) 1,
              (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ)
                (1 + τ * (‖z‖ ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
    have hsq_int : Integrable (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2) (isotropicSphereGaussian E) := by
      have hpoly : (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2) = fun z ↦ (‖z‖ ^ 4 - 2 * ‖z‖ ^ 2) + 1 := by
        ext z; ring
      rw [hpoly]
      exact ((integrable_pow_norm_gaussian 4).sub
        ((integrable_pow_norm_gaussian 2).const_mul 2)).add (integrable_const 1)
    have harg_pow_cont : Continuous (fun z : E ↦ (arg z) ^ q) :=
      ((continuous_const.add
        (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))).rpow_const
          fun z ↦ Or.inl (hδ.trans_le (harg_ge_δ z)).ne')
    have hlhs_int : Integrable (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 * (arg z) ^ q)
        (isotropicSphereGaussian E) := by
      refine Integrable.mono' (hsq_int.const_mul (δ ^ q))
        (((((continuous_norm.pow 2).sub continuous_const).pow 2).mul harg_pow_cont)
          |>.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (hδ.le.trans (harg_ge_δ z)) _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hδ (harg_ge_δ z) hq) (sq_nonneg _)
    have hstep1 : (1 / 2) * sphericalBetaConst p d *
          ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 * (arg z) ^ q ∂isotropicSphereGaussian E ≤
        regDeficit p δ v := by
      rw [hrep, ← integral_const_mul]
      exact integral_mono (hlhs_int.const_mul _) hrem_int hpt_z
    let dens : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((‖z‖ ^ 2 - 1) ^ 2)
    have hdens_meas : Measurable dens := by fun_prop
    set ν : Measure E :=
      (ENNReal.ofReal ((d : ℝ) / 2) • isotropicSphereGaussian E).withDensity dens
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_smul_measure,
        smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _),
        integral_sq_norm_sq_sub_one_isotropicSphereGaussian (E := E),
        ← ENNReal.ofReal_mul (by positivity)]
      have hmul : ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 := by field_simp
      rw [hmul, ENNReal.ofReal_one]
    have hν_int_eq : ∀ f : E → ℝ,
        ∫ z, f z ∂ν = ((d : ℝ) / 2) * ∫ z, (‖z‖ ^ 2 - 1) ^ 2 * f z ∂isotropicSphereGaussian E := by
      intro f
      rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [dens]
      rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    have hnorm2_sq_int : Integrable (fun z : E ↦ ‖z‖ ^ 2 * (‖z‖ ^ 2 - 1) ^ 2)
        (isotropicSphereGaussian E) := by
      have hpoly : (fun z : E ↦ ‖z‖ ^ 2 * (‖z‖ ^ 2 - 1) ^ 2) =
          fun z ↦ (‖z‖ ^ 6 - 2 * ‖z‖ ^ 4) + ‖z‖ ^ 2 := by ext z; ring
      rw [hpoly]
      exact ((integrable_pow_norm_gaussian 6).sub
        ((integrable_pow_norm_gaussian 4).const_mul 2)).add (integrable_pow_norm_gaussian 2)
    have harg_int_ν : Integrable arg ν := by
      rw [integrable_withDensity_iff hdens_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hsmul_int : Integrable (fun z : E ↦ arg z * (‖z‖ ^ 2 - 1) ^ 2)
          (isotropicSphereGaussian E) := by
        have hdecomp : (fun z : E ↦ arg z * (‖z‖ ^ 2 - 1) ^ 2) =
            fun z ↦ (‖v‖ ^ 2 + δ + c_d) * (‖z‖ ^ 2 - 1) ^ 2 +
              c_d * (‖z‖ ^ 2 * (‖z‖ ^ 2 - 1) ^ 2) := by
          ext z; dsimp [arg]; ring
        rw [hdecomp]
        exact (hsq_int.const_mul _).add (hnorm2_sq_int.const_mul _)
      have hcongr : (fun z : E ↦ arg z * (dens z).toReal) =
          fun z ↦ arg z * (‖z‖ ^ 2 - 1) ^ 2 := by
        ext z; dsimp [dens]; rw [ENNReal.toReal_ofReal (sq_nonneg _)]
      rw [hcongr]
      exact hsmul_int.smul_measure ENNReal.ofReal_ne_top
    have hGarg_int_ν : Integrable (fun z : E ↦ (arg z) ^ q) ν := by
      refine Integrable.of_bound harg_pow_cont.aestronglyMeasurable (δ ^ q)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hδ.le.trans (harg_ge_δ z)) _)]
      exact Real.rpow_le_rpow_of_nonpos hδ (harg_ge_δ z) hq
    have hjensen := (convexOn_rpow_Ici_of_nonpos hq hδ).map_integral_le
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (hδ.trans_le (mem_Ici.mp hy)).ne')
      isClosed_Ici (ae_of_all _ harg_ge_δ) harg_int_ν hGarg_int_ν
    have harg_mean : ∫ z, arg z ∂ν = ‖v‖ ^ 2 + δ + c_d + 1 := by
      rw [hν_int_eq]
      have hdecomp : (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 * arg z) =
          fun z ↦ (‖v‖ ^ 2 + δ + c_d) * (‖z‖ ^ 2 - 1) ^ 2 +
            c_d * (‖z‖ ^ 2 * (‖z‖ ^ 2 - 1) ^ 2) := by
        ext z; dsimp [arg]; ring
      rw [hdecomp, integral_add (hsq_int.const_mul _) (hnorm2_sq_int.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_sq_norm_sq_sub_one_isotropicSphereGaussian (E := E),
        integral_norm_sq_mul_sq_norm_sq_sub_one_isotropicSphereGaussian (E := E)]
      dsimp [c_d]
      rw [show (finrank ℝ E : ℝ) = (d : ℝ) from rfl]
      field_simp
    have hmean_pos : 0 < ∫ z, arg z ∂ν := by
      rw [harg_mean]; dsimp [c_d]; positivity
    have hmean_le : ∫ z, arg z ∂ν ≤ ‖v‖ ^ 2 + δ + 2 := by
      rw [harg_mean]
      have hcd1 : c_d ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hstep2 : (‖v‖ ^ 2 + δ + 2) ^ q ≤ ∫ z, (arg z) ^ q ∂ν :=
      (Real.rpow_le_rpow_of_nonpos hmean_pos hmean_le hq).trans hjensen
    have hrewrite : sphericalKappaConst p d * ∫ z, (arg z) ^ q ∂ν =
        (1 / 2) * sphericalBetaConst p d *
          ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 * (arg z) ^ q ∂isotropicSphereGaussian E := by
      rw [hν_int_eq, sphericalKappaConst_eq_div]
      field_simp
    calc sphericalKappaConst p d * (‖v‖ ^ 2 + δ + 2) ^ q
        ≤ sphericalKappaConst p d * ∫ z, (arg z) ^ q ∂ν :=
          mul_le_mul_of_nonneg_left hstep2 (sphericalKappaConst_nonneg hd hp2)
      _ = (1 / 2) * sphericalBetaConst p d *
            ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 * (arg z) ^ q ∂isotropicSphereGaussian E := hrewrite
      _ ≤ regDeficit p δ v := hstep1
  have hlhs_lim : Tendsto (fun δ : ℝ ↦ sphericalKappaConst p d * (‖v‖ ^ 2 + δ + 2) ^ q)
      (𝓝[>] 0) (𝓝 (sphericalKappaConst p d * (‖v‖ ^ 2 + 2) ^ q)) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ sphericalKappaConst p d * (‖v‖ ^ 2 + δ + 2) ^ q) 0 :=
      continuousAt_const.mul
        (ContinuousAt.rpow_const (f := fun δ : ℝ ↦ ‖v‖ ^ 2 + δ + 2) (by fun_prop)
          (Or.inl (by linarith [sq_nonneg ‖v‖])))
    simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs_lim (tendsto_regDeficit_nhdsGT_zero (by linarith) v)
    (Filter.eventually_of_mem self_mem_nhdsWithin hstep_delta)

/-- Super-quartic (`4 < p`) pointwise deficit lower bound at $a = 1$. -/
private lemma sphericalGaussianDeficit_one_ge_of_four_lt (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp4 : 4 < p) (v : E) :
    sphericalKappaConst p (finrank ℝ E) * ‖v‖ ^ (p - 4) ≤
      sphericalGaussianDeficit p 1 v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  set C₀ := p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4)
  have hC₀_nonneg : 0 ≤ C₀ := by
    dsimp [C₀]
    have h1 : 0 ≤ p - 2 := by linarith
    have h2 : 0 ≤ p + (d : ℝ) - 2 := by linarith
    have h3 : 0 ≤ p + (d : ℝ) - 4 := by linarith
    positivity
  let H : ℝ → ℝ → ℝ := fun δ u ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
    ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
      (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1
  let H₀ : ℝ → ℝ := fun u ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
    ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1
  have hH_cont : ∀ δ > 0, Continuous (H δ) := fun δ hδ ↦
    continuous_biharmonicBallIntegral
      ((continuous_norm.pow 4).mul
        (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
          Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ).ne')) v
  have hH₀_cont : Continuous H₀ :=
    continuous_biharmonicBallIntegral
      (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)) v
  set K : ℝ := 2 * ‖v‖ ^ 2 + 3
  let B_H : E → ℝ := fun z ↦ 4 ^ ((p - 4) / 2) * ‖z‖ ^ (p - 4) + (2 * K) ^ ((p - 4) / 2)
  have hpt_y : ∀ y : E, ∀ δ ∈ Ioo (0 : ℝ) 1,
      ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤ (‖y‖ ^ 2 + 1) ^ ((p - 4) / 2) := by
    intro y δ hδ
    rcases le_or_gt 8 p with hp8 | hp8
    · have h1 : ‖y‖ ^ 4 ≤ (‖y‖ ^ 2 + 1) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [sq_nonneg ‖y‖]
      have h2 : (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤ (‖y‖ ^ 2 + 1) ^ ((p - 8) / 2) :=
        Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hδ.1.le) (by linarith [hδ.2]) (by linarith)
      calc ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2)
          ≤ (‖y‖ ^ 2 + 1) ^ (2 : ℝ) * (‖y‖ ^ 2 + 1) ^ ((p - 8) / 2) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _) (by positivity)
        _ = (‖y‖ ^ 2 + 1) ^ ((p - 4) / 2) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1; ring
    · rcases eq_or_ne y 0 with rfl | hy0
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        positivity
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have h1 : (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤ (‖y‖ ^ 2) ^ ((p - 8) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy_pos) (by linarith [hδ.1]) (by linarith)
        have h2 : ‖y‖ ^ 4 * (‖y‖ ^ 2) ^ ((p - 8) / 2) = (‖y‖ ^ 2) ^ ((p - 4) / 2) := by
          rw [show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
            ← Real.rpow_add (sq_pos_of_pos hy_pos)]
          congr 1; ring
        calc ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2)
            ≤ ‖y‖ ^ 4 * (‖y‖ ^ 2) ^ ((p - 8) / 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (‖y‖ ^ 2) ^ ((p - 4) / 2) := h2
          _ ≤ (‖y‖ ^ 2 + 1) ^ ((p - 4) / 2) :=
              Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)
  have hH_nonneg : ∀ δ > 0, ∀ u : ℝ, 0 ≤ H δ u := fun δ hδ u ↦
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (pow_nonneg hr.1.le _)
        (integral_nonneg fun x ↦ mul_nonneg (by positivity)
          (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.le) _))
  have hH_le_BH : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z : E, ∀ τ ∈ Ioo (0 : ℝ) 1,
      H δ (1 + τ * (‖z‖ ^ 2 - 1)) ≤ B_H z := by
    intro δ hδ z τ hτ
    have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
      isProbabilityMeasure_uniformBallMeasure zero_le_one
    set u := 1 + τ * (‖z‖ ^ 2 - 1)
    have hu_le : u ≤ 1 + ‖z‖ ^ 2 := by dsimp [u]; nlinarith [hτ.1, hτ.2, sq_nonneg ‖z‖]
    have hinner_le : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1 ≤
          B_H z := by
      intro r hr
      have hf_cont : Continuous fun x : E ↦ ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) :=
        ((continuous_norm.pow 4).mul
          (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
            Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ.1).ne')).comp
          (continuous_const.add (continuous_const.smul continuous_id))
      have hint_x : Integrable (fun x : E ↦ ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2))
          (uniformBallMeasure (0 : E) 1) := by
        have hcomp : IntegrableOn (fun x : E ↦ ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
            (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2))
            (closedBall (0 : E) 1) (uniformBallMeasure (0 : E) 1) :=
          hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)
        rwa [IntegrableOn,
          Measure.restrict_eq_self_of_ae_mem (ae_mem_closedBall_uniformBallMeasure (0 : E) 1)]
            at hcomp
      calc ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
              (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1
          ≤ ∫ _, B_H z ∂uniformBallMeasure (0 : E) 1 := by
            refine integral_mono_ae hint_x (integrable_const (B_H z)) ?_
            filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
            have hx1 : ‖x‖ ≤ 1 := by simpa using hx
            have hnorm_le : ‖v + (r * Real.sqrt u) • x‖ ≤ ‖v‖ + Real.sqrt (1 + ‖z‖ ^ 2) := by
              calc ‖v + (r * Real.sqrt u) • x‖
                  ≤ ‖v‖ + ‖(r * Real.sqrt u) • x‖ := norm_add_le _ _
                _ = ‖v‖ + r * Real.sqrt u * ‖x‖ := by
                    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.sqrt_nonneg _))]
                _ ≤ ‖v‖ + 1 * Real.sqrt (1 + ‖z‖ ^ 2) * 1 := by
                    gcongr; exact hr.2.le
                _ = ‖v‖ + Real.sqrt (1 + ‖z‖ ^ 2) := by ring
            have hsq_le : ‖v + (r * Real.sqrt u) • x‖ ^ 2 + 1 ≤ 2 * ‖z‖ ^ 2 + K := by
              have hsq1 : ‖v + (r * Real.sqrt u) • x‖ ^ 2 ≤
                  (‖v‖ + Real.sqrt (1 + ‖z‖ ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
              have hsq2 : (‖v‖ + Real.sqrt (1 + ‖z‖ ^ 2)) ^ 2 ≤
                  2 * ‖v‖ ^ 2 + 2 * (1 + ‖z‖ ^ 2) := by
                have hrt := Real.sq_sqrt (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity)
                nlinarith [sq_nonneg (‖v‖ - Real.sqrt (1 + ‖z‖ ^ 2))]
              dsimp [K]; linarith
            calc ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
                    (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
                ≤ (‖v + (r * Real.sqrt u) • x‖ ^ 2 + 1) ^ ((p - 4) / 2) := hpt_y _ δ hδ
              _ ≤ (2 * ‖z‖ ^ 2 + K) ^ ((p - 4) / 2) :=
                  Real.rpow_le_rpow (by positivity) hsq_le (by linarith)
              _ ≤ (2 * (2 * ‖z‖ ^ 2)) ^ ((p - 4) / 2) + (2 * K) ^ ((p - 4) / 2) :=
                  rpow_add_le_rpow_two_mul_add (by positivity) (by dsimp [K]; positivity)
                    (by linarith)
              _ = B_H z := by
                  dsimp [B_H]; congr 1
                  rw [show 2 * (2 * ‖z‖ ^ 2) = 4 * ‖z‖ ^ 2 by ring,
                    Real.mul_rpow (by norm_num) (sq_nonneg ‖z‖), ← Real.rpow_natCast ‖z‖ 2,
                    ← Real.rpow_mul (norm_nonneg z),
                    show ((2 : ℕ) : ℝ) * ((p - 4) / 2) = p - 4 by push_cast; ring]
        _ = B_H z := by simp [probReal_univ]
    have hcont_r : Continuous fun r : ℝ ↦ r ^ (d + 1) *
        ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1 := by
      have hG_cont : Continuous fun r : ℝ ↦
          ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
            (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
            ∂uniformBallMeasure (0 : E) 1 := by
        have hjoint : Continuous (fun (r : ℝ) (x : E) ↦
            ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
              (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)).uncurry :=
          ((continuous_norm.pow 4).mul
            (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
              Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ.1).ne')).comp
            (continuous_const.add ((continuous_fst.mul continuous_const).smul continuous_snd))
        have hG_eq : (fun r : ℝ ↦ ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
              (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
              ∂uniformBallMeasure (0 : E) 1) =
            fun r : ℝ ↦ ∫ x in closedBall (0 : E) 1, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
              (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
              ∂uniformBallMeasure (0 : E) 1 := by
          ext r
          rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_closedBall_uniformBallMeasure (0 : E) 1)]
        rw [hG_eq]
        exact continuous_parametric_integral_of_continuous hjoint (isCompact_closedBall (0 : E) 1)
      exact (continuous_id.pow (d + 1)).mul hG_cont
    calc H δ u
        ≤ ∫ _ in Ioo (0 : ℝ) 1, B_H z := by
          refine setIntegral_mono_on
            (hcont_r.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (integrableOn_const (by simp)) measurableSet_Ioo fun r hr ↦ ?_
          have hnn : 0 ≤ ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
              (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
              ∂uniformBallMeasure (0 : E) 1 :=
            integral_nonneg fun x ↦ mul_nonneg (by positivity)
              (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _)
          calc r ^ (d + 1) * ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
                  (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
                  ∂uniformBallMeasure (0 : E) 1
              ≤ 1 * B_H z := mul_le_mul (pow_le_one₀ hr.1.le hr.2.le) (hinner_le r hr) hnn
                zero_le_one
            _ = B_H z := one_mul _
      _ = B_H z := by simp
  have hdom_outer : Integrable (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 * B_H z)
      (isotropicSphereGaussian E) := by
    have hint_p : Integrable (fun z : E ↦ ‖z‖ ^ p) (isotropicSphereGaussian E) :=
      (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) p).mpr (by linarith)
    have hint_p4 : Integrable (fun z : E ↦ ‖z‖ ^ (p - 4)) (isotropicSphereGaussian E) :=
      (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) (p - 4)).mpr (by linarith)
    have hupper : Integrable (fun z : E ↦
        4 ^ ((p - 4) / 2) * (‖z‖ ^ p + ‖z‖ ^ (p - 4)) +
          (2 * K) ^ ((p - 4) / 2) * (‖z‖ ^ 4 + 1)) (isotropicSphereGaussian E) :=
      ((hint_p.add hint_p4).const_mul _).add
        (((integrable_pow_norm_gaussian 4).add (integrable_const 1)).const_mul _)
    refine Integrable.mono' hupper ?_ (ae_of_all _ fun z ↦ ?_)
    · have hB_cont : Continuous B_H :=
        (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))).add
          continuous_const
      exact ((((continuous_norm.pow 2).sub continuous_const).pow 2).mul
        hB_cont).aestronglyMeasurable
    · have hB_nn : 0 ≤ B_H z := by dsimp [B_H, K]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hB_nn)]
      have hsq_le : (‖z‖ ^ 2 - 1) ^ 2 ≤ ‖z‖ ^ 4 + 1 := by nlinarith [sq_nonneg ‖z‖]
      have hmul_pow : ‖z‖ ^ 4 * ‖z‖ ^ (p - 4) = ‖z‖ ^ p := by
        rcases eq_or_ne z 0 with rfl | hz
        · simp [Real.zero_rpow (show p - 4 ≠ 0 by linarith),
            Real.zero_rpow (show p ≠ 0 by linarith)]
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          rw [← Real.rpow_natCast ‖z‖ 4, ← Real.rpow_add hz_pos]
          congr 1; push_cast; ring
      calc (‖z‖ ^ 2 - 1) ^ 2 * B_H z
          ≤ (‖z‖ ^ 4 + 1) * B_H z := mul_le_mul_of_nonneg_right hsq_le hB_nn
        _ = 4 ^ ((p - 4) / 2) * (‖z‖ ^ 4 * ‖z‖ ^ (p - 4) + ‖z‖ ^ (p - 4)) +
              (2 * K) ^ ((p - 4) / 2) * (‖z‖ ^ 4 + 1) := by dsimp [B_H]; ring
        _ = 4 ^ ((p - 4) / 2) * (‖z‖ ^ p + ‖z‖ ^ (p - 4)) +
              (2 * K) ^ ((p - 4) / 2) * (‖z‖ ^ 4 + 1) := by rw [hmul_pow]
  have hinner_lim : ∀ z : E,
      Tendsto (fun δ : ℝ ↦ ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))
        (𝓝[>] 0)
        (𝓝 (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)))) := by
    intro z
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B_H z)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ((continuous_const.sub continuous_id).mul
          ((hH_cont δ hδ.1).comp
            (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hτ.2]) (hH_nonneg δ hδ.1 _))]
          calc (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))
              ≤ 1 * B_H z := mul_le_mul (by linarith [hτ.1]) (hH_le_BH δ hδ z τ hτ)
                (hH_nonneg δ hδ.1 _) zero_le_one
            _ = B_H z := one_mul _)
      (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ _ ↦
        (tendsto_biharmonicBallIntegral_nhdsGT_zero v hp4 _).const_mul (1 - τ))
  have houter_cont : ∀ δ > 0, Continuous fun z : E ↦
      (‖z‖ ^ 2 - 1) ^ 2 * ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)) := by
    intro δ hδ
    have hparam : Continuous fun z : E ↦
        ∫ τ in Icc (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)) := by
      have hjoint : Continuous (fun (z : E) (τ : ℝ) ↦
          (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))).uncurry :=
        (continuous_const.sub continuous_snd).mul
          ((hH_cont δ hδ).comp
            (continuous_const.add (continuous_snd.mul
              ((continuous_norm.comp continuous_fst).pow 2 |>.sub continuous_const))))
      exact continuous_parametric_integral_of_continuous hjoint isCompact_Icc
    have heq : (fun z : E ↦ ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))) =
        fun z : E ↦ ∫ τ in Icc (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)) := by
      ext z; exact setIntegral_congr_set Ioo_ae_eq_Icc
    exact (((continuous_norm.pow 2).sub continuous_const).pow 2).mul (heq ▸ hparam)
  have houter_lim : Tendsto (fun δ : ℝ ↦ (C₀ / (4 * (d : ℝ))) *
        ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 *
          (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))
          ∂isotropicSphereGaussian E)
      (𝓝[>] 0)
      (𝓝 ((C₀ / (4 * (d : ℝ))) *
        ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 *
          (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)))
          ∂isotropicSphereGaussian E)) := by
    refine (tendsto_integral_filter_of_dominated_convergence
      (μ := isotropicSphereGaussian E)
      (bound := fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 * B_H z)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        (houter_cont δ hδ.1).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ae_of_all _ fun z ↦ by
          have hnn : 0 ≤ ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)) :=
            setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
              mul_nonneg (by linarith [hτ.2]) (hH_nonneg δ hδ.1 _)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hτ_int : IntegrableOn (fun τ : ℝ ↦ (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))
              (Ioo (0 : ℝ) 1) :=
            (((continuous_const.sub continuous_id).mul
              ((hH_cont δ hδ.1).comp
                (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
                  |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
          calc ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))
              ≤ ∫ _ in Ioo (0 : ℝ) 1, B_H z :=
                setIntegral_mono_on hτ_int (integrableOn_const (by simp)) measurableSet_Ioo
                  fun τ hτ ↦ by
                    calc (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))
                        ≤ 1 * B_H z := mul_le_mul (by linarith [hτ.1]) (hH_le_BH δ hδ z τ hτ)
                          (hH_nonneg δ hδ.1 _) zero_le_one
                      _ = B_H z := one_mul _
            _ = B_H z := by simp)
      hdom_outer
      (ae_of_all _ fun z ↦ (hinner_lim z).const_mul _)).const_mul _
  have hstep_delta : ∀ δ ∈ Ioo (0 : ℝ) 1, (C₀ / (4 * (d : ℝ))) *
        ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 *
          (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))
          ∂isotropicSphereGaussian E ≤ regDeficit p δ v := by
    intro δ hδ
    obtain ⟨hrep, hrem_int⟩ := regDeficit_eq_taylor_integral (by linarith : 0 ≤ p) hδ.1 v
    rw [hrep, ← integral_const_mul]
    have houter_int : Integrable (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 *
        ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))
        (isotropicSphereGaussian E) := by
      refine Integrable.mono' hdom_outer (houter_cont δ hδ.1).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hnn : 0 ≤ ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)) :=
        setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
          mul_nonneg (by linarith [hτ.2]) (hH_nonneg δ hδ.1 _)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hτ_int : IntegrableOn (fun τ : ℝ ↦ (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))
          (Ioo (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_id).mul
          ((hH_cont δ hδ.1).comp
            (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
              |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      calc ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))
          ≤ ∫ _ in Ioo (0 : ℝ) 1, B_H z :=
            setIntegral_mono_on hτ_int (integrableOn_const (by simp)) measurableSet_Ioo
              fun τ hτ ↦ by
                calc (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))
                    ≤ 1 * B_H z := mul_le_mul (by linarith [hτ.1]) (hH_le_BH δ hδ z τ hτ)
                      (hH_nonneg δ hδ.1 _) zero_le_one
                  _ = B_H z := one_mul _
        _ = B_H z := by simp
    refine integral_mono (houter_int.const_mul _) hrem_int fun z ↦ ?_
    rw [← mul_assoc, mul_comm (C₀ / (4 * (d : ℝ))) ((‖z‖ ^ 2 - 1) ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← integral_const_mul]
    have hτ_int : IntegrableOn (fun τ : ℝ ↦
        (C₀ / (4 * (d : ℝ))) * ((1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))) (Ioo (0 : ℝ) 1) :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).mul
        ((hH_cont δ hδ.1).comp
          (continuous_const.add (continuous_id.mul continuous_const))))).continuousOn
            |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine setIntegral_mono_on hτ_int
      (integrableOn_taylor_integrand_shiftedSphereRegMoment v p hδ.1 z)
      measurableSet_Ioo fun τ hτ ↦ ?_
    have hu_pos : 0 < 1 + τ * (‖z‖ ^ 2 - 1) := by
      have : 1 + τ * (‖z‖ ^ 2 - 1) = (1 - τ) + τ * ‖z‖ ^ 2 := by ring
      rw [this]; nlinarith [hτ.1, hτ.2, sq_nonneg ‖z‖]
    rw [← mul_assoc, mul_comm (C₀ / (4 * (d : ℝ))) (1 - τ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hτ.2])
    exact le_iteratedDeriv_two_shiftedSphereRegMoment_of_four_le hd v hp4.le hδ.1 hu_pos
  have hlim_le : (C₀ / (4 * (d : ℝ))) *
      ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 *
        (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)))
        ∂isotropicSphereGaussian E ≤ sphericalGaussianDeficit p 1 v :=
    le_of_tendsto_of_tendsto houter_lim (tendsto_regDeficit_nhdsGT_zero (by linarith) v)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) hstep_delta)
  have hH₀_int : Integrable (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 *
      ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)))
      (isotropicSphereGaussian E) := by
    have hparam : Continuous fun z : E ↦
        ∫ τ in Icc (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)) := by
      have hjoint : Continuous (fun (z : E) (τ : ℝ) ↦
          (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1))).uncurry :=
        (continuous_const.sub continuous_snd).mul
          (hH₀_cont.comp
            (continuous_const.add (continuous_snd.mul
              ((continuous_norm.comp continuous_fst).pow 2 |>.sub continuous_const))))
      exact continuous_parametric_integral_of_continuous hjoint isCompact_Icc
    have heq : (fun z : E ↦ ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1))) =
        fun z : E ↦ ∫ τ in Icc (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)) := by
      ext z; exact setIntegral_congr_set Ioo_ae_eq_Icc
    have hcont : Continuous fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2 *
        ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)) :=
      (((continuous_norm.pow 2).sub continuous_const).pow 2).mul (heq ▸ hparam)
    refine Integrable.mono' hdom_outer hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hle_B : 0 ≤ ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)) ∧
        ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)) ≤ B_H z := by
      have hge0 := ge_of_tendsto (hinner_lim z)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
          setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
            mul_nonneg (by linarith [hτ.2]) (hH_nonneg δ hδ.1 _))
      have hle := le_of_tendsto (hinner_lim z)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ by
          have hτ_int : IntegrableOn (fun τ : ℝ ↦ (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1)))
              (Ioo (0 : ℝ) 1) :=
            (((continuous_const.sub continuous_id).mul
              ((hH_cont δ hδ.1).comp
                (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
                  |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
          calc ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))
              ≤ ∫ _ in Ioo (0 : ℝ) 1, B_H z :=
                setIntegral_mono_on hτ_int (integrableOn_const (by simp)) measurableSet_Ioo
                  fun τ hτ ↦ by
                    calc (1 - τ) * H δ (1 + τ * (‖z‖ ^ 2 - 1))
                        ≤ 1 * B_H z := mul_le_mul (by linarith [hτ.1]) (hH_le_BH δ hδ z τ hτ)
                          (hH_nonneg δ hδ.1 _) zero_le_one
                      _ = B_H z := one_mul _
            _ = B_H z := by simp)
      exact ⟨hge0, hle⟩
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hle_B.1)]
    exact mul_le_mul_of_nonneg_left hle_B.2 (sq_nonneg _)
  have hsq_int : Integrable (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2) (isotropicSphereGaussian E) := by
    have hpoly : (fun z : E ↦ (‖z‖ ^ 2 - 1) ^ 2) = fun z ↦ (‖z‖ ^ 4 - 2 * ‖z‖ ^ 2) + 1 := by
      ext z; ring
    rw [hpoly]
    exact ((integrable_pow_norm_gaussian 4).sub
      ((integrable_pow_norm_gaussian 2).const_mul 2)).add (integrable_const 1)
  have hfinal_low : sphericalKappaConst p d * ‖v‖ ^ (p - 4) ≤
      (C₀ / (4 * (d : ℝ))) * ∫ z : E, (‖z‖ ^ 2 - 1) ^ 2 *
        (∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)))
        ∂isotropicSphereGaussian E := by
    have hlhs_eq : sphericalKappaConst p d * ‖v‖ ^ (p - 4) =
        ∫ z : E, ((1 / 2) * (sphericalBetaConst p d * ‖v‖ ^ (p - 4))) * (‖z‖ ^ 2 - 1) ^ 2
          ∂isotropicSphereGaussian E := by
      rw [integral_const_mul, integral_sq_norm_sq_sub_one_isotropicSphereGaussian (E := E),
        sphericalKappaConst_eq_div, show (finrank ℝ E : ℝ) = (d : ℝ) from rfl]
      field_simp
    rw [hlhs_eq, ← integral_const_mul]
    refine integral_mono (hsq_int.const_mul _) (hH₀_int.const_mul _) fun z ↦ ?_
    have hinner_low : (1 / 2) * (sphericalBetaConst p d * ‖v‖ ^ (p - 4)) ≤
        (C₀ / (4 * (d : ℝ))) * ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)) := by
      rw [← integral_const_mul]
      have hconst_eq : (1 / 2) * (sphericalBetaConst p d * ‖v‖ ^ (p - 4)) =
          ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * (sphericalBetaConst p d * ‖v‖ ^ (p - 4)) := by
        rw [integral_mul_const, integral_one_sub_Ioo]
      rw [hconst_eq]
      have hτ0_int : IntegrableOn (fun τ : ℝ ↦
          (C₀ / (4 * (d : ℝ))) * ((1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1)))) (Ioo (0 : ℝ) 1) :=
        ((continuous_const.mul ((continuous_const.sub continuous_id).mul
          (hH₀_cont.comp (continuous_const.add (continuous_id.mul continuous_const))))).continuousOn
            |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      refine setIntegral_mono_on
        (((continuous_const.sub continuous_id).mul continuous_const).continuousOn.integrableOn_Icc
          |>.mono_set Ioo_subset_Icc_self)
        hτ0_int measurableSet_Ioo fun τ hτ ↦ ?_
      rw [← mul_assoc (C₀ / (4 * (d : ℝ))), mul_comm (C₀ / (4 * (d : ℝ))) (1 - τ),
        mul_assoc (1 - τ)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hτ.2])
      simpa only [sphericalBetaConst_def, C₀, H₀] using
        beta_mul_norm_rpow_le_biharmonicBallIntegral hd v hp4.le (1 + τ * (‖z‖ ^ 2 - 1))
    calc ((1 / 2) * (sphericalBetaConst p d * ‖v‖ ^ (p - 4))) * (‖z‖ ^ 2 - 1) ^ 2
        = (‖z‖ ^ 2 - 1) ^ 2 * ((1 / 2) * (sphericalBetaConst p d * ‖v‖ ^ (p - 4))) := by ring
      _ ≤ (‖z‖ ^ 2 - 1) ^ 2 * ((C₀ / (4 * (d : ℝ))) *
            ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left hinner_low (sq_nonneg _)
      _ = (C₀ / (4 * (d : ℝ))) * ((‖z‖ ^ 2 - 1) ^ 2 *
            ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) * H₀ (1 + τ * (‖z‖ ^ 2 - 1))) := by ring
  exact hfinal_low.trans hlim_le

/-- **Pointwise deficit lower bound for $2 \le p \le 4$** in dimension $d \ge 2$:
$\kappa_{p,d}\, a^4 (\|v\|^2 + 2 a^2)^{(p - 4) / 2} \le D_p(a, v)$. -/
theorem sphericalGaussianDeficit_ge_of_le_four (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (a : ℝ) (v : E) :
    sphericalKappaConst p (finrank ℝ E) * a ^ 4 * (‖v‖ ^ 2 + 2 * a ^ 2) ^ ((p - 4) / 2) ≤
      sphericalGaussianDeficit p a v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have h1 := sphericalGaussianDeficit_one_ge_of_le_four hd hp2 hp4 (a⁻¹ • v)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha_pos.le p)
    rw [← sphericalGaussianDeficit_scale ha p v] at hmul
    refine le_trans ?_ hmul
    have hnorm : ‖a⁻¹ • v‖ ^ 2 + 2 = (|a| ^ 2)⁻¹ * (‖v‖ ^ 2 + 2 * a ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
      field_simp
    have hpow_fac : |a| ^ p * ((|a| ^ 2)⁻¹) ^ ((p - 4) / 2) = a ^ 4 := by
      have hinv : (|a| ^ 2)⁻¹ = |a| ^ (-2 : ℝ) := by
        rw [Real.rpow_neg ha_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hinv, ← Real.rpow_mul ha_pos.le, ← Real.rpow_add ha_pos,
        show p + (-2 : ℝ) * ((p - 4) / 2) = ((4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show |a| ^ 4 = (|a| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [hnorm, Real.mul_rpow (by positivity) (by positivity)]
    exact le_of_eq <| by
      calc sphericalKappaConst p (finrank ℝ E) * a ^ 4 * (‖v‖ ^ 2 + 2 * a ^ 2) ^ ((p - 4) / 2)
          = sphericalKappaConst p (finrank ℝ E) * (|a| ^ p * ((|a| ^ 2)⁻¹) ^ ((p - 4) / 2)) *
              (‖v‖ ^ 2 + 2 * a ^ 2) ^ ((p - 4) / 2) := by rw [hpow_fac]
        _ = |a| ^ p * (sphericalKappaConst p (finrank ℝ E) *
              (((|a| ^ 2)⁻¹) ^ ((p - 4) / 2) * (‖v‖ ^ 2 + 2 * a ^ 2) ^ ((p - 4) / 2))) := by ring

/-- **Pointwise deficit lower bound for $p > 4$** in dimension $d \ge 2$:
$\kappa_{p,d}\, a^4 \|v\|^{p - 4} \le D_p(a, v)$. -/
theorem sphericalGaussianDeficit_ge_of_four_lt (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp4 : 4 < p) (a : ℝ) (v : E) :
    sphericalKappaConst p (finrank ℝ E) * a ^ 4 * ‖v‖ ^ (p - 4) ≤
      sphericalGaussianDeficit p a v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have h1 := sphericalGaussianDeficit_one_ge_of_four_lt hd hp4 (a⁻¹ • v)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha_pos.le p)
    rw [← sphericalGaussianDeficit_scale ha p v] at hmul
    refine le_trans ?_ hmul
    have hnorm : ‖a⁻¹ • v‖ ^ (p - 4) = |a|⁻¹ ^ (p - 4) * ‖v‖ ^ (p - 4) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Real.mul_rpow (by positivity) (norm_nonneg v)]
    have hpow_fac : |a| ^ p * |a|⁻¹ ^ (p - 4) = a ^ 4 := by
      rw [Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le, ← Real.rpow_add ha_pos,
        show p + -(p - 4) = ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        show |a| ^ 4 = (|a| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [hnorm]
    exact le_of_eq <| by
      calc sphericalKappaConst p (finrank ℝ E) * a ^ 4 * ‖v‖ ^ (p - 4)
          = sphericalKappaConst p (finrank ℝ E) * (|a| ^ p * |a|⁻¹ ^ (p - 4)) *
              ‖v‖ ^ (p - 4) := by rw [hpow_fac]
        _ = |a| ^ p * (sphericalKappaConst p (finrank ℝ E) *
              (|a|⁻¹ ^ (p - 4) * ‖v‖ ^ (p - 4))) := by ring

/-- **Combined quantitative pointwise deficit lower bound** for all $p \ge 2$ and $d \ge 2$:
$D_p(a, v) \ge \kappa_{p,d}\, a^4 \cdot
\begin{cases} (\|v\|^2 + 2 a^2)^{(p - 4)/2}, & 2 \le p \le 4, \\
\|v\|^{p - 4}, & p > 4. \end{cases}$ -/
theorem sphericalGaussianDeficit_ge (hd : 2 ≤ finrank ℝ E) {p : ℝ} (hp2 : 2 ≤ p) (a : ℝ) (v : E) :
    sphericalKappaConst p (finrank ℝ E) * a ^ 4 *
        (if p ≤ 4 then (‖v‖ ^ 2 + 2 * a ^ 2) ^ ((p - 4) / 2) else ‖v‖ ^ (p - 4)) ≤
      sphericalGaussianDeficit p a v := by
  rcases le_or_gt p 4 with hp4 | hp4
  · simp only [hp4, ↓reduceIte]
    exact sphericalGaussianDeficit_ge_of_le_four hd hp2 hp4 a v
  · simp only [not_le.mpr hp4, ↓reduceIte]
    exact sphericalGaussianDeficit_ge_of_four_lt hd hp4 a v

/-- **Section 2.1 nonnegativity of the pointwise deficit:** for all $p \ge 2$, $d \ge 2$,
$a \in \mathbb{R}$, and $v \in E$, $D_p(a, v) \ge 0$. -/
theorem sphericalGaussianDeficit_nonneg (hd : 2 ≤ finrank ℝ E) {p : ℝ} (hp2 : 2 ≤ p)
    (a : ℝ) (v : E) :
    0 ≤ sphericalGaussianDeficit p a v := by
  have hkappa : 0 ≤ sphericalKappaConst p (finrank ℝ E) := sphericalKappaConst_nonneg hd hp2
  have hif : 0 ≤ if p ≤ 4 then (‖v‖ ^ 2 + 2 * a ^ 2) ^ ((p - 4) / 2) else ‖v‖ ^ (p - 4) := by
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact Real.rpow_nonneg (norm_nonneg v) _
  exact le_trans (mul_nonneg (mul_nonneg hkappa (by positivity)) hif)
    (sphericalGaussianDeficit_ge hd hp2 a v)

/-- **Claim (radial monotonicity on $(0, \infty)$):** for $q > 0$, $v \in E$, and $d \ge 2$,
$t \mapsto \mathbb{E}\|v + \sqrt{t}\,\xi\|^q$ is monotone increasing on $(0, \infty)$. -/
theorem shiftedSphereMoment_monotoneOn (hd : 2 ≤ finrank ℝ E) (v : E)
    {q : ℝ} (hq : 0 < q) :
    MonotoneOn
      (fun t : ℝ ↦ ∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ q
        ∂uniformSphereMeasure E)
      (Ioi 0) := by
  have h : MonotoneOn (shiftedSphereMoment v q) (Ioi 0) :=
    (monotoneOn_shiftedSphereMoment hd v hq.le).mono Ioi_subset_Ici_self
  have heq : (fun t : ℝ ↦ ∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ q
      ∂uniformSphereMeasure E) = shiftedSphereMoment v q :=
    funext fun t ↦ (shiftedSphereMoment_def v q t).symm
  rwa [heq]

/-- **Claim:** for $q > 0$, $t > 0$, $v \in E$, and $d \ge 2$,
$\|v\|^q \le \mathbb{E}\|v + \sqrt{t}\,\xi\|^q$. -/
theorem norm_rpow_le_shiftedSphereMoment_of_pos (hd : 2 ≤ finrank ℝ E) (v : E)
    {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    ‖v‖ ^ q ≤ ∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ q
      ∂uniformSphereMeasure E := by
  rw [← shiftedSphereMoment_def]
  exact norm_rpow_le_shiftedSphereMoment hd v hq.le ht.le

/-- **Claim (`\label{eq:monot}`, rotational invariance):** for any $v \in E$ and
$q, t \in \mathbb{R}$, $\mathbb{E}\|v + \sqrt{t}\,\xi\|^q =$
$\mathbb{E}\|\|v\|\xi' + \sqrt{t}\,\xi\|^q$, where $\xi, \xi'$ are uniform on $S(E)$. -/
theorem shiftedSphereMoment_eq_two_sphere_norm (v : E) (q t : ℝ) :
    (∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ q ∂uniformSphereMeasure E) =
      ∫ ξ' : sphere (0 : E) 1, ∫ ξ : sphere (0 : E) 1,
        ‖‖v‖ • (ξ' : E) + Real.sqrt t • (ξ : E)‖ ^ q
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hempty : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun u ↦ by
        have hu0 : (u : E) = 0 := Subsingleton.elim _ _
        have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        rw [hu0, norm_zero] at hu1
        exact zero_ne_one hu1⟩
    rw [integral_of_isEmpty, integral_of_isEmpty]
  · have hinner : ∀ ξ' : sphere (0 : E) 1,
        (∫ ξ : sphere (0 : E) 1, ‖‖v‖ • (ξ' : E) + Real.sqrt t • (ξ : E)‖ ^ q
          ∂uniformSphereMeasure E) =
          ∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ q
            ∂uniformSphereMeasure E := by
      intro ξ'
      have hv_norm : ‖v‖ = ‖‖v‖ • (ξ' : E)‖ := by
        rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.mp ξ'.2, mul_one]
      let R : E ≃ₗᵢ[ℝ] E := (Submodule.orthogonal (ℝ ∙ (v - ‖v‖ • (ξ' : E)))).reflection
      have hRv : R v = ‖v‖ • (ξ' : E) := Submodule.reflection_sub hv_norm
      let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
        Subtype.map R fun x hx ↦ by simpa using hx
      have hg : Measurable g := R.continuous.measurable.subtype_map _
      have hmeas : AEStronglyMeasurable
          (fun ξ : sphere (0 : E) 1 ↦ ‖‖v‖ • (ξ' : E) + Real.sqrt t • (ξ : E)‖ ^ q)
          ((uniformSphereMeasure E).map g) :=
        (((continuous_const.add
          (continuous_const.smul continuous_subtype_val)).norm).measurable.pow_const
          q).aestronglyMeasurable
      conv_lhs =>
        rw [← R.map_uniformSphereMeasure, integral_map hg.aemeasurable hmeas]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      have hgξ : (g ξ : E) = R (ξ : E) := rfl
      dsimp only
      rw [hgξ, ← hRv, ← map_smul, ← map_add, R.norm_map]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Claim (`\label{eq:monot}`, probabilistic rotational invariance):** if $\xi$ and $\xi'$ are
independent random vectors with law `uniformSphereMeasure E` under $P$, then for every $v \in E$,
$q \ge 0$, and $t \in \mathbb{R}$,
$\mathbb{E}\|v + \sqrt{t}\,\xi\|^q = \mathbb{E}\|\|v\|\xi' + \sqrt{t}\,\xi\|^q$. -/
theorem hasLaw_shiftedSphereMoment_eq_two_sphere_norm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ ξ' : Ω → sphere (0 : E) 1}
    (hξ : HasLaw ξ (uniformSphereMeasure E) P)
    (hξ' : HasLaw ξ' (uniformSphereMeasure E) P)
    (hindep : IndepFun ξ' ξ P)
    (v : E) {q : ℝ} (hq : 0 ≤ q) (t : ℝ) :
    (∫ ω, ‖v + Real.sqrt t • (ξ ω : E)‖ ^ q ∂P) =
      ∫ ω, ‖‖v‖ • (ξ' ω : E) + Real.sqrt t • (ξ ω : E)‖ ^ q ∂P := by
  have h1 : (∫ ω, ‖v + Real.sqrt t • (ξ ω : E)‖ ^ q ∂P) =
      ∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ q ∂uniformSphereMeasure E :=
    hξ.integral_comp
      ((((continuous_const.add (continuous_const.smul continuous_subtype_val)).norm).measurable
        |>.pow_const q).aestronglyMeasurable)
  have h2 : (∫ ω, ‖‖v‖ • (ξ' ω : E) + Real.sqrt t • (ξ ω : E)‖ ^ q ∂P) =
      ∫ u' : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1,
        ‖‖v‖ • (u' : E) + Real.sqrt t • (u : E)‖ ^ q
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
    have hσ' : SigmaFinite (P.map ξ') := by rw [hξ'.map_eq]; infer_instance
    have hσ : SigmaFinite (P.map ξ) := by rw [hξ.map_eq]; infer_instance
    have hmap : P.map (fun ω ↦ (ξ' ω, ξ ω)) =
        (uniformSphereMeasure E).prod (uniformSphereMeasure E) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map' hξ'.aemeasurable hξ.aemeasurable hσ' hσ).mp
        hindep, hξ'.map_eq, hξ.map_eq]
    let F : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ :=
      fun p ↦ ‖‖v‖ • (p.1 : E) + Real.sqrt t • (p.2 : E)‖ ^ q
    have hF_cont : Continuous F :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
        ((continuous_const.smul (continuous_subtype_val.comp continuous_fst)).add
          (continuous_const.smul (continuous_subtype_val.comp continuous_snd)))
    have hF_int : Integrable F ((uniformSphereMeasure E).prod (uniformSphereMeasure E)) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc (∫ ω, ‖‖v‖ • (ξ' ω : E) + Real.sqrt t • (ξ ω : E)‖ ^ q ∂P)
        = ∫ p, F p ∂(P.map (fun ω ↦ (ξ' ω, ξ ω))) :=
          (integral_map (hξ'.aemeasurable.prodMk hξ.aemeasurable)
            hF_cont.aestronglyMeasurable).symm
      _ = ∫ p, F p ∂(uniformSphereMeasure E).prod (uniformSphereMeasure E) := by rw [hmap]
      _ = ∫ u' : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1, F (u', u)
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E := integral_prod _ hF_int
  rw [h1, h2, shiftedSphereMoment_eq_two_sphere_norm]

/-- **Claim (`\label{eq:monot}`, monotonicity in both $\|v\|$ and $t$):** for $q > 0$ and
$d \ge 2$, if $\|v_1\| \le \|v_2\|$ and $0 \le t_1 \le t_2$, then
$\mathbb{E}\|v_1 + \sqrt{t_1}\,\xi\|^q \le \mathbb{E}\|v_2 + \sqrt{t_2}\,\xi\|^q$. -/
theorem shiftedSphereMoment_mono_norm_and_time (hd : 2 ≤ finrank ℝ E)
    {v₁ v₂ : E} (hv : ‖v₁‖ ≤ ‖v₂‖) {q t₁ t₂ : ℝ} (hq : 0 < q) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    ∫ u : sphere (0 : E) 1, ‖v₁ + Real.sqrt t₁ • (u : E)‖ ^ q ∂uniformSphereMeasure E ≤
      ∫ u : sphere (0 : E) 1, ‖v₂ + Real.sqrt t₂ • (u : E)‖ ^ q ∂uniformSphereMeasure E := by
  rw [← shiftedSphereMoment_def, ← shiftedSphereMoment_def]
  exact shiftedSphereMoment_le_shiftedSphereMoment_of_norm_le hd hv hq.le ht₁ ht

end PointwiseLowerBounds

end Papers.arxiv_2506_22040

end

end

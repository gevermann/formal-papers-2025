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

public import Papers.arxiv_2506_22040.DeficitDefs

import PaperLib.Probability.Moments.SphericalKhinchin.CoordinateByParts
import PaperLib.Probability.Moments.SphericalKhinchin.ShiftedMoment
import PaperLib.Probability.Moments.SphericalKhinchin.ShiftedMomentTaylor
import PaperLib.Probability.Moments.SphericalKhinchin.TwoSphereDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Spherical Coordinate Integration by Parts and Local Diagonal Deficit

This module formalizes the dimension-shifting spherical coordinate integration-by-parts claim and
Lemma 6 (the two-vector local Robin Hood deficit bound) from `arXiv:2506.22040`, covering both
the subquartic regime $2 \le p \le 4$ and the superquartic regime $p > 4$ in dimension $d \ge 2$,
for both uniform sphere integrals and independent random vectors with uniform spherical laws.

## Main declarations

* `Papers.arxiv_2506_22040.coordinate_ibp_sphere`: dimension-shifting coordinate integration by
  parts $\mathbb{E}[f(\langle \xi, e \rangle)\langle \xi, e \rangle] =
  d^{-1} \mathbb{E}[f'(\langle \tilde{\xi}, e' \rangle)]$ between $S^{d-1}$ and $S^{d+1}$.
* `Papers.arxiv_2506_22040.sq_prod_sub_eq_half_pow_four`: algebraic identity
  $b_1^2 b_2^2 - a_1^2 a_2^2 = \frac{1}{2}(a_1^4 + a_2^4 - b_1^4 - b_2^4)$ under
  $a_1^2 + a_2^2 = b_1^2 + b_2^2 = \sigma^2$.
* `Papers.arxiv_2506_22040.two_sphere_robinHood_deficit_ge_of_le_four`: local two-vector
  Robin Hood deficit lower bound for $2 \le p \le 4$ and $d \ge 2$.
* `Papers.arxiv_2506_22040.two_sphere_robinHood_deficit_ge_of_four_lt`: local two-vector
  Robin Hood deficit lower bound for $p > 4$ and $d \ge 2$.
* `Papers.arxiv_2506_22040.two_sphere_robinHood_deficit_ge`: unified local two-vector Robin
  Hood deficit lower bound for all $p \ge 2$ and $d \ge 2$.
* `Papers.arxiv_2506_22040.hasLaw_two_sphere_robinHood_deficit_ge`: probabilistic `IndepFun` /
  `HasLaw` form of Lemma 6.

## Source correspondence

Corresponds to `khinchin-spheres-stab.tex` (`arXiv:2506.22040`):
* Claim — `Papers.arxiv_2506_22040.coordinate_ibp_sphere`.
* Equation — `Papers.arxiv_2506_22040.sq_prod_sub_eq_half_pow_four`.
* Lemma 6 —
  `Papers.arxiv_2506_22040.two_sphere_robinHood_deficit_ge_of_le_four`,
  `Papers.arxiv_2506_22040.two_sphere_robinHood_deficit_ge_of_four_lt`,
  `Papers.arxiv_2506_22040.two_sphere_robinHood_deficit_ge`,
  `Papers.arxiv_2506_22040.hasLaw_two_sphere_robinHood_deficit_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_22040

/-! ### 1. Dimension-Shifting Spherical Coordinate Integration by Parts -/

section CoordinateIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **Claim:** dimension-shifting integration by parts for a
one-dimensional marginal of a uniform vector on the unit sphere. If $\xi$ and $\xi'$ are uniform on
the unit spheres of $E$ ($\dim E = d \ge 2$) and $E'$ ($\dim E' = d + 2$), $e \in S(E)$,
$e' \in S(E')$, and $f$ has derivative $f'$ on $(-1, 1)$ with
$f(x)(1 - x^2)^{(d-1)/2} \to 0$ as $x \to \pm 1$ and integrable $f'(\langle \xi', e' \rangle)$, then
$\mathbb{E}[f(\langle \xi, e \rangle)\langle \xi, e \rangle] =
d^{-1} \mathbb{E}[f'(\langle \xi', e' \rangle)]$. -/
theorem coordinate_ibp_sphere {d : ℕ} (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (hE' : finrank ℝ E' = d + 2)
    (e : sphere (0 : E) 1) (e' : sphere (0 : E') 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → sphere (0 : E) 1}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Ω' → sphere (0 : E') 1}
    (hξ : HasLaw ξ (uniformSphereMeasure E) P)
    (hξ' : HasLaw ξ' (uniformSphereMeasure E') P')
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hlim_top : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[<] 1) (𝓝 0))
    (hlim_bot : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[>] (-1)) (𝓝 0))
    (hint' : Integrable (fun ω' ↦ f' ⟪(ξ' ω' : E'), (e' : E')⟫) P') :
    ∫ ω, f ⟪(ξ ω : E), (e : E)⟫ * ⟪(ξ ω : E), (e : E)⟫ ∂P =
      (d : ℝ)⁻¹ * ∫ ω', f' ⟪(ξ' ω' : E'), (e' : E')⟫ ∂P' := by
  have h := hξ.integral_mul_inner_of_hasDerivAt hd hE hE'
    (norm_eq_of_mem_sphere e) (norm_eq_of_mem_sphere e') hξ' hderiv hlim_top hlim_bot
    (by simpa only [real_inner_comm (e' : E')] using hint')
  simpa only [real_inner_comm (e : E), real_inner_comm (e' : E'), one_div] using h

end CoordinateIBP

/-! ### 2. Local Two-Vector Robin Hood Deficit Helpers -/

section LocalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_inner_sphere_le_one (u e : sphere (0 : E) 1) :
    |⟪(u : E), (e : E)⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm (u : E) (e : E)
  rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere e, mul_one] at h
  exact h

private lemma prod_le_of_robinHood {a₁ a₂ b₁ b₂ σ : ℝ} (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂)
    (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) :
    a₁ * a₂ ≤ b₁ * b₂ := by
  have h1 : 0 ≤ (a₁ ^ 2 - b₁ ^ 2) * (b₁ ^ 2 - a₂ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  have hsq : a₁ ^ 2 * a₂ ^ 2 ≤ b₁ ^ 2 * b₂ ^ 2 := by
    have hb2_sq : b₂ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - b₁ ^ 2 := by linarith
    have hid : b₁ ^ 2 * b₂ ^ 2 - a₁ ^ 2 * a₂ ^ 2 = (a₁ ^ 2 - b₁ ^ 2) * (b₁ ^ 2 - a₂ ^ 2) := by
      rw [hb2_sq]; ring
    linarith
  have hab_nn : 0 ≤ b₁ * b₂ := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (b₁ * b₂ - a₁ * a₂)]

/-- Algebraic identity: if $a_1^2 + a_2^2 = \sigma^2$ and
$b_1^2 + b_2^2 = \sigma^2$, then $b_1^2 b_2^2 - a_1^2 a_2^2 =
  \frac{1}{2}(a_1^4 + a_2^4 - b_1^4 - b_2^4)$. -/
theorem sq_prod_sub_eq_half_pow_four {a₁ a₂ b₁ b₂ σ : ℝ}
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) :
    (b₁ * b₂) ^ 2 - (a₁ * a₂) ^ 2 = (1 / 2) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) := by
  have hsq : (b₁ ^ 2 + b₂ ^ 2) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) ^ 2 := by rw [ha_sq, hb_sq]
  linarith

private lemma integral_two_sphere_add_right_eq (v : E) (p c₁ c₂ : ℝ) :
    (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E) + v‖ ^ p
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ p
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  refine integral_congr_ae (ae_of_all _ fun ξ₁ ↦ integral_congr_ae (ae_of_all _ fun ξ₂ ↦ ?_))
  dsimp only; congr 2
  rw [add_comm (c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)) v, add_assoc]

private lemma integrable_uniformSphereMeasure_of_continuous {f : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) : Integrable f (uniformSphereMeasure E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_uniformBallMeasure_of_continuous {f : E → ℝ}
    (hf : Continuous f) : Integrable f (uniformBallMeasure (0 : E) 1) := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hcomp : IntegrableOn f (closedBall (0 : E) 1) (uniformBallMeasure (0 : E) 1) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)
  rwa [IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_closedBall_uniformBallMeasure (0 : E) 1)] at hcomp

private lemma continuous_ball_shift_mul_sqrt {f : E → ℝ} (hf : Continuous f)
    (v : E) :
    Continuous fun q : ℝ × ℝ ↦
      ∫ x, f (v + (q.1 * Real.sqrt q.2) • x) ∂uniformBallMeasure (0 : E) 1 := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hjoint : Continuous (fun (q : ℝ × ℝ) (x : E) ↦
      f (v + (q.1 * Real.sqrt q.2) • x)).uncurry :=
    hf.comp (continuous_const.add
      (((continuous_fst.comp continuous_fst).mul
        (Real.continuous_sqrt.comp (continuous_snd.comp continuous_fst))).smul continuous_snd))
  have heq : (fun q : ℝ × ℝ ↦
        ∫ x, f (v + (q.1 * Real.sqrt q.2) • x) ∂uniformBallMeasure (0 : E) 1) =
      fun q : ℝ × ℝ ↦ ∫ x in closedBall (0 : E) 1, f (v + (q.1 * Real.sqrt q.2) • x)
        ∂uniformBallMeasure (0 : E) 1 := by
    ext q
    rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_closedBall_uniformBallMeasure (0 : E) 1)]
  rw [heq]
  exact continuous_parametric_integral_of_continuous hjoint (isCompact_closedBall (0 : E) 1)

private lemma continuous_biharmonicBallIntegral {f : E → ℝ} (hf : Continuous f)
    (v : E) :
    Continuous fun u : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
      ∫ x, f (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 := by
  have hG := continuous_ball_shift_mul_sqrt hf v
  have hjoint : Continuous (fun (u r : ℝ) ↦
      r ^ (finrank ℝ E + 1) *
        ∫ x, f (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1).uncurry :=
    (continuous_snd.pow (finrank ℝ E + 1)).mul (hG.comp (continuous_snd.prodMk continuous_fst))
  have heq : (fun u : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, f (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1) =
      fun u : ℝ ↦ ∫ r in Icc (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, f (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 := by
    ext u; exact setIntegral_congr_set Ioo_ae_eq_Icc
  rw [heq]
  exact continuous_parametric_integral_of_continuous hjoint isCompact_Icc

private lemma continuous_sphere_inner_param {f : ℝ → ℝ} (hf : Continuous f)
    (e : sphere (0 : E) 1) (σ : ℝ) :
    Continuous fun u : ℝ ↦ ∫ θ : sphere (0 : E) 1,
      f (σ ^ 2 + 2 * u * ⟪(θ : E), (e : E)⟫) ∂uniformSphereMeasure E := by
  have hjoint : Continuous (fun (u : ℝ) (θ : sphere (0 : E) 1) ↦
      f (σ ^ 2 + 2 * u * ⟪(θ : E), (e : E)⟫)).uncurry := hf.comp (by fun_prop)
  have heq : (fun u : ℝ ↦ ∫ θ : sphere (0 : E) 1,
        f (σ ^ 2 + 2 * u * ⟪(θ : E), (e : E)⟫) ∂uniformSphereMeasure E) =
      fun u : ℝ ↦ ∫ θ in Set.univ,
        f (σ ^ 2 + 2 * u * ⟪(θ : E), (e : E)⟫) ∂uniformSphereMeasure E := by
    ext u; rw [setIntegral_univ]
  rw [heq]
  exact continuous_parametric_integral_of_continuous hjoint isCompact_univ

private lemma intervalIntegral_two_mul_const (s₁ s₂ C : ℝ) :
    ∫ u in s₁..s₂, (2 * u) * C = C * (s₂ ^ 2 - s₁ ^ 2) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  ring

private lemma continuousOn_Ioi_iteratedDeriv_two_shiftedSphereRegMoment [Nontrivial E] (v : E)
    (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (iteratedDeriv 2 (shiftedSphereRegMoment v p δ)) (Ioi 0) := by
  have hΨ4 : ContDiff ℝ 4 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hΔ2_cont : Continuous (Δ (Δ (regRadialPow p δ : E → ℝ))) :=
    (hΨ4.laplacian (m := 2) (by norm_num)).continuous_laplacian
  have hg₂_cont : Continuous fun u : ℝ ↦ (1 / (4 * (finrank ℝ E : ℝ))) *
      ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
          ∂uniformBallMeasure (0 : E) 1 :=
    continuous_const.mul (continuous_biharmonicBallIntegral hΔ2_cont v)
  have hg_eq : shiftedSphereRegMoment v p δ = fun w ↦
      ∫ z : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt w • (z : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v p δ)
  refine hg₂_cont.continuousOn.congr fun w hw ↦ ?_
  rw [hg_eq, iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hw]

private lemma intervalIntegrable_iteratedDeriv_two_two_sphere [Nontrivial E]
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e' : sphere (0 : E') 1) (v : E) (p : ℝ) {δ σ s₁ s₂' : ℝ}
    (hδ : 0 < δ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂') (hs₂' : 2 * s₂' < σ ^ 2) :
    (∀ u ∈ Icc s₁ s₂',
      Integrable (fun θ' : sphere (0 : E') 1 ↦
        iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫))
        (uniformSphereMeasure E')) ∧
    IntervalIntegrable (fun u : ℝ ↦ (2 * u) *
      ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E') volume s₁ s₂' := by
  have hcont_g2 := continuousOn_Ioi_iteratedDeriv_two_shiftedSphereRegMoment v p hδ
  have harg_pos : ∀ u ∈ Icc s₁ s₂', ∀ θ' : sphere (0 : E') 1,
      0 < σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫ := fun u hu θ' ↦ by
    have hu_nn : 0 ≤ u := hs₁.trans hu.1
    have hθ' : -1 ≤ ⟪(θ' : E'), (e' : E')⟫ := (abs_le.mp (abs_inner_sphere_le_one θ' e')).1
    nlinarith [hu.2]
  have hjoint : ContinuousOn (fun q : ℝ × sphere (0 : E') 1 ↦
      iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (σ ^ 2 + 2 * q.1 * ⟪(q.2 : E'), (e' : E')⟫))
      (Icc s₁ s₂' ×ˢ Set.univ) :=
    hcont_g2.comp (by fun_prop) fun q hq ↦ harg_pos q.1 hq.1 q.2
  refine ⟨fun u hu ↦ integrable_uniformSphereMeasure_of_continuous
      (hcont_g2.comp_continuous (by fun_prop) fun θ' ↦ harg_pos u hu θ'), ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (Set.univ :
      Set (sphere (0 : E') 1)))).exists_bound_of_continuousOn hjoint
  have hcont_u : ContinuousOn (fun u : ℝ ↦ ∫ θ' : sphere (0 : E') 1,
      iteratedDeriv 2 (shiftedSphereRegMoment v p δ)
        (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E') (Icc s₁ s₂') := by
    intro u₀ hu₀
    refine continuousWithinAt_of_dominated (bound := fun _ ↦ C)
      (eventually_nhdsWithin_of_forall fun u hu ↦
        (hcont_g2.comp_continuous (by fun_prop) fun θ' ↦ harg_pos u hu θ').aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun u hu ↦ ae_of_all _ fun θ' ↦ hC (u, θ') ⟨hu, mem_univ _⟩)
      (integrable_const C)
      (ae_of_all _ fun θ' ↦
        ((hcont_g2.continuousAt (Ioi_mem_nhds (harg_pos u₀ hu₀ θ'))).comp
          (f := fun u : ℝ ↦ σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          (by fun_prop : Continuous fun u : ℝ ↦
            σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫).continuousAt).continuousWithinAt)
  exact ((continuous_const.mul continuous_id).continuousOn.mul hcont_u).intervalIntegrable_of_Icc hs

private lemma tendsto_integral_shiftedSphereRegMoment_two_sphere_nhdsGT_zero [Nontrivial E]
    (e : sphere (0 : E) 1) (v : E) (p : ℝ) (hp : 0 ≤ p) (σ s : ℝ) :
    Tendsto (fun δ : ℝ ↦ ∫ θ : sphere (0 : E) 1,
        shiftedSphereRegMoment v p δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E)
      (𝓝[>] 0)
      (𝓝 (∫ θ : sphere (0 : E) 1,
        shiftedSphereMoment v p (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E)) := by
  have hhp : 0 ≤ p / 2 := by positivity
  set M : ℝ := ((‖v‖ + Real.sqrt (σ ^ 2 + 2 * |s|)) ^ 2 + 1) ^ (p / 2)
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ M)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
      ((continuous_shiftedSphereRegMoment v p hδ.1).comp (by fun_prop)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ ae_of_all _ fun θ ↦ by
      have hnn : 0 ≤ shiftedSphereRegMoment v p δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) := by
        rw [shiftedSphereRegMoment_def]
        exact integral_nonneg fun u ↦ Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _
      rw [Real.norm_of_nonneg hnn, shiftedSphereRegMoment_def]
      have harg_le : σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫ ≤ σ ^ 2 + 2 * |s| := by
        have h1 : |2 * s * ⟪(θ : E), (e : E)⟫| ≤ 2 * |s| := by
          rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          calc 2 * |s| * |⟪(θ : E), (e : E)⟫| ≤ 2 * |s| * 1 := by
                gcongr; exact abs_inner_sphere_le_one θ e
            _ = 2 * |s| := mul_one _
        linarith [le_abs_self (2 * s * ⟪(θ : E), (e : E)⟫)]
      have hc : Continuous fun u : sphere (0 : E) 1 ↦
          (‖v + Real.sqrt (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) • (u : E)‖ ^ 2 + δ) ^ (p / 2) :=
        (((continuous_norm.comp
          (continuous_const.add (continuous_const.smul continuous_subtype_val))).pow 2).add
            continuous_const).rpow_const fun _ ↦ Or.inr hhp
      calc ∫ u : sphere (0 : E) 1,
            (‖v + Real.sqrt (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) • (u : E)‖ ^ 2 + δ) ^ (p / 2)
              ∂uniformSphereMeasure E
          ≤ ∫ _ : sphere (0 : E) 1, M ∂uniformSphereMeasure E :=
            integral_mono (integrable_uniformSphereMeasure_of_continuous hc)
              (integrable_const M) fun u ↦ by
                refine Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hδ.1.le) ?_ hhp
                have htri : ‖v + Real.sqrt (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) • (u : E)‖ ≤
                    ‖v‖ + Real.sqrt (σ ^ 2 + 2 * |s|) := by
                  calc ‖v + Real.sqrt (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) • (u : E)‖
                      ≤ ‖v‖ + ‖Real.sqrt (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) • (u : E)‖ :=
                        norm_add_le _ _
                    _ = ‖v‖ + Real.sqrt (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) := by
                        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one,
                          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
                    _ ≤ ‖v‖ + Real.sqrt (σ ^ 2 + 2 * |s|) := by gcongr
                linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, hδ.2]
        _ = M := by simp [probReal_univ])
    (integrable_const M)
    (ae_of_all _ fun θ ↦ tendsto_shiftedSphereRegMoment_nhdsGT_zero v hp _)

private lemma two_sphere_deficit_of_lt_half (hd : 2 ≤ finrank ℝ E) (e : sphere (0 : E) 1)
    {p a₁ a₂ b₁ b₂ σ K : ℝ} (hp : 0 ≤ p)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) (v : E)
    (hbound : ∀ s₂', a₁ * a₂ ≤ s₂' → 2 * s₂' < σ ^ 2 →
      K * (s₂' ^ 2 - (a₁ * a₂) ^ 2) ≤
        (∫ θ : sphere (0 : E) 1,
            shiftedSphereMoment v p (σ ^ 2 + 2 * s₂' * ⟪(θ : E), (e : E)⟫)
              ∂uniformSphereMeasure E) -
        (∫ θ : sphere (0 : E) 1,
            shiftedSphereMoment v p (σ ^ 2 + 2 * (a₁ * a₂) * ⟪(θ : E), (e : E)⟫)
              ∂uniformSphereMeasure E)) :
    K * ((1 / 2) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4)) ≤
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) -
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) := by
  rw [integral_two_sphere_add_right_eq v p b₁ b₂, integral_two_sphere_add_right_eq v p a₁ a₂,
    integral_two_sphere_rpow_eq hd e v hp b₁ b₂, integral_two_sphere_rpow_eq hd e v hp a₁ a₂,
    ha_sq, hb_sq, ← sq_prod_sub_eq_half_pow_four ha_sq hb_sq]
  set s₁ := a₁ * a₂
  set s₂ := b₁ * b₂
  have hs₁₂ : s₁ ≤ s₂ := prod_le_of_robinHood ha₁ hb hb₂ ha₂ ha_sq hb_sq
  have hs₂_le : 2 * s₂ ≤ σ ^ 2 := by nlinarith [sq_nonneg (b₁ - b₂), hb_sq]
  let h : ℝ → ℝ := fun s ↦ ∫ θ : sphere (0 : E) 1,
    shiftedSphereMoment v p (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) ∂uniformSphereMeasure E
  change K * (s₂ ^ 2 - s₁ ^ 2) ≤ h s₂ - h s₁
  rcases eq_or_lt_of_le hs₁₂ with heq | hlt
  · simp [heq]
  · rcases lt_or_eq_of_le hs₂_le with hs₂_lt | hs₂_eq
    · exact hbound s₂ hs₁₂ hs₂_lt
    · have hh_cont : Continuous h :=
        continuous_sphere_inner_param (continuous_shiftedSphereMoment v hp) e σ
      have hlhs_lim : Tendsto (fun ε : ℝ ↦ K * ((s₂ - ε) ^ 2 - s₁ ^ 2))
          (𝓝[>] 0) (𝓝 (K * (s₂ ^ 2 - s₁ ^ 2))) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ K * ((s₂ - ε) ^ 2 - s₁ ^ 2)) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hrhs_lim : Tendsto (fun ε : ℝ ↦ h (s₂ - ε) - h s₁) (𝓝[>] 0) (𝓝 (h s₂ - h s₁)) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ h (s₂ - ε) - h s₁) 0 :=
          (hh_cont.continuousAt.comp (continuousAt_const.sub continuousAt_id)).sub
            continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with ε hε
      exact hbound (s₂ - ε) (by linarith [hε.2]) (by linarith [hε.1, hs₂_eq])

end LocalHelpers

/-! ### 3. Local Robin Hood Deficit: Subquartic Regime ($2 \le p \le 4$) -/

section SubquarticLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma convexOn_rpow_Ici_of_nonpos {q δ : ℝ} (hq : q ≤ 0) (hδ : 0 < δ) :
    ConvexOn ℝ (Ici δ) (fun y : ℝ ↦ y ^ q) := by
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ y ^ q) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne')
      (f' := fun y ↦ q * y ^ (q - 1)) (f'' := fun y ↦ q * (q - 1) * y ^ (q - 2))
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact (((hasDerivAt_id y).rpow_const (p := q) (Or.inl hy.ne')).congr_deriv
          (by simp)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact ((((hasDerivAt_id y).rpow_const (p := q - 1) (Or.inl hy.ne')).const_mul q)
          |>.congr_deriv (by
            have hsub : q - 1 - 1 = q - 2 := by ring
            simp only [id, one_mul, hsub]; ring)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hq (by linarith))
          (Real.rpow_nonneg hy.le _))
  exact hconv.subset (Ici_subset_Ioi.mpr hδ) (convex_Ici δ)

/-- **Lemma 6 (`\label{lm:diag-local}`, subquartic regime $2 \le p \le 4$):**
for $d \ge 2$, $2 \le p \le 4$, $a_1 \ge b_1 \ge b_2 \ge a_2 \ge 0$ with
$a_1^2 + a_2^2 = b_1^2 + b_2^2 = \sigma^2$ ($\sigma > 0$), and every shift $v \in E$,
$\mathbb{E}\|b_1 \xi_1 + b_2 \xi_2 + v\|^p - \mathbb{E}\|a_1 \xi_1 + a_2 \xi_2 + v\|^p \ge
\frac{1}{d}(a_1^4 + a_2^4 - b_1^4 - b_2^4)\,\beta_{p,d}\,(\|v\|^2 + \sigma^2)^{(p - 4)/2}$. -/
theorem two_sphere_robinHood_deficit_ge_of_le_four (hd : 2 ≤ finrank ℝ E)
    {p a₁ a₂ b₁ b₂ σ : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) (hσ : 0 < σ)
    (v : E) :
    (1 / (finrank ℝ E : ℝ)) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) *
        (sphericalBetaConst p (finrank ℝ E) * (‖v‖ ^ 2 + σ ^ 2) ^ ((p - 4) / 2)) ≤
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) -
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  set q := (p - 4) / 2
  have hq : q ≤ 0 := by dsimp [q]; linarith
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  let e : sphere (0 : E) 1 := ⟨x0, hx0⟩
  let E' := EuclideanSpace ℝ (Fin (d + 2))
  have hE' : finrank ℝ E' = d + 2 := finrank_euclideanSpace_fin
  have : Nontrivial E' := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x0', hx0'⟩ := (NormedSpace.sphere_nonempty (E := E') (x := 0) (r := 1)).mpr zero_le_one
  let e' : sphere (0 : E') 1 := ⟨x0', hx0'⟩
  set K : ℝ := (2 / (d : ℝ)) * (sphericalBetaConst p d * (‖v‖ ^ 2 + σ ^ 2) ^ q)
  rw [show (1 / (d : ℝ)) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) *
      (sphericalBetaConst p d * (‖v‖ ^ 2 + σ ^ 2) ^ q) =
      K * ((1 / 2) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4)) by dsimp [K]; ring]
  refine two_sphere_deficit_of_lt_half hd e (by linarith) ha₁ hb hb₂ ha₂ ha_sq hb_sq v
    fun s₂' hs₁_le hs₂'_lt ↦ ?_
  set s₁ := a₁ * a₂
  have hs₁ : 0 ≤ s₁ := mul_nonneg (by linarith) ha₂
  have hreg_bound : ∀ δ > 0,
      (2 / (d : ℝ)) * (sphericalBetaConst p d * (‖v‖ ^ 2 + δ + σ ^ 2) ^ q) *
        (s₂' ^ 2 - s₁ ^ 2) ≤
      (∫ θ : sphere (0 : E) 1,
          shiftedSphereRegMoment v p δ (σ ^ 2 + 2 * s₂' * ⟪(θ : E), (e : E)⟫)
            ∂uniformSphereMeasure E) -
      (∫ θ : sphere (0 : E) 1,
          shiftedSphereRegMoment v p δ (σ ^ 2 + 2 * s₁ * ⟪(θ : E), (e : E)⟫)
            ∂uniformSphereMeasure E) := by
    intro δ hδ
    rw [sub_integral_shiftedSphereRegMoment_two_sphere_eq hd rfl hE' e e' v p hδ
      hs₁ hs₁_le hs₂'_lt]
    obtain ⟨hint_inner, hint_outer⟩ :=
      intervalIntegrable_iteratedDeriv_two_two_sphere e' v p hδ hs₁ hs₁_le hs₂'_lt
    set c_d : ℝ := (d : ℝ) / ((d : ℝ) + 4)
    have hcd_le : c_d ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    set C_δ : ℝ := sphericalBetaConst p d * (‖v‖ ^ 2 + δ + σ ^ 2) ^ q
    have hinner_ge : ∀ u ∈ Icc s₁ s₂', C_δ ≤ ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v p δ)
          (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E' := by
      intro u hu
      have hu_nn : 0 ≤ u := hs₁.trans hu.1
      have harg_pos : ∀ θ' : sphere (0 : E') 1,
          0 < σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫ := fun θ' ↦ by
        nlinarith [hu.2, (abs_le.mp (abs_inner_sphere_le_one θ' e')).1]
      let arg : sphere (0 : E') 1 → ℝ := fun θ' ↦
        ‖v‖ ^ 2 + δ + c_d * (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
      have harg_ge_δ : ∀ θ' : sphere (0 : E') 1, δ ≤ arg θ' := fun θ' ↦ by
        have h1 : 0 ≤ c_d * (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) :=
          mul_nonneg (by dsimp [c_d]; positivity) (harg_pos θ').le
        dsimp [arg]; linarith [sq_nonneg ‖v‖]
      have harg_cont : Continuous arg := by unfold arg; fun_prop
      have hpow_cont : Continuous fun θ' : sphere (0 : E') 1 ↦ (arg θ') ^ q :=
        harg_cont.rpow_const fun θ' ↦ Or.inl (hδ.trans_le (harg_ge_δ θ')).ne'
      have hjensen := (convexOn_rpow_Ici_of_nonpos hq hδ).map_integral_le
        (continuousOn_id.rpow_const fun y hy ↦ Or.inl (hδ.trans_le (mem_Ici.mp hy)).ne')
        isClosed_Ici (ae_of_all _ harg_ge_δ)
        (integrable_uniformSphereMeasure_of_continuous harg_cont)
        (integrable_uniformSphereMeasure_of_continuous hpow_cont)
      have harg_mean : ∫ θ' : sphere (0 : E') 1, arg θ' ∂uniformSphereMeasure E' =
          ‖v‖ ^ 2 + δ + c_d * σ ^ 2 := by
        have hlin : arg = fun θ' : sphere (0 : E') 1 ↦
            (‖v‖ ^ 2 + δ + c_d * σ ^ 2) + (c_d * (2 * u)) * ⟪(e' : E'), (θ' : E')⟫ := by
          ext θ'; dsimp [arg]; rw [real_inner_comm (θ' : E') (e' : E')]; ring
        have hin_int := integrable_uniformSphereMeasure_of_continuous
          (by fun_prop : Continuous fun θ' : sphere (0 : E') 1 ↦ ⟪(e' : E'), (θ' : E')⟫)
        rw [hlin, integral_add (integrable_const _) (hin_int.const_mul _), integral_const,
          probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_inner_uniformSphereMeasure_eq_zero, mul_zero, add_zero]
      rw [harg_mean] at hjensen
      have hrpow_le : (‖v‖ ^ 2 + δ + σ ^ 2) ^ q ≤
          ∫ θ' : sphere (0 : E') 1, (arg θ') ^ q ∂uniformSphereMeasure E' :=
        (Real.rpow_le_rpow_of_nonpos (by dsimp [c_d]; positivity)
          (by linarith [mul_le_mul_of_nonneg_right hcd_le (sq_nonneg σ)]) hq).trans hjensen
      calc C_δ
          ≤ sphericalBetaConst p d *
              ∫ θ' : sphere (0 : E') 1, (arg θ') ^ q ∂uniformSphereMeasure E' :=
            mul_le_mul_of_nonneg_left hrpow_le (sphericalBetaConst_nonneg hd hp2)
        _ = ∫ θ' : sphere (0 : E') 1, sphericalBetaConst p d * (arg θ') ^ q
              ∂uniformSphereMeasure E' := (integral_const_mul _ _).symm
        _ ≤ ∫ θ' : sphere (0 : E') 1,
              iteratedDeriv 2 (shiftedSphereRegMoment v p δ)
                (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E' :=
            integral_mono ((integrable_uniformSphereMeasure_of_continuous hpow_cont).const_mul _)
              (hint_inner u hu) fun θ' ↦ by
                simpa only [sphericalBetaConst_def, arg, c_d, q] using
                  le_iteratedDeriv_two_shiftedSphereRegMoment_of_le_four hd v hp2 hp4 hδ
                    (harg_pos θ')
    rw [mul_assoc (2 / (d : ℝ)) C_δ, ← intervalIntegral_two_mul_const s₁ s₂' C_δ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact intervalIntegral.integral_mono_on hs₁_le
      (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable s₁ s₂')
      hint_outer fun u hu ↦ mul_le_mul_of_nonneg_left (hinner_ge u hu)
        (mul_nonneg zero_le_two (hs₁.trans hu.1))
  have hlhs_lim : Tendsto
      (fun δ : ℝ ↦ (2 / (d : ℝ)) * (sphericalBetaConst p d * (‖v‖ ^ 2 + δ + σ ^ 2) ^ q) *
        (s₂' ^ 2 - s₁ ^ 2))
      (𝓝[>] 0) (𝓝 (K * (s₂' ^ 2 - s₁ ^ 2))) := by
    have hcont : ContinuousAt
        (fun δ : ℝ ↦ (2 / (d : ℝ)) * (sphericalBetaConst p d * (‖v‖ ^ 2 + δ + σ ^ 2) ^ q) *
          (s₂' ^ 2 - s₁ ^ 2)) 0 :=
      (continuousAt_const.mul (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id |>.add continuousAt_const).rpow_const
          (Or.inl (show (0 : ℝ) < ‖v‖ ^ 2 + 0 + σ ^ 2 by positivity).ne')))).mul
        continuousAt_const
    simpa only [add_zero, K] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_lim :=
    (tendsto_integral_shiftedSphereRegMoment_two_sphere_nhdsGT_zero e v p (by linarith) σ s₂').sub
    (tendsto_integral_shiftedSphereRegMoment_two_sphere_nhdsGT_zero e v p (by linarith) σ s₁)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.eventually_of_mem self_mem_nhdsWithin hreg_bound)

end SubquarticLocal

/-! ### 4. Local Robin Hood Deficit: Superquartic Regime ($p > 4$) -/

section SuperquarticLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma regBiharmonic_pt_le {p δ : ℝ} (hp4 : 4 < p) (hδ : δ ∈ Ioo (0 : ℝ) 1) (y : E) :
    ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤ (‖y‖ ^ 2 + 1) ^ ((p - 4) / 2) := by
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
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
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
          ≤ ‖y‖ ^ 4 * (‖y‖ ^ 2) ^ ((p - 8) / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (‖y‖ ^ 2) ^ ((p - 4) / 2) := h2
        _ ≤ (‖y‖ ^ 2 + 1) ^ ((p - 4) / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)

private lemma regBiharmonicBallIntegral_le (v : E) {p δ w W : ℝ}
    (hp4 : 4 < p) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : w ≤ W) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt w) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
          ∂uniformBallMeasure (0 : E) 1 ≤
      ((‖v‖ + Real.sqrt W) ^ 2 + 1) ^ ((p - 4) / 2) := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  set B : ℝ := ((‖v‖ + Real.sqrt W) ^ 2 + 1) ^ ((p - 4) / 2)
  have hL_cont : Continuous fun y : E ↦ ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) :=
    (continuous_norm.pow 4).mul (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ.1).ne')
  have hcont_r : Continuous fun r : ℝ ↦ r ^ (finrank ℝ E + 1) *
      ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ 4 *
        (‖v + (r * Real.sqrt w) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1 :=
    (continuous_id.pow (finrank ℝ E + 1)).mul
      ((continuous_ball_shift_mul_sqrt hL_cont v).comp (continuous_id.prodMk continuous_const))
  calc ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
          ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ 4 *
            (‖v + (r * Real.sqrt w) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1
      ≤ ∫ _ in Ioo (0 : ℝ) 1, B := by
        refine setIntegral_mono_on
          (hcont_r.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioo fun r hr ↦ ?_
        have hnn : 0 ≤ ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ 4 *
            (‖v + (r * Real.sqrt w) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1 :=
          integral_nonneg fun x ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _)
        have hin_le : ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ 4 *
            (‖v + (r * Real.sqrt w) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1 ≤
            B := by
          calc _ ≤ ∫ _, B ∂uniformBallMeasure (0 : E) 1 := by
                refine integral_mono_ae
                  (integrable_uniformBallMeasure_of_continuous
                    (hL_cont.comp (continuous_const.add (continuous_const.smul continuous_id))))
                  (integrable_const B) ?_
                filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
                have hx1 : ‖x‖ ≤ 1 := by simpa using hx
                have hnorm_le : ‖v + (r * Real.sqrt w) • x‖ ≤ ‖v‖ + Real.sqrt W := by
                  calc ‖v + (r * Real.sqrt w) • x‖
                      ≤ ‖v‖ + ‖(r * Real.sqrt w) • x‖ := norm_add_le _ _
                    _ = ‖v‖ + r * Real.sqrt w * ‖x‖ := by
                        rw [norm_smul,
                          Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.sqrt_nonneg _))]
                    _ ≤ ‖v‖ + 1 * Real.sqrt W * 1 := by gcongr; exact hr.2.le
                    _ = ‖v‖ + Real.sqrt W := by ring
                exact (regBiharmonic_pt_le hp4 hδ _).trans (Real.rpow_le_rpow (by positivity)
                  (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2]) (by linarith))
            _ = B := by simp [probReal_univ]
        calc r ^ (finrank ℝ E + 1) * _ ≤ 1 * B :=
              mul_le_mul (pow_le_one₀ hr.1.le hr.2.le) hin_le hnn zero_le_one
          _ = B := one_mul B
    _ = B := by simp

private lemma biharmonicBallIntegral_ge_of_le (hd : 2 ≤ finrank ℝ E) (v : E) {p σ w : ℝ}
    (hp4 : 4 < p) (hσ : 0 < σ) (hw : σ ^ 2 ≤ w) :
    ((finrank ℝ E : ℝ) / ((p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4))) *
        (∫ ξ : sphere (0 : E) 1, ‖v + σ • (ξ : E)‖ ^ (p - 4) ∂uniformSphereMeasure E) ≤
      ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hq : 0 ≤ p - 4 := by linarith
  have : IsProbabilityMeasure (betaMeasure (d : ℝ) 1) := isProbabilityMeasureBeta hd_pos one_pos
  set M_σ : ℝ := ∫ ξ : sphere (0 : E) 1, ‖v + σ • (ξ : E)‖ ^ (p - 4) ∂uniformSphereMeasure E
  have hM_eq : M_σ = shiftedSphereMoment v (p - 4) (σ ^ 2) := by
    rw [shiftedSphereMoment_def, Real.sqrt_sq hσ.le]
  have hbeta_mom : ∫ s : ℝ, s ^ (p - 4) ∂betaMeasure (d : ℝ) 1 = (d : ℝ) / (p + (d : ℝ) - 4) := by
    have h1 := integral_rpow_mul_one_sub_rpow_betaMeasure (α := (d : ℝ)) (β := 1) (q := p - 4)
      (s := 0) hd_pos one_pos (by linarith) (by norm_num)
    simp only [Real.rpow_zero, mul_one, add_zero] at h1
    rw [h1, beta, beta, Real.Gamma_one, mul_one, mul_one,
      Real.Gamma_add_one (by linarith : (d : ℝ) + (p - 4) ≠ 0),
      Real.Gamma_add_one hd_pos.ne', show (d : ℝ) + (p - 4) = p + (d : ℝ) - 4 by ring]
    have hG1 : Real.Gamma (p + (d : ℝ) - 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
    field_simp [hG1, hG2, (show p + (d : ℝ) - 4 ≠ 0 by linarith), hd_pos.ne']
  have hbeta_int : Integrable (fun s : ℝ ↦ s ^ (p - 4)) (betaMeasure (d : ℝ) 1) := by
    simpa only [Real.rpow_zero, mul_one] using
      (integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (α := (d : ℝ)) (β := 1) (q := p - 4)
        (s := 0) hd_pos one_pos).mpr ⟨by linarith, by norm_num⟩
  have hball_ge : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (p - 4) * ((d : ℝ) / (p + (d : ℝ) - 4)) * M_σ ≤
      ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 := by
    intro r hr
    have hmeas_smul : Measurable (fun q : sphere (0 : E) 1 × ℝ ↦ q.2 • (q.1 : E)) :=
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
    have hmeas_f : AEStronglyMeasurable (fun x : E ↦ ‖v + (r * Real.sqrt w) • x‖ ^ (p - 4))
        (((uniformSphereMeasure E).prod (betaMeasure (d : ℝ) 1)).map
          (fun q : sphere (0 : E) 1 × ℝ ↦ q.2 • (q.1 : E))) :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
        (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable
    rw [← map_smul_prod_uniformSphereMeasure_betaMeasure (E := E),
      integral_map hmeas_smul.aemeasurable hmeas_f]
    let G : sphere (0 : E) 1 × ℝ → ℝ := fun q ↦ ‖v + (r * q.2 * Real.sqrt w) • (q.1 : E)‖ ^ (p - 4)
    have hG_eq : (fun q : sphere (0 : E) 1 × ℝ ↦
        ‖v + (r * Real.sqrt w) • q.2 • (q.1 : E)‖ ^ (p - 4)) = G := by
      funext q; dsimp [G]
      rw [smul_smul, show r * Real.sqrt w * q.2 = r * q.2 * Real.sqrt w by ring]
    simp_rw [hG_eq]
    have hG_int : Integrable G ((uniformSphereMeasure E).prod (betaMeasure (d : ℝ) 1)) := by
      have hcont : Continuous G :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
          (continuous_const.add (((continuous_const.mul continuous_snd).mul continuous_const).smul
            (continuous_subtype_val.comp continuous_fst)))
      obtain ⟨B, hB⟩ := ((isCompact_univ : IsCompact (Set.univ : Set (sphere (0 : E) 1))).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.of_bound hcont.aestronglyMeasurable B ?_
      have hae_prod : ∀ᵐ q ∂(uniformSphereMeasure E).prod (betaMeasure (d : ℝ) 1),
          q ∈ (Set.univ : Set (sphere (0 : E) 1)) ×ˢ Icc (0 : ℝ) 1 := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod measurableSet_Icc)]
        exact ae_of_all _ fun u ↦ (ae_mem_Ioo_betaMeasure (d : ℝ) 1).mono fun s hs ↦
          ⟨mem_univ u, hs.1.le, hs.2.le⟩
      filter_upwards [hae_prod] with q hq_mem; exact hB q hq_mem
    rw [integral_prod_symm _ hG_int]
    have hslice : ∀ᵐ s ∂betaMeasure (d : ℝ) 1, (r ^ (p - 4) * M_σ) * s ^ (p - 4) ≤
        ∫ u : sphere (0 : E) 1, G (u, s) ∂uniformSphereMeasure E := by
      filter_upwards [ae_mem_Ioo_betaMeasure (d : ℝ) 1] with s hs
      have hrs_pos : 0 < r * s := mul_pos hr.1 hs.1
      have hrs_le1 : r * s ≤ 1 := by nlinarith [hr.1, hr.2, hs.1, hs.2]
      have hsq_eq : ∫ u : sphere (0 : E) 1, G (u, s) ∂uniformSphereMeasure E =
          shiftedSphereMoment v (p - 4) ((r * s * Real.sqrt w) ^ 2) := by
        rw [shiftedSphereMoment_def, Real.sqrt_sq (mul_nonneg hrs_pos.le (Real.sqrt_nonneg w))]
      have hrad_le : (r * s * σ) ^ 2 ≤ (r * s * Real.sqrt w) ^ 2 := by
        have hσw : σ ≤ Real.sqrt w := by rw [← Real.sqrt_sq hσ.le]; exact Real.sqrt_le_sqrt hw
        exact pow_le_pow_left₀ (mul_nonneg hrs_pos.le hσ.le)
          (mul_le_mul_of_nonneg_left hσw hrs_pos.le) 2
      have hscale : shiftedSphereMoment v (p - 4) ((r * s * σ) ^ 2) =
          (r * s) ^ (p - 4) * shiftedSphereMoment ((r * s)⁻¹ • v) (p - 4) (σ ^ 2) := by
        rw [shiftedSphereMoment_def, shiftedSphereMoment_def,
          Real.sqrt_sq (mul_nonneg hrs_pos.le hσ.le), Real.sqrt_sq hσ.le, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hvec : v + (r * s * σ) • (u : E) = (r * s) • ((r * s)⁻¹ • v + σ • (u : E)) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hrs_pos.ne', one_smul, smul_smul]
        rw [hvec, norm_smul, Real.norm_of_nonneg hrs_pos.le,
          Real.mul_rpow hrs_pos.le (norm_nonneg _)]
      have hnorm_le : ‖v‖ ≤ ‖(r * s)⁻¹ • v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrs_pos.le)]
        simpa using mul_le_mul_of_nonneg_right ((one_le_inv₀ hrs_pos).mpr hrs_le1) (norm_nonneg v)
      calc (r ^ (p - 4) * M_σ) * s ^ (p - 4)
          = (r * s) ^ (p - 4) * shiftedSphereMoment v (p - 4) (σ ^ 2) := by
            rw [Real.mul_rpow hr.1.le hs.1.le, hM_eq]; ring
        _ ≤ (r * s) ^ (p - 4) * shiftedSphereMoment ((r * s)⁻¹ • v) (p - 4) (σ ^ 2) :=
            mul_le_mul_of_nonneg_left (shiftedSphereMoment_le_shiftedSphereMoment_of_norm_le hd
              hnorm_le hq (sq_nonneg σ) le_rfl) (Real.rpow_nonneg hrs_pos.le _)
        _ = shiftedSphereMoment v (p - 4) ((r * s * σ) ^ 2) := hscale.symm
        _ ≤ shiftedSphereMoment v (p - 4) ((r * s * Real.sqrt w) ^ 2) :=
            monotoneOn_shiftedSphereMoment hd v hq (mem_Ici.mpr (sq_nonneg _))
              (mem_Ici.mpr (sq_nonneg _)) hrad_le
        _ = ∫ u : sphere (0 : E) 1, G (u, s) ∂uniformSphereMeasure E := hsq_eq.symm
    calc r ^ (p - 4) * ((d : ℝ) / (p + (d : ℝ) - 4)) * M_σ
        = ∫ s : ℝ, (r ^ (p - 4) * M_σ) * s ^ (p - 4) ∂betaMeasure (d : ℝ) 1 := by
          rw [integral_const_mul, hbeta_mom]; ring
      _ ≤ ∫ s : ℝ, (∫ u : sphere (0 : E) 1, G (u, s) ∂uniformSphereMeasure E)
            ∂betaMeasure (d : ℝ) 1 :=
          integral_mono_ae (hbeta_int.const_mul _) hG_int.integral_prod_right hslice
  have hr_int : ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * r ^ (p - 4) = 1 / (p + (d : ℝ) - 2) := by
    have hcongr : ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * r ^ (p - 4) =
        ∫ r in Ioo (0 : ℝ) 1, r ^ (p + (d : ℝ) - 3) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [← Real.rpow_natCast r (d + 1), ← Real.rpow_add hr.1]; congr 1; push_cast; ring
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p + (d : ℝ) - 3)),
      Real.one_rpow, Real.zero_rpow (by linarith : p + (d : ℝ) - 3 + 1 ≠ 0), sub_zero]
    congr 1; ring
  have hcont_rhs : Continuous fun r : ℝ ↦ r ^ (d + 1) *
      ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 := by
    have hf : Continuous fun y : E ↦ ‖y‖ ^ (p - 4) := continuous_norm.rpow_const fun _ ↦ Or.inr hq
    exact (continuous_id.pow (d + 1)).mul
      ((continuous_ball_shift_mul_sqrt hf v).comp (continuous_id.prodMk continuous_const))
  have hcont_lhs : Continuous fun r : ℝ ↦
      (r ^ (d + 1) * r ^ (p - 4)) * (((d : ℝ) / (p + (d : ℝ) - 4)) * M_σ) :=
    ((continuous_id.pow (d + 1)).mul (continuous_id.rpow_const fun _ ↦ Or.inr hq)).mul
      continuous_const
  calc ((d : ℝ) / ((p + (d : ℝ) - 2) * (p + (d : ℝ) - 4))) * M_σ
      = (∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * r ^ (p - 4)) *
          (((d : ℝ) / (p + (d : ℝ) - 4)) * M_σ) := by
        rw [hr_int]
        field_simp [(show p + (d : ℝ) - 2 ≠ 0 by linarith), (show p + (d : ℝ) - 4 ≠ 0 by linarith)]
    _ = ∫ r in Ioo (0 : ℝ) 1,
          (r ^ (d + 1) * r ^ (p - 4)) * (((d : ℝ) / (p + (d : ℝ) - 4)) * M_σ) :=
        (integral_mul_const _ _).symm
    _ ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
          ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 := by
        refine setIntegral_mono_on
          (hcont_lhs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (hcont_rhs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          measurableSet_Ioo fun r hr ↦ ?_
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (hball_ge r hr) (pow_nonneg hr.1.le (d + 1))

/-- **Lemma 6 (`\label{lm:diag-local}`, superquartic regime $p > 4$):**
for $d \ge 2$, $p > 4$, $a_1 \ge b_1 \ge b_2 \ge a_2 \ge 0$ with
$a_1^2 + a_2^2 = b_1^2 + b_2^2 = \sigma^2$ ($\sigma > 0$), and every shift $v \in E$,
$\mathbb{E}\|b_1 \xi_1 + b_2 \xi_2 + v\|^p - \mathbb{E}\|a_1 \xi_1 + a_2 \xi_2 + v\|^p \ge
\frac{1}{d}(a_1^4 + a_2^4 - b_1^4 - b_2^4)\,\frac{p(p-2)}{8}\,\mathbb{E}\|v + \sigma \xi\|^{p-4}$.
-/
theorem two_sphere_robinHood_deficit_ge_of_four_lt (hd : 2 ≤ finrank ℝ E)
    {p a₁ a₂ b₁ b₂ σ : ℝ} (hp4 : 4 < p)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) (hσ : 0 < σ)
    (v : E) :
    (1 / (finrank ℝ E : ℝ)) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) *
        ((p * (p - 2) / 8) *
          ∫ ξ : sphere (0 : E) 1, ‖v + σ • (ξ : E)‖ ^ (p - 4) ∂uniformSphereMeasure E) ≤
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) -
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  let e : sphere (0 : E) 1 := ⟨x0, hx0⟩
  let E' := EuclideanSpace ℝ (Fin (d + 2))
  have hE' : finrank ℝ E' = d + 2 := finrank_euclideanSpace_fin
  have hd' : 2 ≤ finrank ℝ E' := by omega
  have : Nontrivial E' := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x0', hx0'⟩ := (NormedSpace.sphere_nonempty (E := E') (x := 0) (r := 1)).mpr zero_le_one
  let e' : sphere (0 : E') 1 := ⟨x0', hx0'⟩
  set M_σ : ℝ := ∫ ξ : sphere (0 : E) 1, ‖v + σ • (ξ : E)‖ ^ (p - 4) ∂uniformSphereMeasure E
  set K : ℝ := (1 / (d : ℝ)) * (p * (p - 2) / 4) * M_σ
  rw [show (1 / (d : ℝ)) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) * ((p * (p - 2) / 8) * M_σ) =
      K * ((1 / 2) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4)) by dsimp [K]; ring]
  refine two_sphere_deficit_of_lt_half hd e (by linarith) ha₁ hb hb₂ ha₂ ha_sq hb_sq v
    fun s₂' hs₁_le hs₂'_lt ↦ ?_
  set s₁ := a₁ * a₂
  have hs₁ : 0 ≤ s₁ := mul_nonneg (by linarith) ha₂
  set C₀ : ℝ := p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4)
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  let H : ℝ → ℝ → ℝ := fun δ w ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
    ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ 4 *
      (‖v + (r * Real.sqrt w) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1
  let H₀ : ℝ → ℝ := fun w ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
    ∫ x, ‖v + (r * Real.sqrt w) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1
  have hH_cont : ∀ δ > 0, Continuous (H δ) := fun δ hδ ↦
    continuous_biharmonicBallIntegral ((continuous_norm.pow 4).mul
      (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ).ne')) v
  have hH₀_cont : Continuous H₀ :=
    continuous_biharmonicBallIntegral (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)) v
  have hH_nn : ∀ δ > 0, ∀ w : ℝ, 0 ≤ H δ w := fun δ hδ w ↦
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (pow_nonneg hr.1.le _) (integral_nonneg fun x ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.le) _))
  set B : ℝ := ((‖v‖ + Real.sqrt (2 * σ ^ 2)) ^ 2 + 1) ^ ((p - 4) / 2)
  have harg_le : ∀ u ∈ Icc s₁ s₂', ∀ θ' : sphere (0 : E') 1,
      σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫ ≤ 2 * σ ^ 2 := fun u hu θ' ↦ by
    have hu_nn : 0 ≤ u := hs₁.trans hu.1
    nlinarith [hu.2, (abs_le.mp (abs_inner_sphere_le_one θ' e')).2]
  have hstep_delta : ∀ δ ∈ Ioo (0 : ℝ) 1,
      (2 / (d : ℝ)) * (C₀ / (4 * (d : ℝ))) *
        ∫ u in s₁..s₂', (2 * u) *
          ∫ θ' : sphere (0 : E') 1, H δ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
            ∂uniformSphereMeasure E' ≤
      (∫ θ : sphere (0 : E) 1,
          shiftedSphereRegMoment v p δ (σ ^ 2 + 2 * s₂' * ⟪(θ : E), (e : E)⟫)
            ∂uniformSphereMeasure E) -
      (∫ θ : sphere (0 : E) 1,
          shiftedSphereRegMoment v p δ (σ ^ 2 + 2 * s₁ * ⟪(θ : E), (e : E)⟫)
            ∂uniformSphereMeasure E) := by
    intro δ hδ
    rw [sub_integral_shiftedSphereRegMoment_two_sphere_eq hd rfl hE' e e' v p hδ.1
      hs₁ hs₁_le hs₂'_lt, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨hint_inner, hint_outer⟩ :=
      intervalIntegrable_iteratedDeriv_two_two_sphere e' v p hδ.1 hs₁ hs₁_le hs₂'_lt
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs₁_le
      ((continuous_const.mul ((continuous_const.mul continuous_id).mul
        (continuous_sphere_inner_param (hH_cont δ hδ.1) e' σ))).intervalIntegrable s₁ s₂')
      hint_outer fun u hu ↦ ?_
    rw [← mul_assoc, mul_comm (C₀ / (4 * (d : ℝ))) (2 * u), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (hs₁.trans hu.1))
    rw [← integral_const_mul]
    refine integral_mono
      ((integrable_uniformSphereMeasure_of_continuous
        ((hH_cont δ hδ.1).comp (by fun_prop))).const_mul _)
      (hint_inner u hu) fun θ' ↦ ?_
    have hw_pos : 0 < σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫ := by
      have hu_nn : 0 ≤ u := hs₁.trans hu.1
      nlinarith [hu.2, (abs_le.mp (abs_inner_sphere_le_one θ' e')).1]
    exact le_iteratedDeriv_two_shiftedSphereRegMoment_of_four_le hd v hp4.le hδ.1 hw_pos
  have hθ_lim : ∀ u ∈ Icc s₁ s₂',
      Tendsto (fun δ : ℝ ↦ ∫ θ' : sphere (0 : E') 1,
          H δ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E')
        (𝓝[>] 0)
        (𝓝 (∫ θ' : sphere (0 : E') 1,
          H₀ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E')) := fun u hu ↦
    tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ((hH_cont δ hδ.1).comp (by fun_prop)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ ae_of_all _ fun θ' ↦ by
        rw [Real.norm_of_nonneg (hH_nn δ hδ.1 _)]
        exact regBiharmonicBallIntegral_le v hp4 hδ (harg_le u hu θ'))
      (integrable_const B)
      (ae_of_all _ fun θ' ↦ tendsto_biharmonicBallIntegral_nhdsGT_zero v hp4 _)
  have hu_lim : Tendsto
      (fun δ : ℝ ↦ (2 / (d : ℝ)) * (C₀ / (4 * (d : ℝ))) *
        ∫ u in s₁..s₂', (2 * u) *
          ∫ θ' : sphere (0 : E') 1, H δ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
            ∂uniformSphereMeasure E')
      (𝓝[>] 0)
      (𝓝 ((2 / (d : ℝ)) * (C₀ / (4 * (d : ℝ))) *
        ∫ u in s₁..s₂', (2 * u) *
          ∫ θ' : sphere (0 : E') 1, H₀ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
            ∂uniformSphereMeasure E')) := by
    simp_rw [intervalIntegral.integral_of_le hs₁_le]
    refine (tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (2 * s₂') * B)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ((continuous_const.mul continuous_id).mul
          (continuous_sphere_inner_param (hH_cont δ hδ.1) e' σ)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          change ‖(2 * u) * ∫ θ' : sphere (0 : E') 1,
              H δ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E'‖ ≤
            2 * s₂' * B
          have hu_nn : 0 ≤ u := hs₁.trans hu.1.le
          have hnn : 0 ≤ ∫ θ' : sphere (0 : E') 1,
              H δ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E' :=
            integral_nonneg fun θ' ↦ hH_nn δ hδ.1 _
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hu_nn) hnn)]
          have hle_B : ∫ θ' : sphere (0 : E') 1,
              H δ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E' ≤ B := by
            calc _ ≤ ∫ _ : sphere (0 : E') 1, B ∂uniformSphereMeasure E' :=
                  integral_mono (integrable_uniformSphereMeasure_of_continuous
                      ((hH_cont δ hδ.1).comp (by fun_prop))) (integrable_const B)
                    fun θ' ↦ regBiharmonicBallIntegral_le v hp4 hδ (harg_le u ⟨hu.1.le, hu.2⟩ θ')
              _ = B := by simp [probReal_univ]
          exact mul_le_mul (by linarith [hu.2]) hle_B hnn (by linarith))
      (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        (hθ_lim u ⟨hu.1.le, hu.2⟩).const_mul (2 * u))).const_mul _
  have hrhs_lim :=
    (tendsto_integral_shiftedSphereRegMoment_two_sphere_nhdsGT_zero e v p (by linarith) σ s₂').sub
    (tendsto_integral_shiftedSphereRegMoment_two_sphere_nhdsGT_zero e v p (by linarith) σ s₁)
  have hlim_le := le_of_tendsto_of_tendsto hu_lim hrhs_lim
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) hstep_delta)
  let Spos : Set (sphere (0 : E') 1) := {θ' | 0 < ⟪(e' : E'), (θ' : E')⟫}
  set c_ball : ℝ := (d : ℝ) / ((p + (d : ℝ) - 2) * (p + (d : ℝ) - 4))
  have hH₀_hemi : ∀ u ∈ Icc s₁ s₂', (1 / 2) * (c_ball * M_σ) ≤
      ∫ θ' : sphere (0 : E') 1, H₀ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
        ∂uniformSphereMeasure E' := by
    intro u hu
    have hu_nn : 0 ≤ u := hs₁.trans hu.1
    have hH₀_int : Integrable
        (fun θ' : sphere (0 : E') 1 ↦ H₀ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫))
        (uniformSphereMeasure E') :=
      integrable_uniformSphereMeasure_of_continuous (hH₀_cont.comp (by fun_prop))
    calc (1 / 2) * (c_ball * M_σ)
        = (uniformSphereMeasure E').real Spos * (c_ball * M_σ) := by
          rw [measureReal_pos_inner_uniformSphereMeasure hd' (norm_eq_of_mem_sphere e')]
      _ = ∫ _ in Spos, c_ball * M_σ ∂uniformSphereMeasure E' := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ θ' in Spos, H₀ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) ∂uniformSphereMeasure E' := by
          have hSpos_meas : MeasurableSet Spos :=
            measurableSet_Ioi.preimage
              (by fun_prop : Measurable fun θ' : sphere (0 : E') 1 ↦ ⟪(e' : E'), (θ' : E')⟫)
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hH₀_int.integrableOn
            hSpos_meas fun θ' hθ' ↦ ?_
          have hpos_in : 0 < ⟪(θ' : E'), (e' : E')⟫ := by rw [real_inner_comm]; exact hθ'
          exact biharmonicBallIntegral_ge_of_le hd v hp4 hσ (by nlinarith)
      _ ≤ ∫ θ' : sphere (0 : E') 1, H₀ (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
            ∂uniformSphereMeasure E' :=
          setIntegral_le_integral hH₀_int (ae_of_all _ fun _ ↦
            setIntegral_nonneg measurableSet_Ioo fun r hr ↦
              mul_nonneg (pow_nonneg hr.1.le _)
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
  have hconst_eq : K = (2 / (d : ℝ)) * (C₀ / (4 * (d : ℝ))) * ((1 / 2) * (c_ball * M_σ)) := by
    dsimp [K, C₀, c_ball]
    field_simp [(show (d : ℝ) ≠ 0 by linarith), (show p + (d : ℝ) - 2 ≠ 0 by linarith),
      (show p + (d : ℝ) - 4 ≠ 0 by linarith)]
  refine le_trans ?_ hlim_le
  rw [hconst_eq, mul_assoc ((2 / (d : ℝ)) * (C₀ / (4 * (d : ℝ)))),
    ← intervalIntegral_two_mul_const s₁ s₂' ((1 / 2) * (c_ball * M_σ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_on hs₁_le
    (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable s₁ s₂')
    (((continuous_const.mul continuous_id).mul
      (continuous_sphere_inner_param hH₀_cont e' σ)).intervalIntegrable s₁ s₂')
    fun u hu ↦ mul_le_mul_of_nonneg_left (hH₀_hemi u hu) (mul_nonneg zero_le_two (hs₁.trans hu.1))

end SuperquarticLocal

/-! ### 5. Unified Lemma 6 and Probabilistic Formulation -/

section UnifiedLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 6 (`\label{lm:diag-local}`, unified):**
for $d \ge 2$, $p \ge 2$, $a_1 \ge b_1 \ge b_2 \ge a_2 \ge 0$ with
$a_1^2 + a_2^2 = b_1^2 + b_2^2 = \sigma^2$ ($\sigma > 0$), and every shift $v \in E$,
$\mathbb{E}\|b_1 \xi_1 + b_2 \xi_2 + v\|^p - \mathbb{E}\|a_1 \xi_1 + a_2 \xi_2 + v\|^p \ge
\frac{1}{d}(a_1^4 + a_2^4 - b_1^4 - b_2^4) \cdot
\begin{cases} \beta_{p,d} (\|v\|^2 + \sigma^2)^{(p - 4)/2}, & 2 \le p \le 4, \\
\frac{p(p - 2)}{8} \mathbb{E}\|v + \sigma \xi\|^{p - 4}, & p > 4. \end{cases}$ -/
theorem two_sphere_robinHood_deficit_ge (hd : 2 ≤ finrank ℝ E)
    {p a₁ a₂ b₁ b₂ σ : ℝ} (hp2 : 2 ≤ p)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) (hσ : 0 < σ)
    (v : E) :
    (1 / (finrank ℝ E : ℝ)) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) *
        (if p ≤ 4 then sphericalBetaConst p (finrank ℝ E) * (‖v‖ ^ 2 + σ ^ 2) ^ ((p - 4) / 2)
         else (p * (p - 2) / 8) *
           ∫ ξ : sphere (0 : E) 1, ‖v + σ • (ξ : E)‖ ^ (p - 4) ∂uniformSphereMeasure E) ≤
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) -
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) := by
  rcases le_or_gt p 4 with hp4 | hp4
  · simp only [hp4, ↓reduceIte]
    exact two_sphere_robinHood_deficit_ge_of_le_four hd hp2 hp4 ha₁ hb hb₂ ha₂ ha_sq hb_sq hσ v
  · simp only [not_le.mpr hp4, ↓reduceIte]
    exact two_sphere_robinHood_deficit_ge_of_four_lt hd hp4 ha₁ hb hb₂ ha₂ ha_sq hb_sq hσ v

/-- **Lemma 6 (`\label{lm:diag-local}`, probabilistic `IndepFun` / `HasLaw` form):**
for independent random vectors $\xi_1, \xi_2$ and a random vector $\xi$ each distributed as
`uniformSphereMeasure E` under $P$ ($\dim E = d \ge 2$), $p \ge 2$,
$a_1 \ge b_1 \ge b_2 \ge a_2 \ge 0$ with $a_1^2 + a_2^2 = b_1^2 + b_2^2 = \sigma^2$ ($\sigma > 0$),
and every $v \in E$,
$\mathbb{E}\|b_1 \xi_1 + b_2 \xi_2 + v\|^p - \mathbb{E}\|a_1 \xi_1 + a_2 \xi_2 + v\|^p \ge
\frac{1}{d}(a_1^4 + a_2^4 - b_1^4 - b_2^4) \cdot
\begin{cases} \beta_{p,d} (\|v\|^2 + \sigma^2)^{(p - 4)/2}, & 2 \le p \le 4, \\
\frac{p(p - 2)}{8} \mathbb{E}\|v + \sigma \xi\|^{p - 4}, & p > 4. \end{cases}$ -/
theorem hasLaw_two_sphere_robinHood_deficit_ge (hd : 2 ≤ finrank ℝ E)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ₁ ξ₂ ξ : Ω → sphere (0 : E) 1}
    (hξ₁ : HasLaw ξ₁ (uniformSphereMeasure E) P)
    (hξ₂ : HasLaw ξ₂ (uniformSphereMeasure E) P)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hξ : HasLaw ξ (uniformSphereMeasure E) P)
    {p a₁ a₂ b₁ b₂ σ : ℝ} (hp2 : 2 ≤ p)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) (hσ : 0 < σ)
    (v : E) :
    (1 / (finrank ℝ E : ℝ)) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) *
        (if p ≤ 4 then sphericalBetaConst p (finrank ℝ E) * (‖v‖ ^ 2 + σ ^ 2) ^ ((p - 4) / 2)
         else (p * (p - 2) / 8) * ∫ ω, ‖v + σ • (ξ ω : E)‖ ^ (p - 4) ∂P) ≤
      (∫ ω, ‖b₁ • (ξ₁ ω : E) + b₂ • (ξ₂ ω : E) + v‖ ^ p ∂P) -
      (∫ ω, ‖a₁ • (ξ₁ ω : E) + a₂ • (ξ₂ ω : E) + v‖ ^ p ∂P) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ₁ : SigmaFinite (P.map ξ₁) := by rw [hξ₁.map_eq]; infer_instance
  have hσ₂ : SigmaFinite (P.map ξ₂) := by rw [hξ₂.map_eq]; infer_instance
  have hmap : P.map (fun ω ↦ (ξ₁ ω, ξ₂ ω)) =
      (uniformSphereMeasure E).prod (uniformSphereMeasure E) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hξ₁.aemeasurable hξ₂.aemeasurable hσ₁ hσ₂).mp
      hindep, hξ₁.map_eq, hξ₂.map_eq]
  have hp0 : 0 ≤ p := by linarith
  have hpair : ∀ c₁ c₂ : ℝ,
      ∫ ω, ‖c₁ • (ξ₁ ω : E) + c₂ • (ξ₂ ω : E) + v‖ ^ p ∂P =
        ∫ u₁ : sphere (0 : E) 1, ∫ u₂ : sphere (0 : E) 1,
          ‖c₁ • (u₁ : E) + c₂ • (u₂ : E) + v‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
    intro c₁ c₂
    let F : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ :=
      fun q ↦ ‖c₁ • (q.1 : E) + c₂ • (q.2 : E) + v‖ ^ p
    have hF_cont : Continuous F :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp0).comp
        (((continuous_const.smul (continuous_subtype_val.comp continuous_fst)).add
          (continuous_const.smul (continuous_subtype_val.comp continuous_snd))).add
            continuous_const)
    have hF_int : Integrable F ((uniformSphereMeasure E).prod (uniformSphereMeasure E)) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ ω, ‖c₁ • (ξ₁ ω : E) + c₂ • (ξ₂ ω : E) + v‖ ^ p ∂P
        = ∫ q, F q ∂(P.map (fun ω ↦ (ξ₁ ω, ξ₂ ω))) :=
          (integral_map (hξ₁.aemeasurable.prodMk hξ₂.aemeasurable)
            hF_cont.aestronglyMeasurable).symm
      _ = ∫ q, F q ∂(uniformSphereMeasure E).prod (uniformSphereMeasure E) := by rw [hmap]
      _ = ∫ u₁ : sphere (0 : E) 1, ∫ u₂ : sphere (0 : E) 1, F (u₁, u₂)
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E := integral_prod _ hF_int
  have hsingle : ∫ ω, ‖v + σ • (ξ ω : E)‖ ^ (p - 4) ∂P =
      ∫ u : sphere (0 : E) 1, ‖v + σ • (u : E)‖ ^ (p - 4) ∂uniformSphereMeasure E := by
    have hmeas : AEStronglyMeasurable
        (fun u : sphere (0 : E) 1 ↦ ‖v + σ • (u : E)‖ ^ (p - 4)) (uniformSphereMeasure E) :=
      (((continuous_const.add (continuous_const.smul continuous_subtype_val)).norm).measurable
        |>.pow_const (p - 4)).aestronglyMeasurable
    exact hξ.integral_comp hmeas
  rw [hpair b₁ b₂, hpair a₁ a₂, hsingle]
  exact two_sphere_robinHood_deficit_ge hd hp2 ha₁ hb hb₂ ha₂ ha_sq hb_sq hσ v

end UnifiedLocal

end Papers.arxiv_2506_22040

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2509_14763.SpecialFunctions

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2509_14763.ErfcBounds

/-!
# Complex Special Functions and Stokes Asymptotics for `arXiv:2509.14763`

Entire complex continuations of the anharmonic-oscillator boundary-layer integrals
(`aoComplementaryComplex`, `aoParticularComplex`) together with their first- and third-quadrant
Stokes asymptotics (Section 3.4), and the cut-plane complex exponential integral
(`complexExpIntegral`) together with its differential, logarithmic-singularity, and radial
large-argument properties (Section 5.4).

## Main declarations

- `aoComplementaryComplex`, `aoParticularComplex`: entire complex continuations of `aoComplementary`
  and `aoParticular` solving `3ξ H'(ξ) + H''(ξ) - 3 = 0` on `ℂ` (`aoBoundaryLayerComplex_ode`),
  agreeing with the real integrals on `ℝ` (`aoComplementaryComplex_ofReal`,
  `aoParticularComplex_ofReal`), and satisfying the first- and third-quadrant Stokes asymptotic
  formulas (`tendsto_aoComplementaryComplex_sub_q1`, `tendsto_aoComplementaryComplex_add_q3`,
  `tendsto_aoBoundaryLayerComplex_div_q1`, `tendsto_aoBoundaryLayerComplex_div_q3`).
- `complexExpIntegral`: cut-plane exponential integral `Ei(z) = -e^z ∫₀^∞ e^{-s} / (s - z) ds`
  analytic for `-z ∈ Complex.slitPlane`, satisfying `Ei(conj z) = conj (Ei(z))`
  (`complexExpIntegral_conj`), `d/dz Ei(z) = e^z / z` (`hasDerivAt_complexExpIntegral`),
  radial large-argument asymptotic `Ei(r ζ) / (e^{r ζ} / (r ζ)) → 1`
  (`tendsto_complexExpIntegral_div`), and small-argument logarithmic singularity
  `Ei(r ζ) - log r → L` as `r → 0⁺` (`exists_tendsto_complexExpIntegral_sub_log`).

## Source correspondence

* `DivergentEigenvaluesRevision.tex`:
  - Section 3.4 (`\eqref{ex3H}`, `\eqref{ex3xiplus}`, `\eqref{ex3ximinus}`, lines 755–788):
    `aoComplementaryComplex`, `aoParticularComplex`, `aoBoundaryLayerComplex_ode`,
    `tendsto_aoComplementaryComplex_sub_q1`, `tendsto_aoComplementaryComplex_add_q3`,
    `tendsto_aoBoundaryLayerComplex_div_q1`, `tendsto_aoBoundaryLayerComplex_div_q3`.
  - Section 5.4 (lines 1417–1435): `complexExpIntegral`, `complexExpIntegral_conj`,
    `hasDerivAt_complexExpIntegral`, `tendsto_complexExpIntegral_div`,
    `exists_tendsto_complexExpIntegral_sub_log`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology Real

namespace Papers.arxiv_2509_14763

/-! ### Complex anharmonic boundary-layer integrals and Q1/Q3 Stokes asymptotics (Section 3.4) -/

/-- Entire complex continuation of the complementary Gaussian integral `∫₀^ξ exp(-3u²/2) du`,
defined along the straight segment `u ∈ [0, 1] ↦ u * ξ` (`\eqref{ex3H}`, line 758). -/
def aoComplementaryComplex (ξ : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, ξ * Complex.exp (-(3 * ((u : ℂ) * ξ) ^ 2 / 2))

/-- Entire complex continuation of the particular iterated Gaussian integral
`3 ∫₀^ξ exp(-3t²/2) (∫₀^t exp(3u²/2) du) dt`, defined along radial segments `t, u ∈ [0, 1]`
(`\eqref{ex3H}`, line 758). -/
def aoParticularComplex (ξ : ℂ) : ℂ :=
  3 * ∫ t in (0 : ℝ)..1, ξ * Complex.exp (-(3 * ((t : ℂ) * ξ) ^ 2 / 2)) *
    ∫ u in (0 : ℝ)..1, ((t : ℂ) * ξ) * Complex.exp (3 * ((u : ℂ) * ((t : ℂ) * ξ)) ^ 2 / 2)

/-- Odd symmetry `aoComplementaryComplex (-ξ) = -aoComplementaryComplex ξ`. -/
theorem aoComplementaryComplex_neg (ξ : ℂ) :
    aoComplementaryComplex (-ξ) = -aoComplementaryComplex ξ := by
  unfold aoComplementaryComplex
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hsq : ((u : ℂ) * -ξ) ^ 2 = ((u : ℂ) * ξ) ^ 2 := by ring
  rw [hsq]
  ring

/-- Even symmetry `aoParticularComplex (-ξ) = aoParticularComplex ξ`. -/
theorem aoParticularComplex_neg (ξ : ℂ) :
    aoParticularComplex (-ξ) = aoParticularComplex ξ := by
  unfold aoParticularComplex
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hinner :
      (∫ u in (0 : ℝ)..1, ((t : ℂ) * -ξ) * Complex.exp (3 * ((u : ℂ) * ((t : ℂ) * -ξ)) ^ 2 / 2)) =
        -(∫ u in (0 : ℝ)..1,
            ((t : ℂ) * ξ) * Complex.exp (3 * ((u : ℂ) * ((t : ℂ) * ξ)) ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hsq : ((u : ℂ) * ((t : ℂ) * -ξ)) ^ 2 = ((u : ℂ) * ((t : ℂ) * ξ)) ^ 2 := by ring
    rw [hsq]
    ring
  have hsq : ((t : ℂ) * -ξ) ^ 2 = ((t : ℂ) * ξ) ^ 2 := by ring
  rw [hinner, hsq]
  ring

private lemma sqrt_pi_div_six_mul_const_real :
    Real.sqrt (Real.pi / 6) * (2 / Real.sqrt Real.pi) * Real.sqrt (3 / 2) = 1 := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (by positivity)]
  have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity)]; norm_num
  rw [h6]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpi, h2, h3]
  rw [Real.sq_sqrt (by positivity)]

private lemma sqrt_pi_div_six_mul_const_complex :
    (Real.sqrt (Real.pi / 6) : ℂ) * (2 / Real.sqrt Real.pi : ℂ) * (Real.sqrt (3 / 2) : ℂ) = 1 := by
  have h := congrArg (Complex.ofReal : ℝ → ℂ) sqrt_pi_div_six_mul_const_real
  push_cast at h
  exact h

private lemma sq_sqrt_three_halves_complex : ((Real.sqrt (3 / 2) : ℂ)) ^ 2 = (3 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- Closed-form expression of `aoComplementaryComplex` in terms of `Complex.erf`:
`aoComplementaryComplex ξ = √(π / 6) * erf (√(3 / 2) * ξ)`. -/
theorem aoComplementaryComplex_eq_erf (ξ : ℂ) :
    aoComplementaryComplex ξ =
      (Real.sqrt (Real.pi / 6) : ℂ) * Complex.erf ((Real.sqrt (3 / 2) : ℂ) * ξ) := by
  have herf := erf_eq_integral_segment_complex ((Real.sqrt (3 / 2) : ℂ) * ξ)
  have hint :
      (∫ t in (0 : ℝ)..1, ((Real.sqrt (3 / 2) : ℂ) * ξ) *
          Complex.exp (-((t : ℂ) * ((Real.sqrt (3 / 2) : ℂ) * ξ)) ^ 2)) =
        (Real.sqrt (3 / 2) : ℂ) * aoComplementaryComplex ξ := by
    unfold aoComplementaryComplex
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp_eq :
        -((u : ℂ) * ((Real.sqrt (3 / 2) : ℂ) * ξ)) ^ 2 = -(3 * ((u : ℂ) * ξ) ^ 2 / 2) := by
      calc
        -((u : ℂ) * ((Real.sqrt (3 / 2) : ℂ) * ξ)) ^ 2
          = -(((Real.sqrt (3 / 2) : ℂ)) ^ 2 * ((u : ℂ) * ξ) ^ 2) := by ring
        _ = -(3 * ((u : ℂ) * ξ) ^ 2 / 2) := by rw [sq_sqrt_three_halves_complex]; ring
    rw [hexp_eq, mul_assoc]
  rw [herf, hint]
  calc
    aoComplementaryComplex ξ
      = ((Real.sqrt (Real.pi / 6) : ℂ) * (2 / Real.sqrt Real.pi : ℂ) * (Real.sqrt (3 / 2) : ℂ)) *
          aoComplementaryComplex ξ := by rw [sqrt_pi_div_six_mul_const_complex, one_mul]
    _ = (Real.sqrt (Real.pi / 6) : ℂ) *
          ((2 / Real.sqrt Real.pi : ℂ) * ((Real.sqrt (3 / 2) : ℂ) * aoComplementaryComplex ξ)) := by
        ring

private lemma inner_aoParticularComplex_eq_erf (w : ℂ) :
    (∫ u in (0 : ℝ)..1, w * Complex.exp (3 * ((u : ℂ) * w) ^ 2 / 2)) =
      Complex.I * (Real.sqrt (Real.pi / 6) : ℂ) *
        Complex.erf (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w) := by
  have herf := erf_eq_integral_segment_complex (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w)
  have hint :
      (∫ u in (0 : ℝ)..1, (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w) *
          Complex.exp (-((u : ℂ) * (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w)) ^ 2)) =
        (-Complex.I * (Real.sqrt (3 / 2) : ℂ)) *
          ∫ u in (0 : ℝ)..1, w * Complex.exp (3 * ((u : ℂ) * w) ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp_eq :
        -((u : ℂ) * (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w)) ^ 2 =
          3 * ((u : ℂ) * w) ^ 2 / 2 := by
      calc
        -((u : ℂ) * (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w)) ^ 2
          = -(Complex.I ^ 2 * ((Real.sqrt (3 / 2) : ℂ)) ^ 2 * ((u : ℂ) * w) ^ 2) := by ring
        _ = 3 * ((u : ℂ) * w) ^ 2 / 2 := by rw [Complex.I_sq, sq_sqrt_three_halves_complex]; ring
    rw [hexp_eq, mul_assoc]
  rw [herf, hint]
  set J := ∫ u in (0 : ℝ)..1, w * Complex.exp (3 * ((u : ℂ) * w) ^ 2 / 2)
  calc
    J = (-Complex.I ^ 2) *
        (((Real.sqrt (Real.pi / 6) : ℂ) * (2 / Real.sqrt Real.pi : ℂ) *
          (Real.sqrt (3 / 2) : ℂ)) * J) := by
      rw [Complex.I_sq, neg_neg, one_mul, sqrt_pi_div_six_mul_const_complex, one_mul]
    _ = Complex.I * (Real.sqrt (Real.pi / 6) : ℂ) *
        ((2 / Real.sqrt Real.pi : ℂ) * ((-Complex.I * (Real.sqrt (3 / 2) : ℂ)) * J)) := by ring

/-- Complex derivative of `aoComplementaryComplex`:
`d/dξ aoComplementaryComplex ξ = exp(-3ξ²/2)`. -/
theorem hasDerivAt_aoComplementaryComplex (ξ : ℂ) :
    HasDerivAt aoComplementaryComplex (Complex.exp (-(3 * ξ ^ 2 / 2))) ξ := by
  rw [funext aoComplementaryComplex_eq_erf]
  have hlin : HasDerivAt (fun z : ℂ ↦ (Real.sqrt (3 / 2) : ℂ) * z) (Real.sqrt (3 / 2) : ℂ) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt (3 / 2) : ℂ)
  have herf := ((Complex.hasDerivAt_erf ((Real.sqrt (3 / 2) : ℂ) * ξ)).comp ξ hlin).const_mul
    (Real.sqrt (Real.pi / 6) : ℂ)
  refine herf.congr_deriv ?_
  have hexp_eq : -((Real.sqrt (3 / 2) : ℂ) * ξ) ^ 2 = -(3 * ξ ^ 2 / 2) := by
    calc
      -((Real.sqrt (3 / 2) : ℂ) * ξ) ^ 2 = -(((Real.sqrt (3 / 2) : ℂ)) ^ 2 * ξ ^ 2) := by ring
      _ = -(3 * ξ ^ 2 / 2) := by rw [sq_sqrt_three_halves_complex]; ring
  rw [hexp_eq]
  calc
    (Real.sqrt (Real.pi / 6) : ℂ) *
        ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(3 * ξ ^ 2 / 2)) * (Real.sqrt (3 / 2) : ℂ))
      = ((Real.sqrt (Real.pi / 6) : ℂ) * (2 / Real.sqrt Real.pi : ℂ) * (Real.sqrt (3 / 2) : ℂ)) *
          Complex.exp (-(3 * ξ ^ 2 / 2)) := by ring
    _ = Complex.exp (-(3 * ξ ^ 2 / 2)) := by rw [sqrt_pi_div_six_mul_const_complex, one_mul]

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℂ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f 0 t) (x : ℝ) : f x = 0 := by
  have hftc := integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (continuous_const.intervalIntegrable (0 : ℝ) x)
  simp only [intervalIntegral.integral_zero, hf0, sub_zero] at hftc
  exact hftc.symm

/-- Real-axis compatibility `aoComplementaryComplex (x : ℂ) = (aoComplementary x : ℂ)`. -/
@[simp]
theorem aoComplementaryComplex_ofReal (x : ℝ) :
    aoComplementaryComplex (x : ℂ) = (aoComplementary x : ℂ) := by
  refine sub_eq_zero.mp (eq_of_hasDerivAt_zero
    (f := fun s : ℝ ↦ aoComplementaryComplex (s : ℂ) - (aoComplementary s : ℂ)) ?_ ?_ x)
  · simp [aoComplementaryComplex]
  · intro t
    have h1 := (hasDerivAt_aoComplementaryComplex (t : ℂ)).scomp t
      (Complex.ofRealCLM.hasDerivAt (x := t))
    have h2 := Complex.ofRealCLM.hasDerivAt.scomp t (hasDerivAt_aoComplementary t)
    exact (h1.sub h2).congr_deriv (by simp [Complex.ofReal_exp])

private lemma hasDerivAt_segment_primitive {g g' : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (g' w) w)
    (hg'_cont : Continuous g') (ξ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)) (g ξ) ξ := by
  have hg_diff : Differentiable ℂ g := fun w ↦ (hg w).differentiableAt
  have hg_cont : Continuous g := hg_diff.continuous
  let F : ℂ → ℝ → ℂ := fun z t ↦ z * g ((t : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ g ((t : ℂ) * z) + (t : ℂ) * z * g' ((t : ℂ) * z)
  let s : Set ℂ := Metric.closedBall ξ 1
  have hs : s ∈ 𝓝 ξ := Metric.closedBall_mem_nhds ξ one_pos
  have hF'_pair_cont : Continuous (fun p : ℂ × ℝ ↦ F' p.1 p.2) := by
    dsimp only [F']
    fun_prop
  have hcomp_prod : IsCompact (s ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall ξ 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp_prod.bddAbove_image hF'_pair_cont.norm.continuousOn
  let C : ℝ := max M 0
  have hdiff_F : ∀ t : ℝ, ∀ z : ℂ, HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    intro t z
    dsimp only [F, F']
    have hlin : HasDerivAt (fun w : ℂ ↦ (t : ℂ) * w) (t : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (t : ℂ)
    have hcomp := (hg ((t : ℂ) * z)).comp z hlin
    exact ((hasDerivAt_id z).mul hcomp).congr_deriv (by simp; ring)
  have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := F) (F' := F') (x₀ := ξ) (s := s) (bound := fun _ ↦ C) hs
    (Eventually.of_forall fun z ↦
      Continuous.aestronglyMeasurable (by dsimp only [F]; fun_prop))
    ((by dsimp only [F]; fun_prop : Continuous (F ξ)).intervalIntegrable (0 : ℝ) 1)
    (Continuous.aestronglyMeasurable (by dsimp only [F']; fun_prop))
    (Eventually.of_forall fun t ht z hz ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hmem : (z, t) ∈ s ×ˢ Icc (0 : ℝ) 1 := ⟨hz, Ioc_subset_Icc_self ht⟩
      exact (hM (mem_image_of_mem _ hmem)).trans (le_max_left M 0))
    (continuous_const.intervalIntegrable (0 : ℝ) 1)
    (Eventually.of_forall fun t _ z _ ↦ hdiff_F t z)).2
  have hftc_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) * g ((u : ℂ) * ξ)) (F' ξ t) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ξ) ξ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ξ
    have hcomp := (hg ((t : ℂ) * ξ)).scomp t hlin
    have hprod := (Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
    refine hprod.congr_deriv ?_
    dsimp only [F']
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, Function.comp_apply, Complex.ofReal_one]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt hftc_deriv
    ((by dsimp only [F']; fun_prop : Continuous (F' ξ)).intervalIntegrable (0 : ℝ) 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
  rwa [hftc] at hparam

/-- Complex derivative of `aoParticularComplex`:
`d/dξ aoParticularComplex ξ = 3 exp(-3ξ²/2) ∫₀¹ ξ exp(3 (uξ)² / 2) du`. -/
theorem hasDerivAt_aoParticularComplex (ξ : ℂ) :
    HasDerivAt aoParticularComplex
      (3 * Complex.exp (-(3 * ξ ^ 2 / 2)) *
        ∫ u in (0 : ℝ)..1, ξ * Complex.exp (3 * ((u : ℂ) * ξ) ^ 2 / 2)) ξ := by
  let g : ℂ → ℂ := fun w ↦
    Complex.exp (-(3 * w ^ 2 / 2)) *
      (Complex.I * (Real.sqrt (Real.pi / 6) : ℂ) *
        (1 - cErfc (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w)))
  let g' : ℂ → ℂ := fun w ↦
    (-3 * w * Complex.exp (-(3 * w ^ 2 / 2))) *
      (Complex.I * (Real.sqrt (Real.pi / 6) : ℂ) *
        (1 - cErfc (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w))) +
      Complex.exp (-(3 * w ^ 2 / 2)) *
        (Complex.I * (Real.sqrt (Real.pi / 6) : ℂ) *
          ((2 / Real.sqrt Real.pi : ℂ) *
            Complex.exp (-(-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w) ^ 2) *
            (-Complex.I * (Real.sqrt (3 / 2) : ℂ))))
  have hg_deriv : ∀ w : ℂ, HasDerivAt g (g' w) w := by
    intro w
    have hpow : HasDerivAt (fun z : ℂ ↦ -(3 * z ^ 2 / 2)) (-3 * w) w := by
      have hp : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
      exact ((hp.const_mul 3).div_const 2).neg.congr_deriv (by ring)
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(3 * z ^ 2 / 2)))
        (-3 * w * Complex.exp (-(3 * w ^ 2 / 2))) w :=
      ((Complex.hasDerivAt_exp (-(3 * w ^ 2 / 2))).comp w hpow).congr_deriv (by ring)
    have hlin : HasDerivAt (fun z : ℂ ↦ -Complex.I * (Real.sqrt (3 / 2) : ℂ) * z)
        (-Complex.I * (Real.sqrt (3 / 2) : ℂ)) w := by
      simpa using (hasDerivAt_id w).const_mul (-Complex.I * (Real.sqrt (3 / 2) : ℂ))
    have herfc := (((hasDerivAt_cErfc (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w)).comp w
      hlin).const_sub 1).const_mul (Complex.I * (Real.sqrt (Real.pi / 6) : ℂ))
    exact (hexp.mul herfc).congr_deriv (by dsimp only [g', Function.comp_apply]; ring)
  have hg'_cont : Continuous g' := by dsimp only [g']; fun_prop
  have heq : aoParticularComplex = fun z : ℂ ↦ 3 * ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by
    ext z
    unfold aoParticularComplex
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_aoParticularComplex_eq_erf ((t : ℂ) * z)]
    dsimp only [g]
    rw [cErfc_def]
    ring
  rw [heq]
  have hd := (hasDerivAt_segment_primitive hg_deriv hg'_cont ξ).const_mul 3
  refine hd.congr_deriv ?_
  rw [inner_aoParticularComplex_eq_erf ξ]
  dsimp only [g]
  rw [cErfc_def]
  ring

/-- Real-axis compatibility `aoParticularComplex (x : ℂ) = (aoParticular x : ℂ)`. -/
@[simp]
theorem aoParticularComplex_ofReal (x : ℝ) :
    aoParticularComplex (x : ℂ) = (aoParticular x : ℂ) := by
  have hinner_real : ∀ t : ℝ,
      (∫ u in (0 : ℝ)..1, (t : ℂ) * Complex.exp (3 * ((u : ℂ) * (t : ℂ)) ^ 2 / 2)) =
        ((∫ u in (0 : ℝ)..t, Real.exp (3 * u ^ 2 / 2) : ℝ) : ℂ) := by
    intro t
    refine sub_eq_zero.mp (eq_of_hasDerivAt_zero
      (f := fun r : ℝ ↦
        (∫ u in (0 : ℝ)..1, (r : ℂ) * Complex.exp (3 * ((u : ℂ) * (r : ℂ)) ^ 2 / 2)) -
          ((∫ u in (0 : ℝ)..r, Real.exp (3 * u ^ 2 / 2) : ℝ) : ℂ)) ?_ ?_ t)
    · simp
    · intro s
      let g : ℂ → ℂ := fun w ↦ Complex.exp (3 * w ^ 2 / 2)
      let g' : ℂ → ℂ := fun w ↦ 3 * w * Complex.exp (3 * w ^ 2 / 2)
      have hg : ∀ w, HasDerivAt g (g' w) w := fun w ↦ by
        have hp : HasDerivAt (fun z : ℂ ↦ 3 * z ^ 2 / 2) (3 * w) w := by
          have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
          exact ((h2.const_mul 3).div_const 2).congr_deriv (by ring)
        exact ((Complex.hasDerivAt_exp (3 * w ^ 2 / 2)).comp w hp).congr_deriv (by ring)
      have h1 := (hasDerivAt_segment_primitive hg (by dsimp only [g']; fun_prop) (s : ℂ)).scomp s
        (Complex.ofRealCLM.hasDerivAt (x := s))
      have hcont_r : Continuous (fun u : ℝ ↦ Real.exp (3 * u ^ 2 / 2)) := by fun_prop
      have h2 := Complex.ofRealCLM.hasDerivAt.scomp s
        (integral_hasDerivAt_right (hcont_r.intervalIntegrable 0 s)
          (hcont_r.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_r.continuousAt)
      exact (h1.sub h2).congr_deriv (by simp [g, Complex.ofReal_exp])
  refine sub_eq_zero.mp (eq_of_hasDerivAt_zero
    (f := fun s : ℝ ↦ aoParticularComplex (s : ℂ) - (aoParticular s : ℂ)) ?_ ?_ x)
  · simp [aoParticularComplex]
  · intro t
    have h1 := (hasDerivAt_aoParticularComplex (t : ℂ)).scomp t
      (Complex.ofRealCLM.hasDerivAt (x := t))
    have h2 := Complex.ofRealCLM.hasDerivAt.scomp t (hasDerivAt_aoParticular t)
    refine (h1.sub h2).congr_deriv ?_
    rw [hinner_real t]
    simp [Complex.ofReal_exp]

/-- Entire complex general solution
`H(ξ) = α₁ + α₂ aoComplementaryComplex ξ + aoParticularComplex ξ` solves the complex anharmonic
oscillator boundary-layer ODE `3ξ H'(ξ) + H''(ξ) - 3 = 0` everywhere on `ℂ` (lines 755–759). -/
theorem aoBoundaryLayerComplex_ode (α₁ α₂ ξ : ℂ) :
    let H : ℂ → ℂ := fun z ↦ α₁ + α₂ * aoComplementaryComplex z + aoParticularComplex z
    3 * ξ * deriv H ξ + deriv (deriv H) ξ - 3 = 0 := by
  intro H
  let inner : ℂ → ℂ := fun z ↦ ∫ u in (0 : ℝ)..1, z * Complex.exp (3 * ((u : ℂ) * z) ^ 2 / 2)
  have hinner_deriv : ∀ z : ℂ, HasDerivAt inner (Complex.exp (3 * z ^ 2 / 2)) z := by
    intro z
    let g : ℂ → ℂ := fun w ↦ Complex.exp (3 * w ^ 2 / 2)
    let g' : ℂ → ℂ := fun w ↦ 3 * w * Complex.exp (3 * w ^ 2 / 2)
    have hg : ∀ w, HasDerivAt g (g' w) w := fun w ↦ by
      have hp : HasDerivAt (fun q : ℂ ↦ 3 * q ^ 2 / 2) (3 * w) w := by
        have h2 : HasDerivAt (fun q : ℂ ↦ q ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
        exact ((h2.const_mul 3).div_const 2).congr_deriv (by ring)
      exact ((Complex.hasDerivAt_exp (3 * w ^ 2 / 2)).comp w hp).congr_deriv (by ring)
    exact hasDerivAt_segment_primitive hg (by dsimp only [g']; fun_prop) z
  have hH' : ∀ z : ℂ, HasDerivAt H
      (α₂ * Complex.exp (-(3 * z ^ 2 / 2)) +
        3 * Complex.exp (-(3 * z ^ 2 / 2)) * inner z) z := by
    intro z
    exact (((hasDerivAt_const z α₁).add
      ((hasDerivAt_aoComplementaryComplex z).const_mul α₂)).add
        (hasDerivAt_aoParticularComplex z)).congr_deriv (by dsimp only [inner]; ring)
  have hderiv_eq : deriv H = fun z : ℂ ↦
      α₂ * Complex.exp (-(3 * z ^ 2 / 2)) + 3 * Complex.exp (-(3 * z ^ 2 / 2)) * inner z := by
    ext z; exact (hH' z).deriv
  have hexp_deriv : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(3 * z ^ 2 / 2)))
      (-3 * ξ * Complex.exp (-(3 * ξ ^ 2 / 2))) ξ := by
    have hp : HasDerivAt (fun z : ℂ ↦ -(3 * z ^ 2 / 2)) (-3 * ξ) ξ := by
      have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ξ) ξ := by
        simpa using hasDerivAt_pow 2 ξ
      exact ((h2.const_mul 3).div_const 2).neg.congr_deriv (by ring)
    exact ((Complex.hasDerivAt_exp (-(3 * ξ ^ 2 / 2))).comp ξ hp).congr_deriv (by ring)
  have hH'' : HasDerivAt (deriv H)
      (α₂ * (-3 * ξ * Complex.exp (-(3 * ξ ^ 2 / 2))) +
        3 * (-3 * ξ * Complex.exp (-(3 * ξ ^ 2 / 2))) * inner ξ +
        3 * Complex.exp (-(3 * ξ ^ 2 / 2)) * Complex.exp (3 * ξ ^ 2 / 2)) ξ := by
    rw [hderiv_eq]
    have hsum := (hexp_deriv.const_mul α₂).add ((hexp_deriv.const_mul 3).mul (hinner_deriv ξ))
    exact hsum.congr_deriv (by ring)
  rw [hH''.deriv, (hH' ξ).deriv]
  have hexp_cancel : Complex.exp (-(3 * ξ ^ 2 / 2)) * Complex.exp (3 * ξ ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  calc
    3 * ξ * (α₂ * Complex.exp (-(3 * ξ ^ 2 / 2)) +
        3 * Complex.exp (-(3 * ξ ^ 2 / 2)) * inner ξ) +
      (α₂ * (-3 * ξ * Complex.exp (-(3 * ξ ^ 2 / 2))) +
        3 * (-3 * ξ * Complex.exp (-(3 * ξ ^ 2 / 2))) * inner ξ +
        3 * Complex.exp (-(3 * ξ ^ 2 / 2)) * Complex.exp (3 * ξ ^ 2 / 2)) - 3
      = 3 * (Complex.exp (-(3 * ξ ^ 2 / 2)) * Complex.exp (3 * ξ ^ 2 / 2)) - 3 := by ring
    _ = 0 := by rw [hexp_cancel]; ring

/-- Uniform right-half-plane integration-by-parts asymptotic bound for `Complex.erfc`: for every
`w : ℂ` with `0 < w.re`,
`‖erfc w / (exp (-w²) / (√π * w)) - 1‖ ≤ √π / (2 * ‖w‖)`. -/
private lemma norm_erfc_div_asymp_sub_one_le {w : ℂ} (hw : 0 < w.re) :
    ‖cErfc w / (Complex.exp (-w ^ 2) / ((Real.sqrt Real.pi : ℂ) * w)) - 1‖ ≤
      Real.sqrt Real.pi / (2 * ‖w‖) := by
  have hw_norm_pos : 0 < ‖w‖ := lt_of_lt_of_le hw (Complex.re_le_norm w)
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_norm_pos
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
  have hwt_norm : ∀ t : ℝ, 0 ≤ t → ‖w‖ ≤ ‖w + (t : ℂ)‖ := by
    intro t ht
    rw [← sq_le_sq₀ (norm_nonneg w) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    nlinarith
  let F : ℝ → ℂ := fun t ↦ -(2 * (w + (t : ℂ)))⁻¹ * Complex.exp (-(w + (t : ℂ)) ^ 2)
  let rem_integrand : ℝ → ℂ := fun t ↦
    (2 * (w + (t : ℂ)) ^ 2)⁻¹ * Complex.exp (-(w + (t : ℂ)) ^ 2)
  have hF_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (Complex.exp (-(w + (t : ℂ)) ^ 2) + rem_integrand t) t := by
    intro t ht
    have hwt_ne : w + (t : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hw_norm_pos (hwt_norm t ht))
    have hlin : HasDerivAt (fun u : ℝ ↦ w + (u : ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add w
    have h2lin : HasDerivAt (fun u : ℝ ↦ 2 * (w + (u : ℂ))) 2 t :=
      (hlin.const_mul 2).congr_deriv (by ring)
    have hinv : HasDerivAt (fun u : ℝ ↦ -(2 * (w + (u : ℂ)))⁻¹)
        ((2 * (w + (t : ℂ)) ^ 2)⁻¹) t := by
      refine (h2lin.inv (mul_ne_zero two_ne_zero hwt_ne)).neg.congr_deriv ?_
      field_simp [hwt_ne]
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(w + (u : ℂ)) ^ 2))
        (-2 * (w + (t : ℂ)) * Complex.exp (-(w + (t : ℂ)) ^ 2)) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ -(w + (u : ℂ)) ^ 2) (-2 * (w + (t : ℂ))) t :=
        ((hlin.pow 2).neg).congr_deriv (by ring)
      exact ((Complex.hasDerivAt_exp (-(w + (t : ℂ)) ^ 2)).scomp t hsq).congr_deriv
        (by simp [smul_eq_mul])
    refine (hinv.mul hexp).congr_deriv ?_
    dsimp only [rem_integrand]
    field_simp [hwt_ne]
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(w + (t : ℂ)) ^ 2)) (Ioi 0) :=
    integrableOn_exp_neg_add_ofReal_sq_complex w 0
  have hrem_bound_pt : ∀ t : ℝ, 0 ≤ t →
      ‖rem_integrand t‖ ≤
        (2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2) := by
    intro t ht
    dsimp only [rem_integrand]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_exp]
    have hre : (-(w + (t : ℂ)) ^ 2).re ≤ -w.re ^ 2 + w.im ^ 2 - t ^ 2 := by
      rw [Complex.neg_re, sq, Complex.mul_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      nlinarith
    have hexp_le : Real.exp ((-(w + (t : ℂ)) ^ 2).re) ≤
        Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hinv_le : (2 * ‖w + (t : ℂ)‖ ^ 2)⁻¹ ≤ (2 * ‖w‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) (hwt_norm t ht) 2) zero_le_two)
    calc
      (2 * ‖w + (t : ℂ)‖ ^ 2)⁻¹ * Real.exp ((-(w + (t : ℂ)) ^ 2).re)
        ≤ (2 * ‖w‖ ^ 2)⁻¹ * (Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2)) :=
          mul_le_mul hinv_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = (2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2) := by ring
  have hint_gauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have hint2 : IntegrableOn rem_integrand (Ioi 0) := by
    have hcont : ContinuousOn rem_integrand (Ioi 0) := by
      dsimp only [rem_integrand]
      refine ContinuousOn.mul ?_ (by fun_prop)
      refine ContinuousOn.inv₀ (by fun_prop) fun t (ht : 0 < t) ↦ ?_
      have hwt_ne : w + (t : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hw_norm_pos (hwt_norm t ht.le))
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hwt_ne)
    refine (hint_gauss.const_mul
      ((2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2))).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact hrem_bound_pt t ht.le
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun t : ℝ ↦
        (2 * ‖w‖)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [F]
      rw [norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      have hre : (-(w + (t : ℂ)) ^ 2).re ≤ -w.re ^ 2 + w.im ^ 2 - t ^ 2 := by
        rw [Complex.neg_re, sq, Complex.mul_re]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        nlinarith
      have hexp_le : Real.exp ((-(w + (t : ℂ)) ^ 2).re) ≤
          Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hinv_le : (2 * ‖w + (t : ℂ)‖)⁻¹ ≤ (2 * ‖w‖)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hwt_norm t ht) zero_le_two)
      calc
        (2 * ‖w + (t : ℂ)‖)⁻¹ * Real.exp ((-(w + (t : ℂ)) ^ 2).re)
          ≤ (2 * ‖w‖)⁻¹ * (Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2)) :=
            mul_le_mul hinv_le hexp_le (Real.exp_nonneg _) (by positivity)
        _ = (2 * ‖w‖)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2) := by ring
    · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      simpa using hexp0.const_mul ((2 * ‖w‖)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2))
  have hibp :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv (hint1.add hint2) hF_top
  rw [MeasureTheory.integral_add hint1 hint2] at hibp
  have hF0 : 0 - F 0 = (2 * w)⁻¹ * Complex.exp (-w ^ 2) := by
    dsimp only [F]
    simp
  rw [hF0] at hibp
  have herfc_eq :
      cErfc w / (Complex.exp (-w ^ 2) / ((Real.sqrt Real.pi : ℂ) * w)) - 1 =
        -(2 * w / Complex.exp (-w ^ 2)) * ∫ t in Ioi (0 : ℝ), rem_integrand t := by
    rw [cErfc_eq_integral_Ioi w]
    have h1 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(w + (t : ℂ)) ^ 2) =
        (2 * w)⁻¹ * Complex.exp (-w ^ 2) - ∫ t in Ioi (0 : ℝ), rem_integrand t :=
      eq_sub_of_add_eq hibp
    rw [h1]
    have hexp_ne : Complex.exp (-w ^ 2) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hpi_ne, hw_ne, hexp_ne]
    ring
  rw [herfc_eq, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
  have hre_w2 : (-w ^ 2).re = -w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.neg_re, sq, Complex.mul_re]
    ring
  rw [hre_w2]
  have hnorm_rem :
      ‖∫ t in Ioi (0 : ℝ), rem_integrand t‖ ≤
        (2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * (Real.sqrt Real.pi / 2) := by
    calc
      ‖∫ t in Ioi (0 : ℝ), rem_integrand t‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖rem_integrand t‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ),
            (2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * Real.exp (-t ^ 2) := by
          refine MeasureTheory.integral_mono_ae hint2.norm
            (hint_gauss.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          exact hrem_bound_pt t ht.le
      _ = (2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * (Real.sqrt Real.pi / 2) := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_sq_zero]
  calc
    2 * ‖w‖ / Real.exp (-w.re ^ 2 + w.im ^ 2) * ‖∫ t in Ioi (0 : ℝ), rem_integrand t‖
      ≤ 2 * ‖w‖ / Real.exp (-w.re ^ 2 + w.im ^ 2) *
          ((2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-w.re ^ 2 + w.im ^ 2) * (Real.sqrt Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left hnorm_rem (by positivity)
    _ = Real.sqrt Real.pi / (2 * ‖w‖) := by
        have hexp_ne : Real.exp (-w.re ^ 2 + w.im ^ 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hw_norm_pos.ne', hexp_ne]

/-- First-quadrant / right-half-plane Stokes asymptotic for `aoComplementaryComplex`: for any ray
direction `ζ : ℂ` with `0 < ζ.re`,
`(aoComplementaryComplex (r * ζ) - √(π / 6)) / (exp (-3 (rζ)² / 2) / (rζ)) → -1 / 3` as `r → +∞`
(`\eqref{ex3xiplus}`, line 776). -/
theorem tendsto_aoComplementaryComplex_sub_q1 {ζ : ℂ} (hre : 0 < ζ.re) :
    Tendsto
      (fun r : ℝ ↦
        (aoComplementaryComplex ((r : ℂ) * ζ) - (Real.sqrt (Real.pi / 6) : ℂ)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)))
      atTop (𝓝 (-(1 / 3 : ℂ))) := by
  have hζ_norm_pos : 0 < ‖ζ‖ := lt_of_lt_of_le hre (Complex.re_le_norm ζ)
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_norm_pos
  have h32_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiff_zero :
      Tendsto
        (fun r : ℝ ↦
          (aoComplementaryComplex ((r : ℂ) * ζ) - (Real.sqrt (Real.pi / 6) : ℂ)) /
              (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)) -
            (-(1 / 3 : ℂ)))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun r : ℝ ↦ (1 / 3) * (Real.sqrt Real.pi / (2 * (Real.sqrt (3 / 2) * ‖ζ‖ * r))))
      ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      let w : ℂ := (Real.sqrt (3 / 2) : ℂ) * ((r : ℂ) * ζ)
      have hw_re : 0 < w.re := by
        dsimp only [w]
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        positivity
      have hw_norm : ‖w‖ = Real.sqrt (3 / 2) * ‖ζ‖ * r := by
        dsimp only [w]
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg h32_pos.le, Complex.norm_of_nonneg hr.le]
        ring
      have halg :
          (aoComplementaryComplex ((r : ℂ) * ζ) - (Real.sqrt (Real.pi / 6) : ℂ)) /
              (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)) -
            (-(1 / 3 : ℂ)) =
          (-(1 / 3 : ℂ)) *
            (cErfc w / (Complex.exp (-w ^ 2) / ((Real.sqrt Real.pi : ℂ) * w)) - 1) := by
        rw [aoComplementaryComplex_eq_erf]
        have herf_sub :
            (Real.sqrt (Real.pi / 6) : ℂ) * Complex.erf w - (Real.sqrt (Real.pi / 6) : ℂ) =
              -(Real.sqrt (Real.pi / 6) : ℂ) * cErfc w := by
          rw [cErfc_def]; ring
        have hexp_w : -w ^ 2 = -(3 * ((r : ℂ) * ζ) ^ 2 / 2) := by
          dsimp only [w]
          calc
            -((Real.sqrt (3 / 2) : ℂ) * ((r : ℂ) * ζ)) ^ 2
              = -(((Real.sqrt (3 / 2) : ℂ)) ^ 2 * ((r : ℂ) * ζ) ^ 2) := by ring
            _ = -(3 * ((r : ℂ) * ζ) ^ 2 / 2) := by rw [sq_sqrt_three_halves_complex]; ring
        have hconst_real :
            Real.sqrt (Real.pi / 6) / (Real.sqrt Real.pi * Real.sqrt (3 / 2)) = 1 / 3 := by
          have h1 := sqrt_pi_div_six_mul_const_real
          have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have h32 : Real.sqrt (3 / 2) ≠ 0 := h32_pos.ne'
          have hsq32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by positivity)
          field_simp [hpi, h32] at h1 ⊢
          calc
            Real.sqrt (Real.pi / 6) * 3
              = Real.sqrt (Real.pi / 6) * 2 * (Real.sqrt (3 / 2) ^ 2) := by
                  rw [hsq32]; ring
            _ = (Real.sqrt (Real.pi / 6) * 2 * Real.sqrt (3 / 2)) * Real.sqrt (3 / 2) := by ring
            _ = Real.sqrt Real.pi * Real.sqrt (3 / 2) := by rw [h1]
        have hconst_c :
            (Real.sqrt (Real.pi / 6) : ℂ) /
                ((Real.sqrt Real.pi : ℂ) * (Real.sqrt (3 / 2) : ℂ)) = (1 / 3 : ℂ) := by
          have hc := congrArg (Complex.ofReal : ℝ → ℂ) hconst_real
          push_cast at hc
          exact hc
        change ((Real.sqrt (Real.pi / 6) : ℂ) * Complex.erf w - (Real.sqrt (Real.pi / 6) : ℂ)) /
            (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)) - (-(1 / 3 : ℂ)) = _
        rw [herf_sub, ← hexp_w]
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have hexp_ne : Complex.exp (-w ^ 2) ≠ 0 := Complex.exp_ne_zero _
        have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have h32_ne : (Real.sqrt (3 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h32_pos.ne'
        have hw_def : w = (Real.sqrt (3 / 2) : ℂ) * ((r : ℂ) * ζ) := rfl
        have hrat :
            (-(Real.sqrt (Real.pi / 6) : ℂ) * cErfc w) /
                (Complex.exp (-w ^ 2) / ((r : ℂ) * ζ)) =
              -((Real.sqrt (Real.pi / 6) : ℂ) /
                  ((Real.sqrt Real.pi : ℂ) * (Real.sqrt (3 / 2) : ℂ))) *
                (cErfc w / (Complex.exp (-w ^ 2) / ((Real.sqrt Real.pi : ℂ) * w))) := by
          rw [hw_def]
          field_simp [hr_ne, hζ_ne, hexp_ne, hpi_ne, h32_ne]
        rw [hrat, hconst_c]
        ring
      rw [halg, norm_mul, show ‖(-(1 / 3 : ℂ))‖ = 1 / 3 by norm_num]
      have hb := norm_erfc_div_asymp_sub_one_le hw_re
      rw [hw_norm] at hb
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    · have hinv : Tendsto
          (fun r : ℝ ↦
            (1 / 3) * (Real.sqrt Real.pi / (2 * Real.sqrt (3 / 2) * ‖ζ‖) * r⁻¹))
          atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.const_mul
          (Real.sqrt Real.pi / (2 * Real.sqrt (3 / 2) * ‖ζ‖))).const_mul (1 / 3)
        simpa [one_div] using h0
      refine hinv.congr fun r ↦ ?_
      ring
  have hadd := hdiff_zero.add (tendsto_const_nhds (x := (-(1 / 3 : ℂ))))
  rw [zero_add] at hadd
  exact hadd.congr fun r ↦ sub_add_cancel _ _

/-- Third-quadrant / left-half-plane Stokes asymptotic for `aoComplementaryComplex`: for any ray
direction `ζ : ℂ` with `ζ.re < 0`,
`(aoComplementaryComplex (r * ζ) + √(π / 6)) / (exp (-3 (rζ)² / 2) / (rζ)) → -1 / 3` as `r → +∞`
(`\eqref{ex3ximinus}`, line 784). -/
theorem tendsto_aoComplementaryComplex_add_q3 {ζ : ℂ} (hre : ζ.re < 0) :
    Tendsto
      (fun r : ℝ ↦
        (aoComplementaryComplex ((r : ℂ) * ζ) + (Real.sqrt (Real.pi / 6) : ℂ)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)))
      atTop (𝓝 (-(1 / 3 : ℂ))) := by
  have h := tendsto_aoComplementaryComplex_sub_q1 (ζ := -ζ) (by simpa using hre)
  refine h.congr fun r ↦ ?_
  have hmul : (r : ℂ) * -ζ = -((r : ℂ) * ζ) := by ring
  have hsq : (-((r : ℂ) * ζ)) ^ 2 = ((r : ℂ) * ζ) ^ 2 := by ring
  rw [hmul, aoComplementaryComplex_neg, hsq]
  have hnum : -aoComplementaryComplex ((r : ℂ) * ζ) - (Real.sqrt (Real.pi / 6) : ℂ) =
      -(aoComplementaryComplex ((r : ℂ) * ζ) + (Real.sqrt (Real.pi / 6) : ℂ)) := by ring
  rw [hnum, div_neg, neg_div_neg_eq]

/-- Dominant first-quadrant Stokes asymptotic (`\eqref{ex3xiplus}`, lines 776–779): along any ray
`ξ = r * ζ` in the first quadrant above the anti-Stokes line (`0 < ζ.re` and `ζ.re < ζ.im`, where
`exp(-3ξ²/2) / ξ` dominates the constant and logarithmic subleading terms),
`H(r * ζ) / (exp(-3(rζ)²/2) / (rζ)) → -α₂ / 3 - I * √π / √6` as `r → +∞`. -/
theorem tendsto_aoBoundaryLayerComplex_div_q1 (α₁ α₂ : ℂ) {ζ : ℂ}
    (hre : 0 < ζ.re) (him : ζ.re < ζ.im) :
    Tendsto
      (fun r : ℝ ↦
        (α₁ + α₂ * aoComplementaryComplex ((r : ℂ) * ζ) + aoParticularComplex ((r : ℂ) * ζ)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)))
      atTop (𝓝 (-α₂ / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ))) := by
  have him_pos : 0 < ζ.im := hre.trans him
  have hζ_norm_pos : 0 < ‖ζ‖ := lt_of_lt_of_le hre (Complex.re_le_norm ζ)
  let c : ℝ := 3 * (ζ.im ^ 2 - ζ.re ^ 2) / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hdiff : 0 < ζ.im ^ 2 - ζ.re ^ 2 := by nlinarith
    positivity
  let k : ℂ → ℂ := fun w ↦
    Complex.exp (-(3 * w ^ 2 / 2)) * cErfc (-Complex.I * (Real.sqrt (3 / 2) : ℂ) * w)
  have hk_cont : Continuous k := by dsimp only [k]; fun_prop
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) ‖ζ‖).bddAbove_image hk_cont.norm.continuousOn
  let M : ℝ := max M₀ 0
  let tail : ℝ → ℂ := fun r ↦
    ∫ t in (0 : ℝ)..1, ((r : ℂ) * ζ) * k ((t : ℂ) * ((r : ℂ) * ζ))
  have hpart_decomp : ∀ r : ℝ,
      aoParticularComplex ((r : ℂ) * ζ) =
        (3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) * aoComplementaryComplex ((r : ℂ) * ζ) -
          (3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) * tail r := by
    intro r
    unfold aoParticularComplex aoComplementaryComplex
    dsimp only [tail]
    have h1 : Continuous (fun t : ℝ ↦
        ((r : ℂ) * ζ) * Complex.exp (-(3 * ((t : ℂ) * ((r : ℂ) * ζ)) ^ 2 / 2))) := by fun_prop
    have h2 : Continuous (fun t : ℝ ↦
        ((r : ℂ) * ζ) * k ((t : ℂ) * ((r : ℂ) * ζ))) := by dsimp only [k]; fun_prop
    rw [show (3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) *
          (∫ u in (0 : ℝ)..1,
            ((r : ℂ) * ζ) * Complex.exp (-(3 * ((u : ℂ) * ((r : ℂ) * ζ)) ^ 2 / 2))) -
        (3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) *
          (∫ t in (0 : ℝ)..1, ((r : ℂ) * ζ) * k ((t : ℂ) * ((r : ℂ) * ζ))) =
        3 * ((Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) *
            (∫ t in (0 : ℝ)..1,
              ((r : ℂ) * ζ) * Complex.exp (-(3 * ((t : ℂ) * ((r : ℂ) * ζ)) ^ 2 / 2))) -
          (Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) *
            (∫ t in (0 : ℝ)..1, ((r : ℂ) * ζ) * k ((t : ℂ) * ((r : ℂ) * ζ)))) by ring]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((h1.const_mul _).intervalIntegrable (0 : ℝ) 1)
        ((h2.const_mul _).intervalIntegrable (0 : ℝ) 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_aoParticularComplex_eq_erf ((t : ℂ) * ((r : ℂ) * ζ))]
    dsimp only [k]
    rw [cErfc_def]
    ring
  have hk_bound_im : ∀ w : ℂ, 0 < w.im →
      ‖k w‖ ≤ (Real.sqrt (3 / 2) * w.im * Real.sqrt Real.pi)⁻¹ := by
    intro w hw_im
    dsimp only [k]
    rw [norm_mul, Complex.norm_exp]
    let z : ℂ := -Complex.I * (Real.sqrt (3 / 2) : ℂ) * w
    have hz_re : z.re = Real.sqrt (3 / 2) * w.im := by
      dsimp only [z]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hz_im : z.im = -(Real.sqrt (3 / 2) * w.re) := by
      dsimp only [z]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hz_re_pos : 0 < z.re := by
      rw [hz_re]; exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hw_im
    have herfc := (norm_cErfc_lt_exp_div_of_re_pos hz_re_pos).le
    have hre_exp : (-(3 * w ^ 2 / 2)).re = z.re ^ 2 - z.im ^ 2 := by
      rw [hz_re, hz_im, Complex.neg_re, Complex.div_ofNat_re, sq, Complex.mul_re, Complex.mul_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [mul_pow, neg_sq, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    calc
      Real.exp (-(3 * w ^ 2 / 2)).re * ‖cErfc z‖
        ≤ Real.exp (z.re ^ 2 - z.im ^ 2) *
            (Real.exp (z.im ^ 2 - z.re ^ 2) / (z.re * Real.sqrt Real.pi)) := by
          rw [hre_exp]
          exact mul_le_mul_of_nonneg_left herfc (Real.exp_nonneg _)
      _ = (Real.sqrt (3 / 2) * w.im * Real.sqrt Real.pi)⁻¹ := by
          rw [mul_div_assoc', ← Real.exp_add]
          have hsum : z.re ^ 2 - z.im ^ 2 + (z.im ^ 2 - z.re ^ 2) = 0 := by ring
          rw [hsum, Real.exp_zero, hz_re, one_div]
  have htail_bound : ∀ r : ℝ, 1 ≤ r →
      ‖tail r‖ ≤ ‖ζ‖ * M + ‖ζ‖ / (Real.sqrt (3 / 2) * ζ.im * Real.sqrt Real.pi) * r := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have hr_inv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have hr_inv_nonneg : 0 ≤ r⁻¹ := by positivity
    let f : ℝ → ℂ := fun t ↦ ((r : ℂ) * ζ) * k ((t : ℂ) * ((r : ℂ) * ζ))
    have hf_cont : Continuous f := by dsimp only [f, k]; fun_prop
    have hsplit : (∫ t in (0 : ℝ)..1, f t) =
        (∫ t in (0 : ℝ)..r⁻¹, f t) + (∫ t in r⁻¹..1, f t) :=
      (integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (0 : ℝ) r⁻¹) (hf_cont.intervalIntegrable r⁻¹ 1)).symm
    change ‖∫ t in (0 : ℝ)..1, f t‖ ≤ _
    rw [hsplit]
    have hb1 : ‖∫ t in (0 : ℝ)..r⁻¹, f t‖ ≤ ‖ζ‖ * M := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
        (a := (0 : ℝ)) (b := r⁻¹) (C := r * ‖ζ‖ * M) fun t ht ↦ by
          rw [uIoc_of_le hr_inv_nonneg] at ht
          dsimp only [f]
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr_pos.le]
          have hball : (t : ℂ) * ((r : ℂ) * ζ) ∈ Metric.closedBall (0 : ℂ) ‖ζ‖ := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_mul,
              Complex.norm_of_nonneg ht.1.le, Complex.norm_of_nonneg hr_pos.le]
            have htr : t * r ≤ 1 := by
              have h := mul_le_mul_of_nonneg_right ht.2 hr_pos.le
              rwa [inv_mul_cancel₀ hr_pos.ne'] at h
            calc
              t * (r * ‖ζ‖) = (t * r) * ‖ζ‖ := by ring
              _ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right htr hζ_norm_pos.le
              _ = ‖ζ‖ := one_mul _
          have hk_le : ‖k ((t : ℂ) * ((r : ℂ) * ζ))‖ ≤ M :=
            (hM₀ (mem_image_of_mem _ hball)).trans (le_max_left M₀ 0)
          exact mul_le_mul_of_nonneg_left hk_le (by positivity)
      rw [sub_zero, abs_of_pos (inv_pos.mpr hr_pos)] at hn
      refine hn.trans_eq ?_
      field_simp [hr_pos.ne']
    have hb2 : ‖∫ t in r⁻¹..1, f t‖ ≤
        ‖ζ‖ / (Real.sqrt (3 / 2) * ζ.im * Real.sqrt Real.pi) * r := by
      let B : ℝ := ‖ζ‖ / (Real.sqrt (3 / 2) * ζ.im * Real.sqrt Real.pi) * r
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
        (a := r⁻¹) (b := 1) (C := B) fun t ht ↦ by
          rw [uIoc_of_le hr_inv_le] at ht
          have ht_pos : 0 < t := lt_trans (inv_pos.mpr hr_pos) ht.1
          have hw_im : 0 < (((t : ℂ) * ((r : ℂ) * ζ))).im := by
            rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im]
            simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            positivity
          have hk_le := hk_bound_im ((t : ℂ) * ((r : ℂ) * ζ)) hw_im
          rw [show (((t : ℂ) * ((r : ℂ) * ζ))).im = t * r * ζ.im by
            rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im]
            simp] at hk_le
          dsimp only [f]
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr_pos.le]
          calc
            r * ‖ζ‖ * ‖k ((t : ℂ) * ((r : ℂ) * ζ))‖
              ≤ r * ‖ζ‖ * (Real.sqrt (3 / 2) * (t * r * ζ.im) * Real.sqrt Real.pi)⁻¹ :=
                mul_le_mul_of_nonneg_left hk_le (by positivity)
            _ = ‖ζ‖ / (Real.sqrt (3 / 2) * ζ.im * Real.sqrt Real.pi) * t⁻¹ := by
                field_simp [hr_pos.ne', ht_pos.ne', him_pos.ne',
                  (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 / 2)).ne',
                  (Real.sqrt_pos.mpr Real.pi_pos).ne']
            _ ≤ B := by
                dsimp only [B]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact (inv_le_comm₀ ht_pos hr_pos).mpr ht.1.le
      rw [abs_of_nonneg (sub_nonneg.mpr hr_inv_le)] at hn
      have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
      exact hn.trans (mul_le_of_le_one_right hB_nonneg (by linarith))
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  have hnorm_scale : ∀ r : ℝ, 0 < r →
      ‖Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)‖ =
        Real.exp (c * r ^ 2) / (r * ‖ζ‖) := by
    intro r hr
    rw [norm_div, Complex.norm_exp, norm_mul, Complex.norm_of_nonneg hr.le]
    congr 1
    congr 1
    rw [sq ((r : ℂ) * ζ)]
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only [c]
    ring
  have hlin_div_zero : ∀ A B : ℝ,
      Tendsto (fun r : ℝ ↦ (A + B * r) / (Real.exp (c * r ^ 2) / (r * ‖ζ‖))) atTop (𝓝 0) := by
    intro A B
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero'
      (g := fun r : ℝ ↦
        |A| * ‖ζ‖ * c⁻¹ * ((c * r) * Real.exp (-(c * r))) +
          |B| * ‖ζ‖ * c⁻¹ ^ 2 * ((c * r) ^ 2 * Real.exp (-(c * r))))
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := by linarith
      have hexp_pos : 0 < Real.exp (c * r ^ 2) := Real.exp_pos _
      rw [abs_div, abs_of_pos (div_pos hexp_pos (mul_pos hr_pos hζ_norm_pos))]
      have htri : |A + B * r| ≤ |A| + |B| * r := by
        linarith [abs_add_le A (B * r), show |B * r| = |B| * r by rw [abs_mul, abs_of_pos hr_pos]]
      refine (div_le_div_of_nonneg_right htri
        (div_pos hexp_pos (mul_pos hr_pos hζ_norm_pos)).le).trans ?_
      have hr_sq : r ≤ r ^ 2 := by nlinarith
      have hcr : c * r ≤ c * r ^ 2 := mul_le_mul_of_nonneg_left hr_sq hc_pos.le
      have he : Real.exp (-(c * r ^ 2)) ≤ Real.exp (-(c * r)) :=
        Real.exp_le_exp.mpr (by linarith)
      have halg : (|A| + |B| * r) / (Real.exp (c * r ^ 2) / (r * ‖ζ‖)) =
          |A| * ‖ζ‖ * c⁻¹ * ((c * r) * Real.exp (-(c * r ^ 2))) +
            |B| * ‖ζ‖ * c⁻¹ ^ 2 * ((c * r) ^ 2 * Real.exp (-(c * r ^ 2))) := by
        rw [Real.exp_neg]
        field_simp [hr_pos.ne', hζ_norm_pos.ne', hexp_pos.ne', hc_pos.ne']
      rw [halg]
      gcongr
    · have hmul_top : Tendsto (fun r : ℝ ↦ c * r) atTop atTop :=
        tendsto_id.const_mul_atTop hc_pos
      have h1_base : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h1 := h1_base.comp hmul_top
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hmul_top
      have hsum := (h1.const_mul (|A| * ‖ζ‖ * c⁻¹)).add (h2.const_mul (|B| * ‖ζ‖ * c⁻¹ ^ 2))
      simpa [inv_pow] using hsum
  let C_const : ℂ :=
    α₁ + (α₂ + 3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) * (Real.sqrt (Real.pi / 6) : ℂ)
  have hsub_zero :
      Tendsto
        (fun r : ℝ ↦
          (C_const - (3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) * tail r) /
            (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)))
        atTop (𝓝 0) := by
    let K : ℝ := ‖3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)‖
    refine squeeze_zero_norm' ?_
      (hlin_div_zero (‖C_const‖ + K * (‖ζ‖ * M))
        (K * (‖ζ‖ / (Real.sqrt (3 / 2) * ζ.im * Real.sqrt Real.pi))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := by linarith
    rw [norm_div, hnorm_scale r hr_pos]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := norm_sub_le C_const ((3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) * tail r)
    rw [norm_mul] at h1
    have hK_nonneg : 0 ≤ K := by dsimp only [K]; exact norm_nonneg _
    have h2 := mul_le_mul_of_nonneg_left (htail_bound r hr) hK_nonneg
    dsimp only [K] at h2 ⊢
    linarith
  have hcomp_lim := (tendsto_aoComplementaryComplex_sub_q1 hre).const_mul
    (α₂ + 3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ))
  have htot := hcomp_lim.add hsub_zero
  have htarget :
      (α₂ + 3 * Complex.I * (Real.sqrt (Real.pi / 6) : ℂ)) * (-(1 / 3 : ℂ)) + 0 =
        -α₂ / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ) := by
    have hsqrt : (Real.sqrt (Real.pi / 6) : ℂ) = (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ) := by
      rw [Real.sqrt_div Real.pi_pos.le]
      push_cast
      rfl
    rw [hsqrt]
    ring
  rw [htarget] at htot
  refine htot.congr fun r ↦ ?_
  rw [hpart_decomp r]
  dsimp only [C_const]
  ring

/-- Dominant third-quadrant Stokes asymptotic (`\eqref{ex3ximinus}`, lines 784–788): along any ray
`ξ = r * ζ` in the third quadrant below the anti-Stokes line (`ζ.im < ζ.re` and `ζ.re < 0`),
`H(r * ζ) / (exp(-3(rζ)²/2) / (rζ)) → -α₂ / 3 + I * √π / √6` as `r → +∞`. -/
theorem tendsto_aoBoundaryLayerComplex_div_q3 (α₁ α₂ : ℂ) {ζ : ℂ}
    (him : ζ.im < ζ.re) (hre : ζ.re < 0) :
    Tendsto
      (fun r : ℝ ↦
        (α₁ + α₂ * aoComplementaryComplex ((r : ℂ) * ζ) + aoParticularComplex ((r : ℂ) * ζ)) /
          (Complex.exp (-(3 * ((r : ℂ) * ζ) ^ 2 / 2)) / ((r : ℂ) * ζ)))
      atTop (𝓝 (-α₂ / 3 + Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ))) := by
  have h := (tendsto_aoBoundaryLayerComplex_div_q1 α₁ (-α₂) (ζ := -ζ)
    (by simpa using hre) (by simpa using him)).neg
  have hlim : -(-(-α₂) / 3 - Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ)) =
      -α₂ / 3 + Complex.I * (Real.sqrt Real.pi : ℂ) / (Real.sqrt 6 : ℂ) := by ring
  rw [hlim] at h
  refine h.congr fun r ↦ ?_
  have hmul : (r : ℂ) * -ζ = -((r : ℂ) * ζ) := by ring
  have hsq : (-((r : ℂ) * ζ)) ^ 2 = ((r : ℂ) * ζ) ^ 2 := by ring
  rw [hmul, aoComplementaryComplex_neg, aoParticularComplex_neg, hsq, div_neg, div_neg, neg_neg]
  congr 1
  ring

/-! ### Complex cut-plane exponential integral `complexExpIntegral` (Section 5.4) -/

private def slitDist (z : ℂ) : ℝ := max (-z.re) |z.im|

private lemma slitDist_pos {z : ℂ} (hz : -z ∈ Complex.slitPlane) : 0 < slitDist z := by
  rw [Complex.mem_slitPlane_iff] at hz
  unfold slitDist
  rcases hz with hre | him
  · exact lt_max_of_lt_left (by simpa using hre)
  · exact lt_max_of_lt_right (abs_pos.mpr (by simpa using him))

private lemma slitDist_le_norm_sub {z : ℂ} {s : ℝ} (hs : 0 ≤ s) :
    slitDist z ≤ ‖(s : ℂ) - z‖ := by
  refine max_le ?_ ?_
  · have hre : -z.re ≤ ((s : ℂ) - z).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  · simpa using Complex.abs_im_le_norm ((s : ℂ) - z)

private lemma slitDist_mul_ofReal {r : ℝ} (hr : 0 ≤ r) (ζ : ℂ) :
    slitDist ((r : ℂ) * ζ) = r * slitDist ζ := by
  unfold slitDist
  have hre : -(((r : ℂ) * ζ).re) = r * (-ζ.re) := by simp
  have him : |((r : ℂ) * ζ).im| = r * |ζ.im| := by simp [abs_mul, abs_of_nonneg hr]
  rw [hre, him, mul_max_of_nonneg _ _ hr]

/-- Auxiliary Laplace-type cut-plane integral `∫₀^∞ e^{-s} / (s - z) ds` for `z ∉ [0, ∞)`. -/
def complexExpIntegralAux (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z)

/-- Cut-plane exponential integral `Ei(z) = -e^z ∫₀^∞ e^{-s} / (s - z) ds` analytic on
`{z : ℂ | -z ∈ Complex.slitPlane}` (`z ∉ [0, ∞)`), used in Section 5.4
(`\eqref{1419}`–`\eqref{1435}`). -/
def complexExpIntegral (z : ℂ) : ℂ :=
  -Complex.exp z * complexExpIntegralAux z

/-- Schwarz reflection `Ei(conj z) = conj (Ei(z))` for `complexExpIntegral`. -/
theorem complexExpIntegral_conj (z : ℂ) :
    complexExpIntegral (starRingEnd ℂ z) = starRingEnd ℂ (complexExpIntegral z) := by
  unfold complexExpIntegral complexExpIntegralAux
  rw [Complex.exp_conj, map_mul, map_neg]
  congr 1
  rw [← Complex.conjCLE_apply (∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z)),
    ← Complex.conjCLE.integral_comp_comm]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp only [Complex.conjCLE_apply, map_div₀, map_sub, Complex.conj_ofReal]

private lemma integral_Ioi_exp_neg_eq_one : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hd_exp : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-s)) s :=
    fun s _ ↦ (((hasDerivAt_id s).neg.exp).neg).congr_deriv (by simp)
  have ht_exp : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd_exp hexp_int ht_exp]
  simp

private lemma integrableOn_exp_neg_div_pow (k : ℕ) {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ k) (Ioi 0) := by
  have hd : 0 < slitDist z := slitDist_pos hz
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hcont : ContinuousOn (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ k) (Ioi 0) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s (hs : 0 < s) ↦ ?_
    have hne : (s : ℂ) - z ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hd (slitDist_le_norm_sub hs.le))
    exact pow_ne_zero k hne
  refine (hexp_int.const_mul ((slitDist z)⁻¹ ^ k)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [norm_div, Complex.norm_of_nonneg (Real.exp_nonneg _), norm_pow]
  have hpow : slitDist z ^ k ≤ ‖(s : ℂ) - z‖ ^ k :=
    pow_le_pow_left₀ hd.le (slitDist_le_norm_sub hs.le) k
  calc
    Real.exp (-s) / ‖(s : ℂ) - z‖ ^ k
      ≤ Real.exp (-s) / slitDist z ^ k :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hd k) hpow
    _ = (slitDist z)⁻¹ ^ k * Real.exp (-s) := by rw [inv_pow]; ring

private lemma complexExpIntegralAux_ibp {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    complexExpIntegralAux z +
      ∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2 = -z⁻¹ := by
  have hd : 0 < slitDist z := slitDist_pos hz
  have hz_ne : z ≠ 0 := by
    have h0 := slitDist_le_norm_sub (z := z) le_rfl
    simp only [Complex.ofReal_zero, zero_sub, norm_neg] at h0
    exact norm_pos_iff.mp (lt_of_lt_of_le hd h0)
  let F : ℝ → ℂ := fun s ↦ -(Real.exp (-s) : ℂ) / ((s : ℂ) - z)
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt F
        ((Real.exp (-s) : ℂ) / ((s : ℂ) - z) + (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2) s := by
    intro s hs
    have hsz_ne : (s : ℂ) - z ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hd (slitDist_le_norm_sub hs))
    have hexp : HasDerivAt (fun u : ℝ ↦ -(Real.exp (-u) : ℂ)) (Real.exp (-s) : ℂ) s := by
      have hr : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
        ((hasDerivAt_id s).neg.exp).congr_deriv (by simp)
      exact (Complex.ofRealCLM.hasDerivAt.scomp s hr).neg.congr_deriv (by simp)
    have hden : HasDerivAt (fun u : ℝ ↦ (u : ℂ) - z) 1 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const z
    refine (hexp.div hden hsz_ne).congr_deriv ?_
    field_simp [hsz_ne]
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ (slitDist z)⁻¹ * Real.exp (-s)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      dsimp only [F]
      rw [norm_div, norm_neg, Complex.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        Real.exp (-s) / ‖(s : ℂ) - z‖
          ≤ Real.exp (-s) / slitDist z :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) hd (slitDist_le_norm_sub hs)
        _ = (slitDist z)⁻¹ * Real.exp (-s) := by ring
    · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (slitDist z)⁻¹
  have hint1 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / ((s : ℂ) - z)) (Ioi 0) :=
    (integrableOn_exp_neg_div_pow 1 hz).congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
  have hint2 := integrableOn_exp_neg_div_pow 2 hz
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) htop
  rw [MeasureTheory.integral_add hint1 hint2] at hibp
  unfold complexExpIntegralAux
  rw [hibp]
  dsimp only [F]
  simp

private lemma hasDerivAt_complexExpIntegralAux {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt complexExpIntegralAux
      (∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2) z := by
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have hd : 0 < slitDist z := slitDist_pos hz
  let δ : ℝ := slitDist z / 2
  have hδ : 0 < δ := half_pos hd
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  refine squeeze_zero_norm' (a := fun w : ℂ ↦ ‖w - z‖ / δ ^ 3) ?_ ?_
  · have hball : Metric.ball z δ ∈ 𝓝[≠] z :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hne
    have hw_dist : ‖w - z‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have hw_slit : -w ∈ Complex.slitPlane := by
      by_contra hnot
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
      simp only [Complex.neg_re, neg_nonpos, Complex.neg_im, neg_eq_zero] at hnot
      have hw_re : 0 ≤ w.re := hnot.1
      have hw_im : w.im = 0 := hnot.2
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw_im])
      have hws : slitDist z ≤ ‖w - z‖ := by
        rw [hw_eq]
        exact slitDist_le_norm_sub hw_re
      dsimp only [δ] at hw_dist
      linarith
    have hint_w : IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / ((s : ℂ) - w)) (Ioi 0) :=
      (integrableOn_exp_neg_div_pow 1 hw_slit).congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
    have hint_z : IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / ((s : ℂ) - z)) (Ioi 0) :=
      (integrableOn_exp_neg_div_pow 1 hz).congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
    have hint_z2 := integrableOn_exp_neg_div_pow 2 hz
    have hint_quot : IntegrableOn
        (fun s : ℝ ↦
          ((Real.exp (-s) : ℂ) / ((s : ℂ) - w) - (Real.exp (-s) : ℂ) / ((s : ℂ) - z)) / (w - z))
        (Ioi 0) :=
      (Integrable.sub hint_w hint_z).div_const (w - z)
    have hwz_ne : w - z ≠ 0 := sub_ne_zero.mpr hne
    have hslope_eq :
        slope complexExpIntegralAux z w -
            ∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2 =
          ∫ s in Ioi (0 : ℝ),
            (Real.exp (-s) : ℂ) * (w - z) / (((s : ℂ) - z) ^ 2 * ((s : ℂ) - w)) := by
      rw [slope_def_field]
      unfold complexExpIntegralAux
      rw [← MeasureTheory.integral_sub hint_w hint_z, ← MeasureTheory.integral_div,
        ← MeasureTheory.integral_sub hint_quot hint_z2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hsz_ne : (s : ℂ) - z ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hd (slitDist_le_norm_sub hs.le))
      have hsw_norm : δ ≤ ‖(s : ℂ) - w‖ := by
        have htri := norm_sub_norm_le ((s : ℂ) - z) (w - z)
        have heq : ((s : ℂ) - z) - (w - z) = (s : ℂ) - w := by ring
        rw [heq] at htri
        have hsz := slitDist_le_norm_sub (z := z) hs.le
        dsimp only [δ] at hw_dist ⊢
        linarith
      have hsw_ne : (s : ℂ) - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hsw_norm)
      field_simp [hwz_ne, hsz_ne, hsw_ne]
      ring
    rw [hslope_eq]
    have hpt_bound : ∀ s : ℝ, 0 < s →
        ‖(Real.exp (-s) : ℂ) * (w - z) / (((s : ℂ) - z) ^ 2 * ((s : ℂ) - w))‖ ≤
          (‖w - z‖ / δ ^ 3) * Real.exp (-s) := by
      intro s hs
      rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), norm_mul, norm_pow]
      have hsz : δ ≤ ‖(s : ℂ) - z‖ := by
        have h1 := slitDist_le_norm_sub (z := z) hs.le
        dsimp only [δ]; linarith
      have hsw : δ ≤ ‖(s : ℂ) - w‖ := by
        have htri := norm_sub_norm_le ((s : ℂ) - z) (w - z)
        have heq : ((s : ℂ) - z) - (w - z) = (s : ℂ) - w := by ring
        rw [heq] at htri
        have h1 := slitDist_le_norm_sub (z := z) hs.le
        dsimp only [δ] at hw_dist ⊢
        linarith
      have hden : δ ^ 3 ≤ ‖(s : ℂ) - z‖ ^ 2 * ‖(s : ℂ) - w‖ := by
        calc
          δ ^ 3 = δ ^ 2 * δ := by ring
          _ ≤ ‖(s : ℂ) - z‖ ^ 2 * ‖(s : ℂ) - w‖ :=
            mul_le_mul (pow_le_pow_left₀ hδ.le hsz 2) hsw hδ.le (by positivity)
      calc
        Real.exp (-s) * ‖w - z‖ / (‖(s : ℂ) - z‖ ^ 2 * ‖(s : ℂ) - w‖)
          ≤ Real.exp (-s) * ‖w - z‖ / δ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (‖w - z‖ / δ ^ 3) * Real.exp (-s) := by ring
    have hint_diff : IntegrableOn
        (fun s : ℝ ↦ (Real.exp (-s) : ℂ) * (w - z) / (((s : ℂ) - z) ^ 2 * ((s : ℂ) - w)))
        (Ioi 0) := by
      have hcont : ContinuousOn
          (fun s : ℝ ↦ (Real.exp (-s) : ℂ) * (w - z) / (((s : ℂ) - z) ^ 2 * ((s : ℂ) - w)))
          (Ioi 0) := by
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s (hs : 0 < s) ↦ ?_
        have hsz_ne : (s : ℂ) - z ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le hd (slitDist_le_norm_sub hs.le))
        have hsw_ne : (s : ℂ) - w ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (slitDist_pos hw_slit) (slitDist_le_norm_sub hs.le))
        exact mul_ne_zero (pow_ne_zero 2 hsz_ne) hsw_ne
      refine (hexp_int.const_mul (‖w - z‖ / δ ^ 3)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      exact hpt_bound s hs
    calc
      ‖∫ s in Ioi (0 : ℝ),
          (Real.exp (-s) : ℂ) * (w - z) / (((s : ℂ) - z) ^ 2 * ((s : ℂ) - w))‖
        ≤ ∫ s in Ioi (0 : ℝ),
            ‖(Real.exp (-s) : ℂ) * (w - z) / (((s : ℂ) - z) ^ 2 * ((s : ℂ) - w))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi (0 : ℝ), (‖w - z‖ / δ ^ 3) * Real.exp (-s) := by
          refine MeasureTheory.integral_mono_ae hint_diff.norm (hexp_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          exact hpt_bound s hs
      _ = ‖w - z‖ / δ ^ 3 := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_eq_one, mul_one]
  · have hc : Continuous (fun w : ℂ ↦ ‖w - z‖ / δ ^ 3) := by fun_prop
    have ht := (hc.tendsto z).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    simpa using ht

/-- Complex derivative `d/dz Ei(z) = e^z / z` for every `z : ℂ` outside the non-negative branch cut
(`-z ∈ Complex.slitPlane`, Section 5.4, lines 1417–1419). -/
theorem hasDerivAt_complexExpIntegral {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt complexExpIntegral (Complex.exp z / z) z := by
  rw [show complexExpIntegral = fun w : ℂ ↦ -Complex.exp w * complexExpIntegralAux w from rfl]
  have hd := ((Complex.hasDerivAt_exp z).neg).mul (hasDerivAt_complexExpIntegralAux hz)
  refine hd.congr_deriv ?_
  have hibp := eq_sub_of_add_eq' (complexExpIntegralAux_ibp hz)
  rw [hibp]
  simp only [Pi.neg_apply]
  ring

/-- Radial large-argument asymptotic `Ei(r ζ) / (e^{r ζ} / (r ζ)) → 1` as `r → +∞` for every ray
direction `ζ : ℂ` outside `[0, ∞)` (`-ζ ∈ Complex.slitPlane`, line 1430). -/
theorem tendsto_complexExpIntegral_div {ζ : ℂ} (hζ : -ζ ∈ Complex.slitPlane) :
    Tendsto
      (fun r : ℝ ↦
        complexExpIntegral ((r : ℂ) * ζ) / (Complex.exp ((r : ℂ) * ζ) / ((r : ℂ) * ζ)))
      atTop (𝓝 1) := by
  have hd : 0 < slitDist ζ := slitDist_pos hζ
  have hζ_ne : ζ ≠ 0 := by
    have h0 := slitDist_le_norm_sub (z := ζ) le_rfl
    simp only [Complex.ofReal_zero, zero_sub, norm_neg] at h0
    exact norm_pos_iff.mp (lt_of_lt_of_le hd h0)
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hdiff_zero :
      Tendsto
        (fun r : ℝ ↦
          complexExpIntegral ((r : ℂ) * ζ) / (Complex.exp ((r : ℂ) * ζ) / ((r : ℂ) * ζ)) - 1)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ (‖ζ‖ / slitDist ζ ^ 2) * r⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      let z : ℂ := (r : ℂ) * ζ
      have hz_slit : -z ∈ Complex.slitPlane := by
        have hsd : 0 < slitDist z := by rw [slitDist_mul_ofReal hr.le]; positivity
        rw [Complex.mem_slitPlane_iff]
        unfold slitDist at hsd
        rcases lt_max_iff.mp hsd with hre | him
        · left; simpa using hre
        · right; simpa using abs_pos.mp him
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hz_ne : z ≠ 0 := mul_ne_zero hr_ne hζ_ne
      have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
      have hibp := eq_sub_of_add_eq (complexExpIntegralAux_ibp hz_slit)
      have halg :
          complexExpIntegral z / (Complex.exp z / z) - 1 =
            z * ∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2 := by
        unfold complexExpIntegral
        rw [hibp]
        field_simp [hz_ne, hexp_ne]
        ring
      change ‖complexExpIntegral z / (Complex.exp z / z) - 1‖ ≤ _
      rw [halg, norm_mul]
      have hint2 := integrableOn_exp_neg_div_pow 2 hz_slit
      have hint_bound :
          ‖∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2‖ ≤
            (slitDist z)⁻¹ ^ 2 := by
        calc
          ‖∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2‖
            ≤ ∫ s in Ioi (0 : ℝ), ‖(Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ s in Ioi (0 : ℝ), (slitDist z)⁻¹ ^ 2 * Real.exp (-s) := by
              refine MeasureTheory.integral_mono_ae hint2.norm (hexp_int.const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
              rw [norm_div, Complex.norm_of_nonneg (Real.exp_nonneg _), norm_pow]
              have hsd_pos : 0 < slitDist z := by rw [slitDist_mul_ofReal hr.le]; positivity
              have hpow : slitDist z ^ 2 ≤ ‖(s : ℂ) - z‖ ^ 2 :=
                pow_le_pow_left₀ hsd_pos.le (slitDist_le_norm_sub hs.le) 2
              calc
                Real.exp (-s) / ‖(s : ℂ) - z‖ ^ 2
                  ≤ Real.exp (-s) / slitDist z ^ 2 :=
                    div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hsd_pos 2) hpow
                _ = (slitDist z)⁻¹ ^ 2 * Real.exp (-s) := by rw [inv_pow]; ring
          _ = (slitDist z)⁻¹ ^ 2 := by
              rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_eq_one, mul_one]
      calc
        ‖z‖ * ‖∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) / ((s : ℂ) - z) ^ 2‖
          ≤ ‖z‖ * (slitDist z)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hint_bound (norm_nonneg z)
        _ = (‖ζ‖ / slitDist ζ ^ 2) * r⁻¹ := by
            dsimp only [z]
            rw [norm_mul, Complex.norm_of_nonneg hr.le, slitDist_mul_ofReal hr.le]
            field_simp [hr.ne', hd.ne']
    · simpa using tendsto_inv_atTop_zero.const_mul (‖ζ‖ / slitDist ζ ^ 2)
  have hadd := hdiff_zero.add (tendsto_const_nhds (x := (1 : ℂ)))
  rw [zero_add] at hadd
  exact hadd.congr fun r ↦ sub_add_cancel _ _

/-- Small-argument logarithmic singularity `Ei(r ζ) - log r → L` as `r → 0⁺` for every ray
direction `ζ : ℂ` outside `[0, ∞)` (`-ζ ∈ Complex.slitPlane`, lines 1425–1427). -/
theorem exists_tendsto_complexExpIntegral_sub_log {ζ : ℂ} (hζ : -ζ ∈ Complex.slitPlane) :
    ∃ L : ℂ,
      Tendsto (fun r : ℝ ↦ complexExpIntegral ((r : ℂ) * ζ) - (Real.log r : ℂ))
        (𝓝[>] 0) (𝓝 L) := by
  have hd : 0 < slitDist ζ := slitDist_pos hζ
  have hζ_ne : ζ ≠ 0 := by
    have h0 := slitDist_le_norm_sub (z := ζ) le_rfl
    simp only [Complex.ofReal_zero, zero_sub, norm_neg] at h0
    exact norm_pos_iff.mp (lt_of_lt_of_le hd h0)
  let ker : ℝ → ℂ := fun t ↦
    if t = 0 then ζ else (Complex.exp ((t : ℂ) * ζ) - 1) / (t : ℂ)
  have hker_cont : Continuous ker := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [ContinuousAt]
      simp only [ker, ↓reduceIte]
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ζ) ζ 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ζ
      have hd_zero := (Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * ζ)).scomp (0 : ℝ) hlin
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, mul_one] at hd_zero
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd_zero
      rw [Metric.tendsto_nhdsWithin_nhds] at hslope
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hslope ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simpa using hε
      · simp only [hs0, ↓reduceIte]
        have hs_slope : slope (fun u : ℝ ↦ Complex.exp ((u : ℂ) * ζ)) 0 s =
            (Complex.exp ((s : ℂ) * ζ) - 1) / (s : ℂ) := by
          rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv,
            Complex.ofReal_zero, zero_mul, Complex.exp_zero, inv_mul_eq_div]
        rw [← hs_slope]
        exact hball hs0 hs
    · have hc_ne : ContinuousAt (fun s : ℝ ↦ (Complex.exp ((s : ℂ) * ζ) - 1) / (s : ℂ)) t := by
        have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
        fun_prop (disch := exact ht_c)
      refine hc_ne.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds ht] with s hs
      simp [ker, hs]
  let h : ℝ → ℂ := fun r ↦ complexExpIntegral ((r : ℂ) * ζ) - (Real.log r : ℂ)
  have hh_ftc : ∀ r : ℝ, 0 < r → h r = h 1 + ∫ t in (1 : ℝ)..r, ker t := by
    intro r hr
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) r, HasDerivAt h (ker t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (lt_min one_pos hr) (inf_le_iff.mpr (by
        rcases le_total 1 r with hle | hle
        · left; rw [uIcc_of_le hle] at ht; exact ht.1
        · right; rw [uIcc_of_ge hle] at ht; exact ht.1))
      have ht_slit : -((t : ℂ) * ζ) ∈ Complex.slitPlane := by
        have hsd : 0 < slitDist ((t : ℂ) * ζ) := by
          rw [slitDist_mul_ofReal ht_pos.le]; positivity
        rw [Complex.mem_slitPlane_iff]
        unfold slitDist at hsd
        rcases lt_max_iff.mp hsd with hre | him
        · left; simpa using hre
        · right; simpa using abs_pos.mp him
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ζ) ζ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
      have hei := (hasDerivAt_complexExpIntegral ht_slit).scomp t hlin
      have hlog := Complex.ofRealCLM.hasDerivAt.scomp t (Real.hasDerivAt_log ht_pos.ne')
      dsimp only [h]
      refine (hei.sub hlog).congr_deriv ?_
      simp only [ker, ht_pos.ne', ↓reduceIte, Complex.ofRealCLM_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_one]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      rw [Complex.ofReal_inv]
      field_simp [ht_c, hζ_ne]
    have hftc := integral_eq_sub_of_hasDerivAt hderiv (hker_cont.intervalIntegrable (1 : ℝ) r)
    exact eq_add_of_sub_eq' hftc.symm
  refine ⟨h 1 + ∫ t in (1 : ℝ)..0, ker t, ?_⟩
  have hprim_cont : Continuous (fun r : ℝ ↦ h 1 + ∫ t in (1 : ℝ)..r, ker t) :=
    continuous_const.add (continuous_primitive (fun a b ↦ hker_cont.intervalIntegrable a b) 1)
  have hlim := (hprim_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (hh_ftc r hr).symm

end Papers.arxiv_2509_14763

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.Instances.AddCircle.Lift

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.Deriv.AddCircle

/-!
# Sundman Circle Reparametrization, Covering Lifts, and Winding Numbers

This module develops the complex squaring cover, the nonlocal Sundman / Levi-Civita circle time
reparametrization, the blown-up curve and its chain-rule and integral identities (in both the
regular and isolated-collision regimes), and integer winding numbers and smooth
periodic/antiperiodic square-root lifts of planar loops avoiding the origin for Urs Frauenfelder,
*Periodic orbits in time-dependent planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09209.complexSquaring`, `Papers.arxiv_2503_09209.squaringPreimage`:
  the complex squaring map $z \mapsto z^2$ and preimages under it.
* `Papers.arxiv_2503_09209.normSqIntegral`, `Papers.arxiv_2503_09209.reparamLift`,
  `Papers.arxiv_2503_09209.circleReparam`: the $L^2$ norm-squared integral over $[0, 1]$, the
  real Sundman time-reparametrization lift, and the induced circle map on `UnitAddCircle`.
* `Papers.arxiv_2503_09209.reparamInvLift`,
  `Papers.arxiv_2503_09209.circleReparamHomeomorph`,
  `Papers.arxiv_2503_09209.circleReparamDiffeomorph`: the inverse lift, circle homeomorphism
  in the isolated-zeros regime, and smooth circle diffeomorphism in the nonvanishing regime.
* `Papers.arxiv_2503_09209.blownUpCurve`: the blown-up curve $q_z(t) = z(\tau_z(t))^2$ and its
  first/second derivatives and action-integral change-of-variables identities.
* `Papers.arxiv_2503_09209.curveWindingInt`,
  `Papers.arxiv_2503_09209.exists_contDiff_sqrt_lift`: integer winding number of a smooth
  1-periodic nonvanishing complex loop and existence/uniqueness of smooth periodic or antiperiodic
  square-root lifts according to winding parity.

## Source correspondence

* Section 3 (`\label{blow}`, eqs. `\label{dertau}`–`\label{ener}`): `complexSquaring`,
  `squaringPreimage`, `reparamLift`, `reparamInvLift`, `blownUpCurve`, and integral identities.
* Section 5 (`\label{regular}`, eq. `\label{dotdot}`): `deriv_deriv_blownUpCurve`.
* Section 6 (`\label{coll}`, eq. `\label{inflection}`): isolated-collision monotonicity,
  derivatives of `reparamLift` up to third order, and circle homeomorphism.
* Section 7: `curveWindingInt`, `exists_contDiff_sqrt_lift`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2503_09209

local instance instFactZeroLtOneTimeReparam : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Complex Squaring Map and Preimages -/

/-- The complex squaring map $\varsigma(z) = z^2$. -/
def complexSquaring (z : ℂ) : ℂ := z ^ 2

theorem complexSquaring_def (z : ℂ) : complexSquaring z = z ^ 2 := by rfl

@[simp, grind =]
theorem complexSquaring_apply (z : ℂ) : complexSquaring z = z ^ 2 := by rfl

/-- The complex squaring map is smooth over `ℝ`. -/
theorem contDiff_complexSquaring {n : ℕ∞ω} : ContDiff ℝ n complexSquaring :=
  contDiff_id.pow 2

/-- Preimage of a subset $S \subset \mathbb{C}$ under the complex squaring map. -/
def squaringPreimage (S : Set ℂ) : Set ℂ := complexSquaring ⁻¹' S

theorem squaringPreimage_def (S : Set ℂ) : squaringPreimage S = complexSquaring ⁻¹' S := by rfl

@[simp, grind =]
theorem mem_squaringPreimage {S : Set ℂ} {z : ℂ} :
    z ∈ squaringPreimage S ↔ z ^ 2 ∈ S := by
  simp [squaringPreimage]

/-- The preimage of an open set under the complex squaring map is open. -/
theorem isOpen_squaringPreimage {S : Set ℂ} (hS : IsOpen S) : IsOpen (squaringPreimage S) :=
  hS.preimage (contDiff_complexSquaring (n := ∞)).continuous

/-- Removing the origin from $Q_0$ removes the origin from its squaring preimage. -/
theorem zero_notMem_squaringPreimage_sdiff_zero (Q₀ : Set ℂ) :
    (0 : ℂ) ∉ squaringPreimage (Q₀ \ {0}) := by
  simp

/-- If $Q_0 \subset \mathbb{C}$ is an open neighborhood of $0$, then $0$ lies in the closure of
$\varsigma^{-1}(Q_0 \setminus \{0\})$. -/
theorem zero_mem_closure_squaringPreimage {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) (h0 : (0 : ℂ) ∈ Q₀) :
    (0 : ℂ) ∈ closure (squaringPreimage (Q₀ \ {0})) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hQ₀ 0 h0
  set r := min (ε / 2) (Real.sqrt (δ / 2))
  have hr_pos : 0 < r := lt_min (half_pos hε) (Real.sqrt_pos.mpr (half_pos hδ))
  refine ⟨(r : ℂ), ?_, ?_⟩
  · rw [mem_squaringPreimage, Set.mem_sdiff, mem_singleton_iff]
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
      have hr_le : r ≤ Real.sqrt (δ / 2) := min_le_right _ _
      have hsq : r ^ 2 ≤ δ / 2 := by
        calc r ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
          _ = δ / 2 := Real.sq_sqrt (half_pos hδ).le
      linarith
    · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hr_le : r ≤ ε / 2 := min_le_left _ _
    linarith

/-- If $0 \in Q_0$, the squaring preimage of $Q_0$ is the union of the squaring preimage of
$Q_0 \setminus \{0\}$ and $\{0\}$. -/
theorem squaringPreimage_eq_union_zero {Q₀ : Set ℂ} (h0 : (0 : ℂ) ∈ Q₀) :
    squaringPreimage Q₀ = squaringPreimage (Q₀ \ {0}) ∪ {0} := by
  ext z
  simp only [mem_squaringPreimage, Set.mem_sdiff, mem_singleton_iff, mem_union]
  by_cases hz : z = 0
  · subst hz
    simp [h0]
  · simp [hz]

/-! ### 2. Sundman / Levi-Civita Time Reparametrization -/

/-- The $L^2$ norm-squared integral $\int_0^1 |z(s)|^2 \, ds$ of a curve $z : \mathbb{R} \to
\mathbb{C}$ over $[0, 1]$. -/
noncomputable def normSqIntegral (z : ℝ → ℂ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ‖z s‖ ^ 2

theorem normSqIntegral_def (z : ℝ → ℂ) :
    normSqIntegral z = ∫ s in (0 : ℝ)..1, ‖z s‖ ^ 2 := by rfl

@[simp]
theorem normSqIntegral_neg (z : ℝ → ℂ) :
    normSqIntegral (-z) = normSqIntegral z := by
  simp [normSqIntegral]

/-- The norm-squared integral is nonnegative for any curve. -/
theorem normSqIntegral_nonneg (z : ℝ → ℂ) : 0 ≤ normSqIntegral z :=
  intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg ‖z s‖

/-- For a continuous curve $z$ not identically zero on $[0, 1]$, `0 < normSqIntegral z`. -/
theorem normSqIntegral_pos_of_exists_ne_zero {z : ℝ → ℂ} (hz : Continuous z)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hne : z τ₀ ≠ 0) :
    0 < normSqIntegral z :=
  intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun s _ ↦ sq_nonneg _)
    ⟨τ₀, hτ₀, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩

/-- For a continuous curve $z$ that never vanishes, `0 < normSqIntegral z`. -/
theorem normSqIntegral_pos_of_ne_zero {z : ℝ → ℂ} (hz : Continuous z) (hne : ∀ τ, z τ ≠ 0) :
    0 < normSqIntegral z :=
  normSqIntegral_pos_of_exists_ne_zero hz ⟨le_rfl, zero_le_one⟩ (hne 0)

/-- The real Sundman time-reparametrization lift
$t_z(\tau) = \frac{1}{\|z\|_{L^2}^2} \int_0^\tau |z(s)|^2 \, ds$. -/
noncomputable def reparamLift (z : ℝ → ℂ) (τ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..τ, ‖z s‖ ^ 2) / normSqIntegral z

theorem reparamLift_def (z : ℝ → ℂ) (τ : ℝ) :
    reparamLift z τ = (∫ s in (0 : ℝ)..τ, ‖z s‖ ^ 2) / normSqIntegral z := by rfl

@[simp]
theorem reparamLift_neg (z : ℝ → ℂ) (τ : ℝ) :
    reparamLift (-z) τ = reparamLift z τ := by
  simp [reparamLift]

@[simp, grind =]
theorem reparamLift_zero (z : ℝ → ℂ) : reparamLift z 0 = 0 := by
  simp [reparamLift]

/-- When `normSqIntegral z ≠ 0`, `reparamLift z 1 = 1`. -/
theorem reparamLift_one {z : ℝ → ℂ} (hnorm : normSqIntegral z ≠ 0) :
    reparamLift z 1 = 1 := by
  rw [reparamLift_def, ← normSqIntegral_def, div_self hnorm]

private lemma periodic_norm_sq {z : ℝ → ℂ} (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) :
    Periodic (fun s ↦ ‖z s‖ ^ 2) 1 := fun s ↦ by
  simp [hper s]

/-- Degree-one shift property of `reparamLift` for curves with 1-periodic norm. -/
theorem reparamLift_add_one {z : ℝ → ℂ} (hz : Continuous z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hnorm : normSqIntegral z ≠ 0) (τ : ℝ) :
    reparamLift z (τ + 1) = reparamLift z τ + 1 := by
  have hcont : Continuous (fun s ↦ ‖z s‖ ^ 2) := by fun_prop
  have hint1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 τ)
    (hcont.intervalIntegrable (μ := volume) τ (τ + 1))
  have hper_int : ∫ s in τ..(τ + 1), ‖z s‖ ^ 2 = normSqIntegral z := by
    simpa [normSqIntegral_def, zero_add] using
      (periodic_norm_sq hper).intervalIntegral_add_eq τ 0
  rw [reparamLift_def, reparamLift_def, ← hint1, hper_int, add_div, div_self hnorm]

/-- Integer-shift equivariance of `reparamLift` for curves with 1-periodic norm. -/
theorem reparamLift_add_int {z : ℝ → ℂ} (hz : Continuous z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hnorm : normSqIntegral z ≠ 0) (τ : ℝ) (k : ℤ) :
    reparamLift z (τ + k) = reparamLift z τ + k := by
  simpa using AddCircle.lift_add_int_mul (T := 1) (reparamLift_add_one hz hper hnorm) τ k

private lemma circle_coe_reparamLift_periodic {z : ℝ → ℂ} (hz : Continuous z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hnorm : normSqIntegral z ≠ 0) :
    Periodic (fun τ : ℝ ↦ (reparamLift z τ : UnitAddCircle)) 1 := fun τ ↦ by
  change (reparamLift z (τ + 1) : UnitAddCircle) = (reparamLift z τ : UnitAddCircle)
  rw [reparamLift_add_one hz hper hnorm, AddCircle.coe_add_period]

/-- The induced circle reparametrization $t_z : S^1 \to S^1$, totalized to `0` outside the
domain of curves whose circle-valued Sundman lift is 1-periodic. -/
noncomputable def circleReparam (z : ℝ → ℂ) : UnitAddCircle → UnitAddCircle :=
  @dite _ (Periodic (fun τ : ℝ ↦ (reparamLift z τ : UnitAddCircle)) 1)
    (Classical.propDecidable _) (fun h ↦ h.lift) (fun _ ↦ 0)

theorem circleReparam_def (z : ℝ → ℂ) :
    circleReparam z =
      @dite _ (Periodic (fun τ : ℝ ↦ (reparamLift z τ : UnitAddCircle)) 1)
        (Classical.propDecidable _) (fun h ↦ h.lift) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem circleReparam_coe {z : ℝ → ℂ} (hz : Continuous z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hnorm : normSqIntegral z ≠ 0) (τ : ℝ) :
    circleReparam z (τ : UnitAddCircle) = (reparamLift z τ : UnitAddCircle) := by
  have hp := circle_coe_reparamLift_periodic hz hper hnorm
  have heq : circleReparam z = hp.lift := by
    rw [circleReparam_def]
    split_ifs
    rfl
  rw [heq]
  exact hp.lift_coe τ

@[simp]
theorem circleReparam_zero {z : ℝ → ℂ} (hz : Continuous z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hnorm : normSqIntegral z ≠ 0) :
    circleReparam z 0 = 0 := by
  simpa using circleReparam_coe hz hper hnorm 0

@[simp]
theorem circleReparam_neg (z : ℝ → ℂ) :
    circleReparam (-z) = circleReparam z := by
  have heq : reparamLift (-z) = reparamLift z := funext (reparamLift_neg z)
  rw [circleReparam_def, circleReparam_def, heq]

/-- Continuity of the circle reparametrization for continuous $z$ with 1-periodic norm and
`normSqIntegral z ≠ 0`. -/
theorem continuous_circleReparam {z : ℝ → ℂ} (hz : Continuous z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hnorm : normSqIntegral z ≠ 0) :
    Continuous (circleReparam z) := by
  have hcont_norm : Continuous (fun s ↦ ‖z s‖ ^ 2) := by fun_prop
  have hdiff : Differentiable ℝ (fun τ ↦ ∫ s in (0 : ℝ)..τ, ‖z s‖ ^ 2) :=
    intervalIntegral.differentiable_integral_of_continuous hcont_norm
  have hcont_lift : Continuous (reparamLift z) := hdiff.continuous.div_const _
  exact AddCircle.continuous_of_lift hcont_lift (circleReparam_coe hz hper hnorm)

/-- First derivative of `reparamLift` for any continuous curve $z$. -/
theorem hasDerivAt_reparamLift {z : ℝ → ℂ} (hz : Continuous z) (τ : ℝ) :
    HasDerivAt (reparamLift z) (‖z τ‖ ^ 2 / normSqIntegral z) τ := by
  have hcont : Continuous (fun s ↦ ‖z s‖ ^ 2) := by fun_prop
  exact ((hcont.integral_hasStrictDerivAt 0 τ).hasDerivAt).div_const (normSqIntegral z)

/-- Formula for `deriv (reparamLift z) τ` for a continuous curve $z$. -/
theorem deriv_reparamLift {z : ℝ → ℂ} (hz : Continuous z) (τ : ℝ) :
    deriv (reparamLift z) τ = ‖z τ‖ ^ 2 / normSqIntegral z :=
  (hasDerivAt_reparamLift hz τ).deriv

private lemma contDiff_norm_sq_complex {z : ℝ → ℂ} {n : ℕ∞} (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun τ ↦ ‖z τ‖ ^ 2) := by
  have heq : (fun τ ↦ ‖z τ‖ ^ 2) = fun τ ↦ (z τ).re ^ 2 + (z τ).im ^ 2 := by
    ext τ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  exact ((Complex.reCLM.contDiff.comp hz).pow 2).add ((Complex.imCLM.contDiff.comp hz).pow 2)

/-- Smoothness of `reparamLift z` when $z$ is smooth. -/
theorem contDiff_reparamLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (reparamLift z) := by
  have hprim : ContDiff ℝ ∞ (fun τ ↦ ∫ s in (0 : ℝ)..τ, ‖z s‖ ^ 2) :=
    contDiff_infty_iff_deriv.2
      ⟨fun τ ↦ ((hz.continuous.norm.pow 2 |>.integral_hasStrictDerivAt 0 τ).hasDerivAt
          |>.differentiableAt),
        (funext fun τ ↦
          (hz.continuous.norm.pow 2 |>.integral_hasStrictDerivAt 0 τ).hasDerivAt.deriv) ▸
          contDiff_norm_sq_complex hz⟩
  exact hprim.div_const (normSqIntegral z)

/-- Smoothness of `circleReparam z` on `UnitAddCircle` when $z$ is smooth, has 1-periodic norm,
and satisfies `normSqIntegral z ≠ 0`. -/
theorem contMDiff_circleReparam {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hnorm : normSqIntegral z ≠ 0) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (circleReparam z) :=
  AddCircle.contMDiff_of_comp_coe_eq (funext (circleReparam_coe hz.continuous hper hnorm))
    (contDiff_reparamLift hz)

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {τ : ℝ}
    (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f τ * starRingEnd ℂ f').re) τ := by
  have heq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im τ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hf
  have hsum := (hre.mul hre).add (him.mul him)
  refine hsum.congr_deriv ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Second derivative of `reparamLift z` for a smooth curve $z$. -/
theorem deriv_deriv_reparamLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (τ : ℝ) :
    deriv (deriv (reparamLift z)) τ =
      2 * (z τ * starRingEnd ℂ (deriv z τ)).re / normSqIntegral z := by
  have hd1 : deriv (reparamLift z) = fun s ↦ ‖z s‖ ^ 2 / normSqIntegral z :=
    funext (deriv_reparamLift hz.continuous)
  rw [hd1]
  have hdz : HasDerivAt z (deriv z τ) τ :=
    (hz.differentiable (by simp)).differentiableAt.hasDerivAt
  exact ((hasDerivAt_norm_sq_complex hdz).div_const (normSqIntegral z)).deriv

/-- Third derivative of `reparamLift z` for a smooth curve $z$. -/
theorem deriv_deriv_deriv_reparamLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (τ : ℝ) :
    deriv (deriv (deriv (reparamLift z))) τ =
      2 * (‖deriv z τ‖ ^ 2 + (z τ * starRingEnd ℂ (deriv (deriv z) τ)).re) / normSqIntegral z := by
  have hd2 : deriv (deriv (reparamLift z)) =
      fun s ↦ 2 * ((z s).re * (deriv z s).re + (z s).im * (deriv z s).im) / normSqIntegral z := by
    ext s
    rw [deriv_deriv_reparamLift hz]
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hd2]
  have hdz : HasDerivAt z (deriv z τ) τ :=
    (hz.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcd_dz : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hddz : HasDerivAt (deriv z) (deriv (deriv z) τ) τ :=
    (hcd_dz.differentiable (by simp)).differentiableAt.hasDerivAt
  have hre_z : HasDerivAt (fun s ↦ (z s).re) (deriv z τ).re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hdz
  have him_z : HasDerivAt (fun s ↦ (z s).im) (deriv z τ).im τ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hdz
  have hre_dz : HasDerivAt (fun s ↦ (deriv z s).re) (deriv (deriv z) τ).re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hddz
  have him_dz : HasDerivAt (fun s ↦ (deriv z s).im) (deriv (deriv z) τ).im τ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hddz
  have hcomb := (((hre_z.mul hre_dz).add (him_z.mul him_dz)).const_mul 2).div_const
    (normSqIntegral z)
  refine hcomb.deriv.trans ?_
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- At a collision time $\tau_0$ where $z(\tau_0) = 0$ and $z'(\tau_0) \ne 0$, the first two
derivatives of `reparamLift z` vanish and the third derivative is strictly positive
(inflection-point property). -/
theorem inflection_reparamLift_of_eq_zero {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hpos : 0 < normSqIntegral z) {τ₀ : ℝ} (hz0 : z τ₀ = 0) (hdz0 : deriv z τ₀ ≠ 0) :
    deriv (reparamLift z) τ₀ = 0 ∧
      deriv (deriv (reparamLift z)) τ₀ = 0 ∧
      0 < deriv (deriv (deriv (reparamLift z))) τ₀ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [deriv_reparamLift hz.continuous, hz0]
  · simp [deriv_deriv_reparamLift hz, hz0]
  · rw [deriv_deriv_deriv_reparamLift hz, hz0, zero_mul, Complex.zero_re, add_zero]
    exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hdz0))) hpos

/-! ### 2b. Inverse Reparametrization, Circle Homeomorphism, and Diffeomorphism -/

private lemma norm_add_int_eq {z : ℝ → ℂ} (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (s : ℝ) (k : ℤ) :
    ‖z (s + k)‖ = ‖z s‖ := by
  simpa using (Periodic.int_mul (f := fun s ↦ ‖z s‖) (c := 1) hper k) s

private lemma finite_zeros_Ioo_of_finite_Icc {z : ℝ → ℂ} (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (a b : ℝ) :
    (Ioo a b ∩ {τ | z τ = 0}).Finite := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty hba.not_gt]
  set m : ℤ := ⌊a⌋
  set N : ℤ := ⌈b⌉ - ⌊a⌋
  have hsub : Ioo a b ∩ {τ | z τ = 0} ⊆
      ⋃ k ∈ Finset.Icc m (m + N),
        (fun s : ℝ ↦ s + (k : ℝ)) '' (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}) := by
    intro τ ⟨hτab, hz0⟩
    set k : ℤ := ⌊τ⌋
    refine mem_biUnion ?_ ⟨τ - k, ⟨⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩, ?_⟩, by ring⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      have hk1 : m ≤ k := Int.floor_mono hτab.1.le
      have hk2 : k ≤ ⌈b⌉ := (Int.floor_le_ceil τ).trans (Int.ceil_mono hτab.2.le)
      omega
    · rw [Set.mem_ofPred_eq, ← norm_eq_zero]
      have hsh := norm_add_int_eq hper (τ - k) k
      rw [sub_add_cancel] at hsh
      rw [← hsh, norm_eq_zero]
      exact hz0
  exact ((Finset.finite_toSet _).biUnion fun k _ ↦ hfin.image _).subset hsub

/-- When $z$ has 1-periodic norm, positive $L^2$ norm, and at most finitely many zeros in $[0, 1]$,
`reparamLift z` is strictly monotone on `ℝ`. -/
theorem strictMono_reparamLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    StrictMono (reparamLift z) := by
  have hmono : Monotone (reparamLift z) :=
    monotone_of_hasDerivAt_nonneg (hasDerivAt_reparamLift hz.continuous) fun τ ↦
      div_nonneg (sq_nonneg _) hpos.le
  intro a b hab
  by_contra hnot
  have heq_ab : reparamLift z a = reparamLift z b := le_antisymm (hmono hab.le) (not_lt.mp hnot)
  have hall_eq : ∀ τ ∈ Ioo a b, reparamLift z τ = reparamLift z a := fun τ hτ ↦
    le_antisymm ((hmono hτ.2.le).trans_eq heq_ab.symm) (hmono hτ.1.le)
  have hsub : Ioo a b ⊆ Ioo a b ∩ {τ | z τ = 0} := by
    intro τ hτ
    refine ⟨hτ, ?_⟩
    have hev : reparamLift z =ᶠ[𝓝 τ] fun _ ↦ reparamLift z a :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hτ) hall_eq
    have hd0 : deriv (reparamLift z) τ = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [deriv_reparamLift hz.continuous, div_eq_zero_iff] at hd0
    rcases hd0 with hsq | hn0
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact (hpos.ne' hn0).elim
  exact Set.Ioo_infinite hab ((finite_zeros_Ioo_of_finite_Icc hper hfin a b).subset hsub)

/-- When $z$ is continuous with 1-periodic norm and `0 < normSqIntegral z`, `reparamLift z` is
surjective on `ℝ`. -/
theorem surjective_reparamLift {z : ℝ → ℂ} (hz : Continuous z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z) :
    Surjective (reparamLift z) := by
  have hmono : Monotone (reparamLift z) :=
    monotone_of_hasDerivAt_nonneg (hasDerivAt_reparamLift hz) fun τ ↦
      div_nonneg (sq_nonneg _) hpos.le
  have hcont : Continuous (reparamLift z) :=
    (intervalIntegral.differentiable_integral_of_continuous (by fun_prop)).continuous.div_const _
  have hshift (k : ℤ) : reparamLift z k = k := by
    simpa [reparamLift_zero] using reparamLift_add_int hz hper hpos.ne' 0 k
  have htop : Tendsto (reparamLift z) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ⟨⌈b⌉, fun x hx ↦ ?_⟩
    calc b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
      _ = reparamLift z ⌈b⌉ := (hshift ⌈b⌉).symm
      _ ≤ reparamLift z x := hmono hx
  have hbot : Tendsto (reparamLift z) atBot atBot := by
    refine tendsto_atBot_atBot.2 fun b ↦ ⟨⌊b⌋, fun x hx ↦ ?_⟩
    calc reparamLift z x ≤ reparamLift z ⌊b⌋ := hmono hx
      _ = (⌊b⌋ : ℝ) := hshift ⌊b⌋
      _ ≤ b := Int.floor_le b
  exact hcont.surjective htop hbot

/-- The inverse real Sundman time-reparametrization lift $\tau_z = t_z^{-1} : \mathbb{R} \to
\mathbb{R}$, defined as the order-isomorphism inverse when `reparamLift z` is strictly monotone
and surjective, and `id` otherwise. -/
noncomputable def reparamInvLift (z : ℝ → ℂ) : ℝ → ℝ :=
  @dite _ (StrictMono (reparamLift z) ∧ Surjective (reparamLift z))
    (Classical.propDecidable _)
    (fun h ↦ ⇑(StrictMono.orderIsoOfSurjective (reparamLift z) h.1 h.2).symm)
    (fun _ ↦ id)

theorem reparamInvLift_def (z : ℝ → ℂ) :
    reparamInvLift z =
      @dite _ (StrictMono (reparamLift z) ∧ Surjective (reparamLift z))
        (Classical.propDecidable _)
        (fun h ↦ ⇑(StrictMono.orderIsoOfSurjective (reparamLift z) h.1 h.2).symm)
        (fun _ ↦ id) := by
  rfl

@[simp]
theorem reparamInvLift_neg (z : ℝ → ℂ) (t : ℝ) :
    reparamInvLift (-z) t = reparamInvLift z t := by
  have heq : reparamLift (-z) = reparamLift z := funext (reparamLift_neg z)
  exact congrFun (by rw [reparamInvLift_def, reparamInvLift_def, heq]) t

private lemma reparamInvLift_eq_orderIso_symm {z : ℝ → ℂ}
    (hmono : StrictMono (reparamLift z)) (hsurj : Surjective (reparamLift z)) :
    reparamInvLift z = ⇑(StrictMono.orderIsoOfSurjective (reparamLift z) hmono hsurj).symm := by
  rw [reparamInvLift_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hmono, hsurj⟩).elim

/-- Left-inverse identity `reparamInvLift z (reparamLift z τ) = τ` in the isolated-zeros regime. -/
theorem reparamInvLift_reparamLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (τ : ℝ) :
    reparamInvLift z (reparamLift z τ) = τ := by
  have hmono := strictMono_reparamLift hz hper hpos hfin
  have hsurj := surjective_reparamLift hz.continuous hper hpos
  rw [reparamInvLift_eq_orderIso_symm hmono hsurj]
  exact StrictMono.orderIsoOfSurjective_symm_apply_self (reparamLift z) hmono hsurj τ

/-- Right-inverse identity `reparamLift z (reparamInvLift z t) = t` in the isolated-zeros
regime. -/
theorem reparamLift_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (t : ℝ) :
    reparamLift z (reparamInvLift z t) = t := by
  have hmono := strictMono_reparamLift hz hper hpos hfin
  have hsurj := surjective_reparamLift hz.continuous hper hpos
  rw [reparamInvLift_eq_orderIso_symm hmono hsurj]
  exact (StrictMono.orderIsoOfSurjective (reparamLift z) hmono hsurj).apply_symm_apply t

/-- Strict monotonicity of `reparamInvLift z` in the isolated-zeros regime. -/
theorem strictMono_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    StrictMono (reparamInvLift z) := by
  have hmono := strictMono_reparamLift hz hper hpos hfin
  have hsurj := surjective_reparamLift hz.continuous hper hpos
  rw [reparamInvLift_eq_orderIso_symm hmono hsurj]
  exact (StrictMono.orderIsoOfSurjective (reparamLift z) hmono hsurj).symm.strictMono

/-- Continuity of `reparamInvLift z` in the isolated-zeros regime. -/
theorem continuous_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    Continuous (reparamInvLift z) := by
  have hmono := strictMono_reparamLift hz hper hpos hfin
  have hsurj := surjective_reparamLift hz.continuous hper hpos
  rw [reparamInvLift_eq_orderIso_symm hmono hsurj]
  exact (StrictMono.orderIsoOfSurjective (reparamLift z) hmono hsurj).toHomeomorph.symm.continuous

/-- Evaluation of `reparamInvLift z` at `0` in the isolated-zeros regime. -/
theorem reparamInvLift_zero {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    reparamInvLift z 0 = 0 := by
  simpa using reparamInvLift_reparamLift hz hper hpos hfin 0

/-- Evaluation of `reparamInvLift z` at `1` in the isolated-zeros regime. -/
theorem reparamInvLift_one {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    reparamInvLift z 1 = 1 := by
  have h1 := reparamInvLift_reparamLift hz hper hpos hfin 1
  rwa [reparamLift_one hpos.ne'] at h1

/-- Degree-one shift equivariance `reparamInvLift z (t + 1) = reparamInvLift z t + 1` in the
isolated-zeros regime. -/
theorem reparamInvLift_add_one {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (t : ℝ) :
    reparamInvLift z (t + 1) = reparamInvLift z t + 1 := by
  apply (strictMono_reparamLift hz hper hpos hfin).injective
  rw [reparamLift_reparamInvLift hz hper hpos hfin,
    reparamLift_add_one hz.continuous hper hpos.ne',
    reparamLift_reparamInvLift hz hper hpos hfin]

/-- Integer-shift equivariance of `reparamInvLift z` in the isolated-zeros regime. -/
theorem reparamInvLift_add_int {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (t : ℝ) (k : ℤ) :
    reparamInvLift z (t + k) = reparamInvLift z t + k := by
  simpa using AddCircle.lift_add_int_mul (T := 1) (reparamInvLift_add_one hz hper hpos hfin) t k

/-- The Sundman circle homeomorphism $t_z : S^1 \simeq_{\mathrm{top}} S^1$ in the isolated-zeros
regime. -/
noncomputable def circleReparamHomeomorph {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    UnitAddCircle ≃ₜ UnitAddCircle :=
  AddCircle.homeomorphOfLift (circleReparam z)
    (strictMono_reparamLift hz hper hpos hfin)
    (contDiff_reparamLift hz).continuous
    (reparamLift_add_one hz.continuous hper hpos.ne')
    (circleReparam_coe hz.continuous hper hpos.ne')

@[simp]
theorem coe_circleReparamHomeomorph {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    ⇑(circleReparamHomeomorph hz hper hpos hfin) = circleReparam z :=
  AddCircle.coe_homeomorphOfLift _ _ _ _

/-- The inverse of `circleReparamHomeomorph` lifts to `reparamInvLift z`. -/
@[simp]
theorem circleReparamHomeomorph_symm_coe {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (t : ℝ) :
    (circleReparamHomeomorph hz hper hpos hfin).symm (t : UnitAddCircle) =
      (reparamInvLift z t : UnitAddCircle) := by
  set e := circleReparamHomeomorph hz hper hpos hfin
  calc e.symm (t : UnitAddCircle)
      = e.symm (e (reparamInvLift z t : UnitAddCircle)) := by
          rw [coe_circleReparamHomeomorph, circleReparam_coe hz.continuous hper hpos.ne',
            reparamLift_reparamInvLift hz hper hpos hfin]
    _ = (reparamInvLift z t : UnitAddCircle) := e.symm_apply_apply _

/-- Pointwise `C^∞` regularity of `reparamInvLift z` at any non-collision time $t$ satisfying
$z(\tau_z(t)) \ne 0$. -/
theorem contDiffAt_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) {t : ℝ}
    (hne : z (reparamInvLift z t) ≠ 0) :
    ContDiffAt ℝ ∞ (reparamInvLift z) t := by
  set τ₀ := reparamInvLift z t
  have hf_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) (reparamLift z) τ₀ :=
    (contDiff_reparamLift hz).contDiffAt
  have hd_pos : 0 < ‖z τ₀‖ ^ 2 / normSqIntegral z :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) hpos
  have hsd : HasStrictDerivAt (reparamLift z) (‖z τ₀‖ ^ 2 / normSqIntegral z) τ₀ :=
    hf_at.hasStrictDerivAt (hasDerivAt_reparamLift hz.continuous τ₀) (by simp)
  have hsfd := hsd.hasStrictFDerivAt_equiv hd_pos.ne'
  have hloc_smooth : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (hf_at.localInverse hsfd.hasFDerivAt (by simp)) (reparamLift z τ₀) :=
    hf_at.to_localInverse hsfd.hasFDerivAt (by simp)
  have hleft : ∀ᶠ s in 𝓝 τ₀, reparamInvLift z (reparamLift z s) = s :=
    Eventually.of_forall (reparamInvLift_reparamLift hz hper hpos hfin)
  have heq : reparamInvLift z =ᶠ[𝓝 (reparamLift z τ₀)]
      hf_at.localInverse hsfd.hasFDerivAt (by simp) := by
    exact hsfd.localInverse_unique hleft
  have hcd := hloc_smooth.congr_of_eventuallyEq heq
  rwa [reparamLift_reparamInvLift hz hper hpos hfin t] at hcd

/-- Derivative of `reparamInvLift z` at any non-collision time $t$ satisfying
$z(\tau_z(t)) \ne 0$. -/
theorem hasDerivAt_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) {t : ℝ}
    (hne : z (reparamInvLift z t) ≠ 0) :
    HasDerivAt (reparamInvLift z) (normSqIntegral z / ‖z (reparamInvLift z t)‖ ^ 2) t := by
  have hd_ne : ‖z (reparamInvLift z t)‖ ^ 2 / normSqIntegral z ≠ 0 :=
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) hpos).ne'
  have hinv := HasDerivAt.of_local_left_inverse
    (continuous_reparamInvLift hz hper hpos hfin).continuousAt
    (hasDerivAt_reparamLift hz.continuous (reparamInvLift z t))
    hd_ne
    (Eventually.of_forall (reparamLift_reparamInvLift hz hper hpos hfin))
  exact hinv.congr_deriv (inv_div _ _)

/-- Explicit derivative formula $\dot{\tau}_z(t) = \|z\|_{L^2}^2 / |z(\tau_z(t))|^2$ outside
collisions. -/
theorem deriv_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) {t : ℝ}
    (hne : z (reparamInvLift z t) ≠ 0) :
    deriv (reparamInvLift z) t = normSqIntegral z / ‖z (reparamInvLift z t)‖ ^ 2 :=
  (hasDerivAt_reparamInvLift hz hper hpos hfin hne).deriv

/-- A nonvanishing curve has empty (hence finite) zero set in `[0, 1]`. -/
theorem finite_zeros_of_ne_zero {z : ℝ → ℂ} (hne : ∀ τ, z τ ≠ 0) :
    (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite := by
  have hempty : Icc (0 : ℝ) 1 ∩ {τ | z τ = 0} = ∅ := by
    ext τ
    simp [hne τ]
  rw [hempty]
  exact finite_empty

/-- Global smoothness of `reparamInvLift z` when $z$ never vanishes. -/
theorem contDiff_reparamInvLift_of_ne_zero {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hne : ∀ τ, z τ ≠ 0) :
    ContDiff ℝ ∞ (reparamInvLift z) := by
  have hpos := normSqIntegral_pos_of_ne_zero hz.continuous hne
  have hfin := finite_zeros_of_ne_zero hne
  exact contDiff_iff_contDiffAt.mpr fun t ↦
    contDiffAt_reparamInvLift hz hper hpos hfin (hne _)

/-- Smooth circle diffeomorphism $t_z : S^1 \simeq_{C^\infty} S^1$ for a smooth nonvanishing
curve $z$ with 1-periodic norm. -/
noncomputable def circleReparamDiffeomorph {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hne : ∀ τ, z τ ≠ 0) :
    UnitAddCircle ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ UnitAddCircle where
  toEquiv := (circleReparamHomeomorph hz hper
    (normSqIntegral_pos_of_ne_zero hz.continuous hne)
    (finite_zeros_of_ne_zero hne)).toEquiv
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ⇑(circleReparamHomeomorph hz hper
      (normSqIntegral_pos_of_ne_zero hz.continuous hne) (finite_zeros_of_ne_zero hne))
    rw [coe_circleReparamHomeomorph]
    exact contMDiff_circleReparam hz hper
      (normSqIntegral_pos_of_ne_zero hz.continuous hne).ne'
  contMDiff_invFun := AddCircle.contMDiff_of_comp_coe_eq
    (funext (circleReparamHomeomorph_symm_coe hz hper
      (normSqIntegral_pos_of_ne_zero hz.continuous hne) (finite_zeros_of_ne_zero hne)))
    (contDiff_reparamInvLift_of_ne_zero hz hper hne)

@[simp]
theorem coe_circleReparamDiffeomorph {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hne : ∀ τ, z τ ≠ 0) :
    ⇑(circleReparamDiffeomorph hz hper hne) = circleReparam z := by
  change ⇑(circleReparamHomeomorph hz hper
    (normSqIntegral_pos_of_ne_zero hz.continuous hne) (finite_zeros_of_ne_zero hne)) = _
  exact coe_circleReparamHomeomorph _ _ _ _

@[simp]
theorem circleReparamDiffeomorph_symm_coe {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hne : ∀ τ, z τ ≠ 0) (t : ℝ) :
    (circleReparamDiffeomorph hz hper hne).symm (t : UnitAddCircle) =
      (reparamInvLift z t : UnitAddCircle) :=
  circleReparamHomeomorph_symm_coe hz hper
    (normSqIntegral_pos_of_ne_zero hz.continuous hne) (finite_zeros_of_ne_zero hne) t

/-! ### 3. Blown-Up Curve and Chain-Rule / Integral Identities -/

/-- The blown-up curve $q_z(t) = z(\tau_z(t))^2$. -/
noncomputable def blownUpCurve (z : ℝ → ℂ) (t : ℝ) : ℂ :=
  (z (reparamInvLift z t)) ^ 2

theorem blownUpCurve_def (z : ℝ → ℂ) (t : ℝ) :
    blownUpCurve z t = (z (reparamInvLift z t)) ^ 2 := by rfl

@[simp, grind =]
theorem blownUpCurve_apply (z : ℝ → ℂ) (t : ℝ) :
    blownUpCurve z t = (z (reparamInvLift z t)) ^ 2 := by rfl

/-- Involution invariance $q_{-z} = q_z$ of the blown-up curve. -/
@[simp]
theorem blownUpCurve_neg (z : ℝ → ℂ) :
    blownUpCurve (-z) = blownUpCurve z := by
  ext t
  simp

/-- Continuity of `blownUpCurve z` in the isolated-zeros regime. -/
theorem continuous_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    Continuous (blownUpCurve z) :=
  ((hz.continuous.comp (continuous_reparamInvLift hz hper hpos hfin)).pow 2)

/-- 1-periodicity of `blownUpCurve z` when $z^2$ is 1-periodic (covering both 1-periodic and
1-antiperiodic $z$). -/
theorem periodic_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hsq_per : Periodic (fun s ↦ (z s) ^ 2) 1)
    (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    Periodic (blownUpCurve z) 1 := by
  have hper_norm : ∀ s, ‖z (s + 1)‖ = ‖z s‖ := fun s ↦ by
    have h := congrArg norm (hsq_per s)
    simp only [norm_pow] at h
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp h
  intro t
  change (z (reparamInvLift z (t + 1))) ^ 2 = (z (reparamInvLift z t)) ^ 2
  rw [reparamInvLift_add_one hz hper_norm hpos hfin]
  exact hsq_per (reparamInvLift z t)

/-- 1-periodicity of `blownUpCurve z` for a 1-periodic curve $z$. -/
theorem periodic_blownUpCurve_of_periodic {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : Periodic z 1) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    Periodic (blownUpCurve z) 1 :=
  periodic_blownUpCurve hz (fun s ↦ by simp [hper s]) hpos hfin

/-- 1-periodicity of `blownUpCurve z` for a 1-antiperiodic curve $z$. -/
theorem periodic_blownUpCurve_of_antiperiodic {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hanti : Antiperiodic z 1) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    Periodic (blownUpCurve z) 1 :=
  periodic_blownUpCurve hz (fun s ↦ by simp [hanti s]) hpos hfin

/-- Pointwise `C^∞` smoothness of `blownUpCurve z` outside collision times. -/
theorem contDiffAt_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) {t : ℝ}
    (hne : z (reparamInvLift z t) ≠ 0) :
    ContDiffAt ℝ ∞ (blownUpCurve z) t :=
  ((hz.contDiffAt.comp t (contDiffAt_reparamInvLift hz hper hpos hfin hne)).pow 2)

/-- Global `C^∞` smoothness of `blownUpCurve z` when $z$ never vanishes. -/
theorem contDiff_blownUpCurve_of_ne_zero {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hne : ∀ τ, z τ ≠ 0) :
    ContDiff ℝ ∞ (blownUpCurve z) :=
  (hz.comp (contDiff_reparamInvLift_of_ne_zero hz hper hne)).pow 2

/-- First derivative of `blownUpCurve z` at any non-collision time $t$. -/
theorem hasDerivAt_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) {t : ℝ}
    (hne : z (reparamInvLift z t) ≠ 0) :
    HasDerivAt (blownUpCurve z)
      (2 * (normSqIntegral z : ℂ) * deriv z (reparamInvLift z t) /
        starRingEnd ℂ (z (reparamInvLift z t))) t := by
  set τ := reparamInvLift z t
  have hdz : HasDerivAt z (deriv z τ) τ :=
    (hz.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd_sq : HasDerivAt (fun s ↦ (z s) ^ 2) (2 * z τ * deriv z τ) τ := by
    have heq_sq : (fun s ↦ (z s) ^ 2) = fun s ↦ z s * z s := by
      ext s
      ring
    rw [heq_sq]
    exact (hdz.mul hdz).congr_deriv (by ring)
  have hd_comp : HasDerivAt (blownUpCurve z)
      ((normSqIntegral z / ‖z τ‖ ^ 2) • (2 * z τ * deriv z τ)) t :=
    HasDerivAt.scomp t hd_sq (hasDerivAt_reparamInvLift hz hper hpos hfin hne)
  refine hd_comp.congr_deriv ?_
  have hconj_ne : starRingEnd ℂ (z τ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hne
  have hnorm_sq : ((‖z τ‖ : ℂ) ^ 2) = z τ * starRingEnd ℂ (z τ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, hnorm_sq]
  field_simp [hne, hconj_ne]

/-- Explicit formula $\dot{q}_z(t) = 2 \|z\|_{L^2}^2 z'(\tau_z(t)) / \overline{z(\tau_z(t))}$
outside collisions. -/
theorem deriv_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) {t : ℝ}
    (hne : z (reparamInvLift z t) ≠ 0) :
    deriv (blownUpCurve z) t =
      2 * (normSqIntegral z : ℂ) * deriv z (reparamInvLift z t) /
        starRingEnd ℂ (z (reparamInvLift z t)) :=
  (hasDerivAt_blownUpCurve hz hper hpos hfin hne).deriv

/-- Second derivative formula for `blownUpCurve z` outside collisions:
$\ddot{q}_z(t) = \frac{1}{\overline{q_z(t)}}
\left( \frac{2 \|z\|_{L^2}^4 z''(\tau_z(t))}{z(\tau_z(t))}
- \frac{1}{2} |\dot{q}_z(t)|^2 \right)$. -/
theorem deriv_deriv_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) {t : ℝ}
    (hne : z (reparamInvLift z t) ≠ 0) :
    deriv (deriv (blownUpCurve z)) t =
      (1 / starRingEnd ℂ (blownUpCurve z t)) *
        (2 * (normSqIntegral z : ℂ) ^ 2 * deriv (deriv z) (reparamInvLift z t) /
          z (reparamInvLift z t) - ((‖deriv (blownUpCurve z) t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  set τ₀ := reparamInvLift z t
  have hcont_comp : Continuous (fun s ↦ z (reparamInvLift z s)) :=
    hz.continuous.comp (continuous_reparamInvLift hz hper hpos hfin)
  have hev_ne : ∀ᶠ s in 𝓝 t, z (reparamInvLift z s) ≠ 0 :=
    hcont_comp.continuousAt.eventually_ne hne
  have hev_d1 : deriv (blownUpCurve z) =ᶠ[𝓝 t] fun s ↦
      2 * (normSqIntegral z : ℂ) * deriv z (reparamInvLift z s) /
        starRingEnd ℂ (z (reparamInvLift z s)) :=
    hev_ne.mono fun s hs ↦ deriv_blownUpCurve hz hper hpos hfin hs
  rw [hev_d1.deriv_eq]
  have hτ_deriv := hasDerivAt_reparamInvLift hz hper hpos hfin hne
  have hcd_dz : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hdz_at : HasDerivAt z (deriv z τ₀) τ₀ :=
    (hz.differentiable (by simp)).differentiableAt.hasDerivAt
  have hddz_at : HasDerivAt (deriv z) (deriv (deriv z) τ₀) τ₀ :=
    (hcd_dz.differentiable (by simp)).differentiableAt.hasDerivAt
  have hconj_clm : HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ w)
      (Complex.conjCLE.toContinuousLinearMap) (z τ₀) :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have hconj_at : HasDerivAt (fun u ↦ starRingEnd ℂ (z u)) (starRingEnd ℂ (deriv z τ₀)) τ₀ :=
    hconj_clm.comp_hasDerivAt τ₀ hdz_at
  have hconj_ne : starRingEnd ℂ (z τ₀) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hne
  have hquot_τ : HasDerivAt (fun u ↦ 2 * (normSqIntegral z : ℂ) * deriv z u / starRingEnd ℂ (z u))
      (((2 * (normSqIntegral z : ℂ) * deriv (deriv z) τ₀) * starRingEnd ℂ (z τ₀) -
        (2 * (normSqIntegral z : ℂ) * deriv z τ₀) * starRingEnd ℂ (deriv z τ₀)) /
        (starRingEnd ℂ (z τ₀)) ^ 2) τ₀ :=
    (hddz_at.const_mul (2 * (normSqIntegral z : ℂ))).div hconj_at hconj_ne
  have hcomp : HasDerivAt
      (fun s ↦ 2 * (normSqIntegral z : ℂ) * deriv z (reparamInvLift z s) /
        starRingEnd ℂ (z (reparamInvLift z s)))
      ((normSqIntegral z / ‖z τ₀‖ ^ 2) •
        (((2 * (normSqIntegral z : ℂ) * deriv (deriv z) τ₀) * starRingEnd ℂ (z τ₀) -
          (2 * (normSqIntegral z : ℂ) * deriv z τ₀) * starRingEnd ℂ (deriv z τ₀)) /
          (starRingEnd ℂ (z τ₀)) ^ 2)) t :=
    HasDerivAt.scomp t hquot_τ hτ_deriv
  rw [hcomp.deriv, deriv_blownUpCurve hz hper hpos hfin hne, blownUpCurve_apply]
  change ((normSqIntegral z / ‖z τ₀‖ ^ 2 : ℝ) •
      (((2 * (normSqIntegral z : ℂ) * deriv (deriv z) τ₀) * starRingEnd ℂ (z τ₀) -
        (2 * (normSqIntegral z : ℂ) * deriv z τ₀) * starRingEnd ℂ (deriv z τ₀)) /
        (starRingEnd ℂ (z τ₀)) ^ 2)) =
    (1 / starRingEnd ℂ (z τ₀ ^ 2)) *
      (2 * (normSqIntegral z : ℂ) ^ 2 * deriv (deriv z) τ₀ / z τ₀ -
        ((‖2 * (normSqIntegral z : ℂ) * deriv z τ₀ / starRingEnd ℂ (z τ₀)‖ ^ 2 / 2 : ℝ) : ℂ))
  have hnorm_z : ((‖z τ₀‖ : ℂ) ^ 2) = z τ₀ * starRingEnd ℂ (z τ₀) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hnorm_dz : ((‖deriv z τ₀‖ : ℂ) ^ 2) = deriv z τ₀ * starRingEnd ℂ (deriv z τ₀) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hnorm_dq : ‖2 * (normSqIntegral z : ℂ) * deriv z τ₀ / starRingEnd ℂ (z τ₀)‖ ^ 2 =
      4 * (normSqIntegral z) ^ 2 * ‖deriv z τ₀‖ ^ 2 / ‖z τ₀‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, Complex.norm_conj]
    ring
  rw [Complex.real_smul, hnorm_dq]
  push_cast
  rw [hnorm_z, hnorm_dz, map_pow]
  field_simp [hne, hconj_ne]
  ring

private lemma integral_comp_reparamLift_zero_one {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hpos : 0 < normSqIntegral z) (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, g t) =
      ∫ τ in (0 : ℝ)..1, (g ∘ reparamLift z) τ * (‖z τ‖ ^ 2 / normSqIntegral z) := by
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := reparamLift z) (g := g)
    (contDiff_reparamLift hz).continuous.continuousOn
    (fun x _ ↦ hasDerivAt_reparamLift hz.continuous x)
    (fun x _ ↦ div_nonneg (sq_nonneg _) hpos.le)
  rw [reparamLift_zero, reparamLift_one hpos.ne'] at hcov
  exact hcov.symm

private lemma integrable_comp_reparamLift_zero_one {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hpos : 0 < normSqIntegral z) {g : ℝ → ℝ}
    (hint : IntervalIntegrable
      (fun τ ↦ (g ∘ reparamLift z) τ * (‖z τ‖ ^ 2 / normSqIntegral z)) volume 0 1) :
    IntervalIntegrable g volume 0 1 := by
  have h := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := reparamLift z) (g := g)
    (contDiff_reparamLift hz).continuous.continuousOn
    (fun x _ ↦ hasDerivAt_reparamLift hz.continuous x)
    (fun x _ ↦ div_nonneg (sq_nonneg _) hpos.le)).mp hint
  rwa [reparamLift_zero, reparamLift_one hpos.ne'] at h

/-- Kinetic-energy identity $\| \dot{q}_z \|_{L^2}^2 = 4 \|z\|_{L^2}^2 \|z'\|_{L^2}^2$ and
interval integrability of $|\dot{q}_z|^2$ on $[0, 1]$, valid for both regular and collisional
curves with isolated zeros. -/
theorem integral_norm_deriv_blownUpCurve_sq {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    IntervalIntegrable (fun t ↦ ‖deriv (blownUpCurve z) t‖ ^ 2) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, ‖deriv (blownUpCurve z) t‖ ^ 2) =
        4 * normSqIntegral z * ∫ τ in (0 : ℝ)..1, ‖deriv z τ‖ ^ 2 := by
  set g : ℝ → ℝ := fun t ↦ ‖deriv (blownUpCurve z) t‖ ^ 2
  have hcd_dz : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hae : (fun τ ↦ (g ∘ reparamLift z) τ * (‖z τ‖ ^ 2 / normSqIntegral z))
      =ᵐ[volume.restrict (uIoc 0 1)] fun τ ↦ 4 * normSqIntegral z * ‖deriv z τ‖ ^ 2 := by
    have hnull : volume ({τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ z τ = 0}) = 0 :=
      hfin.countable.measure_zero volume
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with τ hτnot hτmem
    rw [uIoc_of_le zero_le_one] at hτmem
    have hne : z τ ≠ 0 := fun hz0 ↦ hτnot ⟨⟨hτmem.1.le, hτmem.2⟩, hz0⟩
    have hinv_τ := reparamInvLift_reparamLift hz hper hpos hfin τ
    have hne' : z (reparamInvLift z (reparamLift z τ)) ≠ 0 := by rwa [hinv_τ]
    change ‖deriv (blownUpCurve z) (reparamLift z τ)‖ ^ 2 * (‖z τ‖ ^ 2 / normSqIntegral z) =
      4 * normSqIntegral z * ‖deriv z τ‖ ^ 2
    rw [deriv_blownUpCurve hz hper hpos hfin hne', hinv_τ]
    have hz_norm_ne : ‖z τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, Complex.norm_conj]
    field_simp [hpos.ne', hz_norm_ne]
    ring
  have hint_rhs : IntervalIntegrable (fun τ ↦ 4 * normSqIntegral z * ‖deriv z τ‖ ^ 2) volume 0 1 :=
    (hcd_dz.continuous.norm.pow 2 |>.const_mul _).intervalIntegrable 0 1
  refine ⟨integrable_comp_reparamLift_zero_one hz hpos (hint_rhs.congr_ae hae.symm), ?_⟩
  rw [integral_comp_reparamLift_zero_one hz hpos g,
    intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_const_mul]

/-- Coulomb potential integral identity $\int_0^1 |q_z(t)|^{-1} \, dt = \|z\|_{L^2}^{-2}$ and
interval integrability on $[0, 1]$, valid for both regular and collisional curves with isolated
zeros. -/
theorem integral_inv_norm_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) :
    IntervalIntegrable (fun t ↦ (‖blownUpCurve z t‖)⁻¹) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, (‖blownUpCurve z t‖)⁻¹) = (normSqIntegral z)⁻¹ := by
  set g : ℝ → ℝ := fun t ↦ (‖blownUpCurve z t‖)⁻¹
  have hae : (fun τ ↦ (g ∘ reparamLift z) τ * (‖z τ‖ ^ 2 / normSqIntegral z))
      =ᵐ[volume.restrict (uIoc 0 1)] fun _ ↦ (normSqIntegral z)⁻¹ := by
    have hnull : volume ({τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ z τ = 0}) = 0 :=
      hfin.countable.measure_zero volume
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with τ hτnot hτmem
    rw [uIoc_of_le zero_le_one] at hτmem
    have hne : z τ ≠ 0 := fun hz0 ↦ hτnot ⟨⟨hτmem.1.le, hτmem.2⟩, hz0⟩
    change (‖blownUpCurve z (reparamLift z τ)‖)⁻¹ * (‖z τ‖ ^ 2 / normSqIntegral z) =
      (normSqIntegral z)⁻¹
    rw [blownUpCurve_apply, reparamInvLift_reparamLift hz hper hpos hfin τ, norm_pow]
    have hz_norm_ne : ‖z τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    field_simp [hpos.ne', hz_norm_ne]
  have hint_rhs : IntervalIntegrable (fun _ : ℝ ↦ (normSqIntegral z)⁻¹) volume 0 1 :=
    intervalIntegrable_const
  refine ⟨integrable_comp_reparamLift_zero_one hz hpos (hint_rhs.congr_ae hae.symm), ?_⟩
  rw [integral_comp_reparamLift_zero_one hz hpos g,
    intervalIntegral.integral_congr_ae_restrict hae]
  simp

/-- Change-of-variables identity for any time-dependent observable $F : \mathbb{R} \to \mathbb{C}
\to \mathbb{R}$ along `blownUpCurve z`, valid for both regular and collisional curves with
isolated zeros. -/
theorem integral_timeFunc_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (F : ℝ → ℂ → ℝ) :
    (∫ t in (0 : ℝ)..1, F t (blownUpCurve z t)) =
      (normSqIntegral z)⁻¹ * ∫ τ in (0 : ℝ)..1, F (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2 := by
  rw [integral_comp_reparamLift_zero_one hz hpos (fun t ↦ F t (blownUpCurve z t))]
  have hcongr : (fun τ ↦ ((fun t ↦ F t (blownUpCurve z t)) ∘ reparamLift z) τ *
      (‖z τ‖ ^ 2 / normSqIntegral z)) =
      fun τ ↦ (normSqIntegral z)⁻¹ * (F (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2) := by
    ext τ
    simp only [Function.comp_apply, blownUpCurve_apply,
      reparamInvLift_reparamLift hz hper hpos hfin τ]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Reparametrization invariance of 1-form line integrals along `blownUpCurve z` for smooth
nonvanishing curves $z$ with 1-periodic norm. -/
theorem integral_oneForm_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hne : ∀ τ, z τ ≠ 0)
    (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) :
    (∫ t in (0 : ℝ)..1, A (blownUpCurve z t) ![deriv (blownUpCurve z) t]) =
      ∫ τ in (0 : ℝ)..1, A ((z τ) ^ 2) ![2 * z τ * deriv z τ] := by
  have hpos := normSqIntegral_pos_of_ne_zero hz.continuous hne
  have hfin := finite_zeros_of_ne_zero hne
  rw [integral_comp_reparamLift_zero_one hz hpos
    (fun t ↦ A (blownUpCurve z t) ![deriv (blownUpCurve z) t])]
  congr 1
  ext τ
  simp only [Function.comp_apply]
  have hinv_τ := reparamInvLift_reparamLift hz hper hpos hfin τ
  have hne' : z (reparamInvLift z (reparamLift z τ)) ≠ 0 := by
    rw [hinv_τ]
    exact hne τ
  rw [deriv_blownUpCurve hz hper hpos hfin hne', blownUpCurve_apply, hinv_τ]
  set c : ℝ := ‖z τ‖ ^ 2 / normSqIntegral z
  set v : ℂ := 2 * (normSqIntegral z : ℂ) * deriv z τ / starRingEnd ℂ (z τ)
  have hsmul := (A ((z τ) ^ 2)).toContinuousMultilinearMap.map_update_smul
    ![v] (0 : Fin 1) c v
  have hupd0 : Function.update ![v] (0 : Fin 1) v = ![v] := by
    ext i
    fin_cases i
    simp
  have hcv : c • v = 2 * z τ * deriv z τ := by
    simp only [c, v, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
    have hconj_ne : starRingEnd ℂ (z τ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (hne τ)
    have hnorm_z : ((‖z τ‖ : ℂ) ^ 2) = z τ * starRingEnd ℂ (z τ) := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hn_ne : (normSqIntegral z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [hnorm_z]
    field_simp [hconj_ne, hn_ne]
  have hvec : Function.update ![v] (0 : Fin 1) (c • v) = ![2 * z τ * deriv z τ] := by
    rw [hcv]
    ext i
    fin_cases i
    simp
  change A ((z τ) ^ 2) ![v] * c = A ((z τ) ^ 2) ![2 * z τ * deriv z τ]
  have hsmul' : A ((z τ) ^ 2) (Function.update ![v] (0 : Fin 1) (c • v)) =
      c * A ((z τ) ^ 2) (Function.update ![v] (0 : Fin 1) v) := hsmul
  rw [hvec, hupd0] at hsmul'
  linarith

/-! ### 4. Winding Number, Smooth Square-Root Lift, and Parametric Smooth Inverse -/

private noncomputable def curveLogLift (γ : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.log (γ 0) + ∫ s in (0 : ℝ)..t, deriv γ s / γ s

private lemma hasDerivAt_curveLogLift {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hne : ∀ t, γ t ≠ 0) (t : ℝ) :
    HasDerivAt (curveLogLift γ) (deriv γ t / γ t) t := by
  have hcd_d : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  have hcont_q : Continuous (fun s ↦ deriv γ s / γ s) := hcd_d.continuous.div hγ.continuous hne
  exact ((hcont_q.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (Complex.log (γ 0))

private lemma contDiff_curveLogLift {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hne : ∀ t, γ t ≠ 0) :
    ContDiff ℝ ∞ (curveLogLift γ) := by
  have hcd_q : ContDiff ℝ ∞ (fun s ↦ deriv γ s / γ s) := by
    have heq : (fun s ↦ deriv γ s / γ s) = fun s ↦ deriv γ s * (γ s)⁻¹ := by
      ext s; rw [div_eq_mul_inv]
    rw [heq]
    have hcd_d : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
    have hcd_inv : ContDiff ℝ ∞ (fun s ↦ (γ s)⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun s ↦ (contDiffAt_inv ℝ (hne s)).comp s hγ.contDiffAt
    exact hcd_d.mul hcd_inv
  exact contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_curveLogLift hγ hne t).differentiableAt,
    (funext fun t ↦ (hasDerivAt_curveLogLift hγ hne t).deriv) ▸ hcd_q⟩

private lemma cexp_curveLogLift {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hne : ∀ t, γ t ≠ 0) (t : ℝ) :
    Complex.exp (curveLogLift γ t) = γ t := by
  set g : ℝ → ℂ := fun s ↦ γ s * Complex.exp (-curveLogLift γ s)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hdγ := (hγ.differentiable (by simp)).differentiableAt (x := s) |>.hasDerivAt
    have hdexp := (hasDerivAt_curveLogLift hγ hne s).neg.cexp
    refine (hdγ.mul hdexp).congr_deriv ?_
    have hs_ne := hne s
    field_simp [hs_ne]; ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by
    simp [g, curveLogLift, Complex.exp_neg, Complex.exp_log (hne 0), mul_inv_cancel₀ (hne 0)]
  have hgt : γ t * Complex.exp (-curveLogLift γ t) = 1 := hg_const.trans hg0
  calc Complex.exp (curveLogLift γ t)
      = (γ t * Complex.exp (-curveLogLift γ t)) * Complex.exp (curveLogLift γ t) := by
          rw [hgt, one_mul]
    _ = γ t * (Complex.exp (-curveLogLift γ t) * Complex.exp (curveLogLift γ t)) := by ring
    _ = γ t := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Existence and uniqueness of the integer winding number of a smooth 1-periodic complex loop
avoiding the origin. -/
theorem existsUnique_curveWindingInt {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) (hne : ∀ t, γ t ≠ 0) :
    ∃! n : ℤ,
      (∫ t in (0 : ℝ)..1, deriv γ t / γ t) = 2 * Real.pi * Complex.I * (n : ℂ) := by
  have hexp_diff : Complex.exp (curveLogLift γ 1 - curveLogLift γ 0) = 1 := by
    rw [Complex.exp_sub, cexp_curveLogLift hγ hne 1, cexp_curveLogLift hγ hne 0,
      show γ 1 = γ 0 from by simpa using hper 0, div_self (hne 0)]
  rw [show curveLogLift γ 1 - curveLogLift γ 0 = ∫ t in (0 : ℝ)..1, deriv γ t / γ t by
    simp [curveLogLift]] at hexp_diff
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_diff
  refine ⟨n, by rw [hn]; ring, fun m hm ↦ ?_⟩
  have hmn : (m : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    calc (m : ℂ) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
      _ = ∫ t in (0 : ℝ)..1, deriv γ t / γ t := hm.symm
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  exact Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero hmn)

/-- The integer winding number of a complex curve $\gamma : \mathbb{R} \to \mathbb{C}$, defined
via the logarithmic-derivative integral over $[0, 1]$ and `0` outside the domain where such an
integer exists. -/
noncomputable def curveWindingInt (γ : ℝ → ℂ) : ℤ :=
  @dite _ (∃ n : ℤ, (∫ t in (0 : ℝ)..1, deriv γ t / γ t) = 2 * Real.pi * Complex.I * (n : ℂ))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem curveWindingInt_def (γ : ℝ → ℂ) :
    curveWindingInt γ =
      @dite _ (∃ n : ℤ, (∫ t in (0 : ℝ)..1, deriv γ t / γ t) = 2 * Real.pi * Complex.I * (n : ℂ))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Characterizing integral identity
$\int_0^1 \frac{\gamma'(t)}{\gamma(t)} \, dt = 2\pi i \, \mathrm{curveWindingInt}(\gamma)$ for a
smooth 1-periodic nonvanishing curve $\gamma$. -/
theorem integral_deriv_div_eq_curveWindingInt {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) (hne : ∀ t, γ t ≠ 0) :
    (∫ t in (0 : ℝ)..1, deriv γ t / γ t) =
      2 * Real.pi * Complex.I * (curveWindingInt γ : ℂ) := by
  obtain ⟨n, hn, _⟩ := existsUnique_curveWindingInt hγ hper hne
  have hex : ∃ k : ℤ,
      (∫ t in (0 : ℝ)..1, deriv γ t / γ t) = 2 * Real.pi * Complex.I * (k : ℂ) := ⟨n, hn⟩
  have heq : curveWindingInt γ = Classical.choose hex := by
    rw [curveWindingInt_def]
    split_ifs
    rfl
  rw [heq]
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `curveWindingInt γ` from its logarithmic-derivative
integral. -/
theorem eq_curveWindingInt_of_integral {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) (hne : ∀ t, γ t ≠ 0) {n : ℤ}
    (hn : (∫ t in (0 : ℝ)..1, deriv γ t / γ t) = 2 * Real.pi * Complex.I * (n : ℂ)) :
    n = curveWindingInt γ :=
  (existsUnique_curveWindingInt hγ hper hne).unique hn
    (integral_deriv_div_eq_curveWindingInt hγ hper hne)

private lemma periodic_logDeriv_of_periodic {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) : Periodic (fun s ↦ deriv γ s / γ s) 1 := fun s ↦ by
  have hd_shift : deriv γ (s + 1) = deriv γ s := by
    have h1 := ((hγ.differentiable (by simp)).differentiableAt.hasDerivAt).comp_add_const s 1
    have h2 : HasDerivAt (fun u ↦ γ (u + 1)) (deriv γ s) s := by
      rw [show (fun u ↦ γ (u + 1)) = γ from funext hper]
      exact (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
    exact h1.unique h2
  simp [hd_shift, hper s]

private lemma deriv_div_sq_eq {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hne : ∀ t, z t ≠ 0) :
    (fun t ↦ deriv (fun s ↦ (z s) ^ 2) t / (z t) ^ 2) = fun t ↦ (2 : ℂ) * (deriv z t / z t) := by
  ext t
  have hdz := (hz.differentiable (by simp)).differentiableAt (x := t) |>.hasDerivAt
  have hd_sq : deriv (fun s ↦ (z s) ^ 2) t = 2 * z t * deriv z t := by
    rw [show (fun s ↦ (z s) ^ 2) = fun s ↦ z s * z s by ext s; ring]
    exact ((hdz.mul hdz).congr_deriv (by ring)).deriv
  rw [hd_sq]
  have hzt := hne t
  field_simp [hzt]

/-- Negating a smooth 1-periodic nonvanishing curve preserves its integer winding number. -/
theorem curveWindingInt_neg {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) (hne : ∀ t, γ t ≠ 0) :
    curveWindingInt (-γ) = curveWindingInt γ := by
  symm
  refine eq_curveWindingInt_of_integral hγ.neg (fun t ↦ by simp [hper t])
    (fun t ↦ neg_ne_zero.mpr (hne t)) ?_
  have hcongr : (fun t ↦ deriv (fun s ↦ -γ s) t / -γ t) = fun t ↦ deriv γ t / γ t := by
    ext t
    have hd : HasDerivAt (fun s ↦ -γ s) (-deriv γ t) t :=
      ((hγ.differentiable (by simp)).differentiableAt (x := t) |>.hasDerivAt).neg
    rw [hd.deriv, neg_div_neg_eq]
  change (∫ t in (0 : ℝ)..1, deriv (fun s ↦ -γ s) t / -γ t) = _
  rw [hcongr]
  exact integral_deriv_div_eq_curveWindingInt hγ hper hne

/-- Complex squaring doubles the winding number of a smooth 1-periodic nonvanishing loop. -/
theorem curveWindingInt_sq_of_periodic {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : Periodic z 1) (hne : ∀ t, z t ≠ 0) :
    curveWindingInt (fun t ↦ (z t) ^ 2) = 2 * curveWindingInt z := by
  symm
  refine eq_curveWindingInt_of_integral (hz.pow 2) (fun t ↦ by simp [hper t])
    (fun t ↦ pow_ne_zero 2 (hne t)) ?_
  rw [deriv_div_sq_eq hz hne, intervalIntegral.integral_const_mul,
    integral_deriv_div_eq_curveWindingInt hz hper hne]
  push_cast
  ring

/-- For a smooth 1-antiperiodic nonvanishing curve $z$, the doubled loop $t \mapsto z(2t)$ is
1-periodic with odd winding number equal to the winding number of $t \mapsto z(t)^2$. -/
theorem curveWindingInt_sq_of_antiperiodic {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hanti : Antiperiodic z 1) (hne : ∀ t, z t ≠ 0) :
    curveWindingInt (fun t ↦ (z t) ^ 2) = curveWindingInt (fun t ↦ z (2 * t)) ∧
      Odd (curveWindingInt (fun t ↦ (z t) ^ 2)) := by
  set Δz : ℝ → ℂ := fun t ↦ z (2 * t)
  have hΔ_cd : ContDiff ℝ ∞ Δz := hz.comp (contDiff_const.mul contDiff_id)
  have hΔ_per : Periodic Δz 1 := fun t ↦ by
    change z (2 * (t + 1)) = z (2 * t)
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, hanti (2 * t + 1), hanti (2 * t), neg_neg]
  have hΔ_ne : ∀ t, Δz t ≠ 0 := fun t ↦ hne (2 * t)
  have hcont_quot : Continuous (fun s ↦ deriv z s / z s) :=
    (contDiff_infty_iff_deriv.mp hz).2.continuous.div hz.continuous hne
  have hint_Δ : (∫ t in (0 : ℝ)..1, deriv Δz t / Δz t) = ∫ s in (0 : ℝ)..2, deriv z s / z s := by
    have hcov := intervalIntegral.integral_deriv_smul_comp
      (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ 2 * t) (f' := fun _ ↦ 2)
      (g := fun s ↦ deriv z s / z s)
      (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
      continuousOn_const hcont_quot
    rw [mul_zero, mul_one] at hcov
    rw [← hcov]
    congr 1
    ext t
    have hd_Δ : deriv Δz t = 2 * deriv z (2 * t) := by
      have hdz := (hz.differentiable (by simp)).differentiableAt (x := 2 * t) |>.hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact ((HasDerivAt.scomp t hdz hd2).congr_deriv (by simp [Complex.real_smul])).deriv
    simp only [Function.comp_apply, Δz, hd_Δ, Complex.real_smul, Complex.ofReal_ofNat]
    ring
  have hper_quot : Periodic (fun s ↦ deriv z s / z s) 1 := fun s ↦ by
    have hd_shift := ((hz.differentiable (by simp)).differentiableAt.hasDerivAt).comp_add_const s 1
    have hd_neg : HasDerivAt (fun u ↦ z (u + 1)) (-deriv z s) s := by
      rw [show (fun u ↦ z (u + 1)) = fun u ↦ -z u from funext hanti]
      exact ((hz.differentiable (by simp)).differentiableAt.hasDerivAt).neg
    simp only [hd_shift.unique hd_neg, hanti s, neg_div_neg_eq]
  have hint_02 : (∫ s in (0 : ℝ)..2, deriv z s / z s) =
      (2 : ℂ) * ∫ s in (0 : ℝ)..1, deriv z s / z s := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont_quot.intervalIntegrable (μ := volume) 0 1)
      (hcont_quot.intervalIntegrable (μ := volume) 1 2)
    have h12 : (∫ s in (1 : ℝ)..2, deriv z s / z s) = ∫ s in (0 : ℝ)..1, deriv z s / z s := by
      simpa [zero_add, one_add_one_eq_two] using hper_quot.intervalIntegral_add_eq 1 0
    rw [← hadj, h12]; ring
  have hint_sq : (∫ t in (0 : ℝ)..1, deriv (fun s ↦ (z s) ^ 2) t / (z t) ^ 2) =
      (2 : ℂ) * ∫ t in (0 : ℝ)..1, deriv z t / z t := by
    rw [deriv_div_sq_eq hz hne, intervalIntegral.integral_const_mul]
  refine ⟨(eq_curveWindingInt_of_integral (hz.pow 2) (fun t ↦ by simp [hanti t])
      (fun t ↦ pow_ne_zero 2 (hne t)) ?_).symm, ?_⟩
  · rw [hint_sq, ← hint_02, ← hint_Δ]
    exact integral_deriv_div_eq_curveWindingInt hΔ_cd hΔ_per hΔ_ne
  · have hexp_neg : Complex.exp (curveLogLift z 1 - curveLogLift z 0) = -1 := by
      rw [Complex.exp_sub, cexp_curveLogLift hz hne 1, cexp_curveLogLift hz hne 0,
        show z 1 = -z 0 from by simpa using hanti 0, neg_div_self (hne 0)]
    have hexp_shift : Complex.exp ((curveLogLift z 1 - curveLogLift z 0) -
        Real.pi * Complex.I) = 1 := by
      rw [Complex.exp_sub, hexp_neg, Complex.exp_pi_mul_I, div_self (by norm_num)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_shift
    have hint_z : (∫ s in (0 : ℝ)..1, deriv z s / z s) =
        Real.pi * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← show curveLogLift z 1 - curveLogLift z 0 = ∫ s in (0 : ℝ)..1, deriv z s / z s by
        simp [curveLogLift]]
      linear_combination hm
    refine ⟨m, (eq_curveWindingInt_of_integral (hz.pow 2) (fun t ↦ by simp [hanti t])
      (fun t ↦ pow_ne_zero 2 (hne t)) ?_).symm⟩
    rw [hint_sq, hint_z]; push_cast; ring

/-- Invariance of `curveWindingInt` under orientation-preserving smooth degree-one circle
reparametrizations $\tau(t + 1) = \tau(t) + 1$. -/
theorem curveWindingInt_comp_reparam {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) (hne : ∀ t, γ t ≠ 0)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ_per : ∀ t, τ (t + 1) = τ t + 1) :
    curveWindingInt (γ ∘ τ) = curveWindingInt γ := by
  symm
  have hcomp_per : Periodic (γ ∘ τ) 1 := fun t ↦ by
    simp only [Function.comp_apply, hτ_per t, hper (τ t)]
  refine eq_curveWindingInt_of_integral (hγ.comp hτ) hcomp_per (fun t ↦ hne (τ t)) ?_
  have hcongr : (fun t ↦ deriv (γ ∘ τ) t / (γ ∘ τ) t) =
      fun t ↦ deriv τ t • (((fun s ↦ deriv γ s / γ s) ∘ τ) t) := by
    ext t
    have hdγ := (hγ.differentiable (by simp)).differentiableAt (x := τ t) |>.hasDerivAt
    have hdτ := (hτ.differentiable (by simp)).differentiableAt (x := t) |>.hasDerivAt
    simp only [Function.comp_apply, (HasDerivAt.scomp t hdγ hdτ).deriv, Complex.real_smul]
    ring
  have hcov := intervalIntegral.integral_deriv_smul_comp
    (a := (0 : ℝ)) (b := 1) (f := τ) (f' := deriv τ) (g := fun s ↦ deriv γ s / γ s)
    (fun x _ ↦ (hτ.differentiable (by simp)).differentiableAt.hasDerivAt)
    ((contDiff_infty_iff_deriv.mp hτ).2.continuous.continuousOn)
    ((contDiff_infty_iff_deriv.mp hγ).2.continuous.div hγ.continuous hne)
  have hint_shift : (∫ u in τ 0..(τ 0 + 1), deriv γ u / γ u) =
      ∫ u in (0 : ℝ)..1, deriv γ u / γ u := by
    simpa [zero_add] using (periodic_logDeriv_of_periodic hγ hper).intervalIntegral_add_eq (τ 0) 0
  rw [hcongr, hcov, show τ 1 = τ 0 + 1 from by simpa using hτ_per 0, hint_shift]
  exact integral_deriv_div_eq_curveWindingInt hγ hper hne

/-- The winding number of `blownUpCurve z` for a smooth nonvanishing 1-periodic loop $z$ equals
$2 \, \mathrm{curveWindingInt}(z)$. -/
theorem curveWindingInt_blownUpCurve_of_periodic {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : Periodic z 1) (hne : ∀ τ, z τ ≠ 0) :
    curveWindingInt (blownUpCurve z) = 2 * curveWindingInt z := by
  have hper_norm : ∀ s, ‖z (s + 1)‖ = ‖z s‖ := fun s ↦ by simp [hper s]
  have heq : blownUpCurve z = (fun s ↦ (z s) ^ 2) ∘ reparamInvLift z := rfl
  rw [heq, curveWindingInt_comp_reparam (hz.pow 2) (fun s ↦ by simp [hper s])
    (fun s ↦ pow_ne_zero 2 (hne s)) (contDiff_reparamInvLift_of_ne_zero hz hper_norm hne)
    (reparamInvLift_add_one hz hper_norm (normSqIntegral_pos_of_ne_zero hz.continuous hne)
      (finite_zeros_of_ne_zero hne))]
  exact curveWindingInt_sq_of_periodic hz hper hne

/-- The winding number of `blownUpCurve z` for a smooth nonvanishing 1-antiperiodic loop $z$ is
odd and equals `curveWindingInt (fun t ↦ z (2 * t))`. -/
theorem curveWindingInt_blownUpCurve_of_antiperiodic {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hanti : Antiperiodic z 1) (hne : ∀ τ, z τ ≠ 0) :
    curveWindingInt (blownUpCurve z) = curveWindingInt (fun t ↦ z (2 * t)) ∧
      Odd (curveWindingInt (blownUpCurve z)) := by
  have hper_norm : ∀ s, ‖z (s + 1)‖ = ‖z s‖ := fun s ↦ by simp [hanti s]
  have heq : blownUpCurve z = (fun s ↦ (z s) ^ 2) ∘ reparamInvLift z := rfl
  rw [heq, curveWindingInt_comp_reparam (hz.pow 2) (fun s ↦ by simp [hanti s])
    (fun s ↦ pow_ne_zero 2 (hne s)) (contDiff_reparamInvLift_of_ne_zero hz hper_norm hne)
    (reparamInvLift_add_one hz hper_norm (normSqIntegral_pos_of_ne_zero hz.continuous hne)
      (finite_zeros_of_ne_zero hne))]
  exact curveWindingInt_sq_of_antiperiodic hz hanti hne

private lemma eq_const_of_continuous_sq_eq_one {r : ℝ → ℂ} (hr : Continuous r)
    (hsq : ∀ t, (r t) ^ 2 = 1) : (∀ t, r t = 1) ∨ (∀ t, r t = -1) := by
  have hclopen : ∀ c : ℂ, c ^ 2 = 1 → IsClopen (r ⁻¹' {c}) := fun c hc ↦ by
    refine ⟨isClosed_singleton.preimage hr, ?_⟩
    have heq : r ⁻¹' {c} = r ⁻¹' (Metric.ball c 1) := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, Metric.mem_ball, dist_eq_norm]
      constructor
      · intro hs; rw [hs]; simp
      · intro hlt
        rcases sq_eq_one_iff.mp (hsq s) with hs | hs <;>
          rcases sq_eq_one_iff.mp hc with hc1 | hc1
        · rw [hs, hc1]
        · rw [hs, hc1] at hlt; exact absurd hlt (by norm_num)
        · rw [hs, hc1] at hlt; exact absurd hlt (by norm_num)
        · rw [hs, hc1]
    rw [heq]
    exact Metric.isOpen_ball.preimage hr
  rcases sq_eq_one_iff.mp (hsq 0) with hr0 | hr0
  · left; intro t; exact mem_preimage.mp ((hclopen 1 (by norm_num)).eq_univ ⟨0, hr0⟩ ▸ mem_univ t)
  · right; intro t
    exact mem_preimage.mp ((hclopen (-1) (by norm_num)).eq_univ ⟨0, hr0⟩ ▸ mem_univ t)

/-- Existence and $\pm 1$-uniqueness of a smooth square-root lift of a smooth 1-periodic
nonvanishing curve $\gamma : \mathbb{R} \to \mathbb{C}$, which is 1-periodic when
`curveWindingInt γ` is even and 1-antiperiodic when `curveWindingInt γ` is odd. -/
theorem exists_contDiff_sqrt_lift {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) (hne : ∀ t, γ t ≠ 0) :
    (∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ (∀ t, (z t) ^ 2 = γ t) ∧
      ((Periodic z 1 ∧ Even (curveWindingInt γ)) ∨
        (Antiperiodic z 1 ∧ Odd (curveWindingInt γ)))) ∧
      ∀ z₁ z₂ : ℝ → ℂ, Continuous z₁ → Continuous z₂ →
        (∀ t, (z₁ t) ^ 2 = γ t) → (∀ t, (z₂ t) ^ 2 = γ t) →
        z₁ = z₂ ∨ z₁ = -z₂ := by
  refine ⟨?_, ?_⟩
  · set z : ℝ → ℂ := fun t ↦ Complex.exp (curveLogLift γ t / 2)
    have hz_cd : ContDiff ℝ ∞ z :=
      Complex.contDiff_exp.comp ((contDiff_curveLogLift hγ hne).div_const 2)
    have hz_sq : ∀ t, (z t) ^ 2 = γ t := fun t ↦ by
      simp only [z, sq, ← Complex.exp_add]
      rw [show curveLogLift γ t / 2 + curveLogLift γ t / 2 = curveLogLift γ t by ring]
      exact cexp_curveLogLift hγ hne t
    have hw_shift : ∀ t, curveLogLift γ (t + 1) =
        curveLogLift γ t + 2 * Real.pi * Complex.I * (curveWindingInt γ : ℂ) := fun t ↦ by
      have hcont_q : Continuous (fun s ↦ deriv γ s / γ s) :=
        (contDiff_infty_iff_deriv.mp hγ).2.continuous.div hγ.continuous hne
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hcont_q.intervalIntegrable (μ := volume) 0 t)
        (hcont_q.intervalIntegrable (μ := volume) t (t + 1))
      have ht1 : (∫ s in t..(t + 1), deriv γ s / γ s) = ∫ s in (0 : ℝ)..1, deriv γ s / γ s := by
        simpa [zero_add] using
          (periodic_logDeriv_of_periodic hγ hper).intervalIntegral_add_eq t 0
      rw [curveLogLift, ← hadj, ht1, integral_deriv_div_eq_curveWindingInt hγ hper hne]
      change Complex.log (γ 0) + ((∫ s in (0 : ℝ)..t, deriv γ s / γ s) +
        2 * Real.pi * Complex.I * (curveWindingInt γ : ℂ)) = _
      simp only [curveLogLift]
      ring
    refine ⟨z, hz_cd, hz_sq, ?_⟩
    rcases Int.even_or_odd (curveWindingInt γ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inl ⟨fun t ↦ ?_, ⟨k, hk⟩⟩
      simp only [z, hw_shift t, hk]
      have hdiv : (curveLogLift γ t + 2 * Real.pi * Complex.I * ((k + k : ℤ) : ℂ)) / 2 =
          curveLogLift γ t / 2 + (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hdiv, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩, mul_one]
    · refine Or.inr ⟨fun t ↦ ?_, ⟨k, hk⟩⟩
      simp only [z, hw_shift t, hk]
      have hdiv : (curveLogLift γ t + 2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ)) / 2 =
          (curveLogLift γ t / 2 + (k : ℂ) * (2 * Real.pi * Complex.I)) +
            Real.pi * Complex.I := by push_cast; ring
      rw [hdiv, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one,
        Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩, mul_one]
  · intro z₁ z₂ hz₁ hz₂ hsq₁ hsq₂
    have hz₂_ne : ∀ t, z₂ t ≠ 0 := fun t ht0 ↦ hne t (by rw [← hsq₂ t, ht0, zero_pow two_ne_zero])
    rcases eq_const_of_continuous_sq_eq_one (hz₁.div hz₂ hz₂_ne)
        (fun t ↦ by
          change (z₁ t / z₂ t) ^ 2 = 1
          rw [div_pow, hsq₁ t, hsq₂ t, div_self (hne t)]) with h1 | hm1
    · exact Or.inl (funext fun t ↦ (div_eq_one_iff_eq (hz₂_ne t)).mp (h1 t))
    · refine Or.inr (funext fun t ↦ ?_)
      change z₁ t = -z₂ t
      linear_combination (div_eq_iff (hz₂_ne t)).mp (hm1 t)

end Papers.arxiv_2503_09209

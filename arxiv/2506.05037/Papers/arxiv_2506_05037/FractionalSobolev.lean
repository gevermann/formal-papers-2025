module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.HausdorffCapacity

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fractional Sobolev Spaces, Capacity Comparison, and Limits at Infinity

This module formalizes homogeneous and inhomogeneous fractional Sobolev spaces $\dot{W}_q^{s,p}(X)$
and $W_q^{s,p}(X)$ ($0 < s \le 1$, $0 < p, q < \infty$) on doubling metric measure spaces, the
continuous embedding $\dot{W}_q^{s,p}(X) \subset \dot{M}^{s,p}(X)$ for the full parameter range
$p, q \in (0, \infty)$, the capacity comparison
$\mathrm{Cap}_{M^{s,p}}(E) \le C(p, q, c_\mu)\,\mathrm{Cap}_{W_q^{s,p}}(E)$,
$W_q^{s,p}$-quasicontinuity, and the limit-at-infinity theorem for $W_q^{s,p}$-quasicontinuous
functions in $\dot{W}_q^{s,p}(X)$ ($sp < \sigma$) outside sets thin in codimension-$(sp - \alpha)$
Hausdorff content, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».fracSobolevKernel`,
  `Papers.«arxiv-2506.05037».fracSobolevGradient`,
  `Papers.«arxiv-2506.05037».fracSobolevDotSeminorm`,
  `Papers.«arxiv-2506.05037».MemDotFracSobolev`,
  `Papers.«arxiv-2506.05037».fracSobolevNorm`,
  `Papers.«arxiv-2506.05037».MemFracSobolev`:
  homogeneous and inhomogeneous fractional Sobolev spaces $\dot{W}_q^{s,p}(X)$ and $W_q^{s,p}(X)$.
* `Papers.«arxiv-2506.05037».fracSobolevEmbeddingConst`,
  `Papers.«arxiv-2506.05037».isSGradient_fracSobolevGradient`,
  `Papers.«arxiv-2506.05037».hajlaszDotSeminorm_le_fracSobolevDotSeminorm`,
  `Papers.«arxiv-2506.05037».MemDotFracSobolev.memDotHajlasz`,
  `Papers.«arxiv-2506.05037».MemFracSobolev.memHajlasz`:
  embedding $\dot{W}_q^{s,p}(X) \subset \dot{M}^{s,p}(X)$ with explicit constant
  $C(q, c_\mu)$ (`lem:W,s,p,q-M,s,p`).
* `Papers.«arxiv-2506.05037».fracSobolevCapacity`,
  `Papers.«arxiv-2506.05037».fracSobolevCapacityConst`,
  `Papers.«arxiv-2506.05037».hajlaszCapacity_le_fracSobolevCapacity`:
  $W_q^{s,p}$-capacity and capacity domination
  $\mathrm{Cap}_{M^{s,p}}(E) \le C(p, q, c_\mu)\,\mathrm{Cap}_{W_q^{s,p}}(E)$
  (`lem:cap comparison`).
* `Papers.«arxiv-2506.05037».IsWspqQuasicontinuous`,
  `Papers.«arxiv-2506.05037».IsWspqQuasicontinuous.isMSpQuasicontinuous`,
  and the fractional limit-at-infinity theorem
  `exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside_of_memDotFracSobolev`
  (with canonical-exponent variant `_of_lt_neg_logb`):
  $W_q^{s,p}$-quasicontinuity and limits at infinity for $\dot{W}_q^{s,p}(X)$
  (`thm:W,s,p,q 1`).

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 9 (`s.fract_app`):
  definitions of $\dot{W}_q^{s,p}(X)$, $W_q^{s,p}(X)$, $\mathrm{Cap}_{W_q^{s,p}}$, and
  $W_q^{s,p}$-quasicontinuity, `lem:W,s,p,q-M,s,p`, `lem:cap comparison`, and `thm:W,s,p,q 1`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Fractional Sobolev Spaces \dot{W}_q^{s,p}(X) and W_q^{s,p}(X) -/

section FractionalSobolevSpaces

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The fractional difference quotient integrand
`|u x - u z| ^ q / (dist x z ^ (s * q) * μ (ball x (dist x z)))` in `ℝ≥0∞`. -/
def fracSobolevKernel (s q : ℝ) (μ : Measure X) (u : X → EReal) (x z : X) : ℝ≥0∞ :=
  (u x - u z).abs ^ q /
    (ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z)))

lemma fracSobolevKernel_def (s q : ℝ) (μ : Measure X) (u : X → EReal) (x z : X) :
    fracSobolevKernel s q μ u x z =
      (u x - u z).abs ^ q /
        (ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z))) :=
  rfl

/-- The pointwise fractional `L^q` oscillation gradient
`g(x) = (∫⁻ z, fracSobolevKernel s q μ u x z ∂μ) ^ (1 / q)`. -/
def fracSobolevGradient (s q : ℝ) (μ : Measure X) (u : X → EReal) (x : X) : ℝ≥0∞ :=
  (∫⁻ z, fracSobolevKernel s q μ u x z ∂μ) ^ (1 / q)

lemma fracSobolevGradient_def (s q : ℝ) (μ : Measure X) (u : X → EReal) (x : X) :
    fracSobolevGradient s q μ u x =
      (∫⁻ z, fracSobolevKernel s q μ u x z ∂μ) ^ (1 / q) :=
  rfl

theorem fracSobolevGradient_rpow {s q : ℝ} (hq : 0 < q) (μ : Measure X) (u : X → EReal)
    (x : X) :
    fracSobolevGradient s q μ u x ^ q = ∫⁻ z, fracSobolevKernel s q μ u x z ∂μ := by
  rw [fracSobolevGradient_def, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- The homogeneous fractional Sobolev quasi-seminorm `‖u‖_{\dot{W}_q^{s,p}(X)}`. -/
def fracSobolevDotSeminorm (s p q : ℝ) (μ : Measure X) (u : X → EReal) : ℝ≥0∞ :=
  lpQuasiNorm p μ (fracSobolevGradient s q μ u)

lemma fracSobolevDotSeminorm_def (s p q : ℝ) (μ : Measure X) (u : X → EReal) :
    fracSobolevDotSeminorm s p q μ u = lpQuasiNorm p μ (fracSobolevGradient s q μ u) :=
  rfl

/-- Membership in the homogeneous fractional Sobolev space `\dot{W}_q^{s,p}(X)`:
`u ∈ L^0(X)` and `‖u‖_{\dot{W}_q^{s,p}(X)} < ∞`. -/
def MemDotFracSobolev (s p q : ℝ) (μ : Measure X) (u : X → EReal) : Prop :=
  InL0 μ u ∧ fracSobolevDotSeminorm s p q μ u < ⊤

lemma memDotFracSobolev_def (s p q : ℝ) (μ : Measure X) (u : X → EReal) :
    MemDotFracSobolev s p q μ u = (InL0 μ u ∧ fracSobolevDotSeminorm s p q μ u < ⊤) :=
  rfl

@[grind =]
lemma memDotFracSobolev_iff {s p q : ℝ} {μ : Measure X} {u : X → EReal} :
    MemDotFracSobolev s p q μ u ↔ InL0 μ u ∧ fracSobolevDotSeminorm s p q μ u < ⊤ :=
  Iff.rfl

lemma MemDotFracSobolev.inL0 {s p q : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotFracSobolev s p q μ u) : InL0 μ u :=
  hu.1

lemma MemDotFracSobolev.fracSobolevDotSeminorm_lt_top {s p q : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotFracSobolev s p q μ u) : fracSobolevDotSeminorm s p q μ u < ⊤ :=
  hu.2

/-- The inhomogeneous fractional Sobolev quasi-seminorm
`‖u‖_{W_q^{s,p}(X)} = ‖u‖_{L^p(X)} + ‖u‖_{\dot{W}_q^{s,p}(X)}`. -/
def fracSobolevNorm (s p q : ℝ) (μ : Measure X) (u : X → EReal) : ℝ≥0∞ :=
  lpQuasiNorm p μ (fun x ↦ (u x).abs) + fracSobolevDotSeminorm s p q μ u

lemma fracSobolevNorm_def (s p q : ℝ) (μ : Measure X) (u : X → EReal) :
    fracSobolevNorm s p q μ u =
      lpQuasiNorm p μ (fun x ↦ (u x).abs) + fracSobolevDotSeminorm s p q μ u :=
  rfl

/-- Membership in the inhomogeneous fractional Sobolev space
`W_q^{s,p}(X) = \dot{W}_q^{s,p}(X) ∩ L^p(X)`. -/
def MemFracSobolev (s p q : ℝ) (μ : Measure X) (u : X → EReal) : Prop :=
  MemDotFracSobolev s p q μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤

lemma memFracSobolev_def (s p q : ℝ) (μ : Measure X) (u : X → EReal) :
    MemFracSobolev s p q μ u =
      (MemDotFracSobolev s p q μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤) :=
  rfl

@[grind =]
lemma memFracSobolev_iff {s p q : ℝ} {μ : Measure X} {u : X → EReal} :
    MemFracSobolev s p q μ u ↔
      MemDotFracSobolev s p q μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤ :=
  Iff.rfl

lemma MemFracSobolev.memDotFracSobolev {s p q : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemFracSobolev s p q μ u) : MemDotFracSobolev s p q μ u :=
  hu.1

lemma MemFracSobolev.inL0 {s p q : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemFracSobolev s p q μ u) : InL0 μ u :=
  hu.1.1

lemma MemFracSobolev.inLp {s p q : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemFracSobolev s p q μ u) : InLp p μ u :=
  ⟨hu.inL0, hu.2⟩

theorem memFracSobolev_iff_inL0_and_fracSobolevNorm_lt_top {s p q : ℝ} {μ : Measure X}
    {u : X → EReal} :
    MemFracSobolev s p q μ u ↔ InL0 μ u ∧ fracSobolevNorm s p q μ u < ⊤ := by
  rw [memFracSobolev_iff, memDotFracSobolev_iff, fracSobolevNorm_def, ENNReal.add_lt_top]
  tauto

theorem fracSobolevKernel_zero {s q : ℝ} (hq : 0 < q) (μ : Measure X) (x z : X) :
    fracSobolevKernel s q μ (0 : X → EReal) x z = 0 := by
  simp [fracSobolevKernel_def, ENNReal.zero_rpow_of_pos hq]

theorem fracSobolevGradient_zero {s q : ℝ} (hq : 0 < q) (μ : Measure X) (x : X) :
    fracSobolevGradient s q μ (0 : X → EReal) x = 0 := by
  rw [fracSobolevGradient_def]
  simp_rw [fracSobolevKernel_zero hq]
  rw [lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)]

@[simp]
theorem fracSobolevDotSeminorm_zero {s p q : ℝ} (hp : 0 < p) (hq : 0 < q) (μ : Measure X) :
    fracSobolevDotSeminorm s p q μ (0 : X → EReal) = 0 := by
  rw [fracSobolevDotSeminorm_def, show fracSobolevGradient s q μ (0 : X → EReal) = 0 by
    ext x; exact fracSobolevGradient_zero hq μ x, lpQuasiNorm_zero hp]

@[simp]
theorem fracSobolevNorm_zero {s p q : ℝ} (hp : 0 < p) (hq : 0 < q) (μ : Measure X) :
    fracSobolevNorm s p q μ (0 : X → EReal) = 0 := by
  rw [fracSobolevNorm_def,
    show (fun x : X ↦ ((0 : X → EReal) x).abs) = (0 : X → ℝ≥0∞) by ext x; simp,
    lpQuasiNorm_zero hp, fracSobolevDotSeminorm_zero hp hq, add_zero]

theorem MemDotFracSobolev.zero {s p q : ℝ} (hp : 0 < p) (hq : 0 < q) (μ : Measure X) :
    MemDotFracSobolev s p q μ (0 : X → EReal) :=
  ⟨InL0.const μ 0, by rw [fracSobolevDotSeminorm_zero hp hq]; exact ENNReal.zero_lt_top⟩

theorem MemFracSobolev.zero {s p q : ℝ} (hp : 0 < p) (hq : 0 < q) (μ : Measure X) :
    MemFracSobolev s p q μ (0 : X → EReal) :=
  ⟨MemDotFracSobolev.zero hp hq μ, by
    rw [show (fun x : X ↦ ((0 : X → EReal) x).abs) = (0 : X → ℝ≥0∞) by ext x; simp,
      lpQuasiNorm_zero hp]
    exact ENNReal.zero_lt_top⟩

end FractionalSobolevSpaces

/-! ### 2. Measurability of the Fractional Gradient and Embedding into \dot{M}^{s,p}(X) -/

section Embedding

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma measurable_ball_measure_dist {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) :
    Measurable (fun p : X × X ↦ μ (Metric.ball p.1 (dist p.1 p.2))) := by
  have : SecondCountableTopology X := hstand.secondCountableTopology
  have : SigmaFinite μ := hstand.sigmaFinite
  let U : Set ((X × X) × X) := {q | dist q.1.1 q.2 < dist q.1.1 q.1.2}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_fst.fst.dist continuous_snd) (continuous_fst.fst.dist continuous_fst.snd)
  have hmeas : Measurable (fun p : X × X ↦ ∫⁻ w, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, w) ∂μ) :=
    (measurable_const.indicator hU_open.measurableSet).lintegral_prod_right'
  have heq : (fun p : X × X ↦ ∫⁻ w, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, w) ∂μ) =
      fun p : X × X ↦ μ (Metric.ball p.1 (dist p.1 p.2)) := by
    ext p
    have hset : {w : X | (p, w) ∈ U} = Metric.ball p.1 (dist p.1 p.2) := by
      ext w; simp [U, Metric.mem_ball, dist_comm]
    rw [← lintegral_indicator_one Metric.isOpen_ball.measurableSet, ← hset]
    rfl
  exact heq ▸ hmeas

omit [MetricSpace X] [OpensMeasurableSpace X] in
private lemma measurable_ereal_sub_abs_prod {u : X → EReal} (hu : Measurable u) :
    Measurable (fun p : X × X ↦ (u p.1 - u p.2).abs) := by
  let S : Set (X × X) :=
    {p | (u p.1 = ⊥ ∨ u p.1 = ⊤) ∨ (u p.2 = ⊥ ∨ u p.2 = ⊤)}
  have hS : MeasurableSet S := by
    have h1 : Measurable (fun p : X × X ↦ u p.1) := hu.comp measurable_fst
    have h2 : Measurable (fun p : X × X ↦ u p.2) := hu.comp measurable_snd
    exact ((h1 (measurableSet_singleton ⊥)).union (h1 (measurableSet_singleton ⊤))).union
      ((h2 (measurableSet_singleton ⊥)).union (h2 (measurableSet_singleton ⊤)))
  have hdiff_meas : Measurable (fun p : X × X ↦ (u p.1).toReal - (u p.2).toReal) :=
    (measurable_ereal_toReal.comp (hu.comp measurable_fst)).sub
      (measurable_ereal_toReal.comp (hu.comp measurable_snd))
  have hreal : Measurable (fun p : X × X ↦ ENNReal.ofReal |(u p.1).toReal - (u p.2).toReal|) :=
    (continuous_abs.measurable.comp hdiff_meas).ennreal_ofReal
  let f : X × X → ℝ≥0∞ := fun p ↦ if p ∈ S then (⊤ : ℝ≥0∞) else
    ENNReal.ofReal |(u p.1).toReal - (u p.2).toReal|
  have hf_meas : Measurable f := Measurable.ite hS measurable_const hreal
  have heq : f = fun p : X × X ↦ (u p.1 - u p.2).abs := by
    ext p
    dsimp only [f]
    split_ifs with hp
    · rcases hp with (h1 | h1) | (h2 | h2)
      · rw [h1]; cases u p.2 <;> simp
      · rw [h1]; cases u p.2 <;> simp
      · rw [h2]; cases u p.1 <;> simp
      · rw [h2]; cases u p.1 <;> simp
    · have h1b : u p.1 ≠ ⊥ := fun h ↦ hp (Or.inl (Or.inl h))
      have h1t : u p.1 ≠ ⊤ := fun h ↦ hp (Or.inl (Or.inr h))
      have h2b : u p.2 ≠ ⊥ := fun h ↦ hp (Or.inr (Or.inl h))
      have h2t : u p.2 ≠ ⊤ := fun h ↦ hp (Or.inr (Or.inr h))
      conv_rhs => rw [← EReal.coe_toReal h1t h1b, ← EReal.coe_toReal h2t h2b, abs_sub_coe]
  exact heq ▸ hf_meas

theorem measurable_fracSobolevGradient {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) (s q : ℝ) {u : X → EReal}
    (hu : Measurable u) :
    Measurable (fracSobolevGradient s q μ u) := by
  have : SecondCountableTopology X := hstand.secondCountableTopology
  have : SigmaFinite μ := hstand.sigmaFinite
  have hdist : Measurable (fun p : X × X ↦ dist p.1 p.2) :=
    (continuous_fst.dist continuous_snd).measurable
  have hnum : Measurable (fun p : X × X ↦ (u p.1 - u p.2).abs ^ q) :=
    (measurable_ereal_sub_abs_prod hu).pow_const q
  have hden : Measurable (fun p : X × X ↦
      ENNReal.ofReal (dist p.1 p.2 ^ (s * q)) * μ (Metric.ball p.1 (dist p.1 p.2))) :=
    (hdist.pow_const (s * q)).ennreal_ofReal.mul (measurable_ball_measure_dist hstand)
  have hker : Measurable (fun p : X × X ↦ fracSobolevKernel s q μ u p.1 p.2) :=
    hnum.div hden
  exact hker.lintegral_prod_right'.pow_const (1 / q)

/-- Explicit embedding constant `C(q, c_μ)` for `\dot{W}_q^{s,p}(X) ⊂ \dot{M}^{s,p}(X)`. -/
def fracSobolevEmbeddingConst (q c_μ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / q) + ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ q + 2) * c_μ ^ 2) ^ (1 / q)

lemma fracSobolevEmbeddingConst_def (q c_μ : ℝ) :
    fracSobolevEmbeddingConst q c_μ =
      (2 : ℝ) ^ (1 / q) + ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ q + 2) * c_μ ^ 2) ^ (1 / q) :=
  rfl

theorem fracSobolevEmbeddingConst_pos (q c_μ : ℝ) : 0 < fracSobolevEmbeddingConst q c_μ := by
  rw [fracSobolevEmbeddingConst_def]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos zero_lt_two _
  have h2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ q + 2) * c_μ ^ 2) ^ (1 / q) :=
    Real.rpow_nonneg (by positivity) _
  linarith

private lemma abs_sub_median_ball_le_fracSobolevGradient {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s q : ℝ} (hs0 : 0 < s) (hq : 0 < q)
    {u : X → EReal} (hu : InL0 μ u) {x y : X} (hxy : x ≠ y)
    (hx_bot : u x ≠ ⊥) (hx_top : u x ≠ ⊤) :
    ENNReal.ofReal |(u x).toReal - median μ u (Metric.ball x (dist x y))| ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / q) * dist x y ^ s) * fracSobolevGradient s q μ u x := by
  let r : ℝ := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  let B : Set X := Metric.ball x r
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < μ B := hstand.measure_ball_pos x hr
  have hB_top : μ B < ⊤ := hstand.measure_ball_lt_top x hr
  obtain ⟨B_tilde, hB_sub, hB_tmeas, hμ_half, hpt_med⟩ :=
    exists_subset_abs_median_sub_const_le hu hB_meas hB_pos hB_top (u x).toReal
  let E_fin : Set X := {z | u z = ⊥ ∨ u z = ⊤}
  have hE_fin_null : μ E_fin = 0 := by
    have hset : E_fin = {z | ¬ (u z ≠ ⊥ ∧ u z ≠ ⊤)} := by
      ext z; simp only [E_fin, mem_ofPred_eq]; tauto
    rw [hset]; exact ae_iff.mp hu.ae_finite
  let E_bad : Set X := E_fin ∪ {x}
  have hE_bad_null : μ E_bad = 0 :=
    measure_union_null hE_fin_null (hstand.measure_singleton_eq_zero x)
  let B' : Set X := B_tilde \ E_bad
  have hμB' : μ B' = μ B_tilde := measure_sdiff_null hE_bad_null
  let c : ℝ := |(u x).toReal - median μ u B|
  have hc_nonneg : 0 ≤ c := abs_nonneg _
  have hpt_ker : ∀ z ∈ B',
      ENNReal.ofReal (c ^ q) ≤
        ENNReal.ofReal (r ^ (s * q)) * μ B * fracSobolevKernel s q μ u x z := by
    intro z hz
    have hzB : z ∈ B := hB_sub hz.1
    have hzx : z ≠ x := fun h ↦ hz.2 (Or.inr h)
    have hdxz_pos : 0 < dist x z := dist_pos.mpr (Ne.symm hzx)
    have hdxz_lt : dist x z < r := by simpa [B, Metric.mem_ball, dist_comm] using hzB
    have hmed_le : ENNReal.ofReal c ≤ (u x - u z).abs := by
      have h1 := hpt_med z hz.1
      rw [abs_sub_comm] at h1
      have h1' : ENNReal.ofReal c ≤ (u z - ((u x).toReal : EReal)).abs := h1
      rw [abs_sub_comm_ereal, EReal.coe_toReal hx_top hx_bot] at h1'
      exact h1'
    have hpow_le : ENNReal.ofReal (c ^ q) ≤ (u x - u z).abs ^ q := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hc_nonneg hq.le]
      exact ENNReal.rpow_le_rpow hmed_le hq.le
    have hden_le :
        ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z)) ≤
          ENNReal.ofReal (r ^ (s * q)) * μ B := by
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (measure_mono ?_)
      · exact Real.rpow_le_rpow hdxz_pos.le hdxz_lt.le (mul_nonneg hs0.le hq.le)
      · exact Metric.ball_subset_ball hdxz_lt.le
    have hden_ne0 :
        ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z)) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdxz_pos _)).ne'
        (hstand.measure_ball_ne_zero x hdxz_pos)
    have hden_top :
        ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hstand.measure_ball_ne_top x hdxz_pos)
    rw [fracSobolevKernel_def, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hden_ne0)
      (Or.inl hden_top)]
    calc ENNReal.ofReal (c ^ q) *
          (ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z)))
        ≤ (u x - u z).abs ^ q *
            (ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z))) :=
          mul_le_mul_left hpow_le _
      _ = (ENNReal.ofReal (dist x z ^ (s * q)) * μ (Metric.ball x (dist x z))) *
            (u x - u z).abs ^ q := mul_comm _ _
      _ ≤ (ENNReal.ofReal (r ^ (s * q)) * μ B) * (u x - u z).abs ^ q :=
          mul_le_mul_left hden_le _
  have hint_le : ENNReal.ofReal (c ^ q) * μ B_tilde ≤
      ENNReal.ofReal (r ^ (s * q)) * μ B * ∫⁻ z, fracSobolevKernel s q μ u x z ∂μ := by
    rw [← hμB', ← setLIntegral_const]
    have : μ.IsComplete := hstand.isComplete
    refine (setLIntegral_mono' (hB_tmeas.diff (measurableSet_of_null hE_bad_null))
      fun z hz ↦ hpt_ker z hz).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top.ne)]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have hB_scale : ENNReal.ofReal (c ^ q) * μ B ≤
      (2 * ENNReal.ofReal (r ^ (s * q)) * fracSobolevGradient s q μ u x ^ q) * μ B := by
    calc ENNReal.ofReal (c ^ q) * μ B
        ≤ ENNReal.ofReal (c ^ q) * (2 * μ B_tilde) := mul_le_mul_right hμ_half _
      _ = 2 * (ENNReal.ofReal (c ^ q) * μ B_tilde) := by ring
      _ ≤ 2 * (ENNReal.ofReal (r ^ (s * q)) * μ B *
            ∫⁻ z, fracSobolevKernel s q μ u x z ∂μ) := mul_le_mul_right hint_le 2
      _ = (2 * ENNReal.ofReal (r ^ (s * q)) * fracSobolevGradient s q μ u x ^ q) * μ B := by
          rw [fracSobolevGradient_rpow hq]; ring
  have hq_le : ENNReal.ofReal (c ^ q) ≤
      2 * ENNReal.ofReal (r ^ (s * q)) * fracSobolevGradient s q μ u x ^ q :=
    (ENNReal.mul_le_mul_iff_left hB_pos.ne' hB_top.ne).mp hB_scale
  have hrpow := ENNReal.rpow_le_rpow hq_le (one_div_nonneg.mpr hq.le)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc_nonneg q) (one_div_nonneg.mpr hq.le),
    ← Real.rpow_mul hc_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ← ENNReal.ofReal_ofNat 2,
    ENNReal.ofReal_rpow_of_nonneg zero_le_two (one_div_nonneg.mpr hq.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le _) (one_div_nonneg.mpr hq.le),
    ← Real.rpow_mul hr.le, mul_assoc s q (1 / q), mul_one_div_cancel hq.ne', mul_one,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at hrpow
  exact hrpow

private lemma abs_median_ball_sub_median_ball_le_fracSobolevGradient {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s q : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hq : 0 < q) {u : X → EReal} (hu : InL0 μ u) {x y : X} (hxy : x ≠ y)
    (hy_bot : u y ≠ ⊥) (hy_top : u y ≠ ⊤) :
    ENNReal.ofReal |median μ u (Metric.ball x (dist x y)) -
        median μ u (Metric.ball y (dist x y))| ≤
      ENNReal.ofReal (((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ q + 2) * c_μ ^ 2) ^ (1 / q) *
        dist x y ^ s) * fracSobolevGradient s q μ u y := by
  let r : ℝ := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  let Bx : Set X := Metric.ball x r
  let By : Set X := Metric.ball y r
  have hBx_meas : MeasurableSet Bx := Metric.isOpen_ball.measurableSet
  have hBx_pos : 0 < μ Bx := hstand.measure_ball_pos x hr
  have hBx_top : μ Bx < ⊤ := hstand.measure_ball_lt_top x hr
  let mx : ℝ := median μ u Bx
  let my : ℝ := median μ u By
  have hmed_shift : ENNReal.ofReal |mx - my| ≤
      (2 * ⨍⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ) ^ (1 / q) := by
    have hshift := median_add_const hu hBx_meas hBx_pos hBx_top (-my)
    rw [← sub_eq_add_neg] at hshift
    have habs := abs_median_le_laverage_rpow (hu.add (InL0.const μ (-my)))
      hBx_meas hBx_pos hBx_top hq
    rw [← hshift] at habs
    simpa only [sub_eq_add_neg, EReal.coe_neg] using habs
  have hmed_q : ENNReal.ofReal (|mx - my| ^ q) * μ Bx ≤
      2 * ∫⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ := by
    have hrpow := ENNReal.rpow_le_rpow hmed_shift hq.le
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq.ne', ENNReal.rpow_one, setLAverage_eq, ENNReal.div_eq_inv_mul,
      mul_left_comm (2 : ℝ≥0∞)] at hrpow
    have hmul := mul_le_mul_left hrpow (μ Bx)
    calc ENNReal.ofReal (|mx - my| ^ q) * μ Bx
        ≤ ((μ Bx)⁻¹ * (2 * ∫⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ)) * μ Bx := hmul
      _ = ((μ Bx)⁻¹ * μ Bx) * (2 * ∫⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ) := by ring
      _ = 2 * ∫⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ := by
          rw [ENNReal.inv_mul_cancel hBx_pos.ne' hBx_top.ne, one_mul]
  have hy_med_q : ENNReal.ofReal (|(u y).toReal - my| ^ q) ≤
      2 * ENNReal.ofReal (r ^ (s * q)) * fracSobolevGradient s q μ u y ^ q := by
    have hy1 := abs_sub_median_ball_le_fracSobolevGradient hstand hs0 hq hu hxy.symm hy_bot hy_top
    rw [dist_comm] at hy1
    have hrpow := ENNReal.rpow_le_rpow hy1 hq.le
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul zero_le_two, one_div_mul_cancel hq.ne', Real.rpow_one,
      ← Real.rpow_mul hr.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat] at hrpow
    exact hrpow
  let E_fin : Set X := {z | u z = ⊥ ∨ u z = ⊤}
  have hE_fin_null : μ E_fin = 0 := by
    have hset : E_fin = {z | ¬ (u z ≠ ⊥ ∧ u z ≠ ⊤)} := by
      ext z; simp only [E_fin, mem_ofPred_eq]; tauto
    rw [hset]; exact ae_iff.mp hu.ae_finite
  let E_bad : Set X := E_fin ∪ {y}
  have hE_bad_null : μ E_bad = 0 :=
    measure_union_null hE_fin_null (hstand.measure_singleton_eq_zero y)
  have hdoub4 : μ (Metric.ball x (4 * r)) ≤ ENNReal.ofReal (c_μ ^ 2) * μ Bx := by
    have h1 := hstand.doubling x (by positivity : 0 < 2 * r)
    have h2 := hstand.doubling x hr
    rw [show 2 * (2 * r) = 4 * r by ring] at h1
    refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hstand.c_μ_pos.le, sq]
  have hpt_z : ∀ z ∈ Bx \ E_bad,
      (u z - (my : EReal)).abs ^ q ≤
        ENNReal.ofReal ((2 : ℝ) ^ q) *
          (ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx *
              fracSobolevKernel s q μ u y z +
            ENNReal.ofReal (|(u y).toReal - my| ^ q)) := by
    intro z hz
    have hzBx : z ∈ Bx := hz.1
    have hzy : z ≠ y := fun h ↦ hz.2 (Or.inr h)
    have hzb : u z ≠ ⊥ := fun h ↦ hz.2 (Or.inl (Or.inl h))
    have hzt : u z ≠ ⊤ := fun h ↦ hz.2 (Or.inl (Or.inr h))
    have hdyz_pos : 0 < dist y z := dist_pos.mpr (Ne.symm hzy)
    have hdyz_lt : dist y z < 2 * r := by
      have h1 : dist x z < r := by simpa [Bx, Metric.mem_ball, dist_comm] using hzBx
      have htri := dist_triangle y x z
      rw [dist_comm y x] at htri
      linarith
    have hball_sub : Metric.ball y (dist y z) ⊆ Metric.ball x (4 * r) := by
      intro w hw
      rw [Metric.mem_ball] at hw ⊢
      have htri : dist w x ≤ dist w y + dist y x := dist_triangle w y x
      have hyx_eq : dist y x = r := dist_comm y x
      linarith [hdyz_lt]
    have htri_u : (u z - (my : EReal)).abs ≤
        (u y - u z).abs + ENNReal.ofReal |(u y).toReal - my| := by
      rw [← EReal.coe_toReal hzt hzb, ← EReal.coe_toReal hy_top hy_bot, abs_sub_coe, abs_sub_coe,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := abs_sub_le (u z).toReal (u y).toReal my
      rwa [abs_sub_comm (u z).toReal (u y).toReal] at h1
    have hpow_sum : (u z - (my : EReal)).abs ^ q ≤
        ENNReal.ofReal ((2 : ℝ) ^ q) *
          ((u y - u z).abs ^ q + ENNReal.ofReal (|(u y).toReal - my| ^ q)) := by
      have h1 := ENNReal.rpow_le_rpow htri_u hq.le
      have h2 := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
        (u y - u z).abs (ENNReal.ofReal |(u y).toReal - my|) hq.le
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
        ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg zero_le_two hq.le] at h2
      exact h1.trans h2
    have hker_bound : (u y - u z).abs ^ q ≤
        ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx * fracSobolevKernel s q μ u y z := by
      have hden_le :
          ENNReal.ofReal (dist y z ^ (s * q)) * μ (Metric.ball y (dist y z)) ≤
            ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ((measure_mono hball_sub).trans hdoub4)
        exact Real.rpow_le_rpow hdyz_pos.le hdyz_lt.le (mul_nonneg hs0.le hq.le)
      have hden_ne0 :
          ENNReal.ofReal (dist y z ^ (s * q)) * μ (Metric.ball y (dist y z)) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdyz_pos _)).ne'
          (hstand.measure_ball_ne_zero y hdyz_pos)
      have hden_top :
          ENNReal.ofReal (dist y z ^ (s * q)) * μ (Metric.ball y (dist y z)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hstand.measure_ball_ne_top y hdyz_pos)
      rw [fracSobolevKernel_def, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hden_ne0)
        (Or.inl hden_top)]
      calc (u y - u z).abs ^ q *
            (ENNReal.ofReal (dist y z ^ (s * q)) * μ (Metric.ball y (dist y z)))
          = (ENNReal.ofReal (dist y z ^ (s * q)) * μ (Metric.ball y (dist y z))) *
              (u y - u z).abs ^ q := mul_comm _ _
        _ ≤ (ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx) * (u y - u z).abs ^ q :=
            mul_le_mul_left hden_le _
    exact hpow_sum.trans (mul_le_mul_right (add_le_add hker_bound le_rfl) _)
  have hint_Bx : ∫⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ q) *
        (ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) *
            (∫⁻ z, fracSobolevKernel s q μ u y z ∂μ) +
          ENNReal.ofReal (|(u y).toReal - my| ^ q)) * μ Bx := by
    have hdiff_eq : ∫⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ =
        ∫⁻ z in Bx \ E_bad, (u z - (my : EReal)).abs ^ q ∂μ := by
      refine le_antisymm ?_ (lintegral_mono_set Set.sdiff_subset)
      calc ∫⁻ z in Bx, (u z - (my : EReal)).abs ^ q ∂μ
          ≤ ∫⁻ z in (Bx \ E_bad) ∪ E_bad, (u z - (my : EReal)).abs ^ q ∂μ :=
            lintegral_mono_set (Set.subset_sdiff_union Bx E_bad)
        _ ≤ ∫⁻ z in Bx \ E_bad, (u z - (my : EReal)).abs ^ q ∂μ +
              ∫⁻ z in E_bad, (u z - (my : EReal)).abs ^ q ∂μ := lintegral_union_le _ _ _
        _ = ∫⁻ z in Bx \ E_bad, (u z - (my : EReal)).abs ^ q ∂μ := by
            rw [setLIntegral_measure_zero E_bad _ hE_bad_null, add_zero]
    rw [hdiff_eq]
    have : μ.IsComplete := hstand.isComplete
    have hBx_diff_meas : MeasurableSet (Bx \ E_bad) :=
      hBx_meas.diff (measurableSet_of_null hE_bad_null)
    refine (setLIntegral_mono' hBx_diff_meas fun z hz ↦ hpt_z z hz).trans ?_
    have hpref_top :
        ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        hBx_top.ne
    have hrew : ∀ z : X,
        ENNReal.ofReal ((2 : ℝ) ^ q) *
            (ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx *
                fracSobolevKernel s q μ u y z +
              ENNReal.ofReal (|(u y).toReal - my| ^ q)) =
          (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx) *
              fracSobolevKernel s q μ u y z +
            ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (|(u y).toReal - my| ^ q) := fun z ↦ by
      ring
    simp_rw [hrew]
    rw [lintegral_add_right' _ aemeasurable_const,
      lintegral_const_mul' _ _ hpref_top, setLIntegral_const]
    have hsub_le : μ (Bx \ E_bad) ≤ μ Bx := measure_mono Set.sdiff_subset
    calc (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx) *
            (∫⁻ z in Bx \ E_bad, fracSobolevKernel s q μ u y z ∂μ) +
          ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (|(u y).toReal - my| ^ q) * μ (Bx \ E_bad)
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * μ Bx) *
            (∫⁻ z, fracSobolevKernel s q μ u y z ∂μ) +
          ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (|(u y).toReal - my| ^ q) * μ Bx :=
          add_le_add (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
            (mul_le_mul_right hsub_le _)
      _ = ENNReal.ofReal ((2 : ℝ) ^ q) *
            (ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) *
                (∫⁻ z, fracSobolevKernel s q μ u y z ∂μ) +
              ENNReal.ofReal (|(u y).toReal - my| ^ q)) * μ Bx := by ring
  have hmed_q_le : ENNReal.ofReal (|mx - my| ^ q) ≤
      2 * ENNReal.ofReal ((2 : ℝ) ^ q) *
        (ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * fracSobolevGradient s q μ u y ^ q +
          ENNReal.ofReal (|(u y).toReal - my| ^ q)) := by
    have hmul := hmed_q.trans (mul_le_mul_right hint_Bx 2)
    have hrpow_y : ∫⁻ z, fracSobolevKernel s q μ u y z ∂μ =
        fracSobolevGradient s q μ u y ^ q := (fracSobolevGradient_rpow hq _ _ _).symm
    rw [hrpow_y] at hmul
    exact (ENNReal.mul_le_mul_iff_left hBx_pos.ne' hBx_top.ne).mp
      (hmul.trans_eq (by ring))
  have h2r_le : (2 * r) ^ (s * q) * c_μ ^ 2 ≤ (2 : ℝ) ^ q * c_μ ^ 2 * r ^ (s * q) := by
    rw [Real.mul_rpow zero_le_two hr.le]
    have h2sq : (2 : ℝ) ^ (s * q) ≤ (2 : ℝ) ^ q :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left hq.le hs1)
    have hcm2 : 0 ≤ c_μ ^ 2 := sq_nonneg c_μ
    have hr_nn : 0 ≤ r ^ (s * q) := Real.rpow_nonneg hr.le _
    calc (2 : ℝ) ^ (s * q) * r ^ (s * q) * c_μ ^ 2
        ≤ (2 : ℝ) ^ q * r ^ (s * q) * c_μ ^ 2 := by gcongr
      _ = (2 : ℝ) ^ q * c_μ ^ 2 * r ^ (s * q) := by ring
  have h1_le_cm2 : (1 : ℝ) ≤ c_μ ^ 2 := one_le_pow₀ hstand.one_le_c_μ
  have htotal_q : ENNReal.ofReal (|mx - my| ^ q) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ q + 2) * c_μ ^ 2 * r ^ (s * q)) *
        fracSobolevGradient s q μ u y ^ q := by
    have hinner :
        ENNReal.ofReal ((2 * r) ^ (s * q) * c_μ ^ 2) * fracSobolevGradient s q μ u y ^ q +
          ENNReal.ofReal (|(u y).toReal - my| ^ q) ≤
        ENNReal.ofReal (((2 : ℝ) ^ q + 2) * c_μ ^ 2 * r ^ (s * q)) *
          fracSobolevGradient s q μ u y ^ q := by
      refine (add_le_add
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal h2r_le) _) hy_med_q).trans ?_
      rw [mul_assoc (2 : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞) (ENNReal.ofReal (r ^ (s * q))),
        ← add_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hr_nn : 0 ≤ r ^ (s * q) := Real.rpow_nonneg hr.le _
      have h2_le : 2 * r ^ (s * q) ≤ 2 * c_μ ^ 2 * r ^ (s * q) := by nlinarith
      linarith
    refine hmed_q_le.trans ((mul_le_mul_right hinner _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ) * (2 : ℝ) ^ q * (((2 : ℝ) ^ q + 2) * c_μ ^ 2 * r ^ (s * q)) =
        (2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ q + 2) * c_μ ^ 2 * r ^ (s * q) by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring]
  have hrpow := ENNReal.rpow_le_rpow htotal_q (one_div_nonneg.mpr hq.le)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (one_div_nonneg.mpr hq.le),
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq.le),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, mul_assoc s q (1 / q), mul_one_div_cancel hq.ne', mul_one] at hrpow
  exact hrpow

/-- The scaled fractional gradient `ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ) * g`
is an `s`-gradient of `u` for every `u ∈ L^0(X)` (`0 < s ≤ 1`, `0 < q < ∞`). -/
theorem isSGradient_fracSobolevGradient {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hq : 0 < q) {u : X → EReal} (hu : InL0 μ u) :
    IsSGradient s μ u (fun x ↦
      ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ) * fracSobolevGradient s q μ u x) := by
  refine IsSGradient.le_of_forall hu
    (measurable_const.mul (measurable_fracSobolevGradient hstand s q hu.measurable))
    fun x y hx_bot hx_top hy_bot hy_top ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp [hs0.ne']
  let r : ℝ := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  let mx : ℝ := median μ u (Metric.ball x r)
  let my : ℝ := median μ u (Metric.ball y r)
  have htri : |(u x).toReal - (u y).toReal| ≤
      |(u x).toReal - mx| + |(u y).toReal - my| + |mx - my| := by
    have h1 := abs_sub_le (u x).toReal mx my
    have h2 := abs_sub_le my (u y).toReal (u y).toReal
    have h3 : |my - (u y).toReal| = |(u y).toReal - my| := abs_sub_comm _ _
    linarith [abs_sub_le (u x).toReal my (u y).toReal]
  have h1 := abs_sub_median_ball_le_fracSobolevGradient hstand hs0 hq hu hxy hx_bot hx_top
  have h2 := abs_sub_median_ball_le_fracSobolevGradient hstand hs0 hq hu (Ne.symm hxy) hy_bot hy_top
  rw [dist_comm y x] at h2
  have h3 := abs_median_ball_sub_median_ball_le_fracSobolevGradient
    hstand hs0 hs1 hq hu hxy hy_bot hy_top
  let A : ℝ := (2 : ℝ) ^ (1 / q)
  let B : ℝ := ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ q + 2) * c_μ ^ 2) ^ (1 / q)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg zero_le_two _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hrs_nn : 0 ≤ r ^ s := Real.rpow_nonneg hr.le s
  have hsum_le : ENNReal.ofReal |(u x).toReal - (u y).toReal| ≤
      ENNReal.ofReal (A * r ^ s) * fracSobolevGradient s q μ u x +
        (ENNReal.ofReal (A * r ^ s) * fracSobolevGradient s q μ u y +
          ENNReal.ofReal (B * r ^ s) * fracSobolevGradient s q μ u y) := by
    refine (ENNReal.ofReal_le_ofReal htri).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact (add_le_add (add_le_add h1 h2) h3).trans_eq (add_assoc _ _ _)
  refine hsum_le.trans ?_
  have hA_le : ENNReal.ofReal (A * r ^ s) ≤
      ENNReal.ofReal (r ^ s) * ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ) := by
    rw [← ENNReal.ofReal_mul hrs_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : A ≤ fracSobolevEmbeddingConst q c_μ := by
      rw [fracSobolevEmbeddingConst_def]; dsimp only [A]; linarith
    nlinarith
  have hAB_le : ENNReal.ofReal (A * r ^ s) + ENNReal.ofReal (B * r ^ s) ≤
      ENNReal.ofReal (r ^ s) * ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hrs_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : A * r ^ s + B * r ^ s = r ^ s * fracSobolevEmbeddingConst q c_μ := by
      rw [fracSobolevEmbeddingConst_def]; dsimp only [A, B]; ring
    exact heq.le
  calc ENNReal.ofReal (A * r ^ s) * fracSobolevGradient s q μ u x +
        (ENNReal.ofReal (A * r ^ s) * fracSobolevGradient s q μ u y +
          ENNReal.ofReal (B * r ^ s) * fracSobolevGradient s q μ u y)
      = ENNReal.ofReal (A * r ^ s) * fracSobolevGradient s q μ u x +
          (ENNReal.ofReal (A * r ^ s) + ENNReal.ofReal (B * r ^ s)) *
            fracSobolevGradient s q μ u y := by ring
    _ ≤ (ENNReal.ofReal (r ^ s) * ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ)) *
          fracSobolevGradient s q μ u x +
        (ENNReal.ofReal (r ^ s) * ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ)) *
          fracSobolevGradient s q μ u y :=
        add_le_add (mul_le_mul_left hA_le _) (mul_le_mul_left hAB_le _)
    _ = ENNReal.ofReal (dist x y ^ s) *
          (ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ) * fracSobolevGradient s q μ u x +
            ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ) * fracSobolevGradient s q μ u y) := by
        dsimp only [r]; ring

/-- Homogeneous fractional Sobolev to Hajłasz–Sobolev seminorm estimate (`lem:W,s,p,q-M,s,p`):
`‖u‖_{\dot{M}^{s,p}(X)} ≤ C(q, c_μ) ‖u‖_{\dot{W}_q^{s,p}(X)}`. -/
theorem hajlaszDotSeminorm_le_fracSobolevDotSeminorm {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hq : 0 < q) {u : X → EReal} (hu : InL0 μ u) :
    hajlaszDotSeminorm s p μ u ≤
      ENNReal.ofReal (fracSobolevEmbeddingConst q c_μ) * fracSobolevDotSeminorm s p q μ u :=
  (hajlaszDotSeminorm_le (isSGradient_fracSobolevGradient hstand hs0 hs1 hq hu)).trans_eq
    (lpQuasiNorm_const_mul (μ := μ) hp ENNReal.ofReal_ne_top _)

/-- Continuous embedding `\dot{W}_q^{s,p}(X) ⊂ \dot{M}^{s,p}(X)` (`lem:W,s,p,q-M,s,p`). -/
theorem MemDotFracSobolev.memDotHajlasz {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hq : 0 < q) {u : X → EReal} (hu : MemDotFracSobolev s p q μ u) :
    MemDotHajlasz s p μ u := by
  rw [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top]
  exact (hajlaszDotSeminorm_le_fracSobolevDotSeminorm hstand hs0 hs1 hp hq hu.inL0).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.fracSobolevDotSeminorm_lt_top)

/-- Continuous embedding `W_q^{s,p}(X) ⊂ M^{s,p}(X)`. -/
theorem MemFracSobolev.memHajlasz {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hq : 0 < q) {u : X → EReal} (hu : MemFracSobolev s p q μ u) :
    MemHajlasz s p μ u :=
  ⟨hu.memDotFracSobolev.memDotHajlasz hstand hs0 hs1 hp hq, hu.2⟩

end Embedding

/-! ### 3. Fractional Sobolev Capacity, Capacity Comparison, and Quasicontinuity -/

section FractionalSobolevCapacity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `W_q^{s,p}`-capacity of `E ⊆ X`. -/
def fracSobolevCapacity (s p q : ℝ) (μ : Measure X) (E : Set X) : ℝ≥0∞ :=
  sInf { r | ∃ u, MemFracSobolev s p q μ u ∧
    (∃ U, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, (1 : EReal) ≤ u x) ∧
    r = fracSobolevNorm s p q μ u ^ p }

lemma fracSobolevCapacity_def (s p q : ℝ) (μ : Measure X) (E : Set X) :
    fracSobolevCapacity s p q μ E =
      sInf { r | ∃ u, MemFracSobolev s p q μ u ∧
        (∃ U, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, (1 : EReal) ≤ u x) ∧
        r = fracSobolevNorm s p q μ u ^ p } :=
  rfl

theorem fracSobolevCapacity_le {s p q : ℝ} {μ : Measure X} {E U : Set X} {u : X → EReal}
    (hu : MemFracSobolev s p q μ u) (hU : IsOpen U) (hEU : E ⊆ U)
    (h1 : ∀ x ∈ U, (1 : EReal) ≤ u x) :
    fracSobolevCapacity s p q μ E ≤ fracSobolevNorm s p q μ u ^ p :=
  sInf_le ⟨u, hu, ⟨U, hU, hEU, h1⟩, rfl⟩

theorem fracSobolevCapacity_lt_iff {s p q : ℝ} {μ : Measure X} {E : Set X} {a : ℝ≥0∞} :
    fracSobolevCapacity s p q μ E < a ↔ ∃ u, MemFracSobolev s p q μ u ∧
      (∃ U, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, (1 : EReal) ≤ u x) ∧
      fracSobolevNorm s p q μ u ^ p < a := by
  rw [fracSobolevCapacity_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨u, hu, hU, rfl⟩, hlt⟩ ↦ ⟨u, hu, hU, hlt⟩,
    fun ⟨u, hu, hU, hlt⟩ ↦ ⟨fracSobolevNorm s p q μ u ^ p, ⟨u, hu, hU, rfl⟩, hlt⟩⟩

@[simp]
theorem fracSobolevCapacity_empty {s p q : ℝ} (hp : 0 < p) (hq : 0 < q) (μ : Measure X) :
    fracSobolevCapacity s p q μ (∅ : Set X) = 0 :=
  le_antisymm (by
    simpa [fracSobolevNorm_zero hp hq, ENNReal.zero_rpow_of_pos hp] using
      fracSobolevCapacity_le (E := (∅ : Set X)) (MemFracSobolev.zero (s := s) hp hq μ)
        isOpen_empty Subset.rfl (fun _ hx ↦ hx.elim)) bot_le

theorem fracSobolevCapacity_mono {s p q : ℝ} {μ : Measure X} {E F : Set X} (hEF : E ⊆ F) :
    fracSobolevCapacity s p q μ E ≤ fracSobolevCapacity s p q μ F := by
  refine sInf_le_sInf ?_; rintro _ ⟨u, hu, ⟨U, hU, hFU, h1⟩, rfl⟩
  exact ⟨u, hu, ⟨U, hU, hEF.trans hFU, h1⟩, rfl⟩

/-- Explicit capacity-comparison constant `C(p, q, c_μ) = (max 1 (C(q, c_μ))) ^ p`. -/
def fracSobolevCapacityConst (p q c_μ : ℝ) : ℝ :=
  (max 1 (fracSobolevEmbeddingConst q c_μ)) ^ p

lemma fracSobolevCapacityConst_def (p q c_μ : ℝ) :
    fracSobolevCapacityConst p q c_μ = (max 1 (fracSobolevEmbeddingConst q c_μ)) ^ p :=
  rfl

theorem fracSobolevCapacityConst_pos (p q c_μ : ℝ) : 0 < fracSobolevCapacityConst p q c_μ :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) p

end FractionalSobolevCapacity

section CapacityComparison

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Comparison of `M^{s,p}`-capacity and `W_q^{s,p}`-capacity (`lem:cap comparison`):
`\mathrm{Cap}_{M^{s,p}}(E) ≤ C(p, q, c_μ) \mathrm{Cap}_{W_q^{s,p}}(E)`. -/
theorem hajlaszCapacity_le_fracSobolevCapacity {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (E : Set X) :
    hajlaszCapacity s p μ E ≤
      ENNReal.ofReal (fracSobolevCapacityConst p q c_μ) * fracSobolevCapacity s p q μ E := by
  let M : ℝ := max 1 (fracSobolevEmbeddingConst q c_μ)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hC_eq : ENNReal.ofReal (fracSobolevCapacityConst p q c_μ) = ENNReal.ofReal M ^ p := by
    rw [fracSobolevCapacityConst_def, ENNReal.ofReal_rpow_of_nonneg hM_pos.le hp.le]
  let C : ℝ≥0∞ := ENNReal.ofReal (fracSobolevCapacityConst p q c_μ)
  have hC_ne0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (fracSobolevCapacityConst_pos p q c_μ)).ne'
  have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
  suffices hinv : C⁻¹ * hajlaszCapacity s p μ E ≤ fracSobolevCapacity s p q μ E by
    calc hajlaszCapacity s p μ E
        = C * (C⁻¹ * hajlaszCapacity s p μ E) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hC_ne0 hC_top, one_mul]
      _ ≤ C * fracSobolevCapacity s p q μ E := mul_le_mul_right hinv C
  rw [fracSobolevCapacity_def]
  refine le_sInf ?_
  rintro _ ⟨u, hu, ⟨U, hU, hEU, h1⟩, rfl⟩
  have hu_haj : MemHajlasz s p μ u := hu.memHajlasz hstand hs0 hs1 hp hq
  have hnorm_le : hajlaszNorm s p μ u ≤ ENNReal.ofReal M * fracSobolevNorm s p q μ u := by
    rw [hajlaszNorm_def, fracSobolevNorm_def, mul_add]
    refine add_le_add ?_ ?_
    · exact le_mul_of_one_le_left bot_le
        (by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hM_pos.le])
    · refine (hajlaszDotSeminorm_le_fracSobolevDotSeminorm hstand hs0 hs1 hp hq hu.inL0).trans ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
  have hcap_le : hajlaszCapacity s p μ E ≤ C * fracSobolevNorm s p q μ u ^ p := by
    refine (hajlaszCapacity_le hu_haj hU hEU h1).trans ?_
    rw [show C = ENNReal.ofReal M ^ p from hC_eq, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow hnorm_le hp.le
  calc C⁻¹ * hajlaszCapacity s p μ E
      ≤ C⁻¹ * (C * fracSobolevNorm s p q μ u ^ p) := mul_le_mul_right hcap_le C⁻¹
    _ = fracSobolevNorm s p q μ u ^ p := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hC_ne0 hC_top, one_mul]

end CapacityComparison

/-! ### 4. W_q^{s,p}-Quasicontinuity and Limits at Infinity -/

section FractionalQuasicontinuity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- `u : X → EReal` is `W_q^{s,p}`-quasicontinuous if `u ∈ L^0(X)` and for every `ε > 0`, there
is a set `E` with `Cap_{W_q^{s,p}}(E) < ε` such that `u` is finite on `Eᶜ` and
`x ↦ (u x).toReal` is continuous on `Eᶜ`. -/
def IsWspqQuasicontinuous (s p q : ℝ) (μ : Measure X) (u : X → EReal) : Prop :=
  InL0 μ u ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set X,
    fracSobolevCapacity s p q μ E < ε ∧
    (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
    ContinuousOn (fun x ↦ (u x).toReal) Eᶜ

lemma isWspqQuasicontinuous_def (s p q : ℝ) (μ : Measure X) (u : X → EReal) :
    IsWspqQuasicontinuous s p q μ u =
      (InL0 μ u ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set X,
        fracSobolevCapacity s p q μ E < ε ∧
        (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
        ContinuousOn (fun x ↦ (u x).toReal) Eᶜ) :=
  rfl

@[grind =]
lemma isWspqQuasicontinuous_iff {s p q : ℝ} {μ : Measure X} {u : X → EReal} :
    IsWspqQuasicontinuous s p q μ u ↔
      InL0 μ u ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set X,
        fracSobolevCapacity s p q μ E < ε ∧
        (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
        ContinuousOn (fun x ↦ (u x).toReal) Eᶜ :=
  Iff.rfl

lemma IsWspqQuasicontinuous.inL0 {s p q : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : IsWspqQuasicontinuous s p q μ u) : InL0 μ u :=
  hu.1

/-- Every continuous real-valued function is `W_q^{s,p}`-quasicontinuous. -/
theorem IsWspqQuasicontinuous.of_continuous [OpensMeasurableSpace X] {s p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (μ : Measure X) {f : X → ℝ} (hf : Continuous f) :
    IsWspqQuasicontinuous s p q μ (fun x ↦ (f x : EReal)) := by
  refine ⟨InL0.of_continuous μ hf, fun ε hε ↦ ⟨∅, ?_, ?_, ?_⟩⟩
  · simpa only [fracSobolevCapacity_empty hp hq] using hε
  · intro x _; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · simpa only [EReal.toReal_coe] using hf.continuousOn

end FractionalQuasicontinuity

section MainFractionalTheorem

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Every `W_q^{s,p}`-quasicontinuous function is `M^{s,p}`-quasicontinuous (`0 < s ≤ 1`,
`0 < p, q < ∞`). -/
theorem IsWspqQuasicontinuous.isMSpQuasicontinuous {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hq : 0 < q) {u : X → EReal} (hu : IsWspqQuasicontinuous s p q μ u) :
    IsMSpQuasicontinuous s p μ u := by
  refine ⟨hu.inL0, fun ε hε ↦ ?_⟩
  let C : ℝ≥0∞ := ENNReal.ofReal (fracSobolevCapacityConst p q c_μ)
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mpr (fracSobolevCapacityConst_pos p q c_μ)
  have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let δ : ℝ≥0∞ := min 1 (ε / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (ENNReal.div_pos hε.ne' hC_top)
  obtain ⟨E, hcap, hfin, hcont⟩ := hu.2 δ hδ_pos
  refine ⟨E, ?_, hfin, hcont⟩
  have hδ_le : δ ≤ ε / C := min_le_right _ _
  have hcap_lt : fracSobolevCapacity s p q μ E < ε / C := hcap.trans_le hδ_le
  have hmul_lt : fracSobolevCapacity s p q μ E * C < (ε / C) * C :=
    (ENNReal.mul_lt_mul_iff_left hC_pos.ne' hC_top).mpr hcap_lt
  rw [mul_comm, mul_comm (ε / C) C] at hmul_lt
  have hCε_le : C * (ε / C) ≤ ε := ENNReal.mul_div_le
  exact (hajlaszCapacity_le_fracSobolevCapacity hstand hs0 hs1 hp hq E).trans_lt
    (hmul_lt.trans_le hCε_le)

/-- Main limit-at-infinity theorem for homogeneous fractional Sobolev functions (`thm:W,s,p,q 1`):
if `0 < s ≤ 1`, `0 < p, q < ∞`, `s * p < σ`, and `u ∈ \dot{W}_q^{s,p}(X)` is
`W_q^{s,p}`-quasicontinuous, then for every `O : X` there exists an exceptional set `E(O)` thin in
codimension-`(s * p - α)` Hausdorff content for all `0 < α < s * p` outside which `u x → c` as
`dist x O → ∞`, where `c : ℝ` is the `O`-independent annulus-median limit from Lemma `l4`. -/
theorem exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside_of_memDotFracSobolev
    {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hsp : s * p < σ) {u : X → EReal}
    (hu : MemDotFracSobolev s p q μ u) (hu_qc : IsWspqQuasicontinuous s p q μ u) :
    ∃ c : ℝ,
      (∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) ∧
      ∀ O : X, ∃ E : Set X,
        (∀ {α : ℝ}, 0 < α → α < s * p →
          Tendsto
            (fun m : ℕ ↦ ∑' j : ℕ,
              if m ≤ j then
                codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
                  (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
              else 0)
            atTop (𝓝 0)) ∧
        HasLimitAtInfinityOutside u O E c :=
  exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside hstand hσ hs0 hs1 hp hsp
    (hu.memDotHajlasz hstand hs0 hs1 hp hq)
    (hu_qc.isMSpQuasicontinuous hstand hs0 hs1 hp hq)

/-- Canonical-exponent variant of
`exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside_of_memDotFracSobolev` using
`σ = -Real.logb κ c_R`. -/
theorem
    exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside_of_memDotFracSobolev_of_lt_neg_logb
    {c_μ c_R κ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hsp : s * p < -Real.logb κ c_R) {u : X → EReal}
    (hu : MemDotFracSobolev s p q μ u) (hu_qc : IsWspqQuasicontinuous s p q μ u) :
    ∃ c : ℝ,
      (∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) ∧
      ∀ O : X, ∃ E : Set X,
        (∀ {α : ℝ}, 0 < α → α < s * p →
          Tendsto
            (fun m : ℕ ↦ ∑' j : ℕ,
              if m ≤ j then
                codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
                  (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
              else 0)
            atTop (𝓝 0)) ∧
        HasLimitAtInfinityOutside u O E c :=
  exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside_of_memDotFracSobolev hstand
    hstand.iteratedReverseDoublingWith hs0 hs1 hp hq hsp hu hu_qc

end MainFractionalTheorem

end

end Papers.arxiv_2506_05037

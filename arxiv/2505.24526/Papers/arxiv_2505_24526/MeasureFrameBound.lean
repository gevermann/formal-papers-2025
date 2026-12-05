module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2505_24526.FrameBound

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Measure-Theoretic Tight Frames, Frobenius Spectral Bound, and Equality Rigidity

This module establishes the measure-theoretic ($L^2(\mu)$) counterpart of the frame coherence
upper bound and equality characterization from Theorem 1.1 of Tomasz Kobos, *Spaces with the
maximal projection constant revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

Given a Borel probability measure `μ` on a compact topological space `Ω` and a continuous tight
frame map `u : Ω → EuclideanSpace 𝕜 (Fin n)` satisfying
`∫ ω, ⟪u ω, x⟫_𝕜 • u ω ∂μ = x` for all `x`, we prove the Parseval, trace, and product-$L^2$
bounds, establish a finite-dimensional Frobenius spectral-theorem trace inequality on subspaces of
Hermitian matrices, deduce the König–Tomczak-Jaegermann bound
`∫ p, ‖⟪u p.2, u p.1⟫_𝕜‖ ∂(μ × μ) ≤ konigTomczakBound 𝕜 n`, and characterize equality on
`Measure.support (μ : Measure Ω)`: `‖u ω‖ = √n` everywhere on `supp μ` and the normalized vectors
`(‖u ω‖⁻¹ : ℝ) • u ω` project onto a maximal equiangular tight frame `w` with equal weights
`1 / Matrix.gerzonBound 𝕜 n`.

## Main declarations

- `Papers.arxiv_2505_24526.HasIntegralTightFrame`: `1`-tight frame condition for a measurable
  map `u : Ω → EuclideanSpace 𝕜 (Fin n)` with respect to `μ : ProbabilityMeasure Ω`.
- `Papers.arxiv_2505_24526.HasIntegralTightFrame.integral_norm_inner_sq`,
  `Papers.arxiv_2505_24526.HasIntegralTightFrame.integral_norm_sq`,
  `Papers.arxiv_2505_24526.HasIntegralTightFrame.sq_integral_norm_le`,
  `Papers.arxiv_2505_24526.HasIntegralTightFrame.prod_integral_norm_inner_sq_le`: integral
  Parseval, trace, variance, and normalized product-$L^2$ bounds.
- `Papers.arxiv_2505_24526.sq_integral_le_finrank_mul_prod_integral_sq`: finite-dimensional
  Frobenius spectral-theorem trace inequality on subspaces `W_sub ≤ hermitianSubmodule 𝕜 n`.
- `Papers.arxiv_2505_24526.integral_bukhCox_sandwich`: integral Bukh–Cox defect sandwich
  inequality on a measurable conull set `S`.
- `Papers.arxiv_2505_24526.integral_frame_coherence_le_konigTomczakBound`: measure-theoretic
  König–Tomczak-Jaegermann coherence upper bound.
- `Papers.arxiv_2505_24526.integral_frame_coherence_eq_konigTomczakBound_imp`: equality
  rigidity on `Measure.support (μ : Measure Ω)` yielding constant norm `√n` and equidistribution
  over a maximal ETF `w` up to unimodular phases.
-/

public section

namespace Papers.arxiv_2505_24526

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology Matrix

/-! ### 1. Integral Tight Frames and Basic Identities -/

section IntegralTightFrame

/-- A map `u : Ω → EuclideanSpace 𝕜 (Fin n)` is a `1`-tight frame with respect to a probability
measure `μ : ProbabilityMeasure Ω` if `∫ ω, ⟪u ω, x⟫_𝕜 • u ω ∂μ = x` for every
`x : EuclideanSpace 𝕜 (Fin n)`. -/
def HasIntegralTightFrame (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (u : Ω → EuclideanSpace 𝕜 (Fin n)) : Prop :=
  ∀ x : EuclideanSpace 𝕜 (Fin n),
    (∫ ω, ⟪u ω, x⟫_𝕜 • u ω ∂(μ : Measure Ω)) = x

/-- Defining formula for `HasIntegralTightFrame`. -/
theorem hasIntegralTightFrame_def (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (u : Ω → EuclideanSpace 𝕜 (Fin n)) :
    HasIntegralTightFrame 𝕜 μ u =
      ∀ x : EuclideanSpace 𝕜 (Fin n), (∫ ω, ⟪u ω, x⟫_𝕜 • u ω ∂(μ : Measure Ω)) = x := by rfl

@[simp, grind =]
theorem hasIntegralTightFrame_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)} :
    HasIntegralTightFrame 𝕜 μ u ↔
      ∀ x : EuclideanSpace 𝕜 (Fin n), (∫ ω, ⟪u ω, x⟫_𝕜 • u ω ∂(μ : Measure Ω)) = x := Iff.rfl

private lemma integrable_of_continuous_compact {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [NormedAddCommGroup E]
    [SecondCountableTopology E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ hC ω (Set.mem_univ ω))

private lemma integrable_prod_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω × Ω → ℝ} (hf_sm : StronglyMeasurable f) {B : ℝ}
    (hf_b : ∀ p, 0 ≤ f p ∧ f p ≤ B) : Integrable f (μ.prod μ) :=
  (integrable_const B).mono' hf_sm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hf_b p).1]; exact (hf_b p).2)

private lemma norm_inner_real_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : EuclideanSpace 𝕜 (Fin n)) :
    ‖⟪a • x, b • y⟫_𝕜‖ = a * b * ‖⟪x, y⟫_𝕜‖ := by
  rw [← algebraMap_smul 𝕜 a x, ← algebraMap_smul 𝕜 b y, inner_smul_left, inner_smul_right,
    norm_mul, norm_mul]
  simp only [RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg ha, abs_of_nonneg hb]
  ring

private lemma norm_inv_smul_le_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (x : EuclideanSpace 𝕜 (Fin n)) : ‖(‖x‖⁻¹ : ℝ) • x‖ ≤ 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  · exact (norm_inv_norm_smul h0).le

private lemma norm_inner_inv_smul_le_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (x y : EuclideanSpace 𝕜 (Fin n)) :
    ‖⟪(‖x‖⁻¹ : ℝ) • x, (‖y‖⁻¹ : ℝ) • y⟫_𝕜‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans <|
    (mul_le_mul (norm_inv_smul_le_one x) (norm_inv_smul_le_one y)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Parseval identity for a continuous integral `1`-tight frame:
`∫ ω, ‖⟪u ω, x⟫_𝕜‖ ^ 2 ∂μ = ‖x‖ ^ 2`. -/
theorem HasIntegralTightFrame.integral_norm_inner_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u) (x : EuclideanSpace 𝕜 (Fin n)) :
    ∫ ω, ‖⟪u ω, x⟫_𝕜‖ ^ 2 ∂(μ : Measure Ω) = ‖x‖ ^ 2 := by
  let φ : EuclideanSpace 𝕜 (Fin n) →L[ℝ] ℝ :=
    RCLike.reCLM.comp ((innerSL 𝕜 x).restrictScalars ℝ)
  have hf_int : Integrable (fun ω ↦ ⟪u ω, x⟫_𝕜 • u ω) (μ : Measure Ω) :=
    integrable_of_continuous_compact (by fun_prop)
  have hcomm := φ.integral_comp_comm hf_int
  rw [hu x] at hcomm
  have hlhs : φ x = ‖x‖ ^ 2 := by dsimp [φ]; rw [inner_self_eq_norm_sq]
  have hrhs (ω : Ω) : φ (⟪u ω, x⟫_𝕜 • u ω) = ‖⟪u ω, x⟫_𝕜‖ ^ 2 := by
    dsimp [φ]
    rw [inner_smul_right, ← inner_conj_symm (u ω) x, mul_comm, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.norm_conj]
  rw [hlhs] at hcomm
  rw [← hcomm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hrhs ω).symm)

/-- Trace identity for a continuous integral `1`-tight frame:
`∫ ω, ‖u ω‖ ^ 2 ∂μ = n`. -/
theorem HasIntegralTightFrame.integral_norm_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u) :
    ∫ ω, ‖u ω‖ ^ 2 ∂(μ : Measure Ω) = (n : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  have hcoord (r : Fin n) : ∫ ω, ‖⟪u ω, b r⟫_𝕜‖ ^ 2 ∂(μ : Measure Ω) = 1 := by
    simpa [b.orthonormal.1 r] using hu.integral_norm_inner_sq hu_cont (b r)
  have hcoord_int (r : Fin n) : Integrable (fun ω ↦ ‖⟪u ω, b r⟫_𝕜‖ ^ 2) (μ : Measure Ω) :=
    integrable_of_continuous_compact ((hu_cont.inner continuous_const).norm.pow 2)
  have hsum := integral_finsetSum (Finset.univ : Finset (Fin n)) fun r _ ↦ hcoord_int r
  have hlhs : (∑ r : Fin n, ∫ ω, ‖⟪u ω, b r⟫_𝕜‖ ^ 2 ∂(μ : Measure Ω)) = (n : ℝ) := by
    simp [hcoord]
  have hterm (ω : Ω) : (∑ r : Fin n, ‖⟪u ω, b r⟫_𝕜‖ ^ 2) = ‖u ω‖ ^ 2 := by
    have hbr := b.sum_sq_norm_inner_right (u ω)
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hbr
    rw [norm_inner_symm]
  rw [← hlhs, ← hsum]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hterm ω).symm)

private lemma integral_norm_sub_const_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u) (c : ℝ) :
    ∫ ω, (‖u ω‖ - c) ^ 2 ∂(μ : Measure Ω) =
      (n : ℝ) - 2 * c * ∫ ω, ‖u ω‖ ∂(μ : Measure Ω) + c ^ 2 := by
  have hint1 : Integrable (fun ω ↦ ‖u ω‖) (μ : Measure Ω) :=
    integrable_of_continuous_compact hu_cont.norm
  have hint2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) (μ : Measure Ω) :=
    integrable_of_continuous_compact (hu_cont.norm.pow 2)
  have hpt (ω : Ω) : (‖u ω‖ - c) ^ 2 = (‖u ω‖ ^ 2 - 2 * c * ‖u ω‖) + c ^ 2 := by ring
  simp_rw [hpt]
  rw [integral_add (f := fun ω ↦ ‖u ω‖ ^ 2 - 2 * c * ‖u ω‖) (g := fun _ ↦ c ^ 2)
      (hint2.sub (hint1.const_mul _)) (integrable_const _),
    integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    hu.integral_norm_sq hu_cont]

/-- Cauchy–Schwarz bound `(∫ ω, ‖u ω‖ ∂μ) ^ 2 ≤ n` for a continuous integral `1`-tight frame. -/
theorem HasIntegralTightFrame.sq_integral_norm_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u) :
    (∫ ω, ‖u ω‖ ∂(μ : Measure Ω)) ^ 2 ≤ (n : ℝ) := by
  let m : ℝ := ∫ ω, ‖u ω‖ ∂(μ : Measure Ω)
  have hnonneg : 0 ≤ ∫ ω, (‖u ω‖ - m) ^ 2 ∂(μ : Measure Ω) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_norm_sub_const_sq hu hu_cont m] at hnonneg
  linarith

/-- Normalized product-$L^2$ coherence bound for a continuous integral `1`-tight frame:
`∫ p, ‖u p.1‖ * ‖u p.2‖ * ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2`
is at most `1` with respect to `μ × μ`. -/
theorem HasIntegralTightFrame.prod_integral_norm_inner_sq_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u) :
    ∫ p : Ω × Ω,
        ‖u p.1‖ * ‖u p.2‖ *
          ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2
        ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) ≤ 1 := by
  let μm : Measure Ω := (μ : Measure Ω)
  have hsm_1 : StronglyMeasurable (fun p : Ω × Ω ↦ u p.1) :=
    hu_cont.stronglyMeasurable.comp_measurable measurable_fst
  have hsm_2 : StronglyMeasurable (fun p : Ω × Ω ↦ u p.2) :=
    hu_cont.stronglyMeasurable.comp_measurable measurable_snd
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu_cont.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (u μ.nonempty.some)).trans (hC _ (Set.mem_univ _))
  have hnorm1 : StronglyMeasurable (fun p : Ω × Ω ↦ ‖u p.1‖) :=
    continuous_norm.comp_stronglyMeasurable hsm_1
  have hnorm2 : StronglyMeasurable (fun p : Ω × Ω ↦ ‖u p.2‖) :=
    continuous_norm.comp_stronglyMeasurable hsm_2
  let f1 : Ω × Ω → ℝ := fun p ↦
    if u p.1 = 0 then 0 else (‖u p.1‖⁻¹) ^ 2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2
  have hf1_sm : StronglyMeasurable f1 := by
    have hset : MeasurableSet {p : Ω × Ω | u p.1 = 0} :=
      (isClosed_singleton.preimage hu_cont).measurableSet.preimage measurable_fst
    have hinner : StronglyMeasurable (fun p : Ω × Ω ↦ ‖⟪u p.2, u p.1⟫_𝕜‖) :=
      continuous_norm.comp_stronglyMeasurable
        (continuous_inner.comp_stronglyMeasurable (hsm_2.prodMk hsm_1))
    exact StronglyMeasurable.ite hset stronglyMeasurable_const
      ((hnorm1.measurable.inv.stronglyMeasurable.pow 2).mul (hinner.pow 2))
  have hf1_int : Integrable f1 (μm.prod μm) :=
    integrable_prod_of_bound hf1_sm (B := C ^ 2) fun p ↦
      ⟨by dsimp [f1]; split_ifs <;> positivity, by
        dsimp [f1]; split_ifs with h0
        · positivity
        · have hsq : ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 ≤ (‖u p.2‖ * ‖u p.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
          have hnorm0 : ‖u p.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
          have hmul : (‖u p.1‖⁻¹) ^ 2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 ≤ ‖u p.2‖ ^ 2 := by
            calc _ ≤ (‖u p.1‖⁻¹) ^ 2 * (‖u p.2‖ * ‖u p.1‖) ^ 2 := by gcongr
              _ = ‖u p.2‖ ^ 2 := by field_simp [hnorm0]
          exact hmul.trans (pow_le_pow_left₀ (norm_nonneg _) (hC p.2 (Set.mem_univ _)) 2)⟩
  have hf1_le : ∫ p, f1 p ∂(μm.prod μm) ≤ 1 := by
    rw [integral_prod f1 hf1_int]
    have hfiber (ω₁ : Ω) : ∫ ω₂, f1 (ω₁, ω₂) ∂μm ≤ 1 := by
      dsimp [f1]
      by_cases h0 : u ω₁ = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [integral_const_mul, hu.integral_norm_inner_sq hu_cont (u ω₁)]
        have hnorm0 : ‖u ω₁‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        rw [show (‖u ω₁‖⁻¹) ^ 2 * ‖u ω₁‖ ^ 2 = 1 by field_simp [hnorm0]]
    exact (integral_mono hf1_int.integral_prod_left (integrable_const 1) hfiber).trans_eq
      (by simp [μm])
  let f2 : Ω × Ω → ℝ := fun p ↦ f1 p.swap
  have hf2_int : Integrable f2 (μm.prod μm) := hf1_int.swap
  have hf2_le : ∫ p, f2 p ∂(μm.prod μm) ≤ 1 := by
    rw [integral_prod_swap f1]; exact hf1_le
  let g : Ω × Ω → ℝ := fun p ↦
    ‖u p.1‖ * ‖u p.2‖ * ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2
  have hg_sm : StronglyMeasurable g := by
    have hv1 := (hnorm1.measurable.inv.stronglyMeasurable).smul hsm_1
    have hv2 := (hnorm2.measurable.inv.stronglyMeasurable).smul hsm_2
    exact (hnorm1.mul hnorm2).mul
      ((continuous_norm.comp_stronglyMeasurable
        (continuous_inner.comp_stronglyMeasurable (hv2.prodMk hv1))).pow 2)
  have hg_int : Integrable g (μm.prod μm) := by
    refine integrable_prod_of_bound hg_sm (B := C ^ 2) fun p ↦ ⟨by dsimp [g]; positivity, ?_⟩
    have hsq : ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2 ≤ 1 :=
      (pow_le_one₀ (norm_nonneg _) (norm_inner_inv_smul_le_one (u p.2) (u p.1)))
    have hle1 : g p ≤ ‖u p.1‖ * ‖u p.2‖ * 1 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hle2 : ‖u p.1‖ * ‖u p.2‖ ≤ C * C := by gcongr <;> exact hC _ (Set.mem_univ _)
    linarith
  have hg_le (p : Ω × Ω) : g p ≤ (1 / 2 : ℝ) * (f1 p + f2 p) := by
    have hf1_nn : 0 ≤ f1 p := by dsimp [f1]; split_ifs <;> positivity
    have hf2_nn : 0 ≤ f2 p := by dsimp [f2, f1]; split_ifs <;> positivity
    by_cases h1 : u p.1 = 0
    · simp only [g, h1, norm_zero, zero_mul]; linarith
    · by_cases h2 : u p.2 = 0
      · simp only [g, h2, norm_zero, mul_zero, zero_mul]; linarith
      · have hn1 : ‖u p.1‖ ≠ 0 := norm_ne_zero_iff.mpr h1
        have hn2 : ‖u p.2‖ ≠ 0 := norm_ne_zero_iff.mpr h2
        have hgp : g p = (‖u p.1‖⁻¹ * ‖u p.2‖⁻¹) * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 := by
          dsimp [g]
          rw [norm_inner_real_smul (inv_nonneg.mpr (norm_nonneg _))
            (inv_nonneg.mpr (norm_nonneg _))]
          field_simp [hn1, hn2]
        have hf1p : f1 p = (‖u p.1‖⁻¹) ^ 2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 := by dsimp [f1]; simp [h1]
        have hf2p : f2 p = (‖u p.2‖⁻¹) ^ 2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 := by
          dsimp [f2, f1]; simp [h2, norm_inner_symm]
        have hamgm : ‖u p.1‖⁻¹ * ‖u p.2‖⁻¹ ≤
            (1 / 2 : ℝ) * ((‖u p.1‖⁻¹) ^ 2 + (‖u p.2‖⁻¹) ^ 2) := by
          nlinarith [sq_nonneg (‖u p.1‖⁻¹ - ‖u p.2‖⁻¹)]
        have hinner_sq : 0 ≤ ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 := sq_nonneg _
        rw [hgp, hf1p, hf2p]; nlinarith
  have hm_eq : ((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) = μm.prod μm := rfl
  rw [hm_eq]
  calc ∫ p, g p ∂(μm.prod μm)
      ≤ ∫ p, (1 / 2 : ℝ) * (f1 p + f2 p) ∂(μm.prod μm) :=
        integral_mono hg_int ((hf1_int.add hf2_int).const_mul (1 / 2 : ℝ)) hg_le
    _ = (1 / 2 : ℝ) * (∫ p, f1 p ∂(μm.prod μm) + ∫ p, f2 p ∂(μm.prod μm)) := by
        rw [integral_const_mul, integral_add hf1_int hf2_int]
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := by linarith
    _ = 1 := by norm_num

end IntegralTightFrame

/-! ### 2. Frobenius Inner Product Wrapper and Finite-Dimensional Spectral Bound -/

section FrobeniusSpectral

private structure FrobMat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) 𝕜

private lemma FrobMat.ext {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {x y : FrobMat 𝕜 n}
    (h : x.mat = y.mat) : x = y := by
  cases x; cases y; congr

private local instance instAddCommGroupFrobMat {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    AddCommGroup (FrobMat 𝕜 n) where
  add x y := ⟨x.mat + y.mat⟩
  add_assoc x y z := FrobMat.ext (add_assoc x.mat y.mat z.mat)
  zero := ⟨0⟩
  zero_add x := FrobMat.ext (zero_add x.mat)
  add_zero x := FrobMat.ext (add_zero x.mat)
  nsmul k x := ⟨k • x.mat⟩
  nsmul_zero x := FrobMat.ext (zero_smul ℕ x.mat)
  nsmul_succ k x := FrobMat.ext (succ_nsmul x.mat k)
  neg x := ⟨-x.mat⟩
  sub x y := ⟨x.mat - y.mat⟩
  sub_eq_add_neg x y := FrobMat.ext (sub_eq_add_neg x.mat y.mat)
  zsmul k x := ⟨k • x.mat⟩
  zsmul_zero' x := FrobMat.ext (zero_smul ℤ x.mat)
  zsmul_succ' k x := FrobMat.ext (by
    change ((k + 1 : ℕ) : ℤ) • x.mat = (k : ℤ) • x.mat + x.mat
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul])
  zsmul_neg' k x := FrobMat.ext (by
    change (Int.negSucc k) • x.mat = -((k.succ : ℤ) • x.mat)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel x := FrobMat.ext (neg_add_cancel x.mat)
  add_comm x y := FrobMat.ext (add_comm x.mat y.mat)

private noncomputable local instance instModuleRealFrobMat {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    Module ℝ (FrobMat 𝕜 n) where
  smul c x := ⟨c • x.mat⟩
  one_smul x := FrobMat.ext (one_smul ℝ x.mat)
  mul_smul a b x := FrobMat.ext (mul_smul a b x.mat)
  smul_zero a := FrobMat.ext (smul_zero a)
  smul_add a x y := FrobMat.ext (smul_add a x.mat y.mat)
  add_smul a b x := FrobMat.ext (add_smul a b x.mat)
  zero_smul x := FrobMat.ext (zero_smul ℝ x.mat)

private noncomputable def frobMatEquiv (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    FrobMat 𝕜 n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜 where
  toFun := FrobMat.mat; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun M := ⟨M⟩; left_inv _ := rfl; right_inv _ := rfl

private def hermToFrobMat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    hermitianSubmodule 𝕜 n →ₗ[ℝ] FrobMat 𝕜 n where
  toFun M := ⟨M.1⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma hermToFrobMat_injective (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Function.Injective (hermToFrobMat 𝕜 n) :=
  fun _ _ h ↦ Subtype.ext (congrArg FrobMat.mat h)

private lemma re_trace_conjTranspose_mul_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    RCLike.re (Aᴴ * B).trace = ∑ r : Fin n, ∑ s : Fin n, RCLike.re (star (A s r) * B s r) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]

private lemma re_trace_conjTranspose_mul_self_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    RCLike.re (Aᴴ * A).trace = ∑ r : Fin n, ∑ s : Fin n, ‖A s r‖ ^ 2 := by
  rw [re_trace_conjTranspose_mul_eq]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private noncomputable local instance instInnerProductSpaceCoreFrobMat {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} : InnerProductSpace.Core ℝ (FrobMat 𝕜 n) where
  inner x y := RCLike.re (x.matᴴ * y.mat).trace
  conj_inner_symm x y := by
    simp only [conj_trivial, re_trace_conjTranspose_mul_eq]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← RCLike.conj_re (star (x.mat s r) * y.mat s r), ← RCLike.star_def, star_mul, star_star,
      mul_comm]
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]; rw [re_trace_conjTranspose_mul_self_eq]; positivity
  definite x h := by
    rw [re_trace_conjTranspose_mul_self_eq,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at h
    apply FrobMat.ext; ext s r
    have hr := h r (Finset.mem_univ r)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hr
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hr s (Finset.mem_univ s)))
  add_left x y z := by
    change RCLike.re ((x.mat + y.mat)ᴴ * z.mat).trace = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, map_add]
  smul_left x y c := by
    change RCLike.re ((c • x.mat)ᴴ * y.mat).trace = _
    have hsm : (c • x.mat)ᴴ = c • x.matᴴ := by
      ext r s; simp [Matrix.conjTranspose_apply, RCLike.real_smul_eq_coe_mul, RCLike.star_def]
    rw [hsm, Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul]; rfl

private noncomputable local instance instNormedAddCommGroupFrobMat {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} : NormedAddCommGroup (FrobMat 𝕜 n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

private noncomputable local instance instInnerProductSpaceFrobMat {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    InnerProductSpace ℝ (FrobMat 𝕜 n) :=
  InnerProductSpace.ofCore _

private lemma frobMat_inner_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (x y : FrobMat 𝕜 n) :
    ⟪x, y⟫_ℝ = RCLike.re (x.matᴴ * y.mat).trace := rfl

private lemma re_trace_conjTranspose_mul_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v w : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re ((rankOneMatrix v)ᴴ * rankOneMatrix w).trace = ‖⟪v, w⟫_𝕜‖ ^ 2 := by
  have hct : (rankOneMatrix v)ᴴ = rankOneMatrix v := by
    simp only [rankOneMatrix_def, Matrix.conjTranspose_vecMulVec]; congr 1; ext r; simp
  rw [hct, rankOneMatrix_def, rankOneMatrix_def, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec]
  have hdot1 : (fun r ↦ star (v r)) ⬝ᵥ (fun r ↦ w r) = ⟪v, w⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdot2 : (fun r ↦ v r) ⬝ᵥ (fun r ↦ star (w r)) = conj ⟪v, w⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [dotProduct_smul, smul_eq_mul, hdot1, hdot2, RCLike.mul_conj, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

private lemma re_trace_one_mul_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re ((1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ * rankOneMatrix v).trace = ‖v‖ ^ 2 := by
  rw [Matrix.conjTranspose_one, Matrix.one_mul, rankOneMatrix_def, Matrix.trace_vecMulVec]
  have hdot : (fun r ↦ v r) ⬝ᵥ (fun r ↦ star (v r)) = ⟪v, v⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
  rw [hdot, inner_self_eq_norm_sq]

private lemma norm_frobMat_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : EuclideanSpace 𝕜 (Fin n)) :
    ‖(⟨rankOneMatrix v⟩ : FrobMat 𝕜 n)‖ = ‖v‖ ^ 2 := by
  have hsq : ‖(⟨rankOneMatrix v⟩ : FrobMat 𝕜 n)‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobMat_inner_eq, re_trace_conjTranspose_mul_rankOne,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v),
      pow_right_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp hsq

private lemma continuous_frobMat_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    Continuous (fun v : EuclideanSpace 𝕜 (Fin n) ↦ (⟨rankOneMatrix v⟩ : FrobMat 𝕜 n)) := by
  let ψ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] FrobMat 𝕜 n := (frobMatEquiv 𝕜 n).symm.toLinearMap
  have hr : Continuous (fun v : EuclideanSpace 𝕜 (Fin n) ↦ rankOneMatrix v) := by
    refine continuous_matrix fun r s ↦ ?_
    simp only [rankOneMatrix_apply]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) r).mul
      (continuous_star.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) s))
  exact ψ.continuous_of_finiteDimensional.comp hr

private lemma continuous_frobMat_gramIntegrand {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] {u : Ω → EuclideanSpace 𝕜 (Fin n)} (hu_cont : Continuous u)
    (M : FrobMat 𝕜 n) :
    let v : Ω → EuclideanSpace 𝕜 (Fin n) := fun ω ↦ (‖u ω‖⁻¹ : ℝ) • u ω
    Continuous (fun ω ↦
      (‖u ω‖ * ⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M⟫_ℝ) •
        (⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n)) := by
  intro v
  rw [continuous_iff_continuousAt]
  intro ω₀
  by_cases h0 : u ω₀ = 0
  · rw [ContinuousAt, h0, norm_zero, zero_mul, zero_smul, Metric.tendsto_nhds]
    intro ε hε
    have hlim : Filter.Tendsto (fun ω ↦ ‖u ω‖) (𝓝 ω₀) (𝓝 0) := by
      simpa [h0] using (hu_cont.norm.continuousAt (x := ω₀)).tendsto
    filter_upwards [Metric.tendsto_nhds.mp hlim (ε / (‖M‖ + 1)) (by positivity)] with ω hω
    rw [dist_zero_right] at hω ⊢
    have hv_le : ‖(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n)‖ ≤ 1 := by
      rw [norm_frobMat_rankOne]; by_cases hω0 : u ω = 0 <;> simp [v, hω0, norm_inv_norm_smul]
    have hinner_le : |⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M⟫_ℝ| ≤ ‖M‖ :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hv_le (norm_nonneg _)).trans_eq (one_mul _)))
    calc ‖(‖u ω‖ * ⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M⟫_ℝ) •
            (⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n)‖
        = ‖u ω‖ * |⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M⟫_ℝ| *
            ‖(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n)‖ := by
          rw [norm_smul, norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      _ ≤ ‖u ω‖ * ‖M‖ * 1 := by gcongr
      _ ≤ ‖u ω‖ * (‖M‖ + 1) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (‖M‖ + 1)) * (‖M‖ + 1) := by
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hω
          exact mul_lt_mul_of_pos_right hω (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · have hv_cont : ContinuousAt v ω₀ :=
      ((hu_cont.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h0)).smul hu_cont.continuousAt)
    have hY_cont : ContinuousAt (fun ω ↦ (⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n)) ω₀ :=
      continuous_frobMat_rankOne.continuousAt.comp hv_cont
    exact (hu_cont.norm.continuousAt.mul (hY_cont.inner continuousAt_const)).smul hY_cont

private lemma continuous_frobMat_scalarIntegrand {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] {u : Ω → EuclideanSpace 𝕜 (Fin n)} (hu_cont : Continuous u)
    (M₁ M₂ : FrobMat 𝕜 n) :
    let v : Ω → EuclideanSpace 𝕜 (Fin n) := fun ω ↦ (‖u ω‖⁻¹ : ℝ) • u ω
    Continuous (fun ω ↦
      ‖u ω‖ * ⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M₁⟫_ℝ *
        ⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M₂⟫_ℝ) := by
  intro v
  simpa [inner_smul_left, mul_assoc] using
    ((continuous_frobMat_gramIntegrand hu_cont M₁).inner (𝕜 := ℝ) (continuous_const (y := M₂)))

/-- Finite-dimensional Frobenius spectral-theorem trace inequality on a subspace
`W_sub ≤ hermitianSubmodule 𝕜 n` generated by `I_n` and `{rankOneHermitian (v ω) | ω ∈ S}` for a
measurable conull subset `S ⊆ Ω`. -/
theorem sq_integral_le_finrank_mul_prod_integral_sq
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (u : Ω → EuclideanSpace 𝕜 (Fin n)) (hu_cont : Continuous u)
    (S : Set Ω) (hS_meas : MeasurableSet S) (hS_ae : (μ : Measure Ω) Sᶜ = 0) (a b : ℝ) :
    let v : Ω → EuclideanSpace 𝕜 (Fin n) := fun ω ↦ (‖u ω‖⁻¹ : ℝ) • u ω
    let W_sub : Submodule ℝ (hermitianSubmodule 𝕜 n) :=
      Submodule.span ℝ
        (insert (oneHermitian 𝕜 n) (Set.range fun ω : S ↦ rankOneHermitian (v ω.1)))
    ((a - b) * ∫ ω, ‖u ω‖ ∂(μ : Measure Ω)) ^ 2 ≤
      (Module.finrank ℝ W_sub : ℝ) *
        ∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * (a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b) ^ 2
          ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) := by
  classical
  intro v W_sub
  let μm : Measure Ω := (μ : Measure Ω)
  have hS_mem_ae : ∀ᵐ ω ∂μm, ω ∈ S := mem_ae_iff.mpr hS_ae
  let W_frob : Submodule ℝ (FrobMat 𝕜 n) := W_sub.map (hermToFrobMat 𝕜 n)
  have hr_eq : Module.finrank ℝ W_frob = Module.finrank ℝ W_sub :=
    (W_sub.equivMapOfInjective (hermToFrobMat 𝕜 n) (hermToFrobMat_injective 𝕜 n)).finrank_eq.symm
  let r : ℕ := Module.finrank ℝ W_frob
  have hfin_frob : FiniteDimensional ℝ (FrobMat 𝕜 n) :=
    (frobMatEquiv 𝕜 n).symm.finiteDimensional
  have hone_mem : (⟨(1 : Matrix (Fin n) (Fin n) 𝕜)⟩ : FrobMat 𝕜 n) ∈ W_frob :=
    ⟨oneHermitian 𝕜 n, Submodule.subset_span (Set.mem_insert _ _), by simp [hermToFrobMat]⟩
  let I_frob : W_frob := ⟨⟨1⟩, hone_mem⟩
  have hY_mem (ω : Ω) :
      (if ω ∈ S then (⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n) else 0) ∈ W_frob := by
    by_cases hω : ω ∈ S
    · simp only [hω, ↓reduceIte]
      refine ⟨rankOneHermitian (v ω), Submodule.subset_span ?_, by simp [hermToFrobMat]⟩
      exact Set.mem_insert_of_mem _ ⟨⟨ω, hω⟩, rfl⟩
    · simp [hω]
  let Y : Ω → W_frob := fun ω ↦
    ⟨if ω ∈ S then (⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n) else 0, hY_mem ω⟩
  have hY_val_mem {ω : Ω} (hω : ω ∈ S) : (Y ω : FrobMat 𝕜 n) = ⟨rankOneMatrix (v ω)⟩ := by
    simp [Y, hω]
  let T : W_frob →ₗ[ℝ] W_frob :=
    { toFun := fun M ↦ a • M - (b * ⟪I_frob, M⟫_ℝ) • I_frob
      map_add' := fun M₁ M₂ ↦ by simp only [smul_add, inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply, smul_sub, smul_smul, inner_smul_right]; ring_nf }
  have hT_symm : T.IsSymmetric := fun M₁ M₂ ↦ by
    change ⟪a • M₁ - (b * ⟪I_frob, M₁⟫_ℝ) • I_frob, M₂⟫_ℝ =
      ⟪M₁, a • M₂ - (b * ⟪I_frob, M₂⟫_ℝ) • I_frob⟫_ℝ
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm M₁ I_frob, real_inner_comm M₂ I_frob]; ring
  have hcomm_W (x y : W_frob) : ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm y x
  have hT_adj (x y : W_frob) : ⟪x, T y⟫_ℝ = ⟪T x, y⟫_ℝ := (hT_symm x y).symm
  let g_cont : FrobMat 𝕜 n → Ω → FrobMat 𝕜 n := fun M ω ↦
    (‖u ω‖ * ⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M⟫_ℝ) •
      (⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n)
  have hg_W_int (M : W_frob) : Integrable (fun ω ↦ (‖u ω‖ * ⟪Y ω, M⟫_ℝ) • Y ω) μm := by
    have heq : (fun ω ↦ (‖u ω‖ * ⟪Y ω, M⟫_ℝ) • Y ω) =
        fun ω ↦ W_frob.orthogonalProjectionOnto (S.indicator (g_cont M.1) ω) := by
      ext ω; by_cases hω : ω ∈ S
      · have hsub : S.indicator (g_cont M.1) ω =
            (((‖u ω‖ * ⟪Y ω, M⟫_ℝ) • Y ω : W_frob) : FrobMat 𝕜 n) := by simp [g_cont, Y, hω]
        rw [hsub, W_frob.orthogonalProjectionOnto_mem_subspace_eq_self]
      · simp [Y, hω]
    rw [heq]
    exact W_frob.orthogonalProjectionOnto.integrable_comp
      ((integrable_of_continuous_compact (continuous_frobMat_gramIntegrand hu_cont M.1)).indicator
        hS_meas)
  let G : W_frob →ₗ[ℝ] W_frob :=
    { toFun := fun M ↦ ∫ ω, (‖u ω‖ * ⟪Y ω, M⟫_ℝ) • Y ω ∂μm
      map_add' := fun M₁ M₂ ↦ by
        have hpt (ω : Ω) : (‖u ω‖ * ⟪Y ω, M₁ + M₂⟫_ℝ) • Y ω =
            (‖u ω‖ * ⟪Y ω, M₁⟫_ℝ) • Y ω + (‖u ω‖ * ⟪Y ω, M₂⟫_ℝ) • Y ω := by
          rw [inner_add_right, mul_add, add_smul]
        simp_rw [hpt]; exact integral_add (hg_W_int M₁) (hg_W_int M₂)
      map_smul' := fun c M ↦ by
        have hpt (ω : Ω) : (‖u ω‖ * ⟪Y ω, c • M⟫_ℝ) • Y ω =
            c • ((‖u ω‖ * ⟪Y ω, M⟫_ℝ) • Y ω) := by
          rw [inner_smul_right, mul_left_comm, smul_smul]
        simp_rw [hpt]; exact integral_smul c (fun ω ↦ (‖u ω‖ * ⟪Y ω, M⟫_ℝ) • Y ω) }
  have hscalar_int (M₁ M₂ : W_frob) :
      Integrable (fun ω ↦ ‖u ω‖ * ⟪Y ω, M₁⟫_ℝ * ⟪Y ω, M₂⟫_ℝ) μm := by
    have heq : (fun ω ↦ ‖u ω‖ * ⟪Y ω, M₁⟫_ℝ * ⟪Y ω, M₂⟫_ℝ) =
        S.indicator (fun ω ↦ ‖u ω‖ * ⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M₁.1⟫_ℝ *
          ⟪(⟨rankOneMatrix (v ω)⟩ : FrobMat 𝕜 n), M₂.1⟫_ℝ) := by
      ext ω; by_cases hω : ω ∈ S <;> simp [Y, hω]
    rw [heq]
    exact (integrable_of_continuous_compact
      (continuous_frobMat_scalarIntegrand hu_cont M₁.1 M₂.1)).indicator hS_meas
  have hinner_G (M₁ M₂ : W_frob) :
      ⟪G M₁, M₂⟫_ℝ = ∫ ω, ‖u ω‖ * ⟪Y ω, M₁⟫_ℝ * ⟪Y ω, M₂⟫_ℝ ∂μm := by
    rw [real_inner_comm]
    let φ₂ : W_frob →L[ℝ] ℝ := innerSL ℝ M₂
    have hcomm := φ₂.integral_comp_comm (hg_W_int M₁)
    change φ₂ (∫ ω, (‖u ω‖ * ⟪Y ω, M₁⟫_ℝ) • Y ω ∂μm) = _
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ⟪M₂, (‖u ω‖ * ⟪Y ω, M₁⟫_ℝ) • Y ω⟫_ℝ = _
    rw [inner_smul_right, hcomm_W M₂ (Y ω)]
  have hG_symm : G.IsSymmetric := fun M₁ M₂ ↦ by
    rw [hinner_G M₁ M₂, real_inner_comm, hinner_G M₂ M₁]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  let e : OrthonormalBasis (Fin r) ℝ W_frob :=
    hG_symm.eigenvectorBasis (rfl : Module.finrank ℝ W_frob = r)
  let μ_ev : Fin r → ℝ := hG_symm.eigenvalues (rfl : Module.finrank ℝ W_frob = r)
  have he_ev (k : Fin r) : G (e k) = μ_ev k • e k :=
    hG_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ W_frob = r) k
  have hμ_nonneg (k : Fin r) : 0 ≤ μ_ev k := by
    have hμ_eq : μ_ev k = ⟪G (e k), e k⟫_ℝ := by
      rw [he_ev k, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, e.orthonormal.1 k,
        one_pow, mul_one]
    rw [hμ_eq, hinner_G]
    exact integral_nonneg fun ω ↦ by
      rw [mul_assoc]; exact mul_nonneg (norm_nonneg _) (mul_self_nonneg _)
  have hY_mul_Y {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ S) (h₂ : ω₂ ∈ S) :
      ⟪Y ω₁, Y ω₂⟫_ℝ = ‖⟪v ω₂, v ω₁⟫_𝕜‖ ^ 2 := by
    change ⟪(Y ω₁ : FrobMat 𝕜 n), (Y ω₂ : FrobMat 𝕜 n)⟫_ℝ = _
    rw [hY_val_mem h₁, hY_val_mem h₂, frobMat_inner_eq, re_trace_conjTranspose_mul_rankOne,
      norm_inner_symm]
  have hIY_mem {ω : Ω} (hω : ω ∈ S) (hu0 : u ω ≠ 0) : ⟪I_frob, Y ω⟫_ℝ = 1 := by
    change ⟪(I_frob : FrobMat 𝕜 n), (Y ω : FrobMat 𝕜 n)⟫_ℝ = 1
    rw [hY_val_mem hω, frobMat_inner_eq]
    dsimp [I_frob]; rw [re_trace_one_mul_rankOne, norm_inv_norm_smul hu0, one_pow]
  have hYT_mem {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ S) (h₂ : ω₂ ∈ S) (hu₁ : u ω₁ ≠ 0) (hu₂ : u ω₂ ≠ 0) :
      ⟪Y ω₁, T (Y ω₂)⟫_ℝ = a * ‖⟪v ω₂, v ω₁⟫_𝕜‖ ^ 2 - b := by
    change ⟪Y ω₁, a • Y ω₂ - (b * ⟪I_frob, Y ω₂⟫_ℝ) • I_frob⟫_ℝ = _
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hY_mul_Y h₁ h₂, hIY_mem h₂ hu₂,
      hcomm_W (Y ω₁) I_frob, hIY_mem h₁ hu₁]; ring
  let F : Fin r → Fin r → Ω → ℝ := fun k l ω ↦ ‖u ω‖ * ⟪Y ω, e k⟫_ℝ * ⟪Y ω, T (e l)⟫_ℝ
  have hF_int (k l : Fin r) : Integrable (F k l) μm := hscalar_int (e k) (T (e l))
  have hG_inner_F (k l : Fin r) : μ_ev k * ⟪e k, T (e l)⟫_ℝ = ∫ ω, F k l ω ∂μm := by
    rw [show μ_ev k * ⟪e k, T (e l)⟫_ℝ = ⟪G (e k), T (e l)⟫_ℝ by
      rw [he_ev k, inner_smul_left, conj_trivial], hinner_G (e k) (T (e l))]
  have htrace_eq : (∑ k : Fin r, μ_ev k * ⟪e k, T (e k)⟫_ℝ) = (a - b) * ∫ ω, ‖u ω‖ ∂μm := by
    simp_rw [hG_inner_F]; rw [← integral_finsetSum Finset.univ fun k _ ↦ hF_int k k]
    have hsum_int : ∫ ω, (∑ k : Fin r, F k k ω) ∂μm = ∫ ω, (a - b) * ‖u ω‖ ∂μm := by
      refine integral_congr_ae ?_
      filter_upwards [hS_mem_ae] with ω hω
      have hdot : (∑ k : Fin r, F k k ω) = ‖u ω‖ * ⟪T (Y ω), Y ω⟫_ℝ := by
        calc ∑ k : Fin r, F k k ω
            = ‖u ω‖ * ∑ k : Fin r, ⟪T (Y ω), e k⟫_ℝ * ⟪e k, Y ω⟫_ℝ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by
                change ‖u ω‖ * ⟪Y ω, e k⟫_ℝ * ⟪Y ω, T (e k)⟫_ℝ = _
                rw [hcomm_W (Y ω) (e k), hT_adj (Y ω) (e k), hcomm_W (T (Y ω)) (e k)]; ring
          _ = ‖u ω‖ * ⟪T (Y ω), Y ω⟫_ℝ := by rw [e.sum_inner_mul_inner]
      rw [hdot]
      by_cases hu0 : u ω = 0; · simp [hu0]
      · have h1 : ⟪T (Y ω), Y ω⟫_ℝ = a - b := by
          rw [← hT_adj, hYT_mem hω hω hu0 hu0, norm_inner_symm,
            inner_self_eq_norm_sq_to_K, norm_inv_norm_smul hu0]; simp
        rw [h1, mul_comm]
    rw [hsum_int, integral_const_mul]
  have hcs : ((a - b) * ∫ ω, ‖u ω‖ ∂μm) ^ 2 ≤
      (r : ℝ) * ∑ k : Fin r, ∑ l : Fin r, μ_ev k * μ_ev l * ⟪e k, T (e l)⟫_ℝ ^ 2 := by
    rw [← htrace_eq]
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
      (f := fun k ↦ μ_ev k * ⟪e k, T (e k)⟫_ℝ)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    refine h1.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg r))
    rw [show (μ_ev k * ⟪e k, T (e k)⟫_ℝ) ^ 2 = μ_ev k * μ_ev k * ⟪e k, T (e k)⟫_ℝ ^ 2 by ring]
    exact Finset.single_le_sum (f := fun l ↦ μ_ev k * μ_ev l * ⟪e k, T (e l)⟫_ℝ ^ 2)
      (fun l _ ↦ mul_nonneg (mul_nonneg (hμ_nonneg k) (hμ_nonneg l)) (sq_nonneg _))
      (Finset.mem_univ k)
  have hprod_term (k l : Fin r) :
      μ_ev k * μ_ev l * ⟪e k, T (e l)⟫_ℝ ^ 2 =
        ∫ p : Ω × Ω, F k l p.1 * F l k p.2 ∂(μm.prod μm) := by
    have hsym : ⟪e k, T (e l)⟫_ℝ = ⟪e l, T (e k)⟫_ℝ := by rw [hT_adj, hcomm_W]
    calc μ_ev k * μ_ev l * ⟪e k, T (e l)⟫_ℝ ^ 2
        = (μ_ev k * ⟪e k, T (e l)⟫_ℝ) * (μ_ev l * ⟪e l, T (e k)⟫_ℝ) := by rw [hsym]; ring
      _ = (∫ ω, F k l ω ∂μm) * (∫ ω, F l k ω ∂μm) := by rw [hG_inner_F k l, hG_inner_F l k]
      _ = ∫ p : Ω × Ω, F k l p.1 * F l k p.2 ∂(μm.prod μm) :=
          (integral_prod_mul (F k l) (F l k)).symm
  have hF_prod_int (k l : Fin r) :
      Integrable (fun p : Ω × Ω ↦ F k l p.1 * F l k p.2) (μm.prod μm) :=
    (hF_int k l).smul_prod (hF_int l k)
  have hdouble :
      (∑ k : Fin r, ∑ l : Fin r, μ_ev k * μ_ev l * ⟪e k, T (e l)⟫_ℝ ^ 2) =
        ∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * (a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b) ^ 2
          ∂(μm.prod μm) := by
    simp_rw [hprod_term]
    have hinner_sum (k : Fin r) :
        (∑ l : Fin r, ∫ p : Ω × Ω, F k l p.1 * F l k p.2 ∂(μm.prod μm)) =
          ∫ p : Ω × Ω, ∑ l : Fin r, F k l p.1 * F l k p.2 ∂(μm.prod μm) :=
      (integral_finsetSum Finset.univ fun l _ ↦ hF_prod_int k l).symm
    simp_rw [hinner_sum]
    rw [← integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hF_prod_int k l]
    have hS_prod_ae : ∀ᵐ p : Ω × Ω ∂(μm.prod μm), p ∈ S ×ˢ S := by
      rw [ae_iff]
      have hsub : {p : Ω × Ω | ¬ p ∈ S ×ˢ S} ⊆ (Sᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Sᶜ) := by
        rintro ⟨ω₁, ω₂⟩ hp; by_cases h1 : ω₁ ∈ S
        · exact Or.inr ⟨Set.mem_univ _, fun h2 ↦ hp ⟨h1, h2⟩⟩
        · exact Or.inl ⟨h1, Set.mem_univ _⟩
      exact measure_mono_null hsub (measure_union_null
        (by rw [Measure.prod_prod, hS_ae, zero_mul]) (by rw [Measure.prod_prod, hS_ae, mul_zero]))
    refine integral_congr_ae ?_
    filter_upwards [hS_prod_ae] with p ⟨hp1, hp2⟩
    have hinner_ker : (∑ k : Fin r, ∑ l : Fin r, F k l p.1 * F l k p.2) =
        ‖u p.1‖ * ‖u p.2‖ * ⟪Y p.1, T (Y p.2)⟫_ℝ * ⟪Y p.2, T (Y p.1)⟫_ℝ := by
      have hfactor (k l : Fin r) : F k l p.1 * F l k p.2 = (‖u p.1‖ * ‖u p.2‖) *
          ((⟪Y p.1, e k⟫_ℝ * ⟪e k, T (Y p.2)⟫_ℝ) * (⟪Y p.2, e l⟫_ℝ * ⟪e l, T (Y p.1)⟫_ℝ)) := by
        change ‖u p.1‖ * ⟪Y p.1, e k⟫_ℝ * ⟪Y p.1, T (e l)⟫_ℝ *
          (‖u p.2‖ * ⟪Y p.2, e l⟫_ℝ * ⟪Y p.2, T (e k)⟫_ℝ) = _
        rw [hT_adj (Y p.1) (e l), hcomm_W (T (Y p.1)) (e l),
          hT_adj (Y p.2) (e k), hcomm_W (T (Y p.2)) (e k)]; ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, e.sum_inner_mul_inner]; ring
    rw [hinner_ker]
    by_cases hu1 : u p.1 = 0; · simp [hu1]
    · by_cases hu2 : u p.2 = 0; · simp [hu2]
      · have hker1 := hYT_mem hp1 hp2 hu1 hu2
        have hker2 : ⟪Y p.2, T (Y p.1)⟫_ℝ = a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b := by
          rw [hT_adj, hcomm_W, hker1]
        rw [hker1, hker2]; ring
  have hm_eq : ((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) = μm.prod μm := rfl
  rw [hm_eq, ← hr_eq]
  exact hcs.trans_eq (by rw [hdouble])

end FrobeniusSpectral

/-! ### 3. Integral Bukh–Cox Sandwich, Coherence Upper Bound, and Equality Rigidity -/

section MainTheorems

private lemma continuous_bukhCox_defect_kernel {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Ω : Type*} [TopologicalSpace Ω] {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu_cont : Continuous u) (φ : ℝ) (hφ : 0 < φ) :
    let v : Ω → EuclideanSpace 𝕜 (Fin n) := fun ω ↦ (‖u ω‖⁻¹ : ℝ) • u ω
    Continuous (fun p : Ω × Ω ↦
      ‖u p.1‖ * ‖u p.2‖ *
        ((‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2)) := by
  intro v
  rw [continuous_iff_continuousAt]
  intro p₀
  let B : ℝ := (1 + φ) ^ 2 + ((1 + φ ^ 2) / (1 + φ)) ^ 2 + 1
  have h1φ : 0 < 1 + φ := by linarith
  have hc_bound (p : Ω × Ω) :
      |(‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2| ≤ B := by
    have hc1 : ‖⟪v p.2, v p.1⟫_𝕜‖ ≤ 1 := norm_inner_inv_smul_le_one (u p.2) (u p.1)
    have hsq1 : (‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 ≤ (1 + φ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hφ.le]; linarith)) 2
    have hnum : |‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2| ≤ 1 + φ ^ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg ⟪v p.2, v p.1⟫_𝕜])
    have hsq2 : ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 ≤
        ((1 + φ ^ 2) / (1 + φ)) ^ 2 := by
      rw [← sq_abs ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ))]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_div, abs_of_pos h1φ]; exact div_le_div_of_nonneg_right hnum h1φ.le
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; dsimp [B]; linarith
  by_cases h0 : u p₀.1 = 0 ∨ u p₀.2 = 0
  · have hp₀_val : ‖u p₀.1‖ * ‖u p₀.2‖ = 0 := by rcases h0 with h | h <;> simp [h]
    rw [ContinuousAt, hp₀_val, zero_mul, Metric.tendsto_nhds]
    intro ε hε
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hlim : Filter.Tendsto (fun p : Ω × Ω ↦ ‖u p.1‖ * ‖u p.2‖) (𝓝 p₀) (𝓝 0) := by
      have hc : Continuous (fun p : Ω × Ω ↦ ‖u p.1‖ * ‖u p.2‖) :=
        (hu_cont.norm.comp continuous_fst).mul (hu_cont.norm.comp continuous_snd)
      simpa [hp₀_val] using (hc.continuousAt (x := p₀)).tendsto
    filter_upwards [Metric.tendsto_nhds.mp hlim (ε / B) (div_pos hε hB_pos)] with p hp
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hp
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (‖u p.1‖ * ‖u p.2‖) *
          |(‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2|
        ≤ (‖u p.1‖ * ‖u p.2‖) * B :=
          mul_le_mul_of_nonneg_left (hc_bound p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ < (ε / B) * B := mul_lt_mul_of_pos_right hp hB_pos
      _ = ε := div_mul_cancel₀ ε hB_pos.ne'
  · push Not at h0
    have hv1 : ContinuousAt (fun p : Ω × Ω ↦ v p.1) p₀ :=
      ((hu_cont.norm.comp continuous_fst).continuousAt.inv₀
        (norm_ne_zero_iff.mpr h0.1)).smul (hu_cont.comp continuous_fst).continuousAt
    have hv2 : ContinuousAt (fun p : Ω × Ω ↦ v p.2) p₀ :=
      ((hu_cont.norm.comp continuous_snd).continuousAt.inv₀
        (norm_ne_zero_iff.mpr h0.2)).smul (hu_cont.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun p : Ω × Ω ↦ ‖⟪v p.2, v p.1⟫_𝕜‖) p₀ := (hv2.inner hv1).norm
    have hnorm : ContinuousAt (fun p : Ω × Ω ↦ ‖u p.1‖ * ‖u p.2‖) p₀ :=
      ((hu_cont.norm.comp continuous_fst).continuousAt).mul
        ((hu_cont.norm.comp continuous_snd).continuousAt)
    exact hnorm.mul (((hc.sub continuousAt_const).pow 2).sub
      ((((hc.pow 2).sub continuousAt_const).div_const (1 + φ)).pow 2))

/-- Integral Bukh–Cox / Frobenius trace sandwich inequality on a measurable conull subset `S ⊆ Ω`
for a continuous integral `1`-tight frame `u` (`2 ≤ n`). -/
theorem integral_bukhCox_sandwich {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u)
    (S : Set Ω) (hS_meas : MeasurableSet S) (hS_ae : (μ : Measure Ω) Sᶜ = 0) :
    let φ := Matrix.welchMaxCoherence 𝕜 n
    let d := Matrix.gerzonBound 𝕜 n
    let v : Ω → EuclideanSpace 𝕜 (Fin n) := fun ω ↦ (‖u ω‖⁻¹ : ℝ) • u ω
    let W_sub : Submodule ℝ (hermitianSubmodule 𝕜 n) :=
      Submodule.span ℝ
        (insert (oneHermitian 𝕜 n) (Set.range fun ω : S ↦ rankOneHermitian (v ω.1)))
    let r := Module.finrank ℝ W_sub
    let d_term : Ω × Ω → ℝ := fun p ↦
      ‖u p.1‖ * ‖u p.2‖ *
        ((‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2)
    (1 ≤ r ∧ r ≤ d) ∧
      (∀ p, 0 ≤ d_term p) ∧
      Integrable d_term ((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) ∧
      2 * φ * (∫ p : Ω × Ω, ‖⟪u p.2, u p.1⟫_𝕜‖
          ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))) +
          (∫ p : Ω × Ω, d_term p
            ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))) +
          ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) *
            (∫ ω, ‖u ω‖ ∂(μ : Measure Ω)) ^ 2 ≤
        1 + (φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)) * (∫ ω, ‖u ω‖ ∂(μ : Measure Ω)) ^ 2 := by
  intro φ d v W_sub r d_term
  let μm : Measure Ω := (μ : Measure Ω)
  let μ₂ : Measure (Ω × Ω) := ((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hsm_1 : StronglyMeasurable (fun p : Ω × Ω ↦ u p.1) :=
    hu_cont.stronglyMeasurable.comp_measurable measurable_fst
  have hsm_2 : StronglyMeasurable (fun p : Ω × Ω ↦ u p.2) :=
    hu_cont.stronglyMeasurable.comp_measurable measurable_snd
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu_cont.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (u μ.nonempty.some)).trans (hC _ (Set.mem_univ _))
  have hC_sq (p : Ω × Ω) : ‖u p.1‖ * ‖u p.2‖ ≤ C ^ 2 := by
    rw [sq]; gcongr <;> exact hC _ (Set.mem_univ _)
  let c : Ω × Ω → ℝ := fun p ↦ ‖⟪v p.2, v p.1⟫_𝕜‖
  have hc0 (p : Ω × Ω) : 0 ≤ c p := norm_nonneg _
  have hc1 (p : Ω × Ω) : c p ≤ 1 := norm_inner_inv_smul_le_one (u p.2) (u p.1)
  have hr_le : r ≤ d := (Submodule.finrank_le W_sub).trans_eq (finrank_hermitianSubmodule 𝕜 n)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : Module.finrank ℝ W_sub = 0 := by change r = 0; omega
    have _ : Subsingleton W_sub := (Module.finrank_zero_iff (R := ℝ) (M := W_sub)).mp hr0'
    have heq0 : (⟨oneHermitian 𝕜 n, Submodule.subset_span (Set.mem_insert _ _)⟩ : W_sub) = 0 :=
      Subsingleton.elim _ _
    have h10 := congrFun (congrFun (congrArg (fun X : W_sub ↦ X.1.1) heq0) ⟨0, by omega⟩)
      ⟨0, by omega⟩
    simp at h10
  have hd_nonneg (p : Ω × Ω) : 0 ≤ d_term p :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (bukhCox_defect_nonneg (hc0 p) (hc1 p) hφ_pos)
  have hnorm1 : StronglyMeasurable (fun p : Ω × Ω ↦ ‖u p.1‖) :=
    continuous_norm.comp_stronglyMeasurable hsm_1
  have hnorm2 : StronglyMeasurable (fun p : Ω × Ω ↦ ‖u p.2‖) :=
    continuous_norm.comp_stronglyMeasurable hsm_2
  have hcs_sm : StronglyMeasurable c :=
    continuous_norm.comp_stronglyMeasurable (continuous_inner.comp_stronglyMeasurable
      (((hnorm2.measurable.inv.stronglyMeasurable).smul hsm_2).prodMk
        ((hnorm1.measurable.inv.stronglyMeasurable).smul hsm_1)))
  have hd_sm : StronglyMeasurable d_term :=
    (hnorm1.mul hnorm2).mul
      (((hcs_sm.sub stronglyMeasurable_const).pow 2).sub
        ((((hcs_sm.pow 2).sub stronglyMeasurable_const).mul_const ((1 + φ)⁻¹)).pow 2))
  have hm_eq : μ₂ = μm.prod μm := rfl
  have hd_int : Integrable d_term μ₂ := by
    rw [hm_eq]
    refine integrable_prod_of_bound hd_sm
      (B := C ^ 2 * ((1 + φ) ^ 2 + ((1 + φ ^ 2) / (1 + φ)) ^ 2)) fun p ↦ ⟨hd_nonneg p, ?_⟩
    have h1 : (c p - φ) ^ 2 ≤ (1 + φ) ^ 2 := by
      rw [← sq_abs (c p - φ)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      rw [abs_of_nonneg (hc0 p), abs_of_nonneg hφ_pos.le]; linarith [hc1 p]
    have hdiff : (c p - φ) ^ 2 - ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 ≤
        (1 + φ) ^ 2 + ((1 + φ ^ 2) / (1 + φ)) ^ 2 := by
      have h2 : 0 ≤ ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 := sq_nonneg _
      linarith [sq_nonneg ((1 + φ ^ 2) / (1 + φ))]
    exact (mul_le_mul_of_nonneg_left hdiff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (hC_sq p) (by positivity))
  have hK_int : Integrable (fun p : Ω × Ω ↦ ‖u p.1‖ * ‖u p.2‖ * (c p) ^ 2) μ₂ := by
    rw [hm_eq]
    refine integrable_prod_of_bound ((hnorm1.mul hnorm2).mul (hcs_sm.pow 2)) (B := C ^ 2)
      fun p ↦ ⟨by positivity, ?_⟩
    have hcs_sq : c p ^ 2 ≤ 1 := pow_le_one₀ (hc0 p) (hc1 p)
    exact (mul_le_mul_of_nonneg_left hcs_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      ((mul_one _).trans_le (hC_sq p))
  have hC_int : Integrable (fun p : Ω × Ω ↦ ‖⟪u p.2, u p.1⟫_𝕜‖) μ₂ := by
    rw [hm_eq]
    refine integrable_prod_of_bound
      (continuous_norm.comp_stronglyMeasurable
        (continuous_inner.comp_stronglyMeasurable (hsm_2.prodMk hsm_1)))
      (B := C ^ 2) fun p ↦ ⟨norm_nonneg _, ?_⟩
    exact (norm_inner_le_norm (𝕜 := 𝕜) (u p.2) (u p.1)).trans
      ((mul_comm _ _).trans_le (hC_sq p))
  have hW_int : Integrable (fun p : Ω × Ω ↦ ‖u p.1‖ * ‖u p.2‖) μ₂ :=
    hm_eq ▸ integrable_prod_of_bound (hnorm1.mul hnorm2) (B := C ^ 2)
      fun p ↦ ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), hC_sq p⟩
  have hcc (p : Ω × Ω) : ‖⟪u p.2, u p.1⟫_𝕜‖ = ‖u p.1‖ * ‖u p.2‖ * c p := by
    by_cases h1 : u p.1 = 0; · simp [h1]
    · by_cases h2 : u p.2 = 0; · simp [h2]
      · dsimp [c, v]
        rw [norm_inner_real_smul (inv_nonneg.mpr (norm_nonneg _))
          (inv_nonneg.mpr (norm_nonneg _))]
        field_simp [norm_ne_zero_iff.mpr h1, norm_ne_zero_iff.mpr h2]
  have hT_int : Integrable
      (fun p : Ω × Ω ↦ ‖u p.1‖ * ‖u p.2‖ * ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2) μ₂ := by
    have heq : (fun p : Ω × Ω ↦ ‖u p.1‖ * ‖u p.2‖ * ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2) =
        fun p ↦ (‖u p.1‖ * ‖u p.2‖ * c p ^ 2 - 2 * φ * ‖⟪u p.2, u p.1⟫_𝕜‖ +
          φ ^ 2 * (‖u p.1‖ * ‖u p.2‖)) - d_term p := by
      ext p; dsimp [d_term]; rw [hcc p]; ring
    rw [heq]
    exact ((hK_int.sub (hC_int.const_mul (2 * φ))).add (hW_int.const_mul (φ ^ 2))).sub hd_int
  have hQ_eq :
      (∫ p : Ω × Ω, d_term p ∂μ₂) +
        (∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 ∂μ₂) =
        (∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * c p ^ 2 ∂μ₂) -
          2 * φ * (∫ p : Ω × Ω, ‖⟪u p.2, u p.1⟫_𝕜‖ ∂μ₂) +
          φ ^ 2 * (∫ ω, ‖u ω‖ ∂μm) ^ 2 := by
    have hadd : (∫ p : Ω × Ω, d_term p ∂μ₂) +
        (∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 ∂μ₂) =
        ∫ p : Ω × Ω, (‖u p.1‖ * ‖u p.2‖ * c p ^ 2 - 2 * φ * ‖⟪u p.2, u p.1⟫_𝕜‖) +
          φ ^ 2 * (‖u p.1‖ * ‖u p.2‖) ∂μ₂ := by
      rw [← integral_add hd_int hT_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        dsimp [d_term]; rw [hcc p]; ring)
    rw [hadd,
      integral_add (f := fun p ↦ ‖u p.1‖ * ‖u p.2‖ * c p ^ 2 - 2 * φ * ‖⟪u p.2, u p.1⟫_𝕜‖)
        (g := fun p ↦ φ ^ 2 * (‖u p.1‖ * ‖u p.2‖))
        (hK_int.sub (hC_int.const_mul (2 * φ))) (hW_int.const_mul (φ ^ 2)),
      integral_sub hK_int (hC_int.const_mul (2 * φ)), integral_const_mul, integral_const_mul,
      hm_eq, integral_prod_mul (fun ω ↦ ‖u ω‖) (fun ω ↦ ‖u ω‖), ← sq (∫ ω, ‖u ω‖ ∂μm)]
  have hspec := sq_integral_le_finrank_mul_prod_integral_sq μ u hu_cont S hS_meas hS_ae
    (1 / (1 + φ)) (φ ^ 2 / (1 + φ))
  have hab_diff : 1 / (1 + φ) - φ ^ 2 / (1 + φ) = 1 - φ := by
    have h1 : 1 + φ ≠ 0 := by linarith
    field_simp [h1]; ring
  have hterm_T (p : Ω × Ω) :
      (1 / (1 + φ)) * ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2 -
        φ ^ 2 / (1 + φ) = (c p ^ 2 - φ ^ 2) / (1 + φ) := by dsimp [c, v]; ring
  dsimp only at hspec; rw [hab_diff] at hspec; simp_rw [hterm_T] at hspec
  change ((1 - φ) * ∫ ω, ‖u ω‖ ∂μm) ^ 2 ≤
    (r : ℝ) * ∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 ∂μ₂ at hspec
  have hT_ge_r : (1 - φ) ^ 2 * (∫ ω, ‖u ω‖ ∂μm) ^ 2 / (r : ℝ) ≤
      ∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 ∂μ₂ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hr_pos)]
    nlinarith [show ((1 - φ) * ∫ ω, ‖u ω‖ ∂μm) ^ 2 =
      (1 - φ) ^ 2 * (∫ ω, ‖u ω‖ ∂μm) ^ 2 by ring, hspec]
  have hK_le : (∫ p : Ω × Ω, ‖u p.1‖ * ‖u p.2‖ * c p ^ 2 ∂μ₂) ≤ 1 :=
    hu.prod_integral_norm_inner_sq_le hu_cont
  refine ⟨⟨hr_pos, hr_le⟩, hd_nonneg, hd_int, ?_⟩
  have h1 : (1 - φ) ^ 2 * (∫ ω, ‖u ω‖ ∂μm) ^ 2 / (r : ℝ) =
      ((1 - φ) ^ 2 / (r : ℝ)) * (∫ ω, ‖u ω‖ ∂μm) ^ 2 := by ring
  linarith [hQ_eq, hT_ge_r, h1, hK_le]

private lemma two_mul_welch_mul_konigTomczakBound (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    2 * Matrix.welchMaxCoherence 𝕜 n * konigTomczakBound 𝕜 n =
      1 + (Matrix.welchMaxCoherence 𝕜 n ^ 2 -
        (1 - Matrix.welchMaxCoherence 𝕜 n) ^ 2 / (Matrix.gerzonBound 𝕜 n : ℝ)) * (n : ℝ) := by
  have hφ_ne : Matrix.welchMaxCoherence 𝕜 n ≠ 0 := (Matrix.welchMaxCoherence_pos 𝕜 n).ne'
  rw [konigTomczakBound_eq_bukhCox_formula 𝕜 hn]
  field_simp [hφ_ne]

/-- **Measure-theoretic tight-frame coherence upper bound**: for `2 ≤ n`, any continuous
`1`-tight frame `u : Ω → EuclideanSpace 𝕜 (Fin n)` with respect to a Borel probability measure
`μ : ProbabilityMeasure Ω` on a compact space `Ω` satisfies
`∫ p : Ω × Ω, ‖⟪u p.2, u p.1⟫_𝕜‖ ∂(μ × μ) ≤ konigTomczakBound 𝕜 n`. -/
theorem integral_frame_coherence_le_konigTomczakBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {μ : ProbabilityMeasure Ω} {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u) :
    (∫ p : Ω × Ω, ‖⟪u p.2, u p.1⟫_𝕜‖
        ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))) ≤
      konigTomczakBound 𝕜 n := by
  obtain ⟨⟨hr_pos, hr_le⟩, hd_nonneg, _, hsand⟩ :=
    integral_bukhCox_sandwich hn hu hu_cont Set.univ MeasurableSet.univ
      (by rw [Set.compl_univ, measure_empty])
  let φ := Matrix.welchMaxCoherence 𝕜 n
  let d := Matrix.gerzonBound 𝕜 n
  let β := φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hβ_pos : 0 < β := bukhCox_coeff_pos 𝕜 hn
  let W_int : ℝ := ∫ ω, ‖u ω‖ ∂(μ : Measure Ω)
  have hD_nonneg : 0 ≤ ∫ p : Ω × Ω,
      ‖u p.1‖ * ‖u p.2‖ *
        ((‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ - φ) ^ 2 -
          ((‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2 - φ ^ 2) /
            (1 + φ)) ^ 2)
      ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) :=
    integral_nonneg hd_nonneg
  set r : ℕ := Module.finrank ℝ (Submodule.span ℝ (insert (oneHermitian 𝕜 n)
    (Set.range fun ω : (Set.univ : Set Ω) ↦ rankOneHermitian ((‖u ω.1‖⁻¹ : ℝ) • u ω.1))))
  have hr_gap : 0 ≤ ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * W_int ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _)
      (Nat.cast_pos.mpr hr_pos) (Nat.cast_le.mpr hr_le))) (sq_nonneg _)
  have hW_β : β * W_int ^ 2 ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (hu.sq_integral_norm_le hu_cont) hβ_pos.le
  have hKT : 2 * φ * konigTomczakBound 𝕜 n = 1 + β * (n : ℝ) :=
    two_mul_welch_mul_konigTomczakBound 𝕜 hn
  have h2φ : 2 * φ * (∫ p : Ω × Ω, ‖⟪u p.2, u p.1⟫_𝕜‖
      ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))) ≤
      2 * φ * konigTomczakBound 𝕜 n := by
    linarith [hsand, hD_nonneg, hr_gap, hW_β, hKT]
  exact le_of_mul_le_mul_left h2φ (by positivity)

private lemma eq_zero_on_support_of_continuous_nonneg_integral_eq_zero
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f μ) (hf_zero : ∫ ω, f ω ∂μ = 0) :
    ∀ ω ∈ μ.support, f ω = 0 := by
  have hnull : μ {ω | f ω ≠ 0} = 0 :=
    ae_iff.mp ((integral_eq_zero_iff_of_nonneg hf_nonneg hf_int).mp hf_zero)
  intro ω hω
  by_contra hne
  have hpos : 0 < μ {ω | f ω ≠ 0} :=
    (Measure.mem_support_iff_forall ω).mp hω _ ((isOpen_ne.preimage hf_cont).mem_nhds hne)
  exact hpos.ne' hnull

private lemma toEuclideanLin_rankOneMatrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v x : EuclideanSpace 𝕜 (Fin n)) :
    ⟪v, x⟫_𝕜 • v = Matrix.toEuclideanLin (rankOneMatrix v) x := by
  ext r
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    rankOneMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma toEuclideanLin_sum_real_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (M : ι → Matrix (Fin n) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    Matrix.toEuclideanLin (∑ i ∈ s, c i • M i) x =
      ∑ i ∈ s, c i • Matrix.toEuclideanLin (M i) x := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← algebraMap_smul 𝕜 (c i) (M i), map_smul, LinearMap.smul_apply, algebraMap_smul]

private lemma rankOneHermitian_inj_card_le_gerzonBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} {K₀ : Set Ω} {v : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hv_unit : ∀ ω ∈ K₀, ‖v ω‖ = 1)
    (hinner : ∀ ω₁ ∈ K₀, ∀ ω₂ ∈ K₀,
      ‖⟪v ω₂, v ω₁⟫_𝕜‖ = Matrix.welchMaxCoherence 𝕜 n ∨ ‖⟪v ω₂, v ω₁⟫_𝕜‖ = 1)
    (hrank : ∀ ω₁ ∈ K₀, ∀ ω₂ ∈ K₀,
      rankOneHermitian (v ω₁) = rankOneHermitian (v ω₂) ↔ ‖⟪v ω₂, v ω₁⟫_𝕜‖ = 1)
    {F : Finset (hermitianSubmodule 𝕜 n)}
    (hF : ∀ M : F, ∃ ω : K₀, rankOneHermitian (v ω.1) = M.1) :
    F.card ≤ Matrix.gerzonBound 𝕜 n := by
  classical
  choose ω_rep hω_rep using hF
  let Φ : Matrix (Fin n) F 𝕜 := vectorMatrix (fun m : F ↦ v (ω_rep m).1)
  have hequi : Matrix.IsEquiangular Φ 1 (Matrix.welchMaxCoherence 𝕜 n) := by
    rw [Matrix.isEquiangular_iff]
    refine ⟨zero_lt_one, (Matrix.welchMaxCoherence_pos 𝕜 n).le, fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩
    · simp [Φ, hv_unit _ (ω_rep m).2]
    · simp only [Φ, frameCol_vectorMatrix]
      rcases hinner _ (ω_rep m₂).2 _ (ω_rep m₁).2 with hφ' | h1'
      · exact hφ'
      · have hmeq : rankOneHermitian (v (ω_rep m₂).1) = rankOneHermitian (v (ω_rep m₁).1) :=
          (hrank _ (ω_rep m₂).2 _ (ω_rep m₁).2).mpr h1'
        rw [hω_rep m₂, hω_rep m₁] at hmeq
        exact (hm (Subtype.ext hmeq.symm)).elim
  simpa using hequi.card_le_gerzonBound_of_lt (Matrix.welchMaxCoherence_lt_one 𝕜 (by omega))

/-- **Equality rigidity for measure-theoretic `1`-tight frames**: if a continuous `1`-tight frame
`u : Ω → EuclideanSpace 𝕜 (Fin n)` (`n ≥ 2`) with respect to a Borel probability measure `μ` on a
compact second-countable space `Ω` attains `konigTomczakBound 𝕜 n`, then:
(a) `‖u ω‖ = √n` almost everywhere and at every point of `Measure.support (μ : Measure Ω)`;
(b) there exists a maximal equiangular tight frame `w` in `EuclideanSpace 𝕜 (Fin n)` such that
every `ω ∈ Measure.support (μ : Measure Ω)` has normalized vector `(‖u ω‖⁻¹ : ℝ) • u ω` equal
to a unimodular scalar multiple of some `w j`, and each fiber around `w j` has measure
`1 / Matrix.gerzonBound 𝕜 n`. -/
theorem integral_frame_coherence_eq_konigTomczakBound_imp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    {u : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasIntegralTightFrame 𝕜 μ u) (hu_cont : Continuous u)
    (heq : (∫ p : Ω × Ω, ‖⟪u p.2, u p.1⟫_𝕜‖
        ∂((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))) =
      konigTomczakBound 𝕜 n) :
    (∀ᵐ ω ∂(μ : Measure Ω), ‖u ω‖ = √(n : ℝ)) ∧
    (∀ ω ∈ (μ : Measure Ω).support, ‖u ω‖ = √(n : ℝ)) ∧
    (∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n),
      IsMaximalETF 𝕜 w ∧
      (∀ ω ∈ (μ : Measure Ω).support,
        ∃ (j : Fin (Matrix.gerzonBound 𝕜 n)) (η : 𝕜),
          ‖η‖ = 1 ∧ (‖u ω‖⁻¹ : ℝ) • u ω = η • w j) ∧
      (∀ j : Fin (Matrix.gerzonBound 𝕜 n),
        (μ : Measure Ω) {ω : Ω | u ω ≠ 0 ∧ ∃ η : 𝕜,
          ‖η‖ = 1 ∧ (‖u ω‖⁻¹ : ℝ) • u ω = η • w j} =
          ENNReal.ofReal (1 / (Matrix.gerzonBound 𝕜 n : ℝ)))) := by
  classical
  let μm : Measure Ω := (μ : Measure Ω)
  let μ₂ : Measure (Ω × Ω) := ((μ.prod μ : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))
  let K₀ : Set Ω := μm.support
  have hK₀_closed : IsClosed K₀ := Measure.isClosed_support
  have hK₀_ae : μm K₀ᶜ = 0 := Measure.measure_compl_support
  have hK₀_mem_ae : ∀ᵐ ω ∂μm, ω ∈ K₀ := Measure.support_mem_ae
  obtain ⟨⟨hr_pos, hr_le⟩, hd_nonneg, hd_int, hsand⟩ :=
    integral_bukhCox_sandwich hn hu hu_cont K₀ hK₀_closed.measurableSet hK₀_ae
  let φ := Matrix.welchMaxCoherence 𝕜 n
  let d := Matrix.gerzonBound 𝕜 n
  let β := φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)
  let v : Ω → EuclideanSpace 𝕜 (Fin n) := fun ω ↦ (‖u ω‖⁻¹ : ℝ) • u ω
  let W_sub : Submodule ℝ (hermitianSubmodule 𝕜 n) :=
    Submodule.span ℝ
      (insert (oneHermitian 𝕜 n) (Set.range fun ω : K₀ ↦ rankOneHermitian (v ω.1)))
  let r : ℕ := Module.finrank ℝ W_sub
  let d_term : Ω × Ω → ℝ := fun p ↦
    ‖u p.1‖ * ‖u p.2‖ *
      ((‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  have hβ_pos : 0 < β := bukhCox_coeff_pos 𝕜 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let W_int : ℝ := ∫ ω, ‖u ω‖ ∂μm
  have hW_nonneg : 0 ≤ W_int := integral_nonneg fun _ ↦ norm_nonneg _
  have hW_sq_le : W_int ^ 2 ≤ (n : ℝ) := hu.sq_integral_norm_le hu_cont
  have hD_nonneg : 0 ≤ ∫ p : Ω × Ω, d_term p ∂μ₂ := integral_nonneg hd_nonneg
  have hr_gap : 0 ≤ ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * W_int ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _)
      (Nat.cast_pos.mpr hr_pos) (Nat.cast_le.mpr hr_le))) (sq_nonneg _)
  have hW_β : β * W_int ^ 2 ≤ β * (n : ℝ) := mul_le_mul_of_nonneg_left hW_sq_le hβ_pos.le
  have hKT : 2 * φ * konigTomczakBound 𝕜 n = 1 + β * (n : ℝ) :=
    two_mul_welch_mul_konigTomczakBound 𝕜 hn
  have heq' : 2 * φ * (∫ p : Ω × Ω, ‖⟪u p.2, u p.1⟫_𝕜‖ ∂μ₂) = 1 + β * (n : ℝ) := by rw [heq, hKT]
  have hW_sq_eq : W_int ^ 2 = (n : ℝ) := by
    have hβ_le : β * (n : ℝ) ≤ β * W_int ^ 2 := by
      linarith [hsand, hD_nonneg, hr_gap, heq']
    exact le_antisymm hW_sq_le ((mul_le_mul_iff_right₀ hβ_pos).mp hβ_le)
  have hW_eq : W_int = √(n : ℝ) :=
    (sq_eq_sq₀ hW_nonneg (Real.sqrt_nonneg _)).mp (by rw [hW_sq_eq, Real.sq_sqrt hn_pos.le])
  have hnorm_sq_int_zero : ∫ ω, (‖u ω‖ - √(n : ℝ)) ^ 2 ∂μm = 0 := by
    rw [integral_norm_sub_const_sq hu hu_cont √(n : ℝ)]
    change (n : ℝ) - 2 * √(n : ℝ) * W_int + √(n : ℝ) ^ 2 = 0
    rw [hW_eq, Real.sq_sqrt hn_pos.le]
    nlinarith [Real.mul_self_sqrt hn_pos.le]
  have hnorm_cont : Continuous (fun ω ↦ (‖u ω‖ - √(n : ℝ)) ^ 2) := by fun_prop
  have hnorm_supp : ∀ ω ∈ K₀, ‖u ω‖ = √(n : ℝ) := fun ω hω ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (eq_zero_on_support_of_continuous_nonneg_integral_eq_zero hnorm_cont
        (fun _ ↦ sq_nonneg _) (integrable_of_continuous_compact hnorm_cont)
        hnorm_sq_int_zero ω hω))
  have hnorm_ae : ∀ᵐ ω ∂μm, ‖u ω‖ = √(n : ℝ) := by
    filter_upwards [hK₀_mem_ae] with ω hω; exact hnorm_supp ω hω
  have hr_eq : r = d := by
    have hgap0 : ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * W_int ^ 2 = 0 := by
      linarith [hsand, hD_nonneg, hW_β, heq']
    have hsub0 : (1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ) = 0 :=
      (mul_eq_zero.mp hgap0).resolve_right (by rw [hW_sq_eq]; exact hn_pos.ne')
    have h1φ_pos : 0 < (1 - φ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hφ_lt)
    exact Nat.cast_injective (inv_inj.mp (mul_left_cancel₀ h1φ_pos.ne'
      (by simpa [div_eq_mul_inv] using sub_eq_zero.mp hsub0)))
  have hD_ae : d_term =ᵐ[μ₂] 0 :=
    (integral_eq_zero_iff_of_nonneg hd_nonneg hd_int).mp (by linarith [hsand, hr_gap, hW_β, heq'])
  have hD_supp (ω₁ ω₂ : Ω) (hω₁ : ω₁ ∈ K₀) (hω₂ : ω₂ ∈ K₀) : d_term (ω₁, ω₂) = 0 := by
    by_contra hne
    have hopen : IsOpen {p : Ω × Ω | d_term p ≠ 0} :=
      isOpen_ne.preimage (continuous_bukhCox_defect_kernel hu_cont φ hφ_pos)
    obtain ⟨U₁, U₂, hU₁, hU₂, hω₁U, hω₂U, hsub⟩ := isOpen_prod_iff.mp hopen ω₁ ω₂ hne
    have hpos₁ : 0 < μm U₁ := (Measure.mem_support_iff_forall ω₁).mp hω₁ _ (hU₁.mem_nhds hω₁U)
    have hpos₂ : 0 < μm U₂ := (Measure.mem_support_iff_forall ω₂).mp hω₂ _ (hU₂.mem_nhds hω₂U)
    have hprod_pos : 0 < μ₂ (U₁ ×ˢ U₂) := by
      have hm : μ₂ = μm.prod μm := rfl
      rw [hm, Measure.prod_prod]
      exact ENNReal.mul_pos hpos₁.ne' hpos₂.ne'
    exact hprod_pos.ne' (measure_mono_null hsub (ae_iff.mp hD_ae))
  have hu_ne_supp {ω : Ω} (hω : ω ∈ K₀) : u ω ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm_supp ω hω]; exact (Real.sqrt_pos.mpr hn_pos).ne'
  have hv_unit_supp (ω : Ω) (hω : ω ∈ K₀) : ‖v ω‖ = 1 := norm_inv_norm_smul (hu_ne_supp hω)
  have hinner_dich (ω₁ : Ω) (hω₁ : ω₁ ∈ K₀) (ω₂ : Ω) (hω₂ : ω₂ ∈ K₀) :
      ‖⟪v ω₂, v ω₁⟫_𝕜‖ = φ ∨ ‖⟪v ω₂, v ω₁⟫_𝕜‖ = 1 := by
    have h0 := hD_supp ω₁ ω₂ hω₁ hω₂
    have hn1 : ‖u ω₁‖ ≠ 0 := norm_ne_zero_iff.mpr (hu_ne_supp hω₁)
    have hn2 : ‖u ω₂‖ ≠ 0 := norm_ne_zero_iff.mpr (hu_ne_supp hω₂)
    have hdef0 : (‖⟪v ω₂, v ω₁⟫_𝕜‖ - φ) ^ 2 -
        ((‖⟪v ω₂, v ω₁⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 = 0 := by
      dsimp [d_term] at h0; exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hn1 hn2)
    rw [bukhCox_defect_eq _ φ hφ_pos] at hdef0
    have hnum0 : (‖⟪v ω₂, v ω₁⟫_𝕜‖ - φ) ^ 2 * (1 - ‖⟪v ω₂, v ω₁⟫_𝕜‖) *
        (1 + ‖⟪v ω₂, v ω₁⟫_𝕜‖ + 2 * φ) = 0 :=
      (div_eq_zero_iff.mp hdef0).resolve_right (pow_ne_zero 2 (by positivity))
    have hpos_sum : 0 < 1 + ‖⟪v ω₂, v ω₁⟫_𝕜‖ + 2 * φ := by
      have := norm_nonneg ⟪v ω₂, v ω₁⟫_𝕜; linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_right hpos_sum.ne') with hφ_eq | h1_eq
    · left; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hφ_eq)
    · right; linarith
  have hrankOne_eq_iff (ω₁ : Ω) (hω₁ : ω₁ ∈ K₀) (ω₂ : Ω) (hω₂ : ω₂ ∈ K₀) :
      rankOneHermitian (v ω₁) = rankOneHermitian (v ω₂) ↔ ‖⟪v ω₂, v ω₁⟫_𝕜‖ = 1 := by
    refine ⟨fun hmat ↦ ?_, fun hnorm1 ↦ ?_⟩
    · have htr := congrArg (fun M : hermitianSubmodule 𝕜 n ↦
        RCLike.re ((rankOneMatrix (v ω₂))ᴴ * M.1).trace) hmat
      simp only [rankOneHermitian_coe, re_trace_conjTranspose_mul_rankOne, hv_unit_supp ω₂ hω₂,
        inner_self_eq_norm_sq_to_K, one_pow, RCLike.ofReal_one, norm_one] at htr
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using htr)
    · obtain ⟨η, hη, hv_eq⟩ :=
        (norm_inner_unit_eq_one_iff (hv_unit_supp ω₂ hω₂) (hv_unit_supp ω₁ hω₁)).mp hnorm1
      apply Subtype.ext
      rw [rankOneHermitian_coe, rankOneHermitian_coe, hv_eq,
        rankOneMatrix_smul_of_norm_eq_one hη]
  let S_P : Set (hermitianSubmodule 𝕜 n) :=
    Set.range fun ω : K₀ ↦ rankOneHermitian (v ω.1)
  have hS_P_fin : S_P.Finite := by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
    have hle := rankOneHermitian_inj_card_le_gerzonBound hn hv_unit_supp hinner_dich
      hrankOne_eq_iff fun M : F ↦ by simpa [S_P] using hF_sub M.2
    omega
  let F₀ : Finset (hermitianSubmodule 𝕜 n) := hS_P_fin.toFinset
  have hF₀_mem {M : hermitianSubmodule 𝕜 n} : M ∈ F₀ ↔ M ∈ S_P := hS_P_fin.mem_toFinset
  let A : hermitianSubmodule 𝕜 n → Set Ω := fun M ↦
    K₀ ∩ {ω : Ω | ((n : ℝ) : 𝕜) • M.1 = rankOneMatrix (u ω)}
  have hA_eq {M : hermitianSubmodule 𝕜 n} :
      A M = {ω : Ω | ω ∈ K₀ ∧ rankOneHermitian (v ω) = M} := by
    ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hω
    have hnorm : ‖u ω‖ = √(n : ℝ) := hnorm_supp ω hω
    have hnorm_pos : 0 < ‖u ω‖ := by rw [hnorm]; exact Real.sqrt_pos.mpr hn_pos
    have hru : rankOneMatrix (u ω) = ((n : ℝ) : 𝕜) • rankOneMatrix (v ω) := by
      have hu_eq : u ω = ‖u ω‖ • v ω := by
        dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hsq : (‖u ω‖ : 𝕜) * (‖u ω‖ : 𝕜) = ((n : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_mul, hnorm, Real.mul_self_sqrt hn_pos.le]
      ext r s; conv_lhs => rw [hu_eq]
      simp only [rankOneMatrix_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
        ← algebraMap_smul 𝕜 ‖u ω‖, RCLike.algebraMap_eq_ofReal, star_mul', RCLike.star_def,
        RCLike.conj_ofReal]
      rw [mul_mul_mul_comm, hsq]
    rw [hru]
    have hn0 : ((n : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hn_pos.ne'
    refine ⟨fun hmat ↦ Subtype.ext (by
        rw [rankOneHermitian_coe]; exact (smul_right_inj hn0).mp hmat.symm),
      fun hsub ↦ ?_⟩
    have hmat : rankOneMatrix (v ω) = M.1 := by
      simpa [rankOneHermitian_coe] using congrArg (fun X : hermitianSubmodule 𝕜 n ↦ X.1) hsub
    rw [hmat]
  have hA_meas (M : hermitianSubmodule 𝕜 n) : MeasurableSet (A M) := by
    have hmat_cont : Continuous (fun ω ↦ rankOneMatrix (u ω)) := by
      refine continuous_matrix fun r s ↦ ?_; simp only [rankOneMatrix_apply]
      let proj (i : Fin n) := PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) i
      exact ((proj r).comp hu_cont).mul (continuous_star.comp ((proj s).comp hu_cont))
    exact (hK₀_closed.inter (isClosed_eq continuous_const hmat_cont)).measurableSet
  have hA_disj :
      Set.Pairwise (F₀ : Set (hermitianSubmodule 𝕜 n)) (Function.onFun Disjoint A) := by
    intro M₁ _ M₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω hω₁ hω₂
    rw [hA_eq] at hω₁ hω₂; exact hne (hω₁.2.symm.trans hω₂.2)
  have hA_union : (⋃ M ∈ F₀, A M) = K₀ := by
    ext ω; simp only [Set.mem_iUnion, exists_prop, hA_eq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hω, _⟩ ↦ hω,
      fun hω ↦ ⟨rankOneHermitian (v ω), hF₀_mem.mpr ⟨⟨ω, hω⟩, rfl⟩, hω, rfl⟩⟩
  have hone_eq_sum : oneHermitian 𝕜 n = ∑ M ∈ F₀, ((n : ℝ) * μm.real (A M)) • M := by
    have hlin_eq : (1 : Matrix (Fin n) (Fin n) 𝕜) =
        ∑ M ∈ F₀, ((n : ℝ) * μm.real (A M)) • M.1 := by
      apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
      have hid : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) 𝕜) x = x := by ext r; simp
      have hf_int : Integrable (fun ω ↦ ⟪u ω, x⟫_𝕜 • u ω) μm :=
        integrable_of_continuous_compact (by fun_prop)
      have h1 : x = ∫ ω in K₀, ⟪u ω, x⟫_𝕜 • u ω ∂μm := by
        rw [← integral_eq_setIntegral hK₀_mem_ae, hu x]
      have h2 : ∫ ω in K₀, ⟪u ω, x⟫_𝕜 • u ω ∂μm =
          ∑ M ∈ F₀, ∫ ω in A M, ⟪u ω, x⟫_𝕜 • u ω ∂μm := by
        rw [← hA_union]
        exact integral_biUnion_finset F₀ (fun M _ ↦ hA_meas M) hA_disj
          fun _ _ ↦ hf_int.integrableOn
      have hterm (M : hermitianSubmodule 𝕜 n) : ∫ ω in A M, ⟪u ω, x⟫_𝕜 • u ω ∂μm =
          ((n : ℝ) * μm.real (A M)) • Matrix.toEuclideanLin M.1 x := by
        have hconst : ∫ ω in A M, ⟪u ω, x⟫_𝕜 • u ω ∂μm =
            ∫ _ω in A M, ((n : ℝ) • Matrix.toEuclideanLin M.1 x) ∂μm := by
          refine setIntegral_congr_fun (hA_meas M) fun ω hω ↦ ?_; rw [hA_eq] at hω
          have hu_eq : u ω = √(n : ℝ) • v ω := by
            dsimp [v]
            rw [hnorm_supp ω hω.1, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne',
              one_smul]
          have hM1 : rankOneMatrix (v ω) = M.1 := by
            simpa [rankOneHermitian_coe] using
              congrArg (fun X : hermitianSubmodule 𝕜 n ↦ X.1) hω.2
          rw [hu_eq, ← algebraMap_smul 𝕜 √(n : ℝ) (v ω), inner_smul_left,
            RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, smul_smul, mul_assoc,
            mul_comm ⟪v ω, x⟫_𝕜, ← mul_assoc, ← RCLike.ofReal_mul,
            Real.mul_self_sqrt hn_pos.le, ← smul_smul, algebraMap_smul,
            toEuclideanLin_rankOneMatrix, hM1]
        rw [hconst, setIntegral_const, smul_smul, mul_comm (μm.real (A M))]
      rw [hid, toEuclideanLin_sum_real_smul]
      exact (h1.trans h2).trans (Finset.sum_congr rfl fun M _ ↦ hterm M)
    exact Subtype.ext (by simpa [oneHermitian_coe, Submodule.coe_sum, Submodule.coe_smul]
      using hlin_eq)
  have hW_eq_span_F₀ : W_sub = Submodule.span ℝ (F₀ : Set (hermitianSubmodule 𝕜 n)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr fun M hM ↦ ?_)
    · rintro M (rfl | ⟨ω, rfl⟩)
      · rw [hone_eq_sum]
        exact Submodule.sum_mem _ fun M hM ↦ Submodule.smul_mem _ _ (Submodule.subset_span hM)
      · exact Submodule.subset_span (hF₀_mem.mpr ⟨ω, rfl⟩)
    · rcases hF₀_mem.mp hM with ⟨ω, rfl⟩
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨ω, rfl⟩)
  have hd_le_F₀ : d ≤ F₀.card := by
    have hfin_le := finrank_span_le_card (R := ℝ) (F₀ : Set (hermitianSubmodule 𝕜 n))
    rw [Finset.toFinset_coe] at hfin_le; rw [← hr_eq]
    change Module.finrank ℝ W_sub ≤ F₀.card; rwa [hW_eq_span_F₀]
  have hF₀_le_d : F₀.card ≤ d :=
    rankOneHermitian_inj_card_le_gerzonBound hn hv_unit_supp hinner_dich hrankOne_eq_iff
      fun M : F₀ ↦ by simpa [S_P] using hF₀_mem.mp M.2
  have hF₀_card : F₀.card = d := le_antisymm hF₀_le_d hd_le_F₀
  let e : Fin d ≃ F₀ := (F₀.equivFinOfCardEq hF₀_card).symm
  have hrep (j : Fin d) : ∃ ω : K₀, rankOneHermitian (v ω.1) = (e j).1 := hF₀_mem.mp (e j).2
  choose ω_rep hω_rep using hrep
  let w : Fin d → EuclideanSpace 𝕜 (Fin n) := fun j ↦ v (ω_rep j).1
  have hw_unit (j : Fin d) : ‖w j‖ = 1 := hv_unit_supp _ (ω_rep j).2
  have hw_equi (j k : Fin d) (hjk : j ≠ k) : ‖⟪w j, w k⟫_𝕜‖ = φ := by
    rcases hinner_dich _ (ω_rep k).2 _ (ω_rep j).2 with hφ' | h1'
    · exact hφ'
    · have hmeq : rankOneHermitian (v (ω_rep k).1) = rankOneHermitian (v (ω_rep j).1) :=
        (hrankOne_eq_iff _ (ω_rep k).2 _ (ω_rep j).2).mpr h1'
      rw [hω_rep k, hω_rep j] at hmeq
      exact (hjk (e.injective (Subtype.ext hmeq.symm))).elim
  have hw_etf : IsMaximalETF 𝕜 w :=
    isMaximalETF_of_unit_equiangular hn hφ_pos.le hφ_lt hw_unit hw_equi
  have hone_etf : oneHermitian 𝕜 n = ∑ j : Fin d, ((n : ℝ) / (d : ℝ)) • (e j).1 := by
    have htight := hw_etf.hasTightFrameConstant (by omega)
    rw [hasTightFrameConstant_fintype_iff] at htight
    have hmat_eq : (1 : Matrix (Fin n) (Fin n) 𝕜) =
        ∑ j : Fin d, ((n : ℝ) / (d : ℝ)) • (e j).1.1 := by
      apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
      have hid : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) 𝕜) x = x := by ext r; simp
      have hterm (j : Fin d) :
          (((n : ℝ) / (Matrix.gerzonBound 𝕜 n : ℝ) : ℝ) : 𝕜) • ⟪w j, x⟫_𝕜 • w j =
            ((n : ℝ) / (d : ℝ)) • Matrix.toEuclideanLin (e j).1.1 x := by
        have hMj : rankOneMatrix (w j) = (e j).1.1 := by
          simpa [rankOneHermitian_coe] using
            congrArg (fun X : hermitianSubmodule 𝕜 n ↦ X.1) (hω_rep j)
        rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul, toEuclideanLin_rankOneMatrix, hMj]
      rw [hid, toEuclideanLin_sum_real_smul]
      exact (htight x).symm.trans (Finset.sum_congr rfl fun j _ ↦ hterm j)
    exact Subtype.ext (by simpa [oneHermitian_coe, Submodule.coe_sum, Submodule.coe_smul]
      using hmat_eq)
  have hone_meas :
      oneHermitian 𝕜 n = ∑ j : Fin d, ((n : ℝ) * μm.real (A (e j).1)) • (e j).1 := by
    rw [hone_eq_sum, ← Finset.sum_coe_sort F₀]
    exact (Equiv.sum_comp e fun M : F₀ ↦ ((n : ℝ) * μm.real (A M.1)) • M.1).symm
  have hli : LinearIndependent ℝ (fun j : Fin d ↦ (e j).1) := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have hrange : Set.range (fun j : Fin d ↦ (e j).1) = (F₀ : Set (hermitianSubmodule 𝕜 n)) := by
      ext M; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hM ↦ ⟨e.symm ⟨M, hM⟩, by simp⟩⟩
    rw [hrange, Set.finrank, ← hW_eq_span_F₀, Fintype.card_fin]; exact hr_eq.symm
  have hA_real_eq (j : Fin d) : μm.real (A (e j).1) = 1 / (d : ℝ) := by
    have hzero : ∑ i : Fin d,
        ((n : ℝ) * μm.real (A (e i).1) - (n : ℝ) / (d : ℝ)) • (e i).1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [← hone_meas, ← hone_etf, sub_self]
    have hcoeff := sub_eq_zero.mp
      ((linearIndependent_iff'.mp hli) Finset.univ _ hzero j (Finset.mem_univ j))
    field_simp [hn_pos.ne'] at hcoeff ⊢; linarith
  have hphase {ω : Ω} (hω : ω ∈ K₀) {j : Fin d} (hM : rankOneHermitian (v ω) = (e j).1) :
      ∃ η : 𝕜, ‖η‖ = 1 ∧ v ω = η • w j := by
    have hnorm1 : ‖⟪v ω, w j⟫_𝕜‖ = 1 := by
      rw [← hrankOne_eq_iff _ (ω_rep j).2 _ hω]; exact (hω_rep j).trans hM.symm
    exact (norm_inner_unit_eq_one_iff (hv_unit_supp ω hω) (hw_unit j)).mp hnorm1
  refine ⟨hnorm_ae, hnorm_supp, w, hw_etf, ?_, ?_⟩
  · intro ω hω
    let j : Fin d := e.symm ⟨rankOneHermitian (v ω), hF₀_mem.mpr ⟨⟨ω, hω⟩, rfl⟩⟩
    obtain ⟨η, hη, hv_eq⟩ := hphase hω
      (congrArg Subtype.val (e.apply_symm_apply ⟨rankOneHermitian (v ω),
        hF₀_mem.mpr ⟨⟨ω, hω⟩, rfl⟩⟩).symm)
    exact ⟨j, η, hη, hv_eq⟩
  · intro j
    let F_j : Set Ω := {ω : Ω | u ω ≠ 0 ∧ ∃ η : 𝕜, ‖η‖ = 1 ∧ v ω = η • w j}
    have hsub1 : A (e j).1 ⊆ F_j := fun ω hω ↦ by
      rw [hA_eq] at hω; obtain ⟨η, hη, hv_eq⟩ := hphase hω.1 hω.2
      exact ⟨hu_ne_supp hω.1, η, hη, hv_eq⟩
    have hsub2 : F_j ∩ K₀ ⊆ A (e j).1 := by
      rintro ω ⟨⟨_, η, hη, hv_eq⟩, hω⟩; rw [hA_eq]; refine ⟨hω, Subtype.ext ?_⟩
      rw [rankOneHermitian_coe, hv_eq, rankOneMatrix_smul_of_norm_eq_one hη]
      simpa [rankOneHermitian_coe] using
        congrArg (fun X : hermitianSubmodule 𝕜 n ↦ X.1) (hω_rep j)
    have hnull_diff : μm (F_j \ A (e j).1) = 0 :=
      measure_mono_null (show F_j \ A (e j).1 ⊆ K₀ᶜ from
        fun _ hω hωK ↦ hω.2 (hsub2 ⟨hω.1, hωK⟩)) hK₀_ae
    have hmeas_eq : μm F_j = μm (A (e j).1) := le_antisymm
      ((measure_mono (show F_j ⊆ A (e j).1 ∪ (F_j \ A (e j).1) from fun ω hω ↦ by
          by_cases hA : ω ∈ A (e j).1 <;> [exact Or.inl hA; exact Or.inr ⟨hω, hA⟩])).trans
        ((measure_union_le _ _).trans_eq (by rw [hnull_diff, add_zero])))
      (measure_mono hsub1)
    rw [hmeas_eq, ← ofReal_measureReal (s := A (e j).1), hA_real_eq j]

end MainTheorems

end Papers.arxiv_2505_24526

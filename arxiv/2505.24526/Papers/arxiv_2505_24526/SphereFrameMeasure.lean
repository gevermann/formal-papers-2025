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

public import Papers.arxiv_2505_24526.MeasureFrameBound
public import Papers.arxiv_2505_24526.StabilityHelpers

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Empirical Sphere Measures for Tight Frames (Section 4 Helpers)

This module constructs the discrete probability measure on the unit sphere associated with a finite
`1`-tight frame and establishes its basic integral, weak-limit, and disjoint-neighborhood properties
used in the proof of Theorem 4.2 of Tomasz Kobos, *Spaces with the maximal
projection constant revisited* (`arXiv:2505.24526v2`).

## Main declarations

- `Papers.arxiv_2505_24526.sphereFrameMeasure`: empirical probability measure on the unit sphere
  weighted by `‖u i‖ ^ 2 / n`.
- `Papers.arxiv_2505_24526.tendsto_sum_norm_sub_sqrt_mul_sq_zero`: `ℓ₂`-convergence of
  `‖u m i‖` to `√n * t m i` for nearly extremal tight frames.
- `Papers.arxiv_2505_24526.disjoint_closed_etf_neighborhoods`: pairwise disjointness of closed
  angular neighborhoods around the directions of a maximal ETF.

## Source correspondence

Supporting lemmas for Theorem 4.2 (`\label{twrboundstab}`, lines 679–784) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal ENNReal

section SphereFrameMeasureHelpers

private lemma integrable_of_continuous_compact {Ω F : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [NormedAddCommGroup F]
    [SecondCountableTopology F] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → F} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ hC ω (Set.mem_univ ω))

/-- For a sequence of finite `1`-tight frames whose weighted coherence approaches
`konigTomczakBound 𝕜 n`, the frame vector norms converge in `ℓ₂` to `√n * t m i`. -/
lemma tendsto_sum_norm_sub_sqrt_mul_sq_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {N : ℕ → ℕ} {u : ∀ m, Fin (N m) → EuclideanSpace 𝕜 (Fin n)}
    (hu : ∀ m, HasTightFrameConstant 𝕜 1 (u m))
    {t : ∀ m, Fin (N m) → ℝ} (ht0 : ∀ m i, 0 ≤ t m i)
    (ht1 : ∀ m, ∑ i : Fin (N m), (t m i) ^ 2 = 1)
    (hlim : Tendsto (fun m ↦ ∑ i : Fin (N m), ∑ j : Fin (N m),
        t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖) atTop (𝓝 (konigTomczakBound 𝕜 n))) :
    Tendsto (fun m ↦ ∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2) atTop (𝓝 0) := by
  let φ := Matrix.welchMaxCoherence 𝕜 n
  let d := Matrix.gerzonBound 𝕜 n
  let β := φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hβ_pos : 0 < β := bukhCox_coeff_pos 𝕜 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hKT : 2 * φ * konigTomczakBound 𝕜 n = 1 + β * (n : ℝ) := by
    have hkt := konigTomczakBound_eq_bukhCox_formula 𝕜 hn
    dsimp only [φ, d, β] at hφ_pos ⊢
    rw [hkt]; field_simp [hφ_pos.ne']
  let W : ℕ → ℝ := fun m ↦ ∑ i : Fin (N m), t m i * ‖u m i‖
  have hW_sq_le (m : ℕ) : (W m) ^ 2 ≤ (n : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N m)))
      (t m) (fun i ↦ ‖u m i‖)
    rwa [ht1 m, (hu m).sum_norm_sq, one_mul] at hcs
  have hW_sand (m : ℕ) :
      2 * φ * (∑ i : Fin (N m), ∑ j : Fin (N m), t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖) ≤
        1 + β * (W m) ^ 2 := by
    classical
    obtain ⟨⟨hr_pos, hr_le⟩, hd_nonneg, _, hsand⟩ :=
      coherence_bukhCox_sandwich hn (hu m) (ht0 m) (Summable.of_finite)
    rw [tsum_fintype, Fintype.sum_prod_type] at hsand
    let I := {i : Fin (N m) // u m i ≠ 0}
    have hWI : (∑' i : I, t m i.1 * ‖u m i.1‖) = W m := by
      rw [tsum_fintype, ← Finset.sum_subtype
        (Finset.univ.filter fun i : Fin (N m) ↦ u m i ≠ 0) (fun _ ↦ by simp)
        (fun i ↦ t m i * ‖u m i‖)]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        have h0 : u m i = 0 := by simpa using hi
        simp [h0]
    have hSt_le : (∑' i : I, (t m i.1) ^ 2) ≤ 1 := by
      rw [tsum_fintype, ← Finset.sum_subtype
        (Finset.univ.filter fun i : Fin (N m) ↦ u m i ≠ 0) (fun _ ↦ by simp)
        (fun i ↦ (t m i) ^ 2), ← ht1 m]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _
    have hD_nn : 0 ≤ ∑' p : I × I,
        (t m p.1.1 * ‖u m p.1.1‖) * (t m p.2.1 * ‖u m p.2.1‖) *
          ((‖⟪(‖u m p.2.1‖⁻¹ : ℝ) • u m p.2.1, (‖u m p.1.1‖⁻¹ : ℝ) • u m p.1.1⟫_𝕜‖ - φ) ^ 2 -
            ((‖⟪(‖u m p.2.1‖⁻¹ : ℝ) • u m p.2.1, (‖u m p.1.1‖⁻¹ : ℝ) • u m p.1.1⟫_𝕜‖ ^ 2 -
                φ ^ 2) / (1 + φ)) ^ 2) :=
      tsum_nonneg hd_nonneg
    have hr_gap : 0 ≤ ((1 - φ) ^ 2 / (Module.finrank ℝ (Submodule.span ℝ
        (insert (oneHermitian 𝕜 n)
          (Set.range fun i : I ↦ rankOneHermitian ((‖u m i.1‖⁻¹ : ℝ) • u m i.1)))) : ℝ) -
        (1 - φ) ^ 2 / (d : ℝ)) * (W m) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _)
        (Nat.cast_pos.mpr hr_pos) (Nat.cast_le.mpr hr_le))) (sq_nonneg _)
    rw [hWI] at hsand
    linarith only [hsand, hD_nn, hr_gap, hSt_le]
  have h1βW_tend : Tendsto (fun m ↦ 1 + β * (W m) ^ 2) atTop (𝓝 (1 + β * (n : ℝ))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa [hKT] using hlim.const_mul (2 * φ)) tendsto_const_nhds hW_sand
      (fun m ↦ by linarith [mul_le_mul_of_nonneg_left (hW_sq_le m) hβ_pos.le])
  have hW_sq_tend : Tendsto (fun m ↦ (W m) ^ 2) atTop (𝓝 (n : ℝ)) := by
    have h1 : Tendsto (fun m ↦ (W m) ^ 2) atTop (𝓝 ((1 + β * (n : ℝ) - 1) / β)) :=
      ((h1βW_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const β).congr fun m ↦ by
        field_simp [hβ_pos.ne']; ring
    have h2 : (1 + β * (n : ℝ) - 1) / β = (n : ℝ) := by field_simp [hβ_pos.ne']; ring
    rwa [h2] at h1
  have hW_tend : Tendsto W atTop (𝓝 √(n : ℝ)) :=
    ((Real.continuous_sqrt.continuousAt.tendsto).comp hW_sq_tend).congr fun m ↦
      Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht0 m i) (norm_nonneg _))
  have hexpand (m : ℕ) :
      (∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2) = 2 * (n : ℝ) - 2 * √(n : ℝ) * W m := by
    have hpt (i : Fin (N m)) :
        (‖u m i‖ - √(n : ℝ) * t m i) ^ 2 =
          ‖u m i‖ ^ 2 + (n : ℝ) * (t m i) ^ 2 - 2 * √(n : ℝ) * (t m i * ‖u m i‖) := by
      nlinarith [Real.sq_sqrt hn_pos.le]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [(hu m).sum_norm_sq, ht1 m, mul_one]; dsimp [W]; ring
  simp_rw [hexpand]
  have hfinal := (tendsto_const_nhds (x := 2 * (n : ℝ))).sub (hW_tend.const_mul (2 * √(n : ℝ)))
  have hzero : 2 * (n : ℝ) - 2 * √(n : ℝ) * √(n : ℝ) = 0 := by
    nlinarith [Real.mul_self_sqrt hn_pos.le]
  rwa [hzero] at hfinal

/-- Replacing weights `‖u m i‖ ^ 2 / n` by `(t m i) ^ 2` against a uniformly bounded observable
`c m i` vanishes asymptotically when `∑ (‖u m i‖ - √n * t m i) ^ 2 → 0`. -/
lemma tendsto_sum_norm_sq_div_sub_sq_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {N : ℕ → ℕ} {u : ∀ m, Fin (N m) → EuclideanSpace 𝕜 (Fin n)}
    (hu : ∀ m, HasTightFrameConstant 𝕜 1 (u m))
    {t : ∀ m, Fin (N m) → ℝ} (ht0 : ∀ m i, 0 ≤ t m i)
    (ht1 : ∀ m, ∑ i : Fin (N m), (t m i) ^ 2 = 1)
    (h4 : Tendsto (fun m ↦ ∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2) atTop (𝓝 0))
    (B : ∀ m, Finset (Fin (N m))) (c : ∀ m, Fin (N m) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ m i, i ∈ B m → |c m i| ≤ M) :
    Tendsto (fun m ↦ ∑ i ∈ B m, (‖u m i‖ ^ 2 / (n : ℝ) - (t m i) ^ 2) * c m i) atTop (𝓝 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt : Tendsto (fun m ↦ √(∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h4
  refine squeeze_zero_norm (fun m ↦ ?_)
    (by simpa using (hsqrt.const_mul (2 * √(n : ℝ))).const_mul (M / (n : ℝ)))
  have hl1 : ∑ i : Fin (N m), |‖u m i‖ ^ 2 - (n : ℝ) * (t m i) ^ 2| ≤
      2 * √(n : ℝ) * √(∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2) := by
    have hfac (i : Fin (N m)) :
        |‖u m i‖ ^ 2 - (n : ℝ) * (t m i) ^ 2| =
          |‖u m i‖ - √(n : ℝ) * t m i| * (‖u m i‖ + √(n : ℝ) * t m i) := by
      have hd : ‖u m i‖ ^ 2 - (n : ℝ) * (t m i) ^ 2 =
          (‖u m i‖ - √(n : ℝ) * t m i) * (‖u m i‖ + √(n : ℝ) * t m i) := by
        nlinarith [Real.sq_sqrt hn_pos.le]
      rw [hd, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (ht0 m i)))]
    simp_rw [hfac]
    have hcs := sum_mul_le_sqrt_mul_sqrt (fun i ↦ |‖u m i‖ - √(n : ℝ) * t m i|)
      (fun i ↦ ‖u m i‖ + √(n : ℝ) * t m i)
    simp_rw [sq_abs] at hcs
    have hadd : ∑ i : Fin (N m), (‖u m i‖ + √(n : ℝ) * t m i) ^ 2 ≤ 4 * (n : ℝ) := by
      calc ∑ i : Fin (N m), (‖u m i‖ + √(n : ℝ) * t m i) ^ 2
          ≤ ∑ i : Fin (N m), (2 * ‖u m i‖ ^ 2 + 2 * (n : ℝ) * (t m i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              nlinarith [sq_nonneg (‖u m i‖ - √(n : ℝ) * t m i), Real.sq_sqrt hn_pos.le]
        _ = 4 * (n : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, (hu m).sum_norm_sq,
              show (∑ i : Fin (N m), 2 * (n : ℝ) * (t m i) ^ 2) =
                2 * (n : ℝ) * ∑ i : Fin (N m), (t m i) ^ 2 by rw [Finset.mul_sum], ht1 m]; ring
    have hsq_le : √(∑ i : Fin (N m), (‖u m i‖ + √(n : ℝ) * t m i) ^ 2) ≤ 2 * √(n : ℝ) :=
      (Real.sqrt_le_sqrt hadd).trans_eq (by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
    exact (hcs.trans (mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _))).trans_eq
      (mul_comm _ _)
  rw [Real.norm_eq_abs]
  calc |∑ i ∈ B m, (‖u m i‖ ^ 2 / (n : ℝ) - (t m i) ^ 2) * c m i|
      ≤ ∑ i ∈ B m, (M / (n : ℝ)) * |‖u m i‖ ^ 2 - (n : ℝ) * (t m i) ^ 2| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hrew : ‖u m i‖ ^ 2 / (n : ℝ) - (t m i) ^ 2 =
            (‖u m i‖ ^ 2 - (n : ℝ) * (t m i) ^ 2) / (n : ℝ) := by field_simp [hn_pos.ne']
        rw [abs_mul, hrew, abs_div, abs_of_pos hn_pos]
        exact (mul_le_mul_of_nonneg_left (hc m i hi)
          (div_nonneg (abs_nonneg _) hn_pos.le)).trans_eq (by ring)
    _ ≤ (M / (n : ℝ)) * ∑ i : Fin (N m), |‖u m i‖ ^ 2 - (n : ℝ) * (t m i) ^ 2| := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _)
          (div_nonneg hM hn_pos.le)
    _ ≤ (M / (n : ℝ)) *
        (2 * √(n : ℝ) * √(∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hl1 (div_nonneg hM hn_pos.le)

/-- The unit sphere in `EuclideanSpace 𝕜 (Fin n)`. -/
abbrev EuclideanUnitSphere (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Type _ :=
  Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1

/-- Normalization of a nonzero vector in `EuclideanSpace 𝕜 (Fin n)` to the unit sphere. -/
noncomputable def unitSphereVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {v : EuclideanSpace 𝕜 (Fin n)} (hv : v ≠ 0) :
    Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 :=
  ⟨(‖v‖⁻¹ : ℝ) • v, by rw [Metric.mem_sphere, dist_zero_right]; exact norm_inv_norm_smul hv⟩

@[simp]
lemma coe_unitSphereVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {v : EuclideanSpace 𝕜 (Fin n)} (hv : v ≠ 0) :
    (unitSphereVec hv : EuclideanSpace 𝕜 (Fin n)) = (‖v‖⁻¹ : ℝ) • v := by rfl

private noncomputable def sphereFrameRawMeasure {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1)]
    (u : Fin N → EuclideanSpace 𝕜 (Fin n)) :
    Measure (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) := by
  classical
  exact ∑ i : Fin N,
    if h : u i ≠ 0 then
      ENNReal.ofReal (‖u i‖ ^ 2 / (n : ℝ)) • Measure.dirac (unitSphereVec h)
    else 0

private lemma isProbabilityMeasure_sphereFrameRawMeasure {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1)]
    (hn : 1 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    IsProbabilityMeasure (sphereFrameRawMeasure u) := by
  classical
  constructor
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [sphereFrameRawMeasure, sum_apply]
  have hterm (i : Fin N) :
      (if h : u i ≠ 0 then
        ENNReal.ofReal (‖u i‖ ^ 2 / (n : ℝ)) • Measure.dirac (unitSphereVec h) else 0) Set.univ =
        ENNReal.ofReal (‖u i‖ ^ 2 / (n : ℝ)) := by
    split_ifs with h
    · simp
    · push Not at h
      simp only [FunLike.coe_zero, Pi.zero_apply, h, norm_zero, zero_pow two_ne_zero, zero_div,
        ENNReal.ofReal_zero]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_div,
    hu.sum_norm_sq, div_self hn_pos.ne', ENNReal.ofReal_one]

/-- Empirical probability measure on the unit sphere associated with a finite `1`-tight frame,
putting mass `‖u i‖ ^ 2 / n` at `‖u i‖⁻¹ • u i` for each nonzero frame vector `u i`. -/
noncomputable def sphereFrameMeasure {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1)]
    (hn : 1 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :=
  @Measure.toProbabilityMeasure _ _ (sphereFrameRawMeasure u)
    (isProbabilityMeasure_sphereFrameRawMeasure hn hu)

/-- Evaluation of `sphereFrameMeasure` on a measurable predicate subset of the unit sphere. -/
lemma sphereFrameMeasure_toReal_apply {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1)]
    (hn : 1 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    (P : EuclideanSpace 𝕜 (Fin n) → Prop) [DecidablePred P]
    (hB : MeasurableSet {x : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 | P x.1}) :
    ((sphereFrameMeasure hn hu : Measure _)
        {x : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 | P x.1}).toReal =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ u i ≠ 0 ∧ P ((‖u i‖⁻¹ : ℝ) • u i)),
        ‖u i‖ ^ 2 / (n : ℝ) := by
  classical
  let B : Set (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) := {x | P x.1}
  have hB' : MeasurableSet B := hB
  have hmeas : (sphereFrameMeasure hn hu : Measure _) B =
      ∑ i : Fin N,
        ENNReal.ofReal (if u i ≠ 0 ∧ P ((‖u i‖⁻¹ : ℝ) • u i) then ‖u i‖ ^ 2 / (n : ℝ) else 0) := by
    change sphereFrameRawMeasure u B = _
    simp only [sphereFrameRawMeasure, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h hP hP
    · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB',
        Set.indicator_of_mem (show unitSphereVec h ∈ B from hP.2), Pi.one_apply, mul_one]
    · have hnot : ¬ P ((‖u i‖⁻¹ : ℝ) • u i) := fun hp ↦ hP ⟨h, hp⟩
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB',
        Set.indicator_of_notMem (show unitSphereVec h ∉ B from hnot), mul_zero,
        ENNReal.ofReal_zero]
    · exact (h hP.1).elim
    · simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_zero]
  rw [hmeas, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split_ifs <;> positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity),
    Finset.sum_filter]

private lemma integral_sphereFrameMeasure {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace (EuclideanUnitSphere 𝕜 n)]
    [BorelSpace (EuclideanUnitSphere 𝕜 n)]
    (hn : 1 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [CompleteSpace F]
    {f : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 → F} (hf : Continuous f) :
    ∫ x, f x ∂(sphereFrameMeasure hn hu : Measure _) =
      ∑ i : Fin N,
        if h : u i ≠ 0 then (‖u i‖ ^ 2 / (n : ℝ)) • f (unitSphereVec h) else 0 := by
  classical
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  change ∫ x, f x ∂(sphereFrameRawMeasure u) = _
  rw [sphereFrameRawMeasure, integral_finsetSum_measure fun i _ ↦ by
    split_ifs with h
    · exact (integrable_of_continuous_compact hf).smul_measure ENNReal.ofReal_ne_top
    · exact integrable_zero_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      integral_dirac' f (unitSphereVec h) hf.stronglyMeasurable]
  · simp

/-- The scaled identity map `x ↦ √n • x` on the unit sphere is an integral tight frame with
respect to `sphereFrameMeasure hn hu`. -/
lemma hasIntegralTightFrame_sphereFrameMeasure {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace (EuclideanUnitSphere 𝕜 n)]
    [BorelSpace (EuclideanUnitSphere 𝕜 n)]
    (hn : 1 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    HasIntegralTightFrame 𝕜 (sphereFrameMeasure hn hu)
      (fun x : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 ↦ √(n : ℝ) • x.1) := by
  classical
  have _ : SecondCountableTopology (EuclideanSpace 𝕜 (Fin n)) :=
    (Module.finBasis ℝ (EuclideanSpace 𝕜 (Fin n))).equivFunL.toHomeomorph.secondCountableTopology
  rw [hasIntegralTightFrame_iff]
  intro x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : Continuous (fun y : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 ↦
      √(n : ℝ) • y.1) := continuous_subtype_val.const_smul √(n : ℝ)
  have hcont : Continuous (fun ω : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 ↦
      ⟪√(n : ℝ) • ω.1, x⟫_𝕜 • (√(n : ℝ) • ω.1)) :=
    (Continuous.inner (𝕜 := 𝕜) h1 (continuous_const (y := x))).smul h1
  rw [integral_sphereFrameMeasure hn hu hcont]
  have hterm (i : Fin N) :
      (if h : u i ≠ 0 then
        (‖u i‖ ^ 2 / (n : ℝ)) •
          (⟪√(n : ℝ) • (unitSphereVec h).1, x⟫_𝕜 • (√(n : ℝ) • (unitSphereVec h).1))
      else 0) = ⟪u i, x⟫_𝕜 • u i := by
    split_ifs with h
    · have hnorm0 : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr h
      have hvec : √(n : ℝ) • (unitSphereVec h).1 = (√(n : ℝ) * ‖u i‖⁻¹) • u i := by
        simp [unitSphereVec, smul_smul]
      rw [hvec, ← algebraMap_smul 𝕜 (√(n : ℝ) * ‖u i‖⁻¹) (u i), inner_smul_left,
        RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, smul_smul,
        ← algebraMap_smul 𝕜 (‖u i‖ ^ 2 / (n : ℝ)), RCLike.algebraMap_eq_ofReal, smul_smul]
      have hreal : (‖u i‖ ^ 2 / (n : ℝ)) * (√(n : ℝ) * ‖u i‖⁻¹) *
          (√(n : ℝ) * ‖u i‖⁻¹) = 1 := by
        field_simp [hn_pos.ne', hnorm0]; nlinarith [Real.mul_self_sqrt hn_pos.le]
      have hcoeff : ((‖u i‖ ^ 2 / (n : ℝ) : ℝ) : 𝕜) *
          ((((√(n : ℝ) * ‖u i‖⁻¹ : ℝ) : 𝕜) * ⟪u i, x⟫_𝕜) *
            ((√(n : ℝ) * ‖u i‖⁻¹ : ℝ) : 𝕜)) = ⟪u i, x⟫_𝕜 := by
        calc _ = ((((‖u i‖ ^ 2 / (n : ℝ)) * (√(n : ℝ) * ‖u i‖⁻¹) *
              (√(n : ℝ) * ‖u i‖⁻¹) : ℝ) : 𝕜)) * ⟪u i, x⟫_𝕜 := by push_cast; ring
          _ = ⟪u i, x⟫_𝕜 := by rw [hreal, RCLike.ofReal_one, one_mul]
      rw [hcoeff]
    · push Not at h; simp [h]
  simp_rw [hterm]
  simpa only [one_smul] using hasTightFrameConstant_fintype_iff.mp hu x

/-- Product-measure coherence integral of `sphereFrameMeasure hn hu` equals the norm-weighted
coherence sum divided by `n`. -/
lemma prod_integral_sphereFrameMeasure_coherence {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace (EuclideanUnitSphere 𝕜 n)]
    [BorelSpace (EuclideanUnitSphere 𝕜 n)]
    (hn : 1 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    let ν := sphereFrameMeasure hn hu
    let uS : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 → EuclideanSpace 𝕜 (Fin n) :=
      fun x ↦ √(n : ℝ) • x.1
    ∫ p : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1,
      ‖⟪uS p.2, uS p.1⟫_𝕜‖ ∂((ν.prod ν).toMeasure) =
      (1 / (n : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖u i‖ * ‖u j‖ * ‖⟪u j, u i⟫_𝕜‖ := by
  classical
  intro ν uS
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have _ : SecondCountableTopology (EuclideanSpace 𝕜 (Fin n)) :=
    (Module.finBasis ℝ (EuclideanSpace 𝕜 (Fin n))).equivFunL.toHomeomorph.secondCountableTopology
  have huS_cont : Continuous uS := continuous_subtype_val.const_smul √(n : ℝ)
  have hg_cont : Continuous (fun p :
      Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 ↦ ‖⟪uS p.2, uS p.1⟫_𝕜‖) :=
    ((huS_cont.comp continuous_snd).inner (huS_cont.comp continuous_fst)).norm
  change ∫ p, ‖⟪uS p.2, uS p.1⟫_𝕜‖ ∂((ν : Measure _).prod (ν : Measure _)) = _
  rw [integral_prod _ (integrable_of_continuous_compact hg_cont)]
  have hinner_eq (x : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :
      ∫ y, ‖⟪uS y, uS x⟫_𝕜‖ ∂(ν : Measure _) =
        ∑ j : Fin N,
          if h : u j ≠ 0 then
            (‖u j‖ ^ 2 / (n : ℝ)) * ‖⟪uS (unitSphereVec h), uS x⟫_𝕜‖
          else 0 := by
    simpa [smul_eq_mul] using
      integral_sphereFrameMeasure hn hu ((huS_cont.inner continuous_const).norm)
  simp_rw [hinner_eq]
  rw [integral_sphereFrameMeasure hn hu (continuous_finsetSum _ fun j _ ↦ by
    split_ifs with h
    · exact continuous_const.mul ((continuous_const.inner huS_cont).norm)
    · exact continuous_const)]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : u i ≠ 0
  · rw [dite_eq_left (fun hc ↦ (hi hc).elim)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : u j ≠ 0
    · rw [dite_eq_left (fun hc ↦ (hj hc).elim)]
      have hni : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr hi
      have hnj : ‖u j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
      have hv1 : uS (unitSphereVec hi) = (√(n : ℝ) * ‖u i‖⁻¹) • u i := by
        simp [uS, unitSphereVec, smul_smul]
      have hv2 : uS (unitSphereVec hj) = (√(n : ℝ) * ‖u j‖⁻¹) • u j := by
        simp [uS, unitSphereVec, smul_smul]
      rw [hv1, hv2, ← algebraMap_smul 𝕜 (√(n : ℝ) * ‖u j‖⁻¹) (u j),
        ← algebraMap_smul 𝕜 (√(n : ℝ) * ‖u i‖⁻¹) (u i), inner_smul_left, inner_smul_right,
        norm_mul, norm_mul, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, RCLike.norm_ofReal,
        RCLike.norm_ofReal, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      field_simp [hn_pos.ne', hni, hnj]
      rw [Real.sq_sqrt hn_pos.le]
    · rw [dite_eq_right (fun hc ↦ (hj hc).elim)]; push Not at hj; simp [hj]
  · rw [dite_eq_right (fun hc ↦ (hi hc).elim)]; push Not at hi; simp [hi]

/-- Closed angular neighborhoods `{x ∈ S | (7 + φ) / 8 ≤ ‖⟪x, w j⟫‖}` around distinct directions of
a maximal ETF are pairwise disjoint. -/
lemma disjoint_closed_etf_neighborhoods {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w) :
    let θ := (7 + Matrix.welchMaxCoherence 𝕜 n) / 8
    Pairwise fun j₁ j₂ : Fin (Matrix.gerzonBound 𝕜 n) ↦
      Disjoint
        {x : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 | θ ≤ ‖⟪x.1, w j₁⟫_𝕜‖}
        {x : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 | θ ≤ ‖⟪x.1, w j₂⟫_𝕜‖} := by
  intro θ j₁ j₂ hne
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hx_unit : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hw₁ : ‖w j₁‖ = 1 := hw.norm_eq_one j₁
  have hw₂ : ‖w j₂‖ = 1 := hw.norm_eq_one j₂
  have hφ_lt : Matrix.welchMaxCoherence 𝕜 n < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  let α₁ : 𝕜 := scalarSign ⟪x.1, w j₁⟫_𝕜
  let α₂ : 𝕜 := scalarSign ⟪x.1, w j₂⟫_𝕜
  have h1 : ‖x.1 - α₁ • w j₁‖ ^ 2 ≤ 2 * (1 - θ) := by
    rw [norm_sub_smul_sq_of_unit hx_unit hw₁ (norm_scalarSign _), scalarSign_mul_self,
      RCLike.ofReal_re]
    linarith [show θ ≤ ‖⟪x.1, w j₁⟫_𝕜‖ from hx₁]
  have h2 : ‖x.1 - α₂ • w j₂‖ ^ 2 ≤ 2 * (1 - θ) := by
    rw [norm_sub_smul_sq_of_unit hx_unit hw₂ (norm_scalarSign _), scalarSign_mul_self,
      RCLike.ofReal_re]
    linarith [show θ ≤ ‖⟪x.1, w j₂⟫_𝕜‖ from hx₂]
  have htri : ‖α₁ • w j₁ - α₂ • w j₂‖ ≤ ‖x.1 - α₁ • w j₁‖ + ‖x.1 - α₂ • w j₂‖ := by
    have heq : α₁ • w j₁ - α₂ • w j₂ = -(x.1 - α₁ • w j₁) + (x.1 - α₂ • w j₂) := by abel
    rw [heq]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have hupper : ‖α₁ • w j₁ - α₂ • w j₂‖ ^ 2 ≤ 8 * (1 - θ) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x.1 - α₁ • w j₁‖ - ‖x.1 - α₂ • w j₂‖), h1, h2]
  have hlower : 2 * (1 - Matrix.welchMaxCoherence 𝕜 n) ≤ ‖α₁ • w j₁ - α₂ • w j₂‖ ^ 2 := by
    have hα₁w₁ : ‖α₁ • w j₁‖ = 1 := by rw [norm_smul, norm_scalarSign, hw₁, one_mul]
    have hsq := norm_sub_smul_sq_of_unit hα₁w₁ hw₂ (norm_scalarSign _) (α := α₂)
    have hre : RCLike.re (α₂ * ⟪α₁ • w j₁, w j₂⟫_𝕜) ≤ Matrix.welchMaxCoherence 𝕜 n := by
      calc RCLike.re (α₂ * ⟪α₁ • w j₁, w j₂⟫_𝕜)
          ≤ ‖α₂ * ⟪α₁ • w j₁, w j₂⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖⟪w j₁, w j₂⟫_𝕜‖ := by
            rw [norm_mul, inner_smul_left, norm_mul, RCLike.norm_conj,
              norm_scalarSign, norm_scalarSign, one_mul, one_mul]
        _ = Matrix.welchMaxCoherence 𝕜 n := hw.norm_inner_of_ne hne
    linarith [hsq, hre]
  have h8 : 8 * (1 - θ) = 1 - Matrix.welchMaxCoherence 𝕜 n := by dsimp [θ]; ring
  linarith [hupper, hlower, h8, hφ_lt]

/-- If probability measures `μs m → μ₀` weakly and `F` is closed with `μ₀ F = 0`, then
`(μs m F).toReal → 0`. -/
lemma tendsto_toReal_measure_zero_of_isClosed {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μs : ℕ → ProbabilityMeasure Ω} {μ₀ : ProbabilityMeasure Ω}
    (hlim : Tendsto μs atTop (𝓝 μ₀)) {F : Set Ω} (hF : IsClosed F)
    (h0 : (μ₀ : Measure Ω) F = 0) :
    Tendsto (fun m ↦ ((μs m : Measure Ω) F).toReal) atTop (𝓝 0) := by
  have hlimsup : atTop.limsup (fun m ↦ (μs m : Measure Ω) F) ≤ 0 :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF).trans_eq h0
  have htend_enn : Tendsto (fun m ↦ (μs m : Measure Ω) F) atTop (𝓝 0) :=
    tendsto_order.mpr ⟨fun _ ha ↦ absurd ha not_lt_bot,
      fun _ hb ↦ eventually_lt_of_limsup_lt (hlimsup.trans_lt hb)⟩
  simpa [Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn

/-- Weak limits of probability measures satisfying the integral tight-frame identity on the sphere
inherit the integral tight-frame identity. -/
lemma hasIntegralTightFrame_of_tendsto {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace (EuclideanUnitSphere 𝕜 n)]
    [BorelSpace (EuclideanUnitSphere 𝕜 n)]
    {μs : ℕ → ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1)}
    {μ₀ : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1)}
    (hlim : Tendsto μs atTop (𝓝 μ₀))
    (htf : ∀ m, HasIntegralTightFrame 𝕜 (μs m) (fun x ↦ √(n : ℝ) • x.1)) :
    HasIntegralTightFrame 𝕜 μ₀ (fun x ↦ √(n : ℝ) • x.1) := by
  let S := Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have _ : SecondCountableTopology (EuclideanSpace 𝕜 (Fin n)) :=
    (Module.finBasis ℝ (EuclideanSpace 𝕜 (Fin n))).equivFunL.toHomeomorph.secondCountableTopology
  let uS : S → EuclideanSpace 𝕜 (Fin n) := fun x ↦ √(n : ℝ) • x.1
  have huS_cont : Continuous uS := continuous_subtype_val.const_smul √(n : ℝ)
  rw [hasIntegralTightFrame_iff]
  intro x
  have hc : Continuous (fun y : S ↦ ⟪uS y, x⟫_𝕜 • uS y) :=
    (Continuous.inner (𝕜 := 𝕜) huS_cont (continuous_const (y := x))).smul huS_cont
  ext r
  let proj : EuclideanSpace 𝕜 (Fin n) →L[𝕜] 𝕜 := EuclideanSpace.proj r
  let f_bcf : BoundedContinuousFunction S 𝕜 :=
    BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ proj (⟪uS y, x⟫_𝕜 • uS y),
      proj.continuous.comp hc⟩
  have hf_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp hlim f_bcf
  have hval_m (m : ℕ) : (∫ y, f_bcf y ∂(μs m : Measure S)) = x r := by
    change ∫ y, proj (⟪uS y, x⟫_𝕜 • uS y) ∂(μs m : Measure S) = _
    rw [proj.integral_comp_comm (integrable_of_continuous_compact hc),
      hasIntegralTightFrame_iff.mp (htf m) x]; rfl
  have hval_0 : (∫ y, f_bcf y ∂(μ₀ : Measure S)) = (∫ y, ⟪uS y, x⟫_𝕜 • uS y ∂(μ₀ : Measure S)) r :=
    proj.integral_comp_comm (integrable_of_continuous_compact hc)
  have hconst : Tendsto (fun m ↦ ∫ y, f_bcf y ∂(μs m : Measure S)) atTop (𝓝 (x r)) := by
    simpa only [hval_m] using tendsto_const_nhds
  exact ((tendsto_nhds_unique hf_lim hconst).symm.trans hval_0).symm

end SphereFrameMeasureHelpers

end Papers.arxiv_2505_24526

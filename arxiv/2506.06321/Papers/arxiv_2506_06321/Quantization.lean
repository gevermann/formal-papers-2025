module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anju Anand, Emrah Akyol, "On the Interplay
   of Privacy, Persuasion and Quantization", arXiv:2506.06321 (v1),
   https://arxiv.org/abs/2506.06321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06321.Formulation
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# Strategic Quantization, Centroid Best Responses, and Gaussian Binary Benchmark

This module formalizes the finite-rate strategic quantization framework, extended-real full-line
threshold partitions, conditional-centroid best responses and their equivalence to `condExp` and
`mmseGiven`, the `ρ = 0` quantized encoder MSE decomposition, and the exact `M = 2` symmetric
Gaussian benchmark from Anju Anand and Emrah Akyol, *"On the Interplay of Privacy, Persuasion and
Quantization"* (`arXiv:2506.06321v1`), under standard Lean axioms.

## Main declarations

* **Parameterized threshold quantizers and omitted bins**:
  * `thresholdSliceInterval`, `thresholdQuantizerRegion`, `isOmittedQuantizerBin`,
    `thresholdSliceInterval_eq_empty_iff`, `disjoint_thresholdSliceInterval`,
    `disjoint_thresholdQuantizerRegion`, and `iUnion_thresholdSliceInterval`.
* **Extended-real full-line threshold partitions and measurable index map**:
  * `extendedSliceInterval`, `clampThresholds`, `extendedQuantizerRegion`,
    `extendedQuantizerIndex`, `extendedQuantizerIndex_eq_iff`,
    `measurable_extendedQuantizerIndex`, and `iUnion_extendedSliceInterval_eq_univ`.
* **Quantized distortions, encoder Lagrangian, and conditional-centroid best responses**:
  * `quantizedEncoderMSE`, `quantizedDecoderDistortion`, `quantizedEavesdropperDistortion`,
    `quantizedEncoderLagrangian`, `conditionalCentroid`, `optimalDecoderLevel`, and
    `optimalEavesdropperEstimate`.
  * `condExp_eq_conditionalCentroid_ae`, `condExp_sourceX_eq_optimalDecoderLevel_ae`,
    `condExp_sourceTheta_eq_optimalEavesdropperEstimate_ae`,
    `decoderDistortion_optimalDecoderLevel_le_measurable`,
    `eavesdropperDistortion_optimalEavesdropperEstimate_le_measurable`, and
    `mmseGiven_eq_quantizedDecoderDistortion`.
* **Uncorrelated quantized MSE identity and exact `M = 2` Gaussian benchmark**:
  * `encoderMSE_centeredBivariateGaussian_quantized_rho_zero`: Section IV decomposition
    `D_E = D_D + σ_X^2 r^2` for any measurable `θ`-independent quantizer at `ρ = 0`.
  * `symmetricBinaryThresholds`, `symmetricBinaryIndex`, `symmetricBinaryRegion`,
    `gaussianReal_zero_one_Ioi`, `gaussianReal_zero_one_Iic`,
    `setIntegral_Ioi_gaussianReal_zero_one`, `setIntegral_Iic_gaussianReal_zero_one`,
    `symmetricBinary_optimalDecoderLevel_zero`, `symmetricBinary_optimalDecoderLevel_one`,
    `symmetricBinary_quantizedDecoderDistortion` (`1 - 2 / π ∈ (0.3633, 0.3635)`), and
    `symmetricBinary_quantizedEncoderMSE` (`2 - 2 / π`).

## Source correspondence

* Section III-B, lines 211–237, and Figure 2 (`stqpic1.png`): finite-rate quantization regions
  `\mathcal{V}_{θ, m}` and threshold parameterization `q_{θ, m}`.
* Section III-B, Equations (1)–(3) (`eqn:DE`, `eqn:yval`, `eqn:thval`), lines 215–227: quantized
  encoder Lagrangian, decoder reconstruction centroids `y_m^*`, and eavesdropper bias centroids
  `\hat{θ}_m`.
* Section IV, lines 347–366: exact `M = 2` symmetric Gaussian Lloyd–Max benchmark (`0.3634`) and
  uncorrelated (`ρ = 0`) encoder MSE identity `D_E = D_D + \mathbb{E}\{\theta^2\}`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal ProbabilityTheory MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2506_06321

/-! ### Finite-Rate Parameterized Threshold Quantizers and Omitted Bins -/

section ThresholdQuantizers

variable {Ω : Type*} {M : ℕ}

/-- The `m`-th half-open slice interval `(q(θ, m), q(θ, m + 1)]` of a parameterized threshold
quantizer `q : ℝ → Fin (M + 1) → ℝ` at bias realization `θ : ℝ`. -/
def thresholdSliceInterval (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) : Set ℝ :=
  Set.Ioc (q θ m.castSucc) (q θ m.succ)

theorem thresholdSliceInterval_def (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    thresholdSliceInterval q θ m = Set.Ioc (q θ m.castSucc) (q θ m.succ) := by rfl

@[simp, grind =]
theorem mem_thresholdSliceInterval_iff (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) (x : ℝ) :
    x ∈ thresholdSliceInterval q θ m ↔ q θ m.castSucc < x ∧ x ≤ q θ m.succ := Iff.rfl

/-- Every threshold slice interval is a Borel measurable subset of `ℝ`. -/
theorem measurableSet_thresholdSliceInterval (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    MeasurableSet (thresholdSliceInterval q θ m) := measurableSet_Ioc

/-- The `m`-th quantization event `{ω | X(ω) ∈ (q(θ(ω), m), q(θ(ω), m + 1)]}` on a sample space
`Ω` equipped with state random variable `X : Ω → ℝ` and bias random variable `θ : Ω → ℝ`. -/
def thresholdQuantizerRegion (q : ℝ → Fin (M + 1) → ℝ) (X θ : Ω → ℝ) (m : Fin M) : Set Ω :=
  {ω | X ω ∈ thresholdSliceInterval q (θ ω) m}

theorem thresholdQuantizerRegion_def (q : ℝ → Fin (M + 1) → ℝ) (X θ : Ω → ℝ) (m : Fin M) :
    thresholdQuantizerRegion q X θ m = {ω | X ω ∈ thresholdSliceInterval q (θ ω) m} := by rfl

@[simp, grind =]
theorem mem_thresholdQuantizerRegion_iff (q : ℝ → Fin (M + 1) → ℝ) (X θ : Ω → ℝ) (m : Fin M)
    (ω : Ω) :
    ω ∈ thresholdQuantizerRegion q X θ m ↔
      q (θ ω) m.castSucc < X ω ∧ X ω ≤ q (θ ω) m.succ := Iff.rfl

/-- When the threshold schedule `q` does not depend on `θ` (`∀ θ, q θ = q₀`), the quantization
region `thresholdQuantizerRegion q X θ m` is the preimage
`X ⁻¹' Set.Ioc (q₀ m.castSucc) (q₀ m.succ)`. -/
theorem thresholdQuantizerRegion_of_theta_indep {q : ℝ → Fin (M + 1) → ℝ}
    {q₀ : Fin (M + 1) → ℝ} (hq : ∀ θ, q θ = q₀) (X θ : Ω → ℝ) (m : Fin M) :
    thresholdQuantizerRegion q X θ m = X ⁻¹' Set.Ioc (q₀ m.castSucc) (q₀ m.succ) := by
  ext ω; simp [thresholdQuantizerRegion, thresholdSliceInterval, hq (θ ω)]

/-- A quantization bin `m : Fin M` is omitted at bias realization `θ` when its upper decision
threshold does not exceed its lower decision threshold (`q(θ, m + 1) ≤ q(θ, m)`), so no state `x`
is mapped to message `m`. -/
def isOmittedQuantizerBin (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) : Prop :=
  q θ m.succ ≤ q θ m.castSucc

theorem isOmittedQuantizerBin_def (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    isOmittedQuantizerBin q θ m = (q θ m.succ ≤ q θ m.castSucc) := by rfl

@[simp, grind =]
theorem isOmittedQuantizerBin_iff (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    isOmittedQuantizerBin q θ m ↔ q θ m.succ ≤ q θ m.castSucc := Iff.rfl

/-- The slice interval `thresholdSliceInterval q θ m` is empty if and only if bin `m` is omitted
at `θ`. -/
@[simp]
theorem thresholdSliceInterval_eq_empty_iff (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    thresholdSliceInterval q θ m = ∅ ↔ isOmittedQuantizerBin q θ m := by
  rw [thresholdSliceInterval_def, Set.Ioc_eq_empty_iff, not_lt, isOmittedQuantizerBin_iff]

/-- The slice interval `thresholdSliceInterval q θ m` is nonempty if and only if
`q θ m.castSucc < q θ m.succ`. -/
theorem thresholdSliceInterval_nonempty_iff (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    (thresholdSliceInterval q θ m).Nonempty ↔ q θ m.castSucc < q θ m.succ := Set.nonempty_Ioc

/-- When consecutive decision thresholds coincide (`q θ m.castSucc = q θ m.succ`), the slice
interval `thresholdSliceInterval q θ m` is empty. -/
theorem thresholdSliceInterval_eq_empty_of_eq {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ} {m : Fin M}
    (h : q θ m.castSucc = q θ m.succ) : thresholdSliceInterval q θ m = ∅ := by
  rw [thresholdSliceInterval_eq_empty_iff, isOmittedQuantizerBin_iff, h]

/-- If bin `m` is omitted for every realization `θ(ω)`, then the quantization event
`thresholdQuantizerRegion q X θ m` is empty. -/
theorem thresholdQuantizerRegion_eq_empty_of_forall_omitted {q : ℝ → Fin (M + 1) → ℝ}
    (X θ : Ω → ℝ) {m : Fin M} (h : ∀ ω, isOmittedQuantizerBin q (θ ω) m) :
    thresholdQuantizerRegion q X θ m = ∅ := by
  ext ω
  simp only [thresholdQuantizerRegion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [(thresholdSliceInterval_eq_empty_iff q (θ ω) m).mpr (h ω)]
  exact Set.notMem_empty (X ω)

/-- For monotone decision thresholds `Monotone (q θ)`, any two slice intervals with `m₁ < m₂` are
disjoint. -/
theorem disjoint_thresholdSliceInterval_of_lt {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ}
    (hq : Monotone (q θ)) {m₁ m₂ : Fin M} (h : m₁ < m₂) :
    Disjoint (thresholdSliceInterval q θ m₁) (thresholdSliceInterval q θ m₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_thresholdSliceInterval_iff] at hx₁ hx₂
  have hq_le : q θ m₁.succ ≤ q θ m₂.castSucc := hq (Fin.succ_le_castSucc_iff.mpr h)
  linarith [hx₁.2, hx₂.1]

/-- For monotone decision thresholds `Monotone (q θ)`, distinct slice intervals `m₁ ≠ m₂` are
disjoint. -/
theorem disjoint_thresholdSliceInterval {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ}
    (hq : Monotone (q θ)) {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    Disjoint (thresholdSliceInterval q θ m₁) (thresholdSliceInterval q θ m₂) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact disjoint_thresholdSliceInterval_of_lt hq hlt
  · exact (disjoint_thresholdSliceInterval_of_lt hq hgt).symm

/-- For monotone decision thresholds `Monotone (q θ)`, the family of slice intervals
`thresholdSliceInterval q θ` is pairwise disjoint on `Set.univ`. -/
theorem pairwiseDisjoint_thresholdSliceInterval {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ}
    (hq : Monotone (q θ)) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (thresholdSliceInterval q θ) :=
  fun _ _ _ _ hne ↦ disjoint_thresholdSliceInterval hq hne

/-- If the decision thresholds `q (θ ω)` are monotone for every sample `ω : Ω`, then the two-
dimensional quantization regions `thresholdQuantizerRegion q X θ m` are pairwise disjoint for
distinct message indices `m₁ ≠ m₂`. -/
theorem disjoint_thresholdQuantizerRegion {q : ℝ → Fin (M + 1) → ℝ} {X θ : Ω → ℝ}
    (hq : ∀ ω, Monotone (q (θ ω))) {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    Disjoint (thresholdQuantizerRegion q X θ m₁) (thresholdQuantizerRegion q X θ m₂) := by
  rw [Set.disjoint_left]
  exact fun ω hω₁ hω₂ ↦ Set.disjoint_left.mp (disjoint_thresholdSliceInterval (hq ω) h) hω₁ hω₂

/-- For monotone decision thresholds `Monotone (q θ)`, the union of the `M` slice intervals
`thresholdSliceInterval q θ m` equals `Set.Ioc (q θ 0) (q θ (Fin.last M))`. -/
theorem iUnion_thresholdSliceInterval {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ} (hq : Monotone (q θ)) :
    (⋃ m : Fin M, thresholdSliceInterval q θ m) = Set.Ioc (q θ 0) (q θ (Fin.last M)) := by
  induction M with
  | zero => simp [Fin.last]
  | succ M ih =>
    have hsplit : (⋃ m : Fin (M + 1), thresholdSliceInterval q θ m) =
        (⋃ i : Fin M, thresholdSliceInterval q θ i.castSucc) ∪
          thresholdSliceInterval q θ (Fin.last M) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨m, hm⟩
        by_cases hlt : (m : ℕ) < M
        · refine Or.inl ⟨⟨m, hlt⟩, ?_⟩
          have hm_eq : (⟨m, hlt⟩ : Fin M).castSucc = m := Fin.ext rfl
          simpa [hm_eq] using hm
        · refine Or.inr ?_
          have hm_eq : m = Fin.last M := Fin.ext (by simp [Fin.last]; omega)
          simpa [hm_eq] using hm
      · rintro (⟨i, hi⟩ | hlast)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last M, hlast⟩
    rw [hsplit]
    have hq' : Monotone (fun k : Fin (M + 1) ↦ q θ k.castSucc) :=
      fun a b hab ↦ hq (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hprev := ih (q := fun t k ↦ q t k.castSucc) hq'
    have hcast : (⋃ i : Fin M, thresholdSliceInterval q θ i.castSucc) =
        ⋃ i : Fin M, thresholdSliceInterval (fun t k ↦ q t k.castSucc) θ i :=
      Set.iUnion_congr fun i ↦ by simp [thresholdSliceInterval]
    rw [hcast, hprev]
    simp only [Fin.castSucc_zero, thresholdSliceInterval, Fin.succ_last]
    exact Set.Ioc_union_Ioc_eq_Ioc (hq (Fin.zero_le _)) (hq (Fin.le_last _))

end ThresholdQuantizers

/-!
### Quantized Distortions, Encoder Lagrangian, and Equivalence with Global Objectives
-/

section QuantizedDistortions

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}

/-- Finite-rate quantized encoder persuasion MSE
`\sum_{m=1}^M \int_{\mathcal{V}_{:, m}} (X + θ - y_m)^2 dμ`. -/
noncomputable def quantizedEncoderMSE (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω)
    (y : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, ∫ ω in V m, (X ω + θ ω - y m) ^ 2 ∂μ

theorem quantizedEncoderMSE_def (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω) (y : Fin M → ℝ) :
    quantizedEncoderMSE μ X θ V y = ∑ m : Fin M, ∫ ω in V m, (X ω + θ ω - y m) ^ 2 ∂μ := by rfl

/-- Finite-rate quantized decoder estimation distortion
`\sum_{m=1}^M \int_{\mathcal{V}_{:, m}} (X - y_m)^2 dμ`. -/
noncomputable def quantizedDecoderDistortion (μ : Measure Ω) (X : Ω → ℝ) (V : Fin M → Set Ω)
    (y : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, ∫ ω in V m, (X ω - y m) ^ 2 ∂μ

theorem quantizedDecoderDistortion_def (μ : Measure Ω) (X : Ω → ℝ) (V : Fin M → Set Ω)
    (y : Fin M → ℝ) :
    quantizedDecoderDistortion μ X V y = ∑ m : Fin M, ∫ ω in V m, (X ω - y m) ^ 2 ∂μ := by rfl

/-- Finite-rate quantized eavesdropper estimation distortion
`\sum_{m=1}^M \int_{\mathcal{V}_{:, m}} (θ - \hat{θ}_m)^2 dμ`. -/
noncomputable def quantizedEavesdropperDistortion (μ : Measure Ω) (θ : Ω → ℝ) (V : Fin M → Set Ω)
    (θHat : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, ∫ ω in V m, (θ ω - θHat m) ^ 2 ∂μ

theorem quantizedEavesdropperDistortion_def (μ : Measure Ω) (θ : Ω → ℝ) (V : Fin M → Set Ω)
    (θHat : Fin M → ℝ) :
    quantizedEavesdropperDistortion μ θ V θHat =
      ∑ m : Fin M, ∫ ω in V m, (θ ω - θHat m) ^ 2 ∂μ := by rfl

/-- Finite-rate quantized encoder Lagrangian objective `D_E - λ D_θ`. -/
noncomputable def quantizedEncoderLagrangian (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω)
    (y θHat : Fin M → ℝ) (lam : ℝ) : ℝ :=
  quantizedEncoderMSE μ X θ V y - lam * quantizedEavesdropperDistortion μ θ V θHat

theorem quantizedEncoderLagrangian_def (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω)
    (y θHat : Fin M → ℝ) (lam : ℝ) :
    quantizedEncoderLagrangian μ X θ V y θHat lam =
      quantizedEncoderMSE μ X θ V y - lam * quantizedEavesdropperDistortion μ θ V θHat := by rfl

/-- Expansion of the quantized encoder Lagrangian as a difference of binwise set-integral sums,
pulling the multiplier `λ` inside the eavesdropper region integrals. -/
theorem quantizedEncoderLagrangian_eq_sub_sum (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω)
    (y θHat : Fin M → ℝ) (lam : ℝ) :
    quantizedEncoderLagrangian μ X θ V y θHat lam =
      (∑ m : Fin M, ∫ ω in V m, (X ω + θ ω - y m) ^ 2 ∂μ) -
        (∑ m : Fin M, ∫ ω in V m, lam * (θ ω - θHat m) ^ 2 ∂μ) := by
  unfold quantizedEncoderLagrangian quantizedEncoderMSE quantizedEavesdropperDistortion
  rw [Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ (integral_const_mul _ _).symm

/-- Expansion of the quantized encoder Lagrangian as a single sum of binwise Lagrangian
differences over `m : Fin M`. -/
theorem quantizedEncoderLagrangian_eq_sum_sub (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω)
    (y θHat : Fin M → ℝ) (lam : ℝ) :
    quantizedEncoderLagrangian μ X θ V y θHat lam =
      ∑ m : Fin M,
        ((∫ ω in V m, (X ω + θ ω - y m) ^ 2 ∂μ) -
          (∫ ω in V m, lam * (θ ω - θHat m) ^ 2 ∂μ)) := by
  rw [quantizedEncoderLagrangian_eq_sub_sum, ← Finset.sum_sub_distrib]

/-- The quantized encoder persuasion MSE is always non-negative. -/
theorem quantizedEncoderMSE_nonneg (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω)
    (y : Fin M → ℝ) : 0 ≤ quantizedEncoderMSE μ X θ V y :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- The quantized decoder distortion is always non-negative. -/
theorem quantizedDecoderDistortion_nonneg (μ : Measure Ω) (X : Ω → ℝ) (V : Fin M → Set Ω)
    (y : Fin M → ℝ) : 0 ≤ quantizedDecoderDistortion μ X V y :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- The quantized eavesdropper distortion is always non-negative. -/
theorem quantizedEavesdropperDistortion_nonneg (μ : Measure Ω) (θ : Ω → ℝ) (V : Fin M → Set Ω)
    (θHat : Fin M → ℝ) : 0 ≤ quantizedEavesdropperDistortion μ θ V θHat :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem quantizedEncoderLagrangian_zero (μ : Measure Ω) (X θ : Ω → ℝ) (V : Fin M → Set Ω)
    (y θHat : Fin M → ℝ) :
    quantizedEncoderLagrangian μ X θ V y θHat 0 = quantizedEncoderMSE μ X θ V y := by
  simp [quantizedEncoderLagrangian]

@[simp]
theorem quantizedEncoderMSE_zero_theta (μ : Measure Ω) (X : Ω → ℝ) (V : Fin M → Set Ω)
    (y : Fin M → ℝ) :
    quantizedEncoderMSE μ X (fun _ ↦ 0) V y = quantizedDecoderDistortion μ X V y := by
  simp [quantizedEncoderMSE, quantizedDecoderDistortion]

/-- For fixed quantization regions and reconstruction levels, the quantized encoder Lagrangian
is antitone in the privacy weight `λ`. -/
theorem quantizedEncoderLagrangian_antitone_lam {μ : Measure Ω} {X θ : Ω → ℝ}
    {V : Fin M → Set Ω} {y θHat : Fin M → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    quantizedEncoderLagrangian μ X θ V y θHat lam₂ ≤
      quantizedEncoderLagrangian μ X θ V y θHat lam₁ := by
  unfold quantizedEncoderLagrangian
  linarith [mul_le_mul_of_nonneg_right hlam (quantizedEavesdropperDistortion_nonneg μ θ V θHat)]

/-- Any omitted slice bin `m` (`isOmittedQuantizerBin q θ m`) contributes zero to any integral
over `thresholdSliceInterval q θ m`. -/
theorem setIntegral_thresholdSliceInterval_eq_zero_of_isOmittedQuantizerBin
    (μ_X : Measure ℝ) {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ} {m : Fin M}
    (h : isOmittedQuantizerBin q θ m) (f : ℝ → ℝ) :
    ∫ x in thresholdSliceInterval q θ m, f x ∂μ_X = 0 := by
  rw [(thresholdSliceInterval_eq_empty_iff q θ m).mpr h, setIntegral_empty]

/-- If a quantization region `V m` has measure zero, its contribution to any set integral is
zero. -/
theorem setIntegral_region_eq_zero_of_measure_zero {μ : Measure Ω} {S : Set Ω}
    (hS : μ S = 0) (f : Ω → ℝ) : ∫ ω in S, f ω ∂μ = 0 :=
  setIntegral_measure_zero f hS

private theorem sum_setIntegral_preimage_singleton {μ : Measure Ω} {idx : Ω → Fin M}
    {V : Fin M → Set Ω} (hV : ∀ m, V m = idx ⁻¹' {m}) (hMeas : ∀ m, MeasurableSet (V m))
    {F : Ω → ℝ} (hF : Integrable F μ) :
    (∑ m : Fin M, ∫ ω in V m, F ω ∂μ) = ∫ ω, F ω ∂μ := by
  have hind : ∀ m : Fin M, (∫ ω in V m, F ω ∂μ) = ∫ ω, (V m).indicator F ω ∂μ :=
    fun m ↦ (integral_indicator (hMeas m)).symm
  have hsum_int : ∀ s : Finset (Fin M),
      Integrable (fun ω ↦ ∑ m ∈ s, (V m).indicator F ω) μ ∧
        (∑ m ∈ s, ∫ ω, (V m).indicator F ω ∂μ) = ∫ ω, (∑ m ∈ s, (V m).indicator F ω) ∂μ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      have ha_int : Integrable ((V a).indicator F) μ := hF.indicator (hMeas a)
      exact ⟨ha_int.add ih.1, by rw [ih.2, ← integral_add ha_int ih.1]⟩
  simp_rw [hind, (hsum_int Finset.univ).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpt : ∀ m : Fin M, (V m).indicator F ω = if idx ω = m then F ω else 0 := fun m ↦ by
    classical rw [hV m, Set.indicator_apply]; simp
  simp [hpt]

/-- When the quantization regions `V m = idx ⁻¹' {m}` are the measurable fibers of an encoder
index map `idx : Ω → Fin M`, the bin-summed `quantizedDecoderDistortion` coincides with the
global `decoderDistortion` of `Y(ω) = y(idx(ω))`. -/
theorem quantizedDecoderDistortion_eq_decoderDistortion {μ : Measure Ω} {X : Ω → ℝ}
    {idx : Ω → Fin M} {V : Fin M → Set Ω} {y : Fin M → ℝ}
    (hV : ∀ m, V m = idx ⁻¹' {m}) (hMeas : ∀ m, MeasurableSet (V m))
    (hInt : Integrable (fun ω ↦ (X ω - y (idx ω)) ^ 2) μ) :
    quantizedDecoderDistortion μ X V y = decoderDistortion μ X (fun ω ↦ y (idx ω)) := by
  rw [quantizedDecoderDistortion_def, decoderDistortion_def,
    ← sum_setIntegral_preimage_singleton hV hMeas hInt]
  refine Finset.sum_congr rfl fun m _ ↦ setIntegral_congr_fun (hMeas m) fun ω hω ↦ ?_
  rw [hV m, Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω]

/-- When the quantization regions `V m = idx ⁻¹' {m}` are the measurable fibers of an encoder
index map `idx : Ω → Fin M`, the bin-summed `quantizedEavesdropperDistortion` coincides with the
global `eavesdropperDistortion` of `θ̂(ω) = θHat(idx(ω))`. -/
theorem quantizedEavesdropperDistortion_eq_eavesdropperDistortion {μ : Measure Ω} {θ : Ω → ℝ}
    {idx : Ω → Fin M} {V : Fin M → Set Ω} {θHat : Fin M → ℝ}
    (hV : ∀ m, V m = idx ⁻¹' {m}) (hMeas : ∀ m, MeasurableSet (V m))
    (hInt : Integrable (fun ω ↦ (θ ω - θHat (idx ω)) ^ 2) μ) :
    quantizedEavesdropperDistortion μ θ V θHat =
      eavesdropperDistortion μ θ (fun ω ↦ θHat (idx ω)) := by
  rw [quantizedEavesdropperDistortion_def, eavesdropperDistortion_def,
    ← sum_setIntegral_preimage_singleton hV hMeas hInt]
  refine Finset.sum_congr rfl fun m _ ↦ setIntegral_congr_fun (hMeas m) fun ω hω ↦ ?_
  rw [hV m, Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω]

/-- When the quantization regions `V m = idx ⁻¹' {m}` are the measurable fibers of an encoder
index map `idx : Ω → Fin M`, the bin-summed `quantizedEncoderMSE` coincides with the global
`encoderMSE` of `Y(ω) = y(idx(ω))`. -/
theorem quantizedEncoderMSE_eq_encoderMSE {μ : Measure Ω} {X θ : Ω → ℝ}
    {idx : Ω → Fin M} {V : Fin M → Set Ω} {y : Fin M → ℝ}
    (hV : ∀ m, V m = idx ⁻¹' {m}) (hMeas : ∀ m, MeasurableSet (V m))
    (hInt : Integrable (fun ω ↦ (X ω + θ ω - y (idx ω)) ^ 2) μ) :
    quantizedEncoderMSE μ X θ V y = encoderMSE μ X θ (fun ω ↦ y (idx ω)) := by
  rw [quantizedEncoderMSE_def, encoderMSE_def,
    ← sum_setIntegral_preimage_singleton hV hMeas hInt]
  refine Finset.sum_congr rfl fun m _ ↦ setIntegral_congr_fun (hMeas m) fun ω hω ↦ ?_
  rw [hV m, Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω]

/-- When the quantization regions `V m = idx ⁻¹' {m}` are the measurable fibers of an encoder
index map `idx : Ω → Fin M`, the bin-summed `quantizedEncoderLagrangian` coincides with the
global `encoderLagrangian` of `Y(ω) = y(idx(ω))` and `θ̂(ω) = θHat(idx(ω))`. -/
theorem quantizedEncoderLagrangian_eq_encoderLagrangian {μ : Measure Ω} {X θ : Ω → ℝ}
    {idx : Ω → Fin M} {V : Fin M → Set Ω} {y θHat : Fin M → ℝ} (lam : ℝ)
    (hV : ∀ m, V m = idx ⁻¹' {m}) (hMeas : ∀ m, MeasurableSet (V m))
    (hIntE : Integrable (fun ω ↦ (X ω + θ ω - y (idx ω)) ^ 2) μ)
    (hIntTheta : Integrable (fun ω ↦ (θ ω - θHat (idx ω)) ^ 2) μ) :
    quantizedEncoderLagrangian μ X θ V y θHat lam =
      encoderLagrangian μ X θ (fun ω ↦ y (idx ω)) (fun ω ↦ θHat (idx ω)) lam := by
  rw [quantizedEncoderLagrangian_def, encoderLagrangian_def,
    quantizedEncoderMSE_eq_encoderMSE hV hMeas hIntE,
    quantizedEavesdropperDistortion_eq_eavesdropperDistortion hV hMeas hIntTheta]

end QuantizedDistortions

/-!
### Decoder and Eavesdropper MMSE Centroid Optimality
-/

section CentroidOptimality

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}

/-- The conditional expectation centroid `(\int_S f dμ) / μ.real S` of a random variable
`f : Ω → ℝ` over a region `S : Set Ω`. -/
noncomputable def conditionalCentroid (μ : Measure Ω) (f : Ω → ℝ) (S : Set Ω) : ℝ :=
  (∫ ω in S, f ω ∂μ) / μ.real S

theorem conditionalCentroid_def (μ : Measure Ω) (f : Ω → ℝ) (S : Set Ω) :
    conditionalCentroid μ f S = (∫ ω in S, f ω ∂μ) / μ.real S := by rfl

/-- The decoder's MMSE best-response reconstruction level
`y_m^* = (\int_{\mathcal{V}_{:, m}} X dμ) / μ(\mathcal{V}_{:, m})` for message bin `m : Fin M`. -/
noncomputable def optimalDecoderLevel (μ : Measure Ω) (X : Ω → ℝ) (V : Fin M → Set Ω)
    (m : Fin M) : ℝ := (∫ ω in V m, X ω ∂μ) / μ.real (V m)

theorem optimalDecoderLevel_def (μ : Measure Ω) (X : Ω → ℝ) (V : Fin M → Set Ω) (m : Fin M) :
    optimalDecoderLevel μ X V m = (∫ ω in V m, X ω ∂μ) / μ.real (V m) := by rfl

@[simp, grind =]
theorem optimalDecoderLevel_apply (μ : Measure Ω) (X : Ω → ℝ) (V : Fin M → Set Ω) (m : Fin M) :
    optimalDecoderLevel μ X V m = (∫ ω in V m, X ω ∂μ) / μ.real (V m) := by rfl

theorem optimalDecoderLevel_eq_conditionalCentroid (μ : Measure Ω) (X : Ω → ℝ)
    (V : Fin M → Set Ω) (m : Fin M) :
    optimalDecoderLevel μ X V m = conditionalCentroid μ X (V m) := by rfl

/-- The eavesdropper's MMSE best-response bias estimate
`\hat{θ}_m^* = (\int_{\mathcal{V}_{:, m}} θ dμ) / μ(\mathcal{V}_{:, m})` for message bin
`m : Fin M`. -/
noncomputable def optimalEavesdropperEstimate (μ : Measure Ω) (θ : Ω → ℝ) (V : Fin M → Set Ω)
    (m : Fin M) : ℝ := (∫ ω in V m, θ ω ∂μ) / μ.real (V m)

theorem optimalEavesdropperEstimate_def (μ : Measure Ω) (θ : Ω → ℝ) (V : Fin M → Set Ω)
    (m : Fin M) : optimalEavesdropperEstimate μ θ V m = (∫ ω in V m, θ ω ∂μ) / μ.real (V m) := by
  rfl

@[simp, grind =]
theorem optimalEavesdropperEstimate_apply (μ : Measure Ω) (θ : Ω → ℝ) (V : Fin M → Set Ω)
    (m : Fin M) : optimalEavesdropperEstimate μ θ V m = (∫ ω in V m, θ ω ∂μ) / μ.real (V m) := by
  rfl

theorem optimalEavesdropperEstimate_eq_conditionalCentroid (μ : Measure Ω) (θ : Ω → ℝ)
    (V : Fin M → Set Ω) (m : Fin M) :
    optimalEavesdropperEstimate μ θ V m = conditionalCentroid μ θ (V m) := by rfl

/-- On any region `S` of a finite measure `μ`, the integral of `f - conditionalCentroid μ f S`
over `S` vanishes. -/
theorem setIntegral_sub_conditionalCentroid_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (S : Set Ω) (hf : IntegrableOn f S μ) :
    ∫ ω in S, (f ω - conditionalCentroid μ f S) ∂μ = 0 := by
  rw [integral_sub hf (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul]
  by_cases hS : μ.real S = 0
  · have hμS : μ S = 0 := (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hS
    rw [setIntegral_measure_zero f hμS, hS, zero_mul, sub_self]
  · rw [conditionalCentroid_def, mul_div_cancel₀ _ hS, sub_self]

/-- Bias-variance (Huygens-Steiner) decomposition on a region `S : Set Ω` under a finite measure:
`\int_S (f(ω) - c)^2 dμ = \int_S (f(ω) - \bar{f}_S)^2 dμ + μ(S) (c - \bar{f}_S)^2`,
where `\bar{f}_S = conditionalCentroid μ f S`. This holds unconditionally for every region `S`
(including null or omitted regions with `μ.real S = 0`). -/
theorem setIntegral_sq_sub_eq_centroid_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (S : Set Ω) (hf : MemLp f 2 (μ.restrict S)) (c : ℝ) :
    (∫ ω in S, (f ω - c) ^ 2 ∂μ) =
      (∫ ω in S, (f ω - conditionalCentroid μ f S) ^ 2 ∂μ) +
        μ.real S * (c - conditionalCentroid μ f S) ^ 2 := by
  set mS := conditionalCentroid μ f S
  have h_diff : MemLp (fun ω ↦ f ω - mS) 2 (μ.restrict S) := hf.sub (memLp_const mS)
  have hint_sq : Integrable (fun ω ↦ (f ω - mS) ^ 2) (μ.restrict S) := h_diff.integrable_sq
  have hint_f : IntegrableOn f S μ := hf.integrable one_le_two
  have hint_sub : Integrable (fun ω ↦ f ω - mS) (μ.restrict S) := h_diff.integrable one_le_two
  have hint_lin : Integrable (fun ω ↦ (2 * (c - mS)) * (f ω - mS)) (μ.restrict S) :=
    hint_sub.const_mul (2 * (c - mS))
  have hint_diff2 :
      Integrable (fun ω ↦ (f ω - mS) ^ 2 - (2 * (c - mS)) * (f ω - mS)) (μ.restrict S) :=
    hint_sq.sub hint_lin
  have hint_const : Integrable (fun _ : Ω ↦ (c - mS) ^ 2) (μ.restrict S) :=
    integrableOn_const (by simp)
  have hpt : (fun ω ↦ (f ω - c) ^ 2) =
      fun ω ↦ ((f ω - mS) ^ 2 - (2 * (c - mS)) * (f ω - mS)) + (c - mS) ^ 2 := by ext ω; ring
  rw [hpt, integral_add hint_diff2 hint_const, integral_sub hint_sq hint_lin, integral_const_mul,
    setIntegral_sub_conditionalCentroid_eq_zero S hint_f, mul_zero, sub_zero, setIntegral_const,
    smul_eq_mul]

/-- The conditional centroid `conditionalCentroid μ f S` minimizes the second-moment error
`\int_S (f(ω) - c)^2 dμ` over all real constants `c : ℝ`. -/
theorem setIntegral_sq_sub_conditionalCentroid_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (S : Set Ω) (hf : MemLp f 2 (μ.restrict S)) (c : ℝ) :
    (∫ ω in S, (f ω - conditionalCentroid μ f S) ^ 2 ∂μ) ≤ ∫ ω in S, (f ω - c) ^ 2 ∂μ := by
  rw [setIntegral_sq_sub_eq_centroid_add S hf c]
  have hnonneg : 0 ≤ μ.real S * (c - conditionalCentroid μ f S) ^ 2 :=
    mul_nonneg measureReal_nonneg (sq_nonneg _)
  linarith

/-- Binwise bias-variance identity for the decoder on quantization region `V m`:
`\int_{V_m} (X - y_m)^2 dμ = \int_{V_m} (X - y_m^*)^2 dμ + μ(V_m) (y_m - y_m^*)^2`. -/
theorem setIntegral_decoder_sq_eq_optimalDecoderLevel_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (V : Fin M → Set Ω) (y : Fin M → ℝ) (m : Fin M) :
    (∫ ω in V m, (X ω - y m) ^ 2 ∂μ) =
      (∫ ω in V m, (X ω - optimalDecoderLevel μ X V m) ^ 2 ∂μ) +
        μ.real (V m) * (y m - optimalDecoderLevel μ X V m) ^ 2 :=
  setIntegral_sq_sub_eq_centroid_add (V m) (hX.restrict (V m)) (y m)

/-- Binwise MMSE optimality of `optimalDecoderLevel` on quantization region `V m`. -/
theorem setIntegral_optimalDecoderLevel_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (V : Fin M → Set Ω) (y : Fin M → ℝ) (m : Fin M) :
    (∫ ω in V m, (X ω - optimalDecoderLevel μ X V m) ^ 2 ∂μ) ≤ ∫ ω in V m, (X ω - y m) ^ 2 ∂μ :=
  setIntegral_sq_sub_conditionalCentroid_le (V m) (hX.restrict (V m)) (y m)

/-- Exact bias-variance decomposition of the total quantized decoder distortion around the
optimal centroid vector `optimalDecoderLevel μ X V`. -/
theorem quantizedDecoderDistortion_eq_optimalDecoderLevel_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (V : Fin M → Set Ω) (y : Fin M → ℝ) :
    quantizedDecoderDistortion μ X V y =
      quantizedDecoderDistortion μ X V (optimalDecoderLevel μ X V) +
        ∑ m : Fin M, μ.real (V m) * (y m - optimalDecoderLevel μ X V m) ^ 2 := by
  unfold quantizedDecoderDistortion; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ setIntegral_decoder_sq_eq_optimalDecoderLevel_add hX V y m

/-- The conditional centroid levels `optimalDecoderLevel μ X V` globally minimize the quantized
decoder distortion over all reconstruction vectors `y : Fin M → ℝ`. -/
theorem quantizedDecoderDistortion_optimalDecoderLevel_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (V : Fin M → Set Ω) (y : Fin M → ℝ) :
    quantizedDecoderDistortion μ X V (optimalDecoderLevel μ X V) ≤
      quantizedDecoderDistortion μ X V y := by
  rw [quantizedDecoderDistortion_eq_optimalDecoderLevel_add hX V y]
  have hsum : 0 ≤ ∑ m : Fin M, μ.real (V m) * (y m - optimalDecoderLevel μ X V m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  linarith

/-- When every quantization region has strictly positive probability mass (`∀ m, 0 < μ.real (V m)`),
a reconstruction vector `y` achieves the minimum quantized decoder distortion if and only if
`y = optimalDecoderLevel μ X V`. -/
theorem quantizedDecoderDistortion_eq_optimalDecoderLevel_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {V : Fin M → Set Ω} (hV : ∀ m, 0 < μ.real (V m))
    (y : Fin M → ℝ) :
    quantizedDecoderDistortion μ X V y =
      quantizedDecoderDistortion μ X V (optimalDecoderLevel μ X V) ↔
        y = optimalDecoderLevel μ X V := by
  rw [quantizedDecoderDistortion_eq_optimalDecoderLevel_add hX V y, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))]
  refine ⟨fun h ↦ funext fun m ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (h m (Finset.mem_univ m)) with hμ | hsq
    · linarith [hV m]
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl m _; simp

/-- Binwise bias-variance identity for the eavesdropper on quantization region `V m`:
`\int_{V_m} (θ - \hat{θ}_m)^2 dμ` equals
`\int_{V_m} (θ - \hat{θ}_m^*)^2 dμ + μ(V_m) (\hat{θ}_m - \hat{θ}_m^*)^2`. -/
theorem setIntegral_eavesdropper_sq_eq_optimalEavesdropperEstimate_add {μ : Measure Ω}
    [IsFiniteMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (V : Fin M → Set Ω)
    (θHat : Fin M → ℝ) (m : Fin M) :
    (∫ ω in V m, (θ ω - θHat m) ^ 2 ∂μ) =
      (∫ ω in V m, (θ ω - optimalEavesdropperEstimate μ θ V m) ^ 2 ∂μ) +
        μ.real (V m) * (θHat m - optimalEavesdropperEstimate μ θ V m) ^ 2 :=
  setIntegral_sq_sub_eq_centroid_add (V m) (hθ.restrict (V m)) (θHat m)

/-- Binwise MMSE optimality of `optimalEavesdropperEstimate` on quantization region `V m`. -/
theorem setIntegral_optimalEavesdropperEstimate_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (V : Fin M → Set Ω) (θHat : Fin M → ℝ) (m : Fin M) :
    (∫ ω in V m, (θ ω - optimalEavesdropperEstimate μ θ V m) ^ 2 ∂μ) ≤
      ∫ ω in V m, (θ ω - θHat m) ^ 2 ∂μ :=
  setIntegral_sq_sub_conditionalCentroid_le (V m) (hθ.restrict (V m)) (θHat m)

/-- Exact bias-variance decomposition of the total quantized eavesdropper distortion around the
optimal centroid vector `optimalEavesdropperEstimate μ θ V`. -/
theorem quantizedEavesdropperDistortion_eq_optimalEavesdropperEstimate_add {μ : Measure Ω}
    [IsFiniteMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (V : Fin M → Set Ω)
    (θHat : Fin M → ℝ) :
    quantizedEavesdropperDistortion μ θ V θHat =
      quantizedEavesdropperDistortion μ θ V (optimalEavesdropperEstimate μ θ V) +
        ∑ m : Fin M, μ.real (V m) * (θHat m - optimalEavesdropperEstimate μ θ V m) ^ 2 := by
  unfold quantizedEavesdropperDistortion; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦
    setIntegral_eavesdropper_sq_eq_optimalEavesdropperEstimate_add hθ V θHat m

/-- The conditional centroid estimates `optimalEavesdropperEstimate μ θ V` globally minimize the
quantized eavesdropper distortion over all estimate vectors `θHat : Fin M → ℝ`. -/
theorem quantizedEavesdropperDistortion_optimalEavesdropperEstimate_le {μ : Measure Ω}
    [IsFiniteMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (V : Fin M → Set Ω)
    (θHat : Fin M → ℝ) :
    quantizedEavesdropperDistortion μ θ V (optimalEavesdropperEstimate μ θ V) ≤
      quantizedEavesdropperDistortion μ θ V θHat := by
  rw [quantizedEavesdropperDistortion_eq_optimalEavesdropperEstimate_add hθ V θHat]
  have hsum :
      0 ≤ ∑ m : Fin M, μ.real (V m) * (θHat m - optimalEavesdropperEstimate μ θ V m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  linarith

/-- When every quantization region has strictly positive probability mass (`∀ m, 0 < μ.real (V m)`),
an estimate vector `θHat` achieves the minimum quantized eavesdropper distortion if and only if
`θHat = optimalEavesdropperEstimate μ θ V`. -/
theorem quantizedEavesdropperDistortion_eq_optimalEavesdropperEstimate_iff {μ : Measure Ω}
    [IsFiniteMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) {V : Fin M → Set Ω}
    (hV : ∀ m, 0 < μ.real (V m)) (θHat : Fin M → ℝ) :
    quantizedEavesdropperDistortion μ θ V θHat =
      quantizedEavesdropperDistortion μ θ V (optimalEavesdropperEstimate μ θ V) ↔
        θHat = optimalEavesdropperEstimate μ θ V := by
  rw [quantizedEavesdropperDistortion_eq_optimalEavesdropperEstimate_add hθ V θHat, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))]
  refine ⟨fun h ↦ funext fun m ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (h m (Finset.mem_univ m)) with hμ | hsq
    · linarith [hV m]
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl m _; simp

end CentroidOptimality

/-!
### Extended-Real Full-Line Threshold Partitions and Measurable Index Map
-/

section ExtendedThresholdPartitions

variable {Ω : Type*} {M : ℕ}

/-- The `m`-th extended-real slice interval `{x : ℝ | q(θ, m) < x ≤ q(θ, m + 1)}` for a
threshold schedule `q : ℝ → Fin (M + 1) → EReal`, allowing `⊥ = -∞` and `⊤ = +∞` endpoints. -/
def extendedSliceInterval (q : ℝ → Fin (M + 1) → EReal) (θ : ℝ) (m : Fin M) : Set ℝ :=
  {x : ℝ | q θ m.castSucc < (x : EReal) ∧ (x : EReal) ≤ q θ m.succ}

theorem extendedSliceInterval_def (q : ℝ → Fin (M + 1) → EReal) (θ : ℝ) (m : Fin M) :
    extendedSliceInterval q θ m =
      {x : ℝ | q θ m.castSucc < (x : EReal) ∧ (x : EReal) ≤ q θ m.succ} := by rfl

@[simp, grind =]
theorem mem_extendedSliceInterval_iff (q : ℝ → Fin (M + 1) → EReal) (θ : ℝ) (m : Fin M)
    (x : ℝ) :
    x ∈ extendedSliceInterval q θ m ↔
      q θ m.castSucc < (x : EReal) ∧ (x : EReal) ≤ q θ m.succ := Iff.rfl

/-- Every extended slice interval `extendedSliceInterval q θ m` is Borel measurable in `ℝ`. -/
theorem measurableSet_extendedSliceInterval (q : ℝ → Fin (M + 1) → EReal) (θ : ℝ) (m : Fin M) :
    MeasurableSet (extendedSliceInterval q θ m) := by
  have hcoe : Measurable (fun x : ℝ ↦ (x : EReal)) := continuous_coe_real_ereal.measurable
  exact (hcoe measurableSet_Ioi).inter (hcoe measurableSet_Iic)

/-- Lift a finite real threshold schedule `q : ℝ → Fin (M + 1) → ℝ` to an extended-real full-line
partition by clamping endpoint `0 ↦ ⊥` (`-∞`) and endpoint `Fin.last M ↦ ⊤` (`+∞`) while
preserving interior thresholds `k ↦ (q θ k : EReal)`. -/
noncomputable def clampThresholds (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (k : Fin (M + 1)) : EReal :=
  if k = 0 then ⊥ else if k = Fin.last M then ⊤ else (q θ k : EReal)

theorem clampThresholds_def (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (k : Fin (M + 1)) :
    clampThresholds q θ k =
      if k = 0 then ⊥ else if k = Fin.last M then ⊤ else (q θ k : EReal) := by rfl

@[simp, grind =]
theorem clampThresholds_apply (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (k : Fin (M + 1)) :
    clampThresholds q θ k =
      if k = 0 then ⊥ else if k = Fin.last M then ⊤ else (q θ k : EReal) := by rfl

theorem clampThresholds_zero (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) :
    clampThresholds q θ 0 = ⊥ := by simp [clampThresholds]

theorem clampThresholds_last [NeZero M] (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) :
    clampThresholds q θ (Fin.last M) = ⊤ := by
  have hne : Fin.last M ≠ (0 : Fin (M + 1)) := fun h ↦
    NeZero.ne M (by simpa [Fin.ext_iff] using h)
  simp [clampThresholds, hne]

theorem clampThresholds_interior {q : ℝ → Fin (M + 1) → ℝ} (θ : ℝ) {k : Fin (M + 1)}
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last M) :
    clampThresholds q θ k = (q θ k : EReal) := by
  simp [clampThresholds, hk0, hkl]

/-- Clamping preserves monotonicity of the threshold schedule. -/
theorem monotone_clampThresholds {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ} (hq : Monotone (q θ)) :
    Monotone (clampThresholds q θ) := by
  intro a b hab
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0
    · subst hb0; exact absurd (le_antisymm hab (Fin.zero_le a)) ha0
    · by_cases hbl : b = Fin.last M
      · have hbn : clampThresholds q θ b = ⊤ := by
          rw [clampThresholds_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hb0),
            ite_eq_left_iff.mpr (fun h ↦ absurd hbl h)]
        rw [hbn]; exact le_top
      · by_cases hal : a = Fin.last M
        · exact absurd (le_antisymm (Fin.le_last b) (hal ▸ hab)) hbl
        · rw [clampThresholds_interior θ ha0 hal, clampThresholds_interior θ hb0 hbl]
          exact EReal.coe_le_coe_iff.mpr (hq hab)

/-- On strictly interior bins (`0 < m.1`, `m.succ < Fin.last M`), clamped extended intervals
equal `thresholdSliceInterval q θ m`. -/
theorem extendedSliceInterval_of_lt_last {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ} {m : Fin M}
    (hm0 : 0 < (m : ℕ)) (hml : m.succ < Fin.last M) :
    extendedSliceInterval (clampThresholds q) θ m = thresholdSliceInterval q θ m := by
  have hcast0 : m.castSucc ≠ 0 := fun h ↦ by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero] at h; omega
  ext x
  simp only [mem_extendedSliceInterval_iff, mem_thresholdSliceInterval_iff,
    clampThresholds_interior θ hcast0 (ne_of_lt m.castSucc_lt_last),
    clampThresholds_interior θ (Fin.succ_ne_zero m) (ne_of_lt hml),
    EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]

/-- The first clamped extended slice interval `m = 0` (when `1 < M`) is `Set.Iic (q θ 1)`. -/
theorem extendedSliceInterval_clampThresholds_zero {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ}
    (hM : 1 < M) :
    extendedSliceInterval (clampThresholds q) θ ⟨0, Nat.zero_lt_of_lt hM⟩ =
      Set.Iic (q θ ⟨1, Nat.lt_succ_of_lt hM⟩) := by
  have hsuccl : (⟨0, Nat.zero_lt_of_lt hM⟩ : Fin M).succ ≠ Fin.last M := fun h ↦ by
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_last] at h; omega
  ext x
  rw [mem_extendedSliceInterval_iff,
    show (⟨0, Nat.zero_lt_of_lt hM⟩ : Fin M).castSucc = 0 from rfl,
    clampThresholds_zero, clampThresholds_interior θ (Fin.succ_ne_zero _) hsuccl]
  simp [EReal.bot_lt_coe]

/-- The last clamped extended slice interval `m = ⟨M - 1, _⟩` (when `1 < M`) is
`Set.Ioi (q θ ⟨M - 1, _⟩)`. -/
theorem extendedSliceInterval_clampThresholds_last {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ}
    (hM : 1 < M) :
    extendedSliceInterval (clampThresholds q) θ
        ⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt hM) Nat.one_pos⟩ =
      Set.Ioi (q θ ⟨M - 1, Nat.lt_succ_of_lt
        (Nat.sub_lt (Nat.zero_lt_of_lt hM) Nat.one_pos)⟩) := by
  let _ : NeZero M := ⟨by omega⟩
  let m : Fin M := ⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt hM) Nat.one_pos⟩
  have hcast0 : m.castSucc ≠ 0 := by simp [m, Fin.ext_iff]; omega
  have hsuccl : m.succ = Fin.last M := by ext; simp [m]; omega
  ext x
  rw [mem_extendedSliceInterval_iff,
    clampThresholds_interior θ hcast0 (ne_of_lt m.castSucc_lt_last),
    hsuccl, clampThresholds_last]
  simp [m, Fin.castSucc]

/-- The `m`-th extended quantization event `{ω | X(ω) ∈ extendedSliceInterval q (θ ω) m}`. -/
def extendedQuantizerRegion (q : ℝ → Fin (M + 1) → EReal) (X θ : Ω → ℝ) (m : Fin M) : Set Ω :=
  {ω | X ω ∈ extendedSliceInterval q (θ ω) m}

theorem extendedQuantizerRegion_def (q : ℝ → Fin (M + 1) → EReal) (X θ : Ω → ℝ) (m : Fin M) :
    extendedQuantizerRegion q X θ m = {ω | X ω ∈ extendedSliceInterval q (θ ω) m} := by rfl

@[simp, grind =]
theorem mem_extendedQuantizerRegion_iff (q : ℝ → Fin (M + 1) → EReal) (X θ : Ω → ℝ) (m : Fin M)
    (ω : Ω) :
    ω ∈ extendedQuantizerRegion q X θ m ↔
      q (θ ω) m.castSucc < (X ω : EReal) ∧ (X ω : EReal) ≤ q (θ ω) m.succ := Iff.rfl

/-- Measurability of the extended quantization region when `X`, `θ`, and each threshold
coordinate `t ↦ q t k` are measurable. -/
theorem measurableSet_extendedQuantizerRegion [MeasurableSpace Ω]
    {q : ℝ → Fin (M + 1) → EReal} {X θ : Ω → ℝ} (hX : Measurable X) (hθ : Measurable θ)
    (hq : ∀ k, Measurable (fun t ↦ q t k)) (m : Fin M) :
    MeasurableSet (extendedQuantizerRegion q X θ m) := by
  have hXE : Measurable (fun ω ↦ (X ω : EReal)) := continuous_coe_real_ereal.measurable.comp hX
  exact (measurableSet_lt ((hq m.castSucc).comp hθ) hXE).inter
    (measurableSet_le hXE ((hq m.succ).comp hθ))

/-- For monotone extended thresholds `Monotone (q θ)`, intervals with `m₁ < m₂` are disjoint. -/
theorem disjoint_extendedSliceInterval_of_lt {q : ℝ → Fin (M + 1) → EReal} {θ : ℝ}
    (hq : Monotone (q θ)) {m₁ m₂ : Fin M} (h : m₁ < m₂) :
    Disjoint (extendedSliceInterval q θ m₁) (extendedSliceInterval q θ m₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_extendedSliceInterval_iff] at hx₁ hx₂
  exact not_le_of_gt hx₂.1 (hx₁.2.trans (hq (Fin.succ_le_castSucc_iff.mpr h)))

/-- For monotone extended thresholds `Monotone (q θ)`, distinct extended slice intervals
`m₁ ≠ m₂` are disjoint. -/
theorem disjoint_extendedSliceInterval {q : ℝ → Fin (M + 1) → EReal} {θ : ℝ}
    (hq : Monotone (q θ)) {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    Disjoint (extendedSliceInterval q θ m₁) (extendedSliceInterval q θ m₂) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact disjoint_extendedSliceInterval_of_lt hq hlt
  · exact (disjoint_extendedSliceInterval_of_lt hq hgt).symm

/-- For monotone extended thresholds, `extendedSliceInterval q θ` is pairwise disjoint. -/
theorem pairwiseDisjoint_extendedSliceInterval {q : ℝ → Fin (M + 1) → EReal} {θ : ℝ}
    (hq : Monotone (q θ)) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (extendedSliceInterval q θ) :=
  fun _ _ _ _ hne ↦ disjoint_extendedSliceInterval hq hne

/-- If `Monotone (q (θ ω))` everywhere, extended quantization regions are disjoint. -/
theorem disjoint_extendedQuantizerRegion {q : ℝ → Fin (M + 1) → EReal} {X θ : Ω → ℝ}
    (hq : ∀ ω, Monotone (q (θ ω))) {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    Disjoint (extendedQuantizerRegion q X θ m₁) (extendedQuantizerRegion q X θ m₂) :=
  Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦
    Set.disjoint_left.mp (disjoint_extendedSliceInterval (hq ω) h) hω₁ hω₂

/-- For monotone extended thresholds `Monotone (q θ)`, the union of `extendedSliceInterval q θ m`
over `m : Fin M` is `{x : ℝ | q θ 0 < (x : EReal) ∧ (x : EReal) ≤ q θ (Fin.last M)}`. -/
theorem iUnion_extendedSliceInterval {q : ℝ → Fin (M + 1) → EReal} {θ : ℝ}
    (hq : Monotone (q θ)) :
    (⋃ m : Fin M, extendedSliceInterval q θ m) =
      {x : ℝ | q θ 0 < (x : EReal) ∧ (x : EReal) ≤ q θ (Fin.last M)} := by
  induction M with
  | zero => ext x; simp [Fin.last]
  | succ M ih =>
    have hsplit : (⋃ m : Fin (M + 1), extendedSliceInterval q θ m) =
        (⋃ i : Fin M, extendedSliceInterval q θ i.castSucc) ∪
          extendedSliceInterval q θ (Fin.last M) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨m, hm⟩
        by_cases hlt : (m : ℕ) < M
        · exact Or.inl ⟨⟨m, hlt⟩, by simpa [Fin.castSucc] using hm⟩
        · exact Or.inr (by
            simpa [show m = Fin.last M from Fin.ext (by simp [Fin.last]; omega)] using hm)
      · rintro (⟨i, hi⟩ | hlast)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last M, hlast⟩
    have hprev := ih (q := fun t k ↦ q t k.castSucc)
      (fun a b hab ↦ hq (Fin.castSucc_le_castSucc_iff.mpr hab))
    have hcast : (⋃ i : Fin M, extendedSliceInterval q θ i.castSucc) =
        ⋃ i : Fin M, extendedSliceInterval (fun t k ↦ q t k.castSucc) θ i :=
      Set.iUnion_congr fun i ↦ by simp [extendedSliceInterval]
    rw [hsplit, hcast, hprev]; ext x
    simp only [Fin.castSucc_zero, Set.mem_union, Set.mem_ofPred_eq, mem_extendedSliceInterval_iff,
      Fin.succ_last]
    have h0 : q θ 0 ≤ q θ (Fin.last M).castSucc := hq (Fin.zero_le _)
    have hl : q θ (Fin.last M).castSucc ≤ q θ (Fin.last (M + 1)) := hq (Fin.le_last _)
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ (le_or_gt (x : EReal) (q θ (Fin.last M).castSucc)).elim
      (fun hle ↦ Or.inl ⟨h1, hle⟩) (fun hgt ↦ Or.inr ⟨hgt, h2⟩)⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hl⟩
    · exact ⟨lt_of_le_of_lt h0 h1, h2⟩

/-- When `Monotone (q θ)`, `q θ 0 = ⊥`, and `q θ (Fin.last M) = ⊤`, the extended slice intervals
cover all of `ℝ`. -/
theorem iUnion_extendedSliceInterval_eq_univ {q : ℝ → Fin (M + 1) → EReal} {θ : ℝ}
    (hq : Monotone (q θ)) (hbot : q θ 0 = ⊥) (htop : q θ (Fin.last M) = ⊤) :
    (⋃ m : Fin M, extendedSliceInterval q θ m) = Set.univ := by
  rw [iUnion_extendedSliceInterval hq, hbot, htop]; ext x; simp [EReal.bot_lt_coe]

/-- Measurable encoder index map returning the first bin `m : Fin M` with
`(X ω : EReal) ≤ q (θ ω) m.succ` (defaulting to `0`). -/
noncomputable def extendedQuantizerIndex [NeZero M] (q : ℝ → Fin (M + 1) → EReal)
    (X θ : Ω → ℝ) (ω : Ω) : Fin M :=
  Fin.foldr M (fun m acc ↦ if (X ω : EReal) ≤ q (θ ω) m.succ then m else acc)
    ⟨0, NeZero.pos M⟩

theorem extendedQuantizerIndex_def [NeZero M] (q : ℝ → Fin (M + 1) → EReal) (X θ : Ω → ℝ)
    (ω : Ω) :
    extendedQuantizerIndex q X θ ω =
      Fin.foldr M (fun m acc ↦ if (X ω : EReal) ≤ q (θ ω) m.succ then m else acc)
        ⟨0, NeZero.pos M⟩ := by rfl

private theorem fin_foldr_ite_eq {n : ℕ} {β : Type*} (P : Fin n → Prop) [DecidablePred P]
    (g : Fin n → β) (init : β) (m₀ : Fin n) (hm₀ : P m₀) (hmin : ∀ k < m₀, ¬ P k) :
    Fin.foldr n (fun m acc ↦ if P m then g m else acc) init = g m₀ := by
  induction n with
  | zero => exact Fin.elim0 m₀
  | succ n ih =>
    rw [Fin.foldr_succ]
    by_cases h0 : P 0
    · have hm₀_eq : m₀ = 0 := by by_contra hne; exact hmin 0 (Fin.pos_of_ne_zero hne) h0
      subst hm₀_eq; simp [h0]
    · obtain ⟨j, rfl⟩ :=
        Fin.eq_succ_of_ne_zero (ne_of_gt (Fin.pos_of_ne_zero fun h ↦ h0 (h ▸ hm₀)))
      simp only [h0, ↓reduceIte]
      exact ih (fun k ↦ P k.succ) (fun k ↦ g k.succ) j hm₀
        (fun k hk ↦ hmin k.succ (Fin.succ_lt_succ_iff.mpr hk))

/-- For a valid monotone full-line threshold partition at `θ ω`, `extendedQuantizerIndex q X θ ω`
equals `m` if and only if `ω ∈ extendedQuantizerRegion q X θ m`. -/
theorem extendedQuantizerIndex_eq_iff [NeZero M] {q : ℝ → Fin (M + 1) → EReal} {X θ : Ω → ℝ}
    {ω : Ω} (hq : Monotone (q (θ ω))) (hbot : q (θ ω) 0 = ⊥)
    (htop : q (θ ω) (Fin.last M) = ⊤) (m : Fin M) :
    extendedQuantizerIndex q X θ ω = m ↔ ω ∈ extendedQuantizerRegion q X θ m := by
  have hmem : ∀ m' : Fin M, ω ∈ extendedQuantizerRegion q X θ m' →
      extendedQuantizerIndex q X θ ω = m' := fun m' hm' ↦ by
    rw [mem_extendedQuantizerRegion_iff] at hm'; rw [extendedQuantizerIndex_def]
    refine fin_foldr_ite_eq (fun k : Fin M ↦ (X ω : EReal) ≤ q (θ ω) k.succ) id
      ⟨0, NeZero.pos M⟩ m' hm'.2 fun k hk ↦ ?_
    exact not_le_of_gt (lt_of_le_of_lt (hq (Fin.succ_le_castSucc_iff.mpr hk)) hm'.1)
  refine ⟨fun hidx ↦ ?_, hmem m⟩
  have huniv : X ω ∈ ⋃ m' : Fin M, extendedSliceInterval q (θ ω) m' := by
    rw [iUnion_extendedSliceInterval_eq_univ hq hbot htop]; exact Set.mem_univ _
  rcases Set.mem_iUnion.mp huniv with ⟨m', hm'⟩
  rw [← hidx, hmem m' hm']; exact hm'

private theorem measurable_fin_foldr_ite {n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P : Fin n → α → Prop) [∀ m, DecidablePred (P m)]
    (hP : ∀ m, MeasurableSet {a | P m a}) (g : Fin n → β) (init : α → β)
    (hinit : Measurable init) :
    Measurable fun a ↦ Fin.foldr n (fun m acc ↦ if P m a then g m else acc) (init a) := by
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    simp_rw [Fin.foldr_succ]
    exact Measurable.ite (hP 0) measurable_const
      (ih (fun m ↦ P m.succ) (fun m ↦ hP m.succ) (fun m ↦ g m.succ))

/-- Measurability of `extendedQuantizerIndex q X θ` when `X`, `θ`, and each threshold coordinate
`t ↦ q t k` are measurable. -/
theorem measurable_extendedQuantizerIndex [MeasurableSpace Ω] [NeZero M]
    {q : ℝ → Fin (M + 1) → EReal} {X θ : Ω → ℝ} (hX : Measurable X) (hθ : Measurable θ)
    (hq : ∀ k, Measurable (fun t ↦ q t k)) :
    Measurable (extendedQuantizerIndex q X θ) := by
  have hXE : Measurable (fun ω ↦ (X ω : EReal)) := continuous_coe_real_ereal.measurable.comp hX
  exact measurable_fin_foldr_ite (fun m ω ↦ (X ω : EReal) ≤ q (θ ω) m.succ)
    (fun m ↦ measurableSet_le hXE ((hq m.succ).comp hθ)) id
    (fun _ ↦ ⟨0, NeZero.pos M⟩) measurable_const

/-- Any `θ`-independent extended threshold schedule factors measurably through `X` alone. -/
theorem extendedQuantizerIndex_of_theta_indep [NeZero M] {q : ℝ → Fin (M + 1) → EReal}
    {q₀ : Fin (M + 1) → EReal} (hq : ∀ t, q t = q₀) (X θ : Ω → ℝ) :
    ∃ idxX : ℝ → Fin M,
      Measurable idxX ∧ extendedQuantizerIndex q X θ = idxX ∘ X := by
  let idxX : ℝ → Fin M := fun x ↦
    Fin.foldr M (fun m acc ↦ if (x : EReal) ≤ q₀ m.succ then m else acc) ⟨0, NeZero.pos M⟩
  refine ⟨idxX, ?_, funext fun ω ↦ by simp [extendedQuantizerIndex, idxX, hq (θ ω)]⟩
  have hxE : Measurable (fun x : ℝ ↦ (x : EReal)) := continuous_coe_real_ereal.measurable
  exact measurable_fin_foldr_ite (fun m (x : ℝ) ↦ (x : EReal) ≤ q₀ m.succ)
    (fun m ↦ measurableSet_le hxE measurable_const) id
    (fun _ ↦ ⟨0, NeZero.pos M⟩) measurable_const

end ExtendedThresholdPartitions

/-!
### Conditional Expectation, `mmseGiven`, and Unrestricted Measurable Variational Optimality
-/

section ConditionalExpectationAndMMSE

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}

private lemma memLp_comp_finite {μ : Measure Ω} [IsFiniteMeasure μ]
    {idx : Ω → Fin M} (hidx : Measurable idx) (φ : Fin M → ℝ) :
    MemLp (fun ω ↦ φ (idx ω)) 2 μ := by
  refine MemLp.of_bound ((Measurable.of_discrete.comp hidx).aestronglyMeasurable)
    (∑ m : Fin M, ‖φ m‖) (ae_of_all μ fun ω ↦ ?_)
  exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (φ m)) (Finset.mem_univ (idx ω))

private lemma aestronglyMeasurable_comp_comap {μ : Measure Ω} {idx : Ω → Fin M} (φ : Fin M → ℝ) :
    AEStronglyMeasurable[MeasurableSpace.comap idx inferInstance] (fun ω ↦ φ (idx ω)) μ :=
  (Measurable.of_discrete.comp (comap_measurable idx)).stronglyMeasurable.aestronglyMeasurable

/-- Conditional expectation `μ[f | σ(idx)]` with respect to a measurable finite-alphabet encoder
index map `idx : Ω → Fin M` equals the binwise conditional centroid almost everywhere. -/
theorem condExp_eq_conditionalCentroid_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {idx : Ω → Fin M} (hidx : Measurable idx) {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.comap idx inferInstance] =ᵐ[μ]
      fun ω ↦ conditionalCentroid μ f (idx ⁻¹' {idx ω}) := by
  classical
  let V : Fin M → Set Ω := fun m ↦ idx ⁻¹' {m}
  let g : Ω → ℝ := fun ω ↦ conditionalCentroid μ f (V (idx ω))
  let _ : IsFiniteMeasure (μ.trim hidx.comap_le) := isFiniteMeasure_trim hidx.comap_le
  have hg_int : Integrable g μ :=
    (memLp_comp_finite hidx (fun k ↦ conditionalCentroid μ f (V k))).integrable one_le_two
  have hg_aesm : AEStronglyMeasurable[MeasurableSpace.comap idx inferInstance] g μ :=
    aestronglyMeasurable_comp_comap (fun k ↦ conditionalCentroid μ f (V k))
  have hg_eq : ∀ s : Set Ω,
      @MeasurableSet Ω (MeasurableSpace.comap idx inferInstance) s → μ s < ∞ →
      ∫ ω in s, g ω ∂μ = ∫ ω in s, f ω ∂μ := by
    intro s hs _
    obtain ⟨S, -, rfl⟩ := (MeasurableSpace.measurableSet_comap (f := idx)).mp hs
    let T : Finset (Fin M) := S.toFinset
    have hpre : idx ⁻¹' S = ⋃ k ∈ T, V k := by ext ω; simp [T, V]
    have hVmeas : ∀ k ∈ T, MeasurableSet (V k) := fun k _ ↦ hidx (measurableSet_singleton k)
    have hVdisj : Set.Pairwise (T : Set (Fin M)) (fun i j ↦ Disjoint (V i) (V j)) :=
      fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hij (hω₁.symm.trans hω₂)
    rw [hpre, integral_biUnion_finset T hVmeas hVdisj (fun k _ ↦ hg_int.integrableOn),
      integral_biUnion_finset T hVmeas hVdisj (fun k _ ↦ hf.integrableOn)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcon : ∫ ω in V k, g ω ∂μ = ∫ ω in V k, conditionalCentroid μ f (V k) ∂μ :=
      setIntegral_congr_fun (hidx (measurableSet_singleton k)) fun ω (hω : idx ω = k) ↦ by
        simp [g, hω]
    rw [hcon, setIntegral_const, smul_eq_mul]
    by_cases hVk : μ.real (V k) = 0
    · rw [hVk, zero_mul,
        setIntegral_measure_zero f ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hVk)]
    · rw [conditionalCentroid_def, mul_div_cancel₀ _ hVk]
  exact (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hidx.comap_le hf
    (fun s _ _ ↦ hg_int.integrableOn) hg_eq hg_aesm).symm

/-- Conditional expectation `μ[X | σ(idx)]` equals `ω ↦ optimalDecoderLevel μ X V (idx ω)`
almost everywhere whenever `V m = idx ⁻¹' {m}`. -/
theorem condExp_sourceX_eq_optimalDecoderLevel_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {idx : Ω → Fin M} (hidx : Measurable idx) {V : Fin M → Set Ω}
    (hV : ∀ m, V m = idx ⁻¹' {m}) {X : Ω → ℝ} (hX : Integrable X μ) :
    μ[X | MeasurableSpace.comap idx inferInstance] =ᵐ[μ]
      fun ω ↦ optimalDecoderLevel μ X V (idx ω) :=
  (condExp_eq_conditionalCentroid_ae hidx hX).mono fun ω hω ↦ by
    dsimp only; rw [optimalDecoderLevel_eq_conditionalCentroid, hV (idx ω)]; exact hω

/-- Conditional expectation `μ[θ | σ(idx)]` equals
`ω ↦ optimalEavesdropperEstimate μ θ V (idx ω)` almost everywhere whenever `V m = idx ⁻¹' {m}`. -/
theorem condExp_sourceTheta_eq_optimalEavesdropperEstimate_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {idx : Ω → Fin M} (hidx : Measurable idx) {V : Fin M → Set Ω}
    (hV : ∀ m, V m = idx ⁻¹' {m}) {θ : Ω → ℝ} (hθ : Integrable θ μ) :
    μ[θ | MeasurableSpace.comap idx inferInstance] =ᵐ[μ]
      fun ω ↦ optimalEavesdropperEstimate μ θ V (idx ω) :=
  (condExp_eq_conditionalCentroid_ae hidx hθ).mono fun ω hω ↦ by
    dsimp only; rw [optimalEavesdropperEstimate_eq_conditionalCentroid, hV (idx ω)]; exact hω

private lemma integral_sub_est_le_measurable {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {idx : Ω → Fin M} (hidx : Measurable idx)
    (est : Fin M → ℝ) (hce : μ[Z | MeasurableSpace.comap idx inferInstance] =ᵐ[μ]
      fun ω ↦ est (idx ω)) (φ : Fin M → ℝ) :
    (∫ ω, (Z ω - est (idx ω)) ^ 2 ∂μ) ≤ ∫ ω, (Z ω - φ (idx ω)) ^ 2 ∂μ := by
  have heq : ∫ ω, (Z ω - μ[Z | MeasurableSpace.comap idx inferInstance] ω) ^ 2 ∂μ =
      ∫ ω, (Z ω - est (idx ω)) ^ 2 ∂μ :=
    integral_congr_ae (hce.mono fun ω h ↦ by dsimp only; rw [h])
  rw [← heq]
  exact ProbabilityTheory.integral_sub_condExp_sq_le hidx.comap_le hZ
    (aestronglyMeasurable_comp_comap φ) (memLp_comp_finite hidx φ)

private lemma integral_sub_est_eq_iff_measurable {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {idx : Ω → Fin M} (hidx : Measurable idx)
    (est : Fin M → ℝ) (hce : μ[Z | MeasurableSpace.comap idx inferInstance] =ᵐ[μ]
      fun ω ↦ est (idx ω)) (φ : Fin M → ℝ) :
    (∫ ω, (Z ω - φ (idx ω)) ^ 2 ∂μ) = (∫ ω, (Z ω - est (idx ω)) ^ 2 ∂μ) ↔
      (fun ω ↦ φ (idx ω)) =ᵐ[μ] fun ω ↦ est (idx ω) := by
  have heq : ∫ ω, (Z ω - μ[Z | MeasurableSpace.comap idx inferInstance] ω) ^ 2 ∂μ =
      ∫ ω, (Z ω - est (idx ω)) ^ 2 ∂μ :=
    integral_congr_ae (hce.mono fun ω h ↦ by dsimp only; rw [h])
  rw [← heq, ProbabilityTheory.integral_sub_sq_eq_condExp_iff hidx.comap_le hZ
    (aestronglyMeasurable_comp_comap φ) (memLp_comp_finite hidx φ)]
  exact ⟨fun h ↦ h.trans hce, fun h ↦ h.trans hce.symm⟩

/-- Unrestricted variational decoder optimality over all Borel functions `φ : Fin M → ℝ`. -/
theorem decoderDistortion_optimalDecoderLevel_le_measurable {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {idx : Ω → Fin M} (hidx : Measurable idx)
    {V : Fin M → Set Ω} (hV : ∀ m, V m = idx ⁻¹' {m}) (φ : Fin M → ℝ) :
    decoderDistortion μ X (fun ω ↦ optimalDecoderLevel μ X V (idx ω)) ≤
      decoderDistortion μ X (fun ω ↦ φ (idx ω)) := by
  simp only [decoderDistortion_def]
  exact integral_sub_est_le_measurable hX hidx _
    (condExp_sourceX_eq_optimalDecoderLevel_ae hidx hV (hX.integrable one_le_two)) φ

/-- Almost-everywhere uniqueness of the measurable decoder best response over `φ : Fin M → ℝ`. -/
theorem decoderDistortion_eq_optimalDecoderLevel_iff_measurable {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {idx : Ω → Fin M}
    (hidx : Measurable idx) {V : Fin M → Set Ω} (hV : ∀ m, V m = idx ⁻¹' {m})
    (φ : Fin M → ℝ) :
    decoderDistortion μ X (fun ω ↦ φ (idx ω)) =
      decoderDistortion μ X (fun ω ↦ optimalDecoderLevel μ X V (idx ω)) ↔
        (fun ω ↦ φ (idx ω)) =ᵐ[μ] fun ω ↦ optimalDecoderLevel μ X V (idx ω) := by
  simp only [decoderDistortion_def]
  exact integral_sub_est_eq_iff_measurable hX hidx _
    (condExp_sourceX_eq_optimalDecoderLevel_ae hidx hV (hX.integrable one_le_two)) φ

/-- Unrestricted variational eavesdropper optimality over all Borel functions `γ : Fin M → ℝ`. -/
theorem eavesdropperDistortion_optimalEavesdropperEstimate_le_measurable {μ : Measure Ω}
    [IsFiniteMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) {idx : Ω → Fin M}
    (hidx : Measurable idx) {V : Fin M → Set Ω} (hV : ∀ m, V m = idx ⁻¹' {m})
    (γ : Fin M → ℝ) :
    eavesdropperDistortion μ θ (fun ω ↦ optimalEavesdropperEstimate μ θ V (idx ω)) ≤
      eavesdropperDistortion μ θ (fun ω ↦ γ (idx ω)) := by
  simp only [eavesdropperDistortion_def]
  exact integral_sub_est_le_measurable hθ hidx _
    (condExp_sourceTheta_eq_optimalEavesdropperEstimate_ae hidx hV (hθ.integrable one_le_two)) γ

/-- Almost-everywhere uniqueness of the measurable eavesdropper best response over
`γ : Fin M → ℝ`. -/
theorem eavesdropperDistortion_eq_optimalEavesdropperEstimate_iff_measurable {μ : Measure Ω}
    [IsFiniteMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) {idx : Ω → Fin M}
    (hidx : Measurable idx) {V : Fin M → Set Ω} (hV : ∀ m, V m = idx ⁻¹' {m})
    (γ : Fin M → ℝ) :
    eavesdropperDistortion μ θ (fun ω ↦ γ (idx ω)) =
      eavesdropperDistortion μ θ (fun ω ↦ optimalEavesdropperEstimate μ θ V (idx ω)) ↔
        (fun ω ↦ γ (idx ω)) =ᵐ[μ] fun ω ↦ optimalEavesdropperEstimate μ θ V (idx ω) := by
  simp only [eavesdropperDistortion_def]
  exact integral_sub_est_eq_iff_measurable hθ hidx _
    (condExp_sourceTheta_eq_optimalEavesdropperEstimate_ae hidx hV (hθ.integrable one_le_two)) γ

private noncomputable def realToEuclidOne : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))

private lemma norm_realToEuclidOne_sq (x : ℝ) : ‖realToEuclidOne x‖ ^ 2 = x ^ 2 := by
  rw [realToEuclidOne, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    show ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 by simp [PiLp.norm_sq_eq_of_L2],
    mul_one]

private lemma realToEuclidOne_apply (x : ℝ) :
    realToEuclidOne x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by ext i; simp [realToEuclidOne]

private lemma mmseGiven_eq_integral_sub_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {idx : Ω → Fin M} (est : Fin M → ℝ)
    (hce : μ[Z | MeasurableSpace.comap idx inferInstance] =ᵐ[μ] fun ω ↦ est (idx ω)) :
    ProbabilityTheory.mmseGiven μ (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Z ω)) idx =
      ∫ ω, (Z ω - est (idx ω)) ^ 2 ∂μ := by
  have hZ1 : (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Z ω)) = realToEuclidOne ∘ Z := by
    ext ω i; simp [realToEuclidOne_apply]
  have hcomm := realToEuclidOne.comp_condExp_comm (m := MeasurableSpace.comap idx inferInstance)
    (hZ.integrable one_le_two)
  rw [ProbabilityTheory.mmseGiven_def, ProbabilityTheory.mmse_def]
  simp only [Nat.cast_one, div_one, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hcomm, hce] with ω hω₁ hω₂
  have hce2 : μ[fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Z ω) |
      MeasurableSpace.comap idx inferInstance] ω =
      realToEuclidOne (μ[Z | MeasurableSpace.comap idx inferInstance] ω) := by
    rw [hZ1]; exact hω₁.symm
  rw [hce2, ← realToEuclidOne_apply (Z ω), hω₂, ← map_sub, norm_realToEuclidOne_sq]

/-- Exact equivalence between `ProbabilityTheory.mmseGiven` for a scalar state `X` given `idx`
and `quantizedDecoderDistortion` at the optimal centroids. -/
theorem mmseGiven_eq_quantizedDecoderDistortion {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {idx : Ω → Fin M} (hidx : Measurable idx)
    {V : Fin M → Set Ω} (hV : ∀ m, V m = idx ⁻¹' {m}) :
    ProbabilityTheory.mmseGiven μ (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ X ω)) idx =
      quantizedDecoderDistortion μ X V (optimalDecoderLevel μ X V) := by
  rw [mmseGiven_eq_integral_sub_sq hX (optimalDecoderLevel μ X V)
    (condExp_sourceX_eq_optimalDecoderLevel_ae hidx hV (hX.integrable one_le_two)),
    ← decoderDistortion_def, ← quantizedDecoderDistortion_eq_decoderDistortion hV
      (fun m ↦ hV m ▸ hidx (measurableSet_singleton m))
      ((hX.sub (memLp_comp_finite hidx _)).integrable_sq)]

/-- Exact equivalence between `ProbabilityTheory.mmseGiven` for the private bias `θ` given `idx`
and `quantizedEavesdropperDistortion` at the optimal eavesdropper centroid estimates. -/
theorem mmseGiven_eq_quantizedEavesdropperDistortion {μ : Measure Ω} [IsFiniteMeasure μ]
    {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) {idx : Ω → Fin M} (hidx : Measurable idx)
    {V : Fin M → Set Ω} (hV : ∀ m, V m = idx ⁻¹' {m}) :
    ProbabilityTheory.mmseGiven μ (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ θ ω)) idx =
      quantizedEavesdropperDistortion μ θ V (optimalEavesdropperEstimate μ θ V) := by
  rw [mmseGiven_eq_integral_sub_sq hθ (optimalEavesdropperEstimate μ θ V)
    (condExp_sourceTheta_eq_optimalEavesdropperEstimate_ae hidx hV (hθ.integrable one_le_two)),
    ← eavesdropperDistortion_def, ← quantizedEavesdropperDistortion_eq_eavesdropperDistortion hV
      (fun m ↦ hV m ▸ hidx (measurableSet_singleton m))
      ((hθ.sub (memLp_comp_finite hidx _)).integrable_sq)]

end ConditionalExpectationAndMMSE

/-!
### Section IV Quantized Orthogonal MSE Identity at `ρ = 0`
-/

section QuantizedOrthogonalMSE

/-- Section IV quantized MSE identity (line 362): for uncorrelated jointly Gaussian `(X, θ)`
(`ρ = 0`), any `θ`-independent measurable finite-rate quantizer `idx = idxX ∘ sourceX` satisfies
`D_E = D_D + σ_X^2 * r^2`. -/
theorem encoderMSE_centeredBivariateGaussian_quantized_rho_zero {M : ℕ} (σ_X r : ℝ)
    {idx : EuclideanSpace ℝ (Fin 2) → Fin M} {idxX : ℝ → Fin M}
    (hidx : idx = idxX ∘ sourceX) (hidxX : Measurable idxX) (y : Fin M → ℝ) :
    encoderMSE (centeredBivariateGaussianMeasure σ_X r 0) sourceX sourceTheta
        (fun ω ↦ y (idx ω)) =
      decoderDistortion (centeredBivariateGaussianMeasure σ_X r 0) sourceX
        (fun ω ↦ y (idx ω)) + σ_X ^ 2 * r ^ 2 := by
  let μ := centeredBivariateGaussianMeasure σ_X r 0
  have hidx_meas : Measurable idx := hidx.symm ▸ hidxX.comp measurable_sourceX
  have hindep : IndepFun sourceTheta (fun ω ↦ sourceX ω - y (idx ω)) μ := by
    rw [show (fun ω ↦ sourceX ω - y (idx ω)) = (fun x : ℝ ↦ x - y (idxX x)) ∘ sourceX from
      funext fun ω ↦ by simp [hidx]]
    exact (indepFun_sourceX_sourceTheta_centered_of_rho_zero σ_X r).symm.comp
      measurable_id (measurable_id.sub (Measurable.of_discrete.comp hidxX))
  have horth : ∫ ω, sourceTheta ω * (sourceX ω - y (idx ω)) ∂μ = 0 := by
    change μ[sourceTheta * fun ω ↦ sourceX ω - y (idx ω)] = 0
    rw [ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hindep
      measurable_sourceTheta.aestronglyMeasurable
      (measurable_sourceX.sub (Measurable.of_discrete.comp hidx_meas)).aestronglyMeasurable,
      show μ[sourceTheta] = ∫ ω, sourceTheta ω ∂μ from rfl,
      integral_sourceTheta σ_X r 0, zero_mul]
  exact encoderMSE_centeredBivariateGaussian_eq_of_orthog (by norm_num) (by norm_num)
    (memLp_comp_finite hidx_meas y) horth

end QuantizedOrthogonalMSE

/-!
### Exact `M = 2` Symmetric Gaussian Lloyd–Max Benchmark
-/

section BinaryGaussianBenchmark

/-- Symmetric 1-bit (`M = 2`) full-line threshold schedule partitioning `ℝ` at `0`. -/
noncomputable def symmetricBinaryThresholds : ℝ → Fin 3 → EReal :=
  fun _ k ↦ match k with | ⟨0, _⟩ => ⊥ | ⟨1, _⟩ => (0 : EReal) | ⟨2, _⟩ => ⊤

theorem symmetricBinaryThresholds_def (θ : ℝ) (k : Fin 3) :
    symmetricBinaryThresholds θ k =
      match k with | ⟨0, _⟩ => ⊥ | ⟨1, _⟩ => (0 : EReal) | ⟨2, _⟩ => ⊤ := by rfl

@[simp, grind =]
theorem symmetricBinaryThresholds_apply (θ : ℝ) (k : Fin 3) :
    symmetricBinaryThresholds θ k =
      match k with | ⟨0, _⟩ => ⊥ | ⟨1, _⟩ => (0 : EReal) | ⟨2, _⟩ => ⊤ := by rfl

theorem monotone_symmetricBinaryThresholds (θ : ℝ) : Monotone (symmetricBinaryThresholds θ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [symmetricBinaryThresholds]

/-- Measurable 1-bit (`M = 2`) symmetric sign quantizer index map on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def symmetricBinaryIndex : EuclideanSpace ℝ (Fin 2) → Fin 2 :=
  extendedQuantizerIndex symmetricBinaryThresholds sourceX sourceTheta

theorem symmetricBinaryIndex_def :
    symmetricBinaryIndex =
      extendedQuantizerIndex symmetricBinaryThresholds sourceX sourceTheta := by rfl

/-- Measurable 1-bit quantization bin region `V₂ m = symmetricBinaryIndex ⁻¹' {m}`. -/
noncomputable def symmetricBinaryRegion (m : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  symmetricBinaryIndex ⁻¹' {m}

theorem symmetricBinaryRegion_def (m : Fin 2) :
    symmetricBinaryRegion m = symmetricBinaryIndex ⁻¹' {m} := by rfl

@[fun_prop]
theorem measurable_symmetricBinaryIndex : Measurable symmetricBinaryIndex :=
  measurable_extendedQuantizerIndex measurable_sourceX measurable_sourceTheta
    (fun _ ↦ measurable_const)

theorem symmetricBinaryRegion_zero_eq :
    symmetricBinaryRegion 0 = sourceX ⁻¹' Set.Iic (0 : ℝ) := by
  ext ω
  rw [symmetricBinaryRegion_def, Set.mem_preimage, Set.mem_singleton_iff,
    symmetricBinaryIndex_def,
    extendedQuantizerIndex_eq_iff (monotone_symmetricBinaryThresholds (sourceTheta ω)) rfl rfl 0]
  simp [symmetricBinaryThresholds, EReal.bot_lt_coe]

theorem symmetricBinaryRegion_one_eq :
    symmetricBinaryRegion 1 = sourceX ⁻¹' Set.Ioi (0 : ℝ) := by
  ext ω
  rw [symmetricBinaryRegion_def, Set.mem_preimage, Set.mem_singleton_iff,
    symmetricBinaryIndex_def,
    extendedQuantizerIndex_eq_iff (monotone_symmetricBinaryThresholds (sourceTheta ω)) rfl rfl 1]
  simp [symmetricBinaryThresholds]

private lemma gaussianReal_zero_one_Iic_eq_Ioi :
    (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) = (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioi 0) := by
  have hsymm : (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioi (0 : ℝ)) =
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iio (0 : ℝ)) := by
    calc (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioi (0 : ℝ))
        = ((gaussianReal 0 (1 : ℝ≥0)).map Neg.neg) (Set.Ioi (0 : ℝ)) := by
          simp [ProbabilityTheory.gaussianReal_map_neg]
      _ = (gaussianReal 0 (1 : ℝ≥0)) (Set.Iio (0 : ℝ)) := by
          rw [Measure.map_apply measurable_neg measurableSet_Ioi]; congr 1; ext x; simp
  have hzero : (gaussianReal 0 (1 : ℝ≥0)) ({0} : Set ℝ) = 0 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton 0)]; simp
  rw [Set.Iio_union_right.symm, measure_union
    (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by simp_all) (measurableSet_singleton 0),
    hzero, add_zero, hsymm]

/-- Standard normal probability of the positive half-line `(0, ∞)` is `1 / 2`. -/
theorem gaussianReal_zero_one_Ioi : (gaussianReal 0 1) (Set.Ioi (0 : ℝ)) = 1 / 2 := by
  have htot : (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) +
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi,
      measure_univ]
  rw [gaussianReal_zero_one_Iic_eq_Ioi, ← two_mul] at htot
  exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr htot

/-- Standard normal probability of the non-positive half-line `(-∞, 0]` is `1 / 2`. -/
theorem gaussianReal_zero_one_Iic : (gaussianReal 0 1) (Set.Iic (0 : ℝ)) = 1 / 2 := by
  rw [gaussianReal_zero_one_Iic_eq_Ioi, gaussianReal_zero_one_Ioi]

/-- Exact positive half-line first moment: `∫ x in (0, ∞), x ∂N(0,1) = 1 / √(2 * π)`. -/
theorem setIntegral_Ioi_gaussianReal_zero_one :
    ∫ x in Set.Ioi (0 : ℝ), x ∂(gaussianReal 0 1) = 1 / √(2 * Real.pi) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hf_top : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ProbabilityTheory.gaussianPDF 0 1 x < ∞ :=
    ae_of_all _ fun x ↦ by rw [ProbabilityTheory.gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (ProbabilityTheory.measurable_gaussianPDF 0 1) hf_top (fun x : ℝ ↦ x) measurableSet_Ioi]
  have h_int : (fun x : ℝ ↦ (ProbabilityTheory.gaussianPDF 0 1 x).toReal • x) =
      fun x : ℝ ↦ (1 / √(2 * Real.pi)) * (Real.exp (-(x ^ 2 / 2)) * x) := by
    ext x
    rw [ProbabilityTheory.gaussianPDF_def,
      ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x), smul_eq_mul,
      ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one, one_div]; ring
  rw [h_int]
  let g : ℝ → ℝ := fun x ↦ -(1 / √(2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((1 / √(2 * Real.pi)) * (Real.exp (-(x ^ 2 / 2)) * x)) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring
    convert (hexp.exp).const_mul (-(1 / √(2 * Real.pi))) using 1; ring
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 ≤ (1 / √(2 * Real.pi)) * (Real.exp (-(x ^ 2 / 2)) * x) := fun x hx ↦
    mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (le_of_lt hx))
  have htend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have hpow := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)
    simpa [g] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow).const_mul
      (-(1 / √(2 * Real.pi))))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; simp [g]

private lemma map_sourceX_std_bivariate :
    (centeredBivariateGaussianMeasure 1 1 0).map sourceX = gaussianReal 0 1 := by
  simpa only [one_pow, Real.toNNReal_one] using
    map_sourceX_centeredBivariateGaussianMeasure (σ_X := 1) (r := 1) (ρ := 0)
      (by norm_num) (by norm_num)

/-- Exact non-positive half-line first moment: `∫ x in (-∞, 0], x ∂N(0,1) = -(1 / √(2 * π))`. -/
theorem setIntegral_Iic_gaussianReal_zero_one :
    ∫ x in Set.Iic (0 : ℝ), x ∂(gaussianReal 0 1) = -(1 / √(2 * Real.pi)) := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    rw [← map_sourceX_std_bivariate]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_sourceX.aemeasurable).mpr (integrable_sourceX 1 1 0)
  have hsum : (∫ x in Set.Iic (0 : ℝ), x ∂(gaussianReal 0 1)) +
      (∫ x in Set.Ioi (0 : ℝ), x ∂(gaussianReal 0 1)) = 0 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_id.integrableOn hint_id.integrableOn, Set.Iic_union_Ioi, setIntegral_univ,
      ProbabilityTheory.integral_id_gaussianReal]
  linarith [setIntegral_Ioi_gaussianReal_zero_one]

private lemma measure_symmetricBinaryRegion_eq_half (m : Fin 2) :
    (centeredBivariateGaussianMeasure 1 1 0).real (symmetricBinaryRegion m) = 1 / 2 := by
  fin_cases m <;> dsimp
  · rw [symmetricBinaryRegion_zero_eq, Measure.real,
      ← Measure.map_apply measurable_sourceX measurableSet_Iic, map_sourceX_std_bivariate,
      gaussianReal_zero_one_Iic]; simp
  · rw [symmetricBinaryRegion_one_eq, Measure.real,
      ← Measure.map_apply measurable_sourceX measurableSet_Ioi, map_sourceX_std_bivariate,
      gaussianReal_zero_one_Ioi]; simp

private lemma div_half_sqrt_two_pi : (1 / √(2 * Real.pi)) / (1 / 2 : ℝ) = √(2 / Real.pi) := by
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num) Real.pi]
  field_simp [hpi.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma setIntegral_sourceX_std_bivariate {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ ω in sourceX ⁻¹' S, sourceX ω ∂(centeredBivariateGaussianMeasure 1 1 0) =
      ∫ x in S, x ∂(gaussianReal 0 1) := by
  have hs := setIntegral_map hS measurable_id.aestronglyMeasurable
    measurable_sourceX.aemeasurable (μ := centeredBivariateGaussianMeasure 1 1 0) (f := id)
  simpa [map_sourceX_std_bivariate] using hs.symm

/-- Optimal decoder centroid on bin `0` (`X ≤ 0`) for the `M = 2` benchmark: `-√(2 / π)`. -/
theorem symmetricBinary_optimalDecoderLevel_zero :
    optimalDecoderLevel (centeredBivariateGaussianMeasure 1 1 0) sourceX
      symmetricBinaryRegion 0 = -√(2 / Real.pi) := by
  rw [optimalDecoderLevel_def, symmetricBinaryRegion_zero_eq,
    setIntegral_sourceX_std_bivariate measurableSet_Iic, setIntegral_Iic_gaussianReal_zero_one,
    ← symmetricBinaryRegion_zero_eq, measure_symmetricBinaryRegion_eq_half 0, neg_div,
    div_half_sqrt_two_pi]

/-- Optimal decoder centroid on bin `1` (`0 < X`) for the `M = 2` benchmark: `√(2 / π)`. -/
theorem symmetricBinary_optimalDecoderLevel_one :
    optimalDecoderLevel (centeredBivariateGaussianMeasure 1 1 0) sourceX
      symmetricBinaryRegion 1 = √(2 / Real.pi) := by
  rw [optimalDecoderLevel_def, symmetricBinaryRegion_one_eq,
    setIntegral_sourceX_std_bivariate measurableSet_Ioi, setIntegral_Ioi_gaussianReal_zero_one,
    ← symmetricBinaryRegion_one_eq, measure_symmetricBinaryRegion_eq_half 1,
    div_half_sqrt_two_pi]

private lemma setIntegral_sourceTheta_preimage_sourceX_eq_zero {S : Set ℝ}
    (hS : MeasurableSet S) :
    ∫ ω in sourceX ⁻¹' S, sourceTheta ω ∂(centeredBivariateGaussianMeasure 1 1 0) = 0 := by
  classical
  let μ := centeredBivariateGaussianMeasure 1 1 0
  have h_ind_eq : (Set.indicator (sourceX ⁻¹' S) sourceTheta) =
      fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (sourceX ω) * sourceTheta ω := by
    ext ω; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp_all
  have h_ind_meas : Measurable (S.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hS
  have hindep : IndepFun (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (sourceX ω)) sourceTheta μ :=
    (indepFun_sourceX_sourceTheta_centered_of_rho_zero 1 1).comp h_ind_meas measurable_id
  rw [← integral_indicator (measurable_sourceX hS), h_ind_eq]
  change μ[(fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (sourceX ω)) * sourceTheta] = 0
  rw [ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hindep
    (h_ind_meas.comp measurable_sourceX).aestronglyMeasurable
    measurable_sourceTheta.aestronglyMeasurable]
  change (∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (sourceX ω) ∂μ) * (∫ ω, sourceTheta ω ∂μ) = 0
  rw [integral_sourceTheta 1 1 0, mul_zero]

/-- For the `M = 2` benchmark at `ρ = 0`, the optimal eavesdropper estimate on bin `0` is `0`. -/
theorem symmetricBinary_optimalEavesdropperEstimate_zero :
    optimalEavesdropperEstimate (centeredBivariateGaussianMeasure 1 1 0) sourceTheta
      symmetricBinaryRegion 0 = 0 := by
  rw [optimalEavesdropperEstimate_def, symmetricBinaryRegion_zero_eq,
    setIntegral_sourceTheta_preimage_sourceX_eq_zero measurableSet_Iic, zero_div]

/-- For the `M = 2` benchmark at `ρ = 0`, the optimal eavesdropper estimate on bin `1` is `0`. -/
theorem symmetricBinary_optimalEavesdropperEstimate_one :
    optimalEavesdropperEstimate (centeredBivariateGaussianMeasure 1 1 0) sourceTheta
      symmetricBinaryRegion 1 = 0 := by
  rw [optimalEavesdropperEstimate_def, symmetricBinaryRegion_one_eq,
    setIntegral_sourceTheta_preimage_sourceX_eq_zero measurableSet_Ioi, zero_div]

/-- Exact fully revealing `M = 2` Gaussian decoder distortion: `D_D^* = 1 - 2 / π`
(`CDC2025_arxiv.tex:347-352`). -/
theorem symmetricBinary_quantizedDecoderDistortion :
    quantizedDecoderDistortion (centeredBivariateGaussianMeasure 1 1 0) sourceX
      symmetricBinaryRegion
      (optimalDecoderLevel (centeredBivariateGaussianMeasure 1 1 0) sourceX
        symmetricBinaryRegion) = 1 - 2 / Real.pi := by
  let μ := centeredBivariateGaussianMeasure 1 1 0
  let yStar := optimalDecoderLevel μ sourceX symmetricBinaryRegion
  have hV : ∀ m : Fin 2, symmetricBinaryRegion m = symmetricBinaryIndex ⁻¹' {m} := fun _ ↦ rfl
  have hX : MemLp sourceX 2 μ := memLp_sourceX_two 1 1 0
  rw [quantizedDecoderDistortion_eq_decoderDistortion hV
    (fun m ↦ measurable_symmetricBinaryIndex (measurableSet_singleton m))
    ((hX.sub (memLp_comp_finite (μ := μ) measurable_symmetricBinaryIndex yStar)).integrable_sq),
    decoderDistortion_def]
  have hce := condExp_sourceX_eq_optimalDecoderLevel_ae measurable_symmetricBinaryIndex hV
    (integrable_sourceX 1 1 0)
  have hsq : ∀ ω : EuclideanSpace ℝ (Fin 2),
      (yStar (symmetricBinaryIndex ω)) ^ 2 = 2 / Real.pi := fun ω ↦ by
    obtain ⟨k, hk⟩ := symmetricBinaryIndex ω
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · change yStar 0 ^ 2 = _; dsimp [yStar]
      rw [symmetricBinary_optimalDecoderLevel_zero, neg_sq]; exact Real.sq_sqrt (by positivity)
    · change yStar 1 ^ 2 = _; dsimp [yStar]
      rw [symmetricBinary_optimalDecoderLevel_one]; exact Real.sq_sqrt (by positivity)
  have hcongr : (∫ ω, (sourceX ω - yStar (symmetricBinaryIndex ω)) ^ 2 ∂μ) =
      ∫ ω, (sourceX ω -
        μ[sourceX | MeasurableSpace.comap symmetricBinaryIndex inferInstance] ω) ^ 2 ∂μ :=
    integral_congr_ae (hce.symm.mono fun ω h ↦ by dsimp only at h; dsimp only [yStar, μ]; rw [h])
  rw [hcongr,
    ProbabilityTheory.integral_sub_condExp_sq measurable_symmetricBinaryIndex.comap_le hX]
  change (∫ ω, sourceX ω ^ 2 ∂μ) -
    (∫ ω, μ[sourceX | MeasurableSpace.comap symmetricBinaryIndex inferInstance] ω ^ 2 ∂μ) = _
  have hcongr_ce :
      (∫ ω, μ[sourceX | MeasurableSpace.comap symmetricBinaryIndex inferInstance] ω ^ 2 ∂μ) =
        ∫ ω, (yStar (symmetricBinaryIndex ω)) ^ 2 ∂μ :=
    integral_congr_ae (hce.mono fun ω h ↦ by dsimp only at h; dsimp only [μ, yStar]; rw [h])
  rw [hcongr_ce, integral_sq_sourceX (by norm_num) (by norm_num)]
  simp_rw [hsq]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num

/-- Numerical enclosure matching `CDC2025_arxiv.tex:347, 352`: `0.3633 < 1 - 2 / π < 0.3635`. -/
theorem symmetricBinary_quantizedDecoderDistortion_bounds :
    (0.3633 : ℝ) < 1 - 2 / Real.pi ∧ 1 - 2 / Real.pi < (0.3635 : ℝ) := by
  have h1 : 2 / Real.pi < 2 / (3.1415 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d4
  have h2 : 2 / (3.1416 : ℝ) < 2 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_d4
  constructor <;> linarith

/-- Exact fully revealing `M = 2` Gaussian encoder MSE: `D_E^* = 2 - 2 / π`. -/
theorem symmetricBinary_quantizedEncoderMSE :
    quantizedEncoderMSE (centeredBivariateGaussianMeasure 1 1 0) sourceX sourceTheta
      symmetricBinaryRegion
      (optimalDecoderLevel (centeredBivariateGaussianMeasure 1 1 0) sourceX
        symmetricBinaryRegion) = 2 - 2 / Real.pi := by
  let μ := centeredBivariateGaussianMeasure 1 1 0
  let yStar := optimalDecoderLevel μ sourceX symmetricBinaryRegion
  have hMeas : ∀ m : Fin 2, MeasurableSet (symmetricBinaryRegion m) :=
    fun m ↦ measurable_symmetricBinaryIndex (measurableSet_singleton m)
  have hV : ∀ m : Fin 2, symmetricBinaryRegion m = symmetricBinaryIndex ⁻¹' {m} := fun _ ↦ rfl
  have hY : MemLp (fun ω ↦ yStar (symmetricBinaryIndex ω)) 2 μ :=
    memLp_comp_finite measurable_symmetricBinaryIndex yStar
  have hidx_eq :
      symmetricBinaryIndex = (fun x : ℝ ↦ if x ≤ 0 then (0 : Fin 2) else 1) ∘ sourceX := by
    ext ω; dsimp
    by_cases hx : sourceX ω ≤ 0
    · rw [show symmetricBinaryIndex ω = 0 from by
          change ω ∈ symmetricBinaryRegion 0; rw [symmetricBinaryRegion_zero_eq]; exact hx,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [show symmetricBinaryIndex ω = 1 from by
          change ω ∈ symmetricBinaryRegion 1
          rw [symmetricBinaryRegion_one_eq]; exact lt_of_not_ge hx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  rw [quantizedEncoderMSE_eq_encoderMSE hV hMeas
      (((memLp_sourceX_two 1 1 0).add (memLp_sourceTheta_two 1 1 0)).sub hY).integrable_sq,
    encoderMSE_centeredBivariateGaussian_quantized_rho_zero 1 1 hidx_eq
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) yStar,
    ← quantizedDecoderDistortion_eq_decoderDistortion hV hMeas
      ((memLp_sourceX_two 1 1 0).sub hY).integrable_sq,
    symmetricBinary_quantizedDecoderDistortion]
  ring

end BinaryGaussianBenchmark

end Papers.arxiv_2506_06321

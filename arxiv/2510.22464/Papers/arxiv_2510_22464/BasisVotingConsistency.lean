module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_22464.DropOneEstimator
public import Papers.arxiv_2510_22464.PluralityMode
public import Papers.arxiv_2510_22464.ProjectionEstimator
public import Papers.arxiv_2510_22464.TruncatedVariance
public import TauCeti.Probability.Distributions.Rademacher.Basic

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# End-to-End Basis-Voting Mode Estimator Consistency and Joint Spatial Non-Vacuity Witness

End-to-end consistency in probability of the modal basis-voting estimator `basisVotingModeEst`
instantiated with both the projection-based candidate family `projCandidateEst` and the
residual-on-residual drop-one candidate family `dropOneCandidateEst` under the plurality rule,
together with a genuine compact spatial witness on `[0, 1] ⊆ EuclideanSpace ℝ (Fin 1)` satisfying
every assumption of the spatial confounding framework simultaneously while strictly failing the
stronger majority rule.

## Main declarations

* `Papers.arxiv_2510_22464.exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj_measure`,
  `Papers.arxiv_2510_22464.exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj`:
  end-to-end bandwidth existence and consistency in probability of `basisVotingModeEst` with
  `projCandidateEst` on general probability measures and on `samplingMeasure D f_S`.
* `Papers.arxiv_2510_22464.exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne_measure`,
  `Papers.arxiv_2510_22464.exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne`:
  end-to-end bandwidth existence and consistency in probability of `basisVotingModeEst` with
  `dropOneCandidateEst` on general probability measures and on `samplingMeasure D f_S`.
* `Papers.arxiv_2510_22464.spatialUnitDomain`, `Papers.arxiv_2510_22464.spatialUnitDensity`,
  `Papers.arxiv_2510_22464.spatialWalshBasis`, `Papers.arxiv_2510_22464.spatialWitnessX`,
  `Papers.arxiv_2510_22464.spatialWitnessU`, `Papers.arxiv_2510_22464.SpatialWitnessOmega`,
  `Papers.arxiv_2510_22464.spatialWitnessMeasure`,
  `Papers.arxiv_2510_22464.spatialWitnessLoc`, `Papers.arxiv_2510_22464.spatialWitnessNoise`:
  concrete Walsh-basis spatial data-generating process on the compact unit interval in
  `EuclideanSpace ℝ (Fin 1)` with independent Rademacher noise.
* `Papers.arxiv_2510_22464.spatialWitness_joint_nonvacuity`: joint verification of compactness,
  strictly positive density, `IsSpatialL4Basis`, `HasDirectionOfNoConfounding`,
  `SatisfiesPluralityRule` without majority, strict drop-one variance reduction
  `dropOneAsympVar < projAsympVar`, joint ensemble consistency of both `basisVotingModeEst`
  variants, and joint `√n`-asymptotic normality on an unconfounded exposure direction.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{thm:mode-consistent}`, `\label{thm:drop-est-prop}` (a)–(b), `\label{asm:estimate}`:
  `exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj_measure`,
  `exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj`,
  `exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne_measure`,
  `exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne`,
  `spatialUnitDomain`, `spatialUnitDensity`, `spatialWalshBasis`, `spatialWitnessX`,
  `spatialWitnessU`, `SpatialWitnessOmega`, `spatialWitnessMeasure`, `spatialWitnessLoc`,
  `spatialWitnessNoise`, `spatialWitness_joint_nonvacuity`.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`) regarding the compactly
supported Lipschitz unimodal kernel requirement for exact finite-bandwidth mode recovery in
`thm:mode-consistent`.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology

/-! ### 1. End-to-End Basis-Voting Mode Estimator Consistency -/

section EndToEndConsistency

/-- End-to-end consistency of `basisVotingModeEst` instantiated with `projCandidateEst` on a
general spatial probability measure `μ` under `IsSpatialL4Basis`, `X, U ∈ L²(μ)`, and
`SatisfiesPluralityRule`: for any compactly supported Lipschitz unimodal kernel `K` on `[-R, R]`
(`R > 0`), there exists `h₀ > 0` such that for all `0 < bandwidth ≤ h₀`, the population limit
family has exact KDE mode `β` and `basisVotingModeEst` converges in `P`-probability to `β`. -/
theorem exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj_measure
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hU_meas : Measurable U) (hU : MemLp U 2 μ)
    {d : ℕ} (hpl : SatisfiesPluralityRule μ h X U d)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {R : ℝ} (hR : 0 < R) (hsupp : Function.support K ⊆ Set.Icc (-R) R) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      kdeMode (fun k : exposureSupportIndices μ h X d ↦
          β + confounderExposureRatio μ h X U k.1) K bandwidth = β ∧
        TendstoInMeasure P
          (basisVotingModeEst μ h X d
            (fun n k ω ↦ projCandidateEst β X U h S ε k.1 n ω) K bandwidth)
          atTop (fun _ ↦ β) := by
  obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
    exists_bandwidth_tendstoInMeasure_basisVotingModeEst hpl β hK_lip hK_nonneg hK_unimodal
      hR hsupp
  refine ⟨h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  obtain ⟨hkde, hconsist⟩ := hh₀ bandwidth hb_pos hb_le
  refine ⟨hkde, hconsist P (fun n k ω ↦ projCandidateEst β X U h S ε k.1 n ω) fun k ↦ ?_⟩
  exact tendstoInMeasure_projCandidateEst_measure hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean β k.2

/-- Spatial `samplingMeasure D f_S` specialization of end-to-end `basisVotingModeEst` consistency
for the projection candidate family `projCandidateEst` under `X, U ∈ L⁴(samplingMeasure D f_S)`
and `SatisfiesPluralityRule`. -/
theorem exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj
    {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {d : ℕ} (hpl : SatisfiesPluralityRule (samplingMeasure D f_S) h X U d)
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {R : ℝ} (hR : 0 < R) (hsupp : Function.support K ⊆ Set.Icc (-R) R) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      kdeMode (fun k : exposureSupportIndices (samplingMeasure D f_S) h X d ↦
          β + confounderExposureRatio (samplingMeasure D f_S) h X U k.1) K bandwidth = β ∧
        TendstoInMeasure P
          (basisVotingModeEst (samplingMeasure D f_S) h X d
            (fun n k ω ↦ projCandidateEst β X U h S ε k.1 n ω) K bandwidth)
          atTop (fun _ ↦ β) :=
  exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj_measure hb
    hX_meas (hX.mono_exponent (by norm_num)) hU_meas (hU.mono_exponent (by norm_num))
    hpl hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean β hK_lip hK_nonneg hK_unimodal hR hsupp

/-- End-to-end consistency of `basisVotingModeEst` instantiated with `dropOneCandidateEst` on a
general spatial probability measure `μ` under `IsSpatialL4Basis`, `X, U ∈ L²(μ)`, and
`SatisfiesPluralityRule`: for any compactly supported Lipschitz unimodal kernel `K` on `[-R, R]`
(`R > 0`), there exists `h₀ > 0` such that for all `0 < bandwidth ≤ h₀`, the population limit
family has exact KDE mode `β` and `basisVotingModeEst` converges in `P`-probability to `β`. -/
theorem exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne_measure
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hU_meas : Measurable U) (hU : MemLp U 2 μ)
    {d : ℕ} (hpl : SatisfiesPluralityRule μ h X U d)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {R : ℝ} (hR : 0 < R) (hsupp : Function.support K ⊆ Set.Icc (-R) R) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      kdeMode (fun k : exposureSupportIndices μ h X d ↦
          β + confounderExposureRatio μ h X U k.1) K bandwidth = β ∧
        TendstoInMeasure P
          (basisVotingModeEst μ h X d
            (fun n k ω ↦ dropOneCandidateEst β X U h S ε d k.1 n ω) K bandwidth)
          atTop (fun _ ↦ β) := by
  obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
    exists_bandwidth_tendstoInMeasure_basisVotingModeEst hpl β hK_lip hK_nonneg hK_unimodal
      hR hsupp
  refine ⟨h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  obtain ⟨hkde, hconsist⟩ := hh₀ bandwidth hb_pos hb_le
  refine ⟨hkde, hconsist P (fun n k ω ↦ dropOneCandidateEst β X U h S ε d k.1 n ω) fun k ↦ ?_⟩
  exact tendstoInMeasure_dropOneCandidateEst_measure hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean β k.2

/-- Spatial `samplingMeasure D f_S` specialization of end-to-end `basisVotingModeEst` consistency
for the drop-one candidate family `dropOneCandidateEst` under `X, U ∈ L⁴(samplingMeasure D f_S)`
and `SatisfiesPluralityRule`. -/
theorem exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne
    {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {d : ℕ} (hpl : SatisfiesPluralityRule (samplingMeasure D f_S) h X U d)
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {R : ℝ} (hR : 0 < R) (hsupp : Function.support K ⊆ Set.Icc (-R) R) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      kdeMode (fun k : exposureSupportIndices (samplingMeasure D f_S) h X d ↦
          β + confounderExposureRatio (samplingMeasure D f_S) h X U k.1) K bandwidth = β ∧
        TendstoInMeasure P
          (basisVotingModeEst (samplingMeasure D f_S) h X d
            (fun n k ω ↦ dropOneCandidateEst β X U h S ε d k.1 n ω) K bandwidth)
          atTop (fun _ ↦ β) :=
  exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne_measure hb
    hX_meas (hX.mono_exponent (by norm_num)) hU_meas (hU.mono_exponent (by norm_num))
    hpl hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean β hK_lip hK_nonneg hK_unimodal hR hsupp

end EndToEndConsistency

/-! ### 2. Joint Non-Vacuity Spatial Witness on `[0, 1] ⊆ EuclideanSpace ℝ (Fin 1)` -/

section SpatialWitness

/-- Compact unit spatial domain `[0, 1]` inside `EuclideanSpace ℝ (Fin 1)`. -/
def spatialUnitDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {s | s 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Unfolding identity for `spatialUnitDomain`. -/
theorem spatialUnitDomain_def :
    spatialUnitDomain = {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_spatialUnitDomain_iff {s : EuclideanSpace ℝ (Fin 1)} :
    s ∈ spatialUnitDomain ↔ s 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Constant unit spatial sampling density `f_S ≡ 1` on `EuclideanSpace ℝ (Fin 1)`. -/
def spatialUnitDensity : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ 1

/-- Unfolding identity for `spatialUnitDensity`. -/
theorem spatialUnitDensity_def :
    spatialUnitDensity = fun (_ : EuclideanSpace ℝ (Fin 1)) ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem spatialUnitDensity_apply (s : EuclideanSpace ℝ (Fin 1)) :
    spatialUnitDensity s = 1 := by rfl

/-- Spatial Walsh basis `h_k(s) = walshFun k (s 0)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def spatialWalshBasis (k : ℕ) (s : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  walshFun k (s 0)

/-- Unfolding identity for `spatialWalshBasis`. -/
theorem spatialWalshBasis_def (k : ℕ) :
    spatialWalshBasis k = fun (s : EuclideanSpace ℝ (Fin 1)) ↦ walshFun k (s 0) := by rfl

@[simp, grind =]
theorem spatialWalshBasis_apply (k : ℕ) (s : EuclideanSpace ℝ (Fin 1)) :
    spatialWalshBasis k s = walshFun k (s 0) := by rfl

/-- Spatial witness exposure `X(s) = 2 h_1(s) + 3 h_2(s) + h_3(s) + h_4(s)` supported on indices
`{1, 2, 3, 4}`. -/
noncomputable def spatialWitnessX (s : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  2 * spatialWalshBasis 1 s + 3 * spatialWalshBasis 2 s +
    spatialWalshBasis 3 s + spatialWalshBasis 4 s

/-- Unfolding identity for `spatialWitnessX`. -/
theorem spatialWitnessX_def :
    spatialWitnessX = fun s ↦ 2 * spatialWalshBasis 1 s + 3 * spatialWalshBasis 2 s +
      spatialWalshBasis 3 s + spatialWalshBasis 4 s := by rfl

@[simp, grind =]
theorem spatialWitnessX_apply (s : EuclideanSpace ℝ (Fin 1)) :
    spatialWitnessX s = 2 * spatialWalshBasis 1 s + 3 * spatialWalshBasis 2 s +
      spatialWalshBasis 3 s + spatialWalshBasis 4 s := by rfl

/-- Spatial witness unmeasured confounder `U(s) = h_0(s) + h_1(s) + 2 h_2(s)` creating distinct
nonzero confounding ratios `r_1 = 1 / 2` and `r_2 = 2 / 3` while leaving `j = 3, 4`
unconfounded. -/
noncomputable def spatialWitnessU (s : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  spatialWalshBasis 0 s + spatialWalshBasis 1 s + 2 * spatialWalshBasis 2 s

/-- Unfolding identity for `spatialWitnessU`. -/
theorem spatialWitnessU_def :
    spatialWitnessU =
      fun s ↦ spatialWalshBasis 0 s + spatialWalshBasis 1 s + 2 * spatialWalshBasis 2 s := by rfl

@[simp, grind =]
theorem spatialWitnessU_apply (s : EuclideanSpace ℝ (Fin 1)) :
    spatialWitnessU s =
      spatialWalshBasis 0 s + spatialWalshBasis 1 s + 2 * spatialWalshBasis 2 s := by rfl

/-- Sample space `(ℕ → EuclideanSpace ℝ (Fin 1)) × (ℕ → ℝ)` carrying i.i.d. spatial locations and
independent i.i.d. Rademacher errors. -/
abbrev SpatialWitnessOmega : Type :=
  (ℕ → EuclideanSpace ℝ (Fin 1)) × (ℕ → ℝ)

/-- Product probability measure on `SpatialWitnessOmega` combining i.i.d. uniform draws on
`spatialUnitDomain` with independent i.i.d. Rademacher errors. -/
noncomputable def spatialWitnessMeasure : Measure SpatialWitnessOmega :=
  (Measure.infinitePi
    (Function.const ℕ (samplingMeasure spatialUnitDomain spatialUnitDensity))).prod
    (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure))

/-- Unfolding identity for `spatialWitnessMeasure`. -/
theorem spatialWitnessMeasure_def :
    spatialWitnessMeasure =
      (Measure.infinitePi
        (Function.const ℕ (samplingMeasure spatialUnitDomain spatialUnitDensity))).prod
        (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)) := by rfl

/-- Sampled `i`-th spatial location coordinate `S_i(ω) = ω.1 i` on `SpatialWitnessOmega`. -/
def spatialWitnessLoc (i : ℕ) (ω : SpatialWitnessOmega) : EuclideanSpace ℝ (Fin 1) :=
  ω.1 i

/-- Unfolding identity for `spatialWitnessLoc`. -/
theorem spatialWitnessLoc_def (i : ℕ) :
    spatialWitnessLoc i = fun (ω : SpatialWitnessOmega) ↦ ω.1 i := by rfl

@[simp, grind =]
theorem spatialWitnessLoc_apply (i : ℕ) (ω : SpatialWitnessOmega) :
    spatialWitnessLoc i ω = ω.1 i := by rfl

/-- Sampled `i`-th error coordinate `ε_i(ω) = ω.2 i` on `SpatialWitnessOmega`. -/
def spatialWitnessNoise (i : ℕ) (ω : SpatialWitnessOmega) : ℝ :=
  ω.2 i

/-- Unfolding identity for `spatialWitnessNoise`. -/
theorem spatialWitnessNoise_def (i : ℕ) :
    spatialWitnessNoise i = fun (ω : SpatialWitnessOmega) ↦ ω.2 i := by rfl

@[simp, grind =]
theorem spatialWitnessNoise_apply (i : ℕ) (ω : SpatialWitnessOmega) :
    spatialWitnessNoise i ω = ω.2 i := by rfl

private lemma isCompact_spatialUnitDomain : IsCompact spatialUnitDomain := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := toLp 2 ∘ Function.const (Fin 1)
  have hemb_cont : Continuous emb :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)
  have himg : emb '' Set.Icc (0 : ℝ) 1 = spatialUnitDomain := by
    ext s
    simp only [Set.mem_image, mem_spatialUnitDomain_iff, emb, Function.comp_apply]
    refine ⟨?_, fun hs ↦ ⟨s 0, hs, ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · ext i
      rw [Subsingleton.elim i 0]
      rfl
  rw [← himg]
  exact isCompact_Icc.image hemb_cont

private lemma samplingMeasure_spatialUnit_eq_restrict :
    samplingMeasure spatialUnitDomain spatialUnitDensity =
      volume.restrict spatialUnitDomain := by
  rw [samplingMeasure_def, spatialUnitDensity_def]
  simp

private def euclidOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toHomeomorph.toMeasurableEquiv

private lemma euclidOneMeasurableEquiv_apply (s : EuclideanSpace ℝ (Fin 1)) :
    euclidOneMeasurableEquiv s = s 0 := rfl

private lemma volume_preserving_euclidOneMeasurableEquiv :
    MeasurePreserving euclidOneMeasurableEquiv volume volume := by
  have hp := TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)
  have heq : (euclidOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) → ℝ) =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := rfl
  rwa [heq]

private lemma measurePreserving_euclidOne_sampling_to_unitInterval :
    MeasurePreserving euclidOneMeasurableEquiv
      (samplingMeasure spatialUnitDomain spatialUnitDensity) unitIntervalVolume := by
  have hpre : euclidOneMeasurableEquiv ⁻¹' Set.Icc (0 : ℝ) 1 = spatialUnitDomain := rfl
  have hmp_icc := volume_preserving_euclidOneMeasurableEquiv.restrict_preimage
    (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rw [hpre, ← samplingMeasure_spatialUnit_eq_restrict] at hmp_icc
  have hrest_eq : volume.restrict (Set.Icc (0 : ℝ) 1) = unitIntervalVolume := by
    rw [unitIntervalVolume_def]
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rwa [hrest_eq] at hmp_icc

private lemma measurePreserving_euclidOne_unitInterval_to_sampling :
    MeasurePreserving euclidOneMeasurableEquiv.symm
      unitIntervalVolume (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
  measurePreserving_euclidOne_sampling_to_unitInterval.symm euclidOneMeasurableEquiv

local instance instIsProbabilityMeasureSamplingSpatialUnit :
    IsProbabilityMeasure (samplingMeasure spatialUnitDomain spatialUnitDensity) := by
  refine ⟨?_⟩
  have hmap := measurePreserving_euclidOne_unitInterval_to_sampling.map_eq
  rw [← hmap, Measure.map_apply euclidOneMeasurableEquiv.symm.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

local instance instIsProbabilityMeasureSpatialWitnessMeasure :
    IsProbabilityMeasure spatialWitnessMeasure := by
  have _ : IsProbabilityMeasure
      (Measure.infinitePi
        (Function.const ℕ (samplingMeasure spatialUnitDomain spatialUnitDensity))) :=
    (isIIDSample_eval_infinitePi
      (samplingMeasure spatialUnitDomain spatialUnitDensity)).isProbabilityMeasure_left
  have _ : IsProbabilityMeasure
      (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)) :=
    isIIDSample_eval_rademacherMeasure.isProbabilityMeasure_left
  rw [spatialWitnessMeasure_def]
  infer_instance

private lemma isSpatialL4Basis_spatialWalshBasis :
    IsSpatialL4Basis (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis := by
  have hf := measurePreserving_euclidOne_sampling_to_unitInterval
  have hg := measurePreserving_euclidOne_unitInterval_to_sampling
  have hfg : (euclidOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) → ℝ) ∘
      euclidOneMeasurableEquiv.symm =ᵐ[unitIntervalVolume] id :=
    ae_of_all _ fun t ↦ euclidOneMeasurableEquiv.apply_symm_apply t
  let e : Lp ℝ 2 unitIntervalVolume ≃ₗᵢ[ℝ]
      Lp ℝ 2 (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℝ hf hg hfg
  have hmeas : ∀ k, Measurable (spatialWalshBasis k) := fun k ↦
    (measurable_walshFun k).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable
  have hL4 : ∀ k, MemLp (spatialWalshBasis k) 4
      (samplingMeasure spatialUnitDomain spatialUnitDensity) := fun k ↦ by
    refine MemLp.of_bound (hmeas k).aestronglyMeasurable 1 ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, spatialWalshBasis_apply, abs_walshFun]
  have horth : ∀ j l,
      ∫ s, spatialWalshBasis j s * spatialWalshBasis l s
        ∂samplingMeasure spatialUnitDomain spatialUnitDensity =
      if j = l then 1 else 0 := fun j l ↦ by
    have hcomp := hf.integral_comp' (f := euclidOneMeasurableEquiv)
      (fun t : ℝ ↦ walshFun j t * walshFun l t)
    have hpt : (fun s ↦ spatialWalshBasis j s * spatialWalshBasis l s) =
        fun s ↦ walshFun j (euclidOneMeasurableEquiv s) *
          walshFun l (euclidOneMeasurableEquiv s) := rfl
    rw [hpt, hcomp, ← inner_walshL2 j l, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_walshL2 j, coeFn_walshL2 l] with t h1 h2
    simp [h1, h2, mul_comm]
  refine ⟨hmeas, hL4, horth, ⟨walshHilbertBasis.mapₗᵢ e, fun k ↦ ?_⟩⟩
  have hbk : walshHilbertBasis k = walshL2 k := congrFun coe_walshHilbertBasis k
  rw [HilbertBasis.mapₗᵢ_apply, hbk]
  have hae1 : (⇑(e (walshL2 k)) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[samplingMeasure
      spatialUnitDomain spatialUnitDensity]
      ⇑(walshL2 k) ∘ euclidOneMeasurableEquiv :=
    MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hf hg hfg (walshL2 k)
  have hae2 : (⇑(walshL2 k) ∘ euclidOneMeasurableEquiv) =ᵐ[samplingMeasure
      spatialUnitDomain spatialUnitDensity]
      spatialWalshBasis k :=
    hf.quasiMeasurePreserving.ae_eq_comp (coeFn_walshL2 k)
  exact hae1.trans hae2

private lemma basisCoeff_spatialWitnessX (k : ℕ) :
    basisCoeff (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessX k =
      if k = 1 then 2 else if k = 2 then 3 else if k = 3 then 1 else if k = 4 then 1 else 0 := by
  have hb := isSpatialL4Basis_spatialWalshBasis
  have hi : ∀ m, Integrable (fun s ↦ spatialWalshBasis m s * spatialWalshBasis k s)
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    fun m ↦ (hb.memLp_two m).integrable_mul (hb.memLp_two k)
  have h1 : Integrable (fun s ↦ 2 * (spatialWalshBasis 1 s * spatialWalshBasis k s))
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    (hi 1).const_mul 2
  have h2 : Integrable (fun s ↦ 3 * (spatialWalshBasis 2 s * spatialWalshBasis k s))
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    (hi 2).const_mul 3
  have h12 : Integrable (fun s ↦ 2 * (spatialWalshBasis 1 s * spatialWalshBasis k s) +
      3 * (spatialWalshBasis 2 s * spatialWalshBasis k s))
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    h1.add h2
  have h123 : Integrable (fun s ↦ (2 * (spatialWalshBasis 1 s * spatialWalshBasis k s) +
      3 * (spatialWalshBasis 2 s * spatialWalshBasis k s)) +
      spatialWalshBasis 3 s * spatialWalshBasis k s)
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    h12.add (hi 3)
  have hpt : (fun s ↦ spatialWitnessX s * spatialWalshBasis k s) = fun s ↦
      ((2 * (spatialWalshBasis 1 s * spatialWalshBasis k s) +
        3 * (spatialWalshBasis 2 s * spatialWalshBasis k s)) +
        spatialWalshBasis 3 s * spatialWalshBasis k s) +
        spatialWalshBasis 4 s * spatialWalshBasis k s := by
    ext s
    rw [spatialWitnessX_apply]
    ring
  rw [basisCoeff_def, hpt, integral_add h123 (hi 4), integral_add h12 (hi 3), integral_add h1 h2,
    integral_const_mul, integral_const_mul, hb.integral_mul 1 k, hb.integral_mul 2 k,
    hb.integral_mul 3 k, hb.integral_mul 4 k]
  rcases eq_or_ne k 1 with rfl | hk1
  · simp
  · rcases eq_or_ne k 2 with rfl | hk2
    · simp
    · rcases eq_or_ne k 3 with rfl | hk3
      · simp
      · rcases eq_or_ne k 4 with rfl | hk4
        · simp
        · simp [hk1, hk2, hk3, hk4, eq_comm]

private lemma basisCoeff_spatialWitnessU (k : ℕ) :
    basisCoeff (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessU k =
      if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 2 else 0 := by
  have hb := isSpatialL4Basis_spatialWalshBasis
  have hi : ∀ m, Integrable (fun s ↦ spatialWalshBasis m s * spatialWalshBasis k s)
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    fun m ↦ (hb.memLp_two m).integrable_mul (hb.memLp_two k)
  have h2 : Integrable (fun s ↦ 2 * (spatialWalshBasis 2 s * spatialWalshBasis k s))
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    (hi 2).const_mul 2
  have h01 : Integrable (fun s ↦ spatialWalshBasis 0 s * spatialWalshBasis k s +
      spatialWalshBasis 1 s * spatialWalshBasis k s)
      (samplingMeasure spatialUnitDomain spatialUnitDensity) :=
    (hi 0).add (hi 1)
  have hpt : (fun s ↦ spatialWitnessU s * spatialWalshBasis k s) = fun s ↦
      (spatialWalshBasis 0 s * spatialWalshBasis k s +
        spatialWalshBasis 1 s * spatialWalshBasis k s) +
        2 * (spatialWalshBasis 2 s * spatialWalshBasis k s) := by
    ext s
    rw [spatialWitnessU_apply]
    ring
  rw [basisCoeff_def, hpt, integral_add h01 h2, integral_add (hi 0) (hi 1), integral_const_mul,
    hb.integral_mul 0 k, hb.integral_mul 1 k, hb.integral_mul 2 k]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp
    · rcases eq_or_ne k 2 with rfl | hk2
      · simp
      · simp [hk0, hk1, hk2, eq_comm]

private lemma basisTail_spatialWitnessX_five_eq_zero (s : EuclideanSpace ℝ (Fin 1)) :
    basisTail (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessX 5 s = 0 := by
  rw [basisTail_apply, basisTrunc_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, basisCoeff_spatialWitnessX]
  rw [spatialWitnessX_apply]
  norm_num

private lemma basisTail_spatialWitnessU_five_eq_zero (s : EuclideanSpace ℝ (Fin 1)) :
    basisTail (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessU 5 s = 0 := by
  rw [basisTail_apply, basisTrunc_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, basisCoeff_spatialWitnessU]
  rw [spatialWitnessU_apply]
  norm_num

private lemma exposureSupportIndices_spatialWitness :
    exposureSupportIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessX 5 = {1, 2, 3, 4} := by
  ext k
  rw [mem_exposureSupportIndices_iff, basisCoeff_spatialWitnessX]
  fin_cases k <;> simp

private lemma unconfoundedIndices_spatialWitness :
    unconfoundedIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessX spatialWitnessU 5 = {3, 4} := by
  ext k
  rw [mem_unconfoundedIndices_iff, basisCoeff_spatialWitnessX, basisCoeff_spatialWitnessU]
  fin_cases k <;> simp

private lemma satisfiesPlurality_and_not_majority_spatialWitness :
    SatisfiesPluralityRule (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessX spatialWitnessU 5 ∧
      ¬ ((exposureSupportIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX 5).card <
          2 * (unconfoundedIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX spatialWitnessU 5).card) := by
  have hcard_exp :
      (exposureSupportIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX 5).card = 4 := by
    rw [exposureSupportIndices_spatialWitness]
    decide
  have hcard_unc :
      (unconfoundedIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5).card = 2 := by
    rw [unconfoundedIndices_spatialWitness]
    decide
  have hnot_maj :
      ¬ ((exposureSupportIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX 5).card <
          2 * (unconfoundedIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX spatialWitnessU 5).card) := by
    rw [hcard_exp, hcard_unc]
    omega
  refine ⟨satisfiesPluralityRule_iff.mpr fun ν hν ↦ ?_, hnot_maj⟩
  rw [ratioCluster_zero_eq_unconfoundedIndices, hcard_unc]
  have hsub12 :
      ratioCluster (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5 ν ⊆ {1, 2} := by
    intro k hk
    obtain ⟨hk_exp, hk_rat⟩ := mem_ratioCluster_iff.mp hk
    rw [exposureSupportIndices_spatialWitness] at hk_exp
    rw [confounderExposureRatio_apply, basisCoeff_spatialWitnessU,
      basisCoeff_spatialWitnessX] at hk_rat
    fin_cases k
    · simp at hk_exp
    · simp
    · simp
    · exfalso; apply hν; norm_num at hk_rat; exact hk_rat.symm
    · exfalso; apply hν; norm_num at hk_rat; exact hk_rat.symm
  by_contra! hge
  have hcard12 : ({1, 2} : Finset (Fin 5)).card = 2 := by decide
  have heq :
      ratioCluster (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5 ν = {1, 2} :=
    Finset.eq_of_subset_of_card_le hsub12 (by rw [hcard12]; exact hge)
  have h1_mem : (1 : Fin 5) ∈
      ratioCluster (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5 ν := by
    rw [heq]; simp
  have h2_mem : (2 : Fin 5) ∈
      ratioCluster (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5 ν := by
    rw [heq]; simp
  have hr1 := (mem_ratioCluster_iff.mp h1_mem).2
  have hr2 := (mem_ratioCluster_iff.mp h2_mem).2
  rw [confounderExposureRatio_apply, basisCoeff_spatialWitnessU,
    basisCoeff_spatialWitnessX] at hr1 hr2
  norm_num at hr1 hr2
  linarith

private lemma dropOneAsympVar_lt_projAsympVar_spatialWitness :
    dropOneAsympVar (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 1 5 3 <
      projAsympVar (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 1 3 := by
  have hb := isSpatialL4Basis_spatialWalshBasis
  have hj : (⟨3, by decide⟩ : Fin 5) ∈
      unconfoundedIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5 := by
    rw [unconfoundedIndices_spatialWitness]
    simp
  have hfin : finiteSupportIndicator (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessU 5 = 1 :=
    finiteSupportIndicator_eq_one_iff.mpr
      (ae_of_all _ fun s ↦ basisTail_spatialWitnessU_five_eq_zero s)
  have hpos3 : (samplingMeasure spatialUnitDomain spatialUnitDensity)
      {s | spatialWalshBasis 3 s = 0} = 0 := by
    have hempty : {s : EuclideanSpace ℝ (Fin 1) | spatialWalshBasis 3 s = 0} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h0
      have h1 : |spatialWalshBasis 3 s| = 1 := by
        rw [spatialWalshBasis_apply, abs_walshFun]
      rw [h0, abs_zero] at h1
      norm_num at h1
    rw [hempty, measure_empty]
  have hU4 : MemLp spatialWitnessU 4 (samplingMeasure spatialUnitDomain spatialUnitDensity) := by
    rw [spatialWitnessU_def]
    exact ((hb.memLp_four 0).add (hb.memLp_four 1)).add ((hb.memLp_four 2).const_mul 2)
  have hU_ne :
      ¬ (spatialWitnessU =ᵐ[samplingMeasure spatialUnitDomain spatialUnitDensity] 0) := by
    intro hae0
    have hc0 : basisCoeff (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessU 0 = 0 := by
      rw [basisCoeff_def]
      have hmul0 : (fun s ↦ spatialWitnessU s * spatialWalshBasis 0 s) =ᵐ[samplingMeasure
          spatialUnitDomain spatialUnitDensity] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae0] with s hs
        have hs0 : spatialWitnessU s = 0 := hs
        rw [hs0, zero_mul]
      rw [integral_congr_ae hmul0, integral_zero]
    have hc1 := basisCoeff_spatialWitnessU 0
    rw [hc0] at hc1
    norm_num at hc1
  exact dropOneAsympVar_lt_projAsympVar_of_finiteSupport_of_not_ae_zero
    (j := ⟨3, by decide⟩) (hb.memLp_four 3) hU4 hpos3 hU_ne 1 hj hfin

private lemma spatialWitness_sample_properties :
    IsIIDSample spatialWitnessLoc (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWitnessMeasure ∧
      iIndepFun spatialWitnessNoise spatialWitnessMeasure ∧
      (∀ i, Measurable (spatialWitnessNoise i)) ∧
      (∀ i, IdentDistrib (spatialWitnessNoise i) (spatialWitnessNoise 0)
        spatialWitnessMeasure spatialWitnessMeasure) ∧
      IndepFun (fun ω i ↦ spatialWitnessLoc i ω) (fun ω i ↦ spatialWitnessNoise i ω)
        spatialWitnessMeasure ∧
      MemLp (spatialWitnessNoise 0) 2 spatialWitnessMeasure ∧
      ∫ ω, spatialWitnessNoise 0 ω ∂spatialWitnessMeasure = 0 ∧
      ∫ ω, (spatialWitnessNoise 0 ω) ^ 2 ∂spatialWitnessMeasure = 1 ^ 2 := by
  let P₁ := Measure.infinitePi
    (Function.const ℕ (samplingMeasure spatialUnitDomain spatialUnitDensity))
  let P₂ := Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)
  have hS_base : IsIIDSample (fun (i : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 1)) ↦ x i)
      (samplingMeasure spatialUnitDomain spatialUnitDensity) P₁ :=
    isIIDSample_eval_infinitePi (samplingMeasure spatialUnitDomain spatialUnitDensity)
  have hE_base : IsIIDSample (fun (i : ℕ) (y : ℕ → ℝ) ↦ y i)
      TauCeti.Probability.rademacherMeasure P₂ :=
    isIIDSample_eval_rademacherMeasure
  let _ : IsProbabilityMeasure P₁ := hS_base.isProbabilityMeasure_left
  let _ : IsProbabilityMeasure P₂ := hE_base.isProbabilityMeasure_left
  have hfst : MeasurePreserving Prod.fst spatialWitnessMeasure P₁ := by
    rw [spatialWitnessMeasure_def]
    exact measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd spatialWitnessMeasure P₂ := by
    rw [spatialWitnessMeasure_def]
    exact measurePreserving_snd
  have hloc_meas : ∀ i, Measurable (spatialWitnessLoc i) := fun i ↦
    (measurable_pi_apply i).comp measurable_fst
  have hnoise_meas : ∀ i, Measurable (spatialWitnessNoise i) := fun i ↦
    (measurable_pi_apply i).comp measurable_snd
  have hloc_map : ∀ i, Measure.map (spatialWitnessLoc i) spatialWitnessMeasure =
      samplingMeasure spatialUnitDomain spatialUnitDensity := fun i ↦ by
    have hcomp : spatialWitnessLoc i =
        (fun x : ℕ → EuclideanSpace ℝ (Fin 1) ↦ x i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst.map_eq,
      hS_base.map_eq i]
  have hnoise_map : ∀ i, Measure.map (spatialWitnessNoise i) spatialWitnessMeasure =
      TauCeti.Probability.rademacherMeasure := fun i ↦ by
    have hcomp : spatialWitnessNoise i = (fun y : ℕ → ℝ ↦ y i) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd, hsnd.map_eq,
      hE_base.map_eq i]
  have hloc_indep : iIndepFun spatialWitnessLoc spatialWitnessMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hsets
    have hinter : (⋂ i ∈ s, spatialWitnessLoc i ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ s, (fun x : ℕ → EuclideanSpace ℝ (Fin 1) ↦ x i) ⁻¹' sets i) := by
      ext ω; simp [spatialWitnessLoc_apply]
    have hmeas_inter : MeasurableSet
        (⋂ i ∈ s, (fun x : ℕ → EuclideanSpace ℝ (Fin 1) ↦ x i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter s fun i hi ↦ measurable_pi_apply i (hsets i hi)
    rw [hinter, hfst.measure_preimage hmeas_inter.nullMeasurableSet,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hS_base.iIndepFun s hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact (hfst.measure_preimage (measurable_pi_apply i (hsets i hi)).nullMeasurableSet).symm
  have hnoise_indep : iIndepFun spatialWitnessNoise spatialWitnessMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hsets
    have hinter : (⋂ i ∈ s, spatialWitnessNoise i ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ s, (fun y : ℕ → ℝ ↦ y i) ⁻¹' sets i) := by
      ext ω; simp [spatialWitnessNoise_apply]
    have hmeas_inter : MeasurableSet (⋂ i ∈ s, (fun y : ℕ → ℝ ↦ y i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter s fun i hi ↦ measurable_pi_apply i (hsets i hi)
    rw [hinter, hsnd.measure_preimage hmeas_inter.nullMeasurableSet,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hE_base.iIndepFun s hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact (hsnd.measure_preimage (measurable_pi_apply i (hsets i hi)).nullMeasurableSet).symm
  have hS_iid : IsIIDSample spatialWitnessLoc
      (samplingMeasure spatialUnitDomain spatialUnitDensity) spatialWitnessMeasure :=
    isIIDSample_iff.mpr ⟨hloc_indep, hloc_meas, hloc_map⟩
  have hE_iid : IsIIDSample spatialWitnessNoise TauCeti.Probability.rademacherMeasure
      spatialWitnessMeasure :=
    isIIDSample_iff.mpr ⟨hnoise_indep, hnoise_meas, hnoise_map⟩
  have hSE_indep : IndepFun (fun ω i ↦ spatialWitnessLoc i ω) (fun ω i ↦ spatialWitnessNoise i ω)
      spatialWitnessMeasure := by
    rw [spatialWitnessMeasure_def]
    exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hrad_L2 : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  have hnoise0_mp : MeasurePreserving (spatialWitnessNoise 0) spatialWitnessMeasure
      TauCeti.Probability.rademacherMeasure :=
    ⟨hnoise_meas 0, hnoise_map 0⟩
  have hnoise0_L2 : MemLp (spatialWitnessNoise 0) 2 spatialWitnessMeasure :=
    hrad_L2.comp_measurePreserving hnoise0_mp
  have hnoise0_mean : ∫ ω, spatialWitnessNoise 0 ω ∂spatialWitnessMeasure = 0 := by
    have h1 := integral_map (hnoise_meas 0).aemeasurable (f := (id : ℝ → ℝ))
      (aestronglyMeasurable_id (μ := Measure.map (spatialWitnessNoise 0) spatialWitnessMeasure))
    rw [hnoise_map 0] at h1
    simpa using h1.symm
  have hnoise0_var : ∫ ω, (spatialWitnessNoise 0 ω) ^ 2 ∂spatialWitnessMeasure = 1 ^ 2 := by
    have h1 := integral_map (hnoise_meas 0).aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      ((measurable_id.pow_const 2).aestronglyMeasurable
        (μ := Measure.map (spatialWitnessNoise 0) spatialWitnessMeasure))
    rw [hnoise_map 0] at h1
    rw [← h1, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    norm_num
  exact ⟨hS_iid, hnoise_indep, hnoise_meas, fun i ↦ hE_iid.identDistrib i 0, hSE_indep,
    hnoise0_L2, hnoise0_mean, hnoise0_var⟩

/-- **Joint spatial non-vacuity witness**: on the compact spatial domain
`spatialUnitDomain = [0, 1] ⊆ EuclideanSpace ℝ (Fin 1)` with strictly positive density
`spatialUnitDensity ≡ 1`, Walsh `L⁴` orthonormal basis `spatialWalshBasis`, exposure
`spatialWitnessX`, confounder `spatialWitnessU`, truncation level `d = 5`, and i.i.d.
location–Rademacher product measure `spatialWitnessMeasure`, all standing assumptions and main
conclusions of the paper hold simultaneously:
1. `spatialUnitDomain` is compact, `spatialUnitDensity > 0` on `spatialUnitDomain`, and both
   `samplingMeasure` and `spatialWitnessMeasure` are probability measures;
2. `spatialWalshBasis` forms an `IsSpatialL4Basis`;
3. `HasDirectionOfNoConfounding` holds;
4. `SatisfiesPluralityRule` holds while the majority rule fails (`4 < 2 * 2` is false), proving
   that plurality is strictly weaker than majority;
5. at the unconfounded direction `j = 3`, `dropOneAsympVar < projAsympVar`;
6. there exists a bandwidth threshold `h₀ > 0` below which both `projCandidateEst` and
   `dropOneCandidateEst` basis-voting `tentKernel` mode estimators converge in probability to `β`;
7. at `j = 3`, both `projCandidateEst` and `dropOneCandidateEst` are `√n`-asymptotically normal
   with non-degenerate Gaussian limit laws of variances `projAsympVar` and `dropOneAsympVar`. -/
theorem spatialWitness_joint_nonvacuity (β : ℝ) :
    IsCompact spatialUnitDomain ∧
      (∀ s ∈ spatialUnitDomain, 0 < spatialUnitDensity s) ∧
      IsProbabilityMeasure (samplingMeasure spatialUnitDomain spatialUnitDensity) ∧
      IsProbabilityMeasure spatialWitnessMeasure ∧
      IsSpatialL4Basis (samplingMeasure spatialUnitDomain spatialUnitDensity) spatialWalshBasis ∧
      HasDirectionOfNoConfounding (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU ∧
      SatisfiesPluralityRule (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5 ∧
      ¬ ((exposureSupportIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX 5).card <
          2 * (unconfoundedIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX spatialWitnessU 5).card) ∧
      dropOneAsympVar (samplingMeasure spatialUnitDomain spatialUnitDensity)
          spatialWalshBasis spatialWitnessX spatialWitnessU 1 5 3 <
        projAsympVar (samplingMeasure spatialUnitDomain spatialUnitDensity)
          spatialWalshBasis spatialWitnessX spatialWitnessU 1 3 ∧
      (∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
        TendstoInMeasure spatialWitnessMeasure
          (basisVotingModeEst (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX 5
            (fun n k ω ↦ projCandidateEst β spatialWitnessX spatialWitnessU spatialWalshBasis
              spatialWitnessLoc spatialWitnessNoise k.1 n ω) tentKernel bandwidth)
          atTop (fun _ ↦ β) ∧
        TendstoInMeasure spatialWitnessMeasure
          (basisVotingModeEst (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX 5
            (fun n k ω ↦ dropOneCandidateEst β spatialWitnessX spatialWitnessU spatialWalshBasis
              spatialWitnessLoc spatialWitnessNoise 5 k.1 n ω) tentKernel bandwidth)
          atTop (fun _ ↦ β)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (projCandidateEst β spatialWitnessX spatialWitnessU spatialWalshBasis
            spatialWitnessLoc spatialWitnessNoise 3 n ω - β))
        atTop (id : ℝ → ℝ) (fun _ ↦ spatialWitnessMeasure)
        (gaussianReal 0
          (projAsympVar (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX spatialWitnessU 1 3).toNNReal) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (dropOneCandidateEst β spatialWitnessX spatialWitnessU spatialWalshBasis
            spatialWitnessLoc spatialWitnessNoise 5 ⟨3, by decide⟩ n ω - β))
        atTop (id : ℝ → ℝ) (fun _ ↦ spatialWitnessMeasure)
        (gaussianReal 0
          (dropOneAsympVar (samplingMeasure spatialUnitDomain spatialUnitDensity)
            spatialWalshBasis spatialWitnessX spatialWitnessU 1 5 3).toNNReal) := by
  have hb := isSpatialL4Basis_spatialWalshBasis
  obtain ⟨hpl, hnot_maj⟩ := satisfiesPlurality_and_not_majority_spatialWitness
  obtain ⟨hS, hε_indep, hε_meas, hε_ident, hSε, hε_L2, hε_mean, hε_var⟩ :=
    spatialWitness_sample_properties
  have hX_meas : Measurable spatialWitnessX := by
    rw [spatialWitnessX_def]
    exact ((((hb.measurable 1).const_mul 2).add ((hb.measurable 2).const_mul 3)).add
      (hb.measurable 3)).add (hb.measurable 4)
  have hU_meas : Measurable spatialWitnessU := by
    rw [spatialWitnessU_def]
    exact ((hb.measurable 0).add (hb.measurable 1)).add ((hb.measurable 2).const_mul 2)
  have hX_L4 :
      MemLp spatialWitnessX 4 (samplingMeasure spatialUnitDomain spatialUnitDensity) := by
    rw [spatialWitnessX_def]
    exact ((((hb.memLp_four 1).const_mul 2).add ((hb.memLp_four 2).const_mul 3)).add
      (hb.memLp_four 3)).add (hb.memLp_four 4)
  have hU_L4 :
      MemLp spatialWitnessU 4 (samplingMeasure spatialUnitDomain spatialUnitDensity) := by
    rw [spatialWitnessU_def]
    exact ((hb.memLp_four 0).add (hb.memLp_four 1)).add ((hb.memLp_four 2).const_mul 2)
  have hdnc : HasDirectionOfNoConfounding (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessX spatialWitnessU :=
    hpl.hasDirectionOfNoConfounding
  obtain ⟨ht_lip, _, ht_nonneg, ht_supp, ht_unimodal⟩ := tentKernel_properties
  obtain ⟨h₁, hh₁_pos, hh₁⟩ := exists_bandwidth_tendstoInMeasure_basisVotingModeEst_proj
    hb hX_meas hX_L4 hU_meas hU_L4 hpl hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean
    β ht_lip ht_nonneg ht_unimodal zero_lt_one ht_supp
  obtain ⟨h₂, hh₂_pos, hh₂⟩ := exists_bandwidth_tendstoInMeasure_basisVotingModeEst_dropOne
    hb hX_meas hX_L4 hU_meas hU_L4 hpl hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean
    β ht_lip ht_nonneg ht_unimodal zero_lt_one ht_supp
  have hj3_unc : (⟨3, by decide⟩ : Fin 5) ∈
      unconfoundedIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX spatialWitnessU 5 := by
    rw [unconfoundedIndices_spatialWitness]
    simp
  have hj3_exp : (⟨3, by decide⟩ : Fin 5) ∈
      exposureSupportIndices (samplingMeasure spatialUnitDomain spatialUnitDensity)
        spatialWalshBasis spatialWitnessX 5 := by
    rw [exposureSupportIndices_spatialWitness]
    simp
  have hrat3 : confounderExposureRatio (samplingMeasure spatialUnitDomain spatialUnitDensity)
      spatialWalshBasis spatialWitnessX spatialWitnessU (⟨3, by decide⟩ : Fin 5) = 0 := by
    rw [confounderExposureRatio_apply, (mem_unconfoundedIndices_iff.mp hj3_unc).2, zero_div]
  have hclt_proj := tendstoInDistribution_projCandidateEst hb hX_meas hX_L4 hU_meas hU_L4
    hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean hε_var β hj3_exp HasLaw.id
  rw [hrat3, add_zero] at hclt_proj
  have hclt_drop := tendstoInDistribution_dropOneCandidateEst hb hX_meas hX_L4 hU_meas hU_L4
    hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean hε_var β hj3_unc HasLaw.id
  refine ⟨isCompact_spatialUnitDomain, fun _ _ ↦ zero_lt_one, inferInstance, inferInstance, hb,
    hdnc, hpl, hnot_maj, dropOneAsympVar_lt_projAsympVar_spatialWitness,
    ⟨min h₁ h₂, lt_min hh₁_pos hh₂_pos, fun bandwidth hb_pos hb_le ↦
      ⟨(hh₁ bandwidth hb_pos (hb_le.trans (min_le_left h₁ h₂))).2,
       (hh₂ bandwidth hb_pos (hb_le.trans (min_le_right h₁ h₂))).2⟩⟩,
    hclt_proj, hclt_drop⟩

end SpatialWitness

end Papers.arxiv_2510_22464

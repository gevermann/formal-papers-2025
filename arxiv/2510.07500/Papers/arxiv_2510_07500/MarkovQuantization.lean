module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2510_07500.Quantization

import PaperLib.Probability.SteinMethod.WeightedPoisson
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Invariance

/-!
# SurpMark Markov Quantization Error Bounds and Threshold Partition Counterexample

Formalization of the Markov chain discretization error framework and threshold-quantizer
counterexample for Proposition 3.1 (`prop:quant-error`) and Appendix D.2.4 of
`arXiv:2510.07500v1` (*Black-Box Detection of LLM-Generated Text Using Generalized
Jensen-Shannon Divergence*), under standard Lean axioms. The companion module
`Papers/arxiv-2510.07500/MarkovQuantizationBound.lean` establishes the sharp repaired
positive $O(1 / k)$ quantization bound (`uniform_partition_markov_gjs_quantization_bound`).

## Main declarations

* **Total-variation Lipschitz Markov kernels** (Assumption D.4, `assumption:tx-lip`):
  `IsTVLipschitzKernel` (defined via canonical `ProbabilityTheory.probTvDist`) together with
  measurable-set and partition bounds (`abs_measureReal_sub_le_probTvDist`,
  `sum_abs_measureReal_sub_le_two_mul_probTvDist`).
* **Continuous and intermediate Markov GJS divergences** (Appendix D.2.4,
  `example_paper.tex:L1699–L1716`):
  `kernelMarkovGJS`, `binAvgKernelMeasure`, `intermediateMarkovGJS`,
  `kernelMarkovGJS_triangle_le`, and `intermediateMarkovGJS_sub_markovGJS_le`, defined via
  general `csiszarFDiv` without requiring absolute continuity.
* **GJS perspective, boundedness, integrability, density bridges, and non-AC witness**:
  `fJS_nonneg`, `gjsPerspective_mul_nonneg_left`, `gjsPerspective_add_le`,
  `gjsPerspective_le_linear`, `measurable_gjsPerspective`, `measurable_fJS`,
  `gjsPerspective_setIntegral_le`, `csiszarFDiv_fJS_le_log_two`,
  `integrable_toReal_csiszarFDiv_fJS`, `toReal_csiszarFDiv_fJS_withDensity`,
  `toReal_fDiv_fJS_withDensity`, and `kernelMarkovGJS_dirac_zero_one`.
* **Counterexample to unconditional Proposition 3.1** (`errata_prop_quant_error_counterexample`):
  explicit $k$-independent probability measures $P \ll Q$ and $Q \ll P$ on $(0, 1]$ whose
  state-independent Markov kernels satisfy `IsTVLipschitzKernel` with $L_P = L_Q = 0$, yet every
  $k$-bin threshold quantizer incurs $\Omega(k^{-1/2})$ GJS discretization error.

## Source correspondence

* `example_paper.tex`:
  - Section 3.2 (`\label{prop:quant-error}`, `example_paper.tex:L438–L443`).
  - Appendix D.2.1 (`\label{assumption:tx-lip}`, `example_paper.tex:L1378–L1383`).
  - Appendix D.2.4 (`\label{sec:proof-quant-error}`, `example_paper.tex:L1695–L1773`).
* Proposition 3.1 (`\label{prop:quant-error}`) and `example_paper.tex:L1717` apply
  Proposition D.5 (which produces row-dependent Borel level-set partitions of size $\le 2 k$) as
  if a single shared $k$-bin threshold interval quantizer $B_i = [b_i, b_{i+1})$ achieved
  $O(1 / k)$ discretization error without spatial regularity of the transition densities; refuted
  by `errata_prop_quant_error_counterexample` and repaired under bounded Lipschitz transition
  densities in `Papers/arxiv-2510.07500/MarkovQuantizationBound.lean`
  (`uniform_partition_markov_gjs_quantization_bound`).
-/

public section

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_07500

section TVLipschitzKernels

/-- For probability measures `μ, ν` on `ℝ` and a measurable set `E`, `|μ.real E - ν.real E|` is
bounded above by the canonical total variation distance `ProbabilityTheory.probTvDist μ ν`. -/
theorem abs_measureReal_sub_le_probTvDist (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {E : Set ℝ} (hE : MeasurableSet E) :
    |μ.real E - ν.real E| ≤ ProbabilityTheory.probTvDist μ ν := by
  rw [ProbabilityTheory.probTvDist_def]
  have h := MeasureTheory.abs_measureReal_sub_le_tvDist_div_two (μ := μ) (ν := ν) hE
  linarith

/-- Over any finite pairwise-disjoint measurable family `B : Fin k → Set ℝ`, the $\ell^1$
discrepancy of probability measures `μ.real` and `ν.real` is at most
`2 * ProbabilityTheory.probTvDist μ ν`. -/
theorem sum_abs_measureReal_sub_le_two_mul_probTvDist {k : ℕ} (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Fin k → Set ℝ}
    (hmeas : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∑ i : Fin k, |μ.real (B i) - ν.real (B i)| ≤ 2 * ProbabilityTheory.probTvDist μ ν := by
  classical
  let posSet : Finset (Fin k) := Finset.univ.filter fun i ↦ ν.real (B i) ≤ μ.real (B i)
  let negSet : Finset (Fin k) := Finset.univ.filter fun i ↦ ¬ ν.real (B i) ≤ μ.real (B i)
  have hsplit : ∑ i : Fin k, |μ.real (B i) - ν.real (B i)| =
      (∑ i ∈ posSet, |μ.real (B i) - ν.real (B i)|) +
      (∑ i ∈ negSet, |μ.real (B i) - ν.real (B i)|) := by
    simpa [posSet, negSet] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ν.real (B i) ≤ μ.real (B i))
        (fun i ↦ |μ.real (B i) - ν.real (B i)|)).symm
  have hpos_sum : ∑ i ∈ posSet, |μ.real (B i) - ν.real (B i)| ≤
      ProbabilityTheory.probTvDist μ ν := by
    have heq : ∑ i ∈ posSet, |μ.real (B i) - ν.real (B i)| =
        μ.real (⋃ i ∈ posSet, B i) - ν.real (⋃ i ∈ posSet, B i) := by
      have h1 : ∀ i ∈ posSet, |μ.real (B i) - ν.real (B i)| = μ.real (B i) - ν.real (B i) :=
        fun i hi ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
        measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i),
        measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i)]
    rw [heq]
    exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist μ ν
      (posSet.measurableSet_biUnion fun i _ ↦ hmeas i))
  have hneg_sum : ∑ i ∈ negSet, |μ.real (B i) - ν.real (B i)| ≤
      ProbabilityTheory.probTvDist μ ν := by
    have heq : ∑ i ∈ negSet, |μ.real (B i) - ν.real (B i)| =
        ν.real (⋃ i ∈ negSet, B i) - μ.real (⋃ i ∈ negSet, B i) := by
      have h1 : ∀ i ∈ negSet, |μ.real (B i) - ν.real (B i)| = ν.real (B i) - μ.real (B i) :=
        fun i hi ↦ by
          have hlt : μ.real (B i) < ν.real (B i) := not_le.mp (Finset.mem_filter.mp hi).2
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
        measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i),
        measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i)]
    rw [heq, ProbabilityTheory.probTvDist_comm]
    exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist ν μ
      (negSet.measurableSet_biUnion fun i _ ↦ hmeas i))
  linarith

/-- **Assumption D.4 (`assumption:tx-lip`)**: total-variation Lipschitz Markov kernel on `ℝ`. -/
def IsTVLipschitzKernel (κ : Kernel ℝ ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x x' : ℝ, ProbabilityTheory.probTvDist (κ x) (κ x') ≤ L * |x - x'|

theorem isTVLipschitzKernel_def (κ : Kernel ℝ ℝ) (L : ℝ) :
    IsTVLipschitzKernel κ L =
      (0 ≤ L ∧ ∀ x x' : ℝ, ProbabilityTheory.probTvDist (κ x) (κ x') ≤ L * |x - x'|) := by
  rfl

@[simp]
theorem isTVLipschitzKernel_iff (κ : Kernel ℝ ℝ) (L : ℝ) :
    IsTVLipschitzKernel κ L ↔
      0 ≤ L ∧ ∀ x x' : ℝ, ProbabilityTheory.probTvDist (κ x) (κ x') ≤ L * |x - x'| :=
  Iff.rfl

theorem isTVLipschitzKernel_const (μ : Measure ℝ) :
    IsTVLipschitzKernel (Kernel.const ℝ μ) 0 := by
  refine ⟨le_rfl, fun x x' ↦ ?_⟩
  simp [ProbabilityTheory.probTvDist_self]

end TVLipschitzKernels

section ContinuousAndIntermediateMarkovGJS

/-- Continuous population Markov generalized Jensen–Shannon divergence
(Appendix D.2.4, `example_paper.tex:L1699`):
`𝒟_GJS(S_P, S_Q) = ∫ x, (csiszarFDiv (fJS w) (S_P(· | x)) (S_Q(· | x))).toReal dρ_Q(x)`. -/
noncomputable def kernelMarkovGJS (S_P S_Q : Kernel ℝ ℝ) (ρ_Q : Measure ℝ) (α : ℝ) : ℝ :=
  ∫ x, (csiszarFDiv (fJS (gjsWeight α)) (S_P x) (S_Q x)).toReal ∂ρ_Q

theorem kernelMarkovGJS_def (S_P S_Q : Kernel ℝ ℝ) (ρ_Q : Measure ℝ) (α : ℝ) :
    kernelMarkovGJS S_P S_Q ρ_Q α =
      ∫ x, (csiszarFDiv (fJS (gjsWeight α)) (S_P x) (S_Q x)).toReal ∂ρ_Q := by rfl

/-- Bin-averaged conditional kernel measure `S(· | i) = 𝔼_{x ~ ρ_Q(· | B_i)}[κ(· | x)]`
(Appendix D.2.4, `example_paper.tex:L1709`), defaulting cleanly to `0` on null-mass bins
`ρ_Q(B_i) = 0`. -/
noncomputable def binAvgKernelMeasure {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_Q : Measure ℝ) (κ : Kernel ℝ ℝ) (i : Fin k) : Measure ℝ :=
  if ρ_Q (intervalBin hk b i) = 0 then 0
  else (ρ_Q (intervalBin hk b i))⁻¹ • ((ρ_Q.restrict (intervalBin hk b i)).bind κ)

theorem binAvgKernelMeasure_def {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_Q : Measure ℝ) (κ : Kernel ℝ ℝ) (i : Fin k) :
    binAvgKernelMeasure hk b ρ_Q κ i =
      if ρ_Q (intervalBin hk b i) = 0 then 0
      else (ρ_Q (intervalBin hk b i))⁻¹ • ((ρ_Q.restrict (intervalBin hk b i)).bind κ) := by rfl

theorem binAvgKernelMeasure_of_eq_zero {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_Q : Measure ℝ) (κ : Kernel ℝ ℝ) {i : Fin k} (h0 : ρ_Q (intervalBin hk b i) = 0) :
    binAvgKernelMeasure hk b ρ_Q κ i = 0 := by
  rw [binAvgKernelMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

theorem binAvgKernelMeasure_of_ne_zero {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_Q : Measure ℝ) (κ : Kernel ℝ ℝ) {i : Fin k} (hne : ρ_Q (intervalBin hk b i) ≠ 0) :
    binAvgKernelMeasure hk b ρ_Q κ i =
      (ρ_Q (intervalBin hk b i))⁻¹ • ((ρ_Q.restrict (intervalBin hk b i)).bind κ) := by
  rw [binAvgKernelMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

theorem isProbabilityMeasure_binAvgKernelMeasure {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_Q : Measure ℝ) [IsFiniteMeasure ρ_Q] (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {i : Fin k}
    (hne : ρ_Q (intervalBin hk b i) ≠ 0) :
    IsProbabilityMeasure (binAvgKernelMeasure hk b ρ_Q κ i) := by
  refine ⟨?_⟩
  rw [binAvgKernelMeasure_of_ne_zero hk b ρ_Q κ hne, smul_apply, smul_eq_mul,
    Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp only [measure_univ, lintegral_one, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hne (measure_ne_top ρ_Q _)

theorem measureReal_binAvgKernelMeasure {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_Q : Measure ℝ) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {i : Fin k}
    (hne : ρ_Q.real (intervalBin hk b i) ≠ 0) {E : Set ℝ} (hE : MeasurableSet E) :
    (binAvgKernelMeasure hk b ρ_Q κ i).real E =
      (∫ x in intervalBin hk b i, (κ x).real E ∂ρ_Q) / ρ_Q.real (intervalBin hk b i) := by
  have hm_ne : ρ_Q (intervalBin hk b i) ≠ 0 := fun h ↦ hne (by simp [Measure.real, h])
  rw [binAvgKernelMeasure_of_ne_zero hk b ρ_Q κ hm_ne, Measure.real, smul_apply,
    smul_eq_mul, Measure.bind_apply hE κ.aemeasurable, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, div_eq_inv_mul]
  congr 1
  simp_rw [Measure.real]
  exact (integral_toReal (Kernel.measurable_coe κ hE).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)).symm

/-- Intermediate semi-discrete Markov generalized Jensen–Shannon divergence `𝒟_GJS(U_P, U_Q)`
(Appendix D.2.4, `example_paper.tex:L1707`). -/
noncomputable def intermediateMarkovGJS {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P S_Q : Kernel ℝ ℝ) (ρ_Q : Measure ℝ) (α : ℝ) : ℝ :=
  ∑ i : Fin k, quantizedStationaryWeight hk b ρ_Q i *
    (csiszarFDiv (fJS (gjsWeight α)) (binAvgKernelMeasure hk b ρ_Q S_P i)
      (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal

theorem intermediateMarkovGJS_def {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P S_Q : Kernel ℝ ℝ) (ρ_Q : Measure ℝ) (α : ℝ) :
    intermediateMarkovGJS hk b S_P S_Q ρ_Q α =
      ∑ i : Fin k, quantizedStationaryWeight hk b ρ_Q i *
        (csiszarFDiv (fJS (gjsWeight α)) (binAvgKernelMeasure hk b ρ_Q S_P i)
          (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal := by rfl

/-- **Triangle decomposition (`example_paper.tex:L1711`)** splitting Markov discretization error
into state-aggregation error `|𝒟_GJS(S_P, S_Q) - 𝒟_GJS(U_P, U_Q)|` and output-binning error
`|𝒟_GJS(U_P, U_Q) - 𝒟_GJS(M_P, M_Q)|`. -/
theorem kernelMarkovGJS_triangle_le {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P S_Q : Kernel ℝ ℝ) (ρ_P ρ_Q : Measure ℝ) (α : ℝ) :
    |kernelMarkovGJS S_P S_Q ρ_Q α -
        markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
          (quantizedTransitionMatrix hk b S_Q ρ_Q) α
          (quantizedStationaryWeight hk b ρ_Q)| ≤
      |kernelMarkovGJS S_P S_Q ρ_Q α - intermediateMarkovGJS hk b S_P S_Q ρ_Q α| +
      |intermediateMarkovGJS hk b S_P S_Q ρ_Q α -
        markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
          (quantizedTransitionMatrix hk b S_Q ρ_Q) α
          (quantizedStationaryWeight hk b ρ_Q)| :=
  abs_sub_le _ _ _

/-- **Row-wise output-binning bound (`example_paper.tex:L1716`, `\label{eq:U-M-result-2}`)**:
bounds `|𝒟_GJS(U_P, U_Q) - 𝒟_GJS(M_P, M_Q)|` by the `π_Q`-weighted row-wise discretization
error. -/
theorem intermediateMarkovGJS_sub_markovGJS_le {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P S_Q : Kernel ℝ ℝ) (ρ_P ρ_Q : Measure ℝ) (α : ℝ) :
    |intermediateMarkovGJS hk b S_P S_Q ρ_Q α -
        markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
          (quantizedTransitionMatrix hk b S_Q ρ_Q) α
          (quantizedStationaryWeight hk b ρ_Q)| ≤
      ∑ i : Fin k, quantizedStationaryWeight hk b ρ_Q i *
        |(csiszarFDiv (fJS (gjsWeight α)) (binAvgKernelMeasure hk b ρ_Q S_P i)
            (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal -
          gjsDiv (fun j ↦ quantizedTransitionMatrix hk b S_P ρ_P i j)
            (fun j ↦ quantizedTransitionMatrix hk b S_Q ρ_Q i j) α| := by
  rw [intermediateMarkovGJS_def, markovGJS_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul, quantizedStationaryWeight_apply, abs_of_nonneg measureReal_nonneg]

end ContinuousAndIntermediateMarkovGJS

section GJSDensityHelpers

theorem fJS_nonneg {w t : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht : 0 ≤ t) :
    0 ≤ fJS w t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [fJS_zero]
    rcases eq_or_lt_of_le (sub_nonneg.mpr hw1) with h1w0 | h1w_pos
    · simp [← h1w0]
    · exact mul_nonneg h1w_pos.le (Real.log_nonneg ((one_le_div h1w_pos).mpr (by linarith)))
  · have h := gjsPerspective_nonneg hw0 hw1 ht_pos.le zero_le_one
    rwa [gjsPerspective_eq_mul_fJS one_ne_zero, one_mul, div_one] at h

theorem gjsPerspective_mul_nonneg_left {w c p q : ℝ} (hc : 0 ≤ c) :
    gjsPerspective w (c * p) (c * q) = c * gjsPerspective w p q := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [gjsPerspective_def]
  · rw [gjsPerspective_def, gjsPerspective_def]
    have hden : w * (c * p) + (1 - w) * (c * q) = c * (w * p + (1 - w) * q) := by ring
    rw [hden, mul_div_mul_left p _ hc_pos.ne', mul_div_mul_left q _ hc_pos.ne']
    ring

private lemma log_sum_term_le {u₁ u₂ m₁ m₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (h1 : u₁ = 0 ∨ 0 < m₁) (h2 : u₂ = 0 ∨ 0 < m₂) :
    (u₁ + u₂) * Real.log ((u₁ + u₂) / (m₁ + m₂)) ≤
      u₁ * Real.log (u₁ / m₁) + u₂ * Real.log (u₂ / m₂) := by
  rcases eq_or_lt_of_le (add_nonneg hu₁ hu₂) with hu0 | hu_pos
  · have h10 : u₁ = 0 := by linarith
    have h20 : u₂ = 0 := by linarith
    simp [h10, h20]
  · have hm_pos : 0 < m₁ + m₂ := by
      rcases eq_or_lt_of_le hu₁ with rfl | h1p
      · have h2p : 0 < u₂ := by linarith
        exact add_pos_of_nonneg_of_pos hm₁ (h2.resolve_left h2p.ne')
      · exact add_pos_of_pos_of_nonneg (h1.resolve_left h1p.ne') hm₂
    have hpart : ∀ u m : ℝ, 0 ≤ u → 0 ≤ m → (u = 0 ∨ 0 < m) →
        u * Real.log ((u₁ + u₂) / (m₁ + m₂)) - u * Real.log (u / m) ≤
          m * ((u₁ + u₂) / (m₁ + m₂)) - u := by
      intro u m hu hm hm_or
      rcases eq_or_lt_of_le hu with rfl | hu_p
      · simp only [zero_mul, sub_zero]
        exact mul_nonneg hm (div_nonneg hu_pos.le hm_pos.le)
      · have hm_p : 0 < m := hm_or.resolve_left hu_p.ne'
        have harg : 0 < (m / u) * ((u₁ + u₂) / (m₁ + m₂)) :=
          mul_pos (div_pos hm_p hu_p) (div_pos hu_pos hm_pos)
        have hlog := Real.log_le_sub_one_of_pos harg
        have hlog_eq : Real.log ((m / u) * ((u₁ + u₂) / (m₁ + m₂))) =
            Real.log ((u₁ + u₂) / (m₁ + m₂)) - Real.log (u / m) := by
          rw [Real.log_mul (div_pos hm_p hu_p).ne' (div_pos hu_pos hm_pos).ne',
            ← inv_div u m, Real.log_inv]
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hu_p.le
        have hrhs : u * ((m / u) * ((u₁ + u₂) / (m₁ + m₂)) - 1) =
            m * ((u₁ + u₂) / (m₁ + m₂)) - u := by field_simp [hu_p.ne']
        linarith
    have hp1 := hpart u₁ m₁ hu₁ hm₁ h1
    have hp2 := hpart u₂ m₂ hu₂ hm₂ h2
    have hcancel : (m₁ + m₂) * ((u₁ + u₂) / (m₁ + m₂)) = u₁ + u₂ :=
      mul_div_cancel₀ _ hm_pos.ne'
    linarith

theorem gjsPerspective_add_le {w p₁ p₂ q₁ q₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    gjsPerspective w (p₁ + p₂) (q₁ + q₂) ≤
      gjsPerspective w p₁ q₁ + gjsPerspective w p₂ q₂ := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  set m₁ := w * p₁ + (1 - w) * q₁
  set m₂ := w * p₂ + (1 - w) * q₂
  have hm₁ : 0 ≤ m₁ := add_nonneg (mul_nonneg hw0.le hp₁) (mul_nonneg h1w.le hq₁)
  have hm₂ : 0 ≤ m₂ := add_nonneg (mul_nonneg hw0.le hp₂) (mul_nonneg h1w.le hq₂)
  have hp_or₁ : p₁ = 0 ∨ 0 < m₁ := by
    rcases eq_or_lt_of_le hp₁ with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (add_pos_of_pos_of_nonneg (mul_pos hw0 hpos) (mul_nonneg h1w.le hq₁))
  have hp_or₂ : p₂ = 0 ∨ 0 < m₂ := by
    rcases eq_or_lt_of_le hp₂ with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (add_pos_of_pos_of_nonneg (mul_pos hw0 hpos) (mul_nonneg h1w.le hq₂))
  have hq_or₁ : q₁ = 0 ∨ 0 < m₁ := by
    rcases eq_or_lt_of_le hq₁ with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (add_pos_of_nonneg_of_pos (mul_nonneg hw0.le hp₁) (mul_pos h1w hpos))
  have hq_or₂ : q₂ = 0 ∨ 0 < m₂ := by
    rcases eq_or_lt_of_le hq₂ with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (add_pos_of_nonneg_of_pos (mul_nonneg hw0.le hp₂) (mul_pos h1w hpos))
  have hL := mul_le_mul_of_nonneg_left (log_sum_term_le hp₁ hp₂ hm₁ hm₂ hp_or₁ hp_or₂) hw0.le
  have hR := mul_le_mul_of_nonneg_left (log_sum_term_le hq₁ hq₂ hm₁ hm₂ hq_or₁ hq_or₂) h1w.le
  rw [gjsPerspective_def, gjsPerspective_def, gjsPerspective_def,
    show w * (p₁ + p₂) + (1 - w) * (q₁ + q₂) = m₁ + m₂ by dsimp [m₁, m₂]; ring]
  linarith

theorem gjsPerspective_le_linear {w p q : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gjsPerspective w p q ≤
      -(w * Real.log w) * p + -((1 - w) * Real.log (1 - w)) * q := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  rw [gjsPerspective_def]
  set m := w * p + (1 - w) * q
  have h1 : w * p * Real.log (p / m) ≤ -(w * Real.log w) * p := by
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    · have hm_pos : 0 < m := add_pos_of_pos_of_nonneg (mul_pos hw0 hp_pos) (mul_nonneg h1w.le hq)
      have hdiv : p / m ≤ 1 / w := (div_le_div_iff₀ hm_pos hw0).mpr (by dsimp [m]; nlinarith)
      have hlog : Real.log (p / m) ≤ -Real.log w := by
        simpa [Real.log_div one_ne_zero hw0.ne', Real.log_one, zero_sub] using
          Real.log_le_log (div_pos hp_pos hm_pos) hdiv
      nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hw0.le hp_pos.le)]
  have h2 : (1 - w) * q * Real.log (q / m) ≤ -((1 - w) * Real.log (1 - w)) * q := by
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simp
    · have hm_pos : 0 < m := add_pos_of_nonneg_of_pos (mul_nonneg hw0.le hp) (mul_pos h1w hq_pos)
      have hdiv : q / m ≤ 1 / (1 - w) :=
        (div_le_div_iff₀ hm_pos h1w).mpr (by dsimp [m]; nlinarith)
      have hlog : Real.log (q / m) ≤ -Real.log (1 - w) := by
        simpa [Real.log_div one_ne_zero h1w.ne', Real.log_one, zero_sub] using
          Real.log_le_log (div_pos hq_pos hm_pos) hdiv
      nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg h1w.le hq_pos.le)]
  linarith

theorem measurable_gjsPerspective (w : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ gjsPerspective w z.1 z.2 := by
  have heq : (fun z : ℝ × ℝ ↦ gjsPerspective w z.1 z.2) = fun z : ℝ × ℝ ↦
      w * z.1 * Real.log (z.1 / (w * z.1 + (1 - w) * z.2)) +
        (1 - w) * z.2 * Real.log (z.2 / (w * z.1 + (1 - w) * z.2)) := by
    ext z; exact gjsPerspective_def w z.1 z.2
  rw [heq]; fun_prop

theorem measurable_fJS (w : ℝ) : Measurable (fJS w) := by
  have heq : fJS w = fun t : ℝ ↦
      w * t * Real.log (t / (w * t + 1 - w)) + (1 - w) * Real.log (1 / (w * t + 1 - w)) := by
    ext t; exact fJS_def w t
  rw [heq]; fun_prop

theorem gjsPerspective_setIntegral_le {w M : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {Q : Measure ℝ} [IsFiniteMeasure Q] {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_ub : ∀ y, ρ y ≤ M)
    {S : Set ℝ} (hS : MeasurableSet S) :
    gjsPerspective w ((Q.withDensity fun y ↦ ENNReal.ofReal (ρ y)).real S) (Q.real S) ≤
      ∫ y in S, gjsPerspective w (ρ y) 1 ∂Q := by
  have hreg := fJS_isRegularFDivGenerator hw0 hw1
  rw [isRegularFDivGenerator_def] at hreg
  rcases hreg with ⟨hcvx, _, hcont0, _, hdiff, _⟩
  set P := Q.withDensity fun y ↦ ENNReal.ofReal (ρ y)
  have hρ_int : Integrable ρ Q := by
    refine (integrable_const (max M 0)).mono' hρ_meas.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hρ_nn y)]
    exact (hρ_ub y).trans (le_max_left M 0)
  have hP_real : P.real S = ∫ y in S, ρ y ∂Q := by
    rw [Measure.real, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn
        (Filter.Eventually.of_forall hρ_nn),
      ENNReal.toReal_ofReal (integral_nonneg hρ_nn)]
  have hf_int : Integrable (fun y ↦ gjsPerspective w (ρ y) 1) Q := by
    have hc_meas : Measurable (fun y ↦ gjsPerspective w (ρ y) 1) :=
      (measurable_gjsPerspective w).comp (hρ_meas.prodMk measurable_const)
    set B := -(w * Real.log w) * max M 0 + -((1 - w) * Real.log (1 - w))
    refine (integrable_const B).mono' hc_meas.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (gjsPerspective_nonneg hw0.le hw1.le (hρ_nn y) zero_le_one)]
    have hw_coef : 0 ≤ -(w * Real.log w) := by
      nlinarith [Real.log_neg hw0 hw1]
    calc gjsPerspective w (ρ y) 1
        ≤ -(w * Real.log w) * ρ y + -((1 - w) * Real.log (1 - w)) * 1 :=
          gjsPerspective_le_linear hw0 hw1 (hρ_nn y) zero_le_one
      _ ≤ B := by
          dsimp [B]
          nlinarith [mul_le_mul_of_nonneg_left ((hρ_ub y).trans (le_max_left M 0)) hw_coef]
  by_cases hQS : Q.real S = 0
  · have hQm : Q S = 0 := (measureReal_eq_zero_iff (h := measure_ne_top Q S)).mp hQS
    have hPS : P.real S = 0 := by
      rw [hP_real, Measure.restrict_eq_zero.mpr hQm, integral_zero_measure]
    rw [hQS, hPS, gjsPerspective_self, Measure.restrict_eq_zero.mpr hQm, integral_zero_measure]
  · have hQS_pos : 0 < Q.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hQS)
    rw [gjsPerspective_eq_mul_fJS hQS]
    set t := P.real S / Q.real S
    have ht_nn : 0 ≤ t := div_nonneg measureReal_nonneg hQS_pos.le
    have h_integrand : ∀ y, gjsPerspective w (ρ y) 1 = fJS w (ρ y) := fun y ↦ by
      rw [gjsPerspective_eq_mul_fJS one_ne_zero, one_mul, div_one]
    simp_rw [h_integrand]
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · have hPS0 : P.real S = 0 := by
        have hm : t * Q.real S = P.real S := div_mul_cancel₀ _ hQS
        rw [← ht0, zero_mul] at hm; exact hm.symm
      have hρ_ae0 : ρ =ᵐ[Q.restrict S] 0 :=
        (integral_eq_zero_iff_of_nonneg hρ_nn hρ_int.integrableOn).mp (hP_real.symm.trans hPS0)
      have hf_ae : (fun y ↦ fJS w (ρ y)) =ᵐ[Q.restrict S] fun _ ↦ fJS w 0 := by
        filter_upwards [hρ_ae0] with y hy; simp [hy]
      rw [← ht0, integral_congr_ae hf_ae, setIntegral_const, smul_eq_mul]
    · set sl := deriv (fJS w) t
      have hsup_pos : ∀ u > 0, fJS w t + sl * (u - t) ≤ fJS w u := fun u hu ↦ by
        rcases lt_trichotomy u t with hlt | rfl | hgt
        · have hsl := hcvx.slope_le_deriv hu ht_pos hlt (hdiff t ht_pos).1
          rw [slope_def_field] at hsl
          have hm := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm
          linarith
        · simp
        · have hsl := hcvx.deriv_le_slope ht_pos hu hgt (hdiff t ht_pos).1
          rw [slope_def_field] at hsl
          have hm := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
          rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hm
          linarith
      have hsup0 : fJS w t + sl * (0 - t) ≤ fJS w 0 := by
        have hc : Continuous (fun u : ℝ ↦ fJS w t + sl * (u - t)) := by fun_prop
        exact le_of_tendsto_of_tendsto
          ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hcont0
          (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ hsup_pos u hu)
      have hsup : ∀ y, fJS w t + sl * (ρ y - t) ≤ fJS w (ρ y) := fun y ↦ by
        rcases eq_or_lt_of_le (hρ_nn y) with hy0 | hy_pos
        · simpa [← hy0] using hsup0
        · exact hsup_pos (ρ y) hy_pos
      have hfJS_int : Integrable (fun y ↦ fJS w (ρ y)) Q := by
        simpa [h_integrand] using hf_int
      have hsub_int : IntegrableOn (fun y ↦ ρ y - t) S Q :=
        hρ_int.integrableOn.sub (integrable_const t)
      have haff_int : IntegrableOn (fun y ↦ fJS w t + sl * (ρ y - t)) S Q :=
        (integrable_const (fJS w t)).add (hsub_int.const_mul sl)
      have hle := setIntegral_mono haff_int hfJS_int.integrableOn hsup
      rw [integral_add (integrable_const (fJS w t)) (hsub_int.const_mul sl),
        integral_const_mul, integral_sub hρ_int.integrableOn (integrable_const t),
        ← hP_real, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        show P.real S - Q.real S * t = 0 by dsimp [t]; rw [mul_div_cancel₀ _ hQS, sub_self],
        mul_zero, add_zero] at hle
      exact hle

private lemma convexOn_fJS {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ConvexOn ℝ (Set.Ioi 0) (fJS w) := by
  have h := fJS_isRegularFDivGenerator hw0 hw1
  rw [isRegularFDivGenerator_def] at h; exact h.1

private lemma tendsto_fJS_zero {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    Tendsto (fJS w) (𝓝[>] 0) (𝓝 (fJS w 0)) := by
  have h := fJS_isRegularFDivGenerator hw0 hw1
  rw [isRegularFDivGenerator_def] at h; exact h.2.2.1

private lemma fDivSubgrad_fJS {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    fDivSubgrad (fJS w) = 0 := by
  have hd_aff : HasDerivAt (fun s : ℝ ↦ w * s + 1 - w) w 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul w).add_const (1 - w)
  have hd_comp : HasDerivAt (fun s : ℝ ↦ (w * s + 1 - w) * Real.log (w * s + 1 - w))
      ((Real.log 1 + 1) * w) 1 := by
    have h1 : w * (1 : ℝ) + 1 - w = 1 := by ring
    simpa [Function.comp_def, h1] using
      (Real.hasDerivAt_mul_log (show w * (1 : ℝ) + 1 - w ≠ 0 by rw [h1]; exact one_ne_zero)).comp
        1 hd_aff
  have hd_rhs := ((Real.hasDerivAt_mul_log one_ne_zero).const_mul w).sub hd_comp
  have hev : fJS w =ᶠ[𝓝 1] fun s ↦
      w * (s * Real.log s) - (w * s + 1 - w) * Real.log (w * s + 1 - w) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    have hds : 0 < w * s + 1 - w := by nlinarith
    rw [fJS_def, Real.log_div hs.ne' hds.ne', Real.log_div one_ne_zero hds.ne', Real.log_one]; ring
  rw [show w * (Real.log 1 + 1) - (Real.log 1 + 1) * w = 0 by ring] at hd_rhs
  exact fDivSubgrad_eq_of_hasDerivAt (convexOn_fJS hw0 hw1) (hd_rhs.congr_of_eventuallyEq hev)

private lemma fDivIntegrand_fJS_eq {w t : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (ht : 0 ≤ t) :
    fDivIntegrand (fJS w) t = ENNReal.ofReal (fJS w t) := by
  rw [fDivIntegrand_def, fDivSubgrad_fJS hw0 hw1]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have ha0 : ∀ s > 0, (0 : ℝ) * (s - 1) ≤ fJS w s := fun s hs ↦ by
      simpa using fJS_nonneg hw0.le hw1.le hs.le
    have hcont_sh : Tendsto (fDivShifted (fJS w) 0) (𝓝[>] 0) (𝓝 (fDivShifted (fJS w) 0 0)) :=
      ((continuousOn_fDivShifted (convexOn_fJS hw0 hw1) (fJS_one w) ha0 0
        (by simp)).tendsto).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hev : fDivShifted (fJS w) 0 =ᶠ[𝓝[>] 0] fun s ↦ ENNReal.ofReal (fJS w s) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [fDivShifted_of_pos _ 0 hs, zero_mul, sub_zero]
    exact tendsto_nhds_unique (hcont_sh.congr' hev)
      ((ENNReal.continuous_ofReal.tendsto (fJS w 0)).comp (tendsto_fJS_zero hw0 hw1))
  · rw [fDivShifted_of_pos _ 0 ht_pos, zero_mul, sub_zero]

private lemma fDivRecession_fJS {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    fDivRecession (fJS w) = ENNReal.ofReal (w * Real.log (1 / w)) := by
  have hcvx := convexOn_fJS hw0 hw1
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (max B 0 ^ 2)).mono fun _ ht ↦
      (le_max_left B 0).trans (Real.le_sqrt_of_sq_le ht)
  have hlog_div0 : Tendsto (fun t : ℝ ↦ Real.log (w * t + 1 - w) / t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hsqrt_atTop :
        Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (w + 1) / Real.sqrt t) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      exact div_nonneg (Real.log_nonneg (by nlinarith)) (zero_le_one.trans ht1)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hm_pos : 0 < w * t + 1 - w := by nlinarith
      have hlog_le : Real.log (w * t + 1 - w) ≤ 2 * Real.sqrt (w * t + 1 - w) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
        have h2 : Real.log (w * t + 1 - w) = 2 * Real.log (Real.sqrt (w * t + 1 - w)) := by
          conv_lhs => rw [← Real.sq_sqrt hm_pos.le, Real.log_pow, Nat.cast_ofNat]
        linarith
      have hsqrt_le : Real.sqrt (w * t + 1 - w) ≤ Real.sqrt (w + 1) * Real.sqrt t := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hnum : Real.log (w * t + 1 - w) ≤ 2 * Real.sqrt (w + 1) * Real.sqrt t := by linarith
      refine (div_le_div_of_nonneg_right hnum ht_pos.le).trans_eq ?_
      field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
      rw [Real.sq_sqrt ht_pos.le]
  have hratio : Tendsto (fun t : ℝ ↦ t / (w * t + 1 - w)) atTop (𝓝 (1 / w)) := by
    have hden : Tendsto (fun t : ℝ ↦ w + (1 - w) / t) atTop (𝓝 w) := by
      simpa using (tendsto_const_nhds (x := w)).add (tendsto_const_nhds.div_atTop tendsto_id)
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div hden hw0.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hdm : 0 < w * t + 1 - w := by nlinarith
    dsimp only [Pi.div_apply]; field_simp [ht.ne', hdm.ne']; ring
  have htend_div : Tendsto (fun t : ℝ ↦ fJS w t / t) atTop (𝓝 (w * Real.log (1 / w))) := by
    have hlog_r := (Real.continuousAt_log (one_div_pos.mpr hw0).ne').tendsto.comp hratio
    have hcomb : Tendsto (fun t : ℝ ↦
        w * Real.log (t / (w * t + 1 - w)) - (1 - w) * (Real.log (w * t + 1 - w) / t))
        atTop (𝓝 (w * Real.log (1 / w) - (1 - w) * 0)) :=
      ((tendsto_const_nhds (x := w)).mul hlog_r).sub
        ((tendsto_const_nhds (x := 1 - w)).mul hlog_div0)
    rw [mul_zero, sub_zero] at hcomb
    refine hcomb.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hdm : 0 < w * t + 1 - w := by nlinarith
    dsimp only; rw [fJS_def, Real.log_div one_ne_zero hdm.ne', Real.log_one, zero_sub]
    field_simp [ht.ne']; ring
  have htend_q : Tendsto (fun t : ℝ ↦ fJS w t / (t - 1)) atTop (𝓝 (w * Real.log (1 / w))) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - 1 / t) atTop (𝓝 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have hfrac : Tendsto (fun t : ℝ ↦ t / (t - 1)) atTop (𝓝 1) := by
      have hd : Tendsto (fun t : ℝ ↦ (1 : ℝ) / (1 - 1 / t)) atTop (𝓝 1) := by
        simpa [one_div] using h1.inv₀ one_ne_zero
      refine hd.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht1 ↦ ?_)
      field_simp [(zero_lt_one.trans ht1).ne']
    simpa using (hfrac.mul htend_div).congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht1 ↦ by
      field_simp [(zero_lt_one.trans ht1).ne'])
  have hmono : ∀ {t y : ℝ}, 1 < t → t ≤ y → fJS w t / (t - 1) ≤ fJS w y / (y - 1) :=
    fun ht1 hty ↦ by
      simpa [fJS_one] using hcvx.secant_mono zero_lt_one (zero_lt_one.trans ht1)
        (zero_lt_one.trans (ht1.trans_le hty)) ht1.ne' (ht1.trans_le hty).ne' hty
  rw [fDivRecession_def, fDivSubgrad_fJS hw0 hw1]
  refine le_antisymm (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · simp only [zero_mul, sub_zero]
    exact ge_of_tendsto htend_q ((eventually_ge_atTop t.1).mono fun y hy ↦ hmono t.2 hy)
  · refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp htend_q) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    exact le_iSup_of_le (⟨t, ht1⟩ : Set.Ioi (1 : ℝ)) (le_of_eq (by simp))

private lemma csiszarPerspective_fJS_eq {w u v : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    csiszarPerspective (fJS w) u v = ENNReal.ofReal (gjsPerspective w u v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [csiszarPerspective_of_nonpos _ u le_rfl, fDivRecession_fJS hw0 hw1,
      ← ENNReal.ofReal_mul hu, gjsPerspective_def]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · simp only [mul_zero, add_zero, zero_div, Real.log_zero]
      rw [show u / (w * u) = 1 / w by field_simp [hu_pos.ne', hw0.ne']]; ring_nf
  · rw [csiszarPerspective_of_pos _ u hv_pos,
      fDivIntegrand_fJS_eq hw0 hw1 (div_nonneg hu hv_pos.le),
      ← ENNReal.ofReal_mul hv_pos.le, gjsPerspective_eq_mul_fJS hv_pos.ne']

/-- Universal `log 2` upper bound for Csiszár's GJS $f$-divergence between arbitrary probability
measures `μ, ν` (without requiring `μ ≪ ν`). -/
theorem csiszarFDiv_fJS_le_log_two {α : Type*} [MeasurableSpace α] {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fJS w) μ ν ≤ ENNReal.ofReal (Real.log 2) := by
  set ξ := μ + ν
  have hμ_ac : μ ≪ ξ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hν_ac : ν ≪ ξ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
  have hp_meas : Measurable (fun x ↦ ENNReal.ofReal (μ.rnDeriv ξ x).toReal) :=
    (μ.measurable_rnDeriv ξ).ennreal_toReal.ennreal_ofReal
  have hq_meas : Measurable (fun x ↦ ENNReal.ofReal (ν.rnDeriv ξ x).toReal) :=
    (ν.measurable_rnDeriv ξ).ennreal_toReal.ennreal_ofReal
  have hp_int : ∫⁻ x, ENNReal.ofReal (μ.rnDeriv ξ x).toReal ∂ξ = 1 := by
    rw [lintegral_congr_ae ((μ.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx),
      Measure.lintegral_rnDeriv hμ_ac, measure_univ]
  have hq_int : ∫⁻ x, ENNReal.ofReal (ν.rnDeriv ξ x).toReal ∂ξ = 1 := by
    rw [lintegral_congr_ae ((ν.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx),
      Measure.lintegral_rnDeriv hν_ac, measure_univ]
  have hw_c : 0 ≤ -(w * Real.log w) := by nlinarith [Real.log_neg hw0 hw1]
  have h1w_c : 0 ≤ -((1 - w) * Real.log (1 - w)) := by
    nlinarith [Real.log_neg (sub_pos.mpr hw1) (by linarith : 1 - w < 1)]
  rw [csiszarFDiv_eq_lintegral_add (convexOn_fJS hw0 hw1) μ ν]
  calc ∫⁻ x, csiszarPerspective (fJS w) (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal ∂ξ
      = ∫⁻ x, ENNReal.ofReal
          (gjsPerspective w (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal) ∂ξ :=
        lintegral_congr fun _ ↦ csiszarPerspective_fJS_eq hw0 hw1 ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg
    _ ≤ ∫⁻ x, ENNReal.ofReal (-(w * Real.log w)) * ENNReal.ofReal (μ.rnDeriv ξ x).toReal +
          ENNReal.ofReal (-((1 - w) * Real.log (1 - w))) *
            ENNReal.ofReal (ν.rnDeriv ξ x).toReal ∂ξ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul hw_c, ← ENNReal.ofReal_mul h1w_c,
          ← ENNReal.ofReal_add (mul_nonneg hw_c ENNReal.toReal_nonneg)
            (mul_nonneg h1w_c ENNReal.toReal_nonneg)]
        exact ENNReal.ofReal_le_ofReal
          (gjsPerspective_le_linear hw0 hw1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = ENNReal.ofReal (-(w * Real.log w)) * 1 +
          ENNReal.ofReal (-((1 - w) * Real.log (1 - w))) * 1 := by
        rw [lintegral_add_left (hp_meas.const_mul _), lintegral_const_mul _ hp_meas,
          lintegral_const_mul _ hq_meas, hp_int, hq_int]
    _ = ENNReal.ofReal (-(w * Real.log w + (1 - w) * Real.log (1 - w))) := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hw_c h1w_c]; congr 1; ring
    _ ≤ ENNReal.ofReal (Real.log 2) :=
        ENNReal.ofReal_le_ofReal (binEntropy_le_log_two hw0.le hw1.le)

/-- Unconditional `ρ_Q`-integrability of the fiberwise Csiszár GJS divergence for arbitrary
Markov kernels `S_P, S_Q` (without density or absolute-continuity assumptions). -/
theorem integrable_toReal_csiszarFDiv_fJS {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (S_P S_Q : Kernel X Y) [IsMarkovKernel S_P] [IsMarkovKernel S_Q]
    (ρ_Q : Measure X) [IsFiniteMeasure ρ_Q] {α : ℝ} (hα : 0 < α) :
    Integrable (fun x ↦ (csiszarFDiv (fJS (gjsWeight α)) (S_P x) (S_Q x)).toReal) ρ_Q := by
  have hw0 : 0 < gjsWeight α := gjsWeight_pos hα
  have hw1 : gjsWeight α < 1 := gjsWeight_lt_one hα.le
  have hmeas : Measurable (fun x ↦ (csiszarFDiv (fJS (gjsWeight α)) (S_P x) (S_Q x)).toReal) :=
    ENNReal.measurable_toReal.comp (measurable_csiszarFDiv_kernel (convexOn_fJS hw0 hw1) S_P S_Q)
  refine (integrable_const (Real.log 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (csiszarFDiv_fJS_le_log_two hw0 hw1 (S_P x) (S_Q x))).trans_eq
    (ENNReal.toReal_ofReal (Real.log_nonneg one_le_two))

/-- General bounded-density bridge for `csiszarFDiv (fJS w)`: when `μ = λ.withDensity p` and
`ν = λ.withDensity q` are probability measures with `0 ≤ p ≤ M` and `0 ≤ q ≤ M` `λ`-a.e.
(without requiring `m₀ ≤ q` or `μ ≪ ν`),
`(csiszarFDiv (fJS w) μ ν).toReal = ∫ y, gjsPerspective w (p y) (q y) ∂λ`. -/
theorem toReal_csiszarFDiv_fJS_withDensity {w M : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {lam μ ν : Measure ℝ} [IsProbabilityMeasure lam]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q : ℝ → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_bd : ∀ᵐ y ∂lam, 0 ≤ p y ∧ p y ≤ M) (hq_bd : ∀ᵐ y ∂lam, 0 ≤ q y ∧ q y ≤ M)
    (hμ : μ = lam.withDensity fun y ↦ ENNReal.ofReal (p y))
    (hν : ν = lam.withDensity fun y ↦ ENNReal.ofReal (q y)) :
    (csiszarFDiv (fJS w) μ ν).toReal = ∫ y, gjsPerspective w (p y) (q y) ∂lam := by
  have hμ_ac : μ ≪ lam := hμ ▸ withDensity_absolutelyContinuous lam _
  have hν_ac : ν ≪ lam := hν ▸ withDensity_absolutelyContinuous lam _
  have hcs := csiszarFDiv_eq_lintegral_of_ac (convexOn_fJS hw0 hw1) hμ_ac hν_ac
  have hrn_μ : μ.rnDeriv lam =ᵐ[lam] fun y ↦ ENNReal.ofReal (p y) :=
    hμ ▸ Measure.rnDeriv_withDensity lam hp_meas.ennreal_ofReal
  have hrn_ν : ν.rnDeriv lam =ᵐ[lam] fun y ↦ ENNReal.ofReal (q y) :=
    hν ▸ Measure.rnDeriv_withDensity lam hq_meas.ennreal_ofReal
  have hlint_eq : ∫⁻ y, csiszarPerspective (fJS w) (μ.rnDeriv lam y).toReal
        (ν.rnDeriv lam y).toReal ∂lam =
      ∫⁻ y, ENNReal.ofReal (gjsPerspective w (p y) (q y)) ∂lam := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_μ, hrn_ν, hp_bd, hq_bd] with y hpy hqy ⟨hp0, _⟩ ⟨hq0, _⟩
    rw [hpy, hqy, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0,
      csiszarPerspective_fJS_eq hw0 hw1 hp0 hq0]
  have hψ_meas : Measurable (fun y ↦ gjsPerspective w (p y) (q y)) :=
    (measurable_gjsPerspective w).comp (hp_meas.prodMk hq_meas)
  have hψ_nn : ∀ᵐ y ∂lam, 0 ≤ gjsPerspective w (p y) (q y) :=
    (hp_bd.and hq_bd).mono fun _ ⟨⟨hp0, _⟩, ⟨hq0, _⟩⟩ ↦ gjsPerspective_nonneg hw0.le hw1.le hp0 hq0
  have hψ_int : Integrable (fun y ↦ gjsPerspective w (p y) (q y)) lam := by
    set B := (-(w * Real.log w) + -((1 - w) * Real.log (1 - w))) * max M 0
    refine (integrable_const B).mono' hψ_meas.aestronglyMeasurable ?_
    filter_upwards [hp_bd, hq_bd, hψ_nn] with y ⟨hp0, hpM⟩ ⟨hq0, hqM⟩ hnn
    rw [Real.norm_of_nonneg hnn]
    have hw_c : 0 ≤ -(w * Real.log w) := by nlinarith [Real.log_neg hw0 hw1]
    have h1w_c : 0 ≤ -((1 - w) * Real.log (1 - w)) := by
      nlinarith [Real.log_neg (sub_pos.mpr hw1) (by linarith : 1 - w < 1)]
    calc gjsPerspective w (p y) (q y)
        ≤ -(w * Real.log w) * p y + -((1 - w) * Real.log (1 - w)) * q y :=
          gjsPerspective_le_linear hw0 hw1 hp0 hq0
      _ ≤ B := by
          dsimp [B]
          nlinarith [mul_le_mul_of_nonneg_left (hpM.trans (le_max_left M 0)) hw_c,
            mul_le_mul_of_nonneg_left (hqM.trans (le_max_left M 0)) h1w_c]
  rw [hcs, hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hψ_int hψ_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hψ_nn)]

/-- General bounded-density bridge for `fDiv (fJS w)`: when `μ = λ.withDensity p` and
`ν = λ.withDensity q` are probability measures with `0 ≤ p ≤ M` and `0 < m₀ ≤ q ≤ M` `λ`-a.e.,
`μ ≪ ν` holds and `(fDiv (fJS w) μ ν).toReal = ∫ y, gjsPerspective w (p y) (q y) ∂λ`. -/
theorem toReal_fDiv_fJS_withDensity {w m₀ M : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hm₀ : 0 < m₀) {lam μ ν : Measure ℝ} [IsProbabilityMeasure lam]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q : ℝ → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_bd : ∀ᵐ y ∂lam, 0 ≤ p y ∧ p y ≤ M) (hq_bd : ∀ᵐ y ∂lam, m₀ ≤ q y ∧ q y ≤ M)
    (hμ : μ = lam.withDensity fun y ↦ ENNReal.ofReal (p y))
    (hν : ν = lam.withDensity fun y ↦ ENNReal.ofReal (q y)) :
    μ ≪ ν ∧ (fDiv (fJS w) μ ν).toReal = ∫ y, gjsPerspective w (p y) (q y) ∂lam := by
  have hmul_ae : (fun y ↦ ENNReal.ofReal (q y)) * (fun y ↦ ENNReal.ofReal (p y / q y)) =ᵐ[lam]
      fun y ↦ ENNReal.ofReal (p y) := by
    filter_upwards [hp_bd, hq_bd] with y _ ⟨hqm, _⟩
    have hq_pos : 0 < q y := hm₀.trans_le hqm
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne']
  have hμ_eq : μ = ν.withDensity fun y ↦ ENNReal.ofReal (p y / q y) := by
    rw [hμ, hν]
    exact (withDensity_congr_ae hmul_ae).symm.trans
      (withDensity_mul lam hq_meas.ennreal_ofReal (hp_meas.div hq_meas).ennreal_ofReal)
  have hac : μ ≪ ν := hμ_eq ▸ withDensity_absolutelyContinuous _ _
  refine ⟨hac, ?_⟩
  rw [← csiszarFDiv_of_ac (fJS w) hac]
  exact toReal_csiszarFDiv_fJS_withDensity hw0 hw1 hp_meas hq_meas hp_bd
    (hq_bd.mono fun _ ⟨hqm, hqM⟩ ↦ ⟨hm₀.le.trans hqm, hqM⟩) hμ hν

/-- Non-absolutely-continuous witness for `kernelMarkovGJS`: for `P = δ₀` and `Q = δ₁`,
`¬ P ≪ Q`, yet `kernelMarkovGJS (Kernel.const ℝ P) (Kernel.const ℝ Q) P 1 = Real.log 2 > 0`. -/
theorem kernelMarkovGJS_dirac_zero_one :
    ¬ (Measure.dirac (0 : ℝ) ≪ Measure.dirac 1) ∧
      kernelMarkovGJS (Kernel.const ℝ (Measure.dirac 0)) (Kernel.const ℝ (Measure.dirac 1))
        (Measure.dirac 0) 1 = Real.log 2 ∧
      0 < kernelMarkovGJS (Kernel.const ℝ (Measure.dirac 0)) (Kernel.const ℝ (Measure.dirac 1))
        (Measure.dirac 0) 1 := by
  let P : Measure ℝ := Measure.dirac 0
  let Q : Measure ℝ := Measure.dirac 1
  have hnot_ac : ¬ P ≪ Q := fun hac ↦ by
    have hP0 : P {0} = 0 := hac (by simp [Q])
    simp [P] at hP0
  have hperp : P ⟂ₘ Q := ⟨{(0 : ℝ)}ᶜ, (measurableSet_singleton (0 : ℝ)).compl,
    by simp [P], by simp [Q]⟩
  have hrn0 : P.rnDeriv Q 1 = 0 := by
    have hle : ∫⁻ x in {(1 : ℝ)}, P.rnDeriv Q x ∂Q ≤ P {1} := by
      rw [← withDensity_apply _ (measurableSet_singleton 1)]
      exact Measure.withDensity_rnDeriv_le P Q {1}
    have hlhs : ∫⁻ x in {(1 : ℝ)}, P.rnDeriv Q x ∂Q = P.rnDeriv Q 1 := by
      rw [← lintegral_indicator (measurableSet_singleton 1), show Q = Measure.dirac 1 from rfl,
        lintegral_dirac' _ ((P.measurable_rnDeriv Q).indicator (measurableSet_singleton 1))]
      simp [Q]
    rw [hlhs, show P {1} = 0 by simp [P]] at hle
    exact le_bot_iff.mp hle
  have hcs_val : csiszarFDiv (fJS (1 / 2)) P Q = ENNReal.ofReal (Real.log 2) := by
    rw [csiszarFDiv_def, Measure.singularPart_eq_self.mpr hperp]
    have h1 : ∫⁻ x, fDivIntegrand (fJS (1 / 2)) (P.rnDeriv Q x).toReal ∂Q =
        ENNReal.ofReal ((1 / 2) * Real.log 2) := by
      have hm : Measurable (fun x ↦ fDivIntegrand (fJS (1 / 2)) (P.rnDeriv Q x).toReal) :=
        (measurable_fDivIntegrand (convexOn_fJS (by norm_num) (by norm_num))).comp
          (P.measurable_rnDeriv Q).ennreal_toReal
      rw [show Q = Measure.dirac 1 from rfl, lintegral_dirac' _ hm, hrn0, ENNReal.toReal_zero,
        fDivIntegrand_fJS_eq (by norm_num) (by norm_num) le_rfl, fJS_zero]
      congr 1; norm_num
    have h2 : fDivRecession (fJS (1 / 2)) * P Set.univ = ENNReal.ofReal ((1 / 2) * Real.log 2) := by
      rw [fDivRecession_fJS (by norm_num) (by norm_num), show P Set.univ = 1 by simp [P], mul_one]
      congr 1; norm_num
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hk_val : kernelMarkovGJS (Kernel.const ℝ P) (Kernel.const ℝ Q) P 1 = Real.log 2 := by
    rw [kernelMarkovGJS_def, show gjsWeight 1 = 1 / 2 by rw [gjsWeight_apply]; norm_num]
    simp only [Kernel.const_apply, hcs_val, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ⟨hnot_ac, hk_val, hk_val.symm ▸ Real.log_pos one_lt_two⟩

end GJSDensityHelpers

section QuantizationErrorCounterexample

private noncomputable def invSqrtPt (n : ℕ) : ℝ := 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)

private lemma invSqrtPt_pos (n : ℕ) : 0 < invSqrtPt n :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private lemma invSqrtPt_zero : invSqrtPt 0 = 1 := by simp [invSqrtPt]

private lemma invSqrtPt_strictAnti : StrictAnti invSqrtPt := fun n m hnm ↦ by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt : ((n + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_lt_add_right hnm 1
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_lt_sqrt hn_pos.le hlt)

private noncomputable def dyadicCell (n : ℕ) : Set ℝ := Set.Ioc (invSqrtPt (n + 1)) (invSqrtPt n)
private noncomputable def openCell (n : ℕ) : Set ℝ := Set.Ioo (invSqrtPt (n + 1)) (invSqrtPt n)
private noncomputable def cellMid (n : ℕ) : ℝ := (invSqrtPt (n + 1) + invSqrtPt n) / 2
private noncomputable def leftHalfCell (n : ℕ) : Set ℝ := Set.Ioc (invSqrtPt (n + 1)) (cellMid n)
private noncomputable def rightHalfCell (n : ℕ) : Set ℝ := Set.Ioc (cellMid n) (invSqrtPt n)

private lemma dyadicCell_subset_Ioc (n : ℕ) : dyadicCell n ⊆ Set.Ioc 0 1 := fun _ hy ↦
  ⟨(invSqrtPt_pos (n + 1)).trans hy.1,
    hy.2.trans (invSqrtPt_zero ▸ invSqrtPt_strictAnti.antitone (Nat.zero_le n))⟩

private lemma pairwise_disjoint_dyadicCell : Pairwise (Disjoint on dyadicCell) := by
  have haux : ∀ {n m : ℕ}, n < m → Disjoint (dyadicCell n) (dyadicCell m) := fun hnm ↦
    Set.disjoint_left.mpr fun _ hyn hym ↦ by
      linarith [hyn.1, hym.2, invSqrtPt_strictAnti.antitone hnm]
  exact fun _ _ hne ↦ (lt_or_gt_of_ne hne).elim haux fun h ↦ (haux h).symm

private lemma pairwise_disjoint_openCell : Pairwise (Disjoint on openCell) :=
  fun _ _ hne ↦ (pairwise_disjoint_dyadicCell hne).mono Set.Ioo_subset_Ioc_self
    Set.Ioo_subset_Ioc_self

private lemma iUnion_dyadicCell : (⋃ n : ℕ, dyadicCell n) = Set.Ioc 0 1 := by
  ext y; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨n, hn⟩ ↦ dyadicCell_subset_Ioc n hn, fun ⟨hy0, hy1⟩ ↦ ?_⟩
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy0
  have hinv_ge1 : 1 ≤ 1 / y ^ 2 := (one_le_div hy2_pos).mpr (by nlinarith)
  set N := Nat.floor (1 / y ^ 2)
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hinv_ge1
  refine ⟨N - 1, ?_⟩
  have hn1 : N - 1 + 1 = N := Nat.sub_add_cancel hN1
  have hle : ((N - 1 + 1 : ℕ) : ℝ) ≤ 1 / y ^ 2 := by
    rw [hn1]; exact Nat.floor_le (by positivity)
  have hlt : 1 / y ^ 2 < ((N - 1 + 1 + 1 : ℕ) : ℝ) := by
    rw [hn1]; push_cast; exact Nat.lt_floor_add_one _
  have hy2_ub : y ^ 2 ≤ 1 / ((N - 1 + 1 : ℕ) : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (le_div_iff₀ hy2_pos).mp hle)
  have hy2_lb : 1 / ((N - 1 + 1 + 1 : ℕ) : ℝ) < y ^ 2 := by
    rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hy2_pos]; exact hlt
  refine ⟨?_, ?_⟩
  · have hsq := Real.sqrt_lt_sqrt (by positivity) hy2_lb
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hy0.le] at hsq
  · have hsq := Real.sqrt_le_sqrt hy2_ub
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hy0.le] at hsq

private noncomputable def counterexampleQ : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private lemma isProbabilityMeasure_counterexampleQ : IsProbabilityMeasure counterexampleQ :=
  ⟨by rw [counterexampleQ, Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

private noncomputable def counterexampleDensity (y : ℝ) : ℝ := by
  classical
  exact if y ∈ ⋃ n : ℕ, leftHalfCell n then 1 / 2 else if y ∈ Set.Ioc 0 1 then 3 / 2 else 0

private lemma measurable_counterexampleDensity : Measurable counterexampleDensity := by
  classical
  unfold counterexampleDensity
  have hU : MeasurableSet (⋃ n : ℕ, leftHalfCell n) :=
    MeasurableSet.iUnion fun n ↦ (measurableSet_Ioc : MeasurableSet (leftHalfCell n))
  exact Measurable.ite hU measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

private lemma counterexampleDensity_bounds (y : ℝ) :
    0 ≤ counterexampleDensity y ∧ counterexampleDensity y ≤ 3 / 2 := by
  classical
  unfold counterexampleDensity; split_ifs <;> norm_num

private lemma counterexampleDensity_left {n : ℕ} {y : ℝ} (hy : y ∈ leftHalfCell n) :
    counterexampleDensity y = 1 / 2 := by
  classical
  unfold counterexampleDensity
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_iUnion.mpr ⟨n, hy⟩) h

private lemma counterexampleDensity_right {n : ℕ} {y : ℝ} (hy : y ∈ rightHalfCell n) :
    counterexampleDensity y = 3 / 2 := by
  classical
  have hmid_lt : invSqrtPt (n + 1) < cellMid n := by
    unfold cellMid; linarith [invSqrtPt_strictAnti (Nat.lt_succ_self n)]
  have hyn : y ∈ dyadicCell n := ⟨hmid_lt.trans hy.1, hy.2⟩
  have hnot_left : y ∉ ⋃ m : ℕ, leftHalfCell m := fun hmem ↦ by
    rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
    have hm_mid : cellMid m < invSqrtPt m := by
      unfold cellMid; linarith [invSqrtPt_strictAnti (Nat.lt_succ_self m)]
    have hmn : m = n := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_dyadicCell hne) ⟨hm.1, hm.2.trans hm_mid.le⟩ hyn
    subst hmn; linarith [hy.1, hm.2]
  unfold counterexampleDensity
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_left,
    ite_eq_left_iff.mpr fun h ↦ absurd (dyadicCell_subset_Ioc n hyn) h]

private noncomputable def counterexampleP : Measure ℝ :=
  counterexampleQ.withDensity fun y ↦ ENNReal.ofReal (counterexampleDensity y)

private lemma counterexampleQ_cell_measures (n : ℕ) :
    counterexampleQ (leftHalfCell n) = ENNReal.ofReal ((invSqrtPt n - invSqrtPt (n + 1)) / 2) ∧
    counterexampleQ (rightHalfCell n) = ENNReal.ofReal ((invSqrtPt n - invSqrtPt (n + 1)) / 2) ∧
    counterexampleQ (dyadicCell n) = ENNReal.ofReal (invSqrtPt n - invSqrtPt (n + 1)) := by
  have hlt := invSqrtPt_strictAnti (Nat.lt_succ_self n)
  have hmid1 : invSqrtPt (n + 1) < cellMid n := by unfold cellMid; linarith
  have hmid2 : cellMid n < invSqrtPt n := by unfold cellMid; linarith
  have hsubL : leftHalfCell n ⊆ Set.Ioc 0 1 :=
    fun _ hy ↦ dyadicCell_subset_Ioc n ⟨hy.1, hy.2.trans hmid2.le⟩
  have hsubR : rightHalfCell n ⊆ Set.Ioc 0 1 :=
    fun _ hy ↦ dyadicCell_subset_Ioc n ⟨hmid1.trans hy.1, hy.2⟩
  have hL : MeasurableSet (leftHalfCell n) := measurableSet_Ioc
  have hR : MeasurableSet (rightHalfCell n) := measurableSet_Ioc
  have hD : MeasurableSet (dyadicCell n) := measurableSet_Ioc
  refine ⟨?_, ?_, ?_⟩
  · rw [counterexampleQ, Measure.restrict_apply hL, Set.inter_eq_left.mpr hsubL,
      leftHalfCell, Real.volume_Ioc]; congr 1; unfold cellMid; ring
  · rw [counterexampleQ, Measure.restrict_apply hR, Set.inter_eq_left.mpr hsubR,
      rightHalfCell, Real.volume_Ioc]; congr 1; unfold cellMid; ring
  · rw [counterexampleQ, Measure.restrict_apply hD,
      Set.inter_eq_left.mpr (dyadicCell_subset_Ioc n), dyadicCell, Real.volume_Ioc]

private lemma counterexampleP_dyadicCell (n : ℕ) :
    counterexampleP (dyadicCell n) = counterexampleQ (dyadicCell n) := by
  have hlt := invSqrtPt_strictAnti (Nat.lt_succ_self n)
  have hmid1 : invSqrtPt (n + 1) < cellMid n := by unfold cellMid; linarith
  have hmid2 : cellMid n < invSqrtPt n := by unfold cellMid; linarith
  have hunion : dyadicCell n = leftHalfCell n ∪ rightHalfCell n :=
    (Set.Ioc_union_Ioc_eq_Ioc hmid1.le hmid2.le).symm
  have hdisj : Disjoint (leftHalfCell n) (rightHalfCell n) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
  have hL : MeasurableSet (leftHalfCell n) := measurableSet_Ioc
  have hR : MeasurableSet (rightHalfCell n) := measurableSet_Ioc
  obtain ⟨hQL, hQR, hQD⟩ := counterexampleQ_cell_measures n
  have hPL : counterexampleP (leftHalfCell n) =
      ENNReal.ofReal (1 / 2) * counterexampleQ (leftHalfCell n) := by
    rw [counterexampleP, withDensity_apply _ hL,
      setLIntegral_congr_fun hL (fun y hy ↦ by rw [counterexampleDensity_left hy]),
      setLIntegral_const]
  have hPR : counterexampleP (rightHalfCell n) =
      ENNReal.ofReal (3 / 2) * counterexampleQ (rightHalfCell n) := by
    rw [counterexampleP, withDensity_apply _ hR,
      setLIntegral_congr_fun hR (fun y hy ↦ by rw [counterexampleDensity_right hy]),
      setLIntegral_const]
  rw [hunion, measure_union hdisj hR, hPL, hPR, hQL, hQR, ← hunion, hQD,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma isProbabilityMeasure_counterexampleP : IsProbabilityMeasure counterexampleP := by
  have := isProbabilityMeasure_counterexampleQ
  refine ⟨?_⟩
  have hcompl : counterexampleQ (Set.Ioc 0 1)ᶜ = 0 := by
    rw [counterexampleQ, Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
      measure_empty]
  have hPcompl : counterexampleP (Set.Ioc 0 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous counterexampleQ _ hcompl
  rw [← Set.union_compl_self (Set.Ioc 0 1),
    measure_union disjoint_compl_right measurableSet_Ioc.compl, hPcompl, add_zero,
    ← iUnion_dyadicCell, measure_iUnion pairwise_disjoint_dyadicCell (fun _ ↦ measurableSet_Ioc)]
  simp_rw [counterexampleP_dyadicCell]
  rw [← measure_iUnion pairwise_disjoint_dyadicCell (fun _ ↦ measurableSet_Ioc),
    iUnion_dyadicCell, counterexampleQ, Measure.restrict_apply_self, Real.volume_Ioc]
  simp

private lemma counterexampleQ_ac_counterexampleP : counterexampleQ ≪ counterexampleP := by
  refine withDensity_absolutelyContinuous'
    measurable_counterexampleDensity.ennreal_ofReal.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
  classical
  have hpos : 0 < counterexampleDensity y := by unfold counterexampleDensity; split_ifs <;> norm_num
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

private lemma counterexample_openCell_measures (n : ℕ) :
    counterexampleQ.real (openCell n) = invSqrtPt n - invSqrtPt (n + 1) ∧
    counterexampleP.real (openCell n) = counterexampleQ.real (openCell n) := by
  have := isProbabilityMeasure_counterexampleQ; have := isProbabilityMeasure_counterexampleP
  have hlt := invSqrtPt_strictAnti (Nat.lt_succ_self n)
  have hsub : openCell n ⊆ Set.Ioc 0 1 := Set.Ioo_subset_Ioc_self.trans (dyadicCell_subset_Ioc n)
  have hO : MeasurableSet (openCell n) := measurableSet_Ioo
  have hQo : counterexampleQ (openCell n) = ENNReal.ofReal (invSqrtPt n - invSqrtPt (n + 1)) := by
    rw [counterexampleQ, Measure.restrict_apply hO, Set.inter_eq_left.mpr hsub,
      openCell, Real.volume_Ioo]
  have hQ_sing : counterexampleQ {invSqrtPt n} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le
  have hP_sing : counterexampleP {invSqrtPt n} = 0 :=
    withDensity_absolutelyContinuous counterexampleQ _ hQ_sing
  have hdisj : Disjoint (openCell n) {invSqrtPt n} := by
    rw [Set.disjoint_singleton_right]; intro h; exact h.2.ne rfl
  have hPo : counterexampleP (openCell n) = counterexampleQ (openCell n) := by
    have hPD := counterexampleP_dyadicCell n
    have hunion : dyadicCell n = openCell n ∪ {invSqrtPt n} := (Set.Ioo_union_right hlt).symm
    rw [hunion, measure_union hdisj (measurableSet_singleton _),
      measure_union hdisj (measurableSet_singleton _), hP_sing, hQ_sing, add_zero, add_zero] at hPD
    exact hPD
  refine ⟨?_, by simp [Measure.real, hPo]⟩
  rw [Measure.real, hQo, ENNReal.toReal_ofReal (sub_pos.mpr hlt).le]

private noncomputable def counterexampleGamma : ℝ :=
  (1 / 2 : ℝ) * fJS (1 / 2) (1 / 2) + (1 / 2 : ℝ) * fJS (1 / 2) (3 / 2)

private lemma counterexampleGamma_pos : 0 < counterexampleGamma := by
  let pB : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let qB : Bool → ℝ := fun _ ↦ 1 / 2
  have hpB : IsProbDist pB :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [pB], by simp [pB]; norm_num⟩
  have hqB : IsProbDist qB := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [qB], by simp [qB]⟩
  have hne : pB ≠ qB := fun h ↦ by have := congrFun h true; dsimp [pB, qB] at this; norm_num at this
  have hpos : 0 < gjsDiv pB qB 1 := lt_of_le_of_ne
    (gjsDiv_nonneg zero_le_one hpB.nonneg hqB.nonneg)
    (Ne.symm ((gjsDiv_eq_zero_iff zero_lt_one hpB hqB).not.mpr hne))
  have heq : gjsDiv pB qB 1 = counterexampleGamma := by
    rw [gjsDiv_eq_sum_gjsPerspective, Fintype.sum_bool,
      show gjsWeight 1 = 1 / 2 by rw [gjsWeight_apply]; norm_num]
    dsimp [pB, qB]
    rw [gjsPerspective_eq_mul_fJS (by norm_num : (1 / 2 : ℝ) ≠ 0),
      gjsPerspective_eq_mul_fJS (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num,
      show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num]
    unfold counterexampleGamma; ring
  rwa [← heq]

private lemma integrable_counterexample_gjs :
    Integrable (fun y ↦ gjsPerspective (1 / 2) (counterexampleDensity y) 1) counterexampleQ := by
  have := isProbabilityMeasure_counterexampleQ
  have hm := (measurable_gjsPerspective (1 / 2)).comp
    (measurable_counterexampleDensity.prodMk (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ)))
  refine (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with y
  have hbd := counterexampleDensity_bounds y
  rw [Real.norm_of_nonneg (gjsPerspective_nonneg (by norm_num) (by norm_num) hbd.1 zero_le_one)]
  have hlin := gjsPerspective_le_linear (w := 1 / 2) (by norm_num) (by norm_num) hbd.1 zero_le_one
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa using Real.log_le_log (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show Real.log (1 / 2 : ℝ) = -Real.log 2 by
    rw [one_div, Real.log_inv]] at hlin
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private lemma setIntegral_counterexample_dyadicCell (n : ℕ) :
    ∫ y in dyadicCell n, gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ =
      counterexampleGamma * counterexampleQ.real (dyadicCell n) := by
  have := isProbabilityMeasure_counterexampleQ
  have hlt := invSqrtPt_strictAnti (Nat.lt_succ_self n)
  have hmid1 : invSqrtPt (n + 1) < cellMid n := by unfold cellMid; linarith
  have hmid2 : cellMid n < invSqrtPt n := by unfold cellMid; linarith
  have hunion : dyadicCell n = leftHalfCell n ∪ rightHalfCell n :=
    (Set.Ioc_union_Ioc_eq_Ioc hmid1.le hmid2.le).symm
  have hdisj : Disjoint (leftHalfCell n) (rightHalfCell n) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
  have hL : MeasurableSet (leftHalfCell n) := measurableSet_Ioc
  have hR : MeasurableSet (rightHalfCell n) := measurableSet_Ioc
  have hint := integrable_counterexample_gjs
  rw [hunion, setIntegral_union hdisj hR hint.integrableOn hint.integrableOn,
    setIntegral_congr_fun hL (fun y hy ↦ by
      rw [counterexampleDensity_left hy, gjsPerspective_eq_mul_fJS one_ne_zero, one_mul, div_one]),
    setIntegral_congr_fun hR (fun y hy ↦ by
      rw [counterexampleDensity_right hy, gjsPerspective_eq_mul_fJS one_ne_zero, one_mul, div_one]),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  obtain ⟨hQLm, hQRm, hQDm⟩ := counterexampleQ_cell_measures n
  have hsub_nn : 0 ≤ invSqrtPt n - invSqrtPt (n + 1) := (sub_pos.mpr hlt).le
  rw [Measure.real, hQLm, ENNReal.toReal_ofReal (by linarith),
    Measure.real, hQRm, ENNReal.toReal_ofReal (by linarith),
    ← hunion, Measure.real, hQDm, ENNReal.toReal_ofReal hsub_nn]
  unfold counterexampleGamma; ring

private lemma setIntegral_counterexample_openCell (n : ℕ) :
    ∫ y in openCell n, gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ =
      counterexampleGamma * counterexampleQ.real (openCell n) := by
  have := isProbabilityMeasure_counterexampleQ
  have hlt := invSqrtPt_strictAnti (Nat.lt_succ_self n)
  have hunion : dyadicCell n = openCell n ∪ {invSqrtPt n} := (Set.Ioo_union_right hlt).symm
  have hdisj : Disjoint (openCell n) {invSqrtPt n} := by
    rw [Set.disjoint_singleton_right]; intro h; exact h.2.ne rfl
  have hQ_sing : counterexampleQ {invSqrtPt n} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le
  have hint := integrable_counterexample_gjs
  have hD := setIntegral_counterexample_dyadicCell n
  rw [hunion, setIntegral_union hdisj (measurableSet_singleton _) hint.integrableOn
    hint.integrableOn, Measure.restrict_eq_zero.mpr hQ_sing, integral_zero_measure, add_zero,
    ← hunion] at hD
  have hD_meas : MeasurableSet (dyadicCell n) := measurableSet_Ioc
  have hQ_eq : counterexampleQ.real (dyadicCell n) = counterexampleQ.real (openCell n) := by
    calc
      counterexampleQ.real (dyadicCell n)
          = invSqrtPt n - invSqrtPt (n + 1) := by
            rw [Measure.real, counterexampleQ, Measure.restrict_apply hD_meas,
              Set.inter_eq_left.mpr (dyadicCell_subset_Ioc n), dyadicCell, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_pos.mpr hlt).le]
      _ = counterexampleQ.real (openCell n) := (counterexample_openCell_measures n).1.symm
  rwa [hQ_eq] at hD

private lemma intervalQuantizer_eq_of_forall_lt_iff {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    {x y : ℝ} (h : ∀ j : Fin (k - 1), x < b j ↔ y < b j) :
    intervalQuantizer hk b x = intervalQuantizer hk b y := by
  classical
  rw [intervalQuantizer_def, intervalQuantizer_def]
  have hex : (∃ i : Fin (k - 1), x < b i) ↔ (∃ i : Fin (k - 1), y < b i) :=
    exists_congr h
  split_ifs with hx hy hy
  · congr 1
    refine le_antisymm
      (Finset.le_min' _ _ _ fun i hi ↦ Finset.min'_le _ i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (h i).mpr (Finset.mem_filter.mp hi).2⟩))
      (Finset.le_min' _ _ _ fun i hi ↦ Finset.min'_le _ i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (h i).mp (Finset.mem_filter.mp hi).2⟩))
  · exact absurd (hex.mp hx) hy
  · exact absurd (hex.mpr hy) hx
  · rfl

/-- **Counterexample to unconditional Proposition 3.1 (`prop:quant-error`)**: there exist fixed
($k$-independent) probability measures $P, Q$ on $\mathbb{R}$ concentrated on $(0, 1]$ with
$P \ll Q$ and $Q \ll P$, inducing state-independent Markov kernels $\mathcal{S}_P =
\mathrm{Kernel.const}\ \mathbb{R}\ P$ and $\mathcal{S}_Q = \mathrm{Kernel.const}\ \mathbb{R}\ Q$
with stationary laws $P, Q$ and `IsTVLipschitzKernel` constant $0$, and an explicit constant
$c_0 > 0$ such that for every $k \ge 1$ and every $k$-bin threshold vector $b$, the GJS
discretization error at $\alpha = 1$ is at least $c_0 / \sqrt{k}$. Consequently, no shared
threshold interval quantizer can achieve $O(1 / k)$ discretization error. -/
theorem errata_prop_quant_error_counterexample :
    ∃ (P Q : Measure ℝ) (c₀ : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P (Set.Ioc 0 1)ᶜ = 0 ∧ Q (Set.Ioc 0 1)ᶜ = 0 ∧
      P ≪ Q ∧ Q ≪ P ∧
      let S_P : Kernel ℝ ℝ := Kernel.const ℝ P
      let S_Q : Kernel ℝ ℝ := Kernel.const ℝ Q
      S_P.Invariant P ∧ S_Q.Invariant Q ∧
      IsTVLipschitzKernel S_P 0 ∧ IsTVLipschitzKernel S_Q 0 ∧
      0 < c₀ ∧
      (∀ (k : ℕ) (hk : 0 < k) (b : Fin (k - 1) → ℝ),
        let M_P := quantizedTransitionMatrix hk b S_P P
        let M_Q := quantizedTransitionMatrix hk b S_Q Q
        let π_Q := quantizedStationaryWeight hk b Q
        c₀ / Real.sqrt (k : ℝ) ≤
          |kernelMarkovGJS S_P S_Q Q 1 - markovGJS M_P M_Q 1 π_Q|) ∧
      ¬ ∃ C : ℝ, ∀ (k : ℕ) (hk : 0 < k), ∃ b : Fin (k - 1) → ℝ,
        let M_P := quantizedTransitionMatrix hk b (Kernel.const ℝ P) P
        let M_Q := quantizedTransitionMatrix hk b (Kernel.const ℝ Q) Q
        let π_Q := quantizedStationaryWeight hk b Q
        |kernelMarkovGJS (Kernel.const ℝ P) (Kernel.const ℝ Q) Q 1 -
          markovGJS M_P M_Q 1 π_Q| ≤ C / (k : ℝ) := by
  have := isProbabilityMeasure_counterexampleQ
  have := isProbabilityMeasure_counterexampleP
  have hQ_compl : counterexampleQ (Set.Ioc 0 1)ᶜ = 0 := by
    rw [counterexampleQ, Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
      measure_empty]
  have hP_compl : counterexampleP (Set.Ioc 0 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous counterexampleQ _ hQ_compl
  have hPQ : counterexampleP ≪ counterexampleQ :=
    withDensity_absolutelyContinuous counterexampleQ _
  have hQP : counterexampleQ ≪ counterexampleP := counterexampleQ_ac_counterexampleP
  have hinv_const : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (Kernel.const ℝ μ).Invariant μ :=
    fun μ _ ↦ by rw [Kernel.Invariant, show ⇑(Kernel.const ℝ μ) = fun _ ↦ μ from rfl,
      Measure.bind_const, measure_univ, one_smul]
  have hc₀_pos : 0 < counterexampleGamma / 16 := div_pos counterexampleGamma_pos (by norm_num)
  have hmain : ∀ (k : ℕ) (hk : 0 < k) (b : Fin (k - 1) → ℝ),
      let M_P := quantizedTransitionMatrix hk b (Kernel.const ℝ counterexampleP) counterexampleP
      let M_Q := quantizedTransitionMatrix hk b (Kernel.const ℝ counterexampleQ) counterexampleQ
      let π_Q := quantizedStationaryWeight hk b counterexampleQ
      (counterexampleGamma / 16) / Real.sqrt (k : ℝ) ≤
        |kernelMarkovGJS (Kernel.const ℝ counterexampleP) (Kernel.const ℝ counterexampleQ)
          counterexampleQ 1 - markovGJS M_P M_Q 1 π_Q| := by
    intro k hk b M_P M_Q π_Q
    classical
    have hw1 : gjsWeight 1 = 1 / 2 := by rw [gjsWeight_apply]; norm_num
    -- 1. Evaluate `kernelMarkovGJS`
    have hQ_eq_one : counterexampleQ = counterexampleQ.withDensity
        fun _ ↦ ENNReal.ofReal (1 : ℝ) := by simp
    have hfDiv_PQ : (fDiv (fJS (1 / 2)) counterexampleP counterexampleQ).toReal =
        counterexampleGamma := by
      have hbr := (toReal_fDiv_fJS_withDensity (w := 1 / 2) (m₀ := 1) (M := 3 / 2)
        (μ := counterexampleP) (ν := counterexampleQ)
        (by norm_num) (by norm_num) zero_lt_one measurable_counterexampleDensity
        (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
        (Filter.Eventually.of_forall counterexampleDensity_bounds)
        (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by norm_num⟩) rfl hQ_eq_one).2
      rw [hbr]
      have h_restr : counterexampleQ.restrict (Set.Ioc 0 1) = counterexampleQ := by
        rw [counterexampleQ, Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
      have htsum_one : ∑' n : ℕ, counterexampleQ.real (dyadicCell n) = 1 := by
        have hQ1 : counterexampleQ.real (Set.Ioc 0 1) = 1 := by
          rw [Measure.real, counterexampleQ, Measure.restrict_apply_self, Real.volume_Ioc]; simp
        have h1 := integral_iUnion (s := dyadicCell) (fun _ ↦ measurableSet_Ioc)
          pairwise_disjoint_dyadicCell (integrable_const (1 : ℝ)).integrableOn
          (μ := counterexampleQ)
        simp only [setIntegral_const, smul_eq_mul, mul_one, iUnion_dyadicCell, hQ1] at h1
        exact h1.symm
      rw [← h_restr, ← iUnion_dyadicCell,
        integral_iUnion (s := dyadicCell) (fun _ ↦ measurableSet_Ioc)
          pairwise_disjoint_dyadicCell integrable_counterexample_gjs.integrableOn]
      simp_rw [setIntegral_counterexample_dyadicCell, tsum_mul_left, htsum_one, mul_one]
    have hcont_val : kernelMarkovGJS (Kernel.const ℝ counterexampleP)
        (Kernel.const ℝ counterexampleQ) counterexampleQ 1 = counterexampleGamma := by
      rw [kernelMarkovGJS_def, hw1]
      simp only [Kernel.const_apply, csiszarFDiv_of_ac _ hPQ, hfDiv_PQ, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    -- 2. Evaluate `markovGJS`
    have hdisc_val : markovGJS M_P M_Q 1 π_Q =
        ∑ j : Fin k, gjsPerspective (1 / 2) (counterexampleP.real (intervalBin hk b j))
          (counterexampleQ.real (intervalBin hk b j)) := by
      rw [markovGJS_def]
      have hrow : ∀ i : Fin k, π_Q i * gjsDiv (fun j ↦ M_P i j) (fun j ↦ M_Q i j) 1 =
          π_Q i * ∑ j : Fin k, gjsPerspective (1 / 2) (counterexampleP.real (intervalBin hk b j))
            (counterexampleQ.real (intervalBin hk b j)) := fun i ↦ by
        by_cases hQi : counterexampleQ.real (intervalBin hk b i) = 0
        · simp [π_Q, hQi]
        · have hQm_ne : counterexampleQ (intervalBin hk b i) ≠ 0 :=
            fun h ↦ hQi (by simp [Measure.real, h])
          have hPi : counterexampleP.real (intervalBin hk b i) ≠ 0 :=
            ((measureReal_eq_zero_iff (h := measure_ne_top _ _)).not).mpr fun h ↦ hQm_ne (hQP h)
          have hconst_row (μ : Measure ℝ) (hμi : μ.real (intervalBin hk b i) ≠ 0) (j : Fin k) :
              quantizedTransitionMatrix hk b (Kernel.const ℝ μ) μ i j =
                μ.real (intervalBin hk b j) := by
            simp only [quantizedTransitionMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hμi,
              quantizedEdgeMeasure_apply, quantizedStationaryWeight_apply, Kernel.const_apply,
              setIntegral_const, smul_eq_mul]
            exact mul_div_cancel_left₀ _ hμi
          rw [gjsDiv_eq_sum_gjsPerspective, hw1]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [M_P, M_Q]
            rw [hconst_row counterexampleP hPi j, hconst_row counterexampleQ hQi j]
      simp_rw [hrow]
      rw [← Finset.sum_mul,
        (isProbDist_quantizedStationaryWeight hk b counterexampleQ).sum_eq_one, one_mul]
    -- 3. Pigeonhole over `Fin (2 * k)` open cells `openCell n`
    let cutSet : Finset (Fin (2 * k)) :=
      Finset.univ.filter fun n ↦ ∃ j : Fin (k - 1), b j ∈ openCell n.1
    let uncutSet : Finset (Fin (2 * k)) :=
      Finset.univ.filter fun n ↦ ¬ ∃ j : Fin (k - 1), b j ∈ openCell n.1
    have hcard_cut : cutSet.card ≤ k - 1 := by
      let idx : {n : Fin (2 * k) // n ∈ cutSet} → Fin (k - 1) :=
        fun n ↦ ((Finset.mem_filter.mp n.2).2).choose
      have hinj : Function.Injective idx := by
        intro n₁ n₂ heq
        have hm₁ : b (idx n₁) ∈ openCell n₁.1.1 := ((Finset.mem_filter.mp n₁.2).2).choose_spec
        have hm₂ : b (idx n₂) ∈ openCell n₂.1.1 := ((Finset.mem_filter.mp n₂.2).2).choose_spec
        rw [heq] at hm₁
        have hn_eq : n₁.1.1 = n₂.1.1 := by
          by_contra hne
          exact Set.disjoint_left.mp (pairwise_disjoint_openCell hne) hm₁ hm₂
        exact Subtype.ext (Fin.ext hn_eq)
      simpa using Fintype.card_le_of_injective idx hinj
    have hcard_uncut : k ≤ uncutSet.card := by
      have htot := Finset.card_filter_add_card_filter_not
        (fun n : Fin (2 * k) ↦ ∃ j : Fin (k - 1), b j ∈ openCell n.1) (s := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      change cutSet.card + uncutSet.card = 2 * k at htot
      omega
    -- Every `n ∈ uncutSet` lies inside a single bin `intervalBin hk b (binOf n)`
    have huncut_single_bin : ∀ n ∈ uncutSet, ∃ i : Fin k, openCell n.1 ⊆ intervalBin hk b i := by
      intro n hn
      have hnot : ∀ j : Fin (k - 1), b j ∉ openCell n.1 := by
        simpa [uncutSet] using (Finset.mem_filter.mp hn).2
      let m := cellMid n.1
      have hm_mem : m ∈ openCell n.1 := by
        have hlt := invSqrtPt_strictAnti (Nat.lt_succ_self n.1)
        dsimp only [m, openCell, cellMid]; constructor <;> linarith
      refine ⟨intervalQuantizer hk b m, fun y hy ↦ ?_⟩
      rw [mem_intervalBin_iff]
      refine intervalQuantizer_eq_of_forall_lt_iff hk b fun j ↦ ?_
      have hbj := hnot j
      rw [openCell, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hbj
      rcases hbj with hle | hge
      · exact ⟨fun hlt ↦ absurd (hy.1.trans hlt) (not_lt.mpr hle),
          fun hlt ↦ absurd (hm_mem.1.trans hlt) (not_lt.mpr hle)⟩
      · exact ⟨fun _ ↦ hm_mem.2.trans_le hge, fun _ ↦ hy.2.trans_le hge⟩
    -- 4. Split each bin `B_j` into `B_j ∩ U` and `B_j \ U` (`U = ⋃ n ∈ uncutSet, openCell n.1`)
    let U : Set ℝ := ⋃ n ∈ uncutSet, openCell n.1
    have hU_meas : MeasurableSet U := uncutSet.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo
    have hBin_inter_U : ∀ j : Fin k, intervalBin hk b j ∩ U =
        ⋃ n ∈ uncutSet.filter (fun n ↦ openCell n.1 ⊆ intervalBin hk b j), openCell n.1 := by
      intro j; ext y
      simp only [U, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hyj, n, hn, hyn⟩
        obtain ⟨i, hi⟩ := huncut_single_bin n hn
        have hij : i = j :=
          ((mem_intervalBin_iff hk b i y).mp (hi hyn)).symm.trans
            ((mem_intervalBin_iff hk b j y).mp hyj)
        exact ⟨n, ⟨hn, hij ▸ hi⟩, hyn⟩
      · rintro ⟨n, ⟨hn, hsub⟩, hyn⟩
        exact ⟨hsub hyn, n, hn, hyn⟩
    have hPQ_eq_on_bin_U : ∀ j : Fin k,
        counterexampleP.real (intervalBin hk b j ∩ U) =
          counterexampleQ.real (intervalBin hk b j ∩ U) := fun j ↦ by
      rw [hBin_inter_U j,
        measureReal_biUnion_finset (f := fun n : Fin (2 * k) ↦ openCell n.1)
          (fun n₁ _ n₂ _ hne ↦ pairwise_disjoint_openCell (Fin.val_ne_of_ne hne))
          (fun _ _ ↦ measurableSet_Ioo),
        measureReal_biUnion_finset (f := fun n : Fin (2 * k) ↦ openCell n.1)
          (fun n₁ _ n₂ _ hne ↦ pairwise_disjoint_openCell (Fin.val_ne_of_ne hne))
          (fun _ _ ↦ measurableSet_Ioo)]
      exact Finset.sum_congr rfl fun n _ ↦ (counterexample_openCell_measures n.1).2
    have hint_f := integrable_counterexample_gjs
    have hint_bin_U : ∀ j : Fin k,
        ∫ y in intervalBin hk b j ∩ U,
            gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ =
          counterexampleGamma * counterexampleQ.real (intervalBin hk b j ∩ U) := fun j ↦ by
      rw [hBin_inter_U j,
        integral_biUnion_finset _ (s := fun n : Fin (2 * k) ↦ openCell n.1)
          (fun _ _ ↦ measurableSet_Ioo)
          (fun n₁ _ n₂ _ hne ↦ pairwise_disjoint_openCell (Fin.val_ne_of_ne hne))
          (fun _ _ ↦ hint_f.integrableOn),
        measureReal_biUnion_finset (f := fun n : Fin (2 * k) ↦ openCell n.1)
          (fun n₁ _ n₂ _ hne ↦ pairwise_disjoint_openCell (Fin.val_ne_of_ne hne))
          (fun _ _ ↦ measurableSet_Ioo),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ setIntegral_counterexample_openCell n.1
    have hbin_ub : ∀ j : Fin k,
        gjsPerspective (1 / 2) (counterexampleP.real (intervalBin hk b j))
            (counterexampleQ.real (intervalBin hk b j)) ≤
          (∫ y in intervalBin hk b j,
              gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ) -
            counterexampleGamma * counterexampleQ.real (intervalBin hk b j ∩ U) := fun j ↦ by
      have hBj_meas := measurableSet_intervalBin hk b j
      have hsplit_set : intervalBin hk b j =
          (intervalBin hk b j ∩ U) ∪ (intervalBin hk b j \ U) :=
        (Set.inter_union_sdiff _ _).symm
      have hdisj_U : Disjoint (intervalBin hk b j ∩ U) (intervalBin hk b j \ U) :=
        Set.disjoint_of_subset_left Set.inter_subset_right disjoint_sdiff_self_right
      have hP_split : counterexampleP.real (intervalBin hk b j) =
          counterexampleP.real (intervalBin hk b j ∩ U) +
            counterexampleP.real (intervalBin hk b j \ U) := by
        conv_lhs => rw [hsplit_set]; exact measureReal_union hdisj_U (hBj_meas.diff hU_meas)
      have hQ_split : counterexampleQ.real (intervalBin hk b j) =
          counterexampleQ.real (intervalBin hk b j ∩ U) +
            counterexampleQ.real (intervalBin hk b j \ U) := by
        conv_lhs => rw [hsplit_set]; exact measureReal_union hdisj_U (hBj_meas.diff hU_meas)
      have hsub := gjsPerspective_add_le (w := 1 / 2) (by norm_num) (by norm_num)
        (measureReal_nonneg (μ := counterexampleP) (s := intervalBin hk b j ∩ U))
        (measureReal_nonneg (μ := counterexampleP) (s := intervalBin hk b j \ U))
        (measureReal_nonneg (μ := counterexampleQ) (s := intervalBin hk b j ∩ U))
        (measureReal_nonneg (μ := counterexampleQ) (s := intervalBin hk b j \ U))
      rw [← hP_split, ← hQ_split, hPQ_eq_on_bin_U j, gjsPerspective_self, zero_add] at hsub
      have hjens : gjsPerspective (1 / 2) (counterexampleP.real (intervalBin hk b j \ U))
          (counterexampleQ.real (intervalBin hk b j \ U)) ≤
          ∫ y in intervalBin hk b j \ U,
            gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ :=
        gjsPerspective_setIntegral_le (w := 1 / 2) (M := 3 / 2)
          (by norm_num) (by norm_num) measurable_counterexampleDensity
          (fun y ↦ (counterexampleDensity_bounds y).1)
          (fun y ↦ (counterexampleDensity_bounds y).2) (hBj_meas.diff hU_meas)
      have hint_split : ∫ y in intervalBin hk b j,
            gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ =
          counterexampleGamma * counterexampleQ.real (intervalBin hk b j ∩ U) +
          (∫ y in intervalBin hk b j \ U,
              gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ) := by
        rw [← hint_bin_U j]; conv_lhs => rw [hsplit_set]
        exact setIntegral_union hdisj_U (hBj_meas.diff hU_meas)
          hint_f.integrableOn hint_f.integrableOn
      linarith
    -- 5. Sum over `j : Fin k` and bound `counterexampleQ.real U ≥ 1 / (16 * √k)`
    have hsum_int : ∑ j : Fin k,
        (∫ y in intervalBin hk b j,
            gjsPerspective (1 / 2) (counterexampleDensity y) 1 ∂counterexampleQ) =
        counterexampleGamma := by
      rw [← integral_iUnion_fintype (fun j ↦ measurableSet_intervalBin hk b j)
          (pairwise_disjoint_intervalBin hk b) (fun _ ↦ hint_f.integrableOn),
        iUnion_intervalBin hk b, setIntegral_univ]
      have hbr := toReal_csiszarFDiv_fJS_withDensity (w := 1 / 2) (M := 3 / 2)
        (μ := counterexampleP) (ν := counterexampleQ) (by norm_num) (by norm_num)
        measurable_counterexampleDensity (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
        (Filter.Eventually.of_forall counterexampleDensity_bounds)
        (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, by norm_num⟩) rfl hQ_eq_one
      rw [csiszarFDiv_of_ac _ hPQ] at hbr; linarith [hfDiv_PQ, hbr]
    have hsum_U : ∑ j : Fin k, counterexampleQ.real (intervalBin hk b j ∩ U) =
        counterexampleQ.real U := by
      have hdisj_inter : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
          (fun j ↦ intervalBin hk b j ∩ U) :=
        fun j₁ _ j₂ _ hij ↦ (pairwise_disjoint_intervalBin hk b hij).mono
          Set.inter_subset_left Set.inter_subset_left
      rw [← measureReal_biUnion_finset hdisj_inter
        (fun j _ ↦ (measurableSet_intervalBin hk b j).inter hU_meas)]
      have hunion_eq : (⋃ j ∈ (Finset.univ : Finset (Fin k)), intervalBin hk b j ∩ U) = U := by
        ext y; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff]
        exact ⟨fun ⟨_, _, _, hyU⟩ ↦ hyU,
          fun hyU ↦ ⟨intervalQuantizer hk b y, trivial, (mem_intervalBin_iff hk b _ y).mpr rfl,
            hyU⟩⟩
      rw [hunion_eq]
    have hgap_ge : counterexampleGamma * counterexampleQ.real U ≤
        kernelMarkovGJS (Kernel.const ℝ counterexampleP) (Kernel.const ℝ counterexampleQ)
          counterexampleQ 1 - markovGJS M_P M_Q 1 π_Q := by
      rw [hcont_val, hdisc_val]
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hbin_ub j
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_int, hsum_U] at hsum_le; linarith
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsqrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hcell_lb : ∀ n : Fin (2 * k),
        1 / (16 * (k : ℝ) * Real.sqrt (k : ℝ)) ≤ counterexampleQ.real (openCell n.1) := fun n ↦ by
      rw [(counterexample_openCell_measures n.1).1]; unfold invSqrtPt
      set m : ℝ := ((n.1 + 1 : ℕ) : ℝ)
      rw [show ((n.1 + 1 + 1 : ℕ) : ℝ) = m + 1 by dsimp [m]; push_cast; ring]
      have hm_pos : 0 < m := by dsimp [m]; positivity
      have hm_le : m ≤ 2 * (k : ℝ) := by dsimp [m]; exact_mod_cast (show n.1 + 1 ≤ 2 * k by omega)
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hsqrt_4k : ∀ u : ℝ, u ≤ 4 * (k : ℝ) → Real.sqrt u ≤ 2 * Real.sqrt (k : ℝ) :=
        fun u hu ↦ (Real.sqrt_le_sqrt hu).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two])
      have ha_le := hsqrt_4k m (by linarith)
      have hb_le := hsqrt_4k (m + 1) (by linarith)
      set a := Real.sqrt m; set b' := Real.sqrt (m + 1)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hm_pos
      have hb_pos : 0 < b' := Real.sqrt_pos.mpr (by linarith)
      have hab_sq : b' ^ 2 - a ^ 2 = 1 := by
        dsimp [a, b']; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hm_pos.le]; ring
      have hdiff_id : 1 / a - 1 / b' = 1 / (a * b' * (b' + a)) := by
        have hba : 0 < b' + a := by positivity
        field_simp [ha_pos.ne', hb_pos.ne', hba.ne']; nlinarith [hab_sq]
      rw [hdiff_id]; refine one_div_le_one_div_of_le (by positivity) ?_
      have hprod := mul_le_mul (mul_le_mul ha_le hb_le hb_pos.le (by positivity))
        (by linarith : b' + a ≤ 4 * Real.sqrt (k : ℝ)) (by positivity) (by positivity)
      calc a * b' * (b' + a)
          ≤ (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) * (4 * Real.sqrt (k : ℝ)) := hprod
        _ = 16 * (Real.sqrt (k : ℝ) ^ 2) * Real.sqrt (k : ℝ) := by ring
        _ = 16 * (k : ℝ) * Real.sqrt (k : ℝ) := by rw [Real.sq_sqrt hk_pos.le]
    have hQU_lb : 1 / (16 * Real.sqrt (k : ℝ)) ≤ counterexampleQ.real U := by
      rw [show U = ⋃ n ∈ uncutSet, openCell n.1 from rfl,
        measureReal_biUnion_finset (f := fun n : Fin (2 * k) ↦ openCell n.1)
          (fun n₁ _ n₂ _ hne ↦ pairwise_disjoint_openCell (Fin.val_ne_of_ne hne))
          (fun _ _ ↦ measurableSet_Ioo)]
      calc 1 / (16 * Real.sqrt (k : ℝ))
          = (k : ℝ) * (1 / (16 * (k : ℝ) * Real.sqrt (k : ℝ))) := by
              field_simp [hk_pos.ne', hsqrt_k.ne']
        _ ≤ (uncutSet.card : ℝ) * (1 / (16 * (k : ℝ) * Real.sqrt (k : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_uncut) (by positivity)
        _ = ∑ _ ∈ uncutSet, (1 / (16 * (k : ℝ) * Real.sqrt (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ uncutSet, counterexampleQ.real (openCell n.1) :=
              Finset.sum_le_sum fun n _ ↦ hcell_lb n
    calc (counterexampleGamma / 16) / Real.sqrt (k : ℝ)
        = counterexampleGamma * (1 / (16 * Real.sqrt (k : ℝ))) := by ring
      _ ≤ counterexampleGamma * counterexampleQ.real U :=
            mul_le_mul_of_nonneg_left hQU_lb counterexampleGamma_pos.le
      _ ≤ _ := hgap_ge.trans (le_abs_self _)
  refine ⟨counterexampleP, counterexampleQ, counterexampleGamma / 16,
    isProbabilityMeasure_counterexampleP, isProbabilityMeasure_counterexampleQ,
    hP_compl, hQ_compl, hPQ, hQP, hinv_const counterexampleP inferInstance,
    hinv_const counterexampleQ inferInstance, isTVLipschitzKernel_const _,
    isTVLipschitzKernel_const _, hc₀_pos, hmain, ?_⟩
  rintro ⟨C, hC⟩
  set c₀ := counterexampleGamma / 16
  let k : ℕ := Nat.floor ((max C 0 / c₀) ^ 2) + 2
  have hk : 0 < k := by positivity
  obtain ⟨b, hb⟩ := hC k hk
  have hlb := hmain k hk b
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_gt : (max C 0 / c₀) ^ 2 < (k : ℝ) := by
    dsimp [k]; push_cast; linarith [Nat.lt_floor_add_one ((max C 0 / c₀) ^ 2)]
  have hsqrt_gt : max C 0 / c₀ < Real.sqrt (k : ℝ) := by
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hk_gt
    rwa [Real.sqrt_sq (div_nonneg (le_max_right C 0) hc₀_pos.le)] at hsq
  have hprod : C < c₀ * Real.sqrt (k : ℝ) := by
    have hm := (div_lt_iff₀ hc₀_pos).mp hsqrt_gt
    linarith [le_max_left C 0]
  have hlt_err : C / (k : ℝ) < c₀ / Real.sqrt (k : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hmul : C * Real.sqrt (k : ℝ) < c₀ * (k : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hprod hsqrt_pos
      rwa [mul_assoc, Real.mul_self_sqrt hk_pos.le] at h1
    rwa [div_lt_div_iff₀ hk_pos hsqrt_pos]
  linarith

end QuantizationErrorCounterexample

end Papers.arxiv_2510_07500

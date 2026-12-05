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

public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Papers.arxiv_2510_07500.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Invariance

/-!
# SurpMark Discretization Theory, $f$-Divergence Regularity, and Quantization Error Bounds

Formalization of the quantization and $f$-divergence discretization results for
`arXiv:2510.07500v1` (*Black-Box Detection of LLM-Generated Text Using Generalized
Jensen-Shannon Divergence*), under standard Lean axioms:

## Main declarations

* **Stationarity of quantized Markov kernels** (Lemma D.10, `lem:quant-stationary`):
  `quantizedStationaryWeight`, `quantizedEdgeMeasure`, `quantizedTransitionMatrix`,
  `isProbDist_quantizedStationaryWeight`, `isStochasticMatrix_quantizedTransitionMatrix`,
  `quantizedStationaryWeight_isStationary`, and `isStationaryMeasure_quantizedStationaryWeight`.
* **Regular $f$-divergence generators** (Assumption D.2, `assump:3`):
  `fConjugate`, `fDivPerspective`, `IsRegularFDivGenerator`, `IsRegularFDivGenerator.conjugate`,
  and `fJS_isRegularFDivGenerator`.
* **Approximate Lipschitz property of $f$-divergences** (Lemma D.3, `lemma:Lip`):
  counterexample `errata_lemma_lip_counterexample` to `example_paper.tex:L1374`, sharp repaired
  bounds `psi_approx_lipschitz_left`, `psi_approx_lipschitz_right`, and
  `gjsPerspective_approx_lipschitz`.
* **Quantization error of $f$-divergences** (Proposition D.5, `prop:quantization-error`):
  `toReal_csiszarFDiv_pmf_eq_sum_fDivPerspective` and `exists_partition_fDiv_quantization_le`
  for arbitrary probability measures without absolute continuity via `csiszarFDiv` and
  `fDivPerspective`.

## Source correspondence

* `example_paper.tex`:
  - Appendix D.2.1 (`\label{assump:3}`, `\label{lemma:Lip}`, `\label{prop:quantization-error}`,
    L1353–1393).
  - Appendix D.2.2 (`\label{lem:quant-stationary}`, L1515–1540).

## Formalization notes

* Lemma D.3 (`\label{lemma:Lip}`, `example_paper.tex:L1374`): drops the $+ C_1$ term arising from
  $\int_0^{p'} \log(1/u)\,du = p'(\log(1/p') + 1)$; refuted by `errata_lemma_lip_counterexample`
  and repaired in `psi_approx_lipschitz_left` and `psi_approx_lipschitz_right`.
-/

public section

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_07500

section QuantizedStationary

/-- Stationary bin probability `π_P(i) = ρ_P(B_i)` of the `i`-th interval bin under `ρ_P`
(Lemma D.10, `example_paper.tex:L1520`). -/
noncomputable def quantizedStationaryWeight {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_P : Measure ℝ) (i : Fin k) : ℝ :=
  ρ_P.real (intervalBin hk b i)

theorem quantizedStationaryWeight_def {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_P : Measure ℝ) (i : Fin k) :
    quantizedStationaryWeight hk b ρ_P i = ρ_P.real (intervalBin hk b i) := by rfl

@[simp]
theorem quantizedStationaryWeight_apply {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_P : Measure ℝ) (i : Fin k) :
    quantizedStationaryWeight hk b ρ_P i = ρ_P.real (intervalBin hk b i) := by rfl

/-- Quantized edge mass `Z_P(i, j) = ∫_{B_i} S_P(B_j | x) dρ_P(x)`
(Lemma D.10, `example_paper.tex:L1521`). -/
noncomputable def quantizedEdgeMeasure {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) (ρ_P : Measure ℝ) (i j : Fin k) : ℝ :=
  ∫ x in intervalBin hk b i, (S_P x).real (intervalBin hk b j) ∂ρ_P

theorem quantizedEdgeMeasure_def {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) (ρ_P : Measure ℝ) (i j : Fin k) :
    quantizedEdgeMeasure hk b S_P ρ_P i j =
      ∫ x in intervalBin hk b i, (S_P x).real (intervalBin hk b j) ∂ρ_P := by rfl

@[simp]
theorem quantizedEdgeMeasure_apply {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) (ρ_P : Measure ℝ) (i j : Fin k) :
    quantizedEdgeMeasure hk b S_P ρ_P i j =
      ∫ x in intervalBin hk b i, (S_P x).real (intervalBin hk b j) ∂ρ_P := by rfl

/-- Induced `k`-state transition matrix `M_P(j | i) = Z_P(i, j) / π_P(i)` when `π_P(i) > 0`,
defaulting to the identity row `if i = j then 1 else 0` on null-mass bins (Lemma D.10). -/
noncomputable def quantizedTransitionMatrix {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) (ρ_P : Measure ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if ρ_P.real (intervalBin hk b i) = 0 then if i = j then 1 else 0
    else quantizedEdgeMeasure hk b S_P ρ_P i j / quantizedStationaryWeight hk b ρ_P i

theorem quantizedTransitionMatrix_def {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) (ρ_P : Measure ℝ) :
    quantizedTransitionMatrix hk b S_P ρ_P = Matrix.of fun i j ↦
      if ρ_P.real (intervalBin hk b i) = 0 then if i = j then 1 else 0
      else quantizedEdgeMeasure hk b S_P ρ_P i j / quantizedStationaryWeight hk b ρ_P i := by rfl

@[simp]
theorem quantizedTransitionMatrix_apply {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) (ρ_P : Measure ℝ) (i j : Fin k) :
    quantizedTransitionMatrix hk b S_P ρ_P i j =
      if ρ_P.real (intervalBin hk b i) = 0 then if i = j then 1 else 0
      else quantizedEdgeMeasure hk b S_P ρ_P i j / quantizedStationaryWeight hk b ρ_P i := by rfl

private lemma sum_measureReal_intervalBin {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∑ i : Fin k, μ.real (intervalBin hk b i) = μ.real Set.univ := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) (intervalBin hk b) :=
    fun i _ j _ hij ↦ pairwise_disjoint_intervalBin hk b hij
  rw [← measureReal_biUnion_finset hdisj (fun i _ ↦ measurableSet_intervalBin hk b i)]
  simp [iUnion_intervalBin hk b]

private lemma integrable_kernel_measureReal_intervalBin {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) [IsMarkovKernel S_P] (μ : Measure ℝ) [IsFiniteMeasure μ] (j : Fin k) :
    Integrable (fun x ↦ (S_P x).real (intervalBin hk b j)) μ := by
  have hm : Measurable (fun x ↦ (S_P x).real (intervalBin hk b j)) :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe S_P (measurableSet_intervalBin hk b j))
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq]⟩

/-- For any probability measure `ρ_P` on `ℝ`, `quantizedStationaryWeight hk b ρ_P` is a discrete
probability distribution on `Fin k`. -/
theorem isProbDist_quantizedStationaryWeight {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (ρ_P : Measure ℝ) [IsProbabilityMeasure ρ_P] :
    IsProbDist (quantizedStationaryWeight hk b ρ_P) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  simp_rw [quantizedStationaryWeight_apply]
  rw [sum_measureReal_intervalBin hk b ρ_P, probReal_univ]

/-- For any Markov kernel `S_P` and finite measure `ρ_P`, `quantizedTransitionMatrix hk b S_P ρ_P`
is row-stochastic. -/
theorem isStochasticMatrix_quantizedTransitionMatrix {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) [IsMarkovKernel S_P] (ρ_P : Measure ℝ) [IsFiniteMeasure ρ_P] :
    IsStochasticMatrix (quantizedTransitionMatrix hk b S_P ρ_P) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [quantizedTransitionMatrix_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg) measureReal_nonneg
  · simp_rw [quantizedTransitionMatrix_apply]
    by_cases h0 : ρ_P.real (intervalBin hk b i) = 0
    · simp [h0]
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ← Finset.sum_div,
        quantizedEdgeMeasure_apply, quantizedStationaryWeight_apply]
      rw [← (integral_finset_sum_real Finset.univ fun j _ ↦
        (integrable_kernel_measureReal_intervalBin hk b S_P ρ_P j).integrableOn).2]
      have hsum_one : ∀ x, ∑ j : Fin k, (S_P x).real (intervalBin hk b j) = 1 := fun x ↦ by
        rw [sum_measureReal_intervalBin hk b (S_P x), probReal_univ]
      simp_rw [hsum_one, setIntegral_const, smul_eq_mul, mul_one]; exact div_self h0

private lemma weight_mul_transition_eq_edge {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) (ρ_P : Measure ℝ) [IsFiniteMeasure ρ_P] (i j : Fin k) :
    quantizedStationaryWeight hk b ρ_P i * quantizedTransitionMatrix hk b S_P ρ_P i j =
      quantizedEdgeMeasure hk b S_P ρ_P i j := by
  rw [quantizedStationaryWeight_apply, quantizedTransitionMatrix_apply]
  by_cases h0 : ρ_P.real (intervalBin hk b i) = 0
  · rw [ite_eq_left h0, h0, zero_mul, quantizedEdgeMeasure_apply]
    have hm0 := (measureReal_eq_zero_iff (h := measure_ne_top ρ_P _)).mp h0
    rw [Measure.restrict_eq_zero.mpr hm0, integral_zero_measure]
  · rw [ite_eq_right h0, quantizedStationaryWeight_apply, mul_div_cancel₀ _ h0]

/-- **Lemma D.10 (`lem:quant-stationary`)**: if `ρ_P` is an invariant probability measure of the
Markov kernel `S_P`, then `quantizedStationaryWeight hk b ρ_P` is stationary for
`quantizedTransitionMatrix hk b S_P ρ_P`. -/
theorem quantizedStationaryWeight_isStationary {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) [IsMarkovKernel S_P] (ρ_P : Measure ℝ) [IsProbabilityMeasure ρ_P]
    (hinv : S_P.Invariant ρ_P) (j : Fin k) :
    ∑ i : Fin k,
        quantizedStationaryWeight hk b ρ_P i * quantizedTransitionMatrix hk b S_P ρ_P i j =
      quantizedStationaryWeight hk b ρ_P j := by
  simp_rw [weight_mul_transition_eq_edge, quantizedEdgeMeasure_apply]
  rw [← integral_iUnion_fintype (fun i ↦ measurableSet_intervalBin hk b i)
    (pairwise_disjoint_intervalBin hk b)
    (fun i ↦ (integrable_kernel_measureReal_intervalBin hk b S_P ρ_P j).integrableOn),
    iUnion_intervalBin hk b, setIntegral_univ, quantizedStationaryWeight_apply, Measure.real]
  simp_rw [Measure.real]
  rw [integral_toReal (Kernel.measurable_coe S_P (measurableSet_intervalBin hk b j)).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _),
    ← Measure.bind_apply (measurableSet_intervalBin hk b j) S_P.aemeasurable, hinv.def]

/-- Matrix-vector stationarity formulation of Lemma D.10 (`π_P ᵥ* M_P = π_P`). -/
theorem isStationaryMeasure_quantizedStationaryWeight {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (S_P : Kernel ℝ ℝ) [IsMarkovKernel S_P] (ρ_P : Measure ℝ) [IsProbabilityMeasure ρ_P]
    (hinv : S_P.Invariant ρ_P) :
    IsStationaryMeasure (quantizedTransitionMatrix hk b S_P ρ_P)
      (quantizedStationaryWeight hk b ρ_P) := by
  rw [isStationaryMeasure_iff]; ext j
  simpa [Matrix.vecMul, dotProduct] using quantizedStationaryWeight_isStationary hk b S_P ρ_P hinv j

end QuantizedStationary

section RegularFDivGenerator

/-- Csiszár conjugate generator `f*(t) = t * f(1 / t)` for `t > 0`, extended to `t ≤ 0` by its
right-hand limit `lim_{s ↓ 0} s * f(1 / s)`. -/
noncomputable def fConjugate (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then t * f (1 / t) else limUnder (𝓝[>] 0) (fun s ↦ s * f (1 / s))

theorem fConjugate_def (f : ℝ → ℝ) (t : ℝ) :
    fConjugate f t =
      if 0 < t then t * f (1 / t) else limUnder (𝓝[>] 0) (fun s ↦ s * f (1 / s)) := by rfl

theorem fConjugate_of_pos (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    fConjugate f t = t * f (1 / t) := by rw [fConjugate_def, ite_eq_left ht]

theorem fConjugate_of_nonpos (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    fConjugate f t = limUnder (𝓝[>] 0) (fun s ↦ s * f (1 / s)) := by
  rw [fConjugate_def, ite_eq_right (not_lt.mpr ht)]

theorem fConjugate_zero (f : ℝ → ℝ) :
    fConjugate f 0 = limUnder (𝓝[>] 0) (fun s ↦ s * f (1 / s)) := fConjugate_of_nonpos f le_rfl

@[simp]
theorem fConjugate_one (f : ℝ → ℝ) : fConjugate f 1 = f 1 := by
  rw [fConjugate_of_pos f zero_lt_one, div_one, one_mul]

/-- Csiszár bivariate perspective `ψ_f(p, q) = q * f(p / q)` for `q ≠ 0`, with boundary value
`ψ_f(p, 0) = p * f*(0)` guarding division by zero. -/
noncomputable def fDivPerspective (f : ℝ → ℝ) (p q : ℝ) : ℝ :=
  if q = 0 then p * fConjugate f 0 else q * f (p / q)

theorem fDivPerspective_def (f : ℝ → ℝ) (p q : ℝ) :
    fDivPerspective f p q = if q = 0 then p * fConjugate f 0 else q * f (p / q) := by rfl

theorem fDivPerspective_of_ne_zero (f : ℝ → ℝ) (p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    fDivPerspective f p q = q * f (p / q) := by rw [fDivPerspective_def, ite_eq_right hq]

@[simp]
theorem fDivPerspective_zero_right (f : ℝ → ℝ) (p : ℝ) :
    fDivPerspective f p 0 = p * fConjugate f 0 := by rw [fDivPerspective_def, ite_eq_left rfl]

theorem fDivPerspective_zero_zero (f : ℝ → ℝ) : fDivPerspective f 0 0 = 0 := by
  simp [fDivPerspective_def]

/-- **Assumption D.2 (`assump:3`)**: regular $f$-divergence generator with convexity on `(0, ∞)`,
`f(1) = 0`, right-continuous boundary values `|f(0)| ≤ C₀` and `|f*(0)| ≤ C₀'`, logarithmic
first-derivative bounds on `(0, 1)`, and `O(1 / t)` second-derivative bounds on `(0, ∞)` for `f`
and `f*`. -/
def IsRegularFDivGenerator (f : ℝ → ℝ) (C₀ C₀' C₁ C₁' C₂ C₂' : ℝ) : Prop :=
  ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
  Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
  Tendsto (fun t ↦ t * f (1 / t)) (𝓝[>] 0) (𝓝 (fConjugate f 0)) ∧
  (∀ t > 0, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t) ∧
  |f 0| ≤ C₀ ∧ |fConjugate f 0| ≤ C₀' ∧
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv f t| ≤ C₁ * max 1 (Real.log (1 / t))) ∧
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv (fConjugate f) t| ≤ C₁' * max 1 (Real.log (1 / t))) ∧
  (∀ t > 0, (t / 2) * deriv (deriv f) t ≤ C₂) ∧
  (∀ t > 0, (t / 2) * deriv (deriv (fConjugate f)) t ≤ C₂')

theorem isRegularFDivGenerator_def (f : ℝ → ℝ) (C₀ C₀' C₁ C₁' C₂ C₂' : ℝ) :
    IsRegularFDivGenerator f C₀ C₀' C₁ C₁' C₂ C₂' =
      (ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
      Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      Tendsto (fun t ↦ t * f (1 / t)) (𝓝[>] 0) (𝓝 (fConjugate f 0)) ∧
      (∀ t > 0, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t) ∧
      |f 0| ≤ C₀ ∧ |fConjugate f 0| ≤ C₀' ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv f t| ≤ C₁ * max 1 (Real.log (1 / t))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv (fConjugate f) t| ≤ C₁' * max 1 (Real.log (1 / t))) ∧
      (∀ t > 0, (t / 2) * deriv (deriv f) t ≤ C₂) ∧
      (∀ t > 0, (t / 2) * deriv (deriv (fConjugate f)) t ≤ C₂')) := by rfl

private lemma convexOn_fConjugate {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ (Set.Ioi 0) (fConjugate f) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [fConjugate_of_pos f hy]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp [fConjugate_of_pos f hx]
  have hxy : 0 < a * x + b * y := add_pos (mul_pos ha_pos hx) (mul_pos hb_pos hy)
  rw [fConjugate_of_pos f hxy, fConjugate_of_pos f hx, fConjugate_of_pos f hy]
  set u := a * x / (a * x + b * y); set v := b * y / (a * x + b * y)
  have huv : u + v = 1 := by dsimp [u, v]; rw [← add_div, div_self hxy.ne']
  have hcomb : u * (1 / x) + v * (1 / y) = 1 / (a * x + b * y) := by
    dsimp [u, v]; field_simp [hx.ne', hy.ne', hxy.ne']; rw [hab]
  have h := hf.2 (one_div_pos.mpr hx) (one_div_pos.mpr hy)
    (div_nonneg (mul_nonneg ha hx.le) hxy.le) (div_nonneg (mul_nonneg hb hy.le) hxy.le) huv
  simp only [smul_eq_mul] at h; rw [hcomb] at h
  have hmul := mul_le_mul_of_nonneg_left h hxy.le
  have hrhs : (a * x + b * y) * (u * f (1 / x) + v * f (1 / y)) =
      a * (x * f (1 / x)) + b * (y * f (1 / y)) := by dsimp [u, v]; field_simp [hxy.ne']
  linarith

private lemma hasDerivAt_fConjugate {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (1 / t)) :
    HasDerivAt (fConjugate f) (f (1 / t) - (1 / t) * deriv f (1 / t)) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  have hmul := (hasDerivAt_id t).mul (hf.hasDerivAt.comp t hinv)
  have hval : 1 * f (1 / t) + t * (deriv f (1 / t) * -(t ^ 2)⁻¹) =
      f (1 / t) - (1 / t) * deriv f (1 / t) := by field_simp [ht.ne']; ring
  dsimp only [Function.comp_apply, id_eq] at hmul
  rw [hval] at hmul
  exact hmul.congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with s hs using fConjugate_of_pos f hs)

private lemma hasDerivAt_deriv_fConjugate {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ s > 0, DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s) :
    HasDerivAt (deriv (fConjugate f)) ((1 / t ^ 3) * deriv (deriv f) (1 / t)) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  have h1 := (hf (1 / t) (one_div_pos.mpr ht)).1.hasDerivAt.comp t hinv
  have h2 := (hf (1 / t) (one_div_pos.mpr ht)).2.hasDerivAt.comp t hinv
  have hsub := h1.sub (hinv.mul h2)
  have hval : deriv f (1 / t) * -(t ^ 2)⁻¹ -
      (-(t ^ 2)⁻¹ * deriv f (1 / t) + (1 / t) * (deriv (deriv f) (1 / t) * -(t ^ 2)⁻¹)) =
      (1 / t ^ 3) * deriv (deriv f) (1 / t) := by field_simp [ht.ne']; ring
  dsimp only [Function.comp_apply, id_eq] at hsub
  rw [hval] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (hasDerivAt_fConjugate hs (hf (1 / s) (one_div_pos.mpr hs)).1).deriv

/-- Involution of `fConjugate` on `(0, ∞)`. -/
theorem fConjugate_fConjugate_of_pos (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    fConjugate (fConjugate f) t = f t := by
  rw [fConjugate_of_pos _ ht, fConjugate_of_pos _ (one_div_pos.mpr ht), one_div_one_div]
  field_simp [ht.ne']

/-- Involution of `fConjugate` at `0` for right-continuous generators. -/
theorem fConjugate_fConjugate_zero {f : ℝ → ℝ} (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    fConjugate (fConjugate f) 0 = f 0 := by
  rw [fConjugate_zero]
  have hev : (fun s : ℝ ↦ s * fConjugate f (1 / s)) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [fConjugate_of_pos f (one_div_pos.mpr hs), one_div_one_div]; field_simp [hs.ne']
  exact (hcont0.congr' hev.symm).limUnder_eq

/-- Perspective duality: `ψ_{f*}(q, p) = ψ_f(p, q)` for all `p, q ≥ 0`. -/
theorem fDivPerspective_fConjugate {f : ℝ → ℝ} (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    fDivPerspective (fConjugate f) q p = fDivPerspective f p q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simp [fDivPerspective_def]
    · rw [fDivPerspective_zero_right, fConjugate_fConjugate_zero hcont0,
        fDivPerspective_of_ne_zero f 0 hq_pos.ne', zero_div]
  · rw [fDivPerspective_of_ne_zero _ q hp_pos.ne']
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · rw [zero_div, fDivPerspective_zero_right]
    · rw [fDivPerspective_of_ne_zero f p hq_pos.ne',
        fConjugate_of_pos f (div_pos hq_pos hp_pos), one_div_div]
      field_simp [hp_pos.ne', hq_pos.ne']

/-- Symmetry of `IsRegularFDivGenerator` under Csiszár conjugation `f ↦ f*`. -/
theorem IsRegularFDivGenerator.conjugate {f : ℝ → ℝ} {C₀ C₀' C₁ C₁' C₂ C₂' : ℝ}
    (hf : IsRegularFDivGenerator f C₀ C₀' C₁ C₁' C₂ C₂') :
    IsRegularFDivGenerator (fConjugate f) C₀' C₀ C₁' C₁ C₂' C₂ := by
  rcases hf with ⟨hcvx, hf1, hcont0, hcont_conj, hdiff, hC0, hC0', hC1, hC1', hC2, hC2'⟩
  have heq_pos : (fun s : ℝ ↦ s * fConjugate f (1 / s)) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [fConjugate_of_pos f (one_div_pos.mpr hs), one_div_one_div]; field_simp [hs.ne']
  have hcc0 := fConjugate_fConjugate_zero hcont0
  have heq_Ioi : EqOn (fConjugate (fConjugate f)) f (Set.Ioi 0) :=
    fun t ht ↦ fConjugate_fConjugate_of_pos f ht
  have hderiv1 : ∀ t > 0, deriv (fConjugate (fConjugate f)) t = deriv f t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) heq_Ioi)
  have hderiv2 : ∀ t > 0, deriv (deriv (fConjugate (fConjugate f))) t = deriv (deriv f) t :=
    fun t ht ↦ Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hderiv1 s hs)
  refine ⟨convexOn_fConjugate hcvx, by rw [fConjugate_one, hf1], ?_, ?_, ?_, hC0',
    by rwa [hcc0], hC1', fun t ht ↦ by rw [hderiv1 t ht.1]; exact hC1 t ht, hC2',
    fun t ht ↦ by rw [hderiv2 t ht]; exact hC2 t ht⟩
  · exact hcont_conj.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using
      (fConjugate_of_pos f ht).symm)
  · rw [hcc0]; exact hcont0.congr' heq_pos.symm
  · exact fun t ht ↦
      ⟨(hasDerivAt_fConjugate ht (hdiff (1 / t) (one_div_pos.mpr ht)).1).differentiableAt,
        (hasDerivAt_deriv_fConjugate ht hdiff).differentiableAt⟩

/-- Conjugate of `fJS w` on `(0, ∞)` is `fJS (1 - w)`. -/
theorem fConjugate_fJS_of_pos {w t : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (ht : 0 < t) :
    fConjugate (fJS w) t = fJS (1 - w) t := by
  rw [fConjugate_of_pos _ ht, fJS_def, fJS_def]
  have hden1 : w * (1 / t) + 1 - w = ((1 - w) * t + w) / t := by field_simp [ht.ne']; ring
  have hpos : 0 < (1 - w) * t + w := by linarith [mul_pos (sub_pos.mpr hw1) ht]
  have h1 : (1 / t) / (w * (1 / t) + 1 - w) = 1 / ((1 - w) * t + w) := by
    rw [hden1]; field_simp [ht.ne', hpos.ne']
  have h2 : 1 / (w * (1 / t) + 1 - w) = t / ((1 - w) * t + w) := by
    rw [hden1]; field_simp [ht.ne', hpos.ne']
  rw [h1, h2, show (1 - w) * t + 1 - (1 - w) = (1 - w) * t + w by ring]
  field_simp [ht.ne']; ring

private lemma tendsto_fJS_nhdsGT_zero {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Tendsto (fJS w) (𝓝[>] 0) (𝓝 (fJS w 0)) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hev : fJS w =ᶠ[𝓝[>] 0] fun t ↦
      w * (t * Real.log t) - (w * t + 1 - w) * Real.log (w * t + 1 - w) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hden : 0 < w * t + 1 - w := by nlinarith
    rw [fJS_def, Real.log_div ht.ne' hden.ne', Real.log_div one_ne_zero hden.ne', Real.log_one]
    ring
  have hc : Continuous (fun t : ℝ ↦
      w * (t * Real.log t) - (w * t + 1 - w) * Real.log (w * t + 1 - w)) :=
    (continuous_const.mul Real.continuous_mul_log).sub (Real.continuous_mul_log.comp (by fun_prop))
  have htend := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hval : w * (0 * Real.log 0) - (w * 0 + 1 - w) * Real.log (w * 0 + 1 - w) = fJS w 0 := by
    rw [show w * 0 + 1 - w = 1 - w by ring, fJS_zero, Real.log_div one_ne_zero h1w.ne',
      Real.log_one]
    ring
  rw [hval] at htend; exact htend.congr' hev.symm

@[simp]
theorem fConjugate_fJS_zero {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    fConjugate (fJS w) 0 = w * Real.log (1 / w) := by
  rw [fConjugate_zero]
  have hev : (fun s : ℝ ↦ s * fJS w (1 / s)) =ᶠ[𝓝[>] 0] fJS (1 - w) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← fConjugate_of_pos (fJS w) hs, fConjugate_fJS_of_pos hw0 hw1 hs]
  have htend := (tendsto_fJS_nhdsGT_zero (sub_nonneg.mpr hw1.le) (by linarith)).congr' hev.symm
  rw [fJS_zero, show 1 - (1 - w) = w by ring] at htend; exact htend.limUnder_eq

/-- For `0 < w < 1` and `p, q ≥ 0`, `fDivPerspective (fJS w) p q = gjsPerspective w p q`. -/
theorem fDivPerspective_fJS_eq_gjsPerspective {w p q : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    fDivPerspective (fJS w) p q = gjsPerspective w p q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [fDivPerspective_zero_right, fConjugate_fJS_zero hw0 hw1, gjsPerspective_def]
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    · simp only [mul_zero, add_zero, zero_div, Real.log_zero]
      rw [show p / (w * p) = 1 / w by field_simp [hp_pos.ne', hw0.ne']]; ring
  · rw [fDivPerspective_of_ne_zero _ p hq_pos.ne', gjsPerspective_eq_mul_fJS hq_pos.ne']

private lemma hasDerivAt_fJS {w t : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (ht : 0 < t) :
    HasDerivAt (fJS w) (w * Real.log (t / (w * t + 1 - w))) t := by
  have hden : 0 < w * t + 1 - w := by nlinarith
  have hev : fJS w =ᶠ[𝓝 t] fun s ↦
      w * (s * Real.log s) - (w * s + 1 - w) * Real.log (w * s + 1 - w) := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    have hds : 0 < w * s + 1 - w := by nlinarith
    rw [fJS_def, Real.log_div hs.ne' hds.ne', Real.log_div one_ne_zero hds.ne', Real.log_one]; ring
  have hd_aff : HasDerivAt (fun s : ℝ ↦ w * s + 1 - w) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).add_const (1 - w)
  have hd := ((Real.hasDerivAt_mul_log ht.ne').const_mul w).sub
    ((Real.hasDerivAt_mul_log hden.ne').comp t hd_aff)
  have hval : w * (Real.log t + 1) - (Real.log (w * t + 1 - w) + 1) * w =
      w * Real.log (t / (w * t + 1 - w)) := by rw [Real.log_div ht.ne' hden.ne']; ring
  rw [hval] at hd; exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_fJS {w t : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (ht : 0 < t) :
    HasDerivAt (deriv (fJS w)) (w * (1 - w) / (t * (w * t + 1 - w))) t := by
  have hden : 0 < w * t + 1 - w := by nlinarith
  have hev : deriv (fJS w) =ᶠ[𝓝 t] fun s ↦ w * (Real.log s - Real.log (w * s + 1 - w)) := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    have hds : 0 < w * s + 1 - w := by nlinarith
    rw [(hasDerivAt_fJS hw0 hw1 hs).deriv, Real.log_div hs.ne' hds.ne']
  have hd_aff : HasDerivAt (fun s : ℝ ↦ w * s + 1 - w) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).add_const (1 - w)
  have hd := ((Real.hasDerivAt_log ht.ne').sub
    ((Real.hasDerivAt_log hden.ne').comp t hd_aff)).const_mul w
  have hval : w * (t⁻¹ - (w * t + 1 - w)⁻¹ * w) = w * (1 - w) / (t * (w * t + 1 - w)) := by
    field_simp [ht.ne', hden.ne']; ring
  rw [hval] at hd; exact hd.congr_of_eventuallyEq hev

private lemma fJS_regular_core {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ConvexOn ℝ (Set.Ioi 0) (fJS w) ∧
    (∀ t > 0, DifferentiableAt ℝ (fJS w) t ∧ DifferentiableAt ℝ (deriv (fJS w)) t) ∧
    |fJS w 0| ≤ (1 - w) * Real.log (1 / (1 - w)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv (fJS w) t| ≤ w * max 1 (Real.log (1 / t))) ∧
    (∀ t > 0, (t / 2) * deriv (deriv (fJS w)) t ≤ w / 2) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hdiff : ∀ t > 0, DifferentiableAt ℝ (fJS w) t ∧ DifferentiableAt ℝ (deriv (fJS w)) t :=
    fun t ht ↦ ⟨(hasDerivAt_fJS hw0 hw1 ht).differentiableAt,
      (hasDerivAt_deriv_fJS hw0 hw1 ht).differentiableAt⟩
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fJS w) := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
      (fun t ht ↦ (hdiff t ht).1.differentiableWithinAt)
      (fun t ht ↦ (hdiff t ht).2.differentiableWithinAt) fun t (ht : 0 < t) ↦ ?_
    change 0 ≤ deriv (deriv (fJS w)) t; rw [(hasDerivAt_deriv_fJS hw0 hw1 ht).deriv]
    exact div_nonneg (mul_nonneg hw0.le h1w.le) (mul_nonneg ht.le (by nlinarith))
  refine ⟨hcvx, hdiff, ?_, ?_, ?_⟩
  · rw [fJS_zero, abs_of_nonneg]
    exact mul_nonneg h1w.le (Real.log_nonneg ((one_le_div h1w).mpr (by linarith)))
  · intro t ⟨ht0, ht1⟩
    rw [(hasDerivAt_fJS hw0 hw1 ht0).deriv]
    have hden : 0 < w * t + 1 - w := by nlinarith
    have hlog_neg := Real.log_neg (div_pos ht0 hden) ((div_lt_one hden).mpr (by nlinarith))
    rw [abs_mul, abs_of_pos hw0, abs_of_neg hlog_neg, ← Real.log_inv, inv_div]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (div_pos hden ht0)
      (div_le_div_of_nonneg_right (by nlinarith) ht0.le)).trans (le_max_right 1 _)) hw0.le
  · intro t ht
    rw [(hasDerivAt_deriv_fJS hw0 hw1 ht).deriv]
    have hden : 0 < w * t + 1 - w := by nlinarith
    rw [show (t / 2) * (w * (1 - w) / (t * (w * t + 1 - w))) =
      (w / 2) * ((1 - w) / (w * t + 1 - w)) by field_simp [ht.ne', hden.ne']]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hden).mpr (by nlinarith))

/-- For `0 < w < 1`, the GJS generator `fJS w` satisfies Assumption D.2 (`IsRegularFDivGenerator`)
with explicit constants. -/
theorem fJS_isRegularFDivGenerator {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    IsRegularFDivGenerator (fJS w)
      ((1 - w) * Real.log (1 / (1 - w))) (w * Real.log (1 / w))
      w (1 - w) (w / 2) ((1 - w) / 2) := by
  obtain ⟨hcvx, hdiff, hC0, hC1, hC2⟩ := fJS_regular_core hw0 hw1
  obtain ⟨_, _, hC0', hC1', hC2'⟩ := fJS_regular_core (sub_pos.mpr hw1) (by linarith : 1 - w < 1)
  have heq_Ioi : EqOn (fConjugate (fJS w)) (fJS (1 - w)) (Set.Ioi 0) :=
    fun t ht ↦ fConjugate_fJS_of_pos hw0 hw1 ht
  have hd1 : ∀ t > 0, deriv (fConjugate (fJS w)) t = deriv (fJS (1 - w)) t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) heq_Ioi)
  have hd2 : ∀ t > 0, deriv (deriv (fConjugate (fJS w))) t = deriv (deriv (fJS (1 - w))) t :=
    fun t ht ↦ Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hd1 s hs)
  refine ⟨hcvx, fJS_one w, tendsto_fJS_nhdsGT_zero hw0.le hw1, ?_, hdiff, hC0, ?_, hC1,
    fun t ht ↦ by rw [hd1 t ht.1]; exact hC1' t ht, hC2,
    fun t ht ↦ by rw [hd2 t ht]; exact hC2' t ht⟩
  · rw [fConjugate_fJS_zero hw0 hw1]
    have hev : (fun t : ℝ ↦ t * fJS w (1 / t)) =ᶠ[𝓝[>] 0] fJS (1 - w) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← fConjugate_of_pos (fJS w) ht, fConjugate_fJS_of_pos hw0 hw1 ht]
    simpa [fJS_zero, show 1 - (1 - w) = w by ring] using
      (tendsto_fJS_nhdsGT_zero (sub_nonneg.mpr hw1.le) (by linarith)).congr' hev.symm
  · rw [fConjugate_fJS_zero hw0 hw1]
    simpa [fJS_zero, show 1 - (1 - w) = w by ring] using hC0'

end RegularFDivGenerator

section ApproxLipschitz

private noncomputable def lipCounterC0 : ℝ :=
  (1 / 2 : ℝ) * Real.log (41 / 25) + (4 / 5 : ℝ) * Real.arctan (5 / 4)

private noncomputable def lipCounterGen : ℝ → ℝ :=
  fun t ↦ if 0 < t then
    t * Real.log t - (1 / 2 : ℝ) * (t * Real.log (16 / 25 + t ^ 2)) -
      (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * t) + lipCounterC0
  else lipCounterC0

private lemma hasDerivAt_lipCounterGen {t : ℝ} (ht : 0 < t) :
    HasDerivAt lipCounterGen (Real.log t - (1 / 2 : ℝ) * Real.log (16 / 25 + t ^ 2)) t := by
  have hden : 0 < (16 / 25 : ℝ) + t ^ 2 := by positivity
  have hev : lipCounterGen =ᶠ[𝓝 t] fun s ↦
      s * Real.log s - (1 / 2 : ℝ) * (s * Real.log (16 / 25 + s ^ 2)) -
        (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * s) + lipCounterC0 := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s); simp [lipCounterGen, hs]
  have hd_sq : HasDerivAt (fun s : ℝ ↦ (16 / 25 : ℝ) + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (16 / 25 : ℝ)
  have hd2 := ((hasDerivAt_id t).mul ((Real.hasDerivAt_log hden.ne').comp t hd_sq)).const_mul
    (1 / 2 : ℝ)
  have hd3_in : HasDerivAt (fun s : ℝ ↦ (5 / 4 : ℝ) * s) (5 / 4 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (5 / 4 : ℝ)
  have hd3 := ((Real.hasDerivAt_arctan ((5 / 4 : ℝ) * t)).const_mul (4 / 5 : ℝ)).comp t hd3_in
  have hd := (((Real.hasDerivAt_mul_log ht.ne').sub hd2).sub hd3).add_const lipCounterC0
  have hval : (Real.log t + 1) -
      (1 / 2 : ℝ) * (1 * Real.log (16 / 25 + t ^ 2) +
        t * (((16 / 25 : ℝ) + t ^ 2)⁻¹ * (2 * t))) -
      ((4 / 5 : ℝ) * (1 / (1 + ((5 / 4 : ℝ) * t) ^ 2))) * (5 / 4 : ℝ) =
      Real.log t - (1 / 2 : ℝ) * Real.log (16 / 25 + t ^ 2) := by
    rw [show 1 + ((5 / 4 : ℝ) * t) ^ 2 = (25 / 16 : ℝ) * (16 / 25 + t ^ 2) by ring]
    field_simp [hden.ne']; ring
  dsimp only [Function.comp_apply, id_eq] at hd
  rw [hval] at hd; exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_lipCounterGen {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv lipCounterGen) ((16 / 25 : ℝ) / (t * (16 / 25 + t ^ 2))) t := by
  have hden : 0 < (16 / 25 : ℝ) + t ^ 2 := by positivity
  have hev : deriv lipCounterGen =ᶠ[𝓝 t] fun s ↦
      Real.log s - (1 / 2 : ℝ) * Real.log (16 / 25 + s ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using (hasDerivAt_lipCounterGen hs).deriv
  have hd_sq : HasDerivAt (fun s : ℝ ↦ (16 / 25 : ℝ) + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (16 / 25 : ℝ)
  have hd := (Real.hasDerivAt_log ht.ne').sub
    (((Real.hasDerivAt_log hden.ne').comp t hd_sq).const_mul (1 / 2 : ℝ))
  have hval : t⁻¹ - (1 / 2 : ℝ) * (((16 / 25 : ℝ) + t ^ 2)⁻¹ * (2 * t)) =
      (16 / 25 : ℝ) / (t * (16 / 25 + t ^ 2)) := by field_simp [ht.ne', hden.ne']; ring
  rw [hval] at hd; exact hd.congr_of_eventuallyEq hev

/-- **Counterexample to literal Lemma D.3 (`lemma:Lip`, `example_paper.tex:L1374`)**: there exists
a regular $f$-divergence generator satisfying Assumption D.2 (`IsRegularFDivGenerator`) and
probability values `p, p', q ∈ [0, 1]` (`p = 0`, `p' = 1 / 100`, `q = 1`) for which the literal
`example_paper.tex:L1374` bound without `+ C₁` strictly fails. -/
theorem errata_lemma_lip_counterexample :
    ∃ (f : ℝ → ℝ) (C₀ C₀' C₁ C₁' C₂ C₂' p p' q : ℝ),
      IsRegularFDivGenerator f C₀ C₀' C₁ C₁' C₂ C₂' ∧
      p ∈ Set.Icc 0 1 ∧ p' ∈ Set.Icc 0 1 ∧ q ∈ Set.Ioc 0 1 ∧ 0 < max p p' ∧
      (C₁ * max 1 (Real.log (1 / max p p')) + max C₀' C₂) * |p - p'| <
        |fDivPerspective f p' q - fDivPerspective f p q| := by
  refine ⟨lipCounterGen, lipCounterC0, 0, 1, lipCounterC0 + Real.pi, 1 / 2, 1 / 2, 0, 1 / 100, 1,
    ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · have hc₀_nn : 0 ≤ lipCounterC0 := by
      unfold lipCounterC0
      exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
        (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by norm_num)))
    have hdiff : ∀ t > 0,
        DifferentiableAt ℝ lipCounterGen t ∧ DifferentiableAt ℝ (deriv lipCounterGen) t :=
      fun t ht ↦ ⟨(hasDerivAt_lipCounterGen ht).differentiableAt,
        (hasDerivAt_deriv_lipCounterGen ht).differentiableAt⟩
    have hcvx : ConvexOn ℝ (Set.Ioi 0) lipCounterGen := by
      refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
        (fun t ht ↦ (hdiff t ht).1.differentiableWithinAt)
        (fun t ht ↦ (hdiff t ht).2.differentiableWithinAt) fun t (ht : 0 < t) ↦ ?_
      change 0 ≤ deriv (deriv lipCounterGen) t
      rw [(hasDerivAt_deriv_lipCounterGen ht).deriv]; positivity
    have hf1 : lipCounterGen 1 = 0 := by
      simp only [lipCounterGen, zero_lt_one, ↓reduceIte, lipCounterC0]; norm_num
    have hf0 : lipCounterGen 0 = lipCounterC0 := by simp [lipCounterGen]
    have hcont0 : Tendsto lipCounterGen (𝓝[>] 0) (𝓝 (lipCounterGen 0)) := by
      rw [hf0]
      have hev : lipCounterGen =ᶠ[𝓝[>] 0] fun s ↦
          s * Real.log s - (1 / 2 : ℝ) * (s * Real.log (16 / 25 + s ^ 2)) -
            (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * s) + lipCounterC0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); simp [lipCounterGen, hs]
      have hc_log : Continuous (fun s : ℝ ↦ Real.log (16 / 25 + s ^ 2)) :=
        Continuous.log (by fun_prop) (fun _ ↦ by positivity)
      have hc : Continuous (fun s : ℝ ↦
          s * Real.log s - (1 / 2 : ℝ) * (s * Real.log (16 / 25 + s ^ 2)) -
            (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * s) + lipCounterC0) :=
        (((Real.continuous_mul_log.sub (continuous_const.mul (continuous_id.mul hc_log))).sub
          (continuous_const.mul (Real.continuous_arctan.comp (by fun_prop)))).add continuous_const)
      simpa using ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    have hconj_pos : ∀ s > 0, s * lipCounterGen (1 / s) =
        -(1 / 2 : ℝ) * Real.log (1 + (16 / 25 : ℝ) * s ^ 2) -
          (4 / 5 : ℝ) * s * Real.arctan (5 / (4 * s)) + lipCounterC0 * s := by
      intro s hs
      have h1s : 0 < 1 / s := one_div_pos.mpr hs
      rw [show lipCounterGen (1 / s) = _ from ite_eq_left (c := 0 < 1 / s) h1s]
      have hsq : (16 / 25 : ℝ) + (1 / s) ^ 2 = (1 + (16 / 25 : ℝ) * s ^ 2) / s ^ 2 := by
        field_simp [hs.ne']; ring
      have hpos1 : 0 < 1 + (16 / 25 : ℝ) * s ^ 2 := by positivity
      rw [hsq, Real.log_div hpos1.ne' (pow_ne_zero 2 hs.ne'), Real.log_pow,
        Real.log_div one_ne_zero hs.ne', Real.log_one, zero_sub,
        show (5 / 4 : ℝ) * (1 / s) = 5 / (4 * s) by field_simp [hs.ne']]
      push_cast; field_simp [hs.ne']; ring
    have hconj_tend : Tendsto (fun s ↦ s * lipCounterGen (1 / s)) (𝓝[>] 0) (𝓝 0) := by
      have hbnd : Tendsto (fun s : ℝ ↦ (4 / 5 : ℝ) * s * Real.arctan (5 / (4 * s)))
          (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          have hc : Continuous (fun s : ℝ ↦ (4 / 5 : ℝ) * |s| * (Real.pi / 2)) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
          (by positivity)
      have hc1 : Tendsto (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + (16 / 25 : ℝ) * s ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + (16 / 25 : ℝ) * s ^ 2)) :=
          continuous_const.mul (Continuous.log (by fun_prop) (fun _ ↦ by positivity))
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hc3 : Tendsto (fun s : ℝ ↦ lipCounterC0 * s) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ lipCounterC0 * s) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have htot : Tendsto (fun s : ℝ ↦
          -(1 / 2 : ℝ) * Real.log (1 + (16 / 25 : ℝ) * s ^ 2) -
            (4 / 5 : ℝ) * s * Real.arctan (5 / (4 * s)) + lipCounterC0 * s) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc1.sub hbnd).add hc3
      exact htot.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using
        (hconj_pos s hs).symm)
    have hconj0 : fConjugate lipCounterGen 0 = 0 :=
      (fConjugate_zero _).trans hconj_tend.limUnder_eq
    refine ⟨hcvx, hf1, hcont0, by rwa [hconj0], hdiff,
      by rw [hf0, abs_of_nonneg hc₀_nn], by rw [hconj0, abs_zero], ?_, ?_, ?_, ?_⟩
    · intro t ⟨ht0, _⟩
      rw [(hasDerivAt_lipCounterGen ht0).deriv, one_mul]
      have hlog_sq : Real.log t < (1 / 2 : ℝ) * Real.log (16 / 25 + t ^ 2) := by
        have h := Real.log_lt_log (pow_pos ht0 2) (by linarith : t ^ 2 < 16 / 25 + t ^ 2)
        rw [Real.log_pow, Nat.cast_ofNat] at h; linarith
      rw [abs_of_neg (by linarith)]
      by_cases ht35 : t ≤ 3 / 5
      · have hlog_np := Real.log_nonpos (by positivity) (by nlinarith : 16 / 25 + t ^ 2 ≤ 1)
        have hinv : -Real.log t = Real.log (1 / t) := by rw [one_div, Real.log_inv]
        linarith [le_max_right (1 : ℝ) (Real.log (1 / t))]
      · push Not at ht35
        rw [show -(Real.log t - (1 / 2 : ℝ) * Real.log (16 / 25 + t ^ 2)) =
          (1 / 2 : ℝ) * Real.log ((16 / 25 + t ^ 2) / t ^ 2) by
          rw [Real.log_div (by positivity) (pow_ne_zero 2 ht0.ne'), Real.log_pow, Nat.cast_ofNat]
          ring]
        have hrat : (16 / 25 + t ^ 2) / t ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (pow_pos ht0 2)]; nlinarith
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have hlog_le : Real.log ((16 / 25 + t ^ 2) / t ^ 2) ≤ 2 := by
          simpa using Real.log_le_log (by positivity) (hrat.trans hexp2)
        linarith [le_max_left (1 : ℝ) (Real.log (1 / t))]
    · intro t ⟨ht0, _⟩
      have h1t : 0 < 1 / t := one_div_pos.mpr ht0
      rw [(hasDerivAt_fConjugate ht0 (hdiff (1 / t) h1t).1).deriv,
        (hasDerivAt_lipCounterGen h1t).deriv,
        show lipCounterGen (1 / t) = _ from ite_eq_left (c := 0 < 1 / t) h1t]
      rw [show (1 / t) * Real.log (1 / t) -
          (1 / 2 : ℝ) * ((1 / t) * Real.log (16 / 25 + (1 / t) ^ 2)) -
          (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * (1 / t)) + lipCounterC0 -
          (1 / t) * (Real.log (1 / t) - (1 / 2 : ℝ) * Real.log (16 / 25 + (1 / t) ^ 2)) =
          lipCounterC0 - (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * (1 / t)) by ring]
      have hatan : |Real.arctan ((5 / 4 : ℝ) * (1 / t))| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have habs : |lipCounterC0 - (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * (1 / t))| ≤
          lipCounterC0 + Real.pi := by
        calc |lipCounterC0 - (4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * (1 / t))|
            ≤ |lipCounterC0| + |(4 / 5 : ℝ) * Real.arctan ((5 / 4 : ℝ) * (1 / t))| := abs_sub _ _
          _ = lipCounterC0 + (4 / 5 : ℝ) * |Real.arctan ((5 / 4 : ℝ) * (1 / t))| := by
              rw [abs_of_nonneg hc₀_nn, abs_mul, abs_of_pos (by norm_num)]
          _ ≤ lipCounterC0 + Real.pi := by linarith [Real.pi_pos]
      exact habs.trans (le_mul_of_one_le_right (by linarith [Real.pi_pos]) (le_max_left 1 _))
    · intro t ht
      rw [(hasDerivAt_deriv_lipCounterGen ht).deriv]
      have hden : 0 < (16 / 25 : ℝ) + t ^ 2 := by positivity
      rw [show (t / 2) * ((16 / 25 : ℝ) / (t * (16 / 25 + t ^ 2))) =
        (8 / 25 : ℝ) / (16 / 25 + t ^ 2) by field_simp [ht.ne', hden.ne']; ring,
        div_le_iff₀ hden]
      nlinarith
    · intro t ht
      have h1t : 0 < 1 / t := one_div_pos.mpr ht
      rw [(hasDerivAt_deriv_fConjugate ht hdiff).deriv, (hasDerivAt_deriv_lipCounterGen h1t).deriv]
      have hden : 0 < 1 + (16 / 25 : ℝ) * t ^ 2 := by positivity
      have hsimp : (t / 2) * ((1 / t ^ 3) * ((16 / 25 : ℝ) / ((1 / t) * (16 / 25 + (1 / t) ^ 2)))) =
          ((8 / 25 : ℝ) * t) / (1 + (16 / 25 : ℝ) * t ^ 2) := by
        rw [show (16 / 25 : ℝ) + (1 / t) ^ 2 = (1 + (16 / 25 : ℝ) * t ^ 2) / t ^ 2 by
          field_simp [ht.ne']; ring]
        field_simp [ht.ne', hden.ne']; ring
      rw [hsimp, div_le_iff₀ hden]; nlinarith [sq_nonneg (1 - (4 / 5 : ℝ) * t)]
  · rw [fDivPerspective_of_ne_zero _ _ one_ne_zero, fDivPerspective_of_ne_zero _ _ one_ne_zero]
    simp only [div_one, one_mul, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 100),
      one_div_one_div, show |(0 : ℝ) - 1 / 100| = 1 / 100 by norm_num,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hlog100_ge_one : 1 ≤ Real.log 100 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hm1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have hmul : (1 / 4 : ℝ) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := by nlinarith
        rwa [← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring] at hmul
      have hinv : (Real.exp (-1))⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm1
      rw [← Real.exp_neg, neg_neg] at hinv
      simpa using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 100)
    rw [max_eq_right hlog100_ge_one]
    have hf_val : lipCounterGen (1 / 100) - lipCounterGen 0 =
        -((1 / 100 : ℝ) * Real.log 100 +
          (1 / 200 : ℝ) * Real.log (16 / 25 + (1 / 100 : ℝ) ^ 2) +
          (4 / 5 : ℝ) * Real.arctan (1 / 80)) := by
      simp only [lipCounterGen, show (0 : ℝ) < 1 / 100 by norm_num, ↓reduceIte, lt_irrefl,
        show (5 / 4 : ℝ) * (1 / 100) = 1 / 80 by norm_num]
      rw [show Real.log (1 / 100 : ℝ) = -Real.log 100 by rw [one_div, Real.log_inv]]; ring
    rw [hf_val, abs_neg]
    have hlog_lb : -(9 / 3200 : ℝ) ≤ (1 / 200 : ℝ) * Real.log (16 / 25 + (1 / 100 : ℝ) ^ 2) := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16 / 25)
        (by norm_num : (16 / 25 : ℝ) ≤ 16 / 25 + (1 / 100 : ℝ) ^ 2)
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 16)
      have h3 : Real.log (16 / 25 : ℝ) = -Real.log (25 / 16 : ℝ) := by
        rw [show (16 / 25 : ℝ) = (25 / 16 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hatan_lb : (80 / 6401 : ℝ) ≤ Real.arctan (1 / 80) := by
      let g : ℝ → ℝ := fun u ↦ Real.arctan u - (6400 / 6401 : ℝ) * u
      have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 80)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 80)) (by fun_prop)
          (fun u _ ↦ ((Real.differentiableAt_arctan u).sub
            (differentiableAt_id.const_mul _)).differentiableWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        have hdg : HasDerivAt g (1 / (1 + u ^ 2) - (6400 / 6401 : ℝ) * 1) u :=
          (Real.hasDerivAt_arctan u).sub ((hasDerivAt_id u).const_mul (6400 / 6401 : ℝ))
        rw [hdg.deriv, one_div]
        have hu2 : 1 + u ^ 2 ≤ 6401 / 6400 := by nlinarith [hu.1, hu.2]
        linarith [(le_inv_comm₀ (by norm_num : (0 : ℝ) < 6400 / 6401)
          (by positivity : 0 < 1 + u ^ 2)).mpr (by linarith)]
      have h01 := hg_mono (Set.left_mem_Icc.mpr (by norm_num))
        (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
      dsimp [g] at h01; rw [Real.arctan_zero] at h01; linarith
    rw [abs_of_pos (by linarith)]; linarith

private noncomputable def logMaxAntideriv (u : ℝ) : ℝ :=
  if u ≤ Real.exp (-1) then u - u * Real.log u else u + Real.exp (-1)

private lemma logMaxAntideriv_sub_le {p p' : ℝ} (hp : 0 ≤ p) (hpp' : p < p') :
    logMaxAntideriv p' - logMaxAntideriv p ≤ (max 1 (Real.log (1 / p')) + 1) * (p' - p) := by
  have hp'_pos : 0 < p' := hp.trans_lt hpp'
  by_cases hp'_le : p' ≤ Real.exp (-1)
  · have hp_le : p ≤ Real.exp (-1) := hpp'.le.trans hp'_le
    have hmax : max 1 (Real.log (1 / p')) = -Real.log p' := by
      rw [one_div, Real.log_inv, max_eq_right]
      have h := Real.log_le_log hp'_pos hp'_le; rw [Real.log_exp] at h; linarith
    rw [logMaxAntideriv, logMaxAntideriv, ite_eq_left hp'_le, ite_eq_left hp_le, hmax]
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp; ring_nf; exact le_rfl
    · nlinarith [Real.log_lt_log hp_pos hpp']
  · push Not at hp'_le
    have hmax : max 1 (Real.log (1 / p')) = 1 := by
      rw [one_div, Real.log_inv, max_eq_left]
      have h := Real.log_lt_log (Real.exp_pos (-1)) hp'_le; rw [Real.log_exp] at h; linarith
    rw [logMaxAntideriv, ite_eq_right (not_le.mpr hp'_le), hmax]
    by_cases hp_le : p ≤ Real.exp (-1)
    · rw [logMaxAntideriv, ite_eq_left hp_le]
      have hstep1 : 2 * Real.exp (-1) - (p - p * Real.log p) ≤ 2 * (Real.exp (-1) - p) := by
        rcases eq_or_lt_of_le hp with rfl | hp_pos
        · simp
        · have h := Real.log_le_log hp_pos hp_le; rw [Real.log_exp] at h; nlinarith
      linarith
    · rw [logMaxAntideriv, ite_eq_right hp_le]; linarith

/-- **Repaired Lemma D.3 (`lemma:Lip`, left argument)**: for any regular $f$-divergence generator
satisfying Assumption D.2 and `p, p', q ∈ [0, 1]` with `max p p' > 0`,
`|ψ_f(p', q) - ψ_f(p, q)| ≤ (C₁ * (max 1 (log(1 / max p p')) + 1) + max C₀' (2 * C₂)) * |p - p'|`.
-/
theorem psi_approx_lipschitz_left {f : ℝ → ℝ} {C₀ C₀' C₁ C₁' C₂ C₂' p p' q : ℝ}
    (hf : IsRegularFDivGenerator f C₀ C₀' C₁ C₁' C₂ C₂')
    (hp : p ∈ Set.Icc 0 1) (hp' : p' ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (_hmax : 0 < max p p') :
    |fDivPerspective f p' q - fDivPerspective f p q| ≤
      (C₁ * (max 1 (Real.log (1 / max p p')) + 1) + max C₀' (2 * C₂)) * |p - p'| := by
  rcases hf with ⟨hcvx, _, hcont0, hcont_conj, hdiff, _, hC0', hC1, _, _, _⟩
  have hC0'_nn : 0 ≤ C₀' := (abs_nonneg _).trans hC0'
  have hlog2_le : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    norm_num; simpa using Real.log_le_log (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
  have hhalf_bd : |deriv f (1 / 2)| ≤ C₁ := by
    have h := hC1 (1 / 2) ⟨by norm_num, by norm_num⟩; rwa [max_eq_left hlog2_le, mul_one] at h
  have hC1_nn : 0 ≤ C₁ := (abs_nonneg _).trans hhalf_bd
  have hderiv_mono : MonotoneOn (deriv f) (Set.Ioi 0) :=
    hcvx.monotoneOn_deriv fun s hs ↦ (hdiff s hs).1
  have hderiv_ge1 : ∀ t ≥ 1, |deriv f t| ≤ C₁ + C₀' := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hlow : -C₁ ≤ deriv f t := (neg_le_of_abs_le hhalf_bd).trans
      (hderiv_mono (by norm_num : (0 : ℝ) < 1 / 2) ht_pos (by linarith))
    have htend : Tendsto (fun s : ℝ ↦ (s * f (1 / s) - s * f t) / (1 - s * t))
        (𝓝[>] 0) (𝓝 (fConjugate f 0)) := by
      have hc1 : Tendsto (fun s : ℝ ↦ s * f t) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ s * f t) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hc2 : Tendsto (fun s : ℝ ↦ 1 - s * t) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun s : ℝ ↦ 1 - s * t) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hdiv := (hcont_conj.sub hc1).div hc2 one_ne_zero
      rwa [sub_zero, div_one] at hdiv
    have hle_conj : deriv f t ≤ fConjugate f 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr ht_pos)] with s ⟨hs0, hst⟩
      have h1s_gt : t < 1 / s := (lt_div_iff₀ hs0).mpr (by linarith [(lt_div_iff₀ ht_pos).mp hst])
      obtain ⟨c, ⟨hct, _⟩, hmvc⟩ := exists_hasDerivAt_eq_slope f (deriv f) h1s_gt
        (fun x hx ↦ (hdiff x (ht_pos.trans_le hx.1)).1.continuousAt.continuousWithinAt)
        fun x hx ↦ (hdiff x (ht_pos.trans hx.1)).1.hasDerivAt
      have hdt_le : deriv f t ≤ (f (1 / s) - f t) / (1 / s - t) :=
        hmvc ▸ hderiv_mono ht_pos (ht_pos.trans hct) hct.le
      have hden2 : 1 - s * t ≠ 0 := by
        linarith [(lt_div_iff₀ ht_pos).mp hst]
      rwa [show (f (1 / s) - f t) / (1 / s - t) = (s * f (1 / s) - s * f t) / (1 - s * t) by
        field_simp [hs0.ne', (sub_ne_zero.mpr h1s_gt.ne'), hden2]] at hdt_le
    exact abs_le.mpr
      ⟨by linarith, (hle_conj.trans ((le_abs_self _).trans hC0')).trans (by linarith)⟩
  have hwlog : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a < b →
      |fDivPerspective f b q - fDivPerspective f a q| ≤
        (C₁ * (max 1 (Real.log (1 / b)) + 1) + max C₀' (2 * C₂)) * (b - a) := by
    intro a b ha hb hab
    have hb_pos : 0 < b := ha.1.trans_lt hab
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · rw [fDivPerspective_zero_right, fDivPerspective_zero_right, ← sub_mul, abs_mul,
        abs_of_pos (sub_pos.mpr hab), mul_comm (b - a)]
      refine mul_le_mul_of_nonneg_right (hC0'.trans ?_) (sub_pos.mpr hab).le
      have : 0 ≤ C₁ * (max 1 (Real.log (1 / b)) + 1) :=
        mul_nonneg hC1_nn (by linarith [le_max_left (1 : ℝ) (Real.log (1 / b))])
      linarith [le_max_left C₀' (2 * C₂)]
    · rw [fDivPerspective_of_ne_zero f b hq_pos.ne', fDivPerspective_of_ne_zero f a hq_pos.ne']
      set M₀ : ℝ := max C₀' (2 * C₂)
      have hf_cont_Ici : ContinuousOn f (Set.Ici 0) := fun x hx ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
        · change Tendsto f (𝓝[Set.Ici 0] 0) (𝓝 (f 0))
          rw [show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by
            rw [← Set.insert_Ioi, nhdsWithin_insert], tendsto_sup]
          exact ⟨tendsto_pure_nhds _ _, hcont0⟩
        · exact (hdiff x hx_pos).1.continuousAt.continuousWithinAt
      have hψ_cont : ContinuousOn (fun u : ℝ ↦ q * f (u / q)) (Set.Ici 0) :=
        continuousOn_const.mul (hf_cont_Ici.comp (continuousOn_id.div_const q)
          fun u hu ↦ div_nonneg hu hq_pos.le)
      have hψ_deriv : ∀ u > 0, HasDerivAt (fun s ↦ q * f (s / q)) (deriv f (u / q)) u :=
        fun u hu ↦ by
          have hd := ((hdiff (u / q) (div_pos hu hq_pos)).1.hasDerivAt.comp u
            ((hasDerivAt_id u).div_const q)).const_mul q
          rwa [show q * (deriv f (u / q) * (1 / q)) = deriv f (u / q) by
            field_simp [hq_pos.ne']] at hd
      have hbd_deriv : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
          |deriv f (u / q)| ≤ C₁ * max 1 (Real.log (1 / u)) + M₀ := by
        intro u ⟨hu0, _⟩
        by_cases huq : u / q < 1
        · have h1 := hC1 (u / q) ⟨div_pos hu0 hq_pos, huq⟩; rw [one_div_div] at h1
          have hmax_le := max_le_max_left 1
            (Real.log_le_log (div_pos hq_pos hu0) (div_le_div_of_nonneg_right hq.2 hu0.le))
          linarith [mul_le_mul_of_nonneg_left hmax_le hC1_nn,
            hC0'_nn.trans (le_max_left C₀' (2 * C₂))]
        · push Not at huq
          linarith [hderiv_ge1 (u / q) huq,
            le_mul_of_one_le_right hC1_nn (le_max_left 1 (Real.log (1 / u))),
            le_max_left C₀' (2 * C₂)]
      have hstep : ∀ sgn : ℝ, |sgn| = 1 →
          sgn * (q * f (b / q) - q * f (a / q)) ≤
            C₁ * (logMaxAntideriv b - logMaxAntideriv a) + M₀ * (b - a) := by
        intro sgn hsgn
        let G : ℝ → ℝ := fun u ↦ sgn * (q * f (u / q)) - (C₁ * logMaxAntideriv u + M₀ * u)
        let G₁ : ℝ → ℝ := fun u ↦ sgn * (q * f (u / q)) - (C₁ * (u - u * Real.log u) + M₀ * u)
        let G₂ : ℝ → ℝ := fun u ↦ sgn * (q * f (u / q)) - (C₁ * (u + Real.exp (-1)) + M₀ * u)
        have hG₁_eq : EqOn G₁ G (Set.Icc 0 (Real.exp (-1))) := fun u hu ↦ by
          simp [G, G₁, logMaxAntideriv, hu.2]
        have hG₂_eq : EqOn G₂ G (Set.Icc (Real.exp (-1)) 1) := fun u hu ↦ by
          rcases eq_or_lt_of_le hu.1 with rfl | hgt
          · simp [G, G₂, logMaxAntideriv, Real.log_exp]
          · simp [G, G₂, logMaxAntideriv, not_le.mpr hgt]
        have hanti1 : AntitoneOn G (Set.Icc 0 (Real.exp (-1))) := by
          have hG₁_cont : ContinuousOn G₁ (Set.Icc 0 (Real.exp (-1))) :=
            (continuousOn_const.mul (hψ_cont.mono Icc_subset_Ici_self)).sub
              ((continuousOn_const.mul (continuous_id.sub Real.continuous_mul_log).continuousOn).add
                (continuousOn_const.mul continuousOn_id))
          have hG₁_deriv : ∀ u > 0, HasDerivAt G₁
              (sgn * deriv f (u / q) - (C₁ * (-Real.log u) + M₀ * 1)) u := fun u hu0 ↦ by
            have hdH := HasDerivAt.sub (hasDerivAt_id u) (Real.hasDerivAt_mul_log hu0.ne')
            rw [show (1 : ℝ) - (Real.log u + 1) = -Real.log u by ring] at hdH
            exact ((hψ_deriv u hu0).const_mul sgn).sub
              ((hdH.const_mul C₁).add ((hasDerivAt_id u).const_mul M₀))
          refine (antitoneOn_of_deriv_nonpos (convex_Icc _ _) hG₁_cont ?_ ?_).congr hG₁_eq
          · rw [interior_Icc]
            exact fun u ⟨hu0, _⟩ ↦ (hG₁_deriv u hu0).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]; intro u ⟨hu0, hu_exp⟩
            rw [(hG₁_deriv u hu0).deriv]
            have hu1 : u ≤ 1 := hu_exp.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
            have hmax_eq : max 1 (Real.log (1 / u)) = -Real.log u := by
              rw [one_div, Real.log_inv, max_eq_right]
              have h := Real.log_lt_log hu0 hu_exp; rw [Real.log_exp] at h; linarith
            have hbd := hbd_deriv u ⟨hu0, hu1⟩; rw [hmax_eq] at hbd
            have hsgn_bd : sgn * deriv f (u / q) ≤ |deriv f (u / q)| :=
              (le_abs_self _).trans_eq (by rw [abs_mul, hsgn, one_mul])
            linarith
        have hanti2 : AntitoneOn G (Set.Icc (Real.exp (-1)) 1) := by
          have hG₂_cont : ContinuousOn G₂ (Set.Icc (Real.exp (-1)) 1) :=
            (continuousOn_const.mul (hψ_cont.mono fun u (hu : u ∈ Set.Icc (Real.exp (-1)) 1) ↦
              (Real.exp_pos (-1)).le.trans hu.1)).sub
              ((continuousOn_const.mul (continuousOn_id.add continuousOn_const)).add
                (continuousOn_const.mul continuousOn_id))
          have hG₂_deriv : ∀ u > 0, HasDerivAt G₂
              (sgn * deriv f (u / q) - (C₁ * 1 + M₀ * 1)) u := fun u hu0 ↦
            ((hψ_deriv u hu0).const_mul sgn).sub
              ((((hasDerivAt_id u).add_const _).const_mul C₁).add ((hasDerivAt_id u).const_mul M₀))
          refine (antitoneOn_of_deriv_nonpos (convex_Icc _ _) hG₂_cont ?_ ?_).congr hG₂_eq
          · rw [interior_Icc]; exact fun u ⟨hu_exp, _⟩ ↦
              (hG₂_deriv u ((Real.exp_pos (-1)).trans
                hu_exp)).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]; intro u ⟨hu_exp, hu1⟩
            have hu0 : 0 < u := (Real.exp_pos (-1)).trans hu_exp
            rw [(hG₂_deriv u hu0).deriv]
            have hmax_eq : max 1 (Real.log (1 / u)) = 1 := by
              rw [one_div, Real.log_inv, max_eq_left]
              have h := Real.log_lt_log (Real.exp_pos (-1)) hu_exp; rw [Real.log_exp] at h; linarith
            have hbd := hbd_deriv u ⟨hu0, hu1.le⟩; rw [hmax_eq] at hbd
            have hsgn_bd : sgn * deriv f (u / q) ≤ |deriv f (u / q)| :=
              (le_abs_self _).trans_eq (by rw [abs_mul, hsgn, one_mul])
            linarith
        have hGb_le_Ga : G b ≤ G a := by
          have hexp_pos : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
          have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          by_cases hb_exp : b ≤ Real.exp (-1)
          · exact hanti1 ⟨ha.1, hab.le.trans hb_exp⟩ ⟨hb_pos.le, hb_exp⟩ hab.le
          · push Not at hb_exp
            by_cases ha_exp : a ≤ Real.exp (-1)
            · exact (hanti2 ⟨le_rfl, hexp_le1⟩ ⟨hb_exp.le, hb.2⟩ hb_exp.le).trans
                (hanti1 ⟨ha.1, ha_exp⟩ ⟨hexp_pos, le_rfl⟩ ha_exp)
            · push Not at ha_exp
              exact hanti2 ⟨ha_exp.le, ha.2⟩ ⟨hb_exp.le, hb.2⟩ hab.le
        dsimp [G] at hGb_le_Ga; linarith
      have hH_le := mul_le_mul_of_nonneg_left (logMaxAntideriv_sub_le ha.1 hab) hC1_nn
      exact abs_le.mpr ⟨by linarith [hstep (-1) (by norm_num)],
        by linarith [hstep 1 (by norm_num)]⟩
  rcases lt_trichotomy p p' with hlt | rfl | hgt
  · rw [max_eq_right hlt.le, abs_sub_comm p p', abs_of_pos (sub_pos.mpr hlt)]
    exact hwlog p p' hp hp' hlt
  · simp
  · rw [max_eq_left hgt.le, abs_sub_comm (fDivPerspective f p' q), abs_of_pos (sub_pos.mpr hgt)]
    exact hwlog p' p hp' hp hgt

/-- **Repaired Lemma D.3 (`lemma:Lip`, right argument)**: symmetric approximate Lipschitz bound
in `q, q' ∈ [0, 1]` with `max q q' > 0`. -/
theorem psi_approx_lipschitz_right {f : ℝ → ℝ} {C₀ C₀' C₁ C₁' C₂ C₂' p q q' : ℝ}
    (hf : IsRegularFDivGenerator f C₀ C₀' C₁ C₁' C₂ C₂')
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hq' : q' ∈ Set.Icc 0 1)
    (hmax : 0 < max q q') :
    |fDivPerspective f p q' - fDivPerspective f p q| ≤
      (C₁' * (max 1 (Real.log (1 / max q q')) + 1) + max C₀ (2 * C₂')) * |q - q'| := by
  rw [← fDivPerspective_fConjugate hf.2.2.1 hp.1 hq'.1,
    ← fDivPerspective_fConjugate hf.2.2.1 hp.1 hq.1]
  exact psi_approx_lipschitz_left hf.conjugate hq hq' hp hmax

/-- Specialization of repaired Lemma D.3 (`lemma:Lip`) to `gjsPerspective w` for `0 < w < 1`
and arbitrary `(p, q), (p', q') ∈ [0, 1]²` with `max p p' > 0` and `max q q' > 0`. -/
theorem gjsPerspective_approx_lipschitz {w p p' q q' : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hp : p ∈ Set.Icc 0 1) (hp' : p' ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (hq' : q' ∈ Set.Icc 0 1)
    (hmax_p : 0 < max p p') (hmax_q : 0 < max q q') :
    |gjsPerspective w p' q' - gjsPerspective w p q| ≤
      (w * (max 1 (Real.log (1 / max p p')) + 1) + max (w * Real.log (1 / w)) w) * |p - p'| +
      ((1 - w) * (max 1 (Real.log (1 / max q q')) + 1) +
        max ((1 - w) * Real.log (1 / (1 - w))) (1 - w)) * |q - q'| := by
  have hreg := fJS_isRegularFDivGenerator hw0 hw1
  have hL := psi_approx_lipschitz_left hreg hp hp' hq' hmax_p
  have hR := psi_approx_lipschitz_right hreg hp hq hq' hmax_q
  rw [fDivPerspective_fJS_eq_gjsPerspective hw0 hw1 hp'.1 hq'.1,
    fDivPerspective_fJS_eq_gjsPerspective hw0 hw1 hp.1 hq'.1,
    show 2 * (w / 2) = w by ring] at hL
  rw [fDivPerspective_fJS_eq_gjsPerspective hw0 hw1 hp.1 hq'.1,
    fDivPerspective_fJS_eq_gjsPerspective hw0 hw1 hp.1 hq.1,
    show 2 * ((1 - w) / 2) = 1 - w by ring] at hR
  calc |gjsPerspective w p' q' - gjsPerspective w p q|
      = |(gjsPerspective w p' q' - gjsPerspective w p q') +
          (gjsPerspective w p q' - gjsPerspective w p q)| := by ring_nf
    _ ≤ |gjsPerspective w p' q' - gjsPerspective w p q'| +
          |gjsPerspective w p q' - gjsPerspective w p q| := abs_add_le _ _
    _ ≤ _ := add_le_add hL hR

end ApproxLipschitz

section FDivergenceQuantization

private lemma intervalBin_bounds {k : ℕ} (hk : 0 < k) {M y : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M)
    (j : Fin k)
    (hmem : y ∈ intervalBin hk (fun r : Fin (k - 1) ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M) j) :
    ((j.1 : ℝ) / (k : ℝ)) * M ≤ y ∧ y ≤ (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M := by
  classical
  set b : Fin (k - 1) → ℝ := fun r ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M
  rw [mem_intervalBin_iff, intervalQuantizer_def] at hmem
  have hlb : (∀ r : Fin (k - 1), r.1 < j.1 → b r ≤ y) → ((j.1 : ℝ) / (k : ℝ)) * M ≤ y := fun h ↦
    (Nat.eq_zero_or_pos j.1).elim (fun hj0 ↦ by simpa [hj0] using hy0) fun hj_pos ↦ by
      have h1 := h ⟨j.1 - 1, by omega⟩ (Nat.sub_lt hj_pos one_pos)
      dsimp only [b] at h1; rwa [Nat.sub_add_cancel (by omega : 1 ≤ j.1)] at h1
  split_ifs at hmem with hs
  · let S := Finset.univ.filter fun r : Fin (k - 1) ↦ y < b r
    have hSne : S.Nonempty := ⟨hs.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.choose_spec⟩⟩
    have hval : (S.min' hSne).1 = j.1 := congrArg Fin.val hmem
    refine ⟨hlb fun r _ ↦ not_lt.mp fun hlt ↦ by
      have := Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩); omega, ?_⟩
    simpa [b, hval] using (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2.le
  · refine ⟨hlb fun r _ ↦ not_lt.mp fun hlt ↦ hs ⟨r, hlt⟩, ?_⟩
    rw [(congrArg Fin.val hmem).symm, Nat.sub_add_cancel hk,
      div_self (Nat.cast_ne_zero.mpr hk.ne'), one_mul]; exact hyM

private noncomputable def shiftedGen (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then f t - fDivSubgrad f * (t - 1) else f 0 + fDivSubgrad f
private noncomputable def perspG (f : ℝ → ℝ) (fStar0 u v : ℝ) : ℝ :=
  if 0 < v then v * shiftedGen f (u / v) else u * (fStar0 - fDivSubgrad f)
private lemma shiftedGen_pos {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    shiftedGen f t = f t - fDivSubgrad f * (t - 1) := ite_eq_left ht
private lemma shiftedGen_zero (f : ℝ → ℝ) : shiftedGen f 0 = f 0 + fDivSubgrad f :=
  ite_eq_right (lt_irrefl 0)

private lemma fDivQuant_core {f : ℝ → ℝ} {fStar0 : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj0 : Tendsto (fun t ↦ t * f (1 / t)) (𝓝[>] 0) (𝓝 fStar0)) :
    (∀ t ≥ 0, 0 ≤ shiftedGen f t) ∧ Measurable (shiftedGen f) ∧
    AntitoneOn (shiftedGen f) (Set.Icc 0 1) ∧ MonotoneOn (fun t ↦ shiftedGen f t / t) (Set.Ici 1) ∧
    (∀ t ≥ 1, shiftedGen f t / t ≤ fStar0 - fDivSubgrad f) ∧
    (∀ u ≥ 0, ∀ v ≥ 0, csiszarPerspective f u v = ENNReal.ofReal (perspG f fStar0 u v)) ∧
    (∀ u ≥ 0, ∀ v ≥ 0, 0 ≤ perspG f fStar0 u v) ∧
    (∀ u ≥ 0, ∀ v ≥ 0,
      perspG f fStar0 u v ≤ (f 0 + fDivSubgrad f) * v + (fStar0 - fDivSubgrad f) * u) ∧
    (∀ u ≥ 0, ∀ v ≥ 0, fDivPerspective f u v = perspG f fStar0 u v + fDivSubgrad f * (u - v)) := by
  set a := fDivSubgrad f; set g := shiftedGen f; set M_minus := f 0 + a; set M_plus := fStar0 - a
  have hg0 : g 0 = M_minus := shiftedGen_zero f
  have hg1 : g 1 = 0 := by dsimp only [g]; rw [shiftedGen_pos zero_lt_one, hf1]; ring
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := ⟨convex_Ioi 0, fun x hx y hy c d hc hd hcd ↦ by
    have hxy : 0 < c * x + d * y := (eq_or_lt_of_le hc).elim
      (fun h0 ↦ by subst h0; simpa [show d = 1 by linarith] using hy)
      fun hc' ↦ add_pos_of_pos_of_nonneg (mul_pos hc' hx) (mul_nonneg hd hy.le)
    have h := hf.2 hx hy hc hd hcd
    simp only [smul_eq_mul, g, shiftedGen_pos hxy, shiftedGen_pos hx, shiftedGen_pos hy] at h ⊢
    linarith [show a * (c + d) = a by rw [hcd, mul_one]]⟩
  have hg_cont0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
    have hsub := hcont0.sub (((by fun_prop : Continuous fun t : ℝ ↦
      a * (t - 1)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_sub, mul_neg_one, sub_neg_eq_add, ← shiftedGen_zero f] at hsub
    exact hsub.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ (shiftedGen_pos ht).symm)
  have hg_nn_pos : ∀ t > 0, 0 ≤ g t := fun t ht ↦ by
    dsimp only [g]; rw [shiftedGen_pos ht]; exact sub_nonneg.mpr (fDivSubgrad_spec hf hf1 ht)
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦ (eq_or_lt_of_le ht).elim (fun h0 ↦
    h0 ▸ ge_of_tendsto hg_cont0 (eventually_nhdsWithin_of_forall fun _ hs ↦ hg_nn_pos _ hs))
    (hg_nn_pos t)
  have hg_meas : Measurable g := (show (Set.Ioi (0 : ℝ)).piecewise g (fun _ ↦ f 0 + a) = g from
    funext fun t ↦ by by_cases ht : 0 < t <;> simp [Set.piecewise, g, shiftedGen, ht, a]) ▸
    (by simpa using hg_cvx.continuousOn_interior : ContinuousOn g (Set.Ioi 0)).measurable_piecewise
      continuousOn_const measurableSet_Ioi
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    have hanti_pos : AntitoneOn g (Set.Ioc 0 1) := fun s hs t ht hst ↦ by
      rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
      rcases eq_or_lt_of_le ht.2 with rfl | ht1; · rw [hg1]; exact hg_nn_pos s hs.1
      have hsec := hg_cvx.secant_mono hs.1 ht.1 zero_lt_one hlt.ne' (hlt.trans ht1).ne' ht1.le
      rw [hg1, zero_sub] at hsec
      have hm := mul_nonpos_of_nonpos_of_nonneg (hsec.trans (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hg_nn_pos s hs.1)) (sub_pos.mpr (hlt.trans ht1)).le)) (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm; linarith
    intro s hs t ht hst; rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact (eq_or_lt_of_le ht.1).elim (fun h0 ↦ h0 ▸ le_rfl) fun ht_pos ↦
        ge_of_tendsto hg_cont0 (eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun r hr ↦
          hanti_pos ⟨hr.1, hr.2.le.trans ht.2⟩ ⟨ht_pos, ht.2⟩ hr.2.le)
    · exact hanti_pos ⟨hs_pos, hs.2⟩ ⟨hs_pos.trans_le hst, ht.2⟩ hst
  have hsec_mono : ∀ {t y : ℝ}, 1 < t → t ≤ y → g t / (t - 1) ≤ g y / (y - 1) := fun ht1 hty ↦ by
    simpa [hg1] using hg_cvx.secant_mono zero_lt_one (zero_lt_one.trans ht1)
      (zero_lt_one.trans (ht1.trans_le hty)) ht1.ne' (ht1.trans_le hty).ne' hty
  have hh_mono : MonotoneOn (fun t ↦ g t / t) (Set.Ici 1) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    dsimp only; rcases eq_or_lt_of_le ht₁ with rfl | ht₁_gt
    · simpa [hg1] using div_nonneg (hg_nn t₂ (zero_le_one.trans ht₂)) (zero_le_one.trans ht₂)
    · have h1p := zero_lt_one.trans ht₁_gt; have h2p := h1p.trans_le h12
      have hsub1 := sub_pos.mpr ht₁_gt; have hsub2 := sub_pos.mpr (ht₁_gt.trans_le h12)
      rw [show g t₁ / t₁ = ((t₁ - 1) / t₁) * (g t₁ / (t₁ - 1)) by field_simp [h1p.ne', hsub1.ne'],
        show g t₂ / t₂ = ((t₂ - 1) / t₂) * (g t₂ / (t₂ - 1)) by field_simp [h2p.ne', hsub2.ne']]
      exact mul_le_mul (by rw [div_le_div_iff₀ h1p h2p]; nlinarith) (hsec_mono ht₁_gt h12)
        (div_nonneg (hg_nn_pos t₁ h1p) hsub1.le) (div_nonneg hsub2.le h2p.le)
  have htend_div : Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 M_plus) :=
    ((hconj0.comp tendsto_inv_atTop_nhdsGT_zero).sub (by simpa using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).const_mul a)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [Function.comp_apply, g, a]
        rw [shiftedGen_pos ht, one_div, inv_inv, inv_eq_one_div]; field_simp [ht.ne'])
  have hh_ub : ∀ t ≥ 1, g t / t ≤ M_plus := fun t ht ↦
    ge_of_tendsto htend_div ((eventually_ge_atTop t).mono fun y hy ↦ hh_mono ht (ht.trans hy) hy)
  have hM_plus_nn : 0 ≤ M_plus := by simpa [hg1] using hh_ub 1 le_rfl
  have hrec : fDivRecession f = ENNReal.ofReal M_plus := by
    refine le_antisymm ?_ ?_
    · rw [fDivRecession_def]; refine iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_
      have htend_q : Tendsto (fun y : ℝ ↦ g y / (y - 1)) atTop (𝓝 M_plus) := by
        simpa using (htend_div.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_inv_atTop_zero).inv₀ (by norm_num))).congr' ((eventually_gt_atTop (1 : ℝ)).mono
            fun y hy ↦ by
              rw [inv_eq_one_div]
              field_simp [(zero_lt_one.trans hy).ne', (sub_pos.mpr hy).ne'])
      rw [← show g t.1 = f t.1 - a * (t.1 - 1) from shiftedGen_pos (zero_lt_one.trans t.2)]
      exact ge_of_tendsto htend_q ((eventually_ge_atTop t.1).mono fun y hy ↦ hsec_mono t.2 hy)
    · refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto M_plus).comp htend_div) ?_
      refine (eventually_gt_atTop (1 : ℝ)).mono fun y hy ↦ ?_
      refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
        (hg_nn y (zero_lt_one.trans hy).le) (sub_pos.mpr hy) (by linarith))).trans ?_
      rw [fDivRecession_def]
      exact le_iSup_of_le (⟨y, hy⟩ : Set.Ioi (1 : ℝ)) (le_of_eq (by
        dsimp only [g]; rw [shiftedGen_pos (zero_lt_one.trans hy)]))
  have hfDivInt : ∀ t ≥ 0, fDivIntegrand f t = ENNReal.ofReal (g t) := fun t ht ↦ by
    rw [fDivIntegrand_def]; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [fDivShifted_of_nonpos f a le_rfl]
      exact le_antisymm (iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (by
        rw [← shiftedGen_pos s.2.1]; exact hg_anti ⟨le_rfl, zero_le_one⟩ ⟨s.2.1.le, s.2.2.le⟩
          s.2.1.le)) (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (g 0)).comp hg_cont0)
        (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ le_iSup_of_le ⟨s, hs⟩ (by
          dsimp only [Function.comp_apply, g]; rw [shiftedGen_pos hs.1])))
    · dsimp only [g]; rw [fDivShifted_of_pos f a ht_pos, shiftedGen_pos ht_pos]
  have hcs_eq : ∀ u ≥ 0, ∀ v ≥ 0, csiszarPerspective f u v = ENNReal.ofReal (perspG f fStar0 u v) :=
    fun u hu v hv ↦ (eq_or_lt_of_le hv).elim (fun h0 ↦ by
      rw [← h0, csiszarPerspective_of_nonpos f u le_rfl, hrec, ← ENNReal.ofReal_mul hu, perspG,
        ite_eq_right (lt_irrefl 0)]) fun hv_pos ↦ by
      rw [csiszarPerspective_of_pos f u hv_pos, hfDivInt _ (div_nonneg hu hv_pos.le),
        ← ENNReal.ofReal_mul hv_pos.le, perspG, ite_eq_left hv_pos]
  have hp_nn : ∀ u ≥ 0, ∀ v ≥ 0, 0 ≤ perspG f fStar0 u v := fun u hu v _ ↦ by
    dsimp only [perspG]; split_ifs with hv_pos
    exacts [mul_nonneg hv_pos.le (hg_nn _ (div_nonneg hu hv_pos.le)), mul_nonneg hu hM_plus_nn]
  have hp_le : ∀ u ≥ 0, ∀ v ≥ 0, perspG f fStar0 u v ≤ M_minus * v + M_plus * u :=
    fun u hu v hv ↦ by
    dsimp only [perspG]; split_ifs with hv_pos
    · refine le_trans (mul_le_mul_of_nonneg_left (show g (u / v) ≤ M_minus + M_plus * (u / v) from
        ?_) hv_pos.le) (by rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hv_pos.ne', mul_comm])
      by_cases h1 : u / v ≤ 1
      · linarith [hg0 ▸ hg_anti ⟨le_rfl, zero_le_one⟩ ⟨div_nonneg hu hv_pos.le, h1⟩
          (div_nonneg hu hv_pos.le), mul_nonneg hM_plus_nn (div_nonneg hu hv_pos.le)]
      · linarith [hg0 ▸ hg_nn 0 le_rfl,
          (div_le_iff₀ (zero_lt_one.trans (not_le.mp h1))).mp (hh_ub (u / v) (not_le.mp h1).le)]
    · rw [le_antisymm (not_lt.mp hv_pos) hv, mul_zero, zero_add, mul_comm]
  have hpersp_diff : ∀ u ≥ 0, ∀ v ≥ 0,
      fDivPerspective f u v = perspG f fStar0 u v + a * (u - v) := fun u hu v hv ↦
    (eq_or_lt_of_le hv).elim (fun h0 ↦ by
      rw [← h0, fDivPerspective_zero_right, fConjugate_zero, hconj0.limUnder_eq, perspG,
        ite_eq_right (lt_irrefl 0)]; ring) fun hv_pos ↦ by
      rw [fDivPerspective_of_ne_zero f u hv_pos.ne', perspG, ite_eq_left hv_pos]
      rcases eq_or_lt_of_le hu with rfl | hu_pos; · rw [zero_div, shiftedGen_zero]; ring
      · rw [shiftedGen_pos (div_pos hu_pos hv_pos)]; field_simp [hv_pos.ne']; ring
  exact ⟨hg_nn, hg_meas, hg_anti, hh_mono, hh_ub, hcs_eq, hp_nn, hp_le, hpersp_diff⟩

private lemma csiszarFDiv_eq_ofReal_integral_perspG {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : ℝ → ℝ} {fStar0 : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj0 : Tendsto (fun t ↦ t * f (1 / t)) (𝓝[>] 0) (𝓝 fStar0)) :
    let ξ := P + Q; let p := fun x ↦ (P.rnDeriv ξ x).toReal; let q := fun x ↦ (Q.rnDeriv ξ x).toReal
    Integrable (fun x ↦ perspG f fStar0 (p x) (q x)) ξ ∧
      csiszarFDiv f P Q = ENNReal.ofReal (∫ x, perspG f fStar0 (p x) (q x) ∂ξ) ∧
      (csiszarFDiv f P Q).toReal = ∫ x, perspG f fStar0 (p x) (q x) ∂ξ := by
  intro ξ p q
  obtain ⟨_, hg_meas, _, _, _, hcs_eq, hp_nn, hp_le, _⟩ := fDivQuant_core hf hf1 hcont0 hconj0
  have hp_m := (P.measurable_rnDeriv ξ).ennreal_toReal
  have hq_m := (Q.measurable_rnDeriv ξ).ennreal_toReal
  have hnn (x) := hp_nn (p x) ENNReal.toReal_nonneg (q x) ENNReal.toReal_nonneg
  have hint : Integrable (fun x ↦ perspG f fStar0 (p x) (q x)) ξ :=
    (((Measure.integrable_toReal_rnDeriv (μ := Q) (ν := ξ)).const_mul _).add
      ((Measure.integrable_toReal_rnDeriv (μ := P) (ν := ξ)).const_mul _)).mono'
      (Measurable.ite (measurableSet_Ioi.preimage hq_m) (hq_m.mul (hg_meas.comp (hp_m.div hq_m)))
        (hp_m.mul measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hnn x)).trans_le
        (hp_le _ ENNReal.toReal_nonneg _ ENNReal.toReal_nonneg))
  have hcs : csiszarFDiv f P Q = ENNReal.ofReal (∫ x, perspG f fStar0 (p x) (q x) ∂ξ) := by
    rw [csiszarFDiv_eq_lintegral_add hf P Q, lintegral_congr fun x ↦ hcs_eq _
      ENNReal.toReal_nonneg _ ENNReal.toReal_nonneg,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  exact ⟨hint, hcs, by rw [hcs, ENNReal.toReal_ofReal (integral_nonneg hnn)]⟩

/-- **Discrete PMF bridge for Csiszár's $f$-divergence**: for `p, q` on `V` and convex `f` on
`(0, ∞)` (`f 1 = 0`, right-continuous at `0`, conjugate limit `fStar0`), `(csiszarFDiv f
hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal =
  ∑ i, fDivPerspective f (p i) (q i)` without `p ≪ q`. -/
theorem toReal_csiszarFDiv_pmf_eq_sum_fDivPerspective {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {f : ℝ → ℝ} {fStar0 : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj0 : Tendsto (fun t ↦ t * f (1 / t)) (𝓝[>] 0) (𝓝 fStar0))
    {p q : V → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (csiszarFDiv f hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal =
      ∑ i : V, fDivPerspective f (p i) (q i) := by
  set μ := hp.toPMF.toMeasure; set ν := hq.toPMF.toMeasure; set ξ := μ + ν
  obtain ⟨_, _, heq⟩ := csiszarFDiv_eq_ofReal_integral_perspG μ ν hf hf1 hcont0 hconj0
  obtain ⟨_, _, _, _, _, _, _, _, hpersp_diff⟩ := fDivQuant_core hf hf1 hcont0 hconj0
  rw [heq, integral_fintype Integrable.of_finite]
  have hsing {u : V → ℝ} (hu : IsProbDist u) (i : V) :
      hu.toPMF.toMeasure {i} = ENNReal.ofReal (u i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), IsProbDist.toPMF_apply]
  rw [show ∑ i : V, ξ.real {i} • perspG f fStar0 ((μ.rnDeriv ξ i).toReal) ((ν.rnDeriv ξ i).toReal)
      = ∑ i : V, perspG f fStar0 (p i) (q i) from Finset.sum_congr rfl fun i _ ↦ by
    have hξ_sing : ξ {i} = ENNReal.ofReal (p i + q i) := by
      rw [add_apply, hsing hp i, hsing hq i, ← ENNReal.ofReal_add (hp.nonneg i) (hq.nonneg i)]
    rw [smul_eq_mul, Measure.real, hξ_sing,
      ENNReal.toReal_ofReal (add_nonneg (hp.nonneg i) (hq.nonneg i))]
    by_cases hpq0 : p i + q i = 0
    · simp [show p i = 0 by linarith [hp.nonneg i, hq.nonneg i],
        show q i = 0 by linarith [hp.nonneg i, hq.nonneg i], perspG]
    · have hpq_pos : 0 < p i + q i :=
        lt_of_le_of_ne (add_nonneg (hp.nonneg i) (hq.nonneg i)) (Ne.symm hpq0)
      have hξ0 : ξ {i} ≠ 0 := hξ_sing ▸ (ENNReal.ofReal_pos.mpr hpq_pos).ne'
      rw [Measure.rnDeriv_eq_measure_singleton_div hξ0 (hξ_sing ▸ ENNReal.ofReal_ne_top),
        Measure.rnDeriv_eq_measure_singleton_div hξ0 (hξ_sing ▸ ENNReal.ofReal_ne_top),
        hsing hp i, hsing hq i, hξ_sing, ← ENNReal.ofReal_div_of_pos hpq_pos,
        ← ENNReal.ofReal_div_of_pos hpq_pos,
        ENNReal.toReal_ofReal (div_nonneg (hp.nonneg i) hpq_pos.le),
        ENNReal.toReal_ofReal (div_nonneg (hq.nonneg i) hpq_pos.le)]
      by_cases hqi : q i = 0
      · simp only [hqi, zero_div, perspG, lt_irrefl, ↓reduceIte]
        field_simp [hpq0, show p i ≠ 0 from fun h ↦ hpq0 (by linarith)]
      · have hqi_pos : 0 < q i := lt_of_le_of_ne (hq.nonneg i) (Ne.symm hqi)
        simp only [perspG, div_pos hqi_pos hpq_pos, hqi_pos, ↓reduceIte]
        rw [show (p i / (p i + q i)) / (q i / (p i + q i)) = p i / q i by field_simp [hpq0, hqi]]
        field_simp [hpq0]]
  simp_rw [hpersp_diff _ (hp.nonneg _) _ (hq.nonneg _), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self, mul_zero, add_zero]

private lemma isProbDist_partition {α : Type*} [MeasurableSpace α] {m : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Fin m → Set α}
    (hS_meas : ∀ i, MeasurableSet (S i)) (hS_disj : Pairwise (Disjoint on S))
    (hS_univ : (⋃ i, S i) = Set.univ) : IsProbDist (fun i : Fin m ↦ μ.real (S i)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hS_disj hij) (fun i _ ↦ hS_meas i)]
    simp [hS_univ]⟩

/-- **Proposition D.5 (`prop:quantization-error`)**: for probability measures `P, Q` on `α`
(without `P ≪ Q`), convex `f` on `(0, ∞)` (`f 1 = 0`, right-continuous `f 0`, conjugate limit
`fStar0`), and `k ≥ 1`, some `m ≤ 2 * k` partition approximates `(csiszarFDiv f P Q).toReal`
within `(f 0 + fStar0) / k`. -/
theorem exists_partition_fDiv_quantization_le {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} {fStar0 : ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj0 : Tendsto (fun t ↦ t * f (1 / t)) (𝓝[>] 0) (𝓝 fStar0))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (m : ℕ) (_ : m ≤ 2 * k) (S : Fin m → Set α),
      (∀ i, MeasurableSet (S i)) ∧ Pairwise (Disjoint on S) ∧ (⋃ i, S i) = Set.univ ∧
      |(csiszarFDiv f P Q).toReal - ∑ i : Fin m, fDivPerspective f (P.real (S i)) (Q.real (S i))| ≤
        (f 0 + fStar0) / (k : ℝ) := by
  have hk0 : 0 < k := hk; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  set a := fDivSubgrad f; set g := shiftedGen f; set M_minus := f 0 + a; set M_plus := fStar0 - a
  obtain ⟨hg_nn, hg_meas, hg_anti, hh_mono, hh_ub, _, _, _, hpersp_diff⟩ :=
    fDivQuant_core hf hf1 hcont0 hconj0
  obtain ⟨hpersp_int, hcs_ofReal, hcs_eq⟩ :=
    csiszarFDiv_eq_ofReal_integral_perspG P Q hf hf1 hcont0 hconj0
  have hM_minus_nn : 0 ≤ M_minus := by simpa [M_minus, a, shiftedGen_zero] using hg_nn 0 le_rfl
  have hM_plus_nn : 0 ≤ M_plus := by
    simpa [M_plus, a, shiftedGen_pos one_pos, hf1] using hh_ub 1 le_rfl
  set ξ := P + Q
  let p : α → ℝ := fun x ↦ (P.rnDeriv ξ x).toReal; let q : α → ℝ := fun x ↦ (Q.rnDeriv ξ x).toReal
  have hp_meas : Measurable p := (P.measurable_rnDeriv ξ).ennreal_toReal
  have hq_meas : Measurable q := (Q.measurable_rnDeriv ξ).ennreal_toReal
  have hp_nn : ∀ x, 0 ≤ p x := fun _ ↦ ENNReal.toReal_nonneg
  have hq_nn : ∀ x, 0 ≤ q x := fun _ ↦ ENNReal.toReal_nonneg
  have hp_int : Integrable p ξ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q ξ := Measure.integrable_toReal_rnDeriv
  have hp_set : ∀ E, ∫ x in E, p x ∂ξ = P.real E := Measure.setIntegral_toReal_rnDeriv
    (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le))
  have hq_set : ∀ E, ∫ x in E, q x ∂ξ = Q.real E := Measure.setIntegral_toReal_rnDeriv
    (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le))
  let b_minus : Fin (k - 1) → ℝ := fun r ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M_minus
  let b_plus : Fin (k - 1) → ℝ := fun r ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M_plus
  let slopeFun : α → ℝ := fun x ↦ if 0 < q x then g (p x / q x) / (p x / q x) else M_plus
  let φ : α → Fin (2 * k) := fun x ↦
    if p x ≤ q x then Fin.castLE (by omega) (intervalQuantizer hk0 b_minus (g (p x / q x)))
    else (Fin.natAdd k (intervalQuantizer hk0 b_plus (slopeFun x))).cast (by omega)
  have hφ_meas : Measurable φ := Measurable.ite (measurableSet_le hp_meas hq_meas)
    ((measurable_of_finite (Fin.castLE (by omega : k ≤ 2 * k))).comp
      ((measurable_intervalQuantizer hk0 b_minus).comp (hg_meas.comp (hp_meas.div hq_meas))))
    ((measurable_of_finite fun x : Fin k ↦ (Fin.natAdd k x).cast (by omega)).comp
      ((measurable_intervalQuantizer hk0 b_plus).comp
        (Measurable.ite (measurableSet_Ioi.preimage hq_meas)
          ((hg_meas.comp (hp_meas.div hq_meas)).div (hp_meas.div hq_meas)) measurable_const)))
  let S : Fin (2 * k) → Set α := fun i ↦ φ ⁻¹' {i}
  have hS_meas (i) : MeasurableSet (S i) := hφ_meas (measurableSet_singleton i)
  have hS_disj : Pairwise (Disjoint on S) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hne (hx1.symm.trans hx2)
  have hS_univ : (⋃ i, S i) = Set.univ := by ext x; simp [S]
  refine ⟨2 * k, le_rfl, S, hS_meas, hS_disj, hS_univ, ?_⟩
  have hpS := isProbDist_partition P hS_meas hS_disj hS_univ
  have hqS := isProbDist_partition Q hS_meas hS_disj hS_univ
  have hmap_eq (μ : Measure α) [IsProbabilityMeasure μ]
      (hμ : IsProbDist fun i : Fin (2 * k) ↦ μ.real (S i)) : μ.map φ = hμ.toPMF.toMeasure :=
    Measure.ext_iff_singleton.mpr fun i ↦ by
      rw [Measure.map_apply hφ_meas (measurableSet_singleton i),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
        IsProbDist.toPMF_apply, ← ENNReal.ofReal_toReal (measure_ne_top μ (S i))]
      rfl
  have hquant_eq : ∑ i, fDivPerspective f (P.real (S i)) (Q.real (S i)) =
      ∑ i, perspG f fStar0 (P.real (S i)) (Q.real (S i)) := by
    simp_rw [hpersp_diff _ measureReal_nonneg _ measureReal_nonneg, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hpS.sum_eq_one, hqS.sum_eq_one]; ring
  have hint_Q0 (i : Fin (2 * k)) (hQi0 : Q.real (S i) = 0) : ∫ x in S i,
      perspG f fStar0 (p x) (q x) ∂ξ = perspG f fStar0 (P.real (S i)) (Q.real (S i)) := by
    rw [hQi0, perspG, ite_eq_right (lt_irrefl 0), ← hp_set (S i), ← integral_mul_const]
    exact integral_congr_ae (((integral_eq_zero_iff_of_nonneg hq_nn hq_int.integrableOn).mp
      ((hq_set (S i)).trans hQi0)).mono fun x hx ↦ by simp [perspG, hx])
  have hae_contra {i : Fin (2 * k)} {c : α → ℝ} (h : α → ℝ) (hh_int : Integrable h ξ)
      (hc_pos : 0 < ∫ x in S i, c x ∂ξ) (hh_nn : ∀ x ∈ S i, 0 ≤ h x)
      (hh_eq0 : ∫ x in S i, h x ∂ξ = 0) (hh_imp : ∀ x ∈ S i, c x ≠ 0 → 0 < h x) : False :=
    hc_pos.ne' (by rw [integral_congr_ae (((integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem (hS_meas i) hh_nn) hh_int.integrableOn).mp hh_eq0).mp
      ((ae_restrict_mem (hS_meas i)).mono fun x hxS hx0 ↦
        by_contra fun hne ↦ (hh_imp x hxS hne).ne' hx0))]; simp)
  have hgap (j : Fin k) (M c : ℝ) : c * ((((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M) -
      c * (((j.1 : ℝ) / (k : ℝ)) * M) = (M / (k : ℝ)) * c := by
    push_cast; field_simp [hk_pos.ne']; ring
  have hcell_ub (i : Fin (2 * k)) : (∫ x in S i, perspG f fStar0 (p x) (q x) ∂ξ) -
      perspG f fStar0 (P.real (S i)) (Q.real (S i)) ≤
      if i.1 < k then (M_minus / (k : ℝ)) * Q.real (S i)
      else (M_plus / (k : ℝ)) * P.real (S i) := by
    split_ifs with hi
    · let j : Fin k := ⟨i.1, hi⟩
      have hx_bds : ∀ x ∈ S i, p x ≤ q x ∧ ((j.1 : ℝ) / (k : ℝ)) * M_minus ≤ g (p x / q x) ∧
          g (p x / q x) ≤ (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M_minus := fun x (hφx : φ x = i) ↦ by
        have hpx : p x ≤ q x := by
          by_contra! hgt; dsimp only [φ] at hφx; rw [ite_eq_right hgt.not_ge] at hφx
          have := congrArg Fin.val hφx; rw [Fin.val_cast, Fin.val_natAdd] at this; omega
        have hmem : g (p x / q x) ∈ intervalBin hk0 b_minus j := by
          rw [mem_intervalBin_iff]; dsimp only [φ] at hφx; rw [ite_eq_left hpx] at hφx
          exact Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val hφx)
        exact ⟨hpx, intervalBin_bounds hk0 (hg_nn _ (div_nonneg (hp_nn x) (hq_nn x)))
          ((hg_anti ⟨le_rfl, zero_le_one⟩ ⟨div_nonneg (hp_nn x) (hq_nn x),
            div_le_one_of_le₀ hpx (hq_nn x)⟩ (div_nonneg (hp_nn x) (hq_nn x))).trans_eq
            (shiftedGen_zero f)) j hmem⟩
      have hPQ_le : P.real (S i) ≤ Q.real (S i) := hp_set (S i) ▸ hq_set (S i) ▸
        setIntegral_mono_on hp_int.integrableOn hq_int.integrableOn (hS_meas i) fun x hx ↦
          (hx_bds x hx).1
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q) (s := S i)) with hQi0 | hQi_pos
      · rw [hint_Q0 i hQi0.symm, sub_self]
        exact mul_nonneg (div_nonneg hM_minus_nn hk_pos.le) measureReal_nonneg
      · set ti := P.real (S i) / Q.real (S i)
        have hgti_ge : ((j.1 : ℝ) / (k : ℝ)) * M_minus ≤ g ti := by
          by_contra! hlt
          have hpos_q : ∀ x ∈ S i, 0 < q x → 0 < ti * q x - p x := fun x hx hqp ↦
            sub_pos.mpr ((div_lt_iff₀ hqp).mp (lt_of_not_ge fun hle ↦ not_le_of_gt
              (hlt.trans_le (hx_bds x hx).2.1) (hg_anti ⟨div_nonneg measureReal_nonneg hQi_pos.le,
                (div_le_one hQi_pos).mpr hPQ_le⟩ ⟨div_nonneg (hp_nn x) hqp.le,
                (div_le_one hqp).mpr (hx_bds x hx).1⟩ hle)))
          refine hae_contra (fun x ↦ ti * q x - p x) ((hq_int.const_mul ti).sub hp_int)
            (by rwa [hq_set]) (fun x hx ↦ (eq_or_lt_of_le (hq_nn x)).elim (fun h0 ↦ by
              simp [← h0, le_antisymm ((hx_bds x hx).1.trans_eq h0.symm) (hp_nn x)])
              fun hqp ↦ (hpos_q x hx hqp).le) ?_
            fun x hx hq_ne0 ↦ hpos_q x hx (lt_of_le_of_ne (hq_nn x) (Ne.symm hq_ne0))
          rw [integral_sub (hq_int.integrableOn.const_mul ti) hp_int.integrableOn,
            integral_const_mul, hq_set, hp_set]; dsimp [ti]; field_simp [hQi_pos.ne']; ring
        have hint_ub : ∫ x in S i, perspG f fStar0 (p x) (q x) ∂ξ ≤
            Q.real (S i) * ((((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M_minus) := by
          rw [← hq_set (S i), ← integral_mul_const]
          refine setIntegral_mono_on hpersp_int.integrableOn (hq_int.mul_const _).integrableOn
            (hS_meas i) fun x hx ↦ (eq_or_lt_of_le (hq_nn x)).elim (fun h0 ↦ by
              simp [perspG, ← h0, le_antisymm ((hx_bds x hx).1.trans_eq h0.symm) (hp_nn x)])
            fun hqp ↦ (mul_le_mul_of_nonneg_left (hx_bds x hx).2.2 hqp.le).trans_eq'
              (by rw [perspG, ite_eq_left hqp])
        rw [perspG, ite_eq_left hQi_pos]
        linarith [mul_le_mul_of_nonneg_left hgti_ge hQi_pos.le, hgap j M_minus (Q.real (S i))]
    · let j : Fin k := ⟨i.1 - k, by omega⟩
      have hx_bds : ∀ x ∈ S i, q x < p x ∧ ((j.1 : ℝ) / (k : ℝ)) * M_plus ≤ slopeFun x ∧
          slopeFun x ≤ (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M_plus := fun x (hφx : φ x = i) ↦ by
        have hqx : q x < p x := by
          by_contra! hle; dsimp only [φ] at hφx; rw [ite_eq_left hle] at hφx
          have := congrArg Fin.val hφx; rw [Fin.val_castLE] at this
          have := (intervalQuantizer hk0 b_minus (g (p x / q x))).isLt; omega
        have hmem : slopeFun x ∈ intervalBin hk0 b_plus j := by
          rw [mem_intervalBin_iff]; dsimp only [φ] at hφx; rw [ite_eq_right hqx.not_ge] at hφx
          have := congrArg Fin.val hφx; rw [Fin.val_cast, Fin.val_natAdd] at this
          exact Fin.ext (by dsimp [j]; omega)
        refine ⟨hqx, intervalBin_bounds hk0 ?_ ?_ j hmem⟩ <;> dsimp only [slopeFun] <;>
          split_ifs with hqp
        · exact div_nonneg (hg_nn _ (div_nonneg (hp_nn x) hqp.le)) (div_nonneg (hp_nn x) hqp.le)
        · exact hM_plus_nn
        · exact hh_ub (p x / q x) ((one_lt_div hqp).mpr hqx).le
        · exact le_rfl
      have hQP_le : Q.real (S i) ≤ P.real (S i) := hq_set (S i) ▸ hp_set (S i) ▸
        setIntegral_mono_on hq_int.integrableOn hp_int.integrableOn (hS_meas i) fun x hx ↦
          (hx_bds x hx).1.le
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q) (s := S i)) with hQi0 | hQi_pos
      · rw [hint_Q0 i hQi0.symm, sub_self]
        exact mul_nonneg (div_nonneg hM_plus_nn hk_pos.le) measureReal_nonneg
      · have hPi_pos : 0 < P.real (S i) := hQi_pos.trans_le hQP_le
        set ti := P.real (S i) / Q.real (S i)
        have hhti_ge : ((j.1 : ℝ) / (k : ℝ)) * M_plus ≤ g ti / ti := by
          by_contra! hlt
          have hdiff_pos : ∀ x ∈ S i, 0 < p x - ti * q x := fun x hx ↦
            (eq_or_lt_of_le (hq_nn x)).elim
            (fun h0 ↦ by rw [← h0, mul_zero, sub_zero]; linarith [(hx_bds x hx).1]) fun hqp ↦
              sub_pos.mpr ((lt_div_iff₀ hqp).mp (lt_of_not_ge fun hle ↦ not_le_of_gt (hlt.trans_le
                ((hx_bds x hx).2.1.trans_eq (ite_eq_left hqp))) (hh_mono ((one_lt_div hqp).mpr
                  (hx_bds x hx).1).le ((one_le_div hQi_pos).mpr hQP_le) hle)))
          refine hae_contra (fun x ↦ p x - ti * q x) (hp_int.sub (hq_int.const_mul ti))
            (by rwa [hp_set]) (fun x hx ↦ (hdiff_pos x hx).le) ?_ fun x hx _ ↦ hdiff_pos x hx
          rw [integral_sub hp_int.integrableOn (hq_int.integrableOn.const_mul ti),
            integral_const_mul, hp_set, hq_set]; dsimp [ti]; field_simp [hQi_pos.ne']; ring
        have hint_ub : ∫ x in S i, perspG f fStar0 (p x) (q x) ∂ξ ≤
            P.real (S i) * ((((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * M_plus) := by
          rw [← hp_set (S i), ← integral_mul_const]
          refine setIntegral_mono_on hpersp_int.integrableOn (hp_int.mul_const _).integrableOn
            (hS_meas i) fun x hx ↦ (mul_le_mul_of_nonneg_left (hx_bds x hx).2.2 (hp_nn x)).trans_eq'
            (by dsimp only [perspG, slopeFun, g, M_plus]; split_ifs with hqp
                · field_simp [ne_of_gt ((hq_nn x).trans_lt (hx_bds x hx).1), ne_of_gt hqp]
                · ring)
        have hm : P.real (S i) * (((j.1 : ℝ) / (k : ℝ)) * M_plus) ≤ Q.real (S i) * g ti :=
          (mul_le_mul_of_nonneg_left hhti_ge hPi_pos.le).trans_eq
            (by dsimp [ti]; field_simp [hQi_pos.ne', hPi_pos.ne'])
        rw [perspG, ite_eq_left hQi_pos]
        linarith [hm, hgap j M_plus (P.real (S i))]
  rw [abs_of_nonneg (sub_nonneg.mpr (by
    rw [← toReal_csiszarFDiv_pmf_eq_sum_fDivPerspective hf hf1 hcont0 hconj0 hpS hqS,
      ← hmap_eq P hpS, ← hmap_eq Q hqS]
    exact ENNReal.toReal_mono (hcs_ofReal ▸ ENNReal.ofReal_ne_top)
      (csiszarFDiv_map_le hf hf1 P Q hφ_meas))), hcs_eq, hquant_eq, ← setIntegral_univ, ← hS_univ,
    integral_iUnion_fintype hS_meas hS_disj (fun _ ↦ hpersp_int.integrableOn),
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ ↦ (hcell_ub i).trans (by
    split_ifs
    · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hM_plus_nn hk_pos.le)
        (measureReal_nonneg (μ := P) (s := S i)))
    · exact le_add_of_nonneg_left (mul_nonneg (div_nonneg hM_minus_nn hk_pos.le)
        (measureReal_nonneg (μ := Q) (s := S i))))).trans_eq (by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hqS.sum_eq_one, hpS.sum_eq_one]
    dsimp [M_minus, M_plus]; ring)

end FDivergenceQuantization

end Papers.arxiv_2510_07500

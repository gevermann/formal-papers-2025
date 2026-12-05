module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kwietniak, Jian Li, Habibeh
   Pourmand, "A note on logarithmic mean equicontinuity", arXiv:2502.04610,
   https://arxiv.org/abs/2502.04610, DOI: https://doi.org/10.1007/s10884-025-10457-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2502_04610.CesaroUniqueErgodicity
public import Papers.arxiv_2502_04610.HarmonicAverages

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Logarithmic Empirical Measures and Limit Sets

Formalization of Section 2 (logarithmic empirical measures, invariance chain, and closed convex
hull inclusion) of Dominik Kwietniak, Jian Li, and Habibeh Pourmand, *A note on logarithmic mean
equicontinuity* (`arXiv:2502.04610v2`), under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2502_04610`:

* `weylHarmonicBirkhoffAverage`, `logEmpiricalMeasure`, `logEmpiricalProbMeasure`,
  `weylLogEmpiricalProbMeasure`: harmonic and Weyl logarithmic averages and empirical measures,
  with integration and summation-by-parts APIs.
* `logEmpiricalLimitSet`, `weylLogEmpiricalLimitSet`, `IsLogGenericPoint`,
  `IsLogQuasiGenericPoint`: logarithmic and Weyl logarithmic empirical limit sets
  $V_T^{\log}(x)$, $\widetilde{V}_T^{\log}(x)$ and genericity.
* `mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure`, `logEmpiricalLimitSet_chain`,
  `logEmpiricalLimitSet_apply_eq`, `weylLogEmpiricalLimitSet_apply_eq`: invariance, closedness,
  nonemptiness, and shift invariance.
* `logEmpiricalLimitSet_subset_closedConvexHull_empiricalLimitSet`,
  `logEmpiricalLimitSet_eq_singleton_of_empiricalLimitSet_eq_singleton`: containment of
  $V_T^{\log}(x)$ in the closed convex hull of $V_T(x)$, and generic-point inheritance.

## Source correspondence

* `Log-mean-equi20250825.tex`, Section 2 (`lines 309–393`):
  * Lines 309–326: `weylHarmonicBirkhoffAverage`, `logEmpiricalMeasure`, `logEmpiricalProbMeasure`,
    `weylLogEmpiricalProbMeasure`, `logEmpiricalLimitSet`, `weylLogEmpiricalLimitSet`,
    `IsLogGenericPoint`, `IsLogQuasiGenericPoint`.
  * `\label{lem:vlogT-seq}`: `mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure`.
  * `\label{lem:vlogT-x}` & Remark: `logEmpiricalLimitSet_chain`, `logEmpiricalLimitSet_apply_eq`,
    `weylLogEmpiricalLimitSet_apply_eq`.
  * `\label{prop:vlogtx-vtx}`: `logEmpiricalLimitSet_subset_closedConvexHull_empiricalLimitSet`,
    `logEmpiricalLimitSet_eq_singleton_of_empiricalLimitSet_eq_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_2502_04610

open Dynamics Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Weyl Harmonic Birkhoff Averages and Logarithmic Empirical Measures -/

section WeylHarmonicAndMeasures

/-- The shifted-window (Weyl) harmonic Birkhoff average
`H_{n - m}⁻¹ * ∑_{k ∈ [m, n)} (k - m + 1)⁻¹ * f (T^[k] x)` over `[m, n)`. -/
noncomputable def weylHarmonicBirkhoffAverage {X : Type*} (T : X → X) (f : X → ℝ)
    (m n : ℕ) (x : X) : ℝ :=
  (harmonic (n - m) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, ((k - m + 1 : ℕ) : ℝ)⁻¹ * f (T^[k] x)

/-- Definitional unfolding of `weylHarmonicBirkhoffAverage`. -/
lemma weylHarmonicBirkhoffAverage_def {X : Type*} (T : X → X) (f : X → ℝ) (m n : ℕ) (x : X) :
    weylHarmonicBirkhoffAverage T f m n x =
      (harmonic (n - m) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, ((k - m + 1 : ℕ) : ℝ)⁻¹ * f (T^[k] x) := rfl

@[simp, grind =]
lemma weylHarmonicBirkhoffAverage_zero_left {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ)
    (x : X) : weylHarmonicBirkhoffAverage T f 0 n x = harmonicBirkhoffAverage T f n x := by
  rw [weylHarmonicBirkhoffAverage_def, harmonicBirkhoffAverage_eq_sum, Nat.sub_zero]
  simp only [Nat.sub_zero, Nat.Ico_zero_eq_range, Nat.cast_add, Nat.cast_one]

/-- Shift identity relating `weylHarmonicBirkhoffAverage` over `[m, n)` (`m ≤ n`) to
`harmonicBirkhoffAverage` of length `n - m` starting from `T^[m] x`. -/
theorem weylHarmonicBirkhoffAverage_eq_harmonicBirkhoffAverage {X : Type*} (T : X → X)
    (f : X → ℝ) {m n : ℕ} (hmn : m ≤ n) (x : X) :
    weylHarmonicBirkhoffAverage T f m n x = harmonicBirkhoffAverage T f (n - m) (T^[m] x) := by
  rcases eq_or_lt_of_le hmn with rfl | _
  · simp [weylHarmonicBirkhoffAverage_def]
  · rw [weylHarmonicBirkhoffAverage_def, harmonicBirkhoffAverage_eq_sum]
    congr 1; rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, add_comm m k,
        Function.iterate_add_apply]

/-- Uniform convergence of `harmonicBirkhoffAverage` to `c` upgrades to uniform convergence of
`weylHarmonicBirkhoffAverage` to `c` along `weylFilter`. -/
theorem tendstoUniformly_weylHarmonicBirkhoffAverage_of_harmonicBirkhoffAverage {X : Type*}
    (T : X → X) (f : X → ℝ) {c : ℝ}
    (h : TendstoUniformly (fun n x ↦ harmonicBirkhoffAverage T f n x) (fun _ ↦ c) atTop) :
    TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylHarmonicBirkhoffAverage T f p.1 p.2 x)
      (fun _ ↦ c) weylFilter := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  refine eventually_weylFilter.mpr ⟨max N 1, fun m n hmn x ↦ ?_⟩
  rw [weylHarmonicBirkhoffAverage_eq_harmonicBirkhoffAverage T f (by omega) x]
  exact hN (n - m) ((le_max_left N 1).trans hmn) (T^[m] x)

/-- The `n`-th logarithmic empirical measure `(H_n)⁻¹ • ∑_{k < n} (k + 1)⁻¹ • δ_{T^k x}`. -/
noncomputable def logEmpiricalMeasure {X : Type*} [MeasurableSpace X] (T : X → X) (x : X)
    (n : ℕ) : MeasureTheory.Measure X :=
  (ENNReal.ofReal (harmonic n : ℝ))⁻¹ •
    ∑ k ∈ Finset.range n, ENNReal.ofReal (((k + 1 : ℝ))⁻¹) • MeasureTheory.Measure.dirac (T^[k] x)

/-- Definitional unfolding of `logEmpiricalMeasure`. -/
lemma logEmpiricalMeasure_def {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) (n : ℕ) :
    logEmpiricalMeasure T x n =
      (ENNReal.ofReal (harmonic n : ℝ))⁻¹ •
        ∑ k ∈ Finset.range n,
          ENNReal.ofReal (((k + 1 : ℝ))⁻¹) • MeasureTheory.Measure.dirac (T^[k] x) := rfl

@[simp, grind =]
lemma logEmpiricalMeasure_zero {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) :
    logEmpiricalMeasure T x 0 = 0 := by simp [logEmpiricalMeasure_def]

/-- Total mass of `logEmpiricalMeasure T x n` equals `1` whenever `0 < n`. -/
theorem logEmpiricalMeasure_univ {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) {n : ℕ}
    (hn : 0 < n) : logEmpiricalMeasure T x n Set.univ = 1 := by
  rw [logEmpiricalMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  have hsum : (∑ k ∈ Finset.range n,
      (ENNReal.ofReal (((k + 1 : ℝ))⁻¹) • MeasureTheory.Measure.dirac (T^[k] x)) Set.univ) =
      ENNReal.ofReal (harmonic n : ℝ) := by
    simp only [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ inv_nonneg.mpr (by positivity)),
      harmonic_cast_eq_sum_range]
  rw [hsum]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (harmonic_cast_pos hn)) ENNReal.ofReal_ne_top

/-- For every `0 < n`, `logEmpiricalMeasure T x n` is a probability measure. -/
theorem isProbabilityMeasure_logEmpiricalMeasure {X : Type*} [MeasurableSpace X] (T : X → X)
    (x : X) {n : ℕ} (hn : 0 < n) :
    MeasureTheory.IsProbabilityMeasure (logEmpiricalMeasure T x n) :=
  ⟨logEmpiricalMeasure_univ T x hn⟩

/-- Instance witnessing that `logEmpiricalMeasure T x (n + 1)` is a probability measure. -/
instance instIsProbabilityMeasureLogEmpiricalMeasureSucc {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (logEmpiricalMeasure T x (n + 1)) :=
  isProbabilityMeasure_logEmpiricalMeasure T x (Nat.succ_pos n)

/-- Integration of a strongly measurable real observable against `logEmpiricalMeasure`
yields `harmonicBirkhoffAverage`. -/
theorem integral_logEmpiricalMeasure_of_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) (n : ℕ) {f : X → ℝ} (hf : MeasureTheory.StronglyMeasurable f) :
    ∫ y, f y ∂(logEmpiricalMeasure T x n) = harmonicBirkhoffAverage T f n x := by
  rw [logEmpiricalMeasure_def, MeasureTheory.integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (harmonic_cast_nonneg n),
    MeasureTheory.integral_finsetSum_measure (fun _ _ ↦
      (MeasureTheory.integrable_dirac' hf eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    harmonicBirkhoffAverage_eq_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [MeasureTheory.integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      MeasureTheory.integral_dirac' f (T^[k] x) hf]

/-- Integration of any real observable against `logEmpiricalMeasure` on a measurable
space with measurable singletons yields `harmonicBirkhoffAverage`. -/
theorem integral_logEmpiricalMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : X → X) (x : X) (n : ℕ) (f : X → ℝ) :
    ∫ y, f y ∂(logEmpiricalMeasure T x n) = harmonicBirkhoffAverage T f n x := by
  rw [logEmpiricalMeasure_def, MeasureTheory.integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (harmonic_cast_nonneg n),
    MeasureTheory.integral_finsetSum_measure (fun _ _ ↦
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    harmonicBirkhoffAverage_eq_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [MeasureTheory.integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      MeasureTheory.integral_dirac f (T^[k] x)]

/-- Bundled `ProbabilityMeasure X` given by `logEmpiricalMeasure T x n` for `0 < n` and
`MeasureTheory.diracProba x` at `n = 0`. -/
noncomputable def logEmpiricalProbMeasure {X : Type*} [MeasurableSpace X] (T : X → X) (x : X)
    (n : ℕ) : MeasureTheory.ProbabilityMeasure X :=
  if hn : 0 < n then ⟨logEmpiricalMeasure T x n, isProbabilityMeasure_logEmpiricalMeasure T x hn⟩
  else MeasureTheory.diracProba x

/-- Definitional unfolding of `logEmpiricalProbMeasure`. -/
lemma logEmpiricalProbMeasure_def {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) (n : ℕ) :
    logEmpiricalProbMeasure T x n = if hn : 0 < n then
      ⟨logEmpiricalMeasure T x n, isProbabilityMeasure_logEmpiricalMeasure T x hn⟩
    else MeasureTheory.diracProba x := rfl

@[simp, grind =]
lemma logEmpiricalProbMeasure_zero {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) :
    logEmpiricalProbMeasure T x 0 = MeasureTheory.diracProba x := by
  simp [logEmpiricalProbMeasure_def]

/-- For `0 < n`, the underlying `Measure X` of `logEmpiricalProbMeasure T x n` is
`logEmpiricalMeasure T x n`. -/
lemma coe_logEmpiricalProbMeasure_of_pos {X : Type*} [MeasurableSpace X] (T : X → X) (x : X)
    {n : ℕ} (hn : 0 < n) :
    (logEmpiricalProbMeasure T x n : MeasureTheory.Measure X) = logEmpiricalMeasure T x n := by
  simp [logEmpiricalProbMeasure_def, hn]

@[simp, grind =]
lemma coe_logEmpiricalProbMeasure_succ {X : Type*} [MeasurableSpace X] (T : X → X) (x : X)
    (n : ℕ) :
    (logEmpiricalProbMeasure T x (n + 1) : MeasureTheory.Measure X) =
      logEmpiricalMeasure T x (n + 1) := coe_logEmpiricalProbMeasure_of_pos T x (Nat.succ_pos n)

/-- Integration of a strongly measurable real observable against `logEmpiricalProbMeasure T x n`
for `0 < n` yields `harmonicBirkhoffAverage T f n x`. -/
theorem integral_logEmpiricalProbMeasure_of_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) {n : ℕ} (hn : 0 < n) {f : X → ℝ}
    (hf : MeasureTheory.StronglyMeasurable f) :
    ∫ y, f y ∂(logEmpiricalProbMeasure T x n : MeasureTheory.Measure X) =
      harmonicBirkhoffAverage T f n x := by
  rw [coe_logEmpiricalProbMeasure_of_pos T x hn,
    integral_logEmpiricalMeasure_of_stronglyMeasurable T x n hf]

/-- Integration of any real observable against `logEmpiricalProbMeasure T x n` for `0 < n` on a
measurable space with measurable singletons yields `harmonicBirkhoffAverage T f n x`. -/
theorem integral_logEmpiricalProbMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : X → X) (x : X) {n : ℕ} (hn : 0 < n) (f : X → ℝ) :
    ∫ y, f y ∂(logEmpiricalProbMeasure T x n : MeasureTheory.Measure X) =
      harmonicBirkhoffAverage T f n x := by
  rw [coe_logEmpiricalProbMeasure_of_pos T x hn, integral_logEmpiricalMeasure T x n f]

/-- Summation-by-parts decomposition in `MeasureTheory.FiniteMeasure X` expressing
`(logEmpiricalProbMeasure T x n).toFiniteMeasure` (`1 ≤ n`) as a convex combination of the
empirical occupation measures `(occupationProbMeasure (fun j ↦ T^[j] x) (k - 1)).toFiniteMeasure`.
-/
theorem logEmpiricalProbMeasure_toFiniteMeasure_eq_sum_by_parts {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    (logEmpiricalProbMeasure T x n).toFiniteMeasure =
      (Real.toNNReal (harmonic n : ℝ))⁻¹ •
          (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) (n - 1)).toFiniteMeasure +
        ∑ k ∈ Finset.Ico 1 n,
          (Real.toNNReal (harmonic n : ℝ) * (k + 1 : ℝ≥0))⁻¹ •
            (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) (k - 1)).toFiniteMeasure := by
  apply MeasureTheory.FiniteMeasure.toMeasure_injective
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    coe_logEmpiricalProbMeasure_of_pos T x hn]
  simp only [MeasureTheory.FiniteMeasure.toMeasure_add,
    MeasureTheory.FiniteMeasure.toMeasure_sum, MeasureTheory.FiniteMeasure.toMeasure_smul,
    MeasureTheory.ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    MeasureTheory.coe_occupationProbMeasure]
  refine MeasureTheory.Measure.ext fun s hs ↦ ?_
  rw [logEmpiricalMeasure_def, smul_apply, sum_apply, add_apply, smul_apply, sum_apply]
  have hsimp_occ : ∀ k : ℕ, 1 ≤ k →
      MeasureTheory.occupationMeasure (fun j ↦ T^[j] x) (k - 1 + 1) s =
        ((k : ℝ≥0∞))⁻¹ * ∑ j ∈ Finset.range k, s.indicator 1 (T^[j] x) := fun k hk ↦ by
    rw [Nat.sub_add_cancel hk, MeasureTheory.occupationMeasure_apply _ k hs]
  have hocc_ne_top : ∀ k : ℕ, 1 ≤ k →
      MeasureTheory.occupationMeasure (fun j ↦ T^[j] x) (k - 1 + 1) s ≠ ⊤ := fun k hk ↦ by
    rw [hsimp_occ k hk]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
      (ENNReal.sum_ne_top.mpr fun j _ ↦ by by_cases hmem : T^[j] x ∈ s <;> simp [hmem])
  have hreal_rhs : ∀ k : ℕ, 1 ≤ k →
      (MeasureTheory.occupationMeasure (fun j ↦ T^[j] x) (k - 1 + 1) s).toReal =
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, s.indicator (1 : X → ℝ) (T^[j] x) := fun k hk ↦ by
    rw [hsimp_occ k hk, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun j _ ↦ by by_cases hmem : T^[j] x ∈ s <;> simp [hmem])]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by by_cases hmem : T^[j] x ∈ s <;> simp [hmem]
  have hlhs_ne_top :
      ((ENNReal.ofReal (harmonic n : ℝ))⁻¹ • ∑ k ∈ Finset.range n,
        (ENNReal.ofReal (((k + 1 : ℝ))⁻¹) • MeasureTheory.Measure.dirac (T^[k] x)) s) ≠ ⊤ := by
    rw [smul_eq_mul]
    refine ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (harmonic_cast_pos hn)))
      (ENNReal.sum_ne_top.mpr fun k _ ↦ ?_)
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases hmem : T^[k] x ∈ s <;> simp [hmem])
  have h1_ne : ((Real.toNNReal (harmonic n : ℝ))⁻¹ •
      MeasureTheory.occupationMeasure (fun j ↦ T^[j] x) (n - 1 + 1) s) ≠ ⊤ := by
    rw [ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hocc_ne_top n hn)
  have h2_ne : ∀ k ∈ Finset.Ico 1 n,
      (((Real.toNNReal (harmonic n : ℝ) * (k + 1 : ℝ≥0))⁻¹ •
        MeasureTheory.occupationMeasure (fun j ↦ T^[j] x) (k - 1 + 1)) s) ≠ ⊤ := fun k hk ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hocc_ne_top k (Finset.mem_Ico.mp hk).1)
  rw [← ENNReal.toReal_eq_toReal_iff' hlhs_ne_top
    (ENNReal.add_ne_top.mpr ⟨h1_ne, ENNReal.sum_ne_top.mpr h2_ne⟩)]
  have hlhs_val : ((ENNReal.ofReal (harmonic n : ℝ))⁻¹ • ∑ k ∈ Finset.range n,
      (ENNReal.ofReal (((k + 1 : ℝ))⁻¹) • MeasureTheory.Measure.dirac (T^[k] x)) s).toReal =
      harmonicAverage (fun j ↦ s.indicator (1 : X → ℝ) (T^[j] x)) n := by
    rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (harmonic_cast_nonneg n), harmonicAverage_def]; congr 1
    rw [ENNReal.toReal_sum (fun k _ ↦ by
      rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hs]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by by_cases hmem : T^[k] x ∈ s <;> simp [hmem]))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hs,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))]
      congr 1; by_cases hmem : T^[k] x ∈ s <;> simp [hmem]
  rw [hlhs_val, ENNReal.toReal_add h1_ne (ENNReal.sum_ne_top.mpr h2_ne),
    harmonicAverage_eq_sum_by_parts (fun j ↦ s.indicator (1 : X → ℝ) (T^[j] x)) hn]
  congr 1
  · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_inv, Real.coe_toNNReal _ (harmonic_cast_nonneg n), hreal_rhs n hn]
  · rw [ENNReal.toReal_sum h2_ne, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (harmonic_cast_nonneg n),
        NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_inv,
        hreal_rhs k (Finset.mem_Ico.mp hk).1, mul_assoc]

/-- The Weyl logarithmic empirical probability measure along `[m, n)` of `x` under `T`. -/
noncomputable def weylLogEmpiricalProbMeasure {X : Type*} [MeasurableSpace X] (T : X → X)
    (x : X) (m n : ℕ) : MeasureTheory.ProbabilityMeasure X :=
  logEmpiricalProbMeasure T (T^[m] x) (n - m)

/-- Definitional unfolding of `weylLogEmpiricalProbMeasure`. -/
lemma weylLogEmpiricalProbMeasure_def {X : Type*} [MeasurableSpace X] (T : X → X) (x : X)
    (m n : ℕ) :
    weylLogEmpiricalProbMeasure T x m n = logEmpiricalProbMeasure T (T^[m] x) (n - m) := rfl

@[simp, grind =]
lemma weylLogEmpiricalProbMeasure_zero_left {X : Type*} [MeasurableSpace X] (T : X → X)
    (x : X) (n : ℕ) : weylLogEmpiricalProbMeasure T x 0 n = logEmpiricalProbMeasure T x n := by
  rw [weylLogEmpiricalProbMeasure_def, Nat.sub_zero, Function.iterate_zero_apply]

/-- Shift identity for `weylLogEmpiricalProbMeasure T x m n`. -/
theorem weylLogEmpiricalProbMeasure_shift {X : Type*} [MeasurableSpace X] (T : X → X) (x : X)
    (m n : ℕ) :
    weylLogEmpiricalProbMeasure T x m n = weylLogEmpiricalProbMeasure T (T^[m] x) 0 (n - m) := by
  rw [weylLogEmpiricalProbMeasure_def, weylLogEmpiricalProbMeasure_zero_left]

/-- Explicit Dirac-sum formula for `(weylLogEmpiricalProbMeasure T x m n : Measure X)` (`m < n`). -/
theorem coe_weylLogEmpiricalProbMeasure_of_lt {X : Type*} [MeasurableSpace X] (T : X → X)
    (x : X) {m n : ℕ} (hmn : m < n) :
    (weylLogEmpiricalProbMeasure T x m n : MeasureTheory.Measure X) =
      (ENNReal.ofReal (harmonic (n - m) : ℝ))⁻¹ • ∑ k ∈ Finset.Ico m n,
        ENNReal.ofReal (((k - m + 1 : ℕ) : ℝ)⁻¹) • MeasureTheory.Measure.dirac (T^[k] x) := by
  rw [weylLogEmpiricalProbMeasure_def, coe_logEmpiricalProbMeasure_of_pos T (T^[m] x)
    (Nat.sub_pos_of_lt hmn), logEmpiricalMeasure_def]
  congr 1; rw [Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, add_comm m k,
      Function.iterate_add_apply]

/-- Integration of a strongly measurable observable against `weylLogEmpiricalProbMeasure` (`m < n`).
-/
theorem integral_weylLogEmpiricalProbMeasure_of_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) {m n : ℕ} (hmn : m < n) {f : X → ℝ}
    (hf : MeasureTheory.StronglyMeasurable f) :
    ∫ y, f y ∂(weylLogEmpiricalProbMeasure T x m n : MeasureTheory.Measure X) =
      weylHarmonicBirkhoffAverage T f m n x := by
  rw [weylLogEmpiricalProbMeasure_def,
    integral_logEmpiricalProbMeasure_of_stronglyMeasurable T (T^[m] x) (Nat.sub_pos_of_lt hmn) hf,
    weylHarmonicBirkhoffAverage_eq_harmonicBirkhoffAverage T f hmn.le x]

/-- Integration against `weylLogEmpiricalProbMeasure T x m n` (`m < n`) on spaces with measurable
singletons. -/
theorem integral_weylLogEmpiricalProbMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : X → X) (x : X) {m n : ℕ} (hmn : m < n) (f : X → ℝ) :
    ∫ y, f y ∂(weylLogEmpiricalProbMeasure T x m n : MeasureTheory.Measure X) =
      weylHarmonicBirkhoffAverage T f m n x := by
  rw [weylLogEmpiricalProbMeasure_def,
    integral_logEmpiricalProbMeasure T (T^[m] x) (Nat.sub_pos_of_lt hmn) f,
    weylHarmonicBirkhoffAverage_eq_harmonicBirkhoffAverage T f hmn.le x]

end WeylHarmonicAndMeasures

/-! ### 2. Logarithmic and Weyl Logarithmic Empirical Limit Sets -/

section LogLimitSets

/-- The logarithmic empirical limit set $V_T^{\log}(x)$ of subsequential weak$^*$ limits along the
orbit of `x`. -/
def logEmpiricalLimitSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) : Set (MeasureTheory.ProbabilityMeasure X) :=
  { μ | ∃ n : ℕ → ℕ, StrictMono n ∧
    Filter.Tendsto (fun i ↦ logEmpiricalProbMeasure T x (n i)) Filter.atTop (𝓝 μ) }

/-- Definitional equality unfolding `logEmpiricalLimitSet`. -/
lemma logEmpiricalLimitSet_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    logEmpiricalLimitSet T x =
      { μ | ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun i ↦ logEmpiricalProbMeasure T x (n i)) Filter.atTop (𝓝 μ) } := rfl

@[simp, grind =]
lemma mem_logEmpiricalLimitSet_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ logEmpiricalLimitSet T x ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun i ↦ logEmpiricalProbMeasure T x (n i)) Filter.atTop (𝓝 μ) := Iff.rfl

/-- The Weyl logarithmic empirical limit set $\widetilde{V}_T^{\log}(x)$ of shifted subsequential
weak$^*$ limits along `(m_i, n_i)` with `m_i < n_i` and `n_i - m_i` strictly increasing. -/
def weylLogEmpiricalLimitSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) : Set (MeasureTheory.ProbabilityMeasure X) :=
  { μ | ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧
    Filter.Tendsto (fun i ↦ weylLogEmpiricalProbMeasure T x (m i) (n i)) Filter.atTop (𝓝 μ) }

/-- Definitional equality unfolding `weylLogEmpiricalLimitSet`. -/
lemma weylLogEmpiricalLimitSet_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    weylLogEmpiricalLimitSet T x =
      { μ | ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧
        Filter.Tendsto (fun i ↦ weylLogEmpiricalProbMeasure T x (m i) (n i)) Filter.atTop (𝓝 μ) } :=
  rfl

@[simp, grind =]
lemma mem_weylLogEmpiricalLimitSet_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ weylLogEmpiricalLimitSet T x ↔
      ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧
        Filter.Tendsto (fun i ↦ weylLogEmpiricalProbMeasure T x (m i) (n i)) Filter.atTop (𝓝 μ) :=
  Iff.rfl

/-- Inclusion $V_T^{\log}(x) \subseteq \widetilde{V}_T^{\log}(x)$. -/
theorem logEmpiricalLimitSet_subset_weylLogEmpiricalLimitSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (T : X → X) (x : X) :
    logEmpiricalLimitSet T x ⊆ weylLogEmpiricalLimitSet T x := by
  rintro μ ⟨n, hn_mono, hn_lim⟩
  exact ⟨fun _ ↦ 0, fun i ↦ n (i + 1),
    fun i ↦ lt_of_le_of_lt (Nat.zero_le _) (hn_mono (Nat.succ_pos i)),
    fun _ _ hij ↦ by simpa only [Nat.sub_zero] using hn_mono (Nat.add_lt_add_right hij 1),
    (hn_lim.comp (tendsto_add_atTop_nat 1)).congr fun i ↦
      (weylLogEmpiricalProbMeasure_zero_left T x (n (i + 1))).symm⟩

/-- A point `x : X` is *logarithmically generic* for `μ` under `T` if
`logEmpiricalLimitSet T x = {μ}`. -/
def IsLogGenericPoint {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) (μ : MeasureTheory.ProbabilityMeasure X) :
    Prop := logEmpiricalLimitSet T x = {μ}

/-- Definitional equality unfolding `IsLogGenericPoint`. -/
lemma isLogGenericPoint_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) (μ : MeasureTheory.ProbabilityMeasure X) :
    IsLogGenericPoint T x μ = (logEmpiricalLimitSet T x = {μ}) := rfl

@[simp, grind =]
lemma isLogGenericPoint_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X} :
    IsLogGenericPoint T x μ ↔ logEmpiricalLimitSet T x = {μ} := Iff.rfl

/-- A point `x : X` is *logarithmically quasi-generic* for `μ` under `T` if
`μ ∈ logEmpiricalLimitSet T x`. -/
def IsLogQuasiGenericPoint {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) (μ : MeasureTheory.ProbabilityMeasure X) :
    Prop := μ ∈ logEmpiricalLimitSet T x

/-- Definitional equality unfolding `IsLogQuasiGenericPoint`. -/
lemma isLogQuasiGenericPoint_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) (μ : MeasureTheory.ProbabilityMeasure X) :
    IsLogQuasiGenericPoint T x μ = (μ ∈ logEmpiricalLimitSet T x) := rfl

@[simp, grind =]
lemma isLogQuasiGenericPoint_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X} :
    IsLogQuasiGenericPoint T x μ ↔ μ ∈ logEmpiricalLimitSet T x := Iff.rfl

/-- Every logarithmically generic point for `μ` is logarithmically quasi-generic for `μ`. -/
theorem IsLogGenericPoint.isLogQuasiGenericPoint {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} (h : IsLogGenericPoint T x μ) :
    IsLogQuasiGenericPoint T x μ := by
  rw [isLogQuasiGenericPoint_iff, isLogGenericPoint_iff.mp h]; exact Set.mem_singleton μ

end LogLimitSets

/-! ### 3. Invariance of Logarithmic Limits, Limit-Set Chain, and Shift Invariance -/

section CompactMetricLogLimits

private lemma tendsto_probMeasure_of_tendsto_sub_integral_zero {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {F : Filter ι}
    {μs νs : ι → MeasureTheory.ProbabilityMeasure X} {μ : MeasureTheory.ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ))
    (hdiff : ∀ g : X →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ y, g y ∂(μs i : MeasureTheory.Measure X) -
        ∫ y, g y ∂(νs i : MeasureTheory.Measure X)) F (𝓝 0)) :
    Tendsto νs F (𝓝 μ) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hμ ⊢
  intro g
  have heq : (fun i ↦ ∫ y, g y ∂(νs i : MeasureTheory.Measure X)) =
      (fun i ↦ ∫ y, g y ∂(μs i : MeasureTheory.Measure X) -
        (∫ y, g y ∂(μs i : MeasureTheory.Measure X) -
          ∫ y, g y ∂(νs i : MeasureTheory.Measure X))) := by ext; ring
  rw [heq]; simpa only [sub_zero] using (hμ g).sub (hdiff g)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Any weak$^*$ limit of `logEmpiricalProbMeasure T (xs m) (ns m)` along `ns → ∞` is `T`-invariant
when `T` is continuous. -/
theorem mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure_tendsto {T : X → X}
    (hT : Continuous T) {xs : ℕ → X} {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {μ : MeasureTheory.ProbabilityMeasure X}
    (hlim : Tendsto (fun m ↦ logEmpiricalProbMeasure T (xs m) (ns m)) atTop (𝓝 μ)) :
    μ ∈ invariantProbMeasures T := by
  have hint_eq : ∀ g : X →ᵇ ℝ, ∫ y, g (T y) ∂(μ : MeasureTheory.Measure X) =
      ∫ y, g y ∂(μ : MeasureTheory.Measure X) := fun g ↦ by
    have hgf := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
      (g.compContinuous ⟨T, hT⟩)
    have hg := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
    have hzero : Tendsto (fun m ↦
        (∫ y, g y ∂(logEmpiricalProbMeasure T (xs m) (ns m) : MeasureTheory.Measure X)) -
          ∫ y, g (T y) ∂(logEmpiricalProbMeasure T (xs m) (ns m) : MeasureTheory.Measure X))
        atTop (𝓝 0) := by
      refine (tendsto_harmonicBirkhoffAverage_sub_comp_along T g.isBounded_range xs hns).congr' ?_
      filter_upwards [hns.eventually_ge_atTop 1] with m hm1
      rw [integral_logEmpiricalProbMeasure T (xs m) hm1 g,
        ← integral_logEmpiricalProbMeasure T (xs m) hm1 (g ∘ T)]; rfl
    exact (sub_eq_zero.mp (tendsto_nhds_unique (hg.sub hgf) hzero)).symm
  rw [mem_invariantProbMeasures_iff]
  refine ⟨hT.measurable, MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_⟩
  exact (MeasureTheory.integral_map hT.measurable.aemeasurable
    g.continuous.aestronglyMeasurable).trans (hint_eq g)

/-- Any weak$^*$ limit of `logEmpiricalProbMeasure T (xs m) (ns m)` along strictly increasing `ns`
is `T`-invariant when `T` is continuous. -/
theorem mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure {T : X → X}
    (hT : Continuous T) {xs : ℕ → X} {ns : ℕ → ℕ} (hns : StrictMono ns)
    {μ : MeasureTheory.ProbabilityMeasure X}
    (hlim : Tendsto (fun m ↦ logEmpiricalProbMeasure T (xs m) (ns m)) atTop (𝓝 μ)) :
    μ ∈ invariantProbMeasures T :=
  mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure_tendsto hT hns.tendsto_atTop hlim

/-- Cluster-point characterization of `logEmpiricalLimitSet T x` on a compact metric Borel space. -/
theorem mem_logEmpiricalLimitSet_iff_mapClusterPt {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ logEmpiricalLimitSet T x ↔ MapClusterPt μ atTop (logEmpiricalProbMeasure T x) := by
  exact ⟨fun ⟨_, hn_mono, hn_lim⟩ ↦
    mapClusterPt_comp.mp hn_lim.mapClusterPt |>.mono (Filter.map_mono hn_mono.tendsto_atTop),
    fun hcl ↦ hcl.tendsto_subseq⟩

/-- Cluster-point characterization of `weylLogEmpiricalLimitSet T x` along `weylFilter`. -/
theorem mem_weylLogEmpiricalLimitSet_iff_mapClusterPt {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ weylLogEmpiricalLimitSet T x ↔
      MapClusterPt μ weylFilter (fun p : ℕ × ℕ ↦ weylLogEmpiricalProbMeasure T x p.1 p.2) := by
  constructor
  · rintro ⟨m, n, -, hmono, hlim⟩
    exact (mapClusterPt_comp (φ := fun i ↦ (m i, n i))
      (u := fun p : ℕ × ℕ ↦ weylLogEmpiricalProbMeasure T x p.1 p.2)).mp hlim.mapClusterPt
      |>.mono (Filter.map_mono (tendsto_weylFilter_of_strictMono_sub hmono))
  · exact exists_strictMono_sub_tendsto_of_mapClusterPt_weylFilter

/-- On a compact metric Borel space, `logEmpiricalLimitSet T x` is nonempty. -/
theorem logEmpiricalLimitSet_nonempty (T : X → X) (x : X) : (logEmpiricalLimitSet T x).Nonempty :=
  let ⟨μ, n, hn_mono, hn_lim⟩ := CompactSpace.tendsto_subseq (logEmpiricalProbMeasure T x)
  ⟨μ, n, hn_mono, hn_lim⟩

/-- On a compact metric Borel space, `weylLogEmpiricalLimitSet T x` is nonempty. -/
theorem weylLogEmpiricalLimitSet_nonempty (T : X → X) (x : X) :
    (weylLogEmpiricalLimitSet T x).Nonempty :=
  (logEmpiricalLimitSet_nonempty T x).mono
    (logEmpiricalLimitSet_subset_weylLogEmpiricalLimitSet T x)

/-- On a compact metric Borel space, `logEmpiricalLimitSet T x` is weak$^*$-closed. -/
theorem isClosed_logEmpiricalLimitSet (T : X → X) (x : X) :
    IsClosed (logEmpiricalLimitSet T x) :=
  (Set.ext fun _ ↦ mem_logEmpiricalLimitSet_iff_mapClusterPt : logEmpiricalLimitSet T x =
    { μ | ClusterPt μ (Filter.map (logEmpiricalProbMeasure T x) atTop) }) ▸
    isClosed_setOfPred_clusterPt

@[simp]
theorem closure_logEmpiricalLimitSet (T : X → X) (x : X) :
    closure (logEmpiricalLimitSet T x) = logEmpiricalLimitSet T x :=
  (isClosed_logEmpiricalLimitSet T x).closure_eq

/-- On a compact metric Borel space, `weylLogEmpiricalLimitSet T x` is weak$^*$-closed. -/
theorem isClosed_weylLogEmpiricalLimitSet (T : X → X) (x : X) :
    IsClosed (weylLogEmpiricalLimitSet T x) :=
  (Set.ext fun _ ↦ mem_weylLogEmpiricalLimitSet_iff_mapClusterPt : weylLogEmpiricalLimitSet T x =
    { μ | ClusterPt μ (Filter.map (fun p : ℕ × ℕ ↦
      weylLogEmpiricalProbMeasure T x p.1 p.2) weylFilter) }) ▸ isClosed_setOfPred_clusterPt

@[simp]
theorem closure_weylLogEmpiricalLimitSet (T : X → X) (x : X) :
    closure (weylLogEmpiricalLimitSet T x) = weylLogEmpiricalLimitSet T x :=
  (isClosed_weylLogEmpiricalLimitSet T x).closure_eq

/-- For continuous `T`, `weylLogEmpiricalLimitSet T x ⊆ invariantProbMeasures T`. -/
theorem weylLogEmpiricalLimitSet_subset_invariantProbMeasures {T : X → X} (hT : Continuous T)
    (x : X) : weylLogEmpiricalLimitSet T x ⊆ invariantProbMeasures T := by
  rintro μ ⟨m, n, -, hmono, hlim⟩
  exact mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure hT hmono
    (by simpa only [weylLogEmpiricalProbMeasure_def] using hlim)

/-- For continuous `T`, `logEmpiricalLimitSet T x ⊆ invariantProbMeasures T`. -/
theorem logEmpiricalLimitSet_subset_invariantProbMeasures {T : X → X} (hT : Continuous T)
    (x : X) : logEmpiricalLimitSet T x ⊆ invariantProbMeasures T :=
  (logEmpiricalLimitSet_subset_weylLogEmpiricalLimitSet T x).trans
    (weylLogEmpiricalLimitSet_subset_invariantProbMeasures hT x)

/-- Combined invariance and closure chain $\emptyset \neq V_T^{\log}(x) =
\overline{V_T^{\log}(x)} \subseteq \widetilde{V}_T^{\log}(x) =
\overline{\widetilde{V}_T^{\log}(x)} \subseteq M_T(X)$. -/
theorem logEmpiricalLimitSet_chain {T : X → X} (hT : Continuous T) (x : X) :
    (logEmpiricalLimitSet T x).Nonempty ∧
    closure (logEmpiricalLimitSet T x) = logEmpiricalLimitSet T x ∧
    logEmpiricalLimitSet T x ⊆ weylLogEmpiricalLimitSet T x ∧
    closure (weylLogEmpiricalLimitSet T x) = weylLogEmpiricalLimitSet T x ∧
    weylLogEmpiricalLimitSet T x ⊆ invariantProbMeasures T :=
  ⟨logEmpiricalLimitSet_nonempty T x, closure_logEmpiricalLimitSet T x,
    logEmpiricalLimitSet_subset_weylLogEmpiricalLimitSet T x,
    closure_weylLogEmpiricalLimitSet T x,
    weylLogEmpiricalLimitSet_subset_invariantProbMeasures hT x⟩

/-- Equivalence between `IsLogGenericPoint T x μ` and convergence of `logEmpiricalProbMeasure T x`.
-/
theorem isLogGenericPoint_iff_tendsto {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    IsLogGenericPoint T x μ ↔ Tendsto (logEmpiricalProbMeasure T x) atTop (𝓝 μ) := by
  rw [isLogGenericPoint_iff]; constructor
  · intro h; refine tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ ?_
    exact Set.mem_singleton_iff.mp (h ▸ mem_logEmpiricalLimitSet_iff_mapClusterPt.mpr hν)
  · intro h
    refine Set.ext fun ν ↦ ⟨?_, fun hν ↦ Set.mem_singleton_iff.mp hν ▸ ⟨id, strictMono_id, h⟩⟩
    rintro ⟨n, hn_mono, hn_lim⟩
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hn_lim (h.comp hn_mono.tendsto_atTop))

/-- Equivalence between `weylLogEmpiricalLimitSet T x = {μ}` and convergence along `weylFilter`. -/
theorem weylLogEmpiricalLimitSet_eq_singleton_iff_tendsto {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    weylLogEmpiricalLimitSet T x = {μ} ↔
      Tendsto (fun p : ℕ × ℕ ↦ weylLogEmpiricalProbMeasure T x p.1 p.2) weylFilter (𝓝 μ) := by
  constructor
  · intro h; refine tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ ?_
    exact Set.mem_singleton_iff.mp (h ▸ mem_weylLogEmpiricalLimitSet_iff_mapClusterPt.mpr hν)
  · intro h; refine Set.ext fun ν ↦ ⟨?_, fun hν ↦ ?_⟩
    · rintro ⟨m, n, -, hmono, hlim⟩
      exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hlim
        ((h.comp (tendsto_weylFilter_of_strictMono_sub hmono)).congr fun _ ↦ rfl))
    · rw [Set.mem_singleton_iff.mp hν]
      have hmono0 : StrictMono (fun i : ℕ ↦ (i + 1) - 0) := fun _ _ hij ↦ Nat.add_lt_add_right hij 1
      exact ⟨fun _ ↦ 0, fun i ↦ i + 1, Nat.succ_pos, hmono0,
        (h.comp (tendsto_weylFilter_of_strictMono_sub hmono0)).congr fun _ ↦ rfl⟩

/-- Single-step shift invariance `logEmpiricalLimitSet T (T x) = logEmpiricalLimitSet T x`. -/
theorem logEmpiricalLimitSet_apply_eq (T : X → X) (x : X) :
    logEmpiricalLimitSet T (T x) = logEmpiricalLimitSet T x := by
  ext μ; constructor
  · rintro ⟨n, hn, hlim⟩
    refine ⟨n, hn, tendsto_probMeasure_of_tendsto_sub_integral_zero hlim fun g ↦ ?_⟩
    have hneg := (tendsto_harmonicBirkhoffAverage_sub_apply_along T g.isBounded_range
      (fun _ ↦ x) hn.tendsto_atTop).neg
    rw [neg_zero] at hneg; refine hneg.congr' ?_
    filter_upwards [hn.tendsto_atTop.eventually_ge_atTop 1] with i hi1
    rw [integral_logEmpiricalProbMeasure T (T x) hi1 g,
      integral_logEmpiricalProbMeasure T x hi1 g]; ring
  · rintro ⟨n, hn, hlim⟩
    refine ⟨n, hn, tendsto_probMeasure_of_tendsto_sub_integral_zero hlim fun g ↦ ?_⟩
    refine (tendsto_harmonicBirkhoffAverage_sub_apply_along T g.isBounded_range
      (fun _ ↦ x) hn.tendsto_atTop).congr' ?_
    filter_upwards [hn.tendsto_atTop.eventually_ge_atTop 1] with i hi1
    rw [integral_logEmpiricalProbMeasure T x hi1 g,
      integral_logEmpiricalProbMeasure T (T x) hi1 g]

/-- Multi-step shift invariance `logEmpiricalLimitSet T (T^[m] x) = logEmpiricalLimitSet T x`. -/
theorem logEmpiricalLimitSet_iterate_eq (T : X → X) (m : ℕ) (x : X) :
    logEmpiricalLimitSet T (T^[m] x) = logEmpiricalLimitSet T x := by
  induction m with | zero => rfl | succ m ih =>
    rw [Function.iterate_succ_apply', logEmpiricalLimitSet_apply_eq, ih]

/-- Single-step shift invariance `weylLogEmpiricalLimitSet T (T x) = weylLogEmpiricalLimitSet T x`.
-/
theorem weylLogEmpiricalLimitSet_apply_eq (T : X → X) (x : X) :
    weylLogEmpiricalLimitSet T (T x) = weylLogEmpiricalLimitSet T x := by
  ext μ; simp only [mem_weylLogEmpiricalLimitSet_iff, weylLogEmpiricalProbMeasure_def]; constructor
  · rintro ⟨m, n, hlt, hmono, hlim⟩
    refine ⟨fun i ↦ m i + 1, fun i ↦ n i + 1, fun i ↦ Nat.add_lt_add_right (hlt i) 1,
      by simpa only [Nat.add_sub_add_right] using hmono, hlim.congr fun i ↦ ?_⟩
    rw [Nat.add_sub_add_right, Function.iterate_succ_apply]
  · rintro ⟨m, n, hlt, hmono, hlim⟩
    refine ⟨m, n, hlt, hmono, tendsto_probMeasure_of_tendsto_sub_integral_zero hlim fun g ↦ ?_⟩
    refine (tendsto_harmonicBirkhoffAverage_sub_apply_along T g.isBounded_range
      (fun i ↦ T^[m i] x) hmono.tendsto_atTop).congr' ?_
    filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop 1] with i hi1
    have hiter : T^[m i] (T x) = T (T^[m i] x) :=
      (Function.iterate_succ_apply T (m i) x).symm.trans (Function.iterate_succ_apply' T (m i) x)
    rw [hiter, integral_logEmpiricalProbMeasure T (T^[m i] x) hi1 g,
      integral_logEmpiricalProbMeasure T (T (T^[m i] x)) hi1 g]

/-- Multi-step shift invariance
`weylLogEmpiricalLimitSet T (T^[m] x) = weylLogEmpiricalLimitSet T x`. -/
theorem weylLogEmpiricalLimitSet_iterate_eq (T : X → X) (m : ℕ) (x : X) :
    weylLogEmpiricalLimitSet T (T^[m] x) = weylLogEmpiricalLimitSet T x := by
  induction m with | zero => rfl | succ m ih =>
    rw [Function.iterate_succ_apply', weylLogEmpiricalLimitSet_apply_eq, ih]

end CompactMetricLogLimits

/-! ### 4. Containment in the Closed Convex Hull of Cesàro Limit Measures -/

section ClosedConvexHull

private lemma nnreal_convex_sum_mem {E ι : Type*} [AddCommMonoid E] [Module ℝ≥0 E] {s : Set E}
    (hs : Convex ℝ≥0 s) {t : Finset ι} {w : ι → ℝ≥0} {z : ι → E}
    (hw : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ s) : (∑ i ∈ t, w i • z i) ∈ s := by
  classical
  induction t using Finset.induction_on generalizing w with
  | empty => exact absurd hw.symm one_ne_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hw ⊢
    have hza : z a ∈ s := hz a (Finset.mem_insert_self a t)
    have hzt : ∀ i ∈ t, z i ∈ s := fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    by_cases h0 : ∑ i ∈ t, w i = 0
    · have hw_zero : ∀ i ∈ t, w i = 0 := fun i hi ↦ (Finset.sum_eq_zero_iff.mp h0) i hi
      have hsum_zero : ∑ i ∈ t, w i • z i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_smul]
      rw [h0, add_zero] at hw; rw [hw, one_smul, hsum_zero, add_zero]; exact hza
    · let c : ℝ≥0 := ∑ i ∈ t, w i
      have hc_inv : ∑ i ∈ t, (c⁻¹ * w i) = 1 := by rw [← Finset.mul_sum, inv_mul_cancel₀ h0]
      have hscale : c • ∑ i ∈ t, (c⁻¹ * w i) • z i = ∑ i ∈ t, w i • z i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_inv_cancel_left₀ h0]
      rw [← hscale]; exact hs hza (ih hc_inv hzt) zero_le zero_le hw

private lemma finset_sum_mem_nnreal_convexHull {E ι : Type*} [AddCommMonoid E] [Module ℝ≥0 E]
    {s : Set E} {t : Finset ι} {w : ι → ℝ≥0} {z : ι → E}
    (hw : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ s) :
    (∑ i ∈ t, w i • z i) ∈ convexHull ℝ≥0 s :=
  nnreal_convex_sum_mem (convex_convexHull ℝ≥0 s) hw fun i hi ↦ subset_convexHull ℝ≥0 s (hz i hi)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma exists_mem_empiricalLimitSet_weakStarSeqDist_lt {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1)
    (T : X → X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ ν ∈ empiricalLimitSet T x,
      weakStarSeqDist f
        (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) k).toFiniteMeasure
        ν.toFiniteMeasure < ε := by
  by_contra! hall; choose k_of hk_le hk_far using hall
  let seq : ℕ → ℕ := fun i ↦ Nat.rec (k_of 0) (fun _ prev ↦ k_of (prev + 1)) i
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun i ↦
    Nat.lt_of_succ_le (hk_le (seq i + 1))
  have hseq_far : ∀ i : ℕ, ∀ ν ∈ empiricalLimitSet T x,
      ε ≤ weakStarSeqDist f
        (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) (seq i)).toFiniteMeasure
        ν.toFiniteMeasure := fun i ↦ by
    cases i with | zero => exact hk_far 0 | succ j => exact hk_far (seq j + 1)
  obtain ⟨μ, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun i ↦ MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) (seq i))
  have hμ_mem : μ ∈ empiricalLimitSet T x := ⟨fun i ↦ seq (φ i), hseq_mono.comp hφ_mono, hφ_lim⟩
  obtain ⟨i, hi⟩ := (((tendsto_iff_tendsto_weakStarSeqDist_zero hdense hf).mp hφ_lim).eventually
    (gt_mem_nhds hε)).exists
  exact (not_le_of_gt hi) (hseq_far (φ i) μ hμ_mem)

private lemma exists_convex_approx_logEmpiricalProbMeasure {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1)
    (T : X → X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ ν : MeasureTheory.ProbabilityMeasure X,
        ν.toFiniteMeasure ∈ convexHull ℝ≥0
          (MeasureTheory.ProbabilityMeasure.toFiniteMeasure '' empiricalLimitSet T x) ∧
        weakStarSeqDist f (logEmpiricalProbMeasure T x n).toFiniteMeasure
          ν.toFiniteMeasure < ε := by
  obtain ⟨K, hK⟩ := exists_mem_empiricalLimitSet_weakStarSeqDist_lt hdense hf T x (half_pos hε)
  choose ν_of hν_mem hν_dist using hK
  let C_head : ℝ := ∑ k ∈ Finset.Ico 1 (K + 1),
    ((k + 1 : ℝ))⁻¹ * weakStarSeqDist f
      (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) (k - 1)).toFiniteMeasure
      (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) K).toFiniteMeasure
  have hC_lim : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)⁻¹ * (C_head + 1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_harmonic_atTop.mul_const (C_head + 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hC_lim.eventually (gt_mem_nhds (half_pos hε)))
  let N : ℕ := max N₀ (K + 1)
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.succ_pos K) (le_max_right N₀ (K + 1)))
  refine ⟨N, hN1, fun n hnN ↦ ?_⟩
  have hn1 : 1 ≤ n := hN1.trans hnN
  have hKn : K + 1 ≤ n := (le_max_right N₀ (K + 1)).trans hnN
  let Hn : ℝ≥0 := Real.toNNReal (harmonic n : ℝ)
  let σ : ℕ → MeasureTheory.FiniteMeasure X := fun k ↦
    (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) (k - 1)).toFiniteMeasure
  let w : ℕ → ℝ≥0 := fun k ↦ (Hn * (k + 1 : ℝ≥0))⁻¹
  let t : Finset (Option ℕ) := (Finset.Ico 1 n).insertNone
  let W : Option ℕ → ℝ≥0 := fun o ↦ o.elim Hn⁻¹ w
  let Z : Option ℕ → MeasureTheory.FiniteMeasure X := fun o ↦ o.elim (σ n) σ
  let νp_fam : Option ℕ → MeasureTheory.ProbabilityMeasure X := fun o ↦
    o.elim (ν_of (n - 1) (by omega))
      (fun k ↦ if hk : K + 1 ≤ k then ν_of (k - 1) (by omega) else ν_of K le_rfl)
  let ν : Option ℕ → MeasureTheory.FiniteMeasure X := fun o ↦ (νp_fam o).toFiniteMeasure
  have hHn_coe : (Hn : ℝ) = (harmonic n : ℝ) := Real.coe_toNNReal _ (harmonic_cast_nonneg n)
  have hw_coe : ∀ k : ℕ, (w k : ℝ) = (harmonic n : ℝ)⁻¹ * ((k + 1 : ℝ))⁻¹ := fun k ↦ by
    change (((Hn * (k + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_inv, NNReal.coe_mul, hHn_coe, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, mul_inv]
  have hW_sum : ∑ o ∈ t, W o = 1 := by
    apply NNReal.eq; rw [NNReal.coe_sum, NNReal.coe_one, Finset.sum_insertNone]
    simp only [W, Option.elim_none, Option.elim_some, NNReal.coe_inv, hHn_coe, hw_coe,
      ← Finset.mul_sum]
    exact harmonicAverage_weights_sum_eq_one hn1
  have hZ_sum : (logEmpiricalProbMeasure T x n).toFiniteMeasure = ∑ o ∈ t, W o • Z o := by
    rw [logEmpiricalProbMeasure_toFiniteMeasure_eq_sum_by_parts T x hn1, Finset.sum_insertNone]; rfl
  let ν_mix : MeasureTheory.FiniteMeasure X := ∑ o ∈ t, W o • ν o
  have hν_mix_hull : ν_mix ∈ convexHull ℝ≥0
      (MeasureTheory.ProbabilityMeasure.toFiniteMeasure '' empiricalLimitSet T x) := by
    refine finset_sum_mem_nnreal_convexHull hW_sum fun o _ ↦ ⟨νp_fam o, ?_, rfl⟩
    cases o with
    | none => exact hν_mem (n - 1) (by omega)
    | some k =>
        dsimp only [νp_fam, Option.elim_some]; split_ifs with hk
        · exact hν_mem (k - 1) (by omega)
        · exact hν_mem K le_rfl
  have hν_mix_prob : MeasureTheory.IsProbabilityMeasure (ν_mix : MeasureTheory.Measure X) := ⟨by
    rw [MeasureTheory.FiniteMeasure.toMeasure_sum, sum_apply]
    have hterm : ∀ o ∈ t, ((W o • ν o : MeasureTheory.FiniteMeasure X) :
        MeasureTheory.Measure X) Set.univ = (W o : ℝ≥0∞) := fun o _ ↦ by
      have h1 : (ν o : MeasureTheory.Measure X) Set.univ = 1 := by
        change ((νp_fam o).toFiniteMeasure : MeasureTheory.Measure X) Set.univ = 1
        rw [MeasureTheory.ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
        exact MeasureTheory.measure_univ
      rw [MeasureTheory.FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
        h1, mul_one]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofNNReal_finsetSum, hW_sum, ENNReal.coe_one]⟩
  let ν_prob : MeasureTheory.ProbabilityMeasure X :=
    ⟨(ν_mix : MeasureTheory.Measure X), hν_mix_prob⟩
  have hν_prob_fin : ν_prob.toFiniteMeasure = ν_mix :=
    MeasureTheory.FiniteMeasure.toMeasure_injective rfl
  refine ⟨ν_prob, hν_prob_fin.symm ▸ hν_mix_hull, ?_⟩; rw [hν_prob_fin]
  have hdist_le : weakStarSeqDist f (logEmpiricalProbMeasure T x n).toFiniteMeasure ν_mix ≤
      ∑ o ∈ t, (W o : ℝ) * weakStarSeqDist f (Z o) (ν o) :=
    hZ_sum ▸ weakStarSeqDist_finsetSum_smul_le hf t W Z ν
  have hsum_split : ∑ o ∈ t, (W o : ℝ) * weakStarSeqDist f (Z o) (ν o) =
      (harmonic n : ℝ)⁻¹ * weakStarSeqDist f (σ n) (ν none) +
        (∑ k ∈ Finset.Ico 1 (K + 1), (w k : ℝ) * weakStarSeqDist f (σ k) (ν (some k)) +
          ∑ k ∈ Finset.Ico (K + 1) n, (w k : ℝ) * weakStarSeqDist f (σ k) (ν (some k))) := by
    rw [Finset.sum_insertNone,
      ← Finset.sum_Ico_consecutive _ (Nat.succ_le_of_lt (Nat.succ_pos K)) hKn]
    simp only [W, Z, Option.elim_none, Option.elim_some, NNReal.coe_inv, hHn_coe]
  have hnone_le : (harmonic n : ℝ)⁻¹ * weakStarSeqDist f (σ n) (ν none) ≤
      (harmonic n : ℝ)⁻¹ * (ε / 2) :=
    mul_le_mul_of_nonneg_left (hν_dist (n - 1) (by omega)).le
      (inv_nonneg.mpr (harmonic_cast_nonneg n))
  have hhead_le : ∑ k ∈ Finset.Ico 1 (K + 1), (w k : ℝ) * weakStarSeqDist f (σ k) (ν (some k)) ≤
      (harmonic n : ℝ)⁻¹ * C_head +
        (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 (K + 1), ((k + 1 : ℝ))⁻¹ * (ε / 2) := by
    calc ∑ k ∈ Finset.Ico 1 (K + 1), (w k : ℝ) * weakStarSeqDist f (σ k) (ν (some k))
        ≤ ∑ k ∈ Finset.Ico 1 (K + 1), (w k : ℝ) * (weakStarSeqDist f (σ k)
            (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) K).toFiniteMeasure + ε / 2) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (w k).coe_nonneg
          have hnot : ¬ K + 1 ≤ k := by have := (Finset.mem_Ico.mp hk).2; omega
          have hνk : ν (some k) = (ν_of K le_rfl).toFiniteMeasure :=
            congrArg MeasureTheory.ProbabilityMeasure.toFiniteMeasure (by
              dsimp only [νp_fam, Option.elim_some]
              exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot)
          refine (weakStarSeqDist_triangle hf (σ k)
            (MeasureTheory.occupationProbMeasure (fun j ↦ T^[j] x) K).toFiniteMeasure _).trans ?_
          rw [hνk]; exact add_le_add_right (hν_dist K le_rfl).le _
      _ = (harmonic n : ℝ)⁻¹ * C_head +
            (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 (K + 1), ((k + 1 : ℝ))⁻¹ * (ε / 2) := by
          simp only [hw_coe, mul_add, Finset.sum_add_distrib, Finset.mul_sum, C_head]
          congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
  have htail_le : ∑ k ∈ Finset.Ico (K + 1) n, (w k : ℝ) * weakStarSeqDist f (σ k) (ν (some k)) ≤
      (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico (K + 1) n, ((k + 1 : ℝ))⁻¹ * (ε / 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : K + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hνk : ν (some k) = (ν_of (k - 1) (by omega)).toFiniteMeasure := by
      have hkp : νp_fam (some k) = ν_of (k - 1) (by omega) := by
        dsimp only [νp_fam, Option.elim_some]
        split_ifs; rfl
      exact congrArg MeasureTheory.ProbabilityMeasure.toFiniteMeasure hkp
    rw [hw_coe, hνk, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hν_dist (k - 1) (by omega)).le (inv_nonneg.mpr (by positivity)))
      (inv_nonneg.mpr (harmonic_cast_nonneg n))
  have hweights :
      (harmonic n : ℝ)⁻¹ * (ε / 2) +
        ((harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 (K + 1), ((k + 1 : ℝ))⁻¹ * (ε / 2) +
          (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico (K + 1) n, ((k + 1 : ℝ))⁻¹ * (ε / 2)) =
      ε / 2 := by
    rw [← mul_add, Finset.sum_Ico_consecutive _ (Nat.succ_le_of_lt (Nat.succ_pos K)) hKn,
      ← Finset.sum_mul]
    calc (harmonic n : ℝ)⁻¹ * (ε / 2) +
          (harmonic n : ℝ)⁻¹ * ((∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹) * (ε / 2))
        = ((harmonic n : ℝ)⁻¹ + (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹) *
            (ε / 2) := by ring
      _ = ε / 2 := by rw [harmonicAverage_weights_sum_eq_one hn1, one_mul]
  have hC_bound : (harmonic n : ℝ)⁻¹ * C_head < ε / 2 := by
    have hN₀_lt := hN₀ n ((le_max_left N₀ (K + 1)).trans hnN)
    have h1 : (0 : ℝ) ≤ (harmonic n : ℝ)⁻¹ := inv_nonneg.mpr (harmonic_cast_nonneg n)
    linarith
  linarith [hdist_le, hsum_split, hnone_le, hhead_le, htail_le, hweights]

/-- On a compact metric Borel space, the finite-measure image of `logEmpiricalLimitSet T x` is
contained in the closure of the `ℝ≥0`-convex hull of the finite-measure image of
`empiricalLimitSet T x`. -/
theorem logEmpiricalLimitSet_subset_closedConvexHull_empiricalLimitSet (T : X → X) (x : X) :
    MeasureTheory.ProbabilityMeasure.toFiniteMeasure '' logEmpiricalLimitSet T x ⊆
      closure (convexHull ℝ≥0
        (MeasureTheory.ProbabilityMeasure.toFiniteMeasure '' empiricalLimitSet T x)) := by
  rintro _ ⟨μ, ⟨ns, hns_mono, hns_lim⟩, rfl⟩
  obtain ⟨f, hdense, hf_norm, -⟩ := exists_dense_span_lipschitz_unitBall X
  have hseq_approx : ∀ m : ℕ, ∃ ν : MeasureTheory.ProbabilityMeasure X,
      ν.toFiniteMeasure ∈ convexHull ℝ≥0
        (MeasureTheory.ProbabilityMeasure.toFiniteMeasure '' empiricalLimitSet T x) ∧
      weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure < ((m + 1 : ℝ))⁻¹ := fun m ↦ by
    have hε : 0 < ((m + 1 : ℝ))⁻¹ := by positivity
    obtain ⟨N, -, hN⟩ := exists_convex_approx_logEmpiricalProbMeasure hdense hf_norm T x
      (half_pos hε)
    have hμ_dist := (tendsto_iff_tendsto_weakStarSeqDist_zero hdense hf_norm).mp hns_lim
    obtain ⟨i, hiN, hi_dist⟩ := ((hns_mono.tendsto_atTop.eventually_ge_atTop N).and
      (hμ_dist.eventually (gt_mem_nhds (half_pos hε)))).exists
    obtain ⟨ν, hν_hull, hν_dist⟩ := hN (ns i) hiN
    refine ⟨ν, hν_hull, (weakStarSeqDist_triangle hf_norm _
      (logEmpiricalProbMeasure T x (ns i)).toFiniteMeasure _).trans_lt ?_⟩
    rw [weakStarSeqDist_comm f μ.toFiniteMeasure]
    exact (add_lt_add hi_dist hν_dist).trans_eq (add_halves _)
  choose ν_seq hν_hull hν_dist using hseq_approx
  have hlim_dist : Tendsto (fun m ↦
      weakStarSeqDist f (ν_seq m).toFiniteMeasure μ.toFiniteMeasure) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ weakStarSeqDist_nonneg f _ _)
      (fun m ↦ by rw [weakStarSeqDist_comm]; exact (hν_dist m).le)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim_prob := (tendsto_iff_tendsto_weakStarSeqDist_zero hdense hf_norm).mpr hlim_dist
  exact mem_closure_of_tendsto
    ((MeasureTheory.ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ).comp hlim_prob)
    (Eventually.of_forall hν_hull)

/-- Immediate generic-point inheritance: if `empiricalLimitSet T x = {μ}`, then
`logEmpiricalLimitSet T x = {μ}`. -/
theorem logEmpiricalLimitSet_eq_singleton_of_empiricalLimitSet_eq_singleton (T : X → X) (x : X)
    {μ : MeasureTheory.ProbabilityMeasure X} (h : empiricalLimitSet T x = {μ}) :
    logEmpiricalLimitSet T x = {μ} := by
  have hsub : MeasureTheory.ProbabilityMeasure.toFiniteMeasure '' logEmpiricalLimitSet T x ⊆
      {μ.toFiniteMeasure} := by
    refine (logEmpiricalLimitSet_subset_closedConvexHull_empiricalLimitSet T x).trans ?_
    rw [h, Set.image_singleton, convexHull_singleton, closure_singleton]
  refine Set.Subset.antisymm (fun ν hν ↦ Set.mem_singleton_iff.mpr
    ((MeasureTheory.ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective
      (Set.mem_singleton_iff.mp (hsub ⟨ν, hν, rfl⟩)))) ?_
  obtain ⟨ν, hν⟩ := logEmpiricalLimitSet_nonempty T x
  have hν_eq := (MeasureTheory.ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective
    (Set.mem_singleton_iff.mp (hsub ⟨ν, hν, rfl⟩))
  exact Set.singleton_subset_iff.mpr (hν_eq ▸ hν)

end ClosedConvexHull

end Papers.arxiv_2502_04610

end

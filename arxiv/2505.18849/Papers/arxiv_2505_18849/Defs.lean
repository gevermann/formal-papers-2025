module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aly Bouke, "Fractal Attractors in
   Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional
   Properties", arXiv:2505.18849 (v1), https://arxiv.org/abs/2505.18849v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.RandomIteration
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Definitions and Theoretical Framework for Random Nonlinear Iterated Function Systems

This module formalizes the foundational objects and assumptions of Random Nonlinear Iterated
Function Systems (RNIFS) from Section 2 and Section 3.1 of Mohamed Aly Bouke,
*Fractal Attractors in Random Nonlinear Iterated Function Systems: Existence, Stability, and
Dimensional Properties* (`arXiv:2505.18849v1`):

1. **RNIFS structure and trajectories**: `RNIFS` bundles a finite family of continuous self-maps
   $\mathcal{F} = \{f_i\}_{i \in \iota}$ on a topological space $X$ together with strictly
   positive probability weights $p_i > 0$ summing to $1$. `RNIFS.orbit` defines the random
   trajectory $x_{n+1} = f_{\omega_n}(x_n)$ driven by symbol sequences $\omega : \mathbb{N} \to
   \iota$ distributed under the product law `RNIFS.pathMeasure`.
2. **Contractivity, smoothness, and Lyapunov conditions**: `IsContractiveRNIFSWith` and
   `IsContractiveRNIFS` formalize Assumption (A1); `IsSmoothRNIFS` formalizes Assumption (A2)
   ($C^1$ regularity); `IsContractiveOnAverageRNIFSWith` formalizes average contractivity; and
   `IsLogDerivativeContractiveAt` formalizes the expected log-derivative condition
   $\mathbb{E}[\log \|Df_\omega(x)\|] < 0$.
3. **Hutchinson operator, invariant measures, and attractors**: `RNIFS.hutchinsonOp` defines
   $W(\mu) = \sum_{i} p_i \cdot (f_i \# \mu)$ on `MeasureTheory.ProbabilityMeasure X`,
   `RNIFS.wassersteinOp` lifts $W$ to `TauCeti.WassersteinSpace 1 X`, `RNIFS.IsInvariantMeasure`
   captures $W(\mu^*) = \mu^*$, `RNIFS.attractor` defines $\mathrm{supp}(\mu^*)$, and
   `similarityDimRatio` encodes the entropy--Lyapunov ratio.

## Main declarations

- `Papers.arxiv_2505_18849.RNIFS`: finite random nonlinear iterated function system.
- `Papers.arxiv_2505_18849.RNIFS.orbit`: trajectory recursion $x_{n+1} = f_{\omega_n}(x_n)$.
- `Papers.arxiv_2505_18849.RNIFS.probMeasure`, `Papers.arxiv_2505_18849.RNIFS.pathMeasure`:
  discrete selection law $\mathbb{P}$ and i.i.d. path law $\mathbb{P}^{\otimes \mathbb{N}}$.
- `Papers.arxiv_2505_18849.IsContractiveRNIFSWith`,
  `Papers.arxiv_2505_18849.IsContractiveRNIFS`,
  `Papers.arxiv_2505_18849.IsSmoothRNIFS`,
  `Papers.arxiv_2505_18849.IsContractiveOnAverageRNIFSWith`,
  `Papers.arxiv_2505_18849.IsLogDerivativeContractiveAt`: metric and differential hypotheses.
- `Papers.arxiv_2505_18849.RNIFS.hutchinsonOp`, `Papers.arxiv_2505_18849.RNIFS.wassersteinOp`,
  `Papers.arxiv_2505_18849.RNIFS.IsInvariantMeasure`,
  `Papers.arxiv_2505_18849.RNIFS.attractor`,
  `Papers.arxiv_2505_18849.similarityDimRatio`: Hutchinson operator, invariant measure,
  attractor support, and dimension ratio.

## Source correspondence

- `sec:theory`, `subsec:rnifs_definition`, `eq:rnifs_sequence`: `RNIFS`, `RNIFS.orbit`,
  `RNIFS.probMeasure`, `RNIFS.pathMeasure`.
- `subsec:assumptions`, `eq:contraction`: `IsContractiveRNIFSWith`, `IsContractiveRNIFS`,
  `IsSmoothRNIFS`, `IsContractiveOnAverageRNIFSWith`.
- `subsec:attractor`, `eq:hutchinson_operator`, `eq:invariant_measure`, `eq:hutchinson_operator2`:
  `RNIFS.hutchinsonOp`, `RNIFS.hutchinsonOp_eq_iifsMarkovOp`, `RNIFS.wassersteinOp`,
  `RNIFS.IsInvariantMeasure`, `RNIFS.attractor`.
- `subsec:stability`, `eq:lyapunov`: `IsLogDerivativeContractiveAt`.
- `subsec:dimension`, `eq:hausdorff_bound`: `similarityDimRatio`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and `Errata.lean` for
analysis of `eq:hausdorff_bound` and `thm:stability`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2505_18849

section CoreDefinitions

/-- A Random Nonlinear Iterated Function System (RNIFS) on a topological space $X$ indexed by a
finite type $\iota$: a family of continuous maps $f_i : X \to X$ paired with strictly positive
probability weights $p_i > 0$ satisfying $\sum_{i \in \iota} p_i = 1$. -/
@[ext]
structure RNIFS (ι : Type*) [Fintype ι] (X : Type*) [TopologicalSpace X] where
  /-- The family of maps $f_i : X \to X$. -/
  maps : ι → X → X
  /-- The discrete selection probabilities $p_i$. -/
  weights : ι → ℝ
  /-- Continuity of each map $f_i$. -/
  continuous_maps : ∀ i : ι, Continuous (maps i)
  /-- Positivity $p_i > 0$ of each selection weight. -/
  weights_pos : ∀ i : ι, 0 < weights i
  /-- Normalization $\sum_{i \in \iota} p_i = 1$. -/
  sum_weights : ∑ i : ι, weights i = 1

namespace RNIFS

variable {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]

/-- Every selection weight of an RNIFS is nonnegative. -/
lemma weights_nonneg (sys : RNIFS ι X) (i : ι) : 0 ≤ sys.weights i :=
  (sys.weights_pos i).le

/-- Every selection weight of an RNIFS is at most $1$. -/
lemma weights_le_one (sys : RNIFS ι X) (i : ι) : sys.weights i ≤ 1 := by
  calc sys.weights i
      ≤ ∑ j : ι, sys.weights j :=
        Finset.single_le_sum (fun j _ ↦ sys.weights_nonneg j) (Finset.mem_univ i)
    _ = 1 := sys.sum_weights

/-- The index type of an RNIFS is nonempty, since strictly positive weights sum to $1$. -/
lemma nonempty_index (sys : RNIFS ι X) : Nonempty ι := by
  by_contra h
  have hempty : IsEmpty ι := not_nonempty_iff.mp h
  have hsum : ∑ i : ι, sys.weights i = 0 := Finset.sum_eq_zero fun i _ ↦ (hempty.false i).elim
  linarith [sys.sum_weights]

/-- When there are at least two branches, every selection weight is strictly less than $1$. -/
lemma weights_lt_one (sys : RNIFS ι X) (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    sys.weights i < 1 := by
  obtain ⟨j, hj⟩ : ∃ j : ι, j ≠ i := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
      rw [hall a, hall b]
    omega
  have hle : sys.weights i + sys.weights j ≤ ∑ k : ι, sys.weights k :=
    Finset.add_le_sum (fun k _ ↦ sys.weights_nonneg k)
      (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
  linarith [sys.weights_pos j, sys.sum_weights]

/-- Trajectory of an RNIFS starting from $x_0 \in X$ along a symbol sequence
$\omega : \mathbb{N} \to \iota$, defined recursively by $x_0 = x_0$ and
$x_{n+1} = f_{\omega_n}(x_n)$. -/
def orbit (sys : RNIFS ι X) (ω : ℕ → ι) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => sys.maps (ω n) (orbit sys ω x₀ n)

/-- Definitional equation for `RNIFS.orbit`. -/
lemma orbit_def (sys : RNIFS ι X) (ω : ℕ → ι) (x₀ : X) :
    orbit sys ω x₀ = Nat.rec x₀ (fun n ih ↦ sys.maps (ω n) ih) := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [orbit, ih]

/-- At time $0$, `RNIFS.orbit` equals the initial state $x_0$. -/
@[simp, grind =]
lemma orbit_zero (sys : RNIFS ι X) (ω : ℕ → ι) (x₀ : X) :
    orbit sys ω x₀ 0 = x₀ := rfl

/-- At time $n + 1$, `RNIFS.orbit` applies $f_{\omega_n}$ to the state at time $n$. -/
@[simp, grind =]
lemma orbit_succ (sys : RNIFS ι X) (ω : ℕ → ι) (x₀ : X) (n : ℕ) :
    orbit sys ω x₀ (n + 1) = sys.maps (ω n) (orbit sys ω x₀ n) := rfl

/-- Joint continuity of $(\iota \times X) \to X$ for `Function.uncurry sys.maps` when $\iota$ has
the discrete topology. -/
theorem continuous_uncurry_maps [TopologicalSpace ι] [DiscreteTopology ι] (sys : RNIFS ι X) :
    Continuous (Function.uncurry sys.maps) :=
  continuous_iff_continuousAt.2 fun ⟨i, _⟩ ↦
    continuousAt_prod_of_discrete_left.2 (sys.continuous_maps i).continuousAt

/-- Joint continuity of $(\omega, x_0) \mapsto x_n(\omega, x_0)$ on
$(\mathbb{N} \to \iota) \times X$ when $\iota$ carries the discrete topology. -/
theorem continuous_orbit [TopologicalSpace ι] [DiscreteTopology ι]
    (sys : RNIFS ι X) (n : ℕ) :
    Continuous (fun q : (ℕ → ι) × X ↦ orbit sys q.1 q.2 n) := by
  have huncurry : Continuous (Function.uncurry sys.maps) := sys.continuous_uncurry_maps
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have heval : Continuous (fun q : (ℕ → ι) × X ↦ q.1 n) :=
      (continuous_apply n).comp continuous_fst
    exact huncurry.comp (heval.prodMk ih)

/-- The discrete selection probability measure $\mathbb{P} = \sum_{i \in \iota} p_i \delta_i$
on $\iota$. -/
noncomputable def probMeasure [MeasurableSpace ι]
    (sys : RNIFS ι X) : ProbabilityMeasure ι :=
  ⟨∑ i : ι, ENNReal.ofReal (sys.weights i) • Measure.dirac i, by
    refine ⟨?_⟩
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sys.weights_nonneg i), sys.sum_weights,
      ENNReal.ofReal_one]⟩

/-- Definitional equality for `RNIFS.probMeasure`. -/
lemma probMeasure_def [MeasurableSpace ι] (sys : RNIFS ι X) :
    (sys.probMeasure : Measure ι) =
      ∑ i : ι, ENNReal.ofReal (sys.weights i) • Measure.dirac i := rfl

/-- Underlying measure of `RNIFS.probMeasure`. -/
@[simp, grind =]
lemma coe_probMeasure [MeasurableSpace ι] (sys : RNIFS ι X) :
    (sys.probMeasure : Measure ι) =
      ∑ i : ι, ENNReal.ofReal (sys.weights i) • Measure.dirac i := rfl

/-- Singleton mass under `RNIFS.probMeasure`. -/
lemma probMeasure_singleton [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (sys : RNIFS ι X) (i : ι) :
    (sys.probMeasure : Measure ι) {i} = ENNReal.ofReal (sys.weights i) := by
  rw [coe_probMeasure, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Set.mem_singleton_iff, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Bochner integral against `RNIFS.probMeasure` is the weighted finite sum. -/
theorem integral_probMeasure [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (sys : RNIFS ι X) (g : ι → E) :
    ∫ i, g i ∂(sys.probMeasure : Measure ι) = ∑ i : ι, sys.weights i • g i := by
  have hint : ∀ i : ι, Integrable g (ENNReal.ofReal (sys.weights i) • Measure.dirac i) :=
    fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [coe_probMeasure, ← Measure.sum_fintype,
    integral_sum_measure (integrable_sum_measure_iff.2 ⟨hint, Summable.of_finite⟩), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sys.weights_nonneg i)]

/-- The i.i.d. product law $\mathbb{P}^{\otimes \mathbb{N}}$ on symbol sequences
$\omega : \mathbb{N} \to \iota$. -/
noncomputable def pathMeasure [MeasurableSpace ι]
    (sys : RNIFS ι X) : Measure (ℕ → ι) :=
  Measure.infinitePi (fun _ : ℕ ↦ (sys.probMeasure : Measure ι))

/-- Definitional equality for `RNIFS.pathMeasure`. -/
lemma pathMeasure_def [MeasurableSpace ι] (sys : RNIFS ι X) :
    sys.pathMeasure = Measure.infinitePi (fun _ : ℕ ↦ (sys.probMeasure : Measure ι)) := rfl

/-- `RNIFS.pathMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePathMeasure [MeasurableSpace ι]
    (sys : RNIFS ι X) : IsProbabilityMeasure sys.pathMeasure := by
  rw [pathMeasure_def]
  infer_instance

end RNIFS

section Assumptions

variable {ι : Type*} [Fintype ι]

/-- Assumption (A1) with explicit contraction constants $s_i \in (0, 1)$: each map $f_i$
satisfies $d(f_i(x), f_i(y)) \le s_i d(x, y)$ for all $x, y \in X$. -/
def IsContractiveRNIFSWith {X : Type*} [MetricSpace X]
    (s : ι → ℝ) (sys : RNIFS ι X) : Prop :=
  (∀ i : ι, 0 < s i ∧ s i < 1) ∧
    ∀ (i : ι) (x y : X), dist (sys.maps i x) (sys.maps i y) ≤ s i * dist x y

/-- Definitional equality for `IsContractiveRNIFSWith`. -/
lemma isContractiveRNIFSWith_def {X : Type*} [MetricSpace X]
    (s : ι → ℝ) (sys : RNIFS ι X) :
    IsContractiveRNIFSWith s sys =
      ((∀ i : ι, 0 < s i ∧ s i < 1) ∧
        ∀ (i : ι) (x y : X), dist (sys.maps i x) (sys.maps i y) ≤ s i * dist x y) := rfl

/-- Simp characterization of `IsContractiveRNIFSWith`. -/
@[simp, grind =]
lemma isContractiveRNIFSWith_iff {X : Type*} [MetricSpace X]
    {s : ι → ℝ} {sys : RNIFS ι X} :
    IsContractiveRNIFSWith s sys ↔
      (∀ i : ι, 0 < s i ∧ s i < 1) ∧
        ∀ (i : ι) (x y : X), dist (sys.maps i x) (sys.maps i y) ≤ s i * dist x y :=
  Iff.rfl

/-- Each branch map of a contractive RNIFS is `LipschitzWith ⟨s i, ...⟩`. -/
lemma IsContractiveRNIFSWith.lipschitzWith {X : Type*} [MetricSpace X]
    {s : ι → ℝ} {sys : RNIFS ι X} (h : IsContractiveRNIFSWith s sys) (i : ι) :
    LipschitzWith ⟨s i, (h.1 i).1.le⟩ (sys.maps i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ h.2 i x y

/-- The weighted contraction factor $s = \sum_{i \in \iota} p_i s_i$ lies in $(0, 1)$. -/
theorem IsContractiveRNIFSWith.weighted_sum_bounds {X : Type*} [MetricSpace X]
    {s : ι → ℝ} {sys : RNIFS ι X} (h : IsContractiveRNIFSWith s sys) :
    0 < ∑ i : ι, sys.weights i * s i ∧ ∑ i : ι, sys.weights i * s i < 1 := by
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr sys.nonempty_index
  refine ⟨?_, ?_⟩
  · exact Finset.sum_pos (fun i _ ↦ mul_pos (sys.weights_pos i) (h.1 i).1) hne
  · calc ∑ i : ι, sys.weights i * s i
        < ∑ i : ι, sys.weights i * 1 :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
            mul_lt_mul_of_pos_left (h.1 i).2 (sys.weights_pos i)
      _ = 1 := by simp [sys.sum_weights]

/-- Assumption (A1): existence of branchwise contraction constants $0 < s_i < 1$. -/
def IsContractiveRNIFS {X : Type*} [MetricSpace X] (sys : RNIFS ι X) : Prop :=
  ∃ s : ι → ℝ, IsContractiveRNIFSWith s sys

/-- Definitional equality for `IsContractiveRNIFS`. -/
lemma isContractiveRNIFS_def {X : Type*} [MetricSpace X] (sys : RNIFS ι X) :
    IsContractiveRNIFS sys = ∃ s : ι → ℝ, IsContractiveRNIFSWith s sys := rfl

/-- Simp characterization of `IsContractiveRNIFS`. -/
@[simp, grind =]
lemma isContractiveRNIFS_iff {X : Type*} [MetricSpace X] {sys : RNIFS ι X} :
    IsContractiveRNIFS sys ↔ ∃ s : ι → ℝ, IsContractiveRNIFSWith s sys := Iff.rfl

/-- Average contractivity with branch Lipschitz constants $s_i \ge 0$ satisfying
$\sum_{i \in \iota} p_i s_i < 1$. -/
def IsContractiveOnAverageRNIFSWith {X : Type*} [MetricSpace X]
    (s : ι → ℝ) (sys : RNIFS ι X) : Prop :=
  (∀ i : ι, 0 ≤ s i) ∧
    (∀ (i : ι) (x y : X), dist (sys.maps i x) (sys.maps i y) ≤ s i * dist x y) ∧
    ∑ i : ι, sys.weights i * s i < 1

/-- Definitional equality for `IsContractiveOnAverageRNIFSWith`. -/
lemma isContractiveOnAverageRNIFSWith_def {X : Type*} [MetricSpace X]
    (s : ι → ℝ) (sys : RNIFS ι X) :
    IsContractiveOnAverageRNIFSWith s sys =
      ((∀ i : ι, 0 ≤ s i) ∧
        (∀ (i : ι) (x y : X), dist (sys.maps i x) (sys.maps i y) ≤ s i * dist x y) ∧
        ∑ i : ι, sys.weights i * s i < 1) := rfl

/-- Simp characterization of `IsContractiveOnAverageRNIFSWith`. -/
@[simp, grind =]
lemma isContractiveOnAverageRNIFSWith_iff {X : Type*} [MetricSpace X]
    {s : ι → ℝ} {sys : RNIFS ι X} :
    IsContractiveOnAverageRNIFSWith s sys ↔
      (∀ i : ι, 0 ≤ s i) ∧
        (∀ (i : ι) (x y : X), dist (sys.maps i x) (sys.maps i y) ≤ s i * dist x y) ∧
        ∑ i : ι, sys.weights i * s i < 1 :=
  Iff.rfl

/-- Branchwise contractivity implies average contractivity. -/
theorem IsContractiveRNIFSWith.isContractiveOnAverage {X : Type*} [MetricSpace X]
    {s : ι → ℝ} {sys : RNIFS ι X} (h : IsContractiveRNIFSWith s sys) :
    IsContractiveOnAverageRNIFSWith s sys :=
  ⟨fun i ↦ (h.1 i).1.le, h.2, h.weighted_sum_bounds.2⟩

/-- Assumption (A2): each map $f_i$ is continuously differentiable ($C^1$) on a normed space $E$. -/
def IsSmoothRNIFS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sys : RNIFS ι E) : Prop :=
  ∀ i : ι, ContDiff ℝ 1 (sys.maps i)

/-- Definitional equality for `IsSmoothRNIFS`. -/
lemma isSmoothRNIFS_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sys : RNIFS ι E) :
    IsSmoothRNIFS sys = ∀ i : ι, ContDiff ℝ 1 (sys.maps i) := rfl

/-- Simp characterization of `IsSmoothRNIFS`. -/
@[simp, grind =]
lemma isSmoothRNIFS_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {sys : RNIFS ι E} :
    IsSmoothRNIFS sys ↔ ∀ i : ι, ContDiff ℝ 1 (sys.maps i) := Iff.rfl

/-- Pointwise Lyapunov-type negative expected log-derivative condition
$\mathbb{E}[\log \|Df_\omega(x)\|] = \sum_{i \in \iota} p_i \log \|Df_i(x)\| < 0$ at $x \in E$. -/
def IsLogDerivativeContractiveAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sys : RNIFS ι E) (x : E) : Prop :=
  ∑ i : ι, sys.weights i * Real.log ‖fderiv ℝ (sys.maps i) x‖ < 0

/-- Definitional equality for `IsLogDerivativeContractiveAt`. -/
lemma isLogDerivativeContractiveAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sys : RNIFS ι E) (x : E) :
    IsLogDerivativeContractiveAt sys x =
      (∑ i : ι, sys.weights i * Real.log ‖fderiv ℝ (sys.maps i) x‖ < 0) := rfl

/-- Simp characterization of `IsLogDerivativeContractiveAt`. -/
@[simp, grind =]
lemma isLogDerivativeContractiveAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {sys : RNIFS ι E} {x : E} :
    IsLogDerivativeContractiveAt sys x ↔
      ∑ i : ι, sys.weights i * Real.log ‖fderiv ℝ (sys.maps i) x‖ < 0 := Iff.rfl

end Assumptions

namespace RNIFS

variable {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The Hutchinson operator $W(\mu) = \sum_{i \in \iota} p_i \cdot (f_i \# \mu)$ acting on
Borel probability measures $\mu \in \mathcal{P}(X)$. -/
noncomputable def hutchinsonOp [BorelSpace X] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ i : ι, ENNReal.ofReal (sys.weights i) • (μ : Measure X).map (sys.maps i), by
    refine ⟨?_⟩
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul]
    have hmap : ∀ i : ι, ((μ : Measure X).map (sys.maps i)) Set.univ = 1 := fun i ↦ by
      rw [Measure.map_apply (sys.continuous_maps i).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    simp_rw [hmap, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sys.weights_nonneg i), sys.sum_weights,
      ENNReal.ofReal_one]⟩

/-- Definitional equality for `RNIFS.hutchinsonOp`. -/
lemma hutchinsonOp_def [BorelSpace X] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) :
    (sys.hutchinsonOp μ : Measure X) =
      ∑ i : ι, ENNReal.ofReal (sys.weights i) • (μ : Measure X).map (sys.maps i) := rfl

/-- Underlying measure of `RNIFS.hutchinsonOp`. -/
@[simp, grind =]
lemma coe_hutchinsonOp [BorelSpace X] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) :
    (sys.hutchinsonOp μ : Measure X) =
      ∑ i : ι, ENNReal.ofReal (sys.weights i) • (μ : Measure X).map (sys.maps i) := rfl

/-- Evaluation of $W(\mu)$ on any measurable set $A \subseteq X$:
$(W\mu)(A) = \sum_{i \in \iota} p_i \cdot \mu(f_i^{-1}(A))$. -/
theorem hutchinsonOp_apply_of_measurableSet [BorelSpace X] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
    (sys.hutchinsonOp μ : Measure X) A =
      ∑ i : ι, ENNReal.ofReal (sys.weights i) * (μ : Measure X) (sys.maps i ⁻¹' A) := by
  rw [coe_hutchinsonOp, ← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (sys.continuous_maps i).measurable hA]

/-- Integration against $W(\mu)$ on a compact Borel space $X$:
$\int_X g\,d(W\mu) = \sum_{i \in \iota} p_i \int_X g(f_i(x))\,d\mu(x)$. -/
theorem integral_hutchinsonOp_of_continuous [CompactSpace X] [BorelSpace X] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) {g : X → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(sys.hutchinsonOp μ : Measure X) =
      ∑ i : ι, sys.weights i * ∫ x, g (sys.maps i x) ∂(μ : Measure X) := by
  let gb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  have hint_g : ∀ i : ι, Integrable g ((μ : Measure X).map (sys.maps i)) := fun i ↦
    .of_bound hg.measurable.aestronglyMeasurable ‖gb‖
      (ae_of_all _ fun x ↦ gb.norm_coe_le_norm x)
  have hint : ∀ i : ι,
      Integrable g (ENNReal.ofReal (sys.weights i) • (μ : Measure X).map (sys.maps i)) :=
    fun i ↦ (hint_g i).smul_measure ENNReal.ofReal_ne_top
  rw [coe_hutchinsonOp, ← Measure.sum_fintype,
    integral_sum_measure (integrable_sum_measure_iff.2 ⟨hint, Summable.of_finite⟩), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sys.weights_nonneg i), smul_eq_mul,
    integral_map (sys.continuous_maps i).measurable.aemeasurable
      hg.measurable.aestronglyMeasurable]

/-- Bridge connecting `RNIFS.hutchinsonOp` to `Dynamics.iifsMarkovOp` when $\iota$ has discrete
topology and Borel measurable structure. -/
theorem hutchinsonOp_eq_iifsMarkovOp [BorelSpace X] [TopologicalSpace ι]
    [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) :
    sys.hutchinsonOp μ =
      Dynamics.iifsMarkovOp sys.maps sys.continuous_uncurry_maps.measurable
        sys.probMeasure μ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  have huncurry : Measurable (Function.uncurry sys.maps) :=
    sys.continuous_uncurry_maps.measurable
  rw [hutchinsonOp_apply_of_measurableSet sys μ hA, Dynamics.coe_iifsMarkovOp,
    Measure.map_apply huncurry hA, Measure.prod_apply (huncurry hA), coe_probMeasure,
    ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

/-- Invariance of a probability measure $\mu^*$ under the Hutchinson operator:
$W(\mu^*) = \mu^*$. -/
def IsInvariantMeasure [BorelSpace X] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) : Prop :=
  sys.hutchinsonOp μ = μ

/-- Definitional equality for `RNIFS.IsInvariantMeasure`. -/
lemma isInvariantMeasure_def [BorelSpace X] (sys : RNIFS ι X)
    (μ : ProbabilityMeasure X) :
    sys.IsInvariantMeasure μ = (sys.hutchinsonOp μ = μ) := rfl

/-- Simp characterization of `RNIFS.IsInvariantMeasure`. -/
@[simp, grind =]
lemma isInvariantMeasure_iff [BorelSpace X] (sys : RNIFS ι X)
    {μ : ProbabilityMeasure X} :
    sys.IsInvariantMeasure μ ↔ sys.hutchinsonOp μ = μ := Iff.rfl

/-- The statistical attractor associated with an invariant measure $\mu^*$ is its topological
support $\mathrm{supp}(\mu^*)$. -/
def attractor (μ : ProbabilityMeasure X) : Set X :=
  (μ : Measure X).support

/-- Definitional equality for `RNIFS.attractor`. -/
lemma attractor_def (μ : ProbabilityMeasure X) :
    attractor μ = (μ : Measure X).support := rfl

/-- Membership in `RNIFS.attractor` characterizes points whose every open neighborhood has
positive $\mu$-measure. -/
theorem mem_attractor_iff (μ : ProbabilityMeasure X) (x : X) :
    x ∈ attractor μ ↔ ∀ U : Set X, x ∈ U → IsOpen U → 0 < (μ : Measure X) U := by
  rw [attractor_def, Measure.support_eq_forall_isOpen]
  rfl

/-- `RNIFS.attractor` is a closed subset of $X$. -/
theorem isClosed_attractor (μ : ProbabilityMeasure X) : IsClosed (attractor μ) :=
  Measure.isClosed_support

/-- On a compact space $X$, `RNIFS.attractor` is compact. -/
theorem isCompact_attractor [CompactSpace X] (μ : ProbabilityMeasure X) :
    IsCompact (attractor μ) :=
  (isClosed_attractor μ).isCompact

/-- On a second-countable topological space $X$, `RNIFS.attractor` is nonempty. -/
theorem nonempty_attractor [SecondCountableTopology X] (μ : ProbabilityMeasure X) :
    (attractor μ).Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)

/-- The Hutchinson operator lifted to the $1$-Wasserstein space `TauCeti.WassersteinSpace 1 X`
on a compact metric Borel space $X$. -/
noncomputable def wassersteinOp {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (sys : RNIFS ι Y)
    (μ : TauCeti.WassersteinSpace 1 Y) : TauCeti.WassersteinSpace 1 Y :=
  Dynamics.equivWassersteinOneOfCompact Y
    (sys.hutchinsonOp ((Dynamics.equivWassersteinOneOfCompact Y).symm μ))

/-- Definitional equality for `RNIFS.wassersteinOp`. -/
lemma wassersteinOp_def {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (sys : RNIFS ι Y)
    (μ : TauCeti.WassersteinSpace 1 Y) :
    sys.wassersteinOp μ = Dynamics.equivWassersteinOneOfCompact Y
      (sys.hutchinsonOp ((Dynamics.equivWassersteinOneOfCompact Y).symm μ)) := rfl

/-- Underlying probability measure of `RNIFS.wassersteinOp`. -/
@[simp, grind =]
lemma coe_wassersteinOp {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (sys : RNIFS ι Y)
    (μ : TauCeti.WassersteinSpace 1 Y) :
    (sys.wassersteinOp μ : ProbabilityMeasure Y) = sys.hutchinsonOp (μ : ProbabilityMeasure Y) :=
  Dynamics.coe_equivWassersteinOneOfCompact _

/-- Equivariance of `RNIFS.wassersteinOp` with `Dynamics.equivWassersteinOneOfCompact`. -/
@[simp, grind =]
lemma wassersteinOp_equiv {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (sys : RNIFS ι Y) (μ : ProbabilityMeasure Y) :
    sys.wassersteinOp (Dynamics.equivWassersteinOneOfCompact Y μ) =
      Dynamics.equivWassersteinOneOfCompact Y (sys.hutchinsonOp μ) := by
  simp [wassersteinOp_def]

end RNIFS

section DimensionRatio

/-- The entropy--Lyapunov ratio $(\sum_{i \in \iota} p_i \log s_i) / (\sum_{i \in \iota} p_i
\log p_i)$ appearing in the dimensional scaling discussion of Section 2.5. -/
noncomputable def similarityDimRatio {ι : Type*} [Fintype ι] (p s : ι → ℝ) : ℝ :=
  (∑ i : ι, p i * Real.log (s i)) / (∑ i : ι, p i * Real.log (p i))

/-- Definitional equality for `similarityDimRatio`. -/
lemma similarityDimRatio_def {ι : Type*} [Fintype ι] (p s : ι → ℝ) :
    similarityDimRatio p s =
      (∑ i : ι, p i * Real.log (s i)) / (∑ i : ι, p i * Real.log (p i)) := rfl

end DimensionRatio

end CoreDefinitions

end Papers.arxiv_2505_18849

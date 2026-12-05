module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ConformalIFS.Basic
public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Infsep
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Core Definitions for Generalized Inhomogeneous Bi-Lipschitz Iterated Function Systems

This module formalizes the foundational definitions and basic properties from Sections 1 and 2 of
Shivam Dubey, Mrinal Kanti Roychowdhury, and Saurabh Verma,
*"Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated function system"*
(`arXiv:2503.11105v2`):

* Equation (1): The $n$th quantization error $V_{n,r}(\mu)$ of order $r > 0$ for a
  Borel probability measure $\mu$, together with optimal sets of $n$-means (`IsOptimalNMeans`).
* Equation (2): The lower, upper, and exact quantization dimensions
  $\underline{D}_r(\mu)$, $\overline{D}_r(\mu)$, and $D_r(\mu)$ of order $r$, as well as the
  $\kappa$-dimensional lower and upper quantization coefficients.
* Equations (3)–(4): Inhomogeneous attractors
  $K = \bigcup_{i=1}^N f_i(K) \cup C$, condensation systems $(\{f_i\}_{i=1}^N, (p_i)_{i=0}^N, \nu)$,
  condensation measures $\mu = \sum_{i=1}^N p_i \mu \circ f_i^{-1} + p_0 \nu$, the condensation
  strong separation condition (`SatisfiesCondensationSSC`), and the condensation open set condition
  (`SatisfiesCondensationOSC`).
* Equations (5)–(7): Bi-Lipschitz iterated
  function systems (`IsBiLipschitzIFS`), Remark 1.2 (self-similar reduction, affine bi-Lipschitz
  bounds, and conformal bounded distortion `remark1_2_conformal_dist_bounds` on the canonical
  `Dynamics.IsConformalIFS` carrier), bounded distortion measures on symbolic code spaces
  (`IsBoundedDistortionCodeMeasure`), and Remark 1.5 (`\label{Duby1}`, Bernoulli product measures
  as the $L = 1$ special case).
* Section 2 symbolic space operations and Voronoi regions: prefix ordering, incomparability, finite
  maximal antichains (`IsFiniteMaxAntichain`), extension sets $\mathcal{E}_\omega(n)$ and
  $\mathcal{E}_\omega^*$, minimum and maximum lengths $m_\Gamma$ and $M_\Gamma$, antichain stem sets
  $\Delta_\Gamma(\omega)$ and $\Delta_\Gamma^*$, and Voronoi regions and Voronoi diagrams
  (`voronoiRegion`, `voronoiDiagram`) on the canonical `Metric.voronoiCell` carrier.

## Main declarations

* `Papers.arxiv_2503_11105.quantizationDistortion`
* `Papers.arxiv_2503_11105.quantizationError`
* `Papers.arxiv_2503_11105.IsOptimalNMeans`
* `Papers.arxiv_2503_11105.lowerQuantizationDim`
* `Papers.arxiv_2503_11105.upperQuantizationDim`
* `Papers.arxiv_2503_11105.HasQuantizationDim`
* `Papers.arxiv_2503_11105.quantizationDim`
* `Papers.arxiv_2503_11105.lowerQuantizationCoeff`
* `Papers.arxiv_2503_11105.upperQuantizationCoeff`
* `Papers.arxiv_2503_11105.IsBiLipschitzIFS`
* `Papers.arxiv_2503_11105.remark1_2_conformal_dist_bounds`
* `Papers.arxiv_2503_11105.IsInhomogeneousAttractor`
* `Papers.arxiv_2503_11105.IsCondensationWeights`
* `Papers.arxiv_2503_11105.IsCondensationMeasure`
* `Papers.arxiv_2503_11105.SatisfiesCondensationSSC`
* `Papers.arxiv_2503_11105.SatisfiesCondensationOSC`
* `Papers.arxiv_2503_11105.IsBoundedDistortionCodeMeasure`
* `Papers.arxiv_2503_11105.IsFiniteMaxAntichain`
* `Papers.arxiv_2503_11105.voronoiRegion`
* `Papers.arxiv_2503_11105.voronoiDiagram`
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics

variable {X : Type*} {ι κ : Type*}

/-! ### 1. Quantization Error, Optimal $n$-Means, Dimension, and Coefficients -/

/-- The distortion error $\int \rho(x, A)^r \, d\mu(x)$ of a subset $A \subseteq X$ of order $r$
with respect to a measure $\mu$ on $X$. -/
noncomputable def quantizationDistortion [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (A : Set X) : ℝ :=
  ∫ x, (Metric.infDist x A) ^ r ∂μ

theorem quantizationDistortion_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (A : Set X) :
    quantizationDistortion μ r A = ∫ x, (Metric.infDist x A) ^ r ∂μ := by rfl

@[simp]
theorem quantizationDistortion_nonneg [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (A : Set X) :
    0 ≤ quantizationDistortion μ r A := by
  unfold quantizationDistortion
  exact integral_nonneg fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r

/-- The set of candidate distortion values
$\{\int \rho(x, A)^r \, d\mu(x) : A \subseteq X, \, 1 \le \mathrm{card}(A) \le n\}$
appearing in Equation (1). -/
def quantizationErrorSet [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) : Set ℝ :=
  {v : ℝ | ∃ A : Finset X, A.Nonempty ∧ A.card ≤ n ∧
    v = quantizationDistortion μ r (A : Set X)}

theorem quantizationErrorSet_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) :
    quantizationErrorSet μ r n =
      {v : ℝ | ∃ A : Finset X, A.Nonempty ∧ A.card ≤ n ∧
        v = quantizationDistortion μ r (A : Set X)} := by rfl

@[simp]
theorem mem_quantizationErrorSet_iff [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r : ℝ} {n : ℕ} {v : ℝ} :
    v ∈ quantizationErrorSet μ r n ↔
      ∃ A : Finset X, A.Nonempty ∧ A.card ≤ n ∧
        v = quantizationDistortion μ r (A : Set X) := by rfl

theorem bddBelow_quantizationErrorSet [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) :
    BddBelow (quantizationErrorSet μ r n) := by
  refine ⟨0, ?_⟩
  rintro v ⟨A, -, -, rfl⟩
  exact quantizationDistortion_nonneg μ r (A : Set X)

theorem nonempty_quantizationErrorSet [PseudoMetricSpace X] [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (quantizationErrorSet μ r n).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨quantizationDistortion μ r ({x₀} : Set X), {x₀}, Finset.singleton_nonempty x₀, ?_, ?_⟩
  · simpa using hn
  · simp

/-- Equation (1): The $n$th quantization error $V_{n,r}(\mu)$ of order $r$ for a
measure $\mu$, defined as
$\inf \{\int \rho(x, A)^r \, d\mu(x) : A \subseteq X, \, 1 \le \mathrm{card}(A) \le n\}$. -/
noncomputable def quantizationError [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) : ℝ :=
  sInf (quantizationErrorSet μ r n)

theorem quantizationError_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) :
    quantizationError μ r n = sInf (quantizationErrorSet μ r n) := by rfl

@[simp]
theorem quantizationError_nonneg [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) :
    0 ≤ quantizationError μ r n := by
  unfold quantizationError
  refine Real.sInf_nonneg ?_
  rintro v ⟨A, -, -, rfl⟩
  exact quantizationDistortion_nonneg μ r (A : Set X)

theorem quantizationError_le_of_finset [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) {n : ℕ} {A : Finset X} (hA : A.Nonempty) (hcard : A.card ≤ n) :
    quantizationError μ r n ≤ quantizationDistortion μ r (A : Set X) :=
  csInf_le (bddBelow_quantizationErrorSet μ r n) ⟨A, hA, hcard, rfl⟩

theorem le_quantizationError_iff [PseudoMetricSpace X] [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} {r : ℝ} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} :
    c ≤ quantizationError μ r n ↔
      ∀ A : Finset X, A.Nonempty → A.card ≤ n →
        c ≤ quantizationDistortion μ r (A : Set X) := by
  unfold quantizationError
  rw [le_csInf_iff (bddBelow_quantizationErrorSet μ r n) (nonempty_quantizationErrorSet μ r hn)]
  constructor
  · intro h A hA hcard
    exact h _ ⟨A, hA, hcard, rfl⟩
  · rintro h v ⟨A, hA, hcard, rfl⟩
    exact h A hA hcard

theorem quantizationError_antitone [PseudoMetricSpace X] [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) (r : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    quantizationError μ r n ≤ quantizationError μ r m := by
  rw [le_quantizationError_iff hm]
  intro A hA hcard
  exact quantizationError_le_of_finset μ r hA (hcard.trans hmn)

/-- A finite set $A \subseteq X$ is an optimal set of $n$-means for $\mu$ of order $r$ (Section 1,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:226`) if $1 \le \mathrm{card}(A) \le n$ and $A$ attains
the infimum $V_{n,r}(\mu)$ in Equation (1). -/
def IsOptimalNMeans [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) (A : Finset X) : Prop :=
  A.Nonempty ∧ A.card ≤ n ∧ quantizationDistortion μ r (A : Set X) = quantizationError μ r n

theorem isOptimalNMeans_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) (A : Finset X) :
    IsOptimalNMeans μ r n A =
      (A.Nonempty ∧ A.card ≤ n ∧
        quantizationDistortion μ r (A : Set X) = quantizationError μ r n) := by rfl

@[simp]
theorem isOptimalNMeans_iff [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r : ℝ} {n : ℕ} {A : Finset X} :
    IsOptimalNMeans μ r n A ↔
      A.Nonempty ∧ A.card ≤ n ∧
        quantizationDistortion μ r (A : Set X) = quantizationError μ r n := by rfl

/-- The $n$th quantization dimension ratio $\frac{r \log n}{-\log V_{n,r}(\mu)}$ appearing in
Equation (2). -/
noncomputable def quantizationDimRatio [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) : ℝ :=
  r * Real.log (n : ℝ) / (-Real.log (quantizationError μ r n))

theorem quantizationDimRatio_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) :
    quantizationDimRatio μ r n =
      r * Real.log (n : ℝ) / (-Real.log (quantizationError μ r n)) := by rfl

@[simp]
theorem quantizationDimRatio_apply [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (n : ℕ) :
    quantizationDimRatio μ r n =
      r * Real.log (n : ℝ) / (-Real.log (quantizationError μ r n)) := by rfl

/-- Equation (2): The lower quantization dimension
$\underline{D}_r(\mu) := \liminf_{n \to \infty} \frac{r \log n}{-\log V_{n,r}(\mu)} \in
[-\infty, +\infty]$ of order $r$ of a measure $\mu$. -/
noncomputable def lowerQuantizationDim [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : EReal :=
  Filter.liminf (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) Filter.atTop

theorem lowerQuantizationDim_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) :
    lowerQuantizationDim μ r =
      Filter.liminf (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) Filter.atTop := by rfl

/-- Equation (2): The upper quantization dimension
$\overline{D}_r(\mu) := \limsup_{n \to \infty} \frac{r \log n}{-\log V_{n,r}(\mu)} \in
[-\infty, +\infty]$ of order $r$ of a measure $\mu$. -/
noncomputable def upperQuantizationDim [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) Filter.atTop

theorem upperQuantizationDim_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) :
    upperQuantizationDim μ r =
      Filter.limsup (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) Filter.atTop := by rfl

theorem lowerQuantizationDim_le_upperQuantizationDim [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) :
    lowerQuantizationDim μ r ≤ upperQuantizationDim μ r :=
  Filter.liminf_le_limsup

/-- The quantization dimension $D_r(\mu)$ of order $r$ exists and equals $D \in \mathbb{R}$ when
$\underline{D}_r(\mu) = D = \overline{D}_r(\mu)$ in $[-\infty, +\infty]$. -/
def HasQuantizationDim [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r D : ℝ) : Prop :=
  lowerQuantizationDim μ r = (D : EReal) ∧ upperQuantizationDim μ r = (D : EReal)

theorem hasQuantizationDim_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r D : ℝ) :
    HasQuantizationDim μ r D =
      (lowerQuantizationDim μ r = (D : EReal) ∧ upperQuantizationDim μ r = (D : EReal)) := by rfl

@[simp]
theorem hasQuantizationDim_iff [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r D : ℝ} :
    HasQuantizationDim μ r D ↔
      lowerQuantizationDim μ r = (D : EReal) ∧ upperQuantizationDim μ r = (D : EReal) := by rfl

theorem hasQuantizationDim_iff_tendsto [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r D : ℝ} :
    HasQuantizationDim μ r D ↔
      Filter.Tendsto (quantizationDimRatio μ r) Filter.atTop (𝓝 D) := by
  constructor
  · rintro ⟨hlow, hupp⟩
    exact EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup hlow hupp)
  · intro h
    have h' : Filter.Tendsto (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal))
        Filter.atTop (𝓝 (D : EReal)) :=
      EReal.tendsto_coe.mpr h
    exact ⟨h'.liminf_eq, h'.limsup_eq⟩

/-- The quantization dimension $D_r(\mu) = \lim_{n \to \infty} \frac{r \log n}{-\log V_{n,r}(\mu)}$
of order $r$ of a measure $\mu$. -/
noncomputable def quantizationDim [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (quantizationDimRatio μ r)

theorem quantizationDim_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) :
    quantizationDim μ r = Filter.limUnder Filter.atTop (quantizationDimRatio μ r) := by rfl

theorem HasQuantizationDim.quantizationDim_eq [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r D : ℝ} (h : HasQuantizationDim μ r D) :
    quantizationDim μ r = D :=
  (hasQuantizationDim_iff_tendsto.mp h).limUnder_eq

theorem HasQuantizationDim.lowerQuantizationDim_eq [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r D : ℝ} (h : HasQuantizationDim μ r D) :
    lowerQuantizationDim μ r = (D : EReal) :=
  h.1

theorem HasQuantizationDim.upperQuantizationDim_eq [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r D : ℝ} (h : HasQuantizationDim μ r D) :
    upperQuantizationDim μ r = (D : EReal) :=
  h.2

/-- The $n$th $\kappa$-dimensional quantization coefficient term $n^{r/\kappa} V_{n,r}(\mu)$ of
order $r$ (Section 1, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:230–234`). -/
noncomputable def quantizationCoeffSeq [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (r / κ) * quantizationError μ r n

theorem quantizationCoeffSeq_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ : ℝ) (n : ℕ) :
    quantizationCoeffSeq μ r κ n = (n : ℝ) ^ (r / κ) * quantizationError μ r n := by rfl

@[simp]
theorem quantizationCoeffSeq_apply [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ : ℝ) (n : ℕ) :
    quantizationCoeffSeq μ r κ n = (n : ℝ) ^ (r / κ) * quantizationError μ r n := by rfl

/-- The $\kappa$-dimensional lower quantization coefficient
$\liminf_{n \to \infty} n^{r/\kappa} V_{n,r}(\mu) \in [-\infty, +\infty]$ of order $r$. -/
noncomputable def lowerQuantizationCoeff [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ : ℝ) : EReal :=
  Filter.liminf (fun n : ℕ ↦ (quantizationCoeffSeq μ r κ n : EReal)) Filter.atTop

theorem lowerQuantizationCoeff_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ : ℝ) :
    lowerQuantizationCoeff μ r κ =
      Filter.liminf (fun n : ℕ ↦ (quantizationCoeffSeq μ r κ n : EReal)) Filter.atTop := by rfl

/-- The $\kappa$-dimensional upper quantization coefficient
$\limsup_{n \to \infty} n^{r/\kappa} V_{n,r}(\mu) \in [-\infty, +\infty]$ of order $r$. -/
noncomputable def upperQuantizationCoeff [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ : ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦ (quantizationCoeffSeq μ r κ n : EReal)) Filter.atTop

theorem upperQuantizationCoeff_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ : ℝ) :
    upperQuantizationCoeff μ r κ =
      Filter.limsup (fun n : ℕ ↦ (quantizationCoeffSeq μ r κ n : EReal)) Filter.atTop := by rfl

/-- The $\kappa$-dimensional quantization coefficient of order $r$ exists and equals $c$ when
$\lim_{n \to \infty} n^{r/\kappa} V_{n,r}(\mu) = c$. -/
def HasQuantizationCoeff [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ c : ℝ) : Prop :=
  Filter.Tendsto (quantizationCoeffSeq μ r κ) Filter.atTop (𝓝 c)

theorem hasQuantizationCoeff_def [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r κ c : ℝ) :
    HasQuantizationCoeff μ r κ c =
      Filter.Tendsto (quantizationCoeffSeq μ r κ) Filter.atTop (𝓝 c) := by rfl

@[simp]
theorem hasQuantizationCoeff_iff [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r κ c : ℝ} :
    HasQuantizationCoeff μ r κ c ↔
      Filter.Tendsto (quantizationCoeffSeq μ r κ) Filter.atTop (𝓝 c) := by rfl

theorem HasQuantizationCoeff.lowerQuantizationCoeff_eq [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r κ c : ℝ} (h : HasQuantizationCoeff μ r κ c) :
    lowerQuantizationCoeff μ r κ = (c : EReal) :=
  (EReal.tendsto_coe.mpr h).liminf_eq

theorem HasQuantizationCoeff.upperQuantizationCoeff_eq [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r κ c : ℝ} (h : HasQuantizationCoeff μ r κ c) :
    upperQuantizationCoeff μ r κ = (c : EReal) :=
  (EReal.tendsto_coe.mpr h).limsup_eq

/-! ### 2. Bi-Lipschitz IFS, Remark 1.2, and Conformal Bounded Distortion -/

/-- Equation (6) (`\label{eq24}`, Note 1.3): An iterated function system $(f_i)_{i \in \iota}$ on a
metric space $X$ is a contractive bi-Lipschitz IFS with lower and upper parameters $a_i, b_i$ if
$0 < a_i \le b_i < 1$ and $a_i \, d(x, y) \le d(f_i(x), f_i(y)) \le b_i \, d(x, y)$ for all
$i \in \iota$ and $x, y \in X$. -/
def IsBiLipschitzIFS [PseudoMetricSpace X] (f : ι → X → X) (a b : ι → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ (∀ i, a i ≤ b i) ∧ (∀ i, b i < 1) ∧
    ∀ i x y, a i * dist x y ≤ dist (f i x) (f i y) ∧ dist (f i x) (f i y) ≤ b i * dist x y

theorem isBiLipschitzIFS_def [PseudoMetricSpace X] (f : ι → X → X) (a b : ι → ℝ) :
    IsBiLipschitzIFS f a b =
      ((∀ i, 0 < a i) ∧ (∀ i, a i ≤ b i) ∧ (∀ i, b i < 1) ∧
        ∀ i x y, a i * dist x y ≤ dist (f i x) (f i y) ∧
          dist (f i x) (f i y) ≤ b i * dist x y) := by rfl

@[simp]
theorem isBiLipschitzIFS_iff [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ} :
    IsBiLipschitzIFS f a b ↔
      (∀ i, 0 < a i) ∧ (∀ i, a i ≤ b i) ∧ (∀ i, b i < 1) ∧
        ∀ i x y, a i * dist x y ≤ dist (f i x) (f i y) ∧
          dist (f i x) (f i y) ≤ b i * dist x y := by rfl

theorem IsBiLipschitzIFS.a_pos [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) : 0 < a i := hf.1 i

theorem IsBiLipschitzIFS.a_nonneg [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) : 0 ≤ a i := (hf.a_pos i).le

theorem IsBiLipschitzIFS.a_le_b [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) : a i ≤ b i := hf.2.1 i

theorem IsBiLipschitzIFS.b_lt_one [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) : b i < 1 := hf.2.2.1 i

theorem IsBiLipschitzIFS.b_pos [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) : 0 < b i :=
  (hf.a_pos i).trans_le (hf.a_le_b i)

theorem IsBiLipschitzIFS.b_nonneg [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) : 0 ≤ b i := (hf.b_pos i).le

theorem IsBiLipschitzIFS.a_lt_one [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) : a i < 1 :=
  (hf.a_le_b i).trans_lt (hf.b_lt_one i)

theorem IsBiLipschitzIFS.le_dist [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) (x y : X) :
    a i * dist x y ≤ dist (f i x) (f i y) := (hf.2.2.2 i x y).1

theorem IsBiLipschitzIFS.dist_le [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) (x y : X) :
    dist (f i x) (f i y) ≤ b i * dist x y := (hf.2.2.2 i x y).2

theorem IsBiLipschitzIFS.lipschitzWith [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) :
    LipschitzWith (Real.toNNReal (b i)) (f i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal (b i) (hf.b_nonneg i)]
  exact hf.dist_le i x y

theorem IsBiLipschitzIFS.continuous [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) :
    Continuous (f i) :=
  (hf.lipschitzWith i).continuous

theorem IsBiLipschitzIFS.measurable [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : ι → X → X} {a b : ι → ℝ} (hf : IsBiLipschitzIFS f a b) (i : ι) :
    Measurable (f i) :=
  (hf.continuous i).measurable

theorem IsBiLipschitzIFS.injective [MetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (i : ι) :
    Function.Injective (f i) := by
  intro x y hxy
  have h0 : a i * dist x y ≤ 0 := by
    simpa [hxy] using hf.le_dist i x y
  have hdist : dist x y ≤ 0 := nonpos_of_mul_nonpos_right h0 (hf.a_pos i)
  exact dist_le_zero.mp hdist

theorem IsBiLipschitzIFS.le_dist_wordMap [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (w : Word ι) (x y : X) :
    wordProd a w * dist x y ≤ dist (wordMap f w x) (wordMap f w y) := by
  induction w with
  | nil => simp [wordProd_nil, wordMap_nil]
  | cons i w ih =>
    simp only [wordProd_cons, wordMap_cons, Function.comp_apply]
    calc
      a i * wordProd a w * dist x y = a i * (wordProd a w * dist x y) := by ring
      _ ≤ a i * dist (wordMap f w x) (wordMap f w y) :=
        mul_le_mul_of_nonneg_left ih (hf.a_nonneg i)
      _ ≤ dist (f i (wordMap f w x)) (f i (wordMap f w y)) :=
        hf.le_dist i (wordMap f w x) (wordMap f w y)

theorem IsBiLipschitzIFS.dist_wordMap_le [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (w : Word ι) (x y : X) :
    dist (wordMap f w x) (wordMap f w y) ≤ wordProd b w * dist x y := by
  induction w with
  | nil => simp [wordProd_nil, wordMap_nil]
  | cons i w ih =>
    simp only [wordProd_cons, wordMap_cons, Function.comp_apply]
    calc
      dist (f i (wordMap f w x)) (f i (wordMap f w y))
        ≤ b i * dist (wordMap f w x) (wordMap f w y) :=
        hf.dist_le i (wordMap f w x) (wordMap f w y)
      _ ≤ b i * (wordProd b w * dist x y) :=
        mul_le_mul_of_nonneg_left ih (hf.b_nonneg i)
      _ = b i * wordProd b w * dist x y := by ring

theorem IsBiLipschitzIFS.diam_image_wordMap_le [PseudoMetricSpace X] {f : ι → X → X} {a b : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (w : Word ι) {S : Set X} (hS : Bornology.IsBounded S) :
    Metric.diam (wordMap f w '' S) ≤ wordProd b w * Metric.diam S := by
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (wordProd_nonneg hf.b_nonneg w) Metric.diam_nonneg) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  calc
    dist (wordMap f w x) (wordMap f w y) ≤ wordProd b w * dist x y :=
      hf.dist_wordMap_le w x y
    _ ≤ wordProd b w * Metric.diam S :=
      mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hS hx hy)
        (wordProd_nonneg hf.b_nonneg w)

/-- Remark 1.2(1) (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:271`): When $a_i = b_i$ in Equation
(6), each branch $f_i$ of a bi-Lipschitz IFS reduces to a contracting similarity.
-/
theorem isContractingSimilarity_of_isBiLipschitzIFS_eq [MetricSpace X]
    {f : ι → X → X} {a b : ι → ℝ} (hf : IsBiLipschitzIFS f a b) {i : ι} (hab : a i = b i) :
    IsContractingSimilarity (a i) (f i) := by
  refine ⟨hf.a_pos i, hf.a_lt_one i, fun x y ↦ le_antisymm ?_ (hf.le_dist i x y)⟩
  simpa [hab] using hf.dist_le i x y

/-- Remark 1.2(2) (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:272–275`): For an affine map $f(x) =
A x + v$ on a normed space $E$ where $A : E \simeqL[ℝ] E$ is an invertible continuous linear map,
$\|A^{-1}\|^{-1} \|x - y\| \le \|f(x) - f(y)\| \le \|A\| \|x - y\|$. -/
theorem norm_sub_affine_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) (v x y : E) :
    ‖(A.symm : E →L[ℝ] E)‖⁻¹ * ‖x - y‖ ≤ ‖(A x + v) - (A y + v)‖ ∧
      ‖(A x + v) - (A y + v)‖ ≤ ‖(A : E →L[ℝ] E)‖ * ‖x - y‖ := by
  have hsub : (A x + v) - (A y + v) = A (x - y) := by
    rw [add_sub_add_right_eq_sub, ← map_sub]
  rw [hsub]
  refine ⟨?_, (A : E →L[ℝ] E).le_opNorm (x - y)⟩
  by_cases hnorm : ‖(A.symm : E →L[ℝ] E)‖ = 0
  · simp [hnorm]
  · have hpos : 0 < ‖(A.symm : E →L[ℝ] E)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    rw [inv_mul_le_iff₀ hpos]
    have h1 := (A.symm : E →L[ℝ] E).le_opNorm (A (x - y))
    simpa using h1

/-- Remark 1.2(3) (`\label{eq2000}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:276–280`;
Patzschke [P1, Lemma 2.2]): For a conformal iterated function system $(g_j)_{j \in \kappa}$ on a
compact connected seed set $X = \overline{\mathrm{int}(X)} \subset E$ with ambient open neighborhood
$V \supseteq X$ (`Dynamics.IsConformalIFS`), there exists an open neighborhood $V_0 \subseteq V$
containing $X$ and a distortion constant $c \ge 1$ such that $c^{-1} \|g_\omega'\| \|x - y\| \le
\|g_\omega(x) - g_\omega(y)\| \le c \|g_\omega'\| \|x - y\|$ for all $x, y \in V_0$ and all finite
words $\omega \in \kappa^*$. -/
theorem remark1_2_conformal_dist_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : κ → E → E} {S V : Set E} (hg : IsConformalIFS g S V) :
    ∃ V₀ : Set E, IsOpen V₀ ∧ S ⊆ V₀ ∧ V₀ ⊆ V ∧ ∃ c : ℝ, 1 ≤ c ∧
      ∀ w : Word κ, ∀ x ∈ V₀, ∀ y ∈ V₀,
        c⁻¹ * derivSupNorm g V w * dist x y ≤ dist (wordMap g w x) (wordMap g w y) ∧
          dist (wordMap g w x) (wordMap g w y) ≤ c * derivSupNorm g V w * dist x y := by
  have hball : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ V := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hg.isOpen_V x (hg.X_subset_V hx)
    exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  choose r hr_pos hr_sub using hball
  obtain ⟨t, hcov⟩ := hg.isCompact_X.elim_nhds_subcover'
    (fun x hx ↦ Metric.ball x (r x hx))
    (fun x hx ↦ Metric.ball_mem_nhds x (hr_pos x hx))
  let V₀ : Set E := ⋃ x ∈ t, Metric.ball x.1 (r x.1 x.2)
  let K₀ : Set E := ⋃ x ∈ t, Metric.closedBall x.1 (r x.1 x.2)
  have hV₀_open : IsOpen V₀ := isOpen_biUnion fun x _ ↦ Metric.isOpen_ball
  have hV₀_sub_K₀ : V₀ ⊆ K₀ := iUnion₂_mono fun x _ ↦ Metric.ball_subset_closedBall
  have hK₀_comp : IsCompact K₀ := t.isCompact_biUnion fun x _ ↦ isCompact_closedBall x.1 (r x.1 x.2)
  have hK₀_sub : K₀ ⊆ V := iUnion₂_subset fun x _ ↦ hr_sub x.1 x.2
  obtain ⟨c, hc, hdist⟩ := hg.exists_dist_bounds_on_compact hK₀_comp hK₀_sub
  exact ⟨V₀, hV₀_open, hcov, hV₀_sub_K₀.trans hK₀_sub, c, hc,
    fun w x hx y hy ↦ hdist w x (hV₀_sub_K₀ hx) y (hV₀_sub_K₀ hy)⟩

/-- For a finite conformal IFS (`Dynamics.IsConformalIFS`), the self-conformal limit set
`hg.limitSet` is compact. -/
theorem isCompact_limitSet_of_isConformalIFS
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Finite κ]
    {g : κ → E → E} {S V : Set E} (hg : IsConformalIFS g S V) :
    IsCompact hg.limitSet := by
  let _ : TopologicalSpace κ := ⊥
  have _ : DiscreteTopology κ := ⟨rfl⟩
  rw [hg.limitSet_def]
  exact isCompact_range hg.continuous_codingMap

/-- For a finite conformal IFS with `[MeasurableSingletonClass κ]`, the canonical coding map
`hg.codingMap : (ℕ → κ) → E` is measurable. -/
theorem measurable_codingMap_of_isConformalIFS
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ]
    {g : κ → E → E} {S V : Set E} (hg : IsConformalIFS g S V) :
    Measurable hg.codingMap := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨x₀, hx₀⟩ := hg.nonempty_X
  obtain ⟨C, hC0, ξ, hξ, hdiam⟩ := hg.exists_diam_wordMap_le_pow
  refine measurable_of_tendsto_metrizable (f := fun n ω ↦ wordMap g (seqRestrict ω n) x₀)
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  · intro U _
    have hpre : (fun ω : ℕ → κ ↦ wordMap g (seqRestrict ω n) x₀) ⁻¹' U =
        ⋃ w ∈ (wordsOfLengthFinset κ n).filter (fun w ↦ wordMap g w x₀ ∈ U),
          PiNat.wordCylinder w := by
      ext ω
      simp only [mem_preimage, mem_iUnion, Finset.mem_filter, mem_wordsOfLengthFinset_iff,
        PiNat.mem_wordCylinder_iff]
      constructor
      · intro hU
        refine ⟨seqRestrict ω n, ⟨length_seqRestrict ω n, hU⟩, fun i hi ↦ ?_⟩
        rw [length_seqRestrict] at hi
        exact (seqRestrict_getElem hi).symm
      · rintro ⟨w, ⟨hwlen, hwU⟩, hcyl⟩
        have hseq : seqRestrict ω n = w := by
          refine List.ext_getElem (by rw [length_seqRestrict, hwlen]) fun i hi₁ hi₂ ↦ ?_
          rw [length_seqRestrict] at hi₁
          rw [seqRestrict_getElem hi₁, hcyl i hi₂]
        simpa [hseq] using hwU
    rw [hpre]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦
      PiNat.measurableSet_wordCylinder w
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2).const_mul C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem1 : wordMap g (seqRestrict ω n) x₀ ∈ wordMap g (seqRestrict ω n) '' S :=
      ⟨x₀, hx₀, rfl⟩
    have hmem2 : hg.codingMap ω ∈ wordMap g (seqRestrict ω n) '' S :=
      hg.codingMap_mem_wordMap_image ω n
    have hdist : dist (wordMap g (seqRestrict ω n) x₀) (hg.codingMap ω) ≤ C * ξ ^ n := by
      calc
        dist (wordMap g (seqRestrict ω n) x₀) (hg.codingMap ω)
          ≤ Metric.diam (wordMap g (seqRestrict ω n) '' S) :=
            Metric.dist_le_diam_of_mem (hg.isCompact_wordMap_image_X _).isBounded hmem1 hmem2
        _ ≤ C * ξ ^ (seqRestrict ω n).length := hdiam (seqRestrict ω n)
        _ = C * ξ ^ n := by rw [length_seqRestrict]
    have hCξ_nonneg : 0 ≤ C * ξ ^ n := mul_nonneg hC0 (pow_nonneg hξ.1.le n)
    have hlt : C * ξ ^ n < ε := by
      have h' := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hCξ_nonneg] at h'
    exact hdist.trans_lt hlt

/-- The canonical coding map `hg.codingMap` of a conformal IFS satisfies `Dynamics.IsCodingMap` on
its self-conformal limit set `hg.limitSet`. -/
theorem isCodingMap_codingMap_of_isConformalIFS
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : κ → E → E} {S V : Set E} (hg : IsConformalIFS g S V) :
    IsCodingMap g hg.limitSet hg.codingMap := by
  rw [isCodingMap_iff]
  refine ⟨hg.limitSet_def.symm, fun i ω ↦ hg.codingMap_seqPrepend i ω, fun ω ↦ ?_⟩
  apply Subset.antisymm
  · calc
      ⋂ n : ℕ, ifsCell g hg.limitSet (seqRestrict ω n)
        ⊆ ⋂ n : ℕ, wordMap g (seqRestrict ω n) '' S :=
          iInter_mono fun n ↦ hg.image_wordMap_limitSet_subset_image_X (seqRestrict ω n)
      _ = {hg.codingMap ω} := hg.iInter_wordMap_seqRestrict_eq_singleton ω
  · rw [singleton_subset_iff, mem_iInter]
    intro n
    rw [ifsCell_def]
    refine ⟨hg.codingMap (seqShift^[n] ω), ⟨seqShift^[n] ω, rfl⟩, ?_⟩
    rw [← hg.codingMap_seqAppendWord, seqAppendWord_seqRestrict_seqShift]

/-- The image measure `ν_hat.map hg.codingMap` is supported on `hg.limitSet`, so
`(ν_hat.map hg.codingMap) hg.limitSetᶜ = 0`. -/
theorem limitSet_compl_map_codingMap_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ]
    {g : κ → E → E} {S V : Set E} (hg : IsConformalIFS g S V)
    (ν_hat : Measure (ℕ → κ)) :
    (ν_hat.map hg.codingMap) hg.limitSetᶜ = 0 := by
  have hmeas := measurable_codingMap_of_isConformalIFS hg
  have hclosed : IsClosed hg.limitSet := (isCompact_limitSet_of_isConformalIFS hg).isClosed
  rw [Measure.map_apply hmeas hclosed.measurableSet.compl, hg.limitSet_def]
  have hpre : hg.codingMap ⁻¹' (Set.range hg.codingMap)ᶜ = ∅ := by ext ω; simp
  rw [hpre, measure_empty]

/-! ### 3. Inhomogeneous Attractor, Condensation Measure, and Bounded Distortion Measure -/

/-- Equation (3) (`\label{eq2}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:250–253`): A compact
nonempty set $K \subseteq X$ is the inhomogeneous invariant set (inhomogeneous attractor) of an IFS
$(f_i)_{i \in \iota}$ with compact nonempty condensation set $C \subseteq X$ if
$K = \bigcup_{i \in \iota} f_i(K) \cup C$. -/
structure IsInhomogeneousAttractor [TopologicalSpace X]
    (f : ι → X → X) (C K : Set X) : Prop where
  isCompact_C : IsCompact C
  nonempty_C : C.Nonempty
  isCompact_K : IsCompact K
  nonempty_K : K.Nonempty
  invariant_eq : (⋃ i : ι, f i '' K) ∪ C = K

theorem IsInhomogeneousAttractor.subset_C [TopologicalSpace X]
    {f : ι → X → X} {C K : Set X} (hK : IsInhomogeneousAttractor f C K) :
    C ⊆ K := by
  calc
    C ⊆ (⋃ i : ι, f i '' K) ∪ C := subset_union_right
    _ = K := hK.invariant_eq

theorem IsInhomogeneousAttractor.image_subset_K [TopologicalSpace X]
    {f : ι → X → X} {C K : Set X} (hK : IsInhomogeneousAttractor f C K) (i : ι) :
    f i '' K ⊆ K := by
  calc
    f i '' K ⊆ (⋃ j : ι, f j '' K) ∪ C :=
      (subset_iUnion (fun j : ι ↦ f j '' K) i).trans subset_union_left
    _ = K := hK.invariant_eq

theorem IsInhomogeneousAttractor.wordMap_image_subset_K [TopologicalSpace X]
    {f : ι → X → X} {C K : Set X} (hK : IsInhomogeneousAttractor f C K) (w : Word ι) :
    wordMap f w '' K ⊆ K :=
  ifsCell_subset_of_mapsTo hK.image_subset_K w

theorem IsInhomogeneousAttractor.wordMap_image_C_subset_K [TopologicalSpace X]
    {f : ι → X → X} {C K : Set X} (hK : IsInhomogeneousAttractor f C K) (w : Word ι) :
    wordMap f w '' C ⊆ K :=
  (image_mono hK.subset_C).trans (hK.wordMap_image_subset_K w)

/-- The Strong Separation Condition (SSC) for a condensation system
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:259–262`):
$f_i(K) \cap f_j(K) = \emptyset$ for all $i \neq j$ and $f_i(K) \cap C = \emptyset$ for all $i$. -/
structure SatisfiesCondensationSSC [TopologicalSpace X]
    (f : ι → X → X) (C K : Set X) : Prop extends IsInhomogeneousAttractor f C K where
  pairwise_disjoint : Pairwise fun i j : ι ↦ Disjoint (f i '' K) (f j '' K)
  disjoint_condensation : ∀ i : ι, Disjoint (f i '' K) C

/-- The Condensation Open Set Condition (COSC) for a condensation system
(Section 1, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:267`): there exists a bounded nonempty open
set $U \subseteq X$ witnessing the Open Set Condition for $(f_i)_{i \in \iota}$ such that
$C \subseteq \overline{U}$. -/
def SatisfiesCondensationOSC [PseudoMetricSpace X] (f : ι → X → X) (C : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
    (∀ i : ι, f i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (f i '' U) (f j '' U)) ∧
    C ⊆ closure U

theorem satisfiesCondensationOSC_def [PseudoMetricSpace X] (f : ι → X → X) (C : Set X) :
    SatisfiesCondensationOSC f C =
      (∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ i : ι, f i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (f i '' U) (f j '' U)) ∧
        C ⊆ closure U) := by rfl

@[simp]
theorem satisfiesCondensationOSC_iff [PseudoMetricSpace X] {f : ι → X → X} {C : Set X} :
    SatisfiesCondensationOSC f C ↔
      ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ i : ι, f i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (f i '' U) (f j '' U)) ∧
        C ⊆ closure U := by rfl

theorem SatisfiesCondensationOSC.satisfiesOSC [PseudoMetricSpace X] {f : ι → X → X} {C : Set X}
    (h : SatisfiesCondensationOSC f C) : SatisfiesOSC f := by
  obtain ⟨U, hopen, hbdd, hne, hsub, hdisj, -⟩ := h
  exact ⟨U, hopen, hbdd, hne, hsub, hdisj⟩

/-- Probability vector $(p_0, (p_i)_{i \in \iota})$ for a condensation system
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:254–257`): $p_0 > 0$, $p_i > 0$ for all $i$, and
$p_0 + \sum_{i \in \iota} p_i = 1$. -/
def IsCondensationWeights [Fintype ι] (p₀ : ℝ) (p : ι → ℝ) : Prop :=
  0 < p₀ ∧ (∀ i : ι, 0 < p i) ∧ p₀ + ∑ i : ι, p i = 1

theorem isCondensationWeights_def [Fintype ι] (p₀ : ℝ) (p : ι → ℝ) :
    IsCondensationWeights p₀ p =
      (0 < p₀ ∧ (∀ i : ι, 0 < p i) ∧ p₀ + ∑ i : ι, p i = 1) := by rfl

@[simp]
theorem isCondensationWeights_iff [Fintype ι] {p₀ : ℝ} {p : ι → ℝ} :
    IsCondensationWeights p₀ p ↔
      0 < p₀ ∧ (∀ i : ι, 0 < p i) ∧ p₀ + ∑ i : ι, p i = 1 := by rfl

theorem IsCondensationWeights.p₀_pos [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) : 0 < p₀ := hp.1

theorem IsCondensationWeights.p₀_nonneg [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) : 0 ≤ p₀ := hp.p₀_pos.le

theorem IsCondensationWeights.p_pos [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) (i : ι) : 0 < p i := hp.2.1 i

theorem IsCondensationWeights.p_nonneg [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) (i : ι) : 0 ≤ p i := (hp.p_pos i).le

theorem IsCondensationWeights.sum_eq_one [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) : p₀ + ∑ i : ι, p i = 1 := hp.2.2

theorem IsCondensationWeights.sum_p_eq [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) : ∑ i : ι, p i = 1 - p₀ := by
  linarith [hp.sum_eq_one]

theorem IsCondensationWeights.p₀_le_one [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) : p₀ ≤ 1 := by
  have hsum : 0 ≤ ∑ i : ι, p i := Finset.sum_nonneg fun i _ ↦ hp.p_nonneg i
  linarith [hp.sum_eq_one]

theorem IsCondensationWeights.p_lt_one [Fintype ι] {p₀ : ℝ} {p : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) (i : ι) : p i < 1 := by
  have hi : p i ≤ ∑ j : ι, p j :=
    Finset.single_le_sum (fun j _ ↦ hp.p_nonneg j) (Finset.mem_univ i)
  linarith [hp.sum_eq_one, hp.p₀_pos]

/-- Equation (4) (`\label{eq3}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:254–257`): A Borel
probability measure $\mu$ is the condensation measure associated with the condensation system
$(\{f_i\}_{i \in \iota}, (p_0, p), \nu)$ if $\mu = \sum_{i \in \iota} p_i (\mu \circ f_i^{-1}) + p_0
\nu$. -/
def IsCondensationMeasure [MeasurableSpace X] [Fintype ι]
    (f : ι → X → X) (p₀ : ℝ) (p : ι → ℝ) (ν μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    μ = (∑ i : ι, ENNReal.ofReal (p i) • μ.map (f i)) + ENNReal.ofReal p₀ • ν

theorem isCondensationMeasure_def [MeasurableSpace X] [Fintype ι]
    (f : ι → X → X) (p₀ : ℝ) (p : ι → ℝ) (ν μ : Measure X) :
    IsCondensationMeasure f p₀ p ν μ =
      (IsProbabilityMeasure μ ∧
        μ = (∑ i : ι, ENNReal.ofReal (p i) • μ.map (f i)) + ENNReal.ofReal p₀ • ν) := by rfl

@[simp]
theorem isCondensationMeasure_iff [MeasurableSpace X] [Fintype ι]
    {f : ι → X → X} {p₀ : ℝ} {p : ι → ℝ} {ν μ : Measure X} :
    IsCondensationMeasure f p₀ p ν μ ↔
      IsProbabilityMeasure μ ∧
        μ = (∑ i : ι, ENNReal.ofReal (p i) • μ.map (f i)) + ENNReal.ofReal p₀ • ν := by rfl

/-- Equation (7) (`\label{D1}`, Note 1.3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:295–300`): A
shift-invariant probability measure $\hat{\nu}$ on the symbolic space $\Sigma_1 =
\kappa^{\mathbb{N}}$ satisfies the bounded distortion property with constant $L \ge 1$ if $L^{-1}
\hat{\nu}([\omega]) \hat{\nu}([\tau]) \le \hat{\nu}([\omega\tau]) \le L \hat{\nu}([\omega])
\hat{\nu}([\tau])$ for all finite words $\omega, \tau \in \Sigma_1^*$. -/
structure IsBoundedDistortionCodeMeasure [MeasurableSpace κ]
    (ν_hat : Measure (ℕ → κ)) (L : ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν_hat
  shift_invariant : ν_hat.map seqShift = ν_hat
  one_le_L : 1 ≤ L
  cylinder_pos : ∀ w : Word κ, 0 < (ν_hat (PiNat.wordCylinder w)).toReal
  distortion_lower : ∀ u v : Word κ,
    L⁻¹ * ((ν_hat (PiNat.wordCylinder u)).toReal * (ν_hat (PiNat.wordCylinder v)).toReal) ≤
      (ν_hat (PiNat.wordCylinder (u ++ v))).toReal
  distortion_upper : ∀ u v : Word κ,
    (ν_hat (PiNat.wordCylinder (u ++ v))).toReal ≤
      L * ((ν_hat (PiNat.wordCylinder u)).toReal * (ν_hat (PiNat.wordCylinder v)).toReal)

theorem IsBoundedDistortionCodeMeasure.L_pos [MeasurableSpace κ]
    {ν_hat : Measure (ℕ → κ)} {L : ℝ} (hν : IsBoundedDistortionCodeMeasure ν_hat L) :
    0 < L :=
  zero_lt_one.trans_le hν.one_le_L

theorem IsBoundedDistortionCodeMeasure.cylinder_nonneg [MeasurableSpace κ]
    {ν_hat : Measure (ℕ → κ)} {L : ℝ} (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (w : Word κ) :
    0 ≤ (ν_hat (PiNat.wordCylinder w)).toReal :=
  (hν.cylinder_pos w).le

/-- Remark 1.5 (`\label{Duby1}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:308–315`): For a
Bernoulli product measure generated by a probability vector $(t_1, \dots, t_M)$ on $\kappa$, the
cylinder measure satisfies $\hat{\nu}([\omega\tau]) = t_{\omega\tau} = t_\omega t_\tau =
\hat{\nu}([\omega])\hat{\nu}([\tau])$, which is a special case of the bounded distortion property
(7) with $L = 1$. -/
theorem bernoulliSymMeasure_wordCylinder_append [Fintype κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] {t : κ → ℝ} (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∑ j, t j = 1)
    (u v : Word κ) :
    (bernoulliSymMeasure t (PiNat.wordCylinder (u ++ v))).toReal =
      (bernoulliSymMeasure t (PiNat.wordCylinder u)).toReal *
        (bernoulliSymMeasure t (PiNat.wordCylinder v)).toReal := by
  rw [bernoulliSymMeasure_wordCylinder ht0 ht1 (u ++ v),
    bernoulliSymMeasure_wordCylinder ht0 ht1 u,
    bernoulliSymMeasure_wordCylinder ht0 ht1 v,
    ENNReal.toReal_ofReal (wordProd_nonneg ht0 (u ++ v)),
    ENNReal.toReal_ofReal (wordProd_nonneg ht0 u),
    ENNReal.toReal_ofReal (wordProd_nonneg ht0 v),
    wordProd_append]

/-! ### 4. Section 2 Symbolic Space & Finite Maximal Antichains -/

/-- Two finite words $\omega, \tau \in \Sigma^*$ are incomparable (Section 2,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:318`) if neither $\omega \prec \tau$ nor $\tau \prec
\omega$. -/
def WordsIncomparable (ω τ : Word ι) : Prop :=
  ¬ (ω <+: τ) ∧ ¬ (τ <+: ω)

theorem wordsIncomparable_def (ω τ : Word ι) :
    WordsIncomparable ω τ = (¬ (ω <+: τ) ∧ ¬ (τ <+: ω)) := by rfl

@[simp]
theorem wordsIncomparable_iff {ω τ : Word ι} :
    WordsIncomparable ω τ ↔ ¬ (ω <+: τ) ∧ ¬ (τ <+: ω) := by rfl

theorem WordsIncomparable.symm {ω τ : Word ι} (h : WordsIncomparable ω τ) :
    WordsIncomparable τ ω :=
  ⟨h.2, h.1⟩

/-- A finite subset $\Gamma \subseteq \Sigma^*$ is a finite maximal antichain (Section 2,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:319`) if no two distinct words in $\Gamma$ are
comparable under prefix ordering and every infinite sequence $\sigma \in \Sigma$ has a prefix in
$\Gamma$. -/
def IsFiniteMaxAntichain (Γ : Finset (Word ι)) : Prop :=
  (∀ ω ∈ Γ, ∀ τ ∈ Γ, ω ≠ τ → WordsIncomparable ω τ) ∧
    ∀ σ : ℕ → ι, ∃ ω ∈ Γ, seqRestrict σ ω.length = ω

theorem isFiniteMaxAntichain_def (Γ : Finset (Word ι)) :
    IsFiniteMaxAntichain Γ =
      ((∀ ω ∈ Γ, ∀ τ ∈ Γ, ω ≠ τ → WordsIncomparable ω τ) ∧
        ∀ σ : ℕ → ι, ∃ ω ∈ Γ, seqRestrict σ ω.length = ω) := by rfl

@[simp]
theorem isFiniteMaxAntichain_iff {Γ : Finset (Word ι)} :
    IsFiniteMaxAntichain Γ ↔
      (∀ ω ∈ Γ, ∀ τ ∈ Γ, ω ≠ τ → WordsIncomparable ω τ) ∧
        ∀ σ : ℕ → ι, ∃ ω ∈ Γ, seqRestrict σ ω.length = ω := by rfl

theorem IsFiniteMaxAntichain.incomparable {Γ : Finset (Word ι)} (hΓ : IsFiniteMaxAntichain Γ)
    {ω τ : Word ι} (hω : ω ∈ Γ) (hτ : τ ∈ Γ) (hne : ω ≠ τ) :
    WordsIncomparable ω τ :=
  hΓ.1 ω hω τ hτ hne

theorem IsFiniteMaxAntichain.exists_prefix {Γ : Finset (Word ι)} (hΓ : IsFiniteMaxAntichain Γ)
    (σ : ℕ → ι) :
    ∃ ω ∈ Γ, seqRestrict σ ω.length = ω :=
  hΓ.2 σ

theorem IsFiniteMaxAntichain.nonempty [Nonempty ι] {Γ : Finset (Word ι)}
    (hΓ : IsFiniteMaxAntichain Γ) : Γ.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨ω, hω, -⟩ := hΓ.exists_prefix (fun _ ↦ i₀)
  exact ⟨ω, hω⟩

/-- The set $\mathcal{E}_\omega(n) := \{\tau \in \Sigma^{|\omega|+n} : \omega \prec \tau\}$ of
length-$(|\omega|+n)$ extensions of $\omega$ (Section 2,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:321`). -/
def wordExtensionsAt (ω : Word ι) (n : ℕ) : Set (Word ι) :=
  {τ : Word ι | τ.length = ω.length + n ∧ ω <+: τ}

theorem wordExtensionsAt_def (ω : Word ι) (n : ℕ) :
    wordExtensionsAt ω n = {τ : Word ι | τ.length = ω.length + n ∧ ω <+: τ} := by rfl

@[simp]
theorem mem_wordExtensionsAt_iff {ω τ : Word ι} {n : ℕ} :
    τ ∈ wordExtensionsAt ω n ↔ τ.length = ω.length + n ∧ ω <+: τ := by rfl

/-- The set $\mathcal{E}_\omega^* := \bigcup_{n \ge 1} \mathcal{E}_\omega(n)$ of all strict
extensions of $\omega$ (Section 2, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:321`). -/
def wordStrictExtensions (ω : Word ι) : Set (Word ι) :=
  ⋃ n : ℕ, wordExtensionsAt ω (n + 1)

theorem wordStrictExtensions_def (ω : Word ι) :
    wordStrictExtensions ω = ⋃ n : ℕ, wordExtensionsAt ω (n + 1) := by rfl

@[simp]
theorem mem_wordStrictExtensions_iff {ω τ : Word ι} :
    τ ∈ wordStrictExtensions ω ↔ ω <+: τ ∧ ω.length < τ.length := by
  simp only [wordStrictExtensions, mem_iUnion, mem_wordExtensionsAt_iff]
  constructor
  · rintro ⟨n, hlen, hpref⟩
    exact ⟨hpref, by omega⟩
  · rintro ⟨hpref, hlt⟩
    refine ⟨τ.length - ω.length - 1, by omega, hpref⟩

/-- The minimum word length $m_\Gamma$ of strings in a finite antichain $\Gamma$
(Section 2, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:323`). -/
def minAntichainLen (Γ : Finset (Word ι)) : ℕ :=
  if h : Γ.Nonempty then Γ.inf' h List.length else 0

theorem minAntichainLen_def (Γ : Finset (Word ι)) :
    minAntichainLen Γ = if h : Γ.Nonempty then Γ.inf' h List.length else 0 := by rfl

theorem minAntichainLen_le {Γ : Finset (Word ι)} {ω : Word ι} (hω : ω ∈ Γ) :
    minAntichainLen Γ ≤ ω.length := by
  unfold minAntichainLen
  split_ifs with hne
  · exact Finset.inf'_le List.length hω
  · exact False.elim (hne ⟨ω, hω⟩)

/-- The maximum word length $M_\Gamma$ of strings in a finite antichain $\Gamma$
(Section 2, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:323`). -/
def maxAntichainLen (Γ : Finset (Word ι)) : ℕ :=
  if h : Γ.Nonempty then Γ.sup' h List.length else 0

theorem maxAntichainLen_def (Γ : Finset (Word ι)) :
    maxAntichainLen Γ = if h : Γ.Nonempty then Γ.sup' h List.length else 0 := by rfl

theorem le_maxAntichainLen {Γ : Finset (Word ι)} {ω : Word ι} (hω : ω ∈ Γ) :
    ω.length ≤ maxAntichainLen Γ := by
  unfold maxAntichainLen
  split_ifs with hne
  · exact Finset.le_sup' List.length hω
  · exact False.elim (hne ⟨ω, hω⟩)

/-- The set $\Delta_\Gamma(\omega) := \{\tau \in \Sigma^* : \omega \prec \tau, \,
\mathcal{E}_\tau^* \cap \Gamma \neq \emptyset\}$
(Section 2, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:325`). -/
def antichainStemAt (Γ : Finset (Word ι)) (ω : Word ι) : Set (Word ι) :=
  {τ : Word ι | ω <+: τ ∧ (wordStrictExtensions τ ∩ (Γ : Set (Word ι))).Nonempty}

theorem antichainStemAt_def (Γ : Finset (Word ι)) (ω : Word ι) :
    antichainStemAt Γ ω =
      {τ : Word ι | ω <+: τ ∧ (wordStrictExtensions τ ∩ (Γ : Set (Word ι))).Nonempty} := by rfl

@[simp]
theorem mem_antichainStemAt_iff {Γ : Finset (Word ι)} {ω τ : Word ι} :
    τ ∈ antichainStemAt Γ ω ↔
      ω <+: τ ∧ ∃ σ ∈ Γ, τ <+: σ ∧ τ.length < σ.length := by
  simp only [antichainStemAt, mem_ofPred, Set.Nonempty, mem_inter_iff,
    mem_wordStrictExtensions_iff, Finset.mem_coe]
  exact ⟨fun ⟨hpref, σ, ⟨h1, h2⟩, h3⟩ ↦ ⟨hpref, σ, h3, h1, h2⟩,
    fun ⟨hpref, σ, h3, h1, h2⟩ ↦ ⟨hpref, σ, ⟨h1, h2⟩, h3⟩⟩

/-- The set $\Delta_\Gamma^* := \bigcup_{\omega \in \Sigma^{m_\Gamma}} \Delta_\Gamma(\omega)$ of all
strings of length at least $m_\Gamma$ having a strict extension in $\Gamma$
(Section 2, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:325`). -/
def antichainStem (Γ : Finset (Word ι)) : Set (Word ι) :=
  ⋃ ω ∈ wordsOfLength ι (minAntichainLen Γ), antichainStemAt Γ ω

theorem antichainStem_def (Γ : Finset (Word ι)) :
    antichainStem Γ = ⋃ ω ∈ wordsOfLength ι (minAntichainLen Γ), antichainStemAt Γ ω := by rfl

@[simp]
theorem mem_antichainStem_iff {Γ : Finset (Word ι)} {τ : Word ι} :
    τ ∈ antichainStem Γ ↔
      minAntichainLen Γ ≤ τ.length ∧ ∃ σ ∈ Γ, τ <+: σ ∧ τ.length < σ.length := by
  simp only [antichainStem, mem_iUnion, mem_wordsOfLength_iff, mem_antichainStemAt_iff]
  constructor
  · rintro ⟨ω, hlen, hpref, σ, hσ, hτ, hlt⟩
    exact ⟨hlen ▸ hpref.length_le, σ, hσ, hτ, hlt⟩
  · rintro ⟨hlen, σ, hσ, hτ, hlt⟩
    refine ⟨τ.take (minAntichainLen Γ), ?_, List.take_prefix (minAntichainLen Γ) τ, σ, hσ, hτ, hlt⟩
    rw [List.length_take, Nat.min_eq_left hlen]

/-! ### 5. Section 2 Voronoi Region and Voronoi Diagram -/

/-- Section 2 Definition (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:363–367`): The Voronoi
region $M(a \mid A) = \{x \in X : d(x, a) = \min_{b \in A} d(x, b)\}$ generated by a point
$a \in A \subseteq X$, recalled from the canonical carrier `Metric.voronoiCell`. -/
abbrev voronoiRegion [PseudoMetricSpace X] (A : Set X) (a : X) : Set X :=
  Metric.voronoiCell A a

/-- Characterization of the Voronoi region
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:365`): for $a \in A$, $x \in M(a \mid A)$ iff
$d(x, a) = \inf_{b \in A} d(x, b)$. -/
theorem mem_voronoiRegion_iff_dist_eq_infDist [PseudoMetricSpace X] {A : Set X} {a x : X}
    (ha : a ∈ A) :
    x ∈ voronoiRegion A a ↔ dist x a = Metric.infDist x A :=
  Metric.mem_voronoiCell_iff_dist_eq_infDist ha

/-- Section 2 Definition (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:366`): The Voronoi diagram
$\{M(a \mid A) : a \in A\}$ of a subset $A \subseteq X$. -/
def voronoiDiagram [PseudoMetricSpace X] (A : Set X) : Set (Set X) :=
  voronoiRegion A '' A

theorem voronoiDiagram_def [PseudoMetricSpace X] (A : Set X) :
    voronoiDiagram A = voronoiRegion A '' A := by rfl

@[simp]
theorem mem_voronoiDiagram_iff [PseudoMetricSpace X] {A : Set X} {S : Set X} :
    S ∈ voronoiDiagram A ↔ ∃ a ∈ A, voronoiRegion A a = S := by rfl

end Papers.arxiv_2503_11105

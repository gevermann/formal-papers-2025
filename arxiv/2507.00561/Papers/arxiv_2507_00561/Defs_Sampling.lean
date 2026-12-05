module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.Defs
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Shared Graphon Sampling Spaces and Random Graph Laws

This module defines the canonical probability spaces and sampled graph laws of Definition 2.16
(`def:sampling`) and Remarks 2.17–2.18 in Neuman and Tuschmann, *Stochastic Graphon Games with
Interventions* (`arXiv:2507.00561`), using standard Lean axioms:

1. Single-level sampling space `SampleOmega N` with probability measure `sampleMeasure N` carrying
   $N$ independent `Uniform([0, 1])` vertex positions and $\mathrm{Sym}^2(\mathrm{Fin}\;N)$
   independent `Uniform([0, 1])` edge thresholds.
2. Joint sequence probability space `SeqSampleOmega` with infinite product measure
   `seqSampleMeasure` (`Measure.infinitePi`), enabling almost-sure convergence statements as
   $N \to \infty$ (`thm:convergence-sampled`, `cor:intervention-convergence-sampled`).
3. Ordered sample points `orderedSamplePoints` via `TauCeti.orderStatistic`, weighted sampled
   graph `sampledWeightedGraph` (`P1`), simple sampled graph `sampledSimpleGraph` (`P2`) with
   density parameter $\kappa_N \in (0, 1]$, sequence accessors, and `DensityDecayCondition`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory TauCeti.DenseGraphLimits
open scoped ENNReal unitInterval

/-! ### 1. Finite-level and sequence sampling probability spaces -/

/-- Single-level sampling space for $N$ independent `Uniform([0, 1])` node draws and independent
`Uniform([0, 1])` edge-threshold coins indexed by unordered pairs `Sym2 (Fin N)`. -/
abbrev SampleOmega (N : ℕ) : Type :=
  (Fin N → unitInterval) × (Sym2 (Fin N) → unitInterval)

/-- Product uniform probability measure $\mathbb{Q}_N$ on `SampleOmega N`. -/
def sampleMeasure (N : ℕ) : Measure (SampleOmega N) :=
  (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).prod
    (Measure.pi fun _ : Sym2 (Fin N) ↦ (volume : Measure unitInterval))

/-- Definitional formula for `sampleMeasure`. -/
theorem sampleMeasure_def (N : ℕ) :
    sampleMeasure N =
      (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : Sym2 (Fin N) ↦ (volume : Measure unitInterval)) := by
  rfl

/-- `sampleMeasure N` is a probability measure on `SampleOmega N`. -/
instance instIsProbabilityMeasureSampleMeasure (N : ℕ) :
    IsProbabilityMeasure (sampleMeasure N) := by
  rw [sampleMeasure_def]
  infer_instance

/-- Joint sampling space $(\Omega', \mathcal{F}', \mathbb{Q})$ carrying sampled graphs for all
population sizes $N \in \mathbb{N}$ simultaneously (`rem:sampling`). -/
abbrev SeqSampleOmega : Type :=
  ∀ N : ℕ, SampleOmega N

/-- Product probability measure $\mathbb{Q} = \bigotimes_{N \in \mathbb{N}} \mathbb{Q}_N$ on
`SeqSampleOmega`. -/
def seqSampleMeasure : Measure SeqSampleOmega :=
  Measure.infinitePi sampleMeasure

/-- Definitional formula for `seqSampleMeasure`. -/
theorem seqSampleMeasure_def :
    seqSampleMeasure = Measure.infinitePi sampleMeasure := by
  rfl

/-- `seqSampleMeasure` is a probability measure on `SeqSampleOmega`. -/
instance instIsProbabilityMeasureSeqSampleMeasure : IsProbabilityMeasure seqSampleMeasure := by
  rw [seqSampleMeasure_def]
  infer_instance

/-- Evaluating `SeqSampleOmega` at size `N` pushes `seqSampleMeasure` forward to
`sampleMeasure N`. -/
theorem measurePreserving_eval_seqSampleMeasure (N : ℕ) :
    MeasurePreserving (Function.eval N) seqSampleMeasure (sampleMeasure N) := by
  rw [seqSampleMeasure_def]
  exact measurePreserving_eval_infinitePi (μ := sampleMeasure) N

/-! ### 2. Ordered uniform points and sampled weighted / simple graphs `(P1)` and `(P2)` -/

/-- Ordered $N$-tuple $(x_1, \dots, x_N)$ of independent `Uniform([0, 1])` vertex locations
constructed via `TauCeti.orderStatistic`. -/
def orderedSamplePoints {N : ℕ} (ω : SampleOmega N) : Fin N → unitInterval :=
  fun k ↦ TauCeti.orderStatistic k ω.1

/-- Unapplied definitional formula for `orderedSamplePoints`. -/
theorem orderedSamplePoints_def {N : ℕ} (ω : SampleOmega N) :
    orderedSamplePoints ω = fun k ↦ TauCeti.orderStatistic k ω.1 := by
  rfl

/-- Coordinate evaluation formula for `orderedSamplePoints`. -/
@[simp]
theorem orderedSamplePoints_apply {N : ℕ} (ω : SampleOmega N) (k : Fin N) :
    orderedSamplePoints ω k = TauCeti.orderStatistic k ω.1 := by
  rfl

/-- `orderedSamplePoints ω` is monotonically nondecreasing in `k : Fin N`. -/
theorem monotone_orderedSamplePoints {N : ℕ} (ω : SampleOmega N) :
    Monotone (orderedSamplePoints ω) := by
  intro a b hab
  simp only [orderedSamplePoints_apply, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort ω.1 hab

/-- `orderedSamplePoints` is measurable on `SampleOmega N`. -/
theorem measurable_orderedSamplePoints (N : ℕ) :
    Measurable (orderedSamplePoints (N := N)) := by
  rw [show (orderedSamplePoints (N := N)) = fun ω k ↦ TauCeti.orderStatistic k ω.1 from rfl]
  exact measurable_pi_iff.mpr fun k ↦ (TauCeti.measurable_orderStatistic k).comp measurable_fst

/-- Weighted adjacency matrix $G_w^N(W)$ sampled from a graphon `W` according to `(P1)`. -/
def sampledWeightedGraph (W : GraphonSpace) {N : ℕ} (ω : SampleOmega N) :
    Matrix (Fin N) (Fin N) ℝ :=
  weightedSampleMatrix W (orderedSamplePoints ω)

/-- Unapplied definitional formula for `sampledWeightedGraph`. -/
theorem sampledWeightedGraph_def (W : GraphonSpace) {N : ℕ} (ω : SampleOmega N) :
    sampledWeightedGraph W ω = weightedSampleMatrix W (orderedSamplePoints ω) := by
  rfl

/-- Entry evaluation formula for `sampledWeightedGraph`. -/
@[simp]
theorem sampledWeightedGraph_apply (W : GraphonSpace) {N : ℕ} (ω : SampleOmega N) (i j : Fin N) :
    sampledWeightedGraph W ω i j = W (orderedSamplePoints ω i) (orderedSamplePoints ω j) := by
  rw [sampledWeightedGraph_def, weightedSampleMatrix_apply]

/-- The weighted sampled graph $G_w^N(W)$ has a symmetric adjacency matrix. -/
theorem isSymm_sampledWeightedGraph (W : GraphonSpace) {N : ℕ} (ω : SampleOmega N) :
    (sampledWeightedGraph W ω).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sampledWeightedGraph_apply]
  exact W.symm' (orderedSamplePoints ω j) (orderedSamplePoints ω i)

/-- Every entry of $G_w^N(W)$ lies in `[0, 1]`. -/
theorem sampledWeightedGraph_mem_Icc (W : GraphonSpace) {N : ℕ} (ω : SampleOmega N)
    (i j : Fin N) :
    sampledWeightedGraph W ω i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sampledWeightedGraph_apply]
  exact W.mem_Icc (orderedSamplePoints ω i) (orderedSamplePoints ω j)

/-- Each matrix entry of `sampledWeightedGraph W` is measurable on `SampleOmega N`. -/
theorem measurable_sampledWeightedGraph_entry (W : GraphonSpace) {N : ℕ} (i j : Fin N) :
    Measurable (fun ω : SampleOmega N ↦ sampledWeightedGraph W ω i j) := by
  have hpi : ∀ k : Fin N, Measurable (fun ω : SampleOmega N ↦ orderedSamplePoints ω k) :=
    fun k ↦ (measurable_pi_apply k).comp (measurable_orderedSamplePoints N)
  have heq : (fun ω : SampleOmega N ↦ sampledWeightedGraph W ω i j) =
      Function.uncurry (W : unitInterval → unitInterval → ℝ) ∘
        fun ω ↦ (orderedSamplePoints ω i, orderedSamplePoints ω j) := by
    ext ω
    exact sampledWeightedGraph_apply W ω i j
  rw [heq]
  exact W.measurable.comp ((hpi i).prodMk (hpi j))

/-- Simple random graph $G_s^N(W)$ sampled from a graphon `W` with density parameter `κ`
according to `(P2)`: distinct vertices `i ≠ j` are joined independently with probability
`κ * W (x i) (x j)`. -/
def sampledSimpleGraph (W : GraphonSpace) {N : ℕ} (κ : ℝ) (ω : SampleOmega N) :
    SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧
    (ω.2 s(i, j) : ℝ) < κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)
  symm := ⟨fun i j h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rw [Sym2.eq_swap, W.symm]
    exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unapplied definitional formula for `sampledSimpleGraph`. -/
theorem sampledSimpleGraph_def (W : GraphonSpace) {N : ℕ} (κ : ℝ) (ω : SampleOmega N) :
    sampledSimpleGraph W κ ω =
      { Adj := fun i j ↦ i ≠ j ∧
          (ω.2 s(i, j) : ℝ) < κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)
        symm := ⟨fun i j h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap, W.symm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization for `sampledSimpleGraph`. -/
@[simp]
theorem sampledSimpleGraph_adj (W : GraphonSpace) {N : ℕ} (κ : ℝ) (ω : SampleOmega N)
    (i j : Fin N) :
    (sampledSimpleGraph W κ ω).Adj i j ↔
      i ≠ j ∧
        (ω.2 s(i, j) : ℝ) < κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j) := by
  rfl

/-- The simple sampled graph `sampledSimpleGraph W κ` depends measurably on `SampleOmega N`. -/
theorem measurable_sampledSimpleGraph (W : GraphonSpace) {N : ℕ} (κ : ℝ) :
    Measurable (sampledSimpleGraph W (N := N) κ) := by
  rw [SimpleGraph.measurable_iff_adj]
  intro i j
  refine measurableSet_setOfPred.mp ?_
  by_cases hij : i = j
  · simp [hij]
  · have hcoin : Measurable (fun ω : SampleOmega N ↦ (ω.2 s(i, j) : ℝ)) :=
      continuous_subtype_val.measurable.comp ((measurable_pi_apply s(i, j)).comp measurable_snd)
    have hval : Measurable (fun ω : SampleOmega N ↦
        κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)) := by
      have heq : (fun ω : SampleOmega N ↦
          κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)) =
          fun ω ↦ κ * sampledWeightedGraph W ω i j := by
        ext ω
        rw [sampledWeightedGraph_apply]
      rw [heq]
      exact measurable_const.mul (measurable_sampledWeightedGraph_entry W i j)
    simpa [hij] using measurableSet_lt hcoin hval

/-- `{0, 1}`-valued adjacency matrix of the sampled simple graph $G_s^N(W)$. -/
noncomputable def sampledSimpleGraphMatrix (W : GraphonSpace) {N : ℕ} (κ : ℝ)
    (ω : SampleOmega N) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact simpleGraphMatrix (sampledSimpleGraph W κ ω)

/-- Definitional formula for `sampledSimpleGraphMatrix`. -/
theorem sampledSimpleGraphMatrix_def (W : GraphonSpace) {N : ℕ} (κ : ℝ) (ω : SampleOmega N) :
    sampledSimpleGraphMatrix W κ ω =
      @simpleGraphMatrix N (sampledSimpleGraph W κ ω) (Classical.decRel _) := by
  rfl

/-- Entry evaluation formula for `sampledSimpleGraphMatrix`. -/
@[simp]
theorem sampledSimpleGraphMatrix_apply (W : GraphonSpace) {N : ℕ} (κ : ℝ) (ω : SampleOmega N)
    (i j : Fin N) :
    sampledSimpleGraphMatrix W κ ω i j =
      @ite ℝ ((sampledSimpleGraph W κ ω).Adj i j) (Classical.propDecidable _) 1 0 := by
  change (@simpleGraphMatrix N (sampledSimpleGraph W κ ω) (Classical.decRel _)) i j = _
  rw [simpleGraphMatrix_apply]

/-- The adjacency matrix of $G_s^N(W)$ is symmetric. -/
theorem isSymm_sampledSimpleGraphMatrix (W : GraphonSpace) {N : ℕ} (κ : ℝ)
    (ω : SampleOmega N) :
    (sampledSimpleGraphMatrix W κ ω).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sampledSimpleGraphMatrix_apply]
  split_ifs with hji hij hij
  · rfl
  · exact absurd ((sampledSimpleGraph W κ ω).symm.symm _ _ hji) hij
  · exact absurd ((sampledSimpleGraph W κ ω).symm.symm _ _ hij) hji
  · rfl

/-- Every entry of the adjacency matrix of $G_s^N(W)$ lies in `[0, 1]`. -/
theorem sampledSimpleGraphMatrix_mem_Icc (W : GraphonSpace) {N : ℕ} (κ : ℝ)
    (ω : SampleOmega N) (i j : Fin N) :
    sampledSimpleGraphMatrix W κ ω i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sampledSimpleGraphMatrix_apply]
  split_ifs <;> simp

/-- Uniform probability on `[0, 1]` of falling strictly below `p ∈ [0, 1]`. -/
theorem volume_unitInterval_lt_eq_ofReal {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (volume : Measure unitInterval) {u : unitInterval | (u : ℝ) < p} = ENNReal.ofReal p := by
  have hset : {u : unitInterval | (u : ℝ) < p} = Set.Iio ⟨p, hp⟩ := by
    ext u
    rfl
  rw [hset, unitInterval.volume_Iio]

/-! ### 3. Sequence accessors on `SeqSampleOmega` and density-decay condition -/

/-- Ordered vertex sample points at population size `N` on the joint sampling space
`SeqSampleOmega`. -/
def seqOrderedPoints (N : ℕ) (ω' : SeqSampleOmega) : Fin N → unitInterval :=
  orderedSamplePoints (ω' N)

/-- Unapplied definitional formula for `seqOrderedPoints`. -/
theorem seqOrderedPoints_def (N : ℕ) (ω' : SeqSampleOmega) :
    seqOrderedPoints N ω' = orderedSamplePoints (ω' N) := by
  rfl

/-- Weighted sampled graph $G_w^N(W)$ on the joint sampling space `SeqSampleOmega`. -/
def seqWeightedGraph (W : GraphonSpace) (N : ℕ) (ω' : SeqSampleOmega) :
    Matrix (Fin N) (Fin N) ℝ :=
  sampledWeightedGraph W (ω' N)

/-- Unapplied definitional formula for `seqWeightedGraph`. -/
theorem seqWeightedGraph_def (W : GraphonSpace) (N : ℕ) (ω' : SeqSampleOmega) :
    seqWeightedGraph W N ω' = sampledWeightedGraph W (ω' N) := by
  rfl

/-- Simple sampled graph $G_s^N(W)$ on the joint sampling space `SeqSampleOmega`. -/
def seqSimpleGraph (W : GraphonSpace) (N : ℕ) (κ : ℝ) (ω' : SeqSampleOmega) :
    SimpleGraph (Fin N) :=
  sampledSimpleGraph W κ (ω' N)

/-- Unapplied definitional formula for `seqSimpleGraph`. -/
theorem seqSimpleGraph_def (W : GraphonSpace) (N : ℕ) (κ : ℝ) (ω' : SeqSampleOmega) :
    seqSimpleGraph W N κ ω' = sampledSimpleGraph W κ (ω' N) := by
  rfl

/-- `{0, 1}`-valued adjacency matrix of $G_s^N(W)$ on the joint sampling space
`SeqSampleOmega`. -/
def seqSimpleGraphMatrix (W : GraphonSpace) (N : ℕ) (κ : ℝ) (ω' : SeqSampleOmega) :
    Matrix (Fin N) (Fin N) ℝ :=
  sampledSimpleGraphMatrix W κ (ω' N)

/-- Unapplied definitional formula for `seqSimpleGraphMatrix`. -/
theorem seqSimpleGraphMatrix_def (W : GraphonSpace) (N : ℕ) (κ : ℝ) (ω' : SeqSampleOmega) :
    seqSimpleGraphMatrix W N κ ω' = sampledSimpleGraphMatrix W κ (ω' N) := by
  rfl

/-- Sparsity-parameter assumption $(\kappa_N)_{N \ge 1} \subset (0, 1]$ with
$\frac{\log N}{\kappa_N N} \to 0$ as $N \to \infty$ (`rem:correspondence-with-kappa_N`,
`thm:convergence-sampled`). -/
def DensityDecayCondition (κ : ℕ → ℝ) : Prop :=
  (∀ N : ℕ, κ N ∈ Set.Ioc (0 : ℝ) 1) ∧
    Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (κ N * (N : ℝ))) Filter.atTop (nhds 0)

/-- Unapplied definitional formula for `DensityDecayCondition`. -/
theorem densityDecayCondition_def (κ : ℕ → ℝ) :
    DensityDecayCondition κ =
      ((∀ N : ℕ, κ N ∈ Set.Ioc (0 : ℝ) 1) ∧
        Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (κ N * (N : ℝ)))
          Filter.atTop (nhds 0)) := by
  rfl

/-- Characterization of `DensityDecayCondition`. -/
@[simp]
theorem densityDecayCondition_iff (κ : ℕ → ℝ) :
    DensityDecayCondition κ ↔
      (∀ N : ℕ, κ N ∈ Set.Ioc (0 : ℝ) 1) ∧
        Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (κ N * (N : ℝ)))
          Filter.atTop (nhds 0) := by
  rfl

/-- Positive witness: the constant unit density sequence `fun _ ↦ 1` satisfies
`DensityDecayCondition`. -/
theorem densityDecayCondition_const_one : DensityDecayCondition (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [densityDecayCondition_iff]
  refine ⟨fun _ ↦ ⟨zero_lt_one, le_rfl⟩, ?_⟩
  have h : (fun N : ℕ ↦ Real.log (N : ℝ) / ((1 : ℝ) * (N : ℝ))) =
      fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ) := by
    ext N
    rw [one_mul]
  rw [h]
  have hlo : (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) = fun x : ℝ ↦ Real.log x / x := by
    ext x
    rw [Real.rpow_one]
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    rw [← hlo]
    exact (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  exact hlim.comp tendsto_natCast_atTop_atTop

end Papers.arxiv_2507_00561

end

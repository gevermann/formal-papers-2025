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

public import PaperLib.Analysis.InnerProductSpace.CosineSimilarity
public import PaperLib.Optimization.GameTheory.HilbertVariationalSensitivity
public import Papers.arxiv_2507_00561.CoreGame
public import Papers.arxiv_2507_00561.CoreKernelOp
public import Papers.arxiv_2507_00561.CoreProg
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.CutNorm
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite

/-!
# Shared Definitions for Stochastic Graphon Games with Interventions

This module collects the shared definitions, standing assumptions, and canonical carrier aliases for
Neuman and Tuschmann, *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), using
standard Lean axioms:

1. Progressive stochastic action space $\mathcal{A}$, finite-network action space $\mathcal{A}^N$,
   and continuum profile space $\mathcal{A}^\infty$, built on `progMeasure` and `MeasureTheory.Lp`.
2. Kernels, graphons, cut norm, graphon operators, uniform partitions, step profiles, step
   graphons, and sparse network aggregates on canonical `TauCeti` and `PaperLib` carriers.
3. Nash equilibria and sampled adjacency matrices (weighted and simple).
4. Standing assumptions (`AssumptionU`, `AssumptionGraphon`, `AssumptionNetwork`, `AssumptionAx`,
   `AssumptionLipschitzGraphon`, `AssumptionU2`, `IsJointlyLipschitzUtility`).
5. Targeted intervention problems, optimal welfare values, grid sampling, and approximate network
   interventions.
6. Linear-quadratic utility, amplification factors, spectral radius assumptions, and externality
   proportionality assumptions.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace unitInterval

/-! ### 1. Progressive stochastic action space and continuum profile space -/

/-- Wrapper around `Set.Iic T × Ω` endowed with the progressive measurable space
`progMeasurableSpace ℱ T`, avoiding `MeasurableSpace` diamonds with the ambient product σ-algebra
on `Set.Iic T × Ω`. -/
@[ext]
structure ProgDomain (Ω : Type*) {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) where
  /-- Underlying time-sample pair `(t, ω) ∈ [0, T] × Ω`. -/
  toProd : Set.Iic T × Ω

/-- The progressive σ-algebra on `ProgDomain Ω ℱ T`, pulled back from
`progMeasurableSpace ℱ T`. -/
instance instMeasurableSpaceProgDomain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) : MeasurableSpace (ProgDomain Ω ℱ T) :=
  MeasurableSpace.comap ProgDomain.toProd (progMeasurableSpace ℱ T)

/-- `ProgDomain.toProd` is measurable from `ProgDomain Ω ℱ T` to `progMeasurableSpace ℱ T`. -/
theorem measurable_progDomain_toProd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    @Measurable (ProgDomain Ω ℱ T) (Set.Iic T × Ω)
      (instMeasurableSpaceProgDomain ℱ T) (progMeasurableSpace ℱ T)
      ProgDomain.toProd :=
  fun _ hS ↦ ⟨_, hS, rfl⟩

/-- `ProgDomain.mk` is measurable from `progMeasurableSpace ℱ T` to `ProgDomain Ω ℱ T`. -/
theorem measurable_progDomain_mk {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    @Measurable (Set.Iic T × Ω) (ProgDomain Ω ℱ T)
      (progMeasurableSpace ℱ T) (instMeasurableSpaceProgDomain ℱ T)
      ProgDomain.mk := by
  intro S hS
  rcases hS with ⟨U, hU, rfl⟩
  exact hU

/-- The progressive product measure on `ProgDomain Ω ℱ T`, obtained by pushing forward
`progMeasure ℱ P T` along `ProgDomain.mk`. -/
def progDomainMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) : Measure (ProgDomain Ω ℱ T) :=
  @Measure.map (Set.Iic T × Ω) (ProgDomain Ω ℱ T)
    (progMeasurableSpace ℱ T) (instMeasurableSpaceProgDomain ℱ T)
    ProgDomain.mk (progMeasure ℱ P T)

/-- Definitional formula for `progDomainMeasure`. -/
theorem progDomainMeasure_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    progDomainMeasure ℱ P T =
      @Measure.map (Set.Iic T × Ω) (ProgDomain Ω ℱ T)
        (progMeasurableSpace ℱ T) (instMeasurableSpaceProgDomain ℱ T)
        ProgDomain.mk (progMeasure ℱ P T) := by
  rfl

/-- `progDomainMeasure ℱ P T` is a finite measure whenever `P` is finite. -/
instance instIsFiniteMeasureProgDomainMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) :
    IsFiniteMeasure (progDomainMeasure ℱ P T) := by
  have : @IsFiniteMeasure (Set.Iic T × Ω) (progMeasurableSpace ℱ T)
      (progMeasure ℱ P T) :=
    isFiniteMeasure_progMeasure ℱ P T
  rw [progDomainMeasure_def]
  exact @Measure.isFiniteMeasure_map (Set.Iic T × Ω) (ProgDomain Ω ℱ T)
    (instMeasurableSpaceProgDomain ℱ T) (progMeasurableSpace ℱ T)
    (progMeasure ℱ P T) _ ProgDomain.mk

/-- The Hilbert space $\mathcal{A}$ of square-integrable progressively measurable actions on
$[0, T] \times \Omega$. -/
abbrev ActionSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :=
  Lp ℝ 2 (progDomainMeasure ℱ P T)

/-- The finite-network action space $\mathcal{A}^N$ for an $N$-player stochastic game. -/
abbrev NetworkActionSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (N : ℕ) :=
  Fin N → ActionSpace ℱ P T

/-- The continuum action profile space $\mathcal{A}^\infty = L^2([0, 1]; \mathcal{A})$. -/
abbrev ActionProfileSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :=
  Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval)

/-- Product inner product $\langle a, b \rangle_{\mathcal{A}^N} = \sum_{i=1}^N \langle a_i, b_i
\rangle_H$ on $N$-player action vectors. -/
def networkInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (a b : Fin N → H) : ℝ :=
  ∑ i : Fin N, ⟪a i, b i⟫_ℝ

/-- Definitional formula for `networkInner`. -/
theorem networkInner_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (a b : Fin N → H) :
    networkInner a b = ∑ i : Fin N, ⟪a i, b i⟫_ℝ := by
  rfl

/-- Squared product norm $\|a\|_{\mathcal{A}^N}^2 = \sum_{i=1}^N \|a_i\|_H^2$ on $N$-player action
vectors. -/
def networkNormSq {H : Type*} [NormedAddCommGroup H] {N : ℕ} (a : Fin N → H) : ℝ :=
  ∑ i : Fin N, ‖a i‖ ^ 2

/-- Definitional formula for `networkNormSq`. -/
theorem networkNormSq_def {H : Type*} [NormedAddCommGroup H] {N : ℕ} (a : Fin N → H) :
    networkNormSq a = ∑ i : Fin N, ‖a i‖ ^ 2 := by
  rfl

/-- Set $\mathcal{A}_{ad}^N = \prod_{i=1}^N S_i$ of admissible action vectors in an $N$-player
network game. -/
def admissibleNetworkProfiles {H : Type*} {N : ℕ} (S : Fin N → Set H) : Set (Fin N → H) :=
  {a | ∀ i, a i ∈ S i}

/-- Definitional formula for `admissibleNetworkProfiles`. -/
theorem admissibleNetworkProfiles_def {H : Type*} {N : ℕ} (S : Fin N → Set H) :
    admissibleNetworkProfiles S = {a | ∀ i, a i ∈ S i} := by
  rfl

/-- Membership characterization for `admissibleNetworkProfiles`. -/
@[simp]
theorem mem_admissibleNetworkProfiles_iff {H : Type*} {N : ℕ} (S : Fin N → Set H)
    (a : Fin N → H) :
    a ∈ admissibleNetworkProfiles S ↔ ∀ i, a i ∈ S i := by
  rfl

/-- Set $\mathcal{A}_{ad}^\infty$ of admissible continuum action profiles in $L^2([0, 1]; H)$. -/
def admissibleGraphonProfiles {H : Type*} [NormedAddCommGroup H] (S : unitInterval → Set H) :
    Set (Lp H 2 (volume : Measure unitInterval)) :=
  {a | ∀ᵐ x ∂volume, a x ∈ S x}

/-- Definitional formula for `admissibleGraphonProfiles`. -/
theorem admissibleGraphonProfiles_def {H : Type*} [NormedAddCommGroup H]
    (S : unitInterval → Set H) :
    admissibleGraphonProfiles S = {a | ∀ᵐ x ∂volume, a x ∈ S x} := by
  rfl

/-- Membership characterization for `admissibleGraphonProfiles`. -/
@[simp]
theorem mem_admissibleGraphonProfiles_iff {H : Type*} [NormedAddCommGroup H]
    (S : unitInterval → Set H) (a : Lp H 2 (volume : Measure unitInterval)) :
    a ∈ admissibleGraphonProfiles S ↔ ∀ᵐ x ∂volume, a x ∈ S x := by
  rfl

/-- Closed norm ball $\mathcal{A}_M = \{a \in H \mid \|a\| \le M\}$ of radius `M`. -/
def boundedActionBall {H : Type*} [NormedAddCommGroup H] (M : ℝ) : Set H :=
  Metric.closedBall 0 M

/-- Definitional formula for `boundedActionBall`. -/
theorem boundedActionBall_def {H : Type*} [NormedAddCommGroup H] (M : ℝ) :
    boundedActionBall (H := H) M = Metric.closedBall 0 M := by
  rfl

/-- Membership characterization for `boundedActionBall`. -/
@[simp]
theorem mem_boundedActionBall_iff {H : Type*} [NormedAddCommGroup H] {M : ℝ} {a : H} :
    a ∈ boundedActionBall M ↔ ‖a‖ ≤ M := by
  simp [boundedActionBall, Metric.mem_closedBall, dist_zero_right]

/-! ### 2. Kernels, graphons, cut norm, operators, partitions, and step representations -/

/-- Space $\mathcal{W}$ of bounded symmetric measurable kernels on $[0, 1]^2$. -/
abbrev KernelSpace :=
  TauCeti.DenseGraphLimits.SymmKernel unitInterval (volume : Measure unitInterval)

/-- Space $\mathcal{W}_0$ of graphons on $[0, 1]^2$. -/
abbrev GraphonSpace :=
  TauCeti.DenseGraphLimits.Graphon unitInterval (volume : Measure unitInterval)

/-- Cut norm $\|K\|_\Box$ of a symmetric kernel on $[0, 1]^2$. -/
abbrev graphonCutNorm (K : KernelSpace) : ℝ :=
  TauCeti.DenseGraphLimits.cutNorm (volume : Measure unitInterval) K

/-- Definitional formula for `graphonCutNorm`. -/
theorem graphonCutNorm_def (K : KernelSpace) :
    graphonCutNorm K = TauCeti.DenseGraphLimits.cutNorm (volume : Measure unitInterval) K := by
  rfl

/-- Integral operator $\boldsymbol{W}$ on $L^2([0, 1], \mathbb{R})$ induced by a kernel. -/
abbrev graphonOp (K : KernelSpace) :=
  kernelIntegralCLM K

/-- Definitional formula for `graphonOp`. -/
theorem graphonOp_def (K : KernelSpace) :
    graphonOp K = kernelIntegralCLM K := by
  rfl

/-- Vector-valued integral operator $\boldsymbol{W}$ on $L^2([0, 1]; H)$ induced by a kernel. -/
abbrev graphonActionOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : KernelSpace) :=
  kernelVectorL2CLM H K

/-- Definitional formula for `graphonActionOp`. -/
theorem graphonActionOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : KernelSpace) :
    graphonActionOp (H := H) K = kernelVectorL2CLM H K := by
  rfl

/-- Largest eigenvalue $\lambda_1(\boldsymbol{W})$ of the kernel integral operator. -/
abbrev graphonLargestEigenvalue (K : KernelSpace) : ℝ :=
  kernelLargestEigenvalue K

/-- Definitional formula for `graphonLargestEigenvalue`. -/
theorem graphonLargestEigenvalue_def (K : KernelSpace) :
    graphonLargestEigenvalue K = kernelLargestEigenvalue K := by
  rfl

/-- The $i$-th cell $\mathcal{P}_i^N$ of the uniform $N$-partition of $[0, 1]$. -/
abbrev uniformPartitionCell (N : ℕ) [NeZero N] (i : Fin N) : Set unitInterval :=
  TauCeti.unitInterval.cellFin N ⁻¹' ({i} : Set (Fin N))

/-- Definitional formula for `uniformPartitionCell`. -/
theorem uniformPartitionCell_def (N : ℕ) [NeZero N] (i : Fin N) :
    uniformPartitionCell N i = TauCeti.unitInterval.cellFin N ⁻¹' ({i} : Set (Fin N)) := by
  rfl

/-- Step symmetric kernel $W_{G^N} \in \mathcal{W}$ associated to a symmetric matrix `G`. -/
abbrev stepKernel {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    KernelSpace :=
  symmKernelOfSymmMatrix G hG

/-- Definitional formula for `stepKernel`. -/
theorem stepKernel_def {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    stepKernel G hG = symmKernelOfSymmMatrix G hG := by
  rfl

/-- Step graphon $W_{G^N} \in \mathcal{W}_0$ associated to a `[0, 1]`-valued symmetric matrix
`G`. -/
abbrev stepGraphon {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (hmem : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) : GraphonSpace :=
  graphonOfSymmMatrix G hG hmem

/-- Definitional formula for `stepGraphon`. -/
theorem stepGraphon_def {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (hmem : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    stepGraphon G hG hmem = graphonOfSymmMatrix G hG hmem := by
  rfl

/-- Sparsity-rescaled local aggregate $z^{i,N}(a) = \frac{1}{\kappa N} \sum_j G_{ij} a_j$. -/
def sparseNetworkAggregate {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (κ : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) (i : Fin N) : H :=
  networkAggregate (κ⁻¹ • G) a i

/-- Unapplied definitional formula for `sparseNetworkAggregate`. -/
theorem sparseNetworkAggregate_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (κ : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) :
    sparseNetworkAggregate κ G a = fun i ↦ networkAggregate (κ⁻¹ • G) a i := by
  rfl

/-- Evaluation formula for `sparseNetworkAggregate`. -/
@[simp]
theorem sparseNetworkAggregate_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (κ : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) (i : Fin N) :
    sparseNetworkAggregate κ G a i = networkAggregate (κ⁻¹ • G) a i := by
  rfl

/-! ### 3. Nash equilibria and sampled adjacency matrices -/

/-- Weighted adjacency matrix `(W (x i) (x j))_{i,j}` sampled from a graphon `W` at points `x`. -/
def weightedSampleMatrix (W : GraphonSpace) {N : ℕ} (x : Fin N → unitInterval) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ W (x i) (x j)

/-- Definitional formula for `weightedSampleMatrix`. -/
theorem weightedSampleMatrix_def (W : GraphonSpace) {N : ℕ} (x : Fin N → unitInterval) :
    weightedSampleMatrix W x = Matrix.of fun i j ↦ W (x i) (x j) := by
  rfl

/-- Entry evaluation formula for `weightedSampleMatrix`. -/
@[simp]
theorem weightedSampleMatrix_apply (W : GraphonSpace) {N : ℕ} (x : Fin N → unitInterval)
    (i j : Fin N) :
    weightedSampleMatrix W x i j = W (x i) (x j) := by
  rfl

/-- Real `{0, 1}`-valued adjacency matrix of a finite simple graph `G` on `Fin N`. -/
def simpleGraphMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then 1 else 0

/-- Definitional formula for `simpleGraphMatrix`. -/
theorem simpleGraphMatrix_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    simpleGraphMatrix G = Matrix.of fun i j ↦ if G.Adj i j then 1 else 0 := by
  rfl

/-- Entry evaluation formula for `simpleGraphMatrix`. -/
@[simp]
theorem simpleGraphMatrix_apply {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    simpleGraphMatrix G i j = if G.Adj i j then 1 else 0 := by
  rfl

/-! ### 4. Standing assumptions -/

/-- Regularity and strong concavity of the universal utility functional `U` in the action argument,
with Lipschitz continuity of its Gâteaux gradient in the aggregate and heterogeneity arguments. -/
def AssumptionU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ) (α_U ℓ_U ℓ_θ : ℝ) : Prop :=
  0 < α_U ∧ 0 ≤ ℓ_U ∧ 0 ≤ ℓ_θ ∧
    ∃ gradA : H → H → H → H,
      (∀ z θ, StrongConcaveOn Set.univ α_U (fun a ↦ U a z θ)) ∧
      (∀ a z θ, HasGateauxDerivAt (fun a' ↦ U a' z θ) (innerSL ℝ (gradA a z θ)) a) ∧
      (∀ z θ, Continuous (fun a ↦ gradA a z θ)) ∧
      (∀ a z₁ z₂ θ, ‖gradA a z₁ θ - gradA a z₂ θ‖ ≤ ℓ_U * ‖z₁ - z₂‖) ∧
      (∀ a z θ₁ θ₂, ‖gradA a z θ₁ - gradA a z θ₂‖ ≤ ℓ_θ * ‖θ₁ - θ₂‖)

/-- Unapplied definitional formula for `AssumptionU`. -/
theorem assumptionU_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ) (α_U ℓ_U ℓ_θ : ℝ) :
    AssumptionU U α_U ℓ_U ℓ_θ =
      (0 < α_U ∧ 0 ≤ ℓ_U ∧ 0 ≤ ℓ_θ ∧
        ∃ gradA : H → H → H → H,
          (∀ z θ, StrongConcaveOn Set.univ α_U (fun a ↦ U a z θ)) ∧
          (∀ a z θ, HasGateauxDerivAt (fun a' ↦ U a' z θ) (innerSL ℝ (gradA a z θ)) a) ∧
          (∀ z θ, Continuous (fun a ↦ gradA a z θ)) ∧
          (∀ a z₁ z₂ θ, ‖gradA a z₁ θ - gradA a z₂ θ‖ ≤ ℓ_U * ‖z₁ - z₂‖) ∧
          (∀ a z θ₁ θ₂, ‖gradA a z θ₁ - gradA a z θ₂‖ ≤ ℓ_θ * ‖θ₁ - θ₂‖)) := by
  rfl

/-- Characterization of `AssumptionU`. -/
@[simp]
theorem assumptionU_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ) (α_U ℓ_U ℓ_θ : ℝ) :
    AssumptionU U α_U ℓ_U ℓ_θ ↔
      0 < α_U ∧ 0 ≤ ℓ_U ∧ 0 ≤ ℓ_θ ∧
        ∃ gradA : H → H → H → H,
          (∀ z θ, StrongConcaveOn Set.univ α_U (fun a ↦ U a z θ)) ∧
          (∀ a z θ, HasGateauxDerivAt (fun a' ↦ U a' z θ) (innerSL ℝ (gradA a z θ)) a) ∧
          (∀ z θ, Continuous (fun a ↦ gradA a z θ)) ∧
          (∀ a z₁ z₂ θ, ‖gradA a z₁ θ - gradA a z₂ θ‖ ≤ ℓ_U * ‖z₁ - z₂‖) ∧
          (∀ a z θ₁ θ₂, ‖gradA a z θ₁ - gradA a z θ₂‖ ≤ ℓ_θ * ‖θ₁ - θ₂‖) := by
  rfl

/-- Standing admissibility assumption for a continuum graphon game: each action set `S x` is
nonempty, convex, and closed, and the pointwise maximizers at some reference pair `(z₀, θ₀)` form
an `L^2([0, 1]; H)` profile. -/
def AssumptionGraphon {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : unitInterval → Set H) (U : H → H → H → ℝ) : Prop :=
  (∀ x, (S x).Nonempty ∧ Convex ℝ (S x) ∧ IsClosed (S x)) ∧
    ∃ (z₀ θ₀ : H) (a₀ : Lp H 2 (volume : Measure unitInterval)),
      ∀ᵐ x ∂volume, a₀ x ∈ S x ∧ IsMaxOn (fun b ↦ U b z₀ θ₀) (S x) (a₀ x)

/-- Unapplied definitional formula for `AssumptionGraphon`. -/
theorem assumptionGraphon_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : unitInterval → Set H) (U : H → H → H → ℝ) :
    AssumptionGraphon S U =
      ((∀ x, (S x).Nonempty ∧ Convex ℝ (S x) ∧ IsClosed (S x)) ∧
        ∃ (z₀ θ₀ : H) (a₀ : Lp H 2 (volume : Measure unitInterval)),
          ∀ᵐ x ∂volume, a₀ x ∈ S x ∧ IsMaxOn (fun b ↦ U b z₀ θ₀) (S x) (a₀ x)) := by
  rfl

/-- Characterization of `AssumptionGraphon`. -/
@[simp]
theorem assumptionGraphon_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : unitInterval → Set H) (U : H → H → H → ℝ) :
    AssumptionGraphon S U ↔
      (∀ x, (S x).Nonempty ∧ Convex ℝ (S x) ∧ IsClosed (S x)) ∧
        ∃ (z₀ θ₀ : H) (a₀ : Lp H 2 (volume : Measure unitInterval)),
          ∀ᵐ x ∂volume, a₀ x ∈ S x ∧ IsMaxOn (fun b ↦ U b z₀ θ₀) (S x) (a₀ x) := by
  rfl

/-- Standing admissibility assumption for an $N$-player network game: each action set `S i` is
nonempty, convex, and closed. -/
def AssumptionNetwork {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (S : Fin N → Set H) : Prop :=
  ∀ i, (S i).Nonempty ∧ Convex ℝ (S i) ∧ IsClosed (S i)

/-- Unapplied definitional formula for `AssumptionNetwork`. -/
theorem assumptionNetwork_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (S : Fin N → Set H) :
    AssumptionNetwork S = (∀ i, (S i).Nonempty ∧ Convex ℝ (S i) ∧ IsClosed (S i)) := by
  rfl

/-- Characterization of `AssumptionNetwork`. -/
@[simp]
theorem assumptionNetwork_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (S : Fin N → Set H) :
    AssumptionNetwork S ↔ ∀ i, (S i).Nonempty ∧ Convex ℝ (S i) ∧ IsClosed (S i) := by
  rfl

/-- Uniform boundedness of the admissible action sets inside the closed ball of radius `M`. -/
def AssumptionAx {H : Type*} [NormedAddCommGroup H] (S : unitInterval → Set H) (M : ℝ) : Prop :=
  ∀ x, S x ⊆ boundedActionBall M

/-- Unapplied definitional formula for `AssumptionAx`. -/
theorem assumptionAx_def {H : Type*} [NormedAddCommGroup H] (S : unitInterval → Set H) (M : ℝ) :
    AssumptionAx S M = (∀ x, S x ⊆ boundedActionBall M) := by
  rfl

/-- Characterization of `AssumptionAx`. -/
@[simp]
theorem assumptionAx_iff {H : Type*} [NormedAddCommGroup H] (S : unitInterval → Set H) (M : ℝ) :
    AssumptionAx S M ↔ ∀ x, S x ⊆ boundedActionBall M := by
  rfl

/-- Blockwise Lipschitz continuity of a graphon `W` with Lipschitz constant `L` and `K + 1`
interval blocks. -/
abbrev AssumptionLipschitzGraphon (L : ℝ) (K : ℕ) (W : GraphonSpace) : Prop :=
  IsBlockwiseLipschitzKernel L K (fun x y ↦ W x y)

/-- Unapplied definitional formula for `AssumptionLipschitzGraphon`. -/
theorem assumptionLipschitzGraphon_def (L : ℝ) (K : ℕ) (W : GraphonSpace) :
    AssumptionLipschitzGraphon L K W =
      IsBlockwiseLipschitzKernel L K (fun x y ↦ W x y) := by
  rfl

/-- Characterization of `AssumptionLipschitzGraphon`. -/
theorem assumptionLipschitzGraphon_iff (L : ℝ) (K : ℕ) (W : GraphonSpace) :
    AssumptionLipschitzGraphon L K W ↔
      IsBlockwiseLipschitzKernel L K (fun x y ↦ W x y) := by
  rfl

private theorem exists_ne_mem_of_isIntervalPartition {K : ℕ}
    {P : Fin (K + 1) → Set unitInterval} (hP : IsIntervalPartition K P) :
    ∃ (k : Fin (K + 1)) (x x' : unitInterval), x ∈ P k ∧ x' ∈ P k ∧ x ≠ x' := by
  have hKpos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  let pt : Fin (K + 2) → unitInterval := fun i ↦
    ⟨(i : ℝ) / (K + 1 : ℝ), by
      constructor
      · positivity
      · rw [div_le_one hKpos]
        exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have hval : ((i : ℝ) / (K + 1 : ℝ)) = (j : ℝ) / (K + 1 : ℝ) := congrArg Subtype.val hij
    have hnat : (i : ℝ) = (j : ℝ) := by
      have := congrArg (fun r ↦ r * (K + 1 : ℝ)) hval
      simpa [div_mul_cancel₀ _ hKpos.ne'] using this
    exact Fin.ext (by exact_mod_cast hnat)
  have hex : ∀ i : Fin (K + 2), ∃ k : Fin (K + 1), pt i ∈ P k := fun i ↦ by
    have hP' := (isIntervalPartition_iff K P).mp hP
    have hmem : pt i ∈ ⋃ k, P k := by rw [hP'.2.2]; exact Set.mem_univ _
    exact Set.mem_iUnion.mp hmem
  choose f hf using hex
  have hcard : Fintype.card (Fin (K + 1)) < Fintype.card (Fin (K + 2)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact ⟨f i, pt i, pt j, hf i, hfeq ▸ hf j, fun h ↦ hij (hpt_inj h)⟩

/-- Any blockwise `L`-Lipschitz kernel on `[0, 1]²` automatically satisfies `0 ≤ L`. -/
theorem IsBlockwiseLipschitzKernel.nonneg_L {L : ℝ} {K : ℕ} {W : unitInterval → unitInterval → ℝ}
    (hW : IsBlockwiseLipschitzKernel L K W) : 0 ≤ L := by
  rcases (isBlockwiseLipschitzKernel_iff L K W).mp hW with ⟨P, hP, hLip⟩
  obtain ⟨k, x, x', hx, hx', hne⟩ := exists_ne_mem_of_isIntervalPartition hP
  have hdist : 0 < |(x : ℝ) - (x' : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
  have hle := hLip k k x hx x' hx' x hx x hx
  simp only [sub_self, abs_zero, add_zero] at hle
  have h0 : 0 ≤ L * |(x : ℝ) - (x' : ℝ)| := (abs_nonneg _).trans hle
  exact nonneg_of_mul_nonneg_left h0 hdist

/-- `AssumptionLipschitzGraphon L K W` automatically implies `0 ≤ L`. -/
theorem AssumptionLipschitzGraphon.nonneg_L {L : ℝ} {K : ℕ} {W : GraphonSpace}
    (hW : AssumptionLipschitzGraphon L K W) : 0 ≤ L :=
  IsBlockwiseLipschitzKernel.nonneg_L hW

/-- Any blockwise `L`-Lipschitz profile on `[0, 1]` automatically satisfies `0 ≤ L`. -/
theorem IsBlockwiseLipschitzProfile.nonneg_L {E : Type*} [NormedAddCommGroup E] {L : ℝ} {K : ℕ}
    {f : unitInterval → E} (hf : IsBlockwiseLipschitzProfile L K f) : 0 ≤ L := by
  rcases (isBlockwiseLipschitzProfile_iff L K f).mp hf with ⟨P, hP, hLip⟩
  obtain ⟨k, x, x', hx, hx', hne⟩ := exists_ne_mem_of_isIntervalPartition hP
  have hdist : 0 < |(x : ℝ) - (x' : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
  have h0 : 0 ≤ L * |(x : ℝ) - (x' : ℝ)| := (norm_nonneg _).trans (hLip k x hx x' hx')
  exact nonneg_of_mul_nonneg_left h0 hdist

/-- Additional upper-boundedness, local Lipschitz continuity, strong concavity in the
heterogeneity parameter `θ`, gradient Lipschitz bounds, and contraction condition on `U`. -/
def AssumptionU2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ) (W : GraphonSpace) (M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ) : Prop :=
  (∃ C : ℝ, ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ : H, U a z θ ≤ C) ∧
  0 ≤ ℓ₀ ∧
  (∀ M' : ℝ, 0 ≤ M' →
    ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
      ∀ θ₁ ∈ boundedActionBall M', ∀ θ₂ ∈ boundedActionBall M',
        |U a z θ₁ - U a z θ₂| ≤ ℓ₀ * (1 + M') * ‖θ₁ - θ₂‖) ∧
  0 < β_U ∧ 0 ≤ ℓ_a ∧ 0 ≤ ℓ_z ∧
  (∃ gradθ : H → H → H → H,
    (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
      StrongConcaveOn Set.univ β_U (fun θ ↦ U a z θ)) ∧
    (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
      HasGateauxDerivAt (fun θ' ↦ U a z θ') (innerSL ℝ (gradθ a z θ)) θ) ∧
    (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
      Continuous (fun θ ↦ gradθ a z θ)) ∧
    (∀ a₁ ∈ boundedActionBall M, ∀ a₂ ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
      ‖gradθ a₁ z θ - gradθ a₂ z θ‖ ≤ ℓ_a * ‖a₁ - a₂‖) ∧
    (∀ a ∈ boundedActionBall M, ∀ z₁ ∈ boundedActionBall M, ∀ z₂ ∈ boundedActionBall M, ∀ θ,
      ‖gradθ a z₁ θ - gradθ a z₂ θ‖ ≤ ℓ_z * ‖z₁ - z₂‖)) ∧
  max ((ℓ_a + ℓ_z * kernelLargestEigenvalue W.toSymmKernel) / β_U)
    (ℓ_θ / (α_U - ℓ_U * kernelLargestEigenvalue W.toSymmKernel)) ≤ 1

/-- Unapplied definitional formula for `AssumptionU2`. -/
theorem assumptionU2_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ) (W : GraphonSpace) (M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ) :
    AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z =
      ((∃ C : ℝ, ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ : H, U a z θ ≤ C) ∧
      0 ≤ ℓ₀ ∧
      (∀ M' : ℝ, 0 ≤ M' →
        ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
          ∀ θ₁ ∈ boundedActionBall M', ∀ θ₂ ∈ boundedActionBall M',
            |U a z θ₁ - U a z θ₂| ≤ ℓ₀ * (1 + M') * ‖θ₁ - θ₂‖) ∧
      0 < β_U ∧ 0 ≤ ℓ_a ∧ 0 ≤ ℓ_z ∧
      (∃ gradθ : H → H → H → H,
        (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
          StrongConcaveOn Set.univ β_U (fun θ ↦ U a z θ)) ∧
        (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
          HasGateauxDerivAt (fun θ' ↦ U a z θ') (innerSL ℝ (gradθ a z θ)) θ) ∧
        (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
          Continuous (fun θ ↦ gradθ a z θ)) ∧
        (∀ a₁ ∈ boundedActionBall M, ∀ a₂ ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
          ‖gradθ a₁ z θ - gradθ a₂ z θ‖ ≤ ℓ_a * ‖a₁ - a₂‖) ∧
        (∀ a ∈ boundedActionBall M, ∀ z₁ ∈ boundedActionBall M, ∀ z₂ ∈ boundedActionBall M, ∀ θ,
          ‖gradθ a z₁ θ - gradθ a z₂ θ‖ ≤ ℓ_z * ‖z₁ - z₂‖)) ∧
      max ((ℓ_a + ℓ_z * kernelLargestEigenvalue W.toSymmKernel) / β_U)
        (ℓ_θ / (α_U - ℓ_U * kernelLargestEigenvalue W.toSymmKernel)) ≤ 1) := by
  rfl

/-- Characterization of `AssumptionU2`. -/
@[simp]
theorem assumptionU2_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ) (W : GraphonSpace) (M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ) :
    AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z ↔
      (∃ C : ℝ, ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ : H, U a z θ ≤ C) ∧
      0 ≤ ℓ₀ ∧
      (∀ M' : ℝ, 0 ≤ M' →
        ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
          ∀ θ₁ ∈ boundedActionBall M', ∀ θ₂ ∈ boundedActionBall M',
            |U a z θ₁ - U a z θ₂| ≤ ℓ₀ * (1 + M') * ‖θ₁ - θ₂‖) ∧
      0 < β_U ∧ 0 ≤ ℓ_a ∧ 0 ≤ ℓ_z ∧
      (∃ gradθ : H → H → H → H,
        (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
          StrongConcaveOn Set.univ β_U (fun θ ↦ U a z θ)) ∧
        (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
          HasGateauxDerivAt (fun θ' ↦ U a z θ') (innerSL ℝ (gradθ a z θ)) θ) ∧
        (∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
          Continuous (fun θ ↦ gradθ a z θ)) ∧
        (∀ a₁ ∈ boundedActionBall M, ∀ a₂ ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
          ‖gradθ a₁ z θ - gradθ a₂ z θ‖ ≤ ℓ_a * ‖a₁ - a₂‖) ∧
        (∀ a ∈ boundedActionBall M, ∀ z₁ ∈ boundedActionBall M, ∀ z₂ ∈ boundedActionBall M, ∀ θ,
          ‖gradθ a z₁ θ - gradθ a z₂ θ‖ ≤ ℓ_z * ‖z₁ - z₂‖)) ∧
      max ((ℓ_a + ℓ_z * kernelLargestEigenvalue W.toSymmKernel) / β_U)
        (ℓ_θ / (α_U - ℓ_U * kernelLargestEigenvalue W.toSymmKernel)) ≤ 1 := by
  rfl

/-- Joint Lipschitz continuity of the utility functional `U` in `(a, z, θ)` with respect to the
Euclidean product norm. -/
def IsJointlyLipschitzUtility {H : Type*} [NormedAddCommGroup H]
    (U : H → H → H → ℝ) (L_U : ℝ) : Prop :=
  0 ≤ L_U ∧ ∀ a₁ a₂ z₁ z₂ θ₁ θ₂,
    |U a₁ z₁ θ₁ - U a₂ z₂ θ₂| ≤
      L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2)

/-- Unapplied definitional formula for `IsJointlyLipschitzUtility`. -/
theorem isJointlyLipschitzUtility_def {H : Type*} [NormedAddCommGroup H]
    (U : H → H → H → ℝ) (L_U : ℝ) :
    IsJointlyLipschitzUtility U L_U =
      (0 ≤ L_U ∧ ∀ a₁ a₂ z₁ z₂ θ₁ θ₂,
        |U a₁ z₁ θ₁ - U a₂ z₂ θ₂| ≤
          L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2)) := by
  rfl

/-- Characterization of `IsJointlyLipschitzUtility`. -/
@[simp]
theorem isJointlyLipschitzUtility_iff {H : Type*} [NormedAddCommGroup H]
    (U : H → H → H → ℝ) (L_U : ℝ) :
    IsJointlyLipschitzUtility U L_U ↔
      0 ≤ L_U ∧ ∀ a₁ a₂ z₁ z₂ θ₁ θ₂,
        |U a₁ z₁ θ₁ - U a₂ z₂ θ₂| ≤
          L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) := by
  rfl

/-! ### 5. Targeted interventions and approximate network interventions -/

/-- Optimal average welfare $T^N_{\mathrm{opt}}$ attainable over budget-feasible interventions in
an $N$-player network game. -/
noncomputable def optimalNetworkWelfare {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (C_B : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (θHat aHat : Fin N → H),
    (N : ℝ)⁻¹ * ∑ i, ‖θHat i‖ ^ 2 ≤ C_B ∧
    IsNetworkNashEquilibrium S U (θ + θHat) G aHat ∧
    v = networkWelfare U G (θ + θHat) aHat}

/-- Definitional formula for `optimalNetworkWelfare`. -/
theorem optimalNetworkWelfare_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (C_B : ℝ) :
    optimalNetworkWelfare S U θ G C_B =
      sSup {v : ℝ | ∃ (θHat aHat : Fin N → H),
        (N : ℝ)⁻¹ * ∑ i, ‖θHat i‖ ^ 2 ≤ C_B ∧
        IsNetworkNashEquilibrium S U (θ + θHat) G aHat ∧
        v = networkWelfare U G (θ + θHat) aHat} := by
  rfl

/-- Optimal average welfare $T_{\mathrm{opt}}$ attainable over budget-feasible interventions in a
continuum graphon game. -/
noncomputable def optimalGraphonWelfare {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : unitInterval → Set H)
    (U : H → H → H → ℝ) (θ : Lp H 2 (volume : Measure unitInterval))
    (K : KernelSpace) (C_B : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (θHat aHat : Lp H 2 (volume : Measure unitInterval)),
    ‖θHat‖ ^ 2 ≤ C_B ∧
    IsGraphonNashEquilibrium S U (θ + θHat) K aHat ∧
    v = graphonWelfare U K (θ + θHat) aHat}

/-- Definitional formula for `optimalGraphonWelfare`. -/
theorem optimalGraphonWelfare_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : unitInterval → Set H)
    (U : H → H → H → ℝ) (θ : Lp H 2 (volume : Measure unitInterval))
    (K : KernelSpace) (C_B : ℝ) :
    optimalGraphonWelfare S U θ K C_B =
      sSup {v : ℝ | ∃ (θHat aHat : Lp H 2 (volume : Measure unitInterval)),
        ‖θHat‖ ^ 2 ≤ C_B ∧
        IsGraphonNashEquilibrium S U (θ + θHat) K aHat ∧
        v = graphonWelfare U K (θ + θHat) aHat} := by
  rfl

/-- The right endpoint $(i + 1) / N \in [0, 1]$ of the $i$-th uniform partition cell. -/
def gridPoint (N : ℕ) [NeZero N] (i : Fin N) : unitInterval :=
  ⟨((i : ℕ) + 1 : ℝ) / (N : ℝ), by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    refine ⟨div_nonneg (by positivity) hN.le, (div_le_one hN).mpr ?_⟩
    exact_mod_cast Nat.succ_le_of_lt i.isLt⟩

/-- Real coercion of `gridPoint`. -/
@[simp]
theorem gridPoint_coe (N : ℕ) [NeZero N] (i : Fin N) :
    (gridPoint N i : ℝ) = ((i : ℕ) + 1 : ℝ) / (N : ℝ) := by
  rfl

/-- Discretized $N$-player intervention obtained by evaluating `f` at the grid points
`gridPoint N i`. -/
def sampledIntervention {H : Type*} (N : ℕ) [NeZero N] (f : unitInterval → H) : Fin N → H :=
  fun i ↦ f (gridPoint N i)

/-- Unapplied definitional formula for `sampledIntervention`. -/
theorem sampledIntervention_def {H : Type*} (N : ℕ) [NeZero N] (f : unitInterval → H) :
    sampledIntervention N f = fun i ↦ f (gridPoint N i) := by
  rfl

/-- Coordinate evaluation formula for `sampledIntervention`. -/
@[simp]
theorem sampledIntervention_apply {H : Type*} (N : ℕ) [NeZero N] (f : unitInterval → H)
    (i : Fin N) :
    sampledIntervention N f i = f (gridPoint N i) := by
  rfl

/-- Normalized approximate network intervention $\bar\theta_W^N$ built from a continuum intervention
`θBar` and a pointwise representative `f` so that its $L^2$-norm matches `‖θBar‖` whenever
nonzero. -/
noncomputable def approxNetworkIntervention {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (N : ℕ) [NeZero N]
    (θBar : Lp H 2 (volume : Measure unitInterval)) (f : unitInterval → H) : Fin N → H :=
  (if ‖stepProfile (sampledIntervention N f)‖ = 0 then (0 : ℝ)
    else ‖θBar‖ / ‖stepProfile (sampledIntervention N f)‖) •
    sampledIntervention N f

/-- Unapplied definitional formula for `approxNetworkIntervention`. -/
theorem approxNetworkIntervention_def {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (N : ℕ) [NeZero N]
    (θBar : Lp H 2 (volume : Measure unitInterval)) (f : unitInterval → H) :
    approxNetworkIntervention N θBar f =
      (if ‖stepProfile (sampledIntervention N f)‖ = 0 then (0 : ℝ)
        else ‖θBar‖ / ‖stepProfile (sampledIntervention N f)‖) •
        sampledIntervention N f := by
  rfl

/-- Coordinate evaluation formula for `approxNetworkIntervention`. -/
@[simp]
theorem approxNetworkIntervention_apply {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (N : ℕ) [NeZero N]
    (θBar : Lp H 2 (volume : Measure unitInterval)) (f : unitInterval → H) (i : Fin N) :
    approxNetworkIntervention N θBar f i =
      (if ‖stepProfile (sampledIntervention N f)‖ = 0 then (0 : ℝ)
        else ‖θBar‖ / ‖stepProfile (sampledIntervention N f)‖) •
        f (gridPoint N i) := by
  rfl

/-! ### 6. Linear-quadratic model definitions and assumptions -/

/-- Linear-quadratic utility functional
$U(a, z, \theta) = \langle a, \theta + \beta z \rangle - \frac{1}{2} \|a\|^2 + P(z, \theta)$. -/
def lqUtility {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) (a z θ : H) : ℝ :=
  ⟪a, θ + β • z⟫_ℝ - (1 / 2 : ℝ) * ‖a‖ ^ 2 + P z θ

/-- Unapplied definitional formula for `lqUtility`. -/
theorem lqUtility_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) :
    lqUtility β P = fun a z θ ↦ ⟪a, θ + β • z⟫_ℝ - (1 / 2 : ℝ) * ‖a‖ ^ 2 + P z θ := by
  rfl

/-- Evaluation formula for `lqUtility`. -/
@[simp]
theorem lqUtility_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) (a z θ : H) :
    lqUtility β P a z θ = ⟪a, θ + β • z⟫_ℝ - (1 / 2 : ℝ) * ‖a‖ ^ 2 + P z θ := by
  rfl

/-- Cosine similarity between elements of a real inner product space. -/
abbrev cosineSimilarity :=
  @InnerProductSpace.cosineSimilarity

/-- Network spectral amplification factor $\alpha_k^N = (1 - \beta \lambda_k / N)^{-2}$. -/
def networkAmplification (β : ℝ) (N : ℕ) (lam : ℝ) : ℝ :=
  (1 - β * lam / (N : ℝ))⁻¹ ^ 2

/-- Definitional formula for `networkAmplification`. -/
theorem networkAmplification_def (β : ℝ) (N : ℕ) (lam : ℝ) :
    networkAmplification β N lam = (1 - β * lam / (N : ℝ))⁻¹ ^ 2 := by
  rfl

/-- Graphon spectral amplification factor $\alpha_\lambda = (1 - \beta \lambda)^{-2}$. -/
def graphonAmplification (β : ℝ) (lam : ℝ) : ℝ :=
  (1 - β * lam)⁻¹ ^ 2

/-- Definitional formula for `graphonAmplification`. -/
theorem graphonAmplification_def (β : ℝ) (lam : ℝ) :
    graphonAmplification β lam = (1 - β * lam)⁻¹ ^ 2 := by
  rfl

/-- Every real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    G.IsHermitian :=
  (Matrix.conjTranspose_eq_transpose_of_trivial G).trans hG

/-- Spectral radius condition for the finite-network linear-quadratic game: `β * λ_i < N` for every
eigenvalue `λ_i` of the symmetric matrix `G` (coinciding with `β * λ_1(G) < N` when `β ≥ 0` and
ensuring positivity of all eigenvalues of `I - (β / N) G` for arbitrary `β ∈ ℝ`). -/
def AssumptionSpectralRadiusNetwork (β : ℝ) {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) : Prop :=
  ∀ i : Fin N, β * (isHermitian_of_isSymm hG).eigenvalues i < (N : ℝ)

/-- Unapplied definitional formula for `AssumptionSpectralRadiusNetwork`. -/
theorem assumptionSpectralRadiusNetwork_def (β : ℝ) {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) :
    AssumptionSpectralRadiusNetwork β G hG =
      (∀ i : Fin N, β * (isHermitian_of_isSymm hG).eigenvalues i < (N : ℝ)) := by
  rfl

/-- Characterization of `AssumptionSpectralRadiusNetwork`. -/
@[simp]
theorem assumptionSpectralRadiusNetwork_iff (β : ℝ) {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) :
    AssumptionSpectralRadiusNetwork β G hG ↔
      ∀ i : Fin N, β * (isHermitian_of_isSymm hG).eigenvalues i < (N : ℝ) := by
  rfl

/-- Spectral radius condition for the continuum linear-quadratic graphon game: `β * μ < 1` for
every spectral value `μ ∈ spectrum ℝ (graphonOp W.toSymmKernel)` (coinciding with
`β * λ_1(W) < 1` when `β ≥ 0` and ensuring invertibility and positivity of `I - β W` for arbitrary
`β ∈ ℝ`). -/
def AssumptionSpectralRadiusGraphon (β : ℝ) (W : GraphonSpace) : Prop :=
  ∀ μ ∈ spectrum ℝ (graphonOp W.toSymmKernel), β * μ < 1

/-- Unapplied definitional formula for `AssumptionSpectralRadiusGraphon`. -/
theorem assumptionSpectralRadiusGraphon_def (β : ℝ) (W : GraphonSpace) :
    AssumptionSpectralRadiusGraphon β W =
      (∀ μ ∈ spectrum ℝ (graphonOp W.toSymmKernel), β * μ < 1) := by
  rfl

/-- Characterization of `AssumptionSpectralRadiusGraphon`. -/
@[simp]
theorem assumptionSpectralRadiusGraphon_iff (β : ℝ) (W : GraphonSpace) :
    AssumptionSpectralRadiusGraphon β W ↔
      ∀ μ ∈ spectrum ℝ (graphonOp W.toSymmKernel), β * μ < 1 := by
  rfl

/-- Pure-externality proportionality and non-degeneracy assumption for the finite-network
linear-quadratic intervention problem (the first two clauses of `assum:property`; the
basis-dependent non-vanishing projection condition is stated alongside the eigenbasis). -/
def AssumptionExternalityNetwork {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (β : ℝ) (P : H → H → ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (θ : Fin N → H)
    (C_B w_tilde : ℝ) : Prop :=
  (∀ θ' a : Fin N → H,
    (∀ i, a i = θ' i + β • networkAggregate G a i) →
    (N : ℝ)⁻¹ * ∑ i : Fin N, P (networkAggregate G a i) (θ' i) = w_tilde * networkNormSq a) ∧
  ((w_tilde < -(2 * (N : ℝ))⁻¹ ∧ (N : ℝ)⁻¹ * networkNormSq θ > C_B) ∨
    w_tilde > -(2 * (N : ℝ))⁻¹)

/-- Unapplied definitional formula for `AssumptionExternalityNetwork`. -/
theorem assumptionExternalityNetwork_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β : ℝ) (P : H → H → ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → H) (C_B w_tilde : ℝ) :
    AssumptionExternalityNetwork β P G θ C_B w_tilde =
      ((∀ θ' a : Fin N → H,
        (∀ i, a i = θ' i + β • networkAggregate G a i) →
        (N : ℝ)⁻¹ * ∑ i : Fin N, P (networkAggregate G a i) (θ' i) = w_tilde * networkNormSq a) ∧
      ((w_tilde < -(2 * (N : ℝ))⁻¹ ∧ (N : ℝ)⁻¹ * networkNormSq θ > C_B) ∨
        w_tilde > -(2 * (N : ℝ))⁻¹)) := by
  rfl

/-- Characterization of `AssumptionExternalityNetwork`. -/
@[simp]
theorem assumptionExternalityNetwork_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (β : ℝ) (P : H → H → ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → H) (C_B w_tilde : ℝ) :
    AssumptionExternalityNetwork β P G θ C_B w_tilde ↔
      (∀ θ' a : Fin N → H,
        (∀ i, a i = θ' i + β • networkAggregate G a i) →
        (N : ℝ)⁻¹ * ∑ i : Fin N, P (networkAggregate G a i) (θ' i) = w_tilde * networkNormSq a) ∧
      ((w_tilde < -(2 * (N : ℝ))⁻¹ ∧ (N : ℝ)⁻¹ * networkNormSq θ > C_B) ∨
        w_tilde > -(2 * (N : ℝ))⁻¹) := by
  rfl

/-- Pure-externality integrability and proportionality identity (first clause of
`assum:property-graphon`): for every modified heterogeneity `θ'` and associated equilibrium
`a = θ' + β • W a`, `x ↦ P((W a)(x), θ'(x))` is integrable on `[0, 1]` with integral
`w_tilde * ‖a‖²`. -/
def AssumptionExternalityGraphonEq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace) (w_tilde : ℝ) : Prop :=
  ∀ θ' a : Lp H 2 (volume : Measure unitInterval),
    a = θ' + β • graphonActionOp W.toSymmKernel a →
    Integrable (fun x : unitInterval ↦ P (graphonActionOp W.toSymmKernel a x) (θ' x)) volume ∧
    ∫ x : unitInterval, P (graphonActionOp W.toSymmKernel a x) (θ' x) ∂volume =
      w_tilde * ‖a‖ ^ 2

/-- Characterization of `AssumptionExternalityGraphonEq`. -/
theorem assumptionExternalityGraphonEq_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace) (w_tilde : ℝ) :
    AssumptionExternalityGraphonEq β P W w_tilde ↔
      ∀ θ' a : Lp H 2 (volume : Measure unitInterval),
        a = θ' + β • graphonActionOp W.toSymmKernel a →
        Integrable (fun x : unitInterval ↦ P (graphonActionOp W.toSymmKernel a x) (θ' x)) volume ∧
        ∫ x : unitInterval, P (graphonActionOp W.toSymmKernel a x) (θ' x) ∂volume =
          w_tilde * ‖a‖ ^ 2 := by
  rfl

/-- Pure-externality proportionality and non-degeneracy assumption for the continuum graphon
linear-quadratic intervention problem (the first two clauses of `assum:property-graphon`,
including integrability of the pure externality integrand; the basis-dependent non-vanishing
projection condition is stated alongside the eigenbasis in `AssumptionGraphonNonzeroProj`). -/
def AssumptionExternalityGraphon {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (C_B w_tilde : ℝ) : Prop :=
  AssumptionExternalityGraphonEq β P W w_tilde ∧
  ((w_tilde < -(1 / 2 : ℝ) ∧ ‖θ‖ ^ 2 > C_B) ∨ w_tilde > -(1 / 2 : ℝ))

/-- Unapplied definitional formula for `AssumptionExternalityGraphon`. -/
theorem assumptionExternalityGraphon_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (C_B w_tilde : ℝ) :
    AssumptionExternalityGraphon β P W θ C_B w_tilde =
      (AssumptionExternalityGraphonEq β P W w_tilde ∧
      ((w_tilde < -(1 / 2 : ℝ) ∧ ‖θ‖ ^ 2 > C_B) ∨ w_tilde > -(1 / 2 : ℝ))) := by
  rfl

/-- Characterization of `AssumptionExternalityGraphon`. -/
theorem assumptionExternalityGraphon_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (C_B w_tilde : ℝ) :
    AssumptionExternalityGraphon β P W θ C_B w_tilde ↔
      (∀ θ' a : Lp H 2 (volume : Measure unitInterval),
        a = θ' + β • graphonActionOp W.toSymmKernel a →
        Integrable (fun x : unitInterval ↦ P (graphonActionOp W.toSymmKernel a x) (θ' x)) volume ∧
        ∫ x : unitInterval, P (graphonActionOp W.toSymmKernel a x) (θ' x) ∂volume =
          w_tilde * ‖a‖ ^ 2) ∧
      ((w_tilde < -(1 / 2 : ℝ) ∧ ‖θ‖ ^ 2 > C_B) ∨ w_tilde > -(1 / 2 : ℝ)) := by
  rfl

end Papers.arxiv_2507_00561

end

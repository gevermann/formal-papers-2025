module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Fischer, Claudio F. Paganini,
   "Causal Fermion Systems: Spacetime as the web of correlations of a many-body quantum system",
   arXiv:2504.19272 (v1), https://arxiv.org/abs/2504.19272, DOI:
   https://doi.org/10.1088/1361-6382/ae2379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.FiniteRankInertia
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Preliminaries on Causal Fermion Systems

Formalization of Section 2 ("Preliminaries: Causal Fermion Systems",
`main.tex:254-451`) of Fischer and Paganini (arXiv:2504.19272v1):

* **Operator set $\mathcal{F}_n$, regular points $\mathcal{F}_n^{\mathrm{reg}}$, and CFS tuple**:
  `cfsOperatorSet`, `cfsRegularSet`, and `CausalFermionSystem` (`def:cfs`, `main.tex:265-271`).
* **Local correlation pushforward and spacetime $M = \mathrm{supp}\,\rho$**:
  `localCorrelationPushforward`, `CausalFermionSystem.spacetime`, `spinSpace`, `spinProjection`,
  `physicalWaveFunction`, and `spinInnerProduct` (`main.tex:288-358`).
* **Causal structure**: `eigenvalueMultiset`, `IsSpacelike`, `IsTimelike`, `IsLightlike`
  (`def:causalstructure`, `main.tex:387-401`), plus trichotomy and symmetry.
* **Causal Lagrangian, causal action, constraints, and Euler–Lagrange function**:
  `causalLagrangian`, `causalAction`, `SatisfiesVolumeConstraint`, `SatisfiesTraceConstraint`,
  `SatisfiesBoundednessConstraint`, `eulerLagrangeFn` (`main.tex:407-442`),
  `causalLagrangian_eq_zero_iff_isSpacelike`, and a concrete witness showing non-transitivity of
  the causal relation (`main.tex:443`).

## Main declarations

* `Papers.arxiv_2504_19272.cfsOperatorSet`, `Papers.arxiv_2504_19272.cfsRegularSet`
* `Papers.arxiv_2504_19272.CausalFermionSystem`,
  `Papers.arxiv_2504_19272.CausalFermionSystem.spacetime`
* `Papers.arxiv_2504_19272.localCorrelationPushforward`
* `Papers.arxiv_2504_19272.spinSpace`, `Papers.arxiv_2504_19272.spinProjection`,
  `Papers.arxiv_2504_19272.physicalWaveFunction`, `Papers.arxiv_2504_19272.spinInnerProduct`
* `Papers.arxiv_2504_19272.eigenvalueMultiset`, `Papers.arxiv_2504_19272.IsSpacelike`,
  `Papers.arxiv_2504_19272.IsTimelike`, `Papers.arxiv_2504_19272.IsLightlike`
* `Papers.arxiv_2504_19272.causalLagrangian`, `Papers.arxiv_2504_19272.causalAction`,
  `Papers.arxiv_2504_19272.eulerLagrangeFn`
* `Papers.arxiv_2504_19272.causalLagrangian_eq_zero_iff_isSpacelike`
* `Papers.arxiv_2504_19272.exists_cfs_not_transitive_timelike`

## Source correspondence

* `main.tex`, Section 2 (`\label{sec:preliminaries}`, L254-451).

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped InnerProductSpace Polynomial Topology

namespace Papers.arxiv_2504_19272

section OperatorSet

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The set $\mathcal{F}_n \subset \mathcal{L}(\mathcal{H})$ of self-adjoint finite-rank
bounded linear operators on `H` having at most `n` positive and at most `n` negative eigenvalues
(counting multiplicities). -/
def cfsOperatorSet (n : ℕ) : Set (H →L[ℂ] H) :=
  {x : H →L[ℂ] H | IsSelfAdjoint x ∧ x.toLinearMap.HasFiniteRange ∧
    x.posEigenvalueCount ≤ n ∧ x.negEigenvalueCount ≤ n}

theorem cfsOperatorSet_def (n : ℕ) :
    cfsOperatorSet H n = {x : H →L[ℂ] H | IsSelfAdjoint x ∧ x.toLinearMap.HasFiniteRange ∧
      x.posEigenvalueCount ≤ n ∧ x.negEigenvalueCount ≤ n} := by
  rw [cfsOperatorSet]

@[simp, grind =]
theorem mem_cfsOperatorSet_iff (n : ℕ) (x : H →L[ℂ] H) :
    x ∈ cfsOperatorSet H n ↔ IsSelfAdjoint x ∧ x.toLinearMap.HasFiniteRange ∧
      x.posEigenvalueCount ≤ n ∧ x.negEigenvalueCount ≤ n :=
  Iff.rfl

/-- The subset $\mathcal{F}_n^{\mathrm{reg}} \subseteq \mathcal{F}_n$ of **regular points**,
having exactly `n` positive and `n` negative eigenvalues. -/
def cfsRegularSet (n : ℕ) : Set (H →L[ℂ] H) :=
  {x : H →L[ℂ] H | IsSelfAdjoint x ∧ x.toLinearMap.HasFiniteRange ∧
    x.posEigenvalueCount = n ∧ x.negEigenvalueCount = n}

theorem cfsRegularSet_def (n : ℕ) :
    cfsRegularSet H n = {x : H →L[ℂ] H | IsSelfAdjoint x ∧ x.toLinearMap.HasFiniteRange ∧
      x.posEigenvalueCount = n ∧ x.negEigenvalueCount = n} := by
  rw [cfsRegularSet]

@[simp, grind =]
theorem mem_cfsRegularSet_iff (n : ℕ) (x : H →L[ℂ] H) :
    x ∈ cfsRegularSet H n ↔ IsSelfAdjoint x ∧ x.toLinearMap.HasFiniteRange ∧
      x.posEigenvalueCount = n ∧ x.negEigenvalueCount = n :=
  Iff.rfl

/-- Every regular point in $\mathcal{F}_n^{\mathrm{reg}}$ belongs to $\mathcal{F}_n$. -/
theorem cfsRegularSet_subset_cfsOperatorSet (n : ℕ) :
    cfsRegularSet H n ⊆ cfsOperatorSet H n := by
  intro x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1.le, hx.2.2.2.le⟩

/-- The zero operator always belongs to $\mathcal{F}_n$. -/
theorem zero_mem_cfsOperatorSet (n : ℕ) : (0 : H →L[ℂ] H) ∈ cfsOperatorSet H n := by
  refine ⟨IsSelfAdjoint.zero _, LinearMap.HasFiniteRange.zero, ?_, ?_⟩ <;> simp

variable {H}

/-- Any operator `x ∈ cfsOperatorSet H n` has finite-dimensional range over `ℂ`. -/
theorem finiteDimensional_range_of_mem_cfsOperatorSet {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) : FiniteDimensional ℂ (LinearMap.range x.toLinearMap) :=
  ContinuousLinearMap.finiteDimensional_range_of_hasFiniteRange hx.2.1

/-- Any operator `x ∈ cfsOperatorSet H n` admits an orthogonal projection onto `range x`. -/
theorem hasOrthogonalProjection_range_of_mem_cfsOperatorSet {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) : (LinearMap.range x.toLinearMap).HasOrthogonalProjection :=
  ContinuousLinearMap.hasOrthogonalProjection_range_of_hasFiniteRange hx.2.1

/-- Any operator `x ∈ cfsOperatorSet H n` has `finrank (range x) ≤ 2 * n`. -/
theorem finrank_range_le_two_mul_of_mem_cfsOperatorSet {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) :
    Module.finrank ℂ (LinearMap.range x.toLinearMap) ≤ 2 * n := by
  rw [ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount hx.1 hx.2.1]
  have hp := hx.2.2.1
  have hn := hx.2.2.2
  omega

/-- Any regular point `x ∈ cfsRegularSet H n` has `finrank (range x) = 2 * n`. -/
theorem finrank_range_eq_two_mul_of_mem_cfsRegularSet {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsRegularSet H n) :
    Module.finrank ℂ (LinearMap.range x.toLinearMap) = 2 * n := by
  rw [ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount hx.1 hx.2.1,
    hx.2.2.1, hx.2.2.2]
  omega

/-- For `x, y ∈ cfsOperatorSet H n`, the product `x ∘L y` has finite range. -/
theorem hasFiniteRange_comp_of_mem_cfsOperatorSet {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) : (x ∘L y).toLinearMap.HasFiniteRange :=
  hx.2.1.comp_right y.toLinearMap

/-- For `x, y ∈ cfsOperatorSet H n`, `range (x ∘L y)` has dimension at most `2 * n`. -/
theorem finrank_range_comp_le_two_mul_of_mem_cfsOperatorSet {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) :
    Module.finrank ℂ (LinearMap.range (x ∘L y).toLinearMap) ≤ 2 * n := by
  let _ := finiteDimensional_range_of_mem_cfsOperatorSet hx
  have hle : LinearMap.range (x ∘L y).toLinearMap ≤ LinearMap.range x.toLinearMap := by
    rintro _ ⟨v, rfl⟩; exact ⟨y v, rfl⟩
  exact (Submodule.finrank_mono hle).trans (finrank_range_le_two_mul_of_mem_cfsOperatorSet hx)

/-- The operator set $\mathcal{F}_n$ inherits second countability from a separable Hilbert space. -/
theorem secondCountableTopology_cfsOperatorSet [TopologicalSpace.SeparableSpace H] (n : ℕ) :
    SecondCountableTopology (cfsOperatorSet H n) :=
  ContinuousLinearMap.secondCountableTopology_of_subset_hasFiniteRange fun _ hx ↦ hx.2.1

end OperatorSet

section CFSDefinition

/-- **Causal Fermion System** (`def:cfs`, `main.tex:265-271`): a separable complex Hilbert space
`H`, spin dimension `n : ℕ`, and a Borel measure `ρ` on operator-norm `H →L[ℂ] H` concentrated on
$\mathcal{F}_n$. -/
@[ext]
structure CausalFermionSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (n : ℕ) where
  /-- Borel measure on `H →L[ℂ] H` (w.r.t. operator norm). -/
  measure : Measure (H →L[ℂ] H)
  /-- The measure is supported on $\mathcal{F}_n$, i.e. vanishes outside $\mathcal{F}_n$. -/
  measure_compl_cfsOperatorSet : measure (cfsOperatorSet H n)ᶜ = 0

/-- Pushforward measure $\rho = F_* \mu$ of a classical spacetime measure `μ` under a local
correlation map `F : M → H →L[ℂ] H` (`eq:localcorrelation`, `eq:pushforward`,
`main.tex:288-306`). -/
def localCorrelationPushforward {M H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure M)
    (F : M → H →L[ℂ] H) : Measure (H →L[ℂ] H) :=
  Measure.map F μ

theorem localCorrelationPushforward_def {M H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure M)
    (F : M → H →L[ℂ] H) :
    localCorrelationPushforward μ F = Measure.map F μ := by
  rw [localCorrelationPushforward]

/-- Evaluation of `localCorrelationPushforward` on Borel subsets. -/
theorem localCorrelationPushforward_apply {M H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure M)
    {F : M → H →L[ℂ] H} (hF : Measurable F) {s : Set (H →L[ℂ] H)} (hs : MeasurableSet s) :
    localCorrelationPushforward μ F s = μ (F ⁻¹' s) := by
  rw [localCorrelationPushforward_def, Measure.map_apply hF hs]

/-- Construct a `CausalFermionSystem` by pushing forward a classical spacetime measure `μ` along
a Borel-measurable local correlation map `F` taking values in $\mathcal{F}_n$. -/
def CausalFermionSystem.ofLocalCorrelationMap {M H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (μ : Measure M) (F : M → H →L[ℂ] H)
    (hF_meas : Measurable F) (hF_mem : ∀ m : M, F m ∈ cfsOperatorSet H n)
    (hmeas_cfs : MeasurableSet (cfsOperatorSet H n)) :
    CausalFermionSystem H n where
  measure := localCorrelationPushforward μ F
  measure_compl_cfsOperatorSet := by
    rw [localCorrelationPushforward_def, Measure.map_apply hF_meas hmeas_cfs.compl]
    rw [show F ⁻¹' (cfsOperatorSet H n)ᶜ = ∅ by
      ext m
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact hF_mem m, measure_empty]

@[simp]
theorem CausalFermionSystem.ofLocalCorrelationMap_measure {M H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (μ : Measure M) (F : M → H →L[ℂ] H)
    (hF_meas : Measurable F) (hF_mem : ∀ m : M, F m ∈ cfsOperatorSet H n)
    (hmeas_cfs : MeasurableSet (cfsOperatorSet H n)) :
    (CausalFermionSystem.ofLocalCorrelationMap μ F hF_meas hF_mem hmeas_cfs).measure =
      localCorrelationPushforward μ F := by
  rw [CausalFermionSystem.ofLocalCorrelationMap]

end CFSDefinition

section SpacetimeAndSpin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **CFS Spacetime** ($M := \mathrm{supp}\,\rho$, `main.tex:330-332`): the topological support
of the universal measure `cfs.measure` in operator-norm `H →L[ℂ] H`. -/
def CausalFermionSystem.spacetime [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : Set (H →L[ℂ] H) :=
  cfs.measure.support

theorem CausalFermionSystem.spacetime_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) : cfs.spacetime = cfs.measure.support := by
  rw [CausalFermionSystem.spacetime]

/-- CFS spacetime $M = \mathrm{supp}\,\rho$ is closed in operator norm. -/
theorem CausalFermionSystem.isClosed_spacetime [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) : IsClosed cfs.spacetime := by
  rw [CausalFermionSystem.spacetime_def]
  exact Measure.isClosed_support

/-- Universal measure of the complement of spacetime $M = \mathrm{supp}\,\rho$ vanishes.
Even though `H →L[ℂ] H` need not be separable in operator norm, $\mathcal{F}_n$ is second
countable (hence hereditarily Lindelöf), and `cfs.measure (cfsOperatorSet H n)ᶜ = 0`. -/
theorem CausalFermionSystem.measure_compl_spacetime [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n) :
    cfs.measure cfs.spacetimeᶜ = 0 := by
  rw [CausalFermionSystem.spacetime_def]
  have hsub : SecondCountableTopology (cfsOperatorSet H n) :=
    secondCountableTopology_cfsOperatorSet n
  have hlind_sub :
      IsLindelof ((Subtype.val : cfsOperatorSet H n → H →L[ℂ] H) ⁻¹' cfs.measure.supportᶜ) :=
    HereditarilyLindelofSpace.isLindelof _
  have hlind : IsLindelof (cfs.measure.supportᶜ ∩ cfsOperatorSet H n) := by
    have him := hlind_sub.image continuous_subtype_val
    have heq : (Subtype.val : cfsOperatorSet H n → H →L[ℂ] H) ''
        ((Subtype.val : cfsOperatorSet H n → H →L[ℂ] H) ⁻¹' cfs.measure.supportᶜ) =
        cfs.measure.supportᶜ ∩ cfsOperatorSet H n := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    rwa [← heq]
  have hU : ∀ x ∈ cfs.measure.supportᶜ ∩ cfsOperatorSet H n,
      ∃ U : Set (H →L[ℂ] H), U ∈ 𝓝 x ∧ cfs.measure U = 0 := fun _ hx ↦
    Measure.notMem_support_iff_exists.mp hx.1
  have hnull_in : cfs.measure (cfs.measure.supportᶜ ∩ cfsOperatorSet H n) = 0 := by
    classical
    let V : (H →L[ℂ] H) → Set (H →L[ℂ] H) := fun x ↦
      if hx : x ∈ cfs.measure.supportᶜ ∩ cfsOperatorSet H n then (hU x hx).choose else Set.univ
    obtain ⟨t, ht_cnt, ht_sub, hcov⟩ := hlind.elim_nhds_subcover V fun x hx ↦ by
      simp only [V, dite_eq_left_of_eq_true (eq_true hx)]; exact (hU x hx).choose_spec.1
    refine le_antisymm ((measure_mono hcov).trans ?_) (by positivity)
    have hbi : cfs.measure (⋃ x ∈ t, V x) = 0 :=
      (MeasureTheory.measure_biUnion_null_iff ht_cnt).mpr fun x hx ↦ by
        simp only [V, dite_eq_left_of_eq_true (eq_true (ht_sub x hx))]
        exact (hU x (ht_sub x hx)).choose_spec.2
    exact hbi.le
  refine le_antisymm ?_ (by positivity)
  calc cfs.measure cfs.measure.supportᶜ
      ≤ cfs.measure (cfs.measure.supportᶜ ∩ cfsOperatorSet H n) +
          cfs.measure (cfsOperatorSet H n)ᶜ := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro x hx
        by_cases hmem : x ∈ cfsOperatorSet H n
        · exact Or.inl ⟨hx, hmem⟩
        · exact Or.inr hmem
    _ = 0 := by rw [hnull_in, cfs.measure_compl_cfsOperatorSet, add_zero]

/-- **Spin space** $S_x := x(\mathcal{H}) \subset \mathcal{H}$ (`main.tex:346`). -/
def spinSpace (x : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.range x.toLinearMap

theorem spinSpace_def (x : H →L[ℂ] H) : spinSpace x = LinearMap.range x.toLinearMap := by
  rw [spinSpace]

/-- **Orthogonal spin projection** $\pi_x : \mathcal{H} \to S_x \subset \mathcal{H}$
(`main.tex:347`). Uses `ContinuousLinearMap.rangeStarProjection`. -/
def spinProjection (x : H →L[ℂ] H) : H →L[ℂ] H :=
  x.rangeStarProjection

theorem spinProjection_def (x : H →L[ℂ] H) : spinProjection x = x.rangeStarProjection := by
  rw [spinProjection]

/-- **Physical wave function** $\psi^u(x) := \pi_x u$ (`main.tex:351`). -/
def physicalWaveFunction (u : H) (x : H →L[ℂ] H) : H :=
  spinProjection x u

theorem physicalWaveFunction_def (u : H) (x : H →L[ℂ] H) :
    physicalWaveFunction u x = spinProjection x u := by
  rw [physicalWaveFunction]

/-- Spin projection $\pi_x$ agrees with `Submodule.starProjection` onto `spinSpace x`. -/
theorem spinProjection_eq_starProjection {n : ℕ} {x : H →L[ℂ] H} [CompleteSpace H]
    (hx : x ∈ cfsOperatorSet H n) [(spinSpace x).HasOrthogonalProjection] :
    spinProjection x = (spinSpace x).starProjection := by
  rw [spinProjection_def]
  have hFR : x.toLinearMap.HasFiniteRange := hx.2.1
  let _ : (LinearMap.range x.toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_range_of_mem_cfsOperatorSet hx
  rw [ContinuousLinearMap.rangeStarProjection_eq_starProjection hFR]
  congr 1

/-- `spinProjection x` is idempotent. -/
@[simp]
theorem spinProjection_idem (x : H →L[ℂ] H) :
    spinProjection x ∘L spinProjection x = spinProjection x := by
  rw [spinProjection_def]; exact ContinuousLinearMap.rangeStarProjection_idem x

/-- `spinProjection x` is self-adjoint when `H` is complete. -/
theorem isSelfAdjoint_spinProjection [CompleteSpace H] (x : H →L[ℂ] H) :
    IsSelfAdjoint (spinProjection x) := by
  rw [spinProjection_def]; exact ContinuousLinearMap.isSelfAdjoint_rangeStarProjection x

/-- `physicalWaveFunction u x` belongs to `spinSpace x` whenever `x` has finite range. -/
theorem physicalWaveFunction_mem_spinSpace {n : ℕ} [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (u : H) : physicalWaveFunction u x ∈ spinSpace x := by
  let _ := hasOrthogonalProjection_range_of_mem_cfsOperatorSet hx
  rw [physicalWaveFunction_def, spinProjection_def,
    ContinuousLinearMap.rangeStarProjection_eq_starProjection hx.2.1, spinSpace_def]
  exact Submodule.starProjection_apply_mem _ u

/-- Strong measurability of `t ↦ spinProjection (f t)` on separable Hilbert spaces for a
measurable family `f` of finite-rank operators (`main.tex:347, 604`). -/
theorem stronglyMeasurable_spinProjection_comp
    [TopologicalSpace.SeparableSpace H] {X : Type*} [MeasurableSpace X]
    {f : X → H →L[ℂ] H} (hf : Measurable f)
    (hf_fin : ∀ t, (f t).toLinearMap.HasFiniteRange) :
    StronglyMeasurable fun t ↦ spinProjection (f t) := by
  simp_rw [spinProjection_def]
  exact ContinuousLinearMap.stronglyMeasurable_rangeStarProjection hf hf_fin

/-- Indefinite **spin inner product** $\prec u \mid v \succ_x := \langle u, x v \rangle$
(`main.tex:886, 906, 1081`). -/
def spinInnerProduct (x : H →L[ℂ] H) (u v : H) : ℂ :=
  ⟪u, x v⟫_ℂ

theorem spinInnerProduct_def (x : H →L[ℂ] H) (u v : H) :
    spinInnerProduct x u v = ⟪u, x v⟫_ℂ := by
  rw [spinInnerProduct]

end SpacetimeAndSpin

section CausalStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `2 * n`-element multiset of eigenvalues (counted with algebraic multiplicities and
zero-padded to `2 * n`) of the finite-rank operator product `x ∘L y` (`main.tex:383-386`). -/
def eigenvalueMultiset (n : ℕ) (x y : H →L[ℂ] H) : Multiset ℂ :=
  ((x ∘L y).paddedCharpoly (2 * n)).roots

theorem eigenvalueMultiset_def (n : ℕ) (x y : H →L[ℂ] H) :
    eigenvalueMultiset n x y = ((x ∘L y).paddedCharpoly (2 * n)).roots := by
  rw [eigenvalueMultiset]

/-- Card of `eigenvalueMultiset n x y` equals `2 * n` when `x` has finite rank `≤ 2 * n`. -/
theorem card_eigenvalueMultiset [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) : (eigenvalueMultiset n x y).card = 2 * n := by
  rw [eigenvalueMultiset_def]
  exact ContinuousLinearMap.card_roots_paddedCharpoly
    (hasFiniteRange_comp_of_mem_cfsOperatorSet hx)
    (finrank_range_comp_le_two_mul_of_mem_cfsOperatorSet hx)

/-- **Spacelike separation** (`def:causalstructure`, `main.tex:392`): all `2 * n` eigenvalues
$\lambda^{xy}_j$ have the same modulus. -/
def IsSpacelike (n : ℕ) (x y : H →L[ℂ] H) : Prop :=
  ∀ z ∈ eigenvalueMultiset n x y, ∀ w ∈ eigenvalueMultiset n x y, ‖z‖ = ‖w‖

/-- **Timelike separation** (`def:causalstructure`, `main.tex:393-394`): all eigenvalues
$\lambda^{xy}_j$ are real, and not all have the same modulus. -/
def IsTimelike (n : ℕ) (x y : H →L[ℂ] H) : Prop :=
  (∀ z ∈ eigenvalueMultiset n x y, z.im = 0) ∧ ¬ IsSpacelike n x y

/-- **Lightlike separation** (`def:causalstructure`, `main.tex:395`): neither spacelike nor
timelike separated (equivalently, non-all-equal moduli and some non-real eigenvalue). -/
def IsLightlike (n : ℕ) (x y : H →L[ℂ] H) : Prop :=
  ¬ IsSpacelike n x y ∧ ¬ IsTimelike n x y

theorem isSpacelike_def (n : ℕ) (x y : H →L[ℂ] H) :
    IsSpacelike n x y ↔
      ∀ z ∈ eigenvalueMultiset n x y, ∀ w ∈ eigenvalueMultiset n x y, ‖z‖ = ‖w‖ :=
  Iff.rfl

theorem isTimelike_def (n : ℕ) (x y : H →L[ℂ] H) :
    IsTimelike n x y ↔ (∀ z ∈ eigenvalueMultiset n x y, z.im = 0) ∧ ¬ IsSpacelike n x y :=
  Iff.rfl

theorem isLightlike_def (n : ℕ) (x y : H →L[ℂ] H) :
    IsLightlike n x y ↔ ¬ IsSpacelike n x y ∧ ¬ IsTimelike n x y :=
  Iff.rfl

/-- Lightlike separation is equivalent to having at least one non-real eigenvalue and two
eigenvalues of distinct moduli. -/
theorem isLightlike_iff_exists_im_ne_zero (n : ℕ) (x y : H →L[ℂ] H) :
    IsLightlike n x y ↔
      (∃ z ∈ eigenvalueMultiset n x y, z.im ≠ 0) ∧
        (∃ z ∈ eigenvalueMultiset n x y, ∃ w ∈ eigenvalueMultiset n x y, ‖z‖ ≠ ‖w‖) := by
  rw [isLightlike_def, isTimelike_def, isSpacelike_def]
  constructor
  · rintro ⟨hns, hnt⟩
    push Not at hns hnt
    refine ⟨?_, hns⟩
    by_contra! hall
    obtain ⟨a, ha, b, hb, hab⟩ := hns
    exact hab ((hnt hall) a ha b hb)
  · rintro ⟨⟨z₀, hz₀, him⟩, ⟨z, hz, w, hw, hne⟩⟩
    exact ⟨fun h ↦ hne (h z hz w hw), fun h ↦ him (h.1 z₀ hz₀)⟩

/-- Every pair `(x, y)` satisfies an exclusive trichotomy: spacelike, timelike, or lightlike. -/
theorem causal_trichotomy (n : ℕ) (x y : H →L[ℂ] H) :
    (IsSpacelike n x y ∧ ¬ IsTimelike n x y ∧ ¬ IsLightlike n x y) ∨
      (IsTimelike n x y ∧ ¬ IsSpacelike n x y ∧ ¬ IsLightlike n x y) ∨
      (IsLightlike n x y ∧ ¬ IsSpacelike n x y ∧ ¬ IsTimelike n x y) := by
  by_cases hs : IsSpacelike n x y
  · refine Or.inl ⟨hs, ?_, ?_⟩
    · intro ht; exact ht.2 hs
    · intro hl; exact hl.1 hs
  · by_cases ht : IsTimelike n x y
    · refine Or.inr (Or.inl ⟨ht, hs, ?_⟩)
      intro hl; exact hl.2 ht
    · exact Or.inr (Or.inr ⟨⟨hs, ht⟩, hs, ht⟩)

/-- For `x, y ∈ cfsOperatorSet H n`, `eigenvalueMultiset n x y = eigenvalueMultiset n y x`. -/
theorem eigenvalueMultiset_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    eigenvalueMultiset n x y = eigenvalueMultiset n y x := by
  rw [eigenvalueMultiset_def, eigenvalueMultiset_def, ContinuousLinearMap.paddedCharpoly_comp_comm
    hx.2.1 hy.2.1 (finrank_range_le_two_mul_of_mem_cfsOperatorSet hx)
    (finrank_range_le_two_mul_of_mem_cfsOperatorSet hy)]

/-- Symmetry of `IsSpacelike` on $\mathcal{F}_n$. -/
theorem isSpacelike_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    IsSpacelike n x y ↔ IsSpacelike n y x := by
  simp only [isSpacelike_def, eigenvalueMultiset_comm hx hy]

/-- Symmetry of `IsTimelike` on $\mathcal{F}_n$. -/
theorem isTimelike_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    IsTimelike n x y ↔ IsTimelike n y x := by
  simp only [isTimelike_def, eigenvalueMultiset_comm hx hy, isSpacelike_comm hx hy]

/-- Symmetry of `IsLightlike` on $\mathcal{F}_n$. -/
theorem isLightlike_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    IsLightlike n x y ↔ IsLightlike n y x := by
  simp only [isLightlike_def, isSpacelike_comm hx hy, isTimelike_comm hx hy]

/-- Non-spacelike (causal) separation is symmetric on $\mathcal{F}_n$. -/
theorem not_isSpacelike_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    ¬ IsSpacelike n x y ↔ ¬ IsSpacelike n y x :=
  not_congr (isSpacelike_comm hx hy)

end CausalStructure

section CausalAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **causal Lagrangian** $\mathcal{L}(x, y) := \frac{1}{4n} \sum_{i,j}
(\lvert\lambda^{xy}_i\rvert - \lvert\lambda^{xy}_j\rvert)^2$ (`eq:lagrangian`,
`main.tex:407`), computed via the `Multiset.product` of `eigenvalueMultiset n x y` with
itself. -/
def causalLagrangian (n : ℕ) (x y : H →L[ℂ] H) : ℝ :=
  (1 / (4 * (n : ℝ))) *
    ((eigenvalueMultiset n x y ×ˢ eigenvalueMultiset n x y).map
      (fun p : ℂ × ℂ ↦ (‖p.1‖ - ‖p.2‖) ^ 2)).sum

theorem causalLagrangian_def (n : ℕ) (x y : H →L[ℂ] H) :
    causalLagrangian n x y = (1 / (4 * (n : ℝ))) *
      ((eigenvalueMultiset n x y ×ˢ eigenvalueMultiset n x y).map
        (fun p : ℂ × ℂ ↦ (‖p.1‖ - ‖p.2‖) ^ 2)).sum := by
  rw [causalLagrangian]

/-- The causal Lagrangian is nonnegative for all `x, y`. -/
theorem causalLagrangian_nonneg (n : ℕ) (x y : H →L[ℂ] H) : 0 ≤ causalLagrangian n x y := by
  rw [causalLagrangian_def]
  refine mul_nonneg (by positivity) (Multiset.sum_nonneg ?_)
  rintro r hr
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hr
  exact sq_nonneg _

/-- Symmetry $\mathcal{L}(x, y) = \mathcal{L}(y, x)$ on $\mathcal{F}_n$. -/
theorem causalLagrangian_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    causalLagrangian n x y = causalLagrangian n y x := by
  rw [causalLagrangian_def, causalLagrangian_def, eigenvalueMultiset_comm hx hy]

/-- For positive spin dimension `n > 0`, the causal Lagrangian $\mathcal{L}(x, y)$ vanishes if
and only if `x` and `y` are spacelike separated (`main.tex:437-440`). -/
theorem causalLagrangian_eq_zero_iff_isSpacelike {n : ℕ} (hn : 0 < n) (x y : H →L[ℂ] H) :
    causalLagrangian n x y = 0 ↔ IsSpacelike n x y := by
  rw [causalLagrangian_def, isSpacelike_def]
  have hpos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
  rw [mul_eq_zero, or_iff_right hpos.ne']
  have hnonneg : ∀ r ∈ (eigenvalueMultiset n x y ×ˢ eigenvalueMultiset n x y).map
      (fun p : ℂ × ℂ ↦ (‖p.1‖ - ‖p.2‖) ^ 2), (0 : ℝ) ≤ r := by
    rintro r hr
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hr
    exact sq_nonneg _
  constructor
  · intro hsum z hz w hw
    have hzero : (‖z‖ - ‖w‖) ^ 2 = 0 :=
      Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hnonneg hsum ((‖z‖ - ‖w‖) ^ 2)
        (Multiset.mem_map.mpr ⟨(z, w), Multiset.mem_product.mpr ⟨hz, hw⟩, rfl⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · intro h
    let S : Multiset ℝ := (eigenvalueMultiset n x y ×ˢ eigenvalueMultiset n x y).map
      (fun p : ℂ × ℂ ↦ (‖p.1‖ - ‖p.2‖) ^ 2)
    have hrep : S = Multiset.replicate S.card (0 : ℝ) := by
      refine Multiset.eq_replicate_card.mpr ?_
      rintro r hr
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hr
      obtain ⟨hz, hw⟩ := Multiset.mem_product.mp hp
      rw [h p.1 hz p.2 hw, sub_self, zero_pow two_ne_zero]
    change S.sum = 0
    rw [hrep, Multiset.sum_replicate, nsmul_zero]

/-- **Causal action** $S[\rho] := \iint \mathcal{L}(x, y)\, d\rho(x)\, d\rho(y)$
(`main.tex:408`). -/
def causalAction [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : ℝ :=
  ∫ x, (∫ y, causalLagrangian n x y ∂cfs.measure) ∂cfs.measure

theorem causalAction_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) :
    causalAction cfs = ∫ x, (∫ y, causalLagrangian n x y ∂cfs.measure) ∂cfs.measure := by
  rw [causalAction]

/-- The **volume constraint** $\rho(\mathcal{F}_n) = 1$ (`main.tex:412`). -/
def SatisfiesVolumeConstraint [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : Prop :=
  cfs.measure (cfsOperatorSet H n) = 1

/-- The **trace constraint** $\int_{\mathcal{F}_n} \mathrm{tr}(x)\, d\rho(x) = 1$
(`main.tex:413`). -/
def SatisfiesTraceConstraint [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : Prop :=
  (∫ x, x.operatorTrace ∂cfs.measure) = 1

/-- Integrand $(\sum_j \lvert\lambda^{xy}_j\rvert)^2$ appearing in the boundedness constraint
(`main.tex:414`). -/
def BoundednessIntegrand (n : ℕ) (x y : H →L[ℂ] H) : ℝ :=
  ((eigenvalueMultiset n x y).map norm).sum ^ 2

/-- The **boundedness constraint** $\int (\sum |\lambda^{xy}_j|)^2\, d\rho(x) \le C$
(`main.tex:414`). -/
def SatisfiesBoundednessConstraint [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (C : ℝ) : Prop :=
  ∀ y ∈ cfsOperatorSet H n, (∫ x, BoundednessIntegrand n x y ∂cfs.measure) ≤ C

/-- The **Euler–Lagrange function** $\ell : \mathcal{F}_n \to \mathbb{R}$ (`eq:el-equation-l`,
`main.tex:420-424`). -/
def eulerLagrangeFn [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (κ r s : ℝ) (x : H →L[ℂ] H) : ℝ :=
  (∫ y in cfs.spacetime, causalLagrangian n x y ∂cfs.measure) +
    κ * (∫ y in cfs.spacetime, BoundednessIntegrand n x y ∂cfs.measure) -
    r * x.operatorTrace.re - s

theorem eulerLagrangeFn_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (κ r s : ℝ) (x : H →L[ℂ] H) :
    eulerLagrangeFn cfs κ r s x =
      (∫ y in cfs.spacetime, causalLagrangian n x y ∂cfs.measure) +
        κ * (∫ y in cfs.spacetime, BoundednessIntegrand n x y ∂cfs.measure) -
        r * x.operatorTrace.re - s := by
  rw [eulerLagrangeFn]

/-- Spacelike-separated points vanish in the causal Lagrangian and therefore contribute zero to any
region integral of `causalLagrangian` in the action and Euler–Lagrange equations
(`main.tex:437-440`). -/
theorem setIntegral_causalLagrangian_eq_zero_of_isSpacelike [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n) (cfs : CausalFermionSystem H n)
    (x : H →L[ℂ] H) {U : Set (H →L[ℂ] H)} (hU : ∀ y ∈ U, IsSpacelike n x y) :
    (∫ y in U, causalLagrangian n x y ∂cfs.measure) = 0 :=
  MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
    (causalLagrangian_eq_zero_iff_isSpacelike hn x y).mpr (hU y hy)

end CausalAction

section NonTransitivityWitness

private noncomputable def witnessE1 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (EuclideanSpace.basisFun (Fin 2) ℂ 0)

private noncomputable def witnessE2 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 1)
    (EuclideanSpace.basisFun (Fin 2) ℂ 1)

private noncomputable def witnessVec12 : EuclideanSpace ℂ (Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1)

private noncomputable def witnessE12 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ witnessVec12 witnessVec12

private lemma isSelfAdjoint_rankOne_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (v : E) :
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ v v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪InnerProductSpace.rankOne ℂ v v x, y⟫_ℂ = ⟪x, InnerProductSpace.rankOne ℂ v v y⟫_ℂ
  rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right, inner_conj_symm x v]
  ring

private lemma witness_rankOne_mem_cfs {v : EuclideanSpace ℂ (Fin 2)} :
    InnerProductSpace.rankOne ℂ v v ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 2)) 1 := by
  have hle : Module.finrank ℂ
      (LinearMap.range (InnerProductSpace.rankOne ℂ v v).toLinearMap) ≤ 1 := by
    have hsub : LinearMap.range (InnerProductSpace.rankOne ℂ v v).toLinearMap ≤
        Submodule.span ℂ {v} := by
      rintro _ ⟨w, rfl⟩
      change InnerProductSpace.rankOne ℂ v v w ∈ Submodule.span ℂ {v}
      rw [InnerProductSpace.rankOne_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card {v} |>.trans_eq (by simp))
  have hsum := ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount
    (isSelfAdjoint_rankOne_self v) (LinearMap.HasFiniteRange.of_finite_dom)
  refine ⟨isSelfAdjoint_rankOne_self v, LinearMap.HasFiniteRange.of_finite_dom, ?_, ?_⟩ <;> omega

private lemma isTimelike_one_of_paddedCharpoly {x y : EuclideanSpace ℂ (Fin 2) →L[ℂ]
    EuclideanSpace ℂ (Fin 2)} {a : ℝ} (ha : a ≠ 0)
    (hcp : (x ∘L y).paddedCharpoly 2 = Polynomial.X * (Polynomial.X - Polynomial.C (a : ℂ))) :
    IsTimelike 1 x y := by
  have hroots : eigenvalueMultiset 1 x y = {0, (a : ℂ)} := by
    rw [eigenvalueMultiset_def, show (2 : ℕ) * 1 = 2 from rfl, hcp,
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X, Polynomial.roots_X_sub_C]
    rfl
  rw [isTimelike_def, isSpacelike_def, hroots]
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  · push Not
    refine ⟨0, by simp, (a : ℂ), by simp, ?_⟩
    simpa [Complex.norm_real] using fun h ↦ ha (abs_eq_zero.mp h.symm)

/-- **Non-transitivity of the CFS causal relation** (`main.tex:443`): there exist operators
`x, y, z ∈ cfsOperatorSet H 1` with `IsTimelike 1 x y` and `IsTimelike 1 y z` while
`IsSpacelike 1 x z` (and hence `¬ IsTimelike 1 x z`).
Concretely, `x = |e₀⟩⟨e₀|`, `y = |v⟩⟨v|` (`v = (e₀ + e₁)/√2`), `z = |e₁⟩⟨e₁|` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_cfs_not_transitive_timelike :
    ∃ x y z : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      x ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 2)) 1 ∧
      y ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 2)) 1 ∧
      z ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 2)) 1 ∧
      IsTimelike 1 x y ∧ IsTimelike 1 y z ∧ IsSpacelike 1 x z := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hb01_raw : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 := by
    have h := horth 0 1; simpa [b, EuclideanSpace.basisFun_apply] using h
  have hb10_raw : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 0 := by
    have h := horth 1 0; simpa [b, EuclideanSpace.basisFun_apply] using h
  have h1z : witnessE1 ∘L witnessE2 = 0 := by
    ext w i
    change (witnessE1 (witnessE2 w)) i = (0 : EuclideanSpace ℂ (Fin 2)) i
    simp only [witnessE1, witnessE2, InnerProductSpace.rankOne_apply, inner_smul_right]
    change (⟪b 1, w⟫_ℂ * ⟪b 0, b 1⟫_ℂ) • (b 0 : EuclideanSpace ℂ (Fin 2)) i = 0
    have h01 : ⟪b 0, b 1⟫_ℂ = 0 := by rw [horth]; simp
    rw [h01, mul_zero, zero_smul]
  have h1z_sp : IsSpacelike 1 witnessE1 witnessE2 := by
    rw [isSpacelike_def, eigenvalueMultiset_def, show (2 : ℕ) * 1 = 2 from rfl, h1z,
      ContinuousLinearMap.paddedCharpoly_zero]
    intro a ha c hc
    rw [Polynomial.roots_X_pow] at ha hc
    have ha0 : a = 0 := by simpa using ha
    have hc0 : c = 0 := by simpa using hc
    rw [ha0, hc0]
  have hcp_top (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
      T.paddedCharpoly 2 = (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).charpoly := by
    have htop : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) = 2 := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    have hsub := ContinuousLinearMap.paddedCharpoly_eq_of_range_le (m := 2) (T := T)
      (V := (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) le_top (by rw [htop])
    rw [htop, Nat.sub_self, pow_zero, one_mul] at hsub
    rw [← hsub, LinearMap.charpoly_toMatrix T.toLinearMap b.toBasis]
    let fTop := T.toLinearMap.restrict
      fun x (_ : x ∈ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) ↦
      (le_top : LinearMap.range T.toLinearMap ≤ ⊤) (LinearMap.mem_range_self T.toLinearMap x)
    have heq : (Submodule.topEquiv : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ≃ₗ[ℂ]
        EuclideanSpace ℂ (Fin 2)).conj fTop = T.toLinearMap := by
      ext x
      simp [fTop]
    have hconj := (Submodule.topEquiv : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2)).charpoly_conj fTop
    rw [heq] at hconj
    exact hconj.symm
  have hsqrt2 : (↑√2 : ℂ)⁻¹ * (↑√2 : ℂ)⁻¹ = 2⁻¹ := by
    have h2 : (↑√2 : ℂ) * (↑√2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    rw [← mul_inv, h2]
  have h12 : (witnessE1 ∘L witnessE12).paddedCharpoly 2 =
      Polynomial.X * (Polynomial.X - Polynomial.C ((1 / 2 : ℝ) : ℂ)) := by
    rw [hcp_top]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (witnessE1 ∘L witnessE12).toLinearMap =
        Matrix.of ![![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)], ![0, 0]] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change (witnessE1 (witnessE12 (b j))) i = _
      fin_cases i <;> fin_cases j <;>
        simp [witnessE1, witnessE12, witnessVec12, InnerProductSpace.rankOne_apply,
          inner_smul_right, inner_add_right, b, hb01_raw, hb10_raw, hsqrt2]
    rw [hmat, Matrix.charpoly_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two]; ring
  have h23 : (witnessE12 ∘L witnessE2).paddedCharpoly 2 =
      Polynomial.X * (Polynomial.X - Polynomial.C ((1 / 2 : ℝ) : ℂ)) := by
    rw [hcp_top]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (witnessE12 ∘L witnessE2).toLinearMap =
        Matrix.of ![![0, ((1 / 2 : ℝ) : ℂ)], ![0, ((1 / 2 : ℝ) : ℂ)]] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change (witnessE12 (witnessE2 (b j))) i = _
      fin_cases i <;> fin_cases j <;>
        simp [witnessE12, witnessE2, witnessVec12, InnerProductSpace.rankOne_apply,
          b, hb01_raw, hb10_raw, hsqrt2]
    rw [hmat, Matrix.charpoly_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two]; ring
  exact ⟨witnessE1, witnessE12, witnessE2, witness_rankOne_mem_cfs, witness_rankOne_mem_cfs,
    witness_rankOne_mem_cfs, isTimelike_one_of_paddedCharpoly (by norm_num) h12,
    isTimelike_one_of_paddedCharpoly (by norm_num) h23, h1z_sp⟩

end NonTransitivityWitness

end Papers.arxiv_2504_19272

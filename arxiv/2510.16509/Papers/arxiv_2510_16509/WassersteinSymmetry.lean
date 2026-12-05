module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, Chang Hyunwoong, Preskella
   Mrad, "A Bayesian Framework for Symmetry Inference in Chaotic Attractors", arXiv:2510.16509
   (v1), https://arxiv.org/abs/2510.16509. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.GroupTheory.GroupAction.Basic
public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching

import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Symmetric Attractors and the Empirical Wasserstein Symmetry Metric

Formalizes Section 2 (`sec:methodology`) of Ghanem, Hyunwoong, and Mrad (`arXiv:2510.16509v1`):
group equivariance of discrete dynamical systems, isotropy subgroups of attractors, empirical
measures of point clouds (`TauCeti.Probability.empiricalMeasureOfFintype`), the scaled Birkhoff
transport plan polytope $\Pi_N$, and the $p$-Wasserstein symmetry distance $W_p(X, Y)$ with
$d(X, Y) := W_2(X, Y)$ (bridged to `TauCeti.wassersteinEDist` via
`PaperLib.MeasureTheory.OptimalTransport.{DiscreteCoupling,BirkhoffMatching}`).

## Main declarations

* `Papers.«arxiv-2510.16509».isEquivariantMap`: $G$-equivariance $f(g \cdot x) = g \cdot f(x)$.
* `Papers.«arxiv-2510.16509».attractorIsotropy`: the isotropy subgroup
  $\Sigma(A) = \{g \in G \mid g \cdot A = A\}$.
* `Papers.«arxiv-2510.16509».empiricalMeasure`: the uniform empirical probability measure
  $\mu_X = \frac{1}{N}\sum_{i=1}^N \delta_{x_i}$ (`TauCeti.Probability.empiricalMeasureOfFintype`).
* `Papers.«arxiv-2510.16509».transportPlanPolytope`: the transport plan polytope $\Pi_N$ of
  $N \times N$ nonnegative matrices with row and column sums equal to $1/N$.
* `Papers.«arxiv-2510.16509».empiricalWassersteinDist` and
  `Papers.«arxiv-2510.16509».symmWassersteinDist`: the empirical $p$-Wasserstein distance
  $W_p(X, Y)$ and squared-cost symmetry metric $d(X, Y) = W_2(X, Y)$.
* `Papers.«arxiv-2510.16509».empiricalWassersteinDist_eq_wassersteinEDist_toReal` and
  `Papers.«arxiv-2510.16509».symmWassersteinDist_eq_wassersteinEDist_toReal`: identification of
  $W_p(X, Y)$ and $d(X, Y)$ with
  `(TauCeti.wassersteinEDist ... (empiricalMeasure X) (empiricalMeasure Y)).toReal`.
* `Papers.«arxiv-2510.16509».symmWassersteinDist_triangle` and
  `Papers.«arxiv-2510.16509».symmWassersteinDist_smul_smul`: triangle inequality and isometric
  invariance of $d(X, Y)$.
* `Papers.«arxiv-2510.16509».symmWassersteinDist_sq_eq_iInf_perm`: Birkhoff-von Neumann
  reduction of $d(X, Y)^2$ to optimal permutations.

## Source correspondence

* Section 2.1 (`main.tex:52-62`): `isEquivariantMap`, `attractorIsotropy`, `isInvariantSet`.
* Section 2.2 (`main.tex:64-80`, `\eqref{eq:wasserstein}`): `empiricalMeasure`,
  `transportPlanPolytope`, `empiricalWassersteinDist`, `exists_optimal_transportPlan`,
  `empiricalWassersteinDist_eq_wassersteinEDist_toReal`.
* Section 3 (`main.tex:82-85`): `symmWassersteinDist`,
  `symmWassersteinDist_eq_wassersteinEDist_toReal`.
-/

public section

namespace Papers.arxiv_2510_16509

open scoped Pointwise ENNReal BigOperators Matrix
open MeasureTheory

/-! ### Section 2.1: Equivariant Dynamics and Attractor Isotropy -/

section AttractorSymmetry

/-- A map `f : E → E` is `G`-equivariant if it commutes with the action of every `g : G`. -/
def isEquivariantMap {G E : Type*} [Monoid G] [MulAction G E] (f : E → E) : Prop :=
  ∀ (g : G) (x : E), f (g • x) = g • f x

theorem isEquivariantMap_def {G E : Type*} [Monoid G] [MulAction G E] (f : E → E) :
    isEquivariantMap (G := G) f ↔ ∀ (g : G) (x : E), f (g • x) = g • f x := by
  unfold isEquivariantMap
  rfl

/-- The isotropy subgroup `Σ(A) := {g ∈ G | g • A = A}` of a subset `A ⊆ E` under a group
action. -/
def attractorIsotropy (G : Type*) [Group G] {E : Type*} [MulAction G E] (A : Set E) :
    Subgroup G :=
  MulAction.stabilizer G A

theorem attractorIsotropy_eq_stabilizer (G : Type*) [Group G] {E : Type*} [MulAction G E]
    (A : Set E) :
    attractorIsotropy G A = MulAction.stabilizer G A := by
  unfold attractorIsotropy
  rfl

@[simp]
theorem mem_attractorIsotropy_iff {G : Type*} [Group G] {E : Type*} [MulAction G E]
    {A : Set E} {g : G} :
    g ∈ attractorIsotropy G A ↔ g • A = A := by
  unfold attractorIsotropy
  exact MulAction.mem_stabilizer_iff

/-- A subset `A ⊆ E` is invariant under a set of transformations `S ⊆ G` if `g • A = A` for every
`g ∈ S`. -/
def isInvariantSet {G E : Type*} [Monoid G] [MulAction G E] (S : Set G) (A : Set E) : Prop :=
  ∀ g ∈ S, g • A = A

theorem isInvariantSet_def {G E : Type*} [Monoid G] [MulAction G E] (S : Set G) (A : Set E) :
    isInvariantSet S A ↔ ∀ g ∈ S, g • A = A := by
  unfold isInvariantSet
  rfl

/-- A subgroup `H ≤ G` leaves `A` invariant if and only if `H ≤ attractorIsotropy G A`. -/
theorem subgroup_le_attractorIsotropy_iff {G : Type*} [Group G] {E : Type*} [MulAction G E]
    {H : Subgroup G} {A : Set E} :
    H ≤ attractorIsotropy G A ↔ isInvariantSet (H : Set G) A := by
  unfold attractorIsotropy isInvariantSet
  rfl

/-- An equivariant map preserves `G`-invariance of subsets. -/
theorem isEquivariantMap_image_smul {G E : Type*} [Monoid G] [MulAction G E] {f : E → E}
    (hf : isEquivariantMap (G := G) f) (g : G) (A : Set E) :
    f '' (g • A) = g • (f '' A) := by
  ext y
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, (hf g x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨g • x, ⟨x, hx, rfl⟩, hf g x⟩

end AttractorSymmetry

/-! ### Section 2.2: Empirical Measures and the Transport Plan Polytope -/

section EmpiricalMeasure

/-- The empirical probability measure `μ_X = (1 / N) ∑_{i=1}^N δ_{x_i}` attached to a nonempty
`N`-point cloud `X : Fin N → E`, defined via `TauCeti.Probability.empiricalMeasureOfFintype`. -/
noncomputable abbrev empiricalMeasure {E : Type*} [MeasurableSpace E] {N : ℕ} [NeZero N]
    (X : Fin N → E) : MeasureTheory.ProbabilityMeasure E :=
  TauCeti.Probability.empiricalMeasureOfFintype X

theorem empiricalMeasure_toMeasure {E : Type*} [MeasurableSpace E] {N : ℕ} [NeZero N]
    (X : Fin N → E) :
    (empiricalMeasure X : Measure E) = ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (X i)) := by
  simp [empiricalMeasure, Fintype.card_fin]

theorem empiricalMeasure_apply {E : Type*} [MeasurableSpace E] {N : ℕ} [NeZero N]
    (X : Fin N → E) {Y : Set E} (hY : MeasurableSet Y) :
    (empiricalMeasure X : Measure E) Y =
      ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, Y.indicator (1 : E → ℝ≥0∞) (X i)) := by
  simp [empiricalMeasure, Finset.mul_sum, Measure.dirac_apply' _ hY]

end EmpiricalMeasure

section TransportPlan

/-- The polytope `Π_N` of uniform `N × N` transport plans: entrywise nonnegative `N × N` real
matrices whose row and column sums all equal `1 / N`. -/
def transportPlanPolytope (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = (N : ℝ)⁻¹) ∧ (∀ j, ∑ i, P i j = (N : ℝ)⁻¹)}

theorem mem_transportPlanPolytope_iff {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} :
    P ∈ transportPlanPolytope N ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = (N : ℝ)⁻¹) ∧ (∀ j, ∑ i, P i j = (N : ℝ)⁻¹) := by
  unfold transportPlanPolytope
  rfl

/-- `P ∈ Π_N` if and only if `P = (1 / N) • M` for a doubly stochastic matrix `M`. -/
theorem mem_transportPlanPolytope_iff_exists_doublyStochastic {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} :
    P ∈ transportPlanPolytope N ↔ ∃ M ∈ doublyStochastic ℝ (Fin N), P = (N : ℝ)⁻¹ • M := by
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [mem_transportPlanPolytope_iff, ← exists_mem_doublyStochastic_eq_smul_iff hN]

/-- The uniform scaled identity matrix `(1 / N) • 1` belongs to `Π_N`. -/
theorem inv_natCast_smul_one_mem_transportPlanPolytope (N : ℕ) :
    ((N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) ∈ transportPlanPolytope N :=
  mem_transportPlanPolytope_iff_exists_doublyStochastic.mpr ⟨1, one_mem _, rfl⟩

/-- `Π_N` is nonempty for every `N : ℕ`. -/
theorem nonempty_transportPlanPolytope (N : ℕ) :
    (transportPlanPolytope N).Nonempty :=
  ⟨(N : ℝ)⁻¹ • 1, inv_natCast_smul_one_mem_transportPlanPolytope N⟩

/-- The transpose of a transport plan in `Π_N` also lies in `Π_N`. -/
theorem transpose_mem_transportPlanPolytope {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ transportPlanPolytope N) :
    Pᵀ ∈ transportPlanPolytope N :=
  ⟨fun i j ↦ hP.1 j i, fun i ↦ hP.2.2 i, fun j ↦ hP.2.1 j⟩

/-- Gluing two transport plans `P, Q ∈ Π_N` via `R_{ik} = N ∑_j P_{ij} Q_{jk}` yields a plan
in `Π_N`. -/
theorem glue_mem_transportPlanPolytope {N : ℕ} [NeZero N] {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ transportPlanPolytope N) (hQ : Q ∈ transportPlanPolytope N) :
    ((N : ℝ) • (P * Q)) ∈ transportPlanPolytope N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
  · simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact mul_nonneg hNnonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP.1 i j) (hQ.1 j k))
  · simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∑ j : Fin N, ∑ k : Fin N, P i j * Q j k =
        ∑ j : Fin N, P i j * (N : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hQ.2.1 j]
    rw [hrow, ← Finset.sum_mul, hP.2.1 i]
    field_simp [hN0]
  · simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcol : ∑ j : Fin N, ∑ i : Fin N, P i j * Q j k =
        ∑ j : Fin N, (N : ℝ)⁻¹ * Q j k :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hP.2.2 j]
    rw [hcol, ← Finset.mul_sum, hQ.2.2 k]
    field_simp [hN0]

/-- `Π_N` is convex. -/
theorem convex_transportPlanPolytope (N : ℕ) :
    Convex ℝ (transportPlanPolytope N) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hP.1 i j)) (mul_nonneg hb (hQ.1 i j)), ?_, ?_⟩
  · intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP.2.1 i, hQ.2.1 i]
    calc a * (N : ℝ)⁻¹ + b * (N : ℝ)⁻¹ = (a + b) * (N : ℝ)⁻¹ := by ring
      _ = (N : ℝ)⁻¹ := by rw [hab, one_mul]
  · intro j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP.2.2 j, hQ.2.2 j]
    calc a * (N : ℝ)⁻¹ + b * (N : ℝ)⁻¹ = (a + b) * (N : ℝ)⁻¹ := by ring
      _ = (N : ℝ)⁻¹ := by rw [hab, one_mul]

/-- Every entry of a plan in `Π_N` is bounded between `0` and `(N : ℝ)⁻¹`. -/
theorem mem_Icc_of_mem_transportPlanPolytope {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ transportPlanPolytope N) (i j : Fin N) :
    P i j ∈ Set.Icc (0 : ℝ) (N : ℝ)⁻¹ := by
  refine ⟨hP.1 i j, ?_⟩
  calc P i j ≤ ∑ k, P i k := Finset.single_le_sum (fun k _ ↦ hP.1 i k) (Finset.mem_univ j)
    _ = (N : ℝ)⁻¹ := hP.2.1 i

private lemma continuous_entry {N : ℕ} (i j : Fin N) :
    Continuous (fun P : Matrix (Fin N) (Fin N) ℝ ↦ P i j) := by
  have hof : Continuous (fun P : Matrix (Fin N) (Fin N) ℝ ↦ fun r c ↦ P r c) :=
    continuous_matrixOf.mp continuous_id
  exact (continuous_apply j).comp ((continuous_apply i).comp hof)

/-- `Π_N` is compact in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem isCompact_transportPlanPolytope (N : ℕ) :
    IsCompact (transportPlanPolytope N) := by
  have hbox : IsCompact {P : Matrix (Fin N) (Fin N) ℝ | ∀ i j, P i j ∈ Set.Icc (0 : ℝ) (N : ℝ)⁻¹} :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (transportPlanPolytope N) := by
    have h1 : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ i j, 0 ≤ P i j} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (continuous_entry i j)
    have h2 : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ i, ∑ j, P i j = (N : ℝ)⁻¹} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
      have hrow : ∀ j : Fin N, Continuous (fun P : Matrix (Fin N) (Fin N) ℝ ↦ P i j) :=
        fun j ↦ continuous_entry i j
      fun_prop
    have h3 : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ j, ∑ i, P i j = (N : ℝ)⁻¹} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
      have hcol : ∀ i : Fin N, Continuous (fun P : Matrix (Fin N) (Fin N) ℝ ↦ P i j) :=
        fun i ↦ continuous_entry i j
      fun_prop
    exact h1.inter (h2.inter h3)
  refine hbox.of_isClosed_subset hclosed fun P hP i j ↦ mem_Icc_of_mem_transportPlanPolytope hP i j

end TransportPlan

/-! ### Empirical $p$-Wasserstein Distance and Metric Properties -/

section WassersteinMetric

/-- The linear transport cost `∑_{i,j} P_{ij} d(x_i, y_j)^p` of a transport plan `P` between
two `N`-point clouds `X, Y : Fin N → E`. -/
noncomputable def transportPlanCost {E : Type*} [PseudoMetricSpace E] (p : ℝ) {N : ℕ}
    (X Y : Fin N → E) (P : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, P i j * dist (X i) (Y j) ^ p

theorem transportPlanCost_def {E : Type*} [PseudoMetricSpace E] (p : ℝ) {N : ℕ}
    (X Y : Fin N → E) (P : Matrix (Fin N) (Fin N) ℝ) :
    transportPlanCost p X Y P = ∑ i : Fin N, ∑ j : Fin N, P i j * dist (X i) (Y j) ^ p := by
  unfold transportPlanCost
  rfl

theorem transportPlanCost_nonneg {E : Type*} [PseudoMetricSpace E] (p : ℝ) {N : ℕ}
    (X Y : Fin N → E) {P : Matrix (Fin N) (Fin N) ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ transportPlanCost p X Y P :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hP i j) (Real.rpow_nonneg dist_nonneg p)

theorem continuous_transportPlanCost {E : Type*} [PseudoMetricSpace E] (p : ℝ) {N : ℕ}
    (X Y : Fin N → E) :
    Continuous (transportPlanCost p X Y) := by
  unfold transportPlanCost
  fun_prop

/-- The empirical `p`-Wasserstein distance `W_p(X, Y)` between two equal-cardinality point clouds
`X, Y : Fin N → E`, defined via the minimum transport cost over `Π_N`. -/
noncomputable def empiricalWassersteinDist {E : Type*} [PseudoMetricSpace E] (p : ℝ) {N : ℕ}
    (X Y : Fin N → E) : ℝ :=
  (sInf (transportPlanCost p X Y '' transportPlanPolytope N)) ^ (1 / p)

theorem empiricalWassersteinDist_def {E : Type*} [PseudoMetricSpace E] (p : ℝ) {N : ℕ}
    (X Y : Fin N → E) :
    empiricalWassersteinDist p X Y =
      (sInf (transportPlanCost p X Y '' transportPlanPolytope N)) ^ (1 / p) := by
  unfold empiricalWassersteinDist
  rfl

/-- The squared-Wasserstein symmetry metric `d(X, Y) := W_2(X, Y)` used in Section 3. -/
noncomputable def symmWassersteinDist {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) : ℝ :=
  empiricalWassersteinDist 2 X Y

theorem symmWassersteinDist_def {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) :
    symmWassersteinDist X Y = empiricalWassersteinDist 2 X Y := by
  unfold symmWassersteinDist
  rfl

/-- An optimal transport plan `P ∈ Π_N` minimizing `transportPlanCost p X Y` always exists. -/
theorem exists_optimal_transportPlan {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (p : ℝ) (X Y : Fin N → E) :
    ∃ P ∈ transportPlanPolytope N,
      ∀ Q ∈ transportPlanPolytope N, transportPlanCost p X Y P ≤ transportPlanCost p X Y Q :=
  (isCompact_transportPlanPolytope N).exists_isMinOn
    (nonempty_transportPlanPolytope N)
    (continuous_transportPlanCost p X Y).continuousOn

private theorem sInf_transportPlanCost_nonneg {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (p : ℝ) (X Y : Fin N → E) :
    0 ≤ sInf (transportPlanCost p X Y '' transportPlanPolytope N) :=
  Real.sInf_nonneg fun _ ⟨_, hP, hEq⟩ ↦ hEq ▸ transportPlanCost_nonneg p X Y hP.1

private theorem bddBelow_transportPlanCost_image {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (p : ℝ) (X Y : Fin N → E) :
    BddBelow (transportPlanCost p X Y '' transportPlanPolytope N) :=
  ⟨0, fun _ ⟨_, hP, hEq⟩ ↦ hEq ▸ transportPlanCost_nonneg p X Y hP.1⟩

/-- For `p > 0` and `N ≠ 0`, `W_p(X, Y)^p` equals the infimum transport cost over `Π_N`. -/
theorem empiricalWassersteinDist_rpow_eq_sInf {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    {p : ℝ} (hp : 0 < p) (X Y : Fin N → E) :
    empiricalWassersteinDist p X Y ^ p =
      sInf (transportPlanCost p X Y '' transportPlanPolytope N) := by
  rw [empiricalWassersteinDist,
    ← Real.rpow_mul (sInf_transportPlanCost_nonneg p X Y),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For `N ≠ 0`, `d(X, Y)^2` equals the infimum quadratic transport cost over `Π_N`. -/
theorem symmWassersteinDist_sq_eq_sInf {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) :
    symmWassersteinDist X Y ^ 2 = sInf (transportPlanCost 2 X Y '' transportPlanPolytope N) := by
  have h := empiricalWassersteinDist_rpow_eq_sInf (by norm_num : (0 : ℝ) < 2) X Y
  simpa only [symmWassersteinDist, Real.rpow_two] using h

/-- Any transport plan `P ∈ Π_N` upper-bounds `d(X, Y)^2`. -/
theorem symmWassersteinDist_sq_le_cost {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ transportPlanPolytope N) :
    symmWassersteinDist X Y ^ 2 ≤ transportPlanCost 2 X Y P := by
  rw [symmWassersteinDist_sq_eq_sInf]
  exact csInf_le (bddBelow_transportPlanCost_image 2 X Y) ⟨P, hP, rfl⟩

/-- `d(X, Y)` is nonnegative. -/
theorem symmWassersteinDist_nonneg {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) :
    0 ≤ symmWassersteinDist X Y :=
  Real.rpow_nonneg (sInf_transportPlanCost_nonneg 2 X Y) _

/-- `d(X, X) = 0` for any point cloud `X`. -/
@[simp]
theorem symmWassersteinDist_self {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X : Fin N → E) :
    symmWassersteinDist X X = 0 := by
  have hle : symmWassersteinDist X X ^ 2 ≤ 0 := by
    refine (symmWassersteinDist_sq_le_cost X X
      (inv_natCast_smul_one_mem_transportPlanPolytope N)).trans_eq ?_
    simp [transportPlanCost, Matrix.smul_apply, Matrix.one_apply]
  have hsq0 : symmWassersteinDist X X ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq0

/-- `d(X, Y) = d(Y, X)` (symmetry of the Wasserstein symmetry metric). -/
theorem symmWassersteinDist_comm {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) :
    symmWassersteinDist X Y = symmWassersteinDist Y X := by
  suffices h : transportPlanCost 2 X Y '' transportPlanPolytope N =
      transportPlanCost 2 Y X '' transportPlanPolytope N by
    simp only [symmWassersteinDist, empiricalWassersteinDist, h]
  ext c
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨Pᵀ, transpose_mem_transportPlanPolytope hP, ?_⟩
    simp only [transportPlanCost, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_comm]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨Pᵀ, transpose_mem_transportPlanPolytope hP, ?_⟩
    simp only [transportPlanCost, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_comm]

private lemma transportPlanCost_two_glue_le {E : Type*} [PseudoMetricSpace E] {N : ℕ} [NeZero N]
    (X Y Z : Fin N → E) {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ transportPlanPolytope N) (hQ : Q ∈ transportPlanPolytope N) :
    Real.sqrt (transportPlanCost 2 X Z ((N : ℝ) • (P * Q))) ≤
      Real.sqrt (transportPlanCost 2 X Y P) + Real.sqrt (transportPlanCost 2 Y Z Q) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let w : Fin N × Fin N × Fin N → ℝ := fun t ↦ (N : ℝ) * P t.1 t.2.1 * Q t.2.1 t.2.2
  let a : Fin N × Fin N × Fin N → ℝ := fun t ↦ Real.sqrt (w t) * dist (X t.1) (Y t.2.1)
  let b : Fin N × Fin N × Fin N → ℝ := fun t ↦ Real.sqrt (w t) * dist (Y t.2.1) (Z t.2.2)
  have hw : ∀ t, 0 ≤ w t := fun t ↦
    mul_nonneg (mul_nonneg hNnonneg (hP.1 t.1 t.2.1)) (hQ.1 t.2.1 t.2.2)
  have ha_sq : ∑ t, a t ^ 2 = transportPlanCost 2 X Y P := by
    simp only [a, mul_pow, Real.sq_sqrt (hw _), Fintype.sum_prod_type, transportPlanCost,
      Real.rpow_two, w]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ k : Fin N, (N : ℝ) * P i j * Q j k * dist (X i) (Y j) ^ 2
        = ∑ k : Fin N, ((N : ℝ) * P i j * dist (X i) (Y j) ^ 2) * Q j k :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((N : ℝ) * P i j * dist (X i) (Y j) ^ 2) * ∑ k : Fin N, Q j k :=
          (Finset.mul_sum ..).symm
      _ = P i j * dist (X i) (Y j) ^ 2 := by
          rw [hQ.2.1 j]
          field_simp [hN0]
  have hb_sq : ∑ t, b t ^ 2 = transportPlanCost 2 Y Z Q := by
    simp only [b, mul_pow, Real.sq_sqrt (hw _), Fintype.sum_prod_type, transportPlanCost,
      Real.rpow_two, w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc ∑ i : Fin N, (N : ℝ) * P i j * Q j k * dist (Y j) (Z k) ^ 2
        = (∑ i : Fin N, P i j) * ((N : ℝ) * Q j k * dist (Y j) (Z k) ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Q j k * dist (Y j) (Z k) ^ 2 := by
          rw [hP.2.2 j]
          field_simp [hN0]
  have hR_le : transportPlanCost 2 X Z ((N : ℝ) • (P * Q)) ≤ ∑ t, (a t + b t) ^ 2 := by
    have hR_eq : transportPlanCost 2 X Z ((N : ℝ) • (P * Q)) =
        ∑ t, w t * dist (X t.1) (Z t.2.2) ^ 2 := by
      simp only [transportPlanCost, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
        Real.rpow_two, Fintype.sum_prod_type, w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hR_eq]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have htri : dist (X t.1) (Z t.2.2) ≤ dist (X t.1) (Y t.2.1) + dist (Y t.2.1) (Z t.2.2) :=
      dist_triangle _ _ _
    have hsq_le : dist (X t.1) (Z t.2.2) ^ 2 ≤
        (dist (X t.1) (Y t.2.1) + dist (Y t.2.1) (Z t.2.2)) ^ 2 := by gcongr
    calc w t * dist (X t.1) (Z t.2.2) ^ 2
        ≤ w t * (dist (X t.1) (Y t.2.1) + dist (Y t.2.1) (Z t.2.2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (hw t)
      _ = (a t + b t) ^ 2 := by
          simp only [a, b]
          calc w t * (dist (X t.1) (Y t.2.1) + dist (Y t.2.1) (Z t.2.2)) ^ 2
              = (Real.sqrt (w t)) ^ 2 *
                  (dist (X t.1) (Y t.2.1) + dist (Y t.2.1) (Z t.2.2)) ^ 2 := by
                rw [Real.sq_sqrt (hw t)]
            _ = (Real.sqrt (w t) * dist (X t.1) (Y t.2.1) +
                  Real.sqrt (w t) * dist (Y t.2.1) (Z t.2.2)) ^ 2 := by ring
  have hcs : ∑ t, a t * b t ≤ Real.sqrt (∑ t, a t ^ 2) * Real.sqrt (∑ t, b t ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hsum_ab : ∑ t, (a t + b t) ^ 2 ≤
      (Real.sqrt (∑ t, a t ^ 2) + Real.sqrt (∑ t, b t ^ 2)) ^ 2 := by
    have hexp : ∑ t, (a t + b t) ^ 2 =
        ∑ t, a t ^ 2 + 2 * ∑ t, a t * b t + ∑ t, b t ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    calc ∑ t, (a t + b t) ^ 2
        = ∑ t, a t ^ 2 + 2 * ∑ t, a t * b t + ∑ t, b t ^ 2 := hexp
      _ ≤ ∑ t, a t ^ 2 + 2 * (Real.sqrt (∑ t, a t ^ 2) * Real.sqrt (∑ t, b t ^ 2)) +
            ∑ t, b t ^ 2 := by linarith
      _ = (Real.sqrt (∑ t, a t ^ 2)) ^ 2 +
            2 * (Real.sqrt (∑ t, a t ^ 2) * Real.sqrt (∑ t, b t ^ 2)) +
            (Real.sqrt (∑ t, b t ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)]
      _ = (Real.sqrt (∑ t, a t ^ 2) + Real.sqrt (∑ t, b t ^ 2)) ^ 2 := by ring
  rw [← ha_sq, ← hb_sq]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  exact hR_le.trans hsum_ab

/-- Triangle inequality for the empirical 2-Wasserstein symmetry metric:
`d(X, Z) ≤ d(X, Y) + d(Y, Z)`. -/
theorem symmWassersteinDist_triangle {E : Type*} [PseudoMetricSpace E] {N : ℕ} [NeZero N]
    (X Y Z : Fin N → E) :
    symmWassersteinDist X Z ≤ symmWassersteinDist X Y + symmWassersteinDist Y Z := by
  obtain ⟨P, hP, hPmin⟩ := exists_optimal_transportPlan 2 X Y
  obtain ⟨Q, hQ, hQmin⟩ := exists_optimal_transportPlan 2 Y Z
  have hR : ((N : ℝ) • (P * Q)) ∈ transportPlanPolytope N :=
    glue_mem_transportPlanPolytope hP hQ
  have hP_eq : Real.sqrt (transportPlanCost 2 X Y P) = symmWassersteinDist X Y := by
    have h1 : transportPlanCost 2 X Y P = symmWassersteinDist X Y ^ 2 := by
      rw [symmWassersteinDist_sq_eq_sInf]
      exact le_antisymm
        (le_csInf ⟨_, ⟨P, hP, rfl⟩⟩ fun _ ⟨Q', hQ', hEq⟩ ↦ hEq ▸ hPmin Q' hQ')
        (csInf_le (bddBelow_transportPlanCost_image 2 X Y) ⟨P, hP, rfl⟩)
    rw [h1, Real.sqrt_sq (symmWassersteinDist_nonneg X Y)]
  have hQ_eq : Real.sqrt (transportPlanCost 2 Y Z Q) = symmWassersteinDist Y Z := by
    have h1 : transportPlanCost 2 Y Z Q = symmWassersteinDist Y Z ^ 2 := by
      rw [symmWassersteinDist_sq_eq_sInf]
      exact le_antisymm
        (le_csInf ⟨_, ⟨Q, hQ, rfl⟩⟩ fun _ ⟨Q', hQ', hEq⟩ ↦ hEq ▸ hQmin Q' hQ')
        (csInf_le (bddBelow_transportPlanCost_image 2 Y Z) ⟨Q, hQ, rfl⟩)
    rw [h1, Real.sqrt_sq (symmWassersteinDist_nonneg Y Z)]
  have hXZ_le : symmWassersteinDist X Z ≤
      Real.sqrt (transportPlanCost 2 X Z ((N : ℝ) • (P * Q))) := by
    refine (Real.sqrt_sq (symmWassersteinDist_nonneg X Z)).symm.trans_le ?_
    exact Real.sqrt_le_sqrt (symmWassersteinDist_sq_le_cost X Z hR)
  exact hXZ_le.trans ((transportPlanCost_two_glue_le X Y Z hP hQ).trans_eq (by rw [hP_eq, hQ_eq]))

/-- Any distance-preserving map preserves `empiricalWassersteinDist p`. -/
theorem empiricalWassersteinDist_comp {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (p : ℝ) {N : ℕ} {φ : E → F} (hφ : ∀ x y, dist (φ x) (φ y) = dist x y)
    (X Y : Fin N → E) :
    empiricalWassersteinDist p (φ ∘ X) (φ ∘ Y) = empiricalWassersteinDist p X Y := by
  unfold empiricalWassersteinDist transportPlanCost
  simp only [Function.comp_apply, hφ]

/-- Any isometric group element `g` preserves `symmWassersteinDist`:
`d(g • X, g • Y) = d(X, Y)`. -/
theorem symmWassersteinDist_smul_smul {G E : Type*} [Monoid G] [MulAction G E]
    [PseudoMetricSpace E] (g : G) (hg : ∀ x y : E, dist (g • x) (g • y) = dist x y) {N : ℕ}
    (X Y : Fin N → E) :
    symmWassersteinDist (g • X) (g • Y) = symmWassersteinDist X Y :=
  empiricalWassersteinDist_comp 2 hg X Y

/-- **Birkhoff-von Neumann reduction**: `d(X, Y)^2` equals `(1 / N)` times the infimum over
permutations `σ : Equiv.Perm (Fin N)` of `∑ i, dist (X i) (Y (σ i))^2`. -/
theorem symmWassersteinDist_sq_eq_iInf_perm {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) :
    symmWassersteinDist X Y ^ 2 =
      (N : ℝ)⁻¹ * ⨅ σ : Equiv.Perm (Fin N), ∑ i : Fin N, dist (X i) (Y (σ i)) ^ 2 := by
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  let permCost : Equiv.Perm (Fin N) → ℝ := fun σ ↦ ∑ i : Fin N, dist (X i) (Y (σ i)) ^ 2
  have hperm_eq : ∀ σ : Equiv.Perm (Fin N),
      transportPlanCost 2 X Y ((N : ℝ)⁻¹ • σ.permMatrix ℝ) = (N : ℝ)⁻¹ * permCost σ := by
    intro σ
    simp only [transportPlanCost, Matrix.smul_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      smul_eq_mul, Real.rpow_two, permCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (σ i)) hmem
  apply le_antisymm
  · rw [Real.mul_iInf_of_nonneg hNnonneg]
    refine le_ciInf fun σ ↦ ?_
    rw [← hperm_eq σ]
    refine symmWassersteinDist_sq_le_cost X Y ?_
    exact mem_transportPlanPolytope_iff_exists_doublyStochastic.mpr
      ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic, rfl⟩
  · rw [symmWassersteinDist_sq_eq_sInf]
    refine le_csInf ⟨_, ⟨_, inv_natCast_smul_one_mem_transportPlanPolytope N, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨M, hM, rfl⟩ := mem_transportPlanPolytope_iff_exists_doublyStochastic.mp hP
    obtain ⟨w, hw0, hwsum, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
    have hcost_conv : transportPlanCost 2 X Y ((N : ℝ)⁻¹ • M) =
        ∑ σ : Equiv.Perm (Fin N), w σ * ((N : ℝ)⁻¹ * permCost σ) := by
      rw [← hwM]
      simp only [transportPlanCost, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext y
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm, ← hperm_eq σ]
      simp only [transportPlanCost, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcost_conv]
    calc (N : ℝ)⁻¹ * ⨅ σ, permCost σ
        = (∑ σ, w σ) * ((N : ℝ)⁻¹ * ⨅ σ, permCost σ) := by rw [hwsum, one_mul]
      _ = ∑ σ, w σ * ((N : ℝ)⁻¹ * ⨅ τ, permCost τ) := Finset.sum_mul ..
      _ ≤ ∑ σ, w σ * ((N : ℝ)⁻¹ * permCost σ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) σ) hNnonneg)
            (hw0 σ)

end WassersteinMetric

/-! ### Bridge to Canonical `TauCeti.wassersteinEDist` on `empiricalMeasure` -/

section WassersteinBridge

/-- A matrix `P : Matrix (Fin N) (Fin N) ℝ` lies in `transportPlanPolytope N` if and only if its
entries form a `MeasureTheory.IsDiscreteCoupling` between uniform weight vectors `i ↦ 1 / N`. -/
theorem mem_transportPlanPolytope_iff_isDiscreteCoupling {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} :
    P ∈ transportPlanPolytope N ↔
      MeasureTheory.IsDiscreteCoupling (fun _ : Fin N ↦ (N : ℝ)⁻¹)
        (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun i j ↦ P i j) := by
  rw [mem_transportPlanPolytope_iff]
  exact ⟨fun ⟨h0, hr, hc⟩ ↦ ⟨h0, hr, hc⟩, fun ⟨h0, hr, hc⟩ ↦ ⟨h0, hr, hc⟩⟩

private lemma empiricalMeasure_eq_finiteProbMeasure {E : Type*} [MeasurableSpace E] {N : ℕ}
    [NeZero N] (X : Fin N → E) :
    (empiricalMeasure X : Measure E) =
      MeasureTheory.finiteProbMeasure X (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [empiricalMeasure_toMeasure, MeasureTheory.finiteProbMeasure_def]
  simp [ENNReal.ofReal_inv_of_pos hNpos]

private lemma sum_ofReal_mul_edist_rpow {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (X Y : Fin N → E) {W : Fin N → Fin N → ℝ} (hW : ∀ i j, 0 ≤ W i j) {p : ℝ} (hp : 0 < p) :
    (∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (X i) (Y j) ^ p) =
      ENNReal.ofReal (transportPlanCost p X Y (Matrix.of W)) := by
  simp only [transportPlanCost_def, Matrix.of_apply]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hW i j) (Real.rpow_nonneg dist_nonneg p))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hW i j) (Real.rpow_nonneg dist_nonneg p))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le, ← ENNReal.ofReal_mul (hW i j)]

/-- **Canonical Wasserstein bridge (`\eqref{eq:wasserstein}`)**: for `N ≥ 1`, `p > 0`, and
`X, Y : Fin N → E`, `empiricalWassersteinDist p X Y` coincides with
`(TauCeti.wassersteinEDist (ENNReal.ofReal p) (empiricalMeasure X) (empiricalMeasure Y)).toReal`. -/
theorem empiricalWassersteinDist_eq_wassersteinEDist_toReal {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [PseudoMetricSpace E] {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p)
    (X Y : Fin N → E) :
    empiricalWassersteinDist p X Y =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (empiricalMeasure X : Measure E) (empiricalMeasure Y : Measure E)).toReal := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp.le
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := by simp [w, Fintype.card_fin]
  have hpow_eq :
      empiricalWassersteinDist p X Y ^ p =
        (TauCeti.wassersteinEDist q
          (empiricalMeasure X : Measure E) (empiricalMeasure Y : Measure E)).toReal ^ p := by
    rw [empiricalWassersteinDist_rpow_eq_sInf hp X Y,
      empiricalMeasure_eq_finiteProbMeasure X, empiricalMeasure_eq_finiteProbMeasure Y]
    apply le_antisymm
    · obtain ⟨W, hW, hWatt⟩ :=
        MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq hq0 hq X Y hw hw
      rw [hq_toReal, sum_ofReal_mul_edist_rpow X Y hW.nonneg hp] at hWatt
      have hreal := congrArg ENNReal.toReal hWatt
      have hcost_nonneg : 0 ≤ transportPlanCost p X Y (Matrix.of W) :=
        transportPlanCost_nonneg p X Y fun i j ↦ hW.nonneg i j
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hcost_nonneg] at hreal
      change
        (TauCeti.wassersteinEDist q (finiteProbMeasure X w) (finiteProbMeasure Y w)).toReal ^ p =
          transportPlanCost p X Y (Matrix.of W) at hreal
      rw [hreal]
      exact csInf_le (bddBelow_transportPlanCost_image p X Y)
        ⟨Matrix.of W, mem_transportPlanPolytope_iff_isDiscreteCoupling.mpr hW, rfl⟩
    · refine le_csInf ⟨_, ⟨_, inv_natCast_smul_one_mem_transportPlanPolytope N, rfl⟩⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      have hW : MeasureTheory.IsDiscreteCoupling w w (fun i j ↦ P i j) :=
        mem_transportPlanPolytope_iff_isDiscreteCoupling.mp hP
      have hle :=
        MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling hq0 hq X Y hW
      rw [hq_toReal, sum_ofReal_mul_edist_rpow X Y hW.nonneg hp] at hle
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      have hcost_nonneg : 0 ≤ transportPlanCost p X Y (Matrix.of fun i j ↦ P i j) :=
        transportPlanCost_nonneg p X Y hP.1
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hcost_nonneg] at hreal
      exact hreal
  have hnonneg1 : 0 ≤ empiricalWassersteinDist p X Y :=
    Real.rpow_nonneg (sInf_transportPlanCost_nonneg p X Y) _
  have hnonneg2 :
      0 ≤ (TauCeti.wassersteinEDist q
        (empiricalMeasure X : Measure E) (empiricalMeasure Y : Measure E)).toReal :=
    ENNReal.toReal_nonneg
  exact Real.rpow_left_injOn hp.ne' hnonneg1 hnonneg2 hpow_eq

/-- **Canonical `W_2` symmetry metric bridge (`main.tex:84`)**: for `N ≥ 1` and
`X, Y : Fin N → E`, `symmWassersteinDist X Y` coincides with
`(TauCeti.wassersteinEDist 2 (empiricalMeasure X) (empiricalMeasure Y)).toReal`. -/
theorem symmWassersteinDist_eq_wassersteinEDist_toReal {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [PseudoMetricSpace E] {N : ℕ} [NeZero N]
    (X Y : Fin N → E) :
    symmWassersteinDist X Y =
      (TauCeti.wassersteinEDist 2
        (empiricalMeasure X : Measure E) (empiricalMeasure Y : Measure E)).toReal := by
  have h := empiricalWassersteinDist_eq_wassersteinEDist_toReal (by norm_num : (0 : ℝ) < 2) X Y
  simpa only [symmWassersteinDist, ENNReal.ofReal_ofNat] using h

end WassersteinBridge

end Papers.arxiv_2510_16509

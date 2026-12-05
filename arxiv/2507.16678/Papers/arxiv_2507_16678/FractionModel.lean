/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.FiniteElement.PlanarTriangle
public import TauCeti.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FinCases

/-!
# Discrete Fraction Model for Multi-Frequency Electrical Impedance Tomography

This module formalizes the discrete fraction model of multi-frequency Electrical Impedance
Tomography (mfEIT) over finite measurable domain partitions, tissue-fraction constraint sets,
known tissue conductivity spectra, finite-element stiffness integral averaging, and concrete
experimental spectral matrices under standard Lean axioms.

## Main declarations

* `IsMeasurablePartition`, `volume_part_pos`, `volume_part_lt_top`, `volume_real_part_pos`:
  finite measurable domain partitions (`0 < μ(Ω_n) < ∞`).
* `piecewiseConductivity`, `piecewiseConductivity_eq_of_mem`,
  `piecewiseConductivity_eq_zero_of_notMem`, `aestronglyMeasurable_piecewiseConductivity`,
  `memLp_top_piecewiseConductivity`, `piecewiseConductivity_bounds`: piecewise constant
  conductivities and $L^\infty$ bounds.
* `matrixEquivCols`, `fracSet`, `fracSetInterior`, `mem_fracSet_iff_isSimplexWeightOn`,
  `mem_fracSet_iff_mem_range_stdSimplex_weights`, `fracSetEquivStdSimplex`, `convex_fracSet`,
  `convex_fracSetInterior`, `isClosed_fracSet`, `isBounded_fracSet`, `isCompact_fracSet`,
  `closure_fracSetInterior_eq`, `midpoint_mem_fracSet`: column-block vectorization, fraction
  simplex product $\Gamma$ and relative interior $\mathrm{ri}(\Gamma)$, bridges to
  `Finset.IsSimplexWeightOn` and `Convexity.StdSimplex`, and convex/compact/density properties.
* `discreteConductivity`, `sigmaOfFrac`, `mulVec_bounds_of_mem_fracSet`, `sigmaOfFrac_bounds`:
  discrete fraction conductivity matrix $\mathbf{F}\mathbf{E}$ and reconstructed conductivity
  $\sigma_F$.
* `integral_piecewise_grad_mul_eq_sum`, `pairToEuclidean`, `integral_p1Grad_mul_eq_sum`,
  `IsMeasurableSubpartition`, `volumeFractionMat`, `volumeFraction_mem_fracSet`,
  `integral_subpartition_eq_sum`, `integral_subpartition_eq_volume_mul_fraction`: $P_1$ stiffness
  factorization (`FiniteElement.PlanarTriangle.p1Grad`) and volume-fraction averaging.
* `overlapSpectraMatrix`, `overlapRefSpectrum`, `noOverlapSpectraMatrix`, `noOverlapRefSpectrum`,
  `unitDisk2D`, `halfDiskPart`, `halfDiskSubpart`, `isMeasurablePartition_halfDiskPart`,
  `volumeFractionMat_halfDisk_mem_fracSet`: concrete Section 5.2 spectral matrices and half-disk
  partition witness.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678`):
* Section 2.1 (`\label{sec:problem}`, `\eqref{eq:sigma}`): `IsMeasurablePartition`,
  `volume_part_pos`, `volume_part_lt_top`, `volume_real_part_pos`, `piecewiseConductivity`,
  `piecewiseConductivity_eq_of_mem`, `piecewiseConductivity_eq_zero_of_notMem`,
  `aestronglyMeasurable_piecewiseConductivity`, `memLp_top_piecewiseConductivity`,
  `piecewiseConductivity_bounds`.
* Section 2.1 & 2.3 (`\eqref{eq:frac_constraint}`, `\eqref{eq:gamma}`): `matrixEquivCols`,
  `fracSet`, `fracSetInterior`, `mem_fracSet_iff_isSimplexWeightOn`,
  `mem_fracSet_iff_mem_range_stdSimplex_weights`, `fracSetEquivStdSimplex`, `fracSet_le_one`,
  `fracSetInterior_subset_fracSet`, `fracSetInterior_nonempty`, `fracSet_nonempty`,
  `convex_fracSet`, `convex_fracSetInterior`, `isClosed_fracSet`, `isBounded_fracSet`,
  `isCompact_fracSet`, `closure_fracSetInterior_eq`, `midpoint_mem_fracSet`.
* Section 2.1 (`\eqref{eq:sigman}`, `\eqref{eq:matE}`, `\eqref{eq:discreteFM}`,
  `\eqref{eq:Ftosigma}`): `discreteConductivity`, `sigmaOfFrac`, `mulVec_bounds_of_mem_fracSet`,
  `sigmaOfFrac_bounds`.
* Section 2.2 Remark 1: `integral_piecewise_grad_mul_eq_sum`,
  `pairToEuclidean`, `integral_p1Grad_mul_eq_sum`, `IsMeasurableSubpartition`, `volumeFractionMat`,
  `volumeFraction_mem_fracSet`, `integral_subpartition_eq_sum`,
  `integral_subpartition_eq_volume_mul_fraction`.
* Section 5.2: `overlapSpectraMatrix`, `overlapRefSpectrum`,
  `noOverlapSpectraMatrix`, `noOverlapRefSpectrum`, `unitDisk2D`, `halfDiskPart`,
  `halfDiskSubpart`, `isMeasurablePartition_halfDiskPart`,
  `isMeasurableSubpartition_halfDiskSubpart`, `volumeFractionMat_halfDisk_mem_fracSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_16678

open MeasureTheory Set
open scoped InnerProductSpace Matrix

/-! ### 1. Domain Partition and Piecewise Constant Conductivity -/

section DomainPartition

variable {d : ℕ}

/-- A finite family `part : Fin N → Set (EuclideanSpace ℝ (Fin d))` is a measurable partition of
`Ω` when its pieces are measurable subsets of `Ω`, pairwise disjoint, cover `Ω`, and each piece
has strictly positive finite Lebesgue measure. -/
def IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) {N : ℕ}
    (part : Fin N → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ n, MeasurableSet (part n)) ∧ (∀ n, part n ⊆ Ω) ∧
    Pairwise (fun m n ↦ Disjoint (part m) (part n)) ∧ (⋃ n, part n) = Ω ∧
    ∀ n, 0 < volume (part n) ∧ volume (part n) < ⊤

lemma isMeasurablePartition_def (Ω : Set (EuclideanSpace ℝ (Fin d))) {N : ℕ}
    (part : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    IsMeasurablePartition Ω part = ((∀ n, MeasurableSet (part n)) ∧ (∀ n, part n ⊆ Ω) ∧
      Pairwise (fun m n ↦ Disjoint (part m) (part n)) ∧ (⋃ n, part n) = Ω ∧
      ∀ n, 0 < volume (part n) ∧ volume (part n) < ⊤) := rfl

@[simp, grind =]
lemma isMeasurablePartition_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} :
    IsMeasurablePartition Ω part ↔ (∀ n, MeasurableSet (part n)) ∧ (∀ n, part n ⊆ Ω) ∧
      Pairwise (fun m n ↦ Disjoint (part m) (part n)) ∧ (⋃ n, part n) = Ω ∧
      ∀ n, 0 < volume (part n) ∧ volume (part n) < ⊤ := Iff.rfl

/-- Every piece of a measurable partition is measurable. -/
lemma IsMeasurablePartition.measurableSet {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (h : IsMeasurablePartition Ω part)
    (n : Fin N) : MeasurableSet (part n) := h.1 n
/-- Every piece of a measurable partition of `Ω` lies in `Ω`. -/
lemma IsMeasurablePartition.subset {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (h : IsMeasurablePartition Ω part)
    (n : Fin N) : part n ⊆ Ω := h.2.1 n
/-- Distinct pieces of a measurable partition are disjoint. -/
lemma IsMeasurablePartition.pairwiseDisjoint {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (h : IsMeasurablePartition Ω part) :
    Pairwise (fun m n ↦ Disjoint (part m) (part n)) := h.2.2.1
/-- The union of the pieces of a measurable partition of `Ω` equals `Ω`. -/
lemma IsMeasurablePartition.iUnion_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (h : IsMeasurablePartition Ω part) :
    (⋃ n, part n) = Ω := h.2.2.2.1
/-- The domain `Ω` of a finite measurable partition is measurable. -/
lemma IsMeasurablePartition.measurableSet_domain {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (h : IsMeasurablePartition Ω part) :
    MeasurableSet Ω :=
  h.iUnion_eq ▸ MeasurableSet.iUnion h.measurableSet
/-- Each piece of a measurable partition has strictly positive Lebesgue measure. -/
theorem volume_part_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (n : Fin N) : 0 < volume (part n) :=
  (hpart.2.2.2.2 n).1
/-- Each piece of a measurable partition has finite Lebesgue measure. -/
theorem volume_part_lt_top {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (n : Fin N) : volume (part n) < ⊤ :=
  (hpart.2.2.2.2 n).2
/-- Each piece of a measurable partition has strictly positive real Lebesgue measure. -/
theorem volume_real_part_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (n : Fin N) : 0 < volume.real (part n) :=
  ENNReal.toReal_pos (volume_part_pos hpart n).ne' (volume_part_lt_top hpart n).ne
/-- The domain `Ω` of a finite measurable partition has finite Lebesgue measure. -/
lemma IsMeasurablePartition.volume_domain_lt_top {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) : volume Ω < ⊤ := by
  rw [← hpart.iUnion_eq]
  exact (measure_iUnion_fintype_le volume part).trans_lt
    (ENNReal.sum_lt_top.mpr fun n _ ↦ volume_part_lt_top hpart n)
/-- A point lying in two pieces of a measurable partition forces their indices to agree. -/
lemma IsMeasurablePartition.eq_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) {m n : Fin N} {x : EuclideanSpace ℝ (Fin d)}
    (hm : x ∈ part m) (hn : x ∈ part n) : m = n := by
  by_contra hne
  exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hne) hm hn

variable {N : ℕ}

/-- Piecewise constant conductivity `σ(x) = ∑ n, σ n · 1_{part n}(x)` supported on `part`. -/
noncomputable def piecewiseConductivity (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (σ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n, (part n).indicator (fun _ ↦ σ n) x

lemma piecewiseConductivity_def (part : Fin N → Set (EuclideanSpace ℝ (Fin d))) (σ : Fin N → ℝ) :
    piecewiseConductivity part σ = fun x ↦ ∑ n, (part n).indicator (fun _ ↦ σ n) x := rfl
@[simp, grind =]
lemma piecewiseConductivity_apply (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (σ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConductivity part σ x = ∑ n, (part n).indicator (fun _ ↦ σ n) x := rfl

/-- On `part n`, `piecewiseConductivity part σ` evaluates to `σ n`. -/
theorem piecewiseConductivity_eq_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    (σ : Fin N → ℝ) {n : Fin N} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ part n) :
    piecewiseConductivity part σ x = σ n := by
  rw [piecewiseConductivity_apply, Finset.sum_eq_single n]
  · simp [hx]
  · intro m _ hm
    have hnot : x ∉ part m := fun hxm ↦ hm (hpart.eq_of_mem hxm hx)
    simp [hnot]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Outside `Ω`, `piecewiseConductivity part σ` vanishes identically. -/
theorem piecewiseConductivity_eq_zero_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    (σ : Fin N → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ω) :
    piecewiseConductivity part σ x = 0 := by
  rw [piecewiseConductivity_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hnot : x ∉ part n := fun hxn ↦ hx (hpart.subset n hxn)
  simp [hnot]

/-- Every piecewise constant conductivity on a measurable partition is a.e. strongly measurable. -/
theorem aestronglyMeasurable_piecewiseConductivity {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    (σ : Fin N → ℝ) : AEStronglyMeasurable (piecewiseConductivity part σ) volume := by
  rw [show piecewiseConductivity part σ = ∑ n, (part n).indicator (fun _ ↦ σ n) by
    ext x; simp [piecewiseConductivity_apply]]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun n _ ↦
    (aestronglyMeasurable_const (b := σ n)).indicator (hpart.measurableSet n)

/-- Every piecewise constant conductivity on a measurable partition belongs to $L^\infty(\Omega)$.
-/
theorem memLp_top_piecewiseConductivity {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    (σ : Fin N → ℝ) : MemLp (piecewiseConductivity part σ) ⊤ (volume.restrict Ω) := by
  refine memLp_top_of_bound (aestronglyMeasurable_piecewiseConductivity hpart σ).restrict
    (∑ n, |σ n|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, piecewiseConductivity_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  by_cases hx : x ∈ part n <;> simp [hx]

/-- Uniform subdomain bounds `c₀ ≤ σ n ≤ c₁` propagate pointwise on `Ω` to
`piecewiseConductivity part σ`. -/
theorem piecewiseConductivity_bounds {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    {σ : Fin N → ℝ} {c₀ c₁ : ℝ} (hσ : ∀ n, c₀ ≤ σ n ∧ σ n ≤ c₁)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    c₀ ≤ piecewiseConductivity part σ x ∧ piecewiseConductivity part σ x ≤ c₁ := by
  have hmem : x ∈ ⋃ n, part n := hpart.iUnion_eq.symm ▸ hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  rw [piecewiseConductivity_eq_of_mem hpart σ hn]
  exact hσ n

end DomainPartition

/-! ### 2. Fraction Matrix, Column Blocks, Constraint Set `Γ`, and Relative Interior -/

section FractionConstraint

/-- Linear equivalence between an `N × T` fraction matrix and its `T` column blocks in
`Fin N → ℝ`, matching the vectorization `[F]_j = f_j`. -/
def matrixEquivCols (N T : ℕ) : Matrix (Fin N) (Fin T) ℝ ≃ₗ[ℝ] (Fin T → Fin N → ℝ) where
  toFun F j n := F n j
  invFun f := Matrix.of fun n j ↦ f j n
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma matrixEquivCols_def (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) :
    matrixEquivCols N T F = fun j n ↦ F n j := rfl
@[simp, grind =]
lemma matrixEquivCols_apply (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) (j : Fin T) (n : Fin N) :
    matrixEquivCols N T F j n = F n j := rfl
@[simp, grind =]
lemma matrixEquivCols_symm_apply (N T : ℕ) (f : Fin T → Fin N → ℝ) (n : Fin N) (j : Fin T) :
    (matrixEquivCols N T).symm f n j = f j n := rfl

/-- The feasible tissue-fraction constraint set `Γ ⊆ ℝ^{N × T}` of row-stochastic matrices with
nonnegative entries and unit row sums. -/
def fracSet (N T : ℕ) : Set (Matrix (Fin N) (Fin T) ℝ) :=
  {F | (∀ n j, 0 ≤ F n j) ∧ ∀ n, ∑ j, F n j = 1}
lemma fracSet_def (N T : ℕ) :
    fracSet N T = {F : Matrix (Fin N) (Fin T) ℝ | (∀ n j, 0 ≤ F n j) ∧ ∀ n, ∑ j, F n j = 1} :=
  rfl
@[simp, grind =]
lemma mem_fracSet_iff {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} :
    F ∈ fracSet N T ↔ (∀ n j, 0 ≤ F n j) ∧ ∀ n, ∑ j, F n j = 1 := Iff.rfl

/-- The relative interior `ri(Γ)` consisting of row-stochastic matrices with strictly positive
entries. -/
def fracSetInterior (N T : ℕ) : Set (Matrix (Fin N) (Fin T) ℝ) :=
  {F | (∀ n j, 0 < F n j) ∧ ∀ n, ∑ j, F n j = 1}
lemma fracSetInterior_def (N T : ℕ) :
    fracSetInterior N T =
      {F : Matrix (Fin N) (Fin T) ℝ | (∀ n j, 0 < F n j) ∧ ∀ n, ∑ j, F n j = 1} := rfl
@[simp, grind =]
lemma mem_fracSetInterior_iff {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} :
    F ∈ fracSetInterior N T ↔ (∀ n j, 0 < F n j) ∧ ∀ n, ∑ j, F n j = 1 := Iff.rfl

/-- A matrix `F` lies in `fracSet N T` iff each row is a `Finset.IsSimplexWeightOn` weight. -/
theorem mem_fracSet_iff_isSimplexWeightOn {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} :
    F ∈ fracSet N T ↔ ∀ n : Fin N, Finset.IsSimplexWeightOn Finset.univ (F n) := by
  simp only [mem_fracSet_iff, Finset.isSimplexWeightOn_iff, Finset.mem_univ, forall_true_left,
    forall_and]

/-- A matrix `F` lies in `fracSet N T` iff each row is a weight vector of
`Convexity.StdSimplex ℝ (Fin T)`. -/
theorem mem_fracSet_iff_mem_range_stdSimplex_weights {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} :
    F ∈ fracSet N T ↔
      ∀ n : Fin N, F n ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin T) ↦ ⇑t.weights) := by
  simp only [mem_fracSet_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, forall_and]

/-- Explicit equivalence between `fracSet N T` and `Fin N → Convexity.StdSimplex ℝ (Fin T)`. -/
noncomputable def fracSetEquivStdSimplex (N T : ℕ) :
    fracSet N T ≃ (Fin N → Convexity.StdSimplex ℝ (Fin T)) where
  toFun F n :=
    { weights := Finsupp.equivFunOnFinite.symm (F.1 n)
      nonneg := fun j ↦ by simpa using F.2.1 n j
      total := by simpa [Finsupp.sum_fintype] using F.2.2 n }
  invFun w :=
    ⟨Matrix.of fun n j ↦ (w n).weights j,
      ⟨fun n j ↦ (w n).weights_nonneg j, fun n ↦ (w n).total_of_fintype⟩⟩
  left_inv F := by ext n j; simp
  right_inv w := by ext n j; simp
@[simp, grind =]
lemma fracSetEquivStdSimplex_apply {N T : ℕ} (F : fracSet N T) (n : Fin N) (j : Fin T) :
    (fracSetEquivStdSimplex N T F n).weights j = F.1 n j := by simp [fracSetEquivStdSimplex]
@[simp, grind =]
lemma fracSetEquivStdSimplex_symm_apply {N T : ℕ}
    (w : Fin N → Convexity.StdSimplex ℝ (Fin T)) (n : Fin N) (j : Fin T) :
    ((fracSetEquivStdSimplex N T).symm w).1 n j = (w n).weights j := rfl

/-- Every entry of a matrix in `fracSet N T` is at most `1`. -/
theorem fracSet_le_one {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T)
    (n : Fin N) (j : Fin T) : F n j ≤ 1 :=
  hF.2 n ▸ Finset.single_le_sum (fun k _ ↦ hF.1 n k) (Finset.mem_univ j)

/-- The relative interior `fracSetInterior N T` is contained in `fracSet N T`. -/
theorem fracSetInterior_subset_fracSet (N T : ℕ) : fracSetInterior N T ⊆ fracSet N T :=
  fun _ hF ↦ ⟨fun n j ↦ (hF.1 n j).le, hF.2⟩

/-- Uniform barycenter fraction matrix with every entry equal to `(T : ℝ)⁻¹`. -/
noncomputable def uniformFrac (N T : ℕ) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun _ _ ↦ (T : ℝ)⁻¹
lemma uniformFrac_def (N T : ℕ) : uniformFrac N T = Matrix.of fun _ _ ↦ (T : ℝ)⁻¹ := rfl
@[simp, grind =]
lemma uniformFrac_apply (N T : ℕ) (n : Fin N) (j : Fin T) : uniformFrac N T n j = (T : ℝ)⁻¹ := rfl

/-- For `0 < T`, `uniformFrac N T` belongs to `fracSetInterior N T`. -/
theorem uniformFrac_mem_fracSetInterior (N : ℕ) {T : ℕ} (hT : 0 < T) :
    uniformFrac N T ∈ fracSetInterior N T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨fun _ _ ↦ inv_pos.mpr hT_pos, fun _ ↦ ?_⟩
  simp only [uniformFrac_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hT_pos.ne'

/-- When `0 < T`, the relative interior `fracSetInterior N T` is nonempty. -/
theorem fracSetInterior_nonempty (N : ℕ) {T : ℕ} (hT : 0 < T) : (fracSetInterior N T).Nonempty :=
  ⟨uniformFrac N T, uniformFrac_mem_fracSetInterior N hT⟩

/-- When `0 < T`, the feasible constraint set `fracSet N T` is nonempty. -/
theorem fracSet_nonempty (N : ℕ) {T : ℕ} (hT : 0 < T) : (fracSet N T).Nonempty :=
  (fracSetInterior_nonempty N hT).mono (fracSetInterior_subset_fracSet N T)

/-- The feasible fraction constraint set `fracSet N T` is convex over `ℝ`. -/
theorem convex_fracSet (N T : ℕ) : Convex ℝ (fracSet N T) := by
  rintro F hF G hG a b ha hb hab
  refine ⟨fun n j ↦ add_nonneg (mul_nonneg ha (hF.1 n j)) (mul_nonneg hb (hG.1 n j)), fun n ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hF.2 n, hG.2 n, mul_one, hab]

/-- The relative interior `fracSetInterior N T` is convex over `ℝ`. -/
theorem convex_fracSetInterior (N T : ℕ) : Convex ℝ (fracSetInterior N T) := by
  rintro F hF G hG a b ha hb hab
  refine ⟨fun n j ↦ ?_, fun n ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      simpa using mul_pos hb_pos (hG.1 n j)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hF.1 n j)) (mul_nonneg hb (hG.1 n j).le)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hF.2 n, hG.2 n, mul_one, hab]

/-- The feasible fraction constraint set `fracSet N T` is closed in `Matrix (Fin N) (Fin T) ℝ`. -/
theorem isClosed_fracSet (N T : ℕ) : IsClosed (fracSet N T) := by
  have h1 : IsClosed {F : Matrix (Fin N) (Fin T) ℝ | ∀ n j, 0 ≤ F n j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.matrix_elem n j)
  have h2 : IsClosed {F : Matrix (Fin N) (Fin T) ℝ | ∀ n, ∑ j, F n j = 1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun n ↦ isClosed_eq ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_id.matrix_elem n j
  simpa [fracSet_def, Set.ofPred_and] using h1.inter h2

section Boundedness

open scoped Matrix.Norms.Elementwise

/-- `fracSet N T` is bounded with respect to the elementwise supremum matrix norm. -/
theorem isBounded_fracSet (N T : ℕ) : Bornology.IsBounded (fracSet N T) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun F hF ↦ ?_⟩
  refine (Matrix.norm_le_iff zero_le_one).mpr fun n j ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hF.1 n j)]
  exact fracSet_le_one hF n j

end Boundedness

/-- The feasible fraction constraint set `fracSet N T` is compact in `Matrix (Fin N) (Fin T) ℝ`. -/
theorem isCompact_fracSet (N T : ℕ) : IsCompact (fracSet N T) := by
  refine IsCompact.of_isClosed_subset
    (IsCompact.matrix (isCompact_Icc (a := (0 : ℝ)) (b := 1))) (isClosed_fracSet N T) ?_
  intro F hF n j
  exact ⟨hF.1 n j, fracSet_le_one hF n j⟩

/-- When `0 < T`, the closure of `fracSetInterior N T` equals `fracSet N T`. -/
theorem closure_fracSetInterior_eq (N : ℕ) {T : ℕ} (hT : 0 < T) :
    closure (fracSetInterior N T) = fracSet N T := by
  refine Subset.antisymm (isClosed_fracSet N T |>.closure_subset_iff.mpr
    (fracSetInterior_subset_fracSet N T)) fun F hF ↦ ?_
  let U : Matrix (Fin N) (Fin T) ℝ := uniformFrac N T
  have hU : U ∈ fracSetInterior N T := uniformFrac_mem_fracSetInterior N hT
  let seq : ℕ → Matrix (Fin N) (Fin T) ℝ :=
    fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) • F + ((k : ℝ) + 2)⁻¹ • U
  have hseq_mem : ∀ k : ℕ, seq k ∈ fracSetInterior N T := by
    intro k
    have ht_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    have h1mt_nonneg : (0 : ℝ) ≤ 1 - ((k : ℝ) + 2)⁻¹ := by
      have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hk2)
    refine ⟨fun n j ↦ ?_, fun n ↦ ?_⟩
    · simp only [seq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1mt_nonneg (hF.1 n j)) (mul_pos ht_pos (hU.1 n j))
    · simp only [seq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hF.2 n, hU.2 n, mul_one]
      ring
  have htend : Filter.Tendsto seq Filter.atTop (nhds F) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlim : Filter.Tendsto seq Filter.atTop (nhds ((1 - (0 : ℝ)) • F + (0 : ℝ) • U)) :=
      ((tendsto_const_nhds.sub hinv).smul tendsto_const_nhds).add (hinv.smul tendsto_const_nhds)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using hlim
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)

/-- The midpoint `(F + G) / 2` of two feasible fraction matrices lies in `fracSet N T`. -/
theorem midpoint_mem_fracSet {N T : ℕ} {F G : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) (hG : G ∈ fracSet N T) : midpoint ℝ F G ∈ fracSet N T :=
  (convex_fracSet N T).midpoint_mem hF hG

/-- When `0 < N`, the zero matrix does not belong to `fracSet N T`. -/
theorem zero_notMem_fracSet {N T : ℕ} (hN : 0 < N) : (0 : Matrix (Fin N) (Fin T) ℝ) ∉ fracSet N T :=
  fun h ↦ by simpa using h.2 ⟨0, hN⟩

end FractionConstraint

/-! ### 3. Spectra Matrix and Discrete Fraction Model -/

section DiscreteFractionModel

/-- Discrete fraction conductivity matrix `[F * E]_{ni} = ∑ j, F n j * E j i` across `N`
subdomains, `T` tissues, and `M` frequencies. -/
def discreteConductivity {N T M : ℕ} (F : Matrix (Fin N) (Fin T) ℝ)
    (E : Matrix (Fin T) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ := F * E
lemma discreteConductivity_def {N T M : ℕ} (F : Matrix (Fin N) (Fin T) ℝ)
    (E : Matrix (Fin T) (Fin M) ℝ) : discreteConductivity F E = F * E := rfl
@[simp, grind =]
lemma discreteConductivity_apply {N T M : ℕ} (F : Matrix (Fin N) (Fin T) ℝ)
    (E : Matrix (Fin T) (Fin M) ℝ) (n : Fin N) (i : Fin M) :
    discreteConductivity F E n i = ∑ j, F n j * E j i := Matrix.mul_apply

/-- Piecewise constant conductivity `σ_F` reconstructed from fraction matrix `F` and tissue
spectrum vector `ε : Fin T → ℝ` at a single frequency. -/
noncomputable def sigmaOfFrac {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (F : Matrix (Fin N) (Fin T) ℝ) (ε : Fin T → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  piecewiseConductivity part (F *ᵥ ε)
lemma sigmaOfFrac_def {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (F : Matrix (Fin N) (Fin T) ℝ) (ε : Fin T → ℝ) :
    sigmaOfFrac part F ε = piecewiseConductivity part (F *ᵥ ε) := rfl
@[simp, grind =]
lemma sigmaOfFrac_apply {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (F : Matrix (Fin N) (Fin T) ℝ) (ε : Fin T → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sigmaOfFrac part F ε x = piecewiseConductivity part (F *ᵥ ε) x := rfl

/-- On subdomain `part n`, `sigmaOfFrac part F ε` equals the weighted average `(F *ᵥ ε) n`. -/
theorem sigmaOfFrac_eq_of_mem {d N T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    (F : Matrix (Fin N) (Fin T) ℝ) (ε : Fin T → ℝ) {n : Fin N}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ part n) :
    sigmaOfFrac part F ε x = (F *ᵥ ε) n :=
  piecewiseConductivity_eq_of_mem hpart (F *ᵥ ε) hx

/-- At frequency `i`, `sigmaOfFrac` on column `i` of `E` equals `piecewiseConductivity` on column
`i` of `discreteConductivity F E`. -/
theorem sigmaOfFrac_mul_col_eq {d N T M : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (F : Matrix (Fin N) (Fin T) ℝ) (E : Matrix (Fin T) (Fin M) ℝ) (i : Fin M) :
    sigmaOfFrac part F (fun j ↦ E j i) =
      piecewiseConductivity part (fun n ↦ discreteConductivity F E n i) := rfl

/-- For `F ∈ fracSet N T` and bounded tissue conductivities `c₀ ≤ ε j ≤ c₁`, every subdomain
effective conductivity `(F *ᵥ ε) n` satisfies `c₀ ≤ (F *ᵥ ε) n ≤ c₁`. -/
theorem mulVec_bounds_of_mem_fracSet {N T : ℕ} {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) {ε : Fin T → ℝ} {c₀ c₁ : ℝ}
    (hε : ∀ j, c₀ ≤ ε j ∧ ε j ≤ c₁) (n : Fin N) :
    c₀ ≤ (F *ᵥ ε) n ∧ (F *ᵥ ε) n ≤ c₁ := by
  simp only [Matrix.mulVec, dotProduct]
  constructor
  · calc
      c₀ = ∑ j, F n j * c₀ := by rw [← Finset.sum_mul, hF.2 n, one_mul]
      _ ≤ ∑ j, F n j * ε j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hε j).1 (hF.1 n j)
  · calc
      ∑ j, F n j * ε j ≤ ∑ j, F n j * c₁ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hε j).2 (hF.1 n j)
      _ = c₁ := by rw [← Finset.sum_mul, hF.2 n, one_mul]

/-- For `F ∈ fracSet N T` and bounded tissue conductivities `c₀ ≤ ε j ≤ c₁`,
`sigmaOfFrac part F ε` satisfies `c₀ ≤ sigmaOfFrac part F ε x ≤ c₁` everywhere on `Ω`. -/
theorem sigmaOfFrac_bounds {d N T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T) {ε : Fin T → ℝ} {c₀ c₁ : ℝ}
    (hε : ∀ j, c₀ ≤ ε j ∧ ε j ≤ c₁) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    c₀ ≤ sigmaOfFrac part F ε x ∧ sigmaOfFrac part F ε x ≤ c₁ :=
  piecewiseConductivity_bounds hpart (mulVec_bounds_of_mem_fracSet hF hε) hx

/-- For any fraction matrix `F` and tissue spectrum `ε`, `sigmaOfFrac part F ε` belongs to
$L^\infty(\Omega)$. -/
theorem memLp_top_sigmaOfFrac {d N T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hpart : IsMeasurablePartition Ω part)
    (F : Matrix (Fin N) (Fin T) ℝ) (ε : Fin T → ℝ) :
    MemLp (sigmaOfFrac part F ε) ⊤ (volume.restrict Ω) :=
  memLp_top_piecewiseConductivity hpart (F *ᵥ ε)

end DiscreteFractionModel

/-! ### 4. Stiffness Integral Factorization and Subpartition Averaging (Remark 1) -/

section RemarkOneAverages

/-- On any finite measurable partition `part` of `Ω`, if `uGrad` and `vGrad` take constant values
`gU n` and `gV n` on each piece `part n`, then the stiffness integral factors as
`∫ x in Ω, σ x * ⟪uGrad x, vGrad x⟫_ℝ = ∑ n, ⟪gU n, gV n⟫_ℝ * ∫ x in part n, σ x`. -/
theorem integral_piecewise_grad_mul_eq_sum {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IntegrableOn σ Ω) {uGrad vGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gU gV : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ n, EqOn uGrad (fun _ ↦ gU n) (part n))
    (hv : ∀ n, EqOn vGrad (fun _ ↦ gV n) (part n)) :
    ∫ x in Ω, σ x * ⟪uGrad x, vGrad x⟫_ℝ = ∑ n, ⟪gU n, gV n⟫_ℝ * ∫ x in part n, σ x := by
  have hpiece_eq : ∀ n, EqOn (fun x ↦ σ x * ⟪uGrad x, vGrad x⟫_ℝ)
      (fun x ↦ σ x * ⟪gU n, gV n⟫_ℝ) (part n) := fun n x hx ↦ by
    simp only [hu n hx, hv n hx]
  have hint_piece : ∀ n, IntegrableOn (fun x ↦ σ x * ⟪uGrad x, vGrad x⟫_ℝ) (part n) := by
    intro n
    have hconst_int : IntegrableOn (fun x ↦ σ x * ⟪gU n, gV n⟫_ℝ) (part n) :=
      (hσ.mono_set (hpart.subset n)).mul_const _
    exact hconst_int.congr_fun (fun x hx ↦ (hpiece_eq n hx).symm) (hpart.measurableSet n)
  rw [← hpart.iUnion_eq, integral_iUnion_fintype hpart.measurableSet hpart.pairwiseDisjoint
    hint_piece]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [setIntegral_congr_fun (hpart.measurableSet n) (hpiece_eq n), integral_mul_const, mul_comm]

/-- Canonical embedding of planar vector `ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
def pairToEuclidean (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

lemma pairToEuclidean_def (p : ℝ × ℝ) : pairToEuclidean p = WithLp.toLp 2 ![p.1, p.2] := rfl
@[simp, grind =] lemma pairToEuclidean_fst (p : ℝ × ℝ) : pairToEuclidean p 0 = p.1 := rfl
@[simp, grind =] lemma pairToEuclidean_snd (p : ℝ × ℝ) : pairToEuclidean p 1 = p.2 := rfl

/-- The Euclidean inner product of `pairToEuclidean p` and `pairToEuclidean q` equals
`p.1 * q.1 + p.2 * q.2`. -/
@[simp]
theorem inner_pairToEuclidean (p q : ℝ × ℝ) :
    ⟪pairToEuclidean p, pairToEuclidean q⟫_ℝ = p.1 * q.1 + p.2 * q.2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    pairToEuclidean_fst, pairToEuclidean_snd]
  ring

/-- Specialization of `integral_piecewise_grad_mul_eq_sum` to 2D `P_1` triangular finite
elements using `FiniteElement.PlanarTriangle.p1Grad`. -/
theorem integral_p1Grad_mul_eq_sum {N : ℕ} {V : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {part : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsMeasurablePartition Ω part) {σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ : IntegrableOn σ Ω) (ι : Fin N → Fin 3 → V) (tri : Fin N → Fin 3 → ℝ × ℝ)
    (u v : V → ℝ) {uGrad vGrad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ n, EqOn uGrad
      (fun _ ↦ pairToEuclidean (FiniteElement.PlanarTriangle.p1Grad (tri n) fun k ↦ u (ι n k)))
      (part n))
    (hv : ∀ n, EqOn vGrad
      (fun _ ↦ pairToEuclidean (FiniteElement.PlanarTriangle.p1Grad (tri n) fun k ↦ v (ι n k)))
      (part n)) :
    ∫ x in Ω, σ x * ⟪uGrad x, vGrad x⟫_ℝ =
      ∑ n, ((FiniteElement.PlanarTriangle.p1Grad (tri n) fun k ↦ u (ι n k)).1 *
              (FiniteElement.PlanarTriangle.p1Grad (tri n) fun k ↦ v (ι n k)).1 +
            (FiniteElement.PlanarTriangle.p1Grad (tri n) fun k ↦ u (ι n k)).2 *
              (FiniteElement.PlanarTriangle.p1Grad (tri n) fun k ↦ v (ι n k)).2) *
        ∫ x in part n, σ x := by
  rw [integral_piecewise_grad_mul_eq_sum hpart hσ hu hv]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [inner_pairToEuclidean]

/-- A family `sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))` is a measurable subpartition
of `part` if for every `n`, the (possibly empty) pieces `sub n j` are measurable, pairwise
disjoint, and cover `part n`. -/
def IsMeasurableSubpartition {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ n j, MeasurableSet (sub n j)) ∧
    (∀ n, Pairwise (fun j₁ j₂ ↦ Disjoint (sub n j₁) (sub n j₂))) ∧
    ∀ n, (⋃ j, sub n j) = part n
lemma isMeasurableSubpartition_def {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))) :
    IsMeasurableSubpartition part sub = ((∀ n j, MeasurableSet (sub n j)) ∧
      (∀ n, Pairwise (fun j₁ j₂ ↦ Disjoint (sub n j₁) (sub n j₂))) ∧
      ∀ n, (⋃ j, sub n j) = part n) := rfl
@[simp, grind =]
lemma isMeasurableSubpartition_iff {d N T : ℕ} {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))} :
    IsMeasurableSubpartition part sub ↔ (∀ n j, MeasurableSet (sub n j)) ∧
      (∀ n, Pairwise (fun j₁ j₂ ↦ Disjoint (sub n j₁) (sub n j₂))) ∧
      ∀ n, (⋃ j, sub n j) = part n := Iff.rfl
/-- Every subpartition piece `sub n j` is contained in `part n`. -/
lemma IsMeasurableSubpartition.subset {d N T : ℕ} {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))}
    (hsub : IsMeasurableSubpartition part sub) (n : Fin N) (j : Fin T) : sub n j ⊆ part n :=
  (hsub.2.2 n).symm ▸ Set.subset_iUnion (sub n) j

/-- Volume-fraction matrix `f_{nj} = |Ω_{nj}| / |Ω_n|` induced by `sub` over `part`. -/
noncomputable def volumeFractionMat {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun n j ↦ volume.real (sub n j) / volume.real (part n)
lemma volumeFractionMat_def {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))) :
    volumeFractionMat part sub =
      Matrix.of fun n j ↦ volume.real (sub n j) / volume.real (part n) := rfl
@[simp, grind =]
lemma volumeFractionMat_apply {d N T : ℕ} (part : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))) (n : Fin N) (j : Fin T) :
    volumeFractionMat part sub n j = volume.real (sub n j) / volume.real (part n) := rfl

/-- The volume-fraction matrix `volumeFractionMat part sub` induced by any measurable partition
`part` and measurable subpartition `sub` belongs to `fracSet N T`. -/
theorem volumeFraction_mem_fracSet {d N T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (hsub : IsMeasurableSubpartition part sub) :
    volumeFractionMat part sub ∈ fracSet N T := by
  refine ⟨fun n j ↦ div_nonneg measureReal_nonneg measureReal_nonneg, fun n ↦ ?_⟩
  have hfin : ∀ j, volume (sub n j) ≠ ⊤ := fun j ↦
    (measure_mono (hsub.subset n j)).trans_lt (volume_part_lt_top hpart n) |>.ne
  have hsum_vol : volume.real (part n) = ∑ j, volume.real (sub n j) := by
    rw [← hsub.2.2 n, measureReal_iUnion_fintype (hsub.2.1 n) (hsub.1 n) hfin]
  simp only [volumeFractionMat_apply, ← Finset.sum_div, ← hsum_vol]
  exact div_self (volume_real_part_pos hpart n).ne'

/-- When `σ` equals `ε j` on each single-tissue subpiece `sub n j`, its integral over `part n`
equals `∑ j, ε j * volume.real (sub n j)`. -/
theorem integral_subpartition_eq_sum {d N T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (hsub : IsMeasurableSubpartition part sub)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ε : Fin T → ℝ} {n : Fin N}
    (hσ : ∀ j, EqOn σ (fun _ ↦ ε j) (sub n j)) :
    ∫ x in part n, σ x = ∑ j, ε j * volume.real (sub n j) := by
  have hint : ∀ j, IntegrableOn σ (sub n j) := by
    intro j
    have hfin : volume (sub n j) ≠ ⊤ :=
      ((measure_mono (hsub.subset n j)).trans_lt (volume_part_lt_top hpart n)).ne
    exact (integrableOn_const hfin).congr_fun (fun x hx ↦ (hσ j hx).symm) (hsub.1 n j)
  rw [← hsub.2.2 n, integral_iUnion_fintype (hsub.1 n) (hsub.2.1 n) hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_congr_fun (hsub.1 n j) (hσ j), setIntegral_const, smul_eq_mul, mul_comm]

/-- Subpartition volume-fraction averaging identity: when `σ` equals `ε j` on each `sub n j`,
`∫ x in part n, σ x` equals `volume.real (part n) * ∑ j, ε j * (|sub n j| / |part n|)`. -/
theorem integral_subpartition_eq_volume_mul_fraction {d N T : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (hsub : IsMeasurableSubpartition part sub)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ε : Fin T → ℝ} {n : Fin N}
    (hσ : ∀ j, EqOn σ (fun _ ↦ ε j) (sub n j)) :
    ∫ x in part n, σ x =
      volume.real (part n) * ∑ j, ε j * (volume.real (sub n j) / volume.real (part n)) := by
  rw [integral_subpartition_eq_sum hpart hsub hσ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos : volume.real (part n) ≠ 0 := (volume_real_part_pos hpart n).ne'
  rw [mul_left_comm, mul_div_cancel₀ _ hpos]

/-- Identification of the subpartition integral with `volume.real (part n)` times the discrete
fraction-model entry `(volumeFractionMat part sub *ᵥ ε) n`. -/
theorem integral_subpartition_eq_volume_mul_mulVec {d N T : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {sub : Fin N → Fin T → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (hsub : IsMeasurableSubpartition part sub)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ε : Fin T → ℝ} {n : Fin N}
    (hσ : ∀ j, EqOn σ (fun _ ↦ ε j) (sub n j)) :
    ∫ x in part n, σ x = volume.real (part n) * (volumeFractionMat part sub *ᵥ ε) n := by
  rw [integral_subpartition_eq_volume_mul_fraction hpart hsub hσ]
  congr 1
  simp only [Matrix.mulVec, dotProduct, volumeFractionMat_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end RemarkOneAverages

/-! ### 5. Section 5.2 Spectral Matrices and Concrete 2D Half-Disk Witness -/

section ConcreteExamples

/-- Tissue conductivity spectra matrix `E ∈ ℝ^{3 × 2}` for the `Overlap` simulation dataset
(saline, carrot, cucumber at frequencies `ω₁ = 5 kHz` and `ω₂ = 50 kHz`). -/
def overlapSpectraMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0.13, 0.13], ![0.043, 0.150], ![0.066, 0.181]]
lemma overlapSpectraMatrix_def :
    overlapSpectraMatrix = Matrix.of ![![0.13, 0.13], ![0.043, 0.150], ![0.066, 0.181]] := rfl
/-- All entries of `overlapSpectraMatrix` are strictly positive. -/
theorem overlapSpectraMatrix_pos (j : Fin 3) (i : Fin 2) : 0 < overlapSpectraMatrix j i := by
  fin_cases j <;> fin_cases i <;> norm_num [overlapSpectraMatrix_def]

/-- Reference frequency `ω₀ = 1 kHz` tissue conductivity spectrum `ε⁰ ∈ ℝ³` for `Overlap`. -/
def overlapRefSpectrum : Fin 3 → ℝ := ![0.13, 0.034, 0.048]
lemma overlapRefSpectrum_def : overlapRefSpectrum = ![0.13, 0.034, 0.048] := rfl
/-- All entries of `overlapRefSpectrum` are strictly positive. -/
theorem overlapRefSpectrum_pos (j : Fin 3) : 0 < overlapRefSpectrum j := by
  fin_cases j <;> norm_num [overlapRefSpectrum_def]

/-- Tissue conductivity spectra matrix `E ∈ ℝ^{4 × 2}` for the `No-Overlap` simulation dataset
(saline, carrot, cucumber, potato at frequencies `ω₁ = 100 kHz` and `ω₂ = 1000 kHz`). -/
def noOverlapSpectraMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0.13, 0.13], ![0.175, 0.310], ![0.250, 0.405], ![0.130, 0.230]]
lemma noOverlapSpectraMatrix_def :
    noOverlapSpectraMatrix =
      Matrix.of ![![0.13, 0.13], ![0.175, 0.310], ![0.250, 0.405], ![0.130, 0.230]] := rfl
/-- All entries of `noOverlapSpectraMatrix` are strictly positive. -/
theorem noOverlapSpectraMatrix_pos (j : Fin 4) (i : Fin 2) :
    0 < noOverlapSpectraMatrix j i := by
  fin_cases j <;> fin_cases i <;> norm_num [noOverlapSpectraMatrix_def]

/-- Reference frequency `ω₀ = 1 kHz` tissue conductivity spectrum `ε⁰ ∈ ℝ⁴` for `No-Overlap`. -/
def noOverlapRefSpectrum : Fin 4 → ℝ := ![0.13, 0.100, 0.023, 0.008]
lemma noOverlapRefSpectrum_def : noOverlapRefSpectrum = ![0.13, 0.100, 0.023, 0.008] := rfl
/-- All entries of `noOverlapRefSpectrum` are strictly positive. -/
theorem noOverlapRefSpectrum_pos (j : Fin 4) : 0 < noOverlapRefSpectrum j := by
  fin_cases j <;> norm_num [noOverlapRefSpectrum_def]

/-- Open unit disk `B(0, 1)` in `EuclideanSpace ℝ (Fin 2)` modeling a circular tank domain. -/
noncomputable def unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
lemma unitDisk2D_def : unitDisk2D = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Partition of `unitDisk2D` into `N = 2` half-disks (`x₀ ≤ 0` and `0 < x₀`). -/
noncomputable def halfDiskPart : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x ∈ unitDisk2D | x 0 ≤ 0}
  | 1 => {x ∈ unitDisk2D | 0 < x 0}
lemma halfDiskPart_zero : halfDiskPart 0 = {x ∈ unitDisk2D | x 0 ≤ 0} := rfl
lemma halfDiskPart_one : halfDiskPart 1 = {x ∈ unitDisk2D | 0 < x 0} := rfl

/-- Concrete `T = 3` tissue subpartition on each of the two half-disks in `halfDiskPart`,
splitting vertically along `x₁ ≤ -1/4`, `-1/4 < x₁ ≤ 1/4`, and `1/4 < x₁`. -/
noncomputable def halfDiskSubpart (n : Fin 2) : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x ∈ halfDiskPart n | x 1 ≤ -(1 / 4 : ℝ)}
  | 1 => {x ∈ halfDiskPart n | -(1 / 4 : ℝ) < x 1 ∧ x 1 ≤ (1 / 4 : ℝ)}
  | 2 => {x ∈ halfDiskPart n | (1 / 4 : ℝ) < x 1}
lemma halfDiskSubpart_zero (n : Fin 2) :
    halfDiskSubpart n 0 = {x ∈ halfDiskPart n | x 1 ≤ -(1 / 4 : ℝ)} := rfl
lemma halfDiskSubpart_one (n : Fin 2) :
    halfDiskSubpart n 1 = {x ∈ halfDiskPart n | -(1 / 4 : ℝ) < x 1 ∧ x 1 ≤ (1 / 4 : ℝ)} := rfl
lemma halfDiskSubpart_two (n : Fin 2) :
    halfDiskSubpart n 2 = {x ∈ halfDiskPart n | (1 / 4 : ℝ) < x 1} := rfl

private lemma measurableSet_coord (i : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
private lemma norm_toLp_fin_two_le (a b R : ℝ) (hR : 0 ≤ R) (h : a ^ 2 + b ^ 2 ≤ R ^ 2) :
    ‖WithLp.toLp 2 ![a, b]‖ ≤ R := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 ≤ R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Fin.sum_univ_two, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]
private lemma ball_subset_unitDisk2D (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : r + ‖c‖ ≤ 1) : Metric.ball c r ⊆ unitDisk2D := by
  intro x hx; rw [unitDisk2D_def, Metric.mem_ball, dist_zero_right]
  have htri : ‖x‖ ≤ dist x c + ‖c‖ := by simpa [dist_zero_right] using dist_triangle x c 0
  linarith [Metric.mem_ball.mp hx]
private lemma coord_mem_of_ball {c x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : x ∈ Metric.ball c r) (i : Fin 2) : |x i - c i| < r := by
  have hdist : dist (x i) (c i) ≤ dist x c := PiLp.dist_apply_le x c i
  rw [Real.dist_eq] at hdist; exact hdist.trans_lt (Metric.mem_ball.mp hx)
private lemma volume_ball_fin_two_pos (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball c r) := by
  rw [EuclideanSpace.volume_ball_fin_two]
  exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne')
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
private noncomputable def subCenter : Fin 2 → Fin 3 → ℝ × ℝ
  | 0, 0 => (-(1 / 2), -(1 / 2)) | 0, 1 => (-(1 / 2), 0) | 0, 2 => (-(1 / 2), 1 / 2)
  | 1, 0 => (1 / 2, -(1 / 2))    | 1, 1 => (1 / 2, 0)    | 1, 2 => (1 / 2, 1 / 2)

private lemma volume_halfDiskSubpart_pos (n : Fin 2) (j : Fin 3) :
    0 < volume (halfDiskSubpart n j) := by
  let c := pairToEuclidean (subCenter n j)
  have hnorm : ‖c‖ ≤ 3 / 4 := by
    fin_cases n <;> fin_cases j <;>
      exact norm_toLp_fin_two_le _ _ _ (by norm_num) (by norm_num [subCenter])
  have hsub : Metric.ball c (1 / 8) ⊆ halfDiskSubpart n j := by
    intro x hx
    have hdisk : x ∈ unitDisk2D := ball_subset_unitDisk2D c (1 / 8) (by linarith) hx
    have h0 := abs_lt.mp (coord_mem_of_ball hx 0)
    have h1 := abs_lt.mp (coord_mem_of_ball hx 1)
    fin_cases n <;> fin_cases j <;>
      exact ⟨⟨hdisk, by dsimp [c, subCenter] at h0; linarith [h0.1, h0.2]⟩,
        by dsimp [c, subCenter] at h1; first | linarith [h1.1, h1.2] |
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
  exact (volume_ball_fin_two_pos c (by norm_num)).trans_le (measure_mono hsub)

/-- The two half-disks `halfDiskPart` form a valid `IsMeasurablePartition` of `unitDisk2D`. -/
theorem isMeasurablePartition_halfDiskPart : IsMeasurablePartition unitDisk2D halfDiskPart := by
  have hsub_disk : ∀ n : Fin 2, halfDiskPart n ⊆ unitDisk2D := fun n ↦ by
    fin_cases n <;> exact Set.sep_subset _ _
  refine ⟨?_, hsub_disk, ?_, ?_, ?_⟩
  · intro n; fin_cases n
    · exact measurableSet_ball.inter (measurableSet_le (measurableSet_coord 0) measurable_const)
    · exact measurableSet_ball.inter (measurableSet_lt measurable_const (measurableSet_coord 0))
  · intro m n hmn; fin_cases m <;> fin_cases n
    · exact (hmn rfl).elim
    · exact Set.disjoint_left.mpr fun x hx0 hx1 ↦ not_lt_of_ge hx0.2 hx1.2
    · exact Set.disjoint_left.mpr fun x hx1 hx0 ↦ not_lt_of_ge hx0.2 hx1.2
    · exact (hmn rfl).elim
  · ext x; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨n, hn⟩; exact hsub_disk n hn
    · intro hx; rcases le_or_gt (x 0) 0 with h0 | h0
      · exact ⟨0, hx, h0⟩
      · exact ⟨1, hx, h0⟩
  · intro n
    refine ⟨(volume_halfDiskSubpart_pos n 0).trans_le (measure_mono ?_), ?_⟩
    · fin_cases n <;> exact Set.sep_subset _ _
    · refine (measure_mono (hsub_disk n)).trans_lt ?_
      rw [unitDisk2D_def, EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

/-- The `T = 3` vertical slice family `halfDiskSubpart` is a valid `IsMeasurableSubpartition` of
`halfDiskPart`. -/
theorem isMeasurableSubpartition_halfDiskSubpart :
    IsMeasurableSubpartition halfDiskPart halfDiskSubpart := by
  refine ⟨?_, ?_, ?_⟩
  · intro n j
    have hpart_m : MeasurableSet (halfDiskPart n) :=
      isMeasurablePartition_halfDiskPart.measurableSet n
    fin_cases j
    · exact hpart_m.inter (measurableSet_le (measurableSet_coord 1) measurable_const)
    · exact hpart_m.inter ((measurableSet_lt measurable_const (measurableSet_coord 1)).inter
        (measurableSet_le (measurableSet_coord 1) measurable_const))
    · exact hpart_m.inter (measurableSet_lt measurable_const (measurableSet_coord 1))
  · intro n j₁ j₂ hj; fin_cases j₁ <;> fin_cases j₂ <;> first | exact (hj rfl).elim |
      (refine Set.disjoint_left.mpr fun x h₁ h₂ ↦ ?_;
       first | exact not_lt_of_ge h₁.2 h₂.2.1 | exact not_lt_of_ge h₂.2 h₁.2.1 |
         exact not_lt_of_ge h₁.2.2 h₂.2 | exact not_lt_of_ge h₂.2.2 h₁.2 |
         linarith [h₁.2, h₂.2])
  · intro n; ext x; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨j, hj⟩; fin_cases j <;> exact hj.1
    · intro hx; rcases le_or_gt (x 1) (-(1 / 4 : ℝ)) with h0 | h0
      · exact ⟨0, hx, h0⟩
      · rcases le_or_gt (x 1) (1 / 4 : ℝ) with h1 | h1
        · exact ⟨1, hx, h0, h1⟩
        · exact ⟨2, hx, h1⟩

/-- The concrete half-disk volume-fraction matrix lies in `fracSet 2 3`. -/
theorem volumeFractionMat_halfDisk_mem_fracSet :
    volumeFractionMat halfDiskPart halfDiskSubpart ∈ fracSet 2 3 :=
  volumeFraction_mem_fracSet isMeasurablePartition_halfDiskPart
    isMeasurableSubpartition_halfDiskSubpart

/-- Every subpiece of the concrete half-disk witness has strictly positive volume, so its
volume-fraction matrix lies in the relative interior `fracSetInterior 2 3`. -/
theorem volumeFractionMat_halfDisk_mem_fracSetInterior :
    volumeFractionMat halfDiskPart halfDiskSubpart ∈ fracSetInterior 2 3 := by
  refine ⟨fun n j ↦ ?_, volumeFractionMat_halfDisk_mem_fracSet.2⟩
  have hsub_fin : volume (halfDiskSubpart n j) ≠ ⊤ :=
    ((measure_mono (isMeasurableSubpartition_halfDiskSubpart.subset n j)).trans_lt
      (volume_part_lt_top isMeasurablePartition_halfDiskPart n)).ne
  have hsub_pos : 0 < volume.real (halfDiskSubpart n j) :=
    ENNReal.toReal_pos (volume_halfDiskSubpart_pos n j).ne' hsub_fin
  exact div_pos hsub_pos (volume_real_part_pos isMeasurablePartition_halfDiskPart n)

end ConcreteExamples

end Papers.arxiv_2507_16678

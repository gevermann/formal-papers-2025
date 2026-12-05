module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana G. F. Souza, Sueli I. R. Costa,
   "Achieving uniform side information gain with multilevel lattice codes over the ring of
   integers", arXiv:2501.14921 (v1), https://arxiv.org/abs/2501.14921. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.DensestLattice
public import PaperLib.Geometry.SpherePacking.LowDimOptimality
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Weight.Euclidean

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Preliminaries on Euclidean Lattices, Construction A, Construction $\pi_A$, and Index Coding

This module formalizes under standard Lean axioms the definitions and foundational properties
from Sections II, III, and IV.A of Juliana G. F. Souza and Sueli I. R. Costa, *"Achieving uniform
side information gain with multilevel lattice codes over the ring of integers"*
(`arXiv:2501.14921v1`):
1. **Euclidean lattices, quantization, Voronoi constellations, centre density, and kissing number**:
   closest-lattice-point quantization `IsClosestLatticePoint` and `closestPointQuantizer`, Voronoi
   regions (`Metric.voronoiCell`) and Voronoi constellations `voronoiConstellation` (with coset
   representatives `exists_mem_voronoiConstellation_mk_eq`), centre density `centerDensity`
   (delegated to `ZLattice.centerDensity`), and lattice kissing number `latticeKissingNumber`
   (connected to minimal shells and `EuclideanGeometry.contactDegree`).
2. **Linear codes over $\mathbb{Z}_q$, centered Euclidean norm, and Construction A**:
   integer-to-Euclidean embedding `intToEuclidean`, modulo-$q$ reduction `modReduction`, standard
   and centered inclusions `stdInclusion` and `centeredInclusion`, `codewordNorm` (linked to
   `TauCeti.euclideanWeight`), `codeMinDist`, and `constructionALattice` with its full-rank
   lattice structure, decomposition, covolume formula $q^n / |\mathcal{C}|$, and minimum distance
   formula $\min\{d_{\min}(\mathcal{C}), q\}$.
3. **Construction $\pi_A$ and Chinese Remainder Theorem reconstruction**:
   product modulus `prodMod`, CRT projection `crtProj` (linked to `ZMod.prodEquivPi`), combined
   code `crtCode`, Construction $\pi_A$ lattice `constructionPiALattice`, explicit Bézout-CRT
   reconstruction `crtReconstruct`, equivalences `crtRingEquiv` and `crtCodeEquiv`, and
   side-information subcodes `crtSubcode`, `crtSubcodeZero`, and `crtSubcodeLattice`
   ($\Lambda_{S^c}$).
4. **Index coding rates, gains, high-SNR error probability, and Natarajan scheme**:
   `messageRate`, `sideInfoRate`, `totalTransmissionRate`, `sqDistGainDB`, `sideInfoGain`,
   `overallSideInfoGain`, `HasUniformSideInfoGain`, `gaussianQ` (delegated to
   `ProbabilityTheory.gaussianQ`), `highSnrErrorProb`, `highSnrSER`, `natarajanSublattice`,
   `natarajanCommonSublattice`, and `natarajanEncode`.

## Main declarations
- Section II.A (lattices): `IsClosestLatticePoint`, `exists_isClosestLatticePoint`,
  `closestPointQuantizer`, `isClosestLatticePoint_closestPointQuantizer`, `voronoiConstellation`,
  `exists_mem_voronoiConstellation_mk_eq`, `centerDensity`, `centerDensity_smul`,
  `latticeKissingNumber`, `latticeKissingNumber_eq_contactDegree`.
- Section II.A (Construction A): `intToEuclidean`, `modReduction`, `stdInclusion`,
  `centeredInclusion`, `codewordNorm`, `codewordNorm_eq_sqrt_euclideanWeight`, `codeMinDist`,
  `constructionALattice`, `constructionALattice_eq_stdInclusion_add_smul`,
  `covolume_constructionALattice`, `minNorm_constructionALattice`.
- Section II.A & IV.A (Construction $\pi_A$): `prodMod`, `crtProj`, `crtProj_apply_eq_prodEquivPi`,
  `crtCode`, `constructionPiALattice`, `constructionPiALattice_eq_stdInclusion_add_smul`,
  `generatorMatrixCode`, `exists_generatorMatrixCode_of_finrank_eq`, `crtMultiplier`,
  `crtBezoutCoeff`, `crtReconstruct`, `crtProj_crtReconstruct`, `crtReconstruct_crtProj`,
  `crtRingEquiv`, `crtCodeEquiv`, `crtSubcode`, `crtSubcodeZero`, `crtSubcodeLattice`.
- Section III (index coding): `messageRate`, `sideInfoRate`, `totalTransmissionRate`,
  `sqDistGainDB`, `sideInfoGain`, `overallSideInfoGain`, `HasUniformSideInfoGain`,
  `gaussianQ`, `highSnrErrorProb`, `highSnrSER`, `natarajanSublattice`,
  `natarajanCommonSublattice`, `natarajanEncode`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2501.14921v1`), Sections II–IV.A.

## Source discrepancy notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_14921
open EuclideanGeometry Function MeasureTheory Metric Module Set Submodule
open scoped BigOperators Pointwise RealInnerProductSpace Topology

private theorem nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h; simp at h0⟩

/-! ### Section II.A: Euclidean lattices, quantization, Voronoi region, centre density, kissing -/
section LatticePreliminaries
/-- Closest-lattice-point quantization relation $x = Q_\Lambda(z)$ in $\Lambda$, defined via the
canonical `Metric.voronoiCell` set of
`PaperLib.Probability.StochasticGeometry.VoronoiTessellation`. -/
def IsClosestLatticePoint {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (z x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Λ ∧ z ∈ Metric.voronoiCell (Λ : Set (EuclideanSpace ℝ (Fin n))) x
/-- Definitional unfolding of `IsClosestLatticePoint`. -/
theorem isClosestLatticePoint_def {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (z x : EuclideanSpace ℝ (Fin n)) :
    IsClosestLatticePoint Λ z x =
      (x ∈ Λ ∧ z ∈ Metric.voronoiCell (Λ : Set (EuclideanSpace ℝ (Fin n))) x) := by rfl
/-- Equivalence characterization of `IsClosestLatticePoint`. -/
@[simp, grind =]
theorem isClosestLatticePoint_iff {n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {z x : EuclideanSpace ℝ (Fin n)} :
    IsClosestLatticePoint Λ z x ↔ x ∈ Λ ∧ ∀ y ∈ Λ, ‖z - x‖ ≤ ‖z - y‖ := by
  simp only [IsClosestLatticePoint, Metric.mem_voronoiCell_iff, SetLike.mem_coe, dist_eq_norm]
/-- Every lattice point $x \in \Lambda$ is a closest lattice point to itself. -/
theorem isClosestLatticePoint_self {n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Λ) : IsClosestLatticePoint Λ x x :=
  isClosestLatticePoint_iff.mpr ⟨hx, fun _ _ ↦ by simp [norm_nonneg]⟩
/-- Voronoi region $\mathcal{V}_\Lambda(0)$ characterization via `IsClosestLatticePoint` at $0$. -/
theorem mem_voronoiCell_iff_isClosestLatticePoint_zero {n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ Metric.voronoiCell (Λ : Set (EuclideanSpace ℝ (Fin n))) 0 ↔
      IsClosestLatticePoint Λ z 0 := by
  rw [Metric.mem_voronoiCell_iff, isClosestLatticePoint_iff]
  simp only [SetLike.mem_coe, dist_eq_norm, sub_zero, Λ.zero_mem, true_and]
/-- $x$ is closest to $z$ iff $x \in \Lambda$ and $z - x \in \mathcal{V}_\Lambda(0)$. -/
theorem isClosestLatticePoint_iff_sub_mem_voronoiCell {n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {z x : EuclideanSpace ℝ (Fin n)} :
    IsClosestLatticePoint Λ z x ↔
      x ∈ Λ ∧ z - x ∈ Metric.voronoiCell (Λ : Set (EuclideanSpace ℝ (Fin n))) 0 := by
  rw [isClosestLatticePoint_iff, Metric.mem_voronoiCell_iff]
  refine and_congr_right fun hxΛ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [dist_eq_norm, sub_sub] using h (x + y) (Λ.add_mem hxΛ hy)
  · simpa [dist_eq_norm, sub_sub_sub_cancel_right] using h (y - x) (Λ.sub_mem hy hxΛ)
/-- Every $z \in \mathbb{R}^n$ admits a closest point in a discrete subgroup $\Lambda$. -/
theorem exists_isClosestLatticePoint {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] (z : EuclideanSpace ℝ (Fin n)) :
    ∃ x, IsClosestLatticePoint Λ z x := by
  have hclosed : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin n))) :=
    @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ Λ.toAddSubgroup ‹DiscreteTopology Λ›
  have hcov := Metric.iUnion_voronoiCell_of_isClosed hclosed ⟨0, Λ.zero_mem⟩
  have hz : z ∈ ⋃ x ∈ (Λ : Set (EuclideanSpace ℝ (Fin n))),
      Metric.voronoiCell (Λ : Set (EuclideanSpace ℝ (Fin n))) x := by
    rw [hcov]; exact Set.mem_univ z
  obtain ⟨x, hxΛ, hzx⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨x, hxΛ, hzx⟩
/-- Closest-point lattice quantizer $Q_\Lambda(z)$ selecting a closest lattice point in $\Lambda$
(breaking ties via choice). -/
noncomputable def closestPointQuantizer {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (exists_isClosestLatticePoint Λ z).choose
/-- Definitional unfolding of `closestPointQuantizer`. -/
theorem closestPointQuantizer_def {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
    (z : EuclideanSpace ℝ (Fin n)) :
    closestPointQuantizer Λ z = (exists_isClosestLatticePoint Λ z).choose := by rfl
/-- `closestPointQuantizer Λ z` is a closest lattice point to $z$ in $\Lambda$. -/
theorem isClosestLatticePoint_closestPointQuantizer {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
    (z : EuclideanSpace ℝ (Fin n)) :
    IsClosestLatticePoint Λ z (closestPointQuantizer Λ z) :=
  (exists_isClosestLatticePoint Λ z).choose_spec
/-- Points quantized to $0$ by `closestPointQuantizer Λ` lie inside $\mathcal{V}_\Lambda(0)$. -/
theorem mem_voronoiCell_of_closestPointQuantizer_eq_zero {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
    {z : EuclideanSpace ℝ (Fin n)} (hz : closestPointQuantizer Λ z = 0) :
    z ∈ Metric.voronoiCell (Λ : Set (EuclideanSpace ℝ (Fin n))) 0 := by
  have h := (isClosestLatticePoint_iff_sub_mem_voronoiCell.mp
    (isClosestLatticePoint_closestPointQuantizer Λ z)).2
  rwa [hz, sub_zero] at h
/-- The Voronoi constellation $\Lambda \cap \mathcal{V}_{\Lambda'}$ of a lattice $\Lambda$. -/
def voronoiConstellation {n : ℕ} (Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (Λ : Set (EuclideanSpace ℝ (Fin n))) ∩
    Metric.voronoiCell (Λ' : Set (EuclideanSpace ℝ (Fin n))) 0
/-- Definitional unfolding of `voronoiConstellation`. -/
theorem voronoiConstellation_def {n : ℕ} (Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    voronoiConstellation Λ Λ' =
      (Λ : Set (EuclideanSpace ℝ (Fin n))) ∩
        Metric.voronoiCell (Λ' : Set (EuclideanSpace ℝ (Fin n))) 0 := by rfl
/-- Membership characterization for `voronoiConstellation`. -/
@[simp, grind =] theorem mem_voronoiConstellation_iff {n : ℕ}
    {Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ voronoiConstellation Λ Λ' ↔
      x ∈ Λ ∧ x ∈ Metric.voronoiCell (Λ' : Set (EuclideanSpace ℝ (Fin n))) 0 := Iff.rfl
/-- The origin $0$ belongs to every Voronoi constellation `voronoiConstellation Λ Λ'`. -/
theorem zero_mem_voronoiConstellation {n : ℕ} (Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ voronoiConstellation Λ Λ' :=
  ⟨Λ.zero_mem, Metric.self_mem_voronoiCell (Λ' : Set (EuclideanSpace ℝ (Fin n))) 0⟩
/-- Every Voronoi constellation is symmetric about the origin. -/
theorem neg_mem_voronoiConstellation {n : ℕ}
    {Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ voronoiConstellation Λ Λ') : -x ∈ voronoiConstellation Λ Λ' := by
  refine ⟨Λ.neg_mem hx.1, ?_⟩
  rw [Metric.mem_voronoiCell_iff]
  have hx' := Metric.mem_voronoiCell_iff.mp hx.2
  intro y hy
  have h := hx' (-y) (Λ'.neg_mem hy)
  simpa only [dist_eq_norm, sub_zero, norm_neg, show -x - y = -(x - -y) by abel] using h
/-- Every coset in $\Lambda / \Lambda'$ admits a representative in `voronoiConstellation Λ Λ'`. -/
theorem exists_mem_voronoiConstellation_mk_eq {n : ℕ}
    (Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ'] (hle : Λ' ≤ Λ)
    (q : Λ ⧸ Λ'.submoduleOf Λ) :
    ∃ r : Λ, r.1 ∈ voronoiConstellation Λ Λ' ∧ Submodule.Quotient.mk r = q := by
  refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) := closestPointQuantizer Λ' x.1
  have hy_closest : IsClosestLatticePoint Λ' x.1 y :=
    isClosestLatticePoint_closestPointQuantizer Λ' x.1
  have hy_mem : y ∈ Λ' := (isClosestLatticePoint_iff.mp hy_closest).1
  have hsub_vor : x.1 - y ∈ Metric.voronoiCell (Λ' : Set (EuclideanSpace ℝ (Fin n))) 0 :=
    (isClosestLatticePoint_iff_sub_mem_voronoiCell.mp hy_closest).2
  refine ⟨⟨x.1 - y, Λ.sub_mem x.2 (hle hy_mem)⟩, ⟨Λ.sub_mem x.2 (hle hy_mem), hsub_vor⟩, ?_⟩
  rw [Submodule.Quotient.eq]
  change (x.1 - y) - x.1 ∈ Λ'
  simpa using Λ'.neg_mem hy_mem
/-- Centre density $\delta(\Lambda) = (d_{\min}(\Lambda) / 2)^n / \mathrm{vol}(\Lambda)$,
delegated to `ZLattice.centerDensity`. -/
public abbrev centerDensity {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ZLattice.centerDensity Λ
/-- Definitional unfolding of `centerDensity`. -/
theorem centerDensity_def {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    centerDensity Λ = (ZLattice.minNorm Λ / 2) ^ n / ZLattice.covolume Λ :=
  ZLattice.centerDensity_def Λ
/-- The centre density $\delta(\Lambda)$ is always nonnegative. -/
theorem centerDensity_nonneg {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ centerDensity Λ :=
  ZLattice.centerDensity_nonneg Λ
/-- For $n > 0$ and discrete full-rank $\Lambda \le \mathbb{R}^n$, $\delta(\Lambda) > 0$. -/
theorem centerDensity_pos {n : ℕ} (hn : 0 < n) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : 0 < centerDensity Λ :=
  ZLattice.centerDensity_pos hn Λ
/-- The canonical sphere-packing density equals the centre density times the unit-ball volume. -/
theorem canonicalPackingDensity_eq_centerDensity_mul_volume_unitBall {n : ℕ} (hn : 0 < n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.canonicalPackingDensity Λ =
      centerDensity Λ * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ZLattice.canonicalPackingDensity_eq_centerDensity_mul hn Λ
/-- The centre density $\delta(\Lambda)$ is invariant under positive scalar dilation $c > 0$. -/
theorem centerDensity_smul {n : ℕ} (hn : 0 < n) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {c : ℝ} (hc : 0 < c) :
    centerDensity (c • Λ) = centerDensity Λ := by
  have : NeZero c := ⟨hc.ne'⟩
  exact (ZLattice.AreSimilar.of_smul hc Λ).centerDensity_eq hn
/-- The kissing number $K(\Lambda)$ of a lattice $\Lambda \le \mathbb{R}^n$. -/
noncomputable def latticeKissingNumber {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℕ :=
  Set.ncard {x : EuclideanSpace ℝ (Fin n) | x ∈ Λ ∧ x ≠ 0 ∧ ‖x‖ = ZLattice.minNorm Λ}
/-- Definitional unfolding of `latticeKissingNumber`. -/
theorem latticeKissingNumber_def {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    latticeKissingNumber Λ =
      Set.ncard {x : EuclideanSpace ℝ (Fin n) | x ∈ Λ ∧ x ≠ 0 ∧ ‖x‖ = ZLattice.minNorm Λ} := by rfl
/-- For $n > 0$, $K(\Lambda)$ equals `ZLattice.representationNumber Λ (minNorm Λ ^ 2)`. -/
theorem latticeKissingNumber_eq_representationNumber {n : ℕ} (hn : 0 < n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    latticeKissingNumber Λ = ZLattice.representationNumber Λ (ZLattice.minNorm Λ ^ 2) := by
  have := nontrivial_euclideanSpace_of_pos hn
  have hpos : 0 < ZLattice.minNorm Λ := ZLattice.minNorm_pos Λ
  rw [latticeKissingNumber_def, ZLattice.representationNumber_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq, ZLattice.mem_shell]
  refine ⟨fun ⟨hxΛ, _, hnorm⟩ ↦ ⟨hxΛ, by rw [hnorm]⟩, fun ⟨hxΛ, hsq⟩ ↦ ?_⟩
  have hnorm : ‖x‖ = ZLattice.minNorm Λ := by nlinarith [norm_nonneg x]
  refine ⟨hxΛ, ?_, hnorm⟩; rintro rfl; simp only [norm_zero] at hnorm; linarith
/-- For $n > 0$, $K(\Lambda)$ equals `contactDegree (minNorm Λ / 2) Λ 0`. -/
theorem latticeKissingNumber_eq_contactDegree {n : ℕ} (hn : 0 < n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    latticeKissingNumber Λ =
      contactDegree (ZLattice.minNorm Λ / 2) (Λ : Set (EuclideanSpace ℝ (Fin n))) 0 := by
  have := nontrivial_euclideanSpace_of_pos hn
  rw [latticeKissingNumber_eq_representationNumber hn Λ,
    ZLattice.contactDegree_minNorm_div_two_zero]
/-- For $n > 0$ and a discrete full-rank lattice $\Lambda \le \mathbb{R}^n$, $K(\Lambda) > 0$. -/
theorem latticeKissingNumber_pos {n : ℕ} (hn : 0 < n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    0 < latticeKissingNumber Λ := by
  have := nontrivial_euclideanSpace_of_pos hn
  rw [latticeKissingNumber_eq_representationNumber hn Λ]
  exact ZLattice.representationNumber_minNorm_sq_pos Λ

end LatticePreliminaries

/-! ### Section II.A: Linear codes over $\mathbb{Z}_q$, centered Euclidean norm, Construction A -/
section ConstructionA
/-- Canonical $\mathbb{Z}$-linear embedding of $\mathbb{Z}^n$ into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def intToEuclidean {n : ℕ} : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun i ↦ (z i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
/-- Coordinate evaluation of `intToEuclidean`. -/
@[simp, grind =] theorem intToEuclidean_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intToEuclidean z i = (z i : ℝ) := by rfl
/-- `intToEuclidean` is injective. -/
theorem intToEuclidean_injective {n : ℕ} : Function.Injective (intToEuclidean (n := n)) := by
  intro x y h; ext i; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
/-- `@[simp]` equality criterion for `intToEuclidean`. -/
@[simp] theorem intToEuclidean_eq_zero {n : ℕ} {z : Fin n → ℤ} : intToEuclidean z = 0 ↔ z = 0 :=
  ⟨fun h ↦ intToEuclidean_injective (by simpa using h), fun h ↦ by simp [h]⟩
/-- Squared Euclidean norm of `intToEuclidean z`: $\lVert z \rVert^2 = \sum_{i=1}^n z_i^2$. -/
theorem norm_intToEuclidean_sq {n : ℕ} (z : Fin n → ℤ) :
    ‖intToEuclidean z‖ ^ 2 = ∑ i : Fin n, (z i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
/-- Canonical standard integer lattice $\mathbb{Z}^n \le \mathbb{R}^n$, realized via
`Matrix.euclideanColLattice` on the identity matrix from
`PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski`. -/
public abbrev stdEuclideanLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (1 : Matrix (Fin n) (Fin n) ℝ).euclideanColLattice
/-- `stdEuclideanLattice n` equals `Submodule.span ℤ` of `EuclideanSpace.basisFun (Fin n) ℝ`. -/
theorem stdEuclideanLattice_eq_span_basisFun (n : ℕ) :
    stdEuclideanLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by
  rw [stdEuclideanLattice, Matrix.euclideanColLattice_def]
  congr 1; ext x; simp only [Set.mem_range]
  refine exists_congr fun j ↦ ?_
  have hj : WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℝ).col j) =
      EuclideanSpace.basisFun (Fin n) ℝ j := by
    ext i
    rw [EuclideanSpace.basisFun_apply]
    simp [Matrix.col_apply, Matrix.one_apply, eq_comm]
  rw [hj]
/-- `stdEuclideanLattice n` has discrete topology. -/
instance instDiscreteTopologyStdEuclideanLattice (n : ℕ) :
    DiscreteTopology (stdEuclideanLattice n) :=
  Matrix.discreteTopology_euclideanColLattice (B := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp)
/-- `stdEuclideanLattice n` is a full-rank $\mathbb{Z}$-lattice. -/
instance instIsZLatticeStdEuclideanLattice (n : ℕ) :
    IsZLattice ℝ (stdEuclideanLattice n) :=
  Matrix.isZLattice_euclideanColLattice (B := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp)
/-- The range of `intToEuclidean` is $\mathbb{Z}^n = \mathrm{stdEuclideanLattice}\ n$. -/
theorem range_intToEuclidean_eq_stdEuclideanLattice {n : ℕ} :
    LinearMap.range (intToEuclidean (n := n)) = stdEuclideanLattice n := by
  ext x; rw [LinearMap.mem_range, stdEuclideanLattice, Matrix.mem_euclideanColLattice_iff]
  refine exists_congr fun z ↦ ?_
  have hz : intToEuclidean z =
      WithLp.toLp 2 (Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) fun j ↦ (z j : ℝ)) := by
    ext i; simp [intToEuclidean_apply]
  rw [hz]
/-- The standard integer lattice $\mathbb{Z}^n \le \mathbb{R}^n$ is unimodular. -/
theorem isUnimodular_stdEuclideanLattice (n : ℕ) :
    ZLattice.IsUnimodular (stdEuclideanLattice n) := by
  rw [stdEuclideanLattice_eq_span_basisFun]
  exact ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)
/-- The standard integer lattice $\mathbb{Z}^n \le \mathbb{R}^n$ has covolume $1$. -/
theorem covolume_stdEuclideanLattice (n : ℕ) :
    ZLattice.covolume (stdEuclideanLattice n) = 1 :=
  (isUnimodular_stdEuclideanLattice n).covolume_eq_one
/-- For $n > 0$, the standard integer lattice $\mathbb{Z}^n$ has minimal norm $1$. -/
theorem minNorm_stdEuclideanLattice {n : ℕ} (hn : 0 < n) :
    ZLattice.minNorm (stdEuclideanLattice n) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; rw [stdEuclideanLattice_eq_span_basisFun]
  exact ZLattice.minNorm_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)
/-- Componentwise modulo-$q$ reduction $\rho : \mathbb{Z}^n \to \mathbb{Z}_q^n$. -/
def modReduction (q n : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod q) :=
  AddMonoidHom.compLeft (Int.castAddHom (ZMod q)) (Fin n)
/-- Coordinate evaluation of `modReduction`. -/
@[simp, grind =] theorem modReduction_apply (q n : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    modReduction q n z i = (z i : ZMod q) := by rfl
/-- Standard componentwise inclusion $\sigma : \mathbb{Z}_q^n \to \mathbb{Z}^n$ in $[0, q)$. -/
def stdInclusion {q n : ℕ} (c : Fin n → ZMod q) : Fin n → ℤ := fun i ↦ (c i).val
/-- Coordinate evaluation of `stdInclusion`. -/
@[simp, grind =] theorem stdInclusion_apply {q n : ℕ} (c : Fin n → ZMod q) (i : Fin n) :
    stdInclusion c i = (c i).val := by rfl
/-- `stdInclusion` maps $0$ to $0$. -/
@[simp]
theorem stdInclusion_zero {q n : ℕ} : stdInclusion (0 : Fin n → ZMod q) = 0 := by ext i; simp
/-- `modReduction q n` is a left inverse to `stdInclusion` for $q \ne 0$. -/
@[simp] theorem modReduction_stdInclusion {q n : ℕ} [NeZero q] (c : Fin n → ZMod q) :
    modReduction q n (stdInclusion c) = c := by ext i; simp
/-- Centered lift $\sigma_{\mathrm{min}} : \mathbb{Z}_q^n \to \mathbb{Z}^n$ in $(-q/2, q/2]$. -/
def centeredInclusion {q n : ℕ} (c : Fin n → ZMod q) : Fin n → ℤ := fun i ↦ (c i).valMinAbs
/-- Coordinate evaluation of `centeredInclusion`. -/
@[simp, grind =] theorem centeredInclusion_apply {q n : ℕ} (c : Fin n → ZMod q) (i : Fin n) :
    centeredInclusion c i = (c i).valMinAbs := by rfl
/-- `centeredInclusion` maps $0$ to $0$. -/
@[simp] theorem centeredInclusion_zero {q n : ℕ} : centeredInclusion (0 : Fin n → ZMod q) = 0 := by
  ext i; simp
/-- `centeredInclusion c = 0` if and only if `c = 0`. -/
@[simp] theorem centeredInclusion_eq_zero {q n : ℕ} {c : Fin n → ZMod q} :
    centeredInclusion c = 0 ↔ c = 0 := by simp [funext_iff]
/-- `modReduction q n` is a left inverse to `centeredInclusion`. -/
@[simp] theorem modReduction_centeredInclusion {q n : ℕ} (c : Fin n → ZMod q) :
    modReduction q n (centeredInclusion c) = c := by ext i; simp
/-- Among all integer lifts reducing to $c \pmod q$, `centeredInclusion c` has minimal norm. -/
theorem norm_intToEuclidean_centeredInclusion_le {q n : ℕ} {z : Fin n → ℤ} {c : Fin n → ZMod q}
    (hzc : modReduction q n z = c) :
    ‖intToEuclidean (centeredInclusion c)‖ ≤ ‖intToEuclidean z‖ := by
  subst hzc
  have hsq : ‖intToEuclidean (centeredInclusion (modReduction q n z))‖ ^ 2 ≤
      ‖intToEuclidean z‖ ^ 2 := by
    rw [norm_intToEuclidean_sq, norm_intToEuclidean_sq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnat : ((z i : ZMod q).valMinAbs).natAbs ≤ (z i).natAbs := by
      rcases eq_zero_or_neZero q with rfl | hq
      · exact le_rfl
      · exact ZMod.natAbs_min_of_le_div_two q (z i : ZMod q).valMinAbs (z i)
          (ZMod.coe_valMinAbs (z i : ZMod q)) (ZMod.natAbs_valMinAbs_le (z i : ZMod q))
    have hreal : (((z i : ZMod q).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((z i).natAbs : ℝ) := by
      exact_mod_cast hnat
    have hsq_int : ∀ a : ℤ, (a : ℝ) ^ 2 = (a.natAbs : ℝ) ^ 2 := fun a ↦ by
      rw [← sq_abs (a : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [centeredInclusion_apply, modReduction_apply, hsq_int, hsq_int (z i)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 2
  nlinarith [norm_nonneg (intToEuclidean (centeredInclusion (modReduction q n z))),
    norm_nonneg (intToEuclidean z)]
/-- The centered Euclidean norm of a codeword $c \in \mathbb{Z}_q^n$. -/
noncomputable def codewordNorm {q n : ℕ} (c : Fin n → ZMod q) : ℝ :=
  ‖intToEuclidean (centeredInclusion c)‖
/-- Definitional unfolding of `codewordNorm`. -/
theorem codewordNorm_def {q n : ℕ} (c : Fin n → ZMod q) :
    codewordNorm c = ‖intToEuclidean (centeredInclusion c)‖ := by rfl
/-- `codewordNorm 0 = 0`. -/
@[simp, grind =] theorem codewordNorm_zero {q n : ℕ} : codewordNorm (0 : Fin n → ZMod q) = 0 := by
  simp [codewordNorm_def]
/-- `codewordNorm c` is always nonnegative. -/
theorem codewordNorm_nonneg {q n : ℕ} (c : Fin n → ZMod q) : 0 ≤ codewordNorm c := norm_nonneg _
/-- `codewordNorm c` is strictly positive for every nonzero codeword $c \ne 0$. -/
theorem codewordNorm_pos_of_ne_zero {q n : ℕ} {c : Fin n → ZMod q} (hc : c ≠ 0) :
    0 < codewordNorm c := by
  rwa [codewordNorm_def, norm_pos_iff, Ne, intToEuclidean_eq_zero, centeredInclusion_eq_zero]
/-- Squared centered Euclidean norm of a codeword $c \in \mathbb{Z}_q^n$. -/
theorem codewordNorm_sq {q n : ℕ} (c : Fin n → ZMod q) :
    codewordNorm c ^ 2 = ∑ i : Fin n, ((c i).valMinAbs : ℝ) ^ 2 :=
  norm_intToEuclidean_sq (centeredInclusion c)
/-- Squared centered Euclidean norm equals the canonical `TauCeti.euclideanWeight`. -/
theorem codewordNorm_sq_eq_euclideanWeight {q n : ℕ} (c : Fin n → ZMod q) :
    codewordNorm c ^ 2 = (TauCeti.euclideanWeight c : ℝ) := by
  rw [codewordNorm_sq]
  have h : ((TauCeti.euclideanWeight c : ℤ) : ℝ) = ∑ i : Fin n, ((c i).valMinAbs : ℝ) ^ 2 := by
    rw [TauCeti.natCast_euclideanWeight]; push_cast; rfl
  simpa using h.symm
/-- `codewordNorm c` equals `Real.sqrt (TauCeti.euclideanWeight c : ℝ)`. -/
theorem codewordNorm_eq_sqrt_euclideanWeight {q n : ℕ} (c : Fin n → ZMod q) :
    codewordNorm c = Real.sqrt (TauCeti.euclideanWeight c : ℝ) := by
  rw [← Real.sqrt_sq (codewordNorm_nonneg c), codewordNorm_sq_eq_euclideanWeight]
/-- Minimum Euclidean distance $d_{\min}(\mathcal{C})$ of $\mathcal{C} \le \mathbb{Z}_q^n$. -/
noncomputable def codeMinDist {q n : ℕ} (C : Submodule (ZMod q) (Fin n → ZMod q)) : ℝ :=
  sInf (codewordNorm '' ((C : Set (Fin n → ZMod q)) \ {0}))
/-- Definitional unfolding of `codeMinDist`. -/
theorem codeMinDist_def {q n : ℕ} (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    codeMinDist C = sInf (codewordNorm '' ((C : Set (Fin n → ZMod q)) \ {0})) := by rfl
/-- On the trivial code $\bot$, `codeMinDist` vanishes. -/
@[simp, grind =]
theorem codeMinDist_bot {q n : ℕ} : codeMinDist (⊥ : Submodule (ZMod q) (Fin n → ZMod q)) = 0 := by
  have hempty : ((⊥ : Submodule (ZMod q) (Fin n → ZMod q)) : Set (Fin n → ZMod q)) \ {0} = ∅ := by
    ext x; simp
  rw [codeMinDist_def, hempty, Set.image_empty, Real.sInf_empty]
/-- `codeMinDist C` is always nonnegative. -/
theorem codeMinDist_nonneg {q n : ℕ} (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    0 ≤ codeMinDist C :=
  codeMinDist_def C ▸ Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact codewordNorm_nonneg c)
/-- Every nonzero codeword $c \in \mathcal{C}$ has Euclidean norm at least `codeMinDist C`. -/
theorem codeMinDist_le_codewordNorm {q n : ℕ} {C : Submodule (ZMod q) (Fin n → ZMod q)}
    {c : Fin n → ZMod q} (hc : c ∈ C) (hne : c ≠ 0) : codeMinDist C ≤ codewordNorm c :=
  codeMinDist_def C ▸
    csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact codewordNorm_nonneg w⟩ ⟨c, ⟨hc, hne⟩, rfl⟩
/-- Every nontrivial $\mathcal{C} \ne \bot$ ($q \ne 0$) attains `codeMinDist C` on $c \ne 0$. -/
theorem exists_mem_ne_zero_codewordNorm_eq_codeMinDist {q n : ℕ} [NeZero q]
    {C : Submodule (ZMod q) (Fin n → ZMod q)} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ codewordNorm c = codeMinDist C := by
  obtain ⟨c₀, hc₀C, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  let S : Set (Fin n → ZMod q) := (C : Set (Fin n → ZMod q)) \ {0}
  have hc₀S : c₀ ∈ S := ⟨hc₀C, hc₀0⟩
  obtain ⟨c, hcS, hcmin⟩ := S.exists_min_image codewordNorm (Set.toFinite S) ⟨c₀, hc₀S⟩
  refine ⟨c, hcS.1, hcS.2, le_antisymm ?_ (codeMinDist_le_codewordNorm hcS.1 hcS.2)⟩
  rw [codeMinDist_def]; refine le_csInf (Set.Nonempty.image codewordNorm ⟨c₀, hc₀S⟩) ?_
  rintro _ ⟨w, hwS, rfl⟩; exact hcmin w hwS
/-- For $q \ne 0$ and any nontrivial code $\mathcal{C} \ne \bot$, `codeMinDist C > 0`. -/
theorem codeMinDist_pos {q n : ℕ} [NeZero q]
    {C : Submodule (ZMod q) (Fin n → ZMod q)} (hC : C ≠ ⊥) : 0 < codeMinDist C := by
  obtain ⟨c, _, hc0, hnorm⟩ := exists_mem_ne_zero_codewordNorm_eq_codeMinDist hC
  exact hnorm ▸ codewordNorm_pos_of_ne_zero hc0
/-- Unscaled Euclidean Construction A lattice $\Lambda_A(\mathcal{C}) = \rho^{-1}(\mathcal{C})$. -/
noncomputable def constructionALattice {q n : ℕ} (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (C.toAddSubgroup.toIntSubmodule.comap
    ((Int.castAddHom (ZMod q)).toIntLinearMap.compLeft (Fin n))).map intToEuclidean
/-- Definitional unfolding of `constructionALattice`. -/
theorem constructionALattice_def {q n : ℕ} (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    constructionALattice C = (C.toAddSubgroup.toIntSubmodule.comap
        ((Int.castAddHom (ZMod q)).toIntLinearMap.compLeft (Fin n))).map intToEuclidean := by rfl
/-- Membership in `constructionALattice C` via integer lifts. -/
@[grind =] theorem mem_constructionALattice_iff {q n : ℕ}
    {C : Submodule (ZMod q) (Fin n → ZMod q)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constructionALattice C ↔
      ∃ z : Fin n → ℤ, (fun i ↦ (z i : ZMod q)) ∈ C ∧ intToEuclidean z = x := by
  rw [constructionALattice_def]; rfl
/-- `intToEuclidean z ∈ constructionALattice C` iff $(z \bmod q) \in \mathcal{C}$. -/
@[simp, grind =] theorem intToEuclidean_mem_constructionALattice_iff {q n : ℕ}
    {C : Submodule (ZMod q) (Fin n → ZMod q)} (z : Fin n → ℤ) :
    intToEuclidean z ∈ constructionALattice C ↔ (fun i ↦ (z i : ZMod q)) ∈ C := by
  rw [mem_constructionALattice_iff]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ intToEuclidean_injective hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
/-- Monotonicity of `constructionALattice` with respect to code inclusion. -/
theorem constructionALattice_mono {q n : ℕ}
    {C₁ C₂ : Submodule (ZMod q) (Fin n → ZMod q)} (h : C₁ ≤ C₂) :
    constructionALattice C₁ ≤ constructionALattice C₂ := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, h hz, rfl⟩
/-- Every Construction A lattice is contained in $\mathbb{Z}^n$. -/
theorem constructionALattice_le_stdEuclideanLattice {q n : ℕ}
    (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    constructionALattice C ≤ stdEuclideanLattice n := by
  rw [← range_intToEuclidean_eq_stdEuclideanLattice]; rintro _ ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
/-- Characterization of $q\mathbb{Z}^n$ as `intToEuclidean` of $q$-divisible integer vectors. -/
theorem mem_smul_stdEuclideanLattice_iff {q n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (q : ℝ) • stdEuclideanLattice n ↔
      ∃ z : Fin n → ℤ, x = intToEuclidean fun i ↦ (q : ℤ) * z i := by
  rw [Submodule.mem_smul_pointwise_iff_exists]; constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← range_intToEuclidean_eq_stdEuclideanLattice, LinearMap.mem_range] at hy
    obtain ⟨z, rfl⟩ := hy; exact ⟨z, by ext i; simp⟩
  · rintro ⟨z, rfl⟩
    refine ⟨intToEuclidean z, ?_, by ext i; simp⟩
    rw [← range_intToEuclidean_eq_stdEuclideanLattice]; exact ⟨z, rfl⟩
/-- $q\mathbb{Z}^n$ is contained in every Construction A lattice $\Lambda_A(\mathcal{C})$. -/
theorem smul_stdEuclideanLattice_le_constructionALattice {q n : ℕ}
    (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    (q : ℝ) • stdEuclideanLattice n ≤ constructionALattice C := by
  intro x hx; obtain ⟨z, rfl⟩ := mem_smul_stdEuclideanLattice_iff.mp hx
  rw [intToEuclidean_mem_constructionALattice_iff]; convert C.zero_mem with i; simp
/-- At the trivial code $\bot$, Construction A yields $q\mathbb{Z}^n$. -/
@[simp] theorem constructionALattice_bot {q n : ℕ} :
    constructionALattice (⊥ : Submodule (ZMod q) (Fin n → ZMod q)) =
      (q : ℝ) • stdEuclideanLattice n := by
  refine le_antisymm ?_ (smul_stdEuclideanLattice_le_constructionALattice ⊥)
  intro x hx; obtain ⟨z, hz, rfl⟩ := mem_constructionALattice_iff.mp hx; rw [mem_bot] at hz
  have hdvd : ∀ i : Fin n, (q : ℤ) ∣ z i := fun i ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) q).mp (congrFun hz i)
  choose w hw using hdvd; exact mem_smul_stdEuclideanLattice_iff.mpr ⟨w, by ext i; simp [hw i]⟩
/-- At the full code $\top = \mathbb{Z}_q^n$, Construction A yields $\mathbb{Z}^n$. -/
@[simp] theorem constructionALattice_top {q n : ℕ} :
    constructionALattice (⊤ : Submodule (ZMod q) (Fin n → ZMod q)) =
      stdEuclideanLattice n := by
  refine le_antisymm (constructionALattice_le_stdEuclideanLattice ⊤) ?_
  rw [← range_intToEuclidean_eq_stdEuclideanLattice]
  rintro _ ⟨z, rfl⟩; exact ⟨z, Submodule.mem_top, rfl⟩
/-- Decomposition $\Lambda_A(\mathcal{C}) = \sigma(\mathcal{C}) + q\mathbb{Z}^n$ . -/
theorem constructionALattice_eq_stdInclusion_add_smul {q n : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    (constructionALattice C : Set (EuclideanSpace ℝ (Fin n))) =
      (intToEuclidean ∘ stdInclusion) '' (C : Set (Fin n → ZMod q)) +
        ((q : ℝ) • stdEuclideanLattice n : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x; rw [Set.mem_add]; constructor
  · intro hx; obtain ⟨z, hzC, rfl⟩ := mem_constructionALattice_iff.mp hx
    let c : Fin n → ZMod q := fun i ↦ (z i : ZMod q); let w : Fin n → ℤ := fun i ↦ z i / (q : ℤ)
    refine ⟨intToEuclidean (stdInclusion c), ⟨c, hzC, rfl⟩, intToEuclidean (fun i ↦ (q : ℤ) * w i),
      mem_smul_stdEuclideanLattice_iff.mpr ⟨w, rfl⟩, ?_⟩
    rw [← map_add]; congr 1; ext i
    have hval : ((c i).val : ℤ) = z i % (q : ℤ) := ZMod.val_intCast (z i)
    dsimp [stdInclusion, w]; rw [hval]; exact Int.emod_add_mul_ediv (z i) (q : ℤ)
  · rintro ⟨_, ⟨c, hcC, rfl⟩, y, hy, rfl⟩; exact (constructionALattice C).add_mem
      ((intToEuclidean_mem_constructionALattice_iff (stdInclusion c)).mpr
        (by simpa [← modReduction_apply] using (modReduction_stdInclusion c).symm ▸ hcC))
      (smul_stdEuclideanLattice_le_constructionALattice C hy)
/-- Discrete topology on `constructionALattice C`, inherited from $\mathbb{Z}^n$. -/
instance instDiscreteTopologyConstructionALattice {q n : ℕ}
    (C : Submodule (ZMod q) (Fin n → ZMod q)) : DiscreteTopology (constructionALattice C) :=
  have hle := constructionALattice_le_stdEuclideanLattice C
  DiscreteTopology.of_continuous_injective
    (continuous_subtype_val.subtype_mk fun x ↦ hle x.2) (Submodule.inclusion_injective hle)
/-- For $q \ne 0$, `constructionALattice C` is a full-rank $\mathbb{Z}$-lattice. -/
instance instIsZLatticeConstructionALattice {q n : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (Fin n → ZMod q)) : IsZLattice ℝ (constructionALattice C) := by
  have : NeZero (q : ℝ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  exact ⟨eq_top_iff.mpr (IsZLattice.span_top (K := ℝ)
    (L := (q : ℝ) • stdEuclideanLattice n) ▸
      Submodule.span_mono (smul_stdEuclideanLattice_le_constructionALattice C))⟩
/-- Covolume of Construction A: $\mathrm{vol}(\Lambda_A(\mathcal{C})) = q^n / |\mathcal{C}|$. -/
theorem covolume_constructionALattice {q n : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    ZLattice.covolume (constructionALattice C) = (q : ℝ) ^ n / (Nat.card C : ℝ) := by
  have hqR : NeZero (q : ℝ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  let Λq := (q : ℝ) • stdEuclideanLattice n; let ΛC := constructionALattice C
  have hle : Λq ≤ ΛC := smul_stdEuclideanLattice_le_constructionALattice C
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex' Λq ΛC hle
  have hcov_q : ZLattice.covolume Λq = (q : ℝ) ^ n := by
    have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    simp [Λq, abs_of_pos hq_pos, covolume_stdEuclideanLattice]
  let L_C : AddSubgroup (Fin n → ℤ) := C.toAddSubgroup.comap (modReduction q n)
  let L_q : AddSubgroup (Fin n → ℤ) := (⊥ : AddSubgroup (Fin n → ZMod q)).comap (modReduction q n)
  have hmap_C : ΛC.toAddSubgroup = L_C.map intToEuclidean.toAddMonoidHom := by
    ext x; change x ∈ constructionALattice C ↔ ∃ z ∈ L_C, intToEuclidean z = x
    rw [mem_constructionALattice_iff]; rfl
  have hmap_q : Λq.toAddSubgroup = L_q.map intToEuclidean.toAddMonoidHom := by
    ext x; change x ∈ Λq ↔ ∃ z : Fin n → ℤ, modReduction q n z = 0 ∧ intToEuclidean z = x
    rw [mem_smul_stdEuclideanLattice_iff]; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fun i ↦ (q : ℤ) * w i, by ext i; simp, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hdvd : ∀ i : Fin n, (q : ℤ) ∣ z i := fun i ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) q).mp (congrFun hz i)
      choose w hw using hdvd; exact ⟨w, by ext i; simp [hw i]⟩
  have hidx_eq : Λq.toAddSubgroup.relIndex ΛC.toAddSubgroup = L_q.relIndex L_C := by
    rw [hmap_q, hmap_C, AddSubgroup.relIndex_map_map_of_injective L_q L_C intToEuclidean_injective]
  have hsurj : Function.Surjective (modReduction q n) :=
    fun c ↦ ⟨stdInclusion c, modReduction_stdInclusion c⟩
  have hcard_C : L_q.relIndex L_C = Nat.card C := by
    dsimp only [L_q, L_C]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hsurj,
      AddSubgroup.relIndex_bot_left]; rfl
  rw [hcov_q, hidx_eq, hcard_C] at hrel
  have hcard_pos : (0 : ℝ) < (Nat.card C : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hcov_pos : (0 : ℝ) < ZLattice.covolume ΛC := ZLattice.covolume_pos ΛC volume
  rw [div_eq_iff hcov_pos.ne'] at hrel; rw [eq_div_iff hcard_pos.ne', mul_comm, ← hrel]
/-- Minimum Euclidean norm of $\bot$: $d_{\min}(\Lambda_A(\bot)) = q$. -/
theorem minNorm_constructionALattice_bot {q n : ℕ} [NeZero q] (hn : 0 < n) : ZLattice.minNorm
      (constructionALattice (⊥ : Submodule (ZMod q) (Fin n → ZMod q))) = (q : ℝ) := by
  have := nontrivial_euclideanSpace_of_pos hn
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q); have : NeZero (q : ℝ) := ⟨hq.ne'⟩
  have hsim : (((q : ℝ) • stdEuclideanLattice n :
      Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      (q : ℝ) • ((LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) ''
        (stdEuclideanLattice n : Set (EuclideanSpace ℝ (Fin n)))) := by simp
  rw [constructionALattice_bot,
    ZLattice.minNorm_eq_mul_of_similarity (L₁ := (q : ℝ) • stdEuclideanLattice n)
      (L₂ := stdEuclideanLattice n) hq hsim, minNorm_stdEuclideanLattice hn, mul_one]
/-- Min norm of Construction A ($\mathcal{C} \ne \bot$): $\min\{d_{\min}(\mathcal{C}), q\}$. -/
theorem minNorm_constructionALattice {q n : ℕ} [NeZero q]
    {C : Submodule (ZMod q) (Fin n → ZMod q)} (hC : C ≠ ⊥) :
    ZLattice.minNorm (constructionALattice C) = min (codeMinDist C) (q : ℝ) := by
  have hn : 0 < n := by
    by_contra! hn0; have : n = 0 := Nat.le_zero.mp hn0; subst this; exact hC (Subsingleton.elim C ⊥)
  have := nontrivial_euclideanSpace_of_pos hn
  refine le_antisymm (le_min ?_ ?_) ((ZLattice.le_minNorm_iff (constructionALattice C)).mpr ?_)
  · obtain ⟨c, hcC, hc0, hnorm⟩ := exists_mem_ne_zero_codewordNorm_eq_codeMinDist hC
    have hmem : intToEuclidean (centeredInclusion c) ∈ constructionALattice C := by
      rw [intToEuclidean_mem_constructionALattice_iff]
      simpa [← modReduction_apply] using (modReduction_centeredInclusion c).symm ▸ hcC
    have hne : intToEuclidean (centeredInclusion c) ≠ 0 := by
      rwa [Ne, intToEuclidean_eq_zero, centeredInclusion_eq_zero]
    exact (ZLattice.minNorm_le_norm hmem hne).trans_eq hnorm
  · rw [← minNorm_constructionALattice_bot hn]
    obtain ⟨v, hvL, hv0, hnorm⟩ := ZLattice.exists_mem_ne_zero_norm_eq_minNorm
        (constructionALattice (⊥ : Submodule (ZMod q) (Fin n → ZMod q)))
    exact (ZLattice.minNorm_le_norm (constructionALattice_mono bot_le hvL) hv0).trans_eq hnorm
  · intro v hvL hv0; obtain ⟨z, hzC, rfl⟩ := mem_constructionALattice_iff.mp hvL
    let c : Fin n → ZMod q := modReduction q n z; by_cases hc0 : c = 0
    · have hmem_bot : intToEuclidean z ∈
          constructionALattice (⊥ : Submodule (ZMod q) (Fin n → ZMod q)) := by
        rw [intToEuclidean_mem_constructionALattice_iff, Submodule.mem_bot]; exact hc0
      exact (min_le_right _ _).trans
        (minNorm_constructionALattice_bot (q := q) hn ▸ ZLattice.minNorm_le_norm hmem_bot hv0)
    · exact (min_le_left _ _).trans
        ((codeMinDist_le_codewordNorm hzC hc0).trans (norm_intToEuclidean_centeredInclusion_le rfl))

end ConstructionA

/-! ### Section II.A & IV.A: Construction $\pi_A$, Bézout-CRT reconstruction $\Psi$, subcodes -/
section ConstructionPiA
/-- The product modulus $q = \prod_{j=1}^r p_j$. -/
def prodMod {r : ℕ} (p : Fin r → ℕ) : ℕ := ∏ j : Fin r, p j
/-- Definitional unfolding of `prodMod`. -/
theorem prodMod_def {r : ℕ} (p : Fin r → ℕ) : prodMod p = ∏ j : Fin r, p j := by rfl
/-- Each factor $p_j$ divides `prodMod p`. -/
theorem dvd_prodMod {r : ℕ} (p : Fin r → ℕ) (j : Fin r) : p j ∣ prodMod p :=
  Finset.dvd_prod_of_mem p (Finset.mem_univ j)
/-- If every factor $p_j$ is nonzero, `prodMod p` is nonzero. -/
instance instNeZeroProdMod {r : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)] :
    NeZero (prodMod p) := ⟨Finset.prod_ne_zero_iff.mpr fun j _ ↦ NeZero.ne (p j)⟩
/-- Componentwise CRT projection $\phi : \mathbb{Z}_q^n \to \prod_j \mathbb{Z}_{p_j}^n$. -/
def crtProj {r : ℕ} (p : Fin r → ℕ) (n : ℕ) :
    (Fin n → ZMod (prodMod p)) →+* (∀ j : Fin r, Fin n → ZMod (p j)) where
  toFun x j i := ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) (x i)
  map_one' := by ext j i; exact map_one (ZMod.castHom (dvd_prodMod p j) (ZMod (p j)))
  map_mul' x y := by
    ext j i; exact map_mul (ZMod.castHom (dvd_prodMod p j) (ZMod (p j))) (x i) (y i)
  map_zero' := by ext j i; exact map_zero (ZMod.castHom (dvd_prodMod p j) (ZMod (p j)))
  map_add' x y := by
    ext j i; exact map_add (ZMod.castHom (dvd_prodMod p j) (ZMod (p j))) (x i) (y i)
/-- Coordinate evaluation of `crtProj`. -/
@[simp, grind =] theorem crtProj_apply {r n : ℕ} (p : Fin r → ℕ) (x : Fin n → ZMod (prodMod p))
    (j : Fin r) (i : Fin n) :
    crtProj p n x j i = ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) (x i) := by rfl
/-- Evaluating `crtProj` on an integer cast vector reduces coordinates directly modulo $p_j$. -/
@[simp] theorem crtProj_intCast {r n : ℕ} (p : Fin r → ℕ) (z : Fin n → ℤ) (j : Fin r) :
    crtProj p n (fun i ↦ (z i : ZMod (prodMod p))) j = fun i ↦ (z i : ZMod (p j)) := by
  ext i; exact map_intCast (ZMod.castHom (dvd_prodMod p j) (ZMod (p j))) (z i)
/-- `crtProj` agrees coordinatewise with Mathlib's canonical `ZMod.prodEquivPi`. -/
theorem crtProj_apply_eq_prodEquivPi {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (x : Fin n → ZMod (prodMod p)) (j : Fin r) (i : Fin n) :
    crtProj p n x j i =
      ZMod.prodEquivPi p hp (cast (congrArg ZMod (prodMod_def p)) (x i)) j := by
  have hcast_int : ∀ {m k : ℕ} (h : m = k) (z : ℤ),
      cast (congrArg ZMod h) (z : ZMod m) = (z : ZMod k) := by
    rintro m _ rfl _; rfl
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (x i)
  rw [crtProj_apply, ← hz, ZMod.prodEquivPi_apply, hcast_int (prodMod_def p) z,
    map_intCast, map_intCast]
/-- CRT combined code $\mathcal{C} = \phi^{-1}(\prod_j \mathcal{C}_j) \le \mathbb{Z}_q^n$. -/
def crtCode {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Submodule (ZMod (prodMod p)) (Fin n → ZMod (prodMod p)) where
  carrier := {x | ∀ j : Fin r, crtProj p n x j ∈ C j}
  zero_mem' j := by
    change crtProj p n 0 j ∈ C j; rw [map_zero, Pi.zero_apply]; exact (C j).zero_mem
  add_mem' {x y} hx hy j := by
    change crtProj p n (x + y) j ∈ C j
    rw [map_add, Pi.add_apply]; exact (C j).add_mem (hx j) (hy j)
  smul_mem' a {x} hx j := by
    change crtProj p n (a • x) j ∈ C j
    have hsmul : crtProj p n (a • x) j =
        (ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) a) • crtProj p n x j := by
      ext i; exact map_mul (ZMod.castHom (dvd_prodMod p j) (ZMod (p j))) a (x i)
    rw [hsmul]; exact (C j).smul_mem _ (hx j)
/-- Membership characterization for `crtCode`. -/
@[simp, grind =] theorem mem_crtCode_iff {r n : ℕ} {p : Fin r → ℕ}
    {C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))} {x : Fin n → ZMod (prodMod p)} :
    x ∈ crtCode p C ↔ ∀ j : Fin r, crtProj p n x j ∈ C j := Iff.rfl
/-- Monotonicity of `crtCode` in each component code $\mathcal{C}_j$. -/
theorem crtCode_mono {r n : ℕ} {p : Fin r → ℕ}
    {C₁ C₂ : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))}
    (h : ∀ j : Fin r, C₁ j ≤ C₂ j) : crtCode p C₁ ≤ crtCode p C₂ := fun _ hx j ↦ h j (hx j)
/-- Construction $\pi_A$ lattice $\Lambda_{\pi_A}(\mathcal{C})$ from `crtCode p C`. -/
noncomputable def constructionPiALattice {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) := constructionALattice (crtCode p C)
/-- Definitional unfolding of `constructionPiALattice`. -/
theorem constructionPiALattice_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    constructionPiALattice p C = constructionALattice (crtCode p C) := by rfl
/-- Membership characterization for `constructionPiALattice`. -/
@[simp, grind =] theorem mem_constructionPiALattice_iff {r n : ℕ} {p : Fin r → ℕ}
    {C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constructionPiALattice p C ↔
      ∃ z : Fin n → ℤ, (∀ j : Fin r, (fun i ↦ (z i : ZMod (p j))) ∈ C j) ∧
        intToEuclidean z = x := by simp [constructionPiALattice_def, mem_constructionALattice_iff]
/-- Step 3 of Definition 1: tiling decomposition
$\Lambda_{\pi_A}(\mathcal{C}) = \sigma(\mathcal{C}) + q\mathbb{Z}^n$. -/
theorem constructionPiALattice_eq_stdInclusion_add_smul {r n : ℕ} (p : Fin r → ℕ)
    [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    (constructionPiALattice p C : Set (EuclideanSpace ℝ (Fin n))) =
      (intToEuclidean ∘ stdInclusion) '' (crtCode p C : Set (Fin n → ZMod (prodMod p))) +
        ((prodMod p : ℝ) • stdEuclideanLattice n : Set (EuclideanSpace ℝ (Fin n))) :=
  constructionALattice_eq_stdInclusion_add_smul (crtCode p C)
/-- Step 1 of Definition 1: discrete codebook $\mathcal{C} = \{G \cdot u : u \in \mathbb{Z}_q^l\}$
generated by a generator matrix $G \in M_{n \times l}(\mathbb{Z}_q)$. -/
def generatorMatrixCode {q n l : ℕ} (G : Matrix (Fin n) (Fin l) (ZMod q)) :
    Submodule (ZMod q) (Fin n → ZMod q) := LinearMap.range (Matrix.mulVecLin G)
/-- Definitional unfolding of `generatorMatrixCode`. -/
theorem generatorMatrixCode_def {q n l : ℕ} (G : Matrix (Fin n) (Fin l) (ZMod q)) :
    generatorMatrixCode G = LinearMap.range (Matrix.mulVecLin G) := by rfl
/-- Membership characterization: $c \in \mathcal{C}$ iff $c = G \cdot u$ for some $u$. -/
@[simp, grind =] theorem mem_generatorMatrixCode_iff {q n l : ℕ}
    {G : Matrix (Fin n) (Fin l) (ZMod q)} {c : Fin n → ZMod q} :
    c ∈ generatorMatrixCode G ↔ ∃ u : Fin l → ZMod q, G.mulVec u = c := Iff.rfl
/-- Every $(n, l)$-linear code $\mathcal{C} \le \mathbb{Z}_p^n$ over a prime field $\mathbb{Z}_p$
is realized as `generatorMatrixCode G` for a full-column-rank generator matrix $G$. -/
theorem exists_generatorMatrixCode_of_finrank_eq {p n l : ℕ} (hp : Nat.Prime p)
    (C : Submodule (ZMod p) (Fin n → ZMod p)) (hl : Module.finrank (ZMod p) C = l) :
    ∃ G : Matrix (Fin n) (Fin l) (ZMod p),
      Function.Injective (Matrix.mulVecLin G) ∧ generatorMatrixCode G = C := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let b : Module.Basis (Fin l) (ZMod p) C :=
    (Module.finBasis (ZMod p) C).reindex (finCongr hl)
  let G : Matrix (Fin n) (Fin l) (ZMod p) := Matrix.of fun i j ↦ (b j).1 i
  have hmul : ∀ u : Fin l → ZMod p, G.mulVec u = ∑ j : Fin l, u j • (b j).1 := fun u ↦ by
    ext i; simp [G, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨G, ?_, ?_⟩
  · intro u₁ u₂ h
    have hsum : ∑ j : Fin l, (u₁ j - u₂ j) • b j = 0 := by
      ext i
      have hi := congrFun h i
      simp only [Matrix.mulVecLin_apply, hmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp [Finset.sum_apply, sub_mul, Finset.sum_sub_distrib, hi]
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum
    ext j; exact sub_eq_zero.mp (h0 j)
  · ext c; rw [mem_generatorMatrixCode_iff]; constructor
    · rintro ⟨u, rfl⟩; rw [hmul]
      exact Submodule.sum_mem C fun j _ ↦ Submodule.smul_mem C (u j) (b j).2
    · intro hc; refine ⟨fun j ↦ b.repr ⟨c, hc⟩ j, ?_⟩; rw [hmul]
      have hrepr := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
      rwa [Submodule.coe_sum] at hrepr
/-- The $j$-th CRT cofactor $m_j = \prod_{k \ne j} p_k = q / p_j$. -/
def crtMultiplier {r : ℕ} (p : Fin r → ℕ) (j : Fin r) : ℕ := ∏ k ∈ Finset.univ.erase j, p k
/-- Definitional unfolding of `crtMultiplier`. -/
theorem crtMultiplier_def {r : ℕ} (p : Fin r → ℕ) (j : Fin r) :
    crtMultiplier p j = ∏ k ∈ Finset.univ.erase j, p k := by rfl
/-- Product identity $p_j \cdot m_j = q$. -/
theorem mul_crtMultiplier {r : ℕ} (p : Fin r → ℕ) (j : Fin r) :
    p j * crtMultiplier p j = prodMod p := Finset.mul_prod_erase Finset.univ p (Finset.mem_univ j)
/-- Exact quotient identity $m_j = q / p_j$ when $p_j \ne 0$. -/
theorem crtMultiplier_eq_div {r : ℕ} (p : Fin r → ℕ) (j : Fin r) [NeZero (p j)] :
    crtMultiplier p j = prodMod p / p j := by
  rw [← mul_crtMultiplier p j, Nat.mul_div_right _ (NeZero.pos (p j))]
/-- Every factor $p_k$ with $k \ne j$ divides the $j$-th CRT cofactor $m_j$. -/
theorem dvd_crtMultiplier_of_ne {r : ℕ} (p : Fin r → ℕ) {j k : Fin r} (hjk : k ≠ j) :
    p k ∣ crtMultiplier p j :=
  Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩)
/-- If $p_1, \dots, p_r$ are pairwise coprime, then $m_j$ is coprime to $p_j$. -/
theorem coprime_crtMultiplier {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (j : Fin r) : Nat.Coprime (crtMultiplier p j) (p j) :=
  Nat.Coprime.prod_left fun _ hk ↦ hp (Finset.mem_erase.mp hk).1
/-- The $j$-th Bézout coefficient $x_j = \mathrm{gcdA}(m_j, p_j) \in \mathbb{Z}$. -/
def crtBezoutCoeff {r : ℕ} (p : Fin r → ℕ) (j : Fin r) : ℤ :=
  Int.gcdA (crtMultiplier p j : ℤ) (p j : ℤ)
/-- Definitional unfolding of `crtBezoutCoeff`. -/
theorem crtBezoutCoeff_def {r : ℕ} (p : Fin r → ℕ) (j : Fin r) :
    crtBezoutCoeff p j = Int.gcdA (crtMultiplier p j : ℤ) (p j : ℤ) := by rfl
/-- Modulo $p_j$, the Bézout-CRT idempotent $x_j m_j$ equals $1$ for pairwise coprime $p_j$. -/
theorem crtBezoutCoeff_mul_crtMultiplier_self {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (j : Fin r) :
    (crtBezoutCoeff p j : ZMod (p j)) * (crtMultiplier p j : ZMod (p j)) = 1 := by
  have hgcd : Int.gcd (crtMultiplier p j : ℤ) (p j : ℤ) = 1 :=
    (coprime_crtMultiplier hp j).gcd_eq_one
  have hbez := Int.gcd_eq_gcd_ab (crtMultiplier p j : ℤ) (p j : ℤ); rw [hgcd, Nat.cast_one] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod (p j)) hbez; push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, add_zero, mul_comm] at hcast; exact hcast.symm
/-- Modulo $p_k$ ($k \ne j$), the Bézout-CRT idempotent $x_j m_j$ vanishes. -/
theorem crtBezoutCoeff_mul_crtMultiplier_of_ne {r : ℕ} (p : Fin r → ℕ) {j k : Fin r} (hjk : k ≠ j) :
    (crtBezoutCoeff p j : ZMod (p k)) * (crtMultiplier p j : ZMod (p k)) = 0 := by
  have h0 : (crtMultiplier p j : ZMod (p k)) = 0 :=
    (ZMod.natCast_eq_zero_iff (crtMultiplier p j) (p k)).mpr (dvd_crtMultiplier_of_ne p hjk)
  rw [h0, mul_zero]
/-- Explicit Bézout-CRT reconstruction map $\Psi(w) = \sum_{j=1}^r x_j m_j w_j \bmod q$. -/
def crtReconstruct {r n : ℕ} (p : Fin r → ℕ)
    (w : ∀ j : Fin r, Fin n → ZMod (p j)) : Fin n → ZMod (prodMod p) :=
  fun i ↦ ∑ j : Fin r,
    (crtBezoutCoeff p j : ZMod (prodMod p)) * (crtMultiplier p j : ZMod (prodMod p)) *
      ((w j i).val : ZMod (prodMod p))
/-- Coordinate evaluation of `crtReconstruct`. -/
@[simp, grind =] theorem crtReconstruct_apply {r n : ℕ} (p : Fin r → ℕ)
    (w : ∀ j : Fin r, Fin n → ZMod (p j)) (i : Fin n) : crtReconstruct p w i = ∑ j : Fin r,
      (crtBezoutCoeff p j : ZMod (prodMod p)) * (crtMultiplier p j : ZMod (prodMod p)) *
        ((w j i).val : ZMod (prodMod p)) := by rfl
/-- Projecting `crtReconstruct p w` modulo $p_k$ recovers $w_k$ for pairwise coprime $p_j$. -/
@[simp] theorem crtProj_crtReconstruct {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p)) (w : ∀ j : Fin r, Fin n → ZMod (p j)) :
    crtProj p n (crtReconstruct p w) = w := by
  ext k i
  simp only [crtProj_apply, crtReconstruct_apply, map_sum, map_mul, map_intCast, map_natCast]
  rw [Finset.sum_eq_single k]
  · rw [crtBezoutCoeff_mul_crtMultiplier_self hp k, one_mul, ZMod.natCast_zmod_val]
  · intro j _ hjk; rw [crtBezoutCoeff_mul_crtMultiplier_of_ne p hjk.symm, zero_mul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim
/-- For pairwise coprime nonzero $p_j$, `crtReconstruct p` is left inverse to `crtProj p n`. -/
@[simp] theorem crtReconstruct_crtProj {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p)) (x : Fin n → ZMod (prodMod p)) :
    crtReconstruct p (crtProj p n x) = x := by
  have hleft : Function.LeftInverse (crtProj p n) (crtReconstruct p) := crtProj_crtReconstruct hp
  have hcard : Fintype.card (Fin n → ZMod (prodMod p)) ≤
      Fintype.card (∀ j : Fin r, Fin n → ZMod (p j)) := by simp [prodMod_def, Finset.prod_pow]
  exact hleft.rightInverse_of_card_le hcard x
/-- CRT ring isomorphism $\phi : \mathbb{Z}_q^n \simeq_{+\ast} \prod_{j=1}^r \mathbb{Z}_{p_j}^n$. -/
def crtRingEquiv {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p)) :
    (Fin n → ZMod (prodMod p)) ≃+* (∀ j : Fin r, Fin n → ZMod (p j)) :=
  { crtProj p n with
    invFun := crtReconstruct p
    left_inv := crtReconstruct_crtProj hp, right_inv := crtProj_crtReconstruct hp }
/-- `crtReconstruct p` is an additive homomorphism for pairwise coprime nonzero $p_j$. -/
theorem crtReconstruct_add {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p)) (w₁ w₂ : ∀ j : Fin r, Fin n → ZMod (p j)) :
    crtReconstruct p (w₁ + w₂) = crtReconstruct p w₁ + crtReconstruct p w₂ :=
  map_add (crtRingEquiv hp).symm w₁ w₂
/-- `crtReconstruct p` maps $0$ to $0$. -/
@[simp] theorem crtReconstruct_zero {r n : ℕ} (p : Fin r → ℕ) :
    crtReconstruct p (0 : ∀ j : Fin r, Fin n → ZMod (p j)) = 0 := by ext i; simp
/-- $w$ reconstructs under $\Psi$ into `crtCode p C` iff $\forall j,\ w_j \in \mathcal{C}_j$. -/
theorem crtReconstruct_mem_crtCode_iff {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    {C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))}
    {w : ∀ j : Fin r, Fin n → ZMod (p j)} :
    crtReconstruct p w ∈ crtCode p C ↔ ∀ j : Fin r, w j ∈ C j := by
  rw [mem_crtCode_iff, crtProj_crtReconstruct hp]
/-- Bézout-CRT restriction isomorphism $\Psi : \prod_{j=1}^r \mathcal{C}_j \simeq_+ \mathcal{C}$. -/
def crtCodeEquiv {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    (∀ j : Fin r, C j) ≃+ crtCode p C where
  toFun w := ⟨crtReconstruct p (fun j ↦ (w j : Fin n → ZMod (p j))),
    (crtReconstruct_mem_crtCode_iff hp).mpr fun j ↦ (w j).2⟩
  invFun x j := ⟨crtProj p n x.1 j, x.2 j⟩
  left_inv w := by
    ext j i
    exact congrFun (congrFun (crtProj_crtReconstruct hp (fun j ↦ (w j : Fin n → ZMod (p j)))) j) i
  right_inv x := Subtype.ext (crtReconstruct_crtProj hp x.1)
  map_add' _ _ := Subtype.ext (crtReconstruct_add hp _ _)
/-- Cardinality of the CRT combined code: $|\mathcal{C}| = \prod_{j=1}^r |\mathcal{C}_j|$. -/
theorem card_crtCode {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Nat.card (crtCode p C) = ∏ j : Fin r, Nat.card (C j) := by
  rw [← Nat.card_congr (crtCodeEquiv hp C).toEquiv, Nat.card_pi]
/-- Covolume of Construction $\pi_A$: $q^n / \prod_{j=1}^r |\mathcal{C}_j|$. -/
theorem covolume_constructionPiALattice {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    ZLattice.covolume (constructionPiALattice p C) =
      (prodMod p : ℝ) ^ n / ∏ j : Fin r, (Nat.card (C j) : ℝ) := by
  rw [constructionPiALattice_def, covolume_constructionALattice, card_crtCode hp C, Nat.cast_prod]
/-- The linear subcode $\mathcal{C}_{S, 0} \le \mathcal{C}$. -/
def crtSubcodeZero {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    Submodule (ZMod (prodMod p)) (Fin n → ZMod (prodMod p)) :=
  crtCode p (fun j ↦ if j ∈ S then ⊥ else C j)
/-- Membership characterization for `crtSubcodeZero`. -/
@[simp, grind =] theorem mem_crtSubcodeZero_iff {r n : ℕ} {p : Fin r → ℕ}
    {C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))}
    {S : Finset (Fin r)} {x : Fin n → ZMod (prodMod p)} : x ∈ crtSubcodeZero p C S ↔
      (∀ j ∈ S, crtProj p n x j = 0) ∧ (∀ j ∉ S, crtProj p n x j ∈ C j) := by
  rw [crtSubcodeZero, mem_crtCode_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hS, hSc⟩ j ↦ ?_⟩
  · have hj' := h j; rwa [ite_eq_left hj, Submodule.mem_bot] at hj'
  · have hj' := h j; rwa [ite_eq_right hj] at hj'
  · split_ifs with hj
    · rw [Submodule.mem_bot]; exact hS j hj
    · exact hSc j hj
/-- `crtSubcodeZero p C S` is a subcode of `crtCode p C`. -/
theorem crtSubcodeZero_le_crtCode {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSubcodeZero p C S ≤ crtCode p C :=
  crtCode_mono fun _ ↦ by split_ifs <;> [exact bot_le; exact le_rfl]
/-- At $S = \emptyset$, `crtSubcodeZero p C ∅ = crtCode p C`. -/
@[simp] theorem crtSubcodeZero_empty {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtSubcodeZero p C ∅ = crtCode p C := by ext x; simp [crtSubcodeZero]
/-- Cardinality formula: $|\mathcal{C}_{S, 0}| = \prod_{j \in S^c} |\mathcal{C}_j|$. -/
theorem card_crtSubcodeZero {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    Nat.card (crtSubcodeZero p C S) = ∏ j ∈ Sᶜ, Nat.card (C j) := by
  rw [crtSubcodeZero, card_crtCode hp, ← Finset.prod_compl_mul_prod S]
  have hS : (∏ j ∈ S, Nat.card ↥(if j ∈ S then ⊥ else C j)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by rw [ite_eq_left hj]; exact Nat.card_unique
  have hSc : (∏ j ∈ Sᶜ, Nat.card ↥(if j ∈ S then ⊥ else C j)) = ∏ j ∈ Sᶜ, Nat.card (C j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_compl.mp hj)]
  rw [hS, hSc, mul_one]
/-- Receiver decoding subcode $\mathcal{C}_S \subseteq \mathcal{C}$ for $(S, v)$. -/
def crtSubcode {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (v : ∀ j : Fin r, Fin n → ZMod (p j)) :
    Set (Fin n → ZMod (prodMod p)) := {x ∈ crtCode p C | ∀ j ∈ S, crtProj p n x j = v j}
/-- Membership characterization for `crtSubcode`. -/
@[simp, grind =] theorem mem_crtSubcode_iff {r n : ℕ} {p : Fin r → ℕ}
    {C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))}
    {S : Finset (Fin r)} {v : ∀ j : Fin r, Fin n → ZMod (p j)} {x : Fin n → ZMod (prodMod p)} :
    x ∈ crtSubcode p C S v ↔
      (∀ j : Fin r, crtProj p n x j ∈ C j) ∧ (∀ j ∈ S, crtProj p n x j = v j) := Iff.rfl
/-- Translation decomposition of $\mathcal{C}_S$ as a coset of `crtSubcodeZero p C S`. -/
theorem crtSubcode_eq_vadd_crtSubcodeZero {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) {v : ∀ j : Fin r, Fin n → ZMod (p j)} (hv : ∀ j ∈ S, v j ∈ C j) :
    crtSubcode p C S v = crtReconstruct p (fun j ↦ if j ∈ S then v j else 0) +ᵥ
        (crtSubcodeZero p C S : Set (Fin n → ZMod (prodMod p))) := by
  set vS : ∀ j : Fin r, Fin n → ZMod (p j) := fun j ↦ if j ∈ S then v j else 0
  ext x; rw [Set.mem_vadd_set, mem_crtSubcode_iff]; constructor
  · rintro ⟨hxC, hxS⟩
    refine ⟨x - crtReconstruct p vS, ?_, add_sub_cancel (crtReconstruct p vS) x⟩
    rw [SetLike.mem_coe, mem_crtSubcodeZero_iff]; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [map_sub, Pi.sub_apply, crtProj_crtReconstruct hp, hxS j hj]
      dsimp only [vS]; rw [ite_eq_left hj, sub_self]
    · rw [map_sub, Pi.sub_apply, crtProj_crtReconstruct hp]
      dsimp only [vS]; rw [ite_eq_right hj, sub_zero]; exact hxC j
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_crtSubcodeZero_iff] at hy; refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · rw [vadd_eq_add, map_add, Pi.add_apply, crtProj_crtReconstruct hp]; dsimp only [vS]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, hy.1 j hj, add_zero]; exact hv j hj
      · rw [ite_eq_right hj, zero_add]; exact hy.2 j hj
    · rw [vadd_eq_add, map_add, Pi.add_apply, crtProj_crtReconstruct hp]
      dsimp only [vS]; rw [ite_eq_left hj, hy.1 j hj, add_zero]
/-- Complement-sum subcode lattice $\Lambda_{S^c} = \Lambda_A(\mathrm{crtSubcodeZero}\ p\ C\ S)$. -/
noncomputable def crtSubcodeLattice {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) := constructionALattice (crtSubcodeZero p C S)
/-- Definitional unfolding of `crtSubcodeLattice`. -/
theorem crtSubcodeLattice_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSubcodeLattice p C S = constructionALattice (crtSubcodeZero p C S) := by rfl
/-- `crtSubcodeLattice p C S` is a sublattice of `constructionPiALattice p C`. -/
theorem crtSubcodeLattice_le_constructionPiALattice {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSubcodeLattice p C S ≤ constructionPiALattice p C :=
  constructionALattice_mono (crtSubcodeZero_le_crtCode p C S)

end ConstructionPiA

/-! ### Section III: Index coding rates, gains, high-SNR error probability, Natarajan scheme -/
section IndexCoding
/-- The message transmission rate $R_j = \frac{1}{n} \log_2 |W_j|$ (in bits per dimension). -/
noncomputable def messageRate (n : ℕ) (cardW : ℕ) : ℝ := (1 / (n : ℝ)) * Real.logb 2 (cardW : ℝ)
/-- Definitional unfolding of `messageRate`. -/
theorem messageRate_def (n : ℕ) (cardW : ℕ) :
    messageRate n cardW = (1 / (n : ℝ)) * Real.logb 2 (cardW : ℝ) := by rfl
/-- Prime-power message rate formula: $R_j = \frac{1}{n} \log_2(p^k) = \log_2(p^{k / n})$. -/
theorem messageRate_prime_pow {n p k : ℕ} (hn : 0 < n) :
    messageRate n (p ^ k) = Real.logb 2 ((p : ℝ) ^ ((k : ℝ) / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_ne k 0 with rfl | hk0; · simp [messageRate_def]
    · have hkn : (k : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hk0) hn0
      simp [messageRate_def, zero_pow hk0, Real.zero_rpow hkn]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    rw [messageRate_def, Nat.cast_pow, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hp_pos]
    ring
/-- The side-information rate $R_S = \sum_{j \in S} R_j$ (in bits per dimension). -/
noncomputable def sideInfoRate {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) (S : Finset (Fin r)) : ℝ :=
  ∑ j ∈ S, messageRate n (cardW j)
/-- Definitional unfolding of `sideInfoRate`. -/
theorem sideInfoRate_def {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) (S : Finset (Fin r)) :
    sideInfoRate n cardW S = ∑ j ∈ S, messageRate n (cardW j) := by rfl
/-- The total transmission rate $R = \sum_{j=1}^r R_j$ (in bits per dimension). -/
noncomputable def totalTransmissionRate {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) : ℝ :=
  ∑ j : Fin r, messageRate n (cardW j)
/-- Definitional unfolding of `totalTransmissionRate`. -/
theorem totalTransmissionRate_def {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) :
    totalTransmissionRate n cardW = ∑ j : Fin r, messageRate n (cardW j) := by rfl
/-- At $S = \emptyset$, the side-information rate vanishes. -/
@[simp] theorem sideInfoRate_empty {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) :
    sideInfoRate n cardW ∅ = 0 := by simp [sideInfoRate_def]
/-- At $S = \mathrm{univ}$, the side-information rate equals the total transmission rate. -/
@[simp] theorem sideInfoRate_univ {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) :
    sideInfoRate n cardW Finset.univ = totalTransmissionRate n cardW := by rfl
/-- Complement decomposition of the total transmission rate: $R_S + R_{S^c} = R$. -/
theorem sideInfoRate_add_compl {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) (S : Finset (Fin r)) :
    sideInfoRate n cardW S + sideInfoRate n cardW Sᶜ = totalTransmissionRate n cardW := by
  rw [sideInfoRate_def, sideInfoRate_def, totalTransmissionRate_def, add_comm,
    Finset.sum_compl_add_sum]
/-- Complement subtraction formula: $R_S = R - \sum_{j \in S^c} R_j$. -/
theorem sideInfoRate_eq_sub_compl {r : ℕ} (n : ℕ) (cardW : Fin r → ℕ) (S : Finset (Fin r)) :
    sideInfoRate n cardW S = totalTransmissionRate n cardW - sideInfoRate n cardW Sᶜ :=
  eq_sub_of_add_eq (sideInfoRate_add_compl n cardW S)
/-- The squared minimum distance gain $10 \log_{10}(d_S^2 / d_0^2)$ (in dB). -/
noncomputable def sqDistGainDB (d0 dS : ℝ) : ℝ := 10 * Real.logb 10 (dS ^ 2 / d0 ^ 2)
/-- Definitional unfolding of `sqDistGainDB`. -/
theorem sqDistGainDB_def (d0 dS : ℝ) :
    sqDistGainDB d0 dS = 10 * Real.logb 10 (dS ^ 2 / d0 ^ 2) := by rfl
/-- Algebraic identity $10 \log_{10}(d_S^2 / d_0^2) = 20 \log_{10}(d_S / d_0)$. -/
theorem sqDistGainDB_eq_twenty_mul_logb (d0 dS : ℝ) :
    sqDistGainDB d0 dS = 20 * Real.logb 10 (dS / d0) := by
  rw [sqDistGainDB_def, ← div_pow, Real.logb_pow]; ring
/-- The side-information gain $\Gamma(\mathcal{C}, S) = 10 \log_{10}(d_S^2 / d_0^2) / R_S$. -/
noncomputable def sideInfoGain (d0 dS RS : ℝ) : ℝ := sqDistGainDB d0 dS / RS
/-- Definitional unfolding of `sideInfoGain`. -/
theorem sideInfoGain_def (d0 dS RS : ℝ) : sideInfoGain d0 dS RS = sqDistGainDB d0 dS / RS := by rfl
/-- Algebraic identity $\Gamma(\mathcal{C}, S) = (20 \log_{10}(d_S / d_0)) / R_S$. -/
theorem sideInfoGain_eq (d0 dS RS : ℝ) :
    sideInfoGain d0 dS RS = (20 * Real.logb 10 (dS / d0)) / RS := by
  rw [sideInfoGain_def, sqDistGainDB_eq_twenty_mul_logb]
/-- Overall side-information gain $\Gamma(\mathcal{C}) = \min_{S \in \mathcal{S}} \Gamma(S)$. -/
noncomputable def overallSideInfoGain {r : ℕ} (gain : Finset (Fin r) → ℝ)
    (receivers : Set (Finset (Fin r))) : ℝ := sInf (gain '' receivers)
/-- Definitional unfolding of `overallSideInfoGain`. -/
theorem overallSideInfoGain_def {r : ℕ} (gain : Finset (Fin r) → ℝ)
    (receivers : Set (Finset (Fin r))) :
    overallSideInfoGain gain receivers = sInf (gain '' receivers) := by rfl
/-- Uniform side-information gain: $\Gamma(S) = \gamma$ for all $S \in \mathcal{S}$. -/
def HasUniformSideInfoGain {r : ℕ} (gain : Finset (Fin r) → ℝ)
    (receivers : Set (Finset (Fin r))) (γ : ℝ) : Prop := ∀ S ∈ receivers, gain S = γ
/-- Definitional unfolding of `HasUniformSideInfoGain`. -/
theorem hasUniformSideInfoGain_def {r : ℕ} (gain : Finset (Fin r) → ℝ)
    (receivers : Set (Finset (Fin r))) (γ : ℝ) :
    HasUniformSideInfoGain gain receivers γ = (∀ S ∈ receivers, gain S = γ) := by rfl
/-- Equivalence characterization of `HasUniformSideInfoGain`. -/
@[simp, grind =] theorem hasUniformSideInfoGain_iff {r : ℕ} {gain : Finset (Fin r) → ℝ}
    {receivers : Set (Finset (Fin r))} {γ : ℝ} :
    HasUniformSideInfoGain gain receivers γ ↔ ∀ S ∈ receivers, gain S = γ := Iff.rfl
/-- Under uniform gain $\gamma$ on nonempty `receivers`, `overallSideInfoGain` is $\gamma$. -/
theorem overallSideInfoGain_eq_of_hasUniformSideInfoGain {r : ℕ} {gain : Finset (Fin r) → ℝ}
    {receivers : Set (Finset (Fin r))} {γ : ℝ} (hne : receivers.Nonempty)
    (hunif : HasUniformSideInfoGain gain receivers γ) : overallSideInfoGain gain receivers = γ := by
  have himg : gain '' receivers = {γ} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]; obtain ⟨S₀, hS₀⟩ := hne
    exact ⟨fun ⟨S, hS, hSy⟩ ↦ hSy ▸ hunif S hS, fun hy ↦ ⟨S₀, hS₀, hy ▸ hunif S₀ hS₀⟩⟩
  rw [overallSideInfoGain_def, himg, csInf_singleton]
/-- Gaussian tail $Q$-function $Q(x) = (2\pi)^{-1/2} \int_x^\infty e^{-t^2 / 2}\,\mathrm{d}t$,
delegated to `ProbabilityTheory.gaussianQ`. -/
public abbrev gaussianQ (x : ℝ) : ℝ := ProbabilityTheory.gaussianQ x
/-- Definitional unfolding of `gaussianQ`. -/
theorem gaussianQ_def (x : ℝ) :
    gaussianQ x = (1 / Real.sqrt (2 * Real.pi)) * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2)) := by
  simpa [one_div, neg_div] using ProbabilityTheory.gaussianQ_def x
/-- `gaussianQ x` is nonnegative for every $x \in \mathbb{R}$. -/
theorem gaussianQ_nonneg (x : ℝ) : 0 ≤ gaussianQ x :=
  ProbabilityTheory.gaussianQ_nonneg x
/-- High-SNR error probability $P_e(\Lambda, \sigma^2) = K(\Lambda) Q(d_{\min} / (2\sigma))$. -/
noncomputable def highSnrErrorProb {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (sigmaSq : ℝ) : ℝ :=
  (latticeKissingNumber Λ : ℝ) * gaussianQ (Real.sqrt (ZLattice.minNorm Λ ^ 2 / (4 * sigmaSq)))
/-- Definitional unfolding of `highSnrErrorProb`. -/
theorem highSnrErrorProb_def {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (sigmaSq : ℝ) :
    highSnrErrorProb Λ sigmaSq = (latticeKissingNumber Λ : ℝ) *
        gaussianQ (Real.sqrt (ZLattice.minNorm Λ ^ 2 / (4 * sigmaSq))) := by rfl
/-- `highSnrErrorProb Λ sigmaSq` is nonnegative. -/
theorem highSnrErrorProb_nonneg {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (sigmaSq : ℝ) :
    0 ≤ highSnrErrorProb Λ sigmaSq := mul_nonneg (Nat.cast_nonneg _) (gaussianQ_nonneg _)
/-- High-SNR symbol error rate $\mathrm{SER}(\Lambda, \sigma^2) = P_e(\Lambda, \sigma^2) / n$. -/
noncomputable def highSnrSER {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (sigmaSq : ℝ) : ℝ :=
  (1 / (n : ℝ)) * highSnrErrorProb Λ sigmaSq
/-- Definitional unfolding of `highSnrSER`. -/
theorem highSnrSER_def {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (sigmaSq : ℝ) :
    highSnrSER Λ sigmaSq = (1 / (n : ℝ)) * highSnrErrorProb Λ sigmaSq := by rfl
/-- `highSnrSER Λ sigmaSq` is nonnegative. -/
theorem highSnrSER_nonneg {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (sigmaSq : ℝ) :
    0 ≤ highSnrSER Λ sigmaSq := mul_nonneg (by positivity) (highSnrErrorProb_nonneg Λ sigmaSq)
/-- Scaled sublattice $\Lambda_j = (q / p_j)\Lambda = m_j \Lambda$ in the Natarajan scheme. -/
noncomputable def natarajanSublattice {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) := (crtMultiplier p j : ℝ) • Λ
/-- Definitional unfolding of `natarajanSublattice`. -/
theorem natarajanSublattice_def {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) :
    natarajanSublattice p Λ j = (crtMultiplier p j : ℝ) • Λ := by rfl
/-- The common sublattice $\Lambda' = q \Lambda$ in the Natarajan CRT scheme. -/
noncomputable def natarajanCommonSublattice {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) := (prodMod p : ℝ) • Λ
/-- Definitional unfolding of `natarajanCommonSublattice`. -/
theorem natarajanCommonSublattice_def {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    natarajanCommonSublattice p Λ = (prodMod p : ℝ) • Λ := by rfl
/-- Each sublattice $\Lambda_j = (q / p_j) \Lambda$ is contained in $\Lambda$. -/
theorem natarajanSublattice_le {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) :
    natarajanSublattice p Λ j ≤ Λ := ZLattice.natCast_smul_le Λ (crtMultiplier p j)
/-- For every $j$, $\Lambda' = p_j \Lambda_j$. -/
theorem natarajanCommonSublattice_eq_smul_natarajanSublattice {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) :
    natarajanCommonSublattice p Λ = (p j : ℝ) • natarajanSublattice p Λ j := by
  rw [natarajanCommonSublattice_def, natarajanSublattice_def, smul_smul, ← Nat.cast_mul,
    mul_crtMultiplier]
/-- Common sublattice $\Lambda' = q\Lambda$ lies in every $\Lambda_j = (q / p_j)\Lambda$. -/
theorem natarajanCommonSublattice_le_natarajanSublattice {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) :
    natarajanCommonSublattice p Λ ≤ natarajanSublattice p Λ j := by
  rw [natarajanCommonSublattice_eq_smul_natarajanSublattice p Λ j]
  exact ZLattice.natCast_smul_le (natarajanSublattice p Λ j) (p j)
/-- The common sublattice $\Lambda' = q \Lambda$ is contained in $\Lambda$. -/
theorem natarajanCommonSublattice_le {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    natarajanCommonSublattice p Λ ≤ Λ := ZLattice.natCast_smul_le Λ (prodMod p)
/-- Natarajan CRT encoding homomorphism $\varphi : \prod_j \Lambda_j \to \Lambda / \Lambda'$. -/
noncomputable def natarajanEncode {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : (∀ j : Fin r, natarajanSublattice p Λ j) →+
      (Λ ⧸ (natarajanCommonSublattice p Λ).submoduleOf Λ) where
  toFun w := Submodule.Quotient.mk ⟨∑ j : Fin r, (w j : EuclideanSpace ℝ (Fin n)),
    Λ.sum_mem fun j _ ↦ natarajanSublattice_le p Λ j (w j).2⟩
  map_zero' := by rw [← Submodule.Quotient.mk_zero]; congr 1; ext; simp
  map_add' x y := by rw [← Submodule.Quotient.mk_add]; congr 1; ext; simp [Finset.sum_add_distrib]
/-- The quotient constellation $\Lambda / \Lambda' = \Lambda / q\Lambda$ has cardinality $q^n$. -/
theorem card_quotient_natarajanCommonSublattice {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Nat.card (Λ ⧸ (natarajanCommonSublattice p Λ).submoduleOf Λ) = (prodMod p) ^ n := by
  simpa [natarajanCommonSublattice_def, finrank_euclideanSpace_fin] using
    ZLattice.card_quotient_smul_submoduleOf Λ (prodMod p)
/-- Each message alphabet $\Lambda_j / \Lambda'$ in the Natarajan scheme has cardinality $p_j^n$. -/
theorem card_quotient_natarajanSublattice {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (j : Fin r) :
    Nat.card (natarajanSublattice p Λ j ⧸
      (natarajanCommonSublattice p Λ).submoduleOf (natarajanSublattice p Λ j)) = (p j) ^ n := by
  have hm_ne : crtMultiplier p j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ NeZero.ne (p k)
  have : NeZero (crtMultiplier p j : ℝ) := ⟨Nat.cast_ne_zero.mpr hm_ne⟩
  rw [natarajanCommonSublattice_eq_smul_natarajanSublattice p Λ j, natarajanSublattice_def]
  simpa [finrank_euclideanSpace_fin] using
    ZLattice.card_quotient_smul_submoduleOf ((crtMultiplier p j : ℝ) • Λ) (p j)

end IndexCoding

end Papers.arxiv_2501_14921

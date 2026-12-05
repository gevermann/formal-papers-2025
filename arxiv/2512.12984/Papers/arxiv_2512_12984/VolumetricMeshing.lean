module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayin Lu, Ying Jiang, Yumeng He, Yin Yang,
   Chenfanfu Jiang, "VoroLight: Learning Voronoi Surface Meshes via Sphere Intersection",
   arXiv:2512.12984 (v1), https://arxiv.org/abs/2512.12984. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import PaperLib.Geometry.Discrete.VoronoiVertex.SurfacePreservation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Stage III of VoroLight: Volumetric Meshing and CVT Optimization

Formalization of Stage III of *VoroLight* on `EuclideanSpace ℝ (Fin 3)`: tight surface mesh
bounding box (`tightBoundingBox`) and 3x candidate batch schedule (`candidateBatchSize`),
Voronoi-verified iterative candidate filtering (`filterCandidatesIter`,
`exists_fixed_filterCandidatesIter`, `disjoint_interior_exterior_of_filterCandidatesIter_fixed`),
exact Stage II Voronoi surface preservation (`volumetricGenerators`,
`stageIII_preserves_surface_cells`, `stageIII_preserves_surface_interface`), volumetric CVT
loss (`volumetricCVTLoss`), continuous measure-theoretic Lloyd descent (`stageIII_lloyd_descent`,
`stageIII_cvt_stationary_iff`, `stageIII_interior_lloyd_descent`), and explicit 3D witnesses.

## Main declarations

- `Papers.arxiv_2512_12984.tightBoundingBoxMin`, `tightBoundingBoxMax`, `tightBoundingBox`,
  `mem_tightBoundingBox`, `tightBoundingBox_subset_box`, `candidateBatchSize`,
  `le_candidateBatchSize_min`, `three_mul_le_candidateBatchSize`
- `Papers.arxiv_2512_12984.boundaryViolatingCandidates`, `filterCandidatesStep`,
  `maxInnerFilterIters`, `filterCandidatesIter`, `filterCandidatesIter_subset`,
  `filterCandidatesIter_antitone`, `exists_fixed_filterCandidatesIter`,
  `exists_fixed_filterCandidatesIter_le_maxIters`,
  `disjoint_interior_exterior_of_filterCandidatesIter_fixed`
- `Papers.arxiv_2512_12984.volumetricGenerators`, `stageIII_preserves_surface_cells`,
  `stageIII_preserves_surface_interface`,
  `stageIII_preserves_surface_interface_of_filterCandidatesIter_fixed`
- `Papers.arxiv_2512_12984.cellVertexCentroid`, `volumetricCVTLoss`,
  `volumetricCVTLoss_nonneg`, `volumetricCVTLoss_eq_zero_iff`, `combinedGenerators`,
  `stageIII_lloyd_descent`, `stageIII_lloyd_descent_le`, `antitone_stageIII_lloyd_energy`,
  `stageIII_cvt_stationary_iff`, `stageIII_cvt_stationary_iff_isCentroidal`, `interiorLloydStep`,
  `stageIII_interior_lloyd_descent`

## Source correspondence

- `sec/3_method.tex`
- `sec/X_suppl_method.tex`
- `sec/X_suppl_losses.tex`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real RealInnerProductSpace
open PaperLib

namespace Papers.arxiv_2512_12984

/-! ### 1. Mesh Tight Bounding Box and 3x Over-Sampling Schedule -/

/-- Coordinatewise minimum corner $\bm{m}_{\min}$ of the tight axis-aligned bounding box of a
nonempty finite mesh vertex family `verts : V → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def tightBoundingBoxMin {V : Type*} [Fintype V]
    (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ Finset.univ.inf' hV (fun v ↦ verts v j)

/-- Definitional unfolding of `tightBoundingBoxMin`. -/
lemma tightBoundingBoxMin_def {V : Type*} [Fintype V] (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) :
    tightBoundingBoxMin hV verts =
      WithLp.toLp 2 fun j : Fin 3 ↦ Finset.univ.inf' hV (fun v ↦ verts v j) := rfl

/-- Coordinate evaluation of `tightBoundingBoxMin`. -/
@[simp, grind =]
lemma tightBoundingBoxMin_apply {V : Type*} [Fintype V] (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    tightBoundingBoxMin hV verts j = Finset.univ.inf' hV (fun v ↦ verts v j) := rfl

/-- Coordinatewise maximum corner $\bm{m}_{\max}$ of the tight axis-aligned bounding box of a
nonempty finite mesh vertex family `verts : V → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def tightBoundingBoxMax {V : Type*} [Fintype V]
    (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ Finset.univ.sup' hV (fun v ↦ verts v j)

/-- Definitional unfolding of `tightBoundingBoxMax`. -/
lemma tightBoundingBoxMax_def {V : Type*} [Fintype V] (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) :
    tightBoundingBoxMax hV verts =
      WithLp.toLp 2 fun j : Fin 3 ↦ Finset.univ.sup' hV (fun v ↦ verts v j) := rfl

/-- Coordinate evaluation of `tightBoundingBoxMax`. -/
@[simp, grind =]
lemma tightBoundingBoxMax_apply {V : Type*} [Fintype V] (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    tightBoundingBoxMax hV verts j = Finset.univ.sup' hV (fun v ↦ verts v j) := rfl

/-- The mesh's tight axis-aligned bounding box
$[\bm{m}_{\min}, \bm{m}_{\max}] \subseteq \mathbb{R}^3$, consisting of all points whose
coordinates lie between the vertex infima and suprema along each axis. -/
noncomputable def tightBoundingBox {V : Type*} [Fintype V]
    (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j : Fin 3,
    Finset.univ.inf' hV (fun v ↦ verts v j) ≤ x j ∧
      x j ≤ Finset.univ.sup' hV (fun v ↦ verts v j)}

/-- Definitional unfolding of `tightBoundingBox`. -/
lemma tightBoundingBox_def {V : Type*} [Fintype V] (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) :
    tightBoundingBox hV verts =
      {x | ∀ j : Fin 3,
        Finset.univ.inf' hV (fun v ↦ verts v j) ≤ x j ∧
          x j ≤ Finset.univ.sup' hV (fun v ↦ verts v j)} := rfl

/-- Membership characterization for `tightBoundingBox`. -/
@[simp, grind =]
lemma mem_tightBoundingBox_iff {V : Type*} [Fintype V]
    {hV : (Finset.univ : Finset V).Nonempty} {verts : V → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ tightBoundingBox hV verts ↔
      ∀ j : Fin 3,
        Finset.univ.inf' hV (fun v ↦ verts v j) ≤ x j ∧
          x j ≤ Finset.univ.sup' hV (fun v ↦ verts v j) := Iff.rfl

/-- Every mesh vertex `verts v` lies inside `tightBoundingBox hV verts`. -/
theorem mem_tightBoundingBox {V : Type*} [Fintype V] (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) (v : V) :
    verts v ∈ tightBoundingBox hV verts := fun j ↦
  ⟨Finset.inf'_le (fun u ↦ verts u j) (Finset.mem_univ v),
   Finset.le_sup' (fun u ↦ verts u j) (Finset.mem_univ v)⟩

/-- Tightness (minimality) of `tightBoundingBox`: any axis-aligned box `[a, b]` enclosing all
vertices of `verts` contains `tightBoundingBox hV verts`. -/
theorem tightBoundingBox_subset_box {V : Type*} [Fintype V]
    (hV : (Finset.univ : Finset V).Nonempty)
    (verts : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ)
    (hbox : ∀ v j, a j ≤ verts v j ∧ verts v j ≤ b j) :
    tightBoundingBox hV verts ⊆ {x | ∀ j : Fin 3, a j ≤ x j ∧ x j ≤ b j} := by
  intro x hx j
  obtain ⟨hmin, hmax⟩ := (mem_tightBoundingBox_iff.mp hx) j
  exact ⟨(Finset.le_inf' hV (fun v ↦ verts v j) fun v _ ↦ (hbox v j).1).trans hmin,
    hmax.trans (Finset.sup'_le hV (fun v ↦ verts v j) fun v _ ↦ (hbox v j).2)⟩

/-- Number of candidate interior points sampled at outer Stage III iteration $k$:
$N_{\mathrm{cand}}^{(k)} = \max(200, 3 \cdot N_{\mathrm{remain}}^{(k)})$. -/
def candidateBatchSize (nRemain : ℕ) : ℕ := max 200 (3 * nRemain)

/-- Definitional unfolding of `candidateBatchSize`. -/
lemma candidateBatchSize_def (nRemain : ℕ) :
    candidateBatchSize nRemain = max 200 (3 * nRemain) := rfl

/-- The Stage III candidate batch size is always at least the minimum floor of `200`. -/
theorem le_candidateBatchSize_min (nRemain : ℕ) : 200 ≤ candidateBatchSize nRemain :=
  le_max_left 200 (3 * nRemain)

/-- The Stage III candidate batch size provides at least `3 * nRemain` over-sampled points. -/
theorem three_mul_le_candidateBatchSize (nRemain : ℕ) :
    3 * nRemain ≤ candidateBatchSize nRemain :=
  le_max_right 200 (3 * nRemain)

/-! ### 2. Voronoi-Verified Iterative Candidate Filtering -/

/-- The finite subset of candidate interior generators $c \in C$ whose closed Voronoi cell
relative to $C \cup G_1 \cup G_2$ intersects the closed Voronoi cell of some exterior
generator $g_2 \in G_2$. -/
noncomputable def boundaryViolatingCandidates
    (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Metric.voronoiBoundaryCandidates G₁ G₂ C

/-- Definitional unfolding of `boundaryViolatingCandidates`. -/
lemma boundaryViolatingCandidates_def (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) :
    boundaryViolatingCandidates G₁ G₂ C = Metric.voronoiBoundaryCandidates G₁ G₂ C := rfl

/-- Membership characterization for `boundaryViolatingCandidates`. -/
@[simp, grind =]
lemma mem_boundaryViolatingCandidates_iff
    {G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 3)} :
    c ∈ boundaryViolatingCandidates G₁ G₂ C ↔
      c ∈ C ∧ ∃ g₂ ∈ G₂,
        (Metric.voronoiCell ((C : Set _) ∪ G₁ ∪ G₂) c ∩
          Metric.voronoiCell ((C : Set _) ∪ G₁ ∪ G₂) g₂).Nonempty :=
  Metric.mem_voronoiBoundaryCandidates_iff

/-- Every boundary-violating candidate belongs to the input candidate set `C`. -/
lemma boundaryViolatingCandidates_subset (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) :
    boundaryViolatingCandidates G₁ G₂ C ⊆ C :=
  Metric.voronoiBoundaryCandidates_subset G₁ G₂ C

/-- One inner Voronoi-filtering step removing all boundary-violating candidates from `C`
relative to `(G₁, G₂)`. -/
noncomputable def filterCandidatesStep
    (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Metric.voronoiFilterStep G₁ G₂ C

/-- Definitional unfolding of `filterCandidatesStep`. -/
lemma filterCandidatesStep_def (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) :
    filterCandidatesStep G₁ G₂ C = Metric.voronoiFilterStep G₁ G₂ C := rfl

/-- Membership characterization for `filterCandidatesStep`. -/
@[simp, grind =]
lemma mem_filterCandidatesStep_iff
    {G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 3)} :
    c ∈ filterCandidatesStep G₁ G₂ C ↔
      c ∈ C ∧ c ∉ boundaryViolatingCandidates G₁ G₂ C :=
  Metric.mem_voronoiFilterStep_iff

/-- One filtering step returns a subset of the input candidate set `C`. -/
lemma filterCandidatesStep_subset (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) :
    filterCandidatesStep G₁ G₂ C ⊆ C :=
  Metric.voronoiFilterStep_subset G₁ G₂ C

/-- A candidate set `C` is a fixed point of `filterCandidatesStep G₁ G₂` if and only if
no boundary-violating candidates remain in `C`. -/
@[simp]
lemma filterCandidatesStep_eq_self_iff (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) :
    filterCandidatesStep G₁ G₂ C = C ↔ boundaryViolatingCandidates G₁ G₂ C = ∅ := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ Metric.voronoiFilterStep_eq_self_of_voronoiBoundaryCandidates_eq_empty h⟩
  ext c; simp only [Finset.notMem_empty, iff_false]; intro hc
  exact (mem_filterCandidatesStep_iff.mp
    (h.symm ▸ boundaryViolatingCandidates_subset G₁ G₂ C hc)).2 hc

/-- Maximum inner iteration cap (`50`) for Stage III Voronoi candidate filtering. -/
def maxInnerFilterIters : ℕ := 50

/-- Definitional unfolding of `maxInnerFilterIters`. -/
lemma maxInnerFilterIters_def : maxInnerFilterIters = 50 := rfl

/-- Result of `k` inner Voronoi-filtering iterations starting from candidate set `C`. -/
noncomputable def filterCandidatesIter
    (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 3)) :=
  (filterCandidatesStep G₁ G₂)^[k] C

/-- Definitional unfolding of `filterCandidatesIter`. -/
lemma filterCandidatesIter_def (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    filterCandidatesIter G₁ G₂ C k = (filterCandidatesStep G₁ G₂)^[k] C := rfl

/-- Zero inner filtering iterations leave `C` unchanged. -/
@[simp]
lemma filterCandidatesIter_zero (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) :
    filterCandidatesIter G₁ G₂ C 0 = C := rfl

/-- Unfolding `filterCandidatesIter` at successor step `k + 1`. -/
@[simp]
lemma filterCandidatesIter_succ (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    filterCandidatesIter G₁ G₂ C (k + 1) =
      filterCandidatesStep G₁ G₂ (filterCandidatesIter G₁ G₂ C k) :=
  Function.iterate_succ_apply' (filterCandidatesStep G₁ G₂) k C

/-- Every iterate of `filterCandidatesIter` is a subset of the initial candidate batch `C`. -/
theorem filterCandidatesIter_subset (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    filterCandidatesIter G₁ G₂ C k ⊆ C :=
  Metric.iterate_voronoiFilterStep_subset G₁ G₂ C k

/-- The sequence `k ↦ filterCandidatesIter G₁ G₂ C k` is antitone under inclusion: later
iterations retain a subset of earlier iterations. -/
theorem filterCandidatesIter_antitone
    (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) {j k : ℕ} (hjk : j ≤ k) :
    filterCandidatesIter G₁ G₂ C k ⊆ filterCandidatesIter G₁ G₂ C j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [filterCandidatesIter_def, add_comm j m, Function.iterate_add_apply]
  exact Metric.iterate_voronoiFilterStep_subset G₁ G₂ ((filterCandidatesStep G₁ G₂)^[j] C) m

/-- Iterating `filterCandidatesStep G₁ G₂` terminates in at most `C.card` steps at a fixed
subset with empty `boundaryViolatingCandidates`. -/
theorem exists_fixed_filterCandidatesIter (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) :
    ∃ k ≤ C.card,
      boundaryViolatingCandidates G₁ G₂ (filterCandidatesIter G₁ G₂ C k) = ∅ ∧
      filterCandidatesStep G₁ G₂ (filterCandidatesIter G₁ G₂ C k) =
        filterCandidatesIter G₁ G₂ C k :=
  Metric.exists_fixed_voronoiFilterStep G₁ G₂ C

/-- Whenever `C.card ≤ maxInnerFilterIters` (`50`), iterative Voronoi filtering reaches a
boundary-violation-free fixed point within at most `maxInnerFilterIters` iterations. -/
theorem exists_fixed_filterCandidatesIter_le_maxIters
    (G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))) (hcard : C.card ≤ maxInnerFilterIters) :
    ∃ k ≤ maxInnerFilterIters,
      boundaryViolatingCandidates G₁ G₂ (filterCandidatesIter G₁ G₂ C k) = ∅ ∧
      filterCandidatesStep G₁ G₂ (filterCandidatesIter G₁ G₂ C k) =
        filterCandidatesIter G₁ G₂ C k := by
  obtain ⟨k, hk, hcand, hfix⟩ := exists_fixed_filterCandidatesIter G₁ G₂ C
  exact ⟨k, hk.trans hcard, hcand, hfix⟩

/-- At any fixed point `C_fixed = filterCandidatesIter G₁ G₂ C k` of `filterCandidatesStep`,
no filtered interior generator's closed Voronoi cell intersects any exterior generator `g₂ ∈ G₂`'s
closed Voronoi cell in `C_fixed ∪ G₁ ∪ G₂`. -/
theorem disjoint_interior_exterior_of_filterCandidatesIter_fixed
    {G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))} {k : ℕ}
    (hfix : filterCandidatesStep G₁ G₂ (filterCandidatesIter G₁ G₂ C k) =
      filterCandidatesIter G₁ G₂ C k)
    {c g₂ : EuclideanSpace ℝ (Fin 3)}
    (hc : c ∈ filterCandidatesIter G₁ G₂ C k) (hg₂ : g₂ ∈ G₂) :
    Disjoint
      (Metric.voronoiCell
        (((filterCandidatesIter G₁ G₂ C k : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) ∪
          (G₁ : Set _) ∪ (G₂ : Set _)) c)
      (Metric.voronoiCell
        (((filterCandidatesIter G₁ G₂ C k : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) ∪
          (G₁ : Set _) ∪ (G₂ : Set _)) g₂) :=
  Metric.disjoint_voronoiCell_of_voronoiBoundaryCandidates_eq_empty
    ((filterCandidatesStep_eq_self_iff G₁ G₂ _).mp hfix) hc hg₂

/-! ### 3. Exact Preservation of the Stage II Voronoi Surface -/

/-- The combined Stage III volumetric generator set
$\mathcal{G}_{\mathrm{vol}} = \mathcal{G}_{\mathrm{inner}} \cup \mathcal{G}_1 \cup
\mathcal{G}_2$. -/
def volumetricGenerators (G_inner G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  G_inner ∪ G₁ ∪ G₂

/-- Definitional unfolding of `volumetricGenerators`. -/
lemma volumetricGenerators_def (G_inner G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    volumetricGenerators G_inner G₁ G₂ = G_inner ∪ G₁ ∪ G₂ := rfl

/-- Membership characterization for `volumetricGenerators`. -/
@[simp, grind =]
lemma mem_volumetricGenerators_iff
    {G_inner G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ volumetricGenerators G_inner G₁ G₂ ↔ x ∈ G_inner ∨ x ∈ G₁ ∨ x ∈ G₂ := by
  simp only [volumetricGenerators_def, Set.mem_union]; tauto

private lemma volumetricGenerators_eq_union_right
    (G_inner G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    volumetricGenerators G_inner G₁ G₂ = G₁ ∪ G₂ ∪ G_inner := by
  ext x; simp only [volumetricGenerators_def, Set.mem_union]; tauto

/-- Adding an interface-safe interior generator set `G_inner` leaves every pairwise Voronoi cell
intersection `voronoiCell (G₁ ∪ G₂) g₁ ∩ voronoiCell (G₁ ∪ G₂) g₂` for `g₁ ∈ G₁` and
`g₂ ∈ G₂` identically unchanged. -/
theorem stageIII_preserves_surface_cells
    {G₁ G₂ G_inner : Set (EuclideanSpace ℝ (Fin 3))}
    (hsafe : Metric.IsInterfaceSafe G₁ G₂ G_inner)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3)} (hg₁ : g₁ ∈ G₁) (hg₂ : g₂ ∈ G₂) :
    Metric.voronoiCell (volumetricGenerators G_inner G₁ G₂) g₁ ∩
      Metric.voronoiCell (volumetricGenerators G_inner G₁ G₂) g₂ =
      Metric.voronoiCell (G₁ ∪ G₂) g₁ ∩ Metric.voronoiCell (G₁ ∪ G₂) g₂ := by
  rw [volumetricGenerators_eq_union_right]
  exact Metric.inter_voronoiCell_union_eq_of_isInterfaceSafe hsafe hg₁ hg₂

/-- **Exact Stage II surface preservation**: if `G₁, G₂` are nonempty finite surface generator
sets, `G_inner` is interface-safe relative to `(G₁, G₂)`, and every `c ∈ G_inner` lies
strictly closer to `G₁` than to `G₂` (`G₁.inf' hG₁ (dist c) < G₂.inf' hG₂ (dist c)`), then:
1. the separating Voronoi surface interface `Metric.voronoiInterface (G₁ ∪ G_inner) G₂` equals
   `Metric.voronoiInterface G₁ G₂` identically; and
2. every deep interior generator's closed Voronoi cell in `volumetricGenerators G_inner G₁ G₂`
   is disjoint from every exterior generator's closed Voronoi cell. -/
theorem stageIII_preserves_surface_interface
    {G₁ G₂ : Finset (EuclideanSpace ℝ (Fin 3))} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty)
    {G_inner : Set (EuclideanSpace ℝ (Fin 3))}
    (hsafe : Metric.IsInterfaceSafe (G₁ : Set _) (G₂ : Set _) G_inner)
    (hside : ∀ c ∈ G_inner, G₁.inf' hG₁ (dist c) < G₂.inf' hG₂ (dist c)) :
    Metric.voronoiInterface ((G₁ : Set _) ∪ G_inner) (G₂ : Set _) =
      Metric.voronoiInterface (G₁ : Set _) (G₂ : Set _) ∧
    ∀ c ∈ G_inner, ∀ g₂ ∈ G₂,
      Disjoint (Metric.voronoiCell (volumetricGenerators G_inner G₁ G₂) c)
        (Metric.voronoiCell (volumetricGenerators G_inner G₁ G₂) g₂) := by
  refine ⟨Metric.voronoiInterface_union_eq_of_isInterfaceSafe_inf' hG₁ hG₂ hsafe hside, ?_⟩
  intro c hc g₂ hg₂
  rw [volumetricGenerators_eq_union_right]
  exact Metric.disjoint_voronoiCell_of_isInterfaceSafe_inf' hG₁ hG₂ hsafe hside hc hg₂

/-- Starting from any interface-safe finite candidate set `C`, iterative Voronoi filtering
produces in `k ≤ C.card` steps a fixed interior generator set `C_fixed` whose insertion into
`G₁` preserves `Metric.voronoiInterface G₁ G₂` identically and keeps all interior Voronoi cells
in `volumetricGenerators C_fixed G₁ G₂` disjoint from all exterior Voronoi cells of `G₂`. -/
theorem stageIII_preserves_surface_interface_of_filterCandidatesIter_fixed
    {G₁ G₂ C : Finset (EuclideanSpace ℝ (Fin 3))}
    (hsafe : Metric.IsInterfaceSafe
      (G₁ : Set (EuclideanSpace ℝ (Fin 3))) (G₂ : Set (EuclideanSpace ℝ (Fin 3)))
      (C : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ k ≤ C.card,
      filterCandidatesStep G₁ G₂ (filterCandidatesIter G₁ G₂ C k) =
        filterCandidatesIter G₁ G₂ C k ∧
      Metric.voronoiInterface
        ((G₁ : Set (EuclideanSpace ℝ (Fin 3))) ∪
          (filterCandidatesIter G₁ G₂ C k : Set (EuclideanSpace ℝ (Fin 3))))
        (G₂ : Set (EuclideanSpace ℝ (Fin 3))) =
        Metric.voronoiInterface
          (G₁ : Set (EuclideanSpace ℝ (Fin 3))) (G₂ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ c ∈ filterCandidatesIter G₁ G₂ C k, ∀ g₂ ∈ G₂,
        Disjoint
          (Metric.voronoiCell
            (volumetricGenerators
              (filterCandidatesIter G₁ G₂ C k : Set (EuclideanSpace ℝ (Fin 3)))
              (G₁ : Set (EuclideanSpace ℝ (Fin 3))) (G₂ : Set (EuclideanSpace ℝ (Fin 3)))) c)
          (Metric.voronoiCell
            (volumetricGenerators
              (filterCandidatesIter G₁ G₂ C k : Set (EuclideanSpace ℝ (Fin 3)))
              (G₁ : Set (EuclideanSpace ℝ (Fin 3))) (G₂ : Set (EuclideanSpace ℝ (Fin 3))))
            g₂) := by
  obtain ⟨k, hk, _, hfix⟩ := exists_fixed_filterCandidatesIter G₁ G₂ C
  let S₁ : Set (EuclideanSpace ℝ (Fin 3)) := G₁
  let S₂ : Set (EuclideanSpace ℝ (Fin 3)) := G₂
  let S_k : Set (EuclideanSpace ℝ (Fin 3)) := filterCandidatesIter G₁ G₂ C k
  have hsafe_k : Metric.IsInterfaceSafe S₁ S₂ S_k :=
    Metric.isInterfaceSafe_mono (Finset.coe_subset.mpr (filterCandidatesIter_subset G₁ G₂ C k))
      hsafe
  have hdisj : ∀ c ∈ filterCandidatesIter G₁ G₂ C k, ∀ g₂ ∈ G₂,
      Disjoint (Metric.voronoiCell (volumetricGenerators S_k S₁ S₂) c)
        (Metric.voronoiCell (volumetricGenerators S_k S₁ S₂) g₂) :=
    fun c hc g₂ hg₂ ↦ disjoint_interior_exterior_of_filterCandidatesIter_fixed hfix hc hg₂
  refine ⟨k, hk, hfix, ?_, hdisj⟩
  refine Metric.voronoiInterface_insert_eq_of_isInterfaceSafe hsafe_k fun c hc g₂ hg₂ ↦ ?_
  rw [← volumetricGenerators_eq_union_right]
  exact hdisj c hc g₂ hg₂

/-! ### 4. Volumetric CVT Energy and Continuous Lloyd Stationarity Bridge -/

/-- Mean of a Voronoi cell's $k$ vertex positions
$\bar{\bm{c}}_i = \frac{1}{k} \sum_{j=0}^{k-1} \bm{v}_{i, j}$. -/
noncomputable def cellVertexCentroid {k : ℕ}
    (verts : Fin k → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (k : ℝ)⁻¹ • ∑ j, verts j

/-- Definitional unfolding of `cellVertexCentroid`. -/
lemma cellVertexCentroid_def {k : ℕ} (verts : Fin k → EuclideanSpace ℝ (Fin 3)) :
    cellVertexCentroid verts = (k : ℝ)⁻¹ • ∑ j, verts j := rfl

/-- The vertex centroid of a constant vertex family `fun _ ↦ v` is `v`. -/
@[simp]
lemma cellVertexCentroid_const {k : ℕ} [NeZero k] (v : EuclideanSpace ℝ (Fin 3)) :
    cellVertexCentroid (fun _ : Fin k ↦ v) = v := by
  rw [cellVertexCentroid_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ k v, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)), one_smul]

/-- Volumetric centroidal Voronoi tessellation (CVT) regularizer
$\mathcal{L}_{\mathrm{CVT}} = \frac{1}{|\mathcal{I}|} \sum_{i \in \mathcal{I}}
\frac{\|\bm{p}_i - \bar{\bm{c}}_i\|^2}{\bar{A}}$ over deep interior cells $\mathcal{I}$. -/
noncomputable def volumetricCVTLoss {ι : Type*} [Fintype ι]
    (p c_bar : ι → EuclideanSpace ℝ (Fin 3)) (A_bar : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖p i - c_bar i‖ ^ 2 / A_bar

/-- Definitional unfolding of `volumetricCVTLoss`. -/
lemma volumetricCVTLoss_def {ι : Type*} [Fintype ι]
    (p c_bar : ι → EuclideanSpace ℝ (Fin 3)) (A_bar : ℝ) :
    volumetricCVTLoss p c_bar A_bar =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖p i - c_bar i‖ ^ 2 / A_bar := rfl

/-- For `0 ≤ A_bar`, `volumetricCVTLoss` is nonnegative. -/
theorem volumetricCVTLoss_nonneg {ι : Type*} [Fintype ι]
    (p c_bar : ι → EuclideanSpace ℝ (Fin 3)) {A_bar : ℝ} (hA : 0 ≤ A_bar) :
    0 ≤ volumetricCVTLoss p c_bar A_bar :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) hA)

/-- For a nonempty interior cell index type and `0 < A_bar`, `volumetricCVTLoss p c_bar A_bar`
vanishes if and only if every deep interior generator coincides with its cell centroid
(`∀ i, p i = c_bar i`). -/
@[simp, grind =]
theorem volumetricCVTLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (p c_bar : ι → EuclideanSpace ℝ (Fin 3)) {A_bar : ℝ} (hA : 0 < A_bar) :
    volumetricCVTLoss p c_bar A_bar = 0 ↔ ∀ i, p i = c_bar i := by
  have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [volumetricCVTLoss_def, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) hA.le]
  simp only [Finset.mem_univ, forall_true_left, div_eq_zero_iff, or_iff_left hA.ne',
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Combined Stage III generator configuration `Fin.append gInner gSurf : Fin (n + m) → ℝ³`
pairing `n` deep interior generators `gInner` with `m` fixed surface generators `gSurf`. -/
def combinedGenerators {n m : ℕ}
    (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) : Fin (n + m) → EuclideanSpace ℝ (Fin 3) :=
  Fin.append gInner gSurf

/-- Definitional unfolding of `combinedGenerators`. -/
lemma combinedGenerators_def {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    combinedGenerators gInner gSurf = Fin.append gInner gSurf := rfl

/-- Evaluation of `combinedGenerators` on an interior index `Fin.castAdd m i`. -/
@[simp]
lemma combinedGenerators_castAdd {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    combinedGenerators gInner gSurf (Fin.castAdd m i) = gInner i :=
  Fin.append_left gInner gSurf i

/-- Evaluation of `combinedGenerators` on a surface index `Fin.natAdd n j`. -/
@[simp]
lemma combinedGenerators_natAdd {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) (j : Fin m) :
    combinedGenerators gInner gSurf (Fin.natAdd n j) = gSurf j :=
  Fin.append_right gInner gSurf j

/-- The range of `combinedGenerators gInner gSurf` equals `Set.range gInner ∪ Set.range gSurf`. -/
lemma range_combinedGenerators {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Set.range (combinedGenerators gInner gSurf) = Set.range gInner ∪ Set.range gSurf := by
  ext x; simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i₁ ↦ Or.inl ⟨i₁, ?_⟩) (fun i₂ ↦ Or.inr ⟨i₂, ?_⟩) i
    · exact (combinedGenerators_castAdd gInner gSurf i₁).symm
    · exact (combinedGenerators_natAdd gInner gSurf i₂).symm
  · rintro (⟨i₁, rfl⟩ | ⟨i₂, rfl⟩)
    · exact ⟨Fin.castAdd m i₁, combinedGenerators_castAdd gInner gSurf i₁⟩
    · exact ⟨Fin.natAdd n i₂, combinedGenerators_natAdd gInner gSurf i₂⟩

/-- Every zero-weight lexicographic Laguerre cell of `combinedGenerators gInner gSurf` is
contained in the unweighted closed Voronoi cell of its generator relative to
`Set.range gInner ∪ Set.range gSurf`. -/
lemma lexLaguerreCell_combinedGenerators_subset_voronoiCell {n m : ℕ}
    (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin (n + m)) :
    Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 i ⊆
      Metric.voronoiCell (Set.range gInner ∪ Set.range gSurf)
        (combinedGenerators gInner gSurf i) := by
  rw [← range_combinedGenerators gInner gSurf,
    ← Metric.powerCell_zero_eq_voronoiCell (combinedGenerators gInner gSurf) i]
  exact Metric.lexLaguerreCell_subset_powerCell (combinedGenerators gInner gSurf) 0 i

/-- **Quantitative quadratic Lloyd descent for Stage III CVT**: for any finite Borel measure `μ`
on `EuclideanSpace ℝ (Fin 3)` with finite second moment, one step of `Metric.lloydStep μ 0` on
`combinedGenerators gInner gSurf` decreases the zero-weight Voronoi distortion energy
`Metric.marginalLaguerreEnergy μ _ 0` by at least
$\sum_i \mu(T^{\mathrm{Vor}}_i) \|\Lambda_{\mu, 0}(g_{\mathrm{vol}})_i - g_{\mathrm{vol}, i}\|^2$.
-/
theorem stageIII_lloyd_descent
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) μ)
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Metric.marginalLaguerreEnergy μ
        (Metric.lloydStep μ 0 (combinedGenerators gInner gSurf)) 0 +
      ∑ i : Fin (n + m),
        μ.real (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 i) *
          ‖Metric.lloydStep μ 0 (combinedGenerators gInner gSurf) i -
            combinedGenerators gInner gSurf i‖ ^ 2 ≤
      Metric.marginalLaguerreEnergy μ (combinedGenerators gInner gSurf) 0 := by
  by_cases hnm : n + m = 0
  · have hempty : IsEmpty (Fin (n + m)) := hnm ▸ Fin.isEmpty
    simp [Metric.marginalLaguerreEnergy_def, Metric.laguerreDistortion_def]
  · have : NeZero (n + m) := ⟨hnm⟩
    exact Metric.marginalLaguerreEnergy_lloydStep_add_sq_le hμ (combinedGenerators gInner gSurf) 0

/-- Single-step monotonicity of the zero-weight Voronoi distortion energy under Lloyd updates on
`combinedGenerators gInner gSurf`. -/
theorem stageIII_lloyd_descent_le
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) μ)
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Metric.marginalLaguerreEnergy μ
        (Metric.lloydStep μ 0 (combinedGenerators gInner gSurf)) 0 ≤
      Metric.marginalLaguerreEnergy μ (combinedGenerators gInner gSurf) 0 := by
  have hdesc := stageIII_lloyd_descent hμ gInner gSurf
  have hnonneg : 0 ≤ ∑ i : Fin (n + m),
      μ.real (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 i) *
        ‖Metric.lloydStep μ 0 (combinedGenerators gInner gSurf) i -
          combinedGenerators gInner gSurf i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  linarith

/-- Iterated Lloyd updates `t ↦ (Metric.lloydStep μ 0)^[t] (combinedGenerators gInner gSurf)`
monotonically decrease (`Antitone`) the zero-weight Voronoi distortion energy. -/
theorem antitone_stageIII_lloyd_energy
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) μ)
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Antitone (fun t : ℕ ↦
      Metric.marginalLaguerreEnergy μ
        ((Metric.lloydStep μ 0)^[t] (combinedGenerators gInner gSurf)) 0) := by
  by_cases hnm : n + m = 0
  · refine antitone_nat_of_succ_le fun t ↦ ?_
    have hempty : IsEmpty (Fin (n + m)) := hnm ▸ Fin.isEmpty
    simp [Metric.marginalLaguerreEnergy_def, Metric.laguerreDistortion_def]
  · have : NeZero (n + m) := ⟨hnm⟩
    exact Metric.antitone_marginalLaguerreEnergy_iterate_lloydStep hμ
      (combinedGenerators gInner gSurf) 0

/-- **Stage III CVT stationarity and centroidality equivalence**: for `combinedGenerators gInner
gSurf`, stationarity of the zero-weight Voronoi distortion energy under one Lloyd step holds if
and only if `Metric.IsCentroidalLaguerreConfig μ 0 (combinedGenerators gInner gSurf)`. -/
theorem stageIII_cvt_stationary_iff_isCentroidal
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) μ)
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Metric.marginalLaguerreEnergy μ
        (Metric.lloydStep μ 0 (combinedGenerators gInner gSurf)) 0 =
      Metric.marginalLaguerreEnergy μ (combinedGenerators gInner gSurf) 0 ↔
      Metric.IsCentroidalLaguerreConfig μ 0 (combinedGenerators gInner gSurf) := by
  by_cases hnm : n + m = 0
  · have hempty : IsEmpty (Fin (n + m)) := hnm ▸ Fin.isEmpty
    simp [Metric.isCentroidalLaguerreConfig_iff, Metric.marginalLaguerreEnergy_def,
      Metric.laguerreDistortion_def, funext_iff]
  · have : NeZero (n + m) := ⟨hnm⟩
    exact (Metric.isCentroidalLaguerreConfig_iff_marginalLaguerreEnergy_eq hμ).symm

/-- **Active-cell Borel centroid characterization of Stage III CVT stationarity**: stationarity
of `Metric.marginalLaguerreEnergy μ _ 0` on `combinedGenerators gInner gSurf` holds if and only
if every active Voronoi cell (`μ (lexLaguerreCell gVol 0 i) ≠ 0`) has its generator positioned
at its Borel centroid `(μ.real cell)⁻¹ • ∫ x in cell, x ∂μ`. -/
theorem stageIII_cvt_stationary_iff
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) μ)
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Metric.marginalLaguerreEnergy μ
        (Metric.lloydStep μ 0 (combinedGenerators gInner gSurf)) 0 =
      Metric.marginalLaguerreEnergy μ (combinedGenerators gInner gSurf) 0 ↔
      ∀ i : Fin (n + m),
        μ (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 i) ≠ 0 →
          combinedGenerators gInner gSurf i =
            (μ.real (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 i))⁻¹ •
              ∫ x in Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 i,
                x ∂μ := by
  rw [stageIII_cvt_stationary_iff_isCentroidal hμ gInner gSurf,
    Metric.isCentroidalLaguerreConfig_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Metric.lloydStep_apply]
  by_cases hi : μ (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 i) = 0
  · simp [hi]
  · rw [Metric.cellCentroid_of_measure_ne_zero hi]
    exact ⟨fun h _ ↦ h.symm, fun h ↦ (h hi).symm⟩

/-- Partial Lloyd update moving only the `n` deep interior generators `gInner` to their Borel
Voronoi cell centroids while holding the `m` surface generators `gSurf` fixed. -/
noncomputable def interiorLloydStep
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  Metric.cellCentroid μ
    (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 (Fin.castAdd m i)) (gInner i)

/-- Definitional unfolding of `interiorLloydStep`. -/
lemma interiorLloydStep_def (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    interiorLloydStep μ gInner gSurf = fun i : Fin n ↦
      Metric.cellCentroid μ
        (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 (Fin.castAdd m i))
        (gInner i) := rfl

/-- Coordinate evaluation of `interiorLloydStep`. -/
@[simp, grind =]
lemma interiorLloydStep_apply (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    interiorLloydStep μ gInner gSurf i =
      Metric.cellCentroid μ
        (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 (Fin.castAdd m i))
        (gInner i) := rfl

/-- **Interior-only Lloyd descent with fixed surface generators**: updating only `gInner` via
`interiorLloydStep μ gInner gSurf` while keeping `gSurf` fixed decreases
`Metric.marginalLaguerreEnergy μ (combinedGenerators _ gSurf) 0` by at least
$\sum_{i < n} \mu(T^{\mathrm{Vor}}_i) \|g'_{\mathrm{in}, i} - g_{\mathrm{in}, i}\|^2$. -/
theorem stageIII_interior_lloyd_descent
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) μ)
    {n m : ℕ} (gInner : Fin n → EuclideanSpace ℝ (Fin 3))
    (gSurf : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Metric.marginalLaguerreEnergy μ
        (combinedGenerators (interiorLloydStep μ gInner gSurf) gSurf) 0 +
      ∑ i : Fin n,
        μ.real (Metric.lexLaguerreCell (combinedGenerators gInner gSurf) 0 (Fin.castAdd m i)) *
          ‖interiorLloydStep μ gInner gSurf i - gInner i‖ ^ 2 ≤
      Metric.marginalLaguerreEnergy μ (combinedGenerators gInner gSurf) 0 := by
  by_cases hnm : n + m = 0
  · obtain ⟨hn0, hm0⟩ := Nat.add_eq_zero_iff.mp hnm; subst hn0 hm0
    simp [Metric.marginalLaguerreEnergy_def, Metric.laguerreDistortion_def]
  · have : NeZero (n + m) := ⟨hnm⟩
    let gVol := combinedGenerators gInner gSurf
    let gVol' := combinedGenerators (interiorLloydStep μ gInner gSurf) gSurf
    let T := Metric.lexLaguerreCell gVol 0
    have hpart : Metric.marginalLaguerreEnergy μ gVol' 0 ≤ Metric.laguerreDistortion μ T gVol' 0 :=
      Metric.marginalLaguerreEnergy_le_laguerreDistortion hμ gVol' 0
        (Metric.measurableSet_lexLaguerreCell gVol 0)
        (Metric.pairwise_disjoint_lexLaguerreCell gVol 0) (Metric.iUnion_lexLaguerreCell gVol 0)
    have hdist :
        Metric.laguerreDistortion μ T gVol' 0 +
          ∑ i : Fin n, μ.real (T (Fin.castAdd m i)) *
            ‖interiorLloydStep μ gInner gSurf i - gInner i‖ ^ 2 =
          Metric.marginalLaguerreEnergy μ gVol 0 := by
      rw [Metric.marginalLaguerreEnergy_def, Metric.laguerreDistortion_def,
        Metric.laguerreDistortion_def, Fin.sum_univ_add, Fin.sum_univ_add]
      have hleft :
          (∑ i : Fin n, ∫ x in T (Fin.castAdd m i),
            Metric.laguerrePower (gVol' (Fin.castAdd m i)) 0 x ∂μ) +
          ∑ i : Fin n, μ.real (T (Fin.castAdd m i)) *
            ‖interiorLloydStep μ gInner gSurf i - gInner i‖ ^ 2 =
          ∑ i : Fin n, ∫ x in T (Fin.castAdd m i),
            Metric.laguerrePower (gVol (Fin.castAdd m i)) 0 x ∂μ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [gVol, gVol', combinedGenerators_castAdd, interiorLloydStep_apply, norm_sub_rev]
        exact (Metric.setIntegral_laguerrePower_fallback_eq_cellCentroid hμ
          (T (Fin.castAdd m i)) (gInner i) 0).symm
      have hright :
          (∑ j : Fin m, ∫ x in T (Fin.natAdd n j),
            Metric.laguerrePower (gVol' (Fin.natAdd n j)) 0 x ∂μ) =
          ∑ j : Fin m, ∫ x in T (Fin.natAdd n j),
            Metric.laguerrePower (gVol (Fin.natAdd n j)) 0 x ∂μ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [gVol, gVol', combinedGenerators_natAdd]
      simp only [Pi.zero_apply]; rw [add_right_comm, hleft, hright]
    exact (add_le_add_left hpart _).trans_eq hdist

/-! ### 5. Concrete 3D Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete 3D witness for `tightBoundingBox` and `mem_tightBoundingBox` on the unit
tetrahedron vertices `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`. -/
theorem tightBoundingBox_unitSimplex_witness :
    let verts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
    (∀ v : Fin 4, verts v ∈ tightBoundingBox Finset.univ_nonempty verts) ∧
      tightBoundingBox Finset.univ_nonempty verts =
        {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, 0 ≤ x j ∧ x j ≤ 1} := by
  intro verts
  refine ⟨fun v ↦ mem_tightBoundingBox Finset.univ_nonempty verts v, ?_⟩
  ext x; rw [mem_tightBoundingBox_iff, Set.mem_ofPred_eq]
  refine forall_congr' fun j ↦ ?_
  have hmin : Finset.univ.inf' Finset.univ_nonempty (fun v ↦ verts v j) = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ ?_)
    · exact (Finset.inf'_le (fun v ↦ verts v j) (Finset.mem_univ 0)).trans_eq
        (by fin_cases j <;> rfl)
    · fin_cases v <;> fin_cases j <;> norm_num [verts]
  have hmax : Finset.univ.sup' Finset.univ_nonempty (fun v ↦ verts v j) = 1 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_) ?_
    · fin_cases v <;> fin_cases j <;> norm_num [verts]
    · exact (by fin_cases j <;> norm_num [verts] : (1 : ℝ) ≤ verts (Fin.succ j) j).trans
        (Finset.le_sup' (fun v ↦ verts v j) (Finset.mem_univ (Fin.succ j)))
  rw [hmin, hmax]

/-- Concrete 3D witness for `filterCandidatesIter` and
`stageIII_preserves_surface_interface_of_filterCandidatesIter_fixed`: on `G₁ = {(-1, 0, 0)}`,
`G₂ = {(1, 0, 0)}`, and `C = {(-2, 0, 0), (-2, 3, 6)}`, one filtering iteration removes
`(-2, 3, 6)` and reaches `{(-2, 0, 0)}` preserving `{x : ℝ³ | x 0 = 0}`. -/
theorem filterCandidatesIter_stageIII_witness :
    let G₁ : Finset (EuclideanSpace ℝ (Fin 3)) := {WithLp.toLp 2 ![(-1 : ℝ), 0, 0]}
    let G₂ : Finset (EuclideanSpace ℝ (Fin 3)) := {WithLp.toLp 2 ![(1 : ℝ), 0, 0]}
    let C : Finset (EuclideanSpace ℝ (Fin 3)) :=
      {WithLp.toLp 2 ![(-2 : ℝ), 0, 0], WithLp.toLp 2 ![(-2 : ℝ), 3, 6]}
    filterCandidatesIter G₁ G₂ C 1 = {WithLp.toLp 2 ![(-2 : ℝ), 0, 0]} ∧
      filterCandidatesStep G₁ G₂ (filterCandidatesIter G₁ G₂ C 1) =
        filterCandidatesIter G₁ G₂ C 1 ∧
      Metric.voronoiInterface
        ((G₁ : Set (EuclideanSpace ℝ (Fin 3))) ∪
          (filterCandidatesIter G₁ G₂ C 1 : Set (EuclideanSpace ℝ (Fin 3))))
        (G₂ : Set (EuclideanSpace ℝ (Fin 3))) =
        Metric.voronoiInterface
          (G₁ : Set (EuclideanSpace ℝ (Fin 3))) (G₂ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro G₁ G₂ C
  have hnot1 : WithLp.toLp 2 ![(-2 : ℝ), 0, 0] ∉ boundaryViolatingCandidates G₁ G₂ C := by
    rw [mem_boundaryViolatingCandidates_iff]
    rintro ⟨-, g₂, hg₂, ⟨y, hyc, hyg₂⟩⟩
    rcases Finset.mem_singleton.mp hg₂ with rfl
    rw [Metric.mem_voronoiCell_iff] at hyc hyg₂
    have hmem : WithLp.toLp 2 ![(-1 : ℝ), 0, 0] ∈ (C : Set _) ∪ G₁ ∪ G₂ :=
      Set.mem_union_left _ (Set.mem_union_right _ (Finset.mem_singleton_self _))
    have hs1 : dist y (WithLp.toLp 2 ![(-2 : ℝ), 0, 0]) ^ 2 ≤
        dist y (WithLp.toLp 2 ![(-1 : ℝ), 0, 0]) ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hyc _ hmem)
    have hs2 : dist y (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) ^ 2 ≤
        dist y (WithLp.toLp 2 ![(-1 : ℝ), 0, 0]) ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hyg₂ _ hmem)
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq] at hs1 hs2
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons] at hs1 hs2
    ring_nf at hs1 hs2
    linarith
  have hmem2 : WithLp.toLp 2 ![(-2 : ℝ), 3, 6] ∈ boundaryViolatingCandidates G₁ G₂ C := by
    rw [mem_boundaryViolatingCandidates_iff]
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      WithLp.toLp 2 ![(1 : ℝ), 0, 0], Finset.mem_singleton_self _,
      ⟨WithLp.toLp 2 ![(0 : ℝ), 8, 0], ?_, ?_⟩⟩
    · rw [Metric.mem_voronoiCell_iff]
      intro z hz
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
        EuclideanSpace.dist_sq_eq]
      rcases hz with (hz | hz) | hz
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
          norm_num
        · rcases Finset.mem_singleton.mp hz with rfl
          exact le_rfl
      · rcases Finset.mem_singleton.mp hz with rfl
        simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
        norm_num
      · rcases Finset.mem_singleton.mp hz with rfl
        simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
        norm_num
    · rw [Metric.mem_voronoiCell_iff]
      intro z hz
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
        EuclideanSpace.dist_sq_eq]
      rcases hz with (hz | hz) | hz
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
          norm_num
        · rcases Finset.mem_singleton.mp hz with rfl
          simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
          norm_num
      · rcases Finset.mem_singleton.mp hz with rfl
        simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
        norm_num
      · rcases Finset.mem_singleton.mp hz with rfl
        exact le_rfl
  have hstep1 : filterCandidatesIter G₁ G₂ C 1 = {WithLp.toLp 2 ![(-2 : ℝ), 0, 0]} := by
    rw [filterCandidatesIter_succ, filterCandidatesIter_zero]
    ext c
    rw [mem_filterCandidatesStep_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hnb⟩
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rfl
      · exfalso
        rw [Finset.mem_singleton.mp hc] at hnb
        exact hnb hmem2
    · rintro rfl
      exact ⟨Finset.mem_insert_self _ _, hnot1⟩
  have hcand1 : boundaryViolatingCandidates G₁ G₂ {WithLp.toLp 2 ![(-2 : ℝ), 0, 0]} = ∅ := by
    ext c; rw [mem_boundaryViolatingCandidates_iff, Finset.mem_singleton]
    simp only [Finset.notMem_empty, iff_false, not_and, not_exists]
    rintro rfl g₂ hg₂ ⟨y, hyc, hyg₂⟩
    rcases Finset.mem_singleton.mp hg₂ with rfl
    rw [Metric.mem_voronoiCell_iff] at hyc hyg₂
    have hmem : WithLp.toLp 2 ![(-1 : ℝ), 0, 0] ∈
        (({WithLp.toLp 2 ![(-2 : ℝ), 0, 0]} : Finset _) : Set _) ∪ G₁ ∪ G₂ :=
      Set.mem_union_left _ (Set.mem_union_right _ (Finset.mem_singleton_self _))
    have hs1 : dist y (WithLp.toLp 2 ![(-2 : ℝ), 0, 0]) ^ 2 ≤
        dist y (WithLp.toLp 2 ![(-1 : ℝ), 0, 0]) ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hyc _ hmem)
    have hs2 : dist y (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) ^ 2 ≤
        dist y (WithLp.toLp 2 ![(-1 : ℝ), 0, 0]) ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hyg₂ _ hmem)
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq] at hs1 hs2
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons] at hs1 hs2
    ring_nf at hs1 hs2
    linarith
  refine ⟨hstep1, ?_, ?_⟩
  · rw [hstep1, filterCandidatesStep_eq_self_iff]; exact hcand1
  · rw [hstep1]
    refine Metric.voronoiInterface_union_eq_of_voronoiBoundaryCandidates_eq_empty ?_ hcand1
    rw [Metric.isInterfaceSafe_iff]
    intro x hx c hc
    rcases Finset.mem_singleton.mp hc with rfl
    rw [Metric.mem_voronoiInterface_iff] at hx
    rcases hx with ⟨g₁, hg₁, g₂, hg₂, hx₁, hx₂⟩
    rcases Finset.mem_singleton.mp hg₁ with rfl
    rcases Finset.mem_singleton.mp hg₂ with rfl
    rw [Metric.mem_voronoiCell_iff] at hx₁ hx₂
    have hle1 : dist x (WithLp.toLp 2 ![(-1 : ℝ), 0, 0]) ^ 2 ≤
        dist x (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
        (hx₁ _ (Set.mem_union_right _ (Finset.mem_singleton_self _)))
    have hle2 : dist x (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) ^ 2 ≤
        dist x (WithLp.toLp 2 ![(-1 : ℝ), 0, 0]) ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
        (hx₂ _ (Set.mem_union_left _ (Finset.mem_singleton_self _)))
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq] at hle1 hle2
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons] at hle1 hle2
    ring_nf at hle1 hle2
    refine ⟨WithLp.toLp 2 ![(-1 : ℝ), 0, 0],
      Set.mem_union_left _ (Finset.mem_singleton_self _), ?_⟩
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
      EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
    ring_nf
    linarith

private lemma mem_lexLaguerreCell_two_zero_r3
    {s : Fin 2 → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hle : dist x (s 0) ^ 2 ≤ dist x (s 1) ^ 2) :
    x ∈ Metric.lexLaguerreCell s 0 0 ∧ x ∉ Metric.lexLaguerreCell s 0 1 := by
  have h0 : x ∈ Metric.lexLaguerreCell s 0 0 := by
    rw [Metric.mem_lexLaguerreCell_iff, Metric.mem_powerCell_iff]
    refine ⟨fun j ↦ ?_, fun j hj ↦ False.elim (Fin.not_lt_zero j hj)⟩
    fin_cases j
    · exact le_rfl
    · simpa only [Pi.zero_apply, Metric.laguerrePower_zero, Fin.mk_one] using hle
  exact ⟨h0, fun h ↦ (Metric.mem_lexLaguerreCell_iff.mp h).2 0 (by decide)
    (Metric.lexLaguerreCell_subset_powerCell s 0 0 h0)⟩

private lemma twoPointDirac_cell_stats_r3
    (p₀ p₁ s₀ : EuclideanSpace ℝ (Fin 3)) {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hp₀A : p₀ ∈ A) (hp₁A : p₁ ∈ A) (hp₀B : p₀ ∉ B) (hp₁B : p₁ ∉ B) :
    let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)) :=
      (1 / 2 : ENNReal) • (MeasureTheory.Measure.dirac p₀ + MeasureTheory.Measure.dirac p₁)
    μ B = 0 ∧ Metric.cellCentroid μ A s₀ = (1 / 2 : ℝ) • (p₀ + p₁) := by
  intro μ
  classical
  have hmA : μ A = 1 := by
    simpa [μ, MeasureTheory.Measure.dirac_apply' _ hA, hp₀A, hp₁A] using
      ENNReal.inv_two_add_inv_two
  refine ⟨by simp [μ, MeasureTheory.Measure.dirac_apply' _ hB, hp₀B, hp₁B], ?_⟩
  rw [Metric.cellCentroid_of_measure_ne_zero (hmA.symm ▸ one_ne_zero)]
  have hrealA : μ.real A = 1 := by simp [MeasureTheory.Measure.real, hmA]
  have hintA : ∫ x in A, x ∂μ = (1 / 2 : ℝ) • (p₀ + p₁) := by
    rw [MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
      MeasureTheory.Measure.restrict_add,
      MeasureTheory.integral_add_measure
        (MeasureTheory.Integrable.integrableOn (MeasureTheory.integrable_dirac (a := p₀) (by simp)))
        (MeasureTheory.Integrable.integrableOn
          (MeasureTheory.integrable_dirac (a := p₁) (by simp))),
      MeasureTheory.setIntegral_dirac (fun x : EuclideanSpace ℝ (Fin 3) ↦ x) p₀ A,
      MeasureTheory.setIntegral_dirac (fun x : EuclideanSpace ℝ (Fin 3) ↦ x) p₁ A]
    simp [hp₀A, hp₁A]
  rw [hrealA, inv_one, one_smul, hintA]

/-- Concrete 3D witness for `stageIII_lloyd_descent` and `stageIII_cvt_stationary_iff`: under
`μ = (1 / 2) • (δ_{(-3, 0, 0)} + δ_{(-1, 0, 0)})` on `ℝ³` with interior generator `(-3, 0, 0)`
and surface generator `(1, 0, 0)`, one Lloyd step strictly decreases
`Metric.marginalLaguerreEnergy μ _ 0` and reaches a stationary centroidal configuration at
`(-2, 0, 0)`. -/
theorem stageIII_lloyd_strict_descent_witness :
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-3 : ℝ), 0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-1 : ℝ), 0, 0]
    let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)) :=
      (1 / 2 : ENNReal) • (MeasureTheory.Measure.dirac p₀ + MeasureTheory.Measure.dirac p₁)
    let gInner : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![(-3 : ℝ), 0, 0]]
    let gSurf : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![(1 : ℝ), 0, 0]]
    let gVol := combinedGenerators gInner gSurf
    Metric.marginalLaguerreEnergy μ (Metric.lloydStep μ 0 gVol) 0 <
      Metric.marginalLaguerreEnergy μ gVol 0 ∧
    Metric.IsCentroidalLaguerreConfig μ 0 (Metric.lloydStep μ 0 gVol) := by
  intro p₀ p₁ μ gInner gSurf gVol
  have : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hμ : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) μ :=
    ((MeasureTheory.integrable_dirac (a := p₀) (by finiteness)).add_measure
      (MeasureTheory.integrable_dirac (a := p₁) (by finiteness))).smul_measure (by norm_num)
  have hgVol0 : gVol 0 = WithLp.toLp 2 ![(-3 : ℝ), 0, 0] :=
    combinedGenerators_castAdd gInner gSurf 0
  have hgVol1 : gVol 1 = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := combinedGenerators_natAdd gInner gSurf 0
  obtain ⟨hp₀_mem, hp₀_not1⟩ := mem_lexLaguerreCell_two_zero_r3 (s := gVol) (x := p₀) (by
    rw [hgVol0, hgVol1]; norm_num [p₀, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq])
  obtain ⟨hp₁_mem, hp₁_not1⟩ := mem_lexLaguerreCell_two_zero_r3 (s := gVol) (x := p₁) (by
    rw [hgVol0, hgVol1]; norm_num [p₁, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq])
  obtain ⟨hmeas1, hcent0_raw⟩ := twoPointDirac_cell_stats_r3 p₀ p₁ (gVol 0)
    (Metric.measurableSet_lexLaguerreCell gVol 0 0) (Metric.measurableSet_lexLaguerreCell gVol 0 1)
    hp₀_mem hp₁_mem hp₀_not1 hp₁_not1
  have hmid : (1 / 2 : ℝ) • (p₀ + p₁) = WithLp.toLp 2 ![(-2 : ℝ), 0, 0] := by
    apply WithLp.ofLp_injective; ext j; fin_cases j <;> simp [p₀, p₁]; norm_num
  have hcent0 : Metric.lloydStep μ 0 gVol 0 = WithLp.toLp 2 ![(-2 : ℝ), 0, 0] :=
    by rw [Metric.lloydStep_apply, hcent0_raw, hmid]
  have hcent1 : Metric.lloydStep μ 0 gVol 1 = WithLp.toLp 2 ![(1 : ℝ), 0, 0] :=
    by rw [Metric.lloydStep_apply, Metric.cellCentroid_of_measure_eq_zero hmeas1, hgVol1]
  have hnot_stat : ¬ Metric.IsCentroidalLaguerreConfig μ 0 gVol := by
    rw [Metric.isCentroidalLaguerreConfig_iff, funext_iff]; intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (h 0)
    rw [hcent0, hgVol0] at h0; simp at h0
  refine ⟨lt_of_le_of_ne (stageIII_lloyd_descent_le hμ gInner gSurf)
    (mt (stageIII_cvt_stationary_iff_isCentroidal hμ gInner gSurf).mp hnot_stat), ?_⟩
  set gVol' := Metric.lloydStep μ 0 gVol
  obtain ⟨hp₀', hp₀'_not1⟩ := mem_lexLaguerreCell_two_zero_r3 (s := gVol') (x := p₀) (by
    rw [hcent0, hcent1]; norm_num [p₀, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq])
  obtain ⟨hp₁', hp₁'_not1⟩ := mem_lexLaguerreCell_two_zero_r3 (s := gVol') (x := p₁) (by
    rw [hcent0, hcent1]; norm_num [p₁, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq])
  obtain ⟨hmeas1', hcent0'_raw⟩ := twoPointDirac_cell_stats_r3 p₀ p₁ (gVol' 0)
    (Metric.measurableSet_lexLaguerreCell gVol' 0 0)
    (Metric.measurableSet_lexLaguerreCell gVol' 0 1) hp₀' hp₁' hp₀'_not1 hp₁'_not1
  rw [Metric.isCentroidalLaguerreConfig_iff]; funext i; fin_cases i <;> dsimp only
  · change Metric.lloydStep μ 0 gVol' 0 = gVol' 0
    rw [Metric.lloydStep_apply, hcent0'_raw, hmid]; exact hcent0.symm
  · change Metric.lloydStep μ 0 gVol' 1 = gVol' 1
    rw [Metric.lloydStep_apply, Metric.cellCentroid_of_measure_eq_zero hmeas1']

end ConcreteWitnesses

end Papers.arxiv_2512_12984

end

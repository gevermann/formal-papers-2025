module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M Hernandez-Suarez, "Fast and
   Accurate Reconstruction of Voronoi Generators in Large Tessellations", arXiv:2506.19076,
   https://arxiv.org/abs/2506.19076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2506_19076.RidgeGraph
public import Papers.arxiv_2506_19076.RidgeReflector

/-!
# Planar Point API and Concrete 13-Site Interior Anchor Patch

This module defines the planar point constructor `planarPt` and constructs the canonical 13-site
non-degenerate planar Voronoi patch `canonical13Sites` in `EuclideanSpace ℝ (Fin 2)` for Carlos M
Hernandez-Suarez, *Fast and Accurate Reconstruction of Voronoi Generators in Large Tessellations*
(`arXiv:2506.19076`, `VoronoiFast.tex`):

- **Planar point coordinate API (`planarPt`)**: two-coordinate constructor
  `WithLp.toLp 2 ![x, y]` with coordinate projections, extensionality, zero identity, and squared
  Euclidean distance formula.
- **Canonical 13-site non-degenerate planar Voronoi patch (`canonical13Sites`)**: a symmetric
  13-site configuration consisting of the origin anchor `canonicalAnchor = (0, 0)`, its $k = 4$
  cyclic neighbors `canonicalNeighbor` at `(±2, 0)` and `(0, ±2)`, and 8 outer bounding sites
  `canonicalOuter` at `(±6, 0)`, `(0, ±6)`, and `(±4, ±4)`. We prove that this configuration has
  exact cardinality `13`, that the anchor Voronoi cell is the closed square `[-1, 1] × [-1, 1]`
  (hence bounded, with nonempty interior, and strictly contained in the interior of the convex hull
  of the 13 sites), that all four cyclic neighbor Voronoi cells are also bounded, and that all four
  anchor-neighbor ridges and all four cyclic neighbor-neighbor ridges have distinct rational 3-site
  Voronoi vertices witnessing `IsVoronoiRidgeAdj`, with perpendicular consecutive anchor ridge
  directions and explicit $2 \times 2$ reflector matrices.

## Main declarations

- `Papers.arxiv_2506_19076.planarPt`,
  `Papers.arxiv_2506_19076.dist_sq_planarPt`:
  planar coordinate constructor and squared Euclidean distance identity.
- `Papers.arxiv_2506_19076.canonicalAnchor`,
  `Papers.arxiv_2506_19076.canonicalNeighbor`,
  `Papers.arxiv_2506_19076.canonicalOuter`,
  `Papers.arxiv_2506_19076.canonical13Sites`,
  `Papers.arxiv_2506_19076.card_canonical13Sites`:
  the 13-site planar configuration and its cardinality.
- `Papers.arxiv_2506_19076.voronoiCell_canonicalAnchor_eq_square`,
  `Papers.arxiv_2506_19076.isBounded_voronoiCell_canonicalAnchor`,
  `Papers.arxiv_2506_19076.nonempty_interior_voronoiCell_canonicalAnchor`,
  `Papers.arxiv_2506_19076.voronoiCell_canonicalAnchor_subset_interior_convexHull`,
  `Papers.arxiv_2506_19076.isBounded_voronoiCell_canonicalNeighbor`:
  exact anchor square cell, interiority in the site convex hull, and boundedness of the anchor and
  all four neighbor cells.
- `Papers.arxiv_2506_19076.canonicalCorner`,
  `Papers.arxiv_2506_19076.canonicalOuterVertex`,
  `Papers.arxiv_2506_19076.canonicalAnchorRidgeP`,
  `Papers.arxiv_2506_19076.canonicalAnchorRidgeQ`,
  `Papers.arxiv_2506_19076.canonicalCyclicRidgeP`,
  `Papers.arxiv_2506_19076.canonicalCyclicRidgeQ`,
  `Papers.arxiv_2506_19076.canonicalAnchorRidge_mem_voronoiCell`,
  `Papers.arxiv_2506_19076.canonicalCyclicRidge_mem_voronoiCell`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_canonicalAnchor_neighbor`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_canonicalNeighbor_cyclic`:
  all eight positive-length ridge endpoint pairs and Voronoi ridge-adjacency witnesses.
- `Papers.arxiv_2506_19076.inner_ridgeUnitDir_canonicalAnchor_zero_one`,
  `Papers.arxiv_2506_19076.ridgeReflector_canonicalAnchor_zero`,
  `Papers.arxiv_2506_19076.ridgeReflector_canonicalAnchor_one`,
  `Papers.arxiv_2506_19076.ridgeReflector_canonicalCyclic_zero`:
  orthogonality of consecutive anchor ridges and explicit $2 \times 2$ reflector matrices.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 2.1 (lines 281–295, bounded non-degenerate interior anchor cell $A$ and cyclic ring of
  $k$ finite neighbor cells $B_1, \dots, B_k$ sharing finite ridges) and Section 4, Table 2
  (`\label{tab:tab2}`, lines 359 and 428–452, anchor-selection criteria: bounded cell, at least two
  non-parallel finite ridges, strictly interior to the convex hull, balanced aspect ratio, and
  degree $k = 4$):
  `Papers.arxiv_2506_19076.planarPt`,
  `Papers.arxiv_2506_19076.dist_sq_planarPt`,
  `Papers.arxiv_2506_19076.canonicalAnchor`,
  `Papers.arxiv_2506_19076.canonicalNeighbor`,
  `Papers.arxiv_2506_19076.canonicalOuter`,
  `Papers.arxiv_2506_19076.canonical13Sites`,
  `Papers.arxiv_2506_19076.card_canonical13Sites`,
  `Papers.arxiv_2506_19076.voronoiCell_canonicalAnchor_eq_square`,
  `Papers.arxiv_2506_19076.isBounded_voronoiCell_canonicalAnchor`,
  `Papers.arxiv_2506_19076.nonempty_interior_voronoiCell_canonicalAnchor`,
  `Papers.arxiv_2506_19076.voronoiCell_canonicalAnchor_subset_interior_convexHull`,
  `Papers.arxiv_2506_19076.isBounded_voronoiCell_canonicalNeighbor`,
  `Papers.arxiv_2506_19076.canonicalCorner`,
  `Papers.arxiv_2506_19076.canonicalOuterVertex`,
  `Papers.arxiv_2506_19076.canonicalAnchorRidgeP`,
  `Papers.arxiv_2506_19076.canonicalAnchorRidgeQ`,
  `Papers.arxiv_2506_19076.canonicalCyclicRidgeP`,
  `Papers.arxiv_2506_19076.canonicalCyclicRidgeQ`,
  `Papers.arxiv_2506_19076.canonicalAnchorRidge_mem_voronoiCell`,
  `Papers.arxiv_2506_19076.canonicalCyclicRidge_mem_voronoiCell`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_canonicalAnchor_neighbor`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_canonicalNeighbor_cyclic`,
  `Papers.arxiv_2506_19076.inner_ridgeUnitDir_canonicalAnchor_zero_one`,
  `Papers.arxiv_2506_19076.ridgeReflector_canonicalAnchor_zero`,
  `Papers.arxiv_2506_19076.ridgeReflector_canonicalAnchor_one`,
  `Papers.arxiv_2506_19076.ridgeReflector_canonicalCyclic_zero`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_19076

/-! ### Planar Point Constructor API -/

/-- The point $(x, y)$ in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional equality for `planarPt`. -/
lemma planarPt_def (x y : ℝ) : planarPt x y = WithLp.toLp 2 ![x, y] := by
  rfl

@[simp, grind =]
lemma planarPt_apply_zero (x y : ℝ) : (planarPt x y).ofLp 0 = x := by
  rfl

@[simp, grind =]
lemma planarPt_apply_one (x y : ℝ) : (planarPt x y).ofLp 1 = y := by
  rfl

/-- Coordinate extensionality for `planarPt`. -/
lemma planarPt_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarPt x₁ y₁ = planarPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_fun (congrArg WithLp.ofLp h) 0,
      by simpa using congr_fun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
lemma planarPt_zero : planarPt 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

private lemma dist_sq_eq_ofLp (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Squared Euclidean distance between two planar points constructed by `planarPt`. -/
theorem dist_sq_planarPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPt x₁ y₁) (planarPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_sq_eq_ofLp, planarPt_apply_zero, planarPt_apply_zero, planarPt_apply_one,
    planarPt_apply_one]

private lemma dist_le_dist_iff_sq {p a b : EuclideanSpace ℝ (Fin 2)} :
    dist p a ≤ dist p b ↔ dist p a ^ 2 ≤ dist p b ^ 2 :=
  ⟨fun h ↦ by nlinarith [dist_nonneg (x := p) (y := a), dist_nonneg (x := p) (y := b)],
   fun h ↦ by nlinarith [dist_nonneg (x := p) (y := a), dist_nonneg (x := p) (y := b)]⟩

/-! ### Canonical 13-Site Planar Voronoi Tessellation -/

/-- The central anchor generator $(0, 0)$ of the canonical 13-site planar Voronoi configuration. -/
def canonicalAnchor : EuclideanSpace ℝ (Fin 2) :=
  planarPt 0 0

/-- Definitional equality for `canonicalAnchor`. -/
lemma canonicalAnchor_def : canonicalAnchor = planarPt 0 0 := by
  rfl

/-- The four cyclic neighbor generators of `canonicalAnchor` at $(2, 0)$, $(0, 2)$, $(-2, 0)$,
and $(0, -2)$. -/
def canonicalNeighbor : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPt 2 0
  | 1 => planarPt 0 2
  | 2 => planarPt (-2) 0
  | 3 => planarPt 0 (-2)

/-- Definitional equality for `canonicalNeighbor` at index `0`. -/
@[simp, grind =]
lemma canonicalNeighbor_zero : canonicalNeighbor 0 = planarPt 2 0 := by rfl

/-- Definitional equality for `canonicalNeighbor` at index `1`. -/
@[simp, grind =]
lemma canonicalNeighbor_one : canonicalNeighbor 1 = planarPt 0 2 := by rfl

/-- Definitional equality for `canonicalNeighbor` at index `2`. -/
@[simp, grind =]
lemma canonicalNeighbor_two : canonicalNeighbor 2 = planarPt (-2) 0 := by rfl

/-- Definitional equality for `canonicalNeighbor` at index `3`. -/
@[simp, grind =]
lemma canonicalNeighbor_three : canonicalNeighbor 3 = planarPt 0 (-2) := by rfl

/-- The eight outer generators of the canonical 13-site configuration bounding all four cyclic
neighbor cells. -/
def canonicalOuter : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPt 6 0
  | 1 => planarPt 4 4
  | 2 => planarPt 0 6
  | 3 => planarPt (-4) 4
  | 4 => planarPt (-6) 0
  | 5 => planarPt (-4) (-4)
  | 6 => planarPt 0 (-6)
  | 7 => planarPt 4 (-4)

/-- Definitional equality for `canonicalOuter` at index `0`. -/
@[simp, grind =]
lemma canonicalOuter_zero : canonicalOuter 0 = planarPt 6 0 := by rfl

/-- Definitional equality for `canonicalOuter` at index `1`. -/
@[simp, grind =]
lemma canonicalOuter_one : canonicalOuter 1 = planarPt 4 4 := by rfl

/-- Definitional equality for `canonicalOuter` at index `2`. -/
@[simp, grind =]
lemma canonicalOuter_two : canonicalOuter 2 = planarPt 0 6 := by rfl

/-- Definitional equality for `canonicalOuter` at index `3`. -/
@[simp, grind =]
lemma canonicalOuter_three : canonicalOuter 3 = planarPt (-4) 4 := by rfl

/-- Definitional equality for `canonicalOuter` at index `4`. -/
@[simp, grind =]
lemma canonicalOuter_four : canonicalOuter 4 = planarPt (-6) 0 := by rfl

/-- Definitional equality for `canonicalOuter` at index `5`. -/
@[simp, grind =]
lemma canonicalOuter_five : canonicalOuter 5 = planarPt (-4) (-4) := by rfl

/-- Definitional equality for `canonicalOuter` at index `6`. -/
@[simp, grind =]
lemma canonicalOuter_six : canonicalOuter 6 = planarPt 0 (-6) := by rfl

/-- Definitional equality for `canonicalOuter` at index `7`. -/
@[simp, grind =]
lemma canonicalOuter_seven : canonicalOuter 7 = planarPt 4 (-4) := by rfl

/-- The canonical 13-site planar Voronoi configuration consisting of `canonicalAnchor`, the four
neighbors `canonicalNeighbor`, and the eight outer sites `canonicalOuter`. -/
noncomputable def canonical13Sites : Finset (EuclideanSpace ℝ (Fin 2)) :=
  insert canonicalAnchor
    (Finset.univ.image canonicalNeighbor ∪ Finset.univ.image canonicalOuter)

/-- Definitional equality for `canonical13Sites`. -/
lemma canonical13Sites_def :
    canonical13Sites =
      insert canonicalAnchor
        (Finset.univ.image canonicalNeighbor ∪ Finset.univ.image canonicalOuter) := by
  rfl

/-- Membership characterization for `canonical13Sites`. -/
@[simp, grind =]
lemma mem_canonical13Sites_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ canonical13Sites ↔
      x = canonicalAnchor ∨ (∃ j : Fin 4, canonicalNeighbor j = x) ∨
        ∃ k : Fin 8, canonicalOuter k = x := by
  simp [canonical13Sites]

/-- The anchor site belongs to `canonical13Sites`. -/
lemma canonicalAnchor_mem_canonical13Sites : canonicalAnchor ∈ canonical13Sites := by
  simp

/-- Every cyclic neighbor site belongs to `canonical13Sites`. -/
lemma canonicalNeighbor_mem_canonical13Sites (j : Fin 4) :
    canonicalNeighbor j ∈ canonical13Sites := by
  simp

/-- Every outer bounding site belongs to `canonical13Sites`. -/
lemma canonicalOuter_mem_canonical13Sites (k : Fin 8) :
    canonicalOuter k ∈ canonical13Sites := by
  simp

/-- The anchor generator is distinct from each of its four cyclic neighbor generators. -/
theorem canonicalAnchor_ne_canonicalNeighbor (j : Fin 4) :
    canonicalAnchor ≠ canonicalNeighbor j := by
  rw [canonicalAnchor_def]
  intro h
  fin_cases j <;>
    (simp only [canonicalNeighbor, planarPt_ext_iff] at h; norm_num at h)

/-- The four cyclic neighbor generators are pairwise distinct. -/
theorem canonicalNeighbor_injective : Function.Injective canonicalNeighbor := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; simp only [canonicalNeighbor, planarPt_ext_iff] at hij; norm_num at hij)

private lemma canonicalOuter_injective : Function.Injective canonicalOuter := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; simp only [canonicalOuter, planarPt_ext_iff] at hij; norm_num at hij)

/-- Each cyclic neighbor generator is distinct from the next cyclic neighbor generator. -/
theorem canonicalNeighbor_ne_cyclic (j : Fin 4) :
    canonicalNeighbor ⟨(j.val + 1) % 4, by omega⟩ ≠ canonicalNeighbor j := by
  intro h
  have hj := canonicalNeighbor_injective h
  fin_cases j <;> simp at hj

/-- The finite set `canonical13Sites` contains exactly 13 distinct planar sites. -/
theorem card_canonical13Sites : canonical13Sites.card = 13 := by
  classical
  have hdisj : Disjoint (Finset.univ.image canonicalNeighbor)
      (Finset.univ.image canonicalOuter) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxN hxO
    rcases Finset.mem_image.mp hxN with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hxO with ⟨k, _, heq⟩
    fin_cases j <;> fin_cases k <;>
      (simp only [canonicalNeighbor, canonicalOuter, planarPt_ext_iff] at heq; norm_num at heq)
  have hnotMem : canonicalAnchor ∉
      Finset.univ.image canonicalNeighbor ∪ Finset.univ.image canonicalOuter := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact canonicalAnchor_ne_canonicalNeighbor j hj.symm
    · rintro ⟨k, hk⟩
      rw [canonicalAnchor_def] at hk
      fin_cases k <;>
        (simp only [canonicalOuter, planarPt_ext_iff] at hk; norm_num at hk)
  rw [canonical13Sites_def, Finset.card_insert_of_notMem hnotMem,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ canonicalNeighbor_injective,
    Finset.card_image_of_injective _ canonicalOuter_injective]
  norm_num

/-! ### Exact Anchor Square Cell, Interiority, and Neighbor Boundedness -/

/-- In the canonical 13-site configuration, the closed Voronoi cell of `canonicalAnchor` is the
exact unit coordinate square $[-1, 1] \times [-1, 1]$. -/
theorem voronoiCell_canonicalAnchor_eq_square :
    Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor =
      {p | -1 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 ∧ -1 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1} := by
  ext p
  rw [Metric.mem_voronoiCell_iff]
  constructor
  · intro hp
    have h0 := dist_le_dist_iff_sq.mp
      (hp (canonicalNeighbor 0) (canonicalNeighbor_mem_canonical13Sites 0))
    have h1 := dist_le_dist_iff_sq.mp
      (hp (canonicalNeighbor 1) (canonicalNeighbor_mem_canonical13Sites 1))
    have h2 := dist_le_dist_iff_sq.mp
      (hp (canonicalNeighbor 2) (canonicalNeighbor_mem_canonical13Sites 2))
    have h3 := dist_le_dist_iff_sq.mp
      (hp (canonicalNeighbor 3) (canonicalNeighbor_mem_canonical13Sites 3))
    simp only [dist_sq_eq_ofLp, canonicalAnchor_def, canonicalNeighbor_zero,
      canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
      planarPt_apply_zero, planarPt_apply_one] at h0 h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ z hz
    rw [dist_le_dist_iff_sq]
    rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with
      rfl | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact le_rfl
    · fin_cases j <;>
        (simp only [Fin.isValue, dist_sq_eq_ofLp, canonicalAnchor_def, canonicalNeighbor,
          planarPt_apply_zero, planarPt_apply_one]; nlinarith)
    · fin_cases k <;>
        (simp only [Fin.isValue, dist_sq_eq_ofLp, canonicalAnchor_def, canonicalOuter,
          planarPt_apply_zero, planarPt_apply_one]; nlinarith)

/-- The closed Voronoi cell of `canonicalAnchor` in `canonical13Sites` is bounded. -/
theorem isBounded_voronoiCell_canonicalAnchor :
    Bornology.IsBounded
      (Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2, fun p hp ↦ ?_⟩
  rw [voronoiCell_canonicalAnchor_eq_square] at hp
  rcases hp with ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
  rw [Metric.mem_closedBall, ← planarPt_zero]
  have hsq : dist p (planarPt 0 0) ^ 2 ≤ 2 ^ 2 := by
    rw [dist_sq_eq_ofLp, planarPt_apply_zero, planarPt_apply_one]
    nlinarith
  nlinarith [dist_nonneg (x := p) (y := planarPt 0 0)]

private lemma isOpen_openBox (r : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) |
      -r < p.ofLp 0 ∧ p.ofLp 0 < r ∧ -r < p.ofLp 1 ∧ p.ofLp 1 < r} := by
  have hcont0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) :=
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous_of_finiteDimensional
  have hcont1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous_of_finiteDimensional
  exact (isOpen_lt continuous_const hcont0).inter <|
    (isOpen_lt hcont0 continuous_const).inter <|
      (isOpen_lt continuous_const hcont1).inter (isOpen_lt hcont1 continuous_const)

/-- The closed Voronoi cell of `canonicalAnchor` in `canonical13Sites` has nonempty topological
interior. -/
theorem nonempty_interior_voronoiCell_canonicalAnchor :
    (interior
      (Metric.voronoiCell
        (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor)).Nonempty := by
  refine ⟨canonicalAnchor, mem_interior.mpr ?_⟩
  refine ⟨{p | -1 < p.ofLp 0 ∧ p.ofLp 0 < 1 ∧ -1 < p.ofLp 1 ∧ p.ofLp 1 < 1}, ?_,
    isOpen_openBox 1, ?_⟩
  · intro p ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
    rw [voronoiCell_canonicalAnchor_eq_square]
    exact ⟨hx_lo.le, hx_hi.le, hy_lo.le, hy_hi.le⟩
  · simp [canonicalAnchor]

/-- The anchor Voronoi cell in `canonical13Sites` lies strictly inside the topological interior of
the convex hull of `canonical13Sites`. -/
theorem voronoiCell_canonicalAnchor_subset_interior_convexHull :
    Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor ⊆
      interior (convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hbox_sub :
      {p : EuclideanSpace ℝ (Fin 2) |
        -4 < p.ofLp 0 ∧ p.ofLp 0 < 4 ∧ -4 < p.ofLp 1 ∧ p.ofLp 1 < 4} ⊆
      convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
    set tx : ℝ := (p.ofLp 0 + 4) / 8
    set ty : ℝ := (p.ofLp 1 + 4) / 8
    have htx0 : 0 ≤ tx := by dsimp [tx]; linarith
    have htx1 : 0 ≤ 1 - tx := by dsimp [tx]; linarith
    have hty0 : 0 ≤ ty := by dsimp [ty]; linarith
    have hty1 : 0 ≤ 1 - ty := by dsimp [ty]; linarith
    have hconv := convex_convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
    have hc1 : canonicalOuter 1 ∈
        convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (canonicalOuter_mem_canonical13Sites 1)
    have hc3 : canonicalOuter 3 ∈
        convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (canonicalOuter_mem_canonical13Sites 3)
    have hc5 : canonicalOuter 5 ∈
        convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (canonicalOuter_mem_canonical13Sites 5)
    have hc7 : canonicalOuter 7 ∈
        convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (canonicalOuter_mem_canonical13Sites 7)
    have htop : (1 - tx) • canonicalOuter 3 + tx • canonicalOuter 1 ∈
        convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
      hconv hc3 hc1 htx1 htx0 (by ring)
    have hbot : (1 - tx) • canonicalOuter 5 + tx • canonicalOuter 7 ∈
        convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
      hconv hc5 hc7 htx1 htx0 (by ring)
    have hp_comb :
        (1 - ty) • ((1 - tx) • canonicalOuter 5 + tx • canonicalOuter 7) +
          ty • ((1 - tx) • canonicalOuter 3 + tx • canonicalOuter 1) = p := by
      ext i
      fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          canonicalOuter_one, canonicalOuter_three, canonicalOuter_five, canonicalOuter_seven,
          planarPt_apply_zero, planarPt_apply_one, tx, ty] <;>
        ring
    rw [← hp_comb]
    exact hconv hbot htop hty1 hty0 (by ring)
  have hopen_sub :
      {p : EuclideanSpace ℝ (Fin 2) |
        -4 < p.ofLp 0 ∧ p.ofLp 0 < 4 ∧ -4 < p.ofLp 1 ∧ p.ofLp 1 < 4} ⊆
      interior (convexHull ℝ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))) :=
    interior_maximal hbox_sub (isOpen_openBox 4)
  intro p hp
  rw [voronoiCell_canonicalAnchor_eq_square] at hp
  rcases hp with ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
  exact hopen_sub ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- All four cyclic neighbor Voronoi cells in `canonical13Sites` are bounded. -/
theorem isBounded_voronoiCell_canonicalNeighbor (j : Fin 4) :
    Bornology.IsBounded
      (Metric.voronoiCell
        (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨5, fun p hp ↦ ?_⟩
  rw [Metric.mem_voronoiCell_iff] at hp
  rw [Metric.mem_closedBall, ← planarPt_zero]
  have hsq : dist p (planarPt 0 0) ^ 2 ≤ 5 ^ 2 := by
    fin_cases j
    · have ha := dist_le_dist_iff_sq.mp (hp canonicalAnchor canonicalAnchor_mem_canonical13Sites)
      have ho0 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 0) (canonicalOuter_mem_canonical13Sites 0))
      have ho1 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 1) (canonicalOuter_mem_canonical13Sites 1))
      have ho7 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 7) (canonicalOuter_mem_canonical13Sites 7))
      simp only [Fin.isValue, Fin.zero_eta, dist_sq_eq_ofLp, canonicalAnchor_def,
        canonicalNeighbor_zero, canonicalOuter_zero, canonicalOuter_one, canonicalOuter_seven,
        planarPt_apply_zero, planarPt_apply_one] at ha ho0 ho1 ho7 ⊢
      nlinarith
    · have ha := dist_le_dist_iff_sq.mp (hp canonicalAnchor canonicalAnchor_mem_canonical13Sites)
      have ho1 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 1) (canonicalOuter_mem_canonical13Sites 1))
      have ho2 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 2) (canonicalOuter_mem_canonical13Sites 2))
      have ho3 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 3) (canonicalOuter_mem_canonical13Sites 3))
      simp only [Fin.isValue, Fin.mk_one, dist_sq_eq_ofLp, canonicalAnchor_def,
        canonicalNeighbor_one, canonicalOuter_one, canonicalOuter_two, canonicalOuter_three,
        planarPt_apply_zero, planarPt_apply_one] at ha ho1 ho2 ho3 ⊢
      nlinarith
    · have ha := dist_le_dist_iff_sq.mp (hp canonicalAnchor canonicalAnchor_mem_canonical13Sites)
      have ho3 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 3) (canonicalOuter_mem_canonical13Sites 3))
      have ho4 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 4) (canonicalOuter_mem_canonical13Sites 4))
      have ho5 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 5) (canonicalOuter_mem_canonical13Sites 5))
      simp only [Fin.isValue, dist_sq_eq_ofLp, canonicalAnchor_def,
        canonicalNeighbor, canonicalOuter_three, canonicalOuter_four, canonicalOuter_five,
        planarPt_apply_zero, planarPt_apply_one] at ha ho3 ho4 ho5 ⊢
      nlinarith
    · have ha := dist_le_dist_iff_sq.mp (hp canonicalAnchor canonicalAnchor_mem_canonical13Sites)
      have ho5 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 5) (canonicalOuter_mem_canonical13Sites 5))
      have ho6 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 6) (canonicalOuter_mem_canonical13Sites 6))
      have ho7 := dist_le_dist_iff_sq.mp
        (hp (canonicalOuter 7) (canonicalOuter_mem_canonical13Sites 7))
      simp only [Fin.isValue, dist_sq_eq_ofLp, canonicalAnchor_def,
        canonicalNeighbor, canonicalOuter_five, canonicalOuter_six, canonicalOuter_seven,
        planarPt_apply_zero, planarPt_apply_one] at ha ho5 ho6 ho7 ⊢
      nlinarith
  nlinarith [dist_nonneg (x := p) (y := planarPt 0 0)]

/-! ### True Voronoi Vertices, All 8 Ridge Endpoint Pairs, and Reflector Matrices -/

/-- The four inner Voronoi vertices $(1, -1)$, $(1, 1)$, $(-1, 1)$, and $(-1, -1)$ of the anchor
square cell. -/
def canonicalCorner : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPt 1 (-1)
  | 1 => planarPt 1 1
  | 2 => planarPt (-1) 1
  | 3 => planarPt (-1) (-1)

/-- Definitional equality for `canonicalCorner` at index `0`. -/
@[simp, grind =]
lemma canonicalCorner_zero : canonicalCorner 0 = planarPt 1 (-1) := by rfl

/-- Definitional equality for `canonicalCorner` at index `1`. -/
@[simp, grind =]
lemma canonicalCorner_one : canonicalCorner 1 = planarPt 1 1 := by rfl

/-- Definitional equality for `canonicalCorner` at index `2`. -/
@[simp, grind =]
lemma canonicalCorner_two : canonicalCorner 2 = planarPt (-1) 1 := by rfl

/-- Definitional equality for `canonicalCorner` at index `3`. -/
@[simp, grind =]
lemma canonicalCorner_three : canonicalCorner 3 = planarPt (-1) (-1) := by rfl

/-- The four outer 3-site Voronoi vertices $(7/3, 7/3)$, $(-7/3, 7/3)$, $(-7/3, -7/3)$, and
$(7/3, -7/3)$ terminating the cyclic ridges between consecutive neighbor cells. -/
noncomputable def canonicalOuterVertex : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPt (7 / 3) (7 / 3)
  | 1 => planarPt (-7 / 3) (7 / 3)
  | 2 => planarPt (-7 / 3) (-7 / 3)
  | 3 => planarPt (7 / 3) (-7 / 3)

/-- Definitional equality for `canonicalOuterVertex` at index `0`. -/
@[simp, grind =]
lemma canonicalOuterVertex_zero : canonicalOuterVertex 0 = planarPt (7 / 3) (7 / 3) := by rfl

/-- Definitional equality for `canonicalOuterVertex` at index `1`. -/
@[simp, grind =]
lemma canonicalOuterVertex_one : canonicalOuterVertex 1 = planarPt (-7 / 3) (7 / 3) := by rfl

/-- Definitional equality for `canonicalOuterVertex` at index `2`. -/
@[simp, grind =]
lemma canonicalOuterVertex_two : canonicalOuterVertex 2 = planarPt (-7 / 3) (-7 / 3) := by rfl

/-- Definitional equality for `canonicalOuterVertex` at index `3`. -/
@[simp, grind =]
lemma canonicalOuterVertex_three : canonicalOuterVertex 3 = planarPt (7 / 3) (-7 / 3) := by rfl

/-- First endpoint of the $j$-th anchor-neighbor Voronoi ridge. -/
def canonicalAnchorRidgeP (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  canonicalCorner j

/-- Definitional equality for `canonicalAnchorRidgeP`. -/
lemma canonicalAnchorRidgeP_def (j : Fin 4) : canonicalAnchorRidgeP j = canonicalCorner j := by
  rfl

/-- Second endpoint of the $j$-th anchor-neighbor Voronoi ridge. -/
def canonicalAnchorRidgeQ (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  canonicalCorner ⟨(j.val + 1) % 4, by omega⟩

/-- Definitional equality for `canonicalAnchorRidgeQ`. -/
lemma canonicalAnchorRidgeQ_def (j : Fin 4) :
    canonicalAnchorRidgeQ j = canonicalCorner ⟨(j.val + 1) % 4, by omega⟩ := by
  rfl

/-- First (inner) endpoint of the $j$-th cyclic neighbor-neighbor Voronoi ridge. -/
def canonicalCyclicRidgeP (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  canonicalCorner ⟨(j.val + 1) % 4, by omega⟩

/-- Definitional equality for `canonicalCyclicRidgeP`. -/
lemma canonicalCyclicRidgeP_def (j : Fin 4) :
    canonicalCyclicRidgeP j = canonicalCorner ⟨(j.val + 1) % 4, by omega⟩ := by
  rfl

/-- Second (outer) endpoint of the $j$-th cyclic neighbor-neighbor Voronoi ridge. -/
noncomputable def canonicalCyclicRidgeQ (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  canonicalOuterVertex j

/-- Definitional equality for `canonicalCyclicRidgeQ`. -/
lemma canonicalCyclicRidgeQ_def (j : Fin 4) :
    canonicalCyclicRidgeQ j = canonicalOuterVertex j := by
  rfl

/-- Every anchor-neighbor ridge has distinct endpoints. -/
theorem canonicalAnchorRidgeP_ne_Q (j : Fin 4) :
    canonicalAnchorRidgeP j ≠ canonicalAnchorRidgeQ j := by
  fin_cases j <;> simp [canonicalAnchorRidgeP, canonicalAnchorRidgeQ, planarPt_ext_iff] <;>
    norm_num

/-- Every cyclic neighbor-neighbor ridge has distinct endpoints. -/
theorem canonicalCyclicRidgeP_ne_Q (j : Fin 4) :
    canonicalCyclicRidgeP j ≠ canonicalCyclicRidgeQ j := by
  fin_cases j <;> simp [canonicalCyclicRidgeP, canonicalCyclicRidgeQ, planarPt_ext_iff] <;>
    norm_num

private lemma mem_voronoiCell_canonical13Sites_iff_coords (p g : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) g ↔
      let r2 := (p.ofLp 0 - g.ofLp 0) ^ 2 + (p.ofLp 1 - g.ofLp 1) ^ 2
      r2 ≤ p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 ∧
      r2 ≤ (p.ofLp 0 - 2) ^ 2 + p.ofLp 1 ^ 2 ∧
      r2 ≤ p.ofLp 0 ^ 2 + (p.ofLp 1 - 2) ^ 2 ∧
      r2 ≤ (p.ofLp 0 + 2) ^ 2 + p.ofLp 1 ^ 2 ∧
      r2 ≤ p.ofLp 0 ^ 2 + (p.ofLp 1 + 2) ^ 2 ∧
      r2 ≤ (p.ofLp 0 - 6) ^ 2 + p.ofLp 1 ^ 2 ∧
      r2 ≤ (p.ofLp 0 - 4) ^ 2 + (p.ofLp 1 - 4) ^ 2 ∧
      r2 ≤ p.ofLp 0 ^ 2 + (p.ofLp 1 - 6) ^ 2 ∧
      r2 ≤ (p.ofLp 0 + 4) ^ 2 + (p.ofLp 1 - 4) ^ 2 ∧
      r2 ≤ (p.ofLp 0 + 6) ^ 2 + p.ofLp 1 ^ 2 ∧
      r2 ≤ (p.ofLp 0 + 4) ^ 2 + (p.ofLp 1 + 4) ^ 2 ∧
      r2 ≤ p.ofLp 0 ^ 2 + (p.ofLp 1 + 6) ^ 2 ∧
      r2 ≤ (p.ofLp 0 - 4) ^ 2 + (p.ofLp 1 + 4) ^ 2 := by
  dsimp only
  rw [Metric.mem_voronoiCell_iff]
  constructor
  · intro h
    have hA := dist_le_dist_iff_sq.mp (h canonicalAnchor canonicalAnchor_mem_canonical13Sites)
    have hN0 := dist_le_dist_iff_sq.mp
      (h (canonicalNeighbor 0) (canonicalNeighbor_mem_canonical13Sites 0))
    have hN1 := dist_le_dist_iff_sq.mp
      (h (canonicalNeighbor 1) (canonicalNeighbor_mem_canonical13Sites 1))
    have hN2 := dist_le_dist_iff_sq.mp
      (h (canonicalNeighbor 2) (canonicalNeighbor_mem_canonical13Sites 2))
    have hN3 := dist_le_dist_iff_sq.mp
      (h (canonicalNeighbor 3) (canonicalNeighbor_mem_canonical13Sites 3))
    have hO0 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 0) (canonicalOuter_mem_canonical13Sites 0))
    have hO1 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 1) (canonicalOuter_mem_canonical13Sites 1))
    have hO2 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 2) (canonicalOuter_mem_canonical13Sites 2))
    have hO3 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 3) (canonicalOuter_mem_canonical13Sites 3))
    have hO4 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 4) (canonicalOuter_mem_canonical13Sites 4))
    have hO5 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 5) (canonicalOuter_mem_canonical13Sites 5))
    have hO6 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 6) (canonicalOuter_mem_canonical13Sites 6))
    have hO7 := dist_le_dist_iff_sq.mp
      (h (canonicalOuter 7) (canonicalOuter_mem_canonical13Sites 7))
    simp only [dist_sq_eq_ofLp, canonicalAnchor_def, canonicalNeighbor_zero,
      canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
      canonicalOuter_zero, canonicalOuter_one, canonicalOuter_two, canonicalOuter_three,
      canonicalOuter_four, canonicalOuter_five, canonicalOuter_six, canonicalOuter_seven,
      planarPt_apply_zero, planarPt_apply_one] at hA hN0 hN1 hN2 hN3 hO0 hO1 hO2 hO3 hO4 hO5 hO6 hO7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hA, hN0, hN1, hN2, hN3, hO0, hO1, hO2, hO3, hO4, hO5, hO6, hO7⟩ z hz
    rw [dist_le_dist_iff_sq]
    rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with rfl | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · simp only [dist_sq_eq_ofLp, canonicalAnchor_def, planarPt_apply_zero, planarPt_apply_one]
      linarith
    · fin_cases j <;>
        (simp only [dist_sq_eq_ofLp, canonicalNeighbor, planarPt_apply_zero, planarPt_apply_one];
          linarith)
    · fin_cases k <;>
        (simp only [dist_sq_eq_ofLp, canonicalOuter, planarPt_apply_zero, planarPt_apply_one];
          linarith)

private lemma canonicalCorner_mem_anchor_voronoiCell (j : Fin 4) :
    canonicalCorner j ∈
      Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor := by
  rw [voronoiCell_canonicalAnchor_eq_square]
  fin_cases j <;> simp

private lemma canonicalCorner_mem_neighbor_voronoiCell_left (j : Fin 4) :
    canonicalCorner j ∈
      Metric.voronoiCell
        (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j) := by
  rw [mem_voronoiCell_canonical13Sites_iff_coords]
  fin_cases j <;> norm_num [canonicalCorner, canonicalNeighbor]

private lemma canonicalCorner_mem_neighbor_voronoiCell_right (j : Fin 4) :
    canonicalCorner ⟨(j.val + 1) % 4, by omega⟩ ∈
      Metric.voronoiCell
        (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j) := by
  rw [mem_voronoiCell_canonical13Sites_iff_coords]
  fin_cases j <;> norm_num [canonicalCorner, canonicalNeighbor]

private lemma canonicalOuterVertex_mem_neighbor_voronoiCell_left (j : Fin 4) :
    canonicalOuterVertex j ∈
      Metric.voronoiCell
        (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j) := by
  rw [mem_voronoiCell_canonical13Sites_iff_coords]
  fin_cases j <;> norm_num [canonicalOuterVertex, canonicalNeighbor]

private lemma canonicalOuterVertex_mem_neighbor_voronoiCell_right (j : Fin 4) :
    canonicalOuterVertex j ∈
      Metric.voronoiCell
        (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
        (canonicalNeighbor ⟨(j.val + 1) % 4, by omega⟩) := by
  rw [mem_voronoiCell_canonical13Sites_iff_coords]
  fin_cases j <;> norm_num [canonicalOuterVertex, canonicalNeighbor]

/-- Both endpoints `canonicalAnchorRidgeP j` and `canonicalAnchorRidgeQ j` belong to the shared
Voronoi boundary of `canonicalAnchor` and `canonicalNeighbor j`. -/
theorem canonicalAnchorRidge_mem_voronoiCell (j : Fin 4) :
    canonicalAnchorRidgeP j ∈
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor ∩
          Metric.voronoiCell
            (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j) ∧
      canonicalAnchorRidgeQ j ∈
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor ∩
          Metric.voronoiCell
            (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j) := by
  refine ⟨⟨canonicalCorner_mem_anchor_voronoiCell j,
      canonicalCorner_mem_neighbor_voronoiCell_left j⟩,
    ⟨canonicalCorner_mem_anchor_voronoiCell ⟨(j.val + 1) % 4, by omega⟩,
      canonicalCorner_mem_neighbor_voronoiCell_right j⟩⟩

/-- Both endpoints `canonicalCyclicRidgeP j` and `canonicalCyclicRidgeQ j` belong to the shared
Voronoi boundary of consecutive neighbors `canonicalNeighbor j` and
`canonicalNeighbor ((j + 1) mod 4)`. -/
theorem canonicalCyclicRidge_mem_voronoiCell (j : Fin 4) :
    canonicalCyclicRidgeP j ∈
        Metric.voronoiCell
            (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j) ∩
          Metric.voronoiCell
            (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
            (canonicalNeighbor ⟨(j.val + 1) % 4, by omega⟩) ∧
      canonicalCyclicRidgeQ j ∈
        Metric.voronoiCell
            (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) (canonicalNeighbor j) ∩
          Metric.voronoiCell
            (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
            (canonicalNeighbor ⟨(j.val + 1) % 4, by omega⟩) := by
  refine ⟨⟨canonicalCorner_mem_neighbor_voronoiCell_right j,
      canonicalCorner_mem_neighbor_voronoiCell_left ⟨(j.val + 1) % 4, by omega⟩⟩,
    ⟨canonicalOuterVertex_mem_neighbor_voronoiCell_left j,
      canonicalOuterVertex_mem_neighbor_voronoiCell_right j⟩⟩

/-- `canonicalAnchor` is Voronoi ridge-adjacent to each of its four cyclic neighbors in
`canonical13Sites`. -/
theorem isVoronoiRidgeAdj_canonicalAnchor_neighbor (j : Fin 4) :
    IsVoronoiRidgeAdj (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
      canonicalAnchor (canonicalNeighbor j) := by
  obtain ⟨hp, hq⟩ := canonicalAnchorRidge_mem_voronoiCell j
  exact isVoronoiRidgeAdj_iff.mpr
    ⟨canonicalAnchor_mem_canonical13Sites, canonicalNeighbor_mem_canonical13Sites j,
      canonicalAnchor_ne_canonicalNeighbor j,
      canonicalAnchorRidgeP j, canonicalAnchorRidgeQ j, canonicalAnchorRidgeP_ne_Q j, hp, hq⟩

/-- Every cyclic neighbor `canonicalNeighbor j` is Voronoi ridge-adjacent to the next cyclic
neighbor `canonicalNeighbor ((j + 1) mod 4)` in `canonical13Sites`. -/
theorem isVoronoiRidgeAdj_canonicalNeighbor_cyclic (j : Fin 4) :
    IsVoronoiRidgeAdj (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
      (canonicalNeighbor j) (canonicalNeighbor ⟨(j.val + 1) % 4, by omega⟩) := by
  obtain ⟨hp, hq⟩ := canonicalCyclicRidge_mem_voronoiCell j
  exact isVoronoiRidgeAdj_iff.mpr
    ⟨canonicalNeighbor_mem_canonical13Sites j,
      canonicalNeighbor_mem_canonical13Sites ⟨(j.val + 1) % 4, by omega⟩,
      (canonicalNeighbor_ne_cyclic j).symm,
      canonicalCyclicRidgeP j, canonicalCyclicRidgeQ j, canonicalCyclicRidgeP_ne_Q j, hp, hq⟩

private lemma ridgeUnitDir_canonicalAnchor_zero :
    ridgeUnitDir (canonicalAnchorRidgeP 0) (canonicalAnchorRidgeQ 0) = planarPt 0 1 := by
  have hsub : canonicalAnchorRidgeQ 0 - canonicalAnchorRidgeP 0 = planarPt 0 2 := by
    ext i
    fin_cases i <;>
      norm_num [canonicalAnchorRidgeP_def, canonicalAnchorRidgeQ_def, canonicalCorner]
  have hnorm : ‖planarPt 0 2‖ = 2 := by
    rw [← dist_zero_right, ← planarPt_zero]
    have hsq := dist_sq_planarPt 0 2 0 0
    nlinarith [dist_nonneg (x := planarPt 0 2) (y := planarPt 0 0)]
  rw [ridgeUnitDir_def, hsub, hnorm]
  ext i
  fin_cases i <;> norm_num

private lemma ridgeUnitDir_canonicalAnchor_one :
    ridgeUnitDir (canonicalAnchorRidgeP 1) (canonicalAnchorRidgeQ 1) = planarPt (-1) 0 := by
  have hsub : canonicalAnchorRidgeQ 1 - canonicalAnchorRidgeP 1 = planarPt (-2) 0 := by
    ext i
    fin_cases i <;>
      norm_num [canonicalAnchorRidgeP_def, canonicalAnchorRidgeQ_def, canonicalCorner]
  have hnorm : ‖planarPt (-2) 0‖ = 2 := by
    rw [← dist_zero_right, ← planarPt_zero]
    have hsq := dist_sq_planarPt (-2) 0 0 0
    nlinarith [dist_nonneg (x := planarPt (-2) 0) (y := planarPt 0 0)]
  rw [ridgeUnitDir_def, hsub, hnorm]
  ext i
  fin_cases i <;> norm_num

private lemma ridgeUnitDir_canonicalCyclic_zero :
    ridgeUnitDir (canonicalCyclicRidgeP 0) (canonicalCyclicRidgeQ 0) =
      planarPt (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  have hsub : canonicalCyclicRidgeQ 0 - canonicalCyclicRidgeP 0 = planarPt (4 / 3) (4 / 3) := by
    ext i
    fin_cases i <;>
      (simp only [PiLp.sub_apply, Fin.zero_eta, Fin.mk_one, canonicalCyclicRidgeP_def,
        canonicalCyclicRidgeQ_def, canonicalOuterVertex_zero];
        change (7 : ℝ) / 3 - 1 = 4 / 3; norm_num)
  have hnorm : ‖planarPt (4 / 3) (4 / 3)‖ = 4 * Real.sqrt 2 / 3 := by
    rw [← dist_zero_right, ← planarPt_zero]
    have hsq : dist (planarPt (4 / 3) (4 / 3)) (planarPt 0 0) ^ 2 =
        (4 * Real.sqrt 2 / 3) ^ 2 := by
      rw [dist_sq_planarPt]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      linear_combination -(16 / 9 : ℝ) * h2
    have hpos : 0 ≤ 4 * Real.sqrt 2 / 3 := by positivity
    nlinarith [dist_nonneg (x := planarPt (4 / 3) (4 / 3)) (y := planarPt 0 0)]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  rw [ridgeUnitDir_def, hsub, hnorm]
  ext i
  fin_cases i
  · change (4 * Real.sqrt 2 / 3)⁻¹ * (4 / 3 : ℝ) = Real.sqrt 2 / 2
    field_simp [hsqrt_ne]
    linear_combination -h2
  · change (4 * Real.sqrt 2 / 3)⁻¹ * (4 / 3 : ℝ) = Real.sqrt 2 / 2
    field_simp [hsqrt_ne]
    linear_combination -h2

/-- The unit direction vectors of the first two anchor ridges in `canonical13Sites` are orthogonal
(and hence non-parallel). -/
theorem inner_ridgeUnitDir_canonicalAnchor_zero_one :
    inner ℝ (ridgeUnitDir (canonicalAnchorRidgeP 0) (canonicalAnchorRidgeQ 0))
      (ridgeUnitDir (canonicalAnchorRidgeP 1) (canonicalAnchorRidgeQ 1)) = 0 := by
  rw [ridgeUnitDir_canonicalAnchor_zero, ridgeUnitDir_canonicalAnchor_one, PiLp.inner_apply,
    Fin.sum_univ_two]
  norm_num

/-- Explicit $2 \times 2$ reflector matrix across the vertical anchor ridge
`[canonicalAnchorRidgeP 0, canonicalAnchorRidgeQ 0]`. -/
theorem ridgeReflector_canonicalAnchor_zero :
    ridgeReflector (ridgeUnitDir (canonicalAnchorRidgeP 0) (canonicalAnchorRidgeQ 0)) =
      Matrix.of ![![(-1 : ℝ), 0], ![0, 1]] := by
  rw [ridgeUnitDir_canonicalAnchor_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ridgeReflector_apply]

/-- Explicit $2 \times 2$ reflector matrix across the horizontal anchor ridge
`[canonicalAnchorRidgeP 1, canonicalAnchorRidgeQ 1]`. -/
theorem ridgeReflector_canonicalAnchor_one :
    ridgeReflector (ridgeUnitDir (canonicalAnchorRidgeP 1) (canonicalAnchorRidgeQ 1)) =
      Matrix.of ![![(1 : ℝ), 0], ![0, -1]] := by
  rw [ridgeUnitDir_canonicalAnchor_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ridgeReflector_apply]

/-- Explicit $2 \times 2$ reflector matrix across the diagonal cyclic ridge
`[canonicalCyclicRidgeP 0, canonicalCyclicRidgeQ 0]`. -/
theorem ridgeReflector_canonicalCyclic_zero :
    ridgeReflector (ridgeUnitDir (canonicalCyclicRidgeP 0) (canonicalCyclicRidgeQ 0)) =
      Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
  rw [ridgeUnitDir_canonicalCyclic_zero]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ridgeReflector_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      planarPt_apply_zero, planarPt_apply_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linear_combination (1 / 2 : ℝ) * h2

end Papers.arxiv_2506_19076

end

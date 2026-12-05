module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, "Assouad dimension of the Takagi
   function", arXiv:2502.01140, https://arxiv.org/abs/2502.01140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.Doubling
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension


/-!
# Euclidean Covering, Mesh, and Assouad Dimensions

This module develops the covering-dimension infrastructure used to study graphs of generalized
Takagi functions in Euclidean space $\mathbb{R}^d$:

1. A bi-Lipschitz bridge between $\mathbb{R}^2$ as `EuclideanSpace ℝ (Fin 2)` and the product
   metric space `ℝ × ℝ`, together with graph sets `funcGraph`, `unitGraph`, `funcGraphProd`, and
   `unitGraphProd`, showing equality of Hausdorff, lower box, upper box, and Assouad dimensions
   between Euclidean and product graphs.
2. The full dimension hierarchy $\dim_{\mathrm{H}}(F) \le \underline{\dim}_{\mathrm{B}}(F) \le
   \overline{\dim}_{\mathrm{B}}(F) \le \dim_{\mathrm{A}}(F)$ for bounded sets (and
   $\dim_{\mathrm{H}}(A) \le \dim_{\mathrm{A}}(A)$ for arbitrary sets), plus lower bounds $\ge 1$
   for the unit graph of any real function $f : \mathbb{R} \to \mathbb{R}$.
3. Equivalence of the open-cover Assouad dimension (`openAssouadDim`) with the closed-ball
   Assouad dimension (`Metric.assouadDim`).
4. Origin-anchored $\delta$-mesh coverings (`meshCube`, `closedCube`, `IsMeshCover`,
   `meshCoverNumber`) and equivalence of the base-$b$ mesh Assouad dimension (`meshAssouadDim`)
   with `Metric.assouadDim` on bounded subsets of $\mathbb{R}^d$ for $d \ge 1$ and $b \ge 2$.

## Main declarations

- `Papers.arxiv_2502_01140.euclideanPair`,
  `Papers.arxiv_2502_01140.euclideanFin2ToProd`,
  `Papers.arxiv_2502_01140.biLipschitzWith_euclideanFin2ToProd`: Euclidean/product graph bridge.
- `Papers.arxiv_2502_01140.funcGraph`, `Papers.arxiv_2502_01140.unitGraph`,
  `Papers.arxiv_2502_01140.funcGraphProd`, `Papers.arxiv_2502_01140.unitGraphProd`:
  Euclidean and product function graphs and dimension invariance theorems.
- `Papers.arxiv_2502_01140.dimH_le_assouadDim`,
  `Papers.arxiv_2502_01140.dim_hierarchy_of_isBounded`,
  `Papers.arxiv_2502_01140.one_le_dimH_unitGraph`,
  `Papers.arxiv_2502_01140.one_le_assouadDim_unitGraph`: dimension hierarchy and unit-graph
  lower bounds.
- `Papers.arxiv_2502_01140.IsOpenDeltaCover`, `Papers.arxiv_2502_01140.openCoverNumber`,
  `Papers.arxiv_2502_01140.openAssouadDim`,
  `Papers.arxiv_2502_01140.openAssouadDim_eq_assouadDim`: open-cover Assouad dimension.
- `Papers.arxiv_2502_01140.meshCube`, `Papers.arxiv_2502_01140.closedCube`,
  `Papers.arxiv_2502_01140.IsMeshCover`, `Papers.arxiv_2502_01140.meshCoverNumber`,
  `Papers.arxiv_2502_01140.meshAssouadDim`,
  `Papers.arxiv_2502_01140.meshAssouadDim_eq_assouadDim`,
  `Papers.arxiv_2502_01140.assouadDim_le_of_meshCover_bound`: $\delta$-mesh covering API and
  base-$b$ mesh equivalence.

## Source correspondence

- `Takagi-Assouad-0314.tex`: Section 1.2 (Assouad dimension via
  open $\delta$-covers and $\delta$-mesh covers, and `\label{eq:dim_H<B<F}`).

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2502_01140

/-- Coordinate distance in `EuclideanSpace ℝ (Fin d)` is bounded by the Euclidean distance. -/
private lemma abs_coord_sub_le_dist {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |y k - x k| ≤ dist y x := by
  rw [EuclideanSpace.dist_eq]
  calc
    |y k - x k| = Real.sqrt (dist (y k) (x k) ^ 2) := by
      rw [Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
    _ ≤ Real.sqrt (∑ j : Fin d, dist (y j) (x j) ^ 2) :=
        Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun j : Fin d ↦ dist (y j) (x j) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))

/-! ### Euclidean / Product Graph Bridge -/

section EuclideanProdBridge

/-- Embeds a pair `(x, y) : ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanPair (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- Definitional unfolding of `euclideanPair`. -/
theorem euclideanPair_def (x y : ℝ) :
    euclideanPair x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] :=
  rfl

/-- First coordinate of `euclideanPair x y`. -/
@[simp, grind =]
theorem euclideanPair_zero (x y : ℝ) : euclideanPair x y 0 = x :=
  rfl

/-- Second coordinate of `euclideanPair x y`. -/
@[simp, grind =]
theorem euclideanPair_one (x y : ℝ) : euclideanPair x y 1 = y :=
  rfl

/-- Equality characterization for `euclideanPair`. -/
@[simp, grind =]
theorem euclideanPair_eq_iff (x₁ y₁ x₂ y₂ : ℝ) :
    euclideanPair x₁ y₁ = euclideanPair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p ↦ p 0) h, by simpa using congrArg (fun p ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Reconstructs any `p : EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
@[simp]
theorem euclideanPair_coords (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanPair (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Euclidean distance formula between two `euclideanPair` points. -/
theorem dist_euclideanPair (x₁ y₁ x₂ y₂ : ℝ) :
    dist (euclideanPair x₁ y₁) (euclideanPair x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [euclideanPair_zero, euclideanPair_one, Real.dist_eq, sq_abs]

/-- Any Cartesian product of bounded subsets of `ℝ` embeds as a bounded subset of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_euclideanPair_prod {A B : Set ℝ} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) :
    Bornology.IsBounded {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ A ∧ p 1 ∈ B} := by
  rw [Metric.isBounded_iff] at hA hB ⊢
  rcases hA with ⟨DA, hDA⟩
  rcases hB with ⟨DB, hDB⟩
  refine ⟨Real.sqrt ((max DA 0) ^ 2 + (max DB 0) ^ 2), fun p hp q hq ↦ ?_⟩
  have hpq0 : dist (p 0) (q 0) ≤ max DA 0 := (hDA hp.1 hq.1).trans (le_max_left DA 0)
  have hpq1 : dist (p 1) (q 1) ≤ max DB 0 := (hDB hp.2 hq.2).trans (le_max_left DB 0)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  exact Real.sqrt_le_sqrt (add_le_add
    (sq_le_sq' (by linarith [dist_nonneg (x := p 0) (y := q 0)]) hpq0)
    (sq_le_sq' (by linarith [dist_nonneg (x := p 1) (y := q 1)]) hpq1))

/-- Coordinate projection from `EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ`. -/
def euclideanFin2ToProd (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (p 0, p 1)

/-- Definitional unfolding of `euclideanFin2ToProd`. -/
theorem euclideanFin2ToProd_def (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanFin2ToProd p = (p 0, p 1) :=
  rfl

/-- Applying `euclideanFin2ToProd` to `euclideanPair x y` yields `(x, y)`. -/
@[simp, grind =]
theorem euclideanFin2ToProd_euclideanPair (x y : ℝ) :
    euclideanFin2ToProd (euclideanPair x y) = (x, y) :=
  rfl

/-- `euclideanFin2ToProd` is bijective. -/
theorem bijective_euclideanFin2ToProd : Function.Bijective euclideanFin2ToProd := by
  refine ⟨fun p q h ↦ ?_, fun q ↦ ⟨euclideanPair q.1 q.2, rfl⟩⟩
  have h1 : p 0 = q 0 := congrArg Prod.fst h
  have h2 : p 1 = q 1 := congrArg Prod.snd h
  ext i
  fin_cases i <;> assumption

/-- `euclideanFin2ToProd` is `(√2, 1)`-bi-Lipschitz between the Euclidean `ℓ²` metric and the
product sup metric on `ℝ × ℝ`. -/
theorem biLipschitzWith_euclideanFin2ToProd :
    BiLipschitzWith (Real.toNNReal (Real.sqrt 2)) 1 euclideanFin2ToProd := by
  rw [biLipschitzWith_iff_dist]
  intro p q
  have hpq_dist : dist p q = Real.sqrt (dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hprod_dist : dist (euclideanFin2ToProd p) (euclideanFin2ToProd q) =
      max (dist (p 0) (q 0)) (dist (p 1) (q 1)) :=
    Prod.dist_eq
  have hm_nn : 0 ≤ max (dist (p 0) (q 0)) (dist (p 1) (q 1)) := le_max_of_le_left dist_nonneg
  constructor
  · rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), hpq_dist, hprod_dist]
    have hsq : dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2 ≤
        2 * max (dist (p 0) (q 0)) (dist (p 1) (q 1)) ^ 2 := by
      have ha : dist (p 0) (q 0) ^ 2 ≤ max (dist (p 0) (q 0)) (dist (p 1) (q 1)) ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := p 0) (y := q 0)]) (le_max_left _ _)
      have hb : dist (p 1) (q 1) ^ 2 ≤ max (dist (p 0) (q 0)) (dist (p 1) (q 1)) ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := p 1) (y := q 1)]) (le_max_right _ _)
      linarith
    calc
      Real.sqrt (dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2)
        ≤ Real.sqrt (2 * max (dist (p 0) (q 0)) (dist (p 1) (q 1)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * Real.sqrt (max (dist (p 0) (q 0)) (dist (p 1) (q 1)) ^ 2) :=
          Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * max (dist (p 0) (q 0)) (dist (p 1) (q 1)) := by
          rw [Real.sqrt_sq hm_nn]
  · rw [NNReal.coe_one, one_mul, hprod_dist]
    exact max_le
      (by simpa [Real.dist_eq] using abs_coord_sub_le_dist p q 0)
      (by simpa [Real.dist_eq] using abs_coord_sub_le_dist p q 1)

/-- The graph of `f : ℝ → ℝ` over `D : Set ℝ` in `EuclideanSpace ℝ (Fin 2)`. -/
def funcGraph (f : ℝ → ℝ) (D : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ D ∧ p 1 = f (p 0)}

/-- Definitional unfolding of `funcGraph`. -/
theorem funcGraph_def (f : ℝ → ℝ) (D : Set ℝ) :
    funcGraph f D = {p | p 0 ∈ D ∧ p 1 = f (p 0)} :=
  rfl

/-- Membership characterization for `funcGraph`. -/
@[simp, grind =]
theorem mem_funcGraph_iff {f : ℝ → ℝ} {D : Set ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ funcGraph f D ↔ p 0 ∈ D ∧ p 1 = f (p 0) :=
  Iff.rfl

/-- Membership characterization for `euclideanPair x y` in `funcGraph f D`. -/
@[grind =]
theorem euclideanPair_mem_funcGraph_iff {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ} :
    euclideanPair x y ∈ funcGraph f D ↔ x ∈ D ∧ y = f x :=
  Iff.rfl

/-- The graph of `f : ℝ → ℝ` over the unit interval `[0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitGraph (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  funcGraph f (Icc 0 1)

/-- Definitional unfolding of `unitGraph`. -/
theorem unitGraph_def (f : ℝ → ℝ) :
    unitGraph f = funcGraph f (Icc 0 1) :=
  rfl

/-- Membership characterization for `unitGraph`. -/
@[simp, grind =]
theorem mem_unitGraph_iff {f : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitGraph f ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 = f (p 0) :=
  Iff.rfl

/-- The graph of `f : ℝ → ℝ` over `D : Set ℝ` in `ℝ × ℝ`. -/
def funcGraphProd (f : ℝ → ℝ) (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ D ∧ p.2 = f p.1}

/-- Definitional unfolding of `funcGraphProd`. -/
theorem funcGraphProd_def (f : ℝ → ℝ) (D : Set ℝ) :
    funcGraphProd f D = {p | p.1 ∈ D ∧ p.2 = f p.1} :=
  rfl

/-- Membership characterization for `funcGraphProd`. -/
@[simp, grind =]
theorem mem_funcGraphProd_iff {f : ℝ → ℝ} {D : Set ℝ} {p : ℝ × ℝ} :
    p ∈ funcGraphProd f D ↔ p.1 ∈ D ∧ p.2 = f p.1 :=
  Iff.rfl

/-- The graph of `f : ℝ → ℝ` over `[0, 1]` in `ℝ × ℝ`. -/
def unitGraphProd (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  funcGraphProd f (Icc 0 1)

/-- Definitional unfolding of `unitGraphProd`. -/
theorem unitGraphProd_def (f : ℝ → ℝ) :
    unitGraphProd f = funcGraphProd f (Icc 0 1) :=
  rfl

/-- Membership characterization for `unitGraphProd`. -/
@[simp, grind =]
theorem mem_unitGraphProd_iff {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ unitGraphProd f ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = f p.1 :=
  Iff.rfl

/-- `euclideanFin2ToProd` maps `funcGraph f D` onto `funcGraphProd f D`. -/
@[simp]
theorem image_euclideanFin2ToProd_funcGraph (f : ℝ → ℝ) (D : Set ℝ) :
    euclideanFin2ToProd '' funcGraph f D = funcGraphProd f D := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_funcGraph_iff, mem_funcGraphProd_iff]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hx : p 0 = x := congrArg Prod.fst hpeq
    have hy : p 1 = y := congrArg Prod.snd hpeq
    rw [← hx, ← hy]
    exact hp
  · rintro ⟨hx, hy⟩
    exact ⟨euclideanPair x y, ⟨hx, hy⟩, rfl⟩

/-- `euclideanFin2ToProd` maps `unitGraph f` onto `unitGraphProd f`. -/
@[simp]
theorem image_euclideanFin2ToProd_unitGraph (f : ℝ → ℝ) :
    euclideanFin2ToProd '' unitGraph f = unitGraphProd f :=
  image_euclideanFin2ToProd_funcGraph f (Icc 0 1)

/-- Assouad dimension of a Euclidean function graph equals that of its `ℝ × ℝ` graph. -/
theorem assouadDim_funcGraph_eq_prod (f : ℝ → ℝ) (D : Set ℝ) :
    Metric.assouadDim (funcGraph f D) = Metric.assouadDim (funcGraphProd f D) := by
  rw [← image_euclideanFin2ToProd_funcGraph f D]
  exact biLipschitzWith_euclideanFin2ToProd.biLipschitzOnWith.assouadDim_image.symm

/-- Upper box dimension of a Euclidean function graph equals that of its `ℝ × ℝ` graph. -/
theorem upperBoxDim_funcGraph_eq_prod (f : ℝ → ℝ) (D : Set ℝ) :
    Metric.upperBoxDim (funcGraph f D) = Metric.upperBoxDim (funcGraphProd f D) := by
  rw [← image_euclideanFin2ToProd_funcGraph f D]
  exact biLipschitzWith_euclideanFin2ToProd.biLipschitzOnWith.upperBoxDim_image.symm

/-- Lower box dimension of a Euclidean function graph equals that of its `ℝ × ℝ` graph. -/
theorem lowerBoxDim_funcGraph_eq_prod (f : ℝ → ℝ) (D : Set ℝ) :
    Metric.lowerBoxDim (funcGraph f D) = Metric.lowerBoxDim (funcGraphProd f D) := by
  rw [← image_euclideanFin2ToProd_funcGraph f D]
  exact biLipschitzWith_euclideanFin2ToProd.biLipschitzOnWith.lowerBoxDim_image.symm

/-- Hausdorff dimension of a Euclidean function graph equals that of its `ℝ × ℝ` graph. -/
theorem dimH_funcGraph_eq_prod (f : ℝ → ℝ) (D : Set ℝ) :
    dimH (funcGraph f D) = dimH (funcGraphProd f D) := by
  rw [← image_euclideanFin2ToProd_funcGraph f D]
  exact le_antisymm
    (biLipschitzWith_euclideanFin2ToProd.antilipschitzWith.le_dimH_image (funcGraph f D))
    (biLipschitzWith_euclideanFin2ToProd.lipschitzWith.dimH_image_le (funcGraph f D))

end EuclideanProdBridge

/-! ### Dimension Hierarchy and Unit-Graph Lower Bounds -/

section DimensionHierarchy

/-- For any subset $A \subseteq X$ of a metric space,
$\dim_{\mathrm{H}}(A) \le \dim_{\mathrm{A}}(A)$. -/
theorem dimH_le_assouadDim {X : Type*} [MetricSpace X] (A : Set X) :
    dimH A ≤ Metric.assouadDim A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · have hA_eq : A = ⋃ n : ℕ, A ∩ Metric.closedBall x₀ n := by
      ext a
      simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall]
      refine ⟨fun ha ↦ ?_, fun ⟨_, ha, _⟩ ↦ ha⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (dist a x₀)
      exact ⟨n, ha, hn⟩
    conv_lhs => rw [hA_eq, dimH_iUnion]
    refine iSup_le fun n ↦ ?_
    have hbdd : Bornology.IsBounded (A ∩ Metric.closedBall x₀ n) :=
      Metric.isBounded_closedBall.subset inter_subset_right
    calc
      dimH (A ∩ Metric.closedBall x₀ n)
        ≤ Metric.lowerBoxDim (A ∩ Metric.closedBall x₀ n) := Metric.dimH_le_lowerBoxDim _
      _ ≤ Metric.upperBoxDim (A ∩ Metric.closedBall x₀ n) := Metric.lowerBoxDim_le_upperBoxDim _
      _ ≤ Metric.assouadDim (A ∩ Metric.closedBall x₀ n) := hbdd.upperBoxDim_le_assouadDim
      _ ≤ Metric.assouadDim A := Metric.assouadDim_mono inter_subset_left

/-- Dimension hierarchy on bounded subsets of any metric space:
$\dim_{\mathrm{H}}(F) \le \underline{\dim}_{\mathrm{B}}(F) \le \overline{\dim}_{\mathrm{B}}(F)
\le \dim_{\mathrm{A}}(F)$. -/
theorem dim_hierarchy_of_isBounded {X : Type*} [MetricSpace X] {F : Set X}
    (hF : Bornology.IsBounded F) :
    dimH F ≤ Metric.lowerBoxDim F ∧
      Metric.lowerBoxDim F ≤ Metric.upperBoxDim F ∧
      Metric.upperBoxDim F ≤ Metric.assouadDim F :=
  ⟨Metric.dimH_le_lowerBoxDim F, Metric.lowerBoxDim_le_upperBoxDim F,
    hF.upperBoxDim_le_assouadDim⟩

/-- First-coordinate projection from `EuclideanSpace ℝ (Fin 2)` to `ℝ` is `1`-Lipschitz. -/
private lemma lipschitzWith_proj_zero :
    LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
  lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ by
    simpa [NNReal.coe_one, one_mul, Real.dist_eq] using abs_coord_sub_le_dist p q 0

/-- The Hausdorff dimension of the unit graph of any function `f : ℝ → ℝ` is at least `1`. -/
theorem one_le_dimH_unitGraph (f : ℝ → ℝ) :
    1 ≤ dimH (unitGraph f) := by
  have himg : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' unitGraph f = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_unitGraph_iff]
    constructor
    · rintro ⟨p, ⟨hp0, _⟩, rfl⟩
      exact hp0
    · intro hx
      exact ⟨euclideanPair x (f x), ⟨hx, rfl⟩, rfl⟩
  calc
    (1 : ℝ≥0∞) = dimH (segment ℝ (0 : ℝ) 1) := (Real.dimH_segment zero_ne_one).symm
    _ = dimH (Icc (0 : ℝ) 1) := by rw [segment_eq_Icc zero_le_one]
    _ = dimH ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' unitGraph f) := by rw [himg]
    _ ≤ dimH (unitGraph f) := lipschitzWith_proj_zero.dimH_image_le (unitGraph f)

/-- The lower box dimension of the unit graph of any function `f : ℝ → ℝ` is at least `1`. -/
theorem one_le_lowerBoxDim_unitGraph (f : ℝ → ℝ) :
    1 ≤ Metric.lowerBoxDim (unitGraph f) :=
  (one_le_dimH_unitGraph f).trans (Metric.dimH_le_lowerBoxDim _)

/-- The upper box dimension of the unit graph of any function `f : ℝ → ℝ` is at least `1`. -/
theorem one_le_upperBoxDim_unitGraph (f : ℝ → ℝ) :
    1 ≤ Metric.upperBoxDim (unitGraph f) :=
  (one_le_lowerBoxDim_unitGraph f).trans (Metric.lowerBoxDim_le_upperBoxDim _)

/-- The Assouad dimension of the unit graph of any function `f : ℝ → ℝ` is at least `1`. -/
theorem one_le_assouadDim_unitGraph (f : ℝ → ℝ) :
    1 ≤ Metric.assouadDim (unitGraph f) :=
  (one_le_dimH_unitGraph f).trans (dimH_le_assouadDim _)

end DimensionHierarchy

/-! ### Open-Cover Assouad Dimension -/

section OpenCoverAssouad

/-- A countable family `U : ℕ → Set X` is an open `δ`-cover of `E` if each `U i` is open,
bounded, and of diameter at most `δ`, and `E ⊆ ⋃ i, U i`. -/
def IsOpenDeltaCover {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (E : Set X)
    (U : ℕ → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ E ⊆ ⋃ i, U i ∧ ∀ i, Bornology.IsBounded (U i) ∧ Metric.diam (U i) ≤ δ

/-- Definitional unfolding of `IsOpenDeltaCover`. -/
theorem isOpenDeltaCover_def {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (E : Set X)
    (U : ℕ → Set X) :
    IsOpenDeltaCover δ E U =
      ((∀ i, IsOpen (U i)) ∧ E ⊆ ⋃ i, U i ∧
        ∀ i, Bornology.IsBounded (U i) ∧ Metric.diam (U i) ≤ δ) :=
  rfl

/-- Logical characterization of `IsOpenDeltaCover`. -/
@[simp, grind =]
theorem isOpenDeltaCover_iff {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {E : Set X}
    {U : ℕ → Set X} :
    IsOpenDeltaCover δ E U ↔
      (∀ i, IsOpen (U i)) ∧ E ⊆ ⋃ i, U i ∧
        ∀ i, Bornology.IsBounded (U i) ∧ Metric.diam (U i) ≤ δ :=
  Iff.rfl

/-- Minimum number of nonempty open sets of diameter at most `δ` needed to cover `E`. -/
noncomputable def openCoverNumber {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (E : Set X) : ℕ∞ :=
  ⨅ (U : ℕ → Set X) (_ : IsOpenDeltaCover δ E U), {i : ℕ | (U i).Nonempty}.encard

/-- Definitional unfolding of `openCoverNumber`. -/
theorem openCoverNumber_def {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (E : Set X) :
    openCoverNumber δ E =
      ⨅ (U : ℕ → Set X) (_ : IsOpenDeltaCover δ E U), {i : ℕ | (U i).Nonempty}.encard :=
  rfl

/-- Open-cover formulation of Assouad dimension: infimum of `α > 0` such that
`openCoverNumber r (A ∩ closedBall x R) ≤ C * (R / r) ^ α` for some `C` and all `x ∈ A`,
`0 < r < R`. -/
noncomputable def openAssouadDim {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : 0 < α)
    (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R →
      (openCoverNumber (r : ℝ) (A ∩ Metric.closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (α : ℝ))),
    (α : ℝ≥0∞)

/-- Definitional unfolding of `openAssouadDim`. -/
theorem openAssouadDim_def {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    openAssouadDim A =
      ⨅ (α : ℝ≥0) (_ : 0 < α)
        (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R →
          (openCoverNumber (r : ℝ) (A ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
            ↑(C * (R / r) ^ (α : ℝ))),
        (α : ℝ≥0∞) :=
  rfl

/-- External covering number at radius `r` is bounded above by the open `r`-cover number. -/
private lemma externalCoveringNumber_le_openCoverNumber {X : Type*} [PseudoMetricSpace X]
    (r : ℝ≥0) (E : Set X) :
    Metric.externalCoveringNumber r E ≤ openCoverNumber (r : ℝ) E := by
  refine le_iInf₂ fun U hU ↦ ?_
  classical
  let I : Set ℕ := {i : ℕ | (U i).Nonempty}
  let c : I → X := fun i ↦ i.2.some
  let D : Set X := range c
  have hcov : Metric.IsCover r E D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro z hz
    rcases mem_iUnion.mp (hU.2.1 hz) with ⟨i, hzi⟩
    have hi : i ∈ I := ⟨z, hzi⟩
    let i₀ : I := ⟨i, hi⟩
    refine mem_iUnion₂.mpr ⟨c i₀, mem_range_self i₀, ?_⟩
    rw [Metric.mem_closedBall]
    exact (Metric.dist_le_diam_of_mem (hU.2.2 i).1 hzi hi.some_mem).trans (hU.2.2 i).2
  have henc : D.encard ≤ I.encard := by
    have himg : D = c '' (univ : Set I) := image_univ.symm
    have huniv : (univ : Set I).encard = I.encard := by
      have heq : (Subtype.val : I → ℕ) '' (univ : Set I) = I := by simp
      exact (Subtype.val_injective.injOn.encard_image).symm.trans (congrArg Set.encard heq)
    rw [himg]
    exact (encard_image_le c univ).trans_eq huniv
  exact hcov.externalCoveringNumber_le_encard.trans henc

/-- Open `r`-cover number in $\mathbb{R}^d$ ($d \ge 1$) is bounded above by the external
`(r / (3 * √d))`-covering number for `r > 0`. -/
private lemma openCoverNumber_le_externalCoveringNumber_euclid {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ≥0} (hr : 0 < r) (E : Set (EuclideanSpace ℝ (Fin d))) :
    openCoverNumber (r : ℝ) E ≤
      Metric.externalCoveringNumber (Real.toNNReal ((r : ℝ) / (3 * Real.sqrt d))) E := by
  have hsd_ge : 1 ≤ Real.sqrt d := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt h1
  have hsd_pos : 0 < Real.sqrt d := zero_lt_one.trans_le hsd_ge
  let ρ : ℝ := (r : ℝ) / (2 * Real.sqrt d)
  have hρ_pos : 0 < ρ := div_pos hr (by positivity)
  let openCube : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun y ↦ {z | ∀ k : Fin d, y k - ρ < z k ∧ z k < y k + ρ}
  refine le_iInf₂ fun D hD ↦ ?_
  by_cases htop : D.encard = ⊤
  · rw [htop]
    exact le_top
  · have hD_fin : D.Finite := Set.encard_lt_top_iff.mp (Ne.lt_top htop)
    let F : Finset (EuclideanSpace ℝ (Fin d)) := hD_fin.toFinset
    let e : Fin F.card ≃ F := F.equivFin.symm
    let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun i ↦ if h : i < F.card then openCube (e ⟨i, h⟩ : EuclideanSpace ℝ (Fin d)) else ∅
    have hU : IsOpenDeltaCover (r : ℝ) E U := by
      refine ⟨fun i ↦ ?_, fun z hz ↦ ?_, fun i ↦ ?_⟩
      · dsimp [U]
        split_ifs
        · have heq : openCube (e ⟨i, ‹_›⟩ : EuclideanSpace ℝ (Fin d)) =
              ⋂ k : Fin d, (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) ⁻¹'
                Ioo ((e ⟨i, ‹_›⟩ : EuclideanSpace ℝ (Fin d)) k - ρ)
                  ((e ⟨i, ‹_›⟩ : EuclideanSpace ℝ (Fin d)) k + ρ) := by
            ext z; simp [openCube]
          rw [heq]
          exact isOpen_iInter_of_finite fun k ↦
            isOpen_Ioo.preimage (EuclideanSpace.proj k).continuous
        · exact isOpen_empty
      · rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD
        rcases mem_iUnion₂.mp (hD hz) with ⟨y, hyD, hzy⟩
        rw [Metric.mem_closedBall,
          Real.coe_toNNReal _ (div_nonneg r.coe_nonneg (by positivity))] at hzy
        have hyF : y ∈ F := hD_fin.mem_toFinset.mpr hyD
        let j : Fin F.card := F.equivFin ⟨y, hyF⟩
        have hj : j.1 < F.card := j.isLt
        have hej : (e ⟨j.1, hj⟩ : EuclideanSpace ℝ (Fin d)) = y := by
          change (F.equivFin.symm (F.equivFin ⟨y, hyF⟩) : EuclideanSpace ℝ (Fin d)) = y
          simp
        refine mem_iUnion.mpr ⟨j.1, ?_⟩
        dsimp [U]
        split_ifs
        rw [hej]
        intro k
        have hlt_ρ : (r : ℝ) / (3 * Real.sqrt d) < ρ := by
          dsimp [ρ]
          have hr_pos : (0 : ℝ) < r := hr
          exact div_lt_div_of_pos_left hr_pos (by positivity) (by linarith)
        have hk_abs : |z k - y k| < ρ :=
          (abs_coord_sub_le_dist z y k).trans_lt (hzy.trans_lt hlt_ρ)
        exact abs_sub_lt_iff.mp hk_abs |>.elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
      · dsimp [U]
        split_ifs
        · have hdist_le : ∀ u ∈ openCube (e ⟨i, ‹_›⟩ : EuclideanSpace ℝ (Fin d)),
              ∀ v ∈ openCube (e ⟨i, ‹_›⟩ : EuclideanSpace ℝ (Fin d)), dist u v ≤ (r : ℝ) := by
            intro u hu v hv
            rw [EuclideanSpace.dist_eq]
            have hsum : ∑ k : Fin d, dist (u k) (v k) ^ 2 ≤ (d : ℝ) * (2 * ρ) ^ 2 := by
              calc
                ∑ k : Fin d, dist (u k) (v k) ^ 2 ≤ ∑ _k : Fin d, (2 * ρ) ^ 2 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [Real.dist_eq, sq_abs]
                  have huk := hu k
                  have hvk := hv k
                  exact sq_le_sq' (by linarith) (by linarith)
                _ = (d : ℝ) * (2 * ρ) ^ 2 := by simp
            calc
              Real.sqrt (∑ k : Fin d, dist (u k) (v k) ^ 2)
                ≤ Real.sqrt ((d : ℝ) * (2 * ρ) ^ 2) := Real.sqrt_le_sqrt hsum
              _ = Real.sqrt d * Real.sqrt ((2 * ρ) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
              _ = Real.sqrt d * (2 * ρ) := by rw [Real.sqrt_sq (by positivity)]
              _ = (r : ℝ) := by dsimp [ρ]; field_simp [hsd_pos.ne']
          refine ⟨Metric.isBounded_iff.mpr ⟨r, hdist_le⟩,
            Metric.diam_le_of_forall_dist_le r.coe_nonneg hdist_le⟩
        · exact ⟨Bornology.isBounded_empty, by simp⟩
    have hcard_le : {i : ℕ | (U i).Nonempty}.encard ≤ (F.card : ℕ∞) := by
      have hsub : {i : ℕ | (U i).Nonempty} ⊆ (Finset.range F.card : Set ℕ) := by
        intro i hi
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hlt
        simp [U, hlt] at hi
      exact (encard_le_encard hsub).trans_eq <| by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    have hF_eq : (F.card : ℕ∞) = D.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hD_fin.coe_toFinset]
    exact (iInf₂_le U hU).trans (hcard_le.trans_eq hF_eq)

/-- Equivalence between open-cover Assouad dimension and `Metric.assouadDim` on Euclidean space
$\mathbb{R}^d$ ($d \ge 1$). -/
theorem openAssouadDim_eq_assouadDim {d : ℕ} (hd : 1 ≤ d) (A : Set (EuclideanSpace ℝ (Fin d))) :
    openAssouadDim A = Metric.assouadDim A := by
  have hsd_ge : 1 ≤ Real.sqrt d := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt h1
  have hsd_pos : 0 < Real.sqrt d := zero_lt_one.trans_le hsd_ge
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨α, hsα, hαb⟩
    have hsα_nn : s < α := by exact_mod_cast hsα
    have hα_pos : 0 < α := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hsα_nn
    let k : ℝ≥0 := Real.toNNReal (3 * Real.sqrt d)
    have hk_ge : (1 : ℝ≥0) ≤ k := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
      linarith
    have hk_pos : 0 < k := zero_lt_one.trans_le hk_ge
    have hC' : ∃ C' : ℝ≥0, ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → r < R → (openCoverNumber (r : ℝ) (A ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
          ↑(C' * (R / r) ^ (α : ℝ)) := by
      refine ⟨C * k ^ (s : ℝ), fun x hx r R hr hrR ↦ ?_⟩
      have hrk_pos : 0 < r / k := div_pos hr hk_pos
      have hrk_le : r / k ≤ R := (div_le_self zero_le hk_ge).trans hrR.le
      have hrk_eq : Real.toNNReal ((r : ℝ) / (3 * Real.sqrt d)) = r / k := by
        ext
        rw [Real.coe_toNNReal _ (div_nonneg r.coe_nonneg (by positivity)), NNReal.coe_div,
          Real.coe_toNNReal _ (by positivity)]
      have hcov_le :
          (openCoverNumber (r : ℝ) (A ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
            Metric.externalCoveringNumber (r / k) (A ∩ Metric.closedBall x R) := by
        rw [← hrk_eq]
        exact ENat.toENNReal_mono (openCoverNumber_le_externalCoveringNumber_euclid hd hr _)
      have hratio : R / (r / k) = k * (R / r) := by
        ext; push_cast; field_simp [hr.ne', hk_pos.ne']
      have h1_le_ratio : (1 : ℝ≥0) ≤ R / r := (one_le_div hr).mpr hrR.le
      have hpow_le : C * (R / (r / k)) ^ (s : ℝ) ≤ (C * k ^ (s : ℝ)) * (R / r) ^ (α : ℝ) := by
        rw [hratio, NNReal.mul_rpow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact NNReal.rpow_le_rpow_of_exponent_le h1_le_ratio (by exact_mod_cast hsα_nn.le)
      exact hcov_le.trans ((hC hx hrk_pos hrk_le).trans (ENNReal.coe_le_coe.mpr hpow_le))
    exact ((iInf₂_le α hα_pos).trans (iInf_le _ hC')).trans_lt hαb
  · refine le_iInf₂ fun α hα ↦ le_iInf fun ⟨C, hC⟩ ↦ ?_
    refine Metric.assouadDim_le_of_isAssouadHomogeneous (C := C * 2 ^ (α : ℝ)) (s := α) ?_
    intro x hx r R hr hrR
    rcases lt_or_eq_of_le hrR with hlt | rfl
    · have hcov_le :
          (Metric.externalCoveringNumber r (A ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
            openCoverNumber (r : ℝ) (A ∩ Metric.closedBall x R) :=
        ENat.toENNReal_mono (externalCoveringNumber_le_openCoverNumber r _)
      have h1_le_2α : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (α : ℝ) :=
        NNReal.one_le_rpow one_le_two α.coe_nonneg
      have hconst : C * (R / r) ^ (α : ℝ) ≤ (C * 2 ^ (α : ℝ)) * (R / r) ^ (α : ℝ) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1_le_2α (by positivity)) (by positivity)
      exact hcov_le.trans ((hC hx hr hlt).trans (ENNReal.coe_le_coe.mpr hconst))
    · have hr_lt_2r : r < 2 * r := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_ofNat]; linarith [NNReal.coe_pos.mpr hr]
      have hsub : A ∩ Metric.closedBall x (r : ℝ) ⊆ A ∩ Metric.closedBall x ((2 * r : ℝ≥0) : ℝ) :=
        inter_subset_inter_right A (Metric.closedBall_subset_closedBall hr_lt_2r.le)
      have hcov_le :
          (Metric.externalCoveringNumber r (A ∩ Metric.closedBall x r) : ℝ≥0∞) ≤
            openCoverNumber (r : ℝ) (A ∩ Metric.closedBall x (2 * r : ℝ≥0)) :=
        (ENat.toENNReal_mono (Metric.externalCoveringNumber_mono_set hsub)).trans
          (ENat.toENNReal_mono (externalCoveringNumber_le_openCoverNumber r _))
      have hscale : C * ((2 * r) / r) ^ (α : ℝ) = (C * 2 ^ (α : ℝ)) * (r / r) ^ (α : ℝ) := by
        rw [show (2 * r) / r = 2 * (r / r) by ext; push_cast; ring, NNReal.mul_rpow, mul_assoc]
      exact hcov_le.trans ((hC hx hr hr_lt_2r).trans_eq (congrArg ENNReal.ofNNReal hscale))

end OpenCoverAssouad

/-! ### Origin-Anchored δ-Mesh Coverings and Mesh Assouad Dimension -/

section MeshAssouad

/-- Origin-anchored closed $\delta$-mesh cube in $\mathbb{R}^d$ indexed by `m : Fin d → ℤ`. -/
def meshCube {d : ℕ} (δ : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ k : Fin d, (m k : ℝ) * δ ≤ y k ∧ y k ≤ ((m k : ℝ) + 1) * δ}

/-- Definitional unfolding of `meshCube`. -/
theorem meshCube_def {d : ℕ} (δ : ℝ) (m : Fin d → ℤ) :
    meshCube δ m = {y | ∀ k : Fin d, (m k : ℝ) * δ ≤ y k ∧ y k ≤ ((m k : ℝ) + 1) * δ} :=
  rfl

/-- Membership characterization for `meshCube`. -/
@[simp, grind =]
theorem mem_meshCube_iff {d : ℕ} {δ : ℝ} {m : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ meshCube δ m ↔ ∀ k : Fin d, (m k : ℝ) * δ ≤ y k ∧ y k ≤ ((m k : ℝ) + 1) * δ :=
  Iff.rfl

/-- Closed $\ell^\infty$-cube centered at `x` with half-side `ρ` in $\mathbb{R}^d$. -/
def closedCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ k : Fin d, x k - ρ ≤ y k ∧ y k ≤ x k + ρ}

/-- Definitional unfolding of `closedCube`. -/
theorem closedCube_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    closedCube x ρ = {y | ∀ k : Fin d, x k - ρ ≤ y k ∧ y k ≤ x k + ρ} :=
  rfl

/-- Membership characterization for `closedCube`. -/
@[simp, grind =]
theorem mem_closedCube_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} :
    y ∈ closedCube x ρ ↔ ∀ k : Fin d, x k - ρ ≤ y k ∧ y k ≤ x k + ρ :=
  Iff.rfl

/-- Every Euclidean closed ball is contained in the concentric closed cube of the same radius. -/
theorem closedBall_subset_closedCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Metric.closedBall x ρ ⊆ closedCube x ρ := by
  intro y hy k
  have hk_abs : |y k - x k| ≤ ρ :=
    (abs_coord_sub_le_dist y x k).trans (Metric.mem_closedBall.mp hy)
  exact abs_sub_le_iff.mp hk_abs |>.elim fun _ _ ↦ ⟨by linarith, by linarith⟩

/-- Every concentric closed cube of radius `ρ ≥ 0` is contained in the closed Euclidean ball of
radius `√d * ρ`. -/
theorem closedCube_subset_closedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    closedCube x ρ ⊆ Metric.closedBall x (Real.sqrt d * ρ) := by
  intro y hy
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
  have hsum : ∑ k : Fin d, dist (y k) (x k) ^ 2 ≤ (d : ℝ) * ρ ^ 2 := by
    calc
      ∑ k : Fin d, dist (y k) (x k) ^ 2 ≤ ∑ _k : Fin d, ρ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Real.dist_eq]
        have hk := hy k
        exact sq_le_sq' (by linarith [abs_nonneg (y k - x k)])
          (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      _ = (d : ℝ) * ρ ^ 2 := by simp
  calc
    Real.sqrt (∑ k : Fin d, dist (y k) (x k) ^ 2) ≤ Real.sqrt ((d : ℝ) * ρ ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt (ρ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * ρ := by rw [Real.sqrt_sq hρ]

/-- A finite set `M` of integer lattice indices is a `δ`-mesh cover of `E` if `E` is covered
by `{meshCube δ m | m ∈ M}`. -/
def IsMeshCover {d : ℕ} (δ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (M : Finset (Fin d → ℤ)) : Prop :=
  E ⊆ ⋃ m ∈ M, meshCube δ m

/-- Definitional unfolding of `IsMeshCover`. -/
theorem isMeshCover_def {d : ℕ} (δ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (M : Finset (Fin d → ℤ)) :
    IsMeshCover δ E M = (E ⊆ ⋃ m ∈ M, meshCube δ m) :=
  rfl

/-- Logical characterization of `IsMeshCover`. -/
@[simp, grind =]
theorem isMeshCover_iff {d : ℕ} {δ : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {M : Finset (Fin d → ℤ)} :
    IsMeshCover δ E M ↔ E ⊆ ⋃ m ∈ M, meshCube δ m :=
  Iff.rfl

/-- Minimum number of $\delta$-mesh cubes needed to cover `E`. -/
noncomputable def meshCoverNumber {d : ℕ} (δ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℕ∞ :=
  ⨅ (M : Finset (Fin d → ℤ)) (_ : IsMeshCover δ E M), (M.card : ℕ∞)

/-- Definitional unfolding of `meshCoverNumber`. -/
theorem meshCoverNumber_def {d : ℕ} (δ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    meshCoverNumber δ E =
      ⨅ (M : Finset (Fin d → ℤ)) (_ : IsMeshCover δ E M), (M.card : ℕ∞) :=
  rfl

/-- Any finite $\delta$-mesh cover bounds `meshCoverNumber` from above. -/
theorem isMeshCover_le {d : ℕ} {δ : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {M : Finset (Fin d → ℤ)} (hM : IsMeshCover δ E M) :
    meshCoverNumber δ E ≤ M.card :=
  iInf₂_le M hM

/-- The empty set has $\delta$-mesh covering number `0`. -/
@[simp]
theorem meshCoverNumber_empty {d : ℕ} (δ : ℝ) :
    meshCoverNumber δ (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm ?_ zero_le
  simpa using isMeshCover_le (M := (∅ : Finset (Fin d → ℤ))) (by simp)

/-- Subset monotonicity of `meshCoverNumber`. -/
@[gcongr]
theorem meshCoverNumber_mono {d : ℕ} {δ : ℝ} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E₁ ⊆ E₂) :
    meshCoverNumber δ E₁ ≤ meshCoverNumber δ E₂ :=
  le_iInf₂ fun _ hM ↦ isMeshCover_le (hE.trans hM)

/-- Finite subadditivity of `meshCoverNumber` under unions. -/
theorem meshCoverNumber_union_le {d : ℕ} (δ : ℝ) (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) :
    meshCoverNumber δ (E₁ ∪ E₂) ≤ meshCoverNumber δ E₁ + meshCoverNumber δ E₂ := by
  by_cases h₁ : meshCoverNumber δ E₁ = ⊤
  · simp [h₁]
  · by_cases h₂ : meshCoverNumber δ E₂ = ⊤
    · simp [h₂]
    · lift meshCoverNumber δ E₁ to ℕ using h₁ with k₁ hk₁
      lift meshCoverNumber δ E₂ to ℕ using h₂ with k₂ hk₂
      have hlt₁ : meshCoverNumber δ E₁ < (k₁ + 1 : ℕ∞) := by
        rw [← hk₁]
        exact ENat.lt_add_one_iff (ENat.natCast_ne_top k₁) |>.mpr le_rfl
      have hlt₂ : meshCoverNumber δ E₂ < (k₂ + 1 : ℕ∞) := by
        rw [← hk₂]
        exact ENat.lt_add_one_iff (ENat.natCast_ne_top k₂) |>.mpr le_rfl
      simp only [meshCoverNumber, iInf_lt_iff, exists_prop] at hlt₁ hlt₂
      rcases hlt₁ with ⟨M₁, hM₁_cov, hM₁_card⟩
      rcases hlt₂ with ⟨M₂, hM₂_cov, hM₂_card⟩
      have hcov : IsMeshCover δ (E₁ ∪ E₂) (M₁ ∪ M₂) := by
        rintro y (hy₁ | hy₂)
        · rcases mem_iUnion₂.mp (hM₁_cov hy₁) with ⟨m, hm, hym⟩
          exact mem_iUnion₂.mpr ⟨m, Finset.mem_union_left M₂ hm, hym⟩
        · rcases mem_iUnion₂.mp (hM₂_cov hy₂) with ⟨m, hm, hym⟩
          exact mem_iUnion₂.mpr ⟨m, Finset.mem_union_right M₁ hm, hym⟩
      have hcard₁ : M₁.card ≤ k₁ := Order.le_of_lt_add_one (by exact_mod_cast hM₁_card)
      have hcard₂ : M₂.card ≤ k₂ := Order.le_of_lt_add_one (by exact_mod_cast hM₂_card)
      calc
        meshCoverNumber δ (E₁ ∪ E₂) ≤ ((M₁ ∪ M₂).card : ℕ∞) := isMeshCover_le hcov
        _ ≤ ((M₁.card + M₂.card : ℕ) : ℕ∞) := by
            exact_mod_cast Finset.card_union_le M₁ M₂
        _ ≤ ((k₁ + k₂ : ℕ) : ℕ∞) := by exact_mod_cast Nat.add_le_add hcard₁ hcard₂
        _ = (k₁ : ℕ∞) + (k₂ : ℕ∞) := by push_cast; rfl

/-- Finite subadditivity of `meshCoverNumber` over finset-indexed unions. -/
theorem meshCoverNumber_biUnion_le {d : ℕ} {ι : Type*} (δ : ℝ) (s : Finset ι)
    (E : ι → Set (EuclideanSpace ℝ (Fin d))) :
    meshCoverNumber δ (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, meshCoverNumber δ (E i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
  exact (meshCoverNumber_union_le δ (E a) (⋃ i ∈ s, E i)).trans (add_le_add le_rfl ih)

/-- Characterization of vanishing `meshCoverNumber`. -/
@[simp]
theorem meshCoverNumber_eq_zero_iff {d : ℕ} {δ : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))} :
    meshCoverNumber δ E = 0 ↔ E = ∅ := by
  constructor
  · intro h0
    have hlt : meshCoverNumber δ E < (1 : ℕ∞) := by simp [h0]
    simp only [meshCoverNumber, iInf_lt_iff, exists_prop] at hlt
    rcases hlt with ⟨M, hM_cov, hM_card⟩
    have hM0 : M.card = 0 := by exact_mod_cast Order.lt_one_iff.mp hM_card
    have hMe : M = ∅ := Finset.card_eq_zero.mp hM0
    rw [hMe, isMeshCover_iff] at hM_cov
    simpa using hM_cov
  · rintro rfl
    exact meshCoverNumber_empty δ

/-- Explicit finite $\delta$-mesh cover of a closed cube `closedCube z ρ` for `δ > 0`. -/
private lemma isMeshCover_closedCube {d : ℕ} {δ : ℝ} (ρ : ℝ) (hδ : 0 < δ)
    (z : EuclideanSpace ℝ (Fin d)) :
    let M : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun k : Fin d ↦ Finset.Icc ⌊(z k - ρ) / δ⌋ ⌊(z k + ρ) / δ⌋
    IsMeshCover δ (closedCube z ρ) M := by
  intro M y hy
  let q : Fin d → ℤ := fun k ↦ ⌊y k / δ⌋
  have hq_mem : q ∈ M := by
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_Icc]
    have hyk := hy k
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hyk.1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hyk.2 hδ.le)⟩
  refine mem_iUnion₂.mpr ⟨q, hq_mem, fun k ↦ ?_⟩
  have h1 : (q k : ℝ) ≤ y k / δ := Int.floor_le (y k / δ)
  have h2 : y k / δ < (q k : ℝ) + 1 := Int.lt_floor_add_one (y k / δ)
  exact ⟨(le_div_iff₀ hδ).mp h1, ((div_lt_iff₀ hδ).mp h2).le⟩

/-- Every bounded subset of $\mathbb{R}^d$ has finite $\delta$-mesh covering number for `δ > 0`. -/
theorem meshCoverNumber_lt_top_of_isBounded {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E) :
    meshCoverNumber δ E < ⊤ := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · obtain ⟨R, _, hER⟩ := hE.subset_closedBall_lt 0 x₀
    have hsub : E ⊆ closedCube x₀ R := hER.trans (closedBall_subset_closedCube x₀ R)
    have hcov : IsMeshCover δ E _ := hsub.trans (isMeshCover_closedCube R hδ x₀)
    exact (isMeshCover_le hcov).trans_lt (ENat.natCast_lt_top _)

/-- Vertical-strip bound in $\mathbb{R}^2$: covering a $\delta$-wide strip `[kδ, (k+1)δ] × [a, b']`
requires at most `(b' - a) / δ + 2` mesh squares. -/
theorem meshCoverNumber_aligned_strip_le {δ : ℝ} (hδ : 0 < δ) (k : ℤ) {a b' : ℝ}
    (hab : a ≤ b') :
    (meshCoverNumber δ {p : EuclideanSpace ℝ (Fin 2) |
        (k : ℝ) * δ ≤ p 0 ∧ p 0 ≤ ((k : ℝ) + 1) * δ ∧ a ≤ p 1 ∧ p 1 ≤ b'} : ℝ≥0∞) ≤
      ENNReal.ofReal ((b' - a) / δ + 2) := by
  let j₀ : ℤ := ⌊a / δ⌋
  let j₁ : ℤ := ⌊b' / δ⌋
  let M : Finset (Fin 2 → ℤ) := (Finset.Icc j₀ j₁).image (fun j ↦ ![k, j])
  have hcov : IsMeshCover δ {p : EuclideanSpace ℝ (Fin 2) |
      (k : ℝ) * δ ≤ p 0 ∧ p 0 ≤ ((k : ℝ) + 1) * δ ∧ a ≤ p 1 ∧ p 1 ≤ b'} M := by
    rintro p ⟨hp0_lo, hp0_hi, hp1_lo, hp1_hi⟩
    let j : ℤ := ⌊p 1 / δ⌋
    have hj_mem : j ∈ Finset.Icc j₀ j₁ := by
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hp1_lo hδ.le),
        Int.floor_mono (div_le_div_of_nonneg_right hp1_hi hδ.le)⟩
    refine mem_iUnion₂.mpr ⟨![k, j], Finset.mem_image_of_mem _ hj_mem, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨hp0_lo, hp0_hi⟩
    · have h1 : (j : ℝ) ≤ p 1 / δ := Int.floor_le (p 1 / δ)
      have h2 : p 1 / δ < (j : ℝ) + 1 := Int.lt_floor_add_one (p 1 / δ)
      exact ⟨(le_div_iff₀ hδ).mp h1, ((div_lt_iff₀ hδ).mp h2).le⟩
  have hj_le : j₀ ≤ j₁ := Int.floor_mono (div_le_div_of_nonneg_right hab hδ.le)
  have hcard_Icc : ((Finset.Icc j₀ j₁).card : ℝ) = (j₁ : ℝ) - (j₀ : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ j₁ + 1 - j₀ := by omega
    have hcast : ((j₁ + 1 - j₀).toNat : ℤ) = j₁ + 1 - j₀ := Int.toNat_of_nonneg hnonneg
    have hreal : (((j₁ + 1 - j₀).toNat : ℕ) : ℝ) = ((j₁ + 1 - j₀ : ℤ) : ℝ) := by
      exact_mod_cast hcast
    rw [hreal]
    push_cast
    ring
  have hcard_le : (M.card : ℝ) ≤ (b' - a) / δ + 2 := by
    have h1 : (M.card : ℝ) ≤ ((Finset.Icc j₀ j₁).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have h2 : (j₁ : ℝ) ≤ b' / δ := Int.floor_le (b' / δ)
    have h3 : a / δ - 1 < (j₀ : ℝ) := Int.sub_one_lt_floor (a / δ)
    linarith [h1, hcard_Icc, h2, h3, show (b' - a) / δ = b' / δ - a / δ by ring]
  calc
    (meshCoverNumber δ {p : EuclideanSpace ℝ (Fin 2) |
        (k : ℝ) * δ ≤ p 0 ∧ p 0 ≤ ((k : ℝ) + 1) * δ ∧ a ≤ p 1 ∧ p 1 ≤ b'} : ℝ≥0∞)
      ≤ ((M.card : ℕ) : ℝ≥0∞) := by simpa using ENat.toENNReal_mono (isMeshCover_le hcov)
    _ = ENNReal.ofReal (M.card : ℝ) := (ENNReal.ofReal_natCast M.card).symm
    _ ≤ ENNReal.ofReal ((b' - a) / δ + 2) := ENNReal.ofReal_le_ofReal hcard_le

/-- If a point lies in the open interior of `meshCube δ m` (`δ > 0`) and also belongs to
`meshCube δ m'`, then `m' = m`. -/
private lemma eq_of_mem_open_meshCube_of_mem_meshCube {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {m m' : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)}
    (hy_open : ∀ k : Fin d, (m k : ℝ) * δ < y k ∧ y k < ((m k : ℝ) + 1) * δ)
    (hy_mem : y ∈ meshCube δ m') :
    m' = m := by
  ext k
  have h1 : (m' k : ℝ) * δ < ((m k : ℝ) + 1) * δ := (hy_mem k).1.trans_lt (hy_open k).2
  have h2 : (m k : ℝ) * δ < ((m' k : ℝ) + 1) * δ := (hy_open k).1.trans_le (hy_mem k).2
  have h1' : (m' k : ℝ) < (m k : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hδ.le
  have h2' : (m k : ℝ) < (m' k : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hδ.le
  have h1z : m' k < m k + 1 := by exact_mod_cast h1'
  have h2z : m k < m' k + 1 := by exact_mod_cast h2'
  omega

/-- Lower bound on `meshCoverNumber δ E`: if a finite family `pts : ι → EuclideanSpace ℝ (Fin d)`
maps into `E` with each `pts i` lying strictly in the interior of `meshCube δ (idx i)` for an
injective index map `idx`, then `Fintype.card ι ≤ meshCoverNumber δ E`. -/
theorem card_le_meshCoverNumber_of_open_squares {d : ℕ} {ι : Type*} [Fintype ι]
    {δ : ℝ} (hδ : 0 < δ) {E : Set (EuclideanSpace ℝ (Fin d))}
    (pts : ι → EuclideanSpace ℝ (Fin d)) (idx : ι → (Fin d → ℤ))
    (hpts : ∀ i, pts i ∈ E)
    (hint : ∀ i k, (idx i k : ℝ) * δ < pts i k ∧ pts i k < ((idx i k : ℝ) + 1) * δ)
    (hinj : Function.Injective idx) :
    (Fintype.card ι : ℕ∞) ≤ meshCoverNumber δ E := by
  classical
  refine le_iInf₂ fun M hM ↦ ?_
  have hsub : Finset.univ.image idx ⊆ M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
    rcases mem_iUnion₂.mp (hM (hpts i)) with ⟨m', hm', hmem⟩
    have heq := eq_of_mem_open_meshCube_of_mem_meshCube hδ (hint i) hmem
    rwa [← heq]
  have hcard_eq : Fintype.card ι = (Finset.univ.image idx).card := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
  exact_mod_cast hcard_eq ▸ Finset.card_le_card hsub

/-- Base-$b$ mesh Assouad dimension of a subset `A ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def meshAssouadDim {d : ℕ} (b : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : 0 < α)
    (_ : ∃ C : ℝ≥0, ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ A → ∀ ⦃n m : ℕ⦄, 1 ≤ n → 1 ≤ m →
      (meshCoverNumber ((b : ℝ) ^ (-(n + m : ℤ)))
        (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ A) : ℝ≥0∞) ≤ ↑(C * (b : ℝ≥0) ^ ((α : ℝ) * m))),
    (α : ℝ≥0∞)

/-- Definitional unfolding of `meshAssouadDim`. -/
theorem meshAssouadDim_def {d : ℕ} (b : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    meshAssouadDim b A =
      ⨅ (α : ℝ≥0) (_ : 0 < α)
        (_ : ∃ C : ℝ≥0, ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ A → ∀ ⦃n m : ℕ⦄, 1 ≤ n → 1 ≤ m →
          (meshCoverNumber ((b : ℝ) ^ (-(n + m : ℤ)))
            (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ A) : ℝ≥0∞) ≤
              ↑(C * (b : ℝ≥0) ^ ((α : ℝ) * m))),
        (α : ℝ≥0∞) :=
  rfl

/-- External covering number at radius `√d * δ` is bounded above by the `δ`-mesh covering number
for `δ ≥ 0`. -/
private lemma externalCoveringNumber_le_meshCoverNumber {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt d * δ)) E ≤ meshCoverNumber δ E := by
  refine le_iInf₂ fun M hM ↦ ?_
  let c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k ↦ (m k : ℝ) * δ)
  let D : Set (EuclideanSpace ℝ (Fin d)) := (M.image c : Set _)
  have hcov : Metric.IsCover (Real.toNNReal (Real.sqrt d * δ)) E D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro y hy
    rcases mem_iUnion₂.mp (hM hy) with ⟨m, hm, hym⟩
    refine mem_iUnion₂.mpr ⟨c m, Finset.mem_coe.mpr (Finset.mem_image_of_mem c hm), ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg d) hδ)]
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ k : Fin d, dist (y k) (c m k) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      calc
        ∑ k : Fin d, dist (y k) (c m k) ^ 2 ≤ ∑ _k : Fin d, δ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hck : c m k = (m k : ℝ) * δ := rfl
          have hyk := hym k
          rw [hck, Real.dist_eq]
          exact sq_le_sq' (by linarith [abs_nonneg (y k - (m k : ℝ) * δ)])
            (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
        _ = (d : ℝ) * δ ^ 2 := by simp
    calc
      Real.sqrt (∑ k : Fin d, dist (y k) (c m k) ^ 2) ≤ Real.sqrt ((d : ℝ) * δ ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * Real.sqrt (δ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ = Real.sqrt d * δ := by rw [Real.sqrt_sq hδ]
  have hcard : D.encard ≤ (M.card : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le
  exact hcov.externalCoveringNumber_le_encard.trans hcard

/-- Every closed Euclidean ball of radius `δ > 0` is covered by at most `3 ^ d` cubes of the
`δ`-mesh. -/
private lemma isMeshCover_closedBall_three_pow {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ M : Finset (Fin d → ℤ), M.card ≤ 3 ^ d ∧ IsMeshCover δ (Metric.closedBall z δ) M := by
  let M : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun k : Fin d ↦ Finset.Icc (⌊z k / δ⌋ - 1) (⌊z k / δ⌋ + 1)
  refine ⟨M, ?_, fun y hy ↦ ?_⟩
  · rw [Fintype.card_piFinset]
    have h3 : ∀ k : Fin d, (Finset.Icc (⌊z k / δ⌋ - 1) (⌊z k / δ⌋ + 1)).card = 3 := fun k ↦ by
      rw [Int.card_Icc]
      ring_nf
      decide
    simp [h3]
  · have hy_cube : y ∈ closedCube z δ := closedBall_subset_closedCube z δ hy
    let q : Fin d → ℤ := fun k ↦ ⌊y k / δ⌋
    have hq_mem : q ∈ M := by
      rw [Fintype.mem_piFinset]
      intro k
      rw [Finset.mem_Icc]
      have hyk := hy_cube k
      have hdiv1 : z k / δ - 1 ≤ y k / δ := by
        rw [sub_le_iff_le_add]
        have := div_le_div_of_nonneg_right hyk.1 hδ.le
        rwa [sub_div, div_self hδ.ne', sub_le_iff_le_add] at this
      have hdiv2 : y k / δ ≤ z k / δ + 1 := by
        have := div_le_div_of_nonneg_right hyk.2 hδ.le
        rwa [add_div, div_self hδ.ne'] at this
      have hf1 : ⌊z k / δ - ((1 : ℤ) : ℝ)⌋ ≤ q k := Int.floor_mono (by simpa using hdiv1)
      have hf2 : q k ≤ ⌊z k / δ + ((1 : ℤ) : ℝ)⌋ := Int.floor_mono (by simpa using hdiv2)
      rw [Int.floor_sub_intCast] at hf1
      rw [Int.floor_add_intCast] at hf2
      exact ⟨hf1, hf2⟩
    refine mem_iUnion₂.mpr ⟨q, hq_mem, fun k ↦ ?_⟩
    have h1 : (q k : ℝ) ≤ y k / δ := Int.floor_le (y k / δ)
    have h2 : y k / δ < (q k : ℝ) + 1 := Int.lt_floor_add_one (y k / δ)
    exact ⟨(le_div_iff₀ hδ).mp h1, ((div_lt_iff₀ hδ).mp h2).le⟩

/-- Coercion of a finite sum in `ℕ∞` to `ℝ≥0∞`. -/
private lemma toENNReal_sum {α : Type*} (s : Finset α) (f : α → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

/-- Quantitative mesh-scale upper bound: for `b ≥ 2`, `s_d > 0`, and `0 < u ≤ s_d * b^(-n)`,
there exists `m ≥ 1` with `s_d * b^(-(n + m)) < u` and `b^(m - 1) ≤ (s_d * b^(-n)) / u`. -/
private lemma exists_mesh_scale_step {b : ℕ} (hb : 2 ≤ b) {s_d u : ℝ}
    (hu : 0 < u) (n : ℕ) (hle : u ≤ s_d * (b : ℝ) ^ (-(n : ℤ))) :
    ∃ m : ℕ, 1 ≤ m ∧ s_d * (b : ℝ) ^ (-(n + m : ℤ)) < u ∧
      (b : ℝ) ^ (m - 1) ≤ s_d * (b : ℝ) ^ (-(n : ℤ)) / u := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  let ratio : ℝ := s_d * (b : ℝ) ^ (-(n : ℤ)) / u
  have hratio_ge : 1 ≤ ratio := (one_le_div hu).mpr hle
  have hdiv_nonneg : 0 ≤ Real.log ratio / Real.log b :=
    div_nonneg (Real.log_nonneg hratio_ge) hlogb_pos.le
  let m : ℕ := ⌊Real.log ratio / Real.log b⌋₊ + 1
  refine ⟨m, Nat.le_add_left 1 _, ?_, ?_⟩
  · have hlt : Real.log ratio / Real.log b < (m : ℝ) := by
      simpa [m] using Nat.lt_floor_add_one (Real.log ratio / Real.log b)
    have hmul : Real.log ratio < (m : ℝ) * Real.log b := (div_lt_iff₀ hlogb_pos).mp hlt
    have hexp : ratio < (b : ℝ) ^ m := by
      rw [← Real.exp_log (zero_lt_one.trans_le hratio_ge), ← Real.rpow_natCast,
        Real.rpow_def_of_pos hb0, mul_comm (Real.log b) (m : ℝ)]
      exact Real.exp_lt_exp.mpr hmul
    have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb0 m
    have hzpow : (b : ℝ) ^ (-(n + m : ℤ)) = (b : ℝ) ^ (-(n : ℤ)) / (b : ℝ) ^ m := by
      have hadd : (-(n + m : ℤ)) = (-(n : ℤ)) + (-(m : ℤ)) := by omega
      rw [hadd, zpow_add₀ hb0.ne', zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [hzpow, ← mul_div_assoc]
    have h1 := (div_lt_iff₀ hu).mp hexp
    exact (div_lt_iff₀ hbm_pos).mpr (by linarith)
  · have hle_fl : ((m - 1 : ℕ) : ℝ) ≤ Real.log ratio / Real.log b := by
      simpa [m] using Nat.floor_le hdiv_nonneg
    have hmul : ((m - 1 : ℕ) : ℝ) * Real.log b ≤ Real.log ratio :=
      (le_div_iff₀ hlogb_pos).mp hle_fl
    change (b : ℝ) ^ (m - 1) ≤ ratio
    rw [← Real.exp_log (zero_lt_one.trans_le hratio_ge), ← Real.rpow_natCast,
      Real.rpow_def_of_pos hb0, mul_comm (Real.log b) ((m - 1 : ℕ) : ℝ)]
    exact Real.exp_le_exp.mpr hmul

/-- Converts a real upper bound `(b : ℝ) ^ m ≤ M * (R / r)` (`0 ≤ M`) into the `ℝ≥0` scaling
bound `A * (b : ℝ≥0) ^ ((α : ℝ) * m) ≤ A * Real.toNNReal M ^ (α : ℝ) * (R / r) ^ (α : ℝ)`. -/
private lemma nnreal_rpow_scale_bound {b m : ℕ} {M : ℝ} (hM : 0 ≤ M) {r R : ℝ≥0} {α A : ℝ≥0}
    (hα : 0 < α) (hbm : (b : ℝ) ^ m ≤ M * ((R : ℝ) / r)) :
    A * (b : ℝ≥0) ^ ((α : ℝ) * m) ≤ (A * Real.toNNReal M ^ (α : ℝ)) * (R / r) ^ (α : ℝ) := by
  have hnn : (b : ℝ≥0) ^ m ≤ Real.toNNReal M * (R / r) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hM]
    exact hbm
  have hpow : (b : ℝ≥0) ^ ((α : ℝ) * m) ≤ Real.toNNReal M ^ (α : ℝ) * (R / r) ^ (α : ℝ) := by
    rw [mul_comm (α : ℝ) (m : ℝ), NNReal.rpow_natCast_mul, ← NNReal.mul_rpow]
    exact NNReal.rpow_le_rpow hnn (NNReal.coe_pos.mpr hα).le
  calc
    A * (b : ℝ≥0) ^ ((α : ℝ) * m)
      ≤ A * (Real.toNNReal M ^ (α : ℝ) * (R / r) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow zero_le
    _ = (A * Real.toNNReal M ^ (α : ℝ)) * (R / r) ^ (α : ℝ) := by ring

/-- Direct criterion for bounding `Metric.assouadDim F` from base-$b$ mesh covering bounds on
a bounded subset `F ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem assouadDim_le_of_meshCover_bound {d b : ℕ} (hb : 2 ≤ b)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) {α : ℝ≥0} (hα : 0 < α)
    (hC : ∃ C : ℝ≥0, ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ F → ∀ ⦃n m : ℕ⦄, 1 ≤ n → 1 ≤ m →
      (meshCoverNumber ((b : ℝ) ^ (-(n + m : ℤ)))
        (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ F) : ℝ≥0∞) ≤ ↑(C * (b : ℝ≥0) ^ ((α : ℝ) * m))) :
    Metric.assouadDim F ≤ α := by
  rcases hC with ⟨C, hC⟩
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  let s_d : ℝ := Real.sqrt (max d 1 : ℕ)
  have hs_d_ge_one : 1 ≤ s_d := by simp [s_d]
  have hs_d_pos : 0 < s_d := zero_lt_one.trans_le hs_d_ge_one
  have hsqrt_d_le : Real.sqrt d ≤ s_d :=
    Real.sqrt_le_sqrt (by exact_mod_cast le_max_left d 1)
  classical
  have hF_tb : TotallyBounded F := Metric.IsBounded.totallyBounded_of_isDoubling hF
  obtain ⟨S, hS_fin, hS_cov⟩ :=
    Metric.totallyBounded_iff.mp hF_tb ((b : ℝ)⁻¹ / 2) (by positivity)
  let S' := hS_fin.toFinset.filter fun z ↦ (F ∩ Metric.ball z ((b : ℝ)⁻¹ / 2)).Nonempty
  let pick : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    if h : (F ∩ Metric.ball z ((b : ℝ)⁻¹ / 2)).Nonempty then h.some else z
  let T : Finset (EuclideanSpace ℝ (Fin d)) := S'.image pick
  have hT_sub : ∀ y ∈ T, y ∈ F := by
    intro y hyT
    rcases Finset.mem_image.mp hyT with ⟨z, hzS', rfl⟩
    have hzne : (F ∩ Metric.ball z ((b : ℝ)⁻¹ / 2)).Nonempty := (Finset.mem_filter.mp hzS').2
    dsimp [pick]; split_ifs; exact hzne.some_mem.1
  have hT_cov : F ⊆ ⋃ y ∈ T, closedCube y ((b : ℝ)⁻¹) := by
    intro w hwF
    rcases mem_iUnion₂.mp (hS_cov hwF) with ⟨z, hzS, hwz⟩
    have hzne : (F ∩ Metric.ball z ((b : ℝ)⁻¹ / 2)).Nonempty := ⟨w, hwF, hwz⟩
    have hzS' : z ∈ S' := Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr hzS, hzne⟩
    refine mem_iUnion₂.mpr ⟨pick z, Finset.mem_image_of_mem pick hzS', ?_⟩
    apply closedBall_subset_closedCube
    rw [Metric.mem_closedBall]
    have h1 : dist w z < (b : ℝ)⁻¹ / 2 := Metric.mem_ball.mp hwz
    have h2 : dist z (pick z) < (b : ℝ)⁻¹ / 2 := by
      have hp : pick z ∈ Metric.ball z ((b : ℝ)⁻¹ / 2) := by
        dsimp [pick]; split_ifs; exact hzne.some_mem.2
      rw [dist_comm]; exact Metric.mem_ball.mp hp
    linarith [dist_triangle w z (pick z)]
  let C₁ : ℝ≥0 := C * Real.toNNReal (s_d * (b : ℝ) ^ 2) ^ (α : ℝ)
  let C₂ : ℝ≥0 := ((T.card : ℝ≥0) * C) * Real.toNNReal (s_d * (b : ℝ)) ^ (α : ℝ)
  refine Metric.assouadDim_le_of_isAssouadHomogeneous (C := max C₁ C₂) (s := α) ?_
  intro x hxF r R hr hrR
  have hr_pos : (0 : ℝ) < r := hr
  have hR_pos : (0 : ℝ) < R := hr_pos.trans_le hrR
  rcases lt_or_ge (R : ℝ) (b : ℝ)⁻¹ with hR_lt | hR_ge
  · have hlogR_lt : Real.log R < -Real.log b := by
      simpa [Real.log_inv] using Real.log_lt_log hR_pos hR_lt
    have h1_lt_div : 1 < -Real.log R / Real.log b := (one_lt_div hlogb_pos).mpr (by linarith)
    let n : ℕ := ⌊-Real.log R / Real.log b⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ -Real.log R / Real.log b by
      simpa using h1_lt_div.le)
    have hbn_ge : (R : ℝ) ≤ (b : ℝ) ^ (-(n : ℤ)) := by
      have hmul : Real.log R ≤ -(n : ℝ) * Real.log b := by
        have := (le_div_iff₀ hlogb_pos).mp (Nat.floor_le (zero_le_one.trans h1_lt_div.le))
        linarith
      rw [← Real.exp_log hR_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hb0]
      push_cast; rw [mul_comm (Real.log b) (-(n : ℝ))]; exact Real.exp_le_exp.mpr hmul
    have hbn1_lt : (b : ℝ) ^ (-(n + 1 : ℤ)) < (R : ℝ) := by
      have hmul : -((n : ℝ) + 1) * Real.log b < Real.log R := by
        have := (div_lt_iff₀ hlogb_pos).mp (Nat.lt_floor_add_one (-Real.log R / Real.log b))
        linarith
      rw [← Real.exp_log hR_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hb0]
      push_cast; rw [mul_comm (Real.log b) (-((n : ℝ) + 1))]; exact Real.exp_lt_exp.mpr hmul
    have hr_le_bn : (r : ℝ) ≤ s_d * (b : ℝ) ^ (-(n : ℤ)) :=
      (show (r : ℝ) ≤ R from hrR).trans (hbn_ge.trans
        (le_mul_of_one_le_left (zpow_nonneg hb0.le _) hs_d_ge_one))
    obtain ⟨m, hm1, hδ_lt_r, hbm1_le⟩ :=
      exists_mesh_scale_step hb hr_pos n hr_le_bn
    let δ : ℝ := (b : ℝ) ^ (-(n + m : ℤ))
    have hδ_nn : 0 ≤ δ := zpow_nonneg hb0.le _
    have hrad_le : Real.toNNReal (Real.sqrt d * δ) ≤ r := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg d) hδ_nn)]
      exact (mul_le_mul_of_nonneg_right hsqrt_d_le hδ_nn).trans hδ_lt_r.le
    have hsub_ball : F ∩ Metric.closedBall x R ⊆ closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ F :=
      fun _ ⟨hyF, hyB⟩ ↦
        ⟨closedBall_subset_closedCube x _ (Metric.closedBall_subset_closedBall hbn_ge hyB), hyF⟩
    have hcov_chain :
        (Metric.externalCoveringNumber r (F ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
          (meshCoverNumber δ (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ F) : ℝ≥0∞) := by
      refine ENat.toENNReal_mono ?_
      calc
        Metric.externalCoveringNumber r (F ∩ Metric.closedBall x R)
          ≤ Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt d * δ))
              (F ∩ Metric.closedBall x R) := Metric.externalCoveringNumber_anti hrad_le
        _ ≤ Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt d * δ))
              (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ F) :=
            Metric.externalCoveringNumber_mono_set hsub_ball
        _ ≤ meshCoverNumber δ (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ F) :=
            externalCoveringNumber_le_meshCoverNumber hδ_nn _
    have hbm_le : (b : ℝ) ^ m ≤ (s_d * (b : ℝ) ^ 2) * ((R : ℝ) / r) := by
      have hbn_lt_bR : (b : ℝ) ^ (-(n : ℤ)) < (b : ℝ) * R := by
        have h1 : (b : ℝ) ^ (-(n + 1 : ℤ)) * b < (R : ℝ) * b :=
          mul_lt_mul_of_pos_right hbn1_lt hb0
        have heq : (b : ℝ) ^ (-(n + 1 : ℤ)) * b = (b : ℝ) ^ (-(n : ℤ)) := by
          rw [← zpow_add_one₀ hb0.ne']; ring_nf
        rwa [heq, mul_comm (R : ℝ) b] at h1
      have hpow_m : (b : ℝ) ^ m = (b : ℝ) * (b : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      calc
        (b : ℝ) ^ m = (b : ℝ) * (b : ℝ) ^ (m - 1) := hpow_m
        _ ≤ (b : ℝ) * (s_d * (b : ℝ) ^ (-(n : ℤ)) / r) :=
            mul_le_mul_of_nonneg_left hbm1_le hb0.le
        _ ≤ (b : ℝ) * (s_d * ((b : ℝ) * R) / r) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbn_lt_bR.le hs_d_pos.le)
                hr_pos.le) hb0.le
        _ = (s_d * (b : ℝ) ^ 2) * ((R : ℝ) / r) := by ring
    have hbound : C * (b : ℝ≥0) ^ ((α : ℝ) * m) ≤ max C₁ C₂ * (R / r) ^ (α : ℝ) :=
      (nnreal_rpow_scale_bound (by positivity) hα hbm_le).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) zero_le)
    exact hcov_chain.trans ((hC hxF hn1 hm1).trans (ENNReal.coe_le_coe.mpr hbound))
  · let r' : ℝ := min (r : ℝ) (b : ℝ)⁻¹
    have hr'_pos : 0 < r' := lt_min hr_pos (inv_pos.mpr hb0)
    have hr'_le_bn : r' ≤ s_d * (b : ℝ) ^ (-(1 : ℤ)) := by
      rw [zpow_neg_one]
      exact (min_le_right (r : ℝ) (b : ℝ)⁻¹).trans
        (le_mul_of_one_le_left (inv_nonneg.mpr hb0.le) hs_d_ge_one)
    obtain ⟨m, hm1, hδ_lt_r', hbm1_le⟩ :=
      exists_mesh_scale_step hb hr'_pos 1 hr'_le_bn
    let δ : ℝ := (b : ℝ) ^ (-(1 + m : ℤ))
    have hδ_nn : 0 ≤ δ := zpow_nonneg hb0.le _
    have hrad_le : Real.toNNReal (Real.sqrt d * δ) ≤ r := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg d) hδ_nn)]
      exact (mul_le_mul_of_nonneg_right hsqrt_d_le hδ_nn).trans
        (hδ_lt_r'.le.trans (min_le_left _ _))
    have hsub_union : F ∩ Metric.closedBall x R ⊆ ⋃ y ∈ T, (closedCube y ((b : ℝ)⁻¹) ∩ F) := by
      intro w ⟨hwF, _⟩
      rcases mem_iUnion₂.mp (hT_cov hwF) with ⟨y, hyT, hwy⟩
      exact mem_iUnion₂.mpr ⟨y, hyT, hwy, hwF⟩
    have hcov_chain :
        (Metric.externalCoveringNumber r (F ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
          ∑ y ∈ T, (meshCoverNumber δ (closedCube y ((b : ℝ) ^ (-(1 : ℤ))) ∩ F) : ℝ≥0∞) := by
      have h1 := (Metric.externalCoveringNumber_anti hrad_le).trans
        (externalCoveringNumber_le_meshCoverNumber hδ_nn (F ∩ Metric.closedBall x R))
      have h2 : meshCoverNumber δ (F ∩ Metric.closedBall x R) ≤
          ∑ y ∈ T, meshCoverNumber δ (closedCube y ((b : ℝ) ^ (-(1 : ℤ))) ∩ F) := by
        simpa [zpow_neg_one] using
          (meshCoverNumber_mono (δ := δ) hsub_union).trans (meshCoverNumber_biUnion_le δ T _)
      exact (ENat.toENNReal_mono (h1.trans h2)).trans_eq (toENNReal_sum T _)
    have hsum_le :
        (∑ y ∈ T, (meshCoverNumber δ (closedCube y ((b : ℝ) ^ (-(1 : ℤ))) ∩ F) : ℝ≥0∞)) ≤
          (↑(((T.card : ℝ≥0) * C) * (b : ℝ≥0) ^ ((α : ℝ) * m)) : ℝ≥0∞) := by
      calc
        ∑ y ∈ T, (meshCoverNumber δ (closedCube y ((b : ℝ) ^ (-(1 : ℤ))) ∩ F) : ℝ≥0∞)
          ≤ ∑ _y ∈ T, (↑(C * (b : ℝ≥0) ^ ((α : ℝ) * m)) : ℝ≥0∞) :=
            Finset.sum_le_sum fun y hyT ↦ hC (hT_sub y hyT) le_rfl hm1
        _ = (T.card : ℝ≥0∞) * ↑(C * (b : ℝ≥0) ^ ((α : ℝ) * m)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ↑(((T.card : ℝ≥0) * C) * (b : ℝ≥0) ^ ((α : ℝ) * m)) := by
            rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_assoc]
    have hinv_r'_le : 1 / r' ≤ (b : ℝ) * ((R : ℝ) / r) := by
      dsimp [r']
      rcases min_cases (r : ℝ) (b : ℝ)⁻¹ with ⟨hr'eq, _⟩ | ⟨hr'eq, _⟩
      · rw [hr'eq]
        have h1_le_bR : 1 ≤ (b : ℝ) * R := (inv_le_iff_one_le_mul₀' hb0).mp hR_ge
        calc
          1 / (r : ℝ) ≤ ((b : ℝ) * R) / r := div_le_div_of_nonneg_right h1_le_bR hr_pos.le
          _ = (b : ℝ) * ((R : ℝ) / r) := by ring
      · rw [hr'eq, one_div, inv_inv]
        have h1_le_Rr : 1 ≤ (R : ℝ) / r := (one_le_div hr_pos).mpr (by exact_mod_cast hrR)
        simpa using mul_le_mul_of_nonneg_left h1_le_Rr hb0.le
    have hbm_le : (b : ℝ) ^ m ≤ (s_d * (b : ℝ)) * ((R : ℝ) / r) := by
      have hpow_m : (b : ℝ) ^ m = (b : ℝ) * (b : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      calc
        (b : ℝ) ^ m = (b : ℝ) * (b : ℝ) ^ (m - 1) := hpow_m
        _ ≤ (b : ℝ) * (s_d * (b : ℝ) ^ (-(1 : ℤ)) / r') :=
            mul_le_mul_of_nonneg_left hbm1_le hb0.le
        _ = s_d * (1 / r') := by rw [zpow_neg_one]; field_simp [hb0.ne']
        _ ≤ s_d * ((b : ℝ) * ((R : ℝ) / r)) := mul_le_mul_of_nonneg_left hinv_r'_le hs_d_pos.le
        _ = (s_d * (b : ℝ)) * ((R : ℝ) / r) := by ring
    have hbound : ((T.card : ℝ≥0) * C) * (b : ℝ≥0) ^ ((α : ℝ) * m) ≤
        max C₁ C₂ * (R / r) ^ (α : ℝ) :=
      (nnreal_rpow_scale_bound (by positivity) hα hbm_le).trans
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) zero_le)
    exact hcov_chain.trans (hsum_le.trans (ENNReal.coe_le_coe.mpr hbound))

/-- Equivalence between base-$b$ mesh Assouad dimension and `Metric.assouadDim` on bounded subsets
of $\mathbb{R}^d$ ($d \ge 1$, $b \ge 2$). -/
theorem meshAssouadDim_eq_assouadDim {d b : ℕ} (hd : 1 ≤ d) (hb : 2 ≤ b)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    meshAssouadDim b F = Metric.assouadDim F := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun t ht ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp ht with ⟨α, hsα, hαt⟩
    have hsα_nn : s < α := by exact_mod_cast hsα
    have hα_pos : 0 < α := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hsα_nn
    let s_d : ℝ := Real.sqrt d
    have hs_d_ge_one : 1 ≤ s_d := by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      simpa [s_d] using Real.sqrt_le_sqrt h1
    have hs_d_pos : 0 < s_d := zero_lt_one.trans_le hs_d_ge_one
    have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
    have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
    let C' : ℝ≥0 := (3 : ℝ≥0) ^ d * C * Real.toNNReal s_d ^ (s : ℝ)
    have hmesh : ∃ C'' : ℝ≥0, ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ F →
        ∀ ⦃n m : ℕ⦄, 1 ≤ n → 1 ≤ m →
          (meshCoverNumber ((b : ℝ) ^ (-(n + m : ℤ)))
            (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ F) : ℝ≥0∞) ≤
              ↑(C'' * (b : ℝ≥0) ^ ((α : ℝ) * m)) := by
      refine ⟨C', fun x hxF n m hn1 hm1 ↦ ?_⟩
      let R₀ : ℝ := (b : ℝ) ^ (-(n : ℤ))
      let δ : ℝ := (b : ℝ) ^ (-(n + m : ℤ))
      have hR₀_pos : 0 < R₀ := zpow_pos hb0 _
      have hδ_pos : 0 < δ := zpow_pos hb0 _
      let r : ℝ≥0 := Real.toNNReal δ
      let R : ℝ≥0 := Real.toNNReal (s_d * R₀)
      have hr_pos : 0 < r := Real.toNNReal_pos.mpr hδ_pos
      have hr_le_R : r ≤ R := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hδ_pos.le,
          Real.coe_toNNReal _ (mul_nonneg hs_d_pos.le hR₀_pos.le)]
        exact (zpow_le_zpow_right₀ hb1.le (by omega)).trans
          (le_mul_of_one_le_left hR₀_pos.le hs_d_ge_one)
      have hsub_ball : closedCube x R₀ ∩ F ⊆ F ∩ Metric.closedBall x R := by
        intro y ⟨hyC, hyF⟩
        refine ⟨hyF, ?_⟩
        rw [Real.coe_toNNReal _ (mul_nonneg hs_d_pos.le hR₀_pos.le)]
        exact closedCube_subset_closedBall x hR₀_pos.le hyC
      have hext_le := (ENat.toENNReal_mono (Metric.externalCoveringNumber_mono_set hsub_ball)).trans
        (hC hxF hr_pos hr_le_R)
      have hne_top : Metric.externalCoveringNumber r (closedCube x R₀ ∩ F) ≠ ⊤ := by
        intro htop
        rw [htop, ENat.toENNReal_top] at hext_le
        exact absurd hext_le (not_le_of_gt ENNReal.coe_lt_top)
      let k : ℕ := (Metric.externalCoveringNumber r (closedCube x R₀ ∩ F)).toNat
      have hk_eq : (k : ℕ∞) = Metric.externalCoveringNumber r (closedCube x R₀ ∩ F) :=
        ENat.natCast_toNat hne_top
      have hlt_k1 : Metric.externalCoveringNumber r (closedCube x R₀ ∩ F) < (k + 1 : ℕ∞) := by
        rw [← hk_eq]; exact ENat.lt_add_one_iff (ENat.natCast_ne_top k) |>.mpr le_rfl
      simp only [Metric.externalCoveringNumber, iInf_lt_iff, exists_prop] at hlt_k1
      rcases hlt_k1 with ⟨D, hD_cov, hD_card⟩
      have hD_le : D.encard ≤ k := Order.le_of_lt_add_one (by exact_mod_cast hD_card)
      have hD_fin : D.Finite := Set.encard_lt_top_iff.mp (hD_le.trans_lt (ENat.natCast_lt_top k))
      let Dfin : Finset (EuclideanSpace ℝ (Fin d)) := hD_fin.toFinset
      have hDfin_card : (Dfin.card : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) := by
        have h1 : (Dfin.card : ℕ∞) = D.encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard, hD_fin.coe_toFinset]
        have h2 : (Dfin.card : ℕ∞) ≤ Metric.externalCoveringNumber r (closedCube x R₀ ∩ F) := by
          rw [h1, ← hk_eq]; exact hD_le
        exact (ENat.toENNReal_mono h2).trans hext_le
      choose Mf hMf_card hMf_cov using fun z : EuclideanSpace ℝ (Fin d) ↦
        isMeshCover_closedBall_three_pow hδ_pos z
      let M : Finset (Fin d → ℤ) := Dfin.biUnion Mf
      have hM_cov : IsMeshCover δ (closedCube x R₀ ∩ F) M := by
        intro y hy
        rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov
        rcases mem_iUnion₂.mp (hD_cov hy) with ⟨z, hzD, hyz⟩
        rw [Metric.mem_closedBall, Real.coe_toNNReal _ hδ_pos.le] at hyz
        rcases mem_iUnion₂.mp (hMf_cov z hyz) with ⟨q, hqM, hyq⟩
        exact mem_iUnion₂.mpr ⟨q, Finset.mem_biUnion.mpr ⟨z, hD_fin.mem_toFinset.mpr hzD, hqM⟩,
          hyq⟩
      have hM_card : M.card ≤ Dfin.card * 3 ^ d := by
        calc
          M.card ≤ ∑ z ∈ Dfin, (Mf z).card := Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ Dfin, 3 ^ d := Finset.sum_le_sum fun z _ ↦ hMf_card z
          _ = Dfin.card * 3 ^ d := by simp
      have hratio : R / r = Real.toNNReal s_d * (b : ℝ≥0) ^ m := by
        rw [← NNReal.coe_inj]
        push_cast
        rw [Real.coe_toNNReal _ (mul_nonneg hs_d_pos.le hR₀_pos.le),
          Real.coe_toNNReal _ hδ_pos.le, Real.coe_toNNReal _ hs_d_pos.le]
        have hdiv : R₀ / δ = (b : ℝ) ^ m := by
          dsimp [R₀, δ]
          rw [← zpow_sub₀ hb0.ne', show -(n : ℤ) - -(n + m : ℤ) = (m : ℤ) by ring, zpow_natCast]
        calc
          s_d * R₀ / δ = s_d * (R₀ / δ) := by ring
          _ = s_d * (b : ℝ) ^ m := by rw [hdiv]
      have hpow_le : (3 : ℝ≥0) ^ d * (C * (R / r) ^ (s : ℝ)) ≤ C' * (b : ℝ≥0) ^ ((α : ℝ) * m) := by
        rw [hratio, NNReal.mul_rpow]
        have h1 : ((b : ℝ≥0) ^ m) ^ (s : ℝ) ≤ ((b : ℝ≥0) ^ m) ^ (α : ℝ) :=
          NNReal.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))) (by exact_mod_cast hsα_nn.le)
        have h2 : ((b : ℝ≥0) ^ m) ^ (α : ℝ) = (b : ℝ≥0) ^ ((α : ℝ) * m) := by
          rw [← NNReal.rpow_natCast_mul, mul_comm (m : ℝ) (α : ℝ)]
        calc
          (3 : ℝ≥0) ^ d * (C * (Real.toNNReal s_d ^ (s : ℝ) * ((b : ℝ≥0) ^ m) ^ (s : ℝ)))
            = C' * ((b : ℝ≥0) ^ m) ^ (s : ℝ) := by dsimp [C']; ring
          _ ≤ C' * ((b : ℝ≥0) ^ m) ^ (α : ℝ) := mul_le_mul_of_nonneg_left h1 zero_le
          _ = C' * (b : ℝ≥0) ^ ((α : ℝ) * m) := by rw [h2]
      calc
        (meshCoverNumber δ (closedCube x R₀ ∩ F) : ℝ≥0∞)
          ≤ (M.card : ℝ≥0∞) := by simpa using ENat.toENNReal_mono (isMeshCover_le hM_cov)
        _ ≤ (Dfin.card * 3 ^ d : ℝ≥0∞) := by exact_mod_cast hM_card
        _ = ((3 : ℝ≥0) ^ d : ℝ≥0∞) * (Dfin.card : ℝ≥0∞) := by push_cast; ring
        _ ≤ ((3 : ℝ≥0) ^ d : ℝ≥0∞) * ↑(C * (R / r) ^ (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hDfin_card zero_le
        _ = ↑((3 : ℝ≥0) ^ d * (C * (R / r) ^ (s : ℝ))) := by push_cast; rfl
        _ ≤ ↑(C' * (b : ℝ≥0) ^ ((α : ℝ) * m)) := ENNReal.coe_le_coe.mpr hpow_le
    exact ((iInf₂_le α hα_pos).trans (iInf_le _ hmesh)).trans_lt hαt
  · refine le_iInf₂ fun α hα ↦ le_iInf fun hC ↦ ?_
    exact assouadDim_le_of_meshCover_bound hb hF hα hC

end MeshAssouad

end Papers.arxiv_2502_01140

end

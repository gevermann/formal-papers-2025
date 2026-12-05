module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyao Zhong, Jiabao Jin, Peng Cheng,
   Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, Jingkuan Song, "EnhanceGraph: A
   Continuously Enhanced Graph-based Index for High-dimensional Approximate Nearest Neighbor
   Search", arXiv:2506.13144, https://arxiv.org/abs/2506.13144. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_13144.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Voronoi Diagram and Self-Generated Query Geometry

Formalization of **Section 4.2** (`\label{appendix:self-generated}`, `main.tex:341-377`) of
`arXiv:2506.13144`:

- **Definition 4** (`main.tex:347-349`): Voronoi cell `voronoiCell D x_g` and Voronoi diagram
  `voronoiDiagram D`, together with nearest-neighbor characterization (`main.tex:357`), covering,
  closedness, and convexity in real inner product spaces (including `EuclideanSpace ℝ (Fin d)`).
- **Equation (1)** (`\label{eq:generated_vector}`, `main.tex:369-371`): self-generated query point
  `generatedQuery ω x_b x_k = ω • x_b + (1 - ω) • x_k`.
- **Bisector & Voronoi cell guarantees** (`main.tex:376`):
  - `dist_generatedQuery_lt_iff`: `dist x_e x_b < dist x_e x_k ↔ 1 / 2 < ω` (for `x_b ≠ x_k`).
  - `generatedQuery_notMem_voronoiCell_right`: controlling `ω > 0.5` ensures `x_e ∉ V_D(x_k)`.
  - `generatedQuery_mem_voronoiCell_of_midpoint`: when the cells `V_D(x_b)` and `V_D(x_k)` are
    adjacent across their midpoint and `ω ∈ [1 / 2, 1]`, convexity guarantees `x_e ∈ V_D(x_b)`.
  - `generatedQuery_mem_voronoiCell_of_nearestNeighbor`: when `x_k` is a nearest neighbor of `x_b`
    in `D \ {x_b}` and `ω ∈ [1 / 2, 1]`, `x_e ∈ V_D(x_b)` holds unconditionally.
- Concrete intended-domain witnesses in `EuclideanSpace ℝ (Fin 2)` (including `ω = 0.51` from
  Table 2, `main.tex:623`, and a non-adjacent sharpness witness).
-/

public section

namespace Papers.arxiv_2506_13144

section VoronoiBasic

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition 4 (Voronoi Cell)** (`main.tex:347-349`): the Voronoi cell `V_D(x_g)` of a site
`x_g` relative to a dataset `D` consists of all points `x` at least as close to `x_g` as to every
point `x_b ∈ D`. -/
def voronoiCell (D : Set X) (x_g : X) : Set X :=
  {x : X | ∀ x_b ∈ D, dist x_g x ≤ dist x_b x}

/-- **Definition 4 (Voronoi Diagram)** (`main.tex:347-349`): the collection `Vor(D)` of all
Voronoi cells `V_D(x_g)` for sites `x_g ∈ D`. -/
def voronoiDiagram (D : Set X) : Set (Set X) :=
  voronoiCell D '' D

/-- Membership characterization of `voronoiCell`. -/
theorem mem_voronoiCell_iff {D : Set X} {x_g x : X} :
    x ∈ voronoiCell D x_g ↔ ∀ x_b ∈ D, dist x_g x ≤ dist x_b x :=
  Iff.rfl

/-- Every site `x_g` lies in its own Voronoi cell `V_D(x_g)`. -/
theorem self_mem_voronoiCell (D : Set X) (x_g : X) : x_g ∈ voronoiCell D x_g := by
  intro x_b _
  rw [dist_self]
  exact dist_nonneg

/-- **Nearest-neighbor characterization of Voronoi cells** (`main.tex:357`): for a finite dataset
`D` and site `x_g ∈ D`, a query point `x` lies in `V_D(x_g)` iff `x_g` is a global nearest
neighbor of `x` in `D`. -/
theorem mem_voronoiCell_iff_isGlobalOptimum {D : Finset X} {x_g x : X} (hg : x_g ∈ D) :
    x ∈ voronoiCell (D : Set X) x_g ↔ IsGlobalOptimum D x x_g := by
  rw [isGlobalOptimum_iff]
  simp only [voronoiCell, Set.mem_ofPred_eq, Finset.mem_coe, hg, true_and]

/-- The Voronoi cells of a finite nonempty dataset cover the entire space. -/
theorem iUnion_voronoiCell_eq_univ {D : Finset X} (hD : D.Nonempty) :
    (⋃ x_g ∈ D, voronoiCell (D : Set X) x_g) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨x_g, hg⟩ := exists_isGlobalOptimum hD x
  exact ⟨x_g, hg.mem, (mem_voronoiCell_iff_isGlobalOptimum hg.mem).mpr hg⟩

/-- Every Voronoi cell is a closed set. -/
theorem isClosed_voronoiCell (D : Set X) (x_g : X) : IsClosed (voronoiCell D x_g) := by
  have heq : voronoiCell D x_g = ⋂ x_b ∈ D, {x : X | dist x_g x ≤ dist x_b x} := by
    ext x
    simp [voronoiCell]
  rw [heq]
  refine isClosed_biInter fun x_b _ ↦ ?_
  exact isClosed_le (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)

end VoronoiBasic

section GeneratedQueryNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Equation (1) (Self-Generated Query Point)** (`\label{eq:generated_vector}`,
`main.tex:369-371`): the affine combination `x_e = ω • x_b + (1 - ω) • x_k` along the line
connecting base point `x_b` and neighbor `x_k`. -/
def generatedQuery (ω : ℝ) (x_b x_k : E) : E :=
  ω • x_b + (1 - ω) • x_k

@[simp]
theorem generatedQuery_one (x_b x_k : E) : generatedQuery 1 x_b x_k = x_b := by
  simp [generatedQuery]

@[simp]
theorem generatedQuery_zero (x_b x_k : E) : generatedQuery 0 x_b x_k = x_k := by
  simp [generatedQuery]

/-- Distance from the generated query point `x_e` to the base point `x_b`. -/
theorem dist_generatedQuery_left (ω : ℝ) (x_b x_k : E) :
    dist (generatedQuery ω x_b x_k) x_b = |1 - ω| * dist x_b x_k := by
  rw [generatedQuery, dist_eq_norm, dist_eq_norm]
  have hsub : ω • x_b + (1 - ω) • x_k - x_b = (1 - ω) • (x_k - x_b) := by
    module
  rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]

/-- Distance from the generated query point `x_e` to the neighbor `x_k`. -/
theorem dist_generatedQuery_right (ω : ℝ) (x_b x_k : E) :
    dist (generatedQuery ω x_b x_k) x_k = |ω| * dist x_b x_k := by
  rw [generatedQuery, dist_eq_norm, dist_eq_norm]
  have hsub : ω • x_b + (1 - ω) • x_k - x_k = ω • (x_b - x_k) := by
    module
  rw [hsub, norm_smul, Real.norm_eq_abs]

/-- At `ω = 1 / 2`, `generatedQuery (1 / 2) x_b x_k` is equidistant from `x_b` and `x_k`, lying
on their perpendicular bisector (`main.tex:376`). -/
theorem dist_generatedQuery_half (x_b x_k : E) :
    dist (generatedQuery (1 / 2) x_b x_k) x_b = dist (generatedQuery (1 / 2) x_b x_k) x_k := by
  rw [dist_generatedQuery_left, dist_generatedQuery_right]
  norm_num

/-- Exact threshold characterization (`main.tex:376`): for distinct points `x_b ≠ x_k`, the
generated query point `x_e = ω • x_b + (1 - ω) • x_k` is strictly closer to `x_b` than to `x_k`
if and only if `ω > 1 / 2`. -/
theorem dist_generatedQuery_lt_iff {ω : ℝ} {x_b x_k : E} (hne : x_b ≠ x_k) :
    dist (generatedQuery ω x_b x_k) x_b < dist (generatedQuery ω x_b x_k) x_k ↔
      (1 / 2 : ℝ) < ω := by
  rw [dist_generatedQuery_left, dist_generatedQuery_right]
  have hd : 0 < dist x_b x_k := dist_pos.mpr hne
  rw [mul_lt_mul_iff_left₀ hd]
  have hsq : |1 - ω| < |ω| ↔ (1 - ω) ^ 2 < ω ^ 2 := by
    rw [← sq_lt_sq]
  rw [hsq]
  constructor <;> intro h <;> nlinarith

/-- **Voronoi cell exclusion guarantee** (`main.tex:376`): choosing `ω > 0.5` ensures that
`x_e = ω • x_b + (1 - ω) • x_k ∉ V_D(x_k)` whenever `x_b ∈ D` and `x_b ≠ x_k`. -/
theorem generatedQuery_notMem_voronoiCell_right {D : Set E} {ω : ℝ} {x_b x_k : E}
    (hb : x_b ∈ D) (hne : x_b ≠ x_k) (hω : (1 / 2 : ℝ) < ω) :
    generatedQuery ω x_b x_k ∉ voronoiCell D x_k := by
  intro hmem
  have hle : dist x_k (generatedQuery ω x_b x_k) ≤ dist x_b (generatedQuery ω x_b x_k) :=
    hmem x_b hb
  rw [dist_comm x_k _, dist_comm x_b _] at hle
  have hlt := (dist_generatedQuery_lt_iff hne).mpr hω
  linarith

/-- **Voronoi cell inclusion for the exact 1-nearest neighbor** (`main.tex:376`): if `x_k` is a
nearest neighbor of `x_b` in `D \ {x_b}` and `ω ∈ [1 / 2, 1]`, then `x_e ∈ V_D(x_b)`. -/
theorem generatedQuery_mem_voronoiCell_of_nearestNeighbor {D : Set E} {ω : ℝ} {x_b x_k : E}
    (hnn : ∀ z ∈ D, z ≠ x_b → dist x_b x_k ≤ dist x_b z)
    (hω_lo : (1 / 2 : ℝ) ≤ ω) (hω_hi : ω ≤ 1) :
    generatedQuery ω x_b x_k ∈ voronoiCell D x_b := by
  intro z hz
  by_cases hzb : z = x_b
  · subst hzb; exact le_rfl
  · have h1 : dist x_b (generatedQuery ω x_b x_k) = (1 - ω) * dist x_b x_k := by
      rw [dist_comm, dist_generatedQuery_left, abs_of_nonneg (by linarith)]
    have htri : dist x_b z ≤ dist x_b (generatedQuery ω x_b x_k) +
        dist (generatedQuery ω x_b x_k) z := dist_triangle _ _ _
    have hle : dist x_b x_k ≤ dist x_b z := hnn z hz hzb
    rw [dist_comm z _]
    have hd_nonneg : 0 ≤ dist x_b x_k := dist_nonneg
    nlinarith

/-- When `x_k` is a nearest neighbor of `x_b` in `D \ {x_b}`, `x_b ≠ x_k`, and `1 / 2 < ω ≤ 1`,
the base point `x_b` is the unique global nearest neighbor of `x_e` in `D`. -/
theorem generatedQuery_uniqueGlobalOptimum_of_nearestNeighbor {D : Finset E} {ω : ℝ} {x_b x_k : E}
    (hb : x_b ∈ D) (hne : x_b ≠ x_k)
    (hnn : ∀ z ∈ D, z ≠ x_b → dist x_b x_k ≤ dist x_b z)
    (hω_lo : (1 / 2 : ℝ) < ω) (hω_hi : ω ≤ 1) :
    IsUniqueGlobalOptimum D (generatedQuery ω x_b x_k) x_b := by
  refine isUniqueGlobalOptimum_iff.mpr ⟨hb, fun z hz hzb ↦ ?_⟩
  have h1 : dist x_b (generatedQuery ω x_b x_k) = (1 - ω) * dist x_b x_k := by
    rw [dist_comm, dist_generatedQuery_left, abs_of_nonneg (by linarith)]
  have htri : dist x_b z ≤ dist x_b (generatedQuery ω x_b x_k) +
      dist (generatedQuery ω x_b x_k) z := dist_triangle _ _ _
  have hle : dist x_b x_k ≤ dist x_b z := hnn z hz hzb
  have hd_pos : 0 < dist x_b x_k := dist_pos.mpr hne
  rw [dist_comm z _]
  nlinarith

end GeneratedQueryNormed

section VoronoiInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem dist_le_iff_inner_le (x_g x_b x : E) :
    dist x_g x ≤ dist x_b x ↔
      2 * @inner ℝ E _ x (x_b - x_g) ≤ ‖x_b‖ ^ 2 - ‖x_g‖ ^ 2 := by
  have hsq : dist x_g x ≤ dist x_b x ↔ dist x_g x ^ 2 ≤ dist x_b x ^ 2 := by
    constructor
    · intro h; nlinarith [dist_nonneg (x := x_g) (y := x), dist_nonneg (x := x_b) (y := x)]
    · intro h; nlinarith [dist_nonneg (x := x_g) (y := x), dist_nonneg (x := x_b) (y := x)]
  rw [hsq, dist_comm x_g x, dist_comm x_b x, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real x x_g, norm_sub_sq_real x x_b, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Every Euclidean (inner-product-space) Voronoi cell `V_D(x_g)` is convex (in particular for
`EuclideanSpace ℝ (Fin d)`). -/
theorem convex_voronoiCell (D : Set E) (x_g : E) : Convex ℝ (voronoiCell D x_g) := by
  intro x hx y hy a b ha hb hab x_b hxb
  have h1 := (dist_le_iff_inner_le x_g x_b x).mp (hx x_b hxb)
  have h2 := (dist_le_iff_inner_le x_g x_b y).mp (hy x_b hxb)
  rw [dist_le_iff_inner_le, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  nlinarith

/-- **Voronoi cell inclusion for adjacent cells** (`main.tex:376`): in a real inner product space
(such as `EuclideanSpace ℝ (Fin d)`), if the midpoint `generatedQuery (1 / 2) x_b x_k` lies in
`V_D(x_b)` (equivalently, `V_D(x_b)` and `V_D(x_k)` meet at the midpoint on their bisector) and
`ω ∈ [1 / 2, 1]`, then `generatedQuery ω x_b x_k ∈ V_D(x_b)`. -/
theorem generatedQuery_mem_voronoiCell_of_midpoint {D : Set E} {ω : ℝ} {x_b x_k : E}
    (hmid : generatedQuery (1 / 2) x_b x_k ∈ voronoiCell D x_b)
    (hω_lo : (1 / 2 : ℝ) ≤ ω) (hω_hi : ω ≤ 1) :
    generatedQuery ω x_b x_k ∈ voronoiCell D x_b := by
  have hconv : generatedQuery ω x_b x_k =
      (2 * ω - 1) • x_b + (2 - 2 * ω) • generatedQuery (1 / 2) x_b x_k := by
    simp only [generatedQuery]
    module
  rw [hconv]
  exact convex_voronoiCell D x_b (self_mem_voronoiCell D x_b) hmid
    (by linarith) (by linarith) (by linarith)

end VoronoiInnerProduct

section VoronoiEuclideanWitnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def vpt (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 ![a, b]

private theorem dist_vpt (a₁ b₁ a₂ b₂ : ℝ) :
    dist (vpt a₁ b₁) (vpt a₂ b₂) = Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [vpt, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]

private theorem vpt_ne_of_fst_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) : vpt a₁ b₁ ≠ vpt a₂ b₂ := by
  intro heq
  have h0 : (vpt a₁ b₁).ofLp 0 = (vpt a₂ b₂).ofLp 0 :=
    congrFun (congrArg WithLp.ofLp heq) 0
  exact h h0

private theorem vpt_ne_of_snd_ne {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) : vpt a₁ b₁ ≠ vpt a₂ b₂ := by
  intro heq
  have h1 : (vpt a₁ b₁).ofLp 1 = (vpt a₂ b₂).ofLp 1 :=
    congrFun (congrArg WithLp.ofLp heq) 1
  exact h h1

/-- **Intended-domain witness in `EuclideanSpace ℝ (Fin 2)` with `ω = 0.51`** (default Table 2
parameter, `main.tex:623`): on 4 non-collinear sites `{(0,0), (2,0), (0,3), (2,3)}`, the
self-generated query `x_e = 0.51 • (0,0) + 0.49 • (2,0)` satisfies both `x_e ∉ V_D((2,0))` and
`x_e ∈ V_D((0,0))` (indeed `(0,0)` is its unique global nearest neighbor). -/
theorem voronoi_generatedQuery_euclidean_witness :
    ∃ (D : Finset (EuclideanSpace ℝ (Fin 2)))
      (x_b x_k : EuclideanSpace ℝ (Fin 2)),
      D.card = 4 ∧
      x_b ∈ D ∧ x_k ∈ D ∧ x_b ≠ x_k ∧
      generatedQuery (51 / 100 : ℝ) x_b x_k ∉ voronoiCell (D : Set _) x_k ∧
      generatedQuery (51 / 100 : ℝ) x_b x_k ∈ voronoiCell (D : Set _) x_b ∧
      IsUniqueGlobalOptimum D (generatedQuery (51 / 100 : ℝ) x_b x_k) x_b := by
  let p₀ : Vec2 := vpt 0 0
  let p₁ : Vec2 := vpt 2 0
  let p₂ : Vec2 := vpt 0 3
  let p₃ : Vec2 := vpt 2 3
  have h01 : p₀ ≠ p₁ := vpt_ne_of_fst_ne (by norm_num)
  have h02 : p₀ ≠ p₂ := vpt_ne_of_snd_ne (by norm_num)
  have h03 : p₀ ≠ p₃ := vpt_ne_of_fst_ne (by norm_num)
  have h12 : p₁ ≠ p₂ := vpt_ne_of_fst_ne (by norm_num)
  have h13 : p₁ ≠ p₃ := vpt_ne_of_snd_ne (by norm_num)
  have h23 : p₂ ≠ p₃ := vpt_ne_of_fst_ne (by norm_num)
  let D : Finset Vec2 := {p₀, p₁, p₂, p₃}
  have hD_card : D.card = 4 := by simp [D, h01, h02, h03, h12, h13, h23]
  have hnn : ∀ z ∈ D, z ≠ p₀ → dist p₀ p₁ ≤ dist p₀ z := by
    intro z hz hne
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact le_rfl
    · rw [dist_vpt, dist_vpt]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [dist_vpt, dist_vpt]
      exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨D, p₀, p₁, hD_card, by simp [D], by simp [D], h01, ?_, ?_, ?_⟩
  · exact generatedQuery_notMem_voronoiCell_right (by simp [D]) h01 (by norm_num)
  · exact generatedQuery_mem_voronoiCell_of_nearestNeighbor
      (fun z hz hne ↦ hnn z (Finset.mem_coe.mp hz) hne) (by norm_num) (by norm_num)
  · exact generatedQuery_uniqueGlobalOptimum_of_nearestNeighbor (by simp [D]) h01 hnn
      (by norm_num) (by norm_num)

/-- **Sharpness witness for adjacency in `main.tex:376`**: when `x_k` is a non-adjacent neighbor
of `x_b` (here `D = {(0,0), (1,0), (3,0)}` with `x_b = (0,0)`, `x_k = (3,0)`, `ω = 3 / 5 > 1 / 2`),
`x_e = (6 / 5, 0)` avoids `V_D(x_k)` yet also lies outside `V_D(x_b)` because `(1,0)` intervenes. -/
theorem exists_generatedQuery_notMem_voronoiCell_left :
    ∃ (D : Finset (EuclideanSpace ℝ (Fin 2)))
      (x_b x_k : EuclideanSpace ℝ (Fin 2)),
      D.card = 3 ∧
      x_b ∈ D ∧ x_k ∈ D ∧ x_b ≠ x_k ∧
      generatedQuery (3 / 5 : ℝ) x_b x_k ∉ voronoiCell (D : Set _) x_k ∧
      generatedQuery (3 / 5 : ℝ) x_b x_k ∉ voronoiCell (D : Set _) x_b := by
  let p₀ : Vec2 := vpt 0 0
  let p₁ : Vec2 := vpt 1 0
  let p₂ : Vec2 := vpt 3 0
  have h01 : p₀ ≠ p₁ := vpt_ne_of_fst_ne (by norm_num)
  have h02 : p₀ ≠ p₂ := vpt_ne_of_fst_ne (by norm_num)
  have h12 : p₁ ≠ p₂ := vpt_ne_of_fst_ne (by norm_num)
  let D : Finset Vec2 := {p₀, p₁, p₂}
  have hxe : generatedQuery (3 / 5 : ℝ) p₀ p₂ = vpt (6 / 5) 0 := by
    ext i
    fin_cases i
    · simp [generatedQuery, p₀, p₂, vpt]; norm_num
    · simp [generatedQuery, p₀, p₂, vpt]
  refine ⟨D, p₀, p₂, by simp [D, h01, h02, h12], by simp [D], by simp [D], h02, ?_, ?_⟩
  · exact generatedQuery_notMem_voronoiCell_right (by simp [D]) h02 (by norm_num)
  · intro hmem
    have hle := hmem p₁ (by simp [D])
    rw [hxe, dist_vpt, dist_vpt] at hle
    have hlt : Real.sqrt ((1 - 6 / 5 : ℝ) ^ 2 + (0 - 0) ^ 2) <
        Real.sqrt ((0 - 6 / 5 : ℝ) ^ 2 + (0 - 0) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith

end VoronoiEuclideanWitnesses

end Papers.arxiv_2506_13144

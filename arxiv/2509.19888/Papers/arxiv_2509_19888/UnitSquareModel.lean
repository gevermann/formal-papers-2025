module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Sven Leyffer, Dominic
   Yang, "An Alternating Direction Method of Multipliers for Topology Optimization",
   arXiv:2509.19888 (v2), https://arxiv.org/abs/2509.19888v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Papers.arxiv_2509_19888.ContinuousProblem
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Unit-Square Mixed Dirichlet–Neumann Model Problem

This module formalizes the two-dimensional unit-square mixed Dirichlet–Neumann model geometry,
Sobolev boundary subspaces, slab Poincaré inequalities, structured `32 × 32` triangular mesh element
count, binary design nonconvexity, and non-degenerate weak elliptic state witnesses from Section 3
of Harsh Choudhary, Sven Leyffer, and Dominic Yang, *"An Alternating Direction Method of
Multipliers for Topology Optimization"* (`arXiv:2509.19888v2`), building on the general continuous
formulation in `Papers.arxiv_2509_19888.ContinuousProblem`.

## Main declarations

* **Unit-square geometry and boundary decomposition**:
  * `Papers.arxiv_2509_19888.unitSquareOpens`,
    `Papers.arxiv_2509_19888.westNorthDirichletBoundary`, and
    `Papers.arxiv_2509_19888.southEastNeumannBoundary`: open unit square `(0, 1)²` and
    decomposition of `∂((0, 1)²)` into the west–north Dirichlet edges
    `{0} × [0, 1] ∪ [0, 1] × {1}` and south–east Neumann edges `[0, 1] × {0} ∪ {1} × [0, 1]`
    (`unitSquareBoundary_eq_westNorth_union_southEast`, `westNorth_inter_southEast_eq_corners`).
  * `Papers.arxiv_2509_19888.card_uniformTriMesh_thirtyTwo`: exact element count `2048` of the
    uniform `32 × 32` structured triangular mesh on `[0, 1]²` (`h = 1 / 32`).
* **Mixed Dirichlet–Neumann Sobolev space and Poincaré inequalities**:
  * `Papers.arxiv_2509_19888.extendedUnitSquareOpens` and
    `Papers.arxiv_2509_19888.westNorthDirichletSubmodule`: closed Sobolev trial/test subspace
    `H¹_{Γ_D}((0, 1)²) ≤ W^{1,2}((0, 1)²)` vanishing in the trace sense on
    `westNorthDirichletBoundary` while remaining free on `southEastNeumannBoundary`, strictly
    containing `W^{1,2}_0((0, 1)²)` (`w1p0Submodule_le_westNorthDirichletSubmodule`,
    `w1p0Submodule_ne_westNorthDirichletSubmodule`).
  * `Papers.arxiv_2509_19888.poincare_w1p0Submodule_unitSquareOpens` and
    `Papers.arxiv_2509_19888.poincare_westNorthDirichletSubmodule_unitSquareOpens`: explicit
    `L²`–`H¹` Poincaré inequalities on `(0, 1)²` with constant `cP = 1`.
* **Nonconvexity and non-degenerate heat-sink witnesses**:
  * `Papers.arxiv_2509_19888.not_convex_setOf_isAdmissibleBinaryDesign_unitSquare`: nonconvexity
    of the binary BV design set on `(0, 1)²` for `1 ≤ vMax`.
  * `Papers.arxiv_2509_19888.exists_nondegenerate_continuousHeatSink_unitSquareOpens`,
    `Papers.arxiv_2509_19888.exists_nondegenerate_mixedHeatSink_unitSquareOpens`, and
    `Papers.arxiv_2509_19888.exists_nondegenerate_isContinuousHeatSinkOpt_unitSquareOpens`:
    concrete two-phase binary designs, nonzero weak elliptic states with strictly positive
    compliance, and a non-vacuous global optimizer of `IsContinuousHeatSinkOpt` on `(0, 1)²` under
    constant unit heating (`W^{1,2}_0` and mixed `westNorthDirichletSubmodule`).

## Source correspondence

* `sn-article.tex` (v2):
  * Section 1:
    `exists_nondegenerate_isContinuousHeatSinkOpt_unitSquareOpens`,
    `not_convex_setOf_isAdmissibleBinaryDesign_unitSquare`.
  * Section 3 (unit-square mixed Dirichlet–Neumann model geometry, boundary conditions, and
    `h = 1 / 32` triangular mesh, line 342): `unitSquareOpens`, `westNorthDirichletBoundary`,
    `southEastNeumannBoundary`, `unitSquareBoundary_eq_westNorth_union_southEast`,
    `westNorth_inter_southEast_eq_corners`, `card_uniformTriMesh_thirtyTwo`,
    `westNorthDirichletSubmodule`, `poincare_w1p0Submodule_unitSquareOpens`,
    `poincare_westNorthDirichletSubmodule_unitSquareOpens`,
    `exists_nondegenerate_continuousHeatSink_unitSquareOpens`,
    `exists_nondegenerate_mixedHeatSink_unitSquareOpens`,
    `exists_nondegenerate_isContinuousHeatSinkOpt_unitSquareOpens`.

## Formalization notes

* Mixed boundary condition representation: `westNorthDirichletSubmodule` models `H¹_{Γ_D}((0, 1)²)`
  as the `W^{1,2}((0, 1)²)`-closure of restrictions of `W^{1,2}_0((0, 2) × (-1, 1))` functions,
  enforcing homogeneous Dirichlet trace on the west–north edges `{0} × [0, 1] ∪ [0, 1] × {1}`
  while leaving the open south–east Neumann edges `(0, 1) × {0}` and `{1} × (0, 1)` free
  (`w1p0Submodule_ne_westNorthDirichletSubmodule`), and satisfying the explicit slab Poincaré bound
  `‖v‖_{L²} ≤ ‖∇v‖_{L²}` (`poincare_westNorthDirichletSubmodule_unitSquareOpens`).
* On `sn-article.tex` (v2), line 210, the prose repeats `\partial\Omega_D` where
  `\eqref{eq:original_prob_c}` and `\eqref{eq:original_prob_e}` specify `\partial\Omega_N`; here
  `westNorthDirichletBoundary` and `southEastNeumannBoundary` decompose `∂((0, 1)²)` up to their
  two corners `(0, 0)` and `(1, 1)` (`westNorth_inter_southEast_eq_corners`).
-/

@[expose] public section

namespace Papers.arxiv_2509_19888

open Optimization MeasureTheory Set TopologicalSpace FiniteElement.TaylorHood
open scoped Distributions ENNReal InnerProductSpace Matrix

/-! ### 4. Section 3 Unit-Square Mixed Boundary Geometry and Non-Degenerate Witness -/

section UnitSquareModelProblem

/-- The open unit square `(0, 1)² ⊂ Vec2` bundled as an element of `TopologicalSpace.Opens Vec2`. -/
def unitSquareOpens : Opens Vec2 := ⟨unitSquareOpen, isOpen_unitSquareOpen⟩

theorem unitSquareOpens_def : unitSquareOpens = ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ := rfl
@[simp, grind =] theorem coe_unitSquareOpens : (unitSquareOpens : Set Vec2) = unitSquareOpen := rfl
@[simp, grind =] theorem mem_unitSquareOpens_iff (x : Vec2) :
    x ∈ unitSquareOpens ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- West–north homogeneous Dirichlet boundary `{0} × [0, 1] ∪ [0, 1] × {1}` of the unit square
(`[0, 1]²` along its left `(0, y)` and top `(x, 1)` edges). -/
def westNorthDirichletBoundary : Set Vec2 := leftEdge ∪ topEdge

theorem westNorthDirichletBoundary_def : westNorthDirichletBoundary = leftEdge ∪ topEdge := rfl
@[simp, grind =] theorem mem_westNorthDirichletBoundary_iff (x : Vec2) :
    x ∈ westNorthDirichletBoundary ↔ x ∈ leftEdge ∨ x ∈ topEdge := Iff.rfl

/-- South–east homogeneous Neumann boundary `[0, 1] × {0} ∪ {1} × [0, 1]` complementing the
west–north Dirichlet edges on `∂((0, 1)²)`. -/
def southEastNeumannBoundary : Set Vec2 := bottomEdge ∪ rightEdge

theorem southEastNeumannBoundary_def : southEastNeumannBoundary = bottomEdge ∪ rightEdge := rfl
@[simp, grind =] theorem mem_southEastNeumannBoundary_iff (x : Vec2) :
    x ∈ southEastNeumannBoundary ↔ x ∈ bottomEdge ∨ x ∈ rightEdge := Iff.rfl

/-- Exact boundary decomposition of the unit square into the west–north Dirichlet boundary and the
south–east Neumann boundary. -/
theorem unitSquareBoundary_eq_westNorth_union_southEast :
    unitSquareBoundary = westNorthDirichletBoundary ∪ southEastNeumannBoundary := by
  rw [unitSquareBoundary_eq_union, westNorthDirichletBoundary_def, southEastNeumannBoundary_def]
  ext x; simp only [mem_union]; tauto

/-- The closed west–north Dirichlet and south–east Neumann boundary portions meet solely at the two
transition corners `(0, 0)` and `(1, 1)`. -/
theorem westNorth_inter_southEast_eq_corners :
    westNorthDirichletBoundary ∩ southEastNeumannBoundary = {vec2 0 0, vec2 1 1} := by
  ext x
  simp only [mem_inter_iff, mem_westNorthDirichletBoundary_iff, mem_southEastNeumannBoundary_iff,
    mem_leftEdge_iff, mem_topEdge_iff, mem_bottomEdge_iff, mem_rightEdge_iff, mem_Icc,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, _⟩ | ⟨_, hx1⟩, ⟨_, hy0⟩ | ⟨hx1', _⟩⟩
    · left; rw [← vec2_eta x, hx0, hy0]
    · linarith
    · linarith
    · right; rw [← vec2_eta x, hx1', hx1]
  · rintro (rfl | rfl) <;> norm_num [vec2_zero, vec2_one]

/-- The uniform `32 × 32` structured triangular mesh of `[0, 1]²` with grid spacing `h = 1 / 32` has
exact element count `2048`. -/
theorem card_uniformTriMesh_thirtyTwo : (uniformTriMesh 32 (by positivity)).card = 2048 := by
  rw [card_uniformTriMesh]; norm_num

/-- Slab Poincaré inequality on `W^{1,2}_0(unitSquareOpens)` with explicit constant `cP = 1`:
every `v ∈ W^{1,2}_0((0, 1)²)` satisfies `‖v‖_{L²((0, 1)²)} ≤ 1 * ‖∇v‖_{L²((0, 1)²)}`. -/
theorem poincare_w1p0Submodule_unitSquareOpens :
    ∀ v : TauCeti.W1p0 volume unitSquareOpens 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2)‖ ≤
        1 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens 2)‖ := fun v ↦ by
  have hslab : ∀ x ∈ (unitSquareOpens : Set Vec2), x (0 : Fin 2) ∈ Icc (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩
  simpa using TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab v.2

/-- Nonconvexity of the binary design feasible set on `(0, 1)²` when `1 ≤ vMax`: both `w = 0` and
`w = 1` are admissible binary designs, whereas their midpoint `(1 / 2) • 0 + (1 / 2) • 1` takes the
non-binary value `1 / 2` throughout `(0, 1)²`. -/
theorem not_convex_setOf_isAdmissibleBinaryDesign_unitSquare {vMax : ℝ} (hv : 1 ≤ vMax) :
    ¬ Convex ℝ {w : Vec2 → ℝ | IsAdmissibleBinaryDesign volume unitSquareOpens vMax w} := by
  intro hconv
  have hw0 : IsAdmissibleBinaryDesign volume unitSquareOpens vMax 0 :=
    isAdmissibleBinaryDesign_zero volume unitSquareOpens (zero_le_one.trans hv)
  have hw1 : IsAdmissibleBinaryDesign volume unitSquareOpens vMax (fun _ ↦ 1) := by
    refine ⟨integrableOn_const (hs := by simp), fun _ _ ↦ isBinary_one, ?_, by simp⟩
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simpa [Measure.real, coe_unitSquareOpens, volume_unitSquareOpen] using hv
  have hmid := hconv hw0 hw1 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hx : vec2 (1 / 2) (1 / 2) ∈ unitSquareOpens := by
    rw [mem_unitSquareOpens_iff]; norm_num [vec2_zero, vec2_one]
  have hbin := (isBinary_iff _).mp (hmid.2.1 (vec2 (1 / 2) (1 / 2)) hx)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hbin
  norm_num at hbin

private lemma closedBall_coord_bounds {x c : Vec2} {r : ℝ} (hx : x ∈ Metric.closedBall c r) :
    |x 0 - c 0| ≤ r ∧ |x 1 - c 1| ≤ r := by
  rw [Metric.mem_closedBall] at hx
  exact ⟨by simpa [Real.dist_eq] using (PiLp.dist_apply_le x c (0 : Fin 2)).trans hx,
    by simpa [Real.dist_eq] using (PiLp.dist_apply_le x c (1 : Fin 2)).trans hx⟩

private lemma setIntegral_indicator_one_eq_measureReal_inter {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ ι)) (Ω : Opens (EuclideanSpace ℝ ι))
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    ∫ x in Ω, s.indicator (1 : EuclideanSpace ℝ ι → ℝ) x ∂μ = μ.real (s ∩ Ω) := by
  rw [integral_indicator hs]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply hs]

private lemma aestronglyMeasurable_isotropicMatrix {ι : Type*} [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {Ω : Opens (EuclideanSpace ℝ ι)}
    {κ : EuclideanSpace ℝ ι → ℝ} (hκ : AEStronglyMeasurable κ (μ.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) (μ.restrict Ω) :=
  (continuous_id.smul continuous_const).comp_aestronglyMeasurable hκ

private lemma uniformlyEllipticOn_of_scalar_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} {κ : EuclideanSpace ℝ ι → ℝ} {kMin kMax : ℝ}
    (hkMin : 0 < kMin) (hκ_bounds : ∀ x ∈ Ω, kMin ≤ κ x ∧ κ x ≤ kMax) :
    TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι))
      (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) kMin (max kMin kMax) :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one (Ω : Set (EuclideanSpace ℝ ι)) κ hkMin
    (le_max_left kMin kMax) fun x hx ↦
      ⟨(hκ_bounds x hx).1, (hκ_bounds x hx).2.trans (le_max_right kMin kMax)⟩

private lemma quarterBall_admissible_unitSquareOpens :
    let c₁ : Vec2 := vec2 (1 / 4) (1 / 4)
    let c₂ : Vec2 := vec2 (3 / 4) (3 / 4)
    let B₁ : Set Vec2 := Metric.ball c₁ (1 / 5)
    let w : Vec2 → ℝ := B₁.indicator 1
    Metric.closedBall c₁ (1 / 5) ⊆ unitSquareOpens ∧
      IsAdmissibleBinaryDesign volume unitSquareOpens (1 / 2) w ∧
      (c₁ ∈ unitSquareOpens ∧ w c₁ = 1) ∧
      (c₂ ∈ unitSquareOpens ∧ w c₂ = 0) ∧
      0 < ∫ x in unitSquareOpens, w x ∂(volume : Measure Vec2) := by
  let c₁ : Vec2 := vec2 (1 / 4) (1 / 4)
  let c₂ : Vec2 := vec2 (3 / 4) (3 / 4)
  let B₁ : Set Vec2 := Metric.ball c₁ (1 / 5)
  let B₂ : Set Vec2 := Metric.ball c₂ (1 / 5)
  let w : Vec2 → ℝ := B₁.indicator 1
  have hcb₁ : Metric.closedBall c₁ (1 / 5) ⊆
      {x : Vec2 | x 0 ∈ Icc (1 / 20 : ℝ) (9 / 20) ∧ x 1 ∈ Icc (1 / 20 : ℝ) (9 / 20)} :=
    fun x hx ↦ by
      obtain ⟨hd0, hd1⟩ := closedBall_coord_bounds hx
      simp only [c₁, vec2_zero, vec2_one, abs_le] at hd0 hd1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcb₁_open : Metric.closedBall c₁ (1 / 5) ⊆ unitSquareOpens := fun x hx ↦ by
    obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ := hcb₁ hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB₁_open : B₁ ⊆ unitSquareOpens := Metric.ball_subset_closedBall.trans hcb₁_open
  have hB₂_box : B₂ ⊆
      {x : Vec2 | x 0 ∈ Icc (11 / 20 : ℝ) (19 / 20) ∧ x 1 ∈ Icc (11 / 20 : ℝ) (19 / 20)} :=
    fun x hx ↦ by
      obtain ⟨hd0, hd1⟩ := closedBall_coord_bounds (Metric.ball_subset_closedBall hx)
      simp only [c₂, vec2_zero, vec2_one, abs_le] at hd0 hd1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB₂_open : B₂ ⊆ unitSquareOpens := fun x hx ↦ by
    obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ := hB₂_box hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    linarith [(hcb₁ (Metric.ball_subset_closedBall hx₁)).1.2, (hB₂_box hx₂).1.1]
  have hpre_ball : (· + (c₁ - c₂)) ⁻¹' B₁ = B₂ := by
    ext x; simp only [mem_preimage, B₁, B₂, Metric.mem_ball, dist_eq_norm]
    have heq : x + (c₁ - c₂) - c₁ = x - c₂ := by abel
    rw [heq]
  have hvol_two : (volume : Measure Vec2) B₁ + (volume : Measure Vec2) B₁ ≤ 1 := by
    calc (volume : Measure Vec2) B₁ + (volume : Measure Vec2) B₁
        = (volume : Measure Vec2) B₁ + (volume : Measure Vec2) B₂ := by
          rw [← hpre_ball, measure_preimage_add_right]
      _ = (volume : Measure Vec2) (B₁ ∪ B₂) :=
          (measure_union hdisj Metric.isOpen_ball.measurableSet).symm
      _ ≤ (volume : Measure Vec2) unitSquareOpen := measure_mono (union_subset hB₁_open hB₂_open)
      _ = 1 := volume_unitSquareOpen
  have hB₁_inter : B₁ ∩ unitSquareOpens = B₁ := inter_eq_self_of_subset_left hB₁_open
  have hB₁_fin : (volume : Measure Vec2) (B₁ ∩ unitSquareOpens) ≠ ⊤ := by
    rw [hB₁_inter]; exact measure_ball_lt_top.ne
  have hB₁_real_le : (volume : Measure Vec2).real (B₁ ∩ unitSquareOpens) ≤ 1 / 2 := by
    rw [hB₁_inter]
    have hsum : (volume : Measure Vec2).real B₁ + (volume : Measure Vec2).real B₁ ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_add measure_ball_lt_top.ne measure_ball_lt_top.ne]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hvol_two).trans (by norm_num)
    linarith
  have hB₁_perim : TauCeti.perimeter volume unitSquareOpens B₁ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (TauCeti.perimeter_mono (le_top : unitSquareOpens ≤ ⊤))
    rw [TauCeti.perimeter_ball (by positivity : (0 : ℝ) < 1 / 5)]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
  have hc₁_mem : c₁ ∈ B₁ := Metric.mem_ball_self (by positivity)
  have hc₂_mem : c₂ ∈ B₂ := Metric.mem_ball_self (by positivity)
  refine ⟨hcb₁_open, (isAdmissibleBinaryDesign_indicator_one Metric.isOpen_ball.measurableSet
    hB₁_fin).mpr ⟨hB₁_real_le, hB₁_perim⟩, ⟨hB₁_open hc₁_mem, Set.indicator_of_mem hc₁_mem _⟩,
    ⟨hB₂_open hc₂_mem, Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hc₂_mem) _⟩, ?_⟩
  rw [setIntegral_indicator_one_eq_measureReal_inter volume unitSquareOpens
    Metric.isOpen_ball.measurableSet, hB₁_inter]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume c₁ (by positivity)).ne'
    measure_ball_lt_top.ne

private lemma exists_nonzero_w1p0_pairing_unit_source
    {F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2))}
    (hF_ae : ∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1) :
    ∃ v : TauCeti.W1p0 volume unitSquareOpens 2,
      0 < ∫ x in unitSquareOpens,
        F x * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2) x
          ∂(volume : Measure Vec2) := by
  let c₁ : Vec2 := vec2 (1 / 4) (1 / 4)
  obtain ⟨hcb₁_open, _, _, _, _⟩ := quarterBall_admissible_unitSquareOpens
  let θ : ContDiffBump c₁ := ⟨1 / 10, 1 / 5, by positivity, by norm_num⟩
  have htsupp : tsupport (θ : Vec2 → ℝ) ⊆ unitSquareOpens := by
    rw [θ.tsupport_eq]; exact hcb₁_open
  let φ : 𝓓(unitSquareOpens, ℝ) := ⟨θ, θ.contDiff, θ.hasCompactSupport, htsupp⟩
  let vφ : TauCeti.W1p0 volume unitSquareOpens 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpens 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  refine ⟨vφ, ?_⟩
  have hpair_eq : ∫ x in unitSquareOpens,
      F x * TauCeti.W1p.value (vφ : TauCeti.W1p volume unitSquareOpens 2) x
        ∂(volume : Measure Vec2) =
      ∫ x in unitSquareOpens, (θ : Vec2 → ℝ) x ∂(volume : Measure Vec2) := by
    refine integral_congr_ae ?_
    filter_upwards [hF_ae, TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hxF hxφ
    change F x * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpens 2 φ) x = θ x
    rw [hxF, hxφ, one_mul]; rfl
  let B_in : Set Vec2 := Metric.ball c₁ (1 / 10)
  have hBin_sub : B_in ⊆ unitSquareOpens :=
    (Metric.ball_subset_ball (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)).trans
      (Metric.ball_subset_closedBall.trans hcb₁_open)
  have hθ_int : IntegrableOn (θ : Vec2 → ℝ) unitSquareOpens volume :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).integrableOn
  rw [hpair_eq]
  have hle1 : ∫ x in B_in, (1 : ℝ) ∂(volume : Measure Vec2) ≤
      ∫ x in B_in, (θ : Vec2 → ℝ) x ∂(volume : Measure Vec2) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hθ_int.mono_set hBin_sub) Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    exact (θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)).ge
  have hle2 : ∫ x in B_in, (θ : Vec2 → ℝ) x ∂(volume : Measure Vec2) ≤
      ∫ x in unitSquareOpens, (θ : Vec2 → ℝ) x ∂(volume : Measure Vec2) :=
    setIntegral_mono_set hθ_int (Filter.Eventually.of_forall fun x ↦ θ.nonneg' x)
      (Filter.Eventually.of_forall hBin_sub)
  have hBin_pos : 0 < ∫ x in B_in, (1 : ℝ) ∂(volume : Measure Vec2) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume c₁ (by positivity)).ne'
      measure_ball_lt_top.ne
  exact hBin_pos.trans_le (hle1.trans hle2)

private lemma compliance_pos_of_nonzero_state
    {V_D : Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2)}
    (hcP : ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2)‖ ≤
        1 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens 2)‖)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    {w : Vec2 → ℝ} (hw_adm : IsAdmissibleBinaryDesign volume unitSquareOpens (1 / 2) w)
    {F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2))}
    {u : V_D} (hu : IsWeakMixedEllipticState V_D (twoMaterialConductivity k₀ k₁ ∘ w) F u)
    (hu_ne : u ≠ 0) :
    0 < continuousCompliance F (u : TauCeti.W1p volume unitSquareOpens 2) := by
  have hell := uniformlyEllipticOn_of_scalar_bounds (lt_min hk₀ hk₁)
    fun x hx ↦ twoMaterialConductivity_mem_Icc ((hw_adm.2.1 x hx).mem_Icc)
  have hcont : Continuous (twoMaterialConductivity k₀ k₁) := by
    rw [show twoMaterialConductivity k₀ k₁ = fun θ ↦ k₀ * (1 - θ) + k₁ * θ from
      funext (twoMaterialConductivity_def k₀ k₁)]
    fun_prop
  have ha := aestronglyMeasurable_isotropicMatrix
    (hcont.comp_aestronglyMeasurable hw_adm.1.aestronglyMeasurable)
  have hcoer := hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (gamma := 0)
    ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (hcP u)
  rw [hu.continuousCompliance_eq_energyFormH1]
  have hnorm_pos : 0 < ‖(u : TauCeti.W1p volume unitSquareOpens 2)‖ :=
    norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr hu_ne)
  have hmin_pos : 0 < min k₀ k₁ / (1 ^ 2 + 1) := by
    have : 0 < min k₀ k₁ := lt_min hk₀ hk₁
    positivity
  exact (mul_pos hmin_pos (pow_pos hnorm_pos 2)).trans_le hcoer

private lemma nondegenerate_heatSink_witness_of_subspace
    {V_D : Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2)}
    (hV_closed : IsClosed (V_D : Set (TauCeti.W1p volume unitSquareOpens 2)))
    (hw1p0_le : TauCeti.w1p0Submodule volume unitSquareOpens 2 ≤ V_D)
    (hcP : ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2)‖ ≤
        1 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens 2)‖)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) :
    ∃ (w : Vec2 → ℝ) (F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2))),
      (∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1) ∧
      IsAdmissibleBinaryDesign volume unitSquareOpens (1 / 2) w ∧
      (∃ x₁ ∈ unitSquareOpens, w x₁ = 1) ∧
      (∃ x₀ ∈ unitSquareOpens, w x₀ = 0) ∧
      0 < (∫ x in unitSquareOpens, w x ∂(volume : Measure Vec2)) ∧
      (∃! u : V_D,
        IsWeakMixedEllipticState V_D
          (twoMaterialConductivity k₀ k₁ ∘ w) F u) ∧
      ∀ u : V_D,
        IsWeakMixedEllipticState V_D
          (twoMaterialConductivity k₀ k₁ ∘ w) F u →
          u ≠ 0 ∧ 0 < continuousCompliance F (u : TauCeti.W1p volume unitSquareOpens 2) := by
  let c₁ : Vec2 := vec2 (1 / 4) (1 / 4)
  let c₂ : Vec2 := vec2 (3 / 4) (3 / 4)
  let w : Vec2 → ℝ := (Metric.ball c₁ (1 / 5)).indicator 1
  obtain ⟨_, hw_adm, ⟨hc₁_in, hw_one⟩, ⟨hc₂_in, hw_zero⟩, hw_pos⟩ :=
    quarterBall_admissible_unitSquareOpens
  have _ : Fact ((volume : Measure Vec2) (unitSquareOpens : Set Vec2) < ⊤) := ⟨by simp⟩
  have hF_memLp : MemLp (fun _ : Vec2 ↦ (1 : ℝ)) 2
      ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2)) := memLp_const (1 : ℝ)
  let F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2)) :=
    hF_memLp.toLp (fun _ ↦ 1)
  have hF_ae : ∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1 :=
    hF_memLp.coeFn_toLp
  have hexists := hw_adm.existsUnique_weakState V_D hV_closed ⟨1, zero_lt_one, hcP⟩ hk₀ hk₁ F
  obtain ⟨vφ, hvφ_pos⟩ := exists_nonzero_w1p0_pairing_unit_source hF_ae
  let vφ_sub : V_D := ⟨(vφ : TauCeti.W1p volume unitSquareOpens 2), hw1p0_le vφ.2⟩
  refine ⟨w, F, hF_ae, hw_adm, ⟨c₁, hc₁_in, hw_one⟩, ⟨c₂, hc₂_in, hw_zero⟩,
    hw_pos, hexists, fun u hu ↦ ?_⟩
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hcoe0 : (u : TauCeti.W1p volume unitSquareOpens 2) = 0 := by rw [hu0]; rfl
    have hpair : ∫ x in unitSquareOpens, F x *
        TauCeti.W1p.value (vφ : TauCeti.W1p volume unitSquareOpens 2) x
          ∂(volume : Measure Vec2) = 0 :=
      (hu vφ_sub).symm.trans ((congrArg
        (fun z : TauCeti.W1p volume unitSquareOpens 2 ↦
          TauCeti.PDE.energyFormH1
            (fun x ↦ (twoMaterialConductivity k₀ k₁ ∘ w) x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            0 0 z (vφ_sub : TauCeti.W1p volume unitSquareOpens 2)) hcoe0).trans
        (TauCeti.PDE.energyFormH1_zero_left _ 0 0 _))
    exact hvφ_pos.ne' hpair
  exact ⟨hu_ne, compliance_pos_of_nonzero_state hcP hk₀ hk₁ hw_adm hu hu_ne⟩

/-- Concrete non-degenerate continuous heat-sink witness on the unit square `(0, 1)²` under a
constant unit heat source `f = 1`: for any positive two-material conductivities `0 < k₀, k₁`, there
exists a genuinely two-phase admissible binary design `w` (attaining both `0` and `1` inside
`(0, 1)²` with `0 < ∫_{(0, 1)²} w ≤ 1 / 2` and finite perimeter) and a unique weak elliptic state
`u ∈ W^{1,2}_0((0, 1)²)` satisfying `u ≠ 0` and strictly positive compliance
`0 < continuousCompliance F u`. -/
theorem exists_nondegenerate_continuousHeatSink_unitSquareOpens {k₀ k₁ : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) :
    ∃ (w : Vec2 → ℝ) (F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2))),
      (∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1) ∧
      IsAdmissibleBinaryDesign volume unitSquareOpens (1 / 2) w ∧
      (∃ x₁ ∈ unitSquareOpens, w x₁ = 1) ∧
      (∃ x₀ ∈ unitSquareOpens, w x₀ = 0) ∧
      0 < (∫ x in unitSquareOpens, w x ∂(volume : Measure Vec2)) ∧
      (∃! u : TauCeti.W1p0 volume unitSquareOpens 2,
        IsWeakMixedEllipticState (TauCeti.w1p0Submodule volume unitSquareOpens 2).toSubmodule
          (twoMaterialConductivity k₀ k₁ ∘ w) F u) ∧
      ∀ u : TauCeti.W1p0 volume unitSquareOpens 2,
        IsWeakMixedEllipticState (TauCeti.w1p0Submodule volume unitSquareOpens 2).toSubmodule
          (twoMaterialConductivity k₀ k₁ ∘ w) F u →
          u ≠ 0 ∧ 0 < continuousCompliance F (u : TauCeti.W1p volume unitSquareOpens 2) :=
  nondegenerate_heatSink_witness_of_subspace
    (TauCeti.w1p0Submodule volume unitSquareOpens 2).isClosed
    (le_rfl : TauCeti.w1p0Submodule volume unitSquareOpens 2 ≤
      TauCeti.w1p0Submodule volume unitSquareOpens 2)
    poincare_w1p0Submodule_unitSquareOpens hk₀ hk₁

/-- Extended open rectangle `(0, 2) × (-1, 1) ⊂ Vec2` containing `(0, 1)²` and its open
south–east Neumann edges `(0, 1) × {0}` and `{1} × (0, 1)` in its interior while excluding the
entire west–north Dirichlet boundary `{0} × [0, 1] ∪ [0, 1] × {1}`. -/
def extendedUnitSquareOpens : Opens Vec2 :=
  ⟨{x : Vec2 | x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (-1 : ℝ) 1},
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))⟩

theorem extendedUnitSquareOpens_def :
    extendedUnitSquareOpens =
      ⟨{x : Vec2 | x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (-1 : ℝ) 1},
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
          (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))⟩ := rfl

@[simp, grind =] theorem mem_extendedUnitSquareOpens_iff (x : Vec2) :
    x ∈ extendedUnitSquareOpens ↔ x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

/-- Inclusion `(0, 1)² ≤ (0, 2) × (-1, 1)`. -/
theorem unitSquareOpens_le_extendedUnitSquareOpens :
    unitSquareOpens ≤ extendedUnitSquareOpens := fun _ hx ↦
  ⟨⟨hx.1.1, hx.1.2.trans (by norm_num)⟩, ⟨(by norm_num : (-1 : ℝ) < 0).trans hx.2.1, hx.2.2⟩⟩

/-- Mixed Dirichlet–Neumann Sobolev subspace `H¹_{Γ_D}((0, 1)²) ≤ W^{1,2}((0, 1)²)` of functions
vanishing in the trace sense on `westNorthDirichletBoundary = {0} × [0, 1] ∪ [0, 1] × {1}` while
remaining free on `southEastNeumannBoundary`, constructed as the `W^{1,2}((0, 1)²)`-closure of
restrictions of `W^{1,2}_0((0, 2) × (-1, 1))` functions. -/
noncomputable def westNorthDirichletSubmodule :
    ClosedSubmodule ℝ (TauCeti.W1p volume unitSquareOpens 2) :=
  (LinearMap.range
    (((TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens).comp
      (TauCeti.w1p0Submodule volume extendedUnitSquareOpens 2).toSubmodule.subtypeL) :
      TauCeti.W1p0 volume extendedUnitSquareOpens 2 →ₗ[ℝ]
        TauCeti.W1p volume unitSquareOpens 2)).closure

private lemma coe_westNorthDirichletSubmodule :
    (westNorthDirichletSubmodule : Set (TauCeti.W1p volume unitSquareOpens 2)) =
      closure (LinearMap.range
        (((TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens).comp
          (TauCeti.w1p0Submodule volume extendedUnitSquareOpens 2).toSubmodule.subtypeL) :
          TauCeti.W1p0 volume extendedUnitSquareOpens 2 →ₗ[ℝ]
            TauCeti.W1p volume unitSquareOpens 2) :
        Set (TauCeti.W1p volume unitSquareOpens 2)) := rfl

private lemma mem_westNorthDirichletSubmodule_of_mem_range
    (u : TauCeti.W1p volume extendedUnitSquareOpens 2)
    (hu : u ∈ TauCeti.w1p0Submodule volume extendedUnitSquareOpens 2) :
    TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens u ∈
      westNorthDirichletSubmodule :=
  subset_closure ⟨⟨u, hu⟩, rfl⟩

/-- Every `W^{1,2}_0((0, 1)²)` function belongs to `westNorthDirichletSubmodule`: vanishing on all
four sides of `(0, 1)²` implies vanishing on the west–north Dirichlet edges. -/
theorem w1p0Submodule_le_westNorthDirichletSubmodule :
    TauCeti.w1p0Submodule volume unitSquareOpens 2 ≤ westNorthDirichletSubmodule := by
  intro u hu
  have hext :
      (TauCeti.W1p0.extendByZeroL unitSquareOpens_le_extendedUnitSquareOpens ⟨u, hu⟩ :
        TauCeti.W1p volume extendedUnitSquareOpens 2) ∈
      TauCeti.w1p0Submodule volume extendedUnitSquareOpens 2 :=
    (TauCeti.W1p0.extendByZeroL unitSquareOpens_le_extendedUnitSquareOpens ⟨u, hu⟩).2
  have hmem := mem_westNorthDirichletSubmodule_of_mem_range _ hext
  have hre : (TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens
      ((TauCeti.W1p0.extendByZeroL unitSquareOpens_le_extendedUnitSquareOpens ⟨u, hu⟩ :
        TauCeti.W1p0 volume extendedUnitSquareOpens 2) :
        TauCeti.W1p volume extendedUnitSquareOpens 2)) = u :=
    TauCeti.W1p0.restrictL_extendByZeroL unitSquareOpens_le_extendedUnitSquareOpens ⟨u, hu⟩
  exact hre ▸ hmem

/-- Strict inclusion `W^{1,2}_0((0, 1)²) ≠ westNorthDirichletSubmodule`: functions in
`westNorthDirichletSubmodule` need not vanish on the south–east Neumann boundary. -/
theorem w1p0Submodule_ne_westNorthDirichletSubmodule :
    TauCeti.w1p0Submodule volume unitSquareOpens 2 ≠ westNorthDirichletSubmodule := by
  let c : Vec2 := vec2 1 (1 / 2)
  let θ : ContDiffBump c := ⟨1 / 8, 1 / 4, by positivity, by norm_num⟩
  have htsupp : tsupport (θ : Vec2 → ℝ) ⊆ extendedUnitSquareOpens := by
    rw [θ.tsupport_eq]
    intro x hx
    obtain ⟨hd0, hd1⟩ := closedBall_coord_bounds hx
    simp only [c, vec2_zero, vec2_one, abs_le] at hd0 hd1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let φ : 𝓓(extendedUnitSquareOpens, ℝ) := ⟨θ, θ.contDiff, θ.hasCompactSupport, htsupp⟩
  let uExt : TauCeti.W1p volume extendedUnitSquareOpens 2 :=
    TauCeti.W1p.ofTestFunctionₗ volume extendedUnitSquareOpens 2 φ
  let u : TauCeti.W1p volume unitSquareOpens 2 :=
    TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens uExt
  have hu_mem : u ∈ westNorthDirichletSubmodule :=
    mem_westNorthDirichletSubmodule_of_mem_range uExt
      (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  intro hEq
  have hu : u ∈ TauCeti.w1p0Submodule volume unitSquareOpens 2 := hEq ▸ hu_mem
  let w : TauCeti.W1p volume (⊤ : Opens Vec2) 2 :=
    TauCeti.W1p0.extendByZeroL (le_top : unitSquareOpens ≤ ⊤) ⟨u, hu⟩
  let B : Set Vec2 := Metric.ball c (1 / 8)
  let BOpen : Opens Vec2 := ⟨B, Metric.isOpen_ball⟩
  let U : Opens Vec2 := unitSquareOpens ⊓ BOpen
  have hw_restrict_unit :
      TauCeti.W1p.restrictL (le_top : unitSquareOpens ≤ ⊤) w = u :=
    TauCeti.W1p0.restrictL_extendByZeroL (le_top : unitSquareOpens ≤ ⊤) ⟨u, hu⟩
  have hval_U : ∀ᵐ x ∂(volume : Measure Vec2).restrict (U : Set Vec2),
      TauCeti.W1p.value w x = 1 := by
    have h1 : TauCeti.W1p.value u =ᵐ[(volume : Measure Vec2).restrict (U : Set Vec2)]
        TauCeti.W1p.value w := by
      rw [← hw_restrict_unit]
      exact ae_mono (Measure.restrict_mono (inf_le_left : U ≤ unitSquareOpens) le_rfl)
        (TauCeti.W1p.value_restrictL_ae (le_top : unitSquareOpens ≤ ⊤) w)
    have h2 : TauCeti.W1p.value u =ᵐ[(volume : Measure Vec2).restrict (U : Set Vec2)]
        (φ : Vec2 → ℝ) :=
      ae_mono (Measure.restrict_mono (inf_le_left : U ≤ unitSquareOpens) le_rfl)
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2)
          unitSquareOpens_le_extendedUnitSquareOpens φ)
    filter_upwards [h1, h2, ae_restrict_mem U.isOpen.measurableSet] with x hx1 hx2 hxU
    rw [← hx1, hx2]
    exact θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxU.2)
  have hgrad_B : ∀ᵐ x ∂(volume : Measure Vec2).restrict B, TauCeti.W1p.gradient w x = 0 := by
    have hgrad_U : ∀ᵐ x ∂(volume : Measure Vec2).restrict (U : Set Vec2),
        TauCeti.W1p.gradient w x = 0 := by
      have hU_fin : (volume : Measure Vec2) (U : Set Vec2) < ⊤ :=
        lt_of_le_of_lt (measure_mono (inf_le_right : (U : Set Vec2) ⊆ B)) measure_ball_lt_top
      have _ : Fact ((volume : Measure Vec2) (U : Set Vec2) < ⊤) := ⟨hU_fin⟩
      let wU : TauCeti.W1p volume U 2 := TauCeti.W1p.restrictL (le_top : U ≤ ⊤) w
      have hwU_one : ∀ᵐ x ∂(volume : Measure Vec2).restrict (U : Set Vec2),
          TauCeti.W1p.value wU x = 1 := by
        filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : U ≤ ⊤) w, hval_U] with x hx1 hx2
        exact hx1.trans hx2
      have hwU_zero : ∀ᵐ x ∂(volume : Measure Vec2).restrict (U : Set Vec2),
          TauCeti.W1p.value (wU + TauCeti.W1p.const (-1)) x = 0 := by
        have hconst : ∀ᵐ x ∂(volume : Measure Vec2).restrict (U : Set Vec2),
            TauCeti.W1p.value (TauCeti.W1p.const (-1) : TauCeti.W1p volume U 2) x = -1 := by
          rw [TauCeti.W1p.value_const]
          exact Lp.coeFn_const 2 ((volume : Measure Vec2).restrict (U : Set Vec2)) (-1 : ℝ)
        filter_upwards [TauCeti.W1p.value_add_ae wU (TauCeti.W1p.const (-1)),
          hconst, hwU_one] with x hadd hcon hval
        simp only [Pi.add_apply] at hadd
        rw [hadd, hcon, hval]
        ring
      have h0 : TauCeti.W1p.gradient wU = 0 := by
        ext1
        have hg0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (le_rfl : U ≤ U) hwU_zero
        rw [TauCeti.W1p.gradient_add_const] at hg0
        filter_upwards [hg0, Lp.coeFn_zero Vec2 2 ((volume : Measure Vec2).restrict (U : Set Vec2))]
          with x hx hzero
        exact hx.trans hzero.symm
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : U ≤ ⊤) w,
        Lp.coeFn_zero Vec2 2 ((volume : Measure Vec2).restrict (U : Set Vec2))] with x hx hz
      change TauCeti.W1p.gradient wU x = TauCeti.W1p.gradient w x at hx
      rw [← hx, h0]
      exact hz
    have hgrad_in : ∀ᵐ x ∂(volume : Measure Vec2).restrict B,
        x ∈ (unitSquareOpens : Set Vec2) → TauCeti.W1p.gradient w x = 0 := by
      have hsub : (unitSquareOpens : Set Vec2) ∩ B = (U : Set Vec2) := rfl
      have hres : ∀ᵐ x ∂((volume : Measure Vec2).restrict B).restrict (unitSquareOpens : Set Vec2),
          TauCeti.W1p.gradient w x = 0 := by
        rw [Measure.restrict_restrict unitSquareOpens.isOpen.measurableSet, hsub]
        exact hgrad_U
      exact (ae_restrict_iff' unitSquareOpens.isOpen.measurableSet).mp hres
    have hgrad_out : ∀ᵐ x ∂(volume : Measure Vec2).restrict B,
        x ∉ (unitSquareOpens : Set Vec2) → TauCeti.W1p.gradient w x = 0 := by
      have hout : ∀ᵐ x ∂(volume : Measure Vec2),
          x ∉ (unitSquareOpens : Set Vec2) → TauCeti.W1p.gradient w x = 0 := by
        have hgr := TauCeti.W1p0.gradient_extendByZeroL (le_top : unitSquareOpens ≤ ⊤) ⟨u, hu⟩
        have hnotmem := TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem
          (𝕜 := ℝ) (μ := (volume : Measure Vec2))
          unitSquareOpens.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens 2))
        have hgr_ae : ∀ᵐ x ∂(volume : Measure Vec2),
            TauCeti.W1p.gradient w x =
              TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec2)
                unitSquareOpens.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
                (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens 2)) x := by
          have hgr' : TauCeti.W1p.gradient w =
              TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec2)
                unitSquareOpens.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
                (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens 2)) := hgr
          exact Filter.EventuallyEq.of_eq
            (congrArg (fun f : Lp Vec2 2 (volume.restrict ((⊤ : Opens Vec2) : Set Vec2)) ↦
              (f : Vec2 → Vec2)) hgr')
        have hnotmem_univ : ∀ᵐ x ∂(volume : Measure Vec2),
            x ∉ (unitSquareOpens : Set Vec2) →
              TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec2)
                unitSquareOpens.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
                (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens 2)) x = 0 := by
          simpa only [Measure.restrict_univ] using hnotmem
        filter_upwards [hgr_ae, hnotmem_univ] with x hx1 hx2 hnot
        exact hx1.trans (hx2 hnot)
      exact ae_mono (Measure.restrict_le_self : (volume : Measure Vec2).restrict B ≤ volume) hout
    filter_upwards [hgrad_in, hgrad_out] with x hin hout
    by_cases hx : x ∈ (unitSquareOpens : Set Vec2)
    · exact hin hx
    · exact hout hx
  let wB : TauCeti.W1p volume BOpen 2 := TauCeti.W1p.restrictL (le_top : BOpen ≤ ⊤) w
  have hwB_grad : TauCeti.W1p.gradient wB = 0 := by
    ext1
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : BOpen ≤ ⊤) w, hgrad_B,
      Lp.coeFn_zero Vec2 2 ((volume : Measure Vec2).restrict B)] with x hx1 hx2 hz
    change TauCeti.W1p.gradient wB x = TauCeti.W1p.gradient w x at hx1
    exact (hx1.trans hx2).trans hz.symm
  obtain ⟨k, hk⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (convex_ball c (1 / 8)).isPreconnected hwB_grad
  have hval_B : ∀ᵐ x ∂(volume : Measure Vec2).restrict B, TauCeti.W1p.value w x = k := by
    filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : BOpen ≤ ⊤) w, hk] with x hx1 hx2
    exact hx1.symm.trans hx2
  let B_left : Set Vec2 := B ∩ {x : Vec2 | x 0 < 1}
  have hB_left_open : IsOpen B_left :=
    Metric.isOpen_ball.inter (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const)
  have hB_left_ne : B_left.Nonempty := by
    refine ⟨vec2 (15 / 16) (1 / 2), ?_, by simp [vec2_zero]; norm_num⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : vec2 (15 / 16) (1 / 2) - c = (-1 / 16 : ℝ) • vec2 1 0 := by
      ext i; fin_cases i <;> simp [c, vec2_zero, vec2_one]; norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, show ‖vec2 1 0‖ = 1 from norm_rightOutwardNormal]
    norm_num
  have hB_left_sub_U : B_left ⊆ (U : Set Vec2) := by
    rintro x ⟨hxB, hxlt⟩
    obtain ⟨hd0, hd1⟩ := closedBall_coord_bounds (Metric.ball_subset_closedBall hxB)
    simp only [c, vec2_zero, vec2_one, abs_le] at hd0 hd1
    exact ⟨⟨⟨by linarith, hxlt⟩, ⟨by linarith, by linarith⟩⟩, hxB⟩
  have hk_one : (1 : ℝ) = k := by
    have hμ : (volume : Measure Vec2).restrict B_left ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact hB_left_open.measure_ne_zero volume hB_left_ne
    have h1 : ∀ᵐ x ∂(volume : Measure Vec2).restrict B_left, TauCeti.W1p.value w x = 1 :=
      ae_mono (Measure.restrict_mono hB_left_sub_U le_rfl) hval_U
    have h2 : ∀ᵐ x ∂(volume : Measure Vec2).restrict B_left, TauCeti.W1p.value w x = k :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hval_B
    have : (ae ((volume : Measure Vec2).restrict B_left)).NeBot := MeasureTheory.ae_neBot.mpr hμ
    obtain ⟨x, hx1, hxk⟩ := (h1.and h2).exists
    exact hx1.symm.trans hxk
  let B_right : Set Vec2 := B ∩ {x : Vec2 | 1 < x 0}
  have hB_right_open : IsOpen B_right :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2)))
  have hB_right_ne : B_right.Nonempty := by
    refine ⟨vec2 (17 / 16) (1 / 2), ?_, by simp [vec2_zero]; norm_num⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : vec2 (17 / 16) (1 / 2) - c = (1 / 16 : ℝ) • vec2 1 0 := by
      ext i; fin_cases i <;> simp [c, vec2_zero, vec2_one]; norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, show ‖vec2 1 0‖ = 1 from norm_rightOutwardNormal]
    norm_num
  have hk_zero : (0 : ℝ) = k := by
    have hμ : (volume : Measure Vec2).restrict B_right ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact hB_right_open.measure_ne_zero volume hB_right_ne
    have h0 : ∀ᵐ x ∂(volume : Measure Vec2).restrict B_right, TauCeti.W1p.value w x = 0 := by
      filter_upwards [ae_mono (Measure.restrict_le_self :
          (volume : Measure Vec2).restrict B_right ≤ volume)
          (TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl ⟨u, hu⟩),
        ae_restrict_mem hB_right_open.measurableSet] with x hx hmem
      exact hx fun hunit ↦ (not_lt_of_ge hunit.1.2.le) hmem.2
    have h2 : ∀ᵐ x ∂(volume : Measure Vec2).restrict B_right, TauCeti.W1p.value w x = k :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hval_B
    have : (ae ((volume : Measure Vec2).restrict B_right)).NeBot := MeasureTheory.ae_neBot.mpr hμ
    obtain ⟨x, hx0, hxk⟩ := (h0.and h2).exists
    exact hx0.symm.trans hxk
  exact zero_ne_one (hk_zero.trans hk_one.symm)

private lemma sq_intervalIntegral_le_mul_integral_sq {g : ℝ → ℝ} (hg : Continuous g)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, g t) ^ 2 ≤ x * ∫ t in (0 : ℝ)..x, g t ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · set I₁ : ℝ := ∫ t in (0 : ℝ)..x, g t
    set I₂ : ℝ := ∫ t in (0 : ℝ)..x, g t ^ 2
    set m : ℝ := I₁ / x
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (g t - m) ^ 2 :=
      intervalIntegral.integral_nonneg hx fun _ _ ↦ sq_nonneg _
    have h12 : IntervalIntegrable (fun t ↦ g t ^ 2 - 2 * m * g t) volume 0 x :=
      (hg.pow 2).intervalIntegrable 0 x |>.sub ((continuous_const.mul hg).intervalIntegrable 0 x)
    have heq : ∫ t in (0 : ℝ)..x, (g t - m) ^ 2 = I₂ - 2 * m * I₁ + x * m ^ 2 := by
      have hexp : (fun t ↦ (g t - m) ^ 2) = fun t ↦ (g t ^ 2 - 2 * m * g t) + m ^ 2 := by
        ext t; ring
      have hsub : ∫ t in (0 : ℝ)..x, g t ^ 2 - 2 * m * g t =
          (∫ t in (0 : ℝ)..x, g t ^ 2) - ∫ t in (0 : ℝ)..x, 2 * m * g t :=
        intervalIntegral.integral_sub ((hg.pow 2).intervalIntegrable 0 x)
          ((continuous_const.mul hg).intervalIntegrable 0 x)
      have hmul : ∫ t in (0 : ℝ)..x, (2 * m) * g t = (2 * m) * I₁ :=
        intervalIntegral.integral_const_mul (2 * m) g
      have hconst : ∫ _ in (0 : ℝ)..x, m ^ 2 = x * m ^ 2 := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [hexp, intervalIntegral.integral_add h12 (continuous_const.intervalIntegrable 0 x),
        hsub, show (fun t ↦ 2 * m * g t) = (fun t ↦ (2 * m) * g t) from rfl, hmul, hconst]
    rw [heq] at hnonneg
    have hmul : 0 ≤ x * (I₂ - 2 * m * I₁ + x * m ^ 2) := mul_nonneg hx hnonneg
    have hsimp : x * (I₂ - 2 * m * I₁ + x * m ^ 2) = x * I₂ - I₁ ^ 2 := by
      dsimp only [m]
      field_simp [hpos.ne']
      ring
    linarith

private lemma testFunction_extendedUnitSquare_horizontal_bound
    (φ : 𝓓(extendedUnitSquareOpens, ℝ)) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (_hy : y ∈ Ioo (0 : ℝ) 1) :
    ((φ : Vec2 → ℝ) (vec2 x y)) ^ 2 ≤
      ∫ t in Ioo (0 : ℝ) 1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ∂volume := by
  have hzero : (φ : Vec2 → ℝ) (vec2 0 y) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h0 := (φ.tsupport_subset hmem).1
    simp [vec2_zero] at h0
  have hgrad_cont0 : Continuous (_root_.gradient (φ : Vec2 → ℝ)) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
  have hline_cont : Continuous (fun t : ℝ ↦ vec2 t y) := by
    have heq : (fun t : ℝ ↦ vec2 t y) = fun t : ℝ ↦ t • vec2 1 0 + y • vec2 0 1 := by
      ext t i; fin_cases i <;> simp [vec2_zero, vec2_one]
    rw [heq]; fun_prop
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (φ : Vec2 → ℝ) (vec2 s y))
        ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ vec2 s y) (vec2 1 0) t := by
      have heq : (fun s : ℝ ↦ vec2 s y) = fun s : ℝ ↦ s • vec2 1 0 + y • vec2 0 1 := by
        ext s i; fin_cases i <;> simp [vec2_zero, vec2_one]
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const (vec2 1 0)).add_const (y • vec2 0 1)
    have hf : HasFDerivAt (φ : Vec2 → ℝ)
        (InnerProductSpace.toDual ℝ Vec2 (_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)))
        (vec2 t y) :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((φ.contDiff.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
          ).differentiableAt.hasGradientAt)
    have hcomp := hf.comp_hasDerivAt t hline
    have hval : (InnerProductSpace.toDual ℝ Vec2 (_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)))
        (vec2 1 0) = ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ :=
      InnerProductSpace.toDual_apply_apply
    exact hval ▸ hcomp
  have hcont_g :
      Continuous (fun t : ℝ ↦ ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ) :=
    (hgrad_cont0.comp hline_cont).inner continuous_const
  have hftc : (φ : Vec2 → ℝ) (vec2 x y) =
      ∫ t in (0 : ℝ)..x, ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) (hcont_g.intervalIntegrable 0 x)
    linarith
  have hcs := sq_intervalIntegral_le_mul_integral_sq hcont_g hx.1.le
  have hgrad_cont : Continuous (fun t : ℝ ↦ ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2) :=
    ((hgrad_cont0.comp hline_cont).norm).pow 2
  have hpt : ∀ t : ℝ,
      ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ ^ 2 ≤
        ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 := fun t ↦ by
    have h1 : |⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ| ≤
        ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ := by
      simpa [show ‖vec2 1 0‖ = 1 from norm_rightOutwardNormal] using
        abs_real_inner_le_norm (_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)) (vec2 1 0)
    nlinarith [sq_abs ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ,
      abs_nonneg ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ,
      norm_nonneg (_root_.gradient (φ : Vec2 → ℝ) (vec2 t y))]
  have hle1 : ∫ t in (0 : ℝ)..x, ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ ^ 2 ≤
      ∫ t in (0 : ℝ)..x, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 :=
    intervalIntegral.integral_mono_on hx.1.le ((hcont_g.pow 2).intervalIntegrable 0 x)
      (hgrad_cont.intervalIntegrable 0 x) fun t _ ↦ hpt t
  have hle2 : ∫ t in (0 : ℝ)..x, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2.le
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hgrad_cont.intervalIntegrable 0 1)
  have hnonneg_int : 0 ≤ ∫ t in (0 : ℝ)..1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [hftc]
  calc (∫ t in (0 : ℝ)..x, ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ) ^ 2
      ≤ x * ∫ t in (0 : ℝ)..x, ⟪_root_.gradient (φ : Vec2 → ℝ) (vec2 t y), vec2 1 0⟫_ℝ ^ 2 := hcs
    _ ≤ x * ∫ t in (0 : ℝ)..1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hle1.trans hle2) hx.1.le
    _ ≤ 1 * ∫ t in (0 : ℝ)..1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hx.2.le hnonneg_int
    _ = ∫ t in Ioo (0 : ℝ) 1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ∂volume := by
        rw [one_mul, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_unitSquareOpen_eq_iterated {g : Vec2 → ℝ} (hg : Continuous g) :
    ∫ z in unitSquareOpen, g z ∂(volume : Measure Vec2) =
      ∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, g (vec2 x y) ∂volume ∂volume := by
  let e : (ℝ × ℝ) ≃ᵐ Vec2 :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_apply : ∀ p : ℝ × ℝ, e p = vec2 p.1 p.2 := fun ⟨x, y⟩ ↦ by
    ext i; fin_cases i <;> rfl
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hpre : e ⁻¹' unitSquareOpen = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [he_apply, mem_unitSquareOpen_iff, vec2_zero, vec2_one]
  have he_cont : Continuous e := by
    have heq : (e : ℝ × ℝ → Vec2) = fun p ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 := by
      ext ⟨x, y⟩ i; fin_cases i <;> simp [he_apply, vec2_zero, vec2_one]
    rw [heq]; fun_prop
  have hint : IntegrableOn (g ∘ e) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume :=
    ((hg.comp he_cont).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← he_mp.setIntegral_preimage_emb e.measurableEmbedding g unitSquareOpen, hpre]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ g (e p))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rwa [Measure.prod_restrict]
  have hvol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol_prod, MeasureTheory.setIntegral_prod (fun p ↦ g (e p)) hint,
    MeasureTheory.integral_integral_swap hint_prod]
  simp [he_apply]

private lemma poincare_restrictL_ofTestFunctionₗ_extendedUnitSquare
    (φ : 𝓓(extendedUnitSquareOpens, ℝ)) :
    ‖TauCeti.W1p.value
      (TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens
        (TauCeti.W1p.ofTestFunctionₗ volume extendedUnitSquareOpens 2 φ))‖ ≤
    1 * ‖TauCeti.W1p.gradient
      (TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens
        (TauCeti.W1p.ofTestFunctionₗ volume extendedUnitSquareOpens 2 φ))‖ := by
  let uExt := TauCeti.W1p.ofTestFunctionₗ volume extendedUnitSquareOpens 2 φ
  let u := TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens uExt
  have hval_sq : ‖TauCeti.W1p.value u‖ ^ 2 =
      ∫ z in unitSquareOpen, ((φ : Vec2 → ℝ) z) ^ 2 ∂(volume : Measure Vec2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2)
      unitSquareOpens_le_extendedUnitSquareOpens φ] with z hz
    change ⟪TauCeti.W1p.value u z, TauCeti.W1p.value u z⟫_ℝ = ((φ : Vec2 → ℝ) z) ^ 2
    rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hgrad_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 =
      ∫ z in unitSquareOpen, ‖_root_.gradient (φ : Vec2 → ℝ) z‖ ^ 2 ∂(volume : Measure Vec2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    have hgr_ext : TauCeti.W1p.gradient uExt =ᵐ[(volume : Measure Vec2).restrict
        (extendedUnitSquareOpens : Set Vec2)] _root_.gradient (φ : Vec2 → ℝ) := by
      dsimp only [uExt]
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
    have hgr : TauCeti.W1p.gradient u =ᵐ[(volume : Measure Vec2).restrict
        (unitSquareOpens : Set Vec2)] _root_.gradient (φ : Vec2 → ℝ) :=
      (TauCeti.W1p.gradient_restrictL_ae unitSquareOpens_le_extendedUnitSquareOpens uExt).trans
        (ae_mono (Measure.restrict_mono unitSquareOpens_le_extendedUnitSquareOpens le_rfl) hgr_ext)
    filter_upwards [hgr] with z hz
    change ⟪TauCeti.W1p.gradient u z, TauCeti.W1p.gradient u z⟫_ℝ =
      ‖_root_.gradient (φ : Vec2 → ℝ) z‖ ^ 2
    rw [hz, real_inner_self_eq_norm_sq]
  have hgrad_cont : Continuous (_root_.gradient (φ : Vec2 → ℝ)) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
  have hl2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = fun p ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 := by
      ext ⟨x, y⟩ i; fin_cases i <;> simp [vec2_zero, vec2_one]
    rw [heq]; fun_prop
  have h_outer :
      (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ((φ : Vec2 →
        ℝ) (vec2 x y)) ^ 2 ∂volume ∂volume) ≤
      ∫ y in Ioo (0 : ℝ) 1, ∫ t in Ioo (0 : ℝ) 1,
        ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ∂volume ∂volume := by
    have hint_lhs : IntegrableOn
        (fun y ↦ ∫ x in Ioo (0 : ℝ) 1, ((φ : Vec2 → ℝ) (vec2 x y)) ^ 2 ∂volume)
        (Ioo (0 : ℝ) 1) volume := by
      have h1 : Integrable (fun p : ℝ × ℝ ↦ ((φ : Vec2 → ℝ) (vec2 p.1 p.2)) ^ 2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        exact ((((φ.contDiff.continuous.comp hl2).pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      exact h1.integral_prod_right
    have hint_rhs : IntegrableOn
        (fun y ↦ ∫ t in Ioo (0 : ℝ) 1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ∂volume)
        (Ioo (0 : ℝ) 1) volume := by
      have h1 : Integrable (fun p : ℝ × ℝ ↦ ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 p.1 p.2)‖ ^ 2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        exact (((((hgrad_cont.comp hl2).norm).pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      exact h1.integral_prod_right
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun y hy ↦ ?_
    set C : ℝ := ∫ t in Ioo (0 : ℝ) 1, ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ∂volume
    have hint_x : IntegrableOn (fun x ↦ ((φ : Vec2 →
      ℝ) (vec2 x y)) ^ 2) (Ioo (0 : ℝ) 1) volume := by
      have hc : Continuous (fun x : ℝ ↦ ((φ : Vec2 → ℝ) (vec2 x y)) ^ 2) :=
        ((φ.contDiff.continuous.comp (hl2.comp (continuous_id.prodMk continuous_const))).pow 2)
      exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    calc ∫ x in Ioo (0 : ℝ) 1, ((φ : Vec2 → ℝ) (vec2 x y)) ^ 2 ∂volume
        ≤ ∫ _ in Ioo (0 : ℝ) 1, C ∂volume :=
          setIntegral_mono_on hint_x (integrableOn_const (hs := by simp)) measurableSet_Ioo
            fun x hx ↦ testFunction_extendedUnitSquare_horizontal_bound φ hx hy
      _ = C := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
          norm_num
  have hsq : ‖TauCeti.W1p.value u‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    have hlhs : ‖TauCeti.W1p.value u‖ ^ 2 =
        ∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ((φ : Vec2 → ℝ) (vec2 x y)) ^ 2
          ∂volume ∂volume :=
      hval_sq.trans (setIntegral_unitSquareOpen_eq_iterated (φ.contDiff.continuous.pow 2))
    have hrhs : ‖TauCeti.W1p.gradient u‖ ^ 2 =
        ∫ y in Ioo (0 : ℝ) 1, ∫ t in Ioo (0 : ℝ) 1,
          ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ∂volume ∂volume :=
      hgrad_sq.trans (setIntegral_unitSquareOpen_eq_iterated (hgrad_cont.norm.pow 2))
    calc ‖TauCeti.W1p.value u‖ ^ 2
        = ∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ((φ : Vec2 → ℝ) (vec2 x y)) ^ 2
            ∂volume ∂volume := hlhs
      _ ≤ ∫ y in Ioo (0 : ℝ) 1, ∫ t in Ioo (0 : ℝ) 1,
            ‖_root_.gradient (φ : Vec2 → ℝ) (vec2 t y)‖ ^ 2 ∂volume ∂volume := h_outer
      _ = ‖TauCeti.W1p.gradient u‖ ^ 2 := hrhs.symm
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  simpa only [one_mul] using habs

/-- Mixed-boundary Poincaré inequality on `westNorthDirichletSubmodule` with explicit constant
`cP = 1`: every `v ∈ westNorthDirichletSubmodule` satisfies
`‖v‖_{L²((0, 1)²)} ≤ 1 * ‖∇v‖_{L²((0, 1)²)}` via fundamental theorem of calculus from the
homogeneous west Dirichlet edge `{0} × (0, 1)`. -/
theorem poincare_westNorthDirichletSubmodule_unitSquareOpens :
    ∀ v : westNorthDirichletSubmodule,
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2)‖ ≤
        1 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens 2)‖ := by
  let f : TauCeti.W1p volume unitSquareOpens 2 → ℝ := fun u ↦
    ‖TauCeti.W1p.valueL u‖ - 1 * ‖TauCeti.W1p.gradientL u‖
  have hf_cont : Continuous f :=
    (continuous_norm.comp TauCeti.W1p.valueL.continuous).sub
      (continuous_const.mul (continuous_norm.comp TauCeti.W1p.gradientL.continuous))
  let S : Set (TauCeti.W1p volume unitSquareOpens 2) := f ⁻¹' Set.Iic (0 : ℝ)
  have hS_closed : IsClosed S := isClosed_Iic.preimage hf_cont
  have hS_mem : ∀ u : TauCeti.W1p volume unitSquareOpens 2,
      u ∈ S ↔ ‖TauCeti.W1p.value u‖ ≤ 1 * ‖TauCeti.W1p.gradient u‖ := fun u ↦ by
    change ‖TauCeti.W1p.valueL u‖ - 1 * ‖TauCeti.W1p.gradientL u‖ ≤ 0 ↔ _
    rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply, sub_nonpos]
  have hpre_sub :
      (TauCeti.w1p0Submodule volume extendedUnitSquareOpens 2 :
        Set (TauCeti.W1p volume extendedUnitSquareOpens 2)) ⊆
      (TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens) ⁻¹' S :=
    TauCeti.w1p0Submodule_subset_of_isClosed
      (hS_closed.preimage
        (TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens).continuous)
      fun φ ↦ (hS_mem _).mpr (poincare_restrictL_ofTestFunctionₗ_extendedUnitSquare φ)
  have hrange_sub :
      ((LinearMap.range
        (((TauCeti.W1p.restrictL unitSquareOpens_le_extendedUnitSquareOpens).comp
          (TauCeti.w1p0Submodule volume extendedUnitSquareOpens 2).toSubmodule.subtypeL) :
          TauCeti.W1p0 volume extendedUnitSquareOpens 2 →ₗ[ℝ]
            TauCeti.W1p volume unitSquareOpens 2) :
        Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2)) :
        Set (TauCeti.W1p volume unitSquareOpens 2)) ⊆ S := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    exact hpre_sub hw
  have hclos_sub :
      (westNorthDirichletSubmodule : Set (TauCeti.W1p volume unitSquareOpens 2)) ⊆ S := by
    rw [coe_westNorthDirichletSubmodule]
    exact closure_minimal hrange_sub hS_closed
  exact fun v ↦ (hS_mem _).mp (hclos_sub v.2)

/-- Concrete non-degenerate mixed Dirichlet–Neumann heat-sink witness on the unit square `(0, 1)²`
under a constant unit heat source `f = 1`: for any positive two-material conductivities
`0 < k₀, k₁`, there exists a genuinely two-phase admissible binary design `w` (attaining both `0`
and `1` inside `(0, 1)²` with `0 < ∫_{(0, 1)²} w ≤ 1 / 2` and finite perimeter) and a unique weak
mixed elliptic state `u ∈ westNorthDirichletSubmodule` satisfying `u ≠ 0` and strictly positive
compliance `0 < continuousCompliance F u`. -/
theorem exists_nondegenerate_mixedHeatSink_unitSquareOpens {k₀ k₁ : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) :
    ∃ (w : Vec2 → ℝ) (F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2))),
      (∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1) ∧
      IsAdmissibleBinaryDesign volume unitSquareOpens (1 / 2) w ∧
      (∃ x₁ ∈ unitSquareOpens, w x₁ = 1) ∧
      (∃ x₀ ∈ unitSquareOpens, w x₀ = 0) ∧
      0 < (∫ x in unitSquareOpens, w x ∂(volume : Measure Vec2)) ∧
      (∃! u : westNorthDirichletSubmodule,
        IsWeakMixedEllipticState westNorthDirichletSubmodule.toSubmodule
          (twoMaterialConductivity k₀ k₁ ∘ w) F u) ∧
      ∀ u : westNorthDirichletSubmodule,
        IsWeakMixedEllipticState westNorthDirichletSubmodule.toSubmodule
          (twoMaterialConductivity k₀ k₁ ∘ w) F u →
          u ≠ 0 ∧ 0 < continuousCompliance F (u : TauCeti.W1p volume unitSquareOpens 2) :=
  nondegenerate_heatSink_witness_of_subspace
    westNorthDirichletSubmodule.isClosed w1p0Submodule_le_westNorthDirichletSubmodule
    poincare_westNorthDirichletSubmodule_unitSquareOpens hk₀ hk₁

private lemma isContinuousHeatSinkOpt_witness_of_subspace
    {V_D : Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2)}
    (hV_closed : IsClosed (V_D : Set (TauCeti.W1p volume unitSquareOpens 2)))
    (hw1p0_le : TauCeti.w1p0Submodule volume unitSquareOpens 2 ≤ V_D)
    (hcP : ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2)‖ ≤
        1 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens 2)‖)
    {k α vMax : ℝ} (hk : 0 < k) (hα : 0 ≤ α) (hvMax : 0 ≤ vMax) :
    ∃ (F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2)))
      (uStar : V_D),
      (∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1) ∧
      IsContinuousHeatSinkOpt V_D k k α vMax F uStar 0 ∧
      uStar ≠ 0 ∧
      0 < continuousCompliance F (uStar : TauCeti.W1p volume unitSquareOpens 2) := by
  have _ : Fact ((volume : Measure Vec2) (unitSquareOpens : Set Vec2) < ⊤) := ⟨by simp⟩
  have hF_memLp : MemLp (fun _ : Vec2 ↦ (1 : ℝ)) 2
      ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2)) := memLp_const (1 : ℝ)
  let F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2)) :=
    hF_memLp.toLp (fun _ ↦ 1)
  have hF_ae : ∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1 :=
    hF_memLp.coeFn_toLp
  have hw0 : IsAdmissibleBinaryDesign volume unitSquareOpens vMax 0 :=
    isAdmissibleBinaryDesign_zero volume unitSquareOpens hvMax
  obtain ⟨uStar, huStar, huStar_uniq⟩ := hw0.existsUnique_weakState
    V_D hV_closed ⟨1, zero_lt_one, hcP⟩ hk hk F
  obtain ⟨vφ, hvφ_pos⟩ := exists_nonzero_w1p0_pairing_unit_source hF_ae
  let vφ_sub : V_D := ⟨(vφ : TauCeti.W1p volume unitSquareOpens 2), hw1p0_le vφ.2⟩
  have huStar_ne : uStar ≠ 0 := fun hu0 ↦ by
    have hcoe0 : (uStar : TauCeti.W1p volume unitSquareOpens 2) = 0 := by rw [hu0]; rfl
    have hpair : ∫ x in unitSquareOpens, F x *
        TauCeti.W1p.value (vφ : TauCeti.W1p volume unitSquareOpens 2) x
          ∂(volume : Measure Vec2) = 0 :=
      (huStar vφ_sub).symm.trans ((congrArg
        (fun z : TauCeti.W1p volume unitSquareOpens 2 ↦
          TauCeti.PDE.energyFormH1
            (fun x ↦ (twoMaterialConductivity k k ∘ (0 : Vec2 → ℝ)) x •
              (1 : Matrix (Fin 2) (Fin 2) ℝ))
            0 0 z (vφ_sub : TauCeti.W1p volume unitSquareOpens 2)) hcoe0).trans
        (TauCeti.PDE.energyFormH1_zero_left _ 0 0 _))
    exact hvφ_pos.ne' hpair
  have hComp_pos : 0 < continuousCompliance F (uStar : TauCeti.W1p volume unitSquareOpens 2) :=
    compliance_pos_of_nonzero_state hcP hk hk
      (isAdmissibleBinaryDesign_zero volume unitSquareOpens (by norm_num)) huStar huStar_ne
  refine ⟨F, uStar, hF_ae, ⟨⟨hw0, huStar⟩, fun u w ⟨_, hu⟩ ↦ ?_⟩, huStar_ne, hComp_pos⟩
  have hκ_eq : twoMaterialConductivity k k ∘ w = twoMaterialConductivity k k ∘ (0 : Vec2 → ℝ) :=
    funext fun x ↦ by simp
  have hu0 : IsWeakMixedEllipticState V_D (twoMaterialConductivity k k ∘ (0 : Vec2 → ℝ)) F u :=
    fun φ ↦ by simpa only [hκ_eq] using hu φ
  have hu_eq : u = uStar := huStar_uniq u hu0
  rw [continuousHeatSinkObj_def, continuousHeatSinkObj_def, hu_eq, realTotalVariationOn_zero,
    mul_zero, add_zero]
  exact le_add_of_nonneg_right
    (mul_nonneg hα (realTotalVariationOn_nonneg volume unitSquareOpens w))

/-- Concrete non-degenerate global-optimizer witness for `IsContinuousHeatSinkOpt` on the unit
square `(0, 1)²` with mixed Dirichlet–Neumann boundary subspace `westNorthDirichletSubmodule`,
constant unit heat source `f = 1`, uniform positive conductivity `k > 0`, TV weight `α ≥ 0`, and
volume budget `vMax ≥ 0`: `wStar = 0` with its unique mixed elliptic state `uStar` is globally
optimal, `uStar ≠ 0`, and `0 < continuousCompliance F uStar`. -/
theorem exists_nondegenerate_isContinuousHeatSinkOpt_unitSquareOpens
    {k α vMax : ℝ} (hk : 0 < k) (hα : 0 ≤ α) (hvMax : 0 ≤ vMax) :
    ∃ (F : Lp ℝ 2 ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2)))
      (uStar : westNorthDirichletSubmodule),
      (∀ᵐ x ∂(volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2), F x = 1) ∧
      IsContinuousHeatSinkOpt westNorthDirichletSubmodule.toSubmodule
        k k α vMax F uStar 0 ∧
      uStar ≠ 0 ∧
      0 < continuousCompliance F (uStar : TauCeti.W1p volume unitSquareOpens 2) :=
  isContinuousHeatSinkOpt_witness_of_subspace
    westNorthDirichletSubmodule.isClosed w1p0Submodule_le_westNorthDirichletSubmodule
    poincare_westNorthDirichletSubmodule_unitSquareOpens hk hα hvMax

end UnitSquareModelProblem

end Papers.arxiv_2509_19888

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation

/-!
# Planar Triangulations, Cell Averages, Barycentric PIP, and Friedrichs–Keller Meshes

Formalization of the planar triangulation, cell-average functional, barycentric and
Hormann–Agathos point-in-triangle geometry, first-index node attribution, general mesh-width
separation criteria, and regular Friedrichs–Keller triangulation infrastructure from Section 1
and Section 2 of Ludovico Bruni Bruno, Francesco Dell'Accio, Wolfgang Erb, and Federico Nudo,
*Bivariate polynomial histopolation techniques on Padua, Fekete and Leja triangles*
(`arXiv:2506.03025`).

## Main declarations

* `Tri2`, `triangleArea`, `triangleArea_pos`: planar nondegenerate triangles and positive Lebesgue
  area.
* `triangleAvg`, `triangleAvgLinearMap`, `triangleAvg_const`, `abs_triangleAvg_le`,
  `abs_triangleAvgLinearMap_le`, `exists_mem_closedInterior_triangleAvg_eq`: cell-average
  functional on `t.closedInterior`, bounded linear functional on `C(Ω, ℝ)`, and integral mean
  value theorem.
* `cross2D`, `crossBarycentricCoord`, `crossBarycentricCoord_eq_barycentricCoord`,
  `rawTriangleArea`, `triangleArea_eq_rawTriangleArea`, `replaceVertex`,
  `rawTriangleArea_replaceVertex`, `mem_closedInterior_iff_area_sum`: explicit 2D cross-product
  barycentric coordinates and the Hormann–Agathos point-in-triangle area-sum equivalence.
* `PlanarTriangulation`, `triMaxEdgeLength`, `PlanarTriangulation.maxEdgeLength`,
  `norm_sub_le_triMaxEdgeLength`, `diam_closedInterior_eq_triMaxEdgeLength`,
  `norm_sub_le_maxEdgeLength`: ordered non-overlapping planar triangulations, maximal edge length
  `h_max`, and equality with maximal triangle diameter.
* `PlanarTriangulation.attributeIndex`, `PlanarTriangulation.attributeCell`,
  `mem_attributed_cell`, `attributeIndex_le`, `attributeIndex_eq_iff`,
  `forall_eq_of_mem_cell_of_maxEdgeLength_lt`, `attributeIndex_injective_of_maxEdgeLength_lt`,
  `attributeCell_injective_of_maxEdgeLength_lt`, `existsUnique_mem_of_maxEdgeLength_lt`,
  `card_image_attributeCell_of_maxEdgeLength_lt`: first-index attribution map and general
  separation-implies-injectivity criteria.
* `sq_lt_two_mul_one_sub_cos_iff_lt_pi_div_arccos_sub_one`: exact trigonometric equivalence
  relating `h_max` and polynomial degree `m`.
* `friedrichsKellerTriangulation`, `friedrichsKellerTriangulation_vertex_mem_grid`,
  `friedrichsKellerTriangulation_maxEdgeLength`,
  `friedrichsKellerTriangulation_maxEdgeLength_eq_four_div_sqrt`,
  `friedrichsKellerTriangulation_cond_iff`: regular `2 * n^2`-triangle Friedrichs–Keller mesh of
  `[-1, 1]^2` and simplified separation condition.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025`):
  * Eq. `\eqref{eq:mui}`: `triangleAvg`, `triangleAvgLinearMap`.
  * Section 2.1 (`\eqref{eq:PPtoPT}`, Hormann–Agathos PIP): `cross2D`, `crossBarycentricCoord`,
    `rawTriangleArea`, `replaceVertex`, `mem_closedInterior_iff_area_sum`.
  * Section 2.1 (`h_{\max}`, Proposition `\ref{thmimp}`, `\eqref{gencond}`, Algorithm
    `\ref{algPad}`): `PlanarTriangulation`, `PlanarTriangulation.maxEdgeLength`,
    `PlanarTriangulation.attributeIndex`, `attributeIndex_injective_of_maxEdgeLength_lt`,
    `sq_lt_two_mul_one_sub_cos_iff_lt_pi_div_arccos_sub_one`.
  * Section 2.2 (Friedrichs–Keller triangulation `\mathcal{T}^{\mathrm{reg}}_N` and Corollary 2.1,
    `\eqref{conditionOnm}`): `friedrichsKellerTriangulation`,
    `friedrichsKellerTriangulation_maxEdgeLength`,
    `friedrichsKellerTriangulation_maxEdgeLength_eq_four_div_sqrt`,
    `friedrichsKellerTriangulation_cond_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped Topology

/-! ### 1. Planar Triangles and Lebesgue Area -/

/-- A nondegenerate planar triangle in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Tri2 := Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

/-- Lebesgue area `|t|` of a nondegenerate planar triangle `t`. -/
@[expose] noncomputable def triangleArea (t : Tri2) : ℝ :=
  MeasureTheory.volume.real t.closedInterior

theorem triangleArea_def (t : Tri2) :
    triangleArea t = MeasureTheory.volume.real t.closedInterior := rfl

/-- Every nondegenerate planar triangle has strictly positive area. -/
theorem triangleArea_pos (t : Tri2) : 0 < triangleArea t := by
  have hint_pos : 0 < volume (interior t.closedInterior) :=
    isOpen_interior.measure_pos volume (FiniteElement.nonempty_interior_closedInterior t)
  have hlt_top : volume t.closedInterior < ⊤ :=
    (FiniteElement.isCompact_closedInterior t).measure_lt_top
  rw [triangleArea_def, Measure.real]
  exact ENNReal.toReal_pos (lt_of_lt_of_le hint_pos (measure_mono interior_subset)).ne' hlt_top.ne

/-- Nonnegativity of triangle area. -/
theorem triangleArea_nonneg (t : Tri2) : 0 ≤ triangleArea t := (triangleArea_pos t).le

/-- Nonvanishing of triangle area. -/
theorem triangleArea_ne_zero (t : Tri2) : triangleArea t ≠ 0 := (triangleArea_pos t).ne'

/-- Lebesgue measure of `t.closedInterior` equals `ENNReal.ofReal (triangleArea t)`. -/
theorem volume_closedInterior_eq_ofReal (t : Tri2) :
    volume t.closedInterior = ENNReal.ofReal (triangleArea t) := by
  rw [triangleArea_def, Measure.real,
    ENNReal.ofReal_toReal (FiniteElement.isCompact_closedInterior t).measure_lt_top.ne]

/-! ### 2. Cell-Average Functional -/

/-- Cell average `(1 / |t|) ∫_t f(x) dx` of `f : EuclideanSpace ℝ (Fin 2) → ℝ` over `t`. -/
@[expose] noncomputable def triangleAvg (t : Tri2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (triangleArea t)⁻¹ * ∫ x in t.closedInterior, f x

theorem triangleAvg_def (t : Tri2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleAvg t f = (triangleArea t)⁻¹ * ∫ x in t.closedInterior, f x := rfl

/-- Additivity of `triangleAvg t` for integrable functions on `t.closedInterior`. -/
theorem triangleAvg_add (t : Tri2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f t.closedInterior volume)
    (hg : IntegrableOn g t.closedInterior volume) :
    triangleAvg t (fun x ↦ f x + g x) = triangleAvg t f + triangleAvg t g := by
  rw [triangleAvg_def, integral_add hf hg, mul_add, triangleAvg_def, triangleAvg_def]

/-- Scalar homogeneity of `triangleAvg t`. -/
@[simp]
theorem triangleAvg_smul (t : Tri2) (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleAvg t (fun x ↦ c * f x) = c * triangleAvg t f := by
  rw [triangleAvg_def, integral_const_mul, triangleAvg_def]; ring

/-- The cell average of a constant function equals that constant. -/
@[simp]
theorem triangleAvg_const (t : Tri2) (c : ℝ) : triangleAvg t (fun _ ↦ c) = c := by
  rw [triangleAvg_def, setIntegral_const, smul_eq_mul, ← triangleArea_def,
    inv_mul_cancel_left₀ (triangleArea_ne_zero t)]

/-- Monotonicity of `triangleAvg t` with respect to pointwise nonnegativity on `t.closedInterior`.
-/
theorem triangleAvg_nonneg (t : Tri2) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x ∈ t.closedInterior, 0 ≤ f x) : 0 ≤ triangleAvg t f :=
  mul_nonneg (inv_nonneg.mpr (triangleArea_nonneg t))
    (setIntegral_nonneg (FiniteElement.isClosed_closedInterior t).measurableSet hf)

/-- Monotonicity of `triangleAvg t` on integrable functions bounded pointwise on
`t.closedInterior`. -/
theorem triangleAvg_mono_on (t : Tri2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f t.closedInterior volume)
    (hg : IntegrableOn g t.closedInterior volume)
    (hfg : ∀ x ∈ t.closedInterior, f x ≤ g x) :
    triangleAvg t f ≤ triangleAvg t g :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hf hg (FiniteElement.isClosed_closedInterior t).measurableSet hfg)
    (inv_nonneg.mpr (triangleArea_nonneg t))

/-- Pointwise bound on `|triangleAvg t f|` from a uniform bound on `t.closedInterior`. -/
theorem abs_triangleAvg_le_of_le (t : Tri2) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f t.closedInterior) {M : ℝ}
    (hM : ∀ x ∈ t.closedInterior, |f x| ≤ M) : |triangleAvg t f| ≤ M := by
  have hint_abs : IntegrableOn (fun x ↦ |f x|) t.closedInterior volume :=
    (continuous_abs.comp_continuousOn hf).integrableOn_compact
      (FiniteElement.isCompact_closedInterior t)
  have hint_const :
      IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ M) t.closedInterior volume :=
    integrableOn_const (FiniteElement.isCompact_closedInterior t).measure_lt_top.ne
  have hnorm : |∫ x in t.closedInterior, f x| ≤ ∫ x in t.closedInterior, |f x| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f x)
  have hmono : ∫ x in t.closedInterior, |f x| ≤ ∫ _ in t.closedInterior, M :=
    setIntegral_mono_on hint_abs hint_const
      (FiniteElement.isClosed_closedInterior t).measurableSet hM
  rw [triangleAvg_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (triangleArea_nonneg t))]
  have hle : (triangleArea t)⁻¹ * |∫ x in t.closedInterior, f x| ≤
      (triangleArea t)⁻¹ * ∫ _ in t.closedInterior, M :=
    mul_le_mul_of_nonneg_left (hnorm.trans hmono) (inv_nonneg.mpr (triangleArea_nonneg t))
  simpa only [← triangleAvg_def, triangleAvg_const] using hle

/-- Uniform supremum bound `|triangleAvg t f| ≤ sSup ((|f ·|) '' Ω)` for continuous functions
when `t.closedInterior ⊆ Ω`. -/
theorem abs_triangleAvg_le (t : Tri2) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (ht : t.closedInterior ⊆ Ω) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f t.closedInterior) (hBdd : BddAbove ((fun x ↦ |f x|) '' Ω)) :
    |triangleAvg t f| ≤ sSup ((fun x ↦ |f x|) '' Ω) :=
  abs_triangleAvg_le_of_le t hf fun x hx ↦ le_csSup hBdd ⟨x, ht hx, rfl⟩

/-- Integral mean value theorem on a planar triangle: for `f` continuous on `t.closedInterior`,
there exists a point `p ∈ t.closedInterior` where `f p = triangleAvg t f`. -/
theorem exists_mem_closedInterior_triangleAvg_eq (t : Tri2) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f t.closedInterior) :
    ∃ p ∈ t.closedInterior, f p = triangleAvg t f := by
  have hcomp : IsCompact t.closedInterior := FiniteElement.isCompact_closedInterior t
  obtain ⟨xmin, hxmin, hmin⟩ := hcomp.exists_isMinOn t.nonempty_closedInterior hf
  obtain ⟨xmax, hxmax, hmax⟩ := hcomp.exists_isMaxOn t.nonempty_closedInterior hf
  have hint_f : IntegrableOn f t.closedInterior volume := hf.integrableOn_compact hcomp
  have hint_c : ∀ c : ℝ,
      IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) t.closedInterior volume :=
    fun _ ↦ integrableOn_const hcomp.measure_lt_top.ne
  have hlow : f xmin ≤ triangleAvg t f := by
    rw [← triangleAvg_const t (f xmin)]
    exact triangleAvg_mono_on t (hint_c _) hint_f fun x hx ↦ hmin hx
  have hhigh : triangleAvg t f ≤ f xmax := by
    rw [← triangleAvg_const t (f xmax)]
    exact triangleAvg_mono_on t hint_f (hint_c _) fun x hx ↦ hmax hx
  have hconv : Convex ℝ t.closedInterior := by
    rw [← t.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _
  exact (hconv.isPreconnected.image f hf).Icc_subset ⟨xmin, hxmin, rfl⟩ ⟨xmax, hxmax, rfl⟩
    ⟨hlow, hhigh⟩

private lemma continuousOn_if_mem {Ω : Set (EuclideanSpace ℝ (Fin 2))} (f : C(Ω, ℝ)) :
    ContinuousOn (by classical exact fun x ↦ if hx : x ∈ Ω then f ⟨x, hx⟩ else 0) Ω := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : Ω.domRestrict (fun x ↦ if hx : x ∈ Ω then f ⟨x, hx⟩ else 0) = f := by
    ext ⟨x, hx⟩; simp [Set.domRestrict_apply, hx]
  rw [heq]; exact f.continuous

/-- Cell average over `t` as a linear functional on `C(Ω, ℝ)` whenever `t.closedInterior ⊆ Ω`. -/
@[expose] noncomputable def triangleAvgLinearMap {Ω : Set (EuclideanSpace ℝ (Fin 2))} (t : Tri2)
    (ht : t.closedInterior ⊆ Ω) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun f := by
    classical exact triangleAvg t (fun x ↦ if hx : x ∈ Ω then f ⟨x, hx⟩ else 0)
  map_add' f g := by
    classical
    have hcomp :
        (fun x ↦ if hx : x ∈ Ω then (f + g) ⟨x, hx⟩ else 0) =
          fun x ↦ (if hx : x ∈ Ω then f ⟨x, hx⟩ else 0) +
            (if hx : x ∈ Ω then g ⟨x, hx⟩ else 0) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hcomp]
    exact triangleAvg_add t
      ((continuousOn_if_mem f).mono ht |>.integrableOn_compact
        (FiniteElement.isCompact_closedInterior t))
      ((continuousOn_if_mem g).mono ht |>.integrableOn_compact
        (FiniteElement.isCompact_closedInterior t))
  map_smul' c f := by
    classical
    have hcomp :
        (fun x ↦ if hx : x ∈ Ω then (c • f) ⟨x, hx⟩ else 0) =
          fun x ↦ c * (if hx : x ∈ Ω then f ⟨x, hx⟩ else 0) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hcomp, triangleAvg_smul, RingHom.id_apply, smul_eq_mul]

@[simp, grind =]
theorem triangleAvgLinearMap_apply {Ω : Set (EuclideanSpace ℝ (Fin 2))} (t : Tri2)
    (ht : t.closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    triangleAvgLinearMap t ht f =
      triangleAvg t (by classical exact fun x ↦ if hx : x ∈ Ω then f ⟨x, hx⟩ else 0) :=
  rfl

/-- Agreement of `triangleAvgLinearMap t ht f` with `triangleAvg t g` when `g` extends `f`. -/
theorem triangleAvgLinearMap_eq_of_eqOn {Ω : Set (EuclideanSpace ℝ (Fin 2))} (t : Tri2)
    (ht : t.closedInterior ⊆ Ω) (f : C(Ω, ℝ)) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ x (hx : x ∈ Ω), f ⟨x, hx⟩ = g x) :
    triangleAvgLinearMap t ht f = triangleAvg t g := by
  classical
  rw [triangleAvgLinearMap_apply, triangleAvg_def, triangleAvg_def]
  congr 1
  exact setIntegral_congr_fun (FiniteElement.isClosed_closedInterior t).measurableSet fun x hx ↦ by
    split_ifs with h'
    · exact hg x h'
    · exact absurd (ht hx) h'

theorem triangleAvgLinearMap_const {Ω : Set (EuclideanSpace ℝ (Fin 2))} (t : Tri2)
    (ht : t.closedInterior ⊆ Ω) (c : ℝ) :
    triangleAvgLinearMap t ht (ContinuousMap.const Ω c) = c := by
  rw [triangleAvgLinearMap_eq_of_eqOn t ht _ (g := fun _ ↦ c) fun _ _ ↦ rfl, triangleAvg_const]

/-- Uniform supremum norm bound on `|triangleAvgLinearMap t ht f|` over `C(Ω, ℝ)`. -/
theorem abs_triangleAvgLinearMap_le {Ω : Set (EuclideanSpace ℝ (Fin 2))} (t : Tri2)
    (ht : t.closedInterior ⊆ Ω) (f : C(Ω, ℝ))
    (hBdd : BddAbove ((fun x : Ω ↦ |f x|) '' Set.univ)) :
    |triangleAvgLinearMap t ht f| ≤ sSup ((fun x : Ω ↦ |f x|) '' Set.univ) := by
  classical
  refine abs_triangleAvg_le_of_le t ((continuousOn_if_mem f).mono ht) fun x hx ↦ ?_
  have hxΩ : x ∈ Ω := ht hx
  split_ifs
  exact le_csSup hBdd ⟨⟨x, hxΩ⟩, Set.mem_univ _, rfl⟩

/-- Supremum bound on `|triangleAvgLinearMap t ht f|` when `Ω` is compact. -/
theorem abs_triangleAvgLinearMap_le_of_isCompact {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompact Ω) (t : Tri2) (ht : t.closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    |triangleAvgLinearMap t ht f| ≤ sSup ((fun x : Ω ↦ |f x|) '' Set.univ) := by
  have hcomp : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  exact abs_triangleAvgLinearMap_le t ht f
    ((isCompact_univ.image (continuous_abs.comp f.continuous)).bddAbove)

/-! ### 3. 2D Cross Products, Barycentric Coordinates, and Hormann–Agathos PIP -/

/-- Planar 2D cross product (determinant) `u × v = u₀ v₁ - u₁ v₀`. -/
@[expose] def cross2D (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

theorem cross2D_def (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp]
theorem cross2D_self (u : EuclideanSpace ℝ (Fin 2)) : cross2D u u = 0 := by
  rw [cross2D_def]; ring

/-- Antisymmetry of the 2D cross product. -/
theorem cross2D_antisymm (u v : EuclideanSpace ℝ (Fin 2)) : cross2D u v = -cross2D v u := by
  rw [cross2D_def, cross2D_def]; ring

/-- Cyclic invariance of `cross2D (v₀ - v₂) (v₁ - v₂) = cross2D (v₁ - v₀) (v₂ - v₀)`. -/
theorem cross2D_sub_vertices_cyclic (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    cross2D (v₀ - v₂) (v₁ - v₂) = cross2D (v₁ - v₀) (v₂ - v₀) := by
  simp only [cross2D_def, PiLp.sub_apply]; ring

private lemma cross2D_sub_vertices_ne_zero (t : Tri2) :
    cross2D (t.points 0 - t.points 2) (t.points 1 - t.points 2) ≠ 0 := by
  intro hzero
  set u := t.points 0 - t.points 2
  set v := t.points 1 - t.points 2
  have huv : u 0 * v 1 - u 1 * v 0 = 0 := hzero
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ t.points 2).mp t.independent
  rw [Fintype.linearIndependent_iff] at hind
  let i0 : {j : Fin 3 // j ≠ 2} := ⟨0, by decide⟩
  let i1 : {j : Fin 3 // j ≠ 2} := ⟨1, by decide⟩
  have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 2}) = {i0, i1} := by
    ext ⟨j, hj⟩; fin_cases j <;> simp [i0, i1] at hj ⊢
  have hv_ne : v ≠ 0 :=
    sub_ne_zero.mpr (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv_ne (by ext k; fin_cases k <;> simp [hv0, hv1])
    rw [hv0, mul_zero, sub_zero] at huv
    have hu0 : u 0 = 0 := (mul_eq_zero.mp huv).resolve_right hv1
    let c : {j : Fin 3 // j ≠ 2} → ℝ := fun j ↦ if j.1 = 0 then v 1 else -u 1
    have hc : ∑ j : {j : Fin 3 // j ≠ 2}, c j • (t.points j -ᵥ t.points 2) = 0 := by
      rw [huniv, Finset.sum_pair (by decide : i0 ≠ i1)]
      ext k; fin_cases k
      · change v 1 * u 0 + (-u 1) * v 0 = 0; rw [hu0, hv0]; ring
      · change v 1 * u 1 + (-u 1) * v 1 = 0; ring
    have h0 := hind c hc i0; simp only [c, i0, ↓reduceIte] at h0; exact hv1 h0
  · let c : {j : Fin 3 // j ≠ 2} → ℝ := fun j ↦ if j.1 = 0 then v 0 else -u 0
    have hc : ∑ j : {j : Fin 3 // j ≠ 2}, c j • (t.points j -ᵥ t.points 2) = 0 := by
      rw [huniv, Finset.sum_pair (by decide : i0 ≠ i1)]
      ext k; fin_cases k
      · change v 0 * u 0 + (-u 0) * v 0 = 0; ring
      · change v 0 * u 1 + (-u 0) * v 1 = 0; linear_combination -huv
    have h0 := hind c hc i0; simp only [c, i0, ↓reduceIte] at h0; exact hv0 h0

/-- Explicit 2D cross-product barycentric coordinates `λ₁, λ₂, λ₃` of `x` with respect to `t`. -/
@[expose] noncomputable def crossBarycentricCoord (t : Tri2) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let v₁ := t.points 0; let v₂ := t.points 1; let v₃ := t.points 2
  let den := cross2D (v₁ - v₃) (v₂ - v₃)
  if i = 0 then cross2D (x - v₃) (v₂ - v₃) / den
  else if i = 1 then cross2D (x - v₃) (v₃ - v₁) / den
  else cross2D (x - v₁) (v₁ - v₂) / den

theorem crossBarycentricCoord_zero (t : Tri2) (x : EuclideanSpace ℝ (Fin 2)) :
    crossBarycentricCoord t 0 x =
      cross2D (x - t.points 2) (t.points 1 - t.points 2) /
        cross2D (t.points 0 - t.points 2) (t.points 1 - t.points 2) := rfl

theorem crossBarycentricCoord_one (t : Tri2) (x : EuclideanSpace ℝ (Fin 2)) :
    crossBarycentricCoord t 1 x =
      cross2D (x - t.points 2) (t.points 2 - t.points 0) /
        cross2D (t.points 0 - t.points 2) (t.points 1 - t.points 2) := rfl

theorem crossBarycentricCoord_two (t : Tri2) (x : EuclideanSpace ℝ (Fin 2)) :
    crossBarycentricCoord t 2 x =
      cross2D (x - t.points 0) (t.points 0 - t.points 1) /
        cross2D (t.points 0 - t.points 2) (t.points 1 - t.points 2) := rfl

/-- The explicit cross-product formulas sum to `1`. -/
@[simp]
theorem sum_crossBarycentricCoord (t : Tri2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, crossBarycentricCoord t i x = 1 := by
  have hden := cross2D_sub_vertices_ne_zero t
  rw [Fin.sum_univ_three, crossBarycentricCoord_zero, crossBarycentricCoord_one,
    crossBarycentricCoord_two]
  field_simp [hden]
  simp only [cross2D_def, PiLp.sub_apply]
  ring

@[simp]
theorem crossBarycentricCoord_apply_vertex (t : Tri2) (i j : Fin 3) :
    crossBarycentricCoord t i (t.points j) = if i = j then 1 else 0 := by
  have hden := cross2D_sub_vertices_ne_zero t
  fin_cases i <;> fin_cases j <;>
    simp only [crossBarycentricCoord_zero, crossBarycentricCoord_one, crossBarycentricCoord_two,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.isValue, Fin.reduceEq] <;>
    field_simp [hden] <;>
    (simp only [cross2D_def, PiLp.sub_apply]; ring)

private lemma crossBarycentricCoord_affine (t : Tri2) (i : Fin 3) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, f x = crossBarycentricCoord t i x := by
  let den := cross2D (t.points 0 - t.points 2) (t.points 1 - t.points 2)
  let mkCross : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    fun a w ↦
      { toFun := fun x ↦ cross2D (x - a) w / den
        linear :=
          { toFun := fun x ↦ cross2D x w / den
            map_add' := fun x y ↦ by simp only [cross2D_def, PiLp.add_apply]; ring
            map_smul' := fun r x ↦ by
              simp only [cross2D_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, cross2D_def, PiLp.add_apply, PiLp.sub_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          ring }
  fin_cases i
  · exact ⟨mkCross (t.points 2) (t.points 1 - t.points 2), fun _ ↦ rfl⟩
  · exact ⟨mkCross (t.points 2) (t.points 2 - t.points 0), fun _ ↦ rfl⟩
  · exact ⟨mkCross (t.points 0) (t.points 0 - t.points 1), fun _ ↦ rfl⟩

/-- The explicit cross-product formulas coincide with `FiniteElement.barycentricCoord t i x`. -/
theorem crossBarycentricCoord_eq_barycentricCoord (t : Tri2) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    crossBarycentricCoord t i x = FiniteElement.barycentricCoord t i x := by
  obtain ⟨f, hf⟩ := crossBarycentricCoord_affine t i
  have heq : f = FiniteElement.barycentricCoord t i := by
    ext y
    have hy := (FiniteElement.simplexAffineBasis t).affineCombination_coord_eq_self y
    have hw := (FiniteElement.simplexAffineBasis t).sum_coord_apply_eq_one y
    have hfmap := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis t)
      (fun j ↦ (FiniteElement.simplexAffineBasis t).coord j y) hw f
    have hgmap := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis t)
      (fun j ↦ (FiniteElement.simplexAffineBasis t).coord j y) hw
      (FiniteElement.barycentricCoord t i)
    rw [hy] at hfmap hgmap
    rw [hfmap, hgmap]
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hw, Function.comp_apply,
      FiniteElement.simplexAffineBasis_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf, crossBarycentricCoord_apply_vertex, FiniteElement.barycentricCoord_apply_vertex]
  rw [← hf, heq]

/-- Membership in `t.closedInterior` is equivalent to nonnegativity of the explicit cross-product
barycentric coordinates. -/
theorem mem_closedInterior_iff_crossBarycentricCoord_nonneg (t : Tri2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ t.closedInterior ↔ ∀ i : Fin 3, 0 ≤ crossBarycentricCoord t i x := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
  exact forall_congr' fun i ↦ by rw [crossBarycentricCoord_eq_barycentricCoord]

/-- Geometric area `|cross2D (v₀ - v₂) (v₁ - v₂)| / 2` of a (possibly degenerate) triple of
planar points `v : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def rawTriangleArea (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |cross2D (v 0 - v 2) (v 1 - v 2)| / 2

theorem rawTriangleArea_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    rawTriangleArea v = |cross2D (v 0 - v 2) (v 1 - v 2)| / 2 := rfl

/-- Nonnegativity of `rawTriangleArea v`. -/
theorem rawTriangleArea_nonneg (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ rawTriangleArea v := by rw [rawTriangleArea_def]; positivity

private lemma det_simplexChart_eq_cross2D (t : Tri2) :
    LinearMap.det (FiniteElement.simplexChart t).linear.toLinearMap =
      cross2D (t.points 0 - t.points 2) (t.points 1 - t.points 2) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let A := FiniteElement.simplexChart t
  have hlin : ∀ p q : EuclideanSpace ℝ (Fin 2), A.linear (q - p) = A q - A p := fun p q ↦ by
    have hmap := A.map_vadd p (q - p); simp only [vadd_eq_add, sub_add_cancel] at hmap
    exact eq_sub_of_add_eq hmap.symm
  have hcol : ∀ (j : Fin 2) (k : Fin 3), k = j.succ → A.linear (b j) = t.points k - t.points 0 := by
    intro j k hk; subst hk
    have hbj : b j = (FiniteElement.refSimplex 2).points j.succ -
        (FiniteElement.refSimplex 2).points 0 := by
      rw [FiniteElement.refSimplex_points_succ, FiniteElement.refSimplex_points_zero, sub_zero,
        EuclideanSpace.basisFun_apply]
    rw [hbj, hlin, FiniteElement.simplexChart_apply_vertex, FiniteElement.simplexChart_apply_vertex]
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, b.coe_toBasis,
    b.coe_toBasis_repr_apply, b, EuclideanSpace.basisFun_repr] at *
  rw [hcol 0 1 rfl, hcol 1 2 rfl, cross2D_sub_vertices_cyclic, cross2D_def]
  ring

/-- Lebesgue area of a nondegenerate triangle equals `rawTriangleArea t.points`. -/
theorem triangleArea_eq_rawTriangleArea (t : Tri2) :
    triangleArea t = rawTriangleArea t.points := by
  have hvol : triangleArea t = ∫ _x in t.closedInterior, (1 : ℝ) := by
    rw [triangleArea_def, setIntegral_const, smul_eq_mul, mul_one]
  have href : ∫ _u in (FiniteElement.refSimplex 2).closedInterior, (1 : ℝ) = 1 / 2 := by
    have h1 := FiniteElement.setIntegral_closedInterior_thinTriangle2D_const_one zero_lt_one
    simp only [one_pow, FiniteElement.thinTriangle2D_one_eq_refTriangle2D] at h1
    rwa [FiniteElement.refSimplex_two_eq_refTriangle2D]
  rw [hvol, FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul t (fun _ ↦ 1),
    href, det_simplexChart_eq_cross2D t, rawTriangleArea_def]
  ring

/-- Replace the `j`-th vertex of `t` with `x` (producing a possibly degenerate triple). -/
@[expose] def replaceVertex (t : Tri2) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Function.update t.points j x

theorem replaceVertex_def (t : Tri2) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    replaceVertex t j x = Function.update t.points j x := rfl

/-- Area of the subtriangle obtained by replacing vertex `j` with `x`. -/
theorem rawTriangleArea_replaceVertex (t : Tri2) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    rawTriangleArea (replaceVertex t j x) =
      |FiniteElement.barycentricCoord t j x| * triangleArea t := by
  have hden_ne := cross2D_sub_vertices_ne_zero t
  rw [← crossBarycentricCoord_eq_barycentricCoord, triangleArea_eq_rawTriangleArea,
    rawTriangleArea_def, rawTriangleArea_def, replaceVertex_def]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), crossBarycentricCoord_zero, abs_div]
    field_simp [abs_ne_zero.mpr hden_ne]
  · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), crossBarycentricCoord_one, abs_div]
    rw [show cross2D (t.points 0 - t.points 2) (x - t.points 2) =
        cross2D (x - t.points 2) (t.points 2 - t.points 0) from by
      simp only [cross2D_def, PiLp.sub_apply]; ring]
    field_simp [abs_ne_zero.mpr hden_ne]
  · simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), crossBarycentricCoord_two, abs_div]
    rw [show cross2D (t.points 0 - x) (t.points 1 - x) =
        cross2D (x - t.points 0) (t.points 0 - t.points 1) from by
      simp only [cross2D_def, PiLp.sub_apply]; ring]
    field_simp [abs_ne_zero.mpr hden_ne]

/-- **Hormann–Agathos Point-in-Triangle Theorem**: `x ∈ t.closedInterior` if and only if the area
of `t` equals the sum of the areas of the three subtriangles obtained by replacing each vertex
with `x`. -/
theorem mem_closedInterior_iff_area_sum (t : Tri2) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ t.closedInterior ↔
      triangleArea t = ∑ j : Fin 3, rawTriangleArea (replaceVertex t j x) := by
  simp_rw [rawTriangleArea_replaceVertex, ← Finset.sum_mul]
  have hsum_eq : (triangleArea t =
        (∑ j : Fin 3, |FiniteElement.barycentricCoord t j x|) * triangleArea t) ↔
      ∑ j : Fin 3, |FiniteElement.barycentricCoord t j x| = 1 :=
    ⟨fun h ↦ (mul_eq_right₀ (triangleArea_ne_zero t)).mp h.symm, fun h ↦ by rw [h, one_mul]⟩
  rw [hsum_eq, FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
  have h1 := FiniteElement.sum_barycentricCoord t x
  rw [Fin.sum_univ_three] at h1 ⊢
  constructor
  · intro hnn
    rw [abs_of_nonneg (hnn 0), abs_of_nonneg (hnn 1), abs_of_nonneg (hnn 2)]; exact h1
  · intro habs i
    have ha := fun k : Fin 3 ↦ le_abs_self (FiniteElement.barycentricCoord t k x)
    have hna := fun k : Fin 3 ↦ neg_le_abs (FiniteElement.barycentricCoord t k x)
    fin_cases i <;> dsimp <;> linarith [ha 0, ha 1, ha 2, hna 0, hna 1, hna 2]

/-! ### 4. Planar Triangulations, Maximal Edge Length, and Triangle Diameter -/

/-- Ordered planar triangulation `𝒯_N = (t₁, ..., t_N)` covering `Ω ⊆ ℝ²` with distinct cells
and pairwise disjoint topological interiors. -/
@[ext]
structure PlanarTriangulation (Ω : Set (EuclideanSpace ℝ (Fin 2))) (N : ℕ) where
  /-- Ordered family of `N` nondegenerate planar triangles. -/
  cells : Fin N → Tri2
  /-- Distinct indices correspond to distinct triangles. -/
  cells_injective : Function.Injective cells
  /-- The closed interiors of the triangles cover `Ω`. -/
  union_eq : (⋃ i : Fin N, (cells i).closedInterior) = Ω
  /-- Distinct triangles have disjoint topological interiors. -/
  pairwise_disjoint_interior :
    Pairwise fun i j ↦
      Disjoint (interior (cells i).closedInterior) (interior (cells j).closedInterior)

namespace PlanarTriangulation

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}

/-- Every cell of `𝒯` is contained in `Ω`. -/
theorem closedInterior_subset (𝒯 : PlanarTriangulation Ω N) (i : Fin N) :
    (𝒯.cells i).closedInterior ⊆ Ω :=
  Set.Subset.trans (subset_iUnion (fun j ↦ (𝒯.cells j).closedInterior) i) 𝒯.union_eq.subset

/-- Every point `x ∈ Ω` lies in at least one cell of `𝒯`. -/
theorem exists_mem_cell (𝒯 : PlanarTriangulation Ω N) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Ω) : ∃ i : Fin N, x ∈ (𝒯.cells i).closedInterior :=
  mem_iUnion.mp (𝒯.union_eq.symm ▸ hx)

/-- Any triangulation of a nonempty domain `Ω` has strictly positive cell count `0 < N`. -/
theorem pos_of_nonempty (𝒯 : PlanarTriangulation Ω N) (hΩ : Ω.Nonempty) : 0 < N := by
  obtain ⟨_, hx⟩ := hΩ; obtain ⟨i, _⟩ := 𝒯.exists_mem_cell hx; exact Fin.pos i

/-- Any domain admitting a finite planar triangulation is compact. -/
theorem isCompact (𝒯 : PlanarTriangulation Ω N) : IsCompact Ω := by
  rw [← 𝒯.union_eq]
  exact isCompact_iUnion fun i ↦ FiniteElement.isCompact_closedInterior (𝒯.cells i)

/-- Any domain admitting a finite planar triangulation is closed. -/
theorem isClosed (𝒯 : PlanarTriangulation Ω N) : IsClosed Ω := 𝒯.isCompact.isClosed

/-- Any domain admitting a finite planar triangulation is Borel measurable. -/
theorem measurableSet (𝒯 : PlanarTriangulation Ω N) : MeasurableSet Ω := 𝒯.isClosed.measurableSet

/-- Lebesgue measure of `Ω` decomposes additively as the sum of triangle measures. -/
theorem volume_eq_sum (𝒯 : PlanarTriangulation Ω N) :
    volume Ω = ∑ i : Fin N, volume (𝒯.cells i).closedInterior := by
  have hint_ae : ∀ i : Fin N,
      (interior (𝒯.cells i).closedInterior : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
        (𝒯.cells i).closedInterior :=
    fun i ↦ FiniteElement.ae_eq_volume_interior_closedInterior (𝒯.cells i)
  have hdiff_null : volume (Ω \ ⋃ i : Fin N, interior (𝒯.cells i).closedInterior) = 0 := by
    have hsub : Ω \ ⋃ i : Fin N, interior (𝒯.cells i).closedInterior ⊆
        ⋃ i : Fin N, frontier (𝒯.cells i).closedInterior := by
      intro x ⟨hxΩ, hxnot⟩
      obtain ⟨i, hxi⟩ := 𝒯.exists_mem_cell hxΩ
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [(FiniteElement.isClosed_closedInterior (𝒯.cells i)).frontier_eq]
      exact ⟨hxi, fun hxin ↦ hxnot (mem_iUnion.mpr ⟨i, hxin⟩)⟩
    exact measure_mono_null hsub
      (measure_iUnion_null fun i ↦ FiniteElement.volume_frontier_closedInterior_eq_zero (𝒯.cells i))
  have hsub_int : (⋃ i : Fin N, interior (𝒯.cells i).closedInterior) ⊆ Ω :=
    iUnion_subset fun i ↦ interior_subset.trans (𝒯.closedInterior_subset i)
  rw [← measure_eq_measure_of_null_sdiff hsub_int hdiff_null]
  rw [measure_iUnion 𝒯.pairwise_disjoint_interior (fun _ ↦ isOpen_interior.measurableSet),
    tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ measure_congr (hint_ae i)

/-- Real Lebesgue area of `Ω` equals the sum of triangle areas `∑ i, triangleArea (𝒯.cells i)`.
-/
theorem volume_real_eq_sum (𝒯 : PlanarTriangulation Ω N) :
    volume.real Ω = ∑ i : Fin N, triangleArea (𝒯.cells i) := by
  rw [Measure.real, 𝒯.volume_eq_sum, ENNReal.toReal_sum]
  · rfl
  · exact fun i _ ↦ (FiniteElement.isCompact_closedInterior (𝒯.cells i)).measure_lt_top.ne

end PlanarTriangulation

/-- Maximal edge length `max_{j, k} ‖v_j - v_k‖` of a single nondegenerate triangle `t`. -/
@[expose] noncomputable def triMaxEdgeLength (t : Tri2) : ℝ :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty
    fun jk ↦ ‖t.points jk.1 - t.points jk.2‖

theorem triMaxEdgeLength_def (t : Tri2) :
    triMaxEdgeLength t =
      (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty
        fun jk ↦ ‖t.points jk.1 - t.points jk.2‖ := rfl

/-- Every pairwise vertex distance in `t` is at most `triMaxEdgeLength t`. -/
theorem le_triMaxEdgeLength (t : Tri2) (j k : Fin 3) :
    ‖t.points j - t.points k‖ ≤ triMaxEdgeLength t :=
  Finset.le_sup' (fun jk : Fin 3 × Fin 3 ↦ ‖t.points jk.1 - t.points jk.2‖)
    (Finset.mem_univ (j, k))

theorem triMaxEdgeLength_le_iff (t : Tri2) {r : ℝ} :
    triMaxEdgeLength t ≤ r ↔ ∀ j k : Fin 3, ‖t.points j - t.points k‖ ≤ r := by
  rw [triMaxEdgeLength_def, Finset.sup'_le_iff]
  exact ⟨fun h j k ↦ h (j, k) (Finset.mem_univ _), fun h jk _ ↦ h jk.1 jk.2⟩

/-- Every nondegenerate triangle has strictly positive maximal edge length. -/
theorem triMaxEdgeLength_pos (t : Tri2) : 0 < triMaxEdgeLength t :=
  lt_of_lt_of_le
    (norm_pos_iff.mpr (sub_ne_zero.mpr (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))))
    (le_triMaxEdgeLength t 0 1)

/-- For any two points `x, y ∈ t.closedInterior`, `‖x - y‖` is bounded by `triMaxEdgeLength t`. -/
theorem norm_sub_le_triMaxEdgeLength (t : Tri2) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ t.closedInterior) (hy : y ∈ t.closedInterior) :
    ‖x - y‖ ≤ triMaxEdgeLength t := by
  set R := triMaxEdgeLength t
  have hvert : ∀ j : Fin 3, t.closedInterior ⊆ Metric.closedBall (t.points j) R := fun j ↦ by
    rw [← t.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]; exact le_triMaxEdgeLength t k j
  have hball_x : t.closedInterior ⊆ Metric.closedBall x R := by
    rw [← t.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    have hxball := hvert j hx
    rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall] at hxball
  have hyball := hball_x hy
  rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hyball

/-- The Euclidean diameter of `t.closedInterior` equals `triMaxEdgeLength t`. -/
@[simp]
theorem diam_closedInterior_eq_triMaxEdgeLength (t : Tri2) :
    Metric.diam t.closedInterior = triMaxEdgeLength t := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (triMaxEdgeLength_pos t).le fun x hx y hy ↦ ?_
    rw [dist_eq_norm]; exact norm_sub_le_triMaxEdgeLength t hx hy
  · rw [triMaxEdgeLength_def, Finset.sup'_le_iff]
    intro jk _; rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (FiniteElement.isCompact_closedInterior t).isBounded
      (t.point_mem_closedInterior jk.1) (t.point_mem_closedInterior jk.2)

/-- Maximal edge length `h_max` of a planar triangulation `𝒯` (returns `0` when `N = 0`). -/
@[expose] noncomputable def PlanarTriangulation.maxEdgeLength
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} (𝒯 : PlanarTriangulation Ω N) : ℝ :=
  if hN : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun i ↦ triMaxEdgeLength (𝒯.cells i)
  else 0

namespace PlanarTriangulation

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} (𝒯 : PlanarTriangulation Ω N)

theorem maxEdgeLength_def (hN : 0 < N) :
    𝒯.maxEdgeLength =
      (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        fun i ↦ triMaxEdgeLength (𝒯.cells i) := by
  rw [maxEdgeLength]; split_ifs; rfl

/-- Every edge of every cell in `𝒯` has length at most `𝒯.maxEdgeLength`. -/
theorem le_maxEdgeLength (i : Fin N) (j k : Fin 3) :
    ‖(𝒯.cells i).points j - (𝒯.cells i).points k‖ ≤ 𝒯.maxEdgeLength := by
  rw [𝒯.maxEdgeLength_def (Fin.pos i)]
  exact (le_triMaxEdgeLength (𝒯.cells i) j k).trans
    (Finset.le_sup' (fun m ↦ triMaxEdgeLength (𝒯.cells m)) (Finset.mem_univ i))

/-- Each cell's maximal edge length is at most `𝒯.maxEdgeLength`. -/
theorem triMaxEdgeLength_le_maxEdgeLength (i : Fin N) :
    triMaxEdgeLength (𝒯.cells i) ≤ 𝒯.maxEdgeLength :=
  (triMaxEdgeLength_le_iff _).mpr fun j k ↦ 𝒯.le_maxEdgeLength i j k

/-- For `0 < N`, `𝒯.maxEdgeLength` is strictly positive. -/
theorem maxEdgeLength_pos (hN : 0 < N) : 0 < 𝒯.maxEdgeLength :=
  lt_of_lt_of_le (triMaxEdgeLength_pos (𝒯.cells ⟨0, hN⟩))
    (𝒯.triMaxEdgeLength_le_maxEdgeLength ⟨0, hN⟩)

theorem maxEdgeLength_le_iff (hN : 0 < N) {r : ℝ} :
    𝒯.maxEdgeLength ≤ r ↔ ∀ (i : Fin N) (j k : Fin 3),
      ‖(𝒯.cells i).points j - (𝒯.cells i).points k‖ ≤ r :=
  ⟨fun h i j k ↦ (𝒯.le_maxEdgeLength i j k).trans h, fun h ↦ by
    rw [𝒯.maxEdgeLength_def hN]
    exact Finset.sup'_le _ _ fun i _ ↦ (triMaxEdgeLength_le_iff (𝒯.cells i)).mpr (h i)⟩

/-- Any two points in the same cell of `𝒯` are separated by at most `𝒯.maxEdgeLength`. -/
theorem norm_sub_le_maxEdgeLength (i : Fin N) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (𝒯.cells i).closedInterior) (hy : y ∈ (𝒯.cells i).closedInterior) :
    ‖x - y‖ ≤ 𝒯.maxEdgeLength :=
  (norm_sub_le_triMaxEdgeLength (𝒯.cells i) hx hy).trans (𝒯.triMaxEdgeLength_le_maxEdgeLength i)

/-- Every triangulation of a subset of `[-1, 1]^2` has maximal edge length at most `2 * √2`. -/
theorem maxEdgeLength_le_of_subset_square
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1}) :
    𝒯.maxEdgeLength ≤ 2 * Real.sqrt 2 := by
  by_cases hN : 0 < N
  · rw [𝒯.maxEdgeLength_le_iff hN]
    intro i j k
    have hj := hΩ (𝒯.closedInterior_subset i ((𝒯.cells i).point_mem_closedInterior j))
    have hk := hΩ (𝒯.closedInterior_subset i ((𝒯.cells i).point_mem_closedInterior k))
    have hc : ∀ c : Fin 2, ((𝒯.cells i).points j - (𝒯.cells i).points k) c ^ 2 ≤ 4 := fun c ↦ by
      have habs : |((𝒯.cells i).points j - (𝒯.cells i).points k) c| ≤ 2 := by
        rw [PiLp.sub_apply, abs_le]
        fin_cases c <;> dsimp
        · exact ⟨by linarith [hj.1.1, hk.1.2], by linarith [hj.1.2, hk.1.1]⟩
        · exact ⟨by linarith [hj.2.1, hk.2.2], by linarith [hj.2.2, hk.2.1]⟩
      rw [← sq_abs]
      nlinarith [abs_nonneg (((𝒯.cells i).points j - (𝒯.cells i).points k) c)]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [hc 0, hc 1]⟩
  · rw [maxEdgeLength]; split_ifs; positivity

/-! ### 5. First-Index Attribution Map and Separation-Implies-Injectivity -/

private lemma exists_nat_mem_cell {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    ∃ k : ℕ, ∃ hk : k < N, x ∈ (𝒯.cells ⟨k, hk⟩).closedInterior := by
  obtain ⟨i, hi⟩ := 𝒯.exists_mem_cell hx; exact ⟨i.val, i.isLt, hi⟩

/-- First-index triangle attribution `φ(x) ∈ Fin N` assigning `x ∈ Ω` to the earliest
triangle in `𝒯` containing `x`. -/
noncomputable def attributeIndex (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) : Fin N := by
  classical
  exact ⟨Nat.find (𝒯.exists_nat_mem_cell hx), (Nat.find_spec (𝒯.exists_nat_mem_cell hx)).1⟩

/-- The attributed triangle `𝒯.cells (𝒯.attributeIndex x hx)` for `x ∈ Ω`. -/
@[expose] noncomputable def attributeCell (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) : Tri2 :=
  𝒯.cells (𝒯.attributeIndex x hx)

theorem attributeCell_def (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    𝒯.attributeCell x hx = 𝒯.cells (𝒯.attributeIndex x hx) := rfl

/-- `x` lies in the closed interior of its attributed triangle. -/
theorem mem_attributed_cell {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    x ∈ (𝒯.cells (𝒯.attributeIndex x hx)).closedInterior := by
  classical exact (Nat.find_spec (𝒯.exists_nat_mem_cell hx)).2

/-- `𝒯.attributeIndex x hx` is the minimal index of any triangle containing `x`. -/
theorem attributeIndex_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) {j : Fin N}
    (hj : x ∈ (𝒯.cells j).closedInterior) : 𝒯.attributeIndex x hx ≤ j := by
  classical exact Nat.find_min' (𝒯.exists_nat_mem_cell hx) ⟨j.isLt, hj⟩

/-- Exact specification of the inner loop of the triangle-extraction algorithm. -/
theorem attributeIndex_eq_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (i : Fin N) :
    𝒯.attributeIndex x hx = i ↔
      x ∈ (𝒯.cells i).closedInterior ∧ ∀ j : Fin N, j < i → x ∉ (𝒯.cells j).closedInterior := by
  constructor
  · rintro rfl
    exact ⟨𝒯.mem_attributed_cell hx,
      fun j hj hmem ↦ (not_le_of_gt hj) (𝒯.attributeIndex_le hx hmem)⟩
  · rintro ⟨hi, hmin⟩
    by_contra hne
    exact hmin _ (lt_of_le_of_ne (𝒯.attributeIndex_le hx hi) hne) (𝒯.mem_attributed_cell hx)

/-- Equivalent Hormann–Agathos point-in-triangle specification of `attributeIndex`. -/
theorem attributeIndex_pip_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (i : Fin N) :
    𝒯.attributeIndex x hx = i ↔
      (triangleArea (𝒯.cells i) =
          ∑ k : Fin 3, rawTriangleArea (replaceVertex (𝒯.cells i) k x)) ∧
        ∀ j : Fin N, j < i →
          triangleArea (𝒯.cells j) ≠
            ∑ k : Fin 3, rawTriangleArea (replaceVertex (𝒯.cells j) k x) := by
  rw [𝒯.attributeIndex_eq_iff hx i]; simp only [mem_closedInterior_iff_area_sum]

/-- If pairwise distances between distinct nodes of `X` strictly exceed `𝒯.maxEdgeLength`, no
cell of `𝒯` can contain two distinct nodes of `X`. -/
theorem forall_eq_of_mem_cell_of_maxEdgeLength_lt {ι : Type*}
    (X : ι → EuclideanSpace ℝ (Fin 2))
    (hsep : ∀ a b : ι, a ≠ b → 𝒯.maxEdgeLength < ‖X a - X b‖)
    (i : Fin N) {a b : ι}
    (ha : X a ∈ (𝒯.cells i).closedInterior) (hb : X b ∈ (𝒯.cells i).closedInterior) :
    a = b := by
  by_contra hne; linarith [𝒯.norm_sub_le_maxEdgeLength i ha hb, hsep a b hne]

/-- Under pairwise node separation strictly exceeding `𝒯.maxEdgeLength`, the index attribution
map `a ↦ 𝒯.attributeIndex (X a) (hX a)` is injective. -/
theorem attributeIndex_injective_of_maxEdgeLength_lt {ι : Type*}
    (X : ι → EuclideanSpace ℝ (Fin 2)) (hX : ∀ a : ι, X a ∈ Ω)
    (hsep : ∀ a b : ι, a ≠ b → 𝒯.maxEdgeLength < ‖X a - X b‖) :
    Function.Injective fun a ↦ 𝒯.attributeIndex (X a) (hX a) := by
  intro a b hab; dsimp only at hab
  have ha := 𝒯.mem_attributed_cell (hX a)
  have hb := 𝒯.mem_attributed_cell (hX b); rw [← hab] at hb
  exact 𝒯.forall_eq_of_mem_cell_of_maxEdgeLength_lt X hsep _ ha hb

/-- Under pairwise node separation strictly exceeding `𝒯.maxEdgeLength`, the cell attribution
map `a ↦ 𝒯.attributeCell (X a) (hX a)` is injective. -/
theorem attributeCell_injective_of_maxEdgeLength_lt {ι : Type*}
    (X : ι → EuclideanSpace ℝ (Fin 2)) (hX : ∀ a : ι, X a ∈ Ω)
    (hsep : ∀ a b : ι, a ≠ b → 𝒯.maxEdgeLength < ‖X a - X b‖) :
    Function.Injective fun a ↦ 𝒯.attributeCell (X a) (hX a) := fun _ _ hab ↦
  𝒯.attributeIndex_injective_of_maxEdgeLength_lt X hX hsep (𝒯.cells_injective hab)

/-- Every triangle in `𝒯` containing at least one node of a separated node set `X` contains
precisely one node of `X`. -/
theorem existsUnique_mem_of_maxEdgeLength_lt {ι : Type*}
    (X : ι → EuclideanSpace ℝ (Fin 2))
    (hsep : ∀ a b : ι, a ≠ b → 𝒯.maxEdgeLength < ‖X a - X b‖)
    {t : Tri2} (ht : t ∈ Set.range 𝒯.cells) (hex : ∃ a : ι, X a ∈ t.closedInterior) :
    ∃! a : ι, X a ∈ t.closedInterior := by
  obtain ⟨i, rfl⟩ := ht; obtain ⟨a, ha⟩ := hex
  exact ⟨a, ha, fun _ hb ↦ 𝒯.forall_eq_of_mem_cell_of_maxEdgeLength_lt X hsep i hb ha⟩

/-- Under pairwise node separation strictly exceeding `𝒯.maxEdgeLength`, the extracted cell set
`Finset.univ.image (fun a ↦ 𝒯.attributeCell (X a) (hX a))` has cardinality `Fintype.card ι`. -/
theorem card_image_attributeCell_of_maxEdgeLength_lt {ι : Type*} [Fintype ι] [DecidableEq Tri2]
    (X : ι → EuclideanSpace ℝ (Fin 2)) (hX : ∀ a : ι, X a ∈ Ω)
    (hsep : ∀ a b : ι, a ≠ b → 𝒯.maxEdgeLength < ‖X a - X b‖) :
    (Finset.univ.image fun a ↦ 𝒯.attributeCell (X a) (hX a)).card = Fintype.card ι :=
  Finset.card_image_of_injective Finset.univ
    (𝒯.attributeCell_injective_of_maxEdgeLength_lt X hX hsep)

end PlanarTriangulation

/-! ### 6. Trigonometric Equivalence of the Separation Condition -/

/-- Equivalence between `h^2 < 2 * (1 - cos (π / (m + 1)))^2` and
`m < π / arccos (1 - √(h^2 / 2)) - 1` for `0 < h ≤ 2 * √2` and `m : ℕ`. -/
theorem sq_lt_two_mul_one_sub_cos_iff_lt_pi_div_arccos_sub_one {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ 2 * Real.sqrt 2) (m : ℕ) :
    h ^ 2 < 2 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 ↔
      (m : ℝ) < Real.pi / Real.arccos (1 - Real.sqrt (h ^ 2 / 2)) - 1 := by
  set x : ℝ := Real.sqrt (h ^ 2 / 2)
  have hx_sq : x ^ 2 = h ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx_le_two : x ≤ 2 := by
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h1 : h ^ 2 ≤ 8 := h2 ▸ sq_le_sq' (by linarith [hh_pos]) hh_le
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rcases eq_or_lt_of_le hx_le_two with hx2 | hx_lt
  · have hh_sq : h ^ 2 = 8 := by linarith [show x ^ 2 = 4 by rw [hx2]; norm_num]
    have hcos_ge := Real.neg_one_le_cos (Real.pi / ((m : ℝ) + 1))
    have hcos_le := Real.cos_le_one (Real.pi / ((m : ℝ) + 1))
    have hrhs_le : 2 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 ≤ 8 := by nlinarith
    have harc : Real.arccos (1 - x) = Real.pi := by
      rw [hx2, show (1 : ℝ) - 2 = -1 by norm_num, Real.arccos_neg_one]
    rw [hh_sq, harc, div_self Real.pi_pos.ne', sub_self]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
  · set θ : ℝ := Real.arccos (1 - x)
    have h1x_gt : -1 < 1 - x := by linarith
    have h1x_lt : 1 - x < 1 := by linarith
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr h1x_lt
    have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr h1x_gt
    have hcos_θ : Real.cos θ = 1 - x := Real.cos_arccos h1x_gt.le h1x_lt.le
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hphi_nn : 0 ≤ Real.pi / ((m : ℝ) + 1) := div_nonneg Real.pi_pos.le hm1_pos.le
    have hphi_le : Real.pi / ((m : ℝ) + 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hcos_le := Real.cos_le_one (Real.pi / ((m : ℝ) + 1))
    have h1 : h ^ 2 < 2 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 ↔
        x ^ 2 < (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 := by
      rw [hx_sq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have h2 : x ^ 2 < (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 ↔
        x < 1 - Real.cos (Real.pi / ((m : ℝ) + 1)) := by
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ pow_lt_pow_left₀ hlt hx_pos.le (by norm_num)⟩
      by_contra hge; push Not at hge
      linarith [pow_le_pow_left₀ (by linarith) hge 2]
    have h3 : x < 1 - Real.cos (Real.pi / ((m : ℝ) + 1)) ↔
        Real.cos (Real.pi / ((m : ℝ) + 1)) < Real.cos θ := by
      rw [hcos_θ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have h4 : Real.cos (Real.pi / ((m : ℝ) + 1)) < Real.cos θ ↔ θ < Real.pi / ((m : ℝ) + 1) :=
      Real.strictAntiOn_cos.lt_iff_gt ⟨hphi_nn, hphi_le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩
    have h5 : θ < Real.pi / ((m : ℝ) + 1) ↔ (m : ℝ) < Real.pi / θ - 1 := by
      rw [lt_div_iff₀ hm1_pos, ← lt_div_iff₀' hθ_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ### 7. Regular Friedrichs–Keller Triangulation of `[-1, 1]^2` -/

private noncomputable def scaleUnitToSquare :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (2 : ℝ) • x - WithLp.toLp 2 ![(1 : ℝ), 1]
  invFun y := (2 : ℝ)⁻¹ • (y + WithLp.toLp 2 ![(1 : ℝ), 1])
  linear :=
    { toFun := fun x ↦ (2 : ℝ) • x
      invFun := fun y ↦ (2 : ℝ)⁻¹ • y
      left_inv := fun x ↦ by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun y ↦ by dsimp only; rw [smul_smul]; norm_num
      map_add' := fun x y ↦ smul_add (2 : ℝ) x y
      map_smul' := fun r x ↦ smul_comm (2 : ℝ) r x }
  left_inv x := by dsimp only; rw [sub_add_cancel, smul_smul]; norm_num
  right_inv y := by dsimp only; rw [smul_smul]; norm_num
  map_vadd' p v := by
    change (2 : ℝ) • (v + p) - WithLp.toLp 2 ![(1 : ℝ), 1] =
      (2 : ℝ) • v + ((2 : ℝ) • p - WithLp.toLp 2 ![(1 : ℝ), 1])
    rw [smul_add]; abel

private lemma scaleUnitToSquare_apply (x : EuclideanSpace ℝ (Fin 2)) :
    scaleUnitToSquare x = (2 : ℝ) • x - WithLp.toLp 2 ![(1 : ℝ), 1] := rfl

private lemma scaleUnitToSquare_image_unitSquareClosed :
    scaleUnitToSquare '' FiniteElement.TaylorHood.unitSquareClosed =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1} := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [FiniteElement.TaylorHood.mem_unitSquareClosed_iff] at hx
    simp only [mem_ofPred_eq, scaleUnitToSquare_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  · intro hy
    refine ⟨scaleUnitToSquare.symm y, ?_, scaleUnitToSquare.apply_symm_apply y⟩
    rw [FiniteElement.TaylorHood.mem_unitSquareClosed_iff]
    have h0 : (scaleUnitToSquare.symm y) 0 = (2 : ℝ)⁻¹ * (y 0 + 1) := rfl
    have h1 : (scaleUnitToSquare.symm y) 1 = (2 : ℝ)⁻¹ * (y 1 + 1) := rfl
    simp only [mem_ofPred_eq, mem_Icc] at hy; rw [h0, h1]
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
      ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun k := k = 1
  left_inv b := by cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def friedrichsKellerEquiv (n : ℕ) : Fin (2 * n ^ 2) ≃ Fin n × Fin n × Bool :=
  ((Equiv.prodAssoc (Fin n) (Fin n) Bool).symm.trans
    ((finProdFinEquiv.prodCongr boolEquivFinTwo).trans
      (finProdFinEquiv.trans (finCongr (by ring))))).symm

private noncomputable def friedrichsKellerCell (n : ℕ) (hn : 1 ≤ n)
    (idx : Fin n × Fin n × Bool) : Tri2 :=
  (FiniteElement.TaylorHood.meshTriOfIdx n hn idx).map
    scaleUnitToSquare.toAffineMap scaleUnitToSquare.injective

private lemma friedrichsKellerCell_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (friedrichsKellerCell n hn) := fun _ _ h ↦
  FiniteElement.TaylorHood.meshTriOfIdx_injective n hn <| Affine.Simplex.ext fun k ↦
    scaleUnitToSquare.injective (congrArg (fun t : Tri2 ↦ t.points k) h)

private lemma friedrichsKellerCell_closedInterior (n : ℕ) (hn : 1 ≤ n)
    (idx : Fin n × Fin n × Bool) :
    (friedrichsKellerCell n hn idx).closedInterior =
      scaleUnitToSquare '' (FiniteElement.TaylorHood.meshTriOfIdx n hn idx).closedInterior :=
  Affine.Simplex.closedInterior_map _ _

private lemma friedrichsKellerCell_interior (n : ℕ) (hn : 1 ≤ n)
    (idx : Fin n × Fin n × Bool) :
    interior (friedrichsKellerCell n hn idx).closedInterior =
      scaleUnitToSquare ''
        interior (FiniteElement.TaylorHood.meshTriOfIdx n hn idx).closedInterior := by
  rw [friedrichsKellerCell_closedInterior]
  let H := scaleUnitToSquare.toContinuousAffineEquiv.toHomeomorph
  have hH : (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = scaleUnitToSquare := rfl
  rw [← hH, ← H.image_interior]

/-- Regular Friedrichs–Keller triangulation `𝒯_N^reg` of `[-1, 1]^2` with `N = 2 * n^2`
triangles (`1 ≤ n`), obtained by scaling the uniform `n × n` diagonal-split triangulation from
`[0, 1]^2` onto `[-1, 1]^2`. -/
noncomputable def friedrichsKellerTriangulation (n : ℕ) (hn : 1 ≤ n) :
    PlanarTriangulation
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1}
      (2 * n ^ 2) where
  cells k := friedrichsKellerCell n hn (friedrichsKellerEquiv n k)
  cells_injective := (friedrichsKellerCell_injective n hn).comp (friedrichsKellerEquiv n).injective
  union_eq := by
    have hidx : (⋃ k : Fin (2 * n ^ 2),
          (friedrichsKellerCell n hn (friedrichsKellerEquiv n k)).closedInterior) =
        ⋃ idx : Fin n × Fin n × Bool, (friedrichsKellerCell n hn idx).closedInterior := by
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩,
        fun ⟨idx, hidx⟩ ↦ ⟨(friedrichsKellerEquiv n).symm idx, by simpa using hidx⟩⟩
    rw [hidx]
    simp_rw [friedrichsKellerCell_closedInterior]
    rw [← image_iUnion]
    have hconf := FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh n hn
    have hcov : (⋃ idx : Fin n × Fin n × Bool,
          (FiniteElement.TaylorHood.meshTriOfIdx n hn idx).closedInterior) =
        FiniteElement.TaylorHood.unitSquareClosed := by
      rw [← FiniteElement.TaylorHood.closure_unitSquareOpen, ← hconf.1]
      ext x; simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨idx, hx⟩ ↦ by
          classical exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), hx⟩,
        fun ⟨T, hT, hx⟩ ↦ by
          classical obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hT; exact ⟨idx, hx⟩⟩
    rw [hcov, scaleUnitToSquare_image_unitSquareClosed]
  pairwise_disjoint_interior := by
    intro k₁ k₂ hne
    have hT_ne : FiniteElement.TaylorHood.meshTriOfIdx n hn (friedrichsKellerEquiv n k₁) ≠
        FiniteElement.TaylorHood.meshTriOfIdx n hn (friedrichsKellerEquiv n k₂) :=
      (FiniteElement.TaylorHood.meshTriOfIdx_injective n hn).ne
        ((friedrichsKellerEquiv n).injective.ne hne)
    have hconf := FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh n hn
    have hmem : ∀ idx, FiniteElement.TaylorHood.meshTriOfIdx n hn idx ∈
        FiniteElement.TaylorHood.uniformTriMesh n hn := fun idx ↦ by
      classical exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [friedrichsKellerCell_interior, friedrichsKellerCell_interior, Set.disjoint_left]
    rintro _ ⟨x, hx₁, rfl⟩ ⟨y, hy₂, heq⟩
    rw [← scaleUnitToSquare.injective heq] at hx₁
    exact Set.disjoint_left.mp (hconf.2.1 _ (hmem _) _ (hmem _) hT_ne) hx₁ hy₂

private lemma scaleUnitToSquare_gridPoint (n i j : ℕ) :
    scaleUnitToSquare (FiniteElement.TaylorHood.gridPoint n i j) =
      WithLp.toLp 2 ![2 * (i : ℝ) / n - 1, 2 * (j : ℝ) / n - 1] := by
  ext c; fin_cases c
  · change 2 * ((i : ℝ) / n) - 1 = 2 * (i : ℝ) / n - 1; ring
  · change 2 * ((j : ℝ) / n) - 1 = 2 * (j : ℝ) / n - 1; ring

/-- Exact equivalence indexing the `2 * n^2` cells of `friedrichsKellerTriangulation n hn` by
`(a, b, isUp) : Fin n × Fin n × Bool` with explicit grid-point vertex triples. -/
theorem friedrichsKellerTriangulation_exists_equiv (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : Fin (2 * n ^ 2) ≃ Fin n × Fin n × Bool,
      ∀ k : Fin (2 * n ^ 2),
        let a := (e k).1
        let b := (e k).2.1
        let isUp := (e k).2.2
        let g (i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![2 * (i : ℝ) / n - 1, 2 * (j : ℝ) / n - 1]
        ((friedrichsKellerTriangulation n hn).cells k).points =
          if isUp then ![g a.1 b.1, g (a.1 + 1) (b.1 + 1), g a.1 (b.1 + 1)]
          else ![g a.1 b.1, g (a.1 + 1) b.1, g (a.1 + 1) (b.1 + 1)] := by
  refine ⟨friedrichsKellerEquiv n, fun k ↦ ?_⟩
  rcases hfk : friedrichsKellerEquiv n k with ⟨a, b, isUp⟩
  dsimp only
  funext v
  change scaleUnitToSquare
      ((FiniteElement.TaylorHood.meshTriOfIdx n hn (friedrichsKellerEquiv n k)).points v) = _
  rw [hfk]
  cases isUp
  · fin_cases v
    · exact scaleUnitToSquare_gridPoint n a b
    · exact scaleUnitToSquare_gridPoint n (a + 1) b
    · exact scaleUnitToSquare_gridPoint n (a + 1) (b + 1)
  · fin_cases v
    · exact scaleUnitToSquare_gridPoint n a b
    · exact scaleUnitToSquare_gridPoint n (a + 1) (b + 1)
    · exact scaleUnitToSquare_gridPoint n a (b + 1)


/-- Every vertex of every triangle in `friedrichsKellerTriangulation n hn` is a grid point
`(2i/n - 1, 2j/n - 1)` with `i, j ≤ n`. -/
theorem friedrichsKellerTriangulation_vertex_mem_grid (n : ℕ) (hn : 1 ≤ n)
    (k : Fin (2 * n ^ 2)) (v : Fin 3) :
    ∃ i ≤ n, ∃ j ≤ n,
      ((friedrichsKellerTriangulation n hn).cells k).points v =
        WithLp.toLp 2 ![2 * (i : ℝ) / n - 1, 2 * (j : ℝ) / n - 1] := by
  change ∃ i ≤ n, ∃ j ≤ n,
    scaleUnitToSquare
        ((FiniteElement.TaylorHood.meshTriOfIdx n hn (friedrichsKellerEquiv n k)).points v) =
      WithLp.toLp 2 ![2 * (i : ℝ) / n - 1, 2 * (j : ℝ) / n - 1]
  rcases friedrichsKellerEquiv n k with ⟨a, b, isUp⟩
  cases isUp
  · fin_cases v
    · exact ⟨a.val, a.isLt.le, b.val, b.isLt.le, scaleUnitToSquare_gridPoint n a b⟩
    · exact ⟨a.val + 1, a.isLt, b.val, b.isLt.le, scaleUnitToSquare_gridPoint n (a + 1) b⟩
    · exact ⟨a.val + 1, a.isLt, b.val + 1, b.isLt, scaleUnitToSquare_gridPoint n (a + 1) (b + 1)⟩
  · fin_cases v
    · exact ⟨a.val, a.isLt.le, b.val, b.isLt.le, scaleUnitToSquare_gridPoint n a b⟩
    · exact ⟨a.val + 1, a.isLt, b.val + 1, b.isLt, scaleUnitToSquare_gridPoint n (a + 1) (b + 1)⟩
    · exact ⟨a.val, a.isLt.le, b.val + 1, b.isLt, scaleUnitToSquare_gridPoint n a (b + 1)⟩

private lemma norm_scaleUnitToSquare_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖scaleUnitToSquare u - scaleUnitToSquare v‖ = 2 * ‖u - v‖ := by
  have hsub : scaleUnitToSquare u - scaleUnitToSquare v = (2 : ℝ) • (u - v) := by
    simp only [scaleUnitToSquare_apply]; rw [smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

private lemma triMaxEdgeLength_friedrichsKellerCell (n : ℕ) (hn : 1 ≤ n)
    (idx : Fin n × Fin n × Bool) :
    triMaxEdgeLength (friedrichsKellerCell n hn idx) = 2 * Real.sqrt 2 / (n : ℝ) := by
  have hdiam_scale :
      triMaxEdgeLength (friedrichsKellerCell n hn idx) =
        2 * triMaxEdgeLength (FiniteElement.TaylorHood.meshTriOfIdx n hn idx) := by
    apply le_antisymm
    · rw [triMaxEdgeLength_le_iff]; intro j k
      change ‖scaleUnitToSquare ((FiniteElement.TaylorHood.meshTriOfIdx n hn idx).points j) -
        scaleUnitToSquare ((FiniteElement.TaylorHood.meshTriOfIdx n hn idx).points k)‖ ≤ _
      rw [norm_scaleUnitToSquare_sub]
      exact mul_le_mul_of_nonneg_left (le_triMaxEdgeLength _ j k) (by norm_num)
    · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2), triMaxEdgeLength_le_iff]; intro j k
      rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← norm_scaleUnitToSquare_sub]
      exact le_triMaxEdgeLength (friedrichsKellerCell n hn idx) j k
  rw [hdiam_scale, ← diam_closedInterior_eq_triMaxEdgeLength]
  have hdiam_mesh :
      Metric.diam (FiniteElement.TaylorHood.meshTriOfIdx n hn idx).closedInterior =
        Real.sqrt 2 / (n : ℝ) := by
    rcases idx with ⟨i, j, b⟩
    cases b
    · change Metric.diam (FiniteElement.TaylorHood.lowerTri n hn i j).closedInterior = _
      exact FiniteElement.TaylorHood.diam_lowerTri_closedInterior n hn i j
    · change Metric.diam (FiniteElement.TaylorHood.upperTri n hn i j).closedInterior = _
      exact FiniteElement.TaylorHood.diam_upperTri_closedInterior n hn i j
  rw [hdiam_mesh]; ring

/-- Maximal edge length of the regular Friedrichs–Keller triangulation equals `2 * √2 / n`. -/
@[simp]
theorem friedrichsKellerTriangulation_maxEdgeLength (n : ℕ) (hn : 1 ≤ n) :
    (friedrichsKellerTriangulation n hn).maxEdgeLength = 2 * Real.sqrt 2 / (n : ℝ) := by
  have hN : 0 < 2 * n ^ 2 := by positivity
  rw [(friedrichsKellerTriangulation n hn).maxEdgeLength_def hN]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    change triMaxEdgeLength (friedrichsKellerCell n hn (friedrichsKellerEquiv n k)) ≤ _
    exact (triMaxEdgeLength_friedrichsKellerCell n hn (friedrichsKellerEquiv n k)).le
  · have hmem := Finset.le_sup'
      (fun k : Fin (2 * n ^ 2) ↦ triMaxEdgeLength ((friedrichsKellerTriangulation n hn).cells k))
      (Finset.mem_univ ⟨0, hN⟩)
    change triMaxEdgeLength
      (friedrichsKellerCell n hn (friedrichsKellerEquiv n ⟨0, hN⟩)) ≤ _ at hmem
    rwa [triMaxEdgeLength_friedrichsKellerCell] at hmem

/-- Alternate form `2 * √2 / n = 4 / √(2 * n^2)` in terms of `N = 2 * n^2`. -/
theorem friedrichsKellerTriangulation_maxEdgeLength_eq_four_div_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (friedrichsKellerTriangulation n hn).maxEdgeLength =
      4 / Real.sqrt (2 * (n : ℝ) ^ 2) := by
  rw [friedrichsKellerTriangulation_maxEdgeLength n hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hn_pos.le]
  have hden1 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hden2 : Real.sqrt 2 * (n : ℝ) ≠ 0 := by positivity
  field_simp [hden1, hden2]; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Simplified separation condition for the regular Friedrichs–Keller triangulation. -/
theorem friedrichsKellerTriangulation_cond_iff (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    (friedrichsKellerTriangulation n hn).maxEdgeLength ^ 2 <
        2 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 ↔
      (m : ℝ) < Real.pi / Real.arccos (((n : ℝ) - 2) / (n : ℝ)) - 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh_val := friedrichsKellerTriangulation_maxEdgeLength n hn
  have hh_pos : 0 < (friedrichsKellerTriangulation n hn).maxEdgeLength := by
    rw [hh_val]; positivity
  have hh_le : (friedrichsKellerTriangulation n hn).maxEdgeLength ≤ 2 * Real.sqrt 2 := by
    rw [hh_val]; exact div_le_self (by positivity) (by exact_mod_cast hn)
  have harg : 1 - Real.sqrt ((friedrichsKellerTriangulation n hn).maxEdgeLength ^ 2 / 2) =
      ((n : ℝ) - 2) / (n : ℝ) := by
    rw [hh_val, show (2 * Real.sqrt 2 / (n : ℝ)) ^ 2 / 2 = (2 / (n : ℝ)) ^ 2 from by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_sq (by positivity)]
    field_simp [hn_pos.ne']
  rw [sq_lt_two_mul_one_sub_cos_iff_lt_pi_div_arccos_sub_one hh_pos hh_le m, harg]

end Papers.arxiv_2506_03025

end

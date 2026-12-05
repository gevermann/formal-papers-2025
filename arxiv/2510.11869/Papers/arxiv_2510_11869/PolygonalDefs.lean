module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Papers.arxiv_2510_11869.Defs

/-!
# Polygonal Side-Extension Rays and One-Step Non-Singularity

This module formalizes side-extension rays and the characterization of one-step non-singularity
for a strictly positively convex $n$-gon $Q$ in $\mathbb{R}^2$ from Section 2.1 (`sec:basics`,
`fourth_polygons.tex:190-211`) of Lael Edwards-Costa, *Outer length billiards on polygons*
(`arXiv:2510.11869v1`), proved under standard Lean axioms:

* **Side-extension rays**: `clockwiseSideRay`, `counterclockwiseSideRay`, `sideExtensionRay`,
  `allSideExtensions`, and disjointness from `Q.hull ℝ`.
* **Interior, diameter, and vertex-frame inequalities**: `interior_hull_nonempty`, `diam_hull_pos`,
  `areaForm_prev_next_pos`, `areaForm_edge_nonneg_of_mem_hull`, `areaForm_prev_nonneg_of_mem_hull`.
* **One-step non-singularity equivalence**:
  `IsOneStepNonsingular (Q.hull ℝ) x ↔ x ∉ Q.hull ℝ ∧ ∀ i, x ∉ clockwiseSideRay Q i`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Euclidean and Affine Line Helpers -/

private noncomputable def perpVec (u : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]

private lemma perpVec_zero (u : Plane) : perpVec u 0 = -u 1 := rfl
private lemma perpVec_one (u : Plane) : perpVec u 1 = u 0 := rfl

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma inner_perpVec_left (u v : Plane) : inner ℝ (perpVec u) v = areaForm u v := by
  rw [inner_fin2, perpVec_zero, perpVec_one, stdPlaneOrientation_areaForm_apply]; ring

private lemma norm_perpVec (u : Plane) : ‖perpVec u‖ = ‖u‖ := by
  nlinarith [norm_nonneg (perpVec u), norm_nonneg u, show ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 by
    rw [norm_sq_fin2, norm_sq_fin2, perpVec_zero, perpVec_one]; ring]

private lemma areaForm_cramer (u v w : Plane) :
    areaForm u v • w = areaForm w v • u + areaForm u w • v := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stdPlaneOrientation_areaForm_apply] <;> ring

private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, inner_fin2, norm_sq_fin2] <;>
    first | linear_combination -u 1 * hdet | linear_combination u 0 * hdet

private lemma finrank_direction_line {p q : Plane} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

private lemma eq_line_of_finrank_one {ℓ : AffineSubspace ℝ Plane}
    (hfr : Module.finrank ℝ ℓ.direction = 1) {p q : Plane} (hp : p ∈ ℓ) (hq : q ∈ ℓ)
    (hpq : p ≠ q) : ℓ = line[ℝ, p, q] :=
  (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le (Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_le.mpr (pair_subset hp hq)))
    ((finrank_direction_line hpq).trans hfr.symm)) ⟨p, left_mem_affineSpan_pair ℝ p q⟩
    (affineSpan_le.mpr (pair_subset hp hq))).symm

private lemma mem_line_iff_areaForm_eq_zero {p q z : Plane} (hpq : p ≠ q) :
    z ∈ line[ℝ, p, q] ↔ areaForm (q - p) (z - p) = 0 := by
  refine ⟨fun hz ↦ ?_, fun h0 ↦ (show AffineMap.lineMap p q (inner ℝ (q - p) (z - p) /
      ‖q - p‖ ^ 2) = z by rw [AffineMap.lineMap_apply_module',
        ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hpq.symm) h0, sub_add_cancel]) ▸
    AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)⟩
  rcases Submodule.mem_span_singleton.mp (by
    simpa [direction_affineSpan, vectorSpan_pair] using
      AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)) with ⟨t, ht⟩
  rw [← show t • (p - q) = z - p from ht, map_smul, smul_eq_mul, show p - q = -(q - p) by abel,
    map_neg, Orientation.areaForm_apply_self, neg_zero, mul_zero]

private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, c - b = -((1 - θ) / θ) • (a - b) ∧ a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_, ?_⟩ <;>
    (ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢)
  · field_simp [h0.ne']; linear_combination hi
  · field_simp [(sub_pos.mpr h1).ne']; linear_combination hi

private lemma sbtw_of_sub_eq_pos_smul {a b c : Plane} (hab : a ≠ b) {t : ℝ} (ht : 0 < t)
    (hc : c - b = t • (b - a)) : Sbtw ℝ a b c := by
  have h1 : 0 < 1 + t := by linarith
  have hca : c - a = (1 + t) • (b - a) := by
    rw [show c - a = (c - b) + (b - a) by abel, hc]; module
  have hl : AffineMap.lineMap a c (1 / (1 + t)) = b := by
    rw [AffineMap.lineMap_apply_module', hca]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h1.ne']; ring
  exact hl ▸ sbtw_lineMap_iff.mpr ⟨fun hac ↦ hab (by
    have h0 : (1 + t) • (b - a) = 0 := by rw [← hca, hac, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left h1.ne')).symm),
    ⟨div_pos one_pos h1, (div_lt_one h1).mpr (by linarith)⟩⟩

/-! ### Section 1: Polygonal Side-Extension Rays and One-Step Non-Singularity -/

section SideExtensions

variable {n : ℕ}

/-- Clockwise side-extension ray of edge `i` of `Q`, extending past `Q i` away from
`Q (finRotate n i)`. -/
def clockwiseSideRay (Q : Polygon Plane n) (i : Fin n) : Set Plane :=
  {x | Sbtw ℝ (Q (finRotate n i)) (Q i) x}

/-- Definitional expansion of `clockwiseSideRay`. -/
theorem clockwiseSideRay_def (Q : Polygon Plane n) (i : Fin n) :
    clockwiseSideRay Q i = {x | Sbtw ℝ (Q (finRotate n i)) (Q i) x} := by rfl

/-- Membership characterization of `clockwiseSideRay`. -/
@[simp] theorem mem_clockwiseSideRay_iff {Q : Polygon Plane n} {i : Fin n} {x : Plane} :
    x ∈ clockwiseSideRay Q i ↔ Sbtw ℝ (Q (finRotate n i)) (Q i) x := by exact Iff.rfl

/-- Counterclockwise side-extension ray of edge `i` of `Q`, extending past `Q (finRotate n i)`
away from `Q i`. -/
def counterclockwiseSideRay (Q : Polygon Plane n) (i : Fin n) : Set Plane :=
  {x | Sbtw ℝ (Q i) (Q (finRotate n i)) x}

/-- Definitional expansion of `counterclockwiseSideRay`. -/
theorem counterclockwiseSideRay_def (Q : Polygon Plane n) (i : Fin n) :
    counterclockwiseSideRay Q i = {x | Sbtw ℝ (Q i) (Q (finRotate n i)) x} := by rfl

/-- Membership characterization of `counterclockwiseSideRay`. -/
@[simp] theorem mem_counterclockwiseSideRay_iff {Q : Polygon Plane n} {i : Fin n} {x : Plane} :
    x ∈ counterclockwiseSideRay Q i ↔ Sbtw ℝ (Q i) (Q (finRotate n i)) x := by exact Iff.rfl

/-- Directed side-extension ray of edge `i` of `Q` (`true` for counterclockwise, `false` for
clockwise). -/
def sideExtensionRay (Q : Polygon Plane n) (i : Fin n) (dir : Bool) : Set Plane :=
  if dir then counterclockwiseSideRay Q i else clockwiseSideRay Q i

/-- Definitional expansion of `sideExtensionRay`. -/
theorem sideExtensionRay_def (Q : Polygon Plane n) (i : Fin n) (dir : Bool) :
    sideExtensionRay Q i dir =
      if dir then counterclockwiseSideRay Q i else clockwiseSideRay Q i := by rfl

/-- Counterclockwise specialization of `sideExtensionRay`. -/
@[simp] theorem sideExtensionRay_true (Q : Polygon Plane n) (i : Fin n) :
    sideExtensionRay Q i true = counterclockwiseSideRay Q i := by rfl

/-- Clockwise specialization of `sideExtensionRay`. -/
@[simp] theorem sideExtensionRay_false (Q : Polygon Plane n) (i : Fin n) :
    sideExtensionRay Q i false = clockwiseSideRay Q i := by rfl

/-- Union of all `2n` clockwise and counterclockwise side-extension rays of `Q`. -/
def allSideExtensions (Q : Polygon Plane n) : Set Plane :=
  ⋃ i : Fin n, clockwiseSideRay Q i ∪ counterclockwiseSideRay Q i

/-- Definitional expansion of `allSideExtensions`. -/
theorem allSideExtensions_def (Q : Polygon Plane n) :
    allSideExtensions Q = ⋃ i : Fin n, clockwiseSideRay Q i ∪ counterclockwiseSideRay Q i := by rfl

/-- Membership characterization of `allSideExtensions`. -/
@[simp] theorem mem_allSideExtensions_iff {Q : Polygon Plane n} {x : Plane} :
    x ∈ allSideExtensions Q ↔
      ∃ i : Fin n, x ∈ clockwiseSideRay Q i ∨ x ∈ counterclockwiseSideRay Q i := by
  simp [allSideExtensions_def]

/-- Every strictly positively convex `n`-gon has `NeZero n`. -/
theorem neZero_of_isStrictlyPosConvex {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) : NeZero n :=
  ⟨by have := hQ.three_le; omega⟩

/-- The convex hull of a strictly positively convex polygon is nonempty. -/
theorem hull_nonempty {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) : (Q.hull ℝ).Nonempty :=
  ⟨Q ⟨0, by have := hQ.three_le; omega⟩, Q.apply_mem_hull ℝ _⟩

/-- The interior of the convex hull of a strictly positively convex polygon is nonempty. -/
theorem interior_hull_nonempty {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) : (interior (Q.hull ℝ)).Nonempty := by
  have hn := hQ.three_le
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hrot0 : finRotate n i₀ = i₁ :=
    Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp [i₀]; omega))
  set u := Q i₁ - Q i₀
  set v := Q i₂ - Q i₀
  have huv : 0 < areaForm u v := by
    simpa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot0, u, v] using
      hQ.vertex_mem_openEdgeHalfPlane i₀ i₂ (by simp [i₂, i₀, Fin.ext_iff])
        (by rw [hrot0]; simp [i₂, i₁, Fin.ext_iff])
  let U : Set Plane := {z | 0 < areaForm (z - Q i₀) v ∧ 0 < areaForm u (z - Q i₀) ∧
    areaForm (z - Q i₀) v + areaForm u (z - Q i₀) < areaForm u v}
  have hU_open : IsOpen U := by
    have hc1 : Continuous (fun z : Plane ↦ areaForm (z - Q i₀) v) := by
      have : (fun z : Plane ↦ areaForm (z - Q i₀) v) = fun z ↦ -areaForm v (z - Q i₀) :=
        funext fun z ↦ stdPlaneOrientation.areaForm_swap (z - Q i₀) v
      rw [this]
      exact ((areaForm v).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).neg
    have hc2 : Continuous (fun z : Plane ↦ areaForm u (z - Q i₀)) :=
      (areaForm u).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
    exact (isOpen_lt continuous_const hc1).inter
      ((isOpen_lt continuous_const hc2).inter (isOpen_lt (hc1.add hc2) continuous_const))
  have hU_sub : U ⊆ Q.hull ℝ := fun z ⟨h1, h2, h3⟩ ↦ by
    set α := areaForm (z - Q i₀) v / areaForm u v
    set β := areaForm u (z - Q i₀) / areaForm u v
    have hα : 0 < α := div_pos h1 huv
    have hβ : 0 < β := div_pos h2 huv
    have hαβ : α + β < 1 := by dsimp [α, β]; rw [← add_div, div_lt_one huv]; exact h3
    have hz_eq : z = (1 - (α + β)) • Q i₀ + (α + β) •
        ((α / (α + β)) • Q i₁ + (β / (α + β)) • Q i₂) := by
      have hc := areaForm_cramer u v (z - Q i₀)
      have hsub : z - Q i₀ = α • u + β • v := smul_right_injective Plane huv.ne' (by
        dsimp only [α, β]
        rw [hc, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ huv.ne',
          mul_div_cancel₀ _ huv.ne'])
      have hsum_pos : (α + β) ≠ 0 := (add_pos hα hβ).ne'
      rw [← sub_add_cancel z (Q i₀), hsub]; dsimp [u, v]
      ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsum_pos]; ring
    rw [hz_eq]
    exact (Q.convex_hull ℝ) (Q.apply_mem_hull ℝ i₀)
      ((Q.convex_hull ℝ) (Q.apply_mem_hull ℝ i₁) (Q.apply_mem_hull ℝ i₂)
        (div_nonneg hα.le (add_pos hα hβ).le) (div_nonneg hβ.le (add_pos hα hβ).le)
        (by rw [← add_div, div_self (add_pos hα hβ).ne']))
      (by linarith) (by linarith) (by ring)
  let g := Q i₀ + (3⁻¹ : ℝ) • u + (3⁻¹ : ℝ) • v
  have hgU : g ∈ U := by
    have hsub : g - Q i₀ = (3⁻¹ : ℝ) • u + (3⁻¹ : ℝ) • v := by dsimp [g]; abel
    refine ⟨?_, ?_, ?_⟩ <;> rw [hsub]
    · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        Orientation.areaForm_apply_self, smul_eq_mul]
      linarith
    · simp only [map_add, map_smul, Orientation.areaForm_apply_self, smul_eq_mul]
      linarith
    · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        Orientation.areaForm_apply_self, smul_eq_mul]
      linarith
  exact ⟨g, mem_interior.mpr ⟨U, hU_sub, hU_open, hgU⟩⟩

/-- The diameter of the convex hull of a strictly positively convex polygon is strictly positive. -/
theorem diam_hull_pos {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) : 0 < Metric.diam (Q.hull ℝ) := by
  have hn := hQ.three_le
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : Q i₀ ≠ Q i₁ := hQ.injective.ne (by simp [i₀, i₁, Fin.ext_iff])
  exact lt_of_lt_of_le (dist_pos.mpr hne)
    (Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ i₀) (Q.apply_mem_hull ℝ i₁))

/-- Adjacent edge turn orientation at vertex `k` is strictly positive for strictly positively
convex polygons. -/
theorem areaForm_prev_next_pos {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) :
    0 < areaForm (Q k - Q ((finRotate n).symm k)) (Q (finRotate n k) - Q k) := by
  have h := hQ.areaForm_edgeVec_pos ((finRotate n).symm k)
  rw [Polygon.edgeVec_def, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    Equiv.apply_symm_apply] at h
  exact h

/-- Every point `z ∈ Q.hull ℝ` lies on the nonnegative side of edge `i`. -/
theorem areaForm_edge_nonneg_of_mem_hull {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin n) {z : Plane}
    (hz : z ∈ Q.hull ℝ) : 0 ≤ areaForm (Q (finRotate n i) - Q i) (z - Q i) := by
  simpa [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def] using
    mem_iInter.mp (Polygon.hull_subset_iInter_closedEdgeHalfPlane hQ.isWeaklyPosConvex hz) i

/-- Every point `z ∈ Q.hull ℝ` lies on the nonnegative side of the incoming edge at `k`. -/
theorem areaForm_prev_nonneg_of_mem_hull {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) {z : Plane}
    (hz : z ∈ Q.hull ℝ) : 0 ≤ areaForm (Q k - Q ((finRotate n).symm k)) (z - Q k) := by
  let j := (finRotate n).symm k
  have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
  have h := areaForm_edge_nonneg_of_mem_hull hQ j hz
  rwa [hj, show z - Q j = (z - Q k) + (Q k - Q j) by abel, map_add,
    Orientation.areaForm_apply_self, add_zero] at h

/-- Cramer identity at vertex `k` relating `areaForm (x - Q k) (z - Q k)` to edge forms. -/
theorem areaForm_edgeFrame_cramer (Q : Polygon Plane n) (k : Fin n) (x z : Plane) :
    areaForm (Q k - Q ((finRotate n).symm k)) (Q (finRotate n k) - Q k) *
        areaForm (x - Q k) (z - Q k) =
      (-areaForm (Q (finRotate n k) - Q k) (x - Q k)) *
          areaForm (Q k - Q ((finRotate n).symm k)) (z - Q k) +
        areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) *
          areaForm (Q (finRotate n k) - Q k) (z - Q k) := by
  have hc := areaForm_cramer (Q k - Q ((finRotate n).symm k)) (Q (finRotate n k) - Q k) (x - Q k)
  rw [stdPlaneOrientation.areaForm_swap (x - Q k) (Q (finRotate n k) - Q k)] at hc
  have h1 := congrArg (fun w ↦ areaForm w (z - Q k)) hc
  simpa [map_add, map_smul, smul_eq_mul] using h1

/-- Vanishing of both incident edge forms at `k` forces `z = Q k`. -/
theorem eq_apply_of_areaForm_edgeFrame_zero {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) {z : Plane}
    (hu0 : areaForm (Q k - Q ((finRotate n).symm k)) (z - Q k) = 0)
    (hv0 : areaForm (Q (finRotate n k) - Q k) (z - Q k) = 0) : z = Q k := by
  have huv := areaForm_prev_next_pos hQ k
  have hzc := areaForm_cramer (Q k - Q ((finRotate n).symm k)) (Q (finRotate n k) - Q k) (z - Q k)
  rw [stdPlaneOrientation.areaForm_swap (z - Q k), hv0, hu0, neg_zero, zero_smul, zero_smul,
    add_zero] at hzc
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzc).resolve_left huv.ne')

private lemma edge_segment_subset_frontier_hull {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin n) :
    segment ℝ (Q i) (Q (finRotate n i)) ⊆ frontier (Q.hull ℝ) := by
  have he : 0 < ‖Q (finRotate n i) - Q i‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (hQ.isWeaklyPosConvex.hasNondegenerateEdges i).symm)
  intro w hw
  refine ⟨subset_closure ((Q.convex_hull ℝ).segment_subset (Q.apply_mem_hull ℝ i)
    (Q.apply_mem_hull ℝ (finRotate n i)) hw), fun hw_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw_int)
  rcases hw with ⟨α, β, -, -, hαβ, rfl⟩
  let v := Q (finRotate n i) - Q i
  have hw_sub : (α • Q i + β • Q (finRotate n i)) - Q i = β • v := by
    dsimp [v]; ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (Q i m) * hαβ
  let δ := r / (2 * ‖v‖)
  let z := (α • Q i + β • Q (finRotate n i)) - δ • perpVec v
  have hzK : z ∈ Q.hull ℝ := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_perpVec,
      Real.norm_of_nonneg (div_nonneg hr.le (by positivity)), div_mul_eq_mul_div,
      mul_div_mul_right _ _ he.ne']
    linarith)
  have hnn := areaForm_edge_nonneg_of_mem_hull hQ i hzK
  rw [show z - Q i = β • v - δ • perpVec v by rw [← hw_sub]; exact sub_right_comm ..,
    map_sub, map_smul, Orientation.areaForm_apply_self, smul_zero, zero_sub, map_smul,
    smul_eq_mul, ← inner_perpVec_left, real_inner_self_eq_norm_sq, norm_perpVec,
    show δ * ‖v‖ ^ 2 = (r / 2) * ‖v‖ by dsimp [δ]; field_simp [he.ne']] at hnn
  nlinarith

/-- Points on any clockwise side-extension ray lie strictly outside `Q.hull ℝ`. -/
theorem notMem_hull_of_mem_clockwiseSideRay {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {i : Fin n} {x : Plane}
    (hx : x ∈ clockwiseSideRay Q i) : x ∉ Q.hull ℝ := by
  intro hxK
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hvec, -⟩ := sbtw_sub_eq_smul (mem_clockwiseSideRay_iff.mp hx)
  have hturn := areaForm_prev_next_pos hQ i
  have hnn := areaForm_prev_nonneg_of_mem_hull hQ i hxK
  rw [hvec, map_smul, smul_eq_mul] at hnn
  nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]

/-- Points on any counterclockwise side-extension ray lie strictly outside `Q.hull ℝ`. -/
theorem notMem_hull_of_mem_counterclockwiseSideRay {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {i : Fin n} {x : Plane}
    (hx : x ∈ counterclockwiseSideRay Q i) : x ∉ Q.hull ℝ := by
  intro hxK
  let k := finRotate n i
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hvec, -⟩ := sbtw_sub_eq_smul (mem_counterclockwiseSideRay_iff.mp hx)
  have hturn : 0 < areaForm (Q k - Q i) (Q (finRotate n k) - Q k) := by
    have h := hQ.areaForm_edgeVec_pos i
    rw [Polygon.edgeVec_def, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub] at h
    exact h
  have hnn := areaForm_edge_nonneg_of_mem_hull hQ k hxK
  rw [hvec, show Q i - Q k = -(Q k - Q i) by abel, smul_neg, neg_smul, neg_neg, map_smul,
    smul_eq_mul, stdPlaneOrientation.areaForm_swap (Q (finRotate n k) - Q k)] at hnn
  nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]

/-- Every point of `allSideExtensions Q` lies outside `Q.hull ℝ`. -/
theorem notMem_hull_of_mem_allSideExtensions {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane}
    (hx : x ∈ allSideExtensions Q) : x ∉ Q.hull ℝ := by
  rcases mem_allSideExtensions_iff.mp hx with ⟨i, hcw | hccw⟩
  · exact notMem_hull_of_mem_clockwiseSideRay hQ hcw
  · exact notMem_hull_of_mem_counterclockwiseSideRay hQ hccw

/-- Minimum-image existence of a vertex touching an affine-nonnegative support functional. -/
theorem exists_vertex_eq_zero_of_affine_nonneg {Q : Polygon Plane n}
    (φ : Plane →ᵃ[ℝ] ℝ) (hnn : ∀ k : Fin n, 0 ≤ φ (Q k)) {q₀ : Plane} (hq₀ : q₀ ∈ Q.hull ℝ)
    (hq₀_le : φ q₀ ≤ 0) : ∃ k : Fin n, φ (Q k) = 0 := by
  have : NeZero n := ⟨fun hn ↦ by subst hn; simp at hq₀⟩
  by_contra hall
  push Not at hall
  have hpos : ∀ k : Fin n, 0 < φ (Q k) := fun k ↦ (hnn k).lt_of_ne' (hall k)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ φ (Q k)) Finset.univ_nonempty
  set ε := φ (Q k₀)
  have hsub : Q.hull ℝ ⊆ {z : Plane | ε ≤ φ z} := by
    rw [Polygon.hull_def]
    refine convexHull_min ?_ ((convex_Ici ε).affine_preimage φ)
    rintro _ ⟨k, rfl⟩
    exact hk₀ k (Finset.mem_univ k)
  have hle : ε ≤ φ q₀ := hsub hq₀
  linarith [hpos k₀]

private lemma exists_vertex_mem_rightSupportLine {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane} (hxo : x ∉ Q.hull ℝ) :
    ∃ k : Fin n, Q k ∈ rightSupportLine (Q.hull ℝ) x := by
  obtain ⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, hr⟩ := isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
  have hxq₀ : x ≠ q₀ := fun h ↦ hxo (h ▸ hq₀K)
  let φ : Plane →ᵃ[ℝ] ℝ := AffineMap.mk' (fun z ↦ -areaForm (x - q₀) (z - q₀))
    (-areaForm (x - q₀)) q₀ fun _ ↦ by simp [vsub_eq_sub]
  obtain ⟨k, hk0⟩ := exists_vertex_eq_zero_of_affine_nonneg (Q := Q) φ
    (fun k ↦ neg_nonneg.mpr (hr q₀ ⟨hq₀K, hq₀ℓ⟩ (Q k) (Q.apply_mem_hull ℝ k))) hq₀K (by simp [φ])
  refine ⟨k, eq_line_of_finrank_one hfr hxℓ hq₀ℓ hxq₀ ▸ (mem_line_iff_areaForm_eq_zero hxq₀).mpr ?_⟩
  have h0 : areaForm (x - q₀) (Q k - q₀) = 0 := neg_eq_zero.mp hk0
  rw [show x - q₀ = -(q₀ - x) by abel, map_neg, LinearMap.neg_apply, neg_eq_zero] at h0
  rw [show Q k - x = (Q k - q₀) + (q₀ - x) by abel, map_add, h0, Orientation.areaForm_apply_self,
    add_zero]

private lemma rightSupport_unique_of_not_cw {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane} (hxo : x ∉ Q.hull ℝ)
    (hcw : ∀ i : Fin n, x ∉ clockwiseSideRay Q i) {k : Fin n}
    (hk : Q k ∈ rightSupportLine (Q.hull ℝ) x) :
    ∀ z ∈ Q.hull ℝ ∩ (rightSupportLine (Q.hull ℝ) x : Set Plane), z = Q k := by
  obtain ⟨hfr, hxℓ, -, hr⟩ := isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
  let j := (finRotate n).symm k
  set u := Q k - Q j
  set v := Q (finRotate n k) - Q k
  have huv : 0 < areaForm u v := areaForm_prev_next_pos hQ k
  have hk_sup := hr (Q k) ⟨Q.apply_mem_hull ℝ k, hk⟩
  have hc_nn : 0 ≤ -areaForm u (x - Q k) := by
    have h1 := hk_sup (Q j) (Q.apply_mem_hull ℝ j)
    rw [show Q j - Q k = -u by dsimp [u]; abel, map_neg, stdPlaneOrientation.areaForm_swap] at h1
    linarith
  have hd_nn : 0 ≤ areaForm v (x - Q k) := by
    have h2 := hk_sup (Q (finRotate n k)) (Q.apply_mem_hull ℝ (finRotate n k))
    rw [stdPlaneOrientation.areaForm_swap] at h2; linarith
  have hcramer_x := areaForm_cramer u v (x - Q k)
  rw [stdPlaneOrientation.areaForm_swap (x - Q k) v] at hcramer_x
  have hd_pos : 0 < areaForm v (x - Q k) := hd_nn.lt_of_ne' fun hd0 ↦ by
    rw [hd0, neg_zero, zero_smul, zero_add] at hcramer_x
    have hc_pos : 0 < -areaForm u (x - Q k) := hc_nn.lt_of_ne' fun hc0 ↦ hxo (by
      have hau0 : areaForm u (x - Q k) = 0 := by linarith
      have h0 : areaForm u v • (x - Q k) = 0 := by rw [hcramer_x, hau0, zero_smul]
      exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left huv.ne')) ▸ Q.apply_mem_hull ℝ k)
    refine hcw k (mem_clockwiseSideRay_iff.mpr (sbtw_of_sub_eq_pos_smul
      (hQ.isWeaklyPosConvex.hasNondegenerateEdges k).symm (div_pos hc_pos huv) ?_))
    rw [show Q k - Q (finRotate n k) = -v by dsimp [v]; abel, smul_neg, ← neg_smul]
    exact smul_right_injective Plane huv.ne' (by
      dsimp only
      rw [hcramer_x, smul_smul]
      exact congrArg (· • v) (by field_simp [huv.ne']))
  have hc_pos : 0 < -areaForm u (x - Q k) := hc_nn.lt_of_ne' fun hc0 ↦ by
    have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
    have hau0 : areaForm u (x - Q k) = 0 := by linarith
    rw [hau0, zero_smul, add_zero] at hcramer_x
    set s := areaForm v (x - Q k) / areaForm u v
    have hs_pos : 0 < s := div_pos hd_pos huv
    have hx_eq : x - Q k = (-s) • u := smul_right_injective Plane huv.ne' (by
      dsimp only [s]; rw [hcramer_x, smul_smul, mul_neg, mul_div_cancel₀ _ huv.ne'])
    rcases le_or_gt s 1 with hs1 | hs1
    · refine hxo (Q.edgeSet_subset_hull ℝ j ?_)
      have hx_edge : Q.edgePath ℝ j (1 - s) = x := by
        rw [Polygon.edgePath, AffineMap.lineMap_apply_module', hj,
          show (1 - s) • (Q k - Q j) + Q j = Q k + (-s) • u by dsimp [u]; module,
          ← hx_eq, add_sub_cancel]
      exact hx_edge ▸ Q.edgePath_mem_edgeSet j ⟨by linarith, by linarith⟩
    · refine hcw j (mem_clockwiseSideRay_iff.mpr (sbtw_of_sub_eq_pos_smul
        (hj ▸ (hQ.isWeaklyPosConvex.hasNondegenerateEdges j).symm) (sub_pos.mpr hs1) ?_))
      rw [hj, show x - Q j = (x - Q k) + u by dsimp [u]; abel, hx_eq,
        show Q j - Q k = -u by dsimp [u]; abel, smul_neg, ← neg_smul]
      ext m; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  intro z ⟨hzK, hzℓ⟩
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  have hz_zero : areaForm (x - Q k) (z - Q k) = 0 := by
    have hz_line := (mem_line_iff_areaForm_eq_zero hxk).mp
      (eq_line_of_finrank_one hfr hxℓ hk hxk ▸ hzℓ)
    rwa [show z - x = (z - Q k) - (x - Q k) by abel, show Q k - x = -(x - Q k) by abel,
      map_neg, LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero,
      neg_eq_zero] at hz_line
  have hcomb := areaForm_edgeFrame_cramer Q k x z
  change areaForm u v * areaForm (x - Q k) (z - Q k) =
    (-areaForm v (x - Q k)) * areaForm u (z - Q k) + areaForm u (x - Q k) * areaForm v (z - Q k)
    at hcomb
  rw [hz_zero, mul_zero] at hcomb
  have hu_z : 0 ≤ areaForm u (z - Q k) := areaForm_prev_nonneg_of_mem_hull hQ k hzK
  have hv_z : 0 ≤ areaForm v (z - Q k) := areaForm_edge_nonneg_of_mem_hull hQ k hzK
  have hu0 : areaForm u (z - Q k) = 0 := by nlinarith
  have hv0 : areaForm v (z - Q k) = 0 := by nlinarith
  exact eq_apply_of_areaForm_edgeFrame_zero hQ k hu0 hv0

/-- Outside `Q.hull ℝ`, `LiesOnClockwiseBoundaryExtension (Q.hull ℝ) x` holds if and only if `x`
lies on `clockwiseSideRay Q i` for some edge `i`. -/
theorem liesOnClockwiseBoundaryExtension_hull_iff_of_notMem {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane} (hxo : x ∉ Q.hull ℝ) :
    LiesOnClockwiseBoundaryExtension (Q.hull ℝ) x ↔ ∃ i : Fin n, x ∈ clockwiseSideRay Q i := by
  refine ⟨fun hcw_ext ↦ by_contra fun hno ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · push Not at hno
    obtain ⟨k, hk⟩ := exists_vertex_mem_rightSupportLine hQ hxo
    have huniq : ∃! p, p ∈ Q.hull ℝ ∩ (rightSupportLine (Q.hull ℝ) x : Set Plane) :=
      ⟨Q k, ⟨Q.apply_mem_hull ℝ k, hk⟩, rightSupport_unique_of_not_cw hQ hxo hno hk⟩
    exact ((isOneStepNonsingular_iff_existsUnique_rightSupportLine Q.isCompact_hull
      (Q.convex_hull ℝ) (hull_nonempty hQ)).mpr ⟨hxo,
        not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x, huniq⟩
      ).not_liesOnClockwiseBoundaryExtension hcw_ext
  · rw [liesOnClockwiseBoundaryExtension_iff]
    have hseg := edge_segment_subset_frontier_hull hQ i
    exact ⟨Q i, hseg (left_mem_segment ℝ _ _), Q (finRotate n i), hseg (right_mem_segment ℝ _ _),
      hseg, fun z hz ↦ areaForm_edge_nonneg_of_mem_hull hQ i hz, mem_clockwiseSideRay_iff.mp hi⟩

/-- For a strictly positively convex polygon `Q`, `IsOneStepNonsingular (Q.hull ℝ) x` holds if and
only if `x ∉ Q.hull ℝ` and `x` avoids all clockwise side-extension rays of `Q`. -/
theorem isOneStepNonsingular_hull_iff {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane} :
    IsOneStepNonsingular (Q.hull ℝ) x ↔ x ∉ Q.hull ℝ ∧ ∀ i : Fin n, x ∉ clockwiseSideRay Q i := by
  rw [isOneStepNonsingular_iff_of_interior_nonempty (interior_hull_nonempty hQ)]
  refine and_congr_right fun hxo ↦ ?_
  rw [liesOnClockwiseBoundaryExtension_hull_iff_of_notMem hQ hxo]
  push Not; rfl

/-- For `x ∉ Q.hull ℝ`, `IsOneStepNonsingular (Q.hull ℝ) x` holds if and only if `x` avoids all
clockwise side-extension rays of `Q`. -/
theorem isOneStepNonsingular_hull_iff_of_notMem {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane} (hxo : x ∉ Q.hull ℝ) :
    IsOneStepNonsingular (Q.hull ℝ) x ↔ ∀ i : Fin n, x ∉ clockwiseSideRay Q i := by
  rw [isOneStepNonsingular_hull_iff hQ, and_iff_right hxo]

end SideExtensions

end Papers.arxiv_2510_11869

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

public import Papers.arxiv_2510_11869.PolygonalDefs

/-!
# Visible Left and Right Vertices, Convex Wedges, and Billiard Transitions

This module formalizes the visible left and right vertices $L(x), R(x)$ of a strictly positively
convex $n$-gon $Q \subset \mathbb{R}^2$, their convex exterior wedge partitions, unique support
contacts, and the transition laws under `outerLengthBilliard (Q.hull ℝ)` (Section 3.2,
`fourth_polygons.tex:490-509`) of Lael Edwards-Costa, *Outer length billiards on polygons*
(`arXiv:2510.11869v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Affine Helpers -/

private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, PiLp.inner_apply, Fin.sum_univ_two,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] <;>
    simp only [RCLike.inner_apply, conj_trivial] <;>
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

private lemma exists_pos_smul_of_mem_line {K : Set Plane} {x : Plane}
    {ℓ : AffineSubspace ℝ Plane} (hKv : Convex ℝ K) (hxo : x ∉ K)
    (hfr : Module.finrank ℝ ℓ.direction = 1) (hxℓ : x ∈ ℓ) {p q : Plane} (hpK : p ∈ K)
    (hpℓ : p ∈ ℓ) (hqK : q ∈ K) (hqℓ : q ∈ ℓ) : ∃ t > (0 : ℝ), q - x = t • (p - x) := by
  have hxp : x ≠ p := fun h ↦ hxo (h ▸ hpK)
  have hxq : x ≠ q := fun h ↦ hxo (h ▸ hqK)
  let t : ℝ := inner ℝ (p - x) (q - x) / ‖p - x‖ ^ 2
  have hq : q - x = t • (p - x) := smul_of_areaForm_eq_zero (sub_ne_zero.mpr hxp.symm)
    ((mem_line_iff_areaForm_eq_zero hxp).mp (eq_line_of_finrank_one hfr hxℓ hpℓ hxp ▸ hqℓ))
  have ht0 : t ≠ 0 := fun h0 ↦ hxq (by rw [h0, zero_smul, sub_eq_zero] at hq; exact hq.symm)
  refine ⟨t, (lt_or_gt_of_ne ht0).resolve_left fun hneg ↦ ?_, hq⟩
  have hd : 0 < 1 - t := by linarith
  refine hxo ?_
  convert hKv hpK hqK (a := -t / (1 - t)) (b := 1 / (1 - t))
    (div_nonneg (by linarith) hd.le) (div_nonneg zero_le_one hd.le)
    (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring) using 1
  rw [show q = x + t • (p - x) by rw [← hq, add_sub_cancel]]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hd.ne']; ring

private lemma exists_vertex_mem_rightSupportLine {n : ℕ} {Q : Polygon Plane n}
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

private lemma eq_vertex_of_wedge_collinear {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) {x z : Plane}
    (hzK : z ∈ Q.hull ℝ) (hz0 : areaForm (x - Q k) (z - Q k) = 0)
    (hb_pos : 0 < -areaForm (Q (finRotate n k) - Q k) (x - Q k))
    (ha_pos : 0 < areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k)) : z = Q k := by
  have hcomb := areaForm_edgeFrame_cramer Q k x z
  rw [hz0, mul_zero] at hcomb
  have hu_z := areaForm_prev_nonneg_of_mem_hull hQ k hzK
  have hv_z := areaForm_edge_nonneg_of_mem_hull hQ k hzK
  have hu0 : areaForm (Q k - Q ((finRotate n).symm k)) (z - Q k) = 0 := by nlinarith
  have hv0 : areaForm (Q (finRotate n k) - Q k) (z - Q k) = 0 := by nlinarith
  exact eq_apply_of_areaForm_edgeFrame_zero hQ k hu0 hv0

private lemma areaForm_cramer (u v w : Plane) :
    areaForm u v • w = areaForm w v • u + areaForm u w • v := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stdPlaneOrientation_areaForm_apply] <;> ring

private lemma areaForm_wedge_cramer {n : ℕ} (Q : Polygon Plane n) (k : Fin n) (x : Plane) :
    areaForm (Q k - Q ((finRotate n).symm k)) (Q (finRotate n k) - Q k) • (x - Q k) =
      (-areaForm (Q (finRotate n k) - Q k) (x - Q k)) • (Q k - Q ((finRotate n).symm k)) +
        areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) • (Q (finRotate n k) - Q k) := by
  have hc := areaForm_cramer (Q k - Q ((finRotate n).symm k)) (Q (finRotate n k) - Q k) (x - Q k)
  rwa [stdPlaneOrientation.areaForm_swap (x - Q k) (Q (finRotate n k) - Q k)] at hc

private lemma line_areaForm_sub_vertex {p q z : Plane} (hpq : p ≠ q)
    (h : z ∈ line[ℝ, p, q]) : areaForm (p - q) (z - q) = 0 := by
  have hline := (mem_line_iff_areaForm_eq_zero hpq).mp h
  rwa [show z - p = (z - q) - (p - q) by abel, show q - p = -(p - q) by abel,
    map_neg, LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero,
    neg_eq_zero] at hline

private lemma eq_leftSupportLine_of_hull_nonneg {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) {x : Plane} (hxo : x ∉ Q.hull ℝ)
    (hsup_z : ∀ z ∈ Q.hull ℝ, 0 ≤ areaForm (x - Q k) (z - Q k)) :
    line[ℝ, x, Q k] = leftSupportLine (Q.hull ℝ) x := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  refine (eq_leftSupportLine_iff Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo).mpr
    (isLeftSupportLineThrough_iff.mpr
      ⟨finrank_direction_line hxk, left_mem_affineSpan_pair ℝ x (Q k),
        ⟨Q k, Q.apply_mem_hull ℝ k, right_mem_affineSpan_pair ℝ x (Q k)⟩,
        fun q ⟨hqK, hqℓ⟩ z hzK ↦ ?_⟩)
  obtain ⟨s, hs_pos, hq_sub⟩ := exists_pos_smul_of_mem_line (Q.convex_hull ℝ) hxo
    (finrank_direction_line hxk) (left_mem_affineSpan_pair ℝ x (Q k))
    (Q.apply_mem_hull ℝ k) (right_mem_affineSpan_pair ℝ x (Q k)) hqK hqℓ
  rw [show x - q = s • (x - Q k) by rw [← neg_sub, hq_sub, ← smul_neg, neg_sub],
    show z - q = (z - Q k) + (s - 1) • (x - Q k) by
      rw [show z - q = (z - Q k) - ((q - x) - (Q k - x)) by abel, hq_sub]
      ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    map_add, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    Orientation.areaForm_apply_self, smul_zero, smul_zero, add_zero, smul_eq_mul]
  exact mul_nonneg hs_pos.le (hsup_z z hzK)

private lemma eq_rightSupportLine_of_hull_nonpos {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) {x : Plane} (hxo : x ∉ Q.hull ℝ)
    (hsup_z : ∀ z ∈ Q.hull ℝ, areaForm (x - Q k) (z - Q k) ≤ 0) :
    line[ℝ, x, Q k] = rightSupportLine (Q.hull ℝ) x := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  refine (eq_rightSupportLine_iff Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo).mpr
    (isRightSupportLineThrough_iff.mpr
      ⟨finrank_direction_line hxk, left_mem_affineSpan_pair ℝ x (Q k),
        ⟨Q k, Q.apply_mem_hull ℝ k, right_mem_affineSpan_pair ℝ x (Q k)⟩,
        fun q ⟨hqK, hqℓ⟩ z hzK ↦ ?_⟩)
  obtain ⟨s, hs_pos, hq_sub⟩ := exists_pos_smul_of_mem_line (Q.convex_hull ℝ) hxo
    (finrank_direction_line hxk) (left_mem_affineSpan_pair ℝ x (Q k))
    (Q.apply_mem_hull ℝ k) (right_mem_affineSpan_pair ℝ x (Q k)) hqK hqℓ
  rw [show x - q = s • (x - Q k) by rw [← neg_sub, hq_sub, ← smul_neg, neg_sub],
    show z - q = (z - Q k) + (s - 1) • (x - Q k) by
      rw [show z - q = (z - Q k) - ((q - x) - (Q k - x)) by abel, hq_sub]
      ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    map_add, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    Orientation.areaForm_apply_self, smul_zero, smul_zero, add_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hsup_z z hzK)

/-! ### Visible Vertices `leftVertex`, `rightVertex`, Wedges, and Transitions -/

section VisibleVertices

variable {n : ℕ}

/-- The visible left vertex $L(x) \in \mathrm{Fin}\,n$ of `Q` from `x`, chosen as the vertex on
`leftSupportLine (Q.hull ℝ) x` closest to `x`. -/
noncomputable def leftVertex [NeZero n] (Q : Polygon Plane n) (x : Plane) : Fin n :=
  @dite _ (∃ k : Fin n, Q k ∈ leftSupportLine (Q.hull ℝ) x ∧
      ∀ m : Fin n, Q m ∈ leftSupportLine (Q.hull ℝ) x → dist x (Q k) ≤ dist x (Q m))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional expansion of `leftVertex`. -/
theorem leftVertex_def [NeZero n] (Q : Polygon Plane n) (x : Plane) :
    leftVertex Q x = @dite _ (∃ k : Fin n, Q k ∈ leftSupportLine (Q.hull ℝ) x ∧
        ∀ m : Fin n, Q m ∈ leftSupportLine (Q.hull ℝ) x → dist x (Q k) ≤ dist x (Q m))
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- The visible right vertex $R(x) \in \mathrm{Fin}\,n$ of `Q` from `x` on
`rightSupportLine (Q.hull ℝ) x`. -/
noncomputable def rightVertex [NeZero n] (Q : Polygon Plane n) (x : Plane) : Fin n :=
  @dite _ (∃ k : Fin n, Q k ∈ rightSupportLine (Q.hull ℝ) x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional expansion of `rightVertex`. -/
theorem rightVertex_def [NeZero n] (Q : Polygon Plane n) (x : Plane) :
    rightVertex Q x = @dite _ (∃ k : Fin n, Q k ∈ rightSupportLine (Q.hull ℝ) x)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Half-open convex exterior wedge of points `x` whose visible left vertex is `k`. -/
def leftVertexWedge (Q : Polygon Plane n) (k : Fin n) : Set Plane :=
  {x | 0 ≤ areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) ∧
    areaForm (Q (finRotate n k) - Q k) (x - Q k) < 0}

/-- Definitional expansion of `leftVertexWedge`. -/
theorem leftVertexWedge_def (Q : Polygon Plane n) (k : Fin n) :
    leftVertexWedge Q k = {x | 0 ≤ areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) ∧
      areaForm (Q (finRotate n k) - Q k) (x - Q k) < 0} := by rfl

/-- Membership characterization of `leftVertexWedge`. -/
@[simp] theorem mem_leftVertexWedge_iff {Q : Polygon Plane n} {k : Fin n} {x : Plane} :
    x ∈ leftVertexWedge Q k ↔ 0 ≤ areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) ∧
      areaForm (Q (finRotate n k) - Q k) (x - Q k) < 0 := by exact Iff.rfl

/-- Open convex exterior wedge of one-step non-singular points `x` whose visible right vertex is
`k`. -/
def rightVertexWedge (Q : Polygon Plane n) (k : Fin n) : Set Plane :=
  {x | areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) < 0 ∧
    0 < areaForm (Q (finRotate n k) - Q k) (x - Q k)}

/-- Definitional expansion of `rightVertexWedge`. -/
theorem rightVertexWedge_def (Q : Polygon Plane n) (k : Fin n) :
    rightVertexWedge Q k = {x | areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) < 0 ∧
      0 < areaForm (Q (finRotate n k) - Q k) (x - Q k)} := by rfl

/-- Membership characterization of `rightVertexWedge`. -/
@[simp] theorem mem_rightVertexWedge_iff {Q : Polygon Plane n} {k : Fin n} {x : Plane} :
    x ∈ rightVertexWedge Q k ↔ areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) < 0 ∧
      0 < areaForm (Q (finRotate n k) - Q k) (x - Q k) := by exact Iff.rfl

/-- Every `leftVertexWedge Q k` is a convex subset of the Euclidean plane. -/
theorem convex_leftVertexWedge (Q : Polygon Plane n) (k : Fin n) :
    Convex ℝ (leftVertexWedge Q k) := by
  let φ₁ : Plane →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun x ↦ areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k))
    (areaForm (Q k - Q ((finRotate n).symm k))) (Q k) fun _ ↦ by simp [vsub_eq_sub]
  let φ₂ : Plane →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun x ↦ areaForm (Q (finRotate n k) - Q k) (x - Q k))
    (areaForm (Q (finRotate n k) - Q k)) (Q k) fun _ ↦ by simp [vsub_eq_sub]
  exact ((convex_Ici (0 : ℝ)).affine_preimage φ₁).inter ((convex_Iio (0 : ℝ)).affine_preimage φ₂)

/-- Every `rightVertexWedge Q k` is a convex subset of the Euclidean plane. -/
theorem convex_rightVertexWedge (Q : Polygon Plane n) (k : Fin n) :
    Convex ℝ (rightVertexWedge Q k) := by
  let φ₁ : Plane →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun x ↦ areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k))
    (areaForm (Q k - Q ((finRotate n).symm k))) (Q k) fun _ ↦ by simp [vsub_eq_sub]
  let φ₂ : Plane →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun x ↦ areaForm (Q (finRotate n k) - Q k) (x - Q k))
    (areaForm (Q (finRotate n k) - Q k)) (Q k) fun _ ↦ by simp [vsub_eq_sub]
  exact ((convex_Iio (0 : ℝ)).affine_preimage φ₁).inter ((convex_Ioi (0 : ℝ)).affine_preimage φ₂)

/-- Every point of `leftVertexWedge Q k` lies outside `Q.hull ℝ`. -/
theorem notMem_hull_of_mem_leftVertexWedge {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {k : Fin n} {x : Plane}
    (hx : x ∈ leftVertexWedge Q k) : x ∉ Q.hull ℝ := fun hxK ↦
  (not_lt_of_ge (areaForm_edge_nonneg_of_mem_hull hQ k hxK)) hx.2

section WithNeZero

variable [NeZero n] {Q : Polygon Plane n} {x : Plane}

/-- For `x ∉ Q.hull ℝ`, `Q (rightVertex Q x)` belongs to `rightSupportLine (Q.hull ℝ) x`. -/
theorem apply_rightVertex_mem_rightSupportLine (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) : Q (rightVertex Q x) ∈ rightSupportLine (Q.hull ℝ) x := by
  have hex := exists_vertex_mem_rightSupportLine hQ hxo
  rw [rightVertex_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- At a one-step non-singular point `x`, `Q.hull ℝ` intersects `rightSupportLine (Q.hull ℝ) x`
in the singleton `{Q (rightVertex Q x)}`. -/
theorem hull_inter_rightSupportLine_eq_singleton (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) :
    Q.hull ℝ ∩ (rightSupportLine (Q.hull ℝ) x : Set Plane) = {Q (rightVertex Q x)} := by
  obtain ⟨hxo, -⟩ := (isOneStepNonsingular_hull_iff hQ).mp hx
  have hmem := apply_rightVertex_mem_rightSupportLine hQ hxo
  ext z; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
  refine ⟨fun ⟨hzK, hzℓ⟩ ↦ eq_rightTouchPoint_of_mem Q.isCompact_hull (Q.convex_hull ℝ)
      (hull_nonempty hQ) hx ⟨hzK, hzℓ⟩ |>.trans
      (eq_rightTouchPoint_of_mem Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hx
        ⟨Q.apply_mem_hull ℝ _, hmem⟩).symm,
    fun hz ↦ hz ▸ ⟨Q.apply_mem_hull ℝ _, hmem⟩⟩

/-- At a one-step non-singular point `x`, `Q (rightVertex Q x)` coincides with
`rightTouchPoint (Q.hull ℝ) x`. -/
theorem apply_rightVertex_eq_rightTouchPoint (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) :
    Q (rightVertex Q x) = rightTouchPoint (Q.hull ℝ) x :=
  eq_rightTouchPoint_of_mem Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hx
    ⟨Q.apply_mem_hull ℝ _, apply_rightVertex_mem_rightSupportLine hQ hx.notMem⟩

/-- Uniqueness of `rightVertex Q x` among vertices on `rightSupportLine (Q.hull ℝ) x`. -/
theorem mem_rightSupportLine_iff_eq_rightVertex (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) {k : Fin n} :
    Q k ∈ rightSupportLine (Q.hull ℝ) x ↔ k = rightVertex Q x := by
  refine ⟨fun hk ↦ hQ.injective ?_, fun h ↦ h ▸ apply_rightVertex_mem_rightSupportLine hQ hx.notMem⟩
  exact mem_singleton_iff.mp (hull_inter_rightSupportLine_eq_singleton hQ hx ▸
    ⟨Q.apply_mem_hull ℝ k, hk⟩)

omit [NeZero n] in
private lemma exists_leftVertex_spec (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) :
    ∃ k : Fin n, Q k ∈ leftSupportLine (Q.hull ℝ) x ∧
      ∀ m : Fin n, Q m ∈ leftSupportLine (Q.hull ℝ) x → dist x (Q k) ≤ dist x (Q m) := by
  classical
  obtain ⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, hl⟩ := isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
  have hxq₀ : x ≠ q₀ := fun h ↦ hxo (h ▸ hq₀K)
  let φ : Plane →ᵃ[ℝ] ℝ := AffineMap.mk' (fun z ↦ areaForm (x - q₀) (z - q₀))
    (areaForm (x - q₀)) q₀ fun _ ↦ by simp [vsub_eq_sub]
  obtain ⟨k₀, hk₀⟩ := exists_vertex_eq_zero_of_affine_nonneg (Q := Q) φ
    (fun k ↦ hl q₀ ⟨hq₀K, hq₀ℓ⟩ (Q k) (Q.apply_mem_hull ℝ k)) hq₀K (by simp [φ])
  have hk₀_mem : Q k₀ ∈ leftSupportLine (Q.hull ℝ) x :=
    eq_line_of_finrank_one hfr hxℓ hq₀ℓ hxq₀ ▸ (mem_line_iff_areaForm_eq_zero hxq₀).mpr (by
      change areaForm (x - q₀) (Q k₀ - q₀) = 0 at hk₀
      rw [show x - q₀ = -(q₀ - x) by abel, map_neg, LinearMap.neg_apply, neg_eq_zero] at hk₀
      rw [show Q k₀ - x = (Q k₀ - q₀) + (q₀ - x) by abel, map_add, hk₀,
        Orientation.areaForm_apply_self, add_zero])
  let S := Finset.univ.filter (fun m : Fin n ↦ Q m ∈ leftSupportLine (Q.hull ℝ) x)
  obtain ⟨k, hkS, hkmin⟩ := S.exists_min_image (fun m ↦ dist x (Q m))
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_mem⟩⟩
  exact ⟨k, (Finset.mem_filter.mp hkS).2, fun m hm ↦
    hkmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩

private lemma leftVertex_spec_aux (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) :
    Q (leftVertex Q x) ∈ leftSupportLine (Q.hull ℝ) x ∧
      ∀ m : Fin n, Q m ∈ leftSupportLine (Q.hull ℝ) x →
        dist x (Q (leftVertex Q x)) ≤ dist x (Q m) := by
  have hex := exists_leftVertex_spec hQ hxo
  rw [leftVertex_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- For `x ∉ Q.hull ℝ`, `Q (leftVertex Q x)` belongs to `leftSupportLine (Q.hull ℝ) x`. -/
theorem apply_leftVertex_mem_leftSupportLine (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) : Q (leftVertex Q x) ∈ leftSupportLine (Q.hull ℝ) x :=
  (leftVertex_spec_aux hQ hxo).1

/-- For `x ∉ Q.hull ℝ`, `Q (leftVertex Q x)` lies in `Q.hull ℝ ∩ leftSupportLine (Q.hull ℝ) x`. -/
theorem apply_leftVertex_mem_inter (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) :
    Q (leftVertex Q x) ∈ Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) x : Set Plane) :=
  ⟨Q.apply_mem_hull ℝ _, apply_leftVertex_mem_leftSupportLine hQ hxo⟩

/-- For `x ∉ Q.hull ℝ`, `leftVertex Q x` and `rightVertex Q x` are distinct vertices. -/
theorem leftVertex_ne_rightVertex (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) : leftVertex Q x ≠ rightVertex Q x := fun heq ↦ by
  have hxnc := not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x
  have hmem : Q (leftVertex Q x) ∈ ({x} : Set Plane) :=
    leftSupportLine_inter_rightSupportLine_eq_singleton Q.isCompact_hull (Q.convex_hull ℝ)
      (hull_nonempty hQ) hxo hxnc ▸
      ⟨apply_leftVertex_mem_leftSupportLine hQ hxo,
        heq ▸ apply_rightVertex_mem_rightSupportLine hQ hxo⟩
  exact hxo (mem_singleton_iff.mp hmem ▸ Q.apply_mem_hull ℝ _)

private lemma mem_leftVertexWedge_of_leftVertex (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) : x ∈ leftVertexWedge Q (leftVertex Q x) := by
  set k := leftVertex Q x
  obtain ⟨hkℓ, hkmin⟩ := leftVertex_spec_aux hQ hxo
  obtain ⟨hfr, hxℓ, -, hl⟩ := isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
  let j := (finRotate n).symm k
  set u := Q k - Q j
  set v := Q (finRotate n k) - Q k
  have huv := areaForm_prev_next_pos hQ k
  have hk_sup := hl (Q k) ⟨Q.apply_mem_hull ℝ k, hkℓ⟩
  have hu_nn : 0 ≤ areaForm u (x - Q k) := by
    have h1 := hk_sup (Q j) (Q.apply_mem_hull ℝ j)
    rwa [show Q j - Q k = -u by dsimp [u]; abel, map_neg,
      stdPlaneOrientation.areaForm_swap, neg_neg] at h1
  have hv_le : areaForm v (x - Q k) ≤ 0 := by
    have h2 := hk_sup (Q (finRotate n k)) (Q.apply_mem_hull ℝ (finRotate n k))
    rw [stdPlaneOrientation.areaForm_swap] at h2; linarith
  refine ⟨hu_nn, hv_le.lt_of_ne fun hv0 ↦ ?_⟩
  have hcramer := areaForm_cramer u v (x - Q k)
  rw [stdPlaneOrientation.areaForm_swap (x - Q k) v, hv0, neg_zero, zero_smul, zero_add] at hcramer
  set t := areaForm u (x - Q k) / areaForm u v
  have ht_nn : 0 ≤ t := div_nonneg hu_nn huv.le
  have hx_eq : x - Q k = t • v := smul_right_injective Plane huv.ne' (by
    dsimp only [t]; rw [hcramer, smul_smul, mul_div_cancel₀ _ huv.ne'])
  have ht_gt1 : 1 < t := lt_of_not_ge fun ht1 ↦ hxo (Q.edgeSet_subset_hull ℝ k (by
    have hx_edge : Q.edgePath ℝ k t = x := by
      rw [Polygon.edgePath, AffineMap.lineMap_apply_module', ← hx_eq, sub_add_cancel]
    exact hx_edge ▸ Q.edgePath_mem_edgeSet k ⟨ht_nn, ht1⟩))
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  have hrot_mem : Q (finRotate n k) ∈ leftSupportLine (Q.hull ℝ) x :=
    eq_line_of_finrank_one hfr hxℓ hkℓ hxk ▸ (mem_line_iff_areaForm_eq_zero hxk).mpr (by
      rw [show Q k - x = (-t) • v by rw [← neg_sub, hx_eq, neg_smul],
        show Q (finRotate n k) - x = (1 - t) • v by
          rw [show Q (finRotate n k) - x = v - (x - Q k) by dsimp [v]; abel, hx_eq, sub_smul,
            one_smul]]
      simp only [map_smul, LinearMap.smul_apply, Orientation.areaForm_apply_self, smul_zero])
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (hQ.isWeaklyPosConvex.hasNondegenerateEdges k).symm)
  have hd_k : dist x (Q k) = t * ‖v‖ := by
    rw [dist_eq_norm, hx_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hd_rot : dist x (Q (finRotate n k)) = (t - 1) * ‖v‖ := by
    rw [dist_eq_norm, show x - Q (finRotate n k) = (t - 1) • v by
      rw [show x - Q (finRotate n k) = (x - Q k) - v by dsimp [v]; abel, hx_eq, sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by linarith)]
  linarith [hkmin (finRotate n k) hrot_mem]

private lemma leftVertex_eq_of_mem_leftVertexWedge (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    {k : Fin n} (hx : x ∈ leftVertexWedge Q k) : leftVertex Q x = k := by
  have hxo := notMem_hull_of_mem_leftVertexWedge hQ hx
  let j := (finRotate n).symm k
  have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
  have huv := areaForm_prev_next_pos hQ k
  have hb_pos : 0 < -areaForm (Q (finRotate n k) - Q k) (x - Q k) := neg_pos.mpr hx.2
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  have hℓ_eq : line[ℝ, x, Q k] = leftSupportLine (Q.hull ℝ) x :=
    eq_leftSupportLine_of_hull_nonneg hQ k hxo fun z hzK ↦ by
      have hcomb := areaForm_edgeFrame_cramer Q k x z
      have hu_z := areaForm_prev_nonneg_of_mem_hull hQ k hzK
      have hv_z := areaForm_edge_nonneg_of_mem_hull hQ k hzK
      exact nonneg_of_mul_nonneg_right (by nlinarith [hx.1]) huv
  obtain ⟨hk'ℓ, hk'min⟩ := leftVertex_spec_aux hQ hxo
  set k' := leftVertex Q x
  have hle_k' : dist x (Q k') ≤ dist x (Q k) :=
    hk'min k (hℓ_eq ▸ right_mem_affineSpan_pair ℝ x (Q k))
  have hk'_zero : areaForm (x - Q k) (Q k' - Q k) = 0 :=
    line_areaForm_sub_vertex hxk (hℓ_eq.symm ▸ hk'ℓ)
  have hcomb := areaForm_edgeFrame_cramer Q k x (Q k')
  rw [hk'_zero, mul_zero] at hcomb
  have hu_k' := areaForm_prev_nonneg_of_mem_hull hQ k (Q.apply_mem_hull ℝ k')
  have hv_k' := areaForm_edge_nonneg_of_mem_hull hQ k (Q.apply_mem_hull ℝ k')
  have hu0 : areaForm (Q k - Q j) (Q k' - Q k) = 0 := by
    dsimp only [j] at *; nlinarith [hx.1]
  by_cases hk'k : k' = k
  · exact hk'k
  · exfalso
    have hk'j : k' = j := by
      by_contra hnej
      have hop := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hQ.vertex_mem_openEdgeHalfPlane j k' hnej (hj.symm ▸ hk'k))
      rw [Polygon.edgeVec_def, hj, vsub_eq_sub, vsub_eq_sub,
        show Q k' - Q j = (Q k' - Q k) + (Q k - Q j) by abel, map_add,
        Orientation.areaForm_apply_self, add_zero] at hop
      exact hop.ne' hu0
    have hle_j : dist x (Q j) ≤ dist x (Q k) := hk'j ▸ hle_k'
    have hcomb_j := hk'j ▸ hcomb
    have ha0 : areaForm (Q k - Q j) (x - Q k) = 0 := by
      have hu_j0 : areaForm (Q k - Q ((finRotate n).symm k)) (Q j - Q k) = 0 := by
        dsimp only [j]
        rw [show Q ((finRotate n).symm k) - Q k = -(Q k - Q ((finRotate n).symm k)) by abel,
          map_neg, Orientation.areaForm_apply_self, neg_zero]
      have hv_j : areaForm (Q (finRotate n k) - Q k) (Q j - Q k) =
          areaForm (Q k - Q j) (Q (finRotate n k) - Q k) := by
        rw [show Q j - Q k = -(Q k - Q j) by abel, map_neg, stdPlaneOrientation.areaForm_swap,
          neg_neg]
      rw [hu_j0, mul_zero, zero_add, hv_j] at hcomb_j
      exact (mul_eq_zero.mp hcomb_j.symm).resolve_right huv.ne'
    have hcramer := areaForm_wedge_cramer Q k x
    change areaForm (Q k - Q j) (Q (finRotate n k) - Q k) • (x - Q k) =
      (-areaForm (Q (finRotate n k) - Q k) (x - Q k)) • (Q k - Q j) +
        areaForm (Q k - Q j) (x - Q k) • (Q (finRotate n k) - Q k) at hcramer
    rw [ha0, zero_smul, add_zero] at hcramer
    set c := (-areaForm (Q (finRotate n k) - Q k) (x - Q k)) /
      areaForm (Q k - Q j) (Q (finRotate n k) - Q k)
    have hc_pos : 0 < c := div_pos hb_pos huv
    have hx_eq : x - Q k = c • (Q k - Q j) := smul_right_injective Plane huv.ne' (by
      dsimp only [c]; rw [hcramer, smul_smul, mul_div_cancel₀ _ huv.ne'])
    have hu_pos : 0 < ‖Q k - Q j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (hj ▸ (hQ.isWeaklyPosConvex.hasNondegenerateEdges j).symm))
    have hd_k : dist x (Q k) = c * ‖Q k - Q j‖ := by
      rw [dist_eq_norm, hx_eq, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hd_j : dist x (Q j) = (c + 1) * ‖Q k - Q j‖ := by
      rw [dist_eq_norm, show x - Q j = (c + 1) • (Q k - Q j) by
        rw [show x - Q j = (x - Q k) + (Q k - Q j) by abel, hx_eq, add_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith)]
    rw [add_mul, one_mul] at hd_j
    linarith

/-- Characterization of `leftVertexWedge Q k` as the exterior points `x ∉ Q.hull ℝ` with
`leftVertex Q x = k`. -/
theorem mem_leftVertexWedge_iff_leftVertex_eq (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    {k : Fin n} : x ∈ leftVertexWedge Q k ↔ x ∉ Q.hull ℝ ∧ leftVertex Q x = k :=
  ⟨fun hx ↦ ⟨notMem_hull_of_mem_leftVertexWedge hQ hx, leftVertex_eq_of_mem_leftVertexWedge hQ hx⟩,
    fun ⟨hxo, hk⟩ ↦ hk ▸ mem_leftVertexWedge_of_leftVertex hQ hxo⟩

/-- For `x ∉ Q.hull ℝ`, `leftVertex Q x = k` if and only if `x ∈ leftVertexWedge Q k`. -/
theorem leftVertex_eq_iff_mem_leftVertexWedge (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) {k : Fin n} : leftVertex Q x = k ↔ x ∈ leftVertexWedge Q k := by
  rw [mem_leftVertexWedge_iff_leftVertex_eq hQ, and_iff_right hxo]

/-- For `x ∉ Q.hull ℝ`, `Q (leftVertex Q x)` lies weakly between `x` and every point of
`Q.hull ℝ ∩ leftSupportLine (Q.hull ℝ) x`, and minimizes distance from `x`. -/
theorem wbtw_and_dist_le_of_mem_leftSupportLine (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) {z : Plane}
    (hz : z ∈ Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) x : Set Plane)) :
    Wbtw ℝ x (Q (leftVertex Q x)) z ∧ dist x (Q (leftVertex Q x)) ≤ dist x z := by
  set k := leftVertex Q x
  have hwedge := mem_leftVertexWedge_of_leftVertex hQ hxo
  obtain ⟨hfr, hxℓ, -, -⟩ := isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
  have hkℓ := apply_leftVertex_mem_leftSupportLine hQ hxo
  obtain ⟨t, ht_pos, hz_sub⟩ := exists_pos_smul_of_mem_line (Q.convex_hull ℝ) hxo hfr hxℓ
    (Q.apply_mem_hull ℝ k) hkℓ hz.1 hz.2
  set v := Q (finRotate n k) - Q k
  have ht_ge1 : 1 ≤ t := by
    by_contra ht_lt
    push Not at ht_lt
    have hv_z : 0 ≤ areaForm v (z - Q k) := areaForm_edge_nonneg_of_mem_hull hQ k hz.1
    rw [show z - Q k = (1 - t) • (x - Q k) by
      rw [show z - Q k = (z - x) - (Q k - x) by abel, hz_sub]
      ext m; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      map_smul, smul_eq_mul] at hv_z
    nlinarith [hwedge.2, sub_pos.mpr ht_lt]
  have hd_pos : 0 < dist x (Q k) := dist_pos.mpr fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  refine ⟨⟨1 / t, ⟨div_nonneg zero_le_one ht_pos.le, (div_le_one ht_pos).mpr ht_ge1⟩, ?_⟩, ?_⟩
  · rw [AffineMap.lineMap_apply_module', hz_sub, smul_smul, div_mul_cancel₀ _ ht_pos.ne',
      one_smul, sub_add_cancel]
  · rw [dist_comm x z, dist_eq_norm z x, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le,
      dist_comm x (Q k), dist_eq_norm (Q k) x]
    nlinarith [norm_nonneg (Q k - x)]

/-- `Q (leftVertex Q x)` minimizes distance to `x` over
`Q.hull ℝ ∩ leftSupportLine (Q.hull ℝ) x`. -/
theorem dist_apply_leftVertex_le (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) {z : Plane}
    (hz : z ∈ Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) x : Set Plane)) :
    dist x (Q (leftVertex Q x)) ≤ dist x z :=
  (wbtw_and_dist_le_of_mem_leftSupportLine hQ hxo hz).2

/-- `Q (leftVertex Q x)` lies weakly between `x` and every `z` in
`Q.hull ℝ ∩ leftSupportLine (Q.hull ℝ) x`. -/
theorem wbtw_apply_leftVertex (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) {z : Plane}
    (hz : z ∈ Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) x : Set Plane)) :
    Wbtw ℝ x (Q (leftVertex Q x)) z :=
  (wbtw_and_dist_le_of_mem_leftSupportLine hQ hxo hz).1

/-- On `counterclockwiseSideRay Q i`, the visible left vertex is `finRotate n i`. -/
theorem leftVertex_eq_finRotate_of_mem_counterclockwiseSideRay
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {i : Fin n}
    (hx : x ∈ counterclockwiseSideRay Q i) : leftVertex Q x = finRotate n i := by
  let k := finRotate n i
  have hij : (finRotate n).symm k = i := Equiv.symm_apply_apply _ i
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hvec, -⟩ := sbtw_sub_eq_smul (mem_counterclockwiseSideRay_iff.mp hx)
  have hturn : 0 < areaForm (Q k - Q i) (Q (finRotate n k) - Q k) := by
    have h := hQ.areaForm_edgeVec_pos i
    rw [Polygon.edgeVec_def, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub] at h
    exact h
  refine leftVertex_eq_of_mem_leftVertexWedge hQ ⟨?_, ?_⟩
  · rw [hij, hvec, show Q i - Q k = -(Q k - Q i) by abel, smul_neg, neg_smul, neg_neg,
      map_smul, Orientation.areaForm_apply_self, smul_zero]
  · rw [hvec, show Q i - Q k = -(Q k - Q i) by abel, smul_neg, neg_smul, neg_neg,
      map_smul, smul_eq_mul, stdPlaneOrientation.areaForm_swap (Q (finRotate n k) - Q k)]
    nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]

/-- Outside `Q.hull ℝ` and off all counterclockwise side-extension rays,
`Q.hull ℝ ∩ leftSupportLine (Q.hull ℝ) x` is the singleton `{Q (leftVertex Q x)}`. -/
theorem hull_inter_leftSupportLine_eq_singleton (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) (hccw : ∀ i : Fin n, x ∉ counterclockwiseSideRay Q i) :
    Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) x : Set Plane) = {Q (leftVertex Q x)} := by
  set k := leftVertex Q x
  have hwedge := mem_leftVertexWedge_of_leftVertex hQ hxo
  have huv := areaForm_prev_next_pos hQ k
  have hb_pos : 0 < -areaForm (Q (finRotate n k) - Q k) (x - Q k) := neg_pos.mpr hwedge.2
  have ha_pos : 0 < areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) :=
    hwedge.1.lt_of_ne' fun ha0 ↦ by
      let j := (finRotate n).symm k
      have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
      have hcramer := areaForm_wedge_cramer Q k x
      rw [show areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k) = 0 from ha0, zero_smul,
        add_zero] at hcramer
      refine hccw j (mem_counterclockwiseSideRay_iff.mpr (hj ▸ sbtw_of_sub_eq_pos_smul
        (hj ▸ hQ.isWeaklyPosConvex.hasNondegenerateEdges j) (div_pos hb_pos huv) ?_))
      exact smul_right_injective Plane huv.ne' (by
        dsimp only [j]; rw [hcramer, smul_smul, mul_div_cancel₀ _ huv.ne'])
  obtain ⟨hfr, hxℓ, -, -⟩ := isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
  have hkℓ := apply_leftVertex_mem_leftSupportLine hQ hxo
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  ext z; simp only [mem_singleton_iff]
  refine ⟨fun ⟨hzK, hzℓ⟩ ↦ ?_, fun hz ↦ hz ▸ ⟨Q.apply_mem_hull ℝ k, hkℓ⟩⟩
  exact eq_vertex_of_wedge_collinear hQ k hzK
    (line_areaForm_sub_vertex hxk (eq_line_of_finrank_one hfr hxℓ hkℓ hxk ▸ hzℓ)) hb_pos ha_pos

/-- Uniqueness of `leftVertex Q x` on `leftSupportLine` when `x` avoids all counterclockwise
side-extension rays. -/
theorem mem_leftSupportLine_iff_eq_leftVertex (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hxo : x ∉ Q.hull ℝ) (hccw : ∀ i : Fin n, x ∉ counterclockwiseSideRay Q i) {k : Fin n} :
    Q k ∈ leftSupportLine (Q.hull ℝ) x ↔ k = leftVertex Q x := by
  refine ⟨fun hk ↦ hQ.injective ?_, fun h ↦ h ▸ apply_leftVertex_mem_leftSupportLine hQ hxo⟩
  exact mem_singleton_iff.mp (hull_inter_leftSupportLine_eq_singleton hQ hxo hccw ▸
    ⟨Q.apply_mem_hull ℝ k, hk⟩)

/-- Characterization of `rightVertexWedge Q k` as the one-step non-singular points with
`rightVertex Q x = k`. -/
theorem mem_rightVertexWedge_iff_rightVertex_eq (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    {k : Fin n} :
    x ∈ rightVertexWedge Q k ↔ IsOneStepNonsingular (Q.hull ℝ) x ∧ rightVertex Q x = k := by
  let j := (finRotate n).symm k
  have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
  set u := Q k - Q j
  set v := Q (finRotate n k) - Q k
  have huv := areaForm_prev_next_pos hQ k
  refine ⟨fun ⟨hu_neg, hv_pos⟩ ↦ ?_, fun ⟨hx, hk⟩ ↦ ?_⟩
  · have hxo : x ∉ Q.hull ℝ := fun hxK ↦ by
      have h := areaForm_prev_nonneg_of_mem_hull hQ k hxK
      linarith
    have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
    have hℓ_eq : line[ℝ, x, Q k] = rightSupportLine (Q.hull ℝ) x :=
      eq_rightSupportLine_of_hull_nonpos hQ k hxo fun z hzK ↦ by
        have hcomb := areaForm_edgeFrame_cramer Q k x z
        have hu_z := areaForm_prev_nonneg_of_mem_hull hQ k hzK
        have hv_z := areaForm_edge_nonneg_of_mem_hull hQ k hzK
        exact nonpos_of_mul_nonpos_left (by nlinarith) huv
    have hk_mem : Q k ∈ rightSupportLine (Q.hull ℝ) x :=
      hℓ_eq ▸ right_mem_affineSpan_pair ℝ x (Q k)
    have huniq : ∀ z ∈ Q.hull ℝ ∩ (rightSupportLine (Q.hull ℝ) x : Set Plane), z = Q k := by
      intro z ⟨hzK, hzℓ⟩
      have hz0 := line_areaForm_sub_vertex hxk (hℓ_eq.symm ▸ hzℓ)
      have hcomb := areaForm_edgeFrame_cramer Q k x z
      rw [hz0, mul_zero] at hcomb
      have hu_z := areaForm_prev_nonneg_of_mem_hull hQ k hzK
      have hv_z := areaForm_edge_nonneg_of_mem_hull hQ k hzK
      exact eq_apply_of_areaForm_edgeFrame_zero hQ k (by nlinarith) (by nlinarith)
    have hx_ns : IsOneStepNonsingular (Q.hull ℝ) x :=
      (isOneStepNonsingular_iff_existsUnique_rightSupportLine Q.isCompact_hull (Q.convex_hull ℝ)
        (hull_nonempty hQ)).mpr ⟨hxo,
          not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x,
          ⟨Q k, ⟨Q.apply_mem_hull ℝ k, hk_mem⟩, huniq⟩⟩
    exact ⟨hx_ns, ((mem_rightSupportLine_iff_eq_rightVertex hQ hx_ns).mp hk_mem).symm⟩
  · subst hk
    obtain ⟨hxo, -⟩ := (isOneStepNonsingular_hull_iff hQ).mp hx
    have hk_mem := apply_rightVertex_mem_rightSupportLine hQ hxo
    obtain ⟨hfr, hxℓ, -, hr⟩ := isRightSupportLineThrough_iff.mp
      (rightSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
    have hk_sup := hr (Q (rightVertex Q x)) ⟨Q.apply_mem_hull ℝ _, hk_mem⟩
    have hxk : x ≠ Q (rightVertex Q x) := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ _)
    have hu_le : areaForm u (x - Q (rightVertex Q x)) ≤ 0 := by
      have h1 := hk_sup (Q j) (Q.apply_mem_hull ℝ j)
      rw [show Q j - Q (rightVertex Q x) = -u by dsimp [u]; abel, map_neg,
        stdPlaneOrientation.areaForm_swap] at h1
      linarith
    have hv_nn : 0 ≤ areaForm v (x - Q (rightVertex Q x)) := by
      have h2 := hk_sup (Q (finRotate n (rightVertex Q x))) (Q.apply_mem_hull ℝ _)
      rw [stdPlaneOrientation.areaForm_swap] at h2; linarith
    refine ⟨hu_le.lt_of_ne fun hu0 ↦ ?_, hv_nn.lt_of_ne' fun hv0 ↦ ?_⟩
    · have hj_mem : Q j ∈ rightSupportLine (Q.hull ℝ) x :=
        eq_line_of_finrank_one hfr hxℓ hk_mem hxk ▸ (mem_line_iff_areaForm_eq_zero hxk).mpr (by
          rw [show Q j - x = -u - (x - Q (rightVertex Q x)) by dsimp [u]; abel,
            show Q (rightVertex Q x) - x = -(x - Q (rightVertex Q x)) by abel,
            map_neg, LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero,
            map_neg, stdPlaneOrientation.areaForm_swap]
          simp [hu0])
      exact (hj ▸ (hQ.isWeaklyPosConvex.hasNondegenerateEdges j).symm)
        (congrArg Q ((mem_rightSupportLine_iff_eq_rightVertex hQ hx).mp hj_mem).symm)
    · have hr_mem : Q (finRotate n (rightVertex Q x)) ∈ rightSupportLine (Q.hull ℝ) x :=
        eq_line_of_finrank_one hfr hxℓ hk_mem hxk ▸ (mem_line_iff_areaForm_eq_zero hxk).mpr (by
          rw [show Q (finRotate n (rightVertex Q x)) - x = v - (x - Q (rightVertex Q x)) by
            dsimp [v]; abel,
            show Q (rightVertex Q x) - x = -(x - Q (rightVertex Q x)) by abel,
            map_neg, LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero,
            stdPlaneOrientation.areaForm_swap]
          simp [← hv0])
      exact (hQ.isWeaklyPosConvex.hasNondegenerateEdges (rightVertex Q x))
        (congrArg Q ((mem_rightSupportLine_iff_eq_rightVertex hQ hx).mp hr_mem).symm)

/-- Intersection of `Q.hull ℝ` with `leftSupportLine` at `outerLengthBilliard (Q.hull ℝ) x` is
`{Q (rightVertex Q x)}`. -/
theorem hull_inter_leftSupportLine_outerLengthBilliard
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) :
    Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x) : Set Plane) =
      {Q (rightVertex Q x)} := by
  rw [leftSupportLine_outerLengthBilliard Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hx,
    hull_inter_rightSupportLine_eq_singleton hQ hx]

/-- Transition identity $L(T(x)) = R(x)$ (`l_{i+1} = r_i`) for any one-step non-singular `x`. -/
theorem leftVertex_outerLengthBilliard (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) :
    leftVertex Q (outerLengthBilliard (Q.hull ℝ) x) = rightVertex Q x := by
  have hy_out := outerLengthBilliard_notMem Q.isCompact_hull (Q.convex_hull ℝ)
    (hull_nonempty hQ) hx
  have hmem := apply_leftVertex_mem_inter hQ hy_out
  rw [hull_inter_leftSupportLine_outerLengthBilliard hQ hx, mem_singleton_iff] at hmem
  exact hQ.injective hmem

end WithNeZero

/-- Pairwise disjointness of `{leftVertexWedge Q k | k : Fin n}` for strictly positively convex
`Q`. -/
theorem disjoint_leftVertexWedge {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    Disjoint (leftVertexWedge Q k₁) (leftVertexWedge Q k₂) := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (((mem_leftVertexWedge_iff_leftVertex_eq hQ).mp hx₁).2.symm.trans
    ((mem_leftVertexWedge_iff_leftVertex_eq hQ).mp hx₂).2)

/-- The wedges `leftVertexWedge Q k` partition the exterior `(Q.hull ℝ)ᶜ`. -/
theorem iUnion_leftVertexWedge_eq_compl_hull {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    (⋃ k : Fin n, leftVertexWedge Q k) = (Q.hull ℝ)ᶜ := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  ext x; simp only [mem_iUnion, mem_compl_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ notMem_hull_of_mem_leftVertexWedge hQ hk,
    fun hxo ↦ ⟨leftVertex Q x, (mem_leftVertexWedge_iff_leftVertex_eq hQ).mpr ⟨hxo, rfl⟩⟩⟩

/-- For any one-step non-singular point `x`, `outerLengthBilliard (Q.hull ℝ) x` never lies on a
counterclockwise side-extension ray of `Q`. -/
theorem notMem_counterclockwiseSideRay_outerLengthBilliard {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane}
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) (i : Fin n) :
    outerLengthBilliard (Q.hull ℝ) x ∉ counterclockwiseSideRay Q i := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  intro hccw
  set y := outerLengthBilliard (Q.hull ℝ) x
  have hy_out := outerLengthBilliard_notMem Q.isCompact_hull (Q.convex_hull ℝ)
    (hull_nonempty hQ) hx
  obtain ⟨hfr, hyℓ, -, -⟩ := isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hy_out)
  have hrot_eq : leftVertex Q y = finRotate n i :=
    leftVertex_eq_finRotate_of_mem_counterclockwiseSideRay hQ hccw
  have hkℓ : Q (finRotate n i) ∈ leftSupportLine (Q.hull ℝ) y :=
    hrot_eq ▸ apply_leftVertex_mem_leftSupportLine hQ hy_out
  have hsbtw := mem_counterclockwiseSideRay_iff.mp hccw
  obtain ⟨θ, -, -, hvec⟩ := sbtw_sub_eq_smul hsbtw
  have hyk : y ≠ Q (finRotate n i) := hsbtw.ne_right.symm
  have hi_mem : Q i ∈ Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) y : Set Plane) :=
    ⟨Q.apply_mem_hull ℝ i, eq_line_of_finrank_one hfr hyℓ hkℓ hyk ▸
      (mem_line_iff_areaForm_eq_zero hyk).mpr (by
        rw [show Q i - y = (Q i - Q (finRotate n i)) + (Q (finRotate n i) - y) by abel, hvec]
        simp only [map_add, map_smul,
          show Q (finRotate n i) - y = -(y - Q (finRotate n i)) by abel,
          map_neg, LinearMap.neg_apply, Orientation.areaForm_apply_self, neg_zero, smul_zero,
          add_zero])⟩
  have h1 : Q i = Q (rightVertex Q x) :=
    mem_singleton_iff.mp (hull_inter_leftSupportLine_outerLengthBilliard hQ hx ▸ hi_mem)
  have h2 : Q (finRotate n i) = Q (rightVertex Q x) :=
    congrArg Q (hrot_eq.symm.trans (leftVertex_outerLengthBilliard hQ hx))
  exact hQ.isWeaklyPosConvex.hasNondegenerateEdges i (h1.trans h2.symm)

end VisibleVertices

end Papers.arxiv_2510_11869

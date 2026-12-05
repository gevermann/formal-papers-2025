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

public import PaperLib.Dynamics.Billiard.PlanarReflection
public import Papers.arxiv_2510_11869.TwoGonMap

/-!
# Inner Ellipse Billiard Identification on a 2-Gon

This module identifies forward and reverse 2-gon outer length billiard orbits with inner
billiard trajectories in a confocal ellipse (`prop:2-gon`, `fourth_polygons.tex:229-253`) from
Lael Edwards-Costa, *Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under
standard Lean axioms:

* **Inner ellipse billiard reflection**: `IsEllipseInnerBilliardStep`, symmetry in foci and time,
  and equivalence with `Dynamics.SatisfiesExteriorBisector`.
* **Optical reflection & ray uniqueness**: `isEllipseInnerBilliardStep_of_sbtw_foci`,
  `not_sbtw_of_mem_focalEllipse`, `eq_of_isEllipseInnerBilliardStep`.
* **Forward and reverse 2-gon correspondences**:
  `isEllipseInnerBilliardStep_outerLengthBilliard_twoGon` and
  `isEllipseInnerBilliardStep_twoGonInverse`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal Euclidean & Transfocal Helpers -/

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma areaForm_swap_args (u v : Plane) : areaForm u v = -areaForm v u := by
  simp only [stdPlaneOrientation_areaForm_apply]; ring

private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, c - b = -((1 - θ) / θ) • (a - b) ∧
      a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_, ?_⟩ <;>
    (ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢)
  · field_simp [h0.ne']; linear_combination hi
  · field_simp [(sub_pos.mpr h1).ne']; linear_combination hi

private lemma unit_vecs_of_sbtw {a b c : Plane} (h : Sbtw ℝ a b c) :
    (dist a c)⁻¹ • (c - a) = (dist a b)⁻¹ • (b - a) ∧
      (dist b c)⁻¹ • (c - b) = (dist a b)⁻¹ • (b - a) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hcb, -⟩ := sbtw_sub_eq_smul h
  set k := (1 - θ) / θ
  have hk : 0 < k := div_pos (sub_pos.mpr hθ1) hθ0
  have hcb' : c - b = k • (b - a) := by rw [hcb, neg_smul, ← smul_neg, neg_sub]
  have hca' : c - a = (k + 1) • (b - a) := by
    rw [show c - a = (c - b) + (b - a) by abel, hcb', add_smul, one_smul]
  have hdc : dist a c = (k + 1) * dist a b := by
    rw [dist_eq_norm', hca', norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm']
  have hdb : dist b c = k * dist a b := by
    rw [dist_eq_norm', hcb', norm_smul, Real.norm_of_nonneg hk.le, dist_eq_norm']
  refine ⟨?_, ?_⟩
  · rw [hdc, hca', smul_smul, mul_inv, mul_right_comm _ (dist a b)⁻¹,
      inv_mul_cancel₀ (by linarith : k + 1 ≠ 0), one_mul]
  · rw [hdb, hcb', smul_smul, mul_inv, mul_right_comm _ (dist a b)⁻¹,
      inv_mul_cancel₀ hk.ne', one_mul]

private lemma prod_eq_zero_iff_plane_eq_zero (v : Plane) : (v 0, v 1) = (0 : ℝ × ℝ) ↔ v = 0 :=
  ⟨fun h ↦ by ext i; fin_cases i <;> [exact (Prod.ext_iff.mp h).1; exact (Prod.ext_iff.mp h).2],
    fun h ↦ by simp [h]⟩

/-! ### Inner Ellipse Billiard Reflection and `prop:2-gon` Correspondence -/

/-- Symmetry of `focalEllipseThrough` in its two foci `F₁` and `F₂`. -/
theorem focalEllipseThrough_comm (F₁ F₂ D : Plane) :
    focalEllipseThrough F₂ F₁ D = focalEllipseThrough F₁ F₂ D := by
  ext P; simp only [mem_focalEllipseThrough_iff]; ring_nf

/-- Symmetry of `focalOutwardNormal` in its two foci `F₁` and `F₂`. -/
theorem focalOutwardNormal_comm (F₁ F₂ p : Plane) :
    focalOutwardNormal F₂ F₁ p = focalOutwardNormal F₁ F₂ p := by
  rw [focalOutwardNormal_def, focalOutwardNormal_def, add_comm]

/-- On `focalEllipseThrough F₁ F₂ D` for non-collinear `{F₁, F₂, D}`, `focalOutwardNormal F₁ F₂ p`
is nonzero. -/
theorem focalOutwardNormal_ne_zero_of_not_collinear {F₁ F₂ D p : Plane}
    (hD : ¬ Collinear ℝ ({F₁, F₂, D} : Set Plane)) (hp : p ∈ focalEllipseThrough F₁ F₂ D) :
    focalOutwardNormal F₁ F₂ p ≠ 0 := by
  rw [focalEllipseThrough_def] at hp
  exact focalOutwardNormal_ne_zero (by linarith [dist_lt_dist_add_dist_of_not_collinear hD]) hp

/-- One reflection step at `p ∈ focalEllipseThrough F₁ F₂ D` of the inner billiard inside the
focal ellipse: the incoming unit direction `(dist p_in p)⁻¹ • (p - p_in)` reflects across the
ellipse tangent `symplecticRot.symm (focalOutwardNormal F₁ F₂ p)` to the outgoing unit direction
`(dist p p_out)⁻¹ • (p_out - p)`. -/
def IsEllipseInnerBilliardStep (F₁ F₂ D p_in p p_out : Plane) : Prop :=
  p ∈ focalEllipseThrough F₁ F₂ D ∧ p_in ≠ p ∧ p ≠ p_out ∧
    focalOutwardNormal F₁ F₂ p ≠ 0 ∧
    let n := focalOutwardNormal F₁ F₂ p
    let τ := symplecticRot.symm n
    (dist p p_out)⁻¹ * inner ℝ τ (p_out - p) = (dist p_in p)⁻¹ * inner ℝ τ (p - p_in) ∧
    (dist p p_out)⁻¹ * inner ℝ n (p_out - p) = -((dist p_in p)⁻¹ * inner ℝ n (p - p_in))

/-- Definitional expansion of `IsEllipseInnerBilliardStep`. -/
theorem isEllipseInnerBilliardStep_def (F₁ F₂ D p_in p p_out : Plane) :
    IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out =
      (p ∈ focalEllipseThrough F₁ F₂ D ∧ p_in ≠ p ∧ p ≠ p_out ∧
        focalOutwardNormal F₁ F₂ p ≠ 0 ∧
        let n := focalOutwardNormal F₁ F₂ p
        let τ := symplecticRot.symm n
        (dist p p_out)⁻¹ * inner ℝ τ (p_out - p) = (dist p_in p)⁻¹ * inner ℝ τ (p - p_in) ∧
        (dist p p_out)⁻¹ * inner ℝ n (p_out - p) =
          -((dist p_in p)⁻¹ * inner ℝ n (p - p_in))) := by rfl

/-- Characterization of `IsEllipseInnerBilliardStep`. -/
@[simp] theorem isEllipseInnerBilliardStep_iff {F₁ F₂ D p_in p p_out : Plane} :
    IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out ↔
      p ∈ focalEllipseThrough F₁ F₂ D ∧ p_in ≠ p ∧ p ≠ p_out ∧
        focalOutwardNormal F₁ F₂ p ≠ 0 ∧
        (dist p p_out)⁻¹ * inner ℝ (symplecticRot.symm (focalOutwardNormal F₁ F₂ p)) (p_out - p) =
          (dist p_in p)⁻¹ * inner ℝ (symplecticRot.symm (focalOutwardNormal F₁ F₂ p)) (p - p_in) ∧
        (dist p p_out)⁻¹ * inner ℝ (focalOutwardNormal F₁ F₂ p) (p_out - p) =
          -((dist p_in p)⁻¹ * inner ℝ (focalOutwardNormal F₁ F₂ p) (p - p_in)) := Iff.rfl

/-- Unit-vector inner-product form of `IsEllipseInnerBilliardStep`. -/
theorem isEllipseInnerBilliardStep_iff_unit {F₁ F₂ D p_in p p_out : Plane} :
    IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out ↔
      p ∈ focalEllipseThrough F₁ F₂ D ∧ p_in ≠ p ∧ p ≠ p_out ∧
        focalOutwardNormal F₁ F₂ p ≠ 0 ∧
        let n := focalOutwardNormal F₁ F₂ p
        let τ := symplecticRot.symm n
        let u_in := (dist p_in p)⁻¹ • (p - p_in)
        let u_out := (dist p p_out)⁻¹ • (p_out - p)
        inner ℝ τ u_out = inner ℝ τ u_in ∧ inner ℝ n u_out = -inner ℝ n u_in := by
  simp only [isEllipseInnerBilliardStep_iff, real_inner_smul_right]

/-- Swapping the two foci preserves `IsEllipseInnerBilliardStep`. -/
theorem isEllipseInnerBilliardStep_comm (F₁ F₂ D p_in p p_out : Plane) :
    IsEllipseInnerBilliardStep F₂ F₁ D p_in p p_out ↔
      IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out := by
  simp only [isEllipseInnerBilliardStep_iff, focalEllipseThrough_comm, focalOutwardNormal_comm]

/-- Time-reversal symmetry of `IsEllipseInnerBilliardStep`. -/
theorem isEllipseInnerBilliardStep_symm {F₁ F₂ D p_in p p_out : Plane}
    (h : IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out) :
    IsEllipseInnerBilliardStep F₁ F₂ D p_out p p_in := by
  rw [isEllipseInnerBilliardStep_iff] at h ⊢
  rcases h with ⟨hp, h1, h2, hn, hτ, hnn⟩
  refine ⟨hp, h2.symm, h1.symm, hn, ?_, ?_⟩
  · rw [dist_comm p_out p, dist_comm p p_in,
      show p_in - p = -(p - p_in) by abel, show p - p_out = -(p_out - p) by abel,
      inner_neg_right, inner_neg_right, mul_neg, mul_neg, hτ]
  · rw [dist_comm p_out p, dist_comm p p_in,
      show p_in - p = -(p - p_in) by abel, show p - p_out = -(p_out - p) by abel,
      inner_neg_right, inner_neg_right, mul_neg, mul_neg, hnn, neg_neg]

/-- Equivalence between `IsEllipseInnerBilliardStep` and `Dynamics.SatisfiesExteriorBisector`
from `PaperLib.Dynamics.Billiard.PlanarReflection`. -/
theorem isEllipseInnerBilliardStep_iff_satisfiesExteriorBisector
    (F₁ F₂ D p_in p p_out : Plane) :
    IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out ↔
      p ∈ focalEllipseThrough F₁ F₂ D ∧
        let τ := symplecticRot.symm (focalOutwardNormal F₁ F₂ p)
        Dynamics.SatisfiesExteriorBisector (τ 0, τ 1)
          ((p - p_in) 0, (p - p_in) 1) ((p_out - p) 0, (p_out - p) 1) := by
  set n := focalOutwardNormal F₁ F₂ p
  set τ := symplecticRot.symm n
  set v₁ := p - p_in
  set v₂ := p_out - p
  rw [isEllipseInnerBilliardStep_iff, Dynamics.satisfiesExteriorBisector_iff]
  refine and_congr_right fun _ ↦ ?_
  have hτ_ne : (τ 0, τ 1) ≠ (0 : ℝ × ℝ) ↔ n ≠ 0 := by
    rw [not_iff_not, prod_eq_zero_iff_plane_eq_zero,
      LinearIsometryEquiv.map_eq_zero_iff symplecticRot.symm]
  have hv₁_ne : (v₁ 0, v₁ 1) ≠ (0 : ℝ × ℝ) ↔ p_in ≠ p := by
    rw [not_iff_not, prod_eq_zero_iff_plane_eq_zero, sub_eq_zero, eq_comm]
  have hv₂_ne : (v₂ 0, v₂ 1) ≠ (0 : ℝ × ℝ) ↔ p ≠ p_out := by
    rw [not_iff_not, prod_eq_zero_iff_plane_eq_zero, sub_eq_zero, eq_comm]
  have hτ_swap : τ 0 = -n 1 ∧ τ 1 = n 0 :=
    ⟨symplecticRot_symm_apply_zero n, symplecticRot_symm_apply_one n⟩
  have hd₁ : Dynamics.planarNorm (v₁ 0, v₁ 1) = dist p_in p := by
    rw [Dynamics.planarNorm_apply, dist_comm p_in p, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
      norm_sq_fin2]
  have hd₂ : Dynamics.planarNorm (v₂ 0, v₂ 1) = dist p p_out := by
    rw [Dynamics.planarNorm_apply, dist_comm p p_out, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
      norm_sq_fin2]
  constructor
  · rintro ⟨h1, h2, hn, hτ_eq, hn_eq⟩
    refine ⟨hτ_ne.mpr hn, hv₁_ne.mpr h1, hv₂_ne.mpr h2, ?_⟩
    have hd1_pos : dist p_in p ≠ 0 := (dist_pos.mpr h1).ne'
    have hd2_pos : dist p p_out ≠ 0 := (dist_pos.mpr h2).ne'
    have hdot_τ : dist p p_out * inner ℝ τ v₁ = dist p_in p * inner ℝ τ v₂ := by
      have h := congrArg (fun r ↦ dist p_in p * dist p p_out * r) hτ_eq
      change dist p_in p * dist p p_out * ((dist p p_out)⁻¹ * inner ℝ τ v₂) =
        dist p_in p * dist p p_out * ((dist p_in p)⁻¹ * inner ℝ τ v₁) at h
      field_simp [hd1_pos, hd2_pos] at h ⊢; linarith
    have hdot_n : dist p p_out * inner ℝ n v₁ = -(dist p_in p * inner ℝ n v₂) := by
      have h := congrArg (fun r ↦ dist p_in p * dist p p_out * r) hn_eq
      change dist p_in p * dist p p_out * ((dist p p_out)⁻¹ * inner ℝ n v₂) =
        dist p_in p * dist p p_out * -((dist p_in p)⁻¹ * inner ℝ n v₁) at h
      field_simp [hd1_pos, hd2_pos] at h ⊢; linarith
    rw [inner_fin2, inner_fin2, hτ_swap.1, hτ_swap.2] at hdot_τ
    rw [inner_fin2, inner_fin2] at hdot_n
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, Dynamics.planarReflVec_fst,
        Dynamics.planarDot_apply, hd₁, hd₂, Dynamics.planarNormSq_apply, hτ_swap.1, hτ_swap.2]
      linear_combination -n 1 * hdot_τ - n 0 * hdot_n
    · simp only [Prod.smul_snd, smul_eq_mul, Dynamics.planarReflVec_snd,
        Dynamics.planarDot_apply, hd₁, hd₂, Dynamics.planarNormSq_apply, hτ_swap.1, hτ_swap.2]
      linear_combination n 0 * hdot_τ - n 1 * hdot_n
  · rintro ⟨hτ', hv1', hv2', heq⟩
    have hn := hτ_ne.mp hτ'
    have h1 := hv₁_ne.mp hv1'
    have h2 := hv₂_ne.mp hv2'
    refine ⟨h1, h2, hn, ?_, ?_⟩
    · have h0 := congrArg Prod.fst heq
      have h1' := congrArg Prod.snd heq
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarReflVec_fst,
        Dynamics.planarReflVec_snd, Dynamics.planarDot_apply, hd₁, hd₂,
        Dynamics.planarNormSq_apply, hτ_swap.1, hτ_swap.2] at h0 h1'
      have hd1_pos : dist p_in p ≠ 0 := (dist_pos.mpr h1).ne'
      have hd2_pos : dist p p_out ≠ 0 := (dist_pos.mpr h2).ne'
      have hnsq_ne : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
        rw [← norm_sq_fin2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
      have hid : (n 0 ^ 2 + n 1 ^ 2) *
          (dist p p_out * inner ℝ τ v₁ - dist p_in p * inner ℝ τ v₂) = 0 := by
        rw [inner_fin2, inner_fin2, hτ_swap.1, hτ_swap.2]
        linear_combination -n 1 * h0 + n 0 * h1'
      have hsub := (mul_eq_zero.mp hid).resolve_left hnsq_ne
      change (dist p p_out)⁻¹ * inner ℝ τ v₂ = (dist p_in p)⁻¹ * inner ℝ τ v₁
      field_simp [hd1_pos, hd2_pos]; linarith
    · have h0 := congrArg Prod.fst heq
      have h1' := congrArg Prod.snd heq
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarReflVec_fst,
        Dynamics.planarReflVec_snd, Dynamics.planarDot_apply, hd₁, hd₂,
        Dynamics.planarNormSq_apply, hτ_swap.1, hτ_swap.2] at h0 h1'
      have hd1_pos : dist p_in p ≠ 0 := (dist_pos.mpr h1).ne'
      have hd2_pos : dist p p_out ≠ 0 := (dist_pos.mpr h2).ne'
      have hnsq_ne : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
        rw [← norm_sq_fin2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
      have hid : (n 0 ^ 2 + n 1 ^ 2) *
          (dist p p_out * inner ℝ n v₁ + dist p_in p * inner ℝ n v₂) = 0 := by
        rw [inner_fin2, inner_fin2]
        linear_combination -n 0 * h0 - n 1 * h1'
      have hadd := (mul_eq_zero.mp hid).resolve_left hnsq_ne
      change (dist p p_out)⁻¹ * inner ℝ n v₂ = -((dist p_in p)⁻¹ * inner ℝ n v₁)
      field_simp [hd1_pos, hd2_pos]; linarith

/-- **Optical / focal reflection property of ellipses**: consecutive transfocal chords
`p_in → F₁ → p → F₂ → p_out` through the two foci satisfy `IsEllipseInnerBilliardStep`. -/
theorem isEllipseInnerBilliardStep_of_sbtw_foci {F₁ F₂ D p_in p p_out : Plane}
    (hD : ¬ Collinear ℝ ({F₁, F₂, D} : Set Plane)) (hp : p ∈ focalEllipseThrough F₁ F₂ D)
    (h1 : Sbtw ℝ p_in F₁ p) (h2 : Sbtw ℝ p F₂ p_out) :
    IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out := by
  have hn_ne := focalOutwardNormal_ne_zero_of_not_collinear hD hp
  have hpF₁ : p ≠ F₁ := h1.right_ne
  have hpF₂ : p ≠ F₂ := h2.left_ne
  set e₁ := (dist F₁ p)⁻¹ • (p - F₁)
  set e₂ := (dist F₂ p)⁻¹ • (p - F₂)
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm',
      inv_mul_cancel₀ (dist_pos.mpr hpF₁.symm).ne']
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm',
      inv_mul_cancel₀ (dist_pos.mpr hpF₂.symm).ne']
  have hu_in : (dist p_in p)⁻¹ • (p - p_in) = e₁ :=
    (unit_vecs_of_sbtw h1).1.trans (unit_vecs_of_sbtw h1).2.symm
  have hu_out : (dist p p_out)⁻¹ • (p_out - p) = -e₂ := by
    rw [(unit_vecs_of_sbtw h2).1, dist_comm p F₂, ← smul_neg, neg_sub]
  rw [isEllipseInnerBilliardStep_iff_unit]
  refine ⟨hp, h1.left_ne_right, h2.left_ne_right, hn_ne, ?_, ?_⟩
  · rw [hu_in, hu_out, focalOutwardNormal_def]
    change inner ℝ (symplecticRot.symm (e₁ + e₂)) (-e₂) =
      inner ℝ (symplecticRot.symm (e₁ + e₂)) e₁
    rw [real_inner_comm (-e₂), real_inner_comm e₁, inner_symplecticRot_symm,
      inner_symplecticRot_symm, map_add, map_neg, LinearMap.add_apply,
      LinearMap.add_apply, Orientation.areaForm_apply_self, Orientation.areaForm_apply_self,
      zero_add, add_zero, areaForm_swap_args e₁ e₂, neg_neg]
  · rw [hu_in, hu_out, focalOutwardNormal_def]
    change inner ℝ (e₁ + e₂) (-e₂) = -inner ℝ (e₁ + e₂) e₁
    rw [inner_neg_right, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, he₁_norm, he₂_norm, real_inner_comm e₂ e₁]; ring

/-- No three points of a nondegenerate focal ellipse lie in strict affine betweenness. -/
theorem not_sbtw_of_mem_focalEllipse {F₁ F₂ A B C : Plane} {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) (hA : A ∈ focalEllipse F₁ F₂ a) (hB : B ∈ focalEllipse F₁ F₂ a)
    (hC : C ∈ focalEllipse F₁ F₂ a) : ¬ Sbtw ℝ A B C := by
  intro hsb
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hCB, -⟩ := sbtw_sub_eq_smul hsb
  have h1 := inner_focalOutwardNormal_nonpos ha hB (focalEllipse_subset_focalRegion _ _ _ hA)
  have h2 := inner_focalOutwardNormal_nonpos ha hB (focalEllipse_subset_focalRegion _ _ _ hC)
  rw [hCB, real_inner_smul_left] at h2
  have h0 : inner ℝ (A - B) (focalOutwardNormal F₁ F₂ B) = 0 := by
    nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]
  have hmem : A ∈ focalEllipse F₁ F₂ a ∩ (focalEllipseTangentLine F₁ F₂ B : Set Plane) :=
    ⟨hA, mem_focalEllipseTangentLine_iff.mpr h0⟩
  rw [focalEllipse_inter_focalEllipseTangentLine ha hB, mem_singleton_iff] at hmem
  exact hsb.left_ne hmem

/-- A ray starting from a point `p` on a nondegenerate `focalEllipseThrough F₁ F₂ D` meets the
ellipse in at most one further point `p_out ≠ p`. -/
theorem eq_of_mem_focalEllipseThrough_of_pos_smul {F₁ F₂ D p p_out q : Plane}
    (hD : ¬ Collinear ℝ ({F₁, F₂, D} : Set Plane)) (hp : p ∈ focalEllipseThrough F₁ F₂ D)
    (hp_out : p_out ∈ focalEllipseThrough F₁ F₂ D) (hq : q ∈ focalEllipseThrough F₁ F₂ D)
    (hp_ne : p ≠ p_out) {t : ℝ} (ht : 0 < t) (hray : q - p = t • (p_out - p)) :
    q = p_out := by
  rw [focalEllipseThrough_def] at hp hp_out hq
  have ha : dist F₁ F₂ < 2 * ((dist F₁ D + dist F₂ D) / 2) := by
    linarith [dist_lt_dist_add_dist_of_not_collinear hD]
  by_contra hne
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hlmap : AffineMap.lineMap p p_out t = q := by
      rw [AffineMap.lineMap_apply_module', ← hray, sub_add_cancel]
    have hsb : Sbtw ℝ p q p_out := hlmap ▸ sbtw_lineMap_iff.mpr ⟨hp_ne, ht, ht1⟩
    exact not_sbtw_of_mem_focalEllipse ha hp hq hp_out hsb
  · rw [one_smul] at hray; exact hne (sub_left_inj.mp hray)
  · have hlmap : AffineMap.lineMap p q t⁻¹ = p_out := by
      rw [AffineMap.lineMap_apply_module', hray, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
        sub_add_cancel]
    have hq_ne : p ≠ q := fun h ↦ by
      rw [← h, sub_self, eq_comm, smul_eq_zero, sub_eq_zero, eq_comm] at hray
      exact hray.elim ht.ne hp_ne.symm
    have hsb : Sbtw ℝ p p_out q :=
      hlmap ▸ sbtw_lineMap_iff.mpr ⟨hq_ne, inv_pos.mpr ht, inv_lt_one_of_one_lt₀ ht1⟩
    exact not_sbtw_of_mem_focalEllipse ha hp hp_out hq hsb

/-- Uniqueness of the outgoing bounce point on `focalEllipseThrough F₁ F₂ D` in
`IsEllipseInnerBilliardStep`. -/
theorem eq_of_isEllipseInnerBilliardStep {F₁ F₂ D p_in p p_out q : Plane}
    (hD : ¬ Collinear ℝ ({F₁, F₂, D} : Set Plane))
    (hp_out : p_out ∈ focalEllipseThrough F₁ F₂ D) (hq : q ∈ focalEllipseThrough F₁ F₂ D)
    (h1 : IsEllipseInnerBilliardStep F₁ F₂ D p_in p p_out)
    (h2 : IsEllipseInnerBilliardStep F₁ F₂ D p_in p q) : q = p_out := by
  rw [isEllipseInnerBilliardStep_iff_unit] at h1 h2
  rcases h1 with ⟨hp, -, hp1, hn_ne, hτ1, hn1⟩
  rcases h2 with ⟨-, -, hp2, -, hτ2, hn2⟩
  set n := focalOutwardNormal F₁ F₂ p
  set τ := symplecticRot.symm n
  set u₁ := (dist p p_out)⁻¹ • (p_out - p)
  set u₂ := (dist p q)⁻¹ • (q - p)
  have hτ_eq : inner ℝ τ (u₂ - u₁) = 0 := by rw [inner_sub_right, hτ1, hτ2, sub_self]
  have hn_eq : inner ℝ n (u₂ - u₁) = 0 := by rw [inner_sub_right, hn1, hn2, sub_self]
  have hu_eq : u₂ = u₁ := by
    rw [inner_fin2, symplecticRot_symm_apply_zero, symplecticRot_symm_apply_one] at hτ_eq
    rw [inner_fin2] at hn_eq
    have hnsq : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
      rw [← norm_sq_fin2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn_ne)
    rw [← sub_eq_zero]
    simp only [PiLp.sub_apply] at hτ_eq hn_eq
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, PiLp.zero_apply]
    · exact mul_left_cancel₀ hnsq (by rw [mul_zero]; linear_combination n 0 * hn_eq - n 1 * hτ_eq)
    · exact mul_left_cancel₀ hnsq (by rw [mul_zero]; linear_combination n 1 * hn_eq + n 0 * hτ_eq)
  have hray : q - p = (dist p q / dist p p_out) • (p_out - p) := by
    have hdq : dist p q ≠ 0 := (dist_pos.mpr hp2).ne'
    have h := congrArg (fun v : Plane ↦ dist p q • v) hu_eq
    dsimp only [u₁, u₂] at h
    rwa [smul_smul, mul_inv_cancel₀ hdq, one_smul, smul_smul, ← div_eq_mul_inv] at h
  exact eq_of_mem_focalEllipseThrough_of_pos_smul hD hp hp_out hq hp1
    (div_pos (dist_pos.mpr hp2) (dist_pos.mpr hp1)) hray

/-- Every pair of consecutive steps `(T^[k] x, T^[k + 1] x, T^[k + 2] x)` of
`outerLengthBilliard (Q.hull ℝ)` satisfies `IsEllipseInnerBilliardStep` on
`focalEllipseThrough (Q 0) (Q 1) x`, with chords alternately passing through `Q 0` and `Q 1` and
`T^[k + 2] x` being the unique next reflection point on the ellipse. -/
theorem isEllipseInnerBilliardStep_outerLengthBilliard_twoGon (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) (k : ℕ) :
    let T := outerLengthBilliard (Q.hull ℝ)
    IsEllipseInnerBilliardStep (Q 0) (Q 1) x (T^[k] x) (T^[k + 1] x) (T^[k + 2] x) ∧
      (∃ i₀ : Fin 2, Sbtw ℝ (T^[k] x) (Q i₀) (T^[k + 1] x) ∧
        Sbtw ℝ (T^[k + 1] x) (Q (1 - i₀)) (T^[k + 2] x)) ∧
      (∀ q : Plane, q ∈ focalEllipseThrough (Q 0) (Q 1) x →
        IsEllipseInnerBilliardStep (Q 0) (Q 1) x (T^[k] x) (T^[k + 1] x) q →
        q = T^[k + 2] x) := by
  intro T
  have hiter_nc : ∀ n : ℕ, ¬ Collinear ℝ ({Q 0, Q 1, T^[n] x} : Set Plane) := by
    intro n
    have hns := mem_nonsingularDomain_iff.mp (mem_nonsingularDomain_twoGon Q hx) n
    simpa [collinear_insert_twoGon_hull_iff] using hns.not_collinear
  have hk_nc := hiter_nc k
  have hk1_mem := iterate_outerLengthBilliard_mem_focalEllipseThrough_twoGon Q hx (k + 1)
  have hk2_mem := iterate_outerLengthBilliard_mem_focalEllipseThrough_twoGon Q hx (k + 2)
  have hstep1 : T^[k + 1] x = T (T^[k] x) := Function.iterate_succ_apply' T k x
  have hstep2 : T^[k + 2] x = T (T^[k + 1] x) := Function.iterate_succ_apply' T (k + 1) x
  dsimp only [T] at hstep1 hstep2
  have hstep : IsEllipseInnerBilliardStep (Q 0) (Q 1) x (T^[k] x) (T^[k + 1] x) (T^[k + 2] x) ∧
      (∃ i₀ : Fin 2, Sbtw ℝ (T^[k] x) (Q i₀) (T^[k + 1] x) ∧
        Sbtw ℝ (T^[k + 1] x) (Q (1 - i₀)) (T^[k + 2] x)) := by
    rcases lt_or_gt_of_ne (not_collinear_triple_iff_areaForm_ne_zero.mp hk_nc) with hneg | hpos
    · obtain ⟨hs1, hpos1⟩ := (sbtw_outerLengthBilliard_twoGon_step Q (T^[k] x)).2 hneg
      rw [← hstep1] at hs1 hpos1
      obtain ⟨hs2, -⟩ := (sbtw_outerLengthBilliard_twoGon_step Q (T^[k + 1] x)).1 hpos1
      rw [← hstep2] at hs2
      exact ⟨(isEllipseInnerBilliardStep_comm (Q 0) (Q 1) x _ _ _).mp
        (isEllipseInnerBilliardStep_of_sbtw_foci (not_collinear_twoGon_swap hx)
          ((focalEllipseThrough_comm (Q 0) (Q 1) x).symm ▸ hk1_mem) hs1 hs2),
        ⟨1, hs1, by simpa using hs2⟩⟩
    · obtain ⟨hs1, hneg1⟩ := (sbtw_outerLengthBilliard_twoGon_step Q (T^[k] x)).1 hpos
      rw [← hstep1] at hs1 hneg1
      obtain ⟨hs2, -⟩ := (sbtw_outerLengthBilliard_twoGon_step Q (T^[k + 1] x)).2 hneg1
      rw [← hstep2] at hs2
      exact ⟨isEllipseInnerBilliardStep_of_sbtw_foci hx hk1_mem hs1 hs2,
        ⟨0, hs1, by simpa using hs2⟩⟩
  exact ⟨hstep.1, hstep.2, fun q hq_mem hq ↦
    eq_of_isEllipseInnerBilliardStep hx hk2_mem hq_mem hstep.1 hq⟩

/-- Reverse-time inner ellipse billiard correspondence for `twoGonInverse Q`: every triple of
consecutive iterates of `twoGonInverse Q` satisfies `IsEllipseInnerBilliardStep` on
`focalEllipseThrough (Q 0) (Q 1) x`, with chords alternately passing through `Q 1` and `Q 0` and
unique next reflection point on the ellipse. -/
theorem isEllipseInnerBilliardStep_twoGonInverse (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) (k : ℕ) :
    let S := twoGonInverse Q
    IsEllipseInnerBilliardStep (Q 0) (Q 1) x (S^[k] x) (S^[k + 1] x) (S^[k + 2] x) ∧
      (∃ i₀ : Fin 2, Sbtw ℝ (S^[k] x) (Q i₀) (S^[k + 1] x) ∧
        Sbtw ℝ (S^[k + 1] x) (Q (1 - i₀)) (S^[k + 2] x)) ∧
      (∀ q : Plane, q ∈ focalEllipseThrough (Q 0) (Q 1) x →
        IsEllipseInnerBilliardStep (Q 0) (Q 1) x (S^[k] x) (S^[k + 1] x) q →
        q = S^[k + 2] x) := by
  intro S
  have hiter_nc : ∀ n : ℕ, ¬ Collinear ℝ ({Q 0, Q 1, S^[n] x} : Set Plane) := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact not_collinear_twoGonInverse Q ih
  have hk_nc := hiter_nc k
  have hk1_nc := hiter_nc (k + 1)
  have hk1_mem := iterate_twoGonInverse_mem_focalEllipseThrough Q hx (k + 1)
  have hk2_mem := iterate_twoGonInverse_mem_focalEllipseThrough Q hx (k + 2)
  have hstep1 : S^[k + 1] x = S (S^[k] x) := Function.iterate_succ_apply' S k x
  have hstep2 : S^[k + 2] x = S (S^[k + 1] x) := Function.iterate_succ_apply' S (k + 1) x
  dsimp only [S] at hstep1 hstep2
  have hstep : IsEllipseInnerBilliardStep (Q 0) (Q 1) x (S^[k] x) (S^[k + 1] x) (S^[k + 2] x) ∧
      (∃ i₀ : Fin 2, Sbtw ℝ (S^[k] x) (Q i₀) (S^[k + 1] x) ∧
        Sbtw ℝ (S^[k + 1] x) (Q (1 - i₀)) (S^[k + 2] x)) := by
    rcases lt_or_gt_of_ne (not_collinear_triple_iff_areaForm_ne_zero.mp hk_nc) with hneg | hpos
    · obtain ⟨hs1, hpos1⟩ := (sbtw_twoGonInverse_step Q hk_nc).2 hneg
      rw [← hstep1] at hs1 hpos1
      obtain ⟨hs2, -⟩ := (sbtw_twoGonInverse_step Q hk1_nc).1 hpos1
      rw [← hstep2] at hs2
      exact ⟨isEllipseInnerBilliardStep_of_sbtw_foci hx hk1_mem hs1 hs2,
        ⟨0, hs1, by simpa using hs2⟩⟩
    · obtain ⟨hs1, hneg1⟩ := (sbtw_twoGonInverse_step Q hk_nc).1 hpos
      rw [← hstep1] at hs1 hneg1
      obtain ⟨hs2, -⟩ := (sbtw_twoGonInverse_step Q hk1_nc).2 hneg1
      rw [← hstep2] at hs2
      exact ⟨(isEllipseInnerBilliardStep_comm (Q 0) (Q 1) x _ _ _).mp
        (isEllipseInnerBilliardStep_of_sbtw_foci (not_collinear_twoGon_swap hx)
          ((focalEllipseThrough_comm (Q 0) (Q 1) x).symm ▸ hk1_mem) hs1 hs2),
        ⟨1, hs1, by simpa using hs2⟩⟩
  exact ⟨hstep.1, hstep.2, fun q hq_mem hq ↦
    eq_of_isEllipseInnerBilliardStep hx hk2_mem hq_mem hstep.1 hq⟩

end Papers.arxiv_2510_11869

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

public import Papers.arxiv_2510_11869.SupportLines
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions and Uniform Bound for Outer Length Billiards on Convex Bodies

This module formalizes the outer length billiard map $T \colon \mathbb{R}^2 \setminus K \to
\mathbb{R}^2 \setminus K$ about a planar convex body $K \subseteq \mathbb{R}^2$ from Lael
Edwards-Costa, *Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under standard
Lean axioms: support lines (`IsSupportLine`, `leftSupportLine`, `rightSupportLine`), one-step
non-singularity (`LiesOnClockwiseBoundaryExtension`, `IsOneStepNonsingular`, `rightTouchPoint`),
the auxiliary circle and billiard map (`auxCircle`, `thirdSupportLine`, `outerLengthBilliard`,
`abs_dist_sub_dist_le_diam`, `lemma_uniform`), and once-around orbits (`nonsingularDomain`,
`relPolarArg`, `WrapsAroundAt`, `onceAroundOrbit`).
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
private lemma inner_perpVec_self (u : Plane) : inner ℝ u (perpVec u) = 0 := by
  rw [inner_fin2, perpVec_zero, perpVec_one]; ring
private lemma norm_perpVec (u : Plane) : ‖perpVec u‖ = ‖u‖ := by
  nlinarith [norm_nonneg (perpVec u), norm_nonneg u, show ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 by
    rw [norm_sq_fin2, norm_sq_fin2, perpVec_zero, perpVec_one]; ring]
private lemma areaForm_perpVec_left (u v : Plane) : areaForm (perpVec u) v = -inner ℝ u v := by
  rw [stdPlaneOrientation_areaForm_apply, inner_fin2, perpVec_zero, perpVec_one]; ring
private lemma orthonormal_decomp {u : Plane} (hu : ‖u‖ = 1) (w : Plane) : inner ℝ u w • u + inner
    ℝ (perpVec u) w • perpVec u = w := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, inner_fin2, perpVec_zero, perpVec_one] <;>
    first | linear_combination w 0 * hu2 | linear_combination w 1 * hu2
private lemma norm_linComb_perp {u : Plane} (hu : ‖u‖ = 1) (a b : ℝ) : ‖a • u + b • perpVec u‖ =
    √(a ^ 2 + b ^ 2) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  rw [← Real.sqrt_sq (norm_nonneg _), show ‖a • u + b • perpVec u‖ ^ 2 = a ^ 2 + b ^ 2 by
    rw [norm_sq_fin2]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      perpVec_zero, perpVec_one]; linear_combination (a ^ 2 + b ^ 2) * hu2]
private lemma inner_linComb_perp {u : Plane} (hu : ‖u‖ = 1) (a₁ b₁ a₂ b₂ : ℝ) : inner ℝ (a₁ • u +
    b₁ • perpVec u) (a₂ • u + b₂ • perpVec u) = a₁ * a₂ + b₁ * b₂ := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  rw [inner_fin2]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec_zero,
    perpVec_one]; linear_combination (a₁ * a₂ + b₁ * b₂) * hu2
private lemma unit_smul_sub_norm {a b : Plane} (hab : a ≠ b) : ‖(dist a b)⁻¹ • (b - a)‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm a b, dist_eq_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]
private lemma sub_eq_dist_smul {a b : Plane} (hd : 0 < dist a b) :
    b - a = dist a b • ((dist a b)⁻¹ • (b - a)) := by
  rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
private lemma areaForm_smul_smul (a b : ℝ) (u v : Plane) : areaForm (a • u) (b • v) = a * b *
    areaForm u v := by
  rw [stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply];
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
private lemma inner_sq_add_areaForm_sq (u v : Plane) : inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^
    2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2, norm_sq_fin2]; ring
private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) : v =
    (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, inner_fin2, norm_sq_fin2] <;>
    first | linear_combination -u 1 * hdet | linear_combination u 0 * hdet
private lemma finrank_direction_line {p q : Plane} (hpq : p ≠ q) : Module.finrank ℝ (line[ℝ, p,
    q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]
private lemma eq_line_of_finrank_one {ℓ : AffineSubspace ℝ Plane} (hfr : Module.finrank ℝ
    ℓ.direction = 1) {p q : Plane} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hpq : p ≠ q) : ℓ = line[ℝ, p, q] :=
    (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le (Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_le.mpr (pair_subset hp hq)))
    ((finrank_direction_line hpq).trans hfr.symm)) ⟨p, left_mem_affineSpan_pair ℝ p q⟩
    (affineSpan_le.mpr (pair_subset hp hq))).symm
private lemma span_eq_direction_of_mem {ℓ : AffineSubspace ℝ Plane} (hfr : Module.finrank ℝ
    ℓ.direction = 1) {v : Plane} (hv : v ∈ ℓ.direction) (hv0 : v ≠ 0) : Submodule.span ℝ {v} =
    ℓ.direction := Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v
    ℓ.direction).mpr hv) ((finrank_span_singleton hv0).trans hfr.symm)
private lemma mem_line_iff_areaForm_eq_zero {p q z : Plane} (hpq : p ≠ q) : z ∈ line[ℝ, p, q] ↔
    areaForm (q - p) (z - p) = 0 := by
  refine ⟨fun hz ↦ ?_, fun h0 ↦ (show AffineMap.lineMap p q (inner ℝ (q - p) (z - p) /
      ‖q - p‖ ^ 2) = z by rw [AffineMap.lineMap_apply_module',
        ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hpq.symm) h0, sub_add_cancel]) ▸
    AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)⟩
  rcases Submodule.mem_span_singleton.mp (by
    simpa [direction_affineSpan, vectorSpan_pair] using
      AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)) with ⟨t, ht⟩
  rw [← show t • (p - q) = z - p from ht, map_smul, smul_eq_mul, show p - q = -(q - p) by abel,
    map_neg, Orientation.areaForm_apply_self, neg_zero, mul_zero]
private lemma inter_eq_singleton_of_ne {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} {x : Plane} (hfr₁ :
    Module.finrank ℝ ℓ₁.direction = 1) (hfr₂ : Module.finrank ℝ ℓ₂.direction = 1) (hx₁ : x ∈ ℓ₁)
    (hx₂ : x ∈ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) : (ℓ₁ : Set Plane) ∩ (ℓ₂ : Set Plane) = {x} := by
  ext y; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
  exact ⟨fun ⟨hy₁, hy₂⟩ ↦ by_contra fun hyx ↦ hne ((eq_line_of_finrank_one hfr₁ hx₁ hy₁ (Ne.symm
      hyx)).trans (eq_line_of_finrank_one hfr₂ hx₂ hy₂ (Ne.symm hyx)).symm), fun hy ↦ hy ▸ ⟨hx₁,
      hx₂⟩⟩

section CoreBilliard
variable {K : Set Plane} {x : Plane} {ℓ : AffineSubspace ℝ Plane}
private lemma same_ray_on_line_of_convex (hK : Convex ℝ K) {v : Plane} (hx : x ∉ K) {t₁ t₂ : ℝ}
    (hq₁ : x + t₁ • v ∈ K) (hq₂ : x + t₂ • v ∈ K) : 0 < t₁ * t₂ := by
  have ht₁ : t₁ ≠ 0 := fun h ↦ hx (by simpa [h] using hq₁)
  have ht₂ : t₂ ≠ 0 := fun h ↦ hx (by simpa [h] using hq₂)
  suffices ∀ a b : ℝ, a < 0 → 0 < b → x + a • v ∈ K → x + b • v ∈ K → False by
    rcases lt_or_gt_of_ne ht₁ with h1 | h1 <;> rcases lt_or_gt_of_ne ht₂ with h2 | h2
    exacts [mul_pos_of_neg_of_neg h1 h2, (this t₁ t₂ h1 h2 hq₁ hq₂).elim,
      (this t₂ t₁ h2 h1 hq₂ hq₁).elim, mul_pos h1 h2]
  intro a b ha hb haK hbK; have hd : 0 < b - a := by linarith
  refine hx ?_; convert hK haK hbK (a := b / (b - a)) (b := -a / (b - a))
    (div_nonneg hb.le hd.le) (div_nonneg (by linarith) hd.le)
    (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring) using 1
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hd.ne']; ring
private lemma exists_pos_smul_of_mem_line (hKv : Convex ℝ K) (hxo : x ∉ K) (hfr : Module.finrank
    ℝ ℓ.direction = 1) (hxℓ : x ∈ ℓ) {p q : Plane} (hpK : p ∈ K) (hpℓ : p ∈ ℓ) (hqK : q ∈ K) (hqℓ
    : q ∈ ℓ) : ∃ t > (0 : ℝ), q - x = t • (p - x) := by
  have hxp : x ≠ p := fun h ↦ hxo (h ▸ hpK)
  let t : ℝ := inner ℝ (p - x) (q - x) / ‖p - x‖ ^ 2
  have hq : q - x = t • (p - x) := smul_of_areaForm_eq_zero (sub_ne_zero.mpr hxp.symm)
    ((mem_line_iff_areaForm_eq_zero hxp).mp (eq_line_of_finrank_one hfr hxℓ hpℓ hxp ▸ hqℓ))
  have hr := same_ray_on_line_of_convex hKv hxo
    (by rwa [one_smul, add_sub_cancel] : x + (1 : ℝ) • (p - x) ∈ K)
    (by rwa [← hq, add_sub_cancel])
  exact ⟨t, by linarith, hq⟩
private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) : ∃ θ ∈ Ioo (0 : ℝ) 1, c - b =
    -((1 - θ) / θ) • (a - b) ∧ a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_, ?_⟩ <;>
    (ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢)
  · field_simp [h0.ne']; linear_combination hi
  · field_simp [(sub_pos.mpr h1).ne']; linear_combination hi

/-! ### Section 3: Auxiliary Circle, Mutual Support Lines, Billiard Map, and Uniform Bound -/
/-- `ℓ` is a common (mutual) support line of `K` and circle `C`. -/
def IsCommonSupportLine (K : Set Plane) (C : Sphere Plane) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  IsSupportLine K ℓ ∧ C.IsTangent ℓ
/-- Definitional expansion of `IsCommonSupportLine`. -/
theorem isCommonSupportLine_def (K : Set Plane) (C : Sphere Plane) (ℓ : AffineSubspace ℝ Plane) :
    IsCommonSupportLine K C ℓ = (IsSupportLine K ℓ ∧ C.IsTangent ℓ) := by rfl
/-- Characterization of `IsCommonSupportLine`. -/
@[simp] theorem isCommonSupportLine_iff {C : Sphere Plane} : IsCommonSupportLine K C ℓ ↔
    IsSupportLine K ℓ ∧ C.IsTangent ℓ := by rfl
/-- Radius $\rho$ of the auxiliary circle tangent to $\ell_1$ and tangent to $\ell_2$ at $p$. -/
noncomputable def auxRadius (K : Set Plane) (x : Plane) : ℝ := @dite _
  (K ∩ (leftSupportLine K x : Set Plane)).Nonempty (Classical.propDecidable _) (fun h ↦
    let p := rightTouchPoint K x; let q₁ := Classical.choose h; let u₁ := (dist x q₁)⁻¹ • (q₁ - x)
    let u₂ := (dist x p)⁻¹ • (p - x); dist x p * (1 + inner ℝ u₁ u₂) / areaForm u₂ u₁) (fun _ ↦ 0)
/-- Definitional expansion of `auxRadius`. -/
theorem auxRadius_def (K : Set Plane) (x : Plane) : auxRadius K x = @dite _
    (K ∩ (leftSupportLine K x : Set Plane)).Nonempty (Classical.propDecidable _) (fun h ↦
      let p := rightTouchPoint K x; let q₁ := Classical.choose h;
      let u₁ := (dist x q₁)⁻¹ • (q₁ - x); let u₂ := (dist x p)⁻¹ • (p - x);
      dist x p * (1 + inner ℝ u₁ u₂) / areaForm u₂ u₁) (fun _ ↦ 0) := by rfl
/-- Center of the auxiliary circle for the outer length billiard construction at `(K, x)`. -/
noncomputable def circleCenter (K : Set Plane) (x : Plane) : Plane :=
  let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x)
  p - auxRadius K x • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u₂ 1, u₂ 0]
/-- Definitional expansion of `circleCenter`. -/
theorem circleCenter_def (K : Set Plane) (x : Plane) :
    circleCenter K x = (let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x);
      p - auxRadius K x • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u₂ 1, u₂ 0]) := by rfl
/-- Auxiliary circle tangent to $\ell_1$ and tangent to $\ell_2$ at `rightTouchPoint K x`. -/
noncomputable def auxCircle (K : Set Plane) (x : Plane) : Sphere Plane :=
  ⟨circleCenter K x, auxRadius K x⟩
/-- Definitional expansion of `auxCircle`. -/
theorem auxCircle_def (K : Set Plane) (x : Plane) :
    auxCircle K x = ⟨circleCenter K x, auxRadius K x⟩ := by rfl
/-- Center of `auxCircle K x`. -/
@[simp] theorem auxCircle_center (K : Set Plane) (x : Plane) :
    (auxCircle K x).center = circleCenter K x := by rfl
/-- Radius of `auxCircle K x`. -/
@[simp] theorem auxCircle_radius (K : Set Plane) (x : Plane) :
    (auxCircle K x).radius = auxRadius K x := by rfl
private lemma circleCenter_eq_sub_perpVec (K : Set Plane) (x : Plane) : circleCenter K x =
    rightTouchPoint K x - auxRadius K x • perpVec ((dist x (rightTouchPoint K x))⁻¹ •
    (rightTouchPoint K x - x)) := by rw [circleCenter_def]; rfl
section AuxCircleProps
variable (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo : x ∉ K)
include hKc hKv hKne hxo
private lemma rightFrame_basic :
    let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x)
    x ≠ p ∧ 0 < dist x p ∧ ‖u₂‖ = 1 ∧ x - p = (-dist x p) • u₂ ∧
      p - circleCenter K x = auxRadius K x • perpVec u₂ ∧
      ∀ z ∈ K, 0 ≤ areaForm u₂ (z - p) := by
  have hxp_ne := (rightTouchPoint_ne_self hKc hKv hKne hxo).symm; have hL : 0 < dist x
    (rightTouchPoint K x) := dist_pos.mpr hxp_ne
  have hxp : x - rightTouchPoint K x = (-dist x (rightTouchPoint K x)) •
      ((dist x (rightTouchPoint K x))⁻¹ • (rightTouchPoint K x - x)) := by
    rw [neg_smul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul, neg_sub]
  refine ⟨hxp_ne, hL, unit_smul_sub_norm hxp_ne, hxp,
    by rw [circleCenter_eq_sub_perpVec]; exact sub_sub_cancel _ _, fun z hzK ↦ ?_⟩
  have hr := (isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)).2.2.2 _
    ⟨rightTouchPoint_mem_K hKc hKv hKne hxo, rightTouchPoint_mem_rightSupportLine hKc hKv hKne
    hxo⟩ z hzK; rw [hxp, map_smul, LinearMap.smul_apply, smul_eq_mul] at hr; nlinarith
private lemma unit_ray_eq_of_mem_leftSupport {q₁ q₂ : Plane} (hq₁ : q₁ ∈ K ∩ (leftSupportLine K x
    : Set Plane)) (hq₂ : q₂ ∈ K ∩ (leftSupportLine K x : Set Plane)) : (dist x q₁)⁻¹ • (q₁ - x) =
    (dist x q₂)⁻¹ • (q₂ - x) := by
  have hl := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo); obtain ⟨t,
    ht_pos, hq₂_eq⟩ := exists_pos_smul_of_mem_line hKv hxo hl.1 hl.2.1 hq₁.1 hq₁.2 hq₂.1 hq₂.2
  rw [show dist x q₂ = t * dist x q₁ by
      rw [dist_comm x q₂, dist_eq_norm, hq₂_eq, norm_smul, Real.norm_of_nonneg ht_pos.le,
        dist_comm x q₁, dist_eq_norm],
    hq₂_eq, smul_smul, mul_inv, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one]
/-- Explicit vector formula for `auxRadius K x` using any `q₁ ∈ K ∩ leftSupportLine K x`. -/
theorem auxRadius_eq {q₁ : Plane} (hq₁ : q₁ ∈ K ∩ (leftSupportLine K x : Set Plane)) :
    let p := rightTouchPoint K x; let u₁ := (dist x q₁)⁻¹ • (q₁ - x)
    let u₂ := (dist x p)⁻¹ • (p - x)
    auxRadius K x = dist x p * (1 + inner ℝ u₁ u₂) / areaForm u₂ u₁ := by
  have hne : (K ∩ (leftSupportLine K x : Set Plane)).Nonempty := ⟨q₁, hq₁⟩; rw [auxRadius_def];
    simp only [hne, ↓reduceDIte]; rw [unit_ray_eq_of_mem_leftSupport hKc hKv hKne hxo
    (Classical.choose_spec hne) hq₁]
section Noncollinear
variable (hxnc : ¬ Collinear ℝ (insert x K))
include hxnc
private lemma unit_dirs_props {q₁ : Plane} (hq₁ : q₁ ∈ K ∩ (leftSupportLine K x : Set Plane)) :
    let p := rightTouchPoint K x; let u₁ := (dist x q₁)⁻¹ • (q₁ - x)
    let u₂ := (dist x p)⁻¹ • (p - x)
    0 < dist x p ∧ 0 < dist x q₁ ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      0 < areaForm u₂ u₁ ∧ 0 < 1 + inner ℝ u₁ u₂ := by
  obtain ⟨hxp_ne, hL, hu₂, hxp, -, hY_nn⟩ := rightFrame_basic hKc hKv hKne hxo
  have hxq₁_ne : x ≠ q₁ := fun h ↦ hxo (h ▸ hq₁.1)
  set p := rightTouchPoint K x; set u₁ := (dist x q₁)⁻¹ • (q₁ - x); set u₂ := (dist x p)⁻¹ • (p -
    x); have hd₁ : 0 < dist x q₁ := dist_pos.mpr hxq₁_ne; have hu₁ : ‖u₁‖ = 1 :=
    unit_smul_sub_norm hxq₁_ne
  have hq₁x : q₁ - x = dist x q₁ • u₁ := sub_eq_dist_smul hd₁
  have harea_nn : 0 ≤ areaForm u₂ u₁ := by
    have hqY := hY_nn q₁ hq₁.1
    rw [show q₁ - p = dist x q₁ • u₁ + (-dist x p) • u₂ by rw [← hq₁x, ← hxp]; abel, map_add,
      map_smul (areaForm u₂) (dist x q₁), map_smul (areaForm u₂) (-dist x p),
      Orientation.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul] at hqY
    exact nonneg_of_mul_nonneg_right hqY hd₁
  have harea_ne : areaForm u₂ u₁ ≠ 0 := fun h0 ↦ by
    have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
    have hmem : q₁ ∈ ({x} : Set Plane) :=
      leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hxo hxnc ▸ ⟨hq₁.2,
        eq_line_of_finrank_one hr.1 hr.2.1
          (rightTouchPoint_mem_rightSupportLine hKc hKv hKne hxo) hxp_ne ▸
          (mem_line_iff_areaForm_eq_zero hxp_ne).mpr (by
            rw [sub_eq_dist_smul hL, hq₁x, areaForm_smul_smul, h0, mul_zero])⟩
    exact hd₁.ne' (by simp [mem_singleton_iff.mp hmem])
  have harea_pos : 0 < areaForm u₂ u₁ := lt_of_le_of_ne harea_nn harea_ne.symm; have hsq :=
    inner_sq_add_areaForm_sq u₂ u₁; rw [hu₁, hu₂, one_pow, mul_one, real_inner_comm] at hsq
  exact ⟨hL, hd₁, hu₁, hu₂, harea_pos,
    by change 0 < 1 + inner ℝ u₁ u₂; nlinarith [sq_nonneg (inner ℝ u₁ u₂ + 1)]⟩
/-- `auxRadius K x > 0` when `x ∉ K` and `insert x K` is non-collinear. -/
theorem auxRadius_pos : 0 < auxRadius K x := by
  obtain ⟨q₁, hq₁⟩ := (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne
    hxo)).2.2.1; obtain ⟨hL, -, -, -, hS, h1C⟩ := unit_dirs_props hKc hKv hKne hxo hxnc hq₁;
    rw [auxRadius_eq hKc hKv hKne hxo hq₁]; exact div_pos (mul_pos hL h1C) hS
/-- Half-angle tangent formula $\rho = d(x, p) / \tan(\angle q_1 x p / 2)$ for `auxRadius K x`. -/
theorem auxRadius_eq_div_tan {q₁ : Plane} (hq₁ : q₁ ∈ K ∩ (leftSupportLine K x : Set Plane)) :
    auxRadius K x = dist x (rightTouchPoint K x) / Real.tan (EuclideanGeometry.angle q₁ x
    (rightTouchPoint K x) / 2) := by
  obtain ⟨hL, hd₁, hu₁, hu₂, hS, h1C⟩ := unit_dirs_props hKc hKv hKne hxo hxnc hq₁; set p :=
    rightTouchPoint K x; set u₁ := (dist x q₁)⁻¹ • (q₁ - x); set u₂ := (dist x p)⁻¹ • (p - x)
  have hθ_eq : EuclideanGeometry.angle q₁ x p = InnerProductGeometry.angle u₁ u₂ := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_eq_dist_smul hd₁,
      sub_eq_dist_smul hL, InnerProductGeometry.angle_smul_left_of_pos _ _ hd₁,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hL]
  set θ := InnerProductGeometry.angle u₁ u₂
  have hcos : Real.cos θ = inner ℝ u₁ u₂ := by
    rw [InnerProductGeometry.cos_angle, hu₁, hu₂, mul_one, div_one]
  have hsin_nn := Real.sin_nonneg_of_mem_Icc ⟨InnerProductGeometry.angle_nonneg u₁ u₂,
    InnerProductGeometry.angle_le_pi u₁ u₂⟩; have hsq := inner_sq_add_areaForm_sq u₂ u₁
  rw [hu₁, hu₂, one_pow, mul_one, real_inner_comm] at hsq
  have h1c_cos : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    linear_combination Real.cos_two_mul (θ / 2) + congrArg Real.cos (by ring : θ = 2 * (θ / 2))
  have hcos_ne : Real.cos (θ / 2) ≠ 0 := fun _ ↦ by nlinarith [hcos]
  rw [auxRadius_eq hKc hKv hKne hxo hq₁, hθ_eq, Real.tan_eq_sin_div_cos,
    show Real.sin (θ / 2) / Real.cos (θ / 2) = areaForm u₂ u₁ / (1 + inner ℝ u₁ u₂) by
      rw [← hcos, ← (by nlinarith [Real.sin_sq_add_cos_sq θ, hcos] : Real.sin θ = areaForm u₂ u₁),
        show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, show 2 * (θ / 2) = θ by ring, h1c_cos]
      field_simp [hcos_ne], div_div_eq_mul_div, mul_comm]
/-- `auxCircle K x` is tangent to `rightSupportLine K x` at `rightTouchPoint K x`. -/
theorem isTangentAt_rightSupportLine_auxCircle : (auxCircle K x).IsTangentAt (rightTouchPoint K
    x) (rightSupportLine K x) := by
  obtain ⟨hxp_ne, -, hu₂, hxp, hpc, -⟩ := rightFrame_basic hKc hKv hKne hxo
  have hpℓ := rightTouchPoint_mem_rightSupportLine hKc hKv hKne hxo
  have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
  refine ⟨by rw [mem_sphere, auxCircle_center, auxCircle_radius, dist_eq_norm, hpc, norm_smul,
    norm_perpVec, hu₂, mul_one, Real.norm_of_nonneg (auxRadius_pos hKc hKv hKne hxo hxnc).le],
    hpℓ, eq_line_of_finrank_one hr.1 hr.2.1 hpℓ hxp_ne ▸ affineSpan_le.mpr
      (pair_subset ?_ (Sphere.self_mem_orthRadius _ _))⟩
  rw [SetLike.mem_coe, Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub,
    auxCircle_center, hpc, hxp, real_inner_smul_left, real_inner_smul_right, inner_perpVec_self,
    mul_zero, mul_zero]
/-- `auxCircle K x` is tangent to `leftSupportLine K x` at `x - dist x p • u₁`. -/
theorem isTangentAt_leftSupportLine_auxCircle {q₁ : Plane}
    (hq₁ : q₁ ∈ K ∩ (leftSupportLine K x : Set Plane)) :
    let p := rightTouchPoint K x; let u₁ := (dist x q₁)⁻¹ • (q₁ - x)
    (auxCircle K x).IsTangentAt (x - dist x p • u₁) (leftSupportLine K x) := by
  obtain ⟨-, -, -, hxp, hpc, -⟩ := rightFrame_basic hKc hKv hKne hxo; obtain ⟨hL, hd₁, hu₁, hu₂,
    hS, h1C⟩ := unit_dirs_props hKc hKv hKne hxo hxnc hq₁; set p := rightTouchPoint K x; set u₁
    := (dist x q₁)⁻¹ • (q₁ - x); set u₂ := (dist x p)⁻¹ • (p - x); set ρ := auxRadius K x; set C₀
    := inner ℝ u₁ u₂; set S₀ := areaForm u₂ u₁
  have hsq : C₀ ^ 2 + S₀ ^ 2 = 1 := by
    simpa [hu₁, hu₂, real_inner_comm, C₀, S₀] using inner_sq_add_areaForm_sq u₂ u₁
  have hρS : ρ * S₀ = dist x p * (1 + C₀) := by
    rw [show ρ = dist x p * (1 + C₀) / S₀ from auxRadius_eq hKc hKv hKne hxo hq₁]
    exact div_mul_cancel₀ _ hS.ne'
  have hρ1C : ρ * (1 - C₀) = dist x p * S₀ := by
    nlinarith [congrArg (· * S₀) hρS, show S₀ ^ 2 = (1 + C₀) * (1 - C₀) by linear_combination hsq]
  have hu₁_dec : u₁ = C₀ • u₂ + S₀ • perpVec u₂ := by
    simpa [real_inner_comm u₁ u₂, inner_perpVec_left, eq_comm, C₀, S₀] using
      orthonormal_decomp hu₂ u₁
  set t₁ := x - dist x p • u₁
  have ht₁_c : t₁ - circleCenter K x = ρ • ((-S₀) • u₂ + C₀ • perpVec u₂) := by
    rw [show t₁ - circleCenter K x = (x - p) + (p - circleCenter K x) - dist x p • u₁ by
      dsimp [t₁]; abel, hxp, hpc, hu₁_dec]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u₂ i) * hρS + (perpVec u₂ i) * hρ1C
  have hl := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
  have hxq₁_ne : x ≠ q₁ := fun h ↦ hxo (h ▸ hq₁.1)
  have hℓ₁_eq := eq_line_of_finrank_one hl.1 hl.2.1 hq₁.2 hxq₁_ne
  have hx_orth : x ∈ (auxCircle K x).orthRadius t₁ := by
    rw [Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub, auxCircle_center, ht₁_c,
      show x - t₁ = dist x p • u₁ from sub_sub_cancel _ _, hu₁_dec, real_inner_smul_left,
      real_inner_smul_right, inner_linComb_perp hu₂]; ring
  refine ⟨by rw [mem_sphere, auxCircle_center, auxCircle_radius, dist_eq_norm, ht₁_c, norm_smul,
      Real.norm_of_nonneg (auxRadius_pos hKc hKv hKne hxo hxnc).le, norm_linComb_perp hu₂, neg_sq,
      show S₀ ^ 2 + C₀ ^ 2 = 1 by linear_combination hsq, Real.sqrt_one, mul_one],
    hℓ₁_eq ▸ (mem_line_iff_areaForm_eq_zero hxq₁_ne).mpr (by
      rw [sub_eq_dist_smul hd₁, show t₁ - x = (-dist x p) • u₁ by dsimp [t₁]; rw [neg_smul]; abel,
        areaForm_smul_smul, Orientation.areaForm_apply_self, mul_zero]), ?_⟩
  rw [hℓ₁_eq, affineSpan_le]; refine pair_subset hx_orth ?_
  rw [SetLike.mem_coe, Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub,
    auxCircle_center, ht₁_c, show q₁ - t₁ = (dist x q₁ + dist x p) • u₁ by
      rw [show q₁ - t₁ = (q₁ - x) + (x - t₁) by abel, sub_eq_dist_smul hd₁,
        show x - t₁ = dist x p • u₁ from sub_sub_cancel _ _, add_smul],
    hu₁_dec, real_inner_smul_left, real_inner_smul_right, inner_linComb_perp hu₂]; ring
/-- `circleCenter K x` lies on the exterior side `0 < areaForm (x - p) (circleCenter K x - p)`. -/
theorem areaForm_circleCenter_pos : 0 < areaForm (x - rightTouchPoint K x) (circleCenter K x -
    rightTouchPoint K x) := by
  obtain ⟨-, hL, hu₂, hxp, hpc, -⟩ := rightFrame_basic hKc hKv hKne hxo
  rw [hxp, ← neg_sub (rightTouchPoint K x), hpc, ← neg_smul, areaForm_smul_smul,
    ← inner_perpVec_left, real_inner_self_eq_norm_sq, norm_perpVec, hu₂, one_pow, mul_one,
    neg_mul_neg]
  exact mul_pos hL (auxRadius_pos hKc hKv hKne hxo hxnc)
/-- Uniqueness of `auxCircle K x` among positive-radius circles tangent to $\ell_1, \ell_2$. -/
theorem eq_auxCircle_iff {C : Sphere Plane} : C = auxCircle K x ↔ 0 < C.radius ∧ C.IsTangent
    (leftSupportLine K x) ∧ C.IsTangentAt (rightTouchPoint K x) (rightSupportLine K x) ∧ 0 <
    areaForm (x - rightTouchPoint K x) (C.center - rightTouchPoint K x) := by
  obtain ⟨q₁, hq₁⟩ := (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne
    hxo)).2.2.1
  refine ⟨fun h ↦ h ▸ ⟨auxRadius_pos hKc hKv hKne hxo hxnc,
    (isTangentAt_leftSupportLine_auxCircle hKc hKv hKne hxo hxnc hq₁).isTangent,
    isTangentAt_rightSupportLine_auxCircle hKc hKv hKne hxo hxnc, areaForm_circleCenter_pos hKc
    hKv hKne hxo hxnc⟩, ?_⟩
  rintro ⟨hCr, ⟨t₁, ht₁⟩, ht₂, hside⟩; obtain ⟨-, -, -, hxp, -, -⟩ := rightFrame_basic hKc hKv
    hKne hxo; obtain ⟨hL, hd₁, hu₁, hu₂, hS, -⟩ := unit_dirs_props hKc hKv hKne hxo hxnc hq₁
  have hxq₁_ne : x ≠ q₁ := fun h ↦ hxo (h ▸ hq₁.1)
  set p := rightTouchPoint K x; set u₁ := (dist x q₁)⁻¹ • (q₁ - x); set u₂ := (dist x p)⁻¹ • (p -
    x); have hl := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo); have
    hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
  have horth₂ : inner ℝ u₂ (C.center - p) = 0 := by
    have h0 := ht₂.inner_left_eq_zero_of_mem hr.2.1
    rw [vsub_eq_sub, vsub_eq_sub, hxp, show p - C.center = -(C.center - p) by abel,
      real_inner_smul_left, inner_neg_right, mul_neg, neg_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_left (neg_ne_zero.mpr hL.ne')
  have hcp_dec : C.center - p = inner ℝ (perpVec u₂) (C.center - p) • perpVec u₂ := by
    simpa [horth₂, eq_comm] using orthonormal_decomp hu₂ (C.center - p)
  have hcenter_eq : C.center = p - C.radius • perpVec u₂ := by
    rw [hxp, map_smul, LinearMap.smul_apply, smul_eq_mul, ← inner_perpVec_left] at hside
    have hm := mem_sphere.mp ht₂.mem_sphere
    rw [dist_comm, dist_eq_norm, hcp_dec, norm_smul, norm_perpVec, hu₂, mul_one,
      Real.norm_of_nonpos (by nlinarith)] at hm
    rw [← sub_add_cancel C.center p, hcp_dec, show inner ℝ (perpVec u₂) (C.center - p) = -C.radius
      by linarith, neg_smul]; abel
  have hq₁x : q₁ - x = dist x q₁ • u₁ := sub_eq_dist_smul hd₁
  have harea_t₁ := (mem_line_iff_areaForm_eq_zero hxq₁_ne).mp (eq_line_of_finrank_one hl.1 hl.2.1
    hq₁.2 hxq₁_ne ▸ ht₁.mem_space)
  rw [hq₁x, map_smul, LinearMap.smul_apply, smul_eq_mul] at harea_t₁
  have ht₁_u₁ := smul_of_areaForm_eq_zero (fun h0 ↦ by rw [h0, norm_zero] at hu₁; norm_num at hu₁)
    ((mul_eq_zero.mp harea_t₁).resolve_left hd₁.ne')
  rw [hu₁, one_pow, div_one] at ht₁_u₁; set α := inner ℝ u₁ (t₁ - x)
  have hα_abs : |α| = dist x p := by
    have hn := ht₁.dist_eq_of_mem_of_mem ht₂ hl.2.1 hr.2.1
    rwa [dist_comm, dist_eq_norm, ht₁_u₁, norm_smul, hu₁, mul_one, Real.norm_eq_abs] at hn
  have horth₁ : inner ℝ u₁ (t₁ - C.center) = 0 := by
    have h1 := ht₁.inner_left_eq_zero_of_mem hq₁.2; have h2 :=
      ht₁.inner_left_eq_zero_of_mem hl.2.1
    rw [vsub_eq_sub, vsub_eq_sub] at h1 h2
    exact (mul_eq_zero.mp (by rw [← real_inner_smul_left, ← hq₁x,
      show q₁ - x = (q₁ - t₁) - (x - t₁) by abel, inner_sub_left, h1, h2, sub_zero])).resolve_left
      hd₁.ne'
  rw [show t₁ - C.center = α • u₁ - dist x p • u₂ + C.radius • perpVec u₂ by
      rw [hcenter_eq, ← ht₁_u₁, ← sub_eq_dist_smul hL]; abel,
    inner_add_right, inner_sub_right, real_inner_smul_right u₁ u₁, real_inner_smul_right u₁ u₂,
    real_inner_smul_right u₁ (perpVec u₂), real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one,
    real_inner_comm (perpVec u₂) u₁, inner_perpVec_left] at horth₁
  have hsq := inner_sq_add_areaForm_sq u₂ u₁; rw [hu₁, hu₂, one_pow, mul_one, real_inner_comm]
    at hsq
  have hcu_le : inner ℝ u₁ u₂ ≤ 1 := by nlinarith [sq_nonneg (inner ℝ u₁ u₂ - 1)]
  rcases abs_cases α with ⟨hα_eq, -⟩ | ⟨hα_eq, -⟩
  · exfalso; rw [hα_eq] at hα_abs; nlinarith [mul_pos hCr hS]
  · have hCr_eq : C.radius = auxRadius K x := by
      rw [auxRadius_eq hKc hKv hKne hxo hq₁, eq_div_iff hS.ne']; linarith
    exact Sphere.ext (by rw [hcenter_eq, hCr_eq, auxCircle_center, circleCenter_eq_sub_perpVec])
      (hCr_eq.trans (auxCircle_radius K x).symm)
end Noncollinear
end AuxCircleProps
/-- Half-angle tangent scale parameterizing tangent lines to a circle of radius `ρ`. -/
noncomputable def supportHalfTanScale (ρ X Y : ℝ) : ℝ := ρ * (X + √(2 * ρ * Y + X ^ 2 + Y ^ 2)) /
  (2 * ρ + Y)
/-- Definitional expansion of `supportHalfTanScale`. -/
theorem supportHalfTanScale_def (ρ X Y : ℝ) : supportHalfTanScale ρ X Y = ρ * (X + √(2 * ρ * Y +
    X ^ 2 + Y ^ 2)) / (2 * ρ + Y) := by rfl
/-- The outer length billiard map $T(x) = \ell_2 \cap \ell_3$ on `ℝ² \ K`. -/
noncomputable def outerLengthBilliard (K : Set Plane) (x : Plane) : Plane :=
  let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x); let ρ := auxRadius K x
  p + sSup ((fun z ↦ supportHalfTanScale ρ (inner ℝ u₂ (z - p))
    (areaForm u₂ (z - p))) '' K) • u₂
/-- Definitional expansion of `outerLengthBilliard`. -/
theorem outerLengthBilliard_def (K : Set Plane) (x : Plane) :
    outerLengthBilliard K x = (let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x);
      let ρ := auxRadius K x; p + sSup ((fun z ↦ supportHalfTanScale ρ (inner ℝ u₂ (z - p))
        (areaForm u₂ (z - p))) '' K) • u₂) := by rfl
/-- The third mutual support line $\ell_3$ to `K` and `auxCircle K x`. -/
noncomputable def thirdSupportLine (K : Set Plane) (x : Plane) : AffineSubspace ℝ Plane :=
  let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x); let ρ := auxRadius K x;
  let c := circleCenter K x; let s := dist p (outerLengthBilliard K x); (auxCircle K x).orthRadius
    (c + (2 * ρ ^ 2 * s / (ρ ^ 2 + s ^ 2)) • u₂ + ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2)) • (p - c))
/-- Definitional expansion of `thirdSupportLine`. -/
theorem thirdSupportLine_def (K : Set Plane) (x : Plane) : thirdSupportLine K x =
    (let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x); let ρ := auxRadius K x;
      let c := circleCenter K x; let s := dist p (outerLengthBilliard K x);
      (auxCircle K x).orthRadius (c + (2 * ρ ^ 2 * s / (ρ ^ 2 + s ^ 2)) • u₂ +
        ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2)) • (p - c))) := by rfl
private lemma supportHalfTanScale_le_and_eq {ρ X Y s : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y) (hs : 0 < s)
    : (supportHalfTanScale ρ X Y ≤ s ↔ 0 ≤ (2 * ρ + Y) * s ^ 2 - 2 * ρ * X * s - ρ ^ 2 * Y) ∧
    (supportHalfTanScale ρ X Y = s ↔ (2 * ρ + Y) * s ^ 2 - 2 * ρ * X * s - ρ ^ 2 * Y = 0) := by
  have hden : 0 < 2 * ρ + Y := by linarith
  set D := 2 * ρ * Y + X ^ 2 + Y ^ 2; have hD : X ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hsq_id : ((2 * ρ + Y) * s - ρ * X) ^ 2 - (ρ * √D) ^ 2 =
      (2 * ρ + Y) * ((2 * ρ + Y) * s ^ 2 - 2 * ρ * X * s - ρ ^ 2 * Y) := by
    rw [mul_pow, Real.sq_sqrt (le_trans (sq_nonneg X) hD)]; dsimp [D]; ring
  have hr_nn : 0 ≤ ρ * √D := mul_nonneg hρ.le (Real.sqrt_nonneg D); have hX_le : X ≤ √D :=
    le_trans (le_abs_self X) ((Real.sqrt_sq_eq_abs X).symm ▸ Real.sqrt_le_sqrt hD)
  have hlt_neg : (2 * ρ + Y) * s - ρ * X < 0 → ρ * X - (2 * ρ + Y) * s < ρ * √D := fun _ ↦ by
    nlinarith [mul_pos hden hs]
  rw [supportHalfTanScale_def, div_le_iff₀ hden, div_eq_iff hden.ne']
  refine ⟨?_, fun heq ↦ (mul_eq_zero.mp (by
      rw [show (2 * ρ + Y) * s - ρ * X = ρ * √D by linarith, sub_self] at hsq_id
      exact hsq_id.symm)).resolve_left hden.ne', fun h0 ↦ ?_⟩
  · by_cases hsign : 0 ≤ (2 * ρ + Y) * s - ρ * X
    · exact ⟨fun _ ↦ by nlinarith [pow_le_pow_left₀ hr_nn (by linarith : ρ * √D ≤
        (2 * ρ + Y) * s - ρ * X) 2], fun _ ↦ by nlinarith [sq_nonneg ((2 * ρ + Y) * s - ρ * X -
        ρ * √D)]⟩
    · push Not at hsign; have := hlt_neg hsign; exact ⟨fun _ ↦ by linarith, fun _ ↦ by nlinarith⟩
  · rw [h0, mul_zero, sub_eq_zero] at hsq_id
    have : 0 ≤ (2 * ρ + Y) * s - ρ * X :=
      by_contra fun h ↦ by have := hlt_neg (by linarith); nlinarith
    nlinarith [sq_nonneg ((2 * ρ + Y) * s - ρ * X - ρ * √D)]
private noncomputable def weierstrassPt (K : Set Plane) (x : Plane) (s : ℝ) : Plane :=
  let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x)
  let ρ := auxRadius K x; let c := circleCenter K x
  c + (2 * ρ ^ 2 * s / (ρ ^ 2 + s ^ 2)) • u₂ + ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2)) • (p - c)
private noncomputable def signedScaleFn (K : Set Plane) (x : Plane) (σ : ℝ) (z : Plane) : ℝ :=
  let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x)
  supportHalfTanScale (auxRadius K x) (σ * inner ℝ u₂ (z - p))
    (areaForm u₂ (z - p))
section Weierstrass
variable (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo : x ∉ K)
  (hxnc : ¬ Collinear ℝ (insert x K))
include hKc hKv hKne hxo hxnc
private lemma weierstrassPt_zero : weierstrassPt K x 0 = rightTouchPoint K x := by
  have hρ := auxRadius_pos hKc hKv hKne hxo hxnc; dsimp only [weierstrassPt]; rw [mul_zero,
    zero_div, zero_smul, add_zero, zero_pow two_ne_zero, sub_zero, add_zero, div_self
    (sq_pos_of_pos hρ).ne', one_smul, add_sub_cancel]
private lemma eq_orthRadius_of_tangent {t : Plane} (hfr : Module.finrank ℝ ℓ.direction = 1)
    (ht : (auxCircle K x).IsTangentAt t ℓ) : ℓ = (auxCircle K x).orthRadius t :=
  ht.eq_orthRadius_of_finrank_add_one_eq
    (by rw [auxCircle_radius]; exact (auxRadius_pos hKc hKv hKne hxo hxnc).ne')
    (by rw [hfr, finrank_euclideanSpace_fin])
private lemma weierstrassPt_props (s : ℝ) :
    let p := rightTouchPoint K x; let u₂ := (dist x p)⁻¹ • (p - x)
    let ρ := auxRadius K x; let t := weierstrassPt K x s
    t - circleCenter K x = ρ • ((2 * ρ * s / (ρ ^ 2 + s ^ 2)) • u₂ +
        ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2)) • perpVec u₂) ∧
      t ∈ auxCircle K x ∧ Module.finrank ℝ ((auxCircle K x).orthRadius t).direction = 1 ∧
      (∀ z : Plane, inner ℝ (z - t) (t - circleCenter K x) = -(ρ / (ρ ^ 2 + s ^ 2)) *
        ((2 * ρ + areaForm u₂ (z - p)) * s ^ 2 -
          2 * ρ * inner ℝ u₂ (z - p) * s - ρ ^ 2 * areaForm u₂ (z - p))) ∧
      p + s • u₂ ∈ (auxCircle K x).orthRadius t := by
  obtain ⟨-, -, hu₂, -, hpc, -⟩ := rightFrame_basic hKc hKv hKne hxo; set p := rightTouchPoint K
    x; set u₂ := (dist x p)⁻¹ • (p - x); set ρ := auxRadius K x; set c := circleCenter K x; set t
    := weierstrassPt K x s; have hρ : 0 < ρ := auxRadius_pos hKc hKv hKne hxo hxnc
  have hden : 0 < ρ ^ 2 + s ^ 2 := by positivity
  have htc : t - c = ρ • ((2 * ρ * s / (ρ ^ 2 + s ^ 2)) • u₂ +
      ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2)) • perpVec u₂) := by
    change (c + (2 * ρ ^ 2 * s / (ρ ^ 2 + s ^ 2)) • u₂ +
      ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2)) • (p - c)) - c = _
    rw [hpc]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have ht_mem : t ∈ auxCircle K x := by
    rw [mem_sphere, auxCircle_center, auxCircle_radius, dist_eq_norm, htc, norm_smul,
      Real.norm_of_nonneg hρ.le, norm_linComb_perp hu₂,
      show (2 * ρ * s / (ρ ^ 2 + s ^ 2)) ^ 2 + ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2)) ^ 2 = 1 by
        field_simp [hden.ne']; ring, Real.sqrt_one, mul_one]
  have hfr : Module.finrank ℝ ((auxCircle K x).orthRadius t).direction = 1 := by
    have hf := (auxCircle K x).finrank_orthRadius (p := t) fun h0 ↦ by
      have hm := ht_mem; rw [h0, mem_sphere, dist_self, auxCircle_radius] at hm; linarith
    rw [finrank_euclideanSpace_fin] at hf; omega
  have hinner (z : Plane) : inner ℝ (z - t) (t - c) = -(ρ / (ρ ^ 2 + s ^ 2)) *
      ((2 * ρ + areaForm u₂ (z - p)) * s ^ 2 -
        2 * ρ * inner ℝ u₂ (z - p) * s - ρ ^ 2 * areaForm u₂ (z - p)) := by
    set X := inner ℝ u₂ (z - p); set Y := areaForm u₂ (z - p)
    have hzp : z - p = X • u₂ + Y • perpVec u₂ := by
      simpa [inner_perpVec_left, eq_comm, X, Y] using orthonormal_decomp hu₂ (z - p)
    rw [show z - t = (X - ρ * (2 * ρ * s / (ρ ^ 2 + s ^ 2))) • u₂ +
        (Y + ρ - ρ * ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2))) • perpVec u₂ by
      rw [show z - t = (z - p) + (p - c) - (t - c) by abel, hzp, hpc, htc]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      htc, real_inner_smul_right, inner_linComb_perp hu₂]; field_simp [hden.ne']; ring
  exact ⟨htc, ht_mem, hfr, hinner, by
    rw [Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub, auxCircle_center,
      hinner (p + s • u₂), add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu₂, one_pow, mul_one, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero]; ring⟩
private lemma orthRadius_weierstrassPt_inj {s₁ s₂ : ℝ} (heq : (auxCircle K x).orthRadius
    (weierstrassPt K x s₁) = (auxCircle K x).orthRadius (weierstrassPt K x s₂)) : s₁ = s₂ := by
  obtain ⟨-, -, hu₂, -, -, -⟩ := rightFrame_basic hKc hKv hKne hxo; obtain ⟨htc₁, ht₁, -, -, -⟩
    := weierstrassPt_props hKc hKv hKne hxo hxnc s₁; obtain ⟨htc₂, ht₂, -, -, -⟩ :=
    weierstrassPt_props hKc hKv hKne hxo hxnc s₂; have hdiff : weierstrassPt K x s₁ -
    circleCenter K x = weierstrassPt K x s₂ - circleCenter K x := congrArg (· - circleCenter K x)
    ((Sphere.isTangentAt_orthRadius_iff_mem.mpr ht₁).eq_of_isTangentAt (heq ▸
    Sphere.isTangentAt_orthRadius_iff_mem.mpr ht₂)); set ρ := auxRadius K x; set u₂ := (dist x
    (rightTouchPoint K x))⁻¹ • (rightTouchPoint K x - x); have hρ : 0 < ρ := auxRadius_pos hKc
    hKv hKne hxo hxnc
  have hproj (a b s : ℝ) : inner ℝ (a • u₂ + b • perpVec u₂)
      (weierstrassPt K x s - circleCenter K x) =
      ρ * (a * (2 * ρ * s / (ρ ^ 2 + s ^ 2)) + b * ((ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2))) := by
    rw [(weierstrassPt_props hKc hKv hKne hxo hxnc s).1, real_inner_smul_right,
      inner_linComb_perp hu₂]
  have hα := congrArg (inner ℝ ((1 : ℝ) • u₂ + (0 : ℝ) • perpVec u₂)) hdiff
  have hβ := congrArg (inner ℝ ((0 : ℝ) • u₂ + (1 : ℝ) • perpVec u₂)) hdiff
  rw [hproj, hproj] at hα hβ; simp only [one_mul, zero_mul, add_zero, zero_add] at hα hβ
  have hd (s : ℝ) : 0 < ρ ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ) (sq_nonneg _)
  have hβ' := (div_eq_div_iff (hd s₁).ne' (hd s₂).ne').mp (mul_left_cancel₀ hρ.ne' hβ)
  have hα' := (div_eq_div_iff (hd s₁).ne' (hd s₂).ne').mp (mul_left_cancel₀ hρ.ne' hα)
  rw [show s₁ ^ 2 = s₂ ^ 2 by nlinarith [sq_pos_of_pos hρ]] at hα'; nlinarith [mul_pos hρ (hd s₂)]
private lemma eq_orthRadius_weierstrassPt_of_common (hcom : IsCommonSupportLine K (auxCircle K x)
    ℓ) : ∃ s : ℝ, ℓ = (auxCircle K x).orthRadius (weierstrassPt K x s) := by
  rcases hcom with ⟨hsup, ⟨t, ht⟩⟩;
  rcases isSupportLine_iff.mp hsup with ⟨hfr, ⟨q, hqK, hqℓ⟩, -⟩; obtain ⟨-, -, hu₂, -, hpc, hY_nn⟩
    :=
    rightFrame_basic hKc hKv hKne hxo; set p := rightTouchPoint K x; set u₂ := (dist x p)⁻¹ • (p
    - x); set ρ := auxRadius K x; set c := circleCenter K x; have hρ : 0 < ρ := auxRadius_pos hKc
    hKv hKne hxo hxnc; have hℓ_eq := eq_orthRadius_of_tangent hKc hKv hKne hxo hxnc hfr ht; set α
    := inner ℝ u₂ (t - c) / ρ; set β := inner ℝ (perpVec u₂) (t - c) / ρ
  have htc : t - c = ρ • (α • u₂ + β • perpVec u₂) := by
    rw [(orthonormal_decomp hu₂ (t - c)).symm]; ext i; simp only [PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, α, β]; field_simp [hρ.ne']
  have hsq : α ^ 2 + β ^ 2 = 1 := by
    have hm := mem_sphere.mp ht.mem_sphere; rwa [auxCircle_center, auxCircle_radius,
      dist_eq_norm, htc, norm_smul, Real.norm_of_nonneg hρ.le, norm_linComb_perp hu₂,
      mul_eq_left₀ hρ.ne', Real.sqrt_eq_one] at hm
  have h1β_ne : 1 + β ≠ 0 := fun h0 ↦ by
    have hβ : β = -1 := eq_neg_of_add_eq_zero_right h0; have hα : α = 0 := by nlinarith
    have hq_orth := ht.inner_left_eq_zero_of_mem hqℓ
    set Xq := inner ℝ u₂ (q - p); set Yq := areaForm u₂ (q - p)
    have hqp : q - p = Xq • u₂ + Yq • perpVec u₂ := by
      simpa [inner_perpVec_left, eq_comm, Xq, Yq] using orthonormal_decomp hu₂ (q - p)
    rw [vsub_eq_sub, vsub_eq_sub, auxCircle_center, show q - t = Xq • u₂ + (Yq + 2 * ρ) •
        perpVec u₂ by
          rw [show q - t = (q - p) + (p - c) - (t - c) by abel, hqp, hpc, htc, hα, hβ]
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      htc, hα, hβ, real_inner_smul_right, inner_linComb_perp hu₂] at hq_orth
    nlinarith [hY_nn q hqK]
  let s := ρ * α / (1 + β); refine ⟨s, ?_⟩; rw [hℓ_eq]; congr 1
  obtain ⟨htcs, -, -, -, -⟩ := weierstrassPt_props hKc hKv hKne hxo hxnc s
  have hd : 0 < ρ ^ 2 + s ^ 2 := by positivity
  calc t = c + (t - c) := (add_sub_cancel c t).symm
    _ = c + (weierstrassPt K x s - c) := by
      rw [htc, htcs,
        show 2 * ρ * s / (ρ ^ 2 + s ^ 2) = α by
          dsimp [s]; field_simp [h1β_ne, hd.ne', hρ.ne']; linear_combination -α * hsq,
        show (ρ ^ 2 - s ^ 2) / (ρ ^ 2 + s ^ 2) = β by
          dsimp [s]; field_simp [h1β_ne, hd.ne', hρ.ne']; linear_combination -(1 + β) * hsq]
    _ = weierstrassPt K x s := add_sub_cancel c _
/-- `leftSupportLine K x` is a common support line to `K` and `auxCircle K x`. -/
theorem isCommonSupportLine_leftSupportLine : IsCommonSupportLine K (auxCircle K x)
    (leftSupportLine K x) := by
  have hlspec := leftSupportLine_spec hKc hKv hKne hxo; obtain ⟨q₁, hq₁⟩ :=
    (isLeftSupportLineThrough_iff.mp hlspec).2.2.1; exact ⟨((isSupportLine_and_mem_iff hKv
    hxo).mpr (Or.inl hlspec)).1, (isTangentAt_leftSupportLine_auxCircle hKc hKv hKne hxo hxnc
    hq₁).isTangent⟩
/-- `rightSupportLine K x` is a common support line to `K` and `auxCircle K x`. -/
theorem isCommonSupportLine_rightSupportLine : IsCommonSupportLine K (auxCircle K x)
    (rightSupportLine K x) := ⟨((isSupportLine_and_mem_iff hKv hxo).mpr (Or.inr
    (rightSupportLine_spec hKc hKv hKne hxo))).1, (isTangentAt_rightSupportLine_auxCircle hKc hKv
    hKne hxo hxnc).isTangent⟩
end Weierstrass
private lemma outerLengthBilliard_eq_add_sSup (K : Set Plane) (x : Plane) : outerLengthBilliard K
    x = rightTouchPoint K x + sSup (signedScaleFn K x 1 '' K) • ((dist x (rightTouchPoint K x))⁻¹
    • (rightTouchPoint K x - x)) := by
  rw [outerLengthBilliard_def]; dsimp only; congr 3; ext z; simp [signedScaleFn]
section OneStepResults
variable (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty)
  (hx : IsOneStepNonsingular K x)
include hKc hKv hKne hx
private lemma signedScaleFn_sSup_props (σ : ℝ) : BddAbove (signedScaleFn K x σ '' K) ∧ 0 < sSup
    (signedScaleFn K x σ '' K) ∧ ∃ q ∈ K, signedScaleFn K x σ q = sSup (signedScaleFn K x σ '' K)
    := by
  obtain ⟨hxp_ne, hL, -, -, -, hY_nn⟩ := rightFrame_basic hKc hKv hKne hx.notMem; set p :=
    rightTouchPoint K x; set u₂ := (dist x p)⁻¹ • (p - x); set ρ := auxRadius K x; have hρ : 0 <
    ρ := auxRadius_pos hKc hKv hKne hx.notMem hx.not_collinear
  have himg_comp : IsCompact (signedScaleFn K x σ '' K) := hKc.image_of_continuousOn (by
    change ContinuousOn (fun z ↦ supportHalfTanScale ρ (σ * inner ℝ u₂ (z - p))
      (areaForm u₂ (z - p))) K
    simp only [supportHalfTanScale_def]; have := (areaForm u₂).continuous_of_finiteDimensional
    fun_prop (disch := intro z hzK; linarith [hY_nn z hzK]))
  obtain ⟨q, hqK, hq_eq⟩ := himg_comp.sSup_mem (hKne.image _)
  obtain ⟨z₀, hz₀K, hz₀_ne⟩ : ∃ z₀ ∈ K, z₀ ≠ p := by_contra fun hall ↦ by
    push Not at hall
    exact hx.not_collinear ((collinear_pair ℝ x p).subset fun w hw ↦
      hw.elim (fun h ↦ h ▸ mem_insert w {p})
        (fun h ↦ mem_insert_of_mem x (mem_singleton_iff.mpr (hall w h))))
  have hYz₀_pos : 0 < areaForm u₂ (z₀ - p) :=
    lt_of_le_of_ne (hY_nn z₀ hz₀K) fun h0 ↦ by
      have h1 : areaForm (p - x) (z₀ - p) = 0 := by
        have := areaForm_smul_smul (dist x p)⁻¹ 1 (p - x) (z₀ - p); rw [one_smul, mul_one]
          at this; exact (mul_eq_zero.mp (this.symm.trans h0.symm)).resolve_left (inv_ne_zero
          hL.ne')
      have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx.notMem)
      exact hz₀_ne (eq_rightTouchPoint_of_mem hKc hKv hKne hx ⟨hz₀K,
        eq_line_of_finrank_one hr.1 hr.2.1
          (rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx.notMem) hxp_ne ▸
          (mem_line_iff_areaForm_eq_zero hxp_ne).mpr (by
            rw [show z₀ - x = (z₀ - p) + (p - x) by abel, map_add, h1,
              Orientation.areaForm_apply_self, add_zero])⟩)
  refine ⟨himg_comp.bddAbove, lt_of_lt_of_le ?_ (le_csSup himg_comp.bddAbove ⟨z₀, hz₀K, rfl⟩),
    q, hqK, hq_eq⟩
  dsimp only [signedScaleFn]; rw [supportHalfTanScale_def]
  refine div_pos (mul_pos hρ ?_) (by linarith)
  linarith [neg_abs_le (σ * inner ℝ u₂ (z₀ - p)),
    (Real.sqrt_sq_eq_abs (σ * inner ℝ u₂ (z₀ - p))) ▸
      Real.sqrt_lt_sqrt (sq_nonneg (σ * inner ℝ u₂ (z₀ - p)))
        (by nlinarith : (σ * inner ℝ u₂ (z₀ - p)) ^ 2 < 2 * ρ * areaForm u₂ (z₀ - p) +
          (σ * inner ℝ u₂ (z₀ - p)) ^ 2 + areaForm u₂ (z₀ - p) ^ 2)]
private lemma isCommonSupportLine_weierstrassPt_iff (s : ℝ) : IsCommonSupportLine K (auxCircle K
    x) ((auxCircle K x).orthRadius (weierstrassPt K x s)) ↔ s = -sSup (signedScaleFn K x (-1) ''
    K) ∨ s = 0 ∨ s = sSup (signedScaleFn K x 1 '' K) := by
  obtain ⟨-, -, -, -, -, hY_nn⟩ := rightFrame_basic hKc hKv hKne hx.notMem; set p :=
    rightTouchPoint K
    x; set u₂ := (dist x p)⁻¹ • (p - x); set ρ := auxRadius K x; set c := circleCenter K x; have
    hρ : 0 < ρ := auxRadius_pos hKc hKv hKne hx.notMem hx.not_collinear; have hpos_m :=
    (signedScaleFn_sSup_props hKc hKv hKne hx (-1)).2.1; have hpos_p := (signedScaleFn_sSup_props
    hKc hKv hKne hx 1).2.1; by_cases hs0 : s = 0
  · subst hs0
    have ht_r := isTangentAt_rightSupportLine_auxCircle hKc hKv hKne hx.notMem hx.not_collinear;
    have hrspec :=
      rightSupportLine_spec hKc hKv hKne hx.notMem; rw [weierstrassPt_zero hKc hKv hKne hx.notMem
      hx.not_collinear,
      (eq_orthRadius_of_tangent hKc hKv hKne hx.notMem hx.not_collinear
      (isRightSupportLineThrough_iff.mp
      hrspec).1 ht_r).symm]
    exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨((isSupportLine_and_mem_iff hKv hx.notMem).mpr
      (Or.inr hrspec)).1, ht_r.isTangent⟩⟩
  · obtain ⟨-, ht_mem, hfr, hinner, -⟩ := weierstrassPt_props hKc hKv hKne hx.notMem
      hx.not_collinear s
    set t := weierstrassPt K x s; set ℓ := (auxCircle K x).orthRadius t; let v := perpVec (t - c)
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hm := mem_sphere.mp ht_mem; rw [auxCircle_center, auxCircle_radius, dist_eq_norm,
        ← norm_perpVec, show perpVec (t - c) = 0 from h0, norm_zero] at hm; linarith
    have hv_dir : v ∈ ℓ.direction := by
      have htv : t + v ∈ ℓ := Sphere.mem_orthRadius_iff_inner_left.mpr (by
        rw [vsub_eq_sub, vsub_eq_sub, auxCircle_center, add_sub_cancel_left, inner_perpVec_left,
          Orientation.areaForm_apply_self])
      simpa using AffineSubspace.vsub_mem_direction htv (Sphere.self_mem_orthRadius _ t)
    have hc_pos : 0 < ρ / (ρ ^ 2 + s ^ 2) := div_pos hρ (by positivity)
    let Q : Plane → ℝ := fun z ↦ (2 * ρ + areaForm u₂ (z - p)) * s ^ 2 -
      2 * ρ * inner ℝ u₂ (z - p) * s - ρ ^ 2 * areaForm u₂ (z - p)
    have harea_v : ∀ w₀ ∈ ℓ, ∀ z : Plane, areaForm v (z - w₀) =
        (ρ / (ρ ^ 2 + s ^ 2)) * Q z := fun w₀ hw₀ z ↦ by
      have hw := Sphere.mem_orthRadius_iff_inner_right.mp hw₀
      rw [vsub_eq_sub, vsub_eq_sub, auxCircle_center] at hw
      rw [show z - w₀ = (z - t) - (w₀ - t) by abel, map_sub, areaForm_perpVec_left,
        areaForm_perpVec_left, hw, neg_zero, sub_zero, real_inner_comm (z - t) (t - c),
        hinner z, neg_mul, neg_neg]
    have hmem_ℓ_iff : ∀ z : Plane, z ∈ ℓ ↔ Q z = 0 := fun z ↦ by
      rw [Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub, auxCircle_center,
        hinner z, neg_mul, neg_eq_zero, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left hc_pos.ne', fun h ↦ Or.inr h⟩
    have hcom_iff_Q : IsCommonSupportLine K (auxCircle K x) ℓ ↔
        (∃ q ∈ K, Q q = 0) ∧ ∀ z ∈ K, 0 ≤ Q z := by
      rw [isCommonSupportLine_iff, isSupportLine_iff]
      refine ⟨fun ⟨⟨_, ⟨q, hqK, hqℓ⟩, w, hw_dir, hw0, hsup⟩, _⟩ ↦ ?_,
        fun ⟨⟨q, hqK, hq0⟩, hall⟩ ↦ ⟨⟨hfr, ⟨q, hqK, (hmem_ℓ_iff q).mpr hq0⟩, v, hv_dir, hv_ne,
          fun w₀ hw₀ z hzK ↦ by rw [harea_v w₀ hw₀ z]; exact mul_nonneg hc_pos.le (hall z hzK)⟩,
          Sphere.isTangent_orthRadius_iff_mem.mpr ht_mem⟩⟩
      rcases Submodule.mem_span_singleton.mp
        (span_eq_direction_of_mem hfr hv_dir hv_ne ▸ hw_dir) with ⟨μ, rfl⟩
      have hsup' : ∀ z ∈ K, 0 ≤ μ * ((ρ / (ρ ^ 2 + s ^ 2)) * Q z) := fun z hzK ↦ by
        simpa [map_smul, harea_v t (Sphere.self_mem_orthRadius _ t) z] using
          hsup t (Sphere.self_mem_orthRadius _ t) z hzK
      have hp_nn := hsup' p (rightTouchPoint_mem_K hKc hKv hKne hx.notMem)
      simp only [Q, sub_self, inner_zero_right, map_zero] at hp_nn
      have hμ_pos : 0 < μ := (lt_or_gt_of_ne fun h0 ↦ hw0 (by rw [h0, zero_smul])).resolve_left
        fun _ ↦ by nlinarith [mul_pos hc_pos (mul_pos hρ (sq_pos_of_ne_zero hs0))]
      exact ⟨⟨q, hqK, (hmem_ℓ_iff q).mp hqℓ⟩, fun z hzK ↦ by
        nlinarith [hsup' z hzK, mul_pos hμ_pos hc_pos]⟩
    rw [hcom_iff_Q]; have hcase : ∀ (σ r : ℝ), σ ^ 2 = 1 → 0 < r → s = σ * r →
        (((∃ q ∈ K, Q q = 0) ∧ ∀ z ∈ K, 0 ≤ Q z) ↔ r = sSup (signedScaleFn K x σ '' K)) := by
      intro σ r hσ2 hr hs_eq
      obtain ⟨hbdd, -, qσ, hqσK, hqσ_eq⟩ := signedScaleFn_sSup_props hKc hKv hKne hx σ
      have hrew (z) (hzK : z ∈ K) : (Q z = 0 ↔ signedScaleFn K x σ z = r) ∧
          (0 ≤ Q z ↔ signedScaleFn K x σ z ≤ r) := by
        obtain ⟨hle, heq⟩ := supportHalfTanScale_le_and_eq hρ (hY_nn z hzK) hr
          (X := σ * inner ℝ u₂ (z - p))
        have hQ : Q z = (2 * ρ + areaForm u₂ (z - p)) * r ^ 2 -
            2 * ρ * (σ * inner ℝ u₂ (z - p)) * r - ρ ^ 2 * areaForm u₂ (z - p) := by
          dsimp only [Q]; rw [hs_eq]
          linear_combination (2 * ρ + areaForm u₂ (z - p)) * r ^ 2 * hσ2
        exact ⟨hQ ▸ heq.symm, hQ ▸ hle.symm⟩
      exact ⟨fun ⟨⟨q, hqK, hq0⟩, hall⟩ ↦ le_antisymm
          (((hrew q hqK).1.mp hq0) ▸ le_csSup hbdd ⟨q, hqK, rfl⟩)
          (csSup_le ⟨_, ⟨q, hqK, rfl⟩⟩ fun _ ⟨z, hzK, hr'⟩ ↦
            hr' ▸ (hrew z hzK).2.mp (hall z hzK)),
        fun h ↦ ⟨⟨qσ, hqσK, (hrew qσ hqσK).1.mpr (hqσ_eq.trans h.symm)⟩,
          fun z hzK ↦ (hrew z hzK).2.mpr (h.symm ▸ le_csSup hbdd ⟨z, hzK, rfl⟩)⟩⟩
    rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
    · rw [hcase (-1) (-s) (by norm_num) (neg_pos.mpr hs_neg) (by ring)]
      exact ⟨fun h ↦ Or.inl (by linarith), fun h ↦ by rcases h with rfl | rfl | rfl <;> linarith⟩
    · rw [hcase 1 s (by norm_num) hs_pos (by ring)]
      exact ⟨fun h ↦ Or.inr (Or.inr h), fun h ↦ by rcases h with rfl | rfl | rfl <;> linarith⟩
private lemma left_right_third_orthRadius_eq :
    let p := rightTouchPoint K x
    dist x p = sSup (signedScaleFn K x (-1) '' K) ∧
      dist p (outerLengthBilliard K x) = sSup (signedScaleFn K x 1 '' K) ∧
      leftSupportLine K x = (auxCircle K x).orthRadius (weierstrassPt K x (-dist x p)) ∧
      rightSupportLine K x = (auxCircle K x).orthRadius (weierstrassPt K x 0) ∧
      thirdSupportLine K x =
        (auxCircle K x).orthRadius (weierstrassPt K x (sSup (signedScaleFn K x 1 '' K))) := by
  obtain ⟨-, hL, hu₂, hxp, -, -⟩ := rightFrame_basic hKc hKv hKne hx.notMem; set p :=
    rightTouchPoint
    K x; set u₂ := (dist x p)⁻¹ • (p - x); set ρ := auxRadius K x; have hρ : 0 < ρ :=
    auxRadius_pos hKc hKv hKne hx.notMem hx.not_collinear; have hr_eq : rightSupportLine K x =
    (auxCircle K
    x).orthRadius (weierstrassPt K x 0) := weierstrassPt_zero hKc hKv hKne hx.notMem
    hx.not_collinear ▸
    eq_orthRadius_of_tangent hKc hKv hKne hx.notMem hx.not_collinear
    (isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec hKc hKv hKne hx.notMem)).1 (isTangentAt_rightSupportLine_auxCircle hKc
    hKv
    hKne hx.notMem hx.not_collinear); obtain ⟨s₁, hs₁_eq⟩ := eq_orthRadius_weierstrassPt_of_common
    hKc hKv hKne
    hx.notMem hx.not_collinear (isCommonSupportLine_leftSupportLine hKc hKv hKne hx.notMem
    hx.not_collinear); have hx_mem : x ∈
    (auxCircle K x).orthRadius (weierstrassPt K x s₁) := hs₁_eq ▸
    (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hx.notMem)).2.1; obtain
    ⟨-, -,
    -, hinner₁, -⟩ := weierstrassPt_props hKc hKv hKne hx.notMem hx.not_collinear s₁;
    rw [Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub, auxCircle_center, hinner₁
    x, hxp, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one, map_smul,
    stdPlaneOrientation.areaForm_apply_self, smul_zero] at hx_mem
  have hs₁_ne0 : s₁ ≠ 0 := fun h0 ↦ leftSupportLine_ne_rightSupportLine hKc hKv hKne hx.notMem
    hx.not_collinear
    (hs₁_eq.trans (h0 ▸ hr_eq.symm))
  have hs₁_val : s₁ = -dist x p := by
    have := div_pos hρ (by positivity : 0 < ρ ^ 2 + s₁ ^ 2)
    linarith [((mul_eq_zero.mp (by nlinarith : 2 * ρ * s₁ * (s₁ + dist x p) = 0)).resolve_left
      (mul_ne_zero (by positivity) hs₁_ne0))]
  have hl_eq : leftSupportLine K x = (auxCircle K x).orthRadius (weierstrassPt K x (-dist x p))
    := hs₁_val ▸ hs₁_eq; have hcom_l := (isCommonSupportLine_weierstrassPt_iff hKc hKv hKne hx
    (-dist x p)).mp (hl_eq ▸ isCommonSupportLine_leftSupportLine hKc hKv hKne hx.notMem
    hx.not_collinear);
    obtain ⟨-, hpos_p, -⟩ := signedScaleFn_sSup_props hKc hKv hKne hx 1
  have hdist_py : dist p (outerLengthBilliard K x) = sSup (signedScaleFn K x 1 '' K) := by
    rw [outerLengthBilliard_eq_add_sSup, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      hu₂, mul_one, Real.norm_of_nonneg hpos_p.le]
  exact ⟨by rcases hcom_l with h1 | h2 | h3 <;> linarith, hdist_py, hl_eq, hr_eq,
    by rw [thirdSupportLine_def]; dsimp only; rw [hdist_py]; rfl⟩
/-- `thirdSupportLine K x` is a common support line to `K` and `auxCircle K x`. -/
theorem isCommonSupportLine_thirdSupportLine : IsCommonSupportLine K (auxCircle K x)
    (thirdSupportLine K x) := by
  obtain ⟨-, -, -, -, h3_eq⟩ := left_right_third_orthRadius_eq hKc hKv hKne hx; rw [h3_eq,
    isCommonSupportLine_weierstrassPt_iff hKc hKv hKne hx]; exact Or.inr (Or.inr rfl)
/-- The common support lines to `K` and `auxCircle K x` are $\ell_1, \ell_2, \ell_3$. -/
theorem commonSupportLines_auxCircle_eq : {ℓ | IsCommonSupportLine K (auxCircle K x) ℓ} =
    {leftSupportLine K x, rightSupportLine K x, thirdSupportLine K x} := by
  obtain ⟨hL_eq, -, hl_eq, hr_eq, h3_eq⟩ := left_right_third_orthRadius_eq hKc hKv hKne hx; ext
    ℓ; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hcom ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := eq_orthRadius_weierstrassPt_of_common hKc hKv hKne hx.notMem
      hx.not_collinear hcom
    rcases (isCommonSupportLine_weierstrassPt_iff hKc hKv hKne hx s).mp hcom with rfl | rfl | rfl
    exacts [Or.inl (by rw [hl_eq, hL_eq]), Or.inr (Or.inl hr_eq.symm),
      Or.inr (Or.inr h3_eq.symm)]
  · rintro (rfl | rfl | rfl)
    exacts [isCommonSupportLine_leftSupportLine hKc hKv hKne hx.notMem hx.not_collinear,
      isCommonSupportLine_rightSupportLine hKc hKv hKne hx.notMem hx.not_collinear,
      isCommonSupportLine_thirdSupportLine hKc hKv hKne hx]
/-- `leftSupportLine K x` and `thirdSupportLine K x` are distinct. -/
theorem leftSupportLine_ne_thirdSupportLine : leftSupportLine K x ≠ thirdSupportLine K x := by
  intro heq; obtain ⟨-, -, hl_eq, -, h3_eq⟩ := left_right_third_orthRadius_eq hKc hKv hKne hx;
    obtain ⟨-, hpos_p, -⟩ := signedScaleFn_sSup_props hKc hKv hKne hx 1; have hL : 0 < dist x
    (rightTouchPoint K x) := dist_pos.mpr (rightTouchPoint_ne_self hKc hKv hKne hx.notMem).symm;
    rw [hl_eq, h3_eq] at heq; linarith [orthRadius_weierstrassPt_inj hKc hKv hKne hx.notMem
    hx.not_collinear
    heq]
/-- `rightSupportLine K x` and `thirdSupportLine K x` are distinct. -/
theorem rightSupportLine_ne_thirdSupportLine : rightSupportLine K x ≠ thirdSupportLine K x := by
  intro heq; obtain ⟨-, -, -, hr_eq, h3_eq⟩ := left_right_third_orthRadius_eq hKc hKv hKne hx;
    obtain ⟨-, hpos_p, -⟩ := signedScaleFn_sSup_props hKc hKv hKne hx 1; rw [hr_eq, h3_eq]
    at heq; linarith [orthRadius_weierstrassPt_inj hKc hKv hKne hx.notMem hx.not_collinear heq]
/-- `rightTouchPoint K x` lies strictly between `x` and `outerLengthBilliard K x`. -/
theorem sbtw_outerLengthBilliard : Sbtw ℝ x (rightTouchPoint K x) (outerLengthBilliard K x) := by
  obtain ⟨-, hL, hu₂, hxp, -, -⟩ := rightFrame_basic hKc hKv hKne hx.notMem; set p :=
    rightTouchPoint
    K x; set y := outerLengthBilliard K x; set u₂ := (dist x p)⁻¹ • (p - x); set L := dist x p;
    obtain ⟨-, hpos_p, -⟩ := signedScaleFn_sSup_props hKc hKv hKne hx 1; set s := sSup
    (signedScaleFn K x 1 '' K)
  have hx_eq : x = p - L • u₂ := by rw [← sub_add_cancel x p, hxp, neg_smul]; abel
  have hden : 0 < L + s := add_pos hL hpos_p
  have hyx : y - x = (L + s) • u₂ := by
    rw [show y = p + s • u₂ from outerLengthBilliard_eq_add_sSup K x, hx_eq]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact (show AffineMap.lineMap x y (L / (L + s)) = p by
    rw [AffineMap.lineMap_apply_module', hyx, hx_eq]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hden.ne']; ring) ▸ sbtw_lineMap_iff.mpr ⟨fun h0 ↦ by
      have hn := congrArg norm hyx
      rw [← h0, sub_self, norm_zero, norm_smul, hu₂, mul_one, Real.norm_of_nonneg hden.le] at hn
      linarith, ⟨div_pos hL hden, (div_lt_one hden).mpr (by linarith)⟩⟩
/-- `rightSupportLine K x` and `thirdSupportLine K x` meet at `{outerLengthBilliard K x}`. -/
theorem rightSupportLine_inter_thirdSupportLine_eq_singleton : (rightSupportLine K x : Set Plane)
    ∩ (thirdSupportLine K x : Set Plane) = {outerLengthBilliard K x} := by
  obtain ⟨-, -, -, -, h3_eq⟩ := left_right_third_orthRadius_eq hKc hKv hKne hx; obtain ⟨-, -,
    hfr₃, -, hps_mem⟩ := weierstrassPt_props hKc hKv hKne hx.notMem hx.not_collinear (sSup
    (signedScaleFn K x 1
    '' K)); have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne
    hx.notMem); have hsbtw := sbtw_outerLengthBilliard hKc hKv hKne hx
  exact inter_eq_singleton_of_ne hr.1 (h3_eq ▸ hfr₃)
    (eq_line_of_finrank_one hr.1 hr.2.1
      (rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx.notMem) hsbtw.left_ne ▸
      hsbtw.right_mem_affineSpan)
    (by rw [h3_eq, outerLengthBilliard_eq_add_sSup]; exact hps_mem)
    (rightSupportLine_ne_thirdSupportLine hKc hKv hKne hx)
/-- The image `outerLengthBilliard K x` lies outside `K`. -/
theorem outerLengthBilliard_notMem : outerLengthBilliard K x ∉ K := fun hyK ↦
  (sbtw_outerLengthBilliard hKc hKv hKne hx).ne_right (eq_rightTouchPoint_of_mem hKc hKv hKne hx
  ⟨hyK, ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hx)
  _).mpr rfl).1⟩).symm
/-- `insert (outerLengthBilliard K x) K` remains non-collinear. -/
theorem not_collinear_insert_outerLengthBilliard :
    ¬ Collinear ℝ (insert (outerLengthBilliard K x) K) := fun hcol ↦ by
  set p := rightTouchPoint K x; set y := outerLengthBilliard K x; have hr :=
    isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx.notMem); have hsbtw :=
    sbtw_outerLengthBilliard hKc hKv hKne hx; have hline_eq : rightSupportLine K x = line[ℝ, p,
    y] := eq_line_of_finrank_one hr.1 (rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx.notMem)
    ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hx)
    y).mpr rfl).1 hsbtw.ne_right
  have hcol_line : Collinear ℝ (line[ℝ, p, y] : Set Plane) :=
    (collinear_iff_of_mem (left_mem_affineSpan_pair ℝ p y)).mpr ⟨y - p, fun z hz ↦
      ⟨inner ℝ (y - p) (z - p) / ‖y - p‖ ^ 2, by
        rw [vadd_eq_add, ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hsbtw.ne_right.symm)
          ((mem_line_iff_areaForm_eq_zero hsbtw.ne_right).mp hz), sub_add_cancel]⟩⟩
  exact hx.not_collinear (hcol_line.subset fun z hz ↦ hz.elim
    (fun e : z = x ↦ e.symm ▸ hline_eq ▸ hr.2.1) fun hzK ↦
      hcol.mem_affineSpan_of_mem_of_ne (mem_insert_of_mem y
        (rightTouchPoint_mem_K hKc hKv hKne hx.notMem)) (mem_insert y K) (mem_insert_of_mem y hzK)
        hsbtw.ne_right)
/-- `rightSupportLine K x` becomes the left support line through `outerLengthBilliard K x`. -/
theorem isLeftSupportLineThrough_outerLengthBilliard : IsLeftSupportLineThrough K
    (outerLengthBilliard K x) (rightSupportLine K x) := by
  set p := rightTouchPoint K x; set y := outerLengthBilliard K x; have hpK :=
    rightTouchPoint_mem_K hKc hKv hKne hx.notMem; have hpℓ := rightTouchPoint_mem_rightSupportLine
    hKc
    hKv hKne hx.notMem; have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv
    hKne hx.notMem); obtain ⟨θ, ⟨hθ0, hθ1⟩, hyp_vec, -⟩ := sbtw_sub_eq_smul
    (sbtw_outerLengthBilliard
    hKc hKv hKne hx); rw [isLeftSupportLineThrough_iff]
  refine ⟨hr.1, ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv
    hKne hx) y).mpr rfl).1, ⟨p, hpK, hpℓ⟩, fun q hq z hzK ↦ ?_⟩
  rw [eq_rightTouchPoint_of_mem hKc hKv hKne hx hq, hyp_vec, map_smul, LinearMap.smul_apply,
    smul_eq_mul]; nlinarith [div_pos (sub_pos.mpr hθ1) hθ0, hr.2.2.2 p ⟨hpK, hpℓ⟩ z hzK]
/-- `leftSupportLine K (outerLengthBilliard K x)` equals `rightSupportLine K x`. -/
theorem leftSupportLine_outerLengthBilliard : leftSupportLine K (outerLengthBilliard K x) =
    rightSupportLine K x := ((eq_leftSupportLine_iff hKc hKv hKne (outerLengthBilliard_notMem hKc
    hKv hKne hx)).mpr (isLeftSupportLineThrough_outerLengthBilliard hKc hKv hKne hx)).symm
/-- `thirdSupportLine K x` becomes the right support line through `outerLengthBilliard K x`. -/
theorem isRightSupportLineThrough_outerLengthBilliard : IsRightSupportLineThrough K
    (outerLengthBilliard K x) (thirdSupportLine K x) := by
  have hy_out := outerLengthBilliard_notMem hKc hKv hKne hx
  rcases (isSupportLine_and_mem_iff hKv hy_out).mp ⟨(isCommonSupportLine_thirdSupportLine hKc hKv
    hKne hx).1, ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv
    hKne hx) _).mpr rfl).2⟩ with hleft | hright
  · exact absurd ((leftSupportLine_outerLengthBilliard hKc hKv hKne hx).symm.trans
      ((eq_leftSupportLine_iff hKc hKv hKne hy_out).mpr hleft).symm)
      (rightSupportLine_ne_thirdSupportLine hKc hKv hKne hx)
  · exact hright
/-- `rightSupportLine K (outerLengthBilliard K x)` equals `thirdSupportLine K x`. -/
theorem rightSupportLine_outerLengthBilliard : rightSupportLine K (outerLengthBilliard K x) =
    thirdSupportLine K x := ((eq_rightSupportLine_iff hKc hKv hKne (outerLengthBilliard_notMem
    hKc hKv hKne hx)).mpr (isRightSupportLineThrough_outerLengthBilliard hKc hKv hKne hx)).symm
/-- Sharp uniform bound (Remark after Lemma 3.2): $||xp| - |py|| \le \mathrm{diam}(K)$. -/
theorem abs_dist_sub_dist_le_diam : |dist x (rightTouchPoint K x) - dist (rightTouchPoint K x)
    (outerLengthBilliard K x)| ≤ Metric.diam K := by
  obtain ⟨-, -, hu₂, -, -, hY_nn⟩ := rightFrame_basic hKc hKv hKne hx.notMem; obtain ⟨hL_eq, hpy_eq,
    -, -, -⟩ := left_right_third_orthRadius_eq hKc hKv hKne hx; obtain ⟨hbdd_m, -, -⟩ :=
    signedScaleFn_sSup_props hKc hKv hKne hx (-1); obtain ⟨hbdd_p, -, -⟩ :=
    signedScaleFn_sSup_props hKc hKv hKne hx 1; set p := rightTouchPoint K x; set u₂ := (dist x
    p)⁻¹ • (p - x); set ρ := auxRadius K x; have hρ : 0 < ρ := auxRadius_pos hKc hKv hKne hx.notMem
    hx.not_collinear
  have hpK := rightTouchPoint_mem_K hKc hKv hKne hx.notMem; have hdiff_le :
      ∀ z ∈ K, |signedScaleFn K x 1 z - signedScaleFn K x (-1) z| ≤ Metric.diam K := by
    intro z hzK; set X := inner ℝ u₂ (z - p); set Y := areaForm u₂ (z - p)
    have hden : 0 < 2 * ρ + Y := by linarith [hY_nn z hzK]
    have hdiff : signedScaleFn K x 1 z - signedScaleFn K x (-1) z = 2 * ρ / (2 * ρ + Y) * X := by
      change supportHalfTanScale ρ (1 * X) Y - supportHalfTanScale ρ ((-1) * X) Y = _
      rw [supportHalfTanScale_def, supportHalfTanScale_def, one_mul, neg_one_mul, neg_sq]
      field_simp [hden.ne']; ring
    have hfrac : |2 * ρ / (2 * ρ + Y)| ≤ 1 := by
      rw [abs_of_pos (div_pos (by linarith) hden), div_le_one hden]; linarith [hY_nn z hzK]
    have hX : |X| ≤ Metric.diam K := (Real.norm_eq_abs X ▸ norm_inner_le_norm u₂ (z - p)).trans
      (by rw [hu₂, one_mul, ← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem hKc.isBounded hzK hpK)
    rw [hdiff, abs_mul]; nlinarith [abs_nonneg X]
  rw [hL_eq, hpy_eq, abs_sub_le_iff]; rcases hKne with ⟨z₀, hz₀K⟩
  refine ⟨sub_le_iff_le_add.mpr (csSup_le ⟨_, ⟨z₀, hz₀K, rfl⟩⟩ fun _ ⟨z, hzK, hr⟩ ↦ by
      rw [← hr]; linarith [(abs_sub_le_iff.mp (hdiff_le z hzK)).2,
        le_csSup hbdd_p ⟨z, hzK, rfl⟩]),
    sub_le_iff_le_add.mpr (csSup_le ⟨_, ⟨z₀, hz₀K, rfl⟩⟩ fun _ ⟨z, hzK, hr⟩ ↦ by
      rw [← hr]; linarith [(abs_sub_le_iff.mp (hdiff_le z hzK)).1,
        le_csSup hbdd_m ⟨z, hzK, rfl⟩])⟩
/-- Lemma 3.2 (`lem:uniform`): $||xp| - |py|| \le \frac{3}{2}\,\mathrm{diam}(K)$. -/
theorem lemma_uniform : |dist x (rightTouchPoint K x) - dist (rightTouchPoint K x)
    (outerLengthBilliard K x)| ≤ (3 / 2 : ℝ) * Metric.diam K := by
  linarith [abs_dist_sub_dist_le_diam hKc hKv hKne hx, Metric.diam_nonneg (s := K)]
end OneStepResults

/-! ### Positive Scaling Homogeneity -/
private lemma liesOnClockwiseBoundaryExtension_smul {d : ℝ} (hd : 0 < d)
    (h : LiesOnClockwiseBoundaryExtension K x) :
    LiesOnClockwiseBoundaryExtension (d • K) (d • x) := by
  rcases liesOnClockwiseBoundaryExtension_iff.mp h with ⟨a, ha, b, hb, hs, hor, hbt⟩; obtain ⟨⟨θ,
    hθ, hm⟩, hn⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hbt; have hfr : d • frontier K = frontier (d
    • K) := (Homeomorph.smulOfNeZero (α := Plane) d hd.ne').image_frontier K
  refine liesOnClockwiseBoundaryExtension_iff.mpr
    ⟨d • a, hfr ▸ smul_mem_smul_set ha, d • b, hfr ▸ smul_mem_smul_set hb, ?_, ?_,
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨θ, hθ, by
      rw [AffineMap.lineMap_apply_module'] at hm ⊢
      simpa only [smul_add, smul_sub, smul_comm d] using congrArg (d • ·) hm⟩,
      fun e ↦ hn (smul_right_injective Plane hd.ne' e)⟩⟩
  · rintro _ ⟨α, β, hα, hβ, h1, rfl⟩; rw [← hfr, show α • d • a + β • d • b =
      d • (α • a + β • b) by rw [smul_add, smul_comm d, smul_comm d]]
    exact smul_mem_smul_set (hs ⟨α, β, hα, hβ, h1, rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩; rw [← smul_sub, ← smul_sub, areaForm_smul_smul]
    exact mul_nonneg (mul_pos hd hd).le (hor z hz)
private lemma collinear_insert_smul (d : ℝ) (h : Collinear ℝ (insert x K)) :
    Collinear ℝ (insert (d • x) (d • K)) := by
  rcases (collinear_iff_of_mem (mem_insert x K)).mp h with ⟨v, hv⟩
  refine (collinear_iff_of_mem (mem_insert _ _)).mpr ⟨d • v, ?_⟩
  rintro _ (rfl | ⟨w, hw, rfl⟩); · exact ⟨0, by simp⟩
  exact (hv w (mem_insert_of_mem x hw)).imp fun r hr ↦ by
    simpa only [vadd_eq_add, smul_add, smul_comm d r] using congrArg (d • ·) hr
/-- Positive scaling invariance of `IsOneStepNonsingular`. -/
theorem isOneStepNonsingular_smul_iff {d : ℝ} (hd : 0 < d) : IsOneStepNonsingular (d • K) (d • x)
    ↔ IsOneStepNonsingular K x := by
  have hi := inv_pos.mpr hd; rw [isOneStepNonsingular_iff, isOneStepNonsingular_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun hx ↦ h1 (smul_mem_smul_set hx),
      fun hc ↦ h2 (collinear_insert_smul d hc),
      fun hw ↦ h3 (liesOnClockwiseBoundaryExtension_smul hd hw)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun ⟨_, hz, e⟩ ↦ h1 (smul_right_injective Plane hd.ne' e ▸ hz),
      fun hc ↦ h2 (by simpa [inv_smul_smul₀ hd.ne'] using collinear_insert_smul d⁻¹ hc),
      fun hw ↦ h3 (by
        simpa [inv_smul_smul₀ hd.ne'] using liesOnClockwiseBoundaryExtension_smul hi hw)⟩⟩
private lemma smul_unit_ray {d : ℝ} (hd : 0 < d) (a b : Plane) : (dist (d • a) (d • b))⁻¹ • (d •
    b - d • a) = (dist a b)⁻¹ • (b - a) := by
  have hdist : dist (d • a) (d • b) = d * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le]
  rw [hdist, ← smul_sub, smul_smul, mul_inv, mul_comm d⁻¹, mul_assoc, inv_mul_cancel₀ hd.ne',
    mul_one]
private lemma smul_supportLine_eq {d : ℝ} (hd : 0 < d) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hKne : K.Nonempty) (hxo : x ∉ K) :
    let f := (d • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap
    leftSupportLine (d • K) (d • x) = (leftSupportLine K x).map f ∧
      rightSupportLine (d • K) (d • x) = (rightSupportLine K x).map f := by
  let f := (d • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap
  have hinj : Function.Injective f := fun _ _ h ↦ smul_right_injective Plane hd.ne' h
  have hK' := hKc.image (continuous_const_smul d)
  have hx' : d • x ∉ d • K := fun ⟨_, hz, h⟩ ↦ hxo (hinj h ▸ hz)
  have hfr (L : AffineSubspace ℝ Plane) (h : Module.finrank ℝ L.direction = 1) :
      Module.finrank ℝ (L.map f).direction = 1 := by
    rw [AffineSubspace.map_direction]
    exact (Submodule.equivMapOfInjective _ hinj L.direction).finrank_eq.symm.trans h
  obtain ⟨hl1, hl2, ⟨q₀, hq₀K, hq₀ℓ⟩, hl4⟩ :=
    isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
  obtain ⟨hr1, hr2, ⟨p₀, hp₀K, hp₀ℓ⟩, hr4⟩ :=
    isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
  refine ⟨((eq_leftSupportLine_iff hK' (hKv.smul d) hKne.smul_set hx').mpr
      (isLeftSupportLineThrough_iff.mpr ⟨hfr _ hl1,
      AffineSubspace.mem_map_of_mem f hl2, ⟨d • q₀, smul_mem_smul_set hq₀K,
      AffineSubspace.mem_map_of_mem f hq₀ℓ⟩, ?_⟩)).symm,
    ((eq_rightSupportLine_iff hK' (hKv.smul d) hKne.smul_set hx').mpr
      (isRightSupportLineThrough_iff.mpr ⟨hfr _ hr1,
      AffineSubspace.mem_map_of_mem f hr2, ⟨d • p₀, smul_mem_smul_set hp₀K,
      AffineSubspace.mem_map_of_mem f hp₀ℓ⟩, ?_⟩)).symm⟩
  · rintro _ ⟨⟨q, hqK, rfl⟩, _, hqℓ, hq⟩ _ ⟨z, hzK, rfl⟩
    rw [← smul_sub, ← smul_sub, areaForm_smul_smul]
    exact mul_nonneg (mul_pos hd hd).le (hl4 q ⟨hqK, hinj hq ▸ hqℓ⟩ z hzK)
  · rintro _ ⟨⟨p, hpK, rfl⟩, _, hpℓ, hp⟩ _ ⟨z, hzK, rfl⟩
    rw [← smul_sub, ← smul_sub, areaForm_smul_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hd hd).le (hr4 p ⟨hpK, hinj hp ▸ hpℓ⟩ z hzK)
section Scaling
variable {d : ℝ} (hd : 0 < d) (hKc : IsCompact K) (hKv : Convex ℝ K)
  (hKne : K.Nonempty) (hx : IsOneStepNonsingular K x)
include hd hKc hKv hKne hx
/-- Positive scaling homogeneity of `rightTouchPoint`. -/
theorem rightTouchPoint_smul : rightTouchPoint (d • K) (d • x) = d • rightTouchPoint K x :=
  (eq_rightTouchPoint_of_mem (hKc.image (continuous_const_smul d)) (hKv.smul d) hKne.smul_set
  ((isOneStepNonsingular_smul_iff hd).mpr hx) ⟨smul_mem_smul_set (rightTouchPoint_mem_K hKc hKv
  hKne hx.notMem), (smul_supportLine_eq hd hKc hKv hKne hx.notMem).2 ▸
    AffineSubspace.mem_map_of_mem _
  (rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx.notMem)⟩).symm
/-- Positive scaling homogeneity of `auxRadius`. -/
theorem auxRadius_smul : auxRadius (d • K) (d • x) = d * auxRadius K x := by
  have hK' : IsCompact (d • K) := hKc.image (continuous_const_smul d); obtain ⟨q₁, hq₁K, hq₁ℓ⟩ :=
    (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hx.notMem)).2.2.1; have
    hq₁' :
    d • q₁ ∈ d • K ∩ (leftSupportLine (d • K) (d • x) : Set Plane) := ⟨smul_mem_smul_set hq₁K,
    (smul_supportLine_eq hd hKc hKv hKne hx.notMem).1 ▸ AffineSubspace.mem_map_of_mem _ hq₁ℓ⟩
  rw [auxRadius_eq hK' (hKv.smul d) hKne.smul_set
      ((isOneStepNonsingular_smul_iff hd).mpr hx).notMem hq₁',
    auxRadius_eq hKc hKv hKne hx.notMem ⟨hq₁K, hq₁ℓ⟩,
    rightTouchPoint_smul hd hKc hKv hKne hx, smul_unit_ray hd, smul_unit_ray hd,
    show dist (d • x) (d • rightTouchPoint K x) = d * dist x (rightTouchPoint K x) by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le]]; ring
/-- Positive scaling homogeneity of `circleCenter`. -/
theorem circleCenter_smul : circleCenter (d • K) (d • x) = d • circleCenter K x := by
  rw [circleCenter_eq_sub_perpVec, circleCenter_eq_sub_perpVec, rightTouchPoint_smul hd hKc hKv
    hKne hx, auxRadius_smul hd hKc hKv hKne hx, smul_unit_ray hd, mul_smul, ← smul_sub]
/-- Positive scaling homogeneity of `outerLengthBilliard`. -/
theorem outerLengthBilliard_smul : outerLengthBilliard (d • K) (d • x) = d • outerLengthBilliard
    K x := by
  obtain ⟨-, -, -, -, -, hY_nn⟩ := rightFrame_basic hKc hKv hKne hx.notMem; have hp :=
    rightTouchPoint_smul hd hKc hKv hKne hx; have hρ := auxRadius_pos hKc hKv hKne hx.notMem
    hx.not_collinear
  have hfn : ∀ z ∈ K, signedScaleFn (d • K) (d • x) 1 (d • z) = d * signedScaleFn K x 1 z := by
    intro z hzK; dsimp only [signedScaleFn]; rw [hp, smul_unit_ray hd,
      auxRadius_smul hd hKc hKv hKne hx, ← smul_sub, real_inner_smul_right, map_smul, smul_eq_mul,
      one_mul, one_mul, supportHalfTanScale_def, supportHalfTanScale_def]
    set u := (dist x (rightTouchPoint K x))⁻¹ • (rightTouchPoint K x - x)
    set X := inner ℝ u (z - rightTouchPoint K x); set Y := areaForm u (z - rightTouchPoint K x)
    rw [show 2 * (d * auxRadius K x) * (d * Y) + (d * X) ^ 2 + (d * Y) ^ 2 =
        d ^ 2 * (2 * auxRadius K x * Y + X ^ 2 + Y ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
    field_simp [(by linarith [hY_nn z hzK] : 2 * auxRadius K x + Y ≠ 0), hd.ne']
  rw [outerLengthBilliard_eq_add_sSup, outerLengthBilliard_eq_add_sSup, hp, smul_unit_ray hd,
    show signedScaleFn (d • K) (d • x) 1 '' (d • K) = d • (signedScaleFn K x 1 '' K) by
      ext r; simp only [mem_image, mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hr⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, (hfn z hz).symm.trans hr⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, hr⟩ ↦ ⟨d • z, ⟨z, hz, rfl⟩, (hfn z hz).trans hr⟩⟩,
    Real.sSup_smul_of_nonneg hd.le, smul_eq_mul, smul_add, mul_smul]
end Scaling
end CoreBilliard

/-! ### Section 4: Forward Non-Singular Domain and Once-Around Orbits -/
section OnceAroundOrbit
variable {K : Set Plane}
/-- The forward non-singular domain $\Omega$ of the outer length billiard map about `K`. -/
def nonsingularDomain (K : Set Plane) : Set Plane := {x | ∀ k : ℕ, IsOneStepNonsingular K
  ((outerLengthBilliard K)^[k] x)}
/-- Definitional expansion of `nonsingularDomain`. -/
theorem nonsingularDomain_def (K : Set Plane) : nonsingularDomain K = {x | ∀ k : ℕ,
    IsOneStepNonsingular K ((outerLengthBilliard K)^[k] x)} := by rfl
/-- Membership characterization of `nonsingularDomain`. -/
@[simp] theorem mem_nonsingularDomain_iff {x : Plane} : x ∈ nonsingularDomain K ↔ ∀ k : ℕ,
    IsOneStepNonsingular K ((outerLengthBilliard K)^[k] x) := by rfl
/-- Relative polar argument of `z` w.r.t. the positive ray through `x`, valued in $[-\pi,\pi)$. -/
noncomputable def relPolarArg (x z : Plane) : ℝ :=
  let w : ℂ := ⟨inner ℝ x z, areaForm x z⟩; if w.arg = Real.pi then -Real.pi else w.arg
/-- Definitional expansion of `relPolarArg`. -/
theorem relPolarArg_def (x z : Plane) : relPolarArg x z =
    (let w : ℂ := ⟨inner ℝ x z, areaForm x z⟩;
      if w.arg = Real.pi then -Real.pi else w.arg) := by rfl
/-- `relPolarArg x z` always lies in $[-\pi, \pi)$. -/
theorem relPolarArg_mem_Ico (x z : Plane) : relPolarArg x z ∈ Ico (-Real.pi) Real.pi := by
  rw [relPolarArg_def]; dsimp only; set w : ℂ := ⟨inner ℝ x z, areaForm x z⟩; split_ifs with hpi
  · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · exact ⟨(Complex.neg_pi_lt_arg w).le, lt_of_le_of_ne (Complex.arg_le_pi w) hpi⟩
/-- The relative polar argument of any point `x` with respect to itself is `0`. -/
theorem relPolarArg_self (x : Plane) : relPolarArg x x = 0 := by
  rw [relPolarArg_def]; dsimp only; rw [Complex.arg_eq_zero_iff.mpr ⟨real_inner_self_nonneg,
    Orientation.areaForm_apply_self _ x⟩, ite_eq_right_iff]; exact (absurd · Real.pi_ne_zero.symm)
/-- `0 < relPolarArg x z` if and only if `0 < areaForm x z`. -/
theorem relPolarArg_pos_iff (x z : Plane) : 0 < relPolarArg x z ↔ 0 < areaForm x z := by
  rw [relPolarArg_def]; dsimp only; set w : ℂ := ⟨inner ℝ x z, areaForm x z⟩; split_ifs with hpi
  · have him : areaForm x z = 0 := (Complex.arg_eq_pi_iff.mp hpi).2
    rw [him]; exact ⟨fun _ ↦ by linarith [Real.pi_pos], False.elim ∘ lt_irrefl 0⟩
  · refine ⟨fun hp ↦ lt_of_le_of_ne (Complex.arg_nonneg_iff.mp hp.le) fun h0 ↦ (lt_or_ge w.re
        0).elim (fun h ↦ hpi (Complex.arg_eq_pi_iff.mpr ⟨h, h0.symm⟩)) (fun h ↦ hp.ne'
        (Complex.arg_eq_zero_iff.mpr ⟨h, h0.symm⟩)), fun him ↦ lt_of_le_of_ne
        (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp
        h0.symm).2⟩
/-- `relPolarArg x z ≤ 0` if and only if `areaForm x z ≤ 0`. -/
theorem relPolarArg_nonpos_iff (x z : Plane) : relPolarArg x z ≤ 0 ↔ areaForm x z ≤ 0 := by
  rw [← not_lt, ← not_lt, relPolarArg_pos_iff]
/-- Predicate that the squared billiard orbit of `x` wraps around at step `N` (Definition 3.4). -/
def WrapsAroundAt (K : Set Plane) (x : Plane) (N : ℕ) : Prop :=
  0 < N ∧ 0 < relPolarArg x ((outerLengthBilliard K)^[2 * (N - 1)] x) ∧
    relPolarArg x ((outerLengthBilliard K)^[2 * N] x) ≤ 0
/-- Definitional expansion of `WrapsAroundAt`. -/
theorem wrapsAroundAt_def (K : Set Plane) (x : Plane) (N : ℕ) : WrapsAroundAt K x N = (0 < N ∧ 0
    < relPolarArg x ((outerLengthBilliard K)^[2 * (N - 1)] x) ∧ relPolarArg x
    ((outerLengthBilliard K)^[2 * N] x) ≤ 0) := by rfl
/-- Characterization of `WrapsAroundAt`. -/
@[simp] theorem wrapsAroundAt_iff {x : Plane} {N : ℕ} : WrapsAroundAt K x N ↔ 0 < N ∧ 0 <
    relPolarArg x ((outerLengthBilliard K)^[2 * (N - 1)] x) ∧ relPolarArg x ((outerLengthBilliard
    K)^[2 * N] x) ≤ 0 := by rfl
/-- The once-around orbit $\mathcal{O}(x)$ of `x` under `outerLengthBilliard K`. -/
noncomputable def onceAroundOrbit (K : Set Plane) (x : Plane) : Set Plane := @dite _ (∃ N : ℕ,
  WrapsAroundAt K x N) (Classical.propDecidable _) (fun h ↦ (fun k ↦ (outerLengthBilliard K)^[k]
  x) '' Iic (2 * @Nat.find _ (Classical.decPred _) h)) (fun _ ↦ range (fun k : ℕ ↦
  (outerLengthBilliard K)^[k] x))
/-- Definitional expansion of `onceAroundOrbit`. -/
theorem onceAroundOrbit_def (K : Set Plane) (x : Plane) : onceAroundOrbit K x = @dite _ (∃ N : ℕ,
    WrapsAroundAt K x N) (Classical.propDecidable _) (fun h ↦ (fun k ↦ (outerLengthBilliard
    K)^[k] x) '' Iic (2 * @Nat.find _ (Classical.decPred _) h)) (fun _ ↦ range (fun k : ℕ ↦
    (outerLengthBilliard K)^[k] x)) := by rfl
/-- Explicit formula for `onceAroundOrbit K x` when `∃ N, WrapsAroundAt K x N`. -/
theorem onceAroundOrbit_of_exists {x : Plane} (h : ∃ N : ℕ, WrapsAroundAt K x N) :
    onceAroundOrbit K x = (fun k ↦ (outerLengthBilliard K)^[k] x) '' Iic (2 * @Nat.find _
    (Classical.decPred _) h) := by rw [onceAroundOrbit_def]; simp only [h, ↓reduceDIte]
/-- Explicit formula for `onceAroundOrbit K x` when no wrap-around index exists. -/
theorem onceAroundOrbit_of_not_exists {x : Plane} (h : ¬ ∃ N : ℕ, WrapsAroundAt K x N) :
    onceAroundOrbit K x = range (fun k : ℕ ↦ (outerLengthBilliard K)^[k] x) := by
  rw [onceAroundOrbit_def]; simp only [h, ↓reduceDIte]
/-- Membership characterization of `onceAroundOrbit K x`. -/
theorem mem_onceAroundOrbit_iff {x y : Plane} : y ∈ onceAroundOrbit K x ↔ ∃ k : ℕ, (∀ N : ℕ,
    WrapsAroundAt K x N → k ≤ 2 * N) ∧ (outerLengthBilliard K)^[k] x = y := by
  by_cases h : ∃ N : ℕ, WrapsAroundAt K x N
  · rw [onceAroundOrbit_of_exists h]; simp only [mem_image, mem_Iic]
    exact ⟨fun ⟨k, hk, hky⟩ ↦ ⟨k, fun N hN ↦ le_trans hk (Nat.mul_le_mul_left 2 (@Nat.find_min' _
        (Classical.decPred _) h N hN)), hky⟩, fun ⟨k, hk, hky⟩ ↦ ⟨k, hk _ (@Nat.find_spec _
        (Classical.decPred _) h), hky⟩⟩
  · rw [onceAroundOrbit_of_not_exists h]; simp only [mem_range]
    exact ⟨fun ⟨k, hky⟩ ↦ ⟨k, fun N hN ↦ absurd ⟨N, hN⟩ h, hky⟩, fun ⟨k, _, hky⟩ ↦ ⟨k, hky⟩⟩
/-- Every point `x` belongs to its own once-around orbit `onceAroundOrbit K x`. -/
theorem mem_onceAroundOrbit_self (K : Set Plane) (x : Plane) : x ∈ onceAroundOrbit K x :=
  mem_onceAroundOrbit_iff.mpr ⟨0, fun _ _ ↦ Nat.zero_le _, rfl⟩
end OnceAroundOrbit

end Papers.arxiv_2510_11869

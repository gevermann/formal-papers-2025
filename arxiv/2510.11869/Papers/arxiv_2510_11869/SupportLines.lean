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

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Support Lines and One-Step Non-Singularity for Planar Convex Sets

This module formalizes oriented left and right support lines through exterior points of a planar
convex compact set $K \subseteq \mathbb{R}^2$, clockwise boundary-segment extensions, one-step
non-singularity (`IsOneStepNonsingular`), and the unique right touch point (`rightTouchPoint`) from
Sections 1.3 and 2.1 of Lael Edwards-Costa, *Outer length billiards on polygons*
(`arXiv:2510.11869v1`), proved under standard Lean axioms.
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
private lemma areaForm_lagrange (u a b : Plane) : ‖u‖ ^ 2 * areaForm a b = inner ℝ u a * areaForm
    u b - inner ℝ u b * areaForm u a := by
  rw [norm_sq_fin2, inner_fin2, inner_fin2, stdPlaneOrientation_areaForm_apply,
    stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply]; ring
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

/-! ### Section 1: Support Lines to a Planar Set -/
section SupportLines
variable {K : Set Plane} {x : Plane} {ℓ : AffineSubspace ℝ Plane}
/-- `ℓ` is a support line to `K ⊆ ℝ²` if `ℓ` is a 1D line meeting `K` with `K` on one side. -/
def IsSupportLine (K : Set Plane) (ℓ : AffineSubspace ℝ Plane) : Prop := Module.finrank ℝ
  ℓ.direction = 1 ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∃ v ∈ ℓ.direction, v ≠ 0 ∧ ∀ p ∈ ℓ, ∀ z ∈ K,
  0 ≤ areaForm v (z - p)
/-- Definitional expansion of `IsSupportLine`. -/
theorem isSupportLine_def (K : Set Plane) (ℓ : AffineSubspace ℝ Plane) : IsSupportLine K ℓ =
    (Module.finrank ℝ ℓ.direction = 1 ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∃ v ∈ ℓ.direction, v ≠ 0
    ∧ ∀ p ∈ ℓ, ∀ z ∈ K, 0 ≤ areaForm v (z - p)) := by rfl
/-- Characterization of `IsSupportLine`. -/
@[simp] theorem isSupportLine_iff : IsSupportLine K ℓ ↔ Module.finrank ℝ ℓ.direction = 1 ∧ (K ∩
    (ℓ : Set Plane)).Nonempty ∧ ∃ v ∈ ℓ.direction, v ≠ 0 ∧ ∀ p ∈ ℓ, ∀ z ∈ K, 0 ≤ areaForm v (z -
    p) := by rfl
/-- `ℓ` is the left support line $\ell_1$ to `K` through `x` (`0 ≤ areaForm (x - q) (z - q)`). -/
def IsLeftSupportLineThrough (K : Set Plane) (x : Plane) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ x ∈ ℓ ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∀ q ∈ K ∩ (ℓ : Set
  Plane), ∀ z ∈ K, 0 ≤ areaForm (x - q) (z - q)
/-- Definitional expansion of `IsLeftSupportLineThrough`. -/
theorem isLeftSupportLineThrough_def (K : Set Plane) (x : Plane) (ℓ : AffineSubspace ℝ Plane) :
    IsLeftSupportLineThrough K x ℓ = (Module.finrank ℝ ℓ.direction = 1 ∧ x ∈ ℓ ∧
      (K ∩ (ℓ : Set Plane)).Nonempty ∧
      ∀ q ∈ K ∩ (ℓ : Set Plane), ∀ z ∈ K, 0 ≤ areaForm (x - q) (z - q)) := by rfl
/-- Characterization of `IsLeftSupportLineThrough`. -/
@[simp] theorem isLeftSupportLineThrough_iff : IsLeftSupportLineThrough K x ℓ ↔ Module.finrank ℝ
    ℓ.direction = 1 ∧ x ∈ ℓ ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∀ q ∈ K ∩ (ℓ : Set Plane), ∀ z ∈
    K, 0 ≤ areaForm (x - q) (z - q) := by rfl
/-- `ℓ` is the right support line $\ell_2$ to `K` through `x` (`areaForm (x - q) (z - q) ≤ 0`). -/
def IsRightSupportLineThrough (K : Set Plane) (x : Plane) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ x ∈ ℓ ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∀ q ∈ K ∩ (ℓ : Set
  Plane), ∀ z ∈ K, areaForm (x - q) (z - q) ≤ 0
/-- Definitional expansion of `IsRightSupportLineThrough`. -/
theorem isRightSupportLineThrough_def (K : Set Plane) (x : Plane) (ℓ : AffineSubspace ℝ Plane) :
    IsRightSupportLineThrough K x ℓ = (Module.finrank ℝ ℓ.direction = 1 ∧ x ∈ ℓ ∧
      (K ∩ (ℓ : Set Plane)).Nonempty ∧
      ∀ q ∈ K ∩ (ℓ : Set Plane), ∀ z ∈ K, areaForm (x - q) (z - q) ≤ 0) := by rfl
/-- Characterization of `IsRightSupportLineThrough`. -/
@[simp] theorem isRightSupportLineThrough_iff : IsRightSupportLineThrough K x ℓ ↔ Module.finrank
    ℝ ℓ.direction = 1 ∧ x ∈ ℓ ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∀ q ∈ K ∩ (ℓ : Set Plane), ∀ z ∈
    K, areaForm (x - q) (z - q) ≤ 0 := by rfl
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
/-- For convex `K` and `x ∉ K`, a support line through `x` is a left or right support line. -/
theorem isSupportLine_and_mem_iff (hKv : Convex ℝ K) (hxo : x ∉ K) : (IsSupportLine K ℓ ∧ x ∈ ℓ)
    ↔ (IsLeftSupportLineThrough K x ℓ ∨ IsRightSupportLineThrough K x ℓ) := by
  rw [isSupportLine_iff, isLeftSupportLineThrough_iff, isRightSupportLineThrough_iff]
  refine ⟨fun ⟨⟨hfr, ⟨q₀, hq₀K, hq₀ℓ⟩, v, hvℓ, hv0, hsup⟩, hxℓ⟩ ↦ ?_, ?_⟩
  · rcases Submodule.mem_span_singleton.mp (span_eq_direction_of_mem hfr hvℓ hv0 ▸
      AffineSubspace.vsub_mem_direction hxℓ hq₀ℓ) with ⟨s₀, hs₀⟩; change s₀ • v = x - q₀ at hs₀
    have hrel (q) (hq : q ∈ K ∩ (ℓ : Set Plane)) : ∃ t > (0 : ℝ),
        areaForm (x - q) = (t * s₀) • areaForm v := by
      obtain ⟨t, ht, hqx⟩ := exists_pos_smul_of_mem_line hKv hxo hfr hxℓ hq₀K hq₀ℓ hq.1 hq.2
      exact ⟨t, ht, by rw [← neg_sub, hqx, ← smul_neg, neg_sub, ← hs₀, smul_smul, map_smul]⟩
    rcases lt_or_gt_of_ne (fun h0 : s₀ = 0 ↦
        hxo (by rw [h0, zero_smul] at hs₀; rwa [sub_eq_zero.mp hs₀.symm])) with hs₀_neg | hs₀_pos
    · exact Or.inr ⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, fun q hq z hzK ↦ by
        obtain ⟨t, ht, hxq⟩ := hrel q hq; rw [hxq, LinearMap.smul_apply, smul_eq_mul]
        nlinarith [mul_neg_of_pos_of_neg ht hs₀_neg, hsup q hq.2 z hzK]⟩
    · exact Or.inl ⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, fun q hq z hzK ↦ by
        obtain ⟨t, ht, hxq⟩ := hrel q hq; rw [hxq, LinearMap.smul_apply, smul_eq_mul]
        nlinarith [mul_pos ht hs₀_pos, hsup q hq.2 z hzK]⟩
  · have hmk (σ : ℝ) (hσ : σ ≠ 0) (hfr : Module.finrank ℝ ℓ.direction = 1) (hxℓ : x ∈ ℓ)
        {q₀ : Plane} (hq₀K : q₀ ∈ K) (hq₀ℓ : q₀ ∈ ℓ)
        (hvq : ∀ z ∈ K, 0 ≤ σ * areaForm (x - q₀) (z - q₀)) :
        (Module.finrank ℝ ℓ.direction = 1 ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∃ w ∈ ℓ.direction,
          w ≠ 0 ∧ ∀ p ∈ ℓ, ∀ z ∈ K, 0 ≤ areaForm w (z - p)) ∧ x ∈ ℓ := by
      have hv0 : σ • (x - q₀) ≠ 0 := smul_ne_zero hσ (sub_ne_zero.mpr fun h ↦ hxo (h.symm ▸ hq₀K))
      have hvℓ : σ • (x - q₀) ∈ ℓ.direction :=
        ℓ.direction.smul_mem σ (AffineSubspace.vsub_mem_direction hxℓ hq₀ℓ)
      refine ⟨⟨hfr, ⟨q₀, hq₀K, hq₀ℓ⟩, σ • (x - q₀), hvℓ, hv0, fun p hpℓ z hzK ↦ ?_⟩, hxℓ⟩
      rcases Submodule.mem_span_singleton.mp (span_eq_direction_of_mem hfr hvℓ hv0 ▸
        AffineSubspace.vsub_mem_direction hpℓ hq₀ℓ) with ⟨t, ht⟩
      change t • (σ • (x - q₀)) = p - q₀ at ht
      rw [show z - p = (z - q₀) - t • (σ • (x - q₀)) by rw [ht]; abel, map_sub,
        map_smul (areaForm _) t, Orientation.areaForm_apply_self, smul_zero, sub_zero, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      exact hvq z hzK
    rintro (⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, hl⟩ | ⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, hr⟩)
    · exact hmk 1 one_ne_zero hfr hxℓ hq₀K hq₀ℓ fun z hz ↦ by simpa using hl q₀ ⟨hq₀K, hq₀ℓ⟩ z hz
    · exact hmk (-1) (by norm_num) hfr hxℓ hq₀K hq₀ℓ fun z hzK ↦ by
        linarith [hr q₀ ⟨hq₀K, hq₀ℓ⟩ z hzK]
/-- The left support line $\ell_1$ to `K` passing through `x`. -/
noncomputable def leftSupportLine (K : Set Plane) (x : Plane) : AffineSubspace ℝ Plane := @dite _
  (∃ ℓ, IsLeftSupportLineThrough K x ℓ) (Classical.propDecidable _) (fun h ↦ Classical.choose h)
  (fun _ ↦ ⊥)
/-- Definitional expansion of `leftSupportLine`. -/
theorem leftSupportLine_def (K : Set Plane) (x : Plane) : leftSupportLine K x = @dite _ (∃ ℓ,
    IsLeftSupportLineThrough K x ℓ) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun
    _ ↦ ⊥) := by rfl
/-- The right support line $\ell_2$ to `K` passing through `x`. -/
noncomputable def rightSupportLine (K : Set Plane) (x : Plane) : AffineSubspace ℝ Plane := @dite
  _ (∃ ℓ, IsRightSupportLineThrough K x ℓ) (Classical.propDecidable _) (fun h ↦ Classical.choose
  h) (fun _ ↦ ⊥)
/-- Definitional expansion of `rightSupportLine`. -/
theorem rightSupportLine_def (K : Set Plane) (x : Plane) : rightSupportLine K x = @dite _ (∃ ℓ,
    IsRightSupportLineThrough K x ℓ) (Classical.propDecidable _) (fun h ↦ Classical.choose h)
    (fun _ ↦ ⊥) := by rfl
section SupportAPI
variable (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo : x ∉ K)
include hKc hKv hKne hxo
private lemma existsUnique_signedSupportLine (σ : ℝ) (hσ : σ ≠ 0) : ∃! ℓ : AffineSubspace ℝ Plane,
    Module.finrank ℝ ℓ.direction = 1 ∧ x ∈ ℓ ∧ (K ∩ (ℓ : Set Plane)).Nonempty ∧ ∀ q ∈ K ∩ (ℓ :
    Set Plane), ∀ z ∈ K, 0 ≤ σ * areaForm (x - q) (z - q) := by
  obtain ⟨f, u, hfx, hfK⟩ := geometric_hahn_banach_point_closed hKv hKc.isClosed hxo
  let u₀ : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hu₀_pos : ∀ z ∈ K, 0 < inner ℝ u₀ (z - x) := fun z hz ↦ by
    rw [inner_sub_right, ← show f z = inner ℝ u₀ z by simp [u₀],
      ← show f x = inner ℝ u₀ x by simp [u₀]]; linarith [hfK z hz]
  have hu₀_sq : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
    rcases hKne with ⟨z₀, hz₀⟩; have h := hu₀_pos z₀ hz₀; rw [h0, inner_zero_left] at h; linarith)
  let g : Plane → ℝ := fun z ↦ σ * (areaForm u₀ (z - x) / inner ℝ u₀ (z - x))
  obtain ⟨q₀, hq₀K, hq₀_max⟩ := hKc.exists_isMaxOn hKne (continuousOn_const.mul (ContinuousOn.div
    ((areaForm u₀).continuous_of_finiteDimensional.comp (continuous_id.sub
    continuous_const)).continuousOn (continuous_const.inner (continuous_id.sub
    continuous_const)).continuousOn fun z hz ↦ (hu₀_pos z hz).ne'))
  have hxq₀ : x ≠ q₀ := fun h ↦ hxo (h ▸ hq₀K)
  have hxw : ∀ w z : Plane, areaForm (x - w) (z - w) = -areaForm (w - x) (z - x) := fun w z ↦ by
    rw [show z - w = (z - x) - (w - x) by abel, show x - w = -(w - x) by abel, map_neg,
      LinearMap.neg_apply, map_sub, stdPlaneOrientation.areaForm_apply_self, sub_zero]
  have hid_σ : ∀ w ∈ K, ∀ z ∈ K, ‖u₀‖ ^ 2 * (σ * areaForm (x - w) (z - w)) =
      inner ℝ u₀ (w - x) * inner ℝ u₀ (z - x) * (g w - g z) := fun w hw z hz ↦ by
    dsimp only [g]; rw [hxw w z, show ‖u₀‖ ^ 2 * (σ * -areaForm (w - x) (z - x))
      = -(σ * (‖u₀‖ ^ 2 * areaForm (w - x) (z - x))) by ring,
      areaForm_lagrange u₀ (w - x) (z - x)]
    field_simp [(hu₀_pos w hw).ne', (hu₀_pos z hz).ne']; ring
  have hzero : ∀ w ∈ K, ∀ z ∈ K, areaForm (w - x) (z - x) = 0 ↔ g w = g z := fun w hw z hz ↦ by
    have h := hid_σ w hw z hz; rw [hxw w z] at h
    exact ⟨fun h0 ↦ by rw [h0, neg_zero, mul_zero, mul_zero] at h; linarith
        [(mul_eq_zero.mp h.symm).resolve_left (mul_pos (hu₀_pos w hw) (hu₀_pos z hz)).ne'],
      fun hg ↦ by rw [hg, sub_self, mul_zero] at h; linarith
        [(mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hu₀_sq.ne')).resolve_left hσ]⟩
  refine ⟨line[ℝ, x, q₀], ⟨finrank_direction_line hxq₀, left_mem_affineSpan_pair ℝ x q₀, ⟨q₀,
    hq₀K, right_mem_affineSpan_pair ℝ x q₀⟩, fun q ⟨hqK, hqℓ⟩ z hzK ↦ ?_⟩, fun ℓ ⟨hfr, hxℓ, ⟨q,
    hqK, hqℓ⟩, hsup⟩ ↦ ?_⟩
  · refine nonneg_of_mul_nonneg_right ?_ hu₀_sq
    rw [hid_σ q hqK z hzK, ((hzero q₀ hq₀K q hqK).mp ((mem_line_iff_areaForm_eq_zero hxq₀).mp
      hqℓ)).symm]; exact mul_nonneg (mul_pos (hu₀_pos q hqK) (hu₀_pos z hzK)).le (sub_nonneg.mpr
      (hq₀_max hzK))
  · have hnn := mul_nonneg hu₀_sq.le (hsup q ⟨hqK, hqℓ⟩ q₀ hq₀K); rw [hid_σ q hqK q₀ hq₀K] at hnn
    have hge := nonneg_of_mul_nonneg_right hnn (mul_pos (hu₀_pos q hqK) (hu₀_pos q₀ hq₀K))
    exact (eq_line_of_finrank_one hfr hxℓ hqℓ (fun h ↦ hxo (h ▸ hqK))).trans
      (eq_line_of_finrank_one (finrank_direction_line hxq₀) (left_mem_affineSpan_pair ℝ x q₀)
        ((mem_line_iff_areaForm_eq_zero hxq₀).mpr ((hzero q₀ hq₀K q hqK).mpr
          (le_antisymm (by linarith) (hq₀_max hqK)))) (fun h ↦ hxo (h ▸ hqK))).symm
/-- Existence and uniqueness of the left support line $\ell_1$ through `x`. -/
theorem existsUnique_isLeftSupportLineThrough : ∃! ℓ, IsLeftSupportLineThrough K x ℓ := by
  simpa [isLeftSupportLineThrough_iff] using existsUnique_signedSupportLine hKc hKv hKne hxo 1
    one_ne_zero
/-- Existence and uniqueness of the right support line $\ell_2$ through `x`. -/
theorem existsUnique_isRightSupportLineThrough : ∃! ℓ, IsRightSupportLineThrough K x ℓ := by
  convert existsUnique_signedSupportLine hKc hKv hKne hxo (-1) (by norm_num) using 2
  rw [isRightSupportLineThrough_iff]; simp only [neg_one_mul, Left.nonneg_neg_iff]
/-- `leftSupportLine K x` satisfies `IsLeftSupportLineThrough K x`. -/
theorem leftSupportLine_spec : IsLeftSupportLineThrough K x (leftSupportLine K x) := by
  obtain ⟨ℓ₀, hℓ₀, -⟩ := existsUnique_isLeftSupportLineThrough hKc hKv hKne hxo; have hex : ∃ ℓ,
    IsLeftSupportLineThrough K x ℓ := ⟨ℓ₀, hℓ₀⟩; rw [leftSupportLine_def]; simp only [hex,
    ↓reduceDIte]; exact Classical.choose_spec hex
/-- Uniqueness characterization of `leftSupportLine K x`. -/
theorem eq_leftSupportLine_iff : ℓ = leftSupportLine K x ↔ IsLeftSupportLineThrough K x ℓ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isLeftSupportLineThrough hKc hKv hKne hxo; have hspec :=
    leftSupportLine_spec hKc hKv hKne hxo
  exact ⟨fun h ↦ h ▸ hspec, fun h ↦ (huniq ℓ h).trans (huniq _ hspec).symm⟩
/-- `rightSupportLine K x` satisfies `IsRightSupportLineThrough K x`. -/
theorem rightSupportLine_spec : IsRightSupportLineThrough K x (rightSupportLine K x) := by
  obtain ⟨ℓ₀, hℓ₀, -⟩ := existsUnique_isRightSupportLineThrough hKc hKv hKne hxo; have hex : ∃ ℓ,
    IsRightSupportLineThrough K x ℓ := ⟨ℓ₀, hℓ₀⟩; rw [rightSupportLine_def]; simp only [hex,
    ↓reduceDIte]; exact Classical.choose_spec hex
/-- Uniqueness characterization of `rightSupportLine K x`. -/
theorem eq_rightSupportLine_iff : ℓ = rightSupportLine K x ↔ IsRightSupportLineThrough K x ℓ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isRightSupportLineThrough hKc hKv hKne hxo; have hspec :=
    rightSupportLine_spec hKc hKv hKne hxo
  exact ⟨fun h ↦ h ▸ hspec, fun h ↦ (huniq ℓ h).trans (huniq _ hspec).symm⟩
/-- When `insert x K` is non-collinear, the left and right support lines through `x` differ. -/
theorem leftSupportLine_ne_rightSupportLine (hxnc : ¬ Collinear ℝ (insert x K)) :
    leftSupportLine K x ≠ rightSupportLine K x := fun heq ↦ by
  obtain ⟨-, -, ⟨q, hqK, hqℓ⟩, hl⟩ := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc
    hKv hKne hxo); have hr := (isRightSupportLineThrough_iff.mp (heq ▸ rightSupportLine_spec hKc
    hKv hKne hxo)).2.2.2
  have hxq : x ≠ q := fun h ↦ hxo (h ▸ hqK)
  refine hxnc ((collinear_iff_of_mem (mem_insert x K)).mpr ⟨q - x, fun z hz ↦ ?_⟩)
  rcases mem_insert_iff.mp hz with rfl | hzK; · exact ⟨0, by simp⟩
  have h0 : areaForm (q - x) (z - x) = 0 := by
    have h := le_antisymm (hr q ⟨hqK, hqℓ⟩ z hzK) (hl q ⟨hqK, hqℓ⟩ z hzK)
    rwa [show z - q = (z - x) - (q - x) by abel, show x - q = -(q - x) by abel, map_neg,
      LinearMap.neg_apply, map_sub, stdPlaneOrientation.areaForm_apply_self, sub_zero,
      neg_eq_zero] at h
  exact ⟨inner ℝ (q - x) (z - x) / ‖q - x‖ ^ 2, by
    rw [vadd_eq_add, ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hxq.symm) h0, sub_add_cancel]⟩
/-- The left and right support lines through `x` intersect solely at `{x}`. -/
theorem leftSupportLine_inter_rightSupportLine_eq_singleton (hxnc : ¬ Collinear ℝ (insert x K)) :
    (leftSupportLine K x : Set Plane) ∩ (rightSupportLine K x : Set Plane) = {x} :=
  let hl := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
  let hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
  inter_eq_singleton_of_ne hl.1 hr.1 hl.2.1 hr.2.1
    (leftSupportLine_ne_rightSupportLine hKc hKv hKne hxo hxnc)
end SupportAPI

/-! ### Section 2: Clockwise Boundary Extensions and One-Step Non-Singularity -/
/-- `x` lies on the clockwise extension of a boundary segment `segment ℝ a b ⊆ frontier K`. -/
def LiesOnClockwiseBoundaryExtension (K : Set Plane) (x : Plane) : Prop :=
  ∃ a ∈ frontier K, ∃ b ∈ frontier K, segment ℝ a b ⊆ frontier K ∧
    (∀ z ∈ K, 0 ≤ areaForm (b - a) (z - a)) ∧ Sbtw ℝ b a x
/-- Definitional expansion of `LiesOnClockwiseBoundaryExtension`. -/
theorem liesOnClockwiseBoundaryExtension_def (K : Set Plane) (x : Plane) :
    LiesOnClockwiseBoundaryExtension K x = (∃ a ∈ frontier K, ∃ b ∈ frontier K, segment ℝ a b ⊆
    frontier K ∧ (∀ z ∈ K, 0 ≤ areaForm (b - a) (z - a)) ∧ Sbtw ℝ b a x) := by rfl
/-- Characterization of `LiesOnClockwiseBoundaryExtension`. -/
@[simp] theorem liesOnClockwiseBoundaryExtension_iff : LiesOnClockwiseBoundaryExtension K x ↔ ∃ a
    ∈ frontier K, ∃ b ∈ frontier K, segment ℝ a b ⊆ frontier K ∧ (∀ z ∈ K, 0 ≤ areaForm (b - a)
    (z - a)) ∧ Sbtw ℝ b a x := by rfl
/-- `x` is one-step non-singular for the outer length billiard map about `K`. -/
def IsOneStepNonsingular (K : Set Plane) (x : Plane) : Prop := x ∉ K ∧ ¬ Collinear ℝ (insert x K)
  ∧ ¬ LiesOnClockwiseBoundaryExtension K x
/-- Definitional expansion of `IsOneStepNonsingular`. -/
theorem isOneStepNonsingular_def (K : Set Plane) (x : Plane) : IsOneStepNonsingular K x = (x ∉ K
    ∧ ¬ Collinear ℝ (insert x K) ∧ ¬ LiesOnClockwiseBoundaryExtension K x) := by rfl
/-- Characterization of `IsOneStepNonsingular`. -/
@[simp] theorem isOneStepNonsingular_iff : IsOneStepNonsingular K x ↔ x ∉ K ∧ ¬ Collinear ℝ
    (insert x K) ∧ ¬ LiesOnClockwiseBoundaryExtension K x := by rfl
/-- Any one-step non-singular point `x` lies outside `K`. -/
theorem IsOneStepNonsingular.notMem (h : IsOneStepNonsingular K x) : x ∉ K := h.1
/-- For any one-step non-singular point `x`, `insert x K` is non-collinear. -/
theorem IsOneStepNonsingular.not_collinear (h : IsOneStepNonsingular K x) :
    ¬ Collinear ℝ (insert x K) := h.2.1
/-- No one-step non-singular point lies on a clockwise boundary extension of `K`. -/
theorem IsOneStepNonsingular.not_liesOnClockwiseBoundaryExtension (h : IsOneStepNonsingular K x) :
    ¬ LiesOnClockwiseBoundaryExtension K x := h.2.2
/-- Any set `K ⊆ ℝ²` with nonempty interior is automatically non-collinear after inserting `x`. -/
theorem not_collinear_insert_of_interior_nonempty (hK_int : (interior K).Nonempty) (x : Plane) :
    ¬ Collinear ℝ (insert x K) := fun hcol ↦ by
  rcases hK_int with ⟨p₀, hp₀⟩; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hp₀)
  have hsub : Metric.ball p₀ r ⊆ insert x K := hball.trans (subset_insert x K)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hspan_top : Submodule.span ℝ (range b) ≤ vectorSpan ℝ (insert x K) :=
    Submodule.span_le.mpr fun _ ⟨i, e⟩ ↦
      e ▸ (Submodule.smul_mem_iff _ (by linarith : r / 2 ≠ 0)).mp
      (by have hq : p₀ + (r / 2) • b i ∈ insert x K := hsub (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, b.orthonormal.1 i,
              mul_one, Real.norm_of_nonneg (by linarith)]; linarith)
          simpa using vsub_mem_vectorSpan ℝ hq (hsub (Metric.mem_ball_self hr)))
  have hfr := collinear_iff_finrank_le_one.mp hcol
  rw [show vectorSpan ℝ (insert x K) = ⊤ from top_unique (b.toBasis.span_eq ▸ hspan_top),
    finrank_top, finrank_euclideanSpace_fin] at hfr; omega
/-- When `(interior K).Nonempty`, `IsOneStepNonsingular K x` drops the collinearity conjunct. -/
theorem isOneStepNonsingular_iff_of_interior_nonempty (hK_int : (interior K).Nonempty) :
    IsOneStepNonsingular K x ↔ x ∉ K ∧ ¬ LiesOnClockwiseBoundaryExtension K x := by
  rw [isOneStepNonsingular_iff]; exact ⟨fun ⟨hx, _, hcw⟩ ↦ ⟨hx, hcw⟩, fun ⟨hx, hcw⟩ ↦ ⟨hx,
    not_collinear_insert_of_interior_nonempty hK_int x, hcw⟩⟩
private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) : ∃ θ ∈ Ioo (0 : ℝ) 1, c - b =
    -((1 - θ) / θ) • (a - b) ∧ a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_, ?_⟩ <;>
    (ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢)
  · field_simp [h0.ne']; linear_combination hi
  · field_simp [(sub_pos.mpr h1).ne']; linear_combination hi
private lemma cw_ext_of_sbtw_on_rightSupport (hKv : Convex ℝ K) {a b : Plane} (haK : a ∈ K) (hbK
    : b ∈ K) (hsbtw : Sbtw ℝ b a x) (hright : ∀ z ∈ K, areaForm (x - a) (z - a) ≤ 0) :
    LiesOnClockwiseBoundaryExtension K x := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hxa_vec, -⟩ := sbtw_sub_eq_smul hsbtw
  have horient : ∀ z ∈ K, 0 ≤ areaForm (b - a) (z - a) := fun z hzK ↦ by
    have h := hright z hzK; rw [hxa_vec, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsbtw.left_ne)
  have hseg_fr : segment ℝ a b ⊆ frontier K := fun w hw ↦
    ⟨subset_closure (hKv.segment_subset haK hbK hw), fun hw_int ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw_int)
      rcases hw with ⟨α, β, _, _, hαβ, rfl⟩
      have hw_sub : (α • a + β • b) - a = β • (b - a) := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
          linear_combination (a i) * hαβ
      let δ := r / (2 * ‖b - a‖); let z := (α • a + β • b) - δ • perpVec (b - a)
      have hzK : z ∈ K := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_perpVec,
          Real.norm_of_nonneg (div_nonneg hr.le (by positivity)), div_mul_eq_mul_div,
          mul_div_mul_right _ _ hba_pos.ne']; linarith)
      have hz_area := horient z hzK
      rw [show z - a = β • (b - a) - δ • perpVec (b - a) by
          rw [← hw_sub]; exact sub_right_comm ..,
        map_sub, map_smul, Orientation.areaForm_apply_self, smul_zero, zero_sub, map_smul,
        smul_eq_mul, ← inner_perpVec_left, real_inner_self_eq_norm_sq, norm_perpVec,
        show δ * ‖b - a‖ ^ 2 = (r / 2) * ‖b - a‖ by
          dsimp [δ]; field_simp [hba_pos.ne']] at hz_area
      nlinarith⟩
  exact ⟨a, hseg_fr (left_mem_segment ℝ a b), b, hseg_fr (right_mem_segment ℝ a b), hseg_fr,
    horient, hsbtw⟩
/-- One-step non-singularity iff `x ∉ K`, non-collinearity, and unique right touch point. -/
theorem isOneStepNonsingular_iff_existsUnique_rightSupportLine (hKc : IsCompact K) (hKv : Convex
    ℝ K) (hKne : K.Nonempty) : IsOneStepNonsingular K x ↔ x ∉ K ∧ ¬ Collinear ℝ (insert x K) ∧ ∃!
    p, p ∈ K ∩ (rightSupportLine K x : Set Plane) := by
  rw [isOneStepNonsingular_iff]
  refine and_congr_right fun hxo ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨hfr, hxℓ, ⟨p₀, hp₀K, hp₀ℓ⟩, hright⟩ := isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec hKc hKv hKne hxo)
  refine ⟨fun hnot_cw ↦ ⟨p₀, ⟨hp₀K, hp₀ℓ⟩, fun p₁ ⟨hp₁K, hp₁ℓ⟩ ↦ by_contra fun hp₁_ne ↦ ?_⟩, ?_⟩
  · have hstep : ∀ {a b : Plane}, a ∈ K ∩ (rightSupportLine K x : Set Plane) →
        b ∈ K ∩ (rightSupportLine K x : Set Plane) →
        (∃ t ∈ Ioo (0 : ℝ) 1, b - x = t • (a - x)) → False :=
      fun {a b} ha hb ⟨t, ⟨ht0, ht1⟩, hbx⟩ ↦ hnot_cw
        (cw_ext_of_sbtw_on_rightSupport hKv hb.1 ha.1
          ((show AffineMap.lineMap a x (1 - t) = b by
            rw [AffineMap.lineMap_apply_module', ← sub_add_cancel b x, hbx]; ext i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring) ▸
            sbtw_lineMap_iff.mpr ⟨fun e ↦ hxo (e.symm ▸ ha.1), ⟨by linarith, by linarith⟩⟩)
          (hright b hb))
    obtain ⟨t, ht_pos, ht_sub⟩ := exists_pos_smul_of_mem_line hKv hxo hfr hxℓ hp₀K hp₀ℓ hp₁K hp₁ℓ
    rcases lt_or_gt_of_ne (fun ht1 : t = 1 ↦
        hp₁_ne (sub_left_inj.mp (by rw [ht_sub, ht1, one_smul]))) with h | h
    · exact hstep ⟨hp₀K, hp₀ℓ⟩ ⟨hp₁K, hp₁ℓ⟩ ⟨t, ⟨ht_pos, h⟩, ht_sub⟩
    · exact hstep ⟨hp₁K, hp₁ℓ⟩ ⟨hp₀K, hp₀ℓ⟩ ⟨t⁻¹, ⟨inv_pos.mpr ht_pos, inv_lt_one_of_one_lt₀ h⟩,
        by rw [ht_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]⟩
  · rintro ⟨_, -, hp_uniq⟩ ⟨a, ha_fr, b, hb_fr, -, horient, hsbtw⟩
    have haK : a ∈ K := hKc.isClosed.closure_eq ▸ ha_fr.1
    have hxa : x ≠ a := hsbtw.ne_right.symm
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hxa_eq, hba_eq⟩ := sbtw_sub_eq_smul hsbtw
    have hℓ_eq : line[ℝ, x, a] = rightSupportLine K x :=
      (eq_rightSupportLine_iff hKc hKv hKne hxo).mpr ⟨finrank_direction_line hxa,
        left_mem_affineSpan_pair ℝ x a, ⟨a, haK, right_mem_affineSpan_pair ℝ x a⟩,
        fun q ⟨hqK, hqℓ⟩ z hzK ↦ by
          obtain ⟨s, hs_pos, hq_sub⟩ := exists_pos_smul_of_mem_line hKv hxo
            (finrank_direction_line hxa) (left_mem_affineSpan_pair ℝ x a) haK
            (right_mem_affineSpan_pair ℝ x a) hqK hqℓ
          rw [show x - q = s • (x - a) by rw [← neg_sub, hq_sub, ← smul_neg, neg_sub],
            show z - q = (z - a) + (s - 1) • (x - a) by
              rw [show z - q = (z - a) - ((q - x) - (a - x)) by abel, hq_sub]; ext i
              simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
            map_add, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
            Orientation.areaForm_apply_self, smul_zero, smul_zero, add_zero, hxa_eq,
            map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
          nlinarith [mul_pos hs_pos (div_pos (sub_pos.mpr hθ1) hθ0), horient z hzK]⟩
    exact hsbtw.left_ne ((hp_uniq b ⟨hKc.isClosed.closure_eq ▸ hb_fr.1, hℓ_eq ▸
      (mem_line_iff_areaForm_eq_zero hxa).mpr (by
        rw [show b - x = (b - a) + (a - x) by abel, hba_eq, map_add, map_smul,
          Orientation.areaForm_apply_self, smul_zero, add_zero])⟩).trans
      (hp_uniq a ⟨haK, hℓ_eq ▸ right_mem_affineSpan_pair ℝ x a⟩).symm)
/-- The unique right touch point $p \in K \cap \ell_2$ when `x` is one-step non-singular. -/
noncomputable def rightTouchPoint (K : Set Plane) (x : Plane) : Plane := @dite _ (K ∩
  (rightSupportLine K x : Set Plane)).Nonempty (Classical.propDecidable _) (fun h ↦
  Classical.choose h) (fun _ ↦ x)
/-- Definitional expansion of `rightTouchPoint`. -/
theorem rightTouchPoint_def (K : Set Plane) (x : Plane) : rightTouchPoint K x = @dite _ (K ∩
    (rightSupportLine K x : Set Plane)).Nonempty (Classical.propDecidable _) (fun h ↦
    Classical.choose h) (fun _ ↦ x) := by rfl
private lemma rightTouchPoint_mem_inter (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty)
    (hxo : x ∉ K) : rightTouchPoint K x ∈ K ∩ (rightSupportLine K x : Set Plane) := by
  have hne := (isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)).2.2.1
  rw [rightTouchPoint_def]; simp only [hne, ↓reduceDIte]; exact Classical.choose_spec hne
/-- `rightTouchPoint K x` belongs to `K`. -/
theorem rightTouchPoint_mem_K (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo :
    x ∉ K) : rightTouchPoint K x ∈ K := (rightTouchPoint_mem_inter hKc hKv hKne hxo).1
/-- `rightTouchPoint K x` belongs to `rightSupportLine K x`. -/
theorem rightTouchPoint_mem_rightSupportLine (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne :
    K.Nonempty) (hxo : x ∉ K) : rightTouchPoint K x ∈ rightSupportLine K x :=
  (rightTouchPoint_mem_inter hKc hKv hKne hxo).2
/-- Uniqueness of `rightTouchPoint K x` as the intersection of `K` and `rightSupportLine K x`. -/
theorem eq_rightTouchPoint_of_mem (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hx :
    IsOneStepNonsingular K x) {q : Plane} (hq : q ∈ K ∩ (rightSupportLine K x : Set Plane)) :
    q = rightTouchPoint K x := by
  obtain ⟨_, _, _, _, hu⟩ := (isOneStepNonsingular_iff_existsUnique_rightSupportLine hKc hKv
    hKne).mp hx; exact (hu q hq).trans (hu _ (rightTouchPoint_mem_inter hKc hKv hKne hx.1)).symm
/-- `rightTouchPoint K x` is distinct from the exterior point `x`. -/
theorem rightTouchPoint_ne_self (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo :
    x ∉ K) : rightTouchPoint K x ≠ x := fun h ↦ hxo (h ▸ rightTouchPoint_mem_K hKc hKv hKne hxo)
end SupportLines

end Papers.arxiv_2510_11869

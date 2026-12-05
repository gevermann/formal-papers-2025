module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Choquet Chapeaux, Extremal Rays, and Well-Capped Cones

This module develops the convex-geometric theory of extremal rays, Choquet chapeaux (caps), and
well-capped pointed cones in locally convex real topological vector spaces, establishing
permanence under closed subcones, salience of well-capped cones, Choquet's extreme-point lemma
for chapeaux, and the Krein–Milman representation of closed well-capped cones.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

- `PointedCone.IsExtremeRay`, `PointedCone.isExtremeRay_def`, `PointedCone.isExtremeRay_iff`,
  `PointedCone.IsExtremeRay.mem`, `PointedCone.IsExtremeRay.ne_zero`,
  `PointedCone.IsExtremeRay.eq_smul_of_add_eq`, `PointedCone.not_isExtremeRay_zero`,
  `PointedCone.IsExtremeRay.smul`, `PointedCone.isExtremeRay_smul_iff`.
- `PointedCone.IsChapeau`, `PointedCone.isChapeau_def`, `PointedCone.isChapeau_iff`,
  `PointedCone.IsChapeau.subset`, `PointedCone.IsChapeau.isCompact`,
  `PointedCone.IsChapeau.convex`, `PointedCone.IsChapeau.convex_sdiff`,
  `PointedCone.IsChapeau.inter_of_le_isClosed`, `PointedCone.isChapeau_singleton_zero`.
- `PointedCone.IsWellCapped`, `PointedCone.isWellCapped_def`, `PointedCone.isWellCapped_iff`,
  `PointedCone.IsWellCapped.of_le_isClosed`.
- `PointedCone.IsChapeau.zero_mem`, `PointedCone.IsWellCapped.eq_zero_of_neg_mem`,
  `PointedCone.IsChapeau.isExtremeRay_of_mem_extremePoints`,
  `PointedCone.IsWellCapped.closure_convexHull_extremeRays`,
  `PointedCone.IsWellCapped.exists_isExtremeRay`.

## Source correspondence

Corresponds to `eigenform_final.tex` (`arXiv:2512.10646v5`,
Section 2, lines 326–334, 439, and 462): Choquet chapeaux, well-capped cones, permanence under
closed subcones, Choquet's extreme-point ray lemma, and the Krein–Milman theorem for well-capped
cones.
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Filter Set
open scoped Topology

namespace PointedCone

/-! ### Extremal rays of pointed cones -/

section ExtremeRay

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A nonzero vector `x ∈ C` spans an *extremal ray* of a pointed cone `C` if every decomposition
`y + z = x` with `y, z ∈ C` places both `y` and `z` on the nonnegative ray `ℝ≥0 • x`. -/
def IsExtremeRay (C : _root_.PointedCone ℝ E) (x : E) : Prop :=
  x ∈ C ∧ x ≠ 0 ∧ ∀ ⦃y z : E⦄, y ∈ C → z ∈ C → y + z = x →
    (∃ a : ℝ, 0 ≤ a ∧ y = a • x) ∧ (∃ b : ℝ, 0 ≤ b ∧ z = b • x)

/-- Definitional unfolding of `PointedCone.IsExtremeRay`. -/
lemma isExtremeRay_def (C : _root_.PointedCone ℝ E) (x : E) :
    IsExtremeRay C x = (x ∈ C ∧ x ≠ 0 ∧ ∀ ⦃y z : E⦄, y ∈ C → z ∈ C → y + z = x →
      (∃ a : ℝ, 0 ≤ a ∧ y = a • x) ∧ (∃ b : ℝ, 0 ≤ b ∧ z = b • x)) :=
  rfl

@[simp, grind =]
lemma isExtremeRay_iff {C : _root_.PointedCone ℝ E} {x : E} :
    IsExtremeRay C x ↔ x ∈ C ∧ x ≠ 0 ∧ ∀ ⦃y z : E⦄, y ∈ C → z ∈ C → y + z = x →
      (∃ a : ℝ, 0 ≤ a ∧ y = a • x) ∧ (∃ b : ℝ, 0 ≤ b ∧ z = b • x) :=
  Iff.rfl

/-- An extremal ray generator belongs to the cone. -/
theorem IsExtremeRay.mem {C : _root_.PointedCone ℝ E} {x : E} (hx : IsExtremeRay C x) :
    x ∈ C :=
  hx.1

/-- An extremal ray generator is nonzero. -/
theorem IsExtremeRay.ne_zero {C : _root_.PointedCone ℝ E} {x : E} (hx : IsExtremeRay C x) :
    x ≠ 0 :=
  hx.2.1

/-- Decomposition property along an extremal ray: if `y + z = x` in `C`, both summands are
nonnegative scalar multiples of `x`. -/
theorem IsExtremeRay.eq_smul_of_add_eq {C : _root_.PointedCone ℝ E} {x y z : E}
    (hx : IsExtremeRay C x) (hy : y ∈ C) (hz : z ∈ C) (hsum : y + z = x) :
    (∃ a : ℝ, 0 ≤ a ∧ y = a • x) ∧ (∃ b : ℝ, 0 ≤ b ∧ z = b • x) :=
  hx.2.2 hy hz hsum

theorem not_isExtremeRay_zero (C : _root_.PointedCone ℝ E) : ¬ IsExtremeRay C 0 :=
  fun h ↦ h.ne_zero rfl

/-- Extremal rays are invariant under scaling by strictly positive real numbers. -/
theorem IsExtremeRay.smul {C : _root_.PointedCone ℝ E} {x : E} (hx : IsExtremeRay C x)
    {c : ℝ} (hc : 0 < c) : IsExtremeRay C (c • x) := by
  refine ⟨C.smul_mem hc.le hx.mem, smul_ne_zero hc.ne' hx.ne_zero, fun y z hy hz hsum ↦ ?_⟩
  have hsum' : c⁻¹ • y + c⁻¹ • z = x := by
    rw [← smul_add, hsum, inv_smul_smul₀ hc.ne']
  obtain ⟨⟨a, ha, hy'⟩, ⟨b, hb, hz'⟩⟩ :=
    hx.eq_smul_of_add_eq (C.smul_mem (inv_nonneg.mpr hc.le) hy)
      (C.smul_mem (inv_nonneg.mpr hc.le) hz) hsum'
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · calc
      y = c • (c⁻¹ • y) := (smul_inv_smul₀ hc.ne' y).symm
      _ = c • (a • x) := by rw [hy']
      _ = a • (c • x) := smul_comm c a x
  · calc
      z = c • (c⁻¹ • z) := (smul_inv_smul₀ hc.ne' z).symm
      _ = c • (b • x) := by rw [hz']
      _ = b • (c • x) := smul_comm c b x

/-- For `c > 0`, `c • x` spans an extremal ray of `C` if and only if `x` does. -/
theorem isExtremeRay_smul_iff {C : _root_.PointedCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) :
    IsExtremeRay C (c • x) ↔ IsExtremeRay C x :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc.ne'] using h.smul (inv_pos.mpr hc),
    fun h ↦ h.smul hc⟩

end ExtremeRay

/-! ### Choquet chapeaux and well-capped cones -/

section Chapeau

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `B ⊆ C` is a *chapeau* (Choquet cap) of a pointed cone `C` if `B` is compact and
convex and its complement `(C : Set E) \ B` in `C` is also convex. -/
def IsChapeau (C : _root_.PointedCone ℝ E) (B : Set E) : Prop :=
  B ⊆ (C : Set E) ∧ IsCompact B ∧ Convex ℝ B ∧ Convex ℝ ((C : Set E) \ B)

/-- Definitional unfolding of `PointedCone.IsChapeau`. -/
lemma isChapeau_def (C : _root_.PointedCone ℝ E) (B : Set E) :
    IsChapeau C B = (B ⊆ (C : Set E) ∧ IsCompact B ∧ Convex ℝ B ∧ Convex ℝ ((C : Set E) \ B)) :=
  rfl

@[simp, grind =]
lemma isChapeau_iff {C : _root_.PointedCone ℝ E} {B : Set E} :
    IsChapeau C B ↔ B ⊆ (C : Set E) ∧ IsCompact B ∧ Convex ℝ B ∧ Convex ℝ ((C : Set E) \ B) :=
  Iff.rfl

/-- Every chapeau of `C` is contained in `C`. -/
theorem IsChapeau.subset {C : _root_.PointedCone ℝ E} {B : Set E} (hB : IsChapeau C B) :
    B ⊆ (C : Set E) :=
  hB.1

/-- Every chapeau of `C` is compact. -/
theorem IsChapeau.isCompact {C : _root_.PointedCone ℝ E} {B : Set E} (hB : IsChapeau C B) :
    IsCompact B :=
  hB.2.1

/-- Every chapeau of `C` is convex. -/
theorem IsChapeau.convex {C : _root_.PointedCone ℝ E} {B : Set E} (hB : IsChapeau C B) :
    Convex ℝ B :=
  hB.2.2.1

/-- The complement `(C : Set E) \ B` of a chapeau `B` in `C` is convex. -/
theorem IsChapeau.convex_sdiff {C : _root_.PointedCone ℝ E} {B : Set E} (hB : IsChapeau C B) :
    Convex ℝ ((C : Set E) \ B) :=
  hB.2.2.2

/-- Intersecting a chapeau of `C` with a closed subcone `C₁ ≤ C` yields a chapeau of `C₁`. -/
theorem IsChapeau.inter_of_le_isClosed {C C₁ : _root_.PointedCone ℝ E} {B : Set E}
    (hB : IsChapeau C B) (hle : C₁ ≤ C) (hcl : IsClosed (C₁ : Set E)) :
    IsChapeau C₁ (B ∩ (C₁ : Set E)) := by
  refine ⟨inter_subset_right, hB.isCompact.inter_right hcl, hB.convex.inter C₁.convex, ?_⟩
  have hsdiff : (C₁ : Set E) \ (B ∩ (C₁ : Set E)) = (C₁ : Set E) ∩ ((C : Set E) \ B) := by
    ext y
    exact ⟨fun ⟨hy₁, hyB⟩ ↦ ⟨hy₁, hle hy₁, fun h ↦ hyB ⟨h, hy₁⟩⟩,
      fun ⟨hy₁, _, hyB⟩ ↦ ⟨hy₁, fun h ↦ hyB h.1⟩⟩
  rw [hsdiff]
  exact C₁.convex.inter hB.convex_sdiff

/-- In a salient pointed cone (one containing no nonzero opposite pairs), `{0}` is a chapeau. -/
theorem isChapeau_singleton_zero {C : _root_.PointedCone ℝ E}
    (hsal : ∀ x ∈ C, -x ∈ C → x = 0) :
    IsChapeau C {(0 : E)} := by
  refine ⟨singleton_subset_iff.mpr C.zero_mem, isCompact_singleton, convex_singleton 0, ?_⟩
  intro x ⟨hxC, hx0⟩ y ⟨hyC, hy0⟩ a b ha hb hab
  refine ⟨C.convex hxC hyC ha hb hab, ?_⟩
  rw [mem_singleton_iff] at hx0 hy0 ⊢
  intro hsum
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simp only [zero_smul, one_smul, zero_add] at hsum
    exact hy0 hsum
  · have hneg : -x ∈ C := by
      have heq : -x = (b / a) • y := by
        calc
          -x = a⁻¹ • (-(a • x)) := by rw [smul_neg, inv_smul_smul₀ ha_pos.ne']
          _ = a⁻¹ • (b • y) := by
            congr 1
            exact neg_eq_of_add_eq_zero_right hsum
          _ = (b / a) • y := by rw [div_eq_inv_mul, mul_smul]
      rw [heq]
      exact C.smul_mem (div_nonneg hb ha_pos.le) hyC
    exact hx0 (hsal x hxC hneg)

/-- A pointed cone `C` is *well-capped* (bien coiffé) if every element of `C` belongs to some
chapeau of `C`. -/
def IsWellCapped (C : _root_.PointedCone ℝ E) : Prop :=
  ∀ x ∈ C, ∃ B : Set E, IsChapeau C B ∧ x ∈ B

/-- Definitional unfolding of `PointedCone.IsWellCapped`. -/
lemma isWellCapped_def (C : _root_.PointedCone ℝ E) :
    IsWellCapped C = ∀ x ∈ C, ∃ B : Set E, IsChapeau C B ∧ x ∈ B :=
  rfl

@[simp, grind =]
lemma isWellCapped_iff {C : _root_.PointedCone ℝ E} :
    IsWellCapped C ↔ ∀ x ∈ C, ∃ B : Set E, IsChapeau C B ∧ x ∈ B :=
  Iff.rfl

/-- Every closed subcone of a well-capped pointed cone is well-capped. -/
theorem IsWellCapped.of_le_isClosed {C C₁ : _root_.PointedCone ℝ E}
    (hC : IsWellCapped C) (hle : C₁ ≤ C) (hcl : IsClosed (C₁ : Set E)) :
    IsWellCapped C₁ := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := hC x (hle hx)
  exact ⟨B ∩ (C₁ : Set E), hB.inter_of_le_isClosed hle hcl, hxB, hx⟩

private lemma chapeau_ray_sup_pos_of_add_mem {C : _root_.PointedCone ℝ E} {B : Set E}
    (hB : IsChapeau C B) {x y z : E} (hxB : x ∈ B) (hyC : y ∈ C) (hzC : z ∈ C) (hsum : y + z = x)
    {αy αz : ℝ} (hαy0 : 0 ≤ αy) (hαz0 : 0 ≤ αz)
    (hαy_iff : ∀ t : ℝ, 0 ≤ t → (t • y ∈ B ↔ t ≤ αy))
    (hαz_iff : ∀ t : ℝ, 0 ≤ t → (t • z ∈ B ↔ t ≤ αz)) :
    0 < αy := by
  rcases eq_or_lt_of_le hαy0 with rfl | hpos
  · exfalso
    let θ : ℝ := (αz + 2)⁻¹
    have hden : 2 ≤ αz + 2 := by linarith
    have hθ_pos : 0 < θ := inv_pos.mpr (by linarith)
    have hθ_lt : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hy_out : (1 - θ)⁻¹ • y ∈ (C : Set E) \ B := by
      refine ⟨C.smul_mem (inv_nonneg.mpr h1θ_pos.le) hyC, fun hmem ↦ ?_⟩
      have hle := (hαy_iff (1 - θ)⁻¹ (inv_nonneg.mpr h1θ_pos.le)).mp hmem
      linarith [inv_pos.mpr h1θ_pos]
    have hz_out : θ⁻¹ • z ∈ (C : Set E) \ B := by
      refine ⟨C.smul_mem (inv_nonneg.mpr hθ_pos.le) hzC, fun hmem ↦ ?_⟩
      have hle := (hαz_iff θ⁻¹ (inv_nonneg.mpr hθ_pos.le)).mp hmem
      have hθinv : θ⁻¹ = αz + 2 := inv_inv (αz + 2)
      linarith
    have hcomb := hB.convex_sdiff hy_out hz_out h1θ_pos.le hθ_pos.le (sub_add_cancel 1 θ)
    rw [smul_inv_smul₀ h1θ_pos.ne', smul_inv_smul₀ hθ_pos.ne', hsum] at hcomb
    exact hcomb.2 hxB
  · exact hpos

end Chapeau

/-! ### Chapeaux, Choquet's lemma, and Krein–Milman in Hausdorff locally convex spaces -/

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

private lemma exists_strongDual_pos_and_bddAbove_of_isCompact
    {K : Set E} (hK : IsCompact K) {w : E} (hw : w ≠ 0) :
    ∃ (l : StrongDual ℝ E) (M : ℝ), 0 < l w ∧ ∀ z ∈ K, l z ≤ M := by
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_point hw.symm
  rw [map_zero] at hl
  obtain ⟨M, hM⟩ := (hK.image l.continuous).bddAbove
  exact ⟨l, M, hl, fun z hz ↦ hM (mem_image_of_mem l hz)⟩

private lemma exists_gt_one_smul_notMem_of_isCompact
    {K : Set E} (hK : IsCompact K) {w : E} (hw : w ≠ 0) :
    ∃ r : ℝ, 1 < r ∧ r • w ∉ K := by
  obtain ⟨l, M, hlw, hM⟩ := exists_strongDual_pos_and_bddAbove_of_isCompact hK hw
  refine ⟨max 2 ((M + 1) / l w), by linarith [le_max_left 2 ((M + 1) / l w)], fun hmem ↦ ?_⟩
  have hle := hM _ hmem
  rw [map_smul, smul_eq_mul] at hle
  have hge : (M + 1) / l w ≤ max 2 ((M + 1) / l w) := le_max_right _ _
  have hgt : M + 1 ≤ max 2 ((M + 1) / l w) * l w := (div_le_iff₀ hlw).mp hge
  linarith

/-- Every nonempty chapeau of a pointed cone in a Hausdorff locally convex space contains `0`. -/
theorem IsChapeau.zero_mem {C : _root_.PointedCone ℝ E} {B : Set E}
    (hB : IsChapeau C B) (hne : B.Nonempty) : (0 : E) ∈ B := by
  by_contra h0B
  obtain ⟨x, hxB⟩ := hne
  have hx0 : x ≠ 0 := fun h ↦ h0B (h ▸ hxB)
  obtain ⟨r, hr1, hrB⟩ := exists_gt_one_smul_notMem_of_isCompact hB.isCompact hx0
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_mem : r • x ∈ (C : Set E) \ B :=
    ⟨C.smul_mem hr0.le (hB.subset hxB), hrB⟩
  have h0_mem : (0 : E) ∈ (C : Set E) \ B := ⟨C.zero_mem, h0B⟩
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hcomb := hB.convex_sdiff h0_mem hr_mem (sub_nonneg.mpr hinv_lt.le) (inv_nonneg.mpr hr0.le)
    (sub_add_cancel 1 r⁻¹)
  simp only [smul_zero, zero_add, inv_smul_smul₀ hr0.ne'] at hcomb
  exact hcomb.2 hxB

/-- Every well-capped pointed cone in a Hausdorff locally convex space is salient
(`C ∩ -C = {0}`). -/
theorem IsWellCapped.eq_zero_of_neg_mem {C : _root_.PointedCone ℝ E}
    (hC : IsWellCapped C) {x : E} (hx : x ∈ C) (hneg : -x ∈ C) : x = 0 := by
  by_contra hx0
  obtain ⟨B, hB, h0B⟩ := hC 0 C.zero_mem
  obtain ⟨r₁, hr₁, hr₁B⟩ := exists_gt_one_smul_notMem_of_isCompact hB.isCompact hx0
  obtain ⟨r₂, hr₂, hr₂B⟩ :=
    exists_gt_one_smul_notMem_of_isCompact hB.isCompact (neg_ne_zero.mpr hx0)
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  have hr₂0 : 0 < r₂ := zero_lt_one.trans hr₂
  have hsum_pos : 0 < r₁ + r₂ := add_pos hr₁0 hr₂0
  have h₁ : r₁ • x ∈ (C : Set E) \ B := ⟨C.smul_mem hr₁0.le hx, hr₁B⟩
  have h₂ : r₂ • (-x) ∈ (C : Set E) \ B := ⟨C.smul_mem hr₂0.le hneg, hr₂B⟩
  have hcomb := hB.convex_sdiff h₁ h₂ (div_nonneg hr₂0.le hsum_pos.le)
    (div_nonneg hr₁0.le hsum_pos.le) (by field_simp; ring)
  have hzero : (r₂ / (r₁ + r₂)) • (r₁ • x) + (r₁ / (r₁ + r₂)) • (r₂ • -x) = 0 := by
    rw [smul_neg, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul]
    have hnum : r₂ / (r₁ + r₂) * r₁ - r₁ / (r₁ + r₂) * r₂ = 0 := by ring
    rw [hnum, zero_smul]
  rw [hzero] at hcomb
  exact hcomb.2 h0B

private lemma exists_chapeau_ray_sup {C : _root_.PointedCone ℝ E} {B : Set E}
    (hB : IsChapeau C B) (h0B : (0 : E) ∈ B) {w : E} (hw : w ≠ 0) :
    ∃ α : ℝ, 0 ≤ α ∧ α • w ∈ B ∧ ∀ t : ℝ, 0 ≤ t → (t • w ∈ B ↔ t ≤ α) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • w ∈ B}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using h0B⟩
  obtain ⟨l, M, hlw, hM⟩ := exists_strongDual_pos_and_bddAbove_of_isCompact hB.isCompact hw
  have hbdd : BddAbove S := by
    refine ⟨M / l w, fun t ht ↦ (le_div_iff₀ hlw).mpr ?_⟩
    simpa [map_smul, smul_eq_mul] using hM (t • w) ht.2
  have hcl : IsClosed S := by
    have heq : S = Ici 0 ∩ (fun t : ℝ ↦ t • w) ⁻¹' B := rfl
    rw [heq]
    exact isClosed_Ici.inter (hB.isCompact.isClosed.preimage (by fun_prop))
  have hmem : sSup S ∈ S := hcl.csSup_mem ⟨0, h0S⟩ hbdd
  refine
    ⟨sSup S, hmem.1, hmem.2, fun t ht ↦ ⟨fun htB ↦ le_csSup hbdd ⟨ht, htB⟩, fun hle ↦ ?_⟩⟩
  rcases eq_or_lt_of_le hmem.1 with hsup0 | hsup_pos
  · have ht0 : t = 0 := le_antisymm (hle.trans_eq hsup0.symm) ht
    simpa [ht0] using h0B
  · have hconv := hB.convex h0B hmem.2
      (a := 1 - t / sSup S) (b := t / sSup S)
      (sub_nonneg.mpr ((div_le_one hsup_pos).mpr hle))
      (div_nonneg ht hsup_pos.le) (sub_add_cancel 1 _)
    simpa [smul_smul, div_mul_cancel₀ _ hsup_pos.ne'] using hconv

/-- Every nonzero extreme point of a chapeau of `C` spans an extremal ray of `C`. -/
theorem IsChapeau.isExtremeRay_of_mem_extremePoints {C : _root_.PointedCone ℝ E} {B : Set E}
    (hB : IsChapeau C B) {x : E} (hx : x ∈ B.extremePoints ℝ) (hx0 : x ≠ 0) :
    IsExtremeRay C x := by
  have hxB : x ∈ B := hx.1
  have hxC : x ∈ C := hB.subset hxB
  have h0B : (0 : E) ∈ B := hB.zero_mem ⟨x, hxB⟩
  refine ⟨hxC, hx0, fun y z hyC hzC hsum ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    rw [zero_add] at hsum
    exact ⟨⟨0, le_rfl, by simp⟩, ⟨1, zero_le_one, by simp [hsum]⟩⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [add_zero] at hsum
    exact ⟨⟨1, zero_le_one, by simp [hsum]⟩, ⟨0, le_rfl, by simp⟩⟩
  obtain ⟨αx, hαx0, hαxB, hαx_iff⟩ := exists_chapeau_ray_sup hB h0B hx0
  obtain ⟨αy, hαy0, hαyB, hαy_iff⟩ := exists_chapeau_ray_sup hB h0B hy0
  obtain ⟨αz, hαz0, hαzB, hαz_iff⟩ := exists_chapeau_ray_sup hB h0B hz0
  have hαx_eq : αx = 1 := by
    have h1le : 1 ≤ αx := (hαx_iff 1 zero_le_one).mp (by simpa using hxB)
    refine le_antisymm ?_ h1le
    by_contra! h1lt
    have hinv_pos : 0 < αx⁻¹ := inv_pos.mpr (zero_lt_one.trans h1lt)
    have hinv_lt : αx⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1lt
    have hseg : x ∈ openSegment ℝ (0 : E) (αx • x) :=
      ⟨1 - αx⁻¹, αx⁻¹, sub_pos.mpr hinv_lt, hinv_pos, sub_add_cancel 1 _,
        by simp [inv_smul_smul₀ (zero_lt_one.trans h1lt).ne']⟩
    exact hx0 (hx.2 h0B hαxB hseg).symm
  have hαy_pos : 0 < αy :=
    chapeau_ray_sup_pos_of_add_mem hB hxB hyC hzC hsum hαy0 hαz0 hαy_iff hαz_iff
  have hαz_pos : 0 < αz :=
    chapeau_ray_sup_pos_of_add_mem hB hxB hzC hyC (add_comm z y ▸ hsum) hαz0 hαy0 hαz_iff hαy_iff
  let a : ℝ := αy⁻¹
  let b : ℝ := αz⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hαy_pos
  have hb_pos : 0 < b := inv_pos.mpr hαz_pos
  have hay : a • (αy • y) = y := inv_smul_smul₀ hαy_pos.ne' y
  have hbz : b • (αz • z) = z := inv_smul_smul₀ hαz_pos.ne' z
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hab_eq : a + b = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hgt1
      let θ : ℝ := a / (a + b)
      have hθ_pos : 0 < θ := div_pos ha_pos hab_pos
      have h1θ_eq : 1 - θ = b / (a + b) := by
        dsimp [θ]
        field_simp
        ring
      have h1θ_pos : 0 < 1 - θ := h1θ_eq ▸ div_pos hb_pos hab_pos
      have hy_out : θ⁻¹ • y ∈ (C : Set E) \ B := by
        refine ⟨C.smul_mem (inv_nonneg.mpr hθ_pos.le) hyC, fun hmem ↦ ?_⟩
        have hle := (hαy_iff θ⁻¹ (inv_nonneg.mpr hθ_pos.le)).mp hmem
        have hθinv : θ⁻¹ = (a + b) * αy := by
          dsimp [θ, a]
          field_simp
        nlinarith
      have hz_out : (1 - θ)⁻¹ • z ∈ (C : Set E) \ B := by
        refine ⟨C.smul_mem (inv_nonneg.mpr h1θ_pos.le) hzC, fun hmem ↦ ?_⟩
        have hle := (hαz_iff (1 - θ)⁻¹ (inv_nonneg.mpr h1θ_pos.le)).mp hmem
        have h1θinv : (1 - θ)⁻¹ = (a + b) * αz := by
          rw [h1θ_eq]
          dsimp [b]
          field_simp
        nlinarith
      have hcomb := hB.convex_sdiff hy_out hz_out hθ_pos.le h1θ_pos.le (add_sub_cancel θ 1)
      rw [smul_inv_smul₀ hθ_pos.ne', smul_inv_smul₀ h1θ_pos.ne', hsum] at hcomb
      exact hcomb.2 hxB
    · have hmem : (a + b)⁻¹ • x ∈ B := by
        have hconv := hB.convex hαyB hαzB (div_nonneg ha_pos.le hab_pos.le)
          (div_nonneg hb_pos.le hab_pos.le) (by field_simp)
        have heq : (a / (a + b)) • (αy • y) + (b / (a + b)) • (αz • z) = (a + b)⁻¹ • x := by
          rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, hay, hbz, ← smul_add, hsum]
        rwa [heq] at hconv
      have hle : (a + b)⁻¹ ≤ 1 := hαx_eq ▸ (hαx_iff _ (inv_nonneg.mpr hab_pos.le)).mp hmem
      exact (inv_le_one₀ hab_pos).mp hle
  have hseg : x ∈ openSegment ℝ (αy • y) (αz • z) :=
    ⟨a, b, ha_pos, hb_pos, hab_eq, by rw [hay, hbz, hsum]⟩
  obtain ⟨hy_eq, hz_eq⟩ := (mem_extremePoints.mp hx).2 _ hαyB _ hαzB hseg
  exact ⟨⟨a, ha_pos.le, by rw [← hay, hy_eq]⟩, ⟨b, hb_pos.le, by rw [← hbz, hz_eq]⟩⟩

/-- Every closed well-capped pointed cone in a Hausdorff locally convex space is the closed convex
hull of `0` together with its extremal ray generators. -/
theorem IsWellCapped.closure_convexHull_extremeRays {C : _root_.PointedCone ℝ E}
    (hC : IsWellCapped C) (hcl : IsClosed (C : Set E)) :
    closure (convexHull ℝ (insert (0 : E) {x : E | IsExtremeRay C x})) = (C : Set E) := by
  refine Subset.antisymm (closure_minimal (convexHull_min ?_ C.convex) hcl) (fun x hxC ↦ ?_)
  · rintro y (rfl | hy)
    · exact C.zero_mem
    · exact hy.mem
  · obtain ⟨B, hB, hxB⟩ := hC x hxC
    have hext_sub : B.extremePoints ℝ ⊆ insert (0 : E) {w : E | IsExtremeRay C w} := by
      intro w hw
      by_cases hw0 : w = 0
      · exact Or.inl hw0
      · exact Or.inr (hB.isExtremeRay_of_mem_extremePoints hw hw0)
    have hx_cl : x ∈ closure (convexHull ℝ (B.extremePoints ℝ)) := by
      rwa [closure_convexHull_extremePoints hB.isCompact hB.convex]
    exact closure_mono (convexHull_mono hext_sub) hx_cl

/-- Every well-capped pointed cone containing a nonzero element admits an extremal ray. -/
theorem IsWellCapped.exists_isExtremeRay {C : _root_.PointedCone ℝ E}
    (hC : IsWellCapped C) (hne : ∃ x ∈ C, x ≠ 0) :
    ∃ J : E, IsExtremeRay C J := by
  obtain ⟨x, hxC, hx0⟩ := hne
  obtain ⟨B, hB, hxB⟩ := hC x hxC
  by_contra! hno
  have hext_sub : B.extremePoints ℝ ⊆ {(0 : E)} := by
    intro w hw
    rw [mem_singleton_iff]
    by_contra hw0
    exact hno w (hB.isExtremeRay_of_mem_extremePoints hw hw0)
  have hB_sub : B ⊆ {(0 : E)} := by
    rw [← closure_convexHull_extremePoints hB.isCompact hB.convex]
    exact closure_minimal
      ((convexHull_mono hext_sub).trans (convexHull_singleton (0 : E)).subset) isClosed_singleton
  exact hx0 (mem_singleton_iff.mp (hB_sub hxB))

end LocallyConvex

end PointedCone

end Papers.arxiv_2512_10646

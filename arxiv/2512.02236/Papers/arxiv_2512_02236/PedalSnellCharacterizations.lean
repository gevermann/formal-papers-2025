module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold and Jaewoo Park,
   "Snell meets Fagnano. Path optimization through an imperfect mirror.", arXiv:2512.02236,
   https://arxiv.org/abs/2512.02236. Original paper copyright (c) 2025 Maxim Arnold and
   Jaewoo Park, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02236.PedalSnell

import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Snell--Fagnano Pedal Angle Characterization and Dualities

Continuation of `Papers.arxiv-2512.02236.PedalSnell` formalizing Lemma `\label{lm:SFpoint}`
and the accompanying two remarks (`OBSOLETE.tex`, lines 344--373):

* `EuclideanGeometry.IsSnellFagnanoPoint` (`isSnellFagnanoPoint_def`, `isSnellFagnanoPoint_iff`):
  refraction sine-ratio condition on `sin ∠ FCA / sin ∠ FBA` etc.
* `EuclideanGeometry.sin_angle_pedal_left`, `EuclideanGeometry.sin_angle_pedal_right`:
  Thales cyclic-quadrilateral sine identities for pedal vertices.
* `EuclideanGeometry.snellFagnano_iff_pedal_minimizes_of_mem_interior`: full equivalence
  between `IsSnellFagnanoPoint` for interior points `F ∈ T.interior` and global minimization of
  `weightedTrianglePerimeter lamA lamB lamC` over the triangle sidelines.
* `EuclideanGeometry.exists_snellFagnano_minimizer_of_isAcute_of_mem_interior`: acute-triangle
  existence remark (`OBSOLETE.tex`, line 366).
* `EuclideanGeometry.refractionCoeffs_inv`, `EuclideanGeometry.isSnellFagnanoPoint_swap_iff`,
  `EuclideanGeometry.snellFagnano_inv_iff_pedal_minimizes_inv_of_mem_interior`:
  clockwise/counterclockwise duality (`OBSOLETE.tex`, lines 370--372).

## Main declarations

* `EuclideanGeometry.IsSnellFagnanoPoint`, `EuclideanGeometry.sin_angle_pedal_left`,
  `EuclideanGeometry.sin_angle_pedal_right`,
  `EuclideanGeometry.snellFagnano_iff_pedal_minimizes_of_mem_interior`,
  `EuclideanGeometry.exists_snellFagnano_minimizer_of_isAcute_of_mem_interior`,
  `EuclideanGeometry.refractionCoeffs_inv`, `EuclideanGeometry.isSnellFagnanoPoint_swap_iff`,
  `EuclideanGeometry.snellFagnano_inv_iff_pedal_minimizes_inv_of_mem_interior`.

## Source correspondence

* `OBSOLETE.tex` (lines 344--373):
  - Lemma `\label{lm:SFpoint}`: `IsSnellFagnanoPoint`, `sin_angle_pedal_left`,
    `sin_angle_pedal_right`, `snellFagnano_iff_pedal_minimizes_of_mem_interior`.
  - Remarks (lines 366--372): `exists_snellFagnano_minimizer_of_isAcute_of_mem_interior`,
    `refractionCoeffs_inv`, `isSnellFagnanoPoint_swap_iff`,
    `snellFagnano_inv_iff_pedal_minimizes_inv_of_mem_interior`.

## Formalization Notes

None (see `PedalSnell` for the Lemma `\label{lm:point}` statement discrepancy).
-/

public section

open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

section SnellFagnanoPointHelpers

private lemma ne_of_affineIndependent' {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : A ≠ B ∧ B ≠ C ∧ C ≠ A :=
  ⟨hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1),
    hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2),
    hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0)⟩

private lemma affineIndependent_rotate' {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![B, C, A] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hcomp : ![A, B, C] ∘ σ = ![B, C, A] := by ext i; fin_cases i <;> rfl
  exact hcomp ▸ hABC.comp_embedding σ.toEmbedding

private lemma affineIndependent_swap' {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![A, C, B] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![0, 2, 1], ![0, 2, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hcomp : ![A, B, C] ∘ σ = ![A, C, B] := by ext i; fin_cases i <;> rfl
  exact hcomp ▸ hABC.comp_embedding σ.toEmbedding

private lemma fin2_inner_eq' (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma eq_zero_of_inner_pair_eq_zero' {u v w : EuclideanSpace ℝ (Fin 2)}
    (huv : planarCross u v ≠ 0) (hwu : ⟪w, u⟫ = 0) (hwv : ⟪w, v⟫ = 0) : w = 0 := by
  rw [fin2_inner_eq'] at hwu hwv
  rw [planarCross_def] at huv
  have hw0 : (u 0 * v 1 - u 1 * v 0) * w 0 = 0 := by linear_combination v 1 * hwu - u 1 * hwv
  have hw1 : (u 0 * v 1 - u 1 * v 0) * w 1 = 0 := by linear_combination -v 0 * hwu + u 0 * hwv
  have h0 : w 0 = 0 := (mul_eq_zero.mp hw0).resolve_left huv
  have h1 : w 1 = 0 := (mul_eq_zero.mp hw1).resolve_left huv
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma planarCross_sides_ne_zero' {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : planarCross (C - B) (A - C) ≠ 0 := by
  have hne := (planarCross_ne_zero_iff_affineIndependent A B C).mpr hABC
  have hid : planarCross (C - B) (A - C) = planarCross (B - A) (C - A) := by
    simp only [planarCross_def, PiLp.sub_apply]
    ring
  rwa [hid]

private lemma mem_line_iff_exists_smul' {p q x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, x = p + t • (q - p) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]⟩

private lemma inter_lines_eq_vertex' {A B C X : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : X ∈ line[ℝ, B, C]) (hCA : X ∈ line[ℝ, C, A]) : X = C := by
  have hCB : X ∈ line[ℝ, C, B] := by rwa [Set.pair_comm]
  rcases mem_line_iff_exists_smul'.mp hCB with ⟨s, hs⟩
  rcases mem_line_iff_exists_smul'.mp hCA with ⟨t, ht⟩
  have hlin : s • (B - C) - t • (A - C) = 0 := by
    rw [show s • (B - C) = X - C by rw [hs]; abel,
      show t • (A - C) = X - C by rw [ht]; abel, sub_self]
  have hind := Fintype.linearIndependent_iff.mp
    (linearIndependent_vsub_right_of_affineIndependent hABC) ![(-t), s]
  have hsum : (∑ i : Fin 2, ![(-t), s] i • ![A -ᵥ C, B -ᵥ C] i) = 0 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_smul, vsub_eq_sub]
    rw [← hlin]
    module
  have hs0 : s = 0 := by simpa using hind hsum 1
  rw [hs, hs0, zero_smul, add_zero]

private lemma lineFoot_ne_adjacent' {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hBC : F ∉ line[ℝ, B, C]) :
    lineFoot B C F ≠ lineFoot C A F := by
  intro heq
  have hC : lineFoot B C F = C := inter_lines_eq_vertex' hABC
    (lineFoot_mem_line B C F) (heq ▸ lineFoot_mem_line C A F)
  have h1 : ⟪F - C, B - C⟫ = 0 := by
    have := inner_sub_lineFoot_eq_zero B C F
    rw [hC, show C - B = -(B - C) by abel, inner_neg_right, neg_eq_zero] at this
    exact this
  have h2 : ⟪F - C, A - C⟫ = 0 := by
    have := inner_sub_lineFoot_eq_zero C A F
    rwa [← heq, hC] at this
  have hFC : F - C = 0 := eq_zero_of_inner_pair_eq_zero'
    ((planarCross_ne_zero_iff_affineIndependent C A B).mpr
      (affineIndependent_rotate' (affineIndependent_rotate' hABC))) h2 h1
  exact hBC (sub_eq_zero.mp hFC ▸ right_mem_affineSpan_pair ℝ B C)

private lemma eq_smul_rot90_of_inner_eq_zero' {d v : EuclideanSpace ℝ (Fin 2)}
    (hd : d ≠ 0) (hv : ⟪v, d⟫ = 0) :
    v = (⟪v, rot90 d⟫ / ‖d‖ ^ 2) • rot90 d := by
  have hu : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have heq := eq_inner_smul_add_rot90_of_norm_eq_one hu v
  rw [real_inner_smul_right, hv, mul_zero, zero_smul, zero_add, rot90_smul,
    real_inner_smul_right, smul_smul] at heq
  have hc : ‖d‖⁻¹ * ⟪v, rot90 d⟫ * ‖d‖⁻¹ = ⟪v, rot90 d⟫ / ‖d‖ ^ 2 := by
    field_simp [(norm_ne_zero_iff.mpr hd)]
  rwa [hc] at heq

private lemma mem_interior_triangle_weights' {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ T.interior) :
    ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      F = w₀ • T.points 0 + w₁ • T.points 1 + w₂ • T.points 2 := by
  have hspan : F ∈ affineSpan ℝ (Set.range T.points) :=
    T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hF)
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  rw [T.affineCombination_mem_interior_iff hw] at hF
  refine ⟨w 0, w 1, w 2, (hF 0).1, (hF 1).1, (hF 2).1, ?_, ?_⟩
  · simpa [Fin.sum_univ_three, add_assoc] using hw
  · rw [Finset.univ.affineCombination_eq_linear_combination T.points w hw]
    simp [Fin.sum_univ_three, add_assoc]

private lemma not_collinear_of_notMem_line' {p q F : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hF : F ∉ line[ℝ, p, q]) :
    ¬Collinear ℝ ({F, p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  exact hF (hcol.mem_affineSpan_of_mem_of_ne
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (Set.mem_insert _ _) hpq)

private lemma sin_angle_pos_of_notMem_line' {p q F : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hF : F ∉ line[ℝ, p, q]) :
    0 < Real.sin (∠ F p q) :=
  sin_pos_of_not_collinear (not_collinear_of_notMem_line' hpq hF)

private lemma sin_angle_smul_left' {u v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : t ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (∠ (x + t • u) x v) = Real.sin (∠ (x + u) x v) := by
  have hcos : Real.cos (∠ (x + t • u) x v) ^ 2 = Real.cos (∠ (x + u) x v) ^ 2 := by
    simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub,
      add_sub_cancel_left, real_inner_smul_left, norm_smul, Real.norm_eq_abs, div_pow, mul_pow,
      sq_abs]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [ht2]
  have hs1 := Real.sin_sq_add_cos_sq (∠ (x + t • u) x v)
  have hs2 := Real.sin_sq_add_cos_sq (∠ (x + u) x v)
  have hsin_sq : Real.sin (∠ (x + t • u) x v) ^ 2 = Real.sin (∠ (x + u) x v) ^ 2 := by linarith
  exact (sq_eq_sq₀
    (Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _))
    (Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _))).mp hsin_sq

end SnellFagnanoPointHelpers

section SnellFagnanoPoint

/-- A point `F` is a Snell--Fagnano point of triangle `ABC` with refraction coefficients
`(κa, κb, κc)` when `sin ∠ FCA / sin ∠ FBA = κa`, `sin ∠ FAB / sin ∠ FCB = κb`, and
`sin ∠ FBC / sin ∠ FAC = κc`. -/
def IsSnellFagnanoPoint (A B C F : EuclideanSpace ℝ (Fin 2)) (κa κb κc : ℝ) : Prop :=
  Real.sin (∠ F C A) / Real.sin (∠ F B A) = κa ∧
  Real.sin (∠ F A B) / Real.sin (∠ F C B) = κb ∧
  Real.sin (∠ F B C) / Real.sin (∠ F A C) = κc

/-- Definitional unfolding of `EuclideanGeometry.IsSnellFagnanoPoint`. -/
theorem isSnellFagnanoPoint_def (A B C F : EuclideanSpace ℝ (Fin 2)) (κa κb κc : ℝ) :
    IsSnellFagnanoPoint A B C F κa κb κc =
      (Real.sin (∠ F C A) / Real.sin (∠ F B A) = κa ∧
       Real.sin (∠ F A B) / Real.sin (∠ F C B) = κb ∧
       Real.sin (∠ F B C) / Real.sin (∠ F A C) = κc) := by rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsSnellFagnanoPoint`. -/
@[simp, grind =]
theorem isSnellFagnanoPoint_iff {A B C F : EuclideanSpace ℝ (Fin 2)} {κa κb κc : ℝ} :
    IsSnellFagnanoPoint A B C F κa κb κc ↔
      Real.sin (∠ F C A) / Real.sin (∠ F B A) = κa ∧
      Real.sin (∠ F A B) / Real.sin (∠ F C B) = κb ∧
      Real.sin (∠ F B C) / Real.sin (∠ F A C) = κc := by rfl

section ThalesCyclicHelpers

open scoped EuclideanSpace Module.Oriented.Arbitrary

private lemma sin_angle_eq_of_two_zsmul_oangle_eq
    {p₁ p₂ p₃ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ≠ p₂) (hp₃ : p₃ ≠ p₂) (hq₁ : q₁ ≠ q₂) (hq₃ : q₃ ≠ q₂)
    (h : (2 : ℤ) • ∡ p₁ p₂ p₃ = (2 : ℤ) • ∡ q₁ q₂ q₃) :
    Real.sin (∠ p₁ p₂ p₃) = Real.sin (∠ q₁ q₂ q₃) := by
  rw [angle_eq_abs_oangle_toReal hp₁ hp₃, angle_eq_abs_oangle_toReal hq₁ hq₃,
    ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Real.Angle.abs_toReal_le_pi _),
    ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Real.Angle.abs_toReal_le_pi _),
    Real.Angle.sin_toReal, Real.Angle.sin_toReal]
  exact Real.Angle.abs_sin_eq_of_two_zsmul_eq h

private lemma lineFoot_mem_ofDiameter {p q x c : EuclideanSpace ℝ (Fin 2)}
    (hc : c ∈ line[ℝ, p, q]) :
    lineFoot p q x ∈ Sphere.ofDiameter x c := by
  rw [← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, EuclideanGeometry.angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, vsub_eq_sub, vsub_eq_sub]
  have hdir : c - lineFoot p q x ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hc (lineFoot_mem_line p q x)
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hdir
  rcases hdir with ⟨r, hr⟩
  rw [← hr, vsub_eq_sub, real_inner_smul_right, inner_sub_lineFoot_eq_zero, mul_zero]

private lemma sin_angle_pedal_left_aux {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : F ∉ line[ℝ, B, C]) :
    Real.sin (∠ F (lineFoot B C F) (lineFoot C A F)) = Real.sin (∠ F C A) := by
  set A' := lineFoot B C F
  set B' := lineFoot C A F
  have hAC : A ≠ C := (ne_of_affineIndependent' hABC).2.2.symm
  have hFA' : F ≠ A' := fun h ↦ hBC (h ▸ lineFoot_mem_line B C F)
  have hFC : F ≠ C := fun h ↦ hBC (h ▸ right_mem_affineSpan_pair ℝ B C)
  have hA'B' : A' ≠ B' := lineFoot_ne_adjacent' hABC hBC
  by_cases hA'C : A' = C
  · have hB'C : B' ≠ C := hA'C ▸ hA'B'.symm
    have hcol : Collinear ℝ ({B', C, A} : Set (EuclideanSpace ℝ (Fin 2))) :=
      collinear_insert_of_mem_affineSpan_pair (lineFoot_mem_line C A F)
    have ho : (2 : ℤ) • ∡ F C B' = (2 : ℤ) • ∡ F C A :=
      hcol.two_zsmul_oangle_eq_right hB'C hAC
    rw [hA'C]
    exact sin_angle_eq_of_two_zsmul_oangle_eq hFC hB'C hFC hAC ho
  · by_cases hB'C : B' = C
    · have h1 : ∠ F A' C = Real.pi / 2 := by
        rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
          vsub_eq_sub, vsub_eq_sub]
        have hdir : C - A' ∈ (line[ℝ, B, C]).direction :=
          AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
            (lineFoot_mem_line B C F)
        rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hdir
        rcases hdir with ⟨r, hr⟩
        rw [← hr, vsub_eq_sub, real_inner_smul_right, inner_sub_lineFoot_eq_zero, mul_zero]
      have h2 : ∠ F C A = Real.pi / 2 := by
        rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
          vsub_eq_sub, vsub_eq_sub]
        have h := inner_sub_lineFoot_eq_zero C A F
        change ⟪F - B', A - C⟫ = 0 at h
        rwa [hB'C] at h
      rw [hB'C, h1, h2]
    · set s := Sphere.ofDiameter F C
      have hd := Sphere.isDiameter_ofDiameter F C
      have hA's : A' ∈ s := lineFoot_mem_ofDiameter (right_mem_affineSpan_pair ℝ B C)
      have hB's : B' ∈ s := lineFoot_mem_ofDiameter (left_mem_affineSpan_pair ℝ C A)
      have ho1 : (2 : ℤ) • ∡ F A' B' = (2 : ℤ) • ∡ F C B' :=
        Sphere.two_zsmul_oangle_eq hd.left_mem hA's hd.right_mem hB's
          hFA'.symm hA'B' hFC.symm (Ne.symm hB'C)
      have hcol : Collinear ℝ ({B', C, A} : Set (EuclideanSpace ℝ (Fin 2))) :=
        collinear_insert_of_mem_affineSpan_pair (lineFoot_mem_line C A F)
      have ho2 : (2 : ℤ) • ∡ F C B' = (2 : ℤ) • ∡ F C A :=
        hcol.two_zsmul_oangle_eq_right hB'C hAC
      exact sin_angle_eq_of_two_zsmul_oangle_eq hFA' hA'B'.symm hFC hAC (ho1.trans ho2)

end ThalesCyclicHelpers

/-- Cyclic-quadrilateral sine identity at the pedal vertex `A' = lineFoot B C F`:
`sin (∠ F (lineFoot B C F) (lineFoot C A F)) = sin (∠ F C A)` whenever `F ∉ line[ℝ, B, C]`. -/
theorem sin_angle_pedal_left {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hBC : F ∉ line[ℝ, B, C]) :
    Real.sin (∠ F (lineFoot B C F) (lineFoot C A F)) = Real.sin (∠ F C A) :=
  sin_angle_pedal_left_aux hABC hBC

/-- Cyclic-quadrilateral sine identity at the pedal vertex `A' = lineFoot B C F`:
`sin (∠ F (lineFoot B C F) (lineFoot A B F)) = sin (∠ F B A)` whenever `F ∉ line[ℝ, B, C]`. -/
theorem sin_angle_pedal_right {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hBC : F ∉ line[ℝ, B, C]) :
    Real.sin (∠ F (lineFoot B C F) (lineFoot A B F)) = Real.sin (∠ F B A) := by
  have hCB : F ∉ line[ℝ, C, B] := by rwa [Set.pair_comm]
  have h := sin_angle_pedal_left_aux (affineIndependent_swap' hABC) hCB
  rwa [lineFoot_comm C B F, lineFoot_comm B A F] at h

private lemma sin_angle_pedal_eq_normal_sin {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : F ∉ line[ℝ, B, C]) (Y : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (∠ F (lineFoot B C F) Y) =
      Real.sin (∠ (lineFoot B C F + rot90 (C - B)) (lineFoot B C F) Y) := by
  set A' := lineFoot B C F
  have hne := ne_of_affineIndependent' hABC
  have hd : C - B ≠ 0 := sub_ne_zero.mpr hne.2.1.symm
  have horth : ⟪F - A', C - B⟫ = 0 := inner_sub_lineFoot_eq_zero B C F
  have hdecomp := eq_smul_rot90_of_inner_eq_zero' hd horth
  set t := ⟪F - A', rot90 (C - B)⟫ / ‖C - B‖ ^ 2
  have ht : t ≠ 0 := by
    intro h0
    have hFA' : F - A' = 0 := by rw [hdecomp, h0, zero_smul]
    exact hBC (sub_eq_zero.mp hFA' ▸ lineFoot_mem_line B C F)
  have hF_eq : F = A' + t • rot90 (C - B) := by
    calc F = A' + (F - A') := by abel
      _ = A' + t • rot90 (C - B) := by rw [hdecomp]
  conv_lhs => rw [hF_eq]
  exact sin_angle_smul_left' ht A'

private lemma interior_pedal_proj_signs {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) {w₀ w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hFeq : F = w₀ • A + w₁ • B + w₂ • C) :
    0 < ⟪lineFoot C A F - lineFoot B C F, C - B⟫ ∧
    ⟪lineFoot A B F - lineFoot B C F, C - B⟫ < 0 := by
  set A' := lineFoot B C F
  set B' := lineFoot C A F
  set C' := lineFoot A B F
  set u_a := C - B
  set u_b := A - C
  set u_c := B - A
  have hne := ne_of_affineIndependent' hABC
  have hAB : u_c ≠ 0 := sub_ne_zero.mpr hne.1.symm
  have hCA : u_b ≠ 0 := sub_ne_zero.mpr hne.2.2.symm
  have hcross_ab : planarCross u_a u_b ≠ 0 := planarCross_sides_ne_zero' hABC
  have hcross_ca : planarCross u_c u_a = planarCross u_a u_b := by
    simp only [u_a, u_b, u_c, planarCross_def, PiLp.sub_apply]
    ring
  have hFA' : ⟪A' - F, u_a⟫ = 0 := by
    rw [show A' - F = -(F - A') by abel, inner_neg_left, inner_sub_lineFoot_eq_zero, neg_zero]
  have hB'F_orth : ⟪B' - F, u_b⟫ = 0 := by
    rw [show B' - F = -(F - B') by abel, inner_neg_left, inner_sub_lineFoot_eq_zero, neg_zero]
  have hC'F_orth : ⟪C' - F, u_c⟫ = 0 := by
    rw [show C' - F = -(F - C') by abel, inner_neg_left, inner_sub_lineFoot_eq_zero, neg_zero]
  have hB'F_rot : B' - F = (⟪B' - F, rot90 u_b⟫ / ‖u_b‖ ^ 2) • rot90 u_b :=
    eq_smul_rot90_of_inner_eq_zero' hCA hB'F_orth
  have hC'F_rot : C' - F = (⟪C' - F, rot90 u_c⟫ / ‖u_c‖ ^ 2) • rot90 u_c :=
    eq_smul_rot90_of_inner_eq_zero' hAB hC'F_orth
  have hB'C_orth : ⟪B' - C, rot90 u_b⟫ = 0 := by
    rcases mem_line_iff_exists_smul'.mp (lineFoot_mem_line C A F) with ⟨s, hs⟩
    have hsub : B' - C = s • u_b := by
      calc B' - C = (C + s • (A - C)) - C := by rw [← hs]
        _ = s • u_b := by dsimp [u_b]; abel
    rw [hsub, real_inner_smul_left, inner_self_rot90, mul_zero]
  have hC'A_orth : ⟪C' - A, rot90 u_c⟫ = 0 := by
    rcases mem_line_iff_exists_smul'.mp (lineFoot_mem_line A B F) with ⟨s, hs⟩
    have hsub : C' - A = s • u_c := by
      calc C' - A = (A + s • (B - A)) - A := by rw [← hs]
        _ = s • u_c := by dsimp [u_c]; abel
    rw [hsub, real_inner_smul_left, inner_self_rot90, mul_zero]
  have hCF : C - F = (-w₀) • u_b + w₁ • u_a := by
    calc C - F = (w₀ + w₁ + w₂) • C - (w₀ • A + w₁ • B + w₂ • C) := by rw [hFeq, hsum, one_smul]
      _ = (-w₀) • u_b + w₁ • u_a := by dsimp [u_a, u_b]; module
  have hAF : A - F = (-(w₁ + w₂)) • u_c + (-w₂) • u_a := by
    calc A - F = (w₀ + w₁ + w₂) • A - (w₀ • A + w₁ • B + w₂ • C) := by rw [hFeq, hsum, one_smul]
      _ = (-(w₁ + w₂)) • u_c + (-w₂) • u_a := by dsimp [u_a, u_c]; module
  have hq_val : ⟪B' - A', u_a⟫ = w₁ * planarCross u_a u_b ^ 2 / ‖u_b‖ ^ 2 := by
    rw [show B' - A' = (B' - F) - (A' - F) by abel, inner_sub_left, hFA', sub_zero, hB'F_rot,
      real_inner_smul_left]
    have h1 : ⟪B' - F, rot90 u_b⟫ = ⟪C - F, rot90 u_b⟫ := by
      rw [show B' - F = (B' - C) + (C - F) by abel, inner_add_left, hB'C_orth, zero_add]
    have h2 : ⟪C - F, rot90 u_b⟫ = -w₁ * planarCross u_a u_b := by
      rw [hCF, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_rot90,
        real_inner_comm, ← planarCross_eq_inner_rot90, planarCross_antisymm]
      ring
    have h3 : ⟪rot90 u_b, u_a⟫ = -planarCross u_a u_b := by
      rw [← planarCross_eq_inner_rot90, planarCross_antisymm]
    rw [h1, h2, h3]
    ring
  have hp_val : ⟪C' - A', u_a⟫ = -(w₂ * planarCross u_a u_b ^ 2 / ‖u_c‖ ^ 2) := by
    rw [show C' - A' = (C' - F) - (A' - F) by abel, inner_sub_left, hFA', sub_zero, hC'F_rot,
      real_inner_smul_left]
    have h1 : ⟪C' - F, rot90 u_c⟫ = ⟪A - F, rot90 u_c⟫ := by
      rw [show C' - F = (C' - A) + (A - F) by abel, inner_add_left, hC'A_orth, zero_add]
    have h2 : ⟪A - F, rot90 u_c⟫ = -w₂ * planarCross u_a u_b := by
      rw [hAF, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_rot90,
        real_inner_comm, ← planarCross_eq_inner_rot90, hcross_ca]
      ring
    have h3 : ⟪rot90 u_c, u_a⟫ = planarCross u_a u_b := by
      rw [← planarCross_eq_inner_rot90, hcross_ca]
    rw [h1, h2, h3]
    ring
  have hnb : 0 < ‖u_b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hCA)
  have hnc : 0 < ‖u_c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAB)
  have hcsq : 0 < planarCross u_a u_b ^ 2 := sq_pos_of_ne_zero hcross_ab
  refine ⟨?_, ?_⟩
  · rw [hq_val]
    exact div_pos (mul_pos hw₁ hcsq) hnb
  · rw [hp_val]
    exact neg_lt_zero.mpr (div_pos (mul_pos hw₂ hcsq) hnc)

private lemma snell_ratio_iff_equilibrium_single
    {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : F ∉ line[ℝ, B, C]) (hAB : F ∉ line[ℝ, A, B])
    {lamB lamC : ℝ} (hlamC : 0 < lamC)
    (hq : 0 < ⟪lineFoot C A F - lineFoot B C F, C - B⟫)
    (hp : ⟪lineFoot A B F - lineFoot B C F, C - B⟫ < 0) :
    Real.sin (∠ F C A) / Real.sin (∠ F B A) = lamB / lamC ↔
      ⟪(lamC / dist (lineFoot B C F) (lineFoot C A F)) • (lineFoot B C F - lineFoot C A F) +
       (lamB / dist (lineFoot B C F) (lineFoot A B F)) • (lineFoot B C F - lineFoot A B F),
       C - B⟫ = 0 := by
  set A' := lineFoot B C F
  set B' := lineFoot C A F
  set C' := lineFoot A B F
  have hne := ne_of_affineIndependent' hABC
  have hA'B' : A' ≠ B' := lineFoot_ne_adjacent' hABC hBC
  have hA'C' : A' ≠ C' := (lineFoot_ne_adjacent'
    (affineIndependent_rotate' (affineIndependent_rotate' hABC)) hAB).symm
  have hdAB : 0 < dist A' B' := dist_pos.mpr hA'B'
  have hdAC : 0 < dist A' C' := dist_pos.mpr hA'C'
  have hnorm_d : 0 < ‖C - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.2.1.symm)
  rw [← sin_angle_pedal_left hABC hBC, ← sin_angle_pedal_right hABC hBC,
    sin_angle_pedal_eq_normal_sin hABC hBC B',
    sin_angle_pedal_eq_normal_sin hABC hBC C',
    sin_normal_angle_eq B C A' B' hne.2.1 hA'B',
    sin_normal_angle_eq B C A' C' hne.2.1 hA'C',
    abs_of_pos hq, abs_of_neg hp]
  have hden : -⟪C' - A', C - B⟫ / (‖C - B‖ * dist A' C') ≠ 0 := by
    have : 0 < -⟪C' - A', C - B⟫ := neg_pos.mpr hp
    exact (div_pos this (mul_pos hnorm_d hdAC)).ne'
  rw [div_eq_div_iff hden hlamC.ne', inner_add_left, real_inner_smul_left, real_inner_smul_left,
    show A' - B' = -(B' - A') by abel, show A' - C' = -(C' - A') by abel,
    inner_neg_left, inner_neg_left]
  have heq_cancel :
      (⟪B' - A', C - B⟫ / (‖C - B‖ * dist A' B')) * lamC =
      lamB * (-⟪C' - A', C - B⟫ / (‖C - B‖ * dist A' C')) ↔
      (lamC / dist A' B') * -⟪B' - A', C - B⟫ +
      (lamB / dist A' C') * -⟪C' - A', C - B⟫ = 0 := by
    field_simp [hnorm_d.ne', hdAB.ne', hdAC.ne']
    constructor <;> intro h <;> linarith
  exact heq_cancel

/-- For any interior point `F ∈ T.interior` and positive weights
`lamA, lamB, lamC > 0`, `F` is a Snell--Fagnano point of `T` with refraction coefficients
`(lamB / lamC, lamC / lamA, lamA / lamB)` if and only if the pedal triangle of `F` minimizes
`weightedTrianglePerimeter lamA lamB lamC` globally over `line[ℝ, B, C] × line[ℝ, C, A] ×
line[ℝ, A, B]`. -/
theorem snellFagnano_iff_pedal_minimizes_of_mem_interior
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ T.interior)
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC) :
    IsSnellFagnanoPoint (T.points 0) (T.points 1) (T.points 2) F
      (lamB / lamC) (lamC / lamA) (lamA / lamB) ↔
      ∀ X ∈ line[ℝ, T.points 1, T.points 2],
        ∀ Y ∈ line[ℝ, T.points 2, T.points 0],
        ∀ Z ∈ line[ℝ, T.points 0, T.points 1],
          weightedTrianglePerimeter lamA lamB lamC
            (lineFoot (T.points 1) (T.points 2) F)
            (lineFoot (T.points 2) (T.points 0) F)
            (lineFoot (T.points 0) (T.points 1) F) ≤
            weightedTrianglePerimeter lamA lamB lamC X Y Z := by
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set A' := lineFoot B C F
  set B' := lineFoot C A F
  set C' := lineFoot A B F
  have hABC := triangle_affineIndependent T
  have hABC1 := affineIndependent_rotate' hABC
  have hABC2 := affineIndependent_rotate' hABC1
  obtain ⟨hBC, hCA, hAB⟩ := notMem_sidelines_of_mem_interior hF
  have hpne := pairwise_ne_pedalVertices hABC hBC hCA hAB
  have hAB' : A' ≠ B' := by
    simpa only [pedalVertices_zero, pedalVertices_one] using hpne (by decide : (0 : Fin 3) ≠ 1)
  have hBC' : B' ≠ C' := by
    simpa only [pedalVertices_one, pedalVertices_two] using hpne (by decide : (1 : Fin 3) ≠ 2)
  have hCA' : C' ≠ A' := by
    simpa only [pedalVertices_two, pedalVertices_zero] using hpne (by decide : (2 : Fin 3) ≠ 0)
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hFeq⟩ := mem_interior_triangle_weights' hF
  obtain ⟨hqA, hpA⟩ := interior_pedal_proj_signs hABC hw₁ hw₂ hsum hFeq
  obtain ⟨hqB, hpB⟩ := interior_pedal_proj_signs (F := F) (w₀ := w₁) hABC1 hw₂ hw₀
    (by linarith) (by rw [hFeq]; abel)
  obtain ⟨hqC, hpC⟩ := interior_pedal_proj_signs (F := F) (w₀ := w₂) hABC2 hw₀ hw₁
    (by linarith) (by rw [hFeq]; abel)
  rw [isSnellFagnanoPoint_iff,
    snell_ratio_iff_equilibrium_single hABC hBC hAB hlamC hqA hpA,
    snell_ratio_iff_equilibrium_single hABC1 hCA hBC hlamA hqB hpB,
    snell_ratio_iff_equilibrium_single hABC2 hAB hCA hlamB hqC hpC,
    weightedTrianglePerimeter_isMinOn_iff hlamA hlamB hlamC
      (lineFoot_mem_line B C F) (lineFoot_mem_line C A F) (lineFoot_mem_line A B F)
      hAB' hBC' hCA']

private lemma law_of_sines_ratio {F p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hF : F ∉ line[ℝ, p, q]) :
    Real.sin (∠ F p q) / Real.sin (∠ F q p) = dist F q / dist F p := by
  have hnc := not_collinear_of_notMem_line' hpq hF
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![F, p, q], affineIndependent_iff_not_collinear_set.mpr hnc⟩
  have h1 := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have h2 := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 2) (i₃ := 1)
    (by decide) (by decide) (by decide)
  change dist F q / Real.sin (∠ F p q) = 2 * t.circumradius at h1
  change dist F p / Real.sin (∠ F q p) = 2 * t.circumradius at h2
  have hs1 : Real.sin (∠ F p q) ≠ 0 := (sin_angle_pos_of_notMem_line' hpq hF).ne'
  have hs2 : Real.sin (∠ F q p) ≠ 0 :=
    (sin_angle_pos_of_notMem_line' hpq.symm (by rwa [Set.pair_comm])).ne'
  have hd1 : dist F p ≠ 0 := dist_ne_zero.mpr fun h ↦ hF (h ▸ left_mem_affineSpan_pair ℝ p q)
  have heq : dist F q / Real.sin (∠ F p q) = dist F p / Real.sin (∠ F q p) := h1.trans h2.symm
  rw [div_eq_div_iff hs1 hs2] at heq
  rw [div_eq_div_iff hs2 hd1]
  linarith

private lemma trig_ceva_prod_eq_one {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : F ∉ line[ℝ, B, C]) (hCA : F ∉ line[ℝ, C, A]) (hAB : F ∉ line[ℝ, A, B]) :
    (Real.sin (∠ F C A) / Real.sin (∠ F B A)) *
    (Real.sin (∠ F A B) / Real.sin (∠ F C B)) *
    (Real.sin (∠ F B C) / Real.sin (∠ F A C)) = 1 := by
  have hne := ne_of_affineIndependent' hABC
  have h1 := law_of_sines_ratio hne.2.1 hBC
  have h2 := law_of_sines_ratio hne.2.2 hCA
  have h3 := law_of_sines_ratio hne.1 hAB
  have hdFA : dist F A ≠ 0 := dist_ne_zero.mpr fun h ↦ hAB (h ▸ left_mem_affineSpan_pair ℝ A B)
  have hdFB : dist F B ≠ 0 := dist_ne_zero.mpr fun h ↦ hBC (h ▸ left_mem_affineSpan_pair ℝ B C)
  have hdFC : dist F C ≠ 0 := dist_ne_zero.mpr fun h ↦ hCA (h ▸ left_mem_affineSpan_pair ℝ C A)
  have hsFCA : Real.sin (∠ F C A) ≠ 0 := (sin_angle_pos_of_notMem_line' hne.2.2 hCA).ne'
  have hsFBA : Real.sin (∠ F B A) ≠ 0 :=
    (sin_angle_pos_of_notMem_line' hne.1.symm (by rwa [Set.pair_comm])).ne'
  have hsFAB : Real.sin (∠ F A B) ≠ 0 := (sin_angle_pos_of_notMem_line' hne.1 hAB).ne'
  have hsFCB : Real.sin (∠ F C B) ≠ 0 :=
    (sin_angle_pos_of_notMem_line' hne.2.1.symm (by rwa [Set.pair_comm])).ne'
  have hsFBC : Real.sin (∠ F B C) ≠ 0 := (sin_angle_pos_of_notMem_line' hne.2.1 hBC).ne'
  have hsFAC : Real.sin (∠ F A C) ≠ 0 :=
    (sin_angle_pos_of_notMem_line' hne.2.2.symm (by rwa [Set.pair_comm])).ne'
  have hswap :
      (Real.sin (∠ F C A) / Real.sin (∠ F B A)) *
      (Real.sin (∠ F A B) / Real.sin (∠ F C B)) *
      (Real.sin (∠ F B C) / Real.sin (∠ F A C)) =
      (Real.sin (∠ F B C) / Real.sin (∠ F C B)) *
      (Real.sin (∠ F C A) / Real.sin (∠ F A C)) *
      (Real.sin (∠ F A B) / Real.sin (∠ F B A)) := by
    field_simp [hsFCA, hsFBA, hsFAB, hsFCB, hsFBC, hsFAC]
  rw [hswap, h1, h2, h3]
  field_simp [hdFA, hdFB, hdFC]

/-- For any acute triangle `T` and any interior point `F ∈ T.interior`,
the pedal feet lie strictly inside the three sides (`Sbtw`) and there exist positive weights
`(lamA, lamB, lamC)` and refraction coefficients `(κa, κb, κc) = refractionCoeffs lamA lamB lamC`
with `κa * κb * κc = 1` such that `F` is a Snell--Fagnano point and its pedal triangle minimizes
`weightedTrianglePerimeter lamA lamB lamC` over the sidelines. -/
theorem exists_snellFagnano_minimizer_of_isAcute_of_mem_interior
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T)
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ T.interior) :
    Sbtw ℝ (T.points 1) (lineFoot (T.points 1) (T.points 2) F) (T.points 2) ∧
    Sbtw ℝ (T.points 2) (lineFoot (T.points 2) (T.points 0) F) (T.points 0) ∧
    Sbtw ℝ (T.points 0) (lineFoot (T.points 0) (T.points 1) F) (T.points 1) ∧
    ∃ lamA lamB lamC κa κb κc : ℝ,
      0 < lamA ∧ 0 < lamB ∧ 0 < lamC ∧
      0 < κa ∧ 0 < κb ∧ 0 < κc ∧
      κa * κb * κc = 1 ∧
      (κa, κb, κc) = refractionCoeffs lamA lamB lamC ∧
      IsSnellFagnanoPoint (T.points 0) (T.points 1) (T.points 2) F κa κb κc ∧
      ∀ X ∈ line[ℝ, T.points 1, T.points 2],
        ∀ Y ∈ line[ℝ, T.points 2, T.points 0],
        ∀ Z ∈ line[ℝ, T.points 0, T.points 1],
          weightedTrianglePerimeter lamA lamB lamC
            (lineFoot (T.points 1) (T.points 2) F)
            (lineFoot (T.points 2) (T.points 0) F)
            (lineFoot (T.points 0) (T.points 1) F) ≤
            weightedTrianglePerimeter lamA lamB lamC X Y Z := by
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  have hABC := triangle_affineIndependent T
  have hne := ne_of_affineIndependent' hABC
  obtain ⟨hBC, hCA, hAB⟩ := notMem_sidelines_of_mem_interior hF
  obtain ⟨hs1, hs2, hs3⟩ := sbtw_lineFoot_of_isAcute_of_mem_interior hT hF
  set κa := Real.sin (∠ F C A) / Real.sin (∠ F B A)
  set κb := Real.sin (∠ F A B) / Real.sin (∠ F C B)
  set κc := Real.sin (∠ F B C) / Real.sin (∠ F A C)
  have hκa : 0 < κa := div_pos (sin_angle_pos_of_notMem_line' hne.2.2 hCA)
    (sin_angle_pos_of_notMem_line' hne.1.symm (by rwa [Set.pair_comm]))
  have hκb : 0 < κb := div_pos (sin_angle_pos_of_notMem_line' hne.1 hAB)
    (sin_angle_pos_of_notMem_line' hne.2.1.symm (by rwa [Set.pair_comm]))
  have hκc : 0 < κc := div_pos (sin_angle_pos_of_notMem_line' hne.2.1 hBC)
    (sin_angle_pos_of_notMem_line' hne.2.2.symm (by rwa [Set.pair_comm]))
  have hprod : κa * κb * κc = 1 := trig_ceva_prod_eq_one hABC hBC hCA hAB
  set lamA : ℝ := 1
  set lamB : ℝ := κc⁻¹
  set lamC : ℝ := κb
  have hlamA : 0 < lamA := zero_lt_one
  have hlamB : 0 < lamB := inv_pos.mpr hκc
  have hlamC : 0 < lamC := hκb
  have hka_eq : lamB / lamC = κa := by
    dsimp [lamB, lamC]
    rw [div_eq_mul_inv, ← mul_inv_rev, eq_comm]
    exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hprod)
  have hkb_eq : lamC / lamA = κb := by dsimp [lamA, lamC]; ring
  have hkc_eq : lamA / lamB = κc := by dsimp [lamA, lamB]; simp
  have hsf : IsSnellFagnanoPoint A B C F κa κb κc := ⟨rfl, rfl, rfl⟩
  have hmin := (snellFagnano_iff_pedal_minimizes_of_mem_interior hF hlamA hlamB hlamC).mp
    (by rw [hka_eq, hkb_eq, hkc_eq]; exact hsf)
  refine ⟨hs1, hs2, hs3, lamA, lamB, lamC, κa, κb, κc, hlamA, hlamB, hlamC, hκa, hκb, hκc,
    hprod, ?_, hsf, hmin⟩
  rw [refractionCoeffs_def, hka_eq, hkb_eq, hkc_eq]

/-- Weight inversion duality: inverting the stiffness weights `(lamA⁻¹, lamB⁻¹, lamC⁻¹)` inverts
the refraction coefficients `(κa⁻¹, κb⁻¹, κc⁻¹)`. -/
theorem refractionCoeffs_inv (lamA lamB lamC : ℝ) :
    refractionCoeffs lamA⁻¹ lamB⁻¹ lamC⁻¹ =
      ((refractionCoeffs lamA lamB lamC).1⁻¹,
       (refractionCoeffs lamA lamB lamC).2.1⁻¹,
       (refractionCoeffs lamA lamB lamC).2.2⁻¹) := by
  simp only [refractionCoeffs_def, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm]

/-- Cyclic angle swap duality: for `F` off the three sidelines of `ABC`, reversing the cyclic
order `B ↔ C` inverts the Snell--Fagnano sine ratios and exchanges the second and third
coefficients:
`IsSnellFagnanoPoint A B C F κa κb κc ↔ IsSnellFagnanoPoint A C B F κa⁻¹ κc⁻¹ κb⁻¹`. -/
theorem isSnellFagnanoPoint_swap_iff {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : F ∉ line[ℝ, B, C]) (hCA : F ∉ line[ℝ, C, A]) (hAB : F ∉ line[ℝ, A, B])
    (κa κb κc : ℝ) :
    IsSnellFagnanoPoint A B C F κa κb κc ↔ IsSnellFagnanoPoint A C B F κa⁻¹ κc⁻¹ κb⁻¹ := by
  have hne := ne_of_affineIndependent' hABC
  have hsFCA : Real.sin (∠ F C A) ≠ 0 := (sin_angle_pos_of_notMem_line' hne.2.2 hCA).ne'
  have hsFBA : Real.sin (∠ F B A) ≠ 0 :=
    (sin_angle_pos_of_notMem_line' hne.1.symm (by rwa [Set.pair_comm])).ne'
  have hsFAB : Real.sin (∠ F A B) ≠ 0 := (sin_angle_pos_of_notMem_line' hne.1 hAB).ne'
  have hsFCB : Real.sin (∠ F C B) ≠ 0 :=
    (sin_angle_pos_of_notMem_line' hne.2.1.symm (by rwa [Set.pair_comm])).ne'
  have hsFBC : Real.sin (∠ F B C) ≠ 0 := (sin_angle_pos_of_notMem_line' hne.2.1 hBC).ne'
  have hsFAC : Real.sin (∠ F A C) ≠ 0 :=
    (sin_angle_pos_of_notMem_line' hne.2.2.symm (by rwa [Set.pair_comm])).ne'
  have hinv {x y k : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : x / y = k ↔ y / x = k⁻¹ := by
    constructor
    · rintro rfl
      rw [inv_div]
    · intro h
      have hk : k ≠ 0 := fun hk0 ↦ by rw [hk0, inv_zero] at h; exact div_ne_zero hy hx h
      rw [← inv_inv k, ← h, inv_div]
  simp only [isSnellFagnanoPoint_iff]
  rw [hinv hsFCA hsFBA, hinv hsFAB hsFCB, hinv hsFBC hsFAC]
  tauto

/-- Inverse weighted minimization duality: for `F ∈ T.interior` and `lamA, lamB, lamC > 0`, `F`
satisfies the inverted Snell--Fagnano equations
`((lamB / lamC)⁻¹, (lamC / lamA)⁻¹, (lamA / lamB)⁻¹)`
if and only if its pedal triangle minimizes `weightedTrianglePerimeter lamA⁻¹ lamB⁻¹ lamC⁻¹`. -/
theorem snellFagnano_inv_iff_pedal_minimizes_inv_of_mem_interior
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ T.interior)
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC) :
    IsSnellFagnanoPoint (T.points 0) (T.points 1) (T.points 2) F
      (lamB / lamC)⁻¹ (lamC / lamA)⁻¹ (lamA / lamB)⁻¹ ↔
      ∀ X ∈ line[ℝ, T.points 1, T.points 2],
        ∀ Y ∈ line[ℝ, T.points 2, T.points 0],
        ∀ Z ∈ line[ℝ, T.points 0, T.points 1],
          weightedTrianglePerimeter lamA⁻¹ lamB⁻¹ lamC⁻¹
            (lineFoot (T.points 1) (T.points 2) F)
            (lineFoot (T.points 2) (T.points 0) F)
            (lineFoot (T.points 0) (T.points 1) F) ≤
            weightedTrianglePerimeter lamA⁻¹ lamB⁻¹ lamC⁻¹ X Y Z := by
  rw [show (lamB / lamC)⁻¹ = lamB⁻¹ / lamC⁻¹ by simp [div_eq_mul_inv, mul_comm],
    show (lamC / lamA)⁻¹ = lamC⁻¹ / lamA⁻¹ by simp [div_eq_mul_inv, mul_comm],
    show (lamA / lamB)⁻¹ = lamA⁻¹ / lamB⁻¹ by simp [div_eq_mul_inv, mul_comm]]
  exact snellFagnano_iff_pedal_minimizes_of_mem_interior hF
    (inv_pos.mpr hlamA) (inv_pos.mpr hlamB) (inv_pos.mpr hlamC)

end SnellFagnanoPoint

end Papers.arxiv_2512_02236

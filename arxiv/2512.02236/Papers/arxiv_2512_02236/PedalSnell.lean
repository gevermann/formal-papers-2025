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

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Euclidean.BarycentricLine

/-!
# Pedal Triangles, Snell--Fagnano Variational Principle, and Normal Concurrency

This module formalizes the pedal projection, weighted Fagnano variational formulation, and
side-normal concurrency criterion from Maxim Arnold and Jaewoo Park, *Snell meets Fagnano.
Path optimization through an imperfect mirror.*, `arXiv:2512.02236`:

1. **Pedal projection & pedal triangle**:
   `lineFoot`, its characterization and dot-product formula, `pedalVertices`, pairwise distinctness
   off the sidelines, and strict betweenness (`Sbtw`) on each side for interior points of an acute
   triangle `IsAcuteTriangle`.
2. **Weighted Fagnano problem & refraction coefficients**:
   `weightedTrianglePerimeter`, `refractionCoeffs`, `prod_refractionCoeffs`, the global
   variational equivalence `weightedTrianglePerimeter_isMinOn_iff` between weighted perimeter
   minimization on the sidelines and the vector Snell equilibrium equations, and derivation of the
   Snell sine-ratio equations.
3. **Side-normal concurrency & statement discrepancy note**:
   `sideNormalLine`, the exact Carnot/Ceva polynomial identity `carnot_ceva_identity`,
   concurrency equivalences (`existsUnique_mem_sideNormalLine_iff`,
   `existsUnique_mem_sideNormalLine_iff_carnot`), signed vs. unsigned normal sine-ratio equivalence
   (`existsUnique_mem_sideNormalLine_iff_eta_prod_eq_one`, `opposite_side_signs_of_mem_interior`),
   and an explicit acute-triangle strictly-inscribed counterexample
   `lmPoint_unsigned_ratio_counterexample` showing that unsigned `η_a * η_b * η_c = 1` does not
   imply concurrency without the opposite-side separation condition.

Lemma `\label{lm:SFpoint}` and the duality remarks continue in `PedalSnellCharacterizations`.

## Main declarations

* `EuclideanGeometry.lineFoot`, `EuclideanGeometry.pedalVertices`,
  `EuclideanGeometry.IsAcuteTriangle`, `EuclideanGeometry.pairwise_ne_pedalVertices`,
  `EuclideanGeometry.sbtw_lineFoot_of_isAcute_of_mem_interior`.
* `EuclideanGeometry.weightedTrianglePerimeter`, `EuclideanGeometry.refractionCoeffs`,
  `EuclideanGeometry.prod_refractionCoeffs`,
  `EuclideanGeometry.weightedTrianglePerimeter_isMinOn_iff`,
  `EuclideanGeometry.snell_sine_ratios_of_isMinOn`.
* `EuclideanGeometry.sideNormalLine`, `EuclideanGeometry.carnot_ceva_identity`,
  `EuclideanGeometry.existsUnique_mem_sideNormalLine_iff`,
  `EuclideanGeometry.existsUnique_mem_sideNormalLine_iff_carnot`,
  `EuclideanGeometry.existsUnique_mem_sideNormalLine_iff_eta_prod_eq_one`,
  `EuclideanGeometry.opposite_side_signs_of_mem_interior`,
  `EuclideanGeometry.lmPoint_unsigned_ratio_counterexample`.

## Source correspondence

* `OBSOLETE.tex` (lines 290--343):
  - Problem `\label{prb:Fagngno}` and `\eqref{eq:lambdakappa}`: `weightedTrianglePerimeter`,
    `refractionCoeffs`, `prod_refractionCoeffs`, `weightedTrianglePerimeter_isMinOn_iff`,
    `snell_sine_ratios_of_isMinOn`.
  - Lemma `\label{lm:point}`: `sideNormalLine`, `carnot_ceva_identity`,
    `existsUnique_mem_sideNormalLine_iff`, `existsUnique_mem_sideNormalLine_iff_carnot`,
    `existsUnique_mem_sideNormalLine_iff_eta_prod_eq_one`,
    `opposite_side_signs_of_mem_interior`, `lmPoint_unsigned_ratio_counterexample`.

## Formalization Notes

* In Lemma `\label{lm:point}` (lines 319--340), the statement defines `η_a, η_b, η_c` using
  unsigned sine ratios without requiring the normals `h_a, h_b, h_c` to separate the opposite
  vertices of `A'B'C'` (or equivalently, that the concurrence point lies in the interior of
  `A'B'C'`). Without that opposite-side sign condition (`p_i * q_i < 0`), `η_a * η_b * η_c = 1`
  holds even when `h_a, h_b, h_c` do not concur (`lmPoint_unsigned_ratio_counterexample`). The
  repaired equivalence `existsUnique_mem_sideNormalLine_iff_eta_prod_eq_one` adds the
  opposite-side condition, which holds automatically when the normals concur in the interior of
  `A'B'C'` (`opposite_side_signs_of_mem_interior`).
-/

public section

open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

/-! ### Private planar, affine, and angle helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]
  ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]
  simp

private lemma affineIndependent_rotate {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![B, C, A] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hcomp : ![A, B, C] ∘ σ = ![B, C, A] := by ext i; fin_cases i <;> rfl
  exact hcomp ▸ hABC.comp_embedding σ.toEmbedding

private lemma affineIndependent_swap {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![A, C, B] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![0, 2, 1], ![0, 2, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hcomp : ![A, B, C] ∘ σ = ![A, C, B] := by ext i; fin_cases i <;> rfl
  exact hcomp ▸ hABC.comp_embedding σ.toEmbedding

private lemma ne_of_affineIndependent {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : A ≠ B ∧ B ≠ C ∧ C ≠ A :=
  ⟨hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1),
    hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2),
    hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0)⟩

private lemma planarCross_sides_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) : planarCross (C - B) (A - C) ≠ 0 := by
  have hne := (planarCross_ne_zero_iff_affineIndependent A B C).mpr hABC
  have hid : planarCross (C - B) (A - C) = planarCross (B - A) (C - A) := by
    simp only [planarCross_def, PiLp.sub_apply]
    ring
  rwa [hid]

private lemma mem_line_iff_exists_smul {p q x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, x = p + t • (q - p) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]⟩

private lemma inter_lines_eq_vertex {A B C X : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : X ∈ line[ℝ, B, C]) (hCA : X ∈ line[ℝ, C, A]) : X = C := by
  have hCB : X ∈ line[ℝ, C, B] := by rwa [Set.pair_comm]
  rcases mem_line_iff_exists_smul.mp hCB with ⟨s, hs⟩
  rcases mem_line_iff_exists_smul.mp hCA with ⟨t, ht⟩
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

private lemma eq_zero_of_inner_pair_eq_zero {u v w : EuclideanSpace ℝ (Fin 2)}
    (huv : planarCross u v ≠ 0) (hwu : ⟪w, u⟫ = 0) (hwv : ⟪w, v⟫ = 0) : w = 0 := by
  rw [fin2_inner_eq] at hwu hwv
  rw [planarCross_def] at huv
  have hw0 : (u 0 * v 1 - u 1 * v 0) * w 0 = 0 := by linear_combination v 1 * hwu - u 1 * hwv
  have hw1 : (u 0 * v 1 - u 1 * v 0) * w 1 = 0 := by linear_combination -v 0 * hwu + u 0 * hwv
  have h0 : w 0 = 0 := (mul_eq_zero.mp hw0).resolve_left huv
  have h1 : w 1 = 0 := (mul_eq_zero.mp hw1).resolve_left huv
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma eq_smul_rot90_of_inner_eq_zero {d v : EuclideanSpace ℝ (Fin 2)}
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

private lemma mem_interior_triangle_weights {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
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

private lemma not_collinear_of_notMem_line {p q F : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hF : F ∉ line[ℝ, p, q]) :
    ¬Collinear ℝ ({F, p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  exact hF (hcol.mem_affineSpan_of_mem_of_ne
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (Set.mem_insert _ _) hpq)

private lemma sin_angle_pos_of_notMem_line {p q F : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hF : F ∉ line[ℝ, p, q]) :
    0 < Real.sin (∠ F p q) :=
  sin_pos_of_not_collinear (not_collinear_of_notMem_line hpq hF)

private lemma sin_angle_smul_left {u v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : t ≠ 0)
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

private lemma norm_sub_subgradient {u w : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ⟪(‖u‖⁻¹) • u, w - u⟫ ≤ ‖w‖ - ‖u‖ := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖(‖u‖⁻¹) • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hcs : ⟪(‖u‖⁻¹) • u, w⟫ ≤ ‖w‖ := by
    simpa [hunit] using real_inner_le_norm ((‖u‖⁻¹) • u) w
  have hself : ⟪(‖u‖⁻¹) • u, u⟫ = ‖u‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  rw [inner_sub_right, hself]
  linarith

private lemma norm_first_variation_eq_zero {u v d : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hmin : ∀ t : ℝ, lam₁ * ‖u‖ + lam₂ * ‖v‖ ≤ lam₁ * ‖u + t • d‖ + lam₂ * ‖v + t • d‖) :
    lam₁ * (⟪u, d⟫ / ‖u‖) + lam₂ * (⟪v, d⟫ / ‖v‖) = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_err (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) (t : ℝ) :
      |‖x + t • d‖ - ‖x‖ - t * (⟪x, d⟫ / ‖x‖)| ≤
        ((2 * ‖d‖ ^ 2) / ‖x‖) * t ^ 2 := by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hden : 0 < ‖x + t • d‖ + ‖x‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hx_pos
    have hsq : ‖x + t • d‖ ^ 2 - ‖x‖ ^ 2 = 2 * t * ⟪x, d⟫ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
      ring
    have hid : ‖x + t • d‖ - ‖x‖ = (2 * t * ⟪x, d⟫ + t ^ 2 * ‖d‖ ^ 2) / (‖x + t • d‖ + ‖x‖) :=
      eq_div_of_mul_eq hden.ne' (by linarith)
    have herr : ‖x + t • d‖ - ‖x‖ - t * (⟪x, d⟫ / ‖x‖) =
        (t * ⟪x, d⟫ * (‖x‖ - ‖x + t • d‖) + t ^ 2 * ‖d‖ ^ 2 * ‖x‖) /
          (‖x‖ * (‖x + t • d‖ + ‖x‖)) := by
      rw [hid]
      field_simp [hx_pos.ne', hden.ne']
      ring
    have htri : |‖x‖ - ‖x + t • d‖| ≤ |t| * ‖d‖ := by
      have h1 : ‖x‖ - ‖x + t • d‖ ≤ ‖t • d‖ := by
        have hsub := norm_sub_le (x + t • d) (t • d)
        rw [add_sub_cancel_right] at hsub
        linarith
      have h2 : ‖x + t • d‖ - ‖x‖ ≤ ‖t • d‖ := by
        have := norm_add_le x (t • d)
        linarith
      rw [norm_smul, Real.norm_eq_abs] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcs : |⟪x, d⟫| ≤ ‖x‖ * ‖d‖ := abs_real_inner_le_norm x d
    have hnum : |t * ⟪x, d⟫ * (‖x‖ - ‖x + t • d‖) + t ^ 2 * ‖d‖ ^ 2 * ‖x‖| ≤
        2 * t ^ 2 * ‖d‖ ^ 2 * ‖x‖ := by
      calc |t * ⟪x, d⟫ * (‖x‖ - ‖x + t • d‖) + t ^ 2 * ‖d‖ ^ 2 * ‖x‖|
          ≤ |t * ⟪x, d⟫ * (‖x‖ - ‖x + t • d‖)| + |t ^ 2 * ‖d‖ ^ 2 * ‖x‖| := abs_add_le _ _
        _ = |t| * |⟪x, d⟫| * |‖x‖ - ‖x + t • d‖| + t ^ 2 * ‖d‖ ^ 2 * ‖x‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
              abs_of_nonneg (sq_nonneg ‖d‖), abs_of_nonneg hx_pos.le]
        _ ≤ |t| * (‖x‖ * ‖d‖) * (|t| * ‖d‖) + t ^ 2 * ‖d‖ ^ 2 * ‖x‖ := by
            gcongr
        _ = 2 * t ^ 2 * ‖d‖ ^ 2 * ‖x‖ := by rw [← sq_abs t]; ring
    have hden_ge : ‖x‖ ^ 2 ≤ ‖x‖ * (‖x + t • d‖ + ‖x‖) := by
      nlinarith [norm_nonneg (x + t • d)]
    rw [herr, abs_div, abs_of_pos (mul_pos hx_pos hden)]
    calc |t * ⟪x, d⟫ * (‖x‖ - ‖x + t • d‖) + t ^ 2 * ‖d‖ ^ 2 * ‖x‖| /
          (‖x‖ * (‖x + t • d‖ + ‖x‖))
        ≤ (2 * t ^ 2 * ‖d‖ ^ 2 * ‖x‖) / (‖x‖ ^ 2) :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hx_pos) hden_ge
      _ = ((2 * ‖d‖ ^ 2) / ‖x‖) * t ^ 2 := by field_simp [hx_pos.ne']
  set c := lam₁ * (⟪u, d⟫ / ‖u‖) + lam₂ * (⟪v, d⟫ / ‖v‖)
  set M := lam₁ * ((2 * ‖d‖ ^ 2) / ‖u‖) + lam₂ * ((2 * ‖d‖ ^ 2) / ‖v‖)
  have hM : 0 ≤ M := by positivity
  have hbound : ∀ t : ℝ, 0 ≤ t * c + M * t ^ 2 := by
    intro t
    have h1 := (abs_le.mp (hnorm_err u hu t)).2
    have h2 := (abs_le.mp (hnorm_err v hv t)).2
    have hm := hmin t
    nlinarith
  by_contra hc
  set t := -c / (2 * M + 2)
  have hden2 : 0 < 2 * M + 2 := by linarith
  have hneg : t * c + M * t ^ 2 < 0 := by
    have hval : t * c + M * t ^ 2 = -(c ^ 2 * (M + 2)) / (2 * M + 2) ^ 2 := by
      dsimp [t]
      field_simp [hden2.ne']
      ring
    rw [hval]
    have hnum : 0 < c ^ 2 * (M + 2) := mul_pos (sq_pos_of_ne_zero hc) (by linarith)
    have hden_sq : 0 < (2 * M + 2) ^ 2 := sq_pos_of_pos hden2
    rw [neg_div]
    linarith [div_pos hnum hden_sq]
  linarith [hbound t]

/-! ### Section 1: Pedal Projection and Pedal Triangle -/

section PedalProjection

/-- The orthogonal foot (pedal projection) of `x` onto the line through `p` and `q` in `ℝ²`. -/
noncomputable def lineFoot (p q x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (line[ℝ, p, q]).direction.starProjection (x - p) + p

/-- Definitional unfolding of `EuclideanGeometry.lineFoot`. -/
theorem lineFoot_def (p q x : EuclideanSpace ℝ (Fin 2)) :
    lineFoot p q x = (line[ℝ, p, q]).direction.starProjection (x - p) + p := by rfl

/-- The pedal foot `lineFoot p q x` always belongs to the affine line `line[ℝ, p, q]`. -/
theorem lineFoot_mem_line (p q x : EuclideanSpace ℝ (Fin 2)) :
    lineFoot p q x ∈ line[ℝ, p, q] := by
  rw [lineFoot_def]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.starProjection_apply_mem _ _) (left_mem_affineSpan_pair ℝ p q)

/-- The residual `x - lineFoot p q x` is orthogonal to the direction `q - p`. -/
theorem inner_sub_lineFoot_eq_zero (p q x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - lineFoot p q x, q - p⟫ = 0 := by
  have hres : x - lineFoot p q x ∈ (line[ℝ, p, q]).directionᗮ := by
    rw [lineFoot_def, show x - ((line[ℝ, p, q]).direction.starProjection (x - p) + p) =
      (x - p) - (line[ℝ, p, q]).direction.starProjection (x - p) by abel]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hdir : q - p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)
  exact Submodule.inner_left_of_mem_orthogonal hdir hres

/-- Characterization of the pedal foot `lineFoot p q x = y`: `y` lies on `line[ℝ, p, q]` and
`x - y` is orthogonal to `q - p`. -/
theorem lineFoot_eq_iff (p q x y : EuclideanSpace ℝ (Fin 2)) :
    lineFoot p q x = y ↔ y ∈ line[ℝ, p, q] ∧ ⟪x - y, q - p⟫ = 0 := by
  constructor
  · rintro rfl
    exact ⟨lineFoot_mem_line p q x, inner_sub_lineFoot_eq_zero p q x⟩
  · rintro ⟨hy, horth⟩
    have hd_dir : lineFoot p q x - y ∈ (line[ℝ, p, q]).direction :=
      AffineSubspace.vsub_mem_direction (lineFoot_mem_line p q x) hy
    rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hd_dir
    rcases hd_dir with ⟨t, ht⟩
    have horth_d : ⟪lineFoot p q x - y, q - p⟫ = 0 := by
      have h1 := inner_sub_lineFoot_eq_zero p q x
      rw [show lineFoot p q x - y = (x - y) - (x - lineFoot p q x) by abel,
        inner_sub_left, horth, h1, sub_zero]
    have hnorm : ⟪lineFoot p q x - y, lineFoot p q x - y⟫ = 0 := by
      calc ⟪lineFoot p q x - y, lineFoot p q x - y⟫
          = ⟪t • (q -ᵥ p), lineFoot p q x - y⟫ := by rw [← ht]
        _ = t * ⟪q - p, lineFoot p q x - y⟫ := by rw [real_inner_smul_left, vsub_eq_sub]
        _ = 0 := by rw [real_inner_comm, horth_d, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)

/-- Swapping the two line endpoints leaves `lineFoot` unchanged. -/
theorem lineFoot_comm (p q x : EuclideanSpace ℝ (Fin 2)) :
    lineFoot p q x = lineFoot q p x := by
  rw [lineFoot_eq_iff, Set.pair_comm]
  refine ⟨lineFoot_mem_line q p x, ?_⟩
  rw [show q - p = -(p - q) by abel, inner_neg_right, inner_sub_lineFoot_eq_zero, neg_zero]

/-- Explicit dot-product formula for `lineFoot p q x` when `p ≠ q`. -/
theorem lineFoot_eq_add_smul {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineFoot p q x = p + (⟪x - p, q - p⟫ / ‖q - p‖ ^ 2) • (q - p) := by
  rw [lineFoot_eq_iff]
  have hnorm : ‖q - p‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
  refine ⟨mem_line_iff_exists_smul.mpr ⟨_, rfl⟩, ?_⟩
  rw [show x - (p + (⟪x - p, q - p⟫ / ‖q - p‖ ^ 2) • (q - p)) =
    (x - p) - (⟪x - p, q - p⟫ / ‖q - p‖ ^ 2) • (q - p) by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm, sub_self]

/-- A point equals its own pedal projection onto `line[ℝ, p, q]` if and only if it lies on
`line[ℝ, p, q]`. -/
theorem lineFoot_eq_self_iff (p q x : EuclideanSpace ℝ (Fin 2)) :
    lineFoot p q x = x ↔ x ∈ line[ℝ, p, q] := by
  simp [lineFoot_eq_iff]

/-- The three pedal vertices of `F` with respect to triangle `(A, B, C)` in `ℝ²`. -/
noncomputable def pedalVertices (A B C F : EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![lineFoot B C F, lineFoot C A F, lineFoot A B F]

/-- Definitional unfolding of `EuclideanGeometry.pedalVertices`. -/
theorem pedalVertices_def (A B C F : EuclideanSpace ℝ (Fin 2)) :
    pedalVertices A B C F = ![lineFoot B C F, lineFoot C A F, lineFoot A B F] := by rfl

/-- Zeroth vertex `lineFoot B C F` of `pedalVertices A B C F`. -/
@[simp, grind =]
theorem pedalVertices_zero (A B C F : EuclideanSpace ℝ (Fin 2)) :
    pedalVertices A B C F 0 = lineFoot B C F := by rfl

/-- First vertex `lineFoot C A F` of `pedalVertices A B C F`. -/
@[simp, grind =]
theorem pedalVertices_one (A B C F : EuclideanSpace ℝ (Fin 2)) :
    pedalVertices A B C F 1 = lineFoot C A F := by rfl

/-- Second vertex `lineFoot A B F` of `pedalVertices A B C F`. -/
@[simp, grind =]
theorem pedalVertices_two (A B C F : EuclideanSpace ℝ (Fin 2)) :
    pedalVertices A B C F 2 = lineFoot A B F := by rfl

private lemma lineFoot_ne_adjacent_of_notMem_line {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hBC : F ∉ line[ℝ, B, C]) :
    lineFoot B C F ≠ lineFoot C A F := by
  intro heq
  have hC : lineFoot B C F = C := inter_lines_eq_vertex hABC
    (lineFoot_mem_line B C F) (heq ▸ lineFoot_mem_line C A F)
  have h1 : ⟪F - C, B - C⟫ = 0 := by
    have := inner_sub_lineFoot_eq_zero B C F
    rw [hC, show C - B = -(B - C) by abel, inner_neg_right, neg_eq_zero] at this
    exact this
  have h2 : ⟪F - C, A - C⟫ = 0 := by
    have := inner_sub_lineFoot_eq_zero C A F
    rwa [← heq, hC] at this
  have hFC : F - C = 0 := eq_zero_of_inner_pair_eq_zero
    ((planarCross_ne_zero_iff_affineIndependent C A B).mpr
      (affineIndependent_rotate (affineIndependent_rotate hABC))) h2 h1
  exact hBC (sub_eq_zero.mp hFC ▸ right_mem_affineSpan_pair ℝ B C)

/-- When `A, B, C` are affinely independent and `F` lies off all three sidelines `BC, CA, AB`,
the three pedal vertices are pairwise distinct. -/
theorem pairwise_ne_pedalVertices {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hBC : F ∉ line[ℝ, B, C]) (hCA : F ∉ line[ℝ, C, A]) (hAB : F ∉ line[ℝ, A, B]) :
    Pairwise fun i j ↦ pedalVertices A B C F i ≠ pedalVertices A B C F j := by
  have h01 : lineFoot B C F ≠ lineFoot C A F :=
    lineFoot_ne_adjacent_of_notMem_line hABC hBC
  have h12 : lineFoot C A F ≠ lineFoot A B F :=
    lineFoot_ne_adjacent_of_notMem_line (affineIndependent_rotate hABC) hCA
  have h20 : lineFoot A B F ≠ lineFoot B C F :=
    lineFoot_ne_adjacent_of_notMem_line (affineIndependent_rotate (affineIndependent_rotate hABC))
      hAB
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h20.symm
  · exact h01.symm
  · exact (hij rfl).elim
  · exact h12
  · exact h20
  · exact h12.symm
  · exact (hij rfl).elim

/-- A planar triangle `T` is acute if all three interior angles are strictly less than `π / 2`. -/
def IsAcuteTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∠ (T.points 1) (T.points 0) (T.points 2) < Real.pi / 2 ∧
  ∠ (T.points 2) (T.points 1) (T.points 0) < Real.pi / 2 ∧
  ∠ (T.points 0) (T.points 2) (T.points 1) < Real.pi / 2

/-- Definitional unfolding of `EuclideanGeometry.IsAcuteTriangle`. -/
theorem isAcuteTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAcuteTriangle T =
      (∠ (T.points 1) (T.points 0) (T.points 2) < Real.pi / 2 ∧
       ∠ (T.points 2) (T.points 1) (T.points 0) < Real.pi / 2 ∧
       ∠ (T.points 0) (T.points 2) (T.points 1) < Real.pi / 2) := by rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsAcuteTriangle`. -/
@[simp, grind =]
theorem isAcuteTriangle_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsAcuteTriangle T ↔
      ∠ (T.points 1) (T.points 0) (T.points 2) < Real.pi / 2 ∧
      ∠ (T.points 2) (T.points 1) (T.points 0) < Real.pi / 2 ∧
      ∠ (T.points 0) (T.points 2) (T.points 1) < Real.pi / 2 := by rfl

/-- Inner-product characterization of `EuclideanGeometry.IsAcuteTriangle`. -/
theorem isAcuteTriangle_iff_inner_pos {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsAcuteTriangle T ↔
      0 < ⟪T.points 1 - T.points 0, T.points 2 - T.points 0⟫ ∧
      0 < ⟪T.points 2 - T.points 1, T.points 0 - T.points 1⟫ ∧
      0 < ⟪T.points 0 - T.points 2, T.points 1 - T.points 2⟫ := by
  have hconv (u v w : EuclideanSpace ℝ (Fin 2)) :
      ∠ v u w < Real.pi / 2 ↔ 0 < ⟪v - u, w - u⟫ := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← not_le, ← not_le,
      InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
  simp only [isAcuteTriangle_iff, hconv]

/-- Every point in the interior of a planar triangle `T` lies off all three sidelines. -/
theorem notMem_sidelines_of_mem_interior {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ T.interior) :
    F ∉ line[ℝ, T.points 1, T.points 2] ∧
    F ∉ line[ℝ, T.points 2, T.points 0] ∧
    F ∉ line[ℝ, T.points 0, T.points 1] := by
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hFeq⟩ := mem_interior_triangle_weights hF
  have hABC := triangle_affineIndependent T
  have haux : ∀ (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ),
      AffineIndependent ℝ ![P₀, P₁, P₂] → 0 < a → a + b + c = 1 →
      F = a • P₀ + b • P₁ + c • P₂ → F ∉ line[ℝ, P₁, P₂] := by
    intro P₀ P₁ P₂ a b c hind ha habc hpt hmem
    rcases mem_line_iff_exists_smul.mp hmem with ⟨t, ht⟩
    have hb1 : F = baryPoint P₀ P₁ P₂ a b c := by
      rw [baryPoint_eq_linear_combination _ _ _ (by linarith), habc, inv_one, one_mul, one_mul,
        one_mul, hpt]
    have hb2 : F = baryPoint P₀ P₁ P₂ 0 (1 - t) t := by
      have h1 : (0 : ℝ) + (1 - t) + t = 1 := by ring
      rw [baryPoint_eq_linear_combination _ _ _ (by rw [h1]; exact one_ne_zero), h1, inv_one,
        one_mul, zero_smul, zero_add, one_mul, one_mul, ht]
      module
    rcases (baryPoint_eq_baryPoint_iff hind (by linarith) (by ring_nf; exact one_ne_zero)).mp
      (hb1.symm.trans hb2) with ⟨k, _, hk0, _, _⟩
    linarith
  refine ⟨haux _ _ _ w₀ w₁ w₂ hABC hw₀ hsum hFeq,
    haux _ _ _ w₁ w₂ w₀ (affineIndependent_rotate hABC) hw₁ (by linarith) (by rw [hFeq]; abel),
    haux _ _ _ w₂ w₀ w₁ (affineIndependent_rotate (affineIndependent_rotate hABC)) hw₂
      (by linarith) (by rw [hFeq]; abel)⟩

private lemma sbtw_lineFoot_of_weights {A B C F : EuclideanSpace ℝ (Fin 2)}
    (hBC : B ≠ C) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hF : F = w₀ • A + w₁ • B + w₂ • C)
    (hB : 0 < ⟪A - B, C - B⟫) (hC : 0 < ⟪A - C, B - C⟫) :
    Sbtw ℝ B (lineFoot B C F) C := by
  have hnorm_pos : 0 < ‖C - B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBC.symm))
  have hFB : F - B = w₀ • (A - B) + w₂ • (C - B) := by
    calc F - B = (w₀ • A + w₁ • B + w₂ • C) - (w₀ + w₁ + w₂) • B := by
          rw [hF, hsum, one_smul]
      _ = w₀ • (A - B) + w₂ • (C - B) := by module
  have hCF : C - F = w₀ • (C - A) + w₁ • (C - B) := by
    calc C - F = (w₀ + w₁ + w₂) • C - (w₀ • A + w₁ • B + w₂ • C) := by
          rw [hF, hsum, one_smul]
      _ = w₀ • (C - A) + w₁ • (C - B) := by module
  have ht_pos : 0 < ⟪F - B, C - B⟫ / ‖C - B‖ ^ 2 := by
    rw [hFB, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact div_pos (add_pos (mul_pos hw₀ hB) (mul_pos hw₂ hnorm_pos)) hnorm_pos
  have ht_lt : ⟪F - B, C - B⟫ / ‖C - B‖ ^ 2 < 1 := by
    have hdiff : ‖C - B‖ ^ 2 - ⟪F - B, C - B⟫ = ⟪C - F, C - B⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]
      congr 1
      abel
    have hpos : 0 < ⟪C - F, C - B⟫ := by
      rw [hCF, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        show ⟪C - A, C - B⟫ = ⟪A - C, B - C⟫ by
          rw [show C - A = -(A - C) by abel, show C - B = -(B - C) by abel, inner_neg_neg]]
      exact add_pos (mul_pos hw₀ hC) (mul_pos hw₁ hnorm_pos)
    rw [div_lt_one hnorm_pos]
    linarith
  have hfoot : lineFoot B C F = AffineMap.lineMap B C (⟪F - B, C - B⟫ / ‖C - B‖ ^ 2) := by
    rw [lineFoot_eq_add_smul hBC, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]
  rw [hfoot, sbtw_lineMap_iff]
  exact ⟨hBC, ht_pos, ht_lt⟩

/-- For an acute triangle `T` and an interior point `F ∈ T.interior`, each pedal foot lies strictly
between the two endpoints of its side (`Sbtw`). -/
theorem sbtw_lineFoot_of_isAcute_of_mem_interior
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T)
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ T.interior) :
    Sbtw ℝ (T.points 1) (lineFoot (T.points 1) (T.points 2) F) (T.points 2) ∧
    Sbtw ℝ (T.points 2) (lineFoot (T.points 2) (T.points 0) F) (T.points 0) ∧
    Sbtw ℝ (T.points 0) (lineFoot (T.points 0) (T.points 1) F) (T.points 1) := by
  obtain ⟨hA, hB, hC⟩ := isAcuteTriangle_iff_inner_pos.mp hT
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hFeq⟩ := mem_interior_triangle_weights hF
  obtain ⟨hAB, hBC, hCA⟩ := ne_of_affineIndependent (triangle_affineIndependent T)
  have hA' : 0 < ⟪T.points 2 - T.points 0, T.points 1 - T.points 0⟫ := by rwa [real_inner_comm]
  have hB' : 0 < ⟪T.points 0 - T.points 1, T.points 2 - T.points 1⟫ := by rwa [real_inner_comm]
  have hC' : 0 < ⟪T.points 1 - T.points 2, T.points 0 - T.points 2⟫ := by rwa [real_inner_comm]
  refine ⟨sbtw_lineFoot_of_weights hBC hw₀ hw₁ hw₂ hsum hFeq hB' hC,
    sbtw_lineFoot_of_weights hCA hw₁ hw₂ hw₀ (by linarith) (by rw [hFeq]; abel) hC' hA,
    sbtw_lineFoot_of_weights hAB hw₂ hw₀ hw₁ (by linarith) (by rw [hFeq]; abel) hA' hB⟩

end PedalProjection

/-! ### Section 2: Problem 2 (`prb:Fagngno`, `eq:lambdakappa`) -/

section WeightedFagnano

/-- Weighted triangle perimeter `lamA * dist B' C' + lamB * dist C' A' + lamC * dist A' B'`. -/
noncomputable def weightedTrianglePerimeter (lamA lamB lamC : ℝ)
    (A' B' C' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lamA * dist B' C' + lamB * dist C' A' + lamC * dist A' B'

/-- Definitional function-level unfolding of `EuclideanGeometry.weightedTrianglePerimeter`. -/
theorem weightedTrianglePerimeter_def :
    weightedTrianglePerimeter = fun lamA lamB lamC A' B' C' ↦
      lamA * dist B' C' + lamB * dist C' A' + lamC * dist A' B' := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.weightedTrianglePerimeter`. -/
@[simp, grind =]
theorem weightedTrianglePerimeter_apply (lamA lamB lamC : ℝ)
    (A' B' C' : EuclideanSpace ℝ (Fin 2)) :
    weightedTrianglePerimeter lamA lamB lamC A' B' C' =
      lamA * dist B' C' + lamB * dist C' A' + lamC * dist A' B' := by rfl

/-- Swapping `B' ↔ C'` and `lamB ↔ lamC` preserves `weightedTrianglePerimeter`. -/
theorem weightedTrianglePerimeter_swap (lamA lamB lamC : ℝ)
    (A' B' C' : EuclideanSpace ℝ (Fin 2)) :
    weightedTrianglePerimeter lamA lamC lamB A' C' B' =
      weightedTrianglePerimeter lamA lamB lamC A' B' C' := by
  simp only [weightedTrianglePerimeter_apply, dist_comm C' B', dist_comm B' A', dist_comm A' C']
  ring

/-- Cyclic rotation of vertices and weights preserves `weightedTrianglePerimeter`. -/
theorem weightedTrianglePerimeter_rotate (lamA lamB lamC : ℝ)
    (A' B' C' : EuclideanSpace ℝ (Fin 2)) :
    weightedTrianglePerimeter lamB lamC lamA B' C' A' =
      weightedTrianglePerimeter lamA lamB lamC A' B' C' := by
  simp only [weightedTrianglePerimeter_apply]
  ring

/-- The Snell refraction coefficient triple `(κa, κb, κc) = (lamB / lamC, lamC / lamA,
lamA / lamB)` associated with stiffness weights `(lamA, lamB, lamC)`. -/
noncomputable def refractionCoeffs (lamA lamB lamC : ℝ) : ℝ × ℝ × ℝ :=
  (lamB / lamC, lamC / lamA, lamA / lamB)

/-- Definitional unfolding of `EuclideanGeometry.refractionCoeffs`. -/
theorem refractionCoeffs_def (lamA lamB lamC : ℝ) :
    refractionCoeffs lamA lamB lamC = (lamB / lamC, lamC / lamA, lamA / lamB) := by rfl

/-- First refraction coefficient `κa = lamB / lamC`. -/
@[simp, grind =]
theorem refractionCoeffs_fst (lamA lamB lamC : ℝ) :
    (refractionCoeffs lamA lamB lamC).1 = lamB / lamC := by rfl

/-- Second refraction coefficient `κb = lamC / lamA`. -/
@[simp, grind =]
theorem refractionCoeffs_snd_fst (lamA lamB lamC : ℝ) :
    (refractionCoeffs lamA lamB lamC).2.1 = lamC / lamA := by rfl

/-- Third refraction coefficient `κc = lamA / lamB`. -/
@[simp, grind =]
theorem refractionCoeffs_snd_snd (lamA lamB lamC : ℝ) :
    (refractionCoeffs lamA lamB lamC).2.2 = lamA / lamB := by rfl

/-- The product of the three refraction coefficients `(κa, κb, κc)` equals `1` when
`lamA, lamB, lamC ≠ 0`. -/
theorem prod_refractionCoeffs {lamA lamB lamC : ℝ}
    (hA : lamA ≠ 0) (hB : lamB ≠ 0) (hC : lamC ≠ 0) :
    (refractionCoeffs lamA lamB lamC).1 * (refractionCoeffs lamA lamB lamC).2.1 *
      (refractionCoeffs lamA lamB lamC).2.2 = 1 := by
  simp only [refractionCoeffs_fst, refractionCoeffs_snd_fst, refractionCoeffs_snd_snd]
  field_simp [hA, hB, hC]

private lemma equilibrium_of_isMinOn_single
    {p q A' B' C' : EuclideanSpace ℝ (Fin 2)}
    {lamA lamB lamC : ℝ} (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hA' : A' ∈ line[ℝ, p, q]) (hAB' : A' ≠ B') (hCA' : C' ≠ A')
    (hmin : ∀ X ∈ line[ℝ, p, q],
      weightedTrianglePerimeter lamA lamB lamC A' B' C' ≤
        weightedTrianglePerimeter lamA lamB lamC X B' C') :
    ⟪(lamC / dist A' B') • (A' - B') + (lamB / dist A' C') • (A' - C'), q - p⟫ = 0 := by
  have hu : A' - B' ≠ 0 := sub_ne_zero.mpr hAB'
  have hv : A' - C' ≠ 0 := sub_ne_zero.mpr hCA'.symm
  have h1d : ∀ t : ℝ, lamC * ‖A' - B'‖ + lamB * ‖A' - C'‖ ≤
      lamC * ‖(A' - B') + t • (q - p)‖ + lamB * ‖(A' - C') + t • (q - p)‖ := by
    intro t
    have hXt : A' + t • (q - p) ∈ line[ℝ, p, q] := by
      rcases mem_line_iff_exists_smul.mp hA' with ⟨s, rfl⟩
      exact mem_line_iff_exists_smul.mpr ⟨s + t, by module⟩
    have hm := hmin (A' + t • (q - p)) hXt
    simp only [weightedTrianglePerimeter_apply, dist_eq_norm] at hm
    rw [show C' - (A' + t • (q - p)) = -((A' - C') + t • (q - p)) by abel,
      show (A' + t • (q - p)) - B' = (A' - B') + t • (q - p) by abel,
      show C' - A' = -(A' - C') by abel, norm_neg, norm_neg] at hm
    linarith
  have hvar := norm_first_variation_eq_zero hu hv hlamC hlamB h1d
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, dist_eq_norm A' B',
    dist_eq_norm A' C', ← hvar]
  ring

/-- Variational equivalence for the weighted Fagnano problem: for positive stiffness weights
`(lamA, lamB, lamC)` and pairwise distinct points `A', B', C'` on the three sidelines
`BC, CA, AB`, `(A', B', C')` minimizes `weightedTrianglePerimeter` globally over
`line[ℝ, B, C] × line[ℝ, C, A] × line[ℝ, A, B]` if and only if the three Snell equilibrium
conditions hold. -/
theorem weightedTrianglePerimeter_isMinOn_iff
    {A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hA' : A' ∈ line[ℝ, B, C]) (hB' : B' ∈ line[ℝ, C, A]) (hC' : C' ∈ line[ℝ, A, B])
    (hAB' : A' ≠ B') (hBC' : B' ≠ C') (hCA' : C' ≠ A') :
    (∀ X ∈ line[ℝ, B, C], ∀ Y ∈ line[ℝ, C, A], ∀ Z ∈ line[ℝ, A, B],
      weightedTrianglePerimeter lamA lamB lamC A' B' C' ≤
        weightedTrianglePerimeter lamA lamB lamC X Y Z) ↔
    (⟪(lamC / dist A' B') • (A' - B') + (lamB / dist A' C') • (A' - C'), C - B⟫ = 0 ∧
     ⟪(lamA / dist B' C') • (B' - C') + (lamC / dist B' A') • (B' - A'), A - C⟫ = 0 ∧
     ⟪(lamB / dist C' A') • (C' - A') + (lamA / dist C' B') • (C' - B'), B - A⟫ = 0) := by
  constructor
  · intro hmin
    refine ⟨?_, ?_, ?_⟩
    · exact equilibrium_of_isMinOn_single hlamB hlamC hA' hAB' hCA' fun X hX ↦
        hmin X hX B' hB' C' hC'
    · exact equilibrium_of_isMinOn_single hlamC hlamA hB' hBC' hAB' fun Y hY ↦ by
        have hm := hmin A' hA' Y hY C' hC'
        rwa [← weightedTrianglePerimeter_rotate lamA lamB lamC A' B' C',
          ← weightedTrianglePerimeter_rotate lamA lamB lamC A' Y C'] at hm
    · exact equilibrium_of_isMinOn_single hlamA hlamB hC' hCA' hBC' fun Z hZ ↦ by
        have hm := hmin A' hA' B' hB' Z hZ
        rwa [← weightedTrianglePerimeter_rotate lamA lamB lamC A' B' C',
          ← weightedTrianglePerimeter_rotate lamB lamC lamA B' C' A',
          ← weightedTrianglePerimeter_rotate lamA lamB lamC A' B' Z,
          ← weightedTrianglePerimeter_rotate lamB lamC lamA B' Z A'] at hm
  · rintro ⟨heqA, heqB, heqC⟩ X hX Y hY Z hZ
    rcases mem_line_iff_exists_smul.mp hA' with ⟨sA, hsA⟩
    rcases mem_line_iff_exists_smul.mp hX with ⟨tA, htA⟩
    rcases mem_line_iff_exists_smul.mp hB' with ⟨sB, hsB⟩
    rcases mem_line_iff_exists_smul.mp hY with ⟨tB, htB⟩
    rcases mem_line_iff_exists_smul.mp hC' with ⟨sC, hsC⟩
    rcases mem_line_iff_exists_smul.mp hZ with ⟨tC, htC⟩
    have hXA : X - A' = (tA - sA) • (C - B) := by rw [htA, hsA]; module
    have hYB : Y - B' = (tB - sB) • (A - C) := by rw [htB, hsB]; module
    have hZC : Z - C' = (tC - sC) • (B - A) := by rw [htC, hsC]; module
    have hsub_A : ⟪(lamC / dist A' B') • (A' - B') + (lamB / dist A' C') • (A' - C'),
        X - A'⟫ = 0 := by
      rw [hXA, real_inner_smul_right, heqA, mul_zero]
    have hsub_B : ⟪(lamA / dist B' C') • (B' - C') + (lamC / dist B' A') • (B' - A'),
        Y - B'⟫ = 0 := by
      rw [hYB, real_inner_smul_right, heqB, mul_zero]
    have hsub_C : ⟪(lamB / dist C' A') • (C' - A') + (lamA / dist C' B') • (C' - B'),
        Z - C'⟫ = 0 := by
      rw [hZC, real_inner_smul_right, heqC, mul_zero]
    have h1 := norm_sub_subgradient (u := B' - C') (w := Y - Z) (sub_ne_zero.mpr hBC')
    have h2 := norm_sub_subgradient (u := C' - A') (w := Z - X) (sub_ne_zero.mpr hCA')
    have h3 := norm_sub_subgradient (u := A' - B') (w := X - Y) (sub_ne_zero.mpr hAB')
    simp only [← dist_eq_norm] at h1 h2 h3
    have hdBC : dist B' C' = dist C' B' := dist_comm B' C'
    have hdCA : dist C' A' = dist A' C' := dist_comm C' A'
    have hdAB : dist A' B' = dist B' A' := dist_comm A' B'
    have hcomb :
        lamA * (dist Y Z - dist B' C') + lamB * (dist Z X - dist C' A') +
          lamC * (dist X Y - dist A' B') ≥
        ⟪(lamC / dist A' B') • (A' - B') + (lamB / dist A' C') • (A' - C'), X - A'⟫ +
        ⟪(lamA / dist B' C') • (B' - C') + (lamC / dist B' A') • (B' - A'), Y - B'⟫ +
        ⟪(lamB / dist C' A') • (C' - A') + (lamA / dist C' B') • (C' - B'), Z - C'⟫ := by
      have hid1 : ⟪(dist B' C')⁻¹ • (B' - C'), (Y - Z) - (B' - C')⟫ =
          ⟪(dist B' C')⁻¹ • (B' - C'), Y - B'⟫ +
          ⟪(dist C' B')⁻¹ • (C' - B'), Z - C'⟫ := by
        rw [hdBC, show (Y - Z) - (B' - C') = (Y - B') - (Z - C') by abel,
          inner_sub_right, show C' - B' = -(B' - C') by abel, smul_neg, inner_neg_left]
        ring
      have hid2 : ⟪(dist C' A')⁻¹ • (C' - A'), (Z - X) - (C' - A')⟫ =
          ⟪(dist C' A')⁻¹ • (C' - A'), Z - C'⟫ +
          ⟪(dist A' C')⁻¹ • (A' - C'), X - A'⟫ := by
        rw [hdCA, show (Z - X) - (C' - A') = (Z - C') - (X - A') by abel,
          inner_sub_right, show A' - C' = -(C' - A') by abel, smul_neg, inner_neg_left]
        ring
      have hid3 : ⟪(dist A' B')⁻¹ • (A' - B'), (X - Y) - (A' - B')⟫ =
          ⟪(dist A' B')⁻¹ • (A' - B'), X - A'⟫ +
          ⟪(dist B' A')⁻¹ • (B' - A'), Y - B'⟫ := by
        rw [hdAB, show (X - Y) - (A' - B') = (X - A') - (Y - B') by abel,
          inner_sub_right, show B' - A' = -(A' - B') by abel, smul_neg, inner_neg_left]
        ring
      have hsum_eq :
          ⟪(lamC / dist A' B') • (A' - B') + (lamB / dist A' C') • (A' - C'), X - A'⟫ +
          ⟪(lamA / dist B' C') • (B' - C') + (lamC / dist B' A') • (B' - A'), Y - B'⟫ +
          ⟪(lamB / dist C' A') • (C' - A') + (lamA / dist C' B') • (C' - B'), Z - C'⟫ =
          lamA * ⟪(dist B' C')⁻¹ • (B' - C'), (Y - Z) - (B' - C')⟫ +
          lamB * ⟪(dist C' A')⁻¹ • (C' - A'), (Z - X) - (C' - A')⟫ +
          lamC * ⟪(dist A' B')⁻¹ • (A' - B'), (X - Y) - (A' - B')⟫ := by
        rw [hid1, hid2, hid3]
        simp only [inner_add_left, real_inner_smul_left, div_eq_mul_inv]
        ring
      rw [hsum_eq]
      nlinarith
    rw [hsub_A, hsub_B, hsub_C, add_zero, add_zero] at hcomb
    simp only [weightedTrianglePerimeter_apply]
    linarith

/-- Exact sine of the angle between the normal `rot90 (q - p)` at `x` and the segment `x y`. -/
theorem sin_normal_angle_eq (p q x y : EuclideanSpace ℝ (Fin 2))
    (hpq : p ≠ q) (hxy : x ≠ y) :
    Real.sin (∠ (x + rot90 (q - p)) x y) = |⟪y - x, q - p⟫| / (‖q - p‖ * dist x y) := by
  set d := q - p
  set n := rot90 d
  set v := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hn_norm : ‖n‖ = ‖d‖ := norm_rot90 d
  have hden : 0 < ‖d‖ * dist x y := mul_pos (norm_pos_iff.mpr hd) (dist_pos.mpr hxy)
  have hcos : Real.cos (∠ (x + n) x y) = ⟪n, v⟫ / (‖d‖ * dist x y) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      add_sub_cancel_left, hn_norm, dist_eq_norm x y, norm_sub_rev x y]
  have hlag : ⟪d, v⟫ ^ 2 + ⟪n, v⟫ ^ 2 = ‖d‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := planarCross_sq_add_inner_sq n v
    have hpc : planarCross n v = -⟪d, v⟫ := by
      dsimp [n]
      rw [planarCross_eq_inner_rot90, rot90_rot90, inner_neg_left]
    rw [hpc, neg_sq, hn_norm] at h
    exact h
  have hsin_sq : Real.sin (∠ (x + n) x y) ^ 2 = (|⟪v, d⟫| / (‖d‖ * dist x y)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (∠ (x + n) x y)
    have hvnorm : ‖v‖ = dist x y := by rw [dist_eq_norm, norm_sub_rev]
    rw [hcos, div_pow, mul_pow] at h1
    rw [div_pow, mul_pow, real_inner_comm d v, sq_abs]
    rw [hvnorm] at hlag
    have hd_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    have hv_ne : dist x y ≠ 0 := (dist_pos.mpr hxy).ne'
    field_simp [hd_ne, hv_ne] at h1 ⊢
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (∠ (x + n) x y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _)
  exact (sq_eq_sq₀ hsin_nonneg (div_nonneg (abs_nonneg _) hden.le)).mp hsin_sq

private lemma equilibrium_nonzero_of_pairwise_ne
    {A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hAB' : A' ≠ B') (hBC' : B' ≠ C') (hCA' : C' ≠ A')
    (heqA : ⟪(lamC / dist A' B') • (A' - B') + (lamB / dist A' C') • (A' - C'), C - B⟫ = 0)
    (heqB : ⟪(lamA / dist B' C') • (B' - C') + (lamC / dist B' A') • (B' - A'), A - C⟫ = 0)
    (heqC : ⟪(lamB / dist C' A') • (C' - A') + (lamA / dist C' B') • (C' - B'), B - A⟫ = 0) :
    ⟪C' - A', C - B⟫ ≠ 0 := by
  intro hzero
  have hdAB : 0 < dist A' B' := dist_pos.mpr hAB'
  have hdBC : 0 < dist B' C' := dist_pos.mpr hBC'
  have hdCA : 0 < dist C' A' := dist_pos.mpr hCA'
  have hAC0 : ⟪A' - C', C - B⟫ = 0 := by
    rw [show A' - C' = -(C' - A') by abel, inner_neg_left, hzero, neg_zero]
  have heqA' : (lamC / dist A' B') * ⟪A' - B', C - B⟫ +
      (lamB / dist A' C') * ⟪A' - C', C - B⟫ = 0 := by
    simpa only [inner_add_left, real_inner_smul_left] using heqA
  rw [hAC0, mul_zero, add_zero] at heqA'
  have hBA0 : ⟪B' - A', C - B⟫ = 0 := by
    have hAB0 := (mul_eq_zero.mp heqA').resolve_left (div_pos hlamC hdAB).ne'
    rw [show B' - A' = -(A' - B') by abel, inner_neg_left, hAB0, neg_zero]
  set d := C - B
  set n := rot90 d
  have hne := ne_of_affineIndependent hABC
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.2.1.symm
  set s := ⟪B' - A', n⟫ / ‖d‖ ^ 2
  set t := ⟪C' - A', n⟫ / ‖d‖ ^ 2
  have hB'A' : B' - A' = s • n := eq_smul_rot90_of_inner_eq_zero hd_ne hBA0
  have hC'A' : C' - A' = t • n := eq_smul_rot90_of_inner_eq_zero hd_ne hzero
  have hC'B' : C' - B' = (t - s) • n := by
    rw [show C' - B' = (C' - A') - (B' - A') by abel, hC'A', hB'A', sub_smul]
  have hts0 : t - s ≠ 0 := fun hts ↦ hBC'.symm (sub_eq_zero.mp (by rw [hC'B', hts, zero_smul]))
  have hcross_B : ⟪n, A - C⟫ ≠ 0 := by
    rw [← planarCross_eq_inner_rot90]
    exact planarCross_sides_ne_zero hABC
  have hcross_C : ⟪n, B - A⟫ ≠ 0 := by
    rw [← planarCross_eq_inner_rot90]
    have hc : planarCross (C - B) (B - A) = -planarCross (C - B) (A - C) := by
      simp only [planarCross_def, PiLp.sub_apply]
      ring
    rw [hc]
    exact neg_ne_zero.mpr (planarCross_sides_ne_zero hABC)
  have hst0 : s - t ≠ 0 := fun hst ↦ hts0 (by linarith)
  have hend_B : s * (s - t) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have heqB' : ((lamA / dist B' C') * (s - t) + (lamC / dist B' A') * s) * ⟪n, A - C⟫ = 0 := by
      have h1 : B' - C' = (s - t) • n := by rw [← neg_sub C' B', hC'B']; module
      have h2 : B' - A' = s • n := hB'A'
      simp only [h1, h2, inner_add_left, real_inner_smul_left] at heqB
      linarith
    have hcoeff := (mul_eq_zero.mp heqB').resolve_right hcross_B
    have hmul_pos :
        0 < (lamA / dist B' C') * (s - t) ^ 2 + (lamC / dist B' A') * (s * (s - t)) := by
      have h1 : 0 < (lamA / dist B' C') * (s - t) ^ 2 :=
        mul_pos (div_pos hlamA hdBC) (sq_pos_of_ne_zero hst0)
      have h2 : 0 < (lamC / dist B' A') * (s * (s - t)) :=
        mul_pos (div_pos hlamC (dist_pos.mpr hAB'.symm)) hpos
      linarith
    have hprod : ((lamA / dist B' C') * (s - t) + (lamC / dist B' A') * s) * (s - t) = 0 := by
      rw [hcoeff, zero_mul]
    linarith
  have hend_C : t * (t - s) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have heqC' : ((lamB / dist C' A') * t + (lamA / dist C' B') * (t - s)) * ⟪n, B - A⟫ = 0 := by
      have h1 : C' - A' = t • n := hC'A'
      have h2 : C' - B' = (t - s) • n := hC'B'
      simp only [h1, h2, inner_add_left, real_inner_smul_left] at heqC
      linarith
    have hcoeff := (mul_eq_zero.mp heqC').resolve_right hcross_C
    have hmul_pos :
        0 < (lamB / dist C' A') * (t * (t - s)) + (lamA / dist C' B') * (t - s) ^ 2 := by
      have h1 : 0 < (lamB / dist C' A') * (t * (t - s)) :=
        mul_pos (div_pos hlamB hdCA) hpos
      have h2 : 0 < (lamA / dist C' B') * (t - s) ^ 2 :=
        mul_pos (div_pos hlamA (dist_pos.mpr hBC'.symm)) (sq_pos_of_ne_zero hts0)
      linarith
    have hprod : ((lamB / dist C' A') * t + (lamA / dist C' B') * (t - s)) * (t - s) = 0 := by
      rw [hcoeff, zero_mul]
    linarith
  have hsum_le : (s - t) ^ 2 ≤ 0 := by linarith
  exact hst0 (sq_eq_zero_iff.mp (le_antisymm hsum_le (sq_nonneg _)))

private lemma sin_ratio_from_equilibrium_single
    {p q A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hAB' : A' ≠ B') (hCA' : C' ≠ A')
    {lamB lamC : ℝ} (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hC'ne : ⟪C' - A', q - p⟫ ≠ 0)
    (heq : ⟪(lamC / dist A' B') • (A' - B') + (lamB / dist A' C') • (A' - C'), q - p⟫ = 0) :
    0 < Real.sin (∠ (A' + rot90 (q - p)) A' C') ∧
    Real.sin (∠ (A' + rot90 (q - p)) A' B') /
      Real.sin (∠ (A' + rot90 (q - p)) A' C') = lamB / lamC := by
  have hd_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hdAB : 0 < dist A' B' := dist_pos.mpr hAB'
  have hdAC : 0 < dist A' C' := dist_pos.mpr hCA'.symm
  have hsinB := sin_normal_angle_eq p q A' B' hpq hAB'
  have hsinC := sin_normal_angle_eq p q A' C' hpq hCA'.symm
  have hsinC_pos : 0 < Real.sin (∠ (A' + rot90 (q - p)) A' C') := by
    rw [hsinC]
    exact div_pos (abs_pos.mpr hC'ne) (mul_pos hd_pos hdAC)
  have heq_mul : (lamC / dist A' B') * ⟪B' - A', q - p⟫ =
      -(lamB / dist A' C') * ⟪C' - A', q - p⟫ := by
    have h1 : (lamC / dist A' B') * ⟪A' - B', q - p⟫ +
        (lamB / dist A' C') * ⟪A' - C', q - p⟫ = 0 := by
      simpa only [inner_add_left, real_inner_smul_left] using heq
    rw [show A' - B' = -(B' - A') by abel, show A' - C' = -(C' - A') by abel,
      inner_neg_left, inner_neg_left] at h1
    linarith
  have habs_eq : (lamC / dist A' B') * |⟪B' - A', q - p⟫| =
      (lamB / dist A' C') * |⟪C' - A', q - p⟫| := by
    have := congrArg abs heq_mul
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hlamC hdAB),
      abs_of_pos (div_pos hlamB hdAC)] at this
    exact this
  refine ⟨hsinC_pos, ?_⟩
  rw [hsinB, hsinC]
  have h1 : lamC * (|⟪B' - A', q - p⟫| / (‖q - p‖ * dist A' B')) =
      lamB * (|⟪C' - A', q - p⟫| / (‖q - p‖ * dist A' C')) := by
    have h2 : lamC * |⟪B' - A', q - p⟫| * dist A' C' =
        lamB * |⟪C' - A', q - p⟫| * dist A' B' := by
      have h3 := congrArg (· * (dist A' B' * dist A' C')) habs_eq
      field_simp [hdAB.ne', hdAC.ne'] at h3
      linarith
    field_simp [hd_pos.ne', hdAB.ne', hdAC.ne']
    linarith
  have hden : |⟪C' - A', q - p⟫| / (‖q - p‖ * dist A' C') ≠ 0 := by
    rw [← hsinC]
    exact hsinC_pos.ne'
  rw [div_eq_div_iff hden hlamC.ne']
  linarith

/-- At a weighted-perimeter minimizer `(A', B', C')` (with non-collinear `A, B, C`, positive weights
`lamA, lamB, lamC`, and pairwise distinct `A', B', C'` on the sidelines), all normal-angle
denominators are strictly positive and the Snell sine-ratio equations hold with refraction
coefficients `(κa, κb, κc) = refractionCoeffs lamA lamB lamC`. -/
theorem snell_sine_ratios_of_isMinOn
    {A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hA' : A' ∈ line[ℝ, B, C]) (hB' : B' ∈ line[ℝ, C, A]) (hC' : C' ∈ line[ℝ, A, B])
    (hAB' : A' ≠ B') (hBC' : B' ≠ C') (hCA' : C' ≠ A')
    (hmin : ∀ X ∈ line[ℝ, B, C], ∀ Y ∈ line[ℝ, C, A], ∀ Z ∈ line[ℝ, A, B],
      weightedTrianglePerimeter lamA lamB lamC A' B' C' ≤
        weightedTrianglePerimeter lamA lamB lamC X Y Z) :
    0 < Real.sin (∠ (A' + rot90 (C - B)) A' C') ∧
    0 < Real.sin (∠ (B' + rot90 (A - C)) B' A') ∧
    0 < Real.sin (∠ (C' + rot90 (B - A)) C' B') ∧
    Real.sin (∠ (A' + rot90 (C - B)) A' B') /
      Real.sin (∠ (A' + rot90 (C - B)) A' C') = (refractionCoeffs lamA lamB lamC).1 ∧
    Real.sin (∠ (B' + rot90 (A - C)) B' C') /
      Real.sin (∠ (B' + rot90 (A - C)) B' A') = (refractionCoeffs lamA lamB lamC).2.1 ∧
    Real.sin (∠ (C' + rot90 (B - A)) C' A') /
      Real.sin (∠ (C' + rot90 (B - A)) C' B') = (refractionCoeffs lamA lamB lamC).2.2 := by
  obtain ⟨heqA, heqB, heqC⟩ :=
    (weightedTrianglePerimeter_isMinOn_iff hlamA hlamB hlamC hA' hB' hC'
      hAB' hBC' hCA').mp hmin
  have hne := ne_of_affineIndependent hABC
  have hnzA := equilibrium_nonzero_of_pairwise_ne hABC hlamA hlamB hlamC hAB' hBC' hCA'
    heqA heqB heqC
  have hnzB := equilibrium_nonzero_of_pairwise_ne (affineIndependent_rotate hABC)
    hlamB hlamC hlamA hBC' hCA' hAB' heqB heqC heqA
  have hnzC := equilibrium_nonzero_of_pairwise_ne
    (affineIndependent_rotate (affineIndependent_rotate hABC))
    hlamC hlamA hlamB hCA' hAB' hBC' heqC heqA heqB
  obtain ⟨hposA, hratA⟩ := sin_ratio_from_equilibrium_single hne.2.1 hAB' hCA' hlamB hlamC hnzA heqA
  obtain ⟨hposB, hratB⟩ := sin_ratio_from_equilibrium_single hne.2.2 hBC' hAB' hlamC hlamA hnzB heqB
  obtain ⟨hposC, hratC⟩ := sin_ratio_from_equilibrium_single hne.1 hCA' hBC' hlamA hlamB hnzC heqC
  exact ⟨hposA, hposB, hposC, hratA, hratB, hratC⟩

end WeightedFagnano

/-! ### Section 3: Lemma 2 (`lm:point`) and Statement-Discrepancy Counterexample -/

section SideNormalConcurrency

/-- The normal line through `x` perpendicular to the line direction `q - p` in `ℝ²`. -/
noncomputable def sideNormalLine (p q x : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' x (ℝ ∙ (q - p))ᗮ

/-- Definitional unfolding of `EuclideanGeometry.sideNormalLine`. -/
theorem sideNormalLine_def (p q x : EuclideanSpace ℝ (Fin 2)) :
    sideNormalLine p q x = AffineSubspace.mk' x (ℝ ∙ (q - p))ᗮ := by rfl

/-- Membership characterization of `EuclideanGeometry.sideNormalLine`. -/
@[simp, grind =]
theorem mem_sideNormalLine_iff {p q x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ sideNormalLine p q x ↔ ⟪y - x, q - p⟫ = 0 := by
  rw [sideNormalLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal]
  constructor
  · intro h
    rw [real_inner_comm]
    exact h (q - p) (Submodule.mem_span_singleton_self _)
  · intro h u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    rw [real_inner_smul_left, real_inner_comm, h, mul_zero]

/-- Exact Carnot/Ceva polynomial identity relating the six directed side-projections of
`(A', B', C')` to the determinant of the side-normal linear system. -/
theorem carnot_ceva_identity (A B C A' B' C' : EuclideanSpace ℝ (Fin 2)) :
    ⟪C' - A', C - B⟫ * ⟪A' - B', A - C⟫ * ⟪B' - C', B - A⟫ +
      ⟪B' - A', C - B⟫ * ⟪C' - B', A - C⟫ * ⟪A' - C', B - A⟫ =
    -planarCross (B' - A') (C' - A') * planarCross (C - B) (A - C) *
      (⟪A', C - B⟫ + ⟪B', A - C⟫ + ⟪C', B - A⟫) := by
  simp only [fin2_inner_eq, planarCross_def, PiLp.sub_apply]
  ring

/-- Concurrency equivalence for the three side normals: when `A, B, C` are affinely independent,
the normal lines `h_a, h_b, h_c` concur at a unique point if and only if
`⟪A', C - B⟫ + ⟪B', A - C⟫ + ⟪C', B - A⟫ = 0`. -/
theorem existsUnique_mem_sideNormalLine_iff {A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    (∃! F, F ∈ sideNormalLine B C A' ∧ F ∈ sideNormalLine C A B' ∧
      F ∈ sideNormalLine A B C') ↔
      ⟪A', C - B⟫ + ⟪B', A - C⟫ + ⟪C', B - A⟫ = 0 := by
  have hcross : planarCross (C - B) (A - C) ≠ 0 := planarCross_sides_ne_zero hABC
  have hsum_u : (C - B) + (A - C) + (B - A) = 0 := by abel
  constructor
  · rintro ⟨F, ⟨hFa, hFb, hFc⟩, _⟩
    rw [mem_sideNormalLine_iff, inner_sub_left, sub_eq_zero] at hFa hFb hFc
    have hF0 : ⟪F, C - B⟫ + ⟪F, A - C⟫ + ⟪F, B - A⟫ = 0 := by
      rw [← inner_add_right, ← inner_add_right, hsum_u, inner_zero_right]
    linarith
  · intro hD
    set u_a := C - B
    set u_b := A - C
    set d := planarCross u_a u_b
    set F := d⁻¹ • (⟪B', u_b⟫ • rot90 u_a - ⟪A', u_a⟫ • rot90 u_b)
    have hFa_val : ⟪F, u_a⟫ = ⟪A', u_a⟫ := by
      have hrot_ba : ⟪rot90 u_b, u_a⟫ = -d := by
        rw [← planarCross_eq_inner_rot90, planarCross_antisymm]
      simp only [F, real_inner_smul_left, inner_sub_left, inner_rot90_self, hrot_ba]
      field_simp [hcross]
      ring
    have hFb_val : ⟪F, u_b⟫ = ⟪B', u_b⟫ := by
      have hrot_ab : ⟪rot90 u_a, u_b⟫ = d := (planarCross_eq_inner_rot90 u_a u_b).symm
      simp only [F, real_inner_smul_left, inner_sub_left, inner_rot90_self, hrot_ab]
      field_simp [hcross]
      ring
    have hFc_val : ⟪F, B - A⟫ = ⟪C', B - A⟫ := by
      have hF0 : ⟪F, u_a⟫ + ⟪F, u_b⟫ + ⟪F, B - A⟫ = 0 := by
        rw [← inner_add_right, ← inner_add_right, hsum_u, inner_zero_right]
      linarith
    refine ⟨F, ⟨?_, ?_, ?_⟩, fun G ⟨hGa, hGb, _⟩ ↦ ?_⟩
    · rw [mem_sideNormalLine_iff, inner_sub_left, hFa_val, sub_self]
    · rw [mem_sideNormalLine_iff, inner_sub_left, hFb_val, sub_self]
    · rw [mem_sideNormalLine_iff, inner_sub_left, hFc_val, sub_self]
    · rw [mem_sideNormalLine_iff, inner_sub_left, sub_eq_zero] at hGa hGb
      have hGF : G - F = 0 := eq_zero_of_inner_pair_eq_zero hcross
        (by rw [inner_sub_left, hGa, hFa_val, sub_self])
        (by rw [inner_sub_left, hGb, hFb_val, sub_self])
      exact sub_eq_zero.mp hGF

/-- Carnot/Ceva concurrency criterion: when both `(A, B, C)` and `(A', B', C')` are affinely
independent, the three side normals concur at a unique point if and only if
`p_a * p_b * p_c + q_a * q_b * q_c = 0`. -/
theorem existsUnique_mem_sideNormalLine_iff_carnot {A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hA'B'C' : AffineIndependent ℝ ![A', B', C']) :
    (∃! F, F ∈ sideNormalLine B C A' ∧ F ∈ sideNormalLine C A B' ∧
      F ∈ sideNormalLine A B C') ↔
      ⟪C' - A', C - B⟫ * ⟪A' - B', A - C⟫ * ⟪B' - C', B - A⟫ +
        ⟪B' - A', C - B⟫ * ⟪C' - B', A - C⟫ * ⟪A' - C', B - A⟫ = 0 := by
  rw [existsUnique_mem_sideNormalLine_iff hABC, carnot_ceva_identity]
  have h1 : planarCross (B' - A') (C' - A') ≠ 0 :=
    (planarCross_ne_zero_iff_affineIndependent A' B' C').mpr hA'B'C'
  have h2 : planarCross (C - B) (A - C) ≠ 0 := planarCross_sides_ne_zero hABC
  have hcoeff : -planarCross (B' - A') (C' - A') * planarCross (C - B) (A - C) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h1) h2
  constructor
  · intro hD
    rw [hD, mul_zero]
  · intro hmul
    exact (mul_eq_zero.mp hmul).resolve_left hcoeff

/-- Normal sine-ratio formula: when `q = ⟪y - x, q₀ - p₀⟫ ≠ 0` and `x ≠ z`,
`sin ∠ (x + rot90 (q₀ - p₀)) x z / sin ∠ (x + rot90 (q₀ - p₀)) x y` equals
`(|⟪z - x, q₀ - p₀⟫| / |⟪y - x, q₀ - p₀⟫|) * (dist x y / dist x z)`. -/
theorem sin_normal_ratio_eq (p q x y z : EuclideanSpace ℝ (Fin 2))
    (hq : ⟪y - x, q - p⟫ ≠ 0) (hxz : x ≠ z) :
    Real.sin (∠ (x + rot90 (q - p)) x z) / Real.sin (∠ (x + rot90 (q - p)) x y) =
      (|⟪z - x, q - p⟫| / |⟪y - x, q - p⟫|) * (dist x y / dist x z) := by
  have hpq : p ≠ q := fun h ↦ by simp [h] at hq
  have hxy : x ≠ y := fun h ↦ by simp [h] at hq
  rw [sin_normal_angle_eq p q x z hpq hxz, sin_normal_angle_eq p q x y hpq hxy]
  have hd : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hdxy : dist x y ≠ 0 := (dist_pos.mpr hxy).ne'
  have hdxz : dist x z ≠ 0 := (dist_pos.mpr hxz).ne'
  have hqabs : |⟪y - x, q - p⟫| ≠ 0 := abs_ne_zero.mpr hq
  field_simp [hd, hdxy, hdxz, hqabs]

/-- Repaired side-normal concurrency equivalence (`lm:point`): under the opposite-side separation
conditions
`p_a * q_a < 0`, `p_b * q_b < 0`, `p_c * q_c < 0`, the side normals `h_a, h_b, h_c` concur at a
unique point if and only if the unsigned sine-ratio product `η_a * η_b * η_c` equals `1`. -/
theorem existsUnique_mem_sideNormalLine_iff_eta_prod_eq_one
    {A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hA'B'C' : AffineIndependent ℝ ![A', B', C'])
    (hsa : ⟪C' - A', C - B⟫ * ⟪B' - A', C - B⟫ < 0)
    (hsb : ⟪A' - B', A - C⟫ * ⟪C' - B', A - C⟫ < 0)
    (hsc : ⟪B' - C', B - A⟫ * ⟪A' - C', B - A⟫ < 0) :
    (∃! F, F ∈ sideNormalLine B C A' ∧ F ∈ sideNormalLine C A B' ∧
      F ∈ sideNormalLine A B C') ↔
      (Real.sin (∠ (A' + rot90 (C - B)) A' C') / Real.sin (∠ (A' + rot90 (C - B)) A' B')) *
      (Real.sin (∠ (B' + rot90 (A - C)) B' A') / Real.sin (∠ (B' + rot90 (A - C)) B' C')) *
      (Real.sin (∠ (C' + rot90 (B - A)) C' B') / Real.sin (∠ (C' + rot90 (B - A)) C' A')) = 1 := by
  have hne' := ne_of_affineIndependent hA'B'C'
  have hqa : ⟪B' - A', C - B⟫ ≠ 0 := right_ne_zero_of_mul hsa.ne
  have hqb : ⟪C' - B', A - C⟫ ≠ 0 := right_ne_zero_of_mul hsb.ne
  have hqc : ⟪A' - C', B - A⟫ ≠ 0 := right_ne_zero_of_mul hsc.ne
  rw [sin_normal_ratio_eq B C A' B' C' hqa hne'.2.2.symm,
    sin_normal_ratio_eq C A B' C' A' hqb hne'.1.symm,
    sin_normal_ratio_eq A B C' A' B' hqc hne'.2.1.symm]
  have hdAB : dist A' B' ≠ 0 := (dist_pos.mpr hne'.1).ne'
  have hdBC : dist B' C' ≠ 0 := (dist_pos.mpr hne'.2.1).ne'
  have hdCA : dist C' A' ≠ 0 := (dist_pos.mpr hne'.2.2).ne'
  have hdist_cancel :
      (|⟪C' - A', C - B⟫| / |⟪B' - A', C - B⟫| * (dist A' B' / dist A' C')) *
      (|⟪A' - B', A - C⟫| / |⟪C' - B', A - C⟫| * (dist B' C' / dist B' A')) *
      (|⟪B' - C', B - A⟫| / |⟪A' - C', B - A⟫| * (dist C' A' / dist C' B')) =
      |⟪C' - A', C - B⟫ * ⟪A' - B', A - C⟫ * ⟪B' - C', B - A⟫| /
      |⟪B' - A', C - B⟫ * ⟪C' - B', A - C⟫ * ⟪A' - C', B - A⟫| := by
    rw [dist_comm A' C', dist_comm B' A', dist_comm C' B', abs_mul, abs_mul, abs_mul, abs_mul]
    field_simp [hdAB, hdBC, hdCA, abs_ne_zero.mpr hqa, abs_ne_zero.mpr hqb, abs_ne_zero.mpr hqc]
  rw [hdist_cancel, existsUnique_mem_sideNormalLine_iff_carnot hABC hA'B'C']
  set P := ⟪C' - A', C - B⟫ * ⟪A' - B', A - C⟫ * ⟪B' - C', B - A⟫
  set Q := ⟪B' - A', C - B⟫ * ⟪C' - B', A - C⟫ * ⟪A' - C', B - A⟫
  have hPQ : P * Q < 0 := by
    have hmul : P * Q =
        (⟪C' - A', C - B⟫ * ⟪B' - A', C - B⟫) *
        (⟪A' - B', A - C⟫ * ⟪C' - B', A - C⟫) *
        (⟪B' - C', B - A⟫ * ⟪A' - C', B - A⟫) := by dsimp [P, Q]; ring
    rw [hmul]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hsa hsb) hsc
  have hQ0 : |Q| ≠ 0 := abs_ne_zero.mpr (right_ne_zero_of_mul hPQ.ne)
  rw [div_eq_one_iff_eq hQ0, abs_eq_abs]
  constructor
  · intro hsum
    exact Or.inr (by linarith)
  · rintro (heq | heq)
    · exfalso
      rw [heq] at hPQ
      linarith [sq_nonneg Q]
    · linarith

/-- Automatic opposite-side sign property: whenever the three side normals concur at an interior
point `F ∈ T'.interior` of `A'B'C'`, all three opposite-side separation inequalities `p_i * q_i < 0`
hold automatically. -/
theorem opposite_side_signs_of_mem_interior
    {A B C : EuclideanSpace ℝ (Fin 2)} (hABC : AffineIndependent ℝ ![A, B, C])
    {T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ T'.interior)
    (hFa : F ∈ sideNormalLine B C (T'.points 0))
    (hFb : F ∈ sideNormalLine C A (T'.points 1))
    (hFc : F ∈ sideNormalLine A B (T'.points 2)) :
    ⟪T'.points 2 - T'.points 0, C - B⟫ * ⟪T'.points 1 - T'.points 0, C - B⟫ < 0 ∧
    ⟪T'.points 0 - T'.points 1, A - C⟫ * ⟪T'.points 2 - T'.points 1, A - C⟫ < 0 ∧
    ⟪T'.points 1 - T'.points 2, B - A⟫ * ⟪T'.points 0 - T'.points 2, B - A⟫ < 0 := by
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hFeq⟩ := mem_interior_triangle_weights hF
  have hA'B'C' := triangle_affineIndependent T'
  have haux : ∀ (p q X Y Z : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ),
      p ≠ q → AffineIndependent ℝ ![X, Y, Z] →
      0 < b → 0 < c → a + b + c = 1 → F = a • X + b • Y + c • Z →
      F ∈ sideNormalLine p q X →
      ⟪Z - X, q - p⟫ * ⟪Y - X, q - p⟫ < 0 := by
    intro p q X Y Z a b c hpq hind hb hc habc hpt hmem
    have horth := mem_sideNormalLine_iff.mp hmem
    have hFX : F - X = b • (Y - X) + c • (Z - X) := by
      calc F - X = (a • X + b • Y + c • Z) - (a + b + c) • X := by rw [hpt, habc, one_smul]
        _ = b • (Y - X) + c • (Z - X) := by module
    rw [hFX, inner_add_left, real_inner_smul_left, real_inner_smul_left] at horth
    have hnz : ⟪Z - X, q - p⟫ ≠ 0 ∨ ⟪Y - X, q - p⟫ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hqp0 : q - p = 0 := eq_zero_of_inner_pair_eq_zero
        ((planarCross_ne_zero_iff_affineIndependent X Y Z).mpr hind)
        (by rw [real_inner_comm]; exact hboth.2)
        (by rw [real_inner_comm]; exact hboth.1)
      exact hpq (sub_eq_zero.mp hqp0).symm
    have hq_ne : ⟪Y - X, q - p⟫ ≠ 0 := by
      intro hy
      rw [hy, mul_zero, zero_add] at horth
      have hz := (mul_eq_zero.mp horth).resolve_left hc.ne'
      rcases hnz with h | h
      · exact h hz
      · exact h hy
    have hz_eq : ⟪Z - X, q - p⟫ = -(b / c) * ⟪Y - X, q - p⟫ := by
      field_simp [hc.ne']
      linarith
    rw [hz_eq, mul_assoc, ← sq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hb hc)) (sq_pos_of_ne_zero hq_ne)
  have hne := ne_of_affineIndependent hABC
  refine ⟨haux B C (T'.points 0) (T'.points 1) (T'.points 2) w₀ w₁ w₂ hne.2.1
      hA'B'C' hw₁ hw₂ hsum hFeq hFa,
    haux C A (T'.points 1) (T'.points 2) (T'.points 0) w₁ w₂ w₀ hne.2.2
      (affineIndependent_rotate hA'B'C') hw₂ hw₀ (by linarith) (by rw [hFeq]; abel) hFb,
    haux A B (T'.points 2) (T'.points 0) (T'.points 1) w₂ w₀ w₁ hne.1
      (affineIndependent_rotate (affineIndependent_rotate hA'B'C')) hw₀ hw₁
      (by linarith) (by rw [hFeq]; abel) hFc⟩

private lemma fin2_dist_eq_mul_sqrt {x y : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 ≤ a) (hsq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = a ^ 2 * b) :
    dist x y = a * Real.sqrt b := by
  rw [← Real.sqrt_sq dist_nonneg, fin2_dist_sq_eq, hsq, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha]

private lemma fin2_sbtw_of_lineMap {p q m : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hpq0 : p 0 ≠ q 0)
    (h0 : m 0 = t * (q 0 - p 0) + p 0) (h1 : m 1 = t * (q 1 - p 1) + p 1) :
    Sbtw ℝ p m q := by
  have hm : m = AffineMap.lineMap p q t := by
    ext i
    fin_cases i
    · simpa [AffineMap.lineMap_apply] using h0
    · simpa [AffineMap.lineMap_apply] using h1
  rw [hm, sbtw_lineMap_iff]
  exact ⟨fun heq ↦ hpq0 (congrArg (fun v ↦ v 0) heq), ht0, ht1⟩

/-- **Erratum #2 counterexample (`lm:point`)**: for the acute triangle `A = (0, 30), B = (-15, 0),
C = (15, 0)` and strictly inscribed triangle `A' = (-5, 0), B' = (3, 24), C' = (-6, 18)`,
the unsigned normal sine ratios satisfy `η_a = √10 / (5 √13)`, `η_b = 5 √13 / √10`, `η_c = 1`,
hence `η_a * η_b * η_c = 1`, yet the three side normals have no common point. -/
theorem lmPoint_unsigned_ratio_counterexample :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 30]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[-15, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[15, 0]
    let A' : EuclideanSpace ℝ (Fin 2) := !₂[-5, 0]
    let B' : EuclideanSpace ℝ (Fin 2) := !₂[3, 24]
    let C' : EuclideanSpace ℝ (Fin 2) := !₂[-6, 18]
    ∃ hABC : AffineIndependent ℝ ![A, B, C],
      IsAcuteTriangle ⟨![A, B, C], hABC⟩ ∧
      Sbtw ℝ B A' C ∧ Sbtw ℝ C B' A ∧ Sbtw ℝ A C' B ∧
      AffineIndependent ℝ ![A', B', C'] ∧
      Real.sin (∠ (A' + rot90 (C - B)) A' C') / Real.sin (∠ (A' + rot90 (C - B)) A' B') =
        Real.sqrt 10 / (5 * Real.sqrt 13) ∧
      Real.sin (∠ (B' + rot90 (A - C)) B' A') / Real.sin (∠ (B' + rot90 (A - C)) B' C') =
        5 * Real.sqrt 13 / Real.sqrt 10 ∧
      Real.sin (∠ (C' + rot90 (B - A)) C' B') / Real.sin (∠ (C' + rot90 (B - A)) C' A') = 1 ∧
      (Real.sin (∠ (A' + rot90 (C - B)) A' C') / Real.sin (∠ (A' + rot90 (C - B)) A' B')) *
      (Real.sin (∠ (B' + rot90 (A - C)) B' A') / Real.sin (∠ (B' + rot90 (A - C)) B' C')) *
      (Real.sin (∠ (C' + rot90 (B - A)) C' B') / Real.sin (∠ (C' + rot90 (B - A)) C' A')) = 1 ∧
      ∀ F : EuclideanSpace ℝ (Fin 2),
        ¬(F ∈ sideNormalLine B C A' ∧ F ∈ sideNormalLine C A B' ∧
          F ∈ sideNormalLine A B C') := by
  intro A B C A' B' C'
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]
    norm_num [A, B, C]
  have hA'B'C' : AffineIndependent ℝ ![A', B', C'] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]
    norm_num [A', B', C']
  have hqa : ⟪B' - A', C - B⟫ ≠ 0 := by rw [fin2_inner_eq]; norm_num [A', B', C, B]
  have hqb : ⟪C' - B', A - C⟫ ≠ 0 := by rw [fin2_inner_eq]; norm_num [C', B', A, C]
  have hqc : ⟪A' - C', B - A⟫ ≠ 0 := by rw [fin2_inner_eq]; norm_num [A', C', B, A]
  have hp_a : |⟪C' - A', C - B⟫| = 30 := by rw [fin2_inner_eq]; norm_num [C', A', C, B]
  have hq_a : |⟪B' - A', C - B⟫| = 240 := by rw [fin2_inner_eq]; norm_num [B', A', C, B]
  have hp_b : |⟪A' - B', A - C⟫| = 600 := by rw [fin2_inner_eq]; norm_num [A', B', A, C]
  have hq_b : |⟪C' - B', A - C⟫| = 45 := by rw [fin2_inner_eq]; norm_num [C', B', A, C]
  have hp_c : |⟪B' - C', B - A⟫| = 315 := by rw [fin2_inner_eq]; norm_num [B', C', B, A]
  have hq_c : |⟪A' - C', B - A⟫| = 525 := by rw [fin2_inner_eq]; norm_num [A', C', B, A]
  have hdAB : dist A' B' = 8 * Real.sqrt 10 :=
    fin2_dist_eq_mul_sqrt (by norm_num) (by norm_num [A', B'])
  have hdAC : dist A' C' = 5 * Real.sqrt 13 :=
    fin2_dist_eq_mul_sqrt (by norm_num) (by norm_num [A', C'])
  have hdBC : dist B' C' = 3 * Real.sqrt 13 :=
    fin2_dist_eq_mul_sqrt (by norm_num) (by norm_num [B', C'])
  have hdBA : dist B' A' = 8 * Real.sqrt 10 := by rw [dist_comm]; exact hdAB
  have hdCA : dist C' A' = 5 * Real.sqrt 13 := by rw [dist_comm]; exact hdAC
  have hdCB : dist C' B' = 3 * Real.sqrt 13 := by rw [dist_comm]; exact hdBC
  have hne' := ne_of_affineIndependent hA'B'C'
  have hs10 : Real.sqrt 10 ≠ 0 := by positivity
  have hs13 : Real.sqrt 13 ≠ 0 := by positivity
  refine ⟨hABC, ?_, ?_, ?_, ?_, hA'B'C', ?_, ?_, ?_, ?_, ?_⟩
  · rw [isAcuteTriangle_iff_inner_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, fin2_inner_eq,
      PiLp.sub_apply]
    norm_num [A, B, C]
  · exact fin2_sbtw_of_lineMap (t := 1 / 3) (by norm_num) (by norm_num)
      (by norm_num [B, C]) (by norm_num [A', B, C]) (by norm_num [A', B, C])
  · exact fin2_sbtw_of_lineMap (t := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num [C, A]) (by norm_num [B', C, A]) (by norm_num [B', C, A])
  · exact fin2_sbtw_of_lineMap (t := 2 / 5) (by norm_num) (by norm_num)
      (by norm_num [A, B]) (by norm_num [C', A, B]) (by norm_num [C', A, B])
  · rw [sin_normal_ratio_eq B C A' B' C' hqa hne'.2.2.symm, hp_a, hq_a, hdAB, hdAC]
    field_simp [hs13]
    norm_num
  · rw [sin_normal_ratio_eq C A B' C' A' hqb hne'.1.symm, hp_b, hq_b, hdBC, hdBA]
    field_simp [hs10]
    norm_num
  · rw [sin_normal_ratio_eq A B C' A' B' hqc hne'.2.1.symm, hp_c, hq_c, hdCA, hdCB]
    field_simp [hs13]
    norm_num
  · rw [sin_normal_ratio_eq B C A' B' C' hqa hne'.2.2.symm,
      sin_normal_ratio_eq C A B' C' A' hqb hne'.1.symm,
      sin_normal_ratio_eq A B C' A' B' hqc hne'.2.1.symm,
      hp_a, hq_a, hp_b, hq_b, hp_c, hq_c, hdAB, hdAC, hdBC, hdBA, hdCA, hdCB]
    field_simp [hs10, hs13]
    norm_num
  · intro F ⟨hFa, hFb, hFc⟩
    have hD : ⟪A', C - B⟫ + ⟪B', A - C⟫ + ⟪C', B - A⟫ = 0 :=
      (existsUnique_mem_sideNormalLine_iff hABC).mp ⟨F, ⟨hFa, hFb, hFc⟩, by
        intro G ⟨hGa, hGb, _⟩
        rw [mem_sideNormalLine_iff, inner_sub_left, sub_eq_zero] at hFa hFb hGa hGb
        exact sub_eq_zero.mp (eq_zero_of_inner_pair_eq_zero (planarCross_sides_ne_zero hABC)
          (by rw [inner_sub_left, hGa, hFa, sub_self])
          (by rw [inner_sub_left, hGb, hFb, sub_self]))⟩
    rw [fin2_inner_eq, fin2_inner_eq, fin2_inner_eq] at hD
    norm_num [A, B, C, A', B', C'] at hD

end SideNormalConcurrency

end Papers.arxiv_2512_02236

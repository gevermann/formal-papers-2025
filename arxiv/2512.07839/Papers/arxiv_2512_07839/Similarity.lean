module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghaura Mahabaduge, "Equilateral n-gons in
   planar integer lattices", arXiv:2512.07839v1, https://arxiv.org/abs/2512.07839v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07839.Background

import PaperLib.Data.Int.SquarefreeDecomposition
import PaperLib.Geometry.Polygon.VectorReconstruction

/-!
# Lattice Covolume, Similarity Transport, and Maehara's Reduction to Rectangular Lattices

Formalization of the covolume, invariant, and similarity-reduction results of Maehara (2019) from
Sections 1 and 2 of Ghaura Mahabaduge, "Equilateral n-gons in planar integer lattices"
(`arXiv:2512.07839v1`, submitted 2025-11-20), under standard Lean axioms:

* `D(L) = |det(a, b)|` for `L = L[a, b]` (`planarLattice_covolume`,
  `planarLattice_covolume_of_linearIndependent`, `planarLattice_det`,
  `planarLattice_det_of_linearIndependent`).
* Mutual similarity (`ZLattice.AreSimilar`) between any integral full planar lattice `L` and full
  sublattices of `rectLattice (latticeSqFreeInvariant L)`
  (`integralLattice_similar_sublattice_rectLattice`,
  `rectLattice_similar_sublattice_integralLattice`).
* Transport of equilateral, simple, weakly convex, and strictly convex lattice polygons across
  sublattice inclusions and `ZLattice.AreSimilar`.

## Main declarations

* `planarLattice_linearIndependent`, `planarLattice_discreteTopology`, `planarLattice_isZLattice`,
  `planarLattice_covolume`, `planarLattice_covolume_of_linearIndependent`, `planarLattice_det`,
  `planarLattice_det_of_linearIndependent`, `latticeSqFreeInvariant_pos`,
  `squarefree_latticeSqFreeInvariant`.
* `integralLattice_similar_sublattice_rectLattice`,
  `rectLattice_similar_sublattice_integralLattice`.
* `isLatticeEquilateralPolygon_mono`, `isSimpleLatticeEquilateralPolygon_mono`,
  `isWeaklyConvexLatticeEquilateralPolygon_mono`, `isConvexLatticeEquilateralPolygon_mono`,
  `exists_isLatticeEquilateralPolygon_of_areSimilar`,
  `exists_isSimpleLatticeEquilateralPolygon_of_areSimilar`,
  `exists_isWeaklyConvexLatticeEquilateralPolygon_of_areSimilar`,
  `exists_isConvexLatticeEquilateralPolygon_of_areSimilar`.

## Source correspondence

Sections 1–2 (`Background`) of `Equilateral_n-gons.tex`
(`arXiv:2512.07839v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_07839

open Module Set
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Planar Lattice Covolume, Determinant, and Invariant -/

section PlanarCovolume

private lemma inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma areaForm_sq_eq_det_gram (u v : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.stdPlaneOrientation.areaForm u v) ^ 2 =
      (Matrix.gram ℝ ![u, v]).det := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.det_fin_two,
    Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply]
  change (u 0 * v 1 - u 1 * v 0) ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪v, u⟫
  rw [inner_eq_coord, inner_eq_coord, inner_eq_coord, inner_eq_coord]; ring

private lemma top_le_span_pair_of_areaForm_ne_zero {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    ⊤ ≤ Submodule.span ℝ (Set.range ![a, b]) := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at hab
  intro x _
  let Δ : ℝ := a 0 * b 1 - a 1 * b 0
  let c₀ : ℝ := (x 0 * b 1 - x 1 * b 0) / Δ
  let c₁ : ℝ := (a 0 * x 1 - a 1 * x 0) / Δ
  have hΔ : Δ ≠ 0 := hab
  have hlin : c₀ • a + c₁ • b = x := by
    ext i; fin_cases i <;>
      · simp [c₀, c₁]; field_simp [hΔ]; ring
  rw [← hlin]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨1, rfl⟩))

private lemma range_fin_two {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

private noncomputable def basisOfAreaFormNeZero {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Basis.mk (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent.mp hab)
    (top_le_span_pair_of_areaForm_ne_zero hab)

private lemma coe_basisOfAreaFormNeZero {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    ⇑(basisOfAreaFormNeZero hab) = ![a, b] :=
  Basis.coe_mk _ _

private lemma span_basisOfAreaFormNeZero {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    Submodule.span ℤ (Set.range (basisOfAreaFormNeZero hab)) = planarLattice a b := by
  rw [coe_basisOfAreaFormNeZero, range_fin_two, planarLattice_def]

/-- Linear independence of `![a, b]` from nonvanishing area form. -/
theorem planarLattice_linearIndependent {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    LinearIndependent ℝ ![a, b] :=
  EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent.mp hab

/-- Every planar lattice generated by two noncollinear vectors has discrete topology. -/
theorem planarLattice_discreteTopology {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    DiscreteTopology (planarLattice a b) := by
  rw [← span_basisOfAreaFormNeZero hab]; infer_instance

/-- Every planar lattice generated by two noncollinear vectors is a full `ℤ`-lattice in `ℝ²`. -/
theorem planarLattice_isZLattice {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    @IsZLattice ℝ _ (EuclideanSpace ℝ (Fin 2)) _ _ (planarLattice a b)
      (planarLattice_discreteTopology hab) := by
  let _ := planarLattice_discreteTopology hab
  refine ⟨?_⟩
  rw [← span_basisOfAreaFormNeZero hab]; exact IsZLattice.span_top (K := ℝ)

/-- Fundamental parallelogram area `D(L[a, b]) = |areaForm(a, b)|` for noncollinear `a, b`. -/
theorem planarLattice_covolume {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    ZLattice.covolume (planarLattice a b) =
      |EuclideanGeometry.stdPlaneOrientation.areaForm a b| := by
  have hsq : ZLattice.covolume (planarLattice a b) ^ 2 =
      |EuclideanGeometry.stdPlaneOrientation.areaForm a b| ^ 2 := by
    rw [← span_basisOfAreaFormNeZero hab,
      ZLattice.covolume_span_sq_eq_det_gram (basisOfAreaFormNeZero hab),
      coe_basisOfAreaFormNeZero, sq_abs, areaForm_sq_eq_det_gram]
  exact (sq_eq_sq₀ (by rw [ZLattice.covolume]; exact ENNReal.toReal_nonneg) (abs_nonneg _)).mp hsq

/-- Fundamental parallelogram area `D(L[a, b]) = |det(a, b)|` for linearly independent `a, b`. -/
theorem planarLattice_covolume_of_linearIndependent {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : LinearIndependent ℝ ![a, b]) :
    ZLattice.covolume (planarLattice a b) =
      |Matrix.det (Matrix.of fun i j : Fin 2 ↦ (![a, b] i) j)| := by
  rw [planarLattice_covolume
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent.mpr hab),
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.det_fin_two]
  simp

/-- Determinant `det(L[a, b]) = (areaForm(a, b))^2` for noncollinear `a, b`. -/
theorem planarLattice_det {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.stdPlaneOrientation.areaForm a b ≠ 0) :
    ZLattice.det (planarLattice a b) =
      (EuclideanGeometry.stdPlaneOrientation.areaForm a b) ^ 2 := by
  rw [ZLattice.det_def, planarLattice_covolume hab, sq_abs]

/-- Determinant `det(L[a, b]) = (det(a, b))^2` for linearly independent `a, b`. -/
theorem planarLattice_det_of_linearIndependent {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : LinearIndependent ℝ ![a, b]) :
    ZLattice.det (planarLattice a b) =
      (Matrix.det (Matrix.of fun i j : Fin 2 ↦ (![a, b] i) j)) ^ 2 := by
  rw [ZLattice.det_def, planarLattice_covolume_of_linearIndependent hab, sq_abs]

/-- For an integral full planar lattice `L`, `latticeSqFreeInvariant L` is strictly positive. -/
theorem latticeSqFreeInvariant_pos {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (hL : ZLattice.IsIntegral L) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < latticeSqFreeInvariant L := by
  have := hL.finite_discriminantGroup
  rw [latticeSqFreeInvariant_eq_of_isIntegral hL, Rat.squarefreePart_pos_iff]
  exact_mod_cast Nat.card_pos

/-- For an integral full planar lattice `L`, `latticeSqFreeInvariant L` is square-free. -/
theorem squarefree_latticeSqFreeInvariant {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (hL : ZLattice.IsIntegral L) [DiscreteTopology L] [IsZLattice ℝ L] :
    Squarefree (latticeSqFreeInvariant L) := by
  have := hL.finite_discriminantGroup
  rw [latticeSqFreeInvariant_eq_of_isIntegral hL]
  exact Rat.squarefree_squarefreePart
    (by exact_mod_cast (Nat.card_pos (α := ZLattice.DiscriminantGroup L)).ne')

end PlanarCovolume

/-! ### Maehara's Mutual Similarity Between L and Sublattices of Λ(ν(L)) -/

section MutualSimilarity

private noncomputable def latticeBasisFinTwo (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Basis (Fin 2) ℤ L :=
  let _ := ZLattice.module_finite ℝ L
  let _ := ZLattice.module_free ℝ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hcard)

private lemma span_latticeBasisFinTwo {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    [DiscreteTopology L] [IsZLattice ℝ L] :
    planarLattice (latticeBasisFinTwo L 0 : EuclideanSpace ℝ (Fin 2))
      (latticeBasisFinTwo L 1 : EuclideanSpace ℝ (Fin 2)) = L := by
  let b := latticeBasisFinTwo L
  have hsp := b.ofZLatticeBasis_span ℝ
  have hrg : Set.range (b.ofZLatticeBasis ℝ L) =
      {(b 0 : EuclideanSpace ℝ (Fin 2)), (b 1 : EuclideanSpace ℝ (Fin 2))} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> [left; right] <;> simpa [Module.Basis.ofZLatticeBasis_apply] using h.symm
    · rintro (rfl | rfl) <;> [left; right] <;> simp [Module.Basis.ofZLatticeBasis_apply]
  rw [planarLattice_def, ← hrg, hsp]

private lemma orthonormal_pair_basis {e₀ e₁ : EuclideanSpace ℝ (Fin 2)}
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫ = 0) :
    Orthonormal ℝ ![e₀, e₁] := by
  refine (orthonormal_iff_ite).mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp [h₀]
  · simp [h01]
  · simp [real_inner_comm, h01]
  · simp [h₁]

private lemma orthonormal_pair_span_top {e₀ e₁ : EuclideanSpace ℝ (Fin 2)}
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫ = 0) :
    ⊤ ≤ Submodule.span ℝ (Set.range ![e₀, e₁]) := by
  have hsq : (EuclideanGeometry.stdPlaneOrientation.areaForm e₀ e₁) ^ 2 = 1 := by
    rw [areaForm_sq_eq_det_gram, Matrix.det_fin_two, Matrix.gram_apply, Matrix.gram_apply,
      Matrix.gram_apply, Matrix.gram_apply]
    change ⟪e₀, e₀⟫ * ⟪e₁, e₁⟫ - ⟪e₀, e₁⟫ * ⟪e₁, e₀⟫ = 1
    simp only [real_inner_self_eq_norm_sq, h₀, h₁, one_pow, h01]
    norm_num
  have hne : EuclideanGeometry.stdPlaneOrientation.areaForm e₀ e₁ ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hsq; norm_num at hsq
  exact top_le_span_pair_of_areaForm_ne_zero hne

private lemma similarity_eq_comap_of_basis {L L' : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    {u v u' v' : EuclideanSpace ℝ (Fin 2)} (hL : planarLattice u v = L)
    (hL' : planarLattice u' v' = L') {r : ℝ} (hr : r ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hu : φ (r • u) = u') (hv : φ (r • v) = v') :
    r • L = ZLattice.comap ℝ L' φ.toLinearEquiv.toLinearMap := by
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ L ↔ φ (r • x) ∈ L' := fun x ↦ by
    rw [← hL, ← hL', mem_planarLattice_iff, mem_planarLattice_iff]
    refine ⟨fun ⟨p, q, hpq⟩ ↦ ⟨p, q, ?_⟩, fun ⟨p, q, hpq⟩ ↦ ⟨p, q, ?_⟩⟩
    · rw [← hu, ← hv, ← hpq, smul_add, smul_comm r p u, smul_comm r q v, map_add,
        map_zsmul, map_zsmul]
    · have hinj : Function.Injective (fun w ↦ φ (r • w)) :=
        φ.injective.comp (smul_right_injective _ hr)
      apply hinj; dsimp only
      rw [smul_add, smul_comm r p u, smul_comm r q v, map_add, map_zsmul, map_zsmul, hu, hv, hpq]
  ext y; rw [Submodule.mem_smul_pointwise_iff_exists, ZLattice.mem_comap]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ (hiff x).mp hx,
    fun hy ↦ ⟨r⁻¹ • y, (hiff _).mpr (by simpa [smul_smul, mul_inv_cancel₀ hr] using hy),
      by simp [smul_smul, mul_inv_cancel₀ hr]⟩⟩

private lemma exists_integral_orthonormal_frame
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (u v : EuclideanSpace ℝ (Fin 2)) (a c s : ℤ)
      (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      planarLattice u v = L ∧
      EuclideanGeometry.stdPlaneOrientation.areaForm u v ≠ 0 ∧
      0 < a ∧ 0 < s ∧
      φ ((Real.sqrt (a : ℝ))⁻¹ • u) = !₂[(1 : ℝ), 0] ∧
      φ (((s : ℝ) * Real.sqrt (a : ℝ) *
        Real.sqrt (latticeSqFreeInvariant L : ℝ))⁻¹ • ((a : ℝ) • v - (c : ℝ) • u)) =
        !₂[(0 : ℝ), 1] := by
  classical
  let b := latticeBasisFinTwo L
  let u : EuclideanSpace ℝ (Fin 2) := (b 0 : EuclideanSpace ℝ (Fin 2))
  let v : EuclideanSpace ℝ (Fin 2) := (b 1 : EuclideanSpace ℝ (Fin 2))
  have hspan : planarLattice u v = L := span_latticeBasisFinTwo
  have hli_b : LinearIndependent ℝ (b.ofZLatticeBasis ℝ L) :=
    (b.ofZLatticeBasis ℝ L).linearIndependent
  have hbfun : ⇑(b.ofZLatticeBasis ℝ L) = ![u, v] := by
    ext i; fin_cases i <;> simp [u, v, Module.Basis.ofZLatticeBasis_apply]
  have hli : LinearIndependent ℝ ![u, v] := hbfun ▸ hli_b
  have harea : EuclideanGeometry.stdPlaneOrientation.areaForm u v ≠ 0 :=
    EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent.mpr hli
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at harea
  let huu_ex := (ZLattice.isIntegral_iff.mp hL) u (Submodule.coe_mem _) u (Submodule.coe_mem _)
  let huv_ex := (ZLattice.isIntegral_iff.mp hL) u (Submodule.coe_mem _) v (Submodule.coe_mem _)
  let hvv_ex := (ZLattice.isIntegral_iff.mp hL) v (Submodule.coe_mem _) v (Submodule.coe_mem _)
  let a := huu_ex.choose
  let c := huv_ex.choose
  let d := hvv_ex.choose
  have huu : ⟪u, u⟫ = (a : ℝ) := huu_ex.choose_spec
  have huv : ⟪u, v⟫ = (c : ℝ) := huv_ex.choose_spec
  have hvu : ⟪v, u⟫ = (c : ℝ) := by rw [real_inner_comm, huv]
  have hvv : ⟪v, v⟫ = (d : ℝ) := hvv_ex.choose_spec
  have ha : 0 < a := by
    have : (0 : ℝ) < (a : ℝ) := by
      rw [← huu, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu0)
    exact_mod_cast this
  have hdet_eq : ZLattice.det L = ((a * d - c ^ 2 : ℤ) : ℝ) := by
    rw [ZLattice.det_eq_det_gram L b, Matrix.det_fin_two, Matrix.gram_apply, Matrix.gram_apply,
      Matrix.gram_apply, Matrix.gram_apply]
    change ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪v, u⟫ = ((a * d - c ^ 2 : ℤ) : ℝ)
    rw [huu, huv, hvu, hvv]; push_cast; ring
  let Δ := a * d - c ^ 2
  have hΔ_pos : 0 < Δ := by
    have : (0 : ℝ) < (Δ : ℝ) := by dsimp [Δ]; exact hdet_eq ▸ ZLattice.det_pos L
    exact_mod_cast this
  let ν := PaperLib.Int.squarefreeCore Δ
  let s : ℤ := PaperLib.Int.squareRootPart Δ
  have hν_inv : ν = latticeSqFreeInvariant L := by
    have hdetq : ZLattice.det L = (((Δ : ℤ) : ℚ) : ℝ) := by dsimp [Δ]; simpa using hdet_eq
    rw [latticeSqFreeInvariant_eq_squarefreePart hdetq, PaperLib.Rat.squarefreePart_intCast]
  have hν_pos : 0 < ν := PaperLib.Int.squarefreeCore_pos_iff.mpr hΔ_pos
  have hs_pos : 0 < s := Int.natCast_pos.mpr (PaperLib.Int.squareRootPart_pos hΔ_pos.ne')
  have hΔ_eq : ν * s ^ 2 = Δ := PaperLib.Int.squarefreeCore_mul_squareRootPart_sq Δ
  let sqa := Real.sqrt (a : ℝ)
  let sqν := Real.sqrt (ν : ℝ)
  have hsqa_pos : 0 < sqa := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  have hsqν_pos : 0 < sqν := Real.sqrt_pos.mpr (by exact_mod_cast hν_pos)
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hsqa2 : sqa ^ 2 = (a : ℝ) := Real.sq_sqrt (by exact_mod_cast ha.le)
  have hsqν2 : sqν ^ 2 = (ν : ℝ) := Real.sq_sqrt (by exact_mod_cast hν_pos.le)
  let w : EuclideanSpace ℝ (Fin 2) := (a : ℝ) • v - (c : ℝ) • u
  let e₀ : EuclideanSpace ℝ (Fin 2) := sqa⁻¹ • u
  let e₁ : EuclideanSpace ℝ (Fin 2) := ((s : ℝ) * sqa * sqν)⁻¹ • w
  have he₀_norm : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqa_pos.le), mul_pow, inv_pow, hsqa2,
      ← real_inner_self_eq_norm_sq, huu, one_pow, inv_mul_cancel₀ (by exact_mod_cast ha.ne')]
  have hw_sq : ‖w‖ ^ 2 = ((s : ℝ) * sqa * sqν) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, huu, huv, hvu, hvv]
    have hΔR : (ν : ℝ) * (s : ℝ) ^ 2 = (a : ℝ) * (d : ℝ) - (c : ℝ) ^ 2 := by exact_mod_cast hΔ_eq
    rw [mul_pow, mul_pow, hsqa2, hsqν2]
    nlinarith [hΔR]
  have he₁_norm : ‖e₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hden : (s : ℝ) * sqa * sqν ≠ 0 := by positivity
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow, inv_pow, hw_sq,
      inv_mul_cancel₀ (pow_ne_zero 2 hden), one_pow]
  have he01 : ⟪e₀, e₁⟫ = 0 := by
    simp only [e₀, e₁, w, inner_smul_left, inner_smul_right, inner_sub_right, conj_trivial,
      huu, huv]
    ring
  let ob : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk (orthonormal_pair_basis he₀_norm he₁_norm he01)
      (orthonormal_pair_span_top he₀_norm he₁_norm he01)
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ob.equiv (EuclideanSpace.basisFun (Fin 2) ℝ) (Equiv.refl (Fin 2))
  have hφ₀ : φ e₀ = !₂[(1 : ℝ), 0] := by
    have h0 : ob 0 = e₀ := by rw [OrthonormalBasis.coe_mk]; rfl
    rw [← h0, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, EuclideanSpace.basisFun_apply]
    ext i; fin_cases i <;> simp
  have hφ₁ : φ e₁ = !₂[(0 : ℝ), 1] := by
    have h1 : ob 1 = e₁ := by rw [OrthonormalBasis.coe_mk]; rfl
    rw [← h1, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, EuclideanSpace.basisFun_apply]
    ext i; fin_cases i <;> simp
  refine ⟨u, v, a, c, s, φ, hspan, harea, ha, hs_pos, hφ₀, ?_⟩
  simpa only [e₁, w, sqa, sqν, hν_inv] using hφ₁

/-- **Maehara (2019)**: every planar integral full lattice `L` is similar (`ZLattice.AreSimilar`)
to a full sublattice of `rectLattice (latticeSqFreeInvariant L)`. -/
theorem integralLattice_similar_sublattice_rectLattice
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ L' : Submodule ℤ (EuclideanSpace ℝ (Fin 2)),
      L' ≤ rectLattice (latticeSqFreeInvariant L) ∧ DiscreteTopology L' ∧
        (∀ [DiscreteTopology L'], IsZLattice ℝ L') ∧ ZLattice.AreSimilar L L' := by
  obtain ⟨u, v, a, c, s, φ, hspan, _, ha, hs_pos, hφ₀, hφ₁⟩ :=
    exists_integral_orthonormal_frame hL
  let ν := latticeSqFreeInvariant L
  have hν_pos : 0 < ν := latticeSqFreeInvariant_pos hL
  let sqa := Real.sqrt (a : ℝ)
  let sqν := Real.sqrt (ν : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := sqa⁻¹ • u
  let e₁ : EuclideanSpace ℝ (Fin 2) := ((s : ℝ) * sqa * sqν)⁻¹ • ((a : ℝ) • v - (c : ℝ) • u)
  let g₁ : EuclideanSpace ℝ (Fin 2) := !₂[(a : ℝ), 0]
  let g₂ : EuclideanSpace ℝ (Fin 2) := !₂[(c : ℝ), (s : ℝ) * sqν]
  let L' := planarLattice g₁ g₂
  have hsqa_pos : 0 < sqa := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  have hsqν_pos : 0 < sqν := Real.sqrt_pos.mpr (by exact_mod_cast hν_pos)
  have hsqa2 : sqa ^ 2 = (a : ℝ) := Real.sq_sqrt (by exact_mod_cast ha.le)
  have harea' : EuclideanGeometry.stdPlaneOrientation.areaForm g₁ g₂ ≠ 0 := by
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp only [g₁, g₂, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero]
    exact mul_ne_zero (by exact_mod_cast ha.ne')
      (mul_ne_zero (by exact_mod_cast hs_pos.ne') hsqν_pos.ne')
  have hle : L' ≤ rectLattice (latticeSqFreeInvariant L) := by
    dsimp [L']; rw [planarLattice_def, Submodule.span_le]
    intro x hx; rcases hx with rfl | rfl
    · simpa [g₁] using pair_mem_rectLattice ν a 0
    · simpa [g₂, sqν] using pair_mem_rectLattice ν c s
  have hfa_sq : (a : ℝ) = sqa * sqa := by rw [← hsqa2, sq]
  have hu_eq : sqa • u = (a : ℝ) • e₀ := by
    ext i
    rw [show e₀ = sqa⁻¹ • u from rfl, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
    change sqa * u i = (a : ℝ) * (sqa⁻¹ * u i)
    rw [hfa_sq]; field_simp [hsqa_pos.ne']
  have hv_eq : sqa • v = (c : ℝ) • e₀ + ((s : ℝ) * sqν) • e₁ := by
    change sqa • v = (c : ℝ) • (sqa⁻¹ • u) +
      ((s : ℝ) * sqν) • (((s : ℝ) * sqa * sqν)⁻¹ • ((a : ℝ) • v - (c : ℝ) • u))
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hden_ne : (s : ℝ) * sqa * sqν ≠ 0 := mul_ne_zero (mul_ne_zero hs_ne hsqa_pos.ne')
      hsqν_pos.ne'
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hfa_sq]; field_simp [hsqa_pos.ne', hden_ne]; ring
  have hφu : φ (sqa • u) = g₁ := by
    rw [hu_eq, map_smul]; dsimp [e₀]; rw [hφ₀]; ext i; fin_cases i <;> simp [g₁]
  have hφv : φ (sqa • v) = g₂ := by
    rw [hv_eq, map_add, φ.map_smul (c : ℝ) e₀, φ.map_smul ((s : ℝ) * sqν) e₁, hφ₀, hφ₁]
    ext i; fin_cases i <;> simp [g₂]
  exact ⟨L', hle, planarLattice_discreteTopology harea', fun [_] ↦ planarLattice_isZLattice harea',
    areSimilar_iff_smul_eq_comap.mpr ⟨sqa, hsqa_pos, φ,
      similarity_eq_comap_of_basis hspan rfl hsqa_pos.ne' hφu hφv⟩⟩

/-- **Maehara (2019)**: for every planar integral full lattice `L`,
`rectLattice (latticeSqFreeInvariant L)` is similar (`ZLattice.AreSimilar`) to a full sublattice
of `L`. -/
theorem rectLattice_similar_sublattice_integralLattice
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ L' : Submodule ℤ (EuclideanSpace ℝ (Fin 2)),
      L' ≤ L ∧ DiscreteTopology L' ∧ (∀ [DiscreteTopology L'], IsZLattice ℝ L') ∧
        ZLattice.AreSimilar (rectLattice (latticeSqFreeInvariant L)) L' := by
  obtain ⟨u, v, a, c, s, φ, hspan, harea, ha, hs_pos, hφ₀, hφ₁⟩ :=
    exists_integral_orthonormal_frame hL
  let ν := latticeSqFreeInvariant L
  have hν_pos : 0 < ν := latticeSqFreeInvariant_pos hL
  let sqa := Real.sqrt (a : ℝ)
  let sqν := Real.sqrt (ν : ℝ)
  let r₂ := (s : ℝ) * sqa
  let g₁ : EuclideanSpace ℝ (Fin 2) := s • u
  let g₂ : EuclideanSpace ℝ (Fin 2) := a • v - c • u
  let L' := planarLattice g₁ g₂
  have hsqa_pos : 0 < sqa := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  have hsqν_pos : 0 < sqν := Real.sqrt_pos.mpr (by exact_mod_cast hν_pos)
  have hr₂_pos : 0 < r₂ := mul_pos (by exact_mod_cast hs_pos) hsqa_pos
  have hsmul_cast : ∀ (z : ℤ) (w : EuclideanSpace ℝ (Fin 2)), z • w = (z : ℝ) • w :=
    fun z w ↦ by ext i; simp [zsmul_eq_mul]
  have harea' : EuclideanGeometry.stdPlaneOrientation.areaForm g₁ g₂ ≠ 0 := by
    have hsmul : g₁ = (s : ℝ) • u := hsmul_cast s u
    have hsub : g₂ = (a : ℝ) • v - (c : ℝ) • u := by
      dsimp [g₂]; rw [hsmul_cast a v, hsmul_cast c u]
    rw [hsmul, hsub, map_smul, LinearMap.smul_apply, map_sub, map_smul, map_smul,
      EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, smul_zero, sub_zero]
    exact mul_ne_zero (by exact_mod_cast hs_pos.ne')
      (mul_ne_zero (by exact_mod_cast ha.ne') harea)
  have hle : L' ≤ L := by
    have huL : u ∈ L := by
      have hmem : u ∈ planarLattice u v := Submodule.subset_span (Set.mem_insert _ _)
      rwa [hspan] at hmem
    have hvL : v ∈ L := by
      have hmem : v ∈ planarLattice u v :=
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      rwa [hspan] at hmem
    dsimp [L']; rw [planarLattice_def, Submodule.span_le]
    intro x hx; rcases hx with rfl | rfl
    · exact L.smul_mem s huL
    · exact L.sub_mem (L.smul_mem a hvL) (L.smul_mem c huL)
  have hφ_sym₀ : φ.symm (r₂ • rectBasisVec₀) = g₁ := by
    have h0 : r₂ • rectBasisVec₀ = ((s : ℝ) * sqa) • !₂[(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [r₂]
    rw [h0, map_smul, ← hφ₀, φ.symm_apply_apply, smul_smul]
    change ((s : ℝ) * sqa * sqa⁻¹) • u = g₁
    rw [mul_assoc, mul_inv_cancel₀ hsqa_pos.ne', mul_one, ← hsmul_cast]
  have hφ_sym₁ : φ.symm (r₂ • rectBasisVec₁ (latticeSqFreeInvariant L)) = g₂ := by
    have h1 : r₂ • rectBasisVec₁ (latticeSqFreeInvariant L) =
        ((s : ℝ) * sqa * sqν) • !₂[(0 : ℝ), 1] := by
      ext i; fin_cases i <;> simp [r₂, sqν, ν, mul_assoc]
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hden_ne : (s : ℝ) * sqa * sqν ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs_ne hsqa_pos.ne') hsqν_pos.ne'
    rw [h1, map_smul, ← hφ₁, φ.symm_apply_apply, smul_smul]
    change (((s : ℝ) * sqa * sqν) * ((s : ℝ) * sqa * sqν)⁻¹) •
      ((a : ℝ) • v - (c : ℝ) • u) = g₂
    rw [mul_inv_cancel₀ hden_ne, one_smul]
    dsimp [g₂]; rw [hsmul_cast a v, hsmul_cast c u]
  exact ⟨L', hle, planarLattice_discreteTopology harea', fun [_] ↦ planarLattice_isZLattice harea',
    areSimilar_iff_smul_eq_comap.mpr ⟨r₂, hr₂_pos, φ.symm,
      similarity_eq_comap_of_basis (rectLattice_def _).symm rfl hr₂_pos.ne' hφ_sym₀ hφ_sym₁⟩⟩

end MutualSimilarity

/-! ### Polygon Transport Across Sublattices and Similarities -/

section PolygonTransport

/-- Containment and equilateral lattice polygon property are monotone under lattice inclusion. -/
theorem isLatticeEquilateralPolygon_mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : S₁ ≤ S₂)
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hp : IsLatticeEquilateralPolygon S₁ poly) : IsLatticeEquilateralPolygon S₂ poly :=
  ⟨hp.1, hp.2.1.trans h, hp.2.2⟩

/-- Simple lattice equilateral polygons transfer upwards under set inclusion. -/
theorem isSimpleLatticeEquilateralPolygon_mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : S₁ ≤ S₂) {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hp : IsSimpleLatticeEquilateralPolygon S₁ poly) :
    IsSimpleLatticeEquilateralPolygon S₂ poly :=
  ⟨isLatticeEquilateralPolygon_mono h hp.1, hp.2⟩

/-- Weakly convex simple lattice equilateral polygons transfer upwards under set inclusion. -/
theorem isWeaklyConvexLatticeEquilateralPolygon_mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : S₁ ≤ S₂) {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hp : IsWeaklyConvexLatticeEquilateralPolygon S₁ poly) :
    IsWeaklyConvexLatticeEquilateralPolygon S₂ poly :=
  ⟨isSimpleLatticeEquilateralPolygon_mono h hp.1, hp.2⟩

/-- Strictly convex lattice equilateral polygons transfer upwards under set inclusion. -/
theorem isConvexLatticeEquilateralPolygon_mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : S₁ ≤ S₂) {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hp : IsConvexLatticeEquilateralPolygon S₁ poly) :
    IsConvexLatticeEquilateralPolygon S₂ poly :=
  ⟨isLatticeEquilateralPolygon_mono h hp.1, hp.2⟩

private lemma similarity_map_mem {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    {r : ℝ} {e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (he : r • L₁ = ZLattice.comap ℝ L₂ e.toLinearEquiv.toLinearMap) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ L₁) : e (r • x) ∈ L₂ := by
  have h1 : r • x ∈ r • L₁ := Submodule.smul_mem_pointwise_smul x r L₁ hx
  rwa [he, ZLattice.mem_comap] at h1

private noncomputable def similarityLinearEquiv (r : ℝ) (hr : 0 < r)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := e (r • x)
  invFun y := r⁻¹ • e.symm y
  map_add' x y := by rw [smul_add, map_add]
  map_smul' c x := by rw [smul_comm, map_smul, RingHom.id_apply]
  left_inv x := by dsimp only; rw [e.symm_apply_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv y := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, e.apply_symm_apply]

private lemma similarityLinearEquiv_apply (r : ℝ) (hr : 0 < r)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : similarityLinearEquiv r hr e x = e (r • x) := rfl

private lemma similarityLinearEquiv_norm (r : ℝ) (hr : 0 < r)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ‖similarityLinearEquiv r hr e x‖ = r * ‖x‖ := by
  rw [similarityLinearEquiv_apply, e.norm_map, norm_smul, Real.norm_of_nonneg hr.le]

/-- Existence of a lattice equilateral `n`-gon transfers across `ZLattice.AreSimilar`. -/
theorem exists_isLatticeEquilateralPolygon_of_areSimilar
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hsim : ZLattice.AreSimilar L₁ L₂) {n : ℕ}
    (hex : ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsLatticeEquilateralPolygon L₁ poly) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsLatticeEquilateralPolygon L₂ poly := by
  obtain ⟨r, hr, e, he⟩ := areSimilar_iff_smul_eq_comap.mp hsim
  obtain ⟨poly, h3, hmem, heq, hnd⟩ := hex
  let f := (similarityLinearEquiv r hr e).toAffineEquiv
  refine ⟨poly.map f.toAffineMap, h3,
    containsPolygon_iff.mpr fun i ↦ ?_, fun i j ↦ ?_, fun i h ↦ ?_⟩
  · rw [Polygon.map_apply]
    exact similarity_map_mem he (containsPolygon_iff.mp hmem i)
  · rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeLength_eq_norm_edgeVec,
      Polygon.edgeVec_map_affineMap, Polygon.edgeVec_map_affineMap]
    change ‖similarityLinearEquiv r hr e (poly.edgeVec i)‖ =
      ‖similarityLinearEquiv r hr e (poly.edgeVec j)‖
    rw [similarityLinearEquiv_norm, similarityLinearEquiv_norm,
      ← Polygon.edgeLength_eq_norm_edgeVec, ← Polygon.edgeLength_eq_norm_edgeVec, heq i j]
  · simp only [Polygon.map_apply, AffineEquiv.coe_toAffineMap] at h
    exact hnd i (f.injective h)

/-- Existence of a simple lattice equilateral `n`-gon transfers across `ZLattice.AreSimilar`. -/
theorem exists_isSimpleLatticeEquilateralPolygon_of_areSimilar
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hsim : ZLattice.AreSimilar L₁ L₂) {n : ℕ}
    (hex : ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsSimpleLatticeEquilateralPolygon L₁ poly) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsSimpleLatticeEquilateralPolygon L₂ poly := by
  obtain ⟨r, hr, e, he⟩ := areSimilar_iff_smul_eq_comap.mp hsim
  obtain ⟨poly, ⟨h3, hmem, heq, hnd⟩, hsimp⟩ := hex
  let f := (similarityLinearEquiv r hr e).toAffineEquiv
  refine ⟨poly.map f.toAffineMap, ⟨h3, containsPolygon_iff.mpr fun i ↦ ?_, fun i j ↦ ?_,
    fun i h ↦ ?_⟩, hsimp.map f.injective⟩
  · rw [Polygon.map_apply]
    exact similarity_map_mem he (containsPolygon_iff.mp hmem i)
  · rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeLength_eq_norm_edgeVec,
      Polygon.edgeVec_map_affineMap, Polygon.edgeVec_map_affineMap]
    change ‖similarityLinearEquiv r hr e (poly.edgeVec i)‖ =
      ‖similarityLinearEquiv r hr e (poly.edgeVec j)‖
    rw [similarityLinearEquiv_norm, similarityLinearEquiv_norm,
      ← Polygon.edgeLength_eq_norm_edgeVec, ← Polygon.edgeLength_eq_norm_edgeVec, heq i j]
  · simp only [Polygon.map_apply, AffineEquiv.coe_toAffineMap] at h
    exact hnd i (f.injective h)

/-- Existence of a weakly convex simple lattice equilateral `n`-gon transfers across
`ZLattice.AreSimilar`. -/
theorem exists_isWeaklyConvexLatticeEquilateralPolygon_of_areSimilar
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hsim : ZLattice.AreSimilar L₁ L₂) {n : ℕ}
    (hex : ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsWeaklyConvexLatticeEquilateralPolygon L₁ poly) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsWeaklyConvexLatticeEquilateralPolygon L₂ poly := by
  obtain ⟨r, hr, e, he⟩ := areSimilar_iff_smul_eq_comap.mp hsim
  obtain ⟨poly, ⟨⟨h3, hmem, heq, _⟩, hsimp⟩, hwp⟩ := hex
  obtain ⟨vecs, hvecs_mem, hvecs_ne, hvecs_sum, hvecs_norm, a, b, hab⟩ :=
    (Polygon.maehara_weaklyPosConvex_equilateral_iff_exists_vectors L₁.toAddSubgroup h3).mp
      ⟨poly, hmem, heq, hwp, hsimp⟩
  let g := similarityLinearEquiv r hr e
  have hnoncol :
      EuclideanGeometry.stdPlaneOrientation.areaForm (g (vecs a)) (g (vecs b)) ≠ 0 := by
    intro h0
    have habs : |EuclideanGeometry.stdPlaneOrientation.areaForm (g (vecs a)) (g (vecs b))| =
        r ^ 2 * |EuclideanGeometry.stdPlaneOrientation.areaForm (vecs a) (vecs b)| := by
      simp only [g, similarityLinearEquiv_apply,
        EuclideanGeometry.stdPlaneOrientation.abs_areaForm_comp_linearIsometryEquiv,
        map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      ring
    rw [h0, abs_zero] at habs
    exact mul_ne_zero (pow_ne_zero 2 hr.ne') (abs_ne_zero.mpr hab) habs.symm
  obtain ⟨poly', hmem', heq', hwp', hsimp'⟩ :=
    (Polygon.maehara_weaklyPosConvex_equilateral_iff_exists_vectors L₂.toAddSubgroup h3).mpr
      ⟨fun i ↦ g (vecs i), fun i ↦ similarity_map_mem he (hvecs_mem i),
        fun i ↦ by rw [g.map_ne_zero_iff]; exact hvecs_ne i,
        by simp [← map_sum, hvecs_sum],
        fun i j ↦ by dsimp [g]; simp only [similarityLinearEquiv_norm, hvecs_norm i j],
        a, b, hnoncol⟩
  exact ⟨poly', ⟨⟨h3, hmem', heq', hwp'.hasNondegenerateEdges⟩, hsimp'⟩, hwp'⟩

/-- Existence of a strictly convex lattice equilateral `n`-gon transfers across
`ZLattice.AreSimilar`. -/
theorem exists_isConvexLatticeEquilateralPolygon_of_areSimilar
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hsim : ZLattice.AreSimilar L₁ L₂) {n : ℕ}
    (hex : ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsConvexLatticeEquilateralPolygon L₁ poly) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsConvexLatticeEquilateralPolygon L₂ poly := by
  obtain ⟨r, hr, e, he⟩ := areSimilar_iff_smul_eq_comap.mp hsim
  obtain ⟨poly, ⟨h3, hmem, heq, _⟩, hconv⟩ := hex
  obtain ⟨vecs, hvecs_mem, hvecs_ne, hvecs_sum, hvecs_inj, hvecs_norm⟩ :=
    (Polygon.maehara_convex_equilateral_iff_exists_vectors L₁.toAddSubgroup h3).mp
      ⟨poly, hmem, heq, hconv⟩
  let g := similarityLinearEquiv r hr e
  obtain ⟨poly', hmem', heq', hconv'⟩ :=
    (Polygon.maehara_convex_equilateral_iff_exists_vectors L₂.toAddSubgroup h3).mpr
      ⟨fun i ↦ g (vecs i), fun i ↦ similarity_map_mem he (hvecs_mem i),
        fun i ↦ by rw [g.map_ne_zero_iff]; exact hvecs_ne i,
        by simp [← map_sum, hvecs_sum], g.injective.comp hvecs_inj,
        fun i j ↦ by dsimp [g]; simp only [similarityLinearEquiv_norm, hvecs_norm i j]⟩
  exact ⟨poly', ⟨h3, hmem', heq', hconv'.isWeaklyPosConvex.hasNondegenerateEdges⟩, hconv'⟩

end PolygonTransport

end Papers.arxiv_2512_07839

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Fodor, Florian Grundbacher, "On the
   minimal area of quadrangles circumscribed about planar convex bodies", arXiv:2506.05185,
   https://arxiv.org/abs/2506.05185, DOI: https://doi.org/10.1016/j.disc.2026.115087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05185.Quadrangle

/-!
# Outer and Inner Maximum-Norm Ball Bounds for Circumscribed Quadrangles

Preliminary geometric containment lemmas in `EuclideanSpace ℝ (Fin 2)` for proper convex
quadrangles whose edge midpoints are the four corners of `lInfBall` ($\mathbb{B}_\infty^2$),
together with the inner maximum-norm ball inclusion inside $\mathrm{conv}(\{v\} \cup
\mathbb{B}_\infty^2) \cap (v + r \mathbb{B}_\infty^2)$ (`arXiv:2506.05185`):

* **Outer ball and coordinate-slab bounds (Lemma 4.1)**: every proper convex
  quadrangle `Q` with `edgeMidpoints Q = lInfBall.extremePoints ℝ` satisfies
  `Q ⊆ (3 : ℝ) • lInfBall` (`subset_three_smul_lInfBall_of_edgeMidpoints_eq`) and lies in the union
  of the two coordinate slabs `{x | |x 0| ≤ 1}` and `{x | |x 1| ≤ 1}`
  (`abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq`).
* **Inner homothetic ball bound (Lemma 4.2)**: for `0 < R`, `v ∈ R • lInfBall`,
  and `r ∈ [0, R + 1]`, the translated scaled square
  `((1 - r / (R + 1)) • v) +ᵥ ((r / (R + 1)) • lInfBall)` is contained in
  `convexHull ℝ ({v} ∪ lInfBall) ∩ (v +ᵥ (r • lInfBall))`
  (`vadd_smul_lInfBall_subset_convexHull_inter`).
* **Non-parallelogram witness**: explicit asymmetric proper convex quadrangle whose edge midpoints
  coincide with `lInfBall.extremePoints ℝ`
  (`exists_asymmetric_isProperQuadrangle_edgeMidpoints_lInfBall`).

## Main declarations

* `Papers.arxiv_2506_05185.subset_three_smul_lInfBall_of_edgeMidpoints_eq`
* `Papers.arxiv_2506_05185.abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq`
* `Papers.arxiv_2506_05185.vadd_smul_lInfBall_subset_convexHull_inter`
* `Papers.arxiv_2506_05185.exists_asymmetric_isProperQuadrangle_edgeMidpoints_lInfBall`

## Source correspondence

Corresponds to `MinimumAreaCircumscribedQuadrangles.tex`
(`arXiv:2506.05185`), Section 4 (lines 614–664):
* Lemma 4.1 (lines 618–642): `subset_three_smul_lInfBall_of_edgeMidpoints_eq`
  and `abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq`.
* Lemma 4.2 (lines 644–663): `vadd_smul_lInfBall_subset_convexHull_inter`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05185

open Set Convex Polygon EuclideanGeometry
open scoped EuclideanGeometry Pointwise

private lemma plane_ext_bb {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i <;> assumption

private lemma forall_fin_four_bb {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma isStrictlyPosConvex_four_of_areaForm_pos_bb
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | assumption

private lemma areaForm_comb_bb {u v : EuclideanSpace ℝ (Fin 2)} (a₁ b₁ a₂ b₂ : ℝ) :
    stdPlaneOrientation.areaForm (a₁ • u + b₁ • v) (a₂ • u + b₂ • v) =
      (a₁ * b₂ - b₁ * a₂) * stdPlaneOrientation.areaForm u v := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply]
  ring

private lemma isStrictlyPosConvex_midpointPolygon_four
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    (poly.midpointPolygon ℝ).IsStrictlyPosConvex stdPlaneOrientation := by
  set M := poly.midpointPolygon ℝ
  set u := (2⁻¹ : ℝ) • (poly 2 - poly 0)
  set v := (2⁻¹ : ℝ) • (poly 3 - poly 1)
  have hdiag : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 0) (poly 3 - poly 1) := by
    have harea := hpoly.signedArea_pos
    rw [poly.signedArea_four_eq_diag stdPlaneOrientation, vsub_eq_sub, vsub_eq_sub] at harea
    linarith
  have huv : 0 < stdPlaneOrientation.areaForm u v := by
    have hu : u = (2⁻¹ : ℝ) • (poly 2 - poly 0) + (0 : ℝ) • (poly 3 - poly 1) := by simp [u]
    have hv : v = (0 : ℝ) • (poly 2 - poly 0) + (2⁻¹ : ℝ) • (poly 3 - poly 1) := by simp [v]
    rw [hu, hv, areaForm_comb_bb]
    linarith
  have hm10 : M 1 - M 0 = u := by
    simpa [M, u, vsub_eq_sub, invOf_eq_inv] using poly.midpointPolygon_four_vsub_zero_one (R := ℝ)
  have hm23 : M 2 - M 3 = u := by
    simpa [M, u, vsub_eq_sub, invOf_eq_inv] using poly.midpointPolygon_four_vsub_three_two (R := ℝ)
  have hm30 : M 3 - M 0 = v := by
    simpa [M, v, vsub_eq_sub, invOf_eq_inv] using poly.midpointPolygon_four_vsub_zero_three (R := ℝ)
  have hm21 : M 2 - M 1 = v := by
    simpa [M, v, vsub_eq_sub, invOf_eq_inv] using poly.midpointPolygon_four_vsub_one_two (R := ℝ)
  have hcomb : ∀ {x y : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ},
      x = a₁ • u + b₁ • v → y = a₂ • u + b₂ • v → a₁ * b₂ - b₁ * a₂ = 1 →
      0 < stdPlaneOrientation.areaForm x y := fun hx hy hdet ↦ by
    rw [hx, hy, areaForm_comb_bb, hdet, one_mul]
    exact huv
  exact isStrictlyPosConvex_four_of_areaForm_pos_bb
    (hcomb (a₁ := 1) (b₁ := 0) (a₂ := 1) (b₂ := 1)
      (by rw [hm10]; module)
      (by rw [show M 2 - M 0 = (M 2 - M 1) + (M 1 - M 0) by abel, hm21, hm10]; module) (by ring))
    (hcomb (a₁ := 1) (b₁ := 0) (a₂ := 0) (b₂ := 1)
      (by rw [hm10]; module) (by rw [hm30]; module) (by ring))
    (hcomb (a₁ := 0) (b₁ := 1) (a₂ := -1) (b₂ := 0)
      (by rw [hm21]; module)
      (by rw [show M 0 - M 1 = -(M 1 - M 0) by abel, hm10]; module) (by ring))
    (hcomb (a₁ := 0) (b₁ := 1) (a₂ := -1) (b₂ := 1)
      (by rw [hm21]; module)
      (by rw [show M 3 - M 1 = (M 3 - M 0) - (M 1 - M 0) by abel, hm30, hm10]; module) (by ring))
    (hcomb (a₁ := -1) (b₁ := 0) (a₂ := -1) (b₂ := -1)
      (by rw [show M 3 - M 2 = -(M 2 - M 3) by abel, hm23]; module)
      (by rw [show M 0 - M 2 = -(M 2 - M 1) - (M 1 - M 0) by abel, hm21, hm10]; module) (by ring))
    (hcomb (a₁ := -1) (b₁ := 0) (a₂ := 0) (b₂ := -1)
      (by rw [show M 3 - M 2 = -(M 2 - M 3) by abel, hm23]; module)
      (by rw [show M 1 - M 2 = -(M 2 - M 1) by abel, hm21]; module) (by ring))
    (hcomb (a₁ := 0) (b₁ := -1) (a₂ := 1) (b₂ := -1)
      (by rw [show M 0 - M 3 = -(M 3 - M 0) by abel, hm30]; module)
      (by rw [show M 1 - M 3 = (M 1 - M 0) - (M 3 - M 0) by abel, hm10, hm30]; module) (by ring))
    (hcomb (a₁ := 0) (b₁ := -1) (a₂ := 1) (b₂ := 0)
      (by rw [show M 0 - M 3 = -(M 3 - M 0) by abel, hm30]; module)
      (by rw [hm23]; module) (by ring))

private lemma exists_rotate_midpoint_zero_eq
    {poly₀ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hpoly₀ : poly₀.IsStrictlyPosConvex stdPlaneOrientation)
    (hverts₀ : (poly₀.midpointPolygon ℝ).vertexSet =
      {!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]}) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      poly.IsStrictlyPosConvex stdPlaneOrientation ∧
      poly.hull ℝ = poly₀.hull ℝ ∧
      poly.midpointPolygon ℝ 0 = !₂[1, 1] := by
  have hmem : !₂[1, 1] ∈ (poly₀.midpointPolygon ℝ).vertexSet := by
    rw [hverts₀]
    exact Set.mem_insert _ _
  obtain ⟨i₀, hi₀⟩ := mem_vertexSet_iff.mp hmem
  fin_cases i₀
  · exact ⟨poly₀, hpoly₀, rfl, hi₀⟩
  · refine ⟨poly₀.rotate, (isStrictlyPosConvex_rotate_iff _ _).mpr hpoly₀, poly₀.hull_rotate, ?_⟩
    simpa [midpointPolygon_rotate, rotate_apply] using hi₀
  · refine ⟨poly₀.rotate.rotate,
      (isStrictlyPosConvex_rotate_iff _ _).mpr ((isStrictlyPosConvex_rotate_iff _ _).mpr hpoly₀),
      poly₀.rotate.hull_rotate.trans poly₀.hull_rotate, ?_⟩
    simpa [midpointPolygon_rotate, rotate_apply] using hi₀
  · refine ⟨poly₀.rotate.rotate.rotate,
      (isStrictlyPosConvex_rotate_iff _ _).mpr
        ((isStrictlyPosConvex_rotate_iff _ _).mpr
          ((isStrictlyPosConvex_rotate_iff _ _).mpr hpoly₀)),
      poly₀.rotate.rotate.hull_rotate.trans
        (poly₀.rotate.hull_rotate.trans poly₀.hull_rotate), ?_⟩
    simpa [midpointPolygon_rotate, rotate_apply] using hi₀

private lemma midpointPolygon_eq_corners_of_zero_eq
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hverts : (poly.midpointPolygon ℝ).vertexSet =
      {!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]})
    (hM0 : poly.midpointPolygon ℝ 0 = !₂[1, 1]) :
    poly.midpointPolygon ℝ 1 = !₂[-1, 1] ∧
      poly.midpointPolygon ℝ 2 = !₂[-1, -1] ∧
      poly.midpointPolygon ℝ 3 = !₂[1, -1] := by
  set M := poly.midpointPolygon ℝ
  have hM : M.IsStrictlyPosConvex stdPlaneOrientation :=
    isStrictlyPosConvex_midpointPolygon_four hpoly
  have hinj : Function.Injective M := hM.injective
  have hpar : M 1 - M 0 = M 2 - M 3 := by
    simpa [M, vsub_eq_sub] using (poly.midpointPolygon_four_opposite_edges_eq (R := ℝ)).1
  have h02 : 0 < stdPlaneOrientation.areaForm (M 1 - M 0) (M 2 - M 0) := by
    have hm := hM.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
    simpa [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub] using hm
  have hmem : ∀ k : Fin 4,
      M k = !₂[1, 1] ∨ M k = !₂[-1, 1] ∨ M k = !₂[-1, -1] ∨ M k = !₂[1, -1] := fun k ↦ by
    have hk := M.apply_mem_vertexSet k
    rwa [hverts, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hk
  have hM1 : M 1 = !₂[-1, 1] := by
    rcases hmem 1 with h1 | h1 | h1 | h1
    · exact absurd (hinj (h1.trans hM0.symm)) (by decide)
    · exact h1
    · rcases hmem 3 with h3 | h3 | h3 | h3
      · exact absurd (hinj (h3.trans hM0.symm)) (by decide)
      · have hpar0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hpar
        rcases hmem 2 with h2 | h2 | h2 | h2 <;>
          · simp only [hM0, h1, h2, h3, PiLp.sub_apply, Matrix.cons_val_zero] at hpar0
            norm_num at hpar0
      · have hpar0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hpar
        rcases hmem 2 with h2 | h2 | h2 | h2 <;>
          · simp only [hM0, h1, h2, h3, PiLp.sub_apply, Matrix.cons_val_zero] at hpar0
            norm_num at hpar0
      · have hpar1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hpar
        rcases hmem 2 with h2 | h2 | h2 | h2 <;>
          · simp only [hM0, h1, h2, h3, PiLp.sub_apply, Matrix.cons_val_one] at hpar1
            norm_num at hpar1
    · rcases hmem 2 with h2 | h2 | h2 | h2 <;>
        · simp only [hM0, h1, h2, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h02
          norm_num at h02
  have hM3 : M 3 = !₂[1, -1] := by
    rcases hmem 3 with h3 | h3 | h3 | h3
    · exact absurd (hinj (h3.trans hM0.symm)) (by decide)
    · exact absurd (hinj (h3.trans hM1.symm)) (by decide)
    · have hpar0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hpar
      rcases hmem 2 with h2 | h2 | h2 | h2 <;>
        · simp only [hM0, hM1, h2, h3, PiLp.sub_apply, Matrix.cons_val_zero] at hpar0
          norm_num at hpar0
    · exact h3
  have hM2 : M 2 = !₂[-1, -1] := by
    have hpar0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hpar
    have hpar1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hpar
    simp only [hM0, hM1, hM3, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hpar0 hpar1
    refine plane_ext_bb ?_ ?_ <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
  exact ⟨hM1, hM2, hM3⟩

private lemma exists_strictlyPosConvex_lInfSquare_midpoint_param
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsProperQuadrangle Q)
    (hmid : edgeMidpoints Q = lInfBall.extremePoints ℝ) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      ∃ a b : ℝ,
        poly.IsStrictlyPosConvex stdPlaneOrientation ∧
        poly.hull ℝ = Q ∧
        1 < a ∧ a < 3 ∧ -1 < b ∧ b < 1 ∧
        poly 0 = !₂[a, b] ∧
        poly 1 = !₂[2 - a, 2 - b] ∧
        poly 2 = !₂[a - 4, b] ∧
        poly 3 = !₂[2 - a, -2 - b] := by
  obtain ⟨poly₀, hpoly₀, hQ₀⟩ := isProperQuadrangle_iff_exists_strictlyPosConvex.mp hQ
  have hverts₀ : (poly₀.midpointPolygon ℝ).vertexSet =
      {!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]} := by
    rw [← edgeMidpoints_hull_of_isStrictlyPosConvex hpoly₀, hQ₀, hmid, extremePoints_lInfBall]
  obtain ⟨poly, hpoly, hhull, hM0⟩ := exists_rotate_midpoint_zero_eq hpoly₀ hverts₀
  have hQ_eq : poly.hull ℝ = Q := hhull.trans hQ₀
  have hverts : (poly.midpointPolygon ℝ).vertexSet =
      {!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]} := by
    rw [← edgeMidpoints_hull_of_isStrictlyPosConvex hpoly, hQ_eq, hmid, extremePoints_lInfBall]
  obtain ⟨hM1, -, hM3⟩ := midpointPolygon_eq_corners_of_zero_eq hpoly hverts hM0
  set a := poly 0 0
  set b := poly 0 1
  have hp0 : poly 0 = !₂[a, b] := plane_ext_bb rfl rfl
  have hmid_add : ∀ x y : EuclideanSpace ℝ (Fin 2), x + y = (2 : ℝ) • midpoint ℝ x y :=
    fun x y ↦ by rw [midpoint_eq_smul_add, invOf_eq_inv, smul_smul]; norm_num
  simp only [midpointPolygon_apply, finRotate_apply, Fin.reduceAdd] at hM0 hM1 hM3
  have hp1 : poly 1 = !₂[2 - a, 2 - b] := by
    have h := hmid_add (poly 0) (poly 1)
    rw [hM0, hp0] at h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    refine plane_ext_bb ?_ ?_ <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
  have hp2 : poly 2 = !₂[a - 4, b] := by
    have h := hmid_add (poly 1) (poly 2)
    rw [hM1, hp1] at h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    refine plane_ext_bb ?_ ?_ <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
  have hp3 : poly 3 = !₂[2 - a, -2 - b] := by
    have h := hmid_add (poly 3) (poly 0)
    rw [hM3, hp0] at h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    refine plane_ext_bb ?_ ?_ <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
  have hb_lt : b < 1 := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub, hp0, hp1, hp2, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    linarith
  have ha_lt : a < 3 := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 1 3 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub, hp1, hp2, hp3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    linarith
  have hb_gt : -1 < b := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 2 0 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub, hp0, hp2, hp3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    linarith
  have ha_gt : 1 < a := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 3 1 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub, hp0, hp1, hp3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    linarith
  exact ⟨poly, a, b, hpoly, hQ_eq, ha_gt, ha_lt, hb_gt, hb_lt, hp0, hp1, hp2, hp3⟩

/-- **Outer ball lemma**: every proper convex quadrangle `Q` whose
edge midpoints coincide with the extreme points of `lInfBall` is contained in `(3 : ℝ) • lInfBall`.
-/
theorem subset_three_smul_lInfBall_of_edgeMidpoints_eq
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsProperQuadrangle Q)
    (hmid : edgeMidpoints Q = lInfBall.extremePoints ℝ) :
    Q ⊆ (3 : ℝ) • lInfBall := by
  obtain ⟨poly, a, b, -, rfl, ha_gt, ha_lt, hb_gt, hb_lt, hp0, hp1, hp2, hp3⟩ :=
    exists_strictlyPosConvex_lInfSquare_midpoint_param hQ hmid
  rw [hull_def]
  refine convexHull_min ?_ (isConvexBody_lInfBall.convex.smul 3)
  rintro _ ⟨i, rfl⟩
  rw [mem_smul_lInfBall_iff (by norm_num), lInfNorm_le_iff, abs_le, abs_le]
  fin_cases i
  · simp only [Fin.zero_eta, hp0, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Fin.mk_one, hp1, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Fin.reduceFinMk, hp2, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Fin.reduceFinMk, hp3, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Coordinate-slab containment**: every point `x` of a proper convex
quadrangle `Q` whose edge midpoints coincide with the extreme points of `lInfBall` satisfies
`|x 0| ≤ 1` or `|x 1| ≤ 1`. -/
theorem abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsProperQuadrangle Q)
    (hmid : edgeMidpoints Q = lInfBall.extremePoints ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Q) :
    |x 0| ≤ 1 ∨ |x 1| ≤ 1 := by
  obtain ⟨poly, a, b, hpoly, rfl, ha_gt, ha_lt, hb_gt, hb_lt, hp0, hp1, hp2, hp3⟩ :=
    exists_strictlyPosConvex_lInfSquare_midpoint_param hQ hmid
  rw [hpoly.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter, forall_fin_four_bb] at hx
  obtain ⟨h0, h1, h2, h3⟩ := hx
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
    vsub_eq_sub, hp0, hp1, hp2, hp3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
  by_contra! hnot
  rcases lt_abs.mp hnot.1 with hx0_gt | hx0_lt <;>
    rcases lt_abs.mp hnot.2 with hx1_gt | hx1_lt
  · nlinarith [mul_pos (sub_pos.mpr hb_lt) (sub_pos.mpr hx0_gt),
      mul_pos (sub_pos.mpr ha_gt) (sub_pos.mpr hx1_gt)]
  · nlinarith [mul_pos (by linarith : 0 < 1 + b) (sub_pos.mpr hx0_gt),
      mul_pos (sub_pos.mpr ha_gt) (by linarith : 0 < -1 - x 1)]
  · nlinarith [mul_pos (sub_pos.mpr hb_lt) (by linarith : 0 < -1 - x 0),
      mul_pos (sub_pos.mpr ha_lt) (sub_pos.mpr hx1_gt)]
  · nlinarith [mul_pos (by linarith : 0 < 1 + b) (by linarith : 0 < -1 - x 0),
      mul_pos (sub_pos.mpr ha_lt) (by linarith : 0 < -1 - x 1)]

/-- **Inner ball lemma**: for `0 < R`, `v ∈ R • lInfBall`, and
`r ∈ [0, R + 1]`, the translated homothetic ball
`((1 - r / (R + 1)) • v) +ᵥ ((r / (R + 1)) • lInfBall)` is contained in both
`convexHull ℝ ({v} ∪ lInfBall)` and `v +ᵥ (r • lInfBall)`. -/
theorem vadd_smul_lInfBall_subset_convexHull_inter
    {v : EuclideanSpace ℝ (Fin 2)} {R r : ℝ} (hR : 0 < R) (hv : v ∈ R • lInfBall)
    (hr : r ∈ Set.Icc (0 : ℝ) (R + 1)) :
    ((1 - r / (R + 1)) • v) +ᵥ ((r / (R + 1)) • lInfBall) ⊆
      convexHull ℝ ({v} ∪ lInfBall) ∩ (v +ᵥ (r • lInfBall)) := by
  have hR1 : 0 < R + 1 := by linarith
  set t := r / (R + 1)
  have ht_nn : 0 ≤ t := div_nonneg hr.1 hR1.le
  have ht_le : t ≤ 1 := (div_le_one hR1).mpr hr.2
  have hv_norm : lInfNorm v ≤ R := (mem_smul_lInfBall_iff hR).mp hv
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  dsimp only
  rw [vadd_eq_add]
  refine ⟨?_, ?_⟩
  · exact (convex_convexHull ℝ ({v} ∪ lInfBall))
      (subset_convexHull ℝ _ (Set.mem_union_left _ rfl))
      (subset_convexHull ℝ _ (Set.mem_union_right _ hu))
      (by linarith) ht_nn (by ring)
  · rcases hr.1.eq_or_lt with rfl | hr_pos
    · have ht0 : t = 0 := by simp [t]
      refine ⟨0, ⟨0, zero_mem_lInfBall, by simp⟩, ?_⟩
      simp [ht0]
    · refine ⟨t • (u - v), (mem_smul_lInfBall_iff hr_pos).mpr ?_, by simp [vadd_eq_add]; module⟩
      calc lInfNorm (t • (u - v))
          = |t| * lInfNorm (u + -v) := by rw [sub_eq_add_neg, lInfNorm_smul]
        _ = t * lInfNorm (u + -v) := by rw [abs_of_nonneg ht_nn]
        _ ≤ t * (lInfNorm u + lInfNorm (-v)) :=
            mul_le_mul_of_nonneg_left (lInfNorm_add_le u (-v)) ht_nn
        _ = t * (lInfNorm u + lInfNorm v) := by rw [lInfNorm_neg]
        _ ≤ t * (1 + R) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mem_lInfBall_iff_lInfNorm_le.mp hu) hv_norm) ht_nn
        _ = r := by
            dsimp [t]
            field_simp [hR1.ne']
            ring

/-- **Non-vacuity witness**: there exists an asymmetric (non-parallelogram) proper convex
quadrangle whose intrinsic edge midpoints coincide with the extreme points of `lInfBall`. -/
theorem exists_asymmetric_isProperQuadrangle_edgeMidpoints_lInfBall :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsProperQuadrangle Q ∧ edgeMidpoints Q = lInfBall.extremePoints ℝ ∧ ¬ IsParallelogram Q := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
    ⟨![!₂[5 / 2, 1 / 2], !₂[-1 / 2, 3 / 2], !₂[-3 / 2, 1 / 2], !₂[-1 / 2, -5 / 2]]⟩
  have hp0 : poly 0 = !₂[5 / 2, 1 / 2] := rfl
  have hp1 : poly 1 = !₂[-1 / 2, 3 / 2] := rfl
  have hp2 : poly 2 = !₂[-3 / 2, 1 / 2] := rfl
  have hp3 : poly 3 = !₂[-1 / 2, -5 / 2] := rfl
  have hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation := by
    refine isStrictlyPosConvex_four_of_areaForm_pos_bb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [hp0, hp1, hp2, hp3, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
          stdPlaneOrientation_areaForm_apply]
        norm_num
  have hQ : IsProperQuadrangle (poly.hull ℝ) :=
    isProperQuadrangle_iff_exists_strictlyPosConvex.mpr ⟨poly, hpoly, rfl⟩
  have hmid : edgeMidpoints (poly.hull ℝ) = lInfBall.extremePoints ℝ := by
    rw [edgeMidpoints_hull_of_isStrictlyPosConvex hpoly, extremePoints_lInfBall]
    have hm0 : poly.midpointPolygon ℝ 0 = !₂[1, 1] :=
      plane_ext_bb (by simp [hp0, hp1, midpoint_eq_smul_add]; norm_num)
        (by simp [hp0, hp1, midpoint_eq_smul_add]; norm_num)
    have hm1 : poly.midpointPolygon ℝ 1 = !₂[-1, 1] :=
      plane_ext_bb (by simp [hp1, hp2, midpoint_eq_smul_add]; norm_num)
        (by simp [hp1, hp2, midpoint_eq_smul_add]; norm_num)
    have hm2 : poly.midpointPolygon ℝ 2 = !₂[-1, -1] :=
      plane_ext_bb (by simp [hp2, hp3, midpoint_eq_smul_add]; norm_num)
        (by simp [hp2, hp3, midpoint_eq_smul_add]; norm_num)
    have hm3 : poly.midpointPolygon ℝ 3 = !₂[1, -1] :=
      plane_ext_bb (by simp [hp3, hp0, midpoint_eq_smul_add]; norm_num)
        (by simp [hp3, hp0, midpoint_eq_smul_add]; norm_num)
    ext x
    rw [mem_vertexSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl hm0, Or.inr (Or.inl hm1), Or.inr (Or.inr (Or.inl hm2)),
        Or.inr (Or.inr (Or.inr hm3))]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, hm0⟩, ⟨1, hm1⟩, ⟨2, hm2⟩, ⟨3, hm3⟩]
  refine ⟨poly.hull ℝ, hQ, hmid, fun hpar ↦ ?_⟩
  obtain ⟨p₀, u, v, -, hQ_par⟩ := isParallelogram_iff.mp hpar
  set w : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • p₀ + u + v
  have hsymm : ∀ x ∈ poly.hull ℝ, w - x ∈ poly.hull ℝ := fun x hx ↦ by
    rw [hQ_par] at hx ⊢
    rcases hx with ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - s, ⟨by linarith, by linarith⟩, 1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp [w]
    module
  have hbox : ∀ z ∈ poly.hull ℝ, z 0 ≤ 5 / 2 ∧ z 1 ≤ 3 / 2 := fun z hz ↦ by
    rw [hpoly.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter, forall_fin_four_bb] at hz
    obtain ⟨hz0, hz1, -, hz3⟩ := hz
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub, hp0, hp1, hp2, hp3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 hz1 hz3
    exact ⟨by linarith, by linarith⟩
  have hw2 := (hbox _ (hsymm (poly 2) (poly.apply_mem_hull ℝ 2))).1
  have hw3 := (hbox _ (hsymm (poly 3) (poly.apply_mem_hull ℝ 3))).2
  simp only [hp2, hp3, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hw2 hw3
  have hslab := abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq hQ hmid
    (hsymm (poly 0) (poly.apply_mem_hull ℝ 0))
  simp only [hp0, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_le] at hslab
  rcases hslab with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

end Papers.arxiv_2506_05185

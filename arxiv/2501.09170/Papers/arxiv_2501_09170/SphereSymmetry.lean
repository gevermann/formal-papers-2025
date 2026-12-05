module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09170.GridAutomorphisms

/-!
# Spherical Embeddings and Symmetry Characterizations of Trihexes

This module formalizes Propositions 3.2 (`prop-3foldSymmetry`) and 6.1 (`prop-mirrorSymmetry`) of
Linda Green, Yadunand Sreelesh, and Saanvi Arora, "Enumeration formulas for (3, 6)-fullerenes"
(`arXiv:2501.09170v3`), establishing the five-way equivalent characterizations of 3-fold rotational
symmetry and mirror symmetry for trihexes.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_09170

open scoped Papers.arxiv_2501_09170


/-- `sig` has 3-fold rotational symmetry if there exists a spherical embedding on `UnitSphere2`
and a 3-fold rotation `R` (`det = 1, R ^ 3 = 1, R ≠ 1`) inducing an orientation-preserving face
automorphism of `trihexGraph sig`. -/
@[expose] def HasThreeFoldRotationalSymmetrySig (sig : Signature) : Prop :=
  ∃ (E : SphericalTrihexEmbedding sig)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (α : trihexGraph sig ≃g trihexGraph sig),
    LinearMap.det R.toLinearMap = 1 ∧ R ^ 3 = 1 ∧ R ≠ 1 ∧ IsOrientationPreservingTrihexAuto sig α ∧
      ∀ v : TrihexVertex sig,
        (R (E.emb v : EuclideanSpace ℝ (Fin 3))) = (E.emb (α v) : EuclideanSpace ℝ (Fin 3))

/-- `sig` has mirror symmetry if there exists a spherical embedding on `UnitSphere2` and a
reflection `M` (`det = -1, M ^ 2 = 1`, fixing a point on `UnitSphere2`, ruling out `-I`) inducing
an orientation-reversing face automorphism of `trihexGraph sig`. -/
@[expose] def HasMirrorSymmetrySig (sig : Signature) : Prop := ∃ (E : SphericalTrihexEmbedding sig)
    (M : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (α : trihexGraph sig ≃g trihexGraph sig),
    LinearMap.det M.toLinearMap = -1 ∧ M ^ 2 = 1 ∧
      (∃ u : UnitSphere2, M (u : EuclideanSpace ℝ (Fin 3)) = u) ∧
      IsOrientationReversingTrihexAuto sig α ∧
      ∀ v : TrihexVertex sig,
        (M (E.emb v : EuclideanSpace ℝ (Fin 3))) = (E.emb (α v) : EuclideanSpace ℝ (Fin 3))

private lemma orthogonal_r3_eq_one_of_fixes_two_indep
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : LinearMap.det R.toLinearMap = 1) {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne_pos : u₁ ≠ u₂) (hne_neg : u₁ ≠ -u₂)
    (hfix₁ : R u₁ = u₁) (hfix₂ : R u₂ = u₂) : R = 1 := by
  let c : ℝ := inner ℝ u₂ u₁; let w : EuclideanSpace ℝ (Fin 3) := u₂ - c • u₁
  have hw_orth : inner ℝ w u₁ = 0 := by
    dsimp [w, c]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu₁]
    simp only [RCLike.conj_to_real, one_pow, mul_one, sub_self]
  have hw_ne : w ≠ 0 := fun hw0 => by
    have hu₂_eq : u₂ = c • u₁ := sub_eq_zero.mp hw0
    have hc_sq : c ^ 2 = 1 := by
      have h1 : ‖u₂‖ ^ 2 = ‖c • u₁‖ ^ 2 := congrArg (fun x => ‖x‖ ^ 2) hu₂_eq
      rw [hu₂, norm_smul, hu₁, mul_one, Real.norm_eq_abs, sq_abs] at h1; linarith
    rcases mul_eq_zero.mp (by linarith : (c - 1) * (c + 1) = 0) with h | h
    · exact hne_pos (by rw [hu₂_eq, (by linarith : c = 1), one_smul])
    · exact hne_neg (by rw [hu₂_eq, (by linarith : c = -1), neg_one_smul, neg_neg])
  let e₁ := u₁; let e₂ := ‖w‖⁻¹ • w; have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have he₁₂ : inner ℝ e₂ e₁ = 0 := by
    dsimp [e₁, e₂]; rw [inner_smul_left, hw_orth, mul_zero]
  have he₂_fix : R e₂ = e₂ := by dsimp [e₂, w]; rw [map_smul, map_sub, map_smul, hfix₁, hfix₂]
  let mk3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun x y z => WithLp.toLp 2 ![x, y, z]
  let e₃ := mk3 (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2)
    (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)
  have h1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    have h1n : ‖e₁‖ ^ 2 = 1 := by rw [hu₁, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1n
  have h2sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
    have h2n : ‖e₂‖ ^ 2 = 1 := by rw [he₂_norm, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2n
  have h12_dot : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] using he₁₂
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![e₁ 0, e₂ 0, e₃ 0; e₁ 1, e₂ 1, e₃ 1; e₁ 2, e₂ 2, e₃ 2]
  have hBtB : B.transpose * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination h1sq
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three, h12_dot]
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three, e₃, mk3]; ring
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three, mul_comm (e₂ 0),
        mul_comm (e₂ 1), mul_comm (e₂ 2), h12_dot]
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination h2sq
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three, e₃, mk3]; ring
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three, e₃, mk3]; ring
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three, e₃, mk3]; ring
    · simp [B, Matrix.mul_apply, Fin.sum_univ_three, e₃, mk3]
      linear_combination (e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2) * h1sq + h2sq -
        (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) * h12_dot
  have hBBt : B * B.transpose = 1 := mul_eq_one_comm.mp hBtB
  let a := inner ℝ (R e₃) e₃
  have hparseval : ∀ v : EuclideanSpace ℝ (Fin 3),
      v = (inner ℝ v e₁) • e₁ + (inner ℝ v e₂) • e₂ + (inner ℝ v e₃) • e₃ := fun v => by
    ext i; fin_cases i
    · have h0 := congrFun (congrFun hBBt 0) 0; have h1 := congrFun (congrFun hBBt 0) 1
      have h2 := congrFun (congrFun hBBt 0) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply] at h0 h1 h2
      simp [B, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        at h0 h1 h2 ⊢
      linear_combination -v.ofLp 0 * h0 - v.ofLp 1 * h1 - v.ofLp 2 * h2
    · have h0 := congrFun (congrFun hBBt 1) 0; have h1 := congrFun (congrFun hBBt 1) 1
      have h2 := congrFun (congrFun hBBt 1) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply] at h0 h1 h2
      simp [B, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        at h0 h1 h2 ⊢
      linear_combination -v.ofLp 0 * h0 - v.ofLp 1 * h1 - v.ofLp 2 * h2
    · have h0 := congrFun (congrFun hBBt 2) 0; have h1 := congrFun (congrFun hBBt 2) 1
      have h2 := congrFun (congrFun hBBt 2) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply] at h0 h1 h2
      simp [B, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        at h0 h1 h2 ⊢
      linear_combination -v.ofLp 0 * h0 - v.ofLp 1 * h1 - v.ofLp 2 * h2
  have hdecomp : R e₃ = a • e₃ := by
    have h1 : inner ℝ (R e₃) e₁ = 0 := by
      dsimp [e₁]; rw [← hfix₁, R.inner_map_map, real_inner_comm]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, e₃,
        mk3]; ring
    have h2 : inner ℝ (R e₃) e₂ = 0 := by
      rw [← he₂_fix, R.inner_map_map, real_inner_comm]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, e₃,
        mk3]; ring
    rw [hparseval (R e₃), h1, h2, zero_smul, zero_smul, zero_add, zero_add]
  have hdetB : B.det = 1 := by
    simp [Matrix.det_fin_three, B, e₃, mk3]
    linear_combination (e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2) * h1sq + h2sq -
      (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) * h12_dot
  let M := LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 3)) (PiLp.basisFun 2 ℝ (Fin 3)) R.toLinearMap
  have hMB : M * B = B * !![1, 0, 0; 0, 1, 0; 0, 0, a] := by
    have hcol : ∀ j i : Fin 3, (M * B) i j = (R (mk3 (B 0 j) (B 1 j) (B 2 j))) i := fun j i => by
      have hv : mk3 (B 0 j) (B 1 j) (B 2 j) =
          B 0 j • PiLp.single 2 0 1 + B 1 j • PiLp.single 2 1 1 + B 2 j • PiLp.single 2 2 1 := by
        ext r; fin_cases r <;> simp [mk3]
      rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
      simp [M, Matrix.mul_apply, Fin.sum_univ_three, LinearMap.toMatrix_apply,
        PiLp.basisFun_apply, PiLp.basisFun_repr]; ring
    ext i j; rw [hcol]; fin_cases j <;> dsimp
    · rw [show mk3 (B 0 0) (B 1 0) (B 2 0) = e₁ by
        ext r; fin_cases r <;> simp [B, mk3], hfix₁]
      fin_cases i <;> simp [B, e₁, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [show mk3 (B 0 1) (B 1 1) (B 2 1) = e₂ by
        ext r; fin_cases r <;> simp [B, mk3], he₂_fix]
      fin_cases i <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [show mk3 (B 0 2) (B 1 2) (B 2 2) = e₃ by
        ext r; fin_cases r <;> simp [B, mk3], hdecomp]
      fin_cases i <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  have ha_one : a = 1 := by
    have hd := congrArg Matrix.det hMB
    rw [Matrix.det_mul, Matrix.det_mul, LinearMap.det_toMatrix, hdet, hdetB] at hd
    simp [Matrix.det_fin_three] at hd; linarith
  ext v : 1; conv_lhs => rw [hparseval v]
  simp only [map_add, map_smul, show R e₁ = e₁ from hfix₁, he₂_fix, hdecomp, ha_one, one_smul]
  exact (hparseval v).symm


private lemma not_halfTurn_image_zero_false (u c : HexCoord) :
    ((hexHalfTurn (0, 0)).trans (hexTranslate (2 * u.1, 2 * u.2)))
      (hexVertexPoint ((0, 0), false)) ≠ hexVertexPoint (c, false) := by
  intro hpt; have hht : ((hexHalfTurn (0, 0)).trans (hexTranslate (2 * u.1, 2 * u.2)))
      (hexVertexPoint ((0, 0), false)) = hexHalfTurn u (hexVertexPoint ((0, 0), false)) := by
    ext i; fin_cases i <;> simp [hexTranslate_apply, hexHalfTurn_apply] <;> ring
  rw [hht, hexHalfTurn_hexVertexPoint] at hpt
  cases congrArg Prod.snd (hexVertexPoint_injective hpt)

private lemma hexRot120_apply (x : Plane) : hexRot120 x = hexRot60 (hexRot60 x) := rfl

private lemma hexRot120_symm_eq (x : Plane) :
    hexRot120.symm x = mkPlane (-(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2 : ℝ) * x 1)
      ((Real.sqrt 3 / 2 : ℝ) * x 0 - (1 / 2 : ℝ) * x 1) := by
  apply hexRot120.injective; rw [hexRot120.apply_symm_apply]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  ext i; fin_cases i
  · simp [hexRot120_apply, hexRot60_apply_zero]; ring_nf; simp only [hsq, h3]; ring
  · simp [hexRot120_apply, hexRot60_apply_one]; ring_nf; simp only [hsq, h3]; ring

private lemma hexRot120_symm_coords (x : Plane) :
    (hexRot120.symm x) 0 = -(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2 : ℝ) * x 1 ∧
    (hexRot120.symm x) 1 = (Real.sqrt 3 / 2 : ℝ) * x 0 - (1 / 2 : ℝ) * x 1 := by
  rw [hexRot120_symm_eq]; simp

private lemma isRotation120_rot120_trans (w : HexCoord) :
    IsRotation120 (hexRot120.trans (hexTranslate w)) ∧
    IsRotation120 (hexRot120.symm.trans (hexTranslate w)) := by
  let v := hexCenter w; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  refine ⟨⟨(1 / 3 : ℝ) • (v - hexRot120.symm v), Or.inl fun x => by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, IsometryEquiv.trans_apply,
        hexTranslate_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        hexRot120_apply, hexRot120_symm_eq, mkPlane_apply_zero, mkPlane_apply_one]
    · simp [v]; ring_nf; simp only [hsq, h4]; ring
    · simp [v]; ring_nf; simp only [hsq, h3]; ring⟩,
    ⟨(1 / 3 : ℝ) • (v - hexRot120 v), Or.inr fun x => by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, IsometryEquiv.trans_apply,
        hexTranslate_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        hexRot120_apply, hexRot120_symm_eq, mkPlane_apply_zero, mkPlane_apply_one]
    · simp [v]; ring_nf; simp only [hsq, h4]; ring
    · simp [v]; ring_nf; simp only [h3]; ring⟩⟩

/-- Five-way equivalence for 3-fold rotational symmetry of a trihex signature `sig`. -/
theorem threeFoldRotationalSymmetry_tfae (sig : Signature) :
    List.TFAE [HasThreeFoldRotationalSymmetrySig sig, coincidingSig sig,
      sig = rot1 sig ∨ sig = rot2 sig ∨ rot1 sig = rot2 sig,
      ∀ w ∈ specialLattice sig, ∀ r : Plane ≃ᵢ Plane,
        (∀ x : Plane, r x = hexCenter w + hexRot60 (x - hexCenter w)) →
          MapsSpecialHexagons sig r,
      ∃ r : Plane ≃ᵢ Plane, IsRotation120 r ∧ MapsSpecialHexagons sig r] := by
  tfae_have 2 → 3 := fun h => Or.inl h.1.symm
  tfae_have 3 → 2 := by
    rintro (h1 | h2 | h12)
    · exact (coincidingSig_iff_rot1 sig).mpr h1.symm
    · exact (coincidingSig_iff_rot2 sig).mpr h2.symm
    · have h := congrArg rot1 h12; rw [rot1_rot1, rot1_rot2] at h
      exact (coincidingSig_iff_rot2 sig).mpr h
  tfae_have 2 → 4 := fun hc w hw r hr => by
    have hr_eq : (r : Plane → Plane) =
        ⇑(((hexTranslate (-w.1, -w.2)).trans hexRot60).trans (hexTranslate w)) := by
      ext x i; rw [hr x]; fin_cases i <;>
        simp [IsometryEquiv.trans_apply, hexTranslate_apply] <;> ring
    have hspec : PreservesSpecial sig r := by
      change r '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
        hexCenter '' (specialLattice sig : Set HexCoord)
      rw [hr_eq]
      change (hexTranslate w ∘ (hexRot60 ∘ hexTranslate (-w.1, -w.2))) '' _ = _
      rw [Set.image_comp, Set.image_comp, show (-w.1, -w.2) = -w from rfl,
        hexTranslate_specialLattice_image_eq sig (neg_mem hw),
        hexRot60_specialLattice, hc.2, hexTranslate_specialLattice_image_eq sig hw]
    have hC : r '' (hexCenter '' Set.univ) = hexCenter '' Set.univ := by
      rw [hr_eq]
      change (hexTranslate w ∘ (hexRot60 ∘ hexTranslate (-w.1, -w.2))) '' _ = _
      rw [Set.image_comp, Set.image_comp, hexTranslate_image_hexCenter,
        hexRot60_image_hexCenter, hexTranslate_image_hexCenter]
    exact mapsSpecialHexagons_of_preservesCenters sig r hC hspec
  tfae_have 4 → 5 := fun h4 => by
    have h60 := h4 (0, 0) (zero_mem _) hexRot60 fun x => by simp
    refine ⟨hexRot120, ⟨0, Or.inl fun x => by simp⟩, ?_⟩
    have him : Set.image (hexRot120 : Plane → Plane) =
        Set.image (hexRot60 : Plane → Plane) ∘ Set.image (hexRot60 : Plane → Plane) :=
      funext fun S => Set.image_comp hexRot60 hexRot60 S
    change (Set.image (hexRot120 : Plane → Plane)) '' _ = _
    change (Set.image (hexRot60 : Plane → Plane)) '' _ = _ at h60
    rw [him, Set.image_comp, h60, h60]
  tfae_have 5 → 3 := by
    rintro ⟨r, hr, hmaps⟩
    obtain ⟨hspec, _⟩ := mapsSpecialHexagons_imp_centers_and_vertices sig r hmaps
    obtain ⟨w₀, hw₀, htw₀⟩ := exists_hexCenter_of_image_zero sig r hspec
    have htr := hexTranslate_specialLattice_image_eq sig (neg_mem hw₀)
    have hcoe : (⇑(r.trans (hexTranslate (-w₀.1, -w₀.2))) : Plane → Plane) =
        ⇑(hexTranslate (-w₀.1, -w₀.2)) ∘ ⇑r := rfl
    rcases hr with ⟨p, hcw | hccw⟩
    · have hr0 : (⇑(r.trans (hexTranslate (-w₀.1, -w₀.2))) : Plane → Plane) = ⇑hexRot120 := by
        ext x i; rw [IsometryEquiv.trans_apply, hcw x, hexTranslate_apply, hexRot120_linear_decomp]
        have hp0 : p + hexRot120 (-p) = hexCenter w₀ := by
          have := hcw 0; simp only [zero_sub] at this; exact this.symm.trans htw₀.symm
        rw [hp0]; fin_cases i
        · simp
        · simp; ring
      have him : PreservesSpecial sig hexRot120 := by
        change hexRot120 '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
          hexCenter '' (specialLattice sig : Set HexCoord)
        change r '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
          hexCenter '' (specialLattice sig : Set HexCoord) at hspec
        rw [← hr0, hcoe, Set.image_comp, hspec, show (-w₀.1, -w₀.2) = -w₀ from rfl, htr]
      change hexRot120 '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
        hexCenter '' (specialLattice sig : Set HexCoord) at him
      rw [hexRot120_specialLattice] at him
      exact Or.inl (specialLattice_eq_of_image_eq him).symm
    · have hr0 : (⇑(r.trans (hexTranslate (-w₀.1, -w₀.2))) : Plane → Plane) = ⇑hexRot120.symm := by
        ext x i; rw [IsometryEquiv.trans_apply, hccw x, hexTranslate_apply,
          hexRot120_symm_linear_decomp]
        have hp0 : p + hexRot120.symm (-p) = hexCenter w₀ := by
          have := hccw 0; simp only [zero_sub] at this; exact this.symm.trans htw₀.symm
        rw [hp0]; fin_cases i
        · simp
        · simp; ring
      have him : PreservesSpecial sig hexRot120.symm := by
        change hexRot120.symm '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
          hexCenter '' (specialLattice sig : Set HexCoord)
        change r '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
          hexCenter '' (specialLattice sig : Set HexCoord) at hspec
        rw [← hr0, hcoe, Set.image_comp, hspec, show (-w₀.1, -w₀.2) = -w₀ from rfl, htr]
      change hexRot120.symm '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
        hexCenter '' (specialLattice sig : Set HexCoord) at him
      rw [hexRot120_symm_specialLattice] at him
      exact Or.inr (Or.inl (specialLattice_eq_of_image_eq him).symm)
  tfae_have 5 → 1 := by
    rintro ⟨r, hr, hmaps⟩
    obtain ⟨hspec, hvert⟩ := mapsSpecialHexagons_imp_centers_and_vertices sig r hmaps
    obtain ⟨ψ, R, hdet, hpow, hne, hequiv⟩ := equivariant_sphere_threeFold sig r hr hspec
    obtain ⟨φ, hφ⟩ := gridIso_of_isometry r hvert; let E := sphericalTrihexEmbeddingOfHomeo sig ψ
    let α := inducedTrihexGraphIso sig r ⟨φ, hφ⟩ hspec
    obtain ⟨w₀, _, htw₀⟩ := exists_hexCenter_of_image_zero sig r hspec
    have hα_mk := inducedTrihexGraphIso_mk sig r φ hφ hspec
    have hα_or : IsOrientationPreservingTrihexAuto sig α := fun x => Quotient.inductionOn x fun v
      => by
      change IsCyclicShift3 (α (trihexNbr0 sig (trihexVertexMk sig v)),
          α (trihexNbr1 sig (trihexVertexMk sig v)), α (trihexNbr2 sig (trihexVertexMk sig v)))
        (trihexNbr0 sig (α (trihexVertexMk sig v)), trihexNbr1 sig (α (trihexVertexMk sig v)),
          trihexNbr2 sig (α (trihexVertexMk sig v)))
      rw [trihexNbr0_mk, trihexNbr1_mk, trihexNbr2_mk, hα_mk v,
        trihexNbr0_mk, trihexNbr1_mk, trihexNbr2_mk,
        hα_mk (hexNbr0 v), hα_mk (hexNbr1 v), hα_mk (hexNbr2 v)]
      have h120_pt : ∀ w : HexGridVertex,
          hexVertexPoint (hexRot120GraphIso w) = hexRot120 (hexVertexPoint w) := by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
          calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
            _ = 3 * Real.sqrt 3 := by rw [hsq]
        rintro ⟨⟨ui, ki⟩, bi⟩; cases bi <;> ext r <;> fin_cases r <;>
          (simp [hexRot120_apply, hexRot120GraphIso_apply, hexRot60GraphIso_apply]; ring_nf;
           simp only [hsq, h3]; ring)
      rcases hr with ⟨p, hcw | hccw⟩
      · have hp0 : p + hexRot120 (-p) = hexCenter w₀ := by
          have := hcw 0; simp only [zero_sub] at this; exact this.symm.trans htw₀.symm
        have hφ_eq : φ = hexRot120GraphIso.trans (hexTranslateGraphIso w₀) := by
          apply RelIso.ext; intro u; apply hexVertexPoint_injective
          rw [← hφ u, hcw (hexVertexPoint u), hexRot120_linear_decomp p (hexVertexPoint u), hp0,
            RelIso.trans_apply, hexTranslateGraphIso_apply, ← hexTranslate_hexVertexPoint,
            h120_pt u]
          ext r; fin_cases r <;> simp [hexTranslate_apply, add_comm]
        right; right; rw [hφ_eq]
        simp only [RelIso.trans_apply, hexRot120GraphIso_nbr, hexTranslateGraphIso_nbr]
      · have hp0 : p + hexRot120.symm (-p) = hexCenter w₀ := by
          have := hccw 0; simp only [zero_sub] at this; exact this.symm.trans htw₀.symm
        have hφ_eq : φ = hexRot120GraphIso.symm.trans (hexTranslateGraphIso w₀) := by
          apply RelIso.ext; intro u; apply hexVertexPoint_injective
          have hsymm_pt : hexVertexPoint (hexRot120GraphIso.symm u) =
              hexRot120.symm (hexVertexPoint u) := by
            apply hexRot120.injective
            rw [hexRot120.apply_symm_apply, ← h120_pt, hexRot120GraphIso.apply_symm_apply]
          rw [← hφ u, hccw (hexVertexPoint u),
            hexRot120_symm_linear_decomp p (hexVertexPoint u), hp0,
            RelIso.trans_apply, hexTranslateGraphIso_apply, ← hexTranslate_hexVertexPoint,
            hsymm_pt]
          ext r; fin_cases r <;> simp [hexTranslate_apply, add_comm]
        right; left; rw [hφ_eq]
        simp only [RelIso.trans_apply, hexRot120GraphIso_symm_nbr, hexTranslateGraphIso_nbr]
    refine ⟨E, R, α, hdet, hpow, hne, hα_or, fun q => Quotient.inductionOn q fun v => ?_⟩
    change R (E.emb (trihexVertexMk sig v) : EuclideanSpace ℝ (Fin 3)) =
      (E.emb (α (trihexVertexMk sig v)) : EuclideanSpace ℝ (Fin 3))
    rw [hα_mk v, E.emb_eq, E.emb_eq, ← hφ v]
    change R (ψ (quotientMap sig (hexVertexPoint v)) : EuclideanSpace ℝ (Fin 3)) =
      (ψ (quotientMap sig (r (hexVertexPoint v))) : EuclideanSpace ℝ (Fin 3))
    rw [← hequiv]
  tfae_have 1 → 5 := by
    rintro ⟨E, R, α, hdet, hpow, hne, hα_or, hcomm⟩
    have h_no_trans : ∀ w : HexCoord,
        (∀ v : HexGridVertex,
          α (trihexVertexMk sig v) = trihexVertexMk sig (hexTranslateGraphIso w v)) →
        PreservesSpecial sig (hexTranslate w) → False := fun w hlift hspec => by
      obtain ⟨c, hc, heq⟩ := exists_hexCenter_of_image_zero sig (hexTranslate w) hspec
      have hw_mem : w ∈ specialLattice sig :=
        (hexCenter_injective (by simpa using heq.symm) : w = c) ▸ hc
      have hα3 : ∀ x : TrihexVertex sig, α (α (α x)) = x := fun x => by
        apply E.emb_injective; ext1
        have h1 := hcomm x; have h2 := hcomm (α x); have h3 := hcomm (α (α x))
        rw [← h3, ← h2, ← h1]
        simpa [pow_succ, pow_zero] using
          (by rw [hpow] : (R ^ 3) (E.emb x : EuclideanSpace ℝ (Fin 3)) =
            (1 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (E.emb x))
      have h3w := hα3 (trihexVertexMk sig ((0, 0), false))
      rw [hlift, hlift, hlift, show (hexTranslateGraphIso w
          (hexTranslateGraphIso w (hexTranslateGraphIso w ((0, 0), false)))) =
          ((3 * w.1, 3 * w.2), false) by
        ext <;> simp <;> omega] at h3w
      rcases Quotient.exact h3w with ⟨g, hg⟩
      have hpt : hexVertexPoint ((3 * w.1, 3 * w.2), false) =
          g.1 (hexVertexPoint ((0, 0), false)) := by
        change g • ((0, 0), false) = _ at hg
        rw [← hg, smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex]
      rcases (mem_orbifoldGroup_iff sig g.1).mp g.2 with ⟨u, hu, hg1 | hg2⟩
      · rw [hg1, hexTranslate_hexVertexPoint] at hpt; have heq := hexVertexPoint_injective hpt
        have hw1 : 3 * w.1 = 2 * u.1 := by
          have := congrArg (fun z : HexGridVertex => z.1.1) heq; simp at this; omega
        have hw2 : 3 * w.2 = 2 * u.2 := by
          have := congrArg (fun z : HexGridVertex => z.1.2) heq; simp at this; omega
        have hα_id : ∀ x : TrihexVertex sig, α x = x := fun x => Quotient.inductionOn x fun v => by
          change α (trihexVertexMk sig v) = trihexVertexMk sig v; rw [hlift]; apply Quotient.sound
          refine ⟨⟨hexTranslate w, (mem_orbifoldGroup_iff sig _).mpr ⟨(u.1 - w.1, u.2 - w.2),
            sub_mem hu hw_mem, Or.inl (by congr 1; ext <;> dsimp <;> omega)⟩⟩,
            hexVertexPoint_injective ?_⟩
          change hexVertexPoint (actHexGridVertex ⟨hexTranslate w, _⟩ v) = _
          rw [hexVertexPoint_actHexGridVertex, hexTranslate_hexVertexPoint]; rfl
        have hR_fix : ∀ x : TrihexVertex sig,
            R (E.emb x : EuclideanSpace ℝ (Fin 3)) = E.emb x := fun x => by rw [hcomm, hα_id]
        let pt := fun q => (E.emb (trihexVertexMk sig (fundamentalCoord sig q)) :
          EuclideanSpace ℝ (Fin 3))
        have hpt_n : ∀ q, ‖pt q‖ = 1 := fun q =>
          mem_sphere_zero_iff_norm.mp (E.emb (trihexVertexMk sig (fundamentalCoord sig q))).2
        have hpt_ne : ∀ q₁ q₂, q₁ ≠ q₂ → pt q₁ ≠ pt q₂ := fun q₁ q₂ hq h =>
          hq (fundamentalCoord_injective sig (E.emb_injective (Subtype.ext h)))
        let q₀₀ : Fin (sig.s + 1) × Fin (sig.b + 1) × Bool × Bool :=
          (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, false, false)
        let q₁₀ : Fin (sig.s + 1) × Fin (sig.b + 1) × Bool × Bool :=
          (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, true, false)
        let q₀₁ : Fin (sig.s + 1) × Fin (sig.b + 1) × Bool × Bool :=
          (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, false, true)
        by_cases hneg1 : pt q₀₀ = -pt q₁₀
        · refine hne (orthogonal_r3_eq_one_of_fixes_two_indep R hdet (hpt_n q₀₀) (hpt_n q₀₁)
            (hpt_ne q₀₀ q₀₁ (fun h => by simp [q₀₀, q₀₁] at h))
            (fun h => hpt_ne q₁₀ q₀₁ (fun h' => by simp [q₁₀, q₀₁] at h')
              (neg_injective (hneg1 ▸ h)))
            (hR_fix _) (hR_fix _))
        · refine hne (orthogonal_r3_eq_one_of_fixes_two_indep R hdet (hpt_n q₀₀) (hpt_n q₁₀)
            (hpt_ne q₀₀ q₁₀ (fun h => by simp [q₀₀, q₁₀] at h)) hneg1 (hR_fix _) (hR_fix _))
      · rw [hg2] at hpt; exact not_halfTurn_image_zero_false u (3 * w.1, 3 * w.2) hpt.symm
    obtain ⟨j, w, hlift, hspec⟩ := lift_orientation_preserving_auto sig α hα_or
    fin_cases j
    · exact False.elim (h_no_trans w hlift hspec)
    · refine ⟨_, (isRotation120_rot120_trans _).1,
        mapsSpecialHexagons_of_preservesCenters sig _ ?_ hspec⟩
      change (hexTranslate (w.1, w.2 + 1) ∘ hexRot120) '' _ = _
      rw [Set.image_comp, hexRot120_image_hexCenter, hexTranslate_image_hexCenter]
    · refine ⟨_, (isRotation120_rot120_trans _).2,
        mapsSpecialHexagons_of_preservesCenters sig _ ?_ hspec⟩
      change (hexTranslate (w.1 + 1, w.2) ∘ hexRot120.symm) '' _ = _
      rw [Set.image_comp, isometry_symm_image_eq hexRot120 _ _ hexRot120_image_hexCenter,
        hexTranslate_image_hexCenter]
  tfae_finish

private lemma isReflectionPlane_three_axes :
    IsReflectionPlane hexReflectVertical ∧ IsReflectionPlane (hexReflectVertical.trans hexRot120) ∧
    IsReflectionPlane (hexReflectVertical.trans hexRot120.symm) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨0, mkPlane 0 1, ?_, fun x => ?_⟩,
    ⟨0, mkPlane (Real.sqrt 3 / 2) (1 / 2), ?_, fun x => ?_⟩,
    ⟨0, mkPlane (Real.sqrt 3 / 2) (-1 / 2), ?_, fun x => ?_⟩⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  · ext i; fin_cases i <;> simp [EuclideanSpace.inner_eq_star_dotProduct]; ring
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [mkPlane_apply_zero, mkPlane_apply_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 by linear_combination (1 / 4 : ℝ) * hsq,
      Real.sqrt_one]
  · ext i; fin_cases i
    · change hexRot60 (hexRot60 (hexReflectVertical x)) 0 = _
      simp [EuclideanSpace.inner_eq_star_dotProduct]; ring_nf; rw [hsq]; ring
    · change hexRot60 (hexRot60 (hexReflectVertical x)) 1 = _
      simp [EuclideanSpace.inner_eq_star_dotProduct]; linear_combination -((1 / 4 : ℝ) * x 1) * hsq
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [mkPlane_apply_zero, mkPlane_apply_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (Real.sqrt 3 / 2) ^ 2 + (-1 / 2 : ℝ) ^ 2 = 1 by linear_combination (1 / 4 : ℝ) * hsq,
      Real.sqrt_one]
  · obtain ⟨hc0, hc1⟩ := hexRot120_symm_coords (hexReflectVertical x); ext i; fin_cases i
    · change (hexRot120.symm (hexReflectVertical x)) 0 = _; rw [hc0]
      simp [EuclideanSpace.inner_eq_star_dotProduct]; ring_nf; rw [hsq]; ring
    · change (hexRot120.symm (hexReflectVertical x)) 1 = _; rw [hc1]
      simp [EuclideanSpace.inner_eq_star_dotProduct]; ring_nf

private noncomputable def det2Plane (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0
private lemma det2Plane_cyclic (a b c : Plane) :
    det2Plane (b - a) (c - a) = det2Plane (c - b) (a - b) := by dsimp [det2Plane]; ring

private lemma det2Plane_reflection_neg {m : Plane ≃ᵢ Plane} (hm : IsReflectionPlane m)
    (x₀ a b : Plane) : det2Plane (m a - m x₀) (m b - m x₀) = -det2Plane (a - x₀) (b - x₀) := by
  obtain ⟨p, u, hu, hmeq⟩ := hm
  have hlin : ∀ v : Plane, m v - m x₀ = (2 * inner ℝ (v - x₀) u) • u - (v - x₀) := fun v => by
    have h1 := @reflection_linear_part m p u hmeq v
    have h2 := @reflection_linear_part m p u hmeq x₀
    calc m v - m x₀ = (m v - m 0) - (m x₀ - m 0) := by abel
      _ = ((2 * inner ℝ v u) • u - (2 * inner ℝ x₀ u) • u) - (v - x₀) := by rw [h1, h2]; module
      _ = (2 * inner ℝ (v - x₀) u) • u - (v - x₀) := by rw [← sub_smul, ← mul_sub, ← inner_sub_left]
  have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu2
  rw [hlin a, hlin b]; dsimp [det2Plane]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    PiLp.sub_apply]
  linear_combination (-2 : ℝ) * ((a.ofLp 0 - x₀.ofLp 0) * (b.ofLp 1 - x₀.ofLp 1) -
      (a.ofLp 1 - x₀.ofLp 1) * (b.ofLp 0 - x₀.ofLp 0)) * hu_sq

private lemma hexGridGraph_adj_nbr_cases (v z : HexGridVertex) (hz : hexGridGraph.Adj v z) :
    z = hexNbr0 v ∨ z = hexNbr1 v ∨ z = hexNbr2 v := by
  rw [hexGridGraph_adj_iff] at hz; rcases v with ⟨⟨u, k⟩, bv⟩; rcases z with ⟨⟨uz, kz⟩, bz⟩
  cases bv <;> cases bz <;> simp at hz ⊢ <;> tauto

private lemma hexCoord_norm_one_cases {a b : ℤ} (h : a ^ 2 + a * b + b ^ 2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨
    (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1) := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg (a + 2 * b)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
  interval_cases a <;> interval_cases b <;> omega

private lemma reflection_preserving_grid_is_six_axes (m : Plane ≃ᵢ Plane)
    (hm : IsReflectionPlane m) (hm0 : m 0 = 0) (hvert : PreservesVertices m) :
    ∃ r₀ : Plane ≃ᵢ Plane, (r₀ = hexReflectVertical ∨ r₀ = hexReflectVertical.trans hexRot120 ∨
        r₀ = hexReflectVertical.trans hexRot120.symm) ∧
      (m = r₀ ∨ m = r₀.trans (hexHalfTurn (0, 0))) := by
  rcases hm with ⟨p, u, hu_norm, hmeq⟩
  have hm_lin : ∀ v : Plane, m v = (2 * inner ℝ v u) • u - v := fun v => by
    have h := @reflection_linear_part m p u hmeq v; rwa [hm0, sub_zero] at h
  have hmid_ft : ∀ u₁ v₁ u₂ v₂ : ℤ,
      ‖hexVertexPoint ((u₁, v₁), false) - hexVertexPoint ((u₂, v₂), true)‖ ^ 2 = 4 →
      ∃ c' : HexCoord,
        (1 / 2 : ℝ) • (hexVertexPoint ((u₁, v₁), false) + hexVertexPoint ((u₂, v₂), true)) =
          hexCenter c' := fun u₁ v₁ u₂ v₂ hdist2 => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hdist2
    simp only [Fin.isValue, PiLp.sub_apply, hexVertexPoint_false, hexVertexPoint_true,
      PiLp.add_apply, hexCenter_apply_zero, hexCenter_apply_one, hexVertexOffset0_apply_zero,
      hexVertexOffset0_apply_one, hexVertexOffset1_apply_zero, hexVertexOffset1_apply_one] at hdist2
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    set du : ℤ := u₁ - u₂; set dv : ℤ := du + 2 * (v₁ - v₂)
    have hZ : (3 * du + 2) ^ 2 + 3 * dv ^ 2 = 16 := by
      have hR : ((3 * ((u₁ : ℝ) - u₂) + 2) ^ 2 +
          3 * (((u₁ : ℝ) - u₂) + 2 * ((v₁ : ℝ) - v₂)) ^ 2) = 16 := by
        linear_combination 4 * hdist2 - (((u₁ : ℝ) - u₂) + 2 * ((v₁ : ℝ) - v₂)) ^ 2 * hsq
      have hR' : (((3 * du + 2 : ℤ) ^ 2 + 3 * dv ^ 2 : ℤ) : ℝ) = 16 := by
        simpa [du, dv] using hR
      exact_mod_cast hR'
    have h1 : -4 ≤ 3 * du + 2 ∧ 3 * du + 2 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
    have hpt : ∀ c' : HexCoord, u₁ + u₂ = 2 * c'.1 →
        (u₁ + u₂) + 2 * (v₁ + v₂) + 2 = 2 * c'.1 + 4 * c'.2 →
        (1 / 2 : ℝ) • (hexVertexPoint ((u₁, v₁), false) + hexVertexPoint ((u₂, v₂), true)) =
          hexCenter c' := fun c' hx hy => by
      have hxR : (u₁ : ℝ) + u₂ = 2 * c'.1 := by exact_mod_cast hx
      have hyR : ((u₁ : ℝ) + u₂) + 2 * ((v₁ : ℝ) + v₂) + 2 = 2 * c'.1 + 4 * c'.2 := by
        exact_mod_cast hy
      ext i; fin_cases i <;> simp only [one_div, hexVertexPoint_false, hexVertexPoint_true,
        smul_add, Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        hexCenter_apply_zero, hexCenter_apply_one, smul_eq_mul, hexVertexOffset0_apply_zero,
        hexVertexOffset0_apply_one, hexVertexOffset1_apply_zero, hexVertexOffset1_apply_one]
      · linarith
      · linear_combination (Real.sqrt 3 / 4) * hyR
    rcases (by omega : du = -2 ∨ du = -1 ∨ du = 0) with hdu_eq | hdu_eq | hdu_eq
    · rw [hdu_eq] at hZ; have hdv0 : dv = 0 := by nlinarith
      exact ⟨(u₁ + 1, v₁), hpt _ (by omega) (by omega)⟩
    · rw [hdu_eq] at hZ; have hsq5 : dv ^ 2 = 5 := by linarith
      have hb : -2 ≤ dv ∧ dv ≤ 2 :=
        ⟨by nlinarith [sq_nonneg (dv + 3)], by nlinarith [sq_nonneg (dv - 3)]⟩
      exfalso
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (by omega : dv - 2 ≤ 0) (by omega : 0 ≤ dv + 2)]
    · rw [hdu_eq] at hZ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : dv ^ 2 = (2 : ℤ) ^ 2) with hdv_eq | hdv_eq
      · exact ⟨(u₁, v₁), hpt _ (by omega) (by omega)⟩
      · exact ⟨(u₁, v₁ + 1), hpt _ (by omega) (by omega)⟩
  have hmid_hex : ∀ c : HexCoord, ∃ c' : HexCoord, m (hexCenter c) = hexCenter c' := fun c => by
    obtain ⟨φ, hφ⟩ := gridIso_of_isometry m hvert
    let w₁ := φ (c, false); let w₂ := φ ((c.1, c.2 - 1), true)
    have hdist2 : ‖hexVertexPoint w₁ - hexVertexPoint w₂‖ ^ 2 = 4 := by
      dsimp [w₁, w₂]; rw [← hφ, ← hφ, ← dist_eq_norm, m.dist_eq, dist_eq_norm,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); linear_combination hsq
    have hmid_eq : m (hexCenter c) = (1 / 2 : ℝ) • (hexVertexPoint w₁ + hexVertexPoint w₂) := by
      have hc_mid : hexCenter c = (1 / 2 : ℝ) • (hexVertexPoint (c, false) +
          hexVertexPoint ((c.1, c.2 - 1), true)) := by ext i; fin_cases i <;> simp <;> ring
      dsimp [w₁, w₂]; rw [← hφ, ← hφ, hc_mid, hm_lin, hm_lin, hm_lin, inner_smul_left,
        inner_add_left, RCLike.conj_to_real]; module
    rw [hmid_eq]; rcases w₁ with ⟨⟨u₁, v₁⟩, b₁⟩; rcases w₂ with ⟨⟨u₂, v₂⟩, b₂⟩
    cases b₁ <;> cases b₂
    · exfalso; rw [hexVertexPoint_false, hexVertexPoint_false, add_sub_add_right_eq_sub,
        ← hexCenter_sub, norm_sq_hexCenter] at hdist2
      have : (3 : ℤ) * ((u₁ - u₂) ^ 2 + (u₁ - u₂) * (v₁ - v₂) + (v₁ - v₂) ^ 2) = 4 := by
        exact_mod_cast hdist2
      omega
    · exact hmid_ft u₁ v₁ u₂ v₂ hdist2
    · rw [add_comm]; exact hmid_ft u₂ v₂ u₁ v₁ (by rwa [norm_sub_rev])
    · exfalso; rw [hexVertexPoint_true, hexVertexPoint_true, add_sub_add_right_eq_sub,
        ← hexCenter_sub, norm_sq_hexCenter] at hdist2
      have : (3 : ℤ) * ((u₁ - u₂) ^ 2 + (u₁ - u₂) * (v₁ - v₂) + (v₁ - v₂) ^ 2) = 4 := by
        exact_mod_cast hdist2
      omega
  obtain ⟨⟨a₁, b₁⟩, hm1⟩ := hmid_hex (1, 0); obtain ⟨⟨a₂, b₂⟩, hm2⟩ := hmid_hex (0, 1)
  have hnorm_of : ∀ c₁ c₂ : HexCoord, m (hexCenter c₁) = hexCenter c₂ →
      c₂.1 ^ 2 + c₂.1 * c₂.2 + c₂.2 ^ 2 = c₁.1 ^ 2 + c₁.1 * c₁.2 + c₁.2 ^ 2 := fun c₁ c₂ hc => by
    have h1 : ‖hexCenter c₂‖ ^ 2 = ‖hexCenter c₁‖ ^ 2 := by
      rw [← hc, ← sub_zero (m (hexCenter c₁)), ← hm0, ← sub_zero (hexCenter c₁),
        ← dist_eq_norm, ← dist_eq_norm, m.dist_eq]; simp [sub_zero]
    rw [norm_sq_hexCenter, norm_sq_hexCenter] at h1
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) (by simpa using h1) :
      ((c₂.1 : ℝ) ^ 2 + c₂.1 * c₂.2 + c₂.2 ^ 2) = (c₁.1 : ℝ) ^ 2 + c₁.1 * c₁.2 + c₁.2 ^ 2)
  have hnorm1 : a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 = 1 := by simpa using hnorm_of (1, 0) _ hm1
  have hnorm2 : a₂ ^ 2 + a₂ * b₂ + b₂ ^ 2 = 1 := by simpa using hnorm_of (0, 1) _ hm2
  have hm11 : m (hexCenter (1, 1)) = hexCenter (a₁ + a₂, b₁ + b₂) :=
    calc m (hexCenter (1, 1)) = m (hexCenter (1, 0) + hexCenter (0, 1)) := by
          rw [← hexCenter_add]; rfl
      _ = (2 * inner ℝ (hexCenter (1, 0) + hexCenter (0, 1)) u) • u -
            (hexCenter (1, 0) + hexCenter (0, 1)) := hm_lin _
      _ = ((2 * inner ℝ (hexCenter (1, 0)) u) • u - hexCenter (1, 0)) +
            ((2 * inner ℝ (hexCenter (0, 1)) u) • u - hexCenter (0, 1)) := by
          rw [inner_add_left]; module
      _ = m (hexCenter (1, 0)) + m (hexCenter (0, 1)) := by rw [← hm_lin, ← hm_lin]
      _ = hexCenter (a₁ + a₂, b₁ + b₂) := by rw [hm1, hm2, ← hexCenter_add]
  have hnorm11 : (a₁ + a₂) ^ 2 + (a₁ + a₂) * (b₁ + b₂) + (b₁ + b₂) ^ 2 = 3 := by
    simpa using hnorm_of (1, 1) _ hm11
  have hdet_neg :=
    det2Plane_reflection_neg ⟨p, u, hu_norm, hmeq⟩ 0 (hexCenter (1, 0)) (hexCenter (0, 1))
  rw [hm0, sub_zero, sub_zero, sub_zero, sub_zero, hm1, hm2] at hdet_neg
  have hdetZ : a₁ * b₂ - b₁ * a₂ = -1 := by
    dsimp [det2Plane] at hdet_neg; simp only [hexCenter_apply_zero, hexCenter_apply_one] at hdet_neg
    have hR : ((a₁ : ℝ) * b₂ - b₁ * a₂) * ((3 / 2 : ℝ) * Real.sqrt 3) =
        (-1 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt 3) := by linarith
    exact Int.cast_injective
      (mul_right_cancel₀ (by positivity : ((3 / 2 : ℝ) * Real.sqrt 3) ≠ 0) (by push_cast; exact hR))
  have hmatch : ∀ f : Plane ≃ᵢ Plane, (∀ α β : ℝ, f (α • hexCenter (1, 0) + β • hexCenter (0, 1)) =
        α • f (hexCenter (1, 0)) + β • f (hexCenter (0, 1))) →
      f (hexCenter (1, 0)) = hexCenter (a₁, b₁) → f (hexCenter (0, 1)) = hexCenter (a₂, b₂) →
      m = f := fun f hf_lin hf1 hf2 => by
    have hdecomp : ∀ x : Plane, x = ((2 / 3 : ℝ) * x 0) • hexCenter (1, 0) +
        ((1 / Real.sqrt 3 : ℝ) * x 1 - (1 / 3 : ℝ) * x 0) • hexCenter (0, 1) := fun x => by
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      ext r; fin_cases r
      · simp only [Fin.zero_eta, Fin.isValue, one_div, PiLp.add_apply, PiLp.smul_apply,
          hexCenter_apply_zero, Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero,
          smul_eq_mul]; ring
      · simp only [Fin.mk_one, Fin.isValue, one_div, PiLp.add_apply, PiLp.smul_apply,
          hexCenter_apply_one, Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero,
          smul_eq_mul, zero_add]; field_simp; ring
    have hm_lin2 : ∀ α β : ℝ, m (α • hexCenter (1, 0) + β • hexCenter (0, 1)) =
        α • m (hexCenter (1, 0)) + β • m (hexCenter (0, 1)) := fun α β => by
      rw [hm_lin, hm_lin, hm_lin, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]; module
    ext x i; rw [hdecomp x, hm_lin2, hf_lin, hm1, hm2, hf1, hf2]
  have hlin_r0 : ∀ α β : ℝ, hexReflectVertical (α • hexCenter (1, 0) + β • hexCenter (0, 1)) =
      α • hexReflectVertical (hexCenter (1, 0)) + β • hexReflectVertical (hexCenter (0, 1)) :=
    fun α β => by ext i; fin_cases i <;> simp
  have hlin_r1 : ∀ α β : ℝ, (hexReflectVertical.trans hexRot120)
      (α • hexCenter (1, 0) + β • hexCenter (0, 1)) =
      α • (hexReflectVertical.trans hexRot120) (hexCenter (1, 0)) +
        β • (hexReflectVertical.trans hexRot120) (hexCenter (0, 1)) := fun α β => by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, IsometryEquiv.trans_apply,
        hexRot120_apply, hexRot60_apply_zero, hexRot60_apply_one,
        hexReflectVertical_apply_zero, hexReflectVertical_apply_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hlin_r2 : ∀ α β : ℝ, (hexReflectVertical.trans hexRot120.symm)
      (α • hexCenter (1, 0) + β • hexCenter (0, 1)) =
      α • (hexReflectVertical.trans hexRot120.symm) (hexCenter (1, 0)) +
        β • (hexReflectVertical.trans hexRot120.symm) (hexCenter (0, 1)) := fun α β => by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, (hexRot120_symm_coords _).1,
      (hexRot120_symm_coords _).2] <;> ring
  have hlin_ht : ∀ f : Plane ≃ᵢ Plane, (∀ α β : ℝ, f (α • hexCenter (1, 0) + β • hexCenter (0, 1)) =
        α • f (hexCenter (1, 0)) + β • f (hexCenter (0, 1))) →
      ∀ α β : ℝ, (f.trans (hexHalfTurn (0, 0))) (α • hexCenter (1, 0) + β • hexCenter (0, 1)) =
        α • (f.trans (hexHalfTurn (0, 0))) (hexCenter (1, 0)) +
          β • (f.trans (hexHalfTurn (0, 0))) (hexCenter (0, 1)) := fun f hf α β => by
    simp only [IsometryEquiv.trans_apply, hf, hexHalfTurn_apply, hexCenter_zero, smul_zero,
      zero_sub]; module
  rcases hexCoord_norm_one_cases hnorm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hexCoord_norm_one_cases hnorm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try (exfalso; omega)
  · exact ⟨_, Or.inr (Or.inl rfl), Or.inl (hmatch _ hlin_r1
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexRot120_hexCenter])
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexRot120_hexCenter]))⟩
  · exact ⟨_, Or.inr (Or.inr rfl), Or.inr (hmatch _ (hlin_ht _ hlin_r2)
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexRot120_symm_hexCenter,
        hexHalfTurn_apply, ← hexCenter_neg])
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexRot120_symm_hexCenter,
        hexHalfTurn_apply, ← hexCenter_neg]))⟩
  · exact ⟨_, Or.inl rfl, Or.inl (hmatch _ hlin_r0
      (by simp [hexReflectVertical_hexCenter]) (by simp [hexReflectVertical_hexCenter]))⟩
  · exact ⟨_, Or.inr (Or.inl rfl), Or.inr (hmatch _ (hlin_ht _ hlin_r1)
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexRot120_hexCenter,
        hexHalfTurn_apply, ← hexCenter_neg])
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexRot120_hexCenter,
        hexHalfTurn_apply, ← hexCenter_neg]))⟩
  · exact ⟨_, Or.inr (Or.inr rfl), Or.inl (hmatch _ hlin_r2
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter,
        hexRot120_symm_hexCenter])
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter,
        hexRot120_symm_hexCenter]))⟩
  · exact ⟨_, Or.inl rfl, Or.inr (hmatch _ (hlin_ht _ hlin_r0)
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexHalfTurn_apply,
        ← hexCenter_neg])
      (by simp [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexHalfTurn_apply,
        ← hexCenter_neg]))⟩

private lemma mirrorSig_of_axis_image (sig : Signature) (r₀ : Plane ≃ᵢ Plane)
    (hr₀ : r₀ = hexReflectVertical ∨ r₀ = hexReflectVertical.trans hexRot120 ∨
      r₀ = hexReflectVertical.trans hexRot120.symm) (hspec : PreservesSpecial sig r₀) :
    SigEquiv sig (mirrorSig sig) := by
  change r₀ '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
    hexCenter '' (specialLattice sig : Set HexCoord) at hspec
  rcases hr₀ with rfl | rfl | rfl
  · rw [hexReflectVertical_specialLattice] at hspec
    exact Or.inl (specialLattice_eq_of_image_eq hspec)
  · have h := hspec; change (⇑hexRot120 ∘ ⇑hexReflectVertical) '' _ = _ at h
    rw [Set.image_comp, hexReflectVertical_specialLattice, hexRot120_specialLattice] at h
    have hr := congrArg rot2 (specialLattice_eq_of_image_eq h); rw [rot2_rot1] at hr
    exact Or.inr (Or.inr hr)
  · have h := hspec; change (⇑hexRot120.symm ∘ ⇑hexReflectVertical) '' _ = _ at h
    rw [Set.image_comp, hexReflectVertical_specialLattice, hexRot120_symm_specialLattice] at h
    have hr := congrArg rot1 (specialLattice_eq_of_image_eq h); rw [rot1_rot2] at hr
    exact Or.inr (Or.inl hr)

/-- Five-way equivalence for mirror symmetry of a trihex signature `sig`. -/
theorem mirrorSymmetry_tfae (sig : Signature) : List.TFAE [HasMirrorSymmetrySig sig,
    ∀ sig', SigEquiv sig sig' → SigEquiv sig' (mirrorSig sig'),
    ∃ sig', SigEquiv sig sig' ∧ SigEquiv sig' (mirrorSig sig'),
    MapsSpecialHexagons sig hexReflectVertical ∨
    MapsSpecialHexagons sig (hexReflectVertical.trans hexRot120) ∨
    MapsSpecialHexagons sig (hexReflectVertical.trans hexRot120.symm),
    ∃ m : Plane ≃ᵢ Plane, IsReflectionPlane m ∧ MapsSpecialHexagons sig m] := by
  have hht_cancel : ∀ r₀ : Plane ≃ᵢ Plane,
      PreservesSpecial sig (r₀.trans (hexHalfTurn (0, 0))) → PreservesSpecial sig r₀ :=
    fun r₀ hsp => by
      have hht_inv : PreservesSpecial sig (hexHalfTurn (0, 0)) :=
        isometry_image_eq_of_center_map sig (hexHalfTurn (0, 0)) (fun c => (-c.1, -c.2))
          (fun c => (-c.1, -c.2))
          (fun c => by ext i; fin_cases i <;> simp [hexHalfTurn_apply]; ring)
          (fun c => by ext <;> simp)
          (fun c => ⟨fun h => neg_mem h, fun h => by simpa using neg_mem h⟩)
      have hht_invol : ∀ S : Set Plane, hexHalfTurn (0, 0) '' (hexHalfTurn (0, 0) '' S) = S :=
        fun S => by
          ext x; simp only [Set.mem_image]
          exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [hexHalfTurn_apply] using hy,
            fun hx => ⟨hexHalfTurn (0, 0) x, ⟨x, hx, rfl⟩, by simp [hexHalfTurn_apply]⟩⟩
      change (r₀.trans (hexHalfTurn (0, 0))) ''
        (hexCenter '' (specialLattice sig : Set HexCoord)) =
        hexCenter '' (specialLattice sig : Set HexCoord) at hsp
      change r₀ '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
        hexCenter '' (specialLattice sig : Set HexCoord)
      change (⇑(hexHalfTurn (0, 0)) ∘ ⇑r₀) '' _ = _ at hsp
      rw [Set.image_comp] at hsp
      calc r₀ '' (hexCenter '' (specialLattice sig : Set HexCoord))
          = hexHalfTurn (0, 0) '' (hexHalfTurn (0, 0) ''
              (r₀ '' (hexCenter '' (specialLattice sig : Set HexCoord)))) := (hht_invol _).symm
        _ = hexHalfTurn (0, 0) '' (hexCenter '' (specialLattice sig : Set HexCoord)) := by
            rw [hsp]
        _ = hexCenter '' (specialLattice sig : Set HexCoord) := hht_inv
  tfae_have 2 → 3 := fun h => ⟨sig, sigEquiv_refl sig, h sig (sigEquiv_refl sig)⟩
  tfae_have 3 → 2 := by
    rintro ⟨sig₁, heq₁, hm₁⟩ sig₂ heq₂
    rcases sigEquiv_trans (sigEquiv_symm heq₂) heq₁ with rfl | rfl | rfl
    · exact hm₁
    · rcases hm₁ with hm | hm | hm
      · rw [mirrorSig_rot1] at hm; have h := congrArg rot1 hm; rw [rot1_rot2, rot1_rot1] at h
        exact Or.inr (Or.inr h)
      · rw [mirrorSig_rot1, rot1_rot1] at hm; have h := congrArg rot1 hm
        rw [rot1_rot2, rot1_rot2] at h; exact Or.inl h
      · rw [mirrorSig_rot1] at hm; have h := congrArg rot1 hm; rw [rot1_rot2, rot1_rot2] at h
        exact Or.inr (Or.inl h)
    · rcases hm₁ with hm | hm | hm
      · rw [mirrorSig_rot2] at hm; have h := congrArg rot2 hm; rw [rot2_rot1, rot2_rot2] at h
        exact Or.inr (Or.inl h)
      · rw [mirrorSig_rot2] at hm; have h := congrArg rot2 hm; rw [rot2_rot1, rot2_rot1] at h
        exact Or.inr (Or.inr h)
      · rw [mirrorSig_rot2, rot2_rot2] at hm; have h := congrArg rot2 hm
        rw [rot2_rot1, rot2_rot1] at h; exact Or.inl h
  tfae_have 2 → 4 := fun h2 => by
    rcases h2 sig (sigEquiv_refl sig) with hm | hm | hm
    · refine Or.inl (mapsSpecialHexagons_of_preservesCenters sig _
        hexReflectVertical_image_hexCenter ?_)
      rw [hexReflectVertical_specialLattice, hm]
    · refine Or.inr (Or.inr (mapsSpecialHexagons_of_preservesCenters sig _ ?_ ?_))
      · change (hexRot120.symm ∘ hexReflectVertical) '' _ = _
        rw [Set.image_comp, hexReflectVertical_image_hexCenter,
          isometry_symm_image_eq hexRot120 _ _ hexRot120_image_hexCenter]
      · change (hexRot120.symm ∘ hexReflectVertical) '' _ = _
        rw [Set.image_comp, hexReflectVertical_specialLattice, hm, hexRot120_symm_specialLattice,
          rot2_rot1]
    · refine Or.inr (Or.inl (mapsSpecialHexagons_of_preservesCenters sig _ ?_ ?_))
      · change (hexRot120 ∘ hexReflectVertical) '' _ = _
        rw [Set.image_comp, hexReflectVertical_image_hexCenter, hexRot120_image_hexCenter]
      · change (hexRot120 ∘ hexReflectVertical) '' _ = _
        rw [Set.image_comp, hexReflectVertical_specialLattice, hm, hexRot120_specialLattice,
          rot1_rot2]
  tfae_have 4 → 5 := by
    obtain ⟨hr0, hr1, hr2⟩ := isReflectionPlane_three_axes
    rintro (h | h | h) <;> [exact ⟨_, hr0, h⟩; exact ⟨_, hr1, h⟩; exact ⟨_, hr2, h⟩]
  tfae_have 5 → 3 := by
    rintro ⟨m, hm, hmaps⟩
    obtain ⟨hspec, hvert⟩ := mapsSpecialHexagons_imp_centers_and_vertices sig m hmaps
    obtain ⟨w₀, hw₀, htw₀⟩ := exists_hexCenter_of_image_zero sig m hspec
    let m₀ := m.trans (hexTranslate (-w₀.1, -w₀.2)); have hneg := hexCenter_neg w₀
    have hm₀_refl : IsReflectionPlane m₀ := by
      obtain ⟨p, u, hu, hmeq⟩ := hm; refine ⟨0, u, hu, fun x => ?_⟩
      dsimp [m₀, IsometryEquiv.trans_apply, hexTranslate_apply]
      rw [hneg, htw₀, ← sub_eq_add_neg]; simp only [zero_add, sub_zero]
      exact reflection_linear_part hmeq x
    have hm₀_0 : m₀ 0 = 0 := by
      dsimp [m₀, IsometryEquiv.trans_apply, hexTranslate_apply]; rw [hneg, htw₀, add_neg_cancel]
    have hcoe : (⇑m₀ : Plane → Plane) = ⇑(hexTranslate (-w₀.1, -w₀.2)) ∘ ⇑m := rfl
    have hm₀_spec : PreservesSpecial sig m₀ := by
      have htr := hexTranslate_specialLattice_image_eq sig (neg_mem hw₀)
      change (hexTranslate (-w₀.1, -w₀.2)) '' _ = _ at htr
      change m '' _ = _ at hspec
      change m₀ '' _ = _
      rw [hcoe, Set.image_comp, hspec, show (-w₀.1, -w₀.2) = -w₀ from rfl]; exact htr
    have hm₀_vert : PreservesVertices m₀ := by
      change m '' _ = _ at hvert
      change m₀ '' _ = _
      rw [hcoe, Set.image_comp, hvert, hexTranslate_image_hexVertexPoint]
    obtain ⟨r₀, hr₀_cases, hm₀_eq⟩ := reflection_preserving_grid_is_six_axes m₀ hm₀_refl hm₀_0
      hm₀_vert
    refine ⟨sig, sigEquiv_refl sig, mirrorSig_of_axis_image sig r₀ hr₀_cases ?_⟩
    rcases hm₀_eq with h | h
    · rwa [← h]
    · exact hht_cancel r₀ (h ▸ hm₀_spec)
  tfae_have 5 → 1 := by
    rintro ⟨m, hm, hmaps⟩
    obtain ⟨hspec, hvert⟩ := mapsSpecialHexagons_imp_centers_and_vertices sig m hmaps
    obtain ⟨ψ, M, hdet, hpow, hfix, hequiv⟩ := equivariant_sphere_mirror sig m hm hspec
    obtain ⟨φ, hφ⟩ := gridIso_of_isometry m hvert; let E := sphericalTrihexEmbeddingOfHomeo sig ψ
    let α := inducedTrihexGraphIso sig m ⟨φ, hφ⟩ hspec
    have hα_mk := inducedTrihexGraphIso_mk sig m φ hφ hspec
    have hα_rev : IsOrientationReversingTrihexAuto sig α := fun x =>
      Quotient.inductionOn x fun v => by
      change IsCyclicShift3
        (α (trihexNbr0 sig (trihexVertexMk sig v)), α (trihexNbr2 sig (trihexVertexMk sig v)),
          α (trihexNbr1 sig (trihexVertexMk sig v)))
        (trihexNbr0 sig (α (trihexVertexMk sig v)), trihexNbr1 sig (α (trihexVertexMk sig v)),
          trihexNbr2 sig (α (trihexVertexMk sig v)))
      rw [trihexNbr0_mk, trihexNbr1_mk, trihexNbr2_mk, hα_mk v,
        trihexNbr0_mk, trihexNbr1_mk, trihexNbr2_mk,
        hα_mk (hexNbr0 v), hα_mk (hexNbr2 v), hα_mk (hexNbr1 v)]
      have hdet_v : ∀ z : HexGridVertex,
          det2Plane (hexVertexPoint (hexNbr1 z) - hexVertexPoint (hexNbr0 z))
            (hexVertexPoint (hexNbr2 z) - hexVertexPoint (hexNbr0 z)) = 3 * Real.sqrt 3 / 2 := by
        intro ⟨⟨u, k⟩, b⟩; cases b <;> simp [det2Plane] <;> ring
      have hdet_φ : det2Plane (hexVertexPoint (φ (hexNbr1 v)) - hexVertexPoint (φ (hexNbr0 v)))
          (hexVertexPoint (φ (hexNbr2 v)) - hexVertexPoint (φ (hexNbr0 v))) =
          -(3 * Real.sqrt 3 / 2) := by
        rw [← hφ (hexNbr1 v), ← hφ (hexNbr0 v), ← hφ (hexNbr2 v),
          det2Plane_reflection_neg hm, hdet_v]
      have hadj : ∀ i : Fin 3, hexGridGraph.Adj (φ v) (φ (hexNbr i v)) := fun i =>
        φ.map_rel_iff.mpr (by
          rw [hexGridGraph_adj_iff]
          fin_cases i <;> rcases v with ⟨⟨u, k⟩, b⟩ <;> cases b <;> simp)
      have hne : ∀ i j : Fin 3, i ≠ j → φ (hexNbr i v) ≠ φ (hexNbr j v) := fun i j hij h => by
        have := φ.injective h
        fin_cases i <;> fin_cases j <;> simp at hij <;> rcases v with ⟨⟨u, k⟩, b⟩ <;>
          cases b <;> simp at this <;> omega
      have hsqrt : 0 < Real.sqrt 3 := by positivity
      rcases hexGridGraph_adj_nbr_cases _ _ (hadj 0) with h0 | h0 | h0 <;>
        rcases hexGridGraph_adj_nbr_cases _ _ (hadj 1) with h1 | h1 | h1 <;>
        rcases hexGridGraph_adj_nbr_cases _ _ (hadj 2) with h2 | h2 | h2
      all_goals simp only [hexNbr_zero, hexNbr_one, hexNbr_two] at h0 h1 h2
      all_goals try exact absurd (h0.trans h1.symm) (hne 0 1 (by decide))
      all_goals try exact absurd (h1.trans h2.symm) (hne 1 2 (by decide))
      all_goals try exact absurd (h2.trans h0.symm) (hne 2 0 (by decide))
      · exfalso; rw [h0, h1, h2, hdet_v] at hdet_φ; linarith
      · exact Or.inl (by rw [h0, h2, h1])
      · exact Or.inr (Or.inl (by rw [h0, h2, h1]))
      · exfalso; rw [h0, h1, h2] at hdet_φ; rw [← det2Plane_cyclic, hdet_v] at hdet_φ; linarith
      · exfalso; rw [h0, h1, h2] at hdet_φ
        rw [← det2Plane_cyclic, ← det2Plane_cyclic, hdet_v] at hdet_φ; linarith
      · exact Or.inr (Or.inr (by rw [h0, h2, h1]))
    refine ⟨E, M, α, hdet, hpow, hfix, hα_rev, fun q => Quotient.inductionOn q fun v => ?_⟩
    change M (E.emb (trihexVertexMk sig v) : EuclideanSpace ℝ (Fin 3)) =
      (E.emb (α (trihexVertexMk sig v)) : EuclideanSpace ℝ (Fin 3))
    rw [show α (trihexVertexMk sig v) = trihexVertexMk sig (φ v) from hα_mk v,
      E.emb_eq, E.emb_eq, ← hφ v]
    exact (hequiv (hexVertexPoint v)).symm
  tfae_have 1 → 3 := by
    rintro ⟨_, _, α, _, _, _, hα_rev, _⟩
    obtain ⟨j, w, _, hspec⟩ := lift_orientation_reversing_auto sig α hα_rev
    have hconj : ∀ (r₀ : Plane ≃ᵢ Plane) (w : HexCoord), r₀ 0 = 0 →
        PreservesSpecial sig (r₀.trans (hexTranslate w)) → PreservesSpecial sig r₀ :=
      fun r₀ w hr₀ hsp => by
        obtain ⟨c, hc, heq⟩ := exists_hexCenter_of_image_zero sig (r₀.trans (hexTranslate w)) hsp
        have hwc : w = c := hexCenter_injective (by
          have h0 : (r₀.trans (hexTranslate w)) 0 = hexCenter w := by
            rw [IsometryEquiv.trans_apply, hr₀, hexTranslate_apply, zero_add]
          rwa [h0, eq_comm] at heq)
        have hcancel : (⇑((r₀.trans (hexTranslate w)).trans (hexTranslate (-w.1, -w.2))) :
            Plane → Plane) = ⇑r₀ := by
          ext x i; fin_cases i <;> simp [IsometryEquiv.trans_apply, hexTranslate_apply]; ring
        change r₀ '' _ = _; rw [← hcancel]
        change (⇑(hexTranslate (-w.1, -w.2)) ∘ ⇑(r₀.trans (hexTranslate w))) '' _ = _
        rw [Set.image_comp, hsp, show (-w.1, -w.2) = -w from rfl]
        exact hexTranslate_specialLattice_image_eq sig (neg_mem (hwc ▸ hc))
    refine ⟨sig, sigEquiv_refl sig, ?_⟩; fin_cases j
    · exact mirrorSig_of_axis_image sig _ (Or.inl rfl) (hconj _ (-w.1, -w.2 - 1)
        (by ext i; fin_cases i <;> simp) hspec)
    · exact mirrorSig_of_axis_image sig _ (Or.inr (Or.inl rfl)) (hconj _ (-w.1 - 1, -w.2)
        (by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, IsometryEquiv.trans_apply,
            hexRot120_apply, hexRot60_apply_zero, hexRot60_apply_one,
            hexReflectVertical_apply_zero, hexReflectVertical_apply_one,
            PiLp.zero_apply, mul_zero, add_zero, neg_zero]) hspec)
    · exact mirrorSig_of_axis_image sig _ (Or.inr (Or.inr rfl)) (hconj _ (-w.1, -w.2)
        (by ext i; fin_cases i <;> simp [IsometryEquiv.trans_apply, hexRot120_symm_eq]) hspec)
  tfae_finish

/-- Equivalence-class invariance of `HasThreeFoldRotationalSymmetrySig` under `SigEquiv`. -/
theorem hasThreeFoldRotationalSymmetrySig_invariant {sig₁ sig₂ : Signature}
    (h : SigEquiv sig₁ sig₂) :
    HasThreeFoldRotationalSymmetrySig sig₁ ↔ HasThreeFoldRotationalSymmetrySig sig₂ := by
  have h₁ := (threeFoldRotationalSymmetry_tfae sig₁).out 1 2
  have h₂ := (threeFoldRotationalSymmetry_tfae sig₂).out 1 2
  rw [h₁, h₂, coincidingSig_iff_rot1, coincidingSig_iff_rot1]
  rcases h with rfl | rfl | rfl
  · rfl
  · exact ⟨fun h1 => by rw [h1, h1],
      fun h2 => by have h' := congrArg rot2 h2; rwa [rot2_rot1, rot2_rot1] at h'⟩
  · exact ⟨fun h1 => by rw [rot1_rot2]; have h' := congrArg rot2 h1; rwa [rot2_rot1] at h',
      fun h2 => by rw [rot1_rot2] at h2; have h' := congrArg rot1 h2; rwa [rot1_rot2] at h'⟩

/-- Equivalence-class invariance of `HasMirrorSymmetrySig` under `SigEquiv`. -/
theorem hasMirrorSymmetrySig_invariant {sig₁ sig₂ : Signature} (h : SigEquiv sig₁ sig₂) :
    HasMirrorSymmetrySig sig₁ ↔ HasMirrorSymmetrySig sig₂ := by
  have h₁ := (mirrorSymmetry_tfae sig₁).out 1 2
  have h₂ := (mirrorSymmetry_tfae sig₂).out 1 2
  rw [h₁, h₂]
  exact ⟨fun h1 sig' h2 => h1 sig' (sigEquiv_trans h h2),
    fun h2 sig' h1 => h2 sig' (sigEquiv_trans (sigEquiv_symm h) h1)⟩

/-- A trihex `T : Trihex` has 3-fold rotational symmetry iff any representative signature has
3-fold rotational symmetry. -/
@[expose] def HasThreeFoldRotationalSymmetry (T : Trihex) : Prop :=
  Quotient.lift HasThreeFoldRotationalSymmetrySig
    (fun _ _ h => propext (hasThreeFoldRotationalSymmetrySig_invariant h)) T

/-- A trihex `T : Trihex` has mirror symmetry iff any representative signature has mirror
symmetry. -/
@[expose] def HasMirrorSymmetry (T : Trihex) : Prop := Quotient.lift HasMirrorSymmetrySig
    (fun _ _ h => propext (hasMirrorSymmetrySig_invariant h)) T

/-- Reduction of `HasThreeFoldRotationalSymmetry (trihexOfSig sig)` to
`HasThreeFoldRotationalSymmetrySig sig`. -/
@[simp] theorem hasThreeFoldRotationalSymmetry_trihexOfSig (sig : Signature) :
    HasThreeFoldRotationalSymmetry (trihexOfSig sig) ↔
      HasThreeFoldRotationalSymmetrySig sig := Iff.rfl

/-- Reduction of `HasMirrorSymmetry (trihexOfSig sig)` to `HasMirrorSymmetrySig sig`. -/
@[simp] theorem hasMirrorSymmetry_trihexOfSig (sig : Signature) :
    HasMirrorSymmetry (trihexOfSig sig) ↔ HasMirrorSymmetrySig sig := Iff.rfl

end Papers.arxiv_2501_09170

end

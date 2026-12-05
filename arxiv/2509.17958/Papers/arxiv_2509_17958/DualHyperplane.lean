module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edyta Bartnicka, "Tops of graphs of projective codes", arXiv:2509.17958 (v1),
https://arxiv.org/abs/2509.17958v1. Original paper copyright (c) 2025 Edyta Bartnicka, licensed
under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2509_17958.Defs

/-!
# Dual Hyperplane Parameterizations and Intersection Dimension

This module establishes the dual-vector parameterization of $k$-dimensional full-length
(non-degenerate) and projective subcodes contained in a $(k + 1)$-dimensional linear code
$U \le F^n$, the orthogonal-complement intersection-dimension identity
$\dim_F \langle Y \rangle^\perp = \dim_F \bigcap_{y \in Y} C(y)$, and the cardinality consequences
of $\dim_F \langle Y \rangle \in \{0, 1\}$ and $\dim_F \langle Y \rangle \ge 2, 3$ for the
restricted top $\langle U]_k^\Pi$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_17958.isFullLength_codeHyperplane_iff`,
  `Papers.arxiv_2509_17958.mem_nondegenTopSet_iff_exists_codeHyperplane`,
  `Papers.arxiv_2509_17958.setOf_le_finrank_isFullLength_eq_image`:
  parameterization of $\langle U]_k^c$ by $C(w)$ for $w \in W$.
* `Papers.arxiv_2509_17958.isProjective_codeHyperplane_iff`,
  `Papers.arxiv_2509_17958.mem_projTopSet_iff_exists_codeHyperplane`,
  `Papers.arxiv_2509_17958.setOf_le_finrank_isProjective_eq_image`:
  parameterization of $\langle U]_k^\Pi$ by $C(y)$ for $y \in Y$.
* `Papers.arxiv_2509_17958.biInf_codeHyperplane_eq_map_euclideanDual`,
  `Papers.arxiv_2509_17958.biInf_codeHyperplane_le`,
  `Papers.arxiv_2509_17958.iInf_codeHyperplane_eq_iInf_projTopSet`,
  `Papers.arxiv_2509_17958.finrank_euclideanDual_span_projDualSet`,
  `Papers.arxiv_2509_17958.finrank_biInf_codeHyperplane_add_finrank_span`:
  orthogonal-complement intersection formula and rank-nullity relation.
* `Papers.arxiv_2509_17958.finrank_span_projDualSet_eq_zero_iff`,
  `Papers.arxiv_2509_17958.projTopSet_eq_empty_iff_finrank_span_eq_zero`,
  `Papers.arxiv_2509_17958.finrank_span_projDualSet_eq_one_iff`,
  `Papers.arxiv_2509_17958.two_le_finrank_span_projDualSet_iff`,
  `Papers.arxiv_2509_17958.exists_three_mem_projTopSet_of_three_le_finrank_span`:
  characterizations of $\dim_F \langle Y \rangle = 0, 1$, $\ge 2$, and $\ge 3$.

## Source correspondence

Formalizes Section 3 (lines 100–183, 199–203, and 217) of
`Tops_of_graphs_of_projective_codes.tex` (`arXiv:2509.17958v1`):

* Section 3, sets $W, Y$ and non-degenerate top $\langle U]_k^c$ (lines 100–104):
  `isFullLength_codeHyperplane_iff`, `mem_nondegenTopSet_iff_exists_codeHyperplane`,
  `setOf_le_finrank_isFullLength_eq_image`.
* Lemma 1 (`\label{ukpi}`, lines 105–163): `isProjective_codeHyperplane_iff`,
  `mem_projTopSet_iff_exists_codeHyperplane`, `setOf_le_finrank_isProjective_eq_image`.
* Proposition 1 (`\label{dimCy}`, lines 165–183):
  `biInf_codeHyperplane_eq_map_euclideanDual`, `finrank_euclideanDual_span_projDualSet`,
  `finrank_biInf_codeHyperplane_add_finrank_span`, `iInf_codeHyperplane_eq_iInf_projTopSet`.
* Rank cases in the proofs of Theorem 1 (`\label{liney}`, lines 199–203) and Theorem 2
  (`\label{projective top}`, line 217): `finrank_span_projDualSet_eq_zero_iff`,
  `projTopSet_eq_empty_iff_finrank_span_eq_zero`, `finrank_span_projDualSet_eq_one_iff`,
  `two_le_finrank_span_projDualSet_iff`, `exists_three_mem_projTopSet_of_three_le_finrank_span`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

/-! ### 1. Characterizations of non-degenerate and projective hyperplane subcodes -/

section HyperplaneCharacterizations

variable {F : Type*} [Field F] {n k : ℕ}

/-- When `U` has full length and generator matrix `M`, for any nonzero vector `w`, the subcode
`codeHyperplane M w` has full length if and only if `w ∈ nondegenDualSet M`. -/
theorem isFullLength_codeHyperplane_iff {U : LinearCode F (Fin n)}
    {M : Matrix (Fin (k + 1)) (Fin n) F} {w : Fin (k + 1) → F}
    (hM : U.IsGeneratorMatrix M) (hU_full : U.IsFullLength) (hw : w ≠ 0) :
    (codeHyperplane M w).IsFullLength ↔ w ∈ nondegenDualSet M := by
  have hcols : ∀ j : Fin n, M.col j ≠ 0 := (isFullLength_iff_col_ne_zero hM).mp hU_full
  rw [LinearCode.isFullLength_iff, mem_nondegenDualSet_iff, and_iff_right hw]
  refine forall_congr' fun j ↦ ?_
  have hzero : (∀ c ∈ codeHyperplane M w, c j = 0) ↔ M.col j ∈ Submodule.span F {w} := by
    rw [← Submodule.euclideanDual_euclideanDual (Submodule.span F {w}),
      Submodule.mem_euclideanDual]
    simp only [mem_codeHyperplane_iff, forall_exists_index, and_imp]
    refine ⟨fun h a ha ↦ ?_, fun h c a ha0 hca ↦ ?_⟩
    · have hm := Submodule.mem_euclideanDual_span.mp ha (Set.mem_singleton w)
      rw [dotProduct_comm] at hm
      simpa [Matrix.vecMul_apply] using h (a ᵥ* M) a hm rfl
    · subst hca
      have hm : a ∈ (Submodule.span F {w}).euclideanDual := Submodule.mem_euclideanDual_span.mpr
        fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, dotProduct_comm]; exact ha0
      simpa [Matrix.vecMul_apply] using h a hm
  have hex_iff : (∃ c ∈ codeHyperplane M w, c j ≠ 0) ↔ ¬ ∀ c ∈ codeHyperplane M w, c j = 0 :=
    ⟨fun ⟨c, hc, hcj⟩ h ↦ hcj (h c hc), fun h ↦ by push Not at h; exact h⟩
  rw [hex_iff]
  refine not_congr (hzero.trans ?_)
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := fun h0 ↦ hcols j (by simpa [h0] using hb.symm)
    exact ⟨b⁻¹, by rw [← hb, inv_smul_smul₀ hb0]⟩
  · rintro ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hw (by simp [h0])
    exact ⟨a⁻¹, inv_smul_smul₀ ha0 (M.col j)⟩

/-- For a $(k + 1)$-dimensional non-degenerate code `U ∈ nondegenCodes F n (k + 1)` with generator
matrix `M`, a $k$-dimensional subspace `K` belongs to `nondegenTopSet F n k U.submodule` if and
only if `K.submodule = codeHyperplane M w` for some `w ∈ nondegenDualSet M`. -/
theorem mem_nondegenTopSet_iff_exists_codeHyperplane
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ nondegenCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M)
    {K : Grassmannian F k (Fin n → F)} :
    K ∈ nondegenTopSet F n k U.submodule ↔
      ∃ w ∈ nondegenDualSet M, K.submodule = codeHyperplane M w := by
  have hU_full : IsFullLength U.submodule := mem_nondegenCodes_iff.mp hU
  rw [mem_nondegenTopSet_iff, mem_nondegenCodes_iff]
  constructor
  · rintro ⟨hKU, hK_full⟩
    obtain ⟨w, hw0, hw_eq⟩ :=
      exists_ne_zero_codeHyperplane_eq U.finrank_submodule hM hKU K.finrank_submodule
    exact ⟨w, (isFullLength_codeHyperplane_iff hM hU_full hw0).mp (hw_eq.symm ▸ hK_full),
      hw_eq.symm⟩
  · rintro ⟨w, hw, hw_eq⟩
    refine ⟨hw_eq ▸ (codeHyperplane_le_generatedBy M w).trans_eq
      ((isGeneratorMatrix_def U.submodule M).mp hM), ?_⟩
    rw [hw_eq]
    exact (isFullLength_codeHyperplane_iff hM hU_full (ne_zero_of_mem_nondegenDualSet hw)).mpr hw

/-- For a $(k + 1)$-dimensional full-length linear code `U` with generator matrix `M`, the set of
$k$-dimensional full-length subcodes of `U` equals the image of `nondegenDualSet M` under
`codeHyperplane M`. -/
theorem setOf_le_finrank_isFullLength_eq_image {U : LinearCode F (Fin n)}
    (hU_dim : Module.finrank F U = k + 1) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : U.IsGeneratorMatrix M) (hU_full : U.IsFullLength) :
    {C : LinearCode F (Fin n) | C ≤ U ∧ Module.finrank F C = k ∧ C.IsFullLength} =
      codeHyperplane M '' nondegenDualSet M := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact hU_dim)
  ext C
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hCU, hC_dim, hC_full⟩
    obtain ⟨w, hw0, hw_eq⟩ := exists_ne_zero_codeHyperplane_eq hU_dim hM hCU hC_dim
    exact ⟨w, (isFullLength_codeHyperplane_iff hM hU_full hw0).mp (hw_eq.symm ▸ hC_full), hw_eq⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(codeHyperplane_le_generatedBy M w).trans_eq ((isGeneratorMatrix_def U M).mp hM),
      finrank_codeHyperplane hli (ne_zero_of_mem_nondegenDualSet hw),
      (isFullLength_codeHyperplane_iff hM hU_full (ne_zero_of_mem_nondegenDualSet hw)).mpr hw⟩

/-- When `U` is projective with generator matrix `M`, for any nonzero vector `w`, the hyperplane
subcode `codeHyperplane M w` is projective if and only if `w ∈ projDualSet M`. -/
theorem isProjective_codeHyperplane_iff {U : LinearCode F (Fin n)}
    {M : Matrix (Fin (k + 1)) (Fin n) F} {w : Fin (k + 1) → F}
    (hM : U.IsGeneratorMatrix M) (hU_proj : U.IsProjective) (hw : w ≠ 0) :
    (codeHyperplane M w).IsProjective ↔ w ∈ projDualSet M := by
  have ⟨_, hcols_nprop⟩ := (isProjective_iff_col_ne_zero hM).mp hU_proj
  rw [LinearCode.isProjective_iff, isFullLength_codeHyperplane_iff hM hU_proj.isFullLength hw,
    mem_projDualSet_iff]
  refine and_congr_right fun hw_nondeg ↦ ?_
  obtain ⟨_, hw_nocol⟩ := mem_nondegenDualSet_iff.mp hw_nondeg
  have hprop_iff (i j : Fin n) (c : F) :
      (∀ x ∈ codeHyperplane M w, x i = c * x j) ↔
        M.col i - c • M.col j ∈ Submodule.span F {w} := by
    rw [← Submodule.euclideanDual_euclideanDual (Submodule.span F {w}),
      Submodule.mem_euclideanDual]
    simp only [mem_codeHyperplane_iff, forall_exists_index, and_imp]
    refine ⟨fun h a ha ↦ ?_, fun h x a ha0 hax ↦ ?_⟩
    · have hm := Submodule.mem_euclideanDual_span.mp ha (Set.mem_singleton w)
      rw [dotProduct_comm] at hm
      have hcij := h (a ᵥ* M) a hm rfl
      rw [Matrix.vecMul_apply, Matrix.vecMul_apply] at hcij
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hcij, sub_self]
    · subst hax
      have hm : a ∈ (Submodule.span F {w}).euclideanDual := Submodule.mem_euclideanDual_span.mpr
        fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, dotProduct_comm]; exact ha0
      have h0 := h a hm
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h0
      simpa only [Matrix.vecMul_apply] using h0
  refine ⟨fun h i j a b ha hb hw_eq ↦ ?_, fun h i j hij ⟨c, hc⟩ ↦ ?_⟩
  · have hne : i ≠ j := by rintro rfl; exact hw_nocol i ⟨a + b, by rw [add_smul, ← hw_eq]⟩
    refine h i j hne ⟨-a⁻¹ * b, (hprop_iff i j (-a⁻¹ * b)).mpr
      (Submodule.mem_span_singleton.mpr ⟨a⁻¹, ?_⟩)⟩
    calc a⁻¹ • w = a⁻¹ • (a • M.col i + b • M.col j) := by rw [hw_eq]
      _ = M.col i + (a⁻¹ * b) • M.col j := by rw [smul_add, inv_smul_smul₀ ha, smul_smul]
      _ = M.col i - (-a⁻¹ * b) • M.col j := by rw [neg_mul, neg_smul, sub_neg_eq_add]
  · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp ((hprop_iff i j c).mp hc)
    have hd0 : d ≠ 0 := fun h0 ↦
      hcols_nprop i j hij c (sub_eq_zero.mp (by simpa [h0] using hd.symm))
    have hc0 : c ≠ 0 := fun h0 ↦ hw_nocol i ⟨d⁻¹, by
      calc w = d⁻¹ • (d • w) := by rw [inv_smul_smul₀ hd0]
        _ = d⁻¹ • M.col i := by simpa [h0] using congr_arg (d⁻¹ • ·) hd⟩
    refine h i j d⁻¹ (-(d⁻¹ * c)) (inv_ne_zero hd0)
      (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hd0) hc0)) ?_
    calc w = d⁻¹ • (d • w) := by rw [inv_smul_smul₀ hd0]
      _ = d⁻¹ • (M.col i - c • M.col j) := by rw [hd]
      _ = d⁻¹ • M.col i + (-(d⁻¹ * c)) • M.col j := by
          rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]

/-- For a $(k + 1)$-dimensional projective code `U ∈ projCodes F n (k + 1)` with generator matrix
`M`, a $k$-dimensional subspace `K` belongs to `projTopSet F n k U.submodule` if and only if
`K.submodule = codeHyperplane M y` for some `y ∈ projDualSet M`. -/
theorem mem_projTopSet_iff_exists_codeHyperplane
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ projCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M)
    {K : Grassmannian F k (Fin n → F)} :
    K ∈ projTopSet F n k U.submodule ↔
      ∃ y ∈ projDualSet M, K.submodule = codeHyperplane M y := by
  have hU_proj : IsProjective U.submodule := mem_projCodes_iff.mp hU
  rw [mem_projTopSet_iff, mem_projCodes_iff]
  constructor
  · rintro ⟨hKU, hK_proj⟩
    obtain ⟨y, hy0, hy_eq⟩ :=
      exists_ne_zero_codeHyperplane_eq U.finrank_submodule hM hKU K.finrank_submodule
    exact ⟨y, (isProjective_codeHyperplane_iff hM hU_proj hy0).mp (hy_eq.symm ▸ hK_proj),
      hy_eq.symm⟩
  · rintro ⟨y, hy, hy_eq⟩
    refine ⟨hy_eq ▸ (codeHyperplane_le_generatedBy M y).trans_eq
      ((isGeneratorMatrix_def U.submodule M).mp hM), ?_⟩
    rw [hy_eq]
    exact (isProjective_codeHyperplane_iff hM hU_proj (ne_zero_of_mem_projDualSet hy)).mpr hy

/-- For a $(k + 1)$-dimensional projective code `U` with generator matrix `M`, the set of
$k$-dimensional projective subcodes of `U` equals the image of `projDualSet M` under
`codeHyperplane M`. -/
theorem setOf_le_finrank_isProjective_eq_image {U : LinearCode F (Fin n)}
    (hU_dim : Module.finrank F U = k + 1) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : U.IsGeneratorMatrix M) (hU_proj : U.IsProjective) :
    {C : LinearCode F (Fin n) | C ≤ U ∧ Module.finrank F C = k ∧ C.IsProjective} =
      codeHyperplane M '' projDualSet M := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact hU_dim)
  ext C
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hCU, hC_dim, hC_proj⟩
    obtain ⟨y, hy0, hy_eq⟩ := exists_ne_zero_codeHyperplane_eq hU_dim hM hCU hC_dim
    exact ⟨y, (isProjective_codeHyperplane_iff hM hU_proj hy0).mp (hy_eq.symm ▸ hC_proj), hy_eq⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(codeHyperplane_le_generatedBy M y).trans_eq ((isGeneratorMatrix_def U M).mp hM),
      finrank_codeHyperplane hli (ne_zero_of_mem_projDualSet hy),
      (isProjective_codeHyperplane_iff hM hU_proj (ne_zero_of_mem_projDualSet hy)).mpr hy⟩

end HyperplaneCharacterizations

/-! ### 2. Intersection dimension and rank consequences -/

section IntersectionDimension

variable {F : Type*} [Field F] {n k : ℕ}

private lemma vecMulLinear_injective_of_li {ρ ι : Type*} [Fintype ρ]
    {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    Function.Injective G.vecMulLinear := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum] at ha
  exact funext (Fintype.linearIndependent_iff.mp hli a ha)

/-- When `projDualSet M` is nonempty and `M` generates a $(k + 1)$-dimensional code `U`, the
intersection of `codeHyperplane M y` over all `y ∈ projDualSet M` equals the image under
`M.vecMulLinear` of the Euclidean dual of `Submodule.span F (projDualSet M)`. -/
theorem biInf_codeHyperplane_eq_map_euclideanDual {U : LinearCode F (Fin n)}
    (hU_dim : Module.finrank F U = k + 1) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : U.IsGeneratorMatrix M) (hY : (projDualSet M).Nonempty) :
    (⨅ y ∈ projDualSet M, codeHyperplane M y) =
      Submodule.map M.vecMulLinear (Submodule.span F (projDualSet M)).euclideanDual := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact hU_dim)
  have hinj := vecMulLinear_injective_of_li hli
  obtain ⟨y₀, hy₀⟩ := hY
  ext x
  simp only [Submodule.mem_iInf, mem_codeHyperplane_iff, Submodule.mem_map,
    Submodule.mem_euclideanDual_span, Matrix.vecMulLinear_apply]
  constructor
  · intro hx
    obtain ⟨a, _, rfl⟩ := hx y₀ hy₀
    refine ⟨a, fun y hy ↦ ?_, rfl⟩
    obtain ⟨a', ha'y, ha'eq⟩ := hx y hy
    have ha_eq : a' = a := hinj (by simpa only [Matrix.vecMulLinear_apply] using ha'eq)
    rwa [dotProduct_comm, ← ha_eq]
  · rintro ⟨a, ha, rfl⟩ y hy
    exact ⟨a, by rw [dotProduct_comm]; exact ha hy, rfl⟩

/-- When `projDualSet M` is nonempty and `M` generates `U`, the intersection of
`codeHyperplane M y` over `y ∈ projDualSet M` is contained in `U`. -/
theorem biInf_codeHyperplane_le {U : LinearCode F (Fin n)}
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : U.IsGeneratorMatrix M)
    (hY : (projDualSet M).Nonempty) :
    (⨅ y ∈ projDualSet M, codeHyperplane M y) ≤ U := by
  obtain ⟨y₀, hy₀⟩ := hY
  exact (biInf_le (fun y ↦ codeHyperplane M y) hy₀).trans
    ((codeHyperplane_le_generatedBy M y₀).trans_eq ((isGeneratorMatrix_def U M).mp hM))

/-- For a $(k + 1)$-dimensional projective code `U ∈ projCodes F n (k + 1)` with generator matrix
`M`, the intersection of `codeHyperplane M y` over `y ∈ projDualSet M` coincides with the
intersection of all subspaces in `projTopSet F n k U.submodule`. -/
theorem iInf_codeHyperplane_eq_iInf_projTopSet
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ projCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M) :
    (⨅ y ∈ projDualSet M, codeHyperplane M y) =
      (⨅ K ∈ projTopSet F n k U.submodule, K.submodule) := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact U.finrank_submodule)
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun K hK ↦ ?_
    obtain ⟨y, hy, hy_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane hU hM).mp hK
    rw [hy_eq]
    exact biInf_le (fun z ↦ codeHyperplane M z) hy
  · refine le_iInf₂ fun y hy ↦ ?_
    let K : Grassmannian F k (Fin n → F) :=
      ⟨codeHyperplane M y, inferInstance,
        finrank_codeHyperplane hli (ne_zero_of_mem_projDualSet hy)⟩
    have hK : K ∈ projTopSet F n k U.submodule :=
      (mem_projTopSet_iff_exists_codeHyperplane hU hM).mpr ⟨y, hy, rfl⟩
    exact biInf_le (fun W : Grassmannian F k (Fin n → F) ↦ W.submodule) hK

/-- When `projDualSet M` is nonempty and `M` generates a $(k + 1)$-dimensional code `U`, the
Euclidean dual of `Submodule.span F (projDualSet M)` in $F^{k + 1}$ has the same dimension as the
intersection $\bigcap_{y \in Y} C(y)$ of the hyperplane subcodes `codeHyperplane M y`. -/
theorem finrank_euclideanDual_span_projDualSet {U : LinearCode F (Fin n)}
    (hU_dim : Module.finrank F U = k + 1) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : U.IsGeneratorMatrix M) (hY : (projDualSet M).Nonempty) :
    Module.finrank F (Submodule.span F (projDualSet M)).euclideanDual =
      Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact hU_dim)
  have hinj := vecMulLinear_injective_of_li hli
  rw [biInf_codeHyperplane_eq_map_euclideanDual hU_dim hM hY]
  exact ((Submodule.span F (projDualSet M)).euclideanDual.equivMapOfInjective
    M.vecMulLinear hinj).finrank_eq

/-- When `projDualSet M` is nonempty and `M` generates a $(k + 1)$-dimensional code `U`, the
dimensions of $\bigcap_{y \in Y} C(y)$ and $\langle Y \rangle$ sum to $k + 1$. -/
theorem finrank_biInf_codeHyperplane_add_finrank_span {U : LinearCode F (Fin n)}
    (hU_dim : Module.finrank F U = k + 1) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : U.IsGeneratorMatrix M) (hY : (projDualSet M).Nonempty) :
    Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) +
      Module.finrank F (Submodule.span F (projDualSet M)) = k + 1 := by
  rw [← finrank_euclideanDual_span_projDualSet hU_dim hM hY, add_comm]
  simpa only [Fintype.card_fin] using
    Submodule.finrank_add_finrank_euclideanDual (Submodule.span F (projDualSet M))

/-- The span of `projDualSet M` has dimension $0$ if and only if `projDualSet M` is empty. -/
theorem finrank_span_projDualSet_eq_zero_iff {M : Matrix (Fin (k + 1)) (Fin n) F} :
    Module.finrank F (Submodule.span F (projDualSet M)) = 0 ↔ projDualSet M = ∅ := by
  rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  exact ⟨fun h ↦ Set.eq_empty_of_forall_notMem fun y hy ↦ ne_zero_of_mem_projDualSet hy (h y hy),
    fun h y hy ↦ False.elim (by simp [h] at hy)⟩

/-- For a $(k + 1)$-dimensional projective code `U ∈ projCodes F n (k + 1)` with generator matrix
`M`, the restricted top `projTopSet F n k U.submodule` is empty if and only if
$\dim_F \langle Y \rangle = 0$. -/
theorem projTopSet_eq_empty_iff_finrank_span_eq_zero
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ projCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M) :
    projTopSet F n k U.submodule = ∅ ↔
      Module.finrank F (Submodule.span F (projDualSet M)) = 0 := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact U.finrank_submodule)
  rw [finrank_span_projDualSet_eq_zero_iff]
  refine ⟨fun hemp ↦ Set.eq_empty_of_forall_notMem fun y hy ↦ ?_,
    fun hemp ↦ Set.eq_empty_of_forall_notMem fun K hK ↦ ?_⟩
  · let K : Grassmannian F k (Fin n → F) :=
      ⟨codeHyperplane M y, inferInstance,
        finrank_codeHyperplane hli (ne_zero_of_mem_projDualSet hy)⟩
    have hK : K ∈ projTopSet F n k U.submodule :=
      (mem_projTopSet_iff_exists_codeHyperplane hU hM).mpr ⟨y, hy, rfl⟩
    rwa [hemp] at hK
  · obtain ⟨y, hy, _⟩ := (mem_projTopSet_iff_exists_codeHyperplane hU hM).mp hK
    rwa [hemp] at hy

/-- For a $(k + 1)$-dimensional projective code `U ∈ projCodes F n (k + 1)` with generator matrix
`M`, the span of `projDualSet M` has dimension $1$ if and only if `projTopSet F n k U.submodule`
contains a unique element. -/
theorem finrank_span_projDualSet_eq_one_iff
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ projCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M) :
    Module.finrank F (Submodule.span F (projDualSet M)) = 1 ↔
      ∃! K : Grassmannian F k (Fin n → F), K ∈ projTopSet F n k U.submodule := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact U.finrank_submodule)
  constructor
  · intro h1
    have hne : (projDualSet M).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have h0 := finrank_span_projDualSet_eq_zero_iff.mpr hemp; omega
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀0 : y₀ ≠ 0 := ne_zero_of_mem_projDualSet hy₀
    have hspan_eq : Submodule.span F {y₀} = Submodule.span F (projDualSet M) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.singleton_subset_iff.mpr hy₀))
        ((finrank_span_singleton hy₀0).trans h1.symm)
    let K₀ : Grassmannian F k (Fin n → F) :=
      ⟨codeHyperplane M y₀, inferInstance, finrank_codeHyperplane hli hy₀0⟩
    refine ⟨K₀, (mem_projTopSet_iff_exists_codeHyperplane hU hM).mpr ⟨y₀, hy₀, rfl⟩,
      fun K hK ↦ ?_⟩
    obtain ⟨y, hy, hy_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane hU hM).mp hK
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ Submodule.subset_span hy)
    have hc0 : c ≠ 0 := fun h0 ↦ ne_zero_of_mem_projDualSet hy (by simp [h0])
    exact Grassmannian.ext (hy_eq.trans (codeHyperplane_smul M y₀ hc0))
  · rintro ⟨K₀, hK₀, huniq⟩
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane hU hM).mp hK₀
    have hy₀0 : y₀ ≠ 0 := ne_zero_of_mem_projDualSet hy₀
    have hspan_eq : Submodule.span F (projDualSet M) = Submodule.span F {y₀} := by
      refine le_antisymm (Submodule.span_le.mpr fun y hy ↦ ?_)
        (Submodule.span_mono (Set.singleton_subset_iff.mpr hy₀))
      have hy0 : y ≠ 0 := ne_zero_of_mem_projDualSet hy
      let K : Grassmannian F k (Fin n → F) :=
        ⟨codeHyperplane M y, inferInstance, finrank_codeHyperplane hli hy0⟩
      have hKK₀ : K = K₀ :=
        huniq K ((mem_projTopSet_iff_exists_codeHyperplane hU hM).mpr ⟨y, hy, rfl⟩)
      obtain ⟨c, _, rfl⟩ := (codeHyperplane_eq_codeHyperplane_iff hli hy0 hy₀0).mp
        ((congr_arg Grassmannian.submodule hKK₀).trans hy₀_eq)
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    rw [hspan_eq, finrank_span_singleton hy₀0]

/-- For a $(k + 1)$-dimensional projective code `U ∈ projCodes F n (k + 1)` with generator matrix
`M`, the span of `projDualSet M` has dimension at least $2$ if and only if
`projTopSet F n k U.submodule` contains at least two distinct elements. -/
theorem two_le_finrank_span_projDualSet_iff
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ projCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M) :
    2 ≤ Module.finrank F (Submodule.span F (projDualSet M)) ↔
      ∃ K₁ K₂ : Grassmannian F k (Fin n → F),
        K₁ ≠ K₂ ∧ K₁ ∈ projTopSet F n k U.submodule ∧ K₂ ∈ projTopSet F n k U.submodule := by
  have h2 : 2 ≤ Module.finrank F (Submodule.span F (projDualSet M)) ↔
      Module.finrank F (Submodule.span F (projDualSet M)) ≠ 0 ∧
        Module.finrank F (Submodule.span F (projDualSet M)) ≠ 1 := by omega
  rw [h2, ne_eq, ← (projTopSet_eq_empty_iff_finrank_span_eq_zero hU hM).not,
    ne_eq, (finrank_span_projDualSet_eq_one_iff hU hM).not]
  refine ⟨fun ⟨hne, hnuniq⟩ ↦ ?_, fun ⟨K₁, K₂, hne12, hK₁, hK₂⟩ ↦
    ⟨Set.nonempty_iff_ne_empty.mp ⟨K₁, hK₁⟩, fun ⟨K₀, _, huniq⟩ ↦
      hne12 ((huniq K₁ hK₁).trans (huniq K₂ hK₂).symm)⟩⟩
  obtain ⟨K₁, hK₁⟩ := Set.nonempty_iff_ne_empty.mpr hne
  by_contra hno; push Not at hno
  refine hnuniq ⟨K₁, hK₁, fun K₂ hK₂ ↦ ?_⟩
  by_contra hne12; exact hno K₁ K₂ (Ne.symm hne12) hK₁ hK₂

/-- When the span of `projDualSet M` has dimension at least $3$ for a $(k + 1)$-dimensional
projective code `U ∈ projCodes F n (k + 1)` with generator matrix `M`, the restricted top
`projTopSet F n k U.submodule` contains at least three pairwise distinct elements. -/
theorem exists_three_mem_projTopSet_of_three_le_finrank_span
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ projCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M)
    (h3 : 3 ≤ Module.finrank F (Submodule.span F (projDualSet M))) :
    ∃ K₁ K₂ K₃ : Grassmannian F k (Fin n → F),
      K₁ ∈ projTopSet F n k U.submodule ∧ K₂ ∈ projTopSet F n k U.submodule ∧
        K₃ ∈ projTopSet F n k U.submodule ∧ K₁ ≠ K₂ ∧ K₁ ≠ K₃ ∧ K₂ ≠ K₃ := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact U.finrank_submodule)
  obtain ⟨K₁, K₂, hne12, hK₁, hK₂⟩ :=
    (two_le_finrank_span_projDualSet_iff hU hM).mp (by omega)
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane hU hM).mp hK₁
  obtain ⟨y₂, hy₂, hy₂_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane hU hM).mp hK₂
  have hy₁0 : y₁ ≠ 0 := ne_zero_of_mem_projDualSet hy₁
  have hy₂0 : y₂ ≠ 0 := ne_zero_of_mem_projDualSet hy₂
  have hnot_sub : ¬ (projDualSet M ⊆ Submodule.span F {y₁, y₂}) := fun hsub ↦ by
    have hle : Module.finrank F (Submodule.span F (projDualSet M)) ≤
        Module.finrank F (Submodule.span F {y₁, y₂}) :=
      Submodule.finrank_mono (Submodule.span_le.mpr hsub)
    have hpair : Submodule.span F ({y₁, y₂} : Set (Fin (k + 1) → F)) =
        Submodule.span F {y₁} ⊔ Submodule.span F {y₂} := Submodule.span_insert y₁ {y₂}
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F {y₁}) (Submodule.span F {y₂})
    rw [← hpair, finrank_span_singleton hy₁0, finrank_span_singleton hy₂0] at hmod
    omega
  obtain ⟨y₃, hy₃, hy₃_not⟩ := Set.not_subset.mp hnot_sub
  have hy₃0 : y₃ ≠ 0 := ne_zero_of_mem_projDualSet hy₃
  let K₃ : Grassmannian F k (Fin n → F) :=
    ⟨codeHyperplane M y₃, inferInstance, finrank_codeHyperplane hli hy₃0⟩
  have hK₃ : K₃ ∈ projTopSet F n k U.submodule :=
    (mem_projTopSet_iff_exists_codeHyperplane hU hM).mpr ⟨y₃, hy₃, rfl⟩
  have hne13 : K₁ ≠ K₃ := fun heq ↦ by
    obtain ⟨c, _, rfl⟩ := (codeHyperplane_eq_codeHyperplane_iff hli hy₃0 hy₁0).mp
      ((congr_arg Grassmannian.submodule heq.symm).trans hy₁_eq)
    exact hy₃_not (Submodule.mem_span_pair.mpr ⟨c, 0, by simp⟩)
  have hne23 : K₂ ≠ K₃ := fun heq ↦ by
    obtain ⟨c, _, rfl⟩ := (codeHyperplane_eq_codeHyperplane_iff hli hy₃0 hy₂0).mp
      ((congr_arg Grassmannian.submodule heq.symm).trans hy₂_eq)
    exact hy₃_not (Submodule.mem_span_pair.mpr ⟨0, c, by simp⟩)
  exact ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hne12, hne13, hne23⟩

end IntersectionDimension

end Papers.arxiv_2509_17958

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank de Hoog, Markus Hegland,
   "Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume
   Sampling", arXiv:2512.15102 (v2), https://arxiv.org/abs/2512.15102. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2512_15102.VolumeSampling

/-!
# Singular Value Error Bounds, Truncated SVD Optimality, and Concrete Instantiation

This module formalizes the concluding singular-value bounds of Section 3.3 and Section 1.4 of
`arXiv:2512.15102v2`, reusing the canonical singular-value and truncated-SVD API from
`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` (`Matrix.truncatedSVD`,
`Matrix.rank_truncatedSVD_le`, `Matrix.frobenius_norm_sub_truncatedSVD_sq`, and
`Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le`):

- Matrix singular values `singularValue M i` (transparently abbreviating
  `M.toEuclideanLin.singularValues i`, zero-indexed in nonincreasing order) and the exact
  identities `compoundMatrix_norm_sq_eq_esymm_singularValues_rows` and
  `compoundMatrix_norm_sq_eq_esymm_singularValues_cols` expressing `‖C_k(M)‖_F^2` as the `k`-th
  elementary symmetric polynomial in the squared singular values.
- Elementary symmetric ratio bound `esymm_succ_le_esymm_mul_tail_sum`
  (`e_{k+1} ≤ e_k * ∑_{i≥k} a_i`).
- Truncated rank-`k` singular value decomposition `truncatedSVD M k` (transparently abbreviating
  `Matrix.truncatedSVD M k`), its rank bound `rank_truncatedSVD_le`, its exact tail Frobenius
  error `frobenius_norm_sq_sub_truncatedSVD`, and the Frobenius-norm Eckart–Young optimality
  theorem `eckart_young_frobenius_sq`, together with `rank_curApprox_le`.
- Expected CUR error bounds in terms of elementary symmetric polynomials of squared singular values
  (`expected_cur_error_le_esymm_singularValues`, `best_rank_k_error_le_esymm_singularValues`) and
  in terms of the tail singular-value spectrum (`expected_cur_error_le_tail_singularValues`,
  `expected_cur_error_le_best_rank_k`, `best_rank_k_error_le_tail_singularValues`), together with a
  concrete non-degenerate oversampled `3 × 2` witness `oversampled_cur_witness`.

## Main declarations

* `Papers.«arxiv-2512.15102».singularValue`
* `Papers.«arxiv-2512.15102».compoundMatrix_norm_sq_eq_esymm_singularValues_rows`
* `Papers.«arxiv-2512.15102».compoundMatrix_norm_sq_eq_esymm_singularValues_cols`
* `Papers.«arxiv-2512.15102».esymm_succ_le_esymm_mul_tail_sum`
* `Papers.«arxiv-2512.15102».truncatedSVD`
* `Papers.«arxiv-2512.15102».eckart_young_frobenius_sq`
* `Papers.«arxiv-2512.15102».expected_cur_error_le_esymm_singularValues`
* `Papers.«arxiv-2512.15102».expected_cur_error_le_tail_singularValues`
* `Papers.«arxiv-2512.15102».expected_cur_error_le_best_rank_k`

## Source correspondence

* Truncated SVD optimality in Frobenius norm (`section1.tex`, Section 1.1, `arXiv:2512.15102v2`):
  `truncatedSVD`, `rank_truncatedSVD_le`, `frobenius_norm_sq_sub_truncatedSVD`,
  `eckart_young_frobenius_sq`.
* Error bounds in terms of elementary symmetric polynomials of singular values (`section3.tex`,
  `prop:singular-value-bounds`, `arXiv:2512.15102v2`):
  `compoundMatrix_norm_sq_eq_esymm_singularValues_rows`,
  `expected_cur_error_le_esymm_singularValues`, `best_rank_k_error_le_esymm_singularValues`.
* Spectral tail and best rank-`k` oversampling error bounds (`section1.tex`, Section 1.4 display,
  and `section3.tex`, Corollary in Section 3.3, `arXiv:2512.15102v2`):
  `esymm_succ_le_esymm_mul_tail_sum`, `expected_cur_error_le_tail_singularValues`,
  `expected_cur_error_le_best_rank_k`, `best_rank_k_error_le_tail_singularValues`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2512_15102

open scoped Matrix Papers.arxiv_2512_15102

public section

section SingularValuesAndCompound

/-- The `i`-th singular value `σ_{i+1}(M)` (zero-indexed, nonincreasing) of a real matrix
`M : Matrix (Fin m) (Fin n) ℝ`, defined as `M.toEuclideanLin.singularValues i`. -/
noncomputable abbrev singularValue {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ :=
  M.toEuclideanLin.singularValues i

theorem singularValue_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    0 ≤ singularValue M i :=
  M.toEuclideanLin.singularValues_nonneg i

theorem singularValue_antitone {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (singularValue M) :=
  M.toEuclideanLin.singularValues_antitone

theorem sq_singularValue_antitone {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (fun i : ℕ ↦ singularValue M i ^ 2) :=
  M.toEuclideanLin.sq_singularValues_antitone

theorem singularValue_eq_zero_of_width_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {i : ℕ}
    (hi : n ≤ i) :
    singularValue M i = 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ i := by
    simpa [finrank_euclideanSpace_fin] using hi
  exact M.toEuclideanLin.singularValues_of_finrank_le hfin

theorem singularValue_eq_zero_of_height_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {i : ℕ}
    (hi : m ≤ i) :
    singularValue M i = 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) ≤ i := by
    simpa [finrank_euclideanSpace_fin] using hi
  exact M.toEuclideanLin.singularValues_of_finrank_le_right hfin

private lemma toEuclideanLin_transpose_mul_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Mᵀ * M).toEuclideanLin =
      LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma multiset_sq_singularValues_eq_gram_eigenvalues {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    let hGH : (Mᵀ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
    ((Finset.range n).val.map (fun i ↦ singularValue M i ^ 2)) =
      (Finset.univ : Finset (Fin n)).val.map hGH.eigenvalues := by
  intro hGH
  let eCard : Fin n ≃o Fin (Fintype.card (Fin n)) := Fin.castOrderIso (Fintype.card_fin n).symm
  let eStd : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let σ : Equiv.Perm (Fin n) := eCard.toEquiv.trans eStd
  let μ : Fin n → ℝ := fun j ↦ hGH.eigenvalues (σ j)
  have hμ_eq : ∀ j : Fin n, μ j = hGH.eigenvalues₀ (eCard j) := by
    intro j
    simp [μ, σ, eStd, Matrix.IsHermitian.eigenvalues]
  have hμ_anti : Antitone μ := by
    intro a b hab
    rw [hμ_eq a, hμ_eq b]
    exact hGH.eigenvalues₀_antitone (eCard.monotone hab)
  let eB : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hGH.eigenvectorBasis.reindex σ.symm
  have heig : ∀ j : Fin n,
      (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (eB j) = (μ j) • eB j := by
    intro j
    rw [← toEuclideanLin_transpose_mul_self M]
    have hb : eB j = hGH.eigenvectorBasis (σ j) := by
      simp [eB]
    rw [hb]
    ext a
    have hm := congrFun (hGH.mulVec_eigenvectorBasis (σ j)) a
    simpa [Matrix.toLpLin_apply, μ] using hm
  have hsq : ∀ j : Fin n, singularValue M j.1 ^ 2 = μ j := by
    intro j
    exact M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis eB hμ_anti heig j
  have hrange : ((Finset.range n).val.map (fun i ↦ singularValue M i ^ 2)) =
      (Finset.univ : Finset (Fin n)).val.map (fun j : Fin n ↦ singularValue M j.1 ^ 2) := by
    have hfinset : (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ =
        Finset.range n := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_range]
      exact ⟨by rintro ⟨a, rfl⟩; exact a.isLt, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    have hmap : (Finset.univ : Finset (Fin n)).val.map Fin.val = (Finset.range n).val :=
      congrArg Finset.val hfinset
    rw [← hmap, Multiset.map_map]
    rfl
  rw [hrange]
  have hfun : (fun j : Fin n ↦ singularValue M j.1 ^ 2) = hGH.eigenvalues ∘ σ := by
    funext j
    exact hsq j
  rw [hfun, ← Multiset.map_map]
  congr 1
  have himg : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin n)) := by
    ext x
    simp
  exact congrArg Finset.val himg

private lemma esymm_range_eq_of_forall_ge_zero (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hz : ∀ i, a ≤ i → f i = 0) (k : ℕ) :
    ((Finset.range b).val.map f).esymm k = ((Finset.range a).val.map f).esymm k := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro S hS
    exact Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hS).1.trans (Finset.range_mono hab),
        (Finset.mem_powersetCard.mp hS).2⟩
  · intro S hSb hSnot
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSb).2
    have hnot_sub : ¬(S ⊆ Finset.range a) := fun hsub ↦
      hSnot (Finset.mem_powersetCard.mpr ⟨hsub, hScard⟩)
    obtain ⟨i, hiS, hia⟩ := Finset.not_subset.mp hnot_sub
    have hge : a ≤ i := Nat.le_of_not_lt fun hlt ↦ hia (Finset.mem_range.mpr hlt)
    exact Finset.prod_eq_zero hiS (hz i hge)

/-- Squared Frobenius norm of `compoundMatrix M k` equals the `k`-th elementary symmetric
polynomial `e_k(σ_1^2, …, σ_n^2)` in the squared singular values indexed up to `n`. -/
theorem compoundMatrix_norm_sq_eq_esymm_singularValues_cols {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖compoundMatrix M k‖ ^ 2 =
      ((Finset.range n).val.map (fun i ↦ singularValue M i ^ 2)).esymm k := by
  by_cases hkn : k ≤ n
  · rw [compoundMatrix_norm_sq_eq_esymm_gram_eigenvalues M hkn,
      ← multiset_sq_singularValues_eq_gram_eigenvalues M]
  · have hempty : ((Finset.univ : Finset (Fin n)).powersetCard k) = ∅ := by
      refine Finset.powersetCard_eq_empty.mpr ?_
      simpa using Nat.lt_of_not_ge hkn
    rw [frobenius_norm_sq_compoundMatrix]
    simp_rw [hempty, Finset.sum_empty, Finset.sum_const_zero]
    symm
    rw [Finset.esymm_map_val]
    have hempty2 : (Finset.range n).powersetCard k = ∅ := by
      refine Finset.powersetCard_eq_empty.mpr ?_
      simpa using Nat.lt_of_not_ge hkn
    simp [hempty2]

/-- Squared Frobenius norm of `compoundMatrix M k` equals the `k`-th elementary symmetric
polynomial `e_k(σ_1^2, …, σ_m^2)` in the squared singular values indexed up to `m`. -/
theorem compoundMatrix_norm_sq_eq_esymm_singularValues_rows {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖compoundMatrix M k‖ ^ 2 =
      ((Finset.range m).val.map (fun i ↦ singularValue M i ^ 2)).esymm k := by
  rw [compoundMatrix_norm_sq_eq_esymm_singularValues_cols M k]
  have hz_min : ∀ i, min m n ≤ i → singularValue M i ^ 2 = 0 := by
    intro i hi
    rcases min_cases m n with ⟨hmn, _⟩ | ⟨hnm, _⟩
    · rw [hmn] at hi
      rw [singularValue_eq_zero_of_height_le M hi, sq, mul_zero]
    · rw [hnm] at hi
      rw [singularValue_eq_zero_of_width_le M hi, sq, mul_zero]
  rw [esymm_range_eq_of_forall_ge_zero _ (min_le_right m n) hz_min k,
    ← esymm_range_eq_of_forall_ge_zero _ (min_le_left m n) hz_min k]

/-- Elementary symmetric polynomial tail inequality: for any nonnegative sequence `a : ℕ → ℝ`,
`e_{k+1}(a_0, …, a_{n-1}) ≤ e_k(a_0, …, a_{n-1}) * ∑_{i=k}^{n-1} a_i`. -/
theorem esymm_succ_le_esymm_mul_tail_sum {n k : ℕ} (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ((Finset.range n).val.map a).esymm (k + 1) ≤
      ((Finset.range n).val.map a).esymm k * ∑ i ∈ Finset.Ico k n, a i := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let Dom := ((Finset.range n).powersetCard (k + 1)).attach
  let Cod := (Finset.range n).powersetCard k ×ˢ Finset.Ico k n
  have hdom_eq : (∑ S ∈ (Finset.range n).powersetCard (k + 1), ∏ j ∈ S, a j) =
      ∑ S ∈ Dom, ∏ j ∈ S.1, a j :=
    (Finset.sum_attach ((Finset.range n).powersetCard (k + 1)) (fun S ↦ ∏ j ∈ S, a j)).symm
  rw [hdom_eq]
  let φ : {S // S ∈ (Finset.range n).powersetCard (k + 1)} → Finset ℕ × ℕ :=
    fun S ↦
      let hne : S.1.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp S.2).2]
        omega)
      (S.1.erase (S.1.max' hne), S.1.max' hne)
  have hφ_mem : ∀ S ∈ Dom, φ S ∈ Cod := by
    intro S _
    have hS_sub : S.1 ⊆ Finset.range n := (Finset.mem_powersetCard.mp S.2).1
    have hS_card : S.1.card = k + 1 := (Finset.mem_powersetCard.mp S.2).2
    have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
    set mx := S.1.max' hne
    have hmx_mem : mx ∈ S.1 := Finset.max'_mem S.1 hne
    have hmx_lt : mx < n := Finset.mem_range.mp (hS_sub hmx_mem)
    have hsub_mx : S.1 ⊆ Finset.range (mx + 1) := by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S.1 x hx))
    have hcard_le : k + 1 ≤ mx + 1 := by
      have h := Finset.card_le_card hsub_mx
      simpa [hS_card] using h
    dsimp only [φ]
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
      Finset.mem_Ico.mpr ⟨by omega, hmx_lt⟩⟩
    · exact (Finset.erase_subset mx S.1).trans hS_sub
    · rw [Finset.card_erase_of_mem hmx_mem, hS_card]
      omega
  have hφ_inj : Set.InjOn φ (Dom : Set _) := by
    intro S₁ _ S₂ _ heq
    have hne₁ : S₁.1.Nonempty := Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp S₁.2).2]; omega)
    have hne₂ : S₂.1.Nonempty := Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp S₂.2).2]; omega)
    have herase : S₁.1.erase (S₁.1.max' hne₁) = S₂.1.erase (S₂.1.max' hne₂) :=
      (Prod.mk.inj heq).1
    have hmax : S₁.1.max' hne₁ = S₂.1.max' hne₂ := (Prod.mk.inj heq).2
    apply Subtype.ext
    rw [← Finset.insert_erase (Finset.max'_mem S₁.1 hne₁),
      ← Finset.insert_erase (Finset.max'_mem S₂.1 hne₂), herase, hmax]
  have himg_eq : (∑ S ∈ Dom, ∏ j ∈ S.1, a j) =
      ∑ p ∈ Dom.image φ, (∏ j ∈ p.1, a j) * a p.2 := by
    rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hne : S.1.Nonempty := Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp S.2).2]; omega)
    have hprod := Finset.mul_prod_erase S.1 a (Finset.max'_mem S.1 hne)
    dsimp only [φ]
    linarith
  rw [himg_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ ha j) (ha p.2))
  intro p hp
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp
  exact hφ_mem S hS

end SingularValuesAndCompound

section TruncatedSVDAndEckartYoung

/-- Truncated rank-`k` singular value decomposition `M_k` of `M : Matrix (Fin m) (Fin n) ℝ`,
keeping the top `k` singular triplets of `M.toEuclideanLin`, transparently abbreviating
`Matrix.truncatedSVD M k`. -/
noncomputable abbrev truncatedSVD {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.truncatedSVD M k

/-- The truncated SVD `truncatedSVD M k` has matrix rank at most `k`. -/
theorem rank_truncatedSVD_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (truncatedSVD M k).rank ≤ k :=
  Matrix.rank_truncatedSVD_le M k

/-- Exact Frobenius error of `truncatedSVD M k`:
`‖M - truncatedSVD M k‖ ^ 2 = ∑_{i ∈ Ico k n} singularValue M i ^ 2`. -/
theorem frobenius_norm_sq_sub_truncatedSVD {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖M - truncatedSVD M k‖ ^ 2 = ∑ i ∈ Finset.Ico k n, singularValue M i ^ 2 := by
  rw [show truncatedSVD M k = M.truncatedSVD k from rfl,
    Matrix.frobenius_norm_sub_truncatedSVD_sq M k]
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj _
    have hkj : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    have hjn : (j : ℕ) < n := by
      have hjmin : (j : ℕ) < min n m := by
        simpa only [Fintype.card_fin] using j.isLt
      exact lt_of_lt_of_le hjmin (min_le_left n m)
    exact Finset.mem_Ico.mpr ⟨hkj, hjn⟩
  · intro _ _ _ _ _ _ h
    exact Fin.ext h
  · intro i hi hne
    have hki : k ≤ i := (Finset.mem_Ico.mp hi).1
    have hin : i < n := (Finset.mem_Ico.mp hi).2
    have him : i < m := by
      refine lt_of_not_ge fun hmi ↦ hne ?_
      rw [singularValue_eq_zero_of_height_le M hmi, sq, mul_zero]
    have himin : i < min (Fintype.card (Fin n)) (Fintype.card (Fin m)) := by
      rw [Fintype.card_fin n, Fintype.card_fin m]
      exact lt_min hin him
    exact ⟨⟨i, himin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, hne, rfl⟩
  · intro _ _ _
    rfl

/-- **Eckart–Young theorem in Frobenius norm**: for every `M : Matrix (Fin m) (Fin n) ℝ` and every
matrix `B : Matrix (Fin m) (Fin n) ℝ` with `B.rank ≤ k`,
`‖M - truncatedSVD M k‖ ^ 2 ≤ ‖M - B‖ ^ 2`. -/
theorem eckart_young_frobenius_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hB : B.rank ≤ k) :
    ‖M - truncatedSVD M k‖ ^ 2 ≤ ‖M - B‖ ^ 2 := by
  calc
    ‖M - truncatedSVD M k‖ ^ 2
      = ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ k ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin M).singularValues j) ^ 2 :=
        Matrix.frobenius_norm_sub_truncatedSVD_sq M k
    _ ≤ ‖M - B‖ ^ 2 :=
        Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le M hB

/-- Any CUR approximation `curApprox M I J` has rank at most `J.card`. -/
theorem rank_curApprox_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (curApprox M I J).rank ≤ J.card := by
  let C := M.submatrix id (Subtype.val : J → Fin n)
  let W := pseudoInverse (curBlockA M I J) * M.submatrix (Subtype.val : I → Fin m) id
  have hassoc : (curApprox M I J).mulVecLin = C.mulVecLin.comp W.mulVecLin := by
    rw [curApprox_def, Matrix.mul_assoc, Matrix.mulVecLin_mul]
  change Module.finrank ℝ (LinearMap.range (curApprox M I J).mulVecLin) ≤ J.card
  rw [hassoc]
  calc
    Module.finrank ℝ (LinearMap.range (C.mulVecLin.comp W.mulVecLin))
      ≤ Module.finrank ℝ (LinearMap.range C.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ ≤ Module.finrank ℝ (J → ℝ) := LinearMap.finrank_range_le C.mulVecLin
    _ = Fintype.card J := Module.finrank_pi ℝ
    _ = J.card := Fintype.card_coe J

end TruncatedSVDAndEckartYoung

section GlobalSingularValueBounds

/-- **Expected CUR error bound in terms of singular values** (`section3.tex`,
`prop:singular-value-bounds`): for `M : Matrix (Fin m) (Fin n) ℝ` with `k ≤ r ≤ m`, `k < m`,
and `k ≤ M.rank`,
`𝔼[‖curApprox M I J - M‖_F^2] ≤ oversamplingFactor m r k *
(e_{k+1}(σ_1^2, …, σ_m^2) / e_k(σ_1^2, …, σ_m^2))`. -/
theorem expected_cur_error_le_esymm_singularValues {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) (hrank : k ≤ M.rank) :
    volumeSamplingExpectation M r k (fun I J ↦ ‖curApprox M I J - M‖ ^ 2) ≤
      oversamplingFactor m r k *
        (((Finset.range m).val.map (fun i ↦ singularValue M i ^ 2)).esymm (k + 1) /
          ((Finset.range m).val.map (fun i ↦ singularValue M i ^ 2)).esymm k) := by
  rw [← compoundMatrix_norm_sq_eq_esymm_singularValues_rows M (k + 1),
    ← compoundMatrix_norm_sq_eq_esymm_singularValues_rows M k]
  exact expected_cur_frobenius_error_le M hkr hrm hkm hrank

/-- Companion `M - M_k` inequality for `prop:singular-value-bounds` (`section3.tex`,
line 464): under `k ≤ r < min m n` and `k ≤ M.rank`,
`‖M - truncatedSVD M k‖_F^2 ≤ oversamplingFactor m r k *
(e_{k+1}(σ_1^2, …, σ_m^2) / e_k(σ_1^2, …, σ_m^2))`. -/
theorem best_rank_k_error_le_esymm_singularValues {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrmin : r < min m n) (hrank : k ≤ M.rank) :
    ‖M - truncatedSVD M k‖ ^ 2 ≤
      oversamplingFactor m r k *
        (((Finset.range m).val.map (fun i ↦ singularValue M i ^ 2)).esymm (k + 1) /
          ((Finset.range m).val.map (fun i ↦ singularValue M i ^ 2)).esymm k) := by
  have hrm : r ≤ m := le_of_lt (lt_of_lt_of_le hrmin (min_le_left m n))
  have hkm : k < m := lt_of_le_of_lt hkr (lt_of_lt_of_le hrmin (min_le_left m n))
  have hsum1 := (sum_volumeSamplingProb_eq_one M hkr hrm hrank).2
  have hexp_ge : ‖M - truncatedSVD M k‖ ^ 2 ≤
      volumeSamplingExpectation M r k (fun I J ↦ ‖curApprox M I J - M‖ ^ 2) := by
    have hlhs : ‖M - truncatedSVD M k‖ ^ 2 =
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            volumeSamplingProb M r k I J * ‖M - truncatedSVD M k‖ ^ 2 := by
      simp_rw [← Finset.sum_mul]
      rw [hsum1, one_mul]
    rw [hlhs, volumeSamplingExpectation_def]
    refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun J hJ ↦ ?_
    have hJk : (curApprox M I J).rank ≤ k := by
      calc
        (curApprox M I J).rank ≤ J.card := rank_curApprox_le M I J
        _ = k := (Finset.mem_powersetCard.mp hJ).2
    have hey := eckart_young_frobenius_sq M k (curApprox M I J) hJk
    have hsymm_norm : ‖M - curApprox M I J‖ ^ 2 = ‖curApprox M I J - M‖ ^ 2 := by
      rw [norm_sub_rev]
    rw [hsymm_norm] at hey
    exact mul_le_mul_of_nonneg_left hey (volumeSamplingProb_nonneg M r k I J)
  exact le_trans hexp_ge (expected_cur_error_le_esymm_singularValues M hkr hrm hkm hrank)

/-- **Expected CUR error bound in terms of tail singular values** (`section1.tex`, Section 1.4, and
`section3.tex`, Corollary in Section 3.3): for `M : Matrix (Fin m) (Fin n) ℝ` with `k ≤ r ≤ m`,
`k < m`, and `k ≤ M.rank`,
`𝔼[‖curApprox M I J - M‖_F^2] ≤ oversamplingFactor m r k * ∑_{i ∈ Ico k n} σ_{i+1}(M)^2`. -/
theorem expected_cur_error_le_tail_singularValues {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) (hrank : k ≤ M.rank) :
    volumeSamplingExpectation M r k (fun I J ↦ ‖curApprox M I J - M‖ ^ 2) ≤
      oversamplingFactor m r k * ∑ i ∈ Finset.Ico k n, singularValue M i ^ 2 := by
  have h1 := expected_cur_frobenius_error_le M hkr hrm hkm hrank
  have hcomp_pos : 0 < ‖compoundMatrix M k‖ ^ 2 :=
    (compoundMatrix_norm_sq_pos_iff_le_rank M).mpr hrank
  have hesymm := esymm_succ_le_esymm_mul_tail_sum (n := n) (k := k)
    (fun i ↦ singularValue M i ^ 2) (fun _ ↦ sq_nonneg _)
  rw [← compoundMatrix_norm_sq_eq_esymm_singularValues_cols M (k + 1),
    ← compoundMatrix_norm_sq_eq_esymm_singularValues_cols M k] at hesymm
  have hdiv : ‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2 ≤
      ∑ i ∈ Finset.Ico k n, singularValue M i ^ 2 := by
    rw [div_le_iff₀ hcomp_pos, mul_comm]
    exact hesymm
  have hfac_nn : 0 ≤ oversamplingFactor m r k := by
    have hge := one_add_le_oversamplingFactor hkr hrm hkm
    linarith [show (0 : ℝ) ≤ k by positivity]
  exact le_trans h1 (mul_le_mul_of_nonneg_left hdiv hfac_nn)

/-- **Expected CUR error relative to optimal rank-`k` approximation**: under `k ≤ r ≤ m`, `k < m`,
and `k ≤ M.rank`,
`𝔼[‖curApprox M I J - M‖_F^2] ≤ oversamplingFactor m r k * ‖M - truncatedSVD M k‖_F^2`. -/
theorem expected_cur_error_le_best_rank_k {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) (hrank : k ≤ M.rank) :
    volumeSamplingExpectation M r k (fun I J ↦ ‖curApprox M I J - M‖ ^ 2) ≤
      oversamplingFactor m r k * ‖M - truncatedSVD M k‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_truncatedSVD]
  exact expected_cur_error_le_tail_singularValues M hkr hrm hkm hrank

/-- Companion `M - M_k` tail inequality (`section3.tex`, line 481): for `k ≤ r ≤ m` and `k < m`,
`‖M - truncatedSVD M k‖_F^2 ≤ oversamplingFactor m r k * ∑_{i ∈ Ico k n} σ_{i+1}(M)^2`. -/
theorem best_rank_k_error_le_tail_singularValues {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) :
    ‖M - truncatedSVD M k‖ ^ 2 ≤
      oversamplingFactor m r k * ∑ i ∈ Finset.Ico k n, singularValue M i ^ 2 := by
  rw [frobenius_norm_sq_sub_truncatedSVD]
  have h1 : (1 : ℝ) ≤ oversamplingFactor m r k := by
    have h := one_add_le_oversamplingFactor hkr hrm hkm
    linarith [show (0 : ℝ) ≤ k by positivity]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico k n, singularValue M i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Concrete non-vacuous oversampled CUR witness (`m = 3, n = 2, r = 2, k = 1`): on the full-rank
`3 × 2` matrix `M₀` with diagonal entries `1, 2` and third row `0`, volume sampling is strictly
normalized (`ζ > 0`), the oversampling factor equals `(1/2) * 4 + (1/2) * 2 = 3`, and the expected
squared Frobenius CUR error is bounded by `3` times the best rank-`1` error. -/
theorem oversampled_cur_witness :
    ∃ M₀ : Matrix (Fin 3) (Fin 2) ℝ,
      1 ≤ M₀.rank ∧
      0 < volumeSamplingNorm M₀ 2 1 ∧
      oversamplingFactor 3 2 1 = 3 ∧
      volumeSamplingExpectation M₀ 2 1 (fun I J ↦ ‖curApprox M₀ I J - M₀‖ ^ 2) ≤
        3 * ‖M₀ - truncatedSVD M₀ 1‖ ^ 2 := by
  let M₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then ((j.1 : ℝ) + 1) else 0
  have hinj : Function.Injective M₀.mulVecLin := by
    intro u v huv
    ext j
    fin_cases j <;> dsimp only
    · have h0 := congrFun huv 0
      simpa [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun huv 1
      have h1' : (2 : ℝ) * u 1 = (2 : ℝ) * v 1 := by
        simpa [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
      change u 1 = v 1
      linarith
  have hrank : 1 ≤ M₀.rank := by
    have hdet_pos := det_transpose_mul_self_pos_of_injective hinj
    have hcomp_pos : 0 < ‖compoundMatrix M₀ 2‖ ^ 2 := by
      have h2 := gramDet_eq_compoundMatrix_norm_sq M₀
      rw [← h2, gramDet_def]
      exact hdet_pos
    have hr2 : 2 ≤ M₀.rank := (compoundMatrix_norm_sq_pos_iff_le_rank M₀).mp hcomp_pos
    omega
  have hζ_pos : 0 < volumeSamplingNorm M₀ 2 1 :=
    (sum_volumeSamplingProb_eq_one M₀ (by omega) (by omega) hrank).1
  have hfac : oversamplingFactor 3 2 1 = 3 := by
    rw [oversamplingFactor_def]
    norm_num
  have hbound := expected_cur_error_le_best_rank_k M₀ (r := 2) (k := 1)
    (by omega) (by omega) (by omega) hrank
  rw [hfac] at hbound
  exact ⟨M₀, hrank, hζ_pos, hfac, hbound⟩

end GlobalSingularValueBounds

end

end Papers.arxiv_2512_15102

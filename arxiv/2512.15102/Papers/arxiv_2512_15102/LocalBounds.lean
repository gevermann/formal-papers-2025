module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank de Hoog, Markus Hegland,
   "Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume
   Sampling", arXiv:2512.15102, https://arxiv.org/abs/2512.15102. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Vieta
public import Papers.arxiv_2512_15102.BorderedGramian

/-!
# Deterministic Local CUR Error Bounds

This module formalizes Section 2.3 of `arXiv:2512.15102`, establishing deterministic eigenvalue and
Frobenius-norm bounds for local `(r + 1) × (k + 1)` CUR approximations selected via an average
squared-volume criterion:

- Master symmetric-minor identity `sum_principalMinors_eq_esymm_eigenvalues` linking the sum of
  all `k × k` principal minors of a real symmetric matrix `G` to the `k`-th elementary symmetric
  polynomial of its eigenvalues, together with `rank_transpose_mul_self` and positivity criteria
  for compound norms.
- Smallest eigenvalue `minEigenvalue` of a nonempty symmetric matrix and the positive-definite
  principal-minor ratio bound `det_div_principalMinor_le_mul_minEigenvalue`.
- Rectangular Gram determinant multiplicity identity `sum_gramDet_submatrix_succAbove` and the
  rectangular determinant ratio bound `gramDet_div_submatrix_le_mul_minEigenvalue`.
- Existence of submatrices meeting the average-volume threshold `exists_averaging_submatrix` and
  the deterministic local CUR Frobenius error bound `local_cur_frobenius_error_le`, together with
  the symmetric positive-definite specialization `spd_local_cur_frobenius_error_le`.

## Main declarations

* `Papers.«arxiv-2512.15102».sum_principalMinors_eq_esymm_eigenvalues`
* `Papers.«arxiv-2512.15102».rank_transpose_mul_self`
* `Papers.«arxiv-2512.15102».minEigenvalue`
* `Papers.«arxiv-2512.15102».det_div_principalMinor_le_mul_minEigenvalue`
* `Papers.«arxiv-2512.15102».sum_gramDet_submatrix_succAbove`
* `Papers.«arxiv-2512.15102».gramDet_div_submatrix_le_mul_minEigenvalue`
* `Papers.«arxiv-2512.15102».exists_averaging_submatrix`
* `Papers.«arxiv-2512.15102».local_cur_frobenius_error_le`
* `Papers.«arxiv-2512.15102».spd_local_cur_frobenius_error_le`

## Source correspondence

* Positive-definite principal-minor eigenvalue bound (`section2.tex`, `prop:eig-bound-square`,
  `eq:eig-bound-square`, `arXiv:2512.15102`): `det_div_principalMinor_le_mul_minEigenvalue`.
* Rectangular Gram determinant bound (`section2.tex`, `prop:rect-bound`, `eq:rect-bound`,
  `arXiv:2512.15102`): `sum_gramDet_submatrix_succAbove`,
  `gramDet_div_submatrix_le_mul_minEigenvalue`.
* Deterministic local CUR Frobenius error bound and SPD remark (`section2.tex`,
  `prop:local-cur-final`, `eq:local-cur-final`, and Additional remark, `arXiv:2512.15102`):
  `exists_averaging_submatrix`, `local_cur_frobenius_error_le`,
  `spd_local_cur_frobenius_error_le`.
-/

namespace Papers.arxiv_2512_15102

open scoped Matrix Papers.arxiv_2512_15102

public section

section PrincipalMinorsAndRank

/-- The sum of all `k × k` principal minors of a real Hermitian (symmetric) `n × n` matrix `G`
equals the `k`-th elementary symmetric polynomial in the eigenvalues of `G`. -/
theorem sum_principalMinors_eq_esymm_eigenvalues {n k : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsHermitian) (hk : k ≤ n) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (G.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det) =
      ((Finset.univ : Finset (Fin n)).val.map hG.eigenvalues).esymm k := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h1 := Matrix.charpoly_coeff_eq_sum_minors G k (by simpa [hcard] using hk)
  rw [hcard] at h1
  have h2 : G.charpoly.coeff (n - k) =
      (-1 : ℝ) ^ k * ((Finset.univ : Finset (Fin n)).val.map hG.eigenvalues).esymm k := by
    rw [hG.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (hG.eigenvalues i))) =
        (((Finset.univ : Finset (Fin n)).val.map hG.eigenvalues).map
          (fun t : ℝ ↦ Polynomial.X - Polynomial.C t)).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    rw [hprod]
    have hmc : Multiset.card ((Finset.univ : Finset (Fin n)).val.map hG.eigenvalues) = n := by
      simp
    have hvieta := Multiset.prod_X_sub_C_coeff
      ((Finset.univ : Finset (Fin n)).val.map hG.eigenvalues) (k := n - k) (by omega)
    have hsub : Multiset.card ((Finset.univ : Finset (Fin n)).val.map hG.eigenvalues) - (n - k) =
        k := by
      omega
    rw [hsub] at hvieta
    exact hvieta
  have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact mul_left_cancel₀ hsign (h1.symm.trans h2)

/-- The rank of `Mᵀ * M` equals the rank of `M` for any real matrix `M`. -/
theorem rank_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    (Mᵀ * M).rank = M.rank := by
  have hker : LinearMap.ker (Mᵀ * M).mulVecLin = LinearMap.ker M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have hdot : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
        calc
          (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv, dotProduct_zero]
      have hsum : ∑ i : m, (M *ᵥ v) i ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hall : ∀ i ∈ (Finset.univ : Finset m), (M *ᵥ v) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsum
      ext i
      exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    · intro hv
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hr1 := LinearMap.finrank_range_add_finrank_ker (Mᵀ * M).mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker] at hr1
  have hrange : Module.finrank ℝ (LinearMap.range (Mᵀ * M).mulVecLin) =
      Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
    omega
  exact hrange

/-- Squared Frobenius norm of `compoundMatrix M k` equals the `k`-th elementary symmetric
polynomial in the eigenvalues of `Mᵀ * M`. -/
theorem compoundMatrix_norm_sq_eq_esymm_gram_eigenvalues {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (hk : k ≤ n) :
    let hH : (Mᵀ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
    ‖compoundMatrix M k‖ ^ 2 =
      ((Finset.univ : Finset (Fin n)).val.map hH.eigenvalues).esymm k := by
  intro hH
  rw [frobenius_norm_sq_compoundMatrix, Finset.sum_comm]
  have hcol : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        gramDet (M.submatrix (Subtype.val : I → Fin m) (Subtype.val : J → Fin n))) =
      ((Mᵀ * M).submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).det := by
    intro J hJ
    have hJk : J.card = k := (Finset.mem_powersetCard.mp hJ).2
    let eJ : Fin k ≃ J := (J.orderIsoOfFin hJk).toEquiv
    have hdetG : ((Mᵀ * M).submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).det =
        gramDet (M.submatrix id (J.orderEmbOfFin hJk)) := by
      have hsub : (Mᵀ * M).submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n) =
          (M.submatrix id (Subtype.val : J → Fin n))ᵀ *
            M.submatrix id (Subtype.val : J → Fin n) := by
        ext j₁ j₂
        simp [Matrix.mul_apply]
      rw [hsub, ← gramDet_def]
      exact (gramDet_submatrix_equiv (M.submatrix id (Subtype.val : J → Fin n))
        (Equiv.refl (Fin m)) eJ).symm
    rw [hdetG, gramDet_eq_sum_row_minors_sq]
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin m)).powersetCard k)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hIk : I.1.card = k := (Finset.mem_powersetCard.mp I.2).2
    have heq := gramDet_submatrix_equiv
      (M.submatrix (Subtype.val : I.1 → Fin m) (Subtype.val : J → Fin n))
      (I.1.orderIsoOfFin hIk).toEquiv eJ
    have hsub2 : (M.submatrix (Subtype.val : I.1 → Fin m) (Subtype.val : J → Fin n)).submatrix
        (I.1.orderIsoOfFin hIk).toEquiv eJ =
        (M.submatrix id (J.orderEmbOfFin hJk)).submatrix (I.1.orderEmbOfFin hIk) id := rfl
    rw [hsub2] at heq
    rw [← heq, gramDet_def, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [Finset.sum_congr rfl hcol]
  exact sum_principalMinors_eq_esymm_eigenvalues (Mᵀ * M) hH hk

/-- For `M : Matrix (Fin m) (Fin n) ℝ`, `‖compoundMatrix M k‖ ^ 2 > 0` holds if and only if
`k ≤ M.rank`. -/
theorem compoundMatrix_norm_sq_pos_iff_le_rank {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    0 < ‖compoundMatrix M k‖ ^ 2 ↔ k ≤ M.rank := by
  by_cases hkn : k ≤ n
  · let hH : (Mᵀ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
    rw [compoundMatrix_norm_sq_eq_esymm_gram_eigenvalues M hkn, Finset.esymm_map_val,
      ← rank_transpose_mul_self M, hH.rank_eq_card_non_zero_eigs]
    have hnonneg : ∀ i : Fin n, 0 ≤ hH.eigenvalues i :=
      Matrix.eigenvalues_conjTranspose_mul_self_nonneg M
    let posSet : Finset (Fin n) := Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0)
    have hcard_pos : Fintype.card {i : Fin n // hH.eigenvalues i ≠ 0} = posSet.card :=
      Fintype.card_of_subtype posSet (fun _ ↦ Finset.mem_filter_univ _)
    rw [hcard_pos]
    constructor
    · intro hsum_pos
      obtain ⟨t, ht_mem, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      have hsub : t ⊆ posSet := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 ↦ ht_ne ?_⟩
        exact Finset.prod_eq_zero hi h0
      have htc : t.card = k := (Finset.mem_powersetCard.mp ht_mem).2
      linarith [Finset.card_le_card hsub]
    · intro hle
      let emb : Fin k ↪ Fin n :=
        (Fin.castLEEmb hle).trans (posSet.orderEmbOfFin rfl).toEmbedding
      let t : Finset (Fin n) := Finset.univ.map emb
      have ht_card : t.card = k := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have ht_sub : t ⊆ posSet := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.orderEmbOfFin_mem posSet rfl (Fin.castLE hle a)
      have ht_mem : t ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht_card⟩
      have ht_pos : 0 < ∏ i ∈ t, hH.eigenvalues i := by
        refine Finset.prod_pos fun i hi ↦ ?_
        have hne : hH.eigenvalues i ≠ 0 := (Finset.mem_filter.mp (ht_sub hi)).2
        exact lt_of_le_of_ne (hnonneg i) hne.symm
      have hall_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          0 ≤ ∏ i ∈ s, hH.eigenvalues i :=
        fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hnonneg i
      exact lt_of_lt_of_le ht_pos (Finset.single_le_sum hall_nonneg ht_mem)
  · have hrank_le : M.rank ≤ n := by
      simpa only [Fintype.card_fin] using Matrix.rank_le_width M
    have hempty : ((Finset.univ : Finset (Fin n)).powersetCard k) = ∅ := by
      refine Finset.powersetCard_eq_empty.mpr ?_
      simpa using Nat.lt_of_not_ge hkn
    rw [frobenius_norm_sq_compoundMatrix]
    simp_rw [hempty, Finset.sum_empty, Finset.sum_const_zero]
    exact ⟨fun h ↦ False.elim (lt_irrefl (0 : ℝ) h), fun h ↦ by omega⟩

end PrincipalMinorsAndRank

section LocalEigenvalueAndCURBounds

/-- Smallest eigenvalue `λ_min(G)` of a real Hermitian `(k + 1) × (k + 1)` matrix `G`. -/
noncomputable def minEigenvalue {k : ℕ} (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hG : G.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hG.eigenvalues

/-- `minEigenvalue G hG` bounds every eigenvalue of `G` from below. -/
theorem minEigenvalue_le {k : ℕ} (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hG : G.IsHermitian) (j : Fin (k + 1)) :
    minEigenvalue G hG ≤ hG.eigenvalues j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- `minEigenvalue G hG` is attained by some eigenvalue of `G`. -/
theorem exists_eigenvalue_eq_minEigenvalue {k : ℕ} (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hG : G.IsHermitian) :
    ∃ j : Fin (k + 1), hG.eigenvalues j = minEigenvalue G hG := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hG.eigenvalues
  exact ⟨j, hj.symm⟩

/-- For positive definite `G`, `minEigenvalue G hG.isHermitian` is strictly positive. -/
theorem minEigenvalue_pos_of_posDef {k : ℕ} {G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hG : G.PosDef) :
    0 < minEigenvalue G hG.isHermitian :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hG.eigenvalues_pos j

private lemma sum_powersetCard_pred_eq_sum_compl {k : ℕ}
    (f : Finset (Fin (k + 1)) → ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin (k + 1))).powersetCard k, f s) =
      ∑ i : Fin (k + 1), f ({i}ᶜ) := by
  symm
  refine Finset.sum_bij
    (fun i _ ↦ {i}ᶜ)
    (fun i _ ↦ by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      omega)
    (fun i₁ _ i₂ _ heq ↦ by
      have h1 : ({i₁} : Finset (Fin (k + 1))) = {i₂} := compl_inj_iff.mp heq
      exact Finset.singleton_injective h1)
    (fun s hs ↦ by
      have hsc : sᶜ.card = 1 := by
        have hk : s.card = k := (Finset.mem_powersetCard.mp hs).2
        have hle : s.card ≤ Fintype.card (Fin (k + 1)) := s.card_le_univ
        rw [Finset.card_compl, Fintype.card_fin, hk]
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsc
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [← hi, compl_compl])
    (fun _ _ ↦ rfl)

private noncomputable def succAboveComplEquiv {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ (↑({i}ᶜ : Finset (Fin (n + 1))) : Type _) where
  toFun j := ⟨i.succAbove j, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (i.succAbove_ne j))⟩
  invFun x := Classical.choose
    (Fin.exists_succAbove_eq (Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2)))
  left_inv j := Fin.succAbove_right_injective
    (Classical.choose_spec
      (Fin.exists_succAbove_eq (i.succAbove_ne j)))
  right_inv x := Subtype.ext
    (Classical.choose_spec
      (Fin.exists_succAbove_eq (Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2))))

@[simp]
private lemma succAboveComplEquiv_coe {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    ((succAboveComplEquiv i j) : Fin (n + 1)) = i.succAbove j :=
  rfl

private lemma sum_principalMinors_succAbove_eq {k : ℕ}
    (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hG : G.PosDef) :
    (∑ i : Fin (k + 1), (G.submatrix i.succAbove i.succAbove).det) =
      G.det * ∑ j : Fin (k + 1), (hG.isHermitian.eigenvalues j)⁻¹ := by
  have hminors : (∑ i : Fin (k + 1), (G.submatrix i.succAbove i.succAbove).det) =
      ∑ s ∈ (Finset.univ : Finset (Fin (k + 1))).powersetCard k,
        (G.submatrix (Subtype.val : s → Fin (k + 1)) (Subtype.val : s → Fin (k + 1))).det := by
    rw [sum_powersetCard_pred_eq_sum_compl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let e := succAboveComplEquiv i
    have hre := Matrix.det_reindex_self e.symm
      (G.submatrix (Subtype.val : ({i}ᶜ : Finset (Fin (k + 1))) → Fin (k + 1))
        (Subtype.val : ({i}ᶜ : Finset (Fin (k + 1))) → Fin (k + 1)))
    have hsub : (G.submatrix (Subtype.val : ({i}ᶜ : Finset (Fin (k + 1))) → Fin (k + 1))
        (Subtype.val : ({i}ᶜ : Finset (Fin (k + 1))) → Fin (k + 1))).submatrix e e =
        G.submatrix i.succAbove i.succAbove := by
      ext a b
      simp [e]
    rw [← hsub]
    exact hre
  rw [hminors, sum_principalMinors_eq_esymm_eigenvalues G hG.isHermitian (by omega),
    Finset.esymm_map_val, sum_powersetCard_pred_eq_sum_compl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have herase : ({i}ᶜ : Finset (Fin (k + 1))) = Finset.univ.erase i := by
    ext x
    simp [eq_comm]
  rw [herase, hG.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hi_pos : 0 < hG.isHermitian.eigenvalues i := hG.eigenvalues_pos i
  have hprod := Finset.mul_prod_erase (Finset.univ : Finset (Fin (k + 1)))
    (fun j ↦ (hG.isHermitian.eigenvalues j : ℝ)) (Finset.mem_univ i)
  calc
    ∏ x ∈ Finset.univ.erase i, hG.isHermitian.eigenvalues x
      = (hG.isHermitian.eigenvalues i *
          ∏ x ∈ Finset.univ.erase i, hG.isHermitian.eigenvalues x) *
          (hG.isHermitian.eigenvalues i)⁻¹ := by
        field_simp [hi_pos.ne']
    _ = (∏ j : Fin (k + 1), (hG.isHermitian.eigenvalues j : ℝ)) *
          (hG.isHermitian.eigenvalues i)⁻¹ := by
        rw [hprod]

/-- **Eigenvalue bound for positive-definite matrices** (`prop:eig-bound-square`): for any
positive-definite `G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ` and any index `iStar` whose principal
`k × k` minor `F_{iStar} = G.submatrix iStar.succAbove iStar.succAbove` is at least the average of
all `(k + 1)` principal `k × k` minors, `det G / det F_{iStar} ≤ (k + 1) * λ_min(G)`. -/
theorem det_div_principalMinor_le_mul_minEigenvalue {k : ℕ}
    (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hG : G.PosDef) (iStar : Fin (k + 1))
    (hi : (1 / (k + 1 : ℝ)) * ∑ i : Fin (k + 1), (G.submatrix i.succAbove i.succAbove).det ≤
      (G.submatrix iStar.succAbove iStar.succAbove).det) :
    G.det / (G.submatrix iStar.succAbove iStar.succAbove).det ≤
      (k + 1 : ℝ) * minEigenvalue G hG.isHermitian := by
  have hsum_eq := sum_principalMinors_succAbove_eq G hG
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_minEigenvalue G hG.isHermitian
  have hmin_pos : 0 < minEigenvalue G hG.isHermitian := minEigenvalue_pos_of_posDef hG
  have hinv_le : (minEigenvalue G hG.isHermitian)⁻¹ ≤
      ∑ j : Fin (k + 1), (hG.isHermitian.eigenvalues j)⁻¹ := by
    rw [← hj₀]
    exact Finset.single_le_sum
      (fun j _ ↦ inv_nonneg.mpr (hG.eigenvalues_pos j).le) (Finset.mem_univ j₀)
  have hGdet_pos : 0 < G.det := hG.det_pos
  have hsum_ge : G.det * (minEigenvalue G hG.isHermitian)⁻¹ ≤
      ∑ i : Fin (k + 1), (G.submatrix i.succAbove i.succAbove).det := by
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hinv_le hGdet_pos.le
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hFi_ge : (1 / (k + 1 : ℝ)) * (G.det * (minEigenvalue G hG.isHermitian)⁻¹) ≤
      (G.submatrix iStar.succAbove iStar.succAbove).det :=
    le_trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) hi
  have hFi_pos : 0 < (G.submatrix iStar.succAbove iStar.succAbove).det :=
    lt_of_lt_of_le (by positivity) hFi_ge
  rw [div_le_iff₀ hFi_pos]
  have hmul := mul_le_mul_of_nonneg_left hFi_ge
    (mul_nonneg hk_pos.le hmin_pos.le)
  have hlhs : ((k + 1 : ℝ) * minEigenvalue G hG.isHermitian) *
      (1 / (k + 1 : ℝ) * (G.det * (minEigenvalue G hG.isHermitian)⁻¹)) = G.det := by
    field_simp [hk_pos.ne', hmin_pos.ne']
  linarith

private lemma orderEmbOfFin_map_succAbove {r m : ℕ} (i₀ : Fin (r + 1)) (J : Finset (Fin r))
    (hJ : J.card = m) (hJ' : (J.map i₀.succAboveEmb).card = m) (j : Fin m) :
    (J.map i₀.succAboveEmb).orderEmbOfFin hJ' j = i₀.succAbove (J.orderEmbOfFin hJ j) := by
  classical
  let f := J.orderEmbOfFin hJ
  let g := (J.map i₀.succAboveEmb).orderEmbOfFin hJ'
  have hmem : ∀ a : Fin m, ∃ b : Fin m, g b = i₀.succAbove (f a) := by
    intro a
    have ha : i₀.succAbove (f a) ∈ (J.map i₀.succAboveEmb : Set (Fin (r + 1))) :=
      Finset.mem_coe.mpr (Finset.mem_map_of_mem i₀.succAboveEmb (Finset.orderEmbOfFin_mem J hJ a))
    have hrange := Finset.range_orderEmbOfFin (J.map i₀.succAboveEmb) hJ'
    have ha' : i₀.succAbove (f a) ∈ Set.range g := by
      rw [hrange]
      exact ha
    exact Set.mem_range.mp ha'
  let idx : Fin m → Fin m := fun a ↦ Classical.choose (hmem a)
  have hspec : ∀ a : Fin m, g (idx a) = i₀.succAbove (f a) :=
    fun a ↦ Classical.choose_spec (hmem a)
  have hstrict : StrictMono idx := by
    intro a₁ a₂ hlt
    have hglt : g (idx a₁) < g (idx a₂) := by
      rw [hspec a₁, hspec a₂]
      exact Fin.succAbove_lt_succAbove_iff.mpr (f.strictMono hlt)
    exact g.strictMono.lt_iff_lt.mp hglt
  have hid : idx = id := by
    funext x
    have hle : x ≤ idx x := hstrict.id_le x
    let revIdx : Fin m → Fin m := fun y ↦ (idx y.rev).rev
    have hrevStrict : StrictMono revIdx :=
      fun a b hab ↦ Fin.rev_lt_rev.mpr (hstrict (Fin.rev_lt_rev.mpr hab))
    have hge : idx x ≤ x := by
      simpa [revIdx, Fin.rev_rev, Fin.le_rev_iff] using hrevStrict.id_le x.rev
    exact le_antisymm hge hle
  have h := hspec j
  rw [hid, id_eq] at h
  exact h

/-- Combinatorial multiplicity identity (`section2.tex`, `prop:rect-bound` proof): for
`X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ` with `k ≤ r`, summing `gramDet` over all `r × k`
one-row/one-column deletions equals `(r + 1 - k)` times the sum of `gramDet` over all `(r + 1) × k`
one-column deletions. -/
theorem sum_gramDet_submatrix_succAbove {r k : ℕ}
    (X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ) (hr : k ≤ r) :
    (∑ i : Fin (r + 1), ∑ j : Fin (k + 1), gramDet (X.submatrix i.succAbove j.succAbove)) =
      (r + 1 - k : ℝ) * ∑ j : Fin (k + 1), gramDet (X.submatrix id j.succAbove) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set Y := X.submatrix id j.succAbove
  let S := ((Finset.univ : Finset (Fin (r + 1))).powersetCard k).attach
  have hrow : ∀ i : Fin (r + 1),
      gramDet (X.submatrix i.succAbove j.succAbove) =
        ∑ I ∈ S.filter (fun I ↦ i ∉ I.1),
          (Y.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2 := by
    intro i
    change gramDet (Y.submatrix i.succAbove id) = _
    rw [gramDet_eq_sum_row_minors_sq (Y.submatrix i.succAbove id)]
    let T := ((Finset.univ : Finset (Fin r)).powersetCard k).attach
    change (∑ J ∈ T, ((Y.submatrix i.succAbove id).submatrix
      (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2) id).det ^ 2) = _
    refine Finset.sum_bij
      (fun J _ ↦ ⟨J.1.map i.succAboveEmb, by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_map, (Finset.mem_powersetCard.mp J.2).2]⟩)
      (fun J _ ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
        intro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
        exact i.succAbove_ne a ha)
      (fun J₁ _ J₂ _ heq ↦ Subtype.ext (Finset.map_inj.mp (Subtype.mk.inj heq)))
      (fun I hI ↦ by
        have hnot : i ∉ I.1 := (Finset.mem_filter.mp hI).2
        let J0 : Finset (Fin r) := Finset.univ.filter (fun a ↦ i.succAbove a ∈ I.1)
        have hmap : J0.map i.succAboveEmb = I.1 := by
          ext x
          simp only [J0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAboveEmb_apply]
          refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
          have hne : x ≠ i := fun h ↦ hnot (h ▸ hx)
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨a, hx, rfl⟩
        have hJ0mem : J0 ∈ (Finset.univ : Finset (Fin r)).powersetCard k := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          have hc := congrArg Finset.card hmap
          rw [Finset.card_map, (Finset.mem_powersetCard.mp I.2).2] at hc
          exact hc
        exact ⟨⟨J0, hJ0mem⟩, Finset.mem_attach _ _, Subtype.ext hmap⟩)
      (fun J _ ↦ by
        have hJc : J.1.card = k := (Finset.mem_powersetCard.mp J.2).2
        have hMc : (J.1.map i.succAboveEmb).card = k := by rw [Finset.card_map, hJc]
        congr 2
        ext a b
        simp [orderEmbOfFin_map_succAbove i J.1 hJc hMc a])
  simp_rw [hrow, Finset.sum_filter]
  rw [Finset.sum_comm, gramDet_eq_sum_row_minors_sq Y]
  change (∑ I ∈ S, ∑ i : Fin (r + 1),
      if i ∉ I.1 then
        (Y.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2
      else 0) =
    (r + 1 - k : ℝ) * ∑ I ∈ S,
      (Y.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det ^ 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcompl : (Finset.univ.filter (fun i : Fin (r + 1) ↦ i ∉ I.1)) = I.1ᶜ := by
    ext i
    simp
  have hcard : (Finset.univ.filter (fun i : Fin (r + 1) ↦ i ∉ I.1)).card = r + 1 - k := by
    rw [hcompl, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp I.2).2]
  rw [hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]

/-- **Rectangular Gram determinant bound** (`prop:rect-bound`): for
`X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ` with `k ≤ r`, if `(iStar, jStar)` achieves at least the
average of `gramDet (X.submatrix i.succAbove j.succAbove)` over all `(r + 1)(k + 1)` index pairs,
then `gramDet X / gramDet (X.submatrix iStar.succAbove jStar.succAbove) ≤
((r + 1)(k + 1) / (r + 1 - k)) * λ_min(Xᵀ * X)`. -/
theorem gramDet_div_submatrix_le_mul_minEigenvalue {r k : ℕ}
    (X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ) (hr : k ≤ r)
    (iStar : Fin (r + 1)) (jStar : Fin (k + 1))
    (havg : (1 / ((r + 1 : ℝ) * (k + 1))) *
        ∑ i : Fin (r + 1), ∑ j : Fin (k + 1), gramDet (X.submatrix i.succAbove j.succAbove) ≤
      gramDet (X.submatrix iStar.succAbove jStar.succAbove)) :
    gramDet X / gramDet (X.submatrix iStar.succAbove jStar.succAbove) ≤
      ((r + 1 : ℝ) * (k + 1) / (r + 1 - k)) *
        minEigenvalue (Xᵀ * X) (Matrix.isHermitian_conjTranspose_mul_self X) := by
  let G := Xᵀ * X
  let hGH : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  by_cases hGPD : G.PosDef
  · have hprin : ∀ j : Fin (k + 1),
        (G.submatrix j.succAbove j.succAbove).det = gramDet (X.submatrix id j.succAbove) := by
      intro j
      rw [gramDet_def]
      rfl
    have hsum_eq := sum_principalMinors_succAbove_eq G hGPD
    simp_rw [hprin] at hsum_eq
    obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_minEigenvalue G hGH
    have hmin_pos : 0 < minEigenvalue G hGH := minEigenvalue_pos_of_posDef hGPD
    have hinv_le : (minEigenvalue G hGH)⁻¹ ≤ ∑ j : Fin (k + 1), (hGH.eigenvalues j)⁻¹ := by
      rw [← hj₀]
      exact Finset.single_le_sum
        (fun j _ ↦ inv_nonneg.mpr (hGPD.eigenvalues_pos j).le) (Finset.mem_univ j₀)
    have hGdet_pos : 0 < G.det := hGPD.det_pos
    have hsumY_ge : G.det * (minEigenvalue G hGH)⁻¹ ≤
        ∑ j : Fin (k + 1), gramDet (X.submatrix id j.succAbove) := by
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left hinv_le hGdet_pos.le
    have hrk_pos : (0 : ℝ) < (r + 1 - k : ℝ) := by
      have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      linarith
    have hr1_pos : (0 : ℝ) < (r + 1 : ℝ) * (k + 1) := by positivity
    have hA_ge : (1 / ((r + 1 : ℝ) * (k + 1))) *
        ((r + 1 - k : ℝ) * (G.det * (minEigenvalue G hGH)⁻¹)) ≤
        gramDet (X.submatrix iStar.succAbove jStar.succAbove) := by
      refine le_trans ?_ havg
      rw [sum_gramDet_submatrix_succAbove X hr]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsumY_ge hrk_pos.le) (by positivity)
    have hA_pos : 0 < gramDet (X.submatrix iStar.succAbove jStar.succAbove) :=
      lt_of_lt_of_le (by positivity) hA_ge
    rw [gramDet_def, div_le_iff₀ hA_pos]
    have hmul := mul_le_mul_of_nonneg_left hA_ge
      (mul_nonneg (div_nonneg hr1_pos.le hrk_pos.le) hmin_pos.le)
    have hlhs : ((r + 1 : ℝ) * (k + 1) / (r + 1 - k) * minEigenvalue G hGH) *
        (1 / ((r + 1 : ℝ) * (k + 1)) * ((r + 1 - k : ℝ) * (G.det * (minEigenvalue G hGH)⁻¹))) =
        G.det := by
      field_simp [hr1_pos.ne', hrk_pos.ne', hmin_pos.ne']
    linarith
  · have hnot_all : ¬∀ j : Fin (k + 1), 0 < hGH.eigenvalues j :=
      fun hall ↦ hGPD (hGH.posDef_iff_eigenvalues_pos.mpr hall)
    push Not at hnot_all
    obtain ⟨j₀, hj₀_le⟩ := hnot_all
    have hj₀_nonneg : 0 ≤ hGH.eigenvalues j₀ :=
      Matrix.eigenvalues_conjTranspose_mul_self_nonneg X j₀
    have hj₀_zero : hGH.eigenvalues j₀ = 0 := le_antisymm hj₀_le hj₀_nonneg
    have hGdet0 : gramDet X = 0 := by
      rw [gramDet_def, hGH.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀_zero])
    have hmin_le : minEigenvalue G hGH ≤ 0 := by
      linarith [minEigenvalue_le G hGH j₀]
    have hmin_nonneg : 0 ≤ minEigenvalue G hGH :=
      (Finset.le_inf'_iff Finset.univ_nonempty hGH.eigenvalues).mpr
        fun j _ ↦ Matrix.eigenvalues_conjTranspose_mul_self_nonneg X j
    have hmin0 : minEigenvalue G hGH = 0 := le_antisymm hmin_le hmin_nonneg
    rw [hGdet0, zero_div, hmin0, mul_zero]

/-- For every `X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ`, there exists at least one index pair
`(iStar, jStar)` whose submatrix `X.submatrix iStar.succAbove jStar.succAbove` has Gram determinant
at least the average over all `(r + 1)(k + 1)` index pairs. -/
theorem exists_averaging_submatrix {r k : ℕ}
    (X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ) :
    ∃ (iStar : Fin (r + 1)) (jStar : Fin (k + 1)),
      (1 / ((r + 1 : ℝ) * (k + 1))) *
          ∑ i : Fin (r + 1), ∑ j : Fin (k + 1), gramDet (X.submatrix i.succAbove j.succAbove) ≤
        gramDet (X.submatrix iStar.succAbove jStar.succAbove) := by
  let avg := (1 / ((r + 1 : ℝ) * (k + 1))) *
    ∑ i : Fin (r + 1), ∑ j : Fin (k + 1), gramDet (X.submatrix i.succAbove j.succAbove)
  have hsum : ∑ p : Fin (r + 1) × Fin (k + 1), avg ≤
      ∑ p : Fin (r + 1) × Fin (k + 1), gramDet (X.submatrix p.1.succAbove p.2.succAbove) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Fintype.sum_prod_type]
    have hr1_pos : (0 : ℝ) < (r + 1 : ℝ) * (k + 1) := by positivity
    simp only [avg, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp [hr1_pos.ne'])
  obtain ⟨⟨iStar, jStar⟩, _, hle⟩ :=
    Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin (r + 1) × Fin (k + 1))) hsum
  exact ⟨iStar, jStar, hle⟩

/-- **Deterministic local CUR Frobenius error bound** (`prop:local-cur-final`): for
`X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ` with `k ≤ r` and `k ≤ X.rank`, let
`X_CUR = curApprox X ({iStar}ᶜ) ({jStar}ᶜ)` be formed from an `r × k` submatrix
`A_{iStar, jStar} = X.submatrix iStar.succAbove jStar.succAbove` satisfying the average-volume
criterion. Then
`‖X_CUR - X‖ ^ 2 ≤ ((r + 1)(k + 1) / (r + 1 - k)) * λ_min(Xᵀ * X)`. -/
theorem local_cur_frobenius_error_le {r k : ℕ}
    (X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ) (hr : k ≤ r) (hrank : k ≤ X.rank)
    (iStar : Fin (r + 1)) (jStar : Fin (k + 1))
    (havg : (1 / ((r + 1 : ℝ) * (k + 1))) *
        ∑ i : Fin (r + 1), ∑ j : Fin (k + 1), gramDet (X.submatrix i.succAbove j.succAbove) ≤
      gramDet (X.submatrix iStar.succAbove jStar.succAbove)) :
    ‖curApprox X ({iStar}ᶜ) ({jStar}ᶜ) - X‖ ^ 2 ≤
      ((r + 1 : ℝ) * (k + 1) / (r + 1 - k)) *
        minEigenvalue (Xᵀ * X) (Matrix.isHermitian_conjTranspose_mul_self X) := by
  have hcomp_pos : 0 < ‖compoundMatrix X k‖ ^ 2 :=
    (compoundMatrix_norm_sq_pos_iff_le_rank X).mpr hrank
  have hsumY_pos : 0 < ∑ j : Fin (k + 1), gramDet (X.submatrix id j.succAbove) := by
    have hEq : ‖compoundMatrix X k‖ ^ 2 =
        ∑ j : Fin (k + 1), gramDet (X.submatrix id j.succAbove) := by
      rw [frobenius_norm_sq_compoundMatrix, Finset.sum_comm, sum_powersetCard_pred_eq_sum_compl]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let eJ := succAboveComplEquiv j
      rw [gramDet_eq_sum_row_minors_sq (X.submatrix id j.succAbove)]
      rw [← Finset.sum_attach ((Finset.univ : Finset (Fin (r + 1))).powersetCard k)]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hIk : I.1.card = k := (Finset.mem_powersetCard.mp I.2).2
      have heq := gramDet_submatrix_equiv
        (X.submatrix (Subtype.val : I.1 → Fin (r + 1))
          (Subtype.val : ({j}ᶜ : Finset (Fin (k + 1))) → Fin (k + 1)))
        (I.1.orderIsoOfFin hIk).toEquiv eJ
      have hsub : (X.submatrix (Subtype.val : I.1 → Fin (r + 1))
          (Subtype.val : ({j}ᶜ : Finset (Fin (k + 1))) → Fin (k + 1))).submatrix
          (I.1.orderIsoOfFin hIk).toEquiv eJ =
          (X.submatrix id j.succAbove).submatrix (I.1.orderEmbOfFin hIk) id := by
        ext a b
        simp [eJ]
      rw [hsub] at heq
      rw [← heq, gramDet_def, Matrix.det_mul, Matrix.det_transpose, sq]
    linarith
  have hrk_pos : (0 : ℝ) < (r + 1 - k : ℝ) := by
    have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hsumA_pos : 0 <
      ∑ i : Fin (r + 1), ∑ j : Fin (k + 1), gramDet (X.submatrix i.succAbove j.succAbove) := by
    rw [sum_gramDet_submatrix_succAbove X hr]
    exact mul_pos hrk_pos hsumY_pos
  have hA_det_pos : 0 < gramDet (X.submatrix iStar.succAbove jStar.succAbove) :=
    lt_of_lt_of_le (mul_pos (by positivity) hsumA_pos) havg
  set A := X.submatrix iStar.succAbove jStar.succAbove
  have hA_inj : Function.Injective A.mulVecLin := by
    refine (posDef_transpose_mul_self_iff A).mp ?_
    have hHerm : (Aᵀ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
    refine hHerm.posDef_iff_eigenvalues_pos.mpr fun j ↦ ?_
    have hnn : 0 ≤ hHerm.eigenvalues j := Matrix.eigenvalues_conjTranspose_mul_self_nonneg A j
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hdet0 : (Aᵀ * A).det = 0 := by
      rw [hHerm.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0.symm])
    rw [← gramDet_def] at hdet0
    linarith
  let I : Finset (Fin (r + 1)) := {iStar}ᶜ
  let J : Finset (Fin (k + 1)) := {jStar}ᶜ
  let eI : Fin r ≃ I := succAboveComplEquiv iStar
  let eJ : Fin k ≃ J := succAboveComplEquiv jStar
  have hA_sub : (curBlockA X I J).submatrix eI eJ = A := by
    ext a b
    simp [A, I, J, eI, eJ]
  have hBlkA_inj : Function.Injective (curBlockA X I J).mulVecLin := by
    intro u v huv
    have h' : A *ᵥ (u ∘ eJ) = A *ᵥ (v ∘ eJ) := by
      ext a
      have hrow := congrFun huv (eI a)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hrow ⊢
      rw [← eJ.sum_comp (fun j ↦ curBlockA X I J (eI a) j * u j),
        ← eJ.sum_comp (fun j ↦ curBlockA X I J (eI a) j * v j)] at hrow
      simpa [← hA_sub] using hrow
    have heq := hA_inj h'
    ext j
    have hj := congrFun heq (eJ.symm j)
    simpa using hj
  have herr := curApprox_frobenius_error_sq X I J hBlkA_inj
  let b : Fin r → ℝ := fun i ↦ X (iStar.succAbove i) jStar
  let c : Fin k → ℝ := fun j ↦ X iStar (jStar.succAbove j)
  let d : ℝ := X iStar jStar
  let u := (1 - A * pseudoInverse A) *ᵥ b
  let γ := d - c ⬝ᵥ (pseudoInverse A *ᵥ b)
  have hpA : pseudoInverse A = (pseudoInverse (curBlockA X I J)).submatrix eJ eI := by
    rw [← hA_sub, pseudoInverse_submatrix_equiv]
  have hComplI : (Iᶜ : Finset (Fin (r + 1))) = {iStar} := compl_compl {iStar}
  have hComplJ : (Jᶜ : Finset (Fin (k + 1))) = {jStar} := compl_compl {jStar}
  let eIc : Unit ≃ (↑Iᶜ : Type _) :=
    { toFun := fun _ ↦ ⟨iStar, by simp [I]⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp (hComplI ▸ hx)).symm }
  let eJc : Unit ≃ (↑Jᶜ : Type _) :=
    { toFun := fun _ ↦ ⟨jStar, by simp [J]⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp (hComplJ ▸ hx)).symm }
  have hB_re : (curBlockB X I J).submatrix eI eJc = Matrix.of (fun i (_ : Unit) ↦ b i) := by
    ext i _
    simp [b, I, J, eI, eJc]
  have hC_re : (curBlockC X I J).submatrix eIc eJ = Matrix.of (fun (_ : Unit) j ↦ c j) := by
    ext _ j
    simp [c, I, J, eIc, eJ]
  have hD_re : (curBlockD X I J).submatrix eIc eJc = Matrix.of (fun (_ _ : Unit) ↦ d) := by
    ext _ _
    simp [d, I, J, eIc, eJc]
  have herrB : ‖(1 - curBlockA X I J * pseudoInverse (curBlockA X I J)) * curBlockB X I J‖ ^ 2 =
      ‖WithLp.toLp 2 u‖ ^ 2 := by
    have hmul_mat : ((1 - curBlockA X I J * pseudoInverse (curBlockA X I J)) *
        curBlockB X I J).submatrix eI eJc =
        ((1 : Matrix (Fin r) (Fin r) ℝ) - A * pseudoInverse A) *
          Matrix.of (fun a (_ : Unit) ↦ b a) := by
      rw [← Matrix.submatrix_mul_equiv _ _ eI eI eJc, hB_re]
      congr 1
      have hsub1 : (1 - curBlockA X I J * pseudoInverse (curBlockA X I J)).submatrix eI eI =
          (1 : Matrix I I ℝ).submatrix eI eI -
            (curBlockA X I J * pseudoInverse (curBlockA X I J)).submatrix eI eI := rfl
      rw [hsub1, Matrix.submatrix_one_equiv, ← Matrix.submatrix_mul_equiv _ _ eI eJ eI,
        hA_sub, hpA]
    rw [frobenius_norm_sq_eq_sum, euclidean_norm_sq_eq_sum, ← eI.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← eJc.sum_comp, Fintype.univ_punit, Finset.sum_singleton]
    congr 1
    have hi := congrFun (congrFun hmul_mat i) ()
    exact hi
  have herrD : ‖curBlockC X I J * pseudoInverse (curBlockA X I J) * curBlockB X I J -
      curBlockD X I J‖ ^ 2 = γ ^ 2 := by
    have hmatD : (curBlockC X I J * pseudoInverse (curBlockA X I J) * curBlockB X I J -
        curBlockD X I J).submatrix eIc eJc =
        Matrix.of (fun (_ : Unit) j ↦ c j) *
          (pseudoInverse A * Matrix.of (fun i (_ : Unit) ↦ b i)) -
          Matrix.of (fun (_ _ : Unit) ↦ d) := by
      have hsubD : (curBlockC X I J * pseudoInverse (curBlockA X I J) * curBlockB X I J -
          curBlockD X I J).submatrix eIc eJc =
          (curBlockC X I J * pseudoInverse (curBlockA X I J) * curBlockB X I J).submatrix eIc eJc -
            (curBlockD X I J).submatrix eIc eJc := rfl
      rw [hsubD, ← Matrix.submatrix_mul_equiv _ _ eIc eI eJc,
        ← Matrix.submatrix_mul_equiv _ _ eIc eJ eI, ← hpA, hC_re, hB_re, hD_re, Matrix.mul_assoc]
    rw [frobenius_norm_sq_eq_sum, ← eIc.sum_comp, Fintype.univ_punit, Finset.sum_singleton,
      ← eJc.sum_comp, Fintype.univ_punit, Finset.sum_singleton]
    have hval : ((curBlockC X I J * pseudoInverse (curBlockA X I J) * curBlockB X I J -
        curBlockD X I J).submatrix eIc eJc) () () = -γ := by
      rw [hmatD]
      simp only [γ, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec]
      ring
    change (((curBlockC X I J * pseudoInverse (curBlockA X I J) * curBlockB X I J -
      curBlockD X I J).submatrix eIc eJc) () ()) ^ 2 = γ ^ 2
    rw [hval, neg_sq]
  have hgram := gramDet_submatrix_succAbove X iStar jStar hA_inj
  have hle_ratio : ‖curApprox X I J - X‖ ^ 2 ≤ gramDet X / gramDet A := by
    rw [herr, herrB, herrD, le_div_iff₀ hA_det_pos, hgram]
    have hleB := gramDet_le_det_add_vecMulVec A c
    nlinarith [sq_nonneg ‖WithLp.toLp 2 u‖]
  exact le_trans hle_ratio (gramDet_div_submatrix_le_mul_minEigenvalue X hr iStar jStar havg)

/-- **Symmetric positive-definite local CUR / Nyström specialization** (`section2.tex`, Additional
remark): when `X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ` is symmetric positive definite, `X` has
full rank `k + 1 ≥ k`, its Gramian equals `X ^ 2`, and for any submatrix `A_{iStar, jStar}` meeting
the average squared-volume criterion,
`‖curApprox X ({iStar}ᶜ) ({jStar}ᶜ) - X‖ ^ 2 ≤ (k + 1) ^ 2 * λ_min(Xᵀ * X)`. -/
theorem spd_local_cur_frobenius_error_le {k : ℕ}
    (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hX : X.PosDef)
    (iStar jStar : Fin (k + 1))
    (havg : (1 / ((k + 1 : ℝ) * (k + 1))) *
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), gramDet (X.submatrix i.succAbove j.succAbove) ≤
      gramDet (X.submatrix iStar.succAbove jStar.succAbove)) :
    Xᵀ * X = X ^ 2 ∧
      ‖curApprox X ({iStar}ᶜ) ({jStar}ᶜ) - X‖ ^ 2 ≤
        (k + 1 : ℝ) ^ 2 *
          minEigenvalue (Xᵀ * X) (Matrix.isHermitian_conjTranspose_mul_self X) := by
  have hsymm : Xᵀ = X := by
    simpa [Matrix.IsHermitian] using hX.isHermitian
  have hsq : Xᵀ * X = X ^ 2 := by
    rw [hsymm, sq]
  have hrank : k ≤ X.rank := by
    rw [hX.isHermitian.rank_eq_card_non_zero_eigs]
    have hcard : Fintype.card {i : Fin (k + 1) // hX.isHermitian.eigenvalues i ≠ 0} = k + 1 := by
      rw [Fintype.card_eq_nat_card,
        Nat.card_congr (Equiv.subtypeUnivEquiv fun i ↦ (hX.eigenvalues_pos i).ne'),
        Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  refine ⟨hsq, ?_⟩
  have hbound := local_cur_frobenius_error_le X (le_refl k) hrank iStar jStar havg
  have hfac : ((k + 1 : ℝ) * (k + 1) / ((k : ℝ) + 1 - k)) = (k + 1 : ℝ) ^ 2 := by
    ring
  rw [hfac] at hbound
  exact hbound

end LocalEigenvalueAndCURBounds

end

end Papers.arxiv_2512_15102

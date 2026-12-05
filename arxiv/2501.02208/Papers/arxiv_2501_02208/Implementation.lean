module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Deng, Tianming Wang, "Robust
   Multi-Dimensional Scaling via Accelerated Alternating Projections", arXiv:2501.02208 (v1),
   https://arxiv.org/abs/2501.02208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02208.Defs
public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Problem Formulation, Procrustes Alignment, and Tangent-Space Implementation

This module formalizes the geometric formulation, Procrustes alignment remark, and efficient
tangent-projection implementation details from Deng–Wang (`arXiv:2501.02208v1`):

1. **Problem formulation** (Section 1.1):
   - `exists_orthogonal_centeredMatrix_eq`: given an orthonormal rank-`r` eigendecomposition
     `X_c X_c^T = U^\star \Lambda^\star (U^\star)^T` with positive eigenvalues, there exists an
     orthogonal matrix `Q^\star \in O(r)` such that `X_c = X^\star Q^\star` for
     `X^\star = U^\star (\Lambda^\star)^{1/2}`.
   - `exists_eigenDecomp_of_rank_eq`: whenever the centered data matrix `X_c` has full column
     rank `r`, `L^\star = X_c X_c^T` is symmetric PSD of rank `r`, satisfies
     `L^\star \mathbf{1} = 0` and `\mathcal{B}(D^\star) = L^\star`, and admits a positive
     rank-`r` eigendecomposition.
2. **Procrustes alignment optimality** (Remark 2):
   - `procrustes_alignment_optimal`: from a compact SVD of `(X^\star)^T X^{k+1}` yielding
     `R^{k+1} = Y^{k+1} (Z^{k+1})^T`, the matrix `(Q^\star)^T R^{k+1}` is orthogonal, satisfies
     `X^\star R^{k+1} = X_c (Q^\star)^T R^{k+1}`, belongs to `Matrix.traceMaximizerSet`, and
     minimizes `‖X^{k+1} - X_c G‖_F` over all `G \in O(r)`.
3. **Appendix A implementation reduction** (`\label{sec:implementation}`):
   - `opB_apply_rowColAvg`, `opB_apply_doubleCentered`: two-step row/column-average computation of
     `\mathcal{B}(Z) = -\frac{1}{2} J Z J`.
   - `lowRankTangentProj_eq_fromCols_fromBlocks` and `exists_orth_compl_qr_tangent_block`: thin-QR
     reduction `(I - U U^T) B U = Q R` expressing `\mathcal{P}_T(B)` as `[U Q] M [U Q]^T`.
   - `psdRankTrunc_conj_isOrthonormalCols_of_eigGap`, `psdRankTrunc_conj_isOrthonormalCols`,
     `psdRankTrunc_conj_isOrthonormalCols_of_pos_gap`, and
     `psdRankTrunc_lowRankTangentProj_eq_block`: reduction of `\mathcal{H}_r^+(\mathcal{P}_T(B))`
     to the `2r \times 2r` eigendecomposition of `M` and the eigenvector update
     `U^{k+1} = [U^k Q] U_{(:,1:r)}`.

## Source correspondence

- `main.tex` (arXiv:2501.02208v1):
  Section 1.1, Remark 2, and Appendix A (`sec:implementation`).
-/

public section

namespace Papers.arxiv_2501_02208

open Matrix

/-! ### 1. Problem Formulation (Section 1.1) -/

section ProblemFormulation

private lemma eq_zero_of_mul_transpose_self_eq_zero {n r : ℕ}
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : A * Aᵀ = 0) : A = 0 := by
  ext i j
  have hii : (A * Aᵀ) i i = 0 := by rw [hA]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hii
  have hsq : ∑ k : Fin r, A i k ^ 2 = 0 := by
    simpa only [sq] using hii
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (A i k)).mp hsq j
    (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hj

/-- If `centeredMatrix X * (centeredMatrix X)ᵀ` has orthonormal rank-`r` eigendecomposition
`Ustar * diagonal lamstar * Ustarᵀ` with `0 < lamstar j`, then setting
`Xstar := Ustar * diagonal (fun j ↦ Real.sqrt (lamstar j))` there exists an orthogonal matrix
`Qstar : Matrix (Fin r) (Fin r) ℝ` (`Qstarᵀ * Qstar = 1`) such that
`centeredMatrix X = Xstar * Qstar`. -/
theorem exists_orthogonal_centeredMatrix_eq {n r : ℕ}
    {X : Matrix (Fin n) (Fin r) ℝ} {Ustar : Matrix (Fin n) (Fin r) ℝ}
    {lamstar : Fin r → ℝ} (hUstar : Ustar.IsOrthonormalCols)
    (hpos : ∀ j, 0 < lamstar j)
    (hL : centeredMatrix X * (centeredMatrix X)ᵀ =
      Ustar * Matrix.diagonal lamstar * Ustarᵀ) :
    ∃ Qstar : Matrix (Fin r) (Fin r) ℝ,
      Qstarᵀ * Qstar = 1 ∧
        centeredMatrix X =
          (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) * Qstar := by
  let Xc := centeredMatrix X
  let Dsqrt : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lamstar j)
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ (Real.sqrt (lamstar j))⁻¹
  let Xstar : Matrix (Fin n) (Fin r) ℝ := Ustar * Dsqrt
  let Xplus : Matrix (Fin r) (Fin n) ℝ := Dinv * Ustarᵀ
  let Qstar : Matrix (Fin r) (Fin r) ℝ := Xplus * Xc
  have hUU : Ustarᵀ * Ustar = 1 := Matrix.isOrthonormalCols_iff.mp hUstar
  have hDinv_mul : Dinv * Matrix.diagonal lamstar * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hsq : Real.sqrt (lamstar i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
      calc (Real.sqrt (lamstar i))⁻¹ * lamstar i * (Real.sqrt (lamstar i))⁻¹
          = (Real.sqrt (lamstar i))⁻¹ *
              (Real.sqrt (lamstar i) * Real.sqrt (lamstar i)) *
              (Real.sqrt (lamstar i))⁻¹ := by rw [Real.mul_self_sqrt (hpos i).le]
        _ = 1 := by field_simp [hsq]
    · rfl
  have hQQ_T : Qstar * Qstarᵀ = 1 := by
    calc Qstar * Qstarᵀ
        = Dinv * Ustarᵀ * (Xc * Xcᵀ) * (Ustar * Dinvᵀ) := by
            simp only [Qstar, Xplus, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_assoc]
      _ = Dinv * (Ustarᵀ * Ustar) * Matrix.diagonal lamstar * (Ustarᵀ * Ustar) * Dinv := by
            rw [Matrix.diagonal_transpose, hL]
            dsimp only [Dinv]
            simp only [Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal lamstar * Dinv := by
            rw [hUU, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hDinv_mul
  have hQorth : Qstarᵀ * Qstar = 1 := mul_eq_one_comm.mp hQQ_T
  have hDsqrt_inv : Dsqrt * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne'
    · rfl
  have hXstarQ : Xstar * Qstar = (Ustar * Ustarᵀ) * Xc := by
    calc Xstar * Qstar
        = Ustar * (Dsqrt * Dinv) * Ustarᵀ * Xc := by
            simp only [Xstar, Qstar, Xplus, Matrix.mul_assoc]
      _ = (Ustar * Ustarᵀ) * Xc := by
            rw [hDsqrt_inv, Matrix.mul_one, Matrix.mul_assoc]
  have hP_mul_L : (Ustar * Ustarᵀ) * (Xc * Xcᵀ) = Xc * Xcᵀ := by
    calc (Ustar * Ustarᵀ) * (Xc * Xcᵀ)
        = Ustar * (Ustarᵀ * Ustar) * Matrix.diagonal lamstar * Ustarᵀ := by
            rw [hL]; simp only [Matrix.mul_assoc]
      _ = Xc * Xcᵀ := by
            rw [hUU, Matrix.mul_one, hL]
  have hL_mul_P : (Xc * Xcᵀ) * (Ustar * Ustarᵀ) = Xc * Xcᵀ := by
    calc (Xc * Xcᵀ) * (Ustar * Ustarᵀ)
        = Ustar * Matrix.diagonal lamstar * (Ustarᵀ * Ustar) * Ustarᵀ := by
            rw [hL]; simp only [Matrix.mul_assoc]
      _ = Xc * Xcᵀ := by
            rw [hUU, Matrix.mul_one, hL]
  have hdiff : (Xc - Xstar * Qstar) * (Xc - Xstar * Qstar)ᵀ = 0 := by
    rw [hXstarQ, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : Xc * (Xcᵀ * (Ustar * Ustarᵀ)) = Xc * Xcᵀ := by
      rw [← Matrix.mul_assoc, hL_mul_P]
    have h2 : Ustar * Ustarᵀ * Xc * Xcᵀ = Xc * Xcᵀ := by
      rw [Matrix.mul_assoc (Ustar * Ustarᵀ), hP_mul_L]
    have h3 : Ustar * Ustarᵀ * Xc * (Xcᵀ * (Ustar * Ustarᵀ)) = Xc * Xcᵀ := by
      rw [Matrix.mul_assoc (Ustar * Ustarᵀ), ← Matrix.mul_assoc Xc, hL_mul_P, hP_mul_L]
    rw [h1, h2, h3]
    abel
  refine ⟨Qstar, hQorth, ?_⟩
  exact (sub_eq_zero.mp (eq_zero_of_mul_transpose_self_eq_zero hdiff))

/-- Whenever `centeredMatrix X` has full column rank `r`, the Gram matrix
`Lstar := centeredMatrix X * (centeredMatrix X)ᵀ` is PSD of rank `r`, satisfies `Lstar *ᵥ 1 = 0`
and `opB (edmFromPoints X) = Lstar`, and admits the canonical rank-`r` positive
eigendecomposition `topEigVecs * diagonal topEigVals * topEigVecsᵀ`. -/
theorem exists_eigenDecomp_of_rank_eq {n r : ℕ} (hrn : r ≤ n)
    {X : Matrix (Fin n) (Fin r) ℝ} (hrank : (centeredMatrix X).rank = r) :
    let Lstar := centeredMatrix X * (centeredMatrix X)ᵀ
    let hsymm : Lstar.IsSymm := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose (centeredMatrix X)).isHermitian.isSymm
    Lstar.PosSemidef ∧
      Lstar.rank = r ∧
      Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
      opB (edmFromPoints X) = Lstar ∧
      (∀ j : Fin r, 0 < topEigVals r hrn hsymm j) ∧
      Lstar =
        topEigVecs r hrn hsymm * Matrix.diagonal (topEigVals r hrn hsymm) *
          (topEigVecs r hrn hsymm)ᵀ := by
  intro Lstar hsymm
  have hpsd : Lstar.PosSemidef := by
    simpa only [Lstar, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (centeredMatrix X)
  have hrk : Lstar.rank = r := by
    rw [show Lstar = centeredMatrix X * (centeredMatrix X)ᵀ from rfl,
      Matrix.rank_self_mul_transpose, hrank]
  have h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i; exact Fin.elim0 i
    · exact centered_gram_mulVec_ones hn X
  have hopB : opB (edmFromPoints X) = Lstar := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.elim _ _
    · rw [edmFromPoints_eq_opA_centered X]
      exact opB_opA_eq_self hn hsymm h1
  have hpos : ∀ j : Fin r, 0 < topEigVals r hrn hsymm j := by
    intro j
    have hnn : 0 ≤ topEigVals r hrn hsymm j := by
      rw [topEigVals_def]
      exact hpsd.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn j))
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    have htail : ∀ i : Fin (Fintype.card (Fin n)), j.1 ≤ (i : ℕ) →
        (Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues₀ i = 0 := by
      intro i hi
      have hle : (Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues₀ i ≤
          topEigVals r hrn hsymm j := by
        rw [topEigVals_def]
        exact (Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues₀_antitone hi
      exact le_antisymm (hle.trans_eq hzero) (hpsd.eigenvalues₀_nonneg i)
    have hlt_rk : Lstar.rank ≤ j.1 :=
      (hpsd.rank_le_iff_eigenvalues₀_eq_zero j.1).mpr htail
    rw [hrk] at hlt_rk
    exact absurd hlt_rk (not_le.mpr j.2)
  have htrunc_eq : psdRankTrunc r Lstar = Lstar := by
    rw [psdRankTrunc_eq_sum r hsymm]
    conv_rhs => rw [isSymm_eq_sum_orderedEigVec hsymm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnn := hpsd.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i)
    by_cases hir : (i : ℕ) < r
    · simp [hir, max_eq_left hnn]
    · have hzero := hpsd.eigenvalues₀_eq_zero_of_rank_le (hrk.le)
        (Fin.cast (Fintype.card_fin n).symm i) (by simpa using not_lt.mp hir)
      simp [hir, hzero]
  have hdecomp : Lstar =
      topEigVecs r hrn hsymm * Matrix.diagonal (topEigVals r hrn hsymm) *
        (topEigVecs r hrn hsymm)ᵀ := by
    conv_lhs => rw [← htrunc_eq]
    exact psdRankTrunc_eq_topEigVecs_mul r hrn hsymm fun j ↦ (hpos j).le
  exact ⟨hpsd, hrk, h1, hopB, hpos, hdecomp⟩

end ProblemFormulation

/-! ### 2. Orthogonal Procrustes Alignment Optimality (Remark 2) -/

section ProcrustesAlignment

/-- Given `Xc = Xstar * Qstar` with `Qstarᵀ * Qstar = 1`, and a compact SVD `svd` of
`Xstarᵀ * Xrec` with `R := svd.U * svd.Vᵀ`, the alignment matrix `Qstarᵀ * R` is orthogonal,
satisfies `Xstar * R = Xc * (Qstarᵀ * R)`, belongs to `Matrix.traceMaximizerSet (Xrecᵀ * Xc)`,
and minimizes the Frobenius error `‖Xrec - Xc * G‖_F` over all `G : Matrix (Fin r) (Fin r) ℝ`
with `Gᵀ * G = 1`. -/
theorem procrustes_alignment_optimal {n r : ℕ}
    {Xc Xstar Xrec : Matrix (Fin n) (Fin r) ℝ} {Qstar : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Qstarᵀ * Qstar = 1) (hXc : Xc = Xstar * Qstar)
    (svd : Matrix.CompactSVD r r r) (hsvd : svd.IsCompactSVD (Xstarᵀ * Xrec)) :
    let R := svd.U * svd.Vᵀ
    (Qstarᵀ * R)ᵀ * (Qstarᵀ * R) = 1 ∧
      Xstar * R = Xc * (Qstarᵀ * R) ∧
      Qstarᵀ * R ∈ Matrix.traceMaximizerSet (Xrecᵀ * Xc) ∧
      (open scoped Matrix.Norms.Frobenius in
        (∀ G : Matrix (Fin r) (Fin r) ℝ, Gᵀ * G = 1 →
          ‖Xrec - Xc * (Qstarᵀ * R)‖ ≤ ‖Xrec - Xc * G‖) ∧
        IsLeast
          ((fun G ↦ ‖Xrec - Xc * G‖) '' {G : Matrix (Fin r) (Fin r) ℝ | Gᵀ * G = 1})
          ‖Xrec - Xc * (Qstarᵀ * R)‖ ∧
        IsLeast
          ((fun G ↦ ‖Xrec - Xc * G‖ ^ 2) '' {G : Matrix (Fin r) (Fin r) ℝ | Gᵀ * G = 1})
          (‖Xrec - Xc * (Qstarᵀ * R)‖ ^ 2)) := by
  intro R
  obtain ⟨hU, hV, hs, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff svd (Xstarᵀ * Xrec)).mp hsvd
  have hQ_comm : Qstar * Qstarᵀ = 1 := mul_eq_one_comm.mp hQ
  have hU_comm : svd.U * svd.Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hQR_orth : (Qstarᵀ * R)ᵀ * (Qstarᵀ * R) = 1 := by
    calc (Qstarᵀ * R)ᵀ * (Qstarᵀ * R)
        = svd.V * (svd.Uᵀ * ((Qstar * Qstarᵀ) * svd.U)) * svd.Vᵀ := by
            simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = svd.V * ((svd.Uᵀ * svd.U) * svd.Vᵀ) := by
            rw [hQ_comm, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = svd.V * svd.Vᵀ := by rw [hU, Matrix.one_mul]
      _ = 1 := mul_eq_one_comm.mp hV
  have hXstarR : Xstar * R = Xc * (Qstarᵀ * R) := by
    rw [hXc, Matrix.mul_assoc, ← Matrix.mul_assoc Qstar Qstarᵀ R, hQ_comm, Matrix.one_mul]
  have hV'_orth : (Qstarᵀ * svd.U)ᵀ * (Qstarᵀ * svd.U) = 1 := by
    calc (Qstarᵀ * svd.U)ᵀ * (Qstarᵀ * svd.U)
        = svd.Uᵀ * (Qstar * Qstarᵀ) * svd.U := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = svd.Uᵀ * svd.U := by rw [hQ_comm, Matrix.mul_one]
      _ = 1 := hU
  have hSVD_tr : Xrecᵀ * Xc = svd.V * Matrix.diagonal svd.s * (Qstarᵀ * svd.U)ᵀ := by
    have hXT : (Xstarᵀ * Xrec)ᵀ = Xrecᵀ * Xstar := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hde : Xrecᵀ * Xstar = svd.V * Matrix.diagonal svd.s * svd.Uᵀ := by
      rw [← hXT, heval, Matrix.CompactSVD.eval_def]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    calc Xrecᵀ * Xc
        = (Xrecᵀ * Xstar) * Qstar := by rw [hXc, Matrix.mul_assoc]
      _ = svd.V * Matrix.diagonal svd.s * (svd.Uᵀ * Qstar) := by
            rw [hde]; simp only [Matrix.mul_assoc]
      _ = svd.V * Matrix.diagonal svd.s * (Qstarᵀ * svd.U)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hmax : Qstarᵀ * R ∈ Matrix.traceMaximizerSet (Xrecᵀ * Xc) := by
    simpa only [R, Matrix.mul_assoc] using
      Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hV hV'_orth hs hSVD_tr
  open scoped Matrix.Norms.Frobenius in
  have hsq_eq : ‖Xrec - Xc * (Qstarᵀ * R)‖ ^ 2 =
      ‖Xrec‖ ^ 2 + ‖Xc‖ ^ 2 - 2 * Matrix.nuclearNorm (Xrecᵀ * Xc) :=
    (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet Xrec Xc hQR_orth).mpr hmax
  open scoped Matrix.Norms.Frobenius in
  have hleast_sq : IsLeast
      ((fun G ↦ ‖Xrec - Xc * G‖ ^ 2) '' {G : Matrix (Fin r) (Fin r) ℝ | Gᵀ * G = 1})
      (‖Xrec - Xc * (Qstarᵀ * R)‖ ^ 2) := by
    rw [hsq_eq]
    exact Matrix.isLeast_frobenius_sub_sq_orthogonal Xrec Xc
  open scoped Matrix.Norms.Frobenius in
  have hleast : IsLeast
      ((fun G ↦ ‖Xrec - Xc * G‖) '' {G : Matrix (Fin r) (Fin r) ℝ | Gᵀ * G = 1})
      ‖Xrec - Xc * (Qstarᵀ * R)‖ := by
    have hrt : ‖Xrec - Xc * (Qstarᵀ * R)‖ =
        Real.sqrt (‖Xrec‖ ^ 2 + ‖Xc‖ ^ 2 - 2 * Matrix.nuclearNorm (Xrecᵀ * Xc)) := by
      rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
    rw [hrt]
    exact Matrix.isLeast_frobenius_sub_orthogonal Xrec Xc
  open scoped Matrix.Norms.Frobenius in
  have hle : ∀ G : Matrix (Fin r) (Fin r) ℝ, Gᵀ * G = 1 →
      ‖Xrec - Xc * (Qstarᵀ * R)‖ ≤ ‖Xrec - Xc * G‖ := fun G hG ↦
    hleast.2 ⟨G, hG, rfl⟩
  exact ⟨hQR_orth, hXstarR, hmax, hle, hleast, hleast_sq⟩

end ProcrustesAlignment

/-! ### 3. Appendix A: Fast Computation of $L^{k+1}$ (`\label{sec:implementation}`) -/

section AppendixAImplementation

/-- Left multiplication by `centeringMatrix n` subtracts the average row from every row. -/
theorem centeringMatrix_mul_apply {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    (centeringMatrix n * Z) i j = Z i j - (1 / (n : ℝ)) * ∑ l : Fin n, Z l j := by
  simpa only [centeredMatrix_def] using centeredMatrix_apply Z i j

/-- Right multiplication by `centeringMatrix n` subtracts the average column from every column. -/
theorem mul_centeringMatrix_apply {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    (Z * centeringMatrix n) i j = Z i j - (1 / (n : ℝ)) * ∑ k : Fin n, Z i k := by
  simp only [Matrix.mul_apply, centeringMatrix_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul]
  ring

/-- Two-step row- and column-averaging formula for `opB Z`. -/
theorem opB_apply_rowColAvg {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (centeringMatrix n * Z) i j = Z i j - (1 / (n : ℝ)) * ∑ l : Fin n, Z l j ∧
      ((centeringMatrix n * Z) * centeringMatrix n) i j =
        (centeringMatrix n * Z) i j - (1 / (n : ℝ)) * ∑ k : Fin n, (centeringMatrix n * Z) i k ∧
      opB Z i j =
        -(1 / 2 : ℝ) *
          ((centeringMatrix n * Z) i j -
            (1 / (n : ℝ)) * ∑ k : Fin n, (centeringMatrix n * Z) i k) := by
  refine ⟨centeringMatrix_mul_apply Z i j, mul_centeringMatrix_apply _ i j, ?_⟩
  rw [opB_def, Matrix.smul_apply, smul_eq_mul, mul_centeringMatrix_apply]

/-- Expanded double-centering entrywise formula for `opB Z`. -/
theorem opB_apply_doubleCentered {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    opB Z i j =
      -(1 / 2 : ℝ) *
        (Z i j - (1 / (n : ℝ)) * ∑ l : Fin n, Z l j - (1 / (n : ℝ)) * ∑ k : Fin n, Z i k +
          (1 / (n : ℝ) ^ 2) * ∑ l : Fin n, ∑ k : Fin n, Z l k) := by
  rw [(opB_apply_rowColAvg Z i j).2.2]
  simp_rw [centeringMatrix_mul_apply Z]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- If `(1 - U * Uᵀ) * A = Q * R` has full column rank `m` and `U.IsOrthonormalCols`, then
`Uᵀ * Q = 0` automatically because `R` is invertible. -/
theorem transpose_mul_eq_zero_of_one_sub_mul_eq {n r m : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {A Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hqr : (1 - U * Uᵀ) * A = Q * R) (hrank : ((1 - U * Uᵀ) * A).rank = m) :
    Uᵀ * Q = 0 := by
  have hQR_rk : (Q * R).rank = m := hqr ▸ hrank
  have hR_rk : R.rank = m :=
    le_antisymm (by simpa [Fintype.card_fin] using R.rank_le_width)
      (hQR_rk.symm.trans_le (Matrix.rank_mul_le_right Q R))
  have hcard : R.rank = Fintype.card (Fin m) := hR_rk.trans (Fintype.card_fin m).symm
  have hunit : IsUnit R :=
    Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hcard)
  have hUQR : (Uᵀ * Q) * R = 0 := by
    calc (Uᵀ * Q) * R = Uᵀ * (Q * R) := Matrix.mul_assoc _ _ _
      _ = Uᵀ * ((1 - U * Uᵀ) * A) := by rw [← hqr]
      _ = (Uᵀ - (Uᵀ * U) * Uᵀ) * A := by
            rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc Uᵀ U]
      _ = 0 := by
            rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self, Matrix.zero_mul]
  rcases hunit with ⟨u, rfl⟩
  calc Uᵀ * Q = (Uᵀ * Q) * ((u : Matrix (Fin m) (Fin m) ℝ) * ↑u⁻¹) := by
          rw [Units.mul_inv, Matrix.mul_one]
    _ = ((Uᵀ * Q) * (u : Matrix (Fin m) (Fin m) ℝ)) * ↑u⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [hUQR, Matrix.zero_mul]

/-- Concatenating two mutually orthogonal matrices with orthonormal columns yields an
orthonormal-column matrix `Matrix.fromCols U Q`. -/
theorem isOrthonormalCols_fromCols {n r₁ r₂ : ℕ}
    {U : Matrix (Fin n) (Fin r₁) ℝ} {Q : Matrix (Fin n) (Fin r₂) ℝ}
    (hU : U.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols) (hUQ : Uᵀ * Q = 0) :
    (Matrix.fromCols U Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hQU : Qᵀ * U = 0 := by
    rw [← Matrix.transpose_transpose U, ← Matrix.transpose_mul, hUQ, Matrix.transpose_zero]
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    Matrix.isOrthonormalCols_iff.mp hU, Matrix.isOrthonormalCols_iff.mp hQ, hUQ, hQU,
    Matrix.fromBlocks_one]

/-- Direct thin-QR block identity for `Matrix.lowRankTangentProj`, valid without assuming
`2 * r ≤ n` whenever `(1 - U * Uᵀ) * B * U = Q * R`. -/
theorem lowRankTangentProj_eq_fromCols_fromBlocks {n r : ℕ}
    {L B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {U Q : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hpos : ∀ j, 0 < lam j)
    (hL : L = U * Matrix.diagonal lam * Uᵀ)
    (hqr : (1 - U * Uᵀ) * B * U = Q * R) :
    Matrix.lowRankTangentProj L B =
      Matrix.fromCols U Q *
        Matrix.fromBlocks (Uᵀ * B * U) Rᵀ R 0 *
        (Matrix.fromCols U Q)ᵀ := by
  have hproj := lowRankTangentProj_eq_proj_formula (Z := B) hU hpos hL
  have hQR_T : Rᵀ * Qᵀ = Uᵀ * B * (1 - U * Uᵀ) := by
    calc Rᵀ * Qᵀ = (Q * R)ᵀ := (Matrix.transpose_mul Q R).symm
      _ = ((1 - U * Uᵀ) * B * U)ᵀ := by rw [hqr]
      _ = Uᵀ * Bᵀ * (1 - U * Uᵀ)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * B * (1 - U * Uᵀ) := by
            rw [hB.eq, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
              Matrix.transpose_transpose]
  have hrhs :
      Matrix.fromCols U Q * Matrix.fromBlocks (Uᵀ * B * U) Rᵀ R 0 * (Matrix.fromCols U Q)ᵀ =
        U * (Uᵀ * B * U) * Uᵀ + (Q * R) * Uᵀ + U * (Rᵀ * Qᵀ) := by
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  rw [hrhs, ← hqr, hQR_T, hproj]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Orthogonal-complement thin-QR block factorization of `Matrix.lowRankTangentProj`:
when `2 * r ≤ n`, an orthogonal complement and thin QR yield `Q` and upper-triangular `R` with
nonnegative diagonal such that `P := [U Q]` has orthonormal columns, `M` is symmetric, and
`Matrix.lowRankTangentProj L B = P * M * Pᵀ`. -/
theorem exists_orth_compl_qr_tangent_block {n r : ℕ} (h2r : 2 * r ≤ n)
    {L B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hpos : ∀ j, 0 < lam j)
    (hL : L = U * Matrix.diagonal lam * Uᵀ) :
    ∃ (Q : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      Q.IsOrthonormalCols ∧
      Uᵀ * Q = 0 ∧
      R.IsUpperTriangular ∧
      (∀ j : Fin r, 0 ≤ R j j) ∧
      (1 - U * Uᵀ) * B * U = Q * R ∧
      (Matrix.fromCols U Q).IsOrthonormalCols ∧
      (Matrix.fromBlocks (Uᵀ * B * U) Rᵀ R 0).IsSymm ∧
      Matrix.lowRankTangentProj L B =
        Matrix.fromCols U Q *
          Matrix.fromBlocks (Uᵀ * B * U) Rᵀ R 0 *
          (Matrix.fromCols U Q)ᵀ := by
  obtain ⟨U_perp, hUp, hUUp, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hU
  have hr_nr : r ≤ n - r := by omega
  obtain ⟨Q₀, R, hQ₀_u, hR_tri, hR_diag, hQR₀, _⟩ :=
    Matrix.exists_thin_qr_factorization hr_nr (U_perpᵀ * B * U)
  have hQ₀ : Q₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryCols_iff.mp hQ₀_u)
  let Q : Matrix (Fin n) (Fin r) ℝ := U_perp * Q₀
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc (U_perp * Q₀)ᵀ * (U_perp * Q₀)
        = Q₀ᵀ * (U_perpᵀ * U_perp) * Q₀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Q₀ᵀ * Q₀ := by rw [Matrix.isOrthonormalCols_iff.mp hUp, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hQ₀
  have hUQ : Uᵀ * Q = 0 := by
    calc Uᵀ * (U_perp * Q₀) = (Uᵀ * U_perp) * Q₀ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hUUp, Matrix.zero_mul]
  have h1sub : 1 - U * Uᵀ = U_perp * U_perpᵀ := (eq_sub_of_add_eq' hsum).symm
  have hqr : (1 - U * Uᵀ) * B * U = Q * R := by
    calc (1 - U * Uᵀ) * B * U
        = U_perp * (U_perpᵀ * B * U) := by rw [h1sub]; simp only [Matrix.mul_assoc]
      _ = U_perp * (Q₀ * R) := by rw [hQR₀]
      _ = Q * R := (Matrix.mul_assoc _ _ _).symm
  have hP : (Matrix.fromCols U Q).IsOrthonormalCols := isOrthonormalCols_fromCols hU hQ hUQ
  have hM_symm : (Matrix.fromBlocks (Uᵀ * B * U) Rᵀ R 0).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
      Matrix.transpose_zero]
    have hUBU : (Uᵀ * B * U)ᵀ = Uᵀ * B * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
        Matrix.mul_assoc]
    rw [hUBU]
  have hproj := lowRankTangentProj_eq_fromCols_fromBlocks hB hU hpos hL hqr
  exact ⟨Q, R, hQ, hUQ, hR_tri, hR_diag, hqr, hP, hM_symm, hproj⟩

/-! #### 3.1 Spectral Reduction of $\mathcal{H}_r^+(P M P^T)$ to $P \mathcal{H}_r^+(M) P^T$ -/

private lemma rank_finset_sum_le_card_aux {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → Matrix (Fin n) (Fin n) ℝ) (hf : ∀ i ∈ s, (f i).rank ≤ 1) :
    (∑ i ∈ s, f i).rank ≤ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, Nat.add_comm s.card 1]
      exact (Matrix.rank_add_le _ _).trans
        (Nat.add_le_add (hf a (Finset.mem_cons_self _ _))
          (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

private lemma dotProduct_mulVec_eq_transpose_mulVec_dotProduct {n m : ℕ}
    (P : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    x ⬝ᵥ (P *ᵥ y) = (Pᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma matrix_eq_of_mulVec_orderedEigVec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ k : Fin n, A *ᵥ orderedEigVec hZ k = B *ᵥ orderedEigVec hZ k) :
    A = B := by
  let U := topEigVecs n le_rfl hZ
  have hUUT : U * Uᵀ = 1 :=
    mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_topEigVecs n le_rfl hZ))
  have hAU : A * U = B * U := by
    ext i k
    simp only [Matrix.mul_apply, U, topEigVecs_apply]
    exact congrFun (hcol (Fin.castLE le_rfl k)) i
  calc A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (U * Uᵀ) := by rw [hUUT]
    _ = (A * U) * Uᵀ := (Matrix.mul_assoc A U Uᵀ).symm
    _ = (B * U) * Uᵀ := by rw [hAU]
    _ = B * (U * Uᵀ) := Matrix.mul_assoc B U Uᵀ
    _ = B * 1 := by rw [hUUT]
    _ = B := Matrix.mul_one B

private lemma isOrthonormalCols_transpose_mulVec_dot_le {n m : ℕ}
    {P : Matrix (Fin n) (Fin m) ℝ} (hP : P.IsOrthonormalCols) (x : Fin n → ℝ) :
    (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) ≤ x ⬝ᵥ x := by
  obtain ⟨P_perp, hPp, hPPp, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hP
  let y := Pᵀ *ᵥ x
  let z := P_perpᵀ *ᵥ x
  have hdecomp : x = P *ᵥ y + P_perp *ᵥ z := by
    calc x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (P * Pᵀ + P_perp * P_perpᵀ) *ᵥ x := by rw [hsum]
      _ = P *ᵥ y + P_perp *ᵥ z := by
            rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h1 : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec_eq_transpose_mulVec_dotProduct, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp hP, Matrix.one_mulVec]
  have h2 : (P_perp *ᵥ z) ⬝ᵥ (P_perp *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec_eq_transpose_mulVec_dotProduct, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp hPp, Matrix.one_mulVec]
  have h12 : (P *ᵥ y) ⬝ᵥ (P_perp *ᵥ z) = 0 := by
    rw [dotProduct_mulVec_eq_transpose_mulVec_dotProduct]
    have h0 : P_perpᵀ *ᵥ (P *ᵥ y) = 0 := by
      rw [Matrix.mulVec_mulVec]
      have hPpP : P_perpᵀ * P = 0 := by
        rw [← Matrix.transpose_transpose P, ← Matrix.transpose_mul, hPPp, Matrix.transpose_zero]
      rw [hPpP, Matrix.zero_mulVec]
    rw [h0, zero_dotProduct]
  have h21 : (P_perp *ᵥ z) ⬝ᵥ (P *ᵥ y) = 0 := by
    rw [dotProduct_comm, h12]
  have hxx : x ⬝ᵥ x = y ⬝ᵥ y + z ⬝ᵥ z := by
    conv_lhs => rw [hdecomp]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, h12, h21]
    ring
  have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  linarith

private lemma parseval_orderedEigVec {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (y : Fin m → ℝ) :
    y = ∑ i : Fin m, (orderedEigVec hM i ⬝ᵥ y) • orderedEigVec hM i := by
  have hsum : (∑ i : Fin m,
      Matrix.vecMulVec (orderedEigVec hM i) (orderedEigVec hM i)) *ᵥ y = y := by
    have h1 : (∑ i : Fin m,
        Matrix.vecMulVec (orderedEigVec hM i) (orderedEigVec hM i)) =
        (1 : Matrix (Fin m) (Fin m) ℝ) := by
      refine matrix_eq_of_mulVec_orderedEigVec hM fun k ↦ ?_
      rw [Matrix.one_mulVec, Matrix.sum_mulVec]
      have hterm : ∀ i : Fin m,
          Matrix.vecMulVec (orderedEigVec hM i) (orderedEigVec hM i) *ᵥ orderedEigVec hM k =
            (if i = k then (1 : ℝ) else 0) • orderedEigVec hM i := by
        intro i
        ext a
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc,
          ← Finset.mul_sum]
        have hd := dotProduct_orderedEigVec hM i k
        simp only [dotProduct] at hd
        rw [hd]
        simp [mul_comm]
      simp_rw [hterm, ite_smul, zero_smul, one_smul]
      simp
    rw [h1, Matrix.one_mulVec]
  conv_lhs => rw [← hsum]
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext a
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

private lemma dotProduct_eq_sum_orderedEigVec_sq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (y : Fin m → ℝ) :
    y ⬝ᵥ y = ∑ i : Fin m, (orderedEigVec hM i ⬝ᵥ y) ^ 2 := by
  conv_lhs => rw [parseval_orderedEigVec hM y]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_dotProduct, dotProduct_sum]
  have horth : ∑ j : Fin m, orderedEigVec hM i ⬝ᵥ ((orderedEigVec hM j ⬝ᵥ y) •
      orderedEigVec hM j) = orderedEigVec hM i ⬝ᵥ y := by
    have hterm : ∀ j : Fin m,
        orderedEigVec hM i ⬝ᵥ ((orderedEigVec hM j ⬝ᵥ y) • orderedEigVec hM j) =
          if i = j then orderedEigVec hM i ⬝ᵥ y else 0 := by
      intro j
      rw [dotProduct_smul, dotProduct_orderedEigVec hM i j]
      split_ifs with hij
      · subst hij; simp [smul_eq_mul]
      · simp
    simp_rw [hterm]
    simp
  rw [horth, smul_eq_mul, sq]

private lemma isSymm_vecMulVec_self {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma isSymm_conj_isSymm {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) :
    (P * M * Pᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

private lemma isSymm_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (hf : ∀ i ∈ s, (f i).IsSymm) :
    (∑ i ∈ s, f i).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ (hf i hi).apply a b

private lemma vecMulVec_self_mulVec {n : ℕ} (u y : Fin n → ℝ) :
    Matrix.vecMulVec u u *ᵥ y = (u ⬝ᵥ y) • u := by
  ext a
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

private lemma symmetric_mulVec_dot_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (u v : Fin n → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  calc (A *ᵥ u) ⬝ᵥ v = v ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
    _ = (Aᵀ *ᵥ v) ⬝ᵥ u := dotProduct_mulVec_eq_transpose_mulVec_dotProduct A v u
    _ = (A *ᵥ v) ⬝ᵥ u := by rw [hA.eq]
    _ = u ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _

/-- Spectral projection conjugation theorem for `psdRankTrunc`: if `P : Matrix (Fin n) (Fin m) ℝ`
has orthonormal columns, `M : Matrix (Fin m) (Fin m) ℝ` is symmetric, and there exists `c ≥ 0`
separating positive eigenvalues of `M` at indices `< r` from eigenvalues at indices `≥ r`, then
`psdRankTrunc r (P * M * Pᵀ) = P * psdRankTrunc r M * Pᵀ`. -/
theorem psdRankTrunc_conj_isOrthonormalCols_of_eigGap {n m : ℕ} (r : ℕ)
    {P : Matrix (Fin n) (Fin m) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsOrthonormalCols) (hM : M.IsSymm) (c : ℝ) (hc : 0 ≤ c)
    (htail : ∀ i : Fin m, r ≤ (i : ℕ) →
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i) ≤ c)
    (hhead : ∀ i : Fin m, (i : ℕ) < r →
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
          (Fin.cast (Fintype.card_fin m).symm i) ≤ 0 ∨
        c < (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
          (Fin.cast (Fintype.card_fin m).symm i)) :
    psdRankTrunc r (P * M * Pᵀ) = P * psdRankTrunc r M * Pᵀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  obtain ⟨Z, hZ_def⟩ : ∃ Z : Matrix (Fin n) (Fin n) ℝ, Z = P * M * Pᵀ := ⟨_, rfl⟩
  have hZ : Z.IsSymm := hZ_def ▸ isSymm_conj_isSymm P hM
  obtain ⟨μ, hμ_def⟩ : ∃ μ : Fin m → ℝ, μ = fun i ↦
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i) := ⟨_, rfl⟩
  obtain ⟨lam, hlam_def⟩ : ∃ lam : Fin n → ℝ, lam = fun a ↦
      (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm a) := ⟨_, rfl⟩
  have hμ_apply : ∀ i : Fin m, μ i =
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i) := fun i ↦ congrFun hμ_def i
  have hlam_apply : ∀ a : Fin n, lam a =
      (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm a) := fun a ↦ congrFun hlam_def a
  obtain ⟨SM, hSM_def⟩ : ∃ SM : Finset (Fin m), SM = Finset.univ.filter fun i ↦ c < μ i := ⟨_, rfl⟩
  obtain ⟨SZ, hSZ_def⟩ : ∃ SZ : Finset (Fin n), SZ = Finset.univ.filter fun a ↦ c < lam a :=
    ⟨_, rfl⟩
  have mem_SM_iff : ∀ i : Fin m, i ∈ SM ↔ c < μ i := fun i ↦ by
    rw [hSM_def, Finset.mem_filter]; simp
  have mem_SZ_iff : ∀ a : Fin n, a ∈ SZ ↔ c < lam a := fun a ↦ by
    rw [hSZ_def, Finset.mem_filter]; simp
  have hSM_lt : ∀ i ∈ SM, (i : ℕ) < r := by
    intro i hi
    by_contra hge
    have hle : μ i ≤ c := (hμ_apply i).symm ▸ htail i (not_lt.mp hge)
    exact absurd ((mem_SM_iff i).mp hi) (not_lt.mpr hle)
  have hM_trunc : psdRankTrunc r M =
      ∑ i ∈ SM, μ i • Matrix.vecMulVec (orderedEigVec hM i) (orderedEigVec hM i) := by
    rw [psdRankTrunc_eq_sum r hM, ← Finset.sum_filter]
    simp_rw [← hμ_apply]
    have hzero : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r),
        i ∉ SM →
        max (μ i) 0 • Matrix.vecMulVec (orderedEigVec hM i) (orderedEigVec hM i) = 0 := by
      intro i hi hni
      have hir : (i : ℕ) < r := (Finset.mem_filter.mp hi).2
      have hle0 : μ i ≤ 0 := by
        have hh : μ i ≤ 0 ∨ c < μ i := (hμ_apply i).symm ▸ hhead i hir
        rcases hh with h0 | hgt
        · exact h0
        · exact absurd ((mem_SM_iff i).mpr hgt) hni
      simp [max_eq_right hle0]
    have hsub : SM ⊆ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSM_lt i hi⟩
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos : 0 ≤ μ i := hc.trans ((mem_SM_iff i).mp hi).le
    simp only [max_eq_left hpos]
  obtain ⟨TM, hTM_def⟩ : ∃ TM : Matrix (Fin m) (Fin m) ℝ,
      TM = ∑ i ∈ SM, μ i • Matrix.vecMulVec (orderedEigVec hM i) (orderedEigVec hM i) := ⟨_, rfl⟩
  obtain ⟨TZ, hTZ_def⟩ : ∃ TZ : Matrix (Fin n) (Fin n) ℝ,
      TZ = ∑ a ∈ SZ, lam a • Matrix.vecMulVec (orderedEigVec hZ a) (orderedEigVec hZ a) := ⟨_, rfl⟩
  have hTM_symm : TM.IsSymm := by
    rw [hTM_def]
    exact isSymm_finset_sum SM _ fun i _ ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_smul, (isSymm_vecMulVec_self _).eq]
  have hTZ_eq_P : TZ = P * TM * Pᵀ := by
    have hP_eig : ∀ i : Fin m,
        Z *ᵥ (P *ᵥ orderedEigVec hM i) = μ i • (P *ᵥ orderedEigVec hM i) := by
      intro i
      calc Z *ᵥ (P *ᵥ orderedEigVec hM i)
          = P *ᵥ (M *ᵥ ((Pᵀ * P) *ᵥ orderedEigVec hM i)) := by
              conv_lhs => rw [hZ_def]
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = P *ᵥ (M *ᵥ orderedEigVec hM i) := by
              rw [Matrix.isOrthonormalCols_iff.mp hP, Matrix.one_mulVec]
        _ = μ i • (P *ᵥ orderedEigVec hM i) := by
              rw [mulVec_orderedEigVec hM i, ← hμ_apply i, Matrix.mulVec_smul]
    have hTM_mulVec : ∀ y : Fin m → ℝ,
        TM *ᵥ y = ∑ i ∈ SM, (μ i * (orderedEigVec hM i ⬝ᵥ y)) • orderedEigVec hM i := by
      intro y
      rw [hTM_def, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mulVec, vecMulVec_self_mulVec, smul_smul]
    have hcol : ∀ b : Fin n, TZ *ᵥ orderedEigVec hZ b = (P * TM * Pᵀ) *ᵥ orderedEigVec hZ b := by
      intro b
      have hTZb : TZ *ᵥ orderedEigVec hZ b =
          if b ∈ SZ then lam b • orderedEigVec hZ b else 0 := by
        rw [hTZ_def, Matrix.sum_mulVec]
        have hterm : ∀ a : Fin n,
            (lam a • Matrix.vecMulVec (orderedEigVec hZ a) (orderedEigVec hZ a)) *ᵥ
              orderedEigVec hZ b =
            if a = b then lam b • orderedEigVec hZ b else 0 := by
          intro a
          rw [Matrix.smul_mulVec, vecMulVec_self_mulVec, dotProduct_orderedEigVec hZ a b]
          split_ifs with hab
          · subst hab; rw [one_smul]
          · simp
        simp_rw [hterm]
        by_cases hb : b ∈ SZ
        · rw [Finset.sum_eq_single b]
          · simp [hb]
          · intro a _ hab; simp [hab]
          · intro hnb; exact absurd hb hnb
        · simp only [hb, ↓reduceIte]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
          simp [hab]
      rw [hTZb]
      let w : Fin m → ℝ := Pᵀ *ᵥ orderedEigVec hZ b
      have hPTM : (P * TM * Pᵀ) *ᵥ orderedEigVec hZ b = P *ᵥ (TM *ᵥ w) := by
        simp only [Matrix.mulVec_mulVec, w, Matrix.mul_assoc]
      rw [hPTM]
      by_cases hb : b ∈ SZ
      · simp only [hb, ↓reduceIte]
        have hlam_pos : 0 < lam b := hc.trans_lt ((mem_SZ_iff b).mp hb)
        have hvb_range : P *ᵥ w = orderedEigVec hZ b := by
          obtain ⟨P_perp, _, hPPp, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hP
          have hP_perp_b : P_perpᵀ *ᵥ orderedEigVec hZ b = 0 := by
            have hPpP : P_perpᵀ * P = 0 := by
              rw [← Matrix.transpose_transpose P, ← Matrix.transpose_mul, hPPp,
                Matrix.transpose_zero]
            have h0 : lam b • (P_perpᵀ *ᵥ orderedEigVec hZ b) = 0 := by
              calc lam b • (P_perpᵀ *ᵥ orderedEigVec hZ b)
                  = P_perpᵀ *ᵥ (lam b • orderedEigVec hZ b) := (Matrix.mulVec_smul _ _ _).symm
                _ = P_perpᵀ *ᵥ (Z *ᵥ orderedEigVec hZ b) := by
                      rw [mulVec_orderedEigVec hZ b, ← hlam_apply b]
                _ = ((P_perpᵀ * P) * (M * Pᵀ)) *ᵥ orderedEigVec hZ b := by
                      conv_lhs => arg 2; arg 1; rw [hZ_def]
                      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
                _ = 0 := by rw [hPpP, Matrix.zero_mul, Matrix.zero_mulVec]
            exact (smul_eq_zero.mp h0).resolve_left hlam_pos.ne'
          have hperp_zero : (P_perp * P_perpᵀ) *ᵥ orderedEigVec hZ b = 0 := by
            rw [← Matrix.mulVec_mulVec, hP_perp_b, Matrix.mulVec_zero]
          calc P *ᵥ w
              = (P * Pᵀ) *ᵥ orderedEigVec hZ b := by
                  simp only [w, Matrix.mulVec_mulVec]
            _ = (P * Pᵀ) *ᵥ orderedEigVec hZ b + (P_perp * P_perpᵀ) *ᵥ orderedEigVec hZ b := by
                  rw [hperp_zero, add_zero]
            _ = (P * Pᵀ + P_perp * P_perpᵀ) *ᵥ orderedEigVec hZ b :=
                  (Matrix.add_mulVec _ _ _).symm
            _ = orderedEigVec hZ b := by rw [hsum, Matrix.one_mulVec]
        have hMw : M *ᵥ w = lam b • w := by
          calc M *ᵥ w
              = ((Pᵀ * P) * M) *ᵥ w := by
                  rw [Matrix.isOrthonormalCols_iff.mp hP, Matrix.one_mul]
            _ = Pᵀ *ᵥ (P *ᵥ (M *ᵥ w)) := by
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = Pᵀ *ᵥ (Z *ᵥ (P *ᵥ w)) := by
                  have hZP : Z *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
                    calc Z *ᵥ (P *ᵥ w)
                        = P *ᵥ (M *ᵥ ((Pᵀ * P) *ᵥ w)) := by
                            conv_lhs => arg 1; rw [hZ_def]
                            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
                      _ = P *ᵥ (M *ᵥ w) := by
                            rw [Matrix.isOrthonormalCols_iff.mp hP, Matrix.one_mulVec]
                  rw [hZP]
            _ = Pᵀ *ᵥ (lam b • orderedEigVec hZ b) := by
                  rw [hvb_range, mulVec_orderedEigVec hZ b, ← hlam_apply b]
            _ = lam b • w := Matrix.mulVec_smul _ _ _
        have hcomp0 : ∀ i : Fin m, i ∉ SM → orderedEigVec hM i ⬝ᵥ w = 0 := by
          intro i hni
          have hμ_le : μ i ≤ c := not_lt.mp fun hlt ↦ hni ((mem_SM_iff i).mpr hlt)
          have hne : μ i ≠ lam b := (hμ_le.trans_lt ((mem_SZ_iff b).mp hb)).ne
          have h1 : μ i * (orderedEigVec hM i ⬝ᵥ w) =
              lam b * (orderedEigVec hM i ⬝ᵥ w) := by
            calc μ i * (orderedEigVec hM i ⬝ᵥ w)
                = (μ i • orderedEigVec hM i) ⬝ᵥ w := by rw [smul_dotProduct, smul_eq_mul]
              _ = (M *ᵥ orderedEigVec hM i) ⬝ᵥ w := by
                    rw [mulVec_orderedEigVec hM i, ← hμ_apply i]
              _ = orderedEigVec hM i ⬝ᵥ (M *ᵥ w) := symmetric_mulVec_dot_comm hM _ _
              _ = lam b * (orderedEigVec hM i ⬝ᵥ w) := by
                    rw [hMw, dotProduct_smul, smul_eq_mul]
          have hsub : (μ i - lam b) * (orderedEigVec hM i ⬝ᵥ w) = 0 := by linarith
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        have hTMw : TM *ᵥ w = M *ᵥ w := by
          have hM_sum : M *ᵥ w =
              ∑ i : Fin m, (μ i * (orderedEigVec hM i ⬝ᵥ w)) • orderedEigVec hM i := by
            conv_lhs => rw [parseval_orderedEigVec hM w]
            rw [Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mulVec_smul, mulVec_orderedEigVec hM i, ← hμ_apply i, smul_smul]
            congr 1; ring
          rw [hTM_mulVec, hM_sum]
          refine Finset.sum_subset (Finset.subset_univ SM) fun i _ hni ↦ ?_
          rw [hcomp0 i hni, mul_zero, zero_smul]
        rw [hTMw, hMw, Matrix.mulVec_smul, hvb_range]
      · simp only [hb, ↓reduceIte]
        have hdot0 : ∀ i ∈ SM, orderedEigVec hM i ⬝ᵥ w = 0 := by
          intro i hi
          have hlam_le : lam b ≤ c := not_lt.mp fun hlt ↦ hb ((mem_SZ_iff b).mpr hlt)
          have hne : μ i ≠ lam b := (hlam_le.trans_lt ((mem_SM_iff i).mp hi)).ne'
          have hdot_eq : orderedEigVec hM i ⬝ᵥ w =
              (P *ᵥ orderedEigVec hM i) ⬝ᵥ orderedEigVec hZ b := by
            simp only [w]
            exact (dotProduct_comm _ _).trans
              ((dotProduct_mulVec_eq_transpose_mulVec_dotProduct
                P (orderedEigVec hZ b) (orderedEigVec hM i)).symm.trans (dotProduct_comm _ _))
          have h1 : μ i * ((P *ᵥ orderedEigVec hM i) ⬝ᵥ orderedEigVec hZ b) =
              lam b * ((P *ᵥ orderedEigVec hM i) ⬝ᵥ orderedEigVec hZ b) := by
            calc μ i * ((P *ᵥ orderedEigVec hM i) ⬝ᵥ orderedEigVec hZ b)
                = (μ i • (P *ᵥ orderedEigVec hM i)) ⬝ᵥ orderedEigVec hZ b := by
                    rw [smul_dotProduct, smul_eq_mul]
              _ = (Z *ᵥ (P *ᵥ orderedEigVec hM i)) ⬝ᵥ orderedEigVec hZ b := by
                    rw [hP_eig i]
              _ = (P *ᵥ orderedEigVec hM i) ⬝ᵥ (Z *ᵥ orderedEigVec hZ b) :=
                    symmetric_mulVec_dot_comm hZ _ _
              _ = lam b * ((P *ᵥ orderedEigVec hM i) ⬝ᵥ orderedEigVec hZ b) := by
                    rw [mulVec_orderedEigVec hZ b, ← hlam_apply b, dotProduct_smul, smul_eq_mul]
          have hsub : (μ i - lam b) * ((P *ᵥ orderedEigVec hM i) ⬝ᵥ orderedEigVec hZ b) = 0 := by
            linarith
          rw [hdot_eq]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        have hTMw0 : TM *ᵥ w = 0 := by
          rw [hTM_mulVec]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [hdot0 i hi, mul_zero, zero_smul]
        rw [hTMw0, Matrix.mulVec_zero]
    exact matrix_eq_of_mulVec_orderedEigVec hZ hcol
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = SM.card := ⟨_, rfl⟩
  have hk_le_r : k ≤ r := by
    have hsub : SM ⊆ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSM_lt i hi⟩
    calc k = SM.card := hk_def
      _ ≤ (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range r).card := Finset.card_le_card_of_injOn Fin.val
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ hij ↦ Fin.ext hij)
      _ = r := Finset.card_range r
  have hSM_eq_lt : ∀ i : Fin m, i ∈ SM ↔ (i : ℕ) < k := by
    have hanti : Antitone μ := fun _ _ hij ↦ by
      rw [hμ_apply, hμ_apply]
      exact (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀_antitone hij
    have hdown : ∀ i j : Fin m, (i : ℕ) ≤ (j : ℕ) → j ∈ SM → i ∈ SM := by
      intro i j hij hj
      rw [mem_SM_iff] at hj ⊢
      exact hj.trans_le (hanti hij)
    intro i
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) ≤ (i : ℕ)) ⊆ SM := by
        intro t ht
        exact hdown t i (Finset.mem_filter.mp ht).2 hi
      have hcard := Finset.card_le_card hsub
      have hle_i : i.1 + 1 ≤ (Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) ≤ (i : ℕ))).card := by
        let f : ℕ → Fin m := fun a ↦ ⟨min a i.1, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) i.isLt⟩
        calc i.1 + 1 = (Finset.range (i.1 + 1)).card := (Finset.card_range _).symm
          _ ≤ (Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) ≤ (i : ℕ))).card :=
              Finset.card_le_card_of_injOn f
                (fun a ha ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Nat.min_le_right _ _⟩)
                (fun a ha b hb hab ↦ by
                  have ha' : a ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                  have hb' : b ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
                  have hval : min a i.1 = min b i.1 := congrArg Fin.val hab
                  rwa [Nat.min_eq_left ha', Nat.min_eq_left hb'] at hval)
      omega
    · intro hik
      by_contra hni
      have hsub : SM ⊆ Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) < (i : ℕ)) := by
        intro t ht
        have hti : (t : ℕ) < (i : ℕ) := by
          by_contra hge
          exact hni (hdown i t (not_lt.mp hge) ht)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hti⟩
      have hcard := Finset.card_le_card hsub
      have hlt_i : (Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) < (i : ℕ))).card ≤ i.1 := by
        calc (Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) < (i : ℕ))).card
            ≤ (Finset.range i.1).card := Finset.card_le_card_of_injOn Fin.val
                (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
                (fun _ _ _ _ hab ↦ Fin.ext hab)
          _ = i.1 := Finset.card_range i.1
      omega
  have hTM_rk_inner : TM.rank ≤ k := by
    rw [hTM_def, hk_def]
    exact rank_finset_sum_le_card_aux SM _ fun i _ ↦ by
      by_cases h0 : μ i = 0
      · simp [h0]
      · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0)]
        exact Matrix.rank_vecMulVec_le _ _
  have hTM_rk : (P * TM * Pᵀ).rank ≤ k :=
    (Matrix.rank_mul_le_left (P * TM) Pᵀ).trans
      ((Matrix.rank_mul_le_right P TM).trans hTM_rk_inner)
  obtain ⟨Rrem, hRrem_def⟩ : ∃ Rrem : Matrix (Fin n) (Fin n) ℝ, Rrem = Z - P * TM * Pᵀ :=
    ⟨_, rfl⟩
  have hRrem_symm : Rrem.IsSymm := hRrem_def ▸ hZ.sub (isSymm_conj_isSymm P hTM_symm)
  have hquad_le : ∀ (bound : ℝ),
      (∀ i : Fin m, i ∉ SM → μ i ≤ bound) → 0 ≤ bound →
      ∀ x : Fin n → ℝ, x ⬝ᵥ (Rrem *ᵥ x) ≤ bound * (x ⬝ᵥ x) := by
    intro bound hbound hbn x
    let y := Pᵀ *ᵥ x
    have hM_TM : (M - TM) *ᵥ y =
        ∑ i : Fin m, (if i ∈ SM then 0 else μ i * (orderedEigVec hM i ⬝ᵥ y)) •
          orderedEigVec hM i := by
      rw [Matrix.sub_mulVec]
      conv_lhs =>
        arg 1
        rw [parseval_orderedEigVec hM y, Matrix.mulVec_sum]
      have h1 : (∑ i : Fin m, M *ᵥ ((orderedEigVec hM i ⬝ᵥ y) • orderedEigVec hM i)) =
          ∑ i : Fin m, (μ i * (orderedEigVec hM i ⬝ᵥ y)) • orderedEigVec hM i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, mulVec_orderedEigVec hM i, ← hμ_apply i, smul_smul, mul_comm]
      have h2 : TM *ᵥ y =
          ∑ i : Fin m, (if i ∈ SM then μ i * (orderedEigVec hM i ⬝ᵥ y) else 0) •
            orderedEigVec hM i := by
        rw [hTM_def, Matrix.sum_mulVec,
          ← Finset.sum_subset (Finset.subset_univ SM) (fun i _ hi ↦ by simp [hi])]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Matrix.smul_mulVec, vecMulVec_self_mulVec, smul_smul,
          ite_eq_left_iff.mpr fun hni ↦ absurd hi hni]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hRrem_eq : Rrem = P * (M - TM) * Pᵀ := by
      rw [hRrem_def, hZ_def]; simp only [Matrix.mul_sub, Matrix.sub_mul]
    have hxy : x ⬝ᵥ (Rrem *ᵥ x) = y ⬝ᵥ ((M - TM) *ᵥ y) := by
      rw [hRrem_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec x P ((M - TM) * Pᵀ),
        dotProduct_mulVec_eq_transpose_mulVec_dotProduct P x (((M - TM) * Pᵀ) *ᵥ x),
        ← Matrix.mulVec_mulVec x (M - TM) Pᵀ]
    have hy_quad : y ⬝ᵥ ((M - TM) *ᵥ y) =
        ∑ i : Fin m, if i ∈ SM then 0 else μ i * (orderedEigVec hM i ⬝ᵥ y) ^ 2 := by
      rw [hM_TM, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      split_ifs
      · simp
      · ring
    rw [hxy, hy_quad]
    calc ∑ i : Fin m, (if i ∈ SM then 0 else μ i * (orderedEigVec hM i ⬝ᵥ y) ^ 2)
        ≤ ∑ i : Fin m, bound * (orderedEigVec hM i ⬝ᵥ y) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · exact mul_nonneg hbn (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_right (hbound i hi) (sq_nonneg _)
      _ = bound * (y ⬝ᵥ y) := by
          rw [← Finset.mul_sum, ← dotProduct_eq_sum_orderedEigVec_sq hM y]
      _ ≤ bound * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left
          (isOrthonormalCols_transpose_mulVec_dot_le hP x) hbn
  have hlam_tail_bound : ∀ (bound : ℝ),
      (∀ i : Fin m, i ∉ SM → μ i ≤ bound) → 0 ≤ bound →
      ∀ a : Fin n, k ≤ (a : ℕ) → lam a ≤ bound := by
    intro bound hbound hbn a ha
    let v0 := orderedEigVec hRrem_symm ⟨0, hn⟩
    have hv0_norm : v0 ⬝ᵥ v0 = 1 := by
      simpa using dotProduct_orderedEigVec hRrem_symm ⟨0, hn⟩ ⟨0, hn⟩
    have hlam0_le :
        (Matrix.isHermitian_iff_isSymm.mpr hRrem_symm).eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm ⟨0, hn⟩) ≤ bound := by
      have hv0_eig : v0 ⬝ᵥ (Rrem *ᵥ v0) =
          (Matrix.isHermitian_iff_isSymm.mpr hRrem_symm).eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm ⟨0, hn⟩) := by
        rw [mulVec_orderedEigVec hRrem_symm ⟨0, hn⟩, dotProduct_smul, hv0_norm, smul_eq_mul,
          mul_one]
      rw [← hv0_eig]
      simpa only [hv0_norm, mul_one] using hquad_le bound hbound hbn v0
    have hrk_sub : (Z - Rrem).rank ≤ k := by
      rw [hRrem_def, sub_sub_cancel]; exact hTM_rk
    have hle := (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀_le_of_rank_sub_le
      (Matrix.isHermitian_iff_isSymm.mpr hRrem_symm) hrk_sub
      (i := Fin.cast (Fintype.card_fin n).symm ⟨0, hn⟩)
      (k := Fin.cast (Fintype.card_fin n).symm a) (by simpa using ha)
    rw [hlam_apply a]
    exact hle.trans hlam0_le
  have hc_tail_M : ∀ i : Fin m, i ∉ SM → μ i ≤ c := fun i hi ↦
    not_lt.mp fun hlt ↦ hi ((mem_SM_iff i).mpr hlt)
  have hSZ_sub : ∀ a ∈ SZ, (a : ℕ) < k := by
    intro a ha
    by_contra hge
    exact absurd ((mem_SZ_iff a).mp ha)
      (not_lt.mpr (hlam_tail_bound c hc_tail_M hc a (not_lt.mp hge)))
  have hSZ_card_le : SZ.card ≤ k := by
    calc SZ.card ≤ (Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < k)).card :=
          Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hSZ_sub a ha⟩
      _ ≤ (Finset.range k).card := Finset.card_le_card_of_injOn Fin.val
          (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
      _ = k := Finset.card_range k
  have hk_le_SZ : k ≤ SZ.card := by
    by_contra hlt
    have hlt' : SZ.card < k := not_le.mp hlt
    let eM := Fintype.equivFinOfCardEq ((Fintype.card_coe SM).trans hk_def.symm)
    let eZ := Fintype.equivFinOfCardEq (Fintype.card_coe SZ)
    let Lmap : (Fin k → ℝ) →ₗ[ℝ] (Fin SZ.card → ℝ) :=
      { toFun := fun coeff z ↦
          orderedEigVec hZ (eZ.symm z).1 ⬝ᵥ
            (P *ᵥ ∑ j : Fin k, coeff j • orderedEigVec hM (eM.symm j).1)
        map_add' := fun c₁ c₂ ↦ by
          ext z
          simp [add_smul, Finset.sum_add_distrib, Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun s c₁ ↦ by
          ext z
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
            Matrix.mulVec_smul, dotProduct_smul] }
    have hnotinj : ¬ Function.Injective Lmap := by
      intro hinj
      have hfin := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fin_fun] at hfin
      omega
    obtain ⟨coeff, hcoeff0, hmap0⟩ : ∃ coeff : Fin k → ℝ, coeff ≠ 0 ∧ Lmap coeff = 0 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
      by_contra hnone
      push Not at hnone
      exact hnotinj fun v hv ↦ by_contra fun hv0 ↦ hnone v hv0 (LinearMap.mem_ker.mp hv)
    let y : Fin m → ℝ := ∑ j : Fin k, coeff j • orderedEigVec hM (eM.symm j).1
    let x : Fin n → ℝ := P *ᵥ y
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hcoeff0
      ext j
      have hd : orderedEigVec hM (eM.symm j).1 ⬝ᵥ y = 0 := by rw [hy0, dotProduct_zero]
      have hd' : orderedEigVec hM (eM.symm j).1 ⬝ᵥ y = coeff j := by
        simp only [y, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · have h1 := dotProduct_orderedEigVec hM (eM.symm j).1 (eM.symm j).1
          simp only [↓reduceIte] at h1
          rw [h1, mul_one]
        · intro t _ htj
          have hne : (eM.symm j).1 ≠ (eM.symm t).1 := fun h ↦
            htj (eM.symm.injective (Subtype.ext h)).symm
          have h0 := dotProduct_orderedEigVec hM (eM.symm j).1 (eM.symm t).1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
          rw [h0, mul_zero]
        · intro hnj; exact absurd (Finset.mem_univ j) hnj
      rw [hd'] at hd
      exact hd
    have hy_pos : 0 < y ⬝ᵥ y := by
      have hnn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
      refine lt_of_le_of_ne hnn (Ne.symm ?_)
      intro h0
      apply hy_ne
      ext i
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        mul_self_nonneg (y t)).mp h0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hsq
    have hx_norm : x ⬝ᵥ x = y ⬝ᵥ y := by
      simp only [x]
      rw [dotProduct_mulVec_eq_transpose_mulVec_dotProduct, Matrix.mulVec_mulVec,
        Matrix.isOrthonormalCols_iff.mp hP, Matrix.one_mulVec]
    have hupper : x ⬝ᵥ (Z *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
      have hcomp : ∀ a : Fin n, a ∈ SZ → orderedEigVec hZ a ⬝ᵥ x = 0 := by
        intro a ha
        have h0 := congrFun hmap0 (eZ ⟨a, ha⟩)
        simpa [Lmap, x, y, eZ.symm_apply_apply] using h0
      have hZx : Z *ᵥ x =
          ∑ a : Fin n, (lam a * (orderedEigVec hZ a ⬝ᵥ x)) • orderedEigVec hZ a := by
        conv_lhs => rw [parseval_orderedEigVec hZ x, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.mulVec_smul, mulVec_orderedEigVec hZ a, ← hlam_apply a, smul_smul, mul_comm]
      have hquad : x ⬝ᵥ (Z *ᵥ x) =
          ∑ a : Fin n, lam a * (orderedEigVec hZ a ⬝ᵥ x) ^ 2 := by
        rw [hZx, dotProduct_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
        ring
      rw [hquad, dotProduct_eq_sum_orderedEigVec_sq hZ x, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases ha : a ∈ SZ
      · rw [hcomp a ha]; simp
      · have hle : lam a ≤ c := not_lt.mp fun hlt ↦ ha ((mem_SZ_iff a).mpr hlt)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hlower : c * (y ⬝ᵥ y) < x ⬝ᵥ (Z *ᵥ x) := by
      have hMy : M *ᵥ y =
          ∑ j : Fin k, (coeff j * μ (eM.symm j).1) • orderedEigVec hM (eM.symm j).1 := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_smul, mulVec_orderedEigVec hM (eM.symm j).1, ← hμ_apply _, smul_smul]
      have hyMy : y ⬝ᵥ (M *ᵥ y) = ∑ j : Fin k, coeff j ^ 2 * μ (eM.symm j).1 := by
        rw [hMy, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hdoty : y ⬝ᵥ orderedEigVec hM (eM.symm j).1 = coeff j := by
          simp only [y, sum_dotProduct, smul_dotProduct, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · have h1 := dotProduct_orderedEigVec hM (eM.symm j).1 (eM.symm j).1
            simp only [↓reduceIte] at h1
            rw [h1, mul_one]
          · intro t _ htj
            have hne : (eM.symm t).1 ≠ (eM.symm j).1 := fun h ↦
              htj (eM.symm.injective (Subtype.ext h))
            have h0 := dotProduct_orderedEigVec hM (eM.symm t).1 (eM.symm j).1
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
            rw [h0, mul_zero]
          · intro hnj; exact absurd (Finset.mem_univ j) hnj
        rw [hdoty]; ring
      have hy_sq : y ⬝ᵥ y = ∑ j : Fin k, coeff j ^ 2 := by
        simp only [y, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdoty : orderedEigVec hM (eM.symm j).1 ⬝ᵥ y = coeff j := by
          simp only [y, dotProduct_sum, dotProduct_smul, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · have h1 := dotProduct_orderedEigVec hM (eM.symm j).1 (eM.symm j).1
            simp only [↓reduceIte] at h1
            rw [h1, mul_one]
          · intro t _ htj
            have hne : (eM.symm j).1 ≠ (eM.symm t).1 := fun h ↦
              htj (eM.symm.injective (Subtype.ext h)).symm
            have h0 := dotProduct_orderedEigVec hM (eM.symm j).1 (eM.symm t).1
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
            rw [h0, mul_zero]
          · intro hnj; exact absurd (Finset.mem_univ j) hnj
        exact (congrArg (coeff j * ·) hdoty).trans (sq (coeff j)).symm
      have hquad_eq : x ⬝ᵥ (Z *ᵥ x) = y ⬝ᵥ (M *ᵥ y) := by
        simp only [x]
        rw [dotProduct_comm (P *ᵥ y),
          dotProduct_mulVec_eq_transpose_mulVec_dotProduct P (Z *ᵥ (P *ᵥ y)) y,
          dotProduct_comm _ y]
        have h1 : Pᵀ *ᵥ (Z *ᵥ (P *ᵥ y)) = M *ᵥ y := by
          calc Pᵀ *ᵥ (Z *ᵥ (P *ᵥ y))
              = ((Pᵀ * P) * (M * (Pᵀ * P))) *ᵥ y := by
                  conv_lhs => arg 2; arg 1; rw [hZ_def]
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = M *ᵥ y := by
                  rw [Matrix.isOrthonormalCols_iff.mp hP, Matrix.one_mul, Matrix.mul_one]
        rw [h1]
      rw [hquad_eq, hyMy, hy_sq, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ?_
      · have hgt : c < μ (eM.symm j).1 := (mem_SM_iff (eM.symm j).1).mp (eM.symm j).2
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left hgt.le (sq_nonneg _)
      · have hj : ∃ j : Fin k, coeff j ≠ 0 := by
          by_contra hnone
          push Not at hnone
          exact hcoeff0 (funext hnone)
        obtain ⟨j, hj⟩ := hj
        have hgt : c < μ (eM.symm j).1 := (mem_SM_iff (eM.symm j).1).mp (eM.symm j).2
        refine ⟨j, Finset.mem_univ j, ?_⟩
        rw [mul_comm c]
        exact mul_lt_mul_of_pos_left hgt (sq_pos_of_ne_zero hj)
    rw [hx_norm] at hupper
    linarith
  have hSZ_card_eq : SZ.card = k := le_antisymm hSZ_card_le hk_le_SZ
  have hSZ_eq_lt : ∀ a : Fin n, a ∈ SZ ↔ (a : ℕ) < k := by
    intro a
    constructor
    · exact fun ha ↦ hSZ_sub a ha
    · intro hak
      by_contra hna
      have hsub : SZ ⊆ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < (a : ℕ)) := by
        intro t ht
        have hta : (t : ℕ) < (a : ℕ) := by
          by_contra hge
          have hanti : Antitone lam := fun _ _ hij ↦ by
            rw [hlam_apply, hlam_apply]
            exact (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀_antitone hij
          have hlt_a : c < lam a := ((mem_SZ_iff t).mp ht).trans_le (hanti (not_lt.mp hge))
          exact hna ((mem_SZ_iff a).mpr hlt_a)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hta⟩
      have hcard := Finset.card_le_card hsub
      have hlt_a : (Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < (a : ℕ))).card ≤ a.1 := by
        calc (Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < (a : ℕ))).card
            ≤ (Finset.range a.1).card := Finset.card_le_card_of_injOn Fin.val
                (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
                (fun _ _ _ _ hab ↦ Fin.ext hab)
          _ = a.1 := Finset.card_range a.1
      omega
  have hZ_trunc : psdRankTrunc r Z = TZ := by
    rw [psdRankTrunc_eq_sum r hZ, ← Finset.sum_filter]
    simp_rw [← hlam_apply]
    have hsub : SZ ⊆ Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < r) := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (hSZ_sub a ha).trans_le hk_le_r⟩
    have hzero : ∀ a ∈ Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < r),
        a ∉ SZ →
        max (lam a) 0 • Matrix.vecMulVec (orderedEigVec hZ a) (orderedEigVec hZ a) = 0 := by
      intro a ha hna
      have har : (a : ℕ) < r := (Finset.mem_filter.mp ha).2
      have hka : k ≤ (a : ℕ) := by
        by_contra hlt
        exact hna ((hSZ_eq_lt a).mpr (not_le.mp hlt))
      have hkr : k < r := hka.trans_lt har
      have hμ_all : ∀ i : Fin m, i ∉ SM → μ i ≤ 0 := by
        by_cases hkm : k < m
        · have hμk_le0 : μ ⟨k, hkm⟩ ≤ 0 := by
            have hni : (⟨k, hkm⟩ : Fin m) ∉ SM := by
              rw [hSM_eq_lt]; exact lt_irrefl k
            have hh : μ ⟨k, hkm⟩ ≤ 0 ∨ c < μ ⟨k, hkm⟩ :=
              (hμ_apply ⟨k, hkm⟩).symm ▸ hhead ⟨k, hkm⟩ hkr
            rcases hh with h0 | hgt
            · exact h0
            · exact absurd ((mem_SM_iff ⟨k, hkm⟩).mpr hgt) hni
          intro i hi
          have hik : k ≤ (i : ℕ) := by
            by_contra hlt
            exact hi ((hSM_eq_lt i).mpr (not_le.mp hlt))
          have hanti : Antitone μ := fun _ _ hij ↦ by
            rw [hμ_apply, hμ_apply]
            exact (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀_antitone hij
          exact (hanti (show (⟨k, hkm⟩ : Fin m) ≤ i from hik)).trans hμk_le0
        · have hmk' : m ≤ k := not_lt.mp hkm
          have hcard_le : SM.card ≤ Fintype.card (Fin m) := Finset.card_le_univ SM
          simp only [Fintype.card_fin] at hcard_le
          have hkm_eq : k = m := hk_def.trans (le_antisymm hcard_le (hk_def ▸ hmk'))
          exact fun i hi ↦ absurd ((hSM_eq_lt i).mpr (hkm_eq ▸ i.isLt)) hi
      have hle0 := hlam_tail_bound 0 hμ_all le_rfl a hka
      simp [max_eq_right hle0]
    rw [← Finset.sum_subset hsub hzero, hTZ_def]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hpos : 0 ≤ lam a := hc.trans ((mem_SZ_iff a).mp ha).le
    simp only [max_eq_left hpos]
  rw [← hZ_def, hZ_trunc, hTZ_eq_P, hM_trunc, hTM_def]

/-- Specialization of `psdRankTrunc_conj_isOrthonormalCols_of_eigGap` when `M` has no strictly
positive eigenvalues at indices `≥ r`. -/
theorem psdRankTrunc_conj_isOrthonormalCols {n m : ℕ} (r : ℕ)
    {P : Matrix (Fin n) (Fin m) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsOrthonormalCols) (hM : M.IsSymm)
    (htail : ∀ i : Fin m, r ≤ (i : ℕ) →
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i) ≤ 0) :
    psdRankTrunc r (P * M * Pᵀ) = P * psdRankTrunc r M * Pᵀ :=
  psdRankTrunc_conj_isOrthonormalCols_of_eigGap r hP hM 0 le_rfl htail
    fun _ _ ↦ le_or_gt _ 0

/-- Specialization of `psdRankTrunc_conj_isOrthonormalCols_of_eigGap` when `M` has strictly
positive top `r` eigenvalues separated strictly from any remaining eigenvalues at indices `≥ r`. -/
theorem psdRankTrunc_conj_isOrthonormalCols_of_pos_gap {n m : ℕ} (r : ℕ) (hrm : r ≤ m)
    {P : Matrix (Fin n) (Fin m) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsOrthonormalCols) (hM : M.IsSymm)
    (hpos : ∀ j : Fin r, 0 < topEigVals r hrm hM j)
    (hgap : ∀ (i j : Fin m), (i : ℕ) < r → r ≤ (j : ℕ) →
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
          (Fin.cast (Fintype.card_fin m).symm j) <
        (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
          (Fin.cast (Fintype.card_fin m).symm i)) :
    psdRankTrunc r (P * M * Pᵀ) = P * psdRankTrunc r M * Pᵀ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : ∀ {k : ℕ} (Z : Matrix (Fin k) (Fin k) ℝ) (hZ : Z.IsSymm), psdRankTrunc 0 Z = 0 := by
      intro k Z hZ
      rw [psdRankTrunc_eq_sum 0 hZ]
      simp
    rw [h0 _ (isSymm_conj_isSymm P hM), h0 _ hM, Matrix.mul_zero, Matrix.zero_mul]
  by_cases hlt : r < m
  · let μ : Fin m → ℝ := fun i ↦
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i)
    let c := max (μ ⟨r, hlt⟩) 0
    have hc : 0 ≤ c := le_max_right _ _
    have hanti : Antitone μ := fun _ _ hij ↦
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀_antitone hij
    have htail : ∀ i : Fin m, r ≤ (i : ℕ) → μ i ≤ c := fun i hi ↦
      (hanti (show (⟨r, hlt⟩ : Fin m) ≤ i from hi)).trans (le_max_left _ _)
    have hhead : ∀ i : Fin m, (i : ℕ) < r → μ i ≤ 0 ∨ c < μ i := by
      intro i hi
      right
      have h1 : 0 < μ i := by
        simpa [topEigVals_def, μ] using hpos ⟨i.1, hi⟩
      have h2 : μ ⟨r, hlt⟩ < μ i := hgap i ⟨r, hlt⟩ hi le_rfl
      exact max_lt h2 h1
    exact psdRankTrunc_conj_isOrthonormalCols_of_eigGap r hP hM c hc htail hhead
  · have htail : ∀ i : Fin m, r ≤ (i : ℕ) →
        (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
          (Fin.cast (Fintype.card_fin m).symm i) ≤ 0 := fun i hi ↦ by
      omega
    exact psdRankTrunc_conj_isOrthonormalCols r hP hM htail

private lemma submatrix_mul_submatrix_equiv {m α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix m α ℝ) (B : Matrix α γ ℝ) :
    A.submatrix id e.symm * B.submatrix e.symm id = A * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact e.symm.sum_comp fun a ↦ A i a * B a j

private lemma conj_submatrix_equiv {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : Matrix (Fin n) α ℝ) (M : Matrix α α ℝ) :
    P * M * Pᵀ =
      (P.submatrix id e.symm) * (M.submatrix e.symm e.symm) * (P.submatrix id e.symm)ᵀ := by
  have h1 : (P.submatrix id e.symm) * (M.submatrix e.symm e.symm) =
      (P * M).submatrix id e.symm := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact e.symm.sum_comp fun a ↦ P i a * M a (e.symm j)
  rw [h1]
  have h2 : (P.submatrix id e.symm)ᵀ = Pᵀ.submatrix e.symm id := by
    ext i j; rfl
  rw [h2, submatrix_mul_submatrix_equiv e (P * M) Pᵀ]

private lemma isOrthonormalCols_submatrix_equiv {n : ℕ} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {P : Matrix (Fin n) α ℝ}
    (hP : P.IsOrthonormalCols) : (P.submatrix id e.symm).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hPP := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hP) (e.symm i)) (e.symm j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, e.symm.injective.eq_iff] using hPP

private lemma isSymm_submatrix_equiv {α β : Type*} (e : α ≃ β) {M : Matrix α α ℝ}
    (hM : M.IsSymm) : (M.submatrix e.symm e.symm).IsSymm := by
  ext i j; simpa only [Matrix.transpose_apply, Matrix.submatrix_apply] using
    hM.apply (e.symm i) (e.symm j)

/-- Spectral reduction of `psdRankTrunc r (lowRankTangentProj L B)` to a `(r + r) × (r + r)`
core: given the thin-QR block factorization `Matrix.lowRankTangentProj L B = P * M * Pᵀ` with
`P := Matrix.fromCols U Q` orthonormal-column and `M := Matrix.fromBlocks (Uᵀ * B * U) Rᵀ R 0`
symmetric, reindexing `Fin r ⊕ Fin r ≃ Fin (r + r)` gives `P' := P.submatrix id e.symm` and
`M' := M.submatrix e.symm e.symm` such that:
1. under `∀ i : Fin (r + r), r ≤ i.1 → λ_i(M') ≤ 0`, `psdRankTrunc r (lowRankTangentProj L B) =
   P' * psdRankTrunc r M' * P'ᵀ`;
2. under positive top-`r` eigenvalues with a strict `r / (r + 1)` gap,
   `psdRankTrunc r (lowRankTangentProj L B) = U_next * diagonal lam_next * U_nextᵀ` where
   `U_next := P' * topEigVecs r (by omega) hM'` (`U^{k+1} = [U^k Q] U_{(:,1:r)}`) has
   orthonormal columns and `lam_next := topEigVals r (by omega) hM'`. -/
theorem psdRankTrunc_lowRankTangentProj_eq_block {n r : ℕ}
    {L B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {U Q : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols) (hUQ : Uᵀ * Q = 0)
    (hpos : ∀ j, 0 < lam j) (hL : L = U * Matrix.diagonal lam * Uᵀ)
    (hqr : (1 - U * Uᵀ) * B * U = Q * R) :
    let e := finSumFinEquiv (m := r) (n := r)
    let P' : Matrix (Fin n) (Fin (r + r)) ℝ := (Matrix.fromCols U Q).submatrix id e.symm
    let M' : Matrix (Fin (r + r)) (Fin (r + r)) ℝ :=
      (Matrix.fromBlocks (Uᵀ * B * U) Rᵀ R 0).submatrix e.symm e.symm
    have hM' : M'.IsSymm := by
      refine isSymm_submatrix_equiv e ?_
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
        Matrix.transpose_zero]
      have hUBU : (Uᵀ * B * U)ᵀ = Uᵀ * B * U := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
          Matrix.mul_assoc]
      rw [hUBU]
    P'.IsOrthonormalCols ∧
      ((∀ i : Fin (r + r), r ≤ (i : ℕ) →
        (Matrix.isHermitian_iff_isSymm.mpr hM').eigenvalues₀
          (Fin.cast (Fintype.card_fin (r + r)).symm i) ≤ 0) →
        psdRankTrunc r (Matrix.lowRankTangentProj L B) = P' * psdRankTrunc r M' * P'ᵀ) ∧
      ((∀ j : Fin r, 0 < topEigVals r (by omega) hM' j) →
       (∀ (i j : Fin (r + r)), (i : ℕ) < r → r ≤ (j : ℕ) →
         (Matrix.isHermitian_iff_isSymm.mpr hM').eigenvalues₀
             (Fin.cast (Fintype.card_fin (r + r)).symm j) <
           (Matrix.isHermitian_iff_isSymm.mpr hM').eigenvalues₀
             (Fin.cast (Fintype.card_fin (r + r)).symm i)) →
       let U_next := P' * topEigVecs r (by omega) hM'
       let lam_next := topEigVals r (by omega) hM'
       psdRankTrunc r (Matrix.lowRankTangentProj L B) = P' * psdRankTrunc r M' * P'ᵀ ∧
         U_next.IsOrthonormalCols ∧
         psdRankTrunc r (Matrix.lowRankTangentProj L B) =
           U_next * Matrix.diagonal lam_next * U_nextᵀ) := by
  intro e P' M' hM'
  have hP : (Matrix.fromCols U Q).IsOrthonormalCols := isOrthonormalCols_fromCols hU hQ hUQ
  have hP' : P'.IsOrthonormalCols := isOrthonormalCols_submatrix_equiv e hP
  have hproj : Matrix.lowRankTangentProj L B = P' * M' * P'ᵀ := by
    rw [lowRankTangentProj_eq_fromCols_fromBlocks hB hU hpos hL hqr,
      conj_submatrix_equiv e]
  refine ⟨hP', ?_, ?_⟩
  · intro htail
    rw [hproj]
    exact psdRankTrunc_conj_isOrthonormalCols r hP' hM' htail
  · intro hM'_pos hgap
    have hred : psdRankTrunc r (Matrix.lowRankTangentProj L B) = P' * psdRankTrunc r M' * P'ᵀ := by
      rw [hproj]
      exact psdRankTrunc_conj_isOrthonormalCols_of_pos_gap r (by omega) hP' hM' hM'_pos hgap
    refine ⟨hred, ?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff]
      let V := topEigVecs r (by omega) hM'
      have hV : Vᵀ * V = 1 :=
        Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_topEigVecs r (by omega) hM')
      calc (P' * V)ᵀ * (P' * V)
          = Vᵀ * (P'ᵀ * P') * V := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Vᵀ * V := by rw [Matrix.isOrthonormalCols_iff.mp hP', Matrix.mul_one]
        _ = 1 := hV
    · rw [hred, psdRankTrunc_eq_topEigVecs_mul r (by omega) hM' fun j ↦ (hM'_pos j).le]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end AppendixAImplementation

end Papers.arxiv_2501_02208

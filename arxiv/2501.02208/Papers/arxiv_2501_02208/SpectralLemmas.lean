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
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.Analysis.Matrix.SparsityNorm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral, Tangent-Space, and Row-Norm Lemmas for RMDS-AAP

Develops the auxiliary spectral, tangent-projection, and mixed-norm estimates needed for the
convergence analysis of RMDS-AAP:

1. **Centering matrix $J$ and nullspace preservation**: exact spectral norm $\|J\|_2 = 1$ for
   $n \ge 2$ (alongside $\|J_1\|_2 = 0$ at $n = 1$), annihilation of constant vectors by
   eigenvector columns of $L$, $JU^\star = U^\star$, nullspace preservation for PSD rank
   truncation, tangent projection, and every symmetric RMDS-AAP iterate $L^k$, and the
   $(2,\infty)$-norm bound $\|JZ\|_{2,\infty} \le 2\|Z\|_{2,\infty}$.
2. **Tangent-space operator norm bound**: sharp Hilbert-space contraction
   $\|\mathcal{P}_T(Z)\|_2 \le \sqrt{3/2}\|Z\|_2 \le \frac{4}{3}\|Z\|_2$ for symmetric $L$.
3. **Tangent-space curvature bound and erratum witness**: computation of `minPosSingularValue`
   for rank-$r$ SPD factorizations, the corrected Wei–Cai–Chan–Leung curvature bound with
   $\lambda_r^\star$ denominator, and an explicit $3 \times 3$ counterexample showing the printed
   $\lambda_1^\star$ denominator fails even well within the local ball.
4. **Square-root commutator bound**: Schmitt's Sylvester-type estimate for
   $\|G\Lambda^{1/2} - \Lambda^{1/2}G\|_2$ in terms of $\|\Lambda G - G\Lambda\|_2$.
5. **Row $(2,\infty)$, diagonal, and entrywise infinity bounds**: submultiplicativity, orthogonal
   invariance, $\alpha$-sparse row-norm bounds, Gram entrywise bounds, and exact spectral norms
   of diagonal matrices and their inverses.

## Source correspondence

- `main.tex` (arXiv:2501.02208v1):
  Section 4.1 (`lem:J`, `lem:T_diff`, `lem:T_op`),
  Section 4.2–4.3 (nullspace preservation of $L^k$), Section 4.4 (Schmitt bound),
  and Appendix B.3 (`sec:proof_J`).

Note: `lem_T_diff_printed_counterexample` and its centered $4 \times 4$ counterpart
`lem_T_diff_centered_counterexample` refute the printed $\lambda_1^\star$ denominator in
`main.tex:283` (Lemma 8), confirming the true denominator is $\lambda_r^\star$.
-/

public section

namespace Papers.arxiv_2501_02208

open Matrix
open scoped InnerProductSpace

/-! ### Centering Matrix $J$ and Nullspace Preservation (`lem:J`) -/

section CenteringAndNullspace

/-- For `2 ≤ n`, the centering matrix `centeringMatrix n` has spectral norm `1`. -/
theorem spectralNorm_centeringMatrix_eq_one {n : ℕ} (hn : 2 ≤ n) :
    Matrix.spectralNorm (centeringMatrix n) = 1 := by
  refine le_antisymm (spectralNorm_centeringMatrix_le_one (by omega)) ?_
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦
      if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then -1 else 0)
  have hsum : ∑ j : Fin n, w.ofLp j = 0 := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hrest : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i0 → j ≠ i1 → w.ofLp j = 0 := by
      intro j _ hj0 hj1
      have hv0 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hv1 : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      simp [w, hv0, hv1]
    have hpair : ∑ j : Fin n, w.ofLp j = w.ofLp i0 + w.ofLp i1 := by
      rw [← Finset.add_sum_erase Finset.univ w.ofLp (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) w.ofLp
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      have hzero : ∑ j ∈ (Finset.univ.erase i0).erase i1, w.ofLp j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hrest j (Finset.mem_univ j)
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
      rw [hzero, add_zero]
    have hw0 : w.ofLp i0 = 1 := by simp [w, i0]
    have hw1 : w.ofLp i1 = -1 := by simp [w, i1]
    rw [hpair, hw0, hw1, add_neg_cancel]
  have hfix : (centeringMatrix n).toEuclideanLin w = w := by
    apply WithLp.ofLp_injective 2
    ext i
    change (centeringMatrix n *ᵥ w.ofLp) i = w.ofLp i
    simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  have hnorm_sq : 0 < ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let i0 : Fin n := ⟨0, by omega⟩
    have hi0 : 0 < ‖w.ofLp i0‖ ^ 2 := by simp [w, i0]
    exact lt_of_lt_of_le hi0 (Finset.single_le_sum
      (f := fun k : Fin n ↦ ‖w.ofLp k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0))
  have hnorm_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (centeringMatrix n) w
  rw [hfix] at hle
  exact (le_mul_iff_one_le_left hnorm_pos).mp hle

/-- Boundary witness at `n = 1`: `centeringMatrix 1 = 0`, so its spectral norm is `0` rather
than `1`. -/
theorem spectralNorm_centeringMatrix_fin_one :
    Matrix.spectralNorm (centeringMatrix 1) = 0 := by
  have h0 : centeringMatrix 1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [h0, Matrix.spectralNorm_zero]

/-- If `L = U * diagonal lam * Uᵀ` with orthonormal columns `U`, positive eigenvalues `lam`,
and `L *ᵥ 1 = 0`, then `1 ᵥ* U = 0`. -/
theorem ones_vecMul_of_eq_mul_diagonal {n r : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hlam : ∀ j, 0 < lam j)
    (hL : L = U * Matrix.diagonal lam * Uᵀ)
    (h1 : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    (fun _ ↦ (1 : ℝ)) ᵥ* U = 0 := by
  have hUL : Uᵀ * L = Matrix.diagonal lam * Uᵀ := by
    rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
  have hdiag : Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hUL, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  ext j
  have hj := congrFun hdiag j
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hj
  have hmul : (Uᵀ *ᵥ (fun _ ↦ (1 : ℝ))) j = 0 := (mul_eq_zero.mp hj).resolve_left (hlam j).ne'
  rw [← Matrix.mulVec_transpose]
  exact hmul

/-- If `1 ᵥ* U = 0`, then `centeringMatrix n * U = U` for `1 ≤ n`. -/
theorem centeringMatrix_mul_of_ones_vecMul {n r : ℕ} (_hn : 1 ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ} (h1 : (fun _ ↦ (1 : ℝ)) ᵥ* U = 0) :
    centeringMatrix n * U = U := by
  ext i j
  have hj := congrFun h1 j
  simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at hj
  simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    hj, mul_zero, sub_zero]

/-- If `L = U * diagonal lam * Uᵀ` with `U.IsOrthonormalCols`, positive `lam`, and
`L *ᵥ 1 = 0`, then `centeringMatrix n * U = U`. -/
theorem centeringMatrix_mul_of_eq_mul_diagonal {n r : ℕ} (hn : 1 ≤ n)
    {L : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hlam : ∀ j, 0 < lam j)
    (hL : L = U * Matrix.diagonal lam * Uᵀ)
    (h1 : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    centeringMatrix n * U = U :=
  centeringMatrix_mul_of_ones_vecMul hn (ones_vecMul_of_eq_mul_diagonal hU hlam hL h1)

/-- Rank-`r` PSD truncation preserves the nullspace vector `1`: for symmetric `Z` with
`Z *ᵥ 1 = 0`, `psdRankTrunc r Z *ᵥ 1 = 0`. -/
theorem psdRankTrunc_mulVec_ones {n : ℕ} (r : ℕ) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) (h1 : Z *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    psdRankTrunc r Z *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [psdRankTrunc_eq_sum r hZ, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hir
  · set lam_i : ℝ := (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm i)
    by_cases hpos : 0 < lam_i
    · have hdot : orderedEigVec hZ i ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
        have hmu : lam_i * (orderedEigVec hZ i ⬝ᵥ (fun _ ↦ (1 : ℝ))) = 0 := by
          calc lam_i * (orderedEigVec hZ i ⬝ᵥ (fun _ ↦ (1 : ℝ)))
              = (lam_i • orderedEigVec hZ i) ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
                  simp [dotProduct, Finset.mul_sum]
            _ = (Z *ᵥ orderedEigVec hZ i) ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
                  rw [mulVec_orderedEigVec hZ i]
            _ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (Z *ᵥ orderedEigVec hZ i) := dotProduct_comm _ _
            _ = ((fun _ ↦ (1 : ℝ)) ᵥ* Z) ⬝ᵥ orderedEigVec hZ i := Matrix.dotProduct_mulVec _ _ _
            _ = (Zᵀ *ᵥ (fun _ ↦ (1 : ℝ))) ⬝ᵥ orderedEigVec hZ i := by
                  rw [Matrix.mulVec_transpose]
            _ = 0 := by rw [hZ.eq, h1, zero_dotProduct]
        exact (mul_eq_zero.mp hmu).resolve_left hpos.ne'
      rw [Matrix.smul_mulVec]
      ext a
      have ha : (Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i) *ᵥ
          (fun _ ↦ (1 : ℝ))) a = orderedEigVec hZ i a * (orderedEigVec hZ i ⬝ᵥ (fun _ ↦ 1)) := by
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum]
      simp [ha, hdot]
    · have hmax : max lam_i 0 = 0 := max_eq_right (not_lt.mp hpos)
      simp [hmax]
  · simp

/-- Low-rank tangent projection preserves the nullspace vector `1`: if `L` is symmetric with
`L *ᵥ 1 = 0` and `B *ᵥ 1 = 0`, then `lowRankTangentProj L B *ᵥ 1 = 0`. -/
theorem lowRankTangentProj_mulVec_ones {n : ℕ} {L B : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hB1 : B *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    Matrix.lowRankTangentProj L B *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  let ones : Fin n → ℝ := fun _ ↦ 1
  let onesE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ones
  have hmem_orth : onesE ∈ (LinearMap.range L.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    have hadj : LinearMap.adjoint L.toEuclideanLin = L.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        (Matrix.isHermitian_iff_isSymm.mpr hL).eq]
    have hLones : L.toEuclideanLin onesE = 0 := by
      apply WithLp.ofLp_injective 2
      exact hL1
    calc ⟪L.toEuclideanLin x, onesE⟫_ℝ
        = ⟪x, LinearMap.adjoint L.toEuclideanLin onesE⟫_ℝ :=
          (LinearMap.adjoint_inner_right L.toEuclideanLin x onesE).symm
      _ = ⟪x, L.toEuclideanLin onesE⟫_ℝ := by rw [hadj]
      _ = 0 := by rw [hLones, inner_zero_right]
  have hcol1 : Matrix.colProj L *ᵥ ones = 0 := by
    have hproj0 : (LinearMap.range L.toEuclideanLin).starProjection onesE = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (u := onesE)
        (K := LinearMap.range L.toEuclideanLin) (Submodule.zero_mem _)
        (by simpa only [sub_zero] using hmem_orth)
    have hlin : (Matrix.colProj L).toEuclideanLin onesE = 0 := by
      rw [Matrix.toEuclideanLin_colProj]
      exact hproj0
    exact congrArg WithLp.ofLp hlin
  have hrow1 : Matrix.rowProj L *ᵥ ones = 0 := by
    rw [Matrix.rowProj_def, (Matrix.isHermitian_iff_isSymm.mpr hL).eq]
    exact hcol1
  rw [Matrix.lowRankTangentProj_def, Matrix.sub_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change Matrix.colProj L *ᵥ (B *ᵥ ones) + B *ᵥ (Matrix.rowProj L *ᵥ ones) -
    (Matrix.colProj L * B) *ᵥ (Matrix.rowProj L *ᵥ ones) = 0
  rw [hB1, hrow1, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, sub_zero]

/-- Every RMDS-AAP low-rank iterate `rmdsL D r ξ0 γ k` annihilates the constant vector `1` when
`1 ≤ n` and `D` is symmetric. -/
theorem rmdsL_mulVec_ones {n : ℕ} (hn : 1 ≤ n) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    rmdsL D r ξ0 γ k *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  induction k with
  | zero => rw [rmdsL_zero, Matrix.zero_mulVec]
  | succ k ih =>
      cases k with
      | zero =>
          rw [rmdsL_one]
          have hSsymm : (rmdsS D r ξ0 γ 0).IsSymm := rmdsS_isSymm hD r ξ0 γ 0
          exact psdRankTrunc_mulVec_ones r (opB_isSymm (hD.sub hSsymm)) (opB_mulVec_ones hn _)
      | succ k =>
          rw [rmdsL_succ_succ]
          set Lprev := rmdsL D r ξ0 γ (k + 1)
          set Sprev := rmdsS D r ξ0 γ (k + 1)
          set B := opB (D - Sprev)
          have hLsymm : Lprev.IsSymm := rmdsL_isSymm D r ξ0 γ (k + 1)
          have hSsymm : Sprev.IsSymm := rmdsS_isSymm hD r ξ0 γ (k + 1)
          have hBsymm : B.IsSymm := opB_isSymm (hD.sub hSsymm)
          have hB1 : B *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := opB_mulVec_ones hn _
          have hPsymm : (Matrix.lowRankTangentProj Lprev B).IsSymm := by
            change (Matrix.lowRankTangentProj Lprev B)ᵀ = Matrix.lowRankTangentProj Lprev B
            have hconj := Matrix.conjTranspose_lowRankTangentProj Lprev B
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hLsymm.eq, hBsymm.eq]
              using hconj
          exact psdRankTrunc_mulVec_ones r hPsymm (lowRankTangentProj_mulVec_ones hLsymm ih hB1)

/-- Centering increases the $(2,\infty)$ row norm by at most a factor of `2`. -/
theorem maxRowEuclideanNorm_centeringMatrix_mul_le {n r : ℕ} (hn : 1 ≤ n)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    (centeringMatrix n * Z).maxRowEuclideanNorm ≤ 2 * Z.maxRowEuclideanNorm := by
  have hrhs : 0 ≤ 2 * Z.maxRowEuclideanNorm :=
    mul_nonneg (by norm_num) Z.maxRowEuclideanNorm_nonneg
  refine (Matrix.maxRowEuclideanNorm_le_iff _ hrhs).mpr fun i ↦ ?_
  rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 ((centeringMatrix n * Z) i))]
  have hrow : WithLp.toLp 2 ((centeringMatrix n * Z) i) =
      WithLp.toLp 2 (Z i) - (1 / (n : ℝ)) • ∑ k : Fin n, WithLp.toLp 2 (Z k) := by
    apply WithLp.ofLp_injective 2
    ext j
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, centeringMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    congr 2
    rw [WithLp.ofLp_sum]
    exact (Finset.sum_apply j Finset.univ fun k ↦ Z k).symm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  calc ‖WithLp.toLp 2 ((centeringMatrix n * Z) i)‖
      = ‖WithLp.toLp 2 (Z i) - (1 / (n : ℝ)) • ∑ k : Fin n, WithLp.toLp 2 (Z k)‖ := by rw [hrow]
    _ ≤ ‖WithLp.toLp 2 (Z i)‖ + ‖(1 / (n : ℝ)) • ∑ k : Fin n, WithLp.toLp 2 (Z k)‖ :=
        norm_sub_le _ _
    _ = ‖WithLp.toLp 2 (Z i)‖ + (1 / (n : ℝ)) * ‖∑ k : Fin n, WithLp.toLp 2 (Z k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ Z.maxRowEuclideanNorm + (1 / (n : ℝ)) * ∑ k : Fin n, ‖WithLp.toLp 2 (Z k)‖ := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
        rw [PiLp.norm_eq_of_L2]
        exact Z.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
    _ ≤ Z.maxRowEuclideanNorm + (1 / (n : ℝ)) * ∑ _k : Fin n, Z.maxRowEuclideanNorm := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity))
        rw [PiLp.norm_eq_of_L2]
        exact Z.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm k
    _ = 2 * Z.maxRowEuclideanNorm := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn0]
        ring

end CenteringAndNullspace

/-! ### Tangent-Space Operator Norm Bound (`lem:T_op`) -/

section TangentOperatorNorm

/-- Sharp spectral operator norm bound on the low-rank tangent projection:
`‖lowRankTangentProj L Z‖₂ ≤ √(3/2) ‖Z‖₂`. -/
theorem spectralNorm_lowRankTangentProj_le_sqrt_three_div_two {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (_hL : L.IsSymm) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (Matrix.lowRankTangentProj L Z) ≤
      Real.sqrt (3 / 2) * Matrix.spectralNorm Z := by
  have hcoeff : 0 ≤ Real.sqrt (3 / 2) * Matrix.spectralNorm Z :=
    mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg Z)
  refine (Matrix.spectralNorm_le_iff hcoeff).mpr fun x ↦ ?_
  set P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.range L.toEuclideanLin).starProjection
  set Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.range Lᴴ.toEuclideanLin).starProjection
  let Zop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap Z.toEuclideanLin
  have hPop : (Matrix.colProj L).toEuclideanLin = (P : _ →ₗ[ℝ] _) :=
    Matrix.toEuclideanLin_colProj L
  have hQop : (Matrix.rowProj L).toEuclideanLin = (Q : _ →ₗ[ℝ] _) := by
    rw [Matrix.rowProj_def]
    exact Matrix.toEuclideanLin_colProj Lᴴ
  let u : EuclideanSpace ℝ (Fin n) := Q x
  let v : EuclideanSpace ℝ (Fin n) := x - Q x
  have hux : u + v = x := by simp [u, v]
  have huv_orth : ⟪u, v⟫_ℝ = 0 := by
    dsimp [u, v]
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero x (Q x) (Submodule.starProjection_apply_mem _ x)
  have hnorm_uv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
    have hsq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real u v
    rw [hux, huv_orth, mul_zero, add_zero] at hsq
    exact hsq.symm
  have hsplit (y : EuclideanSpace ℝ (Fin n)) :
      ‖P y‖ ^ 2 + ‖y - P y‖ ^ 2 = ‖y‖ ^ 2 := by
    have horth : ⟪P y, y - P y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero y (P y) (Submodule.starProjection_apply_mem _ y)
    have hsq := norm_add_sq_real (P y) (y - P y)
    rw [add_sub_cancel, horth, mul_zero, add_zero] at hsq
    exact hsq.symm
  have hT_eval : (Matrix.lowRankTangentProj L Z).toEuclideanLin x =
      P (Zop x) + (Zop u - P (Zop u)) := by
    rw [Matrix.lowRankTangentProj_eq_add_one_sub_colProj]
    have hm1 : (Matrix.colProj L * Z).toEuclideanLin x = P (Zop x) := by
      have h : (Matrix.colProj L * Z).toEuclideanLin x =
          (Matrix.colProj L).toEuclideanLin (Z.toEuclideanLin x) := by
        apply WithLp.ofLp_injective 2
        change (Matrix.colProj L * Z) *ᵥ x.ofLp = Matrix.colProj L *ᵥ (Z *ᵥ x.ofLp)
        rw [Matrix.mulVec_mulVec]
      rw [h, hPop]
      rfl
    have hm2 : ((1 - Matrix.colProj L) * Z * Matrix.rowProj L).toEuclideanLin x =
        Zop u - P (Zop u) := by
      have h : ((1 - Matrix.colProj L) * Z * Matrix.rowProj L).toEuclideanLin x =
          (1 - Matrix.colProj L).toEuclideanLin
            (Z.toEuclideanLin ((Matrix.rowProj L).toEuclideanLin x)) := by
        apply WithLp.ofLp_injective 2
        change ((1 - Matrix.colProj L) * Z * Matrix.rowProj L) *ᵥ x.ofLp =
          (1 - Matrix.colProj L) *ᵥ (Z *ᵥ (Matrix.rowProj L *ᵥ x.ofLp))
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hQx : (Matrix.rowProj L).toEuclideanLin x = u := by
        rw [hQop]; rfl
      have h1sub (y : EuclideanSpace ℝ (Fin n)) :
          (1 - Matrix.colProj L).toEuclideanLin y = y - (Matrix.colProj L).toEuclideanLin y := by
        apply WithLp.ofLp_injective 2
        change (1 - Matrix.colProj L) *ᵥ y.ofLp = y.ofLp - Matrix.colProj L *ᵥ y.ofLp
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [h, hQx, h1sub, hPop]
      rfl
    have hadd :
        (Matrix.colProj L * Z + (1 - Matrix.colProj L) * Z * Matrix.rowProj L).toEuclideanLin x =
          (Matrix.colProj L * Z).toEuclideanLin x +
            ((1 - Matrix.colProj L) * Z * Matrix.rowProj L).toEuclideanLin x := by
      apply WithLp.ofLp_injective 2
      change (Matrix.colProj L * Z + (1 - Matrix.colProj L) * Z * Matrix.rowProj L) *ᵥ x.ofLp =
        (Matrix.colProj L * Z) *ᵥ x.ofLp + ((1 - Matrix.colProj L) * Z * Matrix.rowProj L) *ᵥ x.ofLp
      rw [Matrix.add_mulVec]
    rw [hadd, hm1, hm2]
  have hT_sq : ‖(Matrix.lowRankTangentProj L Z).toEuclideanLin x‖ ^ 2 =
      ‖P (Zop x)‖ ^ 2 + ‖Zop u - P (Zop u)‖ ^ 2 := by
    have horth : ⟪P (Zop x), Zop u - P (Zop u)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero (Zop u) (P (Zop x))
        (Submodule.starProjection_apply_mem _ _)
    rw [hT_eval, norm_add_sq_real, horth, mul_zero, add_zero]
  have hZx_bound : ‖P (Zop x)‖ ^ 2 ≤ Matrix.spectralNorm Z ^ 2 * ‖x‖ ^ 2 := by
    have h1 : ‖P (Zop x)‖ ≤ ‖Zop x‖ :=
      (LinearMap.range L.toEuclideanLin).norm_starProjection_apply_le _
    have h2 : ‖Zop x‖ ≤ Matrix.spectralNorm Z * ‖x‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm Z x
    have h3 : ‖P (Zop x)‖ ≤ Matrix.spectralNorm Z * ‖x‖ := h1.trans h2
    calc ‖P (Zop x)‖ ^ 2 ≤ (Matrix.spectralNorm Z * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = Matrix.spectralNorm Z ^ 2 * ‖x‖ ^ 2 := by ring
  have hZuv_bound : ‖P (Zop x)‖ ^ 2 ≤ 2 * ‖P (Zop u)‖ ^ 2 + 2 * ‖P (Zop v)‖ ^ 2 := by
    have hP_add : P (Zop x) = P (Zop u) + P (Zop v) := by
      rw [← hux, map_add, map_add]
    have htri : ‖P (Zop u) + P (Zop v)‖ ≤ ‖P (Zop u)‖ + ‖P (Zop v)‖ := norm_add_le _ _
    have hsq : (‖P (Zop u) + P (Zop v)‖) ^ 2 ≤ (‖P (Zop u)‖ + ‖P (Zop v)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [← hP_add] at hsq
    nlinarith [sq_nonneg (‖P (Zop u)‖ - ‖P (Zop v)‖)]
  have hZu_bound : ‖P (Zop u)‖ ^ 2 + ‖Zop u - P (Zop u)‖ ^ 2 ≤
      Matrix.spectralNorm Z ^ 2 * ‖u‖ ^ 2 := by
    rw [hsplit (Zop u)]
    have h2 : ‖Zop u‖ ≤ Matrix.spectralNorm Z * ‖u‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm Z u
    calc ‖Zop u‖ ^ 2 ≤ (Matrix.spectralNorm Z * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = Matrix.spectralNorm Z ^ 2 * ‖u‖ ^ 2 := by ring
  have hZv_bound : ‖P (Zop v)‖ ^ 2 ≤ Matrix.spectralNorm Z ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖P (Zop v)‖ ≤ ‖Zop v‖ :=
      (LinearMap.range L.toEuclideanLin).norm_starProjection_apply_le _
    have h2 : ‖Zop v‖ ≤ Matrix.spectralNorm Z * ‖v‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm Z v
    calc ‖P (Zop v)‖ ^ 2 ≤ (Matrix.spectralNorm Z * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      _ = Matrix.spectralNorm Z ^ 2 * ‖v‖ ^ 2 := by ring
  have hfinal_sq : ‖(Matrix.lowRankTangentProj L Z).toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (3 / 2) * Matrix.spectralNorm Z * ‖x‖) ^ 2 := by
    have hsq32 : Real.sqrt (3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
    calc ‖(Matrix.lowRankTangentProj L Z).toEuclideanLin x‖ ^ 2
        = ‖P (Zop x)‖ ^ 2 + ‖Zop u - P (Zop u)‖ ^ 2 := hT_sq
      _ = (1 / 2 : ℝ) * ‖P (Zop x)‖ ^ 2 + (1 / 2 : ℝ) * ‖P (Zop x)‖ ^ 2 +
            ‖Zop u - P (Zop u)‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * (Matrix.spectralNorm Z ^ 2 * ‖x‖ ^ 2) +
            (1 / 2 : ℝ) * (2 * ‖P (Zop u)‖ ^ 2 + 2 * ‖P (Zop v)‖ ^ 2) +
            ‖Zop u - P (Zop u)‖ ^ 2 := by linarith
      _ = (1 / 2 : ℝ) * (Matrix.spectralNorm Z ^ 2 * ‖x‖ ^ 2) +
            (‖P (Zop u)‖ ^ 2 + ‖Zop u - P (Zop u)‖ ^ 2) + ‖P (Zop v)‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * (Matrix.spectralNorm Z ^ 2 * ‖x‖ ^ 2) +
            Matrix.spectralNorm Z ^ 2 * ‖u‖ ^ 2 + Matrix.spectralNorm Z ^ 2 * ‖v‖ ^ 2 := by
          linarith
      _ = (1 / 2 : ℝ) * (Matrix.spectralNorm Z ^ 2 * ‖x‖ ^ 2) +
            Matrix.spectralNorm Z ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      _ = (3 / 2 : ℝ) * Matrix.spectralNorm Z ^ 2 * ‖x‖ ^ 2 := by rw [hnorm_uv]; ring
      _ = (Real.sqrt (3 / 2) * Matrix.spectralNorm Z * ‖x‖) ^ 2 := by
          rw [mul_pow, mul_pow, hsq32]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcoeff (norm_nonneg x))).mp hfinal_sq

/-- Spectral norm bound `‖lowRankTangentProj L Z‖₂ ≤ (4/3) ‖Z‖₂` for symmetric `L`. -/
theorem spectralNorm_lowRankTangentProj_le {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (Matrix.lowRankTangentProj L Z) ≤ (4 / 3 : ℝ) * Matrix.spectralNorm Z := by
  have hsqrt : Real.sqrt (3 / 2) ≤ (4 / 3 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact (spectralNorm_lowRankTangentProj_le_sqrt_three_div_two hL Z).trans
    (mul_le_mul_of_nonneg_right hsqrt (Matrix.spectralNorm_nonneg Z))

end TangentOperatorNorm

/-! ### Tangent-Space Curvature Bound and Erratum Counterexample (`lem:T_diff`) -/

section TangentCurvature

/-- For `L = U * diagonal lam * Uᵀ` with `1 ≤ r`, `U.IsOrthonormalCols`, `Antitone lam`, and
`∀ j, 0 < lam j`, the smallest positive singular value of `L` is `lam ⟨r - 1, _⟩`. -/
theorem minPosSingularValue_of_eq_mul_diagonal {n r : ℕ} (hr : 1 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hpos : ∀ j, 0 < lam j)
    (hL : L = U * Matrix.diagonal lam * Uᵀ) :
    L.minPosSingularValue = lam ⟨r - 1, by omega⟩ := by
  have hrk : L.rank = r := by
    have h1 : (U * Matrix.diagonal lam * Uᵀ).rank = (Matrix.diagonal lam).rank := by
      rw [Matrix.mul_assoc, hU.rank_mul_left, ← Matrix.rank_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, hU.rank_mul_left, Matrix.rank_transpose]
    rw [hL, h1, Matrix.rank_diagonal]
    have huniv : Fintype.card {j : Fin r // lam j ≠ 0} = Fintype.card (Fin r) :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun j ↦ (hpos j).ne')
    exact huniv.trans (Fintype.card_fin r)
  have hsing : L.singularValue (r - 1) = (Matrix.diagonal lam).singularValue (r - 1) := by
    rw [hL, hU.singularValue_mul_transpose_right (U * Matrix.diagonal lam) (r - 1),
      hU.singularValue_mul_left (Matrix.diagonal lam) (r - 1)]
  have hdiag : (Matrix.diagonal lam).singularValue (r - 1) = lam ⟨r - 1, by omega⟩ := by
    let e := EuclideanSpace.basisFun (Fin r) ℝ
    have hanti_norm : Antitone fun k : Fin r ↦ ‖lam (Equiv.refl (Fin r) k)‖ := by
      intro a b hab
      simp only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_pos (hpos _)]
      exact hanti hab
    have hs := Matrix.singularValues_toLin_diagonal e lam (Equiv.refl (Fin r)) hanti_norm
      ⟨r - 1, by omega⟩
    have hlin : Matrix.toEuclideanLin (Matrix.diagonal lam) =
        Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal lam) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [Matrix.singularValue_def, hlin]
    simpa [Real.norm_eq_abs, abs_of_pos (hpos ⟨r - 1, by omega⟩)] using hs
  rw [Matrix.minPosSingularValue_def, hrk]
  change L.singularValue (r - 1) = lam ⟨r - 1, by omega⟩
  rw [hsing, hdiag]

/-- Tangent-space curvature bound with the smallest positive eigenvalue denominator
`lamstar ⟨r - 1, _⟩`. -/
theorem spectralNorm_sub_lowRankTangentProj_le {n r : ℕ} (hr : 1 ≤ r)
    (L : Matrix (Fin n) (Fin n) ℝ)
    {Lstar : Matrix (Fin n) (Fin n) ℝ} {Ustar : Matrix (Fin n) (Fin r) ℝ}
    {lamstar : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar)
    (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ) :
    Matrix.spectralNorm (Lstar - Matrix.lowRankTangentProj L Lstar) ≤
      Matrix.spectralNorm (L - Lstar) ^ 2 / lamstar ⟨r - 1, by omega⟩ := by
  have hmin : Lstar.minPosSingularValue = lamstar ⟨r - 1, by omega⟩ :=
    minPosSingularValue_of_eq_mul_diagonal hr hUstar hanti hpos hLstar
  have hrank_pos : 0 < Lstar.rank :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mp (hmin ▸ hpos ⟨r - 1, by omega⟩)
  simpa only [Matrix.spectralNorm_eq_l2OpNorm, hmin] using
    Matrix.norm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue L (X := Lstar) hrank_pos

private noncomputable def c4Frame : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 0, 2 => 1 / 2
    | 1, 0 => 1 / 2
    | 1, 1 => -1 / 2
    | 1, 2 => -1 / 2
    | 2, 0 => -1 / 2
    | 2, 1 => 1 / 2
    | 2, 2 => -1 / 2
    | 3, 0 => -1 / 2
    | 3, 1 => -1 / 2
    | 3, 2 => 1 / 2
    | _, _ => 0

private lemma lem_T_diff_3x3_core :
    ∃ (L Lstar : Matrix (Fin 3) (Fin 3) ℝ)
      (U Ustar : Matrix (Fin 3) (Fin 2) ℝ)
      (lam lamstar svec : Fin 2 → ℝ),
      U.IsOrthonormalCols ∧ Ustar.IsOrthonormalCols ∧
      Antitone lam ∧ Antitone lamstar ∧
      (∀ j, 0 < lam j) ∧ (∀ j, 0 < lamstar j) ∧
      (∀ j, svec j * svec j = lamstar j) ∧
      IsIncoherent (c4Frame * Ustar) 1 ∧
      L = U * Matrix.diagonal lam * Uᵀ ∧
      Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧
      Matrix.spectralNorm (L - Lstar) < (1 / 2 : ℝ) * lamstar ⟨1, by decide⟩ ∧
      Matrix.spectralNorm (Lstar - Matrix.lowRankTangentProj L Lstar) >
        Matrix.spectralNorm (L - Lstar) ^ 2 / lamstar ⟨0, by decide⟩ := by
  let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 12 / 13; 0, 5 / 13]
  let Ustar : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let lam : Fin 2 → ℝ := ![100, 1]
  let lamstar : Fin 2 → ℝ := ![100, 1]
  let svec : Fin 2 → ℝ := ![10, 1]
  let L : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal lam * Uᵀ
  let Lstar : Matrix (Fin 3) (Fin 3) ℝ := Ustar * Matrix.diagonal lamstar * Ustarᵀ
  have hL_mat : L = !![100, 0, 0; 0, 144 / 169, 60 / 169; 0, 60 / 169, 25 / 169] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, U, lam, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hLstar_mat : Lstar = !![100, 0, 0; 0, 1, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Lstar, Ustar, lamstar, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hUU_mat : U * Uᵀ = !![1, 0, 0; 0, 144 / 169, 60 / 169; 0, 60 / 169, 25 / 169] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdiff_mat : L - Lstar =
      !![0, 0, 0; 0, -25 / 169, 60 / 169; 0, 60 / 169, 25 / 169] := by
    rw [hL_mat, hLstar_mat]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp
    norm_num
  have hnorm_le : Matrix.spectralNorm (L - Lstar) ≤ 5 / 13 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 : ((L - Lstar).toEuclideanLin x).ofLp 0 = 0 := by
      change ((L - Lstar) *ᵥ x.ofLp) 0 = 0
      rw [hdiff_mat]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : ((L - Lstar).toEuclideanLin x).ofLp 1 =
        (-25 / 169 : ℝ) * x.ofLp 1 + (60 / 169 : ℝ) * x.ofLp 2 := by
      change ((L - Lstar) *ᵥ x.ofLp) 1 = _
      rw [hdiff_mat]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : ((L - Lstar).toEuclideanLin x).ofLp 2 =
        (60 / 169 : ℝ) * x.ofLp 1 + (25 / 169 : ℝ) * x.ofLp 2 := by
      change ((L - Lstar) *ᵥ x.ofLp) 2 = _
      rw [hdiff_mat]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (x.ofLp 0)]
  have hPUstar :
      c4Frame * Ustar = !![1 / 2, 1 / 2; 1 / 2, -1 / 2; -1 / 2, 1 / 2; -1 / 2, -1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c4Frame, Ustar, Matrix.mul_apply, Fin.sum_univ_three]
  have hinc : IsIncoherent (c4Frame * Ustar) 1 := by
    rw [isIncoherent_def, hPUstar]
    refine (Matrix.maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    refine Real.sqrt_le_sqrt ?_
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  refine ⟨L, Lstar, U, Ustar, lam, lamstar, svec,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinc, rfl, rfl, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [U, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ustar, Matrix.mul_apply, Fin.sum_univ_three]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lamstar] at hij ⊢
  · intro j; fin_cases j <;> simp [lam]
  · intro j; fin_cases j <;> simp [lamstar]
  · intro j; fin_cases j <;> simp [svec, lamstar]; norm_num
  · have hlt : (5 / 13 : ℝ) < (1 / 2 : ℝ) * lamstar ⟨1, by decide⟩ := by
      simp [lamstar]; norm_num
    exact hnorm_le.trans_lt hlt
  · have hU_orth : U.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]
      ext i j
      fin_cases i <;> fin_cases j
      all_goals simp [U, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    have hlam_pos : ∀ j, 0 < lam j := fun j ↦ by fin_cases j <;> simp [lam]
    have hproj : Matrix.lowRankTangentProj L Lstar =
        U * Uᵀ * Lstar + Lstar * U * Uᵀ - U * Uᵀ * Lstar * U * Uᵀ :=
      lowRankTangentProj_eq_proj_formula hU_orth hlam_pos rfl
    have hsub_eq : Lstar - Matrix.lowRankTangentProj L Lstar =
        (1 - U * Uᵀ) * Lstar * (1 - U * Uᵀ) := by
      rw [hproj]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    let Pperp : Matrix (Fin 3) (Fin 3) ℝ := 1 - U * Uᵀ
    have hPperp_mat : Pperp = !![0, 0, 0; 0, 25 / 169, -60 / 169; 0, -60 / 169, 144 / 169] := by
      dsimp [Pperp]
      rw [hUU_mat]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hsub_mat : Lstar - Matrix.lowRankTangentProj L Lstar =
        !![0, 0, 0; 0, 625 / 28561, -1500 / 28561; 0, -1500 / 28561, 3600 / 28561] := by
      rw [hsub_eq]
      change Pperp * Lstar * Pperp = _
      rw [hPperp_mat, hLstar_mat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -5 / 13, 12 / 13]
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, Fin.sum_univ_three]
      norm_num
    have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hw_eval : (Lstar - Matrix.lowRankTangentProj L Lstar).toEuclideanLin w =
        (25 / 169 : ℝ) • w := by
      apply WithLp.ofLp_injective 2
      ext i
      change ((Lstar - Matrix.lowRankTangentProj L Lstar) *ᵥ w.ofLp) i = (25 / 169 : ℝ) * w.ofLp i
      rw [hsub_mat]
      fin_cases i <;>
        simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hnorm_ge : (25 / 169 : ℝ) ≤
        Matrix.spectralNorm (Lstar - Matrix.lowRankTangentProj L Lstar) := by
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm
        (Lstar - Matrix.lowRankTangentProj L Lstar) w
      simp only [hw_eval, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 25 / 169), hw_norm, mul_one] at hle
      exact hle
    have hrhs_le : Matrix.spectralNorm (L - Lstar) ^ 2 / lamstar ⟨0, by decide⟩ ≤ 25 / 16900 := by
      have hsq : Matrix.spectralNorm (L - Lstar) ^ 2 ≤ (5 / 13 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hnorm_le 2
      have hlam0 : lamstar ⟨0, by decide⟩ = 100 := by simp [lamstar]
      rw [hlam0]
      linarith
    exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le (by norm_num) hnorm_ge)

/-- Concrete $3 \times 3$ rank-$2$ counterexample showing that replacing the smallest positive
eigenvalue $\lambda_r^\star$ by the largest eigenvalue $\lambda_1^\star$ in the tangent-space
curvature bound fails when $\kappa > 1$: with $\lambda^\star = (100, 1)$, $L$ within spectral
distance $5/13 < \lambda_2^\star / 2$ satisfies $\|(I - \mathcal{P}_T)(L^\star)\|_2 \ge 25/169 >
25/16900 \ge \|L - L^\star\|_2^2 / \lambda_1^\star$. -/
theorem lem_T_diff_printed_counterexample :
    ∃ (L Lstar : Matrix (Fin 3) (Fin 3) ℝ)
      (U Ustar : Matrix (Fin 3) (Fin 2) ℝ)
      (lam lamstar : Fin 2 → ℝ),
      U.IsOrthonormalCols ∧ Ustar.IsOrthonormalCols ∧
      Antitone lam ∧ Antitone lamstar ∧
      (∀ j, 0 < lam j) ∧ (∀ j, 0 < lamstar j) ∧
      L = U * Matrix.diagonal lam * Uᵀ ∧
      Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧
      Matrix.spectralNorm (L - Lstar) < (1 / 2 : ℝ) * lamstar ⟨1, by decide⟩ ∧
      Matrix.spectralNorm (Lstar - Matrix.lowRankTangentProj L Lstar) >
        Matrix.spectralNorm (L - Lstar) ^ 2 / lamstar ⟨0, by decide⟩ := by
  obtain ⟨L, Lstar, U, Ustar, lam, lamstar, _, h1, h2, h3, h4, h5, h6, _, _, h7, h8, h9, h10⟩ :=
    lem_T_diff_3x3_core
  exact ⟨L, Lstar, U, Ustar, lam, lamstar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Centered $4 \times 4$ rank-$2$ counterexample embedding `lem_T_diff_printed_counterexample`
via a rational centered orthonormal frame so that $L^\star = X_c X_c^T$, $L^\star \mathbf{1} = 0$,
$L \mathbf{1} = 0$, and $U^\star$ is $1$-incoherent while
$\|(I - \mathcal{P}_T)(L^\star)\|_2 > \|L - L^\star\|_2^2 / \lambda_1^\star$ inside the local
ball $\|L - L^\star\|_2 < \frac{1}{2}\lambda_2^\star$. -/
theorem lem_T_diff_centered_counterexample :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ)
      (L Lstar : Matrix (Fin 4) (Fin 4) ℝ)
      (U Ustar : Matrix (Fin 4) (Fin 2) ℝ)
      (lam lamstar : Fin 2 → ℝ),
      centeredMatrix X = X ∧
      Lstar = centeredMatrix X * (centeredMatrix X)ᵀ ∧
      U.IsOrthonormalCols ∧ Ustar.IsOrthonormalCols ∧
      Antitone lam ∧ Antitone lamstar ∧
      (∀ j, 0 < lam j) ∧ (∀ j, 0 < lamstar j) ∧
      L = U * Matrix.diagonal lam * Uᵀ ∧
      Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧
      L *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧ Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
      IsIncoherent Ustar 1 ∧
      Matrix.spectralNorm (L - Lstar) < (1 / 2 : ℝ) * lamstar ⟨1, by decide⟩ ∧
      Matrix.spectralNorm (Lstar - Matrix.lowRankTangentProj L Lstar) >
        Matrix.spectralNorm (L - Lstar) ^ 2 / lamstar ⟨0, by decide⟩ := by
  obtain ⟨L3, Lstar3, U3, Ustar3, lam, lamstar, svec,
    hU3_orth, hUstar3_orth, hanti, hanti_star, hlam_pos, hlamstar_pos,
    hsvec, hinc, hL3_eq, hLstar3_eq, hlt3, hgt3⟩ := lem_T_diff_3x3_core
  have hP_orth : c4Frame.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c4Frame, Matrix.mul_apply, Function.swap, Fin.sum_univ_four] <;> norm_num
  have hPt_ones : c4Frameᵀ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
    ext j
    fin_cases j <;>
      simp [c4Frame, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  set U : Matrix (Fin 4) (Fin 2) ℝ := c4Frame * U3
  set Ustar : Matrix (Fin 4) (Fin 2) ℝ := c4Frame * Ustar3
  set X : Matrix (Fin 4) (Fin 2) ℝ := Ustar * Matrix.diagonal svec
  set L : Matrix (Fin 4) (Fin 4) ℝ := U * Matrix.diagonal lam * Uᵀ
  set Lstar : Matrix (Fin 4) (Fin 4) ℝ := Ustar * Matrix.diagonal lamstar * Ustarᵀ
  have hPP : c4Frameᵀ * c4Frame = 1 := Matrix.isOrthonormalCols_iff.mp hP_orth
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc (c4Frame * U3)ᵀ * (c4Frame * U3)
        = U3ᵀ * (c4Frameᵀ * c4Frame) * U3 := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hU3_orth]
  have hUstar_orth : Ustar.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc (c4Frame * Ustar3)ᵀ * (c4Frame * Ustar3)
        = Ustar3ᵀ * (c4Frameᵀ * c4Frame) * Ustar3 := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hUstar3_orth]
  have hUstar_ones : (fun _ : Fin 4 ↦ (1 : ℝ)) ᵥ* Ustar = 0 := by
    rw [← Matrix.mulVec_transpose]
    change (c4Frame * Ustar3)ᵀ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hPt_ones, Matrix.mulVec_zero]
  have hXc : centeredMatrix X = X := by
    rw [centeredMatrix_def]
    change centeringMatrix 4 * (Ustar * Matrix.diagonal svec) = Ustar * Matrix.diagonal svec
    rw [← Matrix.mul_assoc, centeringMatrix_mul_of_ones_vecMul (by decide) hUstar_ones]
  have hLstar_gram : Lstar = centeredMatrix X * (centeredMatrix X)ᵀ := by
    rw [hXc]
    have hdiag : Matrix.diagonal lamstar = Matrix.diagonal svec * Matrix.diagonal svec := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      exact (funext hsvec).symm
    calc Lstar
        = Ustar * (Matrix.diagonal svec * Matrix.diagonal svec) * Ustarᵀ := by
            change Ustar * Matrix.diagonal lamstar * Ustarᵀ = _; rw [hdiag]
      _ = (Ustar * Matrix.diagonal svec) * (Ustar * Matrix.diagonal svec)ᵀ := by
            rw [Matrix.transpose_mul Ustar (Matrix.diagonal svec), Matrix.diagonal_transpose]
            simp only [Matrix.mul_assoc]
  have hL_conj : L = c4Frame * L3 * c4Frameᵀ := by
    change (c4Frame * U3) * Matrix.diagonal lam * (c4Frame * U3)ᵀ = c4Frame * L3 * c4Frameᵀ
    rw [hL3_eq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hLstar_conj : Lstar = c4Frame * Lstar3 * c4Frameᵀ := by
    change (c4Frame * Ustar3) * Matrix.diagonal lamstar * (c4Frame * Ustar3)ᵀ =
      c4Frame * Lstar3 * c4Frameᵀ
    rw [hLstar3_eq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hL_ones : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hL_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPt_ones,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hLstar_ones : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hLstar_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPt_ones,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hnorm_diff_eq : Matrix.spectralNorm (L - Lstar) = Matrix.spectralNorm (L3 - Lstar3) := by
    rw [hL_conj, hLstar_conj, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_assoc,
      hP_orth.spectralNorm_mul_left, hP_orth.spectralNorm_mul_transpose_right]
  have hproj_conj :
      Lstar - Matrix.lowRankTangentProj L Lstar =
        c4Frame * (Lstar3 - Matrix.lowRankTangentProj L3 Lstar3) * c4Frameᵀ := by
    rw [lowRankTangentProj_eq_proj_formula hU_orth hlam_pos rfl,
      lowRankTangentProj_eq_proj_formula hU3_orth hlam_pos hL3_eq]
    have hUU : U * Uᵀ = c4Frame * (U3 * U3ᵀ) * c4Frameᵀ := by
      change (c4Frame * U3) * (c4Frame * U3)ᵀ = c4Frame * (U3 * U3ᵀ) * c4Frameᵀ
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have ht1 : U * Uᵀ * Lstar = c4Frame * (U3 * U3ᵀ * Lstar3) * c4Frameᵀ := by
      rw [hUU, hLstar_conj]
      calc c4Frame * (U3 * U3ᵀ) * c4Frameᵀ * (c4Frame * Lstar3 * c4Frameᵀ)
          = c4Frame * (U3 * U3ᵀ * ((c4Frameᵀ * c4Frame) * Lstar3)) * c4Frameᵀ := by
              simp only [Matrix.mul_assoc]
        _ = c4Frame * (U3 * U3ᵀ * Lstar3) * c4Frameᵀ := by rw [hPP, Matrix.one_mul]
    have ht2 : Lstar * U * Uᵀ = c4Frame * (Lstar3 * U3 * U3ᵀ) * c4Frameᵀ := by
      rw [Matrix.mul_assoc Lstar U Uᵀ, hUU, hLstar_conj]
      calc c4Frame * Lstar3 * c4Frameᵀ * (c4Frame * (U3 * U3ᵀ) * c4Frameᵀ)
          = c4Frame * (Lstar3 * ((c4Frameᵀ * c4Frame) * (U3 * U3ᵀ))) * c4Frameᵀ := by
              simp only [Matrix.mul_assoc]
        _ = c4Frame * (Lstar3 * U3 * U3ᵀ) * c4Frameᵀ := by
              rw [hPP, Matrix.one_mul, Matrix.mul_assoc Lstar3 U3 U3ᵀ]
    have ht3 :
        U * Uᵀ * Lstar * U * Uᵀ = c4Frame * (U3 * U3ᵀ * Lstar3 * U3 * U3ᵀ) * c4Frameᵀ := by
      rw [Matrix.mul_assoc (U * Uᵀ * Lstar) U Uᵀ, ht1, hUU]
      calc c4Frame * (U3 * U3ᵀ * Lstar3) * c4Frameᵀ * (c4Frame * (U3 * U3ᵀ) * c4Frameᵀ)
          = c4Frame * (U3 * U3ᵀ * Lstar3 * ((c4Frameᵀ * c4Frame) * (U3 * U3ᵀ))) * c4Frameᵀ := by
              simp only [Matrix.mul_assoc]
        _ = c4Frame * (U3 * U3ᵀ * Lstar3 * U3 * U3ᵀ) * c4Frameᵀ := by
              rw [hPP, Matrix.one_mul, Matrix.mul_assoc (U3 * U3ᵀ * Lstar3) U3 U3ᵀ]
    rw [ht3, ht1, ht2, hLstar_conj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  have hnorm_proj_eq :
      Matrix.spectralNorm (Lstar - Matrix.lowRankTangentProj L Lstar) =
        Matrix.spectralNorm (Lstar3 - Matrix.lowRankTangentProj L3 Lstar3) := by
    rw [hproj_conj, Matrix.mul_assoc, hP_orth.spectralNorm_mul_left,
      hP_orth.spectralNorm_mul_transpose_right]
  refine ⟨X, L, Lstar, U, Ustar, lam, lamstar, hXc, hLstar_gram, hU_orth, hUstar_orth,
    hanti, hanti_star, hlam_pos, hlamstar_pos, rfl, rfl, hL_ones, hLstar_ones, hinc, ?_, ?_⟩
  · rwa [hnorm_diff_eq]
  · rwa [hnorm_proj_eq, hnorm_diff_eq]

end TangentCurvature

/-! ### Schmitt Square-Root Perturbation Estimate -/

section SchmittBound

/-- Schmitt square-root commutator estimate: for `0 < m ≤ lam j` and orthogonal `G`,
`‖G * √Λ - √Λ * G‖₂ ≤ ‖Λ * G - G * Λ‖₂ / (2 * √m)`. -/
theorem spectralNorm_sqrt_sub_conj_le {r : ℕ} {lam : Fin r → ℝ} {m : ℝ}
    (hm : 0 < m) (hlam : ∀ j, m ≤ lam j)
    {G : Matrix (Fin r) (Fin r) ℝ} (_hG : Gᵀ * G = 1) :
    Matrix.spectralNorm
        (G * Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) -
          Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) * G) ≤
      Matrix.spectralNorm (Matrix.diagonal lam * G - G * Matrix.diagonal lam) /
        (2 * Real.sqrt m) := by
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lam j)
  let A : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap D.toEuclideanLin
  let X : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap (D * G - G * D).toEuclideanLin
  have hDD : D * D = Matrix.diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact Real.mul_self_sqrt (hm.le.trans (hlam j))
  have hmat : D * (D * G - G * D) + (D * G - G * D) * D =
      Matrix.diagonal lam * G - G * Matrix.diagonal lam := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc D D G, hDD, Matrix.mul_assoc G D D, hDD,
      ← Matrix.mul_assoc D G D]
    abel
  have hSyl : A ∘L X + X ∘L A =
      LinearMap.toContinuousLinearMap
        (Matrix.diagonal lam * G - G * Matrix.diagonal lam).toEuclideanLin := by
    ext x i
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', A, X]
    change (D *ᵥ ((D * G - G * D) *ᵥ x.ofLp) + (D * G - G * D) *ᵥ (D *ᵥ x.ofLp)) i =
      ((Matrix.diagonal lam * G - G * Matrix.diagonal lam) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hmat]
  have hA : ∀ x : EuclideanSpace ℝ (Fin r),
      Real.sqrt m * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℝ := by
    intro x
    rw [RCLike.re_to_real, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Real.norm_eq_abs, sq_abs]
    have hdot : x.ofLp ⬝ᵥ (A x).ofLp = ∑ j : Fin r, Real.sqrt (lam j) * x.ofLp j ^ 2 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (A x).ofLp j = Real.sqrt (lam j) * x.ofLp j := by
        change (D *ᵥ x.ofLp) j = Real.sqrt (lam j) * x.ofLp j
        simp [D, Matrix.mulVec_diagonal]
      rw [hj]
      ring
    change Real.sqrt m * ∑ j : Fin r, x.ofLp j ^ 2 ≤ x.ofLp ⬝ᵥ (A x).ofLp
    rw [hdot, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlam j)) (sq_nonneg _)
  have hcoerc := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp hA hA X
  have hmpos : 0 < 2 * Real.sqrt m := by positivity
  rw [hSyl] at hcoerc
  rw [← two_mul] at hcoerc
  have hXnorm : ‖X‖ = Matrix.spectralNorm (G * D - D * G) := by
    change Matrix.spectralNorm (D * G - G * D) = Matrix.spectralNorm (G * D - D * G)
    rw [← Matrix.spectralNorm_neg (D * G - G * D), neg_sub]
  have hYnorm : ‖LinearMap.toContinuousLinearMap
      (Matrix.diagonal lam * G - G * Matrix.diagonal lam).toEuclideanLin‖ =
      Matrix.spectralNorm (Matrix.diagonal lam * G - G * Matrix.diagonal lam) := rfl
  rw [hXnorm, hYnorm] at hcoerc
  exact (le_div_iff₀' hmpos).mpr hcoerc

end SchmittBound

/-! ### Row $(2,\infty)$, Diagonal, and Entrywise Norm Lemmas -/

section RowAndDiagonalNorms

/-- Negation invariance of `maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (-A).maxRowEuclideanNorm = A.maxRowEuclideanNorm := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.maxRowEuclideanNorm_le_iff _ A.maxRowEuclideanNorm_nonneg).mpr fun i ↦ ?_
    simpa only [Matrix.neg_apply, norm_neg] using
      A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
  · refine (Matrix.maxRowEuclideanNorm_le_iff _ (-A).maxRowEuclideanNorm_nonneg).mpr fun i ↦ ?_
    simpa only [Matrix.neg_apply, norm_neg] using
      (-A).sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i

private lemma maxRowEuclideanNorm_smul_le {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).maxRowEuclideanNorm ≤ |c| * A.maxRowEuclideanNorm := by
  refine (Matrix.maxRowEuclideanNorm_le_iff _
    (mul_nonneg (abs_nonneg c) A.maxRowEuclideanNorm_nonneg)).mpr fun i ↦ ?_
  rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 ((c • A) i))]
  have hsm : WithLp.toLp 2 ((c • A) i) = c • WithLp.toLp 2 (A i) := by
    apply WithLp.ofLp_injective 2; ext j; simp
  rw [hsm, norm_smul, Real.norm_eq_abs, PiLp.norm_eq_of_L2]
  exact mul_le_mul_of_nonneg_left (A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)
    (abs_nonneg c)

/-- Scalar homogeneity of `maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).maxRowEuclideanNorm = |c| * A.maxRowEuclideanNorm := by
  refine le_antisymm (maxRowEuclideanNorm_smul_le c A) ?_
  by_cases hc : c = 0
  · subst hc; simp
  · have hle : A.maxRowEuclideanNorm ≤ |c|⁻¹ * (c • A).maxRowEuclideanNorm := by
      have hid : A = c⁻¹ • (c • A) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      conv_lhs => rw [hid]
      simpa only [abs_inv] using maxRowEuclideanNorm_smul_le c⁻¹ (c • A)
    calc |c| * A.maxRowEuclideanNorm
        ≤ |c| * (|c|⁻¹ * (c • A).maxRowEuclideanNorm) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg c)
      _ = (c • A).maxRowEuclideanNorm := by
          rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

/-- Triangle inequality for `maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  refine (Matrix.maxRowEuclideanNorm_le_iff _
    (add_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)).mpr fun i ↦ ?_
  rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 ((A + B) i))]
  have hadd : WithLp.toLp 2 ((A + B) i) = WithLp.toLp 2 (A i) + WithLp.toLp 2 (B i) := by
    apply WithLp.ofLp_injective 2; ext j; simp
  rw [hadd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [PiLp.norm_eq_of_L2]; exact A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
  · rw [PiLp.norm_eq_of_L2]; exact B.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i

/-- Subtraction triangle inequality for `maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  rw [sub_eq_add_neg]
  exact (maxRowEuclideanNorm_add_le A (-B)).trans_eq (by rw [maxRowEuclideanNorm_neg])

/-- Submultiplicativity of row $(2,\infty)$ norm and spectral norm:
`‖A * B‖_{2,\infty} ≤ ‖A‖_{2,\infty} ‖B‖₂`. -/
theorem maxRowEuclideanNorm_mul_le {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    (A * B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm * Matrix.spectralNorm B := by
  refine (Matrix.maxRowEuclideanNorm_le_iff _
    (mul_nonneg A.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg B))).mpr fun i ↦ ?_
  rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 ((A * B) i))]
  have hrow : WithLp.toLp 2 ((A * B) i) = Bᵀ.toEuclideanLin (WithLp.toLp 2 (A i)) := by
    apply WithLp.ofLp_injective 2
    ext j
    change (A * B) i j = (Bᵀ *ᵥ A i) j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hrow]
  calc ‖Bᵀ.toEuclideanLin (WithLp.toLp 2 (A i))‖
      ≤ Matrix.spectralNorm Bᵀ * ‖WithLp.toLp 2 (A i)‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm Bᵀ _
    _ = Matrix.spectralNorm B * Real.sqrt (∑ l : Fin k, ‖A i l‖ ^ 2) := by
        rw [Matrix.spectralNorm_transpose, PiLp.norm_eq_of_L2]
    _ ≤ Matrix.spectralNorm B * A.maxRowEuclideanNorm :=
        mul_le_mul_of_nonneg_left (A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)
          (Matrix.spectralNorm_nonneg B)
    _ = A.maxRowEuclideanNorm * Matrix.spectralNorm B := mul_comm _ _

/-- Right orthogonal invariance of `maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_mul_of_orthogonal {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    (A * Q).maxRowEuclideanNorm = A.maxRowEuclideanNorm := by
  have hQ' : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    exact hQ
  rw [Matrix.maxRowEuclideanNorm_eq_sup_rowL2Norm (A * Q),
    Matrix.maxRowEuclideanNorm_eq_sup_rowL2Norm A]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [Matrix.rowL2Norm_mul_orthogonal hQ' A i]

/-- Row $(2,\infty)$ product bound under $\alpha$-sparsity:
`‖S * Z‖_{2,\infty} ≤ α n ‖S‖_∞ ‖Z‖_{2,\infty}`. -/
theorem maxRowEuclideanNorm_mul_le_of_isAlphaSparse {n r : ℕ} {α : ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsAlphaSparse α S)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    (S * Z).maxRowEuclideanNorm ≤ α * n * entryInfNorm S * Z.maxRowEuclideanNorm := by
  by_cases hn : n = 0
  · subst hn
    simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hα : 0 ≤ α := hS.nonneg_alpha hn1
  have hrhs : 0 ≤ α * n * entryInfNorm S * Z.maxRowEuclideanNorm :=
    mul_nonneg (mul_nonneg (mul_nonneg hα (Nat.cast_nonneg n)) (entryInfNorm_nonneg S))
      Z.maxRowEuclideanNorm_nonneg
  refine (Matrix.maxRowEuclideanNorm_le_iff _ hrhs).mpr fun i ↦ ?_
  rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 ((S * Z) i))]
  let suppRow : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ S i k ≠ 0
  have hrow : WithLp.toLp 2 ((S * Z) i) =
      ∑ k ∈ suppRow, S i k • WithLp.toLp 2 (Z k) := by
    apply WithLp.ofLp_injective 2
    ext j
    simp only [Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, suppRow]
    symm
    refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
    intro hk0
    exact hne (by simp [hk0])
  rw [hrow]
  calc ‖∑ k ∈ suppRow, S i k • WithLp.toLp 2 (Z k)‖
      ≤ ∑ k ∈ suppRow, ‖S i k • WithLp.toLp 2 (Z k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ suppRow, |S i k| * ‖WithLp.toLp 2 (Z k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _k ∈ suppRow, entryInfNorm S * Z.maxRowEuclideanNorm := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul (abs_apply_le_entryInfNorm S i k) ?_
          (norm_nonneg _) (entryInfNorm_nonneg S)
        rw [PiLp.norm_eq_of_L2]
        exact Z.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm k
    _ = (suppRow.card : ℝ) * (entryInfNorm S * Z.maxRowEuclideanNorm) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (α * (n : ℝ)) * (entryInfNorm S * Z.maxRowEuclideanNorm) :=
        mul_le_mul_of_nonneg_right (hS.row_card_le i)
          (mul_nonneg (entryInfNorm_nonneg S) Z.maxRowEuclideanNorm_nonneg)
    _ = α * n * entryInfNorm S * Z.maxRowEuclideanNorm := by ring

/-- Entrywise infinity norm of `A * Bᵀ` is bounded by `A.maxRowEuclideanNorm *
B.maxRowEuclideanNorm`. -/
theorem entryInfNorm_mul_transpose_le {m n r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    entryInfNorm (A * Bᵀ) ≤ A.maxRowEuclideanNorm * B.maxRowEuclideanNorm := by
  refine (entryInfNorm_le_iff (mul_nonneg A.maxRowEuclideanNorm_nonneg
    B.maxRowEuclideanNorm_nonneg)).mpr fun i j ↦ ?_
  have hinner : (A * Bᵀ) i j = ⟪WithLp.toLp 2 (A i), WithLp.toLp 2 (B j)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hinner]
  calc |⟪WithLp.toLp 2 (A i), WithLp.toLp 2 (B j)⟫_ℝ|
      ≤ ‖WithLp.toLp 2 (A i)‖ * ‖WithLp.toLp 2 (B j)‖ := abs_real_inner_le_norm _ _
    _ ≤ A.maxRowEuclideanNorm * B.maxRowEuclideanNorm := by
        refine mul_le_mul ?_ ?_ (norm_nonneg _) A.maxRowEuclideanNorm_nonneg
        · rw [PiLp.norm_eq_of_L2]; exact A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
        · rw [PiLp.norm_eq_of_L2]; exact B.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm j

/-- Entrywise infinity bound `‖L‖_∞ ≤ ‖U‖_{2,\infty}^2 λ_1` for `L = U * diagonal lam * Uᵀ`
with `0 ≤ lam j ≤ lam1`. -/
theorem entryInfNorm_le_maxRowEuclideanNorm_sq_mul {n r : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ}
    {lam : Fin r → ℝ} {lam1 : ℝ}
    (hL : L = U * Matrix.diagonal lam * Uᵀ)
    (hnn : ∀ j, 0 ≤ lam j) (hle : ∀ j, lam j ≤ lam1) (hlam1 : 0 ≤ lam1) :
    entryInfNorm L ≤ U.maxRowEuclideanNorm ^ 2 * lam1 := by
  refine (entryInfNorm_le_iff (mul_nonneg (sq_nonneg _) hlam1)).mpr fun i j ↦ ?_
  have hLij : L i j = ∑ k : Fin r, lam k * (U i k * U j k) := by
    rw [hL]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hLij]
  have hcs : ∑ k : Fin r, |U i k| * |U j k| ≤ U.maxRowEuclideanNorm * U.maxRowEuclideanNorm := by
    have hinner : ∑ k : Fin r, |U i k| * |U j k| =
        ⟪WithLp.toLp 2 (fun k ↦ |U i k|), WithLp.toLp 2 (fun k ↦ |U j k|)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hinner]
    calc ⟪WithLp.toLp 2 (fun k ↦ |U i k|), WithLp.toLp 2 (fun k ↦ |U j k|)⟫_ℝ
        ≤ |⟪WithLp.toLp 2 (fun k ↦ |U i k|), WithLp.toLp 2 (fun k ↦ |U j k|)⟫_ℝ| := le_abs_self _
      _ ≤ ‖WithLp.toLp 2 (fun k ↦ |U i k|)‖ * ‖WithLp.toLp 2 (fun k ↦ |U j k|)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ U.maxRowEuclideanNorm * U.maxRowEuclideanNorm := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _) U.maxRowEuclideanNorm_nonneg
          · rw [PiLp.norm_eq_of_L2]
            simpa only [Real.norm_eq_abs, abs_abs] using
              U.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
          · rw [PiLp.norm_eq_of_L2]
            simpa only [Real.norm_eq_abs, abs_abs] using
              U.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm j
  calc |∑ k : Fin r, lam k * (U i k * U j k)|
      ≤ ∑ k : Fin r, |lam k * (U i k * U j k)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin r, lam k * (|U i k| * |U j k|) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hnn k)]
    _ ≤ ∑ k : Fin r, lam1 * (|U i k| * |U j k|) := by
        refine Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hle k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = lam1 * ∑ k : Fin r, |U i k| * |U j k| := (Finset.mul_sum _ _ _).symm
    _ ≤ lam1 * (U.maxRowEuclideanNorm * U.maxRowEuclideanNorm) :=
        mul_le_mul_of_nonneg_left hcs hlam1
    _ = U.maxRowEuclideanNorm ^ 2 * lam1 := by ring

/-- Spectral norm upper bound for a real diagonal matrix. -/
theorem spectralNorm_diagonal_le {r : ℕ} (d : Fin r → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ j, |d j| ≤ b) :
    Matrix.spectralNorm (Matrix.diagonal d) ≤ b := by
  refine (Matrix.spectralNorm_le_iff hb).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : ((Matrix.diagonal d).toEuclideanLin x).ofLp j = d j * x.ofLp j := by
    change (Matrix.diagonal d *ᵥ x.ofLp) j = d j * x.ofLp j
    simp [Matrix.mulVec_diagonal]
  rw [hj]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  have hdj : d j ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
  exact mul_le_mul_of_nonneg_right hdj (sq_nonneg _)

/-- Exact spectral norm of a nonnegative antitone diagonal matrix. -/
theorem spectralNorm_diagonal_eq {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hanti : Antitone d) :
    Matrix.spectralNorm (Matrix.diagonal d) = d ⟨0, hr⟩ := by
  refine le_antisymm ?_ ?_
  · refine spectralNorm_diagonal_le d (hd ⟨0, hr⟩) fun j ↦ ?_
    rw [abs_of_nonneg (hd j)]
    exact hanti (Fin.le_def.mpr (Nat.zero_le _))
  · let e0 : EuclideanSpace ℝ (Fin r) :=
      WithLp.toLp 2 (fun j : Fin r ↦ if j = ⟨0, hr⟩ then (1 : ℝ) else 0)
    have he0_sq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e0]
    have he0 : ‖e0‖ = 1 := by nlinarith [norm_nonneg e0]
    have hact : ‖(Matrix.diagonal d).toEuclideanLin e0‖ = d ⟨0, hr⟩ := by
      have hvec : (Matrix.diagonal d).toEuclideanLin e0 = d ⟨0, hr⟩ • e0 := by
        apply WithLp.ofLp_injective 2
        ext j
        change (Matrix.diagonal d *ᵥ e0.ofLp) j = d ⟨0, hr⟩ * e0.ofLp j
        simp only [Matrix.mulVec_diagonal, e0]
        split_ifs with hj
        · subst hj; rfl
        · simp
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd ⟨0, hr⟩), he0, mul_one]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.diagonal d) e0
    rwa [hact, he0, mul_one] at hle

/-- Exact spectral norm of the inverse of a positive antitone diagonal matrix. -/
theorem spectralNorm_diagonal_inv_eq {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℝ)
    (hd : ∀ j, 0 < d j) (hanti : Antitone d) :
    Matrix.spectralNorm (Matrix.diagonal fun j ↦ (d j)⁻¹) = (d ⟨r - 1, by omega⟩)⁻¹ := by
  refine le_antisymm ?_ ?_
  · refine spectralNorm_diagonal_le (fun j ↦ (d j)⁻¹)
      (inv_nonneg.mpr (hd ⟨r - 1, by omega⟩).le) fun j ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (hd j))]
    have hjle : j ≤ ⟨r - 1, by omega⟩ := by
      rw [Fin.le_def]
      dsimp
      have := j.isLt
      omega
    exact inv_anti₀ (hd ⟨r - 1, by omega⟩) (hanti hjle)
  · let eLast : EuclideanSpace ℝ (Fin r) :=
      WithLp.toLp 2 (fun j : Fin r ↦ if j = ⟨r - 1, by omega⟩ then (1 : ℝ) else 0)
    have heLast_sq : ‖eLast‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [eLast]
    have heLast : ‖eLast‖ = 1 := by nlinarith [norm_nonneg eLast]
    have hact : ‖(Matrix.diagonal fun j ↦ (d j)⁻¹).toEuclideanLin eLast‖ =
        (d ⟨r - 1, by omega⟩)⁻¹ := by
      have hvec : (Matrix.diagonal fun j ↦ (d j)⁻¹).toEuclideanLin eLast =
          (d ⟨r - 1, by omega⟩)⁻¹ • eLast := by
        apply WithLp.ofLp_injective 2
        ext j
        change (Matrix.diagonal (fun j ↦ (d j)⁻¹) *ᵥ eLast.ofLp) j =
          (d ⟨r - 1, by omega⟩)⁻¹ * eLast.ofLp j
        simp only [Matrix.mulVec_diagonal, eLast]
        split_ifs with hj
        · subst hj; rfl
        · simp
      rw [hvec, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hd ⟨r - 1, by omega⟩)), heLast, mul_one]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm
      (Matrix.diagonal fun j ↦ (d j)⁻¹) eLast
    rwa [hact, heLast, mul_one] at hle

/-- Left multiplication by an orthonormal-column matrix preserves (in particular, does not
increase) the spectral norm. -/
theorem spectralNorm_mul_le_isOrthonormalCols_left {m k n : ℕ}
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (M : Matrix (Fin k) (Fin n) ℝ) :
    Matrix.spectralNorm (U * M) ≤ Matrix.spectralNorm M :=
  (hU.spectralNorm_mul_left M).le

/-- Right multiplication by an orthonormal-column matrix does not increase the spectral norm. -/
theorem spectralNorm_mul_le_isOrthonormalCols_right {m k n : ℕ}
    (M : Matrix (Fin m) (Fin k) ℝ) {U : Matrix (Fin k) (Fin n) ℝ} (hU : U.IsOrthonormalCols) :
    Matrix.spectralNorm (M * U) ≤ Matrix.spectralNorm M := by
  calc Matrix.spectralNorm (M * U)
      ≤ Matrix.spectralNorm M * Matrix.spectralNorm U := Matrix.spectralNorm_mul_le M U
    _ ≤ Matrix.spectralNorm M * 1 :=
        mul_le_mul_of_nonneg_left hU.spectralNorm_le_one (Matrix.spectralNorm_nonneg M)
    _ = Matrix.spectralNorm M := mul_one _

/-- Left multiplication by the transpose of an orthonormal-column matrix does not increase the
spectral norm. -/
theorem spectralNorm_transpose_mul_le_isOrthonormalCols {m k n : ℕ}
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.spectralNorm (Uᵀ * M) ≤ Matrix.spectralNorm M := by
  calc Matrix.spectralNorm (Uᵀ * M)
      ≤ Matrix.spectralNorm Uᵀ * Matrix.spectralNorm M := Matrix.spectralNorm_mul_le Uᵀ M
    _ = Matrix.spectralNorm U * Matrix.spectralNorm M := by rw [Matrix.spectralNorm_transpose]
    _ ≤ 1 * Matrix.spectralNorm M :=
        mul_le_mul_of_nonneg_right hU.spectralNorm_le_one (Matrix.spectralNorm_nonneg M)
    _ = Matrix.spectralNorm M := one_mul _

end RowAndDiagonalNorms

end Papers.arxiv_2501_02208

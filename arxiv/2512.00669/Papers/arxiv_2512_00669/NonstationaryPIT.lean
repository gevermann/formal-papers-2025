module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Drum, James. G. Nagy, Lucas Onisk,
   "Projected iterated Tikhonov regularization in low precision", arXiv:2512.00669,
   https://arxiv.org/abs/2512.00669v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00669.GolubKahanPIT

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Nonstationary Projected Iterated Tikhonov Regularization and Effective Filter Factors

Formalization of Sections 4.2, 4.3, and the PIT specializations of Section 5.1
(`\label{sec:nonStationaryPIT}`, lines 492–494, and
`\label{effectiveFF}`) of C. Drum, J. G. Nagy, and L. Onisk, *Projected iterated Tikhonov
regularization in low precision* (arXiv:2512.00669,
`LowPrecPIT_paper.tex`), over `EuclideanSpace ℝ (Fin q)`,
`EuclideanSpace ℝ (Fin p)`, and `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Nonstationary PIT iteration**:
  `nonstationaryPitProjIterate`, `nonstationaryPitProjIterate_zero`,
  `nonstationaryPitProjIterate_succ`, `nonstationaryPitProjIterate_one_zero`,
  `nonstationaryPitIterate`, `nonstationaryPitIterate_def`, `nonstationaryPitIterate_zero`,
  `nonstationaryPitIterate_succ`, `nonstationaryPitProjIterate_const`,
  `nonstationaryPitIterate_const`, `nonstationaryPitIterate_residual_norm_eq`.
- **Nonstationary filter factor bounds and monotonicity (lines 492–494)**:
  `nonstationaryFilterFactor_nonneg`, `nonstationaryFilterFactor_le_one`,
  `nonstationaryFilterFactor_lt_one`, `nonstationaryFilterFactor_mono_succ`,
  `nonstationaryFilterFactor_mono`, `nonstationaryFilterFactor_succ_sub`,
  `nonstationaryFilterFactor_succ_sub_le`, `nonstationaryFilterFactor_succ_sub_le_div_sq`,
  `abs_nonstationaryFilterFactor_succ_sub_le`.
- **Nonstationary filtered solution**: `iteratedTikhonovStep_svdFilteredSolFull`,
  `nonstationaryPitProjIterate_eq_svdFilteredSol`,
  `nonstationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp`,
  `nonstationaryPitIterate_eq_sum_V`.
- **Constant-parameter collapse**:
  `nonstationaryFilterFactor_eq_of_eq_on`, `nonstationaryFilterFactor_eq_stationaryFilterFactor`,
  `nonstationaryPitProjIterate_const_eq_stationary_filtered`.
- **Effective filter factor recovery and rounding bounds**:
  `effectiveFilterFactor_nonstationaryPit`, `effectiveFilterFactor_stationaryPit`,
  `abs_effectiveFilterFactor_nonstationaryPit_sub_fl_le`.

## Source correspondence

- `\label{sec:nonStationaryPIT}`, `\label{nonStationary_preconProj_Land}` (lines 377–410):
  `nonstationaryPitProjIterate`, `nonstationaryPitIterate`, `nonstationaryPitIterate_succ`,
  `nonstationaryPitProjIterate_one_zero`, `nonstationaryPitProjIterate_const`,
  `nonstationaryPitIterate_const`, `nonstationaryPitIterate_residual_norm_eq`.
- `\label{sec:nonsta_filteredSoln}`,
  `\label{nonstationary_PITA_projSoln}` (lines 416–484):
  `iteratedTikhonovStep_svdFilteredSolFull`, `nonstationaryPitProjIterate_eq_svdFilteredSol`,
  `nonstationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp`,
  `nonstationaryPitIterate_eq_sum_V` (using the standing zero initial guess `y^{(0)} = 0` from
  line 433, and for general `q × p` matrices requiring `p ≤ q`—as in `(p + 1) × p` GKB
  matrices—or `α_seq j ≠ 0` for `1 ≤ j ≤ k`).
- `\label{coro:filtFactors}` (lines 486–490): `nonstationaryFilterFactor_eq_stationaryFilterFactor`,
  `nonstationaryPitProjIterate_const_eq_stationary_filtered`.
- Remark on step-to-step filter change (lines 492–494): `nonstationaryFilterFactor_nonneg`,
  `nonstationaryFilterFactor_le_one`, `nonstationaryFilterFactor_lt_one`,
  `nonstationaryFilterFactor_mono_succ`, `nonstationaryFilterFactor_mono`,
  `nonstationaryFilterFactor_succ_sub`, `nonstationaryFilterFactor_succ_sub_le_div_sq`,
  `abs_nonstationaryFilterFactor_succ_sub_le`.
- `\label{secNum2}`, `\label{effectiveFF}` (Section 5.1):
  `effectiveFilterFactor_nonstationaryPit`, `effectiveFilterFactor_stationaryPit`,
  `abs_effectiveFilterFactor_nonstationaryPit_sub_fl_le` (indexed over `j = 1, \dots, p` for the
  `p`-dimensional projected vector `y^{(k)}`).

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2512_00669

/-! ### Helper lemmas for full-SVD Tikhonov resolvents and orthonormal columns -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (X : Matrix (Fin l) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (X * Y).toEuclideanLin x = X.toEuclideanLin (Y.toEuclideanLin x) :=
  (WithLp.ofLp_injective 2) <| by
    change (X * Y) *ᵥ x.ofLp = X *ᵥ (Y *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_single_one {m q : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ) (j : Fin q) :
    Q.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (Q.col j) := by
  ext i
  change (Q *ᵥ Pi.single j (1 : ℝ)) i = Q i j
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

private lemma transpose_toEuclideanLin_col_eq_single_of_ortho {p : ℕ}
    {V : Matrix (Fin p) (Fin p) ℝ} (hVtV : Vᵀ * V = 1) (j : Fin p) :
    Vᵀ.toEuclideanLin (WithLp.toLp 2 (V.col j)) = EuclideanSpace.single j 1 := by
  ext i
  have hcol : Vᵀ.toEuclideanLin (WithLp.toLp 2 (V.col j)) i =
      ⟪WithLp.toLp 2 (V.col i), WithLp.toLp 2 (V.col j)⟫_ℝ := by
    change (Vᵀ *ᵥ (V.col j)) i = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcol, inner_toLp_col_eq_ite_of_isOrthonormalCols (Matrix.isOrthonormalCols_iff.mpr hVtV) i j,
    PiLp.single_apply, eq_comm]

private lemma toEuclideanLin_diagonal_single {p : ℕ} (d : Fin p → ℝ) (j : Fin p) :
    (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single j 1) =
      d j • EuclideanSpace.single j 1 := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma transpose_toEuclideanLin_eq_sum_compactSVD {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (b : EuclideanSpace ℝ (Fin m)) :
    Aᵀ.toEuclideanLin b =
      ∑ j : Fin r,
        (D.s j * ⟪WithLp.toLp 2 (D.U.col j), b⟫_ℝ) • WithLp.toLp 2 (D.V.col j) := by
  have hA := (Matrix.CompactSVD.isCompactSVD_def D A).mp hD
  have hAt : Aᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
    rw [hA.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hAt, Matrix.mul_assoc, toEuclideanLin_mul_apply]
  have hvec : ∀ (Q : Matrix (Fin n) (Fin r) ℝ) (w : EuclideanSpace ℝ (Fin r)),
      Q.toEuclideanLin w = ∑ j : Fin r, w j • WithLp.toLp 2 (Q.col j) := by
    intro Q w
    ext i
    rw [WithLp.ofLp_sum]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp, Matrix.col_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hvec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.diagonal_mul, Matrix.transpose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.col_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma transpose_mul_self_toEuclideanLin_col_V {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (j : Fin r) :
    (Aᵀ * A).toEuclideanLin (WithLp.toLp 2 (D.V.col j)) =
      (D.s j ^ 2) • WithLp.toLp 2 (D.V.col j) :=
  (WithLp.ofLp_injective 2) (by
    change (Aᵀ * A) *ᵥ (fun l ↦ D.V l j) = (D.s j ^ 2) • (fun l ↦ D.V l j)
    exact hD.transpose_mul_self_mulVec_col_V j)

private lemma inv_gram_add_smul_one_eq {q p : ℕ} {D : Matrix.FullSVD q p}
    {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p)
    (hs : ∀ i : Fin (min q p), 0 < D.s i) {α : ℝ} (hreg : p ≤ q ∨ α ≠ 0) :
    (B_pᵀ * B_p + α ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      D.V * Matrix.diagonal (fun j ↦ (fullSingularValues D j ^ 2 + α ^ 2)⁻¹) * D.Vᵀ := by
  have hDfull := (Matrix.FullSVD.isFullSVD_def D B_p).mp hD
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hDfull.2.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hDfull.2.1
  have hM := transpose_tikhonovPrecond_mul_self hD α
  dsimp only at hM
  have hDsq : (Matrix.diagonal fun j ↦ Real.sqrt (fullSingularValues D j ^ 2 + α ^ 2)) ^ 2 =
      Matrix.diagonal (fun j ↦ fullSingularValues D j ^ 2 + α ^ 2) := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    rw [← sq, Real.sq_sqrt (by positivity)]
  have hGram : B_pᵀ * B_p + α ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) =
      D.V * Matrix.diagonal (fun j ↦ fullSingularValues D j ^ 2 + α ^ 2) * D.Vᵀ := by
    rw [← hM.2, hM.1, hDsq]
  have hpos : ∀ j : Fin p, 0 < fullSingularValues D j ^ 2 + α ^ 2 := fun j ↦ by
    rcases hreg with hpq | hα
    · have hj : j.1 < q := lt_of_lt_of_le j.2 hpq
      rw [fullSingularValues_of_lt D hj]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hs _)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα)
  refine Matrix.inv_eq_right_inv ?_
  rw [hGram]
  have hdiag :
      Matrix.diagonal (fun j ↦ fullSingularValues D j ^ 2 + α ^ 2) *
          Matrix.diagonal (fun j ↦ (fullSingularValues D j ^ 2 + α ^ 2)⁻¹) =
        1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact mul_inv_cancel₀ (hpos j).ne'
  calc
    (D.V * Matrix.diagonal (fun j ↦ fullSingularValues D j ^ 2 + α ^ 2) * D.Vᵀ) *
        (D.V * Matrix.diagonal (fun j ↦ (fullSingularValues D j ^ 2 + α ^ 2)⁻¹) * D.Vᵀ)
      = D.V * (Matrix.diagonal (fun j ↦ fullSingularValues D j ^ 2 + α ^ 2) *
          ((D.Vᵀ * D.V) *
            Matrix.diagonal (fun j ↦ (fullSingularValues D j ^ 2 + α ^ 2)⁻¹))) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal (fun j ↦ fullSingularValues D j ^ 2 + α ^ 2) *
          Matrix.diagonal (fun j ↦ (fullSingularValues D j ^ 2 + α ^ 2)⁻¹)) * D.Vᵀ := by
          rw [hVtV, Matrix.one_mul]
    _ = D.V * 1 * D.Vᵀ := by rw [hdiag]
    _ = 1 := by rw [Matrix.mul_one, hVVt]

private lemma isOrthonormalCols_submatrix_castLE {q p : ℕ} (hpq : p ≤ q)
    {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin q) ℝ) :
    (Q.submatrix id (Fin.castLE hpq)).IsOrthonormalCols := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hQ
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab := congrFun (congrFun hQtQ (Fin.castLE hpq a)) (Fin.castLE hpq b)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, (Fin.castLE_injective hpq).eq_iff] using hab

end Helpers

/-! ### 1. Nonstationary PIT Iteration -/

section NonstationaryPIT

/-- Projected-space nonstationary PIT iterate sequence `y^{(k)}`: `y^{(0)} = y₀` and
`y^{(k + 1)} = y^{(k)} + (B_pᵀ B_p + α_{k+1} ^ 2 I)⁻¹ B_pᵀ (b_tilde - B_p y^{(k)})`. -/
noncomputable def nonstationaryPitProjIterate {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => y₀
  | k + 1 =>
      iteratedTikhonovStep B_p b_tilde (α_seq (k + 1))
        (nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k)

/-- Base case `k = 0` of `nonstationaryPitProjIterate`. -/
@[simp, grind =]
theorem nonstationaryPitProjIterate_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) :
    nonstationaryPitProjIterate B_p b_tilde α_seq y₀ 0 = y₀ := by rfl

/-- Recursive step `k + 1` of `nonstationaryPitProjIterate`. -/
@[simp, grind =]
theorem nonstationaryPitProjIterate_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin p))
    (k : ℕ) :
    nonstationaryPitProjIterate B_p b_tilde α_seq y₀ (k + 1) =
      iteratedTikhonovStep B_p b_tilde (α_seq (k + 1))
        (nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k) := by rfl

/-- First iterate `y^{(1)} = (B_pᵀ B_p + α_1 ^ 2 I)⁻¹ B_pᵀ b_tilde` starting from `y₀ = 0`. -/
theorem nonstationaryPitProjIterate_one_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ) :
    nonstationaryPitProjIterate B_p b_tilde α_seq 0 1 =
      (B_p.tikhonovMatrix (α_seq 1 ^ 2)).toEuclideanLin b_tilde := by
  rw [nonstationaryPitProjIterate_succ, nonstationaryPitProjIterate_zero,
    iteratedTikhonovStep_def, map_zero, sub_zero, zero_add]

/-- Full-space nonstationary PIT iterate `x^{(k)} = V_p y^{(k)}`. -/
noncomputable def nonstationaryPitIterate {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  V_p.toEuclideanLin (nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k)

/-- Definitional expansion of `nonstationaryPitIterate`. -/
theorem nonstationaryPitIterate_def {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nonstationaryPitIterate V_p B_p b_tilde α_seq y₀ k =
      V_p.toEuclideanLin (nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k) := by rfl

/-- Base case `k = 0` of `nonstationaryPitIterate`. -/
@[simp, grind =]
theorem nonstationaryPitIterate_zero {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) :
    nonstationaryPitIterate V_p B_p b_tilde α_seq y₀ 0 = V_p.toEuclideanLin y₀ := by
  simp [nonstationaryPitIterate_def]

/-- Explicit projected preconditioned Landweber recurrence for `nonstationaryPitIterate`:
`x^{(k + 1)} = x^{(k)} + V_p (B_pᵀ B_p + α_{k+1} ^ 2 I)⁻¹ B_pᵀ (b_tilde - B_p y^{(k)})`. -/
theorem nonstationaryPitIterate_succ {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α_seq : ℕ → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nonstationaryPitIterate V_p B_p b_tilde α_seq y₀ (k + 1) =
      nonstationaryPitIterate V_p B_p b_tilde α_seq y₀ k +
        V_p.toEuclideanLin ((B_p.tikhonovMatrix (α_seq (k + 1) ^ 2)).toEuclideanLin
          (b_tilde -
            B_p.toEuclideanLin (nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k))) := by
  rw [nonstationaryPitIterate_def, nonstationaryPitIterate_def, nonstationaryPitProjIterate_succ,
    iteratedTikhonovStep_def, map_add]

/-- Constant-parameter collapse of `nonstationaryPitProjIterate`: when `α_seq j = α` for all
`1 ≤ j`, `nonstationaryPitProjIterate` coincides with `stationaryPitProjIterate`. -/
theorem nonstationaryPitProjIterate_const {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) {α_seq : ℕ → ℝ} {α : ℝ}
    (hα : ∀ j, 1 ≤ j → α_seq j = α) (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k =
      stationaryPitProjIterate B_p b_tilde α y₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nonstationaryPitProjIterate_succ, stationaryPitProjIterate_succ, ih,
      hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]

/-- Constant-parameter collapse of `nonstationaryPitIterate`: when `α_seq j = α` for all `1 ≤ j`,
`nonstationaryPitIterate` coincides with `stationaryPitIterate`. -/
theorem nonstationaryPitIterate_const {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    {α_seq : ℕ → ℝ} {α : ℝ} (hα : ∀ j, 1 ≤ j → α_seq j = α)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nonstationaryPitIterate V_p B_p b_tilde α_seq y₀ k =
      stationaryPitIterate V_p B_p b_tilde α y₀ k := by
  rw [nonstationaryPitIterate_def, stationaryPitIterate_def,
    nonstationaryPitProjIterate_const B_p b_tilde hα y₀ k]

/-- Exact residual-norm preservation for nonstationary PIT iterates under `IsGKBDecomp`:
`‖b - A x^{(k)}‖ = ‖b_tilde - B_p y^{(k)}‖`, matching the discrepancy stopping condition. -/
theorem nonstationaryPitIterate_residual_norm_eq {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    (α_seq : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    ‖b - A.toEuclideanLin
        (nonstationaryPitIterate V_p B_p (projectedRhs U_p b) α_seq y₀ k)‖ =
      ‖projectedRhs U_p b - B_p.toEuclideanLin
        (nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq y₀ k)‖ :=
  h.norm_sub_toEuclideanLin_V_eq _

end NonstationaryPIT

/-! ### 2. Nonstationary Filter Factor Bounds and Monotonicity (lines 492–494) -/

section FilterFactorBounds

/-- Every nonstationary PIT filter factor is nonnegative. -/
theorem nonstationaryFilterFactor_nonneg (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ) :
    0 ≤ nonstationaryFilterFactor σ α_seq k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nonstationaryFilterFactor_succ]
    set w := σ ^ 2 / (σ ^ 2 + α_seq (k + 1) ^ 2)
    have hw0 : 0 ≤ w := div_nonneg (sq_nonneg _) (by positivity)
    have hw1 : w ≤ 1 := by
      rcases eq_or_lt_of_le (by positivity : 0 ≤ σ ^ 2 + α_seq (k + 1) ^ 2) with h0 | hpos
      · simp [w, ← h0]
      · exact (div_le_one hpos).mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact add_nonneg hw0 (mul_nonneg (sub_nonneg.mpr hw1) ih)

/-- Every nonstationary PIT filter factor is at most `1`. -/
theorem nonstationaryFilterFactor_le_one (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ) :
    nonstationaryFilterFactor σ α_seq k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nonstationaryFilterFactor_succ]
    set w := σ ^ 2 / (σ ^ 2 + α_seq (k + 1) ^ 2)
    have hw1 : w ≤ 1 := by
      rcases eq_or_lt_of_le (by positivity : 0 ≤ σ ^ 2 + α_seq (k + 1) ^ 2) with h0 | hpos
      · simp [w, ← h0]
      · exact (div_le_one hpos).mpr (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith [sub_nonneg.mpr hw1, sub_nonneg.mpr ih]

/-- When all active regularization parameters `α_seq j` (`1 ≤ j ≤ k`) are nonzero, the `k`-th
nonstationary filter factor is strictly less than `1`. -/
theorem nonstationaryFilterFactor_lt_one (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ)
    (hα : ∀ j, 1 ≤ j → j ≤ k → α_seq j ≠ 0) :
    nonstationaryFilterFactor σ α_seq k < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nonstationaryFilterFactor_succ]
    have hk_ne : α_seq (k + 1) ≠ 0 := hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) le_rfl
    have hden : 0 < σ ^ 2 + α_seq (k + 1) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hk_ne)
    have hw_lt : σ ^ 2 / (σ ^ 2 + α_seq (k + 1) ^ 2) < 1 :=
      (div_lt_one hden).mpr (lt_add_of_pos_right _ (sq_pos_of_ne_zero hk_ne))
    have ih_lt : nonstationaryFilterFactor σ α_seq k < 1 :=
      ih fun j hj1 hjk ↦ hα j hj1 (Nat.le_succ_of_le hjk)
    nlinarith [sub_pos.mpr hw_lt, sub_pos.mpr ih_lt]

/-- One-step monotonicity of `nonstationaryFilterFactor`: `ψ^{(k)} ≤ ψ^{(k + 1)}`. -/
theorem nonstationaryFilterFactor_mono_succ (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ) :
    nonstationaryFilterFactor σ α_seq k ≤ nonstationaryFilterFactor σ α_seq (k + 1) := by
  rw [nonstationaryFilterFactor_succ]
  have hw0 : 0 ≤ σ ^ 2 / (σ ^ 2 + α_seq (k + 1) ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  have h1_sub : 0 ≤ 1 - nonstationaryFilterFactor σ α_seq k :=
    sub_nonneg.mpr (nonstationaryFilterFactor_le_one σ α_seq k)
  nlinarith

/-- Iteration monotonicity of `nonstationaryFilterFactor`: `k ≤ m → ψ^{(k)} ≤ ψ^{(m)}`. -/
theorem nonstationaryFilterFactor_mono (σ : ℝ) (α_seq : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    nonstationaryFilterFactor σ α_seq k ≤ nonstationaryFilterFactor σ α_seq m :=
  monotone_nat_of_le_succ (nonstationaryFilterFactor_mono_succ σ α_seq) hkm

/-- Exact one-step increment identity for `nonstationaryFilterFactor`:
`ψ^{(k + 1)} - ψ^{(k)} = (σ ^ 2 / (σ ^ 2 + α_{k+1} ^ 2)) * (1 - ψ^{(k)})`. -/
theorem nonstationaryFilterFactor_succ_sub (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ) :
    nonstationaryFilterFactor σ α_seq (k + 1) - nonstationaryFilterFactor σ α_seq k =
      (σ ^ 2 / (σ ^ 2 + α_seq (k + 1) ^ 2)) * (1 - nonstationaryFilterFactor σ α_seq k) := by
  rw [nonstationaryFilterFactor_succ]
  ring

/-- Unconditional one-step increment upper bound:
`ψ^{(k + 1)} - ψ^{(k)} ≤ σ ^ 2 / (σ ^ 2 + α_{k+1} ^ 2)`. -/
theorem nonstationaryFilterFactor_succ_sub_le (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ) :
    nonstationaryFilterFactor σ α_seq (k + 1) - nonstationaryFilterFactor σ α_seq k ≤
      σ ^ 2 / (σ ^ 2 + α_seq (k + 1) ^ 2) := by
  rw [nonstationaryFilterFactor_succ_sub]
  have hw0 : 0 ≤ σ ^ 2 / (σ ^ 2 + α_seq (k + 1) ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  have h1 : 1 - nonstationaryFilterFactor σ α_seq k ≤ 1 := by
    linarith [nonstationaryFilterFactor_nonneg σ α_seq k]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hw0

/-- Quantitative remark bound (lines 492–494): whenever `α_{k+1} ≠ 0`, the filter factor
increment satisfies `ψ^{(k + 1)} - ψ^{(k)} ≤ σ ^ 2 / α_{k+1} ^ 2`, explaining why changes become
small when `|α_{k+1}| ≫ |σ|`. -/
theorem nonstationaryFilterFactor_succ_sub_le_div_sq (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ)
    (hα : α_seq (k + 1) ≠ 0) :
    nonstationaryFilterFactor σ α_seq (k + 1) - nonstationaryFilterFactor σ α_seq k ≤
      σ ^ 2 / α_seq (k + 1) ^ 2 := by
  refine (nonstationaryFilterFactor_succ_sub_le σ α_seq k).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero hα)
    (le_add_of_nonneg_left (sq_nonneg _))

/-- Absolute-value step-change bound (lines 492–494): for `α_{k+1} ≠ 0`,
`|ψ^{(k + 1)} - ψ^{(k)}| ≤ σ ^ 2 / α_{k+1} ^ 2`. -/
theorem abs_nonstationaryFilterFactor_succ_sub_le (σ : ℝ) (α_seq : ℕ → ℝ) (k : ℕ)
    (hα : α_seq (k + 1) ≠ 0) :
    |nonstationaryFilterFactor σ α_seq (k + 1) - nonstationaryFilterFactor σ α_seq k| ≤
      σ ^ 2 / α_seq (k + 1) ^ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (nonstationaryFilterFactor_mono_succ σ α_seq k))]
  exact nonstationaryFilterFactor_succ_sub_le_div_sq σ α_seq k hα

end FilterFactorBounds

/-! ### 3. Nonstationary Filtered Solution -/

section NonstationaryFilteredSolution

/-- **Single-step SVD filter-factor update**: for a full SVD `D.IsFullSVD B_p` with strictly
positive singular values `∀ i, 0 < D.s i`, applying `iteratedTikhonovStep B_p b_tilde α` to an
SVD-filtered vector `svdFilteredSolFull D b_tilde φ` yields `svdFilteredSolFull D b_tilde` with
filter factors updated by `φ i ↦ w i + (1 - w i) * φ i` with
`w i = D.s i ^ 2 / (D.s i ^ 2 + α ^ 2)`.
Holds whenever `p ≤ q` (including `α = 0`, as in `(p + 1) × p` GKB matrices) or `α ≠ 0`. -/
theorem iteratedTikhonovStep_svdFilteredSolFull {q p : ℕ}
    {D : Matrix.FullSVD q p} {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p)
    (hs : ∀ i : Fin (min q p), 0 < D.s i) (b_tilde : EuclideanSpace ℝ (Fin q))
    (φ : Fin (min q p) → ℝ) {α : ℝ} (hreg : p ≤ q ∨ α ≠ 0) :
    iteratedTikhonovStep B_p b_tilde α (svdFilteredSolFull D b_tilde φ) =
      svdFilteredSolFull D b_tilde
        (fun i ↦ let w := D.s i ^ 2 / (D.s i ^ 2 + α ^ 2); w + (1 - w) * φ i) := by
  have hDfull := (Matrix.FullSVD.isFullSVD_def D B_p).mp hD
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hDfull.2.1
  have hDc : D.toThin.IsCompactSVD B_p := hD.toOrderedThinSVD.1
  have hinv := inv_gram_add_smul_one_eq hD hs hreg
  have hinv_col : ∀ i : Fin (min q p),
      (B_pᵀ * B_p + α ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin
          (WithLp.toLp 2 (D.toThin.V.col i)) =
        (D.s i ^ 2 + α ^ 2)⁻¹ • WithLp.toLp 2 (D.toThin.V.col i) := by
    intro i
    let i_p : Fin p := Fin.castLE (min_le_right q p) i
    have hi_q : i_p.1 < q := lt_of_lt_of_le i.2 (min_le_left q p)
    have hVcol : WithLp.toLp 2 (D.toThin.V.col i) = WithLp.toLp 2 (D.V.col i_p) := by
      ext r
      simp [Matrix.FullSVD.toThin_V, i_p]
    rw [hVcol, hinv, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      transpose_toEuclideanLin_col_eq_single_of_ortho hVtV i_p, toEuclideanLin_diagonal_single,
      map_smul, toEuclideanLin_single_one, fullSingularValues_of_lt D hi_q,
      show (⟨i_p.1, Nat.lt_min.2 ⟨hi_q, i_p.2⟩⟩ : Fin (min q p)) = i from Fin.ext rfl]
  have htik_rhs :
      (B_p.tikhonovMatrix (α ^ 2)).toEuclideanLin b_tilde =
        svdFilteredSolFull D b_tilde (fun i ↦ D.s i ^ 2 / (D.s i ^ 2 + α ^ 2)) := by
    rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq, toEuclideanLin_mul_apply,
      transpose_toEuclideanLin_eq_sum_compactSVD hDc b_tilde, map_sum, svdFilteredSolFull_def,
      svdFilteredSol_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hinv_col i, smul_smul, Matrix.FullSVD.toThin_s]
    congr 1
    field_simp [(hs i).ne']
  have htik_gram :
      (B_p.tikhonovMatrix (α ^ 2)).toEuclideanLin
          (B_p.toEuclideanLin (svdFilteredSolFull D b_tilde φ)) =
        svdFilteredSolFull D b_tilde
          (fun i ↦ (D.s i ^ 2 / (D.s i ^ 2 + α ^ 2)) * φ i) := by
    rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq, toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply B_pᵀ B_p]
    simp only [svdFilteredSolFull_def, svdFilteredSol_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, transpose_mul_self_toEuclideanLin_col_V hDc i, map_smul, hinv_col i,
      smul_smul, smul_smul, Matrix.FullSVD.toThin_s]
    congr 1
    ring
  rw [iteratedTikhonovStep_def, map_sub, htik_rhs, htik_gram]
  simp only [svdFilteredSolFull_def, svdFilteredSol_def, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← add_smul, ← sub_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [Matrix.FullSVD.toThin_s]
  ring

/-- **Nonstationary filtered solution of PIT (`\label{prop:nonStationary_FF}`, general full-SVD
form)**: for any `D.IsFullSVD B_p` with
`∀ i, 0 < D.s i`, assuming `p ≤ q` or nonzero regularization parameters `α_seq j ≠ 0` for
`1 ≤ j ≤ k`, the `k`-th projected nonstationary PIT iterate starting from `y₀ = 0` equals
`svdFilteredSolFull D b_tilde (fun i ↦ nonstationaryFilterFactor (D.s i) α_seq k)`. -/
theorem nonstationaryPitProjIterate_eq_svdFilteredSol {q p : ℕ}
    {D : Matrix.FullSVD q p} {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p)
    (hs : ∀ i : Fin (min q p), 0 < D.s i) (b_tilde : EuclideanSpace ℝ (Fin q))
    (α_seq : ℕ → ℝ) (k : ℕ) (hreg : p ≤ q ∨ ∀ j, 1 ≤ j → j ≤ k → α_seq j ≠ 0) :
    nonstationaryPitProjIterate B_p b_tilde α_seq 0 k =
      svdFilteredSolFull D b_tilde (fun i ↦ nonstationaryFilterFactor (D.s i) α_seq k) := by
  induction k with
  | zero =>
    rw [nonstationaryPitProjIterate_zero,
      show (fun i ↦ nonstationaryFilterFactor (D.s i) α_seq 0) = 0 from
        funext fun i ↦ nonstationaryFilterFactor_zero _ _,
      svdFilteredSolFull_zero_filter]
  | succ k ih =>
    have hreg_k : p ≤ q ∨ ∀ j, 1 ≤ j → j ≤ k → α_seq j ≠ 0 :=
      hreg.imp_right fun h j hj1 hjk ↦ h j hj1 (Nat.le_succ_of_le hjk)
    have hreg_step : p ≤ q ∨ α_seq (k + 1) ≠ 0 :=
      hreg.imp_right fun h ↦ h (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) le_rfl
    rw [nonstationaryPitProjIterate_succ, ih hreg_k,
      iteratedTikhonovStep_svdFilteredSolFull hD hs b_tilde _ hreg_step]
    simp only [nonstationaryFilterFactor_succ]

/-- **Filtered solution of nonstationary PIT (`\label{prop:nonStationary_FF}`, GKB
specialization)**: under `IsGKBDecomp A b U_p V_p B_p`,
positivity of all singular values of `B_p` and `p ≤ p + 1` hold automatically, so for every
`D.IsFullSVD B_p`, every `α_seq : ℕ → ℝ`, and every `k : ℕ`,
`nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq 0 k =
svdFilteredSolFull D (projectedRhs U_p b) (fun i ↦ nonstationaryFilterFactor (D.s i) α_seq k)`. -/
theorem nonstationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α_seq : ℕ → ℝ) (k : ℕ) :
    nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq 0 k =
      svdFilteredSolFull D (projectedRhs U_p b)
        (fun i ↦ nonstationaryFilterFactor (D.s i) α_seq k) :=
  nonstationaryPitProjIterate_eq_svdFilteredSol hD (h.fullSVD_singularValues_pos hD)
    (projectedRhs U_p b) α_seq k (Or.inl (Nat.le_succ p))

/-- **Projected full-space filtered representation (`x^{(k)} = V_p y^{(k)}`)**: under
`IsGKBDecomp A b U_p V_p B_p` and `D.IsFullSVD B_p`, the full-space nonstationary PIT iterate
expands in the mapped right singular vectors `V_p * D.toThin.V`. -/
theorem nonstationaryPitIterate_eq_sum_V {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α_seq : ℕ → ℝ) (k : ℕ) :
    nonstationaryPitIterate V_p B_p (projectedRhs U_p b) α_seq 0 k =
      ∑ i : Fin (min (p + 1) p),
        (nonstationaryFilterFactor (D.s i) α_seq k *
          (⟪WithLp.toLp 2 (D.toThin.U.col i), projectedRhs U_p b⟫_ℝ / D.s i)) •
          WithLp.toLp 2 ((V_p * D.toThin.V).col i) := by
  rw [nonstationaryPitIterate_def,
    nonstationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp h hD α_seq k,
    svdFilteredSolFull_def, svdFilteredSol_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  rfl

end NonstationaryFilteredSolution

/-! ### 4. Constant-Parameter Collapse -/

section ConstantParameterCollapse

/-- Congruence of `nonstationaryFilterFactor` for parameter sequences agreeing on `1 ≤ j ≤ k`. -/
theorem nonstationaryFilterFactor_eq_of_eq_on {σ : ℝ} {α_seq₁ α_seq₂ : ℕ → ℝ} {k : ℕ}
    (hα : ∀ j, 1 ≤ j → j ≤ k → α_seq₁ j = α_seq₂ j) :
    nonstationaryFilterFactor σ α_seq₁ k = nonstationaryFilterFactor σ α_seq₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nonstationaryFilterFactor_succ, nonstationaryFilterFactor_succ,
      ih (fun j hj1 hjk ↦ hα j hj1 (Nat.le_succ_of_le hjk)),
      hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) le_rfl]

/-- **Constant-parameter collapse of filter factors**: when
`α_seq j = α` for all `1 ≤ j` and `σ ^ 2 + α ^ 2 ≠ 0`, `nonstationaryFilterFactor σ α_seq k`
coincides with `stationaryFilterFactor σ α k`. -/
theorem nonstationaryFilterFactor_eq_stationaryFilterFactor {σ α : ℝ} {α_seq : ℕ → ℝ}
    (hα : ∀ j, 1 ≤ j → α_seq j = α) (hσα : σ ^ 2 + α ^ 2 ≠ 0) (k : ℕ) :
    nonstationaryFilterFactor σ α_seq k = stationaryFilterFactor σ α k := by
  rw [nonstationaryFilterFactor_eq_of_eq_on (fun j hj _ ↦ hα j hj),
    nonstationaryFilterFactor_const_eq hσα k]

/-- **Equivalence of stationary and nonstationary filtered solutions**:
when `α_seq j = α` for all `1 ≤ j` and `α ≠ 0`, the nonstationary PIT iterates and filter factors
coincide identically with those of stationary PIT. -/
theorem nonstationaryPitProjIterate_const_eq_stationary_filtered {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p)
    {α_seq : ℕ → ℝ} {α : ℝ} (hα : ∀ j, 1 ≤ j → α_seq j = α) (hα0 : α ≠ 0) (k : ℕ) :
    nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq 0 k =
        stationaryPitProjIterate B_p (projectedRhs U_p b) α 0 k ∧
      svdFilteredSolFull D (projectedRhs U_p b)
          (fun i ↦ nonstationaryFilterFactor (D.s i) α_seq k) =
        svdFilteredSolFull D (projectedRhs U_p b)
          (fun i ↦ stationaryFilterFactor (D.s i) α k) ∧
      nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq 0 k =
        svdFilteredSolFull D (projectedRhs U_p b)
          (fun i ↦ stationaryFilterFactor (D.s i) α k) := by
  have hconst := nonstationaryPitProjIterate_const B_p (projectedRhs U_p b) hα 0 k
  have hfilt :
      (fun i ↦ nonstationaryFilterFactor (D.s i) α_seq k) =
        fun i ↦ stationaryFilterFactor (D.s i) α k :=
    funext fun i ↦ nonstationaryFilterFactor_eq_stationaryFilterFactor hα
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα0)).ne' k
  exact ⟨hconst, congrArg (svdFilteredSolFull D (projectedRhs U_p b)) hfilt,
    hconst.trans (stationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp h hD hα0 k)⟩

end ConstantParameterCollapse

/-! ### 5. Effective Filter Factors for PIT (`\label{effectiveFF}`, Section 5.1) -/

section EffectiveFilterFactorsPIT

private lemma svdFilteredSolFull_eq_sum_reindexed {q p : ℕ} (hpq : p ≤ q)
    (D : Matrix.FullSVD q p) (b_tilde : EuclideanSpace ℝ (Fin q))
    (φ : Fin (min q p) → ℝ) :
    svdFilteredSolFull D b_tilde φ =
      ∑ i : Fin p,
        (φ (Fin.cast (Nat.min_eq_right hpq).symm i) *
          (⟪WithLp.toLp 2 ((D.U.submatrix id (Fin.castLE hpq)).col i), b_tilde⟫_ℝ /
            D.s (Fin.cast (Nat.min_eq_right hpq).symm i))) •
          WithLp.toLp 2 (D.V.col i) := by
  rw [svdFilteredSolFull_def, svdFilteredSol_def]
  refine Fintype.sum_equiv (finCongr (Nat.min_eq_right hpq)) _ _ fun j ↦ ?_
  have hj_cast : Fin.cast (Nat.min_eq_right hpq).symm (finCongr (Nat.min_eq_right hpq) j) = j :=
    Fin.ext rfl
  have hUcol :
      (D.U.submatrix id (Fin.castLE hpq)).col (finCongr (Nat.min_eq_right hpq) j) =
        D.toThin.U.col j := by
    ext r
    simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq, Matrix.FullSVD.toThin_U]
    exact congrArg (D.U r) (Fin.ext rfl)
  have hVcol : D.V.col (finCongr (Nat.min_eq_right hpq) j) = D.toThin.V.col j := by
    ext r
    simp only [Matrix.col_apply, Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq]
    exact congrArg (D.V r) (Fin.ext rfl)
  rw [hj_cast, hUcol, hVcol, Matrix.FullSVD.toThin_s]

/-- **Exact recovery of nonstationary PIT filter factors via effective filter factors
(`\label{effectiveFF}`, Section 5.1)**: under `IsGKBDecomp A b U_p V_p B_p` and `D.IsFullSVD B_p`,
if `⟪u_hat_j, b_tilde⟫_ℝ ≠ 0`, then `effectiveFilterFactor` evaluated on the `k`-th projected
nonstationary PIT iterate recovers `nonstationaryFilterFactor (D.s _) α_seq k`. -/
theorem effectiveFilterFactor_nonstationaryPit {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α_seq : ℕ → ℝ) (k : ℕ)
    (j : Fin p)
    (hb : ⟪WithLp.toLp 2 (D.U.col j.castSucc), projectedRhs U_p b⟫_ℝ ≠ 0) :
    effectiveFilterFactor (D.U.submatrix id (Fin.castLE (Nat.le_succ p)))
        (fun i ↦ D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm i))
        D.V (projectedRhs U_p b)
        (nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq 0 k) j =
      nonstationaryFilterFactor
        (D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j)) α_seq k := by
  have hV : D.Vᵀ * D.V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp
      ((Matrix.FullSVD.isFullSVD_def D B_p).mp hD).2.1
  have hy : nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq 0 k =
      ∑ i : Fin p,
        (nonstationaryFilterFactor
            (D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm i)) α_seq k *
          (⟪WithLp.toLp 2 ((D.U.submatrix id (Fin.castLE (Nat.le_succ p))).col i),
              projectedRhs U_p b⟫_ℝ /
            D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm i))) •
          WithLp.toLp 2 (D.V.col i) := by
    rw [nonstationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp h hD α_seq k]
    exact svdFilteredSolFull_eq_sum_reindexed (Nat.le_succ p) D (projectedRhs U_p b) _
  have hσ : D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j) ≠ 0 :=
    (h.fullSVD_singularValues_pos hD _).ne'
  have hUcol : (D.U.submatrix id (Fin.castLE (Nat.le_succ p))).col j = D.U.col j.castSucc := by
    ext r
    rfl
  exact effectiveFilterFactor_nonstationary_eq
    (D.U.submatrix id (Fin.castLE (Nat.le_succ p)))
    (fun i ↦ D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm i))
    D.V (projectedRhs U_p b) (fun _ ↦ α_seq) k _ j hV hy hσ (by simpa only [hUcol] using hb)

/-- **Exact recovery of stationary PIT filter factors via effective filter factors
(`\label{effectiveFF}`, Section 5.1)**: under `IsGKBDecomp A b U_p V_p B_p` and `D.IsFullSVD B_p`,
if `⟪u_hat_j, b_tilde⟫_ℝ ≠ 0`, then `effectiveFilterFactor` evaluated on the `k`-th projected
stationary PIT iterate recovers `stationaryFilterFactor (D.s _) α k` for every `α : ℝ`. -/
theorem effectiveFilterFactor_stationaryPit {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α : ℝ) (k : ℕ) (j : Fin p)
    (hb : ⟪WithLp.toLp 2 (D.U.col j.castSucc), projectedRhs U_p b⟫_ℝ ≠ 0) :
    effectiveFilterFactor (D.U.submatrix id (Fin.castLE (Nat.le_succ p)))
        (fun i ↦ D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm i))
        D.V (projectedRhs U_p b)
        (stationaryPitProjIterate B_p (projectedRhs U_p b) α 0 k) j =
      stationaryFilterFactor
        (D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j)) α k := by
  have hconst : stationaryPitProjIterate B_p (projectedRhs U_p b) α 0 k =
      nonstationaryPitProjIterate B_p (projectedRhs U_p b) (fun _ ↦ α) 0 k :=
    (nonstationaryPitProjIterate_const B_p (projectedRhs U_p b) (fun _ _ ↦ rfl) 0 k).symm
  have hσ_pos : 0 < D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j) :=
    h.fullSVD_singularValues_pos hD _
  have hσα : D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j) ^ 2 + α ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ_pos) (sq_nonneg _)).ne'
  rw [hconst, effectiveFilterFactor_nonstationaryPit h hD (fun _ ↦ α) k j hb,
    nonstationaryFilterFactor_const_eq hσα k]

/-- **Floating-point error bound for nonstationary PIT effective filter factors**
(`\label{effectiveFF}`, Section 5.1): combines `effectiveFilterFactor_nonstationaryPit` with
`abs_effectiveFilterFactor_sub_fl_le_of_isOrthonormalCols` to bound the discrepancy
`|ψ_j^{(k)} - ωHat|` between the theoretical nonstationary filter factor and the floating-point
effective filter factor `ωHat`. -/
theorem abs_effectiveFilterFactor_nonstationaryPit_sub_fl_le {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α_seq : ℕ → ℝ) (k : ℕ)
    (b_tilde_hat : EuclideanSpace ℝ (Fin (p + 1))) (y_hat : EuclideanSpace ℝ (Fin p))
    (δ_y η_y : Fin p → ℝ) (δ_b η_b : Fin (p + 1) → ℝ) (qHat ωHat : ℝ)
    {u_prec : ℝ} (hu : 0 ≤ u_prec) (j : Fin p)
    (hy : ∀ i, FloatingPoint.IsFloatRound u_prec
      ((nonstationaryPitProjIterate B_p (projectedRhs U_p b) α_seq 0 k).ofLp i) (y_hat.ofLp i))
    (hb_r : ∀ i, FloatingPoint.IsFloatRound u_prec
      ((projectedRhs U_p b).ofLp i) (b_tilde_hat.ofLp i))
    (hδy : ∀ i, |δ_y i| ≤ u_prec) (hηy : ∀ i, |η_y i| ≤ u_prec)
    (hδb : ∀ i, |δ_b i| ≤ u_prec) (hηb : ∀ i, |η_b i| ≤ u_prec)
    (hεb : ((1 + u_prec) ^ (p + 2) - 1) * ‖projectedRhs U_p b‖ <
      |⟪WithLp.toLp 2 (D.U.col j.castSucc), projectedRhs U_p b⟫_ℝ|)
    (hq : FloatingPoint.IsFloatRound u_prec
      (FloatingPoint.flDot (D.V.col j) y_hat.ofLp δ_y η_y /
        FloatingPoint.flDot (D.U.col j.castSucc) b_tilde_hat.ofLp δ_b η_b) qHat)
    (hω : FloatingPoint.IsFloatRound u_prec
      (qHat * D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j)) ωHat) :
    let b_tilde := projectedRhs U_p b
    let y := nonstationaryPitProjIterate B_p b_tilde α_seq 0 k
    let σ_j := D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j)
    let u_j := WithLp.toLp 2 (D.U.col j.castSucc)
    let v_j := WithLp.toLp 2 (D.V.col j)
    |nonstationaryFilterFactor σ_j α_seq k - ωHat| ≤
      ((((1 + u_prec) ^ (p + 1) - 1) * ‖y‖ * |⟪u_j, b_tilde⟫_ℝ| +
        |⟪v_j, y⟫_ℝ| * (((1 + u_prec) ^ (p + 2) - 1) * ‖b_tilde‖)) /
        (|⟪u_j, b_tilde⟫_ℝ| *
          (|⟪u_j, b_tilde⟫_ℝ| - ((1 + u_prec) ^ (p + 2) - 1) * ‖b_tilde‖)) +
        ((1 + u_prec) ^ 2 - 1) *
          ((|⟪v_j, y⟫_ℝ| + ((1 + u_prec) ^ (p + 1) - 1) * ‖y‖) /
          (|⟪u_j, b_tilde⟫_ℝ| - ((1 + u_prec) ^ (p + 2) - 1) * ‖b_tilde‖))) *
        σ_j := by
  dsimp only
  set b_tilde := projectedRhs U_p b
  set y := nonstationaryPitProjIterate B_p b_tilde α_seq 0 k
  set U_hat : Matrix (Fin (p + 1)) (Fin p) ℝ := D.U.submatrix id (Fin.castLE (Nat.le_succ p))
  set σ_hat : Fin p → ℝ := fun i ↦ D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm i)
  have hDfull := (Matrix.FullSVD.isFullSVD_def D B_p).mp hD
  have hU_ortho : U_hat.IsOrthonormalCols :=
    isOrthonormalCols_submatrix_castLE (Nat.le_succ p) hDfull.1
  have hV_ortho : D.V.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hDfull.2.1)
  have hUcol : U_hat.col j = D.U.col j.castSucc := by
    ext r
    rfl
  have hb_ne : ⟪WithLp.toLp 2 (D.U.col j.castSucc), b_tilde⟫_ℝ ≠ 0 := by
    have hnn : 0 ≤ ((1 + u_prec) ^ (p + 2) - 1) * ‖b_tilde‖ :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (norm_nonneg _)
    exact abs_pos.mp (lt_of_le_of_lt hnn hεb)
  have hσ_pos : 0 < σ_hat j := h.fullSVD_singularValues_pos hD _
  have hbound := abs_effectiveFilterFactor_sub_fl_le_of_isOrthonormalCols σ_hat hU_ortho hV_ortho
    b_tilde b_tilde_hat y y_hat δ_y η_y δ_b η_b qHat ωHat hu j hy hb_r hδy hηy hδb hηb
    (by simpa only [hUcol] using hb_ne) (by simpa only [hUcol] using hεb)
    (by simpa only [hUcol] using hq) hω
  rw [effectiveFilterFactor_nonstationaryPit h hD α_seq k j hb_ne, abs_of_pos hσ_pos] at hbound
  simpa only [hUcol] using hbound

end EffectiveFilterFactorsPIT

end Papers.arxiv_2512_00669

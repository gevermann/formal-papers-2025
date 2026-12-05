module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.RKBUG

/-!
# Conservative RK-BUG Integrator (Algorithm 3) and Rank-Adaptive Strategy
Formalization of Section 2.3 (Algorithm 3) and Section 3.4 of *High-order BUG dynamical low-rank
integrators based on explicit
Runge--Kutta methods* (`arXiv:2502.07040v7`). -/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2502_07040

/-! ### 1. Section 2.3: Conservative Decomposition, Continuous ODE, and Algorithm 3 -/

/-- Conservative factored state `Y = K * V_consᵀ + U * S * Vᵀ` with `V_consᵀ * rem.V = 0`. -/
@[ext]
structure ConsFactoredState (ι κ : Type*) [Fintype ι] [Fintype κ] (r r_cons : ℕ)
    (V_cons : Matrix κ (Fin r_cons) ℝ) where
  /-- Conservative coefficient matrix `K = Y * V_cons`. -/
  K : Matrix ι (Fin r_cons) ℝ
  /-- Remainder rank-`r` factored state `U * S * Vᵀ` orthogonal to `V_cons`. -/
  rem : FactoredState ι κ r
  /-- Column orthogonality `V_consᵀ * rem.V = 0`. -/
  orth : V_consᵀ * rem.V = 0

section ConsSection

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Reconstructed matrix `Y = K * V_consᵀ + U * S * Vᵀ` (`main.tex:440`). -/
def ConsFactoredState.toMatrix {r r_cons : ℕ} (V_cons : Matrix κ (Fin r_cons) ℝ)
    (X : ConsFactoredState ι κ r r_cons V_cons) : Matrix ι κ ℝ := X.K * V_consᵀ + X.rem.toMatrix

lemma ConsFactoredState.toMatrix_def {r r_cons : ℕ} (V_cons : Matrix κ (Fin r_cons) ℝ)
    (X : ConsFactoredState ι κ r r_cons V_cons) :
    X.toMatrix V_cons = X.K * V_consᵀ + X.rem.toMatrix := by rfl

lemma ConsFactoredState.rem_V_transpose_mul_consBasis {r r_cons : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (X : ConsFactoredState ι κ r r_cons V_cons) :
    X.rem.Vᵀ * V_cons = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose X.orth

private lemma vtV_eq_one {r_cons : ℕ} {V_cons : Matrix κ (Fin r_cons) ℝ}
    (hVcons : V_cons.IsUnitaryCols) : V_consᵀ * V_cons = 1 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hVcons

/-- Right-multiplying `X.toMatrix V_cons` by `V_cons` recovers `X.K` when `V_cons.IsUnitaryCols`. -/
theorem ConsFactoredState.toMatrix_mul_consBasis {r r_cons : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols)
    (X : ConsFactoredState ι κ r r_cons V_cons) : X.toMatrix V_cons * V_cons = X.K := by
  rw [ConsFactoredState.toMatrix_def, Matrix.add_mul, Matrix.mul_assoc X.K, vtV_eq_one hVcons,
    Matrix.mul_one, FactoredState.toMatrix_def, Matrix.mul_assoc (X.rem.U * X.rem.S),
    X.rem_V_transpose_mul_consBasis, Matrix.mul_zero, add_zero]

private lemma consBasis_transpose_mul_one_sub [DecidableEq κ] {r_cons : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols) :
    V_consᵀ * (1 - V_cons * V_consᵀ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one,
  ← Matrix.mul_assoc V_consᵀ, vtV_eq_one hVcons, Matrix.one_mul, sub_self]

private lemma range_mul_le_left {m n p : Type*} [Fintype n] [Fintype p] (A : Matrix m n ℝ)
    (B : Matrix n p ℝ) : LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin :=
  fun _ ⟨v, hv⟩ ↦ ⟨B *ᵥ v, hv ▸ by simp [Matrix.mulVec_mulVec]⟩

private lemma consBasis_transpose_mul_perp_orthoCols [DecidableEq κ] {q_ty : Type*} [Fintype q_ty]
    {r_cons : ℕ} {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols)
    (L : Matrix κ q_ty ℝ) :
    V_consᵀ * ((1 - V_cons * V_consᵀ) * L).orthoCols = (0 : Matrix _ _ ℝ) := by
  obtain ⟨C, hC⟩ := (Matrix.range_mulVecLin_le_iff_exists_mul _ (1 - V_cons * V_consᵀ)).mp
    ((Matrix.isOrthonormalRangeBasis_orthoCols _).2.le.trans (range_mul_le_left _ L))
  rw [hC, ← Matrix.mul_assoc, consBasis_transpose_mul_one_sub hVcons, Matrix.zero_mul]

private lemma rank_le_one_sub_consBasis [DecidableEq κ] {r r_cons : ℕ}
    (V_cons : Matrix κ (Fin r_cons) ℝ) (hrc : r + r_cons ≤ Fintype.card κ) :
    r ≤ (1 - V_cons * V_consᵀ).rank := by
  have hadd := (Submodule.finrank_mono (LinearMap.range_add_le (1 - V_cons * V_consᵀ).mulVecLin
    (V_cons * V_consᵀ).mulVecLin)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [← Matrix.mulVecLin_add, sub_add_cancel] at hadd
  change (1 : Matrix κ κ ℝ).rank ≤
    (1 - V_cons * V_consᵀ).rank + (V_cons * V_consᵀ).rank at hadd
  have hrk : (V_cons * V_consᵀ).rank ≤ r_cons :=
    (Matrix.rank_mul_le_left _ _).trans (V_cons.rank_le_card_width.trans_eq (Fintype.card_fin _))
  have := (Matrix.rank_one (n := κ) (R := ℝ)).symm; omega

private lemma rangeProjector_one_sub_consBasis [DecidableEq κ] {r_cons : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols) :
    (1 - V_cons * V_consᵀ).rangeProjector = 1 - V_cons * V_consᵀ := by
  let P : Matrix κ κ ℝ := 1 - V_cons * V_consᵀ
  have hPV : P * V_cons = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    vtV_eq_one hVcons, Matrix.mul_one, sub_self]
  have hPi : P * P = P := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc P, hPV,
    Matrix.zero_mul, sub_zero]
  have h2 : P * P.rangeProjector = P.rangeProjector := by
    rw [Matrix.rangeProjector_def, ← Matrix.mul_assoc, hPi]
  have ht := congrArg Matrix.transpose (Matrix.rangeProjector_mul_eq_self P)
  rw [Matrix.transpose_mul, Matrix.transpose_rangeProjector,
    (Matrix.isSymm_one.sub (Matrix.isSymm_mul_transpose_self V_cons)).eq] at ht
  exact h2.symm.trans ht

section ConsInit

variable [DecidableEq κ] {r r_cons : ℕ} {V_cons : Matrix κ (Fin r_cons) ℝ}
  (hVcons : V_cons.IsUnitaryCols) (hrι : r ≤ Fintype.card ι) (hrc : r + r_cons ≤ Fintype.card κ)
  (X₀ : Matrix ι κ ℝ)

/-- Initial conservative decomposition of `X₀` (`main.tex:450-456`): `K₀ = X₀ * V_cons` and
rank-`r` remainder from `X₀ * Q` with `Q = (1 - V_cons * V_consᵀ).orthoCols`. -/
noncomputable def consRkBugInit : ConsFactoredState ι κ r r_cons V_cons :=
  let Q := (1 - V_cons * V_consᵀ).orthoCols
  let remQ := truncFactoredState (X₀ * Q)
    (by simpa only [Fintype.card_fin] using le_min hrι (rank_le_one_sub_consBasis V_cons hrc))
  { K := X₀ * V_cons
    rem := { U := remQ.U, S := remQ.S, V := Q * remQ.V, U_unitary := remQ.U_unitary
             V_unitary := (Matrix.isUnitaryCols_orthoCols _).mul remQ.V_unitary }
    orth := by
      obtain ⟨C, hC⟩ := (Matrix.range_mulVecLin_le_iff_exists_mul Q (1 - V_cons * V_consᵀ)).mp
        (Matrix.isOrthonormalRangeBasis_orthoCols _).2.le
      rw [← Matrix.mul_assoc, hC, ← Matrix.mul_assoc, consBasis_transpose_mul_one_sub hVcons,
        Matrix.zero_mul, Matrix.zero_mul] }

theorem consRkBugInit_K : (consRkBugInit hVcons hrι hrc X₀).K = X₀ * V_cons := by rfl

theorem consRkBugInit_mul_consBasis :
    (consRkBugInit hVcons hrι hrc X₀).toMatrix V_cons * V_cons = X₀ * V_cons :=
  (consRkBugInit hVcons hrι hrc X₀).toMatrix_mul_consBasis hVcons

/-- The initial remainder achieves the exact rank-`r` truncated SVD error of
`X₀ * (1 - V_cons * V_consᵀ)` (`main.tex:450-456`). -/
theorem frobenius_norm_sub_consRkBugInit_rem :
    ‖X₀ * (1 - V_cons * V_consᵀ) - (consRkBugInit hVcons hrι hrc X₀).rem.toMatrix‖ =
      ‖X₀ * (1 - V_cons * V_consᵀ) - (X₀ * (1 - V_cons * V_consᵀ)).truncatedSVD r‖ := by classical
  let Q := (1 - V_cons * V_consᵀ).orthoCols
  have hQ : Q.IsUnitaryCols := Matrix.isUnitaryCols_orthoCols _
  have hXp : X₀ * (1 - V_cons * V_consᵀ) = (X₀ * Q) * Qᵀ := by rw [Matrix.mul_assoc,
    Matrix.orthoCols_mul_transpose, rangeProjector_one_sub_consBasis hVcons]
  have hrem : (consRkBugInit hVcons hrι hrc X₀).rem.toMatrix = (X₀ * Q).truncatedSVD r * Qᵀ := by
    rw [FactoredState.toMatrix_def]; dsimp only [consRkBugInit]
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← FactoredState.toMatrix_def,
      toMatrix_truncFactoredState]
  have h1 : ‖X₀ * (1 - V_cons * V_consᵀ) - (consRkBugInit hVcons hrι hrc X₀).rem.toMatrix‖ =
      ‖X₀ * Q - (X₀ * Q).truncatedSVD r‖ := by
    rw [hXp, hrem, ← Matrix.sub_mul]; simpa only [Matrix.one_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryCols_one (m := ι)).frobenius_norm_twoSided hQ _
  have h2 : ‖X₀ * (1 - V_cons * V_consᵀ) - (X₀ * (1 - V_cons * V_consᵀ)).truncatedSVD r‖ =
      ‖X₀ * Q - (X₀ * Q).truncatedSVD r‖ := by
    conv_lhs => rw [hXp]
    simpa only [Matrix.one_mul, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryCols_one (m := ι)).frobenius_norm_sub_truncatedSVD_twoSided hQ (X₀ * Q) r
  exact h1.trans h2.symm

end ConsInit

/-- Subtracting `Z * V_cons * V_consᵀ` makes `factoredTangentProj X.rem` vanish on `V_cons`. -/
theorem factoredTangentProj_sub_mul_consBasis {r r_cons : ℕ} {V_cons : Matrix κ (Fin r_cons) ℝ}
    (hVcons : V_cons.IsUnitaryCols) (X : ConsFactoredState ι κ r r_cons V_cons)
    (Z : Matrix ι κ ℝ) : factoredTangentProj X.rem (Z - Z * V_cons * V_consᵀ) * V_cons = 0 := by
  have hZV : (Z - Z * (V_cons * V_consᵀ)) * V_cons = 0 := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc, vtV_eq_one hVcons, Matrix.mul_one, sub_self]
  rw [factoredTangentProj_def, Matrix.factorTangentProj_def, Matrix.add_mul, Matrix.sub_mul]
  simp only [Matrix.mul_assoc, hZV, X.rem_V_transpose_mul_consBasis, Matrix.mul_zero, sub_zero,
    add_zero]

/-- **Continuous-time local conservation**:
if `K` and `rem` satisfy the conservative factor ODEs at `t` and `range W ≤ range V_cons`, then
`s ↦ (X s).toMatrix V_cons * W` has derivative `F(t, Y(t)) * W`. -/
theorem hasDerivAt_consRkBug_local_conservation {r r_cons p : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols)
    {W : Matrix κ (Fin p) ℝ} (hW : LinearMap.range W.mulVecLin ≤ LinearMap.range V_cons.mulVecLin)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {X : ℝ → ConsFactoredState ι κ r r_cons V_cons}
    {K' : Matrix ι (Fin r_cons) ℝ} {R' : Matrix ι κ ℝ} {t : ℝ}
    (hK : HasDerivAt (fun s ↦ (X s).K) K' t) (hrem : HasDerivAt (fun s ↦ (X s).rem.toMatrix) R' t)
    (hK' : K' = F t ((X t).toMatrix V_cons) * V_cons)
    (hR' : R' = factoredTangentProj (X t).rem
      (F t ((X t).toMatrix V_cons) - F t ((X t).toMatrix V_cons) * V_cons * V_consᵀ)) :
    HasDerivAt (fun s ↦ (X s).toMatrix V_cons * W) (F t ((X t).toMatrix V_cons) * W) t := by
  obtain ⟨C, hWC⟩ := (Matrix.range_mulVecLin_le_iff_exists_mul W V_cons).mp hW
  have hKV := Matrix.HasDerivAt.matrix_mul hK (hasDerivAt_const t V_consᵀ)
  simp only [Matrix.mul_zero, add_zero] at hKV
  have hfull : HasDerivAt (fun s ↦ (X s).toMatrix V_cons) (K' * V_consᵀ + R') t := by
    rw [Matrix.hasDerivAt_matrix_iff] at hKV hrem ⊢; exact fun i j ↦ by simpa only
      [ConsFactoredState.toMatrix_def, Matrix.add_apply] using (hKV i j).fun_add (hrem i j)
  have hprod := Matrix.HasDerivAt.matrix_mul hfull (hasDerivAt_const t W)
  simp only [Matrix.mul_zero, add_zero] at hprod
  exact (calc (K' * V_consᵀ + R') * W
    _ = K' * (V_consᵀ * V_cons) * C + (R' * V_cons) * C := by
      rw [hWC, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = F t ((X t).toMatrix V_cons) * W := by
      rw [hK', hR', vtV_eq_one hVcons, Matrix.mul_one,
        factoredTangentProj_sub_mul_consBasis hVcons, Matrix.zero_mul, add_zero, hWC,
        Matrix.mul_assoc]) ▸ hprod

/-! #### Algorithm 3: Conservative RK-BUG Integrator -/

private lemma range_le_of_inl_col {m p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix m p ℝ) (B : Matrix m (p ⊕ q) ℝ) (hcol : ∀ row c, B row (Sum.inl c) = A row c) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  rintro _ ⟨v, rfl⟩; refine ⟨Sum.elim v 0, ?_⟩; ext row; simp [Matrix.mulVec, dotProduct, hcol]

private lemma rank_le_perp_of_range_V_le [DecidableEq κ] {q_ty : Type*} [Fintype q_ty]
    {r r_cons : ℕ} {V_cons : Matrix κ (Fin r_cons) ℝ} (X : ConsFactoredState ι κ r r_cons V_cons)
    {L : Matrix κ q_ty ℝ} (hVL : LinearMap.range X.rem.V.mulVecLin ≤ LinearMap.range L.mulVecLin) :
    r ≤ ((1 - V_cons * V_consᵀ) * L).rank := by
  obtain ⟨C, hC⟩ := (Matrix.range_mulVecLin_le_iff_exists_mul X.rem.V L).mp hVL
  have hVfix : (1 - V_cons * V_consᵀ) * X.rem.V = X.rem.V := by rw [Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, X.orth, Matrix.mul_zero, sub_zero]
  have hr : LinearMap.range X.rem.V.mulVecLin ≤ LinearMap.range
      ((1 - V_cons * V_consᵀ) * L).mulVecLin := by
    rw [← hVfix, hC, ← Matrix.mul_assoc]; exact range_mul_le_left _ C
  exact (X.rem.V_unitary.rank_eq_card.trans (Fintype.card_fin r)).symm.trans_le
    (Submodule.finrank_mono hr)

section ConsStage

variable {s r r_cons : ℕ} (V_cons : Matrix κ (Fin r_cons) ℝ) (T : ButcherTableau s)
  (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
  (X : ConsFactoredState ι κ r r_cons V_cons) (i : Fin s)
  (prev : ∀ j : Fin s, j.1 < i.1 → ConsFactoredState ι κ r r_cons V_cons)

/-- Assembled left block matrix for internal stage `i : Fin s` of Algorithm 3 (`main.tex:473`). -/
noncomputable def consRkBugStageKMat : Matrix ι (Fin r ⊕ (Fin i.1 × (Fin r ⊕ Fin r))) ℝ :=
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.rem.U row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (prev ⟨j, hj.trans i.2⟩ hj).rem.U) row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ => let Yj := prev ⟨j, hj.trans i.2⟩ hj
        (alphaInd T i ⟨j, hj.trans i.2⟩ •
          (F (t_k + h * T.nodes ⟨j, hj.trans i.2⟩) (Yj.toMatrix V_cons) * Yj.rem.V)) row c

/-- Assembled right block matrix for internal stage `i : Fin s` of Algorithm 3 (`main.tex:474`). -/
noncomputable def consRkBugStageLMat : Matrix κ (Fin r ⊕ (Fin i.1 × (Fin r ⊕ Fin r))) ℝ :=
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.rem.V row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (prev ⟨j, hj.trans i.2⟩ hj).rem.V) row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ => let Yj := prev ⟨j, hj.trans i.2⟩ hj
        (alphaInd T i ⟨j, hj.trans i.2⟩ •
          ((F (t_k + h * T.nodes ⟨j, hj.trans i.2⟩) (Yj.toMatrix V_cons))ᵀ * Yj.rem.U)) row c

theorem rank_le_consRkBugStageKMat : r ≤ (consRkBugStageKMat V_cons T F t_k h X i prev).rank :=
  (X.rem.U_unitary.rank_eq_card.trans (Fintype.card_fin r)).symm.trans_le
    (Submodule.finrank_mono (range_le_of_inl_col X.rem.U _ fun _ _ ↦ rfl))

/-- Orthonormalized conservative-orthogonal stage right basis (Algorithm 3, line 9). -/
noncomputable def consRkBugStageRightBasis [DecidableEq κ] : Matrix κ
    (Fin ((1 - V_cons * V_consᵀ) * consRkBugStageLMat V_cons T F t_k h X i prev).rank) ℝ :=
  ((1 - V_cons * V_consᵀ) * consRkBugStageLMat V_cons T F t_k h X i prev).orthoCols

theorem isUnitaryCols_consRkBugStageRightBasis [DecidableEq κ] :
    (consRkBugStageRightBasis V_cons T F t_k h X i prev).IsUnitaryCols :=
  Matrix.isUnitaryCols_orthoCols _

theorem rank_le_consRkBugStageLMat_perp [DecidableEq κ] :
    r ≤ ((1 - V_cons * V_consᵀ) * consRkBugStageLMat V_cons T F t_k h X i prev).rank :=
  rank_le_perp_of_range_V_le X (range_le_of_inl_col X.rem.V _ fun _ _ ↦ rfl)

end ConsStage

theorem consBasis_transpose_mul_consRkBugStageRightBasis [DecidableEq κ] {s r r_cons : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols) (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons)
    (i : Fin s) (prev : ∀ j : Fin s, j.1 < i.1 → ConsFactoredState ι κ r r_cons V_cons) :
    V_consᵀ * consRkBugStageRightBasis V_cons T F t_k h X i prev = (0 : Matrix _ _ ℝ) :=
  consBasis_transpose_mul_perp_orthoCols hVcons _

private noncomputable def consRkBugTruncStep [DecidableEq κ] {p_ty q_ty : Type*} [Fintype p_ty]
    [Fintype q_ty] {r r_cons : ℕ} {V_cons : Matrix κ (Fin r_cons) ℝ}
    (hVcons : V_cons.IsUnitaryCols) (K_next : Matrix ι (Fin r_cons) ℝ) (Kmat : Matrix ι p_ty ℝ)
    (Lmat : Matrix κ q_ty ℝ) (rhs : Matrix ι κ ℝ) (hrK : r ≤ Kmat.rank)
    (hrL : r ≤ ((1 - V_cons * V_consᵀ) * Lmat).rank) : ConsFactoredState ι κ r r_cons V_cons :=
  let Lperp : Matrix κ q_ty ℝ := (1 - V_cons * V_consᵀ) * Lmat
  let Uhat := Kmat.orthoCols; let Vhat : Matrix κ (Fin Lperp.rank) ℝ := Lperp.orthoCols
  let Tsvd := truncFactoredState (Uhatᵀ * rhs * Vhat) (by
    simpa only [Fintype.card_fin] using le_min hrK hrL)
  { K := K_next
    rem := { U := Uhat * Tsvd.U, S := Tsvd.S, V := Vhat * Tsvd.V
             U_unitary := (Matrix.isUnitaryCols_orthoCols Kmat).mul Tsvd.U_unitary
             V_unitary := (Matrix.isUnitaryCols_orthoCols Lperp).mul Tsvd.V_unitary }
    orth := by rw [← Matrix.mul_assoc, consBasis_transpose_mul_perp_orthoCols hVcons Lmat,
      Matrix.zero_mul] }

section ConsAlgFinal

variable [DecidableEq κ] {s r r_cons : ℕ} {V_cons : Matrix κ (Fin r_cons) ℝ}
  (hVcons : V_cons.IsUnitaryCols) (T : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)

/-- Factored stage states `i ↦ (K_{(i)}, U_{(i)}, S_{(i)}, V_{(i)})` of Algorithm 3. -/
noncomputable def consRkBugStages (t_k h : ℝ)
    (X : ConsFactoredState ι κ r r_cons V_cons) : Fin s → ConsFactoredState ι κ r r_cons V_cons
  | ⟨0, _⟩ => X
  | ⟨n + 1, hn⟩ =>
    let i : Fin s := ⟨n + 1, hn⟩
    let prev : ∀ j : Fin s, j.1 < i.1 → ConsFactoredState ι κ r r_cons V_cons :=
      fun j _ ↦ consRkBugStages t_k h X j
    let sumF : Matrix ι κ ℝ := ∑ j : Fin s, if hj : j.1 < i.1 then
      T.matrix i j • F (t_k + h * T.nodes j) ((prev j hj).toMatrix V_cons) else 0
    consRkBugTruncStep hVcons (X.K + h • sumF * V_cons) (consRkBugStageKMat V_cons T F t_k h X
      i prev) (consRkBugStageLMat V_cons T F t_k h X i prev) (X.rem.toMatrix + h • sumF)
      (rank_le_consRkBugStageKMat V_cons T F t_k h X i prev)
      (rank_le_consRkBugStageLMat_perp V_cons T F t_k h X i prev)
termination_by i => i.1
decreasing_by omega

@[simp] lemma consRkBugStages_zero [NeZero s] (t_k h : ℝ)
    (X : ConsFactoredState ι κ r r_cons V_cons) :
    consRkBugStages hVcons T F t_k h X 0 = X := by rw [consRkBugStages.eq_def]; rfl

/-- Assembled left block matrix for the final update `k → k+1` of Algorithm 3 (`main.tex:483`). -/
noncomputable def consRkBugFinalKMat (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    Matrix ι (Fin r ⊕ (Fin s × (Fin r ⊕ Fin r))) ℝ :=
  let st := consRkBugStages hVcons T F t_k h X
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.rem.U row c
    | Sum.inr ⟨j, Sum.inl c⟩ => (betaInd T j • (st j).rem.U) row c
    | Sum.inr ⟨j, Sum.inr c⟩ =>
        (betaInd T j • (F (t_k + h * T.nodes j) ((st j).toMatrix V_cons) * (st j).rem.V)) row c

/-- Assembled right block matrix for the final update `k → k+1` of Algorithm 3 (`main.tex:484`). -/
noncomputable def consRkBugFinalLMat (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    Matrix κ (Fin r ⊕ (Fin s × (Fin r ⊕ Fin r))) ℝ :=
  let st := consRkBugStages hVcons T F t_k h X
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.rem.V row c
    | Sum.inr ⟨j, Sum.inl c⟩ => (betaInd T j • (st j).rem.V) row c
    | Sum.inr ⟨j, Sum.inr c⟩ => (betaInd T j •
        ((F (t_k + h * T.nodes j) ((st j).toMatrix V_cons))ᵀ * (st j).rem.U)) row c

/-- Orthonormalized conservative-orthogonal final right basis (Algorithm 3, line 19). -/
noncomputable def consRkBugFinalRightBasis (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    Matrix κ (Fin ((1 - V_cons * V_consᵀ) * consRkBugFinalLMat hVcons T F t_k h X).rank) ℝ :=
  ((1 - V_cons * V_consᵀ) * consRkBugFinalLMat hVcons T F t_k h X).orthoCols

theorem isUnitaryCols_consRkBugFinalRightBasis (t_k h : ℝ)
    (X : ConsFactoredState ι κ r r_cons V_cons) :
    (consRkBugFinalRightBasis hVcons T F t_k h X).IsUnitaryCols := Matrix.isUnitaryCols_orthoCols _

theorem consBasis_transpose_mul_consRkBugFinalRightBasis (t_k h : ℝ)
    (X : ConsFactoredState ι κ r r_cons V_cons) :
    V_consᵀ * consRkBugFinalRightBasis hVcons T F t_k h X = (0 : Matrix _ _ ℝ) :=
  consBasis_transpose_mul_perp_orthoCols hVcons _

theorem rank_le_consRkBugFinalKMat (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    r ≤ (consRkBugFinalKMat hVcons T F t_k h X).rank :=
  (X.rem.U_unitary.rank_eq_card.trans (Fintype.card_fin r)).symm.trans_le
    (Submodule.finrank_mono (range_le_of_inl_col X.rem.U _ fun _ _ ↦ rfl))

theorem rank_le_consRkBugFinalLMat_perp (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    r ≤ ((1 - V_cons * V_consᵀ) * consRkBugFinalLMat hVcons T F t_k h X).rank :=
  rank_le_perp_of_range_V_le X (range_le_of_inl_col X.rem.V _ fun _ _ ↦ rfl)

/-- One step of the conservative explicit RK-BUG integrator. -/
noncomputable def consRkBugStep (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    ConsFactoredState ι κ r r_cons V_cons :=
  let sumF : Matrix ι κ ℝ := ∑ i : Fin s, T.weights i • F (t_k + h * T.nodes i)
    ((consRkBugStages hVcons T F t_k h X i).toMatrix V_cons)
  consRkBugTruncStep hVcons (X.K + h • sumF * V_cons) (consRkBugFinalKMat hVcons T F t_k h X)
    (consRkBugFinalLMat hVcons T F t_k h X) (X.rem.toMatrix + h • sumF)
    (rank_le_consRkBugFinalKMat _ _ _ _ _ _) (rank_le_consRkBugFinalLMat_perp _ _ _ _ _ _)

lemma consRkBugStep_K (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    (consRkBugStep hVcons T F t_k h X).K = X.K + h • ∑ i : Fin s, T.weights i •
      F (t_k + h * T.nodes i) ((consRkBugStages hVcons T F t_k h X i).toMatrix V_cons) *
      V_cons := by simp only [consRkBugStep, consRkBugTruncStep, Matrix.smul_mul, Matrix.sum_mul]

/-- Multi-step rollout `k ↦ X_k` of the conservative explicit RK-BUG integrator. -/
noncomputable def consRkBugRollout (h : ℝ)
    (X₀ : ConsFactoredState ι κ r r_cons V_cons) : ℕ → ConsFactoredState ι κ r r_cons V_cons
  | 0 => X₀
  | k + 1 => consRkBugStep hVcons T F ((k : ℝ) * h) h (consRkBugRollout h X₀ k)

@[simp] lemma consRkBugRollout_zero (h : ℝ) (X₀ : ConsFactoredState ι κ r r_cons V_cons) :
    consRkBugRollout hVcons T F h X₀ 0 = X₀ := by rfl

lemma consRkBugRollout_succ (h : ℝ) (X₀ : ConsFactoredState ι κ r r_cons V_cons) (k : ℕ) :
    consRkBugRollout hVcons T F h X₀ (k + 1) =
      consRkBugStep hVcons T F ((k : ℝ) * h) h (consRkBugRollout hVcons T F h X₀ k) := by rfl

/-- **Exact discrete projection onto `V_cons` (`main.tex:482`)**. -/
theorem consRkBugStep_mul_consBasis (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    (consRkBugStep hVcons T F t_k h X).toMatrix V_cons * V_cons = X.K + h • ∑ i : Fin s,
      T.weights i • F (t_k + h * T.nodes i)
        ((consRkBugStages hVcons T F t_k h X i).toMatrix V_cons) * V_cons := by
  rw [(consRkBugStep hVcons T F t_k h X).toMatrix_mul_consBasis hVcons, consRkBugStep_K]

end ConsAlgFinal

/-- **Exact local conservation for arbitrary weight directions `W` (`main.tex:424-458`)**. -/
theorem consRkBugStep_mul_weights [DecidableEq κ] {s r r_cons p : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols) {W : Matrix κ (Fin p) ℝ}
    (hW : LinearMap.range W.mulVecLin ≤ LinearMap.range V_cons.mulVecLin) (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : ConsFactoredState ι κ r r_cons V_cons) :
    (consRkBugStep hVcons T F t_k h X).toMatrix V_cons * W = X.toMatrix V_cons * W +
      h • ∑ i : Fin s, T.weights i • F (t_k + h * T.nodes i)
        ((consRkBugStages hVcons T F t_k h X i).toMatrix V_cons) * W := by
  obtain ⟨C, rfl⟩ := (Matrix.range_mulVecLin_le_iff_exists_mul W V_cons).mp hW
  rw [← Matrix.mul_assoc _ V_cons C, consRkBugStep_mul_consBasis, Matrix.add_mul,
    ← X.toMatrix_mul_consBasis hVcons, Matrix.mul_assoc (X.toMatrix V_cons), Matrix.smul_mul,
    Matrix.sum_mul]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ Matrix.mul_assoc _ V_cons C

/-- **Exact multi-step global invariant preservation (`main.tex:434, 458`)**. -/
theorem consRkBugRollout_invariant_eq [DecidableEq κ] {s r r_cons p q : ℕ}
    {V_cons : Matrix κ (Fin r_cons) ℝ} (hVcons : V_cons.IsUnitaryCols) {W : Matrix κ (Fin p) ℝ}
    (hW : LinearMap.range W.mulVecLin ≤ LinearMap.range V_cons.mulVecLin)
    (w_x : Matrix ι (Fin q) ℝ) (T : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (hwF : ∀ t Z, w_xᵀ * F t Z * W = 0) (h : ℝ) (X₀ : ConsFactoredState ι κ r r_cons V_cons)
    (k : ℕ) : w_xᵀ * ((consRkBugRollout hVcons T F h X₀ k).toMatrix V_cons * W) =
      w_xᵀ * (X₀.toMatrix V_cons * W) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [consRkBugRollout_succ, consRkBugStep_mul_weights hVcons hW, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_sum, Finset.sum_eq_zero (fun i _ ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hwF, smul_zero]),
      smul_zero, add_zero, ih]

/-- **Non-vacuity witness for conservative RK-BUG (`Fin 3 × Fin 3`, Heun's method)**. -/
theorem consRkBug_nonvacuous_conservation :
    let V_cons : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    let w_x : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![1]]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 0, 1], ![0, -1, -1]]
    let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ Z ↦ A * Z
    let X₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![0, 0, 2], ![1, 0, 0]]
    ∃ (hVcons : V_cons.IsUnitaryCols),
      let Y₀ := consRkBugInit (r := 1) hVcons (by decide) (by decide) X₀
      V_cons ≠ 0 ∧ F 0 (Y₀.toMatrix V_cons) * V_cons ≠ 0 ∧
        w_xᵀ * (Y₀.toMatrix V_cons * V_cons) = Matrix.of ![![3]] ∧
        ∀ k : ℕ, w_xᵀ * ((consRkBugRollout hVcons _root_.heunTableau F (1 / 2) Y₀ k).toMatrix
          V_cons * V_cons) = Matrix.of ![![3]] := by
  intro V_cons w_x A F X₀
  have hVcons : V_cons.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V_cons, Matrix.mul_apply, Fin.sum_univ_three]
  have hinit : w_xᵀ * (X₀ * V_cons) = Matrix.of ![![3]] := by
    ext i j; fin_cases i; fin_cases j
    simp [w_x, X₀, V_cons, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  refine ⟨hVcons, fun h0 ↦ by simpa [V_cons] using congr_fun₂ h0 0 0, fun h0 ↦ ?_,
    by rw [consRkBugInit_mul_consBasis]; exact hinit, fun k ↦ ?_⟩
  · dsimp only [F] at h0; rw [Matrix.mul_assoc, consRkBugInit_mul_consBasis] at h0
    have h00 := congr_fun₂ h0 0 0; simp [A, X₀, V_cons, Matrix.mul_apply, Fin.sum_univ_three] at h00
  · have hwA : w_xᵀ * A = 0 := by
      ext i j; fin_cases i; fin_cases j <;> simp [w_x, A, Matrix.mul_apply, Fin.sum_univ_three]
    rw [consRkBugRollout_invariant_eq hVcons le_rfl w_x _root_.heunTableau F (fun t Z ↦ by
      dsimp only [F]; rw [← Matrix.mul_assoc w_xᵀ A Z, hwA, Matrix.zero_mul, Matrix.zero_mul]),
      consRkBugInit_mul_consBasis]; exact hinit

end ConsSection

/-! ### 2. Section 3.4: Rank-Adaptive Strategy -/

/-- Dynamic-rank factored state `(r, X)` carrying `r ≤ min(|ι|, |κ|)`. -/
structure AdaptiveState (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- Dynamic truncation rank `r` at the current step or stage. -/
  rank : ℕ
  /-- Bound `rank ≤ min(|ι|, |κ|)`. -/
  rank_le : rank ≤ min (Fintype.card ι) (Fintype.card κ)
  /-- Rank-`rank` factored state `U * S * Vᵀ`. -/
  state : FactoredState ι κ rank

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma adaptiveTruncRank_exists [DecidableEq κ] {r₀ : ℕ}
    (hr₀ : r₀ ≤ min (Fintype.card ι) (Fintype.card κ)) {tol : ℝ} (htol : 0 ≤ tol)
    (A : Matrix ι κ ℝ) : ∃ r, r₀ ≤ r ∧ r ≤ min (Fintype.card ι) (Fintype.card κ) ∧
      ‖A - A.truncatedSVD r‖ ≤ tol :=
  ⟨min (Fintype.card ι) (Fintype.card κ), hr₀, le_rfl, by
    rw [Matrix.truncatedSVD_eq_self_of_min_le A (min_comm (Fintype.card κ) (Fintype.card ι)).le,
      sub_self, norm_zero]; exact htol⟩

/-- Minimal rank `r ∈ [r₀, min(|ι|, |κ|)]` achieving `‖A - A.truncatedSVD r‖_F ≤ tol`. -/
noncomputable def adaptiveTruncRank [DecidableEq κ] (r₀ : ℕ) (tol : ℝ) (A : Matrix ι κ ℝ) : ℕ := by
  classical
  exact if h : r₀ ≤ min (Fintype.card ι) (Fintype.card κ) ∧ 0 ≤ tol then
    Nat.find (adaptiveTruncRank_exists h.1 h.2 A)
  else min r₀ (min (Fintype.card ι) (Fintype.card κ))

theorem adaptiveTruncRank_le [DecidableEq κ] (r₀ : ℕ) (tol : ℝ) (A : Matrix ι κ ℝ) :
    adaptiveTruncRank r₀ tol A ≤ min (Fintype.card ι) (Fintype.card κ) := by classical
  unfold adaptiveTruncRank; split_ifs with h
  exacts [(Nat.find_spec (adaptiveTruncRank_exists h.1 h.2 A)).2.1, min_le_right _ _]

theorem adaptiveTruncRank_ge [DecidableEq κ] {r₀ : ℕ}
    (hr₀ : r₀ ≤ min (Fintype.card ι) (Fintype.card κ)) (tol : ℝ) (A : Matrix ι κ ℝ) :
    r₀ ≤ adaptiveTruncRank r₀ tol A := by classical
  unfold adaptiveTruncRank; split_ifs with h
  exacts [(Nat.find_spec (adaptiveTruncRank_exists h.1 h.2 A)).1, le_min le_rfl hr₀]

theorem adaptiveTruncRank_error_le [DecidableEq κ] {r₀ : ℕ}
    (hr₀ : r₀ ≤ min (Fintype.card ι) (Fintype.card κ)) {tol : ℝ} (htol : 0 ≤ tol)
    (A : Matrix ι κ ℝ) : ‖A - A.truncatedSVD (adaptiveTruncRank r₀ tol A)‖ ≤ tol := by
  classical unfold adaptiveTruncRank; split_ifs with h
  exacts [(Nat.find_spec (adaptiveTruncRank_exists h.1 h.2 A)).2.2, absurd ⟨hr₀, htol⟩ h]

theorem adaptiveTruncRank_minimal [DecidableEq κ] {r₀ : ℕ}
    (hr₀ : r₀ ≤ min (Fintype.card ι) (Fintype.card κ)) {tol : ℝ} (htol : 0 ≤ tol)
    (A : Matrix ι κ ℝ) {r : ℕ} (hr_ge : r₀ ≤ r)
    (hr_le : r ≤ min (Fintype.card ι) (Fintype.card κ)) (herr : ‖A - A.truncatedSVD r‖ ≤ tol) :
    adaptiveTruncRank r₀ tol A ≤ r := by classical
  unfold adaptiveTruncRank; split_ifs with h
  exacts [Nat.find_min' (adaptiveTruncRank_exists h.1 h.2 A) ⟨hr_ge, hr_le, herr⟩,
    absurd ⟨hr₀, htol⟩ h]

/-- Combined absolute/relative adaptive tolerance `max (α * h ^ (p + 1)) (β * ‖A‖_F)`. -/
noncomputable def adaptiveTol (α β h : ℝ) (p : ℕ) (A : Matrix ι κ ℝ) : ℝ :=
  max (α * h ^ (p + 1)) (β * ‖A‖)

lemma adaptiveTol_def (α β h : ℝ) (p : ℕ) (A : Matrix ι κ ℝ) :
    adaptiveTol α β h p A = max (α * h ^ (p + 1)) (β * ‖A‖) := by rfl

theorem adaptiveTol_nonneg {α β h : ℝ} (hβ : 0 ≤ β) (p : ℕ) (A : Matrix ι κ ℝ) :
    0 ≤ adaptiveTol α β h p A := le_max_of_le_right (mul_nonneg hβ (norm_nonneg A))

/-- Reconstructed matrix `X.state.toMatrix` of a dynamic-rank factored state. -/
def AdaptiveState.toMatrix (X : AdaptiveState ι κ) : Matrix ι κ ℝ := X.state.toMatrix

lemma AdaptiveState.toMatrix_def (X : AdaptiveState ι κ) : X.toMatrix = X.state.toMatrix := by rfl

/-- Rank-adaptive SVD truncation `A ↦ truncFactoredState A (adaptiveTruncRank r₀ tol A)`. -/
noncomputable def truncAdaptiveState [DecidableEq κ] (A : Matrix ι κ ℝ) (r₀ : ℕ) (tol : ℝ) :
    AdaptiveState ι κ where
  rank := adaptiveTruncRank r₀ tol A
  rank_le := adaptiveTruncRank_le r₀ tol A
  state := truncFactoredState A (adaptiveTruncRank_le r₀ tol A)

@[simp] theorem toMatrix_truncAdaptiveState [DecidableEq κ] (A : Matrix ι κ ℝ) (r₀ : ℕ) (tol : ℝ) :
    (truncAdaptiveState A r₀ tol).toMatrix = A.truncatedSVD (adaptiveTruncRank r₀ tol A) :=
  toMatrix_truncFactoredState A (adaptiveTruncRank_le r₀ tol A)

section AdaptiveStage

variable {s : ℕ} (T : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
  (X : AdaptiveState ι κ) (i : Fin s) (prev : ∀ j : Fin s, j.1 < i.1 → AdaptiveState ι κ)

/-- Assembled left block matrix for stage `i : Fin s` of rank-adaptive RK-BUG. -/
noncomputable def adaptiveRkBugStageKMat : Matrix ι (Fin X.rank ⊕ (Σ j : Fin i.1,
    Fin (prev ⟨j.1, j.2.trans i.2⟩ j.2).rank ⊕ Fin (prev ⟨j.1, j.2.trans i.2⟩ j.2).rank)) ℝ :=
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.state.U row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (prev ⟨j, hj.trans i.2⟩ hj).state.U) row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ => let Yj := prev ⟨j, hj.trans i.2⟩ hj
        (alphaInd T i ⟨j, hj.trans i.2⟩ •
          (F (t_k + h * T.nodes ⟨j, hj.trans i.2⟩) Yj.toMatrix * Yj.state.V)) row c

/-- Assembled right block matrix for stage `i : Fin s` of rank-adaptive RK-BUG. -/
noncomputable def adaptiveRkBugStageLMat : Matrix κ (Fin X.rank ⊕ (Σ j : Fin i.1,
    Fin (prev ⟨j.1, j.2.trans i.2⟩ j.2).rank ⊕ Fin (prev ⟨j.1, j.2.trans i.2⟩ j.2).rank)) ℝ :=
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.state.V row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (prev ⟨j, hj.trans i.2⟩ hj).state.V) row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ => let Yj := prev ⟨j, hj.trans i.2⟩ hj
        (alphaInd T i ⟨j, hj.trans i.2⟩ •
          ((F (t_k + h * T.nodes ⟨j, hj.trans i.2⟩) Yj.toMatrix)ᵀ * Yj.state.U)) row c

/-- Untruncated augmented stage matrix `Ŷ_{(i)}` for rank-adaptive RK-BUG. -/
noncomputable def adaptiveRkBugStageAugFromPrev : Matrix ι κ ℝ :=
  if i.1 = 0 then X.toMatrix else
    let Uhat := (adaptiveRkBugStageKMat T F t_k h X i prev).orthoCols
    let Vhat := (adaptiveRkBugStageLMat T F t_k h X i prev).orthoCols
    let rhs := X.toMatrix + h • ∑ j : Fin s, if hj : j.1 < i.1 then T.matrix i j •
      F (t_k + h * T.nodes j) (prev j hj).toMatrix else 0
    Uhat * (Uhatᵀ * rhs * Vhat) * Vhatᵀ

end AdaptiveStage

section AdaptiveAlg

variable [DecidableEq κ] {s : ℕ} (T : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
  (r₀ : ℕ) (α β : ℝ) (p : ℕ)

/-- Rank-adaptive internal stage states `i ↦ Y_{(i)}` (`main.tex:1163`). -/
noncomputable def adaptiveRkBugStages (t_k h : ℝ)
    (X : AdaptiveState ι κ) : Fin s → AdaptiveState ι κ
  | ⟨0, _⟩ => X
  | ⟨n + 1, hn⟩ =>
    let aug := adaptiveRkBugStageAugFromPrev T F t_k h X ⟨n + 1, hn⟩
      fun j _ ↦ adaptiveRkBugStages t_k h X j
    truncAdaptiveState aug r₀ (adaptiveTol α β h p aug)
termination_by i => i.1
decreasing_by omega

@[simp] lemma adaptiveRkBugStages_zero [NeZero s] (t_k h : ℝ) (X : AdaptiveState ι κ) :
    adaptiveRkBugStages T F r₀ α β p t_k h X 0 = X := by rw [adaptiveRkBugStages.eq_def]; rfl

/-- Untruncated augmented stage matrix `Ŷ_{k,i}` of rank-adaptive RK-BUG. -/
noncomputable def adaptiveRkBugAugmentedStage (t_k h : ℝ) (X : AdaptiveState ι κ) (i : Fin s) :
    Matrix ι κ ℝ :=
  adaptiveRkBugStageAugFromPrev T F t_k h X i (fun j _ ↦ adaptiveRkBugStages T F r₀ α β p t_k h X j)

@[simp] lemma adaptiveRkBugAugmentedStage_zero [NeZero s] (t_k h : ℝ) (X : AdaptiveState ι κ) :
    adaptiveRkBugAugmentedStage T F r₀ α β p t_k h X 0 = X.toMatrix := by
  simp [adaptiveRkBugAugmentedStage, adaptiveRkBugStageAugFromPrev]

/-- Assembled left block matrix for the final update `k → k+1` of rank-adaptive RK-BUG. -/
noncomputable def adaptiveRkBugFinalKMat (t_k h : ℝ) (X : AdaptiveState ι κ) :
    Matrix ι (Fin X.rank ⊕ (Σ j : Fin s, Fin (adaptiveRkBugStages T F r₀ α β p t_k h X j).rank ⊕
      Fin (adaptiveRkBugStages T F r₀ α β p t_k h X j).rank)) ℝ :=
  let st := adaptiveRkBugStages T F r₀ α β p t_k h X
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.state.U row c
    | Sum.inr ⟨j, Sum.inl c⟩ => (betaInd T j • (st j).state.U) row c
    | Sum.inr ⟨j, Sum.inr c⟩ =>
        (betaInd T j • (F (t_k + h * T.nodes j) (st j).toMatrix * (st j).state.V)) row c

/-- Assembled right block matrix for the final update `k → k+1` of rank-adaptive RK-BUG. -/
noncomputable def adaptiveRkBugFinalLMat (t_k h : ℝ) (X : AdaptiveState ι κ) :
    Matrix κ (Fin X.rank ⊕ (Σ j : Fin s, Fin (adaptiveRkBugStages T F r₀ α β p t_k h X j).rank ⊕
      Fin (adaptiveRkBugStages T F r₀ α β p t_k h X j).rank)) ℝ :=
  let st := adaptiveRkBugStages T F r₀ α β p t_k h X
  Matrix.of fun row col ↦ match col with
    | Sum.inl c => X.state.V row c
    | Sum.inr ⟨j, Sum.inl c⟩ => (betaInd T j • (st j).state.V) row c
    | Sum.inr ⟨j, Sum.inr c⟩ =>
        (betaInd T j • ((F (t_k + h * T.nodes j) (st j).toMatrix)ᵀ * (st j).state.U)) row c

/-- Untruncated augmented final matrix `Ŷ_{k+1}` of rank-adaptive RK-BUG. -/
noncomputable def adaptiveRkBugAugmentedStep (t_k h : ℝ) (X : AdaptiveState ι κ) : Matrix ι κ ℝ :=
  let Uhat := (adaptiveRkBugFinalKMat T F r₀ α β p t_k h X).orthoCols
  let Vhat := (adaptiveRkBugFinalLMat T F r₀ α β p t_k h X).orthoCols
  let rhs := X.toMatrix + h • ∑ i : Fin s, T.weights i • F (t_k + h * T.nodes i)
    (adaptiveRkBugStages T F r₀ α β p t_k h X i).toMatrix
  Uhat * (Uhatᵀ * rhs * Vhat) * Vhatᵀ

/-- One step `Y_{k+1} = ⟦Ŷ_{k+1}⟧_r` of rank-adaptive RK-BUG (`main.tex:1165`). -/
noncomputable def adaptiveRkBugStep (t_k h : ℝ) (X : AdaptiveState ι κ) : AdaptiveState ι κ :=
  let aug := adaptiveRkBugAugmentedStep T F r₀ α β p t_k h X
  truncAdaptiveState aug r₀ (adaptiveTol α β h p aug)

/-- Multi-step rollout `k ↦ X_k` of rank-adaptive RK-BUG (`main.tex:1160-1166`). -/
noncomputable def adaptiveRkBugRollout (h : ℝ) (X₀ : AdaptiveState ι κ) : ℕ → AdaptiveState ι κ
  | 0 => X₀
  | k + 1 => adaptiveRkBugStep T F r₀ α β p ((k : ℝ) * h) h (adaptiveRkBugRollout h X₀ k)

@[simp] lemma adaptiveRkBugRollout_zero (h : ℝ) (X₀ : AdaptiveState ι κ) :
    adaptiveRkBugRollout T F r₀ α β p h X₀ 0 = X₀ := by rfl

lemma adaptiveRkBugRollout_succ (h : ℝ) (X₀ : AdaptiveState ι κ) (k : ℕ) :
    adaptiveRkBugRollout T F r₀ α β p h X₀ (k + 1) = adaptiveRkBugStep T F r₀ α β p
      ((k : ℝ) * h) h (adaptiveRkBugRollout T F r₀ α β p h X₀ k) := by rfl

end AdaptiveAlg

/-- Rank lower bound invariant: every iterate of `adaptiveRkBugRollout` has rank `≥ r₀`. -/
theorem adaptiveRkBugRollout_rank_ge [DecidableEq κ] {s : ℕ} (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {r₀ : ℕ} (α β : ℝ) (p : ℕ) (h : ℝ)
    (X₀ : AdaptiveState ι κ) (hr₀ : r₀ ≤ X₀.rank) (k : ℕ) :
    r₀ ≤ (adaptiveRkBugRollout T F r₀ α β p h X₀ k).rank := by
  cases k with
  | zero => exact hr₀ | succ k => exact adaptiveTruncRank_ge (hr₀.trans X₀.rank_le) _ _

/-- **Stage truncation error guarantee (`main.tex:1163`)**. -/
theorem adaptiveRkBugStage_trunc_error_le [DecidableEq κ] {s : ℕ} (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {r₀ : ℕ}
    (hr₀ : r₀ ≤ min (Fintype.card ι) (Fintype.card κ)) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (p : ℕ)
    (t_k h : ℝ) (X : AdaptiveState ι κ) (i : Fin s) :
    ‖adaptiveRkBugAugmentedStage T F r₀ α β p t_k h X i -
        (adaptiveRkBugStages T F r₀ α β p t_k h X i).toMatrix‖ ≤
      max (α * h ^ (p + 1)) (β * ‖adaptiveRkBugAugmentedStage T F r₀ α β p t_k h X i‖) := by
  rcases i with ⟨_ | n, hn⟩
  · have : NeZero s := ⟨Nat.ne_of_gt hn⟩; rw [show (⟨0, hn⟩ : Fin s) = 0 from rfl,
      adaptiveRkBugAugmentedStage_zero, adaptiveRkBugStages_zero, sub_self, norm_zero]
    exact adaptiveTol_nonneg hβ p X.toMatrix
  · rw [show adaptiveRkBugStages T F r₀ α β p t_k h X ⟨n + 1, hn⟩ = truncAdaptiveState
        (adaptiveRkBugAugmentedStage T F r₀ α β p t_k h X ⟨n + 1, hn⟩) r₀
        (adaptiveTol α β h p _) from by rw [adaptiveRkBugStages.eq_def]; rfl,
      toMatrix_truncAdaptiveState]
    exact adaptiveTruncRank_error_le hr₀ (adaptiveTol_nonneg hβ p _) _

/-- **Final step truncation error guarantee (`main.tex:1165`)**. -/
theorem adaptiveRkBugStep_trunc_error_le [DecidableEq κ] {s : ℕ} (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {r₀ : ℕ}
    (hr₀ : r₀ ≤ min (Fintype.card ι) (Fintype.card κ)) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (p : ℕ)
    (t_k h : ℝ) (X : AdaptiveState ι κ) :
    ‖adaptiveRkBugAugmentedStep T F r₀ α β p t_k h X -
        (adaptiveRkBugStep T F r₀ α β p t_k h X).toMatrix‖ ≤
      max (α * h ^ (p + 1)) (β * ‖adaptiveRkBugAugmentedStep T F r₀ α β p t_k h X‖) := by
  dsimp only [adaptiveRkBugStep]; rw [toMatrix_truncAdaptiveState]
  exact adaptiveTruncRank_error_le hr₀ (adaptiveTol_nonneg hβ p _) _

private lemma rank_gt_one_of_norm_sub_le_inv16 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M = Matrix.of ![![1, 1], ![1, 0]]) {tol : ℝ} (htol0 : 0 ≤ tol) (htol : tol ≤ 1 / 16) :
    1 < adaptiveTruncRank 1 tol M := by
  by_contra hle
  have h1c : (1 : ℕ) ≤ min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) := by decide
  have herr16 := (adaptiveTruncRank_error_le h1c htol0 M).trans htol
  rw [le_antisymm (Nat.le_of_not_lt hle) (adaptiveTruncRank_ge h1c _ _)] at herr16
  let B := M.truncatedSVD 1; have hB_rank : B.rank ≤ 1 := Matrix.rank_truncatedSVD_le M 1
  have hB_det : B.det = 0 := by
    by_contra hdet; have h2 : B.rank = 2 := (Matrix.rank_of_isUnit B
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet))).trans
      (Fintype.card_fin 2); omega
  have h (i j : Fin 2) : -(1 / 16 : ℝ) ≤ M i j - B i j ∧ M i j - B i j ≤ 1 / 16 :=
    abs_le_of_sq_le_sq' (le_trans (by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, sq]
      refine (Finset.single_le_sum (f := fun q ↦ (M i q - B i q) * (M i q - B i q))
        (fun q _ ↦ mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun p ↦ ∑ q : Fin 2, (M p q - B p q) * (M p q - B p q))
        (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ mul_self_nonneg _) (Finset.mem_univ i)))
      (pow_le_pow_left₀ (norm_nonneg _) herr16 2)) (by norm_num)
  have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
  simp only [hM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  rw [Matrix.det_fin_two] at hB_det; nlinarith

private lemma adaptiveState_cast_mul {Y₁ Y₂ : AdaptiveState (Fin 2) (Fin 2)} (hY : Y₁ = Y₂)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (h1 : 0 < Y₁.rank) (h2 : 0 < Y₂.rank) (i : Fin 2) :
    (A * Y₁.state.V) i ⟨0, h1⟩ = (A * Y₂.state.V) i ⟨0, h2⟩ ∧
      (A * Y₁.state.U) i ⟨0, h1⟩ = (A * Y₂.state.U) i ⟨0, h2⟩ := by subst hY; exact ⟨rfl, rfl⟩

private lemma rangeProjector_eq_one_of_cols {p : Type*} [Fintype p]
    (M : Matrix (Fin 2) p ℝ) (c₀ c₁ : p) (a : ℝ) (ha : a ≠ 0) (h0 : ∀ i, M i c₀ = ![1, 0] i)
    (h1 : ∀ i, M i c₁ = ![0, a] i) : M.rangeProjector = 1 := by classical
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro y _; refine ⟨Pi.single c₀ (y 0) + Pi.single c₁ (y 1 / a), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_single, Matrix.mulVec_single]
    ext i; fin_cases i
    · simp [h0 0, h1 0]
    · simp [h0 1, h1 1]; field_simp [ha]
  exact (Matrix.rangeProjector_eq_of_range_eq (htop.trans (by
    rw [Matrix.mulVecLin_one, LinearMap.range_id]))).trans Matrix.rangeProjector_one

/-- **Non-vacuity witness for rank-adaptive RK-BUG (`Fin 2 × Fin 2`, Heun's method)**. -/
theorem adaptiveRkBug_nonvacuous :
    let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ ↦ Matrix.of ![![0, 2], ![2, 0]]
    ∃ X₀ : AdaptiveState (Fin 2) (Fin 2),
      X₀.rank = 1 ∧ X₀.toMatrix = Matrix.of ![![1, 0], ![0, 0]] ∧
      let T := _root_.heunTableau
      let roll := adaptiveRkBugRollout T F 1 (1 / 2) (1 / 100) 2 (1 / 2) X₀
      (∀ k : ℕ, 1 ≤ (roll k).rank ∧ (roll k).rank ≤ 2) ∧
      (∀ (k : ℕ) (i : Fin 2), ‖adaptiveRkBugAugmentedStage T F 1 (1 / 2) (1 / 100) 2
            ((k : ℝ) * (1 / 2)) (1 / 2) (roll k) i - (adaptiveRkBugStages T F 1 (1 / 2) (1 / 100)
            2 ((k : ℝ) * (1 / 2)) (1 / 2) (roll k) i).toMatrix‖ ≤ max ((1 / 2 : ℝ) *
            (1 / 2 : ℝ) ^ (2 + 1)) ((1 / 100 : ℝ) * ‖adaptiveRkBugAugmentedStage T F 1 (1 / 2)
            (1 / 100) 2 ((k : ℝ) * (1 / 2)) (1 / 2) (roll k) i‖)) ∧
      (∀ k : ℕ, ‖adaptiveRkBugAugmentedStep T F 1 (1 / 2) (1 / 100) 2 ((k : ℝ) * (1 / 2))
            (1 / 2) (roll k) - (roll (k + 1)).toMatrix‖ ≤ max ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 1))
            ((1 / 100 : ℝ) * ‖adaptiveRkBugAugmentedStep T F 1 (1 / 2) (1 / 100) 2
            ((k : ℝ) * (1 / 2)) (1 / 2) (roll k)‖)) ∧ (roll 1).rank = 2 := by
  intro F; let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hU₀ : U₀.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [U₀, Matrix.mul_apply]
  let X₀ : AdaptiveState (Fin 2) (Fin 2) := ⟨1, by decide, ⟨U₀, 1, U₀, hU₀, hU₀⟩⟩
  have hX₀_mat : X₀.toMatrix = Matrix.of ![![1, 0], ![0, 0]] := by ext i j; fin_cases i <;>
    fin_cases j <;> simp [X₀, AdaptiveState.toMatrix_def, FactoredState.toMatrix_def, U₀,
      Matrix.mul_apply]
  let T := _root_.heunTableau
  refine ⟨X₀, rfl, hX₀_mat, fun k ↦ ⟨adaptiveRkBugRollout_rank_ge T F _ _ _ _ X₀ le_rfl k,
      (adaptiveRkBugRollout _ _ _ _ _ _ _ _ k).rank_le⟩,
    fun k i ↦ adaptiveRkBugStage_trunc_error_le T F (by decide) _ (by norm_num) 2 _ _ _ i,
    fun k ↦ by rw [adaptiveRkBugRollout_succ]
               exact adaptiveRkBugStep_trunc_error_le T F (by decide) _ (by norm_num) 2 _ _ _, ?_⟩
  classical
  let st := adaptiveRkBugStages T F 1 (1 / 2) (1 / 100) 2 0 (1 / 2) X₀
  let Kf := adaptiveRkBugFinalKMat T F 1 (1 / 2) (1 / 100) 2 0 (1 / 2) X₀
  let Lf := adaptiveRkBugFinalLMat T F 1 (1 / 2) (1 / 100) 2 0 (1 / 2) X₀
  have hY₀ : st 0 = X₀ := adaptiveRkBugStages_zero T F 1 (1 / 2) (1 / 100) 2 0 (1 / 2) X₀
  have hpos : 0 < (st 0).rank := by rw [hY₀]; exact Nat.zero_lt_one
  have hb0 : betaInd T 0 = 1 := by simp [betaInd_def, T, _root_.heunTableau_weights_apply]
  have hPK : Kf.rangeProjector = 1 := rangeProjector_eq_one_of_cols Kf (Sum.inl 0)
    (Sum.inr ⟨0, Sum.inr ⟨0, hpos⟩⟩) 2 (by norm_num)
    (fun i ↦ by fin_cases i <;> simp [Kf, adaptiveRkBugFinalKMat, X₀, U₀]) fun i ↦ by
      dsimp only [Kf, adaptiveRkBugFinalKMat, Matrix.of_apply]
      rw [hb0, one_smul, (adaptiveState_cast_mul hY₀ _ hpos Nat.zero_lt_one i).1]
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, F, X₀, U₀]
  have hPL : Lf.rangeProjector = 1 := rangeProjector_eq_one_of_cols Lf (Sum.inl 0)
    (Sum.inr ⟨0, Sum.inr ⟨0, hpos⟩⟩) 2 (by norm_num)
    (fun i ↦ by fin_cases i <;> simp [Lf, adaptiveRkBugFinalLMat, X₀, U₀]) fun i ↦ by
      dsimp only [Lf, adaptiveRkBugFinalLMat, Matrix.of_apply]
      rw [hb0, one_smul, (adaptiveState_cast_mul hY₀ _ hpos Nat.zero_lt_one i).2]
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, F, X₀, U₀]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
  let aug := adaptiveRkBugAugmentedStep T F 1 (1 / 2) (1 / 100) 2 0 (1 / 2) X₀
  have haug : aug = M := by
    dsimp only [aug, adaptiveRkBugAugmentedStep, Kf, Lf, st]
    simp only [← Matrix.mul_assoc]
    rw [(Matrix.orthoCols_mul_transpose _).trans hPK, Matrix.one_mul, Matrix.mul_assoc,
      (Matrix.orthoCols_mul_transpose _).trans hPL, Matrix.mul_one, hX₀_mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, F, T, _root_.heunTableau_weights_apply]
  have htol : adaptiveTol (1 / 2) (1 / 100) (1 / 2) 2 M ≤ (1 / 16 : ℝ) := by
    have hnorm : ‖M‖ ^ 2 ≤ 4 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [M]; norm_num
    exact max_le (by norm_num) (by nlinarith [norm_nonneg M])
  have hgt1 := rank_gt_one_of_norm_sub_le_inv16 (M := M) rfl
    (adaptiveTol_nonneg (by norm_num) 2 M) htol
  have hle2 : adaptiveTruncRank 1 (adaptiveTol (1 / 2) (1 / 100) (1 / 2) 2 M) M ≤ 2 :=
    (adaptiveTruncRank_le _ _ _).trans (by decide)
  rw [adaptiveRkBugRollout_succ, adaptiveRkBugRollout_zero, Nat.cast_zero, zero_mul]
  change adaptiveTruncRank 1 (adaptiveTol (1 / 2) (1 / 100) (1 / 2) 2 aug) aug = 2
  rw [haug]; omega

end Papers.arxiv_2502_07040

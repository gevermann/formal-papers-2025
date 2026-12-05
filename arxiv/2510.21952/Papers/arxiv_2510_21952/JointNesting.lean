module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import Papers.arxiv_2510_21952.Consistency
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Joint Nesting for Matrix and Operator OMM Objectives

This module formalizes the joint nesting theory for both the finite-dimensional matrix OMM-$p$
objective and the operator OMM-$1$ objective:

1. Universal lower bound and attainment for the jointly nested matrix objective `ommJntObj`
   (`topEigenvalueSum_min_le_ommJntObj`, `isLeast_ommJntObj`).
2. Counterexamples showing why the literal `thm:jnt_nesting` claim (`V^\star = W`) fails due to
   column sign ambiguity (`thm_jnt_nesting_counterexample_sign`) and zero eigenvalues when `k = d`
   (`thm_jnt_nesting_counterexample_zero_eig`).
3. Sharp characterizations of `ommJntObj` global minimizers: rank-one outer product uniqueness
   (`vecMulVec_self_eq_vecMulVec_self_iff`), prefix-wise minimization
   (`ommJntObj_eq_min_iff_forall_prefix`), prefix projection and orthonormal eigenbasis
   characterizations in the degenerate-eigenvalue case (`ommJntObj_eq_min_iff_prefixes_proj`,
   `transpose_mul_self_eq_one_of_ommJntObj_eq_min`,
   `ommJntObj_eq_min_iff_orthonormal_eigenbasis`), the automatic rank bound when `k < d`
   (`le_rank_of_top_distinct`), the sharp repair under distinct top eigenvalues
   (`ommJntObj_eq_min_iff_col_eq_pm`), and a non-diagonal rank-2 witness
   (`exists_matrix_ommJnt_nonvacuous_witness`).
4. Operator joint nesting mask (`jointVecMask`, `jointNestingMask_isSymm`,
   `jointNestingMask_eq_min_cumsum`), exact equivalence `opOmmJntObj = opOmmJntMaskObj`
   (`opOmmJntObj_eq_opOmmJntMaskObj`), equivalence with the PyTorch implementation for symmetric
   operators (`opOmmJntMaskObj_eq_pytorch_of_isSymmetric`), and a counterexample refuting the
   literal mask formula printed in the paper (`opOmmJntLiteralFormula_ne_opOmmJntObj`).

All declarations live in `namespace Papers.«arxiv-2510.21952»` under standard Lean axioms.

## Source correspondence

Formalizes Section 2.2.2 (`thm:jnt_nesting`), Section 2.3, Appendix A.3, and Appendix B.1 of
`neurips_2025.tex` (`arXiv:2510.21952v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset
open scoped InnerProductSpace

/-! ### 1. Universal Lower Bound and Attainment for Matrix Joint Nesting -/

section MatrixJointNestingBound

private lemma trace_vecMulVec_mul {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u : ι → ℝ) :
    (Matrix.vecMulVec u u * A).trace = u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hA.apply s r]
  ring

private lemma basisMat_mul_transpose_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) :
    let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
    Wᵀ * W = 1 ∧ W * Wᵀ = 1 := by
  intro W
  have hWTW : Wᵀ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    exact hw i j
  exact ⟨hWTW, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (Fintype.card_fin _)).mp hWTW⟩

private lemma dotProduct_self_eq_sum_orth {ι : Type*} [Fintype ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (v : ι → ℝ) :
    v ⬝ᵥ v = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) ^ 2 := by
  classical
  let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
  have hWWT := (basisMat_mul_transpose_of_orth w hw).2
  calc v ⬝ᵥ v
      = v ⬝ᵥ ((W * Wᵀ) *ᵥ v) := by rw [hWWT, Matrix.one_mulVec]
    _ = (Wᵀ *ᵥ v) ⬝ᵥ (Wᵀ *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, sq, W]

private lemma vector_eq_sum_orth {ι : Type*} [Fintype ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (v : ι → ℝ) :
    v = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) • w i := by
  classical
  let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
  have hWWT := (basisMat_mul_transpose_of_orth w hw).2
  calc v = (W * Wᵀ) *ᵥ v := by rw [hWWT, Matrix.one_mulVec]
    _ = W *ᵥ (Wᵀ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) • w i := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, W]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_mulVec_orth_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hw_eig : ∀ i, A *ᵥ w i = hA.eigenvalues₀ i • w i) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i * (w i ⬝ᵥ v) ^ 2 := by
  have hv := vector_eq_sum_orth w hw_orth v
  have hAv : A *ᵥ v = ∑ i : Fin (Fintype.card ι), (hA.eigenvalues₀ i * (w i ⬝ᵥ v)) • w i := by
    conv_lhs => rw [hv, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hw_eig i, smul_smul, mul_comm]
  rw [hAv]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_comm, sq, mul_assoc]

private lemma ommObj_eigenbasis_cols {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {m p : ℕ} (hp : 1 ≤ p)
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hw_eig : ∀ i, A *ᵥ w i = hA.isHermitian.eigenvalues₀ i • w i) :
    ommObj p A
      (Matrix.of fun r (j : Fin m) ↦
        if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r else 0) =
      -topEigenvalueSum hA.isHermitian (min m A.rank) := by
  let V : Matrix ι (Fin m) ℝ := Matrix.of fun r (j : Fin m) ↦
    if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r else 0
  let G : Matrix ι ι ℝ := V * Vᵀ
  have hG_eq : G =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < m),
        Matrix.vecMulVec (w i) (w i) := by
    ext r s
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
    have hV_mul (j : Fin m) :
        V r j * V s j =
          if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r * w ⟨j, hj⟩ s else 0 := by
      dsimp only [V, Matrix.of_apply]; split_ifs <;> simp
    simp_rw [hV_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin m ↦ (j : ℕ) < Fintype.card ι)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (j : ℕ) < Fintype.card ι),
          (if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r * w ⟨j, hj⟩ s else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero]
    exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
      fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  have hP_mul (i j : Fin (Fintype.card ι)) :
      Matrix.vecMulVec (w i) (w i) * Matrix.vecMulVec (w j) (w j) =
        if i = j then Matrix.vecMulVec (w i) (w i) else 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hw_orth i j]
    split_ifs with h <;> simp [h]
  have hGG : G * G = G := by
    rw [hG_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [hP_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hmem; exact absurd hi hmem
  have h1G_idem : (1 - G) * (1 - G) = 1 - G := by
    calc (1 - G) * (1 - G) = 1 - G - G + G * G := by noncomm_ring
      _ = 1 - G := by rw [hGG]; noncomm_ring
  have h1G_pow : (1 - G) ^ (2 * p) = 1 - G := by
    have hidem : ∀ n : ℕ, 1 ≤ n → (1 - G) ^ n = 1 - G := fun n hn ↦ by
      induction n with
      | zero => omega
      | succ n ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hn1
          · simp
          · rw [pow_succ, ih hn1, h1G_idem]
    exact hidem (2 * p) (by omega)
  have hGA_tr : (G * A).trace = topEigenvalueSum hA.isHermitian m := by
    rw [hG_eq, Finset.sum_mul, Matrix.trace_sum, topEigenvalueSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [trace_vecMulVec_mul (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) (w i), hw_eig i,
      dotProduct_smul, smul_eq_mul, hw_orth i i]
    simp
  rw [ommObj_def]
  change ((1 - G) ^ (2 * p) * A).trace - A.trace = _
  rw [h1G_pow, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hGA_tr,
    topEigenvalueSum_min_rank hA m]
  ring

/-- **Universal lower bound for the jointly nested matrix OMM-$p$ objective**: for any PSD matrix
`A`, `1 ≤ p`, and nonnegative weights `α`, the objective `ommJntObj p α A V` is bounded below by
`-\sum_{i=1}^k \alpha_i \sum_{j=1}^{\min(i, \mathrm{rank}(A))} \lambda_j`. -/
theorem topEigenvalueSum_min_le_ommJntObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 ≤ α i) (V : Matrix ι (Fin k) ℝ) :
    -∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (min (i.1 + 1) A.rank) ≤
      ommJntObj p α A V := by
  rw [ommJntObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlow := topEigenvalueSum_min_le_ommObj hA hp (V.prefixCols i.2)
  have hmul := mul_le_mul_of_nonneg_left hlow (hα i)
  linarith

/-- **Universal consistency of the jointly nested matrix OMM-$p$ minimum value**: for any PSD
matrix `A`, `k : ℕ`, `1 ≤ p`, and nonnegative weights `α`, the global minimum of `ommJntObj p α A`
equals `-\sum_{i=1}^k \alpha_i \sum_{j=1}^{\min(i, \mathrm{rank}(A))} \lambda_j` and is attained
by the top-`k` columns of any ordered orthonormal eigenbasis. -/
theorem isLeast_ommJntObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 ≤ α i) :
    IsLeast (Set.range (ommJntObj p α A : Matrix ι (Fin k) ℝ → ℝ))
      (-∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (min (i.1 + 1) A.rank)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw_orth, hw_eig⟩ := exists_ordered_orthonormal_eigenbasis hA.isHermitian
    let V : Matrix ι (Fin k) ℝ := Matrix.of fun r j ↦
      if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r else 0
    refine ⟨V, ?_⟩
    rw [ommJntObj_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpref :
        V.prefixCols i.2 =
          Matrix.of fun r (j : Fin (i.1 + 1)) ↦
            if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r else 0 := by
      ext r j; simp [V]
    rw [hpref, ommObj_eigenbasis_cols hA hp w hw_orth hw_eig, mul_neg]
  · rintro r ⟨V, rfl⟩
    exact topEigenvalueSum_min_le_ommJntObj hA hp hα V

end MatrixJointNestingBound

/-! ### 2. Counterexamples to Literal `thm:jnt_nesting` -/

section JointNestingCounterexamples

private lemma fin_two_eigenvalues_of_orth {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) {w : Fin 2 → (Fin 2 → ℝ)} {μ₀ μ₁ : ℝ} (hμ : μ₁ < μ₀)
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hw0 : A *ᵥ w 0 = μ₀ • w 0) (hw1 : A *ᵥ w 1 = μ₁ • w 1) :
    hA.isHermitian.eigenvalues₀ 0 = μ₀ ∧ hA.isHermitian.eigenvalues₀ 1 = μ₁ := by
  obtain ⟨u, hu_orth, hu_eig⟩ := exists_ordered_orthonormal_eigenbasis hA.isHermitian
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have heig_mem : ∀ {v : Fin 2 → ℝ} {μ : ℝ}, v ⬝ᵥ v = 1 → A *ᵥ v = μ • v →
      μ = hA.isHermitian.eigenvalues₀ 0 ∨ μ = hA.isHermitian.eigenvalues₀ 1 := by
    intro v μ hv_norm hv_eig
    have horth_cond : ∀ i : Fin 2,
        (μ - hA.isHermitian.eigenvalues₀ i) * (u i ⬝ᵥ v) = 0 := fun i ↦ by
      have h1 : u i ⬝ᵥ (A *ᵥ v) = μ * (u i ⬝ᵥ v) := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul]
      have h2 : u i ⬝ᵥ (A *ᵥ v) = hA.isHermitian.eigenvalues₀ i * (u i ⬝ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsym.eq, hu_eig i,
          smul_dotProduct, smul_eq_mul]
      linarith
    have hsum_sq : (u 0 ⬝ᵥ v) ^ 2 + (u 1 ⬝ᵥ v) ^ 2 = 1 :=
      (Fin.sum_univ_two _).symm.trans ((dotProduct_self_eq_sum_orth u hu_orth v).symm.trans hv_norm)
    by_cases h0 : u 0 ⬝ᵥ v = 0
    · have h1 : u 1 ⬝ᵥ v ≠ 0 := fun h1 ↦ by norm_num [h0, h1] at hsum_sq
      exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp (horth_cond 1)).resolve_right h1))
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp (horth_cond 0)).resolve_right h0))
  have hm0 := heig_mem (by simpa using hw_orth 0 0) hw0
  have hm1 := heig_mem (by simpa using hw_orth 1 1) hw1
  have hanti : hA.isHermitian.eigenvalues₀ 1 ≤ hA.isHermitian.eigenvalues₀ 0 :=
    hA.isHermitian.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)
  rcases hm0 with h2 | h2 <;> rcases hm1 with h1 | h1
  · linarith
  · exact ⟨h2.symm, h1.symm⟩
  · linarith
  · linarith

private lemma sum_eigenvalues₀_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 0 + hA.eigenvalues₀ 1 = A.trace := by
  have hsum : ∑ i : Fin (Fintype.card (Fin 2)), hA.eigenvalues₀ i = A.trace := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    exact Fintype.sum_equiv e _ _ fun i ↦ (hA.eigenvalues_apply_equivOfCardEq i).symm
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} := by decide
  rwa [huniv, Finset.sum_pair (by decide)] at hsum

private lemma one_sub_diag_one_zero_pow {p : ℕ} (hp : 1 ≤ p) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) ^ (2 * p) =
      Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
  have hbase :
      (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal (![1, 0] : Fin 2 → ℝ) =
        Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hbase, Matrix.diagonal_pow]
  have h2p : 2 * p ≠ 0 := by omega
  congr 1; ext i; fin_cases i <;> simp [h2p]

/-- **Sign-ambiguity counterexample to literal `thm:jnt_nesting`**: for `d = k = 2`,
`A = \mathrm{diag}(2, 1)` (distinct positive eigenvalues `2 > 1 > 0`), uniform positive weights
`α = ![1, 1]`, any `1 ≤ p`, and standard eigenbasis `w_0 = e_0, w_1 = e_1`, the matrix
`V^\star = -I_2` achieves the global minimum `-5` of `ommJntObj p α A`, yet `V^\star ≠ I_2`
because every column equals `-w_i ≠ w_i`. -/
theorem thm_jnt_nesting_counterexample_sign {p : ℕ} (hp : 1 ≤ p) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![2, 1] : Fin 2 → ℝ)
    let α : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 0], ![0, 1] ]
    let Vstar : Matrix (Fin 2) (Fin 2) ℝ := -1
    A.PosSemidef ∧
      A.rank = 2 ∧
      ∀ hA : A.PosSemidef,
        0 < hA.isHermitian.eigenvalues₀ 1 ∧
        hA.isHermitian.eigenvalues₀ 1 < hA.isHermitian.eigenvalues₀ 0 ∧
        (∀ i, 0 < α i) ∧
        (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
        (∀ i, A *ᵥ w i = hA.isHermitian.eigenvalues₀ i • w i) ∧
        IsLeast (Set.range (ommJntObj p α A : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
          (ommJntObj p α A Vstar) ∧
        ommJntObj p α A Vstar = -5 ∧
        Vstar ≠ 1 ∧
        ∀ i : Fin 2, (fun r ↦ Vstar r i) = -w i ∧ (fun r ↦ Vstar r i) ≠ w i := by
  intro A α w Vstar
  have hA_psd : A.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hA_rank : A.rank = 2 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ (![2, 1] : Fin 2 → ℝ) i ≠ 0) = Finset.univ := by
      ext i; fin_cases i <;> simp
    rw [hf, Finset.card_fin]
  have hw_orth : ∀ i j : Fin 2, w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [w, dotProduct, Fin.sum_univ_two]
  have hw0_eig : A *ᵥ w 0 = (2 : ℝ) • w 0 := by
    ext i; fin_cases i <;> norm_num [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw1_eig : A *ᵥ w 1 = (1 : ℝ) • w 1 := by
    ext i; fin_cases i <;> norm_num [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpref0 :
      Vstar.prefixCols (by decide : 1 ≤ 2) * (Vstar.prefixCols (by decide : 1 ≤ 2))ᵀ =
        Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Vstar, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff]
  have hpref1 :
      Vstar.prefixCols (by decide : 2 ≤ 2) * (Vstar.prefixCols (by decide : 2 ≤ 2))ᵀ = 1 := by
    simp [Vstar]
  have hval : ommJntObj p α A Vstar = -5 := by
    rw [ommJntObj_def, Fin.sum_univ_two]
    have htrA : A.trace = 3 := by norm_num [A, Matrix.trace, Fin.sum_univ_two]
    have ho0 : ommObj p A (Vstar.prefixCols (by decide : 1 ≤ 2)) = -2 := by
      rw [ommObj_def, hpref0, one_sub_diag_one_zero_pow hp]
      have hm :
          Matrix.diagonal (![0, 1] : Fin 2 → ℝ) * A = Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      have htrm : (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)).trace = 1 := by
        norm_num [Matrix.trace, Fin.sum_univ_two]
      rw [hm, htrm, htrA]; ring
    have ho1 : ommObj p A (Vstar.prefixCols (by decide : 2 ≤ 2)) = -3 := by
      rw [ommObj_def, hpref1, sub_self, zero_pow (by omega : 2 * p ≠ 0), Matrix.zero_mul,
        Matrix.trace_zero, htrA]
      ring
    change α 0 * ommObj p A (Vstar.prefixCols (by decide : 1 ≤ 2)) +
      α 1 * ommObj p A (Vstar.prefixCols (by decide : 2 ≤ 2)) = -5
    rw [ho0, ho1]; norm_num [α]
  refine ⟨hA_psd, hA_rank, fun hA ↦ ?_⟩
  have heig_vals :=
    fin_two_eigenvalues_of_orth hA (by norm_num : (1 : ℝ) < 2) hw_orth hw0_eig hw1_eig
  have hmin_eq :
      -∑ i : Fin 2, α i * topEigenvalueSum hA.isHermitian (min (i.1 + 1) A.rank) = -5 := by
    rw [hA_rank, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin (Fintype.card (Fin 2)) ↦ (j : ℕ) < 1) = {0} := by
      ext j; fin_cases j <;> simp
    have hf1 : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} := by decide
    have ht0 : topEigenvalueSum hA.isHermitian (min (0 + 1) 2) = 2 := by
      rw [show min (0 + 1) 2 = 1 by decide, topEigenvalueSum_def, hf0, Finset.sum_singleton,
        heig_vals.1]
    have ht1 : topEigenvalueSum hA.isHermitian (min (1 + 1) 2) = 3 := by
      rw [show min (1 + 1) 2 = 2 by decide, topEigenvalueSum_def]
      have hfilt :
          Finset.univ.filter (fun j : Fin (Fintype.card (Fin 2)) ↦ (j : ℕ) < 2) = Finset.univ := by
        ext j; fin_cases j <;> simp
      rw [hfilt, hf1, Finset.sum_pair (by decide), heig_vals.1, heig_vals.2]; norm_num
    change -(α 0 * topEigenvalueSum hA.isHermitian (min (0 + 1) 2) +
      α 1 * topEigenvalueSum hA.isHermitian (min (1 + 1) 2)) = -5
    rw [ht0, ht1]; norm_num [α]
  have hleast :
      IsLeast (Set.range (ommJntObj p α A : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
        (ommJntObj p α A Vstar) := by
    rw [hval, ← hmin_eq]
    exact isLeast_ommJntObj hA 2 hp (fun i ↦ by fin_cases i <;> norm_num [α])
  refine ⟨by rw [heig_vals.2]; norm_num, by rw [heig_vals.1, heig_vals.2]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num [α], hw_orth, ?_, hleast, hval, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hw0_eig.trans (congrArg (· • w 0) heig_vals.1.symm)
    · exact hw1_eig.trans (congrArg (· • w 1) heig_vals.2.symm)
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [Vstar] at h00
  · intro i; fin_cases i
    · refine ⟨by ext r; fin_cases r <;> simp [Vstar, w], fun h ↦ ?_⟩
      have h0 := congrFun h 0; norm_num [Vstar, w] at h0
    · refine ⟨by ext r; fin_cases r <;> simp [Vstar, w], fun h ↦ ?_⟩
      have h1 := congrFun h 1; norm_num [Vstar, w] at h1

/-- **Zero-eigenvalue counterexample to literal `thm:jnt_nesting` when `k = d`**: for `d = k = 2`,
`A = \mathrm{diag}(1, 0)` has distinct eigenvalues `1 > 0` across all `d = 2` modes and rank `1`,
yet `V^\star = \mathrm{diag}(1, 0)` minimizes `ommJntObj p ![1, 1] A` with global minimum `-2`
while its second column vanishes and cannot equal `± w_1` for any orthonormal eigenbasis `w`. -/
theorem thm_jnt_nesting_counterexample_zero_eig {p : ℕ} (hp : 1 ≤ p) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1, 0] : Fin 2 → ℝ)
    let α : Fin 2 → ℝ := ![1, 1]
    let Vstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1, 0] : Fin 2 → ℝ)
    A.PosSemidef ∧
      A.rank = 1 ∧
      (∀ i : Fin 2, 0 < α i) ∧
      (∀ hA : A.PosSemidef, hA.isHermitian.eigenvalues₀ 1 < hA.isHermitian.eigenvalues₀ 0) ∧
      IsLeast (Set.range (ommJntObj p α A : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
        (ommJntObj p α A Vstar) ∧
      ommJntObj p α A Vstar = -2 ∧
      (fun r ↦ Vstar r 1) = 0 ∧
      ∀ (hA : A.PosSemidef) (w : Fin 2 → (Fin 2 → ℝ)),
        (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) →
        (∀ i, A *ᵥ w i = hA.isHermitian.eigenvalues₀ i • w i) →
        (fun r ↦ Vstar r 1) ≠ w 1 ∧ (fun r ↦ Vstar r 1) ≠ -w 1 := by
  intro A α Vstar
  have hA_psd : A.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hA_rank : A.rank = 1 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hf, Finset.card_singleton]
  have heig_lt :
      ∀ hA : A.PosSemidef, hA.isHermitian.eigenvalues₀ 1 < hA.isHermitian.eigenvalues₀ 0 := by
    intro hA
    have he1 : hA.isHermitian.eigenvalues₀ 1 = 0 :=
      hA.eigenvalues₀_eq_zero_of_rank_le hA_rank.le 1 le_rfl
    have hsum := sum_eigenvalues₀_fin_two hA.isHermitian
    have htr : A.trace = 1 := by norm_num [A, Matrix.trace, Fin.sum_univ_two]
    linarith
  have hVV0 :
      Vstar.prefixCols (by decide : 1 ≤ 2) * (Vstar.prefixCols (by decide : 1 ≤ 2))ᵀ =
        Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vstar, Matrix.mul_apply]
  have hVV1 :
      Vstar.prefixCols (by decide : 2 ≤ 2) * (Vstar.prefixCols (by decide : 2 ≤ 2))ᵀ =
        Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]
  have ho_eq :
      ∀ {m : ℕ} (hm : m ≤ 2),
        Vstar.prefixCols hm * (Vstar.prefixCols hm)ᵀ =
          Matrix.diagonal (![1, 0] : Fin 2 → ℝ) →
        ommObj p A (Vstar.prefixCols hm) = -1 := by
    intro m hm hVV
    rw [ommObj_def, hVV, one_sub_diag_one_zero_pow hp]
    have hmul : Matrix.diagonal (![0, 1] : Fin 2 → ℝ) * A = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have htr : A.trace = 1 := by norm_num [A, Matrix.trace, Fin.sum_univ_two]
    rw [hmul, Matrix.trace_zero, htr]; ring
  have hval : ommJntObj p α A Vstar = -2 := by
    rw [ommJntObj_def, Fin.sum_univ_two]
    change α 0 * ommObj p A (Vstar.prefixCols (by decide : 1 ≤ 2)) +
      α 1 * ommObj p A (Vstar.prefixCols (by decide : 2 ≤ 2)) = -2
    rw [ho_eq (by decide) hVV0, ho_eq (by decide) hVV1]; norm_num [α]
  have hmin_eq :
      -∑ i : Fin 2, α i * topEigenvalueSum hA_psd.isHermitian (min (i.1 + 1) A.rank) = -2 := by
    rw [hA_rank, Fin.sum_univ_two]
    have htr : A.trace = 1 := by norm_num [A, Matrix.trace, Fin.sum_univ_two]
    have ht1 : topEigenvalueSum hA_psd.isHermitian 1 = 1 := by
      rw [← htr, ← topEigenvalueSum_eq_trace_of_rank_le hA_psd (by rw [hA_rank])]
    change -(α 0 * topEigenvalueSum hA_psd.isHermitian (min (0 + 1) 1) +
      α 1 * topEigenvalueSum hA_psd.isHermitian (min (1 + 1) 1)) = -2
    rw [show min (0 + 1) 1 = 1 by decide, show min (1 + 1) 1 = 1 by decide, ht1]; norm_num [α]
  have hleast :
      IsLeast (Set.range (ommJntObj p α A : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
        (ommJntObj p α A Vstar) := by
    rw [hval, ← hmin_eq]
    exact isLeast_ommJntObj hA_psd 2 hp (fun i ↦ by fin_cases i <;> norm_num [α])
  have hcol1 : (fun r ↦ Vstar r 1) = 0 := by ext r; fin_cases r <;> simp [Vstar]
  refine ⟨hA_psd, hA_rank, fun i ↦ by fin_cases i <;> norm_num [α], heig_lt, hleast, hval, hcol1,
    fun hA w hw_orth _ ↦ ?_⟩
  have hw1_ne : w 1 ≠ 0 := fun h ↦ by
    have hd := hw_orth 1 1; simp [h] at hd
  rw [hcol1]
  exact ⟨hw1_ne.symm, fun h ↦ hw1_ne (neg_eq_zero.mp h.symm)⟩

end JointNestingCounterexamples

/-! ### 3. Sharp Minimizer Characterizations and Non-Vacuous Witness -/

section JointNestingCharacterizations

/-- **Rank-one outer product uniqueness**: two vectors have the same self outer product
`Matrix.vecMulVec v v = Matrix.vecMulVec w w` if and only if `v = w ∨ v = -w`. -/
theorem vecMulVec_self_eq_vecMulVec_self_iff {ι : Type*} (v w : ι → ℝ) :
    Matrix.vecMulVec v v = Matrix.vecMulVec w w ↔ v = w ∨ v = -w := by
  constructor
  · intro h
    by_cases hw : w = 0
    · subst hw
      rw [Matrix.vecMulVec_zero, Matrix.vecMulVec_eq_zero] at h
      rcases h with rfl | rfl <;> exact Or.inl rfl
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, w i₀ ≠ 0 := by
        by_contra hne; push Not at hne; exact hw (funext hne)
      have hdiag : v i₀ * v i₀ = w i₀ * w i₀ := by
        simpa [Matrix.vecMulVec_apply] using congrFun (congrFun h i₀) i₀
      have hsign : v i₀ = w i₀ ∨ v i₀ = -w i₀ := by
        have hfac : (v i₀ - w i₀) * (v i₀ + w i₀) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      rcases hsign with hpos | hneg
      · refine Or.inl (funext fun r ↦ ?_)
        have hri : v r * v i₀ = w r * w i₀ := by
          simpa [Matrix.vecMulVec_apply] using congrFun (congrFun h r) i₀
        rw [hpos] at hri
        exact mul_right_cancel₀ hi₀ hri
      · refine Or.inr (funext fun r ↦ ?_)
        have hri : v r * v i₀ = w r * w i₀ := by
          simpa [Matrix.vecMulVec_apply] using congrFun (congrFun h r) i₀
        rw [hneg] at hri
        have hri' : v r * (-w i₀) = (-w r) * (-w i₀) := by linarith
        exact mul_right_cancel₀ (neg_ne_zero.mpr hi₀) hri'
  · rintro (rfl | rfl)
    · rfl
    · ext r s; simp [Matrix.vecMulVec_apply]

/-- **Prefix-wise characterization of `ommJntObj` minimizers**: when `A` is PSD, `1 ≤ p`, and
every weight `α_i` is strictly positive, `V^\star` minimizes `ommJntObj p α A` if and only if
every prefix `V^\star_{1:i}` minimizes `ommObj p A`. -/
theorem ommJntObj_eq_min_iff_forall_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 < α i) (Vstar : Matrix ι (Fin k) ℝ) :
    ommJntObj p α A Vstar =
        -∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (min (i.1 + 1) A.rank) ↔
      ∀ i : Fin k, ommObj p A (Vstar.prefixCols i.2) =
        -topEigenvalueSum hA.isHermitian (min (i.1 + 1) A.rank) := by
  constructor
  · intro hmin i
    let f : Fin k → ℝ := fun j ↦
      α j * (ommObj p A (Vstar.prefixCols j.2) +
        topEigenvalueSum hA.isHermitian (min (j.1 + 1) A.rank))
    have hf_nonneg : ∀ j : Fin k, 0 ≤ f j := fun j ↦ by
      refine mul_nonneg (hα j).le ?_
      have hlow := topEigenvalueSum_min_le_ommObj hA hp (Vstar.prefixCols j.2)
      linarith
    have hf_sum : ∑ j : Fin k, f j = 0 := by
      have hid : ∀ j : Fin k,
          f j = α j * ommObj p A (Vstar.prefixCols j.2) +
            α j * topEigenvalueSum hA.isHermitian (min (j.1 + 1) A.rank) := fun j ↦ by
        dsimp [f]; ring
      simp_rw [hid, Finset.sum_add_distrib]
      rw [← ommJntObj_def, hmin]; ring
    have hfi : f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf_nonneg j).mp hf_sum i (Finset.mem_univ i)
    have hfac : ommObj p A (Vstar.prefixCols i.2) +
        topEigenvalueSum hA.isHermitian (min (i.1 + 1) A.rank) = 0 :=
      (mul_eq_zero.mp hfi).resolve_left (hα i).ne'
    linarith
  · intro hpref
    rw [ommJntObj_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpref i, mul_neg]

/-- **Prefix-projection characterization of `ommJntObj` minimizers (`k ≤ A.rank`)**: when `A` is
PSD, `1 ≤ p`, `∀ i, 0 < α i`, and `k ≤ A.rank`, `V^\star` achieves the global minimum iff
every prefix outer product `G_i = V^\star_{1:i} (V^\star_{1:i})^T` is a rank-`i` orthogonal
projection with `\mathrm{tr}(G_i A)` equal to the top-`i` eigenvalue sum. -/
theorem ommJntObj_eq_min_iff_prefixes_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 < α i) (hk : k ≤ A.rank)
    (Vstar : Matrix ι (Fin k) ℝ) :
    ommJntObj p α A Vstar =
        -∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (i.1 + 1) ↔
      ∀ i : Fin k,
        let Gi := Vstar.prefixCols i.2 * (Vstar.prefixCols i.2)ᵀ
        Gi * Gi = Gi ∧ Gi.trace = ((i.1 + 1 : ℕ) : ℝ) ∧
          (Gi * A).trace = topEigenvalueSum hA.isHermitian (i.1 + 1) := by
  have hmin_eq :
      ∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (min (i.1 + 1) A.rank) =
        ∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (i.1 + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.min_eq_left (Nat.le_trans i.2 hk)]
  rw [← hmin_eq, ommJntObj_eq_min_iff_forall_prefix hA hp hα Vstar]
  refine forall_congr' fun i ↦ ?_
  have hi_rank : i.1 + 1 ≤ A.rank := Nat.le_trans i.2 hk
  rw [Nat.min_eq_left hi_rank]
  exact ommObj_eq_min_iff_proj_of_le_rank hA hp hi_rank (Vstar.prefixCols i.2)

private lemma transpose_mul_self_eq_one_of_proj {ι : Type*} [Fintype ι]
    {m : ℕ} (B : Matrix ι (Fin m) ℝ)
    (hidem : (B * Bᵀ) * (B * Bᵀ) = B * Bᵀ) (htr : (B * Bᵀ).trace = (m : ℝ)) :
    Bᵀ * B = 1 := by
  classical
  let S : Matrix (Fin m) (Fin m) ℝ := Bᵀ * B
  have hS_symm : S.IsSymm := by ext i j; simp [S, Matrix.mul_apply, mul_comm]
  have h1S_symm : (1 - S).IsSymm := (Matrix.isSymm_one).sub hS_symm
  have hS_tr : S.trace = (m : ℝ) := by
    rw [show S = Bᵀ * B from rfl, Matrix.trace_mul_comm]; exact htr
  have hSS_tr : (S * S).trace = (m : ℝ) := by
    calc (S * S).trace
        = ((Bᵀ * B * Bᵀ) * B).trace := by simp only [S, Matrix.mul_assoc]
      _ = (B * (Bᵀ * B * Bᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ((B * Bᵀ) * (B * Bᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (B * Bᵀ).trace := by rw [hidem]
      _ = (m : ℝ) := htr
  have hgram : ((1 - S)ᴴ * (1 - S)).trace = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1S_symm.eq]
    have hexp : (1 - S) * (1 - S) = (1 : Matrix (Fin m) (Fin m) ℝ) - (2 : ℝ) • S + S * S := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, two_smul]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_smul, smul_eq_mul, hS_tr, hSS_tr]
    ring
  exact (sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hgram)).symm

/-- **Orthonormality of optimal joint-nesting frames (`k ≤ A.rank`)**: under `k ≤ A.rank`, `1 ≤ p`,
and strictly positive weights, any minimizer `V^\star` of `ommJntObj p α A` has orthonormal columns
(`(V^\star)^T V^\star = I_k`). -/
theorem transpose_mul_self_eq_one_of_ommJntObj_eq_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 < α i) (hk : k ≤ A.rank)
    {Vstar : Matrix ι (Fin k) ℝ}
    (hmin : ommJntObj p α A Vstar =
      -∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (i.1 + 1)) :
    Vstarᵀ * Vstar = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; ext i; exact Fin.elim0 i
  · have hproj := (ommJntObj_eq_min_iff_prefixes_proj hA hp hα hk Vstar).mp hmin
    let iLast : Fin k := ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one⟩
    have hlast := hproj iLast
    have horth_last :
        (Vstar.prefixCols iLast.2)ᵀ * Vstar.prefixCols iLast.2 = 1 :=
      transpose_mul_self_eq_one_of_proj (Vstar.prefixCols iLast.2)
        hlast.1 (by simpa [iLast, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using hlast.2.1)
    ext a b
    let a' : Fin (iLast.1 + 1) := ⟨a.1, by dsimp [iLast]; omega⟩
    let b' : Fin (iLast.1 + 1) := ⟨b.1, by dsimp [iLast]; omega⟩
    have hent :
        (Vstarᵀ * Vstar) a b =
          ((Vstar.prefixCols iLast.2)ᵀ * Vstar.prefixCols iLast.2) a' b' := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.prefixCols_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show Fin.castLE iLast.2 a' = a from Fin.ext rfl,
        show Fin.castLE iLast.2 b' = b from Fin.ext rfl]
    rw [hent, horth_last, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have heq : a' = b' := Fin.ext rfl
      simp [heq]
    · have hne : a' ≠ b' := fun h ↦ hab (Fin.ext (by simpa [a', b'] using congrArg Fin.val h))
      simp [hab, hne]

private lemma prefixCols_one_mul_transpose {ι : Type*} {k : ℕ} (V : Matrix ι (Fin k) ℝ)
    {i : Fin k} (hi0 : i.1 = 0) :
    V.prefixCols i.2 * (V.prefixCols i.2)ᵀ =
      Matrix.vecMulVec (fun r ↦ V r i) (fun r ↦ V r i) := by
  ext r s
  simp only [prefixCols_mul_transpose, Matrix.vecMulVec_apply]
  have huniv :
      (Finset.univ : Finset (Fin (i.1 + 1))) = {⟨0, Nat.zero_lt_succ i.1⟩} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]
    omega
  rw [huniv, Finset.sum_singleton]
  rw [show Fin.castLE i.2 ⟨0, Nat.zero_lt_succ i.1⟩ = i from Fin.ext (by simp [hi0])]

private lemma prefixCols_succ_prefix_mul_transpose {ι : Type*} {k : ℕ} (V : Matrix ι (Fin k) ℝ)
    {i iPrev : Fin k} (hprev : iPrev.1 + 1 = i.1) :
    V.prefixCols i.2 * (V.prefixCols i.2)ᵀ =
      V.prefixCols iPrev.2 * (V.prefixCols iPrev.2)ᵀ +
        Matrix.vecMulVec (fun r ↦ V r i) (fun r ↦ V r i) := by
  have hstep := prefixCols_succ_mul_transpose V i
  have hof :
      (Matrix.of fun r s ↦ V r i * V s i) =
        Matrix.vecMulVec (fun r ↦ V r i) (fun r ↦ V r i) := rfl
  have heq_pref :
      V.prefixCols i.2.le * (V.prefixCols i.2.le)ᵀ =
        V.prefixCols iPrev.2 * (V.prefixCols iPrev.2)ᵀ := by
    ext r s
    simp only [prefixCols_mul_transpose]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hprev.symm j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective hprev.symm h)
      (fun j _ ↦ ⟨Fin.cast hprev j, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ by
        rw [show Fin.castLE i.2.le j = Fin.castLE iPrev.2 (Fin.cast hprev.symm j) from Fin.ext rfl]
  rw [heq_pref, hof] at hstep
  exact hstep

/-- **Degenerate-eigenvalue eigenbasis characterization**: when `A` is PSD, `1 ≤ p`,
`∀ i, 0 < α i`, and `k ≤ A.rank`, `V^\star` minimizes `ommJntObj p α A` if and only if
`V^\star` has orthonormal columns (`(V^\star)^T V^\star = I_k`) and its `i`-th column is an
eigenvector of `A` with eigenvalue `\lambda_i` (allowing arbitrary orthonormal eigenbases inside
degenerate eigensubspaces). -/
theorem ommJntObj_eq_min_iff_orthonormal_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 < α i) (hk : k ≤ A.rank)
    (Vstar : Matrix ι (Fin k) ℝ) :
    ommJntObj p α A Vstar =
        -∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (i.1 + 1) ↔
      Vstarᵀ * Vstar = 1 ∧
        ∀ i : Fin k,
          A *ᵥ (fun r ↦ Vstar r i) =
            hA.isHermitian.eigenvalues₀
              ⟨i.1, lt_of_lt_of_le i.2 (hk.trans A.rank_le_card_width)⟩ •
              (fun r ↦ Vstar r i) := by
  have hk_card : k ≤ Fintype.card ι := hk.trans A.rank_le_card_width
  constructor
  · intro hmin
    have hV_orth := transpose_mul_self_eq_one_of_ommJntObj_eq_min hA hp hα hk hmin
    refine ⟨hV_orth, fun i ↦ ?_⟩
    have hproj := (ommJntObj_eq_min_iff_prefixes_proj hA hp hα hk Vstar).mp hmin
    let v : ι → ℝ := fun r ↦ Vstar r i
    have hi_card : i.1 < Fintype.card ι := lt_of_lt_of_le i.2 hk_card
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h := congrFun (congrFun hV_orth i) i
      simpa [v, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h
    have hv_ray : v ⬝ᵥ (A *ᵥ v) = hA.isHermitian.eigenvalues₀ ⟨i.1, hi_card⟩ := by
      have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
      have htop_succ : ∀ n : ℕ, ∀ hn : n < Fintype.card ι,
          topEigenvalueSum hA.isHermitian (n + 1) =
            topEigenvalueSum hA.isHermitian n + hA.isHermitian.eigenvalues₀ ⟨n, hn⟩ :=
        fun n hn ↦ by
          rw [topEigenvalueSum_def, topEigenvalueSum_def]
          have hpart :
              Finset.univ.filter (fun l : Fin (Fintype.card ι) ↦ (l : ℕ) < n + 1) =
                insert ⟨n, hn⟩
                  (Finset.univ.filter (fun l : Fin (Fintype.card ι) ↦ (l : ℕ) < n)) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hpart, Finset.sum_insert (by simp)]
          ring
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have htr := (hproj i).2.2
        rw [prefixCols_one_mul_transpose Vstar hi0, trace_vecMulVec_mul hAsym v] at htr
        have htop1 : topEigenvalueSum hA.isHermitian (i.1 + 1) =
            hA.isHermitian.eigenvalues₀ ⟨i.1, hi_card⟩ := by
          have h0 := htop_succ 0 (by omega)
          simpa [hi0] using h0
        rw [htr, htop1]
      · let iPrev : Fin k := ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
        have htr_i := (hproj i).2.2
        have htr_p := (hproj iPrev).2.2
        rw [prefixCols_succ_prefix_mul_transpose Vstar (iPrev := iPrev) (Nat.sub_add_cancel hipos),
          add_mul, Matrix.trace_add, trace_vecMulVec_mul hAsym v, htr_p,
          show iPrev.1 + 1 = i.1 from Nat.sub_add_cancel hipos, htop_succ i.1 hi_card] at htr_i
        linarith
    obtain ⟨w, hw_orth, hw_eig⟩ := exists_ordered_orthonormal_eigenbasis hA.isHermitian
    let lam := hA.isHermitian.eigenvalues₀
    let S : Finset ℕ := (Finset.range (i.1 + 1)).filter fun j ↦
      if hj : j < Fintype.card ι then lam ⟨j, hj⟩ = lam ⟨i.1, hi_card⟩ else False
    have hi_mem : i.1 ∈ S := by simp [S, hi_card]
    let m : ℕ := S.min' ⟨i.1, hi_mem⟩
    have hm_mem : m ∈ S := Finset.min'_mem S ⟨i.1, hi_mem⟩
    have hm_le : m ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hm_card : m < Fintype.card ι := lt_of_le_of_lt hm_le hi_card
    have hm_eig : lam ⟨m, hm_card⟩ = lam ⟨i.1, hi_card⟩ := by
      have hp := (Finset.mem_filter.mp hm_mem).2
      simpa [hm_card] using hp
    have hcoeff_lt : ∀ j : Fin (Fintype.card ι), (j : ℕ) < m → w j ⬝ᵥ v = 0 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · intro j hj; omega
      · let iPred : Fin k := ⟨m - 1, by omega⟩
        have hm_not : m - 1 ∉ S := fun h ↦ by
          have hle := Finset.min'_le S (m - 1) h; omega
        have hm1_card : m - 1 < Fintype.card ι := by omega
        have hne : lam ⟨m - 1, hm1_card⟩ ≠ lam ⟨i.1, hi_card⟩ := fun heq ↦
          hm_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [hm1_card]⟩)
        have hm_succ : iPred.1 + 1 = m := Nat.sub_add_cancel hm_pos
        have hgap_m : ∀ hlt : iPred.1 + 1 < Fintype.card ι, ∀ _hm0 : 0 < iPred.1 + 1,
            lam ⟨iPred.1 + 1, hlt⟩ <
              lam ⟨iPred.1 + 1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩ := fun hlt _ ↦ by
          let idx1 : Fin (Fintype.card ι) :=
            ⟨iPred.1 + 1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩
          let idx2 : Fin (Fintype.card ι) := ⟨iPred.1 + 1, hlt⟩
          have hle : lam idx2 ≤ lam idx1 :=
            hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.sub_le _ 1))
          refine lt_of_le_of_ne hle fun heq ↦ hne ?_
          have h1 : lam idx2 = lam ⟨i.1, hi_card⟩ := by simpa [idx2, hm_succ] using hm_eig
          have h2 : lam idx1 = lam ⟨m - 1, hm1_card⟩ := rfl
          exact h2.symm.trans (heq.symm.trans h1)
        have hrank_m : iPred.1 + 1 ≤ A.rank := by
          have := hm_le.trans (lt_of_lt_of_le i.2 hk).le; omega
        have hmin_m : ommObj p A (Vstar.prefixCols iPred.2) =
            -topEigenvalueSum hA.isHermitian (iPred.1 + 1) :=
          (ommObj_eq_min_iff_proj_of_le_rank hA hp hrank_m
            (Vstar.prefixCols iPred.2)).mpr (hproj iPred)
        have hproj_m :=
          (ommObj_eq_min_iff_eq_topProj_of_gap hA hp hrank_m hgap_m w hw_orth hw_eig
            (Vstar.prefixCols iPred.2)).mp hmin_m
        have hdot_zero : v ⬝ᵥ ((Vstar.prefixCols iPred.2 *
            (Vstar.prefixCols iPred.2)ᵀ) *ᵥ v) = 0 := by
          have hmv :
              (Vstar.prefixCols iPred.2 * (Vstar.prefixCols iPred.2)ᵀ) *ᵥ v = 0 := by
            ext r
            rw [Matrix.mulVec, Pi.zero_apply]
            simp only [dotProduct, prefixCols_mul_transpose]
            calc ∑ s : ι, (∑ l : Fin (iPred.1 + 1),
                    Vstar r (Fin.castLE iPred.2 l) * Vstar s (Fin.castLE iPred.2 l)) * v s
                = ∑ s : ι, ∑ l : Fin (iPred.1 + 1),
                    Vstar r (Fin.castLE iPred.2 l) * (Vstar s (Fin.castLE iPred.2 l) * v s) :=
                    Finset.sum_congr rfl fun s _ ↦ by
                      rw [Finset.sum_mul]
                      exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
              _ = ∑ l : Fin (iPred.1 + 1), Vstar r (Fin.castLE iPred.2 l) *
                    ∑ s : ι, Vstar s (Fin.castLE iPred.2 l) * v s := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
              _ = 0 := Finset.sum_eq_zero fun l _ ↦ by
                    have hne_li : Fin.castLE iPred.2 l ≠ i := by
                      intro h; have := congrArg Fin.val h; dsimp [iPred] at this; omega
                    have hdot := congrFun (congrFun hV_orth (Fin.castLE iPred.2 l)) i
                    have hsum0 : (∑ s : ι, Vstar s (Fin.castLE iPred.2 l) * v s) = 0 := by
                      simpa [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
                        hne_li] using hdot
                    rw [hsum0, mul_zero]
          rw [hmv, dotProduct_zero]
        rw [hproj_m] at hdot_zero
        have hsum_sq :
            v ⬝ᵥ ((∑ l ∈ Finset.univ.filter
                (fun l : Fin (Fintype.card ι) ↦ (l : ℕ) < iPred.1 + 1),
                Matrix.vecMulVec (w l) (w l)) *ᵥ v) =
              ∑ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card ι) ↦ (l : ℕ) < iPred.1 + 1),
                (w l ⬝ᵥ v) ^ 2 := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm, sq]
        rw [hsum_sq] at hdot_zero
        intro j hj
        have hj2 : (w j ⬝ᵥ v) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (w l ⬝ᵥ v)).mp hdot_zero j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        exact sq_eq_zero_iff.mp hj2
    have hdiff_zero :
        ∑ j : Fin (Fintype.card ι), (lam ⟨i.1, hi_card⟩ - lam j) * (w j ⬝ᵥ v) ^ 2 = 0 := by
      calc ∑ j : Fin (Fintype.card ι), (lam ⟨i.1, hi_card⟩ - lam j) * (w j ⬝ᵥ v) ^ 2
          = (∑ j : Fin (Fintype.card ι), lam ⟨i.1, hi_card⟩ * (w j ⬝ᵥ v) ^ 2) -
              ∑ j : Fin (Fintype.card ι), lam j * (w j ⬝ᵥ v) ^ 2 := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = lam ⟨i.1, hi_card⟩ * (∑ j : Fin (Fintype.card ι), (w j ⬝ᵥ v) ^ 2) -
              v ⬝ᵥ (A *ᵥ v) := by
              rw [← Finset.mul_sum,
                ← dotProduct_mulVec_orth_eigen hA.isHermitian w hw_orth hw_eig v]
        _ = 0 := by
              rw [← dotProduct_self_eq_sum_orth w hw_orth v, hv_norm, mul_one, hv_ray, sub_self]
    have hterm_nonneg : ∀ j : Fin (Fintype.card ι),
        0 ≤ (lam ⟨i.1, hi_card⟩ - lam j) * (w j ⬝ᵥ v) ^ 2 := fun j ↦ by
      by_cases hj : (j : ℕ) < m
      · simp [hcoeff_lt j hj]
      · have hle : lam j ≤ lam ⟨m, hm_card⟩ :=
          hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (not_lt.mp hj))
        rw [hm_eig] at hle
        exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
    have hcoeff_lam : ∀ j : Fin (Fintype.card ι),
        lam j * (w j ⬝ᵥ v) = lam ⟨i.1, hi_card⟩ * (w j ⬝ᵥ v) := fun j ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hterm_nonneg l).mp
        hdiff_zero j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm with hlam_eq | hsq_eq
      · rw [sub_eq_zero.mp hlam_eq]
      · simp [sq_eq_zero_iff.mp hsq_eq]
    have hv_exp := vector_eq_sum_orth w hw_orth v
    calc A *ᵥ v
        = ∑ j : Fin (Fintype.card ι), (w j ⬝ᵥ v) • (A *ᵥ w j) := by
            conv_lhs => rw [hv_exp, Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
      _ = ∑ j : Fin (Fintype.card ι), (lam ⟨i.1, hi_card⟩ * (w j ⬝ᵥ v)) • w j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hw_eig j, smul_smul, mul_comm (w j ⬝ᵥ v) (lam j), hcoeff_lam j]
      _ = lam ⟨i.1, hi_card⟩ • ∑ j : Fin (Fintype.card ι), (w j ⬝ᵥ v) • w j := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm
      _ = lam ⟨i.1, hi_card⟩ • v := by rw [← hv_exp]
  · rintro ⟨hV_orth, hV_eig⟩
    rw [ommJntObj_eq_min_iff_prefixes_proj hA hp hα hk Vstar]
    intro i
    let Vi := Vstar.prefixCols i.2
    let Gi := Vi * Viᵀ
    have hVi_orth : Viᵀ * Vi = 1 := by
      ext a b
      simp only [Vi, Matrix.mul_apply, Matrix.transpose_apply, Matrix.prefixCols_apply,
        Matrix.one_apply]
      have h := congrFun (congrFun hV_orth (Fin.castLE i.2 a)) (Fin.castLE i.2 b)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      simpa [Fin.castLE_inj] using h
    have hGi_idem : Gi * Gi = Gi := by
      calc (Vi * Viᵀ) * (Vi * Viᵀ) = Vi * (Viᵀ * Vi) * Viᵀ := by simp only [Matrix.mul_assoc]
        _ = Vi * Viᵀ := by rw [hVi_orth, Matrix.mul_one]
    have hGi_tr : Gi.trace = ((i.1 + 1 : ℕ) : ℝ) := by
      rw [show Gi = Vi * Viᵀ from rfl, Matrix.trace_mul_comm, hVi_orth, Matrix.trace_one,
        Fintype.card_fin]
    have hGiA_tr : (Gi * A).trace = topEigenvalueSum hA.isHermitian (i.1 + 1) := by
      have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
      have hGi_sum : Gi =
          ∑ j : Fin (i.1 + 1),
            Matrix.vecMulVec (fun r ↦ Vstar r (Fin.castLE i.2 j))
              (fun r ↦ Vstar r (Fin.castLE i.2 j)) := by
        ext r s
        simp [Gi, Vi, prefixCols_mul_transpose, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [hGi_sum, Finset.sum_mul, Matrix.trace_sum]
      calc ∑ j : Fin (i.1 + 1),
              (Matrix.vecMulVec (fun r ↦ Vstar r (Fin.castLE i.2 j))
                (fun r ↦ Vstar r (Fin.castLE i.2 j)) * A).trace
          = ∑ j : Fin (i.1 + 1),
              (fun r ↦ Vstar r (Fin.castLE i.2 j)) ⬝ᵥ
                (A *ᵥ fun r ↦ Vstar r (Fin.castLE i.2 j)) :=
              Finset.sum_congr rfl fun j _ ↦ trace_vecMulVec_mul hAsym _
        _ = ∑ j : Fin (i.1 + 1),
              hA.isHermitian.eigenvalues₀
                ⟨j.1, lt_of_lt_of_le (Nat.lt_of_lt_of_le j.2 i.2) hk_card⟩ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hV_eig (Fin.castLE i.2 j), dotProduct_smul, smul_eq_mul]
              have hjj := congrFun (congrFun hVi_orth j) j
              have hnorm1 :
                  (fun r ↦ Vstar r (Fin.castLE i.2 j)) ⬝ᵥ
                    (fun r ↦ Vstar r (Fin.castLE i.2 j)) = 1 := by
                simpa [Vi, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hjj
              rw [hnorm1, mul_one]; rfl
        _ = topEigenvalueSum hA.isHermitian (i.1 + 1) := by
              rw [topEigenvalueSum_def]
              refine Finset.sum_bij
                (fun j _ ↦ ⟨j.1, lt_of_lt_of_le (Nat.lt_of_lt_of_le j.2 i.2) hk_card⟩)
                (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                fun _ _ ↦ rfl
    exact ⟨hGi_idem, hGi_tr, hGiA_tr⟩

/-- **Automatic rank bound under distinct top-`(k + 1)` eigenvalues**: whenever `k < d` and the
top `k + 1` eigenvalues of a PSD matrix `A` are strictly distinct, `0 ≤ \lambda_k < \lambda_{k-1}`
forces `k ≤ A.rank`. -/
theorem le_rank_of_top_distinct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ} (hk_lt : k < Fintype.card ι)
    (hdist : ∀ i j : Fin (Fintype.card ι), i < j → (j : ℕ) < min (k + 1) (Fintype.card ι) →
      hA.isHermitian.eigenvalues₀ j < hA.isHermitian.eigenvalues₀ i) :
    k ≤ A.rank := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Nat.zero_le _
  · by_contra hlt
    have hrank : A.rank ≤ k - 1 := by omega
    have hm_lt : k - 1 < Fintype.card ι := lt_of_le_of_lt (Nat.sub_le _ _) hk_lt
    have heig0 : hA.isHermitian.eigenvalues₀ ⟨k - 1, hm_lt⟩ = 0 :=
      hA.eigenvalues₀_eq_zero_of_rank_le hrank ⟨k - 1, hm_lt⟩ le_rfl
    have hlt_eig := hdist ⟨k - 1, hm_lt⟩ ⟨k, hk_lt⟩ (Fin.mk_lt_mk.mpr (Nat.sub_lt hk0 zero_lt_one))
      (lt_min (Nat.lt_succ_self k) hk_lt)
    have hnonneg := hA.eigenvalues₀_nonneg ⟨k, hk_lt⟩
    linarith

/-- **Sharp repair of `thm:jnt_nesting`**: when `A` is PSD, `1 ≤ p`, every weight `α_i` is
strictly positive, `k ≤ A.rank`, and the top `\min(k + 1, d)` eigenvalues of `A` are strictly
distinct, `V^\star` achieves the global minimum of `ommJntObj p α A` if and only if each column
`v_i^\star` agrees with `± w_i` for the corresponding ordered orthonormal eigenvector `w_i`. -/
theorem ommJntObj_eq_min_iff_col_eq_pm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 < α i) (hk : k ≤ A.rank)
    (hdist : ∀ i j : Fin (Fintype.card ι), i < j → (j : ℕ) < min (k + 1) (Fintype.card ι) →
      hA.isHermitian.eigenvalues₀ j < hA.isHermitian.eigenvalues₀ i)
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hw_eig : ∀ i, A *ᵥ w i = hA.isHermitian.eigenvalues₀ i • w i)
    (Vstar : Matrix ι (Fin k) ℝ) :
    ommJntObj p α A Vstar =
        -∑ i : Fin k, α i * topEigenvalueSum hA.isHermitian (i.1 + 1) ↔
      ∀ i : Fin k,
        (fun r ↦ Vstar r i) =
          w ⟨i.1, lt_of_lt_of_le i.2 (hk.trans A.rank_le_card_width)⟩ ∨
        (fun r ↦ Vstar r i) =
          -w ⟨i.1, lt_of_lt_of_le i.2 (hk.trans A.rank_le_card_width)⟩ := by
  have hk_card : k ≤ Fintype.card ι := hk.trans A.rank_le_card_width
  rw [ommJntObj_eq_min_iff_orthonormal_eigenbasis hA hp hα hk Vstar]
  constructor
  · rintro ⟨hV_orth, hV_eig⟩ i
    let vi : ι → ℝ := fun r ↦ Vstar r i
    let wiIdx : Fin (Fintype.card ι) := ⟨i.1, lt_of_lt_of_le i.2 hk_card⟩
    have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have hlam_ne : ∀ j : Fin (Fintype.card ι), j ≠ wiIdx →
        hA.isHermitian.eigenvalues₀ j ≠ hA.isHermitian.eigenvalues₀ wiIdx := by
      intro j hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hi_lt : (wiIdx : ℕ) < min (k + 1) (Fintype.card ι) :=
          lt_min (Nat.lt_succ_of_lt i.2) (lt_of_lt_of_le i.2 hk_card)
        exact ne_of_gt (hdist j wiIdx hlt hi_lt)
      · by_cases hj_min : (j : ℕ) < min (k + 1) (Fintype.card ι)
        · exact ne_of_lt (hdist wiIdx j hgt hj_min)
        · have hk_lt : k < Fintype.card ι := by omega
          have hk_lt_min : k < min (k + 1) (Fintype.card ι) := lt_min (Nat.lt_succ_self k) hk_lt
          have h1 : hA.isHermitian.eigenvalues₀ ⟨k, hk_lt⟩ <
              hA.isHermitian.eigenvalues₀ wiIdx :=
            hdist wiIdx ⟨k, hk_lt⟩ (Fin.mk_lt_mk.mpr i.2) hk_lt_min
          have h2 : hA.isHermitian.eigenvalues₀ j ≤
              hA.isHermitian.eigenvalues₀ ⟨k, hk_lt⟩ :=
            hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
          exact ne_of_lt (lt_of_le_of_lt h2 h1)
    have hcoeff0 : ∀ j : Fin (Fintype.card ι), j ≠ wiIdx → w j ⬝ᵥ vi = 0 := by
      intro j hj
      have h1 : w j ⬝ᵥ (A *ᵥ vi) = hA.isHermitian.eigenvalues₀ wiIdx * (w j ⬝ᵥ vi) := by
        rw [hV_eig i, dotProduct_smul, smul_eq_mul]
      have h2 : w j ⬝ᵥ (A *ᵥ vi) = hA.isHermitian.eigenvalues₀ j * (w j ⬝ᵥ vi) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsym.eq, hw_eig j,
          smul_dotProduct, smul_eq_mul]
      have hmul0 : (hA.isHermitian.eigenvalues₀ j - hA.isHermitian.eigenvalues₀ wiIdx) *
          (w j ⬝ᵥ vi) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (hlam_ne j hj))
    have hvi_eq : vi = (w wiIdx ⬝ᵥ vi) • w wiIdx := by
      calc vi = ∑ j : Fin (Fintype.card ι), (w j ⬝ᵥ vi) • w j := vector_eq_sum_orth w hw_orth vi
        _ = (w wiIdx ⬝ᵥ vi) • w wiIdx := by
            rw [Finset.sum_eq_single wiIdx]
            · intro j _ hj; simp [hcoeff0 j hj]
            · intro hmem; exact absurd (Finset.mem_univ wiIdx) hmem
    have hvi_norm : vi ⬝ᵥ vi = 1 := by
      simpa [vi, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using
        congrFun (congrFun hV_orth i) i
    have hsq : (w wiIdx ⬝ᵥ vi) ^ 2 = 1 := by
      have h := dotProduct_self_eq_sum_orth w hw_orth vi
      rw [hvi_norm, Finset.sum_eq_single wiIdx] at h
      · exact h.symm
      · intro j _ hj; simp [hcoeff0 j hj]
      · intro hmem; exact absurd (Finset.mem_univ wiIdx) hmem
    have hsign : w wiIdx ⬝ᵥ vi = 1 ∨ w wiIdx ⬝ᵥ vi = -1 := sq_eq_one_iff.mp hsq
    rcases hsign with hpos | hneg
    · exact Or.inl (by simpa [hpos] using hvi_eq)
    · exact Or.inr (by simpa [hneg] using hvi_eq)
  · intro hcol
    classical
    let s : Fin k → ℝ := fun i ↦
      if (fun r ↦ Vstar r i) = w ⟨i.1, lt_of_lt_of_le i.2 hk_card⟩ then 1 else -1
    have hs_col : ∀ i : Fin k,
        (fun r ↦ Vstar r i) = s i • w ⟨i.1, lt_of_lt_of_le i.2 hk_card⟩ := fun i ↦ by
      dsimp only [s]
      split_ifs with h
      · simpa using h
      · simpa using (hcol i).resolve_left h
    have hs_sq : ∀ i : Fin k, s i * s i = 1 := fun i ↦ by
      dsimp only [s]; split_ifs <;> norm_num
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      have hdot : (fun r ↦ Vstar r a) ⬝ᵥ (fun r ↦ Vstar r b) =
          s a * s b *
            (w ⟨a.1, lt_of_lt_of_le a.2 hk_card⟩ ⬝ᵥ w ⟨b.1, lt_of_lt_of_le b.2 hk_card⟩) := by
        rw [hs_col a, hs_col b, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [dotProduct] at hdot
      rw [hdot, hw_orth]
      by_cases hab : a = b
      · subst hab; simp [hs_sq a]
      · have hne : (⟨a.1, lt_of_lt_of_le a.2 hk_card⟩ : Fin (Fintype.card ι)) ≠
            ⟨b.1, lt_of_lt_of_le b.2 hk_card⟩ := fun h ↦
          hab (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hab, hne]
    · intro i
      rw [hs_col i, Matrix.mulVec_smul, hw_eig, smul_comm]

/-- **Non-vacuous matrix joint-nesting witness**: for the non-diagonal rank-`2` PSD matrix
`A = [[34, 12], [12, 41]]` with distinct eigenvalues `50 > 25` and ordered orthonormal eigenbasis
`w 0 = ![3/5, 4/5]`, `w 1 = ![-4/5, 3/5]`, the matrix `V^\star = [w_0, w_1]` satisfies
`(V^\star)^T V^\star = I_2` and achieves the global minimum of `ommJntObj p α A` for all `1 ≤ p`
and all strictly positive weights `α`. -/
theorem exists_matrix_ommJnt_nonvacuous_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef)
      (Vstar : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → (Fin 2 → ℝ)),
      A 0 1 ≠ 0 ∧ A.rank = 2 ∧
      (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
      (∀ i, A *ᵥ w i = hA.isHermitian.eigenvalues₀ i • w i) ∧
      0 < hA.isHermitian.eigenvalues₀ 1 ∧
      hA.isHermitian.eigenvalues₀ 1 < hA.isHermitian.eigenvalues₀ 0 ∧
      Vstarᵀ * Vstar = 1 ∧
      (∀ i : Fin 2, (fun r ↦ Vstar r i) = w i) ∧
      ∀ (p : ℕ), 1 ≤ p → ∀ (α : Fin 2 → ℝ), (∀ i, 0 < α i) →
        ommJntObj p α A Vstar =
          -∑ i : Fin 2, α i * topEigenvalueSum hA.isHermitian (i.1 + 1) ∧
        IsLeast (Set.range (ommJntObj p α A : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
          (ommJntObj p α A Vstar) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
  let w : Fin 2 → (Fin 2 → ℝ) := ![ ![3 / 5, 4 / 5], ![-4 / 5, 3 / 5] ]
  let Vstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  have hA_eq :
      A = (50 : ℝ) • Matrix.vecMulVec (w 0) (w 0) +
        (25 : ℝ) • Matrix.vecMulVec (w 1) (w 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, w, Matrix.vecMulVec_apply]
  have hA_psd : A.PosSemidef := by
    rw [hA_eq]
    have hw0 : (Matrix.vecMulVec (w 0) (w 0)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (w 0)
    have hw1 : (Matrix.vecMulVec (w 1) (w 1)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (w 1)
    exact (hw0.smul (by norm_num)).add (hw1.smul (by norm_num))
  have hA01 : A 0 1 ≠ 0 := by norm_num [A]
  have hA_rank : A.rank = 2 := by
    have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [A]
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hw_orth : ∀ i j : Fin 2, w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [w, dotProduct, Fin.sum_univ_two]
  have hw0_eig : A *ᵥ w 0 = (50 : ℝ) • w 0 := by
    ext i; fin_cases i <;> norm_num [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw1_eig : A *ᵥ w 1 = (25 : ℝ) • w 1 := by
    ext i; fin_cases i <;> norm_num [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig_vals :=
    fin_two_eigenvalues_of_orth hA_psd (by norm_num : (25 : ℝ) < 50) hw_orth hw0_eig hw1_eig
  have hw_eig : ∀ i : Fin 2, A *ᵥ w i = hA_psd.isHermitian.eigenvalues₀ i • w i := by
    intro i; fin_cases i
    · exact hw0_eig.trans (congrArg (· • w 0) heig_vals.1.symm)
    · exact hw1_eig.trans (congrArg (· • w 1) heig_vals.2.symm)
  have hV_orth : Vstarᵀ * Vstar = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Vstar, Matrix.mul_apply, Fin.sum_univ_two]
  have hV_cols : ∀ i : Fin 2, (fun r ↦ Vstar r i) = w i := by
    intro i; ext r; fin_cases i <;> fin_cases r <;> norm_num [Vstar, w]
  refine ⟨A, hA_psd, Vstar, w, hA01, hA_rank, hw_orth, hw_eig,
    by rw [heig_vals.2]; norm_num, by rw [heig_vals.1, heig_vals.2]; norm_num,
    hV_orth, hV_cols, ?_⟩
  intro p hp α hα
  have hdist : ∀ i j : Fin (Fintype.card (Fin 2)), i < j →
      (j : ℕ) < min (2 + 1) (Fintype.card (Fin 2)) →
      hA_psd.isHermitian.eigenvalues₀ j < hA_psd.isHermitian.eigenvalues₀ i := by
    intro i j hij _
    have hi_lt : (i : ℕ) < 2 := by simpa using i.2
    have hj_lt : (j : ℕ) < 2 := by simpa using j.2
    have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have h0 : ((0 : Fin (Fintype.card (Fin 2))) : ℕ) = 0 := by decide
    have h1 : ((1 : Fin (Fintype.card (Fin 2))) : ℕ) = 1 := by decide
    have hi0 : i = 0 := Fin.ext (by omega)
    have hj1 : j = 1 := Fin.ext (by omega)
    rw [hi0, hj1, heig_vals.1, heig_vals.2]; norm_num
  have hk : 2 ≤ A.rank := by rw [hA_rank]
  have hmin_val :
      ommJntObj p α A Vstar =
        -∑ i : Fin 2, α i * topEigenvalueSum hA_psd.isHermitian (i.1 + 1) := by
    refine (ommJntObj_eq_min_iff_col_eq_pm hA_psd hp hα hk hdist w hw_orth hw_eig Vstar).mpr ?_
    intro i; exact Or.inl (by ext r; exact congrFun (hV_cols i) r)
  refine ⟨hmin_val, ?_⟩
  have hleast := isLeast_ommJntObj hA_psd 2 hp (fun i ↦ (hα i).le)
  have hrank_eq :
      ∑ i : Fin 2, α i * topEigenvalueSum hA_psd.isHermitian (min (i.1 + 1) A.rank) =
        ∑ i : Fin 2, α i * topEigenvalueSum hA_psd.isHermitian (i.1 + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.min_eq_left (Nat.le_trans i.2 hk)]
  rwa [hrank_eq, ← hmin_val] at hleast

end JointNestingCharacterizations

/-! ### 4. Operator Joint Nesting Mask Formula and Counterexample -/

section OperatorJointNestingMask

/-- Suffix cumulative sum vector mask `m_i = \sum_{l=i}^{k-1} \alpha_l` used in the PyTorch
joint-nesting implementation. -/
def jointVecMask {k : ℕ} (α : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ l : Fin k, if i ≤ l then α l else 0

/-- Definitional unfolding for `jointVecMask`. -/
theorem jointVecMask_def {k : ℕ} (α : Fin k → ℝ) :
    jointVecMask α = fun i ↦ ∑ l : Fin k, if i ≤ l then α l else 0 :=
  (rfl)

/-- Entrywise evaluation of `jointVecMask`. -/
@[simp]
theorem jointVecMask_apply {k : ℕ} (α : Fin k → ℝ) (i : Fin k) :
    jointVecMask α i = ∑ l : Fin k, if i ≤ l then α l else 0 :=
  (rfl)

/-- Symmetry of the joint-nesting matrix mask `jointNestingMask α`. -/
theorem jointNestingMask_isSymm {k : ℕ} (α : Fin k → ℝ) :
    (jointNestingMask α).IsSymm := by
  ext i j
  simp [jointNestingMask_apply, max_comm]

/-- For nonnegative weights `α`,
`jointNestingMask α i j = min (jointVecMask α i) (jointVecMask α j)` matching
`get_joint_nesting_masks`. -/
theorem jointNestingMask_eq_min_cumsum {k : ℕ} {α : Fin k → ℝ} (hα : ∀ l, 0 ≤ α l)
    (i j : Fin k) :
    jointNestingMask α i j = min (jointVecMask α i) (jointVecMask α j) := by
  rcases le_total i j with hij | hji
  · have hle : jointVecMask α j ≤ jointVecMask α i := by
      simp only [jointVecMask_apply]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hij.trans h1) h2
      · exact hα l
      · exact le_rfl
    rw [min_eq_right hle, jointNestingMask_apply, max_eq_right hij, jointVecMask_apply]
  · have hle : jointVecMask α i ≤ jointVecMask α j := by
      simp only [jointVecMask_apply]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hji.trans h1) h2
      · exact hα l
      · exact le_rfl
    rw [min_eq_left hle, jointNestingMask_apply, max_eq_left hji, jointVecMask_apply]

/-- **Exact operator joint-nesting mask identity**: for every linear operator `T`, weight vector
`α`, and `f : Fin k → H`, `opOmmJntObj T α f = opOmmJntMaskObj T α f`. -/
theorem opOmmJntObj_eq_opOmmJntMaskObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) :
    opOmmJntObj T α f = opOmmJntMaskObj T α f := by
  rw [opOmmJntObj_def, opOmmJntMaskObj_def]
  have hprefix_sum : ∀ (i : Fin k) (g : Fin k → ℝ),
      (∑ a : Fin (i.1 + 1), g (Fin.castLE i.2 a)) =
        ∑ a : Fin k, if a ≤ i then g a else 0 := fun i g ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ ↦ Fin.castLE i.2 a)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp a.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective i.2 h)
      (fun a ha ↦ ⟨⟨a.1, Nat.lt_succ_iff.mpr (Finset.mem_filter.mp ha).2⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  have hprefix_sum2 : ∀ (i : Fin k) (g : Fin k → Fin k → ℝ),
      (∑ a : Fin (i.1 + 1), ∑ b : Fin (i.1 + 1), g (Fin.castLE i.2 a) (Fin.castLE i.2 b)) =
        ∑ a : Fin k, ∑ b : Fin k, if max a b ≤ i then g a b else 0 := fun i g ↦ by
    rw [hprefix_sum i fun a ↦ ∑ b : Fin (i.1 + 1), g a (Fin.castLE i.2 b)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hprefix_sum i (g a)]
    by_cases ha : a ≤ i
    · simp only [ha, ↓reduceIte, max_le_iff, true_and]
    · simp only [ha, ↓reduceIte, max_le_iff, false_and, Finset.sum_const_zero]
  have hterm : ∀ i : Fin k,
      opOmmOneObj T (fun j : Fin (i.1 + 1) ↦ f (Fin.castLE i.2 j)) =
        (-2 * ∑ a : Fin k, if a ≤ i then ⟪f a, T (f a)⟫_ℝ else 0) +
          ∑ a : Fin k, ∑ b : Fin k,
            if max a b ≤ i then ⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ else 0 := fun i ↦ by
    rw [opOmmOneObj_def]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMoment_apply,
      Function.comp_apply]
    rw [hprefix_sum i fun a ↦ ⟪f a, T (f a)⟫_ℝ,
      hprefix_sum2 i fun a b ↦ ⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  congr 1
  · have hlin :
        (∑ i : Fin k, α i * (-2 * ∑ a : Fin k, if a ≤ i then ⟪f a, T (f a)⟫_ℝ else 0)) =
          -2 * ∑ i : Fin k, ∑ a : Fin k, if a ≤ i then α i * ⟪f a, T (f a)⟫_ℝ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    rw [hlin, Finset.sum_comm]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, jointNestingMask_apply,
      secondMoment_apply, Function.comp_apply, max_self]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  · have hquad :
        (∑ i : Fin k, α i * ∑ a : Fin k, ∑ b : Fin k,
            if max a b ≤ i then ⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ else 0) =
          ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin k,
            if max a b ≤ i then α i * (⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ) else 0 := by
      calc (∑ i : Fin k, α i * ∑ a : Fin k, ∑ b : Fin k,
              if max a b ≤ i then ⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ else 0)
          = ∑ i : Fin k, ∑ a : Fin k, ∑ b : Fin k,
              if max a b ≤ i then α i * (⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
        _ = ∑ a : Fin k, ∑ i : Fin k, ∑ b : Fin k,
              if max a b ≤ i then α i * (⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ) else 0 :=
              Finset.sum_comm
        _ = ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin k,
              if max a b ≤ i then α i * (⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ) else 0 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hquad]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      jointNestingMask_apply, secondMoment_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- **PyTorch joint-nesting mask equivalence**: when `T` is symmetric (`T.IsSymmetric`),
`opOmmJntMaskObj T α f` matches the elementwise PyTorch computation using `jointNestingMask α`. -/
theorem opOmmJntMaskObj_eq_pytorch_of_isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric)
    (α : Fin k → ℝ) (f : Fin k → H) :
    opOmmJntMaskObj T α f =
      -2 * ∑ i : Fin k, jointNestingMask α i i * secondMoment f (T ∘ f) i i +
        ∑ i : Fin k, ∑ j : Fin k,
          jointNestingMask α i j * secondMoment f (T ∘ f) i j * secondMoment f f i j := by
  rw [opOmmJntMaskObj_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : secondMoment f (T ∘ f) j i = secondMoment f (T ∘ f) i j := by
    simp only [secondMoment_apply, Function.comp_apply]
    rw [← hT (f j) (f i), real_inner_comm]
  rw [hsym]
  ring

/-- **Exact discrepancy of the literal paper mask formula**: `opOmmJntLiteralFormula T α f` differs
from `opOmmJntObj T α f` by the off-diagonal mask defect
`\sum_{i,j} (P_{ii} - P_{ij}) M[f]_{ij} M[f, Tf]_{ji}`. -/
theorem opOmmJntLiteralFormula_sub_opOmmJntObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) :
    opOmmJntLiteralFormula T α f - opOmmJntObj T α f =
      ∑ i : Fin k, ∑ j : Fin k,
        (jointNestingMask α i i - jointNestingMask α i j) *
          secondMoment f f i j * secondMoment f (T ∘ f) j i := by
  rw [opOmmJntObj_eq_opOmmJntMaskObj, opOmmJntLiteralFormula_def, opOmmJntMaskObj_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hlin1 :
      (∑ i : Fin k, jointNestingMask α i i * (-2 * secondMoment f (T ∘ f) i i)) =
        -2 * ∑ i : Fin k, jointNestingMask α i i * secondMoment f (T ∘ f) i i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad1 :
      (∑ i : Fin k, jointNestingMask α i i *
          ∑ j : Fin k, secondMoment f f i j * secondMoment f (T ∘ f) j i) =
        ∑ i : Fin k, ∑ j : Fin k,
          jointNestingMask α i i * secondMoment f f i j * secondMoment f (T ∘ f) j i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs :
      (∑ i : Fin k, jointNestingMask α i i *
          (-2 * secondMoment f (T ∘ f) i i +
            ∑ j : Fin k, secondMoment f f i j * secondMoment f (T ∘ f) j i)) =
        -2 * ∑ i : Fin k, jointNestingMask α i i * secondMoment f (T ∘ f) i i +
          ∑ i : Fin k, ∑ j : Fin k,
            jointNestingMask α i i * secondMoment f f i j * secondMoment f (T ∘ f) j i := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hlin1, hquad1]
  rw [hlhs]
  calc (-2 * ∑ i : Fin k, jointNestingMask α i i * secondMoment f (T ∘ f) i i +
          ∑ i : Fin k, ∑ j : Fin k,
            jointNestingMask α i i * secondMoment f f i j * secondMoment f (T ∘ f) j i) -
        (-2 * ∑ i : Fin k, jointNestingMask α i i * secondMoment f (T ∘ f) i i +
          ∑ i : Fin k, ∑ j : Fin k,
            jointNestingMask α i j * secondMoment f f i j * secondMoment f (T ∘ f) j i)
      = (∑ i : Fin k, ∑ j : Fin k,
            jointNestingMask α i i * secondMoment f f i j * secondMoment f (T ∘ f) j i) -
          ∑ i : Fin k, ∑ j : Fin k,
            jointNestingMask α i j * secondMoment f f i j * secondMoment f (T ∘ f) j i := by
          ring
    _ = ∑ i : Fin k, ∑ j : Fin k,
          (jointNestingMask α i i - jointNestingMask α i j) *
            secondMoment f f i j * secondMoment f (T ∘ f) j i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Counterexample refuting the literal joint-nesting mask formula**: on
`EuclideanSpace ℝ (Fin 2)` with `T = LinearMap.id`, `α = ![1, 1]`, and
`f = ![(1, 1), (1, 0)]`, the literal paper formula evaluates to `2` while the true jointly nested
objective `opOmmJntObj T α f` evaluates to `1`, because the trace of `P \odot (\cdots)` drops the
off-diagonal entry `P_{01} = 1`. -/
theorem opOmmJntLiteralFormula_ne_opOmmJntObj :
    let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    let α : Fin 2 → ℝ := ![1, 1]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ), WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)]
    opOmmJntLiteralFormula T α f = 2 ∧
      opOmmJntObj T α f = 1 ∧
      opOmmJntLiteralFormula T α f ≠ opOmmJntObj T α f := by
  intro T α f
  have hf_comp : T ∘ f = f := by funext i; simp [T]
  have hP00 : jointNestingMask α 0 0 = 2 := by
    simp [jointNestingMask_apply, Fin.sum_univ_two, α]; norm_num
  have hP01 : jointNestingMask α 0 1 = 1 := by
    simp [jointNestingMask_apply, Fin.sum_univ_two, α]
  have hP10 : jointNestingMask α 1 0 = 1 := by
    simp [jointNestingMask_apply, Fin.sum_univ_two, α]
  have hP11 : jointNestingMask α 1 1 = 1 := by
    simp [jointNestingMask_apply, Fin.sum_univ_two, α]
  have hM00 : secondMoment f f 0 0 = 2 := by
    rw [secondMoment_apply, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [f]
  have hM01 : secondMoment f f 0 1 = 1 := by
    rw [secondMoment_apply, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [f]
  have hM10 : secondMoment f f 1 0 = 1 := by
    rw [secondMoment_apply, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [f]
  have hM11 : secondMoment f f 1 1 = 1 := by
    rw [secondMoment_apply, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [f]
  have hobj : opOmmJntObj T α f = 1 := by
    rw [opOmmJntObj_eq_opOmmJntMaskObj, opOmmJntMaskObj_def, hf_comp]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    rw [hP00, hP01, hP10, hP11, hM00, hM01, hM10, hM11]; norm_num
  have hlit : opOmmJntLiteralFormula T α f = 2 := by
    rw [opOmmJntLiteralFormula_def, hf_comp]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    rw [hP00, hP11, hM00, hM01, hM10, hM11]; norm_num
  exact ⟨hlit, hobj, by linarith⟩

end OperatorJointNestingMask

end Papers.arxiv_2510_21952

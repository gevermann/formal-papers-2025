module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, Xi Chen, "A
   Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching",
   arXiv:2510.10945, https://arxiv.org/abs/2510.10945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10945.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix, Sketching, and Convex-Analytic Support Lemmas

Formalizes the auxiliary lemmas from the Appendix ("Other Useful Lemmas", `appendix.tex:524-649`)
and the matrix-algebraic and Taylor-expansion primitives used across Sections 2–6 of
`arXiv:2510.10945`:

* **Appendix Lemma (`lem:mu`, Theorem 2.1.10 of Nesterov 2003)**:
  `strongConvex_upper_grad_diff` and `sub_min_le_norm_grad_sq_div`.
* **Appendix Lemma (`eq:tr_F`)**:
  `frobNormSq_sqrt_eq_trace`, `opNorm_sqrt_sq_eq`, and
  `opNorm_transpose_mul_posSemidef_mul_eq`.
* **Appendix Lemma (`eq:rho`)**:
  `norm_inv_sqrt_grad_sq_ge`.
* **Appendix Lemma (`lem:bound_S_F_norm`) & Remark (`appendix.tex:632-635`)**:
  `frobNormSq_le_card_mul_opNorm_sq`, `sketch_frobNormSq_le_of_event`,
  `sketch_frobNormSq_high_prob`, `frobNormSq_eq_dim_of_entry_sq`.
* **Appendix Lemma (`lem:dd`)**:
  `linear_contraction_shift`, `iter_contraction_le_exp`.
* **Rank-one embedding properties** for Lemma `lem:ske`:
  `frobNormSq_rankOneMat`, `opNorm_rankOneMat`, `opNorm_rankOneMat_sketch_sub`.
* **Cubic Taylor remainder (`eq:mL`, `appendix.tex:156`)** and smooth/strongly-convex gradient
  and Hessian bounds used in Sections 5 and 6.
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory Set PaperLib

/-! ### 1. Matrix-analytic identities (`eq:tr_F`, rank-one embedding, Frobenius-spectral bounds) -/

/-- For any positive semidefinite matrix `A`, `‖A^{1/2}‖_F^2 = tr(A)`
(Appendix Lemma `eq:tr_F`, `appendix.tex:541-546`). -/
theorem frobNormSq_sqrt_eq_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : frobNormSq (CFC.sqrt A) = A.trace := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT : (CFC.sqrt A)ᵀ = CFC.sqrt A := hsqrt_psd.isHermitian
  rw [frobNormSq_eq_trace_mul_transpose, hA.sqrt_mul_transpose_sqrt]

/-- For any positive semidefinite matrix `A`, `‖A^{1/2}‖_2^2 = ‖A‖_2`
(Appendix Lemma `eq:tr_F`, `appendix.tex:541-546`). -/
theorem opNorm_sqrt_sq_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : ‖CFC.sqrt A‖ ^ 2 = ‖A‖ := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT : (CFC.sqrt A)ᴴ = CFC.sqrt A := hsqrt_psd.isHermitian
  have hT' : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hT
  have hmul : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    have h := hA.sqrt_mul_transpose_sqrt
    rw [hT'] at h
    rwa [hT]
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt A), hmul]

/-- For any real matrix `B`, `‖Bᵀ * B‖_2 = ‖B * Bᵀ‖_2 = ‖B‖_2^2`. -/
theorem opNorm_transpose_mul_self_eq_mul_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    ‖Bᵀ * B‖ = ‖B * Bᵀ‖ := by
  have h1 : ‖Bᵀ * B‖ = ‖B‖ * ‖B‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self B
  have h2 : ‖B * Bᵀ‖ = ‖Bᵀ‖ * ‖Bᵀ‖ := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self Bᵀ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using this
  have h3 : ‖Bᵀ‖ = ‖B‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose B
  rw [h1, h2, h3]

/-- For any positive semidefinite `A` and sketching matrix `S`,
`‖Sᵀ A S‖_2 = ‖A^{1/2} S Sᵀ A^{1/2}‖_2` (`eq:sas`, `appendix.tex:72-76`). -/
theorem opNorm_transpose_mul_posSemidef_mul_eq {d ℓ : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (S : Matrix (Fin d) (Fin ℓ) ℝ) :
    ‖Sᵀ * A * S‖ = ‖CFC.sqrt A * S * Sᵀ * CFC.sqrt A‖ := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT : (CFC.sqrt A)ᵀ = CFC.sqrt A := hsqrt_psd.isHermitian
  have hmul : CFC.sqrt A * CFC.sqrt A = A := by
    have h := hA.sqrt_mul_transpose_sqrt
    rwa [hT] at h
  have h1 : Sᵀ * A * S = (CFC.sqrt A * S)ᵀ * (CFC.sqrt A * S) := by
    rw [Matrix.transpose_mul, hT]
    calc Sᵀ * A * S = Sᵀ * (CFC.sqrt A * CFC.sqrt A) * S := by rw [hmul]
      _ = Sᵀ * CFC.sqrt A * (CFC.sqrt A * S) := by simp only [Matrix.mul_assoc]
  have h2 : CFC.sqrt A * S * Sᵀ * CFC.sqrt A = (CFC.sqrt A * S) * (CFC.sqrt A * S)ᵀ := by
    rw [Matrix.transpose_mul, hT]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]
  exact opNorm_transpose_mul_self_eq_mul_transpose (CFC.sqrt A * S)

/-- Quadratic form upper bound: `‖S v‖_A^2 ≤ ‖Sᵀ A S‖_2 * ‖v‖^2` for any `A, S, v`. -/
theorem matrixEnergyNormSq_mulVec_le {d ℓ : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    matrixEnergyNormSq A (S.toEuclideanLin v) ≤ ‖Sᵀ * A * S‖ * ‖v‖ ^ 2 := by
  have heq : matrixEnergyNormSq A (S.toEuclideanLin v) =
      ⟪v, (Sᵀ * A * S).toEuclideanLin v⟫ := by
    rw [matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [heq]
  have hcs : ⟪v, (Sᵀ * A * S).toEuclideanLin v⟫ ≤
      ‖v‖ * ‖(Sᵀ * A * S).toEuclideanLin v‖ := by
    calc ⟪v, (Sᵀ * A * S).toEuclideanLin v⟫
        ≤ |⟪v, (Sᵀ * A * S).toEuclideanLin v⟫| := le_abs_self _
      _ ≤ ‖v‖ * ‖(Sᵀ * A * S).toEuclideanLin v‖ := abs_real_inner_le_norm _ _
  have hop : ‖(Sᵀ * A * S).toEuclideanLin v‖ ≤ ‖Sᵀ * A * S‖ * ‖v‖ := by
    rw [Matrix.toLpLin_apply]
    exact Matrix.l2_opNorm_mulVec (Sᵀ * A * S) v
  nlinarith [norm_nonneg v]

/-- Operator-norm inequality for matrix-vector products in `EuclideanSpace`. -/
theorem norm_toEuclideanLin_le {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    ‖S.toEuclideanLin v‖ ≤ ‖S‖ * ‖v‖ := by
  rw [Matrix.toLpLin_apply]
  exact Matrix.l2_opNorm_mulVec S v

/-- Frobenius-squared norm bound `‖S‖_F^2 ≤ ℓ * ‖S‖_2^2` (`appendix.tex:626`). -/
theorem frobNormSq_le_card_mul_opNorm_sq {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) :
    frobNormSq S ≤ (ℓ : ℝ) * ‖S‖ ^ 2 := by
  rw [frobNormSq_eq_sum_norm_colVec_sq]
  have hcol (i : Fin ℓ) : ‖colVec S i‖ ^ 2 ≤ ‖S‖ ^ 2 := by
    let e : EuclideanSpace ℝ (Fin ℓ) := EuclideanSpace.single i (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hSe : S.toEuclideanLin e = colVec S i := by
      ext j
      simp [e, Matrix.toLpLin_apply]
    have h1 : ‖colVec S i‖ ≤ ‖S‖ := by
      calc ‖colVec S i‖ = ‖S.toEuclideanLin e‖ := by rw [hSe]
        _ ≤ ‖S‖ * ‖e‖ := norm_toEuclideanLin_le S e
        _ = ‖S‖ := by rw [he, mul_one]
    nlinarith [norm_nonneg (colVec S i), norm_nonneg S]
  calc ∑ i : Fin ℓ, ‖colVec S i‖ ^ 2
      ≤ ∑ _i : Fin ℓ, ‖S‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcol i
    _ = (ℓ : ℝ) * ‖S‖ ^ 2 := by simp

/-- For any positive semidefinite matrix `A`, `‖A‖_2 ≤ tr(A)`. -/
theorem opNorm_le_trace_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i)]
  intro i
  rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- For any positive semidefinite matrix `A`, `frobNormSq A ≤ ‖A‖_2 * tr(A)`. -/
theorem frobNormSq_le_opNorm_mul_trace_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : frobNormSq A ≤ ‖A‖ * A.trace := by
  have hsym : Aᵀ = A := hA.isHermitian
  have htr_sq : frobNormSq A = ∑ i : Fin d, hA.isHermitian.eigenvalues i ^ 2 := by
    rw [frobNormSq_eq_trace_transpose_mul, hsym]
    have hU : A = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
    have hA2 : A * A = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ 2) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
      have hU_mul : star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 :=
        Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
      calc A * A
          = ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
              Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
              star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) *
            ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
              Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
              star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) := by
                rw [← hU]
        _ = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
              (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
                ((star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
                  (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) *
                  Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues))) *
              star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
                simp only [Matrix.mul_assoc]
        _ = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
              Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ 2) *
              star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
                rw [hU_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
                congr 2; ext i; simp [sq]
    rw [hA2, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [htr_sq, hA.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnonneg : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have hle : hA.isHermitian.eigenvalues i ≤ ‖A‖ := by
    have h1 := norm_le_pi_norm hA.isHermitian.eigenvalues i
    rw [Real.norm_of_nonneg hnonneg, ← hA.isHermitian.l2_opNorm_eq_norm_eigenvalues] at h1
    exact h1
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  nlinarith

/-! ### 2. Rank-one embedding properties for Lemma `lem:ske` -/

/-- Squared Frobenius norm of `rankOneMat hd v` equals `‖v‖ ^ 2`. -/
theorem frobNormSq_rankOneMat {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    frobNormSq (rankOneMat hd v) = ‖v‖ ^ 2 := by
  rw [frobNormSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp [Real.norm_eq_abs, sq_abs]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Spectral norm of `rankOneMat hd v` equals `‖v‖`. -/
theorem opNorm_rankOneMat {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖rankOneMat hd v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
    have hmul : (rankOneMat hd v).toEuclideanLin x = x.ofLp ⟨0, hd⟩ • v := by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneMat_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ‖(rankOneMat hd v).toEuclideanLin x‖ ≤ ‖v‖ * ‖x‖
    rw [hmul, norm_smul, Real.norm_eq_abs]
    have hx0 : |x.ofLp ⟨0, hd⟩| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x ⟨0, hd⟩
    nlinarith [norm_nonneg v]
  · let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hmul : (rankOneMat hd v).toEuclideanLin e0 = v := by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneMat_apply, e0]
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ‖v‖ = ‖(rankOneMat hd v).toEuclideanLin e0‖ := by rw [hmul]
      _ ≤ ‖rankOneMat hd v‖ * ‖e0‖ := norm_toEuclideanLin_le _ _
      _ = ‖rankOneMat hd v‖ := by rw [he0, mul_one]

/-- For `A = rankOneMat hd v`,
`‖Aᵀ S Sᵀ A - Aᵀ A‖_2 = |‖Sᵀ v‖ ^ 2 - ‖v‖ ^ 2|`. -/
theorem opNorm_rankOneMat_sketch_sub {d ℓ : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin ℓ) ℝ) :
    ‖(rankOneMat hd v)ᵀ * S * Sᵀ * rankOneMat hd v - (rankOneMat hd v)ᵀ * rankOneMat hd v‖ =
      |‖Sᵀ.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2| := by
  set c : ℝ := ‖Sᵀ.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2
  set M : Matrix (Fin d) (Fin d) ℝ :=
    (rankOneMat hd v)ᵀ * S * Sᵀ * rankOneMat hd v - (rankOneMat hd v)ᵀ * rankOneMat hd v
  have hM_entry (i j : Fin d) :
      M i j = if i = ⟨0, hd⟩ ∧ j = ⟨0, hd⟩ then c else 0 := by
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, rankOneMat_apply]
    by_cases hi : i = ⟨0, hd⟩ <;> by_cases hj : j = ⟨0, hd⟩
    · subst hi; subst hj
      simp only [↓reduceIte, and_self]
      have h1 : ∑ x : Fin d, (∑ y : Fin ℓ, (∑ z : Fin d, v.ofLp z * S z y) * S x y) * v.ofLp x =
          ‖Sᵀ.toEuclideanLin v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Real.norm_eq_abs, sq_abs]
        simp only [sq]
        calc ∑ x : Fin d, (∑ y : Fin ℓ, (∑ z : Fin d, v.ofLp z * S z y) * S x y) * v.ofLp x
            = ∑ x : Fin d, ∑ y : Fin ℓ, (∑ z : Fin d, v.ofLp z * S z y) * (S x y * v.ofLp x) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ = ∑ y : Fin ℓ, ∑ x : Fin d, (∑ z : Fin d, v.ofLp z * S z y) * (S x y * v.ofLp x) :=
                Finset.sum_comm
          _ = ∑ y : Fin ℓ, (∑ z : Fin d, S z y * v.ofLp z) * (∑ x : Fin d, S x y * v.ofLp x) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
      have h2 : ∑ x : Fin d, v.ofLp x * v.ofLp x = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        simp only [sq]
      rw [h1, h2]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have hM_eq : M = Matrix.diagonal (fun i : Fin d ↦ if i = ⟨0, hd⟩ then c else 0) := by
    ext i j
    rw [hM_entry, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, ite_eq_right_iff, and_imp]
      intro hi hj
      exact absurd (hi.trans hj.symm) hij
  rw [hM_eq, Matrix.l2_opNorm_diagonal]
  rw [Pi.norm_def]
  have hsup : Finset.univ.sup (fun i : Fin d ↦ ‖if i = ⟨0, hd⟩ then c else 0‖₊) = ‖c‖₊ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ ↦ ?_
      split_ifs <;> simp
    · exact Finset.le_sup (f := fun i : Fin d ↦ ‖if i = ⟨0, hd⟩ then c else 0‖₊)
        (Finset.mem_univ ⟨0, hd⟩) |>.trans_eq' (by simp)
  rw [hsup]
  exact Real.norm_eq_abs c

/-! ### 3. Appendix Lemma `lem:bound_S_F_norm` and Remark (`appendix.tex:610-635`) -/

/-- Deterministic step of Appendix Lemma `lem:bound_S_F_norm`:
if `‖S Sᵀ - I_d‖_2 ≤ (1 / 4) * (1 + d / k)` then `‖S‖_2^2 ≤ 5 / 4 + d / (4 * k)` and
`‖S‖_F^2 ≤ 5 * ℓ / 4 + d * ℓ / (4 * k)`. -/
theorem sketch_opNorm_and_frobNormSq_of_event {d ℓ : ℕ} {k : ℝ}
    (S : Matrix (Fin d) (Fin ℓ) ℝ)
    (hevt : ‖S * Sᵀ - (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ (1 / 4 : ℝ) * (1 + (d : ℝ) / k)) :
    ‖S‖ ^ 2 ≤ 5 / 4 + (d : ℝ) / (4 * k) ∧
      frobNormSq S ≤ 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k) := by
  have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    by_cases hd : d = 0
    · subst hd
      have h0 : (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by ext i; exact Fin.elim0 i
      simp [h0]
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      simp
  have hSS : ‖S‖ ^ 2 = ‖S * Sᵀ‖ := by
    rw [← opNorm_transpose_mul_self_eq_mul_transpose S, sq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose_mul_self S).symm
  have hdiv : (1 / 4 : ℝ) * (1 + (d : ℝ) / k) = 1 / 4 + (d : ℝ) / (4 * k) := by ring
  have hnorm_le : ‖S‖ ^ 2 ≤ 5 / 4 + (d : ℝ) / (4 * k) := by
    have htri : ‖S * Sᵀ‖ - ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
        ‖S * Sᵀ - (1 : Matrix (Fin d) (Fin d) ℝ)‖ := norm_sub_norm_le _ _
    rw [hSS]
    linarith
  refine ⟨hnorm_le, ?_⟩
  have hfrob := frobNormSq_le_card_mul_opNorm_sq S
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hmul : (ℓ : ℝ) * (5 / 4 + (d : ℝ) / (4 * k)) =
      5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k) := by ring
  nlinarith

/-- **Appendix Lemma `lem:bound_S_F_norm`** (`appendix.tex:610-615`):
if `S` is an oblivious `(1/4, k, δ)`-random sketching matrix on `(Ω, P)`, then with probability
at least `1 - δ`, `‖S‖_F^2 ≤ 5 * ℓ / 4 + d * ℓ / (4 * k)`. -/
theorem sketch_frobNormSq_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} {k δ : ℝ}
    (hS : IsObliviousSketch P S (1 / 4) k δ) :
    1 - δ ≤ P.real {ω | frobNormSq (S ω) ≤ 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k)} := by
  have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (1 : Matrix (Fin d) (Fin d) ℝ)
  refine h1.trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    frobNormSq_one, Fintype.card_fin] at hω ⊢
  have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤ 1 := by
    by_cases hd : d = 0
    · subst hd
      have h0 : (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by ext i; exact Fin.elim0 i
      simp [h0]
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      simp
  have hevt : ‖S ω * (S ω)ᵀ - (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      (1 / 4 : ℝ) * (1 + (d : ℝ) / k) := by
    linarith
  exact (sketch_opNorm_and_frobNormSq_of_event (S ω) hevt).2

/-- **Appendix Remark (`appendix.tex:632-635`)**:
for any matrix `S : Matrix (Fin d) (Fin ℓ) ℝ` whose entries satisfy `S i j ^ 2 = 1 / ℓ`
(such as Rademacher or SRHT sketching matrices with `ℓ > 0`), `‖S‖_F^2 = d`. -/
theorem frobNormSq_eq_dim_of_entry_sq {d ℓ : ℕ} (hℓ : 0 < ℓ) (S : Matrix (Fin d) (Fin ℓ) ℝ)
    (hS : ∀ i j, S i j ^ 2 = ((ℓ : ℝ))⁻¹) : frobNormSq S = (d : ℝ) := by
  rw [frobNormSq_def]
  simp_rw [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hℓr : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  field_simp [hℓr]

/-! ### 4. Appendix Lemmas `lem:mu`, `eq:rho`, and `lem:dd` -/

/-- **Appendix Lemma `lem:mu`** (Theorem 2.1.10 of Nesterov 2003, `appendix.tex:527-532`):
if `φ` is `μ`-strongly convex (`μ > 0`) and differentiable on `EuclideanSpace ℝ (Fin d)`, then
`φ(y) ≤ φ(x) + ⟪∇φ(x), y - x⟫ + (1 / (2 μ)) * ‖∇φ(x) - ∇φ(y)‖ ^ 2`. -/
theorem strongConvex_upper_grad_diff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ) (hdiff : Differentiable ℝ φ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    φ y ≤ φ x + ⟪gradient φ x, y - x⟫ + (1 / (2 * μ)) * ‖gradient φ x - gradient φ y‖ ^ 2 := by
  have hgrad : ∀ z, HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ z)) z := fun z ↦
    (hdiff z).hasGradientAt.hasFDerivAt
  have hsc : ∀ u v, φ u + ⟪gradient φ u, v - u⟫ + μ / 2 * ‖v - u‖ ^ 2 ≤ φ v := fun u v ↦
    hconv.add_inner_add_half_le_of_hasFDerivAt (hgrad u) v
  have hxy : φ y + ⟪gradient φ y, x - y⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ φ x := hsc y x
  have h_quad : 0 ≤ ‖√(μ / 2) • (x - y) + (1 / √(2 * μ)) • (gradient φ y - gradient φ x)‖ ^ 2 :=
    sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    conj_trivial, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity)] at h_quad
  have hsqrt1 : √(μ / 2) ^ 2 = μ / 2 := Real.sq_sqrt (by positivity)
  have hsqrt2 : (1 / √(2 * μ)) ^ 2 = 1 / (2 * μ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hsqrt3 : 2 * √(μ / 2) * (1 / √(2 * μ)) = 1 := by
    have h2 : 2 * √(μ / 2) = √(2 * μ) := by
      have hsq : (2 * √(μ / 2)) ^ 2 = 2 * μ := by
        rw [mul_pow, hsqrt1]; ring
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hpos : √(2 * μ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [h2, mul_one_div_cancel hpos]
  have h_expand : 0 ≤ μ / 2 * ‖x - y‖ ^ 2 + ⟪x - y, gradient φ y - gradient φ x⟫ +
      1 / (2 * μ) * ‖gradient φ y - gradient φ x‖ ^ 2 := by
    have h1 : (√(μ / 2) * ‖x - y‖) ^ 2 = μ / 2 * ‖x - y‖ ^ 2 := by rw [mul_pow, hsqrt1]
    have h2 : (1 / √(2 * μ) * ‖gradient φ y - gradient φ x‖) ^ 2 =
        1 / (2 * μ) * ‖gradient φ y - gradient φ x‖ ^ 2 := by rw [mul_pow, hsqrt2]
    have h3 : 2 * (√(μ / 2) * (1 / √(2 * μ) * ⟪x - y, gradient φ y - gradient φ x⟫)) =
        ⟪x - y, gradient φ y - gradient φ x⟫ := by
      rw [← mul_assoc, ← mul_assoc, hsqrt3, one_mul]
    linarith
  have hinner : ⟪x - y, gradient φ y - gradient φ x⟫ =
      ⟪gradient φ y, x - y⟫ + ⟪gradient φ x, y - x⟫ := by
    rw [real_inner_comm, inner_sub_left, ← neg_sub y x, inner_neg_right, inner_neg_right]
    ring
  have hnorm_symm : ‖gradient φ y - gradient φ x‖ = ‖gradient φ x - gradient φ y‖ :=
    norm_sub_rev _ _
  rw [hinner, hnorm_symm] at h_expand
  linarith

/-- At a global minimizer `xStar` of a differentiable function `φ`, `∇φ(xStar) = 0`. -/
private lemma gradient_eq_zero_of_isMinOn {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hdiff : Differentiable ℝ φ)
    (hmin : IsMinOn φ Set.univ xStar) : gradient φ xStar = 0 := by
  have hnonneg (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪gradient φ xStar, v⟫ := by
    have hγ : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add xStar
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ xStar))
        (xStar + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hdiff xStar).hasGradientAt.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ φ (xStar + t • v)) ⟪gradient φ xStar, v⟫ 0 := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd.comp_hasDerivAt (0 : ℝ) hγ
    refine ge_of_tendsto h1.tendsto_slope_zero_right
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    have hge : φ xStar ≤ φ (xStar + t • v) := hmin (Set.mem_univ _)
    simp only [smul_eq_mul, zero_smul, add_zero, zero_add]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hge)
  apply ext_inner_right ℝ
  intro v
  rw [inner_zero_left]
  have h1 := hnonneg v
  have h2 := hnonneg (-v)
  rw [inner_neg_right] at h2
  linarith

/-- Polyak–Łojasiewicz consequence of `lem:mu`: if `xStar` minimizes `μ`-strongly convex
differentiable `φ`, then `φ x - φ xStar ≤ (1 / (2 * μ)) * ‖∇φ x‖ ^ 2`. -/
theorem sub_min_le_norm_grad_sq_div {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hdiff : Differentiable ℝ φ) (hmin : IsMinOn φ Set.univ xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    φ x - φ xStar ≤ (1 / (2 * μ)) * ‖gradient φ x‖ ^ 2 := by
  have hgrad0 : gradient φ xStar = 0 := gradient_eq_zero_of_isMinOn hdiff hmin
  have h := strongConvex_upper_grad_diff hμ hconv hdiff xStar x
  rw [hgrad0, inner_zero_left, zero_sub, norm_neg] at h
  linarith

/-- **Appendix Lemma `eq:rho`** (`appendix.tex:581-586`):
for a `μ`-strongly convex quadratic `φ` with positive definite Hessian `A`, minimizer `xStar`,
and positive definite approximate Hessian `H` satisfying `ρ • H ≼ A` (`ρ > 0`),
`2 * ρ * (φ x - φ xStar) ≤ ‖H^{-1/2} ∇φ(x)‖ ^ 2`. -/
theorem norm_inv_sqrt_grad_sq_ge {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A H : Matrix (Fin d) (Fin d) ℝ} {L ρ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hquad : IsConvexQuadratic φ A L) (hA_pd : A.PosDef) (hH_pd : H.PosDef)
    (hρ : 0 < ρ) (hpreceq : (A - ρ • H).PosSemidef)
    (hmin : IsMinOn φ Set.univ xStar) (x : EuclideanSpace ℝ (Fin d)) :
    2 * ρ * (φ x - φ xStar) ≤ ‖(CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x)‖ ^ 2 := by
  have hA_symm : Aᵀ = A := hA_pd.isHermitian
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne'
  have hA_inv_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hA_mul_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hdiff : Differentiable ℝ φ := (isConvexQuadratic_iff.mp hquad).2.2.2.1
  have hgrad_xStar : gradient φ xStar = 0 := gradient_eq_zero_of_isMinOn hdiff hmin
  have hquad_exp := (isConvexQuadratic_iff.mp hquad).2.2.2.2
  have hgrad_eq : gradient φ x = A.toEuclideanLin (x - xStar) := by
    apply ext_inner_right ℝ
    intro v
    have h1 := hquad_exp x (x + v)
    have h2 := hquad_exp xStar (x + v)
    have h3 := hquad_exp xStar x
    rw [hgrad_xStar, inner_zero_left, add_zero] at h2 h3
    simp only [add_sub_cancel_left] at h1
    have hdiff_eq : x + v - xStar = (x - xStar) + v := by abel
    rw [hdiff_eq] at h2
    have hexpand : matrixEnergyNormSq A ((x - xStar) + v) =
        matrixEnergyNormSq A (x - xStar) + 2 * ⟪A.toEuclideanLin (x - xStar), v⟫ +
          matrixEnergyNormSq A v := by
      simp only [matrixEnergyNormSq_def, map_add, inner_add_left, inner_add_right]
      have hsym_inner : ⟪x - xStar, A.toEuclideanLin v⟫ =
          ⟪A.toEuclideanLin (x - xStar), v⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, Matrix.toLpLin_apply]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm,
          dotProduct_comm]
      rw [hsym_inner, real_inner_comm v (A.toEuclideanLin (x - xStar))]
      ring
    linarith
  have hx_sub : x - xStar = A⁻¹.toEuclideanLin (gradient φ x) := by
    rw [hgrad_eq]
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hA_mul_inv]
  have hphi_eq :
      φ x - φ xStar = (1 / 2 : ℝ) * ⟪gradient φ x, A⁻¹.toEuclideanLin (gradient φ x)⟫ := by
    have h3 := hquad_exp xStar x
    rw [hgrad_xStar, inner_zero_left, add_zero] at h3
    rw [h3, add_sub_cancel_left, matrixEnergyNormSq_def, ← hgrad_eq, hx_sub, real_inner_comm]
  have hH_psd : H.PosSemidef := hH_pd.posSemidef
  have hHsqrt_psd : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hHsqrt_sym : (CFC.sqrt H)ᵀ = CFC.sqrt H := hHsqrt_psd.isHermitian
  have hHsqrt_mul : CFC.sqrt H * CFC.sqrt H = H := by
    have h := hH_psd.sqrt_mul_transpose_sqrt
    rwa [hHsqrt_sym] at h
  have hHsqrt_det : IsUnit (CFC.sqrt H).det := by
    have hdet : (CFC.sqrt H).det * (CFC.sqrt H).det = H.det := by
      rw [← Matrix.det_mul, hHsqrt_mul]
    have hne : (CFC.sqrt H).det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdet
      exact hH_pd.det_pos.ne' hdet.symm
    exact isUnit_iff_ne_zero.mpr hne
  have hHinv_sym : (CFC.sqrt H)⁻¹ᵀ = (CFC.sqrt H)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hHsqrt_sym]
  set g := gradient φ x
  set w := A⁻¹.toEuclideanLin g
  have hAw : A.toEuclideanLin w = g := by
    ext i
    simp [w, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hA_inv_mul]
  have hgw_nonneg : 0 ≤ ⟪g, w⟫ := by
    rw [← hAw, real_inner_comm, ← matrixEnergyNormSq_def]
    exact matrixEnergyNormSq_nonneg hA_pd.posSemidef w
  have hgw_ge : ρ * ‖(CFC.sqrt H).toEuclideanLin w‖ ^ 2 ≤ ⟪g, w⟫ := by
    rw [← matrixEnergyNormSq_eq_norm_sqrt_sq hH_psd]
    have hpsd := hpreceq.re_dotProduct_nonneg w.ofLp
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
    have h1 : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = ⟪g, w⟫ := by
      rw [← hAw, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, Matrix.toLpLin_apply, dotProduct_comm]
    have h2 : w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) = matrixEnergyNormSq H w := by
      rw [matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, Matrix.toLpLin_apply, dotProduct_comm]
    rw [h1, h2] at hpsd
    linarith
  have hgw_inner : ⟪g, w⟫ = ⟪(CFC.sqrt H)⁻¹.toEuclideanLin g, (CFC.sqrt H).toEuclideanLin w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHinv_sym, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hHsqrt_det, Matrix.one_mulVec]
  have hcs : ⟪g, w⟫ ≤ ‖(CFC.sqrt H)⁻¹.toEuclideanLin g‖ * ‖(CFC.sqrt H).toEuclideanLin w‖ := by
    rw [hgw_inner]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hsq : ⟪g, w⟫ ^ 2 ≤
      ‖(CFC.sqrt H)⁻¹.toEuclideanLin g‖ ^ 2 * ‖(CFC.sqrt H).toEuclideanLin w‖ ^ 2 := by
    rw [← mul_pow, sq, sq]
    exact mul_le_mul hcs hcs hgw_nonneg (by positivity)
  have hmain : ρ * ⟪g, w⟫ ≤ ‖(CFC.sqrt H)⁻¹.toEuclideanLin g‖ ^ 2 := by
    by_cases hgw0 : ⟪g, w⟫ = 0
    · rw [hgw0, mul_zero]; exact sq_nonneg _
    · have hgw_pos : 0 < ⟪g, w⟫ := lt_of_le_of_ne hgw_nonneg (Ne.symm hgw0)
      nlinarith
  rw [hphi_eq]
  linarith

/-- **Appendix Lemma `lem:dd`** (`appendix.tex:637-641`):
if `Δ' ≤ (1 - β) * Δ + c` with `0 < β` (in particular `0 < β ≤ 1`), then
`Δ' - c / β ≤ (1 - β) * (Δ - c / β)`. -/
theorem linear_contraction_shift {Δ Δ' β c : ℝ} (hβ : 0 < β)
    (hstep : Δ' ≤ (1 - β) * Δ + c) :
    Δ' - c / β ≤ (1 - β) * (Δ - c / β) := by
  have hne : β ≠ 0 := hβ.ne'
  have hident : (1 - β) * (Δ - c / β) + c / β = (1 - β) * Δ + c := by
    field_simp [hne]; ring
  linarith

/-- Exponential contraction bound: `(1 - β) ^ T ≤ Real.exp (-(T : ℝ) * β)` for `0 ≤ β ≤ 1`. -/
theorem one_sub_pow_le_exp {β : ℝ} (hβ1 : β ≤ 1) (T : ℕ) :
    (1 - β) ^ T ≤ Real.exp (-(T : ℝ) * β) := by
  have h1 : 1 - β ≤ Real.exp (-β) := by
    have := Real.add_one_le_exp (-β)
    linarith
  have hnonneg : 0 ≤ 1 - β := by linarith
  calc (1 - β) ^ T ≤ (Real.exp (-β)) ^ T := pow_le_pow_left₀ hnonneg h1 T
    _ = Real.exp ((T : ℝ) * (-β)) := (Real.exp_nat_mul (-β) T).symm
    _ = Real.exp (-(T : ℝ) * β) := by ring_nf

/-! ### 5. Cubic Taylor Remainder (`eq:mL`) and Smooth/Strongly-Convex Bounds -/

/-- **Cubic Taylor bound (`eq:mL`, `appendix.tex:156`)**:
if `φ` has `Lhat`-Lipschitz continuous Hessian on `EuclideanSpace ℝ (Fin d)`, then for all `x, y`,
`|φ(y) - φ(x) - ⟪∇φ(x), y - x⟫ - (1/2) ‖y - x‖_{∇^2 φ(x)}^2| ≤ (Lhat / 6) * ‖y - x‖ ^ 3`. -/
theorem cubic_taylor_bound_of_hessianLipschitz {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Lhat : ℝ} (hLhat : HasHessianLipschitz φ Lhat) (x y : EuclideanSpace ℝ (Fin d)) :
    |φ y - φ x - ⟪gradient φ x, y - x⟫ -
        (1 / 2 : ℝ) * matrixEnergyNormSq (Optimization.hessianMatrix φ x) (y - x)| ≤
      Lhat / 6 * ‖y - x‖ ^ 3 := by
  set h : EuclideanSpace ℝ (Fin d) := y - x
  set γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • h
  set ψ : ℝ → ℝ := fun t ↦ φ (γ t)
  set ψ' : ℝ → ℝ := fun t ↦ ⟪gradient φ (γ t), h⟫
  set ψ'' : ℝ → ℝ := fun t ↦ matrixEnergyNormSq (Optimization.hessianMatrix φ (γ t)) h
  have hLhat' := hasHessianLipschitz_iff.mp hLhat
  have hC2 : ContDiff ℝ 2 φ := hLhat'.2.1
  have hdiff1 : Differentiable ℝ φ := hC2.differentiable (by decide)
  have hdiff_fderiv : Differentiable ℝ (fderiv ℝ φ) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2.differentiable (by decide)
  have hcont_fderiv2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := by
    have h1 := ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2
    exact ((contDiff_succ_iff_fderiv (n := 0)).mp h1).2.2.continuous
  have hγ_deriv (t : ℝ) : HasDerivAt γ h t := by
    simpa [γ] using (hasDerivAt_id t).smul_const h |>.const_add x
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (ψ' t) t := by
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ (γ t))) (γ t) :=
      (hdiff1 (γ t)).hasGradientAt.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt t (hγ_deriv t)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hψ'_deriv (t : ℝ) : HasDerivAt ψ' (ψ'' t) t := by
    have h1 : ψ' = fun s ↦ fderiv ℝ φ (γ s) h := by
      funext s
      have hfd := (hdiff1 (γ s)).hasGradientAt.hasFDerivAt.fderiv
      simp only [ψ', ← InnerProductSpace.toDual_apply_apply, hfd]
    rw [h1]
    have hfd_eval : HasFDerivAt (fun z ↦ fderiv ℝ φ z h)
        ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ φ) (γ t))) (γ t) :=
      ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt).comp (γ t) (hdiff_fderiv (γ t)).hasFDerivAt
    have hcomp := hfd_eval.comp_hasDerivAt t (hγ_deriv t)
    have hval : ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ φ) (γ t))) h =
        ψ'' t := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ψ'',
        matrixEnergyNormSq_def]
      rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec φ (γ t) h h,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, Matrix.toLpLin_apply, dotProduct_comm]
    rwa [hval] at hcomp
  have hψ''_cont : Continuous ψ'' := by
    have heq : ψ'' = fun s ↦ fderiv ℝ (fderiv ℝ φ) (γ s) h h := by
      funext s
      simp only [ψ'', matrixEnergyNormSq_def,
        Optimization.fderiv_fderiv_eq_dotProduct_mulVec φ (γ s) h h,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        dotProduct_comm]
    rw [heq]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact ((hcont_fderiv2.comp hγ_cont).clm_apply continuous_const).clm_apply continuous_const
  have hψ''_bound (t : ℝ) (ht : 0 ≤ t) : |ψ'' t - ψ'' 0| ≤ Lhat * t * ‖h‖ ^ 3 := by
    have hdiff_mat : ψ'' t - ψ'' 0 =
        ⟪h, (Optimization.hessianMatrix φ (γ t) - Optimization.hessianMatrix φ x).toEuclideanLin
          h⟫ := by
      simp only [ψ'', γ, zero_smul, add_zero, matrixEnergyNormSq_def, map_sub,
        LinearMap.sub_apply, inner_sub_right]
    rw [hdiff_mat]
    have hcs : |⟪h, (Optimization.hessianMatrix φ (γ t) -
        Optimization.hessianMatrix φ x).toEuclideanLin h⟫| ≤
        ‖h‖ * ‖(Optimization.hessianMatrix φ (γ t) -
          Optimization.hessianMatrix φ x).toEuclideanLin h‖ := abs_real_inner_le_norm _ _
    have hop := norm_toEuclideanLin_le
      (Optimization.hessianMatrix φ (γ t) - Optimization.hessianMatrix φ x) h
    have hlip := hLhat'.2.2 (γ t) x
    have hγ_sub : ‖γ t - x‖ = t * ‖h‖ := by
      simp [γ, norm_smul, Real.norm_of_nonneg ht]
    rw [hγ_sub] at hlip
    calc |⟪h, (Optimization.hessianMatrix φ (γ t) -
            Optimization.hessianMatrix φ x).toEuclideanLin h⟫|
        ≤ ‖h‖ * (‖Optimization.hessianMatrix φ (γ t) - Optimization.hessianMatrix φ x‖ * ‖h‖) := by
          exact hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg h))
      _ ≤ ‖h‖ * (Lhat * (t * ‖h‖) * ‖h‖) := by
          gcongr
      _ = Lhat * t * ‖h‖ ^ 3 := by ring
  have hFTC_rem : ψ 1 - ψ 0 - ψ' 0 - (1 / 2 : ℝ) * ψ'' 0 =
      ∫ t in (0 : ℝ)..1, (1 - t) * (ψ'' t - ψ'' 0) := by
    let F : ℝ → ℝ := fun t ↦ ψ t + (1 - t) * ψ' t + (1 / 2 : ℝ) * (1 - t) ^ 2 * ψ'' 0
    have hF_deriv (t : ℝ) : HasDerivAt F ((1 - t) * (ψ'' t - ψ'' 0)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun s ↦ (1 - s) * ψ' s) ((-1) * ψ' t + (1 - t) * ψ'' t) t :=
        h1.mul (hψ'_deriv t)
      have h3 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (1 - s) ^ 2 * ψ'' 0)
          ((1 / 2 : ℝ) * (2 * (1 - t) ^ 1 * (-1)) * ψ'' 0) t :=
        ((h1.pow 2).const_mul (1 / 2 : ℝ)).mul_const (ψ'' 0)
      have hsum := ((hψ_deriv t).add h2).add h3
      convert hsum using 1
      ring
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * (ψ'' t - ψ'' 0)) :=
      (continuous_const.sub continuous_id).mul (hψ''_cont.sub continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hF_deriv t) (hcont.intervalIntegrable 0 1)
    rw [hftc]
    simp only [F, sub_self, zero_mul, add_zero, sub_zero, one_mul, one_pow, mul_one]
    ring
  have hlhs_eq : φ y - φ x - ⟪gradient φ x, y - x⟫ -
      (1 / 2 : ℝ) * matrixEnergyNormSq (Optimization.hessianMatrix φ x) (y - x) =
      ψ 1 - ψ 0 - ψ' 0 - (1 / 2 : ℝ) * ψ'' 0 := by
    simp [ψ, ψ', ψ'', γ, h]
  rw [hlhs_eq, hFTC_rem]
  calc |∫ t in (0 : ℝ)..1, (1 - t) * (ψ'' t - ψ'' 0)|
      ≤ ∫ t in (0 : ℝ)..1, |(1 - t) * (ψ'' t - ψ'' 0)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (Lhat * t * ‖h‖ ^ 3) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((continuous_const.sub continuous_id).mul
            (hψ''_cont.sub continuous_const)).abs.intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * (Lhat * t * ‖h‖ ^ 3)).intervalIntegrable
            0 1) fun t ht ↦ ?_
        rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
        exact mul_le_mul_of_nonneg_left (hψ''_bound t ht.1) (by linarith [ht.2])
    _ = Lhat / 6 * ‖h‖ ^ 3 := by
        have hpoly : ∫ t in (0 : ℝ)..1, (1 - t) * t = 1 / 6 := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) ((1 - t) * t) t := by
            intro t _
            have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
              convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
            have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
              convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1; ring
            convert h1.sub h2 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * t).intervalIntegrable 0 1)]
          norm_num
        have hfact : (fun t : ℝ ↦ (1 - t) * (Lhat * t * ‖h‖ ^ 3)) =
            fun t ↦ (Lhat * ‖h‖ ^ 3) * ((1 - t) * t) := by
          funext t; ring
        rw [hfact, intervalIntegral.integral_const_mul, hpoly]
        ring

/-- For a convex `L`-smooth differentiable function `φ` with minimizer `xStar`,
`‖∇φ(x)‖ ^ 2 ≤ 2 * L * (φ x - φ xStar)` (`appendix.tex:268`). -/
theorem norm_grad_sq_le_two_L_mul_sub {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hmin : IsMinOn φ Set.univ xStar) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient φ x‖ ^ 2 ≤ 2 * L * (φ x - φ xStar) := by
  have hL : 0 < L := hsmooth.lip_pos
  set y : EuclideanSpace ℝ (Fin d) := x - L⁻¹ • gradient φ x
  have hle : φ y ≤ φ x + ⟪gradient φ x, y - x⟫ + L / 2 * ‖x - y‖ ^ 2 := hsmooth.apply_le x y
  have hmin_y : φ xStar ≤ φ y := hmin (Set.mem_univ y)
  have hyx : y - x = -(L⁻¹ • gradient φ x) := by simp [y]
  have hxy : x - y = L⁻¹ • gradient φ x := by simp [y]
  rw [hyx, hxy, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hle
  have hsimp : -L⁻¹ * ‖gradient φ x‖ ^ 2 + L / 2 * (L⁻¹ * ‖gradient φ x‖) ^ 2 =
      -(1 / (2 * L)) * ‖gradient φ x‖ ^ 2 := by
    field_simp [hL.ne']; ring
  have hstep : φ xStar ≤ φ x - (1 / (2 * L)) * ‖gradient φ x‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left (show (1 / (2 * L)) * ‖gradient φ x‖ ^ 2 ≤ φ x - φ xStar
    by linarith) (show (0 : ℝ) ≤ 2 * L by positivity)
  have hcancel : 2 * L * (1 / (2 * L) * ‖gradient φ x‖ ^ 2) = ‖gradient φ x‖ ^ 2 := by
    field_simp [hL.ne']
  linarith

/-- For a `C^2` `μ`-strongly convex `L`-smooth function `φ`, the Hessian at every `x` satisfies
`μ • I ≼ ∇^2 φ(x) ≼ L • I` (so `∇^2 φ(x)` is positive definite for `μ > 0`, `‖∇^2 φ(x)‖_2 ≤ L`,
and `tr(∇^2 φ(x)) ≤ d * L`). -/
theorem hessianMatrix_bounds_of_strongConvex_smooth {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ L : ℝ} (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ)) (hC2 : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Optimization.hessianMatrix φ x).PosDef ∧
      ‖Optimization.hessianMatrix φ x‖ ≤ L ∧
      (Optimization.hessianMatrix φ x).trace ≤ (d : ℝ) * L := by
  have hsym : (Optimization.hessianMatrix φ x).IsHermitian :=
    Optimization.hessianMatrix_isSymm (hC2.contDiffAt)
  have hquad_bounds (v : EuclideanSpace ℝ (Fin d)) :
      μ * ‖v‖ ^ 2 ≤ matrixEnergyNormSq (Optimization.hessianMatrix φ x) v ∧
        matrixEnergyNormSq (Optimization.hessianMatrix φ x) v ≤ L * ‖v‖ ^ 2 := by
    have hdiff1 : Differentiable ℝ φ := hC2.differentiable (by decide)
    have hdiff_fderiv : Differentiable ℝ (fderiv ℝ φ) :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2.differentiable (by decide)
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
    let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient φ (γ t), v⟫
    have hγ_deriv (t : ℝ) : HasDerivAt γ v t := by
      simpa [γ] using (hasDerivAt_id t).smul_const v |>.const_add x
    have hψ'_deriv0 : HasDerivAt ψ' (matrixEnergyNormSq (Optimization.hessianMatrix φ x) v) 0 := by
      have h1 : ψ' = fun s ↦ fderiv ℝ φ (γ s) v := by
        funext s
        have hfd := (hdiff1 (γ s)).hasGradientAt.hasFDerivAt.fderiv
        simp only [ψ', ← InnerProductSpace.toDual_apply_apply, hfd]
      rw [h1]
      have hfd_eval : HasFDerivAt (fun z ↦ fderiv ℝ φ z v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) (γ 0))) (γ 0) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp (γ 0)
          (hdiff_fderiv (γ 0)).hasFDerivAt
      have hcomp := hfd_eval.comp_hasDerivAt (0 : ℝ) (hγ_deriv 0)
      have hval : ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderiv ℝ (fderiv ℝ φ) (γ 0))) v =
          matrixEnergyNormSq (Optimization.hessianMatrix φ x) v := by
        have hγ0 : γ 0 = x := by simp [γ]
        rw [hγ0]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          matrixEnergyNormSq_def]
        rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec φ x v v,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp [star_trivial, Matrix.toLpLin_apply, dotProduct_comm]
      rwa [hval] at hcomp
    have hslope (t : ℝ) (ht : 0 < t) :
        μ * ‖v‖ ^ 2 ≤ (ψ' t - ψ' 0) / t ∧ (ψ' t - ψ' 0) / t ≤ L * ‖v‖ ^ 2 := by
      have hgrad_fd : ∀ z, HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ z)) z :=
        fun z ↦ (hdiff1 z).hasGradientAt.hasFDerivAt
      have hsc1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hgrad_fd x) (x + t • v)
      have hsc2 := hconv.add_inner_add_half_le_of_hasFDerivAt (hgrad_fd (x + t • v)) x
      have hsm1 := hsmooth.apply_le x (x + t • v)
      have hsm2 := hsmooth.apply_le (x + t • v) x
      simp only [add_sub_cancel_left, sub_add_cancel_left, inner_neg_right, inner_smul_right,
        norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at hsc1 hsc2 hsm1 hsm2
      have hψ'0 : ψ' 0 = ⟪gradient φ x, v⟫ := by simp [ψ', γ]
      have hψ't : ψ' t = ⟪gradient φ (x + t • v), v⟫ := by simp [ψ', γ]
      rw [hψ't, hψ'0]
      constructor
      · rw [le_div_iff₀ ht]; nlinarith
      · rw [div_le_iff₀ ht]; nlinarith
    have hlim := hψ'_deriv0.tendsto_slope_zero_right
    have hlow : μ * ‖v‖ ^ 2 ≤ matrixEnergyNormSq (Optimization.hessianMatrix φ x) v :=
      ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simpa [smul_eq_mul, div_eq_inv_mul] using (hslope t ht).1)
    have hhigh : matrixEnergyNormSq (Optimization.hessianMatrix φ x) v ≤ L * ‖v‖ ^ 2 :=
      le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simpa [smul_eq_mul, div_eq_inv_mul] using (hslope t ht).2)
    exact ⟨hlow, hhigh⟩
  have hpd : (Optimization.hessianMatrix φ x).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v hv ↦ ?_⟩
    set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      ext i
      simpa [w] using congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h0
    have hpos : 0 < μ * ‖w‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hw))
    have hlb := (hquad_bounds w).1
    rw [matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct] at hlb
    simpa [w, star_trivial, Matrix.toLpLin_apply, dotProduct_comm] using lt_of_lt_of_le hpos hlb
  have hop : ‖Optimization.hessianMatrix φ x‖ ≤ L := by
    rw [hsym.l2_opNorm_eq_norm_eigenvalues]
    rw [pi_norm_le_iff_of_nonneg hsmooth.lip_pos.le]
    intro i
    rw [Real.norm_of_nonneg (hpd.posSemidef.eigenvalues_nonneg i)]
    set u : EuclideanSpace ℝ (Fin d) := hsym.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hsym.eigenvectorBasis.orthonormal.1 i
    have hu_eig : (Optimization.hessianMatrix φ x).toEuclideanLin u =
        hsym.eigenvalues i • u := by
      ext j
      simpa [u, Matrix.toLpLin_apply] using congr_fun (hsym.mulVec_eigenvectorBasis i) j
    have hub := (hquad_bounds u).2
    rw [matrixEnergyNormSq_def, hu_eig, inner_smul_right, real_inner_self_eq_norm_sq,
      hu_norm] at hub
    simpa using hub
  have htr : (Optimization.hessianMatrix φ x).trace ≤ (d : ℝ) * L := by
    rw [Matrix.trace]
    have hdiag (i : Fin d) : Optimization.hessianMatrix φ x i i ≤ L := by
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
      have he : ‖e‖ = 1 := by simp [e]
      have hub := (hquad_bounds e).2
      rw [matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct] at hub
      have hval : (Optimization.hessianMatrix φ x *ᵥ e.ofLp) ⬝ᵥ e.ofLp =
          Optimization.hessianMatrix φ x i i := by
        simp [e, dotProduct, Matrix.mulVec]
      rw [he] at hub
      simpa [Matrix.toLpLin_apply, star_trivial, hval] using hub
    calc ∑ i : Fin d, Optimization.hessianMatrix φ x i i
        ≤ ∑ _i : Fin d, L := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (d : ℝ) * L := by simp
  exact ⟨hpd, hop, htr⟩

end

end Papers.arxiv_2510_10945

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2508_16817.Defs

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.MetricEquivalence
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Merit Function Conditioning, Polyak--Łojasiewicz Bounds, and Jacobian Lipschitzness

Formalization of Section 3 and Appendices B, C, and D of `arXiv:2508.16817`
(`arXiv:2508.16817`, 2026-02-07 source snapshot).

## Main declarations

- **Proposition 1 (`Papers.arxiv_2508_16817`)**: `generalSumOfSquares_isPLOn`, `meritPLConst`,
  `merit_isPLOn`, `merit_isPolyakLojasiewicz_univ`.
- **Lemma 1 & Remarks 1--3 (`Papers.arxiv_2508_16817`)**: `l2_opNorm_subdiagMatrix_pow_le`,
  `l2_opNorm_jacMatrix_inv_le_sum`, `l2_opNorm_jacMatrix_inv_le_of_conj`, `chainLM`, `subdiagLM`,
  `jacLM`, `jacLMInv`, `seminorm_jacLMInv_l1_le_sum`, `seminorm_jacLMInv_l2_le_sum`, `chainOp`,
  `jacOp`, `jacOpInv`, `opNorm_jacOpInv_le_sum`, `l2_opNorm_jacMatrix_inv_le_geom`,
  `l2_opNorm_jacMatrix_inv_le_of_eq_one`, `posSemidef_sub_transpose_mul_iff_l2_opNorm_sqrt_le`,
  `blockDiagMatrix`, `l2_opNorm_sqrt_inv_mul_sqrt_eq_sqrt_l2CondNumber`,
  `l2_opNorm_jacMatrix_inv_le_timeVaryingMetric`,
  `l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_geom`,
  `l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_of_eq_one`, `overshoot_decay_lt_one`,
  `l2_opNorm_jacMatrix_inv_le_burnIn`.
- **Theorem 1 (`Papers.arxiv_2508_16817`)**: `sqrt_meritPLConst_bounds_of_lleRegularity`,
  `sqrt_meritPLConst_bounds_of_lleRegularity_zero`,
  `sqrt_meritPLConst_lower_of_bounded_spectral_norm`,
  `sqrt_meritPLConst_lower_of_bounded_spectral_norm_div`, `l2_opNorm_residualJacobian_ge_one`,
  `l2_opNorm_residualJacobian_le_one_add`, `l2CondNumber_residualJacobian_le`,
  `l2CondNumber_residualJacobian_le_of_meritPLConst`,
  `abs_minSingularValue_residualJacobian_sub_le`,
  `exists_pos_closedBall_abs_minSingularValue_residualJacobian_sub_le`.
- **Theorem 2 (`Papers.arxiv_2508_16817`)**:
  `lipschitz_residualJacobian_of_lipschitz_stepJacobian`.

## Source correspondence

- `\label{prop:DEER_is_PL}`: `generalSumOfSquares_isPLOn`, `meritPLConst`, `merit_isPLOn`,
  `merit_isPolyakLojasiewicz_univ`.
- `\label{lemma:bound_on_J_inverse}`: `l2_opNorm_subdiagMatrix_pow_le`,
  `l2_opNorm_jacMatrix_inv_le_sum`, `l2_opNorm_jacMatrix_inv_le_of_conj`,
  `seminorm_jacLMInv_l1_le_sum`, `seminorm_jacLMInv_l2_le_sum`, `opNorm_jacOpInv_le_sum`.
- `\label{rem:contr_id}`: `l2_opNorm_jacMatrix_inv_le_geom`,
  `l2_opNorm_jacMatrix_inv_le_of_eq_one`.
- Appendix C.1, Remarks 2--3: `posSemidef_sub_transpose_mul_iff_l2_opNorm_sqrt_le`,
  `blockDiagMatrix`, `l2_opNorm_sqrt_inv_mul_sqrt_eq_sqrt_l2CondNumber`,
  `l2_opNorm_jacMatrix_inv_le_timeVaryingMetric`,
  `l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_geom`, `overshoot_decay_lt_one`,
  `l2_opNorm_jacMatrix_inv_le_burnIn`.
- `\label{theorem:PL-LLE}`, `\label{theorem:local_PL_LLE}`: Section 3.
- `\label{theorem:Lipschitz}`: `lipschitz_residualJacobian_of_lipschitz_stepJacobian`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

/-! ### Section 1: Merit Function is Polyak--Łojasiewicz -/

section MeritPL

private lemma hasFDerivAt_half_norm_sq {N M : ℕ}
    (r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (s : EuclideanSpace ℝ (Fin N)) (hr : DifferentiableAt ℝ r s) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖r x‖ ^ 2)
      (innerSL ℝ ((Matrix.toEuclideanLin.symm
        (fderiv ℝ r s : _ →ₗ[ℝ] _))ᵀ.toEuclideanLin (r s))) s := by
  let J : Matrix (Fin M) (Fin N) ℝ := Matrix.toEuclideanLin.symm (fderiv ℝ r s : _ →ₗ[ℝ] _)
  refine ((hr.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext1 v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul]
  have hjac : J.toEuclideanLin v = fderiv ℝ r s v :=
    DFunLike.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, ← hjac]
  exact Matrix.inner_toEuclideanLin_eq_inner_transpose J (r s) v

/-- **General nonlinear sum-of-squares Polyak--Łojasiewicz inequality**: if `r sStar = 0` and
`r` is differentiable on a nonempty set `S`, then `L s = (1 / 2) * ‖r s‖ ^ 2` satisfies `IsPLOn`
with gradient `(jac s)ᵀ (r s)` and constant `μ = sInf { (jac s)ᵀ.minSingularValue ^ 2 | s ∈ S }`. -/
theorem generalSumOfSquares_isPLOn {N M : ℕ}
    (r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (S : Set (EuclideanSpace ℝ (Fin N))) (hS : S.Nonempty)
    (sStar : EuclideanSpace ℝ (Fin N)) (hsStar : r sStar = 0)
    (hr : ∀ s ∈ S, DifferentiableAt ℝ r s) :
    let jac : EuclideanSpace ℝ (Fin N) → Matrix (Fin M) (Fin N) ℝ :=
      fun s ↦ Matrix.toEuclideanLin.symm (fderiv ℝ r s : _ →ₗ[ℝ] _)
    let μ : ℝ := sInf { (jac s)ᵀ.minSingularValue ^ 2 | s ∈ S }
    IsPLOn (fun s ↦ (1 / 2 : ℝ) * ‖r s‖ ^ 2)
      (fun s ↦ (jac s)ᵀ.toEuclideanLin (r s)) μ S sStar := by
  intro jac μ
  have hS_ne : { (jac s)ᵀ.minSingularValue ^ 2 | s ∈ S }.Nonempty :=
    let ⟨s₀, hs₀⟩ := hS; ⟨_, s₀, hs₀, rfl⟩
  have hS_bdd : BddBelow { (jac s)ᵀ.minSingularValue ^ 2 | s ∈ S } :=
    ⟨0, by rintro _ ⟨s, -, rfl⟩; positivity⟩
  refine (isPLOn_iff).mpr ⟨le_csInf hS_ne fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _, fun s hs ↦
    ⟨hasFDerivAt_half_norm_sq r s (hr s hs), ?_⟩⟩
  have hμ_le : μ ≤ (jac s)ᵀ.minSingularValue ^ 2 := csInf_le hS_bdd ⟨s, hs, rfl⟩
  have hmin := Matrix.sq_minSingularValue_mul_norm_sq_le (jac s)ᵀ (r s)
  rw [show (1 / 2 : ℝ) * ‖r sStar‖ ^ 2 = 0 by rw [hsStar, norm_zero]; norm_num, sub_zero]
  nlinarith [sq_nonneg ‖r s‖]

variable {T D : ℕ}

/-- Trajectory merit Polyak--Łojasiewicz constant `inf_{s ∈ S} σ_min(J(s)) ^ 2`. -/
noncomputable def meritPLConst
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) : ℝ :=
  sInf { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S }

/-- Definitional expansion of `Papers.arxiv_2508_16817.meritPLConst`. -/
theorem meritPLConst_def
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) :
    meritPLConst f S = sInf { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S } := rfl

/-- `meritPLConst f S` is unconditionally nonnegative. -/
theorem meritPLConst_nonneg
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) : 0 ≤ meritPLConst f S := by
  rw [meritPLConst_def]; exact Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦ hs ▸ sq_nonneg _

/-- **Merit function Polyak--Łojasiewicz inequality on `S`**: if every `f t` is differentiable at
`prevState s₀ s t` for all `s ∈ S`, then `merit f s₀` satisfies `IsPLOn` with constant
`meritPLConst f S` around `trueTrajectory f s₀`. -/
theorem merit_isPLOn
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hS : S.Nonempty)
    (hf : ∀ s ∈ S, ∀ t : Fin T, DifferentiableAt ℝ (f t) (prevState s₀ s t)) :
    IsPLOn (merit f s₀)
      (fun s ↦ (residualJacobian f s)ᵀ.toEuclideanLin (residual f s₀ s))
      (meritPLConst f S) S (trueTrajectory f s₀) := by
  have hS_ne : { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S }.Nonempty :=
    let ⟨s₀, hs₀⟩ := hS; ⟨_, s₀, hs₀, rfl⟩
  have hS_bdd : BddBelow { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S } :=
    ⟨0, by rintro _ ⟨s, -, rfl⟩; positivity⟩
  refine (isPLOn_iff).mpr
    ⟨by rw [meritPLConst_def]; exact le_csInf hS_ne fun _ ⟨_, _, hs⟩ ↦ hs ▸ sq_nonneg _,
      fun s hs ↦ ⟨hasFDerivAt_merit f s₀ s (hf s hs), ?_⟩⟩
  have hμ_le : meritPLConst f S ≤ (residualJacobian f s).minSingularValue ^ 2 := by
    rw [meritPLConst_def]; exact csInf_le hS_bdd ⟨s, hs, rfl⟩
  have hmin := Matrix.sq_minSingularValue_mul_norm_sq_le
    (residualJacobian f s)ᵀ (residual f s₀ s)
  rw [minSingularValue_transpose] at hmin
  rw [merit_trueTrajectory, sub_zero, merit_def]
  nlinarith [sq_nonneg ‖residual f s₀ s‖]

/-- **Global `TauCeti.IsPolyakLojasiewicz` certificate for `merit`**: when `0 < meritPLConst f univ`
and every `f t` is differentiable at all `prevState s₀ s t`, `merit f s₀` satisfies
`TauCeti.IsPolyakLojasiewicz` with parameter `meritPLConst f Set.univ`. -/
theorem merit_isPolyakLojasiewicz_univ
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (hμ : 0 < meritPLConst f Set.univ)
    (hf : ∀ s (t : Fin T), DifferentiableAt ℝ (f t) (prevState s₀ s t)) :
    TauCeti.IsPolyakLojasiewicz (meritPLConst f Set.univ)
      (merit f s₀ (trueTrajectory f s₀)) (merit f s₀)
      (fun s ↦ (residualJacobian f s)ᵀ.toEuclideanLin (residual f s₀ s)) := by
  have hpl := (isPLOn_iff).mp (merit_isPLOn f s₀ Set.univ Set.univ_nonempty (fun s _ ↦ hf s))
  exact (TauCeti.isPolyakLojasiewicz_iff).mpr
    ⟨hμ, fun s ↦ ⟨isMinOn_merit_trueTrajectory f s₀ Set.univ (Set.mem_univ s),
      by linarith [(hpl.2 s (Set.mem_univ s)).2]⟩⟩

end MeritPL

/-! ### Section 2: Block-Diagonal Matrices, Lemma 1, and Remarks 1--3 -/

section BlockDiag

variable {T D : ℕ}

private lemma prodBlock_mul {α β γ m n p : Type*} [Fintype β] [Fintype n]
    (A : Matrix (α × m) (β × n) ℝ) (B : Matrix (β × n) (γ × p) ℝ) (i : α) (k : γ) :
    Matrix.prodBlock (A * B) i k = ∑ j : β, Matrix.prodBlock A i j * Matrix.prodBlock B j k := by
  ext a c
  simp only [Matrix.prodBlock_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Block-diagonal matrix placing `M t : Matrix (Fin D) (Fin D) ℝ` in the `(t, t)` diagonal
block and `0` off the block diagonal. -/
def blockDiagMatrix (M : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

/-- Definitional expansion of `Papers.arxiv_2508_16817.blockDiagMatrix`. -/
theorem blockDiagMatrix_def (M : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    blockDiagMatrix M = Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem blockDiagMatrix_apply (M : Fin T → Matrix (Fin D) (Fin D) ℝ) (p q : Fin T × Fin D) :
    blockDiagMatrix M p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem prodBlock_blockDiagMatrix (M : Fin T → Matrix (Fin D) (Fin D) ℝ) (i j : Fin T) :
    Matrix.prodBlock (blockDiagMatrix M) i j = if i = j then M i else 0 := by
  ext a b; by_cases hij : i = j <;> simp [Matrix.prodBlock_apply, hij]

@[simp, grind =]
theorem blockDiagMatrix_one :
    blockDiagMatrix (fun _ : Fin T ↦ (1 : Matrix (Fin D) (Fin D) ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Block-diagonal matrix multiplication acts blockwise. -/
theorem blockDiagMatrix_mul (M N : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    blockDiagMatrix M * blockDiagMatrix N = blockDiagMatrix (fun t ↦ M t * N t) := by
  rw [Matrix.prodBlock_ext_iff]; intro i j; rw [prodBlock_mul, prodBlock_blockDiagMatrix]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, prodBlock_blockDiagMatrix]
    rw [Finset.sum_eq_single i] <;> simp +contextual
  · simp only [hij, ↓reduceIte, prodBlock_blockDiagMatrix]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]

@[simp, grind =]
theorem blockDiagMatrix_transpose (M : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    (blockDiagMatrix M)ᵀ = blockDiagMatrix (fun t ↦ (M t)ᵀ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, Ne.symm]

/-- `blockDiagMatrix M` is invertible whenever every diagonal block `M t` is invertible. -/
theorem isUnit_blockDiagMatrix {M : Fin T → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ t : Fin T, IsUnit (M t)) : IsUnit (blockDiagMatrix M) := by
  refine ⟨⟨blockDiagMatrix M, blockDiagMatrix (fun t ↦ (M t)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [blockDiagMatrix_mul]
    simp_rw [fun t ↦ Matrix.mul_nonsing_inv (M t) ((M t).isUnit_iff_isUnit_det.mp (hM t)),
      blockDiagMatrix_one]
  · rw [blockDiagMatrix_mul]
    simp_rw [fun t ↦ Matrix.nonsing_inv_mul (M t) ((M t).isUnit_iff_isUnit_det.mp (hM t)),
      blockDiagMatrix_one]

/-- Inverse of an invertible `blockDiagMatrix M` is `blockDiagMatrix (fun t ↦ (M t)⁻¹)`. -/
theorem blockDiagMatrix_inv {M : Fin T → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ t : Fin T, IsUnit (M t)) :
    (blockDiagMatrix M)⁻¹ = blockDiagMatrix (fun t ↦ (M t)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [blockDiagMatrix_mul]
    simp_rw [fun t ↦ Matrix.mul_nonsing_inv (M t) ((M t).isUnit_iff_isUnit_det.mp (hM t)),
      blockDiagMatrix_one]

/-- `blockDiagMatrix M` is positive definite whenever every diagonal block `M t` is positive
definite. -/
theorem posDef_blockDiagMatrix {M : Fin T → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ t : Fin T, (M t).PosDef) : (blockDiagMatrix M).PosDef := by
  have hHerm : (blockDiagMatrix M).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, blockDiagMatrix_transpose]
    congr 1; funext t; exact (Matrix.isHermitian_iff_isSymm.mp (hM t).isHermitian).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (blockDiagMatrix M) *ᵥ x =
      ∑ t : Fin T, (fun d ↦ x (t, d)) ⬝ᵥ (M t) *ᵥ (fun d ↦ x (t, d)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1; rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'; exact Finset.sum_eq_zero fun d' _ ↦ by simp [Ne.symm ht']
    · exact fun ht ↦ absurd (Finset.mem_univ t) ht
  obtain ⟨⟨t₀, d₀⟩, hx₀⟩ := Function.ne_iff.mp hx
  have hpos_t₀ : 0 < (fun d ↦ x (t₀, d)) ⬝ᵥ (M t₀) *ᵥ (fun d ↦ x (t₀, d)) := by
    simpa only [star_trivial] using (hM t₀).dotProduct_mulVec_pos (fun h0 ↦ hx₀ (congrFun h0 d₀))
  exact hquad ▸ Finset.sum_pos' (fun t _ ↦ by
      simpa only [star_trivial] using (hM t).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨t₀, Finset.mem_univ t₀, hpos_t₀⟩

/-- Uniform spectral operator norm bound for a block-diagonal matrix. -/
theorem l2_opNorm_blockDiagMatrix_le {M : Fin T → Matrix (Fin D) (Fin D) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ t : Fin T, ‖M t‖ ≤ C) : ‖blockDiagMatrix M‖ ≤ C := by
  have hbd := Matrix.l2_opNorm_le_sqrt_mul_of_prodBlock_support (blockDiagMatrix M)
    (fun i ↦ {i}) (fun j ↦ {j})
    (fun i j hne ↦ by rw [prodBlock_blockDiagMatrix] at hne; by_cases hij : i = j <;> simp_all)
    (fun _ ↦ by simp) (fun _ ↦ by simp) zero_le_one zero_le_one hC
    fun i j ↦ by rw [prodBlock_blockDiagMatrix]; by_cases hij : i = j <;> simp [hij, hC, hM]
  simpa using hbd

private lemma chainProd_conj {P J : Fin T → Matrix (Fin D) (Fin D) ℝ}
    (hP : ∀ t : Fin T, IsUnit (P t)) {t k : ℕ} (hk : k ≤ t) (ht : t < T) :
    chainProd (fun i : Fin T ↦
        if hi : 0 < i.val then P i * J i * (P ⟨i.val - 1, by omega⟩)⁻¹ else 0) t k =
      P ⟨t, ht⟩ * chainProd J t k * (P ⟨t - k, by omega⟩)⁻¹ := by
  induction k generalizing t with
  | zero =>
    rw [chainProd_zero, chainProd_zero, Matrix.mul_one,
      show (⟨t - 0, by omega⟩ : Fin T) = ⟨t, ht⟩ from Fin.ext (Nat.sub_zero t)]
    exact (Matrix.mul_nonsing_inv _ ((P ⟨t, ht⟩).isUnit_iff_isUnit_det.mp (hP ⟨t, ht⟩))).symm
  | succ k ih =>
    have ht1 : t - 1 < T := by omega
    rw [chainProd_succ, chainProd_succ, dite_eq_left_of_eq_true (eq_true ht),
      dite_eq_left_of_eq_true (eq_true ht), dite_eq_left (by omega : 0 < t), ih (by omega) ht1]
    have hinv : (P ⟨t - 1, ht1⟩)⁻¹ * P ⟨t - 1, ht1⟩ = 1 :=
      Matrix.nonsing_inv_mul _ ((P ⟨t - 1, ht1⟩).isUnit_iff_isUnit_det.mp (hP ⟨t - 1, ht1⟩))
    rw [show (⟨t - 1 - k, by omega⟩ : Fin T) = ⟨t - (k + 1), by omega⟩ from
      Fin.ext (by dsimp; omega)]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (P ⟨t - 1, ht1⟩)⁻¹, hinv, Matrix.one_mul]

private lemma blockDiagMatrix_conj_jacMatrix_inv {P J : Fin T → Matrix (Fin D) (Fin D) ℝ}
    (hP : ∀ t : Fin T, IsUnit (P t)) :
    let J_P : Fin T → Matrix (Fin D) (Fin D) ℝ := fun i ↦
      if hi : 0 < i.val then P i * J i * (P ⟨i.val - 1, by omega⟩)⁻¹ else 0
    (jacMatrix J_P)⁻¹ = blockDiagMatrix P * (jacMatrix J)⁻¹ * (blockDiagMatrix P)⁻¹ := by
  intro J_P
  have hsub : blockDiagMatrix P * subdiagMatrix J * (blockDiagMatrix P)⁻¹ = subdiagMatrix J_P := by
    rw [blockDiagMatrix_inv hP, Matrix.prodBlock_ext_iff]; intro i j
    rw [prodBlock_mul (blockDiagMatrix P * subdiagMatrix J)]
    simp_rw [prodBlock_mul (blockDiagMatrix P) (subdiagMatrix J), prodBlock_blockDiagMatrix,
      prodBlock_subdiagMatrix]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, J_P]
        by_cases hji : j.val + 1 = i.val
        · have hj : (⟨i.val - 1, by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
          simp [hji, show 0 < i.val by omega, hj]
        · simp [hji]
      · intro k _ hk; simp [Ne.symm hk]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · intro k _ hk; simp [hk]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hdetP : IsUnit (blockDiagMatrix P).det :=
    (blockDiagMatrix P).isUnit_iff_isUnit_det.mp (isUnit_blockDiagMatrix hP)
  have hdetJ : IsUnit (jacMatrix J).det :=
    (jacMatrix J).isUnit_iff_isUnit_det.mp (isUnit_jacMatrix J)
  have hconj : blockDiagMatrix P * jacMatrix J * (blockDiagMatrix P)⁻¹ = jacMatrix J_P := by
    rw [jacMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hdetP, hsub, ← jacMatrix_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [← hconj]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockDiagMatrix P)⁻¹ (blockDiagMatrix P),
    Matrix.nonsing_inv_mul _ hdetP, Matrix.one_mul, ← Matrix.mul_assoc (jacMatrix J),
    Matrix.mul_nonsing_inv _ hdetJ, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdetP]

end BlockDiag

section LemmaOneAndRemarks

variable {T D : ℕ}

/-- **Subdiagonal power spectral norm bound**: if `0 ≤ M` and every length-`k` Jacobian product
`chainProd J t k` (`k ≤ t < T`) has Euclidean spectral norm at most `M`, then
`‖(subdiagMatrix J) ^ k‖ ≤ M`. -/
theorem l2_opNorm_subdiagMatrix_pow_le (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hchain : ∀ t : ℕ, k ≤ t → t < T → ‖chainProd J t k‖ ≤ M) :
    ‖(subdiagMatrix J) ^ k‖ ≤ M := by
  let Srow : Fin T → Finset (Fin T) := fun i ↦
    if h : k ≤ i.val then {⟨i.val - k, by omega⟩} else ∅
  let Scol : Fin T → Finset (Fin T) := fun j ↦
    if h : j.val + k < T then {⟨j.val + k, h⟩} else ∅
  have hbd := Matrix.l2_opNorm_le_sqrt_mul_of_prodBlock_support ((subdiagMatrix J) ^ k) Srow Scol
    (fun i j hne ↦ by
      rw [prodBlock_subdiagMatrix_pow] at hne
      by_cases hij : j.val + k = i.val
      · refine ⟨?_, ?_⟩
        · simp only [Srow, dite_eq_left (by omega : k ≤ i.val), Finset.mem_singleton]
          exact Fin.ext (by dsimp; omega)
        · simp only [Scol, dite_eq_left (by omega : j.val + k < T), Finset.mem_singleton]
          exact Fin.ext (by dsimp; omega)
      · exact absurd (by simp [hij]) hne)
    (fun i ↦ by dsimp [Srow]; split_ifs <;> simp)
    (fun j ↦ by dsimp [Scol]; split_ifs <;> simp) zero_le_one zero_le_one hM
    (fun i j ↦ by
      rw [prodBlock_subdiagMatrix_pow]; by_cases hij : j.val + k = i.val
      · simp only [hij, ↓reduceIte]; exact hchain i.val (by omega) i.isLt
      · simp only [hij, ↓reduceIte, norm_zero]; exact hM)
  simpa using hbd

/-- **Neumann-series inverse Jacobian bound (`L2Operator`)**: if every length-`k` Jacobian chain
product (`k ≤ t < T`) satisfies `‖chainProd J t k‖ ≤ g k`, then
`‖(jacMatrix J)⁻¹‖ ≤ ∑ j ∈ Finset.range T, g j`. -/
theorem l2_opNorm_jacMatrix_inv_le_sum (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (g : ℕ → ℝ) (hchain : ∀ t k : ℕ, k ≤ t → t < T → ‖chainProd J t k‖ ≤ g k) :
    ‖(jacMatrix J)⁻¹‖ ≤ ∑ j ∈ Finset.range T, g j := by
  rw [jacMatrix_inv_eq_sum_pow]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  exact l2_opNorm_subdiagMatrix_pow_le J k
    ((norm_nonneg _).trans (hchain k k le_rfl (Finset.mem_range.mp hk)))
    (fun t hkt ht ↦ hchain t k hkt ht)

private lemma l2_opNorm_blockDiag_conj_jacMatrix_inv_le
    (J P : Fin T → Matrix (Fin D) (Fin D) ℝ) (hP : ∀ t : Fin T, IsUnit (P t)) (g : ℕ → ℝ)
    (hchain : ∀ (t k : ℕ) (ht : t < T), k ≤ t →
      ‖P ⟨t, ht⟩ * chainProd J t k * (P ⟨t - k, by omega⟩)⁻¹‖ ≤ g k) :
    ‖blockDiagMatrix P * (jacMatrix J)⁻¹ * (blockDiagMatrix P)⁻¹‖ ≤ ∑ j ∈ Finset.range T, g j := by
  let J_P : Fin T → Matrix (Fin D) (Fin D) ℝ := fun i ↦
    if hi : 0 < i.val then P i * J i * (P ⟨i.val - 1, by omega⟩)⁻¹ else 0
  rw [← blockDiagMatrix_conj_jacMatrix_inv hP]
  refine l2_opNorm_jacMatrix_inv_le_sum J_P g fun t k hkt ht ↦ ?_
  rw [chainProd_conj hP hkt ht]; exact hchain t k ht hkt

/-- **Conjugated / arbitrary matrix-induced-norm form of the inverse Jacobian bound**: for any
invertible `P : Matrix (Fin D) (Fin D) ℝ` inducing `‖x‖_P := ‖P *ᵥ x‖₂`, if
`‖P * chainProd J t k * P⁻¹‖ ≤ g k` for all `k ≤ t < T`, then the `P`-conjugated inverse Jacobian
has `L2Operator` norm at most `∑ j ∈ Finset.range T, g j`. -/
theorem l2_opNorm_jacMatrix_inv_le_of_conj (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : IsUnit P) (g : ℕ → ℝ)
    (hchain : ∀ t k : ℕ, k ≤ t → t < T → ‖P * chainProd J t k * P⁻¹‖ ≤ g k) :
    ‖blockDiagMatrix (fun _ : Fin T ↦ P) * (jacMatrix J)⁻¹ *
        (blockDiagMatrix (fun _ : Fin T ↦ P))⁻¹‖ ≤ ∑ j ∈ Finset.range T, g j :=
  l2_opNorm_blockDiag_conj_jacMatrix_inv_le J (fun _ ↦ P) (fun _ ↦ hP) g
    fun t k ht hkt ↦ hchain t k hkt ht

private lemma chainProd_norm_le_pow {J : Fin T → Matrix (Fin D) (Fin D) ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hJ : ∀ t : Fin T, 0 < t.val → ‖J t‖ ≤ ρ) {t k : ℕ}
    (hk : k ≤ t) (ht : t < T) : ‖chainProd J t k‖ ≤ ρ ^ k := by
  induction k generalizing t with
  | zero => rw [chainProd_zero, pow_zero]; exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    have ht_pos : 0 < t := by omega
    have hk1 : k ≤ t - 1 := by omega
    have ht1 : t - 1 < T := by omega
    rw [chainProd_succ, dite_eq_left_of_eq_true (eq_true ht), pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hJ ⟨t, ht⟩ ht_pos) (ih hk1 ht1) (norm_nonneg _) hρ)

/-- **Geometric contraction inverse Jacobian bound (`ρ ≠ 1`)**: if `0 ≤ ρ`, `ρ ≠ 1`, and
`‖J t‖ ≤ ρ` for all `0 < t.val`, then `‖(jacMatrix J)⁻¹‖ ≤ (ρ ^ T - 1) / (ρ - 1)`. -/
theorem l2_opNorm_jacMatrix_inv_le_geom (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hne : ρ ≠ 1) (hJ : ∀ t : Fin T, 0 < t.val → ‖J t‖ ≤ ρ) :
    ‖(jacMatrix J)⁻¹‖ ≤ (ρ ^ T - 1) / (ρ - 1) := by
  have hsum := l2_opNorm_jacMatrix_inv_le_sum J (fun k ↦ ρ ^ k)
    (fun t k hkt ht ↦ chainProd_norm_le_pow hρ hJ hkt ht)
  rwa [geom_sum_eq hne T] at hsum

/-- **Unit-rate inverse Jacobian bound (`ρ = 1`)**: if `‖J t‖ ≤ 1` for all `0 < t.val`, then
`‖(jacMatrix J)⁻¹‖ ≤ T`. -/
theorem l2_opNorm_jacMatrix_inv_le_of_eq_one (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hJ : ∀ t : Fin T, 0 < t.val → ‖J t‖ ≤ 1) : ‖(jacMatrix J)⁻¹‖ ≤ (T : ℝ) := by
  have hsum := l2_opNorm_jacMatrix_inv_le_sum J (fun _ ↦ (1 : ℝ))
    (fun t k hkt ht ↦ by simpa only [one_pow] using chainProd_norm_le_pow zero_le_one hJ hkt ht)
  simpa using hsum

private lemma posSemidef_one_sub_transpose_mul_self_iff_l2_opNorm_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Matrix.PosSemidef (r ^ 2 • (1 : Matrix ι ι ℝ) - Bᵀ * B) ↔ ‖B‖ ≤ r := by
  rw [← Matrix.le_iff]
  have hBB_herm : (Bᵀ * B).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  have hr1_herm : (r ^ 2 • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hBB_herm hr1_herm]
  have h1x : ∀ x : EuclideanSpace ℝ ι, ⟪x, (1 : Matrix ι ι ℝ).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 :=
    fun x ↦ by
      have hid : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by apply WithLp.ofLp_injective 2; simp
      rw [hid, real_inner_self_eq_norm_sq]
  refine ⟨fun h ↦ Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le hr fun x ↦ ?_, fun hB x ↦ ?_⟩
  · have hx := h x
    rw [Matrix.inner_transpose_mul_self_toEuclideanLin, map_smul, LinearMap.smul_apply,
      inner_smul_right, h1x, ← mul_pow] at hx
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr (norm_nonneg x)) hx
  · rw [Matrix.inner_transpose_mul_self_toEuclideanLin, map_smul, LinearMap.smul_apply,
      inner_smul_right, h1x, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.norm_toEuclideanLin_le B x).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg x))) 2

/-- **Time-varying metric LMI--spectral-norm equivalence**: for positive-definite `M₀, M₁` and
`0 ≤ r`, `(r ^ 2 • M₀ - Aᵀ * M₁ * A).PosSemidef ↔ ‖CFC.sqrt M₁ * A * (CFC.sqrt M₀)⁻¹‖ ≤ r`. -/
theorem posSemidef_sub_transpose_mul_iff_l2_opNorm_sqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M₁ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (hM₁ : M₁.PosDef) (A : Matrix ι ι ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    Matrix.PosSemidef (r ^ 2 • M₀ - Aᵀ * M₁ * A) ↔
      ‖CFC.sqrt M₁ * A * (CFC.sqrt M₀)⁻¹‖ ≤ r := by
  set S₀ : Matrix ι ι ℝ := CFC.sqrt M₀; set S₁ : Matrix ι ι ℝ := CFC.sqrt M₁
  have hS₀_sym : S₀ᵀ = S₀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M₀)).isHermitian.eq
  have hS₁_sym : S₁ᵀ = S₁ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M₁)).isHermitian.eq
  have hS₀_sq : S₀ * S₀ = M₀ := CFC.sqrt_mul_sqrt_self M₀ hM₀.posSemidef.nonneg
  have hS₁_sq : S₁ * S₁ = M₁ := CFC.sqrt_mul_sqrt_self M₁ hM₁.posSemidef.nonneg
  have hS₀_det : IsUnit S₀.det :=
    S₀.isUnit_iff_isUnit_det.mp (hM₀.isStrictlyPositive.isUnit_cfcSqrt M₀)
  have hS₀_inv_mul : S₀⁻¹ * S₀ = 1 := Matrix.nonsing_inv_mul S₀ hS₀_det
  have hS₀_mul_inv : S₀ * S₀⁻¹ = 1 := Matrix.mul_nonsing_inv S₀ hS₀_det
  set B : Matrix ι ι ℝ := S₁ * A * S₀⁻¹
  have hcongr_eq : S₀⁻¹ * (r ^ 2 • M₀ - Aᵀ * M₁ * A) * S₀⁻¹ = r ^ 2 • 1 - Bᵀ * B := by
    have hB_gram : Bᵀ * B = S₀⁻¹ * (Aᵀ * M₁ * A) * S₀⁻¹ := by
      dsimp [B]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS₀_sym,
        hS₁_sym]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S₁ S₁, hS₁_sq]
    have hM₀_id : S₀⁻¹ * (r ^ 2 • M₀) * S₀⁻¹ = r ^ 2 • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc S₀⁻¹ * M₀ * S₀⁻¹ = S₀⁻¹ * (S₀ * S₀) * S₀⁻¹ := by rw [hS₀_sq]
        _ = (S₀⁻¹ * S₀) * (S₀ * S₀⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS₀_inv_mul, hS₀_mul_inv, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, hM₀_id, hB_gram]
  have hpsd_iff : Matrix.PosSemidef (r ^ 2 • M₀ - Aᵀ * M₁ * A) ↔
      Matrix.PosSemidef (r ^ 2 • 1 - Bᵀ * B) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := h.conjTranspose_mul_mul_same S₀⁻¹
      have hconj : (S₀⁻¹)ᴴ = S₀⁻¹ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hS₀_sym]
      rwa [hconj, hcongr_eq] at h'
    · have h' := h.conjTranspose_mul_mul_same S₀
      have hconj : S₀ᴴ = S₀ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS₀_sym]
      have hback : S₀ * (r ^ 2 • 1 - Bᵀ * B) * S₀ = r ^ 2 • M₀ - Aᵀ * M₁ * A := by
        rw [← hcongr_eq]
        calc S₀ * (S₀⁻¹ * (r ^ 2 • M₀ - Aᵀ * M₁ * A) * S₀⁻¹) * S₀
            = (S₀ * S₀⁻¹) * (r ^ 2 • M₀ - Aᵀ * M₁ * A) * (S₀⁻¹ * S₀) := by
                simp only [Matrix.mul_assoc]
          _ = r ^ 2 • M₀ - Aᵀ * M₁ * A := by
                rw [hS₀_mul_inv, hS₀_inv_mul, Matrix.one_mul, Matrix.mul_one]
      rwa [hconj, hback] at h'
  exact hpsd_iff.trans (posSemidef_one_sub_transpose_mul_self_iff_l2_opNorm_le B hr)

/-- Metric condition-number identity: for `M : Fin T → Matrix (Fin D) (Fin D) ℝ` positive definite,
`‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ * ‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ =
  Real.sqrt (blockDiagMatrix M).l2CondNumber`. -/
theorem l2_opNorm_sqrt_inv_mul_sqrt_eq_sqrt_l2CondNumber
    (M : Fin T → Matrix (Fin D) (Fin D) ℝ) (hM : ∀ t : Fin T, (M t).PosDef) :
    ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
        ‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ =
      Real.sqrt (blockDiagMatrix M).l2CondNumber := by
  let S : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦ CFC.sqrt (M t)
  have hS_sym : ∀ t : Fin T, (S t)ᵀ = S t := fun t ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (M t))).isHermitian.eq
  have hS_sq : ∀ t : Fin T, S t * S t = M t := fun t ↦
    CFC.sqrt_mul_sqrt_self (M t) (hM t).posSemidef.nonneg
  have hgram : (blockDiagMatrix S)ᵀ * blockDiagMatrix S = blockDiagMatrix M := by
    rw [blockDiagMatrix_transpose, blockDiagMatrix_mul]
    congr 1; funext t; rw [hS_sym t, hS_sq t]
  have hgram_inv : (blockDiagMatrix (fun t ↦ (S t)⁻¹))ᵀ *
      blockDiagMatrix (fun t ↦ (S t)⁻¹) = (blockDiagMatrix M)⁻¹ := by
    rw [blockDiagMatrix_transpose, blockDiagMatrix_mul,
      blockDiagMatrix_inv (fun t ↦ (hM t).isUnit)]
    congr 1; funext t
    rw [Matrix.transpose_nonsing_inv, hS_sym t, ← hS_sq t, Matrix.mul_inv_rev]
  have hsq1 : ‖blockDiagMatrix S‖ ^ 2 = ‖blockDiagMatrix M‖ := by
    rw [← Matrix.l2_opNorm_transpose_mul_self, hgram]
  have hsq2 : ‖blockDiagMatrix (fun t ↦ (S t)⁻¹)‖ ^ 2 = ‖(blockDiagMatrix M)⁻¹‖ := by
    rw [← Matrix.l2_opNorm_transpose_mul_self, hgram_inv]
  rw [Matrix.l2CondNumber_def, mul_comm ‖blockDiagMatrix M‖, ← hsq1, ← hsq2, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

private lemma l2_opNorm_jacMatrix_inv_le_of_blockDiag
    (J S : Fin T → Matrix (Fin D) (Fin D) ℝ) (hS : ∀ t : Fin T, IsUnit (S t)) (g : ℕ → ℝ)
    (hchain : ∀ (t k : ℕ) (ht : t < T), k ≤ t →
      ‖S ⟨t, ht⟩ * chainProd J t k * (S ⟨t - k, by omega⟩)⁻¹‖ ≤ g k) :
    ‖(jacMatrix J)⁻¹‖ ≤
      ‖blockDiagMatrix (fun t ↦ (S t)⁻¹)‖ * ‖blockDiagMatrix S‖ * ∑ j ∈ Finset.range T, g j := by
  have hinv_mul : (blockDiagMatrix S)⁻¹ * blockDiagMatrix S = 1 :=
    Matrix.nonsing_inv_mul _
      ((blockDiagMatrix S).isUnit_iff_isUnit_det.mp (isUnit_blockDiagMatrix hS))
  let M_conj : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ :=
    blockDiagMatrix S * (jacMatrix J)⁻¹ * (blockDiagMatrix S)⁻¹
  have hJ_inv : (jacMatrix J)⁻¹ = (blockDiagMatrix S)⁻¹ * M_conj * blockDiagMatrix S := by
    calc (jacMatrix J)⁻¹ = 1 * (jacMatrix J)⁻¹ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((blockDiagMatrix S)⁻¹ * blockDiagMatrix S) * (jacMatrix J)⁻¹ *
            ((blockDiagMatrix S)⁻¹ * blockDiagMatrix S) := by rw [hinv_mul]
      _ = (blockDiagMatrix S)⁻¹ * M_conj * blockDiagMatrix S := by
            dsimp [M_conj]; simp only [Matrix.mul_assoc]
  have hconj : ‖M_conj‖ ≤ ∑ j ∈ Finset.range T, g j :=
    l2_opNorm_blockDiag_conj_jacMatrix_inv_le J S hS g hchain
  rw [hJ_inv, ← blockDiagMatrix_inv hS]
  calc ‖(blockDiagMatrix S)⁻¹ * M_conj * blockDiagMatrix S‖
      ≤ ‖(blockDiagMatrix S)⁻¹ * M_conj‖ * ‖blockDiagMatrix S‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(blockDiagMatrix S)⁻¹‖ * ‖M_conj‖) * ‖blockDiagMatrix S‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖(blockDiagMatrix S)⁻¹‖ * ‖blockDiagMatrix S‖ * ‖M_conj‖ := by ring
    _ ≤ ‖(blockDiagMatrix S)⁻¹‖ * ‖blockDiagMatrix S‖ * ∑ j ∈ Finset.range T, g j :=
        mul_le_mul_of_nonneg_left hconj (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **Time-varying positive-definite metric inverse bound**: for positive-definite
metrics `M : Fin T → Matrix (Fin D) (Fin D) ℝ`, if every metric-conjugated chain product
`CFC.sqrt (M t) * chainProd J t k * (CFC.sqrt (M (t - k)))⁻¹` (`k ≤ t < T`) has `L2Operator`
norm at most `g_M k`, then `‖(jacMatrix J)⁻¹‖ ≤ ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ * ∑ j ∈ Finset.range T, g_M j`. -/
theorem l2_opNorm_jacMatrix_inv_le_timeVaryingMetric
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (M : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ t : Fin T, (M t).PosDef) (g_M : ℕ → ℝ)
    (hchain : ∀ (t k : ℕ) (ht : t < T), k ≤ t →
      ‖CFC.sqrt (M ⟨t, ht⟩) * chainProd J t k * (CFC.sqrt (M ⟨t - k, by omega⟩))⁻¹‖ ≤ g_M k) :
    ‖(jacMatrix J)⁻¹‖ ≤
      ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
        ‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ * ∑ j ∈ Finset.range T, g_M j :=
  l2_opNorm_jacMatrix_inv_le_of_blockDiag J (fun t ↦ CFC.sqrt (M t))
    (fun t ↦ (hM t).isStrictlyPositive.isUnit_cfcSqrt (M t)) g_M hchain

private lemma l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_pow
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (M : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ t : Fin T, (M t).PosDef) {r : ℝ} (hr : 0 ≤ r)
    (hlmi : ∀ (i : Fin T) (hi : 0 < i.val),
      Matrix.PosSemidef (r ^ 2 • M ⟨i.val - 1, by omega⟩ - (J i)ᵀ * M i * J i)) :
    ‖(jacMatrix J)⁻¹‖ ≤
      ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
        ‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ * ∑ j ∈ Finset.range T, r ^ j := by
  have hS_unit : ∀ t : Fin T, IsUnit (CFC.sqrt (M t)) := fun t ↦
    (hM t).isStrictlyPositive.isUnit_cfcSqrt (M t)
  let J_M : Fin T → Matrix (Fin D) (Fin D) ℝ := fun i ↦
    if hi : 0 < i.val then CFC.sqrt (M i) * J i * (CFC.sqrt (M ⟨i.val - 1, by omega⟩))⁻¹ else 0
  have hstep : ∀ i : Fin T, 0 < i.val → ‖J_M i‖ ≤ r := fun i hi ↦ by
    dsimp [J_M]; rw [dite_eq_left hi]
    exact (posSemidef_sub_transpose_mul_iff_l2_opNorm_sqrt_le
      (hM ⟨i.val - 1, by omega⟩) (hM i) (J i) hr).mp (hlmi i hi)
  refine l2_opNorm_jacMatrix_inv_le_timeVaryingMetric J M hM (fun k ↦ r ^ k) fun t k ht hkt ↦ ?_
  rw [← chainProd_conj (P := fun t ↦ CFC.sqrt (M t)) (J := J) hS_unit hkt ht]
  exact chainProd_norm_le_pow hr hstep hkt ht

/-- **Geometric contraction specialization in a time-varying SPD metric**: if `0 ≤ r`,
`r ≠ 1`, and `(r ^ 2 • M ⟨i.val - 1, _⟩ - (J i)ᵀ * M i * J i).PosSemidef` for all `0 < i.val`,
then `‖(jacMatrix J)⁻¹‖ ≤ ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ * ((r ^ T - 1) / (r - 1))`. -/
theorem l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_geom
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (M : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ t : Fin T, (M t).PosDef) {r : ℝ} (hr : 0 ≤ r) (hne : r ≠ 1)
    (hlmi : ∀ (i : Fin T) (hi : 0 < i.val),
      Matrix.PosSemidef (r ^ 2 • M ⟨i.val - 1, by omega⟩ - (J i)ᵀ * M i * J i)) :
    ‖(jacMatrix J)⁻¹‖ ≤
      ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
        ‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ * ((r ^ T - 1) / (r - 1)) := by
  have h := l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_pow J M hM hr hlmi
  rwa [geom_sum_eq hne T] at h

/-- **Unit-rate contraction in a time-varying SPD metric**: if
`(M ⟨i.val - 1, _⟩ - (J i)ᵀ * M i * J i).PosSemidef` for all `0 < i.val`, then
`‖(jacMatrix J)⁻¹‖ ≤ ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ * T`. -/
theorem l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_of_eq_one
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (M : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ t : Fin T, (M t).PosDef)
    (hlmi : ∀ (i : Fin T) (hi : 0 < i.val),
      Matrix.PosSemidef (M ⟨i.val - 1, by omega⟩ - (J i)ᵀ * M i * J i)) :
    ‖(jacMatrix J)⁻¹‖ ≤
      ‖blockDiagMatrix (fun t ↦ (CFC.sqrt (M t))⁻¹)‖ *
        ‖blockDiagMatrix (fun t ↦ CFC.sqrt (M t))‖ * (T : ℝ) := by
  have h := l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_pow J M hM zero_le_one
    fun i hi ↦ by simpa only [one_pow, one_smul] using hlmi i hi
  simpa using h

/-- **Burn-in overshoot threshold**: for `1 ≤ a` and `0 < lam`, every time step
`k > (1 / lam) * Real.log a` satisfies `a * Real.exp (-lam * k) < 1`. -/
theorem overshoot_decay_lt_one {a lam k : ℝ} (ha : 1 ≤ a) (hlam : 0 < lam)
    (hk : (1 / lam) * Real.log a < k) : a * Real.exp (-lam * k) < 1 := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hlog : Real.log a < lam * k := by rwa [one_div, inv_mul_lt_iff₀ hlam] at hk
  have hexp : Real.exp (-lam * k) < a⁻¹ := by
    rw [← Real.exp_log ha_pos, ← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by linarith)
  calc a * Real.exp (-lam * k) < a * a⁻¹ := mul_lt_mul_of_pos_left hexp ha_pos
    _ = 1 := mul_inv_cancel₀ ha_pos.ne'

/-- **Inverse Jacobian norm bound under burn-in overshoot**: if `lam ≠ 0` and
`‖chainProd J t k‖ ≤ a * Real.exp (-lam * k)` for all `k ≤ t < T`, then
`‖(jacMatrix J)⁻¹‖ ≤ a * (Real.exp (-lam * T) - 1) / (Real.exp (-lam) - 1)`. -/
theorem l2_opNorm_jacMatrix_inv_le_burnIn (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    {a lam : ℝ} (hlam : lam ≠ 0)
    (hchain : ∀ t k : ℕ, k ≤ t → t < T → ‖chainProd J t k‖ ≤ a * Real.exp (-lam * k)) :
    ‖(jacMatrix J)⁻¹‖ ≤ a * (Real.exp (-lam * T) - 1) / (Real.exp (-lam) - 1) := by
  have hsum := l2_opNorm_jacMatrix_inv_le_sum J (fun k ↦ a * Real.exp (-lam * k)) hchain
  have hne : Real.exp (-lam) ≠ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_injective.ne (neg_ne_zero.mpr hlam)
  have hpow : ∀ j : ℕ, Real.exp (-lam * (j : ℝ)) = (Real.exp (-lam)) ^ j := fun j ↦ by
    rw [mul_comm (-lam) (j : ℝ), Real.exp_nat_mul]
  have heq : (∑ j ∈ Finset.range T, a * Real.exp (-lam * (j : ℝ))) =
      a * (Real.exp (-lam * T) - 1) / (Real.exp (-lam) - 1) := by
    simp_rw [hpow, ← Finset.mul_sum, geom_sum_eq hne T, ← mul_div_assoc']
  exact hsum.trans_eq heq

end LemmaOneAndRemarks

/-! ### General Seminorm and Normed Vector Space Forms of Lemma 1 -/

section GeneralNormedAndSeminorm

private lemma sum_ite_sub_le {T k : ℕ} (f : Fin T → ℝ) (hf : ∀ j : Fin T, 0 ≤ f j) :
    ∑ i : Fin T, (if hi : k ≤ i.val then f ⟨i.val - k, by omega⟩ else 0) ≤ ∑ j : Fin T, f j := by
  let s := Finset.univ.filter (fun i : Fin T ↦ k ≤ i.val)
  let g : Fin T → Fin T := fun i ↦ ⟨i.val - k, by omega⟩
  have hfilt : ∑ i : Fin T, (if hi : k ≤ i.val then f (g i) else 0) = ∑ i ∈ s, f (g i) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : k ≤ i.val <;> simp [hi]
  have hinj : Set.InjOn g ↑s := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp [g] at this; omega)
  rw [hfilt, ← Finset.sum_image (f := f) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hf j

section SeminormOps

variable {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Ordered length-`k` linear-map chain product `J_t ∘ ... ∘ J_{t-k+1}` on a real vector space. -/
def chainLM (J : Fin T → (E →ₗ[ℝ] E)) (t : ℕ) : ℕ → (E →ₗ[ℝ] E)
  | 0 => LinearMap.id
  | k + 1 => (if h : t < T then J ⟨t, h⟩ else 0).comp (chainLM J (t - 1) k)

@[simp, grind =]
theorem chainLM_zero (J : Fin T → (E →ₗ[ℝ] E)) (t : ℕ) : chainLM J t 0 = LinearMap.id := rfl

@[simp, grind =]
theorem chainLM_one (J : Fin T → (E →ₗ[ℝ] E)) (t : ℕ) :
    chainLM J t 1 = if h : t < T then J ⟨t, h⟩ else 0 := rfl

/-- Recursive step equation for `Papers.arxiv_2508_16817.chainLM`. -/
theorem chainLM_succ (J : Fin T → (E →ₗ[ℝ] E)) (t k : ℕ) :
    chainLM J t (k + 1) = (if h : t < T then J ⟨t, h⟩ else 0).comp (chainLM J (t - 1) k) := rfl

/-- Subdiagonal block-shift linear map on `Fin T → E`. -/
def subdiagLM (J : Fin T → (E →ₗ[ℝ] E)) : (Fin T → E) →ₗ[ℝ] (Fin T → E) where
  toFun x i := if hi : 0 < i.val then J i (x ⟨i.val - 1, by omega⟩) else 0
  map_add' _ _ := by ext i; by_cases hi : 0 < i.val <;> simp [hi]
  map_smul' _ _ := by ext i; by_cases hi : 0 < i.val <;> simp [hi]

@[simp, grind =]
theorem subdiagLM_apply (J : Fin T → (E →ₗ[ℝ] E)) (x : Fin T → E) (i : Fin T) :
    subdiagLM J x i = if hi : 0 < i.val then J i (x ⟨i.val - 1, by omega⟩) else 0 := rfl

/-- Block-bidiagonal linear map `LinearMap.id - subdiagLM J` on `Fin T → E`. -/
def jacLM (J : Fin T → (E →ₗ[ℝ] E)) : (Fin T → E) →ₗ[ℝ] (Fin T → E) :=
  LinearMap.id - subdiagLM J

/-- Definitional expansion of `Papers.arxiv_2508_16817.jacLM`. -/
theorem jacLM_def (J : Fin T → (E →ₗ[ℝ] E)) : jacLM J = LinearMap.id - subdiagLM J := rfl

@[simp, grind =]
theorem jacLM_apply (J : Fin T → (E →ₗ[ℝ] E)) (x : Fin T → E) (i : Fin T) :
    jacLM J x i = x i - subdiagLM J x i := rfl

/-- Finite Neumann-series inverse `∑ k ∈ Finset.range T, (subdiagLM J) ^ k` on `Fin T → E`. -/
def jacLMInv (J : Fin T → (E →ₗ[ℝ] E)) : (Fin T → E) →ₗ[ℝ] (Fin T → E) :=
  ∑ k ∈ Finset.range T, (subdiagLM J) ^ k

/-- Definitional expansion of `Papers.arxiv_2508_16817.jacLMInv`. -/
theorem jacLMInv_def (J : Fin T → (E →ₗ[ℝ] E)) :
    jacLMInv J = ∑ k ∈ Finset.range T, (subdiagLM J) ^ k := rfl

/-- Block evaluation of `(subdiagLM J) ^ k` in terms of `chainLM`. -/
theorem pow_subdiagLM_apply (J : Fin T → (E →ₗ[ℝ] E)) (k : ℕ) (x : Fin T → E) (i : Fin T) :
    ((subdiagLM J) ^ k) x i =
      if hk : k ≤ i.val then chainLM J i.val k (x ⟨i.val - k, by omega⟩) else 0 := by
  induction k generalizing i with
  | zero => rw [pow_zero, one_apply_eq_self, dite_eq_left (Nat.zero_le _), chainLM_zero]; rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, subdiagLM_apply]
    by_cases hki : k + 1 ≤ i.val
    · rw [dite_eq_left (by omega : 0 < i.val), dite_eq_left hki, ih ⟨i.val - 1, by omega⟩,
        dite_eq_left (by dsimp; omega : k ≤ (⟨i.val - 1, by omega⟩ : Fin T).val),
        chainLM_succ, dite_eq_left_of_eq_true (eq_true i.isLt), LinearMap.comp_apply]
      have harg : (⟨(⟨i.val - 1, by omega⟩ : Fin T).val - k, by omega⟩ : Fin T) =
          ⟨i.val - (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [harg]
    · rw [dite_eq_right hki]
      by_cases hi : 0 < i.val
      · rw [dite_eq_left hi, ih ⟨i.val - 1, by omega⟩,
          dite_eq_right (by dsimp; omega : ¬ k ≤ (⟨i.val - 1, by omega⟩ : Fin T).val), map_zero]
      · rw [dite_eq_right hi]

/-- Nilpotency of `subdiagLM J`: `(subdiagLM J) ^ T = 0`. -/
theorem pow_subdiagLM_eq_zero (J : Fin T → (E →ₗ[ℝ] E)) : (subdiagLM J) ^ T = 0 := by
  apply LinearMap.ext; intro x; funext i
  rw [pow_subdiagLM_apply, dite_eq_right (not_le_of_gt i.isLt)]; rfl

/-- `jacLMInv J` is the right inverse of `jacLM J`. -/
theorem jacLM_comp_jacLMInv (J : Fin T → (E →ₗ[ℝ] E)) :
    (jacLM J).comp (jacLMInv J) = LinearMap.id := by
  change jacLM J * jacLMInv J = 1
  rw [jacLM_def, jacLMInv_def, show (LinearMap.id : (Fin T → E) →ₗ[ℝ] _) = 1 from rfl,
    sub_mul, one_mul, Finset.mul_sum]; simp_rw [← pow_succ']
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ (subdiagLM J) ^ k) T, pow_zero,
    pow_subdiagLM_eq_zero, sub_zero]

/-- `jacLMInv J` is the left inverse of `jacLM J`. -/
theorem jacLMInv_comp_jacLM (J : Fin T → (E →ₗ[ℝ] E)) :
    (jacLMInv J).comp (jacLM J) = LinearMap.id := by
  change jacLMInv J * jacLM J = 1
  rw [jacLM_def, jacLMInv_def, show (LinearMap.id : (Fin T → E) →ₗ[ℝ] _) = 1 from rfl,
    mul_sub, mul_one, Finset.sum_mul]; simp_rw [← pow_succ]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ (subdiagLM J) ^ k) T, pow_zero,
    pow_subdiagLM_eq_zero, sub_zero]

private lemma seminorm_nonneg_of_chainLM {q : Seminorm ℝ E} {J : Fin T → (E →ₗ[ℝ] E)}
    {g : ℕ → ℝ} (hchain : ∀ t k : ℕ, k ≤ t → t < T → ∀ u : E, q (chainLM J t k u) ≤ g k * q u)
    {u₀ : E} (hu₀ : 0 < q u₀) {k : ℕ} (hk : k < T) : 0 ≤ g k :=
  nonneg_of_mul_nonneg_left ((apply_nonneg q _).trans (hchain k k le_rfl hk u₀)) hu₀

/-- **Block-bidiagonal inverse bound for an arbitrary `Seminorm ℝ E` (`ℓ₁` block seminorm)**:
if `q (chainLM J t k u) ≤ g k * q u` for all `k ≤ t < T` and `u : E`, then
`∑ i, q (jacLMInv J x i) ≤ (∑ j ∈ Finset.range T, g j) * ∑ j, q (x j)`. -/
theorem seminorm_jacLMInv_l1_le_sum (q : Seminorm ℝ E) (J : Fin T → (E →ₗ[ℝ] E))
    (g : ℕ → ℝ) (hchain : ∀ t k : ℕ, k ≤ t → t < T → ∀ u : E, q (chainLM J t k u) ≤ g k * q u)
    (x : Fin T → E) :
    ∑ i : Fin T, q (jacLMInv J x i) ≤ (∑ j ∈ Finset.range T, g j) * ∑ j : Fin T, q (x j) := by
  by_cases hq : ∀ u : E, q u = 0
  · simp [hq]
  push Not at hq; obtain ⟨u₀, hu₀⟩ := hq
  have hu₀_pos : 0 < q u₀ := lt_of_le_of_ne (apply_nonneg q u₀) hu₀.symm
  rw [jacLMInv_def, Finset.sum_mul]
  have hrow : ∀ i : Fin T,
      q ((∑ k ∈ Finset.range T, (subdiagLM J) ^ k) x i) ≤
        ∑ k ∈ Finset.range T, q (((subdiagLM J) ^ k) x i) := fun i ↦ by
    rw [LinearMap.sum_apply, Finset.sum_apply]
    exact Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_; rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range T, ∀ i : Fin T, q (((subdiagLM J) ^ k) x i) ≤
      if hi : k ≤ i.val then g k * q (x ⟨i.val - k, by omega⟩) else 0 := fun k _ i ↦ by
    rw [pow_subdiagLM_apply]
    by_cases hi : k ≤ i.val
    · rw [dite_eq_left hi, dite_eq_left hi]; exact hchain i.val k hi i.isLt _
    · rw [dite_eq_right hi, dite_eq_right hi, map_zero]
  refine Finset.sum_le_sum fun k hk ↦ (Finset.sum_le_sum fun i _ ↦ hterm k hk i).trans ?_
  rw [Finset.mul_sum]
  exact sum_ite_sub_le (fun j ↦ g k * q (x j)) fun j ↦
    mul_nonneg (seminorm_nonneg_of_chainLM hchain hu₀_pos (Finset.mem_range.mp hk))
      (apply_nonneg q (x j))

/-- **Block-bidiagonal inverse bound for an arbitrary `Seminorm ℝ E` (`ℓ₂` block seminorm)**:
if `q (chainLM J t k u) ≤ g k * q u` for all `k ≤ t < T` and `u : E`, then
`√(∑ i, q (jacLMInv J x i) ^ 2) ≤ (∑ j ∈ Finset.range T, g j) * √(∑ j, q (x j) ^ 2)`. -/
theorem seminorm_jacLMInv_l2_le_sum (q : Seminorm ℝ E) (J : Fin T → (E →ₗ[ℝ] E))
    (g : ℕ → ℝ) (hchain : ∀ t k : ℕ, k ≤ t → t < T → ∀ u : E, q (chainLM J t k u) ≤ g k * q u)
    (x : Fin T → E) :
    Real.sqrt (∑ i : Fin T, q (jacLMInv J x i) ^ 2) ≤
      (∑ j ∈ Finset.range T, g j) * Real.sqrt (∑ j : Fin T, q (x j) ^ 2) := by
  by_cases hq : ∀ u : E, q u = 0
  · simp [hq]
  push Not at hq; obtain ⟨u₀, hu₀⟩ := hq
  have hu₀_pos : 0 < q u₀ := lt_of_le_of_ne (apply_nonneg q u₀) hu₀.symm
  let v : ℕ → EuclideanSpace ℝ (Fin T) := fun k ↦
    WithLp.toLp 2 fun i : Fin T ↦ q (((subdiagLM J) ^ k) x i)
  have hsqrt_le : Real.sqrt (∑ i : Fin T, q (jacLMInv J x i) ^ 2) ≤
      ‖∑ k ∈ Finset.range T, v k‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (∑ k ∈ Finset.range T, v k)), EuclideanSpace.norm_sq_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
    refine pow_le_pow_left₀ (apply_nonneg q _) ?_ 2
    rw [jacLMInv_def, LinearMap.sum_apply, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
  have hvk : ∀ k ∈ Finset.range T,
      ‖v k‖ ≤ g k * Real.sqrt (∑ j : Fin T, q (x j) ^ 2) := fun k hk ↦ by
    have hk_nn := seminorm_nonneg_of_chainLM hchain hu₀_pos (Finset.mem_range.mp hk)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk_nn (Real.sqrt_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (sum_ite_sub_le (k := k) (fun j ↦ g k ^ 2 * q (x j) ^ 2) fun j ↦ by positivity)
    rw [Real.norm_eq_abs, sq_abs]; change q (((subdiagLM J) ^ k) x i) ^ 2 ≤ _
    rw [pow_subdiagLM_apply]
    by_cases hi : k ≤ i.val
    · rw [dite_eq_left hi, dite_eq_left hi, ← mul_pow]
      exact pow_le_pow_left₀ (apply_nonneg q _) (hchain i.val k hi i.isLt _) 2
    · rw [dite_eq_right hi, dite_eq_right hi, map_zero, zero_pow two_ne_zero]
  calc Real.sqrt (∑ i : Fin T, q (jacLMInv J x i) ^ 2)
      ≤ ‖∑ k ∈ Finset.range T, v k‖ := hsqrt_le
    _ ≤ ∑ k ∈ Finset.range T, ‖v k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range T, g k * Real.sqrt (∑ j : Fin T, q (x j) ^ 2) := Finset.sum_le_sum hvk
    _ = (∑ j ∈ Finset.range T, g j) * Real.sqrt (∑ j : Fin T, q (x j) ^ 2) := by
          rw [← Finset.sum_mul]

end SeminormOps

section NormedSpaceOp

variable {T : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered length-`k` bounded-operator chain product `J_t ∘ ... ∘ J_{t-k+1}` on `E`. -/
noncomputable def chainOp (J : Fin T → (E →L[ℝ] E)) (t : ℕ) : ℕ → (E →L[ℝ] E)
  | 0 => ContinuousLinearMap.id ℝ E
  | k + 1 => (if h : t < T then J ⟨t, h⟩ else 0).comp (chainOp J (t - 1) k)

@[simp, grind =]
theorem chainOp_zero (J : Fin T → (E →L[ℝ] E)) (t : ℕ) :
    chainOp J t 0 = ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =]
theorem chainOp_one (J : Fin T → (E →L[ℝ] E)) (t : ℕ) :
    chainOp J t 1 = if h : t < T then J ⟨t, h⟩ else 0 := rfl

/-- Recursive step equation for `Papers.arxiv_2508_16817.chainOp`. -/
theorem chainOp_succ (J : Fin T → (E →L[ℝ] E)) (t k : ℕ) :
    chainOp J t (k + 1) = (if h : t < T then J ⟨t, h⟩ else 0).comp (chainOp J (t - 1) k) := rfl

private lemma coe_chainOp (J : Fin T → (E →L[ℝ] E)) (t k : ℕ) :
    (chainOp J t k : E →ₗ[ℝ] E) = chainLM (fun s ↦ (J s : E →ₗ[ℝ] E)) t k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [chainOp_succ, chainLM_succ]
    by_cases ht : t < T
    · rw [dite_eq_left ht, dite_eq_left ht]; ext u; simp [ih]
    · rw [dite_eq_right ht, dite_eq_right ht]; simp

/-- Block-bidiagonal bounded linear operator `I - N` on `PiLp 2 (fun _ : Fin T ↦ E)`. -/
noncomputable def jacOp (J : Fin T → (E →L[ℝ] E)) :
    PiLp 2 (fun _ : Fin T ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin T ↦ E) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (jacLM (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp)
      map_add' := fun x y ↦ by ext i; rw [WithLp.ofLp_add, map_add]; rfl
      map_smul' := fun c x ↦ by ext i; rw [WithLp.ofLp_smul, map_smul]; rfl }
    (1 + ∑ i : Fin T, ‖J i‖)
    (fun x ↦ by
      have hsub : (WithLp.toLp 2 (jacLM (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp) :
          PiLp 2 (fun _ : Fin T ↦ E)) =
          x - WithLp.toLp 2 (subdiagLM (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp) := by
        ext i; rw [WithLp.ofLp_sub]; change (jacLM _ x.ofLp) i = _; rw [jacLM_def]; rfl
      have hsd : ‖(WithLp.toLp 2 (subdiagLM (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp) :
          PiLp 2 (fun _ : Fin T ↦ E))‖ ≤ (∑ i : Fin T, ‖J i‖) * ‖x‖ := by
        refine (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg x))).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
          (sum_ite_sub_le (k := 1) (fun j ↦ (∑ l : Fin T, ‖J l‖) ^ 2 * ‖x j‖ ^ 2)
            fun j ↦ by positivity)
        change ‖(if hi : 0 < i.val then J i (x.ofLp ⟨i.val - 1, by omega⟩) else 0)‖ ^ 2 ≤ _
        by_cases hi : 0 < i.val
        · have hi1 : 1 ≤ i.val := hi
          simp only [hi, hi1, ↓reduceDIte, ← mul_pow]
          have hJ := Finset.single_le_sum (fun j _ ↦ norm_nonneg (J j)) (Finset.mem_univ i)
          exact pow_le_pow_left₀ (norm_nonneg _)
            (((J i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))) 2
        · have hi1 : ¬ 1 ≤ i.val := by omega
          simp only [hi, hi1, ↓reduceDIte, norm_zero, zero_pow two_ne_zero, le_refl]
      change ‖(WithLp.toLp 2 (jacLM (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp) :
          PiLp 2 (fun _ : Fin T ↦ E))‖ ≤ _
      rw [hsub]; exact (norm_sub_le _ _).trans (by linarith [add_mul (1 : ℝ) (∑ i, ‖J i‖) ‖x‖]))

@[simp, grind =]
theorem jacOp_apply (J : Fin T → (E →L[ℝ] E)) (x : PiLp 2 (fun _ : Fin T ↦ E)) (i : Fin T) :
    jacOp J x i = x i - if hi : 0 < i.val then J i (x ⟨i.val - 1, by omega⟩) else 0 := rfl

/-- Norm bound on `PiLp 2` for `jacLMInv` lifted from a `Seminorm` chain bound. -/
theorem norm_toLp_jacLMInv_le (J : Fin T → (E →L[ℝ] E)) (g : ℕ → ℝ)
    (hchain : ∀ t k : ℕ, k ≤ t → t < T → ∀ u : E,
      normSeminorm ℝ E (chainLM (fun s ↦ (J s : E →ₗ[ℝ] E)) t k u) ≤
        g k * normSeminorm ℝ E u)
    (x : PiLp 2 (fun _ : Fin T ↦ E)) :
    ‖(WithLp.toLp 2 (jacLMInv (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp) :
      PiLp 2 (fun _ : Fin T ↦ E))‖ ≤ (∑ j ∈ Finset.range T, g j) * ‖x‖ := by
  have hsem := seminorm_jacLMInv_l2_le_sum (normSeminorm ℝ E)
    (fun s ↦ (J s : E →ₗ[ℝ] E)) g hchain x.ofLp
  have hnorm_in : Real.sqrt (∑ j : Fin T, normSeminorm ℝ E (x.ofLp j) ^ 2) = ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), PiLp.norm_sq_eq_of_L2]; rfl
  have hnorm_out :
      ‖(WithLp.toLp 2 (jacLMInv (fun s ↦ (J s : E →ₗ[ℝ] E)) x.ofLp) :
        PiLp 2 (fun _ : Fin T ↦ E))‖ =
        Real.sqrt (∑ i : Fin T,
          normSeminorm ℝ E (jacLMInv (fun s ↦ (J s : E →ₗ[ℝ] E)) x.ofLp i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]; rfl
  rw [hnorm_out]; exact hsem.trans_eq (by rw [hnorm_in])

/-- Bounded linear Neumann-series inverse `(jacOp J)⁻¹` on `PiLp 2 (fun _ : Fin T ↦ E)`. -/
noncomputable def jacOpInv (J : Fin T → (E →L[ℝ] E)) :
    PiLp 2 (fun _ : Fin T ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin T ↦ E) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (jacLMInv (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp)
      map_add' := fun x y ↦ by ext i; rw [WithLp.ofLp_add, map_add]; rfl
      map_smul' := fun c x ↦ by ext i; rw [WithLp.ofLp_smul, map_smul]; rfl }
    (∑ k ∈ Finset.range T, (∑ i : Fin T, ‖J i‖) ^ k)
    (fun x ↦ norm_toLp_jacLMInv_le J (fun k ↦ (∑ i : Fin T, ‖J i‖) ^ k)
      (fun t k hkt ht u ↦ by
        let M : ℝ := ∑ i : Fin T, ‖J i‖
        have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        induction k generalizing t with
        | zero => simp [pow_zero]
        | succ k ih =>
          rw [chainLM_succ, dite_eq_left_of_eq_true (eq_true ht), LinearMap.comp_apply, pow_succ']
          have hJle := Finset.single_le_sum (fun j _ ↦ norm_nonneg (J j)) (Finset.mem_univ ⟨t, ht⟩)
          exact ((J ⟨t, ht⟩).le_opNorm _).trans
            ((mul_le_mul hJle (ih (t - 1) (by omega) (by omega)) (norm_nonneg _) hM_nn).trans_eq
              (by ring))) x)

@[simp, grind =]
theorem jacOpInv_apply (J : Fin T → (E →L[ℝ] E)) (x : PiLp 2 (fun _ : Fin T ↦ E)) :
    (jacOpInv J x).ofLp = jacLMInv (fun t ↦ (J t : E →ₗ[ℝ] E)) x.ofLp := rfl

/-- `jacOpInv J` is the right inverse of `jacOp J`. -/
theorem jacOp_comp_jacOpInv (J : Fin T → (E →L[ℝ] E)) :
    (jacOp J).comp (jacOpInv J) = ContinuousLinearMap.id ℝ _ := by
  ext1 x; apply WithLp.ofLp_injective 2
  change ((jacLM (fun s ↦ (J s : E →ₗ[ℝ] E))).comp
    (jacLMInv (fun s ↦ (J s : E →ₗ[ℝ] E)))) x.ofLp = x.ofLp
  exact DFunLike.congr_fun (jacLM_comp_jacLMInv (fun s ↦ (J s : E →ₗ[ℝ] E))) x.ofLp

/-- `jacOpInv J` is the left inverse of `jacOp J`. -/
theorem jacOpInv_comp_jacOp (J : Fin T → (E →L[ℝ] E)) :
    (jacOpInv J).comp (jacOp J) = ContinuousLinearMap.id ℝ _ := by
  ext1 x; apply WithLp.ofLp_injective 2
  change ((jacLMInv (fun s ↦ (J s : E →ₗ[ℝ] E))).comp
    (jacLM (fun s ↦ (J s : E →ₗ[ℝ] E)))) x.ofLp = x.ofLp
  exact DFunLike.congr_fun (jacLMInv_comp_jacLM (fun s ↦ (J s : E →ₗ[ℝ] E))) x.ofLp

/-- **Block-bidiagonal inverse operator-norm bound for arbitrary normed vector spaces**:
on `PiLp 2 (fun _ : Fin T ↦ E)`, if `∀ t k, k ≤ t → t < T → ‖chainOp J t k‖ ≤ g k`, then
`‖jacOpInv J‖ ≤ ∑ j ∈ Finset.range T, g j`. -/
theorem opNorm_jacOpInv_le_sum (J : Fin T → (E →L[ℝ] E)) (g : ℕ → ℝ)
    (hchain : ∀ t k : ℕ, k ≤ t → t < T → ‖chainOp J t k‖ ≤ g k) :
    ‖jacOpInv J‖ ≤ ∑ j ∈ Finset.range T, g j := by
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range T, g j :=
    Finset.sum_nonneg fun k hk ↦ (norm_nonneg _).trans (hchain k k le_rfl (Finset.mem_range.mp hk))
  refine ContinuousLinearMap.opNorm_le_bound _ hsum_nn fun x ↦ norm_toLp_jacLMInv_le J g ?_ x
  intro t k hkt ht u; rw [← coe_chainOp]
  exact ((chainOp J t k).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hchain t k hkt ht)
    (norm_nonneg u))

end NormedSpaceOp

end GeneralNormedAndSeminorm

/-! ### Section 3: Conditioning Bounds Controlled by Largest Lyapunov Exponent -/

section ConditioningAndLLE

variable {T D : ℕ}

private lemma sum_range_one_add_eq (T : ℕ) :
    2 * ∑ i ∈ Finset.range T, ((i : ℝ) + 1) = (T : ℝ) * ((T : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_prod_sq_eq_sum_prodBlock_sq
    (A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) :
    (∑ p : Fin T × Fin D, ∑ q : Fin T × Fin D, ‖A p q‖ ^ 2) =
      ∑ i : Fin T, ∑ j : Fin T,
        ∑ c : Fin D, ∑ d : Fin D, ‖Matrix.prodBlock A i j c d‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Matrix.prodBlock_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]

private lemma residualJacobian_minSingularValue_eq_inv_l2_opNorm_inv
    (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    0 < (residualJacobian f s).minSingularValue ∧ 0 < ‖(residualJacobian f s)⁻¹‖ ∧
      (residualJacobian f s).minSingularValue = ‖(residualJacobian f s)⁻¹‖⁻¹ := by
  let _ : Nonempty (Fin T × Fin D) := ⟨⟨⟨0, hT⟩, ⟨0, hD⟩⟩⟩
  have hunit := isUnit_residualJacobian f s
  have hpos := minSingularValue_pos_of_isUnit hunit
  have heq := l2_opNorm_inv_eq_inv_minSingularValue hunit
  exact ⟨hpos, by rw [heq]; exact inv_pos.mpr hpos, by rw [heq, inv_inv]⟩

private lemma sqrt_meritPLConst_ge_of_forall_inv_le
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) (hS : S.Nonempty)
    {U : ℝ} (hU : 0 < U) (hub : ∀ s ∈ S, ‖(residualJacobian f s)⁻¹‖ ≤ U) :
    0 < meritPLConst f S ∧ U⁻¹ ≤ Real.sqrt (meritPLConst f S) := by
  have hS_ne : { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S }.Nonempty :=
    let ⟨s₀, hs₀⟩ := hS; ⟨_, s₀, hs₀, rfl⟩
  have hinv_pos : 0 < U⁻¹ := inv_pos.mpr hU
  have hlb_sq : (U⁻¹) ^ 2 ≤ meritPLConst f S := by
    rw [meritPLConst_def]
    refine le_csInf hS_ne ?_; rintro _ ⟨s, hs, rfl⟩
    obtain ⟨_, hnorm_pos, heq⟩ := residualJacobian_minSingularValue_eq_inv_l2_opNorm_inv hT hD f s
    exact pow_le_pow_left₀ hinv_pos.le (heq ▸ inv_anti₀ hnorm_pos (hub s hs)) 2
  exact ⟨(sq_pos_of_pos hinv_pos).trans_le hlb_sq,
    (Real.sqrt_sq hinv_pos.le).symm.trans_le (Real.sqrt_le_sqrt hlb_sq)⟩

private lemma sqrt_meritPLConst_le_of_exists_minSingularValue_le
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∃ s ∈ S, (residualJacobian f s).minSingularValue ≤ c) :
    Real.sqrt (meritPLConst f S) ≤ c := by
  obtain ⟨s₀, hs₀, hs₀_le⟩ := hbound
  have hS_bdd : BddBelow { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S } :=
    ⟨0, by rintro _ ⟨s, -, rfl⟩; positivity⟩
  have hle : meritPLConst f S ≤ c ^ 2 := by
    rw [meritPLConst_def]
    exact (csInf_le hS_bdd ⟨s₀, hs₀, rfl⟩).trans
      (pow_le_pow_left₀ (Matrix.minSingularValue_nonneg _) hs₀_le 2)
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hc)

private lemma sqrt_meritPLConst_le_one_of_nonempty
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) (hS : S.Nonempty) :
    Real.sqrt (meritPLConst f S) ≤ 1 := by
  obtain ⟨s₀, hs₀⟩ := hS
  refine sqrt_meritPLConst_le_of_exists_minSingularValue_le f S zero_le_one ⟨s₀, hs₀, ?_⟩
  rw [residualJacobian_def]; exact minSingularValue_jacMatrix_le_one _

private lemma geom_sum_ge_one (T : ℕ) (hT : 0 < T) {ρ : ℝ} (hρ : 0 ≤ ρ) (hne : ρ ≠ 1) :
    1 ≤ (ρ ^ T - 1) / (ρ - 1) := by
  rw [← geom_sum_eq hne T]
  simpa only [pow_zero] using Finset.single_le_sum (f := fun j ↦ ρ ^ j)
    (fun j _ ↦ pow_nonneg hρ j) (Finset.mem_range.mpr hT)

/-- **Two-sided LLE control of the merit PL constant (`lam ≠ 0`)**: under `0 < T`, `0 < D`,
nonempty `S`, `lam ≠ 0`, and `HasLLERegularityOn f S a b lam`, `0 < meritPLConst f S` and
`(1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ≤ Real.sqrt (meritPLConst f S) ≤
  min ((1 / b) * (1 / Real.exp (lam * (T - 1)))) 1`. -/
theorem sqrt_meritPLConst_bounds_of_lleRegularity
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) (hS : S.Nonempty)
    {a b lam : ℝ} (hlam : lam ≠ 0) (hlle : HasLLERegularityOn f S a b lam) :
    0 < meritPLConst f S ∧
      (1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ≤
        Real.sqrt (meritPLConst f S) ∧
      Real.sqrt (meritPLConst f S) ≤
        min ((1 / b) * (1 / Real.exp (lam * (T - 1)))) 1 := by
  obtain ⟨ha, hb_pos, _, hreg⟩ := (hasLLERegularityOn_iff).mp hlle
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hexp_ne : Real.exp lam ≠ 1 := by rw [← Real.exp_zero]; exact Real.exp_injective.ne hlam
  set U : ℝ := a * ((Real.exp (lam * T) - 1) / (Real.exp lam - 1))
  have hpow : ∀ j : ℕ, Real.exp (lam * (j : ℝ)) = (Real.exp lam) ^ j := fun j ↦ by
    rw [mul_comm lam (j : ℝ), Real.exp_nat_mul]
  have hgeom_eq : ∑ j ∈ Finset.range T, a * Real.exp (lam * (j : ℝ)) = U := by
    simp_rw [hpow, ← Finset.mul_sum, geom_sum_eq hexp_ne T, ← Real.exp_nat_mul,
      mul_comm (T : ℝ) lam]; rfl
  have hgeom_pos : 0 < (Real.exp (lam * T) - 1) / (Real.exp lam - 1) :=
    hpow T ▸ zero_lt_one.trans_le (geom_sum_ge_one T hT (Real.exp_pos lam).le hexp_ne)
  obtain ⟨hμ_pos, hsqrt_lb⟩ := sqrt_meritPLConst_ge_of_forall_inv_le f S hT hD hS
    (mul_pos ha_pos hgeom_pos) fun s hs ↦ by
    rw [residualJacobian_def]
    exact (l2_opNorm_jacMatrix_inv_le_sum _ (fun k ↦ a * Real.exp (lam * k))
      fun t k hkt ht ↦ (hreg t k hkt ht s hs).2).trans_eq hgeom_eq
  rw [show U⁻¹ = (1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) by
    dsimp [U]; rw [mul_inv, inv_div, one_div]] at hsqrt_lb
  obtain ⟨s₀, hs₀⟩ := hS
  have hub_exp : Real.sqrt (meritPLConst f S) ≤ (1 / b) * (1 / Real.exp (lam * (T - 1))) := by
    refine sqrt_meritPLConst_le_of_exists_minSingularValue_le f S (by positivity) ⟨s₀, hs₀, ?_⟩
    let i_last : Fin T := ⟨T - 1, Nat.sub_lt hT one_pos⟩; let j_zero : Fin T := ⟨0, hT⟩
    have hblk : Matrix.prodBlock (residualJacobian f s₀)⁻¹ i_last j_zero =
        chainProd (fun j ↦ stepJacobian f j (prevState 0 s₀ j)) (T - 1) (T - 1) := by
      rw [residualJacobian_def, prodBlock_jacMatrix_inv]; simp [i_last, j_zero]
    have hlow_inv : b * Real.exp (lam * (T - 1)) ≤ ‖(residualJacobian f s₀)⁻¹‖ := by
      have hreg_last := (hreg (T - 1) (T - 1) le_rfl (Nat.sub_lt hT one_pos) s₀ hs₀).1
      rw [Nat.cast_sub hT, Nat.cast_one] at hreg_last
      rw [← hblk] at hreg_last
      exact hreg_last.trans
        (Matrix.l2_opNorm_prodBlock_le (residualJacobian f s₀)⁻¹ i_last j_zero)
    obtain ⟨_, _, heq⟩ := residualJacobian_minSingularValue_eq_inv_l2_opNorm_inv hT hD f s₀
    rw [heq]
    have hinv := inv_anti₀ (by positivity : 0 < b * Real.exp (lam * ((T : ℝ) - 1))) hlow_inv
    simpa only [mul_inv, one_div] using hinv
  exact ⟨hμ_pos, hsqrt_lb, le_min hub_exp (sqrt_meritPLConst_le_one_of_nonempty f S ⟨s₀, hs₀⟩)⟩

/-- **Two-sided LLE control of the merit PL constant (`lam = 0`)**: under `0 < T`, `0 < D`,
nonempty `S`, and `HasLLERegularityOn f S a b 0`, `0 < meritPLConst f S`,
`1 / (a * T) ≤ Real.sqrt (meritPLConst f S)`, and
`Real.sqrt (meritPLConst f S) ≤ min ((1 / b) * Real.sqrt ((2 * D : ℝ) / (T + 1))) 1`. -/
theorem sqrt_meritPLConst_bounds_of_lleRegularity_zero
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) (hS : S.Nonempty)
    {a b : ℝ} (hlle : HasLLERegularityOn f S a b 0) :
    0 < meritPLConst f S ∧
      1 / (a * T) ≤ Real.sqrt (meritPLConst f S) ∧
      Real.sqrt (meritPLConst f S) ≤
        min ((1 / b) * Real.sqrt ((2 * D : ℝ) / (T + 1))) 1 := by
  obtain ⟨ha, hb_pos, _, hreg⟩ := (hasLLERegularityOn_iff).mp hlle
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  obtain ⟨hμ_pos, hsqrt_lb⟩ := sqrt_meritPLConst_ge_of_forall_inv_le f S hT hD hS
    (mul_pos ha_pos hT_pos) fun s hs ↦ by
    rw [residualJacobian_def]
    have hsum := l2_opNorm_jacMatrix_inv_le_sum _ (fun _ ↦ a) fun t k hkt ht ↦ by
      simpa only [zero_mul, Real.exp_zero, mul_one] using (hreg t k hkt ht s hs).2
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hsum
  rw [← one_div] at hsqrt_lb
  obtain ⟨s₀, hs₀⟩ := hS
  have hub_frob : Real.sqrt (meritPLConst f S) ≤
      (1 / b) * Real.sqrt ((2 * D : ℝ) / (T + 1)) := by
    refine sqrt_meritPLConst_le_of_exists_minSingularValue_le f S (by positivity) ⟨s₀, hs₀, ?_⟩
    set A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ := (residualJacobian f s₀)⁻¹
    have hrank : (A.rank : ℝ) ≤ (T : ℝ) * D := by
      have hr : A.rank ≤ Fintype.card (Fin T × Fin D) := Matrix.rank_le_card_width A
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hr; exact_mod_cast hr
    have hblk_sq : ∀ i j : Fin T, (if j.val ≤ i.val then b ^ 2 else 0) ≤
        ∑ c : Fin D, ∑ d : Fin D, ‖Matrix.prodBlock A i j c d‖ ^ 2 := fun i j ↦ by
      by_cases hij : j.val ≤ i.val
      · rw [ite_eq_left hij]
        have hfrob_ij := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
          (Matrix.prodBlock A i j)).1
        have h0 : 0 ≤ ∑ c : Fin D, ∑ d : Fin D, ‖Matrix.prodBlock A i j c d‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hreg_ij : b ≤ ‖Matrix.prodBlock A i j‖ := by
          dsimp [A]; rw [residualJacobian_def, prodBlock_jacMatrix_inv, ite_eq_left hij]
          simpa only [zero_mul, Real.exp_zero, mul_one] using
            (hreg i.val (i.val - j.val) (Nat.sub_le _ _) i.isLt s₀ hs₀).1
        exact (pow_le_pow_left₀ hb_pos.le hreg_ij 2).trans
          (by simpa only [Real.sq_sqrt h0] using pow_le_pow_left₀ (norm_nonneg _) hfrob_ij 2)
      · rw [ite_eq_right hij]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htri_sum : (∑ i : Fin T, ∑ j : Fin T, (if j.val ≤ i.val then b ^ 2 else 0)) =
        b ^ 2 * ((T : ℝ) * ((T : ℝ) + 1) / 2) := by
      have hinner : ∀ i : Fin T,
          (∑ j : Fin T, (if j.val ≤ i.val then b ^ 2 else 0)) = ((i.val : ℝ) + 1) * b ^ 2 :=
        fun i ↦ by
          have hfilt : (∑ j : Fin T, (if j.val ≤ i.val then b ^ 2 else 0)) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j.val ≤ i.val), b ^ 2 := by
            rw [Finset.sum_filter]
          have heq : Finset.univ.filter (fun j : Fin T ↦ j.val ≤ i.val) = Finset.Iic i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
              Fin.le_def]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, heq, Fin.card_Iic]; push_cast; ring
      simp_rw [hinner, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n ↦ ((n : ℝ) + 1))]
      calc (∑ i ∈ Finset.range T, ((i : ℝ) + 1)) * b ^ 2
          = ((T : ℝ) * ((T : ℝ) + 1) / 2) * b ^ 2 := by rw [← sum_range_one_add_eq T]; ring
        _ = b ^ 2 * ((T : ℝ) * ((T : ℝ) + 1) / 2) := mul_comm _ _
    have hsum_low : b ^ 2 * ((T : ℝ) * ((T : ℝ) + 1) / 2) ≤
        ∑ p : Fin T × Fin D, ∑ q : Fin T × Fin D, ‖A p q‖ ^ 2 := by
      rw [← htri_sum, sum_prod_sq_eq_sum_prodBlock_sq]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hblk_sq i j
    have hsqrt_low : b * Real.sqrt ((T : ℝ) * ((T : ℝ) + 1) / 2) ≤
        Real.sqrt ((T : ℝ) * D) * ‖A‖ := by
      calc b * Real.sqrt ((T : ℝ) * ((T : ℝ) + 1) / 2)
          = Real.sqrt (b ^ 2 * ((T : ℝ) * ((T : ℝ) + 1) / 2)) := by
            rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb_pos.le]
        _ ≤ Real.sqrt (∑ p : Fin T × Fin D, ∑ q : Fin T × Fin D, ‖A p q‖ ^ 2) :=
            Real.sqrt_le_sqrt hsum_low
        _ ≤ Real.sqrt A.rank * ‖A‖ :=
            (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).2
        _ ≤ Real.sqrt ((T : ℝ) * D) * ‖A‖ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank) (norm_nonneg A)
    have hlow_cancelled : b * Real.sqrt (((T : ℝ) + 1) / 2) ≤ Real.sqrt (D : ℝ) * ‖A‖ := by
      rw [mul_div_assoc, Real.sqrt_mul hT_pos.le, Real.sqrt_mul hT_pos.le (D : ℝ)] at hsqrt_low
      nlinarith [Real.sqrt_pos.mpr hT_pos]
    have hlow_norm : b * Real.sqrt (((T : ℝ) + 1) / (2 * D)) ≤ ‖A‖ := by
      rw [show Real.sqrt (((T : ℝ) + 1) / (2 * D)) =
          Real.sqrt (((T : ℝ) + 1) / 2) / Real.sqrt (D : ℝ) by
        rw [← Real.sqrt_div (by positivity), div_div, mul_comm (2 : ℝ) (D : ℝ)],
        mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr hD_pos)]; linarith
    obtain ⟨_, _, heq⟩ := residualJacobian_minSingularValue_eq_inv_l2_opNorm_inv hT hD f s₀
    rw [heq]
    have hinv := inv_anti₀ (by positivity : 0 < b * Real.sqrt (((T : ℝ) + 1) / (2 * D))) hlow_norm
    rwa [show (b * Real.sqrt (((T : ℝ) + 1) / (2 * D)))⁻¹ =
        (1 / b) * Real.sqrt ((2 * D : ℝ) / (T + 1)) by
      rw [mul_inv, one_div, ← Real.sqrt_inv, inv_div]] at hinv
  exact ⟨hμ_pos, hsqrt_lb, le_min hub_frob (sqrt_meritPLConst_le_one_of_nonempty f S ⟨s₀, hs₀⟩)⟩

/-- **Bounded spectral norm PL lower bound**:
if `0 < T`, `0 < D`, `S.Nonempty`, `0 ≤ ρ`, and every step Jacobian on `S` satisfies
`‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ` for `0 < t.val`, then
`(ρ ≠ 1 → (ρ - 1) / (ρ ^ T - 1) ≤ Real.sqrt (meritPLConst f S))` and
`(ρ = 1 → 1 / T ≤ Real.sqrt (meritPLConst f S))`. -/
theorem sqrt_meritPLConst_lower_of_bounded_spectral_norm
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) (hS : S.Nonempty) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → s ∈ S → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ) :
    (ρ ≠ 1 → (ρ - 1) / (ρ ^ T - 1) ≤ Real.sqrt (meritPLConst f S)) ∧
      (ρ = 1 → 1 / (T : ℝ) ≤ Real.sqrt (meritPLConst f S)) := by
  refine ⟨fun hne ↦ ?_, fun heq1 ↦ ?_⟩
  · have hlb := (sqrt_meritPLConst_ge_of_forall_inv_le f S hT hD hS
      (zero_lt_one.trans_le (geom_sum_ge_one T hT hρ hne)) fun s hs ↦ by
        rw [residualJacobian_def]
        exact l2_opNorm_jacMatrix_inv_le_geom _ hρ hne fun t ht ↦ hstep t s ht hs).2
    rwa [inv_div] at hlb
  · subst heq1
    have hlb := (sqrt_meritPLConst_ge_of_forall_inv_le f S hT hD hS (Nat.cast_pos.mpr hT)
      fun s hs ↦ by
        rw [residualJacobian_def]
        exact l2_opNorm_jacMatrix_inv_le_of_eq_one _ fun t ht ↦ hstep t s ht hs).2
    rwa [← one_div] at hlb

/-- `1 / a` scaled corollary of `sqrt_meritPLConst_lower_of_bounded_spectral_norm` for `1 ≤ a`. -/
theorem sqrt_meritPLConst_lower_of_bounded_spectral_norm_div
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) (hS : S.Nonempty) {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 ≤ ρ)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → s ∈ S → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ) :
    (ρ ≠ 1 → (1 / a) * ((ρ - 1) / (ρ ^ T - 1)) ≤ Real.sqrt (meritPLConst f S)) ∧
      (ρ = 1 → 1 / (a * T) ≤ Real.sqrt (meritPLConst f S)) := by
  have hb := sqrt_meritPLConst_lower_of_bounded_spectral_norm f S hT hD hS hρ hstep
  have h1a : 1 / a ≤ 1 := div_le_one_of_le₀ ha (zero_lt_one.trans_le ha).le
  refine ⟨fun hne ↦ ?_, fun heq1 ↦ ?_⟩
  · have hpos : 0 ≤ (ρ - 1) / (ρ ^ T - 1) := by
      rw [← inv_div]; exact inv_nonneg.mpr (zero_le_one.trans (geom_sum_ge_one T hT hρ hne))
    exact (mul_le_of_le_one_left hpos h1a).trans (hb.1 hne)
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    rw [show 1 / (a * T) = (1 / a) * (1 / (T : ℝ)) by ring]
    exact (mul_le_of_le_one_left (by positivity) h1a).trans (hb.2 heq1)

/-- **Maximum singular value lower bound**: for nonempty horizon and state dimension
(`0 < T`, `0 < D`), `1 ≤ ‖residualJacobian f s‖`. -/
theorem l2_opNorm_residualJacobian_ge_one (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) : 1 ≤ ‖residualJacobian f s‖ := by
  let i₀ : Fin T := ⟨0, hT⟩; let d₀ : Fin D := ⟨0, hD⟩
  have hentry : (residualJacobian f s) (i₀, d₀) (i₀, d₀) = 1 := by
    change Matrix.prodBlock (residualJacobian f s) i₀ i₀ d₀ d₀ = 1
    rw [residualJacobian_def, prodBlock_jacMatrix]; simp [i₀]
  simpa only [hentry, norm_one] using
    Matrix.norm_apply_le_l2_opNorm (residualJacobian f s) (i₀, d₀) (i₀, d₀)

/-- **Maximum singular value upper bound**: if `0 ≤ ρ` and
`‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ` for all `0 < t.val`, then
`‖residualJacobian f s‖ ≤ 1 + ρ`. -/
theorem l2_opNorm_residualJacobian_le_one_add
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ t : Fin T, 0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ) :
    ‖residualJacobian f s‖ ≤ 1 + ρ := by
  let J_s : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦ stepJacobian f t (prevState 0 s t)
  have hsub : ‖subdiagMatrix J_s‖ ≤ ρ := by
    rw [← pow_one (subdiagMatrix J_s)]
    refine l2_opNorm_subdiagMatrix_pow_le J_s 1 hρ fun t ht1 htT ↦ ?_
    rw [chainProd_one, dite_eq_left_of_eq_true (eq_true htT)]; exact hstep ⟨t, htT⟩ ht1
  calc ‖residualJacobian f s‖
      = ‖(1 : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) - subdiagMatrix J_s‖ := by
        rw [residualJacobian_def, jacMatrix_def]
    _ ≤ ‖(1 : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ)‖ + ‖subdiagMatrix J_s‖ := norm_sub_le _ _
    _ ≤ 1 + ρ := add_le_add Matrix.l2_opNorm_one_le hsub

/-- **Condition number bound for `residualJacobian`**: if `0 ≤ ρ` and
`‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ` for all `0 < t.val`, then
`(residualJacobian f s).l2CondNumber ≤ (1 + ρ) * ((ρ ^ T - 1) / (ρ - 1))` when `ρ ≠ 1`, and
`(residualJacobian f s).l2CondNumber ≤ 2 * T` when `ρ = 1`. -/
theorem l2CondNumber_residualJacobian_le
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ t : Fin T, 0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ) :
    (ρ ≠ 1 → (residualJacobian f s).l2CondNumber ≤ (1 + ρ) * ((ρ ^ T - 1) / (ρ - 1))) ∧
      (ρ = 1 → (residualJacobian f s).l2CondNumber ≤ 2 * (T : ℝ)) := by
  have hub_max := l2_opNorm_residualJacobian_le_one_add f s hρ hstep
  refine ⟨fun hne ↦ ?_, fun heq1 ↦ ?_⟩
  · have hub_inv : ‖(residualJacobian f s)⁻¹‖ ≤ (ρ ^ T - 1) / (ρ - 1) := by
      rw [residualJacobian_def]; exact l2_opNorm_jacMatrix_inv_le_geom _ hρ hne hstep
    rw [Matrix.l2CondNumber_def]; exact mul_le_mul hub_max hub_inv (norm_nonneg _) (by positivity)
  · subst heq1
    have hub_inv : ‖(residualJacobian f s)⁻¹‖ ≤ (T : ℝ) := by
      rw [residualJacobian_def]; exact l2_opNorm_jacMatrix_inv_le_of_eq_one _ hstep
    rw [Matrix.l2CondNumber_def]
    calc ‖residualJacobian f s‖ * ‖(residualJacobian f s)⁻¹‖
        ≤ (1 + 1) * (T : ℝ) := mul_le_mul hub_max hub_inv (norm_nonneg _) (by norm_num)
      _ = 2 * (T : ℝ) := by ring

/-- **Condition number bound via `meritPLConst`**: when `0 < T`, `0 < D`, `s ∈ S`,
`0 < meritPLConst f S`, and `‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ` (`0 ≤ ρ`, `0 < t.val`),
`(residualJacobian f s).l2CondNumber ≤ (1 + ρ) / Real.sqrt (meritPLConst f S)`. -/
theorem l2CondNumber_residualJacobian_le_of_meritPLConst
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) {s : EuclideanSpace ℝ (Fin T × Fin D)} (hs : s ∈ S)
    (hμ : 0 < meritPLConst f S) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ t : Fin T, 0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ) :
    (residualJacobian f s).l2CondNumber ≤ (1 + ρ) / Real.sqrt (meritPLConst f S) := by
  have hub_max := l2_opNorm_residualJacobian_le_one_add f s hρ hstep
  have hS_bdd : BddBelow { (residualJacobian f x).minSingularValue ^ 2 | x ∈ S } :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩
  have hsqrt_le : Real.sqrt (meritPLConst f S) ≤ (residualJacobian f s).minSingularValue := by
    calc Real.sqrt (meritPLConst f S)
        ≤ Real.sqrt ((residualJacobian f s).minSingularValue ^ 2) :=
          Real.sqrt_le_sqrt (by rw [meritPLConst_def]; exact csInf_le hS_bdd ⟨s, hs, rfl⟩)
      _ = (residualJacobian f s).minSingularValue := Real.sqrt_sq (Matrix.minSingularValue_nonneg _)
  obtain ⟨_, _, heq⟩ := residualJacobian_minSingularValue_eq_inv_l2_opNorm_inv hT hD f s
  have hinv_le : ‖(residualJacobian f s)⁻¹‖ ≤ (Real.sqrt (meritPLConst f S))⁻¹ := by
    rw [← inv_inv ‖(residualJacobian f s)⁻¹‖, ← heq]
    exact inv_anti₀ (Real.sqrt_pos.mpr hμ) hsqrt_le
  rw [Matrix.l2CondNumber_def, div_eq_mul_inv]
  exact mul_le_mul hub_max hinv_le (norm_nonneg _) (by positivity)

/-- **Local singular-value stability around `trueTrajectory`**: if `0 ≤ L` and
`residualJacobian f` is `L`-Lipschitz, then on every closed ball
`Metric.closedBall (trueTrajectory f s₀) R`,
`|σ_min(J(s)) - σ_min(J(trueTrajectory f s₀))| ≤ L * R`. -/
theorem abs_minSingularValue_residualJacobian_sub_le
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D),
      ‖residualJacobian f s₁ - residualJacobian f s₂‖ ≤ L * ‖s₁ - s₂‖)
    {R : ℝ} {s : EuclideanSpace ℝ (Fin T × Fin D)}
    (hs : s ∈ Metric.closedBall (trueTrajectory f s₀) R) :
    |(residualJacobian f s).minSingularValue -
        (residualJacobian f (trueTrajectory f s₀)).minSingularValue| ≤ L * R := by
  have hdist : ‖s - trueTrajectory f s₀‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  calc |(residualJacobian f s).minSingularValue -
          (residualJacobian f (trueTrajectory f s₀)).minSingularValue|
      ≤ ‖residualJacobian f s - residualJacobian f (trueTrajectory f s₀)‖ :=
        abs_minSingularValue_sub_le_l2_opNorm _ _
    _ ≤ L * ‖s - trueTrajectory f s₀‖ := hlip s (trueTrajectory f s₀)
    _ ≤ L * R := mul_le_mul_of_nonneg_left hdist hL

/-- Existential positive-radius form of `abs_minSingularValue_residualJacobian_sub_le`. -/
theorem exists_pos_closedBall_abs_minSingularValue_residualJacobian_sub_le
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D),
      ‖residualJacobian f s₁ - residualJacobian f s₂‖ ≤ L * ‖s₁ - s₂‖) :
    ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Metric.closedBall (trueTrajectory f s₀) R,
      |(residualJacobian f s).minSingularValue -
          (residualJacobian f (trueTrajectory f s₀)).minSingularValue| ≤ L * R :=
  ⟨1, zero_lt_one, fun _ hs ↦ abs_minSingularValue_residualJacobian_sub_le f s₀ hL hlip hs⟩

end ConditioningAndLLE

/-! ### Section 4: Residual Jacobian Inherits Lipschitzness -/

section LipschitzInheritance

variable {T D : ℕ}

/-- **Residual Jacobian inherits step-Jacobian Lipschitz continuity**: if `0 ≤ L` and
`‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖` for all `0 < t.val`, then
`‖residualJacobian f s - residualJacobian f s'‖ ≤ L * ‖s - s'‖` for all trajectories `s, s'`. -/
theorem lipschitz_residualJacobian_of_lipschitz_stepJacobian
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (s s' : EuclideanSpace ℝ (Fin T × Fin D)) :
    ‖residualJacobian f s - residualJacobian f s'‖ ≤ L * ‖s - s'‖ := by
  let J₁ : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦ stepJacobian f t (prevState 0 s t)
  let J₂ : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦ stepJacobian f t (prevState 0 s' t)
  rw [residualJacobian_def, residualJacobian_def, jacMatrix_sub, ← pow_one (subdiagMatrix _)]
  refine l2_opNorm_subdiagMatrix_pow_le (fun t ↦ J₂ t - J₁ t) 1
    (mul_nonneg hL (norm_nonneg _)) fun t ht1 htT ↦ ?_
  rw [chainProd_one, dite_eq_left_of_eq_true (eq_true htT)]
  let t' : Fin T := ⟨t, htT⟩
  have ht'_pos : 0 < t'.val := ht1
  have hprev_sub : prevState 0 s' t' - prevState 0 s t' =
      blockVec (s' - s) ⟨t - 1, by omega⟩ := by
    rw [prevState_of_pos 0 s' ht'_pos, prevState_of_pos 0 s ht'_pos, blockVec_sub]
  calc ‖J₂ t' - J₁ t'‖
      = ‖stepJacobian f t' (prevState 0 s' t') - stepJacobian f t' (prevState 0 s t')‖ := rfl
    _ ≤ L * ‖prevState 0 s' t' - prevState 0 s t'‖ := hf t' ht'_pos _ _
    _ = L * ‖blockVec (s' - s) ⟨t - 1, by omega⟩‖ := by rw [hprev_sub]
    _ ≤ L * ‖s' - s‖ := mul_le_mul_of_nonneg_left (norm_blockVec_le _ _) hL
    _ = L * ‖s - s'‖ := by rw [norm_sub_rev]

end LipschitzInheritance

end Papers.arxiv_2508_16817

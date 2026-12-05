module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangan Li, Yashar Mehmani, "Preconditioning
   and Reduced-Order Modeling of Navier-Stokes Equations in Complex Porous Microstructures",
   arXiv:2510.22077, https://arxiv.org/abs/2510.22077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22077.ColumnSumReduction
public import Papers.arxiv_2510_22077.GlobalPrecond
public import Papers.arxiv_2510_22077.MonolithicPrecond

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete MAC Stokes Sharpness Witness for the Projection Criterion

Constructs an explicit `4 × 4` symmetric invertible MAC Stokes saddle-point system
`\hat{A} = [[F, Gᵀ], [G, 0]]` (symmetric positive definite `3 × 3` velocity block `F`,
full-row-rank `1 × 3` divergence operator `G`, one primary grid with two unknowns, one contact
interface, one contact face) with exact PLMM operators `(W, Q_full, P, R, \mathcal{C})` showing
that the prose remark in `3_MultiPrecon.tex:379` ("unless `\mathcal{C}` is the identity matrix")
is stronger than necessary:

- `\mathcal{C}(Wᵀ \hat{A} W) ≠ Wᵀ \hat{A} W` and
  `\check{A} = W \mathcal{C}(Wᵀ \hat{A} W) Wᵀ ≠ \hat{A}`,
- yet `\hat{R}\check{A}\hat{P} = \hat{R}\hat{A}\hat{P}` is invertible, and
- both `M_G⁻¹ \hat{A}` and `E_G = I - M_G⁻¹ \hat{A}` are exact projections
  (`(M_G⁻¹ \hat{A})² = M_G⁻¹ \hat{A}`).

This establishes sharpness of `isIdempotent_globalPrecondInv_mul_iff`, whose exact necessary and
sufficient criterion is `\hat{R}\check{A}\hat{P} = \hat{R}\hat{A}\hat{P}`.

## Main declarations

- `exists_saddlePoint_plmm_check_ne_yet_idempotent`

## Source correspondence

- `3_MultiPrecon.tex`:
  - Proposition `prp:project` proof & Remark 1 (lines 364–384):
    `exists_saddlePoint_plmm_check_ne_yet_idempotent`.
-/

public section

namespace Papers.arxiv_2510_22077

open Matrix

private lemma matrix_isUnit_of_mul_eq_one' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} (h : A * B = 1) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩)

private lemma matrix_inv_eq_of_mul_eq_one' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} (h : A * B = 1) : A⁻¹ = B := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (matrix_isUnit_of_mul_eq_one' h)
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [h, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

private lemma permMatrixOfEquiv_conj_apply' {Fine Perm R : Type*} [Fintype Fine]
    [DecidableEq Perm] [Semiring R] (e : Fine ≃ Perm) (A : Matrix Fine Fine R) (p q : Perm) :
    let W : Matrix Fine Perm R := permMatrixOfEquiv e
    (Wᵀ * A * W) p q = A (e.symm p) (e.symm q) := by
  intro W
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm q)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm p)]
    · simp [W, e.apply_symm_apply]
    · intro k _ hk
      have hne : e k ≠ p := fun h ↦ hk (by simpa using congr_arg e.symm h)
      simp [W, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hj
    have hne : e j ≠ q := fun h ↦ hj (by simpa using congr_arg e.symm h)
    simp [W, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma idempotent_sub_of_idempotent {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {X : Matrix n n R} (h : X * X = X) :
    (1 - X) * (1 - X) = 1 - X := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, h]
  abel

section WitnessTwo

private abbrev Perm2 := (((Σ _ : Fin 1, Fin 2) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1)

private def e2 : (Fin 3 ⊕ Fin 1) ≃ Perm2 where
  toFun
    | Sum.inl 0 => Sum.inl (Sum.inl ⟨0, 0⟩)
    | Sum.inl 1 => Sum.inl (Sum.inl ⟨0, 1⟩)
    | Sum.inl 2 => Sum.inr 0
    | Sum.inr 0 => Sum.inl (Sum.inr ⟨0, 0⟩)
  invFun
    | Sum.inl (Sum.inl ⟨_, 0⟩) => Sum.inl 0
    | Sum.inl (Sum.inl ⟨_, 1⟩) => Sum.inl 1
    | Sum.inl (Sum.inr ⟨_, _⟩) => Sum.inr 0
    | Sum.inr _ => Sum.inl 2
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  right_inv y := by
    rcases y with (⟨i, k⟩ | ⟨j, l⟩) | f
    · fin_cases i; fin_cases k <;> rfl
    · fin_cases j; fin_cases l; rfl
    · fin_cases f; rfl

private def F2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 5 | 1, 2 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 3

private def G2 : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    match j with
    | 0 => 1
    | 1 => 1
    | 2 => 0

private def A2_hat : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  saddlePointMatrix F2 G2

private noncomputable def A2_inv : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | Sum.inl 0, Sum.inl 0 => 3 / 20 | Sum.inl 0, Sum.inl 1 => -3 / 20
    | Sum.inl 0, Sum.inl 2 => -1 / 10 | Sum.inl 0, Sum.inr 0 => 13 / 20
    | Sum.inl 1, Sum.inl 0 => -3 / 20 | Sum.inl 1, Sum.inl 1 => 3 / 20
    | Sum.inl 1, Sum.inl 2 => 1 / 10 | Sum.inl 1, Sum.inr 0 => 7 / 20
    | Sum.inl 2, Sum.inl 0 => -1 / 10 | Sum.inl 2, Sum.inl 1 => 1 / 10
    | Sum.inl 2, Sum.inl 2 => 2 / 5 | Sum.inl 2, Sum.inr 0 => -1 / 10
    | Sum.inr 0, Sum.inl 0 => 13 / 20 | Sum.inr 0, Sum.inl 1 => 7 / 20
    | Sum.inr 0, Sum.inl 2 => -1 / 10 | Sum.inr 0, Sum.inr 0 => -37 / 20

private noncomputable def W2 : Matrix (Fin 3 ⊕ Fin 1) Perm2 ℝ :=
  permMatrixOfEquiv e2

private def A2_perm_mat : Matrix Perm2 Perm2 ℝ :=
  Matrix.of fun p q ↦ A2_hat (e2.symm p) (e2.symm q)

private def bB2 : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ _ ↦ 4

private def adj2 : Fin 1 → Fin 1 → Prop := fun _ _ ↦ True

private instance instDecidableRelAdj2 : DecidableRel adj2 := fun _ _ ↦ isTrue trivial

private lemma F2_isSymm : F2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F2]

private lemma F2_posDef (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < dotProduct v (F2 *ᵥ v) := by
  have hexp : dotProduct v (F2 *ᵥ v) =
      2 * (v 0) ^ 2 + 4 * (v 1) ^ 2 + (v 2) ^ 2 +
        (v 0 + v 2) ^ 2 + (v 1 - v 2) ^ 2 := by
    simp only [dotProduct, mulVec, F2, Matrix.of_apply, Fin.sum_univ_three]
    ring
  rw [hexp]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h0, h1, h2⟩
    apply hv
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rcases hne with h0 | h1 | h2
  · positivity
  · positivity
  · positivity

private lemma G2_surj : Function.Surjective G2.mulVec := by
  intro y
  refine ⟨fun i ↦ if i = 0 then y 0 else 0, ?_⟩
  ext j; fin_cases j
  simp [mulVec, dotProduct, G2]

private lemma A2_hat_isUnit : IsUnit A2_hat := by
  refine matrix_isUnit_of_mul_eq_one' (B := A2_inv) ?_
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [A2_hat, saddlePointMatrix_def, F2, G2, A2_inv, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_three] <;>
    norm_num

private lemma A2_perm_eq : W2ᵀ * A2_hat * W2 = A2_perm_mat := by
  ext p q
  exact permMatrixOfEquiv_conj_apply' e2 A2_hat p q

private lemma A2_M_eval :
    reducedMatrix (W2ᵀ * A2_hat * W2) =
      Matrix.of fun (x y : (Σ _ : Fin 1, Fin 2) ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl ⟨_, 0⟩, Sum.inl ⟨_, 0⟩ => (4 : ℝ)
        | Sum.inl ⟨_, 0⟩, Sum.inl ⟨_, 1⟩ => 0
        | Sum.inl ⟨_, 0⟩, Sum.inr _ => 1
        | Sum.inl ⟨_, 1⟩, Sum.inl ⟨_, 0⟩ => 0
        | Sum.inl ⟨_, 1⟩, Sum.inl ⟨_, 1⟩ => 4
        | Sum.inl ⟨_, 1⟩, Sum.inr _ => 1
        | Sum.inr _, Sum.inl ⟨_, 0⟩ => 1
        | Sum.inr _, Sum.inl ⟨_, 1⟩ => 1
        | Sum.inr _, Sum.inr _ => 0 := by
  rw [A2_perm_eq, reducedMatrix_eq_fromBlocks]
  have hcard : (Finset.filter (fun x : Σ _ : Fin 1, Fin 1 ↦ x.fst = 0) Finset.univ).card = 1 :=
    by decide
  ext x y
  rcases x with ⟨i, k⟩ | i <;> rcases y with ⟨j, l⟩ | j
  · fin_cases i; fin_cases j; fin_cases k <;> fin_cases l <;>
      simp [reduceStep2PC_def, primaryBlockLump_def, Matrix.blockDiagonal'_apply,
        primaryLocalBlock_def, reduceStep1PC_def, csum_def, A2_perm_mat, e2, A2_hat,
        saddlePointMatrix_def, F2, G2, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂] <;>
      norm_num
  · fin_cases i; fin_cases j; fin_cases k <;>
      simp [reduceStep2PC_def, reduceStep1PC_def, A2_perm_mat, e2, A2_hat, saddlePointMatrix_def,
        F2, G2, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, hcard]
  · fin_cases i; fin_cases j; fin_cases l <;>
      simp [reduceStep2PC_def, reduceStep1PC_def, A2_perm_mat, e2, A2_hat, saddlePointMatrix_def,
        F2, G2, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.mul_apply, hcard]
  · fin_cases i; fin_cases j;
      simp [reduceStep2PC_def, reduceStep1PC_def, csum_def, A2_perm_mat, e2, A2_hat,
        saddlePointMatrix_def, F2, G2, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂,
        Matrix.mul_apply]

private lemma A2_loc_inv (i : Fin 1) :
    ((reducedMatrix (W2ᵀ * A2_hat * W2)).toBlocks₁₁.blockDiagExtract i)⁻¹ =
      Matrix.of fun (k l : Fin 2) ↦ if k = l then (1 / 4 : ℝ) else 0 := by
  refine matrix_inv_eq_of_mul_eq_one' ?_
  fin_cases i
  ext k l; fin_cases k <;> fin_cases l <;>
    simp [A2_M_eval, Matrix.mul_apply, Matrix.blockDiagExtract_apply, Matrix.toBlocks₁₁]

private lemma P2_eval :
    prolongationP (reducedMatrix (W2ᵀ * A2_hat * W2)) adj2 bB2 =
      Matrix.of fun (x : (Σ _ : Fin 1, Fin 2) ⊕ Fin 1) (y : Fin 1 ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl _, Sum.inl _ => (-1 / 4 : ℝ)
        | Sum.inl _, Sum.inr _ => 1
        | Sum.inr _, Sum.inl _ => 1
        | Sum.inr _, Sum.inr _ => 0 := by
  ext x y
  rcases x with ⟨i, k⟩ | i <;> rcases y with j | j
  · rw [prolongationP_def, Matrix.fromBlocks_apply₁₁, shapeMatrix_apply, shapeVector_def,
      A2_loc_inv]
    fin_cases i; fin_cases j; fin_cases k <;>
      simp [adj2, contractionMatrix_def, A2_M_eval, Matrix.toBlocks₁₂, mulVec, dotProduct,
        Matrix.mul_apply] <;>
      norm_num
  · rw [prolongationP_def, Matrix.fromBlocks_apply₁₂, correctionMatrix_apply,
      correctionVector_def, A2_loc_inv]
    fin_cases i; fin_cases j; fin_cases k <;>
      simp [bB2, mulVec, dotProduct]
  · fin_cases i; fin_cases j; simp [prolongationP_def]
  · fin_cases i; fin_cases j; simp [prolongationP_def]

private lemma R2_eval :
    restrictionR (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2 =
      Matrix.of fun (x : Fin 1 ⊕ Fin 1) (y : (Σ _ : Fin 1, Fin 2) ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl _, Sum.inl _ => (0 : ℝ)
        | Sum.inl _, Sum.inr _ => 1
        | Sum.inr _, Sum.inl _ => 1
        | Sum.inr _, Sum.inr _ => 0 := by
  have hC : correctionMatrix (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2 =
      Matrix.of fun (_ : Σ _ : Fin 1, Fin 2) (_ : Fin 1) ↦ (1 : ℝ) := by
    ext ⟨i, k⟩ j
    rw [correctionMatrix_apply, correctionVector_def, A2_loc_inv]
    fin_cases i; fin_cases j; fin_cases k <;>
      simp [bB2, mulVec, dotProduct]
  ext x y
  rcases x with i | i <;> rcases y with ⟨j, l⟩ | j
  · fin_cases i; fin_cases j; fin_cases l <;> simp [restrictionR_def]
  · fin_cases i; fin_cases j; simp [restrictionR_def]
  · fin_cases i; fin_cases j; fin_cases l <;>
      simp [restrictionR_def, hC, sparsityPattern_apply]
  · fin_cases i; fin_cases j; simp [restrictionR_def]

private lemma RAP2_check_eval :
    Matrix.amgCoarseMatrix
        (effectiveRestriction W2 (restrictionR (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2))
        (transformedMatrix W2 A2_hat)
        (effectiveProlongation W2 (prolongationP (reducedMatrix (W2ᵀ * A2_hat * W2)) adj2 bB2)) =
      Matrix.of fun (x y : Fin 1 ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl _, Sum.inl _ => (-1 / 2 : ℝ)
        | Sum.inl _, Sum.inr _ => 2
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr _, Sum.inr _ => 8 := by
  have hWtW : W2ᵀ * W2 = 1 := permMatrixOfEquiv_transpose_mul e2
  rw [effective_coarse_eq_reduced_coarse hWtW, R2_eval, P2_eval, A2_M_eval]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] <;>
    norm_num

private lemma RAP2_exact_eval :
    Matrix.amgCoarseMatrix
        (effectiveRestriction W2 (restrictionR (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2))
        A2_hat
        (effectiveProlongation W2 (prolongationP (reducedMatrix (W2ᵀ * A2_hat * W2)) adj2 bB2)) =
      Matrix.of fun (x y : Fin 1 ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl _, Sum.inl _ => (-1 / 2 : ℝ)
        | Sum.inl _, Sum.inr _ => 2
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr _, Sum.inr _ => 8 := by
  let Qf : Matrix Perm2 ((Σ _ : Fin 1, Fin 2) ⊕ Fin 1) ℝ := reductionQFull
  have hassoc :
      Matrix.amgCoarseMatrix
          (effectiveRestriction W2 (restrictionR (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2))
          A2_hat
          (effectiveProlongation W2
            (prolongationP (reducedMatrix (W2ᵀ * A2_hat * W2)) adj2 bB2)) =
        restrictionR (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2 *
          (Qfᵀ * (W2ᵀ * A2_hat * W2) * Qf) *
          prolongationP (reducedMatrix (W2ᵀ * A2_hat * W2)) adj2 bB2 := by
    rw [Matrix.amgCoarseMatrix_def, effectiveRestriction_def, effectiveProlongation_def]
    simp only [Qf, Matrix.mul_assoc]
  rw [hassoc, R2_eval, P2_eval, A2_perm_eq]
  have hQWQ : Qfᵀ * A2_perm_mat * Qf =
      Matrix.of fun (x y : (Σ _ : Fin 1, Fin 2) ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl ⟨_, 0⟩, Sum.inl ⟨_, 0⟩ => (3 : ℝ)
        | Sum.inl ⟨_, 0⟩, Sum.inl ⟨_, 1⟩ => 0
        | Sum.inl ⟨_, 0⟩, Sum.inr _ => 1
        | Sum.inl ⟨_, 1⟩, Sum.inl ⟨_, 0⟩ => 0
        | Sum.inl ⟨_, 1⟩, Sum.inl ⟨_, 1⟩ => 5
        | Sum.inl ⟨_, 1⟩, Sum.inr _ => 1
        | Sum.inr _, Sum.inl ⟨_, 0⟩ => 1
        | Sum.inr _, Sum.inl ⟨_, 1⟩ => 1
        | Sum.inr _, Sum.inr _ => 0 := by
    ext x y
    rcases x with ⟨i, k⟩ | i <;> rcases y with ⟨j, l⟩ | j
    · fin_cases i; fin_cases j; fin_cases k <;> fin_cases l <;>
        simp [Qf, reductionQFull_def, reductionQ_def, A2_perm_mat, e2, A2_hat,
          saddlePointMatrix_def, F2, G2, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_sigma, Fin.sum_univ_two]
    · have hcard : (Finset.filter (fun x : Σ _ : Fin 1, Fin 1 ↦ x.fst = 0) Finset.univ).card = 1 :=
        by decide
      fin_cases i; fin_cases j; fin_cases k <;>
        simp [Qf, reductionQFull_def, reductionQ_def, A2_perm_mat, e2, A2_hat,
          saddlePointMatrix_def, F2, G2, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_sigma, Fin.sum_univ_two, hcard]
    · fin_cases i; fin_cases j; fin_cases l <;>
        simp [Qf, reductionQFull_def, reductionQ_def, A2_perm_mat, e2, A2_hat,
          saddlePointMatrix_def, F2, G2, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_sigma, Fin.sum_univ_two]
    · fin_cases i; fin_cases j;
        simp [Qf, reductionQFull_def, reductionQ_def, A2_perm_mat, e2, A2_hat,
          saddlePointMatrix_def, F2, G2, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hQWQ]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] <;>
    norm_num

private lemma RAP2_check_isUnit :
    IsUnit (Matrix.amgCoarseMatrix
      (effectiveRestriction W2 (restrictionR (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2))
      (transformedMatrix W2 A2_hat)
      (effectiveProlongation W2
        (prolongationP (reducedMatrix (W2ᵀ * A2_hat * W2)) adj2 bB2))) := by
  rw [RAP2_check_eval]
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun x y ↦
    match x, y with
    | Sum.inl _, Sum.inl _ => -2
    | Sum.inl _, Sum.inr _ => 1 / 2
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 1 / 8
  refine matrix_isUnit_of_mul_eq_one' (B := B) ?_
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [B, Matrix.mul_apply, Fintype.sum_sum_type] ; norm_num

private lemma A2_colSum_ne : colSumClosureOp (W2ᵀ * A2_hat * W2) ≠ W2ᵀ * A2_hat * W2 := by
  intro h
  rw [A2_perm_eq] at h
  have hval := congr_fun (congr_fun h (Sum.inl (Sum.inl ⟨0, 0⟩))) (Sum.inr 0)
  simp [colSumClosureOp_apply, A2_perm_mat, e2, A2_hat, saddlePointMatrix_def, F2] at hval

private lemma A2_check_ne : transformedMatrix W2 A2_hat ≠ A2_hat := by
  intro heq
  apply A2_colSum_ne
  have hWtW : W2ᵀ * W2 = 1 := permMatrixOfEquiv_transpose_mul e2
  calc colSumClosureOp (W2ᵀ * A2_hat * W2)
      = (W2ᵀ * W2) * colSumClosureOp (W2ᵀ * A2_hat * W2) * (W2ᵀ * W2) := by
        rw [hWtW, Matrix.one_mul, Matrix.mul_one]
    _ = W2ᵀ * (W2 * colSumClosureOp (W2ᵀ * A2_hat * W2) * W2ᵀ) * W2 := by
        simp only [Matrix.mul_assoc]
    _ = W2ᵀ * A2_hat * W2 := by rw [← transformedMatrix_def, heq]

/-- **Sharpness counterexample (`3_MultiPrecon.tex:379` source note)**: there exists a genuine
symmetric invertible MAC Stokes saddle-point PLMM system (with SPD `F` and surjective `G`) where
the column-sum closure operator is non-identity (`\mathcal{C}(Wᵀ \hat{A} W) ≠ Wᵀ \hat{A} W` and
`\check{A} ≠ \hat{A}`), yet `\hat{R}\check{A}\hat{P} = \hat{R}\hat{A}\hat{P}` is invertible and
both `M_G⁻¹ \hat{A}` and `E_G = I - M_G⁻¹ \hat{A}` are exact projections. -/
theorem exists_saddlePoint_plmm_check_ne_yet_idempotent :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (G : Matrix (Fin 1) (Fin 3) ℝ)
      (e : (Fin 3 ⊕ Fin 1) ≃ (((Σ _ : Fin 1, Fin 2) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1))
      (adj : Fin 1 → Fin 1 → Prop) (_ : DecidableRel adj)
      (b_B : ∀ _ : Fin 1, Fin 2 → ℝ),
      let A_hat := saddlePointMatrix F G
      let W : Matrix (Fin 3 ⊕ Fin 1) _ ℝ := permMatrixOfEquiv e
      let A_M := reducedMatrix (Wᵀ * A_hat * W)
      let P_hat := effectiveProlongation W (prolongationP A_M adj b_B)
      let R_hat := effectiveRestriction W (restrictionR A_M b_B)
      let A_check := transformedMatrix W A_hat
      let MG_inv := globalPrecondInv R_hat A_check P_hat
      A_hat.IsSymm ∧
      IsUnit A_hat ∧
      (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v (F *ᵥ v)) ∧
      Function.Surjective G.mulVec ∧
      colSumClosureOp (Wᵀ * A_hat * W) ≠ Wᵀ * A_hat * W ∧
      A_check ≠ A_hat ∧
      IsUnit (Matrix.amgCoarseMatrix R_hat A_check P_hat) ∧
      Matrix.amgCoarseMatrix R_hat A_check P_hat = Matrix.amgCoarseMatrix R_hat A_hat P_hat ∧
      (MG_inv * A_hat) * (MG_inv * A_hat) = MG_inv * A_hat ∧
      errorPropMatrix A_hat MG_inv * errorPropMatrix A_hat MG_inv =
        errorPropMatrix A_hat MG_inv := by
  refine ⟨F2, G2, e2, adj2, instDecidableRelAdj2, bB2, ?_⟩
  dsimp only
  let R2_hat := effectiveRestriction W2 (restrictionR (reducedMatrix (W2ᵀ * A2_hat * W2)) bB2)
  let P2_hat := effectiveProlongation W2
    (prolongationP (reducedMatrix (W2ᵀ * A2_hat * W2)) adj2 bB2)
  have hRAP_eq :
      Matrix.amgCoarseMatrix R2_hat (transformedMatrix W2 A2_hat) P2_hat =
        Matrix.amgCoarseMatrix R2_hat A2_hat P2_hat := by
    rw [RAP2_check_eval, RAP2_exact_eval]
  have hidem :
      (globalPrecondInv R2_hat (transformedMatrix W2 A2_hat) P2_hat * A2_hat) *
        (globalPrecondInv R2_hat (transformedMatrix W2 A2_hat) P2_hat * A2_hat) =
        globalPrecondInv R2_hat (transformedMatrix W2 A2_hat) P2_hat * A2_hat := by
    have hdiff0 : R2_hat * (A2_hat - transformedMatrix W2 A2_hat) * P2_hat = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.amgCoarseMatrix_def,
        ← Matrix.amgCoarseMatrix_def, hRAP_eq, sub_self]
    have hsub := globalPrecondInv_mul_sq_sub RAP2_check_isUnit (A_hat := A2_hat)
    dsimp only at hsub
    rw [hdiff0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul] at hsub
    exact sub_eq_zero.mp hsub
  have hEG_idem :
      errorPropMatrix A2_hat (globalPrecondInv R2_hat (transformedMatrix W2 A2_hat) P2_hat) *
        errorPropMatrix A2_hat (globalPrecondInv R2_hat (transformedMatrix W2 A2_hat) P2_hat) =
        errorPropMatrix A2_hat (globalPrecondInv R2_hat (transformedMatrix W2 A2_hat) P2_hat) := by
    rw [errorPropMatrix_def]
    exact idempotent_sub_of_idempotent hidem
  exact ⟨isSymm_saddlePointMatrix F2_isSymm G2, A2_hat_isUnit, F2_posDef, G2_surj, A2_colSum_ne,
    A2_check_ne, RAP2_check_isUnit, hRAP_eq, hidem, hEG_idem⟩

end WitnessTwo

end Papers.arxiv_2510_22077

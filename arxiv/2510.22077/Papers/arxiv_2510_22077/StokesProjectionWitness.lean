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

public import Papers.arxiv_2510_22077.CoarseSolverAndSpectrum
public import Papers.arxiv_2510_22077.ColumnSumReduction
public import Papers.arxiv_2510_22077.GlobalPrecond
public import Papers.arxiv_2510_22077.MonolithicPrecond

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete MAC Stokes Witness for Proposition `prp:project` and Remarks 1–2

Constructs an explicit `4 × 4` symmetric invertible MAC Stokes saddle-point system
`\hat{A} = [[F, Gᵀ], [G, 0]]` with symmetric positive definite `3 × 3` velocity block `F` and
full-row-rank `1 × 3` divergence operator `G`, equipped with exact two-primary-grid,
one-interface, one-face PLMM operators `(W, Q_full, P, R, \mathcal{C})`:

- `\check{A} = W \mathcal{C}(Wᵀ \hat{A} W) Wᵀ ≠ \hat{A}`,
- both `\hat{R}\check{A}\hat{P}` and `\hat{R}\hat{A}\hat{P}` are invertible,
- `M_G⁻¹ \hat{A}` and `E_G = I - M_G⁻¹ \hat{A}` fail to be projections
  (`(M_G⁻¹ \hat{A})² ≠ M_G⁻¹ \hat{A}`), while Remark 1's exact `\hat{A}` operator is a projection,
- for Remark 2, the coarse-scale Newton solver with approximate Jacobian
  `J_approx = \hat{R}\check{A}\hat{P}` satisfies `(\hat{R}\hat{A}\hat{P})⁻¹ J_approx ≠ I` and
  fails to annihilate the coarse residual in one step for some right-hand side `\hat{b}`, whereas
  the exact Jacobian `J_exact = \hat{R}\hat{A}\hat{P}` annihilates it in one step for all `\hat{b}`.

## Main declarations

- `exists_saddlePoint_plmm_globalPrecond_not_idempotent`
- `exists_saddlePoint_plmm_coarseNewton_not_oneStep`

## Source correspondence

- `3_MultiPrecon.tex`:
  - Proposition `prp:project` and Remark 1 (lines 364–384):
    `exists_saddlePoint_plmm_globalPrecond_not_idempotent`.
  - Remark 2 (line 509): `exists_saddlePoint_plmm_coarseNewton_not_oneStep`.
-/

public section

namespace Papers.arxiv_2510_22077

open Matrix

private lemma matrix_isUnit_of_mul_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} (h : A * B = 1) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩)

private lemma matrix_inv_eq_of_mul_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} (h : A * B = 1) : A⁻¹ = B := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (matrix_isUnit_of_mul_eq_one h)
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [h, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

private lemma permMatrixOfEquiv_conj_apply {Fine Perm R : Type*} [Fintype Fine]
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

private lemma mulVec_surjective_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : Function.Surjective A.mulVec := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  intro y
  exact ⟨A⁻¹ *ᵥ y, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]⟩

private lemma idempotent_sub_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (X : Matrix n n R) :
    (1 - X) * (1 - X) = 1 - X ↔ X * X = X := by
  constructor
  · intro h
    have hexp : (1 - X) * (1 - X) = 1 - X - X + X * X := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hexp] at h
    have h0 : X * X - X = 0 := by
      have hsub := congr_arg (fun M ↦ M - (1 - X)) h
      simpa only [sub_self] using (show X * X - X = (1 - X - X + X * X) - (1 - X) by abel).trans
        hsub
    exact sub_eq_zero.mp h0
  · intro h
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, h]
    abel

section WitnessOne

private abbrev Perm1 := (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1)

private def e1 : (Fin 3 ⊕ Fin 1) ≃ Perm1 where
  toFun
    | Sum.inl 0 => Sum.inl (Sum.inl ⟨0, 0⟩)
    | Sum.inl 1 => Sum.inl (Sum.inl ⟨1, 0⟩)
    | Sum.inl 2 => Sum.inr 0
    | Sum.inr 0 => Sum.inl (Sum.inr ⟨0, 0⟩)
  invFun
    | Sum.inl (Sum.inl ⟨0, _⟩) => Sum.inl 0
    | Sum.inl (Sum.inl ⟨1, _⟩) => Sum.inl 1
    | Sum.inl (Sum.inr ⟨_, _⟩) => Sum.inr 0
    | Sum.inr _ => Sum.inl 2
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  right_inv y := by
    rcases y with (⟨i, k⟩ | ⟨j, l⟩) | f
    · fin_cases i <;> (fin_cases k; rfl)
    · fin_cases j; fin_cases l; rfl
    · fin_cases f; rfl

private def F1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 5 | 0, 1 => -1 | 0, 2 => -1
    | 1, 0 => -1 | 1, 1 => 5 | 1, 2 => -1
    | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 3

private def G1 : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    match j with
    | 0 => -1
    | 1 => 1
    | 2 => 1

private def A1_hat : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  saddlePointMatrix F1 G1

private noncomputable def A1_inv : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | Sum.inl 0, Sum.inl 0 => 5 / 22 | Sum.inl 0, Sum.inl 1 => 1 / 11
    | Sum.inl 0, Sum.inl 2 => 3 / 22 | Sum.inl 0, Sum.inr 0 => -1 / 11
    | Sum.inl 1, Sum.inl 0 => 1 / 11 | Sum.inl 1, Sum.inl 1 => 3 / 22
    | Sum.inl 1, Sum.inl 2 => -1 / 22 | Sum.inl 1, Sum.inr 0 => 4 / 11
    | Sum.inl 2, Sum.inl 0 => 3 / 22 | Sum.inl 2, Sum.inl 1 => -1 / 22
    | Sum.inl 2, Sum.inl 2 => 2 / 11 | Sum.inl 2, Sum.inr 0 => 6 / 11
    | Sum.inr 0, Sum.inl 0 => -1 / 11 | Sum.inr 0, Sum.inl 1 => 4 / 11
    | Sum.inr 0, Sum.inl 2 => 6 / 11 | Sum.inr 0, Sum.inr 0 => -15 / 11

private noncomputable def W1 : Matrix (Fin 3 ⊕ Fin 1) Perm1 ℝ :=
  permMatrixOfEquiv e1

private def A1_perm_mat : Matrix Perm1 Perm1 ℝ :=
  Matrix.of fun p q ↦ A1_hat (e1.symm p) (e1.symm q)

private def bB1 : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 3

private def adj1 : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True

private instance instDecidableRelAdj1 : DecidableRel adj1 := fun _ _ ↦ isTrue trivial

private lemma F1_isSymm : F1.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F1]

private lemma F1_posDef (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < dotProduct v (F1 *ᵥ v) := by
  have hexp : dotProduct v (F1 *ᵥ v) =
      3 * (v 0) ^ 2 + 3 * (v 1) ^ 2 + (v 2) ^ 2 +
        (v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2 + (v 1 - v 2) ^ 2 := by
    simp only [dotProduct, mulVec, F1, Matrix.of_apply, Fin.sum_univ_three]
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

private lemma G1_surj : Function.Surjective G1.mulVec := by
  intro y
  refine ⟨fun i ↦ if i = 1 then y 0 else 0, ?_⟩
  ext j; fin_cases j
  simp [mulVec, dotProduct, G1]

private lemma A1_hat_isUnit : IsUnit A1_hat := by
  refine matrix_isUnit_of_mul_eq_one (B := A1_inv) ?_
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [A1_hat, saddlePointMatrix_def, F1, G1, A1_inv, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_three] <;>
    norm_num

private lemma A1_perm_eq : W1ᵀ * A1_hat * W1 = A1_perm_mat := by
  ext p q
  exact permMatrixOfEquiv_conj_apply e1 A1_hat p q

private lemma A1_M_eval :
    reducedMatrix (W1ᵀ * A1_hat * W1) =
      Matrix.of fun (x y : (Σ _ : Fin 2, Fin 1) ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl ⟨0, _⟩, Sum.inl ⟨0, _⟩ => (3 : ℝ)
        | Sum.inl ⟨0, _⟩, Sum.inl ⟨1, _⟩ => 0
        | Sum.inl ⟨0, _⟩, Sum.inr _ => -1
        | Sum.inl ⟨1, _⟩, Sum.inl ⟨0, _⟩ => 0
        | Sum.inl ⟨1, _⟩, Sum.inl ⟨1, _⟩ => 3
        | Sum.inl ⟨1, _⟩, Sum.inr _ => 1
        | Sum.inr _, Sum.inl ⟨0, _⟩ => -1
        | Sum.inr _, Sum.inl ⟨1, _⟩ => 1
        | Sum.inr _, Sum.inr _ => 1 := by
  rw [A1_perm_eq, reducedMatrix_eq_fromBlocks]
  have hcard : (Finset.filter (fun x : Σ _ : Fin 1, Fin 1 ↦ x.fst = 0) Finset.univ).card = 1 :=
    by decide
  ext x y
  rcases x with ⟨i, k⟩ | i <;> rcases y with ⟨j, l⟩ | j
  · fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [reduceStep2PC_def, primaryBlockLump_def, Matrix.blockDiagonal'_apply,
        primaryLocalBlock_def, reduceStep1PC_def, csum_def, A1_perm_mat, e1, A1_hat,
        saddlePointMatrix_def, F1, G1, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Fin.sum_univ_two] <;>
      norm_num
  · fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [reduceStep2PC_def, reduceStep1PC_def, A1_perm_mat, e1, A1_hat, saddlePointMatrix_def,
        F1, G1, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sigma, hcard]
  · fin_cases i; fin_cases j <;> fin_cases l <;>
      simp [reduceStep2PC_def, reduceStep1PC_def, A1_perm_mat, e1, A1_hat, saddlePointMatrix_def,
        F1, G1, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.mul_apply, hcard]
  · fin_cases i; fin_cases j;
      simp [reduceStep2PC_def, reduceStep1PC_def, csum_def, A1_perm_mat, e1, A1_hat,
        saddlePointMatrix_def, F1, G1, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂,
        Matrix.mul_apply, Fintype.sum_sigma]

private lemma A1_loc_inv (i : Fin 2) :
    ((reducedMatrix (W1ᵀ * A1_hat * W1)).toBlocks₁₁.blockDiagExtract i)⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (1 / 3 : ℝ) := by
  refine matrix_inv_eq_of_mul_eq_one ?_
  ext k l; fin_cases k; fin_cases l; fin_cases i <;>
    simp [A1_M_eval, Matrix.mul_apply, Matrix.blockDiagExtract_apply, Matrix.toBlocks₁₁]

private lemma P1_eval :
    prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1 =
      Matrix.of fun (x : (Σ _ : Fin 2, Fin 1) ⊕ Fin 1) (y : Fin 1 ⊕ Fin 2) ↦
        match x, y with
        | Sum.inl ⟨0, _⟩, Sum.inl _ => (1 / 3 : ℝ)
        | Sum.inl ⟨0, _⟩, Sum.inr 0 => 1
        | Sum.inl ⟨0, _⟩, Sum.inr 1 => 0
        | Sum.inl ⟨1, _⟩, Sum.inl _ => -1 / 3
        | Sum.inl ⟨1, _⟩, Sum.inr 0 => 0
        | Sum.inl ⟨1, _⟩, Sum.inr 1 => 1
        | Sum.inr _, Sum.inl _ => 1
        | Sum.inr _, Sum.inr _ => 0 := by
  ext x y
  rcases x with ⟨i, k⟩ | i <;> rcases y with j | j
  · rw [prolongationP_def, Matrix.fromBlocks_apply₁₁, shapeMatrix_apply, shapeVector_def,
      A1_loc_inv]
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [adj1, contractionMatrix_def, A1_M_eval, Matrix.toBlocks₁₂, mulVec, dotProduct,
        Matrix.mul_apply, neg_div, one_div]
  · rw [prolongationP_def, Matrix.fromBlocks_apply₁₂, correctionMatrix_apply,
      correctionVector_def, A1_loc_inv]
    fin_cases i <;> (fin_cases k; fin_cases j <;> simp [bB1, mulVec, dotProduct])
  · fin_cases i; fin_cases j; simp [prolongationP_def]
  · fin_cases i; fin_cases j <;> simp [prolongationP_def]

private lemma R1_eval :
    restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1 =
      Matrix.of fun (x : Fin 1 ⊕ Fin 2) (y : (Σ _ : Fin 2, Fin 1) ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl _, Sum.inr _ => (1 : ℝ)
        | Sum.inr 0, Sum.inl ⟨0, _⟩ => 1
        | Sum.inr 1, Sum.inl ⟨1, _⟩ => 1
        | _, _ => 0 := by
  have hC : correctionMatrix (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1 =
      Matrix.of fun (x : Σ _ : Fin 2, Fin 1) (j : Fin 2) ↦ if x.1 = j then (1 : ℝ) else 0 := by
    ext ⟨i, k⟩ j
    rw [correctionMatrix_apply, correctionVector_def, A1_loc_inv]
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [bB1, mulVec, dotProduct]
  ext x y
  rcases x with i | i <;> rcases y with ⟨j, l⟩ | j
  · fin_cases i; fin_cases j <;> fin_cases l <;> simp [restrictionR_def]
  · fin_cases i; fin_cases j; simp [restrictionR_def]
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [restrictionR_def, hC, sparsityPattern_apply]
  · fin_cases i <;> fin_cases j <;> simp [restrictionR_def]

private lemma RAP1_check_eval :
    Matrix.amgCoarseMatrix
        (effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1))
        (transformedMatrix W1 A1_hat)
        (effectiveProlongation W1 (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)) =
      Matrix.of fun (x y : Fin 1 ⊕ Fin 2) ↦
        match x, y with
        | Sum.inl _, Sum.inl _ => (1 / 3 : ℝ)
        | Sum.inl _, Sum.inr 0 => -1
        | Sum.inl _, Sum.inr 1 => 1
        | Sum.inr 0, Sum.inr 0 => 3
        | Sum.inr 1, Sum.inr 1 => 3
        | _, _ => 0 := by
  have hWtW : W1ᵀ * W1 = 1 := permMatrixOfEquiv_transpose_mul e1
  rw [effective_coarse_eq_reduced_coarse hWtW, R1_eval, P1_eval, A1_M_eval]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] <;>
    norm_num

private lemma RAP1_exact_eval :
    Matrix.amgCoarseMatrix
        (effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1))
        A1_hat
        (effectiveProlongation W1 (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)) =
      Matrix.of fun (x y : Fin 1 ⊕ Fin 2) ↦
        match x, y with
        | Sum.inl _, Sum.inl _ => (-2 / 3 : ℝ)
        | Sum.inl _, Sum.inr 0 => -1
        | Sum.inl _, Sum.inr 1 => 1
        | Sum.inr 0, Sum.inl _ => 1
        | Sum.inr 0, Sum.inr 0 => 5
        | Sum.inr 0, Sum.inr 1 => -1
        | Sum.inr 1, Sum.inl _ => -1
        | Sum.inr 1, Sum.inr 0 => -1
        | Sum.inr 1, Sum.inr 1 => 5 := by
  let Qf : Matrix Perm1 ((Σ _ : Fin 2, Fin 1) ⊕ Fin 1) ℝ := reductionQFull
  have hassoc :
      Matrix.amgCoarseMatrix
          (effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1))
          A1_hat
          (effectiveProlongation W1
            (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)) =
        restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1 *
          (Qfᵀ * (W1ᵀ * A1_hat * W1) * Qf) *
          prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1 := by
    rw [Matrix.amgCoarseMatrix_def, effectiveRestriction_def, effectiveProlongation_def]
    simp only [Qf, Matrix.mul_assoc]
  rw [hassoc, R1_eval, P1_eval, A1_perm_eq]
  have hQWQ : Qfᵀ * A1_perm_mat * Qf =
      Matrix.of fun (x y : (Σ _ : Fin 2, Fin 1) ⊕ Fin 1) ↦
        match x, y with
        | Sum.inl ⟨0, _⟩, Sum.inl ⟨0, _⟩ => (5 : ℝ)
        | Sum.inl ⟨0, _⟩, Sum.inl ⟨1, _⟩ => -1
        | Sum.inl ⟨0, _⟩, Sum.inr _ => -1
        | Sum.inl ⟨1, _⟩, Sum.inl ⟨0, _⟩ => -1
        | Sum.inl ⟨1, _⟩, Sum.inl ⟨1, _⟩ => 5
        | Sum.inl ⟨1, _⟩, Sum.inr _ => 1
        | Sum.inr _, Sum.inl ⟨0, _⟩ => -1
        | Sum.inr _, Sum.inl ⟨1, _⟩ => 1
        | Sum.inr _, Sum.inr _ => 0 := by
    ext x y
    rcases x with ⟨i, k⟩ | i <;> rcases y with ⟨j, l⟩ | j
    · fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
        simp [Qf, reductionQFull_def, reductionQ_def, A1_perm_mat, e1, A1_hat,
          saddlePointMatrix_def, F1, G1, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_sigma, Fin.sum_univ_two]
    · have hcard : (Finset.filter (fun x : Σ _ : Fin 1, Fin 1 ↦ x.fst = 0) Finset.univ).card = 1 :=
        by decide
      fin_cases i <;> fin_cases k <;> fin_cases j <;>
        simp [Qf, reductionQFull_def, reductionQ_def, A1_perm_mat, e1, A1_hat,
          saddlePointMatrix_def, F1, G1, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_sigma, Fin.sum_univ_two, hcard]
    · fin_cases i; fin_cases j <;> fin_cases l <;>
        simp [Qf, reductionQFull_def, reductionQ_def, A1_perm_mat, e1, A1_hat,
          saddlePointMatrix_def, F1, G1, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_sigma, Fin.sum_univ_two]
    · fin_cases i; fin_cases j;
        simp [Qf, reductionQFull_def, reductionQ_def, A1_perm_mat, e1, A1_hat,
          saddlePointMatrix_def, F1, G1, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_sigma]
  rw [hQWQ]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] <;>
    norm_num

private lemma RAP1_check_isUnit :
    IsUnit (Matrix.amgCoarseMatrix
      (effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1))
      (transformedMatrix W1 A1_hat)
      (effectiveProlongation W1
        (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1))) := by
  rw [RAP1_check_eval]
  let B : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ := Matrix.of fun x y ↦
    match x, y with
    | Sum.inl _, Sum.inl _ => 3
    | Sum.inl _, Sum.inr 0 => 1
    | Sum.inl _, Sum.inr 1 => -1
    | Sum.inr 0, Sum.inr 0 => 1 / 3
    | Sum.inr 1, Sum.inr 1 => 1 / 3
    | _, _ => 0
  refine matrix_isUnit_of_mul_eq_one (B := B) ?_
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [B, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma RAP1_exact_isUnit :
    IsUnit (Matrix.amgCoarseMatrix
      (effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1))
      A1_hat
      (effectiveProlongation W1
        (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1))) := by
  rw [RAP1_exact_eval]
  let B : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ := Matrix.of fun x y ↦
    match x, y with
    | Sum.inl _, Sum.inl _ => -3
    | Sum.inl _, Sum.inr 0 => -1 / 2
    | Sum.inl _, Sum.inr 1 => 1 / 2
    | Sum.inr 0, Sum.inl _ => 1 / 2
    | Sum.inr 0, Sum.inr 0 => 7 / 24
    | Sum.inr 0, Sum.inr 1 => -1 / 24
    | Sum.inr 1, Sum.inl _ => -1 / 2
    | Sum.inr 1, Sum.inr 0 => -1 / 24
    | Sum.inr 1, Sum.inr 1 => 7 / 24
  refine matrix_isUnit_of_mul_eq_one (B := B) ?_
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [B, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
    norm_num

private lemma P1_hat_inj :
    Function.Injective
      (effectiveProlongation W1
        (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)).mulVec := by
  intro u v huv
  let Qf : Matrix Perm1 ((Σ _ : Fin 2, Fin 1) ⊕ Fin 1) ℝ := reductionQFull
  have hWtW : W1ᵀ * W1 = 1 := permMatrixOfEquiv_transpose_mul e1
  have h1 : (Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1) *ᵥ u =
      (Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1) *ᵥ v := by
    have hmul := congr_arg (W1ᵀ *ᵥ ·) huv
    rw [effectiveProlongation_def, mulVec_mulVec, mulVec_mulVec] at hmul
    change (W1ᵀ * (W1 * Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)) *ᵥ u =
      (W1ᵀ * (W1 * Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)) *ᵥ v at hmul
    have hassoc : W1ᵀ * (W1 * Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1) =
        Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1 := by
      calc W1ᵀ * (W1 * Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)
          = (W1ᵀ * W1) * (Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1) := by
            simp only [Matrix.mul_assoc]
        _ = Qf * prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1 := by
            rw [hWtW, Matrix.one_mul]
    rw [hassoc] at hmul
    exact hmul
  have hc : u (Sum.inl 0) = v (Sum.inl 0) := by
    have h := congr_fun h1 (Sum.inl (Sum.inr ⟨0, 0⟩))
    simpa [Qf, P1_eval, reductionQFull_def, reductionQ_def, mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] using h
  have hp0 : (1 / 3 : ℝ) * u (Sum.inl 0) + u (Sum.inr 0) =
      (1 / 3 : ℝ) * v (Sum.inl 0) + v (Sum.inr 0) := by
    have h := congr_fun h1 (Sum.inl (Sum.inl ⟨0, 0⟩))
    simpa [Qf, P1_eval, reductionQFull_def, reductionQ_def, mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] using h
  have hp1 : (-1 / 3 : ℝ) * u (Sum.inl 0) + u (Sum.inr 1) =
      (-1 / 3 : ℝ) * v (Sum.inl 0) + v (Sum.inr 1) := by
    have h := congr_fun h1 (Sum.inl (Sum.inl ⟨1, 0⟩))
    simpa [Qf, P1_eval, reductionQFull_def, reductionQ_def, mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] using h
  ext x
  rcases x with j | j
  · fin_cases j; exact hc
  · fin_cases j
    · change u (Sum.inr 0) = v (Sum.inr 0); linarith
    · change u (Sum.inr 1) = v (Sum.inr 1); linarith

private lemma R1_hat_surj :
    Function.Surjective
      (effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1)).mulVec := by
  intro y
  let z : Perm1 → ℝ := fun p ↦
    match p with
    | Sum.inl (Sum.inl ⟨0, _⟩) => y (Sum.inr 0)
    | Sum.inl (Sum.inl ⟨1, _⟩) => y (Sum.inr 1)
    | Sum.inl (Sum.inr ⟨_, _⟩) => y (Sum.inl 0)
    | Sum.inr _ => 0
  refine ⟨W1 *ᵥ z, ?_⟩
  let Qf : Matrix Perm1 ((Σ _ : Fin 2, Fin 1) ⊕ Fin 1) ℝ := reductionQFull
  have hWtW : W1ᵀ * W1 = 1 := permMatrixOfEquiv_transpose_mul e1
  rw [effectiveRestriction_def, mulVec_mulVec]
  have hassoc :
      restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1 * Qfᵀ * W1ᵀ * W1 =
      restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1 * Qfᵀ := by
    rw [Matrix.mul_assoc, hWtW, Matrix.mul_one]
  rw [hassoc, R1_eval]
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [Qf, z, reductionQFull_def, reductionQ_def, mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two]

private lemma A1_check_ne : transformedMatrix W1 A1_hat ≠ A1_hat := by
  intro heq
  have hconj : colSumClosureOp (W1ᵀ * A1_hat * W1) = W1ᵀ * A1_hat * W1 := by
    have hWtW : W1ᵀ * W1 = 1 := permMatrixOfEquiv_transpose_mul e1
    calc colSumClosureOp (W1ᵀ * A1_hat * W1)
        = (W1ᵀ * W1) * colSumClosureOp (W1ᵀ * A1_hat * W1) * (W1ᵀ * W1) := by
          rw [hWtW, Matrix.one_mul, Matrix.mul_one]
      _ = W1ᵀ * (W1 * colSumClosureOp (W1ᵀ * A1_hat * W1) * W1ᵀ) * W1 := by
          simp only [Matrix.mul_assoc]
      _ = W1ᵀ * A1_hat * W1 := by rw [← transformedMatrix_def, heq]
  rw [A1_perm_eq] at hconj
  have hval := congr_fun (congr_fun hconj (Sum.inl (Sum.inl ⟨0, 0⟩))) (Sum.inr 0)
  simp [colSumClosureOp_apply, A1_perm_mat, e1, A1_hat, saddlePointMatrix_def, F1] at hval

/-- **Concrete MAC Stokes saddle-point witness for Proposition `prp:project` and Remark 1**:
there exists a symmetric positive definite velocity block `F : Matrix (Fin 3) (Fin 3) ℝ`, a
full-row-rank divergence operator `G : Matrix (Fin 1) (Fin 3) ℝ`, an invertible symmetric
saddle-point matrix `\hat{A} = [[F, Gᵀ], [G, 0]]`, and exact PLMM operators `(W, P, R)` such that:
- `\check{A} = W \mathcal{C}(Wᵀ \hat{A} W) Wᵀ ≠ \hat{A}`,
- both `\hat{R}\check{A}\hat{P}` and `\hat{R}\hat{A}\hat{P}` are invertible,
- `M_G⁻¹ \hat{A}` and `E_G = I - M_G⁻¹ \hat{A}` are **not** projections, while
- replacing `\check{A}` with `\hat{A}` (Remark 1) produces an exact projection. -/
theorem exists_saddlePoint_plmm_globalPrecond_not_idempotent :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (G : Matrix (Fin 1) (Fin 3) ℝ)
      (e : (Fin 3 ⊕ Fin 1) ≃ (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1))
      (adj : Fin 2 → Fin 1 → Prop) (_ : DecidableRel adj)
      (b_B : ∀ _ : Fin 2, Fin 1 → ℝ),
      let A_hat := saddlePointMatrix F G
      let W : Matrix (Fin 3 ⊕ Fin 1) _ ℝ := permMatrixOfEquiv e
      let A_M := reducedMatrix (Wᵀ * A_hat * W)
      let P_hat := effectiveProlongation W (prolongationP A_M adj b_B)
      let R_hat := effectiveRestriction W (restrictionR A_M b_B)
      let A_check := transformedMatrix W A_hat
      let MG_inv := globalPrecondInv R_hat A_check P_hat
      let MG_id_inv := globalPrecondInv R_hat A_hat P_hat
      A_hat.IsSymm ∧
      IsUnit A_hat ∧
      (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v (F *ᵥ v)) ∧
      Function.Surjective G.mulVec ∧
      A_check ≠ A_hat ∧
      IsUnit (Matrix.amgCoarseMatrix R_hat A_check P_hat) ∧
      IsUnit (Matrix.amgCoarseMatrix R_hat A_hat P_hat) ∧
      (MG_inv * A_hat) * (MG_inv * A_hat) ≠ MG_inv * A_hat ∧
      errorPropMatrix A_hat MG_inv * errorPropMatrix A_hat MG_inv ≠ errorPropMatrix A_hat MG_inv ∧
      (MG_id_inv * A_hat) * (MG_id_inv * A_hat) = MG_id_inv * A_hat := by
  refine ⟨F1, G1, e1, adj1, instDecidableRelAdj1, bB1, ?_⟩
  dsimp only
  let R1_hat := effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1)
  let P1_hat := effectiveProlongation W1
    (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)
  have hRAP_ne :
      Matrix.amgCoarseMatrix R1_hat (transformedMatrix W1 A1_hat) P1_hat ≠
        Matrix.amgCoarseMatrix R1_hat A1_hat P1_hat := by
    rw [RAP1_check_eval, RAP1_exact_eval]
    intro h
    have h00 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 0)
    norm_num at h00
  have hRA_surj : Function.Surjective (R1_hat * A1_hat).mulVec := by
    have hcomp : (R1_hat * A1_hat).mulVec = R1_hat.mulVec ∘ A1_hat.mulVec := by
      funext v; simp [mulVec_mulVec]
    rw [hcomp]
    exact R1_hat_surj.comp (mulVec_surjective_of_isUnit A1_hat_isUnit)
  have hiff := isIdempotent_globalPrecondInv_mul_iff RAP1_check_isUnit P1_hat_inj hRA_surj
  dsimp only at hiff
  have hnot_idem :
      (globalPrecondInv R1_hat (transformedMatrix W1 A1_hat) P1_hat * A1_hat) *
        (globalPrecondInv R1_hat (transformedMatrix W1 A1_hat) P1_hat * A1_hat) ≠
        globalPrecondInv R1_hat (transformedMatrix W1 A1_hat) P1_hat * A1_hat :=
    fun hidem ↦ hRAP_ne (hiff.mp hidem)
  have hEG_not_idem :
      errorPropMatrix A1_hat (globalPrecondInv R1_hat (transformedMatrix W1 A1_hat) P1_hat) *
        errorPropMatrix A1_hat (globalPrecondInv R1_hat (transformedMatrix W1 A1_hat) P1_hat) ≠
        errorPropMatrix A1_hat (globalPrecondInv R1_hat (transformedMatrix W1 A1_hat) P1_hat) := by
    rw [errorPropMatrix_def, ne_eq, idempotent_sub_iff]
    exact hnot_idem
  exact ⟨isSymm_saddlePointMatrix F1_isSymm G1, A1_hat_isUnit, F1_posDef, G1_surj, A1_check_ne,
    RAP1_check_isUnit, RAP1_exact_isUnit, hnot_idem, hEG_not_idem,
    isIdempotent_petrovGalerkin_mul RAP1_exact_isUnit⟩

/-- **Concrete MAC Stokes saddle-point witness for Remark 2**: on the same invertible symmetric
Stokes PLMM system, the coarse-scale Newton solver with approximate coarse Jacobian
`J_approx = \hat{R}\check{A}\hat{P}` satisfies `(\hat{R}\hat{A}\hat{P})⁻¹ J_approx ≠ I` and fails
to annihilate the coarse residual in one step for some `\hat{b}`, whereas the exact coarse
Jacobian `J_exact = \hat{R}\hat{A}\hat{P}` annihilates the coarse residual in one step for every
`\hat{b}`. -/
theorem exists_saddlePoint_plmm_coarseNewton_not_oneStep :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (G : Matrix (Fin 1) (Fin 3) ℝ)
      (e : (Fin 3 ⊕ Fin 1) ≃ (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1))
      (adj : Fin 2 → Fin 1 → Prop) (_ : DecidableRel adj)
      (b_B : ∀ _ : Fin 2, Fin 1 → ℝ),
      let A_hat := saddlePointMatrix F G
      let W : Matrix (Fin 3 ⊕ Fin 1) _ ℝ := permMatrixOfEquiv e
      let A_M := reducedMatrix (Wᵀ * A_hat * W)
      let P_hat := effectiveProlongation W (prolongationP A_M adj b_B)
      let R_hat := effectiveRestriction W (restrictionR A_M b_B)
      let A_check := transformedMatrix W A_hat
      let J_approx := coarseJacobian R_hat A_check P_hat
      let J_exact := coarseJacobian R_hat A_hat P_hat
      A_hat.IsSymm ∧
      IsUnit A_hat ∧
      IsUnit J_approx ∧
      IsUnit J_exact ∧
      J_exact⁻¹ * J_approx ≠ 1 ∧
      (∃ b_hat : (Fin 3 ⊕ Fin 1) → ℝ,
        let r_lin : ((Fin 3 ⊕ Fin 1) → ℝ) → ((Fin 3 ⊕ Fin 1) → ℝ) := fun v ↦ A_hat *ᵥ v - b_hat
        coarseResidual R_hat (r_lin (coarseNewtonStep R_hat P_hat r_lin J_approx 0)) ≠ 0) ∧
      (∀ b_hat : (Fin 3 ⊕ Fin 1) → ℝ,
        let r_lin : ((Fin 3 ⊕ Fin 1) → ℝ) → ((Fin 3 ⊕ Fin 1) → ℝ) := fun v ↦ A_hat *ᵥ v - b_hat
        coarseResidual R_hat (r_lin (coarseNewtonStep R_hat P_hat r_lin J_exact 0)) = 0) := by
  refine ⟨F1, G1, e1, adj1, instDecidableRelAdj1, bB1, ?_⟩
  dsimp only
  let R1_hat := effectiveRestriction W1 (restrictionR (reducedMatrix (W1ᵀ * A1_hat * W1)) bB1)
  let P1_hat := effectiveProlongation W1
    (prolongationP (reducedMatrix (W1ᵀ * A1_hat * W1)) adj1 bB1)
  have hApprox : IsUnit (coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat) := by
    rw [coarseJacobian_def]; exact RAP1_check_isUnit
  have hExact : IsUnit (coarseJacobian R1_hat A1_hat P1_hat) := by
    rw [coarseJacobian_def]; exact RAP1_exact_isUnit
  have hinv_ne :
      (coarseJacobian R1_hat A1_hat P1_hat)⁻¹ *
        coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat ≠ 1 := by
    intro heq
    have hdet : IsUnit (coarseJacobian R1_hat A1_hat P1_hat).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hExact
    have hsame :
        coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat =
          coarseJacobian R1_hat A1_hat P1_hat := by
      calc coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat
          = (coarseJacobian R1_hat A1_hat P1_hat * (coarseJacobian R1_hat A1_hat P1_hat)⁻¹) *
              coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
        _ = coarseJacobian R1_hat A1_hat P1_hat *
              ((coarseJacobian R1_hat A1_hat P1_hat)⁻¹ *
                coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat) := by
            rw [Matrix.mul_assoc]
        _ = coarseJacobian R1_hat A1_hat P1_hat := by rw [heq, Matrix.mul_one]
    rw [coarseJacobian_def, coarseJacobian_def] at hsame
    change Matrix.amgCoarseMatrix _ (transformedMatrix W1 A1_hat) _ =
      Matrix.amgCoarseMatrix _ A1_hat _ at hsame
    rw [RAP1_check_eval, RAP1_exact_eval] at hsame
    have h00 := congr_fun (congr_fun hsame (Sum.inl 0)) (Sum.inl 0)
    norm_num at h00
  have hnot_all :
      ∃ b_hat : (Fin 3 ⊕ Fin 1) → ℝ,
        let r_lin : ((Fin 3 ⊕ Fin 1) → ℝ) → ((Fin 3 ⊕ Fin 1) → ℝ) := fun v ↦ A1_hat *ᵥ v - b_hat
        coarseResidual R1_hat
          (r_lin (coarseNewtonStep R1_hat P1_hat r_lin
            (coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat) 0)) ≠ 0 := by
    by_contra hall
    have hall' : ∀ b_hat : (Fin 3 ⊕ Fin 1) → ℝ,
        let r_lin : ((Fin 3 ⊕ Fin 1) → ℝ) → ((Fin 3 ⊕ Fin 1) → ℝ) := fun v ↦ A1_hat *ᵥ v - b_hat
        coarseResidual R1_hat
          (r_lin (coarseNewtonStep R1_hat P1_hat r_lin
            (coarseJacobian R1_hat (transformedMatrix W1 A1_hat) P1_hat) 0)) = 0 :=
      fun b_hat ↦ by
        dsimp only
        by_contra hne
        exact hall ⟨b_hat, hne⟩
    exact hinv_ne
      ((coarseNewton_oneStep_iff_inv_mul_eq_one hExact hApprox R1_hat_surj).mp hall')
  exact ⟨isSymm_saddlePointMatrix F1_isSymm G1, A1_hat_isUnit, hApprox, hExact, hinv_ne, hnot_all,
    fun b_hat ↦ coarseResidual_coarseNewtonStep_linear_exact hExact b_hat 0⟩

end WitnessOne

end Papers.arxiv_2510_22077

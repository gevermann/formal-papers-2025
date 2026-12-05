module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "Trigonometric Interpolation
   Based Approach for Second Order Fredholm Integro-Differential Equations",
   arXiv:2508.09413 (v1), https://arxiv.org/abs/2508.09413v1. Original paper copyright (c) 2025
   Xiaorong Zou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09413.DiffMatrix

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Algebraic System for Second-Order Fredholm Integro-Differential Equations

This module formalizes under standard Lean axioms the `(M + 1) × (M + 1)` linear algebraic system
`Φ V_e = Ψ` of Algorithm `Alg:FIDE` combining the two general linear boundary conditions, the
spectral-integration discrete ODE equation, the spectral differentiation matrix `A`, and any linear
representation of the discretized integral component `G` in terms of `V_e`.

## Main declarations

* `Papers.arxiv_2508_09413.fideRhsVec`: right-hand side vector `Ψ = (α, (-Θ R)ᵀ, β)ᵀ`.
* `Papers.arxiv_2508_09413.fideBaseMatrix`, `Papers.arxiv_2508_09413.fideColUpdateMatrix`,
  `Papers.arxiv_2508_09413.fideSystemMatrix`, `Papers.arxiv_2508_09413.fideLinearIntegral`:
  system matrix `Φ` (boundary rows `0` and `M`, interior collocation rows `1 ≤ i < M`, and column
  updates `Φ(1:M-1, col) ← Φ(1:M-1, col) + Θ · c`) and linearized integral representation `G(V_e)`.
* `Papers.arxiv_2508_09413.fideSystem_iff_colloc_and_bc`: exact equivalence between the linear
  system `Φ V_e = Ψ` and simultaneous satisfaction of the interior collocation dynamic
  `Z = R + Q ∘ V + P ∘ U + G` and boundary conditions `D · (v_m, u_m, v_{m+n}, u_{m+n})ᵀ = (α, β)ᵀ`.
* `Papers.arxiv_2508_09413.fideSystem_iff_recovered_ansatz`: full equivalence via mode recovery
  between solving `Φ V_e = Ψ` and obtaining an integrated trigonometric ansatz `(a_{-1}, a_0, B)`
  solving the discrete FIDE collocation problem and boundary conditions.
* `Papers.arxiv_2508_09413.existsUnique_ansatz_of_isUnit_det`: existence and uniqueness of the
  trigonometric ansatz whenever `IsUnit Φ.det`.

## Source correspondence

* `IDE_Fredholm.tex` (`arXiv:2508.09413v1`):
  * Subsection 3.3, Algorithm `Alg:FIDE`, Equations (27)–(28) (lines 442–483): `fideRhsVec`,
    `fideBaseMatrix`, `fideColUpdateMatrix`, `fideSystem_iff_colloc_and_bc`,
    `fideSystem_iff_recovered_ansatz`, `existsUnique_ansatz_of_isUnit_det`.

## Source notes

* In `IDE_Fredholm.tex` (`arXiv:2508.09413v1`), lines 448 and 458 contain a harmless prose
  cross-reference typo citing `\ref{eq:ode_discrete_nonlinear}` (Eq. (20)) where the second
  boundary condition Eq. (9) (`\ref{eq:nonlinear_ode_order2:neum_F}`) is intended for the last
  row `M`; the displayed formulas on line 454 and lines 460–478 are exact. (The linear system
  uses the corrected `Θ` and `A` matrices from `AnsatzCollocation` and `DiffMatrix`.)
-/

public section

namespace Papers.arxiv_2508_09413

/-! ### 1. Right-Hand Side Vector `Ψ` and System Matrix `Φ` -/

/-- Right-hand side vector `Ψ = (α, (-Θ R)ᵀ, β)ᵀ` of length `M + 1`. -/
noncomputable def fideRhsVec (M : ℕ) (α β : ℝ) (R : Fin (M - 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun i ↦
    if hi0 : i.1 = 0 then α
    else if hi : i.1 < M then
      -((thetaMatrix M).mulVec R (⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩ :
        Fin (M - 1)))
    else β

/-- Definitional unfolding of `fideRhsVec`. -/
theorem fideRhsVec_def (M : ℕ) (α β : ℝ) (R : Fin (M - 1) → ℝ) : fideRhsVec M α β R = fun i ↦
    if hi0 : i.1 = 0 then α
    else if hi : i.1 < M then
      -((thetaMatrix M).mulVec R (⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩ :
        Fin (M - 1)))
    else β := by rfl

/-- Component formula for `fideRhsVec`. -/
@[simp, grind =]
theorem fideRhsVec_apply (M : ℕ) (α β : ℝ) (R : Fin (M - 1) → ℝ) (i : Fin (M + 1)) :
    fideRhsVec M α β R i =
      if hi0 : i.1 = 0 then α
      else if hi : i.1 < M then
        -((thetaMatrix M).mulVec R (⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩ :
          Fin (M - 1)))
      else β := by rfl

/-- Top entry `Ψ_0 = α`. -/
theorem fideRhsVec_zero (M : ℕ) (α β : ℝ) (R : Fin (M - 1) → ℝ) :
    fideRhsVec M α β R 0 = α := by simp [fideRhsVec_apply]

/-- Bottom entry `Ψ_M = β` when `1 ≤ M`. -/
theorem fideRhsVec_last {M : ℕ} (hM : 1 ≤ M) (α β : ℝ) (R : Fin (M - 1) → ℝ) :
    fideRhsVec M α β R (Fin.last M) = β := by
  simp [fideRhsVec_apply, show M ≠ 0 by omega]

/-- Interior entry `Ψ_{i + 1} = -(Θ R)_i` for `i : Fin (M - 1)`. -/
theorem fideRhsVec_interior {M : ℕ} (α β : ℝ) (R : Fin (M - 1) → ℝ) (i : Fin (M - 1)) :
    fideRhsVec M α β R ⟨i.1 + 1, by omega⟩ = -((thetaMatrix M).mulVec R i) := by
  have hi := i.isLt
  simp [fideRhsVec_apply, (by omega : i.1 + 1 < M)]

/-- Base `(M + 1) × (M + 1)` FIDE linear system matrix `Φ` (Steps 3(a)–3(b) of `Alg:FIDE`),
incorporating the boundary rows `0` and `M` and the interior collocation rows `1 ≤ i < M` for an
integral representation `G = v_0 C_0 + v_M C_M + C_{rest} V`. -/
noncomputable def fideBaseMatrix (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i k ↦
    if hi0 : i.1 = 0 then
      D 0 1 * diffMatrix b M mIdx k + D 0 3 * diffMatrix b M mnIdx k +
        (if k = mIdx then D 0 0 else 0) + (if k = mnIdx then D 0 2 else 0)
    else if hi : i.1 < M then
      let i' : Fin (M - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩
      if hk0 : k.1 = 0 then
        -(((M - i.1 : ℕ) : ℝ) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) +
          (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
            diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ 0) +
          ∑ r : Fin (M - 1), thetaMatrix M i' r * C0 r
      else if hk : k.1 < M then
        let k' : Fin (M - 1) := ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
        (if i' = k' then Real.pi ^ 2 / b ^ 2 else 0) +
          thetaMatrix M i' k' * Q k' +
          (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
            diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ k) +
          ∑ r : Fin (M - 1), thetaMatrix M i' r * Crest r k'
      else
        -((i.1 : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) +
          (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
            diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩
              (Fin.last M)) +
          ∑ r : Fin (M - 1), thetaMatrix M i' r * CM r
    else
      D 1 1 * diffMatrix b M mIdx k + D 1 3 * diffMatrix b M mnIdx k +
        (if k = mIdx then D 1 0 else 0) + (if k = mnIdx then D 1 2 else 0)

/-- Definitional unfolding of `fideBaseMatrix`. -/
theorem fideBaseMatrix_def (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest =
      Matrix.of fun i k ↦
        if hi0 : i.1 = 0 then
          D 0 1 * diffMatrix b M mIdx k + D 0 3 * diffMatrix b M mnIdx k +
            (if k = mIdx then D 0 0 else 0) + (if k = mnIdx then D 0 2 else 0)
        else if hi : i.1 < M then
          let i' : Fin (M - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩
          if hk0 : k.1 = 0 then
            -(((M - i.1 : ℕ) : ℝ) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) +
              (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
                diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ 0) +
              ∑ r : Fin (M - 1), thetaMatrix M i' r * C0 r
          else if hk : k.1 < M then
            let k' : Fin (M - 1) := ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
            (if i' = k' then Real.pi ^ 2 / b ^ 2 else 0) +
              thetaMatrix M i' k' * Q k' +
              (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
                diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ k) +
              ∑ r : Fin (M - 1), thetaMatrix M i' r * Crest r k'
          else
            -((i.1 : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) +
              (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
                diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩
                  (Fin.last M)) +
              ∑ r : Fin (M - 1), thetaMatrix M i' r * CM r
        else
          D 1 1 * diffMatrix b M mIdx k + D 1 3 * diffMatrix b M mnIdx k +
            (if k = mIdx then D 1 0 else 0) + (if k = mnIdx then D 1 2 else 0) := by rfl

/-- Entry formula for `fideBaseMatrix`. -/
@[simp, grind =]
theorem fideBaseMatrix_apply (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (i k : Fin (M + 1)) :
    fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest i k =
      if hi0 : i.1 = 0 then
        D 0 1 * diffMatrix b M mIdx k + D 0 3 * diffMatrix b M mnIdx k +
          (if k = mIdx then D 0 0 else 0) + (if k = mnIdx then D 0 2 else 0)
      else if hi : i.1 < M then
        let i' : Fin (M - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩
        if hk0 : k.1 = 0 then
          -(((M - i.1 : ℕ) : ℝ) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) +
            (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
              diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ 0) +
            ∑ r : Fin (M - 1), thetaMatrix M i' r * C0 r
        else if hk : k.1 < M then
          let k' : Fin (M - 1) := ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
          (if i' = k' then Real.pi ^ 2 / b ^ 2 else 0) +
            thetaMatrix M i' k' * Q k' +
            (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
              diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ k) +
            ∑ r : Fin (M - 1), thetaMatrix M i' r * Crest r k'
        else
          -((i.1 : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) +
            (∑ r : Fin (M - 1), thetaMatrix M i' r * P r *
              diffMatrix b M ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩
                (Fin.last M)) +
            ∑ r : Fin (M - 1), thetaMatrix M i' r * CM r
      else
        D 1 1 * diffMatrix b M mIdx k + D 1 3 * diffMatrix b M mnIdx k +
          (if k = mIdx then D 1 0 else 0) + (if k = mnIdx then D 1 2 else 0) := by rfl

/-- Interior column-update matrix `Φ(1:M-1, colIdx) ← Φ(1:M-1, colIdx) + Θ · c` (Step 3(c) of
`Alg:FIDE`). -/
noncomputable def fideColUpdateMatrix (M : ℕ) (colIdx : Fin (M + 1)) (c : Fin (M - 1) → ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i k ↦
    if hi0 : i.1 = 0 then 0
    else if hi : i.1 < M then
      if k = colIdx then
        (thetaMatrix M).mulVec c
          (⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩ : Fin (M - 1))
      else 0
    else 0

/-- Definitional unfolding of `fideColUpdateMatrix`. -/
theorem fideColUpdateMatrix_def (M : ℕ) (colIdx : Fin (M + 1)) (c : Fin (M - 1) → ℝ) :
    fideColUpdateMatrix M colIdx c = Matrix.of fun i k ↦
      if hi0 : i.1 = 0 then 0
      else if hi : i.1 < M then
        if k = colIdx then
          (thetaMatrix M).mulVec c
            (⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩ : Fin (M - 1))
        else 0
      else 0 := by rfl

/-- Entry formula for `fideColUpdateMatrix`. -/
@[simp, grind =]
theorem fideColUpdateMatrix_apply (M : ℕ) (colIdx : Fin (M + 1)) (c : Fin (M - 1) → ℝ)
    (i k : Fin (M + 1)) :
    fideColUpdateMatrix M colIdx c i k =
      if hi0 : i.1 = 0 then 0
      else if hi : i.1 < M then
        if k = colIdx then
          (thetaMatrix M).mulVec c
            (⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩ : Fin (M - 1))
        else 0
      else 0 := by rfl

/-- Zero vector produces the zero column-update matrix. -/
@[simp]
theorem fideColUpdateMatrix_zero (M : ℕ) (colIdx : Fin (M + 1)) :
    fideColUpdateMatrix M colIdx 0 = 0 := by
  ext i k
  simp [fideColUpdateMatrix_apply]

/-! ### 2. Action of `Φ` on Extended Grid Vectors -/

private lemma mulVec_split_endpoints_ls {M : ℕ} (hM : 1 ≤ M)
    (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (Ve : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    A.mulVec Ve i = A i 0 * Ve 0 +
      (∑ k : Fin (M - 1), A i ⟨k.1 + 1, by omega⟩ * Ve ⟨k.1 + 1, by omega⟩) +
      A i (Fin.last M) * Ve (Fin.last M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero]; rfl

/-- Row `0` of `fideBaseMatrix.mulVec Ve` equals the first linear boundary condition evaluated at
`Ve` and `(diffMatrix b M).mulVec Ve`. -/
theorem fideBaseMatrix_mulVec_zero (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (Ve : Fin (M + 1) → ℝ) :
    (fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest).mulVec Ve 0 =
      D.mulVec ![Ve mIdx, (diffMatrix b M).mulVec Ve mIdx, Ve mnIdx,
        (diffMatrix b M).mulVec Ve mnIdx] 0 := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hrow : ∀ k : Fin (M + 1), fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest 0 k =
      D 0 1 * diffMatrix b M mIdx k + D 0 3 * diffMatrix b M mnIdx k +
        (if k = mIdx then D 0 0 else 0) + (if k = mnIdx then D 0 2 else 0) := fun k ↦ by
    simp [fideBaseMatrix_apply]
  simp_rw [hrow, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec, dotProduct]
  ring

/-- Row `M` of `fideBaseMatrix.mulVec Ve` equals the second linear boundary condition evaluated at
`Ve` and `(diffMatrix b M).mulVec Ve` whenever `1 ≤ M`. -/
theorem fideBaseMatrix_mulVec_last (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (Ve : Fin (M + 1) → ℝ) :
    (fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest).mulVec Ve (Fin.last M) =
      D.mulVec ![Ve mIdx, (diffMatrix b M).mulVec Ve mIdx, Ve mnIdx,
        (diffMatrix b M).mulVec Ve mnIdx] 1 := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hrow : ∀ k : Fin (M + 1), fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest (Fin.last M) k =
      D 1 1 * diffMatrix b M mIdx k + D 1 3 * diffMatrix b M mnIdx k +
        (if k = mIdx then D 1 0 else 0) + (if k = mnIdx then D 1 2 else 0) := fun k ↦ by
    simp [fideBaseMatrix_apply, show M ≠ 0 by omega]
  simp_rw [hrow, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec, dotProduct]
  ring

/-- Row `0` of `fideColUpdateMatrix.mulVec Ve` vanishes. -/
@[simp]
theorem fideColUpdateMatrix_mulVec_zero (M : ℕ) (colIdx : Fin (M + 1)) (c : Fin (M - 1) → ℝ)
    (Ve : Fin (M + 1) → ℝ) :
    (fideColUpdateMatrix M colIdx c).mulVec Ve 0 = 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [fideColUpdateMatrix_apply]

/-- Row `M` of `fideColUpdateMatrix.mulVec Ve` vanishes when `1 ≤ M`. -/
theorem fideColUpdateMatrix_mulVec_last {M : ℕ} (hM : 1 ≤ M) (colIdx : Fin (M + 1))
    (c : Fin (M - 1) → ℝ) (Ve : Fin (M + 1) → ℝ) :
    (fideColUpdateMatrix M colIdx c).mulVec Ve (Fin.last M) = 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun k _ ↦ by
    simp [fideColUpdateMatrix_apply, show M ≠ 0 by omega]

/-- Interior row `i + 1` of `fideColUpdateMatrix.mulVec Ve` equals `Ve colIdx * (Θ c)_i`. -/
theorem fideColUpdateMatrix_mulVec_interior {M : ℕ} (colIdx : Fin (M + 1)) (c : Fin (M - 1) → ℝ)
    (Ve : Fin (M + 1) → ℝ) (i : Fin (M - 1)) :
    (fideColUpdateMatrix M colIdx c).mulVec Ve ⟨i.1 + 1, by omega⟩ =
      Ve colIdx * (thetaMatrix M).mulVec c i := by
  have hi := i.isLt
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ k : Fin (M + 1), fideColUpdateMatrix M colIdx c ⟨i.1 + 1, by omega⟩ k =
      if k = colIdx then (thetaMatrix M).mulVec c i else 0 := fun k ↦ by
    simp [fideColUpdateMatrix_apply, (by omega : i.1 + 1 < M)]
  simp_rw [hrow, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Interior row `i + 1` of `fideBaseMatrix.mulVec Ve` in terms of `V = interiorVec Ve`,
`U = interiorVec (A V_e)`, and `G_base = v_0 C_0 + v_M C_M + C_{rest} V`. -/
theorem fideBaseMatrix_mulVec_interior (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (Ve : Fin (M + 1) → ℝ) (i : Fin (M - 1)) :
    let v₀ := Ve 0
    let vM := Ve (Fin.last M)
    let V := interiorVec Ve
    let U := interiorVec ((diffMatrix b M).mulVec Ve)
    let Gbase := v₀ • C0 + vM • CM + Crest.mulVec V
    (fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest).mulVec Ve ⟨i.1 + 1, by omega⟩ =
      -(((v₀ * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • ((M : ℝ) • onesVec M - modeIdxVec M) +
          ((vM * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • modeIdxVec M -
          (Real.pi ^ 2 / b ^ 2) • V) i +
        (thetaMatrix M).mulVec (hadamardVec Q V + hadamardVec P U + Gbase) i := by
  intro v₀ vM V U Gbase
  have hi := i.isLt
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [mulVec_split_endpoints_ls hM _ Ve ⟨i.1 + 1, by omega⟩]
  have h0 : fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest ⟨i.1 + 1, by omega⟩ 0 =
      -(((M - (i.1 + 1) : ℕ) : ℝ) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) +
        (∑ r : Fin (M - 1),
          thetaMatrix M i r * P r * diffMatrix b M ⟨r.1 + 1, by omega⟩ 0) +
        ∑ r : Fin (M - 1), thetaMatrix M i r * C0 r := by
    simp [fideBaseMatrix_apply, (by omega : i.1 + 1 < M)]
  have hlast : fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest ⟨i.1 + 1, by omega⟩ (Fin.last M) =
      -(((i.1 + 1 : ℕ) : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) +
        (∑ r : Fin (M - 1),
          thetaMatrix M i r * P r * diffMatrix b M ⟨r.1 + 1, by omega⟩ (Fin.last M)) +
        ∑ r : Fin (M - 1), thetaMatrix M i r * CM r := by
    simp [fideBaseMatrix_apply, (by omega : i.1 + 1 < M), show M ≠ 0 by omega]
  have hmid : ∀ k : Fin (M - 1),
      fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      (if i = k then Real.pi ^ 2 / b ^ 2 else 0) +
        thetaMatrix M i k * Q k +
        (∑ r : Fin (M - 1),
          thetaMatrix M i r * P r * diffMatrix b M ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) +
        ∑ r : Fin (M - 1), thetaMatrix M i r * Crest r k := fun k ↦ by
    have hk := k.isLt
    simp [fideBaseMatrix_apply, (by omega : i.1 + 1 < M), (by omega : k.1 + 1 < M)]
  rw [h0, hlast]
  simp_rw [hmid, add_mul, Finset.sum_add_distrib]
  have hdiag : (∑ k : Fin (M - 1), (if i = k then Real.pi ^ 2 / b ^ 2 else 0) * V k) =
      Real.pi ^ 2 / b ^ 2 * V i := by
    simp [ite_mul, zero_mul]
  have hQ : (∑ k : Fin (M - 1), thetaMatrix M i k * Q k * V k) =
      (thetaMatrix M).mulVec (hadamardVec Q V) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [hadamardVec_apply]; ring
  have hP :
      (∑ r : Fin (M - 1), thetaMatrix M i r * P r * diffMatrix b M ⟨r.1 + 1, by omega⟩ 0) * v₀ +
      (∑ k : Fin (M - 1), (∑ r : Fin (M - 1),
          thetaMatrix M i r * P r * diffMatrix b M ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) *
        V k) +
      (∑ r : Fin (M - 1),
        thetaMatrix M i r * P r * diffMatrix b M ⟨r.1 + 1, by omega⟩ (Fin.last M)) * vM =
      (thetaMatrix M).mulVec (hadamardVec P U) i := by
    rw [Matrix.mulVec, dotProduct]
    have hswap : (∑ k : Fin (M - 1), (∑ r : Fin (M - 1),
          thetaMatrix M i r * P r * diffMatrix b M ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) *
        V k) =
        ∑ r : Fin (M - 1), thetaMatrix M i r * P r *
          (∑ k : Fin (M - 1), diffMatrix b M ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * V k) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hadamardVec_apply]
    dsimp only [U]
    rw [interiorVec_apply, mulVec_split_endpoints_ls hM (diffMatrix b M) Ve ⟨r.1 + 1, by omega⟩]
    dsimp only [v₀, vM, V]; simp_rw [interiorVec_apply]; ring
  have hG :
      (∑ r : Fin (M - 1), thetaMatrix M i r * C0 r) * v₀ +
      (∑ k : Fin (M - 1), (∑ r : Fin (M - 1), thetaMatrix M i r * Crest r k) * V k) +
      (∑ r : Fin (M - 1), thetaMatrix M i r * CM r) * vM =
      (thetaMatrix M).mulVec Gbase i := by
    rw [Matrix.mulVec, dotProduct]
    have hswap : (∑ k : Fin (M - 1), (∑ r : Fin (M - 1), thetaMatrix M i r * Crest r k) * V k) =
        ∑ r : Fin (M - 1), thetaMatrix M i r * (Crest.mulVec V r) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Gbase, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlin : -(((M - (i.1 + 1) : ℕ) : ℝ) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * v₀ +
      Real.pi ^ 2 / b ^ 2 * V i +
      -(((i.1 + 1 : ℕ) : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) * vM =
      -(((v₀ * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • ((M : ℝ) • onesVec M - modeIdxVec M) +
          ((vM * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • modeIdxVec M -
          (Real.pi ^ 2 / b ^ 2) • V) i := by
    rw [Nat.cast_sub (by omega : i.1 + 1 ≤ M)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
      modeIdxVec_apply]
    ring
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
  dsimp only [V] at hdiag hQ hP hG hlin ⊢
  simp_rw [interiorVec_apply] at hdiag hQ hP hG hlin
  dsimp only [v₀, vM] at hQ hP hG hlin ⊢
  rw [hdiag]
  linarith [hQ, hP, hG, hlin]

/-! ### 3. Full System Matrix `Φ`, Linearized Integral, and Main Equivalences (`Alg:FIDE`) -/

/-- Full `(M + 1) × (M + 1)` FIDE linear system matrix `Φ` incorporating Steps 3(a)–3(c) of
`Alg:FIDE`: base matrix plus optional column updates at nodes `mIdx` and `mnIdx`. -/
noncomputable def fideSystemMatrix (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM Cm Cmn : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest +
    fideColUpdateMatrix M mIdx Cm + fideColUpdateMatrix M mnIdx Cmn

/-- Definitional unfolding of `fideSystemMatrix`. -/
theorem fideSystemMatrix_def (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM Cm Cmn : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    fideSystemMatrix b M mIdx mnIdx D P Q C0 CM Cm Cmn Crest =
      fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest +
        fideColUpdateMatrix M mIdx Cm + fideColUpdateMatrix M mnIdx Cmn := by rfl

/-- Entry formula for `fideSystemMatrix`. -/
@[simp, grind =]
theorem fideSystemMatrix_apply (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q C0 CM Cm Cmn : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (i k : Fin (M + 1)) :
    fideSystemMatrix b M mIdx mnIdx D P Q C0 CM Cm Cmn Crest i k =
      fideBaseMatrix b M mIdx mnIdx D P Q C0 CM Crest i k +
        fideColUpdateMatrix M mIdx Cm i k + fideColUpdateMatrix M mnIdx Cmn i k := by rfl

/-- Linearized integral vector `G(V_e) = v_0 C_0 + v_M C_M + C_{rest} V + v_m C_m + v_{m+n} C_{m+n}`
on interior collocation nodes `1 ≤ k < M`. -/
def fideLinearIntegral {M : ℕ} (mIdx mnIdx : Fin (M + 1))
    (C0 CM Cm Cmn : Fin (M - 1) → ℝ) (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (Ve : Fin (M + 1) → ℝ) : Fin (M - 1) → ℝ :=
  Ve 0 • C0 + Ve (Fin.last M) • CM + Crest.mulVec (interiorVec Ve) +
    Ve mIdx • Cm + Ve mnIdx • Cmn

/-- Definitional unfolding of `fideLinearIntegral`. -/
theorem fideLinearIntegral_def {M : ℕ} (mIdx mnIdx : Fin (M + 1))
    (C0 CM Cm Cmn : Fin (M - 1) → ℝ) (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (Ve : Fin (M + 1) → ℝ) :
    fideLinearIntegral mIdx mnIdx C0 CM Cm Cmn Crest Ve =
      Ve 0 • C0 + Ve (Fin.last M) • CM + Crest.mulVec (interiorVec Ve) +
        Ve mIdx • Cm + Ve mnIdx • Cmn := by rfl

/-- Component formula for `fideLinearIntegral`. -/
@[simp, grind =]
theorem fideLinearIntegral_apply {M : ℕ} (mIdx mnIdx : Fin (M + 1))
    (C0 CM Cm Cmn : Fin (M - 1) → ℝ) (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (Ve : Fin (M + 1) → ℝ) (k : Fin (M - 1)) :
    fideLinearIntegral mIdx mnIdx C0 CM Cm Cmn Crest Ve k =
      Ve 0 * C0 k + Ve (Fin.last M) * CM k + Crest.mulVec (interiorVec Ve) k +
        Ve mIdx * Cm k + Ve mnIdx * Cmn k := by rfl

/-- Exact equivalence of Algorithm `Alg:FIDE`: for any integrated trigonometric ansatz
`(aNeg1, a₀, B)` on an even grid `M ≥ 2` with `b ≠ 0`, the interior collocation balance
`Z = R + Q ∘ V + P ∘ U + G` (where `G = fideLinearIntegral ... Ve`) and the two linear boundary
conditions at nodes `mIdx, mnIdx` hold simultaneously if and only if the extended grid vector
`V_e` solves the `(M + 1) × (M + 1)` linear system `Φ V_e = Ψ`. -/
theorem fideSystem_iff_colloc_and_bc {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M) (heven : Even M)
    (mIdx mnIdx : Fin (M + 1)) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (P Q R C0 CM Cm Cmn : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B
    let Ue := ansatzDerivExtVec b M a₀ B
    (ansatzSecondDerivVec b M B =
        (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
          fideLinearIntegral mIdx mnIdx C0 CM Cm Cmn Crest Ve ∧
      D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β]) ↔
      (fideSystemMatrix b M mIdx mnIdx D P Q C0 CM Cm Cmn Crest).mulVec Ve =
        fideRhsVec M α β R := by
  intro Ve Ue
  have hM1 : 1 ≤ M := by omega
  have hUe : Ue = (diffMatrix b M).mulVec Ve :=
    ansatzDerivExtVec_eq_diffMatrix_mulVec hb hM heven aNeg1 a₀ B
  have hU_eq : interiorVec Ue = interiorVec ((diffMatrix b M).mulVec Ve) := by rw [← hUe]
  have hcolloc := collocDynamic_iff_discreteODE hb hM1 aNeg1 a₀ B R Q P
    (fideLinearIntegral mIdx mnIdx C0 CM Cm Cmn Crest Ve)
  dsimp only at hcolloc
  have hU_match :
      (fun k : Fin (M - 1) ↦ ansatzDerivExtVec b M a₀ B ⟨k.1 + 1, by omega⟩) =
        interiorVec Ue := by
    ext k; simp [Ue, interiorVec_apply]
  rw [hU_match] at hcolloc
  rw [hcolloc, fideSystemMatrix_def]
  constructor
  · rintro ⟨hode, hbc⟩
    ext idx
    by_cases h0 : idx = 0
    · subst h0
      simp only [Matrix.add_mulVec, Pi.add_apply, fideColUpdateMatrix_mulVec_zero, add_zero,
        fideBaseMatrix_mulVec_zero, fideRhsVec_zero, ← hUe]
      exact congr_fun hbc 0
    · by_cases hlast : idx = Fin.last M
      · subst hlast
        simp only [Matrix.add_mulVec, Pi.add_apply, fideColUpdateMatrix_mulVec_last hM1,
          add_zero, fideBaseMatrix_mulVec_last b hM1, fideRhsVec_last hM1, ← hUe]
        exact congr_fun hbc 1
      · have hpos : 0 < idx.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
        have hlt : idx.1 < M := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ idx.isLt) fun h ↦
          hlast (Fin.ext h)
        let i : Fin (M - 1) := ⟨idx.1 - 1, by omega⟩
        have hidx : (⟨i.1 + 1, by omega⟩ : Fin (M + 1)) = idx := by ext; dsimp [i]; omega
        rw [← hidx]
        simp only [Matrix.add_mulVec, Pi.add_apply,
          fideBaseMatrix_mulVec_interior b hM1, fideColUpdateMatrix_mulVec_interior,
          fideRhsVec_interior, ← hU_eq]
        have hode_i := congr_fun hode i
        rw [fideLinearIntegral_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hode_i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hode_i
        rw [Matrix.mulVec_add, Matrix.mulVec_add]
        simp only [Pi.add_apply]
        linarith
  · intro hsys
    constructor
    · ext i
      have hi_sys := congr_fun hsys ⟨i.1 + 1, by omega⟩
      simp only [Matrix.add_mulVec, Pi.add_apply,
        fideBaseMatrix_mulVec_interior b hM1, fideColUpdateMatrix_mulVec_interior,
        fideRhsVec_interior, ← hU_eq] at hi_sys
      rw [fideLinearIntegral_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.mulVec_add, Matrix.mulVec_add] at hi_sys
      simp only [Pi.add_apply] at hi_sys
      linarith
    · ext j
      fin_cases j
      · have h0 := congr_fun hsys 0
        simp only [Matrix.add_mulVec, Pi.add_apply, fideColUpdateMatrix_mulVec_zero, add_zero,
          fideBaseMatrix_mulVec_zero, fideRhsVec_zero, ← hUe] at h0
        simpa only [Fin.zero_eta, Matrix.cons_val_zero] using h0
      · have hlast := congr_fun hsys (Fin.last M)
        simp only [Matrix.add_mulVec, Pi.add_apply, fideColUpdateMatrix_mulVec_last hM1,
          add_zero, fideBaseMatrix_mulVec_last b hM1, fideRhsVec_last hM1, ← hUe] at hlast
        simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using hlast

/-- Full reconstruction equivalence (Steps 4–5 of `Alg:FIDE`): an extended grid vector `Ve` solves
`Φ V_e = Ψ` if and only if its canonically recovered integrated trigonometric ansatz
`(aNeg1, a₀, B)` satisfies both the interior discrete collocation equation and boundary
conditions, with `ansatzExtVec b M aNeg1 a₀ B = Ve`. -/
theorem fideSystem_iff_recovered_ansatz {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M) (heven : Even M)
    (mIdx mnIdx : Fin (M + 1)) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (P Q R C0 CM Cm Cmn : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (Ve : Fin (M + 1) → ℝ) :
    let a₀ := recoverA0 b (Ve 0) (Ve (Fin.last M))
    let B := recoverModeB b M (Ve 0) a₀ (interiorVec Ve)
    let Ue := ansatzDerivExtVec b M a₀ B
    (fideSystemMatrix b M mIdx mnIdx D P Q C0 CM Cm Cmn Crest).mulVec Ve =
        fideRhsVec M α β R ↔
      (ansatzSecondDerivVec b M B =
          (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
            fideLinearIntegral mIdx mnIdx C0 CM Cm Cmn Crest Ve ∧
        D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β]) := by
  intro a₀ B Ue
  have hrec : ansatzExtVec b M (Ve 0) a₀ B = Ve :=
    ansatzExtVec_recoverModeB hb (by omega) Ve
  have hiff := fideSystem_iff_colloc_and_bc hb hM heven mIdx mnIdx D α β P Q R C0 CM Cm Cmn Crest
    (Ve 0) a₀ B
  dsimp only at hiff
  rw [hrec] at hiff
  exact hiff.symm

/-- Existence and uniqueness of the discrete FIDE trigonometric ansatz whenever the
`(M + 1) × (M + 1)` system matrix `Φ` is nonsingular (`IsUnit Φ.det`). -/
theorem existsUnique_ansatz_of_isUnit_det {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (mIdx mnIdx : Fin (M + 1)) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (P Q R C0 CM Cm Cmn : Fin (M - 1) → ℝ)
    (Crest : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (hdet : IsUnit (fideSystemMatrix b M mIdx mnIdx D P Q C0 CM Cm Cmn Crest).det) :
    ∃! p : ℝ × ℝ × (Fin (M - 1) → ℝ),
      let Ve := ansatzExtVec b M p.1 p.2.1 p.2.2
      let Ue := ansatzDerivExtVec b M p.2.1 p.2.2
      ansatzSecondDerivVec b M p.2.2 =
          (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
            fideLinearIntegral mIdx mnIdx C0 CM Cm Cmn Crest Ve ∧
        D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β] := by
  let Φ := fideSystemMatrix b M mIdx mnIdx D P Q C0 CM Cm Cmn Crest
  let Ψ := fideRhsVec M α β R
  let VeStar : Fin (M + 1) → ℝ := Φ⁻¹.mulVec Ψ
  have hΦmul : Φ.mulVec VeStar = Ψ := by
    dsimp [VeStar]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Φ hdet, Matrix.one_mulVec]
  let aNeg1Star := VeStar 0
  let a₀Star := recoverA0 b (VeStar 0) (VeStar (Fin.last M))
  let BStar := recoverModeB b M aNeg1Star a₀Star (interiorVec VeStar)
  refine ⟨(aNeg1Star, a₀Star, BStar), ?_, ?_⟩
  · have hrec := ansatzExtVec_recoverModeB hb (by omega : 1 ≤ M) VeStar
    dsimp only
    rw [hrec]
    exact (fideSystem_iff_recovered_ansatz hb hM heven mIdx mnIdx D α β P Q R C0 CM Cm Cmn Crest
      VeStar).mp hΦmul
  · rintro ⟨aNeg1, a₀, B⟩ hp
    dsimp only at hp
    have hsol : Φ.mulVec (ansatzExtVec b M aNeg1 a₀ B) = Ψ :=
      (fideSystem_iff_colloc_and_bc hb hM heven mIdx mnIdx D α β P Q R C0 CM Cm Cmn Crest
        aNeg1 a₀ B).mp hp
    have hVe_eq : ansatzExtVec b M aNeg1 a₀ B = VeStar := by
      calc ansatzExtVec b M aNeg1 a₀ B
          = (Φ⁻¹ * Φ).mulVec (ansatzExtVec b M aNeg1 a₀ B) := by
            rw [Matrix.nonsing_inv_mul Φ hdet, Matrix.one_mulVec]
        _ = Φ⁻¹.mulVec Ψ := by rw [← Matrix.mulVec_mulVec, hsol]
        _ = VeStar := rfl
    have haNeg1 : aNeg1 = aNeg1Star := by
      have h0 := congr_fun hVe_eq 0
      simpa [aNeg1Star, ansatzExtVec_apply, ansatzV_collocNode_zero] using h0
    have ha₀ : a₀ = a₀Star := by
      have hrec0 := recoverA0_ansatzV hb (by omega : 1 ≤ M) aNeg1 a₀ B
      have h0 : ansatzV b M aNeg1 a₀ B (collocNode b M 0) = VeStar 0 := by
        simpa [ansatzExtVec_apply] using congr_fun hVe_eq 0
      have hM' : ansatzV b M aNeg1 a₀ B (collocNode b M M) = VeStar (Fin.last M) := by
        simpa [ansatzExtVec_apply] using congr_fun hVe_eq (Fin.last M)
      rw [h0, hM'] at hrec0
      exact hrec0.symm
    have hB : B = BStar := by
      have hrecB := recoverModeB_ansatzV hb (by omega : 1 ≤ M) aNeg1 a₀ B
      rw [hVe_eq, haNeg1, ha₀] at hrecB
      exact hrecB.symm
    exact Prod.ext haNeg1 (Prod.ext ha₀ hB)

end Papers.arxiv_2508_09413

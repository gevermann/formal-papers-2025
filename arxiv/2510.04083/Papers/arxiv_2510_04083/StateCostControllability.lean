module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming
   Hu, "Inverse Continuous-Time Linear Quadratic Regulator: From Control Cost Matrix to Entire
   Cost Reconstruction", arXiv:2510.04083, https://arxiv.org/abs/2510.04083. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04083.Preliminaries
public import PaperLib.LinearAlgebra.Matrix.DuplicationMatrix
public import PaperLib.Optimization.Control.Controllability.Basic

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Kronecker-Lifted Controllability and State/Terminal Cost Solution Spaces

This module formalizes Section 4 (Part 1) of `arXiv:2510.04083v1`
(`jssc-module.tex`, lines 521–670), analyzing the reconstruction of the state cost matrix `Q` and
terminal cost matrix `F` when the control cost matrix `R` is given:

1. **Kronecker-lifted system operators**: the vectorized Lyapunov operator
   `kroneckerLyapOp A = -(A ⊗ₖ 1 + 1 ⊗ₖ A)` (`\tilde{A}`), the lifted input matrix
   `kroneckerInputOp B = 1 ⊗ₖ B` (`\tilde{B}`), the lifted controllability matrix
   `kroneckerCtrlMatrix A B` (`\tilde{\Gamma}_c`), the observability-type matrices
   `kroneckerObsH A B` (`\tilde{H}`) and `kroneckerObsN A B` (`\tilde{N}`), and their
   duplication-reduced forms `kroneckerObsHDup` and `kroneckerObsNDup`, together with their
   vectorization identities and shared nullspaces.
2. **Controllability equivalence (`\label{Proposition:tilde_Gamma_controllability}`)**:
   `(kroneckerCtrlMatrix A B)ᵀ` has full column rank `n * n` (equivalently injective `mulVec`)
   if and only if `(A, B)` is controllable, and `(kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix`
   has full column rank `n * (n + 1) / 2` if and only if `(A, B)` is controllable.
3. **Affine solution spaces for `Q` and `F` (`\label{theorem:GivenR_QF_solution_space}`)**:
   given `(Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f` with `t₀ < t_f` and `K` continuous on
   `[t₀, t_f]`, `problem2aQSolutions A B R F₁ K t₀ t_f` consists of all `Q ≽ 0` of the form
   `Q₁ + ΔQ` with `ΔQ` symmetric and `(kroneckerCtrlMatrix A B)ᵀ *ᵥ ΔQ.vec = 0`, and
   `problem2aFSolutions A B R Q₁ K t₀ t_f` consists of all `F ≽ 0` of the form `F₁ + ΔF` with `ΔF`
   symmetric and `(kroneckerCtrlMatrix A B)ᵀ *ᵥ ΔF.vec = 0`. In particular, controllability of
   `(A, B)` implies singleton uniqueness `{Q₁}` and `{F₁}`.
4. **Concrete `Fin 2` witnesses**: a controllable `Fin 2` system exhibiting full rank and
   singleton recovery, and an uncontrollable `Fin 2` system (`B = diag(1, 0)`) exhibiting rank
   deficiency and multiple positive semidefinite solutions.

## Main declarations

- `Papers.«arxiv-2510.04083».kroneckerLyapOp`, `Papers.«arxiv-2510.04083».kroneckerInputOp`,
  `Papers.«arxiv-2510.04083».kroneckerCtrlMatrix`, `Papers.«arxiv-2510.04083».kroneckerObsH`,
  `Papers.«arxiv-2510.04083».kroneckerObsN`, `Papers.«arxiv-2510.04083».kroneckerObsHDup`,
  `Papers.«arxiv-2510.04083».kroneckerObsNDup`.
- `Papers.«arxiv-2510.04083».kroneckerLyapOp_transpose_mulVec_vec`,
  `Papers.«arxiv-2510.04083».kroneckerInputOp_transpose_mulVec_vec`,
  `Papers.«arxiv-2510.04083».kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2510.04083».ker_kroneckerObsH_eq`,
  `Papers.«arxiv-2510.04083».ker_kroneckerObsN_eq`,
  `Papers.«arxiv-2510.04083».ker_kroneckerObsHDup_eq`,
  `Papers.«arxiv-2510.04083».ker_kroneckerObsNDup_eq`.
- `Papers.«arxiv-2510.04083».injective_kroneckerCtrlMatrix_transpose_mulVec_iff`,
  `Papers.«arxiv-2510.04083».rank_kroneckerCtrlMatrix_transpose_eq_iff`,
  `Papers.«arxiv-2510.04083».injective_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_iff`,
  `Papers.«arxiv-2510.04083».rank_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_eq_iff`.
- `Papers.«arxiv-2510.04083».mem_problem2aQSolutions_iff_fixed_F`,
  `Papers.«arxiv-2510.04083».mem_problem2aFSolutions_iff_fixed_Q`,
  `Papers.«arxiv-2510.04083».problem2aQSolutions_eq_singleton_of_isControllable`,
  `Papers.«arxiv-2510.04083».problem2aFSolutions_eq_singleton_of_isControllable`.
- `Papers.«arxiv-2510.04083».controllable_stateCost_uniqueness_fin2_witness`,
  `Papers.«arxiv-2510.04083».uncontrollable_stateCost_nonuniqueness_fin2_witness`.

## Source correspondence

Corresponds to `arXiv:2510.04083v1`
(`jssc-module.tex`, lines 521–670):
- `\label{equ:matrix_tildeA_tildeB}`, `\label{equ:tilde_H_tilde_N}`,
  `\label{equ:controllability_matrix_constructed_system}`: `kroneckerLyapOp`, `kroneckerInputOp`,
  `kroneckerCtrlMatrix`, `kroneckerObsH`, `kroneckerObsN`, `kroneckerObsHDup`, `kroneckerObsNDup`.
- `\label{equ:vectorization_givenR_deltaP_deltaQ}`, `\label{equ:vectorization_deltaP_deltaQ}`:
  `kroneckerLyapOp_transpose_mulVec_vec`, `kroneckerInputOp_transpose_mulVec_vec`,
  `kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff`, `ker_kroneckerObsH_eq`,
  `ker_kroneckerObsN_eq`, `ker_kroneckerObsHDup_eq`, `ker_kroneckerObsNDup_eq`.
- `\label{Proposition:tilde_Gamma_controllability}`:
  `injective_kroneckerCtrlMatrix_transpose_mulVec_iff`, `rank_kroneckerCtrlMatrix_transpose_eq_iff`,
  `injective_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_iff`,
  `rank_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_eq_iff`.
- `\label{theorem:GivenR_QF_solution_space}`, `\label{equ:GivenR_solution_space_Q}`,
  `\label{equ:GivenR_solution_space_F}`: `mem_problem2aQSolutions_iff_fixed_F`,
  `mem_problem2aFSolutions_iff_fixed_Q`, `problem2aQSolutions_eq_singleton_of_isControllable`,
  `problem2aFSolutions_eq_singleton_of_isControllable`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2510_04083

/-! ### 1. Kronecker-Lifted Operators and Nullspace Identities -/

section KroneckerLiftedOperators

variable {n m : ℕ}

/-- The Kronecker-lifted state matrix `-kroneckerSum A A = -(A ⊗ₖ 1 + 1 ⊗ₖ A)` governing
vectorized matrix Lyapunov dynamics. -/
def kroneckerLyapOp (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  -kroneckerSum A A

/-- Definitional formula for `Papers.«arxiv-2510.04083».kroneckerLyapOp`. -/
theorem kroneckerLyapOp_def (A : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerLyapOp A = -kroneckerSum A A := rfl

@[simp, grind =]
theorem kroneckerLyapOp_apply (A : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n × Fin n) :
    kroneckerLyapOp A r c = -(kroneckerSum A A r c) := rfl

/-- The Kronecker-lifted input matrix `(1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B`. -/
def kroneckerInputOp (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin m) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B

/-- Definitional formula for `Papers.«arxiv-2510.04083».kroneckerInputOp`. -/
theorem kroneckerInputOp_def (B : Matrix (Fin n) (Fin m) ℝ) :
    kroneckerInputOp B = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B := rfl

@[simp, grind =]
theorem kroneckerInputOp_apply (B : Matrix (Fin n) (Fin m) ℝ)
    (r : Fin n × Fin n) (c : Fin n × Fin m) :
    kroneckerInputOp B r c = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B) r c := rfl

/-- The controllability matrix of the Kronecker-lifted system `(kroneckerLyapOp A,
kroneckerInputOp B)` up to horizon `n * n`. -/
def kroneckerCtrlMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n × Fin n) (Fin (n * n) × (Fin n × Fin m)) ℝ :=
  Matrix.of fun r (k, c) ↦ (kroneckerLyapOp A ^ (k : ℕ) * kroneckerInputOp B) r c

/-- Definitional formula for `Papers.«arxiv-2510.04083».kroneckerCtrlMatrix`. -/
theorem kroneckerCtrlMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    kroneckerCtrlMatrix A B =
      Matrix.of fun r (k, c) ↦ (kroneckerLyapOp A ^ (k : ℕ) * kroneckerInputOp B) r c := rfl

@[simp, grind =]
theorem kroneckerCtrlMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (r : Fin n × Fin n) (kc : Fin (n * n) × (Fin n × Fin m)) :
    kroneckerCtrlMatrix A B r kc =
      (kroneckerLyapOp A ^ (kc.1 : ℕ) * kroneckerInputOp B) r kc.2 := rfl

/-- The extended observability-type matrix stacking
`((kroneckerLyapOp A) ^ k * kroneckerInputOp B)ᵀ` for `0 ≤ k ≤ n * n`. -/
def kroneckerObsH (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n * n + 1) × (Fin n × Fin m)) (Fin n × Fin n) ℝ :=
  Matrix.of fun (k, r) c ↦ (kroneckerLyapOp A ^ (k : ℕ) * kroneckerInputOp B) c r

/-- Definitional formula for `Papers.«arxiv-2510.04083».kroneckerObsH`. -/
theorem kroneckerObsH_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    kroneckerObsH A B =
      Matrix.of fun (k, r) c ↦ (kroneckerLyapOp A ^ (k : ℕ) * kroneckerInputOp B) c r := rfl

@[simp, grind =]
theorem kroneckerObsH_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (kr : Fin (n * n + 1) × (Fin n × Fin m)) (c : Fin n × Fin n) :
    kroneckerObsH A B kr c =
      (kroneckerLyapOp A ^ (kr.1 : ℕ) * kroneckerInputOp B) c kr.2 := rfl

/-- The shifted observability-type matrix multiplying `ΔQ.vec` in the differentiated vectorized
trajectory relation. -/
def kroneckerObsN (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n * n + 1) × (Fin n × Fin m)) (Fin n × Fin n) ℝ :=
  Matrix.of fun (k, r) c ↦
    if (k : ℕ) = 0 then 0 else -((kroneckerLyapOp A ^ ((k : ℕ) - 1) * kroneckerInputOp B) c r)

/-- Definitional formula for `Papers.«arxiv-2510.04083».kroneckerObsN`. -/
theorem kroneckerObsN_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    kroneckerObsN A B = Matrix.of fun (k, r) c ↦
      if (k : ℕ) = 0 then 0
      else -((kroneckerLyapOp A ^ ((k : ℕ) - 1) * kroneckerInputOp B) c r) := rfl

@[simp, grind =]
theorem kroneckerObsN_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (kr : Fin (n * n + 1) × (Fin n × Fin m)) (c : Fin n × Fin n) :
    kroneckerObsN A B kr c =
      if (kr.1 : ℕ) = 0 then 0
      else -((kroneckerLyapOp A ^ ((kr.1 : ℕ) - 1) * kroneckerInputOp B) c kr.2) := rfl

/-- Right-multiplication of `kroneckerObsH A B` by the duplication matrix
`duplicationMatrix ℝ (Fin n)`. -/
def kroneckerObsHDup (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n * n + 1) × (Fin n × Fin m)) (HalfVecIdx (Fin n)) ℝ :=
  kroneckerObsH A B * duplicationMatrix ℝ (Fin n)

/-- Definitional formula for `Papers.«arxiv-2510.04083».kroneckerObsHDup`. -/
theorem kroneckerObsHDup_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    kroneckerObsHDup A B = kroneckerObsH A B * duplicationMatrix ℝ (Fin n) := rfl

/-- Right-multiplication of `kroneckerObsN A B` by the duplication matrix
`duplicationMatrix ℝ (Fin n)`. -/
def kroneckerObsNDup (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n * n + 1) × (Fin n × Fin m)) (HalfVecIdx (Fin n)) ℝ :=
  kroneckerObsN A B * duplicationMatrix ℝ (Fin n)

/-- Definitional formula for `Papers.«arxiv-2510.04083».kroneckerObsNDup`. -/
theorem kroneckerObsNDup_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    kroneckerObsNDup A B = kroneckerObsN A B * duplicationMatrix ℝ (Fin n) := rfl

/-- Vectorization identity `(kroneckerLyapOp A)ᵀ *ᵥ X.vec = (-(Aᵀ * X + X * A)).vec`. -/
theorem kroneckerLyapOp_transpose_mulVec_vec (A X : Matrix (Fin n) (Fin n) ℝ) :
    (kroneckerLyapOp A)ᵀ *ᵥ X.vec = (-(Aᵀ * X + X * A)).vec := by
  have hT : (kroneckerLyapOp A)ᵀ = -kroneckerSum Aᵀ Aᵀ := by
    rw [kroneckerLyapOp_def, transpose_neg, transpose_kroneckerSum]
  rw [hT, neg_mulVec, ← vec_add_mul_transpose_eq_kroneckerSum_mulVec, transpose_transpose, vec_neg]

/-- Vectorization identity `(kroneckerInputOp B)ᵀ *ᵥ X.vec = (Bᵀ * X).vec`. -/
theorem kroneckerInputOp_transpose_mulVec_vec (B : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (kroneckerInputOp B)ᵀ *ᵥ X.vec = (Bᵀ * X).vec := by
  have hT : (kroneckerInputOp B)ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Bᵀ := by
    rw [kroneckerInputOp_def, transpose_kronecker, transpose_one]
  rw [hT, kronecker_mulVec_vec, transpose_one, Matrix.mul_one]

private lemma kroneckerCtrlMatrix_transpose_mulVec_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (w : Fin n × Fin n → ℝ)
    (k : Fin (n * n)) (c : Fin n × Fin m) :
    ((kroneckerCtrlMatrix A B)ᵀ *ᵥ w) (k, c) =
      ((kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ (k : ℕ) *ᵥ w)) c := by
  rw [mulVec_mulVec w, ← transpose_pow, ← transpose_mul, mulVec, dotProduct, mulVec,
    dotProduct]
  rfl

/-- Kernel characterization of `(kroneckerCtrlMatrix A B)ᵀ` across all powers `k : ℕ` via
Cayley–Hamilton span reduction. -/
theorem kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (w : Fin n × Fin n → ℝ) :
    (kroneckerCtrlMatrix A B)ᵀ *ᵥ w = 0 ↔
      ∀ k : ℕ, (kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ k *ᵥ w) = 0 := by
  constructor
  · intro hw k
    have hfin : ∀ j : Fin (n * n),
        (kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ (j : ℕ) *ᵥ w) = 0 := fun j ↦ by
      ext c
      rw [← kroneckerCtrlMatrix_transpose_mulVec_apply, hw]
      rfl
    have hspan := Matrix.pow_mem_span_range_card (kroneckerLyapOp A)ᵀ k
    rw [Fintype.card_prod, Fintype.card_fin] at hspan
    refine Submodule.span_induction
      (p := fun M _ ↦ (kroneckerInputOp B)ᵀ *ᵥ (M *ᵥ w) = 0)
      (fun _ hM ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mulVec, mulVec_add, h₁, h₂, add_zero])
      (fun r _ _ hM ↦ by rw [smul_mulVec, mulVec_smul, hM, smul_zero]) hspan
    rcases hM with ⟨j, hj, rfl⟩
    exact hfin ⟨j, Finset.mem_range.mp hj⟩
  · intro h
    ext ⟨k, c⟩
    rw [kroneckerCtrlMatrix_transpose_mulVec_apply, h (k : ℕ)]
    rfl

private lemma kroneckerObsH_mulVec_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (w : Fin n × Fin n → ℝ)
    (k : Fin (n * n + 1)) (c : Fin n × Fin m) :
    (kroneckerObsH A B *ᵥ w) (k, c) =
      ((kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ (k : ℕ) *ᵥ w)) c := by
  rw [mulVec_mulVec w, ← transpose_pow, ← transpose_mul, mulVec, dotProduct, mulVec,
    dotProduct]
  rfl

private lemma kroneckerObsN_mulVec_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (w : Fin n × Fin n → ℝ)
    (k : Fin (n * n + 1)) (c : Fin n × Fin m) :
    (kroneckerObsN A B *ᵥ w) (k, c) =
      if (k : ℕ) = 0 then 0
      else -(((kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ ((k : ℕ) - 1) *ᵥ w)) c) := by
  by_cases hk : (k : ℕ) = 0
  · simp [mulVec, dotProduct, hk]
  · simp only [hk, ↓reduceIte]
    rw [mulVec_mulVec w, ← transpose_pow, ← transpose_mul, mulVec, dotProduct, mulVec,
      dotProduct]
    simp only [kroneckerObsN_apply, transpose_apply, hk, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib]

/-- `kroneckerObsH A B` and `(kroneckerCtrlMatrix A B)ᵀ` share the exact same nullspace. -/
theorem ker_kroneckerObsH_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.ker (kroneckerObsH A B).mulVecLin =
      LinearMap.ker (kroneckerCtrlMatrix A B)ᵀ.mulVecLin := by
  ext w
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hH
    ext ⟨j, c⟩
    have h0 := congrFun hH (j.castSucc, c)
    rw [kroneckerCtrlMatrix_transpose_mulVec_apply]
    simpa only [kroneckerObsH_mulVec_apply, Fin.val_castSucc, Pi.zero_apply] using h0
  · intro hG
    rw [kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff] at hG
    ext ⟨k, c⟩
    rw [kroneckerObsH_mulVec_apply, hG (k : ℕ)]
    rfl

/-- `kroneckerObsN A B` and `(kroneckerCtrlMatrix A B)ᵀ` share the exact same nullspace. -/
theorem ker_kroneckerObsN_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.ker (kroneckerObsN A B).mulVecLin =
      LinearMap.ker (kroneckerCtrlMatrix A B)ᵀ.mulVecLin := by
  ext w
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hN
    ext ⟨k, c⟩
    have h0 := congrFun hN (k.succ, c)
    rw [kroneckerObsN_mulVec_apply] at h0
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at h0
    rw [kroneckerCtrlMatrix_transpose_mulVec_apply, neg_eq_zero.mp h0, Pi.zero_apply]
  · intro hG
    rw [kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff] at hG
    ext ⟨k, c⟩
    rw [kroneckerObsN_mulVec_apply]
    split_ifs with hk0
    · rfl
    · rw [hG ((k : ℕ) - 1)]
      simp

/-- `kroneckerObsHDup A B` and `(kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)` share
the exact same nullspace. -/
theorem ker_kroneckerObsHDup_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.ker (kroneckerObsHDup A B).mulVecLin =
      LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVecLin := by
  ext v
  simp only [kroneckerObsHDup_def, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  have h := SetLike.ext_iff.mp (ker_kroneckerObsH_eq A B) (duplicationMatrix ℝ (Fin n) *ᵥ v)
  simpa only [LinearMap.mem_ker, mulVecLin_apply] using h

/-- `kroneckerObsNDup A B` and `(kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)` share
the exact same nullspace. -/
theorem ker_kroneckerObsNDup_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.ker (kroneckerObsNDup A B).mulVecLin =
      LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVecLin := by
  ext v
  simp only [kroneckerObsNDup_def, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  have h := SetLike.ext_iff.mp (ker_kroneckerObsN_eq A B) (duplicationMatrix ℝ (Fin n) *ᵥ v)
  simpa only [LinearMap.mem_ker, mulVecLin_apply] using h

end KroneckerLiftedOperators

/-! ### 2. Controllability Equivalence for Kronecker-Lifted Matrices -/

section KroneckerControllability

variable {n m : ℕ}

private lemma map_mulVec_re_im_eq_zero {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) (z : β → ℂ)
    (hz : (M.map (algebraMap ℝ ℂ)) *ᵥ z = 0) :
    M *ᵥ (fun j ↦ (z j).re) = 0 ∧ M *ᵥ (fun j ↦ (z j).im) = 0 := by
  constructor <;> ext i
  · have hi := congrArg Complex.re (congrFun hz i)
    simpa [mulVec, dotProduct] using hi
  · have hi := congrArg Complex.im (congrFun hz i)
    simpa [mulVec, dotProduct] using hi

private lemma kronecker_one_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (k : ℕ) :
    (M ⊗ₖ (1 : Matrix ι ι R)) ^ k = (M ^ k) ⊗ₖ (1 : Matrix ι ι R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ih, ← mul_kronecker_mul, ← pow_succ', Matrix.mul_one]

private lemma one_kronecker_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (k : ℕ) :
    ((1 : Matrix ι ι R) ⊗ₖ M) ^ k = (1 : Matrix ι ι R) ⊗ₖ (M ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ih, ← mul_kronecker_mul, Matrix.mul_one, ← pow_succ']

/-- **Full column rank of `(kroneckerCtrlMatrix A B)ᵀ` iff `(A, B)` is controllable**:
`Function.Injective (kroneckerCtrlMatrix A B)ᵀ.mulVec ↔ Matrix.IsControllable A B`. -/
theorem injective_kroneckerCtrlMatrix_transpose_mulVec_iff
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Function.Injective (kroneckerCtrlMatrix A B)ᵀ.mulVec ↔ Matrix.IsControllable A B := by
  constructor
  · intro hinj
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
    let wℂ : Fin n × Fin n → ℂ := fun ij ↦ v ij.1 * v ij.2
    have hwℂ_ne : wℂ ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      intro h0
      exact mul_ne_zero hi₀ hi₀ (congrFun h0 (i₀, i₀))
    have hLyapMap :
        (kroneckerLyapOp A)ᵀ.map φ = -kroneckerSum (Aᵀ.map φ) (Aᵀ.map φ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
        simp [map_apply, transpose_apply, kroneckerLyapOp_apply, kroneckerSum_apply, h1, h2,
          eq_comm]
    have hInMap :
        (kroneckerInputOp B)ᵀ.map φ = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Bᵀ.map φ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h1 : i₁ = j₁ <;>
        simp [map_apply, transpose_apply, kroneckerInputOp_apply, h1, eq_comm]
    have hLyapEig :
        ((kroneckerLyapOp A)ᵀ.map φ) *ᵥ wℂ = (-(lam + lam)) • wℂ := by
      rw [hLyapMap, neg_mulVec,
        Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul hAv hAv, neg_smul]
    have hLyapPow : ∀ k : ℕ,
        (((kroneckerLyapOp A)ᵀ.map φ) ^ k) *ᵥ wℂ = ((-(lam + lam)) ^ k) • wℂ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hLyapEig, smul_smul, mul_comm, pow_succ']
    have hInZero : ((kroneckerInputOp B)ᵀ.map φ) *ᵥ wℂ = 0 := by
      rw [hInMap, Matrix.kronecker_mulVec_mul, hBv]
      ext ij
      simp
    have hAllℂ : ∀ k : ℕ,
        (((kroneckerInputOp B)ᵀ * (kroneckerLyapOp A)ᵀ ^ k).map φ) *ᵥ wℂ = 0 := fun k ↦ by
      have hpow : ((kroneckerLyapOp A)ᵀ ^ k).map φ = ((kroneckerLyapOp A)ᵀ.map φ) ^ k := by
        simpa only [RingHom.mapMatrix_apply] using (φ.mapMatrix.map_pow (kroneckerLyapOp A)ᵀ k)
      have hmap :
          ((kroneckerInputOp B)ᵀ * (kroneckerLyapOp A)ᵀ ^ k).map φ =
            ((kroneckerInputOp B)ᵀ.map φ) * (((kroneckerLyapOp A)ᵀ.map φ) ^ k) := by
        rw [← hpow]
        ext i j
        simp [Matrix.mul_apply, map_sum, map_mul]
      rw [hmap, ← mulVec_mulVec, hLyapPow k, mulVec_smul, hInZero, smul_zero]
    have hReIm : ∀ k : ℕ,
        (kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ k *ᵥ (fun p ↦ (wℂ p).re)) = 0 ∧
        (kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ k *ᵥ (fun p ↦ (wℂ p).im)) = 0 := fun k ↦ by
      simpa only [mulVec_mulVec] using map_mulVec_re_im_eq_zero _ wℂ (hAllℂ k)
    have hwRe : (fun p ↦ (wℂ p).re) = 0 := hinj <| by
      rw [mulVec_zero, kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff]
      exact fun k ↦ (hReIm k).1
    have hwIm : (fun p ↦ (wℂ p).im) = 0 := hinj <| by
      rw [mulVec_zero, kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff]
      exact fun k ↦ (hReIm k).2
    exact hwℂ_ne (funext fun p ↦ Complex.ext (congrFun hwRe p) (congrFun hwIm p))
  · intro hctrl
    rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, mulVecLin_apply,
      kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff] at hw
    let W : Matrix (Fin n) (Fin n) ℝ := (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm w
    have hWvec : W.vec = w := by ext ⟨j, i⟩; exact vecLinearEquiv_symm_apply w i j
    rw [← hWvec] at hw
    open scoped Matrix.Norms.Operator in
    have hexp_zero : ∀ t : ℝ,
        (kroneckerInputOp B)ᵀ *ᵥ
          (NormedSpace.exp ((-t) • (kroneckerLyapOp A)ᵀ) *ᵥ W.vec) = 0 := by
      intro t
      let L : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ →L[ℝ] (Fin n × Fin m → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ (kroneckerInputOp B)ᵀ *ᵥ (X *ᵥ W.vec)
            map_add' := fun X Y ↦ by rw [add_mulVec, mulVec_add]
            map_smul' := fun r X ↦ by rw [smul_mulVec, mulVec_smul, RingHom.id_apply] }
      have hsum := L.hasSum
        (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ((-t) • (kroneckerLyapOp A)ᵀ))
      have hzero_tendsto : Filter.Tendsto
          (fun s : Finset ℕ ↦
            ∑ k ∈ s, L ((NormedSpace.expSeries ℝ _ k) fun _ ↦ (-t) • (kroneckerLyapOp A)ᵀ))
          Filter.atTop (nhds 0) := by
        have h0 : ∀ s : Finset ℕ,
            (∑ k ∈ s,
              L ((NormedSpace.expSeries ℝ _ k) fun _ ↦ (-t) • (kroneckerLyapOp A)ᵀ)) = 0 :=
          fun s ↦ Finset.sum_eq_zero fun k _ ↦ by
            simp only [NormedSpace.expSeries_apply_eq, L, LinearMap.coe_toContinuousLinearMap',
              LinearMap.coe_mk, AddHom.coe_mk, smul_pow, smul_smul, smul_mulVec, mulVec_smul,
              hw k, smul_zero]
        simpa only [h0] using tendsto_const_nhds
      exact tendsto_nhds_unique hsum hzero_tendsto
    have hBexp : ∀ t : ℝ, Bᵀ * NormedSpace.exp (t • Aᵀ) * W = 0 := by
      intro t
      have harg : (-t) • (kroneckerLyapOp A)ᵀ = kroneckerSum (t • Aᵀ) (t • Aᵀ) := by
        rw [kroneckerLyapOp_def, transpose_neg, transpose_kroneckerSum, smul_neg, neg_smul,
          neg_neg, smul_kroneckerSum]
      have hexpK :
          NormedSpace.exp ((-t) • (kroneckerLyapOp A)ᵀ) =
            NormedSpace.exp (t • Aᵀ) ⊗ₖ NormedSpace.exp (t • Aᵀ) := by
        rw [harg, Matrix.exp_kroneckerSum]
      have hvec0 :
          (Bᵀ * (NormedSpace.exp (t • Aᵀ) * W * NormedSpace.exp (t • A))).vec = 0 := by
        have h1 := hexp_zero t
        rw [hexpK, Matrix.kronecker_mulVec_vec, ← Matrix.exp_transpose, transpose_smul,
          transpose_transpose, kroneckerInputOp_transpose_mulVec_vec] at h1
        exact h1
      have hmat0 : Bᵀ * NormedSpace.exp (t • Aᵀ) * W * NormedSpace.exp (t • A) = 0 := by
        simpa only [Matrix.mul_assoc] using vec_inj.mp (hvec0.trans vec_zero.symm)
      have hcomm : Commute (t • A) ((-t) • A) := ((Commute.refl A).smul_left t).smul_right (-t)
      have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
        rw [← Matrix.exp_add_of_commute (t • A) ((-t) • A) hcomm, ← add_smul, add_neg_cancel,
          zero_smul, NormedSpace.exp_zero]
      calc Bᵀ * NormedSpace.exp (t • Aᵀ) * W
          = Bᵀ * NormedSpace.exp (t • Aᵀ) * W *
              (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) := by rw [hinv, Matrix.mul_one]
        _ = (Bᵀ * NormedSpace.exp (t • Aᵀ) * W * NormedSpace.exp (t • A)) *
              NormedSpace.exp ((-t) • A) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hmat0, Matrix.zero_mul]
    have hW0 : W = 0 := by
      ext i j
      have hcol : W.col j = 0 :=
        Matrix.eq_zero_of_transpose_mulVec_exp_smul_eq_zero_on_Ioo hctrl zero_lt_one fun t _ ↦ by
          rw [mulVec_mulVec (W.col j)]
          ext r
          have hr := congrFun₂ (hBexp t) r j
          simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using hr
      simpa [col_apply] using congrFun hcol i
    rw [← hWvec, hW0, vec_zero]

private lemma rank_eq_card_iff_injective_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) :
    M.rank = Fintype.card β ↔ Function.Injective M.mulVec := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at h
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- Rank characterization of controllability: `(kroneckerCtrlMatrix A B)ᵀ.rank = n * n ↔
Matrix.IsControllable A B`. -/
theorem rank_kroneckerCtrlMatrix_transpose_eq_iff
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (kroneckerCtrlMatrix A B)ᵀ.rank = n * n ↔ Matrix.IsControllable A B := by
  rw [← injective_kroneckerCtrlMatrix_transpose_mulVec_iff,
    ← rank_eq_card_iff_injective_mulVec, Fintype.card_prod, Fintype.card_fin]

/-- **Full column rank of `(kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)` iff `(A, B)` is
controllable**. -/
theorem injective_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_iff
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Function.Injective ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVec ↔
      Matrix.IsControllable A B := by
  constructor
  · intro hinj
    rw [Matrix.isControllable_iff_isObservable_transpose_field,
      Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v v
    have hS_symm : S.IsSymm := by
      ext i j
      simp [S, Matrix.vecMulVec_apply, mul_comm]
    have hS_vec : S.vec = fun ij : Fin n × Fin n ↦ v ij.1 * v ij.2 := by
      ext ⟨j, i⟩
      simp [S, Matrix.vecMulVec_apply, mul_comm]
    have hG_S : (kroneckerCtrlMatrix A B)ᵀ *ᵥ S.vec = 0 := by
      rw [kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff]
      intro k
      have hcomm : Commute (Aᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Aᵀ) :=
        Matrix.commute_kronecker_one_one_kronecker Aᵀ Aᵀ
      have hpow :
          (kroneckerLyapOp A)ᵀ ^ k =
            (-1 : ℝ) ^ k •
              ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) • ((Aᵀ ^ j) ⊗ₖ (Aᵀ ^ (k - j))) := by
        have hbase :
            (kroneckerLyapOp A)ᵀ =
              (-1 : ℝ) • (Aᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
                (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Aᵀ) := by
          rw [kroneckerLyapOp_def, transpose_neg, transpose_kroneckerSum, kroneckerSum_def,
            neg_one_smul]
        rw [hbase, smul_pow, hcomm.add_pow]
        refine congrArg ((-1 : ℝ) ^ k • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [kronecker_one_pow, one_kronecker_pow, ← mul_kronecker_mul, Matrix.mul_one,
          Matrix.one_mul, ← Nat.cast_comm]
        symm
        simpa only [map_natCast] using
          Algebra.smul_def (k.choose j : ℝ) ((Aᵀ ^ j) ⊗ₖ (Aᵀ ^ (k - j)))
      rw [hpow, smul_mulVec, mulVec_smul, sum_mulVec, mulVec_sum, smul_eq_zero]
      right
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_mulVec, mulVec_smul, smul_eq_zero]
      right
      have hB_kron :
          (kroneckerInputOp B)ᵀ * ((Aᵀ ^ j) ⊗ₖ (Aᵀ ^ (k - j))) =
            (Aᵀ ^ j) ⊗ₖ (Bᵀ * Aᵀ ^ (k - j)) := by
        rw [kroneckerInputOp_def, transpose_kronecker, transpose_one, ← mul_kronecker_mul,
          Matrix.one_mul]
      rw [mulVec_mulVec S.vec, hB_kron, hS_vec, Matrix.kronecker_mulVec_mul, hv (k - j)]
      ext ij
      simp
    have hvech0 : S.vech = 0 := hinj <| by
      rw [mulVec_zero, ← mulVec_mulVec S.vech, Matrix.duplicationMatrix_mulVec_vech hS_symm,
        hG_S]
    have hS0 : S = 0 := by
      rw [← Matrix.symmOfVech_vech hS_symm, hvech0, Matrix.symmOfVech_zero]
    ext i
    have hii : v i * v i = 0 := by
      simpa [S, Matrix.vecMulVec_apply] using congrFun₂ hS0 i i
    exact mul_self_eq_zero.mp hii
  · intro hctrl
    have h1 := (injective_kroneckerCtrlMatrix_transpose_mulVec_iff A B).mpr hctrl
    have h2 : Function.Injective (duplicationMatrix ℝ (Fin n)).mulVec :=
      Matrix.mulVec_duplicationMatrix_injective
    have hcomp :
        ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVec =
          (kroneckerCtrlMatrix A B)ᵀ.mulVec ∘ (duplicationMatrix ℝ (Fin n)).mulVec := by
      ext v
      simp [mulVec_mulVec]
    rw [hcomp]
    exact h1.comp h2

/-- Rank characterization of controllability via the duplication matrix:
`((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).rank = n * (n + 1) / 2 ↔
Matrix.IsControllable A B`. -/
theorem rank_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_eq_iff
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).rank = n * (n + 1) / 2 ↔
      Matrix.IsControllable A B := by
  rw [← injective_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_iff,
    ← rank_eq_card_iff_injective_mulVec, card_halfVecIdx_fin]

end KroneckerControllability

/-! ### 3. Affine Solution Spaces for State and Terminal Costs (Theorem 3) -/

section StateAndTerminalCostSpaces

variable {n m : ℕ}

private lemma isBackwardSylvesterOn_of_isGeneratedFeedback
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hGen : IsGeneratedFeedback A B Q F R K t₀ t_f) :
    IsBackwardSylvesterOn A Q B K (matrixDRESol A B Q R F t₀ t_f) t₀ t_f := by
  classical
  rcases isGeneratedFeedback_iff.mp hGen with ⟨hQ, hF, hR, hEq⟩
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hPdre := isMatrixDREOn_matrixDRESol (A := A) (B := B) ht hQ hR hF
  rw [isBackwardSylvesterOn_iff]
  intro t ht_mem
  have hKt : R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t = -K t := by
    have hmul := congrArg (R⁻¹ * ·) (hEq t ht_mem)
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R⁻¹ R (K t),
      Matrix.nonsing_inv_mul _ hRunit, Matrix.one_mul] at hmul
    rw [Matrix.mul_assoc, hmul]
  open scoped Matrix.Norms.Elementwise in
  refine (hPdre t ht_mem).congr_deriv ?_
  rw [matrixDRERHS_def]
  have hquad :
      matrixDRESol A B Q R F t₀ t_f t * B * R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t =
        -(matrixDRESol A B Q R F t₀ t_f t * (B * K t)) := by
    calc matrixDRESol A B Q R F t₀ t_f t * B * R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t
        = matrixDRESol A B Q R F t₀ t_f t * B *
            (R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t) := by simp only [Matrix.mul_assoc]
      _ = -(matrixDRESol A B Q R F t₀ t_f t * (B * K t)) := by
            rw [hKt]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
  rw [hquad, Matrix.mul_add]
  abel

private lemma diff_vec_ode_of_isGeneratedFeedback
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q₁ Q₂ F₁ F₂ : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hGen₁ : IsGeneratedFeedback A B Q₁ F₁ R K t₀ t_f)
    (hGen₂ : IsGeneratedFeedback A B Q₂ F₂ R K t₀ t_f) :
    let y : ℝ → Fin n × Fin n → ℝ := fun t ↦
      (matrixDRESol A B Q₂ R F₂ t₀ t_f t - matrixDRESol A B Q₁ R F₁ t₀ t_f t).vec
    y t_f = (F₂ - F₁).vec ∧
      (∀ t ∈ Icc t₀ t_f, (kroneckerInputOp B)ᵀ *ᵥ y t = 0) ∧
      (∀ t ∈ Icc t₀ t_f,
        HasDerivWithinAt y ((kroneckerLyapOp A)ᵀ *ᵥ y t - (Q₂ - Q₁).vec) (Icc t₀ t_f) t) := by
  intro y
  rcases isGeneratedFeedback_iff.mp hGen₁ with ⟨hQ₁, hF₁, hR, hEq₁⟩
  rcases isGeneratedFeedback_iff.mp hGen₂ with ⟨hQ₂, hF₂, _, hEq₂⟩
  have hSylv₁ := isBackwardSylvesterOn_of_isGeneratedFeedback ht hGen₁
  have hSylv₂ := isBackwardSylvesterOn_of_isGeneratedFeedback ht hGen₂
  refine ⟨by simp [y], fun t ht_mem ↦ ?_, fun t ht_mem ↦ ?_⟩
  · have hBt :
        Bᵀ * (matrixDRESol A B Q₂ R F₂ t₀ t_f t - matrixDRESol A B Q₁ R F₁ t₀ t_f t) = 0 := by
      rw [Matrix.mul_sub, hEq₂ t ht_mem, hEq₁ t ht_mem, sub_self]
    simp only [y, kroneckerInputOp_transpose_mulVec_vec, hBt, vec_zero]
  · open scoped Matrix.Norms.Elementwise in
    let vecCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n × Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.vec
          map_add' := vec_add
          map_smul' := fun r X ↦ by rw [vec_smul, RingHom.id_apply] }
    have hdiff_deriv := (hSylv₂ t ht_mem).sub (hSylv₁ t ht_mem)
    have hcomp :
        HasDerivWithinAt y
          (vecCLM (-(Aᵀ * matrixDRESol A B Q₂ R F₂ t₀ t_f t) -
              matrixDRESol A B Q₂ R F₂ t₀ t_f t * (A + B * K t) - Q₂ -
            (-(Aᵀ * matrixDRESol A B Q₁ R F₁ t₀ t_f t) -
              matrixDRESol A B Q₁ R F₁ t₀ t_f t * (A + B * K t) - Q₁)))
          (Icc t₀ t_f) t :=
      HasFDerivAt.comp_hasDerivWithinAt t vecCLM.hasFDerivAt hdiff_deriv
    refine hcomp.congr_deriv ?_
    set ΔP := matrixDRESol A B Q₂ R F₂ t₀ t_f t - matrixDRESol A B Q₁ R F₁ t₀ t_f t
    have hΔP_symm : ΔP.IsSymm :=
      (isSymm_matrixDRESol ht hQ₂ hR hF₂ t ht_mem).sub
        (isSymm_matrixDRESol ht hQ₁ hR hF₁ t ht_mem)
    have hBtΔP : Bᵀ * ΔP = 0 := by
      rw [Matrix.mul_sub, hEq₂ t ht_mem, hEq₁ t ht_mem, sub_self]
    have hΔPB : ΔP * B = 0 := by
      rw [← transpose_inj, transpose_mul, hΔP_symm.eq, hBtΔP, transpose_zero]
    have hmat_eq :
        (-(Aᵀ * matrixDRESol A B Q₂ R F₂ t₀ t_f t) -
            matrixDRESol A B Q₂ R F₂ t₀ t_f t * (A + B * K t) - Q₂) -
          (-(Aᵀ * matrixDRESol A B Q₁ R F₁ t₀ t_f t) -
            matrixDRESol A B Q₁ R F₁ t₀ t_f t * (A + B * K t) - Q₁) =
          -(Aᵀ * ΔP + ΔP * A) - (Q₂ - Q₁) := by
      have hBK : ΔP * (B * K t) = 0 := by rw [← Matrix.mul_assoc, hΔPB, Matrix.zero_mul]
      calc (-(Aᵀ * matrixDRESol A B Q₂ R F₂ t₀ t_f t) -
              matrixDRESol A B Q₂ R F₂ t₀ t_f t * (A + B * K t) - Q₂) -
            (-(Aᵀ * matrixDRESol A B Q₁ R F₁ t₀ t_f t) -
              matrixDRESol A B Q₁ R F₁ t₀ t_f t * (A + B * K t) - Q₁)
          = -(Aᵀ * ΔP) - ΔP * (A + B * K t) - (Q₂ - Q₁) := by
              simp only [ΔP, Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = -(Aᵀ * ΔP + ΔP * A) - (Q₂ - Q₁) := by
              rw [Matrix.mul_add, hBK, add_zero]; abel
    change vecCLM _ = _
    rw [hmat_eq]
    change (-(Aᵀ * ΔP + ΔP * A) - (Q₂ - Q₁)).vec = _
    rw [vec_sub, kroneckerLyapOp_transpose_mulVec_vec]

private lemma eqOn_Icc_of_eqOn_Ioo_real
    {f g : ℝ → ℝ} {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (hf : ContinuousOn f (Icc t₀ t_f)) (hg : ContinuousOn g (Icc t₀ t_f))
    (h : EqOn f g (Ioo t₀ t_f)) : EqOn f g (Icc t₀ t_f) := by
  have hclosed : IsClosed { t ∈ Icc t₀ t_f | f t - g t = 0 } :=
    (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : Icc t₀ t_f ⊆ { t ∈ Icc t₀ t_f | f t - g t = 0 } := by
    nth_rw 1 [← closure_Ioo ht.ne]
    exact hclosed.closure_subset_iff.mpr fun t ht' ↦
      ⟨Ioo_subset_Icc_self ht', sub_eq_zero.mpr (h ht')⟩
  intro t ht'
  exact sub_eq_zero.mp (hsub ht').2

private noncomputable def rowCLM {p q : Type*} [Fintype p] (N : Matrix q p ℝ) (i : q) :
    (p → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (N *ᵥ v) i
      map_add' := fun u v ↦ by rw [mulVec_add, Pi.add_apply]
      map_smul' := fun r v ↦ by rw [mulVec_smul, Pi.smul_apply, RingHom.id_apply] }

private lemma hasDerivAt_mulVec_apply {p q : Type*} [Fintype p]
    (N : Matrix q p ℝ) {y : ℝ → p → ℝ} {dy : p → ℝ} {t : ℝ}
    (hy : HasDerivAt y dy t) (i : q) :
    HasDerivAt (fun s ↦ (N *ᵥ y s) i) ((N *ᵥ dy) i) t :=
  (rowCLM N i).hasFDerivAt.comp_hasDerivAt t hy

private lemma continuousOn_mulVec_apply {p q : Type*} [Fintype p]
    (N : Matrix q p ℝ) {y : ℝ → p → ℝ} {s : Set ℝ}
    (hy : ContinuousOn y s) (i : q) :
    ContinuousOn (fun t ↦ (N *ᵥ y t) i) s :=
  (rowCLM N i).continuous.comp_continuousOn hy

private lemma deriv_iter_const_inhomog {p q : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} {C : Matrix q p ℝ} {b : p → ℝ}
    {y : ℝ → p → ℝ} {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (hy0 : y t_f = 0)
    (hy_deriv : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt y (M *ᵥ y t - b) (Icc t₀ t_f) t)
    (hy_obs : ∀ t ∈ Icc t₀ t_f, C *ᵥ y t = 0) :
    ∀ k : ℕ, C *ᵥ (M ^ k *ᵥ b) = 0 ∧ ∀ t ∈ Icc t₀ t_f, C *ᵥ (M ^ (k + 1) *ᵥ y t) = 0 := by
  have hy_cont : ContinuousOn y (Icc t₀ t_f) :=
    fun t ht_mem ↦ (hy_deriv t ht_mem).continuousWithinAt
  have hstep : ∀ (N : Matrix q p ℝ),
      (∀ t ∈ Icc t₀ t_f, N *ᵥ y t = 0) →
      N *ᵥ b = 0 ∧ ∀ t ∈ Icc t₀ t_f, (N * M) *ᵥ y t = 0 := by
    intro N hN
    have hIoo : ∀ i : q, ∀ t ∈ Ioo t₀ t_f, ((N * M) *ᵥ y t - N *ᵥ b) i = 0 := by
      intro i t ht_mem
      have hd1 : HasDerivAt (fun s ↦ (N *ᵥ y s) i) ((N *ᵥ (M *ᵥ y t - b)) i) t :=
        hasDerivAt_mulVec_apply N
          ((hy_deriv t (Ioo_subset_Icc_self ht_mem)).hasDerivAt (Icc_mem_nhds ht_mem.1 ht_mem.2)) i
      have hd0 : HasDerivAt (fun s ↦ (N *ᵥ y s) i) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs ↦
            congrFun (hN s (Ioo_subset_Icc_self hs)) i)
      have heq := hd1.unique hd0
      rwa [mulVec_sub, mulVec_mulVec] at heq
    have hIcc : ∀ t ∈ Icc t₀ t_f, (N * M) *ᵥ y t - N *ᵥ b = 0 := by
      intro t ht_mem
      ext i
      have hcont_f : ContinuousOn (fun s ↦ ((N * M) *ᵥ y s - N *ᵥ b) i) (Icc t₀ t_f) :=
        (continuousOn_mulVec_apply (N * M) hy_cont i).sub continuousOn_const
      exact eqOn_Icc_of_eqOn_Ioo_real ht hcont_f continuousOn_const (hIoo i) ht_mem
    have hNb : N *ᵥ b = 0 := by
      have htf := hIcc t_f ⟨ht.le, le_rfl⟩
      rw [hy0, mulVec_zero, zero_sub, neg_eq_zero] at htf
      exact htf
    refine ⟨hNb, fun t ht_mem ↦ ?_⟩
    have h2 := hIcc t ht_mem
    rwa [hNb, sub_zero] at h2
  intro k
  induction k with
  | zero =>
    obtain ⟨hCb, h1⟩ := hstep C hy_obs
    exact ⟨by simpa using hCb, fun t ht_mem ↦ by
      rw [pow_one, mulVec_mulVec (y t) C M]
      exact h1 t ht_mem⟩
  | succ k ih =>
    obtain ⟨hCb, hnext⟩ := hstep (C * M ^ (k + 1)) fun t ht_mem ↦ by
      rw [← mulVec_mulVec (y t) C (M ^ (k + 1))]
      exact ih.2 t ht_mem
    refine ⟨by rwa [← mulVec_mulVec b C (M ^ (k + 1))] at hCb, fun t ht_mem ↦ ?_⟩
    have h3 := hnext t ht_mem
    rwa [Matrix.mul_assoc, ← pow_succ, ← mulVec_mulVec (y t) C (M ^ (k + 1 + 1))] at h3

private lemma deriv_iter_homog {p q : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} {C : Matrix q p ℝ}
    {y : ℝ → p → ℝ} {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (hy_deriv : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt y (M *ᵥ y t) (Icc t₀ t_f) t)
    (hy_obs : ∀ t ∈ Icc t₀ t_f, C *ᵥ y t = 0) :
    ∀ k : ℕ, C *ᵥ (M ^ k *ᵥ y t_f) = 0 := by
  have hy_cont : ContinuousOn y (Icc t₀ t_f) :=
    fun t ht_mem ↦ (hy_deriv t ht_mem).continuousWithinAt
  have hobs_all : ∀ k : ℕ, ∀ t ∈ Icc t₀ t_f, C *ᵥ (M ^ k *ᵥ y t) = 0 := by
    intro k
    induction k with
    | zero => simpa using hy_obs
    | succ k ih =>
      have hIoo : ∀ i : q, ∀ t ∈ Ioo t₀ t_f, (C *ᵥ (M ^ (k + 1) *ᵥ y t)) i = 0 := by
        intro i t ht_mem
        have hd1 : HasDerivAt (fun s ↦ ((C * M ^ k) *ᵥ y s) i)
            (((C * M ^ k) *ᵥ (M *ᵥ y t)) i) t :=
          hasDerivAt_mulVec_apply (C * M ^ k)
            ((hy_deriv t (Ioo_subset_Icc_self ht_mem)).hasDerivAt
              (Icc_mem_nhds ht_mem.1 ht_mem.2)) i
        have hd0 : HasDerivAt (fun s ↦ ((C * M ^ k) *ᵥ y s) i) 0 t :=
          (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs ↦ by
              dsimp only
              rw [← mulVec_mulVec (y s) C (M ^ k)]
              exact congrFun (ih s (Ioo_subset_Icc_self hs)) i)
        have heq := hd1.unique hd0
        rwa [mulVec_mulVec (y t) (C * M ^ k) M, Matrix.mul_assoc, ← pow_succ,
          ← mulVec_mulVec (y t) C (M ^ (k + 1))] at heq
      intro t ht_mem
      ext i
      have hIoo' : EqOn (fun s ↦ ((C * M ^ (k + 1)) *ᵥ y s) i) (fun _ ↦ (0 : ℝ)) (Ioo t₀ t_f) := by
        intro s hs
        dsimp only
        rw [← mulVec_mulVec (y s) C (M ^ (k + 1))]
        exact hIoo i s hs
      have hval := eqOn_Icc_of_eqOn_Ioo_real ht
        (continuousOn_mulVec_apply (C * M ^ (k + 1)) hy_cont i)
        continuousOn_const hIoo' ht_mem
      dsimp only at hval
      rw [← mulVec_mulVec (y t) C (M ^ (k + 1))] at hval
      exact hval
  exact fun k ↦ hobs_all k t_f ⟨ht.le, le_rfl⟩

private def ctrlNullSymmSubmodule (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { X | X.IsSymm ∧ (kroneckerCtrlMatrix A B)ᵀ *ᵥ X.vec = 0 }
  zero_mem' := ⟨isSymm_zero, by simp⟩
  add_mem' {X Y} hX hY := ⟨hX.1.add hY.1, by rw [vec_add, mulVec_add, hX.2, hY.2, add_zero]⟩
  smul_mem' c {X} hX := ⟨hX.1.smul c, by rw [vec_smul, mulVec_smul, hX.2, smul_zero]⟩

private lemma ctrlNullSymmSubmodule_mul_B_eq_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ ctrlNullSymmSubmodule A B) :
    Bᵀ * X = 0 ∧ X * B = 0 := by
  have hk0 := (kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff A B X.vec).mp hX.2 0
  rw [pow_zero, one_mulVec, kroneckerInputOp_transpose_mulVec_vec] at hk0
  have hBtX : Bᵀ * X = 0 := vec_inj.mp (hk0.trans vec_zero.symm)
  have hXB : X * B = 0 := by
    rw [← transpose_inj, transpose_mul, hX.1.eq, hBtX, transpose_zero]
  exact ⟨hBtX, hXB⟩

private lemma lyap_mem_ctrlNullSymmSubmodule {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ ctrlNullSymmSubmodule A B) :
    Aᵀ * X + X * A ∈ ctrlNullSymmSubmodule A B := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hX.1.eq, add_comm]
  · rw [kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff]
    intro k
    have hneg := (kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff A B X.vec).mp hX.2 (k + 1)
    rw [pow_succ, ← mulVec_mulVec X.vec ((kroneckerLyapOp A)ᵀ ^ k) (kroneckerLyapOp A)ᵀ] at hneg
    rw [kroneckerLyapOp_transpose_mulVec_vec, vec_neg, mulVec_neg, mulVec_neg,
      neg_eq_zero] at hneg
    exact hneg

private lemma isGeneratedFeedback_add_of_mem_ctrlNull
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q₁ F₁ ΔQ ΔF : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hGen₁ : IsGeneratedFeedback A B Q₁ F₁ R K t₀ t_f)
    (hQ₂ : (Q₁ + ΔQ).PosSemidef) (hF₂ : (F₁ + ΔF).PosSemidef)
    (hΔQ : ΔQ ∈ ctrlNullSymmSubmodule A B) (hΔF : ΔF ∈ ctrlNullSymmSubmodule A B) :
    IsGeneratedFeedback A B (Q₁ + ΔQ) (F₁ + ΔF) R K t₀ t_f := by
  rcases isGeneratedFeedback_iff.mp hGen₁ with ⟨_, _, hR, hEq₁⟩
  let W := ctrlNullSymmSubmodule A B
  let lyapW : W →ₗ[ℝ] W :=
    { toFun := fun X ↦ ⟨Aᵀ * X.1 + X.1 * A, lyap_mem_ctrlNullSymmSubmodule X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]; abel)
      map_smul' := fun c X ↦ Subtype.ext (by
        simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
          smul_add]) }
  open scoped Matrix.Norms.Elementwise in
  let lyapCLM : W →L[ℝ] W := LinearMap.toContinuousLinearMap lyapW
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨Y, hY0, hY_deriv, -⟩ := ODE.exists_hasDerivWithinAt_linear_Icc (sub_nonneg.mpr ht)
    (continuousOn_const (c := lyapCLM)) (continuousOn_const (c := (⟨ΔQ, hΔQ⟩ : W)))
    (⟨ΔF, hΔF⟩ : W)
  let ΔP : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (Y (t_f - t)).1
  have hΔP_end : ΔP t_f = ΔF := by simp [ΔP, hY0]
  have hΔP_sylv : IsBackwardSylvesterOn A ΔQ B K ΔP t₀ t_f := by
    rw [isBackwardSylvesterOn_iff]
    intro t ht_mem
    have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc t₀ t_f) (Icc 0 (t_f - t₀)) :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hd : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc t₀ t_f) t :=
      (HasDerivAt.hasDerivWithinAt ((hasDerivAt_id' t).const_sub t_f)).congr_deriv (by ring)
    open scoped Matrix.Norms.Elementwise in
    let inclCLM : W →L[ℝ] Matrix (Fin n) (Fin n) ℝ := W.subtype.toContinuousLinearMap
    have hcomp := HasFDerivAt.comp_hasDerivWithinAt t inclCLM.hasFDerivAt
      ((hY_deriv (t_f - t) (hmaps ht_mem)).scomp t hd hmaps)
    refine hcomp.congr_deriv ?_
    have hΔPB : ΔP t * B = 0 := (ctrlNullSymmSubmodule_mul_B_eq_zero (Y (t_f - t)).2).2
    have hBK : ΔP t * (B * K t) = 0 := by rw [← Matrix.mul_assoc, hΔPB, Matrix.zero_mul]
    change ((-1 : ℝ) • (Aᵀ * ΔP t + ΔP t * A + ΔQ)) =
      -(Aᵀ * ΔP t) - ΔP t * (A + B * K t) - ΔQ
    rw [neg_one_smul, Matrix.mul_add, hBK, add_zero]
    abel
  let P₁ := matrixDRESol A B Q₁ R F₁ t₀ t_f
  let P₂ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ P₁ t + ΔP t
  have hP₂_end : P₂ t_f = F₁ + ΔF := by simp [P₂, P₁, hΔP_end]
  have hP₂_sylv : IsBackwardSylvesterOn A (Q₁ + ΔQ) B K P₂ t₀ t_f := by
    have hSylv₁ := isBackwardSylvesterOn_of_isGeneratedFeedback ht hGen₁
    rw [isBackwardSylvesterOn_iff]
    intro t ht_mem
    open scoped Matrix.Norms.Elementwise in
    refine HasDerivWithinAt.congr_deriv ((hSylv₁ t ht_mem).add (hΔP_sylv t ht_mem)) ?_
    simp only [P₂, Matrix.mul_add, Matrix.add_mul]
    abel
  have hP₂_eq : ∀ t ∈ Icc t₀ t_f, Bᵀ * P₂ t = -R * K t := fun t ht_mem ↦ by
    have hBtΔP : Bᵀ * ΔP t = 0 := (ctrlNullSymmSubmodule_mul_B_eq_zero (Y (t_f - t)).2).1
    simp only [P₂, Matrix.mul_add, hBtΔP, add_zero]
    exact hEq₁ t ht_mem
  have heq_dre := eqOn_matrixDRESol_of_isBackwardSylvesterOn ht hQ₂ hR hF₂
    hP₂_sylv hP₂_eq hP₂_end
  refine ⟨hQ₂, hF₂, hR, fun t ht_mem ↦ ?_⟩
  rw [← heq_dre ht_mem, hP₂_eq t ht_mem]

/-- **Characterization of the `Q`-solution space for fixed `(R, F₁)`**:
assuming `t₀ < t_f`, `K` continuous on `[t₀, t_f]`, and
`(Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f`, `Q ∈ problem2aQSolutions A B R F₁ K t₀ t_f` holds if
and only if `Q ≽ 0` and `Q = Q₁ + ΔQ` for some symmetric `ΔQ` with
`(kroneckerCtrlMatrix A B)ᵀ *ᵥ ΔQ.vec = 0`. -/
theorem mem_problem2aQSolutions_iff_fixed_F
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q₁ F₁ Q : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (_hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hQF₁ : (Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f) :
    Q ∈ problem2aQSolutions A B R F₁ K t₀ t_f ↔
      Q.PosSemidef ∧
        ∃ ΔQ : Matrix (Fin n) (Fin n) ℝ,
          Q = Q₁ + ΔQ ∧ ΔQ.IsSymm ∧ (kroneckerCtrlMatrix A B)ᵀ *ᵥ ΔQ.vec = 0 := by
  rw [mem_problem2bSolutions_iff] at hQF₁
  rw [mem_problem2aQSolutions_iff]
  constructor
  · intro hGen
    have hQ : Q.PosSemidef := (isGeneratedFeedback_iff.mp hGen).1
    have hQ₁ : Q₁.PosSemidef := (isGeneratedFeedback_iff.mp hQF₁).1
    refine ⟨hQ, Q - Q₁, (add_sub_cancel Q₁ Q).symm,
      hQ.isHermitian.isSymm.sub hQ₁.isHermitian.isSymm, ?_⟩
    obtain ⟨hy0, hy_obs, hy_deriv⟩ := diff_vec_ode_of_isGeneratedFeedback ht.le hQF₁ hGen
    rw [sub_self, vec_zero] at hy0
    rw [kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff]
    exact fun k ↦ (deriv_iter_const_inhomog ht hy0 hy_deriv hy_obs k).1
  · rintro ⟨hQ, ΔQ, rfl, hΔQ_symm, hΔQ_ker⟩
    have hF₁ : F₁.PosSemidef := (isGeneratedFeedback_iff.mp hQF₁).2.1
    simpa only [add_zero] using isGeneratedFeedback_add_of_mem_ctrlNull ht.le hQF₁
      hQ (by simpa only [add_zero] using hF₁) ⟨hΔQ_symm, hΔQ_ker⟩ (zero_mem _)

/-- **Characterization of the `F`-solution space for fixed `(R, Q₁)`**:
assuming `t₀ < t_f`, `K` continuous on `[t₀, t_f]`, and
`(Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f`, `F ∈ problem2aFSolutions A B R Q₁ K t₀ t_f` holds if
and only if `F ≽ 0` and `F = F₁ + ΔF` for some symmetric `ΔF` with
`(kroneckerCtrlMatrix A B)ᵀ *ᵥ ΔF.vec = 0`. -/
theorem mem_problem2aFSolutions_iff_fixed_Q
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q₁ F₁ F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (_hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hQF₁ : (Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f) :
    F ∈ problem2aFSolutions A B R Q₁ K t₀ t_f ↔
      F.PosSemidef ∧
        ∃ ΔF : Matrix (Fin n) (Fin n) ℝ,
          F = F₁ + ΔF ∧ ΔF.IsSymm ∧ (kroneckerCtrlMatrix A B)ᵀ *ᵥ ΔF.vec = 0 := by
  rw [mem_problem2bSolutions_iff] at hQF₁
  rw [mem_problem2aFSolutions_iff]
  constructor
  · intro hGen
    have hF : F.PosSemidef := (isGeneratedFeedback_iff.mp hGen).2.1
    have hF₁ : F₁.PosSemidef := (isGeneratedFeedback_iff.mp hQF₁).2.1
    refine ⟨hF, F - F₁, (add_sub_cancel F₁ F).symm,
      hF.isHermitian.isSymm.sub hF₁.isHermitian.isSymm, ?_⟩
    obtain ⟨hy0, hy_obs, hy_deriv⟩ := diff_vec_ode_of_isGeneratedFeedback ht.le hQF₁ hGen
    have hy_deriv' : ∀ t ∈ Icc t₀ t_f,
        HasDerivWithinAt
          (fun t ↦ (matrixDRESol A B Q₁ R F t₀ t_f t - matrixDRESol A B Q₁ R F₁ t₀ t_f t).vec)
          ((kroneckerLyapOp A)ᵀ *ᵥ
            (matrixDRESol A B Q₁ R F t₀ t_f t - matrixDRESol A B Q₁ R F₁ t₀ t_f t).vec)
          (Icc t₀ t_f) t := fun t ht_mem ↦ by
      simpa only [sub_self, vec_zero, sub_zero] using hy_deriv t ht_mem
    rw [kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff]
    intro k
    have hk := deriv_iter_homog ht hy_deriv' hy_obs k
    exact hk.symm.trans (congrArg (fun v ↦ (kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ k *ᵥ v))
      hy0) |>.symm
  · rintro ⟨hF, ΔF, rfl, hΔF_symm, hΔF_ker⟩
    have hQ₁ : Q₁.PosSemidef := (isGeneratedFeedback_iff.mp hQF₁).1
    simpa only [add_zero] using isGeneratedFeedback_add_of_mem_ctrlNull ht.le hQF₁
      (by simpa only [add_zero] using hQ₁) hF (zero_mem _) ⟨hΔF_symm, hΔF_ker⟩

/-- **Unique state-cost reconstruction under controllability**: if `(A, B)` is controllable,
`t₀ < t_f`, `K` is continuous on `[t₀, t_f]`, and `(Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f`,
then `problem2aQSolutions A B R F₁ K t₀ t_f = {Q₁}`. -/
theorem problem2aQSolutions_eq_singleton_of_isControllable
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q₁ F₁ : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hQF₁ : (Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f)
    (hctrl : Matrix.IsControllable A B) :
    problem2aQSolutions A B R F₁ K t₀ t_f = {Q₁} := by
  have hinj := (injective_kroneckerCtrlMatrix_transpose_mulVec_iff A B).mpr hctrl
  ext Q
  rw [Set.mem_singleton_iff, mem_problem2aQSolutions_iff_fixed_F ht hK hQF₁]
  constructor
  · rintro ⟨_, ΔQ, hQ_eq, _, hΔQ⟩
    have hvec : ΔQ.vec = 0 := hinj (hΔQ.trans (mulVec_zero _).symm)
    have h0 : ΔQ = 0 := vec_inj.mp (hvec.trans vec_zero.symm)
    rw [hQ_eq, h0, add_zero]
  · intro hQ
    rw [hQ]
    exact ⟨(isGeneratedFeedback_iff.mp hQF₁).1, 0, (add_zero Q₁).symm, isSymm_zero, by simp⟩

/-- **Unique terminal-cost reconstruction under controllability**: if `(A, B)` is controllable,
`t₀ < t_f`, `K` is continuous on `[t₀, t_f]`, and `(Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f`,
then `problem2aFSolutions A B R Q₁ K t₀ t_f = {F₁}`. -/
theorem problem2aFSolutions_eq_singleton_of_isControllable
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q₁ F₁ : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hQF₁ : (Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f)
    (hctrl : Matrix.IsControllable A B) :
    problem2aFSolutions A B R Q₁ K t₀ t_f = {F₁} := by
  have hinj := (injective_kroneckerCtrlMatrix_transpose_mulVec_iff A B).mpr hctrl
  ext F
  rw [Set.mem_singleton_iff, mem_problem2aFSolutions_iff_fixed_Q ht hK hQF₁]
  constructor
  · rintro ⟨_, ΔF, hF_eq, _, hΔF⟩
    have hvec : ΔF.vec = 0 := hinj (hΔF.trans (mulVec_zero _).symm)
    have h0 : ΔF = 0 := vec_inj.mp (hvec.trans vec_zero.symm)
    rw [hF_eq, h0, add_zero]
  · intro hF
    rw [hF]
    exact ⟨(isGeneratedFeedback_iff.mp hQF₁).2.1, 0, (add_zero F₁).symm, isSymm_zero, by simp⟩

end StateAndTerminalCostSpaces

/-! ### 4. Concrete `Fin 2` Controllability and Solution-Space Witnesses -/

section Witnesses

/-- **Controllable `Fin 2` witness**: for the rotational system `A = [[0, 1], [-1, 0]]`, `B = I₂`,
`R = I₂`, `(Q₁, F₁) = (0, I₂)`, and `K(t) = -(2 - t)⁻¹ • I₂` on `[0, 1]`, `(A, B)` is controllable,
`(kroneckerCtrlMatrix A B)ᵀ` has rank `4`,
`(kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)` has rank `3`, and both
`problem2aQSolutions` and `problem2aFSolutions` collapse to singletons. -/
theorem controllable_stateCost_uniqueness_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let F₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ -((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Matrix.IsControllable A B ∧
      (kroneckerCtrlMatrix A B)ᵀ.rank = 4 ∧
      ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)).rank = 3 ∧
      (Q₁, F₁) ∈ problem2bSolutions A B R K 0 1 ∧
      problem2aQSolutions A B R F₁ K 0 1 = {Q₁} ∧
      problem2aFSolutions A B R Q₁ K 0 1 = {F₁} := by
  intro A B Q₁ F₁ R K
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B x
  have hrank4 : (kroneckerCtrlMatrix A B)ᵀ.rank = 4 :=
    (rank_kroneckerCtrlMatrix_transpose_eq_iff A B).mpr hctrl
  have hrank3 : ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)).rank = 3 :=
    (rank_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_eq_iff A B).mpr hctrl
  have hGen : (Q₁, F₁) ∈ problem2bSolutions A B R K 0 1 :=
    (inverseLQR_preliminaries_fin2_witnesses).2.2.2.1
  have hCont : ContinuousOn K (Set.Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
        fun t ht ↦ show (2 : ℝ) - t ≠ 0 by linarith [ht.2]
    exact (hinv.smul continuousOn_const).neg
  exact ⟨hctrl, hrank4, hrank3, hGen,
    problem2aQSolutions_eq_singleton_of_isControllable zero_lt_one hCont hGen hctrl,
    problem2aFSolutions_eq_singleton_of_isControllable zero_lt_one hCont hGen hctrl⟩

/-- **Uncontrollable `Fin 2` witness**: for `A = 0` and `B = diag(1, 0)` with `R = I₂`,
`(Q₁, F₁) = (0, 0)`, and `K(t) = 0` on `[0, 1]`, `(A, B)` is uncontrollable, the symmetric nonzero
perturbation `ΔQ = diag(0, 1)` lies in the nullspace of
`(kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)`, and both `problem2aQSolutions` and
`problem2aFSolutions` contain multiple distinct positive semidefinite solutions. -/
theorem uncontrollable_stateCost_nonuniqueness_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let F₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let ΔQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(0 : ℝ), 1]
    ¬ Matrix.IsControllable A B ∧
      ΔQ.vech ≠ 0 ∧
      ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)) *ᵥ ΔQ.vech = 0 ∧
      Q₁ ∈ problem2aQSolutions A B R F₁ K 0 1 ∧
      Q₁ + ΔQ ∈ problem2aQSolutions A B R F₁ K 0 1 ∧
      Q₁ + ΔQ ≠ Q₁ ∧
      F₁ + ΔQ ∈ problem2aFSolutions A B R Q₁ K 0 1 := by
  intro A B Q₁ F₁ R K ΔQ
  have hnctrl : ¬ Matrix.IsControllable A B := by
    rw [Matrix.isControllable_real_iff_pbh]
    push Not
    let v : Fin 2 → ℂ := ![0, 1]
    refine ⟨0, v, fun hv0 ↦ by simpa [v] using congrFun hv0 1, ?_, ?_⟩ <;>
      (ext i; fin_cases i <;>
        simp [A, B, v, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one])
  have hΔQ_symm : ΔQ.IsSymm := isSymm_diagonal _
  have hΔQ_psd : ΔQ.PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hvech_ne : ΔQ.vech ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 ⟨(1, 1), le_rfl⟩
    simp [ΔQ, vech_apply] at h1
  have hker : (kroneckerCtrlMatrix A B)ᵀ *ᵥ ΔQ.vec = 0 := by
    rw [kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff]
    intro k
    cases k with
    | zero =>
      rw [pow_zero, one_mulVec, kroneckerInputOp_transpose_mulVec_vec]
      have hBΔ : Bᵀ * ΔQ = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, ΔQ]
      rw [hBΔ, vec_zero]
    | succ k =>
      have hlyap : (kroneckerLyapOp A)ᵀ = 0 := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp [kroneckerLyapOp_def, A]
      rw [hlyap, zero_pow (Nat.succ_ne_zero k), zero_mulVec, mulVec_zero]
  have hdup_ker : ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)) *ᵥ ΔQ.vech = 0 := by
    rw [← mulVec_mulVec, Matrix.duplicationMatrix_mulVec_vech hΔQ_symm, hker]
  have hSylv0 : IsBackwardSylvesterOn A Q₁ B K (fun _ ↦ 0) 0 1 := by
    rw [isBackwardSylvesterOn_iff]
    intro t _
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1)
      (0 : Matrix (Fin 2) (Fin 2) ℝ)).congr_deriv ?_
    simp [A, Q₁]
  have hdre0 : EqOn (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (matrixDRESol A B Q₁ R F₁ 0 1) (Set.Icc 0 1) :=
    eqOn_matrixDRESol_of_isBackwardSylvesterOn zero_le_one PosSemidef.zero PosDef.one
      PosSemidef.zero hSylv0 (fun _ _ ↦ by simp [K]) rfl
  have hGen0 : (Q₁, F₁) ∈ problem2bSolutions A B R K 0 1 := by
    refine ⟨PosSemidef.zero, PosSemidef.zero, PosDef.one, fun t ht ↦ ?_⟩
    rw [← hdre0 ht]
    simp [K]
  have hQ₂ : Q₁ + ΔQ ∈ problem2aQSolutions A B R F₁ K 0 1 :=
    (mem_problem2aQSolutions_iff_fixed_F zero_lt_one continuousOn_const hGen0).mpr
      ⟨by simpa [Q₁] using hΔQ_psd, ΔQ, rfl, hΔQ_symm, hker⟩
  have hF₂ : F₁ + ΔQ ∈ problem2aFSolutions A B R Q₁ K 0 1 :=
    (mem_problem2aFSolutions_iff_fixed_Q zero_lt_one continuousOn_const hGen0).mpr
      ⟨by simpa [F₁] using hΔQ_psd, ΔQ, rfl, hΔQ_symm, hker⟩
  have hne : Q₁ + ΔQ ≠ Q₁ := fun heq ↦ by
    have h1 := congrFun₂ heq 1 1
    simp [Q₁, ΔQ] at h1
  exact ⟨hnctrl, hvech_ne, hdup_ker, hGen0, hQ₂, hne, hF₂⟩

end Witnesses

end Papers.arxiv_2510_04083

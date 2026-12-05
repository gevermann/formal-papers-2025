module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flexible CGLS (FCGLS): Recursive Sequences and Algebraic Structure

Formalization of the Flexible Conjugate Gradient Least Squares (FCGLS) iteration, its
non-breakdown condition, Modified FCGLS algebraic equivalence ($q_k = A p_k$), and subspace span
identities from Section 2 and Section 5.1 of Eva Mikušová and Iveta Hnětynková, "Fast Flexible
LSQR with a Hybrid Variant for Efficient Large-Scale Regularization" (`arXiv:2506.19666v1`):

1. **FCGLS recursive sequences (`\label{AlgorithmFCGLS}`)**: 0-based well-founded construction of
   `fcglsX`, `fcglsR`, `fcglsS`, `fcglsSHat`, `fcglsP`, `fcglsQ`, `fcglsGamma`, `fcglsTheta`
   with iteration-dependent preconditioners `M₀, M₁, ...` (`M k` corresponds to $M_{k+1}$).
2. **Non-breakdown predicate**: `FCGLSNoBreakdown A b x₀ M k` (`q_j ≠ 0` for `j < k`).
3. **Modified FCGLS and search-subspace spans**: exact-arithmetic identities `q_k = A p_k`
   (Section 5.1 Modified FCGLS), `r_k = b - A x̂_k`, `x̂_k - x₀ = ∑ γ_j p_j`, and
   `span {p_0, ..., p_{k-1}} = span {ŝ_0, ..., ŝ_{k-1}}`.

## Main declarations

* `Papers.«arxiv-2506.19666».fcglsX`, `Papers.«arxiv-2506.19666».fcglsR`,
  `Papers.«arxiv-2506.19666».fcglsS`, `Papers.«arxiv-2506.19666».fcglsSHat`,
  `Papers.«arxiv-2506.19666».fcglsP`, `Papers.«arxiv-2506.19666».fcglsQ`,
  `Papers.«arxiv-2506.19666».fcglsGamma`, `Papers.«arxiv-2506.19666».fcglsTheta`.
* `Papers.«arxiv-2506.19666».FCGLSNoBreakdown`.
* `Papers.«arxiv-2506.19666».fcglsQ_eq_toEuclideanLin_fcglsP`,
  `Papers.«arxiv-2506.19666».fcglsR_eq_sub_toEuclideanLin_fcglsX`,
  `Papers.«arxiv-2506.19666».fcglsX_sub_x₀_eq_sum`,
  `Papers.«arxiv-2506.19666».fcgls_span_p_eq_span_sHat`,
  `Papers.«arxiv-2506.19666».fcglsX_sub_x₀_mem_span_sHat`.

## Source correspondence

From `arXiv:2506.19666v1` (`arxivSubmission.tex`):
* `\label{AlgorithmFCGLS}`: `fcglsX`, `fcglsR`, `fcglsS`, `fcglsSHat`, `fcglsP`, `fcglsQ`,
  `fcglsGamma`, `fcglsTheta`, and `FCGLSNoBreakdown`.
* `\label{AlgorithmFCGLSLineAp}` and Section 5.1 (Modified FCGLS):
  `fcglsQ_eq_toEuclideanLin_fcglsP`.
* `\eqref{FCGLSsolution}` subspace membership: `fcgls_span_p_eq_span_sHat`,
  `fcglsX_sub_x₀_mem_span_sHat`.

-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2506_19666

section Algorithm

variable {m n : ℕ}

private noncomputable def fcglsTupleAux (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) →
      ((j : ℕ) → j < k →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0, _ =>
    let r₀ := b - A.toEuclideanLin x₀
    let s₀ := Aᵀ.toEuclideanLin r₀
    let sHat₀ := (M 0)⁻¹.toEuclideanLin s₀
    (x₀, r₀, sHat₀, A.toEuclideanLin sHat₀)
  | k + 1, f =>
    let last := f k (Nat.lt_succ_self k)
    let xk := last.1
    let rk := last.2.1
    let pk := last.2.2.1
    let qk := last.2.2.2
    let γk := ⟪rk, qk⟫_ℝ / ‖qk‖ ^ 2
    let x' := xk + γk • pk
    let r' := rk - γk • qk
    let s' := Aᵀ.toEuclideanLin r'
    let sHat' := (M (k + 1))⁻¹.toEuclideanLin s'
    let θ : Fin (k + 1) → ℝ := fun j ↦
      -⟪A.toEuclideanLin sHat', (f j j.isLt).2.2.2⟫_ℝ / ‖(f j j.isLt).2.2.2‖ ^ 2
    let p' := sHat' + (∑ j : Fin (k + 1), θ j • (f j j.isLt).2.2.1)
    let q' := A.toEuclideanLin sHat' + (∑ j : Fin (k + 1), θ j • (f j j.isLt).2.2.2)
    (x', r', p', q')

private noncomputable def fcglsTuple (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  WellFounded.fix Nat.lt_wfRel.wf (fcglsTupleAux A b x₀ M) k

private lemma fcglsTuple_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    fcglsTuple A b x₀ M 0 =
      (x₀, b - A.toEuclideanLin x₀,
        (M 0)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)),
        A.toEuclideanLin
          ((M 0)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)))) := by
  unfold fcglsTuple
  rw [WellFounded.fix_eq]
  rfl

private lemma fcglsTuple_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fcglsTuple A b x₀ M (k + 1) =
      fcglsTupleAux A b x₀ M (k + 1) (fun j _ ↦ fcglsTuple A b x₀ M j) := by
  unfold fcglsTuple
  rw [WellFounded.fix_eq]
  rfl

/-- The `k`-th approximate solution `x̂_k` generated by Flexible CGLS. -/
noncomputable def fcglsX (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (fcglsTuple A b x₀ M k).1

/-- The `k`-th residual vector `r_k` generated by Flexible CGLS. -/
noncomputable def fcglsR (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (fcglsTuple A b x₀ M k).2.1

/-- The `k`-th normal-equation residual `s_k = Aᵀ r_k` generated by Flexible CGLS. -/
noncomputable def fcglsS (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  Aᵀ.toEuclideanLin (fcglsR A b x₀ M k)

/-- The `k`-th preconditioned normal residual `ŝ_k = M_k⁻¹ s_k` generated by Flexible CGLS. -/
noncomputable def fcglsSHat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (M k)⁻¹.toEuclideanLin (fcglsS A b x₀ M k)

/-- The `k`-th search direction `p_k` generated by Flexible CGLS. -/
noncomputable def fcglsP (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (fcglsTuple A b x₀ M k).2.2.1

/-- The `k`-th transformed direction `q_k` generated by Flexible CGLS. -/
noncomputable def fcglsQ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (fcglsTuple A b x₀ M k).2.2.2

/-- The `k`-th step size `γ_k = ⟪r_k, q_k⟫ / ‖q_k‖²` generated by Flexible CGLS. -/
noncomputable def fcglsGamma (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ⟪fcglsR A b x₀ M k, fcglsQ A b x₀ M k⟫_ℝ / ‖fcglsQ A b x₀ M k‖ ^ 2

/-- The orthogonalization coefficient `θ_j^k = -⟪A ŝ_{k+1}, q_j⟫ / ‖q_j‖²` used to form
`p_{k+1}` and `q_{k+1}` in Flexible CGLS. -/
noncomputable def fcglsTheta (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) : ℝ :=
  -⟪A.toEuclideanLin (fcglsSHat A b x₀ M (k + 1)), fcglsQ A b x₀ M j⟫_ℝ /
    ‖fcglsQ A b x₀ M j‖ ^ 2

variable (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

@[simp, grind =]
theorem fcglsX_zero : fcglsX A b x₀ M 0 = x₀ := by
  simp [fcglsX, fcglsTuple_zero]

@[simp, grind =]
theorem fcglsR_zero : fcglsR A b x₀ M 0 = b - A.toEuclideanLin x₀ := by
  simp [fcglsR, fcglsTuple_zero]

/-- Definitional relation `fcglsS A b x₀ M k = Aᵀ.toEuclideanLin (fcglsR A b x₀ M k)`. -/
theorem fcglsS_eq (k : ℕ) :
    fcglsS A b x₀ M k = Aᵀ.toEuclideanLin (fcglsR A b x₀ M k) := by
  rfl

/-- Definitional relation `fcglsSHat A b x₀ M k = (M k)⁻¹.toEuclideanLin (fcglsS A b x₀ M k)`. -/
theorem fcglsSHat_eq (k : ℕ) :
    fcglsSHat A b x₀ M k = (M k)⁻¹.toEuclideanLin (fcglsS A b x₀ M k) := by
  rfl

/-- Definitional formula for `fcglsGamma`. -/
theorem fcglsGamma_eq (k : ℕ) :
    fcglsGamma A b x₀ M k =
      ⟪fcglsR A b x₀ M k, fcglsQ A b x₀ M k⟫_ℝ / ‖fcglsQ A b x₀ M k‖ ^ 2 := by
  rfl

/-- Definitional formula for `fcglsTheta`. -/
theorem fcglsTheta_eq (j k : ℕ) :
    fcglsTheta A b x₀ M j k =
      -⟪A.toEuclideanLin (fcglsSHat A b x₀ M (k + 1)), fcglsQ A b x₀ M j⟫_ℝ /
        ‖fcglsQ A b x₀ M j‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem fcglsP_zero : fcglsP A b x₀ M 0 = fcglsSHat A b x₀ M 0 := by
  simp [fcglsP, fcglsSHat, fcglsS, fcglsR, fcglsTuple_zero]

@[simp, grind =]
theorem fcglsQ_zero : fcglsQ A b x₀ M 0 = A.toEuclideanLin (fcglsP A b x₀ M 0) := by
  simp [fcglsQ, fcglsP, fcglsTuple_zero]

/-- Step recurrence for the FCGLS iterate `fcglsX`: `x_{k+1} = x_k + γ_k • p_k`. -/
theorem fcglsX_succ (k : ℕ) :
    fcglsX A b x₀ M (k + 1) =
      fcglsX A b x₀ M k + fcglsGamma A b x₀ M k • fcglsP A b x₀ M k := by
  simp [fcglsX, fcglsR, fcglsP, fcglsQ, fcglsGamma, fcglsTuple_succ, fcglsTupleAux]

/-- Step recurrence for the FCGLS residual `fcglsR`: `r_{k+1} = r_k - γ_k • q_k`. -/
theorem fcglsR_succ (k : ℕ) :
    fcglsR A b x₀ M (k + 1) =
      fcglsR A b x₀ M k - fcglsGamma A b x₀ M k • fcglsQ A b x₀ M k := by
  simp [fcglsR, fcglsQ, fcglsGamma, fcglsTuple_succ, fcglsTupleAux]

/-- Step recurrence for the FCGLS direction vector `fcglsP`. -/
theorem fcglsP_succ (k : ℕ) :
    fcglsP A b x₀ M (k + 1) =
      fcglsSHat A b x₀ M (k + 1) +
        ∑ j : Fin (k + 1), fcglsTheta A b x₀ M j k • fcglsP A b x₀ M j := by
  simp only [fcglsP, fcglsSHat, fcglsS, fcglsR, fcglsQ, fcglsTheta, fcglsTuple_succ,
    fcglsTupleAux]

/-- Step recurrence for the FCGLS transformed direction `fcglsQ`. -/
theorem fcglsQ_succ (k : ℕ) :
    fcglsQ A b x₀ M (k + 1) =
      A.toEuclideanLin (fcglsSHat A b x₀ M (k + 1)) +
        ∑ j : Fin (k + 1), fcglsTheta A b x₀ M j k • fcglsQ A b x₀ M j := by
  simp only [fcglsQ, fcglsSHat, fcglsS, fcglsR, fcglsTheta, fcglsTuple_succ, fcglsTupleAux]

end Algorithm

section NoBreakdown

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Non-breakdown predicate for `k` steps of Flexible CGLS: every transformed direction vector
`q_j` for `j < k` is nonzero. -/
def FCGLSNoBreakdown (k : ℕ) : Prop :=
  ∀ j < k, fcglsQ A b x₀ M j ≠ 0

/-- Definitional expansion of `FCGLSNoBreakdown`. -/
theorem fcglsNoBreakdown_def (k : ℕ) :
    FCGLSNoBreakdown A b x₀ M k ↔ ∀ j < k, fcglsQ A b x₀ M j ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem fcglsNoBreakdown_iff (k : ℕ) :
    FCGLSNoBreakdown A b x₀ M k ↔ ∀ j < k, fcglsQ A b x₀ M j ≠ 0 :=
  Iff.rfl

/-- Zero-step FCGLS non-breakdown holds vacuously. -/
theorem fcglsNoBreakdown_zero : FCGLSNoBreakdown A b x₀ M 0 :=
  fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

variable {A b x₀ M}

/-- Non-breakdown up to step `k` implies non-breakdown up to any earlier step `j ≤ k`. -/
theorem FCGLSNoBreakdown.mono {j k : ℕ} (h : FCGLSNoBreakdown A b x₀ M k) (hjk : j ≤ k) :
    FCGLSNoBreakdown A b x₀ M j :=
  fun i hi ↦ h i (lt_of_lt_of_le hi hjk)

/-- Extract `q_j ≠ 0` from `FCGLSNoBreakdown A b x₀ M k` for `j < k`. -/
theorem FCGLSNoBreakdown.ne_zero {j k : ℕ} (h : FCGLSNoBreakdown A b x₀ M k) (hj : j < k) :
    fcglsQ A b x₀ M j ≠ 0 :=
  h j hj

end NoBreakdown

section AlgebraicProperties

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Exact-arithmetic equivalence with modified FCGLS: for every iteration `k`, the recursively
updated vector `q_k` coincides with `A p_k`. -/
theorem fcglsQ_eq_toEuclideanLin_fcglsP (k : ℕ) :
    fcglsQ A b x₀ M k = A.toEuclideanLin (fcglsP A b x₀ M k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact fcglsQ_zero A b x₀ M
    | succ k =>
      rw [fcglsQ_succ, fcglsP_succ, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ih j j.isLt]

/-- For every iteration `k`, the recursively updated residual `r_k` equals the true residual
`b - A x̂_k`. -/
theorem fcglsR_eq_sub_toEuclideanLin_fcglsX (k : ℕ) :
    fcglsR A b x₀ M k = b - A.toEuclideanLin (fcglsX A b x₀ M k) := by
  induction k with
  | zero => rw [fcglsR_zero, fcglsX_zero]
  | succ k ih =>
    rw [fcglsR_succ, fcglsX_succ, ih, map_add, map_smul, fcglsQ_eq_toEuclideanLin_fcglsP]
    abel

/-- The `k`-th iterate displacement `x̂_k - x₀` is the linear combination
`∑ j : Fin k, γ_j • p_j`. -/
theorem fcglsX_sub_x₀_eq_sum (k : ℕ) :
    fcglsX A b x₀ M k - x₀ =
      ∑ j : Fin k, fcglsGamma A b x₀ M j • fcglsP A b x₀ M j := by
  induction k with
  | zero => simp [fcglsX_zero]
  | succ k ih =>
    rw [fcglsX_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    abel

/-- The search directions `p_0, …, p_{k-1}` span the same subspace as the preconditioned normal
residuals `ŝ_0, …, ŝ_{k-1}`. -/
theorem fcgls_span_p_eq_span_sHat (k : ℕ) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsP A b x₀ M j) =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP_mono :
        Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsP A b x₀ M j) ≤
          Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ fcglsP A b x₀ M j) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, rfl⟩
    have hS_mono :
        Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) ≤
          Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ fcglsSHat A b x₀ M j) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, rfl⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · cases k with
        | zero =>
          simp only [Fin.val_last, fcglsP_zero]
          exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
        | succ k' =>
          simp only [Fin.val_last]
          rw [fcglsP_succ]
          refine Submodule.add_mem _ (Submodule.subset_span ⟨Fin.last (k' + 1), rfl⟩) ?_
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          exact hS_mono (ih ▸ Submodule.subset_span ⟨i, rfl⟩)
      · exact hS_mono (ih ▸ Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · cases k with
        | zero =>
          simp only [Fin.val_last]
          rw [← fcglsP_zero A b x₀ M]
          exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
        | succ k' =>
          simp only [Fin.val_last]
          have hsub : fcglsSHat A b x₀ M (k' + 1) =
              fcglsP A b x₀ M (k' + 1) -
                ∑ i : Fin (k' + 1), fcglsTheta A b x₀ M i k' • fcglsP A b x₀ M i := by
            rw [fcglsP_succ, add_sub_cancel_right]
          rw [hsub]
          refine Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last (k' + 1), rfl⟩) ?_
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          exact hP_mono (Submodule.subset_span ⟨i, rfl⟩)
      · exact hP_mono (ih.symm ▸ Submodule.subset_span ⟨i, rfl⟩)

/-- For every iteration `k`, the displacement `x̂_k - x₀` lies in `span {ŝ_0, …, ŝ_{k-1}}`. -/
theorem fcglsX_sub_x₀_mem_span_sHat (k : ℕ) :
    fcglsX A b x₀ M k - x₀ ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) := by
  rw [← fcgls_span_p_eq_span_sHat, fcglsX_sub_x₀_eq_sum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end AlgebraicProperties

end Papers.arxiv_2506_19666

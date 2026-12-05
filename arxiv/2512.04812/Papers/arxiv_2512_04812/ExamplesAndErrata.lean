module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Kanhya, Udit Raj, "Construction of
   the Nearest Nonnegative Hankel Matrix for a Prescribed Eigenpair", arXiv:2512.04812,
   https://arxiv.org/abs/2512.04812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04812.ProblemSetup

import PaperLib.NumericalAnalysis.LinearAlgebra.HankelStructure
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Papers.arxiv_2512_04812.MainTheorem

/-!
# Nearest Nonnegative Hankel Matrix: Numerical Examples and Errata Witnesses

This module formalizes the concrete numerical examples and source-errata counterexamples from
Prince Kanhya and Udit Raj, *"Construction of the Nearest Nonnegative Hankel Matrix for a
Prescribed Eigenpair"* (`arXiv:2512.04812v1`), under standard Lean axioms:

1. **Negative-eigenvalue infeasibility counterexample** (`sec1CounterexampleH`,
   `sec1CounterexampleLam`, `sec1CounterexampleX`, `sec1_counterexample_infeasible`): the `3 × 3`
   zero Hankel matrix with prescribed eigenpair `(-1, [1, 1, 1]ᵀ)` has no nonnegative Hankel
   realization, proved both via Perron–Frobenius incompatibility
   (`Matrix.not_mulVec_eq_smul_of_nonneg_of_neg`) and direct coordinate nonnegativity.
2. **Feasible `5 × 5` eigenpair realization** (`example1GenQ`, `example1H`, `example1Lam`,
   `example1XVecQ`, `example1X`, `example1ExactZ`, `example1_stageA_feasible`,
   `example1_exact_stageA_minimizer`, `example1DisplayedGenQ`, `example1DisplayedHhat`,
   `example1_displayed_isNonnegHankel`): exact rational Stage A witness supported on
   anti-diagonals `{0, 3, 4, 7, 8}` certifying Stage A feasibility, exact global Stage A
   optimality and uniqueness via rational KKT multipliers, and Frobenius-norm bounds
   (`11.61 < ‖ΔH*‖_F < 11.62`), alongside nonnegativity and Hankel structure of the paper's
   displayed rounded matrix.
3. **Infeasible `5 × 5` case and exact Stage B KKT minimizer** (`example2GenQ`, `example2H`,
   `example2Lam`, `example2XVecQ`, `example2X`, `example2_stageA_infeasible`,
   `example2DisplayedGenQ`, `example2DisplayedHhat`, `example2_displayed_not_stageB_optimal`,
   `example2ExactZStar`, `example2_exact_stageB_minimizer`,
   `example2_exact_stageB_minimizer_unique`): Farkas-certificate proof of Stage A infeasibility,
   proof that the paper's displayed matrix does not minimize the eigenpair residual (having
   strictly larger residual than `0`), and construction and active-face uniqueness of the exact
   rational KKT Stage B minimizer certified via `Optimization.isQPPrimalOpt_of_isQPKKT` and
   `theorem_one_stageB_unique_of_real_kkt_active_face`, together with strict residual improvement
   over `0`.
4. **Complex Stage B Hessian discrepancy witness** (`erratum1H`, `erratum1Lam`, `erratum1X`,
   `erratum1_stageB_counterexample`): for complex eigenvector `x = [1, i]ᵀ`, the complex matrix
   `Cᵀ * C` fails to be Hermitian (`((Cᵀ * C) 0 1).im ≠ 0`) and has vanishing real quadratic form
   along the nonzero feasible difference `z₂ - z₁`, whereas the true real Stage B Hessian
   `stageBHessianReal erratum1X` (`Re(Cᴴ * C)`) is strictly positive definite and `0` is the
   unique global Stage B minimizer.

## Main declarations

- `sec1CounterexampleH`, `sec1CounterexampleLam`, `sec1CounterexampleX`,
  `sec1_counterexample_infeasible`.
- `example1GenQ`, `example1H`, `example1Lam`, `example1XVecQ`, `example1X`, `example1ExactZ`,
  `example1_stageA_feasible`, `example1_exact_stageA_minimizer`, `example1DisplayedGenQ`,
  `example1DisplayedHhat`, `example1_displayed_isNonnegHankel`.
- `example2GenQ`, `example2H`, `example2Lam`, `example2XVecQ`, `example2X`,
  `example2_stageA_infeasible`, `example2DisplayedGenQ`, `example2DisplayedHhat`,
  `example2_displayed_not_stageB_optimal`, `example2ExactZStar`,
  `example2_exact_stageB_minimizer`, `example2_exact_stageB_minimizer_unique`.
- `erratum1H`, `erratum1Lam`, `erratum1X`, `erratum1_stageB_counterexample`.

## Source correspondence

- `main.tex`:
  - Section 1 (Infeasible negative-eigenvalue `3 × 3` example): `sec1CounterexampleH`,
    `sec1CounterexampleLam`, `sec1CounterexampleX`, `sec1_counterexample_infeasible`.
  - Section 4 (Complex Stage B Hessian uniqueness discussion): `erratum1H`, `erratum1Lam`,
    `erratum1X`, `erratum1_stageB_counterexample`.
  - Section 5, first numerical experiment (Feasible `5 × 5` example): `example1GenQ`,
    `example1H`, `example1Lam`, `example1XVecQ`, `example1X`, `example1ExactZ`,
    `example1_stageA_feasible`, `example1_exact_stageA_minimizer`, `example1DisplayedGenQ`,
    `example1DisplayedHhat`, `example1_displayed_isNonnegHankel`.
  - Section 5, second numerical experiment (Infeasible `5 × 5` example): `example2GenQ`,
    `example2H`, `example2Lam`, `example2XVecQ`, `example2X`, `example2_stageA_infeasible`,
    `example2DisplayedGenQ`, `example2DisplayedHhat`, `example2_displayed_not_stageB_optimal`,
    `example2ExactZStar`, `example2_exact_stageB_minimizer`,
    `example2_exact_stageB_minimizer_unique`.

## Formalization notes

1. **Complex Stage B Hessian (`Cᵀ * C` vs `Re(Cᴴ * C)`)** (`erratum1H`, `erratum1Lam`,
   `erratum1X`, `erratum1_stageB_counterexample`): in the uniqueness discussion for Stage B
   (Section 4), the source writes `Cᵀ * C` instead of the real Gram Hessian `Re(Cᴴ * C)`
   (`stageBHessianReal x`). For `H = 0`, `lam = -1`, and `x = [1, i]ᵀ`, `Cᵀ * C` is not
   Hermitian (`((Cᵀ * C) 0 1).im = 1 ≠ 0`) and has zero real quadratic form along the nonzero
   feasible difference `z₂ - z₁ = [1, 0, 1]ᵀ`, whereas `stageBHessianReal x` is positive
   definite and `0` is the unique global Stage B minimizer.
2. **Suboptimal displayed matrix and numerical precision in Section 5** (`example2DisplayedHhat`,
   `example2_displayed_not_stageB_optimal`, `example2ExactZStar`,
   `example2_exact_stageB_minimizer`, `example2_exact_stageB_minimizer_unique`,
   `example1_exact_stageA_minimizer`): in the second numerical experiment (Section 5), the
   displayed matrix has eigenpair residual strictly larger than that of the zero matrix `0`
   (and strictly larger than the unique global Stage B minimizer `example2ExactZStar`,
   certified via `example2_exact_stageB_minimizer` and `example2_exact_stageB_minimizer_unique`);
   in the first numerical experiment (Section 5), `example1_exact_stageA_minimizer` certifies the
   exact unique Stage A minimizer `example1ExactZ` with `11.61 < ‖ΔH*‖_F < 11.62` (compared to
   the rounded value `11.61675` printed in Section 5).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2512_04812

/-! ### Helper Lemmas for Rational Hankel Matrices and Quadratic Programs -/

section Helpers

private lemma ratCast_complex_vec_ne_zero {n : ℕ} {vQ : Fin n → ℚ} (i : Fin n)
    (hi : vQ i ≠ 0) :
    (fun j ↦ Complex.ofReal ((vQ j : ℚ) : ℝ)) ≠ 0 := by
  intro h
  have h0 : Complex.ofReal ((vQ i : ℚ) : ℝ) = Complex.ofReal ((0 : ℚ) : ℝ) := by
    simpa using congr_fun h i
  exact hi (Rat.cast_injective (Complex.ofReal_injective h0))

private lemma hankelOfVec_ratCast_nonneg {n : ℕ} {gQ : Fin (2 * n - 1) → ℚ}
    (hg : ∀ k, 0 ≤ gQ k) :
    EntrywiseNonneg (Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ))) := by
  rw [entrywiseNonneg_iff]
  intro i j
  rw [Matrix.hankelOfVec_apply]
  exact Rat.cast_nonneg.mpr (hg _)

private lemma hankelOfVec_ratCast_add_perturbationMatrix {n : ℕ}
    (gQ zQ : Fin (2 * n - 1) → ℚ) :
    Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ)) +
        perturbationMatrix n (fun k ↦ (zQ k : ℝ)) =
      Matrix.hankelOfVec n (fun k ↦ ((gQ k + zQ k : ℚ) : ℝ)) := by
  ext i j
  rw [Matrix.add_apply, Matrix.hankelOfVec_apply, perturbationMatrix_apply,
    Matrix.hankelOfVec_apply, Rat.cast_add]

private lemma hankelOfVec_ratCast_mulVec_complex {n : ℕ} (hQ : Fin (2 * n - 1) → ℚ)
    (xQ : Fin n → ℚ) (i : Fin n) :
    ((Matrix.hankelOfVec n (fun k ↦ (hQ k : ℝ))).map Complex.ofReal *ᵥ
        (fun j ↦ Complex.ofReal ((xQ j : ℚ) : ℝ))) i =
      Complex.ofReal ((∑ j : Fin n, hQ ⟨i.val + j.val, by omega⟩ * xQ j : ℚ) : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ j : Fin n,
        (Matrix.hankelOfVec n (fun k ↦ (hQ k : ℝ))).map Complex.ofReal i j *
          Complex.ofReal ((xQ j : ℚ) : ℝ)) =
        ∑ j : Fin n,
          Complex.ofReal ((hQ ⟨i.val + j.val, by omega⟩ * xQ j : ℚ) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, Matrix.hankelOfVec_apply, ← Complex.ofReal_mul, ← Rat.cast_mul]
  rw [hsum, ← Complex.ofReal_sum, ← Rat.cast_sum]

private lemma isStageAFeasible_of_rat {n : ℕ} (gQ zQ : Fin (2 * n - 1) → ℚ)
    (lamQ : ℚ) (xQ : Fin n → ℚ)
    (hnn : ∀ k, 0 ≤ gQ k + zQ k)
    (heig : ∀ i : Fin n,
      ∑ j : Fin n,
        (gQ ⟨i.val + j.val, by omega⟩ + zQ ⟨i.val + j.val, by omega⟩) * xQ j =
          lamQ * xQ i) :
    IsStageAFeasible (Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ)))
      (Complex.ofReal ((lamQ : ℚ) : ℝ))
      (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)) (fun k ↦ (zQ k : ℝ)) := by
  rw [isStageAFeasible_iff_isExactRealization, isExactRealization_iff,
    hankelOfVec_ratCast_add_perturbationMatrix]
  refine ⟨isHankelMatrix_perturbationMatrix n _,
    entrywiseNonneg_iff.mp (hankelOfVec_ratCast_nonneg hnn), ?_⟩
  ext i
  rw [hankelOfVec_ratCast_mulVec_complex (fun k ↦ gQ k + zQ k) xQ i,
    Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Rat.cast_mul]
  exact congrArg (fun q : ℚ ↦ Complex.ofReal (q : ℝ)) (heig i)

private lemma norm_complex_ofReal_add_mul_I_sq (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

private lemma eigenpairResidual_sq_hankelOfVec_rat {n : ℕ}
    (hQ : Fin (2 * n - 1) → ℚ) (lamQ : ℚ) (xQ : Fin n → ℚ) :
    eigenpairResidual (Matrix.hankelOfVec n (fun k ↦ (hQ k : ℝ)))
        (Complex.ofReal ((lamQ : ℚ) : ℝ))
        (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)) ^ 2 =
      ((∑ i : Fin n,
        (∑ j : Fin n, hQ ⟨i.val + j.val, by omega⟩ * xQ j - lamQ * xQ i) ^ 2 : ℚ) : ℝ) := by
  rw [eigenpairResidual_def, EuclideanSpace.norm_sq_eq, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp :
      (WithLp.toLp 2 ((Matrix.hankelOfVec n (fun k ↦ (hQ k : ℝ))).map Complex.ofReal *ᵥ
        (fun j ↦ Complex.ofReal ((xQ j : ℚ) : ℝ)) -
        Complex.ofReal ((lamQ : ℚ) : ℝ) •
          (fun j ↦ Complex.ofReal ((xQ j : ℚ) : ℝ)))).ofLp i =
        Complex.ofReal ((∑ j : Fin n, hQ ⟨i.val + j.val, by omega⟩ * xQ j -
          lamQ * xQ i : ℚ) : ℝ) := by
    change ((Matrix.hankelOfVec n (fun k ↦ (hQ k : ℝ))).map Complex.ofReal *ᵥ
        (fun j ↦ Complex.ofReal ((xQ j : ℚ) : ℝ)) -
        Complex.ofReal ((lamQ : ℚ) : ℝ) •
          (fun j ↦ Complex.ofReal ((xQ j : ℚ) : ℝ))) i = _
    rw [Pi.sub_apply, hankelOfVec_ratCast_mulVec_complex hQ xQ i,
      Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Rat.cast_mul,
      ← Complex.ofReal_sub, ← Rat.cast_sub]
  rw [hcomp, Complex.norm_real, Real.norm_eq_abs, sq_abs, Rat.cast_pow]

private lemma stageBHessianReal_ratCast {n : ℕ} (xQ : Fin n → ℚ) (j k : Fin (2 * n - 1)) :
    ((2 : ℝ) • stageBHessianReal (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ))) j k =
      ((((2 : ℚ) • ((Matrix.hankelActionMatrix xQ)ᵀ *
        Matrix.hankelActionMatrix xQ)) j k : ℚ) : ℝ) := by
  have hx : (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)) =
      Complex.ofReal ∘ (fun i ↦ (xQ i : ℝ)) := rfl
  rw [hx, stageBHessianReal_eq_transpose_mul_of_real]
  have hmap : Matrix.hankelActionMatrix (fun i ↦ (xQ i : ℝ)) =
      (Matrix.hankelActionMatrix xQ).map (Rat.castHom ℝ) :=
    (Matrix.hankelActionMatrix_map (Rat.castHom ℝ) xQ).symm
  rw [hmap, Matrix.smul_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_sum]
  refine congrArg ((2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [Matrix.transpose_apply, Matrix.map_apply, Rat.cast_mul]

private lemma stageBLinearReal_ratCast {n : ℕ} (gQ : Fin (2 * n - 1) → ℚ)
    (lamQ : ℚ) (xQ : Fin n → ℚ) (k : Fin (2 * n - 1)) :
    stageBLinearReal (Matrix.hankelOfVec n (fun m ↦ (gQ m : ℝ)))
        (Complex.ofReal ((lamQ : ℚ) : ℝ))
        (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)) k =
      ((((-2 : ℚ) • ((Matrix.hankelActionMatrix xQ)ᵀ *ᵥ
        (fun i : Fin n ↦
          lamQ * xQ i - ∑ j : Fin n, gQ ⟨i.val + j.val, by omega⟩ * xQ j))) k : ℚ) : ℝ) := by
  rw [stageBLinearReal_apply, Fintype.sum_sum_type]
  have hinr :
      (∑ i : Fin n,
        stageBRealMat (fun m ↦ Complex.ofReal ((xQ m : ℚ) : ℝ)) (Sum.inr i) k *
          stageBRealRhs (Matrix.hankelOfVec n (fun m ↦ (gQ m : ℝ)))
            (Complex.ofReal ((lamQ : ℚ) : ℝ))
            (fun m ↦ Complex.ofReal ((xQ m : ℚ) : ℝ)) (Sum.inr i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [stageBRealMat_apply_inr]
    have hzero : (∑ j : Fin n, if i.val + j.val = k.val then
        (Complex.ofReal ((xQ j : ℚ) : ℝ)).im else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
    rw [hzero, zero_mul]
  rw [hinr, add_zero, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_sum]
  refine congrArg ((-2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [stageBRealMat_apply_inl, stageBRealRhs_apply_inl, Matrix.transpose_apply,
    Matrix.hankelActionMatrix_apply, Rat.cast_mul]
  congr 1
  · rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · have hmul :
        ((Matrix.hankelOfVec n (fun m ↦ (gQ m : ℝ))).map Complex.ofReal *ᵥ
          (fun j ↦ Complex.ofReal ((xQ j : ℚ) : ℝ))) i =
          Complex.ofReal ((∑ j : Fin n, gQ ⟨i.val + j.val, by omega⟩ * xQ j : ℚ) : ℝ) :=
      hankelOfVec_ratCast_mulVec_complex gQ xQ i
    rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
      Rat.cast_sub, Rat.cast_mul]

private lemma stageBIneqMat_ratCast (n : ℕ) (p : Fin (n * n)) (k : Fin (2 * n - 1)) :
    stageBIneqMat n p k = ((-(Matrix.hankelStructureMatrix n ℚ)) p k : ℚ) := by
  rw [stageBIneqMat_apply, Matrix.neg_apply, Rat.cast_neg]
  have hmap : Matrix.hankelStructureMatrix n ℝ =
      (Matrix.hankelStructureMatrix n ℚ).map (Rat.castHom ℝ) :=
    (Matrix.hankelStructureMatrix_map n (Rat.castHom ℝ) (map_zero _) (map_one _)).symm
  rw [hmap, Matrix.map_apply]
  rfl

private lemma stageBIneqRhs_ratCast {n : ℕ} (gQ : Fin (2 * n - 1) → ℚ) (p : Fin (n * n)) :
    stageBIneqRhs (Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ))) p =
      (Matrix.vecFin (Matrix.hankelOfVec n gQ) p : ℚ) := by
  rw [stageBIneqRhs_apply, Matrix.vecFin_apply, Matrix.hankelOfVec_apply,
    Matrix.hankelOfVec_apply]

private lemma stageAObj_eq_sum (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    stageAObj n z = ∑ k : Fin (2 * n - 1), (Matrix.antiDiagCount n k.val : ℝ) * z k ^ 2 := by
  rw [stageAObj_eq_dotProduct_gram, Matrix.transpose_hankelStructureMatrix_mul_self]
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isStageAMinimizer_of_rat_kkt {n : ℕ} (gQ : Fin (2 * n - 1) → ℚ)
    (lamQ : ℚ) (xQ : Fin n → ℚ) (uQ : Fin (2 * n - 1) → ℚ)
    (nuQ : Fin n → ℚ) (muQ : Fin (2 * n - 1) → ℚ)
    (hu_nn : ∀ k : Fin (2 * n - 1), 0 ≤ uQ k)
    (heig : ∀ i : Fin n, ∑ j : Fin n, uQ ⟨i.val + j.val, by omega⟩ * xQ j = lamQ * xQ i)
    (hmu_nn : ∀ k : Fin (2 * n - 1), 0 ≤ muQ k)
    (hcomp : ∀ k : Fin (2 * n - 1), muQ k * uQ k = 0)
    (hstat : ∀ k : Fin (2 * n - 1),
      2 * (Matrix.antiDiagCount n k.val : ℚ) * (uQ k - gQ k) +
        (∑ i : Fin n, Matrix.hankelActionMatrix xQ i k * nuQ i) = muQ k) :
    IsStageAMinimizer (Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ)))
      (Complex.ofReal ((lamQ : ℚ) : ℝ))
      (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ))
      (fun k ↦ ((uQ k - gQ k : ℚ) : ℝ)) := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ))
  let lam : ℂ := Complex.ofReal ((lamQ : ℚ) : ℝ)
  let x : Fin n → ℂ := fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)
  let zStar : Fin (2 * n - 1) → ℝ := fun k ↦ ((uQ k - gQ k : ℚ) : ℝ)
  have hzStar_feas : IsStageAFeasible H lam x zStar := by
    refine isStageAFeasible_of_rat gQ (fun k ↦ uQ k - gQ k) lamQ xQ (fun k ↦ ?_) (fun i ↦ ?_)
    · simpa [add_sub_cancel] using hu_nn k
    · simpa [add_sub_cancel] using heig i
  refine ⟨hzStar_feas, fun z hz ↦ ?_⟩
  let d : Fin (2 * n - 1) → ℝ := fun k ↦ z k - zStar k
  have hobj_ge :
      ∑ k : Fin (2 * n - 1), 2 * (Matrix.antiDiagCount n k.val : ℝ) * zStar k * d k ≤
        stageAObj n z - stageAObj n zStar := by
    rw [stageAObj_eq_sum, stageAObj_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : 0 ≤ (Matrix.antiDiagCount n k.val : ℝ) * d k ^ 2 := by positivity
    have hid : (Matrix.antiDiagCount n k.val : ℝ) * z k ^ 2 -
        (Matrix.antiDiagCount n k.val : ℝ) * zStar k ^ 2 =
        2 * (Matrix.antiDiagCount n k.val : ℝ) * zStar k * d k +
          (Matrix.antiDiagCount n k.val : ℝ) * d k ^ 2 := by dsimp [d]; ring
    linarith
  have hC_eq (i : Fin n) (k : Fin (2 * n - 1)) :
      constraintMatrix x i k = Complex.ofReal ((Matrix.hankelActionMatrix xQ i k : ℚ) : ℝ) := by
    simp only [constraintMatrix_apply, Matrix.hankelActionMatrix_apply, Rat.cast_sum,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [x]
  have hCd (i : Fin n) :
      ∑ k : Fin (2 * n - 1), ((Matrix.hankelActionMatrix xQ i k : ℚ) : ℝ) * d k = 0 := by
    have heq : (constraintMatrix x *ᵥ (Complex.ofReal ∘ z)) i =
        (constraintMatrix x *ᵥ (Complex.ofReal ∘ zStar)) i := by
      rw [hz.mulVec_eq, hzStar_feas.mulVec_eq]
    have hre := congrArg Complex.re heq
    simp only [Matrix.mulVec, dotProduct, hC_eq, Function.comp_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.ofReal_re] at hre
    have hsub := sub_eq_zero.mpr hre
    rw [← Finset.sum_sub_distrib] at hsub
    exact (Finset.sum_congr rfl fun k _ ↦ by simp [d, mul_sub]).trans hsub
  have hnu_sum :
      ∑ k : Fin (2 * n - 1),
        (∑ i : Fin n, ((Matrix.hankelActionMatrix xQ i k : ℚ) : ℝ) * (nuQ i : ℝ)) * d k = 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfac : (∑ k : Fin (2 * n - 1),
        ((Matrix.hankelActionMatrix xQ i k : ℚ) : ℝ) * (nuQ i : ℝ) * d k) =
        (nuQ i : ℝ) * ∑ k : Fin (2 * n - 1),
          ((Matrix.hankelActionMatrix xQ i k : ℚ) : ℝ) * d k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, hCd i, mul_zero]
  have hstatR (k : Fin (2 * n - 1)) :
      2 * (Matrix.antiDiagCount n k.val : ℝ) * zStar k +
        (∑ i : Fin n, ((Matrix.hankelActionMatrix xQ i k : ℚ) : ℝ) * (nuQ i : ℝ)) =
        (muQ k : ℝ) := by
    have hk := congrArg (fun q : ℚ ↦ (q : ℝ)) (hstat k)
    simpa [zStar, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_sum,
      Rat.cast_natCast] using hk
  have hmu_eq :
      (∑ k : Fin (2 * n - 1), 2 * (Matrix.antiDiagCount n k.val : ℝ) * zStar k * d k) =
        ∑ k : Fin (2 * n - 1), (muQ k : ℝ) * d k := by
    have hadd : (∑ k : Fin (2 * n - 1), 2 * (Matrix.antiDiagCount n k.val : ℝ) * zStar k * d k) +
        ∑ k : Fin (2 * n - 1),
          (∑ i : Fin n, ((Matrix.hankelActionMatrix xQ i k : ℚ) : ℝ) * (nuQ i : ℝ)) * d k =
        ∑ k : Fin (2 * n - 1), (muQ k : ℝ) * d k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← hstatR k]; ring
    linarith [hnu_sum]
  have hgz_nn (k : Fin (2 * n - 1)) : 0 ≤ (gQ k : ℝ) + z k := by
    have hnn := ((isStageAFeasible_iff_isExactRealization H lam x z).mp hz).nonneg
    have hk := k.isLt
    let i : Fin n := if h : k.val < n then ⟨k.val, h⟩ else ⟨n - 1, by omega⟩
    let j : Fin n := if h : k.val < n then ⟨0, by omega⟩ else ⟨k.val - (n - 1), by omega⟩
    have hij : (⟨i.val + j.val, by omega⟩ : Fin (2 * n - 1)) = k := by
      ext; dsimp [i, j]; split_ifs <;> simp; omega
    have entry := hnn i j
    dsimp [H] at entry
    rw [perturbationMatrix_apply, hij] at entry
    exact entry
  have hmu_d_nonneg (k : Fin (2 * n - 1)) : 0 ≤ (muQ k : ℝ) * d k := by
    rcases mul_eq_zero.mp (hcomp k) with hmu0 | hu0
    · simp [hmu0]
    · have hzStar_eq : zStar k = -(gQ k : ℝ) := by
        dsimp [zStar]; rw [hu0, zero_sub, Rat.cast_neg]
      have hd_nn : 0 ≤ d k := by dsimp [d]; linarith [hgz_nn k]
      exact mul_nonneg (Rat.cast_nonneg.mpr (hmu_nn k)) hd_nn
  have hsum_nn : 0 ≤ ∑ k : Fin (2 * n - 1), (muQ k : ℝ) * d k :=
    Finset.sum_nonneg fun k _ ↦ hmu_d_nonneg k
  linarith

private lemma isQPKKT_of_rat_kkt {n : ℕ} (gQ : Fin (2 * n - 1) → ℚ)
    (lamQ : ℚ) (xQ : Fin n → ℚ) (uQ : Fin (2 * n - 1) → ℚ) (muQ : Fin (n * n) → ℚ)
    (hu_nn : ∀ k : Fin (2 * n - 1), 0 ≤ uQ k)
    (hmu_nn : ∀ p : Fin (n * n), 0 ≤ muQ p)
    (hcomp : ∀ p : Fin (n * n),
      muQ p * uQ ⟨(finProdFinEquiv.symm p : Fin n × Fin n).2.val +
        (finProdFinEquiv.symm p : Fin n × Fin n).1.val, by
        have := (finProdFinEquiv.symm p : Fin n × Fin n).2.isLt
        have := (finProdFinEquiv.symm p : Fin n × Fin n).1.isLt; omega⟩ = 0)
    (hstat : ∀ k : Fin (2 * n - 1),
      2 * (∑ i : Fin n, Matrix.hankelActionMatrix xQ i k *
        ((∑ j : Fin n, uQ ⟨i.val + j.val, by omega⟩ * xQ j) - lamQ * xQ i)) -
        (∑ p : Fin (n * n), Matrix.hankelStructureMatrix n ℚ p k * muQ p) = 0) :
    Optimization.IsQPKKT
      ((2 : ℝ) • stageBHessianReal (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)))
      (stageBLinearReal (Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ)))
        (Complex.ofReal ((lamQ : ℚ) : ℝ)) (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)))
      (stageBIneqMat n)
      (stageBIneqRhs (Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ))))
      (fun k ↦ ((uQ k - gQ k : ℚ) : ℝ))
      (fun p ↦ (muQ p : ℝ)) := by
  let zQ : Fin (2 * n - 1) → ℚ := fun k ↦ uQ k - gQ k
  let x : Fin n → ℂ := fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ)
  let z : Fin (2 * n - 1) → ℝ := fun k ↦ (zQ k : ℝ)
  let mu : Fin (n * n) → ℝ := fun p ↦ (muQ p : ℝ)
  have hAzQ (p : Fin (n * n)) :
      ((-(Matrix.hankelStructureMatrix n ℚ)) *ᵥ zQ) p -
        Matrix.vecFin (Matrix.hankelOfVec n gQ) p =
        -uQ ⟨(finProdFinEquiv.symm p : Fin n × Fin n).2.val +
          (finProdFinEquiv.symm p : Fin n × Fin n).1.val, by
          have := (finProdFinEquiv.symm p : Fin n × Fin n).2.isLt
          have := (finProdFinEquiv.symm p : Fin n × Fin n).1.isLt; omega⟩ := by
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.hankelStructureMatrix_mulVec,
      Matrix.vecFin_finProdFinEquiv, Matrix.vecFin_finProdFinEquiv,
      Matrix.hankelOfVec_apply, Matrix.hankelOfVec_apply]
    have hidx : (⟨(finProdFinEquiv.symm (finProdFinEquiv (j, i))).2.val +
        (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1.val, by
        have := (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2.isLt
        have := (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1.isLt
        omega⟩ : Fin (2 * n - 1)) = ⟨i.val + j.val, by omega⟩ := Fin.ext (by simp)
    rw [hidx]; dsimp [zQ]; ring
  have hAz (p : Fin (n * n)) :
      (stageBIneqMat n *ᵥ z) p =
        (((-(Matrix.hankelStructureMatrix n ℚ) *ᵥ zQ) p : ℚ) : ℝ) := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Rat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [stageBIneqMat_ratCast, Rat.cast_mul]
  rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ Rat.cast_nonneg.mpr (hmu_nn p), fun p ↦ ?_, ?_⟩
  · rw [hAz p, stageBIneqRhs_ratCast]
    refine Rat.cast_le.mpr (sub_nonpos.mp ?_)
    rw [hAzQ p, neg_nonpos]; exact hu_nn _
  · rw [hAz p, stageBIneqRhs_ratCast, ← Rat.cast_sub, hAzQ p, Rat.cast_neg, mul_neg,
      ← Rat.cast_mul, hcomp p, Rat.cast_zero, neg_zero]
  · ext k
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, stageBLinearReal_ratCast,
      Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hHz : (∑ j : Fin (2 * n - 1), ((2 : ℝ) • stageBHessianReal x) k j * z j) =
        (((((2 : ℚ) • ((Matrix.hankelActionMatrix xQ)ᵀ *
          Matrix.hankelActionMatrix xQ)) *ᵥ zQ) k : ℚ) : ℝ) := by
      rw [Matrix.mulVec, dotProduct, Rat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [stageBHessianReal_ratCast, Rat.cast_mul]
    have hATmu : (∑ p : Fin (n * n), (stageBIneqMat n)ᵀ k p * mu p) =
        (((-(Matrix.hankelStructureMatrix n ℚ))ᵀ *ᵥ muQ) k : ℚ) := by
      rw [Matrix.mulVec, dotProduct, Rat.cast_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Matrix.transpose_apply, Matrix.transpose_apply, stageBIneqMat_ratCast, Rat.cast_mul]
    have hlin :
        (((-2 : ℚ) • ((Matrix.hankelActionMatrix xQ)ᵀ *ᵥ
          (fun i : Fin n ↦
            lamQ * xQ i - ∑ j : Fin n, gQ ⟨i.val + j.val, by omega⟩ * xQ j))) k) =
          2 * ∑ i : Fin n, Matrix.hankelActionMatrix xQ i k *
            ((∑ j : Fin n, gQ ⟨i.val + j.val, by omega⟩ * xQ j) - lamQ * xQ i) := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hquad :
        ((((2 : ℚ) • ((Matrix.hankelActionMatrix xQ)ᵀ *
          Matrix.hankelActionMatrix xQ)) *ᵥ zQ) k) =
          2 * ∑ i : Fin n, Matrix.hankelActionMatrix xQ i k *
            (∑ j : Fin n, zQ ⟨i.val + j.val, by omega⟩ * xQ j) := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; congr 1
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcz : (∑ m : Fin (2 * n - 1),
          Matrix.hankelActionMatrix xQ i k * Matrix.hankelActionMatrix xQ i m * zQ m) =
          Matrix.hankelActionMatrix xQ i k * (Matrix.hankelActionMatrix xQ *ᵥ zQ) i := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hcz, Matrix.hankelActionMatrix_mulVec_eq_hankelOfVec_mulVec, Matrix.mulVec, dotProduct]
      simp only [Matrix.hankelOfVec_apply]
    have hmu_term : (((-(Matrix.hankelStructureMatrix n ℚ))ᵀ *ᵥ muQ) k) =
        -(∑ p : Fin (n * n), Matrix.hankelStructureMatrix n ℚ p k * muQ p) := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Matrix.transpose_apply, Matrix.neg_apply, neg_mul]
    rw [hHz, hATmu, ← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_zero]
    congr 1
    rw [hlin, hquad, hmu_term, ← mul_add, ← Finset.sum_add_distrib]
    have hcomb :
        (∑ i : Fin n, (Matrix.hankelActionMatrix xQ i k *
            ((∑ j : Fin n, gQ ⟨i.val + j.val, by omega⟩ * xQ j) - lamQ * xQ i) +
          Matrix.hankelActionMatrix xQ i k *
            (∑ j : Fin n, zQ ⟨i.val + j.val, by omega⟩ * xQ j))) =
          ∑ i : Fin n, Matrix.hankelActionMatrix xQ i k *
            ((∑ j : Fin n, uQ ⟨i.val + j.val, by omega⟩ * xQ j) - lamQ * xQ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add]; congr 1
      have hsum_u : (∑ j : Fin n, gQ ⟨i.val + j.val, by omega⟩ * xQ j) +
          (∑ j : Fin n, zQ ⟨i.val + j.val, by omega⟩ * xQ j) =
          ∑ j : Fin n, uQ ⟨i.val + j.val, by omega⟩ * xQ j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [zQ]; ring
      linarith
    rw [hcomb, ← sub_eq_add_neg]
    exact hstat k

private lemma isStageBMinimizer_of_rat_kkt {n : ℕ} (gQ : Fin (2 * n - 1) → ℚ)
    (lamQ : ℚ) (xQ : Fin n → ℚ) (uQ : Fin (2 * n - 1) → ℚ) (muQ : Fin (n * n) → ℚ)
    (hu_nn : ∀ k : Fin (2 * n - 1), 0 ≤ uQ k)
    (hmu_nn : ∀ p : Fin (n * n), 0 ≤ muQ p)
    (hcomp : ∀ p : Fin (n * n),
      muQ p * uQ ⟨(finProdFinEquiv.symm p : Fin n × Fin n).2.val +
        (finProdFinEquiv.symm p : Fin n × Fin n).1.val, by
        have h1 := (finProdFinEquiv.symm p : Fin n × Fin n).2.isLt
        have h2 := (finProdFinEquiv.symm p : Fin n × Fin n).1.isLt
        omega⟩ = 0)
    (hstat : ∀ k : Fin (2 * n - 1),
      2 * (∑ i : Fin n, Matrix.hankelActionMatrix xQ i k *
        ((∑ j : Fin n, uQ ⟨i.val + j.val, by omega⟩ * xQ j) - lamQ * xQ i)) -
        (∑ p : Fin (n * n), Matrix.hankelStructureMatrix n ℚ p k * muQ p) = 0) :
    IsStageBMinimizer (Matrix.hankelOfVec n (fun k ↦ (gQ k : ℝ)))
      (Complex.ofReal ((lamQ : ℚ) : ℝ))
      (fun i ↦ Complex.ofReal ((xQ i : ℚ) : ℝ))
      (fun k ↦ ((uQ k - gQ k : ℚ) : ℝ)) :=
  (isStageBMinimizer_iff_isQPPrimalOpt _ _ _ _).mpr
    (Optimization.isQPPrimalOpt_of_isQPKKT
      ((posSemidef_stageBHessianReal _).smul (by norm_num))
      (isQPKKT_of_rat_kkt gQ lamQ xQ uQ muQ hu_nn hmu_nn hcomp hstat))

end Helpers

/-! ### 1. Negative-Eigenvalue `3 × 3` Infeasibility Counterexample -/

section Sec1Counterexample

/-- Zero `3 × 3` real Hankel matrix for the negative-eigenvalue infeasibility counterexample. -/
def sec1CounterexampleH : Matrix (Fin 3) (Fin 3) ℝ := 0

/-- Definitional formula for `sec1CounterexampleH`. -/
theorem sec1CounterexampleH_def : sec1CounterexampleH = 0 := rfl

/-- Prescribed negative eigenvalue `-1` for the `3 × 3` infeasibility counterexample. -/
def sec1CounterexampleLam : ℂ := -1

/-- Definitional formula for `sec1CounterexampleLam`. -/
theorem sec1CounterexampleLam_def : sec1CounterexampleLam = -1 := rfl

/-- Prescribed all-ones vector `[1, 1, 1]ᵀ` for the `3 × 3` infeasibility counterexample. -/
def sec1CounterexampleX : Fin 3 → ℂ := fun _ ↦ 1

/-- Definitional formula for `sec1CounterexampleX`. -/
theorem sec1CounterexampleX_def : sec1CounterexampleX = fun _ ↦ 1 := rfl

/-- The `3 × 3` zero matrix with prescribed eigenpair `(-1, [1, 1, 1]ᵀ)` has no nonnegative
Hankel realization: Stage A is infeasible (verified directly by anti-diagonal coordinates) and
no entrywise nonnegative `3 × 3` Hankel matrix admits `(-1, [1, 1, 1]ᵀ)` as an eigenpair
(certified via `Matrix.not_mulVec_eq_smul_of_nonneg_of_neg`). -/
theorem sec1_counterexample_infeasible :
    ¬ StageAFeasible sec1CounterexampleH sec1CounterexampleLam sec1CounterexampleX ∧
      ¬ ∃ Hhat : Matrix (Fin 3) (Fin 3) ℝ,
        Hhat.IsHankelMatrix ∧ EntrywiseNonneg Hhat ∧
          Hhat.map Complex.ofReal *ᵥ sec1CounterexampleX =
            sec1CounterexampleLam • sec1CounterexampleX := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [isStageAFeasible_iff] at hz
    have hnn : ∀ j : Fin 3, 0 ≤ z ⟨j.val, by omega⟩ := by
      intro j
      have hp := hz.2 (finProdFinEquiv (j, (0 : Fin 3)))
      rw [Pi.neg_apply, Matrix.vecFin_finProdFinEquiv, sec1CounterexampleH_def,
        Matrix.zero_apply, neg_zero, Matrix.mulVec, dotProduct] at hp
      have hsum :
          (∑ k : Fin 5,
            Matrix.hankelStructureMatrix 3 ℝ (finProdFinEquiv (j, (0 : Fin 3))) k * z k) =
            z ⟨j.val, by omega⟩ := by
        simp only [Matrix.hankelStructureMatrix_apply_finProdFinEquiv, Fin.coe_ofNat_eq_mod,
          Nat.zero_mod, zero_add, ite_mul, one_mul, zero_mul]
        have hcongr :
            (∑ k : Fin 5, if j.val = k.val then z k else 0) =
              ∑ k : Fin 5, if (⟨j.val, by omega⟩ : Fin 5) = k then z k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by simp [Fin.ext_iff]
        rw [hcongr, Finset.sum_ite_eq]
        simp
      linarith
    have hz0 : 0 ≤ z 0 := hnn 0
    have hz1 : 0 ≤ z 1 := hnn 1
    have hz2 : 0 ≤ z 2 := hnn 2
    have hrow0 := congrArg (fun v : Fin 3 → ℂ ↦ (v 0).re) hz.1
    rw [Matrix.mulVec, dotProduct, Complex.re_sum, targetResidual_apply, Complex.sub_re] at hrow0
    have hlhs :
        (∑ k : Fin 5,
          (constraintMatrix sec1CounterexampleX 0 k * (Complex.ofReal ∘ z) k).re) =
          z 0 + z 1 + z 2 := by
      have hC (k : Fin 5) :
          (constraintMatrix sec1CounterexampleX 0 k * (Complex.ofReal ∘ z) k).re =
            if k.val < 3 then z k else 0 := by
        rw [constraintMatrix_apply, Function.comp_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
        simp only [sec1CounterexampleX_def, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
        split_ifs with hk
        · have hcongr :
              (∑ j : Fin 3, (if j.val = k.val then (1 : ℂ) else 0).re) =
                ∑ j : Fin 3, if (⟨k.val, hk⟩ : Fin 3) = j then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : j.val = k.val
              · have hfj : (⟨k.val, hk⟩ : Fin 3) = j := Fin.ext hj.symm
                simp [hj, hfj]
              · have hfj : (⟨k.val, hk⟩ : Fin 3) ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
                simp [hj, hfj]
          rw [hcongr, Finset.sum_ite_eq]
          simp
        · have hzero : (∑ j : Fin 3, (if j.val = k.val then (1 : ℂ) else 0).re) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hj : j.val ≠ k.val := by omega
              simp [hj]
          rw [hzero, zero_mul]
      simp_rw [hC, Fin.sum_univ_five]
      norm_num
    have hrhs :
        (sec1CounterexampleLam * sec1CounterexampleX 0).re -
          ((sec1CounterexampleH.map Complex.ofReal *ᵥ sec1CounterexampleX) 0).re = -1 := by
      simp [sec1CounterexampleLam_def, sec1CounterexampleX_def, sec1CounterexampleH_def]
    rw [hlhs, hrhs] at hrow0
    linarith
  · rintro ⟨Hhat, _, hnn, heig⟩
    let xR : Fin 3 → ℝ := fun _ ↦ 1
    have hx_eq : sec1CounterexampleX = Complex.ofReal ∘ xR := rfl
    have heigR : Hhat *ᵥ xR = (-1 : ℝ) • xR := by
      ext i
      have hi := congrArg (fun v : Fin 3 → ℂ ↦ (v i).re) heig
      rw [hx_eq, Matrix.mulVec, dotProduct, Complex.re_sum] at hi
      have hlhs :
          (∑ j : Fin 3, ((Hhat.map Complex.ofReal) i j * (Complex.ofReal ∘ xR) j).re) =
            (Hhat *ᵥ xR) i := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [xR]
      have hrhs : ((sec1CounterexampleLam • (Complex.ofReal ∘ xR)) i).re = ((-1 : ℝ) • xR) i := by
        simp [sec1CounterexampleLam_def, xR]
      rw [hlhs, hrhs] at hi
      exact hi
    have hx0 : xR ≠ 0 := fun h ↦ by
      have h0 : xR 0 = 0 := by rw [h]; rfl
      norm_num [xR] at h0
    exact Matrix.not_mulVec_eq_smul_of_nonneg_of_neg (entrywiseNonneg_iff.mp hnn)
      (fun _ ↦ zero_le_one) hx0 (by norm_num : (-1 : ℝ) < 0) heigR

end Sec1Counterexample

/-! ### 2. First Numerical Experiment: Feasible `5 × 5` Hankel Eigenpair -/

section Example1

/-- Anti-diagonal generator vector in `ℚ` for the `5 × 5` Hankel matrix in the first
numerical experiment. -/
def example1GenQ : Fin 9 → ℚ :=
  ![903 / 10000, -14229 / 10000, 694 / 10000, -928 / 10000, 14677 / 10000,
    13898 / 10000, -3613 / 10000, -5182 / 10000, 1594 / 10000]

/-- Definitional formula for `example1GenQ`. -/
theorem example1GenQ_def :
    example1GenQ =
      ![903 / 10000, -14229 / 10000, 694 / 10000, -928 / 10000, 14677 / 10000,
        13898 / 10000, -3613 / 10000, -5182 / 10000, 1594 / 10000] := rfl

/-- Initial `5 × 5` real Hankel matrix `H` in the first numerical experiment. -/
def example1H : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.hankelOfVec 5 (fun k ↦ (example1GenQ k : ℝ))

/-- Definitional formula for `example1H`. -/
theorem example1H_def :
    example1H = Matrix.hankelOfVec 5 (fun k ↦ (example1GenQ k : ℝ)) := rfl

/-- Prescribed eigenvalue `λ = 1.301415` in the first numerical experiment. -/
def example1Lam : ℂ := Complex.ofReal ((1301415 / 1000000 : ℚ) : ℝ)

/-- Definitional formula for `example1Lam`. -/
theorem example1Lam_def : example1Lam = Complex.ofReal ((1301415 / 1000000 : ℚ) : ℝ) := rfl

/-- Prescribed eigenvector coordinates in `ℚ` for the first numerical experiment. -/
def example1XVecQ : Fin 5 → ℚ :=
  ![-2392 / 10000, -5470 / 10000, -7013 / 10000, -3812 / 10000, 806 / 10000]

/-- Definitional formula for `example1XVecQ`. -/
theorem example1XVecQ_def :
    example1XVecQ =
      ![-2392 / 10000, -5470 / 10000, -7013 / 10000, -3812 / 10000, 806 / 10000] := rfl

/-- Prescribed complex eigenvector `x` in the first numerical experiment. -/
def example1X : Fin 5 → ℂ := fun i ↦ Complex.ofReal ((example1XVecQ i : ℚ) : ℝ)

/-- Definitional formula for `example1X`. -/
theorem example1X_def : example1X = fun i ↦ Complex.ofReal ((example1XVecQ i : ℚ) : ℝ) := rfl

/-- Exact rational nonnegative Hankel anti-diagonal generator vector realizing
`(example1Lam, example1X)` supported on `{0, 3, 4, 7, 8}`. -/
def example1ExactHhatQ : Fin 9 → ℚ :=
  ![5071220230005261 / 6776662536800000, 0, 0,
    1513227318891 / 2833052900000,
    5013380879127 / 5666105800000, 0, 0,
    131059122771123 / 91337625496000,
    9858953293752809589 / 920226576872200000]

/-- Definitional formula for `example1ExactHhatQ`. -/
theorem example1ExactHhatQ_def :
    example1ExactHhatQ =
      ![5071220230005261 / 6776662536800000, 0, 0,
        1513227318891 / 2833052900000,
        5013380879127 / 5666105800000, 0, 0,
        131059122771123 / 91337625496000,
        9858953293752809589 / 920226576872200000] := rfl

/-- Exact rational Stage A parameter vector `z : Fin 9 → ℝ` realizing `(example1Lam, example1X)`
with nonnegative Hankel matrix supported on anti-diagonals `{0, 3, 4, 7, 8}`. -/
def example1ExactZ : Fin 9 → ℝ :=
  fun k ↦ ((example1ExactHhatQ k - example1GenQ k : ℚ) : ℝ)

/-- Definitional formula for `example1ExactZ`. -/
theorem example1ExactZ_def :
    example1ExactZ = fun k ↦ ((example1ExactHhatQ k - example1GenQ k : ℚ) : ℝ) := rfl

/-- Exact Stage A feasibility certificate for the first numerical experiment: `example1H` is
Hankel, `example1X` is nonzero, and `StageAFeasible example1H example1Lam example1X` holds. -/
theorem example1_stageA_feasible :
    example1H.IsHankelMatrix ∧
      example1X ≠ 0 ∧
      StageAFeasible example1H example1Lam example1X := by
  refine ⟨Matrix.isHankelMatrix_hankelOfVec 5 _,
    ratCast_complex_vec_ne_zero 0 (by simp [example1XVecQ_def]), ?_⟩
  refine ⟨example1ExactZ, ?_⟩
  rw [example1H_def, example1Lam_def, example1X_def, example1ExactZ_def]
  refine isStageAFeasible_of_rat (n := 5) example1GenQ
    (fun k ↦ example1ExactHhatQ k - example1GenQ k)
    (1301415 / 1000000) example1XVecQ (fun k ↦ ?_) (fun i ↦ ?_)
  · rw [example1ExactHhatQ_def]
    fin_cases k <;> norm_num
  · rw [example1ExactHhatQ_def]
    simp only [Fin.sum_univ_five, example1XVecQ_def]
    fin_cases i <;> norm_num

/-- Anti-diagonal generator vector in `ℚ` for the displayed rounded solution `Hhat` in the
first numerical experiment. -/
def example1DisplayedGenQ : Fin 9 → ℚ :=
  ![7482 / 10000, 0, 0, 5342 / 10000, 8847 / 10000, 0, 0, 14354 / 10000, 107154 / 10000]

/-- Definitional formula for `example1DisplayedGenQ`. -/
theorem example1DisplayedGenQ_def :
    example1DisplayedGenQ =
      ![7482 / 10000, 0, 0, 5342 / 10000, 8847 / 10000, 0, 0,
        14354 / 10000, 107154 / 10000] := rfl

/-- Displayed rounded `5 × 5` matrix `Hhat` from the first numerical experiment. -/
def example1DisplayedHhat : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.hankelOfVec 5 (fun k ↦ (example1DisplayedGenQ k : ℝ))

/-- Definitional formula for `example1DisplayedHhat`. -/
theorem example1DisplayedHhat_def :
    example1DisplayedHhat = Matrix.hankelOfVec 5 (fun k ↦ (example1DisplayedGenQ k : ℝ)) := rfl

/-- The displayed matrix `example1DisplayedHhat` in the first numerical experiment is an
entrywise nonnegative Hankel matrix. -/
theorem example1_displayed_isNonnegHankel :
    example1DisplayedHhat.IsHankelMatrix ∧ EntrywiseNonneg example1DisplayedHhat := by
  refine ⟨Matrix.isHankelMatrix_hankelOfVec 5 _, hankelOfVec_ratCast_nonneg fun k ↦ ?_⟩
  fin_cases k <;> simp [example1DisplayedGenQ_def] <;> norm_num

private def example1KKTNuQ : Fin 5 → ℚ :=
  ![4459287602932221 / 810488839401280,
    -323900219896095839468166565866937 / 447966168021639391429685272360,
    2717127785916189419475457982046227 / 1791864672086557565718741089440,
    -4990048600952734013536 / 3736326953080928245,
    -9712269177399380909 / 37085131047949660]

private def example1KKTMuQ : Fin 9 → ℚ :=
  ![0,
    242087345225595531181765184291835817 / 1378357440066582742860570068800000,
    1021932245994058037945615896216377799 / 35837293441731151314374821788800000,
    0, 0,
    1937182346043451615166943199010581491 / 4479661680216393914296852723600000,
    7321225682621892840711509814643107797 / 8959323360432787828593705447200000,
    0, 0]

private lemma example1_stageA_kkt_stat :
    ∀ k : Fin 9,
      2 * (Matrix.antiDiagCount 5 k.val : ℚ) * (example1ExactHhatQ k - example1GenQ k) +
        (∑ i : Fin 5, Matrix.hankelActionMatrix example1XVecQ i k * example1KKTNuQ i) =
        example1KKTMuQ k := by
  intro k
  simp only [Fin.sum_univ_five, Matrix.hankelActionMatrix_apply, Matrix.antiDiagCount_def,
    example1XVecQ_def, example1ExactHhatQ_def, example1GenQ_def]
  fin_cases k <;> norm_num [example1KKTNuQ, example1KKTMuQ]

/-- Exact global Stage A optimality, uniqueness, and Frobenius-norm bound for
`example1ExactZ` in the first numerical experiment (`‖ΔH*‖_F ≈ 11.6149`). -/
theorem example1_exact_stageA_minimizer :
    IsStageAMinimizer example1H example1Lam example1X example1ExactZ ∧
      (∃! zStar, IsStageAMinimizer example1H example1Lam example1X zStar) ∧
      (1161 / 100 : ℝ) < ‖perturbationMatrix 5 example1ExactZ‖ ∧
      ‖perturbationMatrix 5 example1ExactZ‖ < (1162 / 100 : ℝ) := by
  have hmin : IsStageAMinimizer example1H example1Lam example1X example1ExactZ := by
    rw [example1H_def, example1Lam_def, example1X_def, example1ExactZ_def]
    refine isStageAMinimizer_of_rat_kkt example1GenQ (1301415 / 1000000)
      example1XVecQ example1ExactHhatQ example1KKTNuQ example1KKTMuQ
      (fun k ↦ by fin_cases k <;> simp [example1ExactHhatQ_def] <;> norm_num)
      (fun i ↦ by
        rw [example1ExactHhatQ_def]
        simp only [Fin.sum_univ_five, example1XVecQ_def]
        fin_cases i <;> norm_num)
      (fun k ↦ by fin_cases k <;> simp [example1KKTMuQ] <;> norm_num)
      (fun k ↦ by fin_cases k <;> simp [example1KKTMuQ, example1ExactHhatQ_def])
      example1_stageA_kkt_stat
  have huniq : ∃! zStar, IsStageAMinimizer example1H example1Lam example1X zStar :=
    theorem_one_stageA_existsUnique example1H example1Lam example1X ⟨example1ExactZ, hmin.feasible⟩
  have hobj_eq : stageAObj 5 example1ExactZ =
      ((∑ k : Fin 9, (Matrix.antiDiagCount 5 k.val : ℚ) *
        (example1ExactHhatQ k - example1GenQ k) ^ 2 : ℚ) : ℝ) := by
    rw [stageAObj_eq_sum, Rat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [example1ExactZ_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow]
  have hsum_bounds : (1161 / 100 : ℚ) ^ 2 <
      (∑ k : Fin 9, (Matrix.antiDiagCount 5 k.val : ℚ) *
        (example1ExactHhatQ k - example1GenQ k) ^ 2) ∧
      (∑ k : Fin 9, (Matrix.antiDiagCount 5 k.val : ℚ) *
        (example1ExactHhatQ k - example1GenQ k) ^ 2) < (1162 / 100 : ℚ) ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp only [Matrix.antiDiagCount_def, example1ExactHhatQ_def, example1GenQ_def]
    constructor <;> norm_num
  have hlowR : (1161 / 100 : ℝ) ^ 2 < ‖perturbationMatrix 5 example1ExactZ‖ ^ 2 := by
    rw [← stageAObj_eq_frobenius_norm_sq, hobj_eq]
    simpa using Rat.cast_lt (K := ℝ).mpr hsum_bounds.1
  have hhighR : ‖perturbationMatrix 5 example1ExactZ‖ ^ 2 < (1162 / 100 : ℝ) ^ 2 := by
    rw [← stageAObj_eq_frobenius_norm_sq, hobj_eq]
    simpa using Rat.cast_lt (K := ℝ).mpr hsum_bounds.2
  have hnorm_nn : 0 ≤ ‖perturbationMatrix 5 example1ExactZ‖ := norm_nonneg _
  exact ⟨hmin, huniq, by nlinarith, by nlinarith⟩

end Example1

/-! ### 3. Second Numerical Experiment: Infeasible `5 × 5` Case and Exact KKT Minimizer -/

section Example2

/-- Anti-diagonal generator vector in `ℚ` for the `5 × 5` Hankel matrix in the second
numerical experiment. -/
def example2GenQ : Fin 9 → ℚ :=
  ![-11923 / 10000, 12917 / 10000, 3320 / 10000, -6178 / 10000, 4433 / 10000,
    -8108 / 10000, -862 / 10000, 17344 / 10000, 6217 / 10000]

/-- Definitional formula for `example2GenQ`. -/
theorem example2GenQ_def :
    example2GenQ =
      ![-11923 / 10000, 12917 / 10000, 3320 / 10000, -6178 / 10000, 4433 / 10000,
        -8108 / 10000, -862 / 10000, 17344 / 10000, 6217 / 10000] := rfl

/-- Initial `5 × 5` real Hankel matrix `H` in the second numerical experiment. -/
def example2H : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.hankelOfVec 5 (fun k ↦ (example2GenQ k : ℝ))

/-- Definitional formula for `example2H`. -/
theorem example2H_def :
    example2H = Matrix.hankelOfVec 5 (fun k ↦ (example2GenQ k : ℝ)) := rfl

/-- Prescribed eigenvalue `λ = 0.152982` in the second numerical experiment. -/
def example2Lam : ℂ := Complex.ofReal ((152982 / 1000000 : ℚ) : ℝ)

/-- Definitional formula for `example2Lam`. -/
theorem example2Lam_def : example2Lam = Complex.ofReal ((152982 / 1000000 : ℚ) : ℝ) := rfl

/-- Prescribed eigenvector coordinates in `ℚ` for the second numerical experiment. -/
def example2XVecQ : Fin 5 → ℚ :=
  ![7298 / 10000, 2273 / 10000, 6387 / 10000, -18 / 10000, 881 / 10000]

/-- Definitional formula for `example2XVecQ`. -/
theorem example2XVecQ_def :
    example2XVecQ =
      ![7298 / 10000, 2273 / 10000, 6387 / 10000, -18 / 10000, 881 / 10000] := rfl

/-- Prescribed complex eigenvector `x` in the second numerical experiment. -/
def example2X : Fin 5 → ℂ := fun i ↦ Complex.ofReal ((example2XVecQ i : ℚ) : ℝ)

/-- Definitional formula for `example2X`. -/
theorem example2X_def : example2X = fun i ↦ Complex.ofReal ((example2XVecQ i : ℚ) : ℝ) := rfl

/-- Stage A infeasibility certificate for the second numerical experiment via the Farkas dual
vector `(0, 0, 0, 50, 1)`: for any entrywise nonnegative `5 × 5` Hankel matrix `Hhat`,
`50 * (Hhat *ᵥ x_real) 3 + (Hhat *ᵥ x_real) 4 ≥ 0` because every anti-diagonal coefficient
is nonnegative, whereas `50 * (lam_real * x_real 3) + lam_real * x_real 4 < 0`. -/
theorem example2_stageA_infeasible :
    example2H.IsHankelMatrix ∧
      example2X ≠ 0 ∧
      ¬ StageAFeasible example2H example2Lam example2X := by
  refine ⟨Matrix.isHankelMatrix_hankelOfVec 5 _,
    ratCast_complex_vec_ne_zero 0 (by simp [example2XVecQ_def]), ?_⟩
  rw [stageAFeasible_iff_exists_isExactRealization]
  rintro ⟨ΔH, hΔ⟩
  rw [isExactRealization_iff] at hΔ
  let Hhat : Matrix (Fin 5) (Fin 5) ℝ := example2H + ΔH
  have hHank : Hhat.IsHankelMatrix := (Matrix.isHankelMatrix_hankelOfVec 5 _).add hΔ.1
  let h : Fin 9 → ℝ := Matrix.vecOfHankel Hhat
  have hHhat_eq : Hhat = Matrix.hankelOfVec 5 h := hHank.hankelOfVec_vecOfHankel.symm
  have hnn : ∀ k : Fin 9, 0 ≤ h k := by
    intro k
    have hij : 0 ≤ Hhat (if hk : k.val < 5 then ⟨k.val, hk⟩ else ⟨4, by omega⟩)
        (if hk : k.val < 5 then ⟨0, by omega⟩ else ⟨k.val - 4, by omega⟩) :=
      hΔ.2.1 _ _
    rw [hHhat_eq, Matrix.hankelOfVec_apply] at hij
    split_ifs at hij with hk
    · have hk' : (⟨k.val + 0, by omega⟩ : Fin 9) = k := Fin.ext (add_zero k.val)
      rwa [hk'] at hij
    · have hk' : (⟨4 + (k.val - 4), by omega⟩ : Fin 9) = k := Fin.ext (by dsimp; omega)
      rwa [hk'] at hij
  have row_eq (i : Fin 5) :
      ((Hhat.map Complex.ofReal *ᵥ example2X) i).re =
        ((example2Lam • example2X) i).re :=
    congrArg Complex.re (congr_fun hΔ.2.2 i)
  have hrow3 := row_eq 3
  have hrow4 := row_eq 4
  have hx0 : example2X 0 = Complex.ofReal (7298 / 10000 : ℝ) := by
    rw [example2X_def]; norm_num [example2XVecQ_def]
  have hx1 : example2X 1 = Complex.ofReal (2273 / 10000 : ℝ) := by
    rw [example2X_def]; norm_num [example2XVecQ_def]
  have hx2 : example2X 2 = Complex.ofReal (6387 / 10000 : ℝ) := by
    rw [example2X_def]; norm_num [example2XVecQ_def]
  have hx3 : example2X 3 = Complex.ofReal (-18 / 10000 : ℝ) := by
    rw [example2X_def]; norm_num [example2XVecQ_def]
  have hx4 : example2X 4 = Complex.ofReal (881 / 10000 : ℝ) := by
    rw [example2X_def]; norm_num [example2XVecQ_def]
  have hk3 : (⟨3, by decide⟩ : Fin 9) = 3 := rfl
  have hk4 : (⟨4, by decide⟩ : Fin 9) = 4 := rfl
  have hk5 : (⟨5, by decide⟩ : Fin 9) = 5 := rfl
  have hk6 : (⟨6, by decide⟩ : Fin 9) = 6 := rfl
  have hk7 : (⟨7, by decide⟩ : Fin 9) = 7 := rfl
  have hk8 : (⟨8, by decide⟩ : Fin 9) = 8 := rfl
  have hcomb :
      50 * ((Hhat.map Complex.ofReal *ᵥ example2X) 3).re +
        ((Hhat.map Complex.ofReal *ᵥ example2X) 4).re =
        (364900 / 10000 : ℝ) * h 3 + (120948 / 10000 : ℝ) * h 4 +
          (321623 / 10000 : ℝ) * h 5 + (5487 / 10000 : ℝ) * h 6 +
          (44032 / 10000 : ℝ) * h 7 + (881 / 10000 : ℝ) * h 8 := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.re_sum,
      Fin.sum_univ_five, Fin.sum_univ_five, hx0, hx1, hx2, hx3, hx4]
    simp only [Matrix.map_apply, hHhat_eq, Matrix.hankelOfVec_apply, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero, Nat.reduceAdd,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hk3, hk4, hk5, hk6, hk7, hk8]
    ring
  have hnonneg :
      0 ≤ 50 * ((Hhat.map Complex.ofReal *ᵥ example2X) 3).re +
        ((Hhat.map Complex.ofReal *ᵥ example2X) 4).re := by
    rw [hcomb]
    have h3 := hnn 3
    have h4 := hnn 4
    have h5 := hnn 5
    have h6 := hnn 6
    have h7 := hnn 7
    have h8 := hnn 8
    positivity
  have hneg :
      50 * ((example2Lam • example2X) 3).re + ((example2Lam • example2X) 4).re < 0 := by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx3, hx4, example2Lam_def]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    norm_num
  linarith

/-- Anti-diagonal generator vector in `ℚ` for the displayed matrix `Hhat` in the second
numerical experiment. -/
def example2DisplayedGenQ : Fin 9 → ℚ :=
  ![0, 2849 / 10000, 746 / 10000, 0, 0, 0, 1552 / 10000, 0, 0]

/-- Definitional formula for `example2DisplayedGenQ`. -/
theorem example2DisplayedGenQ_def :
    example2DisplayedGenQ =
      ![0, 2849 / 10000, 746 / 10000, 0, 0, 0, 1552 / 10000, 0, 0] := rfl

/-- Displayed `5 × 5` matrix `Hhat` from the second numerical experiment. -/
def example2DisplayedHhat : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.hankelOfVec 5 (fun k ↦ (example2DisplayedGenQ k : ℝ))

/-- Definitional formula for `example2DisplayedHhat`. -/
theorem example2DisplayedHhat_def :
    example2DisplayedHhat = Matrix.hankelOfVec 5 (fun k ↦ (example2DisplayedGenQ k : ℝ)) := rfl

/-- The displayed matrix `example2DisplayedHhat` in the second numerical experiment is an
entrywise nonnegative Hankel matrix, yet it does not minimize the eigenpair residual among
nonnegative Hankel matrices since the zero matrix `0` achieves a strictly smaller residual. -/
theorem example2_displayed_not_stageB_optimal :
    example2DisplayedHhat.IsHankelMatrix ∧
      EntrywiseNonneg example2DisplayedHhat ∧
      (0 : Matrix (Fin 5) (Fin 5) ℝ).IsHankelMatrix ∧
      EntrywiseNonneg (0 : Matrix (Fin 5) (Fin 5) ℝ) ∧
      eigenpairResidual (0 : Matrix (Fin 5) (Fin 5) ℝ) example2Lam example2X <
        eigenpairResidual example2DisplayedHhat example2Lam example2X := by
  refine ⟨Matrix.isHankelMatrix_hankelOfVec 5 _,
    hankelOfVec_ratCast_nonneg (fun k ↦ by
      fin_cases k <;> simp [example2DisplayedGenQ_def] <;> norm_num),
    Matrix.isHankelMatrix_zero, entrywiseNonneg_zero, ?_⟩
  have h0_eq : (0 : Matrix (Fin 5) (Fin 5) ℝ) =
      Matrix.hankelOfVec 5 (fun _ : Fin 9 ↦ ((0 : ℚ) : ℝ)) := by
    ext i j
    rw [Matrix.zero_apply, Matrix.hankelOfVec_apply, Rat.cast_zero]
  have hsq0 := eigenpairResidual_sq_hankelOfVec_rat (fun _ : Fin 9 ↦ (0 : ℚ))
    (152982 / 1000000) example2XVecQ
  have hsqDisp := eigenpairResidual_sq_hankelOfVec_rat example2DisplayedGenQ
    (152982 / 1000000) example2XVecQ
  have hltQ :
      (∑ i : Fin 5,
        (∑ j : Fin 5, (0 : ℚ) * example2XVecQ j - (152982 / 1000000 : ℚ) * example2XVecQ i) ^ 2) <
      ∑ i : Fin 5,
        (∑ j : Fin 5,
          example2DisplayedGenQ ⟨i.val + j.val, by omega⟩ * example2XVecQ j -
            (152982 / 1000000 : ℚ) * example2XVecQ i) ^ 2 := by
    simp only [Fin.sum_univ_five, example2DisplayedGenQ_def, example2XVecQ_def]
    norm_num
  have hltR :
      eigenpairResidual (0 : Matrix (Fin 5) (Fin 5) ℝ) example2Lam example2X ^ 2 <
        eigenpairResidual example2DisplayedHhat example2Lam example2X ^ 2 := by
    rw [example2Lam_def, example2X_def, example2DisplayedHhat_def, h0_eq, hsq0, hsqDisp]
    exact Rat.cast_lt.mpr hltQ
  nlinarith [eigenpairResidual_nonneg (0 : Matrix (Fin 5) (Fin 5) ℝ) example2Lam example2X,
    eigenpairResidual_nonneg example2DisplayedHhat example2Lam example2X]

/-- Exact rational nonnegative Hankel anti-diagonal generator vector achieving the global
minimum Stage B eigenpair residual in the second numerical experiment. -/
def example2ExactUStarQ : Fin 9 → ℚ :=
  ![3165957237000130408593 / 88091976369563189200000,
    406851949312913799 / 60353505323077000000,
    13576846867461 / 103373364831250,
    0, 0, 0,
    47826176229 / 2266338500000,
    0, 0]

/-- Definitional formula for `example2ExactUStarQ`. -/
theorem example2ExactUStarQ_def :
    example2ExactUStarQ =
      ![3165957237000130408593 / 88091976369563189200000,
        406851949312913799 / 60353505323077000000,
        13576846867461 / 103373364831250,
        0, 0, 0,
        47826176229 / 2266338500000,
        0, 0] := rfl

private def example2KKTLamQ : Fin 25 → ℚ :=
  fun p ↦
    if p = 15 then 4907805348732849 / 14164615625000000000
    else if p = 20 then 616957104184569 / 5665846250000000000
    else if p = 21 then 8598956234932809 / 28329231250000000000
    else if p = 23 then 1184852712765429 / 28329231250000000000
    else if p = 24 then 1669686623667 / 14164615625000000000
    else 0

/-- Exact rational Stage B global minimizer `z* : Fin 9 → ℝ` for the second numerical
experiment, supported on anti-diagonals `{0, 1, 2, 6}`. -/
def example2ExactZStar : Fin 9 → ℝ :=
  fun k ↦ ((example2ExactUStarQ k - example2GenQ k : ℚ) : ℝ)

/-- Definitional formula for `example2ExactZStar`. -/
theorem example2ExactZStar_def :
    example2ExactZStar = fun k ↦ ((example2ExactUStarQ k - example2GenQ k : ℚ) : ℝ) := rfl

private lemma example2_kkt_comp :
    ∀ p : Fin 25,
      example2KKTLamQ p * example2ExactUStarQ ⟨(finProdFinEquiv.symm p : Fin 5 × Fin 5).2.val +
        (finProdFinEquiv.symm p : Fin 5 × Fin 5).1.val,
        by
          have h1 := (finProdFinEquiv.symm p : Fin 5 × Fin 5).2.isLt
          have h2 := (finProdFinEquiv.symm p : Fin 5 × Fin 5).1.isLt
          omega⟩ = 0 := by
  have hzero_at (p : Fin 25) (k : Fin 9)
      (hidx : (⟨(finProdFinEquiv.symm p : Fin 5 × Fin 5).2.val +
        (finProdFinEquiv.symm p : Fin 5 × Fin 5).1.val,
        by
          have h1 := (finProdFinEquiv.symm p : Fin 5 × Fin 5).2.isLt
          have h2 := (finProdFinEquiv.symm p : Fin 5 × Fin 5).1.isLt
          omega⟩ : Fin 9) = k)
      (hk : example2ExactUStarQ k = 0) :
      example2KKTLamQ p * example2ExactUStarQ ⟨(finProdFinEquiv.symm p : Fin 5 × Fin 5).2.val +
        (finProdFinEquiv.symm p : Fin 5 × Fin 5).1.val,
        by
          have h1 := (finProdFinEquiv.symm p : Fin 5 × Fin 5).2.isLt
          have h2 := (finProdFinEquiv.symm p : Fin 5 × Fin 5).1.isLt
          omega⟩ = 0 := by
    rw [hidx, hk, mul_zero]
  intro p
  by_cases hp15 : p = 15
  · subst hp15; exact hzero_at 15 3 (Fin.ext (by decide)) rfl
  · by_cases hp20 : p = 20
    · subst hp20; exact hzero_at 20 4 (Fin.ext (by decide)) rfl
    · by_cases hp21 : p = 21
      · subst hp21; exact hzero_at 21 5 (Fin.ext (by decide)) rfl
      · by_cases hp23 : p = 23
        · subst hp23; exact hzero_at 23 7 (Fin.ext (by decide)) rfl
        · by_cases hp24 : p = 24
          · subst hp24; exact hzero_at 24 8 (Fin.ext (by decide)) rfl
          · have hzero : example2KKTLamQ p = 0 := by
              simp [example2KKTLamQ, hp15, hp20, hp21, hp23, hp24]
            rw [hzero, zero_mul]

private lemma sum_hankelStructureMatrix_example2KKTLamQ (k : Fin 9) :
    (∑ p : Fin 25, Matrix.hankelStructureMatrix 5 ℚ p k * example2KKTLamQ p) =
      Matrix.hankelStructureMatrix 5 ℚ 15 k * example2KKTLamQ 15 +
      Matrix.hankelStructureMatrix 5 ℚ 20 k * example2KKTLamQ 20 +
      Matrix.hankelStructureMatrix 5 ℚ 21 k * example2KKTLamQ 21 +
      Matrix.hankelStructureMatrix 5 ℚ 23 k * example2KKTLamQ 23 +
      Matrix.hankelStructureMatrix 5 ℚ 24 k * example2KKTLamQ 24 := by
  let s : Finset (Fin 25) := {15, 20, 21, 23, 24}
  have hsub :
      (∑ p : Fin 25, Matrix.hankelStructureMatrix 5 ℚ p k * example2KKTLamQ p) =
        ∑ p ∈ s, Matrix.hankelStructureMatrix 5 ℚ p k * example2KKTLamQ p := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun p _ hp ↦ ?_).symm
    have hp' : p ≠ 15 ∧ p ≠ 20 ∧ p ≠ 21 ∧ p ≠ 23 ∧ p ≠ 24 := by
      simpa [s] using hp
    have hzero : example2KKTLamQ p = 0 := by
      simp [example2KKTLamQ, hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2]
    rw [hzero, mul_zero]
  rw [hsub]
  dsimp [s]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma example2_kkt_stat :
    ∀ k : Fin 9,
      2 * (∑ i : Fin 5, Matrix.hankelActionMatrix example2XVecQ i k *
        ((∑ j : Fin 5, example2ExactUStarQ ⟨i.val + j.val, by omega⟩ * example2XVecQ j) -
          (152982 / 1000000 : ℚ) * example2XVecQ i)) -
        (∑ p : Fin 25, Matrix.hankelStructureMatrix 5 ℚ p k * example2KKTLamQ p) = 0 := by
  intro k
  rw [sum_hankelStructureMatrix_example2KKTLamQ]
  simp only [Fin.sum_univ_five, Matrix.hankelActionMatrix_apply, example2XVecQ_def,
    example2ExactUStarQ_def, Matrix.hankelStructureMatrix_apply, finProdFinEquiv_symm_apply]
  fin_cases k <;> norm_num [example2KKTLamQ]

/-- Exact global Stage B optimality of `example2ExactZStar` in the second numerical experiment,
certified by verifying the exact rational KKT conditions and lifting via
`Optimization.isQPPrimalOpt_of_isQPKKT` and `isStageBMinimizer_iff_isQPPrimalOpt`. -/
theorem example2_exact_stageB_minimizer :
    IsStageBMinimizer example2H example2Lam example2X example2ExactZStar := by
  rw [example2H_def, example2Lam_def, example2X_def, example2ExactZStar_def]
  exact isStageBMinimizer_of_rat_kkt example2GenQ (152982 / 1000000)
    example2XVecQ example2ExactUStarQ example2KKTLamQ
    (fun k ↦ by fin_cases k <;> simp [example2ExactUStarQ_def] <;> norm_num)
    (fun p ↦ by fin_cases p <;> simp [example2KKTLamQ] <;> norm_num)
    example2_kkt_comp example2_kkt_stat

private lemma example2_stageB_kkt :
    Optimization.IsQPKKT ((2 : ℝ) • stageBHessianReal example2X)
      (stageBLinearReal example2H example2Lam example2X)
      (stageBIneqMat 5) (stageBIneqRhs example2H)
      example2ExactZStar (fun p ↦ (example2KKTLamQ p : ℝ)) := by
  have hkkt := isQPKKT_of_rat_kkt example2GenQ (152982 / 1000000)
    example2XVecQ example2ExactUStarQ example2KKTLamQ
    (fun k ↦ by fin_cases k <;> simp [example2ExactUStarQ_def] <;> norm_num)
    (fun p ↦ by fin_cases p <;> simp [example2KKTLamQ] <;> norm_num)
    example2_kkt_comp example2_kkt_stat
  simpa only [← example2H_def, ← example2Lam_def, ← example2X_def, ← example2ExactZStar_def]
    using hkkt

/-- Uniqueness and strict residual improvement of `example2ExactZStar` in the second
numerical experiment (`‖Hhat* x - λ x‖₂ < ‖0 x - λ x‖₂`). -/
theorem example2_exact_stageB_minimizer_unique :
    (∃! zStar, IsStageBMinimizer example2H example2Lam example2X zStar) ∧
      (∀ z, IsStageBMinimizer example2H example2Lam example2X z → z = example2ExactZStar) ∧
      eigenpairResidual (example2H + perturbationMatrix 5 example2ExactZStar)
          example2Lam example2X <
        eigenpairResidual (0 : Matrix (Fin 5) (Fin 5) ℝ) example2Lam example2X := by
  let xR : Fin 5 → ℝ := fun i ↦ (example2XVecQ i : ℝ)
  have hxR_eq : Complex.ofReal ∘ xR = example2X := rfl
  have hpos : ∀ d : Fin 9 → ℝ,
      (∀ p : Fin 25, 0 < (example2KKTLamQ p : ℝ) →
        (Matrix.hankelStructureMatrix 5 ℝ *ᵥ d) p = 0) →
      d ≠ 0 →
      0 < d ⬝ᵥ (((Matrix.hankelActionMatrix xR)ᵀ * Matrix.hankelActionMatrix xR) *ᵥ d) := by
    intro d hact hd
    have hd_at (p : Fin 25) (k : Fin 9) (hp : 0 < example2KKTLamQ p)
        (hik : (finProdFinEquiv.symm p : Fin 5 × Fin 5).2.val +
          (finProdFinEquiv.symm p : Fin 5 × Fin 5).1.val = k.val) : d k = 0 := by
      have h0 := hact p (Rat.cast_pos.mpr hp)
      rw [Matrix.hankelStructureMatrix_mulVec, Matrix.vecFin_apply,
        Matrix.hankelOfVec_apply] at h0
      exact (congrArg d (Fin.ext hik)).symm.trans h0
    have hd3 : d 3 = 0 := hd_at 15 3 (by norm_num [example2KKTLamQ]) (by decide)
    have hd4 : d 4 = 0 := hd_at 20 4 (by norm_num [example2KKTLamQ]) (by decide)
    have hd5 : d 5 = 0 := hd_at 21 5 (by norm_num [example2KKTLamQ]) (by decide)
    have hd7 : d 7 = 0 := hd_at 23 7 (by norm_num [example2KKTLamQ]) (by decide)
    have hd8 : d 8 = 0 := hd_at 24 8 (by norm_num [example2KKTLamQ]) (by decide)
    set v : Fin 5 → ℝ := Matrix.hankelActionMatrix xR *ᵥ d
    have hquad :
        d ⬝ᵥ (((Matrix.hankelActionMatrix xR)ᵀ * Matrix.hankelActionMatrix xR) *ᵥ d) =
          v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      change v ⬝ᵥ v = _
      rw [dotProduct, Fin.sum_univ_five]
      ring
    by_contra hle
    push Not at hle
    rw [hquad] at hle
    have hv0 : v 0 = 0 := by nlinarith
    have hv1 : v 1 = 0 := by nlinarith
    have hv2 : v 2 = 0 := by nlinarith
    have hv3 : v 3 = 0 := by nlinarith
    have hv_eq (i : Fin 5) : v i = Matrix.hankelActionMatrix xR i 0 * d 0 +
        ∑ k : Fin 8, Matrix.hankelActionMatrix xR i k.succ * d k.succ := by
      change (∑ k : Fin 9, Matrix.hankelActionMatrix xR i k * d k) = _
      exact Fin.sum_univ_succ _
    simp only [Fin.sum_univ_eight, Matrix.hankelActionMatrix_apply, Fin.sum_univ_five,
      xR, example2XVecQ_def] at hv_eq
    have hv3' := hv_eq 3; norm_num [hv3, hd3, hd4, hd5, hd7] at hv3'
    have hd6 : d 6 = 0 := by linarith
    have hv2' := hv_eq 2; norm_num [hv2, hd3, hd4, hd5, hd6] at hv2'
    have hd2 : d 2 = 0 := by linarith
    have hv1' := hv_eq 1; norm_num [hv1, hd2, hd3, hd4, hd5] at hv1'
    have hd1 : d 1 = 0 := by linarith
    have hv0' := hv_eq 0; norm_num [hv0, hd1, hd2, hd3, hd4] at hv0'
    have hd0 : d 0 = 0 := by linarith
    exact hd (funext fun k ↦ by fin_cases k <;> simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8])
  have huniq : ∀ z, IsStageBMinimizer example2H example2Lam example2X z → z = example2ExactZStar :=
    fun z hz ↦ (theorem_one_stageB_unique_of_real_kkt_active_face example2H example2Lam xR
      (by simpa [hxR_eq] using example2_stageB_kkt) hpos (by simpa [hxR_eq] using hz)).1
  have hH_eq : example2H + perturbationMatrix 5 example2ExactZStar =
      Matrix.hankelOfVec 5 (fun k ↦ (example2ExactUStarQ k : ℝ)) := by
    rw [example2H_def, example2ExactZStar_def, hankelOfVec_ratCast_add_perturbationMatrix]
    simp only [add_sub_cancel]
  have h0_eq : (0 : Matrix (Fin 5) (Fin 5) ℝ) =
      Matrix.hankelOfVec 5 (fun _ : Fin 9 ↦ ((0 : ℚ) : ℝ)) := by
    ext i j; simp [Rat.cast_zero]
  have hltQ : (∑ i : Fin 5, (∑ j : Fin 5,
      example2ExactUStarQ ⟨i.val + j.val, by omega⟩ * example2XVecQ j -
        (152982 / 1000000 : ℚ) * example2XVecQ i) ^ 2) <
      ∑ i : Fin 5, (∑ j : Fin 5,
        (0 : ℚ) * example2XVecQ j - (152982 / 1000000 : ℚ) * example2XVecQ i) ^ 2 := by
    simp only [Fin.sum_univ_five, example2ExactUStarQ_def, example2XVecQ_def]; norm_num
  have hres_lt : eigenpairResidual (example2H + perturbationMatrix 5 example2ExactZStar)
      example2Lam example2X <
      eigenpairResidual (0 : Matrix (Fin 5) (Fin 5) ℝ) example2Lam example2X := by
    have hltR : eigenpairResidual (example2H + perturbationMatrix 5 example2ExactZStar)
        example2Lam example2X ^ 2 <
        eigenpairResidual (0 : Matrix (Fin 5) (Fin 5) ℝ) example2Lam example2X ^ 2 := by
      rw [hH_eq, example2Lam_def, example2X_def, h0_eq,
        eigenpairResidual_sq_hankelOfVec_rat, eigenpairResidual_sq_hankelOfVec_rat]
      exact Rat.cast_lt.mpr hltQ
    nlinarith [eigenpairResidual_nonneg (example2H + perturbationMatrix 5 example2ExactZStar)
        example2Lam example2X,
      eigenpairResidual_nonneg (0 : Matrix (Fin 5) (Fin 5) ℝ) example2Lam example2X]
  exact ⟨⟨example2ExactZStar, example2_exact_stageB_minimizer, huniq⟩, huniq, hres_lt⟩

end Example2

/-! ### 4. Complex Stage B Hessian Discrepancy Witness -/

section Erratum1Counterexample

/-- Zero `2 × 2` real Hankel matrix for the complex Stage B Hessian discrepancy witness. -/
def erratum1H : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Definitional formula for `erratum1H`. -/
theorem erratum1H_def : erratum1H = 0 := rfl

/-- Prescribed eigenvalue `-1` for the complex Stage B Hessian discrepancy witness. -/
def erratum1Lam : ℂ := -1

/-- Definitional formula for `erratum1Lam`. -/
theorem erratum1Lam_def : erratum1Lam = -1 := rfl

/-- Prescribed complex eigenvector `[1, i]ᵀ` for the complex Stage B Hessian discrepancy
witness. -/
def erratum1X : Fin 2 → ℂ := ![1, Complex.I]

/-- Definitional formula for `erratum1X`. -/
theorem erratum1X_def : erratum1X = ![1, Complex.I] := rfl

private lemma erratum1_C_entries :
    constraintMatrix erratum1X 0 0 = 1 ∧
      constraintMatrix erratum1X 0 1 = Complex.I ∧
      constraintMatrix erratum1X 0 2 = 0 ∧
      constraintMatrix erratum1X 1 0 = 0 ∧
      constraintMatrix erratum1X 1 1 = 1 ∧
      constraintMatrix erratum1X 1 2 = Complex.I := by
  simp only [constraintMatrix_apply, erratum1X_def, Fin.sum_univ_two, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, add_zero, zero_add, Nat.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma erratum1_isStageBFeasible_iff (z : Fin 3 → ℝ) :
    IsStageBFeasible erratum1H z ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 := by
  rw [isStageBFeasible_iff_nonneg, entrywiseNonneg_iff]
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    have h11 := h 1 1
    simp only [Matrix.add_apply, erratum1H_def, Matrix.zero_apply, zero_add,
      perturbationMatrix_apply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero,
      Nat.one_mod, zero_add, Nat.reduceAdd] at h00 h01 h11
    exact ⟨h00, h01, h11⟩
  · rintro ⟨hz0, hz1, hz2⟩ i j
    rw [Matrix.add_apply, erratum1H_def, Matrix.zero_apply, zero_add, perturbationMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [hz0, hz1, hz2]

private lemma erratum1_stageBObj_eq (z : Fin 3 → ℝ) :
    stageBObj erratum1H erratum1Lam erratum1X z =
      (z 0 + 1) ^ 2 + 2 * z 1 ^ 2 + (z 2 + 1) ^ 2 := by
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ := erratum1_C_entries
  rw [stageBObj_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hc0 :
      (constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ z) -
        targetResidual erratum1H erratum1Lam erratum1X) 0 =
        ((z 0 + 1 : ℝ) : ℂ) + ((z 1 : ℝ) : ℂ) * Complex.I := by
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, targetResidual_apply]
    simp only [Function.comp_apply, Fin.isValue]
    rw [h00, h01, h02]
    have hHz : ((erratum1H.map Complex.ofReal *ᵥ erratum1X) 0) = 0 := by
      simp [erratum1H_def]
    rw [hHz, sub_zero, erratum1Lam_def]
    have hx0 : erratum1X 0 = 1 := by simp [erratum1X_def]
    rw [hx0]
    push_cast
    ring
  have hc1 :
      (constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ z) -
        targetResidual erratum1H erratum1Lam erratum1X) 1 =
        ((z 1 : ℝ) : ℂ) + ((z 2 + 1 : ℝ) : ℂ) * Complex.I := by
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, targetResidual_apply]
    simp only [Function.comp_apply, Fin.isValue]
    rw [h10, h11, h12]
    have hHz : ((erratum1H.map Complex.ofReal *ᵥ erratum1X) 1) = 0 := by
      simp [erratum1H_def]
    rw [hHz, sub_zero, erratum1Lam_def]
    have hx1 : erratum1X 1 = Complex.I := by simp [erratum1X_def]
    rw [hx1]
    push_cast
    ring
  change ‖(constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ z) -
      targetResidual erratum1H erratum1Lam erratum1X) 0‖ ^ 2 +
    ‖(constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ z) -
      targetResidual erratum1H erratum1Lam erratum1X) 1‖ ^ 2 = _
  rw [hc0, hc1, norm_complex_ofReal_add_mul_I_sq, norm_complex_ofReal_add_mul_I_sq]
  ring

/-- Counterexample showing that for complex eigenvectors `x`, the complex matrix `Cᵀ * C` fails
to be Hermitian and can have zero real quadratic form along nonzero feasible directions,
whereas the true real Stage B Hessian `stageBHessianReal erratum1X` (`Re(Cᴴ * C)`) is strictly
positive definite and `0` is the unique global Stage B minimizer. -/
theorem erratum1_stageB_counterexample :
    let C := constraintMatrix erratum1X
    let z₁ : Fin 3 → ℝ := ![1, 0, 0]
    let z₂ : Fin 3 → ℝ := ![2, 0, 1]
    erratum1H.IsHankelMatrix ∧
      erratum1X ≠ 0 ∧
      ¬ StageAFeasible erratum1H erratum1Lam erratum1X ∧
      (Cᵀ * C)ᴴ ≠ Cᵀ * C ∧
      ((Cᵀ * C) 0 1).im ≠ 0 ∧
      IsStageBFeasible erratum1H z₁ ∧
      IsStageBFeasible erratum1H z₂ ∧
      z₁ ≠ z₂ ∧
      ((Complex.ofReal ∘ (z₂ - z₁)) ⬝ᵥ ((Cᵀ * C) *ᵥ (Complex.ofReal ∘ (z₂ - z₁)))).re = 0 ∧
      (stageBHessianReal erratum1X).PosDef ∧
      IsStageBMinimizer erratum1H erratum1Lam erratum1X 0 ∧
      ∃! zTilde, IsStageBMinimizer erratum1H erratum1Lam erratum1X zTilde := by
  intro C z₁ z₂
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ := erratum1_C_entries
  have hC01 : ((Cᵀ * C) 0 1) = Complex.I := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, Fin.isValue]
    change constraintMatrix erratum1X 0 0 * constraintMatrix erratum1X 0 1 +
      constraintMatrix erratum1X 1 0 * constraintMatrix erratum1X 1 1 = Complex.I
    rw [h00, h01, h10, h11]
    ring
  have hC10 : ((Cᵀ * C) 1 0) = Complex.I := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, Fin.isValue]
    change constraintMatrix erratum1X 0 1 * constraintMatrix erratum1X 0 0 +
      constraintMatrix erratum1X 1 1 * constraintMatrix erratum1X 1 0 = Complex.I
    rw [h00, h01, h10, h11]
    ring
  have hHerm_ne : (Cᵀ * C)ᴴ ≠ Cᵀ * C := by
    intro h
    have h10_eq := congr_fun (congr_fun h 1) 0
    rw [Matrix.conjTranspose_apply, hC01, hC10] at h10_eq
    have him := congrArg Complex.im h10_eq
    simp only [Complex.star_def, Complex.conj_im, Complex.I_im] at him
    norm_num at him
  have him_ne : ((Cᵀ * C) 0 1).im ≠ 0 := by
    rw [hC01]
    simp
  have hnotA : ¬ StageAFeasible erratum1H erratum1Lam erratum1X := by
    rw [stageAFeasible_iff_exists_isExactRealization]
    rintro ⟨ΔH, hΔ⟩
    rw [isExactRealization_iff] at hΔ
    have hnn00 := hΔ.2.1 0 0
    have hrow0 := congrArg (fun v : Fin 2 → ℂ ↦ (v 0).re) hΔ.2.2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow0
    simp only [Matrix.map_apply, erratum1X_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul, erratum1Lam_def,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, add_zero, Complex.neg_re,
      Complex.one_re] at hrow0
    linarith
  have hz₁_feas : IsStageBFeasible erratum1H z₁ :=
    (erratum1_isStageBFeasible_iff z₁).mpr (by norm_num [z₁])
  have hz₂_feas : IsStageBFeasible erratum1H z₂ :=
    (erratum1_isStageBFeasible_iff z₂).mpr (by norm_num [z₂])
  have hz_ne : z₁ ≠ z₂ := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [z₁, z₂] at h0
  have hquad_zero :
      ((Complex.ofReal ∘ (z₂ - z₁)) ⬝ᵥ ((Cᵀ * C) *ᵥ (Complex.ofReal ∘ (z₂ - z₁)))).re = 0 := by
    have hd0 : (z₂ - z₁) 0 = 1 := by norm_num [z₁, z₂]
    have hd1 : (z₂ - z₁) 1 = 0 := by norm_num [z₁, z₂]
    have hd2 : (z₂ - z₁) 2 = 1 := by norm_num [z₁, z₂]
    have hCz : C *ᵥ (Complex.ofReal ∘ (z₂ - z₁)) = ![1, Complex.I] := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Function.comp_apply, hd0, hd1, hd2, Fin.isValue]
      fin_cases i
      · change constraintMatrix erratum1X 0 0 * 1 + constraintMatrix erratum1X 0 1 * 0 +
          constraintMatrix erratum1X 0 2 * 1 = 1
        rw [h00, h01, h02]
        ring
      · change constraintMatrix erratum1X 1 0 * 1 + constraintMatrix erratum1X 1 1 * 0 +
          constraintMatrix erratum1X 1 2 * 1 = Complex.I
        rw [h10, h11, h12]
        ring
    have hquad_eq :
        (Complex.ofReal ∘ (z₂ - z₁)) ⬝ᵥ ((Cᵀ * C) *ᵥ (Complex.ofReal ∘ (z₂ - z₁))) =
          (C *ᵥ (Complex.ofReal ∘ (z₂ - z₁))) ⬝ᵥ (C *ᵥ (Complex.ofReal ∘ (z₂ - z₁))) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad_eq, hCz, dotProduct, Fin.sum_univ_two]
    simp
  have hposDef : (stageBHessianReal erratum1X).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (posSemidef_stageBHessianReal erratum1X).isHermitian fun d hd ↦ ?_
    rw [star_trivial, dotProduct_stageBHessianReal_eq_norm_sq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    have hd0 : (constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ d)) 0 =
        ((d 0 : ℝ) : ℂ) + ((d 1 : ℝ) : ℂ) * Complex.I := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Function.comp_apply, Fin.isValue]
      rw [h00, h01, h02]
      ring
    have hd1 : (constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ d)) 1 =
        ((d 1 : ℝ) : ℂ) + ((d 2 : ℝ) : ℂ) * Complex.I := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Function.comp_apply, Fin.isValue]
      rw [h10, h11, h12]
      ring
    change 0 < ‖(constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ d)) 0‖ ^ 2 +
      ‖(constraintMatrix erratum1X *ᵥ (Complex.ofReal ∘ d)) 1‖ ^ 2
    rw [hd0, hd1, norm_complex_ofReal_add_mul_I_sq, norm_complex_ofReal_add_mul_I_sq]
    have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (d 1), sq_nonneg (d 2)]
    · nlinarith [sq_nonneg (d 0), sq_pos_of_ne_zero h1, sq_nonneg (d 2)]
    · nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_pos_of_ne_zero h2]
  have hmin0 : IsStageBMinimizer erratum1H erratum1Lam erratum1X 0 := by
    rw [isStageBMinimizer_iff]
    refine ⟨(erratum1_isStageBFeasible_iff 0).mpr (by simp), fun z hz ↦ ?_⟩
    obtain ⟨hz0, hz1, hz2⟩ := (erratum1_isStageBFeasible_iff z).mp hz
    rw [erratum1_stageBObj_eq 0, erratum1_stageBObj_eq z]
    simp only [Pi.zero_apply]
    nlinarith
  have huniq : ∃! zTilde, IsStageBMinimizer erratum1H erratum1Lam erratum1X zTilde := by
    refine ⟨0, hmin0, fun zTilde hzTilde ↦ ?_⟩
    obtain ⟨hz0, hz1, hz2⟩ := (erratum1_isStageBFeasible_iff zTilde).mp hzTilde.feasible
    have hle := hzTilde.le_of_feasible hmin0.feasible
    rw [erratum1_stageBObj_eq zTilde, erratum1_stageBObj_eq 0] at hle
    simp only [Pi.zero_apply] at hle
    ext i
    fin_cases i <;> simp <;> nlinarith
  have hx_ne : erratum1X ≠ 0 := fun h ↦ by
    have h0 : erratum1X 0 = 0 := by rw [h]; rfl
    simp [erratum1X_def] at h0
  exact ⟨by rw [erratum1H_def]; exact Matrix.isHankelMatrix_zero,
    hx_ne, hnotA, hHerm_ne, him_ne, hz₁_feas, hz₂_feas, hz_ne, hquad_zero,
    hposDef, hmin0, huniq⟩

end Erratum1Counterexample

end Papers.arxiv_2512_04812

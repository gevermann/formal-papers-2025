module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "New Quantum Algorithm For
   Solving Linear System of Equations", arXiv:2502.13630, https://arxiv.org/abs/2502.13630.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import Papers.arxiv_2502_13630.GradientDescent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Formal Disproofs of Key Claims and Counterexamples to Technical Steps

This module establishes unconditional, zero-`sorry` disproofs under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of the headline claim **Theorem 1**
(`thm: newlinearsolver`, `main.tex:512-517`) and of five
specific mathematical claims in Sections 3–4 and Appendices C–D of Nhat A. Nghiem,
*New Quantum Algorithm For Solving Linear System of Equations* (`arXiv:2502.13630`).

## Main definitions

- `Papers.arxiv_2502_13630.ValidLinearSystem`: bundles all standing hypotheses of Section 2
  (`main.tex:92-113`) and Theorem 1 (`main.tex:512-517`): real, symmetric, `s`-sparse,
  invertible positive-definite `A` with spectral norm `< 1` and eigenvalues in `(1 / κ, 1)`,
  together with a real unit vector `b`.
- `Papers.arxiv_2502_13630.exactSolutionState`: normalized exact solution state
  `|x⟩ = A⁻¹ b / ‖A⁻¹ b‖`.
- `Papers.arxiv_2502_13630.hardDiagSystem`: the `1`-sparse diagonal positive-definite family
  `A^{(z)} = diag(1/2, ..., 1/(10√n), ..., 1/2)` (`z ∈ Fin n`) with fixed uniform `b = (1/√n) 1`
  and identical diagonal sparsity pattern across all `z`.

## Main results

- `validLinearSystem_nonvacuous`: concrete non-degenerate `2 × 2` witness proving joint
  non-vacuity of `ValidLinearSystem`.
- `hardDiagSystem_query_lower_bound`, `thm_newlinearsolver_refuted`,
  `thm_newlinearsolver_tensor_refuted`: unconditional `Ω(√n)` quantum query lower bound
  via Ambainis's adversary theorem
  (`Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value`), refuting
  **Theorem 1** (`main.tex:512-517`) for every constant factor `C : ℝ`.
- `ridgeMinimizer_ne_linearSolution`, `ridgeMinimizer_state_almost_orthogonal_as_kappa_large`:
  disproof of the Section 3 claim (`main.tex:224, 380`) that minimizing `f(x)` yields the
  solution state `|A⁻¹ b⟩`.
- `gdIter_fails_convergence_under_paper_alpha_bound`,
  `gdIter_normalized_fails_linearSolution_under_paper_alpha_bound`: disproof of convergence
  under Section 4's step-size bound `α < 4 / (6 T)` (`main.tex:501-511`).
- `sign_unrecoverable_from_density_blockEncoding`: disproof of Appendix C's claim
  (`main.tex:589`) that the sign of `⟪b, x⟫` can be inferred from a block encoding of `C x xᵀ`.
- `appendixD_bound_fails_without_inner_lower_bound`,
  `complexityRecurrence_paper_denominator_refuted`, `section4_asymptotic_substitution_refuted`:
  counterexamples to Appendix D (`main.tex:635, 647`) without `3 η T ≤ ⟪b, x₀⟫`, Section 4's
  `9 - 1` geometric-series denominator (`main.tex:474`), and Section 4's asymptotic substitution
  `24^{2T} s^{2T} → s² / δ` (`main.tex:509-516`).
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_13630

/-! ### Standing Linear-System Hypotheses and Non-Vacuity Witness -/

section ValidLinearSystem

/-- Standing hypotheses of Section 2 (`main.tex:92-113`) and Theorem 1 (`main.tex:512-517`):
a real `n × n` matrix `A` and real vector `b` where `A` is symmetric (`Aᵀ = A`), invertible,
`s`-sparse in every row and column, strictly positive definite with `‖A‖ < 1` and eigenvalues
strictly in `(1 / κ, 1)` (`1 < κ`), and `b` is a real unit vector (`‖b‖ = 1`). -/
@[ext]
structure ValidLinearSystem (n s : ℕ) (κ : ℝ) where
  /-- Real `n × n` coefficient matrix `A`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Real right-hand side unit vector `b`. -/
  b : EuclideanSpace ℝ (Fin n)
  /-- Condition-number upper bound satisfies `1 < κ`. -/
  hκ : 1 < κ
  /-- `A` is symmetric (`Aᵀ = A`). -/
  hsymm : Aᵀ = A
  /-- `A` is invertible (`IsUnit A.det`). -/
  hdet : IsUnit A.det
  /-- Spectral norm of `A` is strictly less than `1`. -/
  hnorm : ‖realMatCLM A‖ < 1
  /-- `A` is strictly positive definite (`0 < ⟪v, A v⟫` for all `v ≠ 0`). -/
  hpos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪v, realMatCLM A v⟫
  /-- All singular values of `A` strictly exceed `1 / κ`. -/
  hspec_lb : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → (1 / κ) * ‖v‖ < ‖realMatCLM A v‖
  /-- Each row of `A` has at most `s` nonzero entries. -/
  hrow_sparse : ∀ i : Fin n, ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ j, A i j ≠ 0 → j ∈ S
  /-- Each column of `A` has at most `s` nonzero entries. -/
  hcol_sparse : ∀ j : Fin n, ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ i, A i j ≠ 0 → i ∈ S
  /-- `b` has unit Euclidean norm (`‖b‖ = 1`). -/
  hb_unit : ‖b‖ = 1

/-- Normalized exact solution state `|x⟩ = A⁻¹ b / ‖A⁻¹ b‖` of the linear system `A x = b`
(`main.tex:115, 514`). -/
@[expose] noncomputable def exactSolutionState {n s : ℕ} {κ : ℝ}
    (sys : ValidLinearSystem n s κ) : EuclideanSpace ℝ (Fin n) :=
  ‖realMatCLM sys.A⁻¹ sys.b‖⁻¹ • realMatCLM sys.A⁻¹ sys.b

/-- `A⁻¹ b` is nonzero for any `ValidLinearSystem`. -/
theorem inv_mul_b_ne_zero {n s : ℕ} {κ : ℝ} (sys : ValidLinearSystem n s κ) :
    realMatCLM sys.A⁻¹ sys.b ≠ 0 := by
  intro h0
  have hb0 : sys.b = 0 := by
    have hmul : realMatCLM sys.A (realMatCLM sys.A⁻¹ sys.b) = sys.b := by
      rw [realMatCLM_mul_apply, Matrix.mul_nonsing_inv sys.A sys.hdet]
      apply WithLp.ofLp_injective (p := 2)
      rw [realMatCLM_apply_ofLp, Matrix.one_mulVec]
    rw [h0, map_zero] at hmul
    exact hmul.symm
  have h1 := sys.hb_unit
  rw [hb0, norm_zero] at h1
  norm_num at h1

/-- `exactSolutionState sys` is a unit vector for every `ValidLinearSystem`. -/
theorem norm_exactSolutionState {n s : ℕ} {κ : ℝ} (sys : ValidLinearSystem n s κ) :
    ‖exactSolutionState sys‖ = 1 := by
  unfold exactSolutionState
  have hne : ‖realMatCLM sys.A⁻¹ sys.b‖ ≠ 0 := norm_ne_zero_iff.2 (inv_mul_b_ne_zero sys)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hne]

/-- Construct a `ValidLinearSystem n 1 κ` from a diagonal matrix with entries strictly above
`1 / κ` and bounded above by `m_ub < 1`, together with any unit vector `b`. -/
@[expose] noncomputable def mkDiagSystem {n : ℕ} (d : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (hκ : 1 < κ)
    (hd_lb : ∀ i, 1 / κ < d i)
    (hb : ‖b‖ = 1) (m_ub : ℝ) (hm_ub : m_ub < 1) (hd_le : ∀ i, d i ≤ m_ub) :
    ValidLinearSystem n 1 κ where
  A := Matrix.diagonal d
  b := b
  hκ := hκ
  hsymm := Matrix.diagonal_transpose d
  hdet := by
    rw [Matrix.det_diagonal]
    have hpos : 0 < ∏ i : Fin n, d i :=
      Finset.prod_pos fun i _ => lt_trans (by positivity : (0 : ℝ) < 1 / κ) (hd_lb i)
    exact hpos.ne'.isUnit
  hnorm := by
    have hle : ‖realMatCLM (Matrix.diagonal d)‖ ≤ max m_ub 0 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right m_ub 0) fun v => ?_
      have hsq : ‖realMatCLM (Matrix.diagonal d) v‖ ^ 2 ≤ (max m_ub 0 * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcoord : (realMatCLM (Matrix.diagonal d) v).ofLp i = d i * v.ofLp i :=
          realMatCLM_diagonal_apply d v i
        rw [hcoord, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
        have hd_pos : 0 ≤ d i := (lt_trans (by positivity : (0 : ℝ) < 1 / κ) (hd_lb i)).le
        have hdi_le : d i ≤ max m_ub 0 := (hd_le i).trans (le_max_left m_ub 0)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_pos hdi_le 2) (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))).1 hsq
    exact lt_of_le_of_lt hle (max_lt hm_ub zero_lt_one)
  hpos := by
    intro v hv
    have hsum : ⟪v, realMatCLM (Matrix.diagonal d) v⟫ = ∑ i : Fin n, d i * (v.ofLp i) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, realMatCLM_diagonal_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hex : ∃ i : Fin n, v.ofLp i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (WithLp.ofLp_injective (p := 2) (funext h))
    rcases hex with ⟨i₀, hi₀⟩
    have hterm_pos : 0 < d i₀ * (v.ofLp i₀) ^ 2 :=
      mul_pos (lt_trans (by positivity : (0 : ℝ) < 1 / κ) (hd_lb i₀)) (sq_pos_of_ne_zero hi₀)
    have hterm_nn : ∀ i : Fin n, 0 ≤ d i * (v.ofLp i) ^ 2 := fun i =>
      mul_nonneg (lt_trans (by positivity : (0 : ℝ) < 1 / κ) (hd_lb i)).le (sq_nonneg _)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))
  hspec_lb := by
    intro v hv
    have hsq : ((1 / κ) * ‖v‖) ^ 2 < ‖realMatCLM (Matrix.diagonal d) v‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      have hex : ∃ i : Fin n, v.ofLp i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (WithLp.ofLp_injective (p := 2) (funext h))
      rcases hex with ⟨i₀, hi₀⟩
      refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · intro i _
        rw [realMatCLM_diagonal_apply, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
          mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (hd_lb i).le 2) (sq_nonneg _)
      · rw [realMatCLM_diagonal_apply, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
          mul_pow]
        exact mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ (hd_lb i₀) (by positivity) (by norm_num)) (sq_pos_of_ne_zero hi₀)
    have hpos_lhs : 0 ≤ (1 / κ) * ‖v‖ := by positivity
    nlinarith [norm_nonneg (realMatCLM (Matrix.diagonal d) v)]
  hrow_sparse := fun i => ⟨{i}, by simp, fun j hj => by
    by_contra hne
    simp only [Finset.mem_singleton] at hne
    exact hj (Matrix.diagonal_apply_ne d (Ne.symm hne))⟩
  hcol_sparse := fun j => ⟨{j}, by simp, fun i hi => by
    by_contra hne
    simp only [Finset.mem_singleton] at hne
    exact hi (Matrix.diagonal_apply_ne d hne)⟩
  hb_unit := hb

/-- Concrete non-degenerate `2 × 2` system `A = diag(1/4, 1/2)`, `b = (1/√2, 1/√2)` with
`s = 1` and `κ = 5`. -/
@[expose] noncomputable def twoByTwoSystem : ValidLinearSystem 2 1 5 :=
  mkDiagSystem ![1 / 4, 1 / 2]
    (WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]) 5 (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (by
      have hsq :
          ‖WithLp.toLp (p := 2) (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq))
    (1 / 2) (by norm_num) (fun i => by fin_cases i <;> norm_num)

/-- Non-vacuity witness: `ValidLinearSystem` is inhabited by a concrete non-degenerate `2 × 2`
instance with distinct eigenvalues and a non-eigenvector right-hand side. -/
theorem validLinearSystem_nonvacuous :
    Nonempty (ValidLinearSystem 2 1 5) :=
  ⟨twoByTwoSystem⟩

/-- Inverse of a real diagonal matrix with all nonzero diagonal entries. -/
private lemma inv_diagonal_of_ne_zero {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hd i).isUnit
  calc (Matrix.diagonal d)⁻¹
      = (Matrix.diagonal d)⁻¹ * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) := by
          rw [hmul, Matrix.mul_one]
    _ = ((Matrix.diagonal d)⁻¹ * Matrix.diagonal d) * Matrix.diagonal (fun i => (d i)⁻¹) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (d i)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdet, one_mul]

/-- Helper turning a real inner-product upper bound `|⟪u, v⟫| < c` on unit vectors into a
phase-invariant Euclidean distance lower bound `r < ‖u - e^{iθ} v‖` whenever `r² < 2 - 2 c`. -/
private lemma complex_unit_dist_gt_of_inner_lt {n : ℕ} {x v : EuclideanSpace ℝ (Fin n)}
    {c r : ℝ} (hx_pos : 0 < ‖x‖) (hv_norm : ‖v‖ = 1) (hr_nn : 0 ≤ r)
    (hinner : |⟪‖x‖⁻¹ • x, v⟫| < c) (hrc : r ^ 2 ≤ 2 - 2 * c) (θ : ℝ) :
    r < ‖‖x‖⁻¹ • realToComplexVec x - Complex.exp (θ * Complex.I) • realToComplexVec v‖ := by
  set u := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  set uc : EuclideanSpace ℂ (Fin n) := ‖x‖⁻¹ • realToComplexVec x
  set vc : EuclideanSpace ℂ (Fin n) := realToComplexVec v
  have huc_eq : uc = realToComplexVec u := (realToComplexVec_smul ‖x‖⁻¹ x).symm
  have huc_norm : ‖uc‖ = 1 := by rw [huc_eq, norm_realToComplexVec, hu_norm]
  have hvc_norm : ‖vc‖ = 1 := by rw [norm_realToComplexVec, hv_norm]
  have hexp_norm : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hinner_c : ‖inner ℂ uc (Complex.exp (θ * Complex.I) • vc)‖ = |⟪u, v⟫| := by
    rw [inner_smul_right, norm_mul, hexp_norm, one_mul, huc_eq, inner_realToComplexVec,
      Complex.norm_real, Real.norm_eq_abs]
  have hdist_sq : r ^ 2 < ‖uc - Complex.exp (θ * Complex.I) • vc‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), huc_norm, norm_smul, hexp_norm, hvc_norm, one_mul, one_pow]
    have hre_le : RCLike.re (inner ℂ uc (Complex.exp (θ * Complex.I) • vc)) ≤
        ‖inner ℂ uc (Complex.exp (θ * Complex.I) • vc)‖ :=
      Complex.re_le_norm _
    rw [hinner_c] at hre_le
    linarith
  nlinarith [norm_nonneg (uc - Complex.exp (θ * Complex.I) • vc)]

end ValidLinearSystem

/-! ### Refutation 1: Unconditional Disproof of Theorem 1 (`thm: newlinearsolver`) -/

section Theorem1Refutation

/-- Uniform real unit vector `(1 / √n) · 1` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def uniformUnitVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ : Fin n => 1 / Real.sqrt n

theorem norm_uniformUnitVec {n : ℕ} (hn : 1 ≤ n) : ‖uniformUnitVec n‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsq : ‖uniformUnitVec n‖ ^ 2 = 1 := by
    simp only [uniformUnitVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, div_pow,
      one_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)

/-- Diagonal entry function for the hard `1`-sparse family `A^{(z)}`:
`1 / (10 √n)` at index `z`, and `1 / 2` everywhere else. -/
@[expose] noncomputable def hardDiagEntry (n : ℕ) (z : Fin n) (i : Fin n) : ℝ :=
  if i = z then 1 / (10 * Real.sqrt n) else 1 / 2

/-- Hard `1`-sparse diagonal positive-definite family `A^{(z)}` (`z ∈ Fin n`, `n ≥ 2`) with
fixed right-hand side `b = uniformUnitVec n`, condition number `κ = 10 √n + 1`, and identical
diagonal sparsity pattern across all `z`. -/
@[expose] noncomputable def hardDiagSystem (n : ℕ) (hn : 2 ≤ n) (z : Fin n) :
    ValidLinearSystem n 1 (10 * Real.sqrt n + 1) :=
  mkDiagSystem (hardDiagEntry n z) (uniformUnitVec n) (10 * Real.sqrt n + 1)
    (by
      have hpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
      linarith)
    (fun i => by
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      unfold hardDiagEntry
      split_ifs
      · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      · exact (div_lt_div_iff₀ (by positivity) (by norm_num)).2 (by linarith))
    (norm_uniformUnitVec (by omega))
    (1 / 2) (by norm_num)
    (fun i => by
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      unfold hardDiagEntry
      split_ifs
      · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      · exact le_rfl)

/-- For the hard diagonal instance `hardDiagSystem n hn z`, the exact normalized solution
`exactSolutionState` places squared amplitude at least `25 / 26` on basis index `z`. -/
theorem hardDiagSystem_target_prob_ge {n : ℕ} (hn : 2 ≤ n) (z : Fin n) :
    (25 / 26 : ℝ) ≤ ((exactSolutionState (hardDiagSystem n hn z)).ofLp z) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hAinv : (hardDiagSystem n hn z).A⁻¹ =
      Matrix.diagonal (fun i : Fin n => (hardDiagEntry n z i)⁻¹) :=
    inv_diagonal_of_ne_zero (hardDiagEntry n z) fun i => by
      unfold hardDiagEntry; split_ifs <;> positivity
  set v := realMatCLM (hardDiagSystem n hn z).A⁻¹ (hardDiagSystem n hn z).b
  have hv_coord : ∀ i : Fin n, v.ofLp i = if i = z then (10 : ℝ) else 2 / Real.sqrt n := by
    intro i
    change (realMatCLM (hardDiagSystem n hn z).A⁻¹ (uniformUnitVec n)).ofLp i = _
    rw [hAinv, realMatCLM_diagonal_apply]
    simp only [uniformUnitVec, hardDiagEntry]
    split_ifs
    · rw [one_div, inv_inv]
      field_simp [hsq_pos.ne']
    · field_simp [hsq_pos.ne']
  have hv_norm_sq : ‖v‖ ^ 2 ≤ 104 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 =
        ‖v.ofLp z‖ ^ 2 + ∑ i ∈ Finset.univ.erase z, ‖v.ofLp i‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    rw [hsplit, hv_coord z, ite_eq_left_iff.2 (fun h => (h rfl).elim)]
    have hrest : ∑ i ∈ Finset.univ.erase z, ‖v.ofLp i‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) * (4 / (n : ℝ)) := by
      have hcongr : ∑ i ∈ Finset.univ.erase z, ‖v.ofLp i‖ ^ 2 =
          ∑ _i ∈ Finset.univ.erase z, (4 / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ z := (Finset.mem_erase.1 hi).1
        rw [hv_coord i, ite_eq_right_iff.2 (fun h => (hne h).elim), Real.norm_eq_abs, sq_abs,
          div_pow, Real.sq_sqrt hn_pos.le]
        norm_num
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrest, Real.norm_eq_abs, sq_abs]
    have hle1 : ((n - 1 : ℕ) : ℝ) * (4 / (n : ℝ)) ≤ 4 := by
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.sub_le n 1)
      calc ((n - 1 : ℕ) : ℝ) * (4 / (n : ℝ))
          ≤ (n : ℝ) * (4 / (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 := by field_simp [hn_pos.ne']
    norm_num
    linarith
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (inv_mul_b_ne_zero _))
  have hexact_z : ((exactSolutionState (hardDiagSystem n hn z)).ofLp z) ^ 2 = 100 / ‖v‖ ^ 2 := by
    change (‖v‖⁻¹ * v.ofLp z) ^ 2 = 100 / ‖v‖ ^ 2
    rw [hv_coord z, ite_eq_left_iff.2 (fun h => (h rfl).elim), mul_pow, inv_pow, inv_mul_eq_div]
    norm_num
  rw [hexact_z, div_le_div_iff₀ (by norm_num) hv_pos]
  linarith

/-- Any literal tensor-product state `e^{iθ} |x⟩ ⊗ |anc⟩` (with `‖x‖ = 1`, `‖anc‖ = 1`, arbitrary
phase `θ`, and arbitrary register identification `e : ι ≃ Fin n × Anc`) is a unit vector whose
computational-basis marginal on `Fin n` equals `(x.ofLp i)²`. -/
theorem tensorState_out_marginal {ι Anc : Type*} [Fintype ι] [Fintype Anc] {n : ℕ}
    (e : ι ≃ Fin n × Anc) (x : EuclideanSpace ℝ (Fin n)) (anc : EuclideanSpace ℂ Anc)
    (hx : ‖x‖ = 1) (hanc : ‖anc‖ = 1) (θ : ℝ) :
    let φ : EuclideanSpace ℂ ι :=
      WithLp.toLp 2 fun q =>
        Complex.exp (θ * Complex.I) * (x.ofLp (e q).1 : ℂ) * anc.ofLp (e q).2
    ‖φ‖ = 1 ∧
      ∀ i : Fin n,
        Cslib.Quantum.measureProb φ (Finset.univ.filter fun q => (e q).1 = i) =
          (x.ofLp i) ^ 2 := by
  intro φ
  have hexp_norm : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hmarg : ∀ i : Fin n,
      Cslib.Quantum.measureProb φ (Finset.univ.filter fun q => (e q).1 = i) = (x.ofLp i) ^ 2 := by
    intro i
    unfold Cslib.Quantum.measureProb
    have hreidx : ∑ q ∈ Finset.univ.filter (fun q : ι => (e q).1 = i), ‖φ.ofLp q‖ ^ 2 =
        ∑ a : Anc, ‖φ.ofLp (e.symm (i, a))‖ ^ 2 := by
      refine Finset.sum_bij (fun q _ => (e q).2)
        (fun _ _ => Finset.mem_univ _)
        (fun q₁ hq₁ q₂ hq₂ h => by
          have h1 : (e q₁).1 = i := (Finset.mem_filter.1 hq₁).2
          have h2 : (e q₂).1 = i := (Finset.mem_filter.1 hq₂).2
          exact e.injective (Prod.ext (h1.trans h2.symm) h))
        (fun a _ => ⟨e.symm (i, a), by simp, by simp⟩)
        (fun q hq => by
          have h1 : (e q).1 = i := (Finset.mem_filter.1 hq).2
          have hpair : (i, (e q).2) = e q := Prod.ext h1.symm rfl
          rw [hpair, Equiv.symm_apply_apply])
    rw [hreidx]
    have hterm : ∀ a : Anc, ‖φ.ofLp (e.symm (i, a))‖ ^ 2 = (x.ofLp i) ^ 2 * ‖anc.ofLp a‖ ^ 2 := by
      intro a
      simp only [φ, Equiv.apply_symm_apply, norm_mul, hexp_norm, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [hterm, ← Finset.mul_sum]
    have hanc_sq : ∑ a : Anc, ‖anc.ofLp a‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hanc, one_pow]
    rw [hanc_sq, mul_one]
  refine ⟨?_, hmarg⟩
  have hsq : ‖φ‖ ^ 2 = 1 := by
    rw [← Cslib.Quantum.measureProb_univ]
    have hpart : Cslib.Quantum.measureProb φ Finset.univ =
        ∑ i : Fin n, Cslib.Quantum.measureProb φ (Finset.univ.filter fun q => (e q).1 = i) := by
      unfold Cslib.Quantum.measureProb
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ι => (e q).1)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    simp only [hmarg]
    have hx_sq : ∑ i : Fin n, (x.ofLp i) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq x
      simp only [Real.norm_eq_abs, sq_abs] at this
      rw [← this, hx, one_pow]
    exact hx_sq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)

/-- **Unconditional `Ω(√n)` quantum query lower bound** for solving the `1`-sparse diagonal
family `hardDiagSystem n hn z` in the general quantum value-query model
(`Cslib.Quantum.ValueState (Fin n × Fin n) V W`), via Ambainis's adversary theorem
(`Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value`).

Because all instances `hardDiagSystem n hn z` share the exact same diagonal sparsity pattern and
fixed right-hand side `uniformUnitVec n`, both `U_b` and any sparse location oracle are
`z`-independent and absorbed into the algorithm's unitaries `U`. -/
theorem hardDiagSystem_query_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {V W : Type*} [Fintype V] [Fintype W]
    (step : ℝ → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → Cslib.Quantum.ValueState (Fin n × Fin n) V W →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (Fin n × Fin n) V W)
    {ψ₀ : Cslib.Quantum.ValueState (Fin n × Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : (Fin n × Fin n) × V × W → Fin n) (T : ℕ) {δ : ℝ} (hδ : δ ≤ 1 / 40)
    (hsolve : ∀ z : Fin n, ∃ φ : Cslib.Quantum.ValueState (Fin n × Fin n) V W,
      ‖φ‖ = 1 ∧
      (∀ i : Fin n,
        Cslib.Quantum.measureProb φ (Finset.univ.filter fun q => out q = i) =
          ((exactSolutionState (hardDiagSystem n hn z)).ofLp i) ^ 2) ∧
      ‖Cslib.Quantum.runValue step U ψ₀
          (Function.uncurry (hardDiagSystem n hn z).A) T - φ‖ ≤ 2 * δ) :
    Real.sqrt (n - 1 : ℕ) / 8 ≤ (T : ℝ) := by
  classical
  let inp : Fin n → (Fin n × Fin n → ℝ) := fun z => Function.uncurry (hardDiagSystem n hn z).A
  have hinp_diag : ∀ z i : Fin n, inp z (i, i) = hardDiagEntry n z i := by
    intro z i
    simp [inp, hardDiagSystem, mkDiagSystem, Function.uncurry]
  have hinp_off : ∀ z i j : Fin n, i ≠ j → inp z (i, j) = 0 := by
    intro z i j hij
    simp [inp, hardDiagSystem, mkDiagSystem, Function.uncurry, Matrix.diagonal_apply_ne _ hij]
  have hinp_ne_val : (1 : ℝ) / (10 * Real.sqrt n) ≠ 1 / 2 := by
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    intro h
    have h1 : 10 * Real.sqrt n = 2 := by
      have := congrArg Inv.inv h
      simpa [one_div] using this
    linarith
  have hinp_inj : Function.Injective inp := by
    intro z₁ z₂ h
    by_contra hne
    have hval := congrFun h (z₁, z₁)
    rw [hinp_diag, hinp_diag, hardDiagEntry, hardDiagEntry,
      ite_eq_left_iff.2 (fun h => (h rfl).elim),
      ite_eq_right_iff.2 (fun h => (hne h).elim)] at hval
    exact hinp_ne_val hval
  let R : Finset ((Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :=
    (Finset.univ.offDiag).image fun p : Fin n × Fin n => (inp p.1, inp p.2)
  have hR_nonempty : R.Nonempty := by
    refine ⟨(inp ⟨0, by omega⟩, inp ⟨1, by omega⟩), ?_⟩
    refine Finset.mem_image.2 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, rfl⟩
    simp [Finset.mem_offDiag]
  let f : (Fin n × Fin n → ℝ) → Fin n := fun g =>
    if h : ∃ z : Fin n, inp z = g then h.choose else ⟨0, by omega⟩
  have hf_inp : ∀ z : Fin n, f (inp z) = z := by
    intro z
    dsimp only [f]
    split_ifs with h
    · exact hinp_inj h.choose_spec
    · exact (h ⟨z, rfl⟩).elim
  have hne_f : ∀ p ∈ R, f p.1 ≠ f p.2 := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨z₁, z₂⟩, hz, rfl⟩
    dsimp only
    rw [hf_inp, hf_inp]
    exact (Finset.mem_offDiag.1 hz).2.2
  have hprob : ∀ z : Fin n,
      1 - (1 / 6 : ℝ) ≤
        Cslib.Quantum.measureProb
          (Cslib.Quantum.runValue step U ψ₀ (inp z) T)
          (Finset.univ.filter fun q => out q = z) := by
    intro z
    obtain ⟨φ, hφ_norm, hφ_marg, hdist⟩ := hsolve z
    have hrun_norm : ‖Cslib.Quantum.runValue step U ψ₀ (inp z) T‖ = 1 := by
      rw [Cslib.Quantum.norm_runValue, hψ₀]
    have habs := Cslib.Quantum.abs_measureProb_sub_le_norm_sub hrun_norm hφ_norm
      (Finset.univ.filter fun q => out q = z)
    have hdiff : |Cslib.Quantum.measureProb
          (Cslib.Quantum.runValue step U ψ₀ (inp z) T)
          (Finset.univ.filter fun q => out q = z) -
        Cslib.Quantum.measureProb φ (Finset.univ.filter fun q => out q = z)| ≤ 2 * δ :=
      habs.trans hdist
    have hlow : (25 / 26 : ℝ) ≤
        Cslib.Quantum.measureProb φ (Finset.univ.filter fun q => out q = z) := by
      rw [hφ_marg z]
      exact hardDiagSystem_target_prob_ge hn z
    have hneg := (abs_le.1 hdiff).1
    linarith
  have h₁ : ∀ p ∈ R, 1 - (1 / 6 : ℝ) ≤
      Cslib.Quantum.measureProb (Cslib.Quantum.runValue step U ψ₀ p.1 T)
        (Finset.univ.filter fun q => out q = f p.1) := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨z₁, z₂⟩, _, rfl⟩
    dsimp only
    rw [hf_inp]
    exact hprob z₁
  have h₂ : ∀ p ∈ R, 1 - (1 / 6 : ℝ) ≤
      Cslib.Quantum.measureProb (Cslib.Quantum.runValue step U ψ₀ p.2 T)
        (Finset.univ.filter fun q => out q = f p.2) := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨z₁, z₂⟩, _, rfl⟩
    dsimp only
    rw [hf_inp]
    exact hprob z₂
  have hm : ∀ p ∈ R, n - 1 ≤ (R.filter fun q => q.1 = p.1).card := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨z₁, z₂⟩, _, rfl⟩
    dsimp only
    have hsub : (Finset.univ.erase z₁).image (fun z' => (inp z₁, inp z')) ⊆
        R.filter (fun q => q.1 = inp z₁) := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨z', hz', rfl⟩
      refine Finset.mem_filter.2 ⟨?_, rfl⟩
      refine Finset.mem_image.2 ⟨(z₁, z'), ?_, rfl⟩
      simp [Finset.mem_offDiag, Ne.symm (Finset.mem_erase.1 hz').1]
    have hcard : ((Finset.univ.erase z₁).image (fun z' => (inp z₁, inp z'))).card = n - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => hinp_inj (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ z₁), Finset.card_univ, Fintype.card_fin]
    exact hcard ▸ Finset.card_le_card hsub
  have hm' : ∀ p ∈ R, n - 1 ≤ (R.filter fun q => q.2 = p.2).card := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨z₁, z₂⟩, _, rfl⟩
    dsimp only
    have hsub : (Finset.univ.erase z₂).image (fun z' => (inp z', inp z₂)) ⊆
        R.filter (fun q => q.2 = inp z₂) := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨z', hz', rfl⟩
      refine Finset.mem_filter.2 ⟨?_, rfl⟩
      refine Finset.mem_image.2 ⟨(z', z₂), ?_, rfl⟩
      simp [Finset.mem_offDiag, (Finset.mem_erase.1 hz').1]
    have hcard : ((Finset.univ.erase z₂).image (fun z' => (inp z', inp z₂))).card = n - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => hinp_inj (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ z₂), Finset.card_univ, Fintype.card_fin]
    exact hcard ▸ Finset.card_le_card hsub
  have hL : ∀ p ∈ R, ∀ i : Fin n × Fin n, p.1 i ≠ p.2 i →
      (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = p.1).card *
        (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = p.2).card ≤ n - 1 := by
    intro p hp i hi
    rcases Finset.mem_image.1 hp with ⟨⟨z₁, z₂⟩, hz, rfl⟩
    dsimp only at hi ⊢
    have hz_ne : z₁ ≠ z₂ := (Finset.mem_offDiag.1 hz).2.2
    rcases i with ⟨r, c⟩
    have hrc : r = c := by
      by_contra hne
      exact hi (by rw [hinp_off z₁ r c hne, hinp_off z₂ r c hne])
    subst hrc
    have hcases : r = z₁ ∨ r = z₂ := by
      by_contra h
      push Not at h
      apply hi
      rw [hinp_diag, hinp_diag]
      simp [hardDiagEntry, h.1, h.2]
    rcases hcases with rfl | rfl
    · have h1_le : (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.1 = inp r).card ≤ n - 1 := by
        have hsub : R.filter (fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.1 = inp r) ⊆
            (Finset.univ.erase r).image (fun z' => (inp r, inp z')) := by
          intro q hq
          rcases Finset.mem_filter.1 hq with ⟨hqR, _, hq1⟩
          rcases Finset.mem_image.1 hqR with ⟨⟨a, b⟩, hab, rfl⟩
          dsimp only at hq1 ⊢
          have har : a = r := hinp_inj hq1
          subst har
          have hbr : b ≠ a := Ne.symm (Finset.mem_offDiag.1 hab).2.2
          exact Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hbr, Finset.mem_univ _⟩, rfl⟩
        calc (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.1 = inp r).card
            ≤ ((Finset.univ.erase r).image (fun z' => (inp r, inp z'))).card :=
              Finset.card_le_card hsub
          _ = n - 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h => hinp_inj (Prod.mk.inj h).2),
                Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      have h2_le : (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.2 = inp z₂).card ≤ 1 := by
        have hsub : R.filter (fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.2 = inp z₂) ⊆
            {(inp r, inp z₂)} := by
          intro q hq
          rcases Finset.mem_filter.1 hq with ⟨hqR, hqdiff, hq2⟩
          rcases Finset.mem_image.1 hqR with ⟨⟨a, b⟩, _, rfl⟩
          dsimp only at hqdiff hq2 ⊢
          have hb : b = z₂ := hinp_inj hq2
          subst hb
          have ha : a = r := by
            by_contra har
            apply hqdiff
            rw [hinp_diag, hinp_diag]
            simp [hardDiagEntry, Ne.symm har, hz_ne]
          subst ha
          exact Finset.mem_singleton.2 rfl
        exact (Finset.card_le_card hsub).trans (by simp)
      calc (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.1 = inp r).card *
            (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.2 = inp z₂).card
          ≤ (n - 1) * 1 := Nat.mul_le_mul h1_le h2_le
        _ = n - 1 := Nat.mul_one _
    · have h1_le : (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.1 = inp z₁).card ≤ 1 := by
        have hsub : R.filter (fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.1 = inp z₁) ⊆
            {(inp z₁, inp r)} := by
          intro q hq
          rcases Finset.mem_filter.1 hq with ⟨hqR, hqdiff, hq1⟩
          rcases Finset.mem_image.1 hqR with ⟨⟨a, b⟩, _, rfl⟩
          dsimp only at hqdiff hq1 ⊢
          have ha : a = z₁ := hinp_inj hq1
          subst ha
          have hb : b = r := by
            by_contra hbr
            apply hqdiff
            rw [hinp_diag, hinp_diag]
            simp [hardDiagEntry, Ne.symm hz_ne, Ne.symm hbr]
          subst hb
          exact Finset.mem_singleton.2 rfl
        exact (Finset.card_le_card hsub).trans (by simp)
      have h2_le : (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.2 = inp r).card ≤ n - 1 := by
        have hsub : R.filter (fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.2 = inp r) ⊆
            (Finset.univ.erase r).image (fun z' => (inp z', inp r)) := by
          intro q hq
          rcases Finset.mem_filter.1 hq with ⟨hqR, _, hq2⟩
          rcases Finset.mem_image.1 hqR with ⟨⟨a, b⟩, hab, rfl⟩
          dsimp only at hq2 ⊢
          have hbr : b = r := hinp_inj hq2
          subst hbr
          have har : a ≠ b := (Finset.mem_offDiag.1 hab).2.2
          exact Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨har, Finset.mem_univ _⟩, rfl⟩
        calc (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.2 = inp r).card
            ≤ ((Finset.univ.erase r).image (fun z' => (inp z', inp r))).card :=
              Finset.card_le_card hsub
          _ = n - 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h => hinp_inj (Prod.mk.inj h).1),
                Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      calc (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.1 = inp z₁).card *
            (R.filter fun q => q.1 (r, r) ≠ q.2 (r, r) ∧ q.2 = inp r).card
          ≤ 1 * (n - 1) := Nat.mul_le_mul h1_le h2_le
        _ = n - 1 := Nat.one_mul _
  have hadv := Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value
    step U hψ₀ T out f hR_nonempty hne_f h₁ h₂ (by norm_num : 2 * (1 / 6 : ℝ) ≤ 1) hm hm' hL
  have hconst : (1 / 4 : ℝ) ≤ 1 - 2 * Real.sqrt ((1 / 6 : ℝ) * (1 - 1 / 6)) := by
    have hsq : 2 * Real.sqrt ((1 / 6 : ℝ) * (1 - 1 / 6)) ≤ 3 / 4 := by
      have hsq2 : (2 * Real.sqrt ((1 / 6 : ℝ) * (1 - 1 / 6))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact (sq_le_sq₀ (by positivity) (by norm_num)).1 hsq2
    linarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n - 1 : ℕ) := Real.sqrt_pos.2 hn1_pos
  have hsqrt_sq : Real.sqrt (((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) = ((n - 1 : ℕ) : ℝ) :=
    Real.sqrt_mul_self hn1_pos.le
  rw [hsqrt_sq] at hadv
  have h14 : (1 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) * Real.sqrt (n - 1 : ℕ) :=
    (mul_le_mul_of_nonneg_right hconst hn1_pos.le).trans hadv
  have hmul : (Real.sqrt (n - 1 : ℕ) / 8) * (8 * Real.sqrt (n - 1 : ℕ)) ≤
      (T : ℝ) * (8 * Real.sqrt (n - 1 : ℕ)) := by
    have hlhs : (Real.sqrt (n - 1 : ℕ) / 8) * (8 * Real.sqrt (n - 1 : ℕ)) = ((n - 1 : ℕ) : ℝ) := by
      have hsq : Real.sqrt (n - 1 : ℕ) * Real.sqrt (n - 1 : ℕ) = ((n - 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hn1_pos.le
      linarith
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- **Disproof of Theorem 1 (`thm: newlinearsolver`, `main.tex:512-517`, `arXiv:2502.13630`)**:
There does **not** exist a universal constant `C : ℝ` such that, for every dimension `n ≥ 2`,
sparsity `s ≥ 1`, precision `δ ∈ (0, 1/2)`, and unit vector `b`, some quantum value-query
algorithm making at most `C s² δ⁻¹ (log n + s²) log^{3.5}(s / δ)` queries to the entries of `A`
prepares a state within `2 δ` of a unit state whose computational-basis marginal matches
`|A⁻¹ b⟩` for every `ValidLinearSystem n s κ` with right-hand side `b`. -/
theorem thm_newlinearsolver_refuted :
    ¬ ∃ C : ℝ, ∀ (n s : ℕ) (_hn : 2 ≤ n) (_hs : 1 ≤ s) (δ : ℝ) (_hδ0 : 0 < δ)
      (_hδ1 : δ < 1 / 2) (b : EuclideanSpace ℝ (Fin n)) (_hb : ‖b‖ = 1),
      ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
        (step : ℝ → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
        (U : ℕ → Cslib.Quantum.ValueState (Fin n × Fin n) V W →ₗᵢ[ℂ]
          Cslib.Quantum.ValueState (Fin n × Fin n) V W)
        (ψ₀ : Cslib.Quantum.ValueState (Fin n × Fin n) V W)
        (out : (Fin n × Fin n) × V × W → Fin n) (T : ℕ),
        ‖ψ₀‖ = 1 ∧
        (T : ℝ) ≤ C * (s : ℝ) ^ 2 * (1 / δ) * (Real.log n + (s : ℝ) ^ 2) *
          (Real.log ((s : ℝ) / δ)) ^ (7 / 2 : ℝ) ∧
        ∀ (κ : ℝ) (sys : ValidLinearSystem n s κ), sys.b = b →
          ∃ φ : Cslib.Quantum.ValueState (Fin n × Fin n) V W,
            ‖φ‖ = 1 ∧
            (∀ i : Fin n,
              Cslib.Quantum.measureProb φ (Finset.univ.filter fun q => out q = i) =
                ((exactSolutionState sys).ofLp i) ^ 2) ∧
            ‖Cslib.Quantum.runValue step U ψ₀ (Function.uncurry sys.A) T - φ‖ ≤ 2 * δ := by
  rintro ⟨C, hC⟩
  set δ : ℝ := 1 / 40
  have hlog40_nn : 0 ≤ Real.log ((1 : ℝ) / δ) := by
    apply Real.log_nonneg; dsimp [δ]; norm_num
  set K : ℝ := |C| * (1 / δ) * (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ) + 1
  have hK_pos : 0 < K := by
    have hpow : 0 ≤ (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ) := Real.rpow_nonneg hlog40_nn _
    have h1 : 0 ≤ |C| * (1 / δ) * (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ) := by positivity
    dsimp only [K]
    linarith
  set m : ℕ := Nat.ceil (80 * K) + 2
  have hm_ge2 : 2 ≤ m := by omega
  have hm_gt : 80 * K < (m : ℝ) := by
    have h1 : 80 * K ≤ (Nat.ceil (80 * K) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (Nat.ceil (80 * K) : ℝ) + 2 := by push_cast [m]; rfl
    linarith
  set n : ℕ := m ^ 4
  have hn_ge2 : 2 ≤ n := by
    have h1 : 2 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm_ge2 4
    omega
  obtain ⟨V, W, hFV, hFW, step, U, ψ₀, out, T, hψ₀, hT_ub, hsolve_all⟩ :=
    hC n 1 hn_ge2 le_rfl δ (by norm_num) (by norm_num)
      (uniformUnitVec n) (norm_uniformUnitVec (by omega))
  have hT_lb : Real.sqrt (n - 1 : ℕ) / 8 ≤ (T : ℝ) :=
    hardDiagSystem_query_lower_bound hn_ge2 step U hψ₀ out T le_rfl
      (fun z => hsolve_all (10 * Real.sqrt n + 1) (hardDiagSystem n hn_ge2 z) rfl)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hlogn_le : Real.log (n : ℝ) ≤ 4 * (m : ℝ) := by
    have hn_cast : (n : ℝ) = (m : ℝ) ^ 4 := by push_cast [n]; rfl
    rw [hn_cast, Real.log_pow]
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
    push_cast
    linarith
  have hlogn1_nn : 0 ≤ Real.log (n : ℝ) + (1 : ℝ) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hT_le_5Km : (T : ℝ) ≤ 5 * K * (m : ℝ) := by
    have hpow_nn : 0 ≤ (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ) := Real.rpow_nonneg hlog40_nn _
    have hC_le : C * ((1 : ℕ) : ℝ) ^ 2 * (1 / δ) * (Real.log (n : ℝ) + ((1 : ℕ) : ℝ) ^ 2) *
        (Real.log (((1 : ℕ) : ℝ) / δ)) ^ (7 / 2 : ℝ) ≤ K * (Real.log (n : ℝ) + 1) := by
      have h1 : C * (1 / δ) * (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ) ≤ K := by
        have hcle : C ≤ |C| := le_abs_self C
        have hmul : C * ((1 / δ) * (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ)) ≤
            |C| * ((1 / δ) * (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcle (by positivity)
        dsimp [K]
        linarith
      have hrew : C * ((1 : ℕ) : ℝ) ^ 2 * (1 / δ) * (Real.log (n : ℝ) + ((1 : ℕ) : ℝ) ^ 2) *
          (Real.log (((1 : ℕ) : ℝ) / δ)) ^ (7 / 2 : ℝ) =
          (C * (1 / δ) * (Real.log ((1 : ℝ) / δ)) ^ (7 / 2 : ℝ)) * (Real.log (n : ℝ) + 1) := by
        push_cast; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have hlog1_le : Real.log (n : ℝ) + 1 ≤ 5 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 (by omega)
      linarith
    calc (T : ℝ) ≤ K * (Real.log (n : ℝ) + 1) := hT_ub.trans hC_le
      _ ≤ K * (5 * (m : ℝ)) := mul_le_mul_of_nonneg_left hlog1_le hK_pos.le
      _ = 5 * K * (m : ℝ) := by ring
  have hsqrt_ge : (m : ℝ) ^ 2 / 2 ≤ Real.sqrt (n - 1 : ℕ) := by
    have hsq : ((m : ℝ) ^ 2 / 2) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (m : ℝ) ^ 4 - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast [n]
        rfl
      rw [hn1]
      have hm4 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
        exact_mod_cast Nat.pow_le_pow_left hm_ge2 4
      nlinarith
    calc (m : ℝ) ^ 2 / 2 = Real.sqrt (((m : ℝ) ^ 2 / 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n - 1 : ℕ) := Real.sqrt_le_sqrt hsq
  have h5Km_lt : 5 * K * (m : ℝ) < (m : ℝ) ^ 2 / 16 := by nlinarith
  linarith

/-- Tensor-product specialization of `thm_newlinearsolver_refuted`: refutes Theorem 1 directly
for algorithms outputting `e^{iθ} |x⟩ ⊗ |anc⟩` (arbitrary phase `θ` and ancilla state `anc`
possibly depending on `A`). -/
theorem thm_newlinearsolver_tensor_refuted :
    ¬ ∃ C : ℝ, ∀ (n s : ℕ) (_hn : 2 ≤ n) (_hs : 1 ≤ s) (δ : ℝ) (_hδ0 : 0 < δ)
      (_hδ1 : δ < 1 / 2) (b : EuclideanSpace ℝ (Fin n)) (_hb : ‖b‖ = 1),
      ∃ (V W Anc : Type) (_ : Fintype V) (_ : Fintype W) (_ : Fintype Anc)
        (e : (Fin n × Fin n) × V × W ≃ Fin n × Anc)
        (step : ℝ → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
        (U : ℕ → Cslib.Quantum.ValueState (Fin n × Fin n) V W →ₗᵢ[ℂ]
          Cslib.Quantum.ValueState (Fin n × Fin n) V W)
        (ψ₀ : Cslib.Quantum.ValueState (Fin n × Fin n) V W) (T : ℕ),
        ‖ψ₀‖ = 1 ∧
        (T : ℝ) ≤ C * (s : ℝ) ^ 2 * (1 / δ) * (Real.log n + (s : ℝ) ^ 2) *
          (Real.log ((s : ℝ) / δ)) ^ (7 / 2 : ℝ) ∧
        ∀ (κ : ℝ) (sys : ValidLinearSystem n s κ), sys.b = b →
          ∃ (anc : EuclideanSpace ℂ Anc) (θ : ℝ),
            ‖anc‖ = 1 ∧
            ‖Cslib.Quantum.runValue step U ψ₀ (Function.uncurry sys.A) T -
              WithLp.toLp 2 (fun q =>
                Complex.exp (θ * Complex.I) *
                  ((exactSolutionState sys).ofLp (e q).1 : ℂ) * anc.ofLp (e q).2)‖ ≤ 2 * δ := by
  rintro ⟨C, hC⟩
  apply thm_newlinearsolver_refuted
  refine ⟨C, fun n s hn hs δ hδ0 hδ1 b hb => ?_⟩
  obtain ⟨V, W, Anc, hFV, hFW, hFAnc, e, step, U, ψ₀, T, hψ₀, hT, hsolve⟩ :=
    hC n s hn hs δ hδ0 hδ1 b hb
  refine ⟨V, W, hFV, hFW, step, U, ψ₀, fun q => (e q).1, T, hψ₀, hT, fun κ sys hsb => ?_⟩
  obtain ⟨anc, θ, hanc, hdist⟩ := hsolve κ sys hsb
  obtain ⟨hφ_norm, hφ_marg⟩ :=
    tensorState_out_marginal e (exactSolutionState sys) anc (norm_exactSolutionState sys) hanc θ
  exact ⟨_, hφ_norm, hφ_marg, hdist⟩

end Theorem1Refutation

/-! ### Refutation 2: Regularized Objective Minimizer ≠ Linear-System Solution -/

section WrongObjectiveRefutation

/-- **Refutation of Section 3 (`main.tex:224, 380`)**: on the concrete valid system
`twoByTwoSystem` (`A = diag(1/4, 1/2)`, `b = (1/√2, 1/√2)`), the unique minimizer
`ridgeMinimizer A b = (I + Aᵀ A)⁻¹ Aᵀ b` neither solves `A x = b` nor aligns with the exact
normalized solution state `|A⁻¹ b⟩`: even after normalization and optimal global phase, the
states differ in Euclidean norm by more than `1 / 2`. -/
theorem ridgeMinimizer_ne_linearSolution :
    let sys := twoByTwoSystem
    let xstar := ridgeMinimizer sys.A sys.b
    xstar ≠ realMatCLM sys.A⁻¹ sys.b ∧
      ‖xstar‖ ≠ 0 ∧
      ∀ θ : ℝ,
        (1 / 2 : ℝ) <
          ‖‖xstar‖⁻¹ • realToComplexVec xstar -
            Complex.exp (θ * Complex.I) • realToComplexVec (exactSolutionState sys)‖ := by
  set sys := twoByTwoSystem
  set xstar := ridgeMinimizer sys.A sys.b
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hAinv : sys.A⁻¹ = Matrix.diagonal ![4, 2] := by
    change (Matrix.diagonal ![1 / 4, 1 / 2])⁻¹ = _
    rw [inv_diagonal_of_ne_zero _ (fun i => by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hxstar0 : xstar.ofLp 0 = (4 / 17 : ℝ) / Real.sqrt 2 := by
    change (ridgeMinimizer (Matrix.diagonal ![1 / 4, 1 / 2]) sys.b).ofLp 0 = _
    rw [ridgeMinimizer_diagonal_apply]
    simp only [sys, twoByTwoSystem, mkDiagSystem, Matrix.cons_val_zero]
    ring
  have hxstar1 : xstar.ofLp 1 = (2 / 5 : ℝ) / Real.sqrt 2 := by
    change (ridgeMinimizer (Matrix.diagonal ![1 / 4, 1 / 2]) sys.b).ofLp 1 = _
    rw [ridgeMinimizer_diagonal_apply]
    simp only [sys, twoByTwoSystem, mkDiagSystem, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hsol0 : (realMatCLM sys.A⁻¹ sys.b).ofLp 0 = 4 / Real.sqrt 2 := by
    rw [hAinv, realMatCLM_diagonal_apply]
    simp only [sys, twoByTwoSystem, mkDiagSystem, Matrix.cons_val_zero]
    ring
  have hsol1 : (realMatCLM sys.A⁻¹ sys.b).ofLp 1 = 2 / Real.sqrt 2 := by
    rw [hAinv, realMatCLM_diagonal_apply]
    simp only [sys, twoByTwoSystem, mkDiagSystem, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hne : xstar ≠ realMatCLM sys.A⁻¹ sys.b := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h
    rw [hxstar0, hsol0] at h0
    have hmul := congrArg (fun t => t * Real.sqrt 2) h0
    field_simp [hsq2_pos.ne'] at hmul
    norm_num at hmul
  have hxstar_norm_sq : ‖xstar‖ ^ 2 = 389 / 3612.5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hxstar0, hxstar1]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsol_norm_sq : ‖realMatCLM sys.A⁻¹ sys.b‖ ^ 2 = 10 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsol0, hsol1]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hxstar_norm_pos : 0 < ‖xstar‖ := by
    have hpos : 0 < ‖xstar‖ ^ 2 := by rw [hxstar_norm_sq]; norm_num
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hpos; norm_num at hpos)
  have hsol_norm_pos : 0 < ‖realMatCLM sys.A⁻¹ sys.b‖ :=
    norm_pos_iff.2 (inv_mul_b_ne_zero sys)
  refine ⟨hne, hxstar_norm_pos.ne', fun θ => ?_⟩
  have hinner_raw : ⟪xstar, realMatCLM sys.A⁻¹ sys.b⟫ = 37 / 42.5 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, hxstar0, hxstar1, hsol0, hsol1]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq2_pos.ne']
    nlinarith [h2]
  have hinner_lt : |⟪‖xstar‖⁻¹ • xstar, exactSolutionState sys⟫| < 7 / 8 := by
    have hinner_eq : ⟪‖xstar‖⁻¹ • xstar, exactSolutionState sys⟫ =
        ⟪xstar, realMatCLM sys.A⁻¹ sys.b⟫ / (‖xstar‖ * ‖realMatCLM sys.A⁻¹ sys.b‖) := by
      dsimp [exactSolutionState]
      rw [inner_smul_left, inner_smul_right]
      simp [div_eq_mul_inv]
      ring
    rw [hinner_eq, hinner_raw, abs_of_pos (by positivity)]
    have hsq : (37 / 42.5 / (‖xstar‖ * ‖realMatCLM sys.A⁻¹ sys.b‖)) ^ 2 < (7 / 8 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, hxstar_norm_sq, hsol_norm_sq]
      norm_num
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 37 / 42.5) (mul_pos hxstar_norm_pos hsol_norm_pos)]
  exact complex_unit_dist_gt_of_inner_lt hxstar_norm_pos (norm_exactSolutionState sys)
    (by norm_num) hinner_lt (by norm_num) θ

/-- **Asymptotic orthogonality as `κ → ∞`**: for every `ε > 0`, there exists a valid `2 × 2`
`1`-sparse positive-definite linear system `ValidLinearSystem 2 1 κ` whose normalized Ridge
minimizer `|x*⟩` and exact normalized solution `|A⁻¹ b⟩` have inner product `< ε` in magnitude
(becoming orthogonal as `κ → ∞`). -/
theorem ridgeMinimizer_state_almost_orthogonal_as_kappa_large {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : ℝ) (sys : ValidLinearSystem 2 1 κ),
      ‖ridgeMinimizer sys.A sys.b‖ ≠ 0 ∧
      |⟪‖ridgeMinimizer sys.A sys.b‖⁻¹ • ridgeMinimizer sys.A sys.b,
        exactSolutionState sys⟫| < ε := by
  set m : ℝ := max (10 / ε) 10
  have hm_ge10 : 10 ≤ m := le_max_right _ _
  have hm_ge_eps : 10 / ε ≤ m := le_max_left _ _
  have hm_pos : 0 < m := by linarith
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hb_unit : ‖b‖ = 1 := twoByTwoSystem.hb_unit
  let sys : ValidLinearSystem 2 1 (m + 1) :=
    mkDiagSystem ![1 / m, 1 / 2] b (m + 1) (by linarith)
      (fun i => by
        fin_cases i
        · exact one_div_lt_one_div_of_lt hm_pos (by linarith)
        · exact (div_lt_div_iff₀ (by linarith) (by norm_num)).2 (by linarith))
      hb_unit (1 / 2) (by norm_num)
      (fun i => by
        fin_cases i
        · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        · exact le_rfl)
  set xstar := ridgeMinimizer sys.A sys.b
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hAinv : sys.A⁻¹ = Matrix.diagonal ![m, 2] := by
    change (Matrix.diagonal ![1 / m, 1 / 2])⁻¹ = _
    rw [inv_diagonal_of_ne_zero _ (fun i => by
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
      · norm_num)]
    congr 1; ext i; fin_cases i <;> simp [one_div]
  have hxstar0 : xstar.ofLp 0 = (1 + 1 / m ^ 2)⁻¹ * (1 / m) * (1 / Real.sqrt 2) := by
    change (ridgeMinimizer (Matrix.diagonal ![1 / m, 1 / 2]) b).ofLp 0 = _
    rw [ridgeMinimizer_diagonal_apply]
    simp only [b, Matrix.cons_val_zero]
    ring
  have hxstar1 : xstar.ofLp 1 = (2 / 5 : ℝ) * (1 / Real.sqrt 2) := by
    change (ridgeMinimizer (Matrix.diagonal ![1 / m, 1 / 2]) b).ofLp 1 = _
    rw [ridgeMinimizer_diagonal_apply]
    simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hsol0 : (realMatCLM sys.A⁻¹ sys.b).ofLp 0 = m * (1 / Real.sqrt 2) := by
    rw [hAinv, realMatCLM_diagonal_apply]
    simp only [sys, mkDiagSystem, b, Matrix.cons_val_zero]
  have hsol1 : (realMatCLM sys.A⁻¹ sys.b).ofLp 1 = 2 * (1 / Real.sqrt 2) := by
    rw [hAinv, realMatCLM_diagonal_apply]
    simp only [sys, mkDiagSystem, b, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hxstar_norm_ge : (2 / 5 : ℝ) / Real.sqrt 2 ≤ ‖xstar‖ := by
    have hsq : ((2 / 5 : ℝ) / Real.sqrt 2) ^ 2 ≤ ‖xstar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hxstar1]
      simp only [Real.norm_eq_abs, sq_abs]
      have hnn : 0 ≤ (xstar.ofLp 0) ^ 2 := sq_nonneg _
      have heq : ((2 / 5 : ℝ) * (1 / Real.sqrt 2)) ^ 2 = ((2 / 5 : ℝ) / Real.sqrt 2) ^ 2 := by ring
      linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq
  have hsol_norm_ge : m / Real.sqrt 2 ≤ ‖realMatCLM sys.A⁻¹ sys.b‖ := by
    have hsq : (m / Real.sqrt 2) ^ 2 ≤ ‖realMatCLM sys.A⁻¹ sys.b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsol0]
      simp only [Real.norm_eq_abs, sq_abs]
      have hnn : 0 ≤ ((realMatCLM sys.A⁻¹ sys.b).ofLp 1) ^ 2 := sq_nonneg _
      have heq : (m * (1 / Real.sqrt 2)) ^ 2 = (m / Real.sqrt 2) ^ 2 := by ring
      linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq
  have hxstar_pos : 0 < ‖xstar‖ := lt_of_lt_of_le (by positivity) hxstar_norm_ge
  have hsol_pos : 0 < ‖realMatCLM sys.A⁻¹ sys.b‖ := lt_of_lt_of_le (by positivity) hsol_norm_ge
  refine ⟨m + 1, sys, hxstar_pos.ne', ?_⟩
  have hinner_pos : 0 < ⟪xstar, realMatCLM sys.A⁻¹ sys.b⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, hxstar0, hxstar1, hsol0, hsol1]
    positivity
  have hinner_le : ⟪xstar, realMatCLM sys.A⁻¹ sys.b⟫ ≤ 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, hxstar0, hxstar1, hsol0, hsol1]
    have hinv_le : (1 + 1 / m ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ 1 / m ^ 2 by positivity])
    have hterm0 : m * (1 / Real.sqrt 2) * ((1 + 1 / m ^ 2)⁻¹ * (1 / m) * (1 / Real.sqrt 2)) =
        (1 + 1 / m ^ 2)⁻¹ / 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hm_pos.ne', hsq2_pos.ne']
      nlinarith [h2]
    have hterm1 : 2 * (1 / Real.sqrt 2) * ((2 / 5 : ℝ) * (1 / Real.sqrt 2)) = 2 / 5 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq2_pos.ne']
      nlinarith [h2]
    rw [hterm0, hterm1]
    linarith
  have hinner_eq : ⟪‖xstar‖⁻¹ • xstar, exactSolutionState sys⟫ =
      ⟪xstar, realMatCLM sys.A⁻¹ sys.b⟫ / (‖xstar‖ * ‖realMatCLM sys.A⁻¹ sys.b‖) := by
    dsimp [exactSolutionState]
    rw [inner_smul_left, inner_smul_right]
    simp [div_eq_mul_inv]
    ring
  rw [hinner_eq, abs_of_pos (div_pos hinner_pos (mul_pos hxstar_pos hsol_pos))]
  have hdenom : m / 5 ≤ ‖xstar‖ * ‖realMatCLM sys.A⁻¹ sys.b‖ := by
    calc m / 5 = ((2 / 5 : ℝ) / Real.sqrt 2) * (m / Real.sqrt 2) := by
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp [hsq2_pos.ne']
          nlinarith [h2]
      _ ≤ ‖xstar‖ * ‖realMatCLM sys.A⁻¹ sys.b‖ :=
          mul_le_mul hxstar_norm_ge hsol_norm_ge (by positivity) hxstar_pos.le
  calc ⟪xstar, realMatCLM sys.A⁻¹ sys.b⟫ / (‖xstar‖ * ‖realMatCLM sys.A⁻¹ sys.b‖)
      ≤ 1 / (m / 5) := div_le_div₀ zero_le_one hinner_le (by positivity) hdenom
    _ = 5 / m := by ring
    _ ≤ 5 / (10 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_ge_eps
    _ = ε / 2 := by field_simp [hε.ne']; ring
    _ < ε := by linarith

end WrongObjectiveRefutation

/-! ### Refutation 3: Step-Size Bound `α < 4 / (6 T)` Prevents Convergence -/

section StepSizeRefutation

/-- **Refutation of Section 4 convergence (`main.tex:501-511`)**: under the paper's exact
parameter choice `η = α / 8`, `0 < α < 4 / (6 T)`, `x₀ = (1 - 3 α T / 8) • b`, on the valid
`1`-sparse positive-definite system `A = (1/2) I_2`, `b = e₀`, the `T`-th iterate stays bounded
away from the unique minimizer `ridgeMinimizer A b` by more than `1 / 10` for **every** `T ≥ 1`. -/
theorem gdIter_fails_convergence_under_paper_alpha_bound :
    ∃ sys : ValidLinearSystem 2 1 3,
      ∀ (T : ℕ), 1 ≤ T → ∀ (α : ℝ), 0 < α → α < 4 / (6 * (T : ℝ)) →
        (1 / 10 : ℝ) <
          ‖gdIter sys.A sys.b (α / 8) ((1 - 3 * α * T / 8) • sys.b) T -
            ridgeMinimizer sys.A sys.b‖ := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hb_unit : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by
      simp [b, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)
  let sys : ValidLinearSystem 2 1 3 :=
    mkDiagSystem ![1 / 2, 1 / 2] b 3 (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
      hb_unit (1 / 2) (by norm_num) (fun i => by fin_cases i <;> norm_num)
  refine ⟨sys, fun T hT α hα0 hαT => ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have h3ηT_lt : 3 * (α / 8) * (T : ℝ) < 1 / 4 := by
    have h1 : α * (6 * (T : ℝ)) < 4 := (lt_div_iff₀ (by positivity)).1 hαT
    linarith
  set x₀ := (1 - 3 * α * T / 8) • sys.b
  have hc_gt : (3 / 4 : ℝ) < 1 - 3 * α * T / 8 := by linarith
  have hx0_norm : ‖x₀‖ = 1 - 3 * α * T / 8 := by
    dsimp [x₀]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), sys.hb_unit, mul_one]
  have hub : ‖x₀‖ + 3 * (α / 8) * (T : ℝ) ≤ 1 := by rw [hx0_norm]; linarith
  have hnorm_xT : ‖x₀‖ - 3 * (α / 8) * (T : ℝ) ≤ ‖gdIter sys.A sys.b (α / 8) x₀ T‖ :=
    norm_gdIter_ge sys.A sys.hnorm.le sys.hb_unit.le (by linarith) hub le_rfl
  have hnorm_xT_gt : (1 / 2 : ℝ) < ‖gdIter sys.A sys.b (α / 8) x₀ T‖ := by
    rw [hx0_norm] at hnorm_xT; linarith
  have hxstar_norm : ‖ridgeMinimizer sys.A sys.b‖ = 2 / 5 := by
    have hx0' : (ridgeMinimizer sys.A sys.b).ofLp 0 = 2 / 5 := by
      change (ridgeMinimizer (Matrix.diagonal ![1 / 2, 1 / 2]) b).ofLp 0 = _
      rw [ridgeMinimizer_diagonal_apply]
      simp only [b, Matrix.cons_val_zero]
      norm_num
    have hx1' : (ridgeMinimizer sys.A sys.b).ofLp 1 = 0 := by
      change (ridgeMinimizer (Matrix.diagonal ![1 / 2, 1 / 2]) b).ofLp 1 = _
      rw [ridgeMinimizer_diagonal_apply]
      simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    have hsq : ‖ridgeMinimizer sys.A sys.b‖ ^ 2 = (2 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx0', hx1']
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  have hrev : ‖gdIter sys.A sys.b (α / 8) x₀ T‖ - ‖ridgeMinimizer sys.A sys.b‖ ≤
      ‖gdIter sys.A sys.b (α / 8) x₀ T - ridgeMinimizer sys.A sys.b‖ :=
    norm_sub_norm_le _ _
  linarith

private lemma strict_cosine_gap {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 < a₁)
    (hratio : (2 / 5 : ℝ) * a₀ ≤ a₁) :
    (5 * a₀ + a₁) ^ 2 < (99 / 100 : ℝ) ^ 2 * (26 * (a₀ ^ 2 + a₁ ^ 2)) := by
  set d := a₁ - (2 / 5 : ℝ) * a₀
  have hd_nn : 0 ≤ d := sub_nonneg.2 hratio
  have ha₁_eq : a₁ = (2 / 5 : ℝ) * a₀ + d := by dsimp [d]; ring
  rw [ha₁_eq]
  have hpos : 0 < a₀ ^ 2 + d ^ 2 := by
    by_contra h
    push Not at h
    have h0 : a₀ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg d]
    rw [h0, hd] at ha₁_eq
    linarith
  nlinarith [sq_nonneg a₀, sq_nonneg d, mul_nonneg ha₀ hd_nn]

/-- **Refutation of normalized state convergence under `α < 4 / (6 T)` (`main.tex:501-511`)**:
even after normalizing `x_T` to a unit quantum state and allowing an arbitrary global phase `θ`,
on the concrete valid system `A = diag(1/10, 1/2)`, `b = (1/√2, 1/√2)` (`ValidLinearSystem 2 1 11`),
the normalized `T`-th iterate stays bounded away from `|A⁻¹ b⟩` by more than `1 / 10` for
**every** `T ≥ 1` and **every** `0 < α < 4 / (6 T)`. -/
theorem gdIter_normalized_fails_linearSolution_under_paper_alpha_bound :
    ∃ sys : ValidLinearSystem 2 1 11,
      ∀ (T : ℕ), 1 ≤ T → ∀ (α : ℝ), 0 < α → α < 4 / (6 * (T : ℝ)) →
        let xT := gdIter sys.A sys.b (α / 8) ((1 - 3 * α * T / 8) • sys.b) T
        ‖xT‖ ≠ 0 ∧
          ∀ θ : ℝ,
            (1 / 10 : ℝ) <
              ‖‖xT‖⁻¹ • realToComplexVec xT -
                Complex.exp (θ * Complex.I) • realToComplexVec (exactSolutionState sys)‖ := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hb_unit : ‖b‖ = 1 := twoByTwoSystem.hb_unit
  let sys : ValidLinearSystem 2 1 11 :=
    mkDiagSystem ![1 / 10, 1 / 2] b 11 (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
      hb_unit (1 / 2) (by norm_num) (fun i => by fin_cases i <;> norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hAinv : sys.A⁻¹ = Matrix.diagonal ![10, 2] := by
    change (Matrix.diagonal ![1 / 10, 1 / 2])⁻¹ = _
    rw [inv_diagonal_of_ne_zero _ (fun i => by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hsol0 : (realMatCLM sys.A⁻¹ sys.b).ofLp 0 = 10 / Real.sqrt 2 := by
    rw [hAinv, realMatCLM_diagonal_apply]
    simp only [sys, mkDiagSystem, b, Matrix.cons_val_zero]
    ring
  have hsol1 : (realMatCLM sys.A⁻¹ sys.b).ofLp 1 = 2 / Real.sqrt 2 := by
    rw [hAinv, realMatCLM_diagonal_apply]
    simp only [sys, mkDiagSystem, b, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hsol_norm_sq : ‖realMatCLM sys.A⁻¹ sys.b‖ ^ 2 = 52 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsol0, hsol1]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsol_norm_pos : 0 < ‖realMatCLM sys.A⁻¹ sys.b‖ :=
    norm_pos_iff.2 (inv_mul_b_ne_zero sys)
  refine ⟨sys, fun T hT α hα0 hαT => ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have h3ηT_lt : 3 * (α / 8) * (T : ℝ) < 1 / 4 := by
    have h1 : α * (6 * (T : ℝ)) < 4 := (lt_div_iff₀ (by positivity)).1 hαT
    linarith
  set x₀ := (1 - 3 * α * T / 8) • sys.b
  set xT := gdIter sys.A sys.b (α / 8) x₀ T
  have hx0_norm : ‖x₀‖ = 1 - 3 * α * T / 8 := by
    dsimp [x₀]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), sys.hb_unit, mul_one]
  have hub : ‖x₀‖ + 3 * (α / 8) * (T : ℝ) ≤ 1 := by rw [hx0_norm]; linarith
  have hnorm_xT_gt : (1 / 2 : ℝ) < ‖xT‖ := by
    have h := norm_gdIter_ge sys.A sys.hnorm.le sys.hb_unit.le (by linarith) hub le_rfl
    rw [hx0_norm] at h; linarith
  have hxT_pos : 0 < ‖xT‖ := lt_trans (by norm_num) hnorm_xT_gt
  have hα_lt : α < 2 / 3 := by
    have h1 : α * (6 * (T : ℝ)) < 4 := (lt_div_iff₀ (by positivity)).1 hαT
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    nlinarith
  have hxT1_tight : (2 / 5 : ℝ) / Real.sqrt 2 ≤ xT.ofLp 1 := by
    have hrec : ∀ t : ℕ, (2 / 5 : ℝ) / Real.sqrt 2 ≤ (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 1 := by
      intro t
      induction t with
      | zero =>
        simp only [gdIter_zero, x₀, sys, mkDiagSystem, b, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hc : (3 / 4 : ℝ) < 1 - 3 * α * T / 8 := by linarith
        rw [div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hsq2_pos.le)
      | succ t ih =>
        have hstep1 : (gdIter sys.A sys.b (α / 8) x₀ (t + 1)).ofLp 1 =
            (1 - (α / 8) * (5 / 4 : ℝ)) * (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 1 +
              (α / 8) * (5 / 4 : ℝ) * ((2 / 5 : ℝ) / Real.sqrt 2) := by
          rw [gdIter_succ, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul]
          change (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 1 -
            (α / 8) * (ridgeGrad (Matrix.diagonal ![1 / 10, 1 / 2]) b
              (gdIter sys.A sys.b (α / 8) x₀ t)).ofLp 1 = _
          rw [ridgeGrad_diagonal_apply]
          simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        rw [hstep1]
        have hfac_nn : 0 ≤ 1 - (α / 8) * (5 / 4 : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left ih hfac_nn
        linarith
    exact hrec T
  have hxT0_bounds : 0 ≤ xT.ofLp 0 ∧ xT.ofLp 0 ≤ 1 / Real.sqrt 2 := by
    have hrec : ∀ t : ℕ, 0 ≤ (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 0 ∧
        (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 0 ≤ 1 / Real.sqrt 2 := by
      intro t
      induction t with
      | zero =>
        simp only [gdIter_zero, x₀, sys, mkDiagSystem, b, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero]
        have hc0 : (0 : ℝ) ≤ 1 - 3 * α * T / 8 := by linarith
        have hc1 : 1 - 3 * α * T / 8 ≤ 1 := by
          have : 0 ≤ 3 * α * (T : ℝ) / 8 := by positivity
          linarith
        exact ⟨by positivity, by
          calc (1 - 3 * α * T / 8) * (1 / Real.sqrt 2) ≤ 1 * (1 / Real.sqrt 2) :=
                mul_le_mul_of_nonneg_right hc1 (by positivity)
            _ = 1 / Real.sqrt 2 := one_mul _⟩
      | succ t ih =>
        have hstep0 : (gdIter sys.A sys.b (α / 8) x₀ (t + 1)).ofLp 0 =
            (1 - (α / 8) * (101 / 100 : ℝ)) * (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 0 +
              (α / 8) * (101 / 100 : ℝ) * ((10 / 101 : ℝ) / Real.sqrt 2) := by
          rw [gdIter_succ, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul]
          change (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 0 -
            (α / 8) * (ridgeGrad (Matrix.diagonal ![1 / 10, 1 / 2]) b
              (gdIter sys.A sys.b (α / 8) x₀ t)).ofLp 0 = _
          rw [ridgeGrad_diagonal_apply]
          simp only [b, Matrix.cons_val_zero]
          ring
        rw [hstep0]
        have hfac_nn : 0 ≤ 1 - (α / 8) * (101 / 100 : ℝ) := by linarith
        constructor
        · have := ih.1; positivity
        · have h1 : (1 - (α / 8) * (101 / 100 : ℝ)) * (gdIter sys.A sys.b (α / 8) x₀ t).ofLp 0 ≤
              (1 - (α / 8) * (101 / 100 : ℝ)) * (1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left ih.2 hfac_nn
          have h2 : (10 / 101 : ℝ) / Real.sqrt 2 ≤ 1 / Real.sqrt 2 :=
            div_le_div_of_nonneg_right (by norm_num) hsq2_pos.le
          have h3 : (α / 8) * (101 / 100 : ℝ) * ((10 / 101 : ℝ) / Real.sqrt 2) ≤
              (α / 8) * (101 / 100 : ℝ) * (1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
    exact hrec T
  refine ⟨hxT_pos.ne', fun θ => ?_⟩
  set a₀ := xT.ofLp 0
  set a₁ := xT.ofLp 1
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (by positivity) hxT1_tight
  have ha_ratio : (2 / 5 : ℝ) * a₀ ≤ a₁ := by
    have h1 : (2 / 5 : ℝ) * a₀ ≤ (2 / 5 : ℝ) * (1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hxT0_bounds.2 (by norm_num)
    have h2 : (2 / 5 : ℝ) * (1 / Real.sqrt 2) = (2 / 5 : ℝ) / Real.sqrt 2 := by ring
    linarith
  have hcs_strict := strict_cosine_gap hxT0_bounds.1 ha₁_pos ha_ratio
  have ha_norm_sq : ‖xT‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [a₀, a₁]
  have hinner_lt : |⟪‖xT‖⁻¹ • xT, exactSolutionState sys⟫| < 99 / 100 := by
    have hinner_raw : ⟪xT, realMatCLM sys.A⁻¹ sys.b⟫ = (2 / Real.sqrt 2) * (5 * a₀ + a₁) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_two, hsol0, hsol1]
      dsimp [a₀, a₁]
      ring
    have hinner_eq : ⟪‖xT‖⁻¹ • xT, exactSolutionState sys⟫ =
        ⟪xT, realMatCLM sys.A⁻¹ sys.b⟫ / (‖xT‖ * ‖realMatCLM sys.A⁻¹ sys.b‖) := by
      dsimp [exactSolutionState]
      rw [inner_smul_left, inner_smul_right]
      simp [div_eq_mul_inv]
      ring
    have h5a_pos : 0 < 5 * a₀ + a₁ := by linarith [hxT0_bounds.1]
    have hval_nn : 0 ≤ (2 / Real.sqrt 2) * (5 * a₀ + a₁) / (‖xT‖ * ‖realMatCLM sys.A⁻¹ sys.b‖) := by
      positivity
    rw [hinner_eq, hinner_raw, abs_of_nonneg hval_nn]
    have hsq : ((2 / Real.sqrt 2) * (5 * a₀ + a₁) /
        (‖xT‖ * ‖realMatCLM sys.A⁻¹ sys.b‖)) ^ 2 < (99 / 100 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), mul_pow, ha_norm_sq,
        hsol_norm_sq, div_lt_iff₀ (by positivity)]
      linarith only [hcs_strict]
    nlinarith only [hsq, hval_nn]
  exact complex_unit_dist_gt_of_inner_lt hxT_pos (norm_exactSolutionState sys)
    (by norm_num) hinner_lt (by norm_num) θ

end StepSizeRefutation

/-! ### Refutation 4: Appendix C Sign Unrecoverability from `C x xᵀ` -/

section SignUnrecoverability

/-- **Refutation of Appendix C (`main.tex:589`)**: because `(-x)(-x)ᵀ = x xᵀ`, any unitary
block encoding `U` of `C x xᵀ` is simultaneously an exact unitary block encoding of
`C (-x) (-x)ᵀ`, yielding identical quantum states under every circuit using `U`, `b`, and `C`,
even though `⟪b, -x⟫ = -⟪b, x⟫` has opposite sign whenever `⟪b, x⟫ ≠ 0`. -/
theorem sign_unrecoverable_from_density_blockEncoding :
    ∃ (n : ℕ) (x b : EuclideanSpace ℝ (Fin n)),
      ‖x‖ = 1 ∧ ‖b‖ = 1 ∧ 0 < ⟪b, x⟫ ∧ ⟪b, -x⟫ < 0 ∧
      realRankOne (-x) (-x) = realRankOne x x ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) (C : ℝ)
        (U : Matrix (α × Fin n) (α × Fin n) ℂ),
        IsBlockEncoding a₀ U ((C : ℂ) • realToComplexMat (realRankOne x x)) ↔
        IsBlockEncoding a₀ U ((C : ℂ) • realToComplexMat (realRankOne (-x) (-x))) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by simp [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)
  have hinner : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hrank : realRankOne (-x) (-x) = realRankOne x x := by
    ext i j
    simp [realRankOne_apply]
  refine ⟨2, x, x, hx, hx, by linarith, by rw [inner_neg_right]; linarith, hrank, ?_⟩
  intro α _ _ a₀ C U
  rw [hrank]

end SignUnrecoverability

/-! ### Refutation 5: Appendix D Omitted Hypothesis and Section 4 Algebraic / Asymptotic Errors -/

section AppendixDAndSection4Refutations

/-- **Counterexample to Appendix D (`main.tex:635, 647`) when `3 η T ≤ ⟪b, x₀⟫` is omitted**:
on the concrete valid system `A = (1/10) I_2`, `b = e₀` (`ValidLinearSystem 2 1 11`) with
`T = 1`, `η = 1 / 6`, and `x₀ = (1 / 5) e₀`, all stated hypotheses of Appendix D
(`‖A‖ < 1`, `‖b‖ = 1`, `‖x₀‖ + 3 η T ≤ 1`) hold, yet BOTH line 635
(`|⟪b, x_T⟫|² ≥ |⟪b, x₀⟫ - 3 η T|²`) and line 647
(`successProb ≥ 4^{-2T} |⟪b, x₀⟫|² |⟪b, x₀⟫ - 3 η T|^{2T} |‖x₀‖ - 3 η T|²`) fail strictly. -/
theorem appendixD_bound_fails_without_inner_lower_bound :
    ∃ (sys : ValidLinearSystem 2 1 11) (x₀ : EuclideanSpace ℝ (Fin 2)) (η : ℝ) (T : ℕ),
      0 < η ∧ ‖x₀‖ + 3 * η * T ≤ 1 ∧
      ⟪sys.b, gdIter sys.A sys.b η x₀ T⟫ ^ 2 < (⟪sys.b, x₀⟫ - 3 * η * T) ^ 2 ∧
      successProb sys.A sys.b η x₀ T <
        (1 / (4 : ℝ) ^ (2 * T)) * ⟪sys.b, x₀⟫ ^ 2 * (⟪sys.b, x₀⟫ - 3 * η * T) ^ (2 * T) *
          (‖x₀‖ - 3 * η * T) ^ 2 := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hb_unit : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by simp [b, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)
  let sys : ValidLinearSystem 2 1 11 :=
    mkDiagSystem ![1 / 10, 1 / 10] b 11 (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
      hb_unit (1 / 10) (by norm_num) (fun i => by fin_cases i <;> norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 5 : ℝ) • b
  have hx0_norm : ‖x₀‖ = 1 / 5 := by
    dsimp [x₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hb_unit, mul_one]
  have hx0_inner : ⟪sys.b, x₀⟫ = 1 / 5 := by
    dsimp [x₀]
    change ⟪b, (1 / 5 : ℝ) • b⟫ = 1 / 5
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hb_unit, one_pow, mul_one]
  have hx1_eq : gdIter sys.A sys.b (1 / 6 : ℝ) x₀ 1 = (183 / 1000 : ℝ) • b := by
    apply WithLp.ofLp_injective (p := 2)
    ext i
    rw [gdIter_succ, gdIter_zero, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    change x₀.ofLp i - (1 / 6 : ℝ) * (ridgeGrad (Matrix.diagonal ![1 / 10, 1 / 10]) b x₀).ofLp i = _
    rw [ridgeGrad_diagonal_apply]
    fin_cases i
    · simp only [x₀, b, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
        Matrix.cons_val_zero]
      norm_num
    · simp only [x₀, b, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
  have hx1_inner : ⟪sys.b, gdIter sys.A sys.b (1 / 6 : ℝ) x₀ 1⟫ = 183 / 1000 := by
    rw [hx1_eq]
    change ⟪b, (183 / 1000 : ℝ) • b⟫ = 183 / 1000
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hb_unit, one_pow, mul_one]
  have hx1_norm : ‖gdIter sys.A sys.b (1 / 6 : ℝ) x₀ 1‖ = 183 / 1000 := by
    rw [hx1_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hb_unit, mul_one]
  refine ⟨sys, x₀, 1 / 6, 1, by norm_num, ?_, ?_, ?_⟩
  · rw [hx0_norm]; norm_num
  · rw [hx1_inner, hx0_inner]; norm_num
  · rw [successProb_one, hx0_inner, hx1_inner, hx1_norm, hx0_norm]
    norm_num

/-- **Counterexample to Section 4's denominator `9 - 1` (`main.tex:474`)**: for `s = 2`, `c₀ = 1`,
`cA = 1`, `t = 2`, the true recurrence value is `3812` (matching `complexityRecurrence_closed_form`
with denominator `9 s² - 1 = 35`), whereas the paper's `9 - 1` denominator gives `12303.5`. -/
theorem complexityRecurrence_paper_denominator_refuted :
    complexityRecurrence 2 1 1 2 = 3812 ∧
      complexityRecurrence 2 1 1 2 ≠
        (9 * (2 : ℝ) ^ 2) ^ 2 * 1 +
          (((9 * (2 : ℝ) ^ 2) ^ 2 - 1) / (9 - 1)) * (17 * (2 : ℝ) ^ 2 * 1) := by
  rw [complexityRecurrence_succ, complexityRecurrence_succ, complexityRecurrence_zero]
  norm_num

/-- **Counterexample to Section 4's asymptotic substitution (`main.tex:509-516`)**: substituting
`T(δ) = ⌈log(1 / δ)⌉` into the paper's own exponential bound `24^{2T} s^{2T}` (line 509) yields
growth at least `(1 / δ)^{6}` even at `s = 1`, which strictly exceeds
`C * (1 / δ) * (log (1 / δ))^{3.5}` for every constant `C > 0` for sufficiently small `δ > 0`. -/
theorem section4_asymptotic_substitution_refuted :
    ¬ ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ((24 : ℝ) ^ (2 * Nat.ceil (Real.log (1 / δ)))) ≤
        C * (1 / δ) * (Real.log (1 / δ)) ^ (7 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  set m : ℕ := Nat.ceil (Real.log (|C| + 2)) + 2
  have hm_ge2 : 2 ≤ m := by omega
  set δ : ℝ := Real.exp (-(m : ℝ))
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp (m : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      calc (2 : ℝ) < 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.2 hm2
    have hinv : δ = (Real.exp (m : ℝ))⁻¹ := by dsimp [δ]; rw [Real.exp_neg]
    rw [hinv, one_div]
    exact inv_strictAnti₀ (by norm_num) h2
  have hinvδ : 1 / δ = Real.exp (m : ℝ) := by
    dsimp [δ]; rw [one_div, Real.exp_neg, inv_inv]
  have hlogδ : Real.log (1 / δ) = (m : ℝ) := by
    rw [hinvδ, Real.log_exp]
  have hceil : Nat.ceil (Real.log (1 / δ)) = m := by
    rw [hlogδ, Nat.ceil_natCast]
  have hbound := hC δ hδ0 hδ1
  rw [hceil, hlogδ, hinvδ] at hbound
  have he6_le : Real.exp 6 ≤ 576 := by
    have he1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.8 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 6
      _ ≤ 576 := by norm_num
  have hlhs : Real.exp (6 * (m : ℝ)) ≤ (24 : ℝ) ^ (2 * m) := by
    have h1 : Real.exp (6 * (m : ℝ)) = (Real.exp 6) ^ m := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (24 : ℝ) ^ (2 * m) = (576 : ℝ) ^ m := by
      rw [pow_mul]; norm_num
    rw [h1, h2]
    exact pow_le_pow_left₀ (Real.exp_pos 6).le he6_le m
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 (by omega)
  have hrpow_le : (m : ℝ) ^ (7 / 2 : ℝ) ≤ (m : ℝ) ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
  have hm4_le : (m : ℝ) ^ (4 : ℝ) ≤ Real.exp (4 * (m : ℝ)) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    calc (m : ℝ) ^ 4 ≤ (Real.exp (m : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp (4 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
  have hC_lt : |C| + 2 < Real.exp (m : ℝ) := by
    have h1 : Real.log (|C| + 2) < (m : ℝ) := by
      have hceil_le : Real.log (|C| + 2) ≤ (Nat.ceil (Real.log (|C| + 2)) : ℝ) := Nat.le_ceil _
      have hm_eq : (m : ℝ) = (Nat.ceil (Real.log (|C| + 2)) : ℝ) + 2 := by push_cast [m]; rfl
      linarith
    calc |C| + 2 = Real.exp (Real.log (|C| + 2)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (m : ℝ) := Real.exp_lt_exp.2 h1
  have hrhs : C * Real.exp (m : ℝ) * (m : ℝ) ^ (7 / 2 : ℝ) < Real.exp (6 * (m : ℝ)) := by
    have hcle : C ≤ |C| + 2 := by linarith [le_abs_self C]
    have hprod : C * Real.exp (m : ℝ) * (m : ℝ) ^ (7 / 2 : ℝ) ≤
        (|C| + 2) * Real.exp (m : ℝ) * Real.exp (4 * (m : ℝ)) := by
      have h1 : C * Real.exp (m : ℝ) ≤ (|C| + 2) * Real.exp (m : ℝ) :=
        mul_le_mul_of_nonneg_right hcle (Real.exp_pos _).le
      exact mul_le_mul h1 (hrpow_le.trans hm4_le)
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hstrict : (|C| + 2) * Real.exp (m : ℝ) * Real.exp (4 * (m : ℝ)) <
        Real.exp (m : ℝ) * Real.exp (m : ℝ) * Real.exp (4 * (m : ℝ)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)) (Real.exp_pos _)
    have hexp_eq : Real.exp (m : ℝ) * Real.exp (m : ℝ) * Real.exp (4 * (m : ℝ)) =
        Real.exp (6 * (m : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  linarith

end AppendixDAndSection4Refutations

end Papers.arxiv_2502_13630

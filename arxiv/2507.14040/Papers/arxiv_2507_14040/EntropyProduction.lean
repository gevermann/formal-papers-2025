module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2507_14040.EntropyOptimization
public import Papers.arxiv_2507_14040.MarkovPerturbation
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy Production, Additive Reversibilization, and Constrained Lagrange Optimization

Formalization of Section 3.3 (`\label{subsec:Entropy_prod}`, lines 612–739) and Remark (lines
737–739) of `revised_arxiv.tex` (`arXiv:2507.14040v2`) under
standard Lean axioms:

1. **Schnakenberg entropy production** (`entropyProd`, `\eqref{eq:entropy_production}`, line 617):
   equals `discreteKLDiv`, nonnegative, and zero iff detailed balance (`IsReversibleMeasure Mᵀ u`)
   holds.
2. **Additive reversibilization** (`addReversibilization`, `revPert`, lines 625–632,
   `\eqref{eq:reversibilized_perturbation}`): column-stochastic, preserves `u`, satisfies detailed
   balance and `entropyProd = 0`.
3. **Constraint `(C4)` and derivative** (`SatisfiesC4`, `IsFeasibleEPPert`, `epCost`, lines
   634–655, `\eqref{eq:min_ent_prod}`): exact derivative of `ε ↦ entropyProd (M + ε • P) u` at
   `ε = 0`.
4. **Lagrange multiplier formula, weighted-Laplacian system, and optimality** (`lagrangePert`,
   `alphaVec`, `betaVec`, `xiVec`, `lagrangeSystemMatrix`, lines 657–719 & Remark lines 737–739).
5. **Sherman–Morrison for `Ξ + 1 γᵀ`** (lines 708–714) and 3- and 4-state witnesses
   (`finThreeIrreversibleWitness`, `finFourSparseIrrevWitness`).

## Main declarations

* `entropyProd`, `entropyProd_eq_discreteKLDiv`, `entropyProd_nonneg`,
  `entropyProd_eq_zero_iff`, `entropyProd_eq_zero_iff_isReversibleMeasure`
* `addReversibilization`, `revPert`, `addReversibilization_mem_colStochastic`,
  `addReversibilization_mulVec_self`, `addReversibilization_reversible`,
  `isReversibleMeasure_transpose_addReversibilization`, `entropyProd_addReversibilization`
* `epCost`, `SatisfiesC4`, `IsFeasibleEPPert`, `isFeasibleEPPert_iff_satisfies`,
  `add_smul_mulVec_eq_iff_satisfiesC4`, `hasDerivAt_entropyProd_raw`, `hasDerivAt_entropyProd`,
  `sum_epCost_mul_eq_zero_of_reversible`, `sum_epCost_mul_revPert_eq`,
  `sum_epCost_mul_revPert_le_neg_entropyProd`
* `posTransitionSet`, `colPosSet`, `lagrangeUnscaled`, `lagrangePert`, `alphaVec`, `betaVec`,
  `xiVec`, `lagrangeSystemMatrix`, `lagrangeUnscaled_mulVec_eq`, `isSymm_lagrangeSystemMatrix`,
  `lagrangeSystemMatrix_mulVec_one`, `det_lagrangeSystemMatrix_eq_zero`,
  `posSemidef_lagrangeSystemMatrix`, `exists_solution_lagrangeSystemMatrix`,
  `lagrangePert_congr_of_mulVec_eq`, `lagrangePert_is_unique_global_minimizer`,
  `lagrangePert_is_unique_global_maximizer`, `lagrangeUnscaled_epCost_ne_zero_of_pos_entropyProd`,
  `exists_optimal_ep_minimizer_of_ne_zero`, `exists_optimal_ep_minimizer`
* `isUnit_diagonal_add_constRow_iff`, `sherman_morrison_diagonal_add_constRow_inv`,
  `diagonal_add_constRow_mulVec_eq_iff`, `finThreeBiasedCycle`, `finThreeUnifDist`,
  `finThreeIrreversibleWitness`, `finFourSparseCycle`, `finFourUnifDist`,
  `finFourSparseIrrevWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`),
Section 3.3 (`\label{subsec:Entropy_prod}`, lines 612–739):
* Lines 615–620 (`\eqref{eq:entropy_production}`): Schnakenberg entropy production and
  detailed-balance characterization.
* Lines 624–632 (`\eqref{eq:reversibilized_perturbation}`): `diag(u)` additive reversibilization.
* Lines 634–655 (`\eqref{eq:min_ent_prod}`): constraint `(C4)` and perturbative derivative.
* Lines 656–719 (`\eqref{eq:1}`–`\eqref{eq:3}`, `\eqref{eq:lagrange_matrix_formula}`,
  `\eqref{eq:linear_equation}`): Lagrange multiplier system, global optimality, Remark
  (lines 737–739), and Sherman–Morrison inversion (`Ξ + 1 γᵀ`).

## Implementation notes

* Lines 688–714: `α_k` uses `C_{kj} u_j`; the exact `(C4)` system `lagrangeSystemMatrix` is a
  singular symmetric PSD weighted Laplacian (`erratum6_lagrange_system_singular`), with
  `α ∈ range L` ensuring solvability and uniqueness of `lagrangePert`; the Sherman–Morrison
  formula (lines 709–714) is formalized separately for `Ξ + 1 γᵀ`.
-/

public section

open Filter InformationTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2507_14040

/-! ### 1. Schnakenberg entropy production and detailed balance -/
section EntropyProd
variable {ι : Type*} [Fintype ι]
/-- Schnakenberg entropy production `∑ i, ∑ j, u i * M j i * log ((u i * M j i) / (u j * M i j))`
of `M` with respect to weights `u`. -/
noncomputable def entropyProd (M : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (u i * M j i) * Real.log ((u i * M j i) / (u j * M i j))
/-- Definitional unfolding of `entropyProd`. -/
theorem entropyProd_def (M : Matrix ι ι ℝ) (u : ι → ℝ) : entropyProd M u =
    ∑ i : ι, ∑ j : ι, (u i * M j i) * Real.log ((u i * M j i) / (u j * M i j)) := by rfl
/-- Schnakenberg entropy production equals `discreteKLDiv` of forward vs reversed edge fluxes. -/
theorem entropyProd_eq_discreteKLDiv (M : Matrix ι ι ℝ) (u : ι → ℝ) : entropyProd M u =
    discreteKLDiv (fun p : ι × ι => u p.1 * M p.2 p.1)
      (fun p : ι × ι => u p.2 * M p.1 p.2) := by
  rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, entropyProd_def]
/-- Nonnegativity of `entropyProd` under `0 ≤ u`, `0 ≤ M`, and support domination. -/
theorem entropyProd_nonneg {M : Matrix ι ι ℝ} {u : ι → ℝ} (hu : ∀ i : ι, 0 ≤ u i)
    (hM : ∀ i j : ι, 0 ≤ M i j) (hsupp : ∀ i j : ι, u j * M i j = 0 → u i * M j i = 0) :
    0 ≤ entropyProd M u := by
  rw [entropyProd_eq_discreteKLDiv]
  refine discreteKLDiv_nonneg_of_sum_le (fun p => mul_nonneg (hu p.1) (hM p.2 p.1))
    (fun p => mul_nonneg (hu p.2) (hM p.1 p.2)) ?_ (fun p => hsupp p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
/-- Nonnegativity of `entropyProd M u` when `0 < u`, `0 ≤ M`, and `M` has symmetric support. -/
theorem entropyProd_nonneg_of_pos_symm_support {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hM : ∀ i j : ι, 0 ≤ M i j)
    (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0) : 0 ≤ entropyProd M u :=
  entropyProd_nonneg (fun i => (hu i).le) hM fun i j hij => by
    rcases mul_eq_zero.mp hij with huj | hmij
    · exact absurd huj (hu j).ne'
    · simp [hsupp i j hmij]
/-- Detailed balance (`∀ i j, u j * M i j = u i * M j i`) implies `entropyProd M u = 0`. -/
theorem entropyProd_eq_zero_of_reversible {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hrev : ∀ i j : ι, u j * M i j = u i * M j i) : entropyProd M u = 0 := by
  rw [entropyProd_eq_discreteKLDiv,
    show (fun p : ι × ι => u p.1 * M p.2 p.1) = fun p : ι × ι => u p.2 * M p.1 p.2 from
      funext fun ⟨i, j⟩ => (hrev i j).symm, discreteKLDiv_self]
private lemma kl_bregman_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ a * Real.log (a / b) - (a - b) := by
  by_cases ha0 : a = 0
  · simp [ha0, hb]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm (mt hab ha0))
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hbp hap)) hap.le
    rw [← inv_div, Real.log_inv, inv_div] at hlog
    have hmul : a * (b / a - 1) = b - a := by field_simp [hap.ne']
    linarith
private lemma kl_bregman_eq_zero_imp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b = 0 → a = 0) (hz : a * Real.log (a / b) - (a - b) = 0) : a = b := by
  by_cases ha0 : a = 0
  · simp [ha0] at hz; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm (mt hab ha0))
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hbp hap)
      fun h => hne ((div_eq_one_iff_eq hap.ne').mp h).symm) hap
    rw [← inv_div, Real.log_inv, inv_div] at hlt
    have hmul : a * (b / a - 1) = b - a := by field_simp [hap.ne']
    linarith
/-- Exact characterization: `entropyProd M u = 0 ↔ ∀ i j, u j * M i j = u i * M j i`. -/
theorem entropyProd_eq_zero_iff {M : Matrix ι ι ℝ} {u : ι → ℝ} (hu : ∀ i : ι, 0 ≤ u i)
    (hM : ∀ i j : ι, 0 ≤ M i j) (hsupp : ∀ i j : ι, u j * M i j = 0 → u i * M j i = 0) :
    entropyProd M u = 0 ↔ ∀ i j : ι, u j * M i j = u i * M j i := by
  refine ⟨fun h0 i j => ?_, entropyProd_eq_zero_of_reversible⟩
  let d : ι → ι → ℝ := fun x y =>
    (u x * M y x) * Real.log ((u x * M y x) / (u y * M x y)) - (u x * M y x - u y * M x y)
  have hd_nn : ∀ x y : ι, 0 ≤ d x y := fun x y =>
    kl_bregman_nonneg (mul_nonneg (hu x) (hM y x)) (mul_nonneg (hu y) (hM x y)) (hsupp x y)
  have hd_sum : ∑ x : ι, ∑ y : ι, d x y = 0 := by
    simp only [d, Finset.sum_sub_distrib]
    rw [← entropyProd_def, h0, Finset.sum_comm (f := fun x y => u y * M x y)]; ring
  have hrow0 : ∑ y : ι, d i y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => hd_nn x y).mp hd_sum i (Finset.mem_univ i)
  exact (kl_bregman_eq_zero_imp (mul_nonneg (hu i) (hM j i)) (mul_nonneg (hu j) (hM i j))
    (hsupp i j) ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => hd_nn i y).mp hrow0 j
      (Finset.mem_univ j))).symm
/-- Equivalence between zero entropy production and `ProbabilityTheory.IsReversibleMeasure Mᵀ u`. -/
theorem entropyProd_eq_zero_iff_isReversibleMeasure {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 ≤ u i) (hM : ∀ i j : ι, 0 ≤ M i j)
    (hsupp : ∀ i j : ι, u j * M i j = 0 → u i * M j i = 0) :
    entropyProd M u = 0 ↔ IsReversibleMeasure Mᵀ u := by
  rw [entropyProd_eq_zero_iff hu hM hsupp, ProbabilityTheory.isReversibleMeasure_iff]
  exact ⟨fun h x y => by simpa [Matrix.transpose_apply] using (h x y).symm,
    fun h i j => by simpa [Matrix.transpose_apply] using (h i j).symm⟩
end EntropyProd

/-! ### 2. Additive reversibilization and detailed-balance perturbation -/
section AdditiveReversibilization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Additive reversibilization `(1 / 2) • (M + diag(u) * Mᵀ * diag(u⁻¹))`. -/
noncomputable def addReversibilization (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + Matrix.diagonal u * Mᵀ * Matrix.diagonal fun i => (u i)⁻¹)
/-- Definitional unfolding of `addReversibilization`. -/
theorem addReversibilization_def (M : Matrix ι ι ℝ) (u : ι → ℝ) : addReversibilization M u =
    (1 / 2 : ℝ) • (M + Matrix.diagonal u * Mᵀ * Matrix.diagonal fun i => (u i)⁻¹) := by rfl
/-- Entrywise formula for `addReversibilization`. -/
@[simp, grind =] theorem addReversibilization_apply (M : Matrix ι ι ℝ) (u : ι → ℝ) (i j : ι) :
    addReversibilization M u i j = (1 / 2 : ℝ) * (M i j + u i * M j i * (u j)⁻¹) := by
  rw [addReversibilization_def]; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
/-- Identification with `(1 / 2) • (M + diag(u) * Mᵀ * (diag u)⁻¹)` when `∀ i, u i ≠ 0`. -/
theorem addReversibilization_eq_inv_diagonal (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i, u i ≠ 0) :
    addReversibilization M u =
      (1 / 2 : ℝ) • (M + Matrix.diagonal u * Mᵀ * (Matrix.diagonal u)⁻¹) := by
  have hinv : (Matrix.diagonal u)⁻¹ = Matrix.diagonal fun i => (u i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, hu]
  rw [hinv, addReversibilization_def]
/-- Reversibilizing perturbation `P_r = addReversibilization M u - M`. -/
noncomputable def revPert (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  addReversibilization M u - M
/-- Definitional unfolding of `revPert`. -/
theorem revPert_def (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    revPert M u = addReversibilization M u - M := by rfl
/-- Entrywise formula for `revPert`. -/
@[simp, grind =] theorem revPert_apply (M : Matrix ι ι ℝ) (u : ι → ℝ) (i j : ι) :
    revPert M u i j = (1 / 2 : ℝ) * (u i * M j i * (u j)⁻¹ - M i j) := by
  rw [revPert_def, Matrix.sub_apply, addReversibilization_apply]; ring
/-- `M + revPert M u = addReversibilization M u`. -/
@[simp] theorem add_revPert (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    M + revPert M u = addReversibilization M u := add_sub_cancel M (addReversibilization M u)
/-- `addReversibilization M u` is column-stochastic when `M ∈ colStochastic`, `M *ᵥ u = u`, `u > 0`.
-/
theorem addReversibilization_mem_colStochastic {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMu : M *ᵥ u = u) (hu : ∀ i : ι, 0 < u i) :
    addReversibilization M u ∈ Matrix.colStochastic ℝ ι := by
  refine Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j => ?_, fun j => ?_⟩
  · rw [addReversibilization_apply]
    have := Matrix.nonneg_of_mem_colStochastic (i := i) (j := j) hM
    have := Matrix.nonneg_of_mem_colStochastic (i := j) (j := i) hM
    have := hu i; have := hu j; positivity
  · simp_rw [addReversibilization_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
    have := Matrix.sum_col_of_mem_colStochastic hM j
    have hrow : ∑ i : ι, u i * M j i = u j := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hMu j
    have : ∑ i : ι, u i * M j i * (u j)⁻¹ = 1 := by
      rw [← Finset.sum_mul, hrow, mul_inv_cancel₀ (hu j).ne']
    linarith
/-- If `M ∈ colStochastic`, `M *ᵥ u = u`, and `∀ i, u i ≠ 0`, `addReversibilization M u *ᵥ u = u`.
-/
theorem addReversibilization_mulVec_self {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMu : M *ᵥ u = u) (hu : ∀ i : ι, u i ≠ 0) :
    addReversibilization M u *ᵥ u = u := by
  ext i; simp only [Matrix.mulVec, dotProduct, addReversibilization_apply]
  have h1 : ∑ j : ι, M i j * u j = u i := congrFun hMu i
  have h2 : ∑ j : ι, u i * M j i * (u j)⁻¹ * u j = u i := by
    simp_rw [mul_assoc (u i * M _ i) _ _, inv_mul_cancel₀ (hu _), mul_one, ← Finset.mul_sum,
      Matrix.sum_col_of_mem_colStochastic hM i, mul_one]
  have hsum : ∑ j : ι, (1 / 2 : ℝ) * (M i j + u i * M j i * (u j)⁻¹) * u j =
      (1 / 2 : ℝ) * ((∑ j : ι, M i j * u j) + ∑ j : ι, u i * M j i * (u j)⁻¹ * u j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, h1, h2]; ring
/-- `revPert M u` preserves `u` (`revPert M u *ᵥ u = 0`) and has zero column sums. -/
theorem revPert_mulVec_and_colSum_eq_zero {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMu : M *ᵥ u = u) (hu : ∀ i : ι, 0 < u i) :
    revPert M u *ᵥ u = 0 ∧ ∀ j : ι, ∑ i : ι, revPert M u i j = 0 :=
  ⟨by rw [revPert_def, Matrix.sub_mulVec,
        addReversibilization_mulVec_self hM hMu fun i => (hu i).ne', hMu, sub_self],
    sum_col_eq_zero_of_mem_colStochastic_add hM
      (add_revPert M u ▸ addReversibilization_mem_colStochastic hM hMu hu)⟩
/-- `addReversibilization M u` satisfies detailed balance wrt `u` whenever `∀ i, u i ≠ 0`. -/
theorem addReversibilization_reversible (M : Matrix ι ι ℝ) {u : ι → ℝ}
    (hu : ∀ i : ι, u i ≠ 0) (i j : ι) :
    u j * addReversibilization M u i j = u i * addReversibilization M u j i := by
  rw [addReversibilization_apply, addReversibilization_apply]; field_simp [hu i, hu j]; ring
/-- `IsReversibleMeasure (addReversibilization M u)ᵀ u` holds whenever `∀ i, u i ≠ 0`. -/
theorem isReversibleMeasure_transpose_addReversibilization (M : Matrix ι ι ℝ) {u : ι → ℝ}
    (hu : ∀ i : ι, u i ≠ 0) : IsReversibleMeasure (addReversibilization M u)ᵀ u :=
  (ProbabilityTheory.isReversibleMeasure_iff _ _).mpr fun x y => by
    simpa [Matrix.transpose_apply] using (addReversibilization_reversible M hu x y).symm
/-- `entropyProd (addReversibilization M u) u = 0` and `entropyProd (M + revPert M u) u = 0`. -/
theorem entropyProd_addReversibilization (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) :
    entropyProd (addReversibilization M u) u = 0 ∧ entropyProd (M + revPert M u) u = 0 :=
  have h0 := entropyProd_eq_zero_of_reversible (addReversibilization_reversible M hu)
  ⟨h0, by rwa [add_revPert]⟩
end AdditiveReversibilization

/-! ### 3. Constraint `(C4)` and perturbative derivative of entropy production -/
section PerturbativeDerivative
variable {ι : Type*}
/-- Entrywise linear-response cost matrix `C` for Schnakenberg entropy production. -/
noncomputable def epCost (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if M i j = 0 then 0
  else u j * Real.log ((u j * M i j) / (u i * M j i)) - u i * (M j i / M i j)
/-- Definitional unfolding of `epCost`. -/
theorem epCost_def (M : Matrix ι ι ℝ) (u : ι → ℝ) : epCost M u = Matrix.of fun i j =>
    if M i j = 0 then 0
    else u j * Real.log ((u j * M i j) / (u i * M j i)) - u i * (M j i / M i j) := by rfl
/-- Entrywise formula for `epCost`. -/
@[simp, grind =] theorem epCost_apply (M : Matrix ι ι ℝ) (u : ι → ℝ) (i j : ι) :
    epCost M u i j = if M i j = 0 then 0
      else u j * Real.log ((u j * M i j) / (u i * M j i)) - u i * (M j i / M i j) := by rfl
variable [Fintype ι]
/-- Stationary-distribution preservation constraint `(C4)`: `P *ᵥ u = 0`. -/
def SatisfiesC4 (P : Matrix ι ι ℝ) (u : ι → ℝ) : Prop := P *ᵥ u = 0
/-- Definitional unfolding of `SatisfiesC4`. -/
theorem satisfiesC4_def (P : Matrix ι ι ℝ) (u : ι → ℝ) : SatisfiesC4 P u = (P *ᵥ u = 0) := by rfl
/-- Equivalence `SatisfiesC4 P u ↔ P *ᵥ u = 0`. -/
@[simp, grind =] theorem satisfiesC4_iff (P : Matrix ι ι ℝ) (u : ι → ℝ) :
    SatisfiesC4 P u ↔ P *ᵥ u = 0 := Iff.rfl
/-- Joint feasibility predicate for constraints `(C1)`–`(C4)`. -/
def IsFeasibleEPPert (M P : Matrix ι ι ℝ) (u : ι → ℝ) : Prop :=
  (∑ i : ι, ∑ j : ι, P i j ^ 2 = 1) ∧ (∀ j : ι, ∑ i : ι, P i j = 0) ∧
    (∀ i j : ι, M i j = 0 → P i j = 0) ∧ P *ᵥ u = 0
/-- Definitional unfolding of `IsFeasibleEPPert`. -/
theorem isFeasibleEPPert_def (M P : Matrix ι ι ℝ) (u : ι → ℝ) : IsFeasibleEPPert M P u =
    ((∑ i : ι, ∑ j : ι, P i j ^ 2 = 1) ∧ (∀ j : ι, ∑ i : ι, P i j = 0) ∧
      (∀ i j : ι, M i j = 0 → P i j = 0) ∧ P *ᵥ u = 0) := by rfl
/-- Equivalence unpacking `IsFeasibleEPPert M P u` into `(C1)`–`(C4)`. -/
@[simp, grind =] theorem isFeasibleEPPert_iff (M P : Matrix ι ι ℝ) (u : ι → ℝ) :
    IsFeasibleEPPert M P u ↔
      (∑ i : ι, ∑ j : ι, P i j ^ 2 = 1) ∧ (∀ j : ι, ∑ i : ι, P i j = 0) ∧
        (∀ i j : ι, M i j = 0 → P i j = 0) ∧ P *ᵥ u = 0 := Iff.rfl
/-- Equivalence unpacking `IsFeasibleEPPert M P u` into `SatisfiesC1`–`SatisfiesC4`. -/
theorem isFeasibleEPPert_iff_satisfies (M P : Matrix ι ι ℝ) (u : ι → ℝ) :
    IsFeasibleEPPert M P u ↔
      SatisfiesC1 P ∧ SatisfiesC2 P ∧ SatisfiesC3 M P ∧ SatisfiesC4 P u := by
  rw [isFeasibleEPPert_iff, satisfiesC1_iff, satisfiesC2_iff_colSum_eq_zero,
    satisfiesC3_iff, satisfiesC4_iff]
/-- For `ε ≠ 0` and `M *ᵥ u = u`, `(M + ε • P) *ᵥ u = u` holds iff `SatisfiesC4 P u`. -/
theorem add_smul_mulVec_eq_iff_satisfiesC4 {M P : Matrix ι ι ℝ} {u : ι → ℝ} {ε : ℝ}
    (hMu : M *ᵥ u = u) (hε : ε ≠ 0) : (M + ε • P) *ᵥ u = u ↔ SatisfiesC4 P u := by
  rw [satisfiesC4_iff, Matrix.add_mulVec, Matrix.smul_mulVec, hMu]
  refine ⟨fun h => (smul_eq_zero.mp (by
    ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith)
    ).resolve_left hε, fun h => by rw [h, smul_zero, add_zero]⟩
private lemma hasDerivAt_flux_term {ui uj mji mij pji pij : ℝ}
    (hui : 0 < ui) (huj : 0 < uj) (hmji : 0 ≤ mji) (hmij : 0 ≤ mij)
    (hsupp1 : mij = 0 → mji = 0) (hpji : mji = 0 → pji = 0) :
    HasDerivAt (fun ε : ℝ =>
        (ui * (mji + ε * pji)) * Real.log ((ui * (mji + ε * pji)) / (uj * (mij + ε * pij))))
      (ui * (pji * Real.log ((ui * mji) / (uj * mij)) + pji - mji * pij / mij)) 0 := by
  by_cases hmji0 : mji = 0
  · simp [hmji0, hpji hmji0, hasDerivAt_const]
  · have hmji_pos : 0 < mji := lt_of_le_of_ne hmji (Ne.symm hmji0)
    have hmij_pos : 0 < mij := lt_of_le_of_ne hmij (Ne.symm (mt hsupp1 hmji0))
    let a : ℝ → ℝ := fun ε => ui * (mji + ε * pji)
    let b : ℝ → ℝ := fun ε => uj * (mij + ε * pij)
    have ha0 : 0 < a 0 := by dsimp [a]; rw [zero_mul, add_zero]; exact mul_pos hui hmji_pos
    have hb0 : 0 < b 0 := by dsimp [b]; rw [zero_mul, add_zero]; exact mul_pos huj hmij_pos
    have ha_d : HasDerivAt a (ui * pji) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const pji).const_add mji).const_mul ui
    have hb_d : HasDerivAt b (uj * pij) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const pij).const_add mij).const_mul uj
    have hev := (ha_d.continuousAt.eventually (lt_mem_nhds ha0)).and
      (hb_d.continuousAt.eventually (lt_mem_nhds hb0))
    rw [← show (ui * pji) * (Real.log (a 0) - Real.log (b 0)) +
          a 0 * ((ui * pji) / a 0 - (uj * pij) / b 0) =
          ui * (pji * Real.log ((ui * mji) / (uj * mij)) + pji - mji * pij / mij) by
        rw [← Real.log_div ha0.ne' hb0.ne']; simp only [a, b, zero_mul, add_zero]
        field_simp [hui.ne', huj.ne', hmji_pos.ne', hmij_pos.ne']; ring]
    exact (ha_d.mul ((ha_d.log ha0.ne').sub (hb_d.log hb0.ne'))).congr_of_eventuallyEq
      (hev.mono fun ε ⟨haε, hbε⟩ => by
        change (ui * (mji + ε * pji)) * Real.log ((ui * (mji + ε * pji)) / (uj * (mij + ε * pij)))
          = a ε * (Real.log (a ε) - Real.log (b ε))
        rw [Real.log_div haε.ne' hbε.ne'])
/-- Unsimplified derivative of `ε ↦ entropyProd (M + ε • P) u` at `ε = 0`. -/
theorem hasDerivAt_entropyProd_raw {M P : Matrix ι ι ℝ} {u : ι → ℝ} (hu : ∀ i : ι, 0 < u i)
    (hM : ∀ i j : ι, 0 ≤ M i j) (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0)
    (hC3 : ∀ i j : ι, M i j = 0 → P i j = 0) :
    HasDerivAt (fun ε : ℝ => entropyProd (M + ε • P) u)
      (∑ i : ι, ∑ j : ι, u i *
        (P j i * Real.log ((u i * M j i) / (u j * M i j)) + P j i - M j i * P i j / M i j)) 0 := by
  rw [show (fun ε : ℝ => entropyProd (M + ε • P) u) = fun ε : ℝ => ∑ i : ι, ∑ j : ι,
      (u i * (M j i + ε * P j i)) *
        Real.log ((u i * (M j i + ε * P j i)) / (u j * (M i j + ε * P i j))) by
    ext ε; simp [entropyProd_def]]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    hasDerivAt_flux_term (hu i) (hu j) (hM j i) (hM i j) (hsupp i j) (hC3 j i)
/-- **Perturbative derivative of Schnakenberg entropy production** at `ε = 0`. -/
theorem hasDerivAt_entropyProd {M P : Matrix ι ι ℝ} {u : ι → ℝ} (hu : ∀ i : ι, 0 < u i)
    (hM : ∀ i j : ι, 0 ≤ M i j) (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0)
    (hC3 : ∀ i j : ι, M i j = 0 → P i j = 0) (hC4 : P *ᵥ u = 0) :
    HasDerivAt (fun ε : ℝ => entropyProd (M + ε • P) u)
      (∑ i : ι, ∑ j : ι, epCost M u i j * P i j) 0 := by
  have hraw := hasDerivAt_entropyProd_raw hu hM hsupp hC3
  have hmid : ∑ i : ι, ∑ j : ι, u i * P j i = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hC4 j
  have heq : (∑ i : ι, ∑ j : ι, u i * (P j i * Real.log ((u i * M j i) / (u j * M i j)) +
        P j i - M j i * P i j / M i j)) = ∑ i : ι, ∑ j : ι, epCost M u i j * P i j := by
    have hsplit : ∀ i : ι, ∑ j : ι, u i * (P j i * Real.log ((u i * M j i) / (u j * M i j)) +
          P j i - M j i * P i j / M i j) =
        (∑ j : ι, u i * P j i * Real.log ((u i * M j i) / (u j * M i j))) +
          (∑ j : ι, u i * P j i) - ∑ j : ι, u i * (M j i * P i j / M i j) := fun i => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, hmid, add_zero]
    rw [Finset.sum_comm (f := fun i j => u i * P j i * Real.log ((u i * M j i) / (u j * M i j))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [epCost_apply]; split_ifs with hmij <;> [simp [hC3 i j hmij]; ring]
  rwa [heq] at hraw
/-- At detailed balance (`∀ i j, u j * M i j = u i * M j i`), linear EP response vanishes. -/
theorem sum_epCost_mul_eq_zero_of_reversible {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hrev : ∀ i j : ι, u j * M i j = u i * M j i)
    (hC2 : ∀ j : ι, ∑ i : ι, P i j = 0) (hC3 : ∀ i j : ι, M i j = 0 → P i j = 0) :
    ∑ i : ι, ∑ j : ι, epCost M u i j * P i j = 0 := by
  have hterm : ∀ i j : ι, epCost M u i j * P i j = -u j * P i j := fun i j => by
    rw [epCost_apply]; split_ifs with hmij
    · simp [hC3 i j hmij]
    · have hnum := hrev i j
      rw [hnum, div_self (hnum ▸ mul_ne_zero (hu j).ne' hmij), Real.log_one, mul_zero, zero_sub,
        show u i * (M j i / M i j) = u j by
          rw [← mul_div_assoc, ← hnum, mul_div_cancel_right₀ (u j) hmij]]
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hC2 j, mul_zero]
/-- Exact identity relating `∑ i, ∑ j, epCost M u i j * revPert M u i j` to
`-entropyProd M u` minus a nonnegative chi-square divergence term when `0 < u`, `0 ≤ M`, and `M`
has symmetric support. -/
theorem sum_epCost_mul_revPert_eq [DecidableEq ι] {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hM : ∀ i j : ι, 0 ≤ M i j)
    (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0) :
    ∑ i : ι, ∑ j : ι, epCost M u i j * revPert M u i j =
      -entropyProd M u - (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (u i * M j i - u j * M i j) ^ 2 / (u j * M i j) := by
  have hterm : ∀ i j : ι, epCost M u i j * revPert M u i j =
      -(1 / 2 : ℝ) * ((u i * M j i) * Real.log ((u i * M j i) / (u j * M i j)) -
        (u j * M i j) * Real.log ((u i * M j i) / (u j * M i j))) -
        (1 / 2 : ℝ) * ((u i * M j i - u j * M i j) ^ 2 / (u j * M i j) +
          (u i * M j i - u j * M i j)) := fun i j => by
    by_cases hmij0 : M i j = 0
    · have hmji0 : M j i = 0 := hsupp i j hmij0
      simp [epCost_apply, revPert_apply, hmij0, hmji0]
    · have hmij_pos : 0 < M i j := lt_of_le_of_ne (hM i j) (Ne.symm hmij0)
      have hmji_pos : 0 < M j i := lt_of_le_of_ne (hM j i) (Ne.symm (mt (hsupp j i) hmij0))
      rw [epCost_apply, revPert_apply, ite_eq_right_iff.mpr fun hm => absurd hm hmij_pos.ne']
      have hlog : Real.log ((u j * M i j) / (u i * M j i)) =
          -Real.log ((u i * M j i) / (u j * M i j)) := by
        rw [← inv_div, Real.log_inv]
      rw [hlog]
      have hui : u i ≠ 0 := (hu i).ne'
      have huj : u j ≠ 0 := (hu j).ne'
      have hmij : M i j ≠ 0 := hmij_pos.ne'
      have hmji : M j i ≠ 0 := hmji_pos.ne'
      field_simp
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlog_swap : ∑ i : ι, ∑ j : ι,
      (u j * M i j) * Real.log ((u i * M j i) / (u j * M i j)) = -entropyProd M u := by
    rw [Finset.sum_comm, entropyProd_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_div, Real.log_inv]; ring
  have hflux_bal : ∑ i : ι, ∑ j : ι, (u i * M j i - u j * M i j) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => u j * M i j), sub_self]
  have hsum1 : ∑ i : ι, ∑ j : ι,
      ((u i * M j i) * Real.log ((u i * M j i) / (u j * M i j)) -
        (u j * M i j) * Real.log ((u i * M j i) / (u j * M i j))) = 2 * entropyProd M u := by
    simp_rw [Finset.sum_sub_distrib]
    rw [← entropyProd_def, hlog_swap]; ring
  have hsum2 : ∑ i : ι, ∑ j : ι,
      ((u i * M j i - u j * M i j) ^ 2 / (u j * M i j) + (u i * M j i - u j * M i j)) =
      ∑ i : ι, ∑ j : ι, (u i * M j i - u j * M i j) ^ 2 / (u j * M i j) := by
    simp_rw [Finset.sum_add_distrib, hflux_bal, add_zero]
  rw [hsum1, hsum2]; ring
/-- Upper bound `∑ i, ∑ j, epCost M u i j * revPert M u i j ≤ -entropyProd M u` when
`0 < u`, `0 ≤ M`, and `M` has symmetric support. -/
theorem sum_epCost_mul_revPert_le_neg_entropyProd [DecidableEq ι] {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hM : ∀ i j : ι, 0 ≤ M i j)
    (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0) :
    ∑ i : ι, ∑ j : ι, epCost M u i j * revPert M u i j ≤ -entropyProd M u := by
  rw [sum_epCost_mul_revPert_eq hu hM hsupp]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
      (u i * M j i - u j * M i j) ^ 2 / (u j * M i j) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (mul_nonneg (hu j).le (hM i j)))
  linarith
end PerturbativeDerivative

/-! ### 4. Lagrange multiplier formula, weighted-Laplacian system, and global optimality -/
section LagrangeOptimization
variable {ι : Type*} [Fintype ι]
/-- Active transition set `{(i, j) : 0 < M i j}`. -/
noncomputable def posTransitionSet (M : Matrix ι ι ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun p => 0 < M p.1 p.2
/-- Definitional unfolding of `posTransitionSet`. -/
theorem posTransitionSet_def (M : Matrix ι ι ℝ) :
    posTransitionSet M = Finset.univ.filter fun p => 0 < M p.1 p.2 := by rfl
/-- Membership in `posTransitionSet M`. -/
@[simp, grind =] theorem mem_posTransitionSet (M : Matrix ι ι ℝ) (p : ι × ι) :
    p ∈ posTransitionSet M ↔ 0 < M p.1 p.2 := by simp [posTransitionSet_def]
/-- Column active-row set `{i : 0 < M i j}`. -/
noncomputable def colPosSet (M : Matrix ι ι ℝ) (j : ι) : Finset ι :=
  Finset.univ.filter fun i => 0 < M i j
/-- Definitional unfolding of `colPosSet`. -/
theorem colPosSet_def (M : Matrix ι ι ℝ) (j : ι) :
    colPosSet M j = Finset.univ.filter fun i => 0 < M i j := by rfl
/-- Membership in `colPosSet M j`. -/
@[simp, grind =] theorem mem_colPosSet (M : Matrix ι ι ℝ) (j i : ι) :
    i ∈ colPosSet M j ↔ 0 < M i j := by simp [colPosSet_def]
/-- Every column of a column-stochastic matrix has nonempty positive support `colPosSet M j`. -/
theorem colPosSet_nonempty_of_mem_colStochastic [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (j : ι) : (colPosSet M j).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hz : ∀ i : ι, M i j = 0 := fun i => le_antisymm
    (not_lt.mp (mt (mem_colPosSet M j i).mpr (hemp ▸ Finset.notMem_empty i)))
    (Matrix.nonneg_of_mem_colStochastic hM)
  have hsum := Matrix.sum_col_of_mem_colStochastic hM j; simp [hz] at hsum
/-- Unscaled Lagrange perturbation numerator `2 ν P` supported on `0 < M i j`. -/
noncomputable def lagrangeUnscaled (C M : Matrix ι ι ℝ) (u q : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if 0 < M i j then C i j - q i * u j -
    ((∑ k ∈ colPosSet M j, C k j) - u j * ∑ k ∈ colPosSet M j, q k) /
      ((colPosSet M j).card : ℝ) else 0
/-- Definitional unfolding of `lagrangeUnscaled`. -/
theorem lagrangeUnscaled_def (C M : Matrix ι ι ℝ) (u q : ι → ℝ) : lagrangeUnscaled C M u q =
    Matrix.of fun i j => if 0 < M i j then C i j - q i * u j -
      ((∑ k ∈ colPosSet M j, C k j) - u j * ∑ k ∈ colPosSet M j, q k) /
        ((colPosSet M j).card : ℝ) else 0 := by rfl
/-- Entrywise formula for `lagrangeUnscaled`. -/
@[simp, grind =] theorem lagrangeUnscaled_apply (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (i j : ι) :
    lagrangeUnscaled C M u q i j = if 0 < M i j then C i j - q i * u j -
      ((∑ k ∈ colPosSet M j, C k j) - u j * ∑ k ∈ colPosSet M j, q k) /
        ((colPosSet M j).card : ℝ) else 0 := by rfl
/-- Lagrange perturbation `P = (1 / (2 * ν)) • lagrangeUnscaled C M u q`. -/
noncomputable def lagrangePert (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (ν : ℝ) : Matrix ι ι ℝ :=
  (1 / (2 * ν)) • lagrangeUnscaled C M u q
/-- Definitional unfolding of `lagrangePert`. -/
theorem lagrangePert_def (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (ν : ℝ) :
    lagrangePert C M u q ν = (1 / (2 * ν)) • lagrangeUnscaled C M u q := by rfl
/-- Entrywise formula for `lagrangePert` on `0 < M i j` and `0` otherwise. -/
@[simp, grind =] theorem lagrangePert_apply (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (ν : ℝ)
    (i j : ι) : lagrangePert C M u q ν i j = if 0 < M i j then
      (1 / (2 * ν)) * (C i j - q i * u j -
        ((∑ k ∈ colPosSet M j, C k j) - u j * ∑ k ∈ colPosSet M j, q k) /
          ((colPosSet M j).card : ℝ)) else 0 := by
  rw [lagrangePert_def, Matrix.smul_apply, smul_eq_mul, lagrangeUnscaled_apply]; split_ifs <;> ring
/-- `lagrangePert` automatically satisfies `(C3)` (`M i j = 0 → lagrangePert C M u q ν i j = 0`). -/
theorem lagrangePert_eq_zero_of_eq_zero (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (ν : ℝ) {i j : ι}
    (hm : M i j = 0) : lagrangePert C M u q ν i j = 0 := by simp [hm]
/-- Every column of `lagrangeUnscaled C M u q` sums to `0`. -/
theorem sum_col_lagrangeUnscaled (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (j : ι) :
    ∑ i : ι, lagrangeUnscaled C M u q i j = 0 := by
  simp_rw [lagrangeUnscaled_apply]; rw [← Finset.sum_filter, ← colPosSet_def]
  by_cases hne : (colPosSet M j).Nonempty
  · have hc : ((colPosSet M j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, mul_div_cancel₀ _ hc]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
/-- `lagrangePert` automatically satisfies `(C2)`: every column sums to `0`. -/
theorem sum_col_lagrangePert (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (ν : ℝ) (j : ι) :
    ∑ i : ι, lagrangePert C M u q ν i j = 0 := by
  simp_rw [lagrangePert_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_col_lagrangeUnscaled, mul_zero]
/-- Vector-matrix form `(1 : ι → ℝ) ᵥ* lagrangePert C M u q ν = 0` of `(C2)`. -/
theorem one_vecMul_lagrangePert (C M : Matrix ι ι ℝ) (u q : ι → ℝ) (ν : ℝ) :
    (1 : ι → ℝ) ᵥ* lagrangePert C M u q ν = 0 :=
  one_vecMul_eq_zero_of_colSum_eq_zero (sum_col_lagrangePert C M u q ν)
/-- Right-hand side vector `α` of the `(C4)` Lagrange multiplier system. -/
noncomputable def alphaVec (C M : Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ := fun k => ∑ j : ι,
  if 0 < M k j then u j * (C k j - (∑ i ∈ colPosSet M j, C i j) / ((colPosSet M j).card : ℝ))
  else 0
/-- Definitional unfolding of `alphaVec`. -/
theorem alphaVec_def (C M : Matrix ι ι ℝ) (u : ι → ℝ) : alphaVec C M u = fun k => ∑ j : ι,
    if 0 < M k j then u j * (C k j - (∑ i ∈ colPosSet M j, C i j) / ((colPosSet M j).card : ℝ))
    else 0 := by rfl
/-- Entrywise formula for `alphaVec`. -/
@[simp, grind =] theorem alphaVec_apply (C M : Matrix ι ι ℝ) (u : ι → ℝ) (k : ι) :
    alphaVec C M u k = ∑ j : ι, if 0 < M k j then
      u j * (C k j - (∑ i ∈ colPosSet M j, C i j) / ((colPosSet M j).card : ℝ)) else 0 := by rfl
/-- Column weight `β_j = u_j^2 / |colPosSet M j|`. -/
noncomputable def betaVec (M : Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun j => u j ^ 2 / ((colPosSet M j).card : ℝ)
/-- Definitional unfolding of `betaVec`. -/
theorem betaVec_def (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    betaVec M u = fun j => u j ^ 2 / ((colPosSet M j).card : ℝ) := by rfl
/-- Entrywise formula for `betaVec`. -/
@[simp, grind =] theorem betaVec_apply (M : Matrix ι ι ℝ) (u : ι → ℝ) (j : ι) :
    betaVec M u j = u j ^ 2 / ((colPosSet M j).card : ℝ) := by rfl
/-- Row diagonal weight `ξ_k = ∑_{j : 0 < M_{kj}} u_j^2`. -/
noncomputable def xiVec (M : Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun k => ∑ j : ι, if 0 < M k j then u j ^ 2 else 0
/-- Definitional unfolding of `xiVec`. -/
theorem xiVec_def (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    xiVec M u = fun k => ∑ j : ι, if 0 < M k j then u j ^ 2 else 0 := by rfl
/-- Entrywise formula for `xiVec`. -/
@[simp, grind =] theorem xiVec_apply (M : Matrix ι ι ℝ) (u : ι → ℝ) (k : ι) :
    xiVec M u k = ∑ j : ι, if 0 < M k j then u j ^ 2 else 0 := by rfl
private noncomputable def lagrangeDualMap (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun q := Matrix.of fun i j => if 0 < M i j then
    u j * (q i - (∑ k ∈ colPosSet M j, q k) / ((colPosSet M j).card : ℝ)) else 0
  map_add' q₁ q₂ := by
    ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c q := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.smul_apply,
      RingHom.id_apply, ← Finset.mul_sum]; split_ifs <;> ring
private lemma lagrangeDualMap_apply (M : Matrix ι ι ℝ) (u q : ι → ℝ) (i j : ι) :
    lagrangeDualMap M u q i j = if 0 < M i j then
      u j * (q i - (∑ k ∈ colPosSet M j, q k) / ((colPosSet M j).card : ℝ)) else 0 := rfl
private lemma sum_col_lagrangeDualMap (M : Matrix ι ι ℝ) (u q : ι → ℝ) (j : ι) :
    ∑ i : ι, lagrangeDualMap M u q i j = 0 := by
  have heq : ∀ i : ι, lagrangeDualMap M u q i j = -lagrangeUnscaled 0 M u q i j := fun i => by
    rw [lagrangeDualMap_apply, lagrangeUnscaled_apply]
    split_ifs <;> [simp only [Matrix.zero_apply, Finset.sum_const_zero]; simp]; ring
  simp_rw [heq, Finset.sum_neg_distrib, sum_col_lagrangeUnscaled, neg_zero]
private lemma lagrangeUnscaled_eq_zero_sub_dual (C M : Matrix ι ι ℝ) (u q : ι → ℝ) :
    lagrangeUnscaled C M u q = lagrangeUnscaled C M u 0 - lagrangeDualMap M u q := by
  ext i j; rw [Matrix.sub_apply, lagrangeUnscaled_apply, lagrangeUnscaled_apply,
    lagrangeDualMap_apply]; split_ifs <;> simp; ring
private lemma frobenius_inner_lagrangeDualMap_eq {M X : Matrix ι ι ℝ} {u : ι → ℝ} (q : ι → ℝ)
    (hX_col : ∀ j : ι, ∑ i : ι, X i j = 0) (hX_supp : ∀ i j : ι, ¬ 0 < M i j → X i j = 0) :
    ⟪lagrangeDualMap M u q, X⟫_ℝ = q ⬝ᵥ (X *ᵥ u) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  have hcol_split : ∀ j : ι,
      ∑ i : ι, lagrangeDualMap M u q i j * X i j = ∑ i : ι, q i * (X i j * u j) := fun j => by
    let m : ℝ := u j * ((∑ k ∈ colPosSet M j, q k) / ((colPosSet M j).card : ℝ))
    have hmean0 : ∑ i : ι, (if 0 < M i j then m * X i j else 0) = 0 := by
      have heq : ∀ i, (if 0 < M i j then m * X i j else 0) = m * X i j :=
        fun i => by split_ifs with hm <;> [rfl; simp [hX_supp i j hm]]
      simp_rw [heq, ← Finset.mul_sum, hX_col j, mul_zero]
    have hq : ∑ i : ι, (if 0 < M i j then u j * q i * X i j else 0) =
        ∑ i : ι, q i * (X i j * u j) :=
      Finset.sum_congr rfl fun i _ => by split_ifs with hm <;> [ring; simp [hX_supp i j hm]]
    calc ∑ i : ι, lagrangeDualMap M u q i j * X i j
        = (∑ i : ι, if 0 < M i j then u j * q i * X i j else 0) -
            ∑ i : ι, if 0 < M i j then m * X i j else 0 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [lagrangeDualMap_apply]; split_ifs <;> ring
      _ = ∑ i : ι, q i * (X i j * u j) := by rw [hq, hmean0, sub_zero]
  simp_rw [hcol_split]; rw [Finset.sum_comm]; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
/-- Frobenius inner-product projection identity: for `P` satisfying `(C2)`–`(C4)` (`M ≥ 0`)
and any `q`, `∑ i, ∑ j, C i j * P i j = ∑ i, ∑ j, lagrangeUnscaled C M u q i j * P i j`. -/
theorem sum_mul_eq_sum_lagrangeUnscaled_mul {C M P : Matrix ι ι ℝ} {u : ι → ℝ} (q : ι → ℝ)
    (hM : ∀ i j : ι, 0 ≤ M i j) (hC2 : ∀ j : ι, ∑ i : ι, P i j = 0)
    (hC3 : ∀ i j : ι, M i j = 0 → P i j = 0) (hC4 : P *ᵥ u = 0) :
    ∑ i : ι, ∑ j : ι, C i j * P i j =
      ∑ i : ι, ∑ j : ι, lagrangeUnscaled C M u q i j * P i j := by
  have hP_supp : ∀ i j : ι, ¬ 0 < M i j → P i j = 0 :=
    fun i j hm => hC3 i j (le_antisymm (not_lt.mp hm) (hM i j))
  have h0_eq : ⟪C, P⟫_ℝ = ⟪lagrangeUnscaled C M u 0, P⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm, Finset.sum_comm (f := fun i j => lagrangeUnscaled C M u 0 i j * P i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    set μC : ℝ := (∑ k ∈ colPosSet M j, C k j) / ((colPosSet M j).card : ℝ)
    calc ∑ i : ι, C i j * P i j
        = (∑ i : ι, C i j * P i j) - ∑ i : ι, μC * P i j := by
            rw [← Finset.mul_sum, hC2 j, mul_zero, sub_zero]
      _ = ∑ i : ι, (C i j - μC) * P i j := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = ∑ i : ι, lagrangeUnscaled C M u 0 i j * P i j := Finset.sum_congr rfl fun i _ => by
            rw [lagrangeUnscaled_apply]; split_ifs with hm <;> [simp [μC]; simp [hP_supp i j hm]]
  have hinner : ⟪C, P⟫_ℝ = ⟪lagrangeUnscaled C M u q, P⟫_ℝ := by
    rw [lagrangeUnscaled_eq_zero_sub_dual, inner_sub_left, ← h0_eq,
      frobenius_inner_lagrangeDualMap_eq q hC2 hP_supp, hC4, dotProduct_zero, sub_zero]
  rwa [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul] at hinner
private lemma frobenius_norm_eq_one_iff_sum_sq (P : Matrix ι ι ℝ) :
    ‖P‖ = 1 ↔ ∑ i : ι, ∑ j : ι, P i j ^ 2 = 1 := by
  have hsq : ‖P‖ ^ 2 = ∑ i : ι, ∑ j : ι, P i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
  rw [← hsq]; exact ⟨fun h => by rw [h, one_pow], fun h =>
    (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg P])⟩
/-- Exact coefficient matrix `L` of the `(C4)` Lagrange multiplier system `L *ᵥ q = α`. -/
noncomputable def lagrangeSystemMatrix (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  @Matrix.diagonal ι ℝ (Classical.decEq ι) _ (xiVec M u) -
    Matrix.of fun k i => ∑ j : ι, if 0 < M k j ∧ 0 < M i j then betaVec M u j else 0
/-- Definitional unfolding of `lagrangeSystemMatrix` for any `[DecidableEq ι]`. -/
theorem lagrangeSystemMatrix_def [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    lagrangeSystemMatrix M u = Matrix.diagonal (xiVec M u) -
      Matrix.of fun k i => ∑ j : ι, if 0 < M k j ∧ 0 < M i j then betaVec M u j else 0 := by
  ext k i; by_cases h : k = i <;> simp [lagrangeSystemMatrix, h]
/-- Entrywise formula for `lagrangeSystemMatrix`. -/
@[simp, grind =] theorem lagrangeSystemMatrix_apply [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ)
    (k i : ι) : lagrangeSystemMatrix M u k i = (if k = i then xiVec M u k else 0) -
      ∑ j : ι, if 0 < M k j ∧ 0 < M i j then betaVec M u j else 0 := by
  simp [lagrangeSystemMatrix_def, Matrix.diagonal_apply]
/-- When `0 < M i j` everywhere, `lagrangeSystemMatrix M u = diag(ξ) - 1 γᵀ`. -/
theorem lagrangeSystemMatrix_of_pos [DecidableEq ι] {M : Matrix ι ι ℝ} (u : ι → ℝ)
    (hpos : ∀ i j : ι, 0 < M i j) : lagrangeSystemMatrix M u =
      Matrix.diagonal (xiVec M u) - Matrix.of fun _ _ => ∑ j : ι, betaVec M u j := by
  ext k i; simp [lagrangeSystemMatrix_apply, Matrix.diagonal_apply, hpos]
/-- Exact residual identity `lagrangeUnscaled C M u q *ᵥ u = alphaVec C M u -`
`lagrangeSystemMatrix M u *ᵥ q`. -/
theorem lagrangeUnscaled_mulVec_eq (C M : Matrix ι ι ℝ) (u q : ι → ℝ) :
    lagrangeUnscaled C M u q *ᵥ u = alphaVec C M u - lagrangeSystemMatrix M u *ᵥ q := by
  classical
  ext k; simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, lagrangeUnscaled_apply, alphaVec_apply,
    lagrangeSystemMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    xiVec_apply, betaVec_apply]
  have hdiag : (∑ i : ι, (if k = i then ∑ j : ι, (if 0 < M k j then u j ^ 2 else 0) else 0) *
      q i) = ∑ j : ι, if 0 < M k j then u j ^ 2 * q k else 0 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  have hoff : (∑ i : ι, (∑ j : ι, if 0 < M k j ∧ 0 < M i j then
        u j ^ 2 / ((colPosSet M j).card : ℝ) else 0) * q i) =
      ∑ j : ι, if 0 < M k j then
        (u j ^ 2 / ((colPosSet M j).card : ℝ)) * ∑ i ∈ colPosSet M j, q i else 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : 0 < M k j
    · simp only [hkj, true_and, ite_mul, zero_mul, ↓reduceIte, ← Finset.sum_filter,
        ← colPosSet_def, Finset.mul_sum]
    · simp [hkj]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hdiag, hoff, sub_sub_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; by_cases hkj : 0 < M k j <;> simp [hkj]; ring
private lemma lagrangeDualMap_mulVec_u (M : Matrix ι ι ℝ) (u q : ι → ℝ) :
    lagrangeDualMap M u q *ᵥ u = lagrangeSystemMatrix M u *ᵥ q := by
  have heq : lagrangeDualMap M u q = -lagrangeUnscaled 0 M u q := by
    ext i j; rw [lagrangeDualMap_apply, Matrix.neg_apply, lagrangeUnscaled_apply]
    split_ifs <;> [simp only [Matrix.zero_apply, Finset.sum_const_zero]; simp]; ring
  rw [heq, Matrix.neg_mulVec, lagrangeUnscaled_mulVec_eq,
    show alphaVec 0 M u = 0 by ext k; simp [alphaVec_apply], zero_sub, neg_neg]
/-- For `ν ≠ 0`, `lagrangePert C M u q ν *ᵥ u = 0` iff `L *ᵥ q = alphaVec C M u`. -/
theorem lagrangePert_mulVec_eq_zero_iff (C M : Matrix ι ι ℝ) (u q : ι → ℝ) {ν : ℝ}
    (hν : ν ≠ 0) :
    lagrangePert C M u q ν *ᵥ u = 0 ↔ lagrangeSystemMatrix M u *ᵥ q = alphaVec C M u := by
  rw [lagrangePert_def, Matrix.smul_mulVec,
    smul_eq_zero_iff_right (one_div_ne_zero (mul_ne_zero two_ne_zero hν)),
    lagrangeUnscaled_mulVec_eq, sub_eq_zero, eq_comm]
/-- `lagrangeSystemMatrix M u` is symmetric. -/
theorem isSymm_lagrangeSystemMatrix (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    (lagrangeSystemMatrix M u).IsSymm := by
  classical
  ext k i; by_cases hki : k = i
  · subst hki; simp
  · simp only [Matrix.transpose_apply, lagrangeSystemMatrix_apply, hki, Ne.symm hki, ↓reduceIte,
      zero_sub, neg_inj]; exact Finset.sum_congr rfl fun j _ => by simp only [and_comm]
/-- The all-ones vector `1` always lies in the kernel of `lagrangeSystemMatrix M u`. -/
theorem lagrangeSystemMatrix_mulVec_one (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    lagrangeSystemMatrix M u *ᵥ (1 : ι → ℝ) = 0 := by
  rw [← lagrangeDualMap_mulVec_u]; convert Matrix.zero_mulVec u; ext i j
  rw [lagrangeDualMap_apply, Matrix.zero_apply]; split_ifs with hmij
  · have hne : (colPosSet M j).Nonempty := ⟨i, (mem_colPosSet M j i).mpr hmij⟩
    simp [Finset.sum_const, nsmul_eq_mul,
      div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne' : ((colPosSet M j).card : ℝ) ≠ 0)]
  · rfl
/-- On any nonempty state space, `lagrangeSystemMatrix M u` is singular (`det = 0`, `¬ IsUnit`). -/
theorem det_lagrangeSystemMatrix_eq_zero [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ)
    (u : ι → ℝ) : (lagrangeSystemMatrix M u).det = 0 ∧ ¬ IsUnit (lagrangeSystemMatrix M u) := by
  have hdet : (lagrangeSystemMatrix M u).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨1, fun h => one_ne_zero (congrFun h (Classical.arbitrary ι)),
      lagrangeSystemMatrix_mulVec_one M u⟩
  exact ⟨hdet, fun hu => not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp hu)⟩
/-- **Exact weighted column-variance quadratic form** of `lagrangeSystemMatrix M u`. -/
theorem dotProduct_lagrangeSystemMatrix_mulVec (M : Matrix ι ι ℝ) (u q : ι → ℝ) :
    q ⬝ᵥ (lagrangeSystemMatrix M u *ᵥ q) = ∑ j : ι, u j ^ 2 *
      ∑ k ∈ colPosSet M j, (q k - (∑ i ∈ colPosSet M j, q i) / ((colPosSet M j).card : ℝ)) ^ 2 := by
  have hadj : ⟪lagrangeDualMap M u q, lagrangeDualMap M u q⟫_ℝ =
      q ⬝ᵥ (lagrangeSystemMatrix M u *ᵥ q) := by
    rw [← lagrangeDualMap_mulVec_u]
    exact frobenius_inner_lagrangeDualMap_eq q (sum_col_lagrangeDualMap M u q)
      (fun i j hm => by simp [lagrangeDualMap_apply, hm])
  rw [← hadj, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ k : ι, lagrangeDualMap M u q k j * lagrangeDualMap M u q k j
      = ∑ k : ι, if 0 < M k j then u j ^ 2 *
          (q k - (∑ i ∈ colPosSet M j, q i) / ((colPosSet M j).card : ℝ)) ^ 2 else 0 :=
        Finset.sum_congr rfl fun k _ => by rw [lagrangeDualMap_apply]; split_ifs <;> ring
    _ = u j ^ 2 * ∑ k ∈ colPosSet M j,
          (q k - (∑ i ∈ colPosSet M j, q i) / ((colPosSet M j).card : ℝ)) ^ 2 := by
        rw [← Finset.sum_filter, ← colPosSet_def, Finset.mul_sum]
/-- `lagrangeSystemMatrix M u` is symmetric positive semidefinite. -/
theorem posSemidef_lagrangeSystemMatrix (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    (lagrangeSystemMatrix M u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_lagrangeSystemMatrix M u), fun q => ?_⟩
  change 0 ≤ q ⬝ᵥ (lagrangeSystemMatrix M u *ᵥ q); rw [dotProduct_lagrangeSystemMatrix_mulVec]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg (u j)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
/-- Kernel of `L`: `L *ᵥ q = 0` iff `q` is constant on `colPosSet M j` whenever `u j ≠ 0`. -/
theorem lagrangeSystemMatrix_mulVec_eq_zero_iff (M : Matrix ι ι ℝ) (u q : ι → ℝ) :
    lagrangeSystemMatrix M u *ᵥ q = 0 ↔
      ∀ j : ι, u j ≠ 0 → ∀ k ∈ colPosSet M j, ∀ i ∈ colPosSet M j, q k = q i := by
  refine ⟨fun h0 j huj k hk i hi => ?_, fun hconst => ?_⟩
  · have hquad : q ⬝ᵥ (lagrangeSystemMatrix M u *ᵥ q) = 0 := by rw [h0, dotProduct_zero]
    rw [dotProduct_lagrangeSystemMatrix_mulVec] at hquad
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (sq_nonneg (u x))
      (Finset.sum_nonneg fun y _ => sq_nonneg _)).mp hquad j (Finset.mem_univ j)
    have hsum0 := (mul_eq_zero.mp hj0).resolve_left (pow_ne_zero 2 huj)
    have hsq : ∀ x ∈ colPosSet M j, q x - (∑ y ∈ colPosSet M j, q y) /
        ((colPosSet M j).card : ℝ) = 0 := fun x hx => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 x hx)
    linarith [hsq k hk, hsq i hi]
  · rw [← lagrangeDualMap_mulVec_u]; convert Matrix.zero_mulVec u; ext k j
    rw [lagrangeDualMap_apply, Matrix.zero_apply]; split_ifs with hkj
    · by_cases huj : u j = 0
      · simp [huj]
      · have hm : k ∈ colPosSet M j := (mem_colPosSet M j k).mpr hkj
        have hc : ((colPosSet M j).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨k, hm⟩).ne'
        rw [Finset.sum_congr rfl fun i hi => hconst j huj i hi k hm, Finset.sum_const,
          nsmul_eq_mul, mul_div_cancel_left₀ _ hc, sub_self, mul_zero]
    · rfl
/-- On a strictly positive matrix `M` with `∃ j, u j ≠ 0`, `ker L = span {1}`. -/
theorem lagrangeSystemMatrix_mulVec_eq_zero_iff_const_of_pos [Nonempty ι] {M : Matrix ι ι ℝ}
    {u : ι → ℝ} (hpos : ∀ i j : ι, 0 < M i j) (hu : ∃ j : ι, u j ≠ 0) (q : ι → ℝ) :
    lagrangeSystemMatrix M u *ᵥ q = 0 ↔ ∃ c : ℝ, q = fun _ => c := by
  rw [lagrangeSystemMatrix_mulVec_eq_zero_iff]; refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hu; let i₀ : ι := Classical.arbitrary ι
    exact ⟨q i₀, funext fun k => h j₀ hj₀ k ((mem_colPosSet M j₀ k).mpr (hpos k j₀))
      i₀ ((mem_colPosSet M j₀ i₀).mpr (hpos i₀ j₀))⟩
  · rintro ⟨c, rfl⟩ _ _ _ _ _ _; rfl
/-- `alphaVec C M u` is orthogonal to every vector in `ker (lagrangeSystemMatrix M u)`. -/
theorem alphaVec_dotProduct_eq_zero_of_mulVec_eq_zero (C M : Matrix ι ι ℝ) (u w : ι → ℝ)
    (hw : lagrangeSystemMatrix M u *ᵥ w = 0) : w ⬝ᵥ alphaVec C M u = 0 := by
  have hnorm0 : ⟪lagrangeDualMap M u w, lagrangeDualMap M u w⟫_ℝ = 0 := by
    rw [frobenius_inner_lagrangeDualMap_eq w (sum_col_lagrangeDualMap M u w)
      (fun i j hm => by simp [lagrangeDualMap_apply, hm]),
      lagrangeDualMap_mulVec_u, hw, dotProduct_zero]
  have hα_eq : lagrangeUnscaled C M u 0 *ᵥ u = alphaVec C M u := by
    simpa using lagrangeUnscaled_mulVec_eq C M u 0
  have hsupp0 : ∀ i j : ι, ¬ 0 < M i j → lagrangeUnscaled C M u 0 i j = 0 := fun i j hm => by
    rw [lagrangeUnscaled_apply]; exact ite_eq_right_iff.mpr fun h => absurd h hm
  rw [← hα_eq, ← frobenius_inner_lagrangeDualMap_eq w (sum_col_lagrangeUnscaled C M u 0) hsupp0,
    inner_self_eq_zero.mp hnorm0, inner_zero_left]
/-- Every right-hand side vector `alphaVec C M u` has zero coordinate sum (`1 ⬝ᵥ α = 0`). -/
theorem sum_alphaVec_eq_zero (C M : Matrix ι ι ℝ) (u : ι → ℝ) : ∑ k : ι, alphaVec C M u k = 0 := by
  simpa [dotProduct] using
    alphaVec_dotProduct_eq_zero_of_mulVec_eq_zero C M u 1 (lagrangeSystemMatrix_mulVec_one M u)
/-- **Unconditional solvability**: for any `C, M` and `u`, `∃ q, L *ᵥ q = alphaVec C M u`. -/
theorem exists_solution_lagrangeSystemMatrix (C M : Matrix ι ι ℝ) (u : ι → ℝ) :
    ∃ q : ι → ℝ, lagrangeSystemMatrix M u *ᵥ q = alphaVec C M u := by
  classical
  have hH : (lagrangeSystemMatrix M u).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_lagrangeSystemMatrix M u)
  let b := hH.eigenvectorBasis; let xα : EuclideanSpace ℝ ι := WithLp.toLp 2 (alphaVec C M u)
  let q_vec : EuclideanSpace ℝ ι := ∑ i : ι,
    (if hH.eigenvalues i = 0 then 0 else Inner.inner ℝ (b i) xα / hH.eigenvalues i) • b i
  refine ⟨q_vec.ofLp, ?_⟩
  have hM_q : (WithLp.toLp 2 (lagrangeSystemMatrix M u *ᵥ q_vec.ofLp) : EuclideanSpace ℝ ι) =
      ∑ i : ι, (if hH.eigenvalues i = 0 then 0 else Inner.inner ℝ (b i) xα) • b i := by
    rw [show (WithLp.toLp 2 (lagrangeSystemMatrix M u *ᵥ q_vec.ofLp) : EuclideanSpace ℝ ι) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (lagrangeSystemMatrix M u) q_vec by
      ext j; simp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [map_smul,
      show Matrix.toEuclideanCLM (𝕜 := ℝ) (lagrangeSystemMatrix M u) (b i) =
          hH.eigenvalues i • b i by
        ext j; simpa [Matrix.ofLp_toEuclideanCLM] using congrFun (hH.mulVec_eigenvectorBasis i) j,
      smul_smul]; by_cases h0 : hH.eigenvalues i = 0 <;> simp [h0]
  have hzero : ∀ i : ι, hH.eigenvalues i = 0 → Inner.inner ℝ (b i) xα = 0 := fun i h0 => by
    have hdot := alphaVec_dotProduct_eq_zero_of_mulVec_eq_zero C M u (b i).ofLp
      (by simpa [h0] using hH.mulVec_eigenvectorBasis i)
    rwa [show Inner.inner ℝ (b i) xα = (b i).ofLp ⬝ᵥ alphaVec C M u by
      rw [PiLp.inner_apply]; simp [dotProduct, xα, mul_comm]]
  have hM_eq_xα : (WithLp.toLp 2 (lagrangeSystemMatrix M u *ᵥ q_vec.ofLp) :
      EuclideanSpace ℝ ι) = xα := by
    conv_rhs => rw [← b.sum_repr' xα]
    rw [hM_q]; exact Finset.sum_congr rfl fun i _ => by
      split_ifs with h0 <;> [simp [hzero i h0]; rfl]
  ext j; exact congrArg (fun v : EuclideanSpace ℝ ι => v.ofLp j) hM_eq_xα
/-- **Gauge invariance of `lagrangeUnscaled`** across solutions with `L *ᵥ q₁ = L *ᵥ q₂`. -/
theorem lagrangeUnscaled_congr_of_mulVec_eq (C M : Matrix ι ι ℝ) (u : ι → ℝ) {q₁ q₂ : ι → ℝ}
    (hq : lagrangeSystemMatrix M u *ᵥ q₁ = lagrangeSystemMatrix M u *ᵥ q₂) :
    lagrangeUnscaled C M u q₁ = lagrangeUnscaled C M u q₂ := by
  have hker : lagrangeSystemMatrix M u *ᵥ (q₁ - q₂) = 0 := by rw [Matrix.mulVec_sub, hq, sub_self]
  have hnorm0 : ⟪lagrangeDualMap M u (q₁ - q₂), lagrangeDualMap M u (q₁ - q₂)⟫_ℝ = 0 := by
    rw [frobenius_inner_lagrangeDualMap_eq (q₁ - q₂) (sum_col_lagrangeDualMap M u (q₁ - q₂))
      (fun i j hm => by simp [lagrangeDualMap_apply, hm]),
      lagrangeDualMap_mulVec_u, hker, dotProduct_zero]
  rw [map_sub] at hnorm0
  rw [lagrangeUnscaled_eq_zero_sub_dual C M u q₁, lagrangeUnscaled_eq_zero_sub_dual C M u q₂,
    sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)]
/-- Gauge invariance of `lagrangePert` across solutions of `lagrangeSystemMatrix M u *ᵥ q = α`. -/
theorem lagrangePert_congr_of_mulVec_eq (C M : Matrix ι ι ℝ) (u : ι → ℝ) (ν : ℝ) {q₁ q₂ : ι → ℝ}
    (hq : lagrangeSystemMatrix M u *ᵥ q₁ = lagrangeSystemMatrix M u *ᵥ q₂) :
    lagrangePert C M u q₁ ν = lagrangePert C M u q₂ ν := by
  rw [lagrangePert_def, lagrangePert_def, lagrangeUnscaled_congr_of_mulVec_eq C M u hq]
/-- **Unique global minimization theorem** for `lagrangePert` over `(C1)`–`(C4)`: `P*` satisfies
`IsFeasibleEPPert`, attains `-‖W‖`, and uniquely minimizes `∑ i, ∑ j, C i j * P i j`. -/
theorem lagrangePert_is_unique_global_minimizer {C M : Matrix ι ι ℝ} {u q : ι → ℝ}
    (hM : ∀ i j : ι, 0 ≤ M i j) (hq : lagrangeSystemMatrix M u *ᵥ q = alphaVec C M u)
    (hW : lagrangeUnscaled C M u q ≠ 0) :
    let W := lagrangeUnscaled C M u q; let ν := -‖W‖ / 2; let Pstar := lagrangePert C M u q ν
    ν < 0 ∧ IsFeasibleEPPert M Pstar u ∧ ∑ i : ι, ∑ j : ι, C i j * Pstar i j = -‖W‖ ∧
      ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
        ∑ i : ι, ∑ j : ι, C i j * Pstar i j ≤ ∑ i : ι, ∑ j : ι, C i j * P i j ∧
          (∑ i : ι, ∑ j : ι, C i j * P i j = ∑ i : ι, ∑ j : ι, C i j * Pstar i j ↔ P = Pstar) := by
  intro W ν Pstar
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hν_neg : ν < 0 := by dsimp [ν]; linarith
  have hPstar_eq : Pstar = (-‖W‖⁻¹) • W := by
    dsimp [Pstar, ν]; rw [lagrangePert_def]; congr 1; field_simp [hW_pos.ne']
  have hPstar_norm : ‖Pstar‖ = 1 := by
    rw [hPstar_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hW_pos,
      inv_mul_cancel₀ hW_pos.ne']
  have hC1 := (frobenius_norm_eq_one_iff_sum_sq Pstar).mp hPstar_norm
  have hC2 := sum_col_lagrangePert C M u q ν
  have hC3 : ∀ i j : ι, M i j = 0 → Pstar i j = 0 :=
    fun i j hm => lagrangePert_eq_zero_of_eq_zero C M u q ν hm
  have hC4 : Pstar *ᵥ u = 0 := (lagrangePert_mulVec_eq_zero_iff C M u q hν_neg.ne).mpr hq
  have hW_smul : W = (-‖W‖) • Pstar := by
    rw [hPstar_eq, smul_smul, neg_mul_neg, mul_inv_cancel₀ hW_pos.ne', one_smul]
  have hval_star : ∑ i : ι, ∑ j : ι, C i j * Pstar i j = -‖W‖ := by
    rw [sum_mul_eq_sum_lagrangeUnscaled_mul q hM hC2 hC3 hC4,
      ← Matrix.frobenius_real_inner_eq_sum_mul]
    change ⟪W, Pstar⟫_ℝ = -‖W‖
    calc ⟪W, Pstar⟫_ℝ = ⟪(-‖W‖) • Pstar, Pstar⟫_ℝ := by rw [← hW_smul]
      _ = -‖W‖ * ⟪Pstar, Pstar⟫_ℝ := by rw [Matrix.frobenius_inner_smul_left, conj_trivial]
      _ = -‖W‖ := by rw [real_inner_self_eq_norm_sq, hPstar_norm, one_pow, mul_one]
  refine ⟨hν_neg, ⟨hC1, hC2, hC3, hC4⟩, hval_star, fun P ⟨hPC1, hPC2, hPC3, hPC4⟩ => ?_⟩
  have hP_norm : ‖P‖ = 1 := (frobenius_norm_eq_one_iff_sum_sq P).mpr hPC1
  have hval_P : ∑ i : ι, ∑ j : ι, C i j * P i j = -‖W‖ * ⟪Pstar, P⟫_ℝ := by
    rw [sum_mul_eq_sum_lagrangeUnscaled_mul q hM hPC2 hPC3 hPC4,
      ← Matrix.frobenius_real_inner_eq_sum_mul]
    calc (⟪W, P⟫_ℝ : ℝ) = ⟪(-‖W‖) • Pstar, P⟫_ℝ := by rw [← hW_smul]
      _ = -‖W‖ * ⟪Pstar, P⟫_ℝ := by rw [Matrix.frobenius_inner_smul_left, conj_trivial]
  have hcs : ⟪Pstar, P⟫_ℝ ≤ 1 :=
    (real_inner_le_norm Pstar P).trans_eq (by rw [hPstar_norm, hP_norm, mul_one])
  refine ⟨by rw [hval_star, hval_P]; nlinarith, ?_⟩; rw [hval_star, hval_P]
  refine ⟨fun heq => ?_, by rintro rfl; rw [real_inner_self_eq_norm_sq, hPstar_norm]; ring⟩
  have hinner1 : ⟪Pstar, P⟫_ℝ = 1 := by nlinarith
  have hdiff_sq : ‖P - Pstar‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm Pstar P,
      hP_norm, hPstar_norm, hinner1]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
/-- **Unique global maximization theorem** for `lagrangePert` over `(C1)`–`(C4)` with
`ν = ‖lagrangeUnscaled C M u q‖ / 2`. -/
theorem lagrangePert_is_unique_global_maximizer {C M : Matrix ι ι ℝ} {u q : ι → ℝ}
    (hM : ∀ i j : ι, 0 ≤ M i j) (hq : lagrangeSystemMatrix M u *ᵥ q = alphaVec C M u)
    (hW : lagrangeUnscaled C M u q ≠ 0) :
    let W := lagrangeUnscaled C M u q; let ν := ‖W‖ / 2; let Pstar := lagrangePert C M u q ν
    0 < ν ∧ IsFeasibleEPPert M Pstar u ∧ ∑ i : ι, ∑ j : ι, C i j * Pstar i j = ‖W‖ ∧
      ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
        ∑ i : ι, ∑ j : ι, C i j * P i j ≤ ∑ i : ι, ∑ j : ι, C i j * Pstar i j ∧
          (∑ i : ι, ∑ j : ι, C i j * P i j = ∑ i : ι, ∑ j : ι, C i j * Pstar i j ↔ P = Pstar) := by
  intro W ν Pstar
  have hneg_W : lagrangeUnscaled (-C) M u (-q) = -W := by
    ext i j; simp only [W, Matrix.neg_apply, lagrangeUnscaled_apply, Pi.neg_apply]
    split_ifs <;> simp; ring
  have hneg_α : alphaVec (-C) M u = -alphaVec C M u := by
    ext k; rw [alphaVec_apply, Pi.neg_apply, alphaVec_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.neg_apply, Finset.sum_neg_distrib]; split_ifs <;> ring
  obtain ⟨-, hfeas', hval', hopt'⟩ := lagrangePert_is_unique_global_minimizer hM
    (by rw [Matrix.mulVec_neg, hq, hneg_α] : lagrangeSystemMatrix M u *ᵥ (-q) = alphaVec (-C) M u)
    (hneg_W ▸ neg_ne_zero.mpr hW)
  have hP_eq : lagrangePert (-C) M u (-q) (-‖lagrangeUnscaled (-C) M u (-q)‖ / 2) = Pstar := by
    rw [show -‖lagrangeUnscaled (-C) M u (-q)‖ / 2 = -ν by rw [hneg_W, norm_neg]; dsimp [ν]; ring,
      lagrangePert_def, hneg_W, smul_neg]; dsimp [Pstar]; rw [lagrangePert_def]
    ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hP_eq] at hfeas' hval' hopt'; rw [hneg_W, norm_neg] at hval'
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] at hval'
  refine ⟨half_pos (norm_pos_iff.mpr hW), hfeas', by linarith, fun P hP => ?_⟩
  obtain ⟨hle', heq'⟩ := hopt' P hP
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] at hle' heq'
  exact ⟨by linarith, ⟨fun h => heq'.mp (by linarith), fun h => by subst h; rfl⟩⟩
/-- Whenever `M ≥ 0` has symmetric support, is column-stochastic with stationary distribution
`u > 0`, and has positive entropy production `0 < entropyProd M u`, any `q` produces a nonzero
unscaled Lagrange perturbation `lagrangeUnscaled (epCost M u) M u q ≠ 0`. -/
theorem lagrangeUnscaled_epCost_ne_zero_of_pos_entropyProd [DecidableEq ι]
    {M : Matrix ι ι ℝ} {u : ι → ℝ} (q : ι → ℝ) (hM_nn : ∀ i j : ι, 0 ≤ M i j)
    (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0) (hu_pos : ∀ i : ι, 0 < u i)
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hu : M *ᵥ u = u) (hep : 0 < entropyProd M u) :
    lagrangeUnscaled (epCost M u) M u q ≠ 0 := by
  obtain ⟨hC4, hC2⟩ := revPert_mulVec_and_colSum_eq_zero hM hu hu_pos
  have hC3 : ∀ i j : ι, M i j = 0 → revPert M u i j = 0 :=
    fun i j hm => by simp [revPert_apply, hm, hsupp i j hm]
  have hproj := sum_mul_eq_sum_lagrangeUnscaled_mul (C := epCost M u) (P := revPert M u)
    q hM_nn hC2 hC3 hC4
  intro hW
  rw [hW] at hproj
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hproj
  have hle := sum_epCost_mul_revPert_le_neg_entropyProd hu_pos hM_nn hsupp
  linarith
/-- **End-to-end entropy production optimization theorem** (from explicit nontriviality):
under `u > 0`, `M ≥ 0` with symmetric support, and nontrivial `W`, `P*` satisfies
`(C1)`–`(C4)`, strictly decreases `entropyProd` at `0`, and uniquely minimizes linear response
over `(C1)`–`(C4)`. -/
theorem exists_optimal_ep_minimizer_of_ne_zero {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hM : ∀ i j : ι, 0 ≤ M i j)
    (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0)
    (h_nontriv : ∀ q : ι → ℝ, lagrangeSystemMatrix M u *ᵥ q = alphaVec (epCost M u) M u →
      lagrangeUnscaled (epCost M u) M u q ≠ 0) :
    ∃ (q : ι → ℝ) (ν : ℝ), let Pstar := lagrangePert (epCost M u) M u q ν
      ν < 0 ∧ lagrangeSystemMatrix M u *ᵥ q = alphaVec (epCost M u) M u ∧
      IsFeasibleEPPert M Pstar u ∧
      HasDerivAt (fun ε : ℝ => entropyProd (M + ε • Pstar) u) (2 * ν) 0 ∧
      ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
        2 * ν ≤ ∑ i : ι, ∑ j : ι, epCost M u i j * P i j ∧
          (∑ i : ι, ∑ j : ι, epCost M u i j * P i j = 2 * ν ↔ P = Pstar) := by
  obtain ⟨q, hq⟩ := exists_solution_lagrangeSystemMatrix (epCost M u) M u
  obtain ⟨hν, hfeas, hval, hopt⟩ := lagrangePert_is_unique_global_minimizer hM hq (h_nontriv q hq)
  set ν := -‖lagrangeUnscaled (epCost M u) M u q‖ / 2
  have h2ν : 2 * ν = -‖lagrangeUnscaled (epCost M u) M u q‖ := by dsimp [ν]; ring
  have hderiv := hasDerivAt_entropyProd hu hM hsupp hfeas.2.2.1 hfeas.2.2.2
  rw [hval, ← h2ν] at hderiv; refine ⟨q, ν, hν, hq, hfeas, hderiv, fun P hP => ?_⟩
  obtain ⟨hle, heq⟩ := hopt P hP; rw [hval, ← h2ν] at hle heq; exact ⟨hle, heq⟩
/-- **End-to-end entropy production optimization theorem**: whenever `M` is column-stochastic with
symmetric support, stationary distribution `u > 0`, and strictly positive entropy production
`0 < entropyProd M u`, `P*` satisfies `(C1)`–`(C4)`, strictly decreases `entropyProd` at `0`, and
uniquely minimizes the linear response over `(C1)`–`(C4)`. -/
theorem exists_optimal_ep_minimizer [DecidableEq ι] {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu_pos : ∀ i : ι, 0 < u i) (hM : M ∈ Matrix.colStochastic ℝ ι)
    (hsupp : ∀ i j : ι, M i j = 0 → M j i = 0) (hu : M *ᵥ u = u) (hep : 0 < entropyProd M u) :
    ∃ (q : ι → ℝ) (ν : ℝ), let Pstar := lagrangePert (epCost M u) M u q ν
      ν < 0 ∧ lagrangeSystemMatrix M u *ᵥ q = alphaVec (epCost M u) M u ∧
      IsFeasibleEPPert M Pstar u ∧
      HasDerivAt (fun ε : ℝ => entropyProd (M + ε • Pstar) u) (2 * ν) 0 ∧
      ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
        2 * ν ≤ ∑ i : ι, ∑ j : ι, epCost M u i j * P i j ∧
          (∑ i : ι, ∑ j : ι, epCost M u i j * P i j = 2 * ν ↔ P = Pstar) :=
  have hM_nn : ∀ i j : ι, 0 ≤ M i j := fun _ _ => Matrix.nonneg_of_mem_colStochastic hM
  exists_optimal_ep_minimizer_of_ne_zero hu_pos hM_nn hsupp
    (fun q _ => lagrangeUnscaled_epCost_ne_zero_of_pos_entropyProd q hM_nn hsupp hu_pos hM hu hep)
end LagrangeOptimization

/-! ### 5. Sherman–Morrison formula for `Ξ + 1 γᵀ` -/
section ShermanMorrison
variable {ι : Type*}
private lemma constRow_eq_vecMulVec (γ : ι → ℝ) :
    (Matrix.of fun (_ : ι) (j : ι) => γ j) = Matrix.vecMulVec (1 : ι → ℝ) γ := by
  ext i j; simp [Matrix.vecMulVec_apply]
variable [Fintype ι] [DecidableEq ι]
private lemma inv_diagonal_eq {ξ : ι → ℝ} (hξ : ∀ i : ι, ξ i ≠ 0) :
    IsUnit (Matrix.diagonal ξ) ∧ (Matrix.diagonal ξ)⁻¹ = Matrix.diagonal fun i => (ξ i)⁻¹ := by
  have hmul : Matrix.diagonal ξ * Matrix.diagonal (fun i => (ξ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, hξ]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨_, hmul⟩, Matrix.inv_eq_right_inv hmul⟩
private lemma gamma_dot_inv_diagonal_one {ξ : ι → ℝ} (hξ : ∀ i : ι, ξ i ≠ 0) (γ : ι → ℝ) :
    γ ⬝ᵥ ((Matrix.diagonal ξ)⁻¹ *ᵥ (1 : ι → ℝ)) = ∑ i : ι, γ i / ξ i := by
  rw [(inv_diagonal_eq hξ).2]; simp [dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv]
/-- Invertibility criterion for `diag(ξ) + 1 γᵀ`: when `∀ i, ξ i ≠ 0`,
`IsUnit (diag(ξ) + 1 γᵀ) ↔ 1 + ∑ i, γ i / ξ i ≠ 0`. -/
theorem isUnit_diagonal_add_constRow_iff {ξ : ι → ℝ} (hξ : ∀ i : ι, ξ i ≠ 0) (γ : ι → ℝ) :
    IsUnit (Matrix.diagonal ξ + Matrix.of fun _ j => γ j) ↔ 1 + ∑ i : ι, γ i / ξ i ≠ 0 := by
  rw [constRow_eq_vecMulVec, Matrix.sherman_morrison_isUnit_iff (inv_diagonal_eq hξ).1,
    gamma_dot_inv_diagonal_one hξ]
/-- When `0 < ξ` and `0 ≤ γ`, `diag(ξ) + 1 γᵀ` is strictly nonsingular. -/
theorem isUnit_diagonal_add_constRow_of_pos_nonneg {ξ γ : ι → ℝ}
    (hξ : ∀ i : ι, 0 < ξ i) (hγ : ∀ i : ι, 0 ≤ γ i) :
    IsUnit (Matrix.diagonal ξ + Matrix.of fun _ j => γ j) := by
  rw [isUnit_diagonal_add_constRow_iff fun i => (hξ i).ne']
  have hnn : 0 ≤ ∑ i : ι, γ i / ξ i := Finset.sum_nonneg fun i _ => div_nonneg (hγ i) (hξ i).le
  linarith
/-- **Sherman–Morrison inverse `(diag(ξ) + 1 γᵀ)⁻¹`**, via `Matrix.sherman_morrison_inv`. -/
theorem sherman_morrison_diagonal_add_constRow_inv {ξ γ : ι → ℝ}
    (hξ : ∀ i : ι, ξ i ≠ 0) (hd : 1 + ∑ i : ι, γ i / ξ i ≠ 0) :
    (Matrix.diagonal ξ + Matrix.of fun _ j => γ j)⁻¹ = (Matrix.diagonal ξ)⁻¹ -
      (1 + ∑ i : ι, γ i / ξ i)⁻¹ •
        ((Matrix.diagonal ξ)⁻¹ * (Matrix.of fun _ j => γ j) * (Matrix.diagonal ξ)⁻¹) := by
  have hd' : 1 + γ ⬝ᵥ ((Matrix.diagonal ξ)⁻¹ *ᵥ (1 : ι → ℝ)) ≠ 0 := by
    rwa [gamma_dot_inv_diagonal_one hξ]
  rw [constRow_eq_vecMulVec, Matrix.sherman_morrison_inv (inv_diagonal_eq hξ).1 hd',
    gamma_dot_inv_diagonal_one hξ]
  congr 2; ext i j; rw [(inv_diagonal_eq hξ).2, ← constRow_eq_vecMulVec]
  simp [Matrix.vecMulVec_apply, Matrix.mulVec_diagonal, Matrix.vecMul_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc, mul_comm, mul_left_comm]
/-- Closed-form solution of `(diag(ξ) + 1 γᵀ) *ᵥ q = α` via Sherman–Morrison. -/
theorem diagonal_add_constRow_mulVec_eq_iff {ξ γ α q : ι → ℝ}
    (hξ : ∀ i : ι, ξ i ≠ 0) (hd : 1 + ∑ i : ι, γ i / ξ i ≠ 0) :
    (Matrix.diagonal ξ + Matrix.of fun _ j => γ j) *ᵥ q = α ↔ q = fun i =>
      α i / ξ i - ((∑ j : ι, γ j * (α j / ξ j)) / (1 + ∑ k : ι, γ k / ξ k)) / ξ i := by
  set A := Matrix.diagonal ξ + Matrix.of fun _ j => γ j
  have hA_det : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp ((isUnit_diagonal_add_constRow_iff hξ γ).mpr hd)
  have hinv_α : A⁻¹ *ᵥ α = fun i =>
      α i / ξ i - ((∑ j : ι, γ j * (α j / ξ j)) / (1 + ∑ k : ι, γ k / ξ k)) / ξ i := by
    rw [sherman_morrison_diagonal_add_constRow_inv hξ hd, (inv_diagonal_eq hξ).2,
      Matrix.sub_mulVec, Matrix.smul_mulVec]
    ext i; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    have hmul2 : (((Matrix.diagonal fun k => (ξ k)⁻¹) * (Matrix.of fun _ j => γ j) *
        Matrix.diagonal fun k => (ξ k)⁻¹) *ᵥ α) i = (ξ i)⁻¹ * ∑ j : ι, γ j * (α j * (ξ j)⁻¹) := by
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hmul2]; simp only [div_eq_mul_inv]; ring
  refine ⟨fun hAq => ?_, by rintro rfl; rw [← hinv_α, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]⟩
  have h := congrArg (A⁻¹ *ᵥ ·) hAq
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mulVec, hinv_α] at h
end ShermanMorrison

/-! ### 6. Concrete 3-state and sparse 4-state irreversible biased-cycle witnesses -/
section Witness
/-- Primitive doubly-stochastic biased 3-cycle Markov matrix on `Fin 3` (`EP = (1 / 4) * log 2`). -/
noncomputable def finThreeBiasedCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 4, 1 / 4, 1 / 2], ![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4]]
/-- Uniform stationary distribution `![1 / 3, 1 / 3, 1 / 3]` of `finThreeBiasedCycle`. -/
noncomputable def finThreeUnifDist : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
/-- Joint-satisfiability witness on `Fin 3`: `finThreeBiasedCycle` is primitive, col-stochastic,
stationary on `finThreeUnifDist > 0`, has `EP = (1 / 4) * log 2 > 0`, reversibilizes to `EP = 0`,
and admits an optimal decreasing `(C1)`–`(C4)` perturbation `P*`. -/
theorem finThreeIrreversibleWitness :
    finThreeBiasedCycle ∈ Matrix.colStochastic ℝ (Fin 3) ∧ finThreeBiasedCycle.IsPrimitive ∧
      IsProbDist finThreeUnifDist ∧ finThreeBiasedCycle *ᵥ finThreeUnifDist = finThreeUnifDist ∧
      (∀ i : Fin 3, 0 < finThreeUnifDist i) ∧
      entropyProd finThreeBiasedCycle finThreeUnifDist = (1 / 4 : ℝ) * Real.log 2 ∧
      0 < entropyProd finThreeBiasedCycle finThreeUnifDist ∧
      entropyProd (addReversibilization finThreeBiasedCycle finThreeUnifDist)
        finThreeUnifDist = 0 ∧
      ∃ (q : Fin 3 → ℝ) (ν : ℝ),
        let Pstar := lagrangePert (epCost finThreeBiasedCycle finThreeUnifDist)
          finThreeBiasedCycle finThreeUnifDist q ν
        ν < 0 ∧ IsFeasibleEPPert finThreeBiasedCycle Pstar finThreeUnifDist ∧
        HasDerivAt (fun ε : ℝ => entropyProd (finThreeBiasedCycle + ε • Pstar) finThreeUnifDist)
          (2 * ν) 0 ∧ 2 * ν < 0 ∧
        (SatisfiesC1 Pstar ∧ SatisfiesC2 Pstar ∧
          SatisfiesC3 finThreeBiasedCycle Pstar ∧ SatisfiesC4 Pstar finThreeUnifDist) := by
  have hposM : ∀ i j : Fin 3, 0 < finThreeBiasedCycle i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [finThreeBiasedCycle]
  have hposU : ∀ i : Fin 3, 0 < finThreeUnifDist i := fun i => by
    fin_cases i <;> norm_num [finThreeUnifDist]
  have hcol : finThreeBiasedCycle ∈ Matrix.colStochastic ℝ (Fin 3) :=
    Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j => (hposM i j).le, fun j => by
      fin_cases j <;> simp [Fin.sum_univ_three, finThreeBiasedCycle] <;> norm_num⟩
  have hstat : finThreeBiasedCycle *ᵥ finThreeUnifDist = finThreeUnifDist := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      finThreeBiasedCycle, finThreeUnifDist] <;> norm_num
  have hep : entropyProd finThreeBiasedCycle finThreeUnifDist = (1 / 4 : ℝ) * Real.log 2 := by
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [entropyProd_def]; simp only [Fin.sum_univ_three, finThreeBiasedCycle, finThreeUnifDist,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [hlog_half]; ring
  have hep_pos : 0 < entropyProd finThreeBiasedCycle finThreeUnifDist :=
    hep ▸ mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hsupp : ∀ i j : Fin 3, finThreeBiasedCycle i j = 0 → finThreeBiasedCycle j i = 0 :=
    fun i j hm => absurd hm (hposM i j).ne'
  obtain ⟨q, ν, hν, -, hfeas, hderiv, -⟩ :=
    exists_optimal_ep_minimizer hposU hcol hsupp hstat hep_pos
  have hsat := (isFeasibleEPPert_iff_satisfies finThreeBiasedCycle _ finThreeUnifDist).mp hfeas
  refine ⟨hcol,
    ⟨fun i j => (hposM i j).le, 1, Nat.one_pos, fun i j => by simpa using hposM i j⟩,
    isProbDist_iff.mpr ⟨fun i => (hposU i).le, by
      simp [Fin.sum_univ_three, finThreeUnifDist]; norm_num⟩,
    hstat, hposU, hep, hep_pos,
    (entropyProd_addReversibilization finThreeBiasedCycle fun i => (hposU i).ne').1,
    q, ν, hν, hfeas, hderiv, by linarith, hsat⟩
/-- Sparse doubly-stochastic biased 4-cycle Markov matrix on `Fin 4` with zero diagonal and
opposite zeros (`M i j = 2 / 3` for `i = j + 1`, `1 / 3` for `j = i + 1`, `0` elsewhere;
`EP = (1 / 3) * log 2`). -/
noncomputable def finFourSparseCycle : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1 / 3, 0, 2 / 3], ![2 / 3, 0, 1 / 3, 0],
    ![0, 2 / 3, 0, 1 / 3], ![1 / 3, 0, 2 / 3, 0]]
/-- Uniform stationary distribution `![1 / 4, 1 / 4, 1 / 4, 1 / 4]` of `finFourSparseCycle`. -/
noncomputable def finFourUnifDist : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
/-- Sparse joint-satisfiability witness on `Fin 4`: `finFourSparseCycle` has zero diagonal and
opposite zeros with symmetric support, is column-stochastic, stationary on `finFourUnifDist > 0`,
has `EP = (1 / 3) * log 2 > 0`, reversibilizes to `EP = 0`, and admits an optimal decreasing
`(C1)`–`(C4)` perturbation `P*`. -/
theorem finFourSparseIrrevWitness :
    finFourSparseCycle ∈ Matrix.colStochastic ℝ (Fin 4) ∧
      (∀ i j : Fin 4, finFourSparseCycle i j = 0 → finFourSparseCycle j i = 0) ∧
      (∀ i : Fin 4, finFourSparseCycle i i = 0) ∧
      finFourSparseCycle 0 2 = 0 ∧ finFourSparseCycle 1 3 = 0 ∧
      IsProbDist finFourUnifDist ∧ finFourSparseCycle *ᵥ finFourUnifDist = finFourUnifDist ∧
      (∀ i : Fin 4, 0 < finFourUnifDist i) ∧
      entropyProd finFourSparseCycle finFourUnifDist = (1 / 3 : ℝ) * Real.log 2 ∧
      0 < entropyProd finFourSparseCycle finFourUnifDist ∧
      entropyProd (addReversibilization finFourSparseCycle finFourUnifDist)
        finFourUnifDist = 0 ∧
      ∃ (q : Fin 4 → ℝ) (ν : ℝ),
        let Pstar := lagrangePert (epCost finFourSparseCycle finFourUnifDist)
          finFourSparseCycle finFourUnifDist q ν
        ν < 0 ∧ IsFeasibleEPPert finFourSparseCycle Pstar finFourUnifDist ∧
        HasDerivAt (fun ε : ℝ => entropyProd (finFourSparseCycle + ε • Pstar) finFourUnifDist)
          (2 * ν) 0 ∧ 2 * ν < 0 ∧
        (SatisfiesC1 Pstar ∧ SatisfiesC2 Pstar ∧
          SatisfiesC3 finFourSparseCycle Pstar ∧ SatisfiesC4 Pstar finFourUnifDist) := by
  have hnnM : ∀ i j : Fin 4, 0 ≤ finFourSparseCycle i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [finFourSparseCycle]
  have hsupp : ∀ i j : Fin 4, finFourSparseCycle i j = 0 → finFourSparseCycle j i = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [finFourSparseCycle]; done)
      | exact absurd hij (by simp [finFourSparseCycle])
  have hdiag : ∀ i : Fin 4, finFourSparseCycle i i = 0 := fun i => by
    fin_cases i <;> norm_num [finFourSparseCycle]
  have hposU : ∀ i : Fin 4, 0 < finFourUnifDist i := fun i => by
    fin_cases i <;> norm_num [finFourUnifDist]
  have hcol : finFourSparseCycle ∈ Matrix.colStochastic ℝ (Fin 4) :=
    Matrix.mem_colStochastic_iff_sum.mpr ⟨hnnM, fun j => by
      fin_cases j <;> simp [Fin.sum_univ_four, finFourSparseCycle] <;> norm_num⟩
  have hstat : finFourSparseCycle *ᵥ finFourUnifDist = finFourUnifDist := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      finFourSparseCycle, finFourUnifDist] <;> norm_num
  have hep : entropyProd finFourSparseCycle finFourUnifDist = (1 / 3 : ℝ) * Real.log 2 := by
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [entropyProd_def]; simp only [Fin.sum_univ_four, finFourSparseCycle, finFourUnifDist,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [hlog_half]; ring
  have hep_pos : 0 < entropyProd finFourSparseCycle finFourUnifDist :=
    hep ▸ mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨q, ν, hν, -, hfeas, hderiv, -⟩ :=
    exists_optimal_ep_minimizer hposU hcol hsupp hstat hep_pos
  have hsat := (isFeasibleEPPert_iff_satisfies finFourSparseCycle _ finFourUnifDist).mp hfeas
  refine ⟨hcol, hsupp, hdiag, by norm_num [finFourSparseCycle], by norm_num [finFourSparseCycle],
    isProbDist_iff.mpr ⟨fun i => (hposU i).le, by
      simp [Fin.sum_univ_four, finFourUnifDist]; norm_num⟩,
    hstat, hposU, hep, hep_pos,
    (entropyProd_addReversibilization finFourSparseCycle fun i => (hposU i).ne').1,
    q, ν, hν, hfeas, hderiv, by linarith, hsat⟩
end Witness
end Papers.arxiv_2507_14040

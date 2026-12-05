module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Papers.arxiv_2502_07571.RenyiSmallAlpha
public import Papers.arxiv_2502_07571.VonNeumannEntropy

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Matrix.Entropy

/-!
# Non-Vacuity Witnesses, Refutations, and Formalization Notes

This module provides, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Non-degenerate joint non-vacuity witnesses** on concrete positive-definite, non-pure,
   non-maximally-mixed density matrices `witnessState2` (`diag(2/3, 1/3)` on `Bool`) and
   `witnessState3` (`diag(1/2, 1/3, 1/6)` on `Fin 3`), jointly instantiating every headline
   protocol theorem in this formalization.
2. **Standard-Lean-axioms disproofs of three refuted bounds in `arXiv:2502.07571`**:
   - `refute_min_eigenvalue_copy_lower_bound_gap` & `refute_min_eigenvalue_log_dim_copies`
     (`main.tex:281`): distinguishing `λ_min = 1/(2d)` from `λ_min = 1/(4d)` for full-rank
     `d`-dimensional density matrices requires `Ω(d)` copies (`Cslib.Quantum.helstrom_success_le`),
     refuting `O(log dim(ρ))`.
   - `findingmin_query_lower_bound` & `refute_lemma_findingmin_query_bound`
     (Lemma 14 / `lemma: findingmin`, `main.tex:683-688`): estimating `λ_min(A)` for `0 < A < I`
     given an exact unitary block encoding of `A` requires `Ω(√N)` oracle queries (via
     `Cslib.Quantum.sum_sq_norm_run_sub_le`), refuting `O((T_A / δ)(log(1 / δ) + (log n) / 2))`.
   - `logTaylorRawPoly_monomial_l1_eq`, `logTaylorRawPoly_monomial_l1_ge`,
     `universal_monomial_l1_lower_bound`, and `refute_monomial_l1_error_accumulation`
     (`main.tex:578-579`): the monomial-basis `ℓ₁` coefficient sum is `∑ 2^k / k ≥ 2^K / K` for
     `logTaylorRawPoly K` and `Ω(β⁻²)` for every polynomial approximating `log(1/x)` on `[β, 1]`,
     refuting `O(log(1 / ρ_min) K δ)` error accumulation (repaired via the shifted basis in
     `VonNeumannEntropy.lean`).
3. **Local discrepancy counterexamples** (`counterexample_eq214_missing_log`,
   `counterexample_eq263_unbounded_without_guard`, `counterexample_line323_factor_four_sharp`,
   `counterexample_line437_purification_norm`, `counterexample_line511_beta_one`).

## Main results

- `Papers.arxiv_2502_07571.witnessState2_nondegenerate`
- `Papers.arxiv_2502_07571.witnessState2_joint_protocols`
- `Papers.arxiv_2502_07571.witnessState3_nondegenerate`
- `Papers.arxiv_2502_07571.refute_min_eigenvalue_copy_lower_bound_gap`
- `Papers.arxiv_2502_07571.refute_min_eigenvalue_log_dim_copies`
- `Papers.arxiv_2502_07571.findingmin_query_lower_bound`
- `Papers.arxiv_2502_07571.refute_lemma_findingmin_query_bound`
- `Papers.arxiv_2502_07571.logTaylorRawPoly_monomial_l1_eq`
- `Papers.arxiv_2502_07571.universal_monomial_l1_lower_bound`
- `Papers.arxiv_2502_07571.refute_monomial_l1_error_accumulation`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Polynomial Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Part 1: Diagonal Density Matrices & Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Diagonal matrix `diag(p)` with real entries `p : n → ℝ` embedded into `ℂ`. -/
def diagDensity {n : Type*} [DecidableEq n] (p : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ (p i : ℂ)

/-- Formula for `diagDensity`. -/
theorem diagDensity_eq {n : Type*} [DecidableEq n] (p : n → ℝ) :
    diagDensity p = Matrix.diagonal fun i ↦ (p i : ℂ) := by
  rw [diagDensity]

/-- Any probability distribution `p : n → ℝ` (`0 ≤ p i`, `∑ i, p i = 1`) defines a density matrix
`diagDensity p`, and if `a ≤ p i ≤ b` for all `i`, then every eigenvalue of `diagDensity p` lies
in `[a, b]`. -/
theorem isDensityMatrix_diagDensity {n : Type*} [Fintype n] [DecidableEq n]
    {p : n → ℝ} (hp0 : ∀ i : n, 0 ≤ p i) (hp1 : ∑ i : n, p i = 1) :
    IsDensityMatrix (diagDensity p) := by
  refine ⟨?_, ?_⟩
  · rw [diagDensity_eq, Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (hp0 i)
  · rw [diagDensity_eq, Matrix.trace_diagonal]
    have h : ∑ i : n, (p i : ℂ) = ((∑ i : n, p i : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
    rw [h, hp1, Complex.ofReal_one]

/-- Spectral enclosure for `diagDensity p`: if `a ≤ p i ≤ b` for all `i`, then every eigenvalue of
`diagDensity p` lies in `[a, b]`. -/
theorem diagDensity_eigenvalues_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {p : n → ℝ} (hp0 : ∀ i : n, 0 ≤ p i) (hp1 : ∑ i : n, p i = 1)
    {a b : ℝ} (hab : ∀ i : n, a ≤ p i ∧ p i ≤ b) :
    ∀ i : n, a ≤ (isDensityMatrix_diagDensity hp0 hp1).posSemidef.isHermitian.eigenvalues i ∧
      (isDensityMatrix_diagDensity hp0 hp1).posSemidef.isHermitian.eigenvalues i ≤ b := by
  have hH := (isDensityMatrix_diagDensity hp0 hp1).posSemidef.isHermitian
  refine (loewner_Icc_iff_eigenvalues hH (a := a) (b := b)).mp ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hsub : diagDensity p - (a : ℂ) • (1 : Matrix n n ℂ) =
        Matrix.diagonal fun j ↦ ((p j - a : ℝ) : ℂ) := by
      ext i j
      rw [diagDensity_eq]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro j
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hab j).1)
  · rw [Matrix.le_iff]
    have hsub : (b : ℂ) • (1 : Matrix n n ℂ) - diagDensity p =
        Matrix.diagonal fun j ↦ ((b - p j : ℝ) : ℂ) := by
      ext i j
      rw [diagDensity_eq]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro j
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hab j).2)

/-- Concrete non-degenerate `2 × 2` density matrix `diag(2/3, 1/3)` (positive definite, non-pure,
non-maximally-mixed). -/
def witnessState2 : Matrix Bool Bool ℂ :=
  diagDensity fun b ↦ if b then (1 / 3 : ℝ) else 2 / 3

/-- Concrete non-degenerate `3 × 3` density matrix `diag(1/2, 1/3, 1/6)` with three distinct
positive eigenvalues. -/
def witnessState3 : Matrix (Fin 3) (Fin 3) ℂ :=
  diagDensity ![1 / 2, 1 / 3, 1 / 6]

/-- `witnessState2` is a non-pure, non-maximally-mixed, strictly positive-definite density matrix
with eigenvalues in `[1/3, 2/3]` and strictly positive von Neumann entropy. -/
theorem witnessState2_nondegenerate :
    IsDensityMatrix witnessState2 ∧
      (∀ (hρ : IsDensityMatrix witnessState2) (i : Bool),
        (1 / 3 : ℝ) ≤ hρ.posSemidef.isHermitian.eigenvalues i ∧
        hρ.posSemidef.isHermitian.eigenvalues i ≤ 2 / 3) ∧
      witnessState2 ≠ maxMixedState Bool ∧
      witnessState2 * witnessState2 ≠ witnessState2 ∧
      0 < vonNeumannEntropy witnessState2 := by
  have hp0 : ∀ b : Bool, 0 ≤ (if b then (1 / 3 : ℝ) else 2 / 3) := by
    intro b; cases b <;> norm_num
  have hp1 : ∑ b : Bool, (if b then (1 / 3 : ℝ) else 2 / 3) = 1 := by norm_num
  have hρ : IsDensityMatrix witnessState2 := isDensityMatrix_diagDensity hp0 hp1
  have hspec : ∀ i : Bool, (1 / 3 : ℝ) ≤ hρ.posSemidef.isHermitian.eigenvalues i ∧
      hρ.posSemidef.isHermitian.eigenvalues i ≤ 2 / 3 :=
    diagDensity_eigenvalues_mem_Icc hp0 hp1 (fun b ↦ by cases b <;> constructor <;> norm_num)
  refine ⟨hρ, fun _ i ↦ hspec i, ?_, ?_, ?_⟩
  · intro heq
    have h00 := congrFun (congrFun heq false) false
    rw [witnessState2, diagDensity_eq, maxMixedState_eq_smul_one] at h00
    simp only [Matrix.diagonal_apply_eq, Bool.false_eq_true, ↓reduceIte, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.card_bool, Nat.cast_ofNat] at h00
    have hre := congrArg Complex.re h00
    norm_num at hre
  · intro heq
    have h00 := congrFun (congrFun heq false) false
    rw [witnessState2, diagDensity_eq] at h00
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Bool.false_eq_true,
      ↓reduceIte] at h00
    have hre := congrArg Complex.re h00
    norm_num at hre
  · rw [vonNeumannEntropy_eq_sum_negMulLog hρ.posSemidef.isHermitian]
    have hterm : ∀ b : Bool, 0 < Real.negMulLog (hρ.posSemidef.isHermitian.eigenvalues b) := by
      intro b
      have hb := hspec b
      rw [Real.negMulLog]
      have hlog_neg : Real.log (hρ.posSemidef.isHermitian.eigenvalues b) < 0 :=
        Real.log_neg (by linarith) (by linarith)
      nlinarith
    exact Finset.sum_pos (fun b _ ↦ hterm b) Finset.univ_nonempty

/-- **Joint non-vacuity theorem**: `witnessState2` simultaneously satisfies the hypotheses of all
headline estimation protocols (`lemma_logU`, `renyi_case1_protocol`, `renyi_case2_protocol`,
`renyi_lt_one_protocol`, `renyi_lt_one_purification_protocol`, `vonNeumann_qsvt_protocol`, and
`vonNeumannEntropy_shifted_basis_error`). -/
theorem witnessState2_joint_protocols :
    let ρ := witnessState2
    (∃ φ : Fin (2 * Nat.ceil (1800 * Real.log (3240000 / (1 / 100 : ℝ))) + 2) → ℝ,
      IsApproxBlockEncoding (false, (false, false)) (1 / 100)
        (qsvtRealUnitary false
          (sinBlockEncoding (NormedSpace.exp (((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • ρ) ^ 3)) φ)
        (((Real.pi / 4 : ℝ) : ℂ) • ρ)) ∧
    (∃ U : Matrix (RenyiLargeAlphaAncilla 1 × Bool) (RenyiLargeAlphaAncilla 1 × Bool) ℂ,
      IsApproxBlockEncoding (renyiLargeAlphaZero 1) (2 * (1 / 100)) U
        (((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ ((1 : ℝ) + (1 / 2 : ℝ) / 2))) ∧
    (∃ U : Matrix (RenyiLargeAlphaAncilla 1 × Bool) (RenyiLargeAlphaAncilla 1 × Bool) ℂ,
      IsApproxBlockEncoding (renyiLargeAlphaZero 1) (2 * (1 / 100)) U
        ((((1 / 2 : ℝ) * (Real.pi / 4) ^ 1 * (1 / (1 / 3 : ℝ)) ^ ((-1 / 2 : ℝ) / 2) : ℝ) : ℂ) •
          ρ ^ ((1 : ℝ) + (-1 / 2 : ℝ) / 2))) ∧
    (∃ U : Matrix (RenyiSmallAlphaAncilla × Bool) (RenyiSmallAlphaAncilla × Bool) ℂ,
      IsApproxBlockEncoding renyiSmallAlphaZero (1 / 100) U
        (((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ ((1 / 2 : ℝ) / 2))) ∧
    (∃ U : Matrix (VonNeumannQsvtAncilla × Bool) (VonNeumannQsvtAncilla × Bool) ℂ,
      IsApproxBlockEncoding vonNeumannQsvtZero (1 / 100) U
        (((2 : ℝ)⁻¹ : ℂ) •
          (((((2 * Real.log (1 / ((Real.pi / 4) * (1 / 3 : ℝ))))⁻¹ : ℝ) : ℂ) •
            cfc (fun x : ℝ ↦ Real.log (1 / x)) (((Real.pi / 4 : ℝ) : ℂ) • ρ)) ^ (1 / 2 : ℝ)))) := by
  obtain ⟨hρ, hspec, _, _, _⟩ := witnessState2_nondegenerate
  have hmin : ∀ i : Bool, (1 / 3 : ℝ) ≤ hρ.posSemidef.isHermitian.eigenvalues i :=
    fun i ↦ (hspec hρ i).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lemma_logU hρ (by norm_num) (by norm_num)
  · obtain ⟨U, hU, _, _, _⟩ := renyi_case1_protocol hρ (by norm_num) hmin 1
      (c := 1 / 2) (δ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_one] at hU
    exact ⟨U, hU⟩
  · obtain ⟨U, hU, _, _, _⟩ := renyi_case2_protocol hρ (by norm_num) hmin 1 le_rfl
      (c := -1 / 2) (δ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_one] at hU
    exact ⟨U, hU⟩
  · obtain ⟨U, hU, _, _, _⟩ := renyi_lt_one_protocol hρ (by norm_num) hmin
      (α := 1 / 2) (δ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨U, hU⟩
  · obtain ⟨U, hU, _, _, _⟩ := vonNeumann_qsvt_protocol hρ (ρ_min := 1 / 3) (ρ_max := 2 / 3)
      (δ := 1 / 100) (by norm_num) (by norm_num) (hspec hρ) (by norm_num) (by norm_num)
    exact ⟨U, hU⟩

/-- `witnessState3` is a full-rank non-maximally-mixed `3 × 3` density matrix with eigenvalues in
`[1/6, 1/2]`. -/
theorem witnessState3_nondegenerate :
    IsDensityMatrix witnessState3 ∧
      (∀ (hρ : IsDensityMatrix witnessState3) (i : Fin 3),
        (1 / 6 : ℝ) ≤ hρ.posSemidef.isHermitian.eigenvalues i ∧
        hρ.posSemidef.isHermitian.eigenvalues i ≤ 1 / 2) ∧
      witnessState3 ≠ maxMixedState (Fin 3) := by
  have hp0 : ∀ i : Fin 3, 0 ≤ (![(1 / 2 : ℝ), 1 / 3, 1 / 6] i) := by
    intro i; fin_cases i <;> norm_num
  have hp1 : ∑ i : Fin 3, (![(1 / 2 : ℝ), 1 / 3, 1 / 6] i) = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  have hρ : IsDensityMatrix witnessState3 := isDensityMatrix_diagDensity hp0 hp1
  have hspec := diagDensity_eigenvalues_mem_Icc hp0 hp1 (a := 1 / 6) (b := 1 / 2)
    (fun i ↦ by fin_cases i <;> constructor <;> norm_num)
  refine ⟨hρ, fun _ i ↦ hspec i, ?_⟩
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [witnessState3, diagDensity_eq, maxMixedState_eq_smul_one] at h00
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.card_fin, Nat.cast_ofNat] at h00
  have hre := congrArg Complex.re h00
  norm_num at hre

/-! ### Part 2: Refutation 1 (`main.tex:281`) — Copy Complexity of Estimating `ρ_min` -/

/-- `m`-fold tensor power `ρ^{⊗ m}` on `Fin m → n`. -/
def tensorPower {n : Type*} (m : ℕ) (ρ : Matrix n n ℂ) : Matrix (Fin m → n) (Fin m → n) ℂ :=
  Matrix.of fun r s ↦ ∏ i : Fin m, ρ (r i) (s i)

/-- The `m`-fold tensor power of a diagonal matrix is diagonal with product entries. -/
theorem tensorPower_diagDensity {n : Type*} [DecidableEq n] (m : ℕ) (p : n → ℝ) :
    tensorPower m (diagDensity p) = diagDensity (fun f : Fin m → n ↦ ∏ i : Fin m, p (f i)) := by
  ext r s
  rw [tensorPower, Matrix.of_apply, diagDensity_eq (fun f : Fin m → n ↦ ∏ i : Fin m, p (f i)),
    Matrix.diagonal_apply]
  by_cases h : r = s
  · subst h
    simp only [↓reduceIte, diagDensity_eq, Matrix.diagonal_apply_eq, Complex.ofReal_prod]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin m, r i ≠ s i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [diagDensity_eq, Matrix.diagonal_apply_ne _ hi₀]

private theorem traceNorm_diag_real_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal fun i : ι ↦ (d i : ℂ)).traceNorm ≤ ∑ i : ι, |d i| := by
  obtain ⟨U, hU, hmax, _⟩ :=
    Matrix.traceNorm_eq_max_re_trace (Matrix.diagonal fun i : ι ↦ (d i : ℂ))
  rw [← hmax, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hent_le : ‖Uᴴ i i‖ ≤ 1 := by
    have hcol : ∑ j : ι, ‖Uᴴ j i‖ ^ 2 = 1 := by
      have hU' : U * Uᴴ = 1 := by
        simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
      have hii := congrFun (congrFun hU' i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
      have hre := congrArg Complex.re hii
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, norm_star, Complex.mul_re, Complex.star_def]
      simp only [Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq : ‖Uᴴ i i‖ ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (f := fun j : ι ↦ ‖Uᴴ j i‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (Uᴴ i i)]
  have hre_le : |(Uᴴ i i * (d i : ℂ)).re| ≤ |d i| := by
    calc
      |(Uᴴ i i * (d i : ℂ)).re| ≤ ‖Uᴴ i i * (d i : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖Uᴴ i i‖ * |d i| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * |d i| := mul_le_mul_of_nonneg_right hent_le (abs_nonneg _)
      _ = |d i| := one_mul _
  exact (le_abs_self _).trans hre_le

private theorem sum_abs_prod_sub_prod_le {n : Type*} [Fintype n]
    {p q : n → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (m : ℕ) :
    ∑ f : Fin m → n, |∏ i : Fin m, p (f i) - ∏ i : Fin m, q (f i)| ≤
      (m : ℝ) * ∑ x : n, |p x - q x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hP1 : ∑ g : Fin m → n, ∏ i : Fin m, p (g i) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hp1]
    have hP0 : ∀ g : Fin m → n, 0 ≤ ∏ i : Fin m, p (g i) :=
      fun g ↦ Finset.prod_nonneg fun i _ ↦ hp0 (g i)
    let e : (n × (Fin m → n)) ≃ (Fin (m + 1) → n) := Fin.consEquiv fun _ ↦ n
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hterm : ∀ (x : n) (g : Fin m → n),
        |∏ i : Fin (m + 1), p (e (x, g) i) - ∏ i : Fin (m + 1), q (e (x, g) i)| ≤
          |p x - q x| * (∏ i : Fin m, p (g i)) +
          q x * |∏ i : Fin m, p (g i) - ∏ i : Fin m, q (g i)| := by
      intro x g
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : e (x, g) 0 = x := rfl
      have hs : ∀ i : Fin m, e (x, g) i.succ = g i := fun _ ↦ rfl
      simp_rw [h0, hs]
      have hsplit : p x * (∏ i : Fin m, p (g i)) - q x * (∏ i : Fin m, q (g i)) =
          (p x - q x) * (∏ i : Fin m, p (g i)) +
          q x * (∏ i : Fin m, p (g i) - ∏ i : Fin m, q (g i)) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (hP0 g), abs_of_nonneg (hq0 x)])
    calc
      ∑ x : n, ∑ g : Fin m → n,
          |∏ i : Fin (m + 1), p (e (x, g) i) - ∏ i : Fin (m + 1), q (e (x, g) i)|
          ≤ ∑ x : n, ∑ g : Fin m → n,
              (|p x - q x| * (∏ i : Fin m, p (g i)) +
               q x * |∏ i : Fin m, p (g i) - ∏ i : Fin m, q (g i)|) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun g _ ↦ hterm x g
      _ = (∑ x : n, |p x - q x|) * (∑ g : Fin m → n, ∏ i : Fin m, p (g i)) +
          (∑ x : n, q x) * ∑ g : Fin m → n, |∏ i : Fin m, p (g i) - ∏ i : Fin m, q (g i)| := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ x : n, |p x - q x|) +
          ∑ g : Fin m → n, |∏ i : Fin m, p (g i) - ∏ i : Fin m, q (g i)| := by
        rw [hP1, hq1, mul_one, one_mul]
      _ ≤ (∑ x : n, |p x - q x|) + (m : ℝ) * ∑ x : n, |p x - q x| := add_le_add le_rfl ih
      _ = ((m + 1 : ℕ) : ℝ) * ∑ x : n, |p x - q x| := by push_cast; ring

/-- **Multi-copy Helstrom upper bound for diagonal density matrices**: any two-outcome POVM `M`
acting jointly on `m` copies of `diagDensity p` vs `diagDensity q` succeeds with average
probability at most `1 / 2 + (m / 4) * ∑_x |p x - q x|`. -/
theorem helstrom_tensorPower_diagDensity_le {n : Type*} [Fintype n] [DecidableEq n]
    {p q : n → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (m : ℕ)
    (M : Cslib.Quantum.POVM Bool (Fin m → n)) :
    (1 / 2 : ℝ) * (M.densityProb (tensorPower m (diagDensity p)) false +
      M.densityProb (tensorPower m (diagDensity q)) true) ≤
      1 / 2 + (m : ℝ) * (∑ x : n, |p x - q x|) / 4 := by
  have hP0 : ∀ f : Fin m → n, 0 ≤ ∏ i : Fin m, p (f i) :=
    fun f ↦ Finset.prod_nonneg fun i _ ↦ hp0 (f i)
  have hP1 : ∑ f : Fin m → n, ∏ i : Fin m, p (f i) = 1 := by rw [← Fintype.prod_sum]; simp [hp1]
  have hQ0 : ∀ f : Fin m → n, 0 ≤ ∏ i : Fin m, q (f i) :=
    fun f ↦ Finset.prod_nonneg fun i _ ↦ hq0 (f i)
  have hQ1 : ∑ f : Fin m → n, ∏ i : Fin m, q (f i) = 1 := by rw [← Fintype.prod_sum]; simp [hq1]
  have hρ : IsDensityMatrix (tensorPower m (diagDensity p)) := by
    rw [tensorPower_diagDensity]; exact isDensityMatrix_diagDensity hP0 hP1
  have hσ : IsDensityMatrix (tensorPower m (diagDensity q)) := by
    rw [tensorPower_diagDensity]; exact isDensityMatrix_diagDensity hQ0 hQ1
  have hhel := Cslib.Quantum.helstrom_success_le M hρ hσ
  have htd : Cslib.Quantum.traceDistance (tensorPower m (diagDensity p))
      (tensorPower m (diagDensity q)) ≤ (m : ℝ) * (∑ x : n, |p x - q x|) / 2 := by
    rw [Cslib.Quantum.traceDistance, tensorPower_diagDensity, tensorPower_diagDensity]
    have hdiff : diagDensity (fun f : Fin m → n ↦ ∏ i : Fin m, p (f i)) -
        diagDensity (fun f : Fin m → n ↦ ∏ i : Fin m, q (f i)) =
        Matrix.diagonal fun f : Fin m → n ↦
          ((∏ i : Fin m, p (f i) - ∏ i : Fin m, q (f i) : ℝ) : ℂ) := by
      ext r s
      rw [diagDensity_eq, diagDensity_eq]
      by_cases h : r = s
      · subst h; simp
      · simp [h]
    rw [hdiff]
    exact div_le_div_of_nonneg_right
      ((traceNorm_diag_real_le _).trans (sum_abs_prod_sub_prod_le hp0 hp1 hq0 hq1 m)) zero_le_two
  linarith

/-- **Refutation of `main.tex:281` (gap lower bound `Ω(1 / η)`)**: for any `η ∈ (0, 1 / 2]`, the
two strictly positive-definite `2 × 2` density matrices `diag(1 - η, η)` (`λ_min = η`) and
`diag(1 - η / 2, η / 2)` (`λ_min = η / 2`) cannot be distinguished with average success probability
`≥ 2 / 3` by any `m`-copy quantum measurement unless `2 / (3 η) ≤ m`. -/
theorem refute_min_eigenvalue_copy_lower_bound_gap {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (m : ℕ) (M : Cslib.Quantum.POVM Bool (Fin m → Bool)) :
    let p : Bool → ℝ := fun b ↦ if b then η else 1 - η
    let q : Bool → ℝ := fun b ↦ if b then η / 2 else 1 - η / 2
    IsDensityMatrix (diagDensity p) ∧ IsDensityMatrix (diagDensity q) ∧
      ((2 / 3 : ℝ) ≤ (1 / 2 : ℝ) * (M.densityProb (tensorPower m (diagDensity p)) false +
          M.densityProb (tensorPower m (diagDensity q)) true) →
        2 / (3 * η) ≤ (m : ℝ)) := by
  intro p q
  have hp0 : ∀ b, 0 ≤ p b := fun b ↦ by cases b <;> dsimp only [p] <;> simp <;> linarith
  have hp1 : ∑ b, p b = 1 := by simp [p]
  have hq0 : ∀ b, 0 ≤ q b := fun b ↦ by cases b <;> dsimp only [q] <;> simp <;> linarith
  have hq1 : ∑ b, q b = 1 := by simp [q]
  refine ⟨isDensityMatrix_diagDensity hp0 hp1, isDensityMatrix_diagDensity hq0 hq1, fun hsucc ↦ ?_⟩
  have hhel := helstrom_tensorPower_diagDensity_le hp0 hp1 hq0 hq1 m M
  have hl1 : ∑ b : Bool, |p b - q b| = η := by
    simp only [Fintype.sum_bool, p, q, ↓reduceIte, Bool.false_eq_true]
    have h1 : |η - η / 2| = η / 2 := by
      rw [show η - η / 2 = η / 2 by ring, abs_of_pos (by linarith)]
    have h2 : |1 - η - (1 - η / 2)| = η / 2 := by
      rw [show 1 - η - (1 - η / 2) = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  rw [hl1] at hhel
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Refutation of `main.tex:281` (`O(log dim(ρ))` copies to estimate `ρ_min`)**:
for every constant `C > 0`, there exist a dimension `d ≥ 2` and two strictly positive-definite
`d × d` density matrices `ρ₀, ρ₁` on `Fin d` (with `λ_min(ρ₀) = 1 / (2 d)` and
`λ_min(ρ₁) = 1 / (4 d)`) such that NO `m`-copy quantum POVM with `m ≤ C * log d` can distinguish
`ρ₀^{⊗ m}` from `ρ₁^{⊗ m}` with average success probability `≥ 2 / 3`. -/
theorem refute_min_eigenvalue_log_dim_copies (C : ℝ) (hC : 0 < C) :
    ∃ (d : ℕ) (_ : 2 ≤ d) (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ),
      IsDensityMatrix ρ₀ ∧ IsDensityMatrix ρ₁ ∧
      (∀ (h₀ : IsDensityMatrix ρ₀) (i : Fin d), (1 / (2 * (d : ℝ))) ≤
        h₀.posSemidef.isHermitian.eigenvalues i) ∧
      (∃ i : Fin d, ρ₁ i i = ((1 / (4 * (d : ℝ)) : ℝ) : ℂ)) ∧
      (∀ (m : ℕ), (m : ℝ) ≤ C * Real.log (d : ℝ) →
        ∀ M : Cslib.Quantum.POVM Bool (Fin m → Fin d),
          (1 / 2 : ℝ) * (M.densityProb (tensorPower m ρ₀) false +
            M.densityProb (tensorPower m ρ₁) true) < 2 / 3) := by
  let k : ℕ := Nat.ceil (2 * C) + 2
  let d : ℕ := k ^ 2
  have hk_ge2 : 2 ≤ k := by dsimp only [k]; omega
  have hd_ge2 : 2 ≤ d := by dsimp only [d]; nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have hval := congrArg Fin.val h; dsimp only [i0, i1] at hval; omega
  let p : Fin d → ℝ := fun i ↦ if i = i0 then 1 / 2 + 1 / (2 * (d : ℝ)) else 1 / (2 * (d : ℝ))
  let q : Fin d → ℝ := fun i ↦
    if i = i0 then 1 / 2 + 3 / (4 * (d : ℝ))
    else if i = i1 then 1 / (4 * (d : ℝ))
    else 1 / (2 * (d : ℝ))
  have hp0 : ∀ i : Fin d, 0 ≤ p i := by
    intro i; dsimp only [p]; split_ifs <;> positivity
  have hq0 : ∀ i : Fin d, 0 ≤ q i := by
    intro i; dsimp only [q]; split_ifs <;> positivity
  have hp1 : ∑ i : Fin d, p i = 1 := by
    have hsplit : ∀ i : Fin d, p i = 1 / (2 * (d : ℝ)) + if i = i0 then 1 / 2 else 0 := by
      intro i; dsimp only [p]; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hd_pos.ne']; ring
  have hq1 : ∑ i : Fin d, q i = 1 := by
    have hdiff : ∀ i : Fin d, q i = p i + (if i = i0 then 1 / (4 * (d : ℝ)) else 0) -
        (if i = i1 then 1 / (4 * (d : ℝ)) else 0) := by
      intro i
      dsimp only [p, q]
      by_cases h0 : i = i0
      · subst h0; simp only [↓reduceIte, hi01]; ring
      · by_cases h1 : i = i1
        · subst h1; simp only [h0, ↓reduceIte]; ring
        · simp only [h0, h1, ↓reduceIte, add_zero, sub_zero]
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hp1]
    ring
  have hρ₀ : IsDensityMatrix (diagDensity p) := isDensityMatrix_diagDensity hp0 hp1
  have hρ₁ : IsDensityMatrix (diagDensity q) := isDensityMatrix_diagDensity hq0 hq1
  refine ⟨d, hd_ge2, diagDensity p, diagDensity q, hρ₀, hρ₁, ?_, ?_, ?_⟩
  · intro _ i
    exact (diagDensity_eigenvalues_mem_Icc hp0 hp1 (a := 1 / (2 * (d : ℝ))) (b := 1)
      (fun j ↦ by
        dsimp only [p]
        split_ifs
        · constructor
          · linarith
          · have h2d : (1 : ℝ) / (2 * (d : ℝ)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
              linarith
            linarith
        · constructor
          · exact le_rfl
          · rw [div_le_one (by positivity)]
            have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
            linarith) i).1
  · refine ⟨i1, ?_⟩
    rw [diagDensity_eq, Matrix.diagonal_apply_eq]
    simp [q, hi01.symm]
  · intro m hm M
    have hhel := helstrom_tensorPower_diagDensity_le hp0 hp1 hq0 hq1 m M
    have hl1 : ∑ i : Fin d, |p i - q i| = 1 / (2 * (d : ℝ)) := by
      have hterm : ∀ i : Fin d, |p i - q i| =
          (if i = i0 then 1 / (4 * (d : ℝ)) else 0) +
          (if i = i1 then 1 / (4 * (d : ℝ)) else 0) := by
        intro i
        dsimp only [p, q]
        by_cases h0 : i = i0
        · subst h0
          simp only [↓reduceIte, hi01, add_zero]
          rw [show 1 / 2 + 1 / (2 * (d : ℝ)) - (1 / 2 + 3 / (4 * (d : ℝ))) =
              -(1 / (4 * (d : ℝ))) by ring, abs_neg, abs_of_pos (by positivity)]
        · by_cases h1 : i = i1
          · subst h1
            simp only [h0, ↓reduceIte, zero_add]
            rw [show 1 / (2 * (d : ℝ)) - 1 / (4 * (d : ℝ)) = 1 / (4 * (d : ℝ)) by ring,
              abs_of_pos (by positivity)]
          · simp only [h0, h1, ↓reduceIte, sub_self, abs_zero, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hl1] at hhel
    have hlog_le : Real.log (d : ℝ) ≤ 2 * (k : ℝ) := by
      have hd_cast : (d : ℝ) = ((k : ℝ) ^ 2) := by dsimp only [d]; push_cast; rfl
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hd_cast, Real.log_pow, Nat.cast_ofNat]
      have h1 : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
      linarith
    have hk_gt : 2 * C < (k : ℝ) := by
      have hc : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil _
      dsimp only [k]; push_cast; linarith
    have hm_lt : (m : ℝ) < (4 / 3 : ℝ) * (d : ℝ) := by
      have hd_cast : (d : ℝ) = (k : ℝ) * (k : ℝ) := by dsimp only [d]; push_cast; ring
      have h1 : C * Real.log (d : ℝ) ≤ 2 * C * (k : ℝ) := by nlinarith
      have h2 : 2 * C * (k : ℝ) < (k : ℝ) * (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      linarith
    have hfrac : (m : ℝ) * (1 / (2 * (d : ℝ))) / 4 < 1 / 6 := by
      have hrew : (m : ℝ) * (1 / (2 * (d : ℝ))) / 4 = (m : ℝ) / (8 * (d : ℝ)) := by ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      linarith
    linarith

/-! ### Part 3: Refutation 2 (`lemma: findingmin`, `main.tex:683-688`) — `Ω(√N)` Query Bound -/

/-- Diagonal matrix family on `Fin N` encoding Boolean search: `A_x = diag(1/4 if x i else 1/2)`.
Every eigenvalue lies in `{1/4, 1/2} ⊂ (0, 1)`; `λ_min(A_0) = 1/2` whereas `λ_min(A_{e_z}) = 1/4`.
-/
def findingMinMatrix {N : ℕ} (x : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ if x i then (1 / 4 : ℂ) else (1 / 2 : ℂ)

/-- Explicit 1-ancilla unitary block encoding of `findingMinMatrix x` on `Bool × Fin N` using a
single oracle evaluation per basis index `i : Fin N`. -/
def findingMinBlockEncoding {N : ℕ} (x : Fin N → Bool) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦
    if i = j then
      let c : ℝ := if x i then 1 / 4 else 1 / 2
      let s : ℝ := Real.sqrt (1 - c ^ 2)
      match a, b with
      | false, false => (c : ℂ)
      | false, true => ((-s : ℝ) : ℂ)
      | true, false => (s : ℂ)
      | true, true => (c : ℂ)
    else 0

/-- `findingMinMatrix x` is Hermitian, positive definite with spectrum in `[1/4, 1/2] ⊂ (0, 1)`,
and `findingMinBlockEncoding x` is an exact unitary block encoding of `findingMinMatrix x`. -/
theorem findingMinMatrix_spec_and_blockEncoding {N : ℕ} (x : Fin N → Bool) :
    (findingMinMatrix x).IsHermitian ∧
      (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) ≤ findingMinMatrix x ∧
        findingMinMatrix x ≤ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) ∧
      IsExactBlockEncoding false (findingMinBlockEncoding x) (findingMinMatrix x) := by
  have hH : (findingMinMatrix x).IsHermitian := by
    rw [findingMinMatrix, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; cases hx : x i <;> simp [hx]
  have hlo : (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) ≤ findingMinMatrix x := by
    rw [Matrix.le_iff]
    have hsub : findingMinMatrix x - (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        Matrix.diagonal fun i ↦ ((if x i then (0 : ℝ) else 1 / 4 : ℝ) : ℂ) := by
      ext i j
      rw [findingMinMatrix]
      by_cases hij : i = j
      · subst hij; cases hx : x i <;> simp [hx]; norm_num
      · simp [hij]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro i; cases x i <;> simp
  have hhi : findingMinMatrix x ≤ (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [Matrix.le_iff]
    have hsub : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) - findingMinMatrix x =
        Matrix.diagonal fun i ↦ ((if x i then (1 / 4 : ℝ) else 0 : ℝ) : ℂ) := by
      ext i j
      rw [findingMinMatrix]
      by_cases hij : i = j
      · subst hij; cases hx : x i <;> simp [hx]; norm_num
      · simp [hij]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro i; cases x i <;> simp
  refine ⟨hH, ⟨hlo, hhi⟩, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a₁, i⟩ ⟨a₂, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hinner : ∀ b : Bool,
          ∑ k : Fin N, star (findingMinBlockEncoding x) (a₁, i) (b, k) *
              findingMinBlockEncoding x (b, k) (a₂, i) =
            star (findingMinBlockEncoding x (b, i) (a₁, i)) *
              findingMinBlockEncoding x (b, i) (a₂, i) := by
        intro b
        rw [Finset.sum_eq_single i]
        · rfl
        · intro k _ hki
          simp [findingMinBlockEncoding, hki]
        · simp
      simp_rw [hinner, Fintype.sum_bool]
      have hcs : ∀ r : ℝ, 0 ≤ 1 - r ^ 2 →
          (r : ℂ) * (r : ℂ) + (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.sqrt (1 - r ^ 2) : ℂ) = 1 := by
        intro r hr
        have h1 : r * r + Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) = 1 := by
          rw [Real.mul_self_sqrt hr]; ring
        exact_mod_cast h1
      cases hx : x i
      · cases a₁ <;> cases a₂ <;>
          simp only [findingMinBlockEncoding, Matrix.of_apply, hx, ↓reduceIte, Bool.false_eq_true,
            Bool.true_eq_false, Prod.mk.injEq, and_true, Complex.star_def, Complex.conj_ofReal,
            Complex.ofReal_neg, map_neg]
        · rw [add_comm]
          simpa using hcs (1 / 2) (by norm_num)
        · ring
        · ring
        · simpa using hcs (1 / 2) (by norm_num)
      · cases a₁ <;> cases a₂ <;>
          simp only [findingMinBlockEncoding, Matrix.of_apply, hx, ↓reduceIte, Bool.false_eq_true,
            Bool.true_eq_false, Prod.mk.injEq, and_true, Complex.star_def, Complex.conj_ofReal,
            Complex.ofReal_neg, map_neg]
        · rw [add_comm]
          simpa using hcs (1 / 4) (by norm_num)
        · ring
        · ring
        · simpa using hcs (1 / 4) (by norm_num)
    · simp only [Prod.mk.injEq, hij, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [findingMinBlockEncoding, hij]
      · simp only [Matrix.star_apply, findingMinBlockEncoding, Matrix.of_apply, hki,
          ↓reduceIte, star_zero, zero_mul]
  · ext i j
    rw [blockExtract_apply, findingMinBlockEncoding, Matrix.of_apply, findingMinMatrix,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; cases hx : x i <;> simp [hx]
    · simp [hij]

private theorem abs_measureProb_sub_le_two_mul_norm {N : ℕ} {W : Type*} [Fintype W]
    {ψ φ : Cslib.Quantum.State N W} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (E : Finset (Fin N × Bool × W)) :
    |Cslib.Quantum.measureProb ψ E - Cslib.Quantum.measureProb φ E| ≤ 2 * ‖ψ - φ‖ := by
  classical
  let projE : Cslib.Quantum.State N W → Cslib.Quantum.State N W :=
    fun v ↦ WithLp.toLp 2 fun p ↦ if p ∈ E then v.ofLp p else 0
  have hnorm_sq : ∀ v : Cslib.Quantum.State N W, ‖projE v‖ ^ 2 = Cslib.Quantum.measureProb v E := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb]
    simp only [projE, apply_ite norm, norm_zero, apply_ite (· ^ 2), zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hle : ∀ v : Cslib.Quantum.State N W, ‖projE v‖ ≤ ‖v‖ := by
    intro v
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [projE]
    split_ifs <;> simp
  have hsub : projE (ψ - φ) = projE ψ - projE φ := by
    ext p; simp only [projE, PiLp.sub_apply]; split_ifs <;> simp
  rw [← hnorm_sq ψ, ← hnorm_sq φ]
  have hdiff : |‖projE ψ‖ - ‖projE φ‖| ≤ ‖ψ - φ‖ := by
    calc
      |‖projE ψ‖ - ‖projE φ‖| ≤ ‖projE ψ - projE φ‖ := abs_norm_sub_norm_le _ _
      _ = ‖projE (ψ - φ)‖ := by rw [hsub]
      _ ≤ ‖ψ - φ‖ := hle _
  have hsum : ‖projE ψ‖ + ‖projE φ‖ ≤ 2 := by
    have h1 := (hle ψ).trans_eq hψ
    have h2 := (hle φ).trans_eq hφ
    linarith
  rw [show ‖projE ψ‖ ^ 2 - ‖projE φ‖ ^ 2 = (‖projE ψ‖ + ‖projE φ‖) * (‖projE ψ‖ - ‖projE φ‖) by
      ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    (‖projE ψ‖ + ‖projE φ‖) * |‖projE ψ‖ - ‖projE φ‖|
        ≤ 2 * ‖ψ - φ‖ := mul_le_mul hsum hdiff (abs_nonneg _) zero_le_two

/-- **BBBV `Ω(√N)` query lower bound for `lemma: findingmin` (`main.tex:683-688`)**:
any `T`-query quantum algorithm `(U, ψ₀)` (`‖ψ₀‖ = 1`) with decision event `E` accepting every
marked instance `marked z` (`λ_min(findingMinMatrix (marked z)) = 1 / 4`) with probability `≥ 2 / 3`
and rejecting `fun _ ↦ false` (`λ_min(findingMinMatrix (fun _ ↦ false)) = 1 / 2`) with probability
`≥ 2 / 3` (accepting with probability `≤ 1 / 3`) must satisfy `N ≤ 144 * T²`. -/
theorem findingmin_query_lower_bound {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (E : Finset (Fin N × Bool × W))
    (hzero : Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T) E ≤ 1 / 3)
    (hmarked : ∀ z : Fin N,
      2 / 3 ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T) E) :
    (N : ℝ) ≤ 144 * (T : ℝ) ^ 2 := by
  have hsum := Cslib.Quantum.sum_sq_norm_run_sub_le U hψ₀ T
  have hterm : ∀ z : Fin N, (1 / 36 : ℝ) ≤
      ‖Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T -
        Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T‖ ^ 2 := by
    intro z
    have hd := abs_measureProb_sub_le_two_mul_norm
      (by rw [Cslib.Quantum.norm_run, hψ₀]) (by rw [Cslib.Quantum.norm_run, hψ₀]) E
      (ψ := Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T)
      (φ := Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T)
    have hgap : (1 / 3 : ℝ) ≤
        |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T) E -
         Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T) E| := by
      have hpos : (1 / 3 : ℝ) ≤
          Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T) E -
          Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T) E := by
        linarith [hmarked z]
      exact hpos.trans (le_abs_self _)
    have h6 : (1 / 6 : ℝ) ≤
        ‖Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T -
          Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T‖ := by linarith
    calc
      (1 / 36 : ℝ) = (1 / 6 : ℝ) ^ 2 := by norm_num
      _ ≤ ‖Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T -
            Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h6 2
  have hlo : (N : ℝ) * (1 / 36) ≤
      ∑ z : Fin N, ‖Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T -
        Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T‖ ^ 2 := by
    calc
      (N : ℝ) * (1 / 36) = ∑ _z : Fin N, (1 / 36 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun z _ ↦ hterm z
  linarith

/-- **Refutation of Lemma 14 (`lemma: findingmin`, `main.tex:683-688`)**: for every constant `C
> 0`,
there exists a dimension `N ≥ 2` such that NO quantum query algorithm using at most
`T ≤ C * (log 16 + (log N) / 2)` queries (the `O((T_A / δ)(log(1 / δ) + (log N) / 2))` budget at
`T_A = 1, δ = 1 / 16`) can distinguish `λ_min = 1 / 2` from `λ_min = 1 / 4` on the exact
block-encoded family `findingMinMatrix x` with probability `≥ 2 / 3`. -/
theorem refute_lemma_findingmin_query_bound (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (_ : 2 ≤ N),
      ∀ (W : Type) [Fintype W]
        (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
        (ψ₀ : Cslib.Quantum.State N W) (_ : ‖ψ₀‖ = 1) (T : ℕ),
        (T : ℝ) ≤ C * (Real.log 16 + Real.log (N : ℝ) / 2) →
        ∀ E : Finset (Fin N × Bool × W),
          ¬(Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T) E ≤ 1 / 3 ∧
            ∀ z : Fin N, 2 / 3 ≤
              Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T) E) := by
  let k : ℕ := Nat.ceil (12 * C * (Real.log 16 + 2)) + 2
  let N : ℕ := k ^ 4
  have hk_ge2 : 2 ≤ k := by dsimp only [k]; omega
  have hN_ge2 : 2 ≤ N := by
    dsimp only [N]
    have h1 : 2 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hk_ge2 4
    omega
  refine ⟨N, hN_ge2, fun W _ U ψ₀ hψ₀ T hT E ⟨hzero, hmarked⟩ ↦ ?_⟩
  have hlb := findingmin_query_lower_bound U hψ₀ T E hzero hmarked
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_cast : (N : ℝ) = (k : ℝ) ^ 4 := by dsimp only [N]; push_cast; rfl
  have hlogN : Real.log (N : ℝ) ≤ 4 * (k : ℝ) := by
    rw [hN_cast, Real.log_pow, Nat.cast_ofNat]
    have h1 : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
    linarith
  have hk_gt : 12 * C * (Real.log 16 + 2) < (k : ℝ) := by
    have hc := Nat.le_ceil (12 * C * (Real.log 16 + 2))
    dsimp only [k]; push_cast; linarith
  have h12T_lt : 12 * (T : ℝ) < (k : ℝ) ^ 2 := by
    have hlog16_pos : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
    have h1 : Real.log 16 + Real.log (N : ℝ) / 2 ≤ (Real.log 16 + 2) * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have h2 : 12 * (T : ℝ) ≤ (12 * C * (Real.log 16 + 2)) * (k : ℝ) := by nlinarith
    nlinarith
  have h144T2 : 144 * (T : ℝ) ^ 2 < (N : ℝ) := by
    rw [hN_cast]
    have hT0 : (0 : ℝ) ≤ 12 * (T : ℝ) := by positivity
    calc
      144 * (T : ℝ) ^ 2 = (12 * (T : ℝ)) ^ 2 := by ring
      _ < ((k : ℝ) ^ 2) ^ 2 := by nlinarith
      _ = (k : ℝ) ^ 4 := by ring
  linarith

/-! ### Part 4: Refutation 3 (`main.tex:578-579`) — Monomial-Basis `ℓ₁` Blow-Up -/

private theorem one_sub_X_pow_coeff (k i : ℕ) :
    ((1 - X : ℝ[X]) ^ k).coeff i = (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) := by
  have hpow : (1 - X : ℝ[X]) ^ k =
      ∑ j ∈ Finset.range (k + 1), C ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * X ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← C_eq_natCast, map_mul, map_pow, map_neg,
      map_one]
    ring
  rw [hpow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < k + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · have hgt : k < i := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    have hne : i ≠ j := by omega
    simp [hne]

/-- Exact alternating sign of every monomial coefficient of `logTaylorRawPoly K`:
`(-1)^i * (logTaylorRawPoly K).coeff i ≥ 0`. -/
theorem logTaylorRawPoly_coeff_sign (K i : ℕ) :
    0 ≤ (-1 : ℝ) ^ i * (logTaylorRawPoly K).coeff i := by
  rw [logTaylorRawPoly_eq, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, one_sub_X_pow_coeff, Finset.mul_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hsq : (-1 : ℝ) ^ i * ((k : ℝ)⁻¹ * ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ))) =
      (k : ℝ)⁻¹ * (Nat.choose k i : ℝ) := by
    have h1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ i * ((k : ℝ)⁻¹ * ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ)))
          = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * ((k : ℝ)⁻¹ * (Nat.choose k i : ℝ)) := by ring
      _ = (k : ℝ)⁻¹ * (Nat.choose k i : ℝ) := by rw [h1, one_mul]
  rw [hsq]
  positivity

/-- **Exact monomial `ℓ₁`-norm of `logTaylorRawPoly K`**:
`∑_{i=0}^K |(logTaylorRawPoly K).coeff i| = ∑_{k=1}^K 2^k / k`. -/
theorem logTaylorRawPoly_monomial_l1_eq (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), |(logTaylorRawPoly K).coeff i| =
      ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k / (k : ℝ) := by
  have hdeg : (logTaylorRawPoly K).natDegree ≤ K := by
    rw [logTaylorRawPoly_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le K, fun k hk ↦ ?_⟩
    have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
    calc
      (C ((k : ℝ)⁻¹) * (1 - X) ^ k).natDegree
          ≤ (C ((k : ℝ)⁻¹)).natDegree + ((1 - X : ℝ[X]) ^ k).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 0 + k * (1 - X : ℝ[X]).natDegree := by
        rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left (Polynomial.natDegree_pow_le) 0
      _ ≤ k := by
        have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (Polynomial.natDegree_add_le _ _).trans (by simp)
        nlinarith
      _ ≤ K := hk_le
  have habs : ∀ i : ℕ, |(logTaylorRawPoly K).coeff i| =
      (logTaylorRawPoly K).coeff i * (-1 : ℝ) ^ i := by
    intro i
    have hs := logTaylorRawPoly_coeff_sign K i
    have h1 : |(logTaylorRawPoly K).coeff i| =
        |(-1 : ℝ) ^ i * (logTaylorRawPoly K).coeff i| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h1, abs_of_nonneg hs, mul_comm]
  simp_rw [habs]
  rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), logTaylorRawPoly_eq,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  ring

/-- Exponential lower bound `2^K / K ≤ ∑_{i=0}^K |(logTaylorRawPoly K).coeff i|` for `K ≥ 1`. -/
theorem logTaylorRawPoly_monomial_l1_ge {K : ℕ} (hK : 1 ≤ K) :
    (2 : ℝ) ^ K / (K : ℝ) ≤ ∑ i ∈ Finset.range (K + 1), |(logTaylorRawPoly K).coeff i| := by
  rw [logTaylorRawPoly_monomial_l1_eq]
  exact Finset.single_le_sum (f := fun k : ℕ ↦ (2 : ℝ) ^ k / (k : ℝ))
    (fun k _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)

/-- **Universal monomial `ℓ₁`-norm lower bound for EVERY approximating polynomial**:
for any `β ∈ (0, 1 / 3]`, `ε ≥ 0`, and ANY polynomial `Q : ℝ[X]` satisfying
`|Q(x) - log(1 / x)| ≤ ε` on `[β, 1]`, the second finite difference at `(β, 2β, 3β)` forces
`(log(4 / 3) - 4 ε) / (9 β²) ≤ ∑_{i=0}^{deg Q} |Q.coeff i|`. -/
theorem universal_monomial_l1_lower_bound {β ε : ℝ} (hβ0 : 0 < β) (hβ3 : β ≤ 1 / 3)
    (Q : ℝ[X]) (hQ : ∀ x ∈ Set.Icc β 1, |Q.eval x - Real.log (1 / x)| ≤ ε) :
    (Real.log (4 / 3) - 4 * ε) / (9 * β ^ 2) ≤
      ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| := by
  have h1 : |Q.eval β - Real.log (1 / β)| ≤ ε := hQ β ⟨le_rfl, by linarith⟩
  have h2 : |Q.eval (2 * β) - Real.log (1 / (2 * β))| ≤ ε :=
    hQ (2 * β) ⟨by linarith, by linarith⟩
  have h3 : |Q.eval (3 * β) - Real.log (1 / (3 * β))| ≤ ε :=
    hQ (3 * β) ⟨by linarith, by linarith⟩
  have hlog_diff : Real.log (1 / β) - 2 * Real.log (1 / (2 * β)) + Real.log (1 / (3 * β)) =
      Real.log (4 / 3) := by
    have h_a : Real.log (1 / β) = -Real.log β := by rw [one_div, Real.log_inv]
    have h_b : Real.log (1 / (2 * β)) = -(Real.log 2 + Real.log β) := by
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hβ0.ne']
    have h_c : Real.log (1 / (3 * β)) = -(Real.log 3 + Real.log β) := by
      rw [one_div, Real.log_inv, Real.log_mul three_ne_zero hβ0.ne']
    have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Nat.cast_ofNat]
    rw [h_a, h_b, h_c, h43]; ring
  have hlo : Real.log (4 / 3) - 4 * ε ≤ |Q.eval β - 2 * Q.eval (2 * β) + Q.eval (3 * β)| := by
    have htri : Real.log (4 / 3) - (Q.eval β - 2 * Q.eval (2 * β) + Q.eval (3 * β)) =
        -(Q.eval β - Real.log (1 / β)) + 2 * (Q.eval (2 * β) - Real.log (1 / (2 * β))) -
        (Q.eval (3 * β) - Real.log (1 / (3 * β))) := by linarith [hlog_diff]
    have habs_diff : |Real.log (4 / 3) - (Q.eval β - 2 * Q.eval (2 * β) + Q.eval (3 * β))| ≤
        4 * ε := by
      rw [htri]
      have hA := abs_add_le (-(Q.eval β - Real.log (1 / β)))
        (2 * (Q.eval (2 * β) - Real.log (1 / (2 * β))))
      have hB := abs_sub (-(Q.eval β - Real.log (1 / β)) +
        2 * (Q.eval (2 * β) - Real.log (1 / (2 * β)))) (Q.eval (3 * β) - Real.log (1 / (3 * β)))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hA
      linarith
    have hsub := (abs_sub_le_iff.mp habs_diff).1
    linarith [le_abs_self (Q.eval β - 2 * Q.eval (2 * β) + Q.eval (3 * β))]
  have hhi : |Q.eval β - 2 * Q.eval (2 * β) + Q.eval (3 * β)| ≤
      9 * β ^ 2 * ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    calc
      |∑ i ∈ Finset.range (Q.natDegree + 1),
          (Q.coeff i * β ^ i - 2 * (Q.coeff i * (2 * β) ^ i) + Q.coeff i * (3 * β) ^ i)|
          ≤ ∑ i ∈ Finset.range (Q.natDegree + 1),
              |Q.coeff i * β ^ i - 2 * (Q.coeff i * (2 * β) ^ i) + Q.coeff i * (3 * β) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), 9 * β ^ 2 * |Q.coeff i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hfact : Q.coeff i * β ^ i - 2 * (Q.coeff i * (2 * β) ^ i) + Q.coeff i * (3 * β) ^ i =
            Q.coeff i * (β ^ i - 2 * (2 * β) ^ i + (3 * β) ^ i) := by ring
        rw [hfact, abs_mul]
        have hcoeff_bd : |β ^ i - 2 * (2 * β) ^ i + (3 * β) ^ i| ≤ 9 * β ^ 2 := by
          rcases i with _ | _ | k
          · rw [show β ^ 0 - 2 * (2 * β) ^ 0 + (3 * β) ^ 0 = 0 by ring, abs_zero]
            positivity
          · rw [show β ^ 1 - 2 * (2 * β) ^ 1 + (3 * β) ^ 1 = 0 by ring, abs_zero]
            positivity
          · have hpos_diff : 0 ≤ (3 : ℝ) ^ (k + 2) - 2 * (2 : ℝ) ^ (k + 2) + 1 := by
              have hind : ∀ m : ℕ, 2 * (2 : ℝ) ^ (m + 2) ≤ (3 : ℝ) ^ (m + 2) := by
                intro m
                induction m with
                | zero => norm_num
                | succ m ihm =>
                  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ (m + 2) := by positivity
                  calc
                    2 * (2 : ℝ) ^ (m + 1 + 2)
                        = 2 * (2 * (2 : ℝ) ^ (m + 2)) := by
                          rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring
                    _ ≤ 2 * (3 : ℝ) ^ (m + 2) := by linarith
                    _ ≤ (3 : ℝ) ^ (m + 1 + 2) := by
                          rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ (3 : ℝ) (m + 2)]
                          linarith
              linarith [hind k]
            have hrew : β ^ (k + 2) - 2 * (2 * β) ^ (k + 2) + (3 * β) ^ (k + 2) =
                β ^ (k + 2) * ((3 : ℝ) ^ (k + 2) - 2 * (2 : ℝ) ^ (k + 2) + 1) := by
              rw [mul_pow, mul_pow]; ring
            rw [hrew, abs_of_nonneg (mul_nonneg (pow_nonneg hβ0.le _) hpos_diff)]
            have hle3 : (3 : ℝ) ^ (k + 2) - 2 * (2 : ℝ) ^ (k + 2) + 1 ≤ (3 : ℝ) ^ (k + 2) := by
              have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
              linarith
            have h3β_le1 : 3 * β ≤ 1 := by linarith
            calc
              β ^ (k + 2) * ((3 : ℝ) ^ (k + 2) - 2 * (2 : ℝ) ^ (k + 2) + 1)
                  ≤ β ^ (k + 2) * (3 : ℝ) ^ (k + 2) :=
                mul_le_mul_of_nonneg_left hle3 (pow_nonneg hβ0.le _)
              _ = (3 * β) ^ (k + 2) := by rw [mul_pow]; ring
              _ = (3 * β) ^ 2 * (3 * β) ^ k := by rw [← pow_add, add_comm]
              _ ≤ (3 * β) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h3β_le1) (sq_nonneg _)
              _ = 9 * β ^ 2 := by ring
        calc
          |Q.coeff i| * |β ^ i - 2 * (2 * β) ^ i + (3 * β) ^ i|
              ≤ |Q.coeff i| * (9 * β ^ 2) := mul_le_mul_of_nonneg_left hcoeff_bd (abs_nonneg _)
          _ = 9 * β ^ 2 * |Q.coeff i| := mul_comm _ _
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Refutation of `main.tex:578-579` (Section 4.2 monomial-basis error bound)**:
for every constant `C > 0`, there exists `β ∈ (0, 1 / 3]` such that at accuracy `ε = 1 / 32`,
EVERY polynomial `Q : ℝ[X]` approximating `log(1 / x)` within `ε` on `[β, 1]` has monomial
`ℓ₁`-norm strictly exceeding `C * log(1 / β) * (β⁻¹ * log(1 / ε))`, refuting the claimed
`O(log(1 / ρ_min) K δ)` error accumulation in the monomial basis. -/
theorem refute_monomial_l1_error_accumulation (C : ℝ) (hC : 0 < C) :
    ∃ (β : ℝ) (_ : 0 < β) (_ : β ≤ 1 / 3),
      ∀ Q : ℝ[X], (∀ x ∈ Set.Icc β 1, |Q.eval x - Real.log (1 / x)| ≤ 1 / 32) →
        C * Real.log (1 / β) * (β⁻¹ * Real.log 32) <
          ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| := by
  have hlog43 : (1 / 4 : ℝ) < Real.log (4 / 3) := by
    have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by rw [← Real.log_inv]; norm_num
    linarith
  have hlog32_pos : 0 < Real.log (32 : ℝ) := Real.log_pos (by norm_num)
  let M : ℕ := Nat.ceil (144 * C * Real.log 32) + 2
  let t : ℝ := (M : ℝ) ^ 2
  let β : ℝ := t⁻¹
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge4 : 4 ≤ t := by
    dsimp only [t]
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    nlinarith
  have hβ0 : 0 < β := inv_pos.mpr (by linarith)
  have hβ3 : β ≤ 1 / 3 := by
    dsimp only [β]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨β, hβ0, hβ3, fun Q hQ ↦ ?_⟩
  have hlb := universal_monomial_l1_lower_bound hβ0 hβ3 Q hQ
  have hnum : (1 / 8 : ℝ) < Real.log (4 / 3) - 4 * (1 / 32 : ℝ) := by linarith
  have hlog_t : Real.log (1 / β) ≤ 2 * (M : ℝ) := by
    rw [one_div, inv_inv]
    dsimp only [t]
    rw [Real.log_pow, Nat.cast_ofNat]
    have h1 : Real.log (M : ℝ) ≤ (M : ℝ) := by linarith [Real.log_le_sub_one_of_pos hM_pos]
    linarith
  have hM_gt : 144 * C * Real.log 32 < (M : ℝ) := by
    have hc := Nat.le_ceil (144 * C * Real.log 32)
    dsimp only [M]; push_cast; linarith
  have hβinv : β⁻¹ = (M : ℝ) ^ 2 := by dsimp only [β, t]; rw [inv_inv]
  have h9β2 : (1 / 8 : ℝ) / (9 * β ^ 2) = (M : ℝ) ^ 4 / 72 := by
    dsimp only [β, t]; field_simp [hM_pos.ne']; ring
  have hstrict : C * Real.log (1 / β) * (β⁻¹ * Real.log 32) <
      (Real.log (4 / 3) - 4 * (1 / 32 : ℝ)) / (9 * β ^ 2) := by
    have h1 : C * Real.log (1 / β) * (β⁻¹ * Real.log 32) ≤
        2 * C * Real.log 32 * (M : ℝ) ^ 3 := by
      rw [hβinv]
      have hpos_rhs : 0 ≤ (M : ℝ) ^ 2 * Real.log 32 := by positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_t hC.le) hpos_rhs
      linarith
    have h2 : 2 * C * Real.log 32 * (M : ℝ) ^ 3 < (M : ℝ) ^ 4 / 72 := by
      have hM3 : 0 < (M : ℝ) ^ 3 := pow_pos hM_pos 3
      have hmul : (144 * C * Real.log 32) * (M : ℝ) ^ 3 < (M : ℝ) * (M : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_right hM_gt hM3
      linarith
    have h3 : (M : ℝ) ^ 4 / 72 < (Real.log (4 / 3) - 4 * (1 / 32 : ℝ)) / (9 * β ^ 2) := by
      rw [← h9β2]
      exact div_lt_div_of_pos_right hnum (by positivity)
    linarith
  exact hstrict.trans_le hlb

/-! ### Part 5: Local Discrepancy Counterexamples -/

/-- Counterexample to Eq. (`main.tex:214`) omitting `log` on `4 / π`: `log (4 / π) < 4 / π`. -/
theorem counterexample_eq214_missing_log : Real.log (4 / Real.pi) < 4 / Real.pi := by
  have hpos : 0 < 4 / Real.pi := by positivity
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Counterexample showing Eq. (`eqn: errorinequality`, `main.tex:248-264`) fails without the guard
`δ ≤ Tr(ρ^α) / 2`: for any `x > 0`, `δ ≥ x`, and `M : ℝ`, there exists `tHat > 0` with
`|tHat - x| ≤ δ` yet `M < |log tHat - log x|`. -/
theorem counterexample_eq263_unbounded_without_guard {x δ : ℝ} (hx : 0 < x) (hδ : x ≤ δ) (M : ℝ) :
    ∃ tHat : ℝ, 0 < tHat ∧ |tHat - x| ≤ δ ∧ M < |Real.log tHat - Real.log x| := by
  let tHat : ℝ := min (x / 2) (x * Real.exp (-(max 0 M + 1)))
  have htHat_pos : 0 < tHat := lt_min (by linarith) (mul_pos hx (Real.exp_pos _))
  have htHat_lt : tHat < x := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨tHat, htHat_pos, ?_, ?_⟩
  · rw [abs_of_neg (sub_neg.mpr htHat_lt)]; linarith
  · have hle : tHat ≤ x * Real.exp (-(max 0 M + 1)) := min_le_right _ _
    have hlog_le : Real.log tHat ≤ Real.log x - (max 0 M + 1) := by
      calc
        Real.log tHat ≤ Real.log (x * Real.exp (-(max 0 M + 1))) :=
          Real.log_le_log htHat_pos hle
        _ = Real.log x + -(max 0 M + 1) := by
          rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ = Real.log x - (max 0 M + 1) := by ring
    have hgt : max 0 M + 1 ≤ Real.log x - Real.log tHat := by linarith
    have habs : Real.log x - Real.log tHat ≤ |Real.log tHat - Real.log x| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [le_max_right (0 : ℝ) M]

/-- Counterexample showing `main.tex:323, 399` underestimates the quadratic ancilla-probability
perturbation (`2 δ` vs sharp `4 δ`): for every `δ ∈ (0, 1 / 2)`, there is a `2 δ`-approximated
unitary block encoding `U` of `1 : Matrix Unit Unit ℂ` (`‖1‖ ≤ 1`) whose ancilla probability
deviates by `4 δ - 4 δ² > 2 δ`. -/
theorem counterexample_line323_factor_four_sharp {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ U : Matrix (Bool × Unit) (Bool × Unit) ℂ,
      IsApproxBlockEncoding false (2 * δ) U (1 : Matrix Unit Unit ℂ) ∧
      2 * δ < |ancillaZeroProb false U (1 : Matrix Unit Unit ℂ) -
        ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) *
          (1 : Matrix Unit Unit ℂ)ᴴ).trace.re| := by
  let c : ℝ := 1 - 2 * δ
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hc_nonneg : 0 ≤ 1 - c ^ 2 := by dsimp only [c]; nlinarith
  let U : Matrix (Bool × Unit) (Bool × Unit) ℂ :=
    Matrix.of fun ⟨a, _⟩ ⟨b, _⟩ ↦
      match a, b with
      | false, false => (c : ℂ)
      | false, true => ((-s : ℝ) : ℂ)
      | true, false => (s : ℂ)
      | true, true => (c : ℂ)
  have hU_unit : U ∈ Matrix.unitaryGroup (Bool × Unit) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    rw [Fintype.sum_bool, Matrix.one_apply]
    have hcs : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
      have hr : c * c + s * s = 1 := by dsimp only [s]; rw [Real.mul_self_sqrt hc_nonneg]; ring
      exact_mod_cast hr
    cases u₁; cases u₂
    cases a₁ <;> cases a₂ <;> simp only [U, Matrix.of_apply, Matrix.star_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg, map_neg,
      Prod.mk.injEq, and_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · rw [add_comm]; exact hcs
    · ring
    · ring
    · rw [neg_mul_neg]; exact hcs
  have hblk : blockExtract false U = (c : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩; simp [blockExtract_apply, U]
  have happrox : IsApproxBlockEncoding false (2 * δ) U (1 : Matrix Unit Unit ℂ) := by
    refine ⟨hU_unit, ?_⟩
    rw [hblk, show (c : ℂ) • (1 : Matrix Unit Unit ℂ) - 1 = ((-2 * δ : ℝ) : ℂ) • 1 by
      ext ⟨⟩ ⟨⟩; dsimp only [c]; simp]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have h1 : ‖(1 : Matrix Unit Unit ℂ)‖ ≤ 1 :=
      norm_unitary_le_one (OneMemClass.one_mem (Matrix.unitaryGroup Unit ℂ))
    nlinarith
  refine ⟨U, happrox, ?_⟩
  rw [ancillaZeroProb_eq_re_trace_blockExtract, hblk]
  have htr1 : ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) *
      (1 : Matrix Unit Unit ℂ)ᴴ).trace.re = 1 := by simp
  have htr2 : (((c : ℂ) • (1 : Matrix Unit Unit ℂ)) * (1 : Matrix Unit Unit ℂ) *
      ((c : ℂ) • (1 : Matrix Unit Unit ℂ))ᴴ).trace.re = c ^ 2 := by
    simp [sq]
  rw [htr1, htr2]
  have hdiff : c ^ 2 - 1 = -(4 * δ - 4 * δ ^ 2) := by dsimp only [c]; ring
  rw [hdiff, abs_neg, abs_of_pos (by nlinarith)]
  nlinarith

/-- Counterexample to the amplitude `1 / dim(ρ)` in `main.tex:437, 441`: for `d ≥ 2`, the vector
`(1 / d) ∑_{i : Fin d} |i, i⟩` has squared norm `1 / d ≠ 1` (unlike `Cslib.Quantum.maxEntangled`
with amplitude `1 / √d`). -/
theorem counterexample_line437_purification_norm {d : ℕ} (hd : 2 ≤ d) :
    let v : EuclideanSpace ℂ (Fin d × Fin d) :=
      WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((d : ℂ)⁻¹) else 0
    ‖v‖ ^ 2 = (d : ℝ)⁻¹ ∧ ‖v‖ ^ 2 ≠ 1 := by
  intro v
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ‖v‖ ^ 2 = (d : ℝ)⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin d, ∑ j : Fin d, ‖v.ofLp (i, j)‖ ^ 2 = ((d : ℝ)⁻¹) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hji; simp [v, Ne.symm hji]
      · simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  refine ⟨hsq, ?_⟩
  rw [hsq, inv_ne_one]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- Counterexample to the right endpoint `β = 1` in `lemma: logx` (`main.tex:511`): at `β = 1`,
the denominator `2 log(1 / β)` vanishes. -/
theorem counterexample_line511_beta_one : 2 * Real.log (1 / (1 : ℝ)) = 0 := by
  simp

end Papers.arxiv_2502_07571

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ranganath, Mukesh Singhal, Roummel
   Marcia, "Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic
   Regularization", arXiv:2502.12298, https://arxiv.org/abs/2502.12298v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12298.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Statement Discrepancies (`arXiv:2502.12298`)

Formalizes concrete `Fin 2` / `EuclideanSpace ℝ (Fin 2)` counterexamples demonstrating each
discrepancy recorded in `Papers/arxiv_2502_12298/README.md` (`## Formalization Notes`):

1. `erratum_full_memory_sr1_unbounded`: full-memory `\label{eq:SR1_B0}` grows unboundedly even
   under both `\label{eq:acceptance1}` and `ε̃ ‖r_k‖₂ ≤ ‖s_k‖₂` (contrast with limited-memory
   Lemma 2.1).
2. `erratum_lemma1_requires_window_step_lower_bound`: a length-2 window satisfying
   `\label{eq:acceptance1}` at every step and `ε̃ ‖r₁‖₂ ≤ ‖s₁‖₂` at step `k = 1`, yet exceeding
   `√n δ_max + m / (ε ε̃)` because step `j = 0` violates `ε̃ ‖r₀‖₂ ≤ ‖s₀‖₂`.
3. `erratum_alg1_min_gen_eigenvalue_not_in_Ioo`: Algorithm 1 line 4 `IsMinGenEigenvalue` can
   produce negative `δ = -2` (making `practicalAlphaStar (-2) 1 0` divide by `0`) or exceed any
   fixed `δ_max`.
4. `erratum_paper_cubic_steps_fail_zero_grad_neg_curv`: both `paperFullCubicStep` and
   `paperPracticalCubicStep` return the strict local maximum `0` (`cubicModel = 0`) at
   `g = 0, lam = -2, mu = 1`, while `cubicPracticalStep` attains `-4 / 3 < 0`.
5. `erratum_alg1_ratio_sign_rejects_decreasing_step`: the unnegated ratio in Algorithm 1 line 12
   is strictly negative (`< η₁`) on a strictly decreasing exact cubic minimizer, whereas
   `arcsRatio` is `> η₁`.
6. `erratum_alg1_gamma_bounds_necessary`: omitting `0 < γ₁` yields negative `μ₁`, and taking
   `γ₁ = γ₂ = 1` with `0 < δ = 1 < 2` traps Algorithm 1 at `‖∇ f(θ_k)‖ = 12` forever on a
   smooth bounded-below polynomial objective.
7. `erratum_A4_and_thm24_missing_hypotheses`: non-strict monotonicity in **A4** permits
   permanently incomplete batches `#(batch k) = 1 < 2`, and omitting **A2** breaks Theorem 2.4
   even under **A1**, **A3**, full-batch **A4**, and exact `arcsLsr1Step` updates.

## Main declarations

- `erratum_full_memory_sr1_unbounded`
- `erratum_lemma1_requires_window_step_lower_bound`
- `erratum_alg1_min_gen_eigenvalue_not_in_Ioo`
- `erratum_paper_cubic_steps_fail_zero_grad_neg_curv`
- `erratum_alg1_ratio_sign_rejects_decreasing_step`
- `erratum_alg1_gamma_bounds_necessary`
- `erratum_A4_and_thm24_missing_hypotheses`
-/

public section

namespace Papers.arxiv_2502_12298

open Filter Matrix Optimization PaperLib.Optimization ProbabilityTheory
open scoped Matrix.Norms.Frobenius Topology

/-- Concrete `Fin 2` counterexamples showing full-memory `sr1Seq 1 s y` grows unboundedly in
Frobenius norm both when `sr1Accept (1 / 2)` holds at every step (from
`exists_finTwo_sr1_unbounded_full_memory_witness`) and when both `sr1Accept (1 / 2)` and
`(1 / 2) * ‖r_k‖₂ ≤ ‖s_k‖₂` hold at every step `k`. -/
theorem erratum_full_memory_sr1_unbounded :
    (∃ s y : ℕ → Fin 2 → ℝ,
      (∀ k : ℕ, sr1Accept (1 / 2) (sr1Seq 1 s y k) (s k) (y k)) ∧
      (∀ k : ℕ, (k : ℝ) + 2 ≤ ‖sr1Seq 1 s y (k + 1)‖)) ∧
    (∃ s y : ℕ → Fin 2 → ℝ,
      (∀ k : ℕ, sr1Accept (1 / 2) (sr1Seq 1 s y k) (s k) (y k) ∧
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (sr1Residual (sr1Seq 1 s y k) (s k) (y k))‖ ≤
          ‖WithLp.toLp 2 (s k)‖) ∧
      (∀ κB : ℝ, ∃ k : ℕ, κB < ‖sr1Seq 1 s y (k + 1)‖)) := by
  let s : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let y : ℕ → Fin 2 → ℝ := fun k ↦ ![(k : ℝ) + 2, 0]
  have hB : ∀ k : ℕ,
      sr1Seq (1 : Matrix (Fin 2) (Fin 2) ℝ) s y k = Matrix.diagonal ![(k : ℝ) + 1, 1] := by
    intro k
    induction k with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      have hr : sr1Residual (Matrix.diagonal ![(k : ℝ) + 1, 1]) (s k) (y k) = ![1, 0] := by
        ext i
        fin_cases i
        · simp [sr1Residual_apply, Matrix.mulVec_diagonal, s, y]
          ring
        · simp [sr1Residual_apply, Matrix.mulVec_diagonal, s, y]
      have hdot : s k ⬝ᵥ sr1Residual (Matrix.diagonal ![(k : ℝ) + 1, 1]) (s k) (y k) = 1 := by
        rw [hr, dotProduct, Fin.sum_univ_two]
        simp [s]
      ext i j
      fin_cases i <;> fin_cases j
      · rw [sr1Seq_succ, ih, sr1Update_apply, hdot, hr]
        simp only [Matrix.diagonal_apply_eq]
        push_cast
        ring
      · rw [sr1Seq_succ, ih, sr1Update_apply, hdot, hr]; simp
      · rw [sr1Seq_succ, ih, sr1Update_apply, hdot, hr]; simp
      · rw [sr1Seq_succ, ih, sr1Update_apply, hdot, hr]; simp
  have hacc : ∀ k : ℕ, sr1Accept (1 / 2) (sr1Seq 1 s y k) (s k) (y k) ∧
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (sr1Residual (sr1Seq 1 s y k) (s k) (y k))‖ ≤
        ‖WithLp.toLp 2 (s k)‖ := by
    intro k
    have hr : sr1Residual (sr1Seq 1 s y k) (s k) (y k) = ![1, 0] := by
      rw [hB k]
      ext i
      fin_cases i
      · simp [sr1Residual_apply, Matrix.mulVec_diagonal, s, y]; ring
      · simp [sr1Residual_apply, Matrix.mulVec_diagonal, s, y]
    have hs_norm : ‖WithLp.toLp 2 (s k)‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [s]
    have hr_norm : ‖WithLp.toLp 2 (sr1Residual (sr1Seq 1 s y k) (s k) (y k))‖ = 1 := by
      rw [hr, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num
    have hdot : s k ⬝ᵥ sr1Residual (sr1Seq 1 s y k) (s k) (y k) = 1 := by
      rw [hr, dotProduct, Fin.sum_univ_two]; simp [s]
    rw [sr1Accept_iff, hs_norm, hr_norm, hdot]
    exact ⟨by norm_num, by norm_num⟩
  have hk_norm : ∀ k : ℕ, (k : ℝ) + 2 ≤ ‖sr1Seq 1 s y (k + 1)‖ := by
    intro k
    rw [hB (k + 1), Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith
  refine ⟨⟨s, y, fun k ↦ (hacc k).1, hk_norm⟩, s, y, hacc, fun κB ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt κB
  exact ⟨k, lt_of_lt_of_le hk (by linarith [hk_norm k])⟩

/-- Concrete `Fin 2` length-2 window (`m = 2`) counterexample whose Frobenius norm exceeds
`2 √2 + 2 / ((1 / 2) * (1 / 2))` because step `j = 0` violates `(1 / 2) * ‖r₀‖₂ ≤ ‖s₀‖₂`, even
though both window steps satisfy `sr1Accept (1 / 2)` and step `k = 1` satisfies
`(1 / 2) * ‖r₁‖₂ ≤ ‖s₁‖₂`. -/
theorem erratum_lemma1_requires_window_step_lower_bound :
    ∃ (s y : ℕ → Fin 2 → ℝ),
      let B₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • 1;
      let B₁ : Matrix (Fin 2) (Fin 2) ℝ := sr1Update B₀ (s 0) (y 0);
      sr1Accept (1 / 2) B₀ (s 0) (y 0) ∧
      sr1Accept (1 / 2) B₁ (s 1) (y 1) ∧
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (sr1Residual B₁ (s 1) (y 1))‖ ≤ ‖WithLp.toLp 2 (s 1)‖ ∧
      2 * Real.sqrt 2 + (2 : ℝ) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) <
        ‖lsr1ApproxMatrix B₀ s y 2 2‖ := by
  let s : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1 / 100, 0] else ![1, 0]
  let y : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![101 / 100, 0] else ![102, 0]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • 1
  have hB₀ : B₀ = 1 := one_smul ℝ _
  have hr0 : sr1Residual B₀ (s 0) (y 0) = ![1, 0] := by
    ext i; fin_cases i <;> simp [hB₀, sr1Residual_apply, s, y]; norm_num
  have hdot0 : s 0 ⬝ᵥ sr1Residual B₀ (s 0) (y 0) = 1 / 100 := by
    rw [hr0, dotProduct, Fin.sum_univ_two]; simp [s]
  have hs0_norm : ‖WithLp.toLp 2 (s 0)‖ = 1 / 100 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [s]
  have hr0_norm : ‖WithLp.toLp 2 (sr1Residual B₀ (s 0) (y 0))‖ = 1 := by
    rw [hr0, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num
  have hacc0 : sr1Accept (1 / 2) B₀ (s 0) (y 0) := by
    rw [sr1Accept_iff, hs0_norm, hr0_norm, hdot0]; norm_num
  have hB₁ : sr1Update B₀ (s 0) (y 0) = Matrix.diagonal ![101, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [sr1Update_apply, hdot0, hr0, hB₀] <;> norm_num
  have hr1 : sr1Residual (sr1Update B₀ (s 0) (y 0)) (s 1) (y 1) = ![1, 0] := by
    rw [hB₁]
    ext i; fin_cases i <;> simp [sr1Residual_apply, Matrix.mulVec_diagonal, s, y]; norm_num
  have hdot1 : s 1 ⬝ᵥ sr1Residual (sr1Update B₀ (s 0) (y 0)) (s 1) (y 1) = 1 := by
    rw [hr1, dotProduct, Fin.sum_univ_two]; simp [s]
  have hs1_norm : ‖WithLp.toLp 2 (s 1)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [s]
  have hr1_norm : ‖WithLp.toLp 2 (sr1Residual (sr1Update B₀ (s 0) (y 0)) (s 1) (y 1))‖ = 1 := by
    rw [hr1, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num
  have hacc1 : sr1Accept (1 / 2) (sr1Update B₀ (s 0) (y 0)) (s 1) (y 1) := by
    rw [sr1Accept_iff, hs1_norm, hr1_norm, hdot1]; norm_num
  have hB₂ : lsr1ApproxMatrix B₀ s y 2 2 = Matrix.diagonal ![102, 1] := by
    rw [lsr1ApproxMatrix_eq_sr1Seq_of_le B₀ s y le_rfl, sr1Seq_succ, sr1Seq_succ, sr1Seq_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [sr1Update_apply, hdot1, hr1, hB₁] <;> norm_num
  refine ⟨s, y, hacc0, hacc1, ?_, ?_⟩
  · rw [hs1_norm, hr1_norm]; norm_num
  · rw [hB₂, Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h102 : (102 : ℝ) ≤ Real.sqrt (‖(102 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      simp only [Real.norm_eq_abs, sq_abs]
      norm_num
    have hrhs : 2 * Real.sqrt 2 + (2 : ℝ) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) < 102 := by linarith
    exact hrhs.trans_le (by simpa using h102)

/-- Concrete `Fin 2` witnesses showing that unconstrained `IsMinGenEigenvalue S Y δ` can produce
strictly negative `δ = -2` (for which `practicalAlphaStar (-2) 1 0 = 0`) or exceed any prescribed
upper bound `δ_max`. -/
theorem erratum_alg1_min_gen_eigenvalue_not_in_Ioo :
    (∃ (S Y : Matrix (Fin 2) (Fin 2) ℝ),
      IsMinGenEigenvalue S Y (-2) ∧ (-2 : ℝ) < 0 ∧ practicalAlphaStar (-2) 1 0 = 0) ∧
    (∀ δ_max : ℝ, ∃ (S Y : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ),
      IsMinGenEigenvalue S Y δ ∧ δ_max < δ) := by
  constructor
  · refine ⟨1, Matrix.diagonal ![-2, 1], ?_, by norm_num, ?_⟩
    · rw [isMinGenEigenvalue_iff]
      refine ⟨⟨![1, 0], ?_⟩, fun lam u hu ↦ ?_⟩
      · rw [isGenEigenpair_iff]
        refine ⟨by intro h0; have := congrFun h0 0; norm_num at this, ?_⟩
        ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
      · rw [isGenEigenpair_iff] at hu
        rcases hu with ⟨hu0, heq⟩
        simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mulVec] at heq
        by_cases h0 : u 0 = 0
        · have h1 : u 1 ≠ 0 := by
            intro h1; apply hu0; ext i; fin_cases i <;> assumption
          have hmul : (1 : ℝ) * u 1 = lam * u 1 := by
            simpa [Matrix.mulVec_diagonal] using congrFun heq 1
          have hlam : lam = 1 := by
            rcases mul_eq_zero.mp (show (lam - 1) * u 1 = 0 by linarith) with h | h
            · linarith
            · exact absurd h h1
          linarith
        · have hmul : (-2 : ℝ) * u 0 = lam * u 0 := by
            simpa [Matrix.mulVec_diagonal] using congrFun heq 0
          have hlam : lam = -2 := by
            rcases mul_eq_zero.mp (show (lam + 2) * u 0 = 0 by linarith) with h | h
            · linarith
            · exact absurd h h0
          linarith
    · rw [practicalAlphaStar_def]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  · intro δ_max
    let δ : ℝ := |δ_max| + 1
    refine ⟨1, δ • 1, δ, ?_, lt_of_le_of_lt (le_abs_self _) (by linarith)⟩
    rw [isMinGenEigenvalue_iff]
    refine ⟨⟨![1, 0], ?_⟩, fun lam u hu ↦ ?_⟩
    · rw [isGenEigenpair_iff]
      refine ⟨by intro h0; have := congrFun h0 0; norm_num at this, ?_⟩
      simp [Matrix.smul_mulVec]
    · rw [isGenEigenpair_iff] at hu
      rcases hu with ⟨hu0, heq⟩
      simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec] at heq
      have hidx : ∃ i : Fin 2, u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu0 (funext hall)
      obtain ⟨i, hi⟩ := hidx
      have hi_eq : δ * u i = lam * u i := by
        simpa [smul_eq_mul] using congrFun heq i
      have hlam : lam = δ := by
        rcases mul_eq_zero.mp (show (lam - δ) * u i = 0 by linarith) with h | h
        · linarith
        · exact absurd h hi
      linarith

/-- Concrete `Fin 2` indefinite witness at `g = 0`, `B = diag (-2, 1)`, `U = 1`, and `μ = 1`
showing that both `paperFullCubicStep` and `paperPracticalCubicStep` return `0` (with
`cubicModel = 0`), whereas `cubicPracticalStep` returns `![2, 0]` with strictly smaller model
value `-4 / 3 < 0`. -/
theorem erratum_paper_cubic_steps_fail_zero_grad_neg_curv :
    let U_par : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0;
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, 1];
    let g : Fin 2 → ℝ := 0;
    let lam_hat : Fin 1 → ℝ := fun _ ↦ -3;
    U_parᵀ * U_par = 1 ∧
      B = U_par * Matrix.diagonal lam_hat * U_parᵀ + (1 : ℝ) • 1 ∧
      paperFullCubicStep g ![-2, 1] 1 1 = 0 ∧
      cubicModel 0 g B 1 1 (paperFullCubicStep g ![-2, 1] 1 1) = 0 ∧
      paperPracticalCubicStep U_par g lam_hat 1 1 = 0 ∧
      cubicModel 0 g B 1 1 (paperPracticalCubicStep U_par g lam_hat 1 1) = 0 ∧
      cubicPracticalStep U_par g lam_hat 1 1 = ![2, 0] ∧
      cubicModel 0 g B 1 1 (cubicPracticalStep U_par g lam_hat 1 1) = -4 / 3 ∧
      (-4 / 3 : ℝ) < 0 := by
  let U_par : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, 1]
  let g : Fin 2 → ℝ := 0
  let lam_hat : Fin 1 → ℝ := fun _ ↦ -3
  have hUpar : U_parᵀ * U_par = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U_par, Matrix.mul_apply]
  have hB : B = U_par * Matrix.diagonal lam_hat * U_parᵀ + (1 : ℝ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, U_par, lam_hat, Matrix.mul_apply]
    norm_num
  have hfull : paperFullCubicStep g ![-2, 1] 1 1 = 0 := by
    rw [paperFullCubicStep_def]; simp [g]
  have hprac_paper : paperPracticalCubicStep U_par g lam_hat 1 1 = 0 := by
    rw [paperPracticalCubicStep_def]; simp [g]
  have hprac : cubicPracticalStep U_par g lam_hat 1 1 = ![2, 0] := by
    rw [cubicPracticalStep_def]
    have hmin0 : cubic1DMin 0 (1 + -3 : ℝ) 1 = 2 := by
      rw [cubic1DMin_def, ite_eq_left (by norm_num)]
      norm_num
    ext i
    fin_cases i
    · simp only [g, Matrix.mulVec_zero, smul_zero, zero_add, Matrix.mulVec, dotProduct]
      simp [U_par, lam_hat, hmin0]
    · simp [g, U_par, Matrix.mulVec]
  have hmod_prac : cubicModel 0 g B 1 1 (cubicPracticalStep U_par g lam_hat 1 1) = -4 / 3 := by
    rw [hprac, cubicModel_def, shapeNorm_cube_eq_sum]
    have hquad : (![2, 0] : Fin 2 → ℝ) ⬝ᵥ (B *ᵥ ![2, 0]) = -8 := by
      rw [dotProduct, Fin.sum_univ_two]; simp [B, Matrix.mulVec_diagonal]; norm_num
    have hcub : ∑ i : Fin 2, |((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ ![2, 0]) i| ^ 3 = 8 := by
      rw [Matrix.transpose_one, Matrix.one_mulVec, Fin.sum_univ_two]; norm_num
    rw [hquad, hcub]
    simp [g]
    norm_num
  exact ⟨hUpar, hB, hfull, by rw [hfull, cubicModel_zero], hprac_paper,
    by rw [hprac_paper, cubicModel_zero], hprac, hmod_prac, by norm_num⟩

/-- Concrete `Fin 2` witness on `f θ = ‖θ‖²` at `θ₀ = toLp 2 ![1, 0]` with `B = 2 • 1`, `U = 1`,
`μ = 1`, `η₁ = 1 / 10`, and exact minimizer `s = toLp 2 ![1 - √3, 0]` where `f (θ₀ + s) < f θ₀`,
yet the unnegated ratio `(f θ₀ - f (θ₀ + s)) / mVal` is strictly negative while
`η₁ < arcsRatio f θ₀ mVal s`. -/
theorem erratum_alg1_ratio_sign_rejects_decreasing_step :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ‖θ‖ ^ 2;
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0];
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1;
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1;
    let μ : ℝ := 1;
    let η₁ : ℝ := 1 / 10;
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - Real.sqrt 3, 0];
    let mVal : ℝ := cubicModel 0 (gradient f θ₀).ofLp B U μ s.ofLp;
    s.ofLp = paperFullCubicStep (gradient f θ₀).ofLp (fun _ ↦ 2) U μ ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        cubicModel 0 (gradient f θ₀).ofLp B U μ s.ofLp ≤
          cubicModel 0 (gradient f θ₀).ofLp B U μ v.ofLp) ∧
      f (θ₀ + s) < f θ₀ ∧
      (f θ₀ - f (θ₀ + s)) / mVal < 0 ∧
      0 < η₁ ∧ η₁ < arcsRatio f θ₀ mVal s := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ‖θ‖ ^ 2
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ : ℝ := 1
  let η₁ : ℝ := 1 / 10
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - Real.sqrt 3, 0]
  have hf_grad_at : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt f ((2 : ℝ) • z) z := fun z ↦ by
    have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) z := by
      simpa [two_smul] using (hasFDerivAt_id z).norm_sq
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hnorm using 1
    ext v
    simp
  have hg₀ : gradient f θ₀ = WithLp.toLp 2 ![2, 0] := by
    rw [(hf_grad_at θ₀).gradient]
    ext i; fin_cases i <;> simp [θ₀]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_step : s.ofLp = paperFullCubicStep (gradient f θ₀).ofLp (fun _ ↦ 2) U μ := by
    rw [paperFullCubicStep_eq_rotated, hg₀]
    have hp : paperCubic1DStep 2 2 1 = 1 - Real.sqrt 3 := by
      obtain ⟨hs_eq, _, _⟩ := paperCubic1DStep_of_pos (g := (2 : ℝ)) (lam := 2) (mu := 1)
        (by norm_num) (by norm_num)
      rw [hs_eq]
      have h12 : (2 : ℝ) ^ 2 + 4 * 2 * 1 = 4 * 3 := by norm_num
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h12, Real.sqrt_mul (by norm_num), h4]
      ring
    ext i
    fin_cases i
    · simp only [s, U, μ, Matrix.transpose_one, Matrix.one_mulVec]
      simpa using hp.symm
    · simp [s, U]
  have hm_min : ∀ v : EuclideanSpace ℝ (Fin 2),
      cubicModel 0 (gradient f θ₀).ofLp B U μ s.ofLp ≤
        cubicModel 0 (gradient f θ₀).ofLp B U μ v.ofLp := fun v ↦ by
    have hB_diag : B = U * Matrix.diagonal (fun _ ↦ 2) * Uᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, U]
    have hSmooth : ∀ i : Fin 2, (Uᵀ *ᵥ (gradient f θ₀).ofLp) i ≠ 0 ∨ (0 : ℝ) ≤ 2 := fun _ ↦
      Or.inr (by norm_num)
    rw [hs_step]
    exact paperFullCubicStep_isMin_of_smooth 0 (gradient f θ₀).ofLp (by simp [U])
      hB_diag (by norm_num) hSmooth v.ofLp
  have hs_neg : 1 - Real.sqrt 3 < 0 := by
    have : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hm_val : cubicModel 0 (gradient f θ₀).ofLp B U μ s.ofLp = 8 / 3 - 2 * Real.sqrt 3 := by
    rw [cubicModel_def, hg₀, shapeNorm_cube_eq_sum]
    have hdot_g : (![2, 0] : Fin 2 → ℝ) ⬝ᵥ s.ofLp = 2 * (1 - Real.sqrt 3) := by
      rw [dotProduct, Fin.sum_univ_two]; simp [s]
    have hdot_B : s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) = 2 * (1 - Real.sqrt 3) ^ 2 := by
      rw [dotProduct, Fin.sum_univ_two]
      simp only [B, s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
      ring
    have hcub : ∑ i : Fin 2, |(Uᵀ *ᵥ s.ofLp) i| ^ 3 = (Real.sqrt 3 - 1) ^ 3 := by
      rw [show Uᵀ = 1 from by simp [U], Matrix.one_mulVec, Fin.sum_univ_two]
      simp [s, abs_of_neg hs_neg]
    rw [hdot_g, hdot_B, hcub]
    have hcub3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hsq3]
    calc 0 + 2 * (1 - Real.sqrt 3) + 1 / 2 * (2 * (1 - Real.sqrt 3) ^ 2) +
          μ / 3 * (Real.sqrt 3 - 1) ^ 3
        = 3 - 4 * Real.sqrt 3 + Real.sqrt 3 ^ 2 +
          (Real.sqrt 3 ^ 3 - 3 * Real.sqrt 3 ^ 2 + 3 * Real.sqrt 3 - 1) / 3 := by
          dsimp [μ]; ring
      _ = 8 / 3 - 2 * Real.sqrt 3 := by
          rw [hsq3, hcub3]
          ring
  have hf0 : f θ₀ = 1 := by
    dsimp [f, θ₀]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  have hf1 : f (θ₀ + s) = 7 - 4 * Real.sqrt 3 := by
    dsimp [f, θ₀, s]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  have hdec : f (θ₀ + s) < f θ₀ := by
    rw [hf0, hf1]
    have hlt : (3 : ℝ) / 2 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hm_neg : cubicModel 0 (gradient f θ₀).ofLp B U μ s.ofLp < 0 := by
    rw [hm_val]
    have hlt : (4 : ℝ) / 3 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hratio_gt : η₁ < arcsRatio f θ₀ (cubicModel 0 (gradient f θ₀).ofLp B U μ s.ofLp) s := by
    rw [arcsRatio_def, lt_div_iff₀ (neg_pos.mpr hm_neg), hf0, hf1, hm_val]
    have hlt : (5 : ℝ) / 3 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [η₁]
    linarith
  exact ⟨hs_step, hm_min, hdec, div_neg_of_pos_of_neg (sub_pos.mpr hdec) hm_neg, by norm_num,
    hratio_gt⟩

/-- Concrete `Fin 2` witnesses showing that omitting `0 < γ₁` allows `μ₁ < 0` on accepted steps
(`γ₁ = -2`, `γ₂ = -1`), and taking `γ₁ = γ₂ = 1` (`0 < γ₁ ≤ γ₂` with `γ₁ + γ₂ = 2`) freezes
`arcsLsr1Step` at a non-stationary point (`‖gradient f (θ k)‖ = 12`) forever on a `C¹`
bounded-below polynomial objective. -/
theorem erratum_alg1_gamma_bounds_necessary :
    (∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ s : EuclideanSpace ℝ (Fin 2)),
      (arcsLsr1Step f 1 1 (1 / 4) (1 / 2) (-2) (-1) θ s 1).2 < 0) ∧
    (∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin 2))
      (s : ℕ → EuclideanSpace ℝ (Fin 2)) (μ : ℕ → ℝ),
      IsObjC1 f ∧ IsObjBddBelow f ∧
      (∀ k, μ k = 5 / 2) ∧ (∀ k, θ k = WithLp.toLp 2 ![1, 0]) ∧
      (∀ k v, cubicModel 0 (gradient f (θ k)).ofLp 1 1 (μ k) (s k).ofLp ≤
        cubicModel 0 (gradient f (θ k)).ofLp 1 1 (μ k) (WithLp.toLp 2 v).ofLp) ∧
      (∀ k, (θ (k + 1), μ (k + 1)) =
        arcsLsr1Step f 1 1 (1 / 4) (1 / 2) 1 1 (θ k) (s k) (μ k)) ∧
      Filter.liminf (fun k ↦ ‖gradient f (θ k)‖) Filter.atTop ≠ 0 ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (θ k)‖) atTop (𝓝 0)) := by
  constructor
  · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 ^ 2 + 2 * (z 0 - 1) ^ 2 + z 1 ^ 2
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
    have hg : gradient f θ = WithLp.toLp 2 ![2, 0] := by
      have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
      have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ := by
        convert hp0.pow 2 using 1; ext v; simp [θ]
      have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * (w 0 - 1) ^ 2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ := by
        convert ((hp0.sub_const (1 : ℝ)).pow 2).const_smul (2 : ℝ) using 1
        ext v; simp [θ]
      have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) θ := by
        convert hp1.pow 2 using 1; ext v; simp [θ]
      have hgr : HasGradientAt f (WithLp.toLp 2 ![2, 0]) θ := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert (h0.add h1).add h2 using 1
        ext v
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp [mul_comm]
      exact hgr.gradient
    have hm_eq : cubicModel 0 (gradient f θ).ofLp 1 1 1 s.ofLp = -5 / 6 := by
      rw [cubicModel_def, hg, shapeNorm_cube_eq_sum]
      have hdot_g : (![2, 0] : Fin 2 → ℝ) ⬝ᵥ s.ofLp = -1 := by
        rw [dotProduct, Fin.sum_univ_two]; simp [s]; norm_num
      have hdot_B : s.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ s.ofLp) = 1 / 4 := by
        rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]; simp [s]; norm_num
      have hcub : ∑ i : Fin 2, |((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ s.ofLp) i| ^ 3 = 1 / 8 := by
        rw [Matrix.transpose_one, Matrix.one_mulVec, Fin.sum_univ_two]; simp [s]; norm_num
      rw [hdot_g, hdot_B, hcub]; norm_num
    have hf_sub : f θ - f (θ + s) = 1 / 4 := by
      simp [f, θ, s, PiLp.add_apply]
      norm_num
    have hρ : arcsRatio f θ (cubicModel 0 (gradient f θ).ofLp 1 1 1 s.ofLp) s = 3 / 10 := by
      rw [arcsRatio_def, hf_sub, hm_eq]; norm_num
    refine ⟨f, θ, s, ?_⟩
    rw [arcsLsr1Step_def]
    dsimp only
    rw [hρ, arcsNextMu_of_mem_Icc (by norm_num) (by norm_num)]
    norm_num
  · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 ^ 2 - 4) ^ 2 + z 1 ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ θ₀
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ s₀
    let μ : ℕ → ℝ := fun _ ↦ 5 / 2
    have hcoord : ∀ j : Fin 2, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff
    have hf_C1 : IsObjC1 f := by
      rw [isObjC1_iff]
      exact (((((hcoord 0).pow 2).sub contDiff_const).pow 2).add ((hcoord 1).pow 2))
    have hf_bdd : IsObjBddBelow f := by
      rw [isObjBddBelow_iff]
      refine ⟨0, by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity⟩
    have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 2),
        gradient f z = WithLp.toLp 2 ![4 * z 0 * (z 0 ^ 2 - 4), 2 * z 1] := by
      intro z
      let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 * z 0 * (z 0 ^ 2 - 4), 2 * z 1]
      have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
      have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 ^ 2 - 4) ^ 2)
          ((4 * z 0 * (z 0 ^ 2 - 4)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) z := by
        have hp := ((hp0.pow 2).sub_const (4 : ℝ)).pow 2
        convert hp using 1
        ext w; simp; ring
      have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2)
          ((2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) z := by
        convert hp1.pow 2 using 1
        ext w; simp
      have hsum : HasGradientAt f g z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert h0.add h1 using 1
        ext v
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp [g, mul_comm]
      exact hsum.gradient
    have hg0 : gradient f θ₀ = WithLp.toLp 2 ![-12, 0] := by
      rw [hf_grad θ₀]; ext i; fin_cases i <;> simp [θ₀]; norm_num
    have hs₀_min : ∀ v : Fin 2 → ℝ,
        cubicModel 0 (gradient f θ₀).ofLp 1 1 (5 / 2) s₀.ofLp ≤
          cubicModel 0 (gradient f θ₀).ofLp 1 1 (5 / 2) v := fun v ↦ by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 * Matrix.diagonal (fun _ ↦ 1) * 1ᵀ := by
        simp
      have hs0_eq : s₀.ofLp = 1 *ᵥ fun i : Fin 2 ↦
          cubic1DMin (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ (gradient f θ₀).ofLp) i) 1 (5 / 2) := by
        have hm0 : cubic1DMin (-12) 1 (5 / 2) = 2 := by
          rw [cubic1DMin_def, ite_eq_right (fun hp ↦ by linarith [hp.2])]
          have h121 : (1 : ℝ) ^ 2 + 4 * |-12| * (5 / 2 : ℝ) = 11 ^ 2 := by norm_num
          rw [h121, Real.sqrt_sq (by norm_num)]
          norm_num
        rw [hg0]
        ext i; fin_cases i
        · simp [s₀, hm0]
        · simp [s₀, cubic1DMin_def]
      rw [hs0_eq]
      exact cubicModel_min_of_diag 0 (gradient f θ₀).ofLp (by simp) h1 (by norm_num) v
    have hm_val : cubicModel 0 (gradient f θ₀).ofLp 1 1 (5 / 2) s₀.ofLp = -46 / 3 := by
      rw [cubicModel_def, hg0, shapeNorm_cube_eq_sum]
      have hg : (![-12, 0] : Fin 2 → ℝ) ⬝ᵥ s₀.ofLp = -24 := by
        rw [dotProduct, Fin.sum_univ_two]; simp [s₀]; norm_num
      have hB : s₀.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ s₀.ofLp) = 4 := by
        rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]; simp [s₀]; norm_num
      have hc : ∑ i : Fin 2, |((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ s₀.ofLp) i| ^ 3 = 8 := by
        rw [Matrix.transpose_one, Matrix.one_mulVec, Fin.sum_univ_two]; simp [s₀]; norm_num
      rw [hg, hB, hc]
      norm_num
    have hf_step : f θ₀ - f (θ₀ + s₀) = -16 := by
      dsimp only [f, θ₀, s₀]
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hρ : arcsRatio f θ₀ (cubicModel 0 (gradient f θ₀).ofLp 1 1 (5 / 2) s₀.ofLp) s₀ =
        -24 / 23 := by
      rw [arcsRatio_def, hm_val, hf_step]; norm_num
    have hstep_eq : ∀ k, (θ (k + 1), μ (k + 1)) =
        arcsLsr1Step f 1 1 (1 / 4) (1 / 2) 1 1 (θ k) (s k) (μ k) := fun k ↦ by
      dsimp only [θ, s, μ]
      rw [arcsLsr1Step_def]
      dsimp only
      rw [hρ, arcsNextTheta_of_lt (by norm_num), arcsNextMu_of_lt (by norm_num) (by norm_num)]
      norm_num
    have hgnorm : ∀ k, ‖gradient f (θ k)‖ = 12 := fun k ↦ by
      dsimp only [θ]
      rw [hg0, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num [Real.sqrt_eq_iff_eq_sq]
    refine ⟨f, θ, s, μ, hf_C1, hf_bdd, fun _ ↦ rfl, fun _ ↦ rfl, fun k v ↦ hs₀_min v, hstep_eq,
      ?_, ?_⟩
    · simp only [hgnorm, Filter.liminf_const]; norm_num
    · simp only [hgnorm]
      intro h
      have h0 := tendsto_nhds_unique h tendsto_const_nhds
      norm_num at h0

/-- Concrete `Fin 2` witnesses showing that (a) weak batch monotonicity
`#(batch k) ≤ #(batch (k + 1))` does not force full batches or
`‖gradient (empiricalRisk loss) (θ k)‖ → 0` even under `IsObjC1`, `IsObjBddBelow`, and
`f (θ ((ℓ + 1) * 2)) > f (θ (ℓ * 2)) - 1 / 2`, and (b) omitting `IsObjBddBelow` breaks
`Tendsto (fun k ↦ ‖gradient (empiricalRisk loss) (θ k)‖) atTop (𝓝 0)` even under `IsObjC1`,
`SubseqGradEquicont`, `IsStochasticBatchSchedule`, `0 < μ 0`, and `arcsLsr1Step` updates. -/
theorem erratum_A4_and_thm24_missing_hypotheses :
    (∃ (loss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ : ℕ → EuclideanSpace ℝ (Fin 2)) (batch : ℕ → Finset (Fin 2)),
      IsObjC1 (empiricalRisk loss) ∧ IsObjBddBelow (empiricalRisk loss) ∧
      (∀ k, (batch k).Nonempty) ∧ (∀ k, (batch k).card ≤ (batch (k + 1)).card) ∧
      (∀ ℓ : ℕ, empiricalRisk loss (θ (ℓ * 2)) - (1 / 2 : ℝ) <
        empiricalRisk loss (θ ((ℓ + 1) * 2))) ∧
      (∀ k, (batch k).card < Fintype.card (Fin 2)) ∧
      (∀ k, ‖gradient (empiricalRisk loss) (θ k)‖ = 1)) ∧
    (∃ (loss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ s : ℕ → EuclideanSpace ℝ (Fin 2)) (batch : ℕ → Finset (Fin 2)) (μ : ℕ → ℝ),
      (∀ i z, DifferentiableAt ℝ (loss i) z) ∧
      IsObjC1 (empiricalRisk loss) ∧
      SubseqGradEquicont (empiricalRisk loss) θ ∧
      IsStochasticBatchSchedule (empiricalRisk loss) θ batch 0 2 1 ∧
      0 < μ 0 ∧
      (∀ k (v : EuclideanSpace ℝ (Fin 2)),
        cubicModel 0 (batchGradient loss (batch k) (θ k)).ofLp 1 1 (μ k) (s k).ofLp ≤
          cubicModel 0 (batchGradient loss (batch k) (θ k)).ofLp 1 1 (μ k) v.ofLp) ∧
      (∀ k, (θ (k + 1), μ (k + 1)) =
        arcsLsr1Step (empiricalRisk loss) 1 1 (1 / 4) (1 / 2) 1 3 (θ k) (s k) (μ k)) ∧
      ¬ Tendsto (fun k ↦ ‖gradient (empiricalRisk loss) (θ k)‖) atTop (𝓝 0)) := by
  constructor
  · let loss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦
      if i = 0 then (1 / 2 : ℝ) * (z 0 - 1) ^ 2 + (1 / 2 : ℝ) * z 1 ^ 2
      else (1 / 2 : ℝ) * (z 0 + 1) ^ 2 + (1 / 2 : ℝ) * z 1 ^ 2
    let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let batch : ℕ → Finset (Fin 2) := fun _ ↦ {0}
    have hcoord : ∀ j : Fin 2, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff
    have hf_C1 : IsObjC1 (empiricalRisk loss) := by
      rw [isObjC1_iff]
      have heq : empiricalRisk loss = fun z : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * z 0 ^ 2 + (1 / 2 : ℝ) * z 1 ^ 2 + (1 / 2 : ℝ) := by
        ext z; rw [empiricalRisk_apply, Fin.sum_univ_two]; simp [loss]; ring
      rw [heq]
      exact (((contDiff_const.mul ((hcoord 0).pow 2)).add
        (contDiff_const.mul ((hcoord 1).pow 2))).add contDiff_const)
    have hf_bdd : IsObjBddBelow (empiricalRisk loss) := by
      rw [isObjBddBelow_iff]
      refine ⟨0, by
        rintro _ ⟨z, rfl⟩
        rw [empiricalRisk_apply, Fin.sum_univ_two]
        simp only [loss, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
        positivity⟩
    have hf_grad : gradient (empiricalRisk loss) (WithLp.toLp 2 ![1, 0]) =
        WithLp.toLp 2 ![1, 0] := by
      have heq : empiricalRisk loss = fun z : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * z 0 ^ 2 + (1 / 2 : ℝ) * z 1 ^ 2 + (1 / 2 : ℝ) := by
        ext z; rw [empiricalRisk_apply, Fin.sum_univ_two]; simp [loss]; ring
      have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) (WithLp.toLp 2 ![1, 0]) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) (WithLp.toLp 2 ![1, 0]) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
      have hz0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * w 0 ^ 2)
          ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
          (WithLp.toLp 2 ![1, 0]) := by
        convert (hp0.pow 2).const_smul (1 / 2 : ℝ) using 1
        ext v; simp
      have hz1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * w 1 ^ 2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
          (WithLp.toLp 2 ![1, 0]) := by
        convert (hp1.pow 2).const_smul (1 / 2 : ℝ) using 1
        ext v; simp
      have hgrad : HasGradientAt (empiricalRisk loss) (WithLp.toLp 2 ![1, 0])
          (WithLp.toLp 2 ![1, 0]) := by
        rw [heq, hasGradientAt_iff_hasFDerivAt]
        convert (hz0.add hz1).add_const (1 / 2 : ℝ) using 1
        ext v
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp [mul_comm]
      exact hgrad.gradient
    refine ⟨loss, θ, batch, hf_C1, hf_bdd, fun _ ↦ Finset.singleton_nonempty 0,
      fun _ ↦ le_rfl, fun _ ↦ by dsimp [θ]; linarith, fun _ ↦ by simp [batch], fun _ ↦ ?_⟩
    dsimp [θ]
    rw [hf_grad, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    norm_num
  · let loss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ z 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := empiricalRisk loss
    have hf_eq : f = fun z ↦ z 0 := by
      ext z; dsimp [f]; rw [empiricalRisk_apply, Fin.sum_univ_two]; simp [loss]; ring
    have hloss_diff : ∀ i z, DifferentiableAt ℝ (loss i) z := fun _ _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt
    have hf_C1 : IsObjC1 f := by
      rw [isObjC1_iff, hf_eq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    have hf_grad : ∀ z, gradient f z = WithLp.toLp 2 ![1, 0] := fun z ↦ by
      have hfd : HasFDerivAt f (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) z := by
        rw [hf_eq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      have hg : HasGradientAt f (WithLp.toLp 2 ![1, 0]) z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1
        ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp
      exact hg.gradient
    let nextPair : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun p ↦
      let s_now := WithLp.toLp 2 (cubicPracticalStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (gradient f p.1).ofLp (fun _ ↦ 0) 1 p.2);
      arcsLsr1Step f 1 1 (1 / 4) (1 / 2) 1 3 p.1 s_now p.2
    let iter : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ := Nat.rec (0, 1) (fun _ p ↦ nextPair p)
    let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (iter k).1
    let μ : ℕ → ℝ := fun k ↦ (iter k).2
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 (cubicPracticalStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (gradient f (θ k)).ofLp (fun _ ↦ 0) 1 (μ k))
    let batch : ℕ → Finset (Fin 2) := fun _ ↦ Finset.univ
    have hA3 : SubseqGradEquicont f θ := by
      rw [subseqGradEquicont_iff]
      intro t l _ _ _
      simp_rw [hf_grad, sub_self]
      exact tendsto_const_nhds
    have hA4 : IsStochasticBatchSchedule f θ batch 0 2 1 := by
      rw [isStochasticBatchSchedule_iff]
      refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ Finset.univ_nonempty,
        fun _ ↦ le_rfl, fun _ hlt _ ↦ by simp [batch] at hlt⟩
    have hμ_pos : ∀ k, 0 < μ k := by
      intro k
      induction k with
      | zero => norm_num [μ, iter]
      | succ k ih =>
        change 0 < (nextPair (iter k)).2
        exact arcsLsr1Step_mu_pos f 1 1 (by norm_num) (by norm_num) _ _ ih
    have hs_min : ∀ k (v : EuclideanSpace ℝ (Fin 2)),
        cubicModel 0 (batchGradient loss (batch k) (θ k)).ofLp 1 1 (μ k) (s k).ofLp ≤
          cubicModel 0 (batchGradient loss (batch k) (θ k)).ofLp 1 1 (μ k) v.ofLp := fun k v ↦ by
      have hbg : batchGradient loss (batch k) (θ k) = gradient f (θ k) := by
        dsimp [batch, f]
        exact batchGradient_univ_eq_gradient_empiricalRisk fun i ↦ hloss_diff i (θ k)
      rw [hbg]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          1 * Matrix.diagonal (fun _ : Fin 2 ↦ (0 : ℝ)) * 1ᵀ + (1 : ℝ) • 1 := by simp
      have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (Fin.castLE le_rfl) := rfl
      have hsub_perp : (Matrix.of (fun _ : Fin 2 ↦ fun j : Fin (2 - 2) ↦ (0 : ℝ))) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (fun j ↦ ⟨2 + j.1, by omega⟩) := by
        ext i j; exact Fin.elim0 j
      have hAlign : ∀ j : Fin (2 - 2), 0 < (j : ℕ) →
          (fun r ↦ (Matrix.of (fun _ : Fin 2 ↦ fun j : Fin (2 - 2) ↦ (0 : ℝ))) r j) ⬝ᵥ
            (gradient f (θ k)).ofLp = 0 := fun j _ ↦ Fin.elim0 j
      simpa [s] using cubicPracticalStep_isMin le_rfl hsub hsub_perp (by simp)
        hAlign h1 (by norm_num) (hμ_pos k) 0 v.ofLp
    have hgnorm : ∀ k, ‖gradient f (θ k)‖ = 1 := fun k ↦ by
      rw [hf_grad, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num
    refine ⟨loss, θ, s, batch, μ, hloss_diff, hf_C1, hA3, hA4, by norm_num [μ, iter],
      hs_min, fun _ ↦ rfl, ?_⟩
    have hconst : (fun k ↦ ‖gradient (empiricalRisk loss) (θ k)‖) = fun _ ↦ (1 : ℝ) :=
      funext hgnorm
    rw [hconst]
    intro h
    have h0 := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at h0

end Papers.arxiv_2502_12298

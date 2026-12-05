module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Kreisselmeier
public import Papers.arxiv_2508_12225.PlantModel

/-!
# Formalization Notes and Statement Discrepancies

This module formalizes two statement discrepancies in Mohamad T. Shahab, *"Adaptive Control with
Set-Point Tracking and Linear-like Closed-loop Behavior"* (`arXiv:2508.12225v1`,
`cdc25_pp_arxiv_v1.tex`):

1. **Proposition 3 (`\label{prop2}`, lines 1497–1560) — missing $\rho^{-N}$ prefactor in the
   printed gain bound (`paperKreisselmeierGainBound`, `paperKreisselmeierGainBoundPos`,
   `kreisselmeier_paperFormula_counterexample`)**: the printed formula for $\overline{\gamma}$
   omits the $\rho^{-N}$ prefactor (writing $[\gamma_1 + \sum_{i=0}^2 \beta_i]^N$ instead of
   $[(\gamma_1 + \sum_{i=0}^2 \beta_i)/\rho]^N$) and takes the supremum over $j \ge 0$ rather
   than $\max\{1, \sup_{j \ge 1} \cdots\}$. On the $1 \times 1$ real matrix system $A(t) = [1/25]$,
   $\Delta(0) = [1/25]$, $\Delta(t) = 0$ ($t \neq 0$) with $t_0 = 0$, $\sigma = 1/25$,
   $\gamma_1 = 1001/1000$, $\alpha_i = 0$, $\beta_0 = 1/25$, $\beta_1 = \beta_2 = 0$,
   $\rho = 1/15$, and $N = 3$, all hypotheses (i)–(iii) hold, yet at $(t, \tau) = (1, 0)$ both
   the $j \ge 0$ and $j \ge 1$ forms of the printed gain formula yield a strictly smaller bound
   than $\|\Phi_{A+\Delta}(1, 0)\| = 2/25$, whereas the repaired theorem
   `Dynamics.kreisselmeier_discreteTransition_bound` holds for all $t \ge \tau \ge t_0$.
2. **Lifting matrix $\mathcal{V}_n$ display (lines 590–610) — omitted lower-right $I_n$ block
   (`truncatedLiftingMatrix`, `truncatedLiftingMatrix_mulVec_tail`,
   `det_truncatedLiftingMatrix_eq_zero`)**: the displayed matrix omits the lower-right $I_n$ block
   acting on $[b_1, \dots, b_n]^\top$, leaving rows $n+1, \dots, 2n$ identically zero so that the
   displayed matrix is singular for all $n > 0$ and annihilates the $b$-entries whenever
   $b \neq 0$, unlike `liftingMatrix`.

## Main declarations

- `Papers.arxiv_2508_12225.paperKreisselmeierGainBound`,
  `Papers.arxiv_2508_12225.paperKreisselmeierGainBound_def`,
  `Papers.arxiv_2508_12225.paperKreisselmeierGainBoundPos`,
  `Papers.arxiv_2508_12225.paperKreisselmeierGainBoundPos_def`,
  `Papers.arxiv_2508_12225.paperKreisselmeierGainBoundPos_le_paperKreisselmeierGainBound`,
  `Papers.arxiv_2508_12225.kreisselmeierGainBound_eq_zpow_neg_mul_paper`,
  `Papers.arxiv_2508_12225.kreisselmeier_paperFormula_counterexample`.
- `Papers.arxiv_2508_12225.truncatedLiftingMatrix`,
  `Papers.arxiv_2508_12225.truncatedLiftingMatrix_def`,
  `Papers.arxiv_2508_12225.truncatedLiftingMatrix_mulVec_tail_apply`,
  `Papers.arxiv_2508_12225.det_truncatedLiftingMatrix_eq_zero`,
  `Papers.arxiv_2508_12225.truncatedLiftingMatrix_mulVec_tail`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Proposition 3 (`\label{prop2}`, lines 1497–1560):
    `paperKreisselmeierGainBound`, `paperKreisselmeierGainBoundPos`,
    `kreisselmeier_paperFormula_counterexample`.
  - Lifting matrix $\mathcal{V}_n$ display (lines 590–610):
    `truncatedLiftingMatrix`, `truncatedLiftingMatrix_mulVec_tail`,
    `det_truncatedLiftingMatrix_eq_zero`.

## Formalization Notes

This module provides compiling counterexamples and structural comparisons for the two statement
discrepancies in `arXiv:2508.12225v1` listed above.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2508_12225

/-! ### 1. Discrepancy 1: Missing `ρ ^ (-N)` Prefactor in Kreisselmeier Gain Formula -/

section KreisselmeierErratum

/-- Unscaled Kreisselmeier gain expression omitting the $\rho^{-N}$ prefactor and taking the
supremum over $j \in \mathbb{N}$ ($j \ge 0$). -/
def paperKreisselmeierGainBound (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N : ℕ) : ℝ :=
  (γ₁ + β₀ + β₁ + β₂) ^ N *
    ⨆ j : ℕ, (Dynamics.kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ)

/-- Definitional unfolding of `paperKreisselmeierGainBound`. -/
theorem paperKreisselmeierGainBound_def (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N : ℕ) :
    paperKreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N =
      (γ₁ + β₀ + β₁ + β₂) ^ N *
        ⨆ j : ℕ,
          (Dynamics.kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ) :=
  rfl

/-- Variant of `paperKreisselmeierGainBound` restricting the supremum to positive block indices
$j \in \mathbb{N}^+$ ($j \ge 1$), still omitting the $\rho^{-N}$ prefactor. -/
def paperKreisselmeierGainBoundPos (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N : ℕ) : ℝ :=
  (γ₁ + β₀ + β₁ + β₂) ^ N *
    ⨆ j : ℕ+,
      (Dynamics.kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ)

/-- Definitional unfolding of `paperKreisselmeierGainBoundPos`. -/
theorem paperKreisselmeierGainBoundPos_def (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N : ℕ) :
    paperKreisselmeierGainBoundPos σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N =
      (γ₁ + β₀ + β₁ + β₂) ^ N *
        ⨆ j : ℕ+,
          (Dynamics.kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ) :=
  rfl

private lemma iSup_nat_eq_max_iSup_pnat (f : ℕ → ℝ)
    (hbdd : BddAbove (Set.range fun j : ℕ+ ↦ f j)) :
    (⨆ j : ℕ, f j) = max (f 0) (⨆ j : ℕ+, f j) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_nat : BddAbove (Set.range f) := by
    refine ⟨max (f 0) M, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ m => exact le_max_of_le_right (hM ⟨⟨m + 1, Nat.succ_pos m⟩, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k ↦ ?_
    cases k with
    | zero => exact le_max_left _ _
    | succ m =>
      exact le_max_of_le_right (le_ciSup ⟨M, hM⟩ ⟨m + 1, Nat.succ_pos m⟩)
  · refine max_le (le_ciSup hbdd_nat 0) ?_
    exact ciSup_le fun j ↦ le_ciSup hbdd_nat j.1

/-- Whenever the positive-index block terms are bounded above and
$0 \le \gamma_1 + \beta_0 + \beta_1 + \beta_2$, restricting the supremum to $j \ge 1$ does not
exceed `paperKreisselmeierGainBound`. -/
theorem paperKreisselmeierGainBoundPos_le_paperKreisselmeierGainBound
    {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ} {N : ℕ}
    (hsum : 0 ≤ γ₁ + β₀ + β₁ + β₂)
    (hbdd : BddAbove (Set.range fun j : ℕ+ ↦
      (Dynamics.kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ))) :
    paperKreisselmeierGainBoundPos σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N ≤
      paperKreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N := by
  rw [paperKreisselmeierGainBoundPos_def, paperKreisselmeierGainBound_def,
    iSup_nat_eq_max_iSup_pnat _ hbdd]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hsum N)

/-- Exact relation between the repaired constant `Dynamics.kreisselmeierGainBound` and the
printed formula `paperKreisselmeierGainBound`: the repaired bound multiplies the printed formula by
the missing $\rho^{-N}$ prefactor. -/
theorem kreisselmeierGainBound_eq_zpow_neg_mul_paper
    {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ} {N : ℕ}
    (hbdd : BddAbove (Set.range fun j : ℕ+ ↦
      (Dynamics.kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ))) :
    Dynamics.kreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N =
      ρ ^ (-(N : ℤ)) * paperKreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N := by
  have h0 : (Dynamics.kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N 0) ^ (0 * N : ℕ) = 1 := by
    simp
  rw [Dynamics.kreisselmeierGainBound_def, paperKreisselmeierGainBound_def,
    iSup_nat_eq_max_iSup_pnat _ hbdd, h0, div_pow, zpow_neg, zpow_natCast]
  ring

private lemma norm_matrix_fin_one (c : ℝ) :
    ‖Matrix.of (fun (_ _ : Fin 1) ↦ c)‖ = |c| := by
  have hdiag : Matrix.of (fun (_ _ : Fin 1) ↦ c) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  simp [Real.norm_eq_abs]

private lemma pow_matrix_fin_one (c : ℝ) (k : ℕ) :
    (Matrix.of (fun (_ _ : Fin 1) ↦ c)) ^ k = Matrix.of (fun (_ _ : Fin 1) ↦ c ^ k) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i
    fin_cases j
    simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, pow_succ]

/-- Explicit $1 \times 1$ real matrix counterexample refuting the unscaled Kreisselmeier gain
formula when $\rho^{-N}$ is omitted. With $A(t) = [1/25]$, $\Delta(0) = [1/25]$,
$\Delta(t) = 0$ ($t \neq 0$), $t_0 = 0$, $\sigma = 1/25$, $\gamma_1 = 1001/1000$,
$\alpha_0 = \alpha_1 = \alpha_2 = 0$, $\beta_0 = 1/25$, $\beta_1 = \beta_2 = 0$, $\rho = 1/15$,
and $N = 3$, all Kreisselmeier stability hypotheses hold, yet at $(t, \tau) = (1, 0)$ both
`paperKreisselmeierGainBound` ($j \ge 0$) and `paperKreisselmeierGainBoundPos` ($j \ge 1$) yield
bounds strictly smaller than $\|\Phi_{A+\Delta}(1, 0)\| = 2/25$, whereas the repaired bound
`Dynamics.kreisselmeier_discreteTransition_bound` (including $\rho^{-N}$) holds for all
$t \ge \tau \ge 0$. -/
theorem kreisselmeier_paperFormula_counterexample :
    (let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of (fun _ _ ↦ (1 / 25 : ℝ))
    let Δ : ℤ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ if t = 0 then Matrix.of (fun _ _ ↦ (1 / 25 : ℝ)) else 0
    let t₀ : ℤ := 0
    let σ : ℝ := 1 / 25
    let γ₁ : ℝ := 1001 / 1000
    let α₀ : ℝ := 0
    let α₁ : ℝ := 0
    let α₂ : ℝ := 0
    let β₀ : ℝ := 1 / 25
    let β₁ : ℝ := 0
    let β₂ : ℝ := 0
    let ρ : ℝ := 1 / 15
    let N : ℕ := 3
    σ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 < γ₁ ∧
    (0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂) ∧
    (0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂) ∧
    (∀ t ≥ t₀, ∀ k : ℕ, ‖A t ^ k‖ ≤ γ₁ * σ ^ k) ∧
    (∀ t τ : ℤ, t₀ ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖A (k + 1) - A k‖ ≤
        α₀ + α₁ * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((t - τ : ℤ) : ℝ)) ∧
    (∀ t τ : ℤ, t₀ ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖Δ k‖ ≤
        β₀ + β₁ * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + β₂ * ((t - τ : ℤ) : ℝ)) ∧
    (ρ ∈ Set.Ioo σ 1 ∧ 0 < N ∧
      α₂ + β₂ / N < (ρ / γ₁ ^ ((N : ℝ)⁻¹) - σ) / (N * γ₁)) ∧
    paperKreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N * ρ ^ ((1 : ℤ) - 0) <
      ‖Dynamics.discreteTransition (fun k ↦ A k + Δ k) 1 0‖ ∧
    paperKreisselmeierGainBoundPos σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N * ρ ^ ((1 : ℤ) - 0) <
      ‖Dynamics.discreteTransition (fun k ↦ A k + Δ k) 1 0‖ ∧
    (∀ t τ : ℤ, t₀ ≤ τ → τ ≤ t →
      ‖Dynamics.discreteTransition (fun k ↦ A k + Δ k) t τ‖ ≤
        Dynamics.kreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N * ρ ^ (t - τ))) := by
  dsimp only
  set A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of (fun _ _ ↦ (1 / 25 : ℝ))
  set Δ : ℤ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t ↦ if t = 0 then Matrix.of (fun _ _ ↦ (1 / 25 : ℝ)) else 0
  have hσ : (1 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ₁ : (1 : ℝ) < 1001 / 1000 := by norm_num
  have hα₀ : (0 : ℝ) ≤ 0 := le_rfl
  have hβ₀ : (0 : ℝ) ≤ 1 / 25 := by norm_num
  have hA_pow : ∀ t ≥ (0 : ℤ), ∀ k : ℕ, ‖A t ^ k‖ ≤ (1001 / 1000 : ℝ) * (1 / 25 : ℝ) ^ k := by
    intro _ _ k
    rw [show A 0 = Matrix.of (fun _ _ ↦ (1 / 25 : ℝ)) from rfl, pow_matrix_fin_one,
      norm_matrix_fin_one, abs_of_nonneg (by positivity)]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 25 : ℝ) ^ k := by positivity
    linarith
  have hA_var : ∀ t τ : ℤ, (0 : ℤ) ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖A (k + 1) - A k‖ ≤
        (0 : ℝ) + 0 * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + 0 * ((t - τ : ℤ) : ℝ) := by
    intro t τ _ _
    have hzero : ∀ k : ℤ, ‖A (k + 1) - A k‖ = 0 := fun k ↦ by
      simp [A]
    simp [hzero]
  have hΔ_sum : ∀ t τ : ℤ, (0 : ℤ) ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖Δ k‖ ≤
        (1 / 25 : ℝ) + 0 * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + 0 * ((t - τ : ℤ) : ℝ) := by
    intro t τ _ _
    have hnorm_Δ : ∀ k : ℤ, ‖Δ k‖ = if k = 0 then (1 / 25 : ℝ) else 0 := by
      intro k
      by_cases hk : k = 0
      · simp [Δ, hk, norm_matrix_fin_one]
      · simp [Δ, hk]
    simp_rw [hnorm_Δ, Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have hroot_pos : (0 : ℝ) < (1001 / 1000 : ℝ) ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hroot_lt : (1001 / 1000 : ℝ) ^ ((3 : ℝ)⁻¹) < 11 / 10 := by
    have hcube : ((1001 / 1000 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 = 1001 / 1000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [hcube]
    norm_num
  have hρ : (1 / 15 : ℝ) ∈ Set.Ioo (1 / 25 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hN : (0 : ℕ) < 3 := by omega
  have hcond : (0 : ℝ) + 0 / ((3 : ℕ) : ℝ) <
      ((1 / 15 : ℝ) / (1001 / 1000 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) - 1 / 25) /
        (((3 : ℕ) : ℝ) * (1001 / 1000)) := by
    have hdiv : (2 / 33 : ℝ) < (1 / 15 : ℝ) / (1001 / 1000 : ℝ) ^ ((3 : ℝ)⁻¹) := by
      calc (2 / 33 : ℝ) = (1 / 15 : ℝ) / (11 / 10 : ℝ) := by norm_num
        _ < (1 / 15 : ℝ) / (1001 / 1000 : ℝ) ^ ((3 : ℝ)⁻¹) :=
          div_lt_div_of_pos_left (by norm_num) hroot_pos hroot_lt
    have hnum : (0 : ℝ) < (1 / 15 : ℝ) / (1001 / 1000 : ℝ) ^ ((3 : ℝ)⁻¹) - 1 / 25 := by
      linarith
    have hden : (0 : ℝ) < ((3 : ℕ) : ℝ) * (1001 / 1000) := by norm_num
    simpa using div_pos hnum hden
  have htrans : ‖Dynamics.discreteTransition (fun k ↦ A k + Δ k) 1 0‖ = 2 / 25 := by
    have h1 : (1 : ℤ) = 0 + 1 := rfl
    rw [h1, Dynamics.discreteTransition_succ (fun k ↦ A k + Δ k) le_rfl,
      Dynamics.discreteTransition_self, Matrix.mul_one]
    have hsum_mat : A 0 + Δ 0 = Matrix.of (fun (_ _ : Fin 1) ↦ (2 / 25 : ℝ)) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [A, Δ]
      norm_num
    rw [hsum_mat, norm_matrix_fin_one]
    norm_num
  have hq_le : ∀ j : ℕ,
      (Dynamics.kreisselmeierBlockRatio (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 j) ^
        (j * 3 : ℕ) ≤ 1 := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hj1 : (1 : ℕ) ≤ j := Nat.one_le_iff_ne_zero.mpr hj
      have hj3 : (3 : ℝ) ≤ ((j * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ j * 3)
      have hj3_pos : (0 : ℝ) < ((j * 3 : ℕ) : ℝ) := by linarith
      have hrpow_m1 : ((j * 3 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 / 3 := by
        rw [Real.rpow_neg_one]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hq_nonneg : 0 ≤ Dynamics.kreisselmeierBlockRatio
          (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 j := by
        rw [Dynamics.kreisselmeierBlockRatio_def]
        positivity
      have hq_upper : Dynamics.kreisselmeierBlockRatio
          (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 j ≤ 1 := by
        rw [Dynamics.kreisselmeierBlockRatio_def]
        have hinner : (1 / 25 : ℝ) + (1001 / 1000 : ℝ) *
            (((3 : ℕ) * (0 : ℝ) + 1 / 25) * ((j * 3 : ℕ) : ℝ) ^ (-1 : ℝ) +
              ((3 : ℕ) * (0 : ℝ) + 0) * ((j * 3 : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) +
              ((3 : ℕ) * (0 : ℝ) + 0)) ≤
            1 / 25 + (1001 / 1000 : ℝ) * ((1 / 25 : ℝ) * (1 / 3)) := by
          simp only [mul_zero, zero_add, zero_mul, add_zero]
          gcongr
        have hpre : (1001 / 1000 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) / (1 / 15 : ℝ) ≤ 33 / 2 := by
          norm_num
          linarith
        calc ((1001 / 1000 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) / (1 / 15 : ℝ)) *
              ((1 / 25 : ℝ) + (1001 / 1000 : ℝ) *
                (((3 : ℕ) * (0 : ℝ) + 1 / 25) * ((j * 3 : ℕ) : ℝ) ^ (-1 : ℝ) +
                  ((3 : ℕ) * (0 : ℝ) + 0) * ((j * 3 : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) +
                  ((3 : ℕ) * (0 : ℝ) + 0)))
            ≤ (33 / 2 : ℝ) * (1 / 25 + (1001 / 1000 : ℝ) * ((1 / 25 : ℝ) * (1 / 3))) := by
              refine mul_le_mul hpre hinner ?_ (by norm_num)
              positivity
          _ ≤ 1 := by norm_num
      exact pow_le_one₀ hq_nonneg hq_upper
  have hsup_nat : (⨆ j : ℕ, (Dynamics.kreisselmeierBlockRatio
      (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 j) ^ (j * 3 : ℕ)) ≤ 1 :=
    ciSup_le hq_le
  have hsup_pnat : (⨆ j : ℕ+, (Dynamics.kreisselmeierBlockRatio
      (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 j) ^ (j * 3 : ℕ)) ≤ 1 :=
    ciSup_le fun j ↦ hq_le j.1
  have hbound : ∀ S : ℝ, S ≤ 1 →
      ((1001 / 1000 : ℝ) + 1 / 25 + 0 + 0) ^ 3 * S * (1 / 15 : ℝ) ^ ((1 : ℤ) - 0) < 2 / 25 := by
    intro S hS
    have hmul : ((1001 / 1000 : ℝ) + 1 / 25 + 0 + 0) ^ 3 * S * (1 / 15 : ℝ) ^ ((1 : ℤ) - 0) ≤
        ((1001 / 1000 : ℝ) + 1 / 25 + 0 + 0) ^ 3 * 1 * (1 / 15 : ℝ) ^ ((1 : ℤ) - 0) := by
      gcongr
    have hnum : ((1001 / 1000 : ℝ) + 1 / 25 + 0 + 0) ^ 3 * 1 *
        (1 / 15 : ℝ) ^ ((1 : ℤ) - 0) < 2 / 25 := by
      norm_num
    exact hmul.trans_lt hnum
  have hpaper1 : paperKreisselmeierGainBound
      (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 * (1 / 15 : ℝ) ^ ((1 : ℤ) - 0) <
      ‖Dynamics.discreteTransition (fun k ↦ A k + Δ k) 1 0‖ := by
    rw [htrans, paperKreisselmeierGainBound_def]
    exact hbound _ hsup_nat
  have hpaper2 : paperKreisselmeierGainBoundPos
      (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 * (1 / 15 : ℝ) ^ ((1 : ℤ) - 0) <
      ‖Dynamics.discreteTransition (fun k ↦ A k + Δ k) 1 0‖ := by
    rw [htrans, paperKreisselmeierGainBoundPos_def]
    exact hbound _ hsup_pnat
  have hrepaired : ∀ t τ : ℤ, (0 : ℤ) ≤ τ → τ ≤ t →
      ‖Dynamics.discreteTransition (fun k ↦ A k + Δ k) t τ‖ ≤
        Dynamics.kreisselmeierGainBound
          (1 / 25) (1001 / 1000) 0 0 0 (1 / 25) 0 0 (1 / 15) 3 * (1 / 15 : ℝ) ^ (t - τ) :=
    fun t τ ht₀ hτt ↦ Dynamics.kreisselmeier_discreteTransition_bound
      A Δ 0 hσ hγ₁ hα₀ hα₀ hα₀ hβ₀ hα₀ hα₀ hA_pow hA_var hΔ_sum hρ hN hcond ht₀ hτt
  exact ⟨hσ, hγ₁, ⟨hα₀, hα₀, hα₀⟩, ⟨hβ₀, hα₀, hα₀⟩, hA_pow, hA_var, hΔ_sum,
    ⟨hρ, hN, hcond⟩, hpaper1, hpaper2, hrepaired⟩

end KreisselmeierErratum

/-! ### 2. Discrepancy 2: Omitted Lower-Right `I_n` Block in Lifting Matrix Display -/

section LiftingMatrixErratum

/-- Truncated $(2n+1)\times(2n+1)$ lifting matrix retaining only the upper-left $(n+1)\times(n+1)$
bidiagonal block and omitting the lower-right $I_n$ block. -/
def truncatedLiftingMatrix (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun i k ↦
    if i.1 = 0 ∧ k.1 = 0 then 1
    else if 1 ≤ i.1 ∧ i.1 ≤ n ∧ k.1 = i.1 then -1
    else if i.1 < n ∧ k.1 = i.1 + 1 then 1
    else 0

/-- Definitional unfolding of `truncatedLiftingMatrix`. -/
theorem truncatedLiftingMatrix_def (n : ℕ) :
    truncatedLiftingMatrix n = Matrix.of fun i k ↦
      if i.1 = 0 ∧ k.1 = 0 then 1
      else if 1 ≤ i.1 ∧ i.1 ≤ n ∧ k.1 = i.1 then -1
      else if i.1 < n ∧ k.1 = i.1 + 1 then 1
      else 0 :=
  rfl

private lemma truncatedLiftingMatrix_of_add_le {n : ℕ} (i k : Fin (2 * n + 1))
    (hi : n + 1 ≤ i.1) :
    truncatedLiftingMatrix n i k = 0 := by
  rw [truncatedLiftingMatrix_def, Matrix.of_apply]
  have h1 : ¬ (i.1 = 0 ∧ k.1 = 0) := by omega
  have h2 : ¬ (1 ≤ i.1 ∧ i.1 ≤ n ∧ k.1 = i.1) := by omega
  have h3 : ¬ (i.1 < n ∧ k.1 = i.1 + 1) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

/-- For any vector `v : Fin (2 * n + 1) → ℝ` and index `j : Fin n`, the tail entry
`n + 1 + j` of `truncatedLiftingMatrix n *ᵥ v` is zero. -/
@[simp]
theorem truncatedLiftingMatrix_mulVec_tail_apply (n : ℕ) (v : Fin (2 * n + 1) → ℝ)
    (j : Fin n) :
    (truncatedLiftingMatrix n *ᵥ v) ⟨n + 1 + j.1, by omega⟩ = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [truncatedLiftingMatrix_of_add_le ⟨n + 1 + j.1, by omega⟩ k (by dsimp; omega), zero_mul]

/-- For every `n > 0`, `truncatedLiftingMatrix n` is singular (`det = 0`), unlike
`liftingMatrix n` (which has determinant `(-1)^n`). -/
theorem det_truncatedLiftingMatrix_eq_zero {n : ℕ} (hn : 0 < n) :
    (truncatedLiftingMatrix n).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨n + 1, by omega⟩ fun k ↦ ?_
  exact truncatedLiftingMatrix_of_add_le ⟨n + 1, by omega⟩ k (by dsimp; omega)

/-- When `0 < n` and `b ≠ 0`, `truncatedLiftingMatrix n` annihilates all `b`-entries
`n + 1 + j` of the stacked parameter vector `[1, a₁, …, aₙ, b₁, …, bₙ]ᵀ`, whereas
`liftingMatrix n` reproduces `b j` at index `n + 1 + j` and therefore disagrees with
`truncatedLiftingMatrix n` on `[1, a₁, …, aₙ, b₁, …, bₙ]ᵀ`. -/
theorem truncatedLiftingMatrix_mulVec_tail {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (hb : b ≠ 0) :
    (let v : Fin (2 * n + 1) → ℝ := fun k ↦
      if _hk0 : k.1 = 0 then 1
      else if _hkn : k.1 ≤ n then a ⟨k.1 - 1, by omega⟩
      else b ⟨k.1 - (n + 1), by omega⟩
    (∀ j : Fin n, (truncatedLiftingMatrix n *ᵥ v) ⟨n + 1 + j.1, by omega⟩ = 0) ∧
      (∀ j : Fin n, (liftingMatrix n *ᵥ v) ⟨n + 1 + j.1, by omega⟩ = b j) ∧
      truncatedLiftingMatrix n *ᵥ v ≠ liftingMatrix n *ᵥ v) := by
  dsimp only
  set v : Fin (2 * n + 1) → ℝ := fun k ↦
    if _hk0 : k.1 = 0 then 1
    else if _hkn : k.1 ≤ n then a ⟨k.1 - 1, by omega⟩
    else b ⟨k.1 - (n + 1), by omega⟩
  have htrunc : ∀ j : Fin n, (truncatedLiftingMatrix n *ᵥ v) ⟨n + 1 + j.1, by omega⟩ = 0 :=
    fun j ↦ truncatedLiftingMatrix_mulVec_tail_apply n v j
  let θ : EuclideanSpace ℝ (Fin (2 * n)) :=
    WithLp.toLp 2 (fun k : Fin (2 * n) ↦
      if hk : k.1 < n then a ⟨k.1, hk⟩ else b ⟨k.1 - n, by omega⟩)
  have hv_eq : v = fun k : Fin (2 * n + 1) ↦
      if _hk : k.1 = 0 then 1 else θ ⟨k.1 - 1, by omega⟩ := by
    ext k
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · simp only [v, hk0, ↓reduceDIte]
    · by_cases hkn : k.1 ≤ n
      · have hk1 : k.1 - 1 < n := by omega
        simp only [v, θ, hk0, hkn, hk1, ↓reduceDIte]
      · have hk1 : ¬ (k.1 - 1 < n) := by omega
        have hidx : (⟨k.1 - (n + 1), by omega⟩ : Fin n) = ⟨k.1 - 1 - n, by omega⟩ := by
          simp only [Fin.mk.injEq]
          omega
        simp only [v, θ, hk0, hkn, hk1, hidx, ↓reduceDIte]
  have hfull : ∀ j : Fin n, (liftingMatrix n *ᵥ v) ⟨n + 1 + j.1, by omega⟩ = b j := by
    intro j
    rw [hv_eq, ← liftParam_eq_liftingMatrix_mulVec hn θ, liftParam_def, WithLp.ofLp_toLp 2]
    have h0 : ¬ ((⟨n + 1 + j.1, by omega⟩ : Fin (2 * n + 1)).1 = 0) := by dsimp; omega
    have hlt : ¬ ((⟨n + 1 + j.1, by omega⟩ : Fin (2 * n + 1)).1 < n) := by dsimp; omega
    have hne : ¬ ((⟨n + 1 + j.1, by omega⟩ : Fin (2 * n + 1)).1 = n) := by dsimp; omega
    rw [dite_eq_right (fun h ↦ False.elim (h0 h)),
      dite_eq_right (fun h ↦ False.elim (hlt h)),
      dite_eq_right (fun h ↦ False.elim (hne h))]
    have hk1 : ¬ ((⟨n + 1 + j.1 - 1, by omega⟩ : Fin (2 * n)).1 < n) := by dsimp; omega
    change (if hk : (⟨n + 1 + j.1 - 1, by omega⟩ : Fin (2 * n)).1 < n then
      a ⟨(⟨n + 1 + j.1 - 1, by omega⟩ : Fin (2 * n)).1, hk⟩
      else b ⟨(⟨n + 1 + j.1 - 1, by omega⟩ : Fin (2 * n)).1 - n, by omega⟩) = b j
    rw [dite_eq_right (fun h ↦ False.elim (hk1 h))]
    congr 1
    ext
    simp
  have hne_vec : truncatedLiftingMatrix n *ᵥ v ≠ liftingMatrix n *ᵥ v := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
    intro heq
    have hcoord := congr_fun heq ⟨n + 1 + j₀.1, by omega⟩
    rw [htrunc j₀, hfull j₀] at hcoord
    exact hj₀ hcoord.symm
  exact ⟨htrunc, hfull, hne_vec⟩

end LiftingMatrixErratum

end Papers.arxiv_2508_12225

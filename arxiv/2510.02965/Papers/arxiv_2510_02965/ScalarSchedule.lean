module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endrit Dosti, Sergiy A. Vorobyov,
   Themistoklis Charalambous, "Estimating Sequences with Memory for Minimizing Convex Non-smooth
   Composite Functions", arXiv:2510.02965, https://arxiv.org/abs/2510.02965. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized Composite Estimating Sequences and Scalar Convergence Schedules

This module formalizes the abstract generalized composite estimating-sequence framework and the
coupled scalar convergence-rate schedules for minimizing convex non-smooth composite objectives
in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.02965».IsGeneralizedCompositeEstimatingSeqWith`,
  `Papers.«arxiv-2510.02965».IsGeneralizedCompositeEstimatingSeq`: generalized composite
  estimating sequences equipped with bounded memory functions `ψ_k` on `Q ⊆ ℝ^n`.
* `Papers.«arxiv-2510.02965».sub_le_of_isGeneralizedCompositeEstimatingSeqWith`,
  `Papers.«arxiv-2510.02965».sub_le_of_isMinOn_isGeneralizedCompositeEstimatingSeqWith`,
  `Papers.«arxiv-2510.02965».sub_le_of_le_sInf_isGeneralizedCompositeEstimatingSeqWith`:
  objective-gap upper bounds induced by generalized composite estimating sequences.
* `Papers.«arxiv-2510.02965».estLambda`, `Papers.«arxiv-2510.02965».sigmaCurv`,
  `Papers.«arxiv-2510.02965».stepAlpha`, `Papers.«arxiv-2510.02965».stepGamma`,
  `Papers.«arxiv-2510.02965».scheduleGamma`, `Papers.«arxiv-2510.02965».scheduleAlpha`:
  recursive scalar weights, memory-augmented curvature parameters, quadratic step-size solutions,
  and coupled scalar rollouts.
* `Papers.«arxiv-2510.02965».two_mul_le_exp_sub_exp_neg`,
  `Papers.«arxiv-2510.02965».four_mul_sq_le_exp_sub_exp_neg_sq`: hyperbolic-sine lower bounds.
* `Papers.«arxiv-2510.02965».counterexample_lemma4_first_interval`,
  `Papers.«arxiv-2510.02965».counterexample_lemma4_second_interval`: explicit rational parameter
  schedules witnessing statement discrepancies in the published decay bounds for `λ_k`.
* `Papers.«arxiv-2510.02965».gamma_ge_convex_comb`,
  `Papers.«arxiv-2510.02965».estLambda_le_sinh_of_gt_mu`,
  `Papers.«arxiv-2510.02965».estLambda_le_inv_sq_of_gt_mu`,
  `Papers.«arxiv-2510.02965».estLambda_le_pow_of_pos_le_mu`,
  `Papers.«arxiv-2510.02965».estLambda_le_inv_sq_of_pos_le_mu`,
  `Papers.«arxiv-2510.02965».estLambda_le_of_gamma_zero`: sharp decay bounds for `λ_k` across all
  initialization regimes of `γ_0`.

## Source correspondence

* `\label{def__1}`, `\eqref{def_1}`: `IsGeneralizedCompositeEstimatingSeqWith`,
  `IsGeneralizedCompositeEstimatingSeq`, `isGeneralizedCompositeEstimatingSeqWith_zero`.
* `\label{SFGM_lemma_1}`: `sub_le_of_isGeneralizedCompositeEstimatingSeqWith`,
  `sub_le_of_isMinOn_isGeneralizedCompositeEstimatingSeqWith`,
  `sub_le_of_le_sInf_isGeneralizedCompositeEstimatingSeqWith`.
* `\eqref{lambda_recursive}`: `estLambda`, `estLambda_eq_prod`,
  `tendsto_estLambda_zero_of_not_summable`.
* `\eqref{gamma_expr}`, `\eqref{sigmaK}`, `\eqref{alpha_k_intuition}`, `\eqref{alpha_k_SFGM}`:
  `sigmaCurv`, `stepAlpha`, `stepGamma`, `mul_stepAlpha_sq_eq_stepGamma`,
  `stepAlpha_eq_sqrt_div`, `scheduleGamma`, `scheduleAlpha`.
* `\label{conv_analysis_lemma_1}`: `estLambda_le_sinh_of_gt_mu`, `estLambda_le_inv_sq_of_gt_mu`,
  `estLambda_le_pow_of_pos_le_mu`, `estLambda_le_inv_sq_of_pos_le_mu`,
  `estLambda_le_of_gamma_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2510_02965

/-! ### Generalized Composite Estimating Sequences -/

/-- The sequences `Φ` and `lam` form generalized composite estimating sequences of `F` on `Q`
with explicit memory sequence `ψ` if `lam k ≥ 0`, `lam k → 0`, each `ψ k` is bounded on `Q`, and
`Φ k x ≤ lam k * Φ 0 x + (1 - lam k) * (F x - ψ k x)` for all `k` and `x ∈ Q`. -/
def IsGeneralizedCompositeEstimatingSeqWith {n : ℕ}
    (Q : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ k, 0 ≤ lam k) ∧
    Filter.Tendsto lam Filter.atTop (nhds 0) ∧
    (∀ k, Bornology.IsBounded (ψ k '' Q)) ∧
    ∀ k, ∀ x ∈ Q, Φ k x ≤ lam k * Φ 0 x + (1 - lam k) * (F x - ψ k x)

theorem isGeneralizedCompositeEstimatingSeqWith_def {n : ℕ}
    (Q : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ =
      ((∀ k, 0 ≤ lam k) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        (∀ k, Bornology.IsBounded (ψ k '' Q)) ∧
        ∀ k, ∀ x ∈ Q, Φ k x ≤ lam k * Φ 0 x + (1 - lam k) * (F x - ψ k x)) :=
  rfl

@[simp, grind =]
theorem isGeneralizedCompositeEstimatingSeqWith_iff {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℕ → ℝ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ ↔
      (∀ k, 0 ≤ lam k) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        (∀ k, Bornology.IsBounded (ψ k '' Q)) ∧
        ∀ k, ∀ x ∈ Q, Φ k x ≤ lam k * Φ 0 x + (1 - lam k) * (F x - ψ k x) :=
  Iff.rfl

/-- The sequences `Φ` and `lam` form generalized composite estimating sequences of `F` on `Q`
if there exists a bounded memory sequence `ψ` witnessing the estimating inequality on `Q`. -/
def IsGeneralizedCompositeEstimatingSeq {n : ℕ}
    (Q : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) : Prop :=
  ∃ ψ, IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ

theorem isGeneralizedCompositeEstimatingSeq_def {n : ℕ}
    (Q : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) :
    IsGeneralizedCompositeEstimatingSeq Q F Φ lam =
      ∃ ψ, IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ :=
  rfl

@[simp, grind =]
theorem isGeneralizedCompositeEstimatingSeq_iff {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℕ → ℝ} :
    IsGeneralizedCompositeEstimatingSeq Q F Φ lam ↔
      ∃ ψ, IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ :=
  Iff.rfl

/-- Any explicit memory witness yields a generalized composite estimating sequence. -/
theorem IsGeneralizedCompositeEstimatingSeqWith.isGeneralizedCompositeEstimatingSeq {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℕ → ℝ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ) :
    IsGeneralizedCompositeEstimatingSeq Q F Φ lam :=
  ⟨ψ, h⟩

/-- When the memory term vanishes identically (`ψ = 0`), generalized composite estimating sequences
reduce to standard composite estimating sequences on `Q`. -/
theorem isGeneralizedCompositeEstimatingSeqWith_zero {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℕ → ℝ} :
    IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam 0 ↔
      (∀ k, 0 ≤ lam k) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        ∀ k, ∀ x ∈ Q, Φ k x ≤ lam k * Φ 0 x + (1 - lam k) * F x := by
  rw [isGeneralizedCompositeEstimatingSeqWith_iff]
  have hBdd : Bornology.IsBounded ((fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) '' Q) := by
    refine Bornology.IsBounded.subset (Bornology.isBounded_singleton (x := (0 : ℝ))) ?_
    rintro _ ⟨_, _, rfl⟩
    exact Set.mem_singleton 0
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, fun k x hx ↦ by simpa using h4 k x hx⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨h1, h2, fun _ ↦ hBdd, fun k x hx ↦ by simpa using h4 k x hx⟩

/-! ### Objective-Gap Bounds from Generalized Composite Estimating Sequences -/

/-- If `F (xSeq k) ≤ Φ k x` for all `x ∈ Q`, then any generalized composite estimating sequence
bounds `F (xSeq k) - F xStar` at any feasible point `xStar ∈ Q` in terms of `lam k`, the initial
gap `Φ 0 xStar - F xStar`, and the memory term `ψ k xStar`. -/
theorem sub_le_of_isGeneralizedCompositeEstimatingSeqWith {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℕ → ℝ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hEst : IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ)
    (hxStar : xStar ∈ Q) (hPhiMin : ∀ x ∈ Q, F (xSeq k) ≤ Φ k x) :
    F (xSeq k) - F xStar ≤ lam k * (Φ 0 xStar - F xStar) - (1 - lam k) * ψ k xStar := by
  have h1 : F (xSeq k) ≤ Φ k xStar := hPhiMin xStar hxStar
  have h2 : Φ k xStar ≤ lam k * Φ 0 xStar + (1 - lam k) * (F xStar - ψ k xStar) :=
    hEst.2.2.2 k xStar hxStar
  linarith

/-- For a minimizer `xStar ∈ Q` of `F` on `Q` and a feasible iterate `xSeq k ∈ Q` satisfying
`∀ x ∈ Q, F (xSeq k) ≤ Φ k x`, the optimality gap `F (xSeq k) - F xStar` is non-negative and
bounded above by `lam k * (Φ 0 xStar - F xStar) - (1 - lam k) * ψ k xStar`. -/
theorem sub_le_of_isMinOn_isGeneralizedCompositeEstimatingSeqWith {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℕ → ℝ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hEst : IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ)
    (hxStar : xStar ∈ Q) (hMin : IsMinOn F Q xStar) (hxSeq : xSeq k ∈ Q)
    (hPhiMin : ∀ x ∈ Q, F (xSeq k) ≤ Φ k x) :
    0 ≤ F (xSeq k) - F xStar ∧
      F (xSeq k) - F xStar ≤ lam k * (Φ 0 xStar - F xStar) - (1 - lam k) * ψ k xStar := by
  refine ⟨sub_nonneg.mpr (isMinOn_iff.mp hMin (xSeq k) hxSeq), ?_⟩
  exact sub_le_of_isGeneralizedCompositeEstimatingSeqWith hEst hxStar hPhiMin

/-- When `Φ k` is bounded below on `Q` and `F (xSeq k) ≤ sInf (Φ k '' Q)`, `F (xSeq k)` lies below
`Φ k` across `Q` and satisfies the generalized composite estimating-sequence gap bound at any
`xStar ∈ Q`. -/
theorem sub_le_of_le_sInf_isGeneralizedCompositeEstimatingSeqWith {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℕ → ℝ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hEst : IsGeneralizedCompositeEstimatingSeqWith Q F Φ lam ψ)
    (hxStar : xStar ∈ Q) (hBdd : BddBelow (Φ k '' Q))
    (hLe : F (xSeq k) ≤ sInf (Φ k '' Q)) :
    (∀ x ∈ Q, F (xSeq k) ≤ Φ k x) ∧
      F (xSeq k) - F xStar ≤ lam k * (Φ 0 xStar - F xStar) - (1 - lam k) * ψ k xStar := by
  have hPhiMin : ∀ x ∈ Q, F (xSeq k) ≤ Φ k x := fun x hx ↦
    hLe.trans (csInf_le hBdd ⟨x, hx, rfl⟩)
  exact ⟨hPhiMin, sub_le_of_isGeneralizedCompositeEstimatingSeqWith hEst hxStar hPhiMin⟩

/-! ### Scalar Estimating-Sequence Schedule -/

/-- Recursive estimating-sequence weight `λ_0 = 1`, `λ_{k+1} = (1 - α_k) λ_k`. -/
def estLambda (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - α k) * estLambda α k

theorem estLambda_def (α : ℕ → ℝ) (k : ℕ) :
    estLambda α k = match k with
      | 0 => 1
      | k + 1 => (1 - α k) * estLambda α k := by
  cases k <;> rfl

@[simp, grind =]
theorem estLambda_zero (α : ℕ → ℝ) : estLambda α 0 = 1 :=
  rfl

@[simp, grind =]
theorem estLambda_succ (α : ℕ → ℝ) (k : ℕ) :
    estLambda α (k + 1) = (1 - α k) * estLambda α k :=
  rfl

/-- Explicit finite-product representation `λ_k = ∏_{j=0}^{k-1} (1 - α_j)`. -/
theorem estLambda_eq_prod (α : ℕ → ℝ) (k : ℕ) :
    estLambda α k = ∏ j ∈ Finset.range k, (1 - α j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [estLambda_succ, ih, Finset.prod_range_succ, mul_comm]

/-- Non-negativity of `estLambda α k` when `α j ≤ 1` for all `j < k`. -/
theorem estLambda_nonneg {α : ℕ → ℝ} {k : ℕ} (hα : ∀ j < k, α j ≤ 1) :
    0 ≤ estLambda α k := by
  rw [estLambda_eq_prod]
  refine Finset.prod_nonneg fun j hj ↦ ?_
  linarith [hα j (Finset.mem_range.mp hj)]

/-- Strict positivity of `estLambda α k` when `α j < 1` for all `j < k`. -/
theorem estLambda_pos {α : ℕ → ℝ} {k : ℕ} (hα : ∀ j < k, α j < 1) :
    0 < estLambda α k := by
  rw [estLambda_eq_prod]
  refine Finset.prod_pos fun j hj ↦ ?_
  linarith [hα j (Finset.mem_range.mp hj)]

/-- Upper bound `estLambda α k ≤ 1` when `0 ≤ α j ≤ 1` for all `j < k`. -/
theorem estLambda_le_one {α : ℕ → ℝ} {k : ℕ} (hα : ∀ j < k, 0 ≤ α j ∧ α j ≤ 1) :
    estLambda α k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [estLambda_succ]
    have hk := hα k (Nat.lt_succ_self k)
    have hprev : estLambda α k ≤ 1 := ih fun j hj ↦ hα j (Nat.lt_succ_of_lt hj)
    have hnonneg : 0 ≤ estLambda α k :=
      estLambda_nonneg fun j hj ↦ (hα j (Nat.lt_succ_of_lt hj)).2
    nlinarith

/-- Monotonicity (`Antitone`) of `estLambda α` when `0 ≤ α j ≤ 1` for all `j`. -/
theorem estLambda_antitone {α : ℕ → ℝ} (hα : ∀ j, 0 ≤ α j ∧ α j ≤ 1) :
    Antitone (estLambda α) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [estLambda_succ]
  have hnonneg : 0 ≤ estLambda α k := estLambda_nonneg fun j _ ↦ (hα j).2
  have hk := hα k
  nlinarith

/-- If `α k ∈ (0, 1)` for all `k` and `∑ α_k` diverges, then `estLambda α k → 0` as `k → ∞`. -/
theorem tendsto_estLambda_zero_of_not_summable {α : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Ioo 0 1) (hsum : ¬ Summable α) :
    Filter.Tendsto (estLambda α) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ k, 0 ≤ estLambda α k := fun k ↦
    estLambda_nonneg fun j _ ↦ (hα j).2.le
  have hle_exp : ∀ k, estLambda α k ≤ Real.exp (-∑ j ∈ Finset.range k, α j) := by
    intro k
    have hprod_le : ∀ m, ∏ j ∈ Finset.range m, (1 - α j) ≤
        ∏ j ∈ Finset.range m, Real.exp (-α j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hm1 : 0 ≤ 1 - α m := by linarith [(hα m).2]
        have hm2 : 1 - α m ≤ Real.exp (-α m) := by linarith [Real.add_one_le_exp (-α m)]
        have hp_nn : 0 ≤ ∏ j ∈ Finset.range m, (1 - α j) :=
          Finset.prod_nonneg fun j _ ↦ by linarith [(hα j).2]
        exact mul_le_mul ih hm2 hm1 (Real.exp_sum (Finset.range m) _ ▸ (Real.exp_pos _).le)
    calc
      estLambda α k = ∏ j ∈ Finset.range k, (1 - α j) := estLambda_eq_prod α k
      _ ≤ ∏ j ∈ Finset.range k, Real.exp (-α j) := hprod_le k
      _ = Real.exp (∑ j ∈ Finset.range k, -α j) := (Real.exp_sum (Finset.range k) _).symm
      _ = Real.exp (-∑ j ∈ Finset.range k, α j) := by rw [Finset.sum_neg_distrib]
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, α j)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hα k).1.le).mp hsum
  have hexp_zero : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-∑ j ∈ Finset.range k, α j))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)
  exact squeeze_zero hnonneg hle_exp hexp_zero

/-- Memory-augmented curvature parameter `σ_k = μ_{\hat{f}} + ∑_{j=1}^{k-1} β_{j,k} γ_j`. -/
def sigmaCurv (μ_fHat : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  μ_fHat + ∑ j ∈ Finset.Ico 1 k, β j k * γ j

theorem sigmaCurv_def (μ_fHat : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    sigmaCurv μ_fHat β γ k = μ_fHat + ∑ j ∈ Finset.Ico 1 k, β j k * γ j :=
  rfl

@[simp, grind =]
theorem sigmaCurv_zero (μ_fHat : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) :
    sigmaCurv μ_fHat β γ 0 = μ_fHat := by
  simp [sigmaCurv]

@[simp, grind =]
theorem sigmaCurv_one (μ_fHat : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) :
    sigmaCurv μ_fHat β γ 1 = μ_fHat := by
  simp [sigmaCurv]

/-- When the memory weights and curvature iterates on `[1, k)` are non-negative,
`μ_{\hat{f}} ≤ sigmaCurv μ_fHat β γ k`. -/
theorem le_sigmaCurv_of_nonneg {μ_fHat : ℝ} {β : ℕ → ℕ → ℝ} {γ : ℕ → ℝ} {k : ℕ}
    (hβ : ∀ j ∈ Finset.Ico 1 k, 0 ≤ β j k) (hγ : ∀ j ∈ Finset.Ico 1 k, 0 ≤ γ j) :
    μ_fHat ≤ sigmaCurv μ_fHat β γ k := by
  rw [sigmaCurv_def, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hβ j hj) (hγ j hj)

/-- Positive root `α = (σ - γ + √((σ - γ)^2 + 4 L γ)) / (2 L)` solving `L α^2 = (1 - α) γ + α σ`. -/
noncomputable def stepAlpha (L γ σ : ℝ) : ℝ :=
  (σ - γ + Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ)) / (2 * L)

theorem stepAlpha_def (L γ σ : ℝ) :
    stepAlpha L γ σ = (σ - γ + Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ)) / (2 * L) :=
  rfl

/-- Single-step curvature update `γ_+ = (1 - α) γ + α σ`. -/
def stepGamma (α γ σ : ℝ) : ℝ :=
  (1 - α) * γ + α * σ

theorem stepGamma_def (α γ σ : ℝ) :
    stepGamma α γ σ = (1 - α) * γ + α * σ :=
  rfl

/-- Quadratic equilibrium identity `L α^2 = (1 - α) γ + α σ` for `α = stepAlpha L γ σ`. -/
theorem mul_stepAlpha_sq_eq_stepGamma {L γ σ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) :
    L * stepAlpha L γ σ ^ 2 = stepGamma (stepAlpha L γ σ) γ σ := by
  have hdisc : 0 ≤ (σ - γ) ^ 2 + 4 * L * γ := by positivity
  set s := Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ)
  have hs_sq : s ^ 2 = (σ - γ) ^ 2 + 4 * L * γ := Real.sq_sqrt hdisc
  have h4L : 4 * L * (L * stepAlpha L γ σ ^ 2) =
      4 * L * stepGamma (stepAlpha L γ σ) γ σ := by
    rw [stepAlpha_def, stepGamma_def]
    have hL_ne : L ≠ 0 := hL.ne'
    have h1 : 4 * L * (L * ((σ - γ + s) / (2 * L)) ^ 2) = (σ - γ + s) ^ 2 := by
      field_simp [hL_ne]
      ring
    have h2 : 4 * L * ((1 - (σ - γ + s) / (2 * L)) * γ + (σ - γ + s) / (2 * L) * σ) =
        4 * L * γ + 2 * (σ - γ) * (σ - γ + s) := by
      field_simp [hL_ne]
      ring
    rw [h1, h2]
    linear_combination hs_sq
  exact mul_left_cancel₀ (by positivity : 4 * L ≠ 0) h4L

/-- Non-negativity of `stepAlpha L γ σ` for `0 < L` and `0 ≤ γ`. -/
theorem stepAlpha_nonneg {L γ σ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) :
    0 ≤ stepAlpha L γ σ := by
  rw [stepAlpha_def]
  refine div_nonneg ?_ (by positivity)
  have hle : γ - σ ≤ Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  linarith

/-- Non-negativity of `stepGamma α γ σ` when `α ∈ [0, 1]` and `γ, σ ≥ 0`. -/
theorem stepGamma_nonneg {α γ σ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) :
    0 ≤ stepGamma α γ σ := by
  rw [stepGamma_def]
  nlinarith

/-- Square-root characterization `stepAlpha L γ σ = √(stepGamma (stepAlpha L γ σ) γ σ / L)`. -/
theorem stepAlpha_eq_sqrt_div {L γ σ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) :
    stepAlpha L γ σ = Real.sqrt (stepGamma (stepAlpha L γ σ) γ σ / L) := by
  rw [← mul_stepAlpha_sq_eq_stepGamma hL hγ, mul_div_cancel_left₀ _ hL.ne',
    Real.sqrt_sq (stepAlpha_nonneg hL hγ)]

/-- Strict positivity of `stepAlpha L γ σ` when `0 < L`, `γ, σ ≥ 0`, and `0 < γ ∨ 0 < σ`. -/
theorem stepAlpha_pos {L γ σ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hpos : 0 < γ ∨ 0 < σ) :
    0 < stepAlpha L γ σ := by
  rw [stepAlpha_def]
  refine div_pos ?_ (by positivity)
  rcases hpos with hγ_pos | hσ_pos
  · have hlt : γ - σ < Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ) := by
      rcases lt_or_ge (γ - σ) 0 with hneg | hnn
      · exact hneg.trans_le (Real.sqrt_nonneg _)
      · refine (Real.lt_sqrt hnn).mpr ?_
        nlinarith
    linarith
  · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · have hsqrt : Real.sqrt ((σ - 0) ^ 2 + 4 * L * 0) = σ := by
        simp [Real.sqrt_sq hσ]
      linarith
    · have hlt : γ - σ < Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ) := by
        rcases lt_or_ge (γ - σ) 0 with hneg | hnn
        · exact hneg.trans_le (Real.sqrt_nonneg _)
        · refine (Real.lt_sqrt hnn).mpr ?_
          nlinarith
      linarith

/-- Strict upper bound `stepAlpha L γ σ < 1` when `0 < L`, `0 ≤ γ`, and `σ < L`. -/
theorem stepAlpha_lt_one {L γ σ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) (hσL : σ < L) :
    stepAlpha L γ σ < 1 := by
  rw [stepAlpha_def, div_lt_one (by positivity)]
  suffices Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ) < 2 * L + γ - σ by linarith
  refine (Real.sqrt_lt' (by linarith)).mpr ?_
  nlinarith

/-- Non-strict upper bound `stepAlpha L γ σ ≤ 1` when `0 < L`, `0 ≤ γ`, and `σ ≤ L`. -/
theorem stepAlpha_le_one {L γ σ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) (hσL : σ ≤ L) :
    stepAlpha L γ σ ≤ 1 := by
  rw [stepAlpha_def, div_le_one (by positivity)]
  suffices Real.sqrt ((σ - γ) ^ 2 + 4 * L * γ) ≤ 2 * L + γ - σ by linarith
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith

/-- Prefix builder for the coupled scalar curvature sequence `scheduleGamma`. -/
noncomputable def scheduleGammaAux (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) :
    ℕ → ℕ → ℝ
  | 0 => fun _ ↦ γ₀
  | k + 1 =>
    let g := scheduleGammaAux μ_fHat γ₀ L β k
    let σ := sigmaCurv μ_fHat β g k
    let α := stepAlpha (L k) (g k) σ
    Function.update g (k + 1) (stepGamma α (g k) σ)

private theorem scheduleGammaAux_stabilize (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) :
    ∀ {k m : ℕ}, k ≤ m →
      scheduleGammaAux μ_fHat γ₀ L β m k = scheduleGammaAux μ_fHat γ₀ L β k k := by
  intro k m hkm
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hne : k ≠ m + 1 := ne_of_lt hlt
      simp [scheduleGammaAux, Function.update_of_ne hne, ih hkm']

/-- Coupled curvature rollout `γ_k` driven by step-size sequence `L` and memory weights `β`:
`γ_0 = γ₀` and `γ_{k+1} = stepGamma (stepAlpha (L k) γ_k σ_k) γ_k σ_k` where
`σ_k = sigmaCurv μ_fHat β γ k`. -/
noncomputable def scheduleGamma (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  scheduleGammaAux μ_fHat γ₀ L β k k

@[simp, grind =]
theorem scheduleGamma_zero (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) :
    scheduleGamma μ_fHat γ₀ L β 0 = γ₀ :=
  rfl

theorem scheduleGamma_def (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (k : ℕ) :
    scheduleGamma μ_fHat γ₀ L β k = scheduleGammaAux μ_fHat γ₀ L β k k :=
  rfl

@[simp, grind =]
theorem scheduleGamma_succ (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (k : ℕ) :
    scheduleGamma μ_fHat γ₀ L β (k + 1) =
      stepGamma
        (stepAlpha (L k) (scheduleGamma μ_fHat γ₀ L β k)
          (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k))
        (scheduleGamma μ_fHat γ₀ L β k)
        (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k) := by
  have hsigma : sigmaCurv μ_fHat β (scheduleGammaAux μ_fHat γ₀ L β k) k =
      sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k := by
    rw [sigmaCurv_def, sigmaCurv_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := le_of_lt (Finset.mem_Ico.mp hj).2
    rw [scheduleGamma, scheduleGammaAux_stabilize μ_fHat γ₀ L β hjk]
  change Function.update (scheduleGammaAux μ_fHat γ₀ L β k) (k + 1)
    (stepGamma
      (stepAlpha (L k) (scheduleGammaAux μ_fHat γ₀ L β k k)
        (sigmaCurv μ_fHat β (scheduleGammaAux μ_fHat γ₀ L β k) k))
      (scheduleGammaAux μ_fHat γ₀ L β k k)
      (sigmaCurv μ_fHat β (scheduleGammaAux μ_fHat γ₀ L β k) k)) (k + 1) = _
  rw [Function.update_self, hsigma]
  rfl

/-- Coupled step-weight sequence `α_k = stepAlpha (L k) γ_k σ_k` associated with `scheduleGamma`. -/
noncomputable def scheduleAlpha (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  stepAlpha (L k) (scheduleGamma μ_fHat γ₀ L β k)
    (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k)

theorem scheduleAlpha_def (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (k : ℕ) :
    scheduleAlpha μ_fHat γ₀ L β k =
      stepAlpha (L k) (scheduleGamma μ_fHat γ₀ L β k)
        (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k) :=
  rfl

/-- Recurrence `scheduleGamma ... (k + 1) = stepGamma (scheduleAlpha ... k) ...`. -/
theorem scheduleGamma_succ_eq_stepGamma_scheduleAlpha (μ_fHat γ₀ : ℝ) (L : ℕ → ℝ)
    (β : ℕ → ℕ → ℝ) (k : ℕ) :
    scheduleGamma μ_fHat γ₀ L β (k + 1) =
      stepGamma (scheduleAlpha μ_fHat γ₀ L β k) (scheduleGamma μ_fHat γ₀ L β k)
        (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k) :=
  scheduleGamma_succ μ_fHat γ₀ L β k

/-- Non-negativity of `scheduleGamma` across all iterations whenever `0 ≤ γ₀` and `0 < L k`. -/
theorem scheduleGamma_nonneg {μ_fHat γ₀ : ℝ} {L : ℕ → ℝ} {β : ℕ → ℕ → ℝ}
    (hγ₀ : 0 ≤ γ₀) (hL : ∀ k, 0 < L k) :
    ∀ k, 0 ≤ scheduleGamma μ_fHat γ₀ L β k := by
  intro k
  induction k with
  | zero => simpa using hγ₀
  | succ k ih =>
    rw [scheduleGamma_succ, ← mul_stepAlpha_sq_eq_stepGamma (hL k) ih]
    have hLk : 0 < L k := hL k
    positivity

/-! ### Hyperbolic-Sine Convexity and Lower Bounds -/

private theorem hasDerivAt_exp_sub_exp_neg (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp t - Real.exp (-t)) (Real.exp x + Real.exp (-x)) x := by
  have h1 := Real.hasDerivAt_exp x
  have h2 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hsub : HasDerivAt (fun t ↦ Real.exp t - Real.exp (-t))
      (Real.exp x - Real.exp (-x) * -1) x := h1.sub h2
  convert hsub using 1
  ring

private theorem hasDerivAt_exp_add_exp_neg (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp t + Real.exp (-t)) (Real.exp x - Real.exp (-x)) x := by
  have h1 := Real.hasDerivAt_exp x
  have h2 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hadd : HasDerivAt (fun t ↦ Real.exp t + Real.exp (-t))
      (Real.exp x + Real.exp (-x) * -1) x := h1.add h2
  convert hadd using 1
  ring

private theorem convexOn_Ici_exp_sub_exp_neg :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ Real.exp t - Real.exp (-t)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) ?_
    (fun x _ ↦ (hasDerivAt_exp_sub_exp_neg x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_exp_add_exp_neg x).hasDerivWithinAt) ?_
  · fun_prop
  · intro x hx
    have hx0 : 0 < x := by simpa [interior_Ici] using hx
    have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Hyperbolic-sine lower bound `2 u ≤ e^u - e^{-u}` for all `u ≥ 0`. -/
theorem two_mul_le_exp_sub_exp_neg (u : ℝ) (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hderiv0 : HasDerivAt (fun t ↦ Real.exp t - Real.exp (-t)) 2 0 := by
      convert hasDerivAt_exp_sub_exp_neg 0 using 1
      simp
      norm_num
    have hslope := convexOn_Ici_exp_sub_exp_neg.le_slope_of_hasDerivAt
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu_pos hderiv0
    rw [slope_def_field] at hslope
    simp only [Real.exp_zero, neg_zero, sub_self, sub_zero] at hslope
    exact (le_div_iff₀ hu_pos).mp hslope

/-- Squared hyperbolic-sine lower bound `4 u^2 ≤ (e^u - e^{-u})^2` for all `u ≥ 0`. -/
theorem four_mul_sq_le_exp_sub_exp_neg_sq {u : ℝ} (hu : 0 ≤ u) :
    4 * u ^ 2 ≤ (Real.exp u - Real.exp (-u)) ^ 2 := by
  have h := two_mul_le_exp_sub_exp_neg u hu
  nlinarith

/-! ### Counterexamples to Published Scalar Decay Inequalities -/

/-- Counterexample in the first initialization interval `[0, μ_{\hat{f}})`: with `μ_{\hat{f}} = 1`,
`L_k = 4`, `β = 0`, and `γ_0 = 0`, step `k = 1` produces `λ_1 = 3 / 4`, exceeding both
`2 / (1 + 1)^2 = 1 / 2` and the published hyperbolic-sine expression at `k = 1`. -/
theorem counterexample_lemma4_first_interval :
    let μ_fHat : ℝ := 1
    let L : ℕ → ℝ := fun _ ↦ 4
    let β : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    let γ₀ : ℝ := 0
    γ₀ ∈ Set.Ico 0 μ_fHat ∧
      0 < μ_fHat ∧
      (∀ k, 0 < L k) ∧
      estLambda (scheduleAlpha μ_fHat γ₀ L β) 1 = 3 / 4 ∧
      2 / (1 + 1 : ℝ) ^ 2 < estLambda (scheduleAlpha μ_fHat γ₀ L β) 1 ∧
      2 * μ_fHat /
          (L 1 *
            (Real.exp ((1 + 1 : ℝ) / 2 *
                Real.sqrt (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) 1 / L 1)) -
              Real.exp (-((1 + 1 : ℝ) / 2 *
                Real.sqrt (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) 1 / L 1)))) ^ 2) <
        estLambda (scheduleAlpha μ_fHat γ₀ L β) 1 := by
  dsimp only
  have hsqrt1 : Real.sqrt ((1 - 0 : ℝ) ^ 2 + 4 * 4 * 0) = 1 := by norm_num
  have hα0 : scheduleAlpha 1 0 (fun _ ↦ 4) (fun _ _ ↦ 0) 0 = 1 / 4 := by
    rw [scheduleAlpha_def, scheduleGamma_zero, sigmaCurv_zero, stepAlpha_def, hsqrt1]
    norm_num
  have hlam1 : estLambda (scheduleAlpha 1 0 (fun _ ↦ 4) (fun _ _ ↦ 0)) 1 = 3 / 4 := by
    rw [estLambda_succ, estLambda_zero, hα0]
    norm_num
  have hσ1 : sigmaCurv 1 (fun _ _ ↦ 0) (scheduleGamma 1 0 (fun _ ↦ 4) (fun _ _ ↦ 0)) 1 = 1 :=
    sigmaCurv_one _ _ _
  have hu_eq : (1 + 1 : ℝ) / 2 * Real.sqrt (1 / 4) = 1 / 2 := by
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num
  have hexp_ge : (1 : ℝ) ≤ (Real.exp (1 / 2) - Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
    have h4 := four_mul_sq_le_exp_sub_exp_neg_sq (u := (1 / 2 : ℝ)) (by norm_num)
    linarith
  refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, hlam1, by rw [hlam1]; norm_num, ?_⟩
  rw [hσ1, hu_eq, hlam1]
  have hden_pos : 0 < 4 * (Real.exp (1 / 2) - Real.exp (-(1 / 2 : ℝ))) ^ 2 := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- Counterexample in the second initialization interval `[2 μ_{\hat{f}}, 3 L_0 + μ_{\hat{f}}]`:
with `μ_{\hat{f}} = 1`, `L_k = 10`, `γ_0 = 28`, and `β_{1,2} = 5 / 32` (all other `β_{j,k} = 0`),
all memory constraints `∑_{j=1}^{k-1} β_{j,k} γ_j ≤ min(γ_k, μ_{\hat{f}})` hold across every `k`,
yet at `k = 2` the published hyperbolic-sine bound using `σ_2 / L_2` is strictly smaller than
`λ_2`. -/
theorem counterexample_lemma4_second_interval :
    let μ_fHat : ℝ := 1
    let L : ℕ → ℝ := fun _ ↦ 10
    let γ₀ : ℝ := 28
    let β : ℕ → ℕ → ℝ := fun j k ↦ if j = 1 ∧ k = 2 then (5 / 32 : ℝ) else 0
    γ₀ ∈ Set.Icc (2 * μ_fHat) (3 * L 0 + μ_fHat) ∧
      (∀ j k, β j k ∈ Set.Icc 0 1) ∧
      (∀ k, ∑ j ∈ Finset.Ico 1 k, β j k * scheduleGamma μ_fHat γ₀ L β j ≤
        min (scheduleGamma μ_fHat γ₀ L β k) μ_fHat) ∧
      4 * μ_fHat /
          ((γ₀ - μ_fHat) *
            (Real.exp ((2 + 1 : ℝ) / 2 *
                Real.sqrt (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) 2 / L 2)) -
              Real.exp (-((2 + 1 : ℝ) / 2 *
                Real.sqrt (sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) 2 / L 2)))) ^ 2) <
        estLambda (scheduleAlpha μ_fHat γ₀ L β) 2 := by
  dsimp only
  set β : ℕ → ℕ → ℝ := fun j k ↦ if j = 1 ∧ k = 2 then (5 / 32 : ℝ) else 0
  set L : ℕ → ℝ := fun _ ↦ 10
  have hα0 : scheduleAlpha 1 28 L β 0 = 4 / 5 := by
    rw [scheduleAlpha_def, scheduleGamma_zero, sigmaCurv_zero, stepAlpha_def]
    have hs : Real.sqrt ((1 - 28 : ℝ) ^ 2 + 4 * L 0 * 28) = 43 := by
      rw [show ((1 - 28 : ℝ) ^ 2 + 4 * L 0 * 28) = (43 : ℝ) ^ 2 by norm_num [L],
        Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num [L]
  have hγ1 : scheduleGamma 1 28 L β 1 = 32 / 5 := by
    rw [scheduleGamma_succ_eq_stepGamma_scheduleAlpha, hα0, scheduleGamma_zero, sigmaCurv_zero,
      stepGamma_def]
    norm_num
  have hα1_lt : scheduleAlpha 1 28 L β 1 < 29 / 50 := by
    rw [scheduleAlpha_def, hγ1, sigmaCurv_one, stepAlpha_def]
    rw [div_lt_iff₀ (by norm_num [L])]
    suffices Real.sqrt ((1 - 32 / 5 : ℝ) ^ 2 + 4 * L 1 * (32 / 5)) < 17 by linarith
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    norm_num [L]
  have hα1_nonneg : 0 ≤ scheduleAlpha 1 28 L β 1 := by
    rw [scheduleAlpha_def]
    exact stepAlpha_nonneg (by norm_num [L]) (by rw [hγ1]; norm_num)
  have hγ2_gt : 1 < scheduleGamma 1 28 L β 2 := by
    rw [scheduleGamma_succ_eq_stepGamma_scheduleAlpha, hγ1, sigmaCurv_one, stepGamma_def]
    linarith
  have hlam2_gt : 21 / 250 < estLambda (scheduleAlpha 1 28 L β) 2 := by
    rw [estLambda_succ, estLambda_succ, estLambda_zero, hα0]
    linarith
  have hsum_eq : ∀ k, ∑ j ∈ Finset.Ico 1 k, β j k * scheduleGamma 1 28 L β j =
      if k = 2 then 1 else 0 := by
    intro k
    split_ifs with hk
    · subst hk
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, hγ1]
      simp [β]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hβ0 : β j k = 0 := by simp [β, hk]
      rw [hβ0, zero_mul]
  have hσ_range : ∀ k, 1 ≤ sigmaCurv 1 β (scheduleGamma 1 28 L β) k ∧
      sigmaCurv 1 β (scheduleGamma 1 28 L β) k ≤ L k := by
    intro k
    rw [sigmaCurv_def, hsum_eq k]
    split_ifs <;> norm_num [L]
  have hγ_ge_one : ∀ k, 1 ≤ scheduleGamma 1 28 L β k := by
    intro k
    induction k with
    | zero =>
      rw [scheduleGamma_zero]
      norm_num
    | succ k ih =>
      rw [scheduleGamma_succ_eq_stepGamma_scheduleAlpha, stepGamma_def]
      have hαk_nn : 0 ≤ scheduleAlpha 1 28 L β k := by
        rw [scheduleAlpha_def]
        exact stepAlpha_nonneg (by norm_num [L]) (by linarith)
      have hαk_le : scheduleAlpha 1 28 L β k ≤ 1 := by
        rw [scheduleAlpha_def]
        exact stepAlpha_le_one (by norm_num [L]) (by linarith) (hσ_range k).2
      have hσk_ge : 1 ≤ sigmaCurv 1 β (scheduleGamma 1 28 L β) k := (hσ_range k).1
      nlinarith
  have hmem_cond : ∀ k, ∑ j ∈ Finset.Ico 1 k, β j k * scheduleGamma 1 28 L β j ≤
      min (scheduleGamma 1 28 L β k) 1 := by
    intro k
    rw [hsum_eq k]
    split_ifs with hk
    · subst hk
      exact le_min hγ2_gt.le le_rfl
    · exact le_min (by linarith [hγ_ge_one k]) (by norm_num)
  have hσ2 : sigmaCurv 1 β (scheduleGamma 1 28 L β) 2 = 2 := by
    rw [sigmaCurv_def, hsum_eq 2]
    norm_num
  have hexp_ge : 9 / 5 ≤
      (Real.exp ((2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10)) -
        Real.exp (-((2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10)))) ^ 2 := by
    have hu_nn : 0 ≤ (2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10) := by positivity
    have h4 := four_mul_sq_le_exp_sub_exp_neg_sq hu_nn
    have hsq : 4 * ((2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10)) ^ 2 = 9 / 5 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  refine ⟨by norm_num [L], ?_, hmem_cond, ?_⟩
  · intro j k
    split_ifs <;> constructor <;> norm_num
  · rw [hσ2]
    have hden_pos : 0 < (28 - 1 : ℝ) *
        (Real.exp ((2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10)) -
          Real.exp (-((2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10)))) ^ 2 := by
      nlinarith
    have hub : 4 * (1 : ℝ) /
        ((28 - 1 : ℝ) *
          (Real.exp ((2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10)) -
            Real.exp (-((2 + 1 : ℝ) / 2 * Real.sqrt (2 / 10)))) ^ 2) ≤ 20 / 243 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    linarith

/-! ### Sharp Scalar Decay Rates Across All Regimes of `γ_0` -/

/-- For any scalar rollout satisfying `γ_0 = γ₀`, `α_j = stepAlpha (L j) (γ j) (σ j)`, and
`γ_{j+1} = stepGamma (α j) (γ j) (σ j)` with `μ_{\hat{f}} ≤ σ_j ≤ L_j`, each curvature iterate
remains non-negative and satisfies the convex-combination lower bound
`λ_k γ₀ + (1 - λ_k) μ_{\hat{f}} ≤ γ_k`. -/
theorem gamma_ge_convex_comb {γ₀ μ_fHat : ℝ} {L σ γ α : ℕ → ℝ}
    (hγ0 : γ 0 = γ₀)
    (hα : ∀ j, α j = stepAlpha (L j) (γ j) (σ j))
    (hγ : ∀ j, γ (j + 1) = stepGamma (α j) (γ j) (σ j))
    (hγ₀ : 0 ≤ γ₀) (hμ : 0 ≤ μ_fHat)
    (hL : ∀ j, 0 < L j) (hσ : ∀ j, μ_fHat ≤ σ j ∧ σ j ≤ L j) :
    ∀ k, 0 ≤ γ k ∧ estLambda α k * γ₀ + (1 - estLambda α k) * μ_fHat ≤ γ k := by
  intro k
  induction k with
  | zero =>
    rw [hγ0, estLambda_zero]
    exact ⟨hγ₀, by ring_nf; exact le_rfl⟩
  | succ k ih =>
    have hαk_nn : 0 ≤ α k := by
      rw [hα k]
      exact stepAlpha_nonneg (hL k) ih.1
    have hαk_le : α k ≤ 1 := by
      rw [hα k]
      exact stepAlpha_le_one (hL k) ih.1 (hσ k).2
    have hσk_nn : 0 ≤ σ k := hμ.trans (hσ k).1
    have hγ_succ_nn : 0 ≤ γ (k + 1) := by
      rw [hγ k]
      exact stepGamma_nonneg hαk_nn hαk_le ih.1 hσk_nn
    refine ⟨hγ_succ_nn, ?_⟩
    rw [hγ k, stepGamma_def, estLambda_succ]
    have h1 : (1 - α k) * (estLambda α k * γ₀ + (1 - estLambda α k) * μ_fHat) ≤
        (1 - α k) * γ k :=
      mul_le_mul_of_nonneg_left ih.2 (by linarith)
    have h2 : α k * μ_fHat ≤ α k * σ k :=
      mul_le_mul_of_nonneg_left (hσ k).1 hαk_nn
    linarith

private theorem exp_half_sub_exp_neg_half_sq_le :
    (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) ^ 2 ≤ 4 / 3 := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have hprod : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_pos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by nlinarith
  have hp4_pos : Real.exp (1 / 2 : ℝ) ≤ (8 / 7 : ℝ) ^ 4 := by
    have heq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    exact pow_le_pow_left₀ hexp_pos.le h2 4
  have hp4_neg : (7 / 8 : ℝ) ^ 4 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have heq : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(1 / 8 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h1 4
  have hdiff_nn : 0 ≤ Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ)) := by
    have hle : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (1 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hdiff_le : Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ)) ≤
      (8 / 7 : ℝ) ^ 4 - (7 / 8 : ℝ) ^ 4 := by linarith
  have hnum : ((8 / 7 : ℝ) ^ 4 - (7 / 8 : ℝ) ^ 4) ^ 2 ≤ 4 / 3 := by norm_num
  nlinarith

private theorem sinh_div_four_le_inv_sqrt_three {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Real.exp δ - Real.exp (-δ)) / (4 * δ) ≤ Real.sqrt (1 / 3 : ℝ) := by
  have hsec : (Real.exp δ - Real.exp (-δ)) / δ ≤
      (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) / (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hδ1 with rfl | hlt
    · exact le_rfl
    · have hm := convexOn_Ici_exp_sub_exp_neg.secant_mono
        (a := (0 : ℝ)) (x := δ) (y := (1 / 2 : ℝ))
        (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hδ0.le (by norm_num) hδ0.ne' (by norm_num) hlt.le
      simpa using hm
  have hdiv4 : (Real.exp δ - Real.exp (-δ)) / (4 * δ) ≤
      (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) / 2 := by
    have hrewrite : (Real.exp δ - Real.exp (-δ)) / (4 * δ) =
        ((Real.exp δ - Real.exp (-δ)) / δ) / 4 := by ring
    rw [hrewrite]
    linarith
  have hhalf_le : (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) / 2 ≤
      Real.sqrt (1 / 3 : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [exp_half_sub_exp_neg_half_sq_le]
  exact hdiv4.trans hhalf_le

private theorem le_of_sub_half_sqrt_le {δ u₁ u₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hu₂ : 0 ≤ u₂)
    (hle : u₁ - 1 / 2 * Real.sqrt (4 * δ ^ 2 * u₁ ^ 2 + 1) ≤
      u₂ - 1 / 2 * Real.sqrt (4 * δ ^ 2 * u₂ ^ 2 + 1)) :
    u₁ ≤ u₂ := by
  by_contra hgt
  push Not at hgt
  set A := Real.sqrt (4 * δ ^ 2 * u₁ ^ 2 + 1)
  set B := Real.sqrt (4 * δ ^ 2 * u₂ ^ 2 + 1)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = 4 * δ ^ 2 * u₁ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = 4 * δ ^ 2 * u₂ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hB_ge : 2 * δ * u₂ ≤ B := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
  have hδ_sq_lt : δ ^ 2 < 1 := by nlinarith
  have hcross1 : 0 ≤ (δ - δ ^ 2) * (u₂ * (u₁ - u₂)) :=
    mul_nonneg (by linarith) (mul_nonneg hu₂ (by linarith))
  have hcross2 : 0 < (1 - δ ^ 2) * (u₁ - u₂) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hsq_lt : A ^ 2 < (B + 2 * (u₁ - u₂)) ^ 2 := by nlinarith
  have hA_lt : A < B + 2 * (u₁ - u₂) := by nlinarith
  linarith

private theorem omega_step_le {δ : ℝ} (hδ_pos : 0 < δ) (j : ℕ) :
    let ω : ℝ → ℝ := fun t ↦ (Real.exp ((t + 1) * δ) - Real.exp (-((t + 1) * δ))) / (4 * δ)
    ω (j + 1 : ℕ) - 1 / 2 * Real.sqrt (4 * δ ^ 2 * ω (j + 1 : ℕ) ^ 2 + 1) ≤ ω j := by
  intro ω
  set u₁ := ((j : ℝ) + 1) * δ
  set u₂ := (((j + 1 : ℕ) : ℝ) + 1) * δ
  have hu₁_nn : 0 ≤ u₁ := by positivity
  have hu₁_lt_u₂ : u₁ < u₂ := by
    simp only [u₁, u₂, Nat.cast_add, Nat.cast_one]
    linarith
  have hslope := convexOn_Ici_exp_sub_exp_neg.slope_le_of_hasDerivAt
    hu₁_nn (hu₁_nn.trans hu₁_lt_u₂.le) hu₁_lt_u₂ (hasDerivAt_exp_sub_exp_neg u₂)
  rw [slope_def_field] at hslope
  have hdu : u₂ - u₁ = δ := by
    simp only [u₁, u₂, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdu, div_le_iff₀ hδ_pos] at hslope
  have hcosh_eq : (Real.exp u₂ + Real.exp (-u₂)) / 4 =
      1 / 2 * Real.sqrt (4 * δ ^ 2 * ω (j + 1 : ℕ) ^ 2 + 1) := by
    have hω_u₂ : 2 * δ * ω (j + 1 : ℕ) = (Real.exp u₂ - Real.exp (-u₂)) / 2 := by
      change 2 * δ * ((Real.exp u₂ - Real.exp (-u₂)) / (4 * δ)) =
        (Real.exp u₂ - Real.exp (-u₂)) / 2
      field_simp [hδ_pos.ne']
      ring
    have h4 : 4 * δ ^ 2 * ω (j + 1 : ℕ) ^ 2 + 1 =
        ((Real.exp u₂ + Real.exp (-u₂)) / 2) ^ 2 := by
      have hexp_prod : Real.exp u₂ * Real.exp (-u₂) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        4 * δ ^ 2 * ω (j + 1 : ℕ) ^ 2 + 1 = (2 * δ * ω (j + 1 : ℕ)) ^ 2 + 1 := by ring
        _ = ((Real.exp u₂ - Real.exp (-u₂)) / 2) ^ 2 + 1 := by rw [hω_u₂]
        _ = ((Real.exp u₂ + Real.exp (-u₂)) / 2) ^ 2 := by linear_combination -hexp_prod
    rw [h4, Real.sqrt_sq (by positivity)]
    ring
  have hω_diff : ω (j + 1 : ℕ) - ω j =
      ((Real.exp u₂ - Real.exp (-u₂)) - (Real.exp u₁ - Real.exp (-u₁))) / (4 * δ) := by
    change (Real.exp u₂ - Real.exp (-u₂)) / (4 * δ) -
        (Real.exp u₁ - Real.exp (-u₁)) / (4 * δ) = _
    ring
  have hdiv4 : ((Real.exp u₂ - Real.exp (-u₂)) - (Real.exp u₁ - Real.exp (-u₁))) /
      (4 * δ) ≤ (Real.exp u₂ + Real.exp (-u₂)) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private theorem alpha_div_sqrt_estLambda_le {α : ℕ → ℝ} {j : ℕ}
    (hlam0 : 0 < estLambda α j) (hlam1 : 0 < estLambda α (j + 1))
    (hle : estLambda α (j + 1) ≤ estLambda α j) :
    α j / Real.sqrt (estLambda α (j + 1)) ≤
      2 * (1 / Real.sqrt (estLambda α (j + 1)) - 1 / Real.sqrt (estLambda α j)) := by
  set s₀ := Real.sqrt (estLambda α j)
  set s₁ := Real.sqrt (estLambda α (j + 1))
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hlam0
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hlam1
  have hs_le : s₁ ≤ s₀ := Real.sqrt_le_sqrt hle
  have hs₀_sq : s₀ ^ 2 = estLambda α j := Real.sq_sqrt hlam0.le
  have hs₁_sq : s₁ ^ 2 = estLambda α (j + 1) := Real.sq_sqrt hlam1.le
  have hsucc : s₁ ^ 2 = (1 - α j) * s₀ ^ 2 := by
    rw [hs₁_sq, hs₀_sq, estLambda_succ]
  have hrel : α j * s₀ ^ 2 = (s₀ - s₁) * (s₀ + s₁) := by linear_combination hsucc
  have hprod_le : α j * s₀ ^ 2 ≤ 2 * s₀ * (s₀ - s₁) := by nlinarith
  have hlin_s₀ : α j * s₀ ≤ 2 * (s₀ - s₁) := by nlinarith
  rw [div_le_iff₀ hs₁_pos]
  have hrhs : 2 * (1 / s₁ - 1 / s₀) * s₁ * s₀ = 2 * (s₀ - s₁) := by
    field_simp [hs₁_pos.ne', hs₀_pos.ne']
  nlinarith

/-- Hyperbolic-sine upper bound on `estLambda α k` when
`γ₀ ∈ (μ_{\hat{f}}, 3 L_{\max} + μ_{\hat{f}}]`: `λ_k` is bounded above by `4 μ_{\hat{f}}` divided
by `(γ₀ - μ_{\hat{f}}) (e^{(k+1) δ} - e^{-(k+1) δ})^2` where `δ = √(μ_{\hat{f}} / L_{\max}) / 2`. -/
theorem estLambda_le_sinh_of_gt_mu {γ₀ μ_fHat L_max : ℝ} {L σ γ α : ℕ → ℝ}
    (hγ0 : γ 0 = γ₀)
    (hα : ∀ j, α j = stepAlpha (L j) (γ j) (σ j))
    (hγ : ∀ j, γ (j + 1) = stepGamma (α j) (γ j) (σ j))
    (hμ : 0 < μ_fHat)
    (hγ₀_mem : γ₀ ∈ Set.Ioc μ_fHat (3 * L_max + μ_fHat))
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hσ : ∀ j, μ_fHat ≤ σ j ∧ σ j ≤ L j) (k : ℕ) :
    estLambda α k ≤
      4 * μ_fHat /
        ((γ₀ - μ_fHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)))) ^ 2) := by
  have hLmax_ge_mu : μ_fHat ≤ L_max := (hσ 0).1.trans ((hσ 0).2.trans (hL 0).2)
  have hLmax_pos : 0 < L_max := hμ.trans_le hLmax_ge_mu
  have hdiff_pos : 0 < γ₀ - μ_fHat := sub_pos.mpr hγ₀_mem.1
  have hdiff_le : γ₀ - μ_fHat ≤ 3 * L_max := by linarith [hγ₀_mem.2]
  have hγ₀_nn : 0 ≤ γ₀ := (hμ.trans hγ₀_mem.1).le
  have hcomb := gamma_ge_convex_comb hγ0 hα hγ hγ₀_nn hμ.le (fun j ↦ (hL j).1) hσ
  have hα_bounds : ∀ j, 0 ≤ α j ∧ α j ≤ 1 := fun j ↦ by
    rw [hα j]
    exact ⟨stepAlpha_nonneg (hL j).1 (hcomb j).1,
      stepAlpha_le_one (hL j).1 (hcomb j).1 (hσ j).2⟩
  have hlam_nn : 0 ≤ estLambda α k := estLambda_nonneg fun j _ ↦ (hα_bounds j).2
  set δ := (1 / 2 : ℝ) * Real.sqrt (μ_fHat / L_max)
  have hδ_pos : 0 < δ := by
    have hq : 0 < μ_fHat / L_max := div_pos hμ hLmax_pos
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hq)
  have hδ_le : δ ≤ 1 / 2 := by
    have hq : μ_fHat / L_max ≤ 1 := (div_le_one hLmax_pos).mpr hLmax_ge_mu
    have hs : Real.sqrt (μ_fHat / L_max) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hq
    change (1 / 2 : ℝ) * Real.sqrt (μ_fHat / L_max) ≤ 1 / 2
    linarith
  set S := Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)) -
    Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)))
  have hu_pos : 0 < (k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have heq : (k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max) = ((k : ℝ) + 1) * δ := by
      simp only [δ]
      ring
    rw [heq]
    exact mul_pos hk1 hδ_pos
  have hS_pos : 0 < S := by
    have h2 := two_mul_le_exp_sub_exp_neg _ hu_pos.le
    linarith
  rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
  · rw [← hlam0]
    positivity
  · have hanti := estLambda_antitone hα_bounds
    have hlamj_pos : ∀ j ≤ k, 0 < estLambda α j := fun j hjk ↦
      hlam_pos.trans_le (hanti hjk)
    set ξ : ℕ → ℝ := fun j ↦ Real.sqrt (L_max / ((γ₀ - μ_fHat) * estLambda α j))
    set ω : ℝ → ℝ := fun t ↦ (Real.exp ((t + 1) * δ) - Real.exp (-((t + 1) * δ))) / (4 * δ)
    have hω_le_ξ : ∀ j ≤ k, ω j ≤ ξ j := by
      intro j hjk
      induction j with
      | zero =>
        have hξ0 : Real.sqrt (1 / 3 : ℝ) ≤ ξ 0 := by
          refine Real.sqrt_le_sqrt ?_
          rw [estLambda_zero, mul_one, div_le_div_iff₀ (by norm_num) hdiff_pos]
          linarith
        have hω0 : ω (0 : ℕ) = (Real.exp δ - Real.exp (-δ)) / (4 * δ) := by simp [ω]
        rw [hω0]
        exact (sinh_div_four_le_inv_sqrt_three hδ_pos hδ_le).trans hξ0
      | succ j ih =>
        have hj_lt : j < k := Nat.lt_of_succ_le hjk
        have ih' : ω j ≤ ξ j := ih hj_lt.le
        have hlamj1_pos : 0 < estLambda α (j + 1) := hlamj_pos (j + 1) hjk
        have hlamj0_pos : 0 < estLambda α j := hlamj_pos j hj_lt.le
        have hstep_ξ : 1 / 2 * Real.sqrt (4 * δ ^ 2 * ξ (j + 1) ^ 2 + 1) ≤ ξ (j + 1) - ξ j := by
          have hα_div := alpha_div_sqrt_estLambda_le hlamj0_pos hlamj1_pos (hanti (Nat.le_succ j))
          have hα_ge : Real.sqrt ((μ_fHat / estLambda α (j + 1) + (γ₀ - μ_fHat)) / L_max) ≤
              α j / Real.sqrt (estLambda α (j + 1)) := by
            have hα_eq : α j = Real.sqrt (γ (j + 1) / L j) := by
              rw [hα j, stepAlpha_eq_sqrt_div (hL j).1 (hcomb j).1, ← hα j, ← hγ j]
            rw [hα_eq, ← Real.sqrt_div (div_nonneg (hcomb (j + 1)).1 (hL j).1.le), div_div]
            refine Real.sqrt_le_sqrt ?_
            have hγ_ge : μ_fHat + estLambda α (j + 1) * (γ₀ - μ_fHat) ≤ γ (j + 1) := by
              linarith [(hcomb (j + 1)).2]
            have hnum_eq : (μ_fHat / estLambda α (j + 1) + (γ₀ - μ_fHat)) / L_max =
                (μ_fHat + estLambda α (j + 1) * (γ₀ - μ_fHat)) /
                  (L_max * estLambda α (j + 1)) := by
              field_simp [hLmax_pos.ne', hlamj1_pos.ne']
            rw [hnum_eq]
            have hden_le : L j * estLambda α (j + 1) ≤ L_max * estLambda α (j + 1) :=
              mul_le_mul_of_nonneg_right (hL j).2 hlamj1_pos.le
            exact (div_le_div_of_nonneg_right hγ_ge (mul_pos hLmax_pos hlamj1_pos).le).trans
              (div_le_div_of_nonneg_left (hcomb (j + 1)).1 (mul_pos (hL j).1 hlamj1_pos) hden_le)
          set c := Real.sqrt (L_max / (γ₀ - μ_fHat))
          have hξ_eq : ∀ m, ξ m = c * (1 / Real.sqrt (estLambda α m)) := by
            intro m
            simp only [ξ, c]
            rw [← div_div, Real.sqrt_div (div_nonneg hLmax_pos.le hdiff_pos.le), div_eq_mul_one_div]
          have hmul_c := mul_le_mul_of_nonneg_left (hα_ge.trans hα_div)
            (by positivity : 0 ≤ c / 2)
          have hR_xi : (c / 2) *
              (2 * (1 / Real.sqrt (estLambda α (j + 1)) - 1 / Real.sqrt (estLambda α j))) =
              ξ (j + 1) - ξ j := by
            rw [hξ_eq (j + 1), hξ_eq j]
            ring
          have hL_xi : (c / 2) *
              Real.sqrt ((μ_fHat / estLambda α (j + 1) + (γ₀ - μ_fHat)) / L_max) =
              1 / 2 * Real.sqrt (4 * δ ^ 2 * ξ (j + 1) ^ 2 + 1) := by
            have hprod : c *
                Real.sqrt ((μ_fHat / estLambda α (j + 1) + (γ₀ - μ_fHat)) / L_max) =
                Real.sqrt (4 * δ ^ 2 * ξ (j + 1) ^ 2 + 1) := by
              simp only [c]
              rw [← Real.sqrt_mul (div_nonneg hLmax_pos.le hdiff_pos.le)]
              congr 1
              have hδ2 : δ ^ 2 = (1 / 4 : ℝ) * (μ_fHat / L_max) := by
                simp only [δ, mul_pow, Real.sq_sqrt (div_nonneg hμ.le hLmax_pos.le)]
                norm_num
              have hξ2 : ξ (j + 1) ^ 2 = L_max / ((γ₀ - μ_fHat) * estLambda α (j + 1)) :=
                Real.sq_sqrt (by positivity)
              rw [hδ2, hξ2]
              field_simp [hdiff_pos.ne', hLmax_pos.ne', hlamj1_pos.ne']
            calc
              (c / 2) * Real.sqrt ((μ_fHat / estLambda α (j + 1) + (γ₀ - μ_fHat)) / L_max) =
                  1 / 2 * (c * Real.sqrt
                    ((μ_fHat / estLambda α (j + 1) + (γ₀ - μ_fHat)) / L_max)) := by ring
              _ = 1 / 2 * Real.sqrt (4 * δ ^ 2 * ξ (j + 1) ^ 2 + 1) := by rw [hprod]
          linarith
        have hω_step : ω (j + 1 : ℕ) -
            1 / 2 * Real.sqrt (4 * δ ^ 2 * ω (j + 1 : ℕ) ^ 2 + 1) ≤ ω j :=
          omega_step_le hδ_pos j
        have hξ_nn : 0 ≤ ξ (j + 1) := Real.sqrt_nonneg _
        exact le_of_sub_half_sqrt_le hδ_pos.le hδ_le hξ_nn (by linarith)
    have hk_le : ω k ≤ ξ k := hω_le_ξ k le_rfl
    have harg_eq : ((k : ℝ) + 1) * δ = (k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max) := by
      simp only [δ]
      ring
    have hωk_eq : ω k = S / (4 * δ) := by
      simp only [ω, S, harg_eq]
    rw [hωk_eq] at hk_le
    have hsq_le : (S / (4 * δ)) ^ 2 ≤ ξ k ^ 2 := by
      have hnn : 0 ≤ S / (4 * δ) := div_nonneg hS_pos.le (by positivity)
      nlinarith [Real.sqrt_nonneg (L_max / ((γ₀ - μ_fHat) * estLambda α k))]
    have hξk_sq : ξ k ^ 2 = L_max / ((γ₀ - μ_fHat) * estLambda α k) :=
      Real.sq_sqrt (by positivity)
    have h16δ2 : (4 * δ) ^ 2 = 4 * (μ_fHat / L_max) := by
      simp only [δ]
      rw [show (4 * (1 / 2 * Real.sqrt (μ_fHat / L_max))) ^ 2 =
        4 * Real.sqrt (μ_fHat / L_max) ^ 2 by ring,
        Real.sq_sqrt (div_nonneg hμ.le hLmax_pos.le)]
    rw [div_pow, h16δ2, hξk_sq] at hsq_le
    have hden1_pos : 0 < 4 * (μ_fHat / L_max) := by positivity
    have hden2_pos : 0 < (γ₀ - μ_fHat) * estLambda α k := mul_pos hdiff_pos hlam_pos
    rw [div_le_div_iff₀ hden1_pos hden2_pos] at hsq_le
    have hprod_le : estLambda α k * ((γ₀ - μ_fHat) * S ^ 2) ≤ 4 * μ_fHat := by
      have hL_cancel : L_max * (estLambda α k * ((γ₀ - μ_fHat) * S ^ 2)) ≤
          L_max * (4 * μ_fHat) := by
        have h1 : 4 * (μ_fHat / L_max) * L_max = 4 * μ_fHat := by
          field_simp [hLmax_pos.ne']
        nlinarith
      exact le_of_mul_le_mul_left hL_cancel hLmax_pos
    exact (le_div_iff₀ (mul_pos hdiff_pos (sq_pos_of_pos hS_pos))).mpr hprod_le

/-- Rational `O((k + 1)^{-2})` bound dominating the hyperbolic-sine rate for
`γ₀ ∈ (μ_{\hat{f}}, 3 L_{\max} + μ_{\hat{f}}]`. -/
theorem estLambda_le_inv_sq_of_gt_mu {γ₀ μ_fHat L_max : ℝ} {L σ γ α : ℕ → ℝ}
    (hγ0 : γ 0 = γ₀)
    (hα : ∀ j, α j = stepAlpha (L j) (γ j) (σ j))
    (hγ : ∀ j, γ (j + 1) = stepGamma (α j) (γ j) (σ j))
    (hμ : 0 < μ_fHat)
    (hγ₀_mem : γ₀ ∈ Set.Ioc μ_fHat (3 * L_max + μ_fHat))
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hσ : ∀ j, μ_fHat ≤ σ j ∧ σ j ≤ L j) (k : ℕ) :
    4 * μ_fHat /
        ((γ₀ - μ_fHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)))) ^ 2) ≤
      4 * L_max / ((γ₀ - μ_fHat) * (k + 1 : ℝ) ^ 2) ∧
      estLambda α k ≤ 4 * L_max / ((γ₀ - μ_fHat) * (k + 1 : ℝ) ^ 2) := by
  have hLmax_pos : 0 < L_max := hμ.trans_le ((hσ 0).1.trans ((hσ 0).2.trans (hL 0).2))
  have hdiff_pos : 0 < γ₀ - μ_fHat := sub_pos.mpr hγ₀_mem.1
  have hu_nn : 0 ≤ (k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max) := by positivity
  have h4 := four_mul_sq_le_exp_sub_exp_neg_sq hu_nn
  have h4_eq : 4 * ((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)) ^ 2 =
      (k + 1 : ℝ) ^ 2 * (μ_fHat / L_max) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hμ.le hLmax_pos.le)]
    ring
  rw [h4_eq] at h4
  have hk1_pos : 0 < (k + 1 : ℝ) ^ 2 := by positivity
  have hstep : 4 * μ_fHat /
      ((γ₀ - μ_fHat) *
        (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)) -
          Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)))) ^ 2) ≤
      4 * L_max / ((γ₀ - μ_fHat) * (k + 1 : ℝ) ^ 2) := by
    have hmid : 4 * μ_fHat / ((γ₀ - μ_fHat) * ((k + 1 : ℝ) ^ 2 * (μ_fHat / L_max))) =
        4 * L_max / ((γ₀ - μ_fHat) * (k + 1 : ℝ) ^ 2) := by
      field_simp [hdiff_pos.ne', hk1_pos.ne', hμ.ne', hLmax_pos.ne']
    rw [← hmid]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos hdiff_pos (mul_pos hk1_pos (div_pos hμ hLmax_pos)))
      (mul_le_mul_of_nonneg_left h4 hdiff_pos.le)
  exact ⟨hstep, (estLambda_le_sinh_of_gt_mu hγ0 hα hγ hμ hγ₀_mem hL hσ k).trans hstep⟩

/-- Specialization of the hyperbolic-sine and `O((k + 1)^{-2})` decay bounds to the second
initialization interval `γ₀ ∈ [2 μ_{\hat{f}}, 3 L_{\max} + μ_{\hat{f}}]`. -/
theorem estLambda_le_of_mem_second_interval {γ₀ μ_fHat L_max : ℝ} {L σ γ α : ℕ → ℝ}
    (hγ0 : γ 0 = γ₀)
    (hα : ∀ j, α j = stepAlpha (L j) (γ j) (σ j))
    (hγ : ∀ j, γ (j + 1) = stepGamma (α j) (γ j) (σ j))
    (hμ : 0 < μ_fHat)
    (hγ₀_mem : γ₀ ∈ Set.Icc (2 * μ_fHat) (3 * L_max + μ_fHat))
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hσ : ∀ j, μ_fHat ≤ σ j ∧ σ j ≤ L j) (k : ℕ) :
    estLambda α k ≤
      4 * μ_fHat /
        ((γ₀ - μ_fHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)))) ^ 2) ∧
      estLambda α k ≤ 4 * L_max / ((γ₀ - μ_fHat) * (k + 1 : ℝ) ^ 2) := by
  have hIoc : γ₀ ∈ Set.Ioc μ_fHat (3 * L_max + μ_fHat) :=
    ⟨by linarith [hγ₀_mem.1], hγ₀_mem.2⟩
  exact ⟨estLambda_le_sinh_of_gt_mu hγ0 hα hγ hμ hIoc hL hσ k,
    (estLambda_le_inv_sq_of_gt_mu hγ0 hα hγ hμ hIoc hL hσ k).2⟩

private theorem one_sub_pow_le_inv_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    (1 - r) ^ k ≤ 1 / (1 + (k : ℝ) / 2 * r) ^ 2 ∧
      1 / (1 + (k : ℝ) / 2 * r) ^ 2 ≤ 4 / (r ^ 2 * (k + 1 : ℝ) ^ 2) := by
  have hprod : (1 - r) ^ k * (1 + (k : ℝ) / 2 * r) ^ 2 ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc]
      have hstep : (1 - r) * (1 + ((k + 1 : ℕ) : ℝ) / 2 * r) ^ 2 ≤
          (1 + (k : ℝ) / 2 * r) ^ 2 := by
        set b := (k : ℝ) / 2 * r
        have hb_nn : 0 ≤ b := by positivity
        have heq : ((k + 1 : ℕ) : ℝ) / 2 * r = b + r / 2 := by
          simp only [b, Nat.cast_add, Nat.cast_one]
          ring
        rw [heq]
        have hdiff : (1 + b) ^ 2 - (1 - r) * (1 + (b + r / 2)) ^ 2 =
            r * (b + b ^ 2 + 3 / 4 * r + b * r + r ^ 2 / 4) := by ring
        have hnn : 0 ≤ r * (b + b ^ 2 + 3 / 4 * r + b * r + r ^ 2 / 4) := by positivity
        linarith
      have hpow_nn : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k
      exact (mul_le_mul_of_nonneg_left hstep hpow_nn).trans ih
  have hden1_pos : 0 < (1 + (k : ℝ) / 2 * r) ^ 2 := by positivity
  have h1 : (1 - r) ^ k ≤ 1 / (1 + (k : ℝ) / 2 * r) ^ 2 :=
    (le_div_iff₀ hden1_pos).mpr hprod
  have h2 : 1 / (1 + (k : ℝ) / 2 * r) ^ 2 ≤ 4 / (r ^ 2 * (k + 1 : ℝ) ^ 2) := by
    have hlin : (k + 1 : ℝ) / 2 * r ≤ 1 + (k : ℝ) / 2 * r := by linarith
    have hlin_pos : 0 < (k + 1 : ℝ) / 2 * r := by positivity
    have hsq : ((k + 1 : ℝ) / 2 * r) ^ 2 ≤ (1 + (k : ℝ) / 2 * r) ^ 2 := by nlinarith
    have hrew : 4 / (r ^ 2 * (k + 1 : ℝ) ^ 2) = 1 / ((k + 1 : ℝ) / 2 * r) ^ 2 := by
      field_simp [hr0.ne']
      ring
    rw [hrew]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hlin_pos) hsq
  exact ⟨h1, h2⟩

/-- When `0 < γ₀ ≤ μ_{\hat{f}}`, curvature iterates satisfy `γ₀ ≤ γ_k` and `estLambda α k` decays
geometrically at rate `(1 - √(γ₀ / L_{\max}))^k`. -/
theorem estLambda_le_pow_of_pos_le_mu {γ₀ μ_fHat L_max : ℝ} {L σ γ α : ℕ → ℝ}
    (hγ0 : γ 0 = γ₀)
    (hα : ∀ j, α j = stepAlpha (L j) (γ j) (σ j))
    (hγ : ∀ j, γ (j + 1) = stepGamma (α j) (γ j) (σ j))
    (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ μ_fHat)
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hσ : ∀ j, μ_fHat ≤ σ j ∧ σ j ≤ L j) (k : ℕ) :
    γ₀ ≤ γ k ∧ estLambda α k ≤ (1 - Real.sqrt (γ₀ / L_max)) ^ k := by
  have hμ_nn : 0 ≤ μ_fHat := hγ₀_pos.le.trans hγ₀_le
  have hcomb := gamma_ge_convex_comb hγ0 hα hγ hγ₀_pos.le hμ_nn (fun j ↦ (hL j).1) hσ
  have hα_bounds : ∀ j, 0 ≤ α j ∧ α j ≤ 1 := fun j ↦ by
    rw [hα j]
    exact ⟨stepAlpha_nonneg (hL j).1 (hcomb j).1,
      stepAlpha_le_one (hL j).1 (hcomb j).1 (hσ j).2⟩
  have hγ_ge : ∀ m, γ₀ ≤ γ m := by
    intro m
    have hlam_le : estLambda α m ≤ 1 := estLambda_le_one fun j _ ↦ hα_bounds j
    have hm := (hcomb m).2
    nlinarith
  refine ⟨hγ_ge k, ?_⟩
  have hα_ge_r : ∀ j, Real.sqrt (γ₀ / L_max) ≤ α j := by
    intro j
    rw [hα j, stepAlpha_eq_sqrt_div (hL j).1 (hcomb j).1, ← hα j, ← hγ j]
    refine Real.sqrt_le_sqrt ?_
    exact (div_le_div_of_nonneg_left hγ₀_pos.le (hL j).1 (hL j).2).trans
      (div_le_div_of_nonneg_right (hγ_ge (j + 1)) (hL j).1.le)
  have hr_le_one : Real.sqrt (γ₀ / L_max) ≤ 1 :=
    (hα_ge_r 0).trans (hα_bounds 0).2
  induction k with
  | zero => simp
  | succ m ih =>
    rw [estLambda_succ, pow_succ']
    have hm1 : 0 ≤ 1 - α m := by linarith [(hα_bounds m).2]
    have hm2 : 1 - α m ≤ 1 - Real.sqrt (γ₀ / L_max) := by linarith [hα_ge_r m]
    have hlam_nn : 0 ≤ estLambda α m := estLambda_nonneg fun j _ ↦ (hα_bounds j).2
    have hpow_nn : 0 ≤ (1 - Real.sqrt (γ₀ / L_max)) ^ m := pow_nonneg (by linarith) m
    exact mul_le_mul hm2 ih hlam_nn (by linarith)

/-- Sublinear `O((k + 1)^{-2})` decay bounds for `0 < γ₀ ≤ μ_{\hat{f}}`:
`λ_k ≤ 1 / (1 + k/2 √(γ₀ / L_{\max}))^2 ≤ 4 L_{\max} / (γ₀ (k + 1)^2)`. -/
theorem estLambda_le_inv_sq_of_pos_le_mu {γ₀ μ_fHat L_max : ℝ} {L σ γ α : ℕ → ℝ}
    (hγ0 : γ 0 = γ₀)
    (hα : ∀ j, α j = stepAlpha (L j) (γ j) (σ j))
    (hγ : ∀ j, γ (j + 1) = stepGamma (α j) (γ j) (σ j))
    (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ μ_fHat)
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hσ : ∀ j, μ_fHat ≤ σ j ∧ σ j ≤ L j) (k : ℕ) :
    estLambda α k ≤ 1 / (1 + (k : ℝ) / 2 * Real.sqrt (γ₀ / L_max)) ^ 2 ∧
      estLambda α k ≤ 4 * L_max / (γ₀ * (k + 1 : ℝ) ^ 2) := by
  have hpow := (estLambda_le_pow_of_pos_le_mu hγ0 hα hγ hγ₀_pos hγ₀_le hL hσ k).2
  have hLmax_ge : γ₀ ≤ L_max :=
    hγ₀_le.trans ((hσ 0).1.trans ((hσ 0).2.trans (hL 0).2))
  have hLmax_pos : 0 < L_max := hγ₀_pos.trans_le hLmax_ge
  set r := Real.sqrt (γ₀ / L_max)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hγ₀_pos hLmax_pos)
  have hr1 : r ≤ 1 := by
    change Real.sqrt (γ₀ / L_max) ≤ 1
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hLmax_pos).mpr hLmax_ge)
  have hinv := one_sub_pow_le_inv_sq hr0 hr1 k
  have hr_sq : r ^ 2 = γ₀ / L_max := Real.sq_sqrt (div_nonneg hγ₀_pos.le hLmax_pos.le)
  have hrew : 4 / (r ^ 2 * (k + 1 : ℝ) ^ 2) = 4 * L_max / (γ₀ * (k + 1 : ℝ) ^ 2) := by
    rw [hr_sq]
    have hk1_ne : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hγ₀_pos.ne', hLmax_pos.ne', hk1_ne]
  exact ⟨hpow.trans hinv.1, hpow.trans (hinv.1.trans (hrew ▸ hinv.2))⟩

/-- When `γ_0 = 0` and `σ_0 = μ_{\hat{f}}`, step `0` jumps to `α_0 = μ_{\hat{f}} / L_0` and
`γ_1 = μ_{\hat{f}}^2 / L_0`, after which `estLambda α k` satisfies both geometric and `O(k^{-2})`
decay bounds for all `k ≥ 1`. -/
theorem estLambda_le_of_gamma_zero {μ_fHat L_max : ℝ} {L σ γ α : ℕ → ℝ}
    (hγ0 : γ 0 = 0) (hσ0 : σ 0 = μ_fHat)
    (hα : ∀ j, α j = stepAlpha (L j) (γ j) (σ j))
    (hγ : ∀ j, γ (j + 1) = stepGamma (α j) (γ j) (σ j))
    (hμ : 0 < μ_fHat)
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hσ : ∀ j, μ_fHat ≤ σ j ∧ σ j ≤ L j) :
    α 0 = μ_fHat / L 0 ∧
      γ 1 = μ_fHat ^ 2 / L 0 ∧
      ∀ k ≥ 1,
        estLambda α k ≤
          (1 - μ_fHat / L 0) * (1 - μ_fHat / Real.sqrt (L 0 * L_max)) ^ (k - 1) ∧
          estLambda α k ≤ 4 * L 0 * L_max / (μ_fHat ^ 2 * (k : ℝ) ^ 2) := by
  have hL0_pos : 0 < L 0 := (hL 0).1
  have hLmax_pos : 0 < L_max := hL0_pos.trans_le (hL 0).2
  have hμ_le_L0 : μ_fHat ≤ L 0 := hσ0 ▸ (hσ 0).2
  have hα0 : α 0 = μ_fHat / L 0 := by
    rw [hα 0, hγ0, hσ0, stepAlpha_def]
    have hs : Real.sqrt ((μ_fHat - 0) ^ 2 + 4 * L 0 * 0) = μ_fHat := by
      simp [Real.sqrt_sq hμ.le]
    rw [hs]
    field_simp [hL0_pos.ne']
    ring
  have hγ1 : γ 1 = μ_fHat ^ 2 / L 0 := by
    rw [hγ 0, hα0, hγ0, hσ0, stepGamma_def]
    ring
  refine ⟨hα0, hγ1, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  set L' : ℕ → ℝ := fun j ↦ L (j + 1)
  set σ' : ℕ → ℝ := fun j ↦ σ (j + 1)
  set γ' : ℕ → ℝ := fun j ↦ γ (j + 1)
  set α' : ℕ → ℝ := fun j ↦ α (j + 1)
  have hγ1_pos : 0 < μ_fHat ^ 2 / L 0 := div_pos (sq_pos_of_pos hμ) hL0_pos
  have hγ1_le : μ_fHat ^ 2 / L 0 ≤ μ_fHat := by
    rw [div_le_iff₀ hL0_pos]
    nlinarith
  have hpow' := (estLambda_le_pow_of_pos_le_mu (γ₀ := μ_fHat ^ 2 / L 0) (μ_fHat := μ_fHat)
    (L_max := L_max) (L := L') (σ := σ') (γ := γ') (α := α')
    hγ1 (fun j ↦ hα (j + 1)) (fun j ↦ hγ (j + 1)) hγ1_pos hγ1_le
    (fun j ↦ hL (j + 1)) (fun j ↦ hσ (j + 1)) m).2
  have hsqrt_eq : Real.sqrt ((μ_fHat ^ 2 / L 0) / L_max) =
      μ_fHat / Real.sqrt (L 0 * L_max) := by
    rw [div_div, Real.sqrt_div (sq_nonneg μ_fHat), Real.sqrt_sq hμ.le]
  rw [hsqrt_eq] at hpow'
  have hlam_shift : estLambda α (m + 1) = (1 - α 0) * estLambda α' m := by
    rw [estLambda_eq_prod, estLambda_eq_prod, Finset.prod_range_succ', mul_comm]
  have h1_sub_α0_nn : 0 ≤ 1 - μ_fHat / L 0 := by
    have hle : μ_fHat / L 0 ≤ 1 := (div_le_one hL0_pos).mpr hμ_le_L0
    linarith
  have hgeom : estLambda α (m + 1) ≤
      (1 - μ_fHat / L 0) * (1 - μ_fHat / Real.sqrt (L 0 * L_max)) ^ m := by
    rw [hlam_shift, hα0]
    exact mul_le_mul_of_nonneg_left hpow' h1_sub_α0_nn
  set r := μ_fHat / Real.sqrt (L 0 * L_max)
  have hr0 : 0 < r := div_pos hμ (Real.sqrt_pos.mpr (mul_pos hL0_pos hLmax_pos))
  have hr1 : r ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (mul_pos hL0_pos hLmax_pos))]
    refine Real.le_sqrt_of_sq_le ?_
    have hμ_le_max : μ_fHat ≤ L_max := hμ_le_L0.trans (hL 0).2
    nlinarith
  have hinv := one_sub_pow_le_inv_sq hr0 hr1 m
  have hr_sq : r ^ 2 = μ_fHat ^ 2 / (L 0 * L_max) := by
    simp only [r, div_pow, Real.sq_sqrt (mul_pos hL0_pos hLmax_pos).le]
  have h1_sub_α0_le : 1 - μ_fHat / L 0 ≤ 1 := by
    have hpos : 0 < μ_fHat / L 0 := div_pos hμ hL0_pos
    linarith
  have hpow_nn : 0 ≤ (1 - r) ^ m := pow_nonneg (by linarith) m
  have hsub_quad : estLambda α (m + 1) ≤
      4 * L 0 * L_max / (μ_fHat ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have hstep1 : estLambda α (m + 1) ≤ (1 - r) ^ m :=
      hgeom.trans (by nlinarith)
    have hstep2 : (1 - r) ^ m ≤ 4 / (r ^ 2 * ((m : ℝ) + 1) ^ 2) :=
      hinv.1.trans hinv.2
    have hrew : 4 / (r ^ 2 * ((m : ℝ) + 1) ^ 2) =
        4 * L 0 * L_max / (μ_fHat ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [hr_sq, Nat.cast_add, Nat.cast_one]
      have hm1_ne : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hμ.ne', hL0_pos.ne', hLmax_pos.ne', hm1_ne]
    exact hstep1.trans (hrew ▸ hstep2)
  exact ⟨hgeom, hsub_quad⟩

/-! ### Specializations to the Coupled `scheduleAlpha` / `scheduleGamma` Rollout -/

/-- Specialization of `estLambda_le_of_mem_second_interval` to `scheduleAlpha` and
`scheduleGamma`. -/
theorem estLambda_scheduleAlpha_le_of_mem_second_interval {γ₀ μ_fHat L_max : ℝ}
    {L : ℕ → ℝ} {β : ℕ → ℕ → ℝ}
    (hμ : 0 < μ_fHat)
    (hγ₀_mem : γ₀ ∈ Set.Icc (2 * μ_fHat) (3 * L_max + μ_fHat))
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hβ : ∀ j k, 0 ≤ β j k)
    (hσL : ∀ k, sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k ≤ L k) (k : ℕ) :
    estLambda (scheduleAlpha μ_fHat γ₀ L β) k ≤
      4 * μ_fHat /
        ((γ₀ - μ_fHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (μ_fHat / L_max)))) ^ 2) ∧
      estLambda (scheduleAlpha μ_fHat γ₀ L β) k ≤
        4 * L_max / ((γ₀ - μ_fHat) * (k + 1 : ℝ) ^ 2) := by
  have hγ₀_nn : 0 ≤ γ₀ := by linarith [hγ₀_mem.1]
  have hγ_nn := scheduleGamma_nonneg (μ_fHat := μ_fHat) (β := β) hγ₀_nn fun j ↦ (hL j).1
  have hσ_bounds : ∀ j, μ_fHat ≤ sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) j ∧
      sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) j ≤ L j := fun j ↦
    ⟨le_sigmaCurv_of_nonneg (fun i _ ↦ hβ i j) (fun i _ ↦ hγ_nn i), hσL j⟩
  exact estLambda_le_of_mem_second_interval
    (scheduleGamma_zero μ_fHat γ₀ L β)
    (fun j ↦ scheduleAlpha_def μ_fHat γ₀ L β j)
    (fun j ↦ scheduleGamma_succ_eq_stepGamma_scheduleAlpha μ_fHat γ₀ L β j)
    hμ hγ₀_mem hL hσ_bounds k

/-- Specialization of `estLambda_le_of_gamma_zero` to `scheduleAlpha` and `scheduleGamma`
(where `sigmaCurv_zero` discharges `σ_0 = μ_{\hat{f}}` automatically). -/
theorem estLambda_scheduleAlpha_le_of_gamma_zero {μ_fHat L_max : ℝ}
    {L : ℕ → ℝ} {β : ℕ → ℕ → ℝ}
    (hμ : 0 < μ_fHat)
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hβ : ∀ j k, 0 ≤ β j k)
    (hσL : ∀ k, sigmaCurv μ_fHat β (scheduleGamma μ_fHat 0 L β) k ≤ L k) :
    scheduleAlpha μ_fHat 0 L β 0 = μ_fHat / L 0 ∧
      scheduleGamma μ_fHat 0 L β 1 = μ_fHat ^ 2 / L 0 ∧
      ∀ k ≥ 1,
        estLambda (scheduleAlpha μ_fHat 0 L β) k ≤
          (1 - μ_fHat / L 0) * (1 - μ_fHat / Real.sqrt (L 0 * L_max)) ^ (k - 1) ∧
          estLambda (scheduleAlpha μ_fHat 0 L β) k ≤
            4 * L 0 * L_max / (μ_fHat ^ 2 * (k : ℝ) ^ 2) := by
  have hγ_nn := scheduleGamma_nonneg (μ_fHat := μ_fHat) (γ₀ := 0) (β := β) le_rfl fun j ↦ (hL j).1
  have hσ_bounds : ∀ j, μ_fHat ≤ sigmaCurv μ_fHat β (scheduleGamma μ_fHat 0 L β) j ∧
      sigmaCurv μ_fHat β (scheduleGamma μ_fHat 0 L β) j ≤ L j := fun j ↦
    ⟨le_sigmaCurv_of_nonneg (fun i _ ↦ hβ i j) (fun i _ ↦ hγ_nn i), hσL j⟩
  exact estLambda_le_of_gamma_zero
    (scheduleGamma_zero μ_fHat 0 L β)
    (sigmaCurv_zero μ_fHat β _)
    (fun j ↦ scheduleAlpha_def μ_fHat 0 L β j)
    (fun j ↦ scheduleGamma_succ_eq_stepGamma_scheduleAlpha μ_fHat 0 L β j)
    hμ hL hσ_bounds

/-- Specialization of `estLambda_le_pow_of_pos_le_mu` and `estLambda_le_inv_sq_of_pos_le_mu`
to `scheduleAlpha` and `scheduleGamma`. -/
theorem estLambda_scheduleAlpha_le_of_pos_le_mu {γ₀ μ_fHat L_max : ℝ}
    {L : ℕ → ℝ} {β : ℕ → ℕ → ℝ}
    (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ μ_fHat)
    (hL : ∀ j, 0 < L j ∧ L j ≤ L_max)
    (hβ : ∀ j k, 0 ≤ β j k)
    (hσL : ∀ k, sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) k ≤ L k) (k : ℕ) :
    γ₀ ≤ scheduleGamma μ_fHat γ₀ L β k ∧
      estLambda (scheduleAlpha μ_fHat γ₀ L β) k ≤ (1 - Real.sqrt (γ₀ / L_max)) ^ k ∧
      estLambda (scheduleAlpha μ_fHat γ₀ L β) k ≤
        1 / (1 + (k : ℝ) / 2 * Real.sqrt (γ₀ / L_max)) ^ 2 ∧
      estLambda (scheduleAlpha μ_fHat γ₀ L β) k ≤ 4 * L_max / (γ₀ * (k + 1 : ℝ) ^ 2) := by
  have hγ_nn := scheduleGamma_nonneg (μ_fHat := μ_fHat) (β := β) hγ₀_pos.le fun j ↦ (hL j).1
  have hσ_bounds : ∀ j, μ_fHat ≤ sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) j ∧
      sigmaCurv μ_fHat β (scheduleGamma μ_fHat γ₀ L β) j ≤ L j := fun j ↦
    ⟨le_sigmaCurv_of_nonneg (fun i _ ↦ hβ i j) (fun i _ ↦ hγ_nn i), hσL j⟩
  have hpow := estLambda_le_pow_of_pos_le_mu
    (scheduleGamma_zero μ_fHat γ₀ L β)
    (fun j ↦ scheduleAlpha_def μ_fHat γ₀ L β j)
    (fun j ↦ scheduleGamma_succ_eq_stepGamma_scheduleAlpha μ_fHat γ₀ L β j)
    hγ₀_pos hγ₀_le hL hσ_bounds k
  have hinv := estLambda_le_inv_sq_of_pos_le_mu
    (scheduleGamma_zero μ_fHat γ₀ L β)
    (fun j ↦ scheduleAlpha_def μ_fHat γ₀ L β j)
    (fun j ↦ scheduleGamma_succ_eq_stepGamma_scheduleAlpha μ_fHat γ₀ L β j)
    hγ₀_pos hγ₀_le hL hσ_bounds k
  exact ⟨hpow.1, hpow.2, hinv.1, hinv.2⟩

end Papers.arxiv_2510_02965

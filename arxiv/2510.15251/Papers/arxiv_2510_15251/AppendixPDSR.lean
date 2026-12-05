module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "An Iterative Problem-Driven Scenario Reduction Framework for
   Stochastic Optimization with Conditional Value-at-Risk", arXiv:2510.15251,
   https://arxiv.org/abs/2510.15251. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15251.SBSOCVaR

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 1): Optimality Gap Bounds and Problem-Driven Distance

Formalizes Section II.C and Appendix A-A of Zhuang, Cheng, Qi, Almassalkhi, and Liu
(arXiv:2510.15251): tail-adjusted scenario costs, Table III, unified tail
bounds, problem-driven distance (PDD), optimality-gap (OG) bounds (Eqs. (11a)--(19)), and source
errata (continued in `AppendixPDSRMIP.lean`). All results are proved under standard Lean axioms.

## Main declarations

- **Tail-adjusted cost & Table III / Eq. (15)**: `tailAdjustedCost`,
  `sbsoCVaR_eq_sum_tailAdjustedCost`, `sbsoCVaRReduced_eq_sum_tailAdjustedCost`,
  `abs_sbsoCVaR_sub_sbsoCVaRReduced_le`, `tailAdjustedCost_sorted_eq_indicator`,
  `tailRegimeCoeffs`, `tailAdjustedCost_sub_eq_tailRegime`,
  `abs_tailAdjustedCost_sub_le_tailRegime`, `repairedTailBound`, `printedTailBound`,
  `abs_tailAdjustedCost_sub_le_repairedTailBound`, `not_printedTailBound_valid`.
- **PDD & OG bounds (Eqs. (16)--(19))**: `pdd`, `pdd_self`, `pdd_comm`, `pdd_nonneg`,
  `not_pddBound_linear_shift`, `pdsrCostBound`, `pdsrPddBound`, `optimalityGap_le_pdsrCost`,
  `optimalityGap_le_pdsrCost_two_order`, `abs_sbsoCVaR_sub_sbsoCVaRReduced_le_pdd`,
  `optimalityGap_le_pdsrPdd`, `optimalityGap_le_two_order_pdd`, `exists_pdd_bound_fin4_witness`.

## Source correspondence & errata

Corresponds to compiled sections of `pscc2026.tex`: Section II.C
and Appendix A-A (Eqs. (11a)--(19), Table III `\label{tab:cases}`). Errata formalized:
- **Eq. (13)**: subscript typo `\mathbf 1_{i>N^{\alpha}_{\bm{\zeta}}}` on `G(z,\zeta_k)` should be
  `\mathbf 1_{k>K^{\alpha}_{\bm{\zeta}}}`.
- **Eq. (15)**: right-tail `g_i = \mathbf 1_{i>N^\alpha_\xi}, h_k = \mathbf 1_{k>K^\alpha_\zeta}`
  fails (`not_printedTailBound_valid`); non-tail `i \le N^\alpha_\xi, k \le K^\alpha_\zeta` matches
  Table III (`abs_tailAdjustedCost_sub_le_repairedTailBound`).
- **Eq. (17) (`\eqref{eq:lemma}`)**: bound `|f(z,\xi_i)-f(z,\zeta_k)| \le h(\Vert z\Vert) d(\xi_i,
  \zeta_k)` requires structural hypotheses beyond bounded `Z` (`not_pddBound_linear_shift`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2510_15251

/-! ### 1. Tail-Adjusted Scenario Costs, Table III, and Unified Tail Bound -/

section TailAdjustedAndTableIII

/-- Tail-adjusted scenario cost `val i + lam * (1 - α)⁻¹ * max (val i - v) 0` appearing in the
decomposition of `sbsoCVaR` around threshold `v`. -/
noncomputable def tailAdjustedCost {Ω : Type*} (val : Ω → ℝ) (v α lam : ℝ) (i : Ω) : ℝ :=
  val i + lam * (1 - α)⁻¹ * max (val i - v) 0

/-- Unfolding formula for `tailAdjustedCost`. -/
lemma tailAdjustedCost_def {Ω : Type*} (val : Ω → ℝ) (v α lam : ℝ) (i : Ω) :
    tailAdjustedCost val v α lam i = val i + lam * (1 - α)⁻¹ * max (val i - v) 0 := rfl

/-- Evaluation formula for `tailAdjustedCost`. -/
@[simp, grind =]
lemma tailAdjustedCost_apply {Ω : Type*} (val : Ω → ℝ) (v α lam : ℝ) (i : Ω) :
    tailAdjustedCost val v α lam i = val i + lam * (1 - α)⁻¹ * max (val i - v) 0 := rfl

/-- Decomposition of `sbsoCVaR` as the weighted sum of `tailAdjustedCost` plus
`lam * ProbabilityTheory.finVaR`. -/
theorem sbsoCVaR_eq_sum_tailAdjustedCost {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z =
      (∑ i : Ω, γ i * tailAdjustedCost (f z) (ProbabilityTheory.finVaR γ α (f z)) α lam i) +
        lam * ProbabilityTheory.finVaR γ α (f z) := by
  simpa only [tailAdjustedCost_apply] using sbsoCVaR_eq_sum_add_lam_finVaR γ f α lam z

/-- Decomposition of `sbsoCVaRReduced` as the cluster-weighted sum of `tailAdjustedCost` plus
`lam * ProbabilityTheory.finVaR`. -/
theorem sbsoCVaRReduced_eq_sum_tailAdjustedCost {Ω Γ Z : Type*} [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    sbsoCVaRReduced γ C rep f α lam z =
      (∑ k : Γ, reducedWeight γ C k * tailAdjustedCost (fun j ↦ f z (rep j))
          (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))) α lam k) +
        lam * ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j)) := by
  rw [sbsoCVaRReduced_def]
  exact sbsoCVaR_eq_sum_tailAdjustedCost (reducedWeight γ C) (fun y j ↦ f y (rep j)) α lam z

/-- Exact partition-wise difference identity between `sbsoCVaR` and `sbsoCVaRReduced`. -/
theorem sbsoCVaR_sub_sbsoCVaRReduced_eq {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    {γ : Ω → ℝ} {C : Γ → Finset Ω} (hC : Optimization.IsScenarioPartition C)
    (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z =
      (∑ k : Γ, ∑ i ∈ C k, γ i *
        (tailAdjustedCost (f z) (ProbabilityTheory.finVaR γ α (f z)) α lam i -
          tailAdjustedCost (fun j ↦ f z (rep j))
            (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))) α lam k)) +
        lam * (ProbabilityTheory.finVaR γ α (f z) -
          ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))) := by
  rw [sbsoCVaR_eq_sum_tailAdjustedCost, sbsoCVaRReduced_eq_sum_tailAdjustedCost]
  have hpart := (hC.sum_eq_sum fun i ↦
    γ i * tailAdjustedCost (f z) (ProbabilityTheory.finVaR γ α (f z)) α lam i).symm
  have hred : ∑ k : Γ, reducedWeight γ C k * tailAdjustedCost (fun j ↦ f z (rep j))
        (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))) α lam k =
      ∑ k : Γ, ∑ i ∈ C k, γ i * tailAdjustedCost (fun j ↦ f z (rep j))
        (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))) α lam k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [reducedWeight_apply, Finset.sum_mul]
  rw [hpart, hred]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

/-- Upper bound on `|sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z|` in terms of
cluster-wise differences of tail-adjusted scenario costs and the VaR difference. -/
theorem abs_sbsoCVaR_sub_sbsoCVaRReduced_le {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    {γ : Ω → ℝ} (hγ : ∀ i : Ω, 0 ≤ γ i) {C : Γ → Finset Ω}
    (hC : Optimization.IsScenarioPartition C) (rep : Γ → Ω) (f : Z → Ω → ℝ)
    {α lam : ℝ} (hlam : 0 ≤ lam) (z : Z) :
    |sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z| ≤
      (∑ k : Γ, ∑ i ∈ C k, γ i *
        |tailAdjustedCost (f z) (ProbabilityTheory.finVaR γ α (f z)) α lam i -
          tailAdjustedCost (fun j ↦ f z (rep j))
            (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))) α lam k|) +
        lam * |ProbabilityTheory.finVaR γ α (f z) -
          ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))| := by
  rw [sbsoCVaR_sub_sbsoCVaRReduced_eq hC rep f α lam z]
  refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_of_nonneg hlam]))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (hγ i)]

/-- Sorted indicator formula for `tailAdjustedCost` of any monotone cost vector `val : Fin N → ℝ`
at VaR crossing index `idx : Fin N`. Applies symmetrically to both original and reduced scenario
sets. -/
theorem tailAdjustedCost_sorted_eq_indicator {N : ℕ} {γ : Fin N → ℝ} {val : Fin N → ℝ}
    {α lam : ℝ} {idx i : Fin N}
    (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hmono : Monotone val) (hidx : IsVaRIndex γ α idx) :
    tailAdjustedCost val (ProbabilityTheory.finVaR γ α val) α lam i =
      val i + if idx < i then lam * (1 - α)⁻¹ * (val i - val idx) else 0 := by
  rw [tailAdjustedCost_apply, ← eq_finVaR_of_isVaRIndex hγ ⟨hα.1, hα.2.le⟩ hmono hidx]
  split_ifs with hi
  · rw [max_eq_left (sub_nonneg.mpr (hmono hi.le))]
  · rw [max_eq_right (sub_nonpos.mpr (hmono (not_lt.mp hi))), mul_zero]

/-- Regime coefficients `(a, b, c, d)` for decomposing the difference between original and
reduced tail-adjusted scenario costs across the four tail-index regimes `(i > jStar, k > kStar)`.
-/
noncomputable def tailRegimeCoeffs (lam α : ℝ) (gtXi gtZeta : Bool) : ℝ × ℝ × ℝ × ℝ :=
  match gtXi, gtZeta with
  | false, false => (1, 0, 0, 0) | true, false => (1, 0, lam * (1 - α)⁻¹, 0)
  | false, true => (1 + lam * (1 - α)⁻¹, -(lam * (1 - α)⁻¹), -(lam * (1 - α)⁻¹), 0)
  | true, true => (1 + lam * (1 - α)⁻¹, -(lam * (1 - α)⁻¹), 0, 0)

/-- Unfolding formula for `tailRegimeCoeffs`. -/
lemma tailRegimeCoeffs_def (lam α : ℝ) (gtXi gtZeta : Bool) :
    tailRegimeCoeffs lam α gtXi gtZeta = match gtXi, gtZeta with
      | false, false => (1, 0, 0, 0) | true, false => (1, 0, lam * (1 - α)⁻¹, 0)
      | false, true => (1 + lam * (1 - α)⁻¹, -(lam * (1 - α)⁻¹), -(lam * (1 - α)⁻¹), 0)
      | true, true => (1 + lam * (1 - α)⁻¹, -(lam * (1 - α)⁻¹), 0, 0) := rfl

/-- Evaluation formula for `tailRegimeCoeffs`. -/
@[simp, grind =]
lemma tailRegimeCoeffs_apply (lam α : ℝ) (gtXi gtZeta : Bool) :
    tailRegimeCoeffs lam α gtXi gtZeta = match gtXi, gtZeta with
      | false, false => (1, 0, 0, 0) | true, false => (1, 0, lam * (1 - α)⁻¹, 0)
      | false, true => (1 + lam * (1 - α)⁻¹, -(lam * (1 - α)⁻¹), -(lam * (1 - α)⁻¹), 0)
      | true, true => (1 + lam * (1 - α)⁻¹, -(lam * (1 - α)⁻¹), 0, 0) := rfl

/-- Exact algebraic decomposition of the difference of tail-adjusted costs into four elementary
differences weighted by `tailRegimeCoeffs`. -/
theorem tailAdjustedCost_sub_eq_tailRegime {N K : ℕ} {γXi : Fin N → ℝ} {γZeta : Fin K → ℝ}
    {valXi : Fin N → ℝ} {valZeta : Fin K → ℝ} {α lam : ℝ} {jStar i : Fin N} {kStar k : Fin K}
    (hγXi : ProbabilityTheory.IsProbDist γXi) (hγZeta : ProbabilityTheory.IsProbDist γZeta)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hmonoXi : Monotone valXi) (hidxXi : IsVaRIndex γXi α jStar)
    (hmonoZeta : Monotone valZeta) (hidxZeta : IsVaRIndex γZeta α kStar) :
    let (a, b, c, d) := tailRegimeCoeffs lam α (decide (jStar < i)) (decide (kStar < k))
    tailAdjustedCost valXi (ProbabilityTheory.finVaR γXi α valXi) α lam i -
        tailAdjustedCost valZeta (ProbabilityTheory.finVaR γZeta α valZeta) α lam k =
      a * (valXi i - valZeta k) + b * (valXi jStar - valZeta kStar) +
        c * (valXi i - valXi jStar) + d * (valZeta k - valZeta kStar) := by
  dsimp only
  rw [tailAdjustedCost_sorted_eq_indicator hγXi hα hmonoXi hidxXi,
    tailAdjustedCost_sorted_eq_indicator hγZeta hα hmonoZeta hidxZeta]
  by_cases hi : jStar < i <;> by_cases hk : kStar < k <;>
    simp [tailRegimeCoeffs_apply, hi, hk] <;> ring

/-- Triangle-inequality bound on `|G_ξ(i) - G_ζ(k)|` using `tailRegimeCoeffs`. -/
theorem abs_tailAdjustedCost_sub_le_tailRegime {N K : ℕ} {γXi : Fin N → ℝ} {γZeta : Fin K → ℝ}
    {valXi : Fin N → ℝ} {valZeta : Fin K → ℝ} {α lam : ℝ} {jStar i : Fin N} {kStar k : Fin K}
    (hγXi : ProbabilityTheory.IsProbDist γXi) (hγZeta : ProbabilityTheory.IsProbDist γZeta)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hmonoXi : Monotone valXi) (hidxXi : IsVaRIndex γXi α jStar)
    (hmonoZeta : Monotone valZeta) (hidxZeta : IsVaRIndex γZeta α kStar) :
    let (a, b, c, d) := tailRegimeCoeffs lam α (decide (jStar < i)) (decide (kStar < k))
    |tailAdjustedCost valXi (ProbabilityTheory.finVaR γXi α valXi) α lam i -
        tailAdjustedCost valZeta (ProbabilityTheory.finVaR γZeta α valZeta) α lam k| ≤
      |a| * |valXi i - valZeta k| + |b| * |valXi jStar - valZeta kStar| +
        |c| * |valXi i - valXi jStar| + |d| * |valZeta k - valZeta kStar| := by
  dsimp only
  rw [tailAdjustedCost_sub_eq_tailRegime hγXi hγZeta hα hmonoXi hidxXi hmonoZeta hidxZeta]
  let t := tailRegimeCoeffs lam α (decide (jStar < i)) (decide (kStar < k))
  have h1 := abs_add_le (t.1 * (valXi i - valZeta k)) (t.2.1 * (valXi jStar - valZeta kStar))
  have h2 := abs_add_le (t.1 * (valXi i - valZeta k) + t.2.1 * (valXi jStar - valZeta kStar))
    (t.2.2.1 * (valXi i - valXi jStar))
  have h3 := abs_add_le (t.1 * (valXi i - valZeta k) + t.2.1 * (valXi jStar - valZeta kStar) +
    t.2.2.1 * (valXi i - valXi jStar)) (t.2.2.2 * (valZeta k - valZeta kStar))
  simp only [abs_mul] at h1 h2 h3
  change |t.1 * (valXi i - valZeta k) + t.2.1 * (valXi jStar - valZeta kStar) +
    t.2.2.1 * (valXi i - valXi jStar) + t.2.2.2 * (valZeta k - valZeta kStar)| ≤ _
  linarith

/-- Unified indicator upper bound on `|G_ξ(i) - G_ζ(k)|` using the non-tail prefix indicators
`g_i = 1_{i ≤ jStar}` and `h_k = 1_{k ≤ kStar}`. -/
noncomputable def repairedTailBound {N K : ℕ} (lam α : ℝ) (valXi : Fin N → ℝ)
    (valZeta : Fin K → ℝ) (jStar i : Fin N) (kStar k : Fin K) : ℝ :=
  let g : ℝ := if i ≤ jStar then 1 else 0; let h : ℝ := if k ≤ kStar then 1 else 0
  (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * |valXi i - valZeta k| +
    lam * (1 - α)⁻¹ * (1 - h) * |valXi jStar - valZeta kStar| +
    lam * (1 - α)⁻¹ * |h - g| * |valXi i - valXi jStar|

/-- Unfolding formula for `repairedTailBound`. -/
lemma repairedTailBound_def {N K : ℕ} (lam α : ℝ) (valXi : Fin N → ℝ) (valZeta : Fin K → ℝ)
    (jStar i : Fin N) (kStar k : Fin K) :
    repairedTailBound lam α valXi valZeta jStar i kStar k =
      let g : ℝ := if i ≤ jStar then 1 else 0; let h : ℝ := if k ≤ kStar then 1 else 0
      (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * |valXi i - valZeta k| +
        lam * (1 - α)⁻¹ * (1 - h) * |valXi jStar - valZeta kStar| +
        lam * (1 - α)⁻¹ * |h - g| * |valXi i - valXi jStar| := rfl

/-- Evaluation formula for `repairedTailBound`. -/
@[simp, grind =]
lemma repairedTailBound_apply {N K : ℕ} (lam α : ℝ) (valXi : Fin N → ℝ) (valZeta : Fin K → ℝ)
    (jStar i : Fin N) (kStar k : Fin K) :
    repairedTailBound lam α valXi valZeta jStar i kStar k =
      let g : ℝ := if i ≤ jStar then 1 else 0; let h : ℝ := if k ≤ kStar then 1 else 0
      (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * |valXi i - valZeta k| +
        lam * (1 - α)⁻¹ * (1 - h) * |valXi jStar - valZeta kStar| +
        lam * (1 - α)⁻¹ * |h - g| * |valXi i - valXi jStar| := rfl

/-- Literal printed unified indicator expression using the right-tail indicators
`g_i = 1_{jStar < i}` and `h_k = 1_{kStar < k}`. -/
noncomputable def printedTailBound {N K : ℕ} (lam α : ℝ) (valXi : Fin N → ℝ)
    (valZeta : Fin K → ℝ) (jStar i : Fin N) (kStar k : Fin K) : ℝ :=
  let g : ℝ := if jStar < i then 1 else 0; let h : ℝ := if kStar < k then 1 else 0
  (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * |valXi i - valZeta k| +
    lam * (1 - α)⁻¹ * (1 - h) * |valXi jStar - valZeta kStar| +
    lam * (1 - α)⁻¹ * |h - g| * |valXi i - valXi jStar|

/-- Unfolding formula for `printedTailBound`. -/
lemma printedTailBound_def {N K : ℕ} (lam α : ℝ) (valXi : Fin N → ℝ) (valZeta : Fin K → ℝ)
    (jStar i : Fin N) (kStar k : Fin K) :
    printedTailBound lam α valXi valZeta jStar i kStar k =
      let g : ℝ := if jStar < i then 1 else 0; let h : ℝ := if kStar < k then 1 else 0
      (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * |valXi i - valZeta k| +
        lam * (1 - α)⁻¹ * (1 - h) * |valXi jStar - valZeta kStar| +
        lam * (1 - α)⁻¹ * |h - g| * |valXi i - valXi jStar| := rfl

/-- Evaluation formula for `printedTailBound`. -/
@[simp, grind =]
lemma printedTailBound_apply {N K : ℕ} (lam α : ℝ) (valXi : Fin N → ℝ) (valZeta : Fin K → ℝ)
    (jStar i : Fin N) (kStar k : Fin K) :
    printedTailBound lam α valXi valZeta jStar i kStar k =
      let g : ℝ := if jStar < i then 1 else 0; let h : ℝ := if kStar < k then 1 else 0
      (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * |valXi i - valZeta k| +
        lam * (1 - α)⁻¹ * (1 - h) * |valXi jStar - valZeta kStar| +
        lam * (1 - α)⁻¹ * |h - g| * |valXi i - valXi jStar| := rfl

/-- Exact identification between `repairedTailBound` and the absolute-coefficient bound from
`tailRegimeCoeffs` whenever `0 ≤ lam` and `α < 1`. -/
lemma repairedTailBound_eq_tailRegime {N K : ℕ} {lam α : ℝ} (hlam : 0 ≤ lam) (hα : α < 1)
    (valXi : Fin N → ℝ) (valZeta : Fin K → ℝ) (jStar i : Fin N) (kStar k : Fin K) :
    let (a, b, c, d) := tailRegimeCoeffs lam α (decide (jStar < i)) (decide (kStar < k))
    repairedTailBound lam α valXi valZeta jStar i kStar k =
      |a| * |valXi i - valZeta k| + |b| * |valXi jStar - valZeta kStar| +
        |c| * |valXi i - valXi jStar| + |d| * |valZeta k - valZeta kStar| := by
  have hr : 0 ≤ lam * (1 - α)⁻¹ := mul_nonneg hlam (inv_nonneg.mpr (sub_pos.mpr hα).le)
  have hr1 : 0 ≤ 1 + lam * (1 - α)⁻¹ := by linarith
  by_cases hi : jStar < i <;> by_cases hk : kStar < k
  · simp [repairedTailBound_apply, tailRegimeCoeffs_apply, hi, hk, not_le_of_gt hi, not_le_of_gt hk,
      abs_of_nonneg hr, abs_of_nonneg hr1]
  · simp [repairedTailBound_apply, tailRegimeCoeffs_apply, hi, hk, not_le_of_gt hi, not_lt.mp hk,
      abs_of_nonneg hr]
  · simp [repairedTailBound_apply, tailRegimeCoeffs_apply, hi, hk, not_lt.mp hi, not_le_of_gt hk,
      abs_of_nonneg hr, abs_of_nonneg hr1]
  · simp [repairedTailBound_apply, tailRegimeCoeffs_apply, hi, hk, not_lt.mp hi, not_lt.mp hk]

/-- Nonnegativity of `repairedTailBound` whenever `0 ≤ lam` and `α < 1`. -/
lemma repairedTailBound_nonneg {N K : ℕ} {lam α : ℝ} (hlam : 0 ≤ lam) (hα : α < 1)
    (valXi : Fin N → ℝ) (valZeta : Fin K → ℝ) (jStar i : Fin N) (kStar k : Fin K) :
    0 ≤ repairedTailBound lam α valXi valZeta jStar i kStar k := by
  rw [repairedTailBound_eq_tailRegime hlam hα]; positivity

/-- Unconditional upper bound on `|G_ξ(i) - G_ζ(k)|` by `repairedTailBound` across all four
tail-index regimes. -/
theorem abs_tailAdjustedCost_sub_le_repairedTailBound {N K : ℕ} {γXi : Fin N → ℝ}
    {γZeta : Fin K → ℝ} {valXi : Fin N → ℝ} {valZeta : Fin K → ℝ} {α lam : ℝ}
    {jStar i : Fin N} {kStar k : Fin K}
    (hγXi : ProbabilityTheory.IsProbDist γXi) (hγZeta : ProbabilityTheory.IsProbDist γZeta)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) (hmonoXi : Monotone valXi)
    (hidxXi : IsVaRIndex γXi α jStar) (hmonoZeta : Monotone valZeta)
    (hidxZeta : IsVaRIndex γZeta α kStar) :
    |tailAdjustedCost valXi (ProbabilityTheory.finVaR γXi α valXi) α lam i -
        tailAdjustedCost valZeta (ProbabilityTheory.finVaR γZeta α valZeta) α lam k| ≤
      repairedTailBound lam α valXi valZeta jStar i kStar k := by
  rw [repairedTailBound_eq_tailRegime hlam hα.2]
  exact abs_tailAdjustedCost_sub_le_tailRegime hγXi hγZeta hα hmonoXi hidxXi hmonoZeta hidxZeta

private lemma fin4Unif_isProbDist : ProbabilityTheory.IsProbDist (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_four]; norm_num⟩

private lemma fin4TwoCluster_isScenarioPartition : Optimization.IsScenarioPartition
    (fun k : Fin 2 ↦ if k = 0 then ({0, 1} : Finset (Fin 4)) else {2, 3}) := by
  rw [Optimization.isScenarioPartition_iff]
  refine ⟨fun k ↦ by fin_cases k <;> simp, fun k₁ k₂ hne ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hne ⊢, fun i ↦ by fin_cases i <;> simp⟩

private lemma fin4Unif_isVaRIndex : IsVaRIndex (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) (1 / 2) 1 := by
  rw [isVaRIndex_iff, Fin.sum_univ_four, Fin.sum_univ_four]; norm_num

private lemma fin4TwoCluster_w (k : Fin 2) :
    reducedWeight (fun _ : Fin 4 ↦ (1 / 4 : ℝ))
      (fun j : Fin 2 ↦ if j = 0 then ({0, 1} : Finset (Fin 4)) else {2, 3}) k = 1 / 2 := by
  rw [reducedWeight_apply]; fin_cases k <;> simp <;> norm_num

private lemma fin4TwoCluster_isVaRIndex :
    IsVaRIndex (reducedWeight (fun _ : Fin 4 ↦ (1 / 4 : ℝ))
      (fun k : Fin 2 ↦ if k = 0 then ({0, 1} : Finset (Fin 4)) else {2, 3})) (1 / 2) 0 := by
  rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two,
    fin4TwoCluster_w 0, fin4TwoCluster_w 1]; norm_num

/-- Counterexample showing that the literal right-tail indicator formula `printedTailBound`
can strictly underestimate `|G_ξ(i) - G_ζ(k)|`: for `N = 4`, `K = 2`, uniform weights `γ = 1/4`,
`α = 1/2`, `lam = 1`, `valXi = ![0, 1, 2, 5]`, `C = ({0, 1}, {2, 3})`, `rep = ![0, 2]`, at
`(i, k) = (3, 1)` we have `|G_ξ(3) - G_ζ(1)| = 7 > 3 = printedTailBound`. -/
theorem not_printedTailBound_valid :
    let γ : Fin 4 → ℝ := fun _ ↦ 1 / 4; let valXi : Fin 4 → ℝ := ![0, 1, 2, 5]
    let C : Fin 2 → Finset (Fin 4) := fun k ↦ if k = 0 then {0, 1} else {2, 3}
    let rep : Fin 2 → Fin 4 := ![0, 2]; let valZeta : Fin 2 → ℝ := fun k ↦ valXi (rep k)
    ProbabilityTheory.IsProbDist γ ∧ Optimization.IsScenarioPartition C ∧
      (∀ k : Fin 2, rep k ∈ C k) ∧ Monotone valXi ∧ Monotone valZeta ∧
      IsVaRIndex γ (1 / 2) 1 ∧ IsVaRIndex (reducedWeight γ C) (1 / 2) 0 ∧
      |tailAdjustedCost valXi (ProbabilityTheory.finVaR γ (1 / 2) valXi) (1 / 2) 1 3 -
        tailAdjustedCost valZeta
          (ProbabilityTheory.finVaR (reducedWeight γ C) (1 / 2) valZeta) (1 / 2) 1 1| = 7 ∧
      printedTailBound 1 (1 / 2) valXi valZeta 1 3 0 1 = 3 ∧
      printedTailBound 1 (1 / 2) valXi valZeta 1 3 0 1 <
        |tailAdjustedCost valXi (ProbabilityTheory.finVaR γ (1 / 2) valXi) (1 / 2) 1 3 -
          tailAdjustedCost valZeta
            (ProbabilityTheory.finVaR (reducedWeight γ C) (1 / 2) valZeta) (1 / 2) 1 1| := by
  intro γ valXi C rep valZeta
  have hmXi : Monotone valXi := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [valXi]
  have hmZeta : Monotone valZeta := fun a b hab ↦ hmXi (by
    fin_cases a <;> fin_cases b <;> first | exact le_rfl | exact absurd hab (by decide) | decide)
  have hG3 :
      tailAdjustedCost valXi (ProbabilityTheory.finVaR γ (1 / 2) valXi) (1 / 2) 1 3 = 13 := by
    rw [tailAdjustedCost_sorted_eq_indicator fin4Unif_isProbDist ⟨by norm_num, by norm_num⟩
      hmXi fin4Unif_isVaRIndex]
    simp [show (1 : Fin 4) < 3 by decide, valXi]; norm_num
  have hG1 : tailAdjustedCost valZeta
      (ProbabilityTheory.finVaR (reducedWeight γ C) (1 / 2) valZeta) (1 / 2) 1 1 = 6 := by
    rw [tailAdjustedCost_sorted_eq_indicator
      (isProbDist_reducedWeight fin4Unif_isProbDist fin4TwoCluster_isScenarioPartition)
      ⟨by norm_num, by norm_num⟩ hmZeta fin4TwoCluster_isVaRIndex]
    simp [show (0 : Fin 2) < 1 by decide, valZeta, rep, valXi]; norm_num
  have hdiff : |tailAdjustedCost valXi (ProbabilityTheory.finVaR γ (1 / 2) valXi) (1 / 2) 1 3 -
      tailAdjustedCost valZeta
        (ProbabilityTheory.finVaR (reducedWeight γ C) (1 / 2) valZeta) (1 / 2) 1 1| = 7 := by
    rw [hG3, hG1]; norm_num
  have hprinted : printedTailBound 1 (1 / 2) valXi valZeta 1 3 0 1 = 3 := by
    rw [printedTailBound_apply]
    simp [show (1 : Fin 4) < 3 by decide, show (0 : Fin 2) < 1 by decide, valZeta, rep, valXi]
    norm_num
  exact ⟨fin4Unif_isProbDist, fin4TwoCluster_isScenarioPartition,
    fun k ↦ by fin_cases k <;> simp [rep, C], hmXi, hmZeta, fin4Unif_isVaRIndex,
    fin4TwoCluster_isVaRIndex, hdiff, hprinted, by rw [hdiff, hprinted]; norm_num⟩

end TailAdjustedAndTableIII

/-! ### 2. Problem-Driven Distance and OG Upper Bounds (Eqs. (16)--(19)) -/

section PDDAndOGBounds

/-- Problem-driven distance `d(ξ_i, ξ_j) = f(z*_j, i) - f(z*_i, i) + f(z*_i, j) - f(z*_j, j)`
between two scenarios `i, j : Ω` using scenario-optimal decisions `zStar : Ω → Z`. -/
def pdd {Ω Z : Type*} (f : Z → Ω → ℝ) (zStar : Ω → Z) (i j : Ω) : ℝ :=
  f (zStar j) i - f (zStar i) i + f (zStar i) j - f (zStar j) j

/-- Unfolding formula for `pdd`. -/
lemma pdd_def {Ω Z : Type*} (f : Z → Ω → ℝ) (zStar : Ω → Z) (i j : Ω) :
    pdd f zStar i j = f (zStar j) i - f (zStar i) i + f (zStar i) j - f (zStar j) j :=
  rfl

/-- Evaluation formula for `pdd`. -/
@[simp, grind =]
lemma pdd_apply {Ω Z : Type*} (f : Z → Ω → ℝ) (zStar : Ω → Z) (i j : Ω) :
    pdd f zStar i j = f (zStar j) i - f (zStar i) i + f (zStar i) j - f (zStar j) j :=
  rfl

/-- Self-distance vanishes for `pdd`. -/
lemma pdd_self {Ω Z : Type*} (f : Z → Ω → ℝ) (zStar : Ω → Z) (i : Ω) :
    pdd f zStar i i = 0 := by
  rw [pdd_apply]
  ring

/-- Symmetry of `pdd`. -/
lemma pdd_comm {Ω Z : Type*} (f : Z → Ω → ℝ) (zStar : Ω → Z) (i j : Ω) :
    pdd f zStar i j = pdd f zStar j i := by
  rw [pdd_apply, pdd_apply]
  ring

/-- Nonnegativity of `pdd f zStar i j` whenever `zStar i` and `zStar j` minimize their respective
scenario cost functions over a feasible set `Zset` containing both. -/
theorem pdd_nonneg {Ω Z : Type*} {f : Z → Ω → ℝ} {zStar : Ω → Z} {Zset : Set Z} {i j : Ω}
    (hiMem : zStar i ∈ Zset) (hjMem : zStar j ∈ Zset)
    (hiMin : IsMinOn (fun z ↦ f z i) Zset (zStar i))
    (hjMin : IsMinOn (fun z ↦ f z j) Zset (zStar j)) :
    0 ≤ pdd f zStar i j := by
  have h1 : f (zStar i) i ≤ f (zStar j) i := isMinOn_iff.mp hiMin (zStar j) hjMem
  have h2 : f (zStar j) j ≤ f (zStar i) j := isMinOn_iff.mp hjMin (zStar i) hiMem
  rw [pdd_apply]
  linarith

/-- Counterexample showing that the PDD cost-difference bound requires structural hypotheses
beyond boundedness of `Zset`: for `f z i = z + i` on `Zset = [0, 1]`, all scenario-optimal
decisions coincide (`zStar i = 0`), yielding `pdd = 0` while `|f z 0 - f z 1| = 1`. -/
theorem not_pddBound_linear_shift :
    let Zset : Set ℝ := Set.Icc 0 1; let f : ℝ → Fin 2 → ℝ := fun z i ↦ z + (i : ℝ)
    let zStar : Fin 2 → ℝ := fun _ ↦ 0
    (∀ i : Fin 2, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i)) ∧
      (∀ i j : Fin 2, pdd f zStar i j = 0) ∧ (∀ z ∈ Zset, |f z 0 - f z 1| = 1) ∧
      ¬ ∃ h : ℝ → ℝ, ∀ z ∈ Zset, ∀ i j : Fin 2, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j := by
  intro Zset f zStar
  have hpdd0 : ∀ i j : Fin 2, pdd f zStar i j = 0 := fun i j ↦ by
    rw [pdd_apply]; simp only [f, zStar]; ring
  have hdiff : ∀ z ∈ Zset, |f z 0 - f z 1| = 1 := fun z _ ↦ by simp [f]
  refine ⟨fun i ↦ ⟨⟨le_rfl, zero_le_one⟩, isMinOn_iff.mpr fun z hz ↦ by
      simp only [f, zStar, zero_add]; linarith [hz.1]⟩,
    hpdd0, hdiff, fun ⟨h, hh⟩ ↦ ?_⟩
  have h1 := hh 0 ⟨le_rfl, zero_le_one⟩ 0 1
  rw [hpdd0 0 1, mul_zero, hdiff 0 ⟨le_rfl, zero_le_one⟩] at h1; norm_num at h1

/-- Cost-level upper bound on `|sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z|` at a
fixed decision `z` and sorted crossing indices `(jStar, kStar)`. -/
noncomputable def pdsrCostBound {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ)
    (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) (f : Z → Fin N → ℝ)
    (α lam : ℝ) (jStar : Fin N) (kStar : Fin K) (z : Z) : ℝ :=
  (∑ k : Fin K, ∑ i ∈ C k, γ i *
    repairedTailBound lam α (f z) (fun q ↦ f z (rep q)) jStar i kStar k) +
    lam * |f z jStar - f z (rep kStar)|

/-- Unfolding formula for `pdsrCostBound`. -/
lemma pdsrCostBound_def {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) (α lam : ℝ) (jStar : Fin N) (kStar : Fin K)
    (z : Z) : pdsrCostBound γ C rep f α lam jStar kStar z =
      (∑ k : Fin K, ∑ i ∈ C k, γ i *
        repairedTailBound lam α (f z) (fun q ↦ f z (rep q)) jStar i kStar k) +
        lam * |f z jStar - f z (rep kStar)| := rfl

/-- Evaluation formula for `pdsrCostBound`. -/
@[simp, grind =]
lemma pdsrCostBound_apply {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) (α lam : ℝ) (jStar : Fin N) (kStar : Fin K)
    (z : Z) : pdsrCostBound γ C rep f α lam jStar kStar z =
      (∑ k : Fin K, ∑ i ∈ C k, γ i *
        repairedTailBound lam α (f z) (fun q ↦ f z (rep q)) jStar i kStar k) +
        lam * |f z jStar - f z (rep kStar)| := rfl

/-- PDD-level inner upper-bound expression for a sorted scenario partition `(C, rep)` and matrix
`pddMat : Fin N → Fin N → ℝ`. -/
noncomputable def pdsrPddBound {N K : ℕ} (γ : Fin N → ℝ) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (pddMat : Fin N → Fin N → ℝ) (α lam : ℝ)
    (jStar : Fin N) (kStar : Fin K) : ℝ :=
  (∑ k : Fin K, ∑ i ∈ C k, γ i *
    (let g : ℝ := if i ≤ jStar then 1 else 0; let h : ℝ := if k ≤ kStar then 1 else 0
     (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * pddMat i (rep k) +
       lam * (1 - α)⁻¹ * (1 - h) * pddMat jStar (rep kStar) +
       lam * (1 - α)⁻¹ * |h - g| * pddMat i jStar)) + lam * pddMat jStar (rep kStar)

/-- Unfolding formula for `pdsrPddBound`. -/
lemma pdsrPddBound_def {N K : ℕ} (γ : Fin N → ℝ) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (pddMat : Fin N → Fin N → ℝ) (α lam : ℝ)
    (jStar : Fin N) (kStar : Fin K) :
    pdsrPddBound γ C rep pddMat α lam jStar kStar =
      (∑ k : Fin K, ∑ i ∈ C k, γ i *
        (let g : ℝ := if i ≤ jStar then 1 else 0; let h : ℝ := if k ≤ kStar then 1 else 0
         (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * pddMat i (rep k) +
           lam * (1 - α)⁻¹ * (1 - h) * pddMat jStar (rep kStar) +
           lam * (1 - α)⁻¹ * |h - g| * pddMat i jStar)) + lam * pddMat jStar (rep kStar) := rfl

/-- Evaluation formula for `pdsrPddBound`. -/
@[simp, grind =]
lemma pdsrPddBound_apply {N K : ℕ} (γ : Fin N → ℝ) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (pddMat : Fin N → Fin N → ℝ) (α lam : ℝ)
    (jStar : Fin N) (kStar : Fin K) :
    pdsrPddBound γ C rep pddMat α lam jStar kStar =
      (∑ k : Fin K, ∑ i ∈ C k, γ i *
        (let g : ℝ := if i ≤ jStar then 1 else 0; let h : ℝ := if k ≤ kStar then 1 else 0
         (h + (1 + lam * (1 - α)⁻¹) * (1 - h)) * pddMat i (rep k) +
           lam * (1 - α)⁻¹ * (1 - h) * pddMat jStar (rep kStar) +
           lam * (1 - α)⁻¹ * |h - g| * pddMat i jStar)) + lam * pddMat jStar (rep kStar) := rfl

/-- Nonnegativity of `pdsrPddBound` when weights, `pddMat`, and `lam` are nonnegative and `α < 1`.
-/
lemma pdsrPddBound_nonneg {N K : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i : Fin N, 0 ≤ γ i)
    (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) {pddMat : Fin N → Fin N → ℝ}
    (hpdd : ∀ i j : Fin N, 0 ≤ pddMat i j) {α lam : ℝ} (hα : α < 1) (hlam : 0 ≤ lam)
    (jStar : Fin N) (kStar : Fin K) :
    0 ≤ pdsrPddBound γ C rep pddMat α lam jStar kStar := by
  have hr : 0 ≤ lam * (1 - α)⁻¹ := mul_nonneg hlam (inv_nonneg.mpr (sub_pos.mpr hα).le)
  rw [pdsrPddBound_apply]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hγ i) (add_nonneg (add_nonneg (mul_nonneg (by split_ifs <;> linarith)
      (hpdd i (rep k))) (mul_nonneg (by split_ifs <;> nlinarith) (hpdd jStar (rep kStar))))
      (mul_nonneg (mul_nonneg hr (abs_nonneg _)) (hpdd i jStar))))
    (mul_nonneg hlam (hpdd jStar (rep kStar)))

/-- Unconditional single-decision approximation bound in terms of `pdsrCostBound` for sorted
scenario costs. -/
theorem abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost {N K : ℕ} {Z : Type*}
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) {α lam : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) {z : Z} {jStar : Fin N} {kStar : Fin K}
    (hmonoXi : Monotone (f z)) (hidxXi : IsVaRIndex γ α jStar)
    (hmonoZeta : Monotone (fun k ↦ f z (rep k)))
    (hidxZeta : IsVaRIndex (reducedWeight γ C) α kStar) :
    |sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z| ≤
      pdsrCostBound γ C rep f α lam jStar kStar z := by
  have hprobZeta := isProbDist_reducedWeight hγ hC
  have hsum : ∑ k : Fin K, ∑ i ∈ C k, γ i *
        |tailAdjustedCost (f z) (ProbabilityTheory.finVaR γ α (f z)) α lam i -
          tailAdjustedCost (fun j ↦ f z (rep j))
            (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j))) α lam k| ≤
      ∑ k : Fin K, ∑ i ∈ C k, γ i *
        repairedTailBound lam α (f z) (fun q ↦ f z (rep q)) jStar i kStar k :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (abs_tailAdjustedCost_sub_le_repairedTailBound hγ hprobZeta hα hlam hmonoXi hidxXi
        hmonoZeta hidxZeta) (hγ.nonneg i)
  have hvar : ProbabilityTheory.finVaR γ α (f z) -
      ProbabilityTheory.finVaR (reducedWeight γ C) α (fun j ↦ f z (rep j)) =
      f z jStar - f z (rep kStar) := by
    rw [← eq_finVaR_of_isVaRIndex hγ ⟨hα.1, hα.2.le⟩ hmonoXi hidxXi,
      ← eq_finVaR_of_isVaRIndex hprobZeta ⟨hα.1, hα.2.le⟩ hmonoZeta hidxZeta]
  rw [pdsrCostBound_apply, ← hvar]
  exact (abs_sbsoCVaR_sub_sbsoCVaRReduced_le hγ.nonneg hC rep f (α := α) hlam z).trans
    (add_le_add hsum le_rfl)

/-- Unconditional optimality gap upper bound in terms of `pdsrCostBound` when both `zStarZeta`
and `zStarXi` share the sorted scenario orderings. -/
theorem optimalityGap_le_pdsrCost {N K : ℕ} {Z : Type*}
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) {α lam : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) {Zset : Set Z} {zStarZeta zStarXi : Z}
    (hMinRed : IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta)
    (hXiMem : zStarXi ∈ Zset) {jStar : Fin N} {kStar : Fin K}
    (hidxXi : IsVaRIndex γ α jStar) (hidxZeta : IsVaRIndex (reducedWeight γ C) α kStar)
    (hmonoZeta1 : Monotone (f zStarZeta)) (hmonoZeta2 : Monotone (fun k ↦ f zStarZeta (rep k)))
    (hmonoXi1 : Monotone (f zStarXi)) (hmonoXi2 : Monotone (fun k ↦ f zStarXi (rep k))) :
    optimalityGap γ f α lam zStarZeta zStarXi ≤
      pdsrCostBound γ C rep f α lam jStar kStar zStarZeta +
        pdsrCostBound γ C rep f α lam jStar kStar zStarXi :=
  (optimalityGap_le_abs_sub_add_abs_sub γ f α lam hMinRed hXiMem).trans (add_le_add
    (abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost hγ hC rep f hα hlam hmonoZeta1 hidxXi
      hmonoZeta2 hidxZeta)
    (abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost hγ hC rep f hα hlam hmonoXi1 hidxXi
      hmonoXi2 hidxZeta))

/-- Pulled-back cluster partition along permutations `σ : Equiv.Perm (Fin N)` and
`τ : Equiv.Perm (Fin K)`. -/
def permPartition {N K : ℕ} (C : Fin K → Finset (Fin N))
    (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin K)) (k : Fin K) : Finset (Fin N) :=
  (C (τ k)).map σ.symm.toEmbedding

/-- Unfolding formula for `permPartition`. -/
lemma permPartition_def {N K : ℕ} (C : Fin K → Finset (Fin N)) (σ : Equiv.Perm (Fin N))
    (τ : Equiv.Perm (Fin K)) (k : Fin K) :
    permPartition C σ τ k = (C (τ k)).map σ.symm.toEmbedding := rfl

/-- Evaluation formula for `permPartition`. -/
@[simp, grind =]
lemma permPartition_apply {N K : ℕ} (C : Fin K → Finset (Fin N)) (σ : Equiv.Perm (Fin N))
    (τ : Equiv.Perm (Fin K)) (k : Fin K) :
    permPartition C σ τ k = (C (τ k)).map σ.symm.toEmbedding := rfl

lemma isScenarioPartition_permPartition {N K : ℕ} {C : Fin K → Finset (Fin N)}
    (hC : Optimization.IsScenarioPartition C) (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin K)) :
    Optimization.IsScenarioPartition (permPartition C σ τ) := by
  rw [Optimization.isScenarioPartition_iff]
  refine ⟨fun k ↦ let ⟨x, hx⟩ := hC.nonempty_group (τ k);
      ⟨σ.symm x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩,
    fun k₁ k₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_,
    fun i ↦ let ⟨k₀, hk₀⟩ := hC.exists_mem (σ i);
      ⟨τ.symm k₀, Finset.mem_map.mpr ⟨σ i, by simpa using hk₀, σ.symm_apply_apply i⟩⟩⟩
  rcases Finset.mem_map.mp hi₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_map.mp hi₂ with ⟨x₂, hx₂, heq⟩
  exact Finset.disjoint_left.mp (hC.disjoint (fun h ↦ hne (τ.injective h)))
    hx₁ (σ.symm.injective heq.symm ▸ hx₂)

lemma reducedWeight_permPartition {N K : ℕ} (γ : Fin N → ℝ)
    (C : Fin K → Finset (Fin N)) (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin K)) (k : Fin K) :
    reducedWeight (γ ∘ σ) (permPartition C σ τ) k = reducedWeight γ C (τ k) := by
  rw [reducedWeight_apply, reducedWeight_apply, permPartition_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ ↦ by simp

private lemma sbsoCVaRReduced_permPartition {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ)
    (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) (f : Z → Fin N → ℝ)
    (α lam : ℝ) (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin K)) (z : Z) :
    sbsoCVaRReduced (γ ∘ σ) (permPartition C σ τ) (fun k ↦ σ.symm (rep (τ k)))
        (fun y i ↦ f y (σ i)) α lam z = sbsoCVaRReduced γ C rep f α lam z := by
  rw [sbsoCVaRReduced_def, sbsoCVaRReduced_def,
    show reducedWeight (γ ∘ σ) (permPartition C σ τ) = (reducedWeight γ C) ∘ τ from
      funext (reducedWeight_permPartition γ C σ τ),
    show (fun y k ↦ f y (σ (σ.symm (rep (τ k))))) = fun y k ↦ f y (rep (τ k)) by ext y k; simp]
  exact sbsoCVaR_comp_equiv τ (reducedWeight γ C) (fun y k ↦ f y (rep k)) α lam z

/-- Permutation-sorted single-decision upper bound on
`|sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z|` for arbitrary non-monotone scenario
costs sorted by permutations `σ : Equiv.Perm (Fin N)` and `τ : Equiv.Perm (Fin K)`. -/
theorem abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost_perm {N K : ℕ} {Z : Type*}
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) {α lam : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) {z : Z}
    (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin K)) {jStar : Fin N} {kStar : Fin K}
    (hmonoXi : Monotone (f z ∘ σ)) (hidxXi : IsVaRIndex (γ ∘ σ) α jStar)
    (hmonoZeta : Monotone (fun k ↦ f z (rep (τ k))))
    (hidxZeta : IsVaRIndex (reducedWeight γ C ∘ τ) α kStar) :
    |sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z| ≤
      pdsrCostBound (γ ∘ σ) (permPartition C σ τ) (fun k ↦ σ.symm (rep (τ k)))
        (fun y i ↦ f y (σ i)) α lam jStar kStar z := by
  have hidxZeta' : IsVaRIndex (reducedWeight (γ ∘ σ) (permPartition C σ τ)) α kStar := by
    convert hidxZeta using 1; exact funext (reducedWeight_permPartition γ C σ τ)
  have hb := abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost (hγ.comp_equiv σ)
    (isScenarioPartition_permPartition hC σ τ) (fun k ↦ σ.symm (rep (τ k)))
    (fun y i ↦ f y (σ i)) hα hlam hmonoXi hidxXi
    (by simpa only [Equiv.apply_symm_apply] using hmonoZeta) hidxZeta'
  rwa [sbsoCVaR_comp_equiv σ γ f α lam z, sbsoCVaRReduced_permPartition] at hb

/-- Unconditional general-ordering optimality gap upper bound when `zStarZeta` and `zStarXi`
induce distinct scenario orderings `(σZeta, τZeta)` and `(σXi, τXi)`. -/
theorem optimalityGap_le_pdsrCost_two_order {N K : ℕ} {Z : Type*}
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) {α lam : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) {Zset : Set Z} {zStarZeta zStarXi : Z}
    (hMinRed : IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta)
    (hXiMem : zStarXi ∈ Zset) (σZeta σXi : Equiv.Perm (Fin N)) (τZeta τXi : Equiv.Perm (Fin K))
    {jZeta jXi : Fin N} {kZeta kXi : Fin K}
    (hmonoZeta1 : Monotone (f zStarZeta ∘ σZeta)) (hidxZeta1 : IsVaRIndex (γ ∘ σZeta) α jZeta)
    (hmonoZeta2 : Monotone (fun k ↦ f zStarZeta (rep (τZeta k))))
    (hidxZeta2 : IsVaRIndex (reducedWeight γ C ∘ τZeta) α kZeta)
    (hmonoXi1 : Monotone (f zStarXi ∘ σXi)) (hidxXi1 : IsVaRIndex (γ ∘ σXi) α jXi)
    (hmonoXi2 : Monotone (fun k ↦ f zStarXi (rep (τXi k))))
    (hidxXi2 : IsVaRIndex (reducedWeight γ C ∘ τXi) α kXi) :
    optimalityGap γ f α lam zStarZeta zStarXi ≤
      pdsrCostBound (γ ∘ σZeta) (permPartition C σZeta τZeta)
          (fun k ↦ σZeta.symm (rep (τZeta k))) (fun y i ↦ f y (σZeta i)) α lam jZeta kZeta
          zStarZeta +
        pdsrCostBound (γ ∘ σXi) (permPartition C σXi τXi)
          (fun k ↦ σXi.symm (rep (τXi k))) (fun y i ↦ f y (σXi i)) α lam jXi kXi zStarXi :=
  (optimalityGap_le_abs_sub_add_abs_sub γ f α lam hMinRed hXiMem).trans (add_le_add
    (abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost_perm hγ hC rep f hα hlam σZeta τZeta
      hmonoZeta1 hidxZeta1 hmonoZeta2 hidxZeta2)
    (abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost_perm hγ hC rep f hα hlam σXi τXi
      hmonoXi1 hidxXi1 hmonoXi2 hidxXi2))

/-- Bridge from `pdsrCostBound` to `h ‖z‖ * pdsrPddBound` under the PDD cost-difference
linearization hypothesis. -/
theorem pdsrCostBound_le_pdd {N K : ℕ} {Z : Type*} [Norm Z]
    {γ : Fin N → ℝ} (hγ : ∀ i : Fin N, 0 ≤ γ i) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) (zStar : Fin N → Z) (h : ℝ → ℝ) {α lam : ℝ}
    (hα : α < 1) (hlam : 0 ≤ lam) (jStar : Fin N) (kStar : Fin K) (z : Z)
    (hLin : ∀ i j : Fin N, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j) :
    pdsrCostBound γ C rep f α lam jStar kStar z ≤
      h ‖z‖ * pdsrPddBound γ C rep (pdd f zStar) α lam jStar kStar := by
  have hr : 0 ≤ lam * (1 - α)⁻¹ := mul_nonneg hlam (inv_nonneg.mpr (sub_pos.mpr hα).le)
  rw [pdsrCostBound_apply, pdsrPddBound_apply, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
    (by linarith [mul_le_mul_of_nonneg_left (hLin jStar (rep kStar)) hlam])
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hLin i (rep k))
    (show 0 ≤ (if k ≤ kStar then (1 : ℝ) else 0) +
      (1 + lam * (1 - α)⁻¹) * (1 - if k ≤ kStar then 1 else 0) by split_ifs <;> linarith)
  have h2 := mul_le_mul_of_nonneg_left (hLin jStar (rep kStar))
    (show 0 ≤ lam * (1 - α)⁻¹ * (1 - if k ≤ kStar then (1 : ℝ) else 0) by
      split_ifs <;> linarith)
  have h3 := mul_le_mul_of_nonneg_left (hLin i jStar)
    (mul_nonneg hr (abs_nonneg ((if k ≤ kStar then (1 : ℝ) else 0) - if i ≤ jStar then 1 else 0)))
  have hrhs : γ i * repairedTailBound lam α (f z) (fun q ↦ f z (rep q)) jStar i kStar k ≤
      γ i * (h ‖z‖ *
        (let g : ℝ := if i ≤ jStar then 1 else 0; let hi : ℝ := if k ≤ kStar then 1 else 0
         (hi + (1 + lam * (1 - α)⁻¹) * (1 - hi)) * pdd f zStar i (rep k) +
           lam * (1 - α)⁻¹ * (1 - hi) * pdd f zStar jStar (rep kStar) +
           lam * (1 - α)⁻¹ * |hi - g| * pdd f zStar i jStar)) :=
    mul_le_mul_of_nonneg_left (by rw [repairedTailBound_apply]; linarith) (hγ i)
  calc γ i * repairedTailBound lam α (f z) (fun q ↦ f z (rep q)) jStar i kStar k ≤ _ := hrhs
    _ = h ‖z‖ * _ := by ring

/-- Conditional single-decision PDD approximation bound. -/
theorem abs_sbsoCVaR_sub_sbsoCVaRReduced_le_pdd {N K : ℕ} {Z : Type*} [Norm Z]
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) (zStar : Fin N → Z) (h : ℝ → ℝ)
    {α lam : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) {z : Z}
    {jStar : Fin N} {kStar : Fin K} (hmonoXi : Monotone (f z)) (hidxXi : IsVaRIndex γ α jStar)
    (hmonoZeta : Monotone (fun k ↦ f z (rep k)))
    (hidxZeta : IsVaRIndex (reducedWeight γ C) α kStar)
    (hLin : ∀ i j : Fin N, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j) :
    |sbsoCVaR γ f α lam z - sbsoCVaRReduced γ C rep f α lam z| ≤
      h ‖z‖ * pdsrPddBound γ C rep (pdd f zStar) α lam jStar kStar :=
  (abs_sbsoCVaR_sub_sbsoCVaRReduced_le_cost hγ hC rep f hα hlam hmonoXi hidxXi hmonoZeta
    hidxZeta).trans (pdsrCostBound_le_pdd hγ.nonneg C rep f zStar h hα.2 hlam jStar kStar z hLin)

/-- Conditional optimality gap upper bound under bounded `Zset`, monotone `h` on `[0, ∞)`, PDD
linearization, scenario optimality, and comonotone sorted orderings. -/
theorem optimalityGap_le_pdsrPdd {N K : ℕ} {Z : Type*} [SeminormedAddGroup Z]
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) (zStar : Fin N → Z) (h : ℝ → ℝ) {M : ℝ}
    {α lam : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam)
    {Zset : Set Z} {zStarZeta zStarXi : Z}
    (hZetaMem : zStarZeta ∈ Zset) (hXiMem : zStarXi ∈ Zset)
    (hMinRed : IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta)
    (hOpt : ∀ i : Fin N, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i))
    (hBdd : ∀ z ∈ Zset, ‖z‖ ≤ M) (hMonoH : MonotoneOn h (Set.Ici 0))
    (hLin : ∀ z ∈ Zset, ∀ i j : Fin N, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j)
    {jStar : Fin N} {kStar : Fin K}
    (hidxXi : IsVaRIndex γ α jStar) (hidxZeta : IsVaRIndex (reducedWeight γ C) α kStar)
    (hmonoZeta1 : Monotone (f zStarZeta)) (hmonoZeta2 : Monotone (fun k ↦ f zStarZeta (rep k)))
    (hmonoXi1 : Monotone (f zStarXi)) (hmonoXi2 : Monotone (fun k ↦ f zStarXi (rep k))) :
    optimalityGap γ f α lam zStarZeta zStarXi ≤
      2 * h M * pdsrPddBound γ C rep (pdd f zStar) α lam jStar kStar := by
  have hB_nn := pdsrPddBound_nonneg hγ.nonneg C rep
    (fun i j ↦ pdd_nonneg (hOpt i).1 (hOpt j).1 (hOpt i).2 (hOpt j).2) hα.2 hlam jStar kStar
  have hMZeta := hMonoH (norm_nonneg zStarZeta)
    ((norm_nonneg zStarZeta).trans (hBdd zStarZeta hZetaMem)) (hBdd zStarZeta hZetaMem)
  have hMXi := hMonoH (norm_nonneg zStarXi)
    ((norm_nonneg zStarXi).trans (hBdd zStarXi hXiMem)) (hBdd zStarXi hXiMem)
  have hb1 := abs_sbsoCVaR_sub_sbsoCVaRReduced_le_pdd hγ hC rep f zStar h hα hlam hmonoZeta1
    hidxXi hmonoZeta2 hidxZeta (hLin zStarZeta hZetaMem)
  have hb2 := abs_sbsoCVaR_sub_sbsoCVaRReduced_le_pdd hγ hC rep f zStar h hα hlam hmonoXi1
    hidxXi hmonoXi2 hidxZeta (hLin zStarXi hXiMem)
  calc optimalityGap γ f α lam zStarZeta zStarXi
      ≤ _ := optimalityGap_le_abs_sub_add_abs_sub γ f α lam hMinRed hXiMem
    _ ≤ h M * _ + h M * _ := add_le_add (hb1.trans (mul_le_mul_of_nonneg_right hMZeta hB_nn))
        (hb2.trans (mul_le_mul_of_nonneg_right hMXi hB_nn))
    _ = 2 * h M * _ := by ring

private lemma pdsrCostBound_perm_le_pdd {N K : ℕ} {Z : Type*} [SeminormedAddGroup Z]
    {γ : Fin N → ℝ} (hγ : ∀ i : Fin N, 0 ≤ γ i) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) (zStar : Fin N → Z) (h : ℝ → ℝ) {M α lam : ℝ}
    (hα : α < 1) (hlam : 0 ≤ lam) (hMonoH : MonotoneOn h (Set.Ici 0)) {Zset : Set Z}
    (hBdd : ∀ z ∈ Zset, ‖z‖ ≤ M) (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin K))
    (j : Fin N) (k : Fin K) {z : Z} (hz : z ∈ Zset)
    (hLin : ∀ i l : Fin N, |f z i - f z l| ≤ h ‖z‖ * pdd f zStar i l)
    (hpdd_nn : ∀ i l : Fin N, 0 ≤ pdd f zStar i l) :
    pdsrCostBound (γ ∘ σ) (permPartition C σ τ) (fun q ↦ σ.symm (rep (τ q)))
        (fun y i ↦ f y (σ i)) α lam j k z ≤
      h M * pdsrPddBound (γ ∘ σ) (permPartition C σ τ) (fun q ↦ σ.symm (rep (τ q)))
        (fun i l ↦ pdd f zStar (σ i) (σ l)) α lam j k := by
  have hB_nn := pdsrPddBound_nonneg (fun i ↦ hγ (σ i)) (permPartition C σ τ)
    (fun q ↦ σ.symm (rep (τ q))) (fun i l ↦ hpdd_nn (σ i) (σ l)) hα hlam j k
  have hp : pdd (fun y s ↦ f y (σ s)) (fun s ↦ zStar (σ s)) =
      fun i l ↦ pdd f zStar (σ i) (σ l) := by ext i l; simp [pdd_apply]
  have hc := pdsrCostBound_le_pdd (fun i ↦ hγ (σ i)) (permPartition C σ τ)
    (fun q ↦ σ.symm (rep (τ q))) (fun y i ↦ f y (σ i)) (fun s ↦ zStar (σ s))
    h hα hlam j k z (fun i l ↦ by rw [hp]; exact hLin (σ i) (σ l))
  rw [hp] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (hMonoH (norm_nonneg z) ((norm_nonneg z).trans (hBdd z hz)) (hBdd z hz)) hB_nn)

/-- General non-comonotone conditional optimality gap upper bound when `zStarZeta` and `zStarXi`
induce distinct scenario orderings `(σZeta, τZeta)` and `(σXi, τXi)`. -/
theorem optimalityGap_le_two_order_pdd {N K : ℕ} {Z : Type*} [SeminormedAddGroup Z]
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    (rep : Fin K → Fin N) (f : Z → Fin N → ℝ) (zStar : Fin N → Z) (h : ℝ → ℝ) {M : ℝ}
    {α lam : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam)
    {Zset : Set Z} {zStarZeta zStarXi : Z}
    (hZetaMem : zStarZeta ∈ Zset) (hXiMem : zStarXi ∈ Zset)
    (hMinRed : IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta)
    (hOpt : ∀ i : Fin N, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i))
    (hBdd : ∀ z ∈ Zset, ‖z‖ ≤ M) (hMonoH : MonotoneOn h (Set.Ici 0))
    (hLin : ∀ z ∈ Zset, ∀ i j : Fin N, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j)
    (σZeta σXi : Equiv.Perm (Fin N)) (τZeta τXi : Equiv.Perm (Fin K))
    {jZeta jXi : Fin N} {kZeta kXi : Fin K}
    (hmonoZeta1 : Monotone (f zStarZeta ∘ σZeta)) (hidxZeta1 : IsVaRIndex (γ ∘ σZeta) α jZeta)
    (hmonoZeta2 : Monotone (fun k ↦ f zStarZeta (rep (τZeta k))))
    (hidxZeta2 : IsVaRIndex (reducedWeight γ C ∘ τZeta) α kZeta)
    (hmonoXi1 : Monotone (f zStarXi ∘ σXi)) (hidxXi1 : IsVaRIndex (γ ∘ σXi) α jXi)
    (hmonoXi2 : Monotone (fun k ↦ f zStarXi (rep (τXi k))))
    (hidxXi2 : IsVaRIndex (reducedWeight γ C ∘ τXi) α kXi) :
    optimalityGap γ f α lam zStarZeta zStarXi ≤
      h M * (pdsrPddBound (γ ∘ σZeta) (permPartition C σZeta τZeta)
          (fun k ↦ σZeta.symm (rep (τZeta k)))
          (fun i j ↦ pdd f zStar (σZeta i) (σZeta j)) α lam jZeta kZeta +
        pdsrPddBound (γ ∘ σXi) (permPartition C σXi τXi)
          (fun k ↦ σXi.symm (rep (τXi k)))
          (fun i j ↦ pdd f zStar (σXi i) (σXi j)) α lam jXi kXi) := by
  have hpdd_nn : ∀ i j : Fin N, 0 ≤ pdd f zStar i j := fun i j ↦
    pdd_nonneg (hOpt i).1 (hOpt j).1 (hOpt i).2 (hOpt j).2
  calc optimalityGap γ f α lam zStarZeta zStarXi
      ≤ _ := optimalityGap_le_pdsrCost_two_order hγ hC rep f hα hlam hMinRed hXiMem
          σZeta σXi τZeta τXi hmonoZeta1 hidxZeta1 hmonoZeta2 hidxZeta2 hmonoXi1 hidxXi1
          hmonoXi2 hidxXi2
    _ ≤ h M * _ + h M * _ := add_le_add
        (pdsrCostBound_perm_le_pdd hγ.nonneg C rep f zStar h hα.2 hlam hMonoH hBdd
          σZeta τZeta jZeta kZeta hZetaMem (hLin zStarZeta hZetaMem) hpdd_nn)
        (pdsrCostBound_perm_le_pdd hγ.nonneg C rep f zStar h hα.2 hlam hMonoH hBdd
          σXi τXi jXi kXi hXiMem (hLin zStarXi hXiMem) hpdd_nn)
    _ = h M * (_ + _) := by ring

/-- Concrete non-degenerate `Fin 4` stochastic quadratic witness on `Zset = Set.Icc (0 : ℝ) 1`
with `K = 2` clusters satisfying all hypotheses of `optimalityGap_le_pdsrPdd`:
`f z i = (z - a_i)^2 + b_i` with `a_i = i / 3` and `b_i = i`, `h(r) = 50 * (r + 1)`, comonotone
scenario ordering on `[0, 1]`, strictly positive off-diagonal PDD (`0 < pdd f zStar i j`),
scenario optimality, and `0 < optimalityGap ≤ 2 * h M * pdsrPddBound`. -/
theorem exists_pdd_bound_fin4_witness :
    let γ : Fin 4 → ℝ := fun _ ↦ 1 / 4; let a : Fin 4 → ℝ := fun i ↦ (i : ℝ) / 3
    let b : Fin 4 → ℝ := fun i ↦ (i : ℝ); let f : ℝ → Fin 4 → ℝ := fun z i ↦ (z - a i) ^ 2 + b i
    let zStar : Fin 4 → ℝ := a; let rep : Fin 2 → Fin 4 := ![0, 2]
    let C : Fin 2 → Finset (Fin 4) := fun k ↦ if k = 0 then {0, 1} else {2, 3}
    let Zset : Set ℝ := Set.Icc 0 1; let h : ℝ → ℝ := fun r ↦ 50 * (r + 1)
    let M : ℝ := 1; let zStarZeta : ℝ := 1 / 2; let zStarXi : ℝ := 2 / 3
    ProbabilityTheory.IsProbDist γ ∧ Optimization.IsScenarioPartition C ∧
      (∀ k : Fin 2, rep k ∈ C k) ∧
      (∀ i : Fin 4, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i)) ∧
      (∀ i j : Fin 4, i ≠ j → 0 < pdd f zStar i j) ∧ (∀ z ∈ Zset, ‖z‖ ≤ M) ∧
      MonotoneOn h (Set.Ici 0) ∧
      (∀ z ∈ Zset, ∀ i j : Fin 4, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j) ∧
      (∀ z ∈ Zset, Monotone (f z) ∧ Monotone (fun k ↦ f z (rep k))) ∧
      IsVaRIndex γ (1 / 2) 1 ∧ IsVaRIndex (reducedWeight γ C) (1 / 2) 0 ∧
      zStarZeta ∈ Zset ∧ zStarXi ∈ Zset ∧
      IsMinOn (sbsoCVaRReduced γ C rep f (1 / 2) 1) Zset zStarZeta ∧
      IsMinOn (sbsoCVaR γ f (1 / 2) 1) Zset zStarXi ∧
      0 < optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi ∧
      optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi ≤
        2 * h M * pdsrPddBound γ C rep (pdd f zStar) (1 / 2) 1 1 0 := by
  intro γ a b f zStar rep C Zset h M zStarZeta zStarXi
  have hle3 : ∀ k : Fin 4, (k : ℝ) ≤ 3 := fun k ↦ by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have ha_mem : ∀ k : Fin 4, 0 ≤ a k ∧ a k ≤ 1 := fun k ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), by dsimp only [a]; linarith [hle3 k]⟩
  have hOpt : ∀ i : Fin 4, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i) := fun i ↦
    ⟨ha_mem i, isMinOn_iff.mpr fun z _ ↦ by dsimp only [f, zStar]; nlinarith [sq_nonneg (z - a i)]⟩
  have hpdd_formula : ∀ i j : Fin 4, pdd f zStar i j = 2 * (a i - a j) ^ 2 := fun i j ↦ by
    rw [pdd_apply]; dsimp only [f, zStar]; ring
  have ha_sq_ge : ∀ i j : Fin 4, i ≠ j → (1 : ℝ) / 9 ≤ (a i - a j) ^ 2 := fun i j hij ↦ by
    have h1 : (1 : ℝ) ≤ ((i : ℝ) - (j : ℝ)) ^ 2 := by
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        nlinarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        nlinarith
    rw [show (a i - a j) ^ 2 = ((i : ℝ) - j) ^ 2 / 9 by dsimp only [a]; ring]; linarith
  have hBdd : ∀ z ∈ Zset, ‖z‖ ≤ M := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  have hMonoH : MonotoneOn h (Set.Ici 0) := fun _ _ _ _ hxy ↦ by dsimp only [h]; linarith
  have hLin : ∀ z ∈ Zset, ∀ i j : Fin 4, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j := by
    intro z hz i j; rw [hpdd_formula]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have h50 : 50 ≤ h ‖z‖ := by dsimp only [h]; linarith [norm_nonneg z]
      have hsq : ∀ k : Fin 4, 0 ≤ (z - a k) ^ 2 ∧ (z - a k) ^ 2 ≤ 1 := fun k ↦
        ⟨sq_nonneg _, by nlinarith [(ha_mem k).1, (ha_mem k).2, hz.1, hz.2]⟩
      have hb : |b i - b j| ≤ 3 := abs_le.mpr
        ⟨by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) i, hle3 j],
         by dsimp only [b]; linarith [hle3 i, Nat.cast_nonneg (α := ℝ) j]⟩
      have hs : |(z - a i) ^ 2 - (z - a j) ^ 2| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hsq i).1, (hsq j).2], by linarith [(hsq i).2, (hsq j).1]⟩
      have htri : |f z i - f z j| ≤ |(z - a i) ^ 2 - (z - a j) ^ 2| + |b i - b j| := by
        simpa only [show f z i - f z j = ((z - a i) ^ 2 - (z - a j) ^ 2) + (b i - b j) by
          dsimp only [f]; ring] using abs_add_le _ _
      nlinarith [ha_sq_ge i j hij]
  have hComono : ∀ z ∈ Zset, Monotone (f z) ∧ Monotone (fun k ↦ f z (rep k)) := fun z hz ↦ by
    have hm1 : Monotone (f z) := fun i j hij ↦ by
      have hdiff : f z j - f z i = ((j : ℝ) - i) * (1 + ((j : ℝ) + i) / 9 - 2 * z / 3) := by
        dsimp only [f, a, b]; ring
      linarith [mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij : (i : ℝ) ≤ j))
        (show 0 ≤ 1 + ((j : ℝ) + i) / 9 - 2 * z / 3 by
          linarith [hz.2, Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])]
    exact ⟨hm1, fun k₁ k₂ hk ↦ hm1 (by
      fin_cases k₁ <;> fin_cases k₂ <;>
        first | exact le_rfl | exact absurd hk (by decide) | decide)⟩
  have hprobZeta := isProbDist_reducedWeight fin4Unif_isProbDist fin4TwoCluster_isScenarioPartition
  have hF_formula :
      ∀ z ∈ Zset, sbsoCVaR γ f (1 / 2) 1 z = 2 * (z - 2 / 3) ^ 2 + 38 / 9 := fun z hz ↦ by
    have hm := (hComono z hz).1
    rw [sbsoCVaR_apply, ← eq_finVaR_of_isVaRIndex fin4Unif_isProbDist ⟨by norm_num, by norm_num⟩
        hm fin4Unif_isVaRIndex, Fin.sum_univ_four, Fin.sum_univ_four,
      max_eq_right (sub_nonpos.mpr (hm (by decide))), sub_self, max_self,
      max_eq_left (sub_nonneg.mpr (hm (by decide))), max_eq_left (sub_nonneg.mpr (hm (by decide)))]
    dsimp only [γ, f, a, b]; norm_num; ring
  have hFred_formula : ∀ z ∈ Zset,
      sbsoCVaRReduced γ C rep f (1 / 2) 1 z = 2 * (z - 1 / 2) ^ 2 + 19 / 6 := fun z hz ↦ by
    rw [sbsoCVaRReduced_apply, ← eq_finVaR_of_isVaRIndex hprobZeta ⟨by norm_num, by norm_num⟩
        (hComono z hz).2 fin4TwoCluster_isVaRIndex, Fin.sum_univ_two, Fin.sum_univ_two,
      fin4TwoCluster_w 0, fin4TwoCluster_w 1, sub_self, max_self,
      max_eq_left (sub_nonneg.mpr ((hComono z hz).2 (by decide)))]
    dsimp only [f, a, b, rep]; norm_num; ring
  have hZetaMem : zStarZeta ∈ Zset := ⟨by norm_num, by norm_num⟩
  have hXiMem : zStarXi ∈ Zset := ⟨by norm_num, by norm_num⟩
  have hMinRed : IsMinOn (sbsoCVaRReduced γ C rep f (1 / 2) 1) Zset zStarZeta :=
    isMinOn_iff.mpr fun z hz ↦ by
      rw [hFred_formula z hz, hFred_formula zStarZeta hZetaMem]
      dsimp only [zStarZeta]; nlinarith [sq_nonneg (z - 1 / 2)]
  have hMinXi : IsMinOn (sbsoCVaR γ f (1 / 2) 1) Zset zStarXi :=
    isMinOn_iff.mpr fun z hz ↦ by
      rw [hF_formula z hz, hF_formula zStarXi hXiMem]
      dsimp only [zStarXi]; nlinarith [sq_nonneg (z - 2 / 3)]
  have hOG_pos : 0 < optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi := by
    rw [optimalityGap_apply, hF_formula zStarZeta hZetaMem, hF_formula zStarXi hXiMem]
    dsimp only [zStarZeta, zStarXi]; norm_num
  exact ⟨fin4Unif_isProbDist, fin4TwoCluster_isScenarioPartition,
    fun k ↦ by fin_cases k <;> simp [rep, C], hOpt,
    fun i j hij ↦ by rw [hpdd_formula]; linarith [ha_sq_ge i j hij], hBdd, hMonoH, hLin,
    hComono, fin4Unif_isVaRIndex, fin4TwoCluster_isVaRIndex, hZetaMem, hXiMem, hMinRed, hMinXi,
    hOG_pos, optimalityGap_le_pdsrPdd fin4Unif_isProbDist fin4TwoCluster_isScenarioPartition rep f
      zStar h ⟨by norm_num, by norm_num⟩ zero_le_one hZetaMem hXiMem hMinRed hOpt hBdd hMonoH hLin
      fin4Unif_isVaRIndex fin4TwoCluster_isVaRIndex (hComono zStarZeta hZetaMem).1
      (hComono zStarZeta hZetaMem).2 (hComono zStarXi hXiMem).1 (hComono zStarXi hXiMem).2⟩

end PDDAndOGBounds

end Papers.arxiv_2510_15251

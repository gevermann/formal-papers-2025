module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2502_16830.BellmanPolicy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row Generation Soundness, Optimality-Gap Bounds, and Monotonicity-Tightened Cuts

Row-generation pricing subproblem slacks, exact stopping soundness, finite-step termination,
intercept-shifted feasible upper bounds, relative stopping-criterion optimality-gap guarantees,
and monotonicity-tightened master and heuristic row-generation bounds from Sections 4.1, 5.1, 7.1,
Appendix B.2, and Appendix B.5 of `arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz, and
Alba V. Olivares-Nadal, *Dynamic Basis Function Generation for Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».minSubproblemSlack`, `maxSubproblemViolation`,
  `isAPFeasible_iff_forall_minSubproblemSlack_nonneg`, `not_mem_of_apSlack_neg`,
  `rowGeneration_steps_le_total_pairs`, `shiftedXi`
- `Papers.«arxiv-2502.16830».apSlack_shiftedXi`, `isAPFeasible_shiftedXi`, `apObj_shiftedXi`,
  `maxSubproblemViolation_nonneg_of_apSlack_le_zero`,
  `exists_isAPFeasible_apObj_eq_add_sum_violation`, `apObj_le_restricted_add_sum_violation`,
  `apObj_shiftedXi_le_one_add_mul_of_stopping_criterion`,
  `apObj_shiftedXi_le_one_add_mul_optimal_of_stopping_criterion`
- `Papers.«arxiv-2502.16830».optValue_zero_cap_le_apObj_of_isTightenedAPFeasible`,
  `isTightenedAPFeasible_shiftedXi`, `not_mem_of_monoSlack_neg`,
  `heuristicRowGeneration_steps_le_total`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 4.1 (`\label{sec:rowgen}`, lines 564–578, `\eqref{subproblem_t_primal}`,
  `\eqref{subproblem_Tau_primal}`), Section 7.1 (`\label{sec:setup}`, lines 860–866), and
  Appendix B.2 (Algorithm 1, `\label{row_generation}`, lines 1317–1336): `minSubproblemSlack`,
  `maxSubproblemViolation`, `isAPFeasible_iff_forall_minSubproblemSlack_nonneg`,
  `not_mem_of_apSlack_neg`, `rowGeneration_steps_le_total_pairs`, `shiftedXi`,
  `isAPFeasible_shiftedXi`, `apObj_le_restricted_add_sum_violation`,
  `apObj_shiftedXi_le_one_add_mul_of_stopping_criterion`,
  `apObj_shiftedXi_le_one_add_mul_optimal_of_stopping_criterion`.
- Section 5.1 (`\label{sec:heuristics}`, lines 705–716, `\eqref{constraint_extra}`) and
  Appendix B.5 (Algorithm 4, `\label{heuristic_row}`, lines 1376–1403):
  `optValue_zero_cap_le_apObj_of_isTightenedAPFeasible`, `isTightenedAPFeasible_shiftedXi`,
  `not_mem_of_monoSlack_neg`, `heuristicRowGeneration_steps_le_total`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

/-! ### 1. Row Generation Pricing Slacks, Soundness, and Finite Termination -/

section RowGenerationDefs

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-- Globally minimal objective value of the period-`t` row-generation pricing subproblem minimizing
`apSlack` over `N.feasiblePairs t`. -/
noncomputable def minSubproblemSlack [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) : ℝ :=
  (N.feasiblePairs t).inf' (N.feasiblePairs_nonempty t) fun p ↦ apSlack N ψ φ ξ V β t p.1 p.2

lemma minSubproblemSlack_def [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) :
    minSubproblemSlack N ψ φ ξ V β t =
      (N.feasiblePairs t).inf' (N.feasiblePairs_nonempty t) fun p ↦
        apSlack N ψ φ ξ V β t p.1 p.2 := by rfl

lemma minSubproblemSlack_le [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {t : Fin τ} {p : (ιRes → ℕ) × (ιProd → ℕ)} (hp : p ∈ N.feasiblePairs t) :
    minSubproblemSlack N ψ φ ξ V β t ≤ apSlack N ψ φ ξ V β t p.1 p.2 := by
  rw [minSubproblemSlack_def]
  exact Finset.inf'_le (fun q ↦ apSlack N ψ φ ξ V β t q.1 q.2) hp

/-- Maximum constraint violation at period `t`, defined as minus `minSubproblemSlack`. -/
noncomputable def maxSubproblemViolation [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) : ℝ :=
  -minSubproblemSlack N ψ φ ξ V β t

lemma maxSubproblemViolation_def [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) :
    maxSubproblemViolation N ψ φ ξ V β t = -minSubproblemSlack N ψ φ ξ V β t := by rfl

/-- Exact stopping soundness of row generation: `(ξ, V, β)` is feasible for the full Approximate
Program if and only if `minSubproblemSlack` is non-negative at every period `t`. -/
theorem isAPFeasible_iff_forall_minSubproblemSlack_nonneg [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    IsAPFeasible N ψ φ ξ V β ↔ ∀ t : Fin τ, 0 ≤ minSubproblemSlack N ψ φ ξ V β t := by
  rw [isAPFeasible_iff]
  refine forall_congr' fun t ↦ ?_
  rw [minSubproblemSlack_def, Finset.le_inf'_iff]

/-- Every state-action pair `p` with strictly negative `apSlack` under a `B`-restricted master
solution is genuinely absent from the current constraint set `B t`. -/
theorem not_mem_of_apSlack_neg [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    (hfeas : IsRestrictedAPFeasible N B ψ φ ξ V β)
    {t : Fin τ} {p : (ιRes → ℕ) × (ιProd → ℕ)} (hneg : apSlack N ψ φ ξ V β t p.1 p.2 < 0) :
    p ∉ B t := fun hp ↦ by linarith [isRestrictedAPFeasible_iff.mp hfeas t p hp]

/-- Finite termination bound for row generation: any monotone sequence of constraint subsets
`B s t ⊆ N.feasiblePairs t` that strictly adds at least one new pair at each step `s < M` takes at
most `∑ t, |feasiblePairs t| - ∑ t, |B 0 t|` iterations. -/
theorem rowGeneration_steps_le_total_pairs [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (B : ℕ → Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (hmono : ∀ (s : ℕ) (t : Fin τ), B s t ⊆ B (s + 1) t)
    (hsub : ∀ (s : ℕ) (t : Fin τ), B s t ⊆ N.feasiblePairs t) {M : ℕ}
    (hstep : ∀ s < M, ∃ (t : Fin τ) (p : (ιRes → ℕ) × (ιProd → ℕ)),
      p ∉ B s t ∧ p ∈ B (s + 1) t) :
    M ≤ (∑ t : Fin τ, (N.feasiblePairs t).card) - ∑ t : Fin τ, (B 0 t).card := by
  have hgrow : (∑ t : Fin τ, (B 0 t).card) + M ≤ ∑ t : Fin τ, (B M t).card := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hm := ih fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs)
      obtain ⟨t₀, p, hp_not, hp_in⟩ := hstep m (Nat.lt_succ_self m)
      have hlt : ∑ t : Fin τ, (B m t).card < ∑ t : Fin τ, (B (m + 1) t).card :=
        Finset.sum_lt_sum (fun t _ ↦ Finset.card_le_card (hmono m t))
          ⟨t₀, Finset.mem_univ t₀, Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset (hmono m t₀)).mpr ⟨p, hp_in, hp_not⟩)⟩
      omega
  have hcap : ∑ t : Fin τ, (B M t).card ≤ ∑ t : Fin τ, (N.feasiblePairs t).card :=
    Finset.sum_le_sum fun t _ ↦ Finset.card_le_card (hsub M t)
  omega

/-- Intercept vector shifting `ξ t` upward by the cumulative non-negative subproblem violations
`∑_{s ≥ t} max 0 (maxSubproblemViolation N ψ φ ξ V β s)`. -/
noncomputable def shiftedXi [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) : ℝ :=
  ξ t + ∑ s ∈ Finset.univ.filter (fun s : Fin τ ↦ t.val ≤ s.val),
    max 0 (maxSubproblemViolation N ψ φ ξ V β s)

lemma shiftedXi_def [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) :
    shiftedXi N ψ φ ξ V β t =
      ξ t + ∑ s ∈ Finset.univ.filter (fun s : Fin τ ↦ t.val ≤ s.val),
        max 0 (maxSubproblemViolation N ψ φ ξ V β s) := by rfl

end RowGenerationDefs

/-! ### 2. Intercept-Shifted Upper Bounds and Stopping-Criterion Optimality Gap -/

section GapBound

variable {ιRes ιProd : Type*} {τ K : ℕ} [Fintype ιRes] [Fintype ιProd]

/-- Shifting `ξ` to `shiftedXi` increases `apSlack` at period `t` by
`max 0 (maxSubproblemViolation N ψ φ ξ V β t)` for every state-action pair `(x, u)`. -/
theorem apSlack_shiftedXi (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (u : ιProd → ℕ) :
    apSlack N ψ φ (shiftedXi N ψ φ ξ V β) V β t x u =
      apSlack N ψ φ ξ V β t x u + max 0 (maxSubproblemViolation N ψ φ ξ V β t) := by
  let δ : Fin τ → ℝ := fun s ↦ max 0 (maxSubproblemViolation N ψ φ ξ V β s)
  let tailSum : Fin τ → ℝ := fun r ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin τ ↦ r.val ≤ s.val), δ s
  have hval : ∀ (r : Fin τ) (y : ιRes → ℕ),
      discreteApproxValue ψ φ (shiftedXi N ψ φ ξ V β) V β r y =
        discreteApproxValue ψ φ ξ V β r y + tailSum r := fun r y ↦ by
    rw [discreteApproxValue_apply, discreteApproxValue_apply, shiftedXi_def]; ring
  rw [apSlack_def, apSlack_def, hval t x]
  by_cases h : t.val + 1 < τ
  · have hbell : N.bellmanRHS (discreteApproxValue ψ φ (shiftedXi N ψ φ ξ V β) V β) t x u =
        N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x u + tailSum ⟨t.val + 1, h⟩ := by
      rw [N.bellmanRHS_of_lt _ h x u, N.bellmanRHS_of_lt _ h x u, hval ⟨t.val + 1, h⟩ x]
      have hsum : ∑ j, N.arrivalProb t j * (N.fare j * (u j : ℝ) +
            discreteApproxValue ψ φ (shiftedXi N ψ φ ξ V β) V β ⟨t.val + 1, h⟩
              (N.postSaleState x j u)) =
          (∑ j, N.arrivalProb t j * (N.fare j * (u j : ℝ) +
              discreteApproxValue ψ φ ξ V β ⟨t.val + 1, h⟩ (N.postSaleState x j u))) +
            (∑ j, N.arrivalProb t j) * tailSum ⟨t.val + 1, h⟩ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hval ⟨t.val + 1, h⟩ (N.postSaleState x j u)]; ring
      rw [hsum]
      have hprob := congrArg (· * tailSum ⟨t.val + 1, h⟩) (N.sum_arrivalProb_add_noArrivalProb t)
      rw [add_mul, one_mul] at hprob
      linarith
    have hfilter : Finset.univ.filter (fun s : Fin τ ↦ t.val ≤ s.val) =
        insert t (Finset.univ.filter fun s : Fin τ ↦ t.val + 1 ≤ s.val) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have ht_not : t ∉ Finset.univ.filter fun s : Fin τ ↦ t.val + 1 ≤ s.val := by simp
    have htail : tailSum t = δ t + tailSum ⟨t.val + 1, h⟩ := by
      dsimp only [tailSum]; rw [hfilter, Finset.sum_insert ht_not]
    rw [hbell, htail]; ring
  · rw [N.bellmanRHS_of_not_lt _ h x u, N.bellmanRHS_of_not_lt _ h x u]
    have hfilter : Finset.univ.filter (fun s : Fin τ ↦ t.val ≤ s.val) = {t} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have := s.isLt; have := t.isLt; omega
    have htail : tailSum t = δ t := by dsimp only [tailSum]; rw [hfilter, Finset.sum_singleton]
    rw [htail]; ring

/-- Replacing `ξ` with `shiftedXi N ψ φ ξ V β` yields a feasible solution for the full Approximate
Program. -/
theorem isAPFeasible_shiftedXi (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    IsAPFeasible N ψ φ (shiftedXi N ψ φ ξ V β) V β := by
  rw [isAPFeasible_iff]
  intro t p hp
  rw [apSlack_shiftedXi, maxSubproblemViolation_def]
  have hle := minSubproblemSlack_le N ψ φ ξ V β hp
  have hmax : -minSubproblemSlack N ψ φ ξ V β t ≤ max 0 (-minSubproblemSlack N ψ φ ξ V β t) :=
    le_max_right _ _
  linarith

/-- Objective value of `shiftedXi` in the Approximate Program. -/
theorem apObj_shiftedXi [NeZero τ] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    apObj N ψ φ (shiftedXi N ψ φ ξ V β) V β =
      apObj N ψ φ ξ V β + ∑ t : Fin τ, max 0 (maxSubproblemViolation N ψ φ ξ V β t) := by
  rw [apObj_apply, apObj_apply, shiftedXi_def]
  have hfilter : Finset.univ.filter (fun s : Fin τ ↦ (0 : Fin τ).val ≤ s.val) = Finset.univ := by
    ext s; simp
  rw [hfilter]; ring

/-- Whenever some feasible pair `p ∈ N.feasiblePairs t` has non-positive slack, the period-`t`
violation `maxSubproblemViolation` is non-negative. -/
theorem maxSubproblemViolation_nonneg_of_apSlack_le_zero {N : NRMNetwork ιRes ιProd τ}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    {t : Fin τ} {p : (ιRes → ℕ) × (ιProd → ℕ)} (hp : p ∈ N.feasiblePairs t)
    (hslack : apSlack N ψ φ ξ V β t p.1 p.2 ≤ 0) :
    0 ≤ maxSubproblemViolation N ψ φ ξ V β t := by
  rw [maxSubproblemViolation_def]; linarith [minSubproblemSlack_le N ψ φ ξ V β hp]

/-- When `maxSubproblemViolation` is non-negative at every period `t`, `shiftedXi` gives a full
Approximate Program feasible solution with objective `apObj + ∑_t maxSubproblemViolation`. -/
theorem exists_isAPFeasible_apObj_eq_add_sum_violation [NeZero τ] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (hnonneg : ∀ t : Fin τ, 0 ≤ maxSubproblemViolation N ψ φ ξ V β t) :
    ∃ ξFull : Fin τ → ℝ, IsAPFeasible N ψ φ ξFull V β ∧ apObj N ψ φ ξFull V β =
      apObj N ψ φ ξ V β + ∑ t : Fin τ, maxSubproblemViolation N ψ φ ξ V β t := by
  refine ⟨shiftedXi N ψ φ ξ V β, isAPFeasible_shiftedXi N ψ φ ξ V β, ?_⟩
  rw [apObj_shiftedXi]
  exact congrArg (apObj N ψ φ ξ V β + ·) (Finset.sum_congr rfl fun t _ ↦ max_eq_right (hnonneg t))

/-- Upper bound on the optimal value `apObj N ψ φ ξOpt VOpt β` of the linearized Approximate
Program from any master iterate `(ξ, V)` with non-negative violations. -/
theorem apObj_le_restricted_add_sum_violation [NeZero τ] {N : NRMNetwork ιRes ιProd τ}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {β : Fin K → ιRes → ℝ} {ξOpt ξ : Fin τ → ℝ} {VOpt V : Fin τ → Fin K → ℝ}
    (hopt : IsLinearizedAPOptimal N ψ φ β ξOpt VOpt)
    (hnonneg : ∀ t : Fin τ, 0 ≤ maxSubproblemViolation N ψ φ ξ V β t) :
    apObj N ψ φ ξOpt VOpt β ≤
      apObj N ψ φ ξ V β + ∑ t : Fin τ, maxSubproblemViolation N ψ φ ξ V β t := by
  obtain ⟨ξFull, hfeas, hobj⟩ :=
    exists_isAPFeasible_apObj_eq_add_sum_violation N ψ φ ξ V β hnonneg
  rw [← hobj]
  exact (isLinearizedAPOptimal_iff.mp hopt).2 ξFull V hfeas

/-- Under the relative gap stopping criterion `∑_t maxSubproblemViolation ≤ Ωgap * apObj` and
non-negative violations, the shifted upper bound is at most `(1 + Ωgap) * apObj`. -/
theorem apObj_shiftedXi_le_one_add_mul_of_stopping_criterion [NeZero τ]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ}
    {β : Fin K → ιRes → ℝ} (hnonneg : ∀ t : Fin τ, 0 ≤ maxSubproblemViolation N ψ φ ξ V β t)
    {Ωgap : ℝ} (hstop : ∑ t : Fin τ, maxSubproblemViolation N ψ φ ξ V β t ≤
      Ωgap * apObj N ψ φ ξ V β) :
    apObj N ψ φ (shiftedXi N ψ φ ξ V β) V β ≤ (1 + Ωgap) * apObj N ψ φ ξ V β := by
  rw [apObj_shiftedXi]
  have hsum : ∑ t : Fin τ, max 0 (maxSubproblemViolation N ψ φ ξ V β t) =
      ∑ t : Fin τ, maxSubproblemViolation N ψ φ ξ V β t :=
    Finset.sum_congr rfl fun t _ ↦ max_eq_right (hnonneg t)
  rw [hsum]; linarith

/-- Whenever the restricted master objective is at most the full linearized optimal value,
`0 ≤ Ωgap`, and the stopping criterion holds, the shifted upper bound exceeds the true optimal
value by at most a factor `1 + Ωgap`. -/
theorem apObj_shiftedXi_le_one_add_mul_optimal_of_stopping_criterion [NeZero τ]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ ξOpt : Fin τ → ℝ} {V VOpt : Fin τ → Fin K → ℝ}
    {β : Fin K → ιRes → ℝ} (hnonneg : ∀ t : Fin τ, 0 ≤ maxSubproblemViolation N ψ φ ξ V β t)
    (hrel : apObj N ψ φ ξ V β ≤ apObj N ψ φ ξOpt VOpt β) {Ωgap : ℝ} (hΩ : 0 ≤ Ωgap)
    (hstop : ∑ t : Fin τ, maxSubproblemViolation N ψ φ ξ V β t ≤ Ωgap * apObj N ψ φ ξ V β) :
    apObj N ψ φ (shiftedXi N ψ φ ξ V β) V β ≤ (1 + Ωgap) * apObj N ψ φ ξOpt VOpt β :=
  (apObj_shiftedXi_le_one_add_mul_of_stopping_criterion hnonneg hstop).trans
    (mul_le_mul_of_nonneg_left hrel (by linarith))

end GapBound

/-! ### 3. Monotonicity-Tightened Master Bounds and Heuristic Row-Generation Termination -/

section TightenedAndHeuristicRowGeneration

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-- Under valid arrival probabilities, every feasible solution to the monotonicity-tightened full
Approximate Program yields an objective `apObj` that upper-bounds `N.optValue 0 N.cap`. -/
theorem optValue_zero_cap_le_apObj_of_isTightenedAPFeasible [NeZero τ]
    [Fintype ιRes] [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ} (hp : N.IsValidArrivalProb)
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {W : Fin τ → ιRes → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ}
    {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    (hfeas : IsTightenedAPFeasible N N.feasiblePairs Bmu ψ W φ ξ V β) :
    N.optValue 0 N.cap ≤ apObj N ψ φ ξ V β := by
  refine optValue_zero_cap_le_apObj_of_isAPFeasible hp ?_
  rw [isAPFeasible_def]
  exact (isTightenedAPFeasible_iff.mp hfeas).1

/-- Shifting `ξ` to `shiftedXi` preserves active monotonicity constraints `Bmu` while restoring
full `N.feasiblePairs` feasibility, yielding a feasible solution to the monotonicity-tightened
Approximate Program. -/
theorem isTightenedAPFeasible_shiftedXi [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (W : Fin τ → ιRes → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (hmono : ∀ t : Fin τ, ∀ q ∈ Bmu t, 0 ≤ monoSlack W φ V β t q.1 (realVec q.2)) :
    IsTightenedAPFeasible N N.feasiblePairs Bmu ψ W φ (shiftedXi N ψ φ ξ V β) V β := by
  rw [isTightenedAPFeasible_iff, ← isAPFeasible_def]
  exact ⟨isAPFeasible_shiftedXi N ψ φ ξ V β, hmono⟩

/-- Every resource-state pair `q` with strictly negative `monoSlack` under a monotonicity-tightened
master solution is genuinely absent from the active monotonicity constraint set `Bmu t`. -/
theorem not_mem_of_monoSlack_neg [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {W : Fin τ → ιRes → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    (hfeas : IsTightenedAPFeasible N B Bmu ψ W φ ξ V β)
    {t : Fin τ} {q : ιRes × (ιRes → ℕ)}
    (hneg : monoSlack W φ V β t q.1 (realVec q.2) < 0) :
    q ∉ Bmu t :=
  fun hq ↦ by linarith [(isTightenedAPFeasible_iff.mp hfeas).2 t q hq]

/-- Finite termination bound for heuristic row generation with monotonicity cuts: any monotone
sequences of row subsets `B s t ⊆ N.feasiblePairs t` and monotonicity subsets
`Bmu s t ⊆ Finset.univ ×ˢ N.stateGrid` that strictly add either a new row in `B` or a new
monotonicity cut in `Bmu` at each step `s < M` terminate within the total number of remaining
candidate constraints. -/
theorem heuristicRowGeneration_steps_le_total [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : ℕ → Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : ℕ → Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (hmonoB : ∀ (s : ℕ) (t : Fin τ), B s t ⊆ B (s + 1) t)
    (hmonoBmu : ∀ (s : ℕ) (t : Fin τ), Bmu s t ⊆ Bmu (s + 1) t)
    (hsubB : ∀ (s : ℕ) (t : Fin τ), B s t ⊆ N.feasiblePairs t)
    (hsubBmu : ∀ (s : ℕ) (t : Fin τ), Bmu s t ⊆ Finset.univ ×ˢ N.stateGrid) {M : ℕ}
    (hstep : ∀ s < M,
      (∃ (t : Fin τ) (p : (ιRes → ℕ) × (ιProd → ℕ)), p ∉ B s t ∧ p ∈ B (s + 1) t) ∨
        ∃ (t : Fin τ) (q : ιRes × (ιRes → ℕ)), q ∉ Bmu s t ∧ q ∈ Bmu (s + 1) t) :
    M ≤ ((∑ t : Fin τ, (N.feasiblePairs t).card) +
        τ * (Fintype.card ιRes * N.stateGrid.card)) -
      ((∑ t : Fin τ, (B 0 t).card) + ∑ t : Fin τ, (Bmu 0 t).card) := by
  have hgrow : ((∑ t : Fin τ, (B 0 t).card) + ∑ t : Fin τ, (Bmu 0 t).card) + M ≤
      (∑ t : Fin τ, (B M t).card) + ∑ t : Fin τ, (Bmu M t).card := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hm := ih fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs)
      have hleB : ∑ t : Fin τ, (B m t).card ≤ ∑ t : Fin τ, (B (m + 1) t).card :=
        Finset.sum_le_sum fun t _ ↦ Finset.card_le_card (hmonoB m t)
      have hleBmu : ∑ t : Fin τ, (Bmu m t).card ≤ ∑ t : Fin τ, (Bmu (m + 1) t).card :=
        Finset.sum_le_sum fun t _ ↦ Finset.card_le_card (hmonoBmu m t)
      rcases hstep m (Nat.lt_succ_self m) with ⟨t₀, p, hp_not, hp_in⟩ | ⟨t₀, q, hq_not, hq_in⟩
      · have hlt : ∑ t : Fin τ, (B m t).card < ∑ t : Fin τ, (B (m + 1) t).card :=
          Finset.sum_lt_sum (fun t _ ↦ Finset.card_le_card (hmonoB m t))
            ⟨t₀, Finset.mem_univ t₀, Finset.card_lt_card
              ((Finset.ssubset_iff_of_subset (hmonoB m t₀)).mpr ⟨p, hp_in, hp_not⟩)⟩
        omega
      · have hlt : ∑ t : Fin τ, (Bmu m t).card < ∑ t : Fin τ, (Bmu (m + 1) t).card :=
          Finset.sum_lt_sum (fun t _ ↦ Finset.card_le_card (hmonoBmu m t))
            ⟨t₀, Finset.mem_univ t₀, Finset.card_lt_card
              ((Finset.ssubset_iff_of_subset (hmonoBmu m t₀)).mpr ⟨q, hq_in, hq_not⟩)⟩
        omega
  have hcapB : ∑ t : Fin τ, (B M t).card ≤ ∑ t : Fin τ, (N.feasiblePairs t).card :=
    Finset.sum_le_sum fun t _ ↦ Finset.card_le_card (hsubB M t)
  have hcapBmu : ∑ t : Fin τ, (Bmu M t).card ≤ τ * (Fintype.card ιRes * N.stateGrid.card) := by
    calc ∑ t : Fin τ, (Bmu M t).card
        ≤ ∑ _t : Fin τ, ((Finset.univ : Finset ιRes) ×ˢ N.stateGrid).card :=
          Finset.sum_le_sum fun t _ ↦ Finset.card_le_card (hsubBmu M t)
      _ = τ * (Fintype.card ιRes * N.stateGrid.card) := by
          simp [Finset.card_product]
  omega

end TightenedAndHeuristicRowGeneration

end Papers.arxiv_2502_16830

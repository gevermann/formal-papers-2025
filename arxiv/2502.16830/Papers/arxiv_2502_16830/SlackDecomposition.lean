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

public import «Papers».arxiv_2502_16830.FlowBalance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellman Slack Decomposition and Tightened Dual Weak Duality

Bellman constraint-slack decomposition into intercept-fare, baseline, and flow-imbalance components,
exact duality-gap identities over arbitrary row subsets and full feasible state-action sets, and
slack decomposition and weak duality for the monotonicity-tightened approximate master program and
its adjusted-flow-balance dual from Appendix A.2 and Appendix B.1 of `arXiv:2502.16830v1` (Daniel
Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic Basis Function Generation for
Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».posDualSupport`, `sum_posDualSupport_mul`
- `Papers.«arxiv-2502.16830».xiDecomp`, `psiDecomp`, `phiDecomp`, `xiDecomp_add_psiDecomp_eq`
- `Papers.«arxiv-2502.16830».restrictedFlowImbalance_congr`, `flowImbalance_congr`,
  `restrictedFlowImbalance_zero_eq_zero_of_isRestrictedDualMassConserved`,
  `flowImbalance_zero_eq_zero_of_isDualMassConserved`, `phiDecomp_eq_of_isDualMassConserved`
- `Papers.«arxiv-2502.16830».apSlack_expand`, `sum_restricted_mul_apSlack_general`,
  `sum_mul_apSlack_general`, `sum_restricted_mul_apSlack_eq_duality_gap`,
  `sum_mul_apSlack_eq_duality_gap`, `bellman_slack_decomposition`
- `Papers.«arxiv-2502.16830».sum_mul_tightened_slack_eq_duality_gap`,
  `tightenedDualObj_add_psi_le_apObj`, `restrictedDualObj_add_psi_le_apObj_of_zero_slope`,
  `restrictedDualObj_add_psi_le_apObj`, `apObj_eq_psi_add_tightenedDualObj_iff`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Appendix A.2 (`\label{lemma:decomposition}`, `\eqref{eq:decomposition}`, lines 1065–1120):
  `posDualSupport`, `sum_posDualSupport_mul`, `xiDecomp`, `psiDecomp`, `phiDecomp`,
  `flowImbalance_zero_eq_zero_of_isDualMassConserved`, `phiDecomp_eq_of_isDualMassConserved`,
  `sum_restricted_mul_apSlack_general`, `sum_mul_apSlack_general`,
  `sum_mul_apSlack_eq_duality_gap`, `bellman_slack_decomposition`.
- Appendix B.1 (`\eqref{Dmu}`, `\eqref{constraint_beta_mu}`, lines 1274–1309):
  `sum_mul_tightened_slack_eq_duality_gap`, `tightenedDualObj_add_psi_le_apObj`,
  `restrictedDualObj_add_psi_le_apObj_of_zero_slope`, `apObj_eq_psi_add_tightenedDualObj_iff`.
  Note: `sum_mul_apSlack_general` records the exact identity without dual mass conservation,
  `bellman_slack_decomposition` formalizes Supporting Lemma 1 on `discreteApproxValue` under
  `IsDualMassConserved`, and `sum_mul_tightened_slack_eq_duality_gap` /
  `tightenedDualObj_add_psi_le_apObj` include the `W_{t,i} \mu_{t,i,x}` slope term; see
  `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

section BellmanDecomposition

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-! ### 1. Positive Dual Support and Bellman Decomposition Components -/

/-- Positive-weight support `{p ∈ N.feasiblePairs t | 0 < lam t p}` of dual multipliers at period
`t`. -/
noncomputable def posDualSupport [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (t : Fin τ) :
    Finset ((ιRes → ℕ) × (ιProd → ℕ)) := by
  classical
  exact (N.feasiblePairs t).filter fun p ↦ 0 < lam t p

@[simp, grind =]
lemma mem_posDualSupport_iff [Fintype ιRes] [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} {t : Fin τ}
    {p : (ιRes → ℕ) × (ιProd → ℕ)} :
    p ∈ posDualSupport N lam t ↔ p ∈ N.feasiblePairs t ∧ 0 < lam t p := by
  classical
  simp [posDualSupport]

/-- Summing a `lam t p`-weighted quantity over `posDualSupport N lam t` agrees with summing over
`N.feasiblePairs t` whenever `lam t` is nonnegative on `N.feasiblePairs t`. -/
theorem sum_posDualSupport_mul [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} {t : Fin τ}
    (hlam : ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p)
    (f : (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    ∑ p ∈ posDualSupport N lam t, lam t p * f p =
      ∑ p ∈ N.feasiblePairs t, lam t p * f p := by
  refine Finset.sum_subset (fun p hp ↦ (mem_posDualSupport_iff.mp hp).1) fun p hp hnot ↦ ?_
  rw [mem_posDualSupport_iff, not_and] at hnot
  simp [le_antisymm (not_lt.mp (hnot hp)) (hlam p hp)]

/-- Scalar intercept-and-fare component of the Bellman slack decomposition over positive dual
support. -/
noncomputable def xiDecomp [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ξ : Fin τ → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : ℝ :=
  -(∑ t : Fin τ, ∑ p ∈ posDualSupport N lam t,
      lam t p * ∑ j : ιProd, N.arrivalProb t j * N.fare j * (p.2 j : ℝ)) + ξ 0

lemma xiDecomp_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ξ : Fin τ → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    xiDecomp N ξ lam =
      -(∑ t : Fin τ, ∑ p ∈ posDualSupport N lam t,
          lam t p * ∑ j : ιProd, N.arrivalProb t j * N.fare j * (p.2 j : ℝ)) + ξ 0 := by rfl

/-- Baseline-approximation component of the Bellman slack decomposition over positive dual
support. -/
noncomputable def psiDecomp [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : ℝ :=
  ∑ t : Fin τ, ∑ p ∈ posDualSupport N lam t, lam t p *
    (ψ t (realVec p.1) -
      if h : t.val + 1 < τ then
        (∑ j : ιProd, N.arrivalProb t j *
          ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState p.1 j p.2))) +
          N.noArrivalProb t * ψ ⟨t.val + 1, h⟩ (realVec p.1)
      else 0)

lemma psiDecomp_def [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    psiDecomp N ψ lam =
      ∑ t : Fin τ, ∑ p ∈ posDualSupport N lam t, lam t p *
        (ψ t (realVec p.1) -
          if h : t.val + 1 < τ then
            (∑ j : ιProd, N.arrivalProb t j *
              ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState p.1 j p.2))) +
              N.noArrivalProb t * ψ ⟨t.val + 1, h⟩ (realVec p.1)
          else 0) := by rfl

/-- Basis-function flow-imbalance component of the Bellman slack decomposition summing flow
imbalances over periods `t` with `0 < t.val`. -/
noncomputable def phiDecomp [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : ℝ :=
  -(∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k)) -
    ∑ t ∈ Finset.univ.filter (fun t : Fin τ ↦ 0 < t.val),
      ∑ k : Fin K, V t k * flowImbalance N φ lam t (β k)

lemma phiDecomp_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    phiDecomp N φ V β lam =
      -(∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k)) -
        ∑ t ∈ Finset.univ.filter (fun t : Fin τ ↦ 0 < t.val),
          ∑ k : Fin K, V t k * flowImbalance N φ lam t (β k) := by rfl

/-- Restricted flow imbalance depends on dual weights `lam` only through their values on `B`. -/
theorem restrictedFlowImbalance_congr [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {lam₁ lam₂ : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (heq : ∀ s : Fin τ, ∀ p ∈ B s, lam₁ s p = lam₂ s p)
    (t : Fin τ) (β₀ : ιRes → ℝ) :
    restrictedFlowImbalance N B φ lam₁ t β₀ = restrictedFlowImbalance N B φ lam₂ t β₀ := by
  rw [restrictedFlowImbalance_def, restrictedFlowImbalance_def]
  split_ifs with ht
  · congr 1
    · exact Finset.sum_congr rfl fun p hp ↦ by rw [heq t p hp]
    · exact Finset.sum_congr rfl fun p hp ↦ by rw [heq ⟨t.val - 1, by omega⟩ p hp]
  · congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by rw [heq t p hp]

/-- Full flow imbalance depends on dual weights `lam` only through their values on
`N.feasiblePairs`. -/
theorem flowImbalance_congr [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {lam₁ lam₂ : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (heq : ∀ s : Fin τ, ∀ p ∈ N.feasiblePairs s, lam₁ s p = lam₂ s p)
    (t : Fin τ) (β₀ : ιRes → ℝ) :
    flowImbalance N φ lam₁ t β₀ = flowImbalance N φ lam₂ t β₀ := by
  rw [flowImbalance_def, flowImbalance_def]
  exact restrictedFlowImbalance_congr N N.feasiblePairs φ heq t β₀

/-- Under restricted dual mass conservation on a row family `B` whose initial-period pairs all have
state `N.cap`, initial-period (`t = 0`) restricted flow imbalance vanishes for every `β`. -/
theorem restrictedFlowImbalance_zero_eq_zero_of_isRestrictedDualMassConserved
    [NeZero τ] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hB0 : ∀ p ∈ B 0, p.1 = N.cap) (hmass : IsRestrictedDualMassConserved B lam)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : ιRes → ℝ) :
    restrictedFlowImbalance N B φ lam 0 β = 0 := by
  rw [restrictedFlowImbalance_def]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]
  have hsum : ∑ p ∈ B 0, φ (realVec p.1) β * lam 0 p =
      φ (realVec N.cap) β * ∑ p ∈ B 0, lam 0 p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hB0 p hp]
  rw [hsum, hmass.sum_eq_one 0, mul_one, sub_self]

/-- Under dual mass conservation, initial-period (`t = 0`) flow imbalance vanishes identically for
every basis parameter `β` because `N.stateSpace 0 = {N.cap}`. -/
theorem flowImbalance_zero_eq_zero_of_isDualMassConserved
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hmass : IsDualMassConserved N lam) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : ιRes → ℝ) :
    flowImbalance N φ lam 0 β = 0 := by
  rw [isDualMassConserved_def] at hmass
  rw [flowImbalance_def]
  refine restrictedFlowImbalance_zero_eq_zero_of_isRestrictedDualMassConserved N ?_ hmass φ β
  intro p hp
  simpa using (N.mem_feasiblePairs_iff.mp hp).1

/-- Under dual mass conservation, `phiDecomp` equals the unrestricted sum over all `t : Fin τ`
since `flowImbalance N φ lam 0 (β k) = 0`. -/
theorem phiDecomp_eq_of_isDualMassConserved [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hmass : IsDualMassConserved N lam) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    phiDecomp N φ V β lam =
      -(∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k)) -
        ∑ t : Fin τ, ∑ k : Fin K, V t k * flowImbalance N φ lam t (β k) := by
  rw [phiDecomp_def]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
  have ht0 : t = 0 := Fin.ext hnot
  subst ht0
  simp [flowImbalance_zero_eq_zero_of_isDualMassConserved hmass]

/-- For nonnegative dual weights on `N.feasiblePairs`, the sum of `xiDecomp` and `psiDecomp`
equals `ξ 0 - dualObj N ψ lam`. -/
theorem xiDecomp_add_psiDecomp_eq [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hlam0 : ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p) :
    xiDecomp N ξ lam + psiDecomp N ψ lam = ξ 0 - dualObj N ψ lam := by
  rw [xiDecomp_def, psiDecomp_def, dualObj_def,
    Finset.sum_congr rfl fun t _ ↦ sum_posDualSupport_mul N (hlam0 t)
      (fun p ↦ ∑ j : ιProd, N.arrivalProb t j * N.fare j * (p.2 j : ℝ)),
    Finset.sum_congr rfl fun t _ ↦ sum_posDualSupport_mul N (hlam0 t) _]
  have hcomb : ∀ (t : Fin τ) (p : (ιRes → ℕ) × (ιProd → ℕ)),
      -(lam t p * ∑ j : ιProd, N.arrivalProb t j * N.fare j * (p.2 j : ℝ)) +
        lam t p * (ψ t (realVec p.1) -
          if h : t.val + 1 < τ then
            (∑ j : ιProd, N.arrivalProb t j *
              ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState p.1 j p.2))) +
              N.noArrivalProb t * ψ ⟨t.val + 1, h⟩ (realVec p.1)
          else 0) = -(lam t p * dualStepCoeff N ψ t p.1 p.2) := by
    intro t p
    rw [dualStepCoeff_def]
    by_cases h : t.val + 1 < τ
    · rw [N.bellmanRHS_of_lt _ h]
      simp only [h, ↓reduceDIte, mul_add, Finset.sum_add_distrib]
      ring
    · rw [N.bellmanRHS_of_not_lt _ h]
      simp only [h, ↓reduceDIte]
      ring
  have hsum :
      -(∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t,
          lam t p * ∑ j : ιProd, N.arrivalProb t j * N.fare j * (p.2 j : ℝ)) +
        (∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t, lam t p *
          (ψ t (realVec p.1) -
            if h : t.val + 1 < τ then
              (∑ j : ιProd, N.arrivalProb t j *
                ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState p.1 j p.2))) +
                N.noArrivalProb t * ψ ⟨t.val + 1, h⟩ (realVec p.1)
            else 0)) =
        -(∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t, lam t p * dualStepCoeff N ψ t p.1 p.2) := by
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, hcomb]
  linarith

/-! ### 2. Pointwise and Horizon-Summed Slack Identities -/

/-- Pointwise expansion of `apSlack` separating the intercept step `ξ t - ξ_{t+1}`, current basis
evaluation, expected next-period basis evaluation, and `dualStepCoeff`. -/
theorem apSlack_expand [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (u : ιProd → ℕ) :
    apSlack N ψ φ ξ V β t x u =
      (ξ t - if h : t.val + 1 < τ then ξ ⟨t.val + 1, h⟩ else 0) -
        (∑ k : Fin K, V t k * φ (realVec x) (β k)) +
        (if h : t.val + 1 < τ then
          ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * expectedNextBasis N φ t x u (β k)
        else 0) -
        dualStepCoeff N ψ t x u := by
  rw [apSlack_def, dualStepCoeff_def]
  by_cases h : t.val + 1 < τ
  · rw [N.bellmanRHS_of_lt _ h, N.bellmanRHS_of_lt _ h]
    simp only [h, ↓reduceDIte, discreteApproxValue_apply, expectedNextBasis_def]
    have h1 :
        ∑ j : ιProd, N.arrivalProb t j *
            (N.fare j * (u j : ℝ) +
              (ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState x j u)) + ξ ⟨t.val + 1, h⟩ -
                ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
                  φ (realVec (N.postSaleState x j u)) (β k))) =
          (∑ j : ιProd, N.arrivalProb t j *
              (N.fare j * (u j : ℝ) + ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState x j u)))) +
            (∑ j : ιProd, N.arrivalProb t j) * ξ ⟨t.val + 1, h⟩ -
            ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
              ∑ j : ιProd, N.arrivalProb t j *
                φ (realVec (N.postSaleState x j u)) (β k) := by
      have hsplit : ∀ j : ιProd, N.arrivalProb t j *
          (N.fare j * (u j : ℝ) +
            (ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState x j u)) + ξ ⟨t.val + 1, h⟩ -
              ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
                φ (realVec (N.postSaleState x j u)) (β k))) =
          N.arrivalProb t j *
            (N.fare j * (u j : ℝ) + ψ ⟨t.val + 1, h⟩ (realVec (N.postSaleState x j u))) +
            N.arrivalProb t j * ξ ⟨t.val + 1, h⟩ -
            N.arrivalProb t j * ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
              φ (realVec (N.postSaleState x j u)) (β k) := fun _ ↦ by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        N.noArrivalProb t *
            (ψ ⟨t.val + 1, h⟩ (realVec x) + ξ ⟨t.val + 1, h⟩ -
              ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * φ (realVec x) (β k)) =
          N.noArrivalProb t * ψ ⟨t.val + 1, h⟩ (realVec x) +
            N.noArrivalProb t * ξ ⟨t.val + 1, h⟩ -
            ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * (N.noArrivalProb t * φ (realVec x) (β k)) := by
      rw [mul_sub, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 :
        ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
            ((∑ j : ιProd, N.arrivalProb t j *
                φ (realVec (N.postSaleState x j u)) (β k)) +
              N.noArrivalProb t * φ (realVec x) (β k)) =
          (∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
              ∑ j : ιProd, N.arrivalProb t j *
                φ (realVec (N.postSaleState x j u)) (β k)) +
            ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * (N.noArrivalProb t * φ (realVec x) (β k)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hxi :
        ((∑ j : ιProd, N.arrivalProb t j) + N.noArrivalProb t) * ξ ⟨t.val + 1, h⟩ =
          ξ ⟨t.val + 1, h⟩ := by
      rw [N.sum_arrivalProb_add_noArrivalProb t, one_mul]
    linarith [h1, h2, h3, hxi]
  · rw [N.bellmanRHS_of_not_lt _ h, N.bellmanRHS_of_not_lt _ h]
    simp only [h, ↓reduceDIte, discreteApproxValue_apply]
    ring

private lemma sum_step_reindex (F : Fin τ → Fin τ → ℝ) :
    (∑ t : Fin τ, if h : t.val + 1 < τ then F t ⟨t.val + 1, h⟩ else 0) =
      ∑ s : Fin τ, if hs : 0 < s.val then F ⟨s.val - 1, by omega⟩ s else 0 := by
  have hlhs : ∀ t : Fin τ,
      (if h : t.val + 1 < τ then F t ⟨t.val + 1, h⟩ else 0) =
        ∑ s : Fin τ, if s.val = t.val + 1 then F t s else 0 := by
    intro t
    by_cases h : t.val + 1 < τ
    · simp only [h, ↓reduceDIte]
      symm
      rw [Finset.sum_eq_single ⟨t.val + 1, h⟩]
      · simp
      · intro s _ hs; simp [show s.val ≠ t.val + 1 from fun hv ↦ hs (Fin.ext hv)]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · simp only [h, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [show s.val ≠ t.val + 1 by have := s.isLt; omega]
  have hrhs : ∀ s : Fin τ,
      (∑ t : Fin τ, if s.val = t.val + 1 then F t s else 0) =
        if hs : 0 < s.val then F ⟨s.val - 1, by omega⟩ s else 0 := by
    intro s
    by_cases hs : 0 < s.val
    · simp only [hs, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨s.val - 1, by omega⟩]
      · split_ifs with h'
        · rfl
        · exfalso; dsimp at h'; omega
      · intro t _ ht
        split_ifs with h'
        · exfalso; apply ht; ext; dsimp; omega
        · rfl
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · simp only [hs, ↓reduceDIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [show s.val ≠ t.val + 1 by omega]
  simp_rw [hlhs]
  rw [Finset.sum_comm]
  simp_rw [hrhs]

/-- Exact horizon-summed Bellman slack identity over arbitrary constraint subsets `B` and arbitrary
dual weights `lam`, expressing the `lam`-weighted sum of `apSlack` in terms of dual mass
differences, `restrictedDualObj`, initial capacity basis values, and `restrictedFlowImbalance`. -/
theorem sum_restricted_mul_apSlack_general [NeZero τ] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    ∑ t : Fin τ, ∑ p ∈ B t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 =
      (∑ t : Fin τ, ξ t *
          ((∑ p ∈ B t, lam t p) -
            if ht : 0 < t.val then
              ∑ p ∈ B ⟨t.val - 1, by omega⟩, lam ⟨t.val - 1, by omega⟩ p
            else 0)) -
        restrictedDualObj N B ψ lam -
        (∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k)) -
        ∑ t : Fin τ, ∑ k : Fin K, V t k * restrictedFlowImbalance N B φ lam t (β k) := by
  have hexp : ∀ (t : Fin τ) (p : (ιRes → ℕ) × (ιProd → ℕ)),
      lam t p * apSlack N ψ φ ξ V β t p.1 p.2 =
        lam t p * (ξ t - if h : t.val + 1 < τ then ξ ⟨t.val + 1, h⟩ else 0) -
          lam t p * (∑ k : Fin K, V t k * φ (realVec p.1) (β k)) +
          lam t p * (if h : t.val + 1 < τ then
            ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * expectedNextBasis N φ t p.1 p.2 (β k) else 0) -
          lam t p * dualStepCoeff N ψ t p.1 p.2 := fun t p ↦ by rw [apSlack_expand]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hxi :
      (∑ t : Fin τ, ∑ p ∈ B t,
          lam t p * (ξ t - if h : t.val + 1 < τ then ξ ⟨t.val + 1, h⟩ else 0)) =
        ∑ t : Fin τ, ξ t * ((∑ p ∈ B t, lam t p) -
          if ht : 0 < t.val then
            ∑ p ∈ B ⟨t.val - 1, by omega⟩, lam ⟨t.val - 1, by omega⟩ p else 0) := by
    simp_rw [← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    have hdite : ∀ t : Fin τ,
        (∑ p ∈ B t, lam t p) * (if h : t.val + 1 < τ then ξ ⟨t.val + 1, h⟩ else 0) =
          if h : t.val + 1 < τ then (∑ p ∈ B t, lam t p) * ξ ⟨t.val + 1, h⟩ else 0 := by
      intro t; split_ifs <;> ring
    simp_rw [hdite]
    rw [sum_step_reindex (fun t s ↦ (∑ p ∈ B t, lam t p) * ξ s)]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
  have hVcur :
      (∑ t : Fin τ, ∑ p ∈ B t, lam t p * ∑ k : Fin K, V t k * φ (realVec p.1) (β k)) =
        ∑ t : Fin τ, ∑ k : Fin K, V t k * ∑ p ∈ B t, φ (realVec p.1) (β k) * lam t p := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hVnext :
      (∑ t : Fin τ, ∑ p ∈ B t, lam t p *
          if h : t.val + 1 < τ then
            ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * expectedNextBasis N φ t p.1 p.2 (β k) else 0) =
        ∑ s : Fin τ, if hs : 0 < s.val then
          ∑ k : Fin K, V s k * ∑ p ∈ B ⟨s.val - 1, by omega⟩,
            expectedNextBasis N φ ⟨s.val - 1, by omega⟩ p.1 p.2 (β k) *
              lam ⟨s.val - 1, by omega⟩ p else 0 := by
    have hinner : ∀ t : Fin τ,
        (∑ p ∈ B t, lam t p * if h : t.val + 1 < τ then
            ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * expectedNextBasis N φ t p.1 p.2 (β k) else 0) =
          if h : t.val + 1 < τ then ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
            ∑ p ∈ B t, expectedNextBasis N φ t p.1 p.2 (β k) * lam t p else 0 := by
      intro t
      by_cases h : t.val + 1 < τ
      · simp only [h, ↓reduceDIte, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      · simp [h]
    simp_rw [hinner]
    exact sum_step_reindex (fun t s ↦ ∑ k : Fin K, V s k *
      ∑ p ∈ B t, expectedNextBasis N φ t p.1 p.2 (β k) * lam t p)
  have hpt : ∀ t : Fin τ,
      -(∑ k : Fin K, V t k * ∑ p ∈ B t, φ (realVec p.1) (β k) * lam t p) +
        (if ht : 0 < t.val then ∑ k : Fin K, V t k * ∑ p ∈ B ⟨t.val - 1, by omega⟩,
          expectedNextBasis N φ ⟨t.val - 1, by omega⟩ p.1 p.2 (β k) *
            lam ⟨t.val - 1, by omega⟩ p else 0) =
        -(if t = 0 then ∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k) else 0) -
          ∑ k : Fin K, V t k * restrictedFlowImbalance N B φ lam t (β k) := by
    intro t
    simp_rw [restrictedFlowImbalance_def]
    by_cases ht : 0 < t.val
    · have hne0 : t ≠ 0 := fun h0 ↦ by subst h0; simp at ht
      simp only [ht, ↓reduceDIte, hne0, ↓reduceIte, neg_zero, zero_sub]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    · have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht)
      subst ht0
      simp only [ht, ↓reduceDIte, ↓reduceIte, add_zero]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
  have ht0 :
      (∑ t : Fin τ, if t = 0 then ∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k) else 0) =
        ∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht; simp [ht]
    · intro habs; exact absurd (Finset.mem_univ 0) habs
  have hVcomb :
      -(∑ t : Fin τ, ∑ k : Fin K, V t k * ∑ p ∈ B t, φ (realVec p.1) (β k) * lam t p) +
        (∑ t : Fin τ, if ht : 0 < t.val then ∑ k : Fin K, V t k *
          ∑ p ∈ B ⟨t.val - 1, by omega⟩,
            expectedNextBasis N φ ⟨t.val - 1, by omega⟩ p.1 p.2 (β k) *
              lam ⟨t.val - 1, by omega⟩ p else 0) =
        -(∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k)) -
          ∑ t : Fin τ, ∑ k : Fin K, V t k * restrictedFlowImbalance N B φ lam t (β k) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    simp_rw [hpt, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith [ht0]
  rw [hxi, hVcur, hVnext, ← restrictedDualObj_def]
  linarith [hVcomb]

/-- Exact horizon-summed Bellman slack identity over full feasible state-action sets
`N.feasiblePairs` for arbitrary dual weights `lam` (without assuming mass conservation). -/
theorem sum_mul_apSlack_general [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    ∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 =
      (∑ t : Fin τ, ξ t *
          ((∑ p ∈ N.feasiblePairs t, lam t p) -
            if ht : 0 < t.val then
              ∑ p ∈ N.feasiblePairs ⟨t.val - 1, by omega⟩, lam ⟨t.val - 1, by omega⟩ p
            else 0)) -
        dualObj N ψ lam -
        (∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k)) -
        ∑ t : Fin τ, ∑ k : Fin K, V t k * flowImbalance N φ lam t (β k) := by
  rw [dualObj_def, ← restrictedDualObj_def]
  simp_rw [flowImbalance_def]
  exact sum_restricted_mul_apSlack_general N N.feasiblePairs ψ φ ξ V β lam

/-- Exact duality-gap and restricted flow-imbalance identity over row subsets `B` for any primal
parameters `(ξ, V)` and any restricted mass-conserved dual weights `lam`. -/
theorem sum_restricted_mul_apSlack_eq_duality_gap [NeZero τ] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hmass : IsRestrictedDualMassConserved B lam) :
    ∑ t : Fin τ, ∑ p ∈ B t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 =
      apObj N ψ φ ξ V β - (ψ 0 (realVec N.cap) + restrictedDualObj N B ψ lam) -
        ∑ t : Fin τ, ∑ k : Fin K, V t k * restrictedFlowImbalance N B φ lam t (β k) := by
  rw [sum_restricted_mul_apSlack_general, apObj_apply]
  have hxi :
      (∑ t : Fin τ, ξ t *
          ((∑ p ∈ B t, lam t p) -
            if ht : 0 < t.val then
              ∑ p ∈ B ⟨t.val - 1, by omega⟩, lam ⟨t.val - 1, by omega⟩ p
            else 0)) = ξ 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [hmass.sum_eq_one 0]
    · intro t _ ht
      have hpos : 0 < t.val := Nat.pos_of_ne_zero fun hv ↦ ht (Fin.ext hv)
      simp [hpos, hmass.sum_eq_one t, hmass.sum_eq_one ⟨t.val - 1, by omega⟩]
    · intro habs; exact absurd (Finset.mem_univ 0) habs
  linarith [hxi]

/-- Exact duality-gap and flow-imbalance identity over `N.feasiblePairs` for any primal parameters
`(ξ, V)` and any mass-conserved dual weights `lam`. -/
theorem sum_mul_apSlack_eq_duality_gap [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hmass : IsDualMassConserved N lam) :
    ∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 =
      apObj N ψ φ ξ V β - (ψ 0 (realVec N.cap) + dualObj N ψ lam) -
        ∑ t : Fin τ, ∑ k : Fin K, V t k * flowImbalance N φ lam t (β k) := by
  rw [isDualMassConserved_def] at hmass
  rw [dualObj_def, ← restrictedDualObj_def]
  simp_rw [flowImbalance_def]
  exact sum_restricted_mul_apSlack_eq_duality_gap N N.feasiblePairs ψ φ ξ V β hmass

/-- Bellman slack decomposition for nonnegative, mass-conserved dual weights `lam`: the sum of
`xiDecomp`, `psiDecomp`, and `phiDecomp` equals the `lam`-weighted sum of `apSlack` across all
periods and feasible state-action pairs. -/
theorem bellman_slack_decomposition [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hlam0 : ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p)
    (hmass : IsDualMassConserved N lam) :
    xiDecomp N ξ lam + psiDecomp N ψ lam + phiDecomp N φ V β lam =
      ∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 := by
  rw [sum_mul_apSlack_eq_duality_gap N ψ φ ξ V β hmass, apObj_apply,
    phiDecomp_eq_of_isDualMassConserved hmass]
  linarith [xiDecomp_add_psiDecomp_eq N ψ ξ hlam0]

/-! ### 3. Monotonicity-Tightened Slack Decomposition and Weak Duality -/

/-- Exact duality-gap and adjusted-flow-imbalance identity for the monotonicity-tightened master
program over row subsets `B` and monotonicity subsets `Bmu` under restricted dual mass
conservation. -/
theorem sum_mul_tightened_slack_eq_duality_gap [NeZero τ] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (W : Fin τ → ιRes → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ)
    (hmass : IsRestrictedDualMassConserved B lam) :
    (∑ t : Fin τ, ∑ p ∈ B t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2) +
        (∑ t : Fin τ, ∑ q ∈ Bmu t, mu t q * monoSlack W φ V β t q.1 (realVec q.2)) =
      apObj N ψ φ ξ V β - (ψ 0 (realVec N.cap) + tightenedDualObj N B Bmu ψ W lam mu) -
        ∑ t : Fin τ, ∑ k : Fin K, V t k * adjustedFlowImbalance N B Bmu φ lam mu t (β k) := by
  rw [sum_restricted_mul_apSlack_eq_duality_gap N B ψ φ ξ V β hmass, tightenedDualObj_def]
  have hmono : ∀ t : Fin τ,
      (∑ q ∈ Bmu t, mu t q * monoSlack W φ V β t q.1 (realVec q.2)) =
        (∑ q ∈ Bmu t, W t q.1 * mu t q) + ∑ k : Fin K, V t k *
          ∑ q ∈ Bmu t, (φ (realVec q.2) (β k) - φ (realVec (unitStep q.1 q.2)) (β k)) *
            mu t q := fun t ↦ by
    have hq : ∀ q : ιRes × (ιRes → ℕ), mu t q * monoSlack W φ V β t q.1 (realVec q.2) =
        W t q.1 * mu t q + ∑ k : Fin K, V t k *
          ((φ (realVec q.2) (β k) - φ (realVec (unitStep q.1 q.2)) (β k)) * mu t q) := fun q ↦ by
      rw [monoSlack_def, ← realVec_unitStep, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hq, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
  simp_rw [hmono, Finset.sum_add_distrib]
  have hadj :
      -(∑ t : Fin τ, ∑ k : Fin K, V t k * restrictedFlowImbalance N B φ lam t (β k)) +
        (∑ t : Fin τ, ∑ k : Fin K, V t k *
          ∑ q ∈ Bmu t, (φ (realVec q.2) (β k) - φ (realVec (unitStep q.1 q.2)) (β k)) * mu t q) =
        -(∑ t : Fin τ, ∑ k : Fin K, V t k * adjustedFlowImbalance N B Bmu φ lam mu t (β k)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [adjustedFlowImbalance_def]; ring
  linarith [hadj]

/-- Weak linear programming duality between the monotonicity-tightened approximate master program
and its adjusted-flow-balance dual over row subsets `B` and monotonicity subsets `Bmu`. -/
theorem tightenedDualObj_add_psi_le_apObj [NeZero τ] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {W : Fin τ → ιRes → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ}
    {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} {mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ}
    (hP : IsTightenedAPFeasible N B Bmu ψ W φ ξ V β)
    (hD : IsTightenedDualFeasible N B Bmu φ β lam mu) :
    ψ 0 (realVec N.cap) + tightenedDualObj N B Bmu ψ W lam mu ≤ apObj N ψ φ ξ V β := by
  obtain ⟨hB, hBmu⟩ := isTightenedAPFeasible_iff.mp hP
  obtain ⟨hlam0, hmu0, hmass, hadj⟩ := isTightenedDualFeasible_iff.mp hD
  have hgap := sum_mul_tightened_slack_eq_duality_gap N B Bmu ψ W φ ξ V β mu hmass
  have hadj0 :
      ∑ t : Fin τ, ∑ k : Fin K, V t k * adjustedFlowImbalance N B Bmu φ lam mu t (β k) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun k _ ↦ by rw [hadj t k, mul_zero]
  have h1 : 0 ≤ ∑ t : Fin τ, ∑ p ∈ B t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hlam0 t p hp) (isRestrictedAPFeasible_iff.mp hB t p hp)
  have h2 : 0 ≤ ∑ t : Fin τ, ∑ q ∈ Bmu t, mu t q * monoSlack W φ V β t q.1 (realVec q.2) :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun q hq ↦ mul_nonneg (hmu0 t q hq) (hBmu t q hq)
  linarith

/-- Specialization of tightened weak duality to zero baseline slope `W = 0`, where
`tightenedDualObj` reduces to `restrictedDualObj`. -/
theorem restrictedDualObj_add_psi_le_apObj_of_zero_slope [NeZero τ] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ}
    {β : Fin K → ιRes → ℝ} {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    {mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ}
    (hP : IsTightenedAPFeasible N B Bmu ψ 0 φ ξ V β)
    (hD : IsTightenedDualFeasible N B Bmu φ β lam mu) :
    ψ 0 (realVec N.cap) + restrictedDualObj N B ψ lam ≤ apObj N ψ φ ξ V β := by
  simpa using tightenedDualObj_add_psi_le_apObj hP hD

/-- Weak duality for the row-generation master problem over arbitrary constraint subsets `B`
without active monotonicity constraints (`Bmu = ∅`). -/
theorem restrictedDualObj_add_psi_le_apObj [NeZero τ] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ}
    {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hP : IsRestrictedAPFeasible N B ψ φ ξ V β)
    (hlam0 : ∀ t : Fin τ, ∀ p ∈ B t, 0 ≤ lam t p)
    (hmass : IsRestrictedDualMassConserved B lam)
    (hfb : ∀ (t : Fin τ) (k : Fin K), restrictedFlowImbalance N B φ lam t (β k) = 0) :
    ψ 0 (realVec N.cap) + restrictedDualObj N B ψ lam ≤ apObj N ψ φ ξ V β := by
  refine restrictedDualObj_add_psi_le_apObj_of_zero_slope (Bmu := fun _ ↦ ∅) (mu := 0)
    (isTightenedAPFeasible_iff.mpr ⟨hP, by simp⟩)
    (isTightenedDualFeasible_iff.mpr ⟨hlam0, by simp, hmass, fun t k ↦ ?_⟩)
  simpa [adjustedFlowImbalance_def] using hfb t k

/-- Complementary slackness characterization of zero duality gap for the monotonicity-tightened
master program and its adjusted-flow-balance dual. -/
theorem apObj_eq_psi_add_tightenedDualObj_iff [NeZero τ] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {W : Fin τ → ιRes → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ}
    {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} {mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ}
    (hP : IsTightenedAPFeasible N B Bmu ψ W φ ξ V β)
    (hD : IsTightenedDualFeasible N B Bmu φ β lam mu) :
    apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + tightenedDualObj N B Bmu ψ W lam mu ↔
      (∀ t : Fin τ, ∀ p ∈ B t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 = 0) ∧
        (∀ t : Fin τ, ∀ q ∈ Bmu t, mu t q * monoSlack W φ V β t q.1 (realVec q.2) = 0) := by
  obtain ⟨hB, hBmu⟩ := isTightenedAPFeasible_iff.mp hP
  obtain ⟨hlam0, hmu0, hmass, hadj⟩ := isTightenedDualFeasible_iff.mp hD
  have hgap := sum_mul_tightened_slack_eq_duality_gap N B Bmu ψ W φ ξ V β mu hmass
  have hadj0 :
      ∑ t : Fin τ, ∑ k : Fin K, V t k * adjustedFlowImbalance N B Bmu φ lam mu t (β k) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun k _ ↦ by rw [hadj t k, mul_zero]
  have h1 : 0 ≤ ∑ t : Fin τ, ∑ p ∈ B t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hlam0 t p hp) (isRestrictedAPFeasible_iff.mp hB t p hp)
  have h2 : 0 ≤ ∑ t : Fin τ, ∑ q ∈ Bmu t, mu t q * monoSlack W φ V β t q.1 (realVec q.2) :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun q hq ↦ mul_nonneg (hmu0 t q hq) (hBmu t q hq)
  have heq :
      apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + tightenedDualObj N B Bmu ψ W lam mu ↔
        (∑ t : Fin τ, ∑ p ∈ B t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2) +
          (∑ t : Fin τ, ∑ q ∈ Bmu t, mu t q * monoSlack W φ V β t q.1 (realVec q.2)) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, add_eq_zero_iff_of_nonneg h1 h2,
    Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hlam0 t p hp) (isRestrictedAPFeasible_iff.mp hB t p hp),
    Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun q hq ↦
      mul_nonneg (hmu0 t q hq) (hBmu t q hq)]
  simp only [Finset.mem_univ, true_implies]
  exact and_congr
    (forall_congr' fun t ↦ Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦
      mul_nonneg (hlam0 t p hp) (isRestrictedAPFeasible_iff.mp hB t p hp))
    (forall_congr' fun t ↦ Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      mul_nonneg (hmu0 t q hq) (hBmu t q hq))

end BellmanDecomposition

end Papers.arxiv_2502_16830

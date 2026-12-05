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

public import «Papers».arxiv_2502_16830.FlowBalanceExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Formal counterexamples on concrete connecting-flight Network Revenue Management networks with
canonical `expRidgeBasis` approximations documenting the mathematical sign, hypothesis, and
dual-objective discrepancies recorded in `README.md#formalization-notes` for
`arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic Basis
Function Generation for Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».onePeriodConnectingNetwork`
- `Papers.«arxiv-2502.16830».literalFlowImbalanceOne_reducebound_counterexample`
- `Papers.«arxiv-2502.16830».bellman_slack_decomposition_counterexample_without_mass`
- `Papers.«arxiv-2502.16830».bellman_slack_decomposition_counterexample_plus_sign`
- `Papers.«arxiv-2502.16830».tightened_dual_counterexample_without_slope_term`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.4 (line 458) and Appendix B.1 (line 1303):
  `literalFlowImbalanceOne_reducebound_counterexample`.
- Appendix A.2 (`\label{lemma:decomposition}`, line 1066):
  `bellman_slack_decomposition_counterexample_without_mass`,
  `bellman_slack_decomposition_counterexample_plus_sign`.
- Appendix B.1 (`\eqref{Dmu}`, lines 1281–1283):
  `tightened_dual_counterexample_without_slope_term`.
  Documents the four compiling counterexamples cited in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

section ErrataCounterexamples

/-- Single-period (`τ = 1`) 2-leg, 3-itinerary connecting-flight NRM network with `cap = (1, 1)`,
binary consumption, arrival probabilities `1 / 4`, and fares `(3, 1, 5)`. -/
noncomputable def onePeriodConnectingNetwork : NRMNetwork (Fin 2) (Fin 3) 1 where
  cap := fun _ ↦ 1
  consumption := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 2 => 1
    | 1, 1 | 1, 2 => 1
    | _, _ => 0
  arrivalProb := fun _ _ ↦ 1 / 4
  fare := ![3, 1, 5]

/-- Erratum 1 (`Working_paper_version.tex`, lines 458 and 1303): on `onePeriodConnectingNetwork`
with canonical `expRidgeBasis`, unit-norm initial basis `βInit`, unique dual optimal solution
`lamStar`, and a distinct unit-norm basis direction `βNew = ![1, 0]`, the literal displayed `t = 1`
formula `literalFlowImbalanceOne` (`+ φ(c; β)`) satisfies `|literalFlowImbalanceOne| > 0`, yet
appending `βNew` leaves the optimal objective of linearized `(AP)` unchanged rather than strictly
reducing it. -/
theorem literalFlowImbalanceOne_reducebound_counterexample :
    let N := onePeriodConnectingNetwork
    let βInit : Fin 1 → Fin 2 → ℝ := fun _ ↦ defaultInitBeta N.cap
    let βNew : Fin 2 → ℝ := ![1, 0]
    ∃ lamStar : Fin 1 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ,
      N.IsBinaryConsumption ∧
      N.IsValidArrivalProb ∧
      capWeightedNorm N.cap βNew = 1 ∧
      βNew ≠ βInit 0 ∧
      IsDualOptimal N 0 expRidgeBasis βInit lamStar ∧
      (∀ lam', IsDualOptimal N 0 expRidgeBasis βInit lam' →
        ∀ t, ∀ p ∈ N.feasiblePairs t, lam' t p = lamStar t p) ∧
      |literalFlowImbalanceOne N expRidgeBasis lamStar βNew| > 0 ∧
      sInf {z : ℝ | ∃ ξ V, IsAPFeasible N 0 expRidgeBasis ξ V (extendBeta βInit βNew) ∧
          apObj N 0 expRidgeBasis ξ V (extendBeta βInit βNew) = z} =
        sInf {z : ℝ | ∃ ξ V, IsAPFeasible N 0 expRidgeBasis ξ V βInit ∧
          apObj N 0 expRidgeBasis ξ V βInit = z} := by
  classical
  let N := onePeriodConnectingNetwork
  let βInit : Fin 1 → Fin 2 → ℝ := fun _ ↦ defaultInitBeta N.cap
  let βNew : Fin 2 → ℝ := ![1, 0]
  let pStar : (Fin 2 → ℕ) × (Fin 3 → ℕ) := (N.cap, ![1, 1, 1])
  let lamStar : Fin 1 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ :=
    fun _ p ↦ if p = pStar then 1 else 0
  have hpStar : pStar ∈ N.feasiblePairs 0 := by
    rw [N.mem_feasiblePairs_iff]
    refine ⟨N.cap_mem_stateSpace 0, ?_⟩
    rw [N.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp [pStar],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [pStar, N, onePeriodConnectingNetwork]⟩
  have hCoeff (p : (Fin 2 → ℕ) × (Fin 3 → ℕ)) :
      dualStepCoeff N 0 0 p.1 p.2 =
        (3 * (p.2 0 : ℝ) + 1 * (p.2 1 : ℝ) + 5 * (p.2 2 : ℝ)) / 4 := by
    rw [dualStepCoeff_def, N.bellmanRHS_of_not_lt _ (by decide)]
    simp only [Fin.sum_univ_three, N, onePeriodConnectingNetwork, Pi.zero_apply, sub_zero,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hLe94 : ∀ p ∈ N.feasiblePairs 0, dualStepCoeff N 0 0 p.1 p.2 ≤ 9 / 4 := fun p hp ↦ by
    have hb := (N.isFeasibleAction_iff.mp (N.mem_feasiblePairs_iff.mp hp).2).1
    rw [hCoeff]
    linarith [smallConnecting_binary_le_one hb 0, smallConnecting_binary_le_one hb 1,
      smallConnecting_binary_le_one hb 2]
  have hLe2 : ∀ p ∈ N.feasiblePairs 0, p ≠ pStar → dualStepCoeff N 0 0 p.1 p.2 ≤ 2 := by
    intro ⟨x, u⟩ hp hne
    obtain ⟨hxSpace, huFeas⟩ := N.mem_feasiblePairs_iff.mp hp
    dsimp only at hxSpace huFeas ⊢
    have hb := (N.isFeasibleAction_iff.mp huFeas).1
    have hb' := NRMNetwork.isBinaryAction_iff.mp hb
    have hxCap : x = N.cap := by simpa using hxSpace
    rw [hCoeff (x, u)]; dsimp only
    rcases hb' 0 with h0 | h0
    · simp only [h0, Nat.cast_zero]
      linarith [smallConnecting_binary_le_one hb 1, smallConnecting_binary_le_one hb 2]
    · rcases hb' 1 with h1 | h1
      · simp only [h1, Nat.cast_zero]
        linarith [smallConnecting_binary_le_one hb 0, smallConnecting_binary_le_one hb 2]
      · rcases hb' 2 with h2 | h2
        · simp only [h2, Nat.cast_zero]
          linarith [smallConnecting_binary_le_one hb 0, smallConnecting_binary_le_one hb 1]
        · exfalso; apply hne
          exact Prod.ext hxCap (by ext j; fin_cases j <;> simp [pStar, h0, h1, h2])
  have hSumStar (f : (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ) :
      ∑ p ∈ N.feasiblePairs 0, lamStar 0 p * f p = f pStar := by
    rw [Finset.sum_eq_single pStar]
    · simp [lamStar]
    · intro p _ hne; simp [lamStar, hne]
    · intro habs; exact absurd hpStar habs
  have hMassStar : IsDualMassConserved N lamStar := by
    rw [isDualMassConserved_def, isRestrictedDualMassConserved_def]
    exact ⟨by simpa [mul_one] using hSumStar fun _ ↦ (1 : ℝ), fun t ht ↦ by omega⟩
  have hDualOpt : IsDualOptimal N 0 expRidgeBasis βInit lamStar := by
    rw [isDualOptimal_iff, isDualFeasible_iff, isDualFlowBalanced_iff]
    refine ⟨⟨fun t p _ ↦ by simp only [lamStar]; split_ifs <;> norm_num, hMassStar,
      fun t k ↦ ?_⟩, fun lam' hFeas' ↦ ?_⟩
    · fin_cases t
      exact flowImbalance_zero_eq_zero_of_isDualMassConserved hMassStar expRidgeBasis (βInit k)
    · obtain ⟨hlam0', hmass', _⟩ := isDualFeasible_iff.mp hFeas'
      rw [dualObj_def, dualObj_def, Fin.sum_univ_one, Fin.sum_univ_one, hSumStar, hCoeff]
      calc ∑ p ∈ N.feasiblePairs 0, lam' 0 p * dualStepCoeff N 0 0 p.1 p.2
          ≤ ∑ p ∈ N.feasiblePairs 0, lam' 0 p * (9 / 4) :=
            Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hLe94 p hp) (hlam0' 0 p hp)
        _ = (∑ p ∈ N.feasiblePairs 0, lam' 0 p) * (9 / 4) := (Finset.sum_mul _ _ _).symm
        _ = 9 / 4 := by rw [hmass'.sum_eq_one 0, one_mul]
        _ ≤ _ := by norm_num [pStar]
  have hUnique : ∀ lam', IsDualOptimal N 0 expRidgeBasis βInit lam' →
      ∀ t, ∀ p ∈ N.feasiblePairs t, lam' t p = lamStar t p := by
    intro lam' hOpt' t p hp
    fin_cases t
    obtain ⟨hFeas', hMax'⟩ := isDualOptimal_iff.mp hOpt'
    obtain ⟨hlam0', hmass', _⟩ := isDualFeasible_iff.mp hFeas'
    have hGe := hMax' lamStar (isDualOptimal_iff.mp hDualOpt).1
    rw [dualObj_def, dualObj_def, Fin.sum_univ_one, Fin.sum_univ_one, hSumStar, hCoeff] at hGe
    have hGapSum : ∑ q ∈ N.feasiblePairs 0,
        lam' 0 q * (9 / 4 - dualStepCoeff N 0 0 q.1 q.2) = 0 := by
      have hexp : ∑ q ∈ N.feasiblePairs 0, lam' 0 q * (9 / 4 - dualStepCoeff N 0 0 q.1 q.2) =
          (∑ q ∈ N.feasiblePairs 0, lam' 0 q) * (9 / 4) -
            ∑ q ∈ N.feasiblePairs 0, lam' 0 q * dualStepCoeff N 0 0 q.1 q.2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      have hLe : ∑ q ∈ N.feasiblePairs 0, lam' 0 q * dualStepCoeff N 0 0 q.1 q.2 ≤ 9 / 4 := by
        calc ∑ q ∈ N.feasiblePairs 0, lam' 0 q * dualStepCoeff N 0 0 q.1 q.2
            ≤ ∑ q ∈ N.feasiblePairs 0, lam' 0 q * (9 / 4) :=
              Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (hLe94 q hq) (hlam0' 0 q hq)
          _ = (∑ q ∈ N.feasiblePairs 0, lam' 0 q) * (9 / 4) := (Finset.sum_mul _ _ _).symm
          _ = 9 / 4 := by rw [hmass'.sum_eq_one 0, one_mul]
      simp only [pStar, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hGe
      rw [hexp, hmass'.sum_eq_one 0, one_mul]; linarith
    have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      mul_nonneg (hlam0' 0 q hq) (sub_nonneg.mpr (hLe94 q hq))).mp hGapSum
    have hZeroOther : ∀ q ∈ N.feasiblePairs 0, q ≠ pStar → lam' 0 q = 0 := fun q hq hne ↦
      (mul_eq_zero.mp (hTermZero q hq)).resolve_right (by linarith [hLe2 q hq hne])
    by_cases hEq : p = pStar
    · subst hEq
      have hs := hmass'.sum_eq_one 0
      rw [Finset.sum_eq_single pStar (fun q hq hne ↦ hZeroOther q hq hne)
        (fun habs ↦ absurd hpStar habs)] at hs
      simp [lamStar, hs]
    · simp [lamStar, hEq, hZeroOther p hp hEq]
  refine ⟨lamStar, ?_, ?_, ?_, ?_, hDualOpt, hUnique, ?_, ?_⟩
  · rw [N.isBinaryConsumption_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [N, onePeriodConnectingNetwork]
  · rw [N.isValidArrivalProb_iff]
    refine ⟨fun _ _ ↦ by norm_num [N, onePeriodConnectingNetwork], fun _ ↦ ?_⟩
    simp only [Fin.sum_univ_three, N, onePeriodConnectingNetwork]; norm_num
  · simp [capWeightedNorm_apply, Fin.sum_univ_two, onePeriodConnectingNetwork]
  · intro hEq
    have h0 : βNew 0 = βInit 0 0 := congrFun hEq 0
    have hrhs : βInit 0 0 = 1 / 2 := by
      simp [βInit, defaultInitBeta_apply, Fintype.card_fin, N, onePeriodConnectingNetwork]
    rw [hrhs] at h0
    norm_num [βNew] at h0
  · rw [literalFlowImbalanceOne_def]
    have hs : (∑ p ∈ N.feasiblePairs 0, expRidgeBasis (realVec p.1) βNew * lamStar 0 p) =
        expRidgeBasis (realVec N.cap) βNew := by
      have hcomm : (∑ p ∈ N.feasiblePairs 0, expRidgeBasis (realVec p.1) βNew * lamStar 0 p) =
          ∑ p ∈ N.feasiblePairs 0, lamStar 0 p * expRidgeBasis (realVec p.1) βNew :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simpa [pStar] using hcomm.trans (hSumStar fun p ↦ expRidgeBasis (realVec p.1) βNew)
    rw [hs]
    exact abs_pos.mpr (by linarith [expRidgeBasis_pos (realVec N.cap) βNew])
  · refine sInf_apObj_extendBeta_eq_of_flowImbalance_eq_zero hDualOpt fun t ↦ ?_
    fin_cases t
    exact flowImbalance_zero_eq_zero_of_isDualMassConserved hMassStar expRidgeBasis βNew

/-- Erratum 2a (`Working_paper_version.tex`, line 1066): without dual mass conservation
`IsDualMassConserved`, nonnegative dual weights `lam ≥ 0` with nonempty positive support
`\mathcal{Q}_t(\lambda)` on `smallConnectingNetwork` and `expRidgeBasis` falsify the Bellman slack
decomposition identity `\eqref{eq:decomposition}`. -/
theorem bellman_slack_decomposition_counterexample_without_mass :
    let N := smallConnectingNetwork
    let βInit := smallConnectingInitBeta
    ∃ (ξ : Fin 2 → ℝ) (V : Fin 2 → Fin 1 → ℝ)
      (lam : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ),
      N.IsBinaryConsumption ∧
      N.IsValidArrivalProb ∧
      (∀ t, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p) ∧
      (∀ t, (posDualSupport N lam t).Nonempty) ∧
      xiDecomp N ξ lam + psiDecomp N 0 lam + phiDecomp N expRidgeBasis V βInit lam ≠
        ∑ t : Fin 2, ∑ p ∈ N.feasiblePairs t,
          lam t p * apSlack N 0 expRidgeBasis ξ V βInit t p.1 p.2 := by
  let N := smallConnectingNetwork
  let βInit := smallConnectingInitBeta
  let lam : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ := fun t p ↦ 2 * noopDualWeight N t p
  let ξ : Fin 2 → ℝ := ![1, 0]
  let V : Fin 2 → Fin 1 → ℝ := 0
  have hlam0 : ∀ t, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p := fun t p _ ↦
    mul_nonneg (by norm_num) (noopDualWeight_nonneg N t p)
  have hNonempty : ∀ t, (posDualSupport N lam t).Nonempty := fun t ↦
    ⟨(N.cap, 0), mem_posDualSupport_iff.mpr
      ⟨N.cap_zero_mem_feasiblePairs t, by simp [lam, noopDualWeight_self]⟩⟩
  refine ⟨ξ, V, lam, smallConnectingNetwork_isBinaryConsumption,
    smallConnectingNetwork_isValidArrivalProb, hlam0, hNonempty, ?_⟩
  have hxi : xiDecomp N ξ lam = 1 := by
    rw [xiDecomp_def]
    have hzero : (∑ t : Fin 2, ∑ p ∈ posDualSupport N lam t,
        lam t p * ∑ j : Fin 3, N.arrivalProb t j * N.fare j * (p.2 j : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun p hp ↦ ?_
      have hpos := (mem_posDualSupport_iff.mp hp).2
      have hpEq : p = (N.cap, 0) := by
        by_contra hne
        simp [lam, noopDualWeight_of_ne N t hne] at hpos
      subst hpEq; simp
    rw [hzero]; norm_num [ξ]
  have hpsi : psiDecomp N 0 lam = 0 := by
    rw [psiDecomp_def]
    exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun p _ ↦ by split_ifs <;> simp
  have hphi : phiDecomp N expRidgeBasis V βInit lam = 0 := by
    rw [phiDecomp_def]; simp [V]
  have hrhs : (∑ t : Fin 2, ∑ p ∈ N.feasiblePairs t,
      lam t p * apSlack N 0 expRidgeBasis ξ V βInit t p.1 p.2) = 2 := by
    have hperiod (t : Fin 2) :
        (∑ p ∈ N.feasiblePairs t, lam t p * apSlack N 0 expRidgeBasis ξ V βInit t p.1 p.2) =
          2 * apSlack N 0 expRidgeBasis ξ V βInit t N.cap 0 := by
      rw [Finset.sum_eq_single (N.cap, 0)]
      · simp [lam, noopDualWeight_self]
      · intro p _ hne; simp [lam, noopDualWeight_of_ne N t hne]
      · intro habs; exact absurd (N.cap_zero_mem_feasiblePairs t) habs
    rw [Fin.sum_univ_two, hperiod 0, hperiod 1]
    have hs0 : apSlack N 0 expRidgeBasis ξ V βInit 0 N.cap 0 = 1 := by
      rw [apSlack_def, N.bellmanRHS_of_lt _ (by decide), smallConnecting_noArrivalProb]
      simp only [Fin.val_zero, zero_add, Fin.sum_univ_three, N.postSaleState_zero,
        N, smallConnectingNetwork_arrivalProb, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
        discreteApproxValue_apply, V, ξ, Fin.sum_univ_one, Matrix.cons_val_zero]
      norm_num
    have hs1 : apSlack N 0 expRidgeBasis ξ V βInit 1 N.cap 0 = 0 := by
      rw [apSlack_def, N.bellmanRHS_of_not_lt _ (by decide)]
      simp [V, ξ, discreteApproxValue_apply]
    rw [hs0, hs1]; norm_num
  rw [hxi, hpsi, hphi, hrhs]; norm_num

/-- Erratum 2b (`Working_paper_version.tex`, line 1066): even under `IsDualMassConserved`, writing
`v_t(\vx) = \xi_t + \psi_t(\vx) + \sum_{k=1}^K V_{t,k} \phi(\vx;\vbeta_k)` with `+ \sum V_{t,k}\phi`
(corresponding to `apSlack` at `-V`) while keeping `\Phi(V,\vbeta;\lambda)` negated as in lines
1077–1079 falsifies `\eqref{eq:decomposition}` on `smallConnectingNetwork` with `expRidgeBasis`. -/
theorem bellman_slack_decomposition_counterexample_plus_sign :
    let N := smallConnectingNetwork
    let βInit := smallConnectingInitBeta
    ∃ (ξ : Fin 2 → ℝ) (V : Fin 2 → Fin 1 → ℝ)
      (lam : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ),
      N.IsBinaryConsumption ∧
      N.IsValidArrivalProb ∧
      (∀ t, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p) ∧
      IsDualMassConserved N lam ∧
      xiDecomp N ξ lam + psiDecomp N 0 lam + phiDecomp N expRidgeBasis V βInit lam ≠
        ∑ t : Fin 2, ∑ p ∈ N.feasiblePairs t,
          lam t p * apSlack N 0 expRidgeBasis ξ (-V) βInit t p.1 p.2 := by
  let N := smallConnectingNetwork
  let βInit := smallConnectingInitBeta
  let lam := noopDualWeight N
  let ξ : Fin 2 → ℝ := 0
  let V : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
  have hlam0 : ∀ t, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p := fun t p _ ↦
    noopDualWeight_nonneg N t p
  have hmass : IsDualMassConserved N lam := isDualMassConserved_noopDualWeight N
  refine ⟨ξ, V, lam, smallConnectingNetwork_isBinaryConsumption,
    smallConnectingNetwork_isValidArrivalProb, hlam0, hmass, ?_⟩
  have hDecompNeg := bellman_slack_decomposition N 0 expRidgeBasis ξ (-V) βInit hlam0 hmass
  intro hFalse
  have hPhiEq : phiDecomp N expRidgeBasis V βInit lam =
      phiDecomp N expRidgeBasis (-V) βInit lam := by linarith
  have hFlow0 : ∀ t : Fin 2, flowImbalance N expRidgeBasis lam t (βInit 0) = 0 := fun t ↦ by
    rw [flowImbalance_def]
    exact restrictedFlowImbalance_noopDualWeight_eq_zero N
      N.cap_zero_mem_feasiblePairs expRidgeBasis t (βInit 0)
  rw [phiDecomp_eq_of_isDualMassConserved hmass,
    phiDecomp_eq_of_isDualMassConserved hmass] at hPhiEq
  simp only [Fin.sum_univ_one, hFlow0, mul_zero, Finset.sum_const_zero, sub_zero, V,
    ↓reduceIte, Pi.neg_apply, one_mul, neg_one_mul, neg_neg] at hPhiEq
  linarith [expRidgeBasis_pos (realVec N.cap) (βInit 0)]

/-- Erratum 3 (`Working_paper_version.tex`, Appendix B.1, lines 1281–1283): on
`smallConnectingNetwork` with positive affine baseline slopes `W_{t,i} = 2 > 0`, `K = 1` unit-norm
`smallConnectingInitBeta`, canonical `expRidgeBasis`, active row subsets `B t ⊆ feasiblePairs t`,
and an active interior monotonicity constraint `(0, 0) ∈ Bmu 1`, omitting `- ∑ W_{t,i} μ_{t,i,x}`
from `\eqref{Dmu}` (`restrictedDualObj` in place of `tightenedDualObj`) causes the dual objective
value to strictly exceed the primal objective value `apObj`, violating weak LP duality. -/
theorem tightened_dual_counterexample_without_slope_term :
    let N := smallConnectingNetwork
    let βInit := smallConnectingInitBeta
    let W : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let ψ := affineApprox (fun _ ↦ 0) W
    ∃ (B : Fin 2 → Finset ((Fin 2 → ℕ) × (Fin 3 → ℕ)))
      (Bmu : Fin 2 → Finset (Fin 2 × (Fin 2 → ℕ)))
      (ξ : Fin 2 → ℝ) (V : Fin 2 → Fin 1 → ℝ)
      (lam : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ)
      (mu : Fin 2 → Fin 2 × (Fin 2 → ℕ) → ℝ),
      N.IsBinaryConsumption ∧
      N.IsValidArrivalProb ∧
      (∀ t i, 0 < W t i) ∧
      (∀ t, B t ⊆ N.feasiblePairs t) ∧
      (∀ t, ∀ q ∈ Bmu t, q.2 ∈ N.stateSpace t ∧ q.2 q.1 < N.cap q.1) ∧
      IsTightenedAPFeasible N B Bmu ψ W expRidgeBasis ξ V βInit ∧
      IsTightenedDualFeasible N B Bmu expRidgeBasis βInit lam mu ∧
      apObj N ψ expRidgeBasis ξ V βInit <
        ψ 0 (realVec N.cap) + restrictedDualObj N B ψ lam := by
  classical
  let N := smallConnectingNetwork
  let βInit := smallConnectingInitBeta
  let W : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
  let ψ := affineApprox (fun _ ↦ 0) W
  let p0 : (Fin 2 → ℕ) × (Fin 3 → ℕ) := (N.cap, 0)
  let p1 : (Fin 2 → ℕ) × (Fin 3 → ℕ) := (0, 0)
  let q1 : Fin 2 × (Fin 2 → ℕ) := (0, 0)
  let B : Fin 2 → Finset ((Fin 2 → ℕ) × (Fin 3 → ℕ)) :=
    fun t ↦ if t = 0 then {p0} else {p1}
  let Bmu : Fin 2 → Finset (Fin 2 × (Fin 2 → ℕ)) :=
    fun t ↦ if t = 0 then ∅ else {q1}
  let lam : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ :=
    fun t p ↦ if t = 0 then (if p = p0 then 1 else 0) else (if p = p1 then 1 else 0)
  let mu : Fin 2 → Fin 2 × (Fin 2 → ℕ) → ℝ :=
    fun t q ↦ if t = 1 ∧ q = q1 then 1 + Real.exp (-1 / 2) else 0
  have hβ0 : βInit 0 0 = 1 / 2 := by
    dsimp only [βInit]; rw [smallConnectingInitBeta_apply]
    exact defaultInitBeta_smallConnecting_apply 0
  have hβ1 : βInit 0 1 = 1 / 2 := by
    dsimp only [βInit]; rw [smallConnectingInitBeta_apply]
    exact defaultInitBeta_smallConnecting_apply 1
  have hPhi0 : expRidgeBasis (realVec (0 : Fin 2 → ℕ)) (βInit 0) = 1 := by
    simp [expRidgeBasis_apply]
  have hPhiStep : expRidgeBasis (realVec (unitStep (0 : Fin 2) (0 : Fin 2 → ℕ))) (βInit 0) =
      Real.exp (-1 / 2) := by
    rw [expRidgeBasis_apply]; congr 1
    simp only [dotProduct, Fin.sum_univ_two, realVec_apply, unitStep_self,
      unitStep_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply, zero_add, hβ0, hβ1]; norm_num
  have hPhiCap : expRidgeBasis (realVec N.cap) (βInit 0) = Real.exp (-1) := by
    rw [expRidgeBasis_apply]; congr 1
    simp only [dotProduct, Fin.sum_univ_two, realVec_apply, N, smallConnectingNetwork_cap, hβ0, hβ1]
    norm_num
  have hOneSubHalfPos : 0 < 1 - Real.exp (-1 / 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let v1 : ℝ := -2 / (1 - Real.exp (-1 / 2))
  let V : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 0 else v1
  let ξ : Fin 2 → ℝ := fun t ↦
    if t = 0 then v1 * (1 - Real.exp (-1)) else v1
  have hBSub : ∀ t, B t ⊆ N.feasiblePairs t := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [B, ↓reduceIte, Finset.singleton_subset_iff]
      exact N.cap_zero_mem_feasiblePairs 0
    · have ht1 : t = 1 := by omega
      subst ht1
      simp only [B, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Finset.singleton_subset_iff]
      rw [N.mem_feasiblePairs_iff]
      refine ⟨?_, N.isFeasibleAction_zero 0⟩
      rw [N.stateSpace_of_pos (by decide)]
      exact N.zero_mem_stateGrid
  have hBmuDom : ∀ t, ∀ q ∈ Bmu t, q.2 ∈ N.stateSpace t ∧ q.2 q.1 < N.cap q.1 := by
    intro t q hq
    by_cases ht : t = 0
    · subst ht; simp [Bmu] at hq
    · have ht1 : t = 1 := by omega
      subst ht1
      simp only [Bmu, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Finset.mem_singleton] at hq
      subst hq
      refine ⟨?_, by simp [q1, N, smallConnectingNetwork_cap]⟩
      rw [N.stateSpace_of_pos (by decide)]
      exact N.zero_mem_stateGrid
  have hSlack0 : apSlack N ψ expRidgeBasis ξ V βInit 0 p0.1 p0.2 = 0 := by
    rw [apSlack_def, N.bellmanRHS_of_lt _ (by decide), smallConnecting_noArrivalProb]
    simp only [p0, Fin.val_zero, zero_add, Fin.mk_one, Fin.sum_univ_three, N.postSaleState_zero,
      N, smallConnectingNetwork_arrivalProb, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      discreteApproxValue_apply, Fin.sum_univ_one, hPhiCap, V, ξ, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), ψ, affineApprox_apply, W]
    ring
  have hSlack1 : apSlack N ψ expRidgeBasis ξ V βInit 1 p1.1 p1.2 = 0 := by
    rw [apSlack_def, N.bellmanRHS_of_not_lt _ (by decide)]
    simp only [p1, Fin.sum_univ_three, discreteApproxValue_apply, Fin.sum_univ_one, V, ξ,
      (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, ψ, affineApprox_apply, realVec_zero,
      dotProduct_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, expRidgeBasis_apply,
      neg_zero, Real.exp_zero]
    ring
  have hMono1 : monoSlack W expRidgeBasis V βInit 1 q1.1 (realVec q1.2) = 0 := by
    rw [monoSlack_def, ← realVec_unitStep]
    simp only [q1, Fin.sum_univ_one, hPhi0, hPhiStep, V, (by decide : (1 : Fin 2) ≠ 0),
      ↓reduceIte, W]
    have hmul : v1 * (1 - Real.exp (-1 / 2)) = -2 :=
      div_mul_cancel₀ (-2 : ℝ) hOneSubHalfPos.ne'
    linarith
  have hPFeas : IsTightenedAPFeasible N B Bmu ψ W expRidgeBasis ξ V βInit := by
    rw [isTightenedAPFeasible_iff, isRestrictedAPFeasible_iff]
    refine ⟨fun t p hp ↦ ?_, fun t q hq ↦ ?_⟩
    · by_cases ht : t = 0
      · subst ht; simp only [B, ↓reduceIte, Finset.mem_singleton] at hp; subst hp; simp [hSlack0]
      · have ht1 : t = 1 := by omega
        subst ht1
        simp only [B, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Finset.mem_singleton] at hp
        subst hp; simp [hSlack1]
    · by_cases ht : t = 0
      · subst ht; simp [Bmu] at hq
      · have ht1 : t = 1 := by omega
        subst ht1
        simp only [Bmu, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Finset.mem_singleton] at hq
        subst hq; simp [hMono1]
  have hMass : IsRestrictedDualMassConserved B lam := by
    rw [isRestrictedDualMassConserved_def]
    refine ⟨by simp [B, lam], fun t ht ↦ ?_⟩
    have ht1 : t = 1 := by omega
    subst ht1; simp [B, lam]
  have hDFeas : IsTightenedDualFeasible N B Bmu expRidgeBasis βInit lam mu := by
    rw [isTightenedDualFeasible_iff]
    refine ⟨fun t p _ ↦ ?_, fun t q _ ↦ ?_, hMass, fun t k ↦ ?_⟩
    · simp only [lam]; split_ifs <;> norm_num
    · simp only [mu]; split_ifs
      · positivity
      · norm_num
    · fin_cases k
      by_cases ht : t = 0
      · subst ht
        rw [adjustedFlowImbalance_def]
        have hfb0 : restrictedFlowImbalance N B expRidgeBasis lam 0 (βInit 0) = 0 :=
          restrictedFlowImbalance_zero_eq_zero_of_isRestrictedDualMassConserved N
            (fun p hp ↦ by simp [B] at hp; simp [hp, p0]) hMass expRidgeBasis (βInit 0)
        simp [hfb0, Bmu]
      · have ht1 : t = 1 := by omega
        subst ht1
        rw [adjustedFlowImbalance_def, restrictedFlowImbalance_def]
        simp only [Fin.val_one, Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, Fin.zero_eta,
          B, Bmu, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Finset.sum_singleton, lam, mu,
          true_and]
        have hexp0 : expectedNextBasis N expRidgeBasis 0 p0.1 p0.2 (βInit 0) = Real.exp (-1) := by
          rw [expectedNextBasis_def]
          have hno : N.noArrivalProb 0 = 1 / 4 := smallConnecting_noArrivalProb 0
          simp only [p0, Fin.sum_univ_three, N.postSaleState_zero, N,
            smallConnectingNetwork_arrivalProb, hno, hPhiCap]
          ring
        simp only [p1, q1, hPhi0, hPhiStep, hexp0, mul_one]
        have hsq : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]; ring
  have hGapEq := sum_mul_tightened_slack_eq_duality_gap N B Bmu ψ W expRidgeBasis ξ V βInit
    mu hMass
  have hLHS0 : (∑ t : Fin 2, ∑ p ∈ B t, lam t p * apSlack N ψ expRidgeBasis ξ V βInit t p.1 p.2) +
      (∑ t : Fin 2, ∑ q ∈ Bmu t, mu t q * monoSlack W expRidgeBasis V βInit t q.1 (realVec q.2)) =
      0 := by
    simp [Fin.sum_univ_two, B, Bmu, hSlack0, hSlack1, hMono1]
  have hAdj0 : (∑ t : Fin 2, ∑ k : Fin 1,
      V t k * adjustedFlowImbalance N B Bmu expRidgeBasis lam mu t (βInit k)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [(isTightenedDualFeasible_iff.mp hDFeas).2.2.2 t k, mul_zero]
  rw [hLHS0, hAdj0, sub_zero, tightenedDualObj_def] at hGapEq
  have hSlopePos : 0 < ∑ t : Fin 2, ∑ q ∈ Bmu t, W t q.1 * mu t q := by
    simp only [Fin.sum_univ_two, Bmu, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Finset.sum_empty,
      Finset.sum_singleton, zero_add, W, mu, true_and]
    positivity
  refine ⟨B, Bmu, ξ, V, lam, mu, smallConnectingNetwork_isBinaryConsumption,
    smallConnectingNetwork_isValidArrivalProb, fun _ _ ↦ by norm_num [W], hBSub, hBmuDom,
    hPFeas, hDFeas, by linarith⟩

end ErrataCounterexamples

end Papers.arxiv_2502_16830

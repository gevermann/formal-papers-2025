module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12199.RoutingModels
public import Papers.arxiv_2507_12199.RoutingModelsZ
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Phase Swap-Optimal Search and the Cost-of-Optimality Model `ZOPT`

This module formalizes the two-phase procedure for computing global swap-optimal Token Meeting
Problem (TMP) solutions and the symmetry-reduced single-swap-per-step integer programming model
`ZOPT` (`model:ZBOPT`) from Section 5 (`content.tex` lines 873–882) and Section 5.2 (`content.tex`
lines 961–983) of `arXiv:2507.12199v1` under standard Lean axioms.

Given a finite hardware graph `H : SimpleGraph V` and algorithm graph `A : SimpleGraph Q`, we
establish:
- the Phase-1 step-search characterization `minSwapsAt_first_feasible_iff` and
  `firstFeasibleStepSearch`, proving that scanning `t = 0, 1, ...` until `MS(H, A, t) ≠ ⊤`
  terminates at `t = MT(H, A)` (`minSteps H A`),
- the Phase-2 step-bounded dichotomy `two_phase_minSwapsAt_dichotomy` at `t* = m - 1` where
  `m = MS(H, A, MT(H, A))`: for `m ≥ 1`, infeasibility of the `(m - 1)`-step problem implies
  `MS(H, A) = m`, whereas feasibility unconditionally implies `MS(H, A, m - 1) = MS(H, A)`,
- the `ZOPT` integer programming model `IsFeasibleZOPT` and swap-indicator objective
  `zoptSwapCount` (Eqs. (8a)–(8f)), enforcing `IsFeasibleZIEQ`, at most one swap per step
  (`∑_{p, (i,j) ∈ \bar{E}} x^t_{pij} = 2 s_t`), trailing empty-step ordering (`s_{t+1} ≤ s_t`),
  active-step gate gating (`z^{t+1}_{pq} ≤ s_t`), and binary indicators (`s_t ∈ {0, 1}`),
- completeness (`IsFeasibleZOPT.exists_solution`), single-swap step decomposition and soundness
  (`Solution.exists_isFeasibleZOPT`) for every solution with `S.numSwaps ≤ T - 1`, exact
  feasibility (`exists_isFeasibleZOPT_iff_minSwaps_le`), optimal value (`iInf_isFeasibleZOPT_eq`),
  the two-phase `ZIEQ + ZOPT` optimality theorem (`two_phase_zopt_optimality`), and a concrete
  non-vacuity witness on `SimpleGraph.pathGraph 3`.

## Main declarations

- `Papers.arxiv_2507_12199.minSwapsAt_first_feasible_iff`, `firstFeasibleStepSearch`,
  `firstFeasibleStepSearch_spec`, `firstFeasibleStepSearch_coe_eq_minSteps`,
  `minSwaps_eq_zero_of_minSwapsAt_eq_zero`, `two_phase_minSwapsAt_dichotomy`.
- `Papers.arxiv_2507_12199.zoptSwapCount`, `IsFeasibleZOPT`, `IsFeasibleZOPT.toZIEQ`,
  `IsFeasibleZOPT.zoptSwapCount_eq_networkFlowSwapCount`, `IsFeasibleZOPT.zoptSwapCount_le`,
  `IsFeasibleZOPT.exists_solution`, `Solution.exists_isFeasibleZOPT`.
- `Papers.arxiv_2507_12199.exists_isFeasibleZOPT_iff_minSwaps_le`,
  `iInf_isFeasibleZOPT_eq_minSwaps_of_le`, `iInf_isFeasibleZOPT_eq`,
  `two_phase_zopt_optimality`, `zopt_pathGraph_three_witness`.

## Source correspondence

- Two-phase swap-optimal procedure (`sec:computational`, `content.tex` lines 873–882, and
  `sec:costofoptimality`, `content.tex` lines 962–965): `minSwapsAt_first_feasible_iff`,
  `firstFeasibleStepSearch`, `firstFeasibleStepSearch_coe_eq_minSteps`,
  `two_phase_minSwapsAt_dichotomy`.
- Model `ZOPT` (`model:ZBOPT`, Eqs. (8a)–(8f), `content.tex` lines 968–983): `zoptSwapCount`,
  `IsFeasibleZOPT`, `IsFeasibleZOPT.exists_solution`, `Solution.exists_isFeasibleZOPT`,
  `exists_isFeasibleZOPT_iff_minSwaps_le`, `iInf_isFeasibleZOPT_eq_minSwaps_of_le`,
  `two_phase_zopt_optimality`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

/-! ### Phase 1 & Phase 2 Step-Bounded Swap-Optimality Procedure -/

section TwoPhaseSearch

variable {V Q : Type*}

/-- **First-Feasible Step Characterization**: a step count `t : ℕ` is the earliest budget with
`MS(H, A, t) ≠ ⊤` if and only if `MT(H, A) = t`. -/
theorem minSwapsAt_first_feasible_iff (H : SimpleGraph V) (A : SimpleGraph Q) (t : ℕ) :
    (minSwapsAt H A t ≠ ⊤ ∧ ∀ u < t, minSwapsAt H A u = ⊤) ↔
      minSteps H A = (t : ℕ∞) := by
  constructor
  · rintro ⟨hne, hprev⟩
    have hle : minSteps H A ≤ (t : ℕ∞) := minSwapsAt_ne_top_iff_minSteps_le.mp hne
    have hmt_ne : minSteps H A ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle
    obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp hmt_ne
    have hut : u ≤ t := Nat.cast_le.mp (hu ▸ hle)
    rcases eq_or_lt_of_le hut with rfl | hlt
    · exact hu.symm
    · exact False.elim ((minSwapsAt_ne_top_iff_minSteps_le.mpr hu.symm.le) (hprev u hlt))
  · intro ht
    exact ⟨minSwapsAt_ne_top_iff_minSteps_le.mpr ht.le,
      fun u hu ↦ minSwapsAt_eq_top_of_lt_minSteps (ht ▸ Nat.cast_lt.mpr hu)⟩

/-- Whenever `(H, A)` is feasible, some step count `t` satisfies `MS(H, A, t) ≠ ⊤`. -/
theorem exists_minSwapsAt_ne_top (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) : ∃ t : ℕ, minSwapsAt H A t ≠ ⊤ := by
  obtain ⟨S⟩ := h
  exact ⟨S.numSteps, minSwapsAt_ne_top_iff_minSteps_le.mpr S.minSteps_le⟩

/-- Phase-1 step search scanning `t = 0, 1, ...` until `MS(H, A, t) ≠ ⊤`. -/
noncomputable def firstFeasibleStepSearch (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_minSwapsAt_ne_top H A h)

theorem firstFeasibleStepSearch_def (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) :
    firstFeasibleStepSearch H A h =
      @Nat.find _ (Classical.decPred _) (exists_minSwapsAt_ne_top H A h) := by rfl

theorem firstFeasibleStepSearch_spec (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) :
    minSwapsAt H A (firstFeasibleStepSearch H A h) ≠ ⊤ := by
  rw [firstFeasibleStepSearch_def]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_minSwapsAt_ne_top H A h)

/-- Phase-1 search terminates at `MT(H, A)`. -/
@[simp, grind =]
theorem firstFeasibleStepSearch_coe_eq_minSteps (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) :
    (firstFeasibleStepSearch H A h : ℕ∞) = minSteps H A := by
  symm
  refine (minSwapsAt_first_feasible_iff H A (firstFeasibleStepSearch H A h)).mp
    ⟨firstFeasibleStepSearch_spec H A h, fun u hu ↦ ?_⟩
  rw [firstFeasibleStepSearch_def] at hu
  exact not_not.mp (@Nat.find_min _ (Classical.decPred _) (exists_minSwapsAt_ne_top H A h) u hu)

/-- If `MS(H, A, t) = 0` at any step budget `t`, then `MS(H, A) = 0`. -/
theorem minSwaps_eq_zero_of_minSwapsAt_eq_zero {H : SimpleGraph V} {A : SimpleGraph Q}
    {t : ℕ} (h0 : minSwapsAt H A t = 0) : minSwaps H A = 0 :=
  le_bot_iff.mp ((minSwaps_le_minSwapsAt H A t).trans_eq h0)

/-- **Phase-2 Step-Bounded Dichotomy**: let `mt = MT(H, A)` and `m = MS(H, A, mt)` with `1 ≤ m`.
At the test step budget `t* = m - 1`:
1. If `MS(H, A, m - 1) = ⊤` (infeasible), then `MS(H, A) = m` (and `mt = m`).
2. If `MS(H, A, m - 1) ≠ ⊤` (feasible), then `MS(H, A, m - 1) = MS(H, A)`, so every optimal
   `(m - 1)`-step solution is globally swap-optimal. -/
theorem two_phase_minSwapsAt_dichotomy {H : SimpleGraph V} {A : SimpleGraph Q}
    {mt m : ℕ} (hmt : minSteps H A = (mt : ℕ∞)) (hm : minSwapsAt H A mt = (m : ℕ∞))
    (hm_pos : 1 ≤ m) :
    (minSwapsAt H A (m - 1) = ⊤ → minSwaps H A = (m : ℕ∞) ∧ mt = m) ∧
    (minSwapsAt H A (m - 1) ≠ ⊤ → minSwapsAt H A (m - 1) = minSwaps H A) := by
  have hms_le_m : minSwaps H A ≤ (m : ℕ∞) := (minSwaps_le_minSwapsAt H A mt).trans_eq hm
  have hmt_le_ms : (mt : ℕ∞) ≤ minSwaps H A := hmt ▸ minSteps_le_minSwaps H A
  have hmt_le_m : mt ≤ m := Nat.cast_le.mp (hmt_le_ms.trans hms_le_m)
  refine ⟨fun htop ↦ ?_, fun hfeas ↦ ?_⟩
  · have hnot_le : ¬ minSteps H A ≤ ((m - 1 : ℕ) : ℕ∞) := fun hle ↦
      minSwapsAt_ne_top_iff_minSteps_le.mpr hle htop
    rw [hmt, Nat.cast_le] at hnot_le
    have hmt_eq : mt = m := by omega
    subst hmt_eq
    exact ⟨le_antisymm hms_le_m hmt_le_ms, rfl⟩
  · have hmt_le_m1 : mt ≤ m - 1 :=
      Nat.cast_le.mp (hmt ▸ minSwapsAt_ne_top_iff_minSteps_le.mp hfeas)
    obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hms_le_m)
    have hsm : s ≤ m := Nat.cast_le.mp (hs ▸ hms_le_m)
    by_cases hsm1 : s ≤ m - 1
    · exact minSwapsAt_eq_minSwaps_of_ge hs.symm hsm1
    · have hse : s = m := by omega
      apply le_antisymm
      · exact (minSwapsAt_anti H A hmt_le_m1).trans_eq (hm.trans (hse ▸ hs))
      · exact minSwaps_le_minSwapsAt H A (m - 1)

end TwoPhaseSearch

/-! ### Cost-of-Optimality Integer Programming Model `ZOPT` (`model:ZBOPT`) -/

section ZOPTModel

/-- Swap-indicator objective `∑_{t=1}^{T-1} s_t` of model `ZOPT` (`model:ZBOPT`, Eq. (8a)). -/
def zoptSwapCount {T : ℕ} (s : Fin (T - 1) → ℤ) : ℕ :=
  ∑ t : Fin (T - 1), (s t).toNat

theorem zoptSwapCount_def {T : ℕ} (s : Fin (T - 1) → ℤ) :
    zoptSwapCount s = ∑ t : Fin (T - 1), (s t).toNat := by rfl

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]

/-- Feasibility predicate for the symmetry-reduced single-swap-per-step model `ZOPT`
(`model:ZBOPT`, Eqs. (8b)–(8f)) over horizon `T` (`T - 1` swap steps). -/
def IsFeasibleZOPT (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (z : Fin T → Q → Q → ℤ) (s : Fin (T - 1) → ℤ) : Prop :=
  IsFeasibleZIEQ H A T w x z ∧
  (∀ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2 = 2 * s t) ∧
  (∀ t : Fin (T - 2), s ⟨t.1 + 1, by omega⟩ ≤ s ⟨t.1, by omega⟩) ∧
  (∀ (t : Fin (T - 1)) (p q : Q), A.Adj p q → z ⟨t.1 + 1, by omega⟩ p q ≤ s t) ∧
  (∀ t : Fin (T - 1), s t = 0 ∨ s t = 1)

theorem isFeasibleZOPT_def (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (z : Fin T → Q → Q → ℤ) (s : Fin (T - 1) → ℤ) :
    IsFeasibleZOPT H A T w x z s =
      (IsFeasibleZIEQ H A T w x z ∧
       (∀ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2 = 2 * s t) ∧
       (∀ t : Fin (T - 2), s ⟨t.1 + 1, by omega⟩ ≤ s ⟨t.1, by omega⟩) ∧
       (∀ (t : Fin (T - 1)) (p q : Q), A.Adj p q → z ⟨t.1 + 1, by omega⟩ p q ≤ s t) ∧
       (∀ t : Fin (T - 1), s t = 0 ∨ s t = 1)) := by rfl

@[simp, grind =]
theorem isFeasibleZOPT_iff {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} {s : Fin (T - 1) → ℤ} :
    IsFeasibleZOPT H A T w x z s ↔
      IsFeasibleZIEQ H A T w x z ∧
      (∀ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2 = 2 * s t) ∧
      (∀ t : Fin (T - 2), s ⟨t.1 + 1, by omega⟩ ≤ s ⟨t.1, by omega⟩) ∧
      (∀ (t : Fin (T - 1)) (p q : Q), A.Adj p q → z ⟨t.1 + 1, by omega⟩ p q ≤ s t) ∧
      (∀ t : Fin (T - 1), s t = 0 ∨ s t = 1) := by rfl

theorem IsFeasibleZOPT.toZIEQ {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} {s : Fin (T - 1) → ℤ}
    (h : IsFeasibleZOPT H A T w x z s) : IsFeasibleZIEQ H A T w x z :=
  h.1

/-- On any feasible `(w, x, z, s)` of `ZOPT` (`1 ≤ T`), `zoptSwapCount s` equals
`networkFlowSwapCount H T x`. -/
theorem IsFeasibleZOPT.zoptSwapCount_eq_networkFlowSwapCount
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ} (hT : 1 ≤ T)
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} {s : Fin (T - 1) → ℤ}
    (h : IsFeasibleZOPT H A T w x z s) :
    zoptSwapCount s = networkFlowSwapCount H T x := by
  rcases isFeasibleZOPT_iff.mp h with ⟨hzieq, honeswap, _, _, hsbin⟩
  have hflow := (sum_directedEdges_eq_two_mul_networkFlowSwapCount hT
    (isFeasibleZIEQ_iff.mp hzieq).1).2.2
  have hsum_s : ∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2 =
      2 * (zoptSwapCount s : ℤ) := by
    simp_rw [honeswap, ← Finset.mul_sum, zoptSwapCount_def, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases hsbin t with h0 | h1
    · simp [h0]
    · simp [h1]
  have heq_int : 2 * (zoptSwapCount s : ℤ) = 2 * (networkFlowSwapCount H T x : ℤ) :=
    hsum_s.symm.trans hflow
  omega

/-- Every feasible `(w, x, z, s)` of `ZOPT` performs at most `T - 1` total swaps. -/
theorem IsFeasibleZOPT.zoptSwapCount_le
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} {s : Fin (T - 1) → ℤ}
    (h : IsFeasibleZOPT H A T w x z s) :
    zoptSwapCount s ≤ T - 1 := by
  have hsbin := (isFeasibleZOPT_iff.mp h).2.2.2.2
  rw [zoptSwapCount_def]
  calc ∑ t : Fin (T - 1), (s t).toNat
      ≤ ∑ _t : Fin (T - 1), 1 := Finset.sum_le_sum fun t _ ↦ by
        rcases hsbin t with h0 | h1
        · simp [h0]
        · simp [h1]
    _ = T - 1 := by simp

/-- **Completeness of `ZOPT`**: every feasible `(w, x, z, s)` of `IsFeasibleZOPT H A T` (`1 ≤ T`)
induces a TMP solution `S : Solution H A` with `S.numSteps = T - 1` and
`S.numSwaps = zoptSwapCount s ≤ T - 1`. -/
theorem IsFeasibleZOPT.exists_solution
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ} (hT : 1 ≤ T)
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} {s : Fin (T - 1) → ℤ}
    (h : IsFeasibleZOPT H A T w x z s) :
    ∃ S : Solution H A,
      S.numSteps = T - 1 ∧ S.numSwaps = zoptSwapCount s ∧ S.numSwaps ≤ T - 1 := by
  obtain ⟨S, hsteps, hswaps, _⟩ := h.toZIEQ.exists_solution hT
  have heq := h.zoptSwapCount_eq_networkFlowSwapCount hT
  exact ⟨S, hsteps, hswaps.trans heq.symm, (hswaps.trans heq.symm).trans_le h.zoptSwapCount_le⟩

private theorem exists_singleton_matchings_of_isMatchingSet {V' Q' : Type*}
    {H : SimpleGraph V'} {M : Finset (Sym2 V')} (hM : IsMatchingSet H M) :
    ∃ L : List (Finset (Sym2 V')),
      L.length = M.card ∧
      (∀ A' ∈ L, IsMatchingSet H A' ∧ A'.card = 1) ∧
      (∀ f₁ : Q' ≃ V', stepBijection f₁ L L.length = f₁.trans (matchingPerm M)) := by
  induction M using Finset.cons_induction with
  | empty =>
    exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
      fun f₁ ↦ by ext q; simp⟩
  | cons e M' he ih =>
    have hM' : IsMatchingSet H M' := hM.subset (Finset.subset_cons he)
    have he_match : IsMatchingSet H {e} := hM.subset
      (Finset.singleton_subset_iff.mpr (Finset.mem_cons_self e M'))
    obtain ⟨L', hlen', hall', hbij'⟩ := ih hM'
    refine ⟨L' ++ [{e}], by simp [hlen'], ?_, fun f₁ ↦ ?_⟩
    · intro A' hA'
      rcases List.mem_append.mp hA' with hA' | hA'
      · exact hall' A' hA'
      · rw [List.mem_singleton.mp hA']
        exact ⟨he_match, Finset.card_singleton e⟩
    · have hlen_append : (L' ++ [{e}]).length = L'.length + 1 := by simp
      rw [hlen_append, stepBijection_append_add, hbij' f₁]
      simp only [stepBijection_cons_succ, stepBijection_zero, matchingPerm_singleton]
      ext q
      simp only [Equiv.trans_apply]
      rw [matchingPerm_eq_prod_swap hM, Finset.noncommProd_cons, Equiv.Perm.coe_mul,
        Function.comp_apply, ← matchingPerm_eq_prod_swap hM']

private theorem exists_singleton_matchings_list {V' Q' : Type*}
    {H : SimpleGraph V'} (Ms : List (Finset (Sym2 V')))
    (hMs : ∀ M ∈ Ms, IsMatchingSet H M) :
    ∃ L₁ : List (Finset (Sym2 V')),
      L₁.length = (Ms.map Finset.card).sum ∧
      (∀ A' ∈ L₁, IsMatchingSet H A' ∧ A'.card = 1) ∧
      (∀ (f₁ : Q' ≃ V') (u : ℕ), u ≤ Ms.length →
        ∃ r ≤ L₁.length, stepBijection f₁ L₁ r = stepBijection f₁ Ms u) := by
  induction Ms with
  | nil =>
    refine ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun f₁ u hu ↦ ?_⟩
    have hu0 : u = 0 := Nat.le_zero.mp hu
    subst hu0
    exact ⟨0, le_rfl, rfl⟩
  | cons M Ms' ih =>
    have hM : IsMatchingSet H M := hMs M List.mem_cons_self
    obtain ⟨LM, hlenM, hallM, hbijM⟩ :=
      exists_singleton_matchings_of_isMatchingSet (Q' := Q') hM
    obtain ⟨LMs, hlenMs, hallMs, hbijMs⟩ :=
      ih fun M' hM' ↦ hMs M' (List.mem_cons_of_mem M hM')
    refine ⟨LM ++ LMs, by simp [hlenM, hlenMs], ?_, fun f₁ u hu ↦ ?_⟩
    · intro A' hA'
      rcases List.mem_append.mp hA' with hA' | hA'
      · exact hallM A' hA'
      · exact hallMs A' hA'
    · cases u with
      | zero =>
        exact ⟨0, Nat.zero_le _, by simp⟩
      | succ u' =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hu
        obtain ⟨r', hr', heq'⟩ := hbijMs (f₁.trans (matchingPerm M)) u' hu
        refine ⟨LM.length + r', by simp; omega, ?_⟩
        rw [stepBijection_append_add, hbijM f₁, stepBijection_cons_succ, heq']

/-- **Soundness of `ZOPT`**: every TMP solution `S : Solution H A` with `S.numSwaps ≤ T - 1`
(`1 ≤ T`) can be expanded into single-swap steps followed by trailing empty steps, inducing a
feasible point `(w, x, z, s)` of `IsFeasibleZOPT H A T` with `zoptSwapCount s = S.numSwaps`. -/
theorem Solution.exists_isFeasibleZOPT
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hT : 1 ≤ T) (hswaps_le : S.numSwaps ≤ T - 1) :
    ∃ (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
      (z : Fin T → Q → Q → ℤ) (s : Fin (T - 1) → ℤ),
      IsFeasibleZOPT H A T w x z s ∧ zoptSwapCount s = S.numSwaps := by
  set k := S.numSwaps
  obtain ⟨L₁, hlen₁, hall₁, hreach⟩ :=
    exists_singleton_matchings_list (Q' := Q) S.matchings S.isMatching
  have hk_len : L₁.length = k := hlen₁.trans S.numSwaps_def.symm
  let L : List (Finset (Sym2 V)) := L₁ ++ List.replicate (T - 1 - k) ∅
  have hL_len : L.length = T - 1 := by simp [L, hk_len]; omega
  have hL_match : ∀ M ∈ L, IsMatchingSet H M := by
    intro M hM
    rcases List.mem_append.mp hM with hM | hM
    · exact (hall₁ M hM).1
    · rw [(List.mem_replicate.mp hM).2]; exact isMatchingSet_empty H
  have hgate_k : ∀ {p q : Q}, A.Adj p q →
      ∃ r ≤ k, H.Adj (stepBijection S.init L r p) (stepBijection S.init L r q) := by
    intro p q hpq
    obtain ⟨u, hu, hadj⟩ := S.adj_cond hpq
    obtain ⟨r, hr, heq⟩ := hreach S.init u (S.numSteps_def ▸ hu)
    refine ⟨r, hk_len ▸ hr, ?_⟩
    simpa [L, stepBijection_append_replicate_empty, heq] using hadj
  let S₁ : Solution H A :=
    { init := S.init
      matchings := L
      isMatching := hL_match
      adj_cond := fun p q hpq ↦ by
        obtain ⟨r, hr, hadj⟩ := hgate_k hpq
        exact ⟨r, by omega, hadj⟩ }
  have hS₁_steps : S₁.numSteps = T - 1 := S₁.numSteps_def.trans hL_len
  obtain ⟨w, x, hnf, _, hw, hx_step⟩ := S₁.exists_isFeasibleNetworkFlow_spec hT hS₁_steps
  have hb : IsFeasibleFlowBackbone H T w x := (isFeasibleNetworkFlow_iff.mp hnf).1
  let s : Fin (T - 1) → ℤ := fun t ↦ if t.1 < k then 1 else 0
  let z : Fin T → Q → Q → ℤ := fun t p q ↦
    if t.1 ≤ k ∧ H.Adj (stepBijection S.init L t.1 p) (stepBijection S.init L t.1 q)
    then 1 else 0
  have hzbin : ∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1 := by
    intro t p q _
    dsimp only [z]
    split_ifs <;> simp
  have hz_nn : ∀ (t : Fin T) (p q : Q), 0 ≤ z t p q := by
    intro t p q
    dsimp only [z]
    split_ifs <;> omega
  have hgate_z : ∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q := by
    intro p q hpq
    obtain ⟨r, hr, hadj⟩ := hgate_k hpq
    let t₀ : Fin T := ⟨r, by omega⟩
    have ht₀ : z t₀ p q = 1 := ite_eq_left ⟨hr, hadj⟩
    calc (1 : ℤ) = z t₀ p q := ht₀.symm
      _ ≤ ∑ t : Fin T, z t p q :=
          Finset.single_le_sum (fun t _ ↦ hz_nn t p q) (Finset.mem_univ t₀)
  have hle_bilin : ∀ (t : Fin T) (p q : Q), A.Adj p q →
      z t p q ≤ ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2 := by
    intro t p q _
    have hnn_term : ∀ ij ∈ directedEdges H, 0 ≤ w t p ij.1 * w t q ij.2 := by
      intro ij _
      rw [hw, hw]
      split_ifs <;> norm_num
    dsimp only [z]
    split_ifs with hcond
    · let ij₀ : V × V :=
        (stepBijection S.init L t.1 p, stepBijection S.init L t.1 q)
      have hij₀ : ij₀ ∈ directedEdges H := mem_directedEdges_iff.mpr hcond.2
      calc (1 : ℤ) = w t p ij₀.1 * w t q ij₀.2 := by simp [hw, S₁, ij₀]
        _ ≤ ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2 :=
            Finset.single_le_sum hnn_term hij₀
    · exact Finset.sum_nonneg hnn_term
  have hzieq : IsFeasibleZIEQ H A T w x z :=
    isFeasibleZIEQ_of_backbone_of_le_bilinear hb hgate_z hzbin hle_bilin
  refine ⟨w, x, z, s, isFeasibleZOPT_iff.mpr ⟨hzieq, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    have hlt : t.1 < S₁.matchings.length := by simp [S₁, hL_len]
    rw [hx_step t hlt]
    dsimp only [S₁, L, s]
    by_cases htk : t.1 < k
    · have hlt₁ : t.1 < L₁.length := hk_len ▸ htk
      have hget : (L₁ ++ List.replicate (T - 1 - k) ∅)[t.1]'hlt = L₁[t.1] :=
        List.getElem_append_left hlt₁
      have hc1 : (L₁[t.1]'hlt₁).card = 1 := (hall₁ _ (List.getElem_mem _)).2
      simp [htk, hget, hc1]
    · have hge₁ : L₁.length ≤ t.1 := hk_len ▸ Nat.not_lt.mp htk
      have hget : (L₁ ++ List.replicate (T - 1 - k) ∅)[t.1]'hlt = ∅ := by
        rw [List.getElem_append_right hge₁, List.getElem_replicate]
      simp [htk, hget]
  · intro t
    dsimp only [s]
    split_ifs <;> omega
  · intro t p q _
    dsimp only [z, s]
    split_ifs with hz1 htk <;> omega
  · intro t
    dsimp only [s]
    split_ifs <;> simp
  · rw [zoptSwapCount_def]
    have hcongr : ∑ t : Fin (T - 1), (s t).toNat =
        ∑ t : Fin (T - 1), if t.1 < k then 1 else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [s]
      split_ifs <;> simp
    rw [hcongr, Finset.sum_boole, Nat.cast_id]
    have hcard_eq :
        (Finset.univ.filter fun t : Fin (T - 1) ↦ t.1 < k).card =
          (Finset.range k).card := by
      refine Finset.card_bij (fun t _ ↦ t.1)
        (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
    rw [hcard_eq, Finset.card_range]

/-- **Feasibility Characterization of `ZOPT`**: for `1 ≤ T`, `IsFeasibleZOPT H A T` is feasible if
and only if `minSwaps H A ≤ T - 1`. -/
theorem exists_isFeasibleZOPT_iff_minSwaps_le
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (∃ w x z s, IsFeasibleZOPT H A T w x z s) ↔ minSwaps H A ≤ ((T - 1 : ℕ) : ℕ∞) := by
  constructor
  · rintro ⟨w, x, z, s, h⟩
    obtain ⟨S, _, _, hle⟩ := h.exists_solution hT
    exact S.minSwaps_le.trans (Nat.cast_le.mpr hle)
  · intro hle
    have hne_top : minSwaps H A ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (T - 1)) hle
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
    obtain ⟨⟨S, hS⟩, _⟩ := minSwaps_eq_natCast_iff.mp hk.symm
    have hSk : S.numSwaps ≤ T - 1 := Nat.cast_le.mp (hS ▸ hk ▸ hle)
    obtain ⟨w, x, z, s, hzopt, _⟩ := S.exists_isFeasibleZOPT hT hSk
    exact ⟨w, x, z, s, hzopt⟩

/-- Whenever `minSwaps H A ≤ T - 1` (`1 ≤ T`), minimizing `zoptSwapCount` over `IsFeasibleZOPT`
equals `minSwaps H A`. -/
theorem iInf_isFeasibleZOPT_eq_minSwaps_of_le
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T)
    (hle : minSwaps H A ≤ ((T - 1 : ℕ) : ℕ∞)) :
    (⨅ wxzs : {wxzs : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) × (Fin (T - 1) → ℤ) //
        IsFeasibleZOPT H A T wxzs.1 wxzs.2.1 wxzs.2.2.1 wxzs.2.2.2},
      (zoptSwapCount wxzs.1.2.2.2 : ℕ∞)) = minSwaps H A := by
  apply le_antisymm
  · have hne_top : minSwaps H A ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (T - 1)) hle
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
    obtain ⟨⟨S, hS⟩, _⟩ := minSwaps_eq_natCast_iff.mp hk.symm
    have hSk : S.numSwaps ≤ T - 1 := Nat.cast_le.mp (hS ▸ hk ▸ hle)
    obtain ⟨w, x, z, s, hzopt, hsc⟩ := S.exists_isFeasibleZOPT hT hSk
    exact (iInf_le (fun wxzs : {wxzs : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) × (Fin (T - 1) → ℤ) //
        IsFeasibleZOPT H A T wxzs.1 wxzs.2.1 wxzs.2.2.1 wxzs.2.2.2} ↦
      (zoptSwapCount wxzs.1.2.2.2 : ℕ∞)) ⟨(w, x, z, s), hzopt⟩).trans_eq
      (by rw [hsc, hS, hk])
  · refine le_iInf fun wxzs ↦ ?_
    obtain ⟨S, _, hsw, _⟩ := wxzs.2.exists_solution hT
    rw [← hsw]
    exact S.minSwaps_le

/-- Complete value formula for `ZOPT` at any horizon `1 ≤ T`: equals `minSwaps H A` when
`minSwaps H A ≤ T - 1`, and `⊤` (infeasible) otherwise. -/
theorem iInf_isFeasibleZOPT_eq
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (⨅ wxzs : {wxzs : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) × (Fin (T - 1) → ℤ) //
        IsFeasibleZOPT H A T wxzs.1 wxzs.2.1 wxzs.2.2.1 wxzs.2.2.2},
      (zoptSwapCount wxzs.1.2.2.2 : ℕ∞)) =
      if minSwaps H A ≤ ((T - 1 : ℕ) : ℕ∞) then minSwaps H A else ⊤ := by
  split_ifs with hle
  · exact iInf_isFeasibleZOPT_eq_minSwaps_of_le H A hT hle
  · have hempty : IsEmpty {wxzs : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) × (Fin (T - 1) → ℤ) //
        IsFeasibleZOPT H A T wxzs.1 wxzs.2.1 wxzs.2.2.1 wxzs.2.2.2} :=
      ⟨fun wxzs ↦ hle ((exists_isFeasibleZOPT_iff_minSwaps_le H A hT).mp
        ⟨wxzs.1.1, wxzs.1.2.1, wxzs.1.2.2.1, wxzs.1.2.2.2, wxzs.2⟩)⟩
    exact iInf_of_empty _

/-- **Two-Phase `ZIEQ + ZOPT` Optimality Theorem**: let `mt = MT(H, A)` and `m = MS(H, A, mt)` with
`1 ≤ m`. Solving `ZOPT` at horizon `T = m` (`m - 1` swap steps) decides and computes global swap
optimality:
1. `ZOPT` at `T = m` is infeasible if and only if `MS(H, A) = m`.
2. `ZOPT` at `T = m` is feasible if and only if `MS(H, A) < m`, and when feasible its minimum
   objective equals `MS(H, A)`. -/
theorem two_phase_zopt_optimality
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q)
    {mt m : ℕ} (_hmt : minSteps H A = (mt : ℕ∞)) (hm : minSwapsAt H A mt = (m : ℕ∞))
    (hm_pos : 1 ≤ m) :
    ((¬ ∃ w x z s, IsFeasibleZOPT H A m w x z s) ↔ minSwaps H A = (m : ℕ∞)) ∧
    ((∃ w x z s, IsFeasibleZOPT H A m w x z s) ↔ minSwaps H A < (m : ℕ∞)) ∧
    ((∃ w x z s, IsFeasibleZOPT H A m w x z s) →
      (⨅ wxzs : {wxzs : (Fin m → Q → V → ℤ) × (Fin (m - 1) → Q → V → V → ℤ) ×
          (Fin m → Q → Q → ℤ) × (Fin (m - 1) → ℤ) //
          IsFeasibleZOPT H A m wxzs.1 wxzs.2.1 wxzs.2.2.1 wxzs.2.2.2},
        (zoptSwapCount wxzs.1.2.2.2 : ℕ∞)) = minSwaps H A) := by
  have hms_le_m : minSwaps H A ≤ (m : ℕ∞) := (minSwaps_le_minSwapsAt H A mt).trans_eq hm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hms_le_m)
  have hkm : k ≤ m := Nat.cast_le.mp (hk ▸ hms_le_m)
  have hfeas_iff := exists_isFeasibleZOPT_iff_minSwaps_le H A hm_pos
  refine ⟨?_, ?_, fun hfeas ↦
    iInf_isFeasibleZOPT_eq_minSwaps_of_le H A hm_pos (hfeas_iff.mp hfeas)⟩
  · rw [hfeas_iff, ← hk, Nat.cast_le, Nat.cast_inj]
    omega
  · rw [hfeas_iff, ← hk, Nat.cast_le, Nat.cast_lt]
    omega

end ZOPTModel

/-! ### Non-Vacuity Witness on `SimpleGraph.pathGraph 3` -/

section NonVacuity

/-- Non-vacuity witness on `H = SimpleGraph.pathGraph 3` and `A = ⊤ : SimpleGraph (Fin 3)`:
`ZOPT` is infeasible at horizon `T = 1` (`0` steps, certifying `MS(P_3, K_3) > 0`) and feasible at
horizon `T = 2` (`1` step) with `zoptSwapCount = 1 = MS(P_3, K_3)`. -/
theorem zopt_pathGraph_three_witness :
    let H := SimpleGraph.pathGraph 3
    let A := (⊤ : SimpleGraph (Fin 3))
    (¬ ∃ w x z s, IsFeasibleZOPT H A 1 w x z s) ∧
      ∃ w x z s, IsFeasibleZOPT H A 2 w x z s ∧ zoptSwapCount s = 1 := by
  dsimp only
  set H := SimpleGraph.pathGraph 3
  set A := (⊤ : SimpleGraph (Fin 3))
  have hadj01 : H.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hadj12 : H.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hnot_sub : ¬ A.IsContained H := by
    rintro ⟨e⟩
    have h01 : H.Adj (e 0) (e 1) := e.toHom.map_adj (by decide : A.Adj 0 1)
    have h12 : H.Adj (e 1) (e 2) := e.toHom.map_adj (by decide : A.Adj 1 2)
    have h02 : H.Adj (e 0) (e 2) := e.toHom.map_adj (by decide : A.Adj 0 2)
    simp only [H, SimpleGraph.pathGraph_adj] at h01 h12 h02
    omega
  have hms_ne_zero : minSwaps H A ≠ 0 := fun h0 ↦
    hnot_sub ((minSwaps_eq_zero_iff_isContained H A rfl).mp h0)
  have hinfeas : ¬ ∃ w x z s, IsFeasibleZOPT H A 1 w x z s := by
    intro hfeas
    have hle := (exists_isFeasibleZOPT_iff_minSwaps_le H A (le_refl 1)).mp hfeas
    exact hms_ne_zero (le_bot_iff.mp (by simpa using hle))
  have hM : IsMatchingSet H {s((0 : Fin 3), 1)} := by
    rw [isMatchingSet_iff]
    exact ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact H.mem_edgeSet.mpr hadj01,
      fun e₁ he₁ e₂ he₂ hne ↦ absurd ((Finset.mem_singleton.mp he₁).trans
        (Finset.mem_singleton.mp he₂).symm) hne⟩
  let S : Solution H A :=
    { init := Equiv.refl (Fin 3)
      matchings := [{s((0 : Fin 3), 1)}]
      isMatching := fun M hm ↦ by rw [List.mem_singleton.mp hm]; exact hM
      adj_cond := fun p q hpq ↦ by
        have hstep1 (r : Fin 3) :
            stepBijection (Equiv.refl (Fin 3)) [{s((0 : Fin 3), 1)}] 1 r =
              matchingPerm ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) r := by
          rw [stepBijection_cons_succ, stepBijection_zero, Equiv.refl_trans]
        have hm0 : matchingPerm ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) 0 = 1 :=
          matchingPerm_apply_of_mem hM (Finset.mem_singleton_self _)
        have hm2 : matchingPerm ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) 2 = 2 :=
          matchingPerm_apply_of_not_mem hM fun w hw ↦ by
            have := Sym2.eq_iff.mp (Finset.mem_singleton.mp hw)
            omega
        fin_cases p <;> fin_cases q
        · exact False.elim (hpq rfl)
        · exact ⟨0, by simp, by simpa using hadj01⟩
        · refine ⟨1, by simp, ?_⟩
          rw [hstep1, hstep1]
          change H.Adj (matchingPerm {s(0, 1)} 0) (matchingPerm {s(0, 1)} 2)
          rw [hm0, hm2]; exact hadj12
        · exact ⟨0, by simp, by simpa using hadj01.symm⟩
        · exact False.elim (hpq rfl)
        · exact ⟨0, by simp, by simpa using hadj12⟩
        · refine ⟨1, by simp, ?_⟩
          rw [hstep1, hstep1]
          change H.Adj (matchingPerm {s(0, 1)} 2) (matchingPerm {s(0, 1)} 0)
          rw [hm0, hm2]; exact hadj12.symm
        · exact ⟨0, by simp, by simpa using hadj12.symm⟩
        · exact False.elim (hpq rfl) }
  have hS_swaps : S.numSwaps = 1 := by simp [S, Solution.numSwaps_def]
  obtain ⟨w, x, z, s, hzopt, hsc⟩ :=
    S.exists_isFeasibleZOPT (T := 2) (by decide) (by rw [hS_swaps])
  exact ⟨hinfeas, w, x, z, s, hzopt, hsc.trans hS_swaps⟩

end NonVacuity

end Papers.arxiv_2507_12199

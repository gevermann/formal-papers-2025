module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Hemmati, Yonas Ayalew, Ahmad
   Mohammadi, Reza Ahmari, Parham Kebria, Abdollah Homaifar, Mehrdad Saif, "Conflict-Free Flight
   Scheduling Using Strategic Demand Capacity Balancing for Urban Air Mobility Operations",
   arXiv:2511.11854 (v1), https://arxiv.org/abs/2511.11854v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11854.MultiAgentScheduling
public import Mathlib.Data.Fintype.Perm

/-!
# Flight Sequence Optimization and Multi-Agent Benchmarks

This module formalizes departure sequence optimization over all $N!$ flight permutations, exact
two-agent global sequence optimality, adjacent-swap invariance of sequential PCA schedules, and
four-agent intended-domain benchmark verification under standard Lean axioms.

Given $N$ constant-velocity planar flights $\vec{F}_0, \dots, \vec{F}_{N-1}$ and a candidate
departure permutation $\pi \in S_N$ (`Equiv.Perm (Fin N)`), `pcaScheduleForOrder` executes
sequential PCA in the order $\vec{F} \circ \pi$ and maps the resulting departure times back to the
original flight indices via $\pi^{-1}$. Because `sufficientHorizon` is permutation-invariant
(`sufficientHorizon_comp_perm`), every candidate ordering produces a conflict-free schedule in
`feasibleSchedules F h tFinal` (`pcaScheduleForOrder_mem_feasibleSchedules`), and finite search
over all $N!$ permutations attains optimal total and average delays (`exists_optimal_flightOrder`,
`exists_optimal_flightOrder_averageDelay`). For $N = 2$, $2!$ permutation search is globally
optimal across *all* nonnegative conflict-free schedules (`isLeast_twoAgent_pcaScheduleForOrder`).
Furthermore, adjacent-swap invariance (`pcaScheduleForOrder_swap_eq_of_notMem`) explains when
distinct flight permutations yield the exact same departure schedule and optimal average delay, as
witnessed on the four-agent $[0, 20]^2$ benchmark `benchmark4Flights`.

## Main declarations

* `Papers.arxiv_2511_11854.sufficientHorizon_comp_perm`: permutation invariance of the closed-form
  horizon upper bound `sufficientHorizon`.
* `Papers.arxiv_2511_11854.card_flightOrders`,
  `Papers.arxiv_2511_11854.card_flightOrders_four`,
  `Papers.arxiv_2511_11854.card_flightOrders_seven`: $N!$ count of candidate flight departure
  orderings on `Fin N`, instantiated at $4! = 24$ and $7! = 5040$.
* `Papers.arxiv_2511_11854.pcaScheduleForOrder`,
  `Papers.arxiv_2511_11854.pcaScheduleForOrder_mem_feasibleSchedules`,
  `Papers.arxiv_2511_11854.exists_optimal_flightOrder`,
  `Papers.arxiv_2511_11854.exists_optimal_flightOrder_averageDelay`: permuted sequential PCA
  schedules, feasibility across all $N!$ orders, and existence of optimal flight orderings.
* `Papers.arxiv_2511_11854.isLeast_twoAgent_pcaScheduleForOrder`,
  `Papers.arxiv_2511_11854.isLeast_twoAgent_pcaScheduleForOrder_averageDelay`: exact global
  optimality of $2!$ permutation search over all nonnegative conflict-free two-agent schedules.
* `Papers.arxiv_2511_11854.pcaScheduleForOrder_swap_eq_of_notMem`,
  `Papers.arxiv_2511_11854.pcaScheduleForOrder_swap_zero_one_eq_one`: adjacent-swap schedule
  invariance when the later agent's infimum already avoids the earlier agent's conflict interval.
* `Papers.arxiv_2511_11854.benchmark4Flights`,
  `Papers.arxiv_2511_11854.benchmark4Flights_intended_domain`,
  `Papers.arxiv_2511_11854.benchmark4Flights_joint_feasibility_and_optimality`,
  `Papers.arxiv_2511_11854.benchmark4Flights_swap_zero_one_invariance`: four-agent benchmark on
  $[0, 20]^2$ witnessing joint hypothesis consistency and non-unique optimal flight orderings.

## Source correspondence

All declarations correspond to `arXiv:2511.11854v1` (`root.tex`):
* Section III.B, Figure 3 (`\label{fig:pic03}`, lines 267–272) and Section III.C (lines 346–348):
  `sufficientHorizon_comp_perm`, `card_flightOrders`, `pcaScheduleForOrder`,
  `pcaScheduleForOrder_mem_feasibleSchedules`, `exists_optimal_flightOrder`,
  `exists_optimal_flightOrder_averageDelay`, `isLeast_twoAgent_pcaScheduleForOrder`,
  `isLeast_twoAgent_pcaScheduleForOrder_averageDelay`.
* Section IV.A (lines 374–375): `card_flightOrders_four`, `card_flightOrders_seven`,
  `benchmark4Flights`, `benchmark4Flights_intended_domain`,
  `benchmark4Flights_joint_feasibility_and_optimality`.
* Section IV.B (lines 494–518, including line 518 on distinct flight orders yielding identical
  optimal average delay): `pcaScheduleForOrder_swap_eq_of_notMem`,
  `pcaScheduleForOrder_swap_zero_one_eq_one`, `benchmark4Flights_swap_zero_one_invariance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11854

/-! ### Sequence Optimization over Flight Orderings and Global Two-Agent Optimality -/

/-- `sufficientHorizon` is invariant under arbitrary permutations of the flight ordering. -/
theorem sufficientHorizon_comp_perm {N : ℕ} (F : Fin N → Flight2D) (h : ℝ)
    (π : Equiv.Perm (Fin N)) : sufficientHorizon (F ∘ π) h = sufficientHorizon F h := by
  rw [sufficientHorizon_def, sufficientHorizon_def]
  calc ∑ k : Fin N, ∑ i : Fin N,
          (if i = k then 0 else max 0 (pcaRootUpper ((F ∘ π) i) ((F ∘ π) k) h))
      = ∑ k : Fin N, ∑ i : Fin N,
          (if π i = π k then 0 else max 0 (pcaRootUpper (F (π i)) (F (π k)) h)) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Function.comp_apply, π.injective.eq_iff]
    _ = ∑ k : Fin N, ∑ i : Fin N,
          (if i = π k then 0 else max 0 (pcaRootUpper (F i) (F (π k)) h)) :=
          Finset.sum_congr rfl fun k _ ↦
            Equiv.sum_comp π
              (fun i ↦ if i = π k then 0 else max 0 (pcaRootUpper (F i) (F (π k)) h))
    _ = ∑ k : Fin N, ∑ i : Fin N,
          (if i = k then 0 else max 0 (pcaRootUpper (F i) (F k) h)) :=
          Equiv.sum_comp π
            (fun k ↦ ∑ i : Fin N, if i = k then 0 else max 0 (pcaRootUpper (F i) (F k) h))

/-- The number of candidate flight departure orderings on `Fin N` equals $N!$. -/
theorem card_flightOrders (N : ℕ) : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- For four agents, there are $4! = 24$ flight orderings. -/
theorem card_flightOrders_four : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [card_flightOrders]; norm_num

/-- For seven agents, there are $7! = 5040$ flight orderings. -/
theorem card_flightOrders_seven : Fintype.card (Equiv.Perm (Fin 7)) = 5040 := by
  rw [card_flightOrders]; norm_num

/-- Departure schedule mapped back to original flight indices after running sequential PCA in the
order determined by permutation `π : Equiv.Perm (Fin N)`. -/
noncomputable def pcaScheduleForOrder {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (π : Equiv.Perm (Fin N)) : Fin N → ℝ :=
  fun i ↦ pcaMultiAgentSchedule (F ∘ π) h tFinal (π.symm i)

/-- Unfolding characterization for `pcaScheduleForOrder`. -/
theorem pcaScheduleForOrder_def {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (π : Equiv.Perm (Fin N)) :
    pcaScheduleForOrder F h tFinal π =
      fun i ↦ pcaMultiAgentSchedule (F ∘ π) h tFinal (π.symm i) := by rfl

/-- Evaluating `pcaScheduleForOrder` at permuted flight `π j` recovers the sequential PCA time at
turn `j`. -/
@[simp, grind =]
theorem pcaScheduleForOrder_apply {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (π : Equiv.Perm (Fin N)) (j : Fin N) :
    pcaScheduleForOrder F h tFinal π (π j) = pcaMultiAgentSchedule (F ∘ π) h tFinal j := by
  rw [pcaScheduleForOrder_def]; dsimp only; rw [π.symm_apply_apply]

/-- Permuting flight labels preserves `totalDelay`. -/
theorem totalDelay_pcaScheduleForOrder {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (π : Equiv.Perm (Fin N)) :
    totalDelay (pcaScheduleForOrder F h tFinal π) =
      totalDelay (pcaMultiAgentSchedule (F ∘ π) h tFinal) := by
  rw [totalDelay_def, totalDelay_def, pcaScheduleForOrder_def]
  exact Equiv.sum_comp π.symm (pcaMultiAgentSchedule (F ∘ π) h tFinal)

/-- Permuting flight labels preserves `averageDelay`. -/
theorem averageDelay_pcaScheduleForOrder {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (π : Equiv.Perm (Fin N)) :
    averageDelay (pcaScheduleForOrder F h tFinal π) =
      averageDelay (pcaMultiAgentSchedule (F ∘ π) h tFinal) := by
  rw [averageDelay_def, averageDelay_def, totalDelay_pcaScheduleForOrder]

/-- For every flight ordering `π`, `pcaScheduleForOrder F h tFinal π` lies in
`feasibleSchedules F h tFinal`. -/
theorem pcaScheduleForOrder_mem_feasibleSchedules {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal) (π : Equiv.Perm (Fin N)) :
    pcaScheduleForOrder F h tFinal π ∈ feasibleSchedules F h tFinal := by
  have hFeasPerm := pcaMultiAgentSchedule_mem_feasibleSchedules (F ∘ π) (tFinal := tFinal)
    (fun i j hij ↦ hCross (π i) (π j) (π.injective.ne hij)) hh
    (by rw [sufficientHorizon_comp_perm]; exact hBound)
  rw [mem_feasibleSchedules_iff] at hFeasPerm ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [pcaScheduleForOrder_def]; exact hFeasPerm.1 (π.symm i)
  · rw [isMultiAgentConflictFree_iff]; intro i j hij τ
    simpa [pcaScheduleForOrder_def] using (isMultiAgentConflictFree_iff _ _ _).mp
      hFeasPerm.2 (π.symm i) (π.symm j) (π.symm.injective.ne hij) τ

/-- For pairwise non-collinear flights, $h > 0$, and `sufficientHorizon F h ≤ tFinal`, there exists
a flight ordering whose sequential PCA schedule lies in `feasibleSchedules F h tFinal` and
minimizes `totalDelay` among all $N!$ departure orders. -/
theorem exists_optimal_flightOrder {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal) :
    ∃ π_opt : Equiv.Perm (Fin N),
      pcaScheduleForOrder F h tFinal π_opt ∈ feasibleSchedules F h tFinal ∧
      ∀ π : Equiv.Perm (Fin N),
        totalDelay (pcaScheduleForOrder F h tFinal π_opt) ≤
          totalDelay (pcaScheduleForOrder F h tFinal π) := by
  obtain ⟨π_opt, _, hMin⟩ := Finset.exists_min_image Finset.univ
    (fun π : Equiv.Perm (Fin N) ↦ totalDelay (pcaScheduleForOrder F h tFinal π))
    Finset.univ_nonempty
  exact ⟨π_opt, pcaScheduleForOrder_mem_feasibleSchedules F hCross hh hBound π_opt,
    fun π ↦ hMin π (Finset.mem_univ π)⟩

/-- For $N > 0$, pairwise non-collinear flights, $h > 0$, and `sufficientHorizon F h ≤ tFinal`,
there exists a flight ordering whose sequential PCA schedule lies in `feasibleSchedules F h tFinal`
and minimizes `averageDelay` among all $N!$ departure orders. -/
theorem exists_optimal_flightOrder_averageDelay {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal) (hN : 0 < N) :
    ∃ π_opt : Equiv.Perm (Fin N),
      pcaScheduleForOrder F h tFinal π_opt ∈ feasibleSchedules F h tFinal ∧
      ∀ π : Equiv.Perm (Fin N),
        averageDelay (pcaScheduleForOrder F h tFinal π_opt) ≤
          averageDelay (pcaScheduleForOrder F h tFinal π) := by
  obtain ⟨π_opt, hFeas, hMin⟩ := exists_optimal_flightOrder F hCross hh hBound
  exact ⟨π_opt, hFeas, fun π ↦ (averageDelay_le_averageDelay_iff hN _ _).mpr (hMin π)⟩

private theorem twoAgent_cross_all {F : Fin 2 → Flight2D}
    (hCross : cross2D (F 0).velocity (F 1).velocity ≠ 0) :
    ∀ i j : Fin 2, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hCross |
    (rw [cross2D_antisymm]; exact neg_ne_zero.mpr hCross)

private theorem twoAgent_schedule_nonneg_of_mem_feasible {F : Fin 2 → Flight2D} {h tFinal : ℝ}
    {T : Fin 2 → ℝ} (hMem : T ∈ feasibleSchedules F h tFinal) :
    (∀ i, 0 ≤ T i) ∧ IsMultiAgentConflictFree F h T := by
  rw [mem_feasibleSchedules_iff] at hMem; exact ⟨fun i ↦ (hMem.1 i).1, hMem.2⟩

private theorem twoAgent_pcaSchedule_one_of_notMem {F : Fin 2 → Flight2D} {h tFinal : ℝ}
    (hBound : sufficientHorizon F h ≤ tFinal)
    (hZero : 0 ∉ pcaConflictInterval (F 0) (F 1) h) :
    totalDelay (pcaScheduleForOrder F h tFinal 1) = 0 := by
  have ht : 0 ≤ tFinal := (sufficientHorizon_nonneg F h).trans hBound
  have hT0 : pcaMultiAgentSchedule (F ∘ (1 : Equiv.Perm (Fin 2))) h tFinal 0 = 0 :=
    pcaMultiAgentSchedule_zero (F ∘ (1 : Equiv.Perm (Fin 2))) h tFinal (by norm_num) ht
  have hMem0 : (0 : ℝ) ∈ agentFeasibleHorizon (F ∘ (1 : Equiv.Perm (Fin 2))) h tFinal
      (pcaMultiAgentSchedule (F ∘ (1 : Equiv.Perm (Fin 2))) h tFinal) 1 := by
    rw [mem_agentFeasibleHorizon_iff]
    refine ⟨⟨le_rfl, ht⟩, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    subst hi0; rw [mem_shiftedConflictInterval_iff_sub_mem, hT0, sub_zero]; exact hZero
  have hT1 : pcaMultiAgentSchedule (F ∘ (1 : Equiv.Perm (Fin 2))) h tFinal 1 = 0 := by
    rw [pcaMultiAgentSchedule_apply]
    exact le_antisymm (csInf_le (isCompact_agentFeasibleHorizon _ _ _ _ _).bddBelow hMem0)
      (le_csInf ⟨0, hMem0⟩ fun t ht' ↦ ((mem_agentFeasibleHorizon_iff _ _ _ _ _ _).mp ht').1.1)
  rw [totalDelay_pcaScheduleForOrder, totalDelay_def, Fin.sum_univ_two, hT0, hT1, add_zero]

private theorem twoAgent_pcaSchedule_upper_of_lt_zero {fA fB : Flight2D} {h tFinal : ℝ}
    (F : Fin 2 → Flight2D) (h0 : F 0 = fA) (h1 : F 1 = fB)
    (hBound : sufficientHorizon F h ≤ tFinal)
    (hInt : pcaRootLower fA fB h < 0 ∧ 0 < pcaRootUpper fA fB h) :
    totalDelay (pcaMultiAgentSchedule F h tFinal) = pcaRootUpper fA fB h := by
  have ht : 0 ≤ tFinal := (sufficientHorizon_nonneg F h).trans hBound
  have hT0 : pcaMultiAgentSchedule F h tFinal 0 = 0 :=
    pcaMultiAgentSchedule_zero F h tFinal (by norm_num) ht
  have hU_le : pcaRootUpper fA fB h ≤ tFinal := by
    have hsh : max (0 : ℝ) (pcaRootUpper (F 0) (F 1) h) ≤ sufficientHorizon F h := by
      have h10 : 0 ≤ max (0 : ℝ) (pcaRootUpper (F 1) (F 0) h) := le_max_left 0 _
      rw [sufficientHorizon_def, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      linarith
    have hle : pcaRootUpper (F 0) (F 1) h ≤ tFinal :=
      ((le_max_right 0 _).trans hsh).trans hBound
    rwa [h0, h1] at hle
  have hHorizon : agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) 1 =
      Set.Icc 0 tFinal \ Set.Ioo (pcaRootLower fA fB h) (pcaRootUpper fA fB h) := by
    ext t; rw [mem_agentFeasibleHorizon_iff, Set.mem_sdiff]
    refine and_congr_right fun _ ↦ ⟨fun hnot ↦ ?_, fun hnot i hi ↦ ?_⟩
    · have hi := hnot 0 (by decide)
      rwa [mem_shiftedConflictInterval_iff, hT0, zero_add, zero_add, h0, h1] at hi
    · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
      subst hi0; rwa [mem_shiftedConflictInterval_iff, hT0, zero_add, zero_add, h0, h1]
  have hMem : pcaRootUpper fA fB h ∈
      Set.Icc 0 tFinal \ Set.Ioo (pcaRootLower fA fB h) (pcaRootUpper fA fB h) :=
    ⟨⟨hInt.2.le, hU_le⟩, fun ⟨_, hlt⟩ ↦ lt_irrefl _ hlt⟩
  have hT1 : pcaMultiAgentSchedule F h tFinal 1 = pcaRootUpper fA fB h := by
    rw [pcaMultiAgentSchedule_apply, hHorizon]
    refine le_antisymm (csInf_le (bddBelow_Icc.mono Set.sdiff_subset) hMem)
      (le_csInf ⟨_, hMem⟩ fun t ⟨⟨ht0, _⟩, hnot⟩ ↦ ?_)
    by_contra hlt; push Not at hlt; exact hnot ⟨by linarith, hlt⟩
  rw [totalDelay_def, Fin.sum_univ_two, hT0, hT1, zero_add]

/-- Exact global optimality of $2!$ permutation search for $N = 2$: some flight ordering achieves
the global minimum of `totalDelay` over all nonnegative multi-agent conflict-free schedules. -/
theorem isLeast_twoAgent_pcaScheduleForOrder {F : Fin 2 → Flight2D} {h tFinal : ℝ}
    (hCross : cross2D (F 0).velocity (F 1).velocity ≠ 0) (hh : 0 < h)
    (hBound : sufficientHorizon F h ≤ tFinal) :
    ∃ π_opt : Equiv.Perm (Fin 2),
      pcaScheduleForOrder F h tFinal π_opt ∈ feasibleSchedules F h tFinal ∧
      IsLeast
        (totalDelay '' {T : Fin 2 → ℝ | (∀ i, 0 ≤ T i) ∧ IsMultiAgentConflictFree F h T})
        (totalDelay (pcaScheduleForOrder F h tFinal π_opt)) := by
  have hCrossAll := twoAgent_cross_all hCross
  by_cases hZero : 0 ∈ pcaConflictInterval (F 0) (F 1) h
  · rw [mem_pcaConflictInterval_iff] at hZero
    have hDelay1 : totalDelay (pcaScheduleForOrder F h tFinal 1) = pcaRootUpper (F 0) (F 1) h := by
      rw [totalDelay_pcaScheduleForOrder]
      exact twoAgent_pcaSchedule_upper_of_lt_zero (F ∘ (1 : Equiv.Perm (Fin 2))) rfl rfl
        (by rw [sufficientHorizon_comp_perm]; exact hBound) hZero
    have hIntSwap : pcaRootLower (F 1) (F 0) h < 0 ∧ 0 < pcaRootUpper (F 1) (F 0) h := by
      rw [pcaRootLower_swap (F 0) (F 1), pcaRootUpper_swap (F 0) (F 1)]
      exact ⟨by linarith, by linarith⟩
    have hDelaySwap :
        totalDelay (pcaScheduleForOrder F h tFinal (Equiv.swap 0 1)) =
          -pcaRootLower (F 0) (F 1) h := by
      rw [totalDelay_pcaScheduleForOrder, twoAgent_pcaSchedule_upper_of_lt_zero (F ∘ Equiv.swap 0 1)
          (by simp) (by simp) (by rw [sufficientHorizon_comp_perm]; exact hBound) hIntSwap,
        pcaRootUpper_swap (F 0) (F 1)]
    have hLowerAny : ∀ T : Fin 2 → ℝ, (∀ i, 0 ≤ T i) ∧ IsMultiAgentConflictFree F h T →
        min (pcaRootUpper (F 0) (F 1) h) (-pcaRootLower (F 0) (F 1) h) ≤ totalDelay T := by
      intro T ⟨hT0, hcf⟩; rw [isMultiAgentConflictFree_iff_lt] at hcf
      have h01 := hcf 0 1 (by decide)
      rw [isPairwiseConflictFree_iff_notMem_pcaConflictInterval hCross hh,
        mem_pcaConflictInterval_iff] at h01
      push Not at h01; rw [totalDelay_def, Fin.sum_univ_two]
      by_cases hle : T 1 - T 0 ≤ pcaRootLower (F 0) (F 1) h
      · exact (min_le_right _ _).trans (by linarith [hT0 1])
      · push Not at hle; exact (min_le_left _ _).trans (by linarith [hT0 0, h01 hle])
    rcases le_total (pcaRootUpper (F 0) (F 1) h) (-pcaRootLower (F 0) (F 1) h) with hle | hle
    · have hFeas := pcaScheduleForOrder_mem_feasibleSchedules F hCrossAll hh hBound 1
      refine ⟨1, hFeas, ⟨_, twoAgent_schedule_nonneg_of_mem_feasible hFeas, rfl⟩, ?_⟩
      rintro _ ⟨T, hT, rfl⟩; rw [hDelay1, ← min_eq_left hle]; exact hLowerAny T hT
    · have hFeas := pcaScheduleForOrder_mem_feasibleSchedules F hCrossAll hh hBound (Equiv.swap 0 1)
      refine ⟨Equiv.swap 0 1, hFeas, ⟨_, twoAgent_schedule_nonneg_of_mem_feasible hFeas, rfl⟩, ?_⟩
      rintro _ ⟨T, hT, rfl⟩; rw [hDelaySwap, ← min_eq_right hle]; exact hLowerAny T hT
  · have hFeas := pcaScheduleForOrder_mem_feasibleSchedules F hCrossAll hh hBound 1
    refine ⟨1, hFeas, ⟨_, twoAgent_schedule_nonneg_of_mem_feasible hFeas, rfl⟩, ?_⟩
    rintro _ ⟨T, ⟨hT0, _⟩, rfl⟩
    rw [twoAgent_pcaSchedule_one_of_notMem hBound hZero]; exact totalDelay_nonneg hT0

/-- Exact global optimality of $2!$ permutation search with respect to `averageDelay`. -/
theorem isLeast_twoAgent_pcaScheduleForOrder_averageDelay {F : Fin 2 → Flight2D} {h tFinal : ℝ}
    (hCross : cross2D (F 0).velocity (F 1).velocity ≠ 0) (hh : 0 < h)
    (hBound : sufficientHorizon F h ≤ tFinal) :
    ∃ π_opt : Equiv.Perm (Fin 2),
      pcaScheduleForOrder F h tFinal π_opt ∈ feasibleSchedules F h tFinal ∧
      IsLeast
        (averageDelay '' {T : Fin 2 → ℝ | (∀ i, 0 ≤ T i) ∧ IsMultiAgentConflictFree F h T})
        (averageDelay (pcaScheduleForOrder F h tFinal π_opt)) := by
  obtain ⟨π_opt, hMem, hLeast⟩ := isLeast_twoAgent_pcaScheduleForOrder hCross hh hBound
  refine ⟨π_opt, hMem, ⟨_, twoAgent_schedule_nonneg_of_mem_feasible hMem, rfl⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact (averageDelay_le_averageDelay_iff (by norm_num) _ T).mpr (hLeast.2 ⟨T, hT, rfl⟩)

/-! ### Adjacent-Swap Invariance and Four-Agent Intended-Domain Benchmark -/

/-- General adjacent-swap invariance for `pcaScheduleForOrder`: if at adjacent positions
`k` and `k' = k + 1` the candidate infimum for `F k'` ignoring `k` already avoids
`shiftedConflictInterval (F k) (F k') h (T k)`, then swapping `k` and `k'` yields the exact same
flight-indexed departure schedule (and therefore identical total and average delays). -/
theorem pcaScheduleForOrder_swap_eq_of_notMem {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal)
    (k : Fin N) (hk : k.1 + 1 < N)
    (hFree : sInf (Set.Icc 0 tFinal \
        ⋃ (i : Fin N) (_ : i < k),
          shiftedConflictInterval (F i) (F ⟨k.1 + 1, hk⟩) h
            (pcaMultiAgentSchedule F h tFinal i)) ∉
      shiftedConflictInterval (F k) (F ⟨k.1 + 1, hk⟩) h
        (pcaMultiAgentSchedule F h tFinal k)) :
    pcaScheduleForOrder F h tFinal (Equiv.swap k ⟨k.1 + 1, hk⟩) =
      pcaScheduleForOrder F h tFinal 1 := by
  let k' : Fin N := ⟨k.1 + 1, hk⟩
  let π : Equiv.Perm (Fin N) := Equiv.swap k k'
  let T : Fin N → ℝ := pcaMultiAgentSchedule F h tFinal
  let T' : Fin N → ℝ := pcaMultiAgentSchedule (F ∘ π) h tFinal
  have hk_lt_k' : k < k' := Nat.lt_succ_self k.1
  have hne : k ≠ k' := hk_lt_k'.ne
  have hlt_k'_iff : ∀ i : Fin N, i < k' ↔ i < k ∨ i = k := fun i ↦ by
    simp only [Fin.lt_def, Fin.ext_iff, k']; exact Nat.lt_succ_iff_lt_or_eq
  let H_swap : Set ℝ :=
    Set.Icc 0 tFinal \ ⋃ (i : Fin N) (_ : i < k), shiftedConflictInterval (F i) (F k') h (T i)
  have hH_swap_sub : agentFeasibleHorizon F h tFinal T k' ⊆ H_swap := fun t ht ↦ by
    rw [mem_agentFeasibleHorizon_iff] at ht
    simp only [H_swap, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    exact ⟨ht.1, fun i hi ↦ ht.2 i ((hlt_k'_iff i).mpr (Or.inl hi))⟩
  have hsInf_H_swap_least : IsLeast H_swap (sInf H_swap) := by
    have hC : IsCompact H_swap :=
      isCompact_Icc.diff
        (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ by
          rw [shiftedConflictInterval_def]; exact isOpen_Ioo)
    have hN' := (agentFeasibleHorizon_pcaMultiAgentSchedule_nonempty F hBound k').mono hH_swap_sub
    exact ⟨hC.isClosed.csInf_mem hN' hC.bddBelow, fun _ hx ↦ csInf_le hC.bddBelow hx⟩
  have hTk'_eq : T k' = sInf H_swap := by
    have hMem_k' : sInf H_swap ∈ agentFeasibleHorizon F h tFinal T k' := by
      rw [mem_agentFeasibleHorizon_iff]; have hs := hsInf_H_swap_least.1; rw [Set.mem_sdiff] at hs
      refine ⟨hs.1, fun i hi ↦ ?_⟩
      rcases (hlt_k'_iff i).mp hi with hik | rfl
      · exact fun hm ↦ hs.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hik, hm⟩⟩)
      · exact hFree
    have hLeast_k' : IsLeast (agentFeasibleHorizon F h tFinal T k') (sInf H_swap) :=
      ⟨hMem_k', fun _ hx ↦ hsInf_H_swap_least.2 (hH_swap_sub hx)⟩
    change pcaMultiAgentSchedule F h tFinal k' = sInf H_swap; rw [pcaMultiAgentSchedule_apply]
    exact le_antisymm (csInf_le (isCompact_agentFeasibleHorizon _ _ _ _ _).bddBelow hMem_k')
      (hLeast_k'.2 (isLeast_csInf_agentFeasibleHorizon F h tFinal T k'
        (agentFeasibleHorizon_pcaMultiAgentSchedule_nonempty F hBound k')).1)
  have hStep : ∀ m : ℕ, ∀ hm : m < N, T' ⟨m, hm⟩ = T (π ⟨m, hm⟩) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let j : Fin N := ⟨m, hm⟩; change T' j = T (π j)
      by_cases hlt_k : j < k
      · have hπj : π j = j := Equiv.swap_apply_of_ne_of_ne hlt_k.ne (lt_trans hlt_k hk_lt_k').ne
        have hHorizon : agentFeasibleHorizon (F ∘ π) h tFinal T' j =
            agentFeasibleHorizon F h tFinal T j := by
          ext t; rw [mem_agentFeasibleHorizon_iff, mem_agentFeasibleHorizon_iff]
          refine and_congr_right fun _ ↦ forall₂_congr fun i hij ↦ ?_
          have hik := lt_trans hij hlt_k
          have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne hik.ne (lt_trans hik hk_lt_k').ne
          have hTi : T' i = T i := by simpa [hπi] using ih i.1 hij i.2
          simp only [Function.comp_apply, hπi, hπj, hTi]
        change pcaMultiAgentSchedule (F ∘ π) h tFinal j = pcaMultiAgentSchedule F h tFinal (π j)
        rw [pcaMultiAgentSchedule_apply, hHorizon, hπj, pcaMultiAgentSchedule_apply]
      · by_cases heq_k : j = k
        · have hπk : π k = k' := Equiv.swap_apply_left k k'
          have hHorizon : agentFeasibleHorizon (F ∘ π) h tFinal T' k = H_swap := by
            ext t; simp only [mem_agentFeasibleHorizon_iff, H_swap, Set.mem_sdiff, Set.mem_iUnion,
              exists_prop, not_exists, not_and]
            refine and_congr_right fun _ ↦ forall₂_congr fun i hik ↦ ?_
            have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne hik.ne (lt_trans hik hk_lt_k').ne
            have hTi : T' i = T i := by
              simpa [hπi] using ih i.1 (by change i < j; rw [heq_k]; exact hik) i.2
            simp only [Function.comp_apply, hπi, hπk, hTi]
          change pcaMultiAgentSchedule (F ∘ π) h tFinal j = pcaMultiAgentSchedule F h tFinal (π j)
          rw [heq_k, pcaMultiAgentSchedule_apply, hHorizon, hπk]; exact hTk'_eq.symm
        · by_cases heq_k' : j = k'
          · have hπk' : π k' = k := Equiv.swap_apply_right k k'
            have hπk : π k = k' := Equiv.swap_apply_left k k'
            have hTk : T' k = T k' := by
              simpa [hπk] using ih k.1 (by change k < j; rw [heq_k']; exact hk_lt_k') k.2
            have hSub : ∀ {i : Fin N}, i < k → (F ∘ π) i = F i ∧ T' i = T i := fun {i} hik ↦ by
              have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne hik.ne (lt_trans hik hk_lt_k').ne
              exact ⟨by simp [hπi], by
                simpa [hπi] using
                  ih i.1 (by change i < j; rw [heq_k']; exact lt_trans hik hk_lt_k') i.2⟩
            have hHorizon : agentFeasibleHorizon (F ∘ π) h tFinal T' k' =
                agentFeasibleHorizon F h tFinal T k \
                  shiftedConflictInterval (F k') (F k) h (T k') := by
              ext t; rw [mem_agentFeasibleHorizon_iff, Set.mem_sdiff, mem_agentFeasibleHorizon_iff]
              refine ⟨fun ⟨ht, hnot⟩ ↦ ⟨⟨ht, fun i hik ↦ ?_⟩, ?_⟩,
                fun ⟨⟨ht, hnot_k⟩, hnot_k'⟩ ↦ ⟨ht, fun i hi ↦ ?_⟩⟩
              · obtain ⟨hFi, hTi⟩ := hSub hik; have hi' := hnot i (lt_trans hik hk_lt_k')
                rwa [hFi, Function.comp_apply, hπk', hTi] at hi'
              · have hk' := hnot k hk_lt_k'
                rwa [Function.comp_apply, Function.comp_apply, hπk, hπk', hTk] at hk'
              · rcases (hlt_k'_iff i).mp hi with hik | rfl
                · obtain ⟨hFi, hTi⟩ := hSub hik
                  rw [hFi, Function.comp_apply, hπk', hTi]; exact hnot_k i hik
                · rw [Function.comp_apply, Function.comp_apply, hπk, hπk', hTk]; exact hnot_k'
            have hTk_least_k : IsLeast (agentFeasibleHorizon F h tFinal T k) (T k) := by
              change IsLeast _ (pcaMultiAgentSchedule F h tFinal k)
              rw [pcaMultiAgentSchedule_apply]
              exact isLeast_csInf_agentFeasibleHorizon F h tFinal T k
                (agentFeasibleHorizon_pcaMultiAgentSchedule_nonempty F hBound k)
            have hTk_not_conf : T k ∉ shiftedConflictInterval (F k') (F k) h (T k') := by
              have hnot_k' : T k' ∉ shiftedConflictInterval (F k) (F k') h (T k) :=
                hTk'_eq ▸ hFree
              rw [notMem_shiftedConflictInterval_iff (hCross k k' hne) hh] at hnot_k'
              rw [notMem_shiftedConflictInterval_iff (hCross k' k hne.symm) hh,
                isPairwiseConflictFree_swap_iff_neg]
              simpa [neg_sub] using hnot_k'
            have hTk_mem_k' : T k ∈ agentFeasibleHorizon (F ∘ π) h tFinal T' k' := by
              rw [hHorizon]; exact ⟨hTk_least_k.1, hTk_not_conf⟩
            have hTk_least_k' : IsLeast (agentFeasibleHorizon (F ∘ π) h tFinal T' k') (T k) :=
              ⟨hTk_mem_k', fun t ht ↦ hTk_least_k.2 (by rw [hHorizon] at ht; exact ht.1)⟩
            change pcaMultiAgentSchedule (F ∘ π) h tFinal j = pcaMultiAgentSchedule F h tFinal (π j)
            rw [heq_k', pcaMultiAgentSchedule_apply, hπk']
            exact le_antisymm
              (csInf_le (isCompact_agentFeasibleHorizon _ _ _ _ _).bddBelow hTk_mem_k')
              (hTk_least_k'.2 (isLeast_csInf_agentFeasibleHorizon _ _ _ _ _ ⟨T k, hTk_mem_k'⟩).1)
          · have hk'_lt_j : k' < j := lt_of_le_of_ne (Nat.succ_le_of_lt (lt_of_le_of_ne
              (Nat.not_lt.mp hlt_k) fun h ↦ heq_k (Fin.ext h.symm))) fun h ↦ heq_k' h.symm
            have hπj : π j = j := Equiv.swap_apply_of_ne_of_ne heq_k heq_k'
            have hlt_perm : ∀ i : Fin N, i < j ↔ π i < j := fun i ↦ by
              by_cases hik : i = k
              · subst hik; simp only [π, Equiv.swap_apply_left]
                exact iff_of_true (lt_trans hk_lt_k' hk'_lt_j) hk'_lt_j
              · by_cases hik' : i = k'
                · subst hik'; simp only [π, Equiv.swap_apply_right]
                  exact iff_of_true hk'_lt_j (lt_trans hk_lt_k' hk'_lt_j)
                · rw [Equiv.swap_apply_of_ne_of_ne hik hik']
            have hHorizon : agentFeasibleHorizon (F ∘ π) h tFinal T' j =
                agentFeasibleHorizon F h tFinal T j := by
              ext t; rw [mem_agentFeasibleHorizon_iff, mem_agentFeasibleHorizon_iff]
              refine and_congr_right fun _ ↦ ⟨fun hnot r hr ↦ ?_, fun hnot i hi ↦ ?_⟩
              · have hπr_lt := (hlt_perm (π.symm r)).mpr (by simpa using hr)
                have hTi : T' (π.symm r) = T r := by
                  simpa [π] using ih (π.symm r).1 hπr_lt (π.symm r).2
                have h1 := hnot (π.symm r) hπr_lt
                have hcomp : (F ∘ π) (π.symm r) = F r := by simp
                have hcompj : (F ∘ π) j = F j := by rw [Function.comp_apply, hπj]
                rw [hcomp, hcompj, hTi] at h1; exact h1
              · have hTi : T' i = T (π i) := ih i.1 hi i.2
                have h1 := hnot (π i) ((hlt_perm i).mp hi)
                change t ∉ shiftedConflictInterval (F (π i)) (F (π j)) h (T' i)
                rw [hπj, hTi]; exact h1
            change pcaMultiAgentSchedule (F ∘ π) h tFinal j = pcaMultiAgentSchedule F h tFinal (π j)
            rw [pcaMultiAgentSchedule_apply, hHorizon, hπj, pcaMultiAgentSchedule_apply]
  ext i
  exact (hStep (π.symm i).1 (π.symm i).2).trans (congrArg T (π.apply_symm_apply i))

/-- Corollary of `pcaScheduleForOrder_swap_eq_of_notMem` at the first two positions `0` and `1`:
whenever `0 ∉ pcaConflictInterval (F 0) (F 1) h`, swapping agents `0` and `1` produces the exact
same schedule. -/
theorem pcaScheduleForOrder_swap_zero_one_eq_one {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal) (hN : 1 < N)
    (hFree : 0 ∉ pcaConflictInterval (F ⟨0, Nat.zero_lt_of_lt hN⟩) (F ⟨1, hN⟩) h) :
    pcaScheduleForOrder F h tFinal (Equiv.swap ⟨0, Nat.zero_lt_of_lt hN⟩ ⟨1, hN⟩) =
      pcaScheduleForOrder F h tFinal 1 := by
  have ht := (sufficientHorizon_nonneg F h).trans hBound
  have hH : Set.Icc (0 : ℝ) tFinal \
      ⋃ (i : Fin N) (_ : i < ⟨0, Nat.zero_lt_of_lt hN⟩),
        shiftedConflictInterval (F i) (F ⟨1, hN⟩) h (pcaMultiAgentSchedule F h tFinal i) =
      Set.Icc 0 tFinal := by
    ext t; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun i hi ↦ absurd hi (Nat.not_lt_zero i.1)⟩⟩
  have hsInf0 : sInf (Set.Icc (0 : ℝ) tFinal) = 0 := le_antisymm
    (csInf_le bddBelow_Icc (Set.left_mem_Icc.mpr ht))
    (le_csInf (Set.nonempty_Icc.mpr ht) fun _ hx ↦ hx.1)
  have hT0 := pcaMultiAgentSchedule_zero F h tFinal (Nat.zero_lt_of_lt hN) ht
  refine pcaScheduleForOrder_swap_eq_of_notMem F hCross hh hBound ⟨0, Nat.zero_lt_of_lt hN⟩ hN ?_
  rw [hH, hsInf0, hT0, mem_shiftedConflictInterval_iff_sub_mem, sub_zero]; exact hFree

private theorem norm_vec2_mem_Icc {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 ≤ x ^ 2 + y ^ 2) (hhi : x ^ 2 + y ^ 2 ≤ b ^ 2) :
    ‖vec2 x y‖ ∈ Set.Icc a b := by
  have hsq : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := norm_sq_vec2 x y
  exact ⟨(sq_le_sq₀ ha (norm_nonneg _)).mp (hsq ▸ hlo),
    (sq_le_sq₀ (norm_nonneg _) hb).mp (hsq ▸ hhi)⟩

private theorem pcaHalfWidth_le_of_sq_le {fA fB : Flight2D} {h w : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hsq : h ^ 2 * ‖relVelocity fA fB‖ ^ 2 ≤ w ^ 2 * (cross2D fA.velocity fB.velocity) ^ 2) :
    pcaHalfWidth fA fB h ≤ w := by
  rw [pcaHalfWidth_def, div_le_iff₀ (abs_pos.mpr hCross),
    ← sq_le_sq₀ (mul_nonneg hh (norm_nonneg _)) (mul_nonneg hw (abs_nonneg _)),
    mul_pow, mul_pow, sq_abs]
  exact hsq

private theorem pca_pair_calc {x₁ y₁ vx₁ vy₁ x₂ y₂ vx₂ vy₂ c cd u2 : ℝ}
    (fA fB : Flight2D) (hfA : fA = ⟨vec2 x₁ y₁, vec2 vx₁ vy₁⟩)
    (hfB : fB = ⟨vec2 x₂ y₂, vec2 vx₂ vy₂⟩)
    (hc : vx₁ * vy₂ - vy₁ * vx₂ = c := by norm_num) (hc_ne : c ≠ 0 := by norm_num)
    (hcd : -((vx₁ - vx₂) * (y₁ - y₂) - (vy₁ - vy₂) * (x₁ - x₂)) / c = cd := by norm_num)
    (hu : (vx₁ - vx₂) ^ 2 + (vy₁ - vy₂) ^ 2 = u2 := by norm_num) :
    cross2D fA.velocity fB.velocity = c ∧ cross2D fA.velocity fB.velocity ≠ 0 ∧
      pcaCenterDelay fA fB = cd ∧ ‖relVelocity fA fB‖ ^ 2 = u2 := by
  subst hfA; subst hfB
  have hv : cross2D (vec2 vx₁ vy₁) (vec2 vx₂ vy₂) = c := by rw [cross2D_vec2]; exact hc
  refine ⟨hv, hv.symm ▸ hc_ne, ?_, ?_⟩
  · rw [pcaCenterDelay_def, relVelocity_def, vec2_sub, vec2_sub, cross2D_vec2, cross2D_vec2, hc]
    exact hcd
  · rw [relVelocity_def, vec2_sub, norm_sq_vec2]; exact hu

/-- Concrete 4-agent intended-domain benchmark on $[0, 20]^2$ with boundary vertiports,
speeds in $[0.66, 1.89]$, travel durations in $[15, 30]$, intersecting paths at $(10, 10)$, and
pairwise non-collinear velocities. -/
noncomputable def benchmark4Flights : Fin 4 → Flight2D :=
  ![errataFlightA, errataFlightB, ⟨vec2 0 0, vec2 1 1⟩, ⟨vec2 20 0, vec2 (-1) 1⟩]

/-- Unfolding characterization for `benchmark4Flights`. -/
theorem benchmark4Flights_def :
    benchmark4Flights =
      ![errataFlightA, errataFlightB, ⟨vec2 0 0, vec2 1 1⟩, ⟨vec2 20 0, vec2 (-1) 1⟩] := by rfl

private theorem benchmark4_0 : benchmark4Flights 0 = errataFlightA := rfl
private theorem benchmark4_1 : benchmark4Flights 1 = errataFlightB := rfl
private theorem benchmark4_2 : benchmark4Flights 2 = ⟨vec2 0 0, vec2 1 1⟩ := rfl
private theorem benchmark4_3 : benchmark4Flights 3 = ⟨vec2 20 0, vec2 (-1) 1⟩ := rfl

private theorem benchmark4_cross_all :
    ∀ i j : Fin 4, i ≠ j →
      cross2D (benchmark4Flights i).velocity (benchmark4Flights j).velocity ≠ 0 := by
  intro i j hij
  have h4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun r ↦ by fin_cases r <;> decide
  rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl <;>
    try exact absurd rfl hij
  all_goals
    (try rw [benchmark4_0]); (try rw [benchmark4_1]); (try rw [benchmark4_2]);
    (try rw [benchmark4_3]); (try rw [errataFlightA_def]); (try rw [errataFlightB_def]);
    rw [cross2D_vec2]; norm_num

private theorem max_zero_pcaRootUpper_pair {x₁ y₁ vx₁ vy₁ x₂ y₂ vx₂ vy₂ c cd u2 w a b : ℝ}
    (fA fB : Flight2D) (hfA : fA = ⟨vec2 x₁ y₁, vec2 vx₁ vy₁⟩)
    (hfB : fB = ⟨vec2 x₂ y₂, vec2 vx₂ vy₂⟩)
    (hc : vx₁ * vy₂ - vy₁ * vx₂ = c := by norm_num) (hc_ne : c ≠ 0 := by norm_num)
    (hcd : -((vx₁ - vx₂) * (y₁ - y₂) - (vy₁ - vy₂) * (x₁ - x₂)) / c = cd := by norm_num)
    (hu : (vx₁ - vx₂) ^ 2 + (vy₁ - vy₂) ^ 2 = u2 := by norm_num)
    (hw : 0 ≤ w := by norm_num) (hsq : (3 / 2 : ℝ) ^ 2 * u2 ≤ w ^ 2 * c ^ 2 := by norm_num)
    (ha0 : 0 ≤ a := by norm_num) (ha : cd + w ≤ a := by norm_num)
    (hb0 : 0 ≤ b := by norm_num) (hb : -cd + w ≤ b := by norm_num) :
    max 0 (pcaRootUpper fA fB errataBufferH) ≤ a ∧
      max 0 (pcaRootUpper fB fA errataBufferH) ≤ b := by
  obtain ⟨hV, hc', hcd', hU⟩ := pca_pair_calc fA fB hfA hfB hc hc_ne hcd hu
  have hhw := pcaHalfWidth_le_of_sq_le (h := errataBufferH) hc'
    (by rw [errataBufferH_def]; norm_num) hw (by rw [errataBufferH_def, hU, hV]; exact hsq)
  have h1 : pcaRootUpper fA fB errataBufferH ≤ a := by rw [pcaRootUpper_def, hcd']; linarith
  have h2 : pcaRootUpper fB fA errataBufferH ≤ b := by
    rw [pcaRootUpper_def, pcaCenterDelay_swap, pcaHalfWidth_swap, hcd']; linarith
  exact ⟨max_le ha0 h1, max_le hb0 h2⟩

private theorem sufficientHorizon_benchmark4_le :
    sufficientHorizon benchmark4Flights errataBufferH ≤ 35 := by
  have hb01 := max_zero_pcaRootUpper_pair (benchmark4Flights 0) (benchmark4Flights 1)
    (by rw [benchmark4_0, errataFlightA_def]) (by rw [benchmark4_1, errataFlightB_def])
    (c := 1) (cd := 9 / 2) (u2 := 881 / 400) (w := 5 / 2) (a := 7) (b := 0)
  have hb02 := max_zero_pcaRootUpper_pair (benchmark4Flights 0) (benchmark4Flights 2)
    (by rw [benchmark4_0, errataFlightA_def]) benchmark4_2
    (c := 4 / 5) (cd := 5 / 2) (u2 := 26 / 25) (w := 2) (a := 9 / 2) (b := 0)
  have hb03 := max_zero_pcaRootUpper_pair (benchmark4Flights 0) (benchmark4Flights 3)
    (by rw [benchmark4_0, errataFlightA_def]) benchmark4_3
    (c := 4 / 5) (cd := 5 / 2) (u2 := 106 / 25) (w := 4) (a := 13 / 2) (b := 3 / 2)
  have hb12 := max_zero_pcaRootUpper_pair (benchmark4Flights 1) (benchmark4Flights 2)
    (by rw [benchmark4_1, errataFlightB_def]) benchmark4_2
    (c := -5 / 4) (cd := -2) (u2 := 17 / 16) (w := 2) (a := 0) (b := 4)
  have hb13 := max_zero_pcaRootUpper_pair (benchmark4Flights 1) (benchmark4Flights 3)
    (by rw [benchmark4_1, errataFlightB_def]) benchmark4_3
    (c := 5 / 4) (cd := -2) (u2 := 17 / 16) (w := 2) (a := 0) (b := 4)
  have hb23 := max_zero_pcaRootUpper_pair (benchmark4Flights 2) (benchmark4Flights 3)
    benchmark4_2 benchmark4_3 (c := 2) (cd := 0) (u2 := 4) (w := 3 / 2) (a := 3 / 2) (b := 3 / 2)
  rw [sufficientHorizon_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  linarith [hb01.1, hb01.2, hb02.1, hb02.2, hb03.1, hb03.2,
    hb12.1, hb12.2, hb13.1, hb13.2, hb23.1, hb23.2]

/-- Intended-domain verification for `benchmark4Flights`: boundary vertiports on $[0, 20]^2$,
durations in $[15, 30]$, speeds in $[0.66, 1.89]$, common intersection at `(10, 10)`, pairwise
non-collinear velocities, and `sufficientHorizon benchmark4Flights errataBufferH ≤ 35`. -/
theorem benchmark4Flights_intended_domain :
    ((benchmark4Flights 0).initialPos = vec2 0 10 ∧
      (benchmark4Flights 0).position 25 = vec2 20 10 ∧ (25 : ℝ) ∈ Set.Icc 15 30 ∧
      ‖(benchmark4Flights 0).velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100)) ∧
    ((benchmark4Flights 1).initialPos = vec2 10 0 ∧
      (benchmark4Flights 1).position 16 = vec2 10 20 ∧ (16 : ℝ) ∈ Set.Icc 15 30 ∧
      ‖(benchmark4Flights 1).velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100)) ∧
    ((benchmark4Flights 2).initialPos = vec2 0 0 ∧
      (benchmark4Flights 2).position 20 = vec2 20 20 ∧ (20 : ℝ) ∈ Set.Icc 15 30 ∧
      ‖(benchmark4Flights 2).velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100)) ∧
    ((benchmark4Flights 3).initialPos = vec2 20 0 ∧
      (benchmark4Flights 3).position 20 = vec2 0 20 ∧ (20 : ℝ) ∈ Set.Icc 15 30 ∧
      ‖(benchmark4Flights 3).velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100)) ∧
    ((benchmark4Flights 0).position (25 / 2) = vec2 10 10 ∧
      (benchmark4Flights 1).position 8 = vec2 10 10 ∧
      (benchmark4Flights 2).position 10 = vec2 10 10 ∧
      (benchmark4Flights 3).position 10 = vec2 10 10) ∧
    (∀ i j : Fin 4, i ≠ j →
      cross2D (benchmark4Flights i).velocity (benchmark4Flights j).velocity ≠ 0) ∧
    sufficientHorizon benchmark4Flights errataBufferH ≤ 35 := by
  refine ⟨⟨errataFlightA_boundary_and_duration.1, errataFlightA_boundary_and_duration.2.1,
      by norm_num, norm_errataFlightA_velocity.2⟩,
    ⟨errataFlightB_boundary_and_duration.1, errataFlightB_boundary_and_duration.2.1,
      by norm_num, norm_errataFlightB_velocity.2⟩,
    ⟨rfl, by rw [Flight.position_def, benchmark4_2, vec2_smul, vec2_add]; congr 1 <;> norm_num,
      by norm_num, norm_vec2_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨rfl, by rw [Flight.position_def, benchmark4_3, vec2_smul, vec2_add]; congr 1 <;> norm_num,
      by norm_num, norm_vec2_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨errataFlights_nominal_intersection.1, errataFlights_nominal_intersection.2,
      by rw [Flight.position_def, benchmark4_2, vec2_smul, vec2_add]; congr 1 <;> norm_num,
      by rw [Flight.position_def, benchmark4_3, vec2_smul, vec2_add]; congr 1 <;> norm_num⟩,
    benchmark4_cross_all, sufficientHorizon_benchmark4_le⟩

/-- Joint non-vacuity of sequential PCA feasibility, all-order feasibility, compact constrained
optimization, and $24$-order sequence optimization on `benchmark4Flights` with `tFinal = 35`. -/
theorem benchmark4Flights_joint_feasibility_and_optimality :
    (pcaMultiAgentSchedule benchmark4Flights errataBufferH 35 ∈
        feasibleSchedules benchmark4Flights errataBufferH 35) ∧
      (∀ π : Equiv.Perm (Fin 4),
        pcaScheduleForOrder benchmark4Flights errataBufferH 35 π ∈
          feasibleSchedules benchmark4Flights errataBufferH 35) ∧
      (∃ T_opt ∈ feasibleSchedules benchmark4Flights errataBufferH 35,
        IsLeast (totalDelay '' feasibleSchedules benchmark4Flights errataBufferH 35)
          (totalDelay T_opt)) ∧
      (∃ π_opt : Equiv.Perm (Fin 4),
        pcaScheduleForOrder benchmark4Flights errataBufferH 35 π_opt ∈
          feasibleSchedules benchmark4Flights errataBufferH 35 ∧
        ∀ π : Equiv.Perm (Fin 4),
          averageDelay (pcaScheduleForOrder benchmark4Flights errataBufferH 35 π_opt) ≤
            averageDelay (pcaScheduleForOrder benchmark4Flights errataBufferH 35 π)) := by
  have hh : 0 < errataBufferH := by rw [errataBufferH_def]; norm_num
  have hMain := pcaMultiAgentSchedule_mem_feasibleSchedules benchmark4Flights benchmark4_cross_all
    hh sufficientHorizon_benchmark4_le
  have hAll := pcaScheduleForOrder_mem_feasibleSchedules benchmark4Flights benchmark4_cross_all
    hh sufficientHorizon_benchmark4_le
  obtain ⟨T_opt, hMem, hLeast⟩ := exists_isLeast_totalDelay_feasibleSchedules benchmark4Flights
    errataBufferH 35 ⟨_, hMain⟩
  obtain ⟨π_opt, hFeasOpt, hMin⟩ := exists_optimal_flightOrder_averageDelay benchmark4Flights
    benchmark4_cross_all hh sufficientHorizon_benchmark4_le (by norm_num)
  exact ⟨hMain, hAll, ⟨T_opt, hMem, hLeast⟩, ⟨π_opt, hFeasOpt, hMin⟩⟩

/-- Non-uniqueness of departure schedules across distinct orderings on `benchmark4Flights`: swapping
the first two flights preserves the exact schedule, total delay, and average delay. -/
theorem benchmark4Flights_swap_zero_one_invariance :
    Equiv.swap (0 : Fin 4) 1 ≠ 1 ∧
      pcaScheduleForOrder benchmark4Flights errataBufferH 35 (Equiv.swap 0 1) =
        pcaScheduleForOrder benchmark4Flights errataBufferH 35 1 ∧
      averageDelay (pcaScheduleForOrder benchmark4Flights errataBufferH 35 (Equiv.swap 0 1)) =
        averageDelay (pcaScheduleForOrder benchmark4Flights errataBufferH 35 1) := by
  have hne : Equiv.swap (0 : Fin 4) 1 ≠ 1 := fun heq ↦ by
    have h0 := congrArg (· 0) heq; simp at h0
  have hh : 0 < errataBufferH := by rw [errataBufferH_def]; norm_num
  have hFree : (0 : ℝ) ∉
      pcaConflictInterval (benchmark4Flights 0) (benchmark4Flights 1) errataBufferH := by
    rw [benchmark4_0, benchmark4_1, mem_pcaConflictInterval_iff]
    intro ⟨hlt, _⟩; linarith [pcaRootLower_errataFlights_pos]
  have hEq : pcaScheduleForOrder benchmark4Flights errataBufferH 35 (Equiv.swap 0 1) =
      pcaScheduleForOrder benchmark4Flights errataBufferH 35 1 := by
    simpa using pcaScheduleForOrder_swap_zero_one_eq_one benchmark4Flights benchmark4_cross_all hh
      sufficientHorizon_benchmark4_le (by norm_num) hFree
  exact ⟨hne, hEq, by rw [hEq]⟩

end Papers.arxiv_2511_11854

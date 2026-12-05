module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen
   Wen, "LMask: Learn to Solve Constrained Routing Problems with Lazy Masking",
   arXiv:2505.17938, https://arxiv.org/abs/2505.17938. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17938.Basic
public import Papers.arxiv_2505_17938.LazyMask
public import Papers.arxiv_2505_17938.Training
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# TSPTW Formulation, Lookahead Initializers, and Feasibility Dilemma

Formalization of the Traveling Salesman Problem with Time Windows (TSPTW) specialization of
Li, Zou, Wu, and Wen, *LMask: Learn to Solve Constrained Routing Problems with Lazy Masking*
(`arXiv:2505.17938`):

1. **TSPTW formulation**: `TSPTWProblem n d` on `EuclideanSpace ℝ (Fin d)`, recursive service
   start times (`prefixServiceTime`, `serviceTime`, `prefixServiceTime_routePrefix`), Euclidean
   tour length `tsptwTourLength`, visit-count and depot-start constraints `tsptwVisitConstraint`,
   `toRoutingProblem`, feasibility characterization, and `ℓ₁` penalty formula.
2. **SSL and TSL lookahead initializers**: `tsptwUnvisited`, `tsptwSSL`, `tsptwTSL`, refinement
   `tsptwTSL_subset_tsptwSSL`, validity under the triangle inequality, and direct instantiation
   of Proposition 4.1 and finite-budget permutation validity.
3. **Hard TSPTW generation feasibility**: depot-starting permutations whose cumulative durations
   lie inside customer time windows are feasible.
4. **Feasibility dilemma & non-vacuity witness**: concrete 3-node Euclidean `TSPTWProblem 2 2`
   witnessing strict SSL overestimation, a one-pass SSL dead end, strict TSL refinement to the
   exact potential set, and Proposition 4.1 validity of LazyMask with SSL.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17938.TSPTWProblem`, `TSPTWProblem.serviceTime`,
  `TSPTWProblem.toRoutingProblem`
- `Papers.arxiv_2505_17938.TSPTWProblem.tsptwSSL`, `TSPTWProblem.tsptwTSL`
- `Papers.arxiv_2505_17938.TSPTWProblem.isValidOverestimator_tsptwSSL`
- `Papers.arxiv_2505_17938.TSPTWProblem.isValidOverestimator_tsptwTSL`
- `Papers.arxiv_2505_17938.TSPTWProblem.tsptw_lazyMask_ssl_valid`
- `Papers.arxiv_2505_17938.TSPTWProblem.tsptw_lazyMask_tsl_valid`
- `Papers.arxiv_2505_17938.TSPTWProblem.mem_feasibleSet_of_cumulativeDuration_windows`
- `Papers.arxiv_2505_17938.tsptwDilemmaInstance`, `tsptwDilemmaInstance_ssl_strict_overestimator`

## Source correspondence

- `camera_ready.tex`: Appendix A.1 (Eq. 4), Appendix A.2,
  Appendix B.1, Appendix E.1.1, and Appendix E.2.
-/

public section

open Finset

namespace Papers.arxiv_2505_17938

section TSPTWFormulation

/-- A Traveling Salesman Problem with Time Windows (TSPTW) instance with depot `0`, `n` customer
nodes `{1, …, n}` in `EuclideanSpace ℝ (Fin d)`, time windows `[ready i, due i]`, and pairwise
service-plus-travel durations `duration i j`. -/
@[ext]
structure TSPTWProblem (n d : ℕ) where
  /-- Node coordinates in `d`-dimensional Euclidean space. -/
  coords : Fin (n + 1) → EuclideanSpace ℝ (Fin d)
  /-- Ready time `e_i` at each node. -/
  ready : Fin (n + 1) → ℝ
  /-- Due time `l_i` at each node. -/
  due : Fin (n + 1) → ℝ
  /-- Total duration `w_{i, j}` from node `i` to node `j` (service time plus travel time). -/
  duration : Fin (n + 1) → Fin (n + 1) → ℝ

section ServiceTimes
variable {n d : ℕ}

/-- Auxiliary recursion accumulating service start time along a suffix starting from node `cur`
at time `t`. -/
noncomputable def TSPTWProblem.serviceTimeAux (inst : TSPTWProblem n d) (cur : Fin (n + 1))
    (t : ℝ) : List (Fin (n + 1)) → ℝ
  | [] => t
  | v :: rest => inst.serviceTimeAux v (max (t + inst.duration cur v) (inst.ready v)) rest

variable (inst : TSPTWProblem n d)

@[simp] lemma TSPTWProblem.serviceTimeAux_nil (cur : Fin (n + 1)) (t : ℝ) :
    inst.serviceTimeAux cur t [] = t := by rfl
@[simp] lemma TSPTWProblem.serviceTimeAux_cons (cur v : Fin (n + 1)) (t : ℝ)
    (rest : List (Fin (n + 1))) :
    inst.serviceTimeAux cur t (v :: rest) =
      inst.serviceTimeAux v (max (t + inst.duration cur v) (inst.ready v)) rest := by rfl

lemma TSPTWProblem.serviceTimeAux_append_singleton :
    ∀ (l : List (Fin (n + 1))) (cur : Fin (n + 1)) (t : ℝ) (v : Fin (n + 1)),
      inst.serviceTimeAux cur t (l ++ [v]) =
        max (inst.serviceTimeAux cur t l +
          inst.duration ((cur :: l).getLast (List.cons_ne_nil cur l)) v) (inst.ready v)
  | [], _, _, _ => by simp
  | w :: rest, cur, t, v => by
    simp only [List.cons_append, serviceTimeAux_cons, List.getLast_cons (List.cons_ne_nil w rest)]
    exact serviceTimeAux_append_singleton rest w (max (t + inst.duration cur w) (inst.ready w)) v

/-- Recursive service start time at the last node of a partial route `pref` (`0` on `[]` or any
singleton prefix). -/
noncomputable def TSPTWProblem.prefixServiceTime : List (Fin (n + 1)) → ℝ
  | [] => 0
  | u :: rest => inst.serviceTimeAux u 0 rest

@[simp] lemma TSPTWProblem.prefixServiceTime_nil : inst.prefixServiceTime [] = 0 := by rfl
@[simp] lemma TSPTWProblem.prefixServiceTime_singleton (u : Fin (n + 1)) :
    inst.prefixServiceTime [u] = 0 := by rfl

/-- Appending `v` to a nonempty prefix `pref` updates `prefixServiceTime` by the recurrence
`max (τ + w_{u, v}) e_v` where `u = pref.getLast`. -/
theorem TSPTWProblem.prefixServiceTime_append_singleton {pref : List (Fin (n + 1))}
    (hne : pref ≠ []) (v : Fin (n + 1)) :
    inst.prefixServiceTime (pref ++ [v]) =
      max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) v) (inst.ready v) := by
  cases pref with
  | nil => exact absurd rfl hne
  | cons u rest =>
    simpa [TSPTWProblem.prefixServiceTime] using inst.serviceTimeAux_append_singleton rest u 0 v

/-- Recursive service start times along a complete route `π : Fin (n + 1) → Fin (n + 1)`, with
`τ_0 = 0` and `τ_{i+1} = max (τ_i + w_{π_i, π_{i+1}}) e_{π_{i+1}}`. -/
noncomputable def TSPTWProblem.serviceTime (π : Fin (n + 1) → Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.induction 0 fun i prev ↦
    max (prev + inst.duration (π i.castSucc) (π i.succ)) (inst.ready (π i.succ))

@[simp] lemma TSPTWProblem.serviceTime_zero (π : Fin (n + 1) → Fin (n + 1)) :
    inst.serviceTime π 0 = 0 := by simp [TSPTWProblem.serviceTime]
@[simp] lemma TSPTWProblem.serviceTime_succ (π : Fin (n + 1) → Fin (n + 1)) (i : Fin n) :
    inst.serviceTime π i.succ =
      max (inst.serviceTime π i.castSucc + inst.duration (π i.castSucc) (π i.succ))
        (inst.ready (π i.succ)) := by simp [TSPTWProblem.serviceTime]

/-- Exact agreement between `prefixServiceTime` on `routePrefix π (k + 1)` and `serviceTime`. -/
theorem TSPTWProblem.prefixServiceTime_routePrefix (π : Fin (n + 1) → Fin (n + 1)) :
    ∀ {k : ℕ} (hk : k < n + 1),
      inst.prefixServiceTime (routePrefix π (k := k + 1) hk) = inst.serviceTime π ⟨k, hk⟩
  | 0, hk => by
    have hEq : routePrefix π (k := 1) hk = [π 0] := List.ext_getElem (by simp) fun i hi _ ↦ by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp
    rw [hEq, prefixServiceTime_singleton]; exact (inst.serviceTime_zero π).symm
  | k + 1, hk => by
    have hlt : k < n + 1 := Nat.lt_of_succ_lt hk
    have hne : routePrefix π (k := k + 1) hlt ≠ [] := fun hnil ↦ by
      have := congrArg List.length hnil; simp at this
    rw [← routePrefix_append_singleton π (k := k + 1) hk,
      inst.prefixServiceTime_append_singleton hne (π ⟨k + 1, hk⟩),
      prefixServiceTime_routePrefix π hlt]
    have hlast : (routePrefix π (k := k + 1) hlt).getLast hne = π ⟨k, hlt⟩ := by
      rw [List.getLast_eq_getElem]; simp [getElem_routePrefix]
    rw [hlast]; exact (inst.serviceTime_succ π ⟨k, Nat.lt_of_succ_lt_succ hk⟩).symm

/-- At every post-depot position `j > 0`, service starts no earlier than the node's ready time. -/
lemma TSPTWProblem.ready_le_serviceTime (π : Fin (n + 1) → Fin (n + 1)) {j : Fin (n + 1)}
    (hj : 0 < j.1) : inst.ready (π j) ≤ inst.serviceTime π j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [(Fin.ext (by simp [hm]) : j = (⟨m, by omega⟩ : Fin n).succ), inst.serviceTime_succ]
  exact le_max_right _ _

/-- Under the triangle inequality on durations, `serviceTime π j ≥ serviceTime π i + w_{π_i, π_j}`
for all strictly ordered tour positions `i < j`. -/
theorem TSPTWProblem.serviceTime_add_duration_le_serviceTime
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c)
    (π : Fin (n + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    ∀ j : Fin (n + 1), i < j →
      inst.serviceTime π i + inst.duration (π i) (π j) ≤ inst.serviceTime π j := by
  refine Fin.induction (fun hlt ↦ absurd hlt (Fin.not_lt_zero i)) fun k ih hlt ↦ ?_
  rw [inst.serviceTime_succ]; refine le_trans ?_ (le_max_left _ _)
  by_cases hEq : i = k.castSucc
  · subst hEq; exact le_rfl
  · have h1 := ih (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hEq)
    have h2 := hTri (π i) (π k.castSucc) (π k.succ); linarith

/-- Combined triangle-inequality lower bound for `serviceTime` at any strictly later position. -/
theorem TSPTWProblem.max_serviceTime_add_duration_ready_le
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c)
    (π : Fin (n + 1) → Fin (n + 1)) {i j : Fin (n + 1)} (hij : i < j) :
    max (inst.serviceTime π i + inst.duration (π i) (π j)) (inst.ready (π j)) ≤
      inst.serviceTime π j :=
  max_le (inst.serviceTime_add_duration_le_serviceTime hTri π i j hij)
    (inst.ready_le_serviceTime π (Nat.lt_of_le_of_lt (Nat.zero_le i.1) hij))
end ServiceTimes

/-- Euclidean tour length returning to the starting node:
`f(π) = ∑_{i : Fin n} ‖x_{π_i} - x_{π_{i+1}}‖ + ‖x_{π_n} - x_{π_0}‖`. -/
noncomputable def tsptwTourLength {n d : ℕ}
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (π : Fin (n + 1) → Fin (n + 1)) : ℝ :=
  (∑ i : Fin n, ‖coords (π i.castSucc) - coords (π i.succ)‖) +
    ‖coords (π (Fin.last n)) - coords (π 0)‖

lemma tsptwTourLength_def {n d : ℕ} (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (π : Fin (n + 1) → Fin (n + 1)) :
    tsptwTourLength coords π =
      (∑ i : Fin n, ‖coords (π i.castSucc) - coords (π i.succ)‖) +
        ‖coords (π (Fin.last n)) - coords (π 0)‖ := by rfl

/-- The Euclidean tour length is always nonnegative. -/
theorem tsptwTourLength_nonneg {n d : ℕ} (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (π : Fin (n + 1) → Fin (n + 1)) : 0 ≤ tsptwTourLength coords π :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

/-- Equality constraints for TSPTW routes: index `0` encodes `π 0 = 0` (depot start) and index
`i.succ` encodes `∑_t 1_{π_t = i.succ} - 1 = 0` (each customer visited once). -/
def tsptwVisitConstraint {n : ℕ} (π : Fin (n + 1) → Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.cases ((π 0).1 : ℝ) fun i ↦
    (∑ t : Fin (n + 1), if π t = i.succ then (1 : ℝ) else 0) - 1

@[simp] lemma tsptwVisitConstraint_zero {n : ℕ} (π : Fin (n + 1) → Fin (n + 1)) :
    tsptwVisitConstraint π 0 = ((π 0).1 : ℝ) := by rfl
@[simp] lemma tsptwVisitConstraint_succ {n : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (i : Fin n) :
    tsptwVisitConstraint π i.succ =
      (∑ t : Fin (n + 1), if π t = i.succ then (1 : ℝ) else 0) - 1 := by rfl

/-- The TSPTW equality constraints vanish simultaneously iff `π` is a permutation of
`Fin (n + 1)` starting at the depot `0`. -/
theorem tsptwVisitConstraint_eq_zero_iff {n : ℕ} (π : Fin (n + 1) → Fin (n + 1)) :
    (∀ k : Fin (n + 1), tsptwVisitConstraint π k = 0) ↔ Function.Bijective π ∧ π 0 = 0 := by
  constructor
  · intro h
    have h0 : π 0 = 0 := by simpa using h 0
    refine ⟨Finite.surjective_iff_bijective.mp fun v ↦ Fin.cases ⟨0, h0⟩ (fun i ↦ ?_) v, h0⟩
    have hi := h i.succ
    simp only [tsptwVisitConstraint_succ, sub_eq_zero, Finset.sum_boole] at hi
    obtain ⟨t, ht⟩ := Finset.card_pos.mp ((Nat.cast_eq_one.mp hi) ▸ Nat.zero_lt_one)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  · rintro ⟨hbij, h0⟩ k
    refine Fin.cases (by simp [h0]) (fun i ↦ ?_) k
    obtain ⟨t₀, ht₀⟩ := hbij.surjective i.succ
    have huniq : ∀ t : Fin (n + 1), π t = i.succ ↔ t = t₀ := fun t ↦
      ⟨fun h ↦ hbij.injective (h.trans ht₀.symm), fun h ↦ h ▸ ht₀⟩
    simp [tsptwVisitConstraint_succ, huniq]

section RoutingEmbedding
variable {n d : ℕ} (inst : TSPTWProblem n d)

/-- Embed a `TSPTWProblem n d` into the unified `RoutingProblem n (n + 1) n (n + 1)` framework. -/
noncomputable def TSPTWProblem.toRoutingProblem : RoutingProblem n (n + 1) n (n + 1) where
  obj := tsptwTourLength inst.coords
  ineq π i := inst.serviceTime π i.succ - inst.due (π i.succ)
  eq := tsptwVisitConstraint

@[simp] lemma TSPTWProblem.toRoutingProblem_obj (π : Fin (n + 1) → Fin (n + 1)) :
    inst.toRoutingProblem.obj π = tsptwTourLength inst.coords π := by rfl
@[simp] lemma TSPTWProblem.toRoutingProblem_ineq (π : Fin (n + 1) → Fin (n + 1)) (i : Fin n) :
    inst.toRoutingProblem.ineq π i = inst.serviceTime π i.succ - inst.due (π i.succ) := by rfl
@[simp] lemma TSPTWProblem.toRoutingProblem_eq (π : Fin (n + 1) → Fin (n + 1))
    (k : Fin (n + 1)) : inst.toRoutingProblem.eq π k = tsptwVisitConstraint π k := by rfl

/-- Characterization of the feasible tour set of a TSPTW instance as a `RoutingProblem`. -/
theorem TSPTWProblem.mem_feasibleSet_toRoutingProblem_iff (π : Fin (n + 1) → Fin (n + 1)) :
    π ∈ inst.toRoutingProblem.feasibleSet ↔
      (Function.Bijective π ∧ π 0 = 0) ∧
        ∀ i : Fin n, inst.serviceTime π i.succ ≤ inst.due (π i.succ) := by
  rw [RoutingProblem.mem_feasibleSet_iff, and_comm]
  simp only [toRoutingProblem_ineq, toRoutingProblem_eq, sub_nonpos,
    tsptwVisitConstraint_eq_zero_iff]

/-- Every feasible TSPTW tour starts at the depot `0`. -/
lemma TSPTWProblem.exists_feasible_start_zero
    (hFeas : inst.toRoutingProblem.feasibleSet.Nonempty) :
    ∃ π ∈ inst.toRoutingProblem.feasibleSet, π ⟨0, Nat.succ_pos n⟩ = 0 :=
  let ⟨π, hπ⟩ := hFeas; ⟨π, hπ, ((inst.mem_feasibleSet_toRoutingProblem_iff π).mp hπ).1.2⟩

/-- Explicit `ℓ₁` penalty formula on a TSPTW instance: tour length plus `ρ` times total customer
time-window violation. -/
theorem TSPTWProblem.l1Penalty_toRoutingProblem (ρ : ℝ) (π : Fin (n + 1) → Fin (n + 1)) :
    inst.toRoutingProblem.l1Penalty ρ π =
      tsptwTourLength inst.coords π +
        ρ * ∑ i : Fin n, max (inst.serviceTime π i.succ - inst.due (π i.succ)) 0 := by
  rw [RoutingProblem.l1Penalty_def, RoutingProblem.ineqViolation_def]; rfl

/-- When the depot due time is nonnegative, summing time-window violations over all `n + 1`
positions agrees with the `n`-customer `ℓ₁` penalty. -/
theorem TSPTWProblem.l1Penalty_toRoutingProblem_eq_sum_all (ρ : ℝ)
    (π : Fin (n + 1) → Fin (n + 1)) (hDue0 : 0 ≤ inst.due (π 0)) :
    inst.toRoutingProblem.l1Penalty ρ π =
      tsptwTourLength inst.coords π +
        ρ * ∑ t : Fin (n + 1), max (inst.serviceTime π t - inst.due (π t)) 0 := by
  rw [inst.l1Penalty_toRoutingProblem, Fin.sum_univ_succ, inst.serviceTime_zero,
    max_eq_right (by linarith : 0 - inst.due (π 0) ≤ 0), zero_add]
end RoutingEmbedding
end TSPTWFormulation

section LookaheadInitializers

/-- Set of nodes in `Fin (n + 1)` not yet visited in the partial route `pref`. -/
def tsptwUnvisited {n : ℕ} (pref : List (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (· ∉ pref)

@[simp] lemma mem_tsptwUnvisited_iff {n : ℕ} (pref : List (Fin (n + 1))) (v : Fin (n + 1)) :
    v ∈ tsptwUnvisited pref ↔ v ∉ pref := by simp [tsptwUnvisited]
lemma tsptwUnvisited_eq_sdiff {n : ℕ} (pref : List (Fin (n + 1))) :
    tsptwUnvisited pref = Finset.univ \ pref.toFinset := by ext v; simp

section LookaheadMethods
variable {n d : ℕ} (inst : TSPTWProblem n d)

/-- Single-step lookahead (SSL) overestimation initializer for TSPTW: returns all unvisited nodes
if every unvisited node can be reached within its due time from the prefix end, and `∅`
otherwise. -/
noncomputable def TSPTWProblem.tsptwSSL (pref : List (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical
  exact if hne : pref ≠ [] then
    if ∀ v ∈ tsptwUnvisited pref,
        max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) v) (inst.ready v) ≤
          inst.due v then tsptwUnvisited pref else ∅
  else ∅

@[simp] lemma TSPTWProblem.tsptwSSL_nil : inst.tsptwSSL [] = ∅ := by
  classical simp [TSPTWProblem.tsptwSSL]

lemma TSPTWProblem.mem_tsptwSSL_iff (pref : List (Fin (n + 1))) (v : Fin (n + 1)) :
    v ∈ inst.tsptwSSL pref ↔
      ∃ hne : pref ≠ [], v ∈ tsptwUnvisited pref ∧
        ∀ w ∈ tsptwUnvisited pref,
          max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) w) (inst.ready w) ≤
            inst.due w := by
  classical unfold TSPTWProblem.tsptwSSL; split_ifs with hne hall
  · exact ⟨fun hv ↦ ⟨hne, hv, hall⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  · exact ⟨fun hv ↦ absurd hv (Finset.notMem_empty v), fun ⟨_, _, h⟩ ↦ absurd h hall⟩
  · exact ⟨fun hv ↦ absurd hv (Finset.notMem_empty v), fun ⟨h, _, _⟩ ↦ absurd h hne⟩

lemma TSPTWProblem.tsptwSSL_subset_unvisited (pref : List (Fin (n + 1))) :
    inst.tsptwSSL pref ⊆ tsptwUnvisited pref :=
  fun v hv ↦ ((inst.mem_tsptwSSL_iff pref v).mp hv).2.1

/-- Two-step lookahead (TSL) overestimation initializer for TSPTW: keeps each unvisited candidate
`w` that is immediately time-window feasible and from which every remaining unvisited node `v ≠ w`
remains time-window feasible in one step. -/
noncomputable def TSPTWProblem.tsptwTSL (pref : List (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical
  exact if hne : pref ≠ [] then
    (tsptwUnvisited pref).filter fun w ↦
      let τ' := max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) w)
        (inst.ready w)
      τ' ≤ inst.due w ∧ ∀ v ∈ (tsptwUnvisited pref).erase w,
        max (τ' + inst.duration w v) (inst.ready v) ≤ inst.due v
  else ∅

@[simp] lemma TSPTWProblem.tsptwTSL_nil : inst.tsptwTSL [] = ∅ := by
  classical simp [TSPTWProblem.tsptwTSL]

lemma TSPTWProblem.mem_tsptwTSL_iff (pref : List (Fin (n + 1))) (w : Fin (n + 1)) :
    w ∈ inst.tsptwTSL pref ↔
      ∃ hne : pref ≠ [], w ∈ tsptwUnvisited pref ∧
        let τ' := max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) w)
          (inst.ready w)
        τ' ≤ inst.due w ∧ ∀ v ∈ (tsptwUnvisited pref).erase w,
          max (τ' + inst.duration w v) (inst.ready v) ≤ inst.due v := by
  classical unfold TSPTWProblem.tsptwTSL; split_ifs with hne
  · simp [hne]
  · exact ⟨fun hw ↦ absurd hw (Finset.notMem_empty w), fun ⟨h, _⟩ ↦ absurd h hne⟩

lemma TSPTWProblem.tsptwTSL_subset_unvisited (pref : List (Fin (n + 1))) :
    inst.tsptwTSL pref ⊆ tsptwUnvisited pref :=
  fun w hw ↦ ((inst.mem_tsptwTSL_iff pref w).mp hw).2.1

/-- Under the triangle inequality on durations, two-step lookahead refines single-step lookahead:
`tsptwTSL pref ⊆ tsptwSSL pref`. -/
theorem TSPTWProblem.tsptwTSL_subset_tsptwSSL
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c)
    (pref : List (Fin (n + 1))) : inst.tsptwTSL pref ⊆ inst.tsptwSSL pref := by
  intro w hw
  obtain ⟨hne, hwUnv, h1, h2⟩ := (inst.mem_tsptwTSL_iff pref w).mp hw
  refine (inst.mem_tsptwSSL_iff pref w).mpr ⟨hne, hwUnv, fun v hvUnv ↦ ?_⟩
  by_cases hvw : v = w
  · simpa [hvw] using h1
  · have hstep := h2 v (Finset.mem_erase.mpr ⟨hvw, hvUnv⟩)
    have hdur := hTri (pref.getLast hne) w v
    have hτ' : inst.prefixServiceTime pref + inst.duration (pref.getLast hne) w ≤
        max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) w) (inst.ready w) :=
      le_max_left _ _
    exact max_le (by linarith [(max_le_iff.mp hstep).1]) (max_le_iff.mp hstep).2

/-- Under the triangle inequality, two-step lookahead contains the exact TSPTW potential set at
every intermediate prefix depth. -/
theorem TSPTWProblem.potentialSet_subset_tsptwTSL
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c)
    {pref : List (Fin (n + 1))} (h1 : 1 ≤ pref.length) (hlt : pref.length < n + 1) :
    inst.toRoutingProblem.potentialSet pref ⊆ inst.tsptwTSL pref := by
  intro w hw
  obtain ⟨π, hπC, hπext⟩ := (inst.toRoutingProblem.mem_potentialSet_iff pref w).mp hw
  obtain ⟨⟨hbij, _⟩, hdue⟩ := (inst.mem_feasibleSet_toRoutingProblem_iff π).mp hπC
  obtain ⟨_, hprefExt, hπw⟩ := (routeExtends_append_singleton_iff pref w π).mp hπext
  obtain ⟨_, hprefGet⟩ := (routeExtends_iff pref π).mp hprefExt
  have hne : pref ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  have hwUnv : w ∈ tsptwUnvisited pref := by
    rw [mem_tsptwUnvisited_iff]; intro hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hEq : π ⟨i, Nat.lt_trans hi hlt⟩ = π ⟨pref.length, hlt⟩ := by
      rw [hprefGet ⟨i, Nat.lt_trans hi hlt⟩ hi, hget, hπw]
    have hval := congrArg Fin.val (hbij.injective hEq); simp at hval; omega
  let m : Fin n := ⟨pref.length - 1, by omega⟩
  have hprefEq : pref = routePrefix π (k := m.1 + 1) (by omega) :=
    List.ext_getElem (by simp [m]; omega) fun i hi _ ↦ by
      rw [getElem_routePrefix]; exact (hprefGet ⟨i, Nat.lt_trans hi hlt⟩ hi).symm
  have hτ : inst.prefixServiceTime pref = inst.serviceTime π m.castSucc := by
    rw [hprefEq, inst.prefixServiceTime_routePrefix π (k := m.1) (by omega)]; rfl
  have hlast : pref.getLast hne = π m.castSucc := by
    rw [List.getLast_eq_getElem]; exact (hprefGet m.castSucc (by simp [m]; omega)).symm
  have hπsucc : π m.succ = w := by
    rw [(Fin.ext (by simp [m]; omega) : m.succ = ⟨pref.length, hlt⟩), hπw]
  have hτ' :
      max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) w) (inst.ready w) =
        inst.serviceTime π m.succ := by rw [hτ, hlast, ← hπsucc, inst.serviceTime_succ]
  refine (inst.mem_tsptwTSL_iff pref w).mpr ⟨hne, hwUnv, by rw [hτ', ← hπsucc]; exact hdue m, ?_⟩
  intro v hvErase
  obtain ⟨hvw, hvUnv⟩ := Finset.mem_erase.mp hvErase
  obtain ⟨j, hj⟩ := hbij.surjective v
  have hmj : m.succ < j := by
    by_contra hnot
    have hle : j.1 ≤ pref.length := by
      have : j.1 ≤ m.succ.1 := Nat.le_of_not_lt hnot; simp only [Fin.val_succ, m] at this; omega
    by_cases hltj : j.1 < pref.length
    · exact (mem_tsptwUnvisited_iff pref v).mp hvUnv
        (by rw [← hj, hprefGet j hltj]; exact List.getElem_mem hltj)
    · exact hvw (by rw [← hj, (Fin.ext (by dsimp; omega) : j = ⟨pref.length, hlt⟩), hπw])
  have hjPos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le m.succ.1) hmj
  let j' : Fin n := ⟨j.1 - 1, by omega⟩
  rw [hτ', ← hπsucc, ← hj]
  exact le_trans (inst.max_serviceTime_add_duration_ready_le hTri π hmj)
    ((Fin.ext (by simp [j']; omega) : j = j'.succ) ▸ hdue j')

private lemma TSPTWProblem.initReachable_nodup_and_due
    {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}
    (hSub : ∀ pref, initMask pref ⊆ tsptwUnvisited pref)
    (hStep : ∀ pref (hne : pref ≠ []) v, v ∈ initMask pref →
      max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) v) (inst.ready v) ≤
        inst.due v) :
    ∀ {pref : List (Fin (n + 1))}, InitReachable initMask pref →
      pref.Nodup ∧
        ∀ (k : ℕ) (hk : k + 1 < pref.length),
          inst.prefixServiceTime (pref.take (k + 2)) ≤ inst.due (pref[k + 1]'hk)
  | _, InitReachable.base => ⟨List.nodup_singleton 0, fun _ hk ↦ absurd hk (by simp)⟩
  | _, @InitReachable.step _ _ p w hprev hw => by
    obtain ⟨hnodup, hdue⟩ := initReachable_nodup_and_due hSub hStep hprev
    have hne : p ≠ [] :=
      List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hprev.length_pos)
    have hwNotMem : w ∉ p := (mem_tsptwUnvisited_iff p w).mp (hSub p hw)
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnodup, List.nodup_singleton w,
        fun _ hx _ hy hxy ↦ hwNotMem ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)⟩
    · simp only [List.length_append, List.length_singleton] at hk
      by_cases hlt : k + 1 < p.length
      · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt]
        exact hdue k hlt
      · have hEq : k + 1 = p.length := by omega
        rw [List.take_of_length_le (by simp; omega), List.getElem_append_right (by omega)]
        simp only [hEq, List.getElem_singleton]
        rw [inst.prefixServiceTime_append_singleton hne]; exact hStep p hne w hw

private lemma TSPTWProblem.subset_potentialSet_last_of_step_feasible
    {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}
    (hSub : ∀ pref, initMask pref ⊆ tsptwUnvisited pref)
    (hStep : ∀ pref (hne : pref ≠ []) v, v ∈ initMask pref →
      max (inst.prefixServiceTime pref + inst.duration (pref.getLast hne) v) (inst.ready v) ≤
        inst.due v)
    {pref : List (Fin (n + 1))} (hR : InitReachable initMask pref)
    (hlen : pref.length + 1 = n + 1) :
    initMask pref ⊆ inst.toRoutingProblem.potentialSet pref := by
  intro v hv
  rw [inst.toRoutingProblem.mem_potentialSet_iff_last hlen v,
    inst.mem_feasibleSet_toRoutingProblem_iff]
  obtain ⟨hnodup, hdue⟩ := inst.initReachable_nodup_and_due hSub hStep (InitReachable.step hR hv)
  let π : Fin (n + 1) → Fin (n + 1) := fun i ↦
    (pref ++ [v])[i.1]'(by simp only [List.length_append, List.length_singleton]; omega)
  refine ⟨⟨Finite.injective_iff_bijective.mp fun _ _ hij ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij), ?_⟩, fun i ↦ ?_⟩
  · have hpos : 0 < pref.length := Nat.lt_of_lt_of_le Nat.zero_lt_one hR.length_pos
    change (pref ++ [v])[0]'(by simp) = 0
    rw [List.getElem_append_left hpos]; exact hR.head_eq_zero hpos
  · have htakeEq : (pref ++ [v]).take (i.1 + 2) = routePrefix π (k := i.1 + 2) (by omega) :=
      List.ext_getElem (by simp; omega) fun j hj _ ↦ by simp [π, getElem_routePrefix]
    have hstep := hdue i.1 (by simp only [List.length_append, List.length_singleton]; omega)
    rw [htakeEq, inst.prefixServiceTime_routePrefix π (k := i.1 + 1) (by omega)] at hstep
    exact hstep

/-- Under the triangle inequality on durations, two-step lookahead `tsptwTSL` is a valid
overestimation initializer for TSPTW. -/
theorem TSPTWProblem.isValidOverestimator_tsptwTSL
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c) :
    IsValidOverestimator inst.toRoutingProblem inst.tsptwTSL := by
  rw [isValidOverestimator_iff]
  exact ⟨fun _ h1 hlt ↦ inst.potentialSet_subset_tsptwTSL hTri h1 hlt,
    fun _ hR hlen ↦ inst.subset_potentialSet_last_of_step_feasible inst.tsptwTSL_subset_unvisited
      (fun pref _ v hv ↦ ((inst.mem_tsptwTSL_iff pref v).mp hv).2.2.1) hR hlen⟩

/-- Under the triangle inequality on durations, single-step lookahead `tsptwSSL` is a valid
overestimation initializer for TSPTW. -/
theorem TSPTWProblem.isValidOverestimator_tsptwSSL
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c) :
    IsValidOverestimator inst.toRoutingProblem inst.tsptwSSL := by
  rw [isValidOverestimator_iff]
  exact ⟨fun _ h1 hlt ↦
      (inst.potentialSet_subset_tsptwTSL hTri h1 hlt).trans
        (inst.tsptwTSL_subset_tsptwSSL hTri _),
    fun _ hR hlen ↦ inst.subset_potentialSet_last_of_step_feasible inst.tsptwSSL_subset_unvisited
      (fun pref _ v hv ↦ let ⟨_, hvu, hall⟩ := (inst.mem_tsptwSSL_iff pref v).mp hv; hall v hvu)
      hR hlen⟩

private lemma TSPTWProblem.lazyMask_valid_of_overestimator
    (hFeas : inst.toRoutingProblem.feasibleSet.Nonempty)
    {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}
    (hValidInit : IsValidOverestimator inst.toRoutingProblem initMask)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    (∀ π ∈ (lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hFeas) initMask hValidInit logits).support,
      π ∈ inst.toRoutingProblem.feasibleSet) ∧
    (∀ π ∈ inst.toRoutingProblem.feasibleSet,
      0 < lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hFeas) initMask hValidInit logits π) := by
  have hV := proposition_lazyMask_validity inst.toRoutingProblem (Nat.succ_pos n)
    (inst.exists_feasible_start_zero hFeas) initMask hValidInit logits
  exact ⟨fun π hπ ↦ (hV.1 π hπ).1,
    fun π hπ ↦ hV.2 π hπ ((inst.mem_feasibleSet_toRoutingProblem_iff π).mp hπ).1.2⟩

/-- Validity of unbounded-budget LazyMask decoding on TSPTW with SSL initialization: every
generated tour is feasible, and every feasible tour receives strictly positive probability. -/
theorem TSPTWProblem.tsptw_lazyMask_ssl_valid
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c)
    (hFeas : inst.toRoutingProblem.feasibleSet.Nonempty)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    (∀ π ∈ (lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hFeas) inst.tsptwSSL
        (inst.isValidOverestimator_tsptwSSL hTri) logits).support,
      π ∈ inst.toRoutingProblem.feasibleSet) ∧
    (∀ π ∈ inst.toRoutingProblem.feasibleSet,
      0 < lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hFeas) inst.tsptwSSL
        (inst.isValidOverestimator_tsptwSSL hTri) logits π) :=
  inst.lazyMask_valid_of_overestimator hFeas (inst.isValidOverestimator_tsptwSSL hTri) logits

/-- Validity of unbounded-budget LazyMask decoding on TSPTW with TSL initialization: every
generated tour is feasible, and every feasible tour receives strictly positive probability. -/
theorem TSPTWProblem.tsptw_lazyMask_tsl_valid
    (hTri : ∀ a b c : Fin (n + 1), inst.duration a c ≤ inst.duration a b + inst.duration b c)
    (hFeas : inst.toRoutingProblem.feasibleSet.Nonempty)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    (∀ π ∈ (lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hFeas) inst.tsptwTSL
        (inst.isValidOverestimator_tsptwTSL hTri) logits).support,
      π ∈ inst.toRoutingProblem.feasibleSet) ∧
    (∀ π ∈ inst.toRoutingProblem.feasibleSet,
      0 < lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hFeas) inst.tsptwTSL
        (inst.isValidOverestimator_tsptwTSL hTri) logits π) :=
  inst.lazyMask_valid_of_overestimator hFeas (inst.isValidOverestimator_tsptwTSL hTri) logits

/-- Every tour generated by finite-budget LazyMask with SSL initialization is a permutation of
`Fin (n + 1)` starting at depot `0`. -/
theorem TSPTWProblem.tsptw_lazyMask_bounded_ssl_bijective (R : ℕ)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) {π : Fin (n + 1) → Fin (n + 1)}
    (hπ : π ∈ (lazyMaskBoundedPMF (n + 1) R inst.tsptwSSL logits).support) :
    Function.Bijective π ∧ π 0 = 0 :=
  lazyMaskBoundedPMF_bijective_of_mem_support R inst.tsptwSSL
    (fun pref ↦ tsptwUnvisited_eq_sdiff pref ▸ inst.tsptwSSL_subset_unvisited pref) logits hπ

/-- Every tour generated by finite-budget LazyMask with TSL initialization is a permutation of
`Fin (n + 1)` starting at depot `0`. -/
theorem TSPTWProblem.tsptw_lazyMask_bounded_tsl_bijective (R : ℕ)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) {π : Fin (n + 1) → Fin (n + 1)}
    (hπ : π ∈ (lazyMaskBoundedPMF (n + 1) R inst.tsptwTSL logits).support) :
    Function.Bijective π ∧ π 0 = 0 :=
  lazyMaskBoundedPMF_bijective_of_mem_support R inst.tsptwTSL
    (fun pref ↦ tsptwUnvisited_eq_sdiff pref ▸ inst.tsptwTSL_subset_unvisited pref) logits hπ
end LookaheadMethods
end LookaheadInitializers

section HardInstanceGeneration
variable {n d : ℕ} (inst : TSPTWProblem n d)

/-- Cumulative travel-plus-service duration along a route `π` without waiting: `d_0 = 0` and
`d_{i+1} = d_i + w_{π_i, π_{i+1}}`. -/
def TSPTWProblem.cumulativeDuration (π : Fin (n + 1) → Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.induction 0 fun i prev ↦ prev + inst.duration (π i.castSucc) (π i.succ)

@[simp] lemma TSPTWProblem.cumulativeDuration_zero (π : Fin (n + 1) → Fin (n + 1)) :
    inst.cumulativeDuration π 0 = 0 := by simp [TSPTWProblem.cumulativeDuration]
@[simp] lemma TSPTWProblem.cumulativeDuration_succ (π : Fin (n + 1) → Fin (n + 1)) (i : Fin n) :
    inst.cumulativeDuration π i.succ =
      inst.cumulativeDuration π i.castSucc + inst.duration (π i.castSucc) (π i.succ) := by
  simp [TSPTWProblem.cumulativeDuration]

lemma TSPTWProblem.cumulativeDuration_nonneg
    (hNonneg : ∀ a b : Fin (n + 1), 0 ≤ inst.duration a b) (π : Fin (n + 1) → Fin (n + 1)) :
    ∀ k : Fin (n + 1), 0 ≤ inst.cumulativeDuration π k :=
  Fin.induction (by simp) fun _ ih ↦ by
    rw [inst.cumulativeDuration_succ]; exact add_nonneg ih (hNonneg _ _)

/-- Whenever every customer ready time lies at or below the cumulative duration along `π`, no
waiting occurs and `serviceTime π k = cumulativeDuration π k` at every step `k`. -/
theorem TSPTWProblem.serviceTime_eq_cumulativeDuration (π : Fin (n + 1) → Fin (n + 1))
    (hReady : ∀ i : Fin n, inst.ready (π i.succ) ≤ inst.cumulativeDuration π i.succ) :
    ∀ k : Fin (n + 1), inst.serviceTime π k = inst.cumulativeDuration π k :=
  Fin.induction (by simp) fun i ih ↦ by
    rw [inst.serviceTime_succ, ih, ← inst.cumulativeDuration_succ]; exact max_eq_left (hReady i)

/-- Hard TSPTW instance generation feasibility theorem: any depot-starting permutation `π` whose
cumulative durations lie inside every customer's time window `[e_{π_{i+1}}, l_{π_{i+1}}]` is
feasible for `inst`. -/
theorem TSPTWProblem.mem_feasibleSet_of_cumulativeDuration_windows
    {π : Fin (n + 1) → Fin (n + 1)} (hBij : Function.Bijective π) (h0 : π 0 = 0)
    (hReady : ∀ i : Fin n, inst.ready (π i.succ) ≤ inst.cumulativeDuration π i.succ)
    (hDue : ∀ i : Fin n, inst.cumulativeDuration π i.succ ≤ inst.due (π i.succ)) :
    π ∈ inst.toRoutingProblem.feasibleSet := by
  rw [inst.mem_feasibleSet_toRoutingProblem_iff]
  exact ⟨⟨hBij, h0⟩, fun i ↦ by
    rw [inst.serviceTime_eq_cumulativeDuration π hReady i.succ]; exact hDue i⟩

/-- Clamped centered-window specialization of hard TSPTW generation: for nonnegative durations
and offsets `δe, δl ≥ 0`, setting `e_{π_{i+1}} = max (d_{i+1} - δe i) 0` and
`l_{π_{i+1}} = d_{i+1} + δl i` guarantees feasibility of `π`. -/
theorem TSPTWProblem.mem_feasibleSet_of_centered_windows
    (hNonneg : ∀ a b : Fin (n + 1), 0 ≤ inst.duration a b)
    {π : Fin (n + 1) → Fin (n + 1)} (hBij : Function.Bijective π) (h0 : π 0 = 0)
    (δe δl : Fin n → ℝ) (hδe : ∀ i : Fin n, 0 ≤ δe i) (hδl : ∀ i : Fin n, 0 ≤ δl i)
    (hReady : ∀ i : Fin n,
      inst.ready (π i.succ) = max (inst.cumulativeDuration π i.succ - δe i) 0)
    (hDue : ∀ i : Fin n, inst.due (π i.succ) = inst.cumulativeDuration π i.succ + δl i) :
    π ∈ inst.toRoutingProblem.feasibleSet :=
  inst.mem_feasibleSet_of_cumulativeDuration_windows hBij h0
    (fun i ↦ by
      rw [hReady i]
      exact max_le (by linarith [hδe i]) (inst.cumulativeDuration_nonneg hNonneg π i.succ))
    (fun i ↦ by rw [hDue i]; linarith [hδl i])
end HardInstanceGeneration

section FeasibilityDilemma

private lemma norm_toLp_pair_zero_sub (a b : ℝ) :
    ‖WithLp.toLp 2 ![a, (0 : ℝ)] - WithLp.toLp 2 ![b, (0 : ℝ)]‖ = |a - b| := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

private def tsptwDilemmaX : Fin 3 → ℝ := ![0, 2, 1]
private noncomputable def tsptwDilemmaCoords (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![tsptwDilemmaX i, 0]
private lemma tsptwDilemma_norm (i j : Fin 3) :
    ‖tsptwDilemmaCoords i - tsptwDilemmaCoords j‖ = |tsptwDilemmaX i - tsptwDilemmaX j| :=
  norm_toLp_pair_zero_sub _ _
private lemma tsptwDilemma_unvisited_depot (x : Fin 3) :
    x ∈ tsptwUnvisited [0] ↔ x = 1 ∨ x = 2 := by fin_cases x <;> simp

/-- Concrete 3-node Euclidean TSPTW instance in `ℝ²` (depot at `(0, 0)`, customer `1` at `(2, 0)`
with window `[0, 10]`, customer `2` at `(1, 0)` with window `[0, 2]`, and Euclidean travel
durations) witnessing the feasibility dilemma and strict TSL refinement over SSL. -/
noncomputable def tsptwDilemmaInstance : TSPTWProblem 2 2 where
  coords := tsptwDilemmaCoords
  ready := ![0, 0, 0]
  due := ![10, 10, 2]
  duration i j := ‖tsptwDilemmaCoords i - tsptwDilemmaCoords j‖

/-- The Euclidean durations of `tsptwDilemmaInstance` satisfy the triangle inequality. -/
theorem tsptwDilemmaInstance_triangle (a b c : Fin 3) :
    tsptwDilemmaInstance.duration a c ≤
      tsptwDilemmaInstance.duration a b + tsptwDilemmaInstance.duration b c :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The feasible tour `(0, 2, 1)` for `tsptwDilemmaInstance`. -/
def tsptwDilemmaTour : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The infeasible permutation `(0, 1, 2)` for `tsptwDilemmaInstance`. -/
def tsptwDilemmaInfeasibleTour : Fin 3 → Fin 3 := ![0, 1, 2]

/-- The tour `(0, 2, 1)` is feasible for `tsptwDilemmaInstance`. -/
theorem tsptwDilemmaTour_mem_feasibleSet :
    tsptwDilemmaTour ∈ tsptwDilemmaInstance.toRoutingProblem.feasibleSet := by
  rw [tsptwDilemmaInstance.mem_feasibleSet_toRoutingProblem_iff]
  refine ⟨⟨Finite.injective_iff_bijective.mp fun a b hab ↦ ?_, rfl⟩, fun i ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [tsptwDilemmaTour] at hab ⊢
  · fin_cases i
    · change tsptwDilemmaInstance.serviceTime tsptwDilemmaTour (0 : Fin 2).succ ≤
        tsptwDilemmaInstance.due 2
      rw [TSPTWProblem.serviceTime_succ, Fin.castSucc_zero, TSPTWProblem.serviceTime_zero]
      simp only [tsptwDilemmaTour, tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one]; norm_num
    · change tsptwDilemmaInstance.serviceTime tsptwDilemmaTour (1 : Fin 2).succ ≤
        tsptwDilemmaInstance.due 1
      rw [TSPTWProblem.serviceTime_succ]
      change max (tsptwDilemmaInstance.serviceTime tsptwDilemmaTour (0 : Fin 2).succ +
        tsptwDilemmaInstance.duration 2 1) 0 ≤ 10
      rw [TSPTWProblem.serviceTime_succ, Fin.castSucc_zero, TSPTWProblem.serviceTime_zero]
      simp only [tsptwDilemmaTour, tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one]; norm_num

/-- Exact Euclidean tour length of `tsptwDilemmaTour` is `4`. -/
theorem tsptwDilemmaTour_tourLength :
    tsptwTourLength tsptwDilemmaInstance.coords tsptwDilemmaTour = 4 := by
  rw [tsptwTourLength_def, Fin.sum_univ_two]
  change ‖tsptwDilemmaCoords 0 - tsptwDilemmaCoords 2‖ +
    ‖tsptwDilemmaCoords 2 - tsptwDilemmaCoords 1‖ +
    ‖tsptwDilemmaCoords 1 - tsptwDilemmaCoords 0‖ = 4
  simp only [tsptwDilemma_norm, tsptwDilemmaX]; norm_num

/-- Visiting customer `1` before customer `2` misses customer `2`'s due time (`3 > 2`). -/
theorem tsptwDilemmaInfeasibleTour_not_mem_feasibleSet :
    tsptwDilemmaInfeasibleTour ∉ tsptwDilemmaInstance.toRoutingProblem.feasibleSet := by
  intro hmem
  have h2 := ((tsptwDilemmaInstance.mem_feasibleSet_toRoutingProblem_iff _).mp hmem).2 1
  rw [TSPTWProblem.serviceTime_succ] at h2
  change max (tsptwDilemmaInstance.serviceTime tsptwDilemmaInfeasibleTour (0 : Fin 2).succ +
    tsptwDilemmaInstance.duration 1 2) 0 ≤ 2 at h2
  rw [TSPTWProblem.serviceTime_succ, Fin.castSucc_zero, TSPTWProblem.serviceTime_zero] at h2
  simp only [tsptwDilemmaInfeasibleTour, tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one] at h2
  norm_num at h2

/-- The feasible set of `tsptwDilemmaInstance` is the singleton `{tsptwDilemmaTour}`. -/
theorem tsptwDilemmaInstance_feasibleSet_eq :
    tsptwDilemmaInstance.toRoutingProblem.feasibleSet = {tsptwDilemmaTour} := by
  ext π; rw [Finset.mem_singleton]
  refine ⟨fun hπ ↦ ?_, fun h ↦ h ▸ tsptwDilemmaTour_mem_feasibleSet⟩
  obtain ⟨⟨hbij, h0⟩, _⟩ := (tsptwDilemmaInstance.mem_feasibleSet_toRoutingProblem_iff π).mp hπ
  have h12 : π 1 ≠ π 2 := fun h ↦ absurd (hbij.injective h) (by decide)
  have hval : ∀ k : Fin 3, k ≠ 0 → π k = 1 ∨ π k = 2 := fun k hk ↦ by
    have hne : (π k).1 ≠ 0 := fun h ↦ hk (hbij.injective ((Fin.ext h).trans h0.symm))
    have hlt := (π k).2
    by_cases h1 : (π k).1 = 1
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext (by change (π k).1 = 2; omega))
  rcases hval 1 (by decide) with h1 | h1 <;> rcases hval 2 (by decide) with h2 | h2
  · exact absurd (h1.trans h2.symm) h12
  · have hEq : π = tsptwDilemmaInfeasibleTour :=
      funext fun i ↦ by fin_cases i <;> simp [tsptwDilemmaInfeasibleTour, h0, h1, h2]
    exact absurd (hEq ▸ hπ) tsptwDilemmaInfeasibleTour_not_mem_feasibleSet
  · exact funext fun i ↦ by fin_cases i <;> simp [tsptwDilemmaTour, h0, h1, h2]
  · exact absurd (h1.trans h2.symm) h12

/-- At the depot prefix `[0]`, the exact potential set of `tsptwDilemmaInstance` is `{2}`. -/
theorem tsptwDilemmaInstance_potentialSet_depot :
    tsptwDilemmaInstance.toRoutingProblem.potentialSet [0] = {2} := by
  ext v
  rw [RoutingProblem.mem_potentialSet_iff, tsptwDilemmaInstance_feasibleSet_eq,
    Finset.mem_singleton]
  constructor
  · rintro ⟨π, hπ, hext⟩
    rw [Finset.mem_singleton.mp hπ] at hext
    obtain ⟨_, _, hv⟩ := (routeExtends_append_singleton_iff [0] v tsptwDilemmaTour).mp hext
    simpa [tsptwDilemmaTour] using hv.symm
  · rintro rfl
    exact ⟨tsptwDilemmaTour, Finset.mem_singleton_self _,
      (routeExtends_append_singleton_iff [0] 2 tsptwDilemmaTour).mpr
        ⟨by simp, (routeExtends_singleton_iff 0 tsptwDilemmaTour).mpr ⟨by omega, rfl⟩, rfl⟩⟩

/-- Selecting customer `1` first leads to an empty potential set (dead end). -/
theorem tsptwDilemmaInstance_potentialSet_deadEnd :
    tsptwDilemmaInstance.toRoutingProblem.potentialSet [0, 1] = ∅ := by
  ext v
  simp only [RoutingProblem.mem_potentialSet_iff, tsptwDilemmaInstance_feasibleSet_eq,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro π rfl hext
  obtain ⟨_, h01, _⟩ := (routeExtends_append_singleton_iff [0, 1] v tsptwDilemmaTour).mp hext
  have h1 := ((routeExtends_iff [0, 1] tsptwDilemmaTour).mp h01).2 1 (by simp)
  simp [tsptwDilemmaTour] at h1

/-- Single-step lookahead at `[0]` accepts both customers `{1, 2}`. -/
theorem tsptwDilemmaInstance_tsptwSSL_depot : tsptwDilemmaInstance.tsptwSSL [0] = {1, 2} := by
  ext v
  rw [tsptwDilemmaInstance.mem_tsptwSSL_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨_, hv, _⟩ ↦ (tsptwDilemma_unvisited_depot v).mp hv,
    fun hv ↦ ⟨List.cons_ne_nil _ _, (tsptwDilemma_unvisited_depot v).mpr hv, fun w hw ↦ ?_⟩⟩
  rw [TSPTWProblem.prefixServiceTime_singleton, List.getLast_singleton]
  rcases (tsptwDilemma_unvisited_depot w).mp hw with rfl | rfl <;>
    · simp only [tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX]; norm_num

/-- After picking customer `1`, single-step lookahead detects infeasibility and returns `∅`. -/
theorem tsptwDilemmaInstance_tsptwSSL_deadEnd : tsptwDilemmaInstance.tsptwSSL [0, 1] = ∅ := by
  ext v
  simp only [tsptwDilemmaInstance.mem_tsptwSSL_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hne, _, hall⟩
  have h2 := hall 2 (by simp)
  have hpref : tsptwDilemmaInstance.prefixServiceTime [0, 1] = 2 := by
    change max (0 + ‖tsptwDilemmaCoords 0 - tsptwDilemmaCoords 1‖) 0 = 2
    simp only [tsptwDilemma_norm, tsptwDilemmaX]; norm_num
  rw [(rfl : ([0, 1] : List (Fin 3)).getLast hne = 1), hpref] at h2
  simp only [tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX] at h2; norm_num at h2

/-- Strict overestimation witness: customer `1` passes SSL at `[0]` yet does not belong to the
exact potential set `potentialSet [0]`, witnessing the TSPTW feasibility dilemma. -/
theorem tsptwDilemmaInstance_ssl_strict_overestimator :
    (1 : Fin 3) ∈ tsptwDilemmaInstance.tsptwSSL [0] \
      tsptwDilemmaInstance.toRoutingProblem.potentialSet [0] := by
  simp [tsptwDilemmaInstance_tsptwSSL_depot, tsptwDilemmaInstance_potentialSet_depot]

/-- Two-step lookahead at `[0]` eliminates customer `1` and matches the exact potential set
`{2}`. -/
theorem tsptwDilemmaInstance_tsptwTSL_depot : tsptwDilemmaInstance.tsptwTSL [0] = {2} := by
  ext w
  rw [tsptwDilemmaInstance.mem_tsptwTSL_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hwUnv, _, h2⟩
    rcases (tsptwDilemma_unvisited_depot w).mp hwUnv with rfl | rfl
    · have hbad := h2 2 (Finset.mem_erase.mpr
        ⟨by decide, (tsptwDilemma_unvisited_depot 2).mpr (Or.inr rfl)⟩)
      rw [TSPTWProblem.prefixServiceTime_singleton, List.getLast_singleton] at hbad
      simp only [tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX] at hbad; norm_num at hbad
    · rfl
  · rintro rfl
    refine ⟨List.cons_ne_nil _ _, (tsptwDilemma_unvisited_depot 2).mpr (Or.inr rfl), ?_,
      fun v hvErase ↦ ?_⟩
    · rw [TSPTWProblem.prefixServiceTime_singleton, List.getLast_singleton]
      simp only [tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX]; norm_num
    · obtain ⟨hvNe, hvUnv⟩ := Finset.mem_erase.mp hvErase
      have hv1 : v = 1 := ((tsptwDilemma_unvisited_depot v).mp hvUnv).resolve_right hvNe
      subst hv1; rw [TSPTWProblem.prefixServiceTime_singleton, List.getLast_singleton]
      simp only [tsptwDilemmaInstance, tsptwDilemma_norm, tsptwDilemmaX]; norm_num

/-- Strict refinement of TSL over SSL on `tsptwDilemmaInstance`. -/
theorem tsptwDilemmaInstance_tsl_ssubset_ssl :
    tsptwDilemmaInstance.tsptwTSL [0] ⊂ tsptwDilemmaInstance.tsptwSSL [0] := by
  rw [tsptwDilemmaInstance_tsptwTSL_depot, tsptwDilemmaInstance_tsptwSSL_depot]; decide

/-- Intended-domain non-vacuity witness for LazyMask with SSL: despite the dead end at `[0, 1]`,
unbounded-budget LazyMask generates exclusively `tsptwDilemmaTour` with strictly positive
probability for any neural policy logits. -/
theorem tsptwDilemmaInstance_lazyMask_ssl_valid (logits : List (Fin 3) → Fin 3 → ℝ) :
    let hFeas : tsptwDilemmaInstance.toRoutingProblem.feasibleSet.Nonempty :=
      ⟨tsptwDilemmaTour, tsptwDilemmaTour_mem_feasibleSet⟩
    let μ := lazyMaskPMF tsptwDilemmaInstance.toRoutingProblem (Nat.succ_pos 2)
      (tsptwDilemmaInstance.exists_feasible_start_zero hFeas) tsptwDilemmaInstance.tsptwSSL
      (tsptwDilemmaInstance.isValidOverestimator_tsptwSSL tsptwDilemmaInstance_triangle) logits
    (∀ π ∈ μ.support, π = tsptwDilemmaTour) ∧ 0 < μ tsptwDilemmaTour := by
  intro hFeas μ
  have hValid := tsptwDilemmaInstance.tsptw_lazyMask_ssl_valid tsptwDilemmaInstance_triangle
    hFeas logits
  exact ⟨fun π hπ ↦ Finset.mem_singleton.mp (tsptwDilemmaInstance_feasibleSet_eq ▸ hValid.1 π hπ),
    hValid.2 tsptwDilemmaTour tsptwDilemmaTour_mem_feasibleSet⟩

end FeasibilityDilemma

end Papers.arxiv_2505_17938

end

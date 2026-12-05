module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Bettina Klinz, Sonja
   Wogrin, "What Are We Clustering For? Establishing Performance Guarantees for Time Series
   Aggregation in Generation Expansion Planning", arXiv:2510.09357,
   https://arxiv.org/abs/2510.09357v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09357.Subproblems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Performance-Guaranteed Iterative Time-Series Aggregation Loop

Formalizes the iterative Time Series Aggregation (TSA) bound-refinement procedure, monotonic bound
updates, relative optimality gap stopping rule, and MILP and MIQP soundness and finite-termination
guarantees under standard Lean axioms:

1. **Iterate record & transition dynamics**: `TSAIterate`, `tsaInitIterate`, `tsaLBUpdate`,
   `tsaUBUpdate`, `tsaIncumbentUpdate`, `tsaStep`, and the multi-step execution trace `tsaRun`
   with cluster-count arithmetic (`K^i = K^0 + i * rho`), incumbent feasibility preservation,
   monotonic bound tightening (`J^LB` non-decreasing, `J^UB` non-increasing), and antitone
   relative optimality gap (`Optimization.relativeOptimalityGap`).
2. **Bounded termination & end-to-end soundness**: `tsaWhileAux`, `tsaTerminationIter`,
   `tsaTerminationIter_spec`, `tsaRun_milp_sound`, `tsaRun_miqp_sound`,
   `tsaRun_miqp_avgState_sound`, `tsaTerminationIter_milp_sound`,
   `tsaTerminationIter_miqp_sound`, `tsaTerminationIter_miqp_avgState_sound`, and a concrete
   multi-period storage-coupled execution witness (`tsaTerminationIter_miqpErratum_milp_witness`).

## Main declarations

- **Iterate & loop trace**: `TSAIterate`, `tsaInitIterate`, `tsaLBUpdate`, `tsaUBUpdate`,
  `tsaIncumbentUpdate`, `tsaStep`, `tsaRun`, `tsaRun_iter`, `tsaRun_numClusters`,
  `tsaRun_obj_zBest`, `tsaRun_mem_set`, `tsaRun_mono_bounds`, `tsaRun_brackets_optVal`,
  `tsaRun_antitone_gap`, `tsaWhileAux`, `tsaTerminationIter`, `tsaTerminationIter_spec`.
- **MILP & MIQP soundness**: `tsaRun_milp_sound`, `tsaRun_miqp_sound`,
  `tsaRun_miqp_avgState_sound`, `tsaTerminationIter_milp_sound`, `tsaTerminationIter_miqp_sound`,
  `tsaTerminationIter_miqp_avgState_sound`, `tsaTerminationIter_miqpErratum_milp_witness`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.5: `\label{subsec:performance_guaranteed_TSA}`, and
`\label{optimality_gap}`.

## Formalization Notes

In `\label{alg:TSA_algorithm}`, the MIQP lower-bound step invokes the aggregated MIQP model
`\label{MIQP_aggregated_investment_model}`; we formalize MIQP loop soundness both for the literal
initial-state aggregated MIQP model under `IsStateIndependentMatrix A` (`tsaRun_miqp_sound`,
`tsaTerminationIter_miqp_sound`) and for the cluster-average-state aggregated MIQP model for
arbitrary `A` (`tsaRun_miqp_avgState_sound`, `tsaTerminationIter_miqp_avgState_sound`; see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Iterate record, monotonic bound updates, and TSA execution trace -/

section OptimalityGapAndLoop

private theorem tsa_eps_optimal_of_relativeOptimalityGap_le {ub lb optVal epsThr : ℝ}
    (hub : 0 < ub) (hLb : lb ≤ optVal) (hUb : optVal ≤ ub)
    (hGap : Optimization.relativeOptimalityGap ub lb ≤ epsThr) :
    (1 - epsThr) * ub ≤ optVal ∧ ub - optVal ≤ epsThr * ub ∧
      0 ≤ ub - optVal ∧ (ub - optVal) / ub ≤ epsThr := by
  obtain ⟨h1, h2, h3⟩ := Optimization.eps_optimal_of_relativeOptimalityGap_le hub hLb hUb hGap
  exact ⟨h1, h2, h3, (div_le_iff₀ hub).mpr h2⟩

/-- Monotonic lower-bound update rule `max lb cand`. -/
def tsaLBUpdate (lb cand : ℝ) : ℝ := max lb cand
lemma tsaLBUpdate_def (lb cand : ℝ) : tsaLBUpdate lb cand = max lb cand := rfl
@[simp, grind =] lemma tsaLBUpdate_apply (lb cand : ℝ) : tsaLBUpdate lb cand = max lb cand := rfl

private theorem le_tsaLBUpdate_left (lb cand : ℝ) : lb ≤ tsaLBUpdate lb cand := le_max_left lb cand
private theorem tsaLBUpdate_le {lb cand optVal : ℝ} (hLb : lb ≤ optVal) (hCand : cand ≤ optVal) :
    tsaLBUpdate lb cand ≤ optVal := max_le hLb hCand

/-- Monotonic upper-bound update rule `min ub cand`, reusing
`Optimization.bendersUpperBoundUpdate`. -/
def tsaUBUpdate (ub cand : ℝ) : ℝ := Optimization.bendersUpperBoundUpdate ub cand
lemma tsaUBUpdate_def (ub cand : ℝ) :
    tsaUBUpdate ub cand = Optimization.bendersUpperBoundUpdate ub cand := rfl
@[simp, grind =] lemma tsaUBUpdate_apply (ub cand : ℝ) : tsaUBUpdate ub cand = min ub cand := by
  rw [tsaUBUpdate_def, Optimization.bendersUpperBoundUpdate_apply]

private theorem tsaUBUpdate_le_left (ub cand : ℝ) : tsaUBUpdate ub cand ≤ ub := by
  rw [tsaUBUpdate_apply]; exact min_le_left ub cand
private theorem le_tsaUBUpdate {optVal ub cand : ℝ} (hUb : optVal ≤ ub) (hCand : optVal ≤ cand) :
    optVal ≤ tsaUBUpdate ub cand := by rw [tsaUBUpdate_apply]; exact le_min hUb hCand

/-- Incumbent selection helper picking `zCand` when `obj zCand < ub` and keeping `zBest`
otherwise. -/
noncomputable def tsaIncumbentUpdate {α : Type*} (obj : α → ℝ) (ub : ℝ) (zBest zCand : α) : α :=
  @ite α (obj zCand < ub) (Classical.propDecidable _) zCand zBest

lemma tsaIncumbentUpdate_def {α : Type*} (obj : α → ℝ) (ub : ℝ) (zBest zCand : α) :
    tsaIncumbentUpdate obj ub zBest zCand =
      @ite α (obj zCand < ub) (Classical.propDecidable _) zCand zBest := rfl

@[simp] private lemma tsaIncumbentUpdate_of_lt {α : Type*} {obj : α → ℝ} {ub : ℝ} {zBest zCand : α}
    (h : obj zCand < ub) : tsaIncumbentUpdate obj ub zBest zCand = zCand := by
  rw [tsaIncumbentUpdate_def]; split_ifs
  · rfl

@[simp] private lemma tsaIncumbentUpdate_of_le {α : Type*} {obj : α → ℝ} {ub : ℝ} {zBest zCand : α}
    (h : ub ≤ obj zCand) : tsaIncumbentUpdate obj ub zBest zCand = zBest := by
  rw [tsaIncumbentUpdate_def]; split_ifs with h1
  · exact absurd h1 (not_lt_of_ge h)
  · rfl

private lemma obj_tsaIncumbentUpdate {α : Type*} {obj : α → ℝ} {ub : ℝ} {zBest zCand : α}
    (hBest : obj zBest = ub) :
    obj (tsaIncumbentUpdate obj ub zBest zCand) = min ub (obj zCand) := by
  rcases lt_or_ge (obj zCand) ub with hLt | hGe
  · rw [tsaIncumbentUpdate_of_lt hLt, min_eq_right hLt.le]
  · rw [tsaIncumbentUpdate_of_le hGe, hBest, min_eq_left hGe]

/-- Iteration record of the performance-guaranteed Time Series Aggregation loop. -/
@[ext] structure TSAIterate (G N T : ℕ) where
  /-- Current best validated lower bound $J^{\mathrm{LB}}$ on the full-scale optimum. -/
  lb : ℝ
  /-- Current best validated upper bound $J^{\mathrm{UB}}$ on the full-scale optimum. -/
  ub : ℝ
  /-- Incumbent full-scale feasible decision achieving objective value `ub`. -/
  zBest : FullDecision G N T
  /-- Latest full-scale feasible decision computed at the most recent iteration. -/
  zLatest : FullDecision G N T
  /-- Current relative optimality gap $\epsilon = (J^{\mathrm{UB}} - J^{\mathrm{LB}}) /
  J^{\mathrm{UB}}$. -/
  gap : ℝ
  /-- Current number of representative time-period clusters $K^i$. -/
  numClusters : ℕ
  /-- Completed iteration counter $i$. -/
  iter : ℕ

/-- Initial iterate prior to iteration `0`, carrying initial cluster count `K0`. -/
def tsaInitIterate {G N T : ℕ} (K0 : ℕ) (z0 : FullDecision G N T) : TSAIterate G N T where
  lb := 0
  ub := 0
  zBest := z0
  zLatest := z0
  gap := 0
  numClusters := K0
  iter := 0

lemma tsaInitIterate_def {G N T : ℕ} (K0 : ℕ) (z0 : FullDecision G N T) :
    tsaInitIterate K0 z0 =
      { lb := 0, ub := 0, zBest := z0, zLatest := z0, gap := 0, numClusters := K0, iter := 0 } :=
  rfl

/-- Single iteration transition of the performance-guaranteed TSA loop. -/
noncomputable def tsaStep {G N T : ℕ} (obj : FullDecision G N T → ℝ) (rho : ℕ)
    (st : TSAIterate G N T) (lbCand : ℝ) (zCand : FullDecision G N T) : TSAIterate G N T :=
  let lbNext := if st.iter = 0 then lbCand else tsaLBUpdate st.lb lbCand
  let ubNext := if st.iter = 0 then obj zCand else tsaUBUpdate st.ub (obj zCand)
  let zBestNext := if st.iter = 0 then zCand else tsaIncumbentUpdate obj st.ub st.zBest zCand
  { lb := lbNext, ub := ubNext, zBest := zBestNext, zLatest := zCand,
    gap := Optimization.relativeOptimalityGap ubNext lbNext,
    numClusters := st.numClusters + rho, iter := st.iter + 1 }

lemma tsaStep_def {G N T : ℕ} (obj : FullDecision G N T → ℝ) (rho : ℕ)
    (st : TSAIterate G N T) (lbCand : ℝ) (zCand : FullDecision G N T) :
    tsaStep obj rho st lbCand zCand =
      let lbNext := if st.iter = 0 then lbCand else tsaLBUpdate st.lb lbCand
      let ubNext := if st.iter = 0 then obj zCand else tsaUBUpdate st.ub (obj zCand)
      let zBestNext := if st.iter = 0 then zCand else tsaIncumbentUpdate obj st.ub st.zBest zCand
      { lb := lbNext, ub := ubNext, zBest := zBestNext, zLatest := zCand,
        gap := Optimization.relativeOptimalityGap ubNext lbNext,
        numClusters := st.numClusters + rho, iter := st.iter + 1 } := rfl

section TSATrace

variable {G N T : ℕ} (obj : FullDecision G N T → ℝ) (K0 rho : ℕ)
  (lbCands : ℕ → ℝ) (zCands : ℕ → FullDecision G N T)

/-- Multi-step execution trace `m ↦ TSAIterate G N T` after `m` iterations of the TSA loop. -/
noncomputable def tsaRun : ℕ → TSAIterate G N T
  | 0 => tsaInitIterate K0 (zCands 0)
  | m + 1 => tsaStep obj rho (tsaRun m) (lbCands m) (zCands m)

@[simp] lemma tsaRun_zero : tsaRun obj K0 rho lbCands zCands 0 = tsaInitIterate K0 (zCands 0) :=
  rfl
@[simp] lemma tsaRun_succ (m : ℕ) :
    tsaRun obj K0 rho lbCands zCands (m + 1) =
      tsaStep obj rho (tsaRun obj K0 rho lbCands zCands m) (lbCands m) (zCands m) := rfl

/-- Iteration counter after `m` steps equals `m`. -/
@[simp] theorem tsaRun_iter (m : ℕ) : (tsaRun obj K0 rho lbCands zCands m).iter = m := by
  induction m with
  | zero => simp [tsaInitIterate_def]
  | succ m ih => simp [tsaStep_def, ih]

/-- Cluster count after `m` steps equals `K0 + m * rho`. -/
@[simp] theorem tsaRun_numClusters (m : ℕ) :
    (tsaRun obj K0 rho lbCands zCands m).numClusters = K0 + m * rho := by
  induction m with
  | zero => simp [tsaInitIterate_def]
  | succ m ih => simp [tsaStep_def, ih, Nat.succ_mul, Nat.add_assoc]

/-- Exact values of `lb`, `ub`, `zBest`, and `zLatest` after the first TSA iteration (`m = 1`). -/
theorem tsaRun_one :
    (tsaRun obj K0 rho lbCands zCands 1).lb = lbCands 0 ∧
      (tsaRun obj K0 rho lbCands zCands 1).ub = obj (zCands 0) ∧
      (tsaRun obj K0 rho lbCands zCands 1).zBest = zCands 0 ∧
      (tsaRun obj K0 rho lbCands zCands 1).zLatest = zCands 0 := by
  simp [tsaStep_def, tsaInitIterate_def]

/-- Transition equations for `lb`, `ub`, `zBest`, and `zLatest` for every subsequent step `0 < m`.
-/
theorem tsaRun_succ_of_pos {m : ℕ} (hm : 0 < m) :
    (tsaRun obj K0 rho lbCands zCands (m + 1)).lb =
        tsaLBUpdate (tsaRun obj K0 rho lbCands zCands m).lb (lbCands m) ∧
      (tsaRun obj K0 rho lbCands zCands (m + 1)).ub =
        tsaUBUpdate (tsaRun obj K0 rho lbCands zCands m).ub (obj (zCands m)) ∧
      (tsaRun obj K0 rho lbCands zCands (m + 1)).zBest =
        tsaIncumbentUpdate obj (tsaRun obj K0 rho lbCands zCands m).ub
          (tsaRun obj K0 rho lbCands zCands m).zBest (zCands m) ∧
      (tsaRun obj K0 rho lbCands zCands (m + 1)).zLatest = zCands m := by
  simp [tsaStep_def, hm.ne']

/-- For `0 < m`, `(tsaRun ... m).gap` equals `Optimization.relativeOptimalityGap ub lb`. -/
theorem tsaRun_gap_eq {m : ℕ} (hm : 0 < m) :
    (tsaRun obj K0 rho lbCands zCands m).gap =
      Optimization.relativeOptimalityGap
        (tsaRun obj K0 rho lbCands zCands m).ub (tsaRun obj K0 rho lbCands zCands m).lb := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'; simp [tsaStep_def]

/-- For `0 < m`, the incumbent decision `zBest` achieves objective value `ub`. -/
theorem tsaRun_obj_zBest {m : ℕ} (hm : 0 < m) :
    obj (tsaRun obj K0 rho lbCands zCands m).zBest = (tsaRun obj K0 rho lbCands zCands m).ub := by
  induction m with
  | zero => cases hm
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmPos
    · rw [(tsaRun_one obj K0 rho lbCands zCands).2.1,
        (tsaRun_one obj K0 rho lbCands zCands).2.2.1]
    · obtain ⟨_, hUb, hBest, _⟩ := tsaRun_succ_of_pos obj K0 rho lbCands zCands hmPos
      rw [hBest, hUb, tsaUBUpdate_apply, obj_tsaIncumbentUpdate (ih hmPos)]

/-- Membership preservation: if every `zCands j` lies in `S`, then both `zBest` and `zLatest` lie
in `S` at every iteration `m`. -/
theorem tsaRun_mem_set {S : Set (FullDecision G N T)} (hS : ∀ j : ℕ, zCands j ∈ S) (m : ℕ) :
    (tsaRun obj K0 rho lbCands zCands m).zBest ∈ S ∧
      (tsaRun obj K0 rho lbCands zCands m).zLatest ∈ S := by
  induction m with
  | zero => simp [tsaInitIterate_def, hS 0]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmPos
    · rw [(tsaRun_one obj K0 rho lbCands zCands).2.2.1,
        (tsaRun_one obj K0 rho lbCands zCands).2.2.2]; exact ⟨hS 0, hS 0⟩
    · obtain ⟨_, _, hBest, hLatest⟩ := tsaRun_succ_of_pos obj K0 rho lbCands zCands hmPos
      rw [hBest, hLatest]
      refine ⟨?_, hS m⟩
      rw [tsaIncumbentUpdate_def]; split_ifs <;> [exact hS m; exact ih.1]

/-- Monotonic tightening of `lb` and `ub` across iterations `0 < i ≤ j`. -/
theorem tsaRun_mono_bounds {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    (tsaRun obj K0 rho lbCands zCands i).lb ≤ (tsaRun obj K0 rho lbCands zCands j).lb ∧
      (tsaRun obj K0 rho lbCands zCands j).ub ≤ (tsaRun obj K0 rho lbCands zCands i).ub := by
  have aux : ∀ d : ℕ,
      (tsaRun obj K0 rho lbCands zCands i).lb ≤
        (tsaRun obj K0 rho lbCands zCands (i + d)).lb ∧
      (tsaRun obj K0 rho lbCands zCands (i + d)).ub ≤
        (tsaRun obj K0 rho lbCands zCands i).ub := by
    intro d
    induction d with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      obtain ⟨hLb, hUb, _, _⟩ :=
        tsaRun_succ_of_pos obj K0 rho lbCands zCands (Nat.add_pos_left hi d)
      rw [← Nat.add_assoc, hLb, hUb]
      exact ⟨le_trans ih.1 (le_tsaLBUpdate_left _ _), le_trans (tsaUBUpdate_le_left _ _) ih.2⟩
  have hEq : i + (j - i) = j := Nat.add_sub_cancel' hij
  simpa [hEq] using aux (j - i)

/-- Two-sided bracketing of `optVal` at every positive iteration `0 < m`. -/
theorem tsaRun_brackets_optVal {optVal : ℝ}
    (hLbAll : ∀ k : ℕ, lbCands k ≤ optVal) (hUbAll : ∀ k : ℕ, optVal ≤ obj (zCands k))
    {m : ℕ} (hm : 0 < m) :
    (tsaRun obj K0 rho lbCands zCands m).lb ≤ optVal ∧
      optVal ≤ (tsaRun obj K0 rho lbCands zCands m).ub := by
  induction m with
  | zero => cases hm
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmPos
    · rw [(tsaRun_one obj K0 rho lbCands zCands).1,
        (tsaRun_one obj K0 rho lbCands zCands).2.1]; exact ⟨hLbAll 0, hUbAll 0⟩
    · obtain ⟨hLb, hUb, _, _⟩ := tsaRun_succ_of_pos obj K0 rho lbCands zCands hmPos
      rw [hLb, hUb]
      exact ⟨tsaLBUpdate_le (ih hmPos).1 (hLbAll m), le_tsaUBUpdate (ih hmPos).2 (hUbAll m)⟩

/-- Antitonicity of the relative optimality gap across iterations `0 < i ≤ j`. -/
theorem tsaRun_antitone_gap
    (hUbPos : ∀ m : ℕ, 0 < m → 0 < (tsaRun obj K0 rho lbCands zCands m).ub)
    (hLbNonneg : ∀ m : ℕ, 0 < m → 0 ≤ (tsaRun obj K0 rho lbCands zCands m).lb)
    {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    (tsaRun obj K0 rho lbCands zCands j).gap ≤ (tsaRun obj K0 rho lbCands zCands i).gap := by
  have hj : 0 < j := lt_of_lt_of_le hi hij
  rw [tsaRun_gap_eq obj K0 rho lbCands zCands hi, tsaRun_gap_eq obj K0 rho lbCands zCands hj]
  let inc : ℕ → ℝ := fun m ↦ (tsaRun obj K0 rho lbCands zCands (m + 1)).ub
  let lb : ℕ → ℝ := fun m ↦ (tsaRun obj K0 rho lbCands zCands (m + 1)).lb
  have hAnti : Antitone inc := fun a b hab ↦
    (tsaRun_mono_bounds obj K0 rho lbCands zCands (Nat.succ_pos a) (Nat.succ_le_succ hab)).2
  have hMono : Monotone lb := fun a b hab ↦
    (tsaRun_mono_bounds obj K0 rho lbCands zCands (Nat.succ_pos a) (Nat.succ_le_succ hab)).1
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact Optimization.antitone_relativeOptimalityGap_of_antitone_monotone hAnti hMono
    (fun k ↦ hUbPos (k + 1) (Nat.succ_pos k)) (fun k ↦ hLbNonneg (k + 1) (Nat.succ_pos k))
    (Nat.le_of_succ_le_succ hij)

end TSATrace

/-- Bounded while-loop helper executing `tsaStep` until `gap ≤ epsThr` or `i > maxIter`,
always performing at least iteration `0`. -/
noncomputable def tsaWhileAux {G N T : ℕ} (stSeq : ℕ → TSAIterate G N T) (epsThr : ℝ)
    (maxIter : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | rem + 1, i =>
    @ite ℕ (i = 0 ∨ (epsThr < (stSeq i).gap ∧ i ≤ maxIter)) (Classical.propDecidable _)
      (tsaWhileAux stSeq epsThr maxIter rem (i + 1)) i

/-- Termination iteration count of the bounded TSA loop with threshold `epsThr` and maximum
iteration bound `maxIter`. -/
noncomputable def tsaTerminationIter {G N T : ℕ} (obj : FullDecision G N T → ℝ) (K0 rho : ℕ)
    (lbCands : ℕ → ℝ) (zCands : ℕ → FullDecision G N T) (epsThr : ℝ) (maxIter : ℕ) : ℕ :=
  tsaWhileAux (tsaRun obj K0 rho lbCands zCands) epsThr maxIter (maxIter + 1) 0

private lemma tsaWhileAux_spec {G N T : ℕ} (stSeq : ℕ → TSAIterate G N T) (epsThr : ℝ)
    (maxIter : ℕ) : ∀ (rem i : ℕ), rem + i = maxIter + 1 →
      i ≤ tsaWhileAux stSeq epsThr maxIter rem i ∧
        tsaWhileAux stSeq epsThr maxIter rem i ≤ maxIter + 1 ∧
        ((stSeq (tsaWhileAux stSeq epsThr maxIter rem i)).gap ≤ epsThr ∨
          tsaWhileAux stSeq epsThr maxIter rem i = maxIter + 1) := by
  intro rem
  induction rem with
  | zero => intro i hi; simp only [tsaWhileAux]; exact ⟨le_rfl, by omega, Or.inr (by omega)⟩
  | succ rem ih =>
    intro i hi; rw [tsaWhileAux]; split_ifs with hCond
    · obtain ⟨hGe, hLe, hStop⟩ := ih (i + 1) (by omega)
      exact ⟨le_trans (Nat.le_succ i) hGe, hLe, hStop⟩
    · refine ⟨le_rfl, by omega, Or.inl ?_⟩
      by_cases hiLe : i ≤ maxIter
      · by_contra hGt
        exact hCond (Or.inr ⟨lt_of_not_ge hGt, hiLe⟩)
      · omega

private lemma tsaWhileAux_zero_eq {G N T : ℕ} (stSeq : ℕ → TSAIterate G N T) (epsThr : ℝ)
    (maxIter rem : ℕ) :
    tsaWhileAux stSeq epsThr maxIter (rem + 1) 0 =
      tsaWhileAux stSeq epsThr maxIter rem 1 := by
  rw [tsaWhileAux]; split_ifs with h
  · rfl
  · exact False.elim (h (Or.inl rfl))

private lemma tsaWhileAux_eq_self {G N T : ℕ} (stSeq : ℕ → TSAIterate G N T) (epsThr : ℝ)
    (maxIter rem i : ℕ) (hi : i ≠ 0) (hGap : (stSeq i).gap ≤ epsThr) :
    tsaWhileAux stSeq epsThr maxIter (rem + 1) i = i := by
  rw [tsaWhileAux]; split_ifs with h
  · exfalso
    rcases h with h0 | ⟨hLt, _⟩
    · exact hi h0
    · exact not_lt_of_ge hGap hLt
  · rfl

/-- Every call to `tsaTerminationIter` terminates in `1 ≤ m ≤ maxIter + 1` iterations, and if it
terminates early (`m ≤ maxIter`) then `(tsaRun ... m).gap ≤ epsThr`. -/
theorem tsaTerminationIter_spec {G N T : ℕ} (obj : FullDecision G N T → ℝ) (K0 rho : ℕ)
    (lbCands : ℕ → ℝ) (zCands : ℕ → FullDecision G N T) (epsThr : ℝ) (maxIter : ℕ) :
    let m := tsaTerminationIter obj K0 rho lbCands zCands epsThr maxIter
    1 ≤ m ∧ m ≤ maxIter + 1 ∧ ((tsaRun obj K0 rho lbCands zCands m).gap ≤ epsThr ∨
      m = maxIter + 1) := by
  intro m
  have hUnfold : m = tsaWhileAux (tsaRun obj K0 rho lbCands zCands) epsThr maxIter maxIter 1 :=
    tsaWhileAux_zero_eq _ epsThr maxIter maxIter
  have hSpec := tsaWhileAux_spec (tsaRun obj K0 rho lbCands zCands) epsThr maxIter maxIter 1 rfl
  rw [← hUnfold] at hSpec; exact hSpec

/-- Full soundness of the iterative TSA loop for the MILP GEP formulation. -/
theorem tsaRun_milp_sound {G N T : ℕ} {P : GEPProgram G N T}
    (K0 rho : ℕ) (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (zHat : (i : ℕ) → AggDecision G N (K0 + i * rho))
    (hzHat : ∀ i : ℕ, zHat i ∈ aggFeasibleSet P (clusters i))
    (hMinAgg : ∀ i : ℕ, IsMinOn (aggMILPObj P (clusters i)) (aggFeasibleSet P (clusters i))
      (zHat i))
    (zCand : ℕ → FullDecision G N T)
    (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (zHat i).b)
    {zStar : FullDecision G N T} (hzStar : zStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar) :
    let lbCands : ℕ → ℝ := fun i ↦ aggMILPObj P (clusters i) (zHat i)
    let run := tsaRun (fullMILPObj P) K0 rho lbCands zCand
    ∀ m : ℕ, 0 < m →
      (run m).numClusters = K0 + m * rho ∧ (run m).zBest ∈ fullFeasibleSet P ∧
      (run m).zLatest ∈ fullFeasibleSet P ∧ fullMILPObj P (run m).zBest = (run m).ub ∧
      (run m).lb ≤ fullMILPObj P zStar ∧ fullMILPObj P zStar ≤ (run m).ub ∧
      (∀ n : ℕ, m ≤ n → (run m).lb ≤ (run n).lb ∧ (run n).ub ≤ (run m).ub) := by
  intro lbCands run m hm
  have hzFeas : ∀ i : ℕ, zCand i ∈ fullFeasibleSet P :=
    fun i ↦ fixedBinary_mem_fullFeasibleSet (hzHat i) (hzSub i)
  have hSw : ∀ i : ℕ, lbCands i ≤ fullMILPObj P zStar ∧
      fullMILPObj P zStar ≤ fullMILPObj P (zCand i) := fun i ↦
    milp_sandwich_of_agg_and_fixedBinary (hC i) hzStar hMinFull (hzHat i) (hMinAgg i) (hzSub i)
  obtain ⟨hzB, hzL⟩ := tsaRun_mem_set (fullMILPObj P) K0 rho lbCands zCand hzFeas m
  obtain ⟨hLb, hUb⟩ := tsaRun_brackets_optVal (fullMILPObj P) K0 rho lbCands zCand
    (fun i ↦ (hSw i).1) (fun i ↦ (hSw i).2) hm
  exact ⟨tsaRun_numClusters _ K0 rho lbCands zCand m, hzB, hzL,
    tsaRun_obj_zBest _ K0 rho lbCands zCand hm, hLb, hUb, fun n hmn ↦
      tsaRun_mono_bounds _ K0 rho lbCands zCand hm hmn⟩

/-- Full soundness of the iterative TSA loop for the literal initial-state MIQP GEP formulation
under `IsStateIndependentMatrix A`. -/
theorem tsaRun_miqp_sound {G N T R : ℕ} {P : GEPProgram G N T}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : Fin T → Fin R → ℝ)
    (K0 rho : ℕ) (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (zHat : (i : ℕ) → AggDecision G N (K0 + i * rho))
    (hzHat : ∀ i : ℕ, zHat i ∈ aggFeasibleSet P (clusters i))
    (hMinAgg : ∀ i : ℕ, IsMinOn (aggMIQPObj P (clusters i) A zRef)
      (aggFeasibleSet P (clusters i)) (zHat i))
    (zCand : ℕ → FullDecision G N T)
    (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (zHat i).b)
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar) :
    let lbCands : ℕ → ℝ := fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho lbCands zCand
    ∀ m : ℕ, 0 < m →
      (run m).numClusters = K0 + m * rho ∧ (run m).zBest ∈ fullFeasibleSet P ∧
      (run m).zLatest ∈ fullFeasibleSet P ∧ fullMIQPObj P A zRef (run m).zBest = (run m).ub ∧
      (run m).lb ≤ fullMIQPObj P A zRef zBarStar ∧
      fullMIQPObj P A zRef zBarStar ≤ (run m).ub ∧
      (∀ n : ℕ, m ≤ n → (run m).lb ≤ (run n).lb ∧ (run n).ub ≤ (run m).ub) := by
  intro lbCands run m hm
  have hzFeas : ∀ i : ℕ, zCand i ∈ fullFeasibleSet P :=
    fun i ↦ fixedBinary_mem_fullFeasibleSet (hzHat i) (hzSub i)
  have hSw : ∀ i : ℕ, lbCands i ≤ fullMIQPObj P A zRef zBarStar ∧
      fullMIQPObj P A zRef zBarStar ≤ fullMIQPObj P A zRef (zCand i) := fun i ↦
    miqp_sandwich_of_agg_and_fixedBinary_of_isStateIndependentMatrix (hC i) hA hzBarStar
      hMinFull (hzHat i) (hMinAgg i) (hzSub i)
  obtain ⟨hzB, hzL⟩ := tsaRun_mem_set (fullMIQPObj P A zRef) K0 rho lbCands zCand hzFeas m
  obtain ⟨hLb, hUb⟩ := tsaRun_brackets_optVal (fullMIQPObj P A zRef) K0 rho lbCands zCand
    (fun i ↦ (hSw i).1) (fun i ↦ (hSw i).2) hm
  exact ⟨tsaRun_numClusters _ K0 rho lbCands zCand m, hzB, hzL,
    tsaRun_obj_zBest _ K0 rho lbCands zCand hm, hLb, hUb, fun n hmn ↦
      tsaRun_mono_bounds _ K0 rho lbCands zCand hm hmn⟩

/-- Full soundness of the iterative TSA loop for the cluster-average-state MIQP GEP formulation
under arbitrary penalty matrix `A`. -/
theorem tsaRun_miqp_avgState_sound {G N T R : ℕ} {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (K0 rho : ℕ) (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (wHat : (i : ℕ) → AggAvgStateDecision G N (K0 + i * rho))
    (hwHat : ∀ i : ℕ, wHat i ∈ aggAvgStateFeasibleSet P (clusters i))
    (hMinAgg : ∀ i : ℕ, IsMinOn (aggAvgStateMIQPObj P (clusters i) A zRef)
      (aggAvgStateFeasibleSet P (clusters i)) (wHat i))
    (zCand : ℕ → FullDecision G N T)
    (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (wHat i).base.b)
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar) :
    let lbCands : ℕ → ℝ := fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho lbCands zCand
    ∀ m : ℕ, 0 < m →
      (run m).numClusters = K0 + m * rho ∧ (run m).zBest ∈ fullFeasibleSet P ∧
      (run m).zLatest ∈ fullFeasibleSet P ∧ fullMIQPObj P A zRef (run m).zBest = (run m).ub ∧
      (run m).lb ≤ fullMIQPObj P A zRef zBarStar ∧
      fullMIQPObj P A zRef zBarStar ≤ (run m).ub ∧
      (∀ n : ℕ, m ≤ n → (run m).lb ≤ (run n).lb ∧ (run n).ub ≤ (run m).ub) := by
  intro lbCands run m hm
  have hzFeas : ∀ i : ℕ, zCand i ∈ fullFeasibleSet P := fun i ↦
    fixedBinary_mem_fullFeasibleSet ((mem_aggAvgStateFeasibleSet_iff).mp (hwHat i)).1 (hzSub i)
  have hSw : ∀ i : ℕ, lbCands i ≤ fullMIQPObj P A zRef zBarStar ∧
      fullMIQPObj P A zRef zBarStar ≤ fullMIQPObj P A zRef (zCand i) := fun i ↦
    miqp_avgState_sandwich_of_agg_and_fixedBinary (hC i) hzBarStar hMinFull (hwHat i)
      (hMinAgg i) (hzSub i)
  obtain ⟨hzB, hzL⟩ := tsaRun_mem_set (fullMIQPObj P A zRef) K0 rho lbCands zCand hzFeas m
  obtain ⟨hLb, hUb⟩ := tsaRun_brackets_optVal (fullMIQPObj P A zRef) K0 rho lbCands zCand
    (fun i ↦ (hSw i).1) (fun i ↦ (hSw i).2) hm
  exact ⟨tsaRun_numClusters _ K0 rho lbCands zCand m, hzB, hzL,
    tsaRun_obj_zBest _ K0 rho lbCands zCand hm, hLb, hUb, fun n hmn ↦
      tsaRun_mono_bounds _ K0 rho lbCands zCand hm hmn⟩

/-- Relative optimality-gap certificate upon early termination of the bounded MILP TSA loop. -/
theorem tsaTerminationIter_milp_sound {G N T : ℕ} {P : GEPProgram G N T}
    (K0 rho maxIter : ℕ) (epsThr : ℝ)
    (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (zHat : (i : ℕ) → AggDecision G N (K0 + i * rho))
    (hzHat : ∀ i : ℕ, zHat i ∈ aggFeasibleSet P (clusters i))
    (hMinAgg : ∀ i : ℕ, IsMinOn (aggMILPObj P (clusters i)) (aggFeasibleSet P (clusters i))
      (zHat i))
    (zCand : ℕ → FullDecision G N T)
    (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (zHat i).b)
    {zStar : FullDecision G N T} (hzStar : zStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar)
    (hEarly : tsaTerminationIter (fullMILPObj P) K0 rho
      (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand epsThr maxIter ≤ maxIter)
    (hUbPos : 0 < (tsaRun (fullMILPObj P) K0 rho
      (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand
      (tsaTerminationIter (fullMILPObj P) K0 rho
        (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand epsThr maxIter)).ub) :
    let lbCands : ℕ → ℝ := fun i ↦ aggMILPObj P (clusters i) (zHat i)
    let m := tsaTerminationIter (fullMILPObj P) K0 rho lbCands zCand epsThr maxIter
    let st := tsaRun (fullMILPObj P) K0 rho lbCands zCand m
    (1 - epsThr) * st.ub ≤ fullMILPObj P zStar ∧
      st.ub - fullMILPObj P zStar ≤ epsThr * st.ub ∧
      (st.ub - fullMILPObj P zStar) / st.ub ≤ epsThr := by
  intro lbCands m st
  obtain ⟨hm1, _, hStop⟩ := tsaTerminationIter_spec (fullMILPObj P) K0 rho lbCands zCand
    epsThr maxIter
  have hGapLe : st.gap ≤ epsThr := by
    rcases hStop with hLe | hEq
    · exact hLe
    · exfalso; dsimp only [m, lbCands] at hEq; omega
  rw [tsaRun_gap_eq _ K0 rho lbCands zCand hm1] at hGapLe
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ := tsaRun_milp_sound K0 rho clusters hC zHat hzHat hMinAgg
    zCand hzSub hzStar hMinFull m hm1
  obtain ⟨h1, h2, _, h4⟩ := tsa_eps_optimal_of_relativeOptimalityGap_le hUbPos hLb hUb hGapLe
  exact ⟨h1, h2, h4⟩

/-- Relative optimality-gap certificate upon early termination of the bounded MIQP TSA loop under
`IsStateIndependentMatrix A`. -/
theorem tsaTerminationIter_miqp_sound {G N T R : ℕ} {P : GEPProgram G N T}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : Fin T → Fin R → ℝ) (K0 rho maxIter : ℕ) (epsThr : ℝ)
    (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (zHat : (i : ℕ) → AggDecision G N (K0 + i * rho))
    (hzHat : ∀ i : ℕ, zHat i ∈ aggFeasibleSet P (clusters i))
    (hMinAgg : ∀ i : ℕ, IsMinOn (aggMIQPObj P (clusters i) A zRef)
      (aggFeasibleSet P (clusters i)) (zHat i))
    (zCand : ℕ → FullDecision G N T)
    (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (zHat i).b)
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)
    (hEarly : tsaTerminationIter (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)) zCand epsThr maxIter ≤ maxIter)
    (hUbPos : 0 < (tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)) zCand
      (tsaTerminationIter (fullMIQPObj P A zRef) K0 rho
        (fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)) zCand epsThr maxIter)).ub) :
    let lbCands : ℕ → ℝ := fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)
    let m := tsaTerminationIter (fullMIQPObj P A zRef) K0 rho lbCands zCand epsThr maxIter
    let st := tsaRun (fullMIQPObj P A zRef) K0 rho lbCands zCand m
    (1 - epsThr) * st.ub ≤ fullMIQPObj P A zRef zBarStar ∧
      st.ub - fullMIQPObj P A zRef zBarStar ≤ epsThr * st.ub ∧
      (st.ub - fullMIQPObj P A zRef zBarStar) / st.ub ≤ epsThr := by
  intro lbCands m st
  obtain ⟨hm1, _, hStop⟩ := tsaTerminationIter_spec (fullMIQPObj P A zRef) K0 rho lbCands zCand
    epsThr maxIter
  have hGapLe : st.gap ≤ epsThr := by
    rcases hStop with hLe | hEq
    · exact hLe
    · exfalso; dsimp only [m, lbCands] at hEq; omega
  rw [tsaRun_gap_eq _ K0 rho lbCands zCand hm1] at hGapLe
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ := tsaRun_miqp_sound hA zRef K0 rho clusters hC zHat hzHat
    hMinAgg zCand hzSub hzBarStar hMinFull m hm1
  obtain ⟨h1, h2, _, h4⟩ := tsa_eps_optimal_of_relativeOptimalityGap_le hUbPos hLb hUb hGapLe
  exact ⟨h1, h2, h4⟩

/-- Relative optimality-gap certificate upon early termination of the bounded cluster-average-state
MIQP TSA loop for arbitrary `A`. -/
theorem tsaTerminationIter_miqp_avgState_sound {G N T R : ℕ} {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (K0 rho maxIter : ℕ) (epsThr : ℝ)
    (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (wHat : (i : ℕ) → AggAvgStateDecision G N (K0 + i * rho))
    (hwHat : ∀ i : ℕ, wHat i ∈ aggAvgStateFeasibleSet P (clusters i))
    (hMinAgg : ∀ i : ℕ, IsMinOn (aggAvgStateMIQPObj P (clusters i) A zRef)
      (aggAvgStateFeasibleSet P (clusters i)) (wHat i))
    (zCand : ℕ → FullDecision G N T)
    (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (wHat i).base.b)
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)
    (hEarly : tsaTerminationIter (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)) zCand epsThr maxIter ≤ maxIter)
    (hUbPos : 0 < (tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)) zCand
      (tsaTerminationIter (fullMIQPObj P A zRef) K0 rho
        (fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)) zCand epsThr maxIter)).ub) :
    let lbCands : ℕ → ℝ := fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)
    let m := tsaTerminationIter (fullMIQPObj P A zRef) K0 rho lbCands zCand epsThr maxIter
    let st := tsaRun (fullMIQPObj P A zRef) K0 rho lbCands zCand m
    (1 - epsThr) * st.ub ≤ fullMIQPObj P A zRef zBarStar ∧
      st.ub - fullMIQPObj P A zRef zBarStar ≤ epsThr * st.ub ∧
      (st.ub - fullMIQPObj P A zRef zBarStar) / st.ub ≤ epsThr := by
  intro lbCands m st
  obtain ⟨hm1, _, hStop⟩ := tsaTerminationIter_spec (fullMIQPObj P A zRef) K0 rho lbCands zCand
    epsThr maxIter
  have hGapLe : st.gap ≤ epsThr := by
    rcases hStop with hLe | hEq
    · exact hLe
    · exfalso; dsimp only [m, lbCands] at hEq; omega
  rw [tsaRun_gap_eq _ K0 rho lbCands zCand hm1] at hGapLe
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ := tsaRun_miqp_avgState_sound A zRef K0 rho clusters hC wHat
    hwHat hMinAgg zCand hzSub hzBarStar hMinFull m hm1
  obtain ⟨h1, h2, _, h4⟩ := tsa_eps_optimal_of_relativeOptimalityGap_le hUbPos hLb hUb hGapLe
  exact ⟨h1, h2, h4⟩

/-- Concrete multi-period (`T = 3`, `K0 = 2`, `G = 1`, `N = 1`) storage-coupled execution witness
jointly instantiating all hypotheses of `tsaTerminationIter_milp_sound` on `miqpErratumProgram` and
terminating at iteration `1` with zero optimality gap (`lb = ub = 21 / 20`). -/
theorem tsaTerminationIter_miqpErratum_milp_witness :
    ∃ (clusters : (i : ℕ) → Fin (2 + i * 0) → Finset (Fin 3))
      (zHat : (i : ℕ) → AggDecision 1 1 (2 + i * 0))
      (zCand : ℕ → FullDecision 1 1 3),
      (∀ i : ℕ, IsChronologicalClustering (clusters i)) ∧
      (∀ i : ℕ, zHat i ∈ aggFeasibleSet miqpErratumProgram (clusters i)) ∧
      (∀ i : ℕ, IsMinOn (aggMILPObj miqpErratumProgram (clusters i))
        (aggFeasibleSet miqpErratumProgram (clusters i)) (zHat i)) ∧
      (∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet miqpErratumProgram (zHat i).b) ∧
      IsMinOn (fullMILPObj miqpErratumProgram) (fullFeasibleSet miqpErratumProgram)
        miqpErratumFullMin ∧
      tsaTerminationIter (fullMILPObj miqpErratumProgram) 2 0
        (fun i ↦ aggMILPObj miqpErratumProgram (clusters i) (zHat i)) zCand (1 / 100) 5 = 1 := by
  let clusters : (i : ℕ) → Fin (2 + i * 0) → Finset (Fin 3) := fun _ ↦ miqpErratumClusters
  let zHat : (i : ℕ) → AggDecision 1 1 (2 + i * 0) := fun _ ↦ miqpErratumAggMin
  let zCand : ℕ → FullDecision 1 1 3 := fun _ ↦ miqpErratumFullMin
  have hFix : miqpErratumFullMin ∈
      fullFixedBinaryFeasibleSet miqpErratumProgram miqpErratumAggMin.b := by
    rw [mem_fullFixedBinaryFeasibleSet_iff, isFullFixedBinaryFeasible_iff]
    exact ⟨((mem_fullFeasibleSet_iff).mp isFullFeasible_miqpErratumFullMin).1,
      miqpErratumAggMin_b_eq_fullMin.symm⟩
  refine ⟨clusters, zHat, zCand, fun _ ↦ isChronologicalClustering_miqpErratumClusters,
    fun _ ↦ isAggFeasible_miqpErratumAggMin, fun _ ↦ isMinOn_miqpErratumAggMin_milp,
    fun _ ↦ hFix, isMinOn_miqpErratumFullMin_milp, ?_⟩
  have hGap1 : (tsaRun (fullMILPObj miqpErratumProgram) 2 0
      (fun i ↦ aggMILPObj miqpErratumProgram (clusters i) (zHat i)) zCand 1).gap = 0 := by
    rw [tsaRun_gap_eq _ _ _ _ _ Nat.zero_lt_one,
      (tsaRun_one _ _ _ _ _).1, (tsaRun_one _ _ _ _ _).2.1]
    change Optimization.relativeOptimalityGap
        (fullMILPObj miqpErratumProgram miqpErratumFullMin)
        (aggMILPObj miqpErratumProgram miqpErratumClusters miqpErratumAggMin) = 0
    rw [fullMILPObj_miqpErratumFullMin, aggMILPObj_miqpErratumAggMin,
      Optimization.relativeOptimalityGap_apply]
    norm_num
  have hGapLe : (tsaRun (fullMILPObj miqpErratumProgram) 2 0
      (fun i ↦ aggMILPObj miqpErratumProgram (clusters i) (zHat i)) zCand 1).gap ≤
      (1 / 100 : ℝ) := by
    rw [hGap1]; norm_num
  dsimp [tsaTerminationIter]
  rw [tsaWhileAux_zero_eq]
  exact tsaWhileAux_eq_self _ (1 / 100) 5 4 1 (by decide) hGapLe

end OptimalityGapAndLoop

end Papers.arxiv_2510_09357

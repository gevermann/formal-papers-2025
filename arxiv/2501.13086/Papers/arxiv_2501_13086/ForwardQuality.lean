module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2501_13086.ForwardProcess

import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.PointProcess.OccurrenceTime.Basic

/-!
# Forward Quality-of-Information Dynamics, Measurability, and Continuous Age Process

This module formalizes the genuine step-by-step quality-of-information Markov chain execution along
the continuous-time forward Poisson communication stream (`orderedTimedEvents`) of Section II-A and
Section III of Maranzatto, Srivastava, and Ulukus, *"Information Degradation and Misinformation in
Gossip Networks"* (`arXiv:2501.13086v1`):

1. **Step-by-step forward quality Markov execution (`freshQualityStep`, `freshQualityStatePMF`)**:
   - `freshQualityStep` and `freshQualityRun` execute the discrete-time quality Markov chain
     `M : QualityChain k` at every accepted packet transmission along a timed forward event list.
   - `freshQualityStatePMF_marginal` proves by induction and Chapman--Kolmogorov
     (`qualityDist_succ`) that node `i`'s marginal quality distribution equals
     `(M.qualityPMF 0 hop).map some` when `0 < ts` and `PMF.pure none` when `ts = 0`, where
     `(ts, hop) = freshRun G l freshInit i`.
2. **List sorting compatibility & measurability of `orderedTimedEventsOn`**:
   - `list_mergeSort_map`: `List.mergeSort` commutes with order-preserving maps.
   - `measurable_freshRun_orderedTimedEventsOn`: measurability of
     `freshRun G (orderedTimedEventsOn G a b η) freshInit i` via countable cell decomposition.
3. **Genuine continuous forward age process & marginal quality probabilities**:
   - `forwardFreshestTimestamp`, `forwardAgeProcess`, `forwardAgeProcess_nonneg`,
     `forwardAgeProcess_le`, `measurable_forwardAgeProcess`.
   - `forwardQualityCondProb`, `forwardQualityProb`, `forwardQualityProb_none_eq`,
     `forwardQualityProb_some_eq`, `sum_forwardQualityProb_eq_one`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Step-by-Step Quality Markov Execution on Forward Gossip Streams -/

section MarkovQualityExecution

lemma qualityPMF_bind_one {k : ℕ} (M : QualityChain k) (s : Fin k) (r : ℕ) :
    (M.qualityPMF s r).bind (fun u ↦ M.qualityPMF u 1) = M.qualityPMF s (r + 1) := by
  ext s'
  rw [PMF.bind_apply, tsum_fintype, QualityChain.qualityPMF_apply, M.qualityDist_succ]
  simp only [QualityChain.qualityPMF_apply, QualityChain.qualityDist_one]
  simp_rw [← ENNReal.ofReal_mul (M.qualityDist_nonneg s r _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦
    mul_nonneg (M.qualityDist_nonneg s r u) (M.trans_nonneg u s')]

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- One stochastic transition step of the joint node quality distribution
`μ : PMF (V → Option (Fin k))` given timestamp/hop state `st : V → FreshNodeState` and forward
event `ev = (τ, e)`. -/
@[expose] noncomputable def freshQualityStep {k : ℕ} [NeZero k] (M : QualityChain k)
    (st : V → FreshNodeState) (μ : PMF (V → Option (Fin k)))
    (ev : ℝ≥0 × FwdEdge G) : PMF (V → Option (Fin k)) :=
  match ev.2.val with
  | (none, some v) =>
      if (st v).1 < (ev.1 : ℝ) then
        μ.bind fun q ↦ (M.qualityPMF 0 1).map fun s' ↦ Function.update q v (some s')
      else μ
  | (some u, some v) =>
      if (st v).1 < (st u).1 then
        μ.bind fun q ↦
          match q u with
          | none => PMF.pure q
          | some s_u => (M.qualityPMF s_u 1).map fun s' ↦ Function.update q v (some s')
      else μ
  | _ => μ

@[simp, grind =]
lemma freshQualityStep_fromSource {k : ℕ} [NeZero k] (M : QualityChain k)
    (st : V → FreshNodeState) (μ : PMF (V → Option (Fin k))) (τ : ℝ≥0) (v : V) :
    freshQualityStep G M st μ (τ, FwdEdge.fromSource G v) =
      if (st v).1 < (τ : ℝ) then
        μ.bind fun q ↦ (M.qualityPMF 0 1).map fun s' ↦ Function.update q v (some s')
      else μ := rfl

@[simp, grind =]
lemma freshQualityStep_internal {k : ℕ} [NeZero k] (M : QualityChain k)
    (st : V → FreshNodeState) (μ : PMF (V → Option (Fin k))) (τ : ℝ≥0)
    {u v : V} (h : G.Adj u v) :
    freshQualityStep G M st μ (τ, FwdEdge.internal h) =
      if (st v).1 < (st u).1 then
        μ.bind fun q ↦
          match q u with
          | none => PMF.pure q
          | some s_u => (M.qualityPMF s_u 1).map fun s' ↦ Function.update q v (some s')
      else μ := rfl

/-- Multi-step stochastic evolution of the joint quality distribution along `events`. -/
@[expose] noncomputable def freshQualityRun {k : ℕ} [NeZero k] (M : QualityChain k) :
    List (ℝ≥0 × FwdEdge G) → (V → FreshNodeState) → PMF (V → Option (Fin k)) →
      PMF (V → Option (Fin k))
  | [], _, μ => μ
  | ev :: rest, st, μ =>
      freshQualityRun M rest (freshStep G st ev) (freshQualityStep G M st μ ev)

@[simp]
lemma freshQualityRun_nil {k : ℕ} [NeZero k] (M : QualityChain k)
    (st : V → FreshNodeState) (μ : PMF (V → Option (Fin k))) :
    freshQualityRun G M [] st μ = μ := rfl

@[simp]
lemma freshQualityRun_cons {k : ℕ} [NeZero k] (M : QualityChain k) (ev : ℝ≥0 × FwdEdge G)
    (rest : List (ℝ≥0 × FwdEdge G)) (st : V → FreshNodeState) (μ : PMF (V → Option (Fin k))) :
    freshQualityRun G M (ev :: rest) st μ =
      freshQualityRun G M rest (freshStep G st ev) (freshQualityStep G M st μ ev) := rfl

@[simp]
lemma freshQualityRun_append {k : ℕ} [NeZero k] (M : QualityChain k)
    (l₁ l₂ : List (ℝ≥0 × FwdEdge G)) (st : V → FreshNodeState) (μ : PMF (V → Option (Fin k))) :
    freshQualityRun G M (l₁ ++ l₂) st μ =
      freshQualityRun G M l₂ (freshRun G l₁ st) (freshQualityRun G M l₁ st μ) := by
  induction l₁ generalizing st μ with
  | nil => rfl
  | cons ev rest ih => simp [freshQualityRun_cons, freshRun_cons, ih]

/-- Joint quality distribution across `V` starting from empty packets `fun _ ↦ none` along the
forward event stream `events`. -/
@[expose] noncomputable def freshQualityStatePMF {k : ℕ} [NeZero k] (M : QualityChain k)
    (events : List (ℝ≥0 × FwdEdge G)) : PMF (V → Option (Fin k)) :=
  freshQualityRun G M events freshInit (PMF.pure fun _ ↦ none)

private lemma freshQualityStep_invariant {k : ℕ} [NeZero k] (M : QualityChain k)
    (st : V → FreshNodeState) (hst : ∀ w, 0 ≤ (st w).1)
    (μ : PMF (V → Option (Fin k)))
    (hμ : ∀ w, μ.map (· w) =
      if 0 < (st w).1 then (M.qualityPMF 0 (st w).2).map some else PMF.pure none)
    (ev : ℝ≥0 × FwdEdge G) :
    ∀ w, (freshQualityStep G M st μ ev).map (· w) =
      if 0 < (freshStep G st ev w).1 then
        (M.qualityPMF 0 (freshStep G st ev w).2).map some
      else PMF.pure none := by
  rcases ev with ⟨τ, e⟩
  refine fwdEdge_cases G (P := fun e ↦ ∀ w,
    (freshQualityStep G M st μ (τ, e)).map (· w) =
      if 0 < (freshStep G st (τ, e) w).1 then
        (M.qualityPMF 0 (freshStep G st (τ, e) w).2).map some
      else PMF.pure none) ?_ ?_ e
  · intro v w
    rw [freshQualityStep_fromSource, freshStep_fromSource]
    by_cases hcond : (st v).1 < (τ : ℝ)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hτpos : 0 < (τ : ℝ) := lt_of_le_of_lt (hst v) hcond
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, hτpos, ↓reduceIte]
        rw [PMF.map_bind]
        have hstep : ∀ q : V → Option (Fin k),
            ((M.qualityPMF 0 1).map fun s' ↦ Function.update q w (some s')).map
                (fun x : V → Option (Fin k) ↦ x w) =
              (M.qualityPMF 0 1).map some := fun q ↦ by
          rw [PMF.map_comp]
          have hfn : ((fun x : V → Option (Fin k) ↦ x w) ∘
              fun s' ↦ Function.update q w (some s')) = some :=
            funext fun s' ↦ Function.update_self _ _ _
          rw [hfn]
        simp_rw [hstep, PMF.bind_const]
      · simp only [Function.update_of_ne hwv]
        rw [PMF.map_bind]
        have hstep : ∀ q : V → Option (Fin k),
            ((M.qualityPMF 0 1).map fun s' ↦ Function.update q v (some s')).map
                (fun x : V → Option (Fin k) ↦ x w) =
              PMF.pure (q w) := fun q ↦ by
          rw [PMF.map_comp]
          have hconst : ((fun x : V → Option (Fin k) ↦ x w) ∘
              fun s' ↦ Function.update q v (some s')) = Function.const (Fin k) (q w) :=
            funext fun s' ↦ by simp [Function.update_of_ne hwv]
          rw [hconst, PMF.map_const]
        simp_rw [hstep]
        rw [show (fun q : V → Option (Fin k) ↦ PMF.pure (q w)) =
            PMF.pure ∘ (fun q : V → Option (Fin k) ↦ q w) from rfl, PMF.bind_pure_comp]
        exact hμ w
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      exact hμ w
  · intro u v hxy w
    rw [freshQualityStep_internal, freshStep_internal]
    by_cases hcond : (st v).1 < (st u).1
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hupos : 0 < (st u).1 := lt_of_le_of_lt (hst v) hcond
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, hupos, ↓reduceIte]
        rw [PMF.map_bind]
        have hstep : ∀ q : V → Option (Fin k),
            (match q u with
              | none => PMF.pure q
              | some s_u => (M.qualityPMF s_u 1).map fun s' ↦ Function.update q w (some s')).map
                (fun x : V → Option (Fin k) ↦ x w) =
              match q u with
              | none => PMF.pure (q w)
              | some s_u => (M.qualityPMF s_u 1).map some := fun q ↦ by
          cases q u with
          | none => simp [PMF.pure_map]
          | some s_u =>
            dsimp only
            rw [PMF.map_comp]
            have hfn : ((fun x : V → Option (Fin k) ↦ x w) ∘
                fun s' ↦ Function.update q w (some s')) = some :=
              funext fun s' ↦ Function.update_self _ _ _
            rw [hfn]
        simp_rw [hstep]
        have hu_marg := hμ u
        rw [ite_eq_left hupos] at hu_marg
        have hbind_eq :
            (μ.bind fun q ↦ match q u with
              | none => PMF.pure (q w)
              | some s_u => (M.qualityPMF s_u 1).map some) =
            (μ.map (· u)).bind fun o ↦ match o with
              | none => PMF.pure none
              | some s_u => (M.qualityPMF s_u 1).map some := by
          ext a
          rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun q ↦ ?_
          by_cases hqz : μ q = 0
          · simp [hqz]
          · have hne : q u ≠ none := by
              intro hqu
              have hzero : (μ.map (· u)) none = 0 := by
                rw [hu_marg, PMF.map_apply]; simp
              rw [PMF.map_apply, tsum_eq_zero_iff] at hzero
              have hq0 := hzero q
              simp [hqu, hqz] at hq0
            cases hqu : q u with
            | none => exact False.elim (hne hqu)
            | some val =>
              simp only [Function.comp_apply, hqu]
        rw [hbind_eq, hu_marg, PMF.bind_map]
        change ((M.qualityPMF 0 (st u).2).bind fun s_u ↦ (M.qualityPMF s_u 1).map some) =
          (M.qualityPMF 0 ((st u).2 + 1)).map some
        rw [← PMF.map_bind, qualityPMF_bind_one]
      · simp only [Function.update_of_ne hwv]
        rw [PMF.map_bind]
        have hstep : ∀ q : V → Option (Fin k),
            (match q u with
              | none => PMF.pure q
              | some s_u => (M.qualityPMF s_u 1).map fun s' ↦ Function.update q v (some s')).map
                (fun x : V → Option (Fin k) ↦ x w) =
              PMF.pure (q w) := fun q ↦ by
          cases q u with
          | none => simp [PMF.pure_map]
          | some s_u =>
            dsimp only
            rw [PMF.map_comp]
            have hconst : ((fun x : V → Option (Fin k) ↦ x w) ∘
                fun s' ↦ Function.update q v (some s')) = Function.const (Fin k) (q w) :=
              funext fun s' ↦ by simp [Function.update_of_ne hwv]
            rw [hconst, PMF.map_const]
        simp_rw [hstep]
        rw [show (fun q : V → Option (Fin k) ↦ PMF.pure (q w)) =
            PMF.pure ∘ (fun q : V → Option (Fin k) ↦ q w) from rfl, PMF.bind_pure_comp]
        exact hμ w
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      exact hμ w

/-- **Exact Marginal Distribution Theorem**: along any forward timed event stream `l`, node `i`'s
marginal quality distribution under `freshQualityStatePMF G M l` equals
`(M.qualityPMF 0 hop).map some` if `0 < ts` and `PMF.pure none` if `ts = 0`, where
`(ts, hop) = freshRun G l freshInit i`. -/
theorem freshQualityStatePMF_marginal {k : ℕ} [NeZero k] (M : QualityChain k)
    (l : List (ℝ≥0 × FwdEdge G)) (i : V) :
    (freshQualityStatePMF G M l).map (· i) =
      if 0 < (freshRun G l freshInit i).1 then
        (M.qualityPMF 0 (freshRun G l freshInit i).2).map some
      else PMF.pure none := by
  have hinv : ∀ (l : List (ℝ≥0 × FwdEdge G)) (st : V → FreshNodeState)
      (hst : ∀ w, 0 ≤ (st w).1) (μ : PMF (V → Option (Fin k)))
      (hμ : ∀ w, μ.map (· w) =
        if 0 < (st w).1 then (M.qualityPMF 0 (st w).2).map some else PMF.pure none),
      ∀ w, (freshQualityRun G M l st μ).map (· w) =
        if 0 < (freshRun G l st w).1 then
          (M.qualityPMF 0 (freshRun G l st w).2).map some
        else PMF.pure none := by
    intro l
    induction l with
    | nil => intro st _ μ hμ w; exact hμ w
    | cons ev rest ih =>
      intro st hst μ hμ w
      rw [freshQualityRun_cons, freshRun_cons]
      exact ih (freshStep G st ev) (freshStep_ts_nonneg G st ev hst)
        (freshQualityStep G M st μ ev) (freshQualityStep_invariant G M st hst μ hμ ev) w
  refine hinv l freshInit (fun _ ↦ le_rfl) (PMF.pure fun _ ↦ none) (fun w ↦ ?_) i
  simp [freshInit_apply, PMF.pure_map]

theorem freshQualityStatePMF_marginal_apply_none {k : ℕ} [NeZero k] (M : QualityChain k)
    (l : List (ℝ≥0 × FwdEdge G)) (i : V) :
    (freshQualityStatePMF G M l).map (· i) none =
      if (freshRun G l freshInit i).1 = 0 then 1 else 0 := by
  rw [freshQualityStatePMF_marginal]
  by_cases h : 0 < (freshRun G l freshInit i).1
  · have hne : (freshRun G l freshInit i).1 ≠ 0 := h.ne'
    rw [ite_eq_left h, ite_eq_right hne, PMF.map_apply]
    simp
  · have hle := not_lt.mp h
    have hnn := freshRun_ts_nonneg G l freshInit (fun _ ↦ le_rfl) i
    have heq : (freshRun G l freshInit i).1 = 0 := le_antisymm hle hnn
    rw [ite_eq_right h, ite_eq_left heq, PMF.pure_apply_self]

theorem freshQualityStatePMF_marginal_apply_some {k : ℕ} [NeZero k] (M : QualityChain k)
    (l : List (ℝ≥0 × FwdEdge G)) (i : V) (s : Fin k) :
    (freshQualityStatePMF G M l).map (· i) (some s) =
      if 0 < (freshRun G l freshInit i).1 then
        ENNReal.ofReal (M.qualityDist 0 (freshRun G l freshInit i).2 s)
      else 0 := by
  rw [freshQualityStatePMF_marginal]
  by_cases h : 0 < (freshRun G l freshInit i).1
  · rw [ite_eq_left h, ite_eq_left h, PMF.map_apply, tsum_fintype]
    simp [Option.some.injEq, QualityChain.qualityPMF_apply]
  · rw [ite_eq_right h, ite_eq_right h, PMF.pure_apply_of_ne]
    simp

/-- Marginal invariance of `freshQualityStatePMF` under strictly monotone time reparameterizations
fixing `0`. -/
theorem freshQualityStatePMF_map_time {k : ℕ} [NeZero k] (M : QualityChain k) (φ : ℝ≥0 → ℝ≥0)
    (hφ0 : φ 0 = 0) (hφ : StrictMono φ) (l : List (ℝ≥0 × FwdEdge G)) (i : V) :
    (freshQualityStatePMF G M (l.map fun p ↦ (φ p.1, p.2))).map (· i) =
      (freshQualityStatePMF G M l).map (· i) := by
  have hrun := freshRun_map_time_freshInit G φ hφ0 hφ l
  have hts_nn₁ := freshRun_ts_nonneg G (l.map fun p ↦ (φ p.1, p.2)) freshInit (fun _ ↦ le_rfl) i
  have hts_nn₂ := freshRun_ts_nonneg G l freshInit (fun _ ↦ le_rfl) i
  have hpos_iff :
      0 < (freshRun G (l.map fun p ↦ (φ p.1, p.2)) freshInit i).1 ↔
        0 < (freshRun G l freshInit i).1 := by
    simp only [lt_iff_le_and_ne, hts_nn₁, hts_nn₂, true_and, ne_eq]
    rw [eq_comm, hrun.2 i, eq_comm]
  rw [freshQualityStatePMF_marginal, freshQualityStatePMF_marginal, hrun.1 i]
  by_cases h : 0 < (freshRun G l freshInit i).1
  · rw [ite_eq_left (hpos_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hpos_iff.mp h), ite_eq_right h]

end MarkovQualityExecution

/-! ### 2. MergeSort Compatibility and Measurability of `orderedTimedEventsOn` -/

section SortingAndMeasurability

private lemma list_merge_map {α β : Type*} (leα : α → α → Bool) (leβ : β → β → Bool)
    (g : α → β) (hcompat : ∀ x y, leβ (g x) (g y) = leα x y) :
    ∀ l₁ l₂ : List α, (l₁.map g).merge (l₂.map g) leβ = (l₁.merge l₂ leα).map g
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    rw [List.map_cons, List.map_cons, List.cons_merge_cons, List.cons_merge_cons, hcompat x y]
    split_ifs
    · rw [← List.map_cons (f := g) (a := y) (l := ys),
        list_merge_map leα leβ g hcompat xs (y :: ys)]
      rfl
    · rw [← List.map_cons (f := g) (a := x) (l := xs),
        list_merge_map leα leβ g hcompat (x :: xs) ys]
      rfl

/-- Sorting commutes with any map `g : α → β` preserving the Boolean comparator. -/
theorem list_mergeSort_map {α β : Type*} (leα : α → α → Bool) (leβ : β → β → Bool)
    (g : α → β) (hcompat : ∀ x y, leβ (g x) (g y) = leα x y) :
    ∀ l : List α, (l.map g).mergeSort leβ = (l.mergeSort leα).map g
  | [] => by simp
  | [a] => by simp
  | a :: b :: xs => by
    let l := a :: b :: xs
    let k := (l.length + 1) / 2
    have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    have hbal1 : (l.drop k).length ≤ (l.take k).length := by
      simp [List.length_take, List.length_drop, l, k]; omega
    have hbal2 : (l.take k).length ≤ (l.drop k).length + 1 := by
      simp [List.length_take, List.length_drop, l, k]; omega
    have hmap : l.map g = (l.take k).map g ++ (l.drop k).map g := by
      conv_lhs => rw [hsplit, List.map_append]
    change (l.map g).mergeSort leβ = (l.mergeSort leα).map g
    rw [hmap, List.mergeSort_append _ _
      (by simp only [List.length_map]; exact hbal1)
      (by simp only [List.length_map]; exact hbal2)]
    conv_rhs => rw [hsplit, List.mergeSort_append _ _ hbal1 hbal2]
    rw [list_mergeSort_map leα leβ g hcompat (l.take k),
      list_mergeSort_map leα leβ g hcompat (l.drop k),
      list_merge_map leα leβ g hcompat]
termination_by l => l.length

/-- A function `f : Ω → α` is measurable if `Ω` admits a countable cover by measurable sets on each
of which `f` agrees with a measurable function `g i`. -/
theorem measurable_of_countable_cover {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable ι] (s : ι → Set Ω) (hs_meas : ∀ i, MeasurableSet (s i))
    (hs_cov : ⋃ i, s i = Set.univ) (f : Ω → α) (g : ι → Ω → α)
    (hg_meas : ∀ i, Measurable (g i)) (hfg : ∀ i, ∀ ω ∈ s i, f ω = g i ω) :
    Measurable f := by
  intro t ht
  have hpre : f ⁻¹' t = ⋃ i, s i ∩ g i ⁻¹' t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      have hcov : ω ∈ ⋃ i, s i := hs_cov ▸ Set.mem_univ ω
      rcases Set.mem_iUnion.mp hcov with ⟨i, hi⟩
      exact ⟨i, hi, by simpa [hfg i ω hi] using h⟩
    · rintro ⟨i, hi, hgi⟩
      simpa [hfg i ω hi] using hgi
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hs_meas i).inter (hg_meas i ht)

private lemma measurable_measure_restrict_Ioc (a b : ℝ≥0) :
    Measurable fun μ : Measure ℝ≥0 ↦ μ.restrict (Ioc a b) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simpa [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Ioc)

private lemma measurable_natFloor_nnreal : Measurable (Nat.floor : ℝ≥0 → ℕ) := by
  refine measurable_to_countable' fun n ↦ ?_
  have hpre : ((Nat.floor : ℝ≥0 → ℕ) ⁻¹' {n}) =
      (Set.Ico (n : ℝ≥0) ((n : ℝ≥0) + 1) : Set ℝ≥0) := by
    ext x
    change ⌊x⌋₊ = n ↔ (n : ℝ≥0) ≤ x ∧ x < (n : ℝ≥0) + 1
    exact Nat.floor_eq_iff zero_le
  rw [hpre]
  exact measurableSet_Ico

private lemma list_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

private lemma list_map_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → γ) :
    (l.flatMap f).map g = l.flatMap fun a ↦ (f a).map g := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, ih]

private lemma measurable_freshRun_idxList {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    {M : ℕ} (G : SimpleGraph V) (τ : Fin M → Ω → ℝ≥0) (hτ : ∀ idx, Measurable (τ idx))
    (es : Fin M → FwdEdge G) :
    ∀ (idxList : List (Fin M)) (init : V → Ω → FreshNodeState),
      (∀ v, Measurable fun ω ↦ (init v ω).1) →
      (∀ v, Measurable fun ω ↦ (init v ω).2) →
      (∀ v, Measurable fun ω ↦
        (freshRun G (idxList.map fun j ↦ (τ j ω, es j)) (fun w ↦ init w ω) v).1) ∧
      (∀ v, Measurable fun ω ↦
        (freshRun G (idxList.map fun j ↦ (τ j ω, es j)) (fun w ↦ init w ω) v).2) := by
  intro idxList
  induction idxList with
  | nil =>
    intro init hinit1 hinit2
    exact ⟨hinit1, hinit2⟩
  | cons j rest ih =>
    intro init hinit1 hinit2
    simp only [List.map_cons, freshRun_cons]
    let next : V → Ω → FreshNodeState := fun w ω ↦ freshStep G (fun u ↦ init u ω) (τ j ω, es j) w
    have hnext : (∀ w, Measurable fun ω ↦ (next w ω).1) ∧
        (∀ w, Measurable fun ω ↦ (next w ω).2) := by
      refine fwdEdge_cases G (P := fun e ↦
        (∀ w, Measurable fun ω ↦ (freshStep G (fun u ↦ init u ω) (τ j ω, e) w).1) ∧
          (∀ w, Measurable fun ω ↦ (freshStep G (fun u ↦ init u ω) (τ j ω, e) w).2))
        ?_ ?_ (es j)
      · intro v
        have hτcoe : Measurable fun ω ↦ ((τ j ω : ℝ≥0) : ℝ) :=
          NNReal.continuous_coe.measurable.comp (hτ j)
        have hlt : MeasurableSet {ω | (init v ω).1 < ((τ j ω : ℝ≥0) : ℝ)} :=
          measurableSet_lt (hinit1 v) hτcoe
        refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
        · by_cases hw : w = v
          · subst hw
            simpa only [freshStep_fromSource, apply_ite (fun f : V → FreshNodeState ↦ (f w).1),
              Function.update_self] using Measurable.ite hlt hτcoe (hinit1 w)
          · simpa only [freshStep_fromSource, apply_ite (fun f : V → FreshNodeState ↦ (f w).1),
              Function.update_of_ne hw, ite_self] using hinit1 w
        · by_cases hw : w = v
          · subst hw
            simpa only [freshStep_fromSource, apply_ite (fun f : V → FreshNodeState ↦ (f w).2),
              Function.update_self] using Measurable.ite hlt measurable_const (hinit2 w)
          · simpa only [freshStep_fromSource, apply_ite (fun f : V → FreshNodeState ↦ (f w).2),
              Function.update_of_ne hw, ite_self] using hinit2 w
      · intro u v hxy
        have hlt : MeasurableSet {ω | (init v ω).1 < (init u ω).1} :=
          measurableSet_lt (hinit1 v) (hinit1 u)
        refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
        · by_cases hw : w = v
          · subst hw
            simpa only [freshStep_internal, apply_ite (fun f : V → FreshNodeState ↦ (f w).1),
              Function.update_self] using Measurable.ite hlt (hinit1 u) (hinit1 w)
          · simpa only [freshStep_internal, apply_ite (fun f : V → FreshNodeState ↦ (f w).1),
              Function.update_of_ne hw, ite_self] using hinit1 w
        · by_cases hw : w = v
          · subst hw
            simpa only [freshStep_internal, apply_ite (fun f : V → FreshNodeState ↦ (f w).2),
              Function.update_self] using Measurable.ite hlt ((hinit2 u).add_const 1) (hinit2 w)
          · simpa only [freshStep_internal, apply_ite (fun f : V → FreshNodeState ↦ (f w).2),
              Function.update_of_ne hw, ite_self] using hinit2 w
    exact ih next hnext.1 hnext.2

section StreamMeasurability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def pairsOfCounts (N : FwdEdge G → ℕ) : List (FwdEdge G × ℕ) :=
  (Finset.univ : Finset (FwdEdge G)).toList.flatMap fun e ↦
    (List.range (N e)).map fun k ↦ (e, k)

/-- Both coordinates `(ts, hop)` of `freshRun G (orderedTimedEventsOn G a b η) freshInit i` are
measurable functions of the Poisson point-process configuration `η`. -/
theorem measurable_freshRun_orderedTimedEventsOn (a b : ℝ≥0) (i : V) :
    (Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦
      (freshRun G (orderedTimedEventsOn G a b η) freshInit i).1) ∧
    (Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦
      (freshRun G (orderedTimedEventsOn G a b η) freshInit i).2) := by
  let countEdge : (FwdEdge G → Measure ℝ≥0) → FwdEdge G → ℕ := fun η e ↦
    ⌊(((η e).restrict (Ioc a b)) Set.univ).toNNReal⌋₊
  have hcount_meas : ∀ e : FwdEdge G, Measurable (fun η ↦ countEdge η e) := fun e ↦
    measurable_natFloor_nnreal.comp
      (ENNReal.measurable_toNNReal.comp
        ((Measure.measurable_coe MeasurableSet.univ).comp
          ((measurable_measure_restrict_Ioc a b).comp (measurable_pi_apply e))))
  let timeAt : (FwdEdge G → Measure ℝ≥0) → FwdEdge G × ℕ → ℝ≥0 := fun η p ↦
    (((η p.1).restrict (Ioc a b)).occurrenceTime p.2).toNNReal
  have htime_meas : ∀ p : FwdEdge G × ℕ, Measurable (fun η ↦ timeAt η p) := fun p ↦
    ENNReal.measurable_toNNReal.comp
      ((Measure.measurable_occurrenceTime p.2).comp
        ((measurable_measure_restrict_Ioc a b).comp (measurable_pi_apply p.1)))
  let idxType := Σ (N : FwdEdge G → ℕ),
    Fin (pairsOfCounts G N).length → Fin (pairsOfCounts G N).length → Bool
  let cell : idxType → Set (FwdEdge G → Measure ℝ≥0) := fun ⟨N, cmp⟩ ↦
    {η | (∀ e, countEdge η e = N e) ∧
      ∀ idx₁ idx₂ : Fin (pairsOfCounts G N).length,
        decide (timeAt η (pairsOfCounts G N)[idx₁] ≤ timeAt η (pairsOfCounts G N)[idx₂]) =
          cmp idx₁ idx₂}
  have hcell_meas : ∀ c : idxType, MeasurableSet (cell c) := by
    rintro ⟨N, cmp⟩
    have h1 : MeasurableSet {η | ∀ e, countEdge η e = N e} := by
      rw [show {η | ∀ e, countEdge η e = N e} = ⋂ e : FwdEdge G, {η | countEdge η e = N e} from
        by ext η; simp]
      exact MeasurableSet.iInter fun e ↦
        (hcount_meas e) (MeasurableSingletonClass.measurableSet_singleton (N e))
    have h2 : MeasurableSet {η | ∀ idx₁ idx₂ : Fin (pairsOfCounts G N).length,
        decide (timeAt η (pairsOfCounts G N)[idx₁] ≤ timeAt η (pairsOfCounts G N)[idx₂]) =
          cmp idx₁ idx₂} := by
      have heq : {η | ∀ idx₁ idx₂ : Fin (pairsOfCounts G N).length,
          decide (timeAt η (pairsOfCounts G N)[idx₁] ≤ timeAt η (pairsOfCounts G N)[idx₂]) =
            cmp idx₁ idx₂} =
          ⋂ idx₁ : Fin (pairsOfCounts G N).length,
            ⋂ idx₂ : Fin (pairsOfCounts G N).length,
              {η | decide (timeAt η (pairsOfCounts G N)[idx₁] ≤
                timeAt η (pairsOfCounts G N)[idx₂]) = cmp idx₁ idx₂} := by
        ext η; simp
      rw [heq]
      refine MeasurableSet.iInter fun idx₁ ↦ MeasurableSet.iInter fun idx₂ ↦ ?_
      have hle : MeasurableSet {η | timeAt η (pairsOfCounts G N)[idx₁] ≤
          timeAt η (pairsOfCounts G N)[idx₂]} :=
        measurableSet_le (htime_meas _) (htime_meas _)
      cases hcmp : cmp idx₁ idx₂
      · convert hle.compl using 1; ext η; simp
      · convert hle using 1; ext η; simp
    exact h1.inter h2
  have hcell_cov : ⋃ c : idxType, cell c = Set.univ := by
    ext η
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⟨countEdge η, fun idx₁ idx₂ ↦
      decide (timeAt η (pairsOfCounts G (countEdge η))[idx₁] ≤
        timeAt η (pairsOfCounts G (countEdge η))[idx₂])⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hcell_eq : ∀ (c : idxType) {η}, η ∈ cell c →
      orderedTimedEventsOn G a b η =
        ((List.finRange (pairsOfCounts G c.1).length).mergeSort (fun x y ↦ c.2 x y)).map
          fun idx ↦ (timeAt η (pairsOfCounts G c.1)[idx], (pairsOfCounts G c.1)[idx].1) := by
    rintro ⟨N, cmp⟩ η ⟨hN, hcmp⟩
    have hcollect : collectTimedEventsOn G a b η =
        (pairsOfCounts G N).map fun p ↦ (timeAt η p, p.1) := by
      rw [collectTimedEventsOn_def, pairsOfCounts, list_map_flatMap]
      congr 1
      funext e
      dsimp only
      rw [List.map_map, show ⌊(((η e).restrict (Ioc a b)) Set.univ).toNNReal⌋₊ = N e from hN e]
      rfl
    have hfin : (pairsOfCounts G N).map (fun p ↦ (timeAt η p, p.1)) =
        (List.finRange (pairsOfCounts G N).length).map
          fun idx ↦ (timeAt η (pairsOfCounts G N)[idx], (pairsOfCounts G N)[idx].1) := by
      rw [list_map_finRange]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp
    rw [orderedTimedEventsOn_def, hcollect, hfin]
    refine list_mergeSort_map (fun x y ↦ cmp x y) (fun p q ↦ decide (p.1 ≤ q.1))
      (fun idx ↦ (timeAt η (pairsOfCounts G N)[idx], (pairsOfCounts G N)[idx].1)) ?_ _
    intro idx₁ idx₂
    exact hcmp idx₁ idx₂
  have hpiece : ∀ c : idxType,
      (Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦
        (freshRun G (((List.finRange (pairsOfCounts G c.1).length).mergeSort
            (fun x y ↦ c.2 x y)).map
            fun idx ↦ (timeAt η (pairsOfCounts G c.1)[idx], (pairsOfCounts G c.1)[idx].1))
          freshInit i).1) ∧
      (Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦
        (freshRun G (((List.finRange (pairsOfCounts G c.1).length).mergeSort
            (fun x y ↦ c.2 x y)).map
            fun idx ↦ (timeAt η (pairsOfCounts G c.1)[idx], (pairsOfCounts G c.1)[idx].1))
          freshInit i).2) := by
    rintro ⟨N, cmp⟩
    have hr := measurable_freshRun_idxList G
      (fun idx : Fin (pairsOfCounts G N).length ↦ fun η ↦ timeAt η (pairsOfCounts G N)[idx])
      (fun idx ↦ htime_meas _) (fun idx ↦ (pairsOfCounts G N)[idx].1)
      ((List.finRange (pairsOfCounts G N).length).mergeSort (fun x y ↦ cmp x y))
      (fun w _ ↦ freshInit w) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    exact ⟨hr.1 i, hr.2 i⟩
  refine ⟨?_, ?_⟩
  · refine measurable_of_countable_cover cell hcell_meas hcell_cov _
      (fun c η ↦ (freshRun G (((List.finRange (pairsOfCounts G c.1).length).mergeSort
        (fun x y ↦ c.2 x y)).map
        fun idx ↦ (timeAt η (pairsOfCounts G c.1)[idx], (pairsOfCounts G c.1)[idx].1))
        freshInit i).1)
      (fun c ↦ (hpiece c).1) (fun c η hη ↦ ?_)
    rw [hcell_eq c hη]
  · refine measurable_of_countable_cover cell hcell_meas hcell_cov _
      (fun c η ↦ (freshRun G (((List.finRange (pairsOfCounts G c.1).length).mergeSort
        (fun x y ↦ c.2 x y)).map
        fun idx ↦ (timeAt η (pairsOfCounts G c.1)[idx], (pairsOfCounts G c.1)[idx].1))
        freshInit i).2)
      (fun c ↦ (hpiece c).2) (fun c η hη ↦ ?_)
    rw [hcell_eq c hη]

end StreamMeasurability

end SortingAndMeasurability

/-! ### 3. Forward Age Process and Marginal Quality Probabilities -/

section ForwardAgeAndQuality

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact source generation timestamp $N_i(t) \in [0, t]$ of the freshest packet stored at node
`i` at time `t` under Poisson realization `η` (`0` if no packet has reached `i` in `(0, t]`). -/
@[expose] noncomputable def forwardFreshestTimestamp (i : V) (t : ℝ≥0)
    (η : FwdEdge G → Measure ℝ≥0) : ℝ :=
  (freshRun G (orderedTimedEvents G t η) freshInit i).1

lemma forwardFreshestTimestamp_def (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    forwardFreshestTimestamp G i t η = (freshRun G (orderedTimedEvents G t η) freshInit i).1 := rfl

/-- Continuous age process $\tilde{X}_i(t) := t - N_i(t)$ at node `i` at time `t` in the genuine
continuous-time forward gossip model. -/
@[expose] noncomputable def forwardAgeProcess (i : V) (t : ℝ≥0)
    (η : FwdEdge G → Measure ℝ≥0) : ℝ :=
  (t : ℝ) - forwardFreshestTimestamp G i t η

lemma forwardAgeProcess_def (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    forwardAgeProcess G i t η = (t : ℝ) - forwardFreshestTimestamp G i t η := rfl

theorem forwardFreshestTimestamp_nonneg (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    0 ≤ forwardFreshestTimestamp G i t η :=
  freshRun_ts_nonneg G (orderedTimedEvents G t η) freshInit (fun _ ↦ le_rfl) i

theorem forwardFreshestTimestamp_le (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    forwardFreshestTimestamp G i t η ≤ (t : ℝ) := by
  rw [forwardFreshestTimestamp_def, orderedTimedEvents_def]
  exact freshRun_orderedTimedEventsOn_ts_le G 0 t η i

theorem forwardAgeProcess_nonneg (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    0 ≤ forwardAgeProcess G i t η :=
  sub_nonneg.mpr (forwardFreshestTimestamp_le G i t η)

theorem forwardAgeProcess_le (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    forwardAgeProcess G i t η ≤ (t : ℝ) :=
  sub_le_self (t : ℝ) (forwardFreshestTimestamp_nonneg G i t η)

theorem measurable_forwardFreshestTimestamp (i : V) (t : ℝ≥0) :
    Measurable (forwardFreshestTimestamp G i t) := by
  have heq : forwardFreshestTimestamp G i t =
      fun η ↦ (freshRun G (orderedTimedEventsOn G 0 t η) freshInit i).1 :=
    funext fun η ↦ by rw [forwardFreshestTimestamp_def, orderedTimedEvents_def]
  rw [heq]
  exact (measurable_freshRun_orderedTimedEventsOn G 0 t i).1

theorem measurable_forwardAgeProcess (i : V) (t : ℝ≥0) :
    Measurable (forwardAgeProcess G i t) :=
  measurable_const.sub (measurable_forwardFreshestTimestamp G i t)

variable {k : ℕ}

/-- Conditional probability that node `i` stores quality state `q : Option (Fin k)` at time `t`
given Poisson arrival realization `η`, computed by executing `M` step-by-step along
`orderedTimedEvents G t η`. -/
@[expose] noncomputable def forwardQualityCondProb [NeZero k] (M : QualityChain k) (i : V)
    (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) (q : Option (Fin k)) : ℝ :=
  ((freshQualityStatePMF G M (orderedTimedEvents G t η)).map (· i) q).toReal

lemma forwardQualityCondProb_none [NeZero k] (M : QualityChain k) (i : V) (t : ℝ≥0)
    (η : FwdEdge G → Measure ℝ≥0) :
    forwardQualityCondProb G M i t η none =
      if (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0 then 1 else 0 := by
  rw [forwardQualityCondProb, freshQualityStatePMF_marginal_apply_none]
  split_ifs <;> simp

lemma forwardQualityCondProb_some [NeZero k] (M : QualityChain k) (i : V) (t : ℝ≥0)
    (η : FwdEdge G → Measure ℝ≥0) (s : Fin k) :
    forwardQualityCondProb G M i t η (some s) =
      if 0 < (freshRun G (orderedTimedEvents G t η) freshInit i).1 then
        M.qualityDist 0 (freshRun G (orderedTimedEvents G t η) freshInit i).2 s
      else 0 := by
  rw [forwardQualityCondProb, freshQualityStatePMF_marginal_apply_some]
  split_ifs
  · exact ENNReal.toReal_ofReal (M.qualityDist_nonneg 0 _ s)
  · simp

theorem forwardQualityCondProb_nonneg [NeZero k] (M : QualityChain k) (i : V) (t : ℝ≥0)
    (η : FwdEdge G → Measure ℝ≥0) (q : Option (Fin k)) :
    0 ≤ forwardQualityCondProb G M i t η q :=
  ENNReal.toReal_nonneg

theorem sum_forwardQualityCondProb_eq_one [NeZero k] (M : QualityChain k) (i : V) (t : ℝ≥0)
    (η : FwdEdge G → Measure ℝ≥0) :
    ∑ q : Option (Fin k), forwardQualityCondProb G M i t η q = 1 := by
  have hsum_enn :
      ∑ q : Option (Fin k),
        (freshQualityStatePMF G M (orderedTimedEvents G t η)).map (· i) q = 1 := by
    have htsum := ((freshQualityStatePMF G M (orderedTimedEvents G t η)).map (· i)).tsum_coe
    rwa [tsum_fintype] at htsum
  have hfin : ∀ q : Option (Fin k),
      (freshQualityStatePMF G M (orderedTimedEvents G t η)).map (· i) q ≠ ⊤ := fun q ↦
    PMF.apply_ne_top _ q
  change ∑ q : Option (Fin k),
      ((freshQualityStatePMF G M (orderedTimedEvents G t η)).map (· i) q).toReal = 1
  rw [← ENNReal.toReal_sum (fun q _ ↦ hfin q), hsum_enn, ENNReal.toReal_one]

theorem measurable_forwardQualityCondProb [NeZero k] (M : QualityChain k) (i : V) (t : ℝ≥0)
    (q : Option (Fin k)) :
    Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦ forwardQualityCondProb G M i t η q := by
  have hr := measurable_freshRun_orderedTimedEventsOn G 0 t i
  cases q with
  | none =>
    have hfun : (fun η ↦ forwardQualityCondProb G M i t η none) =
        fun η ↦ if (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0 then 1 else 0 :=
      funext fun η ↦ forwardQualityCondProb_none G M i t η
    rw [hfun]
    simp_rw [orderedTimedEvents_def]
    exact Measurable.ite (hr.1 (MeasurableSingletonClass.measurableSet_singleton 0))
      measurable_const measurable_const
  | some s =>
    have hfun : (fun η ↦ forwardQualityCondProb G M i t η (some s)) = fun η ↦
        if 0 < (freshRun G (orderedTimedEvents G t η) freshInit i).1 then
          M.qualityDist 0 (freshRun G (orderedTimedEvents G t η) freshInit i).2 s
        else 0 :=
      funext fun η ↦ forwardQualityCondProb_some G M i t η s
    rw [hfun]
    simp_rw [orderedTimedEvents_def]
    exact Measurable.ite (measurableSet_lt measurable_const hr.1)
      ((measurable_from_top : Measurable (fun m : ℕ ↦ M.qualityDist 0 m s)).comp hr.2)
      measurable_const

theorem integrable_forwardQualityCondProb [NeZero k] (rate : ℝ)
    (M : QualityChain k) (i : V) (t : ℝ≥0) (q : Option (Fin k)) :
    Integrable (fun η : FwdEdge G → Measure ℝ≥0 ↦ forwardQualityCondProb G M i t η q)
      (forwardPoissonMeasure G rate) := by
  refine Integrable.of_bound
    (measurable_forwardQualityCondProb G M i t q).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun η ↦ ?_
  have hnn := forwardQualityCondProb_nonneg G M i t η q
  have hle : forwardQualityCondProb G M i t η q ≤ 1 := by
    rw [← sum_forwardQualityCondProb_eq_one G M i t η]
    exact Finset.single_le_sum (fun q' _ ↦ forwardQualityCondProb_nonneg G M i t η q')
      (Finset.mem_univ q)
  rw [Real.norm_of_nonneg hnn]
  exact hle

/-- Marginal quality-of-information distribution $\mathbb{P}[S_i(t) = q]$ at node `i` at time
`t` under the genuine continuous-time forward Poisson process `forwardPoissonMeasure G rate`. -/
@[expose] noncomputable def forwardQualityProb [NeZero k] (rate : ℝ) (M : QualityChain k) (i : V)
    (t : ℝ≥0) (q : Option (Fin k)) : ℝ :=
  ∫ η, forwardQualityCondProb G M i t η q ∂(forwardPoissonMeasure G rate)

lemma forwardQualityProb_def [NeZero k] (rate : ℝ) (M : QualityChain k) (i : V) (t : ℝ≥0)
    (q : Option (Fin k)) :
    forwardQualityProb G rate M i t q =
      ∫ η, forwardQualityCondProb G M i t η q ∂(forwardPoissonMeasure G rate) := rfl

theorem forwardQualityProb_none_eq [NeZero k] (rate : ℝ) (M : QualityChain k) (i : V) (t : ℝ≥0) :
    forwardQualityProb G rate M i t none =
      (forwardPoissonMeasure G rate).real
        {η | (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0} := by
  rw [forwardQualityProb_def]
  have h1 : (fun η ↦ forwardQualityCondProb G M i t η none) =
      Set.indicator {η | (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0}
        (1 : (FwdEdge G → Measure ℝ≥0) → ℝ) := by
    ext η
    simp [forwardQualityCondProb_none, Set.indicator_apply]
  have hmeas : MeasurableSet
      {η : FwdEdge G → Measure ℝ≥0 |
        (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0} := by
    simp_rw [orderedTimedEvents_def]
    exact (measurable_freshRun_orderedTimedEventsOn G 0 t i).1
      (MeasurableSingletonClass.measurableSet_singleton 0)
  rw [h1, integral_indicator_one hmeas]

theorem forwardQualityProb_some_eq [NeZero k] (rate : ℝ) (M : QualityChain k) (i : V) (t : ℝ≥0)
    (s : Fin k) :
    forwardQualityProb G rate M i t (some s) =
      ∫ η, (if 0 < (freshRun G (orderedTimedEvents G t η) freshInit i).1 then
          M.qualityDist 0 (freshRun G (orderedTimedEvents G t η) freshInit i).2 s
        else 0) ∂(forwardPoissonMeasure G rate) := by
  rw [forwardQualityProb_def]
  simp_rw [forwardQualityCondProb_some]

theorem sum_forwardQualityProb_eq_one [NeZero k] (rate : ℝ)
    (M : QualityChain k) (i : V) (t : ℝ≥0) :
    ∑ q : Option (Fin k), forwardQualityProb G rate M i t q = 1 := by
  simp_rw [forwardQualityProb_def]
  rw [← integral_finsetSum Finset.univ
    (fun q _ ↦ integrable_forwardQualityCondProb G rate M i t q)]
  simp_rw [sum_forwardQualityCondProb_eq_one, integral_const, Measure.real,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]

theorem forwardQualityProb_nonneg [NeZero k] (rate : ℝ) (M : QualityChain k) (i : V) (t : ℝ≥0)
    (q : Option (Fin k)) :
    0 ≤ forwardQualityProb G rate M i t q :=
  integral_nonneg fun η ↦ forwardQualityCondProb_nonneg G M i t η q

theorem forwardQualityProb_le_one [NeZero k] (rate : ℝ)
    (M : QualityChain k) (i : V) (t : ℝ≥0) (q : Option (Fin k)) :
    forwardQualityProb G rate M i t q ≤ 1 := by
  rw [← sum_forwardQualityProb_eq_one G rate M i t]
  exact Finset.single_le_sum (fun q' _ ↦ forwardQualityProb_nonneg G rate M i t q')
    (Finset.mem_univ q)

end ForwardAgeAndQuality

end Papers.arxiv_2501_13086

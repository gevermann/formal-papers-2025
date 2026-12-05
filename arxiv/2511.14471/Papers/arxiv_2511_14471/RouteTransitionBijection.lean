module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_14471.RouteTransition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transition Graph and Sharp Acyclic Sequential Route Bijection

This module formalizes the induced simple transition graph `StageRoutePlan.toSimpleGraph`, the
canonical sequential plan constructor `planOfRouteSequence`, and the sharp bijection
(`isAcyclicSequentialPlan_planOfRouteSequence`,
`existsUnique_routeSequence_of_isAcyclicSequentialPlan`, and
`existsUnique_routeSequence_matrices_of_isAcyclicSequentialPlan`) between acyclic selected-route
transition plans (`IsAcyclicSequentialPlan`) and nonempty duplicate-free route sequences for
Hanyu Cheng, Liangqi Cheng, and Xiwen Bai (`arXiv:2511.14471v1`, Section 4.1 Equation (4) and
Section 4.2 Equations (8)–(20)) in Lean with standard axioms.

## Main declarations

* `StageRoutePlan.toSimpleGraph`, `isAcyclic_unselectedEdgeCounterexamplePlan`.
* `planOfRouteSequence`, `routeDegree_planOfRouteSequence`, `IsAcyclicSequentialPlan`,
  `isAcyclicSequentialPlan_planOfRouteSequence`, `table2StageOnePlan_eq_planOfRouteSequence`,
  `table3StageTwoPlan_eq_planOfRouteSequence`, `isAcyclicSequentialPlan_table2StageOnePlan`,
  `isAcyclicSequentialPlan_table3StageTwoPlan`,
  `existsUnique_routeSequence_of_isAcyclicSequentialPlan`,
  `existsUnique_routeSequence_matrices_of_isAcyclicSequentialPlan`.

## Source correspondence

* `arXiv:2511.14471v1`, Section 4.1, Equation (4), Tables 2 and 3
  (`\label{tab:p1 route transition}` and `\label{tab:p2 route transition}`), and Section 4.2,
  Equations (8)–(20) (`\label{eq:route_select_3}` through `\label{eq:route_select_15}`):
  `StageRoutePlan.toSimpleGraph`, `IsAcyclicSequentialPlan`, `planOfRouteSequence`,
  `isAcyclicSequentialPlan_planOfRouteSequence`, `table2StageOnePlan_eq_planOfRouteSequence`,
  `table3StageTwoPlan_eq_planOfRouteSequence`, `isAcyclicSequentialPlan_table2StageOnePlan`,
  `isAcyclicSequentialPlan_table3StageTwoPlan`,
  `existsUnique_routeSequence_of_isAcyclicSequentialPlan`,
  `existsUnique_routeSequence_matrices_of_isAcyclicSequentialPlan`.
-/

public section

namespace Papers.arxiv_2511_14471

/-! ### Induced transition graph and sharp acyclic sequential bijection -/

section TransitionGraph

variable {R E : Type*} [Fintype E]

/-- Simple graph on `R` induced by a `StageRoutePlan`, joining distinct routes `r ≠ r'` when
`transMatrix plan r r' = 1` and `transMatrix plan r' r = 1`. -/
def StageRoutePlan.toSimpleGraph (plan : StageRoutePlan R E) : SimpleGraph R where
  Adj r r' := r ≠ r' ∧ transMatrix plan r r' = 1 ∧ transMatrix plan r' r = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma StageRoutePlan.toSimpleGraph_def (plan : StageRoutePlan R E) :
    plan.toSimpleGraph =
      { Adj := fun r r' ↦ r ≠ r' ∧ transMatrix plan r r' = 1 ∧ transMatrix plan r' r = 1
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
lemma StageRoutePlan.toSimpleGraph_adj (plan : StageRoutePlan R E) (r r' : R) :
    (plan.toSimpleGraph).Adj r r' ↔
      r ≠ r' ∧ transMatrix plan r r' = 1 ∧ transMatrix plan r' r = 1 :=
  Iff.rfl

end TransitionGraph

/-- The transition graph of `unselectedEdgeCounterexamplePlan` is acyclic (a single edge `2 — 3`),
showing that acyclicity without the selected-route edge bound does not force a connected path on
selected routes. -/
theorem isAcyclic_unselectedEdgeCounterexamplePlan :
    (unselectedEdgeCounterexamplePlan.toSimpleGraph).IsAcyclic := by
  have hle : unselectedEdgeCounterexamplePlan.toSimpleGraph ≤ SimpleGraph.edge 2 3 := by
    intro r r' hadj
    rw [StageRoutePlan.toSimpleGraph_adj] at hadj
    rcases hadj with ⟨hne, h1, _⟩
    rw [transMatrix_unselectedEdgeCounterexamplePlan] at h1
    split_ifs at h1 with hc
    · rw [SimpleGraph.edge_adj]
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, hne⟩
    · norm_num at h1
  have hnr : ¬ (⊥ : SimpleGraph (Fin 5)).Reachable 2 3 := by
    rintro ⟨w⟩; cases w with | cons h _ => exact h
  have hedge : (SimpleGraph.edge (2 : Fin 5) 3).IsAcyclic := by
    simpa using (SimpleGraph.isAcyclic_bot (V := Fin 5)).sup_edge_of_not_reachable hnr
  exact hedge.anti hle

section ListHelpers

variable {R : Type*}

private def adjInSeq (seq : List R) (r r' : R) : Prop :=
  (r, r') ∈ seq.zip seq.tail ∨ (r', r) ∈ seq.zip seq.tail

private instance instDecidableAdjInSeq [DecidableEq R] (seq : List R) (r r' : R) :
    Decidable (adjInSeq seq r r') := by
  unfold adjInSeq; infer_instance

private lemma adjInSeq_symm (seq : List R) (r r' : R) :
    adjInSeq seq r r' ↔ adjInSeq seq r' r := by
  unfold adjInSeq; tauto

private lemma mem_and_ne_of_mem_zip_tail :
    ∀ {seq : List R} (_ : seq.Nodup) {r r' : R},
      (r, r') ∈ seq.zip seq.tail → r ≠ r' ∧ r ∈ seq ∧ r' ∈ seq
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: tl, hnodup, _, _, h => by
    rcases List.nodup_cons.mp hnodup with ⟨ha, hnodup'⟩
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htl
    · exact ⟨fun heq ↦ ha (heq ▸ List.mem_cons_self), List.mem_cons_self,
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨hne, hr, hr'⟩ := mem_and_ne_of_mem_zip_tail hnodup' htl
      exact ⟨hne, List.mem_cons_of_mem a hr, List.mem_cons_of_mem a hr'⟩

private lemma adjInSeq_mem_and_ne {seq : List R} (hnodup : seq.Nodup) {r r' : R}
    (hadj : adjInSeq seq r r') : r ≠ r' ∧ r ∈ seq ∧ r' ∈ seq := by
  rcases hadj with h | h
  · exact mem_and_ne_of_mem_zip_tail hnodup h
  · obtain ⟨hne, hr', hr⟩ := mem_and_ne_of_mem_zip_tail hnodup h
    exact ⟨hne.symm, hr, hr'⟩

private lemma adjInSeq_cons_cons (a b : R) (tl : List R) (r r' : R) :
    adjInSeq (a :: b :: tl) r r' ↔
      (r = a ∧ r' = b) ∨ (r = b ∧ r' = a) ∨ adjInSeq (b :: tl) r r' := by
  unfold adjInSeq
  simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
  tauto

private lemma isChain_map_subtype {P : R → Prop} {rel : R → R → Prop} :
    ∀ {l : List {x : R // P x}},
      l.IsChain (fun u v ↦ rel u.1 v.1) → (l.map Subtype.val).IsChain rel
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h => by
    rw [List.isChain_cons_cons] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, isChain_map_subtype h.2⟩

private lemma rel_of_mem_zip_tail {rel : R → R → Prop} :
    ∀ {seq : List R}, seq.IsChain rel → ∀ {r r' : R}, (r, r') ∈ seq.zip seq.tail → rel r r'
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: tl, hc, _, _, h => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htl
    · exact hc.1
    · exact rel_of_mem_zip_tail hc.2 htl

private lemma rel_of_adjInSeq_of_isChain {rel : R → R → Prop}
    (hsymm : ∀ x y, rel x y → rel y x) {seq : List R} (hc : seq.IsChain rel) {r r' : R}
    (hadj : adjInSeq seq r r') : rel r r' := by
  rcases hadj with h | h
  · exact rel_of_mem_zip_tail hc h
  · exact hsymm _ _ (rel_of_mem_zip_tail hc h)

private lemma isChain_of_mem_zip_tail {rel : R → R → Prop} :
    ∀ {l : List R}, (∀ a b, (a, b) ∈ l.zip l.tail → rel a b) → l.IsChain rel
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: tl, h => by
    rw [List.isChain_cons_cons]
    refine ⟨h a b (by simp), isChain_of_mem_zip_tail fun x y hxy ↦ h x y ?_⟩
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
    exact Or.inr hxy

end ListHelpers

section PlanOfSequenceDefs

variable {R E : Type*} [DecidableEq R]

/-- Canonical `StageRoutePlan` associated to starting route `r₀`, chosen sailing speed `e₀`, and
route visit sequence `seq`. -/
noncomputable def planOfRouteSequence (r₀ : R) (e₀ : E) (seq : List R) : StageRoutePlan R E where
  ySel r := if r ∈ seq then 1 else 0
  yInit r r' e :=
    if r = r₀ ∧ seq.head? = some r' then @ite ℝ (e = e₀) (Classical.propDecidable _) 1 0 else 0
  yTrans r r' e :=
    if r ≠ r' ∧ ((r, r') ∈ seq.zip seq.tail ∨ (r', r) ∈ seq.zip seq.tail) then
      @ite ℝ (e = e₀) (Classical.propDecidable _) 1 0
    else 0
  yTerm r := if seq.getLast? = some r then 1 else 0

lemma planOfRouteSequence_def (r₀ : R) (e₀ : E) (seq : List R) :
    planOfRouteSequence r₀ e₀ seq =
      { ySel := fun r ↦ if r ∈ seq then 1 else 0
        yInit := fun r r' e ↦
          if r = r₀ ∧ seq.head? = some r' then @ite ℝ (e = e₀) (Classical.propDecidable _) 1 0
          else 0
        yTrans := fun r r' e ↦
          if r ≠ r' ∧ ((r, r') ∈ seq.zip seq.tail ∨ (r', r) ∈ seq.zip seq.tail) then
            @ite ℝ (e = e₀) (Classical.propDecidable _) 1 0 else 0
        yTerm := fun r ↦ if seq.getLast? = some r then 1 else 0 } := by rfl

@[simp, grind =]
lemma ySel_planOfRouteSequence (r₀ : R) (e₀ : E) (seq : List R) (r : R) :
    (planOfRouteSequence r₀ e₀ seq).ySel r = if r ∈ seq then 1 else 0 := by rfl

/-- Terminal route formula for `planOfRouteSequence` on a nonempty sequence `seq`. -/
@[simp, grind =]
lemma yTerm_planOfRouteSequence (r₀ : R) (e₀ : E) {seq : List R} (hne : seq ≠ []) (r : R) :
    (planOfRouteSequence r₀ e₀ seq).yTerm r = if r = seq.getLast hne then 1 else 0 := by
  simp [planOfRouteSequence_def, List.getLast?_eq_some_getLast hne, eq_comm]

end PlanOfSequenceDefs

section PlanOfSequenceMatrices

variable {R E : Type*} [DecidableEq R] [Fintype E]

private lemma sum_classical_speed_ite (e₀ : E) :
    ∑ e : E, @ite ℝ (e = e₀) (Classical.propDecidable _) 1 0 = 1 := by
  classical
  have hcongr : ∑ e : E, @ite ℝ (e = e₀) (Classical.propDecidable _) 1 0 =
      ∑ e : E, if e = e₀ then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl
  rw [hcongr]
  simp

@[simp, grind =]
lemma initMatrix_planOfRouteSequence (r₀ : R) (e₀ : E) (seq : List R) (r r' : R) :
    initMatrix (planOfRouteSequence r₀ e₀ seq) r r' =
      if r = r₀ ∧ seq.head? = some r' then 1 else 0 := by
  rw [initMatrix_def, planOfRouteSequence_def]; dsimp only
  by_cases hc : r = r₀ ∧ seq.head? = some r'
  · simp only [hc]; exact sum_classical_speed_ite e₀
  · simp only [hc, ↓reduceIte, Finset.sum_const_zero]

@[simp, grind =]
lemma transMatrix_planOfRouteSequence (r₀ : R) (e₀ : E) (seq : List R) (r r' : R) :
    transMatrix (planOfRouteSequence r₀ e₀ seq) r r' =
      if r ≠ r' ∧ ((r, r') ∈ seq.zip seq.tail ∨ (r', r) ∈ seq.zip seq.tail) then 1 else 0 := by
  rw [transMatrix_def, planOfRouteSequence_def]; dsimp only
  by_cases hc : r ≠ r' ∧ ((r, r') ∈ seq.zip seq.tail ∨ (r', r) ∈ seq.zip seq.tail)
  · simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact sum_classical_speed_ite e₀
  · simp only [hc, ↓reduceIte, Finset.sum_const_zero]

private lemma transMatrix_planOfRouteSequence_eq_ite_adjInSeq (r₀ : R) (e₀ : E) {seq : List R}
    (hnodup : seq.Nodup) (r r' : R) :
    transMatrix (planOfRouteSequence r₀ e₀ seq) r r' = if adjInSeq seq r r' then 1 else 0 := by
  rw [transMatrix_planOfRouteSequence]
  by_cases hadj : adjInSeq seq r r'
  · have hne := (adjInSeq_mem_and_ne hnodup hadj).1
    have hraw : (r, r') ∈ seq.zip seq.tail ∨ (r', r) ∈ seq.zip seq.tail := hadj
    simp only [hadj, hraw, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  · have hraw : ¬ ((r, r') ∈ seq.zip seq.tail ∨ (r', r) ∈ seq.zip seq.tail) := hadj
    simp only [hadj, hraw, and_false, ↓reduceIte]

private lemma isAcyclic_planOfRouteSequence (r₀ : R) (e₀ : E) :
    ∀ {seq : List R} (_ : seq.Nodup), ((planOfRouteSequence r₀ e₀ seq).toSimpleGraph).IsAcyclic
  | [], _ => SimpleGraph.isAcyclic_bot.anti fun _ _ hadj ↦ by simp at hadj
  | [_], _ => SimpleGraph.isAcyclic_bot.anti fun _ _ hadj ↦ by simp at hadj
  | a :: b :: tl, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨ha, hnodup'⟩
    have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
    let G' := (planOfRouteSequence r₀ e₀ (b :: tl)).toSimpleGraph
    have hG' : G'.IsAcyclic := isAcyclic_planOfRouteSequence r₀ e₀ hnodup'
    have hnr : ¬ G'.Reachable a b := by
      rintro ⟨w⟩
      cases w with
      | nil => exact hab rfl
      | @cons _ v _ hadj _ =>
        rw [StageRoutePlan.toSimpleGraph_adj, transMatrix_planOfRouteSequence] at hadj
        rcases hadj with ⟨_, h1, _⟩
        split_ifs at h1 with hc
        · exact ha (adjInSeq_mem_and_ne hnodup' hc.2).2.1
        · norm_num at h1
    refine (hG'.sup_edge_of_not_reachable hnr).anti fun r r' hadj ↦ ?_
    rw [StageRoutePlan.toSimpleGraph_adj, transMatrix_planOfRouteSequence] at hadj
    rcases hadj with ⟨hne, h1, _⟩
    split_ifs at h1 with hc
    · have hadjSeq : adjInSeq (a :: b :: tl) r r' := hc.2
      rw [adjInSeq_cons_cons] at hadjSeq
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      rcases hadjSeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | htl
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne⟩
      · left
        have hsymm : adjInSeq (b :: tl) r' r := (adjInSeq_symm (b :: tl) r r').mp htl
        unfold G'
        rw [StageRoutePlan.toSimpleGraph_adj, transMatrix_planOfRouteSequence,
          transMatrix_planOfRouteSequence]
        unfold adjInSeq at htl hsymm
        have hpos1 : r ≠ r' ∧ ((r, r') ∈ (b :: tl).zip (b :: tl).tail ∨
            (r', r) ∈ (b :: tl).zip (b :: tl).tail) := ⟨hne, htl⟩
        have hpos2 : r' ≠ r ∧ ((r', r) ∈ (b :: tl).zip (b :: tl).tail ∨
            (r, r') ∈ (b :: tl).zip (b :: tl).tail) := ⟨hne.symm, hsymm⟩
        simp only [hpos1, hpos2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    · norm_num at h1

end PlanOfSequenceMatrices

section SequentialBijection

variable {R E : Type*} [Fintype R] [DecidableEq R] [Fintype E]

/-- Under `IsStageTwoRouteFlow`, adjacency in `plan.toSimpleGraph` reduces to
`r ≠ r' ∧ transMatrix plan r r' = 1`. -/
lemma IsStageTwoRouteFlow.toSimpleGraph_adj {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) :
    (plan.toSimpleGraph).Adj r r' ↔ r ≠ r' ∧ transMatrix plan r r' = 1 := by
  rw [StageRoutePlan.toSimpleGraph_adj, h.transMatrix_symm r' r, and_self]

/-- Under `IsStageTwoRouteFlow`, adjacency in `plan.toSimpleGraph` is equivalent to
`transMatrix plan r r' = 1`. -/
lemma IsStageTwoRouteFlow.toSimpleGraph_adj_iff_transMatrix_eq_one
    {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) :
    (plan.toSimpleGraph).Adj r r' ↔ transMatrix plan r r' = 1 := by
  rw [h.toSimpleGraph_adj]
  refine ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨fun heq ↦ ?_, h1⟩⟩
  subst heq; have h0 := h.transMatrix_self r; linarith

/-- Sharp repaired single-stage sequential route-transition feasibility predicate: a stage route
flow whose intra-stage transitions occur only on selected routes and whose induced transition graph
is acyclic. -/
def IsAcyclicSequentialPlan (y0 : R → ℝ) (plan : StageRoutePlan R E) : Prop :=
  IsStageRouteFlow y0 plan ∧ (∀ r r', transMatrix plan r r' ≤ plan.ySel r) ∧
  (plan.toSimpleGraph).IsAcyclic

lemma isAcyclicSequentialPlan_def (y0 : R → ℝ) (plan : StageRoutePlan R E) :
    IsAcyclicSequentialPlan y0 plan = (IsStageRouteFlow y0 plan ∧
      (∀ r r', transMatrix plan r r' ≤ plan.ySel r) ∧ (plan.toSimpleGraph).IsAcyclic) := by
  rfl

@[simp, grind =]
lemma isAcyclicSequentialPlan_iff (y0 : R → ℝ) (plan : StageRoutePlan R E) :
    IsAcyclicSequentialPlan y0 plan ↔ IsStageRouteFlow y0 plan ∧
      (∀ r r', transMatrix plan r r' ≤ plan.ySel r) ∧ (plan.toSimpleGraph).IsAcyclic := by
  exact Iff.rfl

private lemma sum_adjInSeq_row {seq : List R} (hnodup : seq.Nodup) (r' : R) :
    (∑ r'' : R, if adjInSeq seq r' r'' then (1 : ℝ) else 0) =
      match seq with
      | [] => 0
      | [_] => 0
      | a :: b :: tl =>
        (if r' = a then 1 else 0) + (if r' = b then 1 else 0) +
          ∑ r'' : R, if adjInSeq (b :: tl) r' r'' then 1 else 0 := by
  match seq with
  | [] => simp [adjInSeq]
  | [_] => simp [adjInSeq]
  | a :: b :: tl =>
    rcases List.nodup_cons.mp hnodup with ⟨ha, hnodup'⟩
    have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
    have hsplit : ∀ r'' : R,
        (if adjInSeq (a :: b :: tl) r' r'' then (1 : ℝ) else 0) =
          (if r' = a ∧ r'' = b then 1 else 0) + (if r' = b ∧ r'' = a then 1 else 0) +
          (if adjInSeq (b :: tl) r' r'' then 1 else 0) := by
      intro r''
      by_cases h1 : r' = a ∧ r'' = b
      · rcases h1 with ⟨rfl, rfl⟩
        have h0 : adjInSeq (r' :: r'' :: tl) r' r'' :=
          (adjInSeq_cons_cons _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
        have h2 : ¬ (r' = r'' ∧ r'' = r') := fun h ↦ hab h.1
        have h3 : ¬ adjInSeq (r'' :: tl) r' r'' :=
          fun h ↦ ha (adjInSeq_mem_and_ne hnodup' h).2.1
        simp only [h0, h2, h3, and_self, ↓reduceIte, add_zero]
      · by_cases h2 : r' = b ∧ r'' = a
        · rcases h2 with ⟨rfl, rfl⟩
          have h0 : adjInSeq (r'' :: r' :: tl) r' r'' :=
            (adjInSeq_cons_cons _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have h3 : ¬ adjInSeq (r' :: tl) r' r'' :=
            fun h ↦ ha (adjInSeq_mem_and_ne hnodup' h).2.2
          simp only [h0, h1, h3, and_self, ↓reduceIte, zero_add, add_zero]
        · have h03 : adjInSeq (a :: b :: tl) r' r'' ↔ adjInSeq (b :: tl) r' r'' := by
            rw [adjInSeq_cons_cons]; simp [h1, h2]
          by_cases h3 : adjInSeq (b :: tl) r' r''
          · have h0 := h03.mpr h3
            simp only [h0, h1, h2, h3, ↓reduceIte, zero_add]
          · have h0 : ¬ adjInSeq (a :: b :: tl) r' r'' := mt h03.mp h3
            simp only [h0, h1, h2, h3, ↓reduceIte, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : (∑ r'' : R, if r' = a ∧ r'' = b then (1 : ℝ) else 0) = if r' = a then 1 else 0 := by
      by_cases hr' : r' = a <;> simp [hr']
    have hs2 : (∑ r'' : R, if r' = b ∧ r'' = a then (1 : ℝ) else 0) = if r' = b then 1 else 0 := by
      by_cases hr' : r' = b <;> simp [hr']
    rw [hs1, hs2]

private lemma head_ite_add_sum_adjInSeq :
    ∀ {seq : List R} (hne : seq ≠ []) (_ : seq.Nodup) (r' : R),
      (if r' = seq.head hne then (1 : ℝ) else 0) +
        (∑ r'' : R, if adjInSeq seq r' r'' then 1 else 0) =
        if r' = seq.getLast hne then 1 else if r' ∈ seq then 2 else 0
  | [], hne, _, _ => absurd rfl hne
  | [a], _, hnodup, r' => by
    rw [sum_adjInSeq_row hnodup]
    simp only [List.head_cons, List.getLast_singleton, List.mem_singleton, add_zero]
    by_cases hr' : r' = a <;> simp [hr']
  | a :: b :: tl, hne, hnodup, r' => by
    rcases List.nodup_cons.mp hnodup with ⟨ha, hnodup'⟩
    have hne' : b :: tl ≠ [] := List.cons_ne_nil b tl
    have hih : (if r' = b then (1 : ℝ) else 0) +
        (∑ r'' : R, if adjInSeq (b :: tl) r' r'' then 1 else 0) =
        if r' = (b :: tl).getLast hne' then 1 else if r' ∈ b :: tl then 2 else 0 :=
      head_ite_add_sum_adjInSeq hne' hnodup' r'
    change (if r' = a then (1 : ℝ) else 0) +
        (∑ r'' : R, if adjInSeq (a :: b :: tl) r' r'' then 1 else 0) =
        if r' = (a :: b :: tl).getLast hne then 1 else if r' ∈ a :: b :: tl then 2 else 0
    rw [sum_adjInSeq_row hnodup, List.getLast_cons hne']
    dsimp only
    have halast : a ≠ (b :: tl).getLast hne' := fun h ↦ ha (h ▸ List.getLast_mem hne')
    by_cases hra : r' = a
    · subst hra
      have hzero : (∑ r'' : R, if adjInSeq (b :: tl) r' r'' then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r'' _ ↦ ?_
        split_ifs with hadj
        · exact absurd (adjInSeq_mem_and_ne hnodup' hadj).2.1 ha
        · rfl
      have hab : r' ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
      simp [halast, hab, hzero]; norm_num
    · have h_rearranged :
          (if r' = a then (1 : ℝ) else 0) +
            ((if r' = a then 1 else 0) + (if r' = b then 1 else 0) +
              ∑ r'' : R, if adjInSeq (b :: tl) r' r'' then 1 else 0) =
          (if r' = b then 1 else 0) + ∑ r'' : R, if adjInSeq (b :: tl) r' r'' then 1 else 0 := by
        simp [hra]
      rw [h_rearranged, hih]
      simp [List.mem_cons, hra]

private lemma sum_erase_transMatrix_planOfRouteSequence (r₀ : R) (e₀ : E) {seq : List R}
    (hnodup : seq.Nodup) (r' : R) :
    ∑ r'' ∈ Finset.univ.erase r', transMatrix (planOfRouteSequence r₀ e₀ seq) r' r'' =
      ∑ r'' : R, if adjInSeq seq r' r'' then 1 else 0 := by
  have hdiag : transMatrix (planOfRouteSequence r₀ e₀ seq) r' r' = 0 := by
    simp [transMatrix_planOfRouteSequence]
  have hadd := Finset.add_sum_erase Finset.univ
    (transMatrix (planOfRouteSequence r₀ e₀ seq) r') (Finset.mem_univ r')
  rw [hdiag, zero_add] at hadd; rw [hadd]
  refine Finset.sum_congr rfl fun r'' _ ↦ ?_
  rw [transMatrix_planOfRouteSequence]
  by_cases hadj : adjInSeq seq r' r''
  · have hne' := (adjInSeq_mem_and_ne hnodup hadj).1
    have hraw : (r', r'') ∈ seq.zip seq.tail ∨ (r'', r') ∈ seq.zip seq.tail := hadj
    simp only [hadj, hraw, hne', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  · have hraw : ¬ ((r', r'') ∈ seq.zip seq.tail ∨ (r'', r') ∈ seq.zip seq.tail) := hadj
    simp only [hadj, hraw, and_false, ↓reduceIte]

/-- Closed-form incident `routeDegree` of `planOfRouteSequence` for any nonempty duplicate-free
sequence `seq`: `1` at `seq.getLast hne`, `2` at all earlier visited routes, and `0` off `seq`. -/
theorem routeDegree_planOfRouteSequence (r₀ : R) (e₀ : E) {seq : List R}
    (hne : seq ≠ []) (hnodup : seq.Nodup) (r' : R) :
    routeDegree (planOfRouteSequence r₀ e₀ seq) r' =
      if r' = seq.getLast hne then 1 else if r' ∈ seq then 2 else 0 := by
  have hinit : ∑ r : R, initMatrix (planOfRouteSequence r₀ e₀ seq) r r' =
      if r' = seq.head hne then 1 else 0 := by
    simp_rw [initMatrix_planOfRouteSequence, List.head?_eq_some_head hne]
    rw [Finset.sum_eq_single r₀]
    · by_cases hr' : seq.head hne = r' <;> simp [hr', eq_comm]
    · intro r _ hne_r; simp [hne_r]
    · exact fun hmem ↦ absurd (Finset.mem_univ r₀) hmem
  rw [routeDegree_def, hinit, sum_erase_transMatrix_planOfRouteSequence r₀ e₀ hnodup r',
    head_ite_add_sum_adjInSeq hne hnodup r']

private lemma sum_all_adjInSeq :
    ∀ {seq : List R} (_ : seq ≠ []) (_ : seq.Nodup),
      (∑ r' : R, ∑ r'' : R, if adjInSeq seq r' r'' then (1 : ℝ) else 0) =
        2 * ((seq.length : ℝ) - 1)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [adjInSeq]
  | a :: b :: tl, _, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨_, hnodup'⟩
    have hne' : b :: tl ≠ [] := List.cons_ne_nil b tl
    simp_rw [sum_adjInSeq_row hnodup, Finset.sum_add_distrib]
    rw [sum_all_adjInSeq hne' hnodup']
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Forward construction theorem: for any initial route `r₀`, speed `e₀`, and nonempty
duplicate-free sequence `seq`, `planOfRouteSequence r₀ e₀ seq` satisfies `IsAcyclicSequentialPlan`
with initial route indicator `fun r ↦ if r = r₀ then 1 else 0`. -/
theorem isAcyclicSequentialPlan_planOfRouteSequence (r₀ : R) (e₀ : E) {seq : List R}
    (hne : seq ≠ []) (hnodup : seq.Nodup) :
    IsAcyclicSequentialPlan (fun r ↦ if r = r₀ then 1 else 0)
      (planOfRouteSequence r₀ e₀ seq) := by
  rw [isAcyclicSequentialPlan_iff, isStageRouteFlow_def, isStageTwoRouteFlow_def]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r; simp only [ySel_planOfRouteSequence]; split_ifs <;> simp
  · intro r r' e; simp only [planOfRouteSequence_def]; split_ifs <;> simp
  · intro r r' e; simp only [planOfRouteSequence_def]; split_ifs <;> simp
  · intro r e; simp [planOfRouteSequence_def]
  · intro r
    simp_rw [← initMatrix_def, initMatrix_planOfRouteSequence, List.head?_eq_some_head hne]
    by_cases hr : r = r₀ <;> simp [hr]
  · intro r'
    simp_rw [← initMatrix_def, initMatrix_planOfRouteSequence, List.head?_eq_some_head hne]
    by_cases hr' : seq.head hne = r'
    · subst hr'; simp [List.head_mem hne]
    · simp [hr']; split_ifs <;> norm_num
  · intro r r' _
    rw [transMatrix_planOfRouteSequence, ySel_planOfRouteSequence, ySel_planOfRouteSequence]
    split_ifs with hc hsr hsr' <;> first
      | (norm_num; done)
      | exact absurd (adjInSeq_mem_and_ne hnodup hc.2).2.2 hsr'
  · intro r r' _ e
    dsimp only [planOfRouteSequence]
    split_ifs <;> first | rfl | tauto
  · have hinit_sum :
        ∑ r : R, ∑ r' : R, initMatrix (planOfRouteSequence r₀ e₀ seq) r r' = 1 := by
      simp_rw [initMatrix_planOfRouteSequence, List.head?_eq_some_head hne]
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hne_r; simp [hne_r]
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    have htrans_sum :
        ∑ r' : R, ∑ r'' ∈ Finset.univ.erase r',
          transMatrix (planOfRouteSequence r₀ e₀ seq) r' r'' =
          2 * ((seq.length : ℝ) - 1) := by
      simp_rw [sum_erase_transMatrix_planOfRouteSequence r₀ e₀ hnodup]
      exact sum_all_adjInSeq hne hnodup
    have hsel_sum :
        ∑ r : R, (planOfRouteSequence r₀ e₀ seq).ySel r = (seq.length : ℝ) := by
      simp_rw [ySel_planOfRouteSequence, ← Finset.sum_filter]
      have hset : Finset.filter (fun r : R ↦ r ∈ seq) Finset.univ = seq.toFinset := by ext r; simp
      rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, List.toFinset_card_of_nodup hnodup]
    rw [hinit_sum, htrans_sum, hsel_sum]; ring
  · intro r; rw [yTerm_planOfRouteSequence r₀ e₀ hne]; split_ifs <;> simp
  · intro r'
    rw [yTerm_planOfRouteSequence r₀ e₀ hne, routeDegree_planOfRouteSequence r₀ e₀ hne hnodup]
    split_ifs <;> norm_num
  · intro r'
    rw [yTerm_planOfRouteSequence r₀ e₀ hne, routeDegree_planOfRouteSequence r₀ e₀ hne hnodup]
    split_ifs <;> norm_num
  · simp [yTerm_planOfRouteSequence r₀ e₀ hne]
  · intro r r'
    rw [transMatrix_planOfRouteSequence, ySel_planOfRouteSequence]
    split_ifs with hc hmem <;> norm_num
    exact absurd (adjInSeq_mem_and_ne hnodup hc.2).2.1 hmem
  · exact isAcyclic_planOfRouteSequence r₀ e₀ hnodup

/-- The five-route stage-one plan `table2StageOnePlan` coincides with
`planOfRouteSequence 2 () [0, 3, 4]`. -/
theorem table2StageOnePlan_eq_planOfRouteSequence :
    table2StageOnePlan = planOfRouteSequence (2 : Fin 5) () [0, 3, 4] := by
  ext r r' e
  · fin_cases r <;> simp [planOfRouteSequence_def]
  · cases e; fin_cases r <;> fin_cases r' <;> simp [planOfRouteSequence_def]
  · cases e; fin_cases r <;> fin_cases r' <;> simp [planOfRouteSequence_def]
  · fin_cases r <;> simp [planOfRouteSequence_def]

/-- The five-route stage-two plan `table3StageTwoPlan` coincides with
`planOfRouteSequence 4 () [3, 1, 2]`. -/
theorem table3StageTwoPlan_eq_planOfRouteSequence :
    table3StageTwoPlan = planOfRouteSequence (4 : Fin 5) () [3, 1, 2] := by
  ext r r' e
  · fin_cases r <;> simp [planOfRouteSequence_def]
  · cases e; fin_cases r <;> fin_cases r' <;> simp [planOfRouteSequence_def]
  · cases e; fin_cases r <;> fin_cases r' <;> simp [planOfRouteSequence_def]
  · fin_cases r <;> simp [planOfRouteSequence_def]

/-- Witness that the concrete five-route stage-one plan `table2StageOnePlan` satisfies
`IsAcyclicSequentialPlan` from `table2InitRoute`. -/
theorem isAcyclicSequentialPlan_table2StageOnePlan :
    IsAcyclicSequentialPlan table2InitRoute table2StageOnePlan := by
  have hseq : IsAcyclicSequentialPlan (fun r : Fin 5 ↦ if r = 2 then 1 else 0)
      (planOfRouteSequence (2 : Fin 5) () [0, 3, 4]) :=
    isAcyclicSequentialPlan_planOfRouteSequence (2 : Fin 5) () (by decide) (by decide)
  have hinit : table2InitRoute = fun r ↦ if r = 2 then 1 else 0 := funext table2InitRoute_def
  rw [hinit, table2StageOnePlan_eq_planOfRouteSequence]
  exact hseq

/-- Witness that the concrete five-route stage-two plan `table3StageTwoPlan` satisfies
`IsAcyclicSequentialPlan` from the stage-one terminal route `table2StageOnePlan.yTerm`. -/
theorem isAcyclicSequentialPlan_table3StageTwoPlan :
    IsAcyclicSequentialPlan table2StageOnePlan.yTerm table3StageTwoPlan := by
  have hseq : IsAcyclicSequentialPlan (fun r : Fin 5 ↦ if r = 4 then 1 else 0)
      (planOfRouteSequence (4 : Fin 5) () [3, 1, 2]) :=
    isAcyclicSequentialPlan_planOfRouteSequence (4 : Fin 5) () (by decide) (by decide)
  have hinit : table2StageOnePlan.yTerm = fun r ↦ if r = 4 then 1 else 0 :=
    funext yTerm_table2StageOnePlan
  rw [hinit, table3StageTwoPlan_eq_planOfRouteSequence]
  exact hseq

private lemma isTree_induce_selected_of_isAcyclicSequentialPlan
    {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (hy0_sum : ∑ r : R, y0 r = 1) (hplan : IsAcyclicSequentialPlan y0 plan)
    (hne_sel : (Finset.filter (fun r ↦ plan.ySel r = 1) Finset.univ).Nonempty) :
    ((plan.toSimpleGraph).induce
      ((Finset.filter (fun r ↦ plan.ySel r = 1) Finset.univ : Finset R) : Set R)).IsTree := by
  classical
  rcases hplan with ⟨hflow, hsel_edge, hacyc⟩
  have htwo : IsStageTwoRouteFlow y0 plan := hflow.toIsStageTwoRouteFlow
  have htwo' := (isStageTwoRouteFlow_def y0 plan).mp htwo
  let G := plan.toSimpleGraph
  let S : Finset R := Finset.filter (fun r ↦ plan.ySel r = 1) Finset.univ
  let H : SimpleGraph S := G.induce (S : Set R)
  have hmemS : ∀ r, r ∈ S ↔ plan.ySel r = 1 := fun r ↦ by simp [S]
  have htrans_ite : ∀ r r', transMatrix plan r r' = if G.Adj r r' then 1 else 0 := by
    intro r r'
    rcases (Optimization.isBinary_iff _).mp (htwo.isBinary_transMatrix r r') with h0 | h1
    · have hnadj : ¬ G.Adj r r' := by
        rw [htwo.toSimpleGraph_adj_iff_transMatrix_eq_one]; linarith
      simp only [h0, hnadj, ↓reduceIte]
    · have hadj : G.Adj r r' := (htwo.toSimpleGraph_adj_iff_transMatrix_eq_one r r').mpr h1
      simp only [h1, hadj, ↓reduceIte]
  have htrans_row_deg : ∀ r', ∑ r'' : R, transMatrix plan r' r'' = (G.degree r' : ℝ) := by
    intro r'
    simp_rw [htrans_ite r']
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset : Finset.filter (G.Adj r') Finset.univ = G.neighborFinset r' := by
      ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hset, SimpleGraph.card_neighborFinset_eq_degree]
  have hadj_sel : ∀ {u v : R}, G.Adj u v → plan.ySel u = 1 ∧ plan.ySel v = 1 := by
    intro u v hadj
    have h1 := (htwo.toSimpleGraph_adj_iff_transMatrix_eq_one u v).mp hadj
    have h2 := (htwo.toSimpleGraph_adj_iff_transMatrix_eq_one v u).mp hadj.symm
    exact ⟨le_antisymm (htwo'.1 u).le_one (h1 ▸ hsel_edge u v),
      le_antisymm (htwo'.1 v).le_one (h2 ▸ hsel_edge v u)⟩
  have hySel_sum : ∑ r : R, plan.ySel r = (S.card : ℝ) := by
    have hySel_ite : ∀ r, plan.ySel r = if plan.ySel r = 1 then 1 else 0 := fun r ↦ by
      rcases (Optimization.isBinary_iff _).mp (htwo'.1 r) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Finset.sum_congr rfl fun r _ ↦ hySel_ite r, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hH_deg : ∀ u : S, H.degree u = G.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ ↦ v.1) (fun _ hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [SimpleGraph.mem_neighborFinset] at hv ⊢; exact hv
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwS : w ∈ S := (hmemS w).mpr (hadj_sel hw).2
      exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset H u ⟨w, hwS⟩).mpr hw, rfl⟩
  have hG_deg_off : ∀ r ∉ S, G.degree r = 0 := by
    intro r hrS
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    exact fun w hw ↦ hrS ((hmemS r).mpr (hadj_sel ((SimpleGraph.mem_neighborFinset G r w).mp hw)).1)
  have hdeg_sum_G : (∑ r : R, (G.degree r : ℝ)) = 2 * ((S.card : ℝ) - 1) := by
    have htr := sum_transMatrix_eq_of_isStageRouteFlow hflow hy0_sum
    simp_rw [htrans_row_deg] at htr
    rwa [hySel_sum] at htr
  have hH_edges : H.edgeSet.ncard + 1 = Nat.card S := by
    have hsumR : ∑ r : R, G.degree r = ∑ r ∈ S, G.degree r :=
      (Finset.sum_subset (Finset.subset_univ S) fun r _ hrS ↦ hG_deg_off r hrS).symm
    have hsumH : ∑ u : S, H.degree u = ∑ r ∈ S, G.degree r := by
      simp_rw [hH_deg]; exact Finset.sum_coe_sort S (fun r ↦ G.degree r)
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hne_sel
    have hcast : ((∑ u : S, H.degree u : ℕ) : ℝ) = ((2 * (S.card - 1) : ℕ) : ℝ) := by
      rw [hsumH, ← hsumR, Nat.cast_sum, hdeg_sum_G, Nat.cast_mul, Nat.cast_two,
        Nat.cast_sub hcard_pos, Nat.cast_one]
    have hdeg_sum_S : ∑ u : S, H.degree u = 2 * (S.card - 1) := Nat.cast_injective hcast
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hedge_eq : H.edgeFinset.card = S.card - 1 := by omega
    rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_coe, hedge_eq]
    omega
  exact (SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card).mpr
    ⟨hacyc.induce (S : Set R), hH_edges⟩

/-- Reverse uniqueness and exact path extraction: for any binary initial route indicator `y0` with
`∑ r, y0 r = 1` (`y0 r₀ = 1`) and any `plan` satisfying `IsAcyclicSequentialPlan y0 plan`, there
exists a unique nonempty duplicate-free route sequence `seq` starting from the initial transfer out
of `r₀`, visiting precisely the selected routes along `plan.toSimpleGraph`, and ending at the
unique terminal route of `plan`. -/
theorem existsUnique_routeSequence_of_isAcyclicSequentialPlan
    {y0 : R → ℝ} {plan : StageRoutePlan R E} {r₀ : R}
    (hy0_bin : ∀ r, Optimization.IsBinary (y0 r)) (hy0_sum : ∑ r : R, y0 r = 1) (hr₀ : y0 r₀ = 1)
    (hplan : IsAcyclicSequentialPlan y0 plan) :
    ∃! seq : List R, ∃ hne : seq ≠ [],
      seq.Nodup ∧
      initMatrix plan r₀ (seq.head hne) = 1 ∧
      (∀ r, plan.ySel r = 1 ↔ r ∈ seq) ∧
      seq.IsChain (plan.toSimpleGraph).Adj ∧
      (∀ r, plan.yTerm r = if r = seq.getLast hne then 1 else 0) := by
  classical
  have hflow : IsStageRouteFlow y0 plan := hplan.1
  have hsel_edge := hplan.2.1
  have hacyc := hplan.2.2
  have htwo : IsStageTwoRouteFlow y0 plan := hflow.toIsStageTwoRouteFlow
  have hflow' := (isStageRouteFlow_def y0 plan).mp hflow
  have htwo' := (isStageTwoRouteFlow_def y0 plan).mp htwo
  have hy0_ite : ∀ r, y0 r = if r = r₀ then 1 else 0 :=
    eq_ite_of_isBinary_sum_eq_one hy0_bin hy0_sum hr₀
  have hr₀_row : ∑ r' : R, initMatrix plan r₀ r' = 1 := by
    simp_rw [initMatrix_def]
    exact (htwo'.2.2.2.2.1 r₀).trans hr₀
  have hinit_bin : ∀ r', Optimization.IsBinary (initMatrix plan r₀ r') := fun r' ↦ by
    rw [initMatrix_def]
    refine isBinary_sum_of_le_one (htwo'.2.1 r₀ r') ?_
    rw [← initMatrix_def]
    have hle := Finset.single_le_sum (fun x _ ↦ htwo.initMatrix_nonneg r₀ x) (Finset.mem_univ r')
    linarith
  obtain ⟨r₁, hr₁, _⟩ := existsUnique_initRoute_of_binary_sum_eq_one hinit_bin hr₀_row
  have hinit_r₀_ite : ∀ r', initMatrix plan r₀ r' = if r' = r₁ then 1 else 0 :=
    eq_ite_of_isBinary_sum_eq_one hinit_bin hr₀_row hr₁
  have hinit_col : ∀ r', ∑ r : R, initMatrix plan r r' = if r' = r₁ then 1 else 0 := fun r' ↦ by
    rw [Finset.sum_eq_single r₀]
    · exact hinit_r₀_ite r'
    · intro r _ hne
      have hrow_eq : ∑ x : R, initMatrix plan r x = y0 r := by
        simp_rw [initMatrix_def]
        exact htwo'.2.2.2.2.1 r
      have hrow : ∑ x : R, initMatrix plan r x = 0 := by rw [hrow_eq, hy0_ite r]; simp [hne]
      have hle := Finset.single_le_sum (fun x _ ↦ htwo.initMatrix_nonneg r x) (Finset.mem_univ r')
      have hnn := htwo.initMatrix_nonneg r r'
      linarith
    · exact fun hmem ↦ absurd (Finset.mem_univ r₀) hmem
  have hr₁_sel : plan.ySel r₁ = 1 := by
    have hle : ∑ r : R, initMatrix plan r r₁ ≤ plan.ySel r₁ := by
      simp_rw [initMatrix_def]
      exact htwo'.2.2.2.2.2.1 r₁
    rw [hinit_col r₁] at hle; simp only [↓reduceIte] at hle
    exact le_antisymm (htwo'.1 r₁).le_one hle
  obtain ⟨rTerm, hrTerm, _⟩ := existsUnique_initRoute_of_binary_sum_eq_one hflow'.2.1 hflow'.2.2.2.2
  have hyTerm_ite : ∀ r, plan.yTerm r = if r = rTerm then 1 else 0 :=
    eq_ite_of_isBinary_sum_eq_one hflow'.2.1 hflow'.2.2.2.2 hrTerm
  let G := plan.toSimpleGraph
  have htrans_ite : ∀ r r', transMatrix plan r r' = if G.Adj r r' then 1 else 0 := fun r r' ↦ by
    rcases (Optimization.isBinary_iff _).mp (htwo.isBinary_transMatrix r r') with h0 | h1
    · have hnadj : ¬ G.Adj r r' := by
        rw [htwo.toSimpleGraph_adj_iff_transMatrix_eq_one]; linarith
      simp only [h0, hnadj, ↓reduceIte]
    · have hadj : G.Adj r r' := (htwo.toSimpleGraph_adj_iff_transMatrix_eq_one r r').mpr h1
      simp only [h1, hadj, ↓reduceIte]
  have hrouteDeg : ∀ r', routeDegree plan r' =
      (if r' = r₁ then 1 else 0) + ∑ w : R, if G.Adj r' w then 1 else 0 := fun r' ↦ by
    rw [routeDegree_def, hinit_col r', htwo.sum_erase_transMatrix_eq r']
    simp_rw [htrans_ite r']
  have hrTerm_deg1 : routeDegree plan rTerm = 1 := hflow.routeDegree_eq_one_of_yTerm_eq_one hrTerm
  have hrTerm_sel : plan.ySel rTerm = 1 := by
    by_cases heq : rTerm = r₁
    · exact heq ▸ hr₁_sel
    · have hrd := hrouteDeg rTerm
      simp only [heq, ↓reduceIte, zero_add] at hrd
      have hex : ∃ w : R, G.Adj rTerm w := by
        by_contra hall; push Not at hall
        simp only [hall, ↓reduceIte, Finset.sum_const_zero] at hrd
        linarith
      rcases hex with ⟨w, hw⟩
      have h1 := (htwo.toSimpleGraph_adj_iff_transMatrix_eq_one rTerm w).mp hw
      exact le_antisymm (htwo'.1 rTerm).le_one (h1 ▸ hsel_edge rTerm w)
  let S : Finset R := Finset.filter (fun r ↦ plan.ySel r = 1) Finset.univ
  have hmemS : ∀ r, r ∈ S ↔ plan.ySel r = 1 := fun r ↦ by simp [S]
  have hr₁S : r₁ ∈ S := (hmemS r₁).mpr hr₁_sel
  have hrTermS : rTerm ∈ S := (hmemS rTerm).mpr hrTerm_sel
  let H : SimpleGraph S := G.induce (S : Set R)
  have hH_tree : H.IsTree :=
    isTree_induce_selected_of_isAcyclicSequentialPlan hy0_sum hplan ⟨r₁, hr₁S⟩
  let r₁' : S := ⟨r₁, hr₁S⟩
  let rTerm' : S := ⟨rTerm, hrTermS⟩
  obtain ⟨p, hp, _⟩ := hH_tree.existsUnique_path r₁' rTerm'
  let seq : List R := p.support.map Subtype.val
  have hseq_ne : seq ≠ [] := fun hnil ↦ p.support_ne_nil (List.map_eq_nil_iff.mp hnil)
  have hseq_nodup : seq.Nodup := hp.support_nodup.map Subtype.val_injective
  have hseq_head : seq.head hseq_ne = r₁ := by
    change (p.support.map Subtype.val).head hseq_ne = r₁'.1; rw [List.head_map, p.head_support]
  have hseq_last : seq.getLast hseq_ne = rTerm := by
    change (p.support.map Subtype.val).getLast hseq_ne = rTerm'.1
    rw [List.getLast_map, p.getLast_support]
  have hseq_chain : seq.IsChain G.Adj := isChain_map_subtype p.isChain_adj_support
  have hp_closed : ∀ x ∈ p.support, ∀ y : S, H.Adj x y → y ∈ p.support := by
    intro x hx y hadj
    by_contra hy_not
    have hy_not_seq : y.1 ∉ seq := fun hy_seq ↦ by
      rcases List.mem_map.mp hy_seq with ⟨z, hz, hzy⟩; exact hy_not (Subtype.ext hzy ▸ hz)
    have hx_seq : x.1 ∈ seq := List.mem_map.mpr ⟨x, hx, rfl⟩
    have hnadj_seq : ¬ adjInSeq seq x.1 y.1 :=
      fun h ↦ hy_not_seq (adjInSeq_mem_and_ne hseq_nodup h).2.2
    have hlt_sum :
        (∑ w : R, if adjInSeq seq x.1 w then (1 : ℝ) else 0) <
          ∑ w : R, if G.Adj x.1 w then (1 : ℝ) else 0 := by
      refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨y.1, Finset.mem_univ y.1, ?_⟩
      · split_ifs with hs hg <;> norm_num
        exact absurd (rel_of_adjInSeq_of_isChain (fun _ _ h ↦ h.symm) hseq_chain hs) hg
      · have hg : G.Adj x.1 y.1 := hadj
        simp only [hnadj_seq, hg, ↓reduceIte]; norm_num
    have hlhs := head_ite_add_sum_adjInSeq hseq_ne hseq_nodup x.1
    rw [hseq_head, hseq_last] at hlhs
    have hstrict :
        (if x.1 = rTerm then (1 : ℝ) else if x.1 ∈ seq then 2 else 0) < routeDegree plan x.1 := by
      rw [← hlhs, hrouteDeg x.1]; linarith
    by_cases hxt : x.1 = rTerm
    · rw [hxt] at hstrict; simp only [↓reduceIte, hrTerm_deg1] at hstrict; linarith
    · simp only [hxt, hx_seq, ↓reduceIte] at hstrict
      have hle2 := hflow.routeDegree_le_two x.1; linarith
  have hp_all : ∀ u : S, u ∈ p.support := fun u ↦ by
    obtain ⟨w⟩ := hH_tree.connected r₁' u
    have hwalk : ∀ {a b : S} (q : H.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b q; induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hp_closed _ ha _ hadj)
    exact hwalk w p.start_mem_support
  have hseq_sel : ∀ r, plan.ySel r = 1 ↔ r ∈ seq := fun r ↦
    ⟨fun hr ↦ List.mem_map.mpr ⟨⟨r, (hmemS r).mpr hr⟩, hp_all _, rfl⟩,
      fun hr ↦ by rcases List.mem_map.mp hr with ⟨u, _, rfl⟩; exact (hmemS u.1).mp u.2⟩
  refine ⟨seq, ⟨hseq_ne, hseq_nodup, hseq_head ▸ hr₁, hseq_sel, hseq_chain,
      fun r ↦ hseq_last ▸ hyTerm_ite r⟩, ?_⟩
  intro seq' ⟨hne', hnodup', hinit', _, hchain', hterm'⟩
  have hhead' : seq'.head hne' = r₁ := by
    rw [hinit_r₀_ite] at hinit'; split_ifs at hinit' with hc <;> [exact hc; norm_num at hinit']
  have hlast' : seq'.getLast hne' = rTerm := by
    have ht := hterm' (seq'.getLast hne')
    simp only [↓reduceIte, hyTerm_ite] at ht
    split_ifs at ht with hc <;> [exact hc; norm_num at ht]
  let w' : G.Walk r₁ rTerm := (SimpleGraph.Walk.ofSupport seq' hne' hchain').copy hhead' hlast'
  have hw'_supp : w'.support = seq' := by simp [w', SimpleGraph.Walk.support_copy]
  have hw'_path : w'.IsPath := SimpleGraph.Walk.IsPath.mk' (hw'_supp ▸ hnodup')
  let w : G.Walk r₁ rTerm :=
    (SimpleGraph.Walk.ofSupport seq hseq_ne hseq_chain).copy hseq_head hseq_last
  have hw_supp : w.support = seq := by simp [w, SimpleGraph.Walk.support_copy]
  have hw_path : w.IsPath := SimpleGraph.Walk.IsPath.mk' (hw_supp ▸ hseq_nodup)
  have heq_path : (⟨w', hw'_path⟩ : G.Path r₁ rTerm) = ⟨w, hw_path⟩ :=
    (hacyc.subsingleton_path r₁ rTerm).elim _ _
  exact hw'_supp.symm.trans
    ((congrArg (fun q : G.Path r₁ rTerm ↦ q.1.support) heq_path).trans hw_supp)

/-- Matrix-level sharp bijection: under the same hypotheses as
`existsUnique_routeSequence_of_isAcyclicSequentialPlan`, there exists a unique nonempty
duplicate-free route sequence `seq` whose canonical plan `planOfRouteSequence r₀ e₀ seq`
matches `plan` on route selection `ySel`, initial matrix `initMatrix`, intra-stage transition
matrix `transMatrix`, and terminal route `yTerm`. -/
theorem existsUnique_routeSequence_matrices_of_isAcyclicSequentialPlan
    {y0 : R → ℝ} {plan : StageRoutePlan R E} {r₀ : R} (e₀ : E)
    (hy0_bin : ∀ r, Optimization.IsBinary (y0 r)) (hy0_sum : ∑ r : R, y0 r = 1)
    (hr₀ : y0 r₀ = 1) (hplan : IsAcyclicSequentialPlan y0 plan) :
    ∃! seq : List R, ∃ _hne : seq ≠ [],
      seq.Nodup ∧
      (∀ r, plan.ySel r = (planOfRouteSequence r₀ e₀ seq).ySel r) ∧
      (∀ r r', initMatrix plan r r' = initMatrix (planOfRouteSequence r₀ e₀ seq) r r') ∧
      (∀ r r', transMatrix plan r r' = transMatrix (planOfRouteSequence r₀ e₀ seq) r r') ∧
      (∀ r, plan.yTerm r = (planOfRouteSequence r₀ e₀ seq).yTerm r) := by
  classical
  obtain ⟨seq, ⟨hne, hnodup, hinit, hsel, hchain, hterm⟩, huniq⟩ :=
    existsUnique_routeSequence_of_isAcyclicSequentialPlan hy0_bin hy0_sum hr₀ hplan
  have hflow : IsStageRouteFlow y0 plan := hplan.1
  have htwo : IsStageTwoRouteFlow y0 plan := hflow.toIsStageTwoRouteFlow
  have htwo' := (isStageTwoRouteFlow_def y0 plan).mp htwo
  have hySel_eq : ∀ r, plan.ySel r = (planOfRouteSequence r₀ e₀ seq).ySel r := by
    intro r
    rw [ySel_planOfRouteSequence]
    by_cases hr : r ∈ seq
    · simp [hr, (hsel r).mpr hr]
    · have hne1 : plan.ySel r ≠ 1 := mt (hsel r).mp hr
      have h0 : plan.ySel r = 0 := by
        rcases (Optimization.isBinary_iff _).mp (htwo'.1 r) with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      simp [hr, h0]
  have hy0_ite : ∀ r, y0 r = if r = r₀ then 1 else 0 :=
    eq_ite_of_isBinary_sum_eq_one hy0_bin hy0_sum hr₀
  have hinit_row_sum : ∀ r, ∑ x : R, initMatrix plan r x = y0 r := fun r ↦ by
    simp_rw [initMatrix_def]
    exact htwo'.2.2.2.2.1 r
  have hr₀_row : ∑ x : R, initMatrix plan r₀ x = 1 := (hinit_row_sum r₀).trans hr₀
  have hinit_r₀_bin : ∀ r', Optimization.IsBinary (initMatrix plan r₀ r') := fun r' ↦ by
    rw [initMatrix_def]
    refine isBinary_sum_of_le_one (htwo'.2.1 r₀ r') ?_
    rw [← initMatrix_def]
    have hle := Finset.single_le_sum (fun x _ ↦ htwo.initMatrix_nonneg r₀ x) (Finset.mem_univ r')
    linarith
  have hinit_r₀_ite : ∀ r', initMatrix plan r₀ r' = if r' = seq.head hne then 1 else 0 :=
    eq_ite_of_isBinary_sum_eq_one hinit_r₀_bin hr₀_row hinit
  have hinit_eq :
      ∀ r r', initMatrix plan r r' = initMatrix (planOfRouteSequence r₀ e₀ seq) r r' := by
    intro r r'
    rw [initMatrix_planOfRouteSequence, List.head?_eq_some_head hne]
    by_cases hr : r = r₀
    · subst hr
      simp [hinit_r₀_ite r', eq_comm]
    · have hrow0 : ∑ x : R, initMatrix plan r x = 0 := by
        rw [hinit_row_sum r, hy0_ite r, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      have hle := Finset.single_le_sum (fun x _ ↦ htwo.initMatrix_nonneg r x) (Finset.mem_univ r')
      have hnn := htwo.initMatrix_nonneg r r'
      have h0 : initMatrix plan r r' = 0 := by linarith
      simp [hr, h0]
  let G := plan.toSimpleGraph
  have htrans_ite : ∀ r r', transMatrix plan r r' = if G.Adj r r' then 1 else 0 := fun r r' ↦ by
    rcases (Optimization.isBinary_iff _).mp (htwo.isBinary_transMatrix r r') with h0 | h1
    · have hnadj : ¬ G.Adj r r' := by
        rw [htwo.toSimpleGraph_adj_iff_transMatrix_eq_one]; linarith
      simp only [h0, hnadj, ↓reduceIte]
    · have hadj : G.Adj r r' := (htwo.toSimpleGraph_adj_iff_transMatrix_eq_one r r').mpr h1
      simp only [h1, hadj, ↓reduceIte]
  have hySel_sum : ∑ r : R, plan.ySel r = (seq.length : ℝ) := by
    simp_rw [hySel_eq, ySel_planOfRouteSequence, ← Finset.sum_filter]
    have hset : Finset.filter (fun r : R ↦ r ∈ seq) Finset.univ = seq.toFinset := by
      ext r; simp
    rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, List.toFinset_card_of_nodup hnodup]
  have hsum_eq :
      (∑ r : R, ∑ r' : R, if adjInSeq seq r r' then (1 : ℝ) else 0) =
        ∑ r : R, ∑ r' : R, if G.Adj r r' then (1 : ℝ) else 0 := by
    rw [sum_all_adjInSeq hne hnodup]
    simp_rw [← htrans_ite]
    rw [sum_transMatrix_eq_of_isStageRouteFlow hflow hy0_sum, hySel_sum]
  have hle_entry : ∀ r r' : R,
      (if adjInSeq seq r r' then (1 : ℝ) else 0) ≤ if G.Adj r r' then (1 : ℝ) else 0 := by
    intro r r'
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (rel_of_adjInSeq_of_isChain (fun _ _ h ↦ h.symm) hchain h1) h2
    · norm_num
    · exact le_rfl
  have htrans_eq :
      ∀ r r', transMatrix plan r r' = transMatrix (planOfRouteSequence r₀ e₀ seq) r r' := by
    intro r r'
    have hrow_le : ∀ x ∈ (Finset.univ : Finset R),
        (∑ y : R, if adjInSeq seq x y then (1 : ℝ) else 0) ≤
          ∑ y : R, if G.Adj x y then (1 : ℝ) else 0 :=
      fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hle_entry x y
    have hrow_sub :
        ∑ x : R, ((∑ y : R, if G.Adj x y then (1 : ℝ) else 0) -
          ∑ y : R, if adjInSeq seq x y then (1 : ℝ) else 0) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hr_le :
        0 ≤ (∑ y : R, if G.Adj r y then (1 : ℝ) else 0) -
          ∑ y : R, if adjInSeq seq r y then (1 : ℝ) else 0 :=
      sub_nonneg.mpr (hrow_le r (Finset.mem_univ r))
    have hr_single :=
      Finset.single_le_sum (fun x hx ↦ sub_nonneg.mpr (hrow_le x hx)) (Finset.mem_univ r)
    have hrow_eq :
        (∑ y : R, if adjInSeq seq r y then (1 : ℝ) else 0) =
          ∑ y : R, if G.Adj r y then (1 : ℝ) else 0 := by
      linarith
    have hent_sub :
        ∑ y : R, ((if G.Adj r y then (1 : ℝ) else 0) -
          if adjInSeq seq r y then (1 : ℝ) else 0) = 0 := by
      rw [Finset.sum_sub_distrib, hrow_eq, sub_self]
    have hr'_le :
        0 ≤ (if G.Adj r r' then (1 : ℝ) else 0) -
          if adjInSeq seq r r' then (1 : ℝ) else 0 :=
      sub_nonneg.mpr (hle_entry r r')
    have hr'_single :=
      Finset.single_le_sum (fun y _ ↦ sub_nonneg.mpr (hle_entry r y)) (Finset.mem_univ r')
    rw [htrans_ite r r', transMatrix_planOfRouteSequence_eq_ite_adjInSeq r₀ e₀ hnodup r r']
    linarith
  have hyTerm_eq : ∀ r, plan.yTerm r = (planOfRouteSequence r₀ e₀ seq).yTerm r := by
    intro r
    rw [yTerm_planOfRouteSequence r₀ e₀ hne r, hterm r]
  refine ⟨seq, ⟨hne, hnodup, hySel_eq, hinit_eq, htrans_eq, hyTerm_eq⟩, ?_⟩
  intro seq' ⟨hne', hnodup', hySel', hinit', htrans', hyTerm'⟩
  refine huniq seq' ⟨hne', hnodup', ?_, ?_, ?_, ?_⟩
  · rw [hinit' r₀ (seq'.head hne'), initMatrix_planOfRouteSequence, List.head?_eq_some_head hne']
    simp
  · intro r
    rw [hySel' r, ySel_planOfRouteSequence]
    by_cases hr : r ∈ seq' <;> simp [hr]
  · refine isChain_of_mem_zip_tail fun a b hab ↦ ?_
    rw [htwo.toSimpleGraph_adj_iff_transMatrix_eq_one, htrans' a b,
      transMatrix_planOfRouteSequence_eq_ite_adjInSeq r₀ e₀ hnodup']
    have hadj : adjInSeq seq' a b := Or.inl hab
    simp [hadj]
  · intro r
    rw [hyTerm' r, yTerm_planOfRouteSequence r₀ e₀ hne' r]

end SequentialBijection

end Papers.arxiv_2511_14471

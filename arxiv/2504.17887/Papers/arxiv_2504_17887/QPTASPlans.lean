module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slotted Plans, Finite Profiles, and Cost Invariants for the QPTAS

Defines `Plan1`, `Plan2`, finite DP keys `Profile1` and `Profile2` with exact cardinality
formulas, structural validity (`ValidPlan1`, `ValidPlan2`), and slack-bounded cost invariants
(`Plan1CostOK`, `Plan2CostOK`) together with `Plan1.compile_natCost_le` and `plan1CostOK_merge`.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section SlottedPlans

universe u

variable {V : Type u}

/-- Slotted 1-boundary decision-tree plan for a 1-boundary cluster `(C, a)` on `K` slots. -/
structure Plan1 (V : Type u) (K : ℕ) where
  /-- Small spine steps assigned to each slot `r : Fin K`. -/
  small : Fin K → List (SpineStep V)
  /-- Optional single big spine step assigned to each slot `r : Fin K`. -/
  big : Fin K → Option (SpineStep V)
  /-- Child decision trees executed after boundary `a` is queried. -/
  after : List (SearchTree V)

/-- Empty `Plan1` (representing an empty cluster `∅`). -/
@[expose] def Plan1.empty (K : ℕ) : Plan1 V K :=
  ⟨fun _ ↦ [], fun _ ↦ none, []⟩

theorem Plan1.empty_small (K : ℕ) (r : Fin K) : (Plan1.empty (V := V) K).small r = [] := rfl
theorem Plan1.empty_big (K : ℕ) (r : Fin K) : (Plan1.empty (V := V) K).big r = none := rfl
theorem Plan1.empty_after (K : ℕ) : (Plan1.empty (V := V) K).after = [] := rfl

/-- Flatten all spine steps of a `Plan1` in slot order `0, 1, ..., K - 1`. -/
@[expose] def Plan1.allSteps {K : ℕ} (p : Plan1 V K) : List (SpineStep V) :=
  (List.finRange K).flatMap fun r ↦ p.small r ++ (p.big r).toList

theorem Plan1.allSteps_eq {K : ℕ} (p : Plan1 V K) :
    p.allSteps = (List.finRange K).flatMap fun r ↦ p.small r ++ (p.big r).toList := rfl

theorem Plan1.empty_allSteps (K : ℕ) : (Plan1.empty (V := V) K).allSteps = [] := by
  unfold Plan1.allSteps Plan1.empty
  rw [List.flatMap_eq_nil_iff]
  intro _ _
  rfl

/-- Flatten only the spine steps of a `Plan1` in slots `r` with `r₀ ≤ r.1`. -/
@[expose] def Plan1.stepsFrom {K : ℕ} (p : Plan1 V K) (r₀ : ℕ) : List (SpineStep V) :=
  ((List.finRange K).filter fun r ↦ r₀ ≤ r.1).flatMap fun r ↦ p.small r ++ (p.big r).toList

/-- Flatten only the spine steps of a `Plan1` in slots `r` with `r.1 < r₀`. -/
@[expose] def Plan1.stepsBefore {K : ℕ} (p : Plan1 V K) (r₀ : ℕ) : List (SpineStep V) :=
  ((List.finRange K).filter fun r ↦ r.1 < r₀).flatMap fun r ↦ p.small r ++ (p.big r).toList

theorem Plan1.allSteps_eq_append {K : ℕ} (p : Plan1 V K) (r₀ : ℕ) :
    p.allSteps = p.stepsBefore r₀ ++ p.stepsFrom r₀ := by
  unfold Plan1.allSteps Plan1.stepsBefore Plan1.stepsFrom
  rw [← List.flatMap_append]
  congr 1
  have hsplit : ∀ (n : ℕ) (l : List (Fin K)), l.Pairwise (fun a b ↦ a.1 < b.1) →
      l = l.filter (fun r ↦ r.1 < n) ++ l.filter (fun r ↦ n ≤ r.1) := by
    intro n l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      by_cases ha : a.1 < n
      · have han : decide (n ≤ a.1) = false := by simp; omega
        simp only [List.filter_cons, decide_eq_true ha, han]
        exact congrArg (a :: ·) (ih hpw.2)
      · have han : n ≤ a.1 := by omega
        have hall_lt : rest.filter (fun r ↦ r.1 < n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr; have := hpw.1 r hr; simp; omega
        have hall_ge : rest.filter (fun r ↦ n ≤ r.1) = rest := by
          rw [List.filter_eq_self]
          intro r hr; have := hpw.1 r hr; simp; omega
        simp [ha, han, hall_lt, hall_ge]
  apply hsplit r₀ (List.finRange K)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

/-- Compile a `Plan1` into a `SearchTree V` by placing boundary `a` after all spine steps. -/
@[expose] def Plan1.compile {K : ℕ} (a : V) (p : Plan1 V K) : SearchTree V :=
  applySteps p.allSteps (.node a p.after)

theorem Plan1.compile_eq {K : ℕ} (a : V) (p : Plan1 V K) :
    p.compile a = applySteps p.allSteps (.node a p.after) := rfl

/-- Structural validity of a `Plan1` for `(T, C, a)`. -/
def ValidPlan1 [DecidableEq V] {K : ℕ} (T : SimpleGraph V) (C : Finset V) (a : V)
    (p : Plan1 V K) : Prop :=
  ValidSpine1 T C a p.allSteps p.after

theorem validPlan1_iff [DecidableEq V] {K : ℕ} {T : SimpleGraph V} {C : Finset V} {a : V}
    {p : Plan1 V K} :
    ValidPlan1 T C a p ↔
      (∀ st ∈ p.allSteps, st.q ∈ C) ∧
      IsDecisionTree T (insert a C) (p.compile a) := by
  exact validSpine1_iff

/-- Merge two `Plan1`s on disjoint 1-boundary clusters at the same boundary `a`. -/
@[expose] def Plan1.merge {K : ℕ} (p₁ p₂ : Plan1 V K) : Plan1 V K where
  small r := p₁.small r ++ p₂.small r
  big r := match p₁.big r with | some st => some st | none => p₂.big r
  after := p₁.after ++ p₂.after

theorem Plan1.merge_small {K : ℕ} (p₁ p₂ : Plan1 V K) (r : Fin K) :
    (p₁.merge p₂).small r = p₁.small r ++ p₂.small r := rfl
theorem Plan1.merge_big {K : ℕ} (p₁ p₂ : Plan1 V K) (r : Fin K) :
    (p₁.merge p₂).big r = match p₁.big r with | some st => some st | none => p₂.big r := rfl
theorem Plan1.merge_after {K : ℕ} (p₁ p₂ : Plan1 V K) :
    (p₁.merge p₂).after = p₁.after ++ p₂.after := rfl

/-- Restrict a `Plan1` to slots strictly before `r₀` (plus optionally `small r₀`), with empty
`after`. -/
@[expose] def Plan1.prefixSmall {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (inclSmall : Bool) :
    Plan1 V K where
  small r := if r < r₀ ∨ (inclSmall && r = r₀) then p.small r else []
  big r := if r < r₀ then p.big r else none
  after := []

theorem Plan1.prefixSmall_small {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (inclSmall : Bool)
    (r : Fin K) :
    (p.prefixSmall r₀ inclSmall).small r =
      if r < r₀ ∨ (inclSmall && r = r₀) then p.small r else [] := rfl
theorem Plan1.prefixSmall_big {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (inclSmall : Bool)
    (r : Fin K) :
    (p.prefixSmall r₀ inclSmall).big r = if r < r₀ then p.big r else none := rfl
theorem Plan1.prefixSmall_after {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (inclSmall : Bool) :
    (p.prefixSmall r₀ inclSmall).after = [] := rfl

/-- Restrict a `Plan1` to slots `≥ r₀` (skipping `small r₀` if `skipSmallR₀` is true), keeping
`p.after`. -/
@[expose] def Plan1.suffixFrom {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (skipSmallR₀ : Bool) :
    Plan1 V K where
  small r := if r₀ < r ∨ (!skipSmallR₀ && r = r₀) then p.small r else []
  big r := if r₀ ≤ r then p.big r else none
  after := p.after

theorem Plan1.suffixFrom_small {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (skipSmallR₀ : Bool)
    (r : Fin K) :
    (p.suffixFrom r₀ skipSmallR₀).small r =
      if r₀ < r ∨ (!skipSmallR₀ && r = r₀) then p.small r else [] := rfl
theorem Plan1.suffixFrom_big {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (skipSmallR₀ : Bool)
    (r : Fin K) :
    (p.suffixFrom r₀ skipSmallR₀).big r = if r₀ ≤ r then p.big r else none := rfl
theorem Plan1.suffixFrom_after {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (skipSmallR₀ : Bool) :
    (p.suffixFrom r₀ skipSmallR₀).after = p.after := rfl

theorem finRange_split3 {K : ℕ} (r₀ : Fin K) :
    List.finRange K =
      (List.finRange K).filter (fun r ↦ r < r₀) ++ [r₀] ++
      (List.finRange K).filter (fun r ↦ r₀ < r) := by
  have hsplit3 : ∀ (l : List (Fin K)), l.Pairwise (fun x y ↦ x < y) → r₀ ∈ l →
      l = l.filter (fun r ↦ r < r₀) ++ [r₀] ++ l.filter (fun r ↦ r₀ < r) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x rest ih =>
      intro hpw hmem
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have h1 : rest.filter (fun r ↦ r < r₀) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr; have := hpw.1 r hr; simp [not_lt.mpr (le_of_lt this)]
        have h2 : rest.filter (fun r ↦ r₀ < r) = rest := by
          rw [List.filter_eq_self]
          intro r hr; exact decide_eq_true (hpw.1 r hr)
        rw [List.filter_cons, List.filter_cons, decide_eq_false (lt_irrefl r₀), h1, h2]
        simp
      · have hxlt : x < r₀ := hpw.1 r₀ hmem'
        have hgt : ¬ r₀ < x := not_lt.mpr (le_of_lt hxlt)
        rw [List.filter_cons, List.filter_cons, decide_eq_true hxlt, decide_eq_false hgt]
        simpa using congrArg (x :: ·) (ih hpw.2 hmem')
  exact hsplit3 (List.finRange K) (by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa [Fin.lt_def] using hij)
    (List.mem_finRange r₀)

/-- Key splitting identity: `p.allSteps = (p.prefixSmall r₀ b).allSteps ++
(p.suffixFrom r₀ b).allSteps`. -/
theorem Plan1.allSteps_eq_prefix_append_suffix {K : ℕ} (p : Plan1 V K) (r₀ : Fin K) (b : Bool) :
    p.allSteps = (p.prefixSmall r₀ b).allSteps ++ (p.suffixFrom r₀ b).allSteps := by
  have hfr := finRange_split3 r₀
  have hmain : p.allSteps =
      ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ p.small r ++ (p.big r).toList) ++
      (p.small r₀ ++ (p.big r₀).toList) ++
      ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ p.small r ++ (p.big r).toList) := by
    unfold Plan1.allSteps
    conv_lhs => rw [hfr]
    simp [List.flatMap_append]
  have hpre : (p.prefixSmall r₀ b).allSteps =
      ((List.finRange K).filter fun r ↦ r < r₀).flatMap (fun r ↦ p.small r ++ (p.big r).toList) ++
      (if b then p.small r₀ else []) := by
    unfold Plan1.allSteps Plan1.prefixSmall
    conv_lhs => rw [hfr]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlt_eq : ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ (if r < r₀ ∨ (b && r = r₀) then p.small r else []) ++
          (if r < r₀ then p.big r else none).toList) =
        ((List.finRange K).filter fun r ↦ r < r₀).flatMap
          (fun r ↦ p.small r ++ (p.big r).toList) := by
      apply List.flatMap_congr
      intro r hr
      have hrl : r < r₀ := by simpa using (List.mem_filter.mp hr).2
      simp [hrl]
    have hgt_eq : ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ (if r < r₀ ∨ (b && r = r₀) then p.small r else []) ++
          (if r < r₀ then p.big r else none).toList) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro r hr
      have hrg : r₀ < r := by simpa using (List.mem_filter.mp hr).2
      simp [not_lt.mpr (le_of_lt hrg), ne_of_gt hrg]
    rw [hlt_eq, hgt_eq, List.append_nil]
    cases b <;> simp
  have hsuf : (p.suffixFrom r₀ b).allSteps =
      (if !b then p.small r₀ else []) ++ (p.big r₀).toList ++
      ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ p.small r ++ (p.big r).toList) := by
    unfold Plan1.allSteps Plan1.suffixFrom
    conv_lhs => rw [hfr]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlt_eq : ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ (if r₀ < r ∨ (!b && r = r₀) then p.small r else []) ++
          (if r₀ ≤ r then p.big r else none).toList) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro r hr
      have hrl : r < r₀ := by simpa using (List.mem_filter.mp hr).2
      simp [not_lt.mpr (le_of_lt hrl), not_le.mpr hrl, ne_of_lt hrl]
    have hgt_eq : ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ (if r₀ < r ∨ (!b && r = r₀) then p.small r else []) ++
          (if r₀ ≤ r then p.big r else none).toList) =
        ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
          (fun r ↦ p.small r ++ (p.big r).toList) := by
      apply List.flatMap_congr
      intro r hr
      have hrg : r₀ < r := by simpa using (List.mem_filter.mp hr).2
      simp [hrg, le_of_lt hrg]
    rw [hlt_eq, hgt_eq, List.nil_append]
    cases b <;> simp
  rw [hmain, hpre, hsuf]
  cases b <;> simp [List.append_assoc]

/-- Validity of `Plan1.merge` when `p₁.big r = none ∨ p₂.big r = none` for every slot `r`. -/
theorem validPlan1_merge [DecidableEq V] {K : ℕ} {T : SimpleGraph V} {a : V}
    {C₁ C₂ : Finset V} (hT₁ : IsSubtreeSet T (insert a C₁)) (hT₂ : IsSubtreeSet T (insert a C₂))
    (hdisj : Disjoint C₁ C₂) (ha₁ : a ∉ C₁) (ha₂ : a ∉ C₂)
    (hno_edge : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ T.Adj u v)
    {p₁ p₂ : Plan1 V K} (hbig : ∀ r, p₁.big r = none ∨ p₂.big r = none)
    (h₁ : ValidPlan1 T C₁ a p₁) (h₂ : ValidPlan1 T C₂ a p₂) :
    ValidPlan1 T (C₁ ∪ C₂) a (Plan1.merge p₁ p₂) := by
  have hint : Interleaves p₁.allSteps p₂.allSteps (Plan1.merge p₁ p₂).allSteps := by
    apply Interleaves.flatMap
    intro r
    have hsm := Interleaves.append_right (p₁.small r) (p₂.small r)
    have hbg : Interleaves (p₁.big r).toList (p₂.big r).toList
        ((Plan1.merge p₁ p₂).big r).toList := by
      rcases hbig r with h1 | h2
      · rw [Plan1.merge]; simp only [h1, Option.toList_none]
        cases p₂.big r with
        | none => exact .nil
        | some st => exact .right st .nil
      · rw [Plan1.merge]; simp only [h2, Option.toList_none]
        cases p₁.big r with
        | none => exact .nil
        | some st => exact .left st .nil
    exact hsm.append hbg
  exact validSpine1_of_interleaves hT₁ hT₂ hdisj ha₁ ha₂ hno_edge hint h₁ h₂

/-- Fork mode of a 2-boundary cluster `(C, a, b)`. -/
inductive Plan2Mode where
  | beforeA : Plan2Mode
  | beforeB : Plan2Mode
  | splitInC : Plan2Mode
  deriving DecidableEq, Repr

/-- Slotted 2-boundary decision-tree plan for `(C, a, b)` on `K` slots. -/
structure Plan2 (V : Type u) (K : ℕ) where
  /-- Relative order of boundary separation (`beforeA`, `beforeB`, or `splitInC`). -/
  mode : Plan2Mode
  /-- Slot index of the boundary-separating fork query. -/
  rFork : Fin K
  /-- Prefix spine plan executed before boundaries `a` and `b` are separated. -/
  pre : Plan1 V K
  /-- Optional internal fork query separating `a` and `b` (present in `splitInC` mode). -/
  forkStep : Option (SpineStep V)
  /-- Post-fork 1-boundary plan for the side containing boundary `a`. -/
  postA : Plan1 V K
  /-- Post-fork 1-boundary plan for the side containing boundary `b`. -/
  postB : Plan1 V K

/-- Swap the roles of boundaries `a` and `b` in a `Plan2`. -/
@[expose] def Plan2.swap {K : ℕ} (p : Plan2 V K) : Plan2 V K where
  mode := match p.mode with
    | .beforeA => .beforeB
    | .beforeB => .beforeA
    | .splitInC => .splitInC
  rFork := p.rFork
  pre := p.pre
  forkStep := p.forkStep
  postA := p.postB
  postB := p.postA

theorem Plan2.swap_mode {K : ℕ} (p : Plan2 V K) :
    p.swap.mode = match p.mode with
      | .beforeA => .beforeB | .beforeB => .beforeA | .splitInC => .splitInC := rfl
theorem Plan2.swap_rFork {K : ℕ} (p : Plan2 V K) : p.swap.rFork = p.rFork := rfl
theorem Plan2.swap_pre {K : ℕ} (p : Plan2 V K) : p.swap.pre = p.pre := rfl
theorem Plan2.swap_forkStep {K : ℕ} (p : Plan2 V K) : p.swap.forkStep = p.forkStep := rfl
theorem Plan2.swap_postA {K : ℕ} (p : Plan2 V K) : p.swap.postA = p.postB := rfl
theorem Plan2.swap_postB {K : ℕ} (p : Plan2 V K) : p.swap.postB = p.postA := rfl

/-- Compile a `Plan2` into a `SearchTree V` on `C ∪ {a, b}`. -/
@[expose] def Plan2.compile {K : ℕ} (a b : V) (p : Plan2 V K) : SearchTree V :=
  match p.mode with
  | .beforeA => applySteps p.pre.allSteps (.node a (p.postA.after ++ [p.postB.compile b]))
  | .beforeB => applySteps p.pre.allSteps (.node b (p.postB.after ++ [p.postA.compile a]))
  | .splitInC =>
    match p.forkStep with
    | none => .node a []
    | some st =>
      applySteps p.pre.allSteps
        (.node st.q (st.offSpine ++ [p.postA.compile a, p.postB.compile b]))

theorem Plan2.compile_eq {K : ℕ} (a b : V) (p : Plan2 V K) :
    p.compile a b = match p.mode with
      | .beforeA => applySteps p.pre.allSteps (.node a (p.postA.after ++ [p.postB.compile b]))
      | .beforeB => applySteps p.pre.allSteps (.node b (p.postB.after ++ [p.postA.compile a]))
      | .splitInC =>
        match p.forkStep with
        | none => .node a []
        | some st =>
          applySteps p.pre.allSteps
            (.node st.q (st.offSpine ++ [p.postA.compile a, p.postB.compile b])) := rfl

/-- Structural validity of a `Plan2` for `(T, C, a, b)`. -/
def ValidPlan2 [DecidableEq V] {K : ℕ} (T : SimpleGraph V) (C : Finset V) (a b : V)
    (p : Plan2 V K) : Prop :=
  (∀ st ∈ p.pre.allSteps, st.q ∈ C) ∧
  (∀ st ∈ p.postA.allSteps, st.q ∈ C) ∧
  (∀ st ∈ p.postB.allSteps, st.q ∈ C) ∧
  (match p.mode with
    | .beforeA => p.forkStep = none ∧ p.postA.allSteps = []
    | .beforeB => p.forkStep = none ∧ p.postB.allSteps = []
    | .splitInC => ∃ st, p.forkStep = some st ∧ st.q ∈ C) ∧
  IsDecisionTree T (insert a (insert b C)) (p.compile a b)

theorem validPlan2_iff [DecidableEq V] {K : ℕ} {T : SimpleGraph V} {C : Finset V} {a b : V}
    {p : Plan2 V K} :
    ValidPlan2 T C a b p ↔
      (∀ st ∈ p.pre.allSteps, st.q ∈ C) ∧
      (∀ st ∈ p.postA.allSteps, st.q ∈ C) ∧
      (∀ st ∈ p.postB.allSteps, st.q ∈ C) ∧
      (match p.mode with
        | .beforeA => p.forkStep = none ∧ p.postA.allSteps = []
        | .beforeB => p.forkStep = none ∧ p.postB.allSteps = []
        | .splitInC => ∃ st, p.forkStep = some st ∧ st.q ∈ C) ∧
      IsDecisionTree T (insert a (insert b C)) (p.compile a b) := by
  rfl

theorem validPlan2_swap [DecidableEq V] {K : ℕ} {T : SimpleGraph V} {C : Finset V} {a b : V}
    {p : Plan2 V K} (hp : ValidPlan2 T C a b p) :
    ValidPlan2 T C b a p.swap := by
  obtain ⟨hpre, hpA, hpB, hmode, hdt⟩ := hp
  have hins : insert b (insert a C) = insert a (insert b C) := Finset.insert_comm b a C
  refine ⟨hpre, hpB, hpA, ?_, ?_⟩
  · cases hm : p.mode <;> simp only [Plan2.swap, hm] at hmode ⊢ <;> exact hmode
  · rw [hins]
    cases hm : p.mode with
    | beforeA => simpa [Plan2.compile, Plan2.swap, hm] using hdt
    | beforeB => simpa [Plan2.compile, Plan2.swap, hm] using hdt
    | splitInC =>
      simp only [Plan2.compile, Plan2.swap, hm] at hdt ⊢
      obtain ⟨st, hst, _⟩ := by simpa [hm] using hmode
      simp only [hst] at hdt ⊢
      have hswap_list : ∀ (steps : List (SpineStep V)) (S_sub : Finset V),
          IsDecisionTree T S_sub (applySteps steps
            (.node st.q (st.offSpine ++ [p.postA.compile a, p.postB.compile b]))) →
          IsDecisionTree T S_sub (applySteps steps
            (.node st.q (st.offSpine ++ [p.postB.compile b, p.postA.compile a]))) := by
        intro steps
        induction steps with
        | nil =>
          intro S_sub h
          simp only [applySteps_nil] at h ⊢
          rw [isDecisionTree_node_iff] at h ⊢
          obtain ⟨hq, hch, hnd, hcov⟩ := h
          refine ⟨hq, ?_, ?_, ?_⟩
          · intro d hd
            apply hch d
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
            tauto
          · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append,
              List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
              List.nodup_nil, and_true] at hnd ⊢
            refine ⟨hnd.1, Ne.symm hnd.2.1, fun x hx y hy ↦ ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hnd.2.2 x hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [List.mem_singleton] at hy'
              rw [hy']; exact hnd.2.2 x hx _ List.mem_cons_self
          · intro K hK
            obtain ⟨d, hd, hdv⟩ := hcov K hK
            refine ⟨d, ?_, hdv⟩
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
            tauto
        | cons s rest ih =>
          intro S_sub h
          simp only [applySteps_cons] at h ⊢
          rw [isDecisionTree_node_iff] at h ⊢
          obtain ⟨hq, hch, hnd, hcov⟩ := h
          have hverts_eq :
              (applySteps rest
                (.node st.q (st.offSpine ++ [p.postB.compile b, p.postA.compile a]))).verts =
              (applySteps rest
                (.node st.q (st.offSpine ++ [p.postA.compile a, p.postB.compile b]))).verts := by
            have hgen : ∀ l : List (SpineStep V), ∀ c₁ c₂ : SearchTree V,
                c₁.verts = c₂.verts → (applySteps l c₁).verts = (applySteps l c₂).verts := by
              intro l c₁ c₂ hc
              induction l with
              | nil => exact hc
              | cons _ _ ihr =>
                ext v
                simp only [applySteps_cons, SearchTree.mem_verts_node_iff, List.mem_append,
                  List.mem_singleton]
                constructor
                · rintro (rfl | ⟨d, hd | rfl, hv⟩)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨d, Or.inl hd, hv⟩
                  · exact Or.inr ⟨_, Or.inr rfl, ihr ▸ hv⟩
                · rintro (rfl | ⟨d, hd | rfl, hv⟩)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨d, Or.inl hd, hv⟩
                  · exact Or.inr ⟨_, Or.inr rfl, ihr.symm ▸ hv⟩
            apply hgen
            ext v
            simp only [SearchTree.mem_verts_node_iff, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | ⟨d, h1 | h2 | h3, hv⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨d, Or.inl h1, hv⟩
              · exact Or.inr ⟨d, Or.inr (Or.inr h2), hv⟩
              · exact Or.inr ⟨d, Or.inr (Or.inl h3), hv⟩
            · rintro (rfl | ⟨d, h1 | h2 | h3, hv⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨d, Or.inl h1, hv⟩
              · exact Or.inr ⟨d, Or.inr (Or.inr h2), hv⟩
              · exact Or.inr ⟨d, Or.inr (Or.inl h3), hv⟩
          refine ⟨hq, ?_, ?_, ?_⟩
          · intro d hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hch d (List.mem_append_left _ h1)
            · rw [List.mem_singleton] at h2; subst h2
              rw [hverts_eq]
              have horig := hch _ (List.mem_append_right _ List.mem_cons_self)
              exact ⟨horig.1, ih _ (hverts_eq ▸ horig.2)⟩
          · rw [List.map_append, List.map_singleton, hverts_eq]
            simpa [List.map_append, List.map_singleton] using hnd
          · intro K hK
            obtain ⟨d, hd, hdv⟩ := hcov K hK
            rcases List.mem_append.mp hd with h1 | h2
            · exact ⟨d, List.mem_append_left _ h1, hdv⟩
            · rw [List.mem_singleton] at h2; subst h2
              exact ⟨_, List.mem_append_right _ List.mem_cons_self, hverts_eq.trans hdv⟩
      exact hswap_list p.pre.allSteps _ hdt

end SlottedPlans

section CostInvariantsAndProfiles

universe u

variable {V : Type u}

/-- Finite 1-boundary DP profile key: boundary slot `rA`, small-weight vector `s` (`< 2 * Δ`),
and big-weight vector `b` (`≤ W`). -/
@[ext] structure Profile1 (K W Δ : ℕ) where
  /-- Slot index assigned to boundary vertex `a`. -/
  rA : Fin K
  /-- Per-slot sum of small query weights (`< 2 * Δ`). -/
  s : Fin K → Fin (2 * Δ)
  /-- Per-slot big query weight (`≤ W`). -/
  b : Fin K → Fin (W + 1)
  deriving DecidableEq

/-- Finite 2-boundary DP profile key. -/
@[ext] structure Profile2 (K W Δ : ℕ) where
  /-- Fork separation mode (`beforeA`, `beforeB`, or `splitInC`). -/
  mode : Plan2Mode
  /-- Slot index assigned to boundary vertex `a`. -/
  rA : Fin K
  /-- Slot index assigned to boundary vertex `b`. -/
  rB : Fin K
  /-- Slot index of the boundary-separating fork vertex. -/
  rFork : Fin K
  /-- Weight of the fork vertex (`≤ W`). -/
  forkW : Fin (W + 1)
  /-- Per-slot small-weight vector of the pre-fork spine. -/
  preS : Fin K → Fin (2 * Δ)
  /-- Per-slot big-weight vector of the pre-fork spine. -/
  preB : Fin K → Fin (W + 1)
  /-- Per-slot small-weight vector of the `a`-side post-fork spine. -/
  postAS : Fin K → Fin (2 * Δ)
  /-- Per-slot big-weight vector of the `a`-side post-fork spine. -/
  postAB : Fin K → Fin (W + 1)
  /-- Per-slot small-weight vector of the `b`-side post-fork spine. -/
  postBS : Fin K → Fin (2 * Δ)
  /-- Per-slot big-weight vector of the `b`-side post-fork spine. -/
  postBB : Fin K → Fin (W + 1)
  deriving DecidableEq

/-- Fintype instance for `Plan2Mode`. -/
instance instFintypePlan2Mode : Fintype Plan2Mode where
  elems := {.beforeA, .beforeB, .splitInC}
  complete := fun m ↦ by cases m <;> simp

theorem card_plan2Mode : Fintype.card Plan2Mode = 3 := by decide

/-- Equivalence for `Profile1` giving `Fintype` and exact cardinality. -/
def profile1Equiv (K W Δ : ℕ) :
    Profile1 K W Δ ≃ Fin K × (Fin K → Fin (2 * Δ)) × (Fin K → Fin (W + 1)) where
  toFun p := ⟨p.rA, p.s, p.b⟩
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeProfile1 (K W Δ : ℕ) : Fintype (Profile1 K W Δ) :=
  Fintype.ofEquiv _ (profile1Equiv K W Δ).symm

theorem card_profile1 (K W Δ : ℕ) :
    Fintype.card (Profile1 K W Δ) = K * (2 * Δ) ^ K * (W + 1) ^ K := by
  rw [Fintype.card_congr (profile1Equiv K W Δ)]
  simp [Fintype.card_prod, Fintype.card_pi, mul_assoc]

/-- Equivalence for `Profile2` giving `Fintype` and exact cardinality. -/
def profile2Equiv (K W Δ : ℕ) :
    Profile2 K W Δ ≃
      Plan2Mode × Fin K × Fin K × Fin K × Fin (W + 1) ×
      (Fin K → Fin (2 * Δ)) × (Fin K → Fin (W + 1)) ×
      (Fin K → Fin (2 * Δ)) × (Fin K → Fin (W + 1)) ×
      (Fin K → Fin (2 * Δ)) × (Fin K → Fin (W + 1)) where
  toFun p := ⟨p.mode, p.rA, p.rB, p.rFork, p.forkW, p.preS, p.preB, p.postAS, p.postAB,
    p.postBS, p.postBB⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeProfile2 (K W Δ : ℕ) : Fintype (Profile2 K W Δ) :=
  Fintype.ofEquiv _ (profile2Equiv K W Δ).symm

theorem card_profile2 (K W Δ : ℕ) :
    Fintype.card (Profile2 K W Δ) =
      3 * K ^ 3 * (W + 1) * (2 * Δ) ^ (3 * K) * (W + 1) ^ (3 * K) := by
  rw [Fintype.card_congr (profile2Equiv K W Δ)]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, card_plan2Mode]
  ring

/-- Slack-bounded cost invariant for a 1-boundary plan `p` at boundary `a`, boundary slot `rA`,
weight vectors `(s, b)`, and cluster-tree height `h` (`4 * h * Δ` slack). -/
def Plan1CostOK {K : ℕ} (w : V → ℕ) (W Δ h : ℕ) (a : V) (rA : Fin K)
    (s b : Fin K → ℕ) (p : Plan1 V K) : Prop :=
  (∀ r : Fin K, stepsWeight w (p.small r) = s r) ∧
  (∀ r : Fin K, (match p.big r with | none => 0 | some st => w st.q) = b r) ∧
  (∀ r : Fin K, rA.1 < r.1 → p.small r = [] ∧ p.big r = none) ∧
  p.big rA = none ∧
  (∀ r : Fin K, ∀ st ∈ p.small r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
  (∀ r : Fin K, ∀ st ∈ p.big r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
  rA.1 * Δ + w a + listNatCost w p.after ≤ W + 4 * h * Δ

theorem plan1CostOK_iff {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a : V} {rA : Fin K}
    {s b : Fin K → ℕ} {p : Plan1 V K} :
    Plan1CostOK w W Δ h a rA s b p ↔
      (∀ r : Fin K, stepsWeight w (p.small r) = s r) ∧
      (∀ r : Fin K, (match p.big r with | none => 0 | some st => w st.q) = b r) ∧
      (∀ r : Fin K, rA.1 < r.1 → p.small r = [] ∧ p.big r = none) ∧
      p.big rA = none ∧
      (∀ r : Fin K, ∀ st ∈ p.small r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
      (∀ r : Fin K, ∀ st ∈ p.big r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
      rA.1 * Δ + w a + listNatCost w p.after ≤ W + 4 * h * Δ := by
  rfl

/-- Monotonicity of `Plan1CostOK` in height `h`. -/
theorem Plan1CostOK.mono_height {K : ℕ} {w : V → ℕ} {W Δ h h' : ℕ} {a : V} {rA : Fin K}
    {s b : Fin K → ℕ} {p : Plan1 V K} (hh : h ≤ h')
    (hp : Plan1CostOK w W Δ h a rA s b p) : Plan1CostOK w W Δ h' a rA s b p := by
  obtain ⟨hs, hb, hgt, hbigA, hsm, hbg, haft⟩ := hp
  have h4 : 4 * h * Δ ≤ 4 * h' * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hh)
  exact ⟨hs, hb, hgt, hbigA,
    fun r st hst ↦ le_trans (hsm r st hst) (by omega),
    fun r st hst ↦ le_trans (hbg r st hst) (by omega),
    le_trans haft (by omega)⟩

/-- Key compilation cost bound: given `Plan1CostOK` for `p` at `(a, rA, s, b, h)` starting from
slot `r₀ ≤ rA` (with slots `< r₀` empty), if every active slot `r` (`r₀ ≤ r ≤ rA`) satisfies
`s r < 2 * Δ` and `baseCost + ∑_{r₀ ≤ j < r} (s j + b j) < (r - r₀ + 1) * Δ`, then
`r₀ * Δ + baseCost + (p.compile a).natCost w ≤ W + (4 * h + 3) * Δ`. -/
theorem Plan1.compile_natCost_le {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a : V} {rA : Fin K}
    {s b : Fin K → ℕ} {p : Plan1 V K}
    (hp : Plan1CostOK w W Δ h a rA s b p)
    (r₀ baseCost : ℕ) (hr₀ : r₀ ≤ rA.1)
    (hempty : ∀ r : Fin K, r.1 < r₀ → p.small r = [] ∧ p.big r = none)
    (hsmall_lt : ∀ r : Fin K, s r < 2 * Δ)
    (hpref : ∀ r : Fin K, r₀ ≤ r.1 → r.1 ≤ rA.1 →
      (p.small r ≠ [] ∨ p.big r ≠ none ∨ r = rA) →
      baseCost + (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < r.1),
        (s j + b j)) < (r.1 - r₀ + 1) * Δ) :
    r₀ * Δ + baseCost + (p.compile a).natCost w ≤ W + (4 * h + 3) * Δ := by
  obtain ⟨hs, hb, hgt, hbigA, hsm, hbg, haft⟩ := hp
  let M : ℕ := W + (4 * h + 3) * Δ
  have hdown : ∀ (d : ℕ), d ≤ K - r₀ →
      r₀ * Δ + baseCost +
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < K - d), (s j + b j)) +
        (applySteps (p.stepsFrom (K - d)) (.node a p.after)).natCost w ≤ M := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hfromK : p.stepsFrom K = [] := by
        unfold Plan1.stepsFrom
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        have := (List.mem_filter.mp hr).2
        simp at this
        omega
      rw [hfromK, applySteps_nil, SearchTree.natCost_node]
      have hsum_eq :
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < K), (s j + b j)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < rA.1), (s j + b j)) +
            s rA := by
        have hpart : Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < K) =
            (Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < rA.1)) ∪
            ({rA} ∪ Finset.univ.filter (fun j : Fin K ↦ rA.1 < j.1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, j.isLt, and_true]
          constructor
          · intro hj
            rcases lt_trichotomy j.1 rA.1 with hlt | heq | hgt'
            · exact Or.inl ⟨hj, hlt⟩
            · exact Or.inr (Or.inl (Fin.ext heq))
            · exact Or.inr (Or.inr hgt')
          · rintro (⟨hj, _⟩ | rfl | hgt') <;> omega
        have hd1 : Disjoint (Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < rA.1))
            ({rA} ∪ Finset.univ.filter (fun j : Fin K ↦ rA.1 < j.1)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton] at hj1 hj2
          rcases hj2 with rfl | hgt' <;> omega
        have hd2 : Disjoint ({rA} : Finset (Fin K))
            (Finset.univ.filter (fun j : Fin K ↦ rA.1 < j.1)) := by
          rw [Finset.disjoint_singleton_left]; simp
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rA.1 < j.1), (s j + b j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjl : rA.1 < j.1 := (Finset.mem_filter.mp hj).2
          obtain ⟨hsm0, hbg0⟩ := hgt j hjl
          have hs0 : s j = 0 := by rw [← hs j, hsm0]; rfl
          have hb0 : b j = 0 := by rw [← hb j, hbg0]
          omega
        have hbA : b rA = 0 := by rw [← hb rA, hbigA]
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hzero, hbA]
        omega
      rw [hsum_eq]
      have hpr := hpref rA hr₀ le_rfl (Or.inr (Or.inr rfl))
      have hsr := hsmall_lt rA
      have hmul : r₀ * Δ + (rA.1 - r₀ + 1) * Δ = (rA.1 + 1) * Δ := by
        rw [← add_mul]; congr 1; omega
      change r₀ * Δ + baseCost + _ + (w a + listNatCost w p.after) ≤ M
      dsimp only [M]
      nlinarith
    | succ d ih =>
      intro hd
      have ht_lt : K - (d + 1) < K := by omega
      have ht_ge : r₀ ≤ K - (d + 1) := by omega
      have ht_succ : K - (d + 1) + 1 = K - d := by omega
      let r : Fin K := ⟨K - (d + 1), ht_lt⟩
      have hih := ih (by omega)
      have hflt_cons : (List.finRange K).filter (fun j ↦ r.1 ≤ j.1) =
          r :: (List.finRange K).filter (fun j ↦ K - d ≤ j.1) := by
        have haux : ∀ (l : List (Fin K)), l.Pairwise (fun x y ↦ x < y) → r ∈ l →
            l.filter (fun j ↦ r.1 ≤ j.1) = r :: l.filter (fun j ↦ r.1 + 1 ≤ j.1) := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons x rest ihr =>
            intro hpw hmem
            rw [List.pairwise_cons] at hpw
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · have h1 : rest.filter (fun j ↦ r.1 ≤ j.1) = rest := by
                rw [List.filter_eq_self]
                intro j hj; have := hpw.1 j hj; exact decide_eq_true (le_of_lt this)
              have h2 : rest.filter (fun j ↦ r.1 + 1 ≤ j.1) = rest := by
                rw [List.filter_eq_self]
                intro j hj; have := hpw.1 j hj; exact decide_eq_true (Nat.succ_le_of_lt this)
              rw [List.filter_cons, List.filter_cons, decide_eq_true le_rfl,
                decide_eq_false (Nat.not_succ_le_self r.1), h1, h2]
              simp
            · have hxlt : x < r := hpw.1 r hmem'
              have h1 : decide (r.1 ≤ x.1) = false := decide_eq_false (not_le.mpr hxlt)
              have h2 : decide (r.1 + 1 ≤ x.1) = false := by
                have : x.1 < r.1 := hxlt
                exact decide_eq_false (by omega)
              rw [List.filter_cons, List.filter_cons, h1, h2, ihr hpw.2 hmem']
              simp
        have h := haux (List.finRange K) (by
          rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa [Fin.lt_def] using hij)
          (List.mem_finRange r)
        simpa [r, ht_succ] using h
      have hsteps_split : p.stepsFrom (K - (d + 1)) =
          p.small r ++ (p.big r).toList ++ p.stepsFrom (K - d) := by
        unfold Plan1.stepsFrom
        change ((List.finRange K).filter fun j ↦ r.1 ≤ j.1).flatMap _ = _
        rw [hflt_cons, List.flatMap_cons, List.append_assoc]
      have hsum_split :
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < K - d), (s j + b j)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < r.1), (s j + b j)) +
            (s r + b r) := by
        have hflt_ins : Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < K - d) =
            insert r (Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < r.1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          dsimp only [r]
          omega
        have hr_not : r ∉ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < r.1) := by
          simp
        rw [hflt_ins, Finset.sum_insert hr_not, add_comm]
      rw [hsteps_split, applySteps_append, applySteps_append]
      rw [hsum_split] at hih
      by_cases hact : p.small r = [] ∧ p.big r = none
      · obtain ⟨hsm0, hbg0⟩ := hact
        have hs0 : s r = 0 := by rw [← hs r, hsm0]; rfl
        have hb0 : b r = 0 := by rw [← hb r, hbg0]
        rw [hsm0, hbg0, Option.toList_none, applySteps_nil, applySteps_nil]
        rw [hs0, hb0] at hih
        simpa [r] using hih
      · have hr_le : r.1 ≤ rA.1 := by
          by_contra hlt
          push Not at hlt
          exact hact (hgt r hlt)
        have hne : p.small r ≠ [] ∨ p.big r ≠ none ∨ r = rA := by
          by_cases h1 : p.small r = []
          · right; left; intro h2; exact hact ⟨h1, h2⟩
          · left; exact h1
        have hpr := hpref r ht_ge hr_le hne
        have hsr := hsmall_lt r
        have hmul : r₀ * Δ + (r.1 - r₀ + 1) * Δ = (r.1 + 1) * Δ := by
          rw [← add_mul]; congr 1; dsimp only [r]; omega
        have hr_add1 : (r.1 + 1) * Δ = r.1 * Δ + Δ := by ring
        have hM_expand : M = W + 4 * h * Δ + 3 * Δ := by dsimp only [M]; ring
        have hr_mul : r.1 * Δ ≤ rA.1 * Δ := Nat.mul_le_mul_right Δ hr_le
        set pref := r₀ * Δ + baseCost +
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < r.1), (s j + b j)
        have hpref_lt : pref < r.1 * Δ + Δ := by
          have : pref < r₀ * Δ + (r.1 - r₀ + 1) * Δ := by dsimp only [pref]; omega
          omega
        have hpref_le_M : pref ≤ M := by omega
        have hbig_bound : pref + s r +
            (applySteps (p.big r).toList
              (applySteps (p.stepsFrom (K - d)) (.node a p.after))).natCost w ≤ M := by
          cases hbr : p.big r with
          | none =>
            have hb0 : b r = 0 := by rw [← hb r, hbr]
            rw [Option.toList_none, applySteps_nil]
            rw [hb0] at hih
            dsimp only [pref] at *
            omega
          | some st =>
            have hbst : w st.q = b r := by simpa [hbr] using hb r
            rw [Option.toList_some, applySteps_cons, applySteps_nil, SearchTree.natCost_node]
            have hfold : (st.offSpine ++
                [applySteps (p.stepsFrom (K - d)) (.node a p.after)]).foldr
                (fun d acc ↦ max (d.natCost w) acc) 0 =
                max (listNatCost w st.offSpine)
                  ((applySteps (p.stepsFrom (K - d)) (.node a p.after)).natCost w) := by
              change listNatCost w (st.offSpine ++ _) = _
              rw [listNatCost_append, listNatCost_cons, listNatCost_nil]; simp
            rw [hfold]
            have h1 : pref + s r + w st.q + listNatCost w st.offSpine ≤ M := by
              have hst_ok := hbg r st (by simp [hbr])
              rw [SpineStep.branchCost_eq] at hst_ok
              omega
            have h2 : pref + s r + w st.q +
                (applySteps (p.stepsFrom (K - d)) (.node a p.after)).natCost w ≤ M := by
              dsimp only [pref] at *; omega
            have heq : pref + s r + (w st.q + max (listNatCost w st.offSpine)
                ((applySteps (p.stepsFrom (K - d)) (.node a p.after)).natCost w)) =
                max (pref + s r + w st.q + listNatCost w st.offSpine)
                  (pref + s r + w st.q +
                    (applySteps (p.stepsFrom (K - d)) (.node a p.after)).natCost w) := by omega
            rw [heq]; exact max_le h1 h2
        have hsm_all : (applySteps (p.small r)
            (applySteps (p.big r).toList
              (applySteps (p.stepsFrom (K - d)) (.node a p.after)))).natCost w ≤ M - pref := by
          apply applySteps_natCost_le w (p.small r)
          · intro st hst
            rw [hs r]
            have hst_ok := hsm r st hst
            omega
          · rw [hs r]; omega
        change pref + (applySteps (p.small r) _).natCost w ≤ M
        omega
  have hfin := hdown (K - r₀) le_rfl
  have hsub : K - (K - r₀) = r₀ := by omega
  rw [hsub] at hfin
  have hsum0 : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < r₀),
      (s j + b j)) = 0 := by
    apply Finset.sum_eq_zero; intro j hj; simp only [Finset.mem_filter] at hj; omega
  have hsteps_eq : p.allSteps = p.stepsFrom r₀ := by
    rw [Plan1.allSteps_eq_append p r₀]
    have hbef : p.stepsBefore r₀ = [] := by
      unfold Plan1.stepsBefore
      rw [List.flatMap_eq_nil_iff]
      intro r hr
      have hrl : r.1 < r₀ := by simpa using (List.mem_filter.mp hr).2
      obtain ⟨h1, h2⟩ := hempty r hrl
      simp [h1, h2]
    rw [hbef, List.nil_append]
  rw [hsum0, add_zero, ← hsteps_eq] at hfin
  exact hfin

/-- `Plan1.merge` preserves `Plan1CostOK` whenever `∀ r, p₁.big r = none ∨ p₂.big r = none`. -/
theorem plan1CostOK_merge {K : ℕ} {w : V → ℕ} {W Δ h₁ h₂ : ℕ} {a : V} {rA : Fin K}
    {s₁ b₁ s₂ b₂ : Fin K → ℕ} {p₁ p₂ : Plan1 V K}
    (hbig : ∀ r, p₁.big r = none ∨ p₂.big r = none)
    (hp₁ : Plan1CostOK w W Δ h₁ a rA s₁ b₁ p₁)
    (hp₂ : Plan1CostOK w W Δ h₂ a rA s₂ b₂ p₂) :
    Plan1CostOK w W Δ (max h₁ h₂) a rA (fun r ↦ s₁ r + s₂ r) (fun r ↦ b₁ r + b₂ r)
      (Plan1.merge p₁ p₂) := by
  have hm1 := hp₁.mono_height (le_max_left h₁ h₂)
  have hm2 := hp₂.mono_height (le_max_right h₁ h₂)
  obtain ⟨hs1, hb1, hgt1, hbigA1, hsm1, hbg1, haft1⟩ := hm1
  obtain ⟨hs2, hb2, hgt2, hbigA2, hsm2, hbg2, haft2⟩ := hm2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; simp only [Plan1.merge, stepsWeight_append, hs1 r, hs2 r]
  · intro r
    rcases hbig r with h1 | h2
    · have hb10 : b₁ r = 0 := by rw [← hb1 r, h1]
      simp only [Plan1.merge, h1, hb10, zero_add, hb2 r]
    · have hb20 : b₂ r = 0 := by rw [← hb2 r, h2]
      cases h1 : p₁.big r with
      | none =>
        have hb10 : b₁ r = 0 := by rw [← hb1 r, h1]
        simp [Plan1.merge, h1, h2, hb10, hb20]
      | some st =>
        have hb1s : w st.q = b₁ r := by simpa [h1] using hb1 r
        simp [Plan1.merge, h1, hb1s, hb20]
  · intro r hr
    obtain ⟨hs10, hb10⟩ := hgt1 r hr
    obtain ⟨hs20, hb20⟩ := hgt2 r hr
    simp [Plan1.merge, hs10, hb10, hs20, hb20]
  · simp [Plan1.merge, hbigA1, hbigA2]
  · intro r st hst
    rcases List.mem_append.mp hst with h | h
    · exact hsm1 r st h
    · exact hsm2 r st h
  · intro r st hst
    simp only [Plan1.merge] at hst
    cases h1 : p₁.big r with
    | none => rw [h1] at hst; exact hbg2 r st hst
    | some st' => rw [h1] at hst; exact hbg1 r st (by simpa [h1] using hst)
  · simp only [Plan1.merge, listNatCost_append]
    have : max (listNatCost w p₁.after) (listNatCost w p₂.after) = listNatCost w p₁.after ∨
        max (listNatCost w p₁.after) (listNatCost w p₂.after) = listNatCost w p₂.after :=
      max_choice _ _
    rcases this with h | h <;> rw [h] <;> assumption

/-- Slack-bounded cost invariant for a 2-boundary plan `p`. -/
def Plan2CostOK {K : ℕ} (w : V → ℕ) (W Δ h : ℕ) (a b : V) (rA rB rFork : Fin K) (forkW : ℕ)
    (preS preB postAS postAB postBS postBB : Fin K → ℕ) (p : Plan2 V K) : Prop :=
  p.rFork = rFork ∧
  (∀ r : Fin K, stepsWeight w (p.pre.small r) = preS r) ∧
  (∀ r : Fin K, (match p.pre.big r with | none => 0 | some st => w st.q) = preB r) ∧
  (∀ r : Fin K, rFork.1 < r.1 → p.pre.small r = [] ∧ p.pre.big r = none) ∧
  p.pre.big rFork = none ∧
  (∀ r : Fin K, ∀ st ∈ p.pre.small r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
  (∀ r : Fin K, ∀ st ∈ p.pre.big r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
  Plan1CostOK w W Δ h a rA postAS postAB p.postA ∧
  Plan1CostOK w W Δ h b rB postBS postBB p.postB ∧
  (∀ r : Fin K, r.1 < rFork.1 → p.postA.small r = [] ∧ p.postA.big r = none) ∧
  (∀ r : Fin K, r.1 < rFork.1 → p.postB.small r = [] ∧ p.postB.big r = none) ∧
  (Δ ≤ forkW → p.postA.small rFork = [] ∧ p.postA.big rFork = none ∧
    p.postB.small rFork = [] ∧ p.postB.big rFork = none) ∧
  match p.mode with
  | .beforeA =>
    rFork = rA ∧ rA.1 ≤ rB.1 ∧ forkW = w a ∧
    (∀ r : Fin K, p.postA.small r = [] ∧ p.postA.big r = none)
  | .beforeB =>
    rFork = rB ∧ rB.1 ≤ rA.1 ∧ forkW = w b ∧
    (∀ r : Fin K, p.postB.small r = [] ∧ p.postB.big r = none)
  | .splitInC =>
    rFork.1 ≤ rA.1 ∧ rFork.1 ≤ rB.1 ∧
    ∃ st, p.forkStep = some st ∧ w st.q = forkW ∧
      rFork.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ

theorem plan2CostOK_iff {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a b : V} {rA rB rFork : Fin K}
    {forkW : ℕ} {preS preB postAS postAB postBS postBB : Fin K → ℕ} {p : Plan2 V K} :
    Plan2CostOK w W Δ h a b rA rB rFork forkW preS preB postAS postAB postBS postBB p ↔
      p.rFork = rFork ∧
      (∀ r : Fin K, stepsWeight w (p.pre.small r) = preS r) ∧
      (∀ r : Fin K, (match p.pre.big r with | none => 0 | some st => w st.q) = preB r) ∧
      (∀ r : Fin K, rFork.1 < r.1 → p.pre.small r = [] ∧ p.pre.big r = none) ∧
      p.pre.big rFork = none ∧
      (∀ r : Fin K, ∀ st ∈ p.pre.small r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
      (∀ r : Fin K, ∀ st ∈ p.pre.big r, r.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ) ∧
      Plan1CostOK w W Δ h a rA postAS postAB p.postA ∧
      Plan1CostOK w W Δ h b rB postBS postBB p.postB ∧
      (∀ r : Fin K, r.1 < rFork.1 → p.postA.small r = [] ∧ p.postA.big r = none) ∧
      (∀ r : Fin K, r.1 < rFork.1 → p.postB.small r = [] ∧ p.postB.big r = none) ∧
      (Δ ≤ forkW → p.postA.small rFork = [] ∧ p.postA.big rFork = none ∧
        p.postB.small rFork = [] ∧ p.postB.big rFork = none) ∧
      match p.mode with
      | .beforeA =>
        rFork = rA ∧ rA.1 ≤ rB.1 ∧ forkW = w a ∧
        (∀ r : Fin K, p.postA.small r = [] ∧ p.postA.big r = none)
      | .beforeB =>
        rFork = rB ∧ rB.1 ≤ rA.1 ∧ forkW = w b ∧
        (∀ r : Fin K, p.postB.small r = [] ∧ p.postB.big r = none)
      | .splitInC =>
        rFork.1 ≤ rA.1 ∧ rFork.1 ≤ rB.1 ∧
        ∃ st, p.forkStep = some st ∧ w st.q = forkW ∧
          rFork.1 * Δ + st.branchCost w ≤ W + 4 * h * Δ := by
  rfl

theorem Plan2CostOK.mono_height {K : ℕ} {w : V → ℕ} {W Δ h h' : ℕ} {a b : V}
    {rA rB rFork : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB : Fin K → ℕ} {p : Plan2 V K}
    (hh : h ≤ h')
    (hp : Plan2CostOK w W Δ h a b rA rB rFork forkW preS preB postAS postAB postBS postBB p) :
    Plan2CostOK w W Δ h' a b rA rB rFork forkW preS preB postAS postAB postBS postBB p := by
  obtain ⟨hrF, hps, hpb, hpgt, hpbigF, hpsm, hpbg, hpA, hpB, hpAlt, hpBlt, hbigF, hmode⟩ := hp
  have h4 : 4 * h * Δ ≤ 4 * h' * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hh)
  refine ⟨hrF, hps, hpb, hpgt, hpbigF,
    fun r st hst ↦ le_trans (hpsm r st hst) (by omega),
    fun r st hst ↦ le_trans (hpbg r st hst) (by omega),
    hpA.mono_height hh, hpB.mono_height hh, hpAlt, hpBlt, hbigF, ?_⟩
  cases hm : p.mode with
  | beforeA => simpa [hm] using hmode
  | beforeB => simpa [hm] using hmode
  | splitInC =>
    simp only [hm] at hmode ⊢
    obtain ⟨h1, h2, st, hst, hw, hbr⟩ := hmode
    exact ⟨h1, h2, st, hst, hw, le_trans hbr (by omega)⟩

theorem plan2CostOK_swap {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a b : V}
    {rA rB rFork : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB : Fin K → ℕ} {p : Plan2 V K}
    (hp : Plan2CostOK w W Δ h a b rA rB rFork forkW preS preB postAS postAB postBS postBB p) :
    Plan2CostOK w W Δ h b a rB rA rFork forkW preS preB postBS postBB postAS postAB p.swap := by
  obtain ⟨hrF, hps, hpb, hpgt, hpbigF, hpsm, hpbg, hpA, hpB, hpAlt, hpBlt, hbigF, hmode⟩ := hp
  refine ⟨hrF, hps, hpb, hpgt, hpbigF, hpsm, hpbg, hpB, hpA, hpBlt, hpAlt,
    fun hd ↦ ⟨(hbigF hd).2.2.1, (hbigF hd).2.2.2, (hbigF hd).1, (hbigF hd).2.1⟩, ?_⟩
  cases hm : p.mode with
  | beforeA => simpa [Plan2.swap, hm] using hmode
  | beforeB => simpa [Plan2.swap, hm] using hmode
  | splitInC =>
    simp only [Plan2.swap, hm] at hmode ⊢
    obtain ⟨h1, h2, st, hst, hw, hbr⟩ := hmode
    exact ⟨h2, h1, st, hst, hw, hbr⟩

end CostInvariantsAndProfiles

end Papers.arxiv_2504_17887

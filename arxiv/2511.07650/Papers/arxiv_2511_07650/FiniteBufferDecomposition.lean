module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.FiniteBufferPrefix

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Cdf

/-!
# Finite-Buffer Loss Queue Decompositions and Promotion Integral Identity

Derives the Section 4.2–4.3 pathwise conservation permutations, additive decompositions, and
promotion integration-by-parts identity for the discrete-event FIFO
$M_t/G/\text{cap}/(\text{cap}+\text{buf})$ simulator (`arXiv:2511.07650v2`):

- Three-way multiset conservation permutations (`fbRunSteps_conservation_perm`) separating initial,
  directly admitted, and buffer-promoted customers with no tie-free assumption on `V0srv`.
- Exact additive decompositions of `S_t`, `Q_t`, and `D_t` (`fbStateAt_decomp`, `\label{eq:S-Q-D}`,
  `\label{eq:N^nbuf}`, `\label{eq:N^yDef}`).
- Exact integration-by-parts identity for `Y_t^{n,D} = ∫ G(t - u) d\widehat{D}_u^n`
  (`\label{eq:YDid}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section DecompositionDefs

/-- Customers in service at time `t` who were directly admitted upon arrival (`S_t^{n,A}`). -/
def fbDirectActiveCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm.countP (fun p ↦ decide (t < p.2 + V p.1))

theorem fbDirectActiveCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbDirectActiveCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm.countP
        (fun p ↦ decide (t < p.2 + V p.1)) := rfl

/-- Customers in service at time `t` who were promoted from the buffer (`S_t^{n,D}`). -/
def fbPromActiveCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).countP
    (fun e ↦ decide (t < e.time + e.promSvc))

theorem fbPromActiveCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbPromActiveCount cap buf N0 V0srv V0buf μ V t =
      ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).countP
        (fun e ↦ decide (t < e.time + e.promSvc)) := rfl

/-- Cumulative departures by time `t` of customers directly admitted upon arrival (`D_t^{n,A}`). -/
def fbDirectDepCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm.countP (fun p ↦ decide (p.2 + V p.1 ≤ t))

theorem fbDirectDepCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbDirectDepCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm.countP
        (fun p ↦ decide (p.2 + V p.1 ≤ t)) := rfl

/-- Cumulative departures by time `t` of customers promoted from the buffer (`D_t^{n,D}`). -/
def fbPromDepCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).countP
    (fun e ↦ decide (e.time + e.promSvc ≤ t))

theorem fbPromDepCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbPromDepCount cap buf N0 V0srv V0buf μ V t =
      ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).countP
        (fun e ↦ decide (e.time + e.promSvc ≤ t)) := rfl

end DecompositionDefs

section ConservationAndDecomposition

/-- Active customers filtered by provenance `k`. -/
def fbActiveTag (k : ActiveKind) (l : List (ℝ × ActiveKind)) : List (ℝ × ActiveKind) :=
  l.filter (fun p ↦ p.2 == k)

/-- Departure log entries of provenance `k`, mapped to `(time, kind)`. -/
def fbDepTag (k : ActiveKind) (l : List FBDepRec) : List (ℝ × ActiveKind) :=
  (l.filter (fun e ↦ e.kind == k)).map (fun e ↦ (e.time, e.kind))

private lemma fbActiveTag_perm_cons {k : ActiveKind} {d : ℝ} {kind : ActiveKind}
    {act rest : List (ℝ × ActiveKind)} (hperm : act.Perm ((d, kind) :: rest)) :
    if kind = k then (fbActiveTag k act).Perm ((d, k) :: fbActiveTag k rest)
    else (fbActiveTag k act).Perm (fbActiveTag k rest) := by
  have hf := hperm.filter (fun p ↦ p.2 == k)
  split_ifs with hkk
  · subst hkk; simpa [fbActiveTag] using hf
  · have hne : (kind == k) = false := beq_false_of_ne hkk
    simpa [fbActiveTag, hne] using hf

private lemma fbDoDeparture_conservation_step {cap N0 : ℕ} {V0srv : ℕ → ℝ}
    (V0buf V : ℕ → ℝ) (st : FBState)
    {d : ℝ} {kind : ActiveKind} {rest : List (ℝ × ActiveKind)}
    (hmin : extractMinEntry st.active = some ((d, kind), rest))
    (h1 : (fbActiveTag .init st.active ++ fbDepTag .init st.depLog).Perm
      ((List.range (min N0 cap)).map (fun r ↦ (V0srv r, .init))))
    (h2 : (fbActiveTag .direct st.active ++ fbDepTag .direct st.depLog).Perm
      (st.directAdm.map (fun p ↦ (p.2 + V p.1, .direct))))
    (h3 : (fbActiveTag .promoted st.active ++ fbDepTag .promoted st.depLog).Perm
      ((st.depLog.filter (·.prom)).map (fun e ↦ (e.time + e.promSvc, .promoted)))) :
    let st' := fbDoDeparture V0buf V st d kind rest
    (fbActiveTag .init st'.active ++ fbDepTag .init st'.depLog).Perm
        ((List.range (min N0 cap)).map (fun r ↦ (V0srv r, .init))) ∧
      (fbActiveTag .direct st'.active ++ fbDepTag .direct st'.depLog).Perm
        (st'.directAdm.map (fun p ↦ (p.2 + V p.1, .direct))) ∧
      (fbActiveTag .promoted st'.active ++ fbDepTag .promoted st'.depLog).Perm
        ((st'.depLog.filter (·.prom)).map (fun e ↦ (e.time + e.promSvc, .promoted))) := by
  have hperm := extractMinEntry_perm hmin
  have hstep_k (k : ActiveKind)
      (hwait_dep : fbActiveTag k (fbDoDeparture V0buf V st d kind rest).active =
        fbActiveTag k rest) :
      (fbActiveTag k (fbDoDeparture V0buf V st d kind rest).active ++
          fbDepTag k (fbDoDeparture V0buf V st d kind rest).depLog).Perm
        (fbActiveTag k st.active ++ fbDepTag k st.depLog) := by
    have hact := fbActiveTag_perm_cons (k := k) hperm
    rw [hwait_dep]
    by_cases hkk : kind = k
    · subst hkk
      have hdep : fbDepTag kind (fbDoDeparture V0buf V st d kind rest).depLog =
          (d, kind) :: fbDepTag kind st.depLog := by
        cases hwait : st.waiting <;> simp [fbDepTag, fbDoDeparture_def, hwait]
      rw [hdep]; simp only [↓reduceIte] at hact
      exact List.perm_middle.trans (hact.symm.append_right _)
    · have hne : (kind == k) = false := beq_false_of_ne hkk
      have hdep : fbDepTag k (fbDoDeparture V0buf V st d kind rest).depLog =
          fbDepTag k st.depLog := by
        cases hwait : st.waiting <;> simp [fbDepTag, fbDoDeparture_def, hwait, hne]
      rw [hdep]; simp only [hkk, ↓reduceIte] at hact
      exact hact.symm.append_right _
  have hp1 : (fbActiveTag .init (fbDoDeparture V0buf V st d kind rest).active ++
      fbDepTag .init (fbDoDeparture V0buf V st d kind rest).depLog).Perm
      ((List.range (min N0 cap)).map (fun r ↦ (V0srv r, .init))) := by
    refine (hstep_k .init ?_).trans h1
    cases hwait : st.waiting <;> simp [fbActiveTag, fbDoDeparture_def, hwait]
  have hp2 : (fbActiveTag .direct (fbDoDeparture V0buf V st d kind rest).active ++
      fbDepTag .direct (fbDoDeparture V0buf V st d kind rest).depLog).Perm
      ((fbDoDeparture V0buf V st d kind rest).directAdm.map (fun p ↦ (p.2 + V p.1, .direct))) := by
    have hadm : (fbDoDeparture V0buf V st d kind rest).directAdm = st.directAdm := by
      cases hwait : st.waiting <;> simp [fbDoDeparture_def, hwait]
    rw [hadm]
    refine (hstep_k .direct ?_).trans h2
    cases hwait : st.waiting <;> simp [fbActiveTag, fbDoDeparture_def, hwait]
  have hp3 : (fbActiveTag .promoted (fbDoDeparture V0buf V st d kind rest).active ++
      fbDepTag .promoted (fbDoDeparture V0buf V st d kind rest).depLog).Perm
      (((fbDoDeparture V0buf V st d kind rest).depLog.filter (·.prom)).map
        (fun e ↦ (e.time + e.promSvc, .promoted))) := by
    have hact := fbActiveTag_perm_cons (k := .promoted) hperm
    cases hwait : st.waiting with
    | nil =>
      have hprom : ((fbDoDeparture V0buf V st d kind rest).depLog.filter (·.prom)) =
          st.depLog.filter (·.prom) := by simp [fbDoDeparture_def, hwait]
      have ha : fbActiveTag .promoted (fbDoDeparture V0buf V st d kind rest).active =
          fbActiveTag .promoted rest := by simp [fbActiveTag, fbDoDeparture_def, hwait]
      rw [hprom, ha]
      by_cases hkk : kind = .promoted
      · subst hkk
        have hdep : fbDepTag .promoted (fbDoDeparture V0buf V st d .promoted rest).depLog =
            (d, .promoted) :: fbDepTag .promoted st.depLog := by
          simp [fbDepTag, fbDoDeparture_def, hwait]
        rw [hdep]; simp only [↓reduceIte] at hact
        exact (List.perm_middle.trans (hact.symm.append_right _)).trans h3
      · have hne : (kind == .promoted) = false := beq_false_of_ne hkk
        have hdep : fbDepTag .promoted (fbDoDeparture V0buf V st d kind rest).depLog =
            fbDepTag .promoted st.depLog := by
          simp [fbDepTag, fbDoDeparture_def, hwait, hne]
        rw [hdep]; simp only [hkk, ↓reduceIte] at hact
        exact (hact.symm.append_right _).trans h3
    | cons c cs =>
      have hprom : ((fbDoDeparture V0buf V st d kind rest).depLog.filter (·.prom)).map
          (fun e ↦ (e.time + e.promSvc, ActiveKind.promoted)) =
          (d + custSvc V0buf V c, ActiveKind.promoted) ::
            (st.depLog.filter (·.prom)).map
              (fun e ↦ (e.time + e.promSvc, ActiveKind.promoted)) := by
        simp [fbDoDeparture_def, hwait]
      have ha : fbActiveTag .promoted (fbDoDeparture V0buf V st d kind rest).active =
          (d + custSvc V0buf V c, .promoted) :: fbActiveTag .promoted rest := by
        simp [fbActiveTag, fbDoDeparture_def, hwait]
      rw [hprom, ha, List.cons_append]
      by_cases hkk : kind = .promoted
      · subst hkk
        have hdep : fbDepTag .promoted (fbDoDeparture V0buf V st d .promoted rest).depLog =
            (d, .promoted) :: fbDepTag .promoted st.depLog := by
          simp [fbDepTag, fbDoDeparture_def, hwait]
        rw [hdep]; simp only [↓reduceIte] at hact
        exact ((List.perm_middle.trans (hact.symm.append_right _)).cons _).trans (h3.cons _)
      · have hne : (kind == .promoted) = false := beq_false_of_ne hkk
        have hdep : fbDepTag .promoted (fbDoDeparture V0buf V st d kind rest).depLog =
            fbDepTag .promoted st.depLog := by
          simp [fbDepTag, fbDoDeparture_def, hwait, hne]
        rw [hdep]; simp only [hkk, ↓reduceIte] at hact
        exact ((hact.symm.append_right _).cons _).trans (h3.cons _)
  exact ⟨hp1, hp2, hp3⟩

/-- Pathwise three-conservation multiset permutations along `fbRunSteps`, with zero tie-free
assumption on `V0srv`. -/
theorem fbRunSteps_conservation_perm {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
    (fbActiveTag .init st.active ++ fbDepTag .init st.depLog).Perm
        ((List.range (min N0 cap)).map (fun r ↦ (V0srv r, .init))) ∧
      (fbActiveTag .direct st.active ++ fbDepTag .direct st.depLog).Perm
        (st.directAdm.map (fun p ↦ (p.2 + V p.1, .direct))) ∧
      (fbActiveTag .promoted st.active ++ fbDepTag .promoted st.depLog).Perm
        ((st.depLog.filter (·.prom)).map (fun e ↦ (e.time + e.promSvc, .promoted))) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [fbRunSteps_zero, fbInitState_def, fbActiveTag, fbDepTag, List.filter_map,
        Function.comp_def]
    · suffices hnil : List.filter
          (fun x ↦ ActiveKind.init == ActiveKind.direct) (List.range (min N0 cap)) = [] by
        simp only [fbRunSteps_zero, fbInitState_def, fbActiveTag, fbDepTag, List.filter_map,
          Function.comp_def, hnil, List.map_nil, List.filter_nil, List.nil_append]
        exact List.Perm.refl []
      induction (List.range (min N0 cap)) with
      | nil => rfl
      | cons x xs ih => simp only [List.filter_cons, ih]; rfl
    · suffices hnil : List.filter
          (fun x ↦ ActiveKind.init == ActiveKind.promoted) (List.range (min N0 cap)) = [] by
        simp only [fbRunSteps_zero, fbInitState_def, fbActiveTag, fbDepTag, List.filter_map,
          Function.comp_def, hnil, List.map_nil, List.filter_nil, List.nil_append]
        exact List.Perm.refl []
      induction (List.range (min N0 cap)) with
      | nil => rfl
      | cons x xs ih => simp only [List.filter_cons, ih]; rfl
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨_, heq⟩ | ⟨m, rest, hmin, _, _, heq⟩ | ⟨ta, _, _, _, _, heq⟩
    · simp only [fbRunSteps_succ, heq]; exact ⟨h1, h2, h3⟩
    · simp only [fbRunSteps_succ, heq]
      exact fbDoDeparture_conservation_step V0buf V _ hmin h1 h2 h3
    · simp only [fbRunSteps_succ, heq, fbDoArrival_def]
      split_ifs
      · refine ⟨?_, ?_, ?_⟩
        · simpa [fbActiveTag, fbDepTag] using h1
        · simpa [fbActiveTag, fbDepTag, List.cons_append] using
            h2.cons ((ta + V (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr,
              ActiveKind.direct))
        · simpa [fbActiveTag, fbDepTag] using h3
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, h3⟩

private lemma perm_split_count {l₁ l₂ l₃ : List (ℝ × ActiveKind)} (hp : (l₁ ++ l₂).Perm l₃)
    {t : ℝ} (h₁ : ∀ p ∈ l₁, t < p.1) (h₂ : ∀ p ∈ l₂, p.1 ≤ t) :
    l₁.length = l₃.countP (fun p ↦ decide (t < p.1)) ∧
      l₂.length = l₃.countP (fun p ↦ decide (p.1 ≤ t)) := by
  have hgt : l₃.countP (fun p ↦ decide (t < p.1)) = l₁.length := by
    rw [← hp.countP_eq, List.countP_append,
      List.countP_eq_length.mpr (fun p hp' ↦ decide_eq_true (h₁ p hp')),
      List.countP_eq_zero.mpr (fun p hp' ↦ by simp [not_lt.mpr (h₂ p hp')]), add_zero]
  have hle : l₃.countP (fun p ↦ decide (p.1 ≤ t)) = l₂.length := by
    rw [← hp.countP_eq, List.countP_append,
      List.countP_eq_zero.mpr (fun p hp' ↦ by simp [not_le.mpr (h₁ p hp')]),
      List.countP_eq_length.mpr (fun p hp' ↦ decide_eq_true (h₂ p hp')), zero_add]
  exact ⟨hgt.symm, hle.symm⟩

private lemma list_length_eq_sum_three_filter {α : Type*} (tag : α → ActiveKind) (l : List α) :
    l.length = (l.filter (fun x ↦ tag x == .init)).length +
      (l.filter (fun x ↦ tag x == .direct)).length +
      (l.filter (fun x ↦ tag x == .promoted)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    cases tag x <;> simp <;> omega

/-- Pathwise additive decompositions of `S_t`, `D_t`, and `Q_t` at any `t ≥ 0` (`\label{eq:S-Q-D}`,
`\label{eq:N^nbuf}`, `\label{eq:N^yDef}`). -/
theorem fbStateAt_decomp {cap buf N0 : ℕ} (hN0 : N0 ≤ cap + buf) (V0srv V0buf : ℕ → ℝ)
    {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fbSrvCount cap buf N0 V0srv V0buf μ V t =
        (List.range (min N0 cap)).countP (fun r ↦ decide (t < V0srv r)) +
          fbDirectActiveCount cap buf N0 V0srv V0buf μ V t +
          fbPromActiveCount cap buf N0 V0srv V0buf μ V t ∧
      fbDepCount cap buf N0 V0srv V0buf μ V t =
        (List.range (min N0 cap)).countP (fun r ↦ decide (V0srv r ≤ t)) +
          fbDirectDepCount cap buf N0 V0srv V0buf μ V t +
          fbPromDepCount cap buf N0 V0srv V0buf μ V t ∧
      (fbBufCount cap buf N0 V0srv V0buf μ V t : ℝ) =
        ((N0 - cap : ℕ) : ℝ) + (fbBufAdmCount cap buf N0 V0srv V0buf μ V t : ℝ) -
          (fbPromCount cap buf N0 V0srv V0buf μ V t : ℝ) := by
  let st := fbStateAt cap buf N0 V0srv V0buf μ V t
  have hdone : fbStepIsDone μ false t st = true :=
    (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
      (strict := false) (bound := t) (T := t) ht
      (fun x hx ↦ by rw [fbCmp_false, decide_eq_true_eq] at hx; exact hx)
      (fbFuel N0 μ t) le_rfl).1
  have hact_gt : ∀ p ∈ st.active, t < p.1 := fun p hp ↦ by
    have hf := (fbStepIsDone_iff.mp hdone).1 p hp
    rw [fbCmp_false, decide_eq_false_iff_not, not_le] at hf
    exact hf
  have hdep_le : ∀ e ∈ st.depLog, e.time ≤ t := fun e he ↦ by
    have ht_e := (fbRunSteps_log_cmp (cap := cap) (buf := buf) (N0 := N0)
      V0srv V0buf μ V false t (fbFuel N0 μ t)).1 e he
    rw [fbCmp_false, decide_eq_true_eq] at ht_e
    exact ht_e
  obtain ⟨hp1, hp2, hp3⟩ := fbRunSteps_conservation_perm (cap := cap) (buf := buf) (N0 := N0)
    V0srv V0buf μ V false t (fbFuel N0 μ t)
  have hmem_act {k : ActiveKind} {p : ℝ × ActiveKind} (hp : p ∈ fbActiveTag k st.active) :
      t < p.1 := hact_gt p (List.mem_filter.mp hp).1
  have hmem_dep {k : ActiveKind} {p : ℝ × ActiveKind} (hp : p ∈ fbDepTag k st.depLog) :
      p.1 ≤ t := by
    simp only [fbDepTag, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨e, he, rfl⟩
    exact hdep_le e he.1
  have hs1 := perm_split_count hp1 (fun _ hp ↦ hmem_act hp) (fun _ hp ↦ hmem_dep hp)
  have hs2 := perm_split_count hp2 (fun _ hp ↦ hmem_act hp) (fun _ hp ↦ hmem_dep hp)
  have hs3 := perm_split_count hp3 (fun _ hp ↦ hmem_act hp) (fun _ hp ↦ hmem_dep hp)
  have hdep_len (k : ActiveKind) :
      (fbDepTag k st.depLog).length = (st.depLog.filter (fun e ↦ e.kind == k)).length := by
    simp [fbDepTag]
  simp_rw [List.countP_map] at hs1 hs2 hs3
  simp only [Function.comp_def] at hs1 hs2 hs3
  have hinv := fbRunSteps_inv (cap := cap) (buf := buf) hN0 V0srv V0buf μ V false t
    (fbFuel N0 μ t)
  refine ⟨?_, ?_, ?_⟩
  · have hlen := list_length_eq_sum_three_filter Prod.snd st.active
    change st.active.length = _ at hlen
    rw [fbSrvCount_def, hlen]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hs1.1 hs2.1) hs3.1
  · have hlen := list_length_eq_sum_three_filter FBDepRec.kind st.depLog
    change st.depLog.length = _ at hlen
    rw [fbDepCount_def, hlen, ← hdep_len .init, ← hdep_len .direct, ← hdep_len .promoted]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hs1.2 hs2.2) hs3.2
  · have hwb := hinv.wait_bal
    have hnat : (fbBufCount cap buf N0 V0srv V0buf μ V t : ℝ) +
        (fbPromCount cap buf N0 V0srv V0buf μ V t : ℝ) =
        ((N0 - cap : ℕ) : ℝ) + (fbBufAdmCount cap buf N0 V0srv V0buf μ V t : ℝ) := by
      exact_mod_cast hwb
    linarith

private lemma fbRunSteps_active_depLog_pos {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    (hV0srv_pos : ∀ r < min N0 cap, 0 < V0srv r) (hV0buf_pos : ∀ r, 0 < V0buf r)
    {μ : Measure ℝ} (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) (hV_pos : ∀ i, 0 < V i)
    (strict : Bool) (bound : ℝ) (k : ℕ) :
    (∀ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).active, 0 < p.1) ∧
      (∀ e ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).depLog, 0 < e.time) := by
  induction k with
  | zero =>
    refine ⟨fun p hp ↦ ?_, fun e he ↦ by simp [fbRunSteps_zero, fbInitState_def] at he⟩
    simp only [fbRunSteps_zero, fbInitState_def, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨r, hr, rfl⟩
    exact hV0srv_pos r hr
  | succ k ih =>
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨_, heq⟩ | ⟨m, rest, hmin, _, _, heq⟩ | ⟨ta, hfi, hta, _, _, heq⟩
    · simpa [fbRunSteps_succ, heq] using ih
    · have hm_pos : 0 < m.1 := ih.1 m ((extractMinEntry_perm hmin).symm.subset (by simp))
      have hrest_pos : ∀ p ∈ rest, 0 < p.1 := fun p hp ↦
        ih.1 p ((extractMinEntry_perm hmin).symm.subset (by simp [hp]))
      rw [fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting with
      | nil =>
        refine ⟨by simpa [fbDoDeparture_def, hwait] using hrest_pos, fun e he ↦ ?_⟩
        simp only [fbDoDeparture_def, hwait, List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ hm_pos) (ih.2 e)
      | cons c cs =>
        have hcv : 0 < custSvc V0buf V c := by
          cases c with | init r => exact hV0buf_pos r | arr i => exact hV_pos i
        refine ⟨fun p hp ↦ ?_, fun e he ↦ ?_⟩
        · simp only [fbDoDeparture_def, hwait, List.mem_cons] at hp
          exact hp.elim (fun h ↦ h ▸ by linarith) (hrest_pos p)
        · simp only [fbDoDeparture_def, hwait, List.mem_cons] at he
          exact he.elim (fun h ↦ h ▸ hm_pos) (ih.2 e)
    · have hta_pos : 0 < ta := hta ▸ ENNReal.toReal_pos (countingJumpTime_pos hfin _).ne' hfi
      rw [fbRunSteps_succ, heq]
      simp only [fbDoArrival_def]
      split_ifs
      · refine ⟨fun p hp ↦ ?_, ih.2⟩
        simp only [List.mem_cons] at hp
        exact hp.elim (fun h ↦ h ▸ by
          linarith [hV_pos (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr]) (ih.1 p)
      · exact ih
      · exact ih

private lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    change _ = ∑ i : Fin (xs.length + 1), f (x :: xs)[i]
    rw [Fin.sum_univ_succ, ih]
    rfl

/-- Integration-by-parts identity for `Y_t^{n,D}` (`\label{eq:YDid}`):
`∑_{e ∈ depLog(T), e.prom ∧ e.time ≤ t} cdf G (t - e.time) =
  ∫ u in Ioc 0 t, g (t - u) * (fbPromCount ... u : ℝ) du`. -/
theorem fbProm_cdf_sum_eq_integral {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    (hV0srv_pos : ∀ r < min N0 cap, 0 < V0srv r) (hV0buf_pos : ∀ r, 0 < V0buf r)
    {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) (hV_pos : ∀ i, 0 < V i)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (((fbStateAt cap buf N0 V0srv V0buf μ V T).depLog.filter
        (fun e ↦ e.prom && fbCmp false e.time t)).map
        (fun e ↦ (cdf G (t - e.time) : ℝ))).sum =
      ∫ u in Ioc 0 t, g (t - u) * (fbPromCount cap buf N0 V0srv V0buf μ V u : ℝ) := by
  have hlog_pos : ∀ e ∈ (fbStateAt cap buf N0 V0srv V0buf μ V T).depLog, 0 < e.time :=
    (fbRunSteps_active_depLog_pos V0srv V0buf hV0srv_pos hV0buf_pos hfin V hV_pos
      false T (fbFuel N0 μ T)).2
  let l := (fbStateAt cap buf N0 V0srv V0buf μ V T).depLog.filter
    (fun e ↦ e.prom && fbCmp false e.time t)
  have hl_pos : ∀ e ∈ l, 0 < e.time ∧ e.time ≤ t := fun e he ↦ by
    have hm := List.mem_filter.mp he
    simp only [Bool.and_eq_true, fbCmp_false, decide_eq_true_eq] at hm
    exact ⟨hlog_pos e hm.1, hm.2.2⟩
  have hprom_eq (u : ℝ) (hu : u ∈ Ioc 0 t) :
      (fbPromCount cap buf N0 V0srv V0buf μ V u : ℝ) =
        (l.map fun e ↦ if e.time ≤ u then (1 : ℝ) else 0).sum := by
    have hpref := (fbStateAt_prefix (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
      hV0buf_pos hV_pos hu.1.le (hu.2.trans htT)).1
    rw [fbPromCount_def, hpref, List.countP_filter]
    have hfilt_eq :
        ((fbStateAt cap buf N0 V0srv V0buf μ V T).depLog.filter
            (fun e ↦ e.prom && fbCmp false e.time u)).length =
          (l.filter (fun e ↦ fbCmp false e.time u)).length := by
      dsimp only [l]
      rw [List.filter_filter]
      congr 1; refine List.filter_congr fun e _ ↦ ?_
      cases e.prom <;> simp only [Bool.true_and, Bool.false_and, Bool.and_false, fbCmp_false]
      by_cases htu : e.time ≤ u
      · simp [htu, htu.trans hu.2]
      · simp [htu]
    simp only [List.countP_eq_length_filter] at *
    rw [hfilt_eq]
    clear hfilt_eq hpref
    simp only [fbCmp_false]
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hxu : x.time ≤ u
      · simp [hxu, ih, add_comm]
      · simp [hxu, ih]
  have hg_int : IntegrableOn (fun u ↦ g (t - u)) (Ioc 0 t) volume := by
    have hii : IntervalIntegrable g volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hG.integrableOn_Ioc t)
    have hsub : IntervalIntegrable (fun u ↦ g (t - u)) volume 0 t := by
      simpa using (hii.comp_sub_left t).symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hsub
  let term : Fin l.length → ℝ → ℝ := fun i u ↦ g (t - u) * if l[i].time ≤ u then (1 : ℝ) else 0
  have hterm_int (i : Fin l.length) : IntegrableOn (term i) (Ioc 0 t) volume :=
    hg_int.mono' ((hG.2.1.comp (measurable_const.sub measurable_id)).mul
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        dsimp only [term]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.1 _)]
        split_ifs <;> simp [hG.1 _])
  have hsum_congr : (∫ u in Ioc 0 t, g (t - u) * (fbPromCount cap buf N0 V0srv V0buf μ V u : ℝ)) =
      ∫ u in Ioc 0 t, ∑ i : Fin l.length, term i u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [hprom_eq u hu, list_map_sum_eq_fin_sum, Finset.mul_sum]
  have heach (i : Fin l.length) :
      (∫ u in Ioc 0 t, term i u) = (cdf G (t - l[i].time) : ℝ) := by
    obtain ⟨hpos, hle⟩ := hl_pos l[i] (List.getElem_mem i.isLt)
    rw [hG.cdf_eq_integral (sub_nonneg.mpr hle)]
    have hcongr : (∫ u in Ioc 0 t, term i u) = ∫ u in Icc l[i].time t, g (t - u) := by
      have hsub : Icc l[i].time t ⊆ Ioc 0 t := fun u hu ↦ ⟨hpos.trans_le hu.1, hu.2⟩
      have hfun : ∀ u ∈ Ioc 0 t,
          term i u = (Icc l[i].time t).indicator (fun u ↦ g (t - u)) u := fun u hu ↦ by
        dsimp only [term]
        by_cases hiu : l[i].time ≤ u
        · simp only [hiu, ↓reduceIte, mul_one,
            Set.indicator_of_mem (show u ∈ Icc l[i].time t from ⟨hiu, hu.2⟩)]
        · simp only [hiu, ↓reduceIte, mul_zero,
            Set.indicator_of_notMem (show u ∉ Icc l[i].time t from fun h ↦ hiu h.1)]
      rw [setIntegral_congr_fun measurableSet_Ioc hfun,
        setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub]
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hle),
      intervalIntegral.integral_comp_sub_left g t]
    simp
  rw [hsum_congr, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [heach]
  exact list_map_sum_eq_fin_sum l fun e ↦ (cdf G (t - e.time) : ℝ)

end ConservationAndDecomposition

end Papers.arxiv_2511_07650

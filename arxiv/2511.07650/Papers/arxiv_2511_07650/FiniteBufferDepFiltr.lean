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

public import Papers.arxiv_2511_07650.FiniteBufferDepStep

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-!
# Finite-Buffer Queue Step-Filtration Martingale for Buffer Promotions

Defines the observation filtration `fbDepFiltr` that reveals initial system data, the arrival
point process, and each customer's service time only at the discrete event step when that
customer enters service, and proves that the compensated promotion departure residual
`promMartProc` is a discrete-time martingale (`fbDepStep_martingale`, `arXiv:2511.07650v2`,
Section 4.3).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_07650

section ObservationDomainAndFiltration

/-- Observation domain combining baseline `(N0, V0srv, A)` with combined service times on
`ℕ ⊕ ℕ`. -/
abbrev DepObsDom := (ℕ × (ℕ → ℝ) × Measure ℝ) × (ℕ ⊕ ℕ → ℝ)

/-- Initial buffer service times extracted from `W : ℕ ⊕ ℕ → ℝ`. -/
def depV0buf (W : ℕ ⊕ ℕ → ℝ) : ℕ → ℝ := fun r ↦ W (.inl r)

/-- Post-arrival service times extracted from `W : ℕ ⊕ ℕ → ℝ`. -/
def depV (W : ℕ ⊕ ℕ → ℝ) : ℕ → ℝ := fun i ↦ W (.inr i)

theorem combSvc_depV0buf_depV (W : ℕ ⊕ ℕ → ℝ) : combSvc (depV0buf W) (depV W) = W := by
  funext j
  cases j <;> rfl

theorem depV0buf_combSvc (V0buf V : ℕ → ℝ) : depV0buf (combSvc V0buf V) = V0buf := rfl

theorem depV_combSvc (V0buf V : ℕ → ℝ) : depV (combSvc V0buf V) = V := rfl

/-- Observation mask on `DepObsDom` revealing only service times in `fbUsedSteps ... k`. -/
def depObsMap (cap buf : ℕ) (t : ℝ) (k : ℕ) (x : DepObsDom) : DepObsDom :=
  let used := fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k
  (x.1, fun j ↦ if j ∈ used then x.2 j else 0)

/-- Observation map at step `k` on the underlying probability space `Ω`. -/
def depObs {Ω : Type*} (cap buf : ℕ) (t : ℝ) (N0 : Ω → ℕ) (V0srv V0buf : ℕ → Ω → ℝ)
    (A : Ω → Measure ℝ) (V : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : DepObsDom :=
  depObsMap cap buf t k
    ((N0 ω, fun r ↦ V0srv r ω, A ω), combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω))

private def activeEncF (p : ℝ × ActiveKind) : ℝ × ℕ :=
  (p.1, match p.2 with | .init => 0 | .direct => 1 | .promoted => 2)

private def activeDecF (p : ℝ × ℕ) : ℝ × ActiveKind :=
  (p.1, match p.2 with | 0 => .init | 1 => .direct | _ => .promoted)

private lemma activeDecF_activeEncF (p : ℝ × ActiveKind) : activeDecF (activeEncF p) = p := by
  rcases p with ⟨t, k⟩; cases k <;> rfl

private def custEncF : BufCust → ℕ
  | .init r => 2 * r
  | .arr i => 2 * i + 1

private def custDecF (n : ℕ) : BufCust :=
  if n % 2 = 0 then .init (n / 2) else .arr (n / 2)

private lemma custDecF_custEncF (c : BufCust) : custDecF (custEncF c) = c := by
  cases c with
  | init r => simp [custEncF, custDecF]
  | arr i => simp [custEncF, custDecF]; omega

private def depEncF (e : FBDepRec) : (ℝ × ℝ) × ℕ :=
  ((e.time, e.promSvc),
    Nat.pair (match e.kind with | .init => 0 | .direct => 1 | .promoted => 2)
      (Nat.pair (if e.prom then 1 else 0)
        (match e.promCust with | none => 0 | some c => custEncF c + 1)))

private def depPromFromEncF (x : (ℝ × ℝ) × ℕ) : Bool :=
  (x.2.unpair.2.unpair.1 == 1)

private lemma depPromFromEncF_depEncF (e : FBDepRec) : depPromFromEncF (depEncF e) = e.prom := by
  cases hp : e.prom <;> simp [depEncF, depPromFromEncF, hp]

private def ListMeasF {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    (e : α → β) (l : Ω → List α) : Prop :=
  Measurable (fun ω ↦ (l ω).length) ∧
    ∀ i : ℕ, Measurable fun ω ↦ ((l ω)[i]?.map e).getD default

private lemma measurable_of_part_nat {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {h : Ω → ℕ} (hh : Measurable h) (φ : Ω → β) (ψ : ℕ → Ω → β)
    (hψ : ∀ n, Measurable (ψ n)) (heq : ∀ n ω, h ω = n → φ ω = ψ n ω) :
    Measurable φ := by
  intro s hs
  have hpre : φ ⁻¹' s = ⋃ n : ℕ, {ω | h ω = n} ∩ (ψ n ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hφ ↦ ⟨h ω, rfl, heq (h ω) ω rfl ▸ hφ⟩,
      fun ⟨n, hn, hψn⟩ ↦ (heq n ω hn).symm ▸ hψn⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hh (measurableSet_singleton n)).inter (hψ n hs)

private lemma listMeasF_of_part_nat {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Inhabited β] {e : α → β} {h : Ω → ℕ} (hh : Measurable h) (l : Ω → List α)
    (g : ℕ → Ω → List α) (hg : ∀ n, ListMeasF e (g n)) (heq : ∀ n ω, h ω = n → l ω = g n ω) :
    ListMeasF e l :=
  ⟨measurable_of_part_nat hh _ (fun n ω ↦ (g n ω).length) (fun n ↦ (hg n).1)
      fun n ω hn ↦ by rw [heq n ω hn],
    fun i ↦ measurable_of_part_nat hh _ (fun n ω ↦ ((g n ω)[i]?.map e).getD default)
      (fun n ↦ (hg n).2 i) fun n ω hn ↦ by rw [heq n ω hn]⟩

private lemma listMeasF_nil {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    (e : α → β) : ListMeasF e (fun _ : Ω ↦ ([] : List α)) :=
  ⟨measurable_const, fun _ ↦ measurable_const⟩

private lemma listMeasF_cons {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {x : Ω → α} {xs : Ω → List α} (hx : Measurable fun ω ↦ e (x ω))
    (hxs : ListMeasF e xs) : ListMeasF e (fun ω ↦ x ω :: xs ω) := by
  refine ⟨hxs.1.add_const 1, fun i ↦ ?_⟩
  cases i with
  | zero => simpa using hx
  | succ i => simpa using hxs.2 i

private lemma listMeasF_tail {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {l tl : Ω → List α} (hl : ListMeasF e l)
    (htl : ∀ ω, tl ω = match l ω with | [] => [] | _ :: cs => cs) :
    ListMeasF e tl := by
  refine ⟨?_, fun i ↦ ?_⟩
  · have heq : (fun ω ↦ (tl ω).length) = fun ω ↦ (l ω).length - 1 := by
      ext ω; rw [htl ω]; cases l ω <;> simp
    rw [heq]; exact hl.1.sub_const 1
  · have heq : (fun ω ↦ ((tl ω)[i]?.map e).getD default) =
        fun ω ↦ ((l ω)[i + 1]?.map e).getD default := by
      ext ω; rw [htl ω]; cases l ω <;> simp
    rw [heq]; exact hl.2 (i + 1)

private lemma listMeasF_snoc {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {xs : Ω → List α} {x : Ω → α} (hxs : ListMeasF e xs)
    (hx : Measurable fun ω ↦ e (x ω)) : ListMeasF e (fun ω ↦ xs ω ++ [x ω]) := by
  refine ⟨by simpa using hxs.1.add_const 1, fun i ↦ ?_⟩
  have heq : (fun ω ↦ (((xs ω ++ [x ω])[i]?.map e).getD default)) = fun ω ↦
      if i < (xs ω).length then ((xs ω)[i]?.map e).getD default
      else if i = (xs ω).length then e (x ω) else default := by
    ext ω
    by_cases h1 : i < (xs ω).length
    · rw [List.getElem?_append_left h1]; simp [h1]
    · have hge : (xs ω).length ≤ i := not_lt.mp h1
      rw [List.getElem?_append_right hge]
      by_cases h2 : i = (xs ω).length
      · subst h2; simp
      · have hn : ([x ω] : List α)[i - (xs ω).length]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [h1, h2, hn]
  rw [heq]
  exact (hxs.2 i).ite (measurableSet_lt measurable_const hxs.1)
    (hx.ite (measurableSet_eq_fun measurable_const hxs.1) measurable_const)

private lemma listMeasF_ite {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {S : Set Ω} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {l₁ l₂ : Ω → List α} (h1 : ListMeasF e l₁) (h2 : ListMeasF e l₂) :
    ListMeasF e (fun ω ↦ if ω ∈ S then l₁ ω else l₂ ω) := by
  have hlen : (fun ω ↦ (if ω ∈ S then l₁ ω else l₂ ω).length) =
      fun ω ↦ if ω ∈ S then (l₁ ω).length else (l₂ ω).length := by ext ω; split_ifs <;> rfl
  refine ⟨hlen ▸ h1.1.ite hS h2.1, fun i ↦ ?_⟩
  have heq : (fun ω ↦ (((if ω ∈ S then l₁ ω else l₂ ω)[i]?.map e).getD default)) =
      fun ω ↦ if ω ∈ S then ((l₁ ω)[i]?.map e).getD default
        else ((l₂ ω)[i]?.map e).getD default := by
    ext ω; split_ifs <;> rfl
  rw [heq]; exact (h1.2 i).ite hS (h2.2 i)

private lemma listMeasF_map_sum {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Inhabited β] {e : α → β} {l : Ω → List α} (hl : ListMeasF e l)
    {φ : β → ℝ} (hφ : Measurable φ) :
    Measurable fun ω ↦ ((l ω).map (fun x ↦ φ (e x))).sum := by
  let ψ (n : ℕ) (ω : Ω) : ℝ :=
    ∑ i ∈ Finset.range n, φ (((l ω)[i]?.map e).getD default)
  refine measurable_of_part_nat hl.1 _ ψ (fun n ↦ ?_) fun n ω hn ↦ ?_
  · exact Finset.measurable_sum _ fun i _ ↦ hφ.comp (hl.2 i)
  · dsimp only [ψ]; clear ψ
    have heq : ∀ xs : List α, (xs.map (fun x ↦ φ (e x))).sum =
        ∑ i ∈ Finset.range xs.length, φ ((xs[i]?.map e).getD default) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
        simp [add_comm]
    rw [heq (l ω), hn]

private lemma measurable_extractMinF {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (m : ℕ) (g : Fin (m + 1) → Ω → ℝ × ActiveKind),
      (∀ i, Measurable fun ω ↦ activeEncF (g i ω)) →
      ∃ (minE : Ω → ℝ × ActiveKind) (rest : Ω → List (ℝ × ActiveKind)),
        (∀ ω, extractMinEntry (List.ofFn fun i ↦ g i ω) = some (minE ω, rest ω)) ∧
        Measurable (fun ω ↦ activeEncF (minE ω)) ∧
        (∀ ω, (rest ω).length = m) ∧
        ListMeasF activeEncF rest
  | 0, g, hg => by
    refine ⟨fun ω ↦ g 0 ω, fun _ ↦ [], fun ω ↦ ?_, hg 0, fun _ ↦ rfl, listMeasF_nil activeEncF⟩
    simp
  | m + 1, g, hg => by
    let g' : Fin (m + 1) → Ω → ℝ × ActiveKind := fun i ↦ g i.succ
    obtain ⟨minE', rest', hex', hmin', hlen', hrest'⟩ :=
      measurable_extractMinF m g' fun i ↦ hg i.succ
    let S : Set Ω := {ω | (g 0 ω).1 ≤ (minE' ω).1}
    have hS : MeasurableSet S := measurableSet_le
      ((measurable_fst : Measurable (Prod.fst : ℝ × ℕ → ℝ)).comp (hg 0))
      ((measurable_fst : Measurable (Prod.fst : ℝ × ℕ → ℝ)).comp hmin')
    let minE : Ω → ℝ × ActiveKind := fun ω ↦ if ω ∈ S then g 0 ω else minE' ω
    let rest : Ω → List (ℝ × ActiveKind) := fun ω ↦
      if ω ∈ S then minE' ω :: rest' ω else g 0 ω :: rest' ω
    refine ⟨minE, rest, fun ω ↦ ?_, ?_, fun ω ↦ ?_, ?_⟩
    · rw [List.ofFn_succ]
      change extractMinEntry (g 0 ω :: List.ofFn fun i : Fin (m + 1) ↦ g' i ω) = _
      have hne : ∃ a as, (List.ofFn fun i : Fin (m + 1) ↦ g' i ω) = a :: as := by
        cases hl : List.ofFn (fun i : Fin (m + 1) ↦ g' i ω) with
        | nil => have := congrArg List.length hl; simp at this
        | cons a as => exact ⟨a, as, rfl⟩
      rcases hne with ⟨a, as, has⟩
      rw [has, extractMinEntry_cons_cons]
      have hex_ω := hex' ω
      rw [has] at hex_ω
      rw [hex_ω]
      dsimp only [minE, rest]
      by_cases hω : ω ∈ S
      · have hω' : (g 0 ω).1 ≤ (minE' ω).1 := hω
        simp only [hω, hω', ↓reduceIte]
      · have hω' : ¬(g 0 ω).1 ≤ (minE' ω).1 := hω
        simp only [hω, hω', ↓reduceIte]
    · have heq : (fun ω ↦ activeEncF (minE ω)) =
          fun ω ↦ if ω ∈ S then activeEncF (g 0 ω) else activeEncF (minE' ω) := by
        funext ω; by_cases hω : ω ∈ S <;> simp only [minE, hω, ↓reduceIte]
      rw [heq]; exact (hg 0).ite hS hmin'
    · dsimp only [rest]; split_ifs <;> simp [hlen' ω]
    · exact listMeasF_ite hS (listMeasF_cons hmin' hrest') (listMeasF_cons (hg 0) hrest')

private structure DepStepMeas (f : DepObsDom → FBState) (u : DepObsDom → Finset (ℕ ⊕ ℕ)) :
    Prop where
  active : ListMeasF activeEncF (fun x ↦ (f x).active)
  waiting : ListMeasF custEncF (fun x ↦ (f x).waiting)
  nextArr : Measurable (fun x ↦ (f x).nextArr)
  depLog : ListMeasF depEncF (fun x ↦ (f x).depLog)
  used : Measurable u

private lemma depStepMeas_ite {S : Set DepObsDom} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {f₁ f₂ : DepObsDom → FBState} {u₁ u₂ : DepObsDom → Finset (ℕ ⊕ ℕ)}
    (h1 : DepStepMeas f₁ u₁) (h2 : DepStepMeas f₂ u₂) :
    DepStepMeas (fun x ↦ if x ∈ S then f₁ x else f₂ x) (fun x ↦ if x ∈ S then u₁ x else u₂ x) := by
  have hna : (fun x ↦ (if x ∈ S then f₁ x else f₂ x).nextArr) =
      fun x ↦ if x ∈ S then (f₁ x).nextArr else (f₂ x).nextArr := by ext x; split_ifs <;> rfl
  refine ⟨?_, ?_, hna ▸ h1.nextArr.ite hS h2.nextArr, ?_, h1.used.ite hS h2.used⟩
  · simpa only [apply_ite FBState.active] using listMeasF_ite hS h1.active h2.active
  · simpa only [apply_ite FBState.waiting] using listMeasF_ite hS h1.waiting h2.waiting
  · simpa only [apply_ite FBState.depLog] using listMeasF_ite hS h1.depLog h2.depLog

private lemma depStepMeas_of_part_nat {h : DepObsDom → ℕ} (hh : Measurable h)
    (f : DepObsDom → FBState) (u : DepObsDom → Finset (ℕ ⊕ ℕ))
    (g : ℕ → DepObsDom → FBState) (v : ℕ → DepObsDom → Finset (ℕ ⊕ ℕ))
    (hg : ∀ n, DepStepMeas (g n) (v n))
    (heq : ∀ n x, h x = n → f x = g n x ∧ u x = v n x) :
    DepStepMeas f u :=
  ⟨listMeasF_of_part_nat hh _ (fun n x ↦ (g n x).active) (fun n ↦ (hg n).active)
      fun n x hn ↦ by rw [(heq n x hn).1],
    listMeasF_of_part_nat hh _ (fun n x ↦ (g n x).waiting) (fun n ↦ (hg n).waiting)
      fun n x hn ↦ by rw [(heq n x hn).1],
    measurable_of_part_nat hh _ (fun n x ↦ (g n x).nextArr) (fun n ↦ (hg n).nextArr)
      fun n x hn ↦ by rw [(heq n x hn).1],
    listMeasF_of_part_nat hh _ (fun n x ↦ (g n x).depLog) (fun n ↦ (hg n).depLog)
      fun n x hn ↦ by rw [(heq n x hn).1],
    measurable_of_part_nat hh _ v (fun n ↦ (hg n).used) fun n x hn ↦ (heq n x hn).2⟩

private lemma fbInitState_eqF (cap N0 : ℕ) (V0srv : ℕ → ℝ) :
    fbInitState cap N0 V0srv =
      { active := (List.range (min N0 cap)).map fun k ↦ (V0srv k, .init)
        waiting := (List.range (N0 - cap)).map BufCust.init
        nextArr := 0, initDep := 0, directDep := 0, promDep := 0
        directAdm := [], bufAdm := [], blocked := [], depLog := [] } := rfl

private lemma fbCmp_false_eqF (x b : ℝ) : fbCmp false x b = decide (x ≤ b) := rfl

private lemma fbDoDeparture_nil_eqF (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (hw : st.waiting = []) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := rest
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, false, none, 0⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

private lemma fbDoDeparture_cons_eqF (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (c : BufCust) (cs : List BufCust) (hw : st.waiting = c :: cs) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := (d + custSvc V0buf V c, .promoted) :: rest
        waiting := cs
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, true, some c, custSvc V0buf V c⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

private lemma fbDoArrival_eqF (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) :
    fbDoArrival cap buf V st ta =
      if st.active.length < cap then
        { st with
          active := (ta + V st.nextArr, .direct) :: st.active, nextArr := st.nextArr + 1,
          directAdm := (st.nextArr, ta) :: st.directAdm }
      else if st.waiting.length < buf then
        { st with
          waiting := st.waiting ++ [.arr st.nextArr], nextArr := st.nextArr + 1,
          bufAdm := (st.nextArr, ta) :: st.bufAdm }
      else
        { st with nextArr := st.nextArr + 1, blocked := (st.nextArr, ta) :: st.blocked } := rfl

private lemma fbRunSteps_zero_eqF (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) :
    fbRunSteps cap buf N0 V0srv V0buf μ V strict bound 0 = fbInitState cap N0 V0srv := rfl

private lemma fbRunSteps_succ_eqF (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1) =
      let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
      let depOpt := extractMinEntry st.active
      let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
        else some (countingJumpTime μ st.nextArr).toReal
      match depOpt, arrOpt with
      | none, none => st
      | some (m, rest), none =>
        if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
      | none, some ta =>
        if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st
      | some (m, rest), some ta =>
        if m.1 < ta then
          if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
        else
          if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st := rfl

private lemma depStepMeas_run (cap buf : ℕ) (t : ℝ) (k : ℕ) :
    DepStepMeas
      (fun x : DepObsDom ↦ fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2)
        false t k)
      (fun x : DepObsDom ↦ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2)
        false t k) := by
  have hN0 : Measurable fun x : DepObsDom ↦ x.1.1 := measurable_fst.comp measurable_fst
  have hV0srv (r : ℕ) : Measurable fun x : DepObsDom ↦ x.1.2.1 r :=
    (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) r).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hV0buf (r : ℕ) : Measurable fun x : DepObsDom ↦ depV0buf x.2 r :=
    (measurable_pi_apply (X := fun _ : ℕ ⊕ ℕ ↦ ℝ) (.inl r)).comp measurable_snd
  have hA : Measurable fun x : DepObsDom ↦ x.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hV (i : ℕ) : Measurable fun x : DepObsDom ↦ depV x.2 i :=
    (measurable_pi_apply (X := fun _ : ℕ ⊕ ℕ ↦ ℝ) (.inr i)).comp measurable_snd
  induction k with
  | zero =>
    refine ⟨⟨?_, fun i ↦ ?_⟩, ⟨?_, fun i ↦ ?_⟩, measurable_const, listMeasF_nil depEncF,
      measurable_const⟩
    · simp_rw [fbRunSteps_zero_eqF, fbInitState_eqF]
      simpa using hN0.min measurable_const
    · have heq : (fun x : DepObsDom ↦ (((fbInitState cap x.1.1 x.1.2.1).active[i]?.map
            activeEncF).getD default)) =
          fun x ↦ if i < min x.1.1 cap then (x.1.2.1 i, 0) else default := by
        funext x
        rw [fbInitState_eqF]
        by_cases hi : i < min x.1.1 cap
        · rw [List.getElem?_eq_getElem (by simp [hi])]
          simp [activeEncF, hi]
        · rw [List.getElem?_eq_none (by simp; omega)]
          simp [hi]
      simp_rw [fbRunSteps_zero_eqF, heq]
      exact ((hV0srv i).prodMk measurable_const).ite
        (measurableSet_lt measurable_const (hN0.min measurable_const)) measurable_const
    · simp_rw [fbRunSteps_zero_eqF, fbInitState_eqF]
      simpa using hN0.sub_const cap
    · have heq : (fun x : DepObsDom ↦ (((fbInitState cap x.1.1 x.1.2.1).waiting[i]?.map
            custEncF).getD default)) =
          fun x ↦ if i < x.1.1 - cap then custEncF (.init i) else default := by
        funext x
        rw [fbInitState_eqF]
        by_cases hi : i < x.1.1 - cap
        · rw [List.getElem?_eq_getElem (by simp [hi])]
          simp [hi]
        · rw [List.getElem?_eq_none (by simp; omega)]
          simp [hi]
      simp_rw [fbRunSteps_zero_eqF, heq]
      exact measurable_const.ite
        (measurableSet_lt measurable_const (hN0.sub_const cap)) measurable_const
  | succ k ih =>
    let st : DepObsDom → FBState := fun x ↦
      fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k
    let u : DepObsDom → Finset (ℕ ⊕ ℕ) := fun x ↦
      fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k
    have hT : Measurable fun x ↦ countingJumpTime x.1.2.2 (st x).nextArr :=
      measurable_of_part_nat ih.nextArr _ (fun i x ↦ countingJumpTime x.1.2.2 i)
        (fun i ↦ (measurable_countingJumpTime i).comp hA) fun i x hi ↦ by rw [hi]
    have hTr : Measurable fun x ↦ (countingJumpTime x.1.2.2 (st x).nextArr).toReal :=
      ENNReal.measurable_toReal.comp hT
    have hS_top : MeasurableSet {x | countingJumpTime x.1.2.2 (st x).nextArr = ∞} :=
      measurableSet_eq_fun hT measurable_const
    have hS_ta : MeasurableSet {x | (countingJumpTime x.1.2.2 (st x).nextArr).toReal ≤ t} :=
      measurableSet_le hTr measurable_const
    have hVi : Measurable fun x ↦ depV x.2 (st x).nextArr :=
      measurable_of_part_nat ih.nextArr _ (fun i x ↦ depV x.2 i) hV fun i x hi ↦ by rw [hi]
    have hcap : MeasurableSet {x | (st x).active.length < cap} :=
      measurableSet_lt ih.active.1 measurable_const
    have hbuf : MeasurableSet {x | (st x).waiting.length < buf} :=
      measurableSet_lt ih.waiting.1 measurable_const
    let arrSt : DepObsDom → FBState := fun x ↦
      fbDoArrival cap buf (depV x.2) (st x) (countingJumpTime x.1.2.2 (st x).nextArr).toReal
    let arrU : DepObsDom → Finset (ℕ ⊕ ℕ) := fun x ↦
      if (st x).active.length < cap then insert (.inr (st x).nextArr) (u x) else u x
    have harr_meas : DepStepMeas arrSt arrU := by
      let g1 : DepObsDom → FBState := fun x ↦
        { st x with
          active := ((countingJumpTime x.1.2.2 (st x).nextArr).toReal +
            depV x.2 (st x).nextArr, .direct) :: (st x).active
          nextArr := (st x).nextArr + 1
          directAdm := ((st x).nextArr,
            (countingJumpTime x.1.2.2 (st x).nextArr).toReal) :: (st x).directAdm }
      let g2 : DepObsDom → FBState := fun x ↦
        { st x with
          waiting := (st x).waiting ++ [.arr (st x).nextArr]
          nextArr := (st x).nextArr + 1
          bufAdm := ((st x).nextArr,
            (countingJumpTime x.1.2.2 (st x).nextArr).toReal) :: (st x).bufAdm }
      let g3 : DepObsDom → FBState := fun x ↦
        { st x with
          nextArr := (st x).nextArr + 1
          blocked := ((st x).nextArr,
            (countingJumpTime x.1.2.2 (st x).nextArr).toReal) :: (st x).blocked }
      have hg1 : DepStepMeas g1 (fun x ↦ insert (.inr (st x).nextArr) (u x)) :=
        ⟨listMeasF_cons ((hTr.add hVi).prodMk measurable_const) ih.active, ih.waiting,
          ih.nextArr.add_const 1, ih.depLog,
          (Measurable.of_discrete
            (f := fun p : ℕ × Finset (ℕ ⊕ ℕ) ↦ insert (Sum.inr p.1) p.2)).comp
            (ih.nextArr.prodMk ih.used)⟩
      have hg2 : DepStepMeas g2 u :=
        ⟨ih.active,
          listMeasF_snoc ih.waiting
            ((Measurable.of_discrete (f := fun n : ℕ ↦ custEncF (.arr n))).comp ih.nextArr),
          ih.nextArr.add_const 1, ih.depLog, ih.used⟩
      have hg3 : DepStepMeas g3 u :=
        ⟨ih.active, ih.waiting, ih.nextArr.add_const 1, ih.depLog, ih.used⟩
      have heq : arrSt = fun x ↦
          if x ∈ {x | (st x).active.length < cap} then g1 x
          else if x ∈ {x | (st x).waiting.length < buf} then g2 x else g3 x := by
        ext x; dsimp only [arrSt, g1, g2, g3]; rw [fbDoArrival_eqF]
        by_cases h1 : x ∈ {x | (st x).active.length < cap}
        · have h1' : (st x).active.length < cap := h1; simp only [h1, h1', ↓reduceIte]
        · have h1' : ¬(st x).active.length < cap := h1
          by_cases h2 : x ∈ {x | (st x).waiting.length < buf}
          · have h2' : (st x).waiting.length < buf := h2; simp only [h1, h1', h2, h2', ↓reduceIte]
          · have h2' : ¬(st x).waiting.length < buf := h2; simp only [h1, h1', h2, h2', ↓reduceIte]
      have hg23 : DepStepMeas
          (fun x ↦ if x ∈ {x | (st x).waiting.length < buf} then g2 x else g3 x) u := by
        simpa only [ite_self] using depStepMeas_ite hbuf hg2 hg3
      rw [heq]
      exact depStepMeas_ite hcap hg1 hg23
    have activeEncF_activeDecF_opt : ∀ o : Option (ℝ × ActiveKind),
        activeEncF (activeDecF ((o.map activeEncF).getD default)) =
          (o.map activeEncF).getD default := by
      intro o
      cases o with
      | none => rfl
      | some p => rcases p with ⟨t', k'⟩; cases k' <;> rfl
    have hzero_meas : DepStepMeas
        (fun x ↦
          if x ∈ {x | countingJumpTime x.1.2.2 (st x).nextArr = ∞} then st x
          else if x ∈ {x | (countingJumpTime x.1.2.2 (st x).nextArr).toReal ≤ t} then arrSt x
          else st x)
        (fun x ↦
          if x ∈ {x | countingJumpTime x.1.2.2 (st x).nextArr = ∞} then u x
          else if x ∈ {x | (countingJumpTime x.1.2.2 (st x).nextArr).toReal ≤ t} then arrU x
          else u x) :=
      depStepMeas_ite hS_top ih (depStepMeas_ite hS_ta harr_meas ih)
    have fbUsedSteps_succ_eqF : ∀ (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
        (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ),
        fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1) =
          let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
          let used := fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound k
          let depOpt := extractMinEntry st.active
          let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
            else some (countingJumpTime μ st.nextArr).toReal
          match depOpt, arrOpt with
          | none, none => used
          | some (m, _), none =>
            if fbCmp strict m.1 bound then
              match st.waiting with | [] => used | c :: _ => insert (custKey c) used
            else used
          | none, some ta =>
            if fbCmp strict ta bound then
              if st.active.length < cap then insert (Sum.inr st.nextArr) used else used
            else used
          | some (m, _), some ta =>
            if m.1 < ta then
              if fbCmp strict m.1 bound then
                match st.waiting with | [] => used | c :: _ => insert (custKey c) used
              else used
            else
              if fbCmp strict ta bound then
                if st.active.length < cap then insert (Sum.inr st.nextArr) used else used
              else used :=
      fun _ _ _ _ _ _ _ _ _ _ ↦ rfl
    have hsucc_meas (m : ℕ) :
        ∃ (s_succ : DepObsDom → FBState) (u_succ : DepObsDom → Finset (ℕ ⊕ ℕ)),
        DepStepMeas s_succ u_succ ∧
        ∀ x : DepObsDom, (st x).active.length = m + 1 →
          fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t (k + 1) =
            s_succ x ∧
          fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t (k + 1) =
            u_succ x := by
      let g : Fin (m + 1) → DepObsDom → ℝ × ActiveKind := fun i x ↦
        activeDecF (((st x).active[i.1]?.map activeEncF).getD default)
      obtain ⟨minE, rest, hex_ofFn, hmin_m, _, hrest_m⟩ := measurable_extractMinF m g fun i ↦ by
        have hcomp : (fun x : DepObsDom ↦ activeEncF (g i x)) =
            fun x ↦ ((st x).active[i.1]?.map activeEncF).getD default := by
          funext x; exact activeEncF_activeDecF_opt _
        rw [hcomp]; exact ih.active.2 i.1
      have hd : Measurable fun x ↦ (minE x).1 :=
        (measurable_fst : Measurable (Prod.fst : ℝ × ℕ → ℝ)).comp hmin_m
      have hk : Measurable fun x ↦ match (minE x).2 with
          | .init => (0 : ℕ) | .direct => 1 | .promoted => 2 :=
        (measurable_snd : Measurable (Prod.snd : ℝ × ℕ → ℕ)).comp hmin_m
      let c0_code : DepObsDom → ℕ := fun x ↦ (((st x).waiting[0]?.map custEncF).getD default)
      have hc0_code : Measurable c0_code := ih.waiting.2 0
      have hsvc : Measurable fun x ↦
          custSvc (depV0buf x.2) (depV x.2) (custDecF (c0_code x)) :=
        measurable_of_part_nat hc0_code _
          (fun c x ↦ custSvc (depV0buf x.2) (depV x.2) (custDecF c))
          (fun c ↦ by
            cases custDecF c with
            | init r => exact hV0buf r
            | arr i => exact hV i)
          fun c x hc ↦ by rw [hc]
      have hdep_step : DepStepMeas
          (fun x ↦ fbDoDeparture (depV0buf x.2) (depV x.2) (st x) (minE x).1 (minE x).2 (rest x))
          (fun x ↦ match (st x).waiting with | [] => u x | c :: _ => insert (custKey c) (u x)) := by
        have hk_eq (ak : ActiveKind) : MeasurableSet {x | (minE x).2 = ak} := by
          have : {x | (minE x).2 = ak} = (fun x ↦ match (minE x).2 with
              | .init => (0 : ℕ) | .direct => 1 | .promoted => 2) ⁻¹'
              {match ak with | .init => 0 | .direct => 1 | .promoted => 2} := by
            ext x; change ((minE x).2 = ak) ↔ _
            cases hkx : (minE x).2 <;> cases ak <;> simp [hkx]
          rw [this]; exact hk (measurableSet_singleton _)
        let recTrue : DepObsDom → FBDepRec := fun x ↦
          ⟨(minE x).1, (minE x).2, true, some (custDecF (c0_code x)),
            custSvc (depV0buf x.2) (depV x.2) (custDecF (c0_code x))⟩
        let recFalse : DepObsDom → FBDepRec := fun x ↦ ⟨(minE x).1, (minE x).2, false, none, 0⟩
        have hrecT : Measurable fun x ↦ depEncF (recTrue x) :=
          (hd.prodMk hsvc).prodMk
            ((Measurable.of_discrete
              (f := fun p : ℕ × ℕ ↦ Nat.pair p.1 (Nat.pair 1 (custEncF (custDecF p.2) + 1)))).comp
              (hk.prodMk hc0_code))
        have hrecF : Measurable fun x ↦ depEncF (recFalse x) :=
          (hd.prodMk measurable_const).prodMk
            ((Measurable.of_discrete (f := fun k : ℕ ↦ Nat.pair k (Nat.pair 0 0))).comp hk)
        let S_nil : Set DepObsDom := {x | (st x).waiting.length = 0}
        have hS_nil : MeasurableSet S_nil := measurableSet_eq_fun ih.waiting.1 measurable_const
        let waitTail : DepObsDom → List BufCust := fun x ↦
          match (st x).waiting with | [] => [] | _ :: cs => cs
        let gNil : DepObsDom → FBState := fun x ↦
          { st x with
            active := rest x
            initDep := (st x).initDep + if (minE x).2 = .init then 1 else 0
            directDep := (st x).directDep + if (minE x).2 = .direct then 1 else 0
            promDep := (st x).promDep + if (minE x).2 = .promoted then 1 else 0
            depLog := recFalse x :: (st x).depLog }
        let gCons : DepObsDom → FBState := fun x ↦
          { st x with
            active := ((minE x).1 + custSvc (depV0buf x.2) (depV x.2)
              (custDecF (c0_code x)), .promoted) :: rest x
            waiting := waitTail x
            initDep := (st x).initDep + if (minE x).2 = .init then 1 else 0
            directDep := (st x).directDep + if (minE x).2 = .direct then 1 else 0
            promDep := (st x).promDep + if (minE x).2 = .promoted then 1 else 0
            depLog := recTrue x :: (st x).depLog }
        have hgNil : DepStepMeas gNil u :=
          ⟨hrest_m, ih.waiting, ih.nextArr, listMeasF_cons hrecF ih.depLog, ih.used⟩
        have hgCons : DepStepMeas gCons
            (fun x ↦ insert (custKey (custDecF (c0_code x))) (u x)) :=
          ⟨listMeasF_cons ((hd.add hsvc).prodMk measurable_const) hrest_m,
            listMeasF_tail ih.waiting (fun x ↦ by
              dsimp only [gCons, waitTail, st]
              cases (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                (depV x.2) false t k).waiting <;> rfl),
            ih.nextArr, listMeasF_cons hrecT ih.depLog,
            (Measurable.of_discrete
              (f := fun p : ℕ × Finset (ℕ ⊕ ℕ) ↦ insert (custKey (custDecF p.1)) p.2)).comp
              (hc0_code.prodMk ih.used)⟩
        have heq_s : (fun x ↦
            fbDoDeparture (depV0buf x.2) (depV x.2) (st x) (minE x).1 (minE x).2 (rest x)) =
            fun x ↦ if x ∈ S_nil then gNil x else gCons x := by
          ext x
          by_cases h0 : (st x).waiting.length = 0
          · have hw : (st x).waiting = [] := List.length_eq_zero_iff.mp h0
            rw [fbDoDeparture_nil_eqF _ _ _ _ _ _ hw]
            simp [hw, S_nil, gNil, recFalse]
          · obtain ⟨c, cs, hw⟩ := List.exists_cons_of_ne_nil (mt List.length_eq_zero_iff.mpr h0)
            have hc_eq : custDecF (c0_code x) = c := by simp [c0_code, hw, custDecF_custEncF]
            rw [fbDoDeparture_cons_eqF _ _ _ _ _ _ c cs hw]
            simp [hw, S_nil, gCons, waitTail, recTrue, hc_eq]
        have heq_u : (fun x ↦
            match (st x).waiting with | [] => u x | c :: _ => insert (custKey c) (u x)) =
            fun x ↦ if x ∈ S_nil then u x
              else insert (custKey (custDecF (c0_code x))) (u x) := by
          ext x
          by_cases h0 : (st x).waiting.length = 0
          · have hw : (st x).waiting = [] := List.length_eq_zero_iff.mp h0
            simp [hw, S_nil]
          · obtain ⟨c, cs, hw⟩ := List.exists_cons_of_ne_nil (mt List.length_eq_zero_iff.mpr h0)
            have hc_eq : custDecF (c0_code x) = c := by simp [c0_code, hw, custDecF_custEncF]
            simp [hw, S_nil, hc_eq]
        rw [heq_s, heq_u]
        exact depStepMeas_ite hS_nil hgNil hgCons
      have hS_d : MeasurableSet {x | (minE x).1 ≤ t} := measurableSet_le hd measurable_const
      have hS_lt :
          MeasurableSet {x | (minE x).1 < (countingJumpTime x.1.2.2 (st x).nextArr).toReal} :=
        measurableSet_lt hd hTr
      refine ⟨_, _, depStepMeas_ite hS_top
        (depStepMeas_ite hS_d hdep_step ih)
        (depStepMeas_ite hS_lt
          (depStepMeas_ite hS_d hdep_step ih)
          (depStepMeas_ite hS_ta harr_meas ih)), ?_⟩
      intro x hxlen
      have hofFn : (List.ofFn fun i : Fin (m + 1) ↦ g i x) = (st x).active := by
        refine List.ext_getElem (by simp [hxlen]) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_ofFn, g]
        rw [List.getElem?_eq_getElem hi2]
        simp [activeDecF_activeEncF]
      have hex : extractMinEntry (st x).active = some (minE x, rest x) := by
        rw [← hofFn]; exact hex_ofFn x
      dsimp only [st] at hex
      refine ⟨?_, ?_⟩
      · dsimp only [st, arrSt]; rw [fbRunSteps_succ_eqF]
        simp_rw [fbCmp_false_eqF, decide_eq_true_eq]
        rw [hex]
        simp only [Set.mem_ofPred_eq]
        by_cases h1 : countingJumpTime x.1.2.2
            (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
              (depV x.2) false t k).nextArr = ∞
        · by_cases h2 : (minE x).1 ≤ t <;> simp [h1, h2]
        · by_cases h2 : (minE x).1 < (countingJumpTime x.1.2.2
              (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                (depV x.2) false t k).nextArr).toReal
          · by_cases h3 : (minE x).1 ≤ t <;> simp [h1, h2, h3]
          · by_cases h3 : (countingJumpTime x.1.2.2
                (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                  (depV x.2) false t k).nextArr).toReal ≤ t <;> simp [h1, h2, h3]
      · dsimp only [st, u, arrU]; rw [fbUsedSteps_succ_eqF]
        simp_rw [fbCmp_false_eqF, decide_eq_true_eq]
        rw [hex]
        simp only [Set.mem_ofPred_eq]
        by_cases h1 : countingJumpTime x.1.2.2
            (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
              (depV x.2) false t k).nextArr = ∞
        · by_cases h2 : (minE x).1 ≤ t
          · simp only [h1, h2, ↓reduceIte]
          · simp [h1, h2]
        · by_cases h2 : (minE x).1 < (countingJumpTime x.1.2.2
              (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                (depV x.2) false t k).nextArr).toReal
          · by_cases h3 : (minE x).1 ≤ t
            · simp only [h1, h2, h3, ↓reduceIte]
            · simp [h1, h2, h3]
          · by_cases h3 : (countingJumpTime x.1.2.2
                (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                  (depV x.2) false t k).nextArr).toReal ≤ t <;> simp [h1, h2, h3]
    choose s_succ u_succ hs_succ_meas hs_succ_eq using hsucc_meas
    refine depStepMeas_of_part_nat ih.active.1 _ _
      (fun n ↦ match n with
        | 0 => fun x ↦
          if x ∈ {x | countingJumpTime x.1.2.2 (st x).nextArr = ∞} then st x
          else if x ∈ {x | (countingJumpTime x.1.2.2 (st x).nextArr).toReal ≤ t} then arrSt x
          else st x
        | m + 1 => s_succ m)
      (fun n ↦ match n with
        | 0 => fun x ↦
          if x ∈ {x | countingJumpTime x.1.2.2 (st x).nextArr = ∞} then u x
          else if x ∈ {x | (countingJumpTime x.1.2.2 (st x).nextArr).toReal ≤ t} then arrU x
          else u x
        | m + 1 => u_succ m)
      (fun n ↦ match n with
        | 0 => hzero_meas
        | m + 1 => hs_succ_meas m)
      (fun n x hn ↦ ?_)
    dsimp only at hn
    cases n with
    | zero =>
      have hnone : extractMinEntry (st x).active = none := by
        rw [List.length_eq_zero_iff.mp hn]; rfl
      dsimp only [st] at hnone
      refine ⟨?_, ?_⟩
      · dsimp only [st, arrSt]; rw [fbRunSteps_succ_eqF]
        simp_rw [fbCmp_false_eqF, decide_eq_true_eq]
        rw [hnone]
        simp only [Set.mem_ofPred_eq]
        by_cases h1 : countingJumpTime x.1.2.2
            (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
              (depV x.2) false t k).nextArr = ∞
        · simp [h1]
        · by_cases h2 : (countingJumpTime x.1.2.2
              (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                (depV x.2) false t k).nextArr).toReal ≤ t
          · simp [h1, h2]
          · simp [h1, h2]
      · dsimp only [st, u, arrU]; rw [fbUsedSteps_succ_eqF]
        simp_rw [fbCmp_false_eqF, decide_eq_true_eq]
        rw [hnone]
        simp only [Set.mem_ofPred_eq]
        by_cases h1 : countingJumpTime x.1.2.2
            (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
              (depV x.2) false t k).nextArr = ∞
        · simp [h1]
        · by_cases h2 : (countingJumpTime x.1.2.2
              (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                (depV x.2) false t k).nextArr).toReal ≤ t
          · simp [h1, h2]
          · simp [h1, h2]
    | succ m => exact hs_succ_eq m x hn

theorem measurable_depObsMap (cap buf : ℕ) (t : ℝ) (k : ℕ) :
    Measurable (depObsMap cap buf t k) := by
  have hu := (depStepMeas_run cap buf t k).used
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
  have hmem : MeasurableSet {x : DepObsDom |
      j ∈ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k} :=
    hu (Set.to_countable {U : Finset (ℕ ⊕ ℕ) | j ∈ U}).measurableSet
  exact ((measurable_pi_apply (X := fun _ : ℕ ⊕ ℕ ↦ ℝ) j).comp measurable_snd).ite
    hmem measurable_const

theorem measurable_promMartDom (cap buf : ℕ) (G : Measure ℝ) (t : ℝ) (k : ℕ) :
    Measurable fun x : DepObsDom ↦
      promMartSum G t
        (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).depLog := by
  have hdl := (depStepMeas_run cap buf t k).depLog
  have promMartSum_eqF : ∀ l : List FBDepRec,
      promMartSum G t l = ((l.filter (·.prom)).map
        (fun e ↦ (if e.time + e.promSvc ≤ t then (1 : ℝ) else 0) -
          (cdf G (t - e.time) : ℝ))).sum :=
    fun _ ↦ rfl
  let φ : (ℝ × ℝ) × ℕ → ℝ := fun z ↦
    if depPromFromEncF z = true then
      (if z.1.1 + z.1.2 ≤ t then (1 : ℝ) else 0) - (cdf G (t - z.1.1) : ℝ)
    else 0
  have hφ : Measurable φ := by
    have h1 : Measurable fun z : (ℝ × ℝ) × ℕ ↦ depPromFromEncF z :=
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n.unpair.2.unpair.1 == 1))).comp measurable_snd
    have h2 : MeasurableSet {z : (ℝ × ℝ) × ℕ | z.1.1 + z.1.2 ≤ t} :=
      measurableSet_le ((measurable_fst.comp measurable_fst).add
        (measurable_snd.comp measurable_fst)) measurable_const
    have h3 : Measurable fun z : (ℝ × ℝ) × ℕ ↦ (cdf G (t - z.1.1) : ℝ) :=
      (cdf G).mono.measurable.comp (measurable_const.sub (measurable_fst.comp measurable_fst))
    exact ((measurable_const.ite h2 measurable_const).sub h3).ite
      (h1 (measurableSet_singleton true)) measurable_const
  have hφ_eq (e : FBDepRec) : φ (depEncF e) =
      if e.prom = true then
        (if e.time + e.promSvc ≤ t then (1 : ℝ) else 0) - (cdf G (t - e.time) : ℝ)
      else 0 := by
    dsimp only [φ]
    rw [depPromFromEncF_depEncF]
    rfl
  have heq : (fun x : DepObsDom ↦
      promMartSum G t
        (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).depLog) =
      fun x ↦ ((fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2)
        false t k).depLog.map (fun e ↦ φ (depEncF e))).sum := by
    ext x
    rw [promMartSum_eqF]
    induction (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2)
        false t k).depLog with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, hφ_eq e, ← ih]
      by_cases hp : e.prom <;> simp [hp]
  rw [heq]
  exact listMeasF_map_sum hdl hφ

theorem measurable_fbUsedStepsDom (cap buf : ℕ) (t : ℝ) (k : ℕ) :
    Measurable fun x : DepObsDom ↦
      fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k :=
  (depStepMeas_run cap buf t k).used

theorem measurable_fbStepPromInfoDom (cap buf : ℕ) (t : ℝ) (k : ℕ) :
    (∀ opt : Option (ℕ ⊕ ℕ), MeasurableSet {x : DepObsDom |
        (fbStepPromInfo cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).map
          Prod.snd = opt}) ∧
      Measurable fun x : DepObsDom ↦
        match fbStepPromInfo cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k with
        | none => (0 : ℝ)
        | some (d, _) => d := by
  have hd0 := (depStepMeas_run cap buf t k).depLog
  have hd1 := (depStepMeas_run cap buf t (k + 1)).depLog
  let h0 : DepObsDom → (ℝ × ℝ) × ℕ := fun x ↦
    (((fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
      (depV x.2) false t (k + 1)).depLog[0]?.map depEncF).getD default)
  have hh0 : Measurable h0 := hd1.2 0
  let lenEq : Set DepObsDom := {x |
    (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
        (depV x.2) false t (k + 1)).depLog.length =
      (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
        (depV x.2) false t k).depLog.length + 1}
  have hlenEq : MeasurableSet lenEq := measurableSet_eq_fun hd1.1 (hd0.1.add_const 1)
  let isProm : Set DepObsDom := lenEq ∩ {x | depPromFromEncF (h0 x) = true}
  have hisProm : MeasurableSet isProm :=
    hlenEq.inter (((Measurable.of_discrete
      (f := fun n : ℕ ↦ (n.unpair.2.unpair.1 == 1))).comp
      (measurable_snd.comp hh0)) (measurableSet_singleton true))
  let optEnc : Option (ℕ ⊕ ℕ) → ℕ
    | none => 0
    | some (.inl r) => 2 * r + 1
    | some (.inr i) => 2 * i + 2
  have hoptEnc_inj : Function.Injective optEnc := by
    intro a b h
    cases a with
    | none => cases b with | none => rfl | some s => cases s <;> simp [optEnc] at h
    | some sa =>
      cases b with
      | none => cases sa <;> simp [optEnc] at h
      | some sb =>
        cases sa with
        | inl a1 =>
          cases sb with
          | inl b1 => dsimp [optEnc] at h; exact congrArg (some ∘ Sum.inl) (by omega)
          | inr b1 => dsimp [optEnc] at h; omega
        | inr a1 =>
          cases sb with
          | inl b1 => dsimp [optEnc] at h; omega
          | inr b1 => dsimp [optEnc] at h; exact congrArg (some ∘ Sum.inr) (by omega)
  let keyFn : DepObsDom → Option (ℕ ⊕ ℕ) := fun x ↦
    if x ∈ isProm then some (custKey (custDecF ((h0 x).2.unpair.2.unpair.2 - 1))) else none
  let timeFn : DepObsDom → ℝ := fun x ↦ if x ∈ isProm then (h0 x).1.1 else 0
  have hkey_enc_m : Measurable (fun x ↦ optEnc (keyFn x)) := by
    have hfn : (fun x ↦ optEnc (keyFn x)) = fun x ↦
        if x ∈ isProm then
          optEnc (some (custKey (custDecF ((h0 x).2.unpair.2.unpair.2 - 1))))
        else 0 := by
      ext x; dsimp only [keyFn]; split_ifs <;> rfl
    rw [hfn]
    exact ((Measurable.of_discrete
      (f := fun n : ℕ ↦ optEnc (some (custKey (custDecF (n.unpair.2.unpair.2 - 1)))))).comp
      (measurable_snd.comp hh0)).ite hisProm measurable_const
  have htime_m : Measurable timeFn :=
    ((measurable_fst.comp (measurable_fst.comp hh0))).ite hisProm measurable_const
  have heq_both (x : DepObsDom) :
      (fbStepPromInfo cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).map
          Prod.snd = keyFn x ∧
        (match fbStepPromInfo cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k with
          | none => (0 : ℝ) | some (d, _) => d) = timeFn x := by
    rcases fbUsedSteps_step_cases cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k
        with ⟨hst, _, hpi⟩ | ⟨d, rest, _, _, hst, _, hpi⟩ | ⟨ta, _, _, _, hst, _, hpi⟩
    · have hnot : x ∉ isProm := fun h ↦ by
        have hl : (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
            (depV x.2) false t (k + 1)).depLog.length =
            (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
              (depV x.2) false t k).depLog.length + 1 := h.1
        rw [hst] at hl; omega
      simp [hpi, keyFn, timeFn, hnot]
    · rw [hpi]
      cases hw : (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
          (depV x.2) false t k).waiting with
      | nil =>
        have hdl : (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
            (depV x.2) false t (k + 1)).depLog =
            ⟨d.1, d.2, false, none, 0⟩ ::
              (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                (depV x.2) false t k).depLog := by
          rw [hst, fbDoDeparture_nil_eqF _ _ _ _ _ _ hw]
        have hnot : x ∉ isProm := fun h ↦ by
          have hp : depPromFromEncF (h0 x) = true := h.2
          dsimp only [h0] at hp
          rw [hdl] at hp
          simp [depPromFromEncF_depEncF] at hp
        simp [keyFn, timeFn, hnot]
      | cons c cs =>
        have hdl : (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
            (depV x.2) false t (k + 1)).depLog =
            ⟨d.1, d.2, true, some c, custSvc (depV0buf x.2) (depV x.2) c⟩ ::
              (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
                (depV x.2) false t k).depLog := by
          rw [hst, fbDoDeparture_cons_eqF _ _ _ _ _ _ c cs hw]
        have hmem : x ∈ isProm := by
          refine ⟨?_, ?_⟩
          · dsimp only [lenEq]; simp only [Set.mem_ofPred_eq]; rw [hdl]; simp
          · dsimp only [h0]; simp only [Set.mem_ofPred_eq]; rw [hdl]; simp [depPromFromEncF_depEncF]
        have hh0_eq : h0 x = depEncF ⟨d.1, d.2, true, some c,
            custSvc (depV0buf x.2) (depV x.2) c⟩ := by
          dsimp only [h0]; rw [hdl]; rfl
        have hcust : custDecF ((h0 x).2.unpair.2.unpair.2 - 1) = c := by
          rw [hh0_eq]; simp [depEncF, custDecF_custEncF]
        have htime_eq : (h0 x).1.1 = d.1 := by rw [hh0_eq]; rfl
        simp [keyFn, timeFn, hmem, hcust, htime_eq]
    · have hdl : (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
          (depV x.2) false t (k + 1)).depLog =
          (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
            (depV x.2) false t k).depLog := by
        rw [hst, fbDoArrival_eqF]; split_ifs <;> rfl
      have hnot : x ∉ isProm := fun h ↦ by
        have hl : (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
            (depV x.2) false t (k + 1)).depLog.length =
            (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2
              (depV x.2) false t k).depLog.length + 1 := h.1
        rw [hdl] at hl; omega
      simp [hpi, keyFn, timeFn, hnot]
  refine ⟨fun opt ↦ ?_, ?_⟩
  · have hset : {x : DepObsDom |
        (fbStepPromInfo cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).map
          Prod.snd = opt} = (fun x ↦ optEnc (keyFn x)) ⁻¹' {optEnc opt} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, (heq_both x).1]
      exact hoptEnc_inj.eq_iff.symm
    rw [hset]
    exact hkey_enc_m (measurableSet_singleton _)
  · simpa only [funext fun x ↦ (heq_both x).2] using htime_m

/-- Discrete-time observation filtration revealing initial data, arrivals, and service times
only upon entry into service. -/
def fbDepFiltr {Ω : Type*} [mΩ : MeasurableSpace Ω] (cap buf : ℕ) (t : ℝ)
    (N0 : Ω → ℕ) (hN0 : Measurable N0) (V0srv V0buf : ℕ → Ω → ℝ)
    (hV0srv : ∀ r, Measurable (V0srv r)) (hV0buf : ∀ r, Measurable (V0buf r))
    (A : Ω → Measure ℝ) (hA : Measurable A) (V : ℕ → Ω → ℝ) (hV : ∀ i, Measurable (V i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ m ≤ k, MeasurableSpace.comap (depObs cap buf t N0 V0srv V0buf A V m) inferInstance
  mono' _ _ hij := biSup_mono fun _ hm ↦ hm.trans hij
  le' k := by
    refine iSup₂_le fun m _ ↦ ?_
    have hcomb : Measurable fun ω ↦
        ((N0 ω, fun r ↦ V0srv r ω, A ω), combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω)) := by
      refine (hN0.prodMk ((measurable_pi_iff.mpr hV0srv).prodMk hA)).prodMk
        (measurable_pi_iff.mpr fun j ↦ ?_)
      cases j with
      | inl r => exact hV0buf r
      | inr i => exact hV i
    exact ((measurable_depObsMap cap buf t m).comp hcomb).comap_le

end ObservationDomainAndFiltration

end Papers.arxiv_2511_07650

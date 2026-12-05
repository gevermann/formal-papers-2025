module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.WitnessPropagation
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired `O(n² + nm)` Universally Wheeler Testing Algorithm (Algorithm 1, Section 4.1)

This module completes the formalization of `UW-Tester` (Algorithm 1, `main.tex:492-561`) on top of
`WitnessPropagation.lean` by implementing executable Kahn topological peeling (`kahnIsAcyclic`)
and combining all four phases into `uwTester` and `uwTesterWork`:

* **Phase 4 (`kahnIsAcyclic`, `kahnWork`)**:
  Executable Kahn topological peeling on `G = (V, E)` in `≤ 2 n² + 2 n m` steps, proved exact for
  `M.uwGraphAcyclic` (`kahnIsAcyclic_eq_true_iff`, `kahnWork_le`).
* **Main algorithm theorems (`uwTester_eq_true_iff`, `uwTesterWork_le`)**:
  For every finite minimal trimmed `M`, `uwTester M rep = true ↔ IsUniversallyWheeler M.accepts`
  with total work `≤ 24 n² + 6 n m + m` (`O(n² + nm)`), independent of `|Σ|`.
* **Concrete non-vacuity evaluations**:
  Verified outputs on `cap2CounterDFA` (`false`), `ex2DFA` (`false`), and `ex2ComplDFA` (`true`).

## Main definitions

* `Papers.arxiv_2504_19537.kahnIsAcyclic`
* `Papers.arxiv_2504_19537.kahnWork`
* `Papers.arxiv_2504_19537.uwTester`
* `Papers.arxiv_2504_19537.uwTesterWork`

## Main results

* `Papers.arxiv_2504_19537.kahnIsAcyclic_eq_true_iff`
* `Papers.arxiv_2504_19537.kahnWork_le`
* `Papers.arxiv_2504_19537.uwTester_eq_true_iff`
* `Papers.arxiv_2504_19537.uwTesterWork_le`
-/

public section

namespace Papers.arxiv_2504_19537

universe u v

private theorem list_sum_map_le {β : Type*} (l : List β) (f g : β → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_map_const {β : Type*} (l : List β) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem list_sum_map_add {β : Type*} (l : List β) (f g : β → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_mul_left {β : Type*} (l : List β) (c : ℕ) (f : β → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_map_update_sub {β : Type*} [DecidableEq β]
    {l : List β} (hnd : l.Nodup) {x₀ : β} (hx₀ : x₀ ∈ l) (f : β → ℕ) (δ : ℕ)
    (hδ : δ ≤ f x₀) :
    (l.map fun x => if x = x₀ then f x₀ - δ else f x).sum + δ = (l.map f).sum := by
  induction l with
  | nil => cases hx₀
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases heq : x = x₀
    · subst heq
      have hrest : (xs.map fun y => if y = x then f x - δ else f y) = xs.map f := by
        apply List.map_congr_left
        intro y hy
        have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
        simp [hne]
      rw [ite_eq_left rfl, hrest]
      omega
    · have hx₀' : x₀ ∈ xs := (List.mem_cons.mp hx₀).resolve_left (Ne.symm heq)
      rw [ite_eq_right heq]
      have hsub := ih hnd.2 hx₀'
      omega

section KahnBase

variable {α : Type u} {Q : Type v}

/-! ### Phase 4: Executable Kahn topological peeling (`O(n² + nm)`) -/

/-- All ordered pairs `(p, q) ∈ Q × Q` listed from `rep.states`. -/
def kahnAllPairs {M : PDFA α Q} (rep : M.AdjRep) : List (Q × Q) :=
  rep.states.flatMap fun p => rep.states.map fun q => (p, q)

private theorem kahnAllPairs_nodup {M : PDFA α Q} (rep : M.AdjRep) :
    (kahnAllPairs rep).Nodup := by
  unfold kahnAllPairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro p _
    exact rep.states_nodup.map fun q₁ q₂ h => (Prod.mk.inj h).2
  · refine rep.states_nodup.imp ?_
    intro p₁ p₂ hne x hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨q₁, _, rfl⟩
    rcases hx₂ with ⟨q₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private theorem mem_kahnAllPairs {M : PDFA α Q} (rep : M.AdjRep) (u : Q × Q) :
    u ∈ kahnAllPairs rep := by
  unfold kahnAllPairs
  rw [List.mem_flatMap]
  exact ⟨u.1, rep.mem_states u.1, List.mem_map.mpr ⟨u.2, rep.mem_states u.2, rfl⟩⟩

private theorem kahnAllPairs_length {M : PDFA α Q} [Fintype Q] (rep : M.AdjRep) :
    (kahnAllPairs rep).length = (Fintype.card Q) ^ 2 := by
  unfold kahnAllPairs
  rw [List.length_flatMap]
  have h1 : (rep.states.map fun p => (rep.states.map fun q => (p, q)).length) =
      rep.states.map fun _ => rep.states.length := by
    apply List.map_congr_left
    intro p _; simp
  rw [h1, list_sum_map_const, rep.states_length, sq]

/-- Outgoing labeled transitions of `u = (p, q)` in the induced subgraph on `inV`. -/
def kahnOut (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) (u : Q × Q) : List (Q × Q) :=
  if inV u then
    (rep.outList u.1).filterMap fun ap' =>
      match M.step u.2 ap'.1 with
      | some q' => if inV (ap'.2, q') then some (ap'.2, q') else none
      | none => none
  else []

private theorem mem_kahnOut_iff (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    (u v : Q × Q) :
    v ∈ kahnOut M rep inV u ↔
      inV u = true ∧ inV v = true ∧ ∃ a, M.step u.1 a = some v.1 ∧ M.step u.2 a = some v.2 := by
  unfold kahnOut
  split_ifs with hu
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨a, p'⟩, ha, hsome⟩
      have hp' : M.step u.1 a = some p' := (rep.mem_outList_iff u.1 a p').mp ha
      cases hq' : M.step u.2 a with
      | none => rw [hq'] at hsome; simp at hsome
      | some q' =>
        rw [hq'] at hsome
        dsimp only at hsome
        split_ifs at hsome with hv
        simp only [Option.some.injEq] at hsome
        subst hsome
        exact ⟨hu, hv, a, hp', hq'⟩
    · rintro ⟨_, hv, a, hp', hq'⟩
      refine ⟨(a, v.1), (rep.mem_outList_iff u.1 a v.1).mpr hp', ?_⟩
      simp [hq', hv]
  · simp [hu]

private theorem kahnOut_length_le (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    (u : Q × Q) : (kahnOut M rep inV u).length ≤ (rep.outList u.1).length := by
  unfold kahnOut
  split_ifs
  · exact List.length_filterMap_le _ _
  · simp

end KahnBase

section Kahn

variable {α : Type u} {Q : Type v} [DecidableEq Q]

/-- Initial in-degree map for the induced directed multigraph on `inV`. -/
def kahnInitInDeg (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) : Q × Q → ℕ :=
  (kahnAllPairs rep).foldl
    (fun deg u => (kahnOut M rep inV u).foldl
      (fun d v => fun x => if x = v then d v + 1 else d x) deg)
    (fun _ => 0)

/-- State of Kahn's topological peeling algorithm. -/
structure KahnState (Q : Type v) where
  /-- Remaining in-degree of each vertex. -/
  inDeg : Q × Q → ℕ
  /-- Zero-in-degree frontier queue. -/
  queue : List (Q × Q)
  /-- Indicator of vertices already peeled. -/
  removed : Q × Q → Bool
  /-- Number of vertices peeled so far. -/
  removedCount : ℕ
  /-- Topological rank assigned to each peeled vertex. -/
  rank : Q × Q → ℕ
  /-- Exact elementary step counter. -/
  steps : ℕ

/-- Decrement in-degrees along `out`, enqueuing vertices whose in-degree drops from `1` to `0`. -/
def kahnDecOut (out : List (Q × Q)) (inV removed : Q × Q → Bool)
    (deg : Q × Q → ℕ) (q : List (Q × Q)) : (Q × Q → ℕ) × List (Q × Q) :=
  out.foldl
    (fun st v =>
      let d' : Q × Q → ℕ := fun x => if x = v then st.1 v - 1 else st.1 x
      let q' := if inV v && !removed v && st.1 v == 1 then v :: st.2 else st.2
      (d', q'))
    (deg, q)

/-- One peel step of Kahn's algorithm. -/
def kahnStep (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) (st : KahnState Q) :
    KahnState Q :=
  match st.queue with
  | [] => st
  | u :: rest =>
    let removed' : Q × Q → Bool := fun x => if x = u then true else st.removed x
    let rank' : Q × Q → ℕ := fun x => if x = u then st.removedCount else st.rank x
    let out := kahnOut M rep inV u
    let res := kahnDecOut out inV removed' st.inDeg rest
    { inDeg := res.1
      queue := res.2
      removed := removed'
      removedCount := st.removedCount + 1
      rank := rank'
      steps := st.steps + 1 + out.length }

/-- Loop Kahn's peeling for `fuel` steps. -/
def kahnLoop (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) :
    ℕ → KahnState Q → KahnState Q
  | 0, st => st
  | fuel + 1, st =>
    match st.queue with
    | [] => st
    | _ :: _ => kahnLoop M rep inV fuel (kahnStep M rep inV st)

/-- Initial state of Kahn's algorithm. -/
def kahnInit (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) : KahnState Q :=
  let deg := kahnInitInDeg M rep inV
  { inDeg := deg
    queue := (kahnAllPairs rep).filter fun u => inV u && decide (deg u = 0)
    removed := fun _ => false
    removedCount := 0
    rank := fun _ => 0
    steps := 0 }

/-- Run Kahn's algorithm to completion (`fuel = |Q|² + 1`). -/
def kahnRun (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) : KahnState Q :=
  kahnLoop M rep inV ((kahnAllPairs rep).length + 1) (kahnInit M rep inV)

/-- Phase 4 decision: graph on `inV` is acyclic iff every vertex of `inV` was peeled. -/
def kahnIsAcyclic (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) : Bool :=
  decide ((kahnRun M rep inV).removedCount = ((kahnAllPairs rep).filter fun u => inV u).length)

/-- Work count of Phase 4: initializing in-degrees + scanning vertices + Kahn peeling loop. -/
def kahnWork (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) : ℕ :=
  ((kahnAllPairs rep).map fun u => 1 + (kahnOut M rep inV u).length).sum +
    (kahnRun M rep inV).steps

/-! ### Correctness and work bound for Phase 4 -/

private theorem foldl_inc_apply (l : List (Q × Q)) (d : Q × Q → ℕ) (v : Q × Q) :
    (l.foldl (fun acc w => fun x => if x = w then acc w + 1 else acc x) d) v =
      d v + l.count v := by
  induction l generalizing d with
  | nil => simp
  | cons w rest ih =>
    simp only [List.foldl_cons, List.count_cons, ih]
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte, beq_self_eq_true]
      omega
    · have hbeq : (w == v) = false := beq_false_of_ne (Ne.symm hvw)
      simp only [ite_eq_right hvw, hbeq, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem kahnInitInDeg_eq (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    (v : Q × Q) :
    kahnInitInDeg M rep inV v =
      ((kahnAllPairs rep).map fun u => (kahnOut M rep inV u).count v).sum := by
  have hgen : ∀ (us : List (Q × Q)) (d : Q × Q → ℕ),
      (us.foldl (fun deg u => (kahnOut M rep inV u).foldl
        (fun acc w => fun x => if x = w then acc w + 1 else acc x) deg) d) v =
      d v + (us.map fun u => (kahnOut M rep inV u).count v).sum := by
    intro us
    induction us with
    | nil => intro d; simp
    | cons u rest ih =>
      intro d
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, foldl_inc_apply]
      omega
  simpa [kahnInitInDeg] using hgen (kahnAllPairs rep) (fun _ => 0)

private theorem kahnDecOut_spec (out : List (Q × Q)) (inV removed : Q × Q → Bool)
    (deg : Q × Q → ℕ) (q : List (Q × Q))
    (hge : ∀ v, inV v = true → removed v = false → out.count v ≤ deg v)
    (hq_nodup : q.Nodup)
    (hq_iff : ∀ v, v ∈ q ↔ inV v = true ∧ removed v = false ∧ deg v = 0) :
    let res := kahnDecOut out inV removed deg q
    (∀ v, res.1 v = deg v - out.count v) ∧
    res.2.Nodup ∧
    (∀ v, v ∈ res.2 ↔ inV v = true ∧ removed v = false ∧ res.1 v = 0) := by
  induction out generalizing deg q with
  | nil =>
    exact ⟨fun _ => rfl, hq_nodup, hq_iff⟩
  | cons w rest ih =>
    unfold kahnDecOut
    simp only [List.foldl_cons]
    let d₁ : Q × Q → ℕ := fun x => if x = w then deg w - 1 else deg x
    let q₁ : List (Q × Q) := if inV w && !removed w && (deg w == 1) then w :: q else q
    have hge₁ : ∀ v, inV v = true → removed v = false → rest.count v ≤ d₁ v := by
      intro v hv hr
      have h0 := hge v hv hr
      rw [List.count_cons] at h0
      dsimp only [d₁]
      by_cases hvw : v = w
      · subst hvw; simp only [↓reduceIte, beq_self_eq_true] at h0 ⊢; omega
      · have hb : (w == v) = false := beq_false_of_ne (Ne.symm hvw)
        simp only [ite_eq_right hvw, hb, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; omega
    have hq₁_nodup : q₁.Nodup := by
      dsimp only [q₁]
      by_cases hcond : (inV w && !removed w && (deg w == 1)) = true
      · rw [ite_eq_left hcond]
        refine List.nodup_cons.mpr ⟨?_, hq_nodup⟩
        intro hw_mem
        have h0 := (hq_iff w).mp hw_mem
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        omega
      · rw [ite_eq_right hcond]
        exact hq_nodup
    have hq₁_iff : ∀ v, v ∈ q₁ ↔ inV v = true ∧ removed v = false ∧ d₁ v = 0 := by
      intro v
      dsimp only [q₁, d₁]
      by_cases hvw : v = w
      · subst hvw
        rw [ite_eq_left rfl]
        by_cases hcond : (inV v && !removed v && (deg v == 1)) = true
        · rw [ite_eq_left hcond]
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
          simp only [List.mem_cons, true_or, true_iff]
          exact ⟨hcond.1.1, hcond.1.2, by omega⟩
        · rw [ite_eq_right hcond, hq_iff v]
          constructor
          · rintro ⟨hv, hr, hd⟩; exact ⟨hv, hr, by omega⟩
          · rintro ⟨hv, hr, hd⟩
            have hne1 : deg v ≠ 1 := by
              intro h1
              exact hcond (by simp [hv, hr, h1])
            exact ⟨hv, hr, by omega⟩
      · rw [ite_eq_right hvw]
        by_cases hcond : (inV w && !removed w && (deg w == 1)) = true
        · rw [ite_eq_left hcond]
          simp only [List.mem_cons, hvw, false_or, hq_iff v]
        · rw [ite_eq_right hcond]
          exact hq_iff v
    rcases ih d₁ q₁ hge₁ hq₁_nodup hq₁_iff with ⟨hd, hnd, hiff⟩
    refine ⟨?_, hnd, hiff⟩
    intro v
    change (kahnDecOut rest inV removed d₁ q₁).1 v = deg v - (w :: rest).count v
    rw [hd v]
    dsimp only [d₁]
    rw [List.count_cons]
    by_cases hvw : v = w
    · subst hvw; simp only [↓reduceIte, beq_self_eq_true]; omega
    · have hb : (w == v) = false := beq_false_of_ne (Ne.symm hvw)
      simp only [ite_eq_right hvw, hb, Bool.false_eq_true, ↓reduceIte]; omega

private structure KahnInv (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    (st : KahnState Q) : Prop where
  queue_nodup : st.queue.Nodup
  queue_iff : ∀ v, v ∈ st.queue ↔ inV v = true ∧ st.removed v = false ∧ st.inDeg v = 0
  inDeg_eq : ∀ v, inV v = true → st.removed v = false →
    st.inDeg v = ((kahnAllPairs rep).map fun u =>
      if st.removed u = false then (kahnOut M rep inV u).count v else 0).sum
  removed_sub : ∀ u, st.removed u = true → inV u = true
  removedCount_eq :
    st.removedCount = ((kahnAllPairs rep).filter fun u => st.removed u).length
  rank_lt : ∀ u, st.removed u = true → st.rank u < st.removedCount
  topo : ∀ u v, v ∈ kahnOut M rep inV u → st.removed v = true →
    st.removed u = true ∧ st.rank u < st.rank v

private theorem kahnInit_inv (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) :
    KahnInv M rep inV (kahnInit M rep inV) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (kahnAllPairs_nodup rep).filter _
  · intro v
    simp [kahnInit, mem_kahnAllPairs rep v]
  · intro v _ _
    simp [kahnInit, kahnInitInDeg_eq]
  · intro u h; simp [kahnInit] at h
  · simp [kahnInit]
  · intro u h; simp [kahnInit] at h
  · intro u v _ h; simp [kahnInit] at h

private theorem kahnStep_inv (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    {st : KahnState Q} (hinv : KahnInv M rep inV st) :
    KahnInv M rep inV (kahnStep M rep inV st) := by
  cases hq : st.queue with
  | nil => simpa [kahnStep, hq] using hinv
  | cons u rest =>
    have hu_in : u ∈ st.queue := hq ▸ List.mem_cons_self ..
    rcases (hinv.queue_iff u).mp hu_in with ⟨huV, huRem, huDeg⟩
    have hq_nd : u ∉ rest ∧ rest.Nodup := List.nodup_cons.mp (hq ▸ hinv.queue_nodup)
    let removed' : Q × Q → Bool := fun x => if x = u then true else st.removed x
    let rank' : Q × Q → ℕ := fun x => if x = u then st.removedCount else st.rank x
    have hge_dec : ∀ v, inV v = true → removed' v = false →
        (kahnOut M rep inV u).count v ≤ st.inDeg v := by
      intro v hv hrv
      have hvu : v ≠ u := by
        intro hEq; subst hEq; simp [removed'] at hrv
      have hv_rem : st.removed v = false := by simpa [removed', hvu] using hrv
      rw [hinv.inDeg_eq v hv hv_rem]
      have hle_sum : ∀ (l : List (Q × Q)) (f : Q × Q → ℕ), u ∈ l → f u ≤ (l.map f).sum := by
        intro l f hm
        induction l with
        | nil => cases hm
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · have := ih hm'; omega
      have hterm := hle_sum (kahnAllPairs rep)
        (fun w => if st.removed w = false then (kahnOut M rep inV w).count v else 0)
        (mem_kahnAllPairs rep u)
      simpa [huRem] using hterm
    have hrest_iff : ∀ v, v ∈ rest ↔ inV v = true ∧ removed' v = false ∧ st.inDeg v = 0 := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        simp [removed', hq_nd.1]
      · have h1 : v ∈ rest ↔ v ∈ st.queue := by
          rw [hq, List.mem_cons]
          simp [hvu]
        rw [h1, hinv.queue_iff v]
        simp [removed', hvu]
    rcases kahnDecOut_spec (kahnOut M rep inV u) inV removed' st.inDeg rest
        hge_dec hq_nd.2 hrest_iff with ⟨hdeg_res, hnd_res, hq_res⟩
    unfold kahnStep
    rw [hq]
    dsimp only
    refine ⟨hnd_res, hq_res, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hrv
      dsimp only at hrv ⊢
      have hvu : v ≠ u := by
        intro hEq; subst hEq; simp at hrv
      have hv_rem : st.removed v = false := by simpa [hvu] using hrv
      change (kahnDecOut (kahnOut M rep inV u) inV removed' st.inDeg rest).1 v =
        ((kahnAllPairs rep).map fun w =>
          if removed' w = false then (kahnOut M rep inV w).count v else 0).sum
      rw [hdeg_res v, hinv.inDeg_eq v hv hv_rem]
      let f : Q × Q → ℕ := fun w =>
        if st.removed w = false then (kahnOut M rep inV w).count v else 0
      have hsub := list_sum_map_update_sub (kahnAllPairs_nodup rep) (mem_kahnAllPairs rep u) f
        ((kahnOut M rep inV u).count v) (by simp [f, huRem])
      have hcongr : ((kahnAllPairs rep).map fun w =>
          if removed' w = false then (kahnOut M rep inV w).count v else 0) =
          (kahnAllPairs rep).map fun w =>
            if w = u then f u - (kahnOut M rep inV u).count v else f w := by
        apply List.map_congr_left
        intro w _
        by_cases hwu : w = u
        · subst hwu; simp [removed', f, huRem]
        · simp [removed', hwu, f]
      rw [hcongr]
      change ((kahnAllPairs rep).map f).sum - (kahnOut M rep inV u).count v = _
      omega
    · intro w hw
      dsimp only at hw
      split_ifs at hw with hwu
      · subst hwu; exact huV
      · exact hinv.removed_sub w hw
    · rw [hinv.removedCount_eq]
      have hflt : ∀ (l : List (Q × Q)), l.Nodup → u ∈ l → st.removed u = false →
          (l.filter fun x => if x = u then true else st.removed x).length =
            (l.filter fun x => st.removed x).length + 1 := by
        intro l hnd hm hrem
        induction l with
        | nil => cases hm
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          by_cases hxu : x = u
          · subst hxu
            have hrest : (xs.filter fun y => if y = x then true else st.removed y) =
                xs.filter fun y => st.removed y := by
              apply List.filter_congr
              intro y hy
              have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
              simp [hne]
            simp only [List.filter_cons, hrem, Bool.false_eq_true,
              ↓reduceIte, List.length_cons, hrest]
          · have hm' : u ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hxu)
            have hih := ih hnd.2 hm'
            simp only [List.filter_cons, ite_eq_right hxu]
            cases st.removed x <;> simp only [Bool.false_eq_true, ↓reduceIte,
              List.length_cons, hih]
      exact (hflt (kahnAllPairs rep) (kahnAllPairs_nodup rep) (mem_kahnAllPairs rep u) huRem).symm
    · intro w hw
      dsimp only at hw ⊢
      split_ifs at hw ⊢ with hwu
      · omega
      · have := hinv.rank_lt w hw; omega
    · intro x y hxy hy_rem
      dsimp only at hy_rem ⊢
      split_ifs at hy_rem with hyu
      · subst hyu
        have hcount_pos : 1 ≤ (kahnOut M rep inV x).count y := List.count_pos_iff.mpr hxy
        have hx_rem : st.removed x = true := by
          by_contra hx_f
          have hx_false : st.removed x = false := Bool.eq_false_iff.mpr hx_f
          have hsum0 := hinv.inDeg_eq y huV huRem
          rw [huDeg] at hsum0
          have hle_sum : ∀ (l : List (Q × Q)) (f : Q × Q → ℕ), x ∈ l → f x ≤ (l.map f).sum := by
            intro l f hm
            induction l with
            | nil => cases hm
            | cons z zs ih =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hm with rfl | hm'
              · omega
              · have := ih hm'; omega
          have hterm := hle_sum (kahnAllPairs rep)
            (fun w => if st.removed w = false then (kahnOut M rep inV w).count y else 0)
            (mem_kahnAllPairs rep x)
          rw [ite_eq_left hx_false] at hterm
          omega
        have hxy_ne : x ≠ y := by
          intro hEq; subst hEq; rw [hx_rem] at huRem; cases huRem
        refine ⟨by simp [hxy_ne, hx_rem], ?_⟩
        rw [ite_eq_right hxy_ne, ite_eq_left rfl]
        exact hinv.rank_lt x hx_rem
      · rcases hinv.topo x y hxy hy_rem with ⟨hx_rem, hlt⟩
        have hxu : x ≠ u := by
          intro hEq; subst hEq; rw [hx_rem] at huRem; cases huRem
        exact ⟨by simp [hxu, hx_rem], by rw [ite_eq_right hxu, ite_eq_right hyu]; exact hlt⟩

private theorem kahnLoop_inv (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    (fuel : ℕ) {st : KahnState Q} (hinv : KahnInv M rep inV st) :
    KahnInv M rep inV (kahnLoop M rep inV fuel st) := by
  induction fuel generalizing st with
  | zero => exact hinv
  | succ k ih =>
    unfold kahnLoop
    cases hq : st.queue with
    | nil => exact hinv
    | cons _ _ => exact ih (kahnStep_inv M rep inV hinv)

private def kahnPot (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    (st : KahnState Q) : ℕ :=
  st.steps +
    ((kahnAllPairs rep).map fun u =>
      if st.removed u = false then 1 + (kahnOut M rep inV u).length else 0).sum

private theorem kahnStep_pot_eq (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    {st : KahnState Q} (hinv : KahnInv M rep inV st) :
    kahnPot M rep inV (kahnStep M rep inV st) = kahnPot M rep inV st := by
  cases hq : st.queue with
  | nil => simp [kahnStep, hq]
  | cons u rest =>
    have hu_rem : st.removed u = false := ((hinv.queue_iff u).mp (hq ▸ List.mem_cons_self ..)).2.1
    let f : Q × Q → ℕ := fun w =>
      if st.removed w = false then 1 + (kahnOut M rep inV w).length else 0
    have hsub := list_sum_map_update_sub (kahnAllPairs_nodup rep) (mem_kahnAllPairs rep u) f
      (1 + (kahnOut M rep inV u).length) (by simp [f, hu_rem])
    have hcongr : ((kahnAllPairs rep).map fun w =>
        if (if w = u then true else st.removed w) = false then
          1 + (kahnOut M rep inV w).length
        else 0) =
        (kahnAllPairs rep).map fun w =>
          if w = u then f u - (1 + (kahnOut M rep inV u).length) else f w := by
      apply List.map_congr_left
      intro w _
      by_cases hwu : w = u
      · subst hwu; simp [f, hu_rem]
      · simp [hwu, f]
    unfold kahnPot kahnStep
    rw [hq]
    dsimp only
    rw [hcongr]
    change st.steps + 1 + (kahnOut M rep inV u).length +
      ((kahnAllPairs rep).map fun w =>
        if w = u then f u - (1 + (kahnOut M rep inV u).length) else f w).sum =
      st.steps + ((kahnAllPairs rep).map f).sum
    omega

private theorem kahnLoop_pot_and_term (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool)
    (fuel : ℕ) {st : KahnState Q} (hinv : KahnInv M rep inV st) :
    kahnPot M rep inV (kahnLoop M rep inV fuel st) = kahnPot M rep inV st ∧
    ((kahnLoop M rep inV fuel st).queue = [] ∨
      st.removedCount + fuel ≤ (kahnLoop M rep inV fuel st).removedCount) := by
  induction fuel generalizing st with
  | zero => exact ⟨rfl, Or.inr (by simp [kahnLoop])⟩
  | succ k ih =>
    unfold kahnLoop
    cases hq : st.queue with
    | nil => exact ⟨rfl, Or.inl hq⟩
    | cons _ _ =>
      dsimp only
      have hinv1 := kahnStep_inv M rep inV hinv
      have hpot1 := kahnStep_pot_eq M rep inV hinv
      have hrc1 : (kahnStep M rep inV st).removedCount = st.removedCount + 1 := by
        simp [kahnStep, hq]
      rcases ih hinv1 with ⟨hpot2, hterm⟩
      refine ⟨hpot2.trans hpot1, ?_⟩
      rcases hterm with hnil | hge
      · exact Or.inl hnil
      · exact Or.inr (by omega)

private theorem kahnRun_queue_nil (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) :
    (kahnRun M rep inV).queue = [] := by
  unfold kahnRun
  have hinv0 := kahnInit_inv M rep inV
  have hinvF := kahnLoop_inv M rep inV ((kahnAllPairs rep).length + 1) hinv0
  rcases kahnLoop_pot_and_term M rep inV ((kahnAllPairs rep).length + 1) hinv0 with ⟨_, hterm⟩
  rcases hterm with hnil | hge
  · exact hnil
  · exfalso
    have hle :
        (kahnLoop M rep inV ((kahnAllPairs rep).length + 1) (kahnInit M rep inV)).removedCount ≤
          (kahnAllPairs rep).length := by
      rw [hinvF.removedCount_eq]
      exact List.length_filter_le _ _
    have h0 : (kahnInit M rep inV).removedCount = 0 := rfl
    omega

/-- **Exactness of Phase 4 (`kahnIsAcyclic`)**: `kahnIsAcyclic M rep inV = true` iff the induced
directed subgraph of `D²` on `{u | inV u = true}` has no directed cycle. -/
theorem kahnIsAcyclic_eq_true_iff (M : PDFA α Q) (rep : M.AdjRep) (inV : Q × Q → Bool) :
    kahnIsAcyclic M rep inV = true ↔
      ∀ u : Q × Q, ¬ Relation.TransGen (fun x y => y ∈ kahnOut M rep inV x) u u := by
  set st := kahnRun M rep inV
  have hinv : KahnInv M rep inV st :=
    kahnLoop_inv M rep inV ((kahnAllPairs rep).length + 1) (kahnInit_inv M rep inV)
  have hnil : st.queue = [] := kahnRun_queue_nil M rep inV
  have hall_removed_iff :
      st.removedCount = ((kahnAllPairs rep).filter fun u => inV u).length ↔
        ∀ u, inV u = true → st.removed u = true := by
    rw [hinv.removedCount_eq]
    have hsub_len : ∀ (l : List (Q × Q)),
        (∀ x ∈ l, st.removed x = true → inV x = true) →
        ((l.filter fun x => st.removed x).length = (l.filter fun x => inV x).length ↔
          ∀ x ∈ l, inV x = true → st.removed x = true) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hsub
        have hsub' : ∀ y ∈ xs, st.removed y = true → inV y = true :=
          fun y hy => hsub y (List.mem_cons_of_mem _ hy)
        have hle_xs : (xs.filter fun y => st.removed y).length ≤
            (xs.filter fun y => inV y).length := by
          clear ih hsub
          induction xs with
          | nil => simp
          | cons z zs ihz =>
            have hz := hsub' z (List.mem_cons_self ..)
            have hzs := ihz fun y hy => hsub' y (List.mem_cons_of_mem _ hy)
            simp only [List.filter_cons]
            cases hr : st.removed z <;> cases hv : inV z
            · simp; omega
            · simp; omega
            · simp [hr, hv] at hz
            · simp; omega
        simp only [List.filter_cons]
        cases hr : st.removed x with
        | true =>
          have hv : inV x = true := hsub x (List.mem_cons_self ..) hr
          simp only [hv, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff, ih hsub']
          constructor
          · intro h y hy hvy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hr
            · exact h y hy' hvy
          · intro h y hy hvy
            exact h y (List.mem_cons_of_mem _ hy) hvy
        | false =>
          cases hv : inV x with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            constructor
            · intro hEq; omega
            · intro hall
              have := hall x (List.mem_cons_self ..) hv
              rw [hr] at this; cases this
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ih hsub']
            constructor
            · intro h y hy hvy
              rcases List.mem_cons.mp hy with rfl | hy'
              · rw [hv] at hvy; cases hvy
              · exact h y hy' hvy
            · intro h y hy hvy
              exact h y (List.mem_cons_of_mem _ hy) hvy
    rw [hsub_len (kahnAllPairs rep) (fun x _ => hinv.removed_sub x)]
    exact ⟨fun h u hu => h u (mem_kahnAllPairs rep u) hu, fun h u _ hu => h u hu⟩
  unfold kahnIsAcyclic
  rw [decide_eq_true_eq, hall_removed_iff]
  constructor
  · intro hall u hcyc
    have hrank_trans : ∀ x y, Relation.TransGen (fun a b => b ∈ kahnOut M rep inV a) x y →
        st.rank x < st.rank y := by
      intro x y hxy
      induction hxy with
      | single h =>
        have hyV : inV _ = true := ((mem_kahnOut_iff M rep inV _ _).mp h).2.1
        exact (hinv.topo _ _ h (hall _ hyV)).2
      | tail _ h ih =>
        have hyV : inV _ = true := ((mem_kahnOut_iff M rep inV _ _).mp h).2.1
        exact lt_trans ih (hinv.topo _ _ h (hall _ hyV)).2
    exact lt_irrefl _ (hrank_trans u u hcyc)
  · intro hacyc
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨v₀, hv₀V, hv₀Rem⟩
    have hv₀F : st.removed v₀ = false := Bool.eq_false_iff.mpr hv₀Rem
    have hpred : ∀ v, inV v = true → st.removed v = false →
        ∃ u, inV u = true ∧ st.removed u = false ∧ v ∈ kahnOut M rep inV u := by
      intro v hv hrf
      have hdeg_ne : st.inDeg v ≠ 0 := by
        intro h0
        have hm : v ∈ st.queue := (hinv.queue_iff v).mpr ⟨hv, hrf, h0⟩
        rw [hnil] at hm; cases hm
      rw [hinv.inDeg_eq v hv hrf] at hdeg_ne
      have hex_pos : ∃ u ∈ kahnAllPairs rep,
          (if st.removed u = false then (kahnOut M rep inV u).count v else 0) ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hzero : ((kahnAllPairs rep).map fun u =>
            if st.removed u = false then (kahnOut M rep inV u).count v else 0).sum = 0 := by
          have hc : ((kahnAllPairs rep).map fun u =>
              if st.removed u = false then (kahnOut M rep inV u).count v else 0) =
              (kahnAllPairs rep).map fun _ => 0 :=
            List.map_congr_left fun u hu => hall0 u hu
          rw [hc, list_sum_map_const, mul_zero]
        exact hdeg_ne hzero
      rcases hex_pos with ⟨u, _, hpos⟩
      split_ifs at hpos with hur
      · have hmem : v ∈ kahnOut M rep inV u := List.count_pos_iff.mp (Nat.pos_of_ne_zero hpos)
        exact ⟨u, ((mem_kahnOut_iff M rep inV u v).mp hmem).1, hur, hmem⟩
      · exact absurd rfl hpos
    -- Walk backwards `N + 1` steps to extract a directed cycle by pigeonhole.
    let seq : ℕ → {v : Q × Q // inV v = true ∧ st.removed v = false} :=
      Nat.rec ⟨v₀, hv₀V, hv₀F⟩ fun _ cur =>
        let h := hpred cur.1 cur.2.1 cur.2.2
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
    have hstep_seq : ∀ k, (seq k).1 ∈ kahnOut M rep inV (seq (k + 1)).1 := by
      intro k
      exact (Classical.choose_spec (hpred (seq k).1 (seq k).2.1 (seq k).2.2)).2.2
    have hpath_seq : ∀ i j, i < j →
        Relation.TransGen (fun x y => y ∈ kahnOut M rep inV x) (seq j).1 (seq i).1 := by
      intro i j hij
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hik : i = k
        · subst hik; exact Relation.TransGen.single (hstep_seq i)
        · exact Relation.TransGen.head (hstep_seq k) (ih (by omega))
    have hfinQ : Finite (Q × Q) :=
      Finite.of_surjective (fun i : Fin (kahnAllPairs rep).length => (kahnAllPairs rep)[i])
        (fun x => by
          rcases List.getElem_of_mem (mem_kahnAllPairs rep x) with ⟨i, hi, hEq⟩
          exact ⟨⟨i, hi⟩, hEq⟩)
    have hnot_inj : ¬ Function.Injective (fun k : ℕ => (seq k).1) :=
      fun hinj => @not_finite ℕ inferInstance (Finite.of_injective _ hinj)
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hEq, hne⟩
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hcyc := hpath_seq i j hij
      rw [hEq] at hcyc
      exact hacyc (seq j).1 hcyc
    · have hcyc := hpath_seq j i hji
      rw [hEq] at hcyc
      exact hacyc (seq j).1 hcyc

theorem kahnWork_le [Fintype α] [Fintype Q] (M : PDFA α Q) (rep : M.AdjRep)
    (inV : Q × Q → Bool) :
    kahnWork M rep inV ≤ 2 * (Fintype.card Q) ^ 2 + 2 * Fintype.card Q * M.numEdges := by
  have hsum_out : ((kahnAllPairs rep).map fun u => (kahnOut M rep inV u).length).sum ≤
      Fintype.card Q * M.numEdges := by
    have h1 : ((kahnAllPairs rep).map fun u => (kahnOut M rep inV u).length).sum ≤
        ((kahnAllPairs rep).map fun u => (rep.outList u.1).length).sum :=
      list_sum_map_le _ _ _ fun u _ => kahnOut_length_le M rep inV u
    have h2 : ((kahnAllPairs rep).map fun u => (rep.outList u.1).length).sum =
        Fintype.card Q * M.numEdges := by
      unfold kahnAllPairs
      have hsum_flatMap : ∀ (l : List Q) (g : Q → List ℕ),
          (l.flatMap g).sum = (l.map fun p => (g p).sum).sum := by
        intro l g
        induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [List.map_flatMap, hsum_flatMap]
      have hinner : ∀ p ∈ rep.states,
          ((rep.states.map fun q => (p, q)).map fun u => (rep.outList u.1).length).sum =
            Fintype.card Q * (rep.outList p).length := by
        intro p _
        rw [List.map_map]
        have hc : (rep.states.map ((fun u : Q × Q => (rep.outList u.1).length) ∘ fun q => (p, q))) =
            rep.states.map fun _ => (rep.outList p).length := by
          apply List.map_congr_left
          intro q _; rfl
        rw [hc, list_sum_map_const, rep.states_length]
      have hcongr : (rep.states.map fun p =>
          ((rep.states.map fun q => (p, q)).map fun u => (rep.outList u.1).length).sum) =
          rep.states.map fun p => Fintype.card Q * (rep.outList p).length :=
        List.map_congr_left hinner
      rw [hcongr, list_sum_map_mul_left, rep.sum_outList_length]
    omega
  have hsum_one_out : ((kahnAllPairs rep).map fun u => 1 + (kahnOut M rep inV u).length).sum ≤
      (Fintype.card Q) ^ 2 + Fintype.card Q * M.numEdges := by
    rw [list_sum_map_add, list_sum_map_const, kahnAllPairs_length, mul_one]
    omega
  have hpot := (kahnLoop_pot_and_term M rep inV ((kahnAllPairs rep).length + 1)
    (kahnInit_inv M rep inV)).1
  have hsteps_le : (kahnRun M rep inV).steps ≤
      ((kahnAllPairs rep).map fun u => 1 + (kahnOut M rep inV u).length).sum := by
    unfold kahnRun
    have h1 : (kahnLoop M rep inV ((kahnAllPairs rep).length + 1) (kahnInit M rep inV)).steps ≤
        kahnPot M rep inV
          (kahnLoop M rep inV ((kahnAllPairs rep).length + 1) (kahnInit M rep inV)) := by
      unfold kahnPot; omega
    have hinit : kahnPot M rep inV (kahnInit M rep inV) =
        ((kahnAllPairs rep).map fun u => 1 + (kahnOut M rep inV u).length).sum := by
      simp [kahnPot, kahnInit]
    omega
  have h2a : 2 * Fintype.card Q * M.numEdges = 2 * (Fintype.card Q * M.numEdges) := by ring
  unfold kahnWork
  omega

end Kahn

/-! ### Complete Repaired Algorithm 1 (`uwTester`) and `O(n² + nm)` Work Bound -/

section AlgorithmDefs

variable {α : Type u} {Q : Type v} [DecidableEq α] [DecidableEq Q]

/-- **Repaired Algorithm 1 (`UW-Tester`, `main.tex:505-549`)** using the sharp cap-3 incoming-label
selection `computeLam3`, table propagation `uwPropRun`, and Kahn acyclicity testing
`kahnIsAcyclic`. -/
def uwTester (M : PDFA α Q) (rep : M.AdjRep) : Bool :=
  let lam3 := computeLam3 rep
  let table := (uwPropRun M rep lam3).table
  let inV : Q × Q → Bool := fun pq => decide (pq.1 ≠ pq.2) && decide (2 ≤ (table pq.1 pq.2).length)
  kahnIsAcyclic M rep inV

/-- Total elementary work of `uwTester` across all 4 phases (`main.tex:552-561`). -/
def uwTesterWork (M : PDFA α Q) (rep : M.AdjRep) : ℕ :=
  let lam3 := computeLam3 rep
  let st := uwPropRun M rep lam3
  let inV : Q × Q → Bool :=
    fun pq => decide (pq.1 ≠ pq.2) && decide (2 ≤ (st.table pq.1 pq.2).length)
  lam3Work rep + uwBaseWork rep lam3 + st.steps + kahnWork M rep inV

/-- **Correctness of Repaired Algorithm 1 (`main.tex:492-549`)**: for every finite minimum trimmed
DFA `M` with adjacency-list representation `rep`, `uwTester M rep = true` if and only if
`M.accepts` is universally Wheeler. -/
theorem uwTester_eq_true_iff [Finite α] [Finite Q] (M : PDFA α Q) (hM : M.IsMinimalTrimmed)
    (rep : M.AdjRep) :
    uwTester M rep = true ↔ IsUniversallyWheeler M.accepts := by
  let lam3 := computeLam3 rep
  let st := uwPropRun M rep lam3
  let inV : Q × Q → Bool :=
    fun pq => decide (pq.1 ≠ pq.2) && decide (2 ≤ (st.table pq.1 pq.2).length)
  have hcap3 : M.IsMaximalIncomingCap 3 (fun q => {a | a ∈ lam3 q}) :=
    computeLam3_isMaximalCap3 rep
  have hinV_iff : ∀ pq : Q × Q, inV pq = true ↔ pq ∈ M.uwGraphVerts := by
    intro ⟨p, q⟩
    rw [M.mem_uwGraphVerts_iff]
    dsimp only [inV]
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hpq, hlen⟩
      refine ⟨hpq, (M.intertwined_iff_two_le_ncard_pTable hpq).mpr ?_⟩
      rw [M.two_le_ncard_pTable_iff_two_le_ncard_pTableApprox_cap3 hM.1 hcap3 p q]
      exact (uwPropRun_two_le_iff hM.1 rep lam3 hpq).mp hlen
    · rintro ⟨hpq, hint⟩
      refine ⟨hpq, (uwPropRun_two_le_iff hM.1 rep lam3 hpq).mpr ?_⟩
      rw [← M.two_le_ncard_pTable_iff_two_le_ncard_pTableApprox_cap3 hM.1 hcap3 p q]
      exact (M.intertwined_iff_two_le_ncard_pTable hpq).mp hint
  have hedge_iff : ∀ u v : Q × Q, v ∈ kahnOut M rep inV u ↔ M.uwGraphEdge u v := by
    intro u v
    rw [mem_kahnOut_iff, M.uwGraphEdge_iff, hinV_iff u, hinV_iff v]
  rw [isUniversallyWheeler_iff_uwGraphAcyclic_of_minimal M hM, PDFA.uwGraphAcyclic_iff]
  change kahnIsAcyclic M rep inV = true ↔ _
  rw [kahnIsAcyclic_eq_true_iff]
  have htrans_iff : ∀ u v : Q × Q,
      Relation.TransGen (fun x y => y ∈ kahnOut M rep inV x) u v ↔
        Relation.TransGen M.uwGraphEdge u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | single hxy => exact Relation.TransGen.single ((hedge_iff _ _).mp hxy)
      | tail _ hxy ih => exact Relation.TransGen.tail ih ((hedge_iff _ _).mp hxy)
    · intro h
      induction h with
      | single hxy => exact Relation.TransGen.single ((hedge_iff _ _).mpr hxy)
      | tail _ hxy ih => exact Relation.TransGen.tail ih ((hedge_iff _ _).mpr hxy)
  simp_rw [htrans_iff]

/-- **Running-time bound of Repaired Algorithm 1 (`main.tex:552-561`)**: total elementary work is
at most `24 n² + 6 n m + m` (i.e. `O(n² + nm)`, independent of alphabet size `|Σ|`), where
`n = Fintype.card Q` and `m = M.numEdges`. -/
theorem uwTesterWork_le [Fintype α] [Fintype Q] (M : PDFA α Q) (rep : M.AdjRep) :
    uwTesterWork M rep ≤
      24 * (Fintype.card Q) ^ 2 + 6 * Fintype.card Q * M.numEdges + M.numEdges := by
  unfold uwTesterWork
  dsimp only
  let lam3 := computeLam3 rep
  let st := uwPropRun M rep lam3
  let inV : Q × Q → Bool :=
    fun pq => decide (pq.1 ≠ pq.2) && decide (2 ≤ (st.table pq.1 pq.2).length)
  have h1 : lam3Work rep = Fintype.card Q + M.numEdges := lam3Work_eq rep
  have hlen : ∀ r, (lam3 r).length ≤ 3 := computeLam3_len_le rep
  have h2 := uwBaseWork_le rep lam3 hlen
  have h3 := uwPropRun_steps_le M rep lam3 hlen
  have h4 := kahnWork_le M rep inV
  have hn_le_sq : Fintype.card Q ≤ (Fintype.card Q) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self _
  have h6 : 4 * Fintype.card Q * M.numEdges + 2 * Fintype.card Q * M.numEdges =
      6 * Fintype.card Q * M.numEdges := by ring
  have hst_eq : st.steps = (uwPropRun M rep lam3).steps := rfl
  change lam3Work rep + uwBaseWork rep lam3 + st.steps + kahnWork M rep inV ≤ _
  omega

end AlgorithmDefs

/-! ### Concrete non-vacuity evaluations of Repaired Algorithm 1 -/

/-- Non-vacuity witness: repaired Algorithm 1 (`uwTester`) returns `false` on `cap2CounterDFA`,
confirming that the cap-3 repair catches the non-universally-Wheeler language missed by cap 2. -/
theorem uwTester_cap2CounterDFA :
    ∀ rep : cap2CounterDFA.AdjRep, uwTester cap2CounterDFA rep = false := by
  intro rep
  cases h : uwTester cap2CounterDFA rep with
  | false => rfl
  | true =>
    have hUW := (uwTester_eq_true_iff cap2CounterDFA cap2CounterDFA_isMinimalTrimmed rep).mp h
    exact absurd hUW algo1_cap2_counterexample.1

/-- Non-vacuity witness: repaired Algorithm 1 returns `false` on `ex2DFA` (`L ∉ UW`) and `true`
on `ex2ComplDFA` (`Lᶜ ∈ UW`). -/
theorem uwTester_ex2_witnesses :
    (∀ rep : ex2DFA.AdjRep, uwTester ex2DFA rep = false) ∧
    (∀ rep : ex2ComplDFA.AdjRep, uwTester ex2ComplDFA rep = true) := by
  refine ⟨?_, ?_⟩
  · intro rep
    cases h : uwTester ex2DFA rep with
    | false => rfl
    | true =>
      have hUW := (uwTester_eq_true_iff ex2DFA ex2DFA_isMinimalTrimmed rep).mp h
      exact absurd hUW not_closed_under_compl_isUniversallyWheeler.2.2.2
  · intro rep
    exact (uwTester_eq_true_iff ex2ComplDFA ex2ComplDFA_isMinimalTrimmed rep).mpr
      (by
        rw [ex2ComplDFA_accepts]
        exact not_closed_under_compl_isUniversallyWheeler.2.2.1)

end Papers.arxiv_2504_19537


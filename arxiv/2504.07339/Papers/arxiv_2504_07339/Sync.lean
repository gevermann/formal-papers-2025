module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.Intersection
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Equivalence of Synchronous and Liberal Weakly Fair Distributed Automata

This module formalizes Proposition `prop:sync` (`main.tex:243-246`, originally Esparza–Reiter
Lemma 3 (5) and Theorem 5) unconditionally under standard Lean axioms: for all
`xy ∈ {d, D}{a, A}`, the classes `xyf` (`xysf`) and `xy$f` have the same expressive power,
with explicit constructive translations in both directions.

## Main definitions

* `liberalToSync`: converts any `xysf`-automaton into an equivalent `xy$f`-automaton.
* `syncStableMachine`: modulo-3 alpha-synchronizer simulating a synchronous machine under
  liberal weak fairness for stable consensus (`A`).
* `SyncHaltState`, `syncHaltMachine`: halting-preserving modulo-3 alpha-synchronizer for (`a`).
* `syncToLiberal`: converts any `xy$f`-automaton into an equivalent `xysf`-automaton.

## Main results

* `liberalToSync_spec`: `liberalToSync` preserves class and language.
* `syncToLiberal_spec`: `syncToLiberal` preserves class and language.
* `prop_sync`: Proposition `prop:sync` (`main.tex:243-246`).
-/

public section

namespace Papers.arxiv_2504_07339

universe u v w

/-! ### Direction 1: `xysf` to `xy$f` -/

/-- The synchronous schedule is a weakly fair liberal schedule. -/
theorem syncSchedule_mem_liberal_weak {Λ : Type v} (G : LabelledGraph.{u, v} Λ) :
    syncSchedule G ∈ (stdScheduler.{u, v} .liberal .weak).fair G := by
  rw [stdScheduler_fair_weak_iff, permittedSet_liberal, isSchedule_iff]
  refine ⟨fun _ ↦ Set.mem_univ _, fun v N ↦ ⟨N, le_rfl, ?_⟩⟩
  rw [syncSchedule_apply]
  exact Set.mem_univ v

/-- Convert an `xysf`-distributed automaton into an equivalent `xy$f`-distributed automaton
using the exact same underlying machine. -/
def liberalToSync {Λ : Type v} {det : Detection} {acc : Acceptance}
    (A : DistributedAutomaton.{u, v} Λ) (hcls : A.InClass ⟨det, acc, .liberal, .weak⟩) :
    DistributedAutomaton.{u, v} Λ where
  Q := A.Q
  machine := A.machine
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G _
    have hsched : A.scheduler = stdScheduler .liberal .weak := ((A.inClass_iff _).mp hcls).2
    have hmem : syncSchedule G ∈ A.scheduler.fair G := hsched.symm ▸ syncSchedule_mem_liberal_weak G
    rcases (isConsistentOn_iff _ _ _).mp A.consistent G (Set.mem_univ G) with hacc | hrej
    · exact Or.inl (by rw [syncRun_eq_inducedRun]; exact hacc (syncSchedule G) hmem)
    · exact Or.inr (by rw [syncRun_eq_inducedRun]; exact hrej (syncSchedule G) hmem)

/-- `liberalToSync` belongs to `xy$f` and accepts the exact same language as `A`. -/
theorem liberalToSync_spec {Λ : Type v} {det : Detection} {acc : Acceptance}
    (A : DistributedAutomaton.{u, v} Λ) (hcls : A.InClass ⟨det, acc, .liberal, .weak⟩) :
    (liberalToSync A hcls).InClass ⟨det, acc, .sync, .weak⟩ ∧
    (liberalToSync A hcls).language = A.language := by
  have hsched : A.scheduler = stdScheduler .liberal .weak := ((A.inClass_iff _).mp hcls).2
  refine ⟨(RestrictedAutomaton.inClass_iff _ _).mpr ⟨((A.inClass_iff _).mp hcls).1, rfl⟩, ?_⟩
  ext G
  simp only [RestrictedAutomaton.mem_language_iff]
  rw [RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
  simp only [Set.mem_univ, true_and, liberalToSync]
  have hmem : syncSchedule G ∈ A.scheduler.fair G := hsched.symm ▸ syncSchedule_mem_liberal_weak G
  constructor
  · intro hsync
    rcases (isConsistentOn_iff _ _ _).mp A.consistent G (Set.mem_univ G) with hacc | hrej
    · exact (A.accepts_iff G).mpr ⟨Set.mem_univ G, hacc⟩
    · exfalso
      rw [syncRun_eq_inducedRun] at hsync
      exact not_acceptingRun_and_rejectingRun A.machine hsync (hrej (syncSchedule G) hmem)
  · intro hacc
    rw [syncRun_eq_inducedRun]
    exact ((A.accepts_iff G).mp hacc).2 (syncSchedule G) hmem

/-! ### Direction 2A: Modulo-3 Alpha-Synchronizer for Stable Consensus (`y = A`) -/

/-- Auxiliary `ZMod 3` comparison: if `a ≤ b + 1` and `b ≤ a + 1`, then `(b : ZMod 3) = a - 1`
iff `b + 1 = a`. -/
private theorem zmod3_eq_sub_one_iff {a b : ℕ} (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    (b : ZMod 3) = (a : ZMod 3) - 1 ↔ b + 1 = a := by
  constructor
  · intro h
    by_cases h1 : b + 1 = a
    · exact h1
    · exfalso
      have hcases : b = a ∨ b = a + 1 := by omega
      rcases hcases with rfl | rfl
      · have h0 : (0 : ZMod 3) = -1 := by
          have := congrArg (fun x : ZMod 3 ↦ x - (b : ZMod 3)) h
          simp at this
        exact absurd h0 (by decide)
      · have h1' : (1 : ZMod 3) = -1 := by
          have := congrArg (fun x : ZMod 3 ↦ x - (a : ZMod 3)) h
          push_cast at this
          simpa [add_sub_cancel_left] using this
        exact absurd h1' (by decide)
  · rintro rfl
    push_cast
    rw [add_sub_cancel_right]

private theorem zmod3_add_one_ne_self (r : ZMod 3) : r + 1 ≠ r := by
  intro h
  have : (1 : ZMod 3) = 0 := by
    have := congrArg (fun x : ZMod 3 ↦ x - r) h
    simp at this
  exact absurd this (by decide)

/-- Projection map used by a node at round `r` in the stable-consensus alpha-synchronizer. -/
def syncStableProj {Q : Type w} (r : ZMod 3) : ZMod 3 × Q × Q → Option Q
  | (r', prev', curr') =>
    if r' = r then some curr'
    else if r' = r + 1 then some prev'
    else none

/-- Evaluation equation for `syncStableProj`. -/
theorem syncStableProj_eq {Q : Type w} (r r' : ZMod 3) (prev' curr' : Q) :
    syncStableProj r (r', prev', curr') =
      if r' = r then some curr' else if r' = r + 1 then some prev' else none := by rfl

/-- Modulo-3 alpha-synchronizer for stable consensus (`y = A`).
State `(r, prev, curr)` stores `round : ZMod 3`, previous synchronous state `prev`, and
current synchronous state `curr`. -/
noncomputable def syncStableMachine {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) : DistributedMachine Λ (ZMod 3 × Q × Q) where
  beta := M.beta
  beta_pos := M.beta_pos
  finiteQ := by
    have := M.finiteQ
    infer_instance
  init l := (0, M.init l, M.init l)
  delta s N :=
    have hfin : Finite (ZMod 3 × Q × Q) := by
      have := M.finiteQ
      infer_instance
    let r := s.1
    let curr := s.2.2
    let _ := Classical.propDecidable (∃ p c : Q, 0 < (N (r - 1, p, c)).val)
    if ∃ p c : Q, 0 < (N (r - 1, p, c)).val then
      s
    else
      let N_sync := projNbhdCount hfin (syncStableProj r) M.beta M.beta N
      (r + 1, curr, M.delta curr N_sync)
  accept := { s | s.2.2 ∈ M.accept }
  reject := { s | s.2.2 ∈ M.reject }
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    intro s ha hr
    exact Set.disjoint_left.mp M.disjoint_accept_reject ha hr

/-- Counting bound of `syncStableMachine`. -/
theorem syncStableMachine_beta {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    (syncStableMachine M).beta = M.beta := by rfl

/-- Initial state of `syncStableMachine`. -/
theorem syncStableMachine_init {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) (l : Λ) :
    (syncStableMachine M).init l = (0, M.init l, M.init l) := by rfl

/-- Accepting states of `syncStableMachine`. -/
theorem syncStableMachine_mem_accept_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (s : ZMod 3 × Q × Q) : s ∈ (syncStableMachine M).accept ↔ s.2.2 ∈ M.accept := by rfl

/-- Rejecting states of `syncStableMachine`. -/
theorem syncStableMachine_mem_reject_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (s : ZMod 3 × Q × Q) : s ∈ (syncStableMachine M).reject ↔ s.2.2 ∈ M.reject := by rfl

/-- Wait branch of `syncStableMachine.delta` when a lagging neighbour is present. -/
theorem syncStableMachine_delta_wait {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (s : ZMod 3 × Q × Q)
    (N : ZMod 3 × Q × Q → Fin ((syncStableMachine M).beta + 1))
    (h : ∃ p c : Q, 0 < (N (s.1 - 1, p, c)).val) :
    (syncStableMachine M).delta s N = s := by
  classical
  simp only [syncStableMachine, h, ↓reduceIte]

/-- Step branch of `syncStableMachine.delta` when no neighbour lags behind. -/
theorem syncStableMachine_delta_step {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (s : ZMod 3 × Q × Q)
    (N : ZMod 3 × Q × Q → Fin ((syncStableMachine M).beta + 1))
    (h : ¬ ∃ p c : Q, 0 < (N (s.1 - 1, p, c)).val) :
    (syncStableMachine M).delta s N =
      (s.1 + 1, s.2.2, M.delta s.2.2 (projNbhdCount (syncStableMachine M).finiteQ
        (syncStableProj s.1) M.beta (syncStableMachine M).beta N)) := by
  classical
  simp only [syncStableMachine, h, ↓reduceIte]

/-- Logical clock tracked inductively along an asynchronous schedule `σ` for `syncStableMachine`. -/
private noncomputable def clockStable {Λ : Type v} (G : LabelledGraph.{u, v} Λ)
    (σ : ℕ → Set G.V) : ℕ → G.V → ℕ
  | 0, _ => 0
  | i + 1, v =>
    let T := clockStable G σ i
    let _ := Classical.propDecidable (v ∈ σ i ∧ ∀ w, G.graph.Adj v w → T v ≤ T w)
    if v ∈ σ i ∧ ∀ w, G.graph.Adj v w → T v ≤ T w then T v + 1 else T v

private theorem clockStable_succ_pos {Λ : Type v} (G : LabelledGraph.{u, v} Λ)
    (σ : ℕ → Set G.V) (i : ℕ) (v : G.V)
    (h : v ∈ σ i ∧ ∀ w, G.graph.Adj v w → clockStable G σ i v ≤ clockStable G σ i w) :
    clockStable G σ (i + 1) v = clockStable G σ i v + 1 := by
  dsimp only [clockStable]
  split_ifs
  rfl

private theorem clockStable_succ_neg {Λ : Type v} (G : LabelledGraph.{u, v} Λ)
    (σ : ℕ → Set G.V) (i : ℕ) (v : G.V)
    (h : ¬ (v ∈ σ i ∧ ∀ w, G.graph.Adj v w → clockStable G σ i v ≤ clockStable G σ i w)) :
    clockStable G σ (i + 1) v = clockStable G σ i v := by
  classical
  simp only [clockStable, h, ↓reduceIte]

private theorem clockStable_mono {Λ : Type v} (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V)
    (v : G.V) {i j : ℕ} (hij : i ≤ j) : clockStable G σ i v ≤ clockStable G σ j v := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply le_trans ih
    by_cases h : v ∈ σ k ∧ ∀ w, G.graph.Adj v w → clockStable G σ k v ≤ clockStable G σ k w
    · rw [clockStable_succ_pos G σ k v h]; omega
    · rw [clockStable_succ_neg G σ k v h]

private theorem clockStable_adj_le {Λ : Type v} (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V)
    (i : ℕ) : ∀ u w, G.graph.Adj u w → clockStable G σ i u ≤ clockStable G σ i w + 1 := by
  induction i with
  | zero => intro _ _ _; simp [clockStable]
  | succ i ih =>
    intro u w hadj
    have hwm : clockStable G σ i w ≤ clockStable G σ (i + 1) w :=
      clockStable_mono G σ w (Nat.le_succ i)
    by_cases hu : u ∈ σ i ∧ ∀ w', G.graph.Adj u w' → clockStable G σ i u ≤ clockStable G σ i w'
    · rw [clockStable_succ_pos G σ i u hu]
      have := hu.2 w hadj
      omega
    · rw [clockStable_succ_neg G σ i u hu]
      have := ih u w hadj
      omega

private theorem syncStableMachine_invariant {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) :
    ∀ v : G.V,
      (inducedRun (syncStableMachine M) G σ i v).1 = (clockStable G σ i v : ZMod 3) ∧
      (inducedRun (syncStableMachine M) G σ i v).2.2 = syncRun M G (clockStable G σ i v) v ∧
      (0 < clockStable G σ i v →
        (inducedRun (syncStableMachine M) G σ i v).2.1 =
          syncRun M G (clockStable G σ i v - 1) v) := by
  classical
  induction i with
  | zero =>
    intro v
    refine ⟨?_, ?_, fun h ↦ by cases h⟩
    · simp [inducedRun_zero, syncStableMachine, clockStable]
    · simp [inducedRun_zero, syncStableMachine, clockStable, syncRun_zero]
  | succ i ih =>
    intro v
    set T := clockStable G σ i
    set C' := inducedRun (syncStableMachine M) G σ i
    have hclock_adj : ∀ u w, G.graph.Adj u w → T u ≤ T w + 1 := clockStable_adj_le G σ i
    have hbehind_iff : (∃ p c : Q, 0 < (nbhdCount (syncStableMachine M) G C' v
        ((T v : ZMod 3) - 1, p, c)).val) ↔ ¬ (∀ w, G.graph.Adj v w → T v ≤ T w) := by
      constructor
      · rintro ⟨p, c, hpos⟩ hall
        obtain ⟨w, hadj, hcw⟩ := (nbhdCount_pos_iff _ G C' v _).mp hpos
        have hrw := (ih w).1
        rw [hcw] at hrw
        have hle1 := hclock_adj v w hadj
        have hle2 := hclock_adj w v hadj.symm
        have heq := (zmod3_eq_sub_one_iff hle1 hle2).mp hrw.symm
        have := hall w hadj
        omega
      · intro hnot
        push Not at hnot
        rcases hnot with ⟨w, hadj, hlt⟩
        have hle1 := hclock_adj v w hadj
        have hle2 := hclock_adj w v hadj.symm
        have heq : T w + 1 = T v := by omega
        have hrw : (C' w).1 = (T v : ZMod 3) - 1 := by
          rw [(ih w).1]
          exact (zmod3_eq_sub_one_iff hle1 hle2).mpr heq
        refine ⟨(C' w).2.1, (C' w).2.2, (nbhdCount_pos_iff _ G C' v _).mpr ⟨w, hadj, ?_⟩⟩
        exact Prod.ext hrw rfl
    rw [inducedRun_succ]
    by_cases hv : v ∈ σ i
    · rw [stepConfig_of_mem _ G hv]
      by_cases hall : ∀ w, G.graph.Adj v w → T v ≤ T w
      · have hclock_next : clockStable G σ (i + 1) v = T v + 1 :=
          clockStable_succ_pos G σ i v ⟨hv, hall⟩
        have hnot_behind : ¬ (∃ p c : Q, 0 < (nbhdCount (syncStableMachine M) G C' v
            ((C' v).1 - 1, p, c)).val) := by
          rw [(ih v).1]
          exact mt hbehind_iff.mp (not_not.mpr hall)
        rw [syncStableMachine_delta_step M (C' v) _ hnot_behind, hclock_next]
        have hproj : projNbhdCount (syncStableMachine M).finiteQ
            (syncStableProj (C' v).1) M.beta (syncStableMachine M).beta
            (nbhdCount (syncStableMachine M) G C' v) =
            nbhdCount M G (syncRun M G (T v)) v := by
          refine projNbhdCount_eq_nbhdCount (syncStableMachine M) M le_rfl
            (syncStableProj (C' v).1) G C' (syncRun M G (T v)) v fun w hadj ↦ ?_
          have hle1 : T v ≤ T w := hall w hadj
          have hle2 : T w ≤ T v + 1 := hclock_adj w v hadj.symm
          rcases (by omega : T w = T v ∨ T w = T v + 1) with htw | htw
          · have hr : (C' w).1 = (C' v).1 := by rw [(ih w).1, (ih v).1, htw]
            dsimp only [syncStableProj]
            simp only [hr, ↓reduceIte, (ih w).2.1, htw]
          · have hr : (C' w).1 = (C' v).1 + 1 := by
              rw [(ih w).1, (ih v).1, htw]; push_cast; rfl
            dsimp only [syncStableProj]
            rw [hr]
            simp only [zmod3_add_one_ne_self, ↓reduceIte, (ih w).2.2 (by omega), htw,
              Nat.add_sub_cancel]
        rw [hproj, (ih v).1, (ih v).2.1]
        refine ⟨by push_cast; rfl, ?_, fun _ ↦ by simp⟩
        exact (syncRun_succ M G (T v) v).symm
      · have hclock_next : clockStable G σ (i + 1) v = T v :=
          clockStable_succ_neg G σ i v (fun h ↦ hall h.2)
        have hbehind : ∃ p c : Q, 0 < (nbhdCount (syncStableMachine M) G C' v
            ((C' v).1 - 1, p, c)).val := by
          rw [(ih v).1]
          exact hbehind_iff.mpr hall
        rw [syncStableMachine_delta_wait M (C' v) _ hbehind, hclock_next]
        exact ih v
    · rw [stepConfig_of_not_mem _ G hv]
      have hclock_next : clockStable G σ (i + 1) v = T v :=
        clockStable_succ_neg G σ i v (fun h ↦ hv h.1)
      rw [hclock_next]
      exact ih v

private theorem clockStable_unbounded {Λ : Type v} (G : LabelledGraph.{u, v} Λ)
    {σ : ℕ → Set G.V} (hsched : IsSchedule G σ) (K : ℕ) :
    ∃ I : ℕ, ∀ i ≥ I, ∀ v : G.V, K ≤ clockStable G σ i v := by
  classical
  rw [isSchedule_iff] at hsched
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  induction K with
  | zero => exact ⟨0, fun _ _ _ ↦ Nat.zero_le _⟩
  | succ K ih =>
    rcases ih with ⟨I₀, hI₀⟩
    have hv_step : ∀ v : G.V, ∃ t : ℕ, K + 1 ≤ clockStable G σ t v := by
      intro v
      obtain ⟨j, hj, hsel⟩ := hsched v I₀
      refine ⟨j + 1, ?_⟩
      by_cases hgt : K + 1 ≤ clockStable G σ j v
      · exact le_trans hgt (clockStable_mono G σ v (Nat.le_succ j))
      · have heq : clockStable G σ j v = K := by
          have := hI₀ j hj v
          omega
        have hall : ∀ w, G.graph.Adj v w → clockStable G σ j v ≤ clockStable G σ j w :=
          fun w _ ↦ heq ▸ hI₀ j hj w
        rw [clockStable_succ_pos G σ j v ⟨hsel, hall⟩, heq]
    let I := Finset.univ.sup fun v : G.V ↦ (hv_step v).choose
    refine ⟨I, fun i hi v ↦ ?_⟩
    have hv_le : (hv_step v).choose ≤ I :=
      Finset.le_sup (f := fun v ↦ (hv_step v).choose) (Finset.mem_univ v)
    exact le_trans (hv_step v).choose_spec (clockStable_mono G σ v (le_trans hv_le hi))

/-! ### Direction 2B: Halting-Preserving Alpha-Synchronizer (`y = a`) -/

/-- State type of the halting-preserving modulo-3 alpha-synchronizer (`y = a`). -/
inductive SyncHaltState (Q : Type w) : Type w
  /-- Active node executing synchronous step with modulo-3 round, previous state, current state. -/
  | running (r : ZMod 3) (prev : Q) (curr : Q)
  /-- Halted node that has entered `Y ∪ N` after all neighbours reached its halting round. -/
  | halted (q : Q)

private instance {Q : Type w} [Finite Q] : Finite (SyncHaltState Q) := by
  let f : (ZMod 3 × Q × Q) ⊕ Q → SyncHaltState Q
    | .inl (r, p, c) => .running r p c
    | .inr q => .halted q
  refine Finite.of_surjective f ?_
  rintro (⟨r, p, c⟩ | ⟨q⟩)
  · exact ⟨.inl (r, p, c), rfl⟩
  · exact ⟨.inr q, rfl⟩

/-- Projection map for a running node at round `r` in the halting alpha-synchronizer. -/
def syncHaltProj {Q : Type w} (r : ZMod 3) : SyncHaltState Q → Option Q
  | .running r' prev' curr' =>
    if r' = r then some curr'
    else if r' = r + 1 then some prev'
    else none
  | .halted q' => some q'

/-- Evaluation of `syncHaltProj` on a running state. -/
theorem syncHaltProj_running {Q : Type w} (r r' : ZMod 3) (prev' curr' : Q) :
    syncHaltProj r (.running r' prev' curr') =
      if r' = r then some curr' else if r' = r + 1 then some prev' else none := by rfl

/-- Evaluation of `syncHaltProj` on a halted state. -/
theorem syncHaltProj_halted {Q : Type w} (r : ZMod 3) (q' : Q) :
    syncHaltProj r (.halted q') = some q' := by rfl

/-- Halting-preserving modulo-3 alpha-synchronizer simulating a synchronous halting machine `M`
under liberal weak fairness. -/
noncomputable def syncHaltMachine {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) : DistributedMachine Λ (SyncHaltState Q) where
  beta := M.beta
  beta_pos := M.beta_pos
  finiteQ := by
    have := M.finiteQ
    infer_instance
  init l :=
    let _ := Classical.propDecidable (M.init l ∈ M.accept ∪ M.reject)
    if M.init l ∈ M.accept ∪ M.reject then .halted (M.init l)
    else .running 0 (M.init l) (M.init l)
  delta s N :=
    have hfin : Finite (SyncHaltState Q) := by
      have := M.finiteQ
      infer_instance
    match s with
    | .halted q => .halted q
    | .running r prev curr =>
      let _ := Classical.propDecidable (∃ p c : Q, 0 < (N (.running (r - 1) p c)).val)
      let _ := Classical.propDecidable (curr ∈ M.accept ∪ M.reject)
      if ∃ p c : Q, 0 < (N (.running (r - 1) p c)).val then
        .running r prev curr
      else if curr ∈ M.accept ∪ M.reject then
        .halted curr
      else
        let N_sync := projNbhdCount hfin (syncHaltProj r) M.beta M.beta N
        .running (r + 1) curr (M.delta curr N_sync)
  accept := { s | ∃ q ∈ M.accept, s = .halted q }
  reject := { s | ∃ q ∈ M.reject, s = .halted q }
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    rintro s ⟨q₁, ha, rfl⟩ ⟨q₂, hr, heq⟩
    cases heq
    exact Set.disjoint_left.mp M.disjoint_accept_reject ha hr

/-- Counting bound of `syncHaltMachine`. -/
theorem syncHaltMachine_beta {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    (syncHaltMachine M).beta = M.beta := by rfl

/-- Initial state of `syncHaltMachine` when `M.init l` is already halting. -/
theorem syncHaltMachine_init_of_mem {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) {l : Λ}
    (h : M.init l ∈ M.accept ∪ M.reject) :
    (syncHaltMachine M).init l = .halted (M.init l) := by
  classical
  simp only [syncHaltMachine, h, ↓reduceIte]

/-- Initial state of `syncHaltMachine` when `M.init l` is not halting. -/
theorem syncHaltMachine_init_of_not_mem {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {l : Λ} (h : M.init l ∉ M.accept ∪ M.reject) :
    (syncHaltMachine M).init l = .running 0 (M.init l) (M.init l) := by
  classical
  simp only [syncHaltMachine, h, ↓reduceIte]

/-- Accepting states of `syncHaltMachine`. -/
theorem syncHaltMachine_mem_accept_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (s : SyncHaltState Q) :
    s ∈ (syncHaltMachine M).accept ↔ ∃ q ∈ M.accept, s = .halted q := by rfl

/-- Rejecting states of `syncHaltMachine`. -/
theorem syncHaltMachine_mem_reject_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (s : SyncHaltState Q) :
    s ∈ (syncHaltMachine M).reject ↔ ∃ q ∈ M.reject, s = .halted q := by rfl

theorem syncHaltMachine_matchesHalt {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    MachineMatchesAcc (syncHaltMachine M) .halt := by
  rw [machineMatchesAcc_halt_iff]
  rintro s (⟨q, _, rfl⟩ | ⟨q, _, rfl⟩) N <;> rfl

/-- Helper predicates on `SyncHaltState`. -/
private def SyncHaltState.isHalted {Q : Type w} : SyncHaltState Q → Prop
  | .running _ _ _ => False
  | .halted _ => True

/-- Logical clock / halt-time tracker for `syncHaltMachine` along schedule `σ`. -/
private noncomputable def clockHalt {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) : ℕ → G.V → ℕ
  | 0, _ => 0
  | i + 1, v =>
    let T := clockHalt M G σ i
    let C' := inducedRun (syncHaltMachine M) G σ i
    match C' v with
    | .halted _ => T v
    | .running r _ curr =>
      let _ := Classical.propDecidable (v ∈ σ i ∧
        ¬ (∃ p c : Q, 0 < (nbhdCount (syncHaltMachine M) G C' v (.running (r - 1) p c)).val) ∧
        curr ∉ M.accept ∪ M.reject)
      if v ∈ σ i ∧
          ¬ (∃ p c : Q, 0 < (nbhdCount (syncHaltMachine M) G C' v (.running (r - 1) p c)).val) ∧
          curr ∉ M.accept ∪ M.reject then
        T v + 1
      else
        T v

private theorem clockHalt_succ_halted {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) (v : G.V) {q : Q}
    (h : inducedRun (syncHaltMachine M) G σ i v = .halted q) :
    clockHalt M G σ (i + 1) v = clockHalt M G σ i v := by
  dsimp only [clockHalt]
  rw [h]

private theorem clockHalt_succ_inc {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) (v : G.V) {r : ZMod 3} {p c : Q}
    (h : inducedRun (syncHaltMachine M) G σ i v = .running r p c)
    (hv : v ∈ σ i)
    (hnb : ¬ ∃ pa ca : Q, 0 < (nbhdCount (syncHaltMachine M) G
      (inducedRun (syncHaltMachine M) G σ i) v (.running (r - 1) pa ca)).val)
    (hnt : c ∉ M.accept ∪ M.reject) :
    clockHalt M G σ (i + 1) v = clockHalt M G σ i v + 1 := by
  classical
  dsimp only [clockHalt]
  rw [h]
  simp only [hv, hnb, hnt, not_false_eq_true, and_self, ↓reduceIte]

private theorem clockHalt_succ_stay {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) (v : G.V) {r : ZMod 3} {p c : Q}
    (h : inducedRun (syncHaltMachine M) G σ i v = .running r p c)
    (hneg : ¬ (v ∈ σ i ∧
      (¬ ∃ pa ca : Q, 0 < (nbhdCount (syncHaltMachine M) G
        (inducedRun (syncHaltMachine M) G σ i) v (.running (r - 1) pa ca)).val) ∧
      c ∉ M.accept ∪ M.reject)) :
    clockHalt M G σ (i + 1) v = clockHalt M G σ i v := by
  classical
  dsimp only [clockHalt]
  rw [h]
  simp only [hneg, ↓reduceIte]

private theorem clockHalt_mono {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (v : G.V) {i j : ℕ} (hij : i ≤ j) :
    clockHalt M G σ i v ≤ clockHalt M G σ j v := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply le_trans ih
    dsimp only [clockHalt]
    cases inducedRun (syncHaltMachine M) G σ k v with
    | halted _ => exact le_rfl
    | running r _ curr =>
      dsimp only []
      split_ifs <;> omega

/-- Halted states are fixed points of `syncHaltMachine.delta`. -/
theorem syncHaltMachine_delta_halted {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (q : Q)
    (N : SyncHaltState Q → Fin ((syncHaltMachine M).beta + 1)) :
    (syncHaltMachine M).delta (.halted q) N = .halted q := by rfl

/-- Wait branch of `syncHaltMachine.delta` when a lagging running neighbour is present. -/
theorem syncHaltMachine_delta_wait {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (r : ZMod 3) (prev curr : Q)
    (N : SyncHaltState Q → Fin ((syncHaltMachine M).beta + 1))
    (h : ∃ p c : Q, 0 < (N (.running (r - 1) p c)).val) :
    (syncHaltMachine M).delta (.running r prev curr) N = .running r prev curr := by
  classical
  simp only [syncHaltMachine, h, ↓reduceIte]

/-- Halt branch of `syncHaltMachine.delta` when no neighbour lags and `curr` is halting. -/
theorem syncHaltMachine_delta_halt {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (r : ZMod 3) (prev curr : Q)
    (N : SyncHaltState Q → Fin ((syncHaltMachine M).beta + 1))
    (hnb : ¬ ∃ p c : Q, 0 < (N (.running (r - 1) p c)).val)
    (hterm : curr ∈ M.accept ∪ M.reject) :
    (syncHaltMachine M).delta (.running r prev curr) N = .halted curr := by
  classical
  simp only [syncHaltMachine, hnb, hterm, ↓reduceIte]

/-- Step branch of `syncHaltMachine.delta` when no neighbour lags and `curr` is non-halting. -/
theorem syncHaltMachine_delta_step {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (r : ZMod 3) (prev curr : Q)
    (N : SyncHaltState Q → Fin ((syncHaltMachine M).beta + 1))
    (hnb : ¬ ∃ p c : Q, 0 < (N (.running (r - 1) p c)).val)
    (hnt : curr ∉ M.accept ∪ M.reject) :
    (syncHaltMachine M).delta (.running r prev curr) N =
      .running (r + 1) curr
        (M.delta curr (projNbhdCount (syncHaltMachine M).finiteQ
          (syncHaltProj r) M.beta (syncHaltMachine M).beta N)) := by
  classical
  simp only [syncHaltMachine, hnb, hnt, ↓reduceIte]

/-- Joint clock-and-state invariant for `syncHaltMachine`. -/
private structure SyncHaltInv {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) : Prop where
  edge_rr : ∀ u w, G.graph.Adj u w →
    ¬ (inducedRun (syncHaltMachine M) G σ i u).isHalted →
    ¬ (inducedRun (syncHaltMachine M) G σ i w).isHalted →
    clockHalt M G σ i u ≤ clockHalt M G σ i w + 1
  edge_rh : ∀ u w, G.graph.Adj u w →
    ¬ (inducedRun (syncHaltMachine M) G σ i u).isHalted →
    (inducedRun (syncHaltMachine M) G σ i w).isHalted →
    clockHalt M G σ i w ≤ clockHalt M G σ i u
  running_ok : ∀ v r p c, inducedRun (syncHaltMachine M) G σ i v = .running r p c →
    r = (clockHalt M G σ i v : ZMod 3) ∧
    c = syncRun M G (clockHalt M G σ i v) v ∧
    (0 < clockHalt M G σ i v → p = syncRun M G (clockHalt M G σ i v - 1) v)
  halted_ok : ∀ v q, inducedRun (syncHaltMachine M) G σ i v = .halted q →
    q ∈ M.accept ∪ M.reject ∧ ∀ t ≥ clockHalt M G σ i v, syncRun M G t v = q

private theorem syncHaltMachine_inv {Λ : Type v} {Q : Type w}
    {M : DistributedMachine Λ Q} (hhalt : MachineMatchesAcc M .halt)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) :
    SyncHaltInv M G σ i := by
  classical
  induction i with
  | zero =>
    refine ⟨fun _ _ _ _ ↦ by simp [clockHalt], fun _ _ _ _ ↦ by simp [clockHalt], ?_, ?_⟩
    · intro v r p c heq
      rw [inducedRun_zero] at heq
      dsimp only [syncHaltMachine] at heq
      split_ifs at heq with hmem
      cases heq
      exact ⟨by simp [clockHalt], by simp [clockHalt, syncRun_zero],
        fun h ↦ by simp [clockHalt] at h⟩
    · intro v q heq
      rw [inducedRun_zero] at heq
      dsimp only [syncHaltMachine] at heq
      split_ifs at heq with hmem
      cases heq
      refine ⟨hmem, fun t _ ↦ ?_⟩
      rw [syncRun_eq_inducedRun]
      have hmem' : inducedRun M G (syncSchedule G) 0 v ∈ M.accept ∪ M.reject := by
        simpa only [inducedRun_zero] using hmem
      have hst := halting_state_stable hhalt G (syncSchedule G) hmem' t (Nat.zero_le t)
      simpa only [inducedRun_zero] using hst
  | succ i ih =>
    have hbehind_iff : ∀ v r p c, inducedRun (syncHaltMachine M) G σ i v = .running r p c →
        ((∃ p' c' : Q, 0 < (nbhdCount (syncHaltMachine M) G
            (inducedRun (syncHaltMachine M) G σ i) v (.running (r - 1) p' c')).val) ↔
         ¬ (∀ w, G.graph.Adj v w → ¬ (inducedRun (syncHaltMachine M) G σ i w).isHalted →
              clockHalt M G σ i v ≤ clockHalt M G σ i w)) := by
      intro v r p c hcv
      have hrv : r = (clockHalt M G σ i v : ZMod 3) := (ih.running_ok v r p c hcv).1
      have hnr_v : ¬ (inducedRun (syncHaltMachine M) G σ i v).isHalted := by rw [hcv]; exact id
      constructor
      · rintro ⟨p', c', hpos⟩ hall
        obtain ⟨w, hadj, hcw⟩ := (nbhdCount_pos_iff _ G _ v _).mp hpos
        have hnr_w : ¬ (inducedRun (syncHaltMachine M) G σ i w).isHalted := by rw [hcw]; exact id
        have hrw : r - 1 = (clockHalt M G σ i w : ZMod 3) := (ih.running_ok w (r - 1) p' c' hcw).1
        have hle1 := ih.edge_rr v w hadj hnr_v hnr_w
        have hle2 := ih.edge_rr w v hadj.symm hnr_w hnr_v
        have heq := (zmod3_eq_sub_one_iff hle1 hle2).mp (by rw [← hrw, hrv])
        have := hall w hadj hnr_w
        omega
      · intro hnot
        push Not at hnot
        rcases hnot with ⟨w, hadj, hnr_w, hlt⟩
        cases hcw : inducedRun (syncHaltMachine M) G σ i w with
        | halted _ => rw [hcw] at hnr_w; exact (hnr_w trivial).elim
        | running rw' pw cw =>
          have hle1 := ih.edge_rr v w hadj hnr_v hnr_w
          have hle2 := ih.edge_rr w v hadj.symm hnr_w hnr_v
          have heq : clockHalt M G σ i w + 1 = clockHalt M G σ i v := by omega
          have hrw : rw' = r - 1 := by
            rw [(ih.running_ok w rw' pw cw hcw).1, hrv]
            exact (zmod3_eq_sub_one_iff hle1 hle2).mpr heq
          refine ⟨pw, cw, (nbhdCount_pos_iff _ G _ v _).mpr ⟨w, hadj, ?_⟩⟩
          rw [hcw, hrw]
    have hstep_info : ∀ u,
        (¬ (inducedRun (syncHaltMachine M) G σ (i + 1) u).isHalted →
          ¬ (inducedRun (syncHaltMachine M) G σ i u).isHalted ∧
          (clockHalt M G σ (i + 1) u = clockHalt M G σ i u ∨
            (clockHalt M G σ (i + 1) u = clockHalt M G σ i u + 1 ∧
              ∀ w, G.graph.Adj u w → ¬ (inducedRun (syncHaltMachine M) G σ i w).isHalted →
                clockHalt M G σ i u ≤ clockHalt M G σ i w))) ∧
        ((inducedRun (syncHaltMachine M) G σ (i + 1) u).isHalted →
          clockHalt M G σ (i + 1) u = clockHalt M G σ i u ∧
          ((inducedRun (syncHaltMachine M) G σ i u).isHalted ∨
            (¬ (inducedRun (syncHaltMachine M) G σ i u).isHalted ∧
              ∀ w, G.graph.Adj u w → ¬ (inducedRun (syncHaltMachine M) G σ i w).isHalted →
                clockHalt M G σ i u ≤ clockHalt M G σ i w))) := by
      intro u
      rw [inducedRun_succ]
      by_cases hu : u ∈ σ i
      · rw [stepConfig_of_mem _ G hu]
        cases hcu : inducedRun (syncHaltMachine M) G σ i u with
        | halted q =>
          rw [syncHaltMachine_delta_halted]
          have hT := clockHalt_succ_halted M G σ i u hcu
          refine ⟨fun h ↦ (h trivial).elim, fun _ ↦ ⟨hT, Or.inl trivial⟩⟩
        | running r p c =>
          have hnr_u : ¬ (inducedRun (syncHaltMachine M) G σ i u).isHalted := by rw [hcu]; exact id
          by_cases hbeh : ∃ p' c' : Q, 0 < (nbhdCount (syncHaltMachine M) G
              (inducedRun (syncHaltMachine M) G σ i) u (.running (r - 1) p' c')).val
          · rw [syncHaltMachine_delta_wait M r p c _ hbeh]
            have hT := clockHalt_succ_stay M G σ i u hcu (fun h ↦ h.2.1 hbeh)
            refine ⟨fun _ ↦ ⟨by exact id, Or.inl hT⟩, fun h ↦ h.elim⟩
          · have hall := not_not.mp (mt (hbehind_iff u r p c hcu).mpr hbeh)
            by_cases hterm : c ∈ M.accept ∪ M.reject
            · rw [syncHaltMachine_delta_halt M r p c _ hbeh hterm]
              have hT := clockHalt_succ_stay M G σ i u hcu (fun h ↦ h.2.2 hterm)
              refine ⟨fun h ↦ (h trivial).elim, fun _ ↦ ⟨hT, Or.inr ⟨by exact id, hall⟩⟩⟩
            · rw [syncHaltMachine_delta_step M r p c _ hbeh hterm]
              have hT := clockHalt_succ_inc M G σ i u hcu hu hbeh hterm
              refine ⟨fun _ ↦ ⟨by exact id, Or.inr ⟨hT, hall⟩⟩, fun h ↦ h.elim⟩
      · rw [stepConfig_of_not_mem _ G hu]
        have hT : clockHalt M G σ (i + 1) u = clockHalt M G σ i u := by
          cases hcu : inducedRun (syncHaltMachine M) G σ i u with
          | halted q => exact clockHalt_succ_halted M G σ i u hcu
          | running r p c => exact clockHalt_succ_stay M G σ i u hcu (fun h ↦ hu h.1)
        exact ⟨fun h ↦ ⟨h, Or.inl hT⟩, fun h ↦ ⟨hT, Or.inl h⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u w hadj hnu hnw
      obtain ⟨hnu_old, hu_step⟩ := (hstep_info u).1 hnu
      obtain ⟨hnw_old, _⟩ := (hstep_info w).1 hnw
      have hwm := clockHalt_mono M G σ w (Nat.le_succ i)
      rcases hu_step with heq | ⟨hinc, hall⟩
      · have := ih.edge_rr u w hadj hnu_old hnw_old
        omega
      · have := hall w hadj hnw_old
        omega
    · intro u w hadj hnu hhw
      obtain ⟨hnu_old, _⟩ := (hstep_info u).1 hnu
      obtain ⟨hw_eq, hw_old⟩ := (hstep_info w).2 hhw
      have hum := clockHalt_mono M G σ u (Nat.le_succ i)
      rcases hw_old with hhw_old | ⟨_, hall_w⟩
      · have := ih.edge_rh u w hadj hnu_old hhw_old
        omega
      · have := hall_w u hadj.symm hnu_old
        omega
    · intro v r' p' c' heq
      rw [inducedRun_succ] at heq
      by_cases hv : v ∈ σ i
      · rw [stepConfig_of_mem _ G hv] at heq
        cases hcv : inducedRun (syncHaltMachine M) G σ i v with
        | halted q =>
          rw [hcv, syncHaltMachine_delta_halted] at heq
          cases heq
        | running r p c =>
          rw [hcv] at heq
          have hnr_v : ¬ (inducedRun (syncHaltMachine M) G σ i v).isHalted := by rw [hcv]; exact id
          by_cases hbeh : ∃ pa ca : Q, 0 < (nbhdCount (syncHaltMachine M) G
              (inducedRun (syncHaltMachine M) G σ i) v (.running (r - 1) pa ca)).val
          · rw [syncHaltMachine_delta_wait M r p c _ hbeh] at heq
            injection heq with hr_eq hp_eq hc_eq
            subst hr_eq; subst hp_eq; subst hc_eq
            rw [clockHalt_succ_stay M G σ i v hcv (fun h ↦ h.2.1 hbeh)]
            exact ih.running_ok v r p c hcv
          · by_cases hterm : c ∈ M.accept ∪ M.reject
            · rw [syncHaltMachine_delta_halt M r p c _ hbeh hterm] at heq
              cases heq
            · rw [syncHaltMachine_delta_step M r p c _ hbeh hterm] at heq
              injection heq with hr_eq hp_eq hc_eq
              subst hr_eq; subst hp_eq; subst hc_eq
              rw [clockHalt_succ_inc M G σ i v hcv hv hbeh hterm]
              have hall := not_not.mp (mt (hbehind_iff v r p c hcv).mpr hbeh)
              have hproj : projNbhdCount (syncHaltMachine M).finiteQ (syncHaltProj r)
                  M.beta (syncHaltMachine M).beta (nbhdCount (syncHaltMachine M) G
                    (inducedRun (syncHaltMachine M) G σ i) v) =
                  nbhdCount M G (syncRun M G (clockHalt M G σ i v)) v := by
                refine projNbhdCount_eq_nbhdCount (syncHaltMachine M) M le_rfl (syncHaltProj r)
                  G (inducedRun (syncHaltMachine M) G σ i)
                  (syncRun M G (clockHalt M G σ i v)) v fun w hadj ↦ ?_
                cases hcw : inducedRun (syncHaltMachine M) G σ i w with
                | halted qw =>
                  have hhw : (inducedRun (syncHaltMachine M) G σ i w).isHalted := by
                    rw [hcw]; trivial
                  have hle := ih.edge_rh v w hadj hnr_v hhw
                  have hsw := (ih.halted_ok w qw hcw).2 (clockHalt M G σ i v) hle
                  simp only [syncHaltProj, hsw]
                | running rw' pw cw =>
                  have hnr_w : ¬ (inducedRun (syncHaltMachine M) G σ i w).isHalted := by
                    rw [hcw]; exact id
                  have hle1 : clockHalt M G σ i v ≤ clockHalt M G σ i w := hall w hadj hnr_w
                  have hle2 : clockHalt M G σ i w ≤ clockHalt M G σ i v + 1 :=
                    ih.edge_rr w v hadj.symm hnr_w hnr_v
                  have hrv := (ih.running_ok v r p c hcv).1
                  have hrw := (ih.running_ok w rw' pw cw hcw).1
                  rcases (by omega : clockHalt M G σ i w = clockHalt M G σ i v ∨
                      clockHalt M G σ i w = clockHalt M G σ i v + 1) with htw | htw
                  · have hreq : rw' = r := by rw [hrw, hrv, htw]
                    have hcw_eq : cw = syncRun M G (clockHalt M G σ i v) w := by
                      rw [(ih.running_ok w rw' pw cw hcw).2.1, htw]
                    dsimp only [syncHaltProj]
                    simp only [hreq, ↓reduceIte, hcw_eq]
                  · have hreq : rw' = r + 1 := by rw [hrw, hrv, htw]; push_cast; rfl
                    have hpw_eq : pw = syncRun M G (clockHalt M G σ i v) w := by
                      rw [(ih.running_ok w rw' pw cw hcw).2.2 (by omega), htw, Nat.add_sub_cancel]
                    dsimp only [syncHaltProj]
                    rw [hreq]
                    simp only [zmod3_add_one_ne_self, ↓reduceIte, hpw_eq]
              obtain ⟨hrv, hcv_sync, _⟩ := ih.running_ok v r p c hcv
              rw [hproj, hrv, hcv_sync]
              refine ⟨by push_cast; rfl, ?_, fun _ ↦ by simp⟩
              exact (syncRun_succ M G (clockHalt M G σ i v) v).symm
      · rw [stepConfig_of_not_mem _ G hv] at heq
        rw [clockHalt_succ_stay M G σ i v heq (fun h ↦ hv h.1)]
        exact ih.running_ok v r' p' c' heq
    · intro v q heq
      rw [inducedRun_succ] at heq
      by_cases hv : v ∈ σ i
      · rw [stepConfig_of_mem _ G hv] at heq
        cases hcv : inducedRun (syncHaltMachine M) G σ i v with
        | halted q₀ =>
          rw [hcv, syncHaltMachine_delta_halted] at heq
          injection heq with hq_eq
          subst hq_eq
          rw [clockHalt_succ_halted M G σ i v hcv]
          exact ih.halted_ok v q₀ hcv
        | running r p c =>
          rw [hcv] at heq
          by_cases hbeh : ∃ pa ca : Q, 0 < (nbhdCount (syncHaltMachine M) G
              (inducedRun (syncHaltMachine M) G σ i) v (.running (r - 1) pa ca)).val
          · rw [syncHaltMachine_delta_wait M r p c _ hbeh] at heq
            cases heq
          · by_cases hterm : c ∈ M.accept ∪ M.reject
            · rw [syncHaltMachine_delta_halt M r p c _ hbeh hterm] at heq
              injection heq with hq_eq
              subst hq_eq
              rw [clockHalt_succ_stay M G σ i v hcv (fun h ↦ h.2.2 hterm)]
              have hc_sync : c = syncRun M G (clockHalt M G σ i v) v :=
                (ih.running_ok v r p c hcv).2.1
              refine ⟨hterm, fun t ht ↦ ?_⟩
              rw [syncRun_eq_inducedRun]
              have hmem : inducedRun M G (syncSchedule G) (clockHalt M G σ i v) v ∈
                  M.accept ∪ M.reject := by
                rwa [← syncRun_eq_inducedRun, ← hc_sync]
              have hst := halting_state_stable hhalt G (syncSchedule G) hmem t ht
              rw [hst, ← syncRun_eq_inducedRun, ← hc_sync]
            · rw [syncHaltMachine_delta_step M r p c _ hbeh hterm] at heq
              cases heq
      · rw [stepConfig_of_not_mem _ G hv] at heq
        rw [clockHalt_succ_halted M G σ i v heq]
        exact ih.halted_ok v q heq

/-- Liveness of the halting alpha-synchronizer: under any schedule, every node eventually either
halts or advances its logical clock past any bound `K`. -/
private theorem clockHalt_liveness {Λ : Type v} {Q : Type w}
    {M : DistributedMachine Λ Q} (hhalt : MachineMatchesAcc M .halt)
    (G : LabelledGraph.{u, v} Λ) {σ : ℕ → Set G.V} (hsched : IsSchedule G σ) (K : ℕ) :
    ∃ I : ℕ, ∀ i ≥ I, ∀ v : G.V,
      (inducedRun (syncHaltMachine M) G σ i v).isHalted ∨ K ≤ clockHalt M G σ i v := by
  classical
  rw [isSchedule_iff] at hsched
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  have hhalt_stay : ∀ v i j, i ≤ j →
      (inducedRun (syncHaltMachine M) G σ i v).isHalted →
      (inducedRun (syncHaltMachine M) G σ j v).isHalted := by
    intro v i j hij hh
    cases hcv : inducedRun (syncHaltMachine M) G σ i v with
    | running _ _ _ => rw [hcv] at hh; exact hh.elim
    | halted q =>
      have hq := ((syncHaltMachine_inv hhalt G σ i).halted_ok v q hcv).1
      have hmem : inducedRun (syncHaltMachine M) G σ i v ∈
          (syncHaltMachine M).accept ∪ (syncHaltMachine M).reject := by
        rcases hq with ha | hr
        · exact Or.inl ⟨q, ha, hcv⟩
        · exact Or.inr ⟨q, hr, hcv⟩
      have hst := halting_state_stable (syncHaltMachine_matchesHalt M) G σ hmem j hij
      rw [hst, hcv]
      trivial
  induction K with
  | zero => exact ⟨0, fun _ _ _ ↦ Or.inr (Nat.zero_le _)⟩
  | succ K ih =>
    rcases ih with ⟨I₀, hI₀⟩
    have hv_step : ∀ v : G.V, ∃ t : ℕ,
        (inducedRun (syncHaltMachine M) G σ t v).isHalted ∨ K + 1 ≤ clockHalt M G σ t v := by
      intro v
      obtain ⟨j, hj, hsel⟩ := hsched v I₀
      refine ⟨j + 1, ?_⟩
      cases hcv : inducedRun (syncHaltMachine M) G σ j v with
      | halted _ =>
        exact Or.inl (hhalt_stay v j (j + 1) (Nat.le_succ j) (by rw [hcv]; trivial))
      | running r p c =>
        by_cases hgt : K + 1 ≤ clockHalt M G σ j v
        · exact Or.inr (le_trans hgt (clockHalt_mono M G σ v (Nat.le_succ j)))
        · have hkj : clockHalt M G σ j v = K := by
            rcases hI₀ j hj v with hh | hle
            · rw [hcv] at hh; exact hh.elim
            · omega
          have hinv := syncHaltMachine_inv hhalt G σ j
          have hrv := (hinv.running_ok v r p c hcv).1
          have hnb : ¬ ∃ p' c' : Q, 0 < (nbhdCount (syncHaltMachine M) G
              (inducedRun (syncHaltMachine M) G σ j) v (.running (r - 1) p' c')).val := by
            rintro ⟨p', c', hpos⟩
            obtain ⟨w, hadj, hcw⟩ := (nbhdCount_pos_iff _ G _ v _).mp hpos
            have hnr_v : ¬ (inducedRun (syncHaltMachine M) G σ j v).isHalted := by
              rw [hcv]; exact id
            have hnr_w : ¬ (inducedRun (syncHaltMachine M) G σ j w).isHalted := by
              rw [hcw]; exact id
            have hrw := (hinv.running_ok w (r - 1) p' c' hcw).1
            have hle1 := hinv.edge_rr v w hadj hnr_v hnr_w
            have hle2 := hinv.edge_rr w v hadj.symm hnr_w hnr_v
            have heq := (zmod3_eq_sub_one_iff hle1 hle2).mp (by rw [← hrw, hrv])
            rcases hI₀ j hj w with hhw | hlew
            · exact hnr_w hhw
            · omega
          by_cases hterm : c ∈ M.accept ∪ M.reject
          · left
            rw [inducedRun_succ, stepConfig_of_mem _ G hsel, hcv,
              syncHaltMachine_delta_halt M r p c _ hnb hterm]
            trivial
          · right
            rw [clockHalt_succ_inc M G σ j v hcv hsel hnb hterm, hkj]
    let I := Finset.univ.sup fun v : G.V ↦ (hv_step v).choose
    refine ⟨I, fun i hi v ↦ ?_⟩
    have hv_le : (hv_step v).choose ≤ I :=
      Finset.le_sup (f := fun v ↦ (hv_step v).choose) (Finset.mem_univ v)
    rcases (hv_step v).choose_spec with hh | hle
    · exact Or.inl (hhalt_stay v _ i (le_trans hv_le hi) hh)
    · exact Or.inr (le_trans hle (clockHalt_mono M G σ v (le_trans hv_le hi)))

/-- Once the synchronous run has entered `M.accept ∪ M.reject` by time `I_sync`, every node's
logical clock is bounded by `I_sync` while still running. -/
private theorem clockHalt_le_of_running {Λ : Type v} {Q : Type w}
    {M : DistributedMachine Λ Q} (hhalt : MachineMatchesAcc M .halt)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) {I_sync : ℕ}
    (hterm : ∀ t ≥ I_sync, ∀ v : G.V, syncRun M G t v ∈ M.accept ∪ M.reject) :
    ∀ i v, ¬ (inducedRun (syncHaltMachine M) G σ i v).isHalted → clockHalt M G σ i v ≤ I_sync := by
  intro i
  induction i with
  | zero => intro v _; simp [clockHalt]
  | succ i ih =>
    intro v hnr
    have hinv := syncHaltMachine_inv hhalt G σ i
    cases hcv : inducedRun (syncHaltMachine M) G σ i v with
    | halted _ =>
      exfalso
      rw [inducedRun_succ] at hnr
      by_cases hv : v ∈ σ i
      · rw [stepConfig_of_mem _ G hv, hcv, syncHaltMachine_delta_halted] at hnr
        exact hnr trivial
      · rw [stepConfig_of_not_mem _ G hv, hcv] at hnr
        exact hnr trivial
    | running r p c =>
      have hle : clockHalt M G σ i v ≤ I_sync := ih v (by rw [hcv]; exact id)
      dsimp only [clockHalt]
      rw [hcv]
      dsimp only []
      split_ifs with hcond
      · rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exfalso
          have hcs := (hinv.running_ok v r p c hcv).2.1
          rw [heq] at hcs
          exact hcond.2.2 (hcs ▸ hterm I_sync le_rfl v)
        · omega
      · exact hle

/-! ### Direction 2: `xy$f` to `xysf` and Proposition `prop:sync` -/

/-- Convert any `xy$f`-distributed automaton into an equivalent `xysf`-distributed automaton
(`main.tex:243-246`). -/
noncomputable def syncToLiberal {Λ : Type v} {det : Detection} {acc : Acceptance}
    (A : DistributedAutomaton.{u, v} Λ) (hcls : A.InClass ⟨det, acc, .sync, .weak⟩) :
    DistributedAutomaton.{u, v} Λ :=
  match hacc : acc with
  | .stable =>
    { Q := ZMod 3 × A.Q × A.Q
      machine := syncStableMachine A.machine
      scheduler := stdScheduler .liberal .weak
      consistent := by
        rw [isConsistentOn_iff]
        intro G _
        have hsched : A.scheduler = stdScheduler .sync .weak := ((A.inClass_iff _).mp hcls).2
        rcases (isConsistentOn_sync_iff A.machine .weak Set.univ).mp
            (hsched ▸ A.consistent) G (Set.mem_univ G) with hacc_sync | hrej_sync
        · left
          intro σ hσ
          rcases (isAcceptingRun_iff _ _).mp hacc_sync with ⟨I_sync, hI_sync⟩
          obtain ⟨I, hI⟩ := clockStable_unbounded G
            ((stdScheduler .liberal .weak).fair_isSchedule G σ hσ) I_sync
          rw [isAcceptingRun_iff]
          refine ⟨I, fun i hi v ↦ ?_⟩
          have hinv := (syncStableMachine_invariant A.machine G σ i v).2.1
          change (inducedRun (syncStableMachine A.machine) G σ i v).2.2 ∈ A.machine.accept
          rw [hinv]
          exact hI_sync (clockStable G σ i v) (hI i hi v) v
        · right
          intro σ hσ
          rcases (isRejectingRun_iff _ _).mp hrej_sync with ⟨I_sync, hI_sync⟩
          obtain ⟨I, hI⟩ := clockStable_unbounded G
            ((stdScheduler .liberal .weak).fair_isSchedule G σ hσ) I_sync
          rw [isRejectingRun_iff]
          refine ⟨I, fun i hi v ↦ ?_⟩
          have hinv := (syncStableMachine_invariant A.machine G σ i v).2.1
          change (inducedRun (syncStableMachine A.machine) G σ i v).2.2 ∈ A.machine.reject
          rw [hinv]
          exact hI_sync (clockStable G σ i v) (hI i hi v) v }
  | .halt =>
    { Q := SyncHaltState A.Q
      machine := syncHaltMachine A.machine
      scheduler := stdScheduler .liberal .weak
      consistent := by
        rw [isConsistentOn_iff]
        intro G _
        have hhalt : MachineMatchesAcc A.machine .halt :=
          hacc ▸ ((machineMatchesClass_iff _ _ _).mp ((A.inClass_iff _).mp hcls).1).2
        have hsched : A.scheduler = stdScheduler .sync .weak := ((A.inClass_iff _).mp hcls).2
        rcases (isConsistentOn_sync_iff A.machine .weak Set.univ).mp
            (hsched ▸ A.consistent) G (Set.mem_univ G) with hacc_sync | hrej_sync
        · left
          intro σ hσ
          rcases (isAcceptingRun_iff _ _).mp hacc_sync with ⟨I_sync, hI_sync⟩
          have hterm : ∀ t ≥ I_sync, ∀ v : G.V,
              syncRun A.machine G t v ∈ A.machine.accept ∪ A.machine.reject :=
            fun t ht v ↦ Or.inl (hI_sync t ht v)
          obtain ⟨I, hI⟩ := clockHalt_liveness hhalt G
            ((stdScheduler .liberal .weak).fair_isSchedule G σ hσ) (I_sync + 1)
          rw [isAcceptingRun_iff]
          refine ⟨I, fun i hi v ↦ ?_⟩
          have hhalted : (inducedRun (syncHaltMachine A.machine) G σ i v).isHalted := by
            rcases hI i hi v with hh | hge
            · exact hh
            · by_contra hnr
              have hle := clockHalt_le_of_running hhalt G σ hterm i v hnr
              omega
          cases hcv : inducedRun (syncHaltMachine A.machine) G σ i v with
          | running _ _ _ => rw [hcv] at hhalted; exact hhalted.elim
          | halted q =>
            have hinv := (syncHaltMachine_inv hhalt G σ i).halted_ok v q hcv
            have hq_eq : syncRun A.machine G (max (clockHalt A.machine G σ i v) I_sync) v = q :=
              hinv.2 _ (le_max_left _ _)
            have hq_acc : q ∈ A.machine.accept :=
              hq_eq ▸ hI_sync _ (le_max_right _ _) v
            exact ⟨q, hq_acc, rfl⟩
        · right
          intro σ hσ
          rcases (isRejectingRun_iff _ _).mp hrej_sync with ⟨I_sync, hI_sync⟩
          have hterm : ∀ t ≥ I_sync, ∀ v : G.V,
              syncRun A.machine G t v ∈ A.machine.accept ∪ A.machine.reject :=
            fun t ht v ↦ Or.inr (hI_sync t ht v)
          obtain ⟨I, hI⟩ := clockHalt_liveness hhalt G
            ((stdScheduler .liberal .weak).fair_isSchedule G σ hσ) (I_sync + 1)
          rw [isRejectingRun_iff]
          refine ⟨I, fun i hi v ↦ ?_⟩
          have hhalted : (inducedRun (syncHaltMachine A.machine) G σ i v).isHalted := by
            rcases hI i hi v with hh | hge
            · exact hh
            · by_contra hnr
              have hle := clockHalt_le_of_running hhalt G σ hterm i v hnr
              omega
          cases hcv : inducedRun (syncHaltMachine A.machine) G σ i v with
          | running _ _ _ => rw [hcv] at hhalted; exact hhalted.elim
          | halted q =>
            have hinv := (syncHaltMachine_inv hhalt G σ i).halted_ok v q hcv
            have hq_eq : syncRun A.machine G (max (clockHalt A.machine G σ i v) I_sync) v = q :=
              hinv.2 _ (le_max_left _ _)
            have hq_rej : q ∈ A.machine.reject :=
              hq_eq ▸ hI_sync _ (le_max_right _ _) v
            exact ⟨q, hq_rej, rfl⟩ }

/-- `syncToLiberal` belongs to `xysf` and accepts the exact same language as `A`. -/
theorem syncToLiberal_spec {Λ : Type v} {det : Detection} {acc : Acceptance}
    (A : DistributedAutomaton.{u, v} Λ) (hcls : A.InClass ⟨det, acc, .sync, .weak⟩) :
    (syncToLiberal A hcls).InClass ⟨det, acc, .liberal, .weak⟩ ∧
    (syncToLiberal A hcls).language = A.language := by
  have hsched : A.scheduler = stdScheduler .sync .weak := ((A.inClass_iff _).mp hcls).2
  have hdet : MachineMatchesDet A.machine det :=
    ((machineMatchesClass_iff _ _ _).mp ((A.inClass_iff _).mp hcls).1).1
  cases acc with
  | stable =>
    have hin : (syncToLiberal A hcls).InClass ⟨det, .stable, .liberal, .weak⟩ := by
      rw [RestrictedAutomaton.inClass_iff, machineMatchesClass_iff]
      refine ⟨⟨?_, machineMatchesAcc_stable _⟩, rfl⟩
      cases det with
      | exist =>
        exact (machineMatchesDet_exist_iff _).mpr ((machineMatchesDet_exist_iff A.machine).mp hdet)
      | count =>
        exact (machineMatchesDet_count_iff _).mpr ((machineMatchesDet_count_iff A.machine).mp hdet)
    refine ⟨hin, ?_⟩
    ext G
    simp only [RestrictedAutomaton.mem_language_iff]
    rw [RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) hsched]
    simp only [Set.mem_univ, true_and]
    constructor
    · intro hacc
      rcases (isConsistentOn_sync_iff A.machine .weak Set.univ).mp
          (hsched ▸ A.consistent) G (Set.mem_univ G) with ha | hr
      · exact ha
      · exfalso
        obtain ⟨σ, hσ⟩ := stdScheduler_fair_nonempty .liberal .weak G
        have hrun := ((RestrictedAutomaton.accepts_iff _ G).mp hacc).2 σ hσ
        rcases (isAcceptingRun_iff _ _).mp hrun with ⟨I₁, hI₁⟩
        rcases (isRejectingRun_iff _ _).mp hr with ⟨I₂, hI₂⟩
        obtain ⟨I₃, hI₃⟩ := clockStable_unbounded G
          ((stdScheduler .liberal .weak).fair_isSchedule G σ hσ) I₂
        obtain ⟨v⟩ := G.connected.nonempty
        set t := max I₁ I₃
        have hv_acc := hI₁ t (le_max_left _ _) v
        change (inducedRun (syncStableMachine A.machine) G σ t v).2.2 ∈ A.machine.accept at hv_acc
        rw [(syncStableMachine_invariant A.machine G σ t v).2.1] at hv_acc
        have hv_rej := hI₂ (clockStable G σ t v) (hI₃ t (le_max_right _ _) v) v
        exact Set.disjoint_left.mp A.machine.disjoint_accept_reject hv_acc hv_rej
    · intro hsync
      rw [RestrictedAutomaton.accepts_iff]
      refine ⟨Set.mem_univ G, fun σ hσ ↦ ?_⟩
      rcases (isAcceptingRun_iff _ _).mp hsync with ⟨I_sync, hI_sync⟩
      obtain ⟨I, hI⟩ := clockStable_unbounded G
        ((stdScheduler .liberal .weak).fair_isSchedule G σ hσ) I_sync
      rw [isAcceptingRun_iff]
      refine ⟨I, fun i hi v ↦ ?_⟩
      change (inducedRun (syncStableMachine A.machine) G σ i v).2.2 ∈ A.machine.accept
      rw [(syncStableMachine_invariant A.machine G σ i v).2.1]
      exact hI_sync (clockStable G σ i v) (hI i hi v) v
  | halt =>
    have hhalt : MachineMatchesAcc A.machine .halt :=
      ((machineMatchesClass_iff _ _ _).mp ((A.inClass_iff _).mp hcls).1).2
    have hin : (syncToLiberal A hcls).InClass ⟨det, .halt, .liberal, .weak⟩ := by
      rw [RestrictedAutomaton.inClass_iff, machineMatchesClass_iff]
      refine ⟨⟨?_, syncHaltMachine_matchesHalt A.machine⟩, rfl⟩
      cases det with
      | exist =>
        exact (machineMatchesDet_exist_iff _).mpr ((machineMatchesDet_exist_iff A.machine).mp hdet)
      | count =>
        exact (machineMatchesDet_count_iff _).mpr ((machineMatchesDet_count_iff A.machine).mp hdet)
    refine ⟨hin, ?_⟩
    ext G
    simp only [RestrictedAutomaton.mem_language_iff]
    rw [RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) hsched]
    simp only [Set.mem_univ, true_and]
    constructor
    · intro hacc
      rcases (isConsistentOn_sync_iff A.machine .weak Set.univ).mp
          (hsched ▸ A.consistent) G (Set.mem_univ G) with ha | hr
      · exact ha
      · exfalso
        obtain ⟨σ, hσ⟩ := stdScheduler_fair_nonempty .liberal .weak G
        have hrun := ((RestrictedAutomaton.accepts_iff _ G).mp hacc).2 σ hσ
        rcases (isAcceptingRun_iff _ _).mp hrun with ⟨I₁, hI₁⟩
        rcases (isRejectingRun_iff _ _).mp hr with ⟨I₂, hI₂⟩
        obtain ⟨v⟩ := G.connected.nonempty
        rcases hI₁ I₁ le_rfl v with ⟨q, hqa, hcv⟩
        have hinv := (syncHaltMachine_inv hhalt G σ I₁).halted_ok v q hcv
        have hq_eq : syncRun A.machine G (max (clockHalt A.machine G σ I₁ v) I₂) v = q :=
          hinv.2 _ (le_max_left _ _)
        have hq_rej : q ∈ A.machine.reject := hq_eq ▸ hI₂ _ (le_max_right _ _) v
        exact Set.disjoint_left.mp A.machine.disjoint_accept_reject hqa hq_rej
    · intro hsync
      rw [RestrictedAutomaton.accepts_iff]
      refine ⟨Set.mem_univ G, fun σ hσ ↦ ?_⟩
      rcases (isAcceptingRun_iff _ _).mp hsync with ⟨I_sync, hI_sync⟩
      have hterm : ∀ t ≥ I_sync, ∀ v : G.V,
          syncRun A.machine G t v ∈ A.machine.accept ∪ A.machine.reject :=
        fun t ht v ↦ Or.inl (hI_sync t ht v)
      obtain ⟨I, hI⟩ := clockHalt_liveness hhalt G
        ((stdScheduler .liberal .weak).fair_isSchedule G σ hσ) (I_sync + 1)
      rw [isAcceptingRun_iff]
      refine ⟨I, fun i hi v ↦ ?_⟩
      have hhalted : (inducedRun (syncHaltMachine A.machine) G σ i v).isHalted := by
        rcases hI i hi v with hh | hge
        · exact hh
        · by_contra hnr
          have hle := clockHalt_le_of_running hhalt G σ hterm i v hnr
          omega
      cases hcv : inducedRun (syncHaltMachine A.machine) G σ i v with
      | running _ _ _ => rw [hcv] at hhalted; exact hhalted.elim
      | halted q =>
        have hinv := (syncHaltMachine_inv hhalt G σ i).halted_ok v q hcv
        have hq_eq : syncRun A.machine G (max (clockHalt A.machine G σ i v) I_sync) v = q :=
          hinv.2 _ (le_max_left _ _)
        exact ⟨q, hq_eq ▸ hI_sync _ (le_max_right _ _) v, hcv⟩

/-- **Proposition `prop:sync`** (`main.tex:243-246`, Esparza–Reiter Lemma 3 (5) and Theorem 5):
for all `xy ∈ {d, D}{a, A}`, the classes `xyf` (`xysf`) and `xy$f` recognize the exact same
languages of labelled graphs, with explicit constructive conversions in both directions. -/
theorem prop_sync {Λ : Type v} (det : Detection) (acc : Acceptance) :
    (∀ A : DistributedAutomaton.{u, v} Λ, A.InClass ⟨det, acc, .liberal, .weak⟩ →
      ∃ A' : DistributedAutomaton.{u, v} Λ,
        A'.InClass ⟨det, acc, .sync, .weak⟩ ∧ A'.language = A.language) ∧
    (∀ A : DistributedAutomaton.{u, v} Λ, A.InClass ⟨det, acc, .sync, .weak⟩ →
      ∃ A' : DistributedAutomaton.{u, v} Λ,
        A'.InClass ⟨det, acc, .liberal, .weak⟩ ∧ A'.language = A.language) :=
  ⟨fun A h ↦ ⟨liberalToSync A h, liberalToSync_spec A h⟩,
   fun A h ↦ ⟨syncToLiberal A h, syncToLiberal_spec A h⟩⟩

/-- Direct machine-level specification of `syncStableMachine M` obtained from `syncToLiberal_spec`
for any synchronously consistent machine `M` with state space in `Type u`. -/
theorem syncStableMachine_spec {Λ : Type v} {Q : Type u} {det : Detection}
    (M : DistributedMachine Λ Q) (hdet : MachineMatchesDet M det)
    (hcons : IsConsistentOn M (stdScheduler.{u, v} .sync .weak) Set.univ) :
    MachineMatchesClass (syncStableMachine M) det .stable ∧
    IsConsistentOn (syncStableMachine M) (stdScheduler.{u, v} .liberal .weak) Set.univ ∧
    ∀ G : LabelledGraph.{u, v} Λ,
      (∀ σ ∈ (stdScheduler.{u, v} .liberal .weak).fair G,
        IsAcceptingRun (syncStableMachine M) (inducedRun (syncStableMachine M) G σ)) ↔
      IsAcceptingRun M (syncRun M G) := by
  let A : DistributedAutomaton.{u, v} Λ := ⟨Q, M, stdScheduler .sync .weak, hcons⟩
  have hA : A.InClass ⟨det, .stable, .sync, .weak⟩ :=
    (RestrictedAutomaton.inClass_iff A _).mpr
      ⟨(machineMatchesClass_iff M det .stable).mpr ⟨hdet, machineMatchesAcc_stable M⟩, rfl⟩
  have h := syncToLiberal_spec A hA
  refine ⟨((RestrictedAutomaton.inClass_iff _ _).mp h.1).1, (syncToLiberal A hA).consistent,
    fun G ↦ ?_⟩
  have hmem : G ∈ (syncToLiberal A hA).language ↔ G ∈ A.language := by rw [h.2]
  rw [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.mem_language_iff,
    RestrictedAutomaton.accepts_iff_of_sync (A := A) (fair := .weak) rfl] at hmem
  simpa only [RestrictedAutomaton.accepts_iff, syncToLiberal, A, Set.mem_univ, true_and] using hmem

/-- Direct machine-level specification of `syncHaltMachine M` obtained from `syncToLiberal_spec`
for any synchronously consistent halting machine `M` with state space in `Type u`. -/
theorem syncHaltMachine_spec {Λ : Type v} {Q : Type u} {det : Detection}
    (M : DistributedMachine Λ Q) (hcls : MachineMatchesClass M det .halt)
    (hcons : IsConsistentOn M (stdScheduler.{u, v} .sync .weak) Set.univ) :
    MachineMatchesClass (syncHaltMachine M) det .halt ∧
    IsConsistentOn (syncHaltMachine M) (stdScheduler.{u, v} .liberal .weak) Set.univ ∧
    ∀ G : LabelledGraph.{u, v} Λ,
      (∀ σ ∈ (stdScheduler.{u, v} .liberal .weak).fair G,
        IsAcceptingRun (syncHaltMachine M) (inducedRun (syncHaltMachine M) G σ)) ↔
      IsAcceptingRun M (syncRun M G) := by
  let A : DistributedAutomaton.{u, v} Λ := ⟨Q, M, stdScheduler .sync .weak, hcons⟩
  have hA : A.InClass ⟨det, .halt, .sync, .weak⟩ :=
    (RestrictedAutomaton.inClass_iff A _).mpr ⟨hcls, rfl⟩
  have h := syncToLiberal_spec A hA
  refine ⟨((RestrictedAutomaton.inClass_iff _ _).mp h.1).1, (syncToLiberal A hA).consistent,
    fun G ↦ ?_⟩
  have hmem : G ∈ (syncToLiberal A hA).language ↔ G ∈ A.language := by rw [h.2]
  rw [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.mem_language_iff,
    RestrictedAutomaton.accepts_iff_of_sync (A := A) (fair := .weak) rfl] at hmem
  simpa only [RestrictedAutomaton.accepts_iff, syncToLiberal, A, Set.mem_univ, true_and] using hmem

end Papers.arxiv_2504_07339

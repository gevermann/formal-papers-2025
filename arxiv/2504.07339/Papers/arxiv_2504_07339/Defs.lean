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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Small
import Mathlib.Data.Fintype.List

/-!
# Preliminaries for Weak Models of Distributed Computing

This module formalizes Section 2 (`sec:prelim`) of Principato, Esparza, and Czerner,
*Undecidability of the Emptiness Problem for Weak Models of Distributed Computing*
(`arXiv:2504.07339`).

## Main definitions

* `LabelledGraph`: non-empty, finite, undirected, unweighted, connected labelled graphs.
* `Dir`, `TuringMachine`, `TMCfg`: right-infinite-tape deterministic Turing machines.
* `DistributedMachine`: finite-state distributed machines with counting bound `β ≥ 1`.
* `nbhdCount`, `stepConfig`, `inducedRun`, `syncRun`: configurations and runs.
* `Detection`, `Acceptance`, `Selection`, `Fairness`, `AutomatonClass`, `EquivClass`:
  the four parameter axes classifying distributed automata.
* `Scheduler`, `stdScheduler`, `IsConsistentOn`, `RestrictedAutomaton`, `DistributedAutomaton`:
  schedulers, consistency, and graph languages.

## Main results

* `haltsOnBlankTape_iff_exists_haltsWithinCells`: halting on blank tape iff halting within
  some finite prefix of the tape.
* `haltsWithinCells_step_bound`: pigeonhole step bound for space-bounded halting runs.
* `stdScheduler_fair_nonempty`: every standard scheduler admits a fair schedule on every graph.
* `exists_stronglyFair_schedule`: existence of strongly fair schedules on finite graphs.
* `weak_to_strong`: lifting weakly fair automata to strongly fair automata preserving language.
* `exist_to_count`, `halt_to_stable`: basic parameter relaxations preserving language.
-/

public section

namespace Papers.arxiv_2504_07339

universe u v w

/-! ### Labelled Graphs -/

/-- A non-empty, finite, undirected, unweighted, connected `Λ`-labelled graph
(`main.tex:166-168`). -/
structure LabelledGraph (Λ : Type v) : Type (max (u + 1) v) where
  /-- The finite vertex set of the graph. -/
  V : Type u
  /-- Finiteness of the vertex set. -/
  finiteV : Finite V
  /-- Underlying undirected unweighted simple graph. -/
  graph : SimpleGraph V
  /-- Connectedness (which also ensures non-emptiness). -/
  connected : graph.Connected
  /-- Vertex labelling function `λ : V → Λ`. -/
  label : V → Λ

/-- Relabel a labelled graph along `f : Λ₁ → Λ₂`. -/
@[expose] def LabelledGraph.mapLabel {Λ₁ : Type*} {Λ₂ : Type*} (f : Λ₁ → Λ₂)
    (G : LabelledGraph.{u} Λ₁) : LabelledGraph.{u} Λ₂ where
  V := G.V
  finiteV := G.finiteV
  graph := G.graph
  connected := G.connected
  label v := f (G.label v)

/-- Relabelling a graph preserves adjacency. -/
theorem LabelledGraph.mapLabel_adj {Λ₁ : Type*} {Λ₂ : Type*} (f : Λ₁ → Λ₂)
    (G : LabelledGraph.{u} Λ₁) (u v : G.V) :
    (G.mapLabel f).graph.Adj u v ↔ G.graph.Adj u v := by rfl

/-- A label-preserving graph isomorphism between two `Λ`-labelled graphs. -/
structure LabelledGraph.Iso {Λ : Type v} (G₁ G₂ : LabelledGraph.{u, v} Λ) where
  /-- Underlying simple-graph isomorphism. -/
  toIso : G₁.graph ≃g G₂.graph
  /-- Preservation of vertex labels. -/
  map_label : ∀ v : G₁.V, G₂.label (toIso v) = G₁.label v

/-- Every `LabelledGraph.{u} Λ` is isomorphic to a `LabelledGraph.{0} Λ` on `Fin n`. -/
theorem LabelledGraph.exists_fin_iso {Λ : Type v} (G : LabelledGraph.{u, v} Λ) :
    ∃ (n : ℕ) (H : LabelledGraph.{0, v} Λ),
      H.V = Fin n ∧ Nonempty (G.graph ≃g H.graph) ∧
      ∃ e : G.graph ≃g H.graph, ∀ v, H.label (e v) = G.label v := by
  classical
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  let e : G.V ≃ Fin (Fintype.card G.V) := Fintype.equivFin G.V
  let G' : SimpleGraph (Fin (Fintype.card G.V)) := SimpleGraph.comap e.symm G.graph
  let iso : G.graph ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [G', SimpleGraph.comap_adj, Equiv.symm_apply_apply] }
  have hconn : G'.Connected := by
    have : Nonempty (Fin (Fintype.card G.V)) := ⟨e G.connected.nonempty.some⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := G.connected (e.symm a) (e.symm b)
    have hmap := p.map iso.toHom
    have ha : iso.toHom (e.symm a) = a := e.apply_symm_apply a
    have hb : iso.toHom (e.symm b) = b := e.apply_symm_apply b
    rw [ha, hb] at hmap
    exact hmap.reachable
  refine ⟨Fintype.card G.V,
    { V := Fin (Fintype.card G.V)
      finiteV := inferInstance
      graph := G'
      connected := hconn
      label := fun x ↦ G.label (e.symm x) }, rfl, ⟨iso⟩, iso, ?_⟩
  intro v
  simp only [iso, RelIso.coe_fn_mk, Equiv.symm_apply_apply]

/-! ### Turing Machines -/

/-- Head movement direction `{-1, +1}` for Turing machines and snowball directions. -/
inductive Dir : Type
  /-- Move / face left (`-1`). -/
  | left
  /-- Move / face right (`+1`). -/
  | right
  deriving DecidableEq, Repr

/-- Negation of a direction (`-d`). -/
@[expose] def Dir.neg : Dir → Dir
  | .left => .right
  | .right => .left

@[simp] theorem Dir.neg_left : Dir.left.neg = .right := rfl
@[simp] theorem Dir.neg_right : Dir.right.neg = .left := rfl
@[simp] theorem Dir.neg_neg (d : Dir) : d.neg.neg = d := by cases d <;> rfl

/-- Embed `Dir` into `ZMod 3` as `-1` (`left`) and `+1` (`right`). -/
@[expose] def Dir.toZMod3 : Dir → ZMod 3
  | .left => -1
  | .right => 1

@[simp] theorem Dir.toZMod3_left : Dir.left.toZMod3 = (-1 : ZMod 3) := rfl
@[simp] theorem Dir.toZMod3_right : Dir.right.toZMod3 = (1 : ZMod 3) := rfl

theorem Dir.toZMod3_neg (d : Dir) : d.neg.toZMod3 = -d.toZMod3 := by
  cases d <;> decide

/-- `Dir` is finite (2 elements). -/
instance : Fintype Dir where
  elems := {Dir.left, Dir.right}
  complete d := by cases d <;> simp

/-- A deterministic right-infinite-tape Turing machine `T = (Q, q₀, F, Γ, Σ, □, δ)`
(`main.tex:170-172`). -/
structure TuringMachine : Type (max (u + 1) (v + 1)) where
  /-- Finite set of control states `Q`. -/
  Q : Type u
  /-- Finiteness of control states. -/
  finiteQ : Finite Q
  /-- Initial state `q₀ ∈ Q`. -/
  q0 : Q
  /-- Accepting states `F ⊆ Q`. -/
  acceptStates : Set Q
  /-- Finite tape alphabet `Γ`. -/
  Γ : Type v
  /-- Finiteness of the tape alphabet. -/
  finiteΓ : Finite Γ
  /-- Input alphabet `Σ ⊆ Γ`. -/
  inputAlphabet : Set Γ
  /-- Blank symbol `□ ∈ Γ \ Σ`. -/
  blank : Γ
  /-- Blank symbol is not in the input alphabet. -/
  blank_not_mem : blank ∉ inputAlphabet
  /-- Partial transition function `δ : Q × Γ → Option (Q × Γ × {-1, +1})`. -/
  delta : Q → Γ → Option (Q × Γ × Dir)
  /-- Accepting states have no outgoing transitions (`δ(f, γ) = ⊥` for `f ∈ F`). -/
  delta_accept : ∀ f ∈ acceptStates, ∀ γ, delta f γ = none

/-- Configuration of a right-infinite-tape Turing machine: state, tape contents, head index. -/
@[ext] structure TMCfg (T : TuringMachine.{u, v}) : Type (max u v) where
  /-- Current control state. -/
  state : T.Q
  /-- Tape contents indexed by `ℕ` (cell `0` is the leftmost cell). -/
  tape : ℕ → T.Γ
  /-- Current head cell position. -/
  head : ℕ

/-- Initial blank-tape configuration of `T` (head at cell `0`, all cells blank). -/
@[expose] def TuringMachine.initCfg (T : TuringMachine.{u, v}) : TMCfg T :=
  ⟨T.q0, fun _ ↦ T.blank, 0⟩

/-- Explicit field expansion of `TuringMachine.initCfg`. -/
theorem TuringMachine.initCfg_eq (T : TuringMachine.{u, v}) :
    T.initCfg = ⟨T.q0, fun _ ↦ T.blank, 0⟩ := by rfl

/-- One transition step of `T`. Moving left from cell `0` clamps at cell `0`. -/
@[expose] def TuringMachine.step (T : TuringMachine.{u, v}) (c : TMCfg T) : Option (TMCfg T) :=
  match T.delta c.state (c.tape c.head) with
  | none => none
  | some (q', γ', d) =>
    some ⟨q', Function.update c.tape c.head γ',
      match d with
      | .left => c.head - 1
      | .right => c.head + 1⟩

/-- Explicit transition formula for `TuringMachine.step`. -/
theorem TuringMachine.step_eq (T : TuringMachine.{u, v}) (c : TMCfg T) :
    T.step c =
      match T.delta c.state (c.tape c.head) with
      | none => none
      | some (q', γ', d) =>
        some ⟨q', Function.update c.tape c.head γ',
          match d with
          | .left => c.head - 1
          | .right => c.head + 1⟩ := by rfl

/-- Iterated execution of `T` starting from blank tape. -/
@[expose] def TuringMachine.run (T : TuringMachine.{u, v}) : ℕ → Option (TMCfg T)
  | 0 => some T.initCfg
  | n + 1 => (T.run n).bind T.step

@[simp] theorem TuringMachine.run_zero (T : TuringMachine.{u, v}) :
    T.run 0 = some T.initCfg := rfl

@[simp] theorem TuringMachine.run_succ (T : TuringMachine.{u, v}) (n : ℕ) :
    T.run (n + 1) = (T.run n).bind T.step := rfl

/-- `T` halts at exact step `n` on blank tape. -/
def TuringMachine.HaltsAt (T : TuringMachine.{u, v}) (n : ℕ) : Prop :=
  ∃ c, T.run n = some c ∧ T.step c = none

/-- `T` halts on blank tape (`main.tex:259`). -/
def TuringMachine.HaltsOnBlankTape (T : TuringMachine.{u, v}) : Prop :=
  ∃ n, T.HaltsAt n

/-- `T` halts on blank tape after visiting only tape cells `< m` (`main.tex:283`). -/
def TuringMachine.HaltsWithinCells (T : TuringMachine.{u, v}) (m : ℕ) : Prop :=
  ∃ n, T.HaltsAt n ∧ ∀ k ≤ n, ∀ c, T.run k = some c → c.head < m

theorem TuringMachine.run_some_of_le {T : TuringMachine.{u, v}} {k n : ℕ} (hkn : k ≤ n)
    {c : TMCfg T} (hn : T.run n = some c) : ∃ c', T.run k = some c' := by
  induction n generalizing c with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk
    exact ⟨c, hn⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · exact ⟨c, hn⟩
    · rw [TuringMachine.run_succ] at hn
      cases hr : T.run n with
      | none => simp [hr] at hn
      | some c' => exact ih (Nat.le_of_lt_succ hlt) hr

theorem TuringMachine.run_head_le {T : TuringMachine.{u, v}} {n : ℕ} {c : TMCfg T}
    (hn : T.run n = some c) : c.head ≤ n := by
  induction n generalizing c with
  | zero =>
    simp only [run_zero, Option.some.injEq] at hn
    subst hn
    exact Nat.zero_le 0
  | succ n ih =>
    rw [run_succ] at hn
    cases hr : T.run n with
    | none => simp [hr] at hn
    | some c' =>
      simp only [hr, Option.bind_some, step] at hn
      cases hd : T.delta c'.state (c'.tape c'.head) with
      | none => simp [hd] at hn
      | some res =>
        rcases res with ⟨q', γ', d⟩
        simp only [hd, Option.some.injEq] at hn
        subst hn
        have hle := ih hr
        cases d <;> simp only [] <;> omega

theorem TuringMachine.run_tape_eq_blank_of_bound {T : TuringMachine.{u, v}} {n m : ℕ}
    (hbound : ∀ k ≤ n, ∀ c, T.run k = some c → c.head < m)
    {c : TMCfg T} (hn : T.run n = some c) {j : ℕ} (hj : m ≤ j) :
    c.tape j = T.blank := by
  induction n generalizing c with
  | zero =>
    simp only [run_zero, Option.some.injEq] at hn
    subst hn
    rfl
  | succ n ih =>
    rw [run_succ] at hn
    cases hr : T.run n with
    | none => simp [hr] at hn
    | some c' =>
      have hhead' : c'.head < m := hbound n (Nat.le_succ n) c' hr
      have hprev : c'.tape j = T.blank :=
        ih (fun k hk ↦ hbound k (Nat.le_trans hk (Nat.le_succ n))) hr
      simp only [hr, Option.bind_some, step] at hn
      cases hd : T.delta c'.state (c'.tape c'.head) with
      | none => simp [hd] at hn
      | some res =>
        rcases res with ⟨q', γ', d⟩
        simp only [hd, Option.some.injEq] at hn
        subst hn
        have hne : j ≠ c'.head := by omega
        simp [Function.update_of_ne hne, hprev]

/-- `T` halts on blank tape iff it halts within some `m ≥ 1` tape cells. -/
theorem TuringMachine.haltsOnBlankTape_iff_exists_haltsWithinCells (T : TuringMachine.{u, v}) :
    T.HaltsOnBlankTape ↔ ∃ m, 1 ≤ m ∧ T.HaltsWithinCells m := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), n, hn, ?_⟩
    intro k hk c hrc
    have hle := T.run_head_le hrc
    omega
  · rintro ⟨_, _, n, hn, _⟩
    exact ⟨n, hn⟩

theorem TuringMachine.run_none_of_haltsAt {T : TuringMachine.{u, v}} {n k : ℕ}
    (hn : T.HaltsAt n) : T.run (n + 1 + k) = none := by
  induction k with
  | zero =>
    rcases hn with ⟨c, hrc, hsc⟩
    simp [run_succ, hrc, hsc]
  | succ k ih =>
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, run_succ, ih]
    rfl

theorem TuringMachine.haltsAt_unique {T : TuringMachine.{u, v}} {n₁ n₂ : ℕ}
    (h₁ : T.HaltsAt n₁) (h₂ : T.HaltsAt n₂) : n₁ = n₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hnone : T.run n₂ = none := by
      have := T.run_none_of_haltsAt (k := n₂ - (n₁ + 1)) h₁
      rwa [show n₁ + 1 + (n₂ - (n₁ + 1)) = n₂ by omega] at this
    rcases h₂ with ⟨c, hrc, _⟩
    rw [hnone] at hrc
    cases hrc
  · have hnone : T.run n₁ = none := by
      have := T.run_none_of_haltsAt (k := n₁ - (n₂ + 1)) h₂
      rwa [show n₂ + 1 + (n₁ - (n₂ + 1)) = n₁ by omega] at this
    rcases h₁ with ⟨c, hrc, _⟩
    rw [hnone] at hrc
    cases hrc

theorem TuringMachine.run_add_eq_of_eq {T : TuringMachine.{u, v}} {i j : ℕ}
    (heq : T.run i = T.run j) (k : ℕ) : T.run (i + k) = T.run (j + k) := by
  induction k with
  | zero => simpa using heq
  | succ k ih =>
    rw [show i + (k + 1) = (i + k) + 1 by omega, show j + (k + 1) = (j + k) + 1 by omega,
      run_succ, run_succ, ih]

/-- Pigeonhole step bound: if `T` halts within `m` cells, then the halting time `n` satisfies
`n < Nat.card T.Q * m * (Nat.card T.Γ) ^ m`. -/
theorem TuringMachine.haltsWithinCells_step_bound {T : TuringMachine.{u, v}} {m : ℕ}
    (h : T.HaltsWithinCells m) :
    ∃ n, n < Nat.card T.Q * m * (Nat.card T.Γ) ^ m ∧ T.HaltsAt n ∧
      ∀ k ≤ n, ∀ c, T.run k = some c → c.head < m := by
  classical
  rcases h with ⟨n, hhalts, hbound⟩
  refine ⟨n, ?_, hhalts, hbound⟩
  by_contra hge
  push Not at hge
  set N := Nat.card T.Q * m * (Nat.card T.Γ) ^ m
  have : Finite T.Q := T.finiteQ
  have : Finite T.Γ := T.finiteΓ
  let _ : Fintype T.Q := Fintype.ofFinite T.Q
  let _ : Fintype T.Γ := Fintype.ofFinite T.Γ
  have hrun_some : ∀ i : Fin (N + 1), ∃ c, T.run i.val = some c := fun i ↦
    T.run_some_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hge) hhalts.choose_spec.1
  let f : Fin (N + 1) → T.Q × Fin m × (Fin m → T.Γ) := fun i ↦
    let c := (hrun_some i).choose
    have hc : T.run i.val = some c := (hrun_some i).choose_spec
    have hlt : c.head < m := hbound i.val (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hge) c hc
    (c.state, ⟨c.head, hlt⟩, fun j ↦ c.tape j.val)
  have hcard : Fintype.card (T.Q × Fin m × (Fin m → T.Γ)) < Fintype.card (Fin (N + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, N]
    simp only [Nat.card_eq_fintype_card]
    rw [mul_assoc]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hrun_eq : T.run i.val = T.run j.val := by
    let ci := (hrun_some i).choose
    let cj := (hrun_some j).choose
    have hci : T.run i.val = some ci := (hrun_some i).choose_spec
    have hcj : T.run j.val = some cj := (hrun_some j).choose_spec
    rw [hci, hcj]
    congr 1
    ext
    · exact congrArg Prod.fst hfeq
    · rename_i pos
      by_cases hpos : pos < m
      · exact congrFun (congrArg (fun p ↦ p.2.2) hfeq) ⟨pos, hpos⟩
      · have hbi : ∀ k ≤ i.val, ∀ c, T.run k = some c → c.head < m :=
          fun k hk ↦ hbound k (Nat.le_trans hk (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hge))
        have hbj : ∀ k ≤ j.val, ∀ c, T.run k = some c → c.head < m :=
          fun k hk ↦ hbound k (Nat.le_trans hk (Nat.le_trans (Nat.le_of_lt_succ j.isLt) hge))
        rw [T.run_tape_eq_blank_of_bound hbi hci (Nat.le_of_not_lt hpos),
          T.run_tape_eq_blank_of_bound hbj hcj (Nat.le_of_not_lt hpos)]
    · exact congrArg (fun p ↦ p.2.1.val) hfeq
  -- Repeating configuration at `i ≠ j` contradicts `hhalts`.
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm hrun_eq.symm
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hij (Fin.ext h.symm)))
  have hperiod : ∀ t, ∃ c, T.run t = some c := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht : t < j.val
      · exact T.run_some_of_le (Nat.le_trans (Nat.le_of_lt ht)
          (Nat.le_trans (Nat.le_of_lt_succ j.isLt) hge)) hhalts.choose_spec.1
      · have hsub : t = j.val + (t - j.val) := by omega
        rw [hsub, ← T.run_add_eq_of_eq hrun_eq (t - j.val)]
        exact ih (i.val + (t - j.val)) (by omega)
  have hnone := T.run_none_of_haltsAt (k := 0) hhalts
  obtain ⟨c, hc⟩ := hperiod (n + 1 + 0)
  rw [hnone] at hc
  cases hc

/-! ### Distributed Machines -/

/-- A distributed machine `M = (Q, δ₀, δ, Y, N)` over labelling alphabet `Λ` with counting bound
`β ≥ 1` (`main.tex:176`). -/
structure DistributedMachine (Λ : Type v) (Q : Type w) : Type (max v w) where
  /-- Counting bound `β ∈ ℕ \ {0}`. -/
  beta : ℕ
  /-- Positivity of the counting bound. -/
  beta_pos : 0 < beta
  /-- Finiteness of the state set `Q`. -/
  finiteQ : Finite Q
  /-- Initialization function `δ₀ : Λ → Q`. -/
  init : Λ → Q
  /-- Transition function `δ : Q × [β]^Q → Q`. -/
  delta : Q → (Q → Fin (beta + 1)) → Q
  /-- Accepting states `Y ⊆ Q`. -/
  accept : Set Q
  /-- Rejecting states `N ⊆ Q`. -/
  reject : Set Q
  /-- Accepting and rejecting states are disjoint. -/
  disjoint_accept_reject : Disjoint accept reject

/-- Pull back a distributed machine along a label map `f : Λ' → Λ`. -/
def DistributedMachine.comapLabel {Λ Λ' Q : Type*} (f : Λ' → Λ)
    (M : DistributedMachine Λ Q) : DistributedMachine Λ' Q where
  beta := M.beta
  beta_pos := M.beta_pos
  finiteQ := M.finiteQ
  init l := M.init (f l)
  delta := M.delta
  accept := M.accept
  reject := M.reject
  disjoint_accept_reject := M.disjoint_accept_reject

/-- A configuration of `M` on `G` assigns a state in `Q` to each vertex of `G` (`main.tex:184`). -/
abbrev Config {Λ : Type v} {Q : Type w} (G : LabelledGraph.{u, v} Λ)
    (_M : DistributedMachine Λ Q) : Type (max u w) := G.V → Q

/-- Truncated neighbourhood state count `𝓝_v^C : Q → [β]` (`main.tex:185`). -/
noncomputable def nbhdCount {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (C : G.V → Q) (v : G.V) (q : Q) : Fin (M.beta + 1) :=
  ⟨min (Nat.card { w : G.V // G.graph.Adj v w ∧ C w = q }) M.beta,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem nbhdCount_val {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (C : G.V → Q) (v : G.V) (q : Q) :
    (nbhdCount M G C v q).val =
      min (Nat.card { w : G.V // G.graph.Adj v w ∧ C w = q }) M.beta := by
  rfl

theorem nbhdCount_val_eq_finset_card {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) [Fintype G.V] [DecidableEq Q] [DecidableRel G.graph.Adj]
    (C : G.V → Q) (v : G.V) (q : Q) :
    (nbhdCount M G C v q).val =
      min (Finset.univ.filter fun w ↦ G.graph.Adj v w ∧ C w = q).card M.beta := by
  rw [nbhdCount_val, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem nbhdCount_pos_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (C : G.V → Q) (v : G.V) (q : Q) :
    0 < (nbhdCount M G C v q).val ↔ ∃ w : G.V, G.graph.Adj v w ∧ C w = q := by
  classical
  have : Finite G.V := G.finiteV
  rw [nbhdCount_val, lt_min_iff]
  simp only [M.beta_pos, and_true, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨w, hw⟩, _⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨⟨w, hw⟩, inferInstance⟩⟩

theorem nbhdCount_eq_zero_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (C : G.V → Q) (v : G.V) (q : Q) :
    (nbhdCount M G C v q).val = 0 ↔ ∀ w : G.V, G.graph.Adj v w → C w ≠ q := by
  rw [← not_iff_not]
  simp only [← Nat.pos_iff_ne_zero, nbhdCount_pos_iff]
  push Not
  rfl

theorem nbhdCount_ge_two_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (hβ : 2 ≤ M.beta) (G : LabelledGraph.{u, v} Λ) (C : G.V → Q) (v : G.V) (q : Q) :
    2 ≤ (nbhdCount M G C v q).val ↔
      ∃ w₁ w₂ : G.V, w₁ ≠ w₂ ∧ G.graph.Adj v w₁ ∧ G.graph.Adj v w₂ ∧ C w₁ = q ∧ C w₂ = q := by
  classical
  have : Finite G.V := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  rw [nbhdCount_val_eq_finset_card, le_min_iff]
  simp only [hβ, and_true, Nat.succ_le_iff, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨w₁, w₂, hw₁, hw₂, hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact ⟨w₁, w₂, hne, hw₁.1, hw₂.1, hw₁.2, hw₂.2⟩
  · rintro ⟨w₁, w₂, hne, hadj₁, hadj₂, hc₁, hc₂⟩
    exact ⟨w₁, w₂, by simp [hadj₁, hc₁], by simp [hadj₂, hc₂], hne⟩

/-- Functional update of a configuration under selection `S ⊆ V` (`main.tex:187`). -/
noncomputable def stepConfig {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (S : Set G.V) (C : G.V → Q) : G.V → Q :=
  fun v ↦
    let _ := Classical.propDecidable (v ∈ S)
    if v ∈ S then M.delta (C v) (nbhdCount M G C v) else C v

theorem stepConfig_of_mem {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) {S : Set G.V} {C : G.V → Q} {v : G.V} (hv : v ∈ S) :
    stepConfig M G S C v = M.delta (C v) (nbhdCount M G C v) := by
  classical
  simp only [stepConfig, hv, ↓reduceIte]

theorem stepConfig_of_not_mem {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) {S : Set G.V} {C : G.V → Q} {v : G.V} (hv : v ∉ S) :
    stepConfig M G S C v = C v := by
  classical
  simp only [stepConfig, hv, ↓reduceIte]

/-- Relational step `C —S→_M D` (`main.tex:187`). -/
def Step {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (S : Set G.V) (C D : G.V → Q) : Prop :=
  ∀ v : G.V, (v ∈ S → D v = M.delta (C v) (nbhdCount M G C v)) ∧ (v ∉ S → D v = C v)

theorem step_iff_eq_stepConfig {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (S : Set G.V) (C D : G.V → Q) :
    Step M G S C D ↔ D = stepConfig M G S C := by
  constructor
  · intro h
    funext v
    by_cases hv : v ∈ S
    · rw [stepConfig_of_mem M G hv, (h v).1 hv]
    · rw [stepConfig_of_not_mem M G hv, (h v).2 hv]
  · rintro rfl v
    exact ⟨fun hv ↦ stepConfig_of_mem M G hv, fun hv ↦ stepConfig_of_not_mem M G hv⟩

/-- A schedule selects every vertex infinitely often (`main.tex:195`). -/
def IsSchedule {Λ : Type v} (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) : Prop :=
  ∀ v : G.V, ∀ N : ℕ, ∃ i ≥ N, v ∈ σ i

/-- The unique run of `M` on `G` induced by a sequence of selections `σ` (`main.tex:196-197`). -/
noncomputable def inducedRun {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) : ℕ → G.V → Q
  | 0 => fun v ↦ M.init (G.label v)
  | i + 1 => stepConfig M G (σ i) (inducedRun M G σ i)

@[simp] theorem inducedRun_zero {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (v : G.V) :
    inducedRun M G σ 0 v = M.init (G.label v) := by rfl

@[simp] theorem inducedRun_succ {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) :
    inducedRun M G σ (i + 1) = stepConfig M G (σ i) (inducedRun M G σ i) := by rfl

/-- Relational characterization of a run induced by `σ` (`main.tex:196-197`). -/
def IsInducedRun {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (ρ : ℕ → G.V → Q) : Prop :=
  (∀ v, ρ 0 v = M.init (G.label v)) ∧ ∀ i, Step M G (σ i) (ρ i) (ρ (i + 1))

theorem isInducedRun_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (ρ : ℕ → G.V → Q) :
    IsInducedRun M G σ ρ ↔ ρ = inducedRun M G σ := by
  constructor
  · rintro ⟨h0, hstep⟩
    funext i
    induction i with
    | zero => exact funext h0
    | succ i ih =>
      rw [inducedRun_succ, ← ih]
      exact (step_iff_eq_stepConfig M G (σ i) (ρ i) (ρ (i + 1))).mp (hstep i)
  · rintro rfl
    exact ⟨fun _ ↦ rfl, fun i ↦ (step_iff_eq_stepConfig M G (σ i) _ _).mpr rfl⟩

/-- The synchronous schedule selecting `Set.univ` at every step. -/
def syncSchedule {Λ : Type v} (G : LabelledGraph.{u, v} Λ) : ℕ → Set G.V :=
  fun _ ↦ Set.univ

/-- The unique synchronous run of `M` on `G`. -/
noncomputable def syncRun {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) : ℕ → G.V → Q :=
  inducedRun M G (syncSchedule G)

@[simp] theorem syncRun_zero {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (v : G.V) :
    syncRun M G 0 v = M.init (G.label v) := by rfl

theorem syncRun_succ {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) (i : ℕ) (v : G.V) :
    syncRun M G (i + 1) v = M.delta (syncRun M G i v) (nbhdCount M G (syncRun M G i) v) := by
  exact stepConfig_of_mem M G (Set.mem_univ v)

/-- A configuration is accepting iff every vertex is in `M.accept` (`main.tex:198`). -/
def IsAcceptingConfig {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (C : G.V → Q) : Prop :=
  ∀ v : G.V, C v ∈ M.accept

/-- A configuration is rejecting iff every vertex is in `M.reject` (`main.tex:198`). -/
def IsRejectingConfig {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (C : G.V → Q) : Prop :=
  ∀ v : G.V, C v ∈ M.reject

/-- A run is accepting iff it is eventually always accepting (`main.tex:199`). -/
def IsAcceptingRun {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (ρ : ℕ → G.V → Q) : Prop :=
  ∃ I : ℕ, ∀ i ≥ I, IsAcceptingConfig M (ρ i)

/-- A run is rejecting iff it is eventually always rejecting (`main.tex:199`). -/
def IsRejectingRun {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (ρ : ℕ → G.V → Q) : Prop :=
  ∃ I : ℕ, ∀ i ≥ I, IsRejectingConfig M (ρ i)

theorem not_acceptingRun_and_rejectingRun {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} {ρ : ℕ → G.V → Q}
    (hacc : IsAcceptingRun M ρ) (hrej : IsRejectingRun M ρ) : False := by
  rcases hacc with ⟨I₁, h₁⟩
  rcases hrej with ⟨I₂, h₂⟩
  obtain ⟨v⟩ := G.connected.nonempty
  have hv₁ := h₁ (max I₁ I₂) (le_max_left _ _) v
  have hv₂ := h₂ (max I₁ I₂) (le_max_right _ _) v
  exact Set.disjoint_left.mp M.disjoint_accept_reject hv₁ hv₂

/-! ### Isomorphism Invariance -/

theorem nbhdCount_iso {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G₁ G₂ : LabelledGraph.{u, v} Λ} (e : G₁.graph ≃g G₂.graph)
    (C₁ : G₁.V → Q) (C₂ : G₂.V → Q) (hC : ∀ v, C₂ (e v) = C₁ v) (v : G₁.V) :
    nbhdCount M G₂ C₂ (e v) = nbhdCount M G₁ C₁ v := by
  funext q
  apply Fin.ext
  rw [nbhdCount_val, nbhdCount_val]
  congr 1
  symm
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨w, hadj, hcw⟩ ↦ ⟨e w, (e.map_rel_iff).mpr hadj, by rw [hC w, hcw]⟩
      invFun := fun ⟨w', hadj', hcw'⟩ ↦
        ⟨e.symm w', by
          have h := (e.symm.map_rel_iff).mpr hadj'
          simpa only [RelIso.symm_apply_apply] using h, by
          have := hC (e.symm w')
          simp only [RelIso.apply_symm_apply] at this
          rw [← this, hcw']⟩
      left_inv := fun ⟨w, _, _⟩ ↦ Subtype.ext (e.symm_apply_apply w)
      right_inv := fun ⟨w', _, _⟩ ↦ Subtype.ext (e.apply_symm_apply w') }

theorem inducedRun_iso {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G₁ G₂ : LabelledGraph.{u, v} Λ} (iso : LabelledGraph.Iso G₁ G₂)
    (σ : ℕ → Set G₁.V) (i : ℕ) (v : G₁.V) :
    inducedRun M G₂ (fun k ↦ iso.toIso '' σ k) i (iso.toIso v) = inducedRun M G₁ σ i v := by
  induction i generalizing v with
  | zero =>
    simp only [inducedRun_zero, iso.map_label]
  | succ i ih =>
    rw [inducedRun_succ, inducedRun_succ]
    by_cases hv : v ∈ σ i
    · have hv' : iso.toIso v ∈ iso.toIso '' σ i := ⟨v, hv, rfl⟩
      rw [stepConfig_of_mem M G₂ hv', stepConfig_of_mem M G₁ hv, ih v,
        nbhdCount_iso M iso.toIso _ _ ih v]
    · have hv' : iso.toIso v ∉ iso.toIso '' σ i := by
        rintro ⟨w, hw, heq⟩
        exact hv (iso.toIso.injective heq ▸ hw)
      rw [stepConfig_of_not_mem M G₂ hv', stepConfig_of_not_mem M G₁ hv, ih v]

theorem syncRun_comapLabel {Λ₁ Λ₂ Q : Type*} (f : Λ₁ → Λ₂) (M : DistributedMachine Λ₂ Q)
    (G : LabelledGraph.{u} Λ₁) (i : ℕ) (v : G.V) :
    syncRun (M.comapLabel f) G i v = syncRun M (G.mapLabel f) i v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [syncRun_succ, syncRun_succ (G := G.mapLabel f) (v := v), ih v]
    have hfun : syncRun (M.comapLabel f) G i = syncRun M (G.mapLabel f) i := funext ih
    have hnbhd : nbhdCount (M.comapLabel f) G (syncRun (M.comapLabel f) G i) v =
        nbhdCount M (G.mapLabel f) (syncRun M (G.mapLabel f) i) v := by
      funext q
      apply Fin.ext
      rw [nbhdCount_val, nbhdCount_val (G := G.mapLabel f) (v := v), hfun]
      rfl
    rw [hnbhd]
    rfl

/-! ### Classes of Distributed Automata and Schedulers -/

/-- Detection parameter: existence detection (`d`, `β = 1`) vs counting detection (`D`, `β > 1`)
(`main.tex:218-219`). -/
inductive Detection : Type
  /-- Existence detection (`d`): `β = 1`. -/
  | exist
  /-- Counting detection (`D`): `β > 1`. -/
  | count
  deriving DecidableEq, Repr

/-- Acceptance parameter: halting (`a`) vs stable consensus (`A`) (`main.tex:221-223`). -/
inductive Acceptance : Type
  /-- Halting acceptance (`a`): accepting and rejecting states are absorbing. -/
  | halt
  /-- Stable consensus (`A`): no halting constraint. -/
  | stable
  deriving DecidableEq, Repr

/-- Selection parameter: synchronous (`$`), liberal (`s`), or exclusive (`S`)
(`main.tex:225-228`). -/
inductive Selection : Type
  /-- Synchronous selection (`$`): `s(G) = {V}`. -/
  | sync
  /-- Liberal selection (`s`): `s(G) = P(V)`. -/
  | liberal
  /-- Exclusive selection (`S`): `s(G) = {{v} | v ∈ V}`. -/
  | exclusive
  deriving DecidableEq, Repr

/-- Fairness parameter: weak fairness (`f`) vs strong fairness (`F`) (`main.tex:230-234`). -/
inductive Fairness : Type
  /-- Weak fairness (`f`): all schedules in `s(G)^ℕ`. -/
  | weak
  /-- Strong fairness (`F`): every finite word in `s(G)*` occurs infinitely often. -/
  | strong
  deriving DecidableEq, Repr

/-- Full 4-parameter class `xywz` of distributed automata. -/
@[ext] structure AutomatonClass : Type where
  /-- Detection parameter `x ∈ {d, D}`. -/
  det : Detection
  /-- Acceptance parameter `y ∈ {a, A}`. -/
  acc : Acceptance
  /-- Selection parameter `w ∈ {$, s, S}`. -/
  sel : Selection
  /-- Fairness parameter `z ∈ {f, F}`. -/
  fair : Fairness
  deriving DecidableEq, Repr

/-- Three-parameter equivalence class `xyz` (implicitly using liberal selection `xysz`)
(`main.tex:119, 240`). -/
@[ext] structure EquivClass : Type where
  /-- Detection parameter `x ∈ {d, D}`. -/
  det : Detection
  /-- Acceptance parameter `y ∈ {a, A}`. -/
  acc : Acceptance
  /-- Fairness parameter `z ∈ {f, F}`. -/
  fair : Fairness
  deriving DecidableEq, Repr

/-- Embed a 3-parameter equivalence class `xyz` as `xysz`. -/
@[expose] def EquivClass.toAutomatonClass (c : EquivClass) : AutomatonClass :=
  ⟨c.det, c.acc, .liberal, c.fair⟩

/-- The six non-trivial equivalence classes (`xy ≠ da`, `main.tex:258`). -/
@[expose] def EquivClass.isNonTrivial (c : EquivClass) : Prop :=
  ¬ (c.det = .exist ∧ c.acc = .halt)

/-- Whether a distributed machine satisfies detection parameter `det` (`main.tex:219`). -/
def MachineMatchesDet {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    Detection → Prop
  | .exist => M.beta = 1
  | .count => 1 < M.beta

/-- Whether a distributed machine satisfies acceptance parameter `acc` (`main.tex:222-223`). -/
def MachineMatchesAcc {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    Acceptance → Prop
  | .halt => ∀ q ∈ M.accept ∪ M.reject, ∀ N, M.delta q N = q
  | .stable => True

/-- Whether a distributed machine satisfies `(det, acc)`. -/
def MachineMatchesClass {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (det : Detection) (acc : Acceptance) : Prop :=
  MachineMatchesDet M det ∧ MachineMatchesAcc M acc

/-- Halting states remain fixed forever along any induced run. -/
theorem halting_state_stable {Λ : Type v} {Q : Type w} {M : DistributedMachine Λ Q}
    (hhalt : MachineMatchesAcc M .halt) (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V)
    {v : G.V} {i : ℕ} (hq : inducedRun M G σ i v ∈ M.accept ∪ M.reject) :
    ∀ j ≥ i, inducedRun M G σ j v = inducedRun M G σ i v := by
  intro j hji
  induction j, hji using Nat.le_induction with
  | base => rfl
  | succ k hki ih =>
    rw [inducedRun_succ]
    by_cases hv : v ∈ σ k
    · rw [stepConfig_of_mem M G hv, ih]
      exact hhalt _ hq _
    · rw [stepConfig_of_not_mem M G hv, ih]

/-- In a halting machine, an accepting run never visits a rejecting state at any node. -/
theorem halting_acceptingRun_not_mem_reject {Λ : Type v} {Q : Type w}
    {M : DistributedMachine Λ Q} (hhalt : MachineMatchesAcc M .halt)
    {G : LabelledGraph.{u, v} Λ} {σ : ℕ → Set G.V}
    (hacc : IsAcceptingRun M (inducedRun M G σ)) (i : ℕ) (v : G.V) :
    inducedRun M G σ i v ∉ M.reject := by
  intro hrej
  rcases hacc with ⟨I, hI⟩
  have hst := halting_state_stable hhalt G σ (Or.inr hrej) (max i I) (le_max_left _ _)
  have hya := hI (max i I) (le_max_right _ _) v
  rw [hst] at hya
  exact Set.disjoint_left.mp M.disjoint_accept_reject hya hrej

/-- In a halting machine, a rejecting run never visits an accepting state at any node. -/
theorem halting_rejectingRun_not_mem_accept {Λ : Type v} {Q : Type w}
    {M : DistributedMachine Λ Q} (hhalt : MachineMatchesAcc M .halt)
    {G : LabelledGraph.{u, v} Λ} {σ : ℕ → Set G.V}
    (hrej : IsRejectingRun M (inducedRun M G σ)) (i : ℕ) (v : G.V) :
    inducedRun M G σ i v ∉ M.accept := by
  intro hacc
  rcases hrej with ⟨I, hI⟩
  have hst := halting_state_stable hhalt G σ (Or.inl hacc) (max i I) (le_max_left _ _)
  have hra := hI (max i I) (le_max_right _ _) v
  rw [hst] at hra
  exact Set.disjoint_left.mp M.disjoint_accept_reject hacc hra

/-- A scheduler `Σ = (s, f)` (`main.tex:201-204`). -/
structure Scheduler (Λ : Type v) : Type (max (u + 1) v) where
  /-- Permitted selections `s(G) ⊆ P(V)`. -/
  permitted : (G : LabelledGraph.{u, v} Λ) → Set (Set G.V)
  /-- Every node belongs to at least one permitted selection (`⋃_{S ∈ s(G)} S = V`). -/
  permitted_cover : ∀ G (v : G.V), ∃ S ∈ permitted G, v ∈ S
  /-- Fair schedules `f(G) ⊆ s(G)^ℕ`. -/
  fair : (G : LabelledGraph.{u, v} Λ) → Set (ℕ → Set G.V)
  /-- Every fair schedule uses only permitted selections. -/
  fair_subset_permitted : ∀ G σ, σ ∈ fair G → ∀ i, σ i ∈ permitted G
  /-- Every fair schedule is a schedule (selects every vertex infinitely often). -/
  fair_isSchedule : ∀ G σ, σ ∈ fair G → IsSchedule G σ

/-- Permitted selections `s(G)` for each selection mode (`main.tex:225-228`). -/
def permittedSet {Λ : Type v} (sel : Selection) (G : LabelledGraph.{u, v} Λ) : Set (Set G.V) :=
  match sel with
  | .sync => {Set.univ}
  | .liberal => Set.univ
  | .exclusive => { S | ∃ v : G.V, S = {v} }

theorem permittedSet_cover {Λ : Type v} (sel : Selection) (G : LabelledGraph.{u, v} Λ)
    (v : G.V) : ∃ S ∈ permittedSet sel G, v ∈ S := by
  cases sel with
  | sync => exact ⟨Set.univ, rfl, Set.mem_univ v⟩
  | liberal => exact ⟨Set.univ, Set.mem_univ _, Set.mem_univ v⟩
  | exclusive => exact ⟨{v}, ⟨v, rfl⟩, Set.mem_singleton v⟩

/-- Strong fairness predicate: every finite sequence of permitted selections occurs as a
contiguous factor infinitely often (`main.tex:233`). -/
def IsStronglyFair {Λ : Type v} (G : LabelledGraph.{u, v} Λ) (sel : Selection)
    (σ : ℕ → Set G.V) : Prop :=
  (∀ i, σ i ∈ permittedSet sel G) ∧
  ∀ (w : List (Set G.V)), (∀ S ∈ w, S ∈ permittedSet sel G) →
    ∀ N : ℕ, ∃ j ≥ N, ∀ (k : ℕ) (hk : k < w.length), σ (j + k) = w[k]

theorem isStronglyFair_isSchedule {Λ : Type v} {G : LabelledGraph.{u, v} Λ} {sel : Selection}
    {σ : ℕ → Set G.V} (h : IsStronglyFair G sel σ) : IsSchedule G σ := by
  intro v N
  obtain ⟨S, hS, hvS⟩ := permittedSet_cover sel G v
  obtain ⟨j, hjN, hj⟩ := h.2 [S] (by simpa using hS) N
  refine ⟨j, hjN, ?_⟩
  have h0 : σ j = S := by
    have := hj 0 (by simp)
    simpa only [Nat.add_zero, List.getElem_cons_zero] using this
  rwa [h0]

/-- Standard scheduler for selection `sel` and fairness `fair` (`main.tex:225-235`). -/
def stdScheduler {Λ : Type v} (sel : Selection) (fair : Fairness) : Scheduler.{u, v} Λ where
  permitted := permittedSet sel
  permitted_cover := permittedSet_cover sel
  fair G := match fair with
    | .weak => { σ | (∀ i, σ i ∈ permittedSet sel G) ∧ IsSchedule G σ }
    | .strong => { σ | IsStronglyFair G sel σ }
  fair_subset_permitted G σ hσ := by
    cases fair with
    | weak => exact hσ.1
    | strong => exact hσ.1
  fair_isSchedule G σ hσ := by
    cases fair with
    | weak => exact hσ.2
    | strong => exact isStronglyFair_isSchedule hσ

/-- Existence of a strongly fair schedule on any finite connected graph for any selection mode. -/
theorem exists_stronglyFair_schedule {Λ : Type v} (sel : Selection)
    (G : LabelledGraph.{u, v} Λ) : ∃ σ, IsStronglyFair G sel σ := by
  classical
  have : Finite G.V := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  let P := { S : Set G.V // S ∈ permittedSet sel G }
  have hPfin : Finite P := Subtype.finite
  have hPne : Nonempty P := by
    obtain ⟨v⟩ := G.connected.nonempty
    obtain ⟨S, hS, _⟩ := permittedSet_cover sel G v
    exact ⟨⟨S, hS⟩⟩
  let s₀ : P := hPne.some
  have hListCount : Countable (List P) := inferInstance
  have hListNe : Nonempty (List P) := ⟨[]⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List P)
  -- Block `k` is `enum (Nat.unpair k).1 ++ [s₀]`, always non-empty.
  let blk : ℕ → List P := fun k ↦ enum (Nat.unpair k).1 ++ [s₀]
  have hblk_pos : ∀ k, 0 < (blk k).length := fun k ↦ by
    simp only [blk, List.length_append, List.length_singleton]
    omega
  -- Cumulative starting index of block `k`.
  let pos : ℕ → ℕ := Nat.rec 0 (fun k acc ↦ acc + (blk k).length)
  have hpos_succ : ∀ k, pos (k + 1) = pos k + (blk k).length := fun _ ↦ rfl
  have hpos_ge : ∀ k, k ≤ pos k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hpos_succ]
      have := hblk_pos k
      omega
  have hpos_mono : StrictMono pos := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hpos_succ]
    have := hblk_pos k
    omega
  -- For every `i`, there is a unique block `k` with `pos k ≤ i < pos (k + 1)`.
  have hblock : ∀ i, ∃ k, pos k ≤ i ∧ i < pos (k + 1) := by
    intro i
    have hex : ∃ k, i < pos (k + 1) :=
      ⟨i, Nat.lt_of_le_of_lt (hpos_ge i) (hpos_mono (Nat.lt_succ_self i))⟩
    have hk_lt : i < pos (Nat.find hex + 1) := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_, hk_lt⟩
    cases hfk : Nat.find hex with
    | zero => exact Nat.zero_le i
    | succ k' =>
      have hnot : ¬ (i < pos (k' + 1)) := Nat.find_min hex (by omega)
      omega
  have hblock_unique : ∀ {i k₁ k₂}, pos k₁ ≤ i → i < pos (k₁ + 1) →
      pos k₂ ≤ i → i < pos (k₂ + 1) → k₁ = k₂ := by
    intro i k₁ k₂ h1l h1r h2l h2r
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : pos (k₁ + 1) ≤ pos k₂ := hpos_mono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : pos (k₂ + 1) ≤ pos k₁ := hpos_mono.monotone (Nat.succ_le_of_lt hgt)
      omega
  let σ : ℕ → Set G.V := fun i ↦
    let k := (hblock i).choose
    have hk : pos k ≤ i ∧ i < pos (k + 1) := (hblock i).choose_spec
    have hlt : i - pos k < (blk k).length := by
      have := hk.2
      rw [hpos_succ] at this
      omega
    ((blk k)[i - pos k]'hlt).val
  refine ⟨σ, ?_, ?_⟩
  · intro i
    exact ((blk (hblock i).choose)[i - pos (hblock i).choose]'(by
      have := (hblock i).choose_spec
      rw [hpos_succ] at this
      omega)).property
  · intro w hw N
    let wP : List P := w.pmap (fun S hS ↦ ⟨S, hS⟩) hw
    have hwP_len : wP.length = w.length := List.length_pmap
    obtain ⟨a, ha⟩ := henum wP
    let k := Nat.pair a N
    have hk_ge : N ≤ k := Nat.right_le_pair a N
    have hblk_k : blk k = wP ++ [s₀] := by
      dsimp only [blk, k]
      rw [Nat.unpair_pair, ha]
    refine ⟨pos k, Nat.le_trans hk_ge (hpos_ge k), ?_⟩
    intro r hr
    have hlt_blk : r < (blk k).length := by
      rw [hblk_k, List.length_append, List.length_singleton, hwP_len]
      omega
    have hlo : pos k ≤ pos k + r := Nat.le_add_right _ _
    have hhi : pos k + r < pos (k + 1) := by rw [hpos_succ]; omega
    have hk_eq : (hblock (pos k + r)).choose = k :=
      hblock_unique (hblock (pos k + r)).choose_spec.1 (hblock (pos k + r)).choose_spec.2 hlo hhi
    have hσ_eq : σ (pos k + r) = ((blk k)[r]'hlt_blk).val := by
      have haux : ∀ (m : ℕ) (hlt : pos k + r - pos m < (blk m).length),
          m = k → ((blk m)[pos k + r - pos m]'hlt).val = ((blk k)[r]'hlt_blk).val := by
        intro m hlt hm
        subst hm
        have hsub : pos k + r - pos k = r := Nat.add_sub_cancel_left _ _
        simp only [hsub]
      exact haux (hblock (pos k + r)).choose _ hk_eq
    rw [hσ_eq]
    have hget : ∀ (L : List P) (hlt : r < L.length), L = wP ++ [s₀] →
        L[r]'hlt = wP[r]'(by omega) := by
      intro L hlt hL
      subst hL
      exact List.getElem_append_left (by omega)
    rw [hget (blk k) hlt_blk hblk_k]
    simp [wP]

/-- Every standard scheduler has at least one fair schedule on every graph. -/
theorem stdScheduler_fair_nonempty {Λ : Type v} (sel : Selection) (fair : Fairness)
    (G : LabelledGraph.{u, v} Λ) : ((stdScheduler.{u, v} sel fair).fair G).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_stronglyFair_schedule sel G
  cases fair with
  | strong => exact ⟨σ, hσ⟩
  | weak => exact ⟨σ, hσ.1, isStronglyFair_isSchedule hσ⟩

/-- Every strongly fair schedule is also weakly fair. -/
theorem strongFair_subset_weakFair {Λ : Type v} (sel : Selection)
    (G : LabelledGraph.{u, v} Λ) :
    (stdScheduler.{u, v} sel .strong).fair G ⊆ (stdScheduler.{u, v} sel .weak).fair G := by
  intro σ hσ
  exact ⟨hσ.1, isStronglyFair_isSchedule hσ⟩

/-- Under synchronous selection, the unique fair schedule is `syncSchedule G`. -/
theorem sync_fair_eq_syncSchedule {Λ : Type v} (fair : Fairness)
    (G : LabelledGraph.{u, v} Λ) {σ : ℕ → Set G.V}
    (hσ : σ ∈ (stdScheduler.{u, v} .sync fair).fair G) :
    σ = syncSchedule G := by
  funext i
  have hperm := (stdScheduler .sync fair).fair_subset_permitted G σ hσ i
  exact Set.mem_singleton_iff.mp hperm

theorem syncSchedule_mem_fair {Λ : Type v} (fair : Fairness) (G : LabelledGraph.{u, v} Λ) :
    syncSchedule G ∈ (stdScheduler.{u, v} .sync fair).fair G := by
  obtain ⟨σ, hσ⟩ := stdScheduler_fair_nonempty .sync fair G
  rwa [sync_fair_eq_syncSchedule fair G hσ] at hσ

/-! ### Consistency, Distributed Automata, and Languages -/

/-- Consistency condition of `(M, sched)` on a class of graphs `C` (`main.tex:206`). -/
def IsConsistentOn {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (sched : Scheduler.{u, v} Λ) (C : Set (LabelledGraph.{u, v} Λ)) : Prop :=
  ∀ G ∈ C,
    (∀ σ ∈ sched.fair G, IsAcceptingRun M (inducedRun M G σ)) ∨
    (∀ σ ∈ sched.fair G, IsRejectingRun M (inducedRun M G σ))

/-- A `C`-distributed automaton over `Λ` (`main.tex:208`). -/
structure RestrictedAutomaton (Λ : Type v) (C : Set (LabelledGraph.{u, v} Λ)) :
    Type (max (u + 1) v (w + 1)) where
  /-- State space. -/
  Q : Type w
  /-- Underlying distributed machine. -/
  machine : DistributedMachine Λ Q
  /-- Scheduler. -/
  scheduler : Scheduler.{u, v} Λ
  /-- Consistency condition on `C`. -/
  consistent : IsConsistentOn machine scheduler C

/-- A distributed automaton (consistent on all graphs `G`, `main.tex:210`). -/
abbrev DistributedAutomaton (Λ : Type v) :=
  RestrictedAutomaton.{u, v, u} Λ Set.univ

/-- Whether a `C`-distributed automaton accepts `G` (`G ∈ C` and all fair runs accept). -/
def RestrictedAutomaton.Accepts {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (G : LabelledGraph.{u, v} Λ) : Prop :=
  G ∈ C ∧ ∀ σ ∈ A.scheduler.fair G, IsAcceptingRun A.machine (inducedRun A.machine G σ)

/-- Whether a `C`-distributed automaton rejects `G` (`G ∈ C` and all fair runs reject). -/
def RestrictedAutomaton.Rejects {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (G : LabelledGraph.{u, v} Λ) : Prop :=
  G ∈ C ∧ ∀ σ ∈ A.scheduler.fair G, IsRejectingRun A.machine (inducedRun A.machine G σ)

/-- Language `L(A) ⊆ C` accepted by a `C`-distributed automaton (`main.tex:209`). -/
def RestrictedAutomaton.language {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) : Set (LabelledGraph.{u, v} Λ) :=
  { G | A.Accepts G }

/-- Whether a `C`-distributed automaton belongs to class `cls = xywz`. -/
def RestrictedAutomaton.InClass {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (cls : AutomatonClass) : Prop :=
  MachineMatchesClass A.machine cls.det cls.acc ∧
  A.scheduler = stdScheduler cls.sel cls.fair

theorem RestrictedAutomaton.accepts_iff_of_sync {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {A : RestrictedAutomaton.{u, v, w} Λ C} {fair : Fairness}
    (hsched : A.scheduler = stdScheduler .sync fair) {G : LabelledGraph.{u, v} Λ} :
    A.Accepts G ↔ G ∈ C ∧ IsAcceptingRun A.machine (syncRun A.machine G) := by
  simp only [Accepts, hsched]
  constructor
  · rintro ⟨hG, h⟩
    exact ⟨hG, h (syncSchedule G) (syncSchedule_mem_fair fair G)⟩
  · rintro ⟨hG, h⟩
    refine ⟨hG, fun σ hσ ↦ ?_⟩
    rw [sync_fair_eq_syncSchedule fair G hσ]
    exact h

theorem RestrictedAutomaton.not_accepts_and_rejects {Λ : Type v}
    {C : Set (LabelledGraph.{u, v} Λ)} {A : RestrictedAutomaton.{u, v, w} Λ C}
    {G : LabelledGraph.{u, v} Λ} (hne : (A.scheduler.fair G).Nonempty)
    (hacc : A.Accepts G) (hrej : A.Rejects G) : False := by
  obtain ⟨σ, hσ⟩ := hne
  exact not_acceptingRun_and_rejectingRun A.machine (hacc.2 σ hσ) (hrej.2 σ hσ)

theorem RestrictedAutomaton.rejects_iff_not_accepts {Λ : Type v}
    {C : Set (LabelledGraph.{u, v} Λ)} {A : RestrictedAutomaton.{u, v, w} Λ C}
    {G : LabelledGraph.{u, v} Λ} (hG : G ∈ C) (hne : (A.scheduler.fair G).Nonempty) :
    A.Rejects G ↔ ¬ A.Accepts G := by
  constructor
  · intro hrej hacc
    exact A.not_accepts_and_rejects hne hacc hrej
  · intro hna
    rcases A.consistent G hG with hacc | hrej
    · exact (hna ⟨hG, hacc⟩).elim
    · exact ⟨hG, hrej⟩

/-- Synchronous consistency reduces to every graph in `C` having an accepting or rejecting
synchronous run. -/
theorem isConsistentOn_sync_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (fair : Fairness) (C : Set (LabelledGraph.{u, v} Λ)) :
    IsConsistentOn M (stdScheduler.{u, v} .sync fair) C ↔
      ∀ G ∈ C, IsAcceptingRun M (syncRun M G) ∨ IsRejectingRun M (syncRun M G) := by
  constructor
  · intro h G hG
    rcases h G hG with hacc | hrej
    · exact Or.inl (hacc (syncSchedule G) (syncSchedule_mem_fair fair G))
    · exact Or.inr (hrej (syncSchedule G) (syncSchedule_mem_fair fair G))
  · intro h G hG
    rcases h G hG with hacc | hrej
    · left
      intro σ hσ
      rwa [sync_fair_eq_syncSchedule fair G hσ]
    · right
      intro σ hσ
      rwa [sync_fair_eq_syncSchedule fair G hσ]

/-! ### Basic Class Liftings -/

/-- Lift any `xywf`-automaton to an `xywF`-automaton with the exact same machine and language. -/
def RestrictedAutomaton.weakToStrong {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {det : Detection} {acc : Acceptance} {sel : Selection}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (hcls : A.InClass ⟨det, acc, sel, .weak⟩) :
    RestrictedAutomaton.{u, v, w} Λ C where
  Q := A.Q
  machine := A.machine
  scheduler := stdScheduler sel .strong
  consistent G hG := by
    rcases A.consistent G hG with hacc | hrej
    · left
      intro σ hσ
      rw [hcls.2] at hacc
      exact hacc σ (strongFair_subset_weakFair sel G hσ)
    · right
      intro σ hσ
      rw [hcls.2] at hrej
      exact hrej σ (strongFair_subset_weakFair sel G hσ)

theorem RestrictedAutomaton.weakToStrong_inClass {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {det : Detection} {acc : Acceptance} {sel : Selection}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (hcls : A.InClass ⟨det, acc, sel, .weak⟩) :
    (A.weakToStrong hcls).InClass ⟨det, acc, sel, .strong⟩ :=
  ⟨hcls.1, rfl⟩

theorem RestrictedAutomaton.weakToStrong_language {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {det : Detection} {acc : Acceptance} {sel : Selection}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (hcls : A.InClass ⟨det, acc, sel, .weak⟩) :
    (A.weakToStrong hcls).language = A.language := by
  ext G
  simp only [language, Set.mem_ofPred_eq, Accepts, weakToStrong]
  constructor
  · rintro ⟨hG, hstrong⟩
    refine ⟨hG, ?_⟩
    rcases A.consistent G hG with hacc | hrej
    · exact hacc
    · exfalso
      obtain ⟨σ, hσ⟩ := stdScheduler_fair_nonempty sel .strong G
      rw [hcls.2] at hrej
      exact not_acceptingRun_and_rejectingRun A.machine (hstrong σ hσ)
        (hrej σ (strongFair_subset_weakFair sel G hσ))
  · rintro ⟨hG, hweak⟩
    refine ⟨hG, fun σ hσ ↦ ?_⟩
    rw [hcls.2] at hweak
    exact hweak σ (strongFair_subset_weakFair sel G hσ)

/-- Raise a machine's counting bound to `β' ≥ M.beta`, clamping the neighbourhood input back
to `[M.beta]`. -/
def DistributedMachine.raiseBeta {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (β' : ℕ) (hβ : M.beta ≤ β') : DistributedMachine Λ Q where
  beta := β'
  beta_pos := lt_of_lt_of_le M.beta_pos hβ
  finiteQ := M.finiteQ
  init := M.init
  delta q N := M.delta q fun q' ↦
    ⟨min (N q').val M.beta, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  accept := M.accept
  reject := M.reject
  disjoint_accept_reject := M.disjoint_accept_reject

theorem DistributedMachine.raiseBeta_inducedRun {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (β' : ℕ) (hβ : M.beta ≤ β')
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) :
    inducedRun (M.raiseBeta β' hβ) G σ i = inducedRun M G σ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext v
    rw [inducedRun_succ, inducedRun_succ, ih]
    by_cases hv : v ∈ σ i
    · rw [stepConfig_of_mem _ G hv, stepConfig_of_mem _ G hv]
      simp only [raiseBeta]
      congr 1
      funext q'
      apply Fin.ext
      simp only [nbhdCount_val, min_assoc, min_eq_right hβ]
    · rw [stepConfig_of_not_mem _ G hv, stepConfig_of_not_mem _ G hv]

theorem DistributedMachine.raiseBeta_matchesAcc {Λ : Type v} {Q : Type w}
    (M : DistributedMachine Λ Q) (β' : ℕ) (hβ : M.beta ≤ β') (acc : Acceptance)
    (hacc : MachineMatchesAcc M acc) :
    MachineMatchesAcc (M.raiseBeta β' hβ) acc := by
  cases acc with
  | stable => trivial
  | halt =>
    intro q hq N
    exact hacc q hq _

/-- Lift a `d`-machine (`β = 1`) to a `D`-machine (`β = 2`) preserving runs and acceptance. -/
def RestrictedAutomaton.existToCount {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {acc : Acceptance} {sel : Selection} {fair : Fairness}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (hcls : A.InClass ⟨.exist, acc, sel, fair⟩) :
    RestrictedAutomaton.{u, v, w} Λ C where
  Q := A.Q
  machine := A.machine.raiseBeta 2 (by rw [hcls.1.1]; omega)
  scheduler := A.scheduler
  consistent G hG := by
    have hrun : ∀ σ, inducedRun (A.machine.raiseBeta 2 (by rw [hcls.1.1]; omega)) G σ =
        inducedRun A.machine G σ := fun σ ↦
      funext (A.machine.raiseBeta_inducedRun 2 (by rw [hcls.1.1]; omega) G σ)
    rcases A.consistent G hG with hacc | hrej
    · left
      intro σ hσ
      rw [hrun σ]
      exact hacc σ hσ
    · right
      intro σ hσ
      rw [hrun σ]
      exact hrej σ hσ

theorem RestrictedAutomaton.existToCount_inClass {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {acc : Acceptance} {sel : Selection} {fair : Fairness}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (hcls : A.InClass ⟨.exist, acc, sel, fair⟩) :
    (A.existToCount hcls).InClass ⟨.count, acc, sel, fair⟩ := by
  refine ⟨⟨?_, ?_⟩, hcls.2⟩
  · change 1 < 2
    omega
  · exact A.machine.raiseBeta_matchesAcc 2 (by rw [hcls.1.1]; omega) acc hcls.1.2

theorem RestrictedAutomaton.existToCount_language {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {acc : Acceptance} {sel : Selection} {fair : Fairness}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (hcls : A.InClass ⟨.exist, acc, sel, fair⟩) :
    (A.existToCount hcls).language = A.language := by
  ext G
  have hrun : ∀ σ, inducedRun (A.machine.raiseBeta 2 (by rw [hcls.1.1]; omega)) G σ =
      inducedRun A.machine G σ := fun σ ↦
    funext (A.machine.raiseBeta_inducedRun 2 (by rw [hcls.1.1]; omega) G σ)
  simp only [language, Set.mem_ofPred_eq, Accepts, existToCount]
  constructor <;> rintro ⟨hG, h⟩ <;> refine ⟨hG, fun σ hσ ↦ ?_⟩
  · have := h σ hσ; rwa [hrun σ] at this
  · rw [hrun σ]; exact h σ hσ

/-- Any halting automaton is also a stable-consensus automaton. -/
theorem RestrictedAutomaton.haltToStable_inClass {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    {det : Detection} {sel : Selection} {fair : Fairness}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (hcls : A.InClass ⟨det, .halt, sel, fair⟩) :
    A.InClass ⟨det, .stable, sel, fair⟩ :=
  ⟨⟨hcls.1.1, trivial⟩, hcls.2⟩

/-! ### Semantic Characterization Lemmas -/

theorem TuringMachine.haltsAt_iff (T : TuringMachine.{u, v}) (n : ℕ) :
    T.HaltsAt n ↔ ∃ c, T.run n = some c ∧ T.step c = none := by rfl

theorem TuringMachine.haltsOnBlankTape_iff (T : TuringMachine.{u, v}) :
    T.HaltsOnBlankTape ↔ ∃ n, T.HaltsAt n := by rfl

theorem TuringMachine.haltsWithinCells_iff (T : TuringMachine.{u, v}) (m : ℕ) :
    T.HaltsWithinCells m ↔
      ∃ n, T.HaltsAt n ∧ ∀ k ≤ n, ∀ c, T.run k = some c → c.head < m := by rfl

theorem isSchedule_iff {Λ : Type v} (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) :
    IsSchedule G σ ↔ ∀ v : G.V, ∀ N : ℕ, ∃ i ≥ N, v ∈ σ i := by rfl

theorem isAcceptingConfig_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (C : G.V → Q) :
    IsAcceptingConfig M C ↔ ∀ v : G.V, C v ∈ M.accept := by rfl

theorem isRejectingConfig_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (C : G.V → Q) :
    IsRejectingConfig M C ↔ ∀ v : G.V, C v ∈ M.reject := by rfl

theorem isAcceptingRun_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (ρ : ℕ → G.V → Q) :
    IsAcceptingRun M ρ ↔ ∃ I : ℕ, ∀ i ≥ I, ∀ v : G.V, ρ i v ∈ M.accept := by rfl

theorem isRejectingRun_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    {G : LabelledGraph.{u, v} Λ} (ρ : ℕ → G.V → Q) :
    IsRejectingRun M ρ ↔ ∃ I : ℕ, ∀ i ≥ I, ∀ v : G.V, ρ i v ∈ M.reject := by rfl

theorem machineMatchesDet_exist_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    MachineMatchesDet M .exist ↔ M.beta = 1 := by rfl

theorem machineMatchesDet_count_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    MachineMatchesDet M .count ↔ 1 < M.beta := by rfl

theorem machineMatchesAcc_halt_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    MachineMatchesAcc M .halt ↔ ∀ q ∈ M.accept ∪ M.reject, ∀ N, M.delta q N = q := by rfl

theorem machineMatchesAcc_stable {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q) :
    MachineMatchesAcc M .stable := by trivial

theorem machineMatchesClass_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (det : Detection) (acc : Acceptance) :
    MachineMatchesClass M det acc ↔ MachineMatchesDet M det ∧ MachineMatchesAcc M acc := by rfl

theorem isStronglyFair_iff {Λ : Type v} (G : LabelledGraph.{u, v} Λ) (sel : Selection)
    (σ : ℕ → Set G.V) :
    IsStronglyFair G sel σ ↔
      (∀ i, σ i ∈ permittedSet sel G) ∧
      ∀ (w : List (Set G.V)), (∀ S ∈ w, S ∈ permittedSet sel G) →
        ∀ N : ℕ, ∃ j ≥ N, ∀ (k : ℕ) (hk : k < w.length), σ (j + k) = w[k] := by rfl

theorem permittedSet_sync {Λ : Type v} (G : LabelledGraph.{u, v} Λ) :
    permittedSet .sync G = {Set.univ} := by rfl

theorem permittedSet_liberal {Λ : Type v} (G : LabelledGraph.{u, v} Λ) :
    permittedSet .liberal G = Set.univ := by rfl

theorem permittedSet_exclusive {Λ : Type v} (G : LabelledGraph.{u, v} Λ) :
    permittedSet .exclusive G = { S | ∃ v : G.V, S = {v} } := by rfl

theorem stdScheduler_fair_weak_iff {Λ : Type v} (sel : Selection) (G : LabelledGraph.{u, v} Λ)
    (σ : ℕ → Set G.V) :
    σ ∈ (stdScheduler.{u, v} sel .weak).fair G ↔
      (∀ i, σ i ∈ permittedSet sel G) ∧ IsSchedule G σ := by rfl

theorem stdScheduler_fair_strong_iff {Λ : Type v} (sel : Selection) (G : LabelledGraph.{u, v} Λ)
    (σ : ℕ → Set G.V) :
    σ ∈ (stdScheduler.{u, v} sel .strong).fair G ↔ IsStronglyFair G sel σ := by rfl

theorem isConsistentOn_iff {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (sched : Scheduler.{u, v} Λ) (C : Set (LabelledGraph.{u, v} Λ)) :
    IsConsistentOn M sched C ↔
      ∀ G ∈ C,
        (∀ σ ∈ sched.fair G, IsAcceptingRun M (inducedRun M G σ)) ∨
        (∀ σ ∈ sched.fair G, IsRejectingRun M (inducedRun M G σ)) := by rfl

theorem RestrictedAutomaton.accepts_iff {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (G : LabelledGraph.{u, v} Λ) :
    A.Accepts G ↔
      G ∈ C ∧ ∀ σ ∈ A.scheduler.fair G, IsAcceptingRun A.machine (inducedRun A.machine G σ) := by
  rfl

theorem RestrictedAutomaton.rejects_iff {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (G : LabelledGraph.{u, v} Λ) :
    A.Rejects G ↔
      G ∈ C ∧ ∀ σ ∈ A.scheduler.fair G, IsRejectingRun A.machine (inducedRun A.machine G σ) := by
  rfl

theorem RestrictedAutomaton.mem_language_iff {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (G : LabelledGraph.{u, v} Λ) :
    G ∈ A.language ↔ A.Accepts G := by rfl

theorem RestrictedAutomaton.inClass_iff {Λ : Type v} {C : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C) (cls : AutomatonClass) :
    A.InClass cls ↔
      MachineMatchesClass A.machine cls.det cls.acc ∧
      A.scheduler = stdScheduler cls.sel cls.fair := by rfl

theorem syncSchedule_apply {Λ : Type v} (G : LabelledGraph.{u, v} Λ) (i : ℕ) :
    syncSchedule G i = Set.univ := by rfl

theorem syncRun_eq_inducedRun {Λ : Type v} {Q : Type w} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u, v} Λ) :
    syncRun M G = inducedRun M G (syncSchedule G) := by rfl

end Papers.arxiv_2504_07339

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

public import Papers.arxiv_2504_07339.GraphFamilies
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Snowball Fight! Construction, Error Lemma, and `SF-init` Counterexample

This module formalizes the Snowball Fight! machine (`cstr:snowball`), the Case-1 counterexample
to the literal XOR `SF-init` rule (`main.tex:499`), and Lemma `lem:sf_error` (`main.tex:547-552`)
of Principato, Esparza, and Czerner (`arXiv:2504.07339`).

Both the literal `SF-init` rule (`snowballMachineRaw`, using XOR `(s = 1) ⊕ (N(∘,*,*,1) ≥ 2)` as
written at `main.tex:499`) and the sharp repair (`snowballMachine`, requiring
`(s = 1 ∧ N(∘,*,*,1) = 0) ∨ (s = 0 ∧ N(∘,*,*,1) ≥ 2)` matching the prose at `main.tex:503-504`)
are defined. We prove:

* `snowballMachineRaw_counterexample_sf_nerror`: on the 3-cycle `sfCycle3Counterexample` (`SFNCG`,
  not `SFNLG`), `snowballMachineRaw` produces no `⊥` state yet never accepts.
* `lem_sf_error`: for both `snowballMachine` and `snowballMachineRaw`, if a `⊥` state occurs in
  the synchronous run on `G`, then the run is rejecting (`main.tex:547-552`).
* `lem_sf_nerror`: for `snowballMachine`, if no `⊥` state occurs in the synchronous run on `G`,
  then `G` is an `SFNLG` and the run is accepting (`main.tex:578-583`).
* `snowballAut_spec`: `snowballAut` is a `Da$f` distributed automaton whose language is contained
  in `{G | IsSFNLG G}`.

## Main definitions

* `SFState`, `sfMachine`, `snowballMachineRaw`, `snowballMachine`: Snowball Fight! machines.
* `sfCycle3Counterexample`: 3-cycle witness refuting literal `SF-init` (`main.tex:499`).

## Main results

* `snowballMachineRaw_counterexample_sf_nerror`
* `lem_sf_error`
-/

public section

namespace Papers.arxiv_2504_07339

universe u

/-! ### Snowball Fight! State Space and Machines (`cstr:snowball`) -/

/-- State space `Q^L = Λ^L ∪ ({∘} × Λ^L) ∪ {✓, □, ⊥}` (`main.tex:477`). -/
inductive SFState : Type
  /-- Initial marked state `(∘, n, d, s)` before the fight starts. -/
  | marked (n : ZMod 3) (d : Dir) (s : Bool)
  /-- Active fight state `(n, d, s)`. -/
  | active (n : ZMod 3) (d : Dir) (s : Bool)
  /-- Unchecked box `□` propagating acceptance intent. -/
  | box
  /-- Accepting halting state `✓`. -/
  | check
  /-- Rejecting halting state `⊥`. -/
  | bot
  deriving DecidableEq, Repr

/-- Explicit equivalence witnessing finiteness of `SFState`. -/
def sfStateEquiv :
    ((ZMod 3 × Dir × Bool) ⊕ (ZMod 3 × Dir × Bool)) ⊕ Fin 3 ≃ SFState where
  toFun
    | .inl (.inl (n, d, s)) => .marked n d s
    | .inl (.inr (n, d, s)) => .active n d s
    | .inr ⟨0, _⟩ => .box
    | .inr ⟨1, _⟩ => .check
    | .inr ⟨2, _⟩ => .bot
  invFun
    | .marked n d s => .inl (.inl (n, d, s))
    | .active n d s => .inl (.inr (n, d, s))
    | .box => .inr 0
    | .check => .inr 1
    | .bot => .inr 2
  left_inv := by
    rintro ((⟨n, d, s⟩ | ⟨n, d, s⟩) | ⟨i, hi⟩)
    · rfl
    · rfl
    · match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
  right_inv := by
    rintro (⟨n, d, s⟩ | ⟨n, d, s⟩ | _ | _ | _) <;> rfl

instance : Fintype SFState := Fintype.ofEquiv _ sfStateEquiv

/-- Sum of capped counts of marked neighbours carrying mod-3 number `m`. -/
@[expose] def sfMarkedNumSum {β : ℕ} (N : SFState → Fin (β + 1)) (m : ZMod 3) : ℕ :=
  (N (.marked m .left false)).val + (N (.marked m .left true)).val +
  (N (.marked m .right false)).val + (N (.marked m .right true)).val

/-- Sum of capped counts of marked neighbours holding a snowball (`s = true`). -/
@[expose] def sfMarkedBallSum {β : ℕ} (N : SFState → Fin (β + 1)) : ℕ :=
  (N (.marked 0 .left true)).val + (N (.marked 0 .right true)).val +
  (N (.marked 1 .left true)).val + (N (.marked 1 .right true)).val +
  (N (.marked 2 .left true)).val + (N (.marked 2 .right true)).val

/-- Whether some neighbour is in an active state with mod-3 number `m`. -/
@[expose] def sfHasActiveNum {β : ℕ} (N : SFState → Fin (β + 1)) (m : ZMod 3) : Prop :=
  0 < (N (.active m .left false)).val ∨ 0 < (N (.active m .left true)).val ∨
  0 < (N (.active m .right false)).val ∨ 0 < (N (.active m .right true)).val

instance {β : ℕ} (N : SFState → Fin (β + 1)) (m : ZMod 3) :
    Decidable (sfHasActiveNum N m) := by
  unfold sfHasActiveNum; infer_instance

/-- Whether some neighbour is in an active state with mod-3 number `m` and no snowball. -/
@[expose] def sfHasActiveNumNoBall {β : ℕ} (N : SFState → Fin (β + 1)) (m : ZMod 3) : Prop :=
  0 < (N (.active m .left false)).val ∨ 0 < (N (.active m .right false)).val

instance {β : ℕ} (N : SFState → Fin (β + 1)) (m : ZMod 3) :
    Decidable (sfHasActiveNumNoBall N m) := by
  unfold sfHasActiveNumNoBall; infer_instance

/-- Transition function of `cstr:snowball` (`repaired = false`: literal XOR at `main.tex:499`;
`repaired = true`: sharp repair `(s = true ∧ N(∘,*,*,1) = 0) ∨ (s = false ∧ N(∘,*,*,1) ≥ 2)`
matching `main.tex:503-504`). -/
def sfDelta {β : ℕ} (repaired : Bool) (q : SFState) (N : SFState → Fin (β + 1)) : SFState :=
  match q with
  | .check => .check
  | .bot => .bot
  | .box =>
    if 0 < (N .bot).val then .bot
    else if 0 < (N .check).val ∨ (∀ r : SFState, (N r).val = 0) then .check
    else .box
  | .marked n d s =>
    if 0 < (N .bot).val then .bot
    else if 0 < sfMarkedNumSum N n ∨
        2 ≤ sfMarkedNumSum N 0 ∨ 2 ≤ sfMarkedNumSum N 1 ∨ 2 ≤ sfMarkedNumSum N 2 then .bot
    else if 0 < (N .check).val ∨ 0 < (N .box).val then .marked n d s
    else if repaired then
      if (s = true ∧ sfMarkedBallSum N = 0) ∨ (s = false ∧ 2 ≤ sfMarkedBallSum N) then
        .active n d s
      else .bot
    else
      if xor (s = true) (2 ≤ sfMarkedBallSum N) then .active n d s else .bot
  | .active n d s =>
    if 0 < (N .bot).val then .bot
    else if 0 < (N .box).val then
      if sfHasActiveNum N (n + 1) then .box else .check
    else if 0 < (N .check).val then .active n d s
    else if s = true then
      if n = 0 ∧ d = .left ∧ ¬ sfHasActiveNum N 2 then .box
      else if ¬ sfHasActiveNum N (n + d.toZMod3) then .bot
      else if sfHasActiveNumNoBall N (n + d.toZMod3) then .active n d false
      else .active n d true
    else
      if 0 < (N (.active (n + d.toZMod3) d.neg true)).val then .active n d.neg true
      else if 0 < (N (.active (n - d.toZMod3) d true)).val then .bot
      else .active n d false

/-- Parameterized Snowball Fight! `Da$f`-distributed machine (`cstr:snowball`). -/
def sfMachine (repaired : Bool) : DistributedMachine SFLabel SFState where
  beta := 2
  beta_pos := by omega
  finiteQ := inferInstance
  init l := .marked l.1 l.2.1 l.2.2
  delta := sfDelta repaired
  accept := {.check}
  reject := {.bot}
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    rintro s rfl h
    cases h

/-- Literal `cstr:snowball` machine (`main.tex:499` XOR in `SF-init`). -/
abbrev snowballMachineRaw : DistributedMachine SFLabel SFState := sfMachine false

/-- Repaired `cstr:snowball` machine (exact `SF-init` matching `main.tex:503-504`). -/
abbrev snowballMachine : DistributedMachine SFLabel SFState := sfMachine true

theorem sfMachine_matchesClass (repaired : Bool) :
    MachineMatchesClass (sfMachine repaired) .count .halt := by
  rw [machineMatchesClass_iff, machineMatchesDet_count_iff, machineMatchesAcc_halt_iff]
  refine ⟨by change 1 < 2; omega, ?_⟩
  rintro q (rfl | rfl) N <;> rfl

theorem sfMachine_beta (repaired : Bool) : (sfMachine repaired).beta = 2 := by rfl

theorem sfMachine_init (repaired : Bool) (l : SFLabel) :
    (sfMachine repaired).init l = .marked l.1 l.2.1 l.2.2 := by rfl

theorem sfMachine_mem_accept_iff (repaired : Bool) (q : SFState) :
    q ∈ (sfMachine repaired).accept ↔ q = .check := by rfl

theorem sfMachine_mem_reject_iff (repaired : Bool) (q : SFState) :
    q ∈ (sfMachine repaired).reject ↔ q = .bot := by rfl

theorem sfMachine_delta_check (repaired : Bool) (N) :
    (sfMachine repaired).delta .check N = .check := by rfl

theorem sfMachine_delta_bot (repaired : Bool) (N) :
    (sfMachine repaired).delta .bot N = .bot := by rfl

theorem sfMachine_delta_box (repaired : Bool) (N) :
    (sfMachine repaired).delta .box N =
      if 0 < (N .bot).val then .bot
      else if 0 < (N .check).val ∨ (∀ r : SFState, (N r).val = 0) then .check
      else .box := by rfl

theorem sfMachine_delta_marked (repaired : Bool) (n : ZMod 3) (d : Dir) (s : Bool) (N) :
    (sfMachine repaired).delta (.marked n d s) N =
      if 0 < (N .bot).val then .bot
      else if 0 < sfMarkedNumSum N n ∨
          2 ≤ sfMarkedNumSum N 0 ∨ 2 ≤ sfMarkedNumSum N 1 ∨ 2 ≤ sfMarkedNumSum N 2 then .bot
      else if 0 < (N .check).val ∨ 0 < (N .box).val then .marked n d s
      else if repaired then
        if (s = true ∧ sfMarkedBallSum N = 0) ∨ (s = false ∧ 2 ≤ sfMarkedBallSum N) then
          .active n d s
        else .bot
      else
        if xor (s = true) (2 ≤ sfMarkedBallSum N) then .active n d s else .bot := by rfl

theorem sfMachine_delta_active (repaired : Bool) (n : ZMod 3) (d : Dir) (s : Bool) (N) :
    (sfMachine repaired).delta (.active n d s) N =
      if 0 < (N .bot).val then .bot
      else if 0 < (N .box).val then
        if sfHasActiveNum N (n + 1) then .box else .check
      else if 0 < (N .check).val then .active n d s
      else if s = true then
        if n = 0 ∧ d = .left ∧ ¬ sfHasActiveNum N 2 then .box
        else if ¬ sfHasActiveNum N (n + d.toZMod3) then .bot
        else if sfHasActiveNumNoBall N (n + d.toZMod3) then .active n d false
        else .active n d true
      else
        if 0 < (N (.active (n + d.toZMod3) d.neg true)).val then .active n d.neg true
        else if 0 < (N (.active (n - d.toZMod3) d true)).val then .bot
        else .active n d false := by rfl

/-! ### Neighbourhood Sum Characterization Lemmas -/

theorem sfMarkedNumSum_pos_iff (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    (v : G.V) (m : ZMod 3) :
    0 < sfMarkedNumSum (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v) m ↔
      ∃ w : G.V, G.graph.Adj v w ∧ (G.label w).1 = m := by
  unfold sfMarkedNumSum
  constructor
  · intro h
    have hcases :
        0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .left false)).val ∨
        0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .left true)).val ∨
        0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .right false)).val ∨
        0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .right true)).val := by omega
    rcases hcases with h1 | h1 | h1 | h1 <;>
    · obtain ⟨w, hadj, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h1
      rw [syncRun_zero, sfMachine_init] at hw
      exact ⟨w, hadj, (SFState.marked.inj hw).1⟩
  · rintro ⟨w, hadj, hlab⟩
    have hw : syncRun (sfMachine repaired) G 0 w =
        .marked m (G.label w).2.1 (G.label w).2.2 := by
      rw [syncRun_zero, sfMachine_init, hlab]
    have hpos : 0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
        (.marked m (G.label w).2.1 (G.label w).2.2)).val :=
      (nbhdCount_pos_iff _ G _ v _).mpr ⟨w, hadj, hw⟩
    cases hd : (G.label w).2.1 <;> cases hs : (G.label w).2.2 <;>
      rw [hd, hs] at hpos <;> omega

theorem sfMarkedNumSum_ge_two_iff (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    (v : G.V) (m : ZMod 3) :
    2 ≤ sfMarkedNumSum (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v) m ↔
      ∃ w₁ w₂ : G.V, w₁ ≠ w₂ ∧ G.graph.Adj v w₁ ∧ G.graph.Adj v w₂ ∧
        (G.label w₁).1 = m ∧ (G.label w₂).1 = m := by
  unfold sfMarkedNumSum
  have hβ : 2 ≤ (sfMachine repaired).beta := le_refl 2
  constructor
  · intro h
    by_cases h1 :
        2 ≤ (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .left false)).val ∨
        2 ≤ (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .left true)).val ∨
        2 ≤ (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .right false)).val ∨
        2 ≤ (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m .right true)).val
    · rcases h1 with h2 | h2 | h2 | h2 <;>
      · obtain ⟨w₁, w₂, hne, ha₁, ha₂, hw₁, hw₂⟩ := (nbhdCount_ge_two_iff _ hβ G _ v _).mp h2
        rw [syncRun_zero, sfMachine_init] at hw₁ hw₂
        exact ⟨w₁, w₂, hne, ha₁, ha₂, (SFState.marked.inj hw₁).1, (SFState.marked.inj hw₂).1⟩
    · push Not at h1
      -- At least two distinct `(d, s)` buckets are positive.
      let c (d : Dir) (s : Bool) : ℕ :=
        (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m d s)).val
      have hex2 : ∃ p₁ p₂ : Dir × Bool, p₁ ≠ p₂ ∧ 0 < c p₁.1 p₁.2 ∧ 0 < c p₂.1 p₂.2 := by
        by_contra hnone
        push Not at hnone
        have hle1 : ∀ d s, c d s ≤ 1 := by
          intro d s; cases d <;> cases s <;> dsimp only [c] <;> omega
        by_cases hlf : 0 < c .left false
        · have hlt : c .left true = 0 :=
            Nat.eq_zero_of_le_zero (hnone (.left, false) (.left, true) (by decide) hlf)
          have hrf : c .right false = 0 :=
            Nat.eq_zero_of_le_zero (hnone (.left, false) (.right, false) (by decide) hlf)
          have hrt : c .right true = 0 :=
            Nat.eq_zero_of_le_zero (hnone (.left, false) (.right, true) (by decide) hlf)
          have := hle1 .left false; dsimp only [c] at this hlt hrf hrt; omega
        · by_cases hlt : 0 < c .left true
          · have hrf : c .right false = 0 :=
              Nat.eq_zero_of_le_zero (hnone (.left, true) (.right, false) (by decide) hlt)
            have hrt : c .right true = 0 :=
              Nat.eq_zero_of_le_zero (hnone (.left, true) (.right, true) (by decide) hlt)
            have := hle1 .left true; dsimp only [c] at this hlf hrf hrt; omega
          · by_cases hrf : 0 < c .right false
            · have hrt : c .right true = 0 :=
                Nat.eq_zero_of_le_zero (hnone (.right, false) (.right, true) (by decide) hrf)
              have := hle1 .right false; dsimp only [c] at this hlf hlt hrt; omega
            · have := hle1 .right true; dsimp only [c] at this hlf hlt hrf; omega
      rcases hex2 with ⟨⟨d₁, s₁⟩, ⟨d₂, s₂⟩, hne_p, hp₁, hp₂⟩
      obtain ⟨w₁, ha₁, hw₁⟩ := (nbhdCount_pos_iff _ G _ v _).mp hp₁
      obtain ⟨w₂, ha₂, hw₂⟩ := (nbhdCount_pos_iff _ G _ v _).mp hp₂
      have hne_w : w₁ ≠ w₂ := by
        rintro rfl
        rw [hw₁] at hw₂
        obtain ⟨_, hd, hs⟩ := SFState.marked.inj hw₂
        exact hne_p (Prod.ext hd hs)
      rw [syncRun_zero, sfMachine_init] at hw₁ hw₂
      exact ⟨w₁, w₂, hne_w, ha₁, ha₂, (SFState.marked.inj hw₁).1, (SFState.marked.inj hw₂).1⟩
  · rintro ⟨w₁, w₂, hne, ha₁, ha₂, hm₁, hm₂⟩
    have hw₁ : syncRun (sfMachine repaired) G 0 w₁ =
        .marked m (G.label w₁).2.1 (G.label w₁).2.2 := by
      rw [syncRun_zero, sfMachine_init, hm₁]
    have hw₂ : syncRun (sfMachine repaired) G 0 w₂ =
        .marked m (G.label w₂).2.1 (G.label w₂).2.2 := by
      rw [syncRun_zero, sfMachine_init, hm₂]
    by_cases hp : ((G.label w₁).2.1, (G.label w₁).2.2) = ((G.label w₂).2.1, (G.label w₂).2.2)
    · have h2 : 2 ≤ (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m (G.label w₁).2.1 (G.label w₁).2.2)).val := by
        refine (nbhdCount_ge_two_iff _ hβ G _ v _).mpr ⟨w₁, w₂, hne, ha₁, ha₂, hw₁, ?_⟩
        rw [hw₂, ← (Prod.ext_iff.mp hp).1, ← (Prod.ext_iff.mp hp).2]
      cases hd : (G.label w₁).2.1 <;> cases hs : (G.label w₁).2.2 <;>
        rw [hd, hs] at h2 <;> omega
    · have hpos₁ : 0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m (G.label w₁).2.1 (G.label w₁).2.2)).val :=
        (nbhdCount_pos_iff _ G _ v _).mpr ⟨w₁, ha₁, hw₁⟩
      have hpos₂ : 0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m (G.label w₂).2.1 (G.label w₂).2.2)).val :=
        (nbhdCount_pos_iff _ G _ v _).mpr ⟨w₂, ha₂, hw₂⟩
      cases hd₁ : (G.label w₁).2.1 <;> cases hs₁ : (G.label w₁).2.2 <;>
      cases hd₂ : (G.label w₂).2.1 <;> cases hs₂ : (G.label w₂).2.2 <;>
      rw [hd₁, hs₁] at hpos₁ hp <;> rw [hd₂, hs₂] at hpos₂ hp <;>
      first | exact (hp rfl).elim | omega

theorem sfMarkedBallSum_eq_zero_iff (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    (v : G.V) :
    sfMarkedBallSum (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v) = 0 ↔
      ∀ w : G.V, G.graph.Adj v w → (G.label w).2.2 = false := by
  unfold sfMarkedBallSum
  constructor
  · intro h w hadj
    by_cases hs : (G.label w).2.2 = true
    · exfalso
      have hpos : 0 < (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked (G.label w).1 (G.label w).2.1 true)).val :=
        (nbhdCount_pos_iff _ G _ v _).mpr
          ⟨w, hadj, by rw [syncRun_zero, sfMachine_init, hs]⟩
      have hm : (G.label w).1 = 0 ∨ (G.label w).1 = 1 ∨ (G.label w).1 = 2 := by
        generalize (G.label w).1 = x; revert x; decide
      rcases hm with hm | hm | hm <;> cases hd : (G.label w).2.1 <;>
        rw [hm, hd] at hpos <;> omega
    · exact Bool.eq_false_iff.mpr hs
  · intro h
    have hz : ∀ (m : ZMod 3) (d : Dir),
        (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
          (.marked m d true)).val = 0 := by
      intro m d
      rw [nbhdCount_eq_zero_iff]
      intro w hadj hw
      rw [syncRun_zero, sfMachine_init] at hw
      have := (SFState.marked.inj hw).2.2
      rw [h w hadj] at this
      cases this
    simp only [hz]

theorem sfMarkedBallSum_ge_two_iff (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    (v : G.V) :
    2 ≤ sfMarkedBallSum (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v) ↔
      ∃ w₁ w₂ : G.V, w₁ ≠ w₂ ∧ G.graph.Adj v w₁ ∧ G.graph.Adj v w₂ ∧
        (G.label w₁).2.2 = true ∧ (G.label w₂).2.2 = true := by
  unfold sfMarkedBallSum
  have hβ : 2 ≤ (sfMachine repaired).beta := le_refl 2
  let c (m : ZMod 3) (d : Dir) : ℕ :=
    (nbhdCount (sfMachine repaired) G (syncRun (sfMachine repaired) G 0) v
      (.marked m d true)).val
  constructor
  · intro h
    by_cases htwo : ∃ p : ZMod 3 × Dir, 2 ≤ c p.1 p.2
    · rcases htwo with ⟨⟨m, d⟩, h2⟩
      obtain ⟨w₁, w₂, hne, ha₁, ha₂, hw₁, hw₂⟩ := (nbhdCount_ge_two_iff _ hβ G _ v _).mp h2
      rw [syncRun_zero, sfMachine_init] at hw₁ hw₂
      exact ⟨w₁, w₂, hne, ha₁, ha₂, (SFState.marked.inj hw₁).2.2, (SFState.marked.inj hw₂).2.2⟩
    · push Not at htwo
      have hle1 : ∀ m d, c m d ≤ 1 := fun m d ↦ by
        have := htwo (m, d); dsimp only [] at this; omega
      have hex2 : ∃ p₁ p₂ : ZMod 3 × Dir, p₁ ≠ p₂ ∧ 0 < c p₁.1 p₁.2 ∧ 0 < c p₂.1 p₂.2 := by
        by_contra hnone
        push Not at hnone
        have hsum : ∑ p : ZMod 3 × Dir, c p.1 p.2 ≤ 1 := by
          by_cases hex : ∃ p₀ : ZMod 3 × Dir, 0 < c p₀.1 p₀.2
          · rcases hex with ⟨p₀, hp₀⟩
            have hrest : ∀ p : ZMod 3 × Dir, p ≠ p₀ → c p.1 p.2 = 0 := fun p hne ↦
              Nat.eq_zero_of_le_zero (hnone p₀ p hne.symm hp₀)
            rw [Finset.sum_eq_single p₀ (fun p _ hne ↦ hrest p hne)
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            exact hle1 p₀.1 p₀.2
          · push Not at hex
            have hz : ∀ p : ZMod 3 × Dir, c p.1 p.2 = 0 := fun p ↦ Nat.eq_zero_of_le_zero (hex p)
            simp [hz]
        have heq : ∑ p : ZMod 3 × Dir, c p.1 p.2 =
            c 0 .left + c 0 .right + c 1 .left + c 1 .right + c 2 .left + c 2 .right := by
          rw [Fintype.sum_prod_type]
          have hz3 : ∀ f : ZMod 3 → ℕ, ∑ m : ZMod 3, f m = f 0 + f 1 + f 2 := fun f ↦
            Fin.sum_univ_three f
          rw [hz3]
          have hdir : ∀ f : Dir → ℕ, ∑ d : Dir, f d = f .left + f .right := fun _ ↦ rfl
          simp only [hdir]
          omega
        rw [heq] at hsum
        dsimp only [c] at hsum
        omega
      rcases hex2 with ⟨⟨m₁, d₁⟩, ⟨m₂, d₂⟩, hne_p, hp₁, hp₂⟩
      obtain ⟨w₁, ha₁, hw₁⟩ := (nbhdCount_pos_iff _ G _ v _).mp hp₁
      obtain ⟨w₂, ha₂, hw₂⟩ := (nbhdCount_pos_iff _ G _ v _).mp hp₂
      have hne_w : w₁ ≠ w₂ := by
        rintro rfl
        rw [hw₁] at hw₂
        obtain ⟨hm, hd, _⟩ := SFState.marked.inj hw₂
        exact hne_p (Prod.ext hm hd)
      rw [syncRun_zero, sfMachine_init] at hw₁ hw₂
      exact ⟨w₁, w₂, hne_w, ha₁, ha₂, (SFState.marked.inj hw₁).2.2, (SFState.marked.inj hw₂).2.2⟩
  · rintro ⟨w₁, w₂, hne, ha₁, ha₂, hs₁, hs₂⟩
    have hw₁ : syncRun (sfMachine repaired) G 0 w₁ =
        .marked (G.label w₁).1 (G.label w₁).2.1 true := by
      rw [syncRun_zero, sfMachine_init, hs₁]
    have hw₂ : syncRun (sfMachine repaired) G 0 w₂ =
        .marked (G.label w₂).1 (G.label w₂).2.1 true := by
      rw [syncRun_zero, sfMachine_init, hs₂]
    have hsum_eq :
        c 0 .left + c 0 .right + c 1 .left + c 1 .right + c 2 .left + c 2 .right =
        ∑ p : ZMod 3 × Dir, c p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      have hz3 : ∀ f : ZMod 3 → ℕ, ∑ m : ZMod 3, f m = f 0 + f 1 + f 2 := fun f ↦
        Fin.sum_univ_three f
      rw [hz3]
      have hdir : ∀ f : Dir → ℕ, ∑ d : Dir, f d = f .left + f .right := fun _ ↦ rfl
      simp only [hdir]
      omega
    change 2 ≤ c 0 .left + c 0 .right + c 1 .left + c 1 .right + c 2 .left + c 2 .right
    rw [hsum_eq]
    by_cases hp : ((G.label w₁).1, (G.label w₁).2.1) = ((G.label w₂).1, (G.label w₂).2.1)
    · have h2 : 2 ≤ c (G.label w₁).1 (G.label w₁).2.1 := by
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
        refine (nbhdCount_ge_two_iff _ hβ G _ v _).mpr ⟨w₁, w₂, hne, ha₁, ha₂, hw₁, ?_⟩
        rw [hw₂, ← hp1, ← hp2]
      exact le_trans h2 (Finset.single_le_sum (f := fun p : ZMod 3 × Dir ↦ c p.1 p.2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ((G.label w₁).1, (G.label w₁).2.1)))
    · let p₁ : ZMod 3 × Dir := ((G.label w₁).1, (G.label w₁).2.1)
      let p₂ : ZMod 3 × Dir := ((G.label w₂).1, (G.label w₂).2.1)
      have hpos₁ : 1 ≤ c p₁.1 p₁.2 :=
        (nbhdCount_pos_iff _ G _ v _).mpr ⟨w₁, ha₁, hw₁⟩
      have hpos₂ : 1 ≤ c p₂.1 p₂.2 :=
        (nbhdCount_pos_iff _ G _ v _).mpr ⟨w₂, ha₂, hw₂⟩
      have hsub : ({p₁, p₂} : Finset (ZMod 3 × Dir)) ⊆ Finset.univ := Finset.subset_univ _
      have hle : c p₁.1 p₁.2 + c p₂.1 p₂.2 ≤ ∑ p : ZMod 3 × Dir, c p.1 p.2 := by
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun p : ZMod 3 × Dir ↦ c p.1 p.2) (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hp] at this
      omega

theorem sfHasActiveNum_iff (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    (C : G.V → SFState) (v : G.V) (m : ZMod 3) :
    sfHasActiveNum (nbhdCount (sfMachine repaired) G C v) m ↔
      ∃ w : G.V, G.graph.Adj v w ∧ ∃ d s, C w = .active m d s := by
  unfold sfHasActiveNum
  constructor
  · rintro (h | h | h | h) <;>
    · obtain ⟨w, hadj, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
      exact ⟨w, hadj, _, _, hw⟩
  · rintro ⟨w, hadj, d, s, hw⟩
    have hpos : 0 < (nbhdCount (sfMachine repaired) G C v (.active m d s)).val :=
      (nbhdCount_pos_iff _ G _ v _).mpr ⟨w, hadj, hw⟩
    cases d <;> cases s
    · exact Or.inl hpos
    · exact Or.inr (Or.inl hpos)
    · exact Or.inr (Or.inr (Or.inl hpos))
    · exact Or.inr (Or.inr (Or.inr hpos))

theorem sfHasActiveNumNoBall_iff (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    (C : G.V → SFState) (v : G.V) (m : ZMod 3) :
    sfHasActiveNumNoBall (nbhdCount (sfMachine repaired) G C v) m ↔
      ∃ w : G.V, G.graph.Adj v w ∧ ∃ d, C w = .active m d false := by
  unfold sfHasActiveNumNoBall
  constructor
  · rintro (h | h) <;>
    · obtain ⟨w, hadj, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
      exact ⟨w, hadj, _, hw⟩
  · rintro ⟨w, hadj, d, hw⟩
    have hpos : 0 < (nbhdCount (sfMachine repaired) G C v (.active m d false)).val :=
      (nbhdCount_pos_iff _ G _ v _).mpr ⟨w, hadj, hw⟩
    cases d
    · exact Or.inl hpos
    · exact Or.inr hpos

/-! ### Case-1 Counterexample to Literal `SF-init` (`main.tex:499`, `lem:sf_nerror`) -/

/-- The 3-cycle `C₃` with labels `(0, +1, 1)`, `(1, -1, 1)`, `(2, +1, 0)`: an `SFNCG` (not an
`SFNLG`) on which the literal XOR `SF-init` rule (`main.tex:499`) produces no `⊥` state yet never
accepts, refuting `lem:sf_nerror` (`main.tex:578-583`) under the un-repaired transition rule. -/
@[expose] def sfCycle3Counterexample : LabelledGraph.{0} SFLabel where
  V := Fin 3
  finiteV := inferInstance
  graph :=
    { Adj := fun a b ↦ a ≠ b
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  connected := ⟨fun a b ↦ by
    by_cases h : a = b
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h⟩
  label
    | 0 => (0, .right, true)
    | 1 => (1, .left, true)
    | 2 => (2, .right, false)

/-- Standing-hypothesis witness: `sfCycle3Counterexample` is an `SFNCG` with `3 ≥ 2` nodes and is
not an `SFNLG`. -/
theorem sfCycle3Counterexample_isSFNCG_not_isSFNLG :
    IsSFNCG sfCycle3Counterexample ∧ ¬ IsSFNLG sfCycle3Counterexample ∧
    2 ≤ Nat.card sfCycle3Counterexample.V := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isSFNCG_iff, isNCG_iff]
    refine ⟨1, le_refl 1, Equiv.refl (Fin 3), ?_, ?_⟩
    · intro i j
      change i ≠ j ↔ (i.val + 1) % 3 = j.val ∨ (j.val + 1) % 3 = i.val
      fin_cases i <;> fin_cases j <;> decide
    · intro i
      fin_cases i <;> rfl
  · rw [isSFNLG_iff, isNLG_iff]
    rintro ⟨m, hm, e, hadj, _⟩
    have hm3 : m = 3 := by
      have hc : Nat.card (Fin m) = Nat.card (Fin 3) := Nat.card_congr e
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hc
    subst hm3
    have h02 : sfCycle3Counterexample.graph.Adj (e 0) (e 2) := fun heq ↦
      absurd (e.injective heq) (by decide)
    have hbad := (hadj 0 2).mp h02
    omega
  · simp [sfCycle3Counterexample]

/-- Refutation of `lem:sf_nerror` (`main.tex:578-583`) for the literal XOR `SF-init` rule
(`main.tex:499`, `snowballMachineRaw`): on `sfCycle3Counterexample`, no `⊥` state ever occurs, yet
`sfCycle3Counterexample` is not an `SFNLG` and the run is neither accepting nor rejecting. -/
theorem snowballMachineRaw_counterexample_sf_nerror :
    (∀ i v, syncRun snowballMachineRaw sfCycle3Counterexample i v ≠ .bot) ∧
    ¬ IsSFNLG sfCycle3Counterexample ∧
    ¬ IsAcceptingRun snowballMachineRaw (syncRun snowballMachineRaw sfCycle3Counterexample) := by
  let v0 : sfCycle3Counterexample.V := (⟨0, by decide⟩ : Fin 3)
  let v1 : sfCycle3Counterexample.V := (⟨1, by decide⟩ : Fin 3)
  let v2 : sfCycle3Counterexample.V := (⟨2, by decide⟩ : Fin 3)
  have hne01 : v0 ≠ v1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have hne20 : v2 ≠ v0 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have hne21 : v2 ≠ v1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have hv_cases : ∀ x : sfCycle3Counterexample.V, x = v0 ∨ x = v1 ∨ x = v2 := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  have hstep1 : ∀ v : sfCycle3Counterexample.V,
      syncRun snowballMachineRaw sfCycle3Counterexample 1 v =
      .active (sfCycle3Counterexample.label v).1 (sfCycle3Counterexample.label v).2.1
        (sfCycle3Counterexample.label v).2.2 := by
    intro v
    rw [syncRun_succ, syncRun_zero, sfMachine_init, sfMachine_delta_marked]
    have hnb_bot : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
        (syncRun snowballMachineRaw sfCycle3Counterexample 0) v .bot).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    have hnb_chk : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
        (syncRun snowballMachineRaw sfCycle3Counterexample 0) v .check).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    have hnb_box : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
        (syncRun snowballMachineRaw sfCycle3Counterexample 0) v .box).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    have hno_eq : ¬ 0 < sfMarkedNumSum (nbhdCount snowballMachineRaw sfCycle3Counterexample
        (syncRun snowballMachineRaw sfCycle3Counterexample 0) v)
          (sfCycle3Counterexample.label v).1 := by
      rw [sfMarkedNumSum_pos_iff]
      rintro ⟨w, hadj, heq⟩
      rcases hv_cases v with rfl | rfl | rfl <;> rcases hv_cases w with rfl | rfl | rfl
      · exact hadj rfl
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
      · exact hadj rfl
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
      · exact hadj rfl
    have hno_dup : ∀ m : ZMod 3, ¬ 2 ≤ sfMarkedNumSum (nbhdCount snowballMachineRaw
        sfCycle3Counterexample (syncRun snowballMachineRaw sfCycle3Counterexample 0) v) m := by
      intro m
      rw [sfMarkedNumSum_ge_two_iff]
      rintro ⟨w₁, w₂, hne, _, _, hm₁, hm₂⟩
      have hlab : (sfCycle3Counterexample.label w₁).1 = (sfCycle3Counterexample.label w₂).1 :=
        hm₁.trans hm₂.symm
      rcases hv_cases w₁ with rfl | rfl | rfl <;> rcases hv_cases w₂ with rfl | rfl | rfl
      · exact hne rfl
      · exact absurd hlab (by decide)
      · exact absurd hlab (by decide)
      · exact absurd hlab (by decide)
      · exact hne rfl
      · exact absurd hlab (by decide)
      · exact absurd hlab (by decide)
      · exact absurd hlab (by decide)
      · exact hne rfl
    have hxor : xor (decide ((sfCycle3Counterexample.label v).2.2 = true))
        (decide (2 ≤ sfMarkedBallSum (nbhdCount snowballMachineRaw sfCycle3Counterexample
          (syncRun snowballMachineRaw sfCycle3Counterexample 0) v))) = true := by
      have hge_iff := sfMarkedBallSum_ge_two_iff false sfCycle3Counterexample v
      rcases hv_cases v with rfl | rfl | rfl
      · have hnot2 : ¬ 2 ≤ sfMarkedBallSum (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample 0) v0) := by
          intro hge
          obtain ⟨w₁, w₂, hne, ha₁, ha₂, hs₁, hs₂⟩ := hge_iff.mp hge
          rcases hv_cases w₁ with rfl | rfl | rfl <;> rcases hv_cases w₂ with rfl | rfl | rfl
          · exact hne rfl
          · exact ha₁ rfl
          · exact ha₁ rfl
          · exact ha₂ rfl
          · exact hne rfl
          · exact absurd hs₂ (by decide)
          · exact ha₂ rfl
          · exact absurd hs₁ (by decide)
          · exact hne rfl
        have hst : (sfCycle3Counterexample.label v0).2.2 = true := rfl
        simp [hst, hnot2]
      · have hnot2 : ¬ 2 ≤ sfMarkedBallSum (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample 0) v1) := by
          intro hge
          obtain ⟨w₁, w₂, hne, ha₁, ha₂, hs₁, hs₂⟩ := hge_iff.mp hge
          rcases hv_cases w₁ with rfl | rfl | rfl <;> rcases hv_cases w₂ with rfl | rfl | rfl
          · exact hne rfl
          · exact ha₂ rfl
          · exact absurd hs₂ (by decide)
          · exact ha₁ rfl
          · exact hne rfl
          · exact ha₁ rfl
          · exact absurd hs₁ (by decide)
          · exact ha₂ rfl
          · exact hne rfl
        have hst : (sfCycle3Counterexample.label v1).2.2 = true := rfl
        simp [hst, hnot2]
      · have h2 : 2 ≤ sfMarkedBallSum (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample 0) v2) :=
          hge_iff.mpr ⟨v0, v1, hne01, hne20, hne21, rfl, rfl⟩
        have hsf : ¬ (sfCycle3Counterexample.label v2).2.2 = true := by decide
        simp [hsf, h2]
    simp only [hnb_bot, hno_eq, hno_dup, hnb_chk, hnb_box, or_self, Bool.false_eq_true, ↓reduceIte,
      hxor]
  have hfixed : ∀ i ≥ 1, ∀ v : sfCycle3Counterexample.V,
      syncRun snowballMachineRaw sfCycle3Counterexample i v =
      .active (sfCycle3Counterexample.label v).1 (sfCycle3Counterexample.label v).2.1
        (sfCycle3Counterexample.label v).2.2 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hstep1
    | succ k _ ih =>
      intro v
      rw [syncRun_succ, ih v, sfMachine_delta_active]
      have hnb_bot : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
          (syncRun snowballMachineRaw sfCycle3Counterexample k) v .bot).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ v _).mp h
        rw [ih w] at hw; cases hw
      have hnb_box : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
          (syncRun snowballMachineRaw sfCycle3Counterexample k) v .box).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ v _).mp h
        rw [ih w] at hw; cases hw
      have hnb_chk : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
          (syncRun snowballMachineRaw sfCycle3Counterexample k) v .check).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ v _).mp h
        rw [ih w] at hw; cases hw
      simp only [hnb_bot, hnb_box, hnb_chk, ↓reduceIte]
      rcases hv_cases v with rfl | rfl | rfl
      · -- v = v0: `(0, right, true)`; target `v1` holds a ball → silent.
        have hs : (sfCycle3Counterexample.label v0).2.2 = true := rfl
        have hnot_e1 : ¬ ((sfCycle3Counterexample.label v0).1 = 0 ∧
            (sfCycle3Counterexample.label v0).2.1 = .left ∧
            ¬ sfHasActiveNum (nbhdCount snowballMachineRaw sfCycle3Counterexample
              (syncRun snowballMachineRaw sfCycle3Counterexample k) v0) 2) := by
          rintro ⟨_, h, _⟩; cases h
        have hhas1 : sfHasActiveNum (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample k) v0)
              ((sfCycle3Counterexample.label v0).1 +
                (sfCycle3Counterexample.label v0).2.1.toZMod3) := by
          rw [sfHasActiveNum_iff]
          exact ⟨v1, hne01, .left, true, ih v1⟩
        have hno0 : ¬ sfHasActiveNumNoBall (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample k) v0)
              ((sfCycle3Counterexample.label v0).1 +
                (sfCycle3Counterexample.label v0).2.1.toZMod3) := by
          rw [sfHasActiveNumNoBall_iff]
          rintro ⟨w, hadj, d, hw⟩
          rw [ih w] at hw
          rcases hv_cases w with rfl | rfl | rfl
          · exact hadj rfl
          · cases (SFState.active.inj hw).2.2
          · exact absurd (SFState.active.inj hw).1 (by decide)
        simp only [hs, hnot_e1, hhas1, hno0, not_true_eq_false, ↓reduceIte]
      · -- v = v1: `(1, left, true)`; target `v0` holds a ball → silent.
        have hs : (sfCycle3Counterexample.label v1).2.2 = true := rfl
        have hnot_e1 : ¬ ((sfCycle3Counterexample.label v1).1 = 0 ∧
            (sfCycle3Counterexample.label v1).2.1 = .left ∧
            ¬ sfHasActiveNum (nbhdCount snowballMachineRaw sfCycle3Counterexample
              (syncRun snowballMachineRaw sfCycle3Counterexample k) v1) 2) := by
          rintro ⟨h, _, _⟩; exact absurd h (by decide)
        have hhas0 : sfHasActiveNum (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample k) v1)
              ((sfCycle3Counterexample.label v1).1 +
                (sfCycle3Counterexample.label v1).2.1.toZMod3) := by
          rw [sfHasActiveNum_iff]
          refine ⟨v0, hne01.symm, .right, true, ?_⟩
          rw [ih v0]
          congr 1
          decide
        have hno0 : ¬ sfHasActiveNumNoBall (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample k) v1)
              ((sfCycle3Counterexample.label v1).1 +
                (sfCycle3Counterexample.label v1).2.1.toZMod3) := by
          rw [sfHasActiveNumNoBall_iff]
          rintro ⟨w, hadj, d, hw⟩
          rw [ih w] at hw
          rcases hv_cases w with rfl | rfl | rfl
          · cases (SFState.active.inj hw).2.2
          · exact hadj rfl
          · exact absurd (SFState.active.inj hw).1 (by decide)
        simp only [hs, hnot_e1, hhas0, hno0, not_true_eq_false, ↓reduceIte]
      · -- v = v2: `(2, right, false)`; neither v0 nor v1 faces v2 → silent.
        have hs : (sfCycle3Counterexample.label v2).2.2 = false := rfl
        have hnc : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample k) v2
              (.active ((sfCycle3Counterexample.label v2).1 +
                  (sfCycle3Counterexample.label v2).2.1.toZMod3)
                (sfCycle3Counterexample.label v2).2.1.neg true)).val := by
          intro h
          obtain ⟨w, hadj, hw⟩ := (nbhdCount_pos_iff _ _ _ v2 _).mp h
          rw [ih w] at hw
          rcases hv_cases w with rfl | rfl | rfl
          · cases (SFState.active.inj hw).2.1
          · exact absurd (SFState.active.inj hw).1 (by decide)
          · exact hadj rfl
        have hnh : ¬ 0 < (nbhdCount snowballMachineRaw sfCycle3Counterexample
            (syncRun snowballMachineRaw sfCycle3Counterexample k) v2
              (.active ((sfCycle3Counterexample.label v2).1 -
                  (sfCycle3Counterexample.label v2).2.1.toZMod3)
                (sfCycle3Counterexample.label v2).2.1 true)).val := by
          intro h
          obtain ⟨w, hadj, hw⟩ := (nbhdCount_pos_iff _ _ _ v2 _).mp h
          rw [ih w] at hw
          rcases hv_cases w with rfl | rfl | rfl
          · exact absurd (SFState.active.inj hw).1 (by decide)
          · cases (SFState.active.inj hw).2.1
          · exact hadj rfl
        simp only [hs, Bool.false_eq_true, hnc, hnh, ↓reduceIte]
  refine ⟨?_, sfCycle3Counterexample_isSFNCG_not_isSFNLG.2.1, ?_⟩
  · intro i v
    cases i with
    | zero => rw [syncRun_zero, sfMachine_init]; simp
    | succ k => rw [hfixed (k + 1) (by omega) v]; simp
  · intro hacc
    rcases (isAcceptingRun_iff _ _).mp hacc with ⟨I, hI⟩
    have h1 := hI (max I 1) (le_max_left _ _) v0
    rw [hfixed (max I 1) (le_max_right _ _) v0] at h1
    cases h1

/-! ### Basic Run Invariants for `sfMachine` -/

theorem sfMachine_not_marked (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    {t : ℕ} (ht : 1 ≤ t) (v : G.V) (n : ZMod 3) (d : Dir) (s : Bool) :
    syncRun (sfMachine repaired) G t v ≠ .marked n d s := by
  induction t, ht using Nat.le_induction generalizing n d s with
  | base =>
    rw [syncRun_succ, syncRun_zero, sfMachine_init, sfMachine_delta_marked]
    have hnb_chk : ¬ 0 < (nbhdCount (sfMachine repaired) G
        (syncRun (sfMachine repaired) G 0) v .check).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    have hnb_box : ¬ 0 < (nbhdCount (sfMachine repaired) G
        (syncRun (sfMachine repaired) G 0) v .box).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    simp only [hnb_chk, hnb_box, or_self, ↓reduceIte]
    split_ifs <;> simp
  | succ k hk ih =>
    rw [syncRun_succ]
    cases hprev : syncRun (sfMachine repaired) G k v with
    | marked n' d' s' => exact (ih n' d' s' hprev).elim
    | active n' d' s' => rw [sfMachine_delta_active]; split_ifs <;> simp
    | box => rw [sfMachine_delta_box]; split_ifs <;> simp
    | check => rw [sfMachine_delta_check]; simp
    | bot => rw [sfMachine_delta_bot]; simp

theorem sfMachine_active_label (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    {t : ℕ} {v : G.V} {n : ZMod 3} {d : Dir} {s : Bool}
    (h : syncRun (sfMachine repaired) G t v = .active n d s) :
    n = (G.label v).1 := by
  induction t generalizing n d s with
  | zero => rw [syncRun_zero, sfMachine_init] at h; cases h
  | succ k ih =>
    rw [syncRun_succ] at h
    cases hk : syncRun (sfMachine repaired) G k v with
    | marked n' d' s' =>
      rw [hk] at h
      cases k with
      | zero =>
        rw [syncRun_zero, sfMachine_init] at hk
        obtain ⟨rfl, _, _⟩ := SFState.marked.inj hk
        rw [sfMachine_delta_marked] at h
        split_ifs at h <;> exact (SFState.active.inj h).1.symm
      | succ k' => exact (sfMachine_not_marked repaired G (by omega) v n' d' s' hk).elim
    | active n' d' s' =>
      rw [hk, sfMachine_delta_active] at h
      have hn' := ih hk
      split_ifs at h <;> exact (SFState.active.inj h).1.symm.trans hn'
    | box => rw [hk, sfMachine_delta_box] at h; split_ifs at h
    | check => rw [hk, sfMachine_delta_check] at h; cases h
    | bot => rw [hk, sfMachine_delta_bot] at h; cases h

theorem sfMachine_bot_stay (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    {t : ℕ} {v : G.V} (h : syncRun (sfMachine repaired) G t v = .bot) :
    ∀ j ≥ t, syncRun (sfMachine repaired) G j v = .bot := by
  intro j hjt
  induction j, hjt using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [syncRun_succ, ih, sfMachine_delta_bot]

theorem sfMachine_check_stay (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    {t : ℕ} {v : G.V} (h : syncRun (sfMachine repaired) G t v = .check) :
    ∀ j ≥ t, syncRun (sfMachine repaired) G j v = .check := by
  intro j hjt
  induction j, hjt using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [syncRun_succ, ih, sfMachine_delta_check]

theorem sfMachine_bot_step (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    {t : ℕ} {u w : G.V} (hadj : G.graph.Adj u w)
    (hbot : syncRun (sfMachine repaired) G t w = .bot)
    (hnc : syncRun (sfMachine repaired) G t u ≠ .check) :
    syncRun (sfMachine repaired) G (t + 1) u = .bot := by
  have hpos : 0 < (nbhdCount (sfMachine repaired) G
      (syncRun (sfMachine repaired) G t) u SFState.bot).val :=
    (nbhdCount_pos_iff _ G _ u SFState.bot).mpr ⟨w, hadj, hbot⟩
  rw [syncRun_succ]
  cases hu : syncRun (sfMachine repaired) G t u with
  | check => exact (hnc hu).elim
  | bot => rw [sfMachine_delta_bot]
  | box => rw [sfMachine_delta_box]; simp only [hpos, ↓reduceIte]
  | marked _ _ _ => rw [sfMachine_delta_marked]; simp only [hpos, ↓reduceIte]
  | active _ _ _ => rw [sfMachine_delta_active]; simp only [hpos, ↓reduceIte]

/-- If a vertex `v` is not `.bot` at step 1, it passed `SF-error` at step 0: no neighbour shares
its mod-3 label and no two distinct neighbours share the same mod-3 label. -/
theorem sfMachine_good_local (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    {v : G.V} (hv : syncRun (sfMachine repaired) G 1 v ≠ .bot) :
    (∀ w, G.graph.Adj v w → (G.label w).1 ≠ (G.label v).1) ∧
    (∀ w₁ w₂, G.graph.Adj v w₁ → G.graph.Adj v w₂ → (G.label w₁).1 = (G.label w₂).1 → w₁ = w₂) := by
  rw [syncRun_succ, syncRun_zero, sfMachine_init, sfMachine_delta_marked] at hv
  have hno_err : ¬ (0 < sfMarkedNumSum (nbhdCount (sfMachine repaired) G
      (syncRun (sfMachine repaired) G 0) v) (G.label v).1 ∨
      2 ≤ sfMarkedNumSum (nbhdCount (sfMachine repaired) G
        (syncRun (sfMachine repaired) G 0) v) 0 ∨
      2 ≤ sfMarkedNumSum (nbhdCount (sfMachine repaired) G
        (syncRun (sfMachine repaired) G 0) v) 1 ∨
      2 ≤ sfMarkedNumSum (nbhdCount (sfMachine repaired) G
        (syncRun (sfMachine repaired) G 0) v) 2) := by
    intro h
    by_cases hb : 0 < (nbhdCount (sfMachine repaired) G
        (syncRun (sfMachine repaired) G 0) v SFState.bot).val
    · simp only [hb, ↓reduceIte] at hv; exact hv rfl
    · simp only [hb, h, ↓reduceIte] at hv; exact hv rfl
  refine ⟨fun w hadj heq ↦ ?_, fun w₁ w₂ ha₁ ha₂ heq ↦ ?_⟩
  · apply hno_err
    left
    exact (sfMarkedNumSum_pos_iff repaired G v (G.label v).1).mpr ⟨w, hadj, heq⟩
  · by_contra hne
    apply hno_err
    have hge : 2 ≤ sfMarkedNumSum (nbhdCount (sfMachine repaired) G
        (syncRun (sfMachine repaired) G 0) v) (G.label w₁).1 :=
      (sfMarkedNumSum_ge_two_iff repaired G v (G.label w₁).1).mpr
        ⟨w₁, w₂, hne, ha₁, ha₂, rfl, heq.symm⟩
    have hm : (G.label w₁).1 = 0 ∨ (G.label w₁).1 = 1 ∨ (G.label w₁).1 = 2 := by
      generalize (G.label w₁).1 = x; revert x; decide
    rcases hm with hm | hm | hm <;> rw [hm] at hge
    · exact Or.inr (Or.inl hge)
    · exact Or.inr (Or.inr (Or.inl hge))
    · exact Or.inr (Or.inr (Or.inr hge))

/-! ### Lemma `lem:sf_error` (`main.tex:547-552`) -/

/-- Lemma `lem:sf_error` (`main.tex:547-552`): if a `⊥` state occurs anywhere in the synchronous
run of `sfMachine repaired` (both literal `snowballMachineRaw` and repaired `snowballMachine`) on
`G`, then the run is rejecting. -/
theorem lem_sf_error (repaired : Bool) (G : LabelledGraph.{u} SFLabel)
    (hbot : ∃ i v, syncRun (sfMachine repaired) G i v = .bot) :
    IsRejectingRun (sfMachine repaired) (syncRun (sfMachine repaired) G) := by
  classical
  -- First show that no `.check` state can ever occur in the run.
  have hno_check : ∀ t v, syncRun (sfMachine repaired) G t v ≠ .check := by
    by_contra hchk_ex
    push Not at hchk_ex
    have hex_t : ∃ t, ∃ v, syncRun (sfMachine repaired) G t v = .check := hchk_ex
    let t_c := @Nat.find (fun t ↦ ∃ v, syncRun (sfMachine repaired) G t v = .check)
      (Classical.decPred _) hex_t
    have htc_ex : ∃ v, syncRun (sfMachine repaired) G t_c v = .check :=
      @Nat.find_spec (fun t ↦ ∃ v, syncRun (sfMachine repaired) G t v = .check)
        (Classical.decPred _) hex_t
    have htc_min : ∀ t < t_c, ∀ v, syncRun (sfMachine repaired) G t v ≠ .check := by
      intro t ht v hv
      exact @Nat.find_min (fun t ↦ ∃ v, syncRun (sfMachine repaired) G t v = .check)
        (Classical.decPred _) hex_t t ht ⟨v, hv⟩
    rcases htc_ex with ⟨w_c, hwc⟩
    have htc_ge2 : 2 ≤ t_c := by
      by_contra hlt
      have h01 : t_c = 0 ∨ t_c = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, syncRun_zero, sfMachine_init] at hwc; cases hwc
      · rw [h1, syncRun_succ, syncRun_zero, sfMachine_init, sfMachine_delta_marked] at hwc
        split_ifs at hwc
    -- Handle single-vertex graphs separately.
    by_cases hsub : Subsingleton G.V
    · rcases hbot with ⟨i_b, v_b, hvb⟩
      have hvb_eq : v_b = w_c := Subsingleton.elim v_b w_c
      subst hvb_eq
      have h1 := sfMachine_bot_stay repaired G hvb (max i_b t_c) (le_max_left _ _)
      have h2 := sfMachine_check_stay repaired G hwc (max i_b t_c) (le_max_right _ _)
      rw [h1] at h2; cases h2
    · -- `|G.V| ≥ 2`, so every vertex has at least one neighbour by connectedness.
      have hhas_nb : ∀ x : G.V, ∃ y : G.V, G.graph.Adj x y := by
        intro x
        have hne_ex : ∃ y : G.V, y ≠ x := by
          by_contra hall; push Not at hall
          exact hsub ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
        rcases hne_ex with ⟨y, hyx⟩
        obtain ⟨p⟩ := G.connected x y
        cases p with
        | nil => exact (hyx rfl).elim
        | @cons _ z _ hxz _ => exact ⟨z, hxz⟩
      -- Any vertex reaching `.box` at time `t < t_c` sits on a `Good` path from an origin.
      have hbox_good : ∀ t < t_c, ∀ x : G.V, syncRun (sfMachine repaired) G t x = .box →
          syncRun (sfMachine repaired) G 1 x ≠ .bot := by
        intro t ht x hx hbot1
        have h1 : 1 ≤ t := by
          cases t with
          | zero => rw [syncRun_zero, sfMachine_init] at hx; cases hx
          | succ _ => omega
        have hb := sfMachine_bot_stay repaired G hbot1 t h1
        rw [hx] at hb; cases hb
      -- Any vertex reaching `.box` at `t < t_c` either is an origin (`λ = 0`, no `2`-neighbour)
      -- or has its unique `(λ - 1)`-neighbour already in `.box` at `t - 1`.
      have hbox_prev : ∀ t < t_c, ∀ x : G.V, syncRun (sfMachine repaired) G t x = .box →
          ((G.label x).1 = 0 ∧ ∀ u, G.graph.Adj x u → (G.label u).1 ≠ 2) ∨
          (∃ u : G.V, G.graph.Adj x u ∧ (G.label u).1 = (G.label x).1 - 1 ∧
            ∃ s < t, syncRun (sfMachine repaired) G s u = .box) := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht x hx
          cases t with
          | zero => rw [syncRun_zero, sfMachine_init] at hx; cases hx
          | succ k =>
            have hk_pos : 1 ≤ k := by
              cases k with
              | zero =>
                rw [syncRun_succ, syncRun_zero, sfMachine_init, sfMachine_delta_marked] at hx
                split_ifs at hx
              | succ _ => omega
            cases hk : syncRun (sfMachine repaired) G k x with
            | box =>
              rcases ih k (by omega) (by omega) x hk with horig | ⟨u, ha, hl, s, hs, hsu⟩
              · exact Or.inl horig
              · exact Or.inr ⟨u, ha, hl, s, by omega, hsu⟩
            | bot =>
              have := sfMachine_bot_stay repaired G hk (k + 1) (by omega)
              rw [hx] at this; cases this
            | check => exact (htc_min k (by omega) x hk).elim
            | marked n d s => exact (sfMachine_not_marked repaired G hk_pos x n d s hk).elim
            | active n d s =>
              have hn : n = (G.label x).1 := sfMachine_active_label repaired G hk
              subst hn
              have hgood := sfMachine_good_local repaired G (hbox_good (k + 1) ht x hx)
              rw [syncRun_succ, hk, sfMachine_delta_active] at hx
              have hnobot : ¬ 0 < (nbhdCount (sfMachine repaired) G
                  (syncRun (sfMachine repaired) G k) x SFState.bot).val := by
                intro h; simp only [h, ↓reduceIte] at hx; cases hx
              have hnochk : ¬ 0 < (nbhdCount (sfMachine repaired) G
                  (syncRun (sfMachine repaired) G k) x SFState.check).val := by
                intro h; obtain ⟨u, _, hu⟩ := (nbhdCount_pos_iff _ G _ x _).mp h
                exact htc_min k (by omega) u hu
              simp only [hnobot, ↓reduceIte] at hx
              by_cases hbox_nb : 0 < (nbhdCount (sfMachine repaired) G
                  (syncRun (sfMachine repaired) G k) x SFState.box).val
              · -- Came from `(E3)`: `sfHasActiveNum N (λ x + 1)` holds, so the `.box` neighbour
                -- cannot have label `λ x + 1`; hence it must have label `λ x - 1`.
                simp only [hbox_nb, ↓reduceIte] at hx
                have hact_next : sfHasActiveNum (nbhdCount (sfMachine repaired) G
                    (syncRun (sfMachine repaired) G k) x) ((G.label x).1 + 1) := by
                  split_ifs at hx with h
                  · exact h
                obtain ⟨u, hadj_u, hu_box⟩ := (nbhdCount_pos_iff _ G _ x _).mp hbox_nb
                obtain ⟨z, hadj_z, _, _, hz_act⟩ :=
                  (sfHasActiveNum_iff repaired G _ x _).mp hact_next
                have hz_lab : (G.label z).1 = (G.label x).1 + 1 :=
                  (sfMachine_active_label repaired G hz_act).symm
                have huz : u ≠ z := by rintro rfl; rw [hu_box] at hz_act; cases hz_act
                have hu_ne_next : (G.label u).1 ≠ (G.label x).1 + 1 := fun heq ↦
                  huz (hgood.2 u z hadj_u hadj_z (heq.trans hz_lab.symm))
                have hu_prev : (G.label u).1 = (G.label x).1 - 1 := by
                  rcases (zmod3_ne_iff_add_or_sub (G.label x).1 (G.label u).1).mp
                    (hgood.1 u hadj_u).symm with h | h
                  · exact (hu_ne_next h).elim
                  · exact h
                exact Or.inr ⟨u, hadj_u, hu_prev, k, by omega, hu_box⟩
              · -- Came from `(E1)`: `λ x = 0`, `¬ sfHasActiveNum N 2`, all neighbours `.active`.
                simp only [hbox_nb, hnochk, ↓reduceIte] at hx
                have h0 : (G.label x).1 = 0 ∧ ¬ sfHasActiveNum (nbhdCount (sfMachine repaired) G
                    (syncRun (sfMachine repaired) G k) x) 2 := by
                  split_ifs at hx with h1 h2
                  exact ⟨h2.1, h2.2.2⟩
                left
                refine ⟨h0.1, fun u hadj_u hlu2 ↦ h0.2 ?_⟩
                rw [sfHasActiveNum_iff]
                cases hu : syncRun (sfMachine repaired) G k u with
                | active n' d' s' =>
                  have := sfMachine_active_label repaired G hu
                  exact ⟨u, hadj_u, d', s', by rw [hu, this, hlu2]⟩
                | marked n' d' s' =>
                  exact (sfMachine_not_marked repaired G hk_pos u n' d' s' hu).elim
                | bot => exact (hnobot ((nbhdCount_pos_iff _ G _ x _).mpr ⟨u, hadj_u, hu⟩)).elim
                | box => exact (hbox_nb ((nbhdCount_pos_iff _ G _ x _).mpr ⟨u, hadj_u, hu⟩)).elim
                | check => exact (htc_min k (by omega) u hu).elim
      -- Monotonicity of `.box` before `.bot` hits a vertex: if `x` is `.box` at `s` and `.active`
      -- at `t > s`, impossible (`.box` only moves to `.box`, `.check`, or `.bot`).
      have hbox_not_active_later : ∀ {s t : ℕ} {x : G.V}, s ≤ t →
          syncRun (sfMachine repaired) G s x = .box →
          ∀ n d b, syncRun (sfMachine repaired) G t x ≠ .active n d b := by
        intro s t x hst hs n d b
        induction t, hst using Nat.le_induction generalizing n d b with
        | base => rw [hs]; simp
        | succ k _ ih =>
          rw [syncRun_succ]
          cases hk : syncRun (sfMachine repaired) G k x with
          | box => rw [sfMachine_delta_box]; split_ifs <;> simp
          | check => rw [sfMachine_delta_check]; simp
          | bot => rw [sfMachine_delta_bot]; simp
          | active n' d' b' => exact (ih n' d' b' hk).elim
          | marked n' d' b' =>
            have hk_pos : 1 ≤ k := by
              cases k with
              | zero =>
                have hs0 : s = 0 := by omega
                rw [hs0, syncRun_zero, sfMachine_init] at hs; cases hs
              | succ _ => omega
            exact (sfMachine_not_marked repaired G hk_pos x n' d' b' hk).elim
      -- Now inspect `w_c` transitioning to `.check` at `t_c = k_c + 1`.
      let k_c := t_c - 1
      have hkc_pos : 1 ≤ k_c := by omega
      have htc_eq : t_c = k_c + 1 := by omega
      have hwc_prev_act : ∃ d s, syncRun (sfMachine repaired) G k_c w_c =
          .active (G.label w_c).1 d s := by
        cases hprev : syncRun (sfMachine repaired) G k_c w_c with
        | active n d s => exact ⟨d, s, by rw [sfMachine_active_label repaired G hprev]⟩
        | marked n d s => exact (sfMachine_not_marked repaired G hkc_pos w_c n d s hprev).elim
        | check => exact (htc_min k_c (by omega) w_c hprev).elim
        | bot =>
          have := sfMachine_bot_stay repaired G hprev t_c (by omega)
          rw [hwc] at this; cases this
        | box =>
          exfalso
          rw [htc_eq, syncRun_succ, hprev, sfMachine_delta_box] at hwc
          have hnochk : ¬ 0 < (nbhdCount (sfMachine repaired) G
              (syncRun (sfMachine repaired) G k_c) w_c SFState.check).val := by
            intro h; obtain ⟨u, _, hu⟩ := (nbhdCount_pos_iff _ G _ w_c _).mp h
            exact htc_min k_c (by omega) u hu
          have hnb_ex : ¬ ∀ r : SFState, (nbhdCount (sfMachine repaired) G
              (syncRun (sfMachine repaired) G k_c) w_c r).val = 0 := by
            intro hall
            obtain ⟨y, hadj_y⟩ := hhas_nb w_c
            have hpos := (nbhdCount_pos_iff (sfMachine repaired) G
              (syncRun (sfMachine repaired) G k_c) w_c
              (syncRun (sfMachine repaired) G k_c y)).mpr ⟨y, hadj_y, rfl⟩
            have := hall (syncRun (sfMachine repaired) G k_c y)
            omega
          simp only [hnochk, hnb_ex, or_self, ↓reduceIte] at hwc
          split_ifs at hwc
      rcases hwc_prev_act with ⟨d_c, s_c, hwc_act⟩
      have hwc_good : syncRun (sfMachine repaired) G 1 w_c ≠ .bot := by
        intro h1
        have := sfMachine_bot_stay repaired G h1 k_c hkc_pos
        rw [hwc_act] at this; cases this
      have hwc_local := sfMachine_good_local repaired G hwc_good
      -- Inspect `w_c`'s step `k_c → t_c`: `N .bot = 0`, `N .box ≥ 1`, `¬ sfHasActiveNum (λ w_c +
      -- 1)`.
      have hwc_step := hwc
      rw [htc_eq, syncRun_succ, hwc_act, sfMachine_delta_active] at hwc_step
      have hwc_nobot : ¬ 0 < (nbhdCount (sfMachine repaired) G
          (syncRun (sfMachine repaired) G k_c) w_c SFState.bot).val := by
        intro h; simp only [h, ↓reduceIte] at hwc_step; cases hwc_step
      have hwc_box : 0 < (nbhdCount (sfMachine repaired) G
          (syncRun (sfMachine repaired) G k_c) w_c SFState.box).val := by
        by_contra hnb
        simp only [hwc_nobot, hnb, ↓reduceIte] at hwc_step
        split_ifs at hwc_step
      have hwc_nonext_act : ¬ sfHasActiveNum (nbhdCount (sfMachine repaired) G
          (syncRun (sfMachine repaired) G k_c) w_c) ((G.label w_c).1 + 1) := by
        intro hact
        simp only [hwc_nobot, hwc_box, hact, ↓reduceIte] at hwc_step
        cases hwc_step
      -- `w_c` has NO successor in `G` at all!
      have hwc_no_succ : ∀ z, G.graph.Adj w_c z → (G.label z).1 ≠ (G.label w_c).1 + 1 := by
        intro z hadj_z hlab_z
        cases hz : syncRun (sfMachine repaired) G k_c z with
        | active n' d' s' =>
          have hn' := sfMachine_active_label repaired G hz
          exact hwc_nonext_act ((sfHasActiveNum_iff repaired G _ w_c _).mpr
            ⟨z, hadj_z, d', s', by rw [hz, hn', hlab_z]⟩)
        | marked n' d' s' => exact sfMachine_not_marked repaired G hkc_pos z n' d' s' hz
        | bot => exact hwc_nobot ((nbhdCount_pos_iff _ G _ w_c _).mpr ⟨z, hadj_z, hz⟩)
        | check => exact htc_min k_c (by omega) z hz
        | box =>
          -- `z` is `.box` at `k_c < t_c`, so either `z` is an origin (impossible since `w_c` is its
          -- `(λ z - 1)`-neighbour!) or its unique `(λ z - 1)`-neighbour (= `w_c`) was `.box`
          -- earlier!
          have hz_good := sfMachine_good_local repaired G (hbox_good k_c (by omega) z hz)
          have hwc_prev_z : (G.label w_c).1 = (G.label z).1 - 1 := by
            rw [hlab_z, add_sub_cancel_right]
          rcases hbox_prev k_c (by omega) z hz with ⟨hz0, hz_no2⟩ | ⟨u, ha_u, hl_u, s, hs, hsu⟩
          · have : (G.label w_c).1 = 2 := by
              rw [hwc_prev_z, hz0]; decide
            exact hz_no2 w_c hadj_z.symm this
          · have hu_eq : u = w_c := hz_good.2 u w_c ha_u hadj_z.symm (hl_u.trans hwc_prev_z.symm)
            subst hu_eq
            exact hbox_not_active_later (by omega) hsu _ _ _ hwc_act
      -- Obtain `u_c`, the `.box` neighbour of `w_c` at `k_c`, which must have label `λ w_c - 1`.
      obtain ⟨u_c, hadj_uc, huc_box⟩ := (nbhdCount_pos_iff _ G _ w_c _).mp hwc_box
      -- Trace backwards from `w_c` via `prev?` to an origin `p₀`.
      have hchain : ∃ (L : List G.V),
          (∀ x ∈ L, syncRun (sfMachine repaired) G 1 x ≠ .bot) ∧
          (∃ hne : L ≠ [], L.getLast hne = w_c) ∧
          (∀ hne : L ≠ [], (G.label (L.head hne)).1 = 0 ∧
            ∀ y, G.graph.Adj (L.head hne) y → (G.label y).1 ≠ 2) ∧
          (∀ (i : ℕ) (hi : i + 1 < L.length),
            G.graph.Adj L[i] L[i + 1] ∧ (G.label L[i + 1]).1 = (G.label L[i]).1 + 1) ∧
          (∀ (i : ℕ) (hi : i + 1 < L.length),
            ∃ s < t_c, syncRun (sfMachine repaired) G s L[i] = .box) := by
        -- Prove by strong induction on `t < t_c` that any `x` with `C_t x = .box` has a backward
        -- chain `L` ending at `x` with every element of `L` reaching `.box` at some time `≤ t`!
        have hbox_chain : ∀ t < t_c, ∀ x : G.V, syncRun (sfMachine repaired) G t x = .box →
            ∃ L : List G.V,
              (∀ y ∈ L, syncRun (sfMachine repaired) G 1 y ≠ .bot) ∧
              (∀ y ∈ L, ∃ s ≤ t, syncRun (sfMachine repaired) G s y = .box) ∧
              (∃ hne : L ≠ [], L.getLast hne = x) ∧
              (∀ hne : L ≠ [], (G.label (L.head hne)).1 = 0 ∧
                ∀ y, G.graph.Adj (L.head hne) y → (G.label y).1 ≠ 2) ∧
              (∀ (i : ℕ) (hi : i + 1 < L.length),
                G.graph.Adj L[i] L[i + 1] ∧ (G.label L[i + 1]).1 = (G.label L[i]).1 + 1) := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro ht x hx
            rcases hbox_prev t ht x hx with horig | ⟨u, ha_u, hl_u, s, hs, hsu⟩
            · refine ⟨[x], ?_, ?_, ⟨by simp, by simp⟩, ?_, ?_⟩
              · intro y hy; rw [List.mem_singleton] at hy; rw [hy]; exact hbox_good t ht x hx
              · intro y hy; rw [List.mem_singleton] at hy; rw [hy]; exact ⟨t, le_refl t, hx⟩
              · intro _; simpa using horig
              · intro i hi; simp at hi
            · obtain ⟨L', hgood', hbox', ⟨hne', hlast'⟩, horig', hadj'⟩ := ih s hs (by omega) u hsu
              refine ⟨L' ++ [x], ?_, ?_, ⟨by simp, by simp⟩, ?_, ?_⟩
              · intro y hy
                rw [List.mem_append] at hy
                rcases hy with hy | hy
                · exact hgood' y hy
                · rw [List.mem_singleton] at hy; rw [hy]; exact hbox_good t ht x hx
              · intro y hy
                rw [List.mem_append] at hy
                rcases hy with hy | hy
                · obtain ⟨r, hr, hry⟩ := hbox' y hy
                  exact ⟨r, by omega, hry⟩
                · rw [List.mem_singleton] at hy; rw [hy]; exact ⟨t, le_refl t, hx⟩
              · intro _
                have hhd : (L' ++ [x]).head (by simp) = L'.head hne' :=
                  List.head_append_of_ne_nil hne'
                rw [hhd]; exact horig' hne'
              · intro i hi
                rw [List.length_append, List.length_singleton] at hi
                by_cases hlt : i + 1 < L'.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                  exact hadj' i hlt
                · have hi_eq : i = L'.length - 1 := by omega
                  have hleft : (L' ++ [x])[i] = u := by
                    rw [List.getElem_append_left (by omega)]
                    have := List.getLast_eq_getElem hne'
                    rw [← hlast', this]; congr 1
                  have hright : (L' ++ [x])[i + 1] = x := by
                    rw [List.getElem_append_right (by omega)]
                    have : i + 1 - L'.length = 0 := by omega
                    simp [this]
                  rw [hleft, hright]
                  exact ⟨ha_u.symm, by rw [hl_u, sub_add_cancel]⟩
        obtain ⟨L', hgood', hbox', ⟨hne', hlast'⟩, horig', hadj'⟩ :=
          hbox_chain k_c (by omega) u_c huc_box
        have huc_lab : (G.label u_c).1 = (G.label w_c).1 - 1 := by
          rcases (zmod3_ne_iff_add_or_sub (G.label w_c).1 (G.label u_c).1).mp
            (hwc_local.1 u_c hadj_uc).symm with h | h
          · exact (hwc_no_succ u_c hadj_uc h).elim
          · exact h
        refine ⟨L' ++ [w_c], ?_, ⟨by simp, by simp⟩, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hgood' x hx
          · rw [List.mem_singleton] at hx; rw [hx]; exact hwc_good
        · intro _
          have hhd : (L' ++ [w_c]).head (by simp) = L'.head hne' := List.head_append_of_ne_nil hne'
          rw [hhd]; exact horig' hne'
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L'.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hadj' i hlt
          · have hi_eq : i = L'.length - 1 := by omega
            have hleft : (L' ++ [w_c])[i] = u_c := by
              rw [List.getElem_append_left (by omega)]
              have := List.getLast_eq_getElem hne'
              rw [← hlast', this]; congr 1
            have hright : (L' ++ [w_c])[i + 1] = w_c := by
              rw [List.getElem_append_right (by omega)]
              have : i + 1 - L'.length = 0 := by omega
              simp [this]
            rw [hleft, hright]
            exact ⟨hadj_uc.symm, by rw [huc_lab, sub_add_cancel]⟩
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          rw [List.getElem_append_left (by omega)]
          obtain ⟨s, hs, hboxs⟩ := hbox' L'[i] (List.getElem_mem (by omega))
          exact ⟨s, by omega, hboxs⟩
      rcases hchain with ⟨L, hL_good, ⟨hL_ne, hL_last⟩, hL_head, hL_adj, hL_box⟩
      -- Show `L` contains EVERY vertex of `G` (since `L` is closed under `G.graph.Adj`).
      have hL_closed : ∀ x ∈ L, ∀ y : G.V, G.graph.Adj x y → y ∈ L := by
        intro x hx y hadj_xy
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hloc := sfMachine_good_local repaired G (hL_good _ (List.getElem_mem hi))
        rcases (zmod3_ne_iff_add_or_sub (G.label L[i]).1 (G.label y).1).mp
          (hloc.1 y hadj_xy).symm with hplus | hminus
        · by_cases hlt : i + 1 < L.length
          · obtain ⟨ha_n, hl_n⟩ := hL_adj i hlt
            have hy_eq : y = L[i + 1] := hloc.2 y L[i + 1] hadj_xy ha_n (hplus.trans hl_n.symm)
            rw [hy_eq]; exact List.getElem_mem hlt
          · exfalso
            have hilast : L[i] = w_c := by
              have hi_eq : i = L.length - 1 := by omega
              rw [← hL_last, List.getLast_eq_getElem hL_ne]; congr 1
            rw [hilast] at hadj_xy hplus
            exact hwc_no_succ y hadj_xy hplus
        · by_cases hgt : 0 < i
          · obtain ⟨ha_p, hl_p⟩ := hL_adj (i - 1) (by omega)
            have hi_eq : (i - 1) + 1 = i := by omega
            have ha_p' : G.graph.Adj L[i] L[i - 1] := by
              have := ha_p.symm; simpa only [hi_eq] using this
            have hl_p' : (G.label L[i - 1]).1 = (G.label L[i]).1 - 1 := by
              have h1 : (G.label L[i]).1 = (G.label L[i - 1]).1 + 1 := by
                simpa only [hi_eq] using hl_p
              rw [h1, add_sub_cancel_right]
            have hy_eq : y = L[i - 1] := hloc.2 y L[i - 1] hadj_xy ha_p' (hminus.trans hl_p'.symm)
            rw [hy_eq]; exact List.getElem_mem (by omega)
          · exfalso
            have hi0 : L[i] = L.head hL_ne := by
              have : i = 0 := by omega
              rw [List.head_eq_getElem_zero]; congr 1
            rw [hi0] at hadj_xy hminus
            have ⟨h0_lab, h0_no2⟩ := hL_head hL_ne
            rw [h0_lab] at hminus
            exact h0_no2 y hadj_xy (hminus.trans (by decide))
      have hL_all : ∀ v : G.V, v ∈ L := by
        intro v
        obtain ⟨p⟩ := G.connected w_c v
        have hwalk : ∀ {a b : G.V}, G.graph.Walk a b → a ∈ L → b ∈ L := by
          intro a b p
          induction p with
          | nil => exact id
          | @cons x y z hxy _ ih => intro hx; exact ih (hL_closed x hx y hxy)
        exact hwalk p (hL_last ▸ List.getLast_mem hL_ne)
      -- Now take the FIRST time `t_b` where any `.bot` occurs in `G`.
      let t_b := @Nat.find (fun t ↦ ∃ v, syncRun (sfMachine repaired) G t v = .bot)
        (Classical.decPred _) hbot
      have htb_ex : ∃ v, syncRun (sfMachine repaired) G t_b v = .bot :=
        @Nat.find_spec (fun t ↦ ∃ v, syncRun (sfMachine repaired) G t v = .bot)
          (Classical.decPred _) hbot
      have htb_min : ∀ t < t_b, ∀ v, syncRun (sfMachine repaired) G t v ≠ .bot := by
        intro t ht v hv
        exact @Nat.find_min (fun t ↦ ∃ v, syncRun (sfMachine repaired) G t v = .bot)
          (Classical.decPred _) hbot t ht ⟨v, hv⟩
      rcases htb_ex with ⟨v_b, hvb⟩
      -- Can `t_b ≥ t_c`? No! If `t_b ≥ t_c`, then at `t_c - 1 = k_c`, NO `.bot` exists yet, so
      -- every `L[i]` (`i + 1 < L.length`) which reached `.box` at `s < t_c` is STILL `.box` at
      -- `k_c` and `t_c`, while `w_c` is `.check` at `t_c`, so no `.active` exists from `t_c` on!
      by_cases hle : t_c ≤ t_b
      · have hbox_stay_nobot : ∀ {s t : ℕ} {x : G.V}, s ≤ t → t < t_c →
            syncRun (sfMachine repaired) G s x = .box →
            syncRun (sfMachine repaired) G t x = .box := by
          intro s t x hst ht hs
          induction t, hst using Nat.le_induction with
          | base => exact hs
          | succ r hr ih =>
            have hr_box := ih (by omega)
            rw [syncRun_succ, hr_box, sfMachine_delta_box]
            have hnb : ¬ 0 < (nbhdCount (sfMachine repaired) G
                (syncRun (sfMachine repaired) G r) x SFState.bot).val := by
              intro h; obtain ⟨y, _, hy⟩ := (nbhdCount_pos_iff _ G _ x _).mp h
              exact htb_min r (by omega) y hy
            have hnc : ¬ 0 < (nbhdCount (sfMachine repaired) G
                (syncRun (sfMachine repaired) G r) x SFState.check).val := by
              intro h; obtain ⟨y, _, hy⟩ := (nbhdCount_pos_iff _ G _ x _).mp h
              exact htc_min r (by omega) y hy
            have hne0 : ¬ ∀ q : SFState, (nbhdCount (sfMachine repaired) G
                (syncRun (sfMachine repaired) G r) x q).val = 0 := by
              intro hall
              obtain ⟨y, hadj_y⟩ := hhas_nb x
              have hp := (nbhdCount_pos_iff (sfMachine repaired) G
                (syncRun (sfMachine repaired) G r) x
                (syncRun (sfMachine repaired) G r y)).mpr ⟨y, hadj_y, rfl⟩
              have := hall (syncRun (sfMachine repaired) G r y)
              omega
            simp only [hnb, hnc, hne0, or_self, ↓reduceIte]
        have hall_bc : ∀ t ≥ t_c, ∀ v : G.V,
            syncRun (sfMachine repaired) G t v = .box ∨
            syncRun (sfMachine repaired) G t v = .check := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base =>
            intro v
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hL_all v)
            by_cases hlt : i + 1 < L.length
            · obtain ⟨s, hs, hboxs⟩ := hL_box i hlt
              have hkc_box : syncRun (sfMachine repaired) G k_c L[i] = .box :=
                hbox_stay_nobot (by omega) (by omega) hboxs
              rw [htc_eq, syncRun_succ, hkc_box, sfMachine_delta_box]
              have hnb : ¬ 0 < (nbhdCount (sfMachine repaired) G
                  (syncRun (sfMachine repaired) G k_c) L[i] SFState.bot).val := by
                intro h; obtain ⟨y, _, hy⟩ := (nbhdCount_pos_iff _ G _ L[i] _).mp h
                exact htb_min k_c (by omega) y hy
              simp only [hnb, ↓reduceIte]
              split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
            · have hilast : L[i] = w_c := by
                have hi_eq : i = L.length - 1 := by omega
                rw [← hL_last, List.getLast_eq_getElem hL_ne]; congr 1
              rw [hilast]; exact Or.inr hwc
          | succ r _ ih =>
            intro v
            rcases ih v with hbox | hchk
            · rw [syncRun_succ, hbox, sfMachine_delta_box]
              have hnb : ¬ 0 < (nbhdCount (sfMachine repaired) G
                  (syncRun (sfMachine repaired) G r) v SFState.bot).val := by
                intro h; obtain ⟨y, _, hy⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
                rcases ih y with hy' | hy' <;> rw [hy'] at hy <;> cases hy
              simp only [hnb, ↓reduceIte]
              split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
            · rw [syncRun_succ, hchk, sfMachine_delta_check]; exact Or.inr rfl
        rcases hall_bc t_b hle v_b with h1 | h1 <;> rw [hvb] at h1 <;> cases h1
      · -- Case `t_b < t_c`: pick `j` with `L[j] = v_b`. Notice `j + 1 < L.length` (if `L[j] = w_c`
        -- then `C_{k_c} w_c = .bot`, contradicting `hwc_act`!).
        -- Moreover, `t_b ≥ 2` (since every vertex of `L` is in `Good`!).
        -- Since `L[j]` becomes `.bot` at `t_b`, at `t_b - 1` `L[j]` cannot be `.box` (as no `.bot`
        -- exists before `t_b`!). Hence `L[j]` was NEVER `.box` at any `s < t_b`!
        -- Wait: `L[j]` is `.bot` for ALL `s ≥ t_b`! So `L[j]` is NEVER `.box` at ANY `s < t_c`!
        -- Contradicts `hL_box j`!
        obtain ⟨j, hj, hv_eq⟩ := List.getElem_of_mem (hL_all v_b)
        rw [← hv_eq] at hvb
        have htb_ge2 : 2 ≤ t_b := by
          by_contra hlt
          have h01 : t_b = 0 ∨ t_b = 1 := by omega
          rcases h01 with h0 | h1
          · rw [h0, syncRun_zero, sfMachine_init] at hvb; cases hvb
          · exact hL_good _ (List.getElem_mem hj) (h1 ▸ hvb)
        by_cases hj_lt : j + 1 < L.length
        · obtain ⟨s, hs, hboxs⟩ := hL_box j hj_lt
          by_cases hsb : s < t_b
          · -- If `L[j]` was `.box` at `s < t_b`, since no `.bot` exists before `t_b` and no
            -- `.check` exists before `t_c`, `L[j]` stays `.box` at `t_b`.
            have hstay : ∀ r, s ≤ r → r ≤ t_b → syncRun (sfMachine repaired) G r L[j] = .box := by
              intro r hsr hrt
              induction r, hsr using Nat.le_induction with
              | base => exact hboxs
              | succ m hm ih =>
                have hm_box := ih (by omega)
                rw [syncRun_succ, hm_box, sfMachine_delta_box]
                have hnb : ¬ 0 < (nbhdCount (sfMachine repaired) G
                    (syncRun (sfMachine repaired) G m) L[j] SFState.bot).val := by
                  intro h; obtain ⟨y, _, hy⟩ := (nbhdCount_pos_iff _ G _ L[j] _).mp h
                  exact htb_min m (by omega) y hy
                have hnc : ¬ 0 < (nbhdCount (sfMachine repaired) G
                    (syncRun (sfMachine repaired) G m) L[j] SFState.check).val := by
                  intro h; obtain ⟨y, _, hy⟩ := (nbhdCount_pos_iff _ G _ L[j] _).mp h
                  exact htc_min m (by omega) y hy
                have hne0 : ¬ ∀ q : SFState, (nbhdCount (sfMachine repaired) G
                    (syncRun (sfMachine repaired) G m) L[j] q).val = 0 := by
                  intro hall
                  obtain ⟨y, hadj_y⟩ := hhas_nb L[j]
                  have hp := (nbhdCount_pos_iff (sfMachine repaired) G
                    (syncRun (sfMachine repaired) G m) L[j]
                    (syncRun (sfMachine repaired) G m y)).mpr ⟨y, hadj_y, rfl⟩
                  have := hall (syncRun (sfMachine repaired) G m y)
                  omega
                simp only [hnb, hnc, hne0, or_self, ↓reduceIte]
            have h1 := hstay t_b (by omega) (le_refl t_b)
            rw [hvb] at h1; cases h1
          · have h1 := sfMachine_bot_stay repaired G hvb s (by omega)
            rw [hboxs] at h1; cases h1
        · have hjlast : L[j] = w_c := by
            have hj_eq : j = L.length - 1 := by omega
            rw [← hL_last, List.getLast_eq_getElem hL_ne]; congr 1
          rw [hjlast] at hvb
          have h1 := sfMachine_bot_stay repaired G hvb k_c (by omega)
          rw [hwc_act] at h1; cases h1
  -- Since no `.check` ever occurs, `.bot` propagates unconditionally to every vertex in `G`.
  rcases hbot with ⟨i₀, v₀, hv₀⟩
  have hwalk : ∀ {a b : G.V} (p : G.graph.Walk a b),
      syncRun (sfMachine repaired) G i₀ b = .bot →
      syncRun (sfMachine repaired) G (i₀ + p.length) a = .bot := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy p' ih =>
      intro hz
      rw [SimpleGraph.Walk.length_cons, ← Nat.add_assoc]
      exact sfMachine_bot_step repaired G hxy (ih hz) (hno_check _ x)
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  have hreach : ∀ v : G.V, ∃ t, ∀ j ≥ t, syncRun (sfMachine repaired) G j v = .bot := by
    intro v
    obtain ⟨p⟩ := G.connected v v₀
    exact ⟨i₀ + p.length, fun j hj ↦ sfMachine_bot_stay repaired G (hwalk p hv₀) j hj⟩
  let I := Finset.univ.sup fun v : G.V ↦ (hreach v).choose
  rw [isRejectingRun_iff]
  refine ⟨I, fun j hj v ↦ ?_⟩
  exact (hreach v).choose_spec j
    (le_trans (Finset.le_sup (f := fun v ↦ (hreach v).choose) (Finset.mem_univ v)) hj)

end Papers.arxiv_2504_07339

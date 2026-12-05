module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liz Blum, Lily Brustkern, Rosetta Hawkins,
   Neil R. Nicholson, Ranjan Rohatgi, "Sign games on graphs", arXiv:2511.05451,
   https://arxiv.org/abs/2511.05451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Determinacy, and Outcomes for the Sign Game on Graphs

Formalizes the Sign Game rules (Section 1.1) of `arXiv:2511.05451` on canonical finite
`SimpleGraph` carriers: vertex signs (`+1`, `-1`), players (`P`, `N`), edge and total game
scores `s(G)`, partial board assignments, the inductive forcing predicate `CanForce`, Zermelo
determinacy, and the win/draw outcome predicates (`PlayerPWins`, `PlayerNWins`, `IsDraw`,
`Player1Wins`, `Player2Wins`).

## Main declarations

- `Papers.arxiv_2511_05451.Sign`, `Papers.arxiv_2511_05451.SignPlayer`:
  vertex signs (`+1`, `-1`) and players (`P`, `N`).
- `Papers.arxiv_2511_05451.edgeScore`, `Papers.arxiv_2511_05451.totalScore`:
  edge product score and total game score `s(G)`.
- `Papers.arxiv_2511_05451.emptyPos`, `Papers.arxiv_2511_05451.unassignedFinset`,
  `Papers.arxiv_2511_05451.updatePos`, `Papers.arxiv_2511_05451.completeVal`:
  partial assignment operations and full API.
- `Papers.arxiv_2511_05451.CanForce`,
  `Papers.arxiv_2511_05451.canForce_or_opp_canForce`,
  `Papers.arxiv_2511_05451.not_canForce_and_opp`:
  winning/forcing strategy predicate and finite-game determinacy.
- `Papers.arxiv_2511_05451.PlayerPWins`, `Papers.arxiv_2511_05451.PlayerNWins`,
  `Papers.arxiv_2511_05451.IsDraw`, `Papers.arxiv_2511_05451.Player1Wins`,
  `Papers.arxiv_2511_05451.Player2Wins`, `Papers.arxiv_2511_05451.outcome_trichotomy`:
  empty-board game outcome predicates and mutual exclusivity/trichotomy.

## Source correspondence

- `Sign_games_on_graphs_Nicholson_et_al.tex` lines 76-116 (`arXiv:2511.05451`):
  Section 1.1 rules of the Sign Game, score `s(G)`, and optimal-play outcomes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_05451

/-! ### 1. Vertex Signs, Players, and Game Scores -/

/-- Vertex sign value assigned in the Sign Game (`+1` or `-1`). -/
inductive Sign : Type where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

instance : Fintype Sign where
  elems := {.pos, .neg}
  complete s := by cases s <;> simp

namespace Sign

/-- Integer interpretation of a vertex sign (`1` for `pos`, `-1` for `neg`). -/
@[expose] def toInt : Sign → ℤ
  | pos => 1
  | neg => -1

/-- Flipping a sign (`+1 ↔ -1`). -/
@[expose] def flip : Sign → Sign
  | pos => neg
  | neg => pos

@[simp] theorem toInt_pos : pos.toInt = 1 := rfl
@[simp] theorem toInt_neg : neg.toInt = -1 := rfl
@[simp] theorem flip_pos : pos.flip = neg := rfl
@[simp] theorem flip_neg : neg.flip = pos := rfl

@[simp] theorem flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl
@[simp] theorem toInt_flip (s : Sign) : s.flip.toInt = -s.toInt := by cases s <;> rfl
@[simp] theorem toInt_mul_self (s : Sign) : s.toInt * s.toInt = 1 := by cases s <;> norm_num

@[simp] theorem flip_ne_self (s : Sign) : s.flip ≠ s := by cases s <;> decide
@[simp] theorem self_ne_flip (s : Sign) : s ≠ s.flip := by cases s <;> decide

theorem flip_inj : Function.Injective flip := fun a b h ↦ by cases a <;> cases b <;> simp_all
@[simp] theorem flip_inj_iff (a b : Sign) : a.flip = b.flip ↔ a = b := flip_inj.eq_iff

theorem toInt_eq_one_or_neg_one (s : Sign) : s.toInt = 1 ∨ s.toInt = -1 := by
  cases s <;> simp

theorem abs_toInt_le (s₁ s₂ : Sign) : -1 ≤ s₁.toInt * s₂.toInt ∧ s₁.toInt * s₂.toInt ≤ 1 := by
  cases s₁ <;> cases s₂ <;> decide

theorem toInt_inj : Function.Injective toInt := fun a b h ↦ by cases a <;> cases b <;> simp_all
@[simp] theorem toInt_inj_iff (a b : Sign) : a.toInt = b.toInt ↔ a = b := toInt_inj.eq_iff

end Sign

/-- The two roles in the Sign Game: Player P (positive) and Player N (negative). -/
inductive SignPlayer : Type where
  | P : SignPlayer
  | N : SignPlayer
  deriving DecidableEq, Repr

instance : Fintype SignPlayer where
  elems := {.P, .N}
  complete p := by cases p <;> simp

namespace SignPlayer

/-- The opposing player. -/
@[expose] def other : SignPlayer → SignPlayer
  | P => N
  | N => P

@[simp] theorem other_P : P.other = N := rfl
@[simp] theorem other_N : N.other = P := rfl
@[simp] theorem other_other (p : SignPlayer) : p.other.other = p := by cases p <;> rfl
@[simp] theorem other_ne_self (p : SignPlayer) : p.other ≠ p := by cases p <;> decide
@[simp] theorem self_ne_other (p : SignPlayer) : p ≠ p.other := by cases p <;> decide

theorem other_inj : Function.Injective other := fun a b h ↦ by cases a <;> cases b <;> simp_all

end SignPlayer

/-- Score contributed by an edge `s(u, v)` under a complete vertex signing `val`. -/
def edgeScore {V : Type*} (val : V → Sign) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v ↦ (val u).toInt * (val v).toInt, fun _ _ ↦ mul_comm _ _⟩

theorem edgeScore_def {V : Type*} (val : V → Sign) :
    edgeScore val = Sym2.lift ⟨fun u v ↦ (val u).toInt * (val v).toInt, fun _ _ ↦ mul_comm _ _⟩ :=
  by rw [edgeScore]

@[simp]
theorem edgeScore_mk {V : Type*} (val : V → Sign) (u v : V) :
    edgeScore val s(u, v) = (val u).toInt * (val v).toInt := by
  rw [edgeScore_def]; exact Sym2.lift_mk _ u v

theorem edgeScore_abs_le {V : Type*} (val : V → Sign) (e : Sym2 V) :
    -1 ≤ edgeScore val e ∧ edgeScore val e ≤ 1 := by
  induction e using Sym2.ind with | _ u v =>
    rw [edgeScore_mk]
    exact Sign.abs_toInt_le (val u) (val v)

/-- Total Sign Game score `s(G)` of a completed vertex signing `val` on a finite simple graph. -/
noncomputable def totalScore {V : Type*} [Fintype V] (G : SimpleGraph V) (val : V → Sign) : ℤ :=
  let _ := Classical.decRel G.Adj
  ∑ e ∈ G.edgeFinset, edgeScore val e

theorem totalScore_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (val : V → Sign) : totalScore G val = ∑ e ∈ G.edgeFinset, edgeScore val e := by
  rw [totalScore]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

theorem two_mul_totalScore {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (val : V → Sign) :
    2 * totalScore G val =
      ∑ u : V, ∑ v : V, if G.Adj u v then (val u).toInt * (val v).toInt else 0 := by
  classical
  have hdec : (∑ u : V, ∑ v : V, if G.Adj u v then (val u).toInt * (val v).toInt else 0) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
        (val p.1).toInt * (val p.2).toInt := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type']
  rw [totalScore_def, hdec]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
      s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    have hfib : ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)).filter
        (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨(·.2), (·.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hab, Or.inl ⟨h1, h2⟩⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hab.symm, Or.inr ⟨h1, h2⟩⟩))⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hab.ne (Prod.mk.inj h).1), edgeScore_mk]
    ring

@[simp]
theorem totalScore_bot {V : Type*} [Fintype V] (val : V → Sign) :
    totalScore (⊥ : SimpleGraph V) val = 0 := by
  classical
  rw [totalScore_def, Finset.sum_eq_zero]
  intro e he
  simp [SimpleGraph.mem_edgeFinset] at he

theorem totalScore_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {val₁ val₂ : V → Sign} (h : ∀ v, val₁ v = val₂ v) :
    totalScore G val₁ = totalScore G val₂ := by
  rw [funext h]

/-! ### 2. Partial Positions and Inductive Game Predicate -/

/-- Empty partial assignment (start of the Sign Game). -/
def emptyPos (V : Type*) : V → Option Sign := fun _ ↦ none

@[simp] theorem emptyPos_apply {V : Type*} (v : V) : emptyPos V v = none := by
  rw [emptyPos]

/-- Set of currently unassigned vertices. -/
def unassignedFinset {V : Type*} [Fintype V] (pos : V → Option Sign) : Finset V :=
  Finset.univ.filter fun v ↦ pos v = none

@[simp]
theorem mem_unassignedFinset {V : Type*} [Fintype V] (pos : V → Option Sign) (v : V) :
    v ∈ unassignedFinset pos ↔ pos v = none := by
  simp [unassignedFinset]

@[simp]
theorem unassignedFinset_emptyPos {V : Type*} [Fintype V] :
    unassignedFinset (emptyPos V) = Finset.univ := by
  ext v; simp

/-- Update a partial assignment at `v` with sign `s`. -/
noncomputable def updatePos {V : Type*} (pos : V → Option Sign) (v : V) (s : Sign) :
    V → Option Sign :=
  fun w ↦ let _ := Classical.decEq V; if w = v then some s else pos w

@[simp]
theorem updatePos_self {V : Type*} (pos : V → Option Sign) (v : V) (s : Sign) :
    updatePos pos v s v = some s := by
  rw [updatePos]; simp

@[simp]
theorem updatePos_of_ne {V : Type*} (pos : V → Option Sign) {v w : V}
    (h : w ≠ v) (s : Sign) : updatePos pos v s w = pos w := by
  rw [updatePos]; simp [h]

theorem updatePos_apply {V : Type*} [DecidableEq V] (pos : V → Option Sign) (v w : V) (s : Sign) :
    updatePos pos v s w = if w = v then some s else pos w := by
  by_cases h : w = v <;> simp [h]

theorem unassignedFinset_updatePos {V : Type*} [Fintype V] [DecidableEq V]
    (pos : V → Option Sign) (v : V) (s : Sign) :
    unassignedFinset (updatePos pos v s) = (unassignedFinset pos).erase v := by
  ext w
  by_cases h : w = v <;> simp [h]

theorem card_unassignedFinset_updatePos {V : Type*} [Fintype V]
    {pos : V → Option Sign} {v : V} (hv : pos v = none) (s : Sign) :
    (unassignedFinset (updatePos pos v s)).card + 1 = (unassignedFinset pos).card := by
  classical
  rw [unassignedFinset_updatePos pos v s, Finset.card_erase_add_one (by simpa)]

/-- Extract a full signing from a partial position (defaulting unassigned vertices to `pos`). -/
def completeVal {V : Type*} (pos : V → Option Sign) : V → Sign :=
  fun v ↦ (pos v).getD .pos

@[simp]
theorem completeVal_some {V : Type*} (pos : V → Option Sign) {v : V} {s : Sign}
    (h : pos v = some s) : completeVal pos v = s := by
  simp [completeVal, h]

theorem completeVal_eq_of_extends {V : Type*} {pos : V → Option Sign} {val : V → Sign}
    (hFull : ∀ v, ∃ s, pos v = some s) (hExt : ∀ v s, pos v = some s → val v = s) :
    completeVal pos = val := by
  ext v; obtain ⟨s, hs⟩ := hFull v; rw [completeVal_some pos hs, hExt v s hs]

/-- `CanForce G R p turn pos` holds when player `p` has a strategy from partial assignment `pos`
with `turn` to move that guarantees the final Sign Game score `z` satisfies `R z`. -/
inductive CanForce {V : Type*} [Fintype V] (G : SimpleGraph V) (R : ℤ → Prop) (p : SignPlayer) :
    SignPlayer → (V → Option Sign) → Prop where
  | done {turn : SignPlayer} {pos : V → Option Sign}
      (hFull : ∀ v, ∃ s, pos v = some s)
      (hR : R (totalScore G (completeVal pos))) :
      CanForce G R p turn pos
  | myTurn {pos : V → Option Sign} (v : V) (hv : pos v = none) (s : Sign)
      (hNext : CanForce G R p p.other (updatePos pos v s)) :
      CanForce G R p p pos
  | oppTurn {pos : V → Option Sign} (hNotFull : ∃ v, pos v = none)
      (hNext : ∀ v, pos v = none → ∀ s : Sign,
        CanForce G R p p (updatePos pos v s)) :
      CanForce G R p p.other pos

section CanForceAPI

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem canForce_done_iff {R : ℤ → Prop} {p turn : SignPlayer} {pos : V → Option Sign}
    (hFull : ∀ v, ∃ s, pos v = some s) :
    CanForce G R p turn pos ↔ R (totalScore G (completeVal pos)) := by
  constructor
  · intro h; cases h with
    | done _ hR => exact hR
    | myTurn v hv _ _ => obtain ⟨s, hs⟩ := hFull v; simp [hs] at hv
    | oppTurn hne _ => obtain ⟨v, hv⟩ := hne; obtain ⟨s, hs⟩ := hFull v; simp [hs] at hv
  · exact CanForce.done hFull

theorem canForce_myTurn_iff {R : ℤ → Prop} {p : SignPlayer} {pos : V → Option Sign}
    (hne : ∃ v, pos v = none) :
    CanForce G R p p pos ↔
      ∃ v, pos v = none ∧ ∃ s : Sign, CanForce G R p p.other (updatePos pos v s) := by
  constructor
  · intro h
    suffices ∀ t, CanForce G R p t pos → t = p →
        ∃ v, pos v = none ∧ ∃ s : Sign, CanForce G R p p.other (updatePos pos v s) from
      this p h rfl
    intro t ht htp
    cases ht with
    | done hFull _ => obtain ⟨v, hv⟩ := hne; obtain ⟨s, hs⟩ := hFull v; simp [hs] at hv
    | myTurn v hv s hNext => exact ⟨v, hv, s, hNext⟩
    | oppTurn _ _ => exact absurd htp (SignPlayer.other_ne_self p)
  · rintro ⟨v, hv, s, hNext⟩; exact CanForce.myTurn v hv s hNext

theorem canForce_oppTurn_iff {R : ℤ → Prop} {p : SignPlayer} {pos : V → Option Sign}
    (hne : ∃ v, pos v = none) :
    CanForce G R p p.other pos ↔
      ∀ v, pos v = none → ∀ s : Sign, CanForce G R p p (updatePos pos v s) := by
  constructor
  · intro h
    suffices ∀ t, CanForce G R p t pos → t = p.other →
        ∀ v, pos v = none → ∀ s : Sign, CanForce G R p p (updatePos pos v s) from
      this p.other h rfl
    intro t ht htp
    cases ht with
    | done hFull _ => obtain ⟨v, hv⟩ := hne; obtain ⟨s, hs⟩ := hFull v; simp [hs] at hv
    | myTurn _ _ _ _ => exact absurd htp (SignPlayer.self_ne_other p)
    | oppTurn _ hNext => exact hNext
  · exact CanForce.oppTurn hne

theorem CanForce.mono {R₁ R₂ : ℤ → Prop} (hImp : ∀ z, R₁ z → R₂ z) {p turn : SignPlayer}
    {pos : V → Option Sign} (h : CanForce G R₁ p turn pos) : CanForce G R₂ p turn pos := by
  induction h with
  | done hFull hR => exact CanForce.done hFull (hImp _ hR)
  | myTurn v hv s _ ih => exact CanForce.myTurn v hv s ih
  | oppTurn hne _ ih => exact CanForce.oppTurn hne fun v hv s ↦ ih v hv s

private lemma canForce_determinacy_aux {R : ℤ → Prop} :
    ∀ n : ℕ, ∀ (p turn : SignPlayer) (pos : V → Option Sign),
      (unassignedFinset pos).card = n →
      (CanForce G R p turn pos ∨ CanForce G (fun z ↦ ¬ R z) p.other turn pos) ∧
      ¬ (CanForce G R p turn pos ∧ CanForce G (fun z ↦ ¬ R z) p.other turn pos) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p turn pos hn
    by_cases hne : ∃ v, pos v = none
    · have hlt : ∀ {v : V} (hv : pos v = none) (s : Sign),
          (unassignedFinset (updatePos pos v s)).card < n := by
        intro v hv s
        have hc := card_unassignedFinset_updatePos hv s
        omega
      by_cases hturn : p = turn
      · rcases hturn with rfl
        have hstep : ∀ v (hv : pos v = none) (s : Sign),
            (CanForce G R p p.other (updatePos pos v s) ∨
              CanForce G (fun z ↦ ¬ R z) p.other p.other (updatePos pos v s)) ∧
            ¬ (CanForce G R p p.other (updatePos pos v s) ∧
              CanForce G (fun z ↦ ¬ R z) p.other p.other (updatePos pos v s)) :=
          fun v hv s ↦ ih _ (hlt hv s) p p.other (updatePos pos v s) rfl
        constructor
        · by_cases hex : ∃ v, pos v = none ∧
              ∃ s : Sign, CanForce G R p p.other (updatePos pos v s)
          · exact Or.inl ((canForce_myTurn_iff hne).mpr hex)
          · push Not at hex
            refine Or.inr ?_
            have hopp : ∀ v, pos v = none → ∀ s : Sign,
                CanForce G (fun z ↦ ¬ R z) p.other p.other (updatePos pos v s) :=
              fun v hv s ↦ ((hstep v hv s).1).resolve_left (hex v hv s)
            simpa [SignPlayer.other_other] using CanForce.oppTurn hne (p := p.other) hopp
        · rintro ⟨h1, h2⟩
          obtain ⟨v, hv, s, hNext1⟩ := (canForce_myTurn_iff hne).mp h1
          have h2' : CanForce G (fun z ↦ ¬ R z) p.other p.other.other pos := by
            simpa [SignPlayer.other_other] using h2
          exact (hstep v hv s).2 ⟨hNext1, (canForce_oppTurn_iff hne).mp h2' v hv s⟩
      · have hturn' : p.other = turn := by cases p <;> cases turn <;> simp_all
        rcases hturn' with rfl
        have hstep : ∀ v (hv : pos v = none) (s : Sign),
            (CanForce G R p p (updatePos pos v s) ∨
              CanForce G (fun z ↦ ¬ R z) p.other p (updatePos pos v s)) ∧
            ¬ (CanForce G R p p (updatePos pos v s) ∧
              CanForce G (fun z ↦ ¬ R z) p.other p (updatePos pos v s)) :=
          fun v hv s ↦ ih _ (hlt hv s) p p (updatePos pos v s) rfl
        constructor
        · by_cases hall : ∀ v, pos v = none → ∀ s : Sign, CanForce G R p p (updatePos pos v s)
          · exact Or.inl (CanForce.oppTurn hne hall)
          · push Not at hall
            obtain ⟨v, hv, s, hNot⟩ := hall
            exact Or.inr (CanForce.myTurn (p := p.other) v hv s
              (by simpa [SignPlayer.other_other] using (hstep v hv s).1.resolve_left hNot))
        · rintro ⟨h1, h2⟩
          have hNext1 := (canForce_oppTurn_iff hne).mp h1
          have h2' : CanForce G (fun z ↦ ¬ R z) p.other p.other pos := h2
          obtain ⟨v, hv, s, hNext2⟩ := (canForce_myTurn_iff hne).mp h2'
          have hNext2' : CanForce G (fun z ↦ ¬ R z) p.other p (updatePos pos v s) := by
            simpa [SignPlayer.other_other] using hNext2
          exact (hstep v hv s).2 ⟨hNext1 v hv s, hNext2'⟩
    · have hFull : ∀ v, ∃ s, pos v = some s := by
        intro v
        cases hpv : pos v with
        | none => exact False.elim (hne ⟨v, hpv⟩)
        | some s => exact ⟨s, rfl⟩
      rw [canForce_done_iff hFull, canForce_done_iff hFull]
      tauto

/-- **Zermelo determinacy** for the Sign Game: either `p` forces `R` or `p.other` forces `¬ R`. -/
theorem canForce_or_opp_canForce (R : ℤ → Prop) (p turn : SignPlayer) (pos : V → Option Sign) :
    CanForce G R p turn pos ∨ CanForce G (fun z ↦ ¬ R z) p.other turn pos :=
  (canForce_determinacy_aux (unassignedFinset pos).card p turn pos rfl).1

/-- `p` forcing `R₁` and `p.other` forcing `R₂` are incompatible when `R₁` and `R₂` are disjoint. -/
theorem not_canForce_and_opp {R₁ R₂ : ℤ → Prop} (hDisj : ∀ z, ¬ (R₁ z ∧ R₂ z))
    {p turn : SignPlayer} {pos : V → Option Sign} :
    ¬ (CanForce G R₁ p turn pos ∧ CanForce G R₂ p.other turn pos) := by
  rintro ⟨h1, h2⟩
  have h2' : CanForce G (fun z ↦ ¬ R₁ z) p.other turn pos :=
    h2.mono fun z hz hR1 ↦ hDisj z ⟨hR1, hz⟩
  exact (canForce_determinacy_aux (unassignedFinset pos).card p turn pos rfl).2 ⟨h1, h2'⟩

end CanForceAPI

/-! ### 3. Game Outcomes (Player P, Player N, Draw, Player 1, Player 2) -/

section Outcomes

variable {V : Type*} [Fintype V]

/-- Player P wins the Sign Game on `G` when `firstPlayer` moves first (`s(G) > 0`). -/
def PlayerPWins (G : SimpleGraph V) (firstPlayer : SignPlayer) : Prop :=
  CanForce G (· > 0) .P firstPlayer (emptyPos V)

/-- Player N wins the Sign Game on `G` when `firstPlayer` moves first (`s(G) < 0`). -/
def PlayerNWins (G : SimpleGraph V) (firstPlayer : SignPlayer) : Prop :=
  CanForce G (· < 0) .N firstPlayer (emptyPos V)

/-- The Sign Game on `G` with `firstPlayer` moving first ends in a draw: Player P can guarantee
`s(G) ≥ 0` and Player N can guarantee `s(G) ≤ 0`. -/
def IsDraw (G : SimpleGraph V) (firstPlayer : SignPlayer) : Prop :=
  CanForce G (· ≥ 0) .P firstPlayer (emptyPos V) ∧
    CanForce G (· ≤ 0) .N firstPlayer (emptyPos V)

/-- Player 1 (the first mover) wins the Sign Game on `G`. -/
def Player1Wins (G : SimpleGraph V) (firstPlayer : SignPlayer) : Prop :=
  match firstPlayer with
  | .P => PlayerPWins G .P
  | .N => PlayerNWins G .N

/-- Player 2 (the second mover) wins the Sign Game on `G`. -/
def Player2Wins (G : SimpleGraph V) (firstPlayer : SignPlayer) : Prop :=
  match firstPlayer with
  | .P => PlayerNWins G .P
  | .N => PlayerPWins G .N

theorem playerPWins_def (G : SimpleGraph V) (fp : SignPlayer) :
    PlayerPWins G fp ↔ CanForce G (· > 0) .P fp (emptyPos V) := Iff.rfl

theorem playerNWins_def (G : SimpleGraph V) (fp : SignPlayer) :
    PlayerNWins G fp ↔ CanForce G (· < 0) .N fp (emptyPos V) := Iff.rfl

theorem isDraw_def (G : SimpleGraph V) (fp : SignPlayer) :
    IsDraw G fp ↔
      CanForce G (· ≥ 0) .P fp (emptyPos V) ∧ CanForce G (· ≤ 0) .N fp (emptyPos V) := Iff.rfl

@[simp] theorem player1Wins_P (G : SimpleGraph V) : Player1Wins G .P ↔ PlayerPWins G .P := Iff.rfl
@[simp] theorem player1Wins_N (G : SimpleGraph V) : Player1Wins G .N ↔ PlayerNWins G .N := Iff.rfl
@[simp] theorem player2Wins_P (G : SimpleGraph V) : Player2Wins G .P ↔ PlayerNWins G .P := Iff.rfl
@[simp] theorem player2Wins_N (G : SimpleGraph V) : Player2Wins G .N ↔ PlayerPWins G .N := Iff.rfl

theorem player1Wins_iff (G : SimpleGraph V) (fp : SignPlayer) :
    Player1Wins G fp ↔
      CanForce G (fun z ↦ if fp = .P then z > 0 else z < 0) fp fp (emptyPos V) := by
  cases fp <;> rfl

theorem player2Wins_iff (G : SimpleGraph V) (fp : SignPlayer) :
    Player2Wins G fp ↔
      CanForce G (fun z ↦ if fp = .P then z < 0 else z > 0) fp.other fp (emptyPos V) := by
  cases fp <;> rfl

theorem not_playerPWins_and_playerNWins (G : SimpleGraph V) (fp : SignPlayer) :
    ¬ (PlayerPWins G fp ∧ PlayerNWins G fp) :=
  not_canForce_and_opp (fun z ⟨h1, h2⟩ ↦ by omega)

theorem not_isDraw_and_playerPWins (G : SimpleGraph V) (fp : SignPlayer) :
    ¬ (IsDraw G fp ∧ PlayerPWins G fp) := by
  rintro ⟨⟨_, hN⟩, hP⟩
  exact not_canForce_and_opp (fun z ⟨h1, h2⟩ ↦ by omega) ⟨hP, hN⟩

theorem not_isDraw_and_playerNWins (G : SimpleGraph V) (fp : SignPlayer) :
    ¬ (IsDraw G fp ∧ PlayerNWins G fp) := by
  rintro ⟨⟨hP, _⟩, hN⟩
  exact not_canForce_and_opp (fun z ⟨h1, h2⟩ ↦ by omega) ⟨hP, hN⟩

theorem outcome_trichotomy (G : SimpleGraph V) (fp : SignPlayer) :
    PlayerPWins G fp ∨ PlayerNWins G fp ∨ IsDraw G fp := by
  rcases canForce_or_opp_canForce (G := G) (· > 0) .P fp (emptyPos V) with hP | hLe
  · exact Or.inl hP
  · rcases canForce_or_opp_canForce (G := G) (· ≥ 0) .P fp (emptyPos V) with hGe | hN
    · exact Or.inr (Or.inr ⟨hGe, hLe.mono fun z hz ↦ by omega⟩)
    · exact Or.inr (Or.inl (hN.mono fun z hz ↦ by omega))

end Outcomes

end Papers.arxiv_2511_05451

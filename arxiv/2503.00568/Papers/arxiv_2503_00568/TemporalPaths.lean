module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Bertram
   Ludäscher, Shawn Bowers, "Logica-TGD: Transforming Graph Databases Logically",
   arXiv:2503.00568, https://arxiv.org/abs/2503.00568. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.List
import Mathlib.Tactic.FinCases

/-!
# Finding Earliest-Arrival Paths in Evolving Graphs (§3.4)

This module formalizes the time-varying graph model and earliest-arrival Logica program from
Subsection 3.4 of *Logica-TGD: Transforming Graph Databases Logically* (`arXiv:2503.00568`,
`main.tex:486-530`):

```
Arrival(Start()) Min= 0;
Arrival(y) Min= Greatest(Arrival(x), t0) :- E(x, y, t0, t1), Arrival(x) <= t1;
```

## Main definitions

* `Papers.arxiv_2503_00568.TemporalEdge` and `TemporalGraph`: finite directed graph whose edges
  carry existence time intervals `[t₀, t₁]`.
* `Papers.arxiv_2503_00568.TemporalGraph.WellFormed`: every edge has a nonempty interval
  `t₀ ≤ t₁`.
* `Papers.arxiv_2503_00568.TemporalTrace`: valid time-respecting walks starting at `start` at
  time `0` with explicit visited-vertex trace.
* `Papers.arxiv_2503_00568.arrivalStep`: monotone `Min=` temporal relaxation operator on
  `V → WithTop T`.
* `Papers.arxiv_2503_00568.earliestArrival`: finite-round earliest-arrival function computed by
  `Fintype.card V` iterations of `arrivalStep` from `⊤`.

## Main results

* `Papers.arxiv_2503_00568.exists_nodup_temporalTrace_le`: cycle elimination — any valid temporal
  walk can be shortened to a simple (`Nodup`) temporal walk arriving no later.
* `Papers.arxiv_2503_00568.iterate_arrivalStep_le_of_trace` and
  `exists_trace_of_iterate_arrivalStep_eq`: exact bounded-hop optimality and achievability of
  `((arrivalStep G start)^[k + 1]) ⊤`.
* `Papers.arxiv_2503_00568.earliestArrival_le_of_trace`,
  `exists_trace_of_earliestArrival_eq`, and `earliestArrival_ne_top_iff`: exact earliest-arrival
  correctness over arbitrary-length temporal walks on finite evolving graphs.
* `Papers.arxiv_2503_00568.isFixedPt_arrivalStep_earliestArrival` and
  `le_earliestArrival_of_le_arrivalStep`: `earliestArrival` is the greatest fixed point of
  `arrivalStep` (equivalently, the least fixed point in the bottom-up `Min=` information order).
-/

public section

namespace Papers.arxiv_2503_00568

section TemporalModel

/-- A directed temporal edge `E(src, dst, t₀, t₁)` (`main.tex:491-493`) available during the
time interval `[t₀, t₁]`. -/
@[ext]
structure TemporalEdge (V T : Type*) where
  /-- Source vertex of the edge. -/
  src : V
  /-- Target vertex of the edge. -/
  dst : V
  /-- Start time `t₀` at which the edge becomes available. -/
  t₀ : T
  /-- End time `t₁` at which the edge expires. -/
  t₁ : T
  deriving DecidableEq

/-- A finite evolving directed graph (`main.tex:491-494`) given by a finite set of temporal edges.
-/
@[ext]
structure TemporalGraph (V T : Type*) where
  /-- Finite collection of temporal edges. -/
  edges : Finset (TemporalEdge V T)

/-- Well-formedness of temporal intervals: every edge has `t₀ ≤ t₁`. -/
def TemporalGraph.WellFormed {V T : Type*} [LE T] (G : TemporalGraph V T) : Prop :=
  ∀ e ∈ G.edges, e.t₀ ≤ e.t₁

/-- A valid temporal walk in `G` starting at `start` at time `0`, arriving at `v` at time `τ`,
with reversed visited-vertex trace `vs` (`main.tex:494`, `508-510`). Each edge `(u, v, t₀, t₁)` is
traversed instantaneously at some time `τ` satisfying `a ≤ τ` and `t₀ ≤ τ ≤ t₁`. -/
inductive TemporalTrace {V T : Type*} [LE T] [Zero T]
    (G : TemporalGraph V T) (start : V) : V → T → List V → Prop
  | nil : TemporalTrace G start start 0 [start]
  | step {u v : V} {a τ : T} {vs : List V} {e : TemporalEdge V T} :
      TemporalTrace G start u a vs →
      e ∈ G.edges → e.src = u → e.dst = v →
      a ≤ τ → e.t₀ ≤ τ → τ ≤ e.t₁ →
      TemporalTrace G start v τ (v :: vs)

/-- Any vertex appearing in the visited trace of a temporal walk was reached along a suffix trace
at an earlier or equal time. -/
theorem TemporalTrace.exists_suffix_of_mem {V T : Type*} [Preorder T] [Zero T]
    {G : TemporalGraph V T} {start v w : V} {τ : T} {vs : List V}
    (h : TemporalTrace G start v τ vs) (hw : w ∈ vs) :
    ∃ a ≤ τ, ∃ ws, ws <:+ vs ∧ TemporalTrace G start w a ws := by
  induction h with
  | nil =>
    rw [List.mem_singleton] at hw
    subst hw
    exact ⟨0, le_rfl, [w], List.suffix_refl _, .nil⟩
  | step hprev _ _ _ haτ _ _ ih =>
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw_tail
    · exact ⟨_, le_rfl, _, List.suffix_refl _, .step hprev ‹_› ‹_› ‹_› haτ ‹_› ‹_›⟩
    · obtain ⟨a', ha'a, ws, hsuf, hws⟩ := ih hw_tail
      exact ⟨a', ha'a.trans haτ, ws, hsuf.trans (List.suffix_cons _ _), hws⟩

/-- Cycle elimination for earliest-arrival temporal walks: every valid temporal walk can be
shortened to a simple (`Nodup`) temporal walk arriving no later. -/
theorem exists_nodup_temporalTrace_le {V T : Type*} [Preorder T] [Zero T]
    {G : TemporalGraph V T} {start v : V} {τ : T} {vs : List V}
    (h : TemporalTrace G start v τ vs) :
    ∃ τ' ≤ τ, ∃ vs', vs'.Nodup ∧ TemporalTrace G start v τ' vs' := by
  induction h with
  | nil =>
    exact ⟨0, le_rfl, [start], List.nodup_singleton _, .nil⟩
  | @step u v a τ vs e _ he hsrc hdst haτ ht₀ ht₁ ih =>
    obtain ⟨a', ha'a, ws, hnd, hws⟩ := ih
    by_cases hv : v ∈ ws
    · obtain ⟨τ', hτ'a', ws', hsuf, hws'⟩ := hws.exists_suffix_of_mem hv
      exact ⟨τ', (hτ'a'.trans ha'a).trans haτ, ws', hnd.sublist hsuf.sublist, hws'⟩
    · exact ⟨τ, le_rfl, v :: ws, List.nodup_cons.mpr ⟨hv, hnd⟩,
        .step hws he hsrc hdst (ha'a.trans haτ) ht₀ ht₁⟩

/-- Every valid temporal trace has length at least `1`. -/
theorem TemporalTrace.length_pos {V T : Type*} [LE T] [Zero T]
    {G : TemporalGraph V T} {start v : V} {τ : T} {vs : List V}
    (h : TemporalTrace G start v τ vs) :
    0 < vs.length := by
  cases h <;> simp

end TemporalModel

section ArrivalOperator

variable {V T : Type*} [DecidableEq V] [LinearOrder T] [Zero T]

/-- Monotone `Min=` temporal arrival-time operator from §3.4 (`main.tex:501-505`):
`Arrival(Start()) Min= 0` and
`Arrival(y) Min= Greatest(Arrival(x), t0) :- E(x, y, t0, t1), Arrival(x) <= t1`. -/
def arrivalStep (G : TemporalGraph V T) (start : V) :
    (V → WithTop T) →o (V → WithTop T) where
  toFun A y :=
    (if y = start then ((0 : T) : WithTop T) else ⊤) ⊓
      (G.edges.filter fun e => e.dst = y ∧ A e.src ≤ (e.t₁ : WithTop T)).inf
        fun e => max (A e.src) (e.t₀ : WithTop T)
  monotone' A₁ A₂ hA y := by
    refine inf_le_inf_left _ ?_
    refine Finset.le_inf fun e he => ?_
    rw [Finset.mem_filter] at he
    have he₁ : e ∈ G.edges.filter fun e => e.dst = y ∧ A₁ e.src ≤ (e.t₁ : WithTop T) := by
      rw [Finset.mem_filter]
      exact ⟨he.1, he.2.1, (hA e.src).trans he.2.2⟩
    exact (Finset.inf_le he₁).trans (max_le_max_right _ (hA e.src))

/-- Pointwise evaluation formula for `arrivalStep`. -/
theorem arrivalStep_apply (G : TemporalGraph V T) (start : V) (A : V → WithTop T) (y : V) :
    arrivalStep G start A y =
      (if y = start then ((0 : T) : WithTop T) else ⊤) ⊓
        (G.edges.filter fun e => e.dst = y ∧ A e.src ≤ (e.t₁ : WithTop T)).inf
          fun e => max (A e.src) (e.t₀ : WithTop T) := by
  rfl

/-- Earliest arrival times computed by `Fintype.card V` iterations of `arrivalStep` starting from
`⊤` (no arrival times known initially, `main.tex:501-505`). -/
def earliestArrival [Fintype V] (G : TemporalGraph V T) (start : V) : V → WithTop T :=
  ((arrivalStep G start)^[Fintype.card V]) ⊤

/-- Soundness (upper bound) at round `k + 1`: any valid temporal trace of at most `k` edges
(trace length `≤ k + 1`) upper-bounds `((arrivalStep G start)^[k + 1]) ⊤ y`. -/
theorem iterate_arrivalStep_le_of_trace (G : TemporalGraph V T) (start : V) :
    ∀ (k : ℕ) {y : V} {τ : T} {vs : List V},
      vs.length ≤ k + 1 →
      TemporalTrace G start y τ vs →
      (((arrivalStep G start)^[k + 1]) ⊤) y ≤ (τ : WithTop T)
  | 0, y, τ, vs, hlen, htrace => by
    cases htrace with
    | nil =>
      rw [Function.iterate_one, arrivalStep_apply]
      simpa only [↓reduceIte] using
        (inf_le_left : _ ≤ (if start = start then ((0 : T) : WithTop T) else ⊤))
    | step hprev _ _ _ _ _ _ =>
      have hpos := hprev.length_pos
      simp only [List.length_cons] at hlen
      omega
  | k + 1, y, τ, vs, hlen, htrace => by
    rw [Function.iterate_succ_apply', arrivalStep_apply]
    cases htrace with
    | nil =>
      simpa only [↓reduceIte] using
        (inf_le_left : _ ≤ (if start = start then ((0 : T) : WithTop T) else ⊤))
    | @step u _ a _ vs₀ e hprev he hsrc hdst haτ ht₀ ht₁ =>
      simp only [List.length_cons] at hlen
      have hprev_le : (((arrivalStep G start)^[k + 1]) ⊤) u ≤ (a : WithTop T) :=
        iterate_arrivalStep_le_of_trace G start k (by omega) hprev
      have hsrc_le_t₁ : (((arrivalStep G start)^[k + 1]) ⊤) e.src ≤ (e.t₁ : WithTop T) := by
        rw [hsrc]
        exact hprev_le.trans (WithTop.coe_le_coe.mpr (haτ.trans ht₁))
      have he_mem :
          e ∈ G.edges.filter fun e' =>
            e'.dst = y ∧ (((arrivalStep G start)^[k + 1]) ⊤) e'.src ≤ (e'.t₁ : WithTop T) := by
        rw [Finset.mem_filter]
        exact ⟨he, hdst, hsrc_le_t₁⟩
      refine inf_le_right.trans ((Finset.inf_le he_mem).trans ?_)
      rw [hsrc]
      exact max_le (hprev_le.trans (WithTop.coe_le_coe.mpr haτ)) (WithTop.coe_le_coe.mpr ht₀)

/-- Completeness (achievability) at round `k + 1`: under well-formed intervals (`t₀ ≤ t₁`), any
finite value produced by `((arrivalStep G start)^[k + 1]) ⊤ y` is achieved by an actual valid
temporal trace of at most `k` edges. -/
theorem exists_trace_of_iterate_arrivalStep_eq {G : TemporalGraph V T} (hG : G.WellFormed)
    (start : V) :
    ∀ (k : ℕ) {y : V} {τ : T},
      (((arrivalStep G start)^[k + 1]) ⊤) y = (τ : WithTop T) →
      ∃ vs : List V, vs.length ≤ k + 1 ∧ TemporalTrace G start y τ vs
  | 0, y, τ, heq => by
    rw [Function.iterate_one, arrivalStep_apply] at heq
    have hempty :
        G.edges.filter
          (fun e => e.dst = y ∧ (⊤ : V → WithTop T) e.src ≤ (e.t₁ : WithTop T)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ h
      exact (not_le_of_gt (WithTop.coe_lt_top e.t₁)) h.2
    rw [hempty, Finset.inf_empty, inf_top_eq] at heq
    by_cases hys : y = start
    · subst hys
      simp only [↓reduceIte] at heq
      have hτ : τ = 0 := WithTop.coe_inj.mp heq.symm
      subst hτ
      exact ⟨[y], le_rfl, .nil⟩
    · simp only [hys, ↓reduceIte] at heq
      exact False.elim (WithTop.top_ne_coe heq)
  | k + 1, y, τ, heq => by
    rw [Function.iterate_succ_apply', arrivalStep_apply] at heq
    set S := G.edges.filter fun e =>
      e.dst = y ∧ (((arrivalStep G start)^[k + 1]) ⊤) e.src ≤ (e.t₁ : WithTop T)
    set f : TemporalEdge V T → WithTop T :=
      fun e => max ((((arrivalStep G start)^[k + 1]) ⊤) e.src) (e.t₀ : WithTop T)
    have hcases : (if y = start then ((0 : T) : WithTop T) else ⊤) = (τ : WithTop T) ∨
        S.inf f = (τ : WithTop T) := by
      rcases min_cases (if y = start then ((0 : T) : WithTop T) else ⊤) (S.inf f) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl (hmin ▸ heq)
      · exact Or.inr (hmin ▸ heq)
    rcases hcases with hinit | hinf
    · by_cases hys : y = start
      · subst hys
        simp only [↓reduceIte] at hinit
        have hτ : τ = 0 := WithTop.coe_inj.mp hinit.symm
        subst hτ
        exact ⟨[y], by simp, .nil⟩
      · simp only [hys, ↓reduceIte] at hinit
        exact False.elim (WithTop.top_ne_coe hinit)
    · have hne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.inf_empty] at hinf
        exact WithTop.top_ne_coe hinf
      obtain ⟨e, heS, he_eq⟩ := Finset.exists_mem_eq_inf S hne f
      rw [he_eq] at hinf
      have he_filt := Finset.mem_filter.mp heS
      have he_mem : e ∈ G.edges := he_filt.1
      have he_dst : e.dst = y := he_filt.2.1
      have he_le_t₁ : (((arrivalStep G start)^[k + 1]) ⊤) e.src ≤ (e.t₁ : WithTop T) := he_filt.2.2
      have hsrc_ne_top : (((arrivalStep G start)^[k + 1]) ⊤) e.src ≠ ⊤ := by
        intro htop
        rw [htop] at he_le_t₁
        exact (not_le_of_gt (WithTop.coe_lt_top e.t₁)) he_le_t₁
      cases hsrc_val : (((arrivalStep G start)^[k + 1]) ⊤) e.src with
      | top => exact False.elim (hsrc_ne_top hsrc_val)
      | coe a =>
        rw [hsrc_val] at he_le_t₁
        have ha_le_t₁ : a ≤ e.t₁ := WithTop.coe_le_coe.mp he_le_t₁
        have hmax_eq : max a e.t₀ = τ := by
          have hfe : f e = (max a e.t₀ : WithTop T) := by
            simp only [f, hsrc_val]
          rw [hfe] at hinf
          exact WithTop.coe_inj.mp hinf
        have haτ : a ≤ τ := hmax_eq ▸ le_max_left a e.t₀
        have ht₀τ : e.t₀ ≤ τ := hmax_eq ▸ le_max_right a e.t₀
        have hτt₁ : τ ≤ e.t₁ := hmax_eq ▸ max_le ha_le_t₁ (hG e he_mem)
        obtain ⟨vs, hlen, htrace⟩ := exists_trace_of_iterate_arrivalStep_eq hG start k hsrc_val
        exact ⟨y :: vs, by simp only [List.length_cons]; omega,
          .step htrace he_mem rfl he_dst haτ ht₀τ hτt₁⟩

/-- Optimality of `earliestArrival` (§3.4, `main.tex:495-510`): on a finite evolving graph,
`earliestArrival G start y` is `≤ τ` for every valid temporal walk of arbitrary length arriving at
`y` at time `τ`. -/
theorem earliestArrival_le_of_trace [Fintype V] (G : TemporalGraph V T) (start : V)
    {y : V} {τ : T} {vs : List V} (h : TemporalTrace G start y τ vs) :
    earliestArrival G start y ≤ (τ : WithTop T) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨start⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hk' : Fintype.card V = k + 1 := hk
  obtain ⟨τ', hτ'τ, vs', hnd, htrace'⟩ := exists_nodup_temporalTrace_le h
  have hlen : vs'.length ≤ k + 1 := by
    rw [← hk']
    exact hnd.length_le_card
  have hle : (((arrivalStep G start)^[k + 1]) ⊤) y ≤ (τ' : WithTop T) :=
    iterate_arrivalStep_le_of_trace G start k hlen htrace'
  change (((arrivalStep G start)^[Fintype.card V]) ⊤) y ≤ (τ : WithTop T)
  rw [hk']
  exact hle.trans (WithTop.coe_le_coe.mpr hτ'τ)

/-- Achievability of `earliestArrival` (§3.4): under well-formed intervals, every finite arrival
time computed by `earliestArrival` is achieved by a valid simple temporal walk. -/
theorem exists_trace_of_earliestArrival_eq [Fintype V] {G : TemporalGraph V T} (hG : G.WellFormed)
    (start : V) {y : V} {τ : T} (heq : earliestArrival G start y = (τ : WithTop T)) :
    ∃ vs : List V, vs.Nodup ∧ TemporalTrace G start y τ vs := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨start⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hk' : Fintype.card V = k + 1 := hk
  change (((arrivalStep G start)^[Fintype.card V]) ⊤) y = (τ : WithTop T) at heq
  rw [hk'] at heq
  obtain ⟨vs, _, htrace⟩ := exists_trace_of_iterate_arrivalStep_eq hG start k heq
  obtain ⟨τ', hτ'τ, vs', hnd, htrace'⟩ := exists_nodup_temporalTrace_le htrace
  have hle : (τ : WithTop T) ≤ (τ' : WithTop T) := by
    have hopt := earliestArrival_le_of_trace G start htrace'
    change (((arrivalStep G start)^[Fintype.card V]) ⊤) y ≤ (τ' : WithTop T) at hopt
    rwa [hk', heq] at hopt
  have hτ_eq : τ' = τ := le_antisymm hτ'τ (WithTop.coe_le_coe.mp hle)
  subst hτ_eq
  exact ⟨vs', hnd, htrace'⟩

/-- Reachability characterization: `earliestArrival G start y` is finite iff `y` is reachable by a
valid temporal walk from `start`. -/
theorem earliestArrival_ne_top_iff [Fintype V] {G : TemporalGraph V T} (hG : G.WellFormed)
    (start y : V) :
    earliestArrival G start y ≠ ⊤ ↔ ∃ (τ : T) (vs : List V), TemporalTrace G start y τ vs := by
  constructor
  · intro hne
    cases heq : earliestArrival G start y with
    | top => exact False.elim (hne heq)
    | coe τ =>
      obtain ⟨vs, _, htrace⟩ := exists_trace_of_earliestArrival_eq hG start heq
      exact ⟨τ, vs, htrace⟩
  · rintro ⟨τ, vs, htrace⟩ htop
    have hle := earliestArrival_le_of_trace G start htrace
    rw [htop] at hle
    exact (not_le_of_gt (WithTop.coe_lt_top τ)) hle

/-- Convergence to a fixed point (§3.4): after `Fintype.card V` rounds, `earliestArrival G start`
is a fixed point of `arrivalStep G start`. -/
theorem isFixedPt_arrivalStep_earliestArrival [Fintype V] {G : TemporalGraph V T}
    (hG : G.WellFormed) (start : V) :
    Function.IsFixedPt (arrivalStep G start) (earliestArrival G start) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨start⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hk' : Fintype.card V = k + 1 := hk
  change arrivalStep G start (earliestArrival G start) = earliestArrival G start
  have hanti : arrivalStep G start (earliestArrival G start) ≤ earliestArrival G start := by
    unfold earliestArrival
    rw [← Function.iterate_succ_apply' (arrivalStep G start)]
    have hstep1 : arrivalStep G start ⊤ ≤ ⊤ := le_top
    have hmono := (arrivalStep G start).monotone.iterate (Fintype.card V) hstep1
    rwa [← Function.iterate_succ_apply] at hmono
  apply le_antisymm hanti
  intro y
  cases heq : arrivalStep G start (earliestArrival G start) y with
  | top => exact le_top
  | coe τ =>
    have heq' : (((arrivalStep G start)^[k + 2]) ⊤) y = (τ : WithTop T) := by
      rw [Function.iterate_succ_apply']
      change arrivalStep G start (((arrivalStep G start)^[k + 1]) ⊤) y = (τ : WithTop T)
      rwa [← hk']
    obtain ⟨vs, _, htrace⟩ := exists_trace_of_iterate_arrivalStep_eq hG start (k + 1) heq'
    exact earliestArrival_le_of_trace G start htrace

/-- Greatest-fixpoint property (least fixpoint in the bottom-up `Min=` information order): every
post-fixpoint `A ≤ arrivalStep G start A` satisfies `A ≤ earliestArrival G start`. -/
theorem le_earliestArrival_of_le_arrivalStep [Fintype V] (G : TemporalGraph V T) (start : V)
    {A : V → WithTop T} (hA : A ≤ arrivalStep G start A) :
    A ≤ earliestArrival G start := by
  unfold earliestArrival
  have hstep : ∀ n : ℕ, A ≤ ((arrivalStep G start)^[n]) ⊤ := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hA.trans ((arrivalStep G start).monotone ih)
  exact hstep (Fintype.card V)

end ArrivalOperator

section Witnesses

/-- Concrete 4-vertex evolving graph (`Fin 4`, `ℕ` timestamps) with waiting (`0 → 1` on `[2, 5]`,
`1 → 2` on `[4, 6]`), an expired edge (`1 → 2` on `[1, 1]`), a slower direct edge (`0 → 2` on
`[5, 8]`), and an instant continuation (`2 → 3` on `[3, 7]`). -/
def sampleTemporalGraph : TemporalGraph (Fin 4) ℕ where
  edges :=
    { ⟨0, 1, 2, 5⟩, ⟨1, 2, 1, 1⟩, ⟨1, 2, 4, 6⟩, ⟨0, 2, 5, 8⟩, ⟨2, 3, 3, 7⟩ }

/-- Non-degenerate witness for §3.4: `sampleTemporalGraph` is well-formed, the expired edge
`[1, 1]` cannot be used, waiting along `0 → 1 → 2 → 3` beats the direct `0 → 2` edge, and
`earliestArrival` evaluates to `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 4`, `3 ↦ 4`. -/
theorem witness_sampleTemporalGraph :
    sampleTemporalGraph.WellFormed ∧
      earliestArrival sampleTemporalGraph 0 0 = ((0 : ℕ) : WithTop ℕ) ∧
      earliestArrival sampleTemporalGraph 0 1 = ((2 : ℕ) : WithTop ℕ) ∧
      earliestArrival sampleTemporalGraph 0 2 = ((4 : ℕ) : WithTop ℕ) ∧
      earliestArrival sampleTemporalGraph 0 3 = ((4 : ℕ) : WithTop ℕ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [sampleTemporalGraph, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals
    simp only [earliestArrival, Fintype.card_fin, Function.iterate_succ_apply',
      Function.iterate_zero_apply, arrivalStep_apply]
    decide

/-- 3-vertex evolving graph with an unreachable zero-delay cycle `1 ↔ 2` on `[0, 10]` witnessing
that `arrivalStep` can have spurious smaller fixed points, so `earliestArrival` is specifically the
greatest fixed point in `V → WithTop T` (least in the bottom-up `Min=` order). -/
def unreachableCycleTemporalGraph : TemporalGraph (Fin 3) ℕ where
  edges := { ⟨1, 2, 0, 10⟩, ⟨2, 1, 0, 10⟩ }

/-- Sharpness witness for greatest-fixpoint characterization: the constant-`0` valuation is a fixed
point of `arrivalStep` on `unreachableCycleTemporalGraph` strictly below `earliestArrival`, which
correctly assigns `⊤` to unreachable vertices `1` and `2`. -/
theorem witness_unreachableCycle_spurious_fixedPt :
    unreachableCycleTemporalGraph.WellFormed ∧
      Function.IsFixedPt (arrivalStep unreachableCycleTemporalGraph 0)
        (fun _ => ((0 : ℕ) : WithTop ℕ)) ∧
      earliestArrival unreachableCycleTemporalGraph 0 1 = ⊤ ∧
      earliestArrival unreachableCycleTemporalGraph 0 2 = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [unreachableCycleTemporalGraph, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  · funext y
    fin_cases y <;> simp only [arrivalStep_apply] <;> decide
  all_goals
    simp only [earliestArrival, Fintype.card_fin, Function.iterate_succ_apply',
      Function.iterate_zero_apply, arrivalStep_apply]
    decide

end Witnesses

end Papers.arxiv_2503_00568

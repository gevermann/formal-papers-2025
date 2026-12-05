module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15192.SCCDensity
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup

/-!
# The Automatic Baire Property and Quadratic Muller-to-Büchi Conversion

Formalization of Sections 2.3 and 3 of Ludwig Staiger, *A Polynomial-Time Algorithm for the
Automatic Baire Property* (`arXiv:2501.15192`).

## Main definitions

* `Papers.arxiv_2501_15192.HasAutomaticBaireProperty`: Definition 2 (`def.ABaire`).
* `Papers.arxiv_2501_15192.openTable`: the open approximation table
  `⋃_{Z ∈ T ∩ SCC_A^t} 2^Z`.
* `Papers.arxiv_2501_15192.MaxLoopState`, `maxLoopBuchiOfLists`: explicit quadratic-size
  deterministic Büchi automaton from Theorem 9 (`th.maxloop`).

## Main results

* `Papers.arxiv_2501_15192.isPi2_buchiLang`: every deterministic Büchi language is `Π₂`.
* `Papers.arxiv_2501_15192.finite_and_card_maxLoopState_le`, `buchiLang_maxLoopBuchiOfLists`,
  `exists_buchi_of_maximal_loops`: Theorem 9 (`th.maxloop`), quadratic-size conversion of a
  Muller automaton whose table consists of maximal loops to an equivalent deterministic Büchi
  automaton.
* `Papers.arxiv_2501_15192.isMullerRegular_hasAutomaticBaireProperty`: Theorem 7 (`th.finkel`).
* `Papers.arxiv_2501_15192.exists_automaticBaire_sigma2`: Corollary 8 (`c.finkel`), bounding
  the meagre covering set `F'` to be a regular `Σ₂`-set.
* `Papers.arxiv_2501_15192.eventuallyZero_no_pi2_automaticBaire`: optimality remark after
  Corollary 8 (lines 384–388): `{0, 1}^* · 0^ω` cannot be approximated by an open set up to a
  meagre `Π₂`-set.
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.Automata Cslib.ωSequence Cslib.ωLanguage Set Filter
open scoped Computability

universe u v
variable {S : Type u} {X : Type v}

/-! ### Deterministic Büchi languages are `Π₂` -/

/-- Every deterministic Büchi automaton language is a `Π₂` (`G_δ`) set in Cantor space. -/
theorem isPi2_buchiLang (A : DA S X) (T : Set S) : IsPi2 (buchiLang A T).toSet := by
  rw [isPi2_iff_isGδ, isGδ_iff_eq_iInter_nat]
  refine ⟨fun k => ⋃ n ≥ k, ({ ξ : ωSequence X | A.run ξ n ∈ T } : Set (ωSequence X)),
    fun k => ?_, ?_⟩
  · refine isOpen_iUnion fun n => isOpen_iUnion fun _ => ?_
    rw [ωSequence.isOpen_iff]
    intro ξ hξ
    refine ⟨n, fun ys => ?_⟩
    have hrun : A.run (ξ.take n ++ω ys) n = A.run ξ n := by
      have hlen : (ξ.take n).length = n := by simp
      rw [run_append_left A (ξ.take n) ys (by omega), List.take_of_length_le hlen.le,
        ← extract_eq_take, DA.mtr_extract_eq_run]
    simpa [hrun] using hξ
  · ext ξ
    simp only [← mem_def, mem_buchiLang, Filter.frequently_atTop, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-! ### Section 3: Theorem 9 (`th.maxloop`) — Quadratic Muller-to-Büchi conversion -/

/-- State space `(S × {0}) ∪ ⋃_{L ∈ Zs} (L × {1, ..., |L|})` of the deterministic Büchi
automaton constructed in the proof of Theorem 9 (`th.maxloop`, line 433). -/
@[ext]
structure MaxLoopState (S : Type*) (Zs : List (List S)) where
  /-- Underlying state of `A`. -/
  state : S
  /-- Progress counter (`0` outside tracking, `1 .. |L|` while traversing `L`). -/
  counter : ℕ
  /-- Validity invariant matching `(S × {0}) ∪ ⋃_i (Z_i × {1, ..., κ_i})`. -/
  valid : counter = 0 ∨ ∃ L ∈ Zs, state ∈ L ∧ 1 ≤ counter ∧ counter ≤ L.length

/-- Validity hypothesis on a list of ordered pairwise-disjoint nonempty `Nodup` loops. -/
def ValidLoopList (Zs : List (List S)) : Prop :=
  (∀ L ∈ Zs, L ≠ [] ∧ L.Nodup) ∧
  Zs.Pairwise (fun L₁ L₂ => ∀ s, s ∈ L₁ → s ∉ L₂)

theorem validLoopList_iff {Zs : List (List S)} :
    ValidLoopList Zs ↔
      (∀ L ∈ Zs, L ≠ [] ∧ L.Nodup) ∧
      Zs.Pairwise (fun L₁ L₂ => ∀ s, s ∈ L₁ → s ∉ L₂) := by
  rfl

/-- Uniqueness of the component containing `s` in a `ValidLoopList`. -/
private theorem validLoopList_eq_of_mem {Zs : List (List S)} (hZs : ValidLoopList Zs)
    {L₁ L₂ : List S} (h₁ : L₁ ∈ Zs) (h₂ : L₂ ∈ Zs) {s : S} (hs₁ : s ∈ L₁) (hs₂ : s ∈ L₂) :
    L₁ = L₂ := by
  induction Zs with
  | nil => cases h₁
  | cons L rest ih =>
    have hpw := List.pairwise_cons.mp hZs.2
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd hs₂ (hpw.1 L₂ h₂' s hs₁)
    · exact absurd hs₁ (hpw.1 L₁ h₁' s hs₂)
    · exact ih ⟨fun M hM => hZs.1 M (List.mem_cons_of_mem L hM), hpw.2⟩ h₁' h₂'

private theorem find?_mem_eq_some [DecidableEq S] {Zs : List (List S)} (hZs : ValidLoopList Zs)
    {L : List S} (hL : L ∈ Zs) {s : S} (hs : s ∈ L) :
    Zs.find? (fun M => decide (s ∈ M)) = some L := by
  cases h : Zs.find? (fun M => decide (s ∈ M)) with
  | none =>
    have hfalse := List.find?_eq_none.mp h L hL
    simp [hs] at hfalse
  | some M =>
    have hM := List.mem_of_find?_eq_some h
    have hdec : decide (s ∈ M) = true := List.find?_some (p := fun M => decide (s ∈ M)) h
    have hsM : s ∈ M := of_decide_eq_true hdec
    rw [validLoopList_eq_of_mem hZs hM hL hsM hs]

/-- Counter update for the transition function `δ̂` of Theorem 9 (`th.maxloop`). -/
private def maxLoopCounter [DecidableEq S] (A : DA S X) (Zs : List (List S))
    (p : MaxLoopState S Zs) (x : X) : ℕ :=
  let s' := A.tr p.state x
  if p.counter = 0 then
    match Zs.find? (fun L => decide (L.head? = some s')) with
    | some _ => 1
    | none => 0
  else
    match Zs.find? (fun L => decide (p.state ∈ L)) with
    | some L =>
      if s' ∈ L ∧ p.counter < L.length then
        if L[p.counter]? = some s' then p.counter + 1 else p.counter
      else 0
    | none => 0

private theorem maxLoopCounter_valid [DecidableEq S] (A : DA S X) (Zs : List (List S))
    (p : MaxLoopState S Zs) (x : X) :
    let c := maxLoopCounter A Zs p x
    c = 0 ∨ ∃ L ∈ Zs, A.tr p.state x ∈ L ∧ 1 ≤ c ∧ c ≤ L.length := by
  dsimp only [maxLoopCounter]
  by_cases h0 : p.counter = 0
  · simp only [h0, ↓reduceIte]
    cases hfind : Zs.find? (fun L => decide (L.head? = some (A.tr p.state x))) with
    | none => exact Or.inl rfl
    | some L =>
      have hdec : decide (L.head? = some (A.tr p.state x)) = true :=
        List.find?_some (p := fun M : List S => decide (M.head? = some (A.tr p.state x))) hfind
      have hhead : L.head? = some (A.tr p.state x) := of_decide_eq_true hdec
      refine Or.inr ⟨L, List.mem_of_find?_eq_some hfind, List.mem_of_head? hhead, le_rfl, ?_⟩
      cases L with
      | nil => simp at hhead
      | cons a as => simp
  · simp only [h0, ↓reduceIte]
    cases hfind : Zs.find? (fun L => decide (p.state ∈ L)) with
    | none => exact Or.inl rfl
    | some L =>
      by_cases hcond : A.tr p.state x ∈ L ∧ p.counter < L.length
      · by_cases hnext : L[p.counter]? = some (A.tr p.state x)
        · simp only [hcond, and_self, hnext, ↓reduceIte]
          exact Or.inr ⟨L, List.mem_of_find?_eq_some hfind, hcond.1, by omega, by omega⟩
        · simp only [hcond, and_self, hnext, ↓reduceIte]
          refine Or.inr ⟨L, List.mem_of_find?_eq_some hfind, hcond.1, ?_, Nat.le_of_lt hcond.2⟩
          rcases p.valid with hc0 | ⟨_, _, _, hge, _⟩
          · exact absurd hc0 h0
          · exact hge
      · simp only [hcond, ↓reduceIte]
        exact Or.inl trivial

/-- Transition function `δ̂` from Equations (5)–(6) of Theorem 9 (`th.maxloop`). -/
def maxLoopTr [DecidableEq S] (A : DA S X) (Zs : List (List S))
    (p : MaxLoopState S Zs) (x : X) : MaxLoopState S Zs :=
  ⟨A.tr p.state x, maxLoopCounter A Zs p x, maxLoopCounter_valid A Zs p x⟩

/-- Accepting set `T = {(z_{κ_i}^{(i)}, κ_i) | i ∈ {1, ..., n}}` (Equation (4) of Theorem 9). -/
def maxLoopAccept (Zs : List (List S)) : Set (MaxLoopState S Zs) :=
  { p | ∃ L ∈ Zs, p.counter = L.length ∧ 1 ≤ L.length ∧ L[L.length - 1]? = some p.state }

theorem mem_maxLoopAccept {Zs : List (List S)} {p : MaxLoopState S Zs} :
    p ∈ maxLoopAccept Zs ↔
      ∃ L ∈ Zs, p.counter = L.length ∧ 1 ≤ L.length ∧ L[L.length - 1]? = some p.state := by
  rfl

/-- The deterministic Büchi automaton `(Â, T)` of Theorem 9 (`th.maxloop`). -/
def maxLoopBuchiOfLists [DecidableEq S] (A : DA S X) (Zs : List (List S)) :
    DA.Buchi (MaxLoopState S Zs) X where
  tr := maxLoopTr A Zs
  start := ⟨A.start, 0, Or.inl rfl⟩
  accept := maxLoopAccept Zs

theorem maxLoopBuchiOfLists_start [DecidableEq S] (A : DA S X) (Zs : List (List S)) :
    (maxLoopBuchiOfLists A Zs).start = ⟨A.start, 0, Or.inl rfl⟩ := by
  rfl

theorem maxLoopBuchiOfLists_tr [DecidableEq S] (A : DA S X) (Zs : List (List S))
    (p : MaxLoopState S Zs) (x : X) :
    (maxLoopBuchiOfLists A Zs).tr p x = maxLoopTr A Zs p x := by
  rfl

theorem maxLoopBuchiOfLists_accept [DecidableEq S] (A : DA S X) (Zs : List (List S)) :
    (maxLoopBuchiOfLists A Zs).accept = maxLoopAccept Zs := by
  rfl

theorem maxLoopTr_state [DecidableEq S] (A : DA S X) (Zs : List (List S))
    (p : MaxLoopState S Zs) (x : X) : (maxLoopTr A Zs p x).state = A.tr p.state x := by
  rfl

theorem maxLoopBuchiOfLists_run_state [DecidableEq S] (A : DA S X) (Zs : List (List S))
    (ξ : ωSequence X) (n : ℕ) :
    ((maxLoopBuchiOfLists A Zs).toDA.run ξ n).state = A.run ξ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DA.run_succ, DA.run_succ, ← ih]
    exact maxLoopTr_state A Zs _ (ξ n)

/-- Finite-type cardinality bound `|Ŝ| ≤ |S| + |S|²` for Theorem 9 (`th.maxloop`). -/
theorem finite_and_card_maxLoopState_le [Fintype S]
    {Zs : List (List S)} (hZs : ValidLoopList Zs) :
    ∃ (inst : Fintype (MaxLoopState S Zs)),
      @Fintype.card (MaxLoopState S Zs) inst ≤ Fintype.card S + Fintype.card S ^ 2 := by
  classical
  let emb : MaxLoopState S Zs → S ⊕ (S × Fin (Fintype.card S)) := fun p =>
    if h0 : p.counter = 0 then Sum.inl p.state
    else
      have hlt : p.counter - 1 < Fintype.card S := by
        rcases p.valid with hc0 | ⟨L, hL, _, h1, h2⟩
        · exact absurd hc0 h0
        · have hlen : L.length ≤ Fintype.card S := (hZs.1 L hL).2.length_le_card
          omega
      Sum.inr (p.state, ⟨p.counter - 1, hlt⟩)
  have hinj : Function.Injective emb := by
    intro p q hpq
    dsimp only [emb] at hpq
    by_cases hp0 : p.counter = 0 <;> by_cases hq0 : q.counter = 0 <;>
      simp only [hp0, hq0, ↓reduceDIte] at hpq
    · exact MaxLoopState.ext (Sum.inl.inj hpq) (hp0.trans hq0.symm)
    · exact absurd hpq (by simp)
    · exact absurd hpq (by simp)
    · have hpair := Sum.inr.inj hpq
      have hstate : p.state = q.state := congrArg Prod.fst hpair
      have hsub : p.counter - 1 = q.counter - 1 := congrArg (fun t => t.2.val) hpair
      exact MaxLoopState.ext hstate (by omega)
  let inst : Fintype (MaxLoopState S Zs) := Fintype.ofInjective emb hinj
  refine ⟨inst, ?_⟩
  have hle := @Fintype.card_le_of_injective _ _ inst _ emb hinj
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, sq] using hle

/-- Step characterization of `maxLoopTr` from counter `0`. -/
theorem maxLoopTr_of_counter_zero [DecidableEq S] (A : DA S X) {Zs : List (List S)}
    (p : MaxLoopState S Zs) (hp0 : p.counter = 0) (x : X) :
    ((maxLoopTr A Zs p x).counter = 0 ∧ ∀ L ∈ Zs, L.head? ≠ some (A.tr p.state x)) ∨
    ((maxLoopTr A Zs p x).counter = 1 ∧ ∃ L ∈ Zs, L.head? = some (A.tr p.state x)) := by
  change (maxLoopCounter A Zs p x = 0 ∧ _) ∨ (maxLoopCounter A Zs p x = 1 ∧ _)
  unfold maxLoopCounter
  simp only [hp0, ↓reduceIte]
  cases hfind : Zs.find? (fun L => decide (L.head? = some (A.tr p.state x))) with
  | none =>
    left
    refine ⟨rfl, fun L hL hhead => ?_⟩
    have hfalse := List.find?_eq_none.mp hfind L hL
    simp [hhead] at hfalse
  | some L =>
    right
    have hdec : decide (L.head? = some (A.tr p.state x)) = true :=
      List.find?_some (p := fun M : List S => decide (M.head? = some (A.tr p.state x))) hfind
    exact ⟨rfl, L, List.mem_of_find?_eq_some hfind, of_decide_eq_true hdec⟩

/-- Step characterization of `maxLoopTr` from `p.state ∈ L` and `1 ≤ p.counter ≤ L.length`. -/
theorem maxLoopTr_of_counter_pos [DecidableEq S] (A : DA S X) {Zs : List (List S)}
    (hZs : ValidLoopList Zs) (p : MaxLoopState S Zs) (hppos : 1 ≤ p.counter)
    {L : List S} (hL : L ∈ Zs) (hsL : p.state ∈ L) (x : X) :
    let s' := A.tr p.state x
    (¬(s' ∈ L ∧ p.counter < L.length) ∧ (maxLoopTr A Zs p x).counter = 0) ∨
    (s' ∈ L ∧ p.counter < L.length ∧ L[p.counter]? = some s' ∧
      (maxLoopTr A Zs p x).counter = p.counter + 1) ∨
    (s' ∈ L ∧ p.counter < L.length ∧ L[p.counter]? ≠ some s' ∧
      (maxLoopTr A Zs p x).counter = p.counter) := by
  have hp0 : p.counter ≠ 0 := by omega
  have hcm : (maxLoopTr A Zs p x).counter = maxLoopCounter A Zs p x := rfl
  rw [hcm]
  by_cases hcond : A.tr p.state x ∈ L ∧ p.counter < L.length
  · by_cases hnext : L[p.counter]? = some (A.tr p.state x)
    · refine Or.inr (Or.inl ⟨hcond.1, hcond.2, hnext, ?_⟩)
      simp only [maxLoopCounter, hp0, find?_mem_eq_some hZs hL hsL, hcond, and_self, hnext,
        ↓reduceIte]
    · refine Or.inr (Or.inr ⟨hcond.1, hcond.2, hnext, ?_⟩)
      simp only [maxLoopCounter, hp0, find?_mem_eq_some hZs hL hsL, hcond, and_self, hnext,
        ↓reduceIte]
  · refine Or.inl ⟨hcond, ?_⟩
    simp only [maxLoopCounter, hp0, find?_mem_eq_some hZs hL hsL, hcond, ↓reduceIte]

/-- Key invariant (Item 3 of Theorem 9, lines 471–474): if the counter is `0` at time `m` and
strictly positive on `(m, n]`, and at time `n` the state lies in `L ∈ Zs`, then every element
`L[k]` with `k < counter(n)` was visited at some time `t ∈ (m, n]`. -/
private theorem visited_prefix_of_pos_counter [DecidableEq S] (A : DA S X) {Zs : List (List S)}
    (hZs : ValidLoopList Zs) (ξ : ωSequence X) {m : ℕ}
    (hm0 : ((maxLoopBuchiOfLists A Zs).toDA.run ξ m).counter = 0) :
    ∀ n : ℕ, m ≤ n →
      (∀ t : ℕ, m < t → t ≤ n → 1 ≤ ((maxLoopBuchiOfLists A Zs).toDA.run ξ t).counter) →
      ∀ L ∈ Zs, A.run ξ n ∈ L →
      ∀ k : ℕ, k < ((maxLoopBuchiOfLists A Zs).toDA.run ξ n).counter →
        ∃ t : ℕ, m < t ∧ t ≤ n ∧ L[k]? = some (A.run ξ t) := by
  set B := (maxLoopBuchiOfLists A Zs).toDA
  change (B.run ξ m).counter = 0 at hm0
  intro n
  induction n with
  | zero =>
    intro hmn _ _ _ _ k hk
    have hm : m = 0 := by omega
    subst hm
    have h0 : (B.run ξ 0).counter = 0 := rfl
    omega
  | succ n ih =>
    intro hmn hpos L hL hrunL k hk
    have hmlt : m < n + 1 := by
      by_contra hge
      have heq : m = n + 1 := by omega
      rw [← heq] at hk
      omega
    have hpos_succ : 1 ≤ (B.run ξ (n + 1)).counter := hpos (n + 1) hmlt le_rfl
    have hstep_eq : B.run ξ (n + 1) = maxLoopTr A Zs (B.run ξ n) (ξ n) := DA.run_succ
    have hst_n : (B.run ξ n).state = A.run ξ n := maxLoopBuchiOfLists_run_state A Zs ξ n
    have hst_succ : A.tr (B.run ξ n).state (ξ n) = A.run ξ (n + 1) := by
      rw [hst_n, DA.run_succ]
    by_cases hnm : n = m
    · subst hnm
      rcases maxLoopTr_of_counter_zero A (B.run ξ n) hm0 (ξ n) with ⟨hc0, _⟩ | ⟨hc1, M, hM, hhead⟩
      · rw [← hstep_eq] at hc0; omega
      · rw [← hstep_eq] at hc1
        rw [hst_succ] at hhead
        have hML : M = L := validLoopList_eq_of_mem hZs hM hL (List.mem_of_head? hhead) hrunL
        subst hML
        have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨n + 1, by omega, le_rfl, ?_⟩
        simpa [List.head?_eq_getElem?] using hhead
    · have hmn' : m ≤ n := by omega
      have hpos_n : 1 ≤ (B.run ξ n).counter := hpos n (by omega) (Nat.le_succ n)
      rcases (B.run ξ n).valid with hc0 | ⟨M, hM, hsM, -, -⟩
      · omega
      · rcases maxLoopTr_of_counter_pos A hZs (B.run ξ n) hpos_n hM hsM (ξ n) with
            ⟨_, hc0⟩ | ⟨hsin, hlt, hget, hcinc⟩ | ⟨hsin, -, -, hcsame⟩
        · rw [← hstep_eq] at hc0; omega
        · rw [← hstep_eq] at hcinc
          rw [hst_succ] at hsin hget
          have hML : M = L := validLoopList_eq_of_mem hZs hM hL hsin hrunL
          rw [hML] at hsM hget
          by_cases hklt : k < (B.run ξ n).counter
          · obtain ⟨t, hmt, htn, ht⟩ :=
              ih hmn' (fun t h1 h2 => hpos t h1 (h2.trans (Nat.le_succ n))) L hL
                (hst_n ▸ hsM) k hklt
            exact ⟨t, hmt, htn.trans (Nat.le_succ n), ht⟩
          · have hkeq : k = (B.run ξ n).counter := by omega
            subst hkeq
            exact ⟨n + 1, by omega, le_rfl, hget⟩
        · rw [← hstep_eq] at hcsame
          rw [hst_succ] at hsin
          have hML : M = L := validLoopList_eq_of_mem hZs hM hL hsin hrunL
          rw [hML] at hsM
          obtain ⟨t, hmt, htn, ht⟩ :=
            ih hmn' (fun t h1 h2 => hpos t h1 (h2.trans (Nat.le_succ n))) L hL
              (hst_n ▸ hsM) k (by omega)
          exact ⟨t, hmt, htn.trans (Nat.le_succ n), ht⟩

/-- Invariant: along any run of `maxLoopBuchiOfLists`, reaching counter `L.length` at a state
in `L` means the current state is in `maxLoopAccept Zs`. -/
private theorem mem_accept_of_counter_eq_length [DecidableEq S] (A : DA S X) {Zs : List (List S)}
    (hZs : ValidLoopList Zs) (ξ : ωSequence X) :
    ∀ n : ℕ, ∀ L ∈ Zs, A.run ξ n ∈ L →
      ((maxLoopBuchiOfLists A Zs).toDA.run ξ n).counter = L.length →
      (maxLoopBuchiOfLists A Zs).toDA.run ξ n ∈ maxLoopAccept Zs := by
  set B := (maxLoopBuchiOfLists A Zs).toDA
  intro n
  cases n with
  | zero =>
    intro L hL _ hc
    have hpos : 0 < L.length := List.length_pos_of_ne_nil (hZs.1 L hL).1
    have h0 : (B.run ξ 0).counter = 0 := rfl
    omega
  | succ n =>
    intro L hL hrunL hc
    have hstep_eq : B.run ξ (n + 1) = maxLoopTr A Zs (B.run ξ n) (ξ n) := DA.run_succ
    have hst_n : (B.run ξ n).state = A.run ξ n := maxLoopBuchiOfLists_run_state A Zs ξ n
    have hst_succ : A.tr (B.run ξ n).state (ξ n) = A.run ξ (n + 1) := by
      rw [hst_n, DA.run_succ]
    have hst_succ' : (B.run ξ (n + 1)).state = A.run ξ (n + 1) :=
      maxLoopBuchiOfLists_run_state A Zs ξ (n + 1)
    by_cases hc0 : (B.run ξ n).counter = 0
    · rcases maxLoopTr_of_counter_zero A (B.run ξ n) hc0 (ξ n) with ⟨h0, _⟩ | ⟨h1, M, hM, hhead⟩
      · rw [← hstep_eq] at h0
        have hpos : 0 < L.length := List.length_pos_of_ne_nil (hZs.1 L hL).1
        omega
      · rw [← hstep_eq] at h1
        rw [hst_succ] at hhead
        have hML : M = L := validLoopList_eq_of_mem hZs hM hL (List.mem_of_head? hhead) hrunL
        rw [hML] at hhead
        have hlen1 : L.length = 1 := by omega
        refine mem_maxLoopAccept.mpr ⟨L, hL, hc, by omega, ?_⟩
        rw [hst_succ', hlen1]
        simpa [List.head?_eq_getElem?] using hhead
    · have hpos_n : 1 ≤ (B.run ξ n).counter := by omega
      rcases (B.run ξ n).valid with h0 | ⟨M, hM, hsM, -, -⟩
      · exact absurd h0 hc0
      · rcases maxLoopTr_of_counter_pos A hZs (B.run ξ n) hpos_n hM hsM (ξ n) with
            ⟨_, h0⟩ | ⟨hsin, hlt, hget, hinc⟩ | ⟨hsin, hlt, _, hsame⟩
        · rw [← hstep_eq] at h0
          have hpos : 0 < L.length := List.length_pos_of_ne_nil (hZs.1 L hL).1
          omega
        · rw [← hstep_eq] at hinc
          rw [hst_succ] at hsin hget
          have hML : M = L := validLoopList_eq_of_mem hZs hM hL hsin hrunL
          rw [hML] at hlt hget
          have hceq : (B.run ξ n).counter = L.length - 1 := by omega
          refine mem_maxLoopAccept.mpr ⟨L, hL, hc, by omega, ?_⟩
          rw [hst_succ', ← hceq]
          exact hget
        · rw [← hstep_eq] at hsame
          rw [hst_succ] at hsin
          have hML : M = L := validLoopList_eq_of_mem hZs hM hL hsin hrunL
          rw [hML] at hlt
          omega

/-- **Exact language equivalence of `maxLoopBuchiOfLists`** (Theorem 9, `th.maxloop`):
if `Zs` is a `ValidLoopList` whose underlying sets are exactly `T ∩ LOOP_A` and all belong
to `SCC_A`, then `L(maxLoopBuchiOfLists A Zs) = L(A, T)`. -/
theorem buchiLang_maxLoopBuchiOfLists [Finite S] [DecidableEq S]
    (A : DA S X) (T : Set (Set S)) {Zs : List (List S)} (hZs : ValidLoopList Zs)
    (hscc : ∀ L ∈ Zs, { s : S | s ∈ L } ∈ sccSet A)
    (hcov : ∀ Z : Set S, Z ∈ T ∩ loopSet A ↔ ∃ L ∈ Zs, { s : S | s ∈ L } = Z) :
    ωAcceptor.language (maxLoopBuchiOfLists A Zs) = mullerLang A T := by
  set B := (maxLoopBuchiOfLists A Zs).toDA
  apply ωLanguage.mem_ext
  intro ξ
  rw [← buchiLang_eq, mem_mullerLang]
  change ξ ∈ buchiLang B (maxLoopAccept Zs) ↔ (A.run ξ).infOcc ∈ T
  constructor
  · intro hacc
    rw [mem_buchiLang] at hacc
    have hexL : ∃ L ∈ Zs, ∃ᶠ n in atTop,
        (B.run ξ n).counter = L.length ∧ 1 ≤ L.length ∧
          L[L.length - 1]? = some (B.run ξ n).state := by
      have hfin : ({ L : List S | L ∈ Zs }).Finite := Zs.finite_toSet
      have hfreq : ∃ᶠ n in atTop, ∃ L ∈ ({ L : List S | L ∈ Zs }),
          (B.run ξ n).counter = L.length ∧ 1 ≤ L.length ∧
            L[L.length - 1]? = some (B.run ξ n).state := by
        exact hacc.mono fun n hn => mem_maxLoopAccept.mp hn
      exact hfin.frequently_exists.mp hfreq
    obtain ⟨L, hL, hfreqL⟩ := hexL
    have hsub : { s : S | s ∈ L } ⊆ (A.run ξ).infOcc := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
      intro N
      obtain ⟨n₁, hn₁, hc₁, hlen₁, hlast₁⟩ := Filter.frequently_atTop.mp hfreqL N
      have hc_after : (B.run ξ (n₁ + 1)).counter = 0 := by
        have hstep_eq : B.run ξ (n₁ + 1) = maxLoopTr A Zs (B.run ξ n₁) (ξ n₁) := DA.run_succ
        have hsL₁ : (B.run ξ n₁).state ∈ L := List.mem_of_getElem? hlast₁
        rcases maxLoopTr_of_counter_pos A hZs (B.run ξ n₁) (by omega) hL hsL₁ (ξ n₁) with
            ⟨_, h0⟩ | ⟨_, hlt, _, _⟩ | ⟨_, hlt, _, _⟩
        · rw [hstep_eq]; exact h0
        · omega
        · omega
      obtain ⟨n₂, hn₂, hc₂, _, hlast₂⟩ := Filter.frequently_atTop.mp hfreqL (n₁ + 2)
      classical
      let S0 := (Finset.Icc (n₁ + 1) n₂).filter fun t => (B.run ξ t).counter = 0
      have hS0ne : S0.Nonempty := ⟨n₁ + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hc_after⟩⟩
      let m := S0.max' hS0ne
      have hmS0 := Finset.mem_filter.mp (Finset.max'_mem S0 hS0ne)
      have hm_le : m ≤ n₂ := (Finset.mem_Icc.mp hmS0.1).2
      have hm_ge : n₁ + 1 ≤ m := (Finset.mem_Icc.mp hmS0.1).1
      have hm0 : (B.run ξ m).counter = 0 := hmS0.2
      have hpos_between : ∀ t : ℕ, m < t → t ≤ n₂ → 1 ≤ (B.run ξ t).counter := by
        intro t hmt htn₂
        by_contra hlt
        have ht0 : (B.run ξ t).counter = 0 := by omega
        have htS0 : t ∈ S0 := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, htn₂⟩, ht0⟩
        have hle := Finset.le_max' S0 t htS0
        omega
      have hrunL₂ : A.run ξ n₂ ∈ L := by
        rw [← maxLoopBuchiOfLists_run_state A Zs ξ n₂]
        exact List.mem_of_getElem? hlast₂
      obtain ⟨t, hmt, htn₂, htget⟩ := visited_prefix_of_pos_counter A hZs ξ hm0 n₂ hm_le
        hpos_between L hL hrunL₂ k (by change k < (B.run ξ n₂).counter; omega)
      rw [List.getElem?_eq_getElem hk] at htget
      exact ⟨t, by omega, (Option.some.inj htget).symm⟩
    have hinf_loop : (A.run ξ).infOcc ∈ loopSet A := mem_loopSet.mpr ⟨ξ, rfl⟩
    have hL_max := mem_sccSet_iff_maximal.mp (hscc L hL)
    have heq : (A.run ξ).infOcc = { s : S | s ∈ L } :=
      Set.Subset.antisymm (hL_max.2 hinf_loop hsub) hsub
    rw [heq]
    exact ((hcov _).mpr ⟨L, hL, rfl⟩).1
  · intro hT
    have hmem : (A.run ξ).infOcc ∈ T ∩ loopSet A := ⟨hT, mem_loopSet.mpr ⟨ξ, rfl⟩⟩
    obtain ⟨L, hL, hLeq⟩ := (hcov _).mp hmem
    by_contra hnot
    rw [mem_buchiLang] at hnot
    rw [Filter.not_frequently] at hnot
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hnot
    obtain ⟨N₂, hN₂⟩ := eventually_run_mem_infOcc A ξ
    let N := max N₁ N₂
    have hstay : ∀ n ≥ N, A.run ξ n ∈ L := fun n hn => by
      have h := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
      rwa [← hLeq] at h
    have hlt : ∀ n ≥ N, (B.run ξ n).counter < L.length := by
      intro n hn
      have hvalid := (B.run ξ n).valid
      have hst : (B.run ξ n).state = A.run ξ n := maxLoopBuchiOfLists_run_state A Zs ξ n
      rcases hvalid with hc0 | ⟨M, hM, hsM, _, hle⟩
      · have hpos := List.length_pos_of_ne_nil (hZs.1 L hL).1
        omega
      · have hML : M = L := validLoopList_eq_of_mem hZs hM hL (hst ▸ hsM) (hstay n hn)
        rw [hML] at hle
        by_contra hge
        have heq : (B.run ξ n).counter = L.length := by omega
        exact hN₁ n (le_trans (le_max_left N₁ N₂) hn)
          (mem_accept_of_counter_eq_length A hZs ξ n L hL (hstay n hn) heq)
    classical
    have hex_bound : ∃ j : ℕ, (∃ n ≥ N, (B.run ξ n).counter = j) ∧
        ∀ n ≥ N, (B.run ξ n).counter ≤ j := by
      let vals : Finset ℕ := (Finset.range L.length).filter fun j =>
        ∃ n ≥ N, (B.run ξ n).counter = j
      have hne : vals.Nonempty := ⟨(B.run ξ N).counter, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hlt N le_rfl), N, le_rfl, rfl⟩⟩
      refine ⟨vals.max' hne, (Finset.mem_filter.mp (Finset.max'_mem vals hne)).2, fun n hn => ?_⟩
      exact Finset.le_max' vals _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hlt n hn), n, hn, rfl⟩)
    obtain ⟨jMax, ⟨n₀, hn₀, hc₀⟩, hjMax⟩ := hex_bound
    have hjlt : jMax < L.length := hc₀ ▸ hlt n₀ hn₀
    have hconst : ∀ d : ℕ, (B.run ξ (n₀ + d)).counter = jMax := by
      intro d
      induction d with
      | zero => simpa using hc₀
      | succ d ih =>
        have hle := hjMax (n₀ + (d + 1)) (by omega)
        by_cases hj0 : jMax = 0
        · omega
        · have hstep_eq : B.run ξ (n₀ + (d + 1)) = maxLoopTr A Zs (B.run ξ (n₀ + d)) (ξ (n₀ + d)) :=
            DA.run_succ
          have hst_d : (B.run ξ (n₀ + d)).state = A.run ξ (n₀ + d) :=
            maxLoopBuchiOfLists_run_state A Zs ξ (n₀ + d)
          have hst_next : A.tr (B.run ξ (n₀ + d)).state (ξ (n₀ + d)) = A.run ξ (n₀ + (d + 1)) := by
            rw [hst_d, ← Nat.add_assoc, DA.run_succ]
          rcases maxLoopTr_of_counter_pos A hZs (B.run ξ (n₀ + d)) (by omega) hL
              (hst_d.symm ▸ hstay (n₀ + d) (by omega)) (ξ (n₀ + d)) with
              ⟨hnotc, _⟩ | ⟨_, _, _, hinc⟩ | ⟨_, _, _, hsame⟩
          · exact absurd ⟨hst_next.symm ▸ hstay (n₀ + (d + 1)) (by omega), by omega⟩ hnotc
          · rw [← hstep_eq] at hinc; omega
          · rw [← hstep_eq] at hsame; omega
    have hz_mem : L[jMax]'hjlt ∈ (A.run ξ).infOcc := by
      rw [← hLeq]
      exact List.getElem_mem hjlt
    obtain ⟨m, hm, hm_eq⟩ := Filter.frequently_atTop.mp hz_mem (n₀ + 1)
    have hprev : (B.run ξ (m - 1)).counter = jMax := by
      have heq : m - 1 = n₀ + (m - 1 - n₀) := by omega
      rw [heq]; exact hconst (m - 1 - n₀)
    have hstep_eq : B.run ξ m = maxLoopTr A Zs (B.run ξ (m - 1)) (ξ (m - 1)) := by
      have hm_succ : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_succ]
      exact DA.run_succ
    have hst_prev : (B.run ξ (m - 1)).state = A.run ξ (m - 1) :=
      maxLoopBuchiOfLists_run_state A Zs ξ (m - 1)
    have hst_m : A.tr (B.run ξ (m - 1)).state (ξ (m - 1)) = L[jMax]'hjlt := by
      have hm_succ : m = (m - 1) + 1 := by omega
      rw [hst_prev, ← DA.run_succ, ← hm_succ, hm_eq]
    have hcm : (B.run ξ m).counter ≤ jMax := hjMax m (by omega)
    by_cases hj0 : jMax = 0
    · rcases maxLoopTr_of_counter_zero A (B.run ξ (m - 1)) (hprev.trans hj0) (ξ (m - 1)) with
          ⟨_, hno⟩ | ⟨h1, _⟩
      · refine hno L hL ?_
        rw [hst_m, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 1
        simp [hj0]
      · rw [← hstep_eq] at h1; omega
    · rcases maxLoopTr_of_counter_pos A hZs (B.run ξ (m - 1)) (by omega) hL
          (hst_prev.symm ▸ hstay (m - 1) (by omega)) (ξ (m - 1)) with
          ⟨hnotc, _⟩ | ⟨_, _, _, hinc⟩ | ⟨_, _, hne, _⟩
      · exact absurd ⟨hst_m.symm ▸ List.getElem_mem hjlt, by omega⟩ hnotc
      · rw [← hstep_eq] at hinc; omega
      · refine hne ?_
        rw [hprev, hst_m, List.getElem?_eq_getElem hjlt]

/-- **Theorem 9 (`th.maxloop`)**: Let `A = (X; S; s₀; δ)` be a finite deterministic automaton
and `T ⊆ 2^S` a table all of whose loops are maximal (`T ∩ LOOP_A ⊆ SCC_A`). Then there is a
deterministic Büchi automaton `(A', T')` with at most `|S| + |S|²` (hence `≤ 2 |S|²`, i.e.,
`O(|S|²)`) states such that `L(A, T) = L(A', T')`. -/
theorem exists_buchi_of_maximal_loops [Fintype S] (A : DA S X) (T : Set (Set S))
    (hmax : T ∩ loopSet A ⊆ sccSet A) :
    ∃ (S' : Type u) (inst : Fintype S') (B : DA.Buchi S' X),
      @Fintype.card S' inst ≤ Fintype.card S + Fintype.card S ^ 2 ∧
      @Fintype.card S' inst ≤ 2 * Fintype.card S ^ 2 ∧
      ωAcceptor.language B = mullerLang A T := by
  classical
  let finComps : Finset (Finset S) :=
    Finset.univ.filter fun Z => (Z : Set S) ∈ T ∩ loopSet A
  let Zs : List (List S) := finComps.toList.map Finset.toList
  have hZs : ValidLoopList Zs := by
    refine ⟨fun L hL => ?_, ?_⟩
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hL
      have hZmem : (Z : Set S) ∈ T ∩ loopSet A :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp hZ)).2
      obtain ⟨s, hs⟩ := mem_loopSet_nonempty hZmem.2
      refine ⟨fun hnil => ?_, Finset.nodup_toList Z⟩
      have hmem : s ∈ Z.toList := Finset.mem_toList.mpr hs
      rw [hnil] at hmem
      cases hmem
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList finComps).imp_of_mem fun {Z₁ Z₂} h₁ h₂ hne s hs₁ hs₂ => ?_
      have hZ₁ := hmax (Finset.mem_filter.mp (Finset.mem_toList.mp h₁)).2
      have hZ₂ := hmax (Finset.mem_filter.mp (Finset.mem_toList.mp h₂)).2
      have hsetne : (Z₁ : Set S) ≠ (Z₂ : Set S) := fun h => hne (Finset.coe_injective h)
      exact Set.disjoint_left.mp (disjoint_of_mem_sccSet_ne hZ₁ hZ₂ hsetne)
        (Finset.mem_toList.mp hs₁) (Finset.mem_toList.mp hs₂)
  have hscc : ∀ L ∈ Zs, { s : S | s ∈ L } ∈ sccSet A := by
    intro L hL
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hL
    have heq : { s : S | s ∈ Z.toList } = (Z : Set S) := by
      ext s; simp
    rw [heq]
    exact hmax (Finset.mem_filter.mp (Finset.mem_toList.mp hZ)).2
  have hcov : ∀ Z : Set S, Z ∈ T ∩ loopSet A ↔ ∃ L ∈ Zs, { s : S | s ∈ L } = Z := by
    intro Z
    constructor
    · intro hZ
      let Zf : Finset S := (Set.toFinite Z).toFinset
      have hZf_eq : (Zf : Set S) = Z := Set.Finite.coe_toFinset _
      refine ⟨Zf.toList, List.mem_map.mpr ⟨Zf, Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZf_eq ▸ hZ⟩), rfl⟩, ?_⟩
      ext s
      simp [Zf]
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨Z', hZ', rfl⟩ := List.mem_map.mp hL
      have heq : { s : S | s ∈ Z'.toList } = (Z' : Set S) := by ext s; simp
      rw [heq]
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hZ')).2
  obtain ⟨inst, hcard⟩ := finite_and_card_maxLoopState_le hZs
  have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hcard2 : @Fintype.card (MaxLoopState S Zs) inst ≤ 2 * Fintype.card S ^ 2 := by
    have hle : Fintype.card S ≤ Fintype.card S ^ 2 := by nlinarith
    omega
  exact ⟨MaxLoopState S Zs, inst, maxLoopBuchiOfLists A Zs, hcard, hcard2,
    buchiLang_maxLoopBuchiOfLists A T hZs hscc hcov⟩

/-! ### Section 2.3: Definition 2 (`def.ABaire`), Theorem 7 & Corollary 8 -/

/-- **Definition 2 (`def.ABaire`, Automatic Baire property)**: A subset `F ⊆ X^ω` fulfils the
*Automatic Baire property* if there are a regular and open `ω`-language `E` and a regular
meagre `ω`-language `F'` such that `F Δ E ⊆ F'`. -/
def HasAutomaticBaireProperty (F : ωLanguage X) : Prop :=
  ∃ E F' : ωLanguage X,
    IsMullerRegular E ∧ IsOpen E.toSet ∧
    IsMullerRegular F' ∧ IsMeagre F'.toSet ∧
    symmDiff F.toSet E.toSet ⊆ F'.toSet

/-- The automatic Baire property implies the ordinary Baire property. -/
theorem HasAutomaticBaireProperty.hasBaireProperty {F : ωLanguage X}
    (h : HasAutomaticBaireProperty F) : HasBaireProperty F := by
  obtain ⟨E, F', -, hEopen, -, hF'm, hsub⟩ := h
  exact hasBaireProperty_iff.mpr ⟨E, hEopen, hF'm.mono hsub⟩

/-- The open approximation table `⋃_{Z ∈ T ∩ SCC_A^t} 2^Z` used in Theorem 7 (`th.finkel`). -/
def openTable (A : DA S X) (T : Set (Set S)) : Set (Set S) :=
  ⋃ Z ∈ T ∩ terminalSccSet A, Set.powerset Z

theorem mem_openTable {A : DA S X} {T : Set (Set S)} {Y : Set S} :
    Y ∈ openTable A T ↔ ∃ Z ∈ T ∩ terminalSccSet A, Y ⊆ Z := by
  simp only [openTable, Set.mem_iUnion, Set.mem_powerset_iff, exists_prop]

/-- Core table identity from the proof of Theorem 7 (lines 348–364):
`T Δ openTable A T ⊆ (SCC_A^t)ᶜ`. -/
theorem symmDiff_openTable_subset [Finite S] (A : DA S X) (T : Set (Set S)) :
    symmDiff T (openTable A T) ⊆ (terminalSccSet A)ᶜ := by
  intro Y hY ht
  rcases hY with ⟨hYT, hYnot⟩ | ⟨hYopen, hYnotT⟩
  · exact hYnot (Set.mem_biUnion ⟨hYT, ht⟩ (Set.mem_powerset (Set.Subset.refl Y)))
  · obtain ⟨Z, ⟨hZT, hZt⟩, hYZ⟩ := Set.mem_iUnion₂.mp hYopen
    have ht_scc : Y ∈ sccSet A := (mem_terminalSccSet.mp ht).1
    have hZt_scc : Z ∈ sccSet A := (mem_terminalSccSet.mp hZt).1
    have hYeq : Y = Z := by
      by_contra hne
      have hdisj := disjoint_of_mem_sccSet_ne ht_scc hZt_scc hne
      obtain ⟨s, hs⟩ := mem_loopSet_nonempty (mem_sccSet.mp ht_scc).1
      exact Set.disjoint_left.mp hdisj hs (hYZ hs)
    exact hYnotT (hYeq ▸ hZT)

/-- The open approximation `L(A, openTable A T)` is open in Cantor space. -/
theorem isOpen_mullerLang_openTable [Finite S] (A : DA S X) (T : Set (Set S)) :
    IsOpen (mullerLang A (openTable A T)).toSet := by
  have heq : (mullerLang A (openTable A T)).toSet =
      ⋃ Z ∈ T ∩ terminalSccSet A, (mullerLang A (Set.powerset Z)).toSet := by
    ext ξ
    simp only [← mem_def, mem_mullerLang, openTable, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact isOpen_biUnion fun Z hZ => isOpen_mullerLang_powerset_terminalScc hZ.2

/-- The symmetric-difference error `L(A, (SCC_A^t)ᶜ)` is meagre and `Σ₂`. -/
theorem isMeagre_and_isSigma2_mullerLang_compl_terminalScc [Finite S] [Countable X] [Inhabited X]
    (A : DA S X) :
    IsMeagre (mullerLang A (terminalSccSet A)ᶜ).toSet ∧
      IsSigma2 (mullerLang A (terminalSccSet A)ᶜ).toSet := by
  refine ⟨isMeagre_mullerLang_of_disjoint_terminalScc disjoint_compl_left, ?_⟩
  have _ : Fintype S := Fintype.ofFinite S
  have hmax : terminalSccSet A ∩ loopSet A ⊆ sccSet A :=
    fun Z hZ => (mem_terminalSccSet.mp hZ.1).1
  obtain ⟨S', _, B, -, -, hBeq⟩ := exists_buchi_of_maximal_loops A (terminalSccSet A) hmax
  have hpi : IsPi2 (mullerLang A (terminalSccSet A)).toSet := by
    rw [← hBeq, ← buchiLang_eq]
    exact isPi2_buchiLang B.toDA B.accept
  have hcompl : (mullerLang A (terminalSccSet A)ᶜ).toSet =
      (mullerLang A (terminalSccSet A)).toSetᶜ := by
    rw [← mullerLang_compl]
    rfl
  rw [hcompl, ← isPi2_compl_iff, compl_compl]
  exact hpi

/-- **Theorem 7 (`th.finkel`, Finkel 2020/2021; Staiger's explicit proof)**:
Every regular `ω`-language fulfils the Automatic Baire property. -/
theorem isMullerRegular_hasAutomaticBaireProperty [Countable X] [Inhabited X]
    {F : ωLanguage X} (hF : IsMullerRegular F) :
    HasAutomaticBaireProperty F := by
  obtain ⟨S, _, M, rfl⟩ := isMullerRegular_iff.mp hF
  let E : ωLanguage X := mullerLang M.toDA (openTable M.toDA M.accept)
  let F' : ωLanguage X := mullerLang M.toDA (terminalSccSet M.toDA)ᶜ
  refine ⟨E, F',
    isMullerRegular_iff.mpr ⟨S, inferInstance, DA.Muller.mk M.toDA (openTable M.toDA M.accept),
      (mullerLang_eq _).symm⟩,
    isOpen_mullerLang_openTable M.toDA M.accept,
    isMullerRegular_iff.mpr ⟨S, inferInstance, DA.Muller.mk M.toDA (terminalSccSet M.toDA)ᶜ,
      (mullerLang_eq _).symm⟩,
    (isMeagre_and_isSigma2_mullerLang_compl_terminalScc M.toDA).1, ?_⟩
  rw [← mullerLang_eq M, mullerLang_symmDiff]
  have hle : mullerLang M.toDA (symmDiff M.accept (openTable M.toDA M.accept)) ≤ F' := by
    rw [mullerLang_le_iff]
    intro Z hZ
    exact ⟨symmDiff_openTable_subset M.toDA M.accept hZ.1, hZ.2⟩
  exact hle

/-- **Corollary 8 (`c.finkel`)**: If `F ⊆ X^ω` is regular, then there are regular
`E, F' ⊆ X^ω` (both Muller-regular and `Cslib.ωLanguage.IsRegular`) such that
`F Δ E ⊆ F'`, `E` is open, and `F'` is a `Σ₂`-set of first Baire category. -/
theorem exists_automaticBaire_sigma2 [Countable X] [Inhabited X]
    {F : ωLanguage X} (hF : IsMullerRegular F) :
    ∃ E F' : ωLanguage X,
      IsMullerRegular E ∧ E.IsRegular ∧ IsOpen E.toSet ∧
      IsMullerRegular F' ∧ F'.IsRegular ∧ IsSigma2 F'.toSet ∧ IsMeagre F'.toSet ∧
      symmDiff F.toSet E.toSet ⊆ F'.toSet := by
  obtain ⟨S, _, M, rfl⟩ := isMullerRegular_iff.mp hF
  let E : ωLanguage X := mullerLang M.toDA (openTable M.toDA M.accept)
  let F' : ωLanguage X := mullerLang M.toDA (terminalSccSet M.toDA)ᶜ
  have hEreg : IsMullerRegular E :=
    isMullerRegular_iff.mpr ⟨S, inferInstance, DA.Muller.mk M.toDA (openTable M.toDA M.accept),
      (mullerLang_eq _).symm⟩
  have hF'reg : IsMullerRegular F' :=
    isMullerRegular_iff.mpr ⟨S, inferInstance, DA.Muller.mk M.toDA (terminalSccSet M.toDA)ᶜ,
      (mullerLang_eq _).symm⟩
  have hm := isMeagre_and_isSigma2_mullerLang_compl_terminalScc M.toDA
  refine ⟨E, F', hEreg, hEreg.isRegular, isOpen_mullerLang_openTable M.toDA M.accept,
    hF'reg, hF'reg.isRegular, hm.2, hm.1, ?_⟩
  rw [← mullerLang_eq M, mullerLang_symmDiff]
  have hle : mullerLang M.toDA (symmDiff M.accept (openTable M.toDA M.accept)) ≤ F' := by
    rw [mullerLang_le_iff]
    intro Z hZ
    exact ⟨symmDiff_openTable_subset M.toDA M.accept hZ.1, hZ.2⟩
  exact hle

/-! ### Optimality of Corollary 8 (Section 2.3, lines 384–388) -/

/-- The regular `ω`-language `{0, 1}^* · 0^ω` over `Fin 2` (eventually constant `0`). -/
def eventuallyZeroLang : ωLanguage (Fin 2) :=
  ωLanguage.ofSet { ξ : ωSequence (Fin 2) | ∃ N : ℕ, ∀ n ≥ N, ξ n = 0 }

/-- `{0, 1}^* · 0^ω` is Muller-regular and dense in `(Fin 2)^ω`. -/
theorem eventuallyZeroLang_isMullerRegular_and_dense :
    IsMullerRegular eventuallyZeroLang ∧ Dense eventuallyZeroLang.toSet := by
  let A : DA (Fin 2) (Fin 2) := { tr := fun _ x => x, start := 0 }
  have hrun : ∀ (ξ : ωSequence (Fin 2)) (n : ℕ), A.run ξ (n + 1) = ξ n := fun _ _ => rfl
  refine ⟨isMullerRegular_iff.mpr ⟨Fin 2, inferInstance, DA.Muller.mk A {{0}}, ?_⟩, ?_⟩
  · apply ωLanguage.mem_ext
    intro ξ
    change (A.run ξ).infOcc = {0} ↔ ∃ N : ℕ, ∀ n ≥ N, ξ n = 0
    constructor
    · intro hinf
      obtain ⟨N, hN⟩ := eventually_run_mem_infOcc A ξ
      refine ⟨N, fun n hn => ?_⟩
      have hmem := hN (n + 1) (by omega)
      rw [hinf, Set.mem_singleton_iff, hrun] at hmem
      exact hmem
    · rintro ⟨N, hN⟩
      ext s
      simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop,
        Set.mem_singleton_iff]
      constructor
      · intro hfreq
        obtain ⟨m, hm, hms⟩ := hfreq (N + 1)
        have h1 : m = (m - 1) + 1 := by omega
        rw [h1, hrun] at hms
        rw [← hms]
        exact hN (m - 1) (by omega)
      · rintro rfl M
        refine ⟨max M N + 1, by omega, ?_⟩
        rw [hrun]
        exact hN (max M N) (le_max_right M N)
  · rw [dense_iff_pref_eq_univ]
    refine Set.eq_univ_iff_forall.mpr fun w => mem_pref_iff_exists_append.mpr ?_
    refine ⟨ωSequence.const 0, ⟨w.length, fun n hn => ?_⟩⟩
    have hneq : n = w.length + (n - w.length) := by omega
    rw [hneq, get_append_right]
    rfl

/-- **Sharpness remark after Corollary 8 (lines 384–388)**: for `F = {0, 1}^* · 0^ω` over
`Fin 2`, there exist no open set `E` and meagre `Π₂`-set `F'` with `F Δ E ⊆ F'`. Thus
Corollary 8 cannot be improved from `Σ₂` to `Π₂`. -/
theorem eventuallyZero_no_pi2_automaticBaire :
    ¬ ∃ E F' : ωLanguage (Fin 2),
        IsOpen E.toSet ∧ IsPi2 F'.toSet ∧ IsMeagre F'.toSet ∧
        symmDiff eventuallyZeroLang.toSet E.toSet ⊆ F'.toSet := by
  rintro ⟨E, F', hEopen, hF'pi, hF'm, hsub⟩
  have hnd : IsNowhereDense F'.toSet := isNowhereDense_of_isPi2_isMeagre hF'pi hF'm
  have hEempty : E.toSet = ∅ := by
    by_contra hne
    obtain ⟨ξ, hξ⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff E.toSet).mp hEopen ξ hξ
    have hcyl : ξ.cylinder n ⊆ _root_.closure F'.toSet := by
      intro η hη
      rw [cylinder_eq_prepend_range] at hη
      obtain ⟨ζ, rfl⟩ := hη
      change ξ.take n ++ω ζ ∈ F'.closure
      rw [mem_closure_iff_pref]
      intro m
      let k := max m n
      let η₁ : ωSequence (Fin 2) := (ξ.take n ++ω ζ).take k ++ω ωSequence.const 1
      have hη₁_mem : η₁ ∈ F' := by
        apply hsub
        right
        refine ⟨?_, ?_⟩
        · have htake_n : η₁.take n = ξ.take n := by
            have hnk : n ≤ ((ξ.take n ++ω ζ).take k).length := by
              rw [length_take]; exact le_max_right m n
            rw [take_append_le hnk, take_take, Nat.min_eq_right (le_max_right m n),
              take_append_le (by simp), List.take_of_length_le (by simp)]
          have heq : ξ.take n ++ω η₁.drop n = η₁ := by
            rw [← htake_n, append_take_drop]
          rw [← heq]
          exact hn (η₁.drop n)
        · rintro ⟨N, hN⟩
          let t := max N ((ξ.take n ++ω ζ).take k).length
          have h1 := hN t (le_max_left _ _)
          have hteq : t = ((ξ.take n ++ω ζ).take k).length +
              (t - ((ξ.take n ++ω ζ).take k).length) := by
            have := le_max_right N ((ξ.take n ++ω ζ).take k).length
            omega
          change η₁ t = 0 at h1
          rw [hteq] at h1
          change ((ξ.take n ++ω ζ).take k ++ω ωSequence.const 1)
            (((ξ.take n ++ω ζ).take k).length + _) = 0 at h1
          rw [get_append_right] at h1
          have hconst1 : ωSequence.const (1 : Fin 2)
              (t - ((ξ.take n ++ω ζ).take k).length) = 1 := rfl
          rw [hconst1] at h1
          exact absurd h1 (by decide)
      rw [mem_pref_iff]
      refine ⟨η₁, hη₁_mem, ?_⟩
      have hmk : m ≤ k := le_max_left m n
      have hlen : ((ξ.take n ++ω ζ).take m).length = m := length_take m _
      rw [hlen, take_append_le (by rw [length_take]; exact hmk), take_take, Nat.min_eq_right hmk]
    have hint : ξ ∈ interior (_root_.closure F'.toSet) :=
      mem_interior.mpr ⟨ξ.cylinder n, hcyl, isOpen_cylinder ξ n, by simp [cylinder_def]⟩
    rw [IsNowhereDense] at hnd
    rw [hnd] at hint
    exact hint
  have hFsub : eventuallyZeroLang.toSet ⊆ F'.toSet := by
    intro ξ hξ
    apply hsub
    exact Or.inl ⟨hξ, by rw [hEempty]; exact Set.notMem_empty ξ⟩
  have hclF' : _root_.closure F'.toSet = Set.univ := by
    apply Set.eq_univ_of_subset (closure_mono hFsub)
    exact eventuallyZeroLang_isMullerRegular_and_dense.2.closure_eq
  rw [IsNowhereDense, hclF', interior_univ] at hnd
  exact (Set.univ_nonempty (α := ωSequence (Fin 2))).ne_empty hnd

end Papers.arxiv_2501_15192

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16088.Decomposition
import Papers.arxiv_2501_16088.BuchiReductions
import Mathlib.Tactic

/-!
# Safety-Liveness Decomposition for `Sup`-Automata (Table 1)

This module completes the finite-state safety-liveness decomposition across all seven value
functions listed in Table 1 (`main.tex:411-413`) by constructing the liveness component
`supLivenessComponent` for arbitrary nondeterministic `Sup`-automata `A`. Together with
`exists_safetyLiveness_decomp_valInf`, `exists_safetyLiveness_decomp_valDSum` (in
`SafetyClosure.lean`), and `exists_safetyLiveness_decomp_prefixIndep_four` (in
`Decomposition.lean`), every finite-state quantitative automaton admits a finite-state
safety-liveness decomposition `A(w) = min(SafetyCl(A)(w), C(w))` with `IsLive C`.
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q : Type*}

section SupSafetyLivenessDecomp

/-- State pair `(q, m)` tracking the current state `q` and maximum weight seen so far (if any). -/
abbrev SupPair [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q) := Q × Option A.weightSet

/-- Value bound attached to a pair `(q, m)`: `max m (topQ q)` (or `topQ q` before any step). -/
def supPairBound [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q) (topQ : Q → ℚ)
    (p : SupPair A) : ℚ :=
  match p.2 with
  | none => topQ p.1
  | some s => max s.1 (topQ p.1)

/-- One-step image of a set of `(state, maxWeightSoFar)` pairs under letter `a`. -/
noncomputable def supStepPairs [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (S : Finset (SupPair A)) (a : Sym) : Finset (SupPair A) := by
  classical
  exact S.biUnion fun p ↦
    (A.trans p.1 a).attach.image fun tr ↦
      (tr.1.2, some (updMaxWeight A p.2 tr.1.1 (A.mem_weightSet_of_trans tr.2)))

/-- Reachable `(state, maxWeightSoFar)` pairs of `A` after reading finite prefix `u`. -/
noncomputable def supReachPairs [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (u : List Sym) : Finset (SupPair A) :=
  u.foldl (supStepPairs A) {(A.init, none)}

/-- Maximum achievable `Sup`-value over a finite set `S` of `(state, maxWeightSoFar)` pairs. -/
noncomputable def supMaxBound [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (topQ : Q → ℚ) (S : Finset (SupPair A)) : ℚ := by
  classical
  exact if h : S.Nonempty then (S.image (supPairBound A topQ)).max' (h.image _) else topQ A.init

private theorem mem_supStepPairs_iff [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (S : Finset (SupPair A)) (a : Sym) (p' : SupPair A) :
    p' ∈ supStepPairs A S a ↔
      ∃ p ∈ S, ∃ (x : ℚ) (hx : (x, p'.1) ∈ A.trans p.1 a),
        p'.2 = some (updMaxWeight A p.2 x (A.mem_weightSet_of_trans hx)) := by
  classical
  rcases p' with ⟨q', m'⟩
  unfold supStepPairs
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨p, mp, hp, x, q1, htr, rfl, hm'⟩
    exact ⟨p, mp, hp, x, htr, hm'.symm⟩
  · rintro ⟨p, mp, hp, x, htr, hm'⟩
    exact ⟨p, mp, hp, x, q', htr, rfl, hm'.symm⟩

private theorem supReachPairs_nil [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q) :
    supReachPairs A [] = {(A.init, none)} := by
  unfold supReachPairs; rfl

private theorem supReachPairs_concat [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (u : List Sym) (a : Sym) :
    supReachPairs A (u ++ [a]) = supStepPairs A (supReachPairs A u) a := by
  unfold supReachPairs
  simp [List.foldl_append]

private theorem supReachPairs_nonempty [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (u : List Sym) : (supReachPairs A u).Nonempty := by
  induction u using List.reverseRecOn with
  | nil => rw [supReachPairs_nil]; exact Finset.singleton_nonempty _
  | append_singleton u a ih =>
    rw [supReachPairs_concat]
    rcases ih with ⟨p, hp⟩
    obtain ⟨⟨x, q'⟩, htr⟩ := A.total p.1 a
    exact ⟨(q', some (updMaxWeight A p.2 x (A.mem_weightSet_of_trans htr))),
      (mem_supStepPairs_iff A _ _ _).2 ⟨p, hp, x, htr, rfl⟩⟩

private theorem supTop_le_step [Finite Sym] [Finite Q] [Nonempty Sym] (A : QuantAutomaton Sym Q)
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valSup)
    {q q' : Q} {a : Sym} {x : ℚ} (htr : (x, q') ∈ A.trans q a) :
    x ≤ topQ q ∧ topQ q' ≤ topQ q := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  have h1 : (x : ℝ) ≤ (A.withInit q).topVal valSup := by
    obtain ⟨ρ'⟩ := (A.withInit q').nonempty_run (ωSequence.const a)
    let ρ : Run (A.withInit q) (a ::ω ωSequence.const a) :=
      ⟨q ::ω ρ'.states, x ::ω ρ'.weights, (A.withInit_init q).symm, fun i ↦ by
        cases i with
        | zero =>
          change (x, ρ'.states 0) ∈ (A.withInit q).trans q a
          rw [A.withInit_trans, ρ'.init_eq, A.withInit_init]; exact htr
        | succ k =>
          have h := ρ'.step k; rw [A.withInit_trans] at h; rw [A.withInit_trans]; exact h⟩
    have hxle : (x : ℝ) ≤ valSup ρ.weights :=
      get_le_valSup (fun i ↦ (ρ.weight_bounds i).2) 0
    exact le_trans hxle (le_trans ((A.withInit q).le_val_of_run (valBoundedOn_six _).2.1 ρ)
      ((A.withInit q).botVal_le_val_le_topVal (valBoundedOn_six _).2.1 _).2)
  have h2 : (A.withInit q').topVal valSup ≤ (A.withInit q).topVal valSup := by
    rw [QuantAutomaton.topVal_eq_sSup]
    refine csSup_le ⟨_, ωSequence.const a, rfl⟩ ?_
    rintro _ ⟨w', rfl⟩
    refine (A.withInit q').val_le_of_forall_run fun ρ' ↦ ?_
    let ρ : Run (A.withInit q) (a ::ω w') :=
      ⟨q ::ω ρ'.states, x ::ω ρ'.weights, (A.withInit_init q).symm, fun i ↦ by
        cases i with
        | zero =>
          change (x, ρ'.states 0) ∈ (A.withInit q).trans q a
          rw [A.withInit_trans, ρ'.init_eq, A.withInit_init]; exact htr
        | succ k =>
          have h := ρ'.step k; rw [A.withInit_trans] at h; rw [A.withInit_trans]; exact h⟩
    have hle_sup : valSup ρ'.weights ≤ valSup ρ.weights :=
      valSup_le fun i ↦ get_le_valSup (fun j ↦ (ρ.weight_bounds j).2) (i + 1)
    exact le_trans hle_sup (le_trans ((A.withInit q).le_val_of_run (valBoundedOn_six _).2.1 ρ)
      ((A.withInit q).botVal_le_val_le_topVal (valBoundedOn_six _).2.1 _).2)
  rw [← htopQ q] at h1
  rw [← htopQ q', ← htopQ q] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem supMaxBound_step_le [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (topQ : Q → ℚ)
    (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valSup)
    {S : Finset (SupPair A)} (hS : S.Nonempty) (a : Sym) :
    supMaxBound A topQ (supStepPairs A S a) ≤ supMaxBound A topQ S := by
  have hS' : (supStepPairs A S a).Nonempty := by
    rcases hS with ⟨p, hp⟩
    obtain ⟨⟨x, q'⟩, htr⟩ := A.total p.1 a
    exact ⟨(q', some (updMaxWeight A p.2 x (A.mem_weightSet_of_trans htr))),
      (mem_supStepPairs_iff A _ _ _).2 ⟨p, hp, x, htr, rfl⟩⟩
  unfold supMaxBound
  simp only [hS, hS', ↓reduceDIte]
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.1 hy with ⟨p', hp', rfl⟩
  rcases (mem_supStepPairs_iff A S a p').1 hp' with ⟨p, hp, x, htr, hm'⟩
  have hst := supTop_le_step A topQ htopQ htr
  have hle_p : supPairBound A topQ p' ≤ supPairBound A topQ p := by
    dsimp [supPairBound]
    rw [hm']; dsimp only; rw [updMaxWeight_val]
    cases hp2 : p.2 with
    | none => exact max_le hst.1 hst.2
    | some s =>
      simp only
      exact max_le (max_le (le_max_left _ _) (le_trans hst.1 (le_max_right _ _)))
        (le_trans hst.2 (le_max_right _ _))
  exact le_trans hle_p (Finset.le_max' _ _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))

/-- State space for the `Sup`-automaton liveness component (`none` is the `topA` sink). -/
abbrev SupLiveState [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q) :=
  Option (Finset (SupPair A) × SupPair A)

/-- Liveness component for an arbitrary nondeterministic `Sup`-automaton `A`: tracks
`(supReachPairs A u, (q, m))` in `some (...)`, and permits jumping to the `topA`-sink `none`
whenever the current run's maximum weight `m'` already reaches `supMaxBound A topQ S'`. -/
noncomputable def supLivenessComponent [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (topQ : Q → ℚ) : QuantAutomaton Sym (SupLiveState A) where
  init := some ({(A.init, none)}, (A.init, none))
  trans st a := by
    classical
    match st with
    | none => exact {(topQ A.init, none)}
    | some (S, p) =>
      let S' := supStepPairs A S a
      let M' := supMaxBound A topQ S'
      let up := (A.trans p.1 a).attach.image fun tr ↦
        (tr.1.1, some (S', (tr.1.2, some (updMaxWeight A p.2 tr.1.1
          (A.mem_weightSet_of_trans tr.2)))))
      exact if ∃ tr : { t // t ∈ A.trans p.1 a },
          M' ≤ (updMaxWeight A p.2 tr.1.1 (A.mem_weightSet_of_trans tr.2)).1 then
        insert (topQ A.init, none) up
      else up
  total st a := by
    classical
    cases st with
    | none => exact ⟨(topQ A.init, none), Finset.mem_singleton_self _⟩
    | some stp =>
      rcases stp with ⟨S, p⟩
      obtain ⟨tr, htr⟩ := A.total p.1 a
      let item : ℚ × SupLiveState A :=
        (tr.1, some (supStepPairs A S a,
          (tr.2, some (updMaxWeight A p.2 tr.1 (A.mem_weightSet_of_trans htr)))))
      have hmem : item ∈ (A.trans p.1 a).attach.image fun t ↦
          (t.1.1, some (supStepPairs A S a,
            (t.1.2, some (updMaxWeight A p.2 t.1.1 (A.mem_weightSet_of_trans t.2))))) :=
        Finset.mem_image.2 ⟨⟨tr, htr⟩, Finset.mem_attach _ _, rfl⟩
      dsimp only
      split_ifs
      · exact ⟨item, Finset.mem_insert_of_mem hmem⟩
      · exact ⟨item, hmem⟩

@[simp]
private theorem supLivenessComponent_init [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (topQ : Q → ℚ) :
    (supLivenessComponent A topQ).init = some ({(A.init, none)}, (A.init, none)) := by
  unfold supLivenessComponent; rfl

private theorem mem_supLivenessComponent_trans_none [Fintype Sym] [Fintype Q]
    (A : QuantAutomaton Sym Q) (topQ : Q → ℚ) (a : Sym) (x : ℚ) (st' : SupLiveState A) :
    (x, st') ∈ (supLivenessComponent A topQ).trans none a ↔ x = topQ A.init ∧ st' = none := by
  unfold supLivenessComponent
  simp only [Finset.mem_singleton, Prod.mk.injEq]

private theorem mem_supLivenessComponent_trans_some [Fintype Sym] [Fintype Q]
    (A : QuantAutomaton Sym Q) (topQ : Q → ℚ) (S : Finset (SupPair A)) (p : SupPair A)
    (a : Sym) (x : ℚ) (st' : SupLiveState A) :
    (x, st') ∈ (supLivenessComponent A topQ).trans (some (S, p)) a ↔
      (∃ (q' : Q) (htr : (x, q') ∈ A.trans p.1 a),
        st' = some (supStepPairs A S a,
          (q', some (updMaxWeight A p.2 x (A.mem_weightSet_of_trans htr))))) ∨
      (x = topQ A.init ∧ st' = none ∧
        ∃ (y : ℚ) (q' : Q) (htr : (y, q') ∈ A.trans p.1 a),
          supMaxBound A topQ (supStepPairs A S a) ≤
            (updMaxWeight A p.2 y (A.mem_weightSet_of_trans htr)).1) := by
  classical
  unfold supLivenessComponent
  dsimp only
  split_ifs with hcond
  · rw [Finset.mem_insert, Prod.mk.injEq, Finset.mem_image]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨y, q'⟩, htr⟩, _, heq⟩)
      · right
        rcases hcond with ⟨⟨⟨y, q'⟩, htr⟩, hle⟩
        exact ⟨rfl, rfl, y, q', htr, hle⟩
      · left
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨q', htr, rfl⟩
    · rintro (⟨q', htr, rfl⟩ | ⟨rfl, rfl, _⟩)
      · right; exact ⟨⟨(x, q'), htr⟩, Finset.mem_attach _ _, rfl⟩
      · left; exact ⟨rfl, rfl⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨y, q'⟩, htr⟩, _, heq⟩
      left
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨q', htr, rfl⟩
    · rintro (⟨q', htr, rfl⟩ | ⟨_, _, y, q', htr, hle⟩)
      · exact ⟨⟨(x, q'), htr⟩, Finset.mem_attach _ _, rfl⟩
      · exact absurd ⟨⟨(y, q'), htr⟩, hle⟩ hcond

/-- Characterization of `supReachPairs A u`: `(q, m) ∈ supReachPairs A u` iff there is a valid
path `p` of `A` from `A.init` to `q` on word `u` whose running max weight equals `m`. -/
private theorem supReachPairs_spec [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (u : List Sym) (q : Q) (m : Option A.weightSet) :
    (q, m) ∈ supReachPairs A u ↔
      ∃ p : Path A, p.start = A.init ∧ p.word = u ∧ p.finish = q ∧
        (match m with
          | none => p.length = 0
          | some s => 0 < p.length ∧ (∀ i (hi : i < p.weights.length), p.weights[i]'hi ≤ s.1) ∧
              ∃ (i : ℕ) (hi : i < p.weights.length), p.weights[i]'hi = s.1) := by
  induction u using List.reverseRecOn generalizing q m with
  | nil =>
    rw [supReachPairs_nil, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨Path.nil A A.init, Path.nil_start _ _, Path.nil_word _ _, Path.nil_finish _ _, ?_⟩
      rw [← (Path.nil A A.init).word_length, Path.nil_word]; rfl
    · rintro ⟨p, hs, hw, hf, hm⟩
      have hl0 : p.length = 0 := by rw [← p.word_length, hw]; rfl
      have hfq : q = A.init := by
        rw [← hf, ← p.stateAt_length, p.stateAt_congr le_rfl (Nat.zero_le _) hl0, p.stateAt_zero,
          hs]
      cases m with
      | none => exact ⟨hfq, rfl⟩
      | some s => omega
  | append_singleton u a ih =>
    rw [supReachPairs_concat, mem_supStepPairs_iff]
    constructor
    · rintro ⟨⟨q0, m0⟩, hmem, x, htr, hm⟩
      dsimp only at htr hm
      obtain ⟨p0, h0s, h0w, h0f, h0m⟩ := (ih q0 m0).1 hmem
      let s := Path.single A htr
      let p := p0.append s (by rw [h0f, Path.single_start])
      refine ⟨p, by rw [Path.append_start, h0s], by rw [Path.append_word, h0w, Path.single_word],
        by rw [Path.append_finish, Path.single_finish], ?_⟩
      rw [hm]
      have hp_wt : p.weights = p0.weights ++ [x] := by
        simp [p, s]
      have hp_pos : 0 < p.length := by rw [Path.append_length, Path.single_length]; omega
      refine ⟨hp_pos, ?_, ?_⟩
      · intro i hi
        rw [updMaxWeight_val]
        cases m0 with
        | none =>
          have hl0 : p0.weights = [] :=
            List.eq_nil_of_length_eq_zero (by rw [Path.weights_length]; exact h0m)
          have hi0 : i = 0 := by rw [hp_wt, hl0] at hi; simp at hi; omega
          subst hi0; simp [hp_wt, hl0]
        | some s0 =>
          rcases h0m with ⟨_, hle0, _⟩
          by_cases hil : i < p0.weights.length
          · have hget : p.weights[i]'hi = p0.weights[i]'hil := by
              simp only [hp_wt, List.getElem_append_left hil]
            rw [hget]; exact le_trans (hle0 i hil) (le_max_left _ _)
          · have hieq : i = p0.weights.length := by
              rw [hp_wt, List.length_append, List.length_singleton] at hi; omega
            subst hieq
            have hget : p.weights[p0.weights.length]'hi = x := by
              simp only [hp_wt, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton]
            rw [hget]; exact le_max_right _ _
      · rw [updMaxWeight_val]
        cases m0 with
        | none =>
          have hl0 : p0.weights = [] :=
            List.eq_nil_of_length_eq_zero (by rw [Path.weights_length]; exact h0m)
          refine ⟨0, by rw [hp_wt, hl0]; simp, ?_⟩
          simp [hp_wt, hl0]
        | some s0 =>
          dsimp only
          rcases h0m with ⟨_, _, j, hj, hjeq⟩
          by_cases hle : s0.1 ≤ x
          · rw [max_eq_right hle]
            refine ⟨p0.weights.length, by rw [hp_wt]; simp, ?_⟩
            simp [hp_wt]
          · rw [max_eq_left (le_of_not_ge hle)]
            refine ⟨j, by rw [hp_wt, List.length_append]; omega, ?_⟩
            simp only [hp_wt, List.getElem_append_left hj, hjeq]
    · rintro ⟨p, hs, hw, hf, hm⟩
      have hlen : p.length = u.length + 1 := by rw [← p.word_length, hw, List.length_append]; simp
      have hu_le : u.length ≤ p.length := by omega
      let p0 := p.take u.length hu_le
      have hp0_w : p0.word = u := by
        apply List.ext_getElem
        · rw [p0.word_length, Path.take_length]
        · intro i hi1 hi2
          rw [p.take_word_getElem u.length hu_le i hi1]
          simp [hw, List.getElem_append_left hi2]
      let d := p.drop u.length hu_le
      have hd_len : d.length = 1 := by rw [Path.drop_length]; omega
      have hd_pos : 0 < d.length := by omega
      have hstep := d.step_at (i := 0) hd_pos
      let x := d.weights[0]'(by rw [d.weights_length]; exact hd_pos)
      have ha_eq : d.word[0]'(by rw [d.word_length]; exact hd_pos) = a := by
        have happ : p.word = p0.word ++ d.word := by
          have := p.take_append_drop u.length hu_le
          conv_lhs => rw [← this]
          exact Path.append_word p0 d (by simp [p0, d])
        rw [hw, hp0_w] at happ
        have hd_w : d.word = [a] := List.append_cancel_left happ.symm
        simp [hd_w]
      have hd_s0 : d.stateAt 0 (le_of_lt hd_pos) = p0.finish := by
        rw [Path.stateAt_zero, Path.drop_start, Path.take_finish]
      have hd_s1 : d.stateAt 1 hd_pos = q := by
        rw [d.stateAt_congr hd_pos le_rfl hd_len.symm, Path.stateAt_length, Path.drop_finish, hf]
      rw [ha_eq, hd_s0, hd_s1] at hstep
      have hp_wt : p.weights = p0.weights ++ [x] := by
        have happ : p.weights = p0.weights ++ d.weights := by
          have := p.take_append_drop u.length hu_le
          conv_lhs => rw [← this]
          exact Path.append_weights p0 d (by simp [p0, d])
        have hdw : d.weights = [x] := by
          apply List.ext_getElem
          · rw [d.weights_length, hd_len]; rfl
          · intro j hj1 _; have hj0 : j = 0 := by rw [d.weights_length, hd_len] at hj1; omega
            subst hj0; rfl
        rw [happ, hdw]
      cases m with
      | none => omega
      | some s =>
        rcases hm with ⟨_, hle, idx, hidx, hidx_eq⟩
        by_cases hu0 : u.length = 0
        · have hp0l : p0.length = 0 := by rw [Path.take_length, hu0]
          have hm0 : (p0.finish, none) ∈ supReachPairs A u :=
            (ih p0.finish none).2 ⟨p0, by rw [Path.take_start, hs], hp0_w, rfl, hp0l⟩
          refine ⟨(p0.finish, none), hm0, x, hstep, ?_⟩
          dsimp only; congr 1; apply Subtype.ext; rw [updMaxWeight_val]
          have hp0w : p0.weights = [] :=
            List.eq_nil_of_length_eq_zero (by rw [Path.weights_length, hp0l])
          have hidx0 : idx = 0 := by rw [hp_wt, hp0w] at hidx; simp at hidx; omega
          subst hidx0
          simpa [hp_wt, hp0w] using hidx_eq.symm
        · have hp0_pos : 0 < p0.length := by rw [Path.take_length]; omega
          let T : Finset ℚ := p0.weights.toFinset
          have hTne : T.Nonempty := by
            refine ⟨p0.weights[0]'(by rw [p0.weights_length]; exact hp0_pos),
              List.mem_toFinset.2 (List.getElem_mem _)⟩
          let r0 : ℚ := T.max' hTne
          have hr0_mem_list : r0 ∈ p0.weights := List.mem_toFinset.1 (Finset.max'_mem T hTne)
          obtain ⟨j0, hj0, hj0_eq⟩ := List.mem_iff_getElem.1 hr0_mem_list
          have hr0_wt : r0 ∈ A.weightSet := by
            have hj0' : j0 < p0.length := by rw [← p0.weights_length]; exact hj0
            rw [← hj0_eq]
            exact A.mem_weightSet_of_trans (p0.step_at hj0')
          have hm0 : (p0.finish, some ⟨r0, hr0_wt⟩) ∈ supReachPairs A u :=
            (ih p0.finish (some ⟨r0, hr0_wt⟩)).2
              ⟨p0, by rw [Path.take_start, hs], hp0_w, rfl, hp0_pos,
                fun i hi ↦ Finset.le_max' T _ (List.mem_toFinset.2 (List.getElem_mem hi)),
                j0, hj0, hj0_eq⟩
          refine ⟨(p0.finish, some ⟨r0, hr0_wt⟩), hm0, x, hstep, ?_⟩
          dsimp only; congr 1; apply Subtype.ext; rw [updMaxWeight_val]
          apply le_antisymm
          · by_cases hil : idx < p0.weights.length
            · have h1 : s.1 = p0.weights[idx]'hil := by
                rw [← hidx_eq]; simp only [hp_wt, List.getElem_append_left hil]
              rw [h1]
              exact le_trans (Finset.le_max' T _ (List.mem_toFinset.2 (List.getElem_mem hil)))
                (le_max_left _ _)
            · have hieq : idx = p0.weights.length := by
                rw [hp_wt, List.length_append, List.length_singleton] at hidx; omega
              subst hieq
              have h1 : s.1 = x := by
                rw [← hidx_eq]
                simp only [hp_wt, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_singleton]
              rw [h1]; exact le_max_right _ _
          · refine max_le ?_ ?_
            · have h1 := hle j0 (by rw [hp_wt, List.length_append]; omega)
              simpa [hp_wt, List.getElem_append_left hj0, hj0_eq] using h1
            · have h1 := hle p0.weights.length (by rw [hp_wt]; simp)
              simpa [hp_wt] using h1

/-- Safety-liveness decomposition for arbitrary nondeterministic `Sup`-automata (`Table 1`,
`main.tex:411-413`): `supSafetyClosureAut A topQ` (under `valInf`) expresses the safety closure of
`A` (under `valSup`), `supLivenessComponent A topQ` (under `valSup`) is quantitatively live, and
`A(w) = min(SafetyCl(A)(w), C(w))` for every word `w`. -/
theorem exists_safetyLiveness_decomp_valSup [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ (topQ : Q → ℚ),
      (∀ w, (supSafetyClosureAut A topQ).val valInf w = realSafetyClosure (A.val valSup) w) ∧
      (∀ w, A.val valSup w =
        min ((supSafetyClosureAut A topQ).val valInf w)
          ((supLivenessComponent A topQ).val valSup w)) ∧
      IsLive ((supLivenessComponent A topQ).toProperty valSup
        (valBoundedOn_six (supLivenessComponent A topQ)).2.1) := by
  classical
  let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.1.choose
  have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valSup :=
    fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.1.choose_spec.symm
  let C := supLivenessComponent A topQ
  have hbA := (valBoundedOn_six A).2.1
  have hbC := (valBoundedOn_six C).2.1
  have hB := supSafetyClosureAut_val_eq A topQ htopQ
  have htopA : (topQ A.init : ℝ) = A.topVal valSup := by
    rw [htopQ A.init, A.withInit_self]
  -- Key identity: `supMaxBound A topQ (supReachPairs A u) = ⨆ w', A.val valSup (u ++ω w')`
  have hbound_eq : ∀ u : List Sym,
      (supMaxBound A topQ (supReachPairs A u) : ℝ) =
        ⨆ w' : ωSequence Sym, A.val valSup (u ++ω w') := fun u ↦ by
    have hSne := supReachPairs_nonempty A u
    unfold supMaxBound
    simp only [hSne, ↓reduceDIte]
    have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val valSup (u ++ω w')) :=
      ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
    apply le_antisymm
    · obtain ⟨⟨q, m⟩, hmem, hmax⟩ := Finset.mem_image.1
        (Finset.max'_mem ((supReachPairs A u).image (supPairBound A topQ)) (hSne.image _))
      rw [← hmax]
      obtain ⟨p, hs, hw, hf, hm⟩ := (supReachPairs_spec A u q m).1 hmem
      obtain ⟨wTail, _, hwTail⟩ := exists_ultimatelyPeriodic_topVal_valSup (A.withInit q)
      obtain ⟨ρTail, hρTail, _⟩ := (val_attained_basic (A.withInit q) wTail).2.1
      let ρTail' : Run (A.withInit p.finish) wTail :=
        ⟨ρTail.states, ρTail.weights,
          by rw [A.withInit_init, hf]; exact ρTail.init_eq.trans (A.withInit_init q),
          fun i ↦ by
            have h := ρTail.step i
            rwa [A.withInit_trans, ← A.withInit_trans (q := p.finish)] at h⟩
      let ρA := appendPathRun p hs ρTail'
      have hw_tot : p.word ++ω wTail = u ++ω wTail := by rw [hw]
      let ρA' : Run A (u ++ω wTail) := ⟨ρA.states, ρA.weights, ρA.init_eq, fun i ↦ by
        have h := ρA.step i
        rwa [show (p.word ++ω wTail) i = (u ++ω wTail) i from congrArg (fun s ↦ s i) hw_tot] at h⟩
      have hval_ge_tail : (topQ q : ℝ) ≤ valSup ρA'.weights := by
        rw [htopQ q, ← hwTail, ← hρTail]
        refine valSup_le fun i ↦ ?_
        have h1 : (ρA'.weights (i + p.length) : ℝ) = (ρTail.weights i : ℝ) := by
          have hd := congrArg (fun s : ωSequence ℚ ↦ s i) (appendPathRun_weights_drop p hs ρTail')
          exact_mod_cast hd
        rw [← h1]
        exact get_le_valSup (fun j ↦ (ρA'.weight_bounds j).2) (i + p.length)
      have hge : (supPairBound A topQ (q, m) : ℝ) ≤ valSup ρA'.weights := by
        dsimp [supPairBound]
        cases m with
        | none => exact hval_ge_tail
        | some s =>
          push_cast
          refine max_le ?_ hval_ge_tail
          rcases hm with ⟨_, _, idx, hidx, hidx_eq⟩
          have hidx' : idx < p.length := by rw [← p.weights_length]; exact hidx
          have hget : ρA'.weights idx = s.1 := by
            have h1 := appendPathRun_weights_lt p hs ρTail' hidx'
            exact h1.trans hidx_eq
          rw [← hget]
          exact get_le_valSup (fun j ↦ (ρA'.weight_bounds j).2) idx
      exact le_trans hge (le_trans (A.le_val_of_run hbA ρA') (le_ciSup hbdd wTail))
    · rw [iSup]
      refine csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩ ?_
      rintro _ ⟨w', rfl⟩
      refine A.val_le_of_forall_run fun ρ ↦ ?_
      let p := ρ.toPath 0 u.length
      have hp_s : p.start = A.init := by simp [p, ρ.init_eq]
      have hp_w : p.word = u := by
        apply List.ext_getElem
        · simp [p]
        · intro i hi1 hi2
          rw [Run.toPath_word_getElem]
          simp [appendωSequence_get_lt u w' hi2]
      have htail_le : ∀ k ≥ u.length, (ρ.weights k : ℝ) ≤ (topQ p.finish : ℝ) := fun k hk ↦ by
        let ρt : Run (A.withInit p.finish) w' :=
          ⟨ρ.states.drop u.length, ρ.weights.drop u.length,
            by
              rw [A.withInit_init]
              change ρ.states (0 + u.length) = p.finish
              simp [p],
            fun i ↦ by
              rw [A.withInit_trans]
              have h := ρ.step (i + u.length)
              have hw' : (u ++ω w') (i + u.length) = w' i := by
                rw [appendωSequence_get_ge u w' (Nat.le_add_left _ _), Nat.add_sub_cancel]
              rwa [hw', show i + u.length + 1 = (i + 1) + u.length from by omega] at h⟩
        rw [htopQ p.finish]
        have hk1 : ρ.weights k = ρt.weights (k - u.length) := by
          change ρ.weights k = ρ.weights ((k - u.length) + u.length)
          congr 1; omega
        rw [hk1]
        exact le_trans (get_le_valSup (fun j ↦ (ρt.weight_bounds j).2) (k - u.length))
          (le_trans ((A.withInit p.finish).le_val_of_run (valBoundedOn_six _).2.1 ρt)
            ((A.withInit p.finish).botVal_le_val_le_topVal (valBoundedOn_six _).2.1 _).2)
      by_cases hu0 : u.length = 0
      · have hm : (p.finish, none) ∈ supReachPairs A u :=
          (supReachPairs_spec A u p.finish none).2 ⟨p, hp_s, hp_w, rfl, by simp [p, hu0]⟩
        refine valSup_le fun k ↦ le_trans (htail_le k (by omega)) ?_
        have h1 : supPairBound A topQ (p.finish, none) ≤
            ((supReachPairs A u).image (supPairBound A topQ)).max' (hSne.image _) :=
          Finset.le_max' _ _ (Finset.mem_image.2 ⟨(p.finish, none), hm, rfl⟩)
        exact_mod_cast h1
      · have hp_pos : 0 < p.length := by simp [p]; omega
        let T : Finset ℚ := p.weights.toFinset
        have hTne : T.Nonempty := ⟨p.weights[0]'(by rw [p.weights_length]; exact hp_pos),
          List.mem_toFinset.2 (List.getElem_mem _)⟩
        let r0 := T.max' hTne
        obtain ⟨j0, hj0, hj0_eq⟩ :=
          List.mem_iff_getElem.1 (List.mem_toFinset.1 (Finset.max'_mem T hTne))
        have hr0_wt : r0 ∈ A.weightSet := by
          dsimp [r0]; rw [← hj0_eq]
          exact A.mem_weightSet_of_trans (p.step_at (by rw [← p.weights_length]; exact hj0))
        have hm : (p.finish, some ⟨r0, hr0_wt⟩) ∈ supReachPairs A u :=
          (supReachPairs_spec A u p.finish (some ⟨r0, hr0_wt⟩)).2 ⟨p, hp_s, hp_w, rfl, hp_pos,
            fun i hi ↦ Finset.le_max' T _ (List.mem_toFinset.2 (List.getElem_mem hi)),
            j0, hj0, hj0_eq⟩
        have hpair_le : (supPairBound A topQ (p.finish, some ⟨r0, hr0_wt⟩) : ℝ) ≤
            ((supReachPairs A u).image (supPairBound A topQ)).max' (hSne.image _) := by
          have h1 : supPairBound A topQ (p.finish, some ⟨r0, hr0_wt⟩) ≤
              ((supReachPairs A u).image (supPairBound A topQ)).max' (hSne.image _) :=
            Finset.le_max' ((supReachPairs A u).image (supPairBound A topQ)) _
              (Finset.mem_image.2 ⟨(p.finish, some ⟨r0, hr0_wt⟩), hm, rfl⟩)
          exact_mod_cast h1
        refine valSup_le fun k ↦ le_trans ?_ hpair_le
        dsimp [supPairBound]; push_cast
        by_cases hk : k < u.length
        · refine le_trans ?_ (le_max_left _ _)
          have hk' : k < p.weights.length := by
            rw [p.weights_length, Run.toPath_length]
            exact hk
          have hget : p.weights[k]'hk' = ρ.weights k := by
            simpa [p] using Run.toPath_weights_getElem ρ 0 u.length k hk'
          rw [← hget]
          exact_mod_cast Finset.le_max' T _ (List.mem_toFinset.2 (List.getElem_mem _))
        · exact le_trans (htail_le k (not_lt.1 hk)) (le_max_right _ _)
  -- Lift every run of `A` into `C` (`A ≤ C`)
  have hAleC : ∀ w, A.val valSup w ≤ C.val valSup w := fun w ↦ by
    refine A.val_le_of_forall_run fun ρA ↦ ?_
    let mRun : ℕ → Option A.weightSet := fun k ↦
      Nat.rec none (fun i m ↦ some (updMaxWeight A m (ρA.weights i)
        (A.mem_weightSet_of_trans (ρA.step i)))) k
    let ρC : Run C w :=
      ⟨⟨fun k ↦ some (supReachPairs A (w.take k), (ρA.states k, mRun k))⟩, ρA.weights,
        by
          change some (supReachPairs A (w.take 0), (ρA.states 0, none)) = C.init
          rw [supLivenessComponent_init, ρA.init_eq]; simp [supReachPairs_nil],
        fun k ↦ by
          change (ρA.weights k, some (supReachPairs A (w.take (k + 1)),
            (ρA.states (k + 1), mRun (k + 1)))) ∈
            C.trans (some (supReachPairs A (w.take k), (ρA.states k, mRun k))) (w k)
          rw [mem_supLivenessComponent_trans_some]
          left
          refine ⟨ρA.states (k + 1), ρA.step k, ?_⟩
          rw [take_succ_eq_append, supReachPairs_concat]⟩
    exact C.le_val_of_run hbC ρC
  -- Every reachable transition of `A` has weight `≤ topQ A.init`
  have hC_le_top : ∀ w, C.val valSup w ≤ (topQ A.init : ℝ) := fun w ↦ by
    refine C.val_le_of_forall_run fun ρ ↦ ?_
    have hreach_some : ∀ k S p, ρ.states k = some (S, p) → A.Reachable p.1 := by
      intro k
      induction k with
      | zero =>
        intro S p h0
        have heq := h0.symm.trans ρ.init_eq
        rw [supLivenessComponent_init] at heq
        have hp : p.1 = A.init := congrArg (fun x ↦ x.2.1) (Option.some.inj heq)
        rw [hp]; exact A.reachable_init
      | succ t ih =>
        intro S p hst
        cases ht : ρ.states t with
        | none =>
          have htr := ρ.step t; rw [ht, hst, mem_supLivenessComponent_trans_none] at htr
          exact absurd htr.2 (Option.some_ne_none _)
        | some stp =>
          have htr := ρ.step t; rw [ht, hst, mem_supLivenessComponent_trans_some] at htr
          rcases htr with ⟨q', htrA, hseq⟩ | ⟨_, hno, _⟩
          · have hq' : p.1 = q' := congrArg (fun x ↦ x.2.1) (Option.some.inj hseq)
            rw [hq']
            exact Path.single_finish A htrA ▸
              (ih stp.1 stp.2 ht).append (Path.single A htrA) (Path.single_start A htrA)
          · exact absurd hno (Option.some_ne_none _)
    refine valSup_le fun i ↦ ?_
    have htr := ρ.step i
    cases hi : ρ.states i with
    | none =>
      rw [hi, mem_supLivenessComponent_trans_none] at htr; rw [htr.1]
    | some stp =>
      rw [hi, mem_supLivenessComponent_trans_some] at htr
      rcases htr with ⟨q', htrA, _⟩ | ⟨hx, _, _⟩
      · have hreach := hreach_some i stp.1 stp.2 hi
        rcases (A.reachable_iff _).1 hreach with ⟨p0, h0s, h0f⟩
        obtain ⟨ρ'⟩ := (A.withInit q').nonempty_run (ωSequence.const (w i))
        let ρ1 : Run (A.withInit p0.finish) (w i ::ω ωSequence.const (w i)) :=
          ⟨p0.finish ::ω ρ'.states, ρ.weights i ::ω ρ'.weights, (A.withInit_init _).symm, fun j ↦ by
            cases j with
            | zero =>
              change (ρ.weights i, ρ'.states 0) ∈ (A.withInit p0.finish).trans p0.finish (w i)
              rw [A.withInit_trans, ρ'.init_eq, A.withInit_init, h0f]; exact htrA
            | succ m =>
              have h := ρ'.step m; rw [A.withInit_trans] at h ⊢; exact h⟩
        let ρtot := appendPathRun p0 h0s ρ1
        have hget : ρtot.weights p0.length = ρ.weights i := by
          have h := congrArg (fun s : ωSequence ℚ ↦ s 0) (appendPathRun_weights_drop p0 h0s ρ1)
          change (appendPathRun p0 h0s ρ1).weights (0 + p0.length) = ρ1.weights 0 at h
          rw [zero_add] at h
          exact h
        rw [htopA, ← hget]
        exact le_trans (get_le_valSup (fun j ↦ (ρtot.weight_bounds j).2) p0.length)
          (le_trans (A.le_val_of_run hbA ρtot) (A.botVal_le_val_le_topVal hbA _).2)
      · rw [hx]
  -- Decomposition: if `C` jumps to `none` on `w`, then `A.val valSup w = realSafetyClosure (A.val
  -- valSup) w`
  have hdecomp : ∀ w, A.val valSup w =
    min (realSafetyClosure (A.val valSup) w) (C.val valSup w) := by
    intro w
    have hAleSC : A.val valSup w ≤ realSafetyClosure (A.val valSup) w := by
      have h1 := le_safetyClosure (A.toProperty valSup hbA) w
      have hcoe : (A.toProperty valSup hbA w).1 ≤ (safetyClosure (A.toProperty valSup hbA) w).1 :=
        h1
      rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
      exact EReal.coe_le_coe_iff.1 hcoe
    apply le_antisymm (le_min hAleSC (hAleC w))
    by_cases hjump : ∃ ρ : Run C w, ∃ k, ρ.states k = none
    · rcases hjump with ⟨ρ, k0, hk0⟩
      let N := Nat.find (⟨k0, hk0⟩ : ∃ k, ρ.states k = none)
      have hN : ρ.states N = none := Nat.find_spec (⟨k0, hk0⟩ : ∃ k, ρ.states k = none)
      have hN_pos : 0 < N := by
        by_contra h0; have hN0 : N = 0 := by omega
        rw [hN0, ρ.init_eq, supLivenessComponent_init] at hN
        exact Option.some_ne_none _ hN
      let M := N - 1
      have hM1 : M + 1 = N := by omega
      have hsome : ∀ t ≤ M, ∃ p : SupPair A, ρ.states t = some (supReachPairs A (w.take t), p) ∧
          p ∈ supReachPairs A (w.take t) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨(A.init, none), ?_, by simp [supReachPairs_nil]⟩
          rw [ρ.init_eq, supLivenessComponent_init]; simp [supReachPairs_nil]
        | succ s ih =>
          intro hs
          obtain ⟨p, hp_st, hp_mem⟩ := ih (by omega)
          have hne : ρ.states (s + 1) ≠ none :=
            Nat.find_min (⟨k0, hk0⟩ : ∃ k, ρ.states k = none) (by omega)
          have htr := ρ.step s; rw [hp_st, mem_supLivenessComponent_trans_some] at htr
          rcases htr with ⟨q', htrA, hseq⟩ | ⟨_, hno, _⟩
          · refine ⟨(q', some (updMaxWeight A p.2 (ρ.weights s) (A.mem_weightSet_of_trans htrA))),
              by rw [hseq, take_succ_eq_append, supReachPairs_concat], ?_⟩
            rw [take_succ_eq_append, supReachPairs_concat]
            exact (mem_supStepPairs_iff A _ _ _).2 ⟨p, hp_mem, ρ.weights s, htrA, rfl⟩
          · exact absurd hno hne
      obtain ⟨pM, hpM_st, hpM_mem⟩ := hsome M le_rfl
      have htrM := ρ.step M
      rw [hpM_st, hM1, hN, mem_supLivenessComponent_trans_some] at htrM
      rcases htrM with ⟨_, _, hno⟩ | ⟨_, _, y, q', htrA, hleM⟩
      · exact False.elim (Option.some_ne_none _ hno.symm)
      · have hp'_mem : (q', some (updMaxWeight A pM.2 y (A.mem_weightSet_of_trans htrA))) ∈
            supReachPairs A (w.take N) := by
          rw [← hM1, take_succ_eq_append, supReachPairs_concat]
          exact (mem_supStepPairs_iff A _ _ _).2 ⟨pM, hpM_mem, y, htrA, rfl⟩
        obtain ⟨pathN, hNs, hNw, hNf, _, _, idx, hidx, hidx_eq⟩ :=
          (supReachPairs_spec A (w.take N) q' _).1 hp'_mem
        obtain ⟨ρtail⟩ := (A.withInit pathN.finish).nonempty_run (w.drop N)
        let ρA0 := appendPathRun pathN hNs ρtail
        have hw_eq : pathN.word ++ω w.drop N = w := by rw [hNw, take_append_drop_eq]
        let ρA : Run A w := ⟨ρA0.states, ρA0.weights, ρA0.init_eq, fun i ↦ by
          have h := ρA0.step i
          rwa [show (pathN.word ++ω w.drop N) i = w i from congrArg (fun s ↦ s i) hw_eq] at h⟩
        have hidx' : idx < pathN.length := by rw [← pathN.weights_length]; exact hidx
        have hwt_idx : ρA.weights idx = (updMaxWeight A pM.2 y (A.mem_weightSet_of_trans htrA)).1 :=
          (appendPathRun_weights_lt pathN hNs ρtail hidx').trans hidx_eq
        have hA_ge_M : (supMaxBound A topQ (supReachPairs A (w.take N)) : ℝ) ≤ A.val valSup w := by
          rw [← hM1, take_succ_eq_append, supReachPairs_concat]
          have hleM' :
              (supMaxBound A topQ (supStepPairs A (supReachPairs A (w.take M)) (w M)) : ℝ) ≤
                ((updMaxWeight A pM.2 y (A.mem_weightSet_of_trans htrA)).1 : ℝ) := by
            exact_mod_cast hleM
          refine le_trans hleM' ?_
          rw [← hwt_idx]
          exact le_trans (get_le_valSup (fun j ↦ (ρA.weight_bounds j).2) idx)
            (A.le_val_of_run hbA ρA)
        have hSC_le_M : realSafetyClosure (A.val valSup) w ≤
            (supMaxBound A topQ (supReachPairs A (w.take N)) : ℝ) := by
          rw [hbound_eq, realSafetyClosure_eq_iInf_iSup]
          refine ciInf_le ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ N
          have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val valSup (w.take k ++ω w'))
            :=
            ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
          exact le_trans (A.val_mem_Icc hbA _).1 (le_ciSup hbdd w)
        exact le_trans (min_le_left _ _) (le_trans hSC_le_M hA_ge_M)
    · push Not at hjump
      refine le_trans (min_le_right _ _) (C.val_le_of_forall_run fun ρ ↦ ?_)
      have hsome : ∀ k, ∃ S p, ρ.states k = some (S, p) := fun k ↦ by
        cases h : ρ.states k with
        | none => exact absurd h (hjump ρ k)
        | some sp => exact ⟨sp.1, sp.2, rfl⟩
      let qA : ℕ → Q := fun k ↦ (hsome k).choose_spec.choose.1
      have hqA_eq : ∀ k, ρ.states k =
        some ((hsome k).choose, (qA k, (hsome k).choose_spec.choose.2)) :=
        fun k ↦ (hsome k).choose_spec.choose_spec
      let ρA : Run A w :=
        ⟨⟨qA⟩, ρ.weights, by
            have h0 := (hqA_eq 0).symm.trans ρ.init_eq
            rw [supLivenessComponent_init] at h0
            exact congrArg (fun x ↦ x.2.1) (Option.some.inj h0),
          fun k ↦ by
            have htr := ρ.step k
            rw [hqA_eq k, hqA_eq (k + 1), mem_supLivenessComponent_trans_some] at htr
            rcases htr with ⟨q', htrA, hseq⟩ | ⟨_, hno, _⟩
            · have hq' : q' = qA (k + 1) := (congrArg (fun x ↦ x.2.1) (Option.some.inj hseq)).symm
              change (ρ.weights k, qA (k + 1)) ∈ A.trans (qA k) (w k)
              rwa [← hq']
            · exact absurd hno (Option.some_ne_none _)⟩
      exact A.le_val_of_run hbA ρA
  -- Liveness of `C`: from every finite prefix `u`, there is `w'` with `C(u ++ω w') = topQ A.init`
  have hC_pref_top : ∀ u : List Sym, ∃ w' : ωSequence Sym,
      C.val valSup (u ++ω w') = (topQ A.init : ℝ) := by
    intro u
    have hSne := supReachPairs_nonempty A u
    obtain ⟨⟨qOpt, mOpt⟩, hmem, hmax⟩ := Finset.mem_image.1
      (Finset.max'_mem ((supReachPairs A u).image (supPairBound A topQ)) (hSne.image _))
    have hMu : supMaxBound A topQ (supReachPairs A u) = supPairBound A topQ (qOpt, mOpt) := by
      unfold supMaxBound; simp only [hSne, ↓reduceDIte]; exact hmax.symm
    obtain ⟨p0, h0s, h0w, h0f, h0m⟩ := (supReachPairs_spec A u qOpt mOpt).1 hmem
    -- Extend `p0` by a finite path `ext` so that the final transition has `m' ≥ supMaxBound`
    let mStepOf (p : Path A) (k : ℕ) : Option A.weightSet :=
      Nat.rec none (fun i m ↦
        if hi : i < p.length then
          some (updMaxWeight A m (p.weights[i]'(by rw [p.weights_length]; exact hi))
            (A.mem_weightSet_of_trans (p.step_at hi)))
        else m) k
    have hmStep_spec : ∀ (p : Path A) (k : ℕ) (hk : k ≤ p.length),
        match mStepOf p k with
        | none => k = 0
        | some s => 0 < k ∧
            (∀ i (hi : i < k), p.weights[i]'(by rw [p.weights_length]; omega) ≤ s.1) ∧
            ∃ (i : ℕ) (hi : i < k), p.weights[i]'(by rw [p.weights_length]; omega) = s.1 := by
      intro p k
      induction k with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have ih' := ih (Nat.le_of_succ_le ht)
        have htlt : t < p.length := ht
        have hm_succ : mStepOf p (t + 1) = some (updMaxWeight A (mStepOf p t)
            (p.weights[t]'(by rw [p.weights_length]; exact htlt))
            (A.mem_weightSet_of_trans (p.step_at htlt))) := by
          dsimp [mStepOf]; simp only [htlt, ↓reduceDIte]
        rw [hm_succ]
        clear hm_succ
        refine ⟨Nat.succ_pos t, ?_, ?_⟩
        · intro i hi
          rw [updMaxWeight_val]
          generalize mStepOf p t = m0 at ih' ⊢
          cases m0 with
          | none =>
            dsimp only at ih' ⊢
            have hit : i = t := by omega
            subst hit; exact le_rfl
          | some s0 =>
            dsimp only at ih' ⊢
            by_cases hit : i < t
            · exact le_trans (ih'.2.1 i hit) (le_max_left _ _)
            · have hieq : i = t := by omega
              subst hieq; exact le_max_right _ _
        · rw [updMaxWeight_val]
          generalize mStepOf p t = m0 at ih' ⊢
          cases m0 with
          | none =>
            dsimp only at ih' ⊢
            exact ⟨t, Nat.lt_succ_self t, rfl⟩
          | some s0 =>
            dsimp only at ih' ⊢
            by_cases hle : s0.1 ≤ p.weights[t]'(by rw [p.weights_length]; exact htlt)
            · rw [max_eq_right hle]; exact ⟨t, Nat.lt_succ_self t, rfl⟩
            · rw [max_eq_left (le_of_not_ge hle)]
              rcases ih'.2.2 with ⟨j, hj, hjeq⟩
              exact ⟨j, Nat.lt_succ_of_lt hj, hjeq⟩
    have hex_ext : ∃ (p : Path A) (aLast : Sym) (xLast : ℚ) (qLast : Q)
        (htrLast : (xLast, qLast) ∈ A.trans p.finish aLast),
        p.start = A.init ∧ p.word.take u.length = u ∧ u.length ≤ p.length ∧
        supMaxBound A topQ (supReachPairs A (p.word ++ [aLast])) ≤
          (updMaxWeight A (mStepOf p p.length) xLast (A.mem_weightSet_of_trans htrLast)).1 := by
      by_cases hseen : match mOpt with | none => False | some s => topQ qOpt ≤ s.1
      · cases mOpt with
        | none => exact False.elim hseen
        | some s =>
          let a0 := Classical.arbitrary Sym
          obtain ⟨⟨x0, q0⟩, htr0⟩ := A.total qOpt a0
          have htr0' : (x0, q0) ∈ A.trans p0.finish a0 := h0f.symm ▸ htr0
          have hm_eq : mStepOf p0 p0.length = some s := by
            have hsp := hmStep_spec p0 p0.length le_rfl
            rcases h0m with ⟨hp0_pos, hle0, idx0, hidx0, hidx0_eq⟩
            cases hm : mStepOf p0 p0.length with
            | none => rw [hm] at hsp; omega
            | some s' =>
              rw [hm] at hsp
              congr 1; apply Subtype.ext; apply le_antisymm
              · rcases hsp.2.2 with ⟨j, hj, hjeq⟩
                rw [← hjeq]; exact hle0 j (by rw [p0.weights_length]; exact hj)
              · rw [← hidx0_eq]; exact hsp.2.1 idx0 (by rw [← p0.weights_length]; exact hidx0)
          refine ⟨p0, a0, x0, q0, htr0', h0s, by rw [h0w, List.take_length],
            by rw [← p0.word_length, h0w], ?_⟩
          rw [h0w, supReachPairs_concat, hm_eq]
          refine le_trans (supMaxBound_step_le A topQ htopQ hSne a0) ?_
          rw [hMu]; dsimp [supPairBound]
          rw [updMaxWeight_val, max_eq_left hseen]
          exact le_max_left _ _
      · have hpair_top : supPairBound A topQ (qOpt, mOpt) = topQ qOpt := by
          dsimp [supPairBound]
          cases mOpt with
          | none => rfl
          | some s => exact max_eq_right (le_of_not_ge hseen)
        obtain ⟨wQ, _, hwQ⟩ := exists_ultimatelyPeriodic_topVal_valSup (A.withInit qOpt)
        obtain ⟨ρQ, hρQ, _⟩ := (val_attained_basic (A.withInit qOpt) wQ).2.1
        obtain ⟨j, hj⟩ : ∃ j, ρQ.weights j = topQ qOpt := by
          have h1 : (topQ qOpt : ℝ) = valSup ρQ.weights := by rw [htopQ, ← hwQ, ← hρQ]
          obtain ⟨r, _, hreq⟩ := valSup_mem_finset
            (fun i ↦ (A.withInit qOpt).mem_weightSet_of_trans (ρQ.step i))
          by_contra hnone
          push Not at hnone
          have hlt : ∀ i, ρQ.weights i < topQ qOpt := fun i ↦ by
            have hle : (ρQ.weights i : ℝ) ≤ (topQ qOpt : ℝ) := by
              rw [h1]; exact get_le_valSup (fun n ↦ (ρQ.weight_bounds n).2) i
            exact lt_of_le_of_ne (by exact_mod_cast hle) (hnone i)
          let T := (A.withInit qOpt).weightSet.filter (· < topQ qOpt)
          have hTmem : ∀ i, ρQ.weights i ∈ T := fun i ↦
            Finset.mem_filter.2 ⟨(A.withInit qOpt).mem_weightSet_of_trans (ρQ.step i), hlt i⟩
          have hTne : T.Nonempty := ⟨ρQ.weights 0, hTmem 0⟩
          have hMlt : T.max' hTne < topQ qOpt := (Finset.mem_filter.1 (Finset.max'_mem T hTne)).2
          have hval_le : valSup ρQ.weights ≤ (T.max' hTne : ℝ) :=
            valSup_le fun i ↦ by exact_mod_cast Finset.le_max' T _ (hTmem i)
          have hltR : (T.max' hTne : ℝ) < (topQ qOpt : ℝ) := by exact_mod_cast hMlt
          linarith
        let stem := (ρQ.toPath 0 j).ofWithInit
        have hst_s : stem.start = qOpt := by simp [stem, ρQ.init_eq]
        let p := p0.append stem (h0f.trans hst_s.symm)
        have hstepj : (ρQ.weights j, ρQ.states (j + 1)) ∈ A.trans p.finish (wQ j) := by
          have h := ρQ.step j; rw [A.withInit_trans] at h
          have hfin : p.finish = ρQ.states j := by
            rw [Path.append_finish]; simp [stem]
          rwa [hfin]
        have hanti_ext : ∀ v : List Sym,
            supMaxBound A topQ (supReachPairs A (u ++ v)) ≤
              supMaxBound A topQ (supReachPairs A u) := fun v ↦ by
          induction v using List.reverseRecOn with
          | nil => simp
          | append_singleton v a ih =>
            rw [← List.append_assoc, supReachPairs_concat]
            exact le_trans (supMaxBound_step_le A topQ htopQ (supReachPairs_nonempty A _) a) ih
        refine ⟨p, wQ j, ρQ.weights j, ρQ.states (j + 1), hstepj,
          by rw [Path.append_start, h0s],
          by rw [Path.append_word, h0w, List.take_left],
          by rw [Path.append_length, ← p0.word_length, h0w]; exact Nat.le_add_right _ _, ?_⟩
        have hp_app : p.word ++ [wQ j] = u ++ (stem.word ++ [wQ j]) := by
          rw [Path.append_word, h0w, List.append_assoc]
        rw [hp_app]
        refine le_trans (hanti_ext _) ?_
        rw [hMu, hpair_top, updMaxWeight_val, hj]
        cases mStepOf p p.length with
        | none => exact le_rfl
        | some s => exact le_max_right _ _
    rcases hex_ext with ⟨p, aLast, xLast, qLast, htrLast, hp_s, hp_take, hu_le, hleLast⟩
    let uRest : List Sym := p.word.drop u.length ++ [aLast]
    let w' : ωSequence Sym := uRest ++ω ωSequence.const aLast
    have hwtot : u ++ω w' = (p.word ++ [aLast]) ++ω ωSequence.const aLast := by
      refine DFunLike.ext _ _ fun k ↦ ?_
      have hpw : u ++ p.word.drop u.length = p.word := by
        calc u ++ p.word.drop u.length
            = p.word.take u.length ++ p.word.drop u.length := by rw [hp_take]
          _ = p.word := List.take_append_drop u.length p.word
      have hpa : u ++ uRest = p.word ++ [aLast] := by
        dsimp [uRest]; rw [← List.append_assoc, hpw]
      rw [← hpa]
      by_cases hk1 : k < u.length
      · rw [appendωSequence_get_lt u _ hk1,
          appendωSequence_get_lt (u ++ uRest) _ (by rw [List.length_append]; omega),
          List.getElem_append_left hk1]
      · push Not at hk1
        rw [appendωSequence_get_ge u _ hk1]
        by_cases hk2 : k - u.length < uRest.length
        · rw [appendωSequence_get_lt uRest _ hk2,
            appendωSequence_get_lt (u ++ uRest) _ (by rw [List.length_append]; omega),
            List.getElem_append_right hk1]
        · push Not at hk2
          rw [appendωSequence_get_ge uRest _ hk2,
            appendωSequence_get_ge (u ++ uRest) _ (by rw [List.length_append]; omega)]
          simp [Nat.sub_sub]
    let wtot := (p.word ++ [aLast]) ++ω ωSequence.const aLast
    have hwtot_lt : ∀ k (hk : k < p.length),
        wtot k = p.word[k]'(by rw [p.word_length]; exact hk) := fun k hk ↦ by
      dsimp [wtot]
      rw [appendωSequence_get_lt _ _
          (by rw [List.length_append, List.length_singleton, p.word_length]; omega),
        List.getElem_append_left (by rw [p.word_length]; exact hk)]
    have hwtot_last : wtot p.length = aLast := by
      dsimp [wtot]
      rw [appendωSequence_get_lt _ _
          (by rw [List.length_append, List.length_singleton, p.word_length]; omega),
        List.getElem_append_right (by rw [p.word_length])]
      simp [p.word_length]
    have hwtot_take : wtot.take p.length = p.word := by
      apply List.ext_getElem
      · rw [length_take_eq, p.word_length]
      · intro i hi1 _
        rw [getElem_take_eq]
        exact hwtot_lt i (by rw [length_take_eq] at hi1; exact hi1)
    let stC : ℕ → SupLiveState A := fun k ↦
      if hk : k ≤ p.length then
        some (supReachPairs A (wtot.take k), (p.stateAt k hk, mStepOf p k))
      else none
    let wtC : ℕ → ℚ := fun k ↦
      if hk : k < p.length then p.weights[k]'(by rw [p.weights_length]; exact hk)
      else topQ A.init
    let ρC : Run C wtot :=
      ⟨⟨stC⟩, ⟨wtC⟩, by
          change stC 0 = C.init
          dsimp only [C]
          simp only [stC, Nat.zero_le, ↓reduceDIte, Path.stateAt_zero, hp_s,
            supLivenessComponent_init]
          simp [supReachPairs_nil, mStepOf],
        fun k ↦ by
          change (wtC k, stC (k + 1)) ∈ C.trans (stC k) (wtot k)
          dsimp only [C]
          by_cases hk : k < p.length
          · have hk1 : k + 1 ≤ p.length := hk
            simp only [stC, wtC, hk, le_of_lt hk, hk1, ↓reduceDIte,
              mem_supLivenessComponent_trans_some]
            left
            have hstep := p.step_at hk
            rw [← hwtot_lt k hk] at hstep
            refine ⟨p.stateAt (k + 1) hk1, hstep, ?_⟩
            rw [take_succ_eq_append, supReachPairs_concat]
            congr 3
            dsimp [mStepOf]
            simp only [hk, ↓reduceDIte]
          · by_cases hkeq : k = p.length
            · subst hkeq
              have hnot : ¬ (p.length + 1 ≤ p.length) := by omega
              simp only [stC, wtC, hk, le_rfl, hnot, ↓reduceDIte,
                mem_supLivenessComponent_trans_some]
              right
              refine ⟨trivial, trivial, xLast, qLast, ?_, ?_⟩
              · rw [Path.stateAt_length, hwtot_last]; exact htrLast
              · simp only [hwtot_take, hwtot_last, ← supReachPairs_concat]; exact hleLast
            · have hn1 : ¬ (k ≤ p.length) := by omega
              have hn2 : ¬ (k + 1 ≤ p.length) := by omega
              simp only [stC, wtC, hk, hn1, hn2, ↓reduceDIte, mem_supLivenessComponent_trans_none]
              exact ⟨trivial, trivial⟩⟩
    have hge_top : (topQ A.init : ℝ) ≤ valSup ρC.weights := by
      have hget : ρC.weights p.length = topQ A.init := by
        change wtC p.length = topQ A.init
        simp [wtC]
      rw [← hget]
      exact get_le_valSup (fun i ↦ (ρC.weight_bounds i).2) p.length
    refine ⟨w', le_antisymm (hC_le_top _) ?_⟩
    rw [hwtot]
    exact le_trans hge_top (C.le_val_of_run hbC ρC)
  refine ⟨topQ, hB, fun w ↦ by rw [hB w]; exact hdecomp w, ?_⟩
  rw [(isLive_automaton_iff_six C).2.1]
  have hC_top : C.topVal valSup = (topQ A.init : ℝ) := by
    apply le_antisymm
    · rw [QuantAutomaton.topVal_eq_sSup]
      exact csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩
        (by rintro _ ⟨w, rfl⟩; exact hC_le_top w)
    · obtain ⟨w', hw'⟩ := hC_pref_top []
      rw [← hw']; exact (C.botVal_le_val_le_topVal hbC _).2
  intro w
  rw [hC_top, realSafetyClosure_eq_iInf_iSup]
  apply le_antisymm
  · refine ciInf_le_of_le ⟨(C.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ 0 ?_
    · have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ C.val valSup (w.take k ++ω w')) :=
        ⟨(C.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (C.val_mem_Icc hbC _).2⟩
      exact le_trans (C.val_mem_Icc hbC _).1 (le_ciSup hbdd w)
    · rw [iSup]
      refine csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩ ?_
      rintro _ ⟨w', rfl⟩; exact hC_le_top _
  · refine le_ciInf fun k ↦ ?_
    have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ C.val valSup (w.take k ++ω w')) :=
      ⟨(C.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (C.val_mem_Icc hbC _).2⟩
    obtain ⟨w', hw'⟩ := hC_pref_top (w.take k)
    rw [← hw']; exact le_ciSup hbdd w'

end SupSafetyLivenessDecomp

end Papers.arxiv_2501_16088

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

public import Papers.arxiv_2501_16088.SafetyLiveness
public import Papers.arxiv_2501_16088.TopValue

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safety Closure, Liveness Characterization, and Safety-Liveness Decomposition of Automata

This module formalizes the automaton-level safety, liveness, and safety-liveness decomposition
constructions of *Automating the Analysis of Quantitative Automata with QuAK* (`arXiv:2501.16088`,
`main.tex:408-453`, Table 1):

* **Prefix-independent safety closure (`safetyClosureAut`)**: replacing each transition weight
  `(q, a, q')` by the rational top value of `A.withInit q'` computes `realSafetyClosure (A.val f)`
  under `valInf` (and equivalently under any prefix-independent value function) for `valLimInf`,
  `valLimSup`, `valLimInfAvg`, and `valLimSupAvg`.
* **`Sup` safety closure (`supSafetyClosureAut`)**: tracking the running maximum weight on
  `Q × Option A.weightSet` computes `realSafetyClosure (A.val valSup)` under `valInf`.
* **Liveness characterization (`isLive_automaton_iff_safetyClosure_eq_topVal`)**: for all seven
  value functions, `A` is live iff `realSafetyClosure (A.val f) w = A.topVal f` for all `w`
  (`main.tex:447`).
* **Safety-liveness decompositions**:
  - Trivially for safe automata (`valInf`, `valDSum lam`) via a constant `topVal` liveness component
    (Table 1 `$O(1)$` rows).
  - For `valSup` via `supLivenessComponent`.
  - For all four prefix-independent value functions (`valLimInf`, `valLimSup`, `valLimInfAvg`,
    `valLimSupAvg`) on **arbitrary nondeterministic automata** via subset-guarded
    `livenessComponentSub`.
  - For **deterministic automata** via the unguarded 3-part automaton `livenessComponent3Part`
    (`main.tex:452`), together with a compiled 3-state nondeterministic counterexample
    `cexAutomaton` demonstrating why the subset guard is needed for general nondeterministic
    automata.
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q : Type*}

/-! ### Common Helpers for Prefix-Independent Value Functions -/

section PrefixIndepHelpers

/-- Rewrite `realSafetyClosure Φ w` as `⨅ n, ⨆ w', Φ (w.take n ++ω w')`. -/
theorem realSafetyClosure_eq_iInf_iSup (Φ : ωSequence Sym → ℝ) (w : ωSequence Sym) :
    realSafetyClosure Φ w = ⨅ n : ℕ, ⨆ w' : ωSequence Sym, Φ (w.take n ++ω w') := by
  rw [realSafetyClosure_eq, iInf]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.length, ?_⟩
    rw [isPrefix_iff] at hu
    rw [← hu, iSup]
    congr 1
    ext z
    simp [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
  · rintro ⟨n, rfl⟩
    refine ⟨w.take n, isPrefix_take n w, ?_⟩
    rw [iSup]
    congr 1
    ext z
    simp [Set.mem_ofPred_eq, Set.mem_range, eq_comm]

/-- A value function `f` is prefix-independent on bounded rational sequences. -/
def IsPrefixIndep (f : ωSequence ℚ → ℝ) : Prop :=
  ∀ (x : ωSequence ℚ) (m M : ℝ),
    (∀ n, m ≤ (x n : ℝ)) → (∀ n, (x n : ℝ) ≤ M) → ∀ k : ℕ, f (x.drop k) = f x

/-- Prefix-independence evaluation lemma. -/
theorem IsPrefixIndep.drop_eq {f : ωSequence ℚ → ℝ} (h : IsPrefixIndep f) (x : ωSequence ℚ)
    (m M : ℝ) (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) (k : ℕ) :
    f (x.drop k) = f x :=
  h x m M hm hM k

/-- `valLimInf` is prefix-independent. -/
theorem isPrefixIndep_valLimInf : IsPrefixIndep valLimInf :=
  fun x _ _ _ _ k ↦ valLimInf_drop x k

/-- `valLimSup` is prefix-independent. -/
theorem isPrefixIndep_valLimSup : IsPrefixIndep valLimSup :=
  fun x _ _ _ _ k ↦ valLimSup_drop x k

/-- `valLimInfAvg` is prefix-independent. -/
theorem isPrefixIndep_valLimInfAvg : IsPrefixIndep valLimInfAvg :=
  fun _ _ _ hm hM k ↦ valLimInfAvg_drop hm hM k

/-- `valLimSupAvg` is prefix-independent. -/
theorem isPrefixIndep_valLimSupAvg : IsPrefixIndep valLimSupAvg :=
  fun _ _ _ hm hM k ↦ valLimSupAvg_drop hm hM k

/-- Any non-increasing sequence taking values in a finite set `S : Finset ℚ` is eventually
constant, with its eventual value bounding all earlier terms from below. -/
theorem antitone_finset_eventually_const {S : Finset ℚ} {x : ωSequence ℚ}
    (hx : ∀ n, x n ∈ S) (hanti : ∀ n, x (n + 1) ≤ x n) :
    ∃ N : ℕ, ∃ c : ℚ, (∀ n ≥ N, x n = c) ∧ (∀ n, c ≤ x n) := by
  have hle_all : ∀ a b, a ≤ b → x b ≤ x a := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha; exact le_rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (hanti k) (ih (Nat.lt_succ_iff.1 hlt))
  classical
  let R : Finset ℚ := S.filter fun r ↦ ∃ n, x n = r
  have hRne : R.Nonempty := ⟨x 0, Finset.mem_filter.2 ⟨hx 0, 0, rfl⟩⟩
  let c : ℚ := R.min' hRne
  have hc_mem := Finset.mem_filter.1 (Finset.min'_mem R hRne)
  rcases hc_mem.2 with ⟨N, hN⟩
  refine ⟨N, c, ?_, ?_⟩
  · intro n hn
    apply le_antisymm
    · dsimp only [c]; rw [← hN]; exact hle_all N n hn
    · exact Finset.min'_le R (x n) (Finset.mem_filter.2 ⟨hx n, n, rfl⟩)
  · intro n
    exact Finset.min'_le R (x n) (Finset.mem_filter.2 ⟨hx n, n, rfl⟩)

/-- For an eventually constant sequence `x` with `∀ n ≥ N, x n = c` and `∀ n, c ≤ x n`,
`valInf`, `valLimInf`, `valLimSup`, `valLimInfAvg`, and `valLimSupAvg` all evaluate to `c`. -/
theorem vals_eq_of_eventually_const_ge {x : ωSequence ℚ} {N : ℕ} {c : ℚ}
    (hev : ∀ n ≥ N, x n = c) (hge : ∀ n, c ≤ x n) :
    valInf x = (c : ℝ) ∧ valLimInf x = (c : ℝ) ∧ valLimSup x = (c : ℝ) ∧
    valLimInfAvg x = (c : ℝ) ∧ valLimSupAvg x = (c : ℝ) := by
  have hdrop : x.drop N = ωSequence.const c := DFunLike.ext _ _ fun k ↦ by
    change x (k + N) = c
    exact hev (k + N) (Nat.le_add_left N k)
  let M : ℚ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun i ↦ x i
  have hM : ∀ n, (x n : ℝ) ≤ (M : ℝ) := fun n ↦ by
    by_cases hn : n ≤ N
    · exact_mod_cast Finset.le_sup' (f := fun i ↦ x i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    · push Not at hn
      rw [hev n (le_of_lt hn), ← hev N le_rfl]
      exact_mod_cast Finset.le_sup' (f := fun i ↦ x i)
        (Finset.mem_range.2 (Nat.lt_succ_self N))
  have hm : ∀ n, (c : ℝ) ≤ (x n : ℝ) := fun n ↦ by exact_mod_cast hge n
  refine ⟨le_antisymm ?_ (le_valInf hm), ?_, ?_, ?_, ?_⟩
  · have h1 := valInf_le_get hm N
    rwa [hev N le_rfl] at h1
  · rw [← valLimInf_drop x N, hdrop, valLimInf_const]
  · rw [← valLimSup_drop x N, hdrop, valLimSup_const]
  · rw [← valLimInfAvg_drop hm hM N, hdrop, valLimInfAvg_const]
  · rw [← valLimSupAvg_drop hm hM N, hdrop, valLimSupAvg_const]

/-- Along any transition `(x, q') ∈ A.trans q a`, the per-state top value for a prefix-independent
value function cannot increase. -/
theorem topVal_le_of_trans [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) {q q' : Q} {a : Sym} {x : ℚ} (htr : (x, q') ∈ A.trans q a) :
    (A.withInit q').topVal f ≤ (A.withInit q).topVal f := by
  rw [QuantAutomaton.topVal_eq_sSup]
  refine csSup_le ⟨_, ωSequence.const a, rfl⟩ ?_
  rintro _ ⟨w', rfl⟩
  refine (A.withInit q').val_le_of_forall_run fun ρ' ↦ ?_
  let ρ : Run (A.withInit q) (a ::ω w') :=
    ⟨q ::ω ρ'.states, x ::ω ρ'.weights, (A.withInit_init _).symm, fun i ↦ by
      cases i with
      | zero =>
        have h0' : ρ'.states 0 = q' := by simpa using ρ'.init_eq
        change (x, ρ'.states 0) ∈ (A.withInit q).trans q a
        rw [A.withInit_trans, h0']
        exact htr
      | succ k =>
        change (ρ'.weights k, ρ'.states (k + 1)) ∈ (A.withInit q).trans (ρ'.states k) (w' k)
        have h := ρ'.step k
        rw [A.withInit_trans] at h ⊢
        exact h⟩
  have hdrop : ρ.weights.drop 1 = ρ'.weights := DFunLike.ext _ _ fun k ↦ rfl
  have hfeq : f ρ.weights = f ρ'.weights := by
    rw [← hdrop]
    exact (hpi ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
      (fun i ↦ (ρ.weight_bounds i).2) 1).symm
  rw [← hfeq]
  exact le_trans ((A.withInit q).le_val_of_run (hb q) ρ)
    ((A.withInit q).botVal_le_val_le_topVal (hb q) (a ::ω w')).2

/-- Forward step on a set of states `S` under letter `a`. -/
def stepSet (A : QuantAutomaton Sym Q) [DecidableEq Q] (S : Finset Q) (a : Sym) : Finset Q :=
  S.biUnion fun q ↦ (A.trans q a).image Prod.snd

/-- Membership characterization for `stepSet`. -/
theorem mem_stepSet_iff (A : QuantAutomaton Sym Q) [DecidableEq Q] (S : Finset Q) (a : Sym)
    (q' : Q) : q' ∈ stepSet A S a ↔ ∃ q ∈ S, ∃ x : ℚ, (x, q') ∈ A.trans q a := by
  unfold stepSet
  simp only [Finset.mem_biUnion, Finset.mem_image, Prod.exists, exists_eq_right]

/-- Forward-reading reachable state set of `A` on a finite prefix `u : List Sym`. -/
def reachStates (A : QuantAutomaton Sym Q) [DecidableEq Q] (u : List Sym) : Finset Q :=
  u.foldl (stepSet A) {A.init}

/-- `reachStates A [] = {A.init}`. -/
@[simp]
theorem reachStates_nil (A : QuantAutomaton Sym Q) [DecidableEq Q] :
    reachStates A [] = {A.init} := by
  unfold reachStates
  rfl

/-- Snoc equation for `reachStates`. -/
theorem reachStates_concat (A : QuantAutomaton Sym Q) [DecidableEq Q] (u : List Sym) (a : Sym) :
    reachStates A (u ++ [a]) = stepSet A (reachStates A u) a := by
  unfold reachStates
  simp [List.foldl_append]

/-- Append equation for `reachStates`. -/
theorem reachStates_append (A : QuantAutomaton Sym Q) [DecidableEq Q] (u v : List Sym) :
    reachStates A (u ++ v) = v.foldl (stepSet A) (reachStates A u) := by
  unfold reachStates
  rw [List.foldl_append]

/-- `q ∈ reachStates A u` iff there is a valid path of `A` from `A.init` to `q` with word `u`. -/
theorem mem_reachStates_iff (A : QuantAutomaton Sym Q) [DecidableEq Q] (u : List Sym) (q : Q) :
    q ∈ reachStates A u ↔ ∃ p : Path A, p.start = A.init ∧ p.word = u ∧ p.finish = q := by
  induction u using List.reverseRecOn generalizing q with
  | nil =>
    rw [reachStates_nil, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Path.nil A A.init, Path.nil_start A A.init, Path.nil_word A A.init,
        Path.nil_finish A A.init⟩
    · rintro ⟨p, h0, hw, hf⟩
      have hlen : p.length = 0 := by rw [← p.word_length, hw]; rfl
      have hfin : p.finish = p.start := by
        rw [← p.stateAt_length, p.stateAt_congr le_rfl (Nat.zero_le _) hlen, p.stateAt_zero]
      rw [← hf, hfin, h0]
  | append_singleton u a ih =>
    rw [reachStates_concat]
    unfold stepSet
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨r, hr, htr⟩
      rcases Finset.mem_image.1 htr with ⟨⟨x, q'⟩, hmem, rfl⟩
      rcases (ih r).1 hr with ⟨p, h0, hw, hf⟩
      let s : Path A := Path.single A hmem
      refine ⟨p.append s (hf.trans (Path.single_start A hmem).symm), by simp [h0], ?_, by simp [s]⟩
      rw [Path.append_word, hw, Path.single_word]
    · rintro ⟨p, h0, hw, hf⟩
      have hlen : p.length = u.length + 1 := by rw [← p.word_length, hw]; simp
      have hle : u.length ≤ p.length := by omega
      let p₀ := p.take u.length hle
      have hstep := p.step_at (i := u.length) (by omega)
      have hw_last : p.word[u.length]'(by rw [p.word_length]; omega) = a := by
        simp [hw]
      rw [hw_last] at hstep
      have hfin_eq : p.stateAt (u.length + 1) (by omega) = q := by
        rw [p.stateAt_congr (by omega) le_rfl hlen.symm, p.stateAt_length, hf]
      rw [hfin_eq] at hstep
      have hr : p.stateAt u.length hle ∈ reachStates A u := by
        refine (ih _).2 ⟨p₀, by simp [p₀, h0], ?_, by simp [p₀]⟩
        apply List.ext_getElem
        · rw [p₀.word_length, p.take_length]
        · intro i hi1 hi2
          have hi' : i < u.length := hi2
          rw [p.take_word_getElem u.length hle i hi1]
          simp [hw, List.getElem_append_left hi']
      exact ⟨p.stateAt u.length hle, hr,
        Finset.mem_image.2 ⟨(p.weights[u.length]'(by rw [p.weights_length]; omega), q), hstep, rfl⟩⟩

/-- `reachStates A u` is always nonempty because `A` is total. -/
theorem reachStates_nonempty (A : QuantAutomaton Sym Q) [DecidableEq Q] (u : List Sym) :
    (reachStates A u).Nonempty := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨A.init, Finset.mem_singleton_self _⟩
  | append_singleton u a ih =>
    rcases ih with ⟨q, hq⟩
    obtain ⟨⟨x, q'⟩, htr⟩ := A.total q a
    rw [reachStates_concat]
    exact ⟨q', Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image.2 ⟨(x, q'), htr, rfl⟩⟩⟩

/-- Extend a finite path `p` from `A.init` to `q` with a run `ρ'` of `A.withInit q` on `w'`. -/
def appendPathRun {A : QuantAutomaton Sym Q} (p : Path A) (hinit : p.start = A.init)
    {w' : ωSequence Sym} (ρ' : Run (A.withInit p.finish) w') :
    Run A (p.word ++ω w') where
  states := ⟨fun i ↦ if hi : i ≤ p.length then p.stateAt i hi else ρ'.states (i - p.length)⟩
  weights := ⟨fun i ↦ if hi : i < p.length then
    p.weights[i]'(by rw [p.weights_length]; exact hi) else ρ'.weights (i - p.length)⟩
  init_eq := by
    change (if hi : 0 ≤ p.length then p.stateAt 0 hi else ρ'.states (0 - p.length)) = A.init
    simp only [Nat.zero_le, ↓reduceDIte, Path.stateAt_zero, hinit]
  step := fun i ↦ by
    by_cases hi : i < p.length
    · have hlen : i < p.word.length := by rwa [p.word_length]
      have hi1 : i + 1 ≤ p.length := hi
      have hile : i ≤ p.length := le_of_lt hi
      change (if h : i < p.length then p.weights[i]'(by rw [p.weights_length]; exact h)
          else ρ'.weights (i - p.length),
        if h : i + 1 ≤ p.length then p.stateAt (i + 1) h else ρ'.states (i + 1 - p.length)) ∈
        A.trans (if h : i ≤ p.length then p.stateAt i h else ρ'.states (i - p.length))
          ((p.word ++ω w') i)
      simp only [hi, hi1, hile, ↓reduceDIte]
      rw [appendωSequence_get_lt _ _ hlen]
      exact p.step_at hi
    · push Not at hi
      have hlen : p.word.length ≤ i := by rwa [p.word_length]
      have hnotlt : ¬ i < p.length := not_lt.2 hi
      have hnotle1 : ¬ i + 1 ≤ p.length := by omega
      change (if h : i < p.length then p.weights[i]'(by rw [p.weights_length]; exact h)
          else ρ'.weights (i - p.length),
        if h : i + 1 ≤ p.length then p.stateAt (i + 1) h else ρ'.states (i + 1 - p.length)) ∈
        A.trans (if h : i ≤ p.length then p.stateAt i h else ρ'.states (i - p.length))
          ((p.word ++ω w') i)
      simp only [hnotlt, hnotle1, ↓reduceDIte]
      rw [appendωSequence_get_ge _ _ hlen, p.word_length]
      by_cases heq : i = p.length
      · subst heq
        simp only [le_refl, ↓reduceDIte, Nat.sub_self]
        have hfin : p.stateAt p.length le_rfl = p.finish := p.stateAt_length
        have hst0 : ρ'.states 0 = p.finish := by simpa using ρ'.init_eq
        have h1 : p.length + 1 - p.length = 1 := by omega
        rw [hfin, h1]
        have hs0 := ρ'.step 0
        rw [A.withInit_trans, hst0] at hs0
        exact hs0
      · have hnotle : ¬ i ≤ p.length := by omega
        simp only [hnotle, ↓reduceDIte]
        have h1 : i + 1 - p.length = (i - p.length) + 1 := by omega
        rw [h1]
        have hs := ρ'.step (i - p.length)
        rw [A.withInit_trans] at hs
        exact hs

/-- Dropping `p.length` weights from `appendPathRun p hinit ρ'` yields `ρ'.weights`. -/
theorem appendPathRun_weights_drop {A : QuantAutomaton Sym Q} (p : Path A)
    (hinit : p.start = A.init) {w' : ωSequence Sym} (ρ' : Run (A.withInit p.finish) w') :
    (appendPathRun p hinit ρ').weights.drop p.length = ρ'.weights := by
  refine DFunLike.ext _ _ fun k ↦ ?_
  change (if h : k + p.length < p.length then _ else ρ'.weights (k + p.length - p.length)) =
    ρ'.weights k
  have hnot : ¬ k + p.length < p.length := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]

/-- For `i < p.length`, the `i`-th weight of `appendPathRun p hinit ρ'` is `p.weights[i]`. -/
theorem appendPathRun_weights_lt {A : QuantAutomaton Sym Q} (p : Path A)
    (hinit : p.start = A.init) {w' : ωSequence Sym} (ρ' : Run (A.withInit p.finish) w')
    {i : ℕ} (hi : i < p.length) :
    (appendPathRun p hinit ρ').weights i = p.weights[i]'(by rw [p.weights_length]; exact hi) := by
  change (if h : i < p.length then p.weights[i]'(by rw [p.weights_length]; exact h)
    else ρ'.weights (i - p.length)) = _
  simp only [hi, ↓reduceDIte]

/-- Exact prefix supremum for prefix-independent value functions:
`⨆ w', A.val f (u ++ω w') = max { topVal (A.withInit q) f | q ∈ reachStates A u }`. -/
theorem iSup_val_append_eq_max_topVal [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Q]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (topQ : Q → ℚ)
    (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f) (u : List Sym) :
    (⨆ w' : ωSequence Sym, A.val f (u ++ω w')) =
      (((reachStates A u).image topQ).max' ((reachStates_nonempty A u).image topQ) : ℝ) := by
  let S := (reachStates A u).image topQ
  have hSne : S.Nonempty := (reachStates_nonempty A u).image topQ
  let M : ℚ := S.max' hSne
  have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val f (u ++ω w')) := by
    refine ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ ?_⟩
    exact (A.val_mem_Icc (by simpa [A.withInit_self] using hb A.init) (u ++ω w')).2
  apply le_antisymm
  · rw [iSup]
    refine csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩ ?_
    rintro _ ⟨w', rfl⟩
    refine A.val_le_of_forall_run fun ρ ↦ ?_
    let p := ρ.toPath 0 u.length
    have hq_mem : ρ.states u.length ∈ reachStates A u := by
      refine (mem_reachStates_iff A u _).2 ⟨p, by simp [p, ρ.init_eq], ?_, by simp [p]⟩
      apply List.ext_getElem
      · simp [p]
      · intro i hi1 hi2
        have hi' : i < u.length := hi2
        rw [Run.toPath_word_getElem ρ 0 u.length i (by simpa [p] using hi1), Nat.zero_add]
        exact appendωSequence_get_lt u w' hi'
    let ρ' : Run (A.withInit (ρ.states u.length)) w' :=
      ⟨ρ.states.drop u.length, ρ.weights.drop u.length, by
          change ρ.states (0 + u.length) = (A.withInit (ρ.states u.length)).init
          simp,
        fun i ↦ by
          change (ρ.weights (i + u.length), ρ.states (i + 1 + u.length)) ∈
            (A.withInit (ρ.states u.length)).trans (ρ.states (i + u.length)) (w' i)
          rw [A.withInit_trans]
          have h1 : i + 1 + u.length = (i + u.length) + 1 := by omega
          rw [h1]
          have hst := ρ.step (i + u.length)
          have hw : (u ++ω w') (i + u.length) = w' i := by
            rw [Nat.add_comm]; exact ωSequence.get_append_right i u w'
          rwa [hw] at hst⟩
    have hfeq : f ρ.weights = f ρ'.weights :=
      (hpi ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
        (fun i ↦ (ρ.weight_bounds i).2) u.length).symm
    have hle_top : f ρ'.weights ≤ (A.withInit (ρ.states u.length)).topVal f :=
      le_trans ((A.withInit (ρ.states u.length)).le_val_of_run (hb _) ρ')
        ((A.withInit (ρ.states u.length)).botVal_le_val_le_topVal (hb _) w').2
    have hle_M : topQ (ρ.states u.length) ≤ M :=
      Finset.le_max' S _ (Finset.mem_image.2 ⟨ρ.states u.length, hq_mem, rfl⟩)
    rw [hfeq]
    calc f ρ'.weights ≤ (A.withInit (ρ.states u.length)).topVal f := hle_top
      _ = (topQ (ρ.states u.length) : ℝ) := (htopQ _).symm
      _ ≤ (M : ℝ) := by exact_mod_cast hle_M
  · obtain ⟨qOpt, hqOptMem, hqOptEq⟩ := Finset.mem_image.1 (Finset.max'_mem S hSne)
    rcases (mem_reachStates_iff A u qOpt).1 hqOptMem with ⟨p, hinit, hword, hfin⟩
    rw [← hqOptEq, htopQ qOpt]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rw [QuantAutomaton.topVal_eq_sSup] at hc
    have hne : (Set.range ((A.withInit qOpt).val f)).Nonempty :=
      ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩
    obtain ⟨y, ⟨w', rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hc
    rw [QuantAutomaton.val_eq_sSup] at hy
    obtain ⟨ρ₀⟩ := (A.withInit qOpt).nonempty_run w'
    have hne_run : { z : ℝ | ∃ ρ : Run (A.withInit qOpt) w', z = f ρ.weights }.Nonempty :=
      ⟨_, ρ₀, rfl⟩
    obtain ⟨z, ⟨ρ', rfl⟩, hz⟩ := exists_lt_of_lt_csSup hne_run hy
    let ρ'' : Run (A.withInit p.finish) w' :=
      ⟨ρ'.states, ρ'.weights, by rw [ρ'.init_eq, A.withInit_init, hfin, A.withInit_init],
        fun i ↦ by have h := ρ'.step i; rw [A.withInit_trans] at h ⊢; exact h⟩
    let ρ := appendPathRun p hinit ρ''
    have hfeq : f ρ.weights = f ρ'.weights := by
      have h1 := hpi ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
        (fun i ↦ (ρ.weight_bounds i).2) p.length
      rw [appendPathRun_weights_drop] at h1
      exact h1.symm
    have hval_ge : f ρ.weights ≤ A.val f (u ++ω w') := by
      have hbA : ValBoundedOn A f A.minWeight A.maxWeight := by
        simpa [A.withInit_self] using hb A.init
      rw [← hword]
      exact A.le_val_of_run hbA ρ
    exact le_trans (le_of_lt hz) (le_trans (le_of_eq hfeq.symm)
      (le_trans hval_ge (le_ciSup hbdd w')))

end PrefixIndepHelpers

/-! ### Safety Closure Automaton for Prefix-Independent Value Functions (`main.tex:416-435`) -/

section SafetyClosureAutomaton

/-- Safety closure automaton `Safe(A)` for a prefix-independent value function (`main.tex:416-435`,
Table 1): same states and transitions as `A`, with each transition `(q, a, q')` reweighted to the
rational per-state top value `topQ q'`. -/
noncomputable def safetyClosureAut (A : QuantAutomaton Sym Q) (topQ : Q → ℚ) :
    QuantAutomaton Sym Q where
  init := A.init
  trans q a := by
    classical
    exact (A.trans q a).image fun p ↦ (topQ p.2, p.2)
  total q a := by
    classical
    obtain ⟨⟨x, q'⟩, h⟩ := A.total q a
    exact ⟨(topQ q', q'), Finset.mem_image.2 ⟨(x, q'), h, rfl⟩⟩

/-- Any run of `safetyClosureAut A topQ` has `ρ.weights i = topQ (ρ.states (i + 1))` and
non-increasing weights along the run. -/
theorem safetyClosureAut_run_spec [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (topQ : Q → ℚ)
    (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f)
    {w : ωSequence Sym} (ρ : Run (safetyClosureAut A topQ) w) :
    (∀ i, ρ.weights i = topQ (ρ.states (i + 1))) ∧
    (∀ i, ∃ x : ℚ, (x, ρ.states (i + 1)) ∈ A.trans (ρ.states i) (w i)) ∧
    (∀ i, ρ.weights (i + 1) ≤ ρ.weights i) := by
  classical
  have hstep : ∀ i, ρ.weights i = topQ (ρ.states (i + 1)) ∧
      ∃ x : ℚ, (x, ρ.states (i + 1)) ∈ A.trans (ρ.states i) (w i) := fun i ↦ by
    have h := ρ.step i
    change (ρ.weights i, ρ.states (i + 1)) ∈ (A.trans (ρ.states i) (w i)).image
      fun p ↦ (topQ p.2, p.2) at h
    rcases Finset.mem_image.1 h with ⟨⟨x, q'⟩, hx, heq⟩
    injection heq with h1 h2
    subst h2
    exact ⟨h1.symm, x, hx⟩
  refine ⟨fun i ↦ (hstep i).1, fun i ↦ (hstep i).2, fun i ↦ ?_⟩
  rw [(hstep (i + 1)).1, (hstep i).1]
  rcases (hstep (i + 1)).2 with ⟨x, hx⟩
  have hle := topVal_le_of_trans A hb hpi hx
  rw [← htopQ, ← htopQ] at hle
  exact_mod_cast hle

/-- Correctness of `safetyClosureAut`: for any prefix-independent value function `f` with rational
per-state top values `topQ`, `(safetyClosureAut A topQ).val g w = realSafetyClosure (A.val f) w`
simultaneously for `g ∈ {valInf, valLimInf, valLimSup, valLimInfAvg, valLimSupAvg}`. -/
theorem safetyClosureAut_val_eq [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (topQ : Q → ℚ)
    (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f) (w : ωSequence Sym) :
    (safetyClosureAut A topQ).val valInf w = realSafetyClosure (A.val f) w ∧
    (safetyClosureAut A topQ).val valLimInf w = realSafetyClosure (A.val f) w ∧
    (safetyClosureAut A topQ).val valLimSup w = realSafetyClosure (A.val f) w ∧
    (safetyClosureAut A topQ).val valLimInfAvg w = realSafetyClosure (A.val f) w ∧
    (safetyClosureAut A topQ).val valLimSupAvg w = realSafetyClosure (A.val f) w := by
  classical
  let B := safetyClosureAut A topQ
  have hrun_vals : ∀ ρ : Run B w, ∃ c : ℚ,
      (∀ i, c ≤ ρ.weights i) ∧
      valInf ρ.weights = (c : ℝ) ∧ valLimInf ρ.weights = (c : ℝ) ∧
      valLimSup ρ.weights = (c : ℝ) ∧ valLimInfAvg ρ.weights = (c : ℝ) ∧
      valLimSupAvg ρ.weights = (c : ℝ) := fun ρ ↦ by
    obtain ⟨_, _, hanti⟩ := safetyClosureAut_run_spec A hb hpi topQ htopQ ρ
    obtain ⟨N, c, hev, hge⟩ :=
      antitone_finset_eventually_const (fun i ↦ ρ.weight_mem_weightSet i) hanti
    exact ⟨c, hge, vals_eq_of_eventually_const_ge hev hge⟩
  have hB_le : ∀ (g : ωSequence ℚ → ℝ),
      (∀ ρ : Run B w, g ρ.weights = valInf ρ.weights) →
      B.val g w ≤ realSafetyClosure (A.val f) w := fun g hg ↦ by
    refine B.val_le_of_forall_run fun ρ ↦ ?_
    rw [hg ρ]
    obtain ⟨hw_eq, hA_step, _⟩ := safetyClosureAut_run_spec A hb hpi topQ htopQ ρ
    obtain ⟨c, hge, hinf, _⟩ := hrun_vals ρ
    rw [hinf, realSafetyClosure_eq_iInf_iSup]
    refine le_ciInf fun n ↦ ?_
    rw [iSup_val_append_eq_max_topVal A hb hpi topQ htopQ (w.take n)]
    cases n with
    | zero =>
      have h0_mem : A.init ∈ reachStates A (w.take 0) := by
        simp
      have hle_init : topQ (ρ.states 1) ≤ topQ A.init := by
        rcases hA_step 0 with ⟨x, hx⟩
        have hinit : ρ.states 0 = A.init := ρ.init_eq
        rw [hinit] at hx
        have h1 := topVal_le_of_trans A hb hpi hx
        rw [← htopQ, ← htopQ] at h1
        exact_mod_cast h1
      have h1 : c ≤ topQ A.init := le_trans (by simpa [hw_eq 0] using hge 0) hle_init
      exact_mod_cast le_trans h1 (Finset.le_max' _ _ (Finset.mem_image.2 ⟨A.init, h0_mem, rfl⟩))
    | succ k =>
      let ρA : Run A w :=
        ⟨ρ.states, ⟨fun i ↦ (hA_step i).choose⟩, ρ.init_eq, fun i ↦ (hA_step i).choose_spec⟩
      have hq_mem : ρ.states (k + 1) ∈ reachStates A (w.take (k + 1)) := by
        refine (mem_reachStates_iff A (w.take (k + 1)) _).2
          ⟨ρA.toPath 0 (k + 1), by simp [ρA, ρ.init_eq, B, safetyClosureAut], ?_, by simp [ρA]⟩
        apply List.ext_getElem
        · rw [Path.word_length, Run.toPath_length, length_take_eq]
        · intro i hi1 hi2
          rw [Run.toPath_word_getElem ρA 0 (k + 1) i (by simpa using hi1), Nat.zero_add,
            getElem_take_eq]
      have h1 : c ≤ topQ (ρ.states (k + 1)) := by simpa [hw_eq k] using hge k
      exact_mod_cast le_trans h1
        (Finset.le_max' _ _ (Finset.mem_image.2 ⟨ρ.states (k + 1), hq_mem, rfl⟩))
  -- Lower bound via Kőnig's lemma (`exists_good_run_of_forall_prefix`)
  let R : ℝ := realSafetyClosure (A.val f) w
  have hgood_all : ∀ m : ℕ, HasGoodPrefix B (fun _ _ x _ ↦ R ≤ (x : ℝ)) w 0 B.init m := by
    intro m
    have hR_le : R ≤ ⨆ w' : ωSequence Sym, A.val f (w.take m ++ω w') := by
      have hbA : ValBoundedOn A f A.minWeight A.maxWeight := by
        simpa [A.withInit_self] using hb A.init
      dsimp only [R]
      rw [realSafetyClosure_eq_iInf_iSup]
      refine ciInf_le ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ m
      have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val f (w.take k ++ω w')) :=
        ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
      exact le_trans (A.val_mem_Icc hbA (w.take k ++ω w)).1 (le_ciSup hbdd w)
    rw [iSup_val_append_eq_max_topVal A hb hpi topQ htopQ (w.take m)] at hR_le
    obtain ⟨qm, hqm_mem, hqm_eq⟩ := Finset.mem_image.1
      (Finset.max'_mem ((reachStates A (w.take m)).image topQ)
        ((reachStates_nonempty A (w.take m)).image topQ))
    rcases (mem_reachStates_iff A (w.take m) qm).1 hqm_mem with ⟨p, hinit, hword, hfin⟩
    have hp_len : p.length = m := by rw [← p.word_length, hword, length_take_eq]
    have hR_qm : R ≤ (topQ qm : ℝ) := by rwa [hqm_eq]
    have htop_ge : ∀ k (hk : k ≤ p.length), R ≤ (topQ (p.stateAt k hk) : ℝ) := by
      intro k hk
      have hmono : ∀ t (ht : k + t ≤ p.length),
          (topQ (p.stateAt (k + t) ht) : ℝ) ≤ (topQ (p.stateAt k hk) : ℝ) := by
        intro t
        induction t with
        | zero => intro _; exact le_rfl
        | succ s ih =>
          intro hs
          have hstep := p.step_at (i := k + s) (by omega)
          have h1 := topVal_le_of_trans A hb hpi hstep
          rw [← htopQ, ← htopQ] at h1
          exact le_trans h1 (ih (by omega))
      have h2 := hmono (p.length - k) (by omega)
      have hidx : k + (p.length - k) = p.length := Nat.add_sub_of_le hk
      have hst : p.stateAt (k + (p.length - k)) (by omega) = qm := by
        rw [← hfin, ← p.stateAt_length]
        congr 1
      rw [hst] at h2
      exact le_trans hR_qm h2
    have haux : ∀ k (hk : k ≤ m),
        HasGoodPrefix B (fun _ _ x _ ↦ R ≤ (x : ℝ)) w k
          (p.stateAt k (by omega)) (m - k) := by
      intro k hk
      induction hrem : m - k generalizing k with
      | zero => rw [hasGoodPrefix_zero]; trivial
      | succ t ih =>
        have hklt : k < p.length := by omega
        have hstep := p.step_at hklt
        have hw_k : p.word[k]'(by rw [p.word_length]; exact hklt) = w k := by
          have hlen : k < (w.take m).length := by rw [length_take_eq]; omega
          have := getElem_take_eq m w hlen
          simp only [← hword] at this
          exact this
        rw [hw_k] at hstep
        rw [hasGoodPrefix_succ]
        refine ⟨topQ (p.stateAt (k + 1) hklt), p.stateAt (k + 1) hklt, ?_,
          htop_ge (k + 1) hklt, ih (k + 1) (by omega) (by omega)⟩
        exact Finset.mem_image.2 ⟨(_, p.stateAt (k + 1) hklt), hstep, rfl⟩
    simpa [B, safetyClosureAut, hinit] using haux 0 (Nat.zero_le m)
  obtain ⟨ρOpt, hρOpt⟩ := exists_good_run_of_forall_prefix B (fun _ _ x _ ↦ R ≤ (x : ℝ)) w hgood_all
  obtain ⟨cOpt, hgeOpt, hinfOpt, hliOpt, hlsOpt, hliaOpt, hlsaOpt⟩ := hrun_vals ρOpt
  have hcOpt_ge : R ≤ (cOpt : ℝ) := by
    obtain ⟨_, _, hantiOpt⟩ := safetyClosureAut_run_spec A hb hpi topQ htopQ ρOpt
    obtain ⟨NOpt, c', hev', hge'⟩ :=
      antitone_finset_eventually_const (fun i ↦ ρOpt.weight_mem_weightSet i) hantiOpt
    have heq : (cOpt : ℝ) = (c' : ℝ) := by
      rw [← hinfOpt, (vals_eq_of_eventually_const_ge hev' hge').1]
    rw [heq, ← hev' NOpt le_rfl]
    exact hρOpt NOpt
  have hB_ge : ∀ (g : ωSequence ℚ → ℝ), ValBoundedOn B g B.minWeight B.maxWeight →
      g ρOpt.weights = (cOpt : ℝ) → R ≤ B.val g w := fun g hbg hg ↦
    le_trans hcOpt_ge (hg ▸ B.le_val_of_run hbg ρOpt)
  have hbB := valBoundedOn_six B
  refine ⟨le_antisymm (hB_le _ fun _ ↦ rfl) (hB_ge _ hbB.1 hinfOpt),
    le_antisymm (hB_le _ fun ρ ↦ by obtain ⟨_, _, h1, h2, _⟩ := hrun_vals ρ; rw [h1, h2])
      (hB_ge _ hbB.2.2.1 hliOpt),
    le_antisymm (hB_le _ fun ρ ↦ by obtain ⟨_, _, h1, _, h3, _⟩ := hrun_vals ρ; rw [h1, h3])
      (hB_ge _ hbB.2.2.2.1 hlsOpt),
    le_antisymm (hB_le _ fun ρ ↦ by obtain ⟨_, _, h1, _, _, h4, _⟩ := hrun_vals ρ; rw [h1, h4])
      (hB_ge _ hbB.2.2.2.2.1 hliaOpt),
    le_antisymm (hB_le _ fun ρ ↦ by obtain ⟨_, _, h1, _, _, _, h5⟩ := hrun_vals ρ; rw [h1, h5])
      (hB_ge _ hbB.2.2.2.2.2 hlsaOpt)⟩

end SafetyClosureAutomaton

/-! ### Safety Closure Automaton for `Sup` (`main.tex:408,421`, Table 1) -/

section SupSafetyClosure

/-- Helper: maximum of an `Option A.weightSet` and a rational `x ∈ A.weightSet`. -/
def updMaxWeight [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (m : Option A.weightSet) (x : ℚ) (hx : x ∈ A.weightSet) : A.weightSet :=
  match m with
  | none => ⟨x, hx⟩
  | some s =>
    if s.1 ≤ x then ⟨x, hx⟩ else s

/-- Value of `updMaxWeight A m x hx` equals `max` with `x`. -/
theorem updMaxWeight_val [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (m : Option A.weightSet) (x : ℚ) (hx : x ∈ A.weightSet) :
    (updMaxWeight A m x hx).1 = match m with | none => x | some s => max s.1 x := by
  cases m with
  | none => rfl
  | some s =>
    unfold updMaxWeight
    by_cases h : s.1 ≤ x
    · simp only [h, ↓reduceIte, max_eq_right h]
    · simp only [h, ↓reduceIte, max_eq_left (le_of_not_ge h)]

/-- Safety closure automaton for a `Sup`-automaton (`main.tex:408`, Table 1) on state space
`Q × Option A.weightSet`. -/
noncomputable def supSafetyClosureAut [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (supTopQ : Q → ℚ) : QuantAutomaton Sym (Q × Option A.weightSet) where
  init := (A.init, none)
  trans st a := by
    classical
    exact (A.trans st.1 a).attach.image fun ⟨p, hp⟩ ↦
      let m' := updMaxWeight A st.2 p.1 (A.mem_weightSet_of_trans hp)
      (max m'.1 (supTopQ p.2), (p.2, some m'))
  total st a := by
    classical
    obtain ⟨⟨x, q'⟩, hx⟩ := A.total st.1 a
    let m' := updMaxWeight A st.2 x (A.mem_weightSet_of_trans hx)
    exact ⟨(max m'.1 (supTopQ q'), (q', some m')),
      Finset.mem_image.2 ⟨⟨(x, q'), hx⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- Every transition `(x, q') ∈ A.trans q a` satisfies `x ≤ supTopQ q` and
`supTopQ q' ≤ supTopQ q`. -/
theorem supTop_step_le [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (supTopQ : Q → ℚ)
    (hsupTop : ∀ q, (supTopQ q : ℝ) = (A.withInit q).topVal valSup)
    {q q' : Q} {a : Sym} {x : ℚ} (htr : (x, q') ∈ A.trans q a) :
    x ≤ supTopQ q ∧ supTopQ q' ≤ supTopQ q := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hb_q := (valBoundedOn_six (A.withInit q)).2.1
  constructor
  · obtain ⟨ρ'⟩ := (A.withInit q').nonempty_run (ωSequence.const a)
    let ρ : Run (A.withInit q) (a ::ω ωSequence.const a) :=
      ⟨q ::ω ρ'.states, x ::ω ρ'.weights, (A.withInit_init _).symm, fun i ↦ by
        cases i with
        | zero =>
          have h0' : ρ'.states 0 = q' := by simpa using ρ'.init_eq
          change (x, ρ'.states 0) ∈ (A.withInit q).trans q a
          rw [A.withInit_trans, h0']; exact htr
        | succ k =>
          change (ρ'.weights k, ρ'.states (k + 1)) ∈ (A.withInit q).trans (ρ'.states k) _
          have h := ρ'.step k; rw [A.withInit_trans] at h ⊢; exact h⟩
    have h1 : (x : ℝ) ≤ valSup ρ.weights := get_le_valSup (fun i ↦ (ρ.weight_bounds i).2) 0
    have h2 : valSup ρ.weights ≤ (A.withInit q).topVal valSup :=
      le_trans ((A.withInit q).le_val_of_run hb_q ρ)
        ((A.withInit q).botVal_le_val_le_topVal hb_q _).2
    rw [← hsupTop q] at h2
    exact_mod_cast le_trans h1 h2
  · rw [← Rat.cast_le (K := ℝ), hsupTop q', hsupTop q, QuantAutomaton.topVal_eq_sSup]
    refine csSup_le ⟨_, ωSequence.const a, rfl⟩ ?_
    rintro _ ⟨w', rfl⟩
    refine (A.withInit q').val_le_of_forall_run fun ρ' ↦ ?_
    let ρ : Run (A.withInit q) (a ::ω w') :=
      ⟨q ::ω ρ'.states, x ::ω ρ'.weights, (A.withInit_init _).symm, fun i ↦ by
        cases i with
        | zero =>
          have h0' : ρ'.states 0 = q' := by simpa using ρ'.init_eq
          change (x, ρ'.states 0) ∈ (A.withInit q).trans q a
          rw [A.withInit_trans, h0']; exact htr
        | succ k =>
          change (ρ'.weights k, ρ'.states (k + 1)) ∈ (A.withInit q).trans (ρ'.states k) (w' k)
          have h := ρ'.step k; rw [A.withInit_trans] at h ⊢; exact h⟩
    have hge : valSup ρ'.weights ≤ valSup ρ.weights := valSup_le fun k ↦ by
      have h := get_le_valSup (fun i ↦ (ρ.weight_bounds i).2) (k + 1)
      exact h
    exact le_trans hge (le_trans ((A.withInit q).le_val_of_run hb_q ρ)
      ((A.withInit q).botVal_le_val_le_topVal hb_q _).2)

/-- Correctness of `supSafetyClosureAut`: `(supSafetyClosureAut A supTopQ).val valInf w =
realSafetyClosure (A.val valSup) w` (Table 1, `main.tex:408`). -/
theorem supSafetyClosureAut_val_eq [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (supTopQ : Q → ℚ)
    (hsupTop : ∀ q, (supTopQ q : ℝ) = (A.withInit q).topVal valSup) (w : ωSequence Sym) :
    (supSafetyClosureAut A supTopQ).val valInf w = realSafetyClosure (A.val valSup) w := by
  classical
  let B := supSafetyClosureAut A supTopQ
  have hstep_B : ∀ {st st' : Q × Option A.weightSet} {a : Sym} {y : ℚ},
      (y, st') ∈ B.trans st a →
      ∃ (x : ℚ) (hx : (x, st'.1) ∈ A.trans st.1 a),
        let m' := updMaxWeight A st.2 x (A.mem_weightSet_of_trans hx)
        st'.2 = some m' ∧ y = max m'.1 (supTopQ st'.1) := by
    intro st st' a y hy
    change (y, st') ∈ (A.trans st.1 a).attach.image _ at hy
    rcases Finset.mem_image.1 hy with ⟨⟨⟨x, q'⟩, hx⟩, _, heq⟩
    injection heq with hy_eq hst_eq
    have h1 : st'.1 = q' := congrArg Prod.fst hst_eq.symm
    have h2 : st'.2 = some (updMaxWeight A st.2 x (A.mem_weightSet_of_trans hx)) :=
      congrArg Prod.snd hst_eq.symm
    subst h1
    exact ⟨x, hx, h2, hy_eq.symm⟩
  have hbA := (valBoundedOn_six A).2.1
  have hbB := (valBoundedOn_six B).1
  apply le_antisymm
  · refine B.val_le_of_forall_run fun ρ ↦ ?_
    have hanti : ∀ i, ρ.weights (i + 1) ≤ ρ.weights i := fun i ↦ by
      obtain ⟨x0, hx0, hm0, hy0⟩ := hstep_B (ρ.step i)
      obtain ⟨x1, hx1, hm1, hy1⟩ := hstep_B (ρ.step (i + 1))
      have hst := supTop_step_le A supTopQ hsupTop hx1
      rw [hy1, hy0, updMaxWeight_val, hm0]
      simp only
      exact max_le (max_le (le_max_left _ _) (le_trans hst.1 (le_max_right _ _)))
        (le_trans hst.2 (le_max_right _ _))
    obtain ⟨N, c, hev, hge⟩ :=
      antitone_finset_eventually_const (fun i ↦ ρ.weight_mem_weightSet i) hanti
    rw [(vals_eq_of_eventually_const_ge hev hge).1, realSafetyClosure_eq_iInf_iSup]
    refine le_ciInf fun n ↦ ?_
    have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val valSup (w.take n ++ω w')) :=
      ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
    cases n with
    | zero =>
      obtain ⟨x0, hx0, hm0, hy0⟩ := hstep_B (ρ.step 0)
      have h0 : (ρ.states 0).1 = A.init := congrArg Prod.fst ρ.init_eq
      have hm0_none : (ρ.states 0).2 = none := congrArg Prod.snd ρ.init_eq
      rw [h0] at hx0
      have hst0 := supTop_step_le A supTopQ hsupTop hx0
      have hle_init : ρ.weights 0 ≤ supTopQ A.init := by
        rw [hy0, updMaxWeight_val, hm0_none]
        exact max_le hst0.1 hst0.2
      have hc_le : (c : ℝ) ≤ (A.withInit A.init).topVal valSup := by
        rw [← hsupTop A.init]
        exact_mod_cast le_trans (hge 0) hle_init
      rw [A.withInit_self] at hc_le
      have htop_eq : (⨆ w' : ωSequence Sym, A.val valSup (w.take 0 ++ω w')) = A.topVal valSup := by
        rw [A.topVal_eq_sSup]
        have : Set.range (fun w' : ωSequence Sym ↦ A.val valSup (w.take 0 ++ω w')) =
            Set.range (A.val valSup) := by
          ext y; simp
        rw [← sSup_range, this]
      rwa [htop_eq]
    | succ k =>
      let xs : ℕ → ℚ := fun i ↦ (hstep_B (ρ.step i)).choose
      have hxs_tr : ∀ i, (xs i, (ρ.states (i + 1)).1) ∈ A.trans (ρ.states i).1 (w i) :=
        fun i ↦ (hstep_B (ρ.step i)).choose_spec.choose
      have hm_eq : ∀ i, (ρ.states (i + 1)).2 = some (updMaxWeight A (ρ.states i).2 (xs i)
          (A.mem_weightSet_of_trans (hxs_tr i))) :=
        fun i ↦ (hstep_B (ρ.step i)).choose_spec.choose_spec.1
      have hw_eq : ∀ i, ρ.weights i = max (updMaxWeight A (ρ.states i).2 (xs i)
          (A.mem_weightSet_of_trans (hxs_tr i))).1 (supTopQ (ρ.states (i + 1)).1) :=
        fun i ↦ (hstep_B (ρ.step i)).choose_spec.choose_spec.2
      have hm_seen : ∀ j, ∃ i ≤ j,
          (updMaxWeight A (ρ.states j).2 (xs j) (A.mem_weightSet_of_trans (hxs_tr j))).1 =
            xs i := by
        intro j
        induction j with
        | zero =>
          refine ⟨0, le_rfl, ?_⟩
          rw [updMaxWeight_val, congrArg Prod.snd ρ.init_eq]
          rfl
        | succ t ih =>
          rw [updMaxWeight_val, hm_eq t]
          simp only
          by_cases hle : (updMaxWeight A (ρ.states t).2 (xs t)
              (A.mem_weightSet_of_trans (hxs_tr t))).1 ≤ xs (t + 1)
          · rw [max_eq_right hle]; exact ⟨t + 1, le_rfl, rfl⟩
          · rw [max_eq_left (le_of_not_ge hle)]
            rcases ih with ⟨i, hi, heq⟩
            exact ⟨i, Nat.le_succ_of_le hi, heq⟩
      have hc_le : (c : ℝ) ≤ (ρ.weights k : ℝ) := by exact_mod_cast hge k
      rw [hw_eq k] at hc_le
      have hpref : ∀ i : Fin (k + 1),
          (xs i.1, (ρ.states i.succ.1).1) ∈ A.trans (ρ.states i.castSucc.1).1 (w i.1) :=
        fun i ↦ hxs_tr i.1
      have hinit_A : (ρ.states 0).1 = A.init := congrArg Prod.fst ρ.init_eq
      rcases le_max_iff.1 (by exact_mod_cast hc_le :
          c ≤ max (updMaxWeight A (ρ.states k).2 (xs k)
            (A.mem_weightSet_of_trans (hxs_tr k))).1 (supTopQ (ρ.states (k + 1)).1)) with
          h1 | h2
      · obtain ⟨i₀, hi₀, hi₀_eq⟩ := hm_seen k
        obtain ⟨ρext, hρext_w, _⟩ := exists_run_extending_prefix A w
          (fun i : Fin (k + 1 + 1) ↦ (ρ.states i.1).1) (fun i : Fin (k + 1) ↦ xs i.1)
          hinit_A hpref (ωSequence.const (Classical.arbitrary Sym))
        have hle1 : (xs i₀ : ℝ) ≤ valSup ρext.weights := by
          have := get_le_valSup (fun j ↦ (ρext.weight_bounds j).2) i₀
          rwa [hρext_w ⟨i₀, Nat.lt_succ_of_le hi₀⟩] at this
        rw [hi₀_eq] at h1
        exact le_trans (by exact_mod_cast h1) (le_trans hle1
          (le_trans (A.le_val_of_run hbA ρext) (le_ciSup hbdd _)))
      · obtain ⟨w', _, hw'⟩ :=
        exists_ultimatelyPeriodic_topVal_valSup (A.withInit (ρ.states (k + 1)).1)
        obtain ⟨r', _, hr'eq, ρ', hρ'⟩ := exists_run_val_of_mem_weightSet
          (A.withInit (ρ.states (k + 1)).1)
          (fun _ r ↦ valSup_mem_finset (fun i ↦ r.weight_mem_weightSet i)) w'
        let ρA : Run A w :=
          ⟨⟨fun i ↦ (ρ.states i).1⟩, ⟨xs⟩, hinit_A, hxs_tr⟩
        let p := ρA.toPath 0 (k + 1)
        have hfin : p.finish = (ρ.states (k + 1)).1 := by simp [p, ρA]
        have hword : p.word = w.take (k + 1) := by
          apply List.ext_getElem
          · rw [Path.word_length, Run.toPath_length, length_take_eq]
          · intro i hi1 hi2
            rw [Run.toPath_word_getElem ρA 0 (k + 1) i (by simpa [p] using hi1), Nat.zero_add,
              getElem_take_eq]
        let ρ'' : Run (A.withInit p.finish) w' :=
          ⟨ρ'.states, ρ'.weights, by rw [ρ'.init_eq, A.withInit_init, hfin, A.withInit_init],
            fun i ↦ by have h := ρ'.step i; rw [A.withInit_trans] at h ⊢; exact h⟩
        let ρext := appendPathRun p (by simp [p, ρA, hinit_A]) ρ''
        have hsup_ge : valSup ρ'.weights ≤ valSup ρext.weights := valSup_le fun j ↦ by
          have h := get_le_valSup (fun i ↦ (ρext.weight_bounds i).2) (j + p.length)
          have hdrop : ρext.weights (j + p.length) = ρ'.weights j := by
            have := congrArg (fun s : ωSequence ℚ ↦ s j)
              (appendPathRun_weights_drop p (by simp [p, ρA, hinit_A]) ρ'')
            exact this
          rwa [hdrop] at h
        have hval_eq : valSup ρ'.weights = (supTopQ (ρ.states (k + 1)).1 : ℝ) := by
          rw [hsupTop, ← hw', hr'eq, hρ']
        have hle_ext : (supTopQ (ρ.states (k + 1)).1 : ℝ) ≤
          A.val valSup (w.take (k + 1) ++ω w') := by
          rw [← hword, ← hval_eq]
          exact le_trans hsup_ge (A.le_val_of_run hbA ρext)
        exact le_trans (by exact_mod_cast h2) (le_trans hle_ext (le_ciSup hbdd w'))
  · -- Lower bound via Kőnig's lemma on `B`
    let R : ℝ := realSafetyClosure (A.val valSup) w
    have hgood : ∀ m : ℕ, HasGoodPrefix B (fun _ _ y _ ↦ R ≤ (y : ℝ)) w 0 B.init m := by
      intro m
      have hR_le : R ≤ ⨆ w' : ωSequence Sym, A.val valSup (w.take m ++ω w') := by
        dsimp only [R]
        rw [realSafetyClosure_eq_iInf_iSup]
        refine ciInf_le ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ m
        have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val valSup (w.take k ++ω w')) :=
          ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
        exact le_trans (A.val_mem_Icc hbA (w.take k ++ω w)).1 (le_ciSup hbdd w)
      -- Since `A.val valSup` takes values in the finite set `A.weightSet`, the sup is attained
      let T : Finset ℚ := A.weightSet.filter fun r ↦
        ∃ w' : ωSequence Sym, A.val valSup (w.take m ++ω w') = (r : ℝ)
      let w₀ : ωSequence Sym := ωSequence.const (Classical.arbitrary Sym)
      obtain ⟨r₀, hr₀S, hr₀, _⟩ := exists_run_val_of_mem_weightSet A
        (fun _ r ↦ valSup_mem_finset (fun i ↦ r.weight_mem_weightSet i)) (w.take m ++ω w₀)
      have hTne : T.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨hr₀S, w₀, hr₀⟩⟩
      let rmax : ℚ := T.max' hTne
      obtain ⟨_, wOpt, hwOpt⟩ := Finset.mem_filter.1 (Finset.max'_mem T hTne)
      have hsup_le : (⨆ w' : ωSequence Sym, A.val valSup (w.take m ++ω w')) ≤ (rmax : ℝ) := by
        rw [iSup]
        refine csSup_le ⟨_, w₀, rfl⟩ ?_
        rintro _ ⟨w', rfl⟩
        obtain ⟨r', hr'S, hr', _⟩ := exists_run_val_of_mem_weightSet A
          (fun _ r ↦ valSup_mem_finset (fun i ↦ r.weight_mem_weightSet i)) (w.take m ++ω w')
        dsimp only
        rw [hr']
        exact_mod_cast Finset.le_max' T r' (Finset.mem_filter.2 ⟨hr'S, w', hr'⟩)
      have hR_rmax : R ≤ (rmax : ℝ) := le_trans hR_le hsup_le
      obtain ⟨r', _, hr'eq, ρA, hρA⟩ := exists_run_val_of_mem_weightSet A
        (fun _ r ↦ valSup_mem_finset (fun i ↦ r.weight_mem_weightSet i)) (w.take m ++ω wOpt)
      have hR_ρA : R ≤ valSup ρA.weights := by linarith
      -- Lift `ρA` to a run `ρB` of `B` on `w.take m ++ω wOpt`
      let mseq : ℕ → Option A.weightSet :=
        Nat.rec none fun k prev ↦
          some (updMaxWeight A prev (ρA.weights k) (ρA.weight_mem_weightSet k))
      have hstep_lift : ∀ k, (max (updMaxWeight A (mseq k) (ρA.weights k)
            (ρA.weight_mem_weightSet k)).1 (supTopQ (ρA.states (k + 1))),
            (ρA.states (k + 1), mseq (k + 1))) ∈
          B.trans (ρA.states k, mseq k) ((w.take m ++ω wOpt) k) := fun k ↦
        Finset.mem_image.2 ⟨⟨(ρA.weights k, ρA.states (k + 1)), ρA.step k⟩,
          Finset.mem_attach _ _, rfl⟩
      have hwt_ge_R : ∀ k, R ≤ (max (updMaxWeight A (mseq k) (ρA.weights k)
          (ρA.weight_mem_weightSet k)).1 (supTopQ (ρA.states (k + 1))) : ℝ) := fun k ↦ by
        have hm_ge : ∀ i ≤ k, ρA.weights i ≤
            (updMaxWeight A (mseq k) (ρA.weights k) (ρA.weight_mem_weightSet k)).1 := by
          intro i hi
          induction k with
          | zero =>
            have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
            subst hi0; rw [updMaxWeight_val]
          | succ t ih =>
            rw [updMaxWeight_val]
            rcases Nat.eq_or_lt_of_le hi with rfl | hlt
            · exact le_max_right _ _
            · exact le_trans (ih (Nat.lt_succ_iff.1 hlt)) (le_max_left _ _)
        obtain ⟨r'', _, hr''_eq⟩ := valSup_mem_finset (fun i ↦ ρA.weight_mem_weightSet i)
        have hle_val : valSup ρA.weights ≤
            (max (updMaxWeight A (mseq k) (ρA.weights k)
              (ρA.weight_mem_weightSet k)).1 (supTopQ (ρA.states (k + 1))) : ℝ) := by
          refine valSup_le fun i ↦ ?_
          by_cases hik : i ≤ k
          · exact_mod_cast le_trans (hm_ge i hik) (le_max_left _ _)
          · push Not at hik
            let ρtail : Run (A.withInit (ρA.states (k + 1))) ((w.take m ++ω wOpt).drop (k + 1)) :=
              ⟨ρA.states.drop (k + 1), ρA.weights.drop (k + 1), by
                  change ρA.states (0 + (k + 1)) = (A.withInit (ρA.states (k + 1))).init
                  simp,
                fun j ↦ by
                  change (ρA.weights (j + (k + 1)), ρA.states (j + 1 + (k + 1))) ∈
                    (A.withInit _).trans (ρA.states (j + (k + 1)))
                      ((w.take m ++ω wOpt) (j + (k + 1)))
                  rw [A.withInit_trans]
                  have h1 : j + 1 + (k + 1) = (j + (k + 1)) + 1 := by omega
                  rw [h1]
                  exact ρA.step (j + (k + 1))⟩
            have hi_eq : ρA.weights i = ρtail.weights (i - (k + 1)) := by
              change ρA.weights i = ρA.weights (i - (k + 1) + (k + 1))
              rw [Nat.sub_add_cancel hik]
            have h1 : (ρA.weights i : ℝ) ≤ valSup ρtail.weights := by
              rw [hi_eq]; exact get_le_valSup (fun j ↦ (ρtail.weight_bounds j).2) (i - (k + 1))
            have h2 : valSup ρtail.weights ≤ (supTopQ (ρA.states (k + 1)) : ℝ) := by
              rw [hsupTop]
              exact le_trans ((A.withInit _).le_val_of_run (valBoundedOn_six _).2.1 ρtail)
                ((A.withInit _).botVal_le_val_le_topVal (valBoundedOn_six _).2.1 _).2
            exact le_trans (le_trans h1 h2) (by exact_mod_cast le_max_right _ _)
        exact le_trans hR_ρA hle_val
      have haux : ∀ k (hk : k ≤ m),
          HasGoodPrefix B (fun _ _ y _ ↦ R ≤ (y : ℝ)) w k (ρA.states k, mseq k) (m - k) := by
        intro k hk
        induction hrem : m - k generalizing k with
        | zero => rw [hasGoodPrefix_zero]; trivial
        | succ t ih =>
          have hklt : k < m := by omega
          have hlen : k < (w.take m).length := by rwa [length_take_eq]
          have htr := hstep_lift k
          rw [appendωSequence_get_lt _ _ hlen, getElem_take_eq] at htr
          rw [hasGoodPrefix_succ]
          exact ⟨_, _, htr, by rw [Rat.cast_max]; exact hwt_ge_R k, ih (k +
            1) (by omega) (by omega)⟩
      simpa [B, supSafetyClosureAut, mseq, ρA.init_eq] using haux 0 (Nat.zero_le m)
    obtain ⟨ρOpt, hρOpt⟩ := exists_good_run_of_forall_prefix B (fun _ _ y _ ↦ R ≤ (y : ℝ)) w hgood
    exact le_trans (le_valInf hρOpt) (B.le_val_of_run hbB ρOpt)

end SupSafetyClosure

/-! ### Liveness Characterization for All Seven Value Functions (`main.tex:444-447`) -/

section LivenessCharacterization

/-- General liveness characterization when every prefix supremum is attained (`main.tex:447`):
`A` is live iff `realSafetyClosure (A.val f) w = A.topVal f` for all `w`. -/
theorem isLive_automaton_iff_of_prefix_attained [Nonempty Sym] (A : QuantAutomaton Sym Q)
    {f : ωSequence ℚ → ℝ} {L U : ℝ} (hb : ValBoundedOn A f L U)
    (hatt : ∀ u : List Sym, ∃ w' : ωSequence Sym,
      A.val f (u ++ω w') = ⨆ w'' : ωSequence Sym, A.val f (u ++ω w'')) :
    IsLive (A.toProperty f hb) ↔
      ∀ w : ωSequence Sym, realSafetyClosure (A.val f) w = A.topVal f := by
  constructor
  · intro hlive w
    have hle : realSafetyClosure (A.val f) w ≤ A.topVal f := by
      have h := (safetyClosure (A.toProperty f hb) w).2
      rw [coe_safetyClosure_toProperty] at h
      exact EReal.coe_le_coe_iff.1 h
    apply le_antisymm hle
    by_contra hlt
    push Not at hlt
    have hbdd_n : ∀ n, BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val f (w.take n ++ω w')) :=
      fun n ↦ ⟨U, Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hb _).2⟩
    have hne : (Set.range fun n : ℕ ↦ ⨆ w' : ωSequence Sym, A.val f (w.take n ++ω w')).Nonempty :=
      ⟨_, 0, rfl⟩
    rw [realSafetyClosure_eq_iInf_iSup, iInf] at hlt
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt hne hlt
    obtain ⟨w', hw'⟩ := hatt (w.take N)
    let wOpt := w.take N ++ω w'
    have hwOpt_lt : A.toProperty f hb wOpt < ⊤ := by
      change (A.toProperty f hb wOpt).1 < (A.topVal f : EReal)
      rw [A.coe_toProperty]
      exact EReal.coe_lt_coe_iff.2 (hw'.symm ▸ hN)
    have hlt_sc := (isLive_iff_lt_safetyClosure (A.toProperty f hb)).1 hlive wOpt hwOpt_lt
    have hsc_le : realSafetyClosure (A.val f) wOpt ≤ A.val f wOpt := by
      rw [hw']
      have htake : wOpt.take N = w.take N := by
        apply List.ext_getElem
        · rw [length_take_eq, length_take_eq]
        · intro i hi1 hi2
          rw [getElem_take_eq, getElem_take_eq]
          exact (appendωSequence_get_lt (w.take N) w' hi2).trans (getElem_take_eq N w hi2)
      have hbdd_n' : ∀ k : ℕ,
          BddAbove (Set.range fun w'' : ωSequence Sym ↦ A.val f (wOpt.take k ++ω w'')) :=
        fun k ↦ ⟨U, Set.forall_mem_range.2 fun w'' ↦ (A.val_mem_Icc hb _).2⟩
      have h1 : realSafetyClosure (A.val f) wOpt ≤
          ⨆ w'' : ωSequence Sym, A.val f (wOpt.take N ++ω w'') := by
        rw [realSafetyClosure_eq_iInf_iSup]
        refine ciInf_le ⟨L, Set.forall_mem_range.2 fun k ↦ ?_⟩ N
        exact le_trans (A.val_mem_Icc hb (wOpt.take k ++ω wOpt)).1 (le_ciSup (hbdd_n' k) wOpt)
      rwa [htake] at h1
    have hcoe_lt : (A.toProperty f hb wOpt).1 < (safetyClosure (A.toProperty f hb) wOpt).1 := hlt_sc
    rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe_lt
    exact not_lt_of_ge hsc_le (EReal.coe_lt_coe_iff.1 hcoe_lt)
  · intro hall
    refine isLive_of_safetyClosure_eq_top fun w ↦ Subtype.ext ?_
    rw [coe_safetyClosure_toProperty, hall w]
    rfl

/-- Helper: every prefix supremum of a prefix-independent automaton is attained. -/
private theorem prefix_sup_attained_of_pi [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (topQ : Q → ℚ)
    (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f)
    (hattQ : ∀ q : Q, ∃ w' : ωSequence Sym, ∃ ρ' : Run (A.withInit q) w',
      f ρ'.weights = (A.withInit q).topVal f) (u : List Sym) :
    ∃ w' : ωSequence Sym, A.val f (u ++ω w') = ⨆ w'' : ωSequence Sym, A.val f (u ++ω w'') := by
  classical
  rw [iSup_val_append_eq_max_topVal A hb hpi topQ htopQ u]
  let S := (reachStates A u).image topQ
  have hSne : S.Nonempty := (reachStates_nonempty A u).image topQ
  obtain ⟨qOpt, hqOptMem, hqOptEq⟩ := Finset.mem_image.1 (Finset.max'_mem S hSne)
  rcases (mem_reachStates_iff A u qOpt).1 hqOptMem with ⟨p, hinit, hword, hfin⟩
  obtain ⟨w', ρ', hρ'⟩ := hattQ qOpt
  let ρ'' : Run (A.withInit p.finish) w' :=
    ⟨ρ'.states, ρ'.weights, by rw [ρ'.init_eq, A.withInit_init, hfin, A.withInit_init],
      fun i ↦ by have h := ρ'.step i; rw [A.withInit_trans] at h ⊢; exact h⟩
  let ρ := appendPathRun p hinit ρ''
  have hfeq : f ρ.weights = (A.withInit qOpt).topVal f := by
    have h1 := hpi ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
      (fun i ↦ (ρ.weight_bounds i).2) p.length
    rw [appendPathRun_weights_drop] at h1
    exact h1.symm.trans hρ'
  have hbA : ValBoundedOn A f A.minWeight A.maxWeight := by
    simpa [A.withInit_self] using hb A.init
  have hbdd : BddAbove (Set.range fun w'' : ωSequence Sym ↦ A.val f (u ++ω w'')) :=
    ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w'' ↦ (A.val_mem_Icc hbA _).2⟩
  refine ⟨w', le_antisymm ?_ ?_⟩
  · rw [← iSup_val_append_eq_max_topVal A hb hpi topQ htopQ u]
    exact le_ciSup hbdd w'
  · rw [← hqOptEq, htopQ qOpt, ← hfeq, ← hword]
    exact A.le_val_of_run hbA ρ

/-- Liveness characterization for all six non-discounted value functions (`main.tex:447`):
`A` is live iff `realSafetyClosure (A.val f) w = A.topVal f` for all `w`. -/
theorem isLive_automaton_iff_six [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    (IsLive (A.toProperty valInf (valBoundedOn_six A).1) ↔
      ∀ w, realSafetyClosure (A.val valInf) w = A.topVal valInf) ∧
    (IsLive (A.toProperty valSup (valBoundedOn_six A).2.1) ↔
      ∀ w, realSafetyClosure (A.val valSup) w = A.topVal valSup) ∧
    (IsLive (A.toProperty valLimInf (valBoundedOn_six A).2.2.1) ↔
      ∀ w, realSafetyClosure (A.val valLimInf) w = A.topVal valLimInf) ∧
    (IsLive (A.toProperty valLimSup (valBoundedOn_six A).2.2.2.1) ↔
      ∀ w, realSafetyClosure (A.val valLimSup) w = A.topVal valLimSup) ∧
    (IsLive (A.toProperty valLimInfAvg (valBoundedOn_six A).2.2.2.2.1) ↔
      ∀ w, realSafetyClosure (A.val valLimInfAvg) w = A.topVal valLimInfAvg) ∧
    (IsLive (A.toProperty valLimSupAvg (valBoundedOn_six A).2.2.2.2.2) ↔
      ∀ w, realSafetyClosure (A.val valLimSupAvg) w = A.topVal valLimSupAvg) := by
  classical
  have hb := valBoundedOn_six A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `valInf`: safe, so `realSafetyClosure = A.val`
    constructor
    · intro hlive w
      rw [safetyClosure_eq_self_valInf]
      by_contra hne
      have hlt : A.val valInf w < A.topVal valInf :=
        lt_of_le_of_ne (A.botVal_le_val_le_topVal hb.1 w).2 hne
      have hlt' : A.toProperty valInf hb.1 w < ⊤ := by
        change (A.toProperty valInf hb.1 w).1 < (A.topVal valInf : EReal)
        rw [A.coe_toProperty]; exact EReal.coe_lt_coe_iff.2 hlt
      have hsc := (isLive_iff_lt_safetyClosure _).1 hlive w hlt'
      have hcoe : (A.toProperty valInf hb.1 w).1 < (safetyClosure (A.toProperty valInf hb.1) w).1 :=
        hsc
      rw [A.coe_toProperty, coe_safetyClosure_toProperty, safetyClosure_eq_self_valInf] at hcoe
      exact lt_irrefl _ hcoe
    · intro hall
      refine isLive_of_safetyClosure_eq_top fun w ↦ Subtype.ext ?_
      rw [coe_safetyClosure_toProperty, hall w]; rfl
  · -- `valSup`: finite-range attainment for every prefix
    refine isLive_automaton_iff_of_prefix_attained A hb.2.1 fun u ↦ ?_
    let T : Finset ℚ := A.weightSet.filter fun r ↦
      ∃ w' : ωSequence Sym, A.val valSup (u ++ω w') = (r : ℝ)
    let w₀ : ωSequence Sym := ωSequence.const (Classical.arbitrary Sym)
    obtain ⟨r₀, hr₀S, hr₀, _⟩ := exists_run_val_of_mem_weightSet A
      (fun _ r ↦ valSup_mem_finset (fun i ↦ r.weight_mem_weightSet i)) (u ++ω w₀)
    have hTne : T.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨hr₀S, w₀, hr₀⟩⟩
    obtain ⟨_, wOpt, hwOpt⟩ := Finset.mem_filter.1 (Finset.max'_mem T hTne)
    refine ⟨wOpt, le_antisymm ?_ ?_⟩
    · have hbdd : BddAbove (Set.range fun w'' : ωSequence Sym ↦ A.val valSup (u ++ω w'')) :=
        ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w'' ↦ (A.val_mem_Icc hb.2.1 _).2⟩
      exact le_ciSup hbdd wOpt
    · rw [iSup]
      refine csSup_le ⟨_, w₀, rfl⟩ ?_
      rintro _ ⟨w'', rfl⟩
      obtain ⟨r'', hr''S, hr'', _⟩ := exists_run_val_of_mem_weightSet A
        (fun _ r ↦ valSup_mem_finset (fun i ↦ r.weight_mem_weightSet i)) (u ++ω w'')
      dsimp only
      rw [hr'', hwOpt]
      exact_mod_cast Finset.le_max' T r'' (Finset.mem_filter.2 ⟨hr''S, w'', hr''⟩)
  · -- `valLimInf`
    let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.1.choose
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimInf :=
      fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.1.choose_spec.symm
    refine isLive_automaton_iff_of_prefix_attained A hb.2.2.1
      (prefix_sup_attained_of_pi A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.1)
        isPrefixIndep_valLimInf topQ htopQ fun q ↦ ?_)
    obtain ⟨w', _, hw'⟩ := exists_ultimatelyPeriodic_topVal_valLimInf (A.withInit q)
    obtain ⟨r', _, hr'eq, ρ', hρ'⟩ := exists_run_val_of_mem_weightSet (A.withInit q)
      (fun _ r ↦ by obtain ⟨x, hx, heq, _, _⟩ := valLimInf_mem_finset
                      (fun i ↦ r.weight_mem_weightSet i); exact ⟨x, hx, heq⟩) w'
    exact ⟨w', ρ', by linarith⟩
  · -- `valLimSup`
    let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.2.1.choose
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimSup :=
      fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.2.1.choose_spec.symm
    refine isLive_automaton_iff_of_prefix_attained A hb.2.2.2.1
      (prefix_sup_attained_of_pi A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.1)
        isPrefixIndep_valLimSup topQ htopQ fun q ↦ ?_)
    obtain ⟨w', _, hw'⟩ := exists_ultimatelyPeriodic_topVal_valLimSup (A.withInit q)
    obtain ⟨r', _, hr'eq, ρ', hρ'⟩ := exists_run_val_of_mem_weightSet (A.withInit q)
      (fun _ r ↦ by obtain ⟨x, hx, heq, _, _⟩ := valLimSup_mem_finset
                      (fun i ↦ r.weight_mem_weightSet i); exact ⟨x, hx, heq⟩) w'
    exact ⟨w', ρ', by linarith⟩
  · -- `valLimInfAvg`
    let topQ : Q → ℚ := fun q ↦ (A.withInit q).maxMeanCycle
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimInfAvg :=
      fun q ↦ (topVal_limitAvg_eq_maxMeanCycle (A.withInit q)).1.symm
    refine isLive_automaton_iff_of_prefix_attained A hb.2.2.2.2.1
      (prefix_sup_attained_of_pi A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.2.1)
        isPrefixIndep_valLimInfAvg topQ htopQ fun q ↦ ?_)
    obtain ⟨htop, _, stem, cyc, hinit, hjoin, hclosed, hpos, hmean⟩ :=
      topVal_limitAvg_eq_maxMeanCycle (A.withInit q)
    exact ⟨_, lassoRun stem cyc hinit hjoin hclosed hpos,
      by rw [(lassoRun_valLimAvg stem cyc hinit hjoin hclosed hpos).1, hmean, htop]⟩
  · -- `valLimSupAvg`
    let topQ : Q → ℚ := fun q ↦ (A.withInit q).maxMeanCycle
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimSupAvg :=
      fun q ↦ (topVal_limitAvg_eq_maxMeanCycle (A.withInit q)).2.1.symm
    refine isLive_automaton_iff_of_prefix_attained A hb.2.2.2.2.2
      (prefix_sup_attained_of_pi A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.2.2)
        isPrefixIndep_valLimSupAvg topQ htopQ fun q ↦ ?_)
    obtain ⟨_, htop, stem, cyc, hinit, hjoin, hclosed, hpos, hmean⟩ :=
      topVal_limitAvg_eq_maxMeanCycle (A.withInit q)
    exact ⟨_, lassoRun stem cyc hinit hjoin hclosed hpos,
      by rw [(lassoRun_valLimAvg stem cyc hinit hjoin hclosed hpos).2, hmean, htop]⟩

/-- Liveness characterization for `valDSum lam` (`main.tex:447`): since every `DSum_λ`-automaton
is safe, `A` is live iff `realSafetyClosure (A.val (valDSum lam)) w = A.topVal (valDSum lam)`
for all `w`. -/
theorem isLive_automaton_iff_dsum [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsLive (A.toProperty (valDSum lam) (valBoundedOn_dsum A h0 h1)) ↔
      ∀ w, realSafetyClosure (A.val (valDSum lam)) w = A.topVal (valDSum lam) := by
  have hb := valBoundedOn_dsum A h0 h1
  constructor
  · intro hlive w
    rw [safetyClosure_eq_self_valDSum A h0 h1]
    by_contra hne
    have hlt : A.val (valDSum lam) w < A.topVal (valDSum lam) :=
      lt_of_le_of_ne (A.botVal_le_val_le_topVal hb w).2 hne
    have hlt' : A.toProperty (valDSum lam) hb w < ⊤ := by
      change (A.toProperty (valDSum lam) hb w).1 < (A.topVal (valDSum lam) : EReal)
      rw [A.coe_toProperty]; exact EReal.coe_lt_coe_iff.2 hlt
    have hsc := (isLive_iff_lt_safetyClosure _).1 hlive w hlt'
    have hcoe : (A.toProperty (valDSum lam) hb w).1 <
        (safetyClosure (A.toProperty (valDSum lam) hb) w).1 := hsc
    rw [A.coe_toProperty, coe_safetyClosure_toProperty,
      safetyClosure_eq_self_valDSum A h0 h1] at hcoe
    exact lt_irrefl _ hcoe
  · intro hall
    refine isLive_of_safetyClosure_eq_top fun w ↦ Subtype.ext ?_
    rw [coe_safetyClosure_toProperty, hall w]; rfl

end LivenessCharacterization

/-! ### Safety-Liveness Decomposition: Safe Classes (`Inf`, `DSum_λ`) and `Sup` -/

section SafeClassDecomposition

/-- One-state constant quantitative automaton emitting weight `c : ℚ` on every transition. -/
def constAut (Sym : Type*) (c : ℚ) : QuantAutomaton Sym Unit where
  init := ()
  trans _ _ := {(c, ())}
  total _ _ := ⟨(c, ()), Finset.mem_singleton_self _⟩

/-- `constAut Sym c` is deterministic. -/
theorem constAut_isDeterministic (Sym : Type*) (c : ℚ) : (constAut Sym c).IsDeterministic := by
  rw [QuantAutomaton.isDeterministic_iff]
  intro _ _
  exact Finset.card_singleton _

/-- Every run of `constAut Sym c` has constant weight `c`. -/
theorem constAut_val_eq (Sym : Type*) (c : ℚ) (f : ωSequence ℚ → ℝ) (w : ωSequence Sym) :
    (constAut Sym c).val f w = f (ωSequence.const c) := by
  let ρ : Run (constAut Sym c) w :=
    ⟨ωSequence.const (), ωSequence.const c, rfl, fun _ ↦ Finset.mem_singleton_self _⟩
  exact (constAut Sym c).val_eq_of_isDeterministic (constAut_isDeterministic Sym c) f ρ

/-- Safety-liveness decomposition for `Inf`-automata (Table 1 `$O(1)$`): `A` itself is safe and
`constAut Sym topA` is a live `Inf`-automaton with `A(w) = min(SafetyCl(A)(w), C(w))`. -/
theorem exists_safetyLiveness_decomp_valInf [Fintype Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ (C : QuantAutomaton Sym Unit),
      IsLive (C.toProperty valInf (valBoundedOn_six C).1) ∧
      ∀ w, A.val valInf w = min (realSafetyClosure (A.val valInf) w) (C.val valInf w) := by
  let _ := Fintype.ofFinite Q
  obtain ⟨r, hr⟩ := (exists_rat_topVal_six A).1
  let C := constAut Sym r
  have hC_val : ∀ w, C.val valInf w = A.topVal valInf := fun w ↦ by
    rw [constAut_val_eq, valInf_const, ← hr]
  have hC_top : C.topVal valInf = A.topVal valInf := by
    rw [QuantAutomaton.topVal_eq_sSup]
    have : Set.range (C.val valInf) = {A.topVal valInf} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff, hC_val]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨ωSequence.const (Classical.arbitrary Sym), h.symm⟩⟩
    rw [this, csSup_singleton]
  refine ⟨C, (isLive_automaton_iff_six C).1.2 fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [safetyClosure_eq_self_valInf, hC_val, hC_top]
  · rw [safetyClosure_eq_self_valInf, hC_val]
    exact (min_eq_left (A.botVal_le_val_le_topVal (valBoundedOn_six A).1 w).2).symm

/-- Safety-liveness decomposition for `DSum_λ`-automata (Table 1 `$O(1)`): `A` itself is safe and
`constAut Sym ((1 - lam) * topA)` is a live `DSum_λ`-automaton with
`A(w) = min(SafetyCl(A)(w), C(w))`. -/
theorem exists_safetyLiveness_decomp_valDSum [Fintype Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ (C : QuantAutomaton Sym Unit),
      IsLive (C.toProperty (valDSum lam) (valBoundedOn_dsum C h0 h1)) ∧
      ∀ w, A.val (valDSum lam) w =
        min (realSafetyClosure (A.val (valDSum lam)) w) (C.val (valDSum lam) w) := by
  let _ := Fintype.ofFinite Q
  obtain ⟨_, _, _, r, hr⟩ := exists_ultimatelyPeriodic_topVal_valDSum A h0 h1
  let C := constAut Sym ((1 - lam) * r)
  have h1m : (1 : ℝ) - (lam : ℝ) ≠ 0 := by
    have : (lam : ℝ) < 1 := by exact_mod_cast h1
    linarith
  have hC_val : ∀ w, C.val (valDSum lam) w = A.topVal (valDSum lam) := fun w ↦ by
    rw [constAut_val_eq, valDSum_const h0 h1, hr]
    push_cast
    exact mul_div_cancel_left₀ (r : ℝ) h1m
  have hC_top : C.topVal (valDSum lam) = A.topVal (valDSum lam) := by
    rw [QuantAutomaton.topVal_eq_sSup]
    have : Set.range (C.val (valDSum lam)) = {A.topVal (valDSum lam)} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff, hC_val]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨ωSequence.const (Classical.arbitrary Sym), h.symm⟩⟩
    rw [this, csSup_singleton]
  refine ⟨C, (isLive_automaton_iff_dsum C h0 h1).2 fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [safetyClosure_eq_self_valDSum C h0 h1, hC_val, hC_top]
  · rw [safetyClosure_eq_self_valDSum A h0 h1, hC_val]
    exact (min_eq_left (A.botVal_le_val_le_topVal (valBoundedOn_dsum A h0 h1) w).2).symm

end SafeClassDecomposition

end Papers.arxiv_2501_16088

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibashis Guha, Anirban Majumdar, Prince
   Mathew, A. V. Sreejith, "Scalable Learning of One-Counter Automata via State-Merging
   Algorithms", arXiv:2509.05762, https://arxiv.org/abs/2509.05762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05762.ActiveLearning

import Mathlib.Tactic.Linarith

/-!
# Worked Examples, Figures 1–4, and Non-Vacuity Witnesses

This module formalizes the concrete examples and figure automata of *Scalable Learning of
One-Counter Automata via State-Merging Algorithms* (`arXiv:2509.05762`) and provides
non-degenerate intended-domain witnesses for the main theorems:

- Binary alphabet `AB = {a, b}` with `a < b`
- Example 1 (`main.tex:384-386`) and Example 2 (`eg:opni-example`, `main.tex:698-712`) with
  the Figure 1d output DROCA (`fig:opni-output`) and joint non-vacuity of `theorem_opni_correct`
- Figure 3 (`ex:droca` and `obtable`, `main.tex:998-1051`): 4-state DROCA recognizing
  `{a^n b^m | m > n}` and its `1`-closed, `1`-consistent observation table
- Figure 4 (`ex:voca` and `obtableVoca`, `main.tex:1054-1097`): 3-state VOCA recognizing
  `{a^n b^m | 1 ≤ m ≤ n}` (with explicit witness `¬ exVoca.Accepts []` noting the figure
  caption slip `m ≤ n`), its `1`-closed, `1`-consistent observation table, and joint non-vacuity
  of `theorem_opniVoca_correct`

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_05762

/-! ## Binary Alphabet `{a, b}` -/

/-- The two-letter alphabet `{a, b}` used in Examples 1–2 and Figures 1–4. -/
inductive AB : Type
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  deriving DecidableEq, Repr

namespace AB

/-- Canonical equivalence `AB ≃ Fin 2` sending `a ↦ 0` and `b ↦ 1`. -/
def equivFin2 : AB ≃ Fin 2 where
  toFun
    | .a => 0
    | .b => 1
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl

instance instFintypeAB : Fintype AB :=
  Fintype.ofEquiv (Fin 2) equivFin2.symm

instance instLinearOrderAB : LinearOrder AB :=
  let lo := LinearOrder.lift' equivFin2 equivFin2.injective
  { lo with
    toDecidableEq := inferInstance
    compare := fun x y =>
      @compareOfLessAndEq AB x y lo.toLT (lo.toDecidableLT x y) inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

end AB

/-! ## Example 1 (`main.tex:384-386`) and Example 2 (`eg:opni-example`, `main.tex:698-712`) -/

/-- Sample set `S = ({ab, bb}, {a, b})` from Example 2 (`eg:opni-example`, `main.tex:700`). -/
def opniExampleSample : SampleSet AB where
  pos := {[.a, .b], [.b, .b]}
  neg := {[.a], [.b]}

/-- Counter-effect function `ce = {ε ↦ 0, a ↦ 1, b ↦ 0, ab ↦ 0, bb ↦ 1}` from Examples 1 and 2
(`main.tex:385, 700`). -/
def opniExampleCe : List AB → ℕ
  | [] => 0
  | [.a] => 1
  | [.b] => 0
  | [.a, .b] => 0
  | [.b, .b] => 1
  | _ => 0

/-- `opniExampleSample` is consistent (`S_+ ∩ S_- = ∅`). -/
theorem opniExampleSample_isConsistent : opniExampleSample.IsConsistent := by
  rw [SampleSet.isConsistent_iff]
  intro w hpos hneg
  simp only [opniExampleSample, Finset.mem_insert, Finset.mem_singleton] at hpos hneg
  rcases hpos with rfl | rfl <;> rcases hneg with h | h <;> cases h

/-- Exact prefix set `Pref(S) = {ε, a, b, ab, bb}` for `opniExampleSample`. -/
theorem prefixes_opniExampleSample_all :
    prefixes opniExampleSample.all = {[], [.a], [.b], [.a, .b], [.b, .b]} := by
  ext w
  rw [mem_prefixes]
  simp only [SampleSet.mem_all, opniExampleSample, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, (rfl | rfl) | (rfl | rfl), hpref⟩
    · rcases List.prefix_cons_iff.mp hpref with rfl | ⟨t, rfl, ht⟩
      · simp
      · rcases List.prefix_cons_iff.mp ht with rfl | ⟨s, rfl, hs⟩
        · simp
        · rw [List.prefix_nil.mp hs]; simp
    · rcases List.prefix_cons_iff.mp hpref with rfl | ⟨t, rfl, ht⟩
      · simp
      · rcases List.prefix_cons_iff.mp ht with rfl | ⟨s, rfl, hs⟩
        · simp
        · rw [List.prefix_nil.mp hs]; simp
    · rcases List.prefix_cons_iff.mp hpref with rfl | ⟨t, rfl, ht⟩
      · simp
      · rw [List.prefix_nil.mp ht]; simp
    · rcases List.prefix_cons_iff.mp hpref with rfl | ⟨t, rfl, ht⟩
      · simp
      · rw [List.prefix_nil.mp ht]; simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[.a, .b], Or.inl (Or.inl rfl), List.nil_prefix⟩
    · exact ⟨[.a, .b], Or.inl (Or.inl rfl), ⟨[.b], rfl⟩⟩
    · exact ⟨[.b, .b], Or.inl (Or.inr rfl), ⟨[.b], rfl⟩⟩
    · exact ⟨[.a, .b], Or.inl (Or.inl rfl), List.prefix_rfl⟩
    · exact ⟨[.b, .b], Or.inl (Or.inr rfl), List.prefix_rfl⟩

/-- `opniExampleCe` is a valid counter-effect function on `opniExampleSample`. -/
theorem opniExampleCe_valid : ValidCounterEffect opniExampleSample opniExampleCe := by
  rw [validCounterEffect_iff]
  refine ⟨rfl, fun w x hwx => ?_⟩
  rw [prefixes_opniExampleSample_all] at hwx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwx
  rcases hwx with h | h | h | h | h
  · exact (List.append_ne_nil_of_right_ne_nil w (by simp) h).elim
  · cases w with
    | nil =>
        simp only [List.nil_append, List.cons.injEq, and_true] at h
        subst h
        exact ⟨.inc, by simp, by simp [opniExampleCe]⟩
    | cons c cs => cases cs <;> simp at h
  · cases w with
    | nil =>
        simp only [List.nil_append, List.cons.injEq, and_true] at h
        subst h
        exact ⟨.zero, by simp, by simp [opniExampleCe]⟩
    | cons c cs => cases cs <;> simp at h
  · cases w with
    | nil => simp at h
    | cons c cs =>
        cases cs with
        | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨.dec, by simp [opniExampleCe], by simp [opniExampleCe]⟩
        | cons d ds => cases ds <;> simp at h
  · cases w with
    | nil => simp at h
    | cons c cs =>
        cases cs with
        | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨.inc, by simp, by simp [opniExampleCe]⟩
        | cons d ds => cases ds <;> simp at h

/-- Example 1 (`main.tex:385`): `Act(a) = (1, x, -1)`. -/
theorem example1_act_a :
    act opniExampleSample opniExampleCe [.a] =
      ⟨1, fun x => match x with | .a => none | .b => some .dec⟩ := by
  refine ActionTuple.ext ?_ (funext fun σ => ?_)
  · rw [act_sign, show opniExampleCe [.a] = 1 from rfl, counterSign_of_pos Nat.one_pos]
  · cases σ
    · rw [act_effect_of_not_mem]
      rw [prefixes_opniExampleSample_all]
      decide
    · rw [act_effect_of_mem]
      · exact (counterOpOfDiff_eq_some_iff _ _ _).mpr (by simp [opniExampleCe])
      · rw [prefixes_opniExampleSample_all]
        decide

/-- Example 1 (`main.tex:386`): `Enc(ab) = a^0 b^1`. -/
theorem example1_enc_ab :
    enc opniExampleCe [.a, .b] = [⟨.a, 0⟩, ⟨.b, 1⟩] := by
  have h1 : ([AB.a, AB.b] : List AB) = [.a] ++ [.b] := rfl
  rw [h1, enc_append_singleton (by rfl), enc_singleton]
  have ha : opniExampleCe [.a] = 1 := rfl
  rw [ha, counterSign_of_pos Nat.one_pos]
  rfl

/-- Example 2 (`eg:opni-example`, `main.tex:707`): `Act(ε) = r = (0, +1, 0)` and
`Act(b) = u = (0, x, +1)` are not similar (`r ≁ u`), whereas `Act(ε) ~ Act(a)`. -/
theorem example2_similarity :
    ¬ (act opniExampleSample opniExampleCe []).Similar
        (act opniExampleSample opniExampleCe [.b]) ∧
    (act opniExampleSample opniExampleCe []).Similar
        (act opniExampleSample opniExampleCe [.a]) := by
  have hε_b : (act opniExampleSample opniExampleCe []).effect .b = some .zero := by
    rw [act_effect_of_mem]
    · exact (counterOpOfDiff_eq_some_iff _ _ _).mpr (by simp [opniExampleCe])
    · rw [prefixes_opniExampleSample_all]; decide
  have hb_b : (act opniExampleSample opniExampleCe [.b]).effect .b = some .inc := by
    rw [act_effect_of_mem]
    · exact (counterOpOfDiff_eq_some_iff _ _ _).mpr (by simp [opniExampleCe])
    · rw [prefixes_opniExampleSample_all]; decide
  constructor
  · intro hsim
    have hsign : (act opniExampleSample opniExampleCe []).sign =
        (act opniExampleSample opniExampleCe [.b]).sign := by
      rw [act_sign, act_sign]
      rfl
    have heq := ActionTuple.effect_eq_of_similar hsim hsign hε_b hb_b
    cases heq
  · rw [ActionTuple.similar_iff]
    left
    rw [act_sign, act_sign, show opniExampleCe [] = 0 from rfl,
      show opniExampleCe [.a] = 1 from rfl, counterSign_zero, counterSign_of_pos Nat.one_pos]
    decide

/-- States `{q_0, q_1, q_2}` of the Figure 1d output DROCA (`fig:opni-output`). -/
inductive OpniExState : Type
  /-- Initial state `q_0`. -/
  | q0
  /-- Intermediate state `q_1`. -/
  | q1
  /-- Accepting state `q_2`. -/
  | q2
  deriving DecidableEq, Repr

/-- The 3-state output DROCA depicted in Figure 1d (`fig:opni-output`, `main.tex:659-691`). -/
def opniExampleOutputDroca : DROCA OpniExState AB where
  start := .q0
  delta0 q x :=
    match q, x with
    | .q0, .a => (.q0, .inc)
    | .q0, .b => (.q1, .zero)
    | .q1, .b => (.q2, .inc)
    | q, _ => (q, .zero)
  delta1 q x :=
    match q, x with
    | .q0, .b => (.q2, .dec)
    | q, _ => (q, .zero)
  accept := {.q2}

/-- The Figure 1d DROCA `opniExampleOutputDroca` is consistent with `(opniExampleSample,
opniExampleCe)` (`main.tex:710`). -/
theorem opniExampleOutputDroca_consistent :
    opniExampleOutputDroca.ConsistentWith opniExampleSample opniExampleCe := by
  have hrun_nil : opniExampleOutputDroca.run [] = (.q0, 0) := by
    rw [DROCA.run_nil]; rfl
  have hrun_a : opniExampleOutputDroca.run [.a] = (.q0, 1) := by
    rw [show ([AB.a] : List AB) = [] ++ [.a] from rfl,
      opniExampleOutputDroca.run_append_singleton_zero (DROCA.ce_nil _), DROCA.evalState_nil]
    simp [opniExampleOutputDroca]
  have hrun_b : opniExampleOutputDroca.run [.b] = (.q1, 0) := by
    rw [show ([AB.b] : List AB) = [] ++ [.b] from rfl,
      opniExampleOutputDroca.run_append_singleton_zero (DROCA.ce_nil _), DROCA.evalState_nil]
    simp [opniExampleOutputDroca]
  have hrun_ab : opniExampleOutputDroca.run [.a, .b] = (.q2, 0) := by
    have hce_a : opniExampleOutputDroca.ce [.a] = 1 := by rw [DROCA.ce_eq_snd, hrun_a]
    have hst_a : opniExampleOutputDroca.evalState [.a] = .q0 := by
      rw [DROCA.evalState_eq_fst, hrun_a]
    rw [show ([AB.a, AB.b] : List AB) = [.a] ++ [.b] from rfl,
      opniExampleOutputDroca.run_append_singleton_pos (by omega), hst_a, hce_a]
    simp [opniExampleOutputDroca]
  have hrun_bb : opniExampleOutputDroca.run [.b, .b] = (.q2, 1) := by
    have hce_b : opniExampleOutputDroca.ce [.b] = 0 := by rw [DROCA.ce_eq_snd, hrun_b]
    have hst_b : opniExampleOutputDroca.evalState [.b] = .q1 := by
      rw [DROCA.evalState_eq_fst, hrun_b]
    rw [show ([AB.b, AB.b] : List AB) = [.b] ++ [.b] from rfl,
      opniExampleOutputDroca.run_append_singleton_zero hce_b, hst_b]
    simp [opniExampleOutputDroca]
  rw [DROCA.consistentWith_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [opniExampleSample, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [DROCA.accepts_iff, DROCA.evalState_eq_fst]
    rcases hw with rfl | rfl
    · rw [hrun_ab]; rfl
    · rw [hrun_bb]; rfl
  · intro w hw hacc
    simp only [opniExampleSample, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [DROCA.accepts_iff, DROCA.evalState_eq_fst] at hacc
    rcases hw with rfl | rfl
    · rw [hrun_a] at hacc; cases hacc
    · rw [hrun_b] at hacc; cases hacc
  · intro w hw
    rw [prefixes_opniExampleSample_all] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [DROCA.ce_eq_snd]
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · rw [hrun_nil]; rfl
    · rw [hrun_a]; rfl
    · rw [hrun_b]; rfl
    · rw [hrun_ab]; rfl
    · rw [hrun_bb]; rfl

/-- Joint non-vacuity witness for Theorem 4 (`theorem_opni_correct`): on the non-degenerate
Example 2 sample set (`|S_+| = 2`, `|S_-| = 2`), `opni` produces a finite-state DROCA consistent
with both acceptance labels and all prefix counter-effects. -/
theorem theorem_opni_correct_witness :
    (opni opniExampleSample opniExampleCe).ConsistentWith opniExampleSample opniExampleCe ∧
    opniExampleSample.pos.card = 2 ∧ opniExampleSample.neg.card = 2 :=
  ⟨theorem_opni_correct opniExampleSample_isConsistent opniExampleCe_valid,
    by decide, by decide⟩

/-! ## Figure 3 (`ex:droca` and `obtable`, `main.tex:998-1051`) -/

/-- States `{q_0, q_1, q_2, sink}` of the 4-state DROCA in Figure 3 (`ex:droca`). -/
inductive ExDrocaState : Type
  /-- Initial state `q_0`. -/
  | q0
  /-- Decrementing `b`-loop state `q_1`. -/
  | q1
  /-- Accepting state `q_2`. -/
  | q2
  /-- Non-accepting sink state. -/
  | sink
  deriving DecidableEq, Repr

namespace ExDrocaState

/-- Canonical equivalence `ExDrocaState ≃ Fin 4`. -/
def equivFin4 : ExDrocaState ≃ Fin 4 where
  toFun
    | .q0 => 0
    | .q1 => 1
    | .q2 => 2
    | .sink => 3
  invFun
    | ⟨0, _⟩ => .q0
    | ⟨1, _⟩ => .q1
    | ⟨2, _⟩ => .q2
    | ⟨3, _⟩ => .sink
  left_inv q := by cases q <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

instance instFintypeExDrocaState : Fintype ExDrocaState :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

end ExDrocaState

/-- The 4-state DROCA of Figure 3 (`ex:droca`, `main.tex:998-1020`) over `{a, b}` with states
`q0`, `q1`, `q2` (accepting), and `sink` (non-accepting sink). -/
def exDroca : DROCA ExDrocaState AB where
  start := .q0
  delta0 q x :=
    match q, x with
    | .q0, .a => (.q0, .inc)
    | .q0, .b => (.q2, .zero)
    | .q1, .b => (.q2, .zero)
    | .q2, .b => (.q2, .zero)
    | _, _ => (.sink, .zero)
  delta1 q x :=
    match q, x with
    | .q0, .a => (.q0, .inc)
    | .q0, .b => (.q1, .dec)
    | .q1, .b => (.q1, .dec)
    | _, _ => (.sink, .zero)
  accept := {.q2}

private theorem exDroca_step_sink (n : ℕ) (x : AB) :
    exDroca.stepConfig (.sink, n) x = (.sink, n) := by
  by_cases hn : n = 0
  · subst hn
    rw [exDroca.stepConfig_zero]
    cases x <;> simp [exDroca]
  · rw [exDroca.stepConfig_pos (Nat.pos_of_ne_zero hn)]
    cases x <;> simp [exDroca]

private theorem exDroca_runFrom_sink (n : ℕ) (w : List AB) :
    (exDroca.runFrom (.sink, n) w).1 = .sink := by
  induction w generalizing n with
  | nil => rw [DROCA.runFrom_nil]
  | cons x xs ih =>
      rw [DROCA.runFrom_cons, exDroca_step_sink]
      exact ih n

private theorem exDroca_step_q2_zero_a : exDroca.stepConfig (.q2, 0) .a = (.sink, 0) := by
  rw [exDroca.stepConfig_zero]; simp [exDroca]

private theorem exDroca_step_q2_zero_b : exDroca.stepConfig (.q2, 0) .b = (.q2, 0) := by
  rw [exDroca.stepConfig_zero]; simp [exDroca]

private theorem exDroca_step_q1_zero_a : exDroca.stepConfig (.q1, 0) .a = (.sink, 0) := by
  rw [exDroca.stepConfig_zero]; simp [exDroca]

private theorem exDroca_step_q1_zero_b : exDroca.stepConfig (.q1, 0) .b = (.q2, 0) := by
  rw [exDroca.stepConfig_zero]; simp [exDroca]

private theorem exDroca_step_q1_succ_a (k : ℕ) :
    exDroca.stepConfig (.q1, k + 1) .a = (.sink, k + 1) := by
  rw [exDroca.stepConfig_pos (Nat.succ_pos k)]; simp [exDroca]

private theorem exDroca_step_q1_succ_b (k : ℕ) :
    exDroca.stepConfig (.q1, k + 1) .b = (.q1, k) := by
  rw [exDroca.stepConfig_pos (Nat.succ_pos k)]
  simp [exDroca]

private theorem exDroca_step_q0_a (n : ℕ) :
    exDroca.stepConfig (.q0, n) .a = (.q0, n + 1) := by
  by_cases hn : n = 0
  · subst hn; rw [exDroca.stepConfig_zero]; simp [exDroca]
  · rw [exDroca.stepConfig_pos (Nat.pos_of_ne_zero hn)]; simp [exDroca]

private theorem exDroca_step_q0_zero_b : exDroca.stepConfig (.q0, 0) .b = (.q2, 0) := by
  rw [exDroca.stepConfig_zero]; simp [exDroca]

private theorem exDroca_step_q0_succ_b (k : ℕ) :
    exDroca.stepConfig (.q0, k + 1) .b = (.q1, k) := by
  rw [exDroca.stepConfig_pos (Nat.succ_pos k)]
  simp [exDroca]

private theorem exDroca_runFrom_q2_zero (w : List AB) :
    (exDroca.runFrom (.q2, 0) w).1 = .q2 ↔ ∃ m : ℕ, w = List.replicate m AB.b := by
  induction w with
  | nil =>
      rw [DROCA.runFrom_nil]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  | cons x xs ih =>
      rw [DROCA.runFrom_cons]
      cases x with
      | a =>
          rw [exDroca_step_q2_zero_a, exDroca_runFrom_sink 0 xs]
          constructor
          · intro h; cases h
          · rintro ⟨m, hm⟩
            cases m with
            | zero => simp at hm
            | succ k =>
                simp only [List.replicate_succ, List.cons.injEq] at hm
                cases hm.1
      | b =>
          rw [exDroca_step_q2_zero_b, ih]
          constructor
          · rintro ⟨m, rfl⟩
            exact ⟨m + 1, rfl⟩
          · rintro ⟨m, hm⟩
            cases m with
            | zero => simp at hm
            | succ k =>
                simp only [List.replicate_succ, List.cons.injEq, true_and] at hm
                exact ⟨k, hm⟩

private theorem exDroca_runFrom_q1 (n : ℕ) (w : List AB) :
    (exDroca.runFrom (.q1, n) w).1 = .q2 ↔ ∃ m : ℕ, m > n ∧ w = List.replicate m AB.b := by
  induction n generalizing w with
  | zero =>
      cases w with
      | nil =>
          rw [DROCA.runFrom_nil]
          constructor
          · intro h; cases h
          · rintro ⟨m, hm, hnil⟩
            cases m with
            | zero => omega
            | succ k => simp at hnil
      | cons x xs =>
          rw [DROCA.runFrom_cons]
          cases x with
          | a =>
              rw [exDroca_step_q1_zero_a, exDroca_runFrom_sink 0 xs]
              constructor
              · intro h; cases h
              · rintro ⟨m, _, hm⟩
                cases m with
                | zero => simp at hm
                | succ k =>
                    simp only [List.replicate_succ, List.cons.injEq] at hm
                    cases hm.1
          | b =>
              rw [exDroca_step_q1_zero_b, exDroca_runFrom_q2_zero]
              constructor
              · rintro ⟨k, rfl⟩
                exact ⟨k + 1, Nat.succ_pos k, rfl⟩
              · rintro ⟨m, hm, hcons⟩
                cases m with
                | zero => omega
                | succ k =>
                    simp only [List.replicate_succ, List.cons.injEq, true_and] at hcons
                    exact ⟨k, hcons⟩
  | succ k ih =>
      cases w with
      | nil =>
          rw [DROCA.runFrom_nil]
          constructor
          · intro h; cases h
          · rintro ⟨m, hm, hnil⟩
            cases m with
            | zero => omega
            | succ j => simp at hnil
      | cons x xs =>
          rw [DROCA.runFrom_cons]
          cases x with
          | a =>
              rw [exDroca_step_q1_succ_a, exDroca_runFrom_sink (k + 1) xs]
              constructor
              · intro h; cases h
              · rintro ⟨m, _, hm⟩
                cases m with
                | zero => simp at hm
                | succ j =>
                    simp only [List.replicate_succ, List.cons.injEq] at hm
                    cases hm.1
          | b =>
              rw [exDroca_step_q1_succ_b, ih xs]
              constructor
              · rintro ⟨m, hm, rfl⟩
                exact ⟨m + 1, Nat.succ_lt_succ hm, rfl⟩
              · rintro ⟨m, hm, hcons⟩
                cases m with
                | zero => omega
                | succ j =>
                    simp only [List.replicate_succ, List.cons.injEq, true_and] at hcons
                    exact ⟨j, Nat.lt_of_succ_lt_succ hm, hcons⟩

private theorem exDroca_runFrom_q0 (n : ℕ) (w : List AB) :
    (exDroca.runFrom (.q0, n) w).1 = .q2 ↔
      ∃ k m : ℕ, m > n + k ∧ w = List.replicate k AB.a ++ List.replicate m AB.b := by
  induction w generalizing n with
  | nil =>
      rw [DROCA.runFrom_nil]
      constructor
      · intro h; cases h
      · rintro ⟨k, m, hm, hnil⟩
        cases k with
        | zero =>
            cases m with
            | zero => omega
            | succ m' => simp at hnil
        | succ k' => simp at hnil
  | cons x xs ih =>
      rw [DROCA.runFrom_cons]
      cases x with
      | a =>
          rw [exDroca_step_q0_a, ih (n + 1)]
          constructor
          · rintro ⟨k, m, hm, rfl⟩
            exact ⟨k + 1, m, by omega, rfl⟩
          · rintro ⟨k, m, hm, hcons⟩
            cases k with
            | zero =>
                cases m with
                | zero => simp at hcons
                | succ m' =>
                    simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                      List.cons.injEq] at hcons
                    cases hcons.1
            | succ k' =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq,
                  true_and] at hcons
                exact ⟨k', m, by omega, hcons⟩
      | b =>
          by_cases hn : n = 0
          · subst hn
            rw [exDroca_step_q0_zero_b, exDroca_runFrom_q2_zero]
            constructor
            · rintro ⟨m, rfl⟩
              exact ⟨0, m + 1, Nat.succ_pos m, rfl⟩
            · rintro ⟨k, m, hm, hcons⟩
              cases k with
              | zero =>
                  cases m with
                  | zero => omega
                  | succ m' =>
                      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                        List.cons.injEq, true_and] at hcons
                      exact ⟨m', hcons⟩
              | succ k' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hcons
                  cases hcons.1
          · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
            rw [exDroca_step_q0_succ_b, exDroca_runFrom_q1 n' xs]
            constructor
            · rintro ⟨m, hm, rfl⟩
              exact ⟨0, m + 1, by omega, rfl⟩
            · rintro ⟨k, m, hm, hcons⟩
              cases k with
              | zero =>
                  cases m with
                  | zero => omega
                  | succ m' =>
                      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                        List.cons.injEq, true_and] at hcons
                      exact ⟨m', by omega, hcons⟩
              | succ k' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hcons
                  cases hcons.1

/-- Figure 3 (`ex:droca`, `main.tex:1018`): `exDroca` recognizes precisely the language
`{a^n b^m | m > n}`. -/
theorem exDroca_accepts_iff (w : List AB) :
    exDroca.Accepts w ↔
      ∃ n m : ℕ, m > n ∧ w = List.replicate n AB.a ++ List.replicate m AB.b := by
  rw [DROCA.accepts_iff, DROCA.evalState_eq_fst, DROCA.run_eq_runFrom]
  change (exDroca.runFrom (.q0, 0) w).1 = .q2 ↔ _
  simpa using exDroca_runFrom_q0 0 w

/-- Row set `R = {ε, a, b, ab}` of Figure 3 `obtable` (`main.tex:1028-1034`). -/
def exDrocaRows : Finset (List AB) :=
  {[], [.a], [.b], [.a, .b]}

/-- Column set `C = {ε}` of Figure 3 `obtable` (`main.tex:1048`). -/
def exDrocaCols : Finset (List AB) :=
  {[]}

private theorem exDrocaRows_prefixClosed : IsPrefixClosed exDrocaRows := by
  rw [isPrefixClosed_iff]
  intro u v hv huv
  simp only [exDrocaRows, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl
  · rw [List.prefix_nil.mp huv]; exact Or.inl rfl
  · rcases List.prefix_cons_iff.mp huv with rfl | ⟨t, rfl, ht⟩
    · exact Or.inl rfl
    · rw [List.prefix_nil.mp ht]; exact Or.inr (Or.inl rfl)
  · rcases List.prefix_cons_iff.mp huv with rfl | ⟨t, rfl, ht⟩
    · exact Or.inl rfl
    · rw [List.prefix_nil.mp ht]; exact Or.inr (Or.inr (Or.inl rfl))
  · rcases List.prefix_cons_iff.mp huv with rfl | ⟨t, rfl, ht⟩
    · exact Or.inl rfl
    · rcases List.prefix_cons_iff.mp ht with rfl | ⟨s, rfl, hs⟩
      · exact Or.inr (Or.inl rfl)
      · rw [List.prefix_nil.mp hs]; exact Or.inr (Or.inr (Or.inr rfl))

private theorem exDrocaCols_suffixClosed : IsSuffixClosed exDrocaCols := by
  rw [isSuffixClosed_iff]
  intro u v hv huv
  simp only [exDrocaCols, Finset.mem_singleton] at hv ⊢
  subst hv
  exact List.suffix_nil.mp huv

/-- The observation table of Figure 3 (`obtable`, `main.tex:1025-1049`) for `exDroca`. -/
noncomputable def exDrocaTable : ObservationTable AB :=
  exDroca.obsTable exDrocaRows exDrocaCols
    (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)
    exDrocaRows_prefixClosed exDrocaCols_suffixClosed

private theorem exDrocaTable_rows : exDrocaTable.rows = exDrocaRows :=
  DROCA.obsTable_rows ..

private theorem exDrocaTable_cols : exDrocaTable.cols = exDrocaCols :=
  DROCA.obsTable_cols ..

private theorem exDrocaTable_ce : exDrocaTable.ce = exDroca.ce :=
  DROCA.obsTable_ce ..

private theorem exDroca_run_a : exDroca.run [.a] = (.q0, 1) := by
  rw [DROCA.run_eq_runFrom, DROCA.runFrom_cons]
  change exDroca.runFrom (exDroca.stepConfig (.q0, 0) .a) [] = (.q0, 1)
  rw [exDroca_step_q0_a, DROCA.runFrom_nil]

private theorem exDroca_run_b : exDroca.run [.b] = (.q2, 0) := by
  rw [DROCA.run_eq_runFrom, DROCA.runFrom_cons]
  change exDroca.runFrom (exDroca.stepConfig (.q0, 0) .b) [] = (.q2, 0)
  rw [exDroca_step_q0_zero_b, DROCA.runFrom_nil]

private theorem exDroca_run_ab : exDroca.run [.a, .b] = (.q1, 0) := by
  rw [show ([AB.a, AB.b] : List AB) = [.a] ++ [.b] from rfl, DROCA.run_append_singleton,
    exDroca_run_a, exDroca_step_q0_succ_b]

private theorem exDroca_run_eq_ab_of_sink {w : List AB} (h : exDroca.run w = (.sink, 0)) :
    exDrocaTable.row w = exDrocaTable.row [.a, .b] := by
  have hcew : exDroca.ce w = 0 := by rw [DROCA.ce_eq_snd, h]
  have hstw : exDroca.evalState w = .sink := by rw [DROCA.evalState_eq_fst, h]
  have hceab : exDroca.ce [.a, .b] = 0 := by rw [DROCA.ce_eq_snd, exDroca_run_ab]
  have hstab : exDroca.evalState [.a, .b] = .q1 := by rw [DROCA.evalState_eq_fst, exDroca_run_ab]
  rw [ObservationTable.row_eq_iff]
  refine ⟨by change exDroca.ce w = exDroca.ce [.a, .b]; rw [hcew, hceab], fun c hc => ?_⟩
  simp only [exDrocaTable_cols, exDrocaCols, Finset.mem_singleton] at hc
  subst hc
  simp only [List.append_nil]
  constructor
  · classical
    change decide (exDroca.Accepts w) = decide (exDroca.Accepts [.a, .b])
    have hw : ¬ exDroca.Accepts w := by
      rw [DROCA.accepts_iff, hstw]; intro hacc; cases hacc
    have hab' : ¬ exDroca.Accepts [.a, .b] := by
      rw [DROCA.accepts_iff, hstab]; intro hacc; cases hacc
    simp [hw, hab']
  · change exDroca.actionTuple w = exDroca.actionTuple [.a, .b]
    refine ActionTuple.ext ?_ (funext fun σ => ?_)
    · rw [DROCA.actionTuple_sign, DROCA.actionTuple_sign, hcew, hceab]
    · rw [DROCA.actionTuple_effect_zero exDroca hcew,
        DROCA.actionTuple_effect_zero exDroca hceab, hstw, hstab]
      cases σ <;> rfl

/-- Figure 3 (`obtable`, `main.tex:1048`): `exDrocaTable` is `1`-closed and `1`-consistent. -/
theorem exDrocaTable_is1Closed_and_is1Consistent :
    exDrocaTable.IsDClosed 1 ∧ exDrocaTable.IsDConsistent 1 := by
  have hr_nil : exDroca.run [] = (.q0, 0) := by rw [DROCA.run_nil]; rfl
  have hr_a : exDroca.run [.a] = (.q0, 1) := exDroca_run_a
  have hr_b : exDroca.run [.b] = (.q2, 0) := exDroca_run_b
  have hr_ab : exDroca.run [.a, .b] = (.q1, 0) := exDroca_run_ab
  have hr_aa : exDroca.run [.a, .a] = (.q0, 2) := by
    rw [show ([AB.a, AB.a] : List AB) = [.a] ++ [.a] from rfl, DROCA.run_append_singleton,
      hr_a, exDroca_step_q0_a]
  have hr_ba : exDroca.run [.b, .a] = (.sink, 0) := by
    rw [show ([AB.b, AB.a] : List AB) = [.b] ++ [.a] from rfl, DROCA.run_append_singleton,
      hr_b, exDroca_step_q2_zero_a]
  have hr_bb : exDroca.run [.b, .b] = (.q2, 0) := by
    rw [show ([AB.b, AB.b] : List AB) = [.b] ++ [.b] from rfl, DROCA.run_append_singleton,
      hr_b, exDroca_step_q2_zero_b]
  have hr_aba : exDroca.run [.a, .b, .a] = (.sink, 0) := by
    rw [show ([AB.a, AB.b, AB.a] : List AB) = [.a, .b] ++ [.a] from rfl, DROCA.run_append_singleton,
      hr_ab, exDroca_step_q1_zero_a]
  have hr_abb : exDroca.run [.a, .b, .b] = (.q2, 0) := by
    rw [show ([AB.a, AB.b, AB.b] : List AB) = [.a, .b] ++ [.b] from rfl, DROCA.run_append_singleton,
      hr_ab, exDroca_step_q1_zero_b]
  constructor
  · rw [ObservationTable.isDClosed_iff]
    intro r hr x hce
    simp only [exDrocaTable_rows, exDrocaTable_ce, exDrocaRows,
      Finset.mem_insert, Finset.mem_singleton] at hr hce ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> cases x
    · exact ⟨[.a], by simp, rfl⟩
    · exact ⟨[.b], by simp, rfl⟩
    · have h2 : exDroca.ce [.a, .a] = 2 := by rw [DROCA.ce_eq_snd, hr_aa]
      change exDroca.ce [.a, .a] ≤ 1 at hce
      omega
    · exact ⟨[.a, .b], by simp, rfl⟩
    · exact ⟨[.a, .b], by simp, (exDroca_run_eq_ab_of_sink hr_ba).symm⟩
    · exact ⟨[.b], by simp,
        exDroca.obsTable_row_eq_of_run_eq _ _ _ _ _ _ (hr_b.trans hr_bb.symm)⟩
    · exact ⟨[.a, .b], by simp, (exDroca_run_eq_ab_of_sink hr_aba).symm⟩
    · exact ⟨[.b], by simp,
        exDroca.obsTable_row_eq_of_run_eq _ _ _ _ _ _ (hr_b.trans hr_abb.symm)⟩
  · rw [ObservationTable.isDConsistent_iff]
    intro r hr s hs hce_rs _ hrow_rs x
    simp only [exDrocaTable_rows, exDrocaRows, Finset.mem_insert,
      Finset.mem_singleton] at hr hs
    have hneq_nil_b : exDrocaTable.row [] ≠ exDrocaTable.row [.b] := by
      intro heq
      have hm := ((exDrocaTable.row_eq_iff [] [.b]).mp heq).2 [] (Finset.mem_singleton_self _)
      have h0 : ¬ exDroca.Accepts [] := by
        rw [DROCA.accepts_iff, DROCA.evalState_eq_fst, hr_nil]; intro h; cases h
      have h2 : exDroca.Accepts [.b] := by
        rw [DROCA.accepts_iff, DROCA.evalState_eq_fst, hr_b]; rfl
      have hm1 := hm.1
      classical
      change decide (exDroca.Accepts []) = decide (exDroca.Accepts [.b]) at hm1
      simp [h0, h2] at hm1
    have hneq_nil_ab : exDrocaTable.row [] ≠ exDrocaTable.row [.a, .b] := by
      intro heq
      have ha := ((exDrocaTable.row_eq_iff [] [.a, .b]).mp heq).2 [] (Finset.mem_singleton_self _)
      have heff : (exDroca.actionTuple []).effect .a = (exDroca.actionTuple [.a, .b]).effect .a :=
        congrFun (congrArg ActionTuple.effect ha.2) AB.a
      rw [DROCA.actionTuple_effect_zero exDroca (DROCA.ce_nil _),
        DROCA.actionTuple_effect_zero exDroca (by rw [DROCA.ce_eq_snd, hr_ab]),
        DROCA.evalState_nil, DROCA.evalState_eq_fst, hr_ab] at heff
      simp [exDroca] at heff
    have hneq_b_ab : exDrocaTable.row [.b] ≠ exDrocaTable.row [.a, .b] := by
      intro heq
      have hm := ((exDrocaTable.row_eq_iff [.b] [.a, .b]).mp heq).2 []
        (Finset.mem_singleton_self _)
      have h2 : exDroca.Accepts [.b] := by
        rw [DROCA.accepts_iff, DROCA.evalState_eq_fst, hr_b]; rfl
      have h1 : ¬ exDroca.Accepts [.a, .b] := by
        rw [DROCA.accepts_iff, DROCA.evalState_eq_fst, hr_ab]; intro h; cases h
      have hm1 := hm.1
      classical
      change decide (exDroca.Accepts [.b]) = decide (exDroca.Accepts [.a, .b]) at hm1
      simp [h2, h1] at hm1
    have hce_nil : exDrocaTable.ce [] = 0 := by
      change exDroca.ce [] = 0; rw [DROCA.ce_eq_snd, hr_nil]
    have hce_a : exDrocaTable.ce [.a] = 1 := by
      change exDroca.ce [.a] = 1; rw [DROCA.ce_eq_snd, hr_a]
    have hce_b : exDrocaTable.ce [.b] = 0 := by
      change exDroca.ce [.b] = 0; rw [DROCA.ce_eq_snd, hr_b]
    have hce_ab : exDrocaTable.ce [.a, .b] = 0 := by
      change exDroca.ce [.a, .b] = 0; rw [DROCA.ce_eq_snd, hr_ab]
    rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl
    · rfl
    · omega
    · exact (hneq_nil_b hrow_rs).elim
    · exact (hneq_nil_ab hrow_rs).elim
    · omega
    · rfl
    · omega
    · omega
    · exact (hneq_nil_b hrow_rs.symm).elim
    · omega
    · rfl
    · exact (hneq_b_ab hrow_rs).elim
    · exact (hneq_nil_ab hrow_rs.symm).elim
    · omega
    · exact (hneq_b_ab hrow_rs.symm).elim
    · rfl

private theorem exDrocaThreeRows_prefixClosed :
    IsPrefixClosed ({[], [.a], [.b]} : Finset (List AB)) := by
  rw [isPrefixClosed_iff]
  intro u v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl
  · rw [List.prefix_nil.mp huv]; exact Or.inl rfl
  · rcases List.prefix_cons_iff.mp huv with rfl | ⟨t, rfl, ht⟩
    · exact Or.inl rfl
    · rw [List.prefix_nil.mp ht]; exact Or.inr (Or.inl rfl)
  · rcases List.prefix_cons_iff.mp huv with rfl | ⟨t, rfl, ht⟩
    · exact Or.inl rfl
    · rw [List.prefix_nil.mp ht]; exact Or.inr (Or.inr rfl)

/-- Three-row observation table `R = {ε, a, b}`, `C = {ε}` for `exDroca` (as written in the
caption of Figure 3 `obtable`, `main.tex:1048`, omitting the fourth row `ab`). -/
noncomputable def exDrocaThreeRowTable : ObservationTable AB :=
  exDroca.obsTable {[], [.a], [.b]} exDrocaCols
    (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)
    exDrocaThreeRows_prefixClosed exDrocaCols_suffixClosed

private theorem exDrocaThreeRowTable_rows :
    exDrocaThreeRowTable.rows = {[], [.a], [.b]} :=
  DROCA.obsTable_rows ..

/-- Formalization note witness for Figure 3 (`obtable`, `main.tex:1048`): with only the three rows
`R = {ε, a, b}` stated in the caption (omitting the fourth row `ab` shown in the table body at
`main.tex:1034`), the observation table for `exDroca` is not `1`-closed because `ba` has counter
value `0 ≤ 1` and its row does not match any of `ε`, `a`, or `b`. -/
theorem exDrocaTable_three_rows_not_is1Closed :
    ¬ exDrocaThreeRowTable.IsDClosed 1 := by
  intro hclosed
  have hr_ba : exDroca.run [.b, .a] = (.sink, 0) := by
    rw [show ([AB.b, AB.a] : List AB) = [.b] ++ [.a] from rfl, DROCA.run_append_singleton,
      exDroca_run_b, exDroca_step_q2_zero_a]
  have hce_ba : exDroca.ce [.b, .a] = 0 := by rw [DROCA.ce_eq_snd, hr_ba]
  have hce_a : exDroca.ce [.a] = 1 := by rw [DROCA.ce_eq_snd, exDroca_run_a]
  have hce_nil : exDroca.ce [] = 0 := DROCA.ce_nil exDroca
  have hb_mem : [AB.b] ∈ exDrocaThreeRowTable.rows := by
    rw [exDrocaThreeRowTable_rows]
    simp
  obtain ⟨r', hr', hrow⟩ := (ObservationTable.isDClosed_iff _ 1).mp hclosed [.b] hb_mem .a
    (by change exDroca.ce [.b, .a] ≤ 1; omega)
  simp only [exDrocaThreeRowTable_rows, Finset.mem_insert, Finset.mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl
  · have hact := ((exDrocaThreeRowTable.row_eq_iff [] [.b, .a]).mp hrow).2 []
      (Finset.mem_singleton_self _)
    have heff := congrFun (congrArg ActionTuple.effect hact.2) AB.a
    change (exDroca.actionTuple []).effect AB.a = (exDroca.actionTuple [.b, .a]).effect AB.a at heff
    rw [DROCA.actionTuple_effect_zero exDroca hce_nil,
      DROCA.actionTuple_effect_zero exDroca hce_ba,
      DROCA.evalState_nil, DROCA.evalState_eq_fst, hr_ba] at heff
    simp [exDroca] at heff
  · have hce_eq := ((exDrocaThreeRowTable.row_eq_iff [.a] [.b, .a]).mp hrow).1
    change exDroca.ce [.a] = exDroca.ce [.b, .a] at hce_eq
    omega
  · have hm := (((exDrocaThreeRowTable.row_eq_iff [.b] [.b, .a]).mp hrow).2 []
      (Finset.mem_singleton_self _)).1
    have hb_acc : exDroca.Accepts [.b] := by
      rw [DROCA.accepts_iff, DROCA.evalState_eq_fst, exDroca_run_b]; rfl
    have hba_nacc : ¬ exDroca.Accepts [.b, .a] := by
      rw [DROCA.accepts_iff, DROCA.evalState_eq_fst, hr_ba]; intro h; cases h
    classical
    change decide (exDroca.Accepts [.b]) = decide (exDroca.Accepts [.b, .a]) at hm
    simp [hb_acc, hba_nacc] at hm

/-- Joint non-vacuity witness for `ActiveLearning` (`ocaLStar_hypothesis_consistent`) on the
4-state non-regular DROCA `exDroca` and Figure 3's observation table `exDrocaTable`. -/
theorem ocaLStar_exDroca_witness :
    let B := opni exDrocaTable.toSampleSet exDroca.ce
    (∀ w ∈ tableDomain exDrocaRows exDrocaCols, B.Accepts w ↔ exDroca.Accepts w) ∧
    (∀ w ∈ prefixes (tableDomain exDrocaRows exDrocaCols), B.ce w = exDroca.ce w) :=
  ocaLStar_hypothesis_consistent exDroca exDrocaRows exDrocaCols
    (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)
    exDrocaRows_prefixClosed exDrocaCols_suffixClosed

/-! ## Figure 4 (`ex:voca` and `obtableVoca`, `main.tex:1054-1097`) -/

/-- States `{q_0, q_1, sink}` of the 3-state VOCA in Figure 4 (`ex:voca`). -/
inductive ExVocaState : Type
  /-- Initial (non-accepting) state `q_0`. -/
  | q0
  /-- Accepting state `q_1`. -/
  | q1
  /-- Non-accepting sink state. -/
  | sink
  deriving DecidableEq, Repr

/-- Visibly alphabet partition of Figure 4 (`ex:voca`, `main.tex:1072`):
`Σ_call = {a}`, `Σ_ret = {b}`, `Σ_int = ∅`. -/
def exVocaKind : AB → VisiblyKind
  | .a => .call
  | .b => .ret

/-- The 3-state VOCA drawn in Figure 4 (`ex:voca`, `main.tex:1054-1073`) with states `q0`
(initial, non-accepting), `q1` (accepting), and `sink` (non-accepting sink). -/
def exVoca : VOCA ExVocaState AB where
  kind := exVocaKind
  start := .q0
  delta0 q x :=
    match q, x with
    | .q0, .a => (.q0, .inc)
    | _, .a => (.sink, .inc)
    | _, .b => (.sink, .dec)
  delta1 q x :=
    match q, x with
    | .q0, .a => (.q0, .inc)
    | .q0, .b => (.q1, .dec)
    | .q1, .b => (.q1, .dec)
    | _, .a => (.sink, .inc)
    | _, .b => (.sink, .dec)
  delta0_op q x := by
    cases x with
    | a =>
        rw [visiblyDelta_of_call (kind := exVocaKind) (a := AB.a) rfl]
        cases q <;> rfl
    | b =>
        rw [visiblyDelta_of_ret (kind := exVocaKind) (a := AB.b) rfl]
        cases q <;> rfl
  delta1_op q x := by
    cases x with
    | a =>
        rw [visiblyDelta_of_call (kind := exVocaKind) (a := AB.a) rfl]
        cases q <;> rfl
    | b =>
        rw [visiblyDelta_of_ret (kind := exVocaKind) (a := AB.b) rfl]
        cases q <;> rfl
  accept := {.q1}

private theorem exVoca_step_sink_a (n : ℕ) :
    exVoca.stepConfig? (.sink, n) .a = some (.sink, n + 1) := by
  by_cases hn : n = 0
  · subst hn; rw [VOCA.stepConfig?_zero]; simp [exVoca]
  · rw [VOCA.stepConfig?_pos _ (Nat.pos_of_ne_zero hn)]; simp [exVoca]

private theorem exVoca_step_sink_zero_b :
    exVoca.stepConfig? (.sink, 0) .b = none := by
  rw [VOCA.stepConfig?_zero]; simp [exVoca]

private theorem exVoca_step_sink_succ_b (k : ℕ) :
    exVoca.stepConfig? (.sink, k + 1) .b = some (.sink, k) := by
  rw [VOCA.stepConfig?_pos _ (Nat.succ_pos k)]
  simp [exVoca]

private theorem exVoca_step_q1_zero_a :
    exVoca.stepConfig? (.q1, 0) .a = some (.sink, 1) := by
  rw [VOCA.stepConfig?_zero]; simp [exVoca]

private theorem exVoca_step_q1_zero_b :
    exVoca.stepConfig? (.q1, 0) .b = none := by
  rw [VOCA.stepConfig?_zero]; simp [exVoca]

private theorem exVoca_step_q1_succ_a (k : ℕ) :
    exVoca.stepConfig? (.q1, k + 1) .a = some (.sink, k + 2) := by
  rw [VOCA.stepConfig?_pos _ (Nat.succ_pos k)]; simp [exVoca]

private theorem exVoca_step_q1_succ_b (k : ℕ) :
    exVoca.stepConfig? (.q1, k + 1) .b = some (.q1, k) := by
  rw [VOCA.stepConfig?_pos _ (Nat.succ_pos k)]
  simp [exVoca]

private theorem exVoca_step_q0_a (n : ℕ) :
    exVoca.stepConfig? (.q0, n) .a = some (.q0, n + 1) := by
  by_cases hn : n = 0
  · subst hn; rw [VOCA.stepConfig?_zero]; simp [exVoca]
  · rw [VOCA.stepConfig?_pos _ (Nat.pos_of_ne_zero hn)]; simp [exVoca]

private theorem exVoca_step_q0_zero_b :
    exVoca.stepConfig? (.q0, 0) .b = none := by
  rw [VOCA.stepConfig?_zero]; simp [exVoca]

private theorem exVoca_step_q0_succ_b (k : ℕ) :
    exVoca.stepConfig? (.q0, k + 1) .b = some (.q1, k) := by
  rw [VOCA.stepConfig?_pos _ (Nat.succ_pos k)]
  simp [exVoca]

private theorem exVoca_runFrom?_sink (n : ℕ) (w : List AB) {q : ExVocaState} {m : ℕ}
    (h : exVoca.runFrom? (.sink, n) w = some (q, m)) : q = .sink := by
  induction w generalizing n with
  | nil =>
      rw [VOCA.runFrom?_nil] at h
      injection h with hp
      exact (Prod.mk.inj hp).1.symm
  | cons x xs ih =>
      rw [VOCA.runFrom?_cons] at h
      cases x with
      | a =>
          rw [exVoca_step_sink_a, Option.bind_some] at h
          exact ih (n + 1) h
      | b =>
          cases n with
          | zero => rw [exVoca_step_sink_zero_b, Option.bind_none] at h; cases h
          | succ k =>
              rw [exVoca_step_sink_succ_b, Option.bind_some] at h
              exact ih k h

private theorem exVoca_runFrom?_q1 (n : ℕ) (w : List AB) :
    (∃ m, exVoca.runFrom? (.q1, n) w = some (.q1, m)) ↔
      ∃ m : ℕ, m ≤ n ∧ w = List.replicate m AB.b := by
  induction n generalizing w with
  | zero =>
      cases w with
      | nil =>
          rw [VOCA.runFrom?_nil]
          exact ⟨fun _ => ⟨0, le_rfl, rfl⟩, fun _ => ⟨0, rfl⟩⟩
      | cons x xs =>
          rw [VOCA.runFrom?_cons]
          cases x with
          | a =>
              rw [exVoca_step_q1_zero_a, Option.bind_some]
              constructor
              · rintro ⟨m, hm⟩
                cases exVoca_runFrom?_sink 1 xs hm
              · rintro ⟨m, hm, hcons⟩
                have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
                subst hm0
                simp at hcons
          | b =>
              rw [exVoca_step_q1_zero_b, Option.bind_none]
              constructor
              · rintro ⟨_, h⟩; cases h
              · rintro ⟨m, hm, hcons⟩
                have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
                subst hm0
                simp at hcons
  | succ k ih =>
      cases w with
      | nil =>
          rw [VOCA.runFrom?_nil]
          exact ⟨fun _ => ⟨0, Nat.zero_le _, rfl⟩, fun _ => ⟨k + 1, rfl⟩⟩
      | cons x xs =>
          rw [VOCA.runFrom?_cons]
          cases x with
          | a =>
              rw [exVoca_step_q1_succ_a, Option.bind_some]
              constructor
              · rintro ⟨m, hm⟩
                cases exVoca_runFrom?_sink (k + 2) xs hm
              · rintro ⟨m, _, hcons⟩
                cases m with
                | zero => simp at hcons
                | succ j =>
                    simp only [List.replicate_succ, List.cons.injEq] at hcons
                    cases hcons.1
          | b =>
              rw [exVoca_step_q1_succ_b, Option.bind_some, ih xs]
              constructor
              · rintro ⟨m, hm, rfl⟩
                exact ⟨m + 1, Nat.succ_le_succ hm, rfl⟩
              · rintro ⟨m, hm, hcons⟩
                cases m with
                | zero => simp at hcons
                | succ j =>
                    simp only [List.replicate_succ, List.cons.injEq, true_and] at hcons
                    exact ⟨j, Nat.le_of_succ_le_succ hm, hcons⟩

private theorem exVoca_runFrom?_q0 (n : ℕ) (w : List AB) :
    (∃ m, exVoca.runFrom? (.q0, n) w = some (.q1, m)) ↔
      ∃ k m : ℕ, 1 ≤ m ∧ m ≤ n + k ∧ w = List.replicate k AB.a ++ List.replicate m AB.b := by
  induction w generalizing n with
  | nil =>
      rw [VOCA.runFrom?_nil]
      constructor
      · rintro ⟨_, h⟩
        injection h with hp
        cases (Prod.mk.inj hp).1
      · rintro ⟨k, m, hm, _, hnil⟩
        cases k with
        | zero =>
            cases m with
            | zero => omega
            | succ m' => simp at hnil
        | succ k' => simp at hnil
  | cons x xs ih =>
      rw [VOCA.runFrom?_cons]
      cases x with
      | a =>
          rw [exVoca_step_q0_a, Option.bind_some, ih (n + 1)]
          constructor
          · rintro ⟨k, m, hm1, hmle, rfl⟩
            exact ⟨k + 1, m, hm1, by omega, rfl⟩
          · rintro ⟨k, m, hm1, hmle, hcons⟩
            cases k with
            | zero =>
                cases m with
                | zero => simp at hcons
                | succ m' =>
                    simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                      List.cons.injEq] at hcons
                    cases hcons.1
            | succ k' =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq,
                  true_and] at hcons
                exact ⟨k', m, hm1, by omega, hcons⟩
      | b =>
          by_cases hn : n = 0
          · subst hn
            rw [exVoca_step_q0_zero_b, Option.bind_none]
            constructor
            · rintro ⟨_, h⟩; cases h
            · rintro ⟨k, m, hm1, hmle, hcons⟩
              cases k with
              | zero => omega
              | succ k' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hcons
                  cases hcons.1
          · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
            rw [exVoca_step_q0_succ_b, Option.bind_some, exVoca_runFrom?_q1 n' xs]
            constructor
            · rintro ⟨m, hm, rfl⟩
              exact ⟨0, m + 1, Nat.succ_pos m, by omega, rfl⟩
            · rintro ⟨k, m, hm1, hmle, hcons⟩
              cases k with
              | zero =>
                  cases m with
                  | zero => omega
                  | succ m' =>
                      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                        List.cons.injEq, true_and] at hcons
                      exact ⟨m', by omega, hcons⟩
              | succ k' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hcons
                  cases hcons.1

/-- Exact language of the VOCA drawn in Figure 4 (`ex:voca`, `main.tex:1054-1073`):
`{a^n b^m | 1 ≤ m ≤ n}`. -/
theorem exVoca_accepts_iff (w : List AB) :
    exVoca.Accepts w ↔
      ∃ n m : ℕ, 1 ≤ m ∧ m ≤ n ∧ w = List.replicate n AB.a ++ List.replicate m AB.b := by
  rw [VOCA.accepts_iff]
  constructor
  · rintro ⟨q, hq, m, hrun⟩
    have hq1 : q = .q1 := hq
    subst hq1
    rw [VOCA.run?_eq_runFrom?] at hrun
    simpa using (exVoca_runFrom?_q0 0 w).mp ⟨m, hrun⟩
  · rintro ⟨n, m, hm1, hmn, rfl⟩
    obtain ⟨k, hk⟩ := (exVoca_runFrom?_q0 0 _).mpr ⟨n, m, hm1, by omega, rfl⟩
    exact ⟨.q1, rfl, k, by rw [VOCA.run?_eq_runFrom?]; exact hk⟩

/-- Formalization note witness for Figure 4 (`ex:voca`, `main.tex:1072`): because `q_0` is drawn
non-accepting (matching `Memb(ε) = Memb(a) = 0` in `obtableVoca`, `main.tex:1083-1084`), `exVoca`
rejects `ε` and `[a]` (recognizing `{a^n b^m | 1 ≤ m ≤ n}` rather than `{a^n b^m | m ≤ n}`). -/
theorem exVoca_not_accepts_nil_and_a :
    ¬ exVoca.Accepts [] ∧ ¬ exVoca.Accepts [.a] := by
  constructor
  · intro h
    obtain ⟨_, m, hm1, _, hnil⟩ := (exVoca_accepts_iff []).mp h
    cases m with
    | zero => omega
    | succ m' => simp at hnil
  · intro h
    obtain ⟨n, m, hm1, _, ha⟩ := (exVoca_accepts_iff [.a]).mp h
    cases m with
    | zero => omega
    | succ m' =>
        have hlen := congrArg List.length ha
        simp only [List.length_singleton, List.length_append, List.length_replicate] at hlen
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons.injEq] at ha
        cases ha.1

private theorem vc_nil : visiblyCounter exVocaKind [] = some 0 :=
  visiblyCounter_nil exVocaKind

private theorem vc_a : visiblyCounter exVocaKind [.a] = some 1 := by
  rw [visiblyCounter_eq_from, visiblyCounterFrom_cons,
    visiblyDelta_of_call (kind := exVocaKind) (a := AB.a) rfl]
  simp

private theorem vc_b : visiblyCounter exVocaKind [.b] = none := by
  rw [visiblyCounter_eq_from, visiblyCounterFrom_cons,
    visiblyDelta_of_ret (kind := exVocaKind) (a := AB.b) rfl]
  simp

private theorem vc_aa : visiblyCounter exVocaKind [.a, .a] = some 2 := by
  rw [visiblyCounter_eq_from, visiblyCounterFrom_cons,
    visiblyDelta_of_call (kind := exVocaKind) (a := AB.a) rfl]
  simp only [CounterOp.applyChecked_inc, Option.bind_some, visiblyCounterFrom_cons,
    visiblyDelta_of_call (kind := exVocaKind) (a := AB.a) rfl, visiblyCounterFrom_nil]

private theorem vc_ab : visiblyCounter exVocaKind [.a, .b] = some 0 := by
  rw [visiblyCounter_eq_from, visiblyCounterFrom_cons,
    visiblyDelta_of_call (kind := exVocaKind) (a := AB.a) rfl]
  simp only [CounterOp.applyChecked_inc, Option.bind_some, visiblyCounterFrom_cons,
    visiblyDelta_of_ret (kind := exVocaKind) (a := AB.b) rfl, CounterOp.applyChecked_dec,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    visiblyCounterFrom_nil]

private theorem vc_aba : visiblyCounter exVocaKind [.a, .b, .a] = some 1 := by
  rw [show ([AB.a, AB.b, AB.a] : List AB) = [.a, .b] ++ [.a] from rfl,
    visiblyCounter_append_singleton, vc_ab,
    visiblyDelta_of_call (kind := exVocaKind) (a := AB.a) rfl]
  simp

private theorem vc_abb : visiblyCounter exVocaKind [.a, .b, .b] = none := by
  rw [show ([AB.a, AB.b, AB.b] : List AB) = [.a, .b] ++ [.b] from rfl,
    visiblyCounter_append_singleton, vc_ab,
    visiblyDelta_of_ret (kind := exVocaKind) (a := AB.b) rfl]
  simp

private theorem vc_aab : visiblyCounter exVocaKind [.a, .a, .b] = some 1 := by
  rw [show ([AB.a, AB.a, AB.b] : List AB) = [.a, .a] ++ [.b] from rfl,
    visiblyCounter_append_singleton, vc_aa,
    visiblyDelta_of_ret (kind := exVocaKind) (a := AB.b) rfl]
  simp

/-- The VOCA observation table from Figure 4 (`obtableVoca`, `main.tex:1079-1095`) with
`R = {ε, a, ab}` and `C = {ε}`. -/
def exVocaTable : VocaObservationTable AB where
  kind := exVocaKind
  rows := {[], [.a], [.a, .b]}
  cols := {[]}
  rows_nonempty := Finset.insert_nonempty _ _
  cols_nonempty := Finset.singleton_nonempty _
  rows_prefix_closed := by
    rw [isPrefixClosed_iff]
    intro u v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · rw [List.prefix_nil.mp huv]; exact Or.inl rfl
    · rcases List.prefix_cons_iff.mp huv with rfl | ⟨t, rfl, ht⟩
      · exact Or.inl rfl
      · rw [List.prefix_nil.mp ht]; exact Or.inr (Or.inl rfl)
    · rcases List.prefix_cons_iff.mp huv with rfl | ⟨t, rfl, ht⟩
      · exact Or.inl rfl
      · rcases List.prefix_cons_iff.mp ht with rfl | ⟨s, rfl, hs⟩
        · exact Or.inr (Or.inl rfl)
        · rw [List.prefix_nil.mp hs]; exact Or.inr (Or.inr rfl)
  cols_suffix_closed := by
    rw [isSuffixClosed_iff]
    intro u v hv huv
    simp only [Finset.mem_singleton] at hv ⊢
    subst hv
    exact List.suffix_nil.mp huv
  memb w :=
    match visiblyCounter exVocaKind w with
    | none => none
    | some _ =>
        match w with
        | [.a, .b] => some true
        | _ => some false

/-- Figure 4 (`obtableVoca`, `main.tex:1094`): `exVocaTable` is `1`-closed and `1`-consistent. -/
theorem exVocaTable_is1Closed_and_is1Consistent :
    exVocaTable.IsDClosed 1 ∧ exVocaTable.IsDConsistent 1 := by
  constructor
  · rw [VocaObservationTable.isDClosed_iff]
    intro r hr x m hm hle
    simp only [exVocaTable, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> cases x
    · exact ⟨[.a], by simp [exVocaTable],
        (exVocaTable.rowCompatible_iff _ _).mpr ⟨rfl, fun _ _ => Or.inr (Or.inr rfl)⟩⟩
    · change visiblyCounter exVocaKind [.b] = some m at hm
      rw [vc_b] at hm; cases hm
    · change visiblyCounter exVocaKind [.a, .a] = some m at hm
      rw [vc_aa] at hm; injection hm with hm'; omega
    · exact ⟨[.a, .b], by simp [exVocaTable],
        (exVocaTable.rowCompatible_iff _ _).mpr ⟨rfl, fun _ _ => Or.inr (Or.inr rfl)⟩⟩
    · refine ⟨[.a], by simp [exVocaTable], (exVocaTable.rowCompatible_iff _ _).mpr ⟨?_, ?_⟩⟩
      · change visiblyCounter exVocaKind [.a] = visiblyCounter exVocaKind [.a, .b, .a]
        rw [vc_a, vc_aba]
      · intro c hc
        simp only [exVocaTable, Finset.mem_singleton] at hc
        subst hc
        right; right
        change exVocaTable.memb [.a] = exVocaTable.memb [.a, .b, .a]
        simp [exVocaTable, vc_a, vc_aba]
    · change visiblyCounter exVocaKind [.a, .b, .b] = some m at hm
      rw [vc_abb] at hm; cases hm
  · rw [VocaObservationTable.isDConsistent_iff]
    intro r hr s hs m hm _ hcompat x
    simp only [exVocaTable, Finset.mem_insert, Finset.mem_singleton] at hr hs
    have hcomp := (exVocaTable.rowCompatible_iff r s).mp hcompat
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
    · exact (exVocaTable.rowCompatible_iff _ _).mpr ⟨rfl, fun _ _ => Or.inr (Or.inr rfl)⟩
    · have hc := hcomp.1
      change visiblyCounter exVocaKind [] = visiblyCounter exVocaKind [.a] at hc
      rw [vc_nil, vc_a] at hc; cases hc
    · have h0 := hcomp.2 [] (Finset.mem_singleton_self _)
      simp [exVocaTable, vc_ab] at h0
    · have hc := hcomp.1
      change visiblyCounter exVocaKind [.a] = visiblyCounter exVocaKind [] at hc
      rw [vc_a, vc_nil] at hc; cases hc
    · exact (exVocaTable.rowCompatible_iff _ _).mpr ⟨rfl, fun _ _ => Or.inr (Or.inr rfl)⟩
    · have hc := hcomp.1
      change visiblyCounter exVocaKind [.a] = visiblyCounter exVocaKind [.a, .b] at hc
      rw [vc_a, vc_ab] at hc; cases hc
    · have h0 := hcomp.2 [] (Finset.mem_singleton_self _)
      simp [exVocaTable, vc_ab] at h0
    · have hc := hcomp.1
      change visiblyCounter exVocaKind [.a, .b] = visiblyCounter exVocaKind [.a] at hc
      rw [vc_ab, vc_a] at hc; cases hc
    · exact (exVocaTable.rowCompatible_iff _ _).mpr ⟨rfl, fun _ _ => Or.inr (Or.inr rfl)⟩

/-- Joint non-vacuity witness for VOCA passive learning (`theorem_opniVoca_correct`) over
`exVocaKind` on the sample set `S_+ = {ab, aab}`, `S_- = {ε, a}`. -/
theorem theorem_opniVoca_correct_witness :
    let S : SampleSet AB := { pos := {[.a, .b], [.a, .a, .b]}, neg := {[], [.a]} }
    (∀ w ∈ S.pos, (opniVoca exVocaKind S).Accepts w) ∧
    (∀ w ∈ S.neg, ¬ (opniVoca exVocaKind S).Accepts w) ∧
    (∀ w : List AB, (opniVoca exVocaKind S).ce? w = visiblyCounter exVocaKind w) := by
  intro S
  apply theorem_opniVoca_correct exVocaKind
  · rw [SampleSet.isConsistent_iff]
    intro w hpos hneg
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpos hneg
    rcases hpos with rfl | rfl <;> rcases hneg with h | h <;> cases h
  · intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [VOCA.isVisiblyValid_iff]
    rcases hw with rfl | rfl
    · exact ⟨0, vc_ab⟩
    · exact ⟨1, vc_aab⟩

end Papers.arxiv_2509_05762

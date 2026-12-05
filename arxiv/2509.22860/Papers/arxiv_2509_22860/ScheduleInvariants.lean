module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_22860.Protocol

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Control-State Invariants of Ringleader ASGD

One-step monotonicity of `ctrlTrace`, round assignment of arrival events, and inductive
Phase-1/Phase-2 invariants of the Ringleader control state machine under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_22860.monotone_ctrlTrace_iter`,
  `Papers.arxiv_2509_22860.eventRound`,
  `Papers.arxiv_2509_22860.mem_ctrlTrace_tableEvents`,
  `Papers.arxiv_2509_22860.card_ctrlTrace_tableEvents`,
  `Papers.arxiv_2509_22860.ctrlTrace_round_eq_iter_div`,
  `Papers.arxiv_2509_22860.ctrlTrace_phase1_iff_mod_eq_zero`,
  `Papers.arxiv_2509_22860.ctrlTrace_workerIter_of_phase1`,
  `Papers.arxiv_2509_22860.ctrlTrace_workerIter_of_mem_activeSet`,
  `Papers.arxiv_2509_22860.ctrlTrace_disjoint_activeSet_bufferSet_of_phase2`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 3 (Algorithms 1–2) and Section 4–5 control invariants.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

/-! ### One-Step Monotonicity and Event Rounds -/

section Monotonicity

theorem ctrlTrace_iter_le_succ {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (e : ℕ) :
    (ctrlTrace arrival sMin e).iter ≤ (ctrlTrace arrival sMin (e + 1)).iter := by
  rw [ctrlTrace_succ, ctrlStep_def]; dsimp only; split_ifs <;> simp

theorem ctrlTrace_iter_succ_le {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (e : ℕ) :
    (ctrlTrace arrival sMin (e + 1)).iter ≤ (ctrlTrace arrival sMin e).iter + 1 := by
  rw [ctrlTrace_succ, ctrlStep_def]; dsimp only; split_ifs <;> simp

theorem monotone_ctrlTrace_iter {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) :
    Monotone (fun e ↦ (ctrlTrace arrival sMin e).iter) :=
  monotone_nat_of_le_succ (ctrlTrace_iter_le_succ arrival sMin)

/-- Round index to which arrival event `e` contributes its stochastic gradient. -/
def eventRound {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (e : ℕ) : ℕ :=
  let st := ctrlTrace arrival sMin e
  if st.phase1 then st.round
  else if arrival e ∈ st.activeSet then st.round
  else st.round + 1

theorem eventRound_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (e : ℕ) :
    eventRound arrival sMin e =
      let st := ctrlTrace arrival sMin e
      if st.phase1 then st.round
      else if arrival e ∈ st.activeSet then st.round
      else st.round + 1 := by
  rfl

end Monotonicity

section ControlInvariants

private structure CtrlInv {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (e : ℕ)
    (st : RingleaderCtrl n) : Prop where
  table_mem : ∀ i e', e' ∈ st.tableEvents i →
    e' < e ∧ arrival e' = i ∧ eventRound arrival sMin e' = st.round
  buffer_iff : ∀ i e', e' ∈ st.bufferEvents i ↔
    e' < e ∧ arrival e' = i ∧ eventRound arrival sMin e' = st.round + 1
  eventRound_le : ∀ e' < e,
    eventRound arrival sMin e' ≤ if st.phase1 then st.round else st.round + 1
  card_table : ∀ i, (st.tableEvents i).card = st.batch i
  card_buffer : ∀ i, (st.bufferEvents i).card = st.bufferBatch i
  mem_bufferSet : ∀ i, i ∈ st.bufferSet ↔ 0 < st.bufferBatch i
  evalIter_zero : st.round = 0 → ∀ i, st.evalIter i = 0
  evalIter_pos : 0 < st.round →
    (∀ i, (st.round - 1) * n + 1 ≤ st.evalIter i ∧ st.evalIter i ≤ st.round * n) ∧
      Function.Injective st.evalIter
  workerIter_src : ∀ i, 0 < st.workerIter i →
    ∃ e' < e, (ctrlTrace arrival sMin e').iter = st.workerIter i - 1 ∧
      (ctrlTrace arrival sMin (e' + 1)).iter = st.workerIter i ∧ arrival e' = i
  evalIter_src : ∀ i, 0 < st.evalIter i →
    ∃ e' < e, (ctrlTrace arrival sMin e').iter = st.evalIter i - 1 ∧
      (ctrlTrace arrival sMin (e' + 1)).iter = st.evalIter i ∧ arrival e' = i
  phase1_inv : st.phase1 = true →
    st.iter = st.round * n ∧ (∀ i, i ∈ st.activeSet ↔ 0 < st.batch i) ∧
    st.bufferSet = ∅ ∧ (∀ i, st.bufferBatch i = 0) ∧ (∀ i, st.bufferEvents i = ∅) ∧
    st.workerIter = st.evalIter ∧
    (∀ i e', e' ∈ st.tableEvents i ↔
      e' < e ∧ arrival e' = i ∧ eventRound arrival sMin e' = st.round)
  phase2_inv : st.phase1 = false →
    st.activeSet.Nonempty ∧ st.activeSet.card < n ∧
    st.iter + st.activeSet.card = (st.round + 1) * n ∧ st.round * n < st.iter ∧
    max 1 sMin ≤ harmonicMean st.batch ∧ (∀ i, 0 < st.batch i) ∧
    Disjoint st.activeSet st.bufferSet ∧
    (∀ i ∈ st.activeSet, st.workerIter i = st.evalIter i) ∧
    (∀ i, i ∉ st.activeSet → st.round * n + 1 ≤ st.workerIter i ∧ st.workerIter i ≤ st.iter) ∧
    Set.InjOn st.workerIter {i : Fin n | i ∉ st.activeSet} ∧
    (∀ i ∈ st.activeSet, ∀ e', e' ∈ st.tableEvents i ↔
      e' < e ∧ arrival e' = i ∧ eventRound arrival sMin e' = st.round)

theorem card_update_insert {n : ℕ} {f : Fin n → Finset ℕ} {b : Fin n → ℕ}
    {e : ℕ} {j : Fin n} (hcard : ∀ i, (f i).card = b i) (hne : e ∉ f j) (i : Fin n) :
    (Function.update f j (insert e (f j)) i).card = Function.update b j (b j + 1) i := by
  by_cases hij : i = j
  · subst hij; simp [Finset.card_insert_of_notMem hne, hcard]
  · simp [hij, hcard]

private theorem mem_insert_iff_pos_update {n : ℕ} {S : Finset (Fin n)} {b : Fin n → ℕ}
    {j : Fin n} (hS : ∀ i, i ∈ S ↔ 0 < b i) (i : Fin n) :
    i ∈ insert j S ↔ 0 < Function.update b j (b j + 1) i := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hS]

theorem harmonicMean_le_update {n : ℕ} (hn : 0 < n) (b : Fin n → ℕ) (j : Fin n) :
    harmonicMean b ≤ harmonicMean (Function.update b j (b j + 1)) := by
  refine harmonicMean_mono hn fun i ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem mem_lt_succ_of_ne {n : ℕ} {arrival : ℕ → Fin n} (P : ℕ → Prop) {e e' : ℕ}
    {i : Fin n} (h : arrival e ≠ i ∨ ¬ P e) :
    (e' < e ∧ arrival e' = i ∧ P e') ↔ (e' < e + 1 ∧ arrival e' = i ∧ P e') := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with hlt | rfl
  · exact ⟨hlt, h2, h3⟩
  · rcases h with hne | hnp
    · exact absurd h2 hne
    · exact absurd h3 hnp

theorem mem_update_insert_iff {n : ℕ} {arrival : ℕ → Fin n} {f : Fin n → Finset ℕ}
    {P : ℕ → Prop} {e : ℕ}
    (hf : ∀ i e', e' ∈ f i ↔ e' < e ∧ arrival e' = i ∧ P e') (hPe : P e) (i : Fin n) (e' : ℕ) :
    e' ∈ Function.update f (arrival e) (insert e (f (arrival e))) i ↔
      e' < e + 1 ∧ arrival e' = i ∧ P e' := by
  by_cases hij : i = arrival e
  · subst hij; rw [Function.update_self, Finset.mem_insert, hf]
    constructor
    · rintro (he' | ⟨h1, h2, h3⟩)
      · subst he'; exact ⟨Nat.lt_succ_self _, rfl, hPe⟩
      · exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with hlt | rfl
      · exact Or.inr ⟨hlt, h2, h3⟩
      · exact Or.inl rfl
  · rw [Function.update_of_ne hij, hf]
    exact mem_lt_succ_of_ne P (Or.inl (Ne.symm hij))

private theorem injOn_update_succ {n : ℕ} {w : Fin n → ℕ} {k : ℕ} {j : Fin n}
    {S S' : Set (Fin n)} (hinj : Set.InjOn w S) (hle : ∀ i ∈ S, w i ≤ k)
    (hsub : ∀ i ∈ S', i ≠ j → i ∈ S) :
    Set.InjOn (Function.update w j (k + 1)) S' := by
  intro i₁ hi₁ i₂ hi₂ hEq
  by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
  · exact h1.trans h2.symm
  · subst h1; rw [Function.update_self, Function.update_of_ne h2] at hEq
    have := hle i₂ (hsub i₂ hi₂ h2); omega
  · subst h2; rw [Function.update_self, Function.update_of_ne h1] at hEq
    have := hle i₁ (hsub i₁ hi₁ h1); omega
  · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hEq
    exact hinj (hsub i₁ hi₁ h1) (hsub i₂ hi₂ h2) hEq

private theorem src_update_succ {n : ℕ} {arrival : ℕ → Fin n} {sMin : ℝ} {e : ℕ} {w : Fin n → ℕ}
    (hsrc : ∀ i, 0 < w i → ∃ e' < e, (ctrlTrace arrival sMin e').iter = w i - 1 ∧
      (ctrlTrace arrival sMin (e' + 1)).iter = w i ∧ arrival e' = i)
    (hstep : (ctrlTrace arrival sMin (e + 1)).iter = (ctrlTrace arrival sMin e).iter + 1)
    (i : Fin n)
    (hi : 0 < Function.update w (arrival e) ((ctrlTrace arrival sMin e).iter + 1) i) :
    ∃ e' < e + 1,
      (ctrlTrace arrival sMin e').iter =
        Function.update w (arrival e) ((ctrlTrace arrival sMin e).iter + 1) i - 1 ∧
      (ctrlTrace arrival sMin (e' + 1)).iter =
        Function.update w (arrival e) ((ctrlTrace arrival sMin e).iter + 1) i ∧
      arrival e' = i := by
  by_cases hij : i = arrival e
  · subst hij
    exact ⟨e, Nat.lt_succ_self e, by simp only [Function.update_self, Nat.add_sub_cancel],
      by simp only [Function.update_self, hstep], rfl⟩
  · simp only [Function.update_of_ne hij] at hi ⊢
    rcases hsrc i hi with ⟨e', he', h1, h2, h3⟩
    exact ⟨e', Nat.lt_succ_of_lt he', h1, h2, h3⟩

private theorem ctrlInv_trace {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ) (e : ℕ) :
    CtrlInv arrival sMin e (ctrlTrace arrival sMin e) := by
  induction e with
  | zero =>
    rw [ctrlTrace_zero]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, fun _ ↦ ⟨by simp, by simp, by simp, by simp, by simp, by ext i; simp, by simp⟩,
      by simp⟩
  | succ e ih =>
    set st := ctrlTrace arrival sMin e with hst
    set j := arrival e with hj_def
    have hnot_tab : e ∉ st.tableEvents j := fun h ↦ Nat.lt_irrefl e (ih.table_mem j e h).1
    have hnot_buf : e ∉ st.bufferEvents j := fun h ↦ Nat.lt_irrefl e ((ih.buffer_iff j e).1 h).1
    have hstep_of : ∀ r : RingleaderCtrl n, ctrlTrace arrival sMin (e + 1) = r →
        r.iter = st.iter + 1 → (ctrlTrace arrival sMin (e + 1)).iter = st.iter + 1 :=
      fun _ h1 h2 ↦ by rw [h1, h2]
    by_cases hp1 : st.phase1 = true
    · obtain ⟨hiter, hact, hbufS, hbufB, hbufE, hwEq, htab_iff⟩ := ih.phase1_inv hp1
      have hev_e : eventRound arrival sMin e = st.round := by
        rw [eventRound_def]; simp only [← hst, hp1, ↓reduceIte]
      have hev_le : ∀ e' < e, eventRound arrival sMin e' ≤ st.round := fun e' he' ↦ by
        simpa only [hp1, ↓reduceIte] using ih.eventRound_le e' he'
      set b' := Function.update st.batch j (st.batch j + 1) with hb'
      set ev' := Function.update st.tableEvents j (insert e (st.tableEvents j)) with hev'
      set wIter' := Function.update st.workerIter j (st.iter + 1) with hw'
      by_cases hready : phase1Ready sMin b' = true
      · have hhm : max 1 sMin ≤ harmonicMean b' := phase1Ready_eq_true_iff.1 hready
        have hb'_pos : ∀ i, 0 < b' i :=
          (one_le_harmonicMean_iff hn).1 ((le_max_left 1 sMin).trans hhm)
        set Srem := (Finset.univ : Finset (Fin n)).erase j with hSrem_def
        by_cases hSrem : Srem = ∅
        · have hst1 : ctrlTrace arrival sMin (e + 1) =
              { phase1 := true, iter := st.iter + 1, round := st.round + 1, activeSet := ∅,
                batch := fun _ ↦ 0, tableEvents := fun _ ↦ ∅, bufferSet := ∅,
                bufferBatch := fun _ ↦ 0, bufferEvents := fun _ ↦ ∅,
                workerIter := wIter', evalIter := wIter' } := by
            rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
            simp only [← hst, ← hj_def, hp1, ← hb', hready, ← hSrem_def, hSrem, ← hw', ↓reduceIte]
          have hall_eq : ∀ i : Fin n, i = j := fun i ↦ by
            by_contra hij; have : i ∈ Srem := Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
            simp [hSrem] at this
          have hn1 : n = 1 := by
            have h0 : Srem.card = 0 := by simp [hSrem]
            rw [hSrem_def, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              Fintype.card_fin] at h0; omega
          have hsrc' := src_update_succ ih.workerIter_src (hstep_of _ hst1 rfl)
          rw [hst1]
          refine ⟨by simp, ?_, ?_, by simp, by simp, by simp, by simp, ?_, hsrc', hsrc', ?_,
            by simp⟩
          · intro i e'; simp only [Finset.notMem_empty, false_iff, not_and]
            intro he' _ _; rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · have := hev_le e' hlt; omega
            · omega
          · intro e' he'; simp only [↓reduceIte]
            rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · exact (hev_le e' hlt).trans (Nat.le_succ _)
            · exact hev_e.le.trans (Nat.le_succ _)
          · intro _; dsimp only
            refine ⟨fun i ↦ ?_, fun i₁ i₂ _ ↦ (hall_eq i₁).trans (hall_eq i₂).symm⟩
            rw [hall_eq i, hw', Function.update_self]; simp only [hiter, hn1, mul_one]; omega
          · intro _; dsimp only
            refine ⟨by simp only [hiter, hn1, mul_one], by simp, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
              rfl, fun i e' ↦ ?_⟩
            simp only [Finset.notMem_empty, false_iff, not_and]
            intro he' _ _; rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · have := hev_le e' hlt; omega
            · omega
        · have hst1 : ctrlTrace arrival sMin (e + 1) =
              { phase1 := false, iter := st.iter + 1, round := st.round, activeSet := Srem,
                batch := b', tableEvents := ev', bufferSet := ∅, bufferBatch := fun _ ↦ 0,
                bufferEvents := fun _ ↦ ∅, workerIter := wIter', evalIter := st.evalIter } := by
            rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
            simp only [← hst, ← hj_def, hp1, ← hb', ← hev', hready, ← hSrem_def, hSrem, ← hw',
              ↓reduceIte]
          have hSrem_card : Srem.card = n - 1 := by
            rw [hSrem_def, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              Fintype.card_fin]
          have hsrc' := src_update_succ ih.workerIter_src (hstep_of _ hst1 rfl)
          rw [hst1]
          refine ⟨?_, ?_, ?_, card_update_insert ih.card_table hnot_tab, by simp, by simp,
            ih.evalIter_zero, ih.evalIter_pos, hsrc', ?_, by simp, ?_⟩
          · intro i e' he'; exact (mem_update_insert_iff htab_iff hev_e i e').1 he'
          · intro i e'; simp only [Finset.notMem_empty, false_iff, not_and]
            intro he' _ _; rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · have := hev_le e' hlt; omega
            · omega
          · intro e' he'; simp only [Bool.false_eq_true, ↓reduceIte]
            rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · exact (hev_le e' hlt).trans (Nat.le_succ _)
            · exact hev_e.le.trans (Nat.le_succ _)
          · intro i hi; rcases ih.evalIter_src i hi with ⟨e', he', h1, h2, h3⟩
            exact ⟨e', Nat.lt_succ_of_lt he', h1, h2, h3⟩
          · intro _; dsimp only
            refine ⟨Finset.nonempty_iff_ne_empty.2 hSrem, by omega,
              by rw [hiter, hSrem_card, Nat.add_mul, one_mul]; omega,
              by omega, hhm, hb'_pos, Finset.disjoint_empty_right _, ?_, ?_, ?_, ?_⟩
            · intro i hi; rw [hw', Function.update_of_ne (Finset.mem_erase.1 hi).1, hwEq]
            · intro i hi
              have hij : i = j := by
                by_contra hne; exact hi (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩)
              subst hij; rw [hw', Function.update_self, hiter]; omega
            · intro i₁ hi₁ i₂ hi₂ _
              have h1 : i₁ = j := by
                by_contra hne; exact hi₁ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i₁⟩)
              have h2 : i₂ = j := by
                by_contra hne; exact hi₂ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i₂⟩)
              exact h1.trans h2.symm
            · intro i hi e'; exact mem_update_insert_iff htab_iff hev_e i e'
      · have hready_f : phase1Ready sMin b' = false := Bool.eq_false_iff.2 hready
        have hst1 : ctrlTrace arrival sMin (e + 1) =
            { st with
              activeSet := insert j st.activeSet
              batch := b'
              tableEvents := ev' } := by
          rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
          simp only [← hst, ← hj_def, hp1, ← hb', ← hev', hready_f, Bool.false_eq_true, ↓reduceIte]
        rw [hst1]
        refine ⟨fun i e' h ↦ (mem_update_insert_iff htab_iff hev_e i e').1 h, ?_, ?_,
          card_update_insert ih.card_table hnot_tab, ih.card_buffer, ih.mem_bufferSet,
          ih.evalIter_zero, ih.evalIter_pos, ?_, ?_, ?_, by simp [hp1]⟩
        · intro i e'; dsimp only; rw [hbufE]; simp only [Finset.notMem_empty, false_iff, not_and]
          intro he' _ _; rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
          · have := hev_le e' hlt; omega
          · omega
        · intro e' he'; simp only [hp1, ↓reduceIte]
          rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
          · exact hev_le e' hlt
          · exact hev_e.le
        · intro i hi; rcases ih.workerIter_src i hi with ⟨e', he', h1, h2, h3⟩
          exact ⟨e', Nat.lt_succ_of_lt he', h1, h2, h3⟩
        · intro i hi; rcases ih.evalIter_src i hi with ⟨e', he', h1, h2, h3⟩
          exact ⟨e', Nat.lt_succ_of_lt he', h1, h2, h3⟩
        · intro _; dsimp only
          exact ⟨hiter, mem_insert_iff_pos_update hact, hbufS, hbufB, hbufE, hwEq,
            mem_update_insert_iff htab_iff hev_e⟩
    · have hp2 : st.phase1 = false := Bool.eq_false_iff.2 hp1
      obtain ⟨hS_ne, hS_lt, hiter_add, hround_lt, hhm, hb_pos, hdisj, hw_act, hw_nact, hw_inj,
        htab_act⟩ := ih.phase2_inv hp2
      have hev_le : ∀ e' < e, eventRound arrival sMin e' ≤ st.round + 1 := fun e' he' ↦ by
        simpa only [hp2, Bool.false_eq_true, ↓reduceIte] using ih.eventRound_le e' he'
      by_cases hj : j ∈ st.activeSet
      · have hev_e : eventRound arrival sMin e = st.round := by
          rw [eventRound_def]; simp only [← hst, hp2, Bool.false_eq_true, ← hj_def, hj, ↓reduceIte]
        set b' := Function.update st.batch j (st.batch j + 1) with hb'
        set ev' := Function.update st.tableEvents j (insert e (st.tableEvents j)) with hev'
        set Srem := st.activeSet.erase j with hSrem_def
        set wIter' := Function.update st.workerIter j (st.iter + 1) with hw'
        have hSrem_card : Srem.card + 1 = st.activeSet.card := Finset.card_erase_add_one hj
        by_cases hSrem : Srem = ∅
        · have hst1 : ctrlTrace arrival sMin (e + 1) =
              { phase1 := true, iter := st.iter + 1, round := st.round + 1,
                activeSet := st.bufferSet, batch := st.bufferBatch, tableEvents := st.bufferEvents,
                bufferSet := ∅, bufferBatch := fun _ ↦ 0, bufferEvents := fun _ ↦ ∅,
                workerIter := wIter', evalIter := wIter' } := by
            rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
            simp only [← hst, ← hj_def, hp2, Bool.false_eq_true, hj, ← hSrem_def, hSrem, ← hw',
              ↓reduceIte]
          have hS_card1 : st.activeSet.card = 1 := by
            have : Srem.card = 0 := by simp [hSrem]
            omega
          have hnot_act : ∀ i : Fin n, i ≠ j → i ∉ st.activeSet := fun i hij hi ↦ by
            have : i ∈ Srem := Finset.mem_erase.2 ⟨hij, hi⟩
            simp [hSrem] at this
          have htab_iff' : ∀ i e', e' ∈ st.bufferEvents i ↔
              e' < e + 1 ∧ arrival e' = i ∧ eventRound arrival sMin e' = st.round + 1 :=
            fun i e' ↦ (ih.buffer_iff i e').trans
              (mem_lt_succ_of_ne (fun x ↦ eventRound arrival sMin x = st.round + 1)
                (Or.inr (by omega)))
          have hsrc' := src_update_succ ih.workerIter_src (hstep_of _ hst1 rfl)
          rw [hst1]
          refine ⟨fun i e' h ↦ (htab_iff' i e').1 h, ?_, ?_, ih.card_buffer, by simp, by simp,
            by simp, ?_, hsrc', hsrc', ?_, by simp⟩
          · intro i e'; simp only [Finset.notMem_empty, false_iff, not_and]
            intro he' _ _; rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · have := hev_le e' hlt; omega
            · omega
          · intro e' he'; simp only [↓reduceIte]
            rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · exact hev_le e' hlt
            · exact hev_e.le.trans (Nat.le_succ _)
          · intro _; dsimp only; simp only [Nat.add_sub_cancel]
            refine ⟨fun i ↦ ?_, ?_⟩
            · by_cases hij : i = j
              · subst hij; rw [hw', Function.update_self]; omega
              · rw [hw', Function.update_of_ne hij]
                obtain ⟨hlo, hhi⟩ := hw_nact i (hnot_act i hij); omega
            · rw [← Set.injOn_univ]
              exact injOn_update_succ hw_inj (fun i hi ↦ (hw_nact i hi).2)
                (fun i _ hij ↦ hnot_act i hij)
          · intro _; dsimp only
            exact ⟨by omega, ih.mem_bufferSet, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, htab_iff'⟩
        · have hst1 : ctrlTrace arrival sMin (e + 1) =
              { st with
                iter := st.iter + 1
                activeSet := Srem
                batch := b'
                tableEvents := ev'
                workerIter := wIter' } := by
            rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
            simp only [← hst, ← hj_def, hp2, Bool.false_eq_true, hj, ← hb', ← hev', ← hSrem_def,
              hSrem, ← hw', ↓reduceIte]
          have hhm' : max 1 sMin ≤ harmonicMean b' := hhm.trans (harmonicMean_le_update hn _ _)
          have hsrc' := src_update_succ ih.workerIter_src (hstep_of _ hst1 rfl)
          rw [hst1]
          refine ⟨?_, ?_, ?_, card_update_insert ih.card_table hnot_tab, ih.card_buffer,
            ih.mem_bufferSet, ih.evalIter_zero, ih.evalIter_pos, hsrc', ?_, by simp [hp2], ?_⟩
          · intro i e' he'; dsimp only at he' ⊢
            by_cases hij : i = j
            · rw [hij, hev', Function.update_self, Finset.mem_insert] at he'
              rcases he' with rfl | he'
              · exact ⟨Nat.lt_succ_self e', hij.symm, hev_e⟩
              · obtain ⟨h1, h2, h3⟩ := ih.table_mem j e' he'
                exact ⟨Nat.lt_succ_of_lt h1, h2.trans hij.symm, h3⟩
            · simp only [hev', Function.update_of_ne hij] at he'
              obtain ⟨h1, h2, h3⟩ := ih.table_mem i e' he'; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
          · intro i e'; dsimp only
            exact (ih.buffer_iff i e').trans
              (mem_lt_succ_of_ne (fun x ↦ eventRound arrival sMin x = st.round + 1)
                (Or.inr (by omega)))
          · intro e' he'; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
            rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
            · exact hev_le e' hlt
            · exact hev_e.le.trans (Nat.le_succ _)
          · intro i hi; rcases ih.evalIter_src i hi with ⟨e', he', h1, h2, h3⟩
            exact ⟨e', Nat.lt_succ_of_lt he', h1, h2, h3⟩
          · intro _; dsimp only
            refine ⟨Finset.nonempty_iff_ne_empty.2 hSrem, by omega, by omega, by omega, hhm',
              (one_le_harmonicMean_iff hn).1 ((le_max_left 1 sMin).trans hhm'),
              hdisj.mono_left (Finset.erase_subset j st.activeSet), ?_, ?_, ?_, ?_⟩
            · intro i hi; obtain ⟨hij, hia⟩ := Finset.mem_erase.1 hi
              rw [hw', Function.update_of_ne hij, hw_act i hia]
            · intro i hi
              by_cases hij : i = j
              · subst hij; rw [hw', Function.update_self]; omega
              · have hna : i ∉ st.activeSet := fun hia ↦ hi (Finset.mem_erase.2 ⟨hij, hia⟩)
                rw [hw', Function.update_of_ne hij]
                obtain ⟨hlo, hhi⟩ := hw_nact i hna; omega
            · exact injOn_update_succ hw_inj (fun i hi ↦ (hw_nact i hi).2)
                (fun i hi hij hia ↦ hi (Finset.mem_erase.2 ⟨hij, hia⟩))
            · intro i hi e'; obtain ⟨hij, hia⟩ := Finset.mem_erase.1 hi
              rw [hev', Function.update_of_ne hij, htab_act i hia]
              exact mem_lt_succ_of_ne (fun x ↦ eventRound arrival sMin x = st.round)
                (Or.inl (by rw [← hj_def]; exact Ne.symm hij))
      · have hev_e : eventRound arrival sMin e = st.round + 1 := by
          rw [eventRound_def]; simp only [← hst, hp2, Bool.false_eq_true, ← hj_def, hj, ↓reduceIte]
        have hst1 : ctrlTrace arrival sMin (e + 1) =
            { st with
              bufferSet := insert j st.bufferSet
              bufferBatch := Function.update st.bufferBatch j (st.bufferBatch j + 1)
              bufferEvents :=
                Function.update st.bufferEvents j (insert e (st.bufferEvents j)) } := by
          rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
          simp only [← hst, ← hj_def, hp2, Bool.false_eq_true, hj, ↓reduceIte]
        rw [hst1]
        refine ⟨fun i e' h ↦
            let ⟨h1, h2, h3⟩ := ih.table_mem i e' h; ⟨Nat.lt_succ_of_lt h1, h2, h3⟩,
          mem_update_insert_iff ih.buffer_iff hev_e, ?_, ih.card_table,
          card_update_insert ih.card_buffer hnot_buf, mem_insert_iff_pos_update ih.mem_bufferSet,
          ih.evalIter_zero, ih.evalIter_pos, ?_, ?_, by simp [hp2], ?_⟩
        · intro e' he'; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
          rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
          · exact hev_le e' hlt
          · exact hev_e.le
        · intro i hi; obtain ⟨e', he', h1, h2, h3⟩ := ih.workerIter_src i hi
          exact ⟨e', Nat.lt_succ_of_lt he', h1, h2, h3⟩
        · intro i hi; rcases ih.evalIter_src i hi with ⟨e', he', h1, h2, h3⟩
          exact ⟨e', Nat.lt_succ_of_lt he', h1, h2, h3⟩
        · intro _; dsimp only
          refine ⟨hS_ne, hS_lt, hiter_add, hround_lt, hhm, hb_pos,
            Finset.disjoint_insert_right.2 ⟨hj, hdisj⟩, hw_act, hw_nact, hw_inj, fun i hi e' ↦ ?_⟩
          exact (htab_act i hi e').trans
            (mem_lt_succ_of_ne (fun x ↦ eventRound arrival sMin x = st.round)
              (Or.inl fun h ↦ hj (by rwa [hj_def, h])))

theorem mem_ctrlTrace_tableEvents {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e e' : ℕ} {i : Fin n} (he : e' ∈ (ctrlTrace arrival sMin e).tableEvents i) :
    e' < e ∧ arrival e' = i :=
  let h := (ctrlInv_trace hn arrival sMin e).table_mem i e' he; ⟨h.1, h.2.1⟩

theorem mem_ctrlTrace_bufferEvents {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e e' : ℕ} {i : Fin n} (he : e' ∈ (ctrlTrace arrival sMin e).bufferEvents i) :
    e' < e ∧ arrival e' = i :=
  let h := ((ctrlInv_trace hn arrival sMin e).buffer_iff i e').1 he; ⟨h.1, h.2.1⟩

theorem card_ctrlTrace_tableEvents {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (e : ℕ) (i : Fin n) :
    ((ctrlTrace arrival sMin e).tableEvents i).card = (ctrlTrace arrival sMin e).batch i :=
  (ctrlInv_trace hn arrival sMin e).card_table i

theorem card_ctrlTrace_bufferEvents {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (e : ℕ) (i : Fin n) :
    ((ctrlTrace arrival sMin e).bufferEvents i).card = (ctrlTrace arrival sMin e).bufferBatch i :=
  (ctrlInv_trace hn arrival sMin e).card_buffer i

theorem mem_ctrlTrace_bufferSet_iff {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (e : ℕ) (i : Fin n) :
    i ∈ (ctrlTrace arrival sMin e).bufferSet ↔ 0 < (ctrlTrace arrival sMin e).bufferBatch i :=
  (ctrlInv_trace hn arrival sMin e).mem_bufferSet i

theorem ctrlTrace_evalIter_of_round_zero {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hr : (ctrlTrace arrival sMin e).round = 0) (i : Fin n) :
    (ctrlTrace arrival sMin e).evalIter i = 0 :=
  (ctrlInv_trace hn arrival sMin e).evalIter_zero hr i

theorem ctrlTrace_evalIter_bounds {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hr : 0 < (ctrlTrace arrival sMin e).round) (i : Fin n) :
    ((ctrlTrace arrival sMin e).round - 1) * n + 1 ≤ (ctrlTrace arrival sMin e).evalIter i ∧
      (ctrlTrace arrival sMin e).evalIter i ≤ (ctrlTrace arrival sMin e).round * n :=
  ((ctrlInv_trace hn arrival sMin e).evalIter_pos hr).1 i

theorem injective_ctrlTrace_evalIter {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hr : 0 < (ctrlTrace arrival sMin e).round) :
    Function.Injective (ctrlTrace arrival sMin e).evalIter :=
  ((ctrlInv_trace hn arrival sMin e).evalIter_pos hr).2

theorem ctrlTrace_iter_of_phase1 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = true) :
    (ctrlTrace arrival sMin e).iter = (ctrlTrace arrival sMin e).round * n :=
  ((ctrlInv_trace hn arrival sMin e).phase1_inv hp).1

theorem mem_ctrlTrace_activeSet_of_phase1 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = true) (i : Fin n) :
    i ∈ (ctrlTrace arrival sMin e).activeSet ↔ 0 < (ctrlTrace arrival sMin e).batch i :=
  ((ctrlInv_trace hn arrival sMin e).phase1_inv hp).2.1 i

theorem ctrlTrace_buffer_of_phase1 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = true) :
    (ctrlTrace arrival sMin e).bufferSet = ∅ ∧ (∀ i, (ctrlTrace arrival sMin e).bufferBatch i = 0) ∧
      (∀ i, (ctrlTrace arrival sMin e).bufferEvents i = ∅) := by
  obtain ⟨_, _, h1, h2, h3, _⟩ := (ctrlInv_trace hn arrival sMin e).phase1_inv hp
  exact ⟨h1, h2, h3⟩

theorem ctrlTrace_workerIter_of_phase1 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = true) :
    (ctrlTrace arrival sMin e).workerIter = (ctrlTrace arrival sMin e).evalIter :=
  ((ctrlInv_trace hn arrival sMin e).phase1_inv hp).2.2.2.2.2.1

theorem ctrlTrace_activeSet_nonempty_of_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) :
    (ctrlTrace arrival sMin e).activeSet.Nonempty :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).1

theorem ctrlTrace_activeSet_card_lt_of_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) :
    (ctrlTrace arrival sMin e).activeSet.card < n :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.1

theorem ctrlTrace_iter_add_activeSet_card_of_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) :
    (ctrlTrace arrival sMin e).iter + (ctrlTrace arrival sMin e).activeSet.card =
      ((ctrlTrace arrival sMin e).round + 1) * n :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.1

theorem ctrlTrace_round_mul_lt_iter_of_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) :
    (ctrlTrace arrival sMin e).round * n < (ctrlTrace arrival sMin e).iter :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.2.1

theorem ctrlTrace_harmonicMean_of_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) :
    max 1 sMin ≤ harmonicMean (ctrlTrace arrival sMin e).batch :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.2.2.1

theorem ctrlTrace_batch_pos_of_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) (i : Fin n) :
    0 < (ctrlTrace arrival sMin e).batch i :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.2.2.2.1 i

theorem ctrlTrace_disjoint_activeSet_bufferSet_of_phase2 {n : ℕ} (hn : 0 < n)
    {arrival : ℕ → Fin n} {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) :
    Disjoint (ctrlTrace arrival sMin e).activeSet (ctrlTrace arrival sMin e).bufferSet :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.2.2.2.2.1

theorem ctrlTrace_workerIter_of_mem_activeSet {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) {i : Fin n}
    (hi : i ∈ (ctrlTrace arrival sMin e).activeSet) :
    (ctrlTrace arrival sMin e).workerIter i = (ctrlTrace arrival sMin e).evalIter i :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.2.2.2.2.2.1 i hi

theorem ctrlTrace_workerIter_bounds_of_notMem_activeSet {n : ℕ} (hn : 0 < n)
    {arrival : ℕ → Fin n} {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false)
    {i : Fin n} (hi : i ∉ (ctrlTrace arrival sMin e).activeSet) :
    (ctrlTrace arrival sMin e).round * n + 1 ≤ (ctrlTrace arrival sMin e).workerIter i ∧
      (ctrlTrace arrival sMin e).workerIter i ≤ (ctrlTrace arrival sMin e).iter :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.2.2.2.2.2.2.1 i hi

theorem injOn_ctrlTrace_workerIter_of_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = false) :
    Set.InjOn (ctrlTrace arrival sMin e).workerIter
      {i : Fin n | i ∉ (ctrlTrace arrival sMin e).activeSet} :=
  ((ctrlInv_trace hn arrival sMin e).phase2_inv hp).2.2.2.2.2.2.2.2.2.1

theorem ctrlTrace_round_eq_iter_div {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (e : ℕ) : (ctrlTrace arrival sMin e).round = (ctrlTrace arrival sMin e).iter / n := by
  by_cases hp : (ctrlTrace arrival sMin e).phase1 = true
  · rw [ctrlTrace_iter_of_phase1 hn hp, Nat.mul_div_cancel _ hn]
  · have hp2 : (ctrlTrace arrival sMin e).phase1 = false := Bool.eq_false_iff.2 hp
    have hlo := ctrlTrace_round_mul_lt_iter_of_phase2 hn hp2
    have hadd := ctrlTrace_iter_add_activeSet_card_of_phase2 hn hp2
    have hpos : 0 < (ctrlTrace arrival sMin e).activeSet.card :=
      Finset.card_pos.2 (ctrlTrace_activeSet_nonempty_of_phase2 hn hp2)
    have hle : (ctrlTrace arrival sMin e).round ≤ (ctrlTrace arrival sMin e).iter / n :=
      (Nat.le_div_iff_mul_le hn).2 hlo.le
    have hlt : (ctrlTrace arrival sMin e).iter / n < (ctrlTrace arrival sMin e).round + 1 :=
      (Nat.div_lt_iff_lt_mul hn).2 (by omega)
    omega

theorem ctrlTrace_phase1_iff_mod_eq_zero {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (e : ℕ) :
    (ctrlTrace arrival sMin e).phase1 = true ↔ (ctrlTrace arrival sMin e).iter % n = 0 := by
  constructor
  · intro hp; rw [ctrlTrace_iter_of_phase1 hn hp, Nat.mul_mod_left]
  · intro hmod
    by_contra hp
    have hp2 : (ctrlTrace arrival sMin e).phase1 = false := Bool.eq_false_iff.2 hp
    have hlo := ctrlTrace_round_mul_lt_iter_of_phase2 hn hp2
    have hdiv := ctrlTrace_round_eq_iter_div hn arrival sMin e
    have hdm := Nat.div_add_mod (ctrlTrace arrival sMin e).iter n
    rw [hmod, add_zero, ← hdiv, mul_comm] at hdm; omega

theorem ctrlTrace_phase1_eq_false_iff {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (e : ℕ) :
    (ctrlTrace arrival sMin e).phase1 = false ↔ (ctrlTrace arrival sMin e).iter % n ≠ 0 := by
  rw [Bool.eq_false_iff, ne_eq, ctrlTrace_phase1_iff_mod_eq_zero hn]

theorem ctrlTrace_phase2_range {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e₁ e₂ : ℕ} (h12 : e₁ ≤ e₂)
    (hmod : ∀ e, e₁ ≤ e → e ≤ e₂ → (ctrlTrace arrival sMin e).iter % n ≠ 0) :
    (∀ i, (ctrlTrace arrival sMin e₁).batch i ≤ (ctrlTrace arrival sMin e₂).batch i) ∧
      (ctrlTrace arrival sMin e₂).activeSet ⊆ (ctrlTrace arrival sMin e₁).activeSet ∧
      (ctrlTrace arrival sMin e₂).evalIter = (ctrlTrace arrival sMin e₁).evalIter := by
  induction e₂, h12 using Nat.le_induction with
  | base => exact ⟨fun _ ↦ le_rfl, Finset.Subset.rfl, rfl⟩
  | succ e hle ih =>
    obtain ⟨hb, hS, hev⟩ := ih fun e' h1 h2 ↦ hmod e' h1 (h2.trans (Nat.le_succ e))
    have hp_e : (ctrlTrace arrival sMin e).phase1 = false :=
      (ctrlTrace_phase1_eq_false_iff hn arrival sMin e).2 (hmod e hle (Nat.le_succ e))
    have hp_s : (ctrlTrace arrival sMin (e + 1)).phase1 = false :=
      (ctrlTrace_phase1_eq_false_iff hn arrival sMin (e + 1)).2
        (hmod (e + 1) (hle.trans (Nat.le_succ e)) le_rfl)
    rw [ctrlTrace_succ, ctrlStep_def] at hp_s ⊢; dsimp only at hp_s ⊢
    by_cases hj : arrival e ∈ (ctrlTrace arrival sMin e).activeSet
    · simp only [hp_e, Bool.false_eq_true, ↓reduceIte, hj] at hp_s ⊢
      by_cases hrem : (ctrlTrace arrival sMin e).activeSet.erase (arrival e) = ∅
      · simp [hrem] at hp_s
      · simp only [hrem, ↓reduceIte]
        refine ⟨fun i ↦ (hb i).trans ?_, (Finset.erase_subset _ _).trans hS, hev⟩
        by_cases hij : i = arrival e
        · subst hij; simp
        · simp [hij]
    · simp only [hp_e, Bool.false_eq_true, ↓reduceIte, hj]
      exact ⟨hb, hS, hev⟩

theorem mem_ctrlTrace_tableEvents_round {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e e' : ℕ} {i : Fin n} (he : e' ∈ (ctrlTrace arrival sMin e).tableEvents i) :
    e' < e ∧ arrival e' = i ∧ eventRound arrival sMin e' = (ctrlTrace arrival sMin e).round :=
  (ctrlInv_trace hn arrival sMin e).table_mem i e' he

theorem exists_evalIter_source {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {e : ℕ} {i : Fin n} (hi : 0 < (ctrlTrace arrival sMin e).evalIter i) :
    ∃ e' < e, (ctrlTrace arrival sMin e').iter = (ctrlTrace arrival sMin e).evalIter i - 1 ∧
      (ctrlTrace arrival sMin (e' + 1)).iter = (ctrlTrace arrival sMin e).evalIter i ∧
      arrival e' = i :=
  (ctrlInv_trace hn arrival sMin e).evalIter_src i hi

theorem mem_ctrlTrace_tableEvents_iff_of_phase1 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    {sMin : ℝ} {e : ℕ} (hp : (ctrlTrace arrival sMin e).phase1 = true) (i : Fin n) (e' : ℕ) :
    e' ∈ (ctrlTrace arrival sMin e).tableEvents i ↔
      e' < e ∧ arrival e' = i ∧ eventRound arrival sMin e' = (ctrlTrace arrival sMin e).round :=
  ((ctrlInv_trace hn arrival sMin e).phase1_inv hp).2.2.2.2.2.2 i e'

end ControlInvariants

end Papers.arxiv_2509_22860

end

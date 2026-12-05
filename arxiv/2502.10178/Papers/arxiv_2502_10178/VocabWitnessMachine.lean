module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.VocabMarkovDefs

import Mathlib.Tactic.FinCases

/-!
# General-Vocabulary Finite-State Epoch Estimator Machine and Deterministic Trace

Formalizes the finite-alphabet (`Fin S`) first-visit probe automaton (`VocabProbeState`,
`vocabProbeStep`, `runVocabProbe`, `vocabProbePasses`, `vocabTrialAllSaw1`, `anyVocabTrialPasses`),
the finite-state epoch estimator machine (`VocabRecurrentEstState`, `vocabWitnessS₀`,
`vocabWitnessH`, simplex-normalized `vocabWitnessG`) with a flattened 1-level linear slot schedule
over `(u : Fin k → Fin S, j : Fin S, b : Fin (B - 1))`, and the deterministic epoch trace theorem
`runVocabRecurrent_vocabEpoch_committed_spec`. All declarations live in
`namespace Papers.arxiv_2502_10178` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_10178

/-! ### First-visit probe automaton over `Fin S` -/

/-- Three-state phase of the first-visit probe automaton for target `(u, j)`. -/
inductive VocabProbeState
  | waiting : VocabProbeState
  | saw1 : VocabProbeState
  | saw0 : VocabProbeState
  deriving DecidableEq

/-- Equivalence between `VocabProbeState` and `Fin 3`. -/
def vocabProbeStateEquiv : VocabProbeState ≃ Fin 3 where
  toFun | .waiting => 0 | .saw1 => 1 | .saw0 => 2
  invFun | 0 => .waiting | 1 => .saw1 | 2 => .saw0
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Single-token transition of the first-visit probe automaton for context `u` and target `j`. -/
def vocabProbeStep {S k : ℕ} (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) (sym : Fin S) :
    (Fin k → Fin S) × VocabProbeState :=
  let ph := match st.2 with
    | .waiting => if st.1 = u then (if sym = j then .saw1 else .saw0) else .waiting
    | .saw1 => .saw1
    | .saw0 => .saw0
  (vocabShiftContext st.1 sym, ph)

lemma vocabProbeStep_def {S k : ℕ} (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) (sym : Fin S) :
    vocabProbeStep u j st sym =
      (vocabShiftContext st.1 sym, match st.2 with
        | .waiting => if st.1 = u then (if sym = j then .saw1 else .saw0) else .waiting
        | .saw1 => .saw1 | .saw0 => .saw0) := by rfl

/-- Run the first-visit probe automaton along a length-`n` `Fin S`-block. -/
def runVocabProbe {S k : ℕ} (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) :
    (n : ℕ) → (Fin n → Fin S) → (Fin k → Fin S) × VocabProbeState
  | 0, _ => st
  | n + 1, z => runVocabProbe u j (vocabProbeStep u j st (z 0)) n (fun i : Fin n ↦ z i.succ)

@[simp] lemma runVocabProbe_zero {S k : ℕ} (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) (z : Fin 0 → Fin S) :
    runVocabProbe u j st 0 z = st := by rfl

@[simp] lemma runVocabProbe_succ {S k : ℕ} (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) (n : ℕ) (z : Fin (n + 1) → Fin S) :
    runVocabProbe u j st (n + 1) z =
      runVocabProbe u j (vocabProbeStep u j st (z 0)) n (fun i : Fin n ↦ z i.succ) := by rfl

lemma runVocabProbe_one {S k : ℕ} (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) (z : Fin 1 → Fin S) :
    runVocabProbe u j st 1 z = vocabProbeStep u j st (z 0) := by rfl

private lemma vocabShiftContextN_cons {S k n : ℕ} (ctx : Fin k → Fin S) (z : Fin (n + 1) → Fin S) :
    vocabShiftContextN ctx (n + 1) z =
      vocabShiftContextN (vocabShiftContext ctx (z 0)) n (fun i : Fin n ↦ z i.succ) := by
  induction n with
  | zero =>
    rw [vocabShiftContextN_zero]
    have h0 : (fun i : Fin 0 ↦ z i.castSucc) = (fun _ : Fin 0 ↦ z 0) := funext fun i ↦ i.elim0
    rw [vocabShiftContextN_succ, h0, vocabShiftContextN_zero]; rfl
  | succ n ih =>
    rw [vocabShiftContextN_succ, ih (fun i ↦ z i.castSucc), vocabShiftContextN_succ]; rfl

lemma runVocabProbe_fst {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) :
    ∀ (n : ℕ) (st : (Fin k → Fin S) × VocabProbeState) (z : Fin n → Fin S),
      (runVocabProbe u j st n z).1 = vocabShiftContextN st.1 n z
  | 0, _, _ => by rw [runVocabProbe_zero, vocabShiftContextN_zero]
  | n + 1, st, z => by
    rw [runVocabProbe_succ, runVocabProbe_fst u j n (vocabProbeStep u j st (z 0)) _,
      vocabProbeStep_def, vocabShiftContextN_cons]

lemma runVocabProbe_saw1 {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) :
    ∀ (n : ℕ) (ctx : Fin k → Fin S) (z : Fin n → Fin S),
      (runVocabProbe u j (ctx, .saw1) n z).2 = .saw1
  | 0, _, _ => by rfl
  | n + 1, ctx, z => by rw [runVocabProbe_succ, vocabProbeStep_def]; exact runVocabProbe_saw1 ..

lemma runVocabProbe_saw0 {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) :
    ∀ (n : ℕ) (ctx : Fin k → Fin S) (z : Fin n → Fin S),
      (runVocabProbe u j (ctx, .saw0) n z).2 = .saw0
  | 0, _, _ => by rfl
  | n + 1, ctx, z => by rw [runVocabProbe_succ, vocabProbeStep_def]; exact runVocabProbe_saw0 ..

private lemma vocabSnocSeq_tail {S n : ℕ} (z : Fin (n + 1) → Fin S) (sym : Fin S) :
    (fun i : Fin (n + 1) ↦ vocabSnocSeq z sym i.succ) =
      vocabSnocSeq (fun i : Fin n ↦ z i.succ) sym := by
  funext i; simp only [vocabSnocSeq_apply, Fin.val_succ]; split_ifs <;> (first | rfl | omega)

lemma runVocabProbe_snoc {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) :
    ∀ (n : ℕ) (st : (Fin k → Fin S) × VocabProbeState) (z : Fin n → Fin S) (sym : Fin S),
      runVocabProbe u j st (n + 1) (vocabSnocSeq z sym) =
        vocabProbeStep u j (runVocabProbe u j st n z) sym
  | 0, st, z, sym => by
    rw [runVocabProbe_succ, show vocabSnocSeq z sym 0 = sym by simp [vocabSnocSeq_apply],
      runVocabProbe_zero, runVocabProbe_zero]
  | n + 1, st, z, sym => by
    rw [runVocabProbe_succ, show vocabSnocSeq z sym 0 = z 0 by simp [vocabSnocSeq_apply],
      vocabSnocSeq_tail, runVocabProbe_snoc u j n (vocabProbeStep u j st (z 0)) _ sym,
      runVocabProbe_succ]

lemma runVocabProbe_cast {S k n m : ℕ} (hnm : n = m) (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) (w : Fin m → Fin S) :
    runVocabProbe u j st n (fun i ↦ w (Fin.cast hnm i)) = runVocabProbe u j st m w := by
  subst hnm; rfl

private lemma vocabAppendSeq_snoc_cast {S a b : ℕ} (y : Fin a → Fin S) (z : Fin (b + 1) → Fin S) :
    (fun i : Fin (a + b + 1) ↦ vocabAppendSeq y z (Fin.cast (Nat.add_assoc a b 1) i)) =
      vocabSnocSeq (vocabAppendSeq y (fun i : Fin b ↦ z i.castSucc)) (z (Fin.last b)) := by
  funext idx; simp only [vocabAppendSeq_apply, Fin.val_cast, vocabSnocSeq_apply]
  split_ifs <;> first | rfl | omega | (exact congrArg z (Fin.ext (by dsimp; omega)))

lemma runVocabProbe_add {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) :
    ∀ (a b : ℕ) (st : (Fin k → Fin S) × VocabProbeState) (y : Fin a → Fin S) (z : Fin b → Fin S),
      runVocabProbe u j st (a + b) (vocabAppendSeq y z) =
        runVocabProbe u j (runVocabProbe u j st a y) b z
  | a, 0, st, y, z => by
    have hz : vocabAppendSeq y z = fun i : Fin (a + 0) ↦ y (Fin.cast (Nat.add_zero a) i) := by
      funext i; simp only [vocabAppendSeq_apply]; split_ifs with hi
      · rfl
      · exact absurd i.2 hi
    rw [hz, runVocabProbe_cast (Nat.add_zero a) u j st y, runVocabProbe_zero]
  | a, b + 1, st, y, z => by
    have hsn := (vocabSnocSeq_castSucc_last z).symm
    rw [← runVocabProbe_cast (Nat.add_assoc a b 1) u j st (vocabAppendSeq y z),
      vocabAppendSeq_snoc_cast, runVocabProbe_snoc, runVocabProbe_add u j a b st y _]
    conv_rhs => rw [hsn, runVocabProbe_snoc]

lemma runVocabProbe_cast_add {S k : ℕ} (u : Fin k → Fin S) (j : Fin S)
    (st : (Fin k → Fin S) × VocabProbeState) {a b n : ℕ} (hab : a + b = n) (z : Fin n → Fin S) :
    runVocabProbe u j st n z =
      runVocabProbe u j (runVocabProbe u j st a (fun i ↦ z ⟨i.1, by omega⟩)) b
        (fun l ↦ z ⟨a + l.1, by omega⟩) := by
  subst hab
  have h := runVocabProbe_add u j a b st (fun i : Fin a ↦ z ⟨i.1, by omega⟩)
    (fun l : Fin b ↦ z ⟨a + l.1, by omega⟩)
  have happ : vocabAppendSeq (fun i : Fin a ↦ z ⟨i.1, by omega⟩)
      (fun l : Fin b ↦ z ⟨a + l.1, by omega⟩) = z := by
    funext i; rw [vocabAppendSeq_apply]; split_ifs
    · rfl
    · exact congrArg z (Fin.ext (by dsimp; omega))
  rwa [happ] at h

/-- Boolean indicator that a length-`wLen` probe block for `(u, j)` ends in `.saw1`. -/
def vocabProbePasses {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (wLen : ℕ)
    (ctx : Fin k → Fin S) (z : Fin wLen → Fin S) : Bool :=
  decide ((runVocabProbe u j (ctx, .waiting) wLen z).2 = .saw1)

lemma vocabProbePasses_def {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (wLen : ℕ)
    (ctx : Fin k → Fin S) (z : Fin wLen → Fin S) :
    vocabProbePasses u j wLen ctx z =
      decide ((runVocabProbe u j (ctx, .waiting) wLen z).2 = .saw1) := by rfl

/-- Extract the first `r` subblocks of length `L` from a block of length `(r + 1) * L`. -/
def vocabMulPrefix {S r L : ℕ} (z : Fin ((r + 1) * L) → Fin S) : Fin (r * L) → Fin S :=
  fun i ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩

/-- Extract the final subblock of length `L` from a block of length `(r + 1) * L`. -/
def vocabMulSuffix {S r L : ℕ} (z : Fin ((r + 1) * L) → Fin S) : Fin L → Fin S :=
  fun l ↦ z ⟨r * L + l.1, by rw [Nat.succ_mul]; omega⟩

@[simp] lemma vocabMulPrefix_apply {S r L : ℕ} (z : Fin ((r + 1) * L) → Fin S) (i : Fin (r * L)) :
    vocabMulPrefix z i = z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩ := by rfl

@[simp] lemma vocabMulSuffix_apply {S r L : ℕ} (z : Fin ((r + 1) * L) → Fin S) (l : Fin L) :
    vocabMulSuffix z l = z ⟨r * L + l.1, by rw [Nat.succ_mul]; omega⟩ := by rfl

lemma vocabMulPrefix_appendSeq {S r L : ℕ} (y : Fin (r * L) → Fin S) (z₂ : Fin L → Fin S) :
    vocabMulPrefix (fun i : Fin ((r + 1) * L) ↦
      vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) = y := by
  funext i; simp only [vocabMulPrefix_apply, vocabAppendSeq_apply, Fin.val_cast, i.2, ↓reduceDIte]

lemma vocabMulSuffix_appendSeq {S r L : ℕ} (y : Fin (r * L) → Fin S) (z₂ : Fin L → Fin S) :
    vocabMulSuffix (fun i : Fin ((r + 1) * L) ↦
      vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) = z₂ := by
  funext l; simp only [vocabMulSuffix_apply, vocabAppendSeq_apply, Fin.val_cast]; split_ifs
  · omega
  · exact congrArg z₂ (Fin.ext (by dsimp; omega))

/-- Boolean indicator that all `r` consecutive length-`wLen` probes for `(u, j)` pass. -/
def vocabTrialAllSaw1 {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (wLen : ℕ)
    (ctx : Fin k → Fin S) : (r : ℕ) → (Fin (r * wLen) → Fin S) → Bool
  | 0, _ => true
  | r + 1, z =>
    vocabTrialAllSaw1 u j wLen ctx r (vocabMulPrefix z) &&
      vocabProbePasses u j wLen (vocabShiftContextN ctx (r * wLen) (vocabMulPrefix z))
        (vocabMulSuffix z)

@[simp] lemma vocabTrialAllSaw1_zero {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (wLen : ℕ)
    (ctx : Fin k → Fin S) (z : Fin (0 * wLen) → Fin S) :
    vocabTrialAllSaw1 u j wLen ctx 0 z = true := by rfl

lemma vocabTrialAllSaw1_succ {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (wLen : ℕ)
    (ctx : Fin k → Fin S) (r : ℕ) (z : Fin ((r + 1) * wLen) → Fin S) :
    vocabTrialAllSaw1 u j wLen ctx (r + 1) z =
      (vocabTrialAllSaw1 u j wLen ctx r (vocabMulPrefix z) &&
        vocabProbePasses u j wLen (vocabShiftContextN ctx (r * wLen) (vocabMulPrefix z))
          (vocabMulSuffix z)) := by rfl

lemma vocabTrialAllSaw1_cast {S k wLen a b : ℕ} (hab : a = b) (u ctx : Fin k → Fin S)
    (j : Fin S) (z : Fin (a * wLen) → Fin S) :
    vocabTrialAllSaw1 u j wLen ctx a z =
      vocabTrialAllSaw1 u j wLen ctx b
        (fun i ↦ z (Fin.cast (congrArg (· * wLen) hab.symm) i)) := by subst hab; rfl

lemma vocabTrialAllSaw1_appendSeq {S k r wLen : ℕ} (u ctx : Fin k → Fin S) (j : Fin S)
    (y : Fin (r * wLen) → Fin S) (z₂ : Fin wLen → Fin S) :
    vocabTrialAllSaw1 u j wLen ctx (r + 1)
        (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r wLen) i)) =
      (vocabTrialAllSaw1 u j wLen ctx r y &&
        vocabProbePasses u j wLen (vocabShiftContextN ctx (r * wLen) y) z₂) := by
  rw [vocabTrialAllSaw1_succ, vocabMulPrefix_appendSeq, vocabMulSuffix_appendSeq]

/-- Indicator that at least one of `N` consecutive `m`-block trials passes `vocabTrialAllSaw1`. -/
def anyVocabTrialPasses {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (m wLen : ℕ)
    (ctx : Fin k → Fin S) : (N : ℕ) → (Fin (N * (m * wLen)) → Fin S) → Bool
  | 0, _ => false
  | N + 1, z =>
    anyVocabTrialPasses u j m wLen ctx N (vocabMulPrefix z) ||
      vocabTrialAllSaw1 u j wLen
        (vocabShiftContextN ctx (N * (m * wLen)) (vocabMulPrefix z)) m (vocabMulSuffix z)

@[simp] lemma anyVocabTrialPasses_zero {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (m wLen : ℕ)
    (ctx : Fin k → Fin S) (z : Fin (0 * (m * wLen)) → Fin S) :
    anyVocabTrialPasses u j m wLen ctx 0 z = false := by rfl

lemma anyVocabTrialPasses_succ {S k : ℕ} (u : Fin k → Fin S) (j : Fin S) (m wLen : ℕ)
    (ctx : Fin k → Fin S) (N : ℕ) (z : Fin ((N + 1) * (m * wLen)) → Fin S) :
    anyVocabTrialPasses u j m wLen ctx (N + 1) z =
      (anyVocabTrialPasses u j m wLen ctx N (vocabMulPrefix z) ||
        vocabTrialAllSaw1 u j wLen
          (vocabShiftContextN ctx (N * (m * wLen)) (vocabMulPrefix z)) m (vocabMulSuffix z)) := by
  rfl

lemma anyVocabTrialPasses_appendSeq {S k N m wLen : ℕ} (u ctx : Fin k → Fin S) (j : Fin S)
    (y : Fin (N * (m * wLen)) → Fin S) (z₂ : Fin (m * wLen) → Fin S) :
    anyVocabTrialPasses u j m wLen ctx (N + 1)
        (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul N (m * wLen)) i)) =
      (anyVocabTrialPasses u j m wLen ctx N y ||
        vocabTrialAllSaw1 u j wLen (vocabShiftContextN ctx (N * (m * wLen)) y) m z₂) := by
  rw [anyVocabTrialPasses_succ, vocabMulPrefix_appendSeq, vocabMulSuffix_appendSeq]

/-! ### Finite-state epoch estimator machine, schedule, and linear slot indexing -/

/-- State of the finite-state time-varying recurrent witness over `Fin S` on `B` bins. -/
structure VocabRecurrentEstState (S k B : ℕ) where
  /-- Trailing `k`-token context window. -/ lastCtx : Fin k → Fin S
  /-- Committed bin estimates. -/ committed : (Fin k → Fin S) → Fin S → Fin B
  /-- Working bin estimates. -/ working : (Fin k → Fin S) → Fin S → Fin B
  /-- Current first-visit probe phase. -/ phase : VocabProbeState
  /-- Running streak indicator for the active trial. -/ streakOk : Bool
  deriving DecidableEq

/-- Equivalence decomposing `VocabRecurrentEstState S k B` into finite product components. -/
def vocabRecurrentEstStateEquiv (S k B : ℕ) :
    VocabRecurrentEstState S k B ≃
      (Fin k → Fin S) × ((Fin k → Fin S) → Fin S → Fin B) ×
        ((Fin k → Fin S) → Fin S → Fin B) × VocabProbeState × Bool where
  toFun s := (s.lastCtx, s.committed, s.working, s.phase, s.streakOk)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Initial recurrent witness state over `Fin S` with zero context, zero bins, and waiting probe. -/
def vocabWitnessS₀ (S k B : ℕ) (hS : 0 < S) (hB : 0 < B) : VocabRecurrentEstState S k B :=
  ⟨fun _ ↦ ⟨0, hS⟩, fun _ _ ↦ ⟨0, hB⟩, fun _ _ ↦ ⟨0, hB⟩, .waiting, true⟩

@[simp] lemma vocabWitnessS₀_lastCtx (S k B : ℕ) (hS : 0 < S) (hB : 0 < B) :
    (vocabWitnessS₀ S k B hS hB).lastCtx = fun _ ↦ ⟨0, hS⟩ := by rfl

/-- Number of length-`(k + 1)` probe windows per trial block in epoch `m`. -/
def vocabWitnessM (k B m : ℕ) : ℕ := 4 * B * (m + 10) ^ (k + 1)
lemma vocabWitnessM_def (k B m : ℕ) : vocabWitnessM k B m = 4 * B * (m + 10) ^ (k + 1) := by rfl
/-- Token length of one probe block in epoch `m`. -/
abbrev vocabWitnessW (k B m : ℕ) : ℕ := vocabWitnessM k B m * (k + 1)
/-- Number of streak trials allocated to bin threshold `j` in epoch `m`. -/
def vocabWitnessN (B m j : ℕ) : ℕ := m * (((2 * B) ^ m) / ((2 * j + 1) ^ m) + 1)
lemma vocabWitnessN_def (B m j : ℕ) :
    vocabWitnessN B m j = m * (((2 * B) ^ m) / ((2 * j + 1) ^ m) + 1) := by rfl
/-- Maximum trial count per threshold slot in epoch `m`. -/
def vocabWitnessNMax (B m : ℕ) : ℕ := vocabWitnessN B m 1
lemma vocabWitnessNMax_def (B m : ℕ) : vocabWitnessNMax B m = vocabWitnessN B m 1 := by rfl
/-- Token length of a single streak trial of `m` probe blocks in epoch `m`. -/
abbrev vocabWitnessTrialLen (k B m : ℕ) : ℕ := m * vocabWitnessW k B m
/-- Token length of one threshold slot in epoch `m`. -/
def vocabWitnessSlotLen (k B m : ℕ) : ℕ := vocabWitnessNMax B m * vocabWitnessTrialLen k B m
lemma vocabWitnessSlotLen_def (k B m : ℕ) :
    vocabWitnessSlotLen k B m = vocabWitnessNMax B m * vocabWitnessTrialLen k B m := by rfl
/-- Token length of epoch `m` across all `S ^ k * S * (B - 1)` linear slots. -/
def vocabWitnessEpochLen (S k B : ℕ) : ℕ → ℕ
  | 0 => k
  | m => (S ^ k * S * (B - 1)) * vocabWitnessSlotLen k B m
@[simp] lemma vocabWitnessEpochLen_zero (S k B : ℕ) : vocabWitnessEpochLen S k B 0 = k := by rfl
lemma vocabWitnessEpochLen_eq {S k B m : ℕ} (hm : 1 ≤ m) :
    vocabWitnessEpochLen S k B m = (S ^ k * S * (B - 1)) * vocabWitnessSlotLen k B m := by
  cases m with
  | zero => omega
  | succ _ => rfl
/-- Starting time step of epoch `m`. -/
def vocabEpochStart (S k B : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => vocabEpochStart S k B m + vocabWitnessEpochLen S k B m
@[simp] lemma vocabEpochStart_zero (S k B : ℕ) : vocabEpochStart S k B 0 = 0 := by rfl
lemma vocabEpochStart_succ (S k B m : ℕ) :
    vocabEpochStart S k B (m + 1) = vocabEpochStart S k B m + vocabWitnessEpochLen S k B m := by rfl
@[simp] lemma vocabEpochStart_one (S k B : ℕ) : vocabEpochStart S k B 1 = k := by
  simp [vocabEpochStart, vocabWitnessEpochLen]
private def vocabEpochIndexUp (S k B t : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m =>
    if t < vocabEpochStart S k B (m + 1) then m else vocabEpochIndexUp S k B t fuel (m + 1)
/-- Index of the epoch containing time step `t`. -/
def vocabEpochIndex (S k B t : ℕ) : ℕ := vocabEpochIndexUp S k B t (t + 1) 0

lemma vocabWitnessW_ge_two {k B : ℕ} (m : ℕ) (hk : 1 ≤ k) (hB : 3 ≤ B) :
    2 ≤ vocabWitnessW k B m := by
  have h1 : 1 ≤ vocabWitnessM k B m := by
    rw [vocabWitnessM_def]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  dsimp [vocabWitnessW]; nlinarith

lemma vocabWitnessN_pos {B m j : ℕ} (hm : 1 ≤ m) : 1 ≤ vocabWitnessN B m j := by
  rw [vocabWitnessN_def]; exact Nat.mul_pos hm (Nat.succ_pos _)

lemma vocabWitnessN_le_max (B m j : ℕ) : vocabWitnessN B m (j + 1) ≤ vocabWitnessNMax B m := by
  rw [vocabWitnessNMax_def, vocabWitnessN_def, vocabWitnessN_def]
  exact Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.div_le_div_left
    (Nat.pow_le_pow_left (by omega : 2 * 1 + 1 ≤ 2 * (j + 1) + 1) m) (by positivity)))

lemma vocabWitnessSlotLen_pos {k B m : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m) :
    0 < vocabWitnessSlotLen k B m := by
  have hW := vocabWitnessW_ge_two m hk hB
  rw [vocabWitnessSlotLen_def]; exact Nat.mul_pos (vocabWitnessN_pos hm) (Nat.mul_pos hm (by omega))

lemma vocabWitnessEpochLen_pos {S k B : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B) :
    ∀ m, 1 ≤ vocabWitnessEpochLen S k B m
  | 0 => hk
  | m + 1 => by
    rw [vocabWitnessEpochLen_eq (by omega)]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hS) hS) (by omega))
      (vocabWitnessSlotLen_pos hk hB (by omega : 1 ≤ m + 1))

lemma vocabEpochStart_strictMono {S k B : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B) :
    StrictMono (vocabEpochStart S k B) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have := vocabWitnessEpochLen_pos hS hk hB m; rw [vocabEpochStart_succ]; omega

private lemma self_le_vocabEpochStart {S k B : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B) :
    ∀ m, m ≤ vocabEpochStart S k B m
  | 0 => le_rfl
  | m + 1 => by
    have := self_le_vocabEpochStart hS hk hB m; have := vocabWitnessEpochLen_pos hS hk hB m
    rw [vocabEpochStart_succ]; omega

private lemma vocabEpochIndexUp_spec {S k B : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B) :
    ∀ (fuel m t : ℕ), vocabEpochStart S k B m ≤ t → t < vocabEpochStart S k B (m + fuel + 1) →
      vocabEpochStart S k B (vocabEpochIndexUp S k B t fuel m) ≤ t ∧
        t < vocabEpochStart S k B (vocabEpochIndexUp S k B t fuel m + 1)
  | 0, m, t, hlo, hhi => ⟨hlo, hhi⟩
  | fuel + 1, m, t, hlo, hhi => by
    dsimp [vocabEpochIndexUp]; split_ifs with hlt
    · exact ⟨hlo, hlt⟩
    · exact vocabEpochIndexUp_spec hS hk hB fuel (m + 1) t (not_lt.mp hlt)
        (by rwa [show (m + 1) + fuel + 1 = m + (fuel + 1) + 1 by omega])

lemma vocabEpochIndex_spec {S k B : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B) (t : ℕ) :
    vocabEpochStart S k B (vocabEpochIndex S k B t) ≤ t ∧
      t < vocabEpochStart S k B (vocabEpochIndex S k B t + 1) :=
  vocabEpochIndexUp_spec hS hk hB (t + 1) 0 t (Nat.zero_le t)
    (lt_of_lt_of_le (by omega) (self_le_vocabEpochStart hS hk hB (0 + (t + 1) + 1)))

lemma vocabEpochIndex_eq_of_mem {S k B : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B) {t m : ℕ}
    (hlo : vocabEpochStart S k B m ≤ t) (hhi : t < vocabEpochStart S k B (m + 1)) :
    vocabEpochIndex S k B t = m := by
  have hsm := vocabEpochStart_strictMono hS hk hB
  have ⟨h1, h2⟩ := vocabEpochIndex_spec hS hk hB t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt <;>
    have := hsm.monotone (Nat.succ_le_of_lt hlt) <;> rw [Nat.succ_eq_add_one] at this <;> omega

/-- Canonical equivalence indexing `(Fin k → Fin S) × Fin S` into `Fin (S ^ k * S)`. -/
noncomputable def pairEquiv (S k : ℕ) : ((Fin k → Fin S) × Fin S) ≃ Fin (S ^ k * S) :=
  (Fintype.equivFin ((Fin k → Fin S) × Fin S)).trans
    (finCongr (by simp [Fintype.card_prod, Fintype.card_fin]))
/-- The `c`-th `(context, target)` pair under `pairEquiv`. -/
noncomputable def pairByIdx (S k c : ℕ) (hc : c < S ^ k * S) : (Fin k → Fin S) × Fin S :=
  (pairEquiv S k).symm ⟨c, hc⟩
/-- Canonical index in `Fin (S ^ k * S)` of a `(context, target)` pair. -/
noncomputable def idxOfPair {S k : ℕ} (p : (Fin k → Fin S) × Fin S) : Fin (S ^ k * S) :=
  pairEquiv S k p
lemma pairByIdx_ne {S k c₁ c₂ : ℕ} (h1 : c₁ < S ^ k * S) (h2 : c₂ < S ^ k * S) (hne : c₁ ≠ c₂) :
    pairByIdx S k c₁ h1 ≠ pairByIdx S k c₂ h2 := fun heq ↦ by
  have h := congrArg (pairEquiv S k) heq
  simp only [pairByIdx, Equiv.apply_symm_apply, Fin.mk.injEq] at h; exact hne h
@[simp] lemma pairByIdx_idxOfPair {S k : ℕ} (p : (Fin k → Fin S) × Fin S) :
    pairByIdx S k (idxOfPair p).1 (idxOfPair p).2 = p := (pairEquiv S k).left_inv p
@[simp] lemma idxOfPair_pairByIdx {S k c : ℕ} (hc : c < S ^ k * S) :
    (idxOfPair (pairByIdx S k c hc)).1 = c :=
  congrArg Fin.val ((pairEquiv S k).right_inv ⟨c, hc⟩)
/-- Linear slot index of `(u, j, b)` within an epoch over `B` bins. -/
noncomputable def vocabSlotIdx (S k B : ℕ) (u : Fin k → Fin S) (j : Fin S) (b : ℕ) : ℕ :=
  (idxOfPair (u, j)).1 * (B - 1) + b
lemma vocabSlotIdx_def (S k B : ℕ) (u : Fin k → Fin S) (j : Fin S) (b : ℕ) :
    vocabSlotIdx S k B u j b = (idxOfPair (u, j)).1 * (B - 1) + b := by rfl
/-- Token offset of slot `(u, j, b)` from the start of epoch `m`. -/
noncomputable def vocabSlotOffset (S k B m : ℕ) (u : Fin k → Fin S) (j : Fin S) (b : ℕ) : ℕ :=
  vocabSlotIdx S k B u j b * vocabWitnessSlotLen k B m
lemma vocabSlotOffset_def (S k B m : ℕ) (u : Fin k → Fin S) (j : Fin S) (b : ℕ) :
    vocabSlotOffset S k B m u j b = vocabSlotIdx S k B u j b * vocabWitnessSlotLen k B m := by rfl

lemma vocabSlotInEpoch_le {S k B m : ℕ} (hm : 1 ≤ m) (u : Fin k → Fin S) (j : Fin S)
    (b : Fin (B - 1)) :
    vocabSlotOffset S k B m u j b.1 +
        vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m ≤
      vocabWitnessEpochLen S k B m := by
  have h1 : vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m ≤
      vocabWitnessSlotLen k B m := by
    rw [vocabWitnessSlotLen_def]; exact Nat.mul_le_mul_right _ (vocabWitnessN_le_max B m b.1)
  have hidx_le : vocabSlotIdx S k B u j b.1 + 1 ≤ S ^ k * S * (B - 1) := by
    rw [vocabSlotIdx_def]
    have hmul : ((idxOfPair (u, j)).1 + 1) * (B - 1) ≤ S ^ k * S * (B - 1) :=
      Nat.mul_le_mul_right _ (idxOfPair (u, j)).2
    have hb : b.1 + 1 ≤ B - 1 := b.2; rw [Nat.succ_mul] at hmul; omega
  have hmul2 : (vocabSlotIdx S k B u j b.1 + 1) * vocabWitnessSlotLen k B m ≤
      vocabWitnessEpochLen S k B m := by
    rw [vocabWitnessEpochLen_eq hm]; exact Nat.mul_le_mul_right _ hidx_le
  rw [vocabSlotOffset_def]; rw [Nat.succ_mul] at hmul2; omega

/-- Single-step transition inside epoch `m` at offset `r` over `Fin S`. -/
noncomputable def vocabEpochStep (S k B m r : ℕ) (hS : 0 < S) (hB : 0 < B)
    (s : VocabRecurrentEstState S k B) (sym : Fin S) : VocabRecurrentEstState S k B :=
  let W := vocabWitnessW k B m; let trialLen := vocabWitnessTrialLen k B m
  let slotLen := vocabWitnessSlotLen k B m
  let slotIdx := r / slotLen; let remSlot := r % slotLen
  let trialIdx := remSlot / trialLen; let inTrial := remSlot % trialLen
  let inBlock := inTrial % W; let pIdx := slotIdx / (B - 1); let binOff := slotIdx % (B - 1)
  let p : (Fin k → Fin S) × Fin S :=
    if hp : pIdx < S ^ k * S then pairByIdx S k pIdx hp else (fun _ ↦ ⟨0, hS⟩, ⟨0, hS⟩)
  let startPhase := if inBlock = 0 then .waiting else s.phase
  let outPhase := (vocabProbeStep p.1 p.2 (s.lastCtx, startPhase) sym).2
  let baseStreak := if inTrial = 0 then true else s.streakOk
  let outStreak :=
    if inBlock + 1 = W then baseStreak && decide (outPhase = .saw1) else baseStreak
  let baseWorking := if r = 0 then (fun _ _ ↦ ⟨0, hB⟩) else s.working
  let outWorking :=
    if inTrial + 1 = trialLen ∧ trialIdx < vocabWitnessN B m (binOff + 1) ∧ outStreak then
      fun v i ↦ if (v, i) = p then ⟨min (binOff + 1) (B - 1), by omega⟩ else baseWorking v i
    else baseWorking
  { lastCtx := vocabShiftContext s.lastCtx sym
    committed := if r + 1 = vocabWitnessEpochLen S k B m then outWorking else s.committed
    working := outWorking, phase := outPhase, streakOk := outStreak }

lemma vocabEpochStep_def (S k B m r : ℕ) (hS : 0 < S) (hB : 0 < B)
    (s : VocabRecurrentEstState S k B) (sym : Fin S) :
    vocabEpochStep S k B m r hS hB s sym =
      (let W := vocabWitnessW k B m; let trialLen := vocabWitnessTrialLen k B m
      let slotLen := vocabWitnessSlotLen k B m
      let slotIdx := r / slotLen; let remSlot := r % slotLen
      let trialIdx := remSlot / trialLen; let inTrial := remSlot % trialLen
      let inBlock := inTrial % W; let pIdx := slotIdx / (B - 1); let binOff := slotIdx % (B - 1)
      let p : (Fin k → Fin S) × Fin S :=
        if hp : pIdx < S ^ k * S then pairByIdx S k pIdx hp else (fun _ ↦ ⟨0, hS⟩, ⟨0, hS⟩)
      let startPhase := if inBlock = 0 then .waiting else s.phase
      let outPhase := (vocabProbeStep p.1 p.2 (s.lastCtx, startPhase) sym).2
      let baseStreak := if inTrial = 0 then true else s.streakOk
      let outStreak :=
        if inBlock + 1 = W then baseStreak && decide (outPhase = .saw1) else baseStreak
      let baseWorking := if r = 0 then (fun _ _ ↦ ⟨0, hB⟩) else s.working
      let outWorking :=
        if inTrial + 1 = trialLen ∧ trialIdx < vocabWitnessN B m (binOff + 1) ∧ outStreak then
          fun v i ↦ if (v, i) = p then ⟨min (binOff + 1) (B - 1), by omega⟩ else baseWorking v i
        else baseWorking
      { lastCtx := vocabShiftContext s.lastCtx sym
        committed := if r + 1 = vocabWitnessEpochLen S k B m then outWorking else s.committed
        working := outWorking, phase := outPhase, streakOk := outStreak }) := by rfl

/-- Time-varying transition function `vocabWitnessH` of the finite-state estimator over `Fin S`. -/
noncomputable def vocabWitnessH (S k B : ℕ) (hS : 0 < S) (hB : 0 < B) (t : ℕ)
    (s : VocabRecurrentEstState S k B) (sym : Fin S) : VocabRecurrentEstState S k B :=
  let m := vocabEpochIndex S k B t
  if m = 0 then { s with lastCtx := vocabShiftContext s.lastCtx sym }
  else vocabEpochStep S k B m (t - vocabEpochStart S k B m) hS hB s sym

lemma vocabWitnessH_def (S k B : ℕ) (hS : 0 < S) (hB : 0 < B) (t : ℕ)
    (s : VocabRecurrentEstState S k B) (sym : Fin S) :
    vocabWitnessH S k B hS hB t s sym =
      (let m := vocabEpochIndex S k B t
      if m = 0 then { s with lastCtx := vocabShiftContext s.lastCtx sym }
      else vocabEpochStep S k B m (t - vocabEpochStart S k B m) hS hB s sym) := by rfl

/-- Simplex-normalized prediction readout `vocabWitnessG` over `Fin S`. -/
noncomputable def vocabWitnessG (S k B : ℕ) (_hS : 0 < S) (_t : ℕ)
    (s : VocabRecurrentEstState S k B) (j : Fin S) : ℝ :=
  let q : Fin S → ℝ := fun i ↦ ((s.committed s.lastCtx i : ℕ) + 1 : ℝ) / (B : ℝ)
  q j / ∑ i : Fin S, q i

lemma vocabWitnessG_def (S k B : ℕ) (hS : 0 < S) (t : ℕ)
    (s : VocabRecurrentEstState S k B) (j : Fin S) :
    vocabWitnessG S k B hS t s j =
      (let q : Fin S → ℝ := fun i ↦ ((s.committed s.lastCtx i : ℕ) + 1 : ℝ) / (B : ℝ)
      q j / ∑ i : Fin S, q i) := by rfl

private lemma vocabWitnessG_denom_pos {S k B : ℕ} (hS : 0 < S) (s : VocabRecurrentEstState S k B) :
    0 < ∑ i : Fin S, (((s.committed s.lastCtx i : ℕ) + 1 : ℝ) / (B : ℝ)) := by
  have hB : 0 < B := Nat.zero_lt_of_lt (s.committed s.lastCtx ⟨0, hS⟩).2
  exact Finset.sum_pos (fun i _ ↦ div_pos (by positivity) (Nat.cast_pos.mpr hB))
    ⟨⟨0, hS⟩, Finset.mem_univ _⟩

lemma vocabWitnessG_nonneg (S k B : ℕ) (hS : 0 < S) (t : ℕ)
    (s : VocabRecurrentEstState S k B) (j : Fin S) :
    0 ≤ vocabWitnessG S k B hS t s j := by
  rw [vocabWitnessG_def]; exact div_nonneg (by positivity) (vocabWitnessG_denom_pos hS s).le

lemma vocabWitnessG_sum (S k B : ℕ) (hS : 0 < S) (t : ℕ) (s : VocabRecurrentEstState S k B) :
    ∑ j : Fin S, vocabWitnessG S k B hS t s j = 1 := by
  simp_rw [vocabWitnessG_def]; rw [← Finset.sum_div]
  exact div_self (vocabWitnessG_denom_pos hS s).ne'

lemma vocabWitnessG_sub_le {S k B : ℕ} (hS : 0 < S) (t : ℕ)
    (s : VocabRecurrentEstState S k B) (p : Fin S → ℝ)
    (hdiff : ∀ i : Fin S,
      |(((s.committed s.lastCtx i : ℕ) + 1 : ℝ) / (B : ℝ)) - p i| ≤ 1 / (B : ℝ))
    (hpsum : ∑ i : Fin S, p i = 1) (j : Fin S) :
    |vocabWitnessG S k B hS t s j - p j| ≤ ((S : ℝ) + 1) / (B : ℝ) := by
  let q : Fin S → ℝ := fun i ↦ ((s.committed s.lastCtx i : ℕ) + 1 : ℝ) / (B : ℝ)
  set Q : ℝ := ∑ i : Fin S, q i
  have hQ_pos : 0 < Q := vocabWitnessG_denom_pos hS s
  have hq_nn : ∀ i : Fin S, 0 ≤ q i := fun i ↦ by dsimp [q]; positivity
  have hratio_abs : |q j / Q| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (hq_nn j) hQ_pos.le)]
    exact (div_le_one hQ_pos).mpr (Finset.single_le_sum (fun i _ ↦ hq_nn i) (Finset.mem_univ j))
  have hQ_sub : |Q - 1| ≤ (S : ℝ) / (B : ℝ) := calc
    |Q - 1| = |∑ i : Fin S, (q i - p i)| := by rw [← hpsum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin S, |q i - p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin S, 1 / (B : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiff i
    _ = (S : ℝ) / (B : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [vocabWitnessG_def]; change |q j / Q - p j| ≤ _
  rw [show q j / Q - p j = (q j / Q) * (1 - Q) + (q j - p j) by field_simp [hQ_pos.ne']; ring]
  calc |(q j / Q) * (1 - Q) + (q j - p j)|
      ≤ |(q j / Q) * (1 - Q)| + |q j - p j| := abs_add_le _ _
    _ = |q j / Q| * |Q - 1| + |q j - p j| := by rw [abs_mul, abs_sub_comm 1 Q]
    _ ≤ 1 * ((S : ℝ) / (B : ℝ)) + 1 / (B : ℝ) :=
        add_le_add (mul_le_mul hratio_abs hQ_sub (abs_nonneg _) zero_le_one) (hdiff j)
    _ = ((S : ℝ) + 1) / (B : ℝ) := by ring

/-! ### Deterministic trace of `vocabWitnessH` across epochs -/

private lemma runVocabRecurrent_vocabWitnessH_lastCtx {S k B : ℕ} (hS : 0 < S) (hB : 0 < B) :
    ∀ (t : ℕ) (x : Fin t → Fin S),
      (runVocabRecurrent (vocabWitnessH S k B hS hB) (vocabWitnessS₀ S k B hS hB) t x).lastCtx =
        vocabShiftContextN (vocabWitnessS₀ S k B hS hB).lastCtx t x
  | 0, x => by rw [runVocabRecurrent_zero, vocabShiftContextN_zero]
  | t + 1, x => by
    have ih := runVocabRecurrent_vocabWitnessH_lastCtx (S := S) (k := k) hS hB t
      (fun i ↦ x i.castSucc)
    have hstep : ∀ (s : VocabRecurrentEstState S k B) (sym : Fin S),
        (vocabWitnessH S k B hS hB t s sym).lastCtx = vocabShiftContext s.lastCtx sym := by
      intro s sym; rw [vocabWitnessH_def]; dsimp only; split_ifs
      · rfl
      · rw [vocabEpochStep_def]
    rw [runVocabRecurrent_succ, hstep, ih]
    conv_rhs => rw [← vocabSnocSeq_castSucc_last x, vocabShiftContextN_snoc]

/-- After at least `k` steps, `lastCtx` of `vocabWitnessH` equals `vocabLastContext`. -/
lemma runVocabRecurrent_vocabWitnessH_lastCtx_ge {S k B t : ℕ} (hS : 0 < S) (hk : k ≤ t)
    (hB : 0 < B) (x : Fin t → Fin S) :
    (runVocabRecurrent (vocabWitnessH S k B hS hB) (vocabWitnessS₀ S k B hS hB) t x).lastCtx =
      vocabLastContext S k t hk x := by
  rw [runVocabRecurrent_vocabWitnessH_lastCtx, vocabShiftContextN_ge hk]

private lemma runVocabRecurrentFrom_vocabWitnessH_committed_frozen {S k B m : ℕ} (hS : 0 < S)
    (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (s : VocabRecurrentEstState S k B) :
    ∀ (n t₀ : ℕ) (z : Fin n → Fin S),
      vocabEpochStart S k B m ≤ t₀ → t₀ + n < vocabEpochStart S k B (m + 1) →
        (runVocabRecurrentFrom (vocabWitnessH S k B hS hB0) s t₀ n z).committed = s.committed
  | 0, _, _, _, _ => by rw [runVocabRecurrentFrom_zero]
  | n + 1, t₀, z, hlo, hhi => by
    have ih := runVocabRecurrentFrom_vocabWitnessH_committed_frozen hS hk hB hm hB0 s n t₀
      (fun i ↦ z i.castSucc) hlo (by omega)
    rw [runVocabRecurrentFrom_succ]
    have hep := vocabEpochIndex_eq_of_mem hS hk hB (by omega : vocabEpochStart S k B m ≤ t₀ + n)
      (by omega : t₀ + n < vocabEpochStart S k B (m + 1))
    have hlast : t₀ + n - vocabEpochStart S k B m + 1 ≠ vocabWitnessEpochLen S k B m := by
      have := vocabEpochStart_succ S k B m; omega
    rw [vocabWitnessH_def]; simp only [hep, show m ≠ 0 by omega, ↓reduceIte, vocabEpochStep_def,
      hlast]
    exact ih

private lemma runVocabRecurrent_cast_vocabWitnessH {S k B : ℕ} (hS : 0 < S) (hB0 : 0 < B)
    {a b : ℕ} (hab : a = b) (x : Fin a → Fin S) :
    runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0) a x =
      runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0) b
        (fun i ↦ x (Fin.cast hab.symm i)) := by subst hab; rfl

/-- Within epoch `m ≥ 1`, `committed` stays frozen at its value at `vocabEpochStart S k B m`. -/
lemma runVocabRecurrent_vocabWitnessH_committed_of_epoch {S k B m t : ℕ} (hS : 0 < S)
    (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B)
    (hlo : vocabEpochStart S k B m ≤ t) (hhi : t < vocabEpochStart S k B (m + 1))
    (x : Fin t → Fin S) :
    (runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0) t x).committed =
      (runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0)
        (vocabEpochStart S k B m)
        (fun i : Fin (vocabEpochStart S k B m) ↦ x ⟨i.1, by omega⟩)).committed := by
  rw [runVocabRecurrent_cast_vocabWitnessH hS hB0 (Nat.add_sub_of_le hlo).symm x,
    runVocabRecurrent_add,
    runVocabRecurrentFrom_vocabWitnessH_committed_frozen hS hk hB hm hB0 _ _ _ _ le_rfl (by omega)]
  rfl

private noncomputable def runVocabEpochStep (S k B m : ℕ) (hS : 0 < S) (hB : 0 < B) (r₀ : ℕ)
    (s : VocabRecurrentEstState S k B) :
    (n : ℕ) → (Fin n → Fin S) → VocabRecurrentEstState S k B
  | 0, _ => s
  | n + 1, z =>
    vocabEpochStep S k B m (r₀ + n) hS hB
      (runVocabEpochStep S k B m hS hB r₀ s n (fun i ↦ z i.castSucc)) (z (Fin.last n))

private lemma runVocabEpochStep_zero {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B) (r₀ : ℕ)
    (s : VocabRecurrentEstState S k B) (z : Fin 0 → Fin S) :
    runVocabEpochStep S k B m hS hB r₀ s 0 z = s := rfl

private lemma runVocabEpochStep_succ {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B) (r₀ : ℕ)
    (s : VocabRecurrentEstState S k B) (n : ℕ) (z : Fin (n + 1) → Fin S) :
    runVocabEpochStep S k B m hS hB r₀ s (n + 1) z =
      vocabEpochStep S k B m (r₀ + n) hS hB
        (runVocabEpochStep S k B m hS hB r₀ s n (fun i ↦ z i.castSucc)) (z (Fin.last n)) := rfl

private lemma runVocabEpochStep_cast {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B) (r₀ : ℕ)
    (s : VocabRecurrentEstState S k B) {a b : ℕ} (hab : a = b) (z : Fin a → Fin S) :
    runVocabEpochStep S k B m hS hB r₀ s a z =
      runVocabEpochStep S k B m hS hB r₀ s b (fun i ↦ z (Fin.cast hab.symm i)) := by subst hab; rfl

private lemma runVocabEpochStep_zero_mul {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B)
    (r₀ L : ℕ) (s : VocabRecurrentEstState S k B) (z : Fin (0 * L) → Fin S) :
    runVocabEpochStep S k B m hS hB r₀ s (0 * L) z = s := by
  rw [runVocabEpochStep_cast hS hB r₀ s (zero_mul L) z, runVocabEpochStep_zero]

private lemma runVocabEpochStep_add {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B) (r₀ : ℕ)
    (s : VocabRecurrentEstState S k B) :
    ∀ (a b : ℕ) (y : Fin a → Fin S) (z : Fin b → Fin S),
      runVocabEpochStep S k B m hS hB r₀ s (a + b) (vocabAppendSeq y z) =
        runVocabEpochStep S k B m hS hB (r₀ + a) (runVocabEpochStep S k B m hS hB r₀ s a y) b z
  | a, 0, y, z => by
    rw [runVocabEpochStep_cast hS hB r₀ s (Nat.add_zero a) (vocabAppendSeq y z)]
    have hy : (fun i : Fin a ↦ vocabAppendSeq y z (Fin.cast (Nat.add_zero a).symm i)) = y := by
      funext i; simp [vocabAppendSeq_apply]
    rw [hy, runVocabEpochStep_zero]
  | a, b + 1, y, z => by
    rw [runVocabEpochStep_cast hS hB r₀ s (Nat.add_assoc a b 1).symm, runVocabEpochStep_succ,
      runVocabEpochStep_succ, Nat.add_assoc r₀ a b]
    have hpre : (fun i : Fin (a + b) ↦
        vocabAppendSeq y z (Fin.cast (Nat.add_assoc a b 1) i.castSucc)) =
        vocabAppendSeq y (fun i : Fin b ↦ z i.castSucc) := by
      funext i; simp only [vocabAppendSeq_apply, Fin.val_cast, Fin.val_castSucc]
      split_ifs <;> rfl
    have hlast : vocabAppendSeq y z (Fin.cast (Nat.add_assoc a b 1) (Fin.last (a + b))) =
        z (Fin.last b) := by
      simp only [vocabAppendSeq_apply, Fin.val_cast, Fin.val_last]; split_ifs
      · omega
      · exact congrArg z (Fin.ext (by dsimp; omega))
    rw [hpre, hlast, runVocabEpochStep_add hS hB r₀ s a b y (fun i ↦ z i.castSucc)]

private lemma runVocabEpochStep_cast_add {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B) {r₀ a b n : ℕ}
    (hab : a + b = n) (s : VocabRecurrentEstState S k B) (z : Fin n → Fin S) :
    runVocabEpochStep S k B m hS hB r₀ s n z =
      runVocabEpochStep S k B m hS hB (r₀ + a)
        (runVocabEpochStep S k B m hS hB r₀ s a (fun i ↦ z ⟨i.1, by omega⟩))
        b (fun l ↦ z ⟨a + l.1, by omega⟩) := by
  subst hab
  have h := runVocabEpochStep_add (m := m) hS hB r₀ s a b
    (fun i : Fin a ↦ z ⟨i.1, by omega⟩) (fun l : Fin b ↦ z ⟨a + l.1, by omega⟩)
  have happ : vocabAppendSeq (fun i : Fin a ↦ z ⟨i.1, by omega⟩)
      (fun l : Fin b ↦ z ⟨a + l.1, by omega⟩) = z := by
    funext idx; rw [vocabAppendSeq_apply]; split_ifs
    · rfl
    · exact congrArg z (Fin.ext (by dsimp; omega))
  rwa [happ] at h

private lemma runVocabEpochStep_mul_succ {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B)
    (r₀ r L : ℕ) (s : VocabRecurrentEstState S k B) (z : Fin ((r + 1) * L) → Fin S) :
    runVocabEpochStep S k B m hS hB r₀ s ((r + 1) * L) z =
      runVocabEpochStep S k B m hS hB (r₀ + r * L)
        (runVocabEpochStep S k B m hS hB r₀ s (r * L) (vocabMulPrefix z)) L (vocabMulSuffix z) :=
  runVocabEpochStep_cast_add hS hB (Nat.succ_mul r L).symm s z

private lemma runVocabEpochStep_lastCtx {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B) (r₀ : ℕ)
    (s : VocabRecurrentEstState S k B) :
    ∀ (n : ℕ) (z : Fin n → Fin S),
      (runVocabEpochStep S k B m hS hB r₀ s n z).lastCtx = vocabShiftContextN s.lastCtx n z
  | 0, _ => by rw [runVocabEpochStep_zero, vocabShiftContextN_zero]
  | n + 1, z => by
    rw [runVocabEpochStep_succ, show (vocabEpochStep S k B m (r₀ + n) hS hB _ _).lastCtx =
        vocabShiftContext _ (z (Fin.last n)) from by rw [vocabEpochStep_def],
      runVocabEpochStep_lastCtx hS hB r₀ s n _]
    conv_rhs => rw [← vocabSnocSeq_castSucc_last z, vocabShiftContextN_snoc]

private lemma runVocabEpochStep_committed_end {S k B m : ℕ} (hS : 0 < S) (hB : 0 < B) :
    ∀ (n r₀ : ℕ) (s : VocabRecurrentEstState S k B) (z : Fin n → Fin S),
      0 < n → r₀ + n = vocabWitnessEpochLen S k B m →
        (runVocabEpochStep S k B m hS hB r₀ s n z).committed =
          (runVocabEpochStep S k B m hS hB r₀ s n z).working
  | 0, _, _, _, hpos, _ => absurd hpos (by omega)
  | n + 1, r₀, s, z, _, heq => by
    rw [runVocabEpochStep_succ, vocabEpochStep_def]
    simp only [show r₀ + n + 1 = vocabWitnessEpochLen S k B m by omega, ↓reduceIte]

private lemma runVocabRecurrentFrom_vocabWitnessH_eq_runVocabEpochStep {S k B m : ℕ} (hS : 0 < S)
    (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (s : VocabRecurrentEstState S k B) :
    ∀ (n r₀ : ℕ) (z : Fin n → Fin S),
      r₀ + n ≤ vocabWitnessEpochLen S k B m →
        runVocabRecurrentFrom (vocabWitnessH S k B hS hB0) s (vocabEpochStart S k B m + r₀) n z =
          runVocabEpochStep S k B m hS hB0 r₀ s n z
  | 0, _, _, _ => by rw [runVocabRecurrentFrom_zero, runVocabEpochStep_zero]
  | n + 1, r₀, z, hle => by
    have ih := runVocabRecurrentFrom_vocabWitnessH_eq_runVocabEpochStep hS hk hB hm hB0 s n r₀
      (fun i ↦ z i.castSucc) (by omega)
    rw [runVocabRecurrentFrom_succ, runVocabEpochStep_succ, ih]
    have hep : vocabEpochIndex S k B (vocabEpochStart S k B m + r₀ + n) = m := by
      have := vocabEpochStart_succ S k B m; exact vocabEpochIndex_eq_of_mem hS hk hB (by omega)
        (by omega)
    rw [vocabWitnessH_def]; simp only [hep, show m ≠ 0 by omega, ↓reduceIte,
      show vocabEpochStart S k B m + r₀ + n - vocabEpochStart S k B m = r₀ + n by omega]

private lemma vocabShiftContextN_cast {S k a b : ℕ} (hab : a = b) (ctx : Fin k → Fin S)
    (w : Fin b → Fin S) :
    vocabShiftContextN ctx a (fun i ↦ w (Fin.cast hab i)) = vocabShiftContextN ctx b w := by
  subst hab; rfl

private def vocabSliceFin {S len : ℕ} (hS : 0 < S) (z : Fin len → Fin S) (a n : ℕ) :
    Fin n → Fin S :=
  fun i ↦ if h : a + i.1 < len then z ⟨a + i.1, h⟩ else ⟨0, hS⟩

private lemma vocabSliceFin_apply {S len a n : ℕ} (hS : 0 < S) (z : Fin len → Fin S) (i : Fin n)
    (hi : a + i.1 < len) : vocabSliceFin hS z a n i = z ⟨a + i.1, hi⟩ := by
  dsimp only [vocabSliceFin]; split_ifs; rfl

private lemma vocabSliceFin_congr {S len₁ len₂ a₁ a₂ n : ℕ} (hS : 0 < S)
    {z₁ : Fin len₁ → Fin S} {z₂ : Fin len₂ → Fin S} (h1 : a₁ + n ≤ len₁) (h2 : a₂ + n ≤ len₂)
    (hz : ∀ i : Fin n, z₁ ⟨a₁ + i.1, by omega⟩ = z₂ ⟨a₂ + i.1, by omega⟩) :
    vocabSliceFin hS z₁ a₁ n = vocabSliceFin hS z₂ a₂ n := by
  funext i; rw [vocabSliceFin_apply hS z₁ i (by omega), vocabSliceFin_apply hS z₂ i (by omega)]
  exact hz i

private lemma anyVocabTrialPasses_congr_N {S k B m wLen b₁ b₂ : ℕ} (hb : b₁ = b₂)
    (u ctx : Fin k → Fin S) (j : Fin S)
    (f₁ : Fin (vocabWitnessN B m (b₁ + 1) * (m * wLen)) → Fin S)
    (f₂ : Fin (vocabWitnessN B m (b₂ + 1) * (m * wLen)) → Fin S)
    (hf : ∀ i, f₁ i = f₂ (Fin.cast (by rw [hb]) i)) :
    anyVocabTrialPasses u j m wLen ctx (vocabWitnessN B m (b₁ + 1)) f₁ =
      anyVocabTrialPasses u j m wLen ctx (vocabWitnessN B m (b₂ + 1)) f₂ := by
  subst hb; rw [show f₁ = f₂ from funext hf]

private def vocabSlotPasses (S k B m : ℕ) (hS : 0 < S) {len : ℕ} (u : Fin k → Fin S)
    (j : Fin S) (ctx0 : Fin k → Fin S) (z : Fin len → Fin S) (slotIdx : ℕ) : Bool :=
  let off := slotIdx * vocabWitnessSlotLen k B m; let b := slotIdx % (B - 1)
  anyVocabTrialPasses u j m (vocabWitnessW k B m)
    (vocabShiftContextN ctx0 off (vocabSliceFin hS z 0 off))
    (vocabWitnessN B m (b + 1))
    (vocabSliceFin hS z off (vocabWitnessN B m (b + 1) * vocabWitnessTrialLen k B m))

private lemma vocabSlotPasses_congr {S k B m len₁ len₂ slotIdx₁ slotIdx₂ : ℕ} (hS : 0 < S)
    {u : Fin k → Fin S} {j : Fin S} {ctx₁ ctx₂ : Fin k → Fin S}
    {z₁ : Fin len₁ → Fin S} {z₂ : Fin len₂ → Fin S}
    (hb : slotIdx₁ % (B - 1) = slotIdx₂ % (B - 1))
    (h1 : slotIdx₁ * vocabWitnessSlotLen k B m +
      vocabWitnessN B m (slotIdx₁ % (B - 1) + 1) * vocabWitnessTrialLen k B m ≤ len₁)
    (h2 : slotIdx₂ * vocabWitnessSlotLen k B m +
      vocabWitnessN B m (slotIdx₂ % (B - 1) + 1) * vocabWitnessTrialLen k B m ≤ len₂)
    (hctx : vocabShiftContextN ctx₁ (slotIdx₁ * vocabWitnessSlotLen k B m)
        (vocabSliceFin hS z₁ 0 (slotIdx₁ * vocabWitnessSlotLen k B m)) =
      vocabShiftContextN ctx₂ (slotIdx₂ * vocabWitnessSlotLen k B m)
        (vocabSliceFin hS z₂ 0 (slotIdx₂ * vocabWitnessSlotLen k B m)))
    (hz : ∀ i : Fin (vocabWitnessN B m (slotIdx₁ % (B - 1) + 1) * vocabWitnessTrialLen k B m),
      z₁ ⟨slotIdx₁ * vocabWitnessSlotLen k B m + i.1, by omega⟩ =
        z₂ ⟨slotIdx₂ * vocabWitnessSlotLen k B m + i.1, by rw [← hb] at h2; omega⟩) :
    vocabSlotPasses S k B m hS u j ctx₁ z₁ slotIdx₁ =
      vocabSlotPasses S k B m hS u j ctx₂ z₂ slotIdx₂ := by
  dsimp [vocabSlotPasses]; rw [hctx]
  refine anyVocabTrialPasses_congr_N hb u _ j _ _ fun i ↦ ?_
  have hi₁ : i.1 < vocabWitnessN B m (slotIdx₁ % (B - 1) + 1) * vocabWitnessTrialLen k B m := i.2
  have hi₂ : i.1 < vocabWitnessN B m (slotIdx₂ % (B - 1) + 1) * vocabWitnessTrialLen k B m := by
    rw [← hb]; exact hi₁
  rw [vocabSliceFin_apply hS z₁ i (by omega),
    vocabSliceFin_apply hS z₂ (Fin.cast (by rw [hb]) i) (by simp only [Fin.val_cast]; omega)]
  simp only [Fin.val_cast]; exact hz i

private lemma slotIdx_div_lt {S k B slotIdx : ℕ} (hB : 3 ≤ B)
    (hslot : slotIdx < S ^ k * S * (B - 1)) : slotIdx / (B - 1) < S ^ k * S :=
  (Nat.div_lt_iff_lt_mul (by omega)).mpr hslot

private lemma vocabEpochStep_coords {S k B m slotIdx q blk idxInW : ℕ} (hB : 3 ≤ B) (hm : 1 ≤ m)
    (hslot : slotIdx < S ^ k * S * (B - 1)) (hq : q < vocabWitnessNMax B m) (hblk : blk < m)
    (hj : idxInW < vocabWitnessW k B m) :
    let r := slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
      blk * vocabWitnessW k B m + idxInW
    r < vocabWitnessEpochLen S k B m ∧ r / vocabWitnessSlotLen k B m = slotIdx ∧
      (r % vocabWitnessSlotLen k B m) / vocabWitnessTrialLen k B m = q ∧
      (r % vocabWitnessSlotLen k B m) % vocabWitnessTrialLen k B m =
        blk * vocabWitnessW k B m + idxInW ∧
      ((r % vocabWitnessSlotLen k B m) % vocabWitnessTrialLen k B m) % vocabWitnessW k B m =
        idxInW := by
  set W := vocabWitnessW k B m; set T := vocabWitnessTrialLen k B m
  set SL := vocabWitnessSlotLen k B m
  have hM : 0 < vocabWitnessM k B m := by
    rw [vocabWitnessM_def]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hW : 0 < W := Nat.mul_pos hM (by omega)
  have hT : 0 < T := Nat.mul_pos hm hW
  have hSL : 0 < SL := by
    rw [show SL = vocabWitnessNMax B m * T from vocabWitnessSlotLen_def k B m]
    exact Nat.mul_pos (vocabWitnessN_pos hm) hT
  have hq' : blk * W + idxInW < T := by
    have := Nat.mul_le_mul_right W hblk; rw [Nat.succ_mul] at this; change _ < m * W; omega
  have hs' : q * T + (blk * W + idxInW) < SL := by
    have := Nat.mul_le_mul_right T hq; rw [Nat.succ_mul] at this
    rw [show SL = vocabWitnessNMax B m * T from vocabWitnessSlotLen_def k B m]; omega
  have hr_lt : slotIdx * SL + q * T + blk * W + idxInW < vocabWitnessEpochLen S k B m := by
    have := Nat.mul_le_mul_right SL hslot; rw [Nat.succ_mul] at this
    rw [vocabWitnessEpochLen_eq hm]; change _ < (S ^ k * S * (B - 1)) * SL; omega
  have h1 : (slotIdx * SL + q * T + blk * W + idxInW) / SL = slotIdx ∧
      (slotIdx * SL + q * T + blk * W + idxInW) % SL = q * T + (blk * W + idxInW) := by
    rw [show slotIdx * SL + q * T + blk * W + idxInW =
      (q * T + (blk * W + idxInW)) + slotIdx * SL by ring,
      Nat.add_mul_div_right _ _ hSL, Nat.div_eq_of_lt hs', zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs']; exact ⟨rfl, rfl⟩
  have h2 : (slotIdx * SL + q * T + blk * W + idxInW) % SL / T = q ∧
      (slotIdx * SL + q * T + blk * W + idxInW) % SL % T = blk * W + idxInW := by
    rw [h1.2, add_comm (q * T), Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hq', zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq']; exact ⟨rfl, rfl⟩
  exact ⟨hr_lt, h1.1, h2.1, h2.2, by
    rw [h2.2, add_comm (blk * W), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩

private lemma vocabEpochStep_at_coords {S k B m slotIdx q blk idxInW : ℕ} (hS : 0 < S)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (hslot : slotIdx < S ^ k * S * (B - 1))
    (hq : q < vocabWitnessNMax B m) (hblk : blk < m) (hj : idxInW < vocabWitnessW k B m)
    (s : VocabRecurrentEstState S k B) (sym : Fin S) :
    let r := slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
      blk * vocabWitnessW k B m + idxInW
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    let oP := (vocabProbeStep p.1 p.2 (s.lastCtx, if idxInW = 0 then .waiting else s.phase) sym).2
    let oS := if idxInW + 1 = vocabWitnessW k B m then
      (if blk * vocabWitnessW k B m + idxInW = 0 then true else s.streakOk) && decide (oP = .saw1)
      else (if blk * vocabWitnessW k B m + idxInW = 0 then true else s.streakOk)
    let bW := if r = 0 then (fun _ _ ↦ ⟨0, hB0⟩) else s.working
    let oW := if blk * vocabWitnessW k B m + idxInW + 1 = vocabWitnessTrialLen k B m ∧
        q < vocabWitnessN B m (slotIdx % (B - 1) + 1) ∧ oS = true then
      (fun v i ↦ if (v, i) = p then ⟨slotIdx % (B - 1) + 1, by
        have := Nat.mod_lt slotIdx (by omega : 0 < B - 1); omega⟩ else bW v i) else bW
    vocabEpochStep S k B m r hS hB0 s sym =
      { lastCtx := vocabShiftContext s.lastCtx sym
        committed := if r + 1 = vocabWitnessEpochLen S k B m then oW else s.committed
        working := oW, phase := oP, streakOk := oS } := by
  have hco := vocabEpochStep_coords hB hm hslot hq hblk hj
  have hp : slotIdx / (B - 1) < S ^ k * S := slotIdx_div_lt hB hslot
  set r := slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
    blk * vocabWitnessW k B m + idxInW
  dsimp only [vocabEpochStep]
  have hrp : (if hp' : r / vocabWitnessSlotLen k B m / (B - 1) < S ^ k * S then
        pairByIdx S k (r / vocabWitnessSlotLen k B m / (B - 1)) hp'
      else (fun _ ↦ ⟨0, hS⟩, ⟨0, hS⟩)) = pairByIdx S k (slotIdx / (B - 1)) hp := by
    split_ifs with hp'
    · congr 1; exact congrArg (· / (B - 1)) hco.2.1
    · exact absurd (by rw [hco.2.1]; exact hp) hp'
  have hb_lt : slotIdx % (B - 1) < B - 1 := Nat.mod_lt slotIdx (by omega)
  have hjVal : (⟨min (r / vocabWitnessSlotLen k B m % (B - 1) + 1) (B - 1), by omega⟩ : Fin B) =
      ⟨slotIdx % (B - 1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; rw [hco.2.1]; exact min_eq_left (by omega))
  rw [hrp, hjVal, hco.2.1, hco.2.2.1, hco.2.2.2.2, hco.2.2.2.1]

private lemma runVocabEpochStep_block_prefix {S k B m slotIdx q blk : ℕ} (hS : 0 < S)
    (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B)
    (hslot : slotIdx < S ^ k * S * (B - 1)) (hq : q < vocabWitnessNMax B m) (hblk : blk < m)
    (s : VocabRecurrentEstState S k B) :
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    ∀ (l : ℕ), l + 1 < vocabWitnessW k B m → ∀ (z : Fin (l + 1) → Fin S),
      (runVocabEpochStep S k B m hS hB0
        (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
          blk * vocabWitnessW k B m) s (l + 1) z).phase =
        (runVocabProbe p.1 p.2 (s.lastCtx, .waiting) (l + 1) z).2 ∧
      (runVocabEpochStep S k B m hS hB0
        (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
          blk * vocabWitnessW k B m) s (l + 1) z).streakOk =
        (if blk = 0 then true else s.streakOk) ∧
      (runVocabEpochStep S k B m hS hB0
        (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
          blk * vocabWitnessW k B m) s (l + 1) z).working =
        (if slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
            blk * vocabWitnessW k B m = 0
          then (fun _ _ ↦ ⟨0, hB0⟩) else s.working)
  | 0, hl, z => by
    have hW := vocabWitnessW_ge_two m hk hB
    have htr : blk * vocabWitnessW k B m + 1 ≠ vocabWitnessTrialLen k B m := by
      have := Nat.mul_le_mul_right (vocabWitnessW k B m) hblk; rw [Nat.succ_mul] at this
      change _ ≠ m * vocabWitnessW k B m; omega
    have hblk0 : blk * vocabWitnessW k B m = 0 ↔ blk = 0 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h, zero_mul]⟩
    rw [runVocabEpochStep_succ, runVocabEpochStep_zero,
      vocabEpochStep_at_coords hS hB hm hB0 hslot hq hblk (by omega : 0 < vocabWitnessW k B m)]
    simp [show 0 + 1 ≠ vocabWitnessW k B m by omega, htr, hblk0]
  | l + 1, hl, z => by
    obtain ⟨ihp, ihs, ihw⟩ := runVocabEpochStep_block_prefix hS hk hB hm hB0 hslot hq hblk s l
      (by omega) (fun i ↦ z i.castSucc)
    have htr : blk * vocabWitnessW k B m + (l + 1) + 1 ≠ vocabWitnessTrialLen k B m := by
      have := Nat.mul_le_mul_right (vocabWitnessW k B m) hblk; rw [Nat.succ_mul] at this
      change _ ≠ m * vocabWitnessW k B m; omega
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    rw [runVocabEpochStep_succ,
      vocabEpochStep_at_coords hS hB hm hB0 hslot hq hblk (by omega : l + 1 < vocabWitnessW k B m)]
    simp only [show l + 1 ≠ 0 by omega, show blk * vocabWitnessW k B m + (l + 1) ≠ 0 by omega,
      show l + 1 + 1 ≠ vocabWitnessW k B m by omega,
      show slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
        blk * vocabWitnessW k B m + (l + 1) ≠ 0 by omega,
      htr, false_and, ↓reduceIte, ihp, ihs, ihw]
    refine ⟨?_, trivial, trivial⟩
    rw [runVocabEpochStep_lastCtx,
      (runVocabProbe_fst p.1 p.2 (l + 1) (s.lastCtx, .waiting) _).symm, Prod.mk.eta]
    conv_rhs => rw [← vocabSnocSeq_castSucc_last z, runVocabProbe_snoc]

private lemma runVocabEpochStep_block {S k B m slotIdx q blk : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (hslot : slotIdx < S ^ k * S * (B - 1))
    (hq : q < vocabWitnessNMax B m) (hblk : blk < m) (s : VocabRecurrentEstState S k B)
    (z : Fin (vocabWitnessW k B m) → Fin S) :
    let r₀ := slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
      blk * vocabWitnessW k B m
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    let w₀ := if r₀ = 0 then (fun _ _ ↦ ⟨0, hB0⟩) else s.working
    let outSt := (if blk = 0 then true else s.streakOk) &&
      vocabProbePasses p.1 p.2 (vocabWitnessW k B m) s.lastCtx z
    (runVocabEpochStep S k B m hS hB0 r₀ s (vocabWitnessW k B m) z).streakOk = outSt ∧
      (runVocabEpochStep S k B m hS hB0 r₀ s (vocabWitnessW k B m) z).working =
        if blk + 1 = m ∧ q < vocabWitnessN B m (slotIdx % (B - 1) + 1) ∧ outSt = true then
          (fun v i ↦ if (v, i) = p then ⟨slotIdx % (B - 1) + 1, by
            have := Nat.mod_lt slotIdx (by omega : 0 < B - 1); omega⟩ else w₀ v i)
        else w₀ := by
  dsimp only
  have hW2 : 2 ≤ vocabWitnessW k B m := vocabWitnessW_ge_two m hk hB
  let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
  obtain ⟨hpre_p, hpre_s, hpre_w⟩ := runVocabEpochStep_block_prefix hS hk hB hm hB0 hslot hq hblk s
    (vocabWitnessW k B m - 2) (by omega) (fun i ↦ z ⟨i.1, by omega⟩)
  have htr_eq : (blk * vocabWitnessW k B m + (vocabWitnessW k B m - 1) + 1 =
      vocabWitnessTrialLen k B m) ↔ blk + 1 = m := by
    have hmul : blk * vocabWitnessW k B m + (vocabWitnessW k B m - 1) + 1 =
        (blk + 1) * vocabWitnessW k B m := by rw [Nat.succ_mul]; omega
    rw [hmul]
    exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h,
      fun h ↦ congrArg (· * vocabWitnessW k B m) h⟩
  have hprobe_eq : (vocabProbeStep p.1 p.2
        ((runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m +
            q * vocabWitnessTrialLen k B m + blk * vocabWitnessW k B m) s
            (vocabWitnessW k B m - 2 + 1) (fun i ↦ z ⟨i.1, by omega⟩)).lastCtx,
          (runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m +
            q * vocabWitnessTrialLen k B m + blk * vocabWitnessW k B m) s
            (vocabWitnessW k B m - 2 + 1) (fun i ↦ z ⟨i.1, by omega⟩)).phase)
        (z ⟨vocabWitnessW k B m - 2 + 1 + (Fin.last 0).1, by omega⟩)).2 =
      (runVocabProbe p.1 p.2 (s.lastCtx, .waiting) (vocabWitnessW k B m) z).2 := by
    rw [runVocabEpochStep_lastCtx, hpre_p,
      (runVocabProbe_fst p.1 p.2 (vocabWitnessW k B m - 2 + 1) (s.lastCtx, .waiting) _).symm,
      Prod.mk.eta]
    conv_rhs => rw [runVocabProbe_cast_add p.1 p.2 (s.lastCtx, .waiting)
      (by omega : (vocabWitnessW k B m - 2 + 1) + 1 = vocabWitnessW k B m) z, runVocabProbe_one]
    rfl
  rw [runVocabEpochStep_cast_add hS hB0
      (by omega : (vocabWitnessW k B m - 2 + 1) + 1 = vocabWitnessW k B m) s z,
    runVocabEpochStep_succ, runVocabEpochStep_zero,
    show slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
        blk * vocabWitnessW k B m + (vocabWitnessW k B m - 2 + 1) + 0 =
      slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
        blk * vocabWitnessW k B m + (vocabWitnessW k B m - 1) by omega,
    vocabEpochStep_at_coords hS hB hm hB0 hslot hq hblk (by omega : vocabWitnessW k B m - 1 < _)]
  simp only [show vocabWitnessW k B m - 1 ≠ 0 by omega,
    show vocabWitnessW k B m - 1 + 1 = vocabWitnessW k B m by omega,
    show blk * vocabWitnessW k B m + (vocabWitnessW k B m - 1) ≠ 0 by omega,
    show slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
      blk * vocabWitnessW k B m + (vocabWitnessW k B m - 1) ≠ 0 by omega,
    ↓reduceIte, hpre_s, hpre_w, htr_eq, vocabProbePasses_def]
  rw [hprobe_eq]; dsimp only [p]; simp

private lemma runVocabEpochStep_trial_prefix {S k B m slotIdx q : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (hslot : slotIdx < S ^ k * S * (B - 1))
    (hq : q < vocabWitnessNMax B m) (s : VocabRecurrentEstState S k B) :
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    ∀ (blk : ℕ), blk < m → ∀ (z : Fin (blk * vocabWitnessW k B m) → Fin S),
      (if blk = 0 then true else (runVocabEpochStep S k B m hS hB0
        (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m) s
        (blk * vocabWitnessW k B m) z).streakOk) =
        vocabTrialAllSaw1 p.1 p.2 (vocabWitnessW k B m) s.lastCtx blk z ∧
      (0 < blk → (runVocabEpochStep S k B m hS hB0
        (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m) s
        (blk * vocabWitnessW k B m) z).working =
        if slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m = 0
          then (fun _ _ ↦ ⟨0, hB0⟩) else s.working)
  | 0, _, _ => ⟨rfl, fun h ↦ absurd h (by omega)⟩
  | blk + 1, hblk, z => by
    obtain ⟨ihs, ihw⟩ :=
      runVocabEpochStep_trial_prefix hS hk hB hm hB0 hslot hq s blk (by omega) (vocabMulPrefix z)
    obtain ⟨hbs, hbw⟩ := runVocabEpochStep_block hS hk hB hm hB0 hslot hq (by omega : blk < m)
      (runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m +
        q * vocabWitnessTrialLen k B m) s (blk * vocabWitnessW k B m) (vocabMulPrefix z))
      (vocabMulSuffix z)
    rw [runVocabEpochStep_lastCtx] at hbs
    have hW := vocabWitnessW_ge_two m hk hB
    rw [runVocabEpochStep_mul_succ]
    refine ⟨?_, fun _ ↦ ?_⟩
    · simp only [show blk + 1 ≠ 0 by omega, ↓reduceIte, hbs, ihs, vocabTrialAllSaw1_succ]
    · rw [hbw, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by omega))]
      by_cases hb0 : blk = 0
      · subst hb0; rw [runVocabEpochStep_zero_mul]; simp
      · have := Nat.mul_pos (by omega : 0 < blk) (by omega : 0 < vocabWitnessW k B m)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), ihw (by omega)]

private lemma runVocabEpochStep_trial {S k B m slotIdx q : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (hslot : slotIdx < S ^ k * S * (B - 1))
    (hq : q < vocabWitnessNMax B m) (s : VocabRecurrentEstState S k B)
    (z : Fin (vocabWitnessTrialLen k B m) → Fin S) :
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    (runVocabEpochStep S k B m hS hB0
        (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m) s
        (vocabWitnessTrialLen k B m) z).working =
      if q < vocabWitnessN B m (slotIdx % (B - 1) + 1) ∧
          vocabTrialAllSaw1 p.1 p.2 (vocabWitnessW k B m) s.lastCtx m z = true then
        (fun v i ↦ if (v, i) = p then ⟨slotIdx % (B - 1) + 1, by
            have := Nat.mod_lt slotIdx (by omega : 0 < B - 1); omega⟩ else
          (if slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m = 0
            then (fun _ _ ↦ ⟨0, hB0⟩) else s.working) v i)
      else (if slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m = 0
        then (fun _ _ ↦ ⟨0, hB0⟩) else s.working) := by
  have hW := vocabWitnessW_ge_two m hk hB
  have hm1_eq : (m - 1 + 1) * vocabWitnessW k B m = vocabWitnessTrialLen k B m := by
    change _ = m * vocabWitnessW k B m; rw [Nat.sub_add_cancel hm]
  let z' : Fin ((m - 1 + 1) * vocabWitnessW k B m) → Fin S := fun i ↦ z (Fin.cast hm1_eq i)
  let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
  obtain ⟨ihs, ihw⟩ := runVocabEpochStep_trial_prefix hS hk hB hm hB0 hslot hq s (m - 1) (by omega)
    (vocabMulPrefix z')
  obtain ⟨_, hbw⟩ := runVocabEpochStep_block hS hk hB hm hB0 hslot hq (by omega : m - 1 < m)
    (runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m +
      q * vocabWitnessTrialLen k B m) s ((m - 1) * vocabWitnessW k B m) (vocabMulPrefix z'))
    (vocabMulSuffix z')
  rw [runVocabEpochStep_lastCtx] at hbw
  have htr : ((if m - 1 = 0 then true else (runVocabEpochStep S k B m hS hB0
        (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m) s
        ((m - 1) * vocabWitnessW k B m) (vocabMulPrefix z')).streakOk) &&
      vocabProbePasses p.1 p.2 (vocabWitnessW k B m) (vocabShiftContextN s.lastCtx
        ((m - 1) * vocabWitnessW k B m) (vocabMulPrefix z')) (vocabMulSuffix z')) =
      vocabTrialAllSaw1 p.1 p.2 (vocabWitnessW k B m) s.lastCtx m z := by
    rw [ihs, ← vocabTrialAllSaw1_succ]
    have hcast := vocabTrialAllSaw1_cast (Nat.sub_add_cancel hm) p.1 s.lastCtx p.2 z'
    have hz_eq : (fun i : Fin (m * vocabWitnessW k B m) ↦
        z' (Fin.cast (congrArg (· * vocabWitnessW k B m) (Nat.sub_add_cancel hm)).symm i)) = z := by
      funext i; rfl
    rwa [hz_eq] at hcast
  have hwk : (if slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m +
        (m - 1) * vocabWitnessW k B m = 0 then (fun _ _ ↦ ⟨0, hB0⟩) else (runVocabEpochStep S k B m
        hS hB0 (slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m) s
        ((m - 1) * vocabWitnessW k B m) (vocabMulPrefix z')).working) =
      if slotIdx * vocabWitnessSlotLen k B m + q * vocabWitnessTrialLen k B m = 0
        then (fun _ _ ↦ ⟨0, hB0⟩) else s.working := by
    by_cases hm1 : m - 1 = 0
    · simp only [hm1, zero_mul, add_zero]; split_ifs
      · rfl
      · rw [runVocabEpochStep_cast hS hB0 _ s (by rw [hm1, zero_mul]) (vocabMulPrefix z'),
          runVocabEpochStep_zero]
    · have := Nat.mul_pos (by omega : 0 < m - 1) (by omega : 0 < vocabWitnessW k B m)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), ihw (by omega)]
  rw [runVocabEpochStep_cast hS hB0 _ s hm1_eq.symm,
    show (fun i : Fin ((m - 1 + 1) * vocabWitnessW k B m) ↦
      z (Fin.cast hm1_eq.symm.symm i)) = z' by rfl,
    runVocabEpochStep_mul_succ, hbw, htr, hwk]
  dsimp only [p]; simp [Nat.sub_add_cancel hm]

private lemma runVocabEpochStep_slot_active {S k B m slotIdx : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (hslot : slotIdx < S ^ k * S * (B - 1))
    (s : VocabRecurrentEstState S k B) :
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    ∀ (N : ℕ), N ≤ vocabWitnessN B m (slotIdx % (B - 1) + 1) → 0 < slotIdx ∨ 0 < N →
      ∀ (z : Fin (N * vocabWitnessTrialLen k B m) → Fin S),
        (runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m) s
            (N * vocabWitnessTrialLen k B m) z).working =
          fun v i ↦ if (v, i) = p ∧
              anyVocabTrialPasses p.1 p.2 m (vocabWitnessW k B m) s.lastCtx N z = true
            then ⟨slotIdx % (B - 1) + 1, by
              have := Nat.mod_lt slotIdx (by omega : 0 < B - 1); omega⟩
            else (if slotIdx * vocabWitnessSlotLen k B m = 0
              then (fun _ _ ↦ ⟨0, hB0⟩) else s.working) v i
  | 0, _, hpos, z => by
    have hSL := vocabWitnessSlotLen_pos hk hB hm
    have hso : slotIdx * vocabWitnessSlotLen k B m ≠ 0 :=
      Nat.mul_ne_zero (by rcases hpos with h | h <;> omega) hSL.ne'
    funext v i; rw [runVocabEpochStep_zero_mul]; simp [hso]
  | N + 1, hN, _, z => by
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    have hNmax : N < vocabWitnessNMax B m :=
      lt_of_lt_of_le (by omega) (vocabWitnessN_le_max B m (slotIdx % (B - 1)))
    have htr := runVocabEpochStep_trial hS hk hB hm hB0 hslot hNmax
      (runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m) s
        (N * vocabWitnessTrialLen k B m) (vocabMulPrefix z)) (vocabMulSuffix z)
    rw [runVocabEpochStep_lastCtx] at htr
    rw [runVocabEpochStep_mul_succ, htr]; funext v i
    by_cases hN0 : N = 0
    · subst hN0
      have hsh0 : vocabShiftContextN s.lastCtx (0 * vocabWitnessTrialLen k B m)
          (vocabMulPrefix z) = s.lastCtx := by
        rw [← vocabShiftContextN_cast (zero_mul (vocabWitnessTrialLen k B m)).symm s.lastCtx
          (vocabMulPrefix z), vocabShiftContextN_zero]
      have hany : anyVocabTrialPasses p.1 p.2 m (vocabWitnessW k B m) s.lastCtx (0 + 1) z =
          vocabTrialAllSaw1 p.1 p.2 (vocabWitnessW k B m) s.lastCtx m (vocabMulSuffix z) := by
        rw [anyVocabTrialPasses_succ, anyVocabTrialPasses_zero, Bool.false_or, hsh0]
      simp only [zero_mul, add_zero, runVocabEpochStep_zero_mul, hsh0,
        show 0 < vocabWitnessN B m (slotIdx % (B - 1) + 1) by omega, true_and]
      rw [hany]
      by_cases hvp : (v, i) = pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot) <;>
        by_cases hpass : vocabTrialAllSaw1 p.1 p.2 (vocabWitnessW k B m) s.lastCtx m
          (vocabMulSuffix z) = true <;> simp [p, hvp, hpass]
    · have ih := runVocabEpochStep_slot_active hS hk hB hm hB0 hslot s N (by omega)
        (Or.inr (by omega)) (vocabMulPrefix z)
      have hT : 0 < vocabWitnessTrialLen k B m :=
        Nat.mul_pos hm (by have := vocabWitnessW_ge_two m hk hB; omega)
      have hrN : slotIdx * vocabWitnessSlotLen k B m + N * vocabWitnessTrialLen k B m ≠ 0 :=
        (Nat.add_pos_right _ (Nat.mul_pos (by omega) hT)).ne'
      simp only [hrN, ↓reduceIte, show N < vocabWitnessN B m (slotIdx % (B - 1) + 1) by omega,
        true_and, ih, anyVocabTrialPasses_succ, Bool.or_eq_true]
      by_cases hvp : (v, i) = pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot) <;>
        by_cases hp1 : anyVocabTrialPasses p.1 p.2 m (vocabWitnessW k B m) s.lastCtx N
          (vocabMulPrefix z) = true <;>
        by_cases hp2 : vocabTrialAllSaw1 p.1 p.2 (vocabWitnessW k B m)
          (vocabShiftContextN s.lastCtx (N * vocabWitnessTrialLen k B m) (vocabMulPrefix z)) m
          (vocabMulSuffix z) = true <;> simp [p, hvp, hp1, hp2]

private lemma runVocabEpochStep_slot_idle {S k B m slotIdx : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (hslot : slotIdx < S ^ k * S * (B - 1))
    (s : VocabRecurrentEstState S k B) :
    ∀ (n q₀ : ℕ), vocabWitnessN B m (slotIdx % (B - 1) + 1) ≤ q₀ →
      q₀ + n ≤ vocabWitnessNMax B m → ∀ (z : Fin (n * vocabWitnessTrialLen k B m) → Fin S),
        (runVocabEpochStep S k B m hS hB0
          (slotIdx * vocabWitnessSlotLen k B m + q₀ * vocabWitnessTrialLen k B m) s
          (n * vocabWitnessTrialLen k B m) z).working = s.working
  | 0, _, _, _, _ => by rw [runVocabEpochStep_zero_mul]
  | n + 1, q₀, hq0, hqn, z => by
    have ih := runVocabEpochStep_slot_idle hS hk hB hm hB0 hslot s n q₀ hq0 (by omega)
      (vocabMulPrefix z)
    have htr := runVocabEpochStep_trial hS hk hB hm hB0 hslot
      (by omega : q₀ + n < vocabWitnessNMax B m)
      (runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m +
        q₀ * vocabWitnessTrialLen k B m) s (n * vocabWitnessTrialLen k B m) (vocabMulPrefix z))
      (vocabMulSuffix z)
    have hT : 0 < vocabWitnessTrialLen k B m :=
      Nat.mul_pos hm (by have := vocabWitnessW_ge_two m hk hB; omega)
    have hN := vocabWitnessN_pos (B := B) (j := slotIdx % (B - 1) + 1) hm
    have hr_pos : slotIdx * vocabWitnessSlotLen k B m +
        (q₀ + n) * vocabWitnessTrialLen k B m ≠ 0 := by nlinarith
    rw [runVocabEpochStep_mul_succ, show slotIdx * vocabWitnessSlotLen k B m +
        q₀ * vocabWitnessTrialLen k B m + n * vocabWitnessTrialLen k B m =
      slotIdx * vocabWitnessSlotLen k B m + (q₀ + n) * vocabWitnessTrialLen k B m by ring, htr,
      ite_eq_right_iff.mpr (fun h ↦ absurd h
        (by omega : ¬ (q₀ + n < vocabWitnessN B m (slotIdx % (B - 1) + 1) ∧ _))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr_pos), ih]

private lemma runVocabEpochStep_slot {S k B m slotIdx : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B) (hslot : slotIdx < S ^ k * S * (B - 1))
    (s : VocabRecurrentEstState S k B) (z : Fin (vocabWitnessSlotLen k B m) → Fin S) :
    let p := pairByIdx S k (slotIdx / (B - 1)) (slotIdx_div_lt hB hslot)
    (runVocabEpochStep S k B m hS hB0 (slotIdx * vocabWitnessSlotLen k B m) s
        (vocabWitnessSlotLen k B m) z).working =
      fun v i ↦ if (v, i) = p ∧ anyVocabTrialPasses p.1 p.2 m (vocabWitnessW k B m) s.lastCtx
          (vocabWitnessN B m (slotIdx % (B - 1) + 1)) (vocabSliceFin hS z 0
            (vocabWitnessN B m (slotIdx % (B - 1) + 1) * vocabWitnessTrialLen k B m)) = true
        then ⟨slotIdx % (B - 1) + 1, by
          have := Nat.mod_lt slotIdx (by omega : 0 < B - 1); omega⟩
        else (if slotIdx * vocabWitnessSlotLen k B m = 0
          then (fun _ _ ↦ ⟨0, hB0⟩) else s.working) v i := by
  have hS_eq : vocabWitnessN B m (slotIdx % (B - 1) + 1) * vocabWitnessTrialLen k B m +
      (vocabWitnessNMax B m - vocabWitnessN B m (slotIdx % (B - 1) + 1)) *
        vocabWitnessTrialLen k B m = vocabWitnessSlotLen k B m := by
    rw [vocabWitnessSlotLen_def, ← Nat.add_mul,
      Nat.add_sub_cancel' (vocabWitnessN_le_max B m (slotIdx % (B - 1)))]
  rw [runVocabEpochStep_cast_add hS hB0 hS_eq s z,
    runVocabEpochStep_slot_idle hS hk hB hm hB0 hslot _
      (vocabWitnessNMax B m - vocabWitnessN B m (slotIdx % (B - 1) + 1))
      (vocabWitnessN B m (slotIdx % (B - 1) + 1)) le_rfl
      (Nat.add_sub_cancel' (vocabWitnessN_le_max B m (slotIdx % (B - 1)))).le,
    runVocabEpochStep_slot_active hS hk hB hm hB0 hslot s _ le_rfl (Or.inr (vocabWitnessN_pos hm))]
  funext v i; congr 1
  have hle_slot : vocabWitnessN B m (slotIdx % (B - 1) + 1) * vocabWitnessTrialLen k B m ≤
      vocabWitnessSlotLen k B m := by
    rw [vocabWitnessSlotLen_def]
    exact Nat.mul_le_mul_right _ (vocabWitnessN_le_max B m (slotIdx % (B - 1)))
  have hsl : (fun l : Fin (vocabWitnessN B m (slotIdx % (B - 1) + 1) *
        vocabWitnessTrialLen k B m) ↦ z ⟨l.1, Nat.lt_of_lt_of_le l.2 hle_slot⟩) =
      vocabSliceFin hS z 0
        (vocabWitnessN B m (slotIdx % (B - 1) + 1) * vocabWitnessTrialLen k B m) := by
    funext l; rw [vocabSliceFin_apply hS z l (by have := l.2; omega)]
    exact congrArg z (Fin.ext (Nat.zero_add l.1).symm)
  rw [hsl]

private lemma runVocabEpochStep_slots {S k B m : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 1 ≤ m) (hB0 : 0 < B) (s : VocabRecurrentEstState S k B) :
    ∀ (N : ℕ), 1 ≤ N → N ≤ S ^ k * S * (B - 1) →
      ∀ (z : Fin (N * vocabWitnessSlotLen k B m) → Fin S) (u : Fin k → Fin S) (j : Fin S),
        let w := (runVocabEpochStep S k B m hS hB0 0 s
          (N * vocabWitnessSlotLen k B m) z).working
        (1 ≤ (w u j).1 → ∃ idx < N, idx / (B - 1) = (idxOfPair (u, j)).1 ∧
          idx % (B - 1) + 1 = (w u j).1 ∧
          vocabSlotPasses S k B m hS u j s.lastCtx z idx = true) ∧
        (∀ idx < N, idx / (B - 1) = (idxOfPair (u, j)).1 →
          vocabSlotPasses S k B m hS u j s.lastCtx z idx = true →
          idx % (B - 1) + 1 ≤ (w u j).1)
  | 0, h1, _, _, _, _ => absurd h1 (by omega)
  | N + 1, _, hN, z, u, j => by
    have hSL : 0 < vocabWitnessSlotLen k B m := vocabWitnessSlotLen_pos hk hB hm
    have hN_lt : N < S ^ k * S * (B - 1) := by omega
    have hp_lt : N / (B - 1) < S ^ k * S := slotIdx_div_lt hB hN_lt
    let p := pairByIdx S k (N / (B - 1)) hp_lt
    have hp_iff : (u, j) = p ↔ N / (B - 1) = (idxOfPair (u, j)).1 := by
      constructor
      · intro h; have h1 := congrArg (fun q ↦ (idxOfPair q).1) h
        dsimp [p] at h1; rw [idxOfPair_pairByIdx] at h1; exact h1.symm
      · intro h; rw [← pairByIdx_idxOfPair (u, j)]; dsimp [p]; congr 1; exact h.symm
    have hslot := runVocabEpochStep_slot hS hk hB hm hB0 hN_lt
      (runVocabEpochStep S k B m hS hB0 0 s (N * vocabWitnessSlotLen k B m) (vocabMulPrefix z))
      (vocabMulSuffix z)
    rw [runVocabEpochStep_lastCtx] at hslot
    rw [runVocabEpochStep_mul_succ, zero_add, hslot]
    have hsp_last : (u, j) = p → anyVocabTrialPasses p.1 p.2 m (vocabWitnessW k B m)
          (vocabShiftContextN s.lastCtx (N * vocabWitnessSlotLen k B m) (vocabMulPrefix z))
          (vocabWitnessN B m (N % (B - 1) + 1)) (vocabSliceFin hS (vocabMulSuffix z) 0
            (vocabWitnessN B m (N % (B - 1) + 1) * vocabWitnessTrialLen k B m)) =
          vocabSlotPasses S k B m hS u j s.lastCtx z N := by
      intro hup; rw [← hup]; dsimp [vocabSlotPasses]; congr 1
      · congr 1; funext i
        have hi : 0 + i.1 < (N + 1) * vocabWitnessSlotLen k B m := by
          have := i.2; rw [Nat.succ_mul]; omega
        rw [vocabSliceFin_apply hS z i hi, vocabMulPrefix_apply]
        exact congrArg z (Fin.ext (Nat.zero_add i.1).symm)
      · have hle1 : vocabWitnessN B m (N % (B - 1) + 1) * vocabWitnessTrialLen k B m ≤
            vocabWitnessSlotLen k B m := by
          rw [vocabWitnessSlotLen_def]
          exact Nat.mul_le_mul_right _ (vocabWitnessN_le_max B m (N % (B - 1)))
        exact vocabSliceFin_congr hS (by omega) (by rw [Nat.succ_mul]; omega) fun i ↦ by
          rw [vocabMulSuffix_apply]; exact congrArg z (Fin.ext (by dsimp; omega))
    by_cases hN0 : N = 0
    · subst hN0
      simp only [zero_mul, ↓reduceIte]
      refine ⟨fun h1 ↦ ?_, fun idx hidx hdiv hpass ↦ ?_⟩
      · split_ifs at h1 with hc
        · refine ⟨0, Nat.zero_lt_one, hp_iff.mp hc.1, ?_, ?_⟩
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          · rw [← hsp_last hc.1]; exact hc.2
        · dsimp only at h1; omega
      · have : idx = 0 := by omega
        subst this; have hup := hp_iff.mpr hdiv; rw [← hsp_last hup] at hpass
        split_ifs with hc
        · exact le_rfl
        · exact absurd ⟨hup, hpass⟩ hc
    · have hne0 : N * vocabWitnessSlotLen k B m ≠ 0 := Nat.mul_ne_zero hN0 hSL.ne'
      simp only [hne0, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ :=
        runVocabEpochStep_slots hS hk hB hm hB0 s N (by omega) (by omega) (vocabMulPrefix z) u j
      have hsp_pref : ∀ idx < N, vocabSlotPasses S k B m hS u j s.lastCtx (vocabMulPrefix z) idx =
          vocabSlotPasses S k B m hS u j s.lastCtx z idx := fun idx hidx ↦ by
        have hle_b : vocabWitnessN B m (idx % (B - 1) + 1) * vocabWitnessTrialLen k B m ≤
            vocabWitnessSlotLen k B m := by
          rw [vocabWitnessSlotLen_def]
          exact Nat.mul_le_mul_right _ (vocabWitnessN_le_max B m (idx % (B - 1)))
        have hle_pre : idx * vocabWitnessSlotLen k B m +
            vocabWitnessN B m (idx % (B - 1) + 1) * vocabWitnessTrialLen k B m ≤
            N * vocabWitnessSlotLen k B m := by
          have := Nat.mul_le_mul_right (vocabWitnessSlotLen k B m) hidx
          rw [Nat.succ_mul] at this; omega
        have hle_full : idx * vocabWitnessSlotLen k B m +
            vocabWitnessN B m (idx % (B - 1) + 1) * vocabWitnessTrialLen k B m ≤
            (N + 1) * vocabWitnessSlotLen k B m := by
          have := Nat.mul_le_mul_right (vocabWitnessSlotLen k B m) (by omega : idx + 1 ≤ N + 1)
          rw [Nat.succ_mul] at this; omega
        refine vocabSlotPasses_congr hS rfl hle_pre hle_full ?_ (fun _ ↦ rfl)
        congr 1; refine vocabSliceFin_congr hS ?_ ?_ (fun _ ↦ rfl)
        · have := Nat.mul_le_mul_right (vocabWitnessSlotLen k B m) hidx.le; omega
        · have := Nat.mul_le_mul_right (vocabWitnessSlotLen k B m) (by omega : idx ≤ N + 1); omega
      refine ⟨fun h1 ↦ ?_, fun idx hidx hdiv hpass ↦ ?_⟩
      · split_ifs at h1 with hc
        · refine ⟨N, Nat.lt_succ_self N, hp_iff.mp hc.1, ?_, ?_⟩
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          · rw [← hsp_last hc.1]; exact hc.2
        · obtain ⟨idx, hidx, hdiv, heq, hp_tr⟩ := ih1 h1
          refine ⟨idx, Nat.lt_succ_of_lt hidx, hdiv, ?_, (hsp_pref idx hidx) ▸ hp_tr⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]; exact heq
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · have hle := ih2 idx hlt hdiv ((hsp_pref idx hlt).symm ▸ hpass)
          split_ifs with hc
          · have hdivN := hp_iff.mp hc.1
            have h1 := Nat.div_add_mod idx (B - 1); have h2 := Nat.div_add_mod N (B - 1)
            have hmod : idx % (B - 1) < N % (B - 1) := by rw [hdiv, ← hdivN] at h1; omega
            dsimp; omega
          · exact hle
        · have hup := hp_iff.mpr hdiv; rw [← hsp_last hup] at hpass
          split_ifs with hc
          · exact le_rfl
          · exact absurd ⟨hup, hpass⟩ hc

/-- Deterministic trace theorem characterizing `s_end.committed u j` at the end of epoch
`m ≥ 1` via `anyVocabTrialPasses` in the exact linear slot `(u, j, b)`. -/
theorem runVocabRecurrent_vocabEpoch_committed_spec {S k B m : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    (hB : 3 ≤ B) (hm : 1 ≤ m) (hB0 : 0 < B)
    (x : Fin (vocabEpochStart S k B (m + 1)) → Fin S) (u : Fin k → Fin S) (j : Fin S) :
    let s_end := runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0)
      (vocabEpochStart S k B (m + 1)) x
    (1 ≤ (s_end.committed u j).1 → ∃ (b : Fin (B - 1)), b.1 + 1 = (s_end.committed u j).1 ∧
      let a := vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1
      have hka : k ≤ a := by
        have := (vocabEpochStart_strictMono hS hk hB).monotone hm
        rw [vocabEpochStart_one] at this; omega
      anyVocabTrialPasses u j m (vocabWitnessW k B m)
        (vocabLastContext S k a hka (fun i : Fin a ↦ x ⟨i.1,
          lt_of_lt_of_le i.2 (by
            have hslot := vocabSlotInEpoch_le (S := S) (k := k) (B := B) hm u j b
            have he := vocabEpochStart_succ S k B m; omega)⟩))
        (vocabWitnessN B m (b.1 + 1))
        (fun i ↦ x ⟨a + i.1, by
          have hslot := vocabSlotInEpoch_le (S := S) (k := k) (B := B) hm u j b
          have he := vocabEpochStart_succ S k B m; have hi := i.2
          have htr : vocabWitnessN B m (b.1 + 1) * (m * vocabWitnessW k B m) =
              vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m := rfl
          omega⟩) = true) ∧
    (∀ b : Fin (B - 1),
      let a := vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1
      have hka : k ≤ a := by
        have := (vocabEpochStart_strictMono hS hk hB).monotone hm
        rw [vocabEpochStart_one] at this; omega
      anyVocabTrialPasses u j m (vocabWitnessW k B m)
        (vocabLastContext S k a hka (fun i : Fin a ↦ x ⟨i.1,
          lt_of_lt_of_le i.2 (by
            have hslot := vocabSlotInEpoch_le (S := S) (k := k) (B := B) hm u j b
            have he := vocabEpochStart_succ S k B m; omega)⟩))
        (vocabWitnessN B m (b.1 + 1))
        (fun i ↦ x ⟨a + i.1, by
          have hslot := vocabSlotInEpoch_le (S := S) (k := k) (B := B) hm u j b
          have he := vocabEpochStart_succ S k B m; have hi := i.2
          have htr : vocabWitnessN B m (b.1 + 1) * (m * vocabWitnessW k B m) =
              vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m := rfl
          omega⟩) = true → b.1 + 1 ≤ (s_end.committed u j).1) := by
  dsimp only
  have hE_def : vocabWitnessEpochLen S k B m =
      (S ^ k * S * (B - 1)) * vocabWitnessSlotLen k B m := vocabWitnessEpochLen_eq hm
  have he_eq : vocabEpochStart S k B (m + 1) =
      vocabEpochStart S k B m + vocabWitnessEpochLen S k B m := vocabEpochStart_succ S k B m
  let xPre : Fin (vocabEpochStart S k B m) → Fin S := fun i ↦ x ⟨i.1, by omega⟩
  let xEp : Fin ((S ^ k * S * (B - 1)) * vocabWitnessSlotLen k B m) → Fin S :=
    fun l ↦ x ⟨vocabEpochStart S k B m + l.1, by omega⟩
  let sPre := runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0)
    (vocabEpochStart S k B m) xPre
  have hrf := runVocabRecurrentFrom_vocabWitnessH_eq_runVocabEpochStep hS hk hB hm hB0 sPre
    (vocabWitnessEpochLen S k B m) 0
    (fun l ↦ x (Fin.cast he_eq.symm ⟨vocabEpochStart S k B m + l.1, by omega⟩)) (by omega)
  rw [Nat.add_zero] at hrf
  have hs_end_eq : runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0)
        (vocabEpochStart S k B (m + 1)) x =
      runVocabEpochStep S k B m hS hB0 0 sPre
        ((S ^ k * S * (B - 1)) * vocabWitnessSlotLen k B m) xEp := by
    rw [runVocabRecurrent_cast_vocabWitnessH hS hB0 he_eq x, runVocabRecurrent_add]
    change runVocabRecurrentFrom (vocabWitnessH S k B hS hB0) sPre (vocabEpochStart S k B m)
      (vocabWitnessEpochLen S k B m) _ = _
    rw [hrf, runVocabEpochStep_cast hS hB0 0 sPre hE_def]; rfl
  have hcomm_eq :
      (runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0)
        (vocabEpochStart S k B (m + 1)) x).committed =
      (runVocabEpochStep S k B m hS hB0 0 sPre
        ((S ^ k * S * (B - 1)) * vocabWitnessSlotLen k B m) xEp).working := by
    rw [hs_end_eq]
    exact runVocabEpochStep_committed_end hS hB0 _ 0 sPre xEp
      (by rw [← hE_def]; exact vocabWitnessEpochLen_pos hS hk hB m) (by rw [zero_add, hE_def])
  have hTot : 1 ≤ S ^ k * S * (B - 1) := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hS) hS) (by omega)
  obtain ⟨hwk1, hwk2⟩ := runVocabEpochStep_slots hS hk hB hm hB0 sPre (S ^ k * S * (B - 1))
    hTot le_rfl xEp u j
  have hkm : k ≤ vocabEpochStart S k B m := by
    have := (vocabEpochStart_strictMono hS hk hB).monotone hm
    rw [vocabEpochStart_one] at this; exact this
  have hsp_eq : ∀ (b : Fin (B - 1))
      (hka : k ≤ vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1)
      (hle1 : ∀ i : Fin (vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1),
        i.1 < vocabEpochStart S k B (m + 1))
      (hle2 : ∀ i : Fin (vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m),
        vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1 + i.1 <
          vocabEpochStart S k B (m + 1)),
      vocabSlotPasses S k B m hS u j sPre.lastCtx xEp (vocabSlotIdx S k B u j b.1) =
        anyVocabTrialPasses u j m (vocabWitnessW k B m)
          (vocabLastContext S k (vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1) hka
            (fun i ↦ x ⟨i.1, hle1 i⟩))
          (vocabWitnessN B m (b.1 + 1))
          (fun i ↦ x ⟨vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1 + i.1,
            hle2 i⟩) := by
    intro b hka hle1 hle2; dsimp [vocabSlotPasses]
    have hslot := vocabSlotInEpoch_le (S := S) (k := k) (B := B) hm u j b
    have hslot' : vocabSlotOffset S k B m u j b.1 +
        vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m ≤
        (S ^ k * S * (B - 1)) * vocabWitnessSlotLen k B m := by rwa [← hE_def]
    have hmod_b : vocabSlotIdx S k B u j b.1 % (B - 1) = b.1 := by
      rw [vocabSlotIdx_def, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
    have hctx : vocabShiftContextN sPre.lastCtx (vocabSlotOffset S k B m u j b.1)
          (vocabSliceFin hS xEp 0 (vocabSlotOffset S k B m u j b.1)) =
        vocabLastContext S k (vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1) hka
          (fun i ↦ x ⟨i.1, hle1 i⟩) := by
      rw [runVocabRecurrent_vocabWitnessH_lastCtx_ge hS hkm hB0 xPre,
        vocabShiftContextN_lastContext]
      congr 1; funext i; rw [vocabAppendSeq_apply]; split_ifs with hi
      · rfl
      · rw [vocabSliceFin_apply hS xEp ⟨i.1 - vocabEpochStart S k B m, by omega⟩
          (by have := i.2; omega)]
        exact congrArg x (Fin.ext (by dsimp; omega))
    rw [show vocabSlotIdx S k B u j b.1 * vocabWitnessSlotLen k B m =
        vocabSlotOffset S k B m u j b.1 from rfl, hctx]
    exact anyVocabTrialPasses_congr_N hmod_b u _ j _ _ fun i ↦ by
      have hi2 : i.1 < vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m := by
        simpa only [hmod_b] using i.2
      rw [vocabSliceFin_apply hS xEp i (by omega)]
      dsimp only [xEp]; exact congrArg x (Fin.ext (by simp [Fin.val_cast]; omega))
  rw [hcomm_eq]; refine ⟨fun h1 ↦ ?_, fun b hpass ↦ ?_⟩
  · obtain ⟨idx, hidx, hdiv, heq, hp_tr⟩ := hwk1 h1
    let b : Fin (B - 1) := ⟨idx % (B - 1), Nat.mod_lt idx (by omega)⟩
    have hidx_eq : vocabSlotIdx S k B u j b.1 = idx := by
      rw [vocabSlotIdx_def, ← hdiv, mul_comm]; exact Nat.div_add_mod idx (B - 1)
    refine ⟨b, heq, ?_⟩; rw [← hsp_eq b _ _ _, hidx_eq]; exact hp_tr
  · have hidx_lt : vocabSlotIdx S k B u j b.1 < S ^ k * S * (B - 1) := by
      rw [vocabSlotIdx_def]
      have hmul : ((idxOfPair (u, j)).1 + 1) * (B - 1) ≤ S ^ k * S * (B - 1) :=
        Nat.mul_le_mul_right _ (idxOfPair (u, j)).2
      rw [Nat.succ_mul] at hmul; have := b.2; omega
    have hdiv : vocabSlotIdx S k B u j b.1 / (B - 1) = (idxOfPair (u, j)).1 := by
      rw [vocabSlotIdx_def, add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt b.2, zero_add]
    have hmod : vocabSlotIdx S k B u j b.1 % (B - 1) = b.1 := by
      rw [vocabSlotIdx_def, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
    have hle := hwk2 (vocabSlotIdx S k B u j b.1) hidx_lt hdiv (by rw [hsp_eq b _ _ _]; exact hpass)
    rwa [hmod] at hle

end Papers.arxiv_2502_10178

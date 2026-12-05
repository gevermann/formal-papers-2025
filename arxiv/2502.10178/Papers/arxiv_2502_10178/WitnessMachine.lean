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

public import Papers.arxiv_2502_10178.WitnessBlocks

/-!
# Finite-State Epoch Estimator Machine and Schedule

Defines the finite-state recurrent witness state `RecurrentEstState`, initial state `witnessS₀`,
epoch schedule parameters (`witnessM`, `witnessW`, `witnessN`, `witnessNMax`, `witnessTrialLen`,
`witnessSlotLen`, `witnessCtxSpan`, `witnessEpochLen`, `epochStart`, `epochIndex`), transition
`witnessH`, and readout `witnessG`, along with basic schedule monotonicity and step-coordinate
identities.
-/

public section

namespace Papers.arxiv_2502_10178

/-! ### Finite-state epoch estimator machine and schedule -/

/-- State of the finite-state time-varying recurrent witness for order-`k` chains on `B` bins. -/
structure RecurrentEstState (k B : ℕ) where
  /-- Most recent `k`-bit context window. -/
  lastCtx : Fin k → Bool
  /-- Committed bin index estimates (frozen within each epoch). -/
  committed : (Fin k → Bool) → Fin B
  /-- Working bin index estimates updated during the current epoch. -/
  working : (Fin k → Bool) → Fin B
  /-- Current first-visit probe automaton phase. -/
  phase : ProbeState
  /-- Running streak indicator for the current trial. -/
  streakOk : Bool
  deriving DecidableEq

/-- Equivalence decomposing `RecurrentEstState k B` into basic finite product components. -/
def recurrentEstStateEquiv (k B : ℕ) :
    RecurrentEstState k B ≃
      (Fin k → Bool) × ((Fin k → Bool) → Fin B) × ((Fin k → Bool) → Fin B) × ProbeState × Bool where
  toFun s := (s.lastCtx, s.committed, s.working, s.phase, s.streakOk)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Initial recurrent witness state with zero context, zero bin estimates, and waiting probe. -/
def witnessS₀ (k B : ℕ) (hB : 0 < B) : RecurrentEstState k B :=
  ⟨fun _ ↦ false, fun _ ↦ ⟨0, hB⟩, fun _ ↦ ⟨0, hB⟩, .waiting, true⟩

/-- Equation lemma for `(witnessS₀ k B hB).lastCtx`. -/
@[simp] lemma witnessS₀_lastCtx (k B : ℕ) (hB : 0 < B) :
    (witnessS₀ k B hB).lastCtx = fun _ ↦ false := by rfl

/-- Number of length-`(k + 1)` probe windows per trial block in epoch `m`. -/
def witnessM (k B m : ℕ) : ℕ := 4 * B * (m + 10) ^ (k + 1)

/-- Definitional equation for `witnessM`. -/
lemma witnessM_def (k B m : ℕ) : witnessM k B m = 4 * B * (m + 10) ^ (k + 1) := by rfl

/-- Bit length of one probe block in epoch `m`. -/
abbrev witnessW (k B m : ℕ) : ℕ := witnessM k B m * (k + 1)

/-- Number of trials allocated to bin threshold `j` in epoch `m`. -/
def witnessN (B m j : ℕ) : ℕ := m * (((2 * B) ^ m) / ((2 * j + 1) ^ m) + 1)

/-- Definitional equation for `witnessN`. -/
lemma witnessN_def (B m j : ℕ) :
    witnessN B m j = m * (((2 * B) ^ m) / ((2 * j + 1) ^ m) + 1) := by rfl

/-- Maximum trial count per slot in epoch `m`. -/
def witnessNMax (B m : ℕ) : ℕ := witnessN B m 1

/-- Definitional equation for `witnessNMax`. -/
lemma witnessNMax_def (B m : ℕ) : witnessNMax B m = witnessN B m 1 := by rfl

/-- Bit length of a single streak trial of `m` probe blocks in epoch `m`. -/
abbrev witnessTrialLen (k B m : ℕ) : ℕ := m * witnessW k B m

/-- Bit length of one threshold slot in epoch `m`. -/
def witnessSlotLen (k B m : ℕ) : ℕ := witnessNMax B m * witnessTrialLen k B m

/-- Definitional equation for `witnessSlotLen`. -/
lemma witnessSlotLen_def (k B m : ℕ) :
    witnessSlotLen k B m = witnessNMax B m * witnessTrialLen k B m := by rfl

/-- Bit length spanned by one context across all `B - 1` threshold slots in epoch `m`. -/
def witnessCtxSpan (k B m : ℕ) : ℕ := (B - 1) * witnessSlotLen k B m

/-- Definitional equation for `witnessCtxSpan`. -/
lemma witnessCtxSpan_def (k B m : ℕ) :
    witnessCtxSpan k B m = (B - 1) * witnessSlotLen k B m := by rfl

/-- Bit length of epoch `m`. -/
def witnessEpochLen (k B : ℕ) : ℕ → ℕ
  | 0 => k
  | m => (2 ^ k) * witnessCtxSpan k B m

/-- Epoch-`0` length equals `k`. -/
@[simp] lemma witnessEpochLen_zero (k B : ℕ) : witnessEpochLen k B 0 = k := by rfl

/-- Positive epoch length identity. -/
lemma witnessEpochLen_eq {k B m : ℕ} (hm : 1 ≤ m) :
    witnessEpochLen k B m = 2 ^ k * witnessCtxSpan k B m := by
  cases m with | zero => omega | succ _ => rfl

/-- Starting time step of epoch `m`. -/
def epochStart (k B : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => epochStart k B m + witnessEpochLen k B m

/-- Base case of `epochStart`. -/
@[simp] lemma epochStart_zero (k B : ℕ) : epochStart k B 0 = 0 := by rfl

/-- Successor step of `epochStart`. -/
lemma epochStart_succ (k B m : ℕ) :
    epochStart k B (m + 1) = epochStart k B m + witnessEpochLen k B m := by rfl

/-- Epoch `1` starts at time `k`. -/
@[simp] lemma epochStart_one (k B : ℕ) : epochStart k B 1 = k := by
  simp [epochStart, witnessEpochLen]

private def epochIndexUp (k B t : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if t < epochStart k B (m + 1) then m else epochIndexUp k B t fuel (m + 1)

/-- Index of the epoch containing time step `t`. -/
def epochIndex (k B t : ℕ) : ℕ := epochIndexUp k B t (t + 1) 0

/-- Probe block length is at least `2` when `1 ≤ k` and `3 ≤ B`. -/
lemma witnessW_ge_two {k B : ℕ} (m : ℕ) (hk : 1 ≤ k) (hB : 3 ≤ B) :
    2 ≤ witnessW k B m := by
  have h1 : 1 ≤ witnessM k B m := by
    rw [witnessM_def]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  dsimp [witnessW]; nlinarith

/-- Trial count `witnessN B m j` is positive whenever `1 ≤ m`. -/
lemma witnessN_pos {B m j : ℕ} (hm : 1 ≤ m) : 1 ≤ witnessN B m j := by
  rw [witnessN_def]; exact Nat.mul_pos hm (Nat.succ_pos _)

/-- Epoch length is positive for every `m` when `1 ≤ k` and `3 ≤ B`. -/
lemma witnessEpochLen_pos {k B : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) :
    ∀ m, 1 ≤ witnessEpochLen k B m
  | 0 => hk
  | m + 1 => by
    have hW := witnessW_ge_two (m + 1) hk hB
    have hN := witnessN_pos (B := B) (j := 1) (by omega : 1 ≤ m + 1)
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hT : 1 ≤ witnessTrialLen k B (m + 1) := by dsimp [witnessTrialLen]; nlinarith
    have hS : 1 ≤ witnessSlotLen k B (m + 1) := by
      rw [witnessSlotLen_def]; exact Nat.mul_pos hN hT
    have hC : 1 ≤ witnessCtxSpan k B (m + 1) := by
      rw [witnessCtxSpan_def]; exact Nat.mul_pos (by omega) hS
    rw [witnessEpochLen_eq (by omega)]; exact Nat.mul_pos h2k hC

/-- `epochStart k B` is strictly monotone when `1 ≤ k` and `3 ≤ B`. -/
lemma epochStart_strictMono {k B : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) :
    StrictMono (epochStart k B) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have := witnessEpochLen_pos hk hB m; rw [epochStart_succ]; omega

private lemma self_le_epochStart {k B : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) :
    ∀ m, m ≤ epochStart k B m
  | 0 => le_rfl
  | m + 1 => by
    have := self_le_epochStart hk hB m; have := witnessEpochLen_pos hk hB m
    rw [epochStart_succ]; omega

private lemma epochIndexUp_spec {k B : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) :
    ∀ (fuel m t : ℕ), epochStart k B m ≤ t → t < epochStart k B (m + fuel + 1) →
      epochStart k B (epochIndexUp k B t fuel m) ≤ t ∧
        t < epochStart k B (epochIndexUp k B t fuel m + 1)
  | 0, m, t, hlo, hhi => ⟨hlo, hhi⟩
  | fuel + 1, m, t, hlo, hhi => by
    dsimp [epochIndexUp]; split_ifs with hlt
    · exact ⟨hlo, hlt⟩
    · exact epochIndexUp_spec hk hB fuel (m + 1) t (not_lt.mp hlt)
        (by rwa [show (m + 1) + fuel + 1 = m + (fuel + 1) + 1 by omega])

/-- Characterization of `epochIndex k B t` as the unique epoch interval containing `t`. -/
lemma epochIndex_spec {k B : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) (t : ℕ) :
    epochStart k B (epochIndex k B t) ≤ t ∧ t < epochStart k B (epochIndex k B t + 1) :=
  epochIndexUp_spec hk hB (t + 1) 0 t (Nat.zero_le t)
    (lt_of_lt_of_le (by omega) (self_le_epochStart hk hB (0 + (t + 1) + 1)))

/-- Unique identification of `epochIndex k B t` from interval membership. -/
lemma epochIndex_eq_of_mem {k B : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) {t m : ℕ}
    (hlo : epochStart k B m ≤ t) (hhi : t < epochStart k B (m + 1)) : epochIndex k B t = m := by
  have hsm := epochStart_strictMono hk hB
  have ⟨h1, h2⟩ := epochIndex_spec hk hB t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hsm.monotone (Nat.succ_le_of_lt hlt); rw [Nat.succ_eq_add_one] at this; omega
  · have := hsm.monotone (Nat.succ_le_of_lt hlt); rw [Nat.succ_eq_add_one] at this; omega

/-- Single-step transition inside epoch `m` at offset `r`. -/
noncomputable def epochStep (k B m r : ℕ) (hB : 0 < B)
    (s : RecurrentEstState k B) (b : Bool) : RecurrentEstState k B :=
  let outCtx := shiftContext s.lastCtx b
  let W := witnessW k B m
  let trialLen := witnessTrialLen k B m
  let slotLen := witnessSlotLen k B m
  let ctxSpan := witnessCtxSpan k B m
  let ctxIdx := r / ctxSpan
  let remCtx := r % ctxSpan
  let binOff := remCtx / slotLen
  let remSlot := remCtx % slotLen
  let trialIdx := remSlot / trialLen
  let inTrial := remSlot % trialLen
  let inBlock := inTrial % W
  let u : Fin k → Bool :=
    if hu : ctxIdx < Fintype.card (Fin k → Bool) then
      (Fintype.equivFin (Fin k → Bool)).symm ⟨ctxIdx, hu⟩
    else fun _ ↦ false
  let startPhase := if inBlock = 0 then .waiting else s.phase
  let outPhase := (probeStep u (s.lastCtx, startPhase) b).2
  let baseStreak := if inTrial = 0 then true else s.streakOk
  let outStreak := if inBlock + 1 = W then baseStreak && decide (outPhase = .saw1) else baseStreak
  let baseWorking := if r = 0 then (fun _ ↦ ⟨0, hB⟩) else s.working
  let active := trialIdx < witnessN B m (binOff + 1)
  let jVal : Fin B := ⟨min (binOff + 1) (B - 1), by omega⟩
  let outWorking :=
    if inTrial + 1 = trialLen ∧ active ∧ outStreak then
      fun v ↦ if v = u then jVal else baseWorking v
    else baseWorking
  let outCommitted := if r + 1 = witnessEpochLen k B m then outWorking else s.committed
  { lastCtx := outCtx, committed := outCommitted, working := outWorking,
    phase := outPhase, streakOk := outStreak }

/-- Definitional equation for `epochStep`. -/
lemma epochStep_def (k B m r : ℕ) (hB : 0 < B) (s : RecurrentEstState k B) (b : Bool) :
    epochStep k B m r hB s b =
      (let outCtx := shiftContext s.lastCtx b
      let W := witnessW k B m
      let trialLen := witnessTrialLen k B m
      let slotLen := witnessSlotLen k B m
      let ctxSpan := witnessCtxSpan k B m
      let ctxIdx := r / ctxSpan
      let remCtx := r % ctxSpan
      let binOff := remCtx / slotLen
      let remSlot := remCtx % slotLen
      let trialIdx := remSlot / trialLen
      let inTrial := remSlot % trialLen
      let inBlock := inTrial % W
      let u : Fin k → Bool :=
        if hu : ctxIdx < Fintype.card (Fin k → Bool) then
          (Fintype.equivFin (Fin k → Bool)).symm ⟨ctxIdx, hu⟩
        else fun _ ↦ false
      let startPhase := if inBlock = 0 then .waiting else s.phase
      let outPhase := (probeStep u (s.lastCtx, startPhase) b).2
      let baseStreak := if inTrial = 0 then true else s.streakOk
      let outStreak :=
        if inBlock + 1 = W then baseStreak && decide (outPhase = .saw1) else baseStreak
      let baseWorking := if r = 0 then (fun _ ↦ ⟨0, hB⟩) else s.working
      let active := trialIdx < witnessN B m (binOff + 1)
      let jVal : Fin B := ⟨min (binOff + 1) (B - 1), by omega⟩
      let outWorking :=
        if inTrial + 1 = trialLen ∧ active ∧ outStreak then
          fun v ↦ if v = u then jVal else baseWorking v
        else baseWorking
      let outCommitted := if r + 1 = witnessEpochLen k B m then outWorking else s.committed
      { lastCtx := outCtx, committed := outCommitted, working := outWorking,
        phase := outPhase, streakOk := outStreak }) := by rfl

/-- Time-varying transition function `witnessH` of the finite-state recurrent estimator. -/
noncomputable def witnessH (k B : ℕ) (hB : 0 < B) (t : ℕ)
    (s : RecurrentEstState k B) (b : Bool) : RecurrentEstState k B :=
  let m := epochIndex k B t
  if m = 0 then { s with lastCtx := shiftContext s.lastCtx b }
  else epochStep k B m (t - epochStart k B m) hB s b

/-- Definitional equation for `witnessH`. -/
lemma witnessH_def (k B : ℕ) (hB : 0 < B) (t : ℕ) (s : RecurrentEstState k B) (b : Bool) :
    witnessH k B hB t s b =
      (let m := epochIndex k B t
      if m = 0 then { s with lastCtx := shiftContext s.lastCtx b }
      else epochStep k B m (t - epochStart k B m) hB s b) := by rfl

/-- Prediction readout `witnessG` returning the committed bin midpoint for `s.lastCtx`. -/
noncomputable def witnessG (k B : ℕ) (_t : ℕ) (s : RecurrentEstState k B) : ℝ :=
  ((s.committed s.lastCtx : ℕ) + 1 : ℝ) / (B : ℝ)

/-- Definitional equation for `witnessG`. -/
lemma witnessG_def (k B t : ℕ) (s : RecurrentEstState k B) :
    witnessG k B t s = ((s.committed s.lastCtx : ℕ) + 1 : ℝ) / (B : ℝ) := by rfl

/-- Starting offset of threshold slot `b` for context index `c` within epoch `m`. -/
def slotOffset (k B m c b : ℕ) : ℕ :=
  c * witnessCtxSpan k B m + b * witnessSlotLen k B m

/-- Definitional equation for `slotOffset`. -/
lemma slotOffset_def (k B m c b : ℕ) :
    slotOffset k B m c b = c * witnessCtxSpan k B m + b * witnessSlotLen k B m := by rfl

/-- The `c`-th `k`-bit context in the canonical enumeration `Fintype.equivFin`. -/
noncomputable def ctxByIdx (k c : ℕ) (hc : c < 2 ^ k) : Fin k → Bool :=
  (Fintype.equivFin (Fin k → Bool)).symm ⟨c, by simpa [Fintype.card_fun] using hc⟩

/-- Injectivity of `ctxByIdx`. -/
lemma ctxByIdx_ne {k c₁ c₂ : ℕ} (h1 : c₁ < 2 ^ k) (h2 : c₂ < 2 ^ k) (hne : c₁ ≠ c₂) :
    ctxByIdx k c₁ h1 ≠ ctxByIdx k c₂ h2 := fun heq ↦ by
  have := congrArg (Fintype.equivFin (Fin k → Bool)) heq
  simp only [ctxByIdx, Equiv.apply_symm_apply, Fin.mk.injEq] at this
  exact hne this

/-- Inverting `Fintype.equivFin` via `ctxByIdx`. -/
@[simp] lemma ctxByIdx_equivFin (k : ℕ) (u : Fin k → Bool)
    (hc : (Fintype.equivFin (Fin k → Bool) u).1 < 2 ^ k) :
    ctxByIdx k (Fintype.equivFin (Fin k → Bool) u).1 hc = u := by
  dsimp only [ctxByIdx]
  exact (Fintype.equivFin (Fin k → Bool)).left_inv u

/-- Every threshold slot's active trial count is bounded by `witnessNMax B m`. -/
lemma witnessN_le_max (B m j : ℕ) : witnessN B m (j + 1) ≤ witnessNMax B m := by
  rw [witnessNMax_def, witnessN_def, witnessN_def]
  exact Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.div_le_div_left
    (Nat.pow_le_pow_left (by omega : 2 * 1 + 1 ≤ 2 * (j + 1) + 1) m) (by positivity)))

/-- Slot length is positive whenever `1 ≤ k`, `3 ≤ B`, and `1 ≤ m`. -/
lemma witnessSlotLen_pos {k B m : ℕ} (hk : 1 ≤ k) (hB : 3 ≤ B) (hm : 1 ≤ m) :
    0 < witnessSlotLen k B m := by
  have hW := witnessW_ge_two m hk hB
  have hT : 0 < witnessTrialLen k B m := Nat.mul_pos hm (by omega)
  rw [witnessSlotLen_def]; exact Nat.mul_pos (witnessN_pos hm) hT

/-- Starting offset of slot `(c', j)` is bounded by `c * witnessCtxSpan` whenever `c' < c`. -/
lemma slot_off_le {k B m c' j c : ℕ} (hj : j < B - 1) (hc' : c' < c) :
    slotOffset k B m c' j ≤ c * witnessCtxSpan k B m := by
  have h1 : j * witnessSlotLen k B m ≤ (B - 1) * witnessSlotLen k B m :=
    Nat.mul_le_mul_right _ hj.le
  have h2 : (c' + 1) * witnessCtxSpan k B m ≤ c * witnessCtxSpan k B m := Nat.mul_le_mul_right _ hc'
  rw [slotOffset_def, witnessCtxSpan_def] at *; nlinarith

/-- Active prefix of slot `(c', j)` fits inside `c * witnessCtxSpan` whenever `c' < c`. -/
lemma slot_act_le {k B m c' j c : ℕ} (hj : j < B - 1) (hc' : c' < c) :
    slotOffset k B m c' j + witnessN B m (j + 1) * witnessTrialLen k B m ≤
      c * witnessCtxSpan k B m := by
  have h1 : j * witnessSlotLen k B m + witnessSlotLen k B m ≤ witnessCtxSpan k B m := by
    rw [← Nat.succ_mul, witnessCtxSpan_def]; exact Nat.mul_le_mul_right _ hj
  have h2 : (c' + 1) * witnessCtxSpan k B m ≤ c * witnessCtxSpan k B m := Nat.mul_le_mul_right _ hc'
  have h3 : witnessN B m (j + 1) * witnessTrialLen k B m ≤ witnessSlotLen k B m := by
    rw [witnessSlotLen_def]; exact Nat.mul_le_mul_right _ (witnessN_le_max B m j)
  rw [slotOffset_def]; nlinarith

private lemma epochStep_coords {k B m c b q blk j : ℕ} (hB : 3 ≤ B) (hm : 1 ≤ m)
    (hc : c < 2 ^ k) (hb : b < B - 1) (hq : q < witnessNMax B m) (hblk : blk < m)
    (hj : j < witnessW k B m) :
    let r := slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m + j
    r < witnessEpochLen k B m ∧ r / witnessCtxSpan k B m = c ∧
      (r % witnessCtxSpan k B m) / witnessSlotLen k B m = b ∧
      ((r % witnessCtxSpan k B m) % witnessSlotLen k B m) / witnessTrialLen k B m = q ∧
      ((r % witnessCtxSpan k B m) % witnessSlotLen k B m) % witnessTrialLen k B m =
        blk * witnessW k B m + j ∧
      (((r % witnessCtxSpan k B m) % witnessSlotLen k B m) % witnessTrialLen k B m) %
        witnessW k B m = j := by
  set W := witnessW k B m; set T := witnessTrialLen k B m
  set S := witnessSlotLen k B m; set C := witnessCtxSpan k B m
  have hM_pos : 0 < witnessM k B m := by
    rw [witnessM_def]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hW_pos : 0 < W := Nat.mul_pos hM_pos (by omega)
  have hT_pos : 0 < T := Nat.mul_pos hm hW_pos
  have hS_pos : 0 < S := by
    rw [show S = witnessNMax B m * T from witnessSlotLen_def k B m]
    exact Nat.mul_pos (witnessN_pos hm) hT_pos
  have hC_pos : 0 < C := by
    rw [show C = (B - 1) * S from witnessCtxSpan_def k B m]
    exact Nat.mul_pos (by omega) hS_pos
  have hrem_q : blk * W + j < T := by
    have := Nat.mul_le_mul_right W hblk; rw [Nat.succ_mul] at this; change _ < m * W; omega
  have hrem_b : q * T + (blk * W + j) < S := by
    have := Nat.mul_le_mul_right T hq; rw [Nat.succ_mul] at this
    rw [show S = witnessNMax B m * T from witnessSlotLen_def k B m]; omega
  have hrem_c : b * S + (q * T + (blk * W + j)) < C := by
    have := Nat.mul_le_mul_right S hb; rw [Nat.succ_mul] at this
    rw [show C = (B - 1) * S from witnessCtxSpan_def k B m]; omega
  have hr_lt : slotOffset k B m c b + q * T + blk * W + j < witnessEpochLen k B m := by
    have hle := Nat.mul_le_mul_right C hc; rw [Nat.succ_mul] at hle
    have hso : slotOffset k B m c b = c * C + b * S := slotOffset_def k B m c b
    rw [witnessEpochLen_eq hm, hso]
    change _ < 2 ^ k * C; omega
  have hr_eq : slotOffset k B m c b + q * T + blk * W + j =
      (b * S + (q * T + (blk * W + j))) + c * C := by
    rw [slotOffset_def]; ring
  have h1 : (slotOffset k B m c b + q * T + blk * W + j) / C = c ∧
      (slotOffset k B m c b + q * T + blk * W + j) % C = b * S + (q * T + (blk * W + j)) := by
    rw [hr_eq, Nat.add_mul_div_right _ _ hC_pos, Nat.div_eq_of_lt hrem_c, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_c]; exact ⟨rfl, rfl⟩
  have h2 : (slotOffset k B m c b + q * T + blk * W + j) % C / S = b ∧
      (slotOffset k B m c b + q * T + blk * W + j) % C % S = q * T + (blk * W + j) := by
    rw [h1.2, add_comm (b * S), Nat.add_mul_div_right _ _ hS_pos, Nat.div_eq_of_lt hrem_b,
      zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_b]; exact ⟨rfl, rfl⟩
  have h3 : (slotOffset k B m c b + q * T + blk * W + j) % C % S / T = q ∧
      (slotOffset k B m c b + q * T + blk * W + j) % C % S % T = blk * W + j := by
    rw [h2.2, add_comm (q * T), Nat.add_mul_div_right _ _ hT_pos, Nat.div_eq_of_lt hrem_q,
      zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_q]; exact ⟨rfl, rfl⟩
  have h4 : (slotOffset k B m c b + q * T + blk * W + j) % C % S % T % W = j := by
    rw [h3.2, add_comm (blk * W), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  exact ⟨hr_lt, h1.1, h2.1, h3.1, h3.2, h4⟩

/-- Evaluation of `epochStep` at explicit epoch coordinates `(c, b, q, blk, j)`. -/
lemma epochStep_at_coords {k B m c b q blk j : ℕ} (hB : 3 ≤ B) (hm : 1 ≤ m)
    (hB0 : 0 < B) (hc : c < 2 ^ k) (hb : b < B - 1) (hq : q < witnessNMax B m)
    (hblk : blk < m) (hj : j < witnessW k B m) (s : RecurrentEstState k B) (bit : Bool) :
    let r := slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m + j
    let u := ctxByIdx k c hc
    let oP := (probeStep u (s.lastCtx, if j = 0 then .waiting else s.phase) bit).2
    let oS := if j + 1 = witnessW k B m then
      (if blk * witnessW k B m + j = 0 then true else s.streakOk) && decide (oP = .saw1)
      else (if blk * witnessW k B m + j = 0 then true else s.streakOk)
    let bW := if r = 0 then (fun _ ↦ ⟨0, hB0⟩) else s.working
    let oW := if blk * witnessW k B m + j + 1 = witnessTrialLen k B m ∧
        q < witnessN B m (b + 1) ∧ oS = true then
      (fun v ↦ if v = u then ⟨b + 1, by omega⟩ else bW v) else bW
    epochStep k B m r hB0 s bit =
      { lastCtx := shiftContext s.lastCtx bit
        committed := if r + 1 = witnessEpochLen k B m then oW else s.committed
        working := oW, phase := oP, streakOk := oS } := by
  have hco := epochStep_coords hB hm hc hb hq hblk hj
  have hcu : c < Fintype.card (Fin k → Bool) := by simpa [Fintype.card_fun] using hc
  dsimp only [epochStep]
  have hru : (if hu : (slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m +
      j) / witnessCtxSpan k B m < Fintype.card (Fin k → Bool) then
        (Fintype.equivFin (Fin k → Bool)).symm ⟨(slotOffset k B m c b + q * witnessTrialLen k B m +
          blk * witnessW k B m + j) / witnessCtxSpan k B m, hu⟩
      else fun _ ↦ false) = ctxByIdx k c hc := by
    have hlt : (slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m + j) /
        witnessCtxSpan k B m < Fintype.card (Fin k → Bool) := hco.2.1.symm ▸ hcu
    rw [dite_eq_left hlt]
    dsimp only [ctxByIdx]
    congr 1
    exact Fin.ext (by simp [hco.2.1])
  have hjVal : (⟨min ((slotOffset k B m c b + q * witnessTrialLen k B m + blk * witnessW k B m +
        j) % witnessCtxSpan k B m / witnessSlotLen k B m + 1) (B - 1),
      by have := hB0; omega⟩ : Fin B) = ⟨b + 1, by omega⟩ :=
    Fin.ext (by dsimp; rw [hco.2.2.1]; exact min_eq_left (by omega))
  rw [hru, hjVal, hco.2.2.1, hco.2.2.2.1, hco.2.2.2.2.2, hco.2.2.2.2.1]

end Papers.arxiv_2502_10178

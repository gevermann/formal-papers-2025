module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Dexter Kwan, "Quantum
   Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication", arXiv:2510.15721,
   https://arxiv.org/abs/2510.15721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15721.ReductionCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Two-Phase Quantum MvPV Amplification (`twoPhaseVerifyCircuit`)

Given a controlled quantum candidate generator `G` outputting `M *ᵥ v` with probability at least
`p₀ > 0`, `twoPhaseVerifyCircuit` amplifies the success probability to at least `0.99` using:

* Phase 1: `R = ⌈6 / p₀⌉ + 1` independent calls to `G`, producing `R` candidate vectors (at least
  one equals `M *ᵥ v` with probability `≥ 1 - 1 / 400`).
* Phase 2: `600 * R + L` sequential calls to `mvpvStageFromOracle`, where
  `L = ⌈log(400 * R) / log 3⌉ + 1 ≤ 400 * R + 1`. A candidate locks in after `L` consecutive
  accepts and is discarded on any reject.

Using a finite-state supermartingale (bounding false locks by `R * (1 / 3)^L ≤ 1 / 400`) and a
linear progress potential (bounding timeouts before the first good candidate by `1 / 400`), we
prove `outputProb M v (M *ᵥ v) ≥ 0.99` with total matrix query overhead `O(R * n * √m)`,
achieving the sharp `O(1 / p₀)` query complexity without any spurious `log(1 / p₀)` factor.
-/

namespace Papers.arxiv_2510_15721

open scoped BigOperators
open Finset Matrix CtrlCircuit Cslib.Quantum

section TwoPhaseVerify

variable {m n : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]

/-- State of the Phase-2 MvPV verification loop:
`(idx, streak, done, ans)` where `idx ≤ R` is the current candidate index, `streak ≤ L` is the
consecutive-accept counter, `done` indicates whether a candidate has locked in `L` consecutive
accepts, and `ans` is the locked-in candidate. -/
public abbrev Phase2State (R L m : ℕ) (F : Type) :=
  Fin (R + 1) × Fin (L + 1) × Bool × (Fin m → F)

/-- Pure state transition for one MvPV stage outcome `ok : Bool`. -/
@[expose] public def phase2Next {R L : ℕ} (cands : Fin R → (Fin m → F))
    (s : Phase2State R L m F) (ok : Bool) : Phase2State R L m F :=
  if h : s.2.2.1 = false ∧ s.1.val < R then
    if ok then
      if hlock : L ≤ s.2.1.val + 1 then
        ⟨s.1, ⟨L, Nat.lt_succ_self L⟩, true, cands ⟨s.1.val, h.2⟩⟩
      else
        ⟨s.1, ⟨s.2.1.val + 1, by omega⟩, false, s.2.2.2⟩
    else
      ⟨⟨s.1.val + 1, by
        have : s.1.val < R := h.2
        omega⟩, 0, false, s.2.2.2⟩
  else s

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem phase2Next_false {R L : ℕ} (cands : Fin R → (Fin m → F))
    {s : Phase2State R L m F} (hdone : s.2.2.1 = false) (hidx : s.1.val < R) :
    phase2Next cands s false = ⟨⟨s.1.val + 1, by omega⟩, 0, false, s.2.2.2⟩ := by
  simp [phase2Next, hdone, hidx]

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem phase2Next_true_lock {R L : ℕ} (cands : Fin R → (Fin m → F))
    {s : Phase2State R L m F} (hdone : s.2.2.1 = false) (hidx : s.1.val < R)
    (hlock : L ≤ s.2.1.val + 1) :
    phase2Next cands s true = ⟨s.1, ⟨L, Nat.lt_succ_self L⟩, true, cands ⟨s.1.val, hidx⟩⟩ := by
  simp [phase2Next, hdone, hidx, hlock]

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem phase2Next_true_step {R L : ℕ} (cands : Fin R → (Fin m → F))
    {s : Phase2State R L m F} (hdone : s.2.2.1 = false) (hidx : s.1.val < R)
    (hstep : s.2.1.val + 1 < L) :
    phase2Next cands s true = ⟨s.1, ⟨s.2.1.val + 1, by omega⟩, false, s.2.2.2⟩ := by
  have hnot : ¬ (L ≤ s.2.1.val + 1) := by omega
  simp [phase2Next, hdone, hidx, hnot]

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem phase2Next_inactive {R L : ℕ} (cands : Fin R → (Fin m → F))
    {s : Phase2State R L m F} (hnot : ¬ (s.2.2.1 = false ∧ s.1.val < R)) (ok : Bool) :
    phase2Next cands s ok = s := by
  simp [phase2Next, hnot]

/-- Candidate vector tested by `phase2StepCircuit` in state `s`. -/
@[expose] public def phase2Cand {R L : ℕ} (cands : Fin R → (Fin m → F))
    (s : Phase2State R L m F) : Fin m → F :=
  if h : s.2.2.1 = false ∧ s.1.val < R then cands ⟨s.1.val, h.2⟩ else fun _ => 0

omit [Fintype F] [DecidableEq F] in
private theorem phase2Cand_active {R L : ℕ} (cands : Fin R → (Fin m → F))
    {s : Phase2State R L m F} (hdone : s.2.2.1 = false) (hidx : s.1.val < R) :
    phase2Cand cands s = cands ⟨s.1.val, hidx⟩ := by
  simp [phase2Cand, hdone, hidx]

/-- Single step of the Phase-2 MvPV loop as a controlled circuit with fixed oracle schedule
`mvpvStageOracleOps m n`. -/
public noncomputable def phase2StepCircuit (hm : 0 < m) (hn : 0 < n) (R L : ℕ)
    (cands : Fin R → (Fin m → F)) (s : Phase2State R L m F) :
    CtrlCircuit m n F (Phase2State R L m F)
      (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F))
      (mvpvStageOracleOps m n) :=
  let s₀ : Phase2State R L m F := ⟨0, 0, false, fun _ => 0⟩
  (mvpvStageFromOracle hm hn (phase2Cand cands s)).mapOut s₀ (phase2Next cands s)

/-- Operation schedule for `t` steps of Phase 2. -/
@[expose] public def phase2Ops (m n : ℕ) : ℕ → List MvMOracleOp
  | 0 => []
  | t + 1 => phase2Ops m n t ++ mvpvStageOracleOps m n

public theorem phase2Ops_countP_isMatrix (m n t : ℕ) :
    (phase2Ops m n t).countP MvMOracleOp.isMatrix =
      t * (4 * n * (orRange m + orRange m)) := by
  induction t with
  | zero => simp [phase2Ops]
  | succ t ih =>
    rw [phase2Ops, List.countP_append, ih, mvpvStageOracleOps_matrixQueries]
    ring

/-- Workspace type for `t` steps of Phase 2. -/
@[expose] public def Phase2Work (m n : ℕ) (F : Type) (R L : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 =>
    SeqWork m n F (Phase2State R L m F) (Phase2Work m n F R L t)
      (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F))

public instance instFintypePhase2Work (R L : ℕ) :
    ∀ t : ℕ, Fintype (Phase2Work m n F R L t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
    let _ := instFintypePhase2Work R L t
    inferInstanceAs (Fintype
      (SeqWork m n F (Phase2State R L m F) (Phase2Work m n F R L t)
        (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F))))

private def phase2StageWorkZero (hm : 0 < m) (hn : 0 < n) :
    Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F) :=
  have hrange : 0 < orRange m := Nat.mul_pos (by decide) (Nat.succ_pos _)
  ⟨false, ⟨⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => 0, ()⟩,
    ⟨false, ⟨⟨(), ⟨0, hrange⟩⟩, ⟨⟨0, hm⟩, false, ⟨(), ⟨0, hrange⟩⟩⟩⟩, 0⟩⟩⟩

/-- Run `t` sequential steps of the Phase-2 MvPV loop starting from `(0, 0, false, 0)`. -/
public noncomputable def phase2RunCircuit (hm : 0 < m) (hn : 0 < n) (R L : ℕ)
    (cands : Fin R → (Fin m → F)) :
    (t : ℕ) → CtrlCircuit m n F (Phase2State R L m F) (Phase2Work m n F R L t)
      (phase2Ops m n t)
  | 0 => CtrlCircuit.nop hm hn [] ⟨0, 0, false, fun _ => 0⟩
  | t + 1 =>
    let _ : DecidableEq (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      Classical.decEq _
    let b₂₀ : CtrlBasis m n F (Phase2State R L m F)
        (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, ⟨0, 0, false, fun _ => 0⟩,
        phase2StageWorkZero hm hn⟩
    CtrlCircuit.seq b₂₀ (phase2RunCircuit hm hn R L cands t)
      (phase2StepCircuit hm hn R L cands)

/-- Classical Markov-chain distribution of `phase2RunCircuit` at step `t`. -/
private noncomputable def phase2Dist (hm : 0 < m) (hn : 0 < n) (R L : ℕ)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    ℕ → Phase2State R L m F → ℝ
  | 0 => fun s => if s = ⟨0, 0, false, fun _ => 0⟩ then 1 else 0
  | t + 1 => fun s' =>
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s *
        ∑ ok : Bool,
          if phase2Next cands s ok = s' then
            (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok
          else 0

private theorem phase2RunCircuit_outputProb (hm : 0 < m) (hn : 0 < n) (R L : ℕ)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    ∀ (t : ℕ) (s : Phase2State R L m F),
      (phase2RunCircuit hm hn R L cands t).outputProb M v s =
        phase2Dist hm hn R L cands M v t s
  | 0, s => by
    change (CtrlCircuit.nop (F := F) hm hn [] ⟨0, 0, false, fun _ => 0⟩).outputProb M v s = _
    rw [CtrlCircuit.nop_outputProb]
    simp only [phase2Dist]
  | t + 1, s' => by
    let _ : DecidableEq (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      Classical.decEq _
    let b₂₀ : CtrlBasis m n F (Phase2State R L m F)
        (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, ⟨0, 0, false, fun _ => 0⟩,
        phase2StageWorkZero hm hn⟩
    change (CtrlCircuit.seq b₂₀ (phase2RunCircuit hm hn R L cands t)
      (phase2StepCircuit hm hn R L cands)).outputProb M v s' = _
    rw [CtrlCircuit.seq_outputProb]
    simp only [phase2Dist, phase2StepCircuit, CtrlCircuit.mapOut_outputProb,
      phase2RunCircuit_outputProb hm hn R L cands M v t]

private theorem phase2Dist_nonneg (hm : 0 < m) (hn : 0 < n) (R L : ℕ)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (t : ℕ) (s : Phase2State R L m F) :
    0 ≤ phase2Dist hm hn R L cands M v t s := by
  rw [← phase2RunCircuit_outputProb]
  exact CtrlCircuit.outputProb_nonneg _ M v s

private theorem phase2Dist_sum (hm : 0 < m) (hn : 0 < n) (R L : ℕ)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (t : ℕ) :
    ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s = 1 := by
  simp_rw [← phase2RunCircuit_outputProb]
  exact CtrlCircuit.sum_outputProb _ M v

/-- One-step expectation recurrence for `phase2Dist`. -/
private theorem phase2Dist_expect_succ (hm : 0 < m) (hn : 0 < n) (R L : ℕ)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (t : ℕ) (f : Phase2State R L m F → ℝ) :
    ∑ s' : Phase2State R L m F, phase2Dist hm hn R L cands M v (t + 1) s' * f s' =
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s *
        ∑ ok : Bool,
          (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok *
            f (phase2Next cands s ok) := by
  simp only [phase2Dist, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmul : ∀ s' : Phase2State R L m F,
      phase2Dist hm hn R L cands M v t s *
          (∑ ok : Bool,
            if phase2Next cands s ok = s' then
              (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok
            else 0) * f s' =
        phase2Dist hm hn R L cands M v t s *
          ((∑ ok : Bool,
            if phase2Next cands s ok = s' then
              (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok
            else 0) * f s') := fun _ => by ring
  simp_rw [hmul, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ok _ => ?_
  have hpoint : ∀ s' : Phase2State R L m F,
      (if phase2Next cands s ok = s' then
        (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok
      else 0) * f s' =
      if s' = phase2Next cands s ok then
        (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok *
          f (phase2Next cands s ok)
      else 0 := by
    intro s'
    by_cases h : s' = phase2Next cands s ok
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hpoint]
  simp

private theorem stage_prob_false_of_eq (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (z : Fin m → F) (heq : M *ᵥ v = z) :
    (mvpvStageFromOracle hm hn z).outputProb M v false = 0 := by
  have hsum := (mvpvStageFromOracle hm hn z).sum_outputProb M v
  rw [Fintype.sum_bool, mvpvStageFromOracle_true_of_eq hm hn M v z heq] at hsum
  linarith

private theorem stage_prob_false_ge_of_ne (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (z : Fin m → F) (hne : M *ᵥ v ≠ z) :
    (2 / 3 : ℝ) ≤ (mvpvStageFromOracle hm hn z).outputProb M v false := by
  have hsum := (mvpvStageFromOracle hm hn z).sum_outputProb M v
  rw [Fintype.sum_bool] at hsum
  have hle := mvpvStageFromOracle_true_of_ne hm hn M v z hne
  linarith

/-- Support invariant for Phase 2 given a first good index `i₀`: whenever `done = false`,
we never pass `i₀` (`idx ≤ i₀`) and `streak < L`. -/
private theorem phase2Dist_support (hm : 0 < m) (hn : 0 < n) {R L : ℕ} (hL : 0 < L)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (i₀ : Fin R) (hi₀ : cands i₀ = M *ᵥ v) :
    ∀ (t : ℕ) (s : Phase2State R L m F),
      s.2.2.1 = false → (i₀.val < s.1.val ∨ L ≤ s.2.1.val) →
      phase2Dist hm hn R L cands M v t s = 0 := by
  intro t
  induction t with
  | zero =>
    intro s hs hor
    simp only [phase2Dist]
    have hne : s ≠ ⟨0, 0, false, fun _ => 0⟩ := by
      intro h; subst h; simp only [Fin.val_zero] at hor; omega
    simp [hne]
  | succ t ih =>
    intro s' hs' hor'
    simp only [phase2Dist]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hinv : s.2.2.1 = false ∧ (i₀.val < s.1.val ∨ L ≤ s.2.1.val)
    · rw [ih s hinv.1 hinv.2, zero_mul]
    · suffices hzero : ∑ ok : Bool,
          (if phase2Next cands s ok = s' then
            (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok
          else 0) = 0 by
        rw [hzero, mul_zero]
      rw [Fintype.sum_bool]
      have hbranch : ∀ ok : Bool,
          (if phase2Next cands s ok = s' then
            (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v ok
          else 0) = 0 := by
        intro ok
        split_ifs with hnext
        · subst hnext
          by_cases hact : s.2.2.1 = false ∧ s.1.val < R
          · have hs1 : s.1.val ≤ i₀.val := by
              by_contra hgt; exact hinv ⟨hact.1, Or.inl (Nat.lt_of_not_ge hgt)⟩
            have hs2 : s.2.1.val < L := by
              by_contra hge; exact hinv ⟨hact.1, Or.inr (Nat.le_of_not_lt hge)⟩
            cases ok
            · rw [phase2Next_false cands hact.1 hact.2] at hor'
              have hidx : s.1.val = i₀.val := by simp only [Fin.val_zero] at hor'; omega
              have hfin : (⟨s.1.val, hact.2⟩ : Fin R) = i₀ := Fin.ext hidx
              rw [phase2Cand_active cands hact.1 hact.2, hfin, hi₀]
              exact stage_prob_false_of_eq hm hn M v (M *ᵥ v) rfl
            · by_cases hlock : L ≤ s.2.1.val + 1
              · rw [phase2Next_true_lock cands hact.1 hact.2 hlock] at hs'
                simp at hs'
              · rw [phase2Next_true_step cands hact.1 hact.2 (by omega)] at hor'
                dsimp only at hor'
                omega
          · rw [phase2Next_inactive cands hact ok] at hs' hor'
            exact absurd ⟨hs', hor'⟩ hinv
        · rfl
      rw [hbranch true, hbranch false, add_zero]

/-- Supermartingale bound on false locks in Phase 2: if `i₀` is the first index with
`cands i₀ = M *ᵥ v`, then at every step `t`, the probability of locking on a wrong answer is at
most `R * (1 / 3) ^ L`. -/
private theorem phase2Dist_badLock_le (hm : 0 < m) (hn : 0 < n) {R L : ℕ} (hL : 0 < L)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (i₀ : Fin R) (hi₀ : cands i₀ = M *ᵥ v)
    (hmin : ∀ j : Fin R, j.val < i₀.val → cands j ≠ M *ᵥ v) (t : ℕ) :
    (∑ s : Phase2State R L m F,
      if s.2.2.1 = true ∧ s.2.2.2 ≠ M *ᵥ v then phase2Dist hm hn R L cands M v t s else 0) ≤
      (R : ℝ) * (1 / 3 : ℝ) ^ L := by
  let W : Phase2State R L m F → ℝ := fun s =>
    if s.2.2.1 = true then
      if s.2.2.2 = M *ᵥ v then 0 else 1
    else if s.1.val < i₀.val then
      (1 / 3 : ℝ) ^ (L - s.2.1.val) + ((i₀.val - 1 - s.1.val : ℕ) : ℝ) * (1 / 3 : ℝ) ^ L
    else 0
  have hW_nonneg : ∀ s, 0 ≤ W s := fun s => by
    simp only [W]; split_ifs <;> positivity
  have hW_step : ∀ k : ℕ,
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v (k + 1) s * W s ≤
        ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v k s * W s := by
    intro k
    rw [phase2Dist_expect_succ]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hbad : s.2.2.1 = false ∧ (i₀.val < s.1.val ∨ L ≤ s.2.1.val)
    · rw [phase2Dist_support hm hn hL cands M v i₀ hi₀ k s hbad.1 hbad.2, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (phase2Dist_nonneg hm hn R L cands M v k s)
      rw [Fintype.sum_bool]
      by_cases hdone : s.2.2.1 = true
      · have hact : ¬ (s.2.2.1 = false ∧ s.1.val < R) := by simp [hdone]
        have hsum := (mvpvStageFromOracle hm hn (phase2Cand cands s)).sum_outputProb M v
        rw [Fintype.sum_bool] at hsum
        rw [phase2Next_inactive cands hact true, phase2Next_inactive cands hact false,
          ← add_mul, hsum, one_mul]
      · have hdone_f : s.2.2.1 = false := Bool.eq_false_iff.mpr hdone
        have hs1_le : s.1.val ≤ i₀.val := by
          by_contra hgt; exact hbad ⟨hdone_f, Or.inl (Nat.lt_of_not_ge hgt)⟩
        have hs2_lt : s.2.1.val < L := by
          by_contra hge; exact hbad ⟨hdone_f, Or.inr (Nat.le_of_not_lt hge)⟩
        have hact : s.2.2.1 = false ∧ s.1.val < R := ⟨hdone_f, lt_of_le_of_lt hs1_le i₀.isLt⟩
        by_cases hlt : s.1.val < i₀.val
        · have hne : M *ᵥ v ≠ cands ⟨s.1.val, hact.2⟩ :=
            (hmin ⟨s.1.val, hact.2⟩ hlt).symm
          have hcand : phase2Cand cands s = cands ⟨s.1.val, hact.2⟩ :=
            phase2Cand_active cands hact.1 hact.2
          set pT := (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v true
          set pF := (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v false
          have hpT_nonneg : 0 ≤ pT := CtrlCircuit.outputProb_nonneg _ M v true
          have hpF_nonneg : 0 ≤ pF := CtrlCircuit.outputProb_nonneg _ M v false
          have hpT_le : pT ≤ 1 / 3 := by
            dsimp only [pT]
            rw [hcand]
            exact mvpvStageFromOracle_true_of_ne hm hn M v _ hne
          have hp_sum : pT + pF = 1 := by
            have := (mvpvStageFromOracle hm hn (phase2Cand cands s)).sum_outputProb M v
            rwa [Fintype.sum_bool] at this
          set tail : ℝ := ((i₀.val - 1 - s.1.val : ℕ) : ℝ) * (1 / 3 : ℝ) ^ L
          have htail_nonneg : 0 ≤ tail := by positivity
          have hW_true : W (phase2Next cands s true) ≤
              (1 / 3 : ℝ) ^ (L - s.2.1.val - 1) + tail := by
            by_cases hlock : L ≤ s.2.1.val + 1
            · rw [phase2Next_true_lock cands hact.1 hact.2 hlock]
              have hk1 : L - s.2.1.val - 1 = 0 := by omega
              simp only [W, ↓reduceIte, hne.symm, hk1, pow_zero]
              linarith
            · rw [phase2Next_true_step cands hact.1 hact.2 (by omega)]
              have hk : L - (s.2.1.val + 1) = L - s.2.1.val - 1 := by omega
              simp only [W, Bool.false_eq_true, ↓reduceIte, hlt, hk, tail, le_rfl]
          have hW_false : W (phase2Next cands s false) ≤ tail := by
            rw [phase2Next_false cands hact.1 hact.2]
            simp only [W, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
            by_cases hlt1 : s.1.val + 1 < i₀.val
            · simp only [hlt1, ↓reduceIte, tail]
              have hnat : i₀.val - 1 - s.1.val = (i₀.val - 1 - (s.1.val + 1)) + 1 := by omega
              rw [hnat, Nat.cast_add, Nat.cast_one]
              linarith
            · simp only [hlt1, ↓reduceIte]
              exact htail_nonneg
          have hWs : W s = (1 / 3 : ℝ) ^ (L - s.2.1.val) + tail := by
            simp only [W, hdone_f, Bool.false_eq_true, ↓reduceIte, hlt, tail]
          have hpow : (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (L - s.2.1.val - 1) =
              (1 / 3 : ℝ) ^ (L - s.2.1.val) := by
            have hkpos : L - s.2.1.val = (L - s.2.1.val - 1) + 1 := by omega
            conv_rhs => rw [hkpos, pow_succ']
          rw [hWs]
          calc pT * W (phase2Next cands s true) + pF * W (phase2Next cands s false)
              ≤ pT * ((1 / 3 : ℝ) ^ (L - s.2.1.val - 1) + tail) + pF * tail :=
                add_le_add (mul_le_mul_of_nonneg_left hW_true hpT_nonneg)
                  (mul_le_mul_of_nonneg_left hW_false hpF_nonneg)
            _ = pT * (1 / 3 : ℝ) ^ (L - s.2.1.val - 1) + (pT + pF) * tail := by ring
            _ = pT * (1 / 3 : ℝ) ^ (L - s.2.1.val - 1) + tail := by rw [hp_sum, one_mul]
            _ ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (L - s.2.1.val - 1) + tail := by gcongr
            _ = (1 / 3 : ℝ) ^ (L - s.2.1.val) + tail := by rw [hpow]
        · have heq_idx : s.1.val = i₀.val := by omega
          have hfin : (⟨s.1.val, hact.2⟩ : Fin R) = i₀ := Fin.ext heq_idx
          have hcand : phase2Cand cands s = M *ᵥ v := by
            rw [phase2Cand_active cands hact.1 hact.2, hfin, hi₀]
          have hpF0 :
              (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v false = 0 := by
            rw [hcand]; exact stage_prob_false_of_eq hm hn M v (M *ᵥ v) rfl
          have hW_true0 : W (phase2Next cands s true) = 0 := by
            by_cases hlock : L ≤ s.2.1.val + 1
            · rw [phase2Next_true_lock cands hact.1 hact.2 hlock]
              simp [W, hfin, hi₀]
            · rw [phase2Next_true_step cands hact.1 hact.2 (by omega)]
              simp [W, heq_idx]
          have hWs0 : W s = 0 := by simp [W, hdone_f, heq_idx]
          rw [hpF0, hW_true0, hWs0, mul_zero, zero_mul, add_zero]
  have hmono : ∀ t : ℕ,
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * W s ≤
        ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v 0 s * W s := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hW_step t).trans ih
  have hinit : ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v 0 s * W s ≤
      (R : ℝ) * (1 / 3 : ℝ) ^ L := by
    let s₀ : Phase2State R L m F := ⟨0, 0, false, fun _ => 0⟩
    have hpoint : ∀ s : Phase2State R L m F,
        phase2Dist hm hn R L cands M v 0 s * W s = if s = s₀ then W s₀ else 0 := by
      intro s
      simp only [phase2Dist]
      by_cases hs : s = s₀
      · subst hs; simp [s₀]
      · simp [s₀, hs]
    simp_rw [hpoint]
    rw [Finset.sum_ite_eq' univ s₀]
    simp only [mem_univ, ↓reduceIte, s₀, W, Bool.false_eq_true, Fin.val_zero, Nat.sub_zero]
    by_cases h0 : 0 < i₀.val
    · simp only [h0, ↓reduceIte]
      have hcast : (1 : ℝ) + ((i₀.val - 1 : ℕ) : ℝ) = (i₀.val : ℝ) := by
        have : i₀.val = (i₀.val - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.cast_add, Nat.cast_one]
        ring
      calc (1 / 3 : ℝ) ^ L + ((i₀.val - 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ L
          = ((1 : ℝ) + ((i₀.val - 1 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ L := by ring
        _ = (i₀.val : ℝ) * (1 / 3 : ℝ) ^ L := by rw [hcast]
        _ ≤ (R : ℝ) * (1 / 3 : ℝ) ^ L := by
            gcongr; exact le_of_lt i₀.isLt
    · simp only [h0, ↓reduceIte]; positivity
  calc (∑ s : Phase2State R L m F,
        if s.2.2.1 = true ∧ s.2.2.2 ≠ M *ᵥ v then phase2Dist hm hn R L cands M v t s else 0)
      ≤ ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * W s := by
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases h : s.2.2.1 = true ∧ s.2.2.2 ≠ M *ᵥ v
        · have hWs : W s = 1 := by simp [W, h.1, h.2]
          simp [h.1, h.2, hWs]
        · simp only [h, ↓reduceIte]
          exact mul_nonneg (phase2Dist_nonneg hm hn R L cands M v t s) (hW_nonneg s)
    _ ≤ ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v 0 s * W s := hmono t
    _ ≤ (R : ℝ) * (1 / 3 : ℝ) ^ L := hinit

/-- Progress potential bound on waiting before `i₀` in Phase 2: after `K` steps, the probability
that `done = false ∧ idx < i₀` is at most `(3 * R) / (2 * K)`. -/
private theorem phase2Dist_wait_le (hm : 0 < m) (hn : 0 < n) {R L : ℕ}
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (i₀ : Fin R) (hmin : ∀ j : Fin R, j.val < i₀.val → cands j ≠ M *ᵥ v) (K : ℕ) :
    (2 / 3 : ℝ) * (K : ℝ) *
      (∑ s : Phase2State R L m F,
        if s.2.2.1 = false ∧ s.1.val < i₀.val then phase2Dist hm hn R L cands M v K s else 0) ≤
      (R : ℝ) := by
  let wait : Phase2State R L m F → ℝ := fun s =>
    if s.2.2.1 = false ∧ s.1.val < i₀.val then 1 else 0
  let Φ : Phase2State R L m F → ℝ := fun s =>
    if s.2.2.1 = false ∧ s.1.val < i₀.val then (s.1.val : ℝ) else (R : ℝ)
  have hwait_antitone : ∀ t : ℕ,
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v (t + 1) s * wait s ≤
        ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * wait s := by
    intro t
    rw [phase2Dist_expect_succ]
    refine Finset.sum_le_sum fun s _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (phase2Dist_nonneg hm hn R L cands M v t s)
    have hsum := (mvpvStageFromOracle hm hn (phase2Cand cands s)).sum_outputProb M v
    rw [Fintype.sum_bool] at hsum ⊢
    by_cases hw : s.2.2.1 = false ∧ s.1.val < i₀.val
    · have hle : ∀ ok, wait (phase2Next cands s ok) ≤ 1 := fun ok => by
        simp only [wait]; split_ifs <;> linarith
      have hws : wait s = 1 := by simp [wait, hw.1, hw.2]
      rw [hws]
      have hpT :=
        CtrlCircuit.outputProb_nonneg (mvpvStageFromOracle hm hn (phase2Cand cands s)) M v true
      have hpF :=
        CtrlCircuit.outputProb_nonneg (mvpvStageFromOracle hm hn (phase2Cand cands s)) M v false
      nlinarith [hle true, hle false]
    · have hzero : ∀ ok, wait (phase2Next cands s ok) = 0 := fun ok => by
        have hnot : ¬ ((phase2Next cands s ok).2.2.1 = false ∧
            (phase2Next cands s ok).1.val < i₀.val) := by
          intro hnext
          by_cases hact : s.2.2.1 = false ∧ s.1.val < R
          · cases ok
            · rw [phase2Next_false cands hact.1 hact.2] at hnext
              exact hw ⟨hact.1, by dsimp at hnext; omega⟩
            · by_cases hlock : L ≤ s.2.1.val + 1
              · rw [phase2Next_true_lock cands hact.1 hact.2 hlock] at hnext
                simp at hnext
              · rw [phase2Next_true_step cands hact.1 hact.2 (by omega)] at hnext
                exact hw ⟨hact.1, hnext.2⟩
          · rw [phase2Next_inactive cands hact ok] at hnext
            exact hw hnext
        simp [wait, hnot]
      have hws : wait s = 0 := by simp [wait, hw]
      rw [hws, hzero true, hzero false, mul_zero, mul_zero, add_zero]
  have hwait_le_of_le : ∀ t, t ≤ K →
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * wait s ≤
        ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * wait s := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hwait_antitone (t + d)).trans (ih (by omega))
  have hΦ_step : ∀ t : ℕ,
      (2 / 3 : ℝ) * (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * wait s) ≤
        (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v (t + 1) s * Φ s) -
        (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * Φ s) := by
    intro t
    rw [phase2Dist_expect_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hfac : (2 / 3 : ℝ) * (phase2Dist hm hn R L cands M v t s * wait s) =
        phase2Dist hm hn R L cands M v t s * ((2 / 3 : ℝ) * wait s) := by ring
    rw [hfac, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (phase2Dist_nonneg hm hn R L cands M v t s)
    have hsum := (mvpvStageFromOracle hm hn (phase2Cand cands s)).sum_outputProb M v
    rw [Fintype.sum_bool] at hsum ⊢
    by_cases hw : s.2.2.1 = false ∧ s.1.val < i₀.val
    · have hact : s.2.2.1 = false ∧ s.1.val < R := ⟨hw.1, lt_trans hw.2 i₀.isLt⟩
      have hne : M *ᵥ v ≠ cands ⟨s.1.val, hact.2⟩ := (hmin ⟨s.1.val, hact.2⟩ hw.2).symm
      have hcand : phase2Cand cands s = cands ⟨s.1.val, hact.2⟩ :=
        phase2Cand_active cands hact.1 hact.2
      have hpF_ge : (2 / 3 : ℝ) ≤
          (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v false := by
        rw [hcand]; exact stage_prob_false_ge_of_ne hm hn M v _ hne
      have hpT_nonneg :=
        CtrlCircuit.outputProb_nonneg (mvpvStageFromOracle hm hn (phase2Cand cands s)) M v true
      have hpF_nonneg :=
        CtrlCircuit.outputProb_nonneg (mvpvStageFromOracle hm hn (phase2Cand cands s)) M v false
      have hΦs : Φ s = (s.1.val : ℝ) := by simp [Φ, hw.1, hw.2]
      have hΦ_true : (s.1.val : ℝ) ≤ Φ (phase2Next cands s true) := by
        by_cases hlock : L ≤ s.2.1.val + 1
        · rw [phase2Next_true_lock cands hact.1 hact.2 hlock]
          have hΦv : Φ ⟨s.1, ⟨L, Nat.lt_succ_self L⟩, true, cands ⟨s.1.val, hact.2⟩⟩ =
              (R : ℝ) := by simp [Φ]
          rw [hΦv]
          exact_mod_cast le_of_lt hact.2
        · rw [phase2Next_true_step cands hact.1 hact.2 (by omega)]
          have hΦv : Φ ⟨s.1, ⟨s.2.1.val + 1, by omega⟩, false, s.2.2.2⟩ = (s.1.val : ℝ) := by
            simp [Φ, hw.2]
          rw [hΦv]
      have hΦ_false : (s.1.val : ℝ) + 1 ≤ Φ (phase2Next cands s false) := by
        rw [phase2Next_false cands hact.1 hact.2]
        by_cases hlt1 : s.1.val + 1 < i₀.val
        · have hΦv : Φ ⟨⟨s.1.val + 1, by omega⟩, 0, false, s.2.2.2⟩ =
              ((s.1.val + 1 : ℕ) : ℝ) := by simp [Φ, hlt1]
          rw [hΦv]
          push_cast; linarith
        · have hΦv : Φ ⟨⟨s.1.val + 1, by omega⟩, 0, false, s.2.2.2⟩ = (R : ℝ) := by
            simp [Φ, hlt1]
          rw [hΦv]
          exact_mod_cast (by omega : s.1.val + 1 ≤ R)
      have hws : wait s = 1 := by simp [wait, hw.1, hw.2]
      rw [hws, hΦs, mul_one]
      nlinarith
    · have hΦs : Φ s = (R : ℝ) := by simp [Φ, hw]
      have hΦ_next : ∀ ok, Φ (phase2Next cands s ok) = (R : ℝ) := fun ok => by
        have hnot : ¬ ((phase2Next cands s ok).2.2.1 = false ∧
            (phase2Next cands s ok).1.val < i₀.val) := by
          intro hnext
          by_cases hact : s.2.2.1 = false ∧ s.1.val < R
          · cases ok
            · rw [phase2Next_false cands hact.1 hact.2] at hnext
              exact hw ⟨hact.1, by dsimp at hnext; omega⟩
            · by_cases hlock : L ≤ s.2.1.val + 1
              · rw [phase2Next_true_lock cands hact.1 hact.2 hlock] at hnext
                simp at hnext
              · rw [phase2Next_true_step cands hact.1 hact.2 (by omega)] at hnext
                exact hw ⟨hact.1, hnext.2⟩
          · rw [phase2Next_inactive cands hact ok] at hnext
            exact hw hnext
        simp [Φ, hnot]
      have hws : wait s = 0 := by simp [wait, hw]
      rw [hws, mul_zero, hΦs, hΦ_next true, hΦ_next false]
      nlinarith
  have htelesc :
      ∑ t ∈ Finset.range K,
        (2 / 3 : ℝ) * (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * wait s) ≤
        (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * Φ s) -
        (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v 0 s * Φ s) := by
    calc ∑ t ∈ Finset.range K,
          (2 / 3 : ℝ) * (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * wait s)
        ≤ ∑ t ∈ Finset.range K,
          ((∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v (t + 1) s * Φ s) -
           (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * Φ s)) :=
          Finset.sum_le_sum fun t _ => hΦ_step t
      _ = (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * Φ s) -
          (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v 0 s * Φ s) :=
          Finset.sum_range_sub (fun t => ∑ s, phase2Dist hm hn R L cands M v t s * Φ s) K
  have hΦ_upper :
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * Φ s ≤ (R : ℝ) := by
    calc ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * Φ s
        ≤ ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * (R : ℝ) := by
          refine Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left ?_ (phase2Dist_nonneg hm hn R L cands M v K s)
          simp only [Φ]
          split_ifs with h
          · exact_mod_cast le_of_lt (lt_trans h.2 i₀.isLt)
          · exact le_rfl
      _ = (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s) * (R : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = (R : ℝ) := by rw [phase2Dist_sum, one_mul]
  have hΦ_nonneg : 0 ≤ ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v 0 s * Φ s := by
    refine Finset.sum_nonneg fun s _ =>
      mul_nonneg (phase2Dist_nonneg hm hn R L cands M v 0 s) ?_
    simp only [Φ]; split_ifs <;> positivity
  have hlower : (2 / 3 : ℝ) * (K : ℝ) *
      (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * wait s) ≤
      ∑ t ∈ Finset.range K,
        (2 / 3 : ℝ) * (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v t s * wait s) := by
    have hconst : (2 / 3 : ℝ) * (K : ℝ) *
        (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * wait s) =
        ∑ _t ∈ Finset.range K,
          (2 / 3 : ℝ) *
            (∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * wait s) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hconst]
    refine Finset.sum_le_sum fun t ht => ?_
    have hlt : t < K := Finset.mem_range.mp ht
    exact mul_le_mul_of_nonneg_left (hwait_le_of_le t hlt.le) (by norm_num)
  have hsum_eq : (∑ s : Phase2State R L m F,
        if s.2.2.1 = false ∧ s.1.val < i₀.val then phase2Dist hm hn R L cands M v K s else 0) =
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * wait s := by
    refine Finset.sum_congr rfl fun s _ => by simp only [wait]; split_ifs <;> ring
  rw [hsum_eq]
  linarith

/-- Lock-in guarantee for the final `L` steps of Phase 2: starting from any state that is either
already locked on `M *ᵥ v` or waiting at `i₀`, after `L` steps the loop is locked on `M *ᵥ v`
with probability `1`. -/
private theorem phase2Dist_lockIn (hm : 0 < m) (hn : 0 < n) {R L : ℕ} (hL : 0 < L)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (i₀ : Fin R) (hi₀ : cands i₀ = M *ᵥ v) (K : ℕ) :
    (∑ s : Phase2State R L m F,
      if (s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v) ∨ (s.2.2.1 = false ∧ s.1.val = i₀.val) then
        phase2Dist hm hn R L cands M v K s
      else 0) ≤
    ∑ s : Phase2State R L m F,
      if s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v then
        phase2Dist hm hn R L cands M v (K + L) s
      else 0 := by
  let goodStreak (j : ℕ) (s : Phase2State R L m F) : ℝ :=
    if (s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v) ∨
        (s.2.2.1 = false ∧ s.1.val = i₀.val ∧ j ≤ s.2.1.val) then 1 else 0
  have hstep : ∀ j : ℕ,
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v (K + j) s * goodStreak j s ≤
      ∑ s : Phase2State R L m F,
        phase2Dist hm hn R L cands M v (K + (j + 1)) s * goodStreak (j + 1) s := by
    intro j
    rw [show K + (j + 1) = (K + j) + 1 by omega, phase2Dist_expect_succ]
    refine Finset.sum_le_sum fun s _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (phase2Dist_nonneg hm hn R L cands M v (K + j) s)
    rw [Fintype.sum_bool]
    by_cases hgs : (s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v) ∨
        (s.2.2.1 = false ∧ s.1.val = i₀.val ∧ j ≤ s.2.1.val)
    · have hgs_val : goodStreak j s = 1 := by simp [goodStreak, hgs]
      rw [hgs_val]
      rcases hgs with ⟨hdone, hans⟩ | ⟨hdone, hidx, hstr⟩
      · have hact : ¬ (s.2.2.1 = false ∧ s.1.val < R) := by simp [hdone]
        have hsum := (mvpvStageFromOracle hm hn (phase2Cand cands s)).sum_outputProb M v
        rw [Fintype.sum_bool] at hsum
        rw [phase2Next_inactive cands hact true, phase2Next_inactive cands hact false]
        have hval : goodStreak (j + 1) s = 1 := by simp [goodStreak, hdone, hans]
        rw [hval, mul_one, mul_one]
        linarith
      · have hact : s.2.2.1 = false ∧ s.1.val < R := ⟨hdone, hidx ▸ i₀.isLt⟩
        have hfin : (⟨s.1.val, hact.2⟩ : Fin R) = i₀ := Fin.ext hidx
        have hcand : phase2Cand cands s = M *ᵥ v := by
          rw [phase2Cand_active cands hact.1 hact.2, hfin, hi₀]
        have hpT : (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v true = 1 := by
          rw [hcand]; exact mvpvStageFromOracle_true_of_eq hm hn M v (M *ᵥ v) rfl
        have hpF : (mvpvStageFromOracle hm hn (phase2Cand cands s)).outputProb M v false = 0 := by
          rw [hcand]; exact stage_prob_false_of_eq hm hn M v (M *ᵥ v) rfl
        have hnext_val : goodStreak (j + 1) (phase2Next cands s true) = 1 := by
          by_cases hlock : L ≤ s.2.1.val + 1
          · rw [phase2Next_true_lock cands hact.1 hact.2 hlock]
            simp [goodStreak, hfin, hi₀]
          · rw [phase2Next_true_step cands hact.1 hact.2 (by omega)]
            have hle : j + 1 ≤ s.2.1.val + 1 := by omega
            simp [goodStreak, hidx, hle]
        rw [hpT, hpF, zero_mul, add_zero, one_mul, hnext_val]
    · have hgs_val : goodStreak j s = 0 := by simp [goodStreak, hgs]
      rw [hgs_val]
      refine add_nonneg ?_ ?_ <;>
        exact mul_nonneg (CtrlCircuit.outputProb_nonneg _ M v _)
          (by simp only [goodStreak]; split_ifs <;> linarith)
  have hind : ∀ j : ℕ,
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * goodStreak 0 s ≤
      ∑ s : Phase2State R L m F,
        phase2Dist hm hn R L cands M v (K + j) s * goodStreak j s := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hstep j)
  have hL_eq : ∑ s : Phase2State R L m F,
        phase2Dist hm hn R L cands M v (K + L) s * goodStreak L s =
      ∑ s : Phase2State R L m F,
        if s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v then
          phase2Dist hm hn R L cands M v (K + L) s
        else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hlocked : s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v
    · simp [goodStreak, hlocked]
    · simp only [hlocked, ↓reduceIte, goodStreak, false_or]
      by_cases h2 : s.2.2.1 = false ∧ s.1.val = i₀.val ∧ L ≤ s.2.1.val
      · rw [phase2Dist_support hm hn hL cands M v i₀ hi₀ (K + L) s h2.1 (Or.inr h2.2.2), zero_mul]
      · simp [h2]
  have h0_eq : (∑ s : Phase2State R L m F,
        if (s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v) ∨ (s.2.2.1 = false ∧ s.1.val = i₀.val) then
          phase2Dist hm hn R L cands M v K s
        else 0) =
      ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v K s * goodStreak 0 s := by
    refine Finset.sum_congr rfl fun s _ => by
      simp only [goodStreak, Nat.zero_le, and_true]; split_ifs <;> ring
  rw [h0_eq, ← hL_eq]
  exact hind L

/-- Combined Phase-2 guarantee on any tuple `cands` containing `M *ᵥ v`: running `600 * R + L`
steps with `L = ⌈log(400 * R) / log 3⌉ + 1` locks onto `M *ᵥ v` with probability at least
`1 - 1 / 200`. -/
private theorem phase2RunCircuit_goodTuple (hm : 0 < m) (hn : 0 < n) {R : ℕ} (hR : 0 < R)
    (cands : Fin R → (Fin m → F)) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (hex : ∃ i : Fin R, cands i = M *ᵥ v) :
    let L : ℕ := Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1
    (1 - 1 / 200 : ℝ) ≤
      ∑ s : Phase2State R L m F,
        if s.2.2.2 = M *ᵥ v then
          (phase2RunCircuit hm hn R L cands (600 * R + L)).outputProb M v s
        else 0 := by
  intro L
  have hL : 0 < L := Nat.succ_pos _
  have hexNat : ∃ k : ℕ, ∃ h : k < R, cands ⟨k, h⟩ = M *ᵥ v := by
    rcases hex with ⟨i, hi⟩; exact ⟨i.val, i.isLt, hi⟩
  let k₀ : ℕ := Nat.find hexNat
  have hk₀_spec : ∃ h : k₀ < R, cands ⟨k₀, h⟩ = M *ᵥ v := Nat.find_spec hexNat
  let i₀ : Fin R := ⟨k₀, hk₀_spec.1⟩
  have hi₀ : cands i₀ = M *ᵥ v := hk₀_spec.2
  have hmin : ∀ j : Fin R, j.val < i₀.val → cands j ≠ M *ᵥ v := by
    intro j hj heq
    exact Nat.find_min hexNat hj ⟨j.isLt, heq⟩
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hpow : (1 / 3 : ℝ) ^ L ≤ 1 / (400 * (R : ℝ)) := by
    have h := one_third_pow_le_of_ceil_log (ε := 1 / (400 * (R : ℝ))) (by positivity)
    have h1 : 1 / (1 / (400 * (R : ℝ))) = 400 * (R : ℝ) := by field_simp
    rwa [h1] at h
  have hbadLock : (∑ s : Phase2State R L m F,
      if s.2.2.1 = true ∧ s.2.2.2 ≠ M *ᵥ v then
        phase2Dist hm hn R L cands M v (600 * R) s
      else 0) ≤ 1 / 400 := by
    calc _ ≤ (R : ℝ) * (1 / 3 : ℝ) ^ L :=
          phase2Dist_badLock_le hm hn hL cands M v i₀ hi₀ hmin (600 * R)
      _ ≤ (R : ℝ) * (1 / (400 * (R : ℝ))) := mul_le_mul_of_nonneg_left hpow hRpos.le
      _ = 1 / 400 := by field_simp
  have hwait : (∑ s : Phase2State R L m F,
      if s.2.2.1 = false ∧ s.1.val < i₀.val then
        phase2Dist hm hn R L cands M v (600 * R) s
      else 0) ≤ 1 / 400 := by
    have hw := phase2Dist_wait_le hm hn (L := L) cands M v i₀ hmin (600 * R)
    have hcast : ((600 * R : ℕ) : ℝ) = 600 * (R : ℝ) := by push_cast; ring
    rw [hcast] at hw
    have h400 : (400 * (R : ℝ)) *
        (∑ s : Phase2State R L m F,
          if s.2.2.1 = false ∧ s.1.val < i₀.val then
            phase2Dist hm hn R L cands M v (600 * R) s
          else 0) ≤ (R : ℝ) := by linarith
    have hdiv : (∑ s : Phase2State R L m F,
          if s.2.2.1 = false ∧ s.1.val < i₀.val then
            phase2Dist hm hn R L cands M v (600 * R) s
          else 0) ≤ (R : ℝ) / (400 * (R : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 400 * (R : ℝ))]; linarith
    have hsimp : (R : ℝ) / (400 * (R : ℝ)) = 1 / 400 := by field_simp
    rwa [hsimp] at hdiv
  have hgoodK : (1 - 1 / 200 : ℝ) ≤
      ∑ s : Phase2State R L m F,
        if (s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v) ∨ (s.2.2.1 = false ∧ s.1.val = i₀.val) then
          phase2Dist hm hn R L cands M v (600 * R) s
        else 0 := by
    have htot := phase2Dist_sum hm hn R L cands M v (600 * R)
    have hdecomp : ∑ s : Phase2State R L m F, phase2Dist hm hn R L cands M v (600 * R) s =
        (∑ s : Phase2State R L m F,
          if (s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v) ∨ (s.2.2.1 = false ∧ s.1.val = i₀.val) then
            phase2Dist hm hn R L cands M v (600 * R) s else 0) +
        (∑ s : Phase2State R L m F,
          if s.2.2.1 = true ∧ s.2.2.2 ≠ M *ᵥ v then
            phase2Dist hm hn R L cands M v (600 * R) s else 0) +
        (∑ s : Phase2State R L m F,
          if s.2.2.1 = false ∧ s.1.val < i₀.val then
            phase2Dist hm hn R L cands M v (600 * R) s else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      cases hd : s.2.2.1
      · by_cases hlt : s.1.val < i₀.val
        · have hne : s.1.val ≠ i₀.val := ne_of_lt hlt
          simp [hne, hlt]
        · by_cases heq : s.1.val = i₀.val
          · simp [heq]
          · have hgt : i₀.val < s.1.val := by omega
            have h0 := phase2Dist_support hm hn hL cands M v i₀ hi₀ (600 * R) s hd (Or.inl hgt)
            simp [hlt, heq, h0]
      · by_cases hans : s.2.2.2 = M *ᵥ v <;> simp [hans]
    linarith
  have hlock := phase2Dist_lockIn hm hn hL cands M v i₀ hi₀ (600 * R)
  calc (1 - 1 / 200 : ℝ)
      ≤ ∑ s : Phase2State R L m F,
          if s.2.2.1 = true ∧ s.2.2.2 = M *ᵥ v then
            phase2Dist hm hn R L cands M v (600 * R + L) s
          else 0 := hgoodK.trans hlock
    _ ≤ ∑ s : Phase2State R L m F,
          if s.2.2.2 = M *ᵥ v then
            phase2Dist hm hn R L cands M v (600 * R + L) s
          else 0 := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · exact phase2Dist_nonneg hm hn R L cands M v (600 * R + L) s
        · exact le_rfl
    _ = ∑ s : Phase2State R L m F,
          if s.2.2.2 = M *ᵥ v then
            (phase2RunCircuit hm hn R L cands (600 * R + L)).outputProb M v s
          else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [phase2RunCircuit_outputProb]

/-- Helper bound: `Nat.ceil (Real.log (400 * R) / Real.log 3) + 1 ≤ 400 * R + 1`. -/
public theorem phase2_streak_le (R : ℕ) (hR : 0 < R) :
    Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1 ≤ 400 * R + 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hlog3_gt_one : (1 : ℝ) < Real.log 3 := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hlog
  have hlog_le : Real.log (400 * (R : ℝ)) ≤ 400 * (R : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 400 * (R : ℝ))]
  have hdiv : Real.log (400 * (R : ℝ)) / Real.log 3 ≤ (400 * R : ℕ) := by
    have h1 : Real.log (400 * (R : ℝ)) / Real.log 3 ≤ Real.log (400 * (R : ℝ)) / 1 := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hlog_nn : 0 ≤ Real.log (400 * (R : ℝ)) := Real.log_nonneg (by linarith)
      exact div_le_div_of_nonneg_left hlog_nn zero_lt_one hlog3_gt_one.le
    rw [div_one] at h1
    have hcast : ((400 * R : ℕ) : ℝ) = 400 * (R : ℝ) := by push_cast; ring
    rw [hcast]
    exact h1.trans hlog_le
  exact Nat.add_le_add_right (Nat.ceil_le.mpr hdiv) 1

/-- Phase-1 failure probability bound: if `0 < p₀ ≤ p ≤ 1` and `R = ⌈6 / p₀⌉ + 1`, then
`(1 - p) ^ R ≤ 1 / 400`. -/
public theorem one_sub_pow_le_inv_400 {p₀ p : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ (Nat.ceil (6 / p₀) + 1) ≤ 1 / 400 := by
  set R : ℕ := Nat.ceil (6 / p₀) + 1
  have hRge : 6 / p₀ ≤ (R : ℝ) := by
    have h1 : 6 / p₀ ≤ (Nat.ceil (6 / p₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (6 / p₀) : ℝ) ≤ (R : ℝ) := by simp [R]
    linarith
  have hpR : (6 : ℝ) ≤ p * (R : ℝ) := by
    have h1 : 6 ≤ p₀ * (R : ℝ) := by
      have := mul_le_mul_of_nonneg_left hRge hp₀.le
      have hsimp : p₀ * (6 / p₀) = 6 := by field_simp
      linarith
    have h2 : p₀ * (R : ℝ) ≤ p * (R : ℝ) := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg R)
    linarith
  have hexp6 : (400 : ℝ) < Real.exp 6 := by
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.718 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ he (by norm_num) (by decide)
    have hnum : (400 : ℝ) < (2.718 : ℝ) ^ 6 := by norm_num
    have h6 : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp_neg6 : Real.exp (-6) ≤ 1 / 400 := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos 6) (by norm_num)).mpr hexp6.le
  calc (1 - p) ^ R
      ≤ (Real.exp (-p)) ^ R :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) R
    _ = Real.exp (-(p * (R : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 400 := hexp_neg6

/-- Operation schedule for `twoPhaseVerifyCircuit`: `R` runs of `G` followed by `600 * R + L`
steps of `mvpvStageFromOracle`, where `L = ⌈log(400 * R) / log 3⌉ + 1`. -/
@[expose] public noncomputable def twoPhaseVerifyOps (m n : ℕ) (ops : List MvMOracleOp)
    (R : ℕ) : List MvMOracleOp :=
  let L := Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1
  repeatDrawOps ops R ++ phase2Ops m n (600 * R + L)

public theorem twoPhaseVerifyOps_countP_isMatrix_le (hm : 0 < m) (n : ℕ)
    (ops : List MvMOracleOp) {R : ℕ} (hR : 0 < R) :
    ((twoPhaseVerifyOps m n ops R).countP MvMOracleOp.isMatrix : ℝ) ≤
      (R : ℝ) * (ops.countP MvMOracleOp.isMatrix : ℝ) +
        32032 * (R : ℝ) * (n : ℝ) * (Real.sqrt m + 1) := by
  set L := Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1
  have hcount : (twoPhaseVerifyOps m n ops R).countP MvMOracleOp.isMatrix =
      R * ops.countP MvMOracleOp.isMatrix +
        (600 * R + L) * (4 * n * (orRange m + orRange m)) := by
    rw [twoPhaseVerifyOps, List.countP_append, repeatDrawOps_countP_isMatrix,
      phase2Ops_countP_isMatrix]
  rw [hcount]
  have hLle : L ≤ 400 * R + 1 := phase2_streak_le R hR
  have hBle : 600 * R + L ≤ 1001 * R := by omega
  have hstage := mvpvStageCircuit_matrixQueries_le hm n
  rw [mvpvOps_countP_isMatrix] at hstage
  have hBcast : ((600 * R + L : ℕ) : ℝ) ≤ 1001 * (R : ℝ) := by exact_mod_cast hBle
  have hcast : ((R * ops.countP MvMOracleOp.isMatrix +
        (600 * R + L) * (4 * n * (orRange m + orRange m)) : ℕ) : ℝ) =
      (R : ℝ) * (ops.countP MvMOracleOp.isMatrix : ℝ) +
        ((600 * R + L : ℕ) : ℝ) * ((4 * n * (orRange m + orRange m) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  have hprod : ((600 * R + L : ℕ) : ℝ) * ((4 * n * (orRange m + orRange m) : ℕ) : ℝ) ≤
      (1001 * (R : ℝ)) * (32 * (n : ℝ) * (Real.sqrt m + 1)) :=
    mul_le_mul hBcast hstage (Nat.cast_nonneg _) (by positivity)
  linarith

/-- Workspace type for `twoPhaseVerifyCircuit`. -/
@[expose] public noncomputable def TwoPhaseVerifyWork (m n : ℕ) (F W₁ : Type) (R : ℕ) : Type :=
  let L := Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1
  SeqWork m n F (Fin R → (Fin m → F))
    (RepeatDrawWork m n F (Fin m → F) W₁ R)
    (Phase2State R L m F × Phase2Work m n F R L (600 * R + L))

public noncomputable instance instFintypeTwoPhaseVerifyWork {W₁ : Type} [Fintype W₁] (R : ℕ) :
    Fintype (TwoPhaseVerifyWork m n F W₁ R) := by
  unfold TwoPhaseVerifyWork
  infer_instance

private noncomputable def phase2WorkZero (hm : 0 < m) (hn : 0 < n) (R L : ℕ) :
    (t : ℕ) → Phase2Work m n F R L t
  | 0 => ()
  | t + 1 =>
    ⟨⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, ⟨0, 0, false, fun _ => 0⟩,
      phase2WorkZero hm hn R L t⟩, phase2StageWorkZero hm hn⟩

omit [Fintype F] [DecidableEq F] in
/-- `TwoPhaseVerifyWork` is nonempty whenever `0 < m`, `0 < n`, and `W₁` is nonempty. -/
public theorem nonempty_twoPhaseVerifyWork {W₁ : Type} (hm : 0 < m) (hn : 0 < n) [Nonempty W₁]
    (R : ℕ) : Nonempty (TwoPhaseVerifyWork m n F W₁ R) := by
  unfold TwoPhaseVerifyWork
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (RepeatDrawWork m n F (Fin m → F) W₁ R) := nonempty_repeatDrawWork R
  have : Nonempty (Phase2Work m n F R (Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1)
      (600 * R + (Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1))) :=
    ⟨phase2WorkZero hm hn R _ _⟩
  exact inferInstance

/-- **Two-Phase MvPV Amplification Circuit**:
draws `R` independent candidates from `G`, then runs the `600 * R + L`-step Phase-2 MvPV loop
and outputs the locked-in answer. -/
public noncomputable def twoPhaseVerifyCircuit {W₁ : Type} [Fintype W₁]
    (hm : 0 < m) (hn : 0 < n) (w₀ : W₁) {ops : List MvMOracleOp}
    (G : CtrlCircuit m n F (Fin m → F) W₁ ops) (R : ℕ) :
    CtrlCircuit m n F (Fin m → F) (TwoPhaseVerifyWork m n F W₁ R)
      (twoPhaseVerifyOps m n ops R) :=
  let L := Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1
  let _ : DecidableEq (Phase2State R L m F × Phase2Work m n F R L (600 * R + L)) :=
    Classical.decEq _
  let b₂₀ : CtrlBasis m n F (Fin m → F)
      (Phase2State R L m F × Phase2Work m n F R L (600 * R + L)) :=
    ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => 0,
      ⟨⟨0, 0, false, fun _ => 0⟩, phase2WorkZero hm hn R L (600 * R + L)⟩⟩
  CtrlCircuit.seq b₂₀
    (repeatDrawCircuit hm hn (fun _ => 0) w₀ G R)
    (fun cands =>
      (phase2RunCircuit hm hn R L cands (600 * R + L)).mapOut (fun _ => 0) (fun s => s.2.2.2))

/-- If `G` outputs `M *ᵥ v` with probability at least `p₀ > 0`, then `twoPhaseVerifyCircuit` with
`R = ⌈6 / p₀⌉ + 1` outputs `M *ᵥ v` with probability at least `0.99`. -/
public theorem twoPhaseVerifyCircuit_success {W₁ : Type} [Fintype W₁]
    (hm : 0 < m) (hn : 0 < n) (w₀ : W₁) {ops : List MvMOracleOp}
    (G : CtrlCircuit m n F (Fin m → F) W₁ ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hG : p₀ ≤ G.outputProb M v (M *ᵥ v)) :
    (99 / 100 : ℝ) ≤
      (twoPhaseVerifyCircuit hm hn w₀ G (Nat.ceil (6 / p₀) + 1)).outputProb M v (M *ᵥ v) := by
  set R : ℕ := Nat.ceil (6 / p₀) + 1
  have hR : 0 < R := Nat.succ_pos _
  set L : ℕ := Nat.ceil (Real.log (400 * (R : ℝ)) / Real.log 3) + 1
  let _ : DecidableEq (Phase2State R L m F × Phase2Work m n F R L (600 * R + L)) :=
    Classical.decEq _
  let b₂₀ : CtrlBasis m n F (Fin m → F)
      (Phase2State R L m F × Phase2Work m n F R L (600 * R + L)) :=
    ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => 0,
      ⟨⟨0, 0, false, fun _ => 0⟩, phase2WorkZero hm hn R L (600 * R + L)⟩⟩
  change (CtrlCircuit.seq b₂₀ (repeatDrawCircuit hm hn (fun _ => 0) w₀ G R)
    (fun cands => (phase2RunCircuit hm hn R L cands (600 * R + L)).mapOut (fun _ => 0)
      (fun s => s.2.2.2))).outputProb M v (M *ᵥ v) ≥ 99 / 100
  rw [CtrlCircuit.seq_outputProb]
  have hp1 : G.outputProb M v (M *ᵥ v) ≤ 1 := by
    have hsum := G.sum_outputProb M v
    have hle : G.outputProb M v (M *ᵥ v) ≤ ∑ y : Fin m → F, G.outputProb M v y :=
      Finset.single_le_sum (fun y _ => G.outputProb_nonneg M v y) (mem_univ (M *ᵥ v))
    linarith
  have hphase1 : (1 - 1 / 400 : ℝ) ≤
      ∑ cands : Fin R → (Fin m → F),
        if (∃ i : Fin R, cands i = M *ᵥ v) then
          (repeatDrawCircuit hm hn (fun _ => 0) w₀ G R).outputProb M v cands
        else 0 := by
    rw [repeatDrawCircuit_prob_exists]
    linarith [one_sub_pow_le_inv_400 hp₀ hG hp1]
  calc (99 / 100 : ℝ)
      ≤ (1 - 1 / 400 : ℝ) * (1 - 1 / 200 : ℝ) := by norm_num
    _ ≤ (∑ cands : Fin R → (Fin m → F),
          if (∃ i : Fin R, cands i = M *ᵥ v) then
            (repeatDrawCircuit hm hn (fun _ => 0) w₀ G R).outputProb M v cands
          else 0) * (1 - 1 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_right hphase1 (by norm_num)
    _ = ∑ cands : Fin R → (Fin m → F),
          (if (∃ i : Fin R, cands i = M *ᵥ v) then
            (repeatDrawCircuit hm hn (fun _ => 0) w₀ G R).outputProb M v cands * (1 - 1 / 200 : ℝ)
          else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun cands _ => by split_ifs <;> ring
    _ ≤ ∑ cands : Fin R → (Fin m → F),
          (repeatDrawCircuit hm hn (fun _ => 0) w₀ G R).outputProb M v cands *
            ((phase2RunCircuit hm hn R L cands (600 * R + L)).mapOut (fun _ => 0)
              (fun s => s.2.2.2)).outputProb M v (M *ᵥ v) := by
        refine Finset.sum_le_sum fun cands _ => ?_
        rw [CtrlCircuit.mapOut_outputProb]
        split_ifs with hex
        · exact mul_le_mul_of_nonneg_left
            (phase2RunCircuit_goodTuple hm hn hR cands M v hex)
            (CtrlCircuit.outputProb_nonneg _ M v cands)
        · refine mul_nonneg (CtrlCircuit.outputProb_nonneg _ M v cands) ?_
          exact Finset.sum_nonneg fun s _ => by
            split_ifs
            · exact CtrlCircuit.outputProb_nonneg _ M v s
            · exact le_rfl

end TwoPhaseVerify

end Papers.arxiv_2510_15721

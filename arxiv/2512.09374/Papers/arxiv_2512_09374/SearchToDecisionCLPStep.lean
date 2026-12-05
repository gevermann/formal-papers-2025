module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2512_09374.SearchToDecisionCLPMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compositional Step-Run Calculus & Block Invariants for `fixedCardMachine`

Provides the compositional multi-step trace predicate `StepRun`, state/query length bounds,
block-compression invariants (`BlockCompressed`, `BlockEq`, `CompInv`), and the generic
binary-search trace lemma `run_binSearch` shared across the fixed-cardinality `CLP` simulation.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Compositional `StepRun` Calculus & Space/Bit Helpers -/

section StepRunCalculus

/-- Compositional multi-step trace specification for an implicit-query catalytic machine. -/
structure StepRun {σ ρ : Type*} (encS : σ ↪ List Bool) (encR : ρ ↪ List Bool)
    (M : CatalyticImplicitOracleMachine σ ρ) (A : Set (List Bool)) {c1 : ℕ}
    (qWord : σ → (Fin c1 → Bool) → List Bool) (input : List Bool)
    (c0 c1' : CatalyticImplicitOracleMachine.Cfg σ c1) (t Smax Qmax Tq Pmax : ℕ) : Prop where
  reaches : (M.step A qWord input)^[t] c0 = c1'
  notHalted : ∀ j < t, M.halted ((M.step A qWord input)^[j] c0).state = false
  stateLen : ∀ j ≤ t,
    (encS ((M.step A qWord input)^[j] c0).state).length ≤ Smax ∧
    (encR (M.qInit (((M.step A qWord input)^[j] c0).state, 0))).length ≤ Smax
  opOk : ∀ j < t, ∀ op, M.stepOp ((M.step A qWord input)^[j] c0).state = some op →
    op.IsOuterAllowed c1 ∧ op.scanPos ≤ Pmax
  qOk : ∀ j < t, M.stepOp ((M.step A qWord input)^[j] c0).state = none →
    (qWord ((M.step A qWord input)^[j] c0).state
      ((M.step A qWord input)^[j] c0).catTape).length ≤ Qmax ∧
    M.QReaderSpecAt encR input qWord ((M.step A qWord input)^[j] c0).state
      ((M.step A qWord input)^[j] c0).catTape Tq Smax Pmax

theorem StepRun.refl {σ ρ : Type*} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {M : CatalyticImplicitOracleMachine σ ρ} {A : Set (List Bool)} {c1 : ℕ}
    {qWord : σ → (Fin c1 → Bool) → List Bool} {input : List Bool}
    {c0 : CatalyticImplicitOracleMachine.Cfg σ c1} {Smax Qmax Tq Pmax : ℕ}
    (hS : (encS c0.state).length ≤ Smax ∧ (encR (M.qInit (c0.state, 0))).length ≤ Smax) :
    StepRun encS encR M A qWord input c0 c0 0 Smax Qmax Tq Pmax :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun j hj => by rw [Nat.le_zero.mp hj]; exact hS,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem StepRun.trans {σ ρ : Type*} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {M : CatalyticImplicitOracleMachine σ ρ} {A : Set (List Bool)} {c1 : ℕ}
    {qWord : σ → (Fin c1 → Bool) → List Bool} {input : List Bool}
    {c0 cMid c2 : CatalyticImplicitOracleMachine.Cfg σ c1} {t1 t2 Smax Qmax Tq Pmax : ℕ}
    (h1 : StepRun encS encR M A qWord input c0 cMid t1 Smax Qmax Tq Pmax)
    (h2 : StepRun encS encR M A qWord input cMid c2 t2 Smax Qmax Tq Pmax) :
    StepRun encS encR M A qWord input c0 c2 (t1 + t2) Smax Qmax Tq Pmax := by
  have hshift : ∀ j, t1 ≤ j →
      (M.step A qWord input)^[j] c0 = (M.step A qWord input)^[j - t1] cMid := fun j hj => by
    conv_lhs => rw [show j = (j - t1) + t1 by omega, Function.iterate_add_apply, h1.reaches]
  refine ⟨by rw [Nat.add_comm, Function.iterate_add_apply, h1.reaches, h2.reaches],
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases h : j < t1
    · exact h1.notHalted j h
    · rw [hshift j (by omega)]; exact h2.notHalted (j - t1) (by omega)
  · by_cases h : j ≤ t1
    · exact h1.stateLen j h
    · rw [hshift j (by omega)]; exact h2.stateLen (j - t1) (by omega)
  · by_cases h : j < t1
    · exact h1.opOk j h
    · rw [hshift j (by omega)]; exact h2.opOk (j - t1) (by omega)
  · by_cases h : j < t1
    · exact h1.qOk j h
    · rw [hshift j (by omega)]; exact h2.qOk (j - t1) (by omega)

theorem StepRun.single {σ ρ : Type*} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {M : CatalyticImplicitOracleMachine σ ρ} {A : Set (List Bool)} {c1 : ℕ}
    {qWord : σ → (Fin c1 → Bool) → List Bool} {input : List Bool}
    {c0 c1' : CatalyticImplicitOracleMachine.Cfg σ c1} {Smax Qmax Tq Pmax : ℕ}
    (hstep : M.step A qWord input c0 = c1')
    (hnh : M.halted c0.state = false)
    (hS0 : (encS c0.state).length ≤ Smax ∧ (encR (M.qInit (c0.state, 0))).length ≤ Smax)
    (hS1 : (encS c1'.state).length ≤ Smax ∧ (encR (M.qInit (c1'.state, 0))).length ≤ Smax)
    (hop : ∀ op, M.stepOp c0.state = some op → op.IsOuterAllowed c1 ∧ op.scanPos ≤ Pmax)
    (hqok : M.stepOp c0.state = none →
      (qWord c0.state c0.catTape).length ≤ Qmax ∧
      M.QReaderSpecAt encR input qWord c0.state c0.catTape Tq Smax Pmax) :
    StepRun encS encR M A qWord input c0 c1' 1 Smax Qmax Tq Pmax := by
  refine ⟨by simpa using hstep, fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hnh,
    fun j hj => ?_, fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hop,
    fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hqok⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact hS0
  · simpa [hstep] using hS1

theorem length_encFixedCardSt_le (s : FixedCardSt) (B : ℕ)
    (h0 : s.phase ≤ B) (h1 : s.n ≤ B) (h2 : s.m ≤ B) (h3 : s.bIn ≤ B) (h4 : s.kVal ≤ B)
    (h5 : s.mhi ≤ B) (h6 : s.bShiftPow ≤ B) (h7 : s.bStep ≤ B) (h8 : s.blk ≤ B)
    (h9 : s.e ≤ B) (h10 : s.lo ≤ B) (h11 : s.hi ≤ B) (h12 : s.w0 ≤ B) (h13 : s.idx ≤ B)
    (h14 : s.acc ≤ B) (h15 : s.pow2 ≤ B) (h16 : s.retPhase ≤ B) (h17 : s.qMode ≤ B) :
    (encFixedCardSt s).length ≤ 36 * (Nat.log2 B + 1) + 18 := by
  have hl : ∀ u, u ≤ B → (encNat u).length ≤ Nat.log2 B + 1 := fun _ hu => length_encNat_le_log2 hu
  have l0 := hl _ h0; have l1 := hl _ h1; have l2 := hl _ h2; have l3 := hl _ h3
  have l4 := hl _ h4; have l5 := hl _ h5; have l6 := hl _ h6; have l7 := hl _ h7
  have l8 := hl _ h8; have l9 := hl _ h9; have l10 := hl _ h10; have l11 := hl _ h11
  have l12 := hl _ h12; have l13 := hl _ h13; have l14 := hl _ h14; have l15 := hl _ h15
  have l16 := hl _ h16; have l17 := hl _ h17
  change (encList encNat s.toList).length ≤ _
  dsimp only [FixedCardSt.toList_eq]
  simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

theorem length_encSearchQSt_qInit_zero_le {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (τ : Fin cLen → Bool) (p : SearchQParams) (Bmax : ℕ)
    (hB : max (max (enc x).length cLen)
      (max (2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) 4) ≤ Bmax)
    (h : p.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∨
      (p.m = 0 ∧ p.bIn = 0 ∧ p.thr = 0)) :
    (encSearchQSt (searchQInit wSpec.bitPos (p, 0))).length ≤ 36 * (Nat.log2 Bmax + 1) + 18 := by
  rcases h with hv | ⟨hm0, hb0, hthr0⟩
  · obtain ⟨tq, _, _, _, _, hlen, _⟩ := searchQMachine_spec_of_valid wSpec x p τ hv 0
    have h0 := hlen 0 (Nat.zero_le tq)
    dsimp only [Function.iterate_zero_apply] at h0
    have hmono := ComputableInSpace.nat_log2_mono hB
    omega
  · rw [searchQInit_zero_of_m_zero _ p hm0 hb0 hthr0]
    have hB4 : 4 ≤ Bmax := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
    have hle : ∀ r : SearchQSt, r.mode ≤ 4 → r.addr = 0 → r.rem = 0 → r.carry = 0 →
        r.readLast = 0 → r.acc = 0 →
        (encSearchQSt r).length ≤ 36 * (Nat.log2 Bmax + 1) + 18 := by
      intro r hm ha hr hc hl hacc
      have h1 : (encNat r.mode).length ≤ Nat.log2 Bmax + 1 := length_encNat_le_log2 (hm.trans hB4)
      have h0 : (encNat 0).length ≤ Nat.log2 Bmax + 1 := length_encNat_le_log2 (Nat.zero_le _)
      change (encList encNat [r.mode, r.addr, r.rem, r.carry, r.readLast, r.acc]).length ≤ _
      rw [ha, hr, hc, hl, hacc]
      simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    by_cases h0 : 0 < p.n
    · simp only [h0, ↓reduceIte]; exact hle _ (by dsimp; omega) rfl rfl rfl rfl rfl
    · simp only [h0, ↓reduceIte]; exact hle _ (by dsimp; omega) rfl rfl rfl rfl rfl

theorem qOk_of_valid {α : Type} {enc : α ↪ List Bool} {mFn bInFn kFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (s : FixedCardSt) (τ : Fin cLen → Bool) (Bmax : ℕ)
    (hB : max (max (enc x).length cLen)
      (max (2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) 4) ≤ Bmax)
    (hv : s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen) :
    let n := (enc x).length
    let m := mFn n
    let bW := srchBFn m (bInFn n)
    (searchQWord wSpec x s.toQParams τ).length ≤ n + m * bW + bW ∧
    (fixedCardMachine mFn bInFn kFn wSpec.bitPos).QReaderSpecAt encSearchQSt (enc x)
      (fun s' τ' => searchQWord wSpec x s'.toQParams τ') s τ (bW + 1)
      (36 * (Nat.log2 Bmax + 1) + 18) (max n cLen) := by
  intro n m bW
  refine ⟨by
      rw [searchQWord_of_valid (hv := hv)]
      exact (length_encWeightedQueryFun _ _ _ _ _).le,
    ?_⟩
  intro pos _
  obtain ⟨tq, htq, hh, hpre, ho, hlen, hact⟩ :=
    searchQMachine_spec_of_valid wSpec x s.toQParams τ hv pos
  have hmono := ComputableInSpace.nat_log2_mono hB
  exact ⟨tq, htq, hh, hpre, ho, fun j hj => (hlen j hj).trans (by omega), hact⟩

theorem readCatNat_eq_of_testBit {cLen : ℕ} (τ : Fin cLen → Bool) (off b v : ℕ)
    (hbound : off + b ≤ cLen) (hv : v < 2 ^ b)
    (hbits : ∀ i (hi : i < b), τ ⟨off + i, by omega⟩ = Nat.testBit v i) :
    readCatNat τ off b = v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < b
  · rw [testBit_readCatNat τ off b i hi hbound, hbits i hi]
  · have hlt1 : readCatNat τ off b < 2 ^ i :=
      lt_of_lt_of_le (readCatNat_lt τ off b) (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem sum_testBit_two_pow (v : ℕ) :
    ∀ k, (∑ i ∈ Finset.range k, (Nat.testBit v i).toNat * 2 ^ i) = v % 2 ^ k := by
  intro k
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h0 | h1
    · simp [h0]
    · simp [h1, mul_comm]

end StepRunCalculus

/-! ### 2. Block Compression Invariants & Binary Search Helper -/

section FixedCardHelpers

/-- Block `blk` is compressed with threshold element `e₀ < m` relative to `τ₀`. -/
@[expose] def BlockCompressed {m cLen : ℕ} (τ₀ τ : Fin cLen → Bool) (blk e₀ : ℕ) : Prop :=
  let bIdx := srchBIdx m
  let bCat := srchBCat m
  let base := blk * srchBlockLen m
  e₀ < m ∧
  readCatNat τ (base + (m - 1) * bCat) bIdx = e₀ ∧
  (∀ slot < m, slot ≠ e₀ → slot ≠ m - 1 → ∀ j < bCat,
    ∀ h : base + slot * bCat + j < cLen,
      τ ⟨base + slot * bCat + j, h⟩ = τ₀ ⟨base + slot * bCat + j, h⟩) ∧
  (e₀ < m - 1 → ∀ j < bCat, ∀ h1 : base + e₀ * bCat + j < cLen,
    ∀ h2 : base + (m - 1) * bCat + j < cLen,
      τ ⟨base + e₀ * bCat + j, h1⟩ = τ₀ ⟨base + (m - 1) * bCat + j, h2⟩)

/-- Exact agreement of catalytic block `blk` between `τ` and `τ₀`. -/
@[expose] def BlockEq {m cLen : ℕ} (τ₀ τ : Fin cLen → Bool) (blk : ℕ) : Prop :=
  ∀ p : Fin cLen, blk * srchBlockLen m ≤ p.val → p.val < (blk + 1) * srchBlockLen m → τ p = τ₀ p

/-- Catalytic weight vector decoded from block `blk` of `τ₀`. -/
@[expose] def catBlockVec {m cLen : ℕ} (τ₀ : Fin cLen → Bool) (blk : ℕ) : Fin m → ℕ :=
  fun e => readCatNat τ₀ (blk * srchBlockLen m + e.val * srchBCat m) (srchBCat m)

/-- Combined block weight function `W_blk(e) = wIn(e) * 2^bShift + (vCat_blk(e) + 1)`. -/
@[expose] def blockWeight {m cLen : ℕ} (wIn : Fin m → ℕ) (τ₀ : Fin cLen → Bool) (blk : ℕ) :
    Fin m → ℕ :=
  combinedWeight wIn (catBlockVec τ₀ blk) (2 ^ srchBShift m)

theorem blockWeight_eq {m cLen : ℕ} (wIn : Fin m → ℕ) (τ₀ : Fin cLen → Bool) (blk : ℕ) :
    blockWeight wIn τ₀ blk = combinedWeight wIn (catBlockVec τ₀ blk) (2 ^ srchBShift m) := rfl

theorem blockWeight_lt_Mhi {m bIn cLen : ℕ} {wIn : Fin m → ℕ} (hw : ∀ e, wIn e < 2 ^ bIn)
    (τ₀ : Fin cLen → Bool) (blk : ℕ) (e : Fin m) :
    blockWeight wIn τ₀ blk e < 2 ^ (bIn + srchBShift m) :=
  combinedWeight_lt_two_pow hw
    (fun e' => readCatNat_lt τ₀ (blk * srchBlockLen m + e'.val * srchBCat m) (srchBCat m)) e

theorem subsetWeight_blockWeight_lt_Mhi {m bIn cLen : ℕ} {wIn : Fin m → ℕ}
    (hw : ∀ e, wIn e < 2 ^ bIn) (τ₀ : Fin cLen → Bool) (blk : ℕ) (y : Fin m → Bool) :
    subsetWeight (blockWeight wIn τ₀ blk) y < 2 ^ srchEHi m bIn := by
  have h1 := subsetWeight_le_mul (fun e => Nat.le_of_lt (blockWeight_lt_Mhi hw τ₀ blk e)) y
  have hm := lt_two_pow_srchBIdx m
  have h2 : m * 2 ^ (bIn + srchBShift m) < 2 ^ srchBIdx m * 2 ^ (bIn + srchBShift m) :=
    Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
  rw [← pow_add, show srchBIdx m + (bIn + srchBShift m) = srchEHi m bIn by
    dsimp only [srchEHi_eq]; omega] at h2
  omega

theorem slot_end_le {m cLen blk slot : ℕ} (hs : slot < m)
    (hblk : (blk + 1) * srchBlockLen m ≤ cLen) :
    blk * srchBlockLen m + slot * srchBCat m + srchBCat m ≤ cLen := by
  have h1 : (slot + 1) * srchBCat m ≤ m * srchBCat m := Nat.mul_le_mul_right _ hs
  have h2 : blk * srchBlockLen m + srchBlockLen m ≤ cLen := by simpa [Nat.succ_mul] using hblk
  dsimp only [srchBlockLen_eq] at h2 ⊢; rw [Nat.add_mul, one_mul] at h1; omega

/-- Uncompressed block `blk` produces `blockWeight` (mode 0) or single-entry updates (modes 1, 2).
-/
theorem searchQueryWeight_uncomp_eq {m cLen : ℕ} {wIn : Fin m → ℕ}
    {τ₀ τ : Fin cLen → Bool} {blk : ℕ} (heq : BlockEq (m := m) τ₀ τ blk)
    (hblk_c : (blk + 1) * srchBlockLen m ≤ cLen) (p : SearchQParams)
    (hblk : p.blk = blk) (hisC : p.isComp = 0)
    (hmk : p.modKind = 0 ∨ p.modKind = 1 ∨ p.modKind = 2) :
    searchQueryWeight wIn p τ =
      if p.modKind = 0 then blockWeight wIn τ₀ blk
      else if hlt : p.modIdx < m then
        Function.update (blockWeight wIn τ₀ blk) ⟨p.modIdx, hlt⟩
          (if p.modKind = 1 then p.w0 + 1 else 0)
      else blockWeight wIn τ₀ blk := by
  funext e
  unfold blockWeight catBlockVec; dsimp only [searchQueryWeight_eq, combinedWeight_eq]
  have hne4 : p.modKind ≠ 4 := by omega
  have hne5 : p.modKind ≠ 5 := by omega
  have hne3 : p.modKind ≠ 3 := by omega
  simp only [hne4, hne5, hne3, false_and, ↓reduceIte, hblk, hisC, show (0 : ℕ) ≠ 1 by omega]
  have hrc : readCatNat τ (blk * srchBlockLen m + e.val * srchBCat m) (srchBCat m) =
      readCatNat τ₀ (blk * srchBlockLen m + e.val * srchBCat m) (srchBCat m) := by
    have hse := slot_end_le e.isLt hblk_c
    refine readCatNat_congr hse hse fun j hj =>
      heq _ (Nat.le_add_right_of_le (Nat.le_add_right _ _)) ?_
    have h1 : (e.val + 1) * srchBCat m ≤ m * srchBCat m := Nat.mul_le_mul_right _ e.isLt
    dsimp only; dsimp only [srchBlockLen_eq]; rw [Nat.add_mul, one_mul] at h1 ⊢; omega
  rcases hmk with h0 | h1 | h2
  · simp [h0, hrc]
  · simp only [h1, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega, true_and, false_and,
      ↓reduceIte]
    by_cases hm : p.modIdx < m
    · simp only [hm, ↓reduceDIte]
      by_cases he : e.val = p.modIdx
      · have hfin : e = ⟨p.modIdx, hm⟩ := Fin.ext he
        simp [hfin]
      · have hfin : e ≠ ⟨p.modIdx, hm⟩ := fun h => he (congrArg Fin.val h)
        simp [he, Function.update_of_ne hfin, hrc]
    · have hne : e.val ≠ p.modIdx := by omega
      simp [hm, hne, hrc]
  · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, true_and, false_and,
      ↓reduceIte]
    by_cases hm : p.modIdx < m
    · simp only [hm, ↓reduceDIte]
      by_cases he : e.val = p.modIdx
      · have hfin : e = ⟨p.modIdx, hm⟩ := Fin.ext he
        simp [hfin]
      · have hfin : e ≠ ⟨p.modIdx, hm⟩ := fun h => he (congrArg Fin.val h)
        simp [he, Function.update_of_ne hfin, hrc]
    · have hne : e.val ≠ p.modIdx := by omega
      simp [hm, hne, hrc]

/-- Compressed block `blk` with `e₀` produces `W'` (mode 3) and `W''` (mode 2). -/
theorem searchQueryWeight_compressed_eq {m cLen : ℕ}
    {wIn : Fin m → ℕ} {τ₀ τ : Fin cLen → Bool} {blk e₀ : ℕ}
    (hc : BlockCompressed (m := m) τ₀ τ blk e₀) (hblk_c : (blk + 1) * srchBlockLen m ≤ cLen)
    (p : SearchQParams) (hblk : p.blk = blk) (hisC : p.isComp = 1)
    (hmi : p.modIdx = e₀) (hmk : p.modKind = 2 ∨ p.modKind = 3) :
    searchQueryWeight wIn p τ =
      Function.update (blockWeight wIn τ₀ blk) ⟨e₀, hc.1⟩
        (if p.modKind = 2 then 0 else 2 ^ srchEHi m p.bIn) := by
  funext e
  obtain ⟨he₀, _, hother, hswap⟩ := hc
  unfold blockWeight catBlockVec; dsimp only [searchQueryWeight_eq, combinedWeight_eq]
  have hne4 : p.modKind ≠ 4 := by omega
  have hne5 : p.modKind ≠ 5 := by omega
  have hne1 : p.modKind ≠ 1 := by omega
  simp only [hne4, hne5, hne1, false_and, ↓reduceIte, hblk, hisC, hmi]
  by_cases he : e.val = e₀
  · have hfin : e = ⟨e₀, he₀⟩ := Fin.ext he
    rcases hmk with h2 | h3
    · simp [h2, hfin]
    · simp [h3, show (3 : ℕ) ≠ 2 by omega, hfin]
  · have hfin : e ≠ ⟨e₀, he₀⟩ := fun h => he (congrArg Fin.val h)
    rw [Function.update_of_ne hfin]
    simp only [he, and_false, ↓reduceIte]
    congr 1; congr 1
    by_cases hlast : e.val = m - 1
    · simp only [hlast, and_self, ↓reduceIte]
      have he₀_lt : e₀ < m - 1 := by omega
      exact readCatNat_congr (slot_end_le he₀ hblk_c) (slot_end_le (by omega) hblk_c) fun j hj =>
        hswap he₀_lt j hj _ _
    · simp only [hlast, and_false, ↓reduceIte]
      exact readCatNat_congr (slot_end_le e.isLt hblk_c) (slot_end_le e.isLt hblk_c) fun j hj =>
        hother e.val e.isLt he hlast j hj _

/-- Writing outside block `blk` preserves `BlockCompressed` on `blk`. -/
theorem blockCompressed_update_outside {m cLen : ℕ} {τ₀ τ : Fin cLen → Bool}
    {blk e₀ : ℕ} (hc : BlockCompressed (m := m) τ₀ τ blk e₀)
    (pos : Fin cLen) (b : Bool)
    (hout : pos.val < blk * srchBlockLen m ∨ (blk + 1) * srchBlockLen m ≤ pos.val ∨
      pos.val = srchVramPos m blk) :
    BlockCompressed (m := m) τ₀ (Function.update τ pos b) blk e₀ := by
  obtain ⟨he₀, hidx, hother, hswap⟩ := hc
  have hdisj : ∀ slot < m, ∀ j < srchBCat m,
      (slot ≠ m - 1 ∨ j < srchBIdx m) →
      blk * srchBlockLen m + slot * srchBCat m + j ≠ pos.val := by
    intro slot hs j hj hcond heq
    have h1 : (slot + 1) * srchBCat m ≤ m * srchBCat m := Nat.mul_le_mul_right _ hs
    have hlo : blk * srchBlockLen m ≤ pos.val := by omega
    have hhi : pos.val < (blk + 1) * srchBlockLen m := by
      dsimp only [srchBlockLen_eq] at heq ⊢; rw [Nat.add_mul, one_mul] at h1 ⊢; omega
    rcases hout with h | h | hvram
    · omega
    · omega
    · dsimp only [srchVramPos_eq] at hvram
      rcases hcond with hne | hlt
      · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hsm : (slot + 1) * srchBCat m ≤ (m - 1) * srchBCat m :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hsm; omega
        · omega
      · have hsm : slot * srchBCat m ≤ (m - 1) * srchBCat m := Nat.mul_le_mul_right _ (by omega)
        omega
  refine ⟨he₀, ?_, ?_, ?_⟩
  · rw [← hidx]
    dsimp only [readCatNat_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j < srchBIdx m := Finset.mem_range.mp hj
    have hjc : j < srchBCat m := by dsimp only [srchBCat_eq]; omega
    by_cases hlt : blk * srchBlockLen m + (m - 1) * srchBCat m + j < cLen
    · simp only [hlt, ↓reduceDIte]
      have hne : (⟨blk * srchBlockLen m + (m - 1) * srchBCat m + j, hlt⟩ : Fin cLen) ≠ pos :=
        fun h => hdisj (m - 1) (by omega) j hjc (Or.inr hjb) (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
    · simp only [hlt, ↓reduceDIte]
  · intro slot hs hne1 hne2 j hj hlt
    have hne : (⟨blk * srchBlockLen m + slot * srchBCat m + j, hlt⟩ : Fin cLen) ≠ pos :=
      fun h => hdisj slot hs j hj (Or.inl hne2) (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    exact hother slot hs hne1 hne2 j hj hlt
  · intro he₀_lt j hj h1 h2
    have hne : (⟨blk * srchBlockLen m + e₀ * srchBCat m + j, h1⟩ : Fin cLen) ≠ pos :=
      fun h => hdisj e₀ he₀ j hj (Or.inl (by omega)) (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    exact hswap he₀_lt j hj h1 h2

/-- Generic binary search step-run for `phase 4`. -/
theorem run_binSearch {α : Type} {enc : α ↪ List Bool} {mFn bInFn kFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α)
    (hm : Monotone mFn) (hb : Monotone bInFn) (R : α × List Bool → Prop) {cLen : ℕ}
    (τ : Fin cLen → Bool) (out : List Bool) (Bmax : ℕ)
    (hB : max (max (enc x).length cLen)
      (max (2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) 4) ≤ Bmax)
    (s0 : FixedCardSt) (hph : s0.phase = 4)
    (hmEq : s0.m = mFn (enc x).length) (hbEq : s0.bIn = bInFn (enc x).length)
    (hlo_le : s0.lo ≤ s0.hi) (hhi_lt : s0.hi < 2 ^ srchBFn s0.m s0.bIn)
    (hValid : ∀ {lo' hi'}, s0.lo ≤ lo' → lo' ≤ hi' → hi' ≤ s0.hi →
      let s' := { s0 with lo := lo', hi := hi' }
      s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
      (encFixedCardSt s').length ≤ 36 * (Nat.log2 Bmax + 1) + 18 ∧
      (encFixedCardSt { s' with phase := s0.retPhase }).length ≤
        36 * (Nat.log2 Bmax + 1) + 18 ∧
      ({ s' with phase := s0.retPhase }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
        x cLen))
    (W : Fin (mFn (enc x).length) → ℕ)
    (hW : ∀ {lo' hi'}, s0.lo ≤ lo' → lo' ≤ hi' → hi' ≤ s0.hi →
      searchQueryWeight (wSpec.wIn x) ({ s0 with lo := lo', hi := hi' }).toQParams τ = W)
    (wStar : ℕ) (hw_ge : s0.lo ≤ wStar) (hw_le : wStar ≤ s0.hi)
    (hiff : ∀ t, s0.lo ≤ t → t ≤ s0.hi →
      ((∃ y : Fin (mFn (enc x).length) → Bool, R (x, List.ofFn y) ∧ subsetWeight W y ≤ t) ↔
        wStar ≤ t)) :
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun (s : FixedCardSt) τ' => searchQWord wSpec x s.toQParams τ'
    let bW := srchBFn s0.m s0.bIn
    let Qlen := (enc x).length + s0.m * bW + bW
    ∃ t ≤ bW + 2,
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s0, τ, out⟩ ⟨{ s0 with phase := s0.retPhase, lo := wStar, hi := wStar }, τ, out⟩
        t (36 * (Nat.log2 Bmax + 1) + 18) Qlen (bW + 1) (max (enc x).length cLen) := by
  intro M A qWord bW Qlen
  classical
  have hQok : ∀ s' : FixedCardSt,
      s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s' τ).length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s' τ (bW + 1)
        (36 * (Nat.log2 Bmax + 1) + 18) (max (enc x).length cLen) := fun s' hv' => by
    simpa [M, qWord, Qlen, bW, hmEq, hbEq] using
      qOk_of_valid (kFn := kFn) wSpec x s' τ Bmax hB hv'
  suffices hgen : ∀ (k : ℕ) (lo hi : ℕ), hi - lo < 2 ^ k → s0.lo ≤ lo → lo ≤ wStar →
      wStar ≤ hi → hi ≤ s0.hi →
      ∃ t ≤ k + 1,
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨{ s0 with lo := lo, hi := hi }, τ, out⟩
          ⟨{ s0 with phase := s0.retPhase, lo := wStar, hi := wStar }, τ, out⟩
          t (36 * (Nat.log2 Bmax + 1) + 18) Qlen (bW + 1) (max (enc x).length cLen) by
    have hd : s0.hi - s0.lo < 2 ^ bW := by dsimp [bW]; omega
    obtain ⟨t, ht, hrun⟩ := hgen bW s0.lo s0.hi hd le_rfl hw_ge hw_le le_rfl
    exact ⟨t, by omega, hrun⟩
  intro k
  induction k with
  | zero =>
    intro lo hi hd hlo1 hlo2 hhi1 hhi2
    have heq : lo = hi := by simp at hd; omega
    have hw : lo = wStar := by omega
    subst heq; subst hw
    obtain ⟨hv', hlen', hlenR, hvR⟩ := hValid hlo1 le_rfl hhi2
    refine ⟨1, by omega, StepRun.single ?_ (by simp [M, fixedCardMachine_halted, hph])
      ⟨hlen', length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hv')⟩
      ⟨hlenR, length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hvR)⟩
      (fun op hop => by
        simp only [M, fixedCardMachine_stepOp, hph, show (4 : ℕ) ≠ 0 by omega,
          show (4 : ℕ) ≠ 2 by omega, Nat.lt_irrefl, ↓reduceIte, Option.some.injEq] at hop
        subst hop; exact ⟨trivial, Nat.zero_le _⟩)
      (fun hnone => by simp [M, fixedCardMachine_stepOp, hph] at hnone)⟩
    unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]; simp [fixedCardMachine_halted,
      fixedCardMachine_stepOp, fixedCardMachine_next, hph, execCatOpSem_eq]
  | succ k ih =>
    intro lo hi hd hlo1 hlo2 hhi1 hhi2
    obtain ⟨hv', hlen', hlenR, hvR⟩ := hValid hlo1 (hlo2.trans hhi1) hhi2
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid_lo : s0.lo ≤ mid := by omega
      have hmid_hi : mid ≤ s0.hi := by omega
      have hmem_iff : qWord { s0 with lo := lo, hi := hi } τ ∈ A ↔ wStar ≤ mid := by
        dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hv')]
        change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
            (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb)
            (searchQueryOf wSpec x _ τ hv') ∈ _ ↔ _
        rw [mem_weightedDecisionOracle_iff]
        rw [mem_weightedDecisionLang_searchQueryOf]
        rw [hW hlo1 (hlo2.trans hhi1) hhi2]
        have hthr_eq : ({ s0 with lo := lo, hi := hi } : FixedCardSt).toQParams.thr = mid := by
          dsimp only [FixedCardSt.toQParams_eq]; simp [hph, mid]
        rw [hthr_eq]; exact hiff mid hmid_lo hmid_hi
      by_cases hwm : wStar ≤ mid
      · have hor : decide (qWord { s0 with lo := lo, hi := hi } τ ∈ A) = true :=
          decide_eq_true (hmem_iff.mpr hwm)
        rw [hph] at hor
        have hstep1 : M.step A qWord (enc x) ⟨{ s0 with lo := lo, hi := hi }, τ, out⟩ =
            ⟨{ s0 with lo := lo, hi := mid }, τ, out⟩ := by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
            show ¬ (4 : ℕ) = 99 by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 2 by omega, hlt, hor,
            Option.getD_some, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 3 by omega, mid]
        obtain ⟨hvN, hlenN, _, _⟩ := hValid hlo1 (by omega) hmid_hi
        have h1 := StepRun.single hstep1 (by simp [M, fixedCardMachine_halted, hph])
          ⟨hlen', length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hv')⟩
          ⟨hlenN, length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hvN)⟩
          (fun op hop => by simp [M, fixedCardMachine_stepOp, hph, hlt] at hop)
          (fun _ => hQok _ hv')
        obtain ⟨t2, ht2, h2⟩ := ih lo mid (by rw [pow_succ] at hd; omega) hlo1 hlo2 hwm hmid_hi
        exact ⟨1 + t2, by omega, h1.trans h2⟩
      · have hor : decide (qWord { s0 with lo := lo, hi := hi } τ ∈ A) = false :=
          decide_eq_false (mt hmem_iff.mp hwm)
        rw [hph] at hor
        have hstep1 : M.step A qWord (enc x) ⟨{ s0 with lo := lo, hi := hi }, τ, out⟩ =
            ⟨{ s0 with lo := mid + 1, hi := hi }, τ, out⟩ := by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
            show ¬ (4 : ℕ) = 99 by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 2 by omega, hlt, hor,
            Option.getD_some, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 3 by omega,
            show (0 : ℕ) ≠ 1 by omega, mid]
        obtain ⟨hvN, hlenN, _, _⟩ := hValid (lo' := mid + 1) (hi' := hi) (by omega) (by omega) hhi2
        have h1 := StepRun.single hstep1 (by simp [M, fixedCardMachine_halted, hph])
          ⟨hlen', length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hv')⟩
          ⟨hlenN, length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hvN)⟩
          (fun op hop => by simp [M, fixedCardMachine_stepOp, hph, hlt] at hop)
          (fun _ => hQok _ hv')
        obtain ⟨t2, ht2, h2⟩ :=
          ih (mid + 1) hi (by rw [pow_succ] at hd; omega) (by omega) (by omega) hhi1 hhi2
        exact ⟨1 + t2, by omega, h1.trans h2⟩
    · have heq : lo = hi := by omega
      have hw : lo = wStar := by omega
      subst heq; subst hw
      refine ⟨1, by omega, StepRun.single ?_ (by simp [M, fixedCardMachine_halted, hph])
        ⟨hlen', length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hv')⟩
        ⟨hlenR, length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB (Or.inl hvR)⟩
        (fun op hop => by
          simp only [M, fixedCardMachine_stepOp, hph, show (4 : ℕ) ≠ 0 by omega,
            show (4 : ℕ) ≠ 2 by omega, Nat.lt_irrefl, ↓reduceIte, Option.some.injEq] at hop
          subst hop; exact ⟨trivial, Nat.zero_le _⟩)
        (fun hnone => by simp [M, fixedCardMachine_stepOp, hph] at hnone)⟩
      unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]; simp [fixedCardMachine_halted,
        fixedCardMachine_stepOp, fixedCardMachine_next, hph, execCatOpSem_eq]

end FixedCardHelpers

section FixedCardSetupHelpers

/-- Compression invariant after compressing the first `blk` blocks (`0 .. blk - 1`). -/
@[expose] def CompInv {m cLen : ℕ} (F : Set (Fin m → Bool)) (wIn : Fin m → ℕ)
    (τ₀ : Fin cLen → Bool) (blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) : Prop :=
  blk ≤ m ∧
  (∀ j < blk, ∃ hj : eArr j < m,
    IsThresholdElement F (blockWeight wIn τ₀ j) ⟨eArr j, hj⟩ ∧
    BlockCompressed (m := m) τ₀ τ j (eArr j)) ∧
  (∀ j, blk ≤ j → j < m → BlockEq (m := m) τ₀ τ j) ∧
  (∀ p : Fin cLen, m * srchBlockLen m ≤ p.val → τ p = τ₀ p)

theorem compInv_zero_eq {m cLen : ℕ} {F : Set (Fin m → Bool)} {wIn : Fin m → ℕ}
    {τ₀ τ : Fin cLen → Bool} {eArr : ℕ → ℕ} (hm_pos : 0 < m)
    (hinv : CompInv F wIn τ₀ 0 τ eArr) : τ = τ₀ := by
  obtain ⟨_, _, hbeq, htail⟩ := hinv
  funext p
  by_cases hlt : p.val < m * srchBlockLen m
  · have hbl_pos : 0 < srchBlockLen m := by
      dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
    let j := p.val / srchBlockLen m
    have hj : j < m := Nat.div_lt_of_lt_mul (mul_comm m _ ▸ hlt)
    exact hbeq j (Nat.zero_le _) hj p (Nat.div_mul_le_self _ _) (by
      have := Nat.lt_div_mul_add hbl_pos (a := p.val)
      rw [Nat.succ_mul]; omega)
  · exact htail p (by omega)

theorem fixedCard_hv_def {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (x : α) {cLen : ℕ} (s : FixedCardSt)
    (h1 : s.n = (enc x).length) (h2 : s.m = mFn (enc x).length)
    (h3 : s.bIn = bInFn (enc x).length)
    (p2 : s.phase ≠ 2) (p4 : s.phase ≠ 4) (p6 : s.phase ≠ 6)
    (p9 : s.phase ≠ 9) (p13 : s.phase ≠ 13) (p22 : s.phase ≠ 22) :
    s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
  dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
  simp only [p2, p4, p6, p9, p13, p22, or_self, ↓reduceIte, h1, h2, h3]
  exact ⟨trivial, trivial, trivial, Nat.one_lt_two_pow (by dsimp only [srchBFn_eq]; omega),
    Nat.two_pow_pos _, fun h => by omega, fun h _ => absurd rfl h⟩

theorem fixedCard_hS_valid {α : Type} {enc : α ↪ List Bool} {mFn bInFn kFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (s : FixedCardSt) (τ' : Fin cLen → Bool) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := max (max n cLen) (max (2 ^ bW) (max (kFn n) 100))
    let Smax := 36 * (Nat.log2 Bmax + 1) + 18
    let Mhi := 2 ^ srchEHi m bIn
    let Bsh := 2 ^ srchBShift m
    let Bst := 2 ^ (bIn + srchBIdx m)
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    s.phase ≤ 99 → s.n = n → s.m = m → s.bIn = bIn → s.kVal = kFn n →
    s.mhi ≤ Mhi → s.bShiftPow ≤ Bsh → s.bStep ≤ Bst → s.blk ≤ m → s.e ≤ m →
    s.lo ≤ Mhi → s.hi ≤ Mhi → s.w0 ≤ Mhi → s.idx ≤ bW → s.acc ≤ Mhi →
    s.pow2 ≤ 2 ^ bW → s.retPhase ≤ 99 → s.qMode ≤ 5 →
    s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
    (encFixedCardSt s).length ≤ Smax ∧ (encSearchQSt (M.qInit (s, 0))).length ≤ Smax := by
  intro n m bIn bW Bmax Smax Mhi Bsh Bst M h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 hv
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax :=
    max_le_max_left _ (max_le_max_left _ (le_trans (by omega) (le_max_right _ _)))
  have hB_n : n ≤ Bmax := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB_w : 2 ^ bW ≤ Bmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_k : kFn n ≤ Bmax :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB_100 : 100 ≤ Bmax :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMhi_lt : Mhi < 2 ^ bW := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hBsh_le : Bsh ≤ Mhi := Nat.pow_le_pow_right (by omega) (by dsimp only [srchEHi_eq]; omega)
  have hBst_lt : Bst < Mhi := Nat.pow_lt_pow_right (by omega) (by
    dsimp only [srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]; omega)
  have hm_lt_B : m < 2 ^ bW :=
    lt_trans (lt_two_pow_srchBIdx m) (Nat.pow_lt_pow_right (by omega) (by
      unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega))
  have hbIn_lt_B : bIn < 2 ^ bW :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by
      unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega))
  have hbW_lt_B : bW < 2 ^ bW := Nat.lt_two_pow_self
  refine ⟨length_encFixedCardSt_le s Bmax (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    length_encSearchQSt_qInit_zero_le wSpec x τ' s.toQParams Bmax hB_base (Or.inl hv)⟩

end FixedCardSetupHelpers

end Papers.arxiv_2512_09374


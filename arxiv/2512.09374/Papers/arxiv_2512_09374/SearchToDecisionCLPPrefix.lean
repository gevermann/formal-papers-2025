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

public import Papers.arxiv_2512_09374.SearchToDecisionCLPDecomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix-Fixing Fallback Trace Lemma for `fixedCardMachine`

Proves `fixedCard_run_prefixFix`: phase 20..24 bit-by-bit prefix-fixing fallback when all `m`
catalytic blocks are compressed, chained with `fixedCard_run_decompress` back to `τ₀`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-- Phase 20..24 prefix-fixing fallback when all `m` blocks are compressed, chained with full
decompression back to `τ₀`. -/
theorem fixedCard_run_prefixFix {α : Type} {enc : α ↪ List Bool} {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length)
    (x : α) {cLen : ℕ}
    (hcLen : mFn (enc x).length * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ : Fin cLen → Bool) (hm_pos : 0 < mFn (enc x).length)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty)
    (hk_le : kFn (enc x).length ≤ mFn (enc x).length) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := max (max n cLen) (max (2 ^ bW) (max (kFn n) 100))
    let Qlen := n + m * bW + bW
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let target : List Bool → Prop := fun yList =>
      ∃ y : Fin m → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    ∀ (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) (s20 : FixedCardSt),
      s20.phase = 20 → s20.n = n → s20.m = m → s20.bIn = bIn →
      s20.kVal = kFn n → s20.mhi = 2 ^ srchEHi m bIn →
      s20.bShiftPow = 2 ^ srchBShift m → s20.bStep = 2 ^ (bIn + srchBIdx m) →
      s20.blk = m → s20.e ≤ m → s20.lo ≤ 2 ^ srchEHi m bIn →
      s20.hi ≤ 2 ^ srchEHi m bIn → s20.w0 ≤ 2 ^ srchEHi m bIn →
      s20.idx ≤ bW → s20.acc ≤ 2 ^ srchEHi m bIn → s20.pow2 ≤ 2 ^ bW →
      s20.retPhase ≤ 99 → s20.qMode ≤ 5 →
      CompInv {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ m τ eArr →
      ∃ t ≤ (bW + 4 * m + 8) + m * (srchBIdx m + 2 * bW + 4 * srchBCat m + 16) + 1,
        ∃ (sEnd : FixedCardSt) (outF : List Bool),
          sEnd.phase = 99 ∧ ValidSearchOutput encBits target outF ∧
          StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s20, τ, []⟩ ⟨sEnd, τ₀, outF⟩ t
            (36 * (Nat.log2 Bmax + 1) + 18) Qlen (bW + 1) (max n cLen) := by
  classical
  intro n m bIn bW Bmax Qlen M A qWord target
  set Smax := 36 * (Nat.log2 Bmax + 1) + 18
  set Pmax := max n cLen
  set F : Set (Fin m → Bool) := {z : Fin m → Bool | R (x, List.ofFn z)}
  set bIdx := srchBIdx m
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  set Bsh := 2 ^ bShift
  set Bst := 2 ^ (bIn + bIdx)
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax :=
    max_le_max_left _ (max_le_max_left _ (le_trans (by omega) (le_max_right _ _)))
  have hMhi_lt : Mhi < 2 ^ bW := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hMhi_lt' : Mhi + 1 < 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by
    have h2 : 2 ≤ Mhi := by
      have h1 : 1 ≤ eHi := by dsimp only [eHi, srchEHi_eq, srchBShift_eq]; omega
      exact Nat.pow_le_pow_right (n := 2) (by omega) h1
    have hmul : 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) = 2 * Mhi := by
      change 2 ^ (eHi + 1) = 2 * 2 ^ eHi; rw [pow_succ']
    omega
  have hBst_lt : Bst < Mhi := Nat.pow_lt_pow_right (by omega) (by
    dsimp only [eHi, bShift, bCat, bIdx, srchEHi_eq, srchBShift_eq, srchBCat_eq,
      srchBIdx_eq]; omega)
  have hBst_bound : ∀ y : Fin m → Bool, subsetWeight (wSpec.wIn x) y < Bst := fun y => by
    have hle := subsetWeight_le_mul (fun e => Nat.le_of_lt (wSpec.wIn_lt x e)) y
    have hmul : m * 2 ^ bIn < 2 ^ bIdx * 2 ^ bIn :=
      Nat.mul_lt_mul_of_pos_right (lt_two_pow_srchBIdx m) (Nat.two_pow_pos _)
    rw [← pow_add, add_comm bIdx bIn] at hmul; exact lt_of_le_of_lt hle hmul
  have hQok : ∀ s τ', s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s τ').length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s τ' (bW + 1) Smax Pmax :=
    fun s τ' hv => qOk_of_valid (kFn := kFn) wSpec x s τ' Bmax hB_base hv
  have hS_valid : ∀ (s : FixedCardSt) (τ' : Fin cLen → Bool),
      s.phase ≤ 99 → s.n = n → s.m = m → s.bIn = bIn → s.kVal = kFn n →
      s.mhi ≤ Mhi → s.bShiftPow ≤ Bsh → s.bStep ≤ Bst → s.blk ≤ m → s.e ≤ m →
      s.lo ≤ Mhi → s.hi ≤ Mhi → s.w0 ≤ Mhi → s.idx ≤ bW → s.acc ≤ Mhi →
      s.pow2 ≤ 2 ^ bW → s.retPhase ≤ 99 → s.qMode ≤ 5 →
      s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (encFixedCardSt s).length ≤ Smax ∧ (encSearchQSt (M.qInit (s, 0))).length ≤ Smax :=
    fixedCard_hS_valid (kFn := kFn) wSpec x
  have hv_def := fun (s : FixedCardSt) =>
    fixedCard_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x s
  let mkS (ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' : ℕ) : FixedCardSt :=
    ⟨ph, n, m, bIn, kFn n, Mhi, Bsh, Bst, blk', e', lo', hi', w0', idx', acc', pow2', ret', qm'⟩
  have hv_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm',
      ph ≠ 2 → ph ≠ 4 → ph ≠ 6 → ph ≠ 9 → ph ≠ 13 → ph ≠ 22 →
      (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
        (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
    fun ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' p2 p4 p6 p9 p13 p22 =>
      hv_def _ rfl rfl rfl p2 p4 p6 p9 p13 p22
  have hS_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' (τ' : Fin cLen → Bool),
      ph ≤ 99 → blk' ≤ m → e' ≤ m → lo' ≤ Mhi → hi' ≤ Mhi → w0' ≤ Mhi →
      idx' ≤ bW → acc' ≤ Mhi → pow2' ≤ 2 ^ bW → ret' ≤ 99 → qm' ≤ 5 →
      (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
        (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (encFixedCardSt (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm')).length ≤ Smax ∧
      (encSearchQSt (M.qInit (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm', 0))).length ≤
        Smax :=
    fun ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' τ' hph hblk' he' hlo' hhi' hw0' hidx' hacc'
      hpow' hret' hqm' hv =>
      hS_valid _ τ' hph rfl rfl rfl rfl le_rfl le_rfl le_rfl hblk' he' hlo' hhi' hw0' hidx' hacc'
        hpow' hret' hqm' hv
  let CompInv (blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) : Prop :=
    Papers.arxiv_2512_09374.CompInv F (wSpec.wIn x) τ₀ blk τ eArr
  intro τ eArr s20 hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1 hw01 hidx1
    hacc1 hpow1 hret1 hqm1 hinv
  rcases s20 with ⟨ph0, n0, m0, bIn0, k0, mhi0, bsh0, bst0, blk0, e0, lo0, hi0, w00, idx0,
    acc0, pow0, ret0, qm0⟩
  dsimp only at hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1
  dsimp only at he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
  subst hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1
  have hk_le_m : kFn n ≤ m := hk_le
  have hS20 := hS_mk 20 m e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 τ (by decide) le_rfl
    he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
    (hv_mk 20 m e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
  let s4P : FixedCardSt := mkS 4 m e0 0 (Bst - 1) w00 idx0 acc0 pow0 21 4
  have hS4P_valid : ∀ {lo' hi'}, 0 ≤ lo' → lo' ≤ hi' → hi' ≤ Bst - 1 →
      let s' := { s4P with lo := lo', hi := hi' }
      s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
      (encFixedCardSt s').length ≤ Smax ∧
      (encFixedCardSt { s' with phase := 21 }).length ≤ Smax ∧
      ({ s' with phase := 21 }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
        x cLen) := by
    intro lo' hi' _ _ hhi' s'
    have hs'_eq : s' = mkS 4 m e0 lo' hi' w00 idx0 acc0 pow0 21 4 := rfl
    have hs21_eq : { s' with phase := 21 } = mkS 21 m e0 lo' hi' w00 idx0 acc0 pow0 21 4 := rfl
    have hv' : (mkS 4 m e0 lo' hi' w00 idx0 acc0 pow0 21 4).toQParams.Valid
        (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
      dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
      simp only [mkS, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, by omega, by omega, fun h => by omega, fun h _ => absurd rfl h⟩
    have hv21 := hv_mk 21 m e0 lo' hi' w00 idx0 acc0 pow0 21 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    refine ⟨hs'_eq.symm ▸ hv',
      (hS_mk 4 m e0 lo' hi' w00 idx0 acc0 pow0 21 4 τ (by decide) le_rfl he1 (by omega)
        (by omega) hw01 hidx1 hacc1 hpow1 (by decide) (by decide) hv').1,
      (hS_mk 21 m e0 lo' hi' w00 idx0 acc0 pow0 21 4 τ (by decide) le_rfl he1 (by omega)
        (by omega) hw01 hidx1 hacc1 hpow1 (by decide) (by decide) hv21).1,
      hs21_eq.symm ▸ hv21⟩
  have h20_4 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨mkS 20 m e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0, τ, []⟩ ⟨s4P, τ, []⟩
      1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
      simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s4P, mkS,
        execCatOpSem_eq])
      (by simp [M, fixedCardMachine_halted, mkS]) hS20
      ⟨(hS4P_valid le_rfl (Nat.zero_le _) le_rfl).2.1,
        length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
          (Or.inl (hS4P_valid le_rfl (Nat.zero_le _) le_rfl).1)⟩
      (fun op hop => by
        simp only [M, fixedCardMachine_stepOp, mkS, show (20 : ℕ) ≠ 0 by decide,
          show (20 : ℕ) ≠ 2 by decide, show (20 : ℕ) ≠ 4 by decide,
          show (20 : ℕ) ≠ 6 by decide, show (20 : ℕ) ≠ 7 by decide,
          show (20 : ℕ) ≠ 8 by decide, show (20 : ℕ) ≠ 9 by decide,
          show (20 : ℕ) ≠ 10 by decide, show (20 : ℕ) ≠ 11 by decide,
          show (20 : ℕ) ≠ 12 by decide, show (20 : ℕ) ≠ 13 by decide,
          show (20 : ℕ) ≠ 14 by decide, show (20 : ℕ) ≠ 16 by decide,
          show (20 : ℕ) ≠ 19 by decide, show (20 : ℕ) ≠ 26 by decide,
          show (20 : ℕ) ≠ 27 by decide, show (20 : ℕ) ≠ 21 by decide,
          show (20 : ℕ) ≠ 22 by decide, show (20 : ℕ) ≠ 23 by decide,
          show (20 : ℕ) ≠ 24 by decide, show (20 : ℕ) ≠ 25 by decide, ↓reduceIte,
          Option.some.injEq] at hop
        subst hop; exact ⟨trivial, Nat.zero_le _⟩)
      (fun hnone => by simp [M, fixedCardMachine_stepOp, mkS] at hnone)
  set wMin := minSubsetWeight F (wSpec.wIn x)
  have hwMin_lt : wMin < Bst := by
    obtain ⟨⟨y0, hy0, hy0w⟩, _⟩ := minSubsetWeight_spec hne (W := wSpec.wIn x)
    change minSubsetWeight F (wSpec.wIn x) < Bst
    rw [← hy0w]; exact hBst_bound y0
  let s21 : FixedCardSt := mkS 21 m e0 wMin wMin w00 idx0 acc0 pow0 21 4
  have hbinP : ∃ t ≤ bW + 2,
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s4P, τ, []⟩ ⟨s21, τ, []⟩ t Smax Qlen (bW + 1) Pmax := by
    have hrun := run_binSearch (kFn := kFn) wSpec x hm hb R τ [] Bmax hB_base s4P rfl
      rfl rfl (Nat.zero_le _)
        (by dsimp [s4P, mkS]; exact (Nat.sub_le _ _).trans_lt (hBst_lt.trans hMhi_lt))
        hS4P_valid (wSpec.wIn x)
      (fun {lo' hi'} _ _ _ => by
        funext e; dsimp only [searchQueryWeight_eq, FixedCardSt.toQParams_eq]; simp [s4P, mkS])
      wMin (Nat.zero_le _) (by dsimp [s4P, mkS]; omega)
      (fun t _ _ => by
        obtain ⟨⟨y0, hy0, hy0w⟩, hle⟩ := minSubsetWeight_spec hne (W := wSpec.wIn x)
        exact ⟨fun ⟨y, hy, hyw⟩ => (hle y hy).trans hyw,
          fun ht => ⟨y0, hy0, hy0w.le.trans ht⟩⟩)
    simpa [s4P, s21, mkS, bW, Smax, Qlen, Pmax] using hrun
  obtain ⟨tP, htP, hrunP⟩ := hbinP
  let s22 (ph e' lo' acc' : ℕ) : FixedCardSt :=
    mkS ph m e' lo' wMin wMin idx0 acc' pow0 21 4
  have hm_le_Mhi : m ≤ Mhi := by
    have h1 : m < 2 ^ bIdx := lt_two_pow_srchBIdx m
    have h2 : 2 ^ bIdx ≤ Mhi := Nat.pow_le_pow_right (by omega) (by
      dsimp only [eHi, bIdx, srchEHi_eq]; omega)
    omega
  have hS22 : ∀ (ph e' lo' acc' : ℕ) (τ' : Fin cLen → Bool),
      (ph = 22 ∨ ph = 23 ∨ ph = 24 ∨ ph = 15) → e' ≤ m → lo' ≤ Mhi → acc' ≤ m →
      (s22 ph e' lo' acc').toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
      (encFixedCardSt (s22 ph e' lo' acc')).length ≤ Smax ∧
      (encSearchQSt (M.qInit (s22 ph e' lo' acc', 0))).length ≤ Smax := by
    intro ph e' lo' acc' τ' hph' he' hlo' hacc'
    have hv' : (s22 ph e' lo' acc').toQParams.Valid
        (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
      rcases hph' with rfl | rfl | rfl | rfl
      · dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [s22, mkS, show (22 : ℕ) ≠ 2 by decide, show (22 : ℕ) ≠ 4 by decide,
          show (22 : ℕ) ≠ 6 by decide, show (22 : ℕ) ≠ 9 by decide,
          show (22 : ℕ) ≠ 13 by decide, or_self, ↓reduceIte]
        have hthr_lt : (kFn n - acc' - 1) * Bst + wMin < 2 ^ bW := by
          have h1 : (kFn n - acc' - 1) * Bst ≤ m * Bst := Nat.mul_le_mul_right _ (by omega)
          have h2 : m * Bst < 2 ^ bIdx * Bst :=
            Nat.mul_lt_mul_of_pos_right (lt_two_pow_srchBIdx m) (Nat.two_pow_pos _)
          have h3 : 2 ^ bIdx * Bst + Bst ≤ 2 ^ bW := by
            dsimp [Bst]; rw [← pow_add]
            have h4 : 2 ^ (bIdx + (bIn + bIdx)) + 2 ^ (bIn + bIdx) ≤
                2 ^ (bIdx + (bIn + bIdx) + 1) := by
              rw [pow_succ, mul_two]
              exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by omega)) _
            exact h4.trans (Nat.pow_le_pow_right (by omega) (by
              dsimp only [bW, bShift, bCat, srchBFn_eq, srchEHi_eq, srchBShift_eq,
                srchBCat_eq]; omega))
          omega
        exact ⟨rfl, rfl, rfl, by omega, hthr_lt, fun _ => ⟨he', hcLen⟩,
          fun _ h5 => absurd rfl h5⟩
      · exact hv_mk 23 m e' lo' wMin wMin idx0 acc' pow0 21 4 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact hv_mk 24 m e' lo' wMin wMin idx0 acc' pow0 21 4 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact hv_mk 15 m e' lo' wMin wMin idx0 acc' pow0 21 4 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
    exact ⟨hv', hS_mk ph m e' lo' wMin wMin idx0 acc' pow0 21 4 τ'
      (by rcases hph' with rfl | rfl | rfl | rfl <;> decide) le_rfl he' hlo'
      (by omega) (by omega) hidx1 (by omega) hpow1 (by decide) (by decide) hv'⟩
  have h21_22 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨s21, τ, []⟩ ⟨s22 22 0 wMin 0, τ, [true]⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
      simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s21, s22, mkS,
        execCatOpSem_eq])
      (by simp [M, fixedCardMachine_halted, s21, mkS])
      ⟨(hS4P_valid (Nat.zero_le wMin) le_rfl (by omega)).2.2.1,
        length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
          (Or.inl (hS4P_valid (Nat.zero_le wMin) le_rfl (by omega)).2.2.2)⟩
      (hS22 22 0 wMin 0 τ (Or.inl rfl) (Nat.zero_le _) (by omega) (Nat.zero_le _)).2
      (fun op hop => by
        simp only [M, fixedCardMachine_stepOp, s21, mkS, show (21 : ℕ) ≠ 0 by decide,
          show (21 : ℕ) ≠ 2 by decide, show (21 : ℕ) ≠ 4 by decide,
          show (21 : ℕ) ≠ 6 by decide, show (21 : ℕ) ≠ 7 by decide,
          show (21 : ℕ) ≠ 8 by decide, show (21 : ℕ) ≠ 9 by decide,
          show (21 : ℕ) ≠ 10 by decide, show (21 : ℕ) ≠ 11 by decide,
          show (21 : ℕ) ≠ 12 by decide, show (21 : ℕ) ≠ 13 by decide,
          show (21 : ℕ) ≠ 14 by decide, show (21 : ℕ) ≠ 16 by decide,
          show (21 : ℕ) ≠ 19 by decide, show (21 : ℕ) ≠ 26 by decide,
          show (21 : ℕ) ≠ 27 by decide, ↓reduceIte, Option.some.injEq] at hop
        subst hop; exact ⟨trivial, Nat.zero_le _⟩)
      (fun hnone => by simp [M, fixedCardMachine_stepOp, s21, mkS] at hnone)
  -- Prefix-fixing loop over `k = 0 .. m`:
  have hpref_loop : ∀ k ≤ m, ∃ (τk : Fin cLen → Bool) (lok : ℕ) (pref : ℕ → Bool),
      lok ≤ Mhi ∧ CompInv m τk eArr ∧
      (∀ i < k, ∀ hi : srchVramPos m i < cLen, τk ⟨srchVramPos m i, hi⟩ = pref i) ∧
      (∃ y ∈ F, (∀ u : Fin m, u.val < k → y u = pref u.val) ∧
        subsetWeight (wSpec.wIn x) y = wMin) ∧
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s22 22 0 wMin 0, τ, [true]⟩
        ⟨s22 22 k lok (∑ i ∈ Finset.range k, if pref i = true then 1 else 0),
          τk, true :: List.ofFn (fun i : Fin k => pref i.val)⟩
        (3 * k) Smax Qlen (bW + 1) Pmax := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨⟨y0, hy0, hy0w⟩, _⟩ := minSubsetWeight_spec hne (W := wSpec.wIn x)
      refine ⟨τ, wMin, fun _ => false, by omega, hinv,
        fun _ h => absurd h (Nat.not_lt_zero _),
        ⟨y0, hy0, fun _ h => absurd h (Nat.not_lt_zero _), hy0w⟩, ?_⟩
      simpa using StepRun.refl (hS22 22 0 wMin 0 τ (Or.inl rfl) (Nat.zero_le _)
        (by omega) (Nat.zero_le _)).2
    | succ k ihk =>
      obtain ⟨τk, lok, pref, hlok, hinvk, hvramk, hexk, hrunk⟩ := ihk (by omega)
      have hklt : k < m := by omega
      set ones := ∑ i ∈ Finset.range k, if pref i = true then 1 else 0
      have hones_le : ones ≤ k := by
        calc ones ≤ ∑ _i ∈ Finset.range k, 1 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = k := by simp
      have hones_le_m : ones ≤ m := by omega
      have hvram_lt : srchVramPos m k < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos hklt) hcLen
      have hScur := hS22 22 k lok ones τk (Or.inl rfl) (by omega) hlok hones_le_m
      -- Determine the next bit `bNext` and step `phase 22 -> 23`:
      have h22_23 : ∃ bNext : Bool,
          (∃ y ∈ F, (∀ u : Fin m, u.val < k → y u = pref u.val) ∧
            y ⟨k, hklt⟩ = bNext ∧ subsetWeight (wSpec.wIn x) y = wMin) ∧
          StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s22 22 k lok ones, τk, true :: List.ofFn (fun i : Fin k => pref i.val)⟩
            ⟨s22 23 k (if bNext then 1 else 0) ones,
              τk, true :: List.ofFn (fun i : Fin k => pref i.val)⟩
            1 Smax Qlen (bW + 1) Pmax := by
        by_cases hcap : ones + 1 ≤ kFn n
        · have hW5 : searchQueryWeight (wSpec.wIn x) (s22 22 k lok ones).toQParams τk =
              prefixFixWeight (wSpec.wIn x) Bst k pref := by
            funext e
            dsimp only [searchQueryWeight_eq, prefixFixWeight_eq, FixedCardSt.toQParams_eq]
            simp only [s22, mkS, show (22 : ℕ) ≠ 2 by decide,
              show (22 : ℕ) ≠ 4 by decide, show (22 : ℕ) ≠ 6 by decide,
              show (22 : ℕ) ≠ 13 by decide, show (22 : ℕ) ≠ 9 by decide, or_self, ↓reduceIte,
              show (5 : ℕ) ≠ 4 by decide, Bst, bIdx]
            by_cases h1 : k < e.val
            · simp only [h1, ↓reduceIte]; rfl
            · by_cases h2 : e.val < k
              · have hvp : srchVramPos m e.val < cLen :=
                  lt_of_lt_of_le (srchVramPos_lt hm_pos e.isLt) hcLen
                simp only [h1, h2, ↓reduceIte]
                change wSpec.wIn x e + (if h : srchVramPos m e.val < cLen then
                    if τk ⟨srchVramPos m e.val, h⟩ then 0 else 2 else 2) *
                    2 ^ (bIn + srchBIdx m) =
                  wSpec.wIn x e + (if pref e.val = true then 0 else 2) * 2 ^ (bIn + srchBIdx m)
                rw [dite_eq_left hvp, hvramk e.val h2 hvp]
              · simp only [h1, h2, ↓reduceIte]; rfl
          have hmem5 : qWord (s22 22 k lok ones) τk ∈ A ↔
              ∃ y ∈ F, (∀ u : Fin m, u.val < k → y u = pref u.val) ∧
                y ⟨k, hklt⟩ = true ∧ subsetWeight (wSpec.wIn x) y = wMin := by
            dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hScur.1)]
            change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
                (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb)
                (srchBFn_mono hm hb) (searchQueryOf wSpec x _ τk hScur.1) ∈ _ ↔ _
            rw [mem_weightedDecisionOracle_iff]
            rw [mem_weightedDecisionLang_searchQueryOf]
            rw [hW5]
            have hthr5 : (s22 22 k lok ones).toQParams.thr = (kFn n - ones - 1) * Bst + wMin := by
              dsimp only [FixedCardSt.toQParams_eq]; simp [s22, mkS]
            rw [hthr5]
            exact prefixWeight_le_iff hklt (fun y hy => hcard x y hy)
              (fun y _ => hBst_bound y) pref hne hexk hcap
          set bNext := decide (qWord (s22 22 k lok ones) τk ∈ A)
          have hexNext : ∃ y ∈ F, (∀ u : Fin m, u.val < k → y u = pref u.val) ∧
              y ⟨k, hklt⟩ = bNext ∧ subsetWeight (wSpec.wIn x) y = wMin := by
            by_cases hq : qWord (s22 22 k lok ones) τk ∈ A
            · have hbT : bNext = true := decide_eq_true hq
              rw [hbT]; exact hmem5.mp hq
            · have hbF : bNext = false := decide_eq_false hq
              obtain ⟨y, hyF, hyp, hyw⟩ := hexk
              have hyk : y ⟨k, hklt⟩ = false := by
                cases h : y ⟨k, hklt⟩
                · rfl
                · exact absurd (hmem5.mpr ⟨y, hyF, hyp, h, hyw⟩) hq
              exact ⟨y, hyF, hyp, by rw [hbF, hyk], hyw⟩
          have hcapLt : ones < kFn n := by omega
          refine ⟨bNext, hexNext, StepRun.single (by
            unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
            simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s22, mkS,
              hklt, hcapLt, bNext])
            (by simp [M, fixedCardMachine_halted, s22, mkS]) hScur.2
            (hS22 23 k (if bNext then 1 else 0) ones τk (Or.inr (Or.inl rfl)) (by omega)
              (by split_ifs <;> omega) hones_le_m).2
            (fun op hop => by
              simp [M, fixedCardMachine_stepOp, s22, mkS, hklt, hcapLt] at hop)
            (fun _ => hQok (s22 22 k lok ones) τk hScur.1)⟩
        · obtain ⟨y, hyF, hyp, hyw⟩ := hexk
          have hyk : y ⟨k, hklt⟩ = false := by
            cases h : y ⟨k, hklt⟩
            · rfl
            · exfalso
              have hones_y : ones ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < k),
                  if y u = true then 1 else 0 := by
                dsimp [ones]
                rw [← Finset.card_filter, ← Finset.sum_filter]
                simp only [Finset.sum_const, smul_eq_mul, mul_one]
                have heq_card : ((Finset.range k).filter (fun i => pref i = true)).card =
                    ((Finset.univ.filter fun u : Fin m => u.val < k).filter
                      fun u => y u = true).card := by
                  refine Finset.card_bij (fun i hi => ⟨i,
                      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans hklt⟩)
                    (fun i hi => by
                      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
                        true_and] at hi ⊢
                      exact ⟨hi.1, (hyp ⟨i, hi.1.trans hklt⟩ hi.1).trans hi.2⟩)
                    (fun _ _ _ _ h => congrArg Fin.val h)
                    (fun u hu => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_range] at hu ⊢
                      exact ⟨u.val, ⟨hu.1, (hyp u hu.1).symm.trans hu.2⟩, rfl⟩)
                omega
              have htot : ones + 1 ≤ hammingWeight y := by
                dsimp only [hammingWeight_eq]
                have hsub : insert ⟨k, hklt⟩ (Finset.univ.filter fun u : Fin m => u.val < k) ⊆
                    Finset.univ := Finset.subset_univ _
                have hnot : (⟨k, hklt⟩ : Fin m) ∉
                    Finset.univ.filter fun u : Fin m => u.val < k := by simp
                have hsum := Finset.sum_le_sum_of_subset (f := fun u : Fin m =>
                  if y u = true then 1 else 0) hsub
                rw [Finset.sum_insert hnot, h] at hsum
                simp only [↓reduceIte] at hsum; omega
              have hcy : hammingWeight y = kFn n := hcard x y hyF; omega
          have hcapNot : ¬ ones < kFn n := by omega
          refine ⟨false, ⟨y, hyF, hyp, hyk, hyw⟩, StepRun.single (by
            unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
            simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s22, mkS,
              hklt, hcapNot, execCatOpSem_eq])
            (by simp [M, fixedCardMachine_halted, s22, mkS]) hScur.2
            (hS22 23 k 0 ones τk (Or.inr (Or.inl rfl)) (by omega) (Nat.zero_le _)
              hones_le_m).2
            (fun op hop => by
              simp only [M, fixedCardMachine_stepOp, s22, mkS,
                show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 2 by decide,
                show (22 : ℕ) ≠ 4 by decide, show (22 : ℕ) ≠ 6 by decide,
                show (22 : ℕ) ≠ 7 by decide, show (22 : ℕ) ≠ 8 by decide,
                show (22 : ℕ) ≠ 9 by decide, show (22 : ℕ) ≠ 10 by decide,
                show (22 : ℕ) ≠ 11 by decide, show (22 : ℕ) ≠ 12 by decide,
                show (22 : ℕ) ≠ 13 by decide, show (22 : ℕ) ≠ 14 by decide,
                show (22 : ℕ) ≠ 16 by decide, show (22 : ℕ) ≠ 19 by decide,
                show (22 : ℕ) ≠ 26 by decide, show (22 : ℕ) ≠ 27 by decide,
                show (22 : ℕ) ≠ 21 by decide, hklt, hcap, and_false, ↓reduceIte,
                Option.some.injEq] at hop
              subst hop; exact ⟨trivial, Nat.zero_le _⟩)
            (fun hnone => by
              simp [M, fixedCardMachine_stepOp, s22, mkS, hklt, hcapNot] at hnone)⟩
      obtain ⟨bNext, hexNext, hstep22⟩ := h22_23
      -- Step `phase 23 -> 24`: write `bNext` at `srchVramPos m k`.
      set τk1 := Function.update τk ⟨srchVramPos m k, hvram_lt⟩ bNext
      have hstep23 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s22 23 k (if bNext then 1 else 0) ones,
            τk, true :: List.ofFn (fun i : Fin k => pref i.val)⟩
          ⟨s22 24 k (if bNext then 1 else 0) ones,
            τk1, true :: List.ofFn (fun i : Fin k => pref i.val)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s22,
            mkS, show (23 : ℕ) ≠ 99 by decide, decide_false,
            Bool.false_eq_true, ↓reduceIte, show (23 : ℕ) ≠ 0 by decide,
            show (23 : ℕ) ≠ 1 by decide, show (23 : ℕ) ≠ 2 by decide,
            show (23 : ℕ) ≠ 3 by decide, show (23 : ℕ) ≠ 4 by decide,
            show (23 : ℕ) ≠ 5 by decide, show (23 : ℕ) ≠ 6 by decide,
            show (23 : ℕ) ≠ 7 by decide, show (23 : ℕ) ≠ 8 by decide,
            show (23 : ℕ) ≠ 9 by decide, show (23 : ℕ) ≠ 10 by decide,
            show (23 : ℕ) ≠ 11 by decide, show (23 : ℕ) ≠ 12 by decide,
            show (23 : ℕ) ≠ 13 by decide, show (23 : ℕ) ≠ 14 by decide,
            show (23 : ℕ) ≠ 15 by decide, show (23 : ℕ) ≠ 16 by decide,
            show (23 : ℕ) ≠ 17 by decide, show (23 : ℕ) ≠ 18 by decide,
            show (23 : ℕ) ≠ 19 by decide, show (23 : ℕ) ≠ 26 by decide,
            show (23 : ℕ) ≠ 27 by decide, show (23 : ℕ) ≠ 20 by decide,
            show (23 : ℕ) ≠ 21 by decide, show (23 : ℕ) ≠ 22 by decide,
            execCatOpSem_eq, hvram_lt, ↓reduceDIte, τk1]
          have hbdec : decide ((if bNext then (1 : ℕ) else 0) = 1) = bNext := by
            cases bNext <;> rfl
          rw [hbdec])
          (by simp [M, fixedCardMachine_halted, s22, mkS])
          (hS22 23 k (if bNext then 1 else 0) ones τk (Or.inr (Or.inl rfl)) (by omega)
            (by split_ifs <;> omega) hones_le_m).2
          (hS22 24 k (if bNext then 1 else 0) ones τk1 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
            (by split_ifs <;> omega) hones_le_m).2
          (fun op hop => by
            simp only [M, fixedCardMachine_stepOp, s22, mkS,
              show (23 : ℕ) ≠ 0 by decide, show (23 : ℕ) ≠ 2 by decide,
              show (23 : ℕ) ≠ 4 by decide, show (23 : ℕ) ≠ 6 by decide,
              show (23 : ℕ) ≠ 7 by decide, show (23 : ℕ) ≠ 8 by decide,
              show (23 : ℕ) ≠ 9 by decide, show (23 : ℕ) ≠ 10 by decide,
              show (23 : ℕ) ≠ 11 by decide, show (23 : ℕ) ≠ 12 by decide,
              show (23 : ℕ) ≠ 13 by decide, show (23 : ℕ) ≠ 14 by decide,
              show (23 : ℕ) ≠ 16 by decide, show (23 : ℕ) ≠ 19 by decide,
              show (23 : ℕ) ≠ 26 by decide, show (23 : ℕ) ≠ 27 by decide,
              show (23 : ℕ) ≠ 21 by decide, show (23 : ℕ) ≠ 22 by decide, ↓reduceIte,
              Option.some.injEq] at hop
            subst hop; exact ⟨hvram_lt, (le_of_lt hvram_lt).trans (le_max_right _ _)⟩)
          (fun hnone => by simp [M, fixedCardMachine_stepOp, s22, mkS] at hnone)
      -- Step `phase 24 -> 22`: emit `bNext`, increment `e` and `acc`.
      set pref1 : ℕ → Bool := Function.update pref k bNext
      have hones1 : ∑ i ∈ Finset.range (k + 1), (if pref1 i = true then 1 else 0) =
          ones + (if bNext then 1 else 0) := by
        rw [Finset.sum_range_succ]
        have hpre : ∑ i ∈ Finset.range k, (if pref1 i = true then 1 else 0) = ones := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ k := (Finset.mem_range.mp hi).ne
          simp [pref1, Function.update_of_ne hne]
        rw [hpre]; simp [pref1]
      have hout_eq : (true :: List.ofFn (fun i : Fin k => pref i.val)) ++ [bNext] =
          true :: List.ofFn (fun i : Fin (k + 1) => pref1 i.val) := by
        rw [List.cons_append]; congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn, List.getElem_ofFn]
          exact (Function.update_of_ne hik.ne bNext pref).symm
        · have hieq : i = k := by omega
          subst hieq
          rw [List.getElem_append_right (by simp), List.getElem_ofFn]
          simp [pref1]
      have hstep24 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s22 24 k (if bNext then 1 else 0) ones,
            τk1, true :: List.ofFn (fun i : Fin k => pref i.val)⟩
          ⟨s22 22 (k + 1) (if bNext then 1 else 0)
            (∑ i ∈ Finset.range (k + 1), if pref1 i = true then 1 else 0),
            τk1, true :: List.ofFn (fun i : Fin (k + 1) => pref1 i.val)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s22,
            mkS, show (24 : ℕ) ≠ 99 by decide, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (24 : ℕ) ≠ 0 by decide, show (24 : ℕ) ≠ 1 by decide,
            show (24 : ℕ) ≠ 2 by decide, show (24 : ℕ) ≠ 3 by decide,
            show (24 : ℕ) ≠ 4 by decide, show (24 : ℕ) ≠ 5 by decide,
            show (24 : ℕ) ≠ 6 by decide, show (24 : ℕ) ≠ 7 by decide,
            show (24 : ℕ) ≠ 8 by decide, show (24 : ℕ) ≠ 9 by decide,
            show (24 : ℕ) ≠ 10 by decide, show (24 : ℕ) ≠ 11 by decide,
            show (24 : ℕ) ≠ 12 by decide, show (24 : ℕ) ≠ 13 by decide,
            show (24 : ℕ) ≠ 14 by decide, show (24 : ℕ) ≠ 15 by decide,
            show (24 : ℕ) ≠ 16 by decide, show (24 : ℕ) ≠ 17 by decide,
            show (24 : ℕ) ≠ 18 by decide, show (24 : ℕ) ≠ 19 by decide,
            show (24 : ℕ) ≠ 26 by decide, show (24 : ℕ) ≠ 27 by decide,
            show (24 : ℕ) ≠ 20 by decide, show (24 : ℕ) ≠ 21 by decide,
            show (24 : ℕ) ≠ 22 by decide, show (24 : ℕ) ≠ 23 by decide, execCatOpSem_eq, hones1]
          have hbdec : decide ((if bNext then (1 : ℕ) else 0) = 1) = bNext := by
            cases bNext <;> rfl
          rw [hbdec, hout_eq])
          (by simp [M, fixedCardMachine_halted, s22, mkS])
          (hS22 24 k (if bNext then 1 else 0) ones τk1 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
            (by split_ifs <;> omega) hones_le_m).2
          (hS22 22 (k + 1) (if bNext then 1 else 0) _ τk1 (Or.inl rfl) hk
            (by split_ifs <;> omega) (by rw [hones1]; split_ifs <;> omega)).2
          (fun op hop => by
            simp only [M, fixedCardMachine_stepOp, s22, mkS, show (24 : ℕ) ≠ 0 by decide,
              show (24 : ℕ) ≠ 2 by decide, show (24 : ℕ) ≠ 4 by decide,
              show (24 : ℕ) ≠ 6 by decide, show (24 : ℕ) ≠ 7 by decide,
              show (24 : ℕ) ≠ 8 by decide, show (24 : ℕ) ≠ 9 by decide,
              show (24 : ℕ) ≠ 10 by decide, show (24 : ℕ) ≠ 11 by decide,
              show (24 : ℕ) ≠ 12 by decide, show (24 : ℕ) ≠ 13 by decide,
              show (24 : ℕ) ≠ 14 by decide, show (24 : ℕ) ≠ 16 by decide,
              show (24 : ℕ) ≠ 19 by decide, show (24 : ℕ) ≠ 26 by decide,
              show (24 : ℕ) ≠ 27 by decide, show (24 : ℕ) ≠ 21 by decide,
              show (24 : ℕ) ≠ 22 by decide, show (24 : ℕ) ≠ 23 by decide, ↓reduceIte,
              Option.some.injEq] at hop
            subst hop; exact ⟨trivial, Nat.zero_le _⟩)
          (fun hnone => by simp [M, fixedCardMachine_stepOp, s22, mkS] at hnone)
      have hvram_blk : ∀ j, srchVramPos m j < (j + 1) * srchBlockLen m := fun j => by
        dsimp only [srchVramPos_eq, srchBlockLen_eq, srchBCat_eq]
        have h3 : (m - 1) * (srchBIdx m + 1) + (srchBIdx m + 1) = m * (srchBIdx m + 1) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos]
        rw [Nat.succ_mul]; omega
      have hvram_ge : ∀ j, j * srchBlockLen m ≤ srchVramPos m j := fun j => by
        dsimp only [srchVramPos_eq]; omega
      have hinvk1 : CompInv m τk1 eArr := by
        obtain ⟨_, hcompk, _, htailk⟩ := hinvk
        refine ⟨le_rfl, fun j hj => ?_, fun j hj1 hj2 => by omega, fun p hp => ?_⟩
        · obtain ⟨hej, hthj, hcj⟩ := hcompk j hj
          refine ⟨hej, hthj, blockCompressed_update_outside hcj _ bNext ?_⟩
          by_cases hjk : j = k
          · exact Or.inr (Or.inr (by dsimp only; rw [hjk]))
          · rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
            · right; left; dsimp only
              have h1 : (j + 1) * srchBlockLen m ≤ k * srchBlockLen m :=
                Nat.mul_le_mul_right _ hlt
              have h2 := hvram_ge k
              omega
            · left; dsimp only
              have h2 := hvram_blk k
              have h3 : (k + 1) * srchBlockLen m ≤ j * srchBlockLen m :=
                Nat.mul_le_mul_right _ hgt
              omega
        · have hne : p ≠ ⟨srchVramPos m k, hvram_lt⟩ := fun h => by
            have hlt : srchVramPos m k < m * srchBlockLen m := srchVramPos_lt hm_pos hklt
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          dsimp only [τk1]; rw [Function.update_of_ne hne]; exact htailk p hp
      refine ⟨τk1, if bNext then 1 else 0, pref1, by split_ifs <;> omega, hinvk1,
        fun i hi hvi => ?_, ?_,
        by simpa [Nat.mul_succ, Nat.add_assoc] using
          ((hrunk.trans hstep22).trans hstep23).trans hstep24⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · have hne : (⟨srchVramPos m i, hvi⟩ : Fin cLen) ≠ ⟨srchVramPos m k, hvram_lt⟩ := by
            intro h; have heq := congrArg Fin.val h; dsimp only at heq
            have h1 := hvram_blk i
            have h2 : (i + 1) * srchBlockLen m ≤ k * srchBlockLen m :=
              Nat.mul_le_mul_right _ hlt
            have h3 := hvram_ge k
            omega
          dsimp only [τk1]; rw [Function.update_of_ne hne, hvramk i hlt hvi]
          simp [pref1, Function.update_of_ne hlt.ne]
        · simp [τk1, pref1]
      · obtain ⟨y, hyF, hyp, hyk, hyw⟩ := hexNext
        refine ⟨y, hyF, fun u hu => ?_, hyw⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
        · simp [pref1, Function.update_of_ne hlt.ne, hyp u hlt]
        · have hfin : u = ⟨k, hklt⟩ := Fin.ext heq
          rw [hfin, hyk]; simp [pref1]
  obtain ⟨τm, lom, pref, hlom, hinvm, _, hexm, hrunPref⟩ := hpref_loop m le_rfl
  set onesM := ∑ i ∈ Finset.range m, if pref i = true then 1 else 0
  have honesM_le : onesM ≤ m := by
    calc onesM ≤ ∑ _i ∈ Finset.range m, 1 :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = m := by simp
  have h22_exit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨s22 22 m lom onesM, τm, true :: List.ofFn (fun i : Fin m => pref i.val)⟩
      ⟨s22 15 m lom onesM, τm, true :: List.ofFn (fun i : Fin m => pref i.val)⟩
      1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
      simp only [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s22, mkS,
        show (22 : ℕ) ≠ 99 by decide, decide_false, Bool.false_eq_true,
        ↓reduceIte, show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide,
        show (22 : ℕ) ≠ 2 by decide, show (22 : ℕ) ≠ 3 by decide,
        show (22 : ℕ) ≠ 4 by decide, show (22 : ℕ) ≠ 5 by decide,
        show (22 : ℕ) ≠ 6 by decide, show (22 : ℕ) ≠ 7 by decide,
        show (22 : ℕ) ≠ 8 by decide, show (22 : ℕ) ≠ 9 by decide,
        show (22 : ℕ) ≠ 10 by decide, show (22 : ℕ) ≠ 11 by decide,
        show (22 : ℕ) ≠ 12 by decide, show (22 : ℕ) ≠ 13 by decide,
        show (22 : ℕ) ≠ 14 by decide, show (22 : ℕ) ≠ 15 by decide,
        show (22 : ℕ) ≠ 16 by decide, show (22 : ℕ) ≠ 17 by decide,
        show (22 : ℕ) ≠ 18 by decide, show (22 : ℕ) ≠ 19 by decide,
        show (22 : ℕ) ≠ 26 by decide, show (22 : ℕ) ≠ 27 by decide,
        show (22 : ℕ) ≠ 20 by decide, show (22 : ℕ) ≠ 21 by decide,
        Nat.lt_irrefl, false_and, execCatOpSem_eq])
      (by simp [M, fixedCardMachine_halted, s22, mkS])
      (hS22 22 m lom onesM τm (Or.inl rfl) le_rfl hlom honesM_le).2
      (hS22 15 m lom onesM τm (Or.inr (Or.inr (Or.inr rfl))) le_rfl hlom honesM_le).2
      (fun op hop => by
        simp only [M, fixedCardMachine_stepOp, s22, mkS,
          show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 2 by decide,
          show (22 : ℕ) ≠ 4 by decide, show (22 : ℕ) ≠ 6 by decide,
          show (22 : ℕ) ≠ 7 by decide, show (22 : ℕ) ≠ 8 by decide,
          show (22 : ℕ) ≠ 9 by decide, show (22 : ℕ) ≠ 10 by decide,
          show (22 : ℕ) ≠ 11 by decide, show (22 : ℕ) ≠ 12 by decide,
          show (22 : ℕ) ≠ 13 by decide, show (22 : ℕ) ≠ 14 by decide,
          show (22 : ℕ) ≠ 16 by decide, show (22 : ℕ) ≠ 19 by decide,
          show (22 : ℕ) ≠ 26 by decide, show (22 : ℕ) ≠ 27 by decide,
          show (22 : ℕ) ≠ 21 by decide, Nat.lt_irrefl, false_and, ↓reduceIte,
          Option.some.injEq] at hop
        subst hop; exact ⟨trivial, Nat.zero_le _⟩)
      (fun hnone => by simp [M, fixedCardMachine_stepOp, s22, mkS] at hnone)
  have hout_ok : ValidSearchOutput encBits target
      (true :: List.ofFn (fun i : Fin m => pref i.val)) := by
    obtain ⟨y, hyF, hyp, hyw⟩ := hexm
    have hyeq : y = fun i : Fin m => pref i.val := funext fun u => hyp u u.isLt
    have hmin : IsMinWitness F (wSpec.wIn x) (fun i : Fin m => pref i.val) :=
      hyeq ▸ (isMinWitness_iff_weight_eq hyF).mpr hyw
    have htar : target (List.ofFn fun i : Fin m => pref i.val) := ⟨_, rfl, hmin⟩
    dsimp only [ValidSearchOutput_eq]; rw [ite_eq_left ⟨_, htar⟩]
    exact ⟨_, htar, rfl⟩
  obtain ⟨tDec, htDec, sEnd, hEnd99, hrunDec⟩ :=
    fixedCard_run_decompress hm hb wSpec R x hcLen τ₀ hm_pos hne m τm eArr
      (true :: List.ofFn (fun i : Fin m => pref i.val)) (s22 15 m lom onesM)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl le_rfl hlom
      (show (s22 15 m lom onesM).hi ≤ Mhi by dsimp only [s22, mkS]; omega)
      (show (s22 15 m lom onesM).w0 ≤ Mhi by dsimp only [s22, mkS]; omega) hidx1
      (show (s22 15 m lom onesM).acc ≤ Mhi by dsimp only [s22, mkS]; omega) hpow1
      (show (s22 15 m lom onesM).retPhase ≤ 99 by dsimp only [s22, mkS]; decide)
      (show (s22 15 m lom onesM).qMode ≤ 5 by dsimp only [s22, mkS]; decide) hinvm
  exact ⟨_, by dsimp only [bIdx, bW, bCat, m, bIn, n] at *; omega, sEnd,
    true :: List.ofFn (fun i : Fin m => pref i.val), hEnd99, hout_ok,
    ((((h20_4.trans hrunP).trans h21_22).trans hrunPref).trans h22_exit).trans hrunDec⟩

end Papers.arxiv_2512_09374

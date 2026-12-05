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

public import Papers.arxiv_2512_09374.SearchToDecisionCLPCompressStep

/-!
# Compression-Loop Trace for Fixed-Cardinality Catalytic Search

Proves `fixedCard_run_compress`: starting from `phase 3` with `blk + rem = m` (`rem > 0`) and
`CompInv` on blocks `0 .. blk - 1`, `fixedCardMachine` either finds a min-isolating block
(emitting the unique minimum witness and decompressing) or compresses all remaining blocks and
hands off to `fixedCard_run_prefixFix`.
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing.MultiTapeTM

/-! ### 1. Single-Block Compression Trace (`phase 10/11 -> 12 -> 3/20`) -/

private theorem fcComp_compress_one_blk {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (hcLen : mFn (enc x).length * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ τ : Fin cLen → Bool) (hm_pos : 0 < mFn (enc x).length)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty)
    (blk : ℕ) (hblk_lt : blk < mFn (enc x).length) (eArr : ℕ → ℕ)
    (hinv : CompInv {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
      (wSpec.wIn x) τ₀ blk τ eArr)
    (e₀ : ℕ) (he₀_lt : e₀ < mFn (enc x).length)
    (hth_e₀ : IsThresholdElement {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
      (blockWeight (wSpec.wIn x) τ₀ blk) ⟨e₀, he₀_lt⟩)
    (acc10 pow10 : ℕ)
    (ha10 : acc10 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hp10 : pow10 ≤ 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := max (max n cLen) (max (2 ^ bW) (max (kFn n) 100))
    let Smax := 36 * (Nat.log2 Bmax + 1) + 18
    let Qlen := n + m * bW + bW
    let Pmax := max n cLen
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let F : Set (Fin m → Bool) := {z | R (x, List.ofFn z)}
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let w0 := minSubsetWeight F Wblk
    let mkS (ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' : ℕ) : FixedCardSt :=
      ⟨ph, n, m, bIn, kFn n, 2 ^ srchEHi m bIn, 2 ^ srchBShift m, 2 ^ (bIn + srchBIdx m),
        blk', e', lo', hi', w0', idx', acc', pow2', ret', qm'⟩
    ∃ (t : ℕ) (τ3 : Fin cLen → Bool) (lo10 : ℕ),
      t ≤ 2 * srchBCat m + srchBIdx m + 2 ∧ lo10 ≤ 2 ^ srchEHi m bIn ∧
      CompInv F (wSpec.wIn x) τ₀ (blk + 1) τ3 (Function.update eArr blk e₀) ∧
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10 5 0, τ, []⟩
        ⟨mkS (if blk + 1 < m then 3 else 20) (blk + 1) e₀ lo10 w0 w0
          (srchBIdx m) (e₀ / 2 ^ srchBIdx m) pow10 5 0, τ3, []⟩
        t Smax Qlen (bW + 1) Pmax := by
  classical
  intro n m bIn bW Bmax Smax Qlen Pmax M A qWord F Wblk w0 mkS
  set bIdx := srchBIdx m
  set bCat := srchBCat m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  have hm_pos' : 0 < m := hm_pos
  have hblk_lt' : blk < m := hblk_lt
  have he₀_lt' : e₀ < m := he₀_lt
  have h1_le_Mhi : 1 ≤ Mhi := Nat.one_le_two_pow
  have hblk_le_cLen : ∀ j < m, (j + 1) * srchBlockLen m ≤ cLen := fun j hj =>
    (Nat.mul_le_mul_right _ hj).trans hcLen
  have hblk_c : (blk + 1) * srchBlockLen m ≤ cLen := hblk_le_cLen blk hblk_lt
  have hbeq_blk : BlockEq (m := m) τ₀ τ blk := hinv.2.2.1 blk le_rfl hblk_lt
  have hbIdx_le_bW : bIdx ≤ bW := by
    dsimp only [bW, bIdx, srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega
  have hbCat_le_bW : bCat ≤ bW := by
    dsimp only [bW, bCat, srchBFn_eq, srchEHi_eq, srchBShift_eq]; omega
  have hm_le_Mhi : m ≤ Mhi := by
    have h1 : m < 2 ^ bIdx := lt_two_pow_srchBIdx m
    have h2 : 2 ^ bIdx ≤ Mhi :=
      Nat.pow_le_pow_right (n := 2) (by omega) (by dsimp only [eHi, bIdx, srchEHi_eq]; omega)
    omega
  have he₀_le_Mhi : e₀ ≤ Mhi := he₀_lt.le.trans hm_le_Mhi
  have hw0_lt : w0 < Mhi := by
    obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec hne (W := Wblk)
    dsimp only [w0]; rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
  have hS6 := fun ph e0 lo0 idx0 acc0 pow0 τ' hph' he0 hlo0 hi0 ha0 hp0 =>
    fcComp_s6_valid (kFn := kFn) wSpec x blk hblk_lt hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0
      τ' hph' he0 hlo0 hi0 ha0 hp0
  have hbl_eq : srchBlockLen m = m * bCat := rfl
  -- Phase 10/11: copy slot `m - 1` -> slot `e₀` when `e₀ < m - 1`.
  have h10_to_12 : ∃ (t10 : ℕ) (τ1 : Fin cLen → Bool) (lo10 : ℕ),
      t10 ≤ 2 * bCat + 1 ∧ lo10 ≤ Mhi ∧
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10 5 0, τ, []⟩
        ⟨mkS 12 blk e₀ lo10 w0 w0 0 e₀ pow10 5 0, τ1, []⟩
        t10 Smax Qlen (bW + 1) Pmax ∧
      (∀ p : Fin cLen,
        (p.val < blk * srchBlockLen m + e₀ * bCat ∨
          blk * srchBlockLen m + e₀ * bCat + bCat ≤ p.val) → τ1 p = τ p) ∧
      (e₀ < m - 1 → ∀ j < bCat,
        ∀ h1 : blk * srchBlockLen m + e₀ * bCat + j < cLen,
        ∀ h2 : blk * srchBlockLen m + (m - 1) * bCat + j < cLen,
          τ1 ⟨blk * srchBlockLen m + e₀ * bCat + j, h1⟩ =
            τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩) := by
    by_cases he₀_last : e₀ < m - 1
    · have hcopy : ∀ k ≤ bCat, ∃ (τk : Fin cLen → Bool) (lok : ℕ), lok ≤ Mhi ∧
          StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10 5 0, τ, []⟩
            ⟨mkS 10 blk e₀ lok w0 w0 k acc10 pow10 5 0, τk, []⟩
            (2 * k) Smax Qlen (bW + 1) Pmax ∧
          (∀ p : Fin cLen,
            (p.val < blk * srchBlockLen m + e₀ * bCat ∨
              blk * srchBlockLen m + e₀ * bCat + k ≤ p.val) → τk p = τ p) ∧
          (∀ j < k, ∀ h1 : blk * srchBlockLen m + e₀ * bCat + j < cLen,
            ∀ h2 : blk * srchBlockLen m + (m - 1) * bCat + j < cLen,
              τk ⟨blk * srchBlockLen m + e₀ * bCat + j, h1⟩ =
                τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩) := by
        intro k hk
        induction k with
        | zero =>
          exact ⟨τ, w0, hw0_lt.le, StepRun.refl (hS6 10 e₀ w0 0 acc10 pow10 τ
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) he₀_lt.le hw0_lt.le (Nat.zero_le _)
            ha10 hp10).2, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ k ihk =>
          obtain ⟨τk, lok, hlok, hrunk, houtk, hink⟩ := ihk (by omega)
          have hklt : k < bCat := by omega
          have hse_last : blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ cLen :=
            slot_end_le (show m - 1 < m by omega) hblk_c
          have hse_e0 : blk * srchBlockLen m + e₀ * bCat + bCat ≤ cLen := slot_end_le he₀_lt hblk_c
          have hsrc : blk * srchBlockLen m + (m - 1) * bCat + k < cLen := by omega
          have hdst : blk * srchBlockLen m + e₀ * bCat + k < cLen := by omega
          have hdst_lt_src : blk * srchBlockLen m + e₀ * bCat + bCat ≤
              blk * srchBlockLen m + (m - 1) * bCat + k := by
            have h1 : (e₀ + 1) * bCat ≤ (m - 1) * bCat := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          set bit := τk ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hsrc⟩
          have hbit_le : (if bit then (1 : ℕ) else 0) ≤ Mhi := by split_ifs <;> omega
          have hbit_eq : bit = τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hsrc⟩ := by
            dsimp only [bit]
            rw [houtk _ (Or.inr (by dsimp only; omega))]
            refine hbeq_blk _ (by dsimp only; omega) ?_; dsimp only
            have h1 : (m - 1 + 1) * bCat = m * bCat := by rw [Nat.sub_add_cancel hm_pos]
            rw [Nat.succ_mul, hbl_eq]; rw [Nat.add_mul, one_mul] at h1; omega
          obtain ⟨hst1, hnh1, hop1, hne1⟩ := fcComp_step10_loop (mFn := mFn) (bInFn := bInFn)
            (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
            (τ := τk) (out := []) (s := mkS 10 blk e₀ lok w0 w0 k acc10 pow10 5 0)
            rfl he₀_last hklt hsrc
          have hstep1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
              ⟨mkS 10 blk e₀ lok w0 w0 k acc10 pow10 5 0, τk, []⟩
              ⟨mkS 11 blk e₀ (if bit then 1 else 0) w0 w0 k acc10 pow10 5 0, τk, []⟩
              1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single hst1 hnh1
              (hS6 10 e₀ lok k acc10 pow10 τk (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                he₀_lt.le hlok ((by omega : k ≤ bCat).trans hbCat_le_bW) ha10 hp10).2
              (hS6 11 e₀ (if bit then 1 else 0) k acc10 pow10 τk
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) he₀_lt.le
                hbit_le ((by omega : k ≤ bCat).trans hbCat_le_bW) ha10 hp10).2
              (fun op h => by
                rw [hop1 op h]; exact ⟨hsrc, (le_of_lt hsrc).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne1)
          set τk1 := Function.update τk ⟨blk * srchBlockLen m + e₀ * bCat + k, hdst⟩ bit
          obtain ⟨hst2, hnh2, hop2, hne2⟩ := fcComp_step11 (mFn := mFn) (bInFn := bInFn)
            (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
            (τ := τk) (out := [])
            (s := mkS 11 blk e₀ (if bit then 1 else 0) w0 w0 k acc10 pow10 5 0) rfl hdst
          have hbdec : decide ((if bit then (1 : ℕ) else 0) = 1) = bit := by cases bit <;> rfl
          have hstep2 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
              ⟨mkS 11 blk e₀ (if bit then 1 else 0) w0 w0 k acc10 pow10 5 0, τk, []⟩
              ⟨mkS 10 blk e₀ (if bit then 1 else 0) w0 w0 (k + 1) acc10 pow10 5 0, τk1, []⟩
              1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by simpa [mkS, hbdec, τk1] using hst2) hnh2
              (hS6 11 e₀ (if bit then 1 else 0) k acc10 pow10 τk
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) he₀_lt.le
                hbit_le ((by omega : k ≤ bCat).trans hbCat_le_bW) ha10 hp10).2
              (hS6 10 e₀ (if bit then 1 else 0) (k + 1) acc10 pow10 τk1
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) he₀_lt.le
                hbit_le (hk.trans hbCat_le_bW) ha10 hp10).2
              (fun op h => by
                rw [hop2 op h]; exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne2)
          refine ⟨τk1, if bit then 1 else 0, hbit_le,
            by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunk.trans hstep1).trans hstep2,
            fun p hp => ?_, fun j hj h1 h2 => ?_⟩
          · have hne : p ≠ ⟨blk * srchBlockLen m + e₀ * bCat + k, hdst⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            dsimp only [τk1]; rw [Function.update_of_ne hne]; exact houtk p (by omega)
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt' | rfl
            · have hne : (⟨blk * srchBlockLen m + e₀ * bCat + j, h1⟩ : Fin cLen) ≠
                  ⟨blk * srchBlockLen m + e₀ * bCat + k, hdst⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [τk1]; rw [Function.update_of_ne hne]; exact hink j hlt' h1 h2
            · simp [τk1, hbit_eq]
      obtain ⟨τ1, lo10, hlo10, hrun10, hout10, hin10⟩ := hcopy bCat le_rfl
      obtain ⟨hstE, hnhE, hopE, hneE⟩ := fcComp_step10_exit (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ1) (out := []) (s := mkS 10 blk e₀ lo10 w0 w0 bCat acc10 pow10 5 0) rfl
        (fun h => Nat.lt_irrefl bCat h.2)
      have hexit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨mkS 10 blk e₀ lo10 w0 w0 bCat acc10 pow10 5 0, τ1, []⟩
          ⟨mkS 12 blk e₀ lo10 w0 w0 0 e₀ pow10 5 0, τ1, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single hstE hnhE
          (hS6 10 e₀ lo10 bCat acc10 pow10 τ1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            he₀_lt.le hlo10 hbCat_le_bW ha10 hp10).2
          (hS6 12 e₀ lo10 0 e₀ pow10 τ1
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            he₀_lt.le hlo10 (Nat.zero_le _) he₀_le_Mhi hp10).2
          (fun op h => by rw [hopE op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hneE)
      exact ⟨2 * bCat + 1, τ1, lo10, le_rfl, hlo10, hrun10.trans hexit, hout10, fun _ => hin10⟩
    · obtain ⟨hstE, hnhE, hopE, hneE⟩ := fcComp_step10_exit (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ) (out := []) (s := mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10 5 0) rfl
        (fun h => he₀_last h.1)
      have hexit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10 5 0, τ, []⟩
          ⟨mkS 12 blk e₀ w0 w0 w0 0 e₀ pow10 5 0, τ, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single hstE hnhE
          (hS6 10 e₀ w0 0 acc10 pow10 τ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            he₀_lt.le hw0_lt.le (Nat.zero_le _) ha10 hp10).2
          (hS6 12 e₀ w0 0 e₀ pow10 τ
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            he₀_lt.le hw0_lt.le (Nat.zero_le _) he₀_le_Mhi hp10).2
          (fun op h => by rw [hopE op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hneE)
      exact ⟨1, τ, w0, by omega, hw0_lt.le, hexit, fun _ _ => rfl, fun h => absurd h he₀_last⟩
  obtain ⟨t10, τ1, lo10, ht10, hlo10, hrun10, hout10, hin10⟩ := h10_to_12
  -- Phase 12 loop: write `bIdx` bits of `e₀` into slot `m - 1`.
  have h12_loop : ∀ k ≤ bIdx, ∃ τk : Fin cLen → Bool,
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨mkS 12 blk e₀ lo10 w0 w0 0 e₀ pow10 5 0, τ1, []⟩
        ⟨mkS 12 blk e₀ lo10 w0 w0 k (e₀ / 2 ^ k) pow10 5 0, τk, []⟩
        k Smax Qlen (bW + 1) Pmax ∧
      (∀ p : Fin cLen,
        (p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
          blk * srchBlockLen m + (m - 1) * bCat + k ≤ p.val) → τk p = τ1 p) ∧
      (∀ j < k, ∀ h1 : blk * srchBlockLen m + (m - 1) * bCat + j < cLen,
        τk ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h1⟩ = Nat.testBit e₀ j) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨τ1, by simpa using StepRun.refl (hS6 12 e₀ lo10 0 e₀ pow10 τ1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          he₀_lt.le hlo10 (Nat.zero_le _) he₀_le_Mhi hp10).2,
        fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      obtain ⟨τk, hrunk, houtk, hink⟩ := ihk (by omega)
      have hklt : k < bIdx := by omega
      have hse_last : blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ cLen :=
        slot_end_le (show m - 1 < m by omega) hblk_c
      have hbi_lt_bc : bIdx < bCat := by dsimp only [bIdx, bCat, srchBCat_eq]; omega
      have hdst : blk * srchBlockLen m + (m - 1) * bCat + k < cLen := by omega
      set τk1 := Function.update τk ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hdst⟩
        (decide (e₀ / 2 ^ k % 2 = 1))
      obtain ⟨hst, hnh, hop, hne'⟩ := fcComp_step12_loop (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τk) (out := []) (s := mkS 12 blk e₀ lo10 w0 w0 k (e₀ / 2 ^ k) pow10 5 0)
        rfl hklt hdst
      have hstep : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨mkS 12 blk e₀ lo10 w0 w0 k (e₀ / 2 ^ k) pow10 5 0, τk, []⟩
          ⟨mkS 12 blk e₀ lo10 w0 w0 (k + 1) (e₀ / 2 ^ (k + 1)) pow10 5 0, τk1, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          simpa [mkS, τk1, Nat.div_div_eq_div_mul, ← pow_succ] using hst) hnh
          (hS6 12 e₀ lo10 k (e₀ / 2 ^ k) pow10 τk
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            he₀_lt.le hlo10 ((by omega : k ≤ bIdx).trans hbIdx_le_bW)
            ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10).2
          (hS6 12 e₀ lo10 (k + 1) (e₀ / 2 ^ (k + 1)) pow10 τk1
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            he₀_lt.le hlo10 (hk.trans hbIdx_le_bW)
            ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10).2
          (fun op h => by rw [hop op h]; exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne')
      refine ⟨τk1, hrunk.trans hstep, fun p hp => ?_, fun j hj h1 => ?_⟩
      · have hne : p ≠ ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hdst⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        dsimp only [τk1]; rw [Function.update_of_ne hne]; exact houtk p (by omega)
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt' | rfl
        · have hne : (⟨blk * srchBlockLen m + (m - 1) * bCat + j, h1⟩ : Fin cLen) ≠
              ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hdst⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [τk1]; rw [Function.update_of_ne hne]; exact hink j hlt' h1
        · simp [τk1, ← Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨τ2, hrun12, hout12, hin12⟩ := h12_loop bIdx le_rfl
  have hvram_blk : srchVramPos m blk < cLen :=
    lt_of_lt_of_le (srchVramPos_lt hm_pos hblk_lt) hcLen
  set τ3 := Function.update τ2 ⟨srchVramPos m blk, hvram_blk⟩ false
  have hbi_le_bc : bIdx ≤ bCat := by dsimp only [bIdx, bCat, srchBCat_eq]; omega
  have hout_blk3 : ∀ p : Fin cLen,
      (p.val < blk * srchBlockLen m ∨ (blk + 1) * srchBlockLen m ≤ p.val) → τ3 p = τ p := by
    intro p hp
    have hvne : p ≠ ⟨srchVramPos m blk, hvram_blk⟩ := fun h => by
      have heq := congrArg Fin.val h; dsimp only at heq
      have h1 : (m - 1 + 1) * bCat = m * bCat := by rw [Nat.sub_add_cancel hm_pos]
      dsimp only [srchVramPos_eq] at heq; rw [Nat.succ_mul, hbl_eq] at hp
      rw [hbl_eq] at heq; rw [Nat.add_mul, one_mul] at h1
      have : srchBIdx m < bCat := by dsimp only [bCat, srchBCat_eq]; omega
      dsimp only [m, bCat, n] at *; omega
    have h12 : p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
        blk * srchBlockLen m + (m - 1) * bCat + bIdx ≤ p.val := by
      have h1 : (m - 1 + 1) * bCat = m * bCat := by rw [Nat.sub_add_cancel hm_pos]
      rw [Nat.succ_mul, hbl_eq] at hp; rw [hbl_eq]; rw [Nat.add_mul, one_mul] at h1; omega
    have h10 : p.val < blk * srchBlockLen m + e₀ * bCat ∨
        blk * srchBlockLen m + e₀ * bCat + bCat ≤ p.val := by
      have h1 : (e₀ + 1) * bCat ≤ m * bCat := Nat.mul_le_mul_right _ he₀_lt
      rw [Nat.succ_mul, hbl_eq] at hp; rw [hbl_eq]; rw [Nat.add_mul, one_mul] at h1; omega
    dsimp only [τ3]; rw [Function.update_of_ne hvne, hout12 p h12, hout10 p h10]
  have hcomp_new : BlockCompressed (m := m) τ₀ τ3 blk e₀ := by
    refine ⟨he₀_lt, ?_, ?_, ?_⟩
    · have hse : blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ cLen :=
        slot_end_le (show m - 1 < m by omega) hblk_c
      have hse_i : blk * srchBlockLen m + (m - 1) * bCat + bIdx ≤ cLen := by omega
      refine readCatNat_eq_of_testBit τ3 _ bIdx e₀ hse_i
        (lt_trans he₀_lt (lt_two_pow_srchBIdx m)) fun i hi => ?_
      have hne : (⟨blk * srchBlockLen m + (m - 1) * bCat + i, by omega⟩ : Fin cLen) ≠
          ⟨srchVramPos m blk, hvram_blk⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only [srchVramPos_eq] at this
        change blk * srchBlockLen m + (m - 1) * bCat + i =
          blk * srchBlockLen m + (m - 1) * bCat + bIdx at this
        omega
      dsimp only [τ3]; rw [Function.update_of_ne hne]; exact hin12 i hi _
    · intro slot hs hne1 hne2 j hj hlt
      have hneV : (⟨blk * srchBlockLen m + slot * bCat + j, hlt⟩ : Fin cLen) ≠
          ⟨srchVramPos m blk, hvram_blk⟩ := fun h => by
        have heq := congrArg Fin.val h; dsimp only [srchVramPos_eq] at heq
        have h1 : (slot + 1) * bCat ≤ (m - 1) * bCat := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1
        change blk * srchBlockLen m + slot * bCat + j =
          blk * srchBlockLen m + (m - 1) * bCat + bIdx at heq
        omega
      have h12 : blk * srchBlockLen m + slot * bCat + j <
            blk * srchBlockLen m + (m - 1) * bCat ∨
          blk * srchBlockLen m + (m - 1) * bCat + bIdx ≤
            blk * srchBlockLen m + slot * bCat + j := by
        left; have h1 : (slot + 1) * bCat ≤ (m - 1) * bCat := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have h10 : blk * srchBlockLen m + slot * bCat + j <
            blk * srchBlockLen m + e₀ * bCat ∨
          blk * srchBlockLen m + e₀ * bCat + bCat ≤
            blk * srchBlockLen m + slot * bCat + j := by
        rcases Nat.lt_or_gt_of_ne hne1 with hlt' | hgt'
        · left; have h1 : (slot + 1) * bCat ≤ e₀ * bCat := Nat.mul_le_mul_right _ hlt'
          rw [Nat.add_mul, one_mul] at h1; omega
        · right; have h1 : (e₀ + 1) * bCat ≤ slot * bCat := Nat.mul_le_mul_right _ hgt'
          rw [Nat.add_mul, one_mul] at h1; omega
      dsimp only [τ3]; rw [Function.update_of_ne hneV, hout12 _ h12, hout10 _ h10]
      refine hbeq_blk _ (by dsimp only; omega) ?_; dsimp only
      have h1 : (slot + 1) * bCat ≤ m * bCat := Nat.mul_le_mul_right _ hs
      rw [Nat.succ_mul, hbl_eq]; rw [Nat.add_mul, one_mul] at h1; omega
    · intro he₀_last j hj h1 h2
      have h1' : (e₀ + 1) * bCat ≤ (m - 1) * bCat := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1'
      have hneV : (⟨blk * srchBlockLen m + e₀ * bCat + j, h1⟩ : Fin cLen) ≠
          ⟨srchVramPos m blk, hvram_blk⟩ := fun h => by
        have heq := congrArg Fin.val h; dsimp only [srchVramPos_eq] at heq
        change blk * srchBlockLen m + e₀ * bCat + j =
          blk * srchBlockLen m + (m - 1) * bCat + bIdx at heq
        omega
      dsimp only [τ3]; rw [Function.update_of_ne hneV, hout12 _ (Or.inl (by dsimp only; omega))]
      exact hin10 he₀_last j hj h1 h2
  set eArr' := Function.update eArr blk e₀
  have hinv_next : CompInv F (wSpec.wIn x) τ₀ (blk + 1) τ3 eArr' := by
    refine ⟨by omega, fun j hj => ?_,
      fun j hj1 hj2 p hp1 hp2 => ?_, fun p hp => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hjeq
      · obtain ⟨hej, hthj, hcj⟩ := hinv.2.1 j hlt
        have hupd : eArr' j = eArr j := Function.update_of_ne hlt.ne _ _
        refine ⟨hupd.symm ▸ hej, by simpa [hupd] using hthj, ?_⟩
        rw [hupd]; obtain ⟨_, hidxj, hothj, hswj⟩ := hcj
        have hagree : ∀ slot < m, ∀ i < bCat,
            ∀ h : j * srchBlockLen m + slot * bCat + i < cLen,
              τ3 ⟨j * srchBlockLen m + slot * bCat + i, h⟩ =
              τ ⟨j * srchBlockLen m + slot * bCat + i, h⟩ := by
          intro slot hs i hi hlt'
          apply hout_blk3; left; dsimp only
          have h1 : (slot + 1) * bCat ≤ m * bCat := Nat.mul_le_mul_right _ hs
          have h2 : (j + 1) * srchBlockLen m ≤ blk * srchBlockLen m :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at h2; rw [hbl_eq] at h2 ⊢; rw [Nat.add_mul, one_mul] at h1; omega
        refine ⟨hej, ?_, fun slot hs h1 h2 i hi h => by
            rw [hagree slot hs i hi h]; exact hothj slot hs h1 h2 i hi h,
          fun hlt' i hi h1 h2 => by
            rw [hagree _ hej i hi h1]; exact hswj hlt' i hi h1 h2⟩
        rw [← hidxj]
        have hse : j * srchBlockLen m + (m - 1) * bCat + bCat ≤ cLen :=
          slot_end_le (show m - 1 < m by omega) (hblk_le_cLen j (by omega))
        have hse_i : j * srchBlockLen m + (m - 1) * bCat + bIdx ≤ cLen := by omega
        refine readCatNat_congr hse_i hse_i fun i hi =>
          hagree (m - 1) (by omega) i (by change i < bIdx at hi; omega) _
      · subst j
        have hupd : eArr' blk = e₀ := Function.update_self blk e₀ eArr
        exact ⟨hupd.symm ▸ he₀_lt, by simpa [hupd] using hth_e₀, by simpa [hupd] using hcomp_new⟩
    · rw [hout_blk3 p (Or.inr (le_trans (Nat.mul_le_mul_right _ hj1) hp1))]
      exact hinv.2.2.1 j (by omega) hj2 p hp1 hp2
    · rw [hout_blk3 p (Or.inr (le_trans (Nat.mul_le_mul_right _ hblk_lt) hp))]
      exact hinv.2.2.2 p hp
  -- Phase 12 final exit step (`idx = bIdx`).
  obtain ⟨hstE, hnhE, hopE, hneE⟩ := fcComp_step12_exit (mFn := mFn) (bInFn := bInFn)
    (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
    (τ := τ2) (out := []) (s := mkS 12 blk e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0)
    rfl (Nat.lt_irrefl _) hvram_blk
  let phNext := if blk + 1 < m then 3 else 20
  have hvNext : (mkS phNext (blk + 1) e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0).toQParams.Valid
      (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
    fixedCard_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x _ rfl rfl rfl
      (by dsimp only [phNext, mkS]; split_ifs <;> decide)
      (by dsimp only [phNext, mkS]; split_ifs <;> decide)
      (by dsimp only [phNext, mkS]; split_ifs <;> decide)
      (by dsimp only [phNext, mkS]; split_ifs <;> decide)
      (by dsimp only [phNext, mkS]; split_ifs <;> decide)
      (by dsimp only [phNext, mkS]; split_ifs <;> decide)
  have hSnext := fixedCard_hS_valid (kFn := kFn) wSpec x
    (mkS phNext (blk + 1) e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0) τ3
    (by dsimp only [phNext, mkS]; split_ifs <;> decide) rfl rfl rfl rfl le_rfl le_rfl le_rfl
    hblk_lt he₀_lt.le hlo10 hw0_lt.le hw0_lt.le hbIdx_le_bW
    ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10
    (by dsimp only [mkS]; decide) (by dsimp only [mkS]; decide) hvNext
  have h12_exit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨mkS 12 blk e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0, τ2, []⟩
      ⟨mkS phNext (blk + 1) e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0, τ3, []⟩
      1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      rw [hstE]; dsimp only [phNext, mkS, τ3]; split_ifs <;> rfl) hnhE
      (hS6 12 e₀ lo10 bIdx (e₀ / 2 ^ bIdx) pow10 τ2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        he₀_lt.le hlo10 hbIdx_le_bW ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10).2
      hSnext
      (fun op h => by
        rw [hopE op h]; exact ⟨hvram_blk, (le_of_lt hvram_blk).trans (le_max_right _ _)⟩)
      (fun h => absurd h hneE)
  exact ⟨t10 + bIdx + 1, τ3, lo10, by omega, hlo10, hinv_next,
    (hrun10.trans hrun12).trans h12_exit⟩

/-! ### 2. Main Compression-Loop Theorem -/

/-- Main compression-loop trace (`phase 3 -> 99`): by induction on remaining blocks
`rem = m - blk`. -/
theorem fixedCard_run_compress {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length)
    (x : α) {cLen : ℕ} (hcLen : mFn (enc x).length * srchBlockLen (mFn (enc x).length) ≤ cLen)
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
    ∀ (rem blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) (s3 : FixedCardSt),
      blk + rem = m → 0 < rem →
      s3.phase = 3 → s3.n = n → s3.m = m → s3.bIn = bIn →
      s3.kVal = kFn n → s3.mhi = 2 ^ srchEHi m bIn →
      s3.bShiftPow = 2 ^ srchBShift m → s3.bStep = 2 ^ (bIn + srchBIdx m) →
      s3.blk = blk → s3.e ≤ m → s3.lo ≤ 2 ^ srchEHi m bIn →
      s3.hi ≤ 2 ^ srchEHi m bIn → s3.w0 ≤ 2 ^ srchEHi m bIn →
      s3.idx ≤ bW → s3.acc ≤ 2 ^ srchEHi m bIn → s3.pow2 ≤ 2 ^ bW →
      s3.retPhase ≤ 99 → s3.qMode ≤ 5 →
      CompInv {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ blk τ eArr →
      ∃ t ≤ rem * (bW + m * (srchBCat m + bIn + 6) + 4 * srchBCat m + 16) +
          (bW + 4 * m + 10) + m * (srchBIdx m + 2 * bW + 4 * srchBCat m + 16) + 1,
        ∃ (sEnd : FixedCardSt) (outF : List Bool),
          sEnd.phase = 99 ∧ ValidSearchOutput encBits target outF ∧
          StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s3, τ, []⟩ ⟨sEnd, τ₀, outF⟩ t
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
  have hMhi_lt' : 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) + 1 <
      2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by
    have h1 : 1 ≤ eHi := by dsimp only [eHi, srchEHi_eq, srchBShift_eq]; omega
    have h2 : 2 ≤ Mhi := Nat.pow_le_pow_right (n := 2) (by omega) h1
    have hmul : 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) = 2 * Mhi := by
      change 2 ^ (eHi + 1) = 2 * 2 ^ eHi; rw [pow_succ']
    dsimp only [Mhi, eHi, m, bIn, n] at h2 hmul ⊢; omega
  have hbIdx_le_bW : bIdx ≤ bW := by
    dsimp only [bW, bIdx, srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega
  have hm_le_Mhi : m ≤ Mhi := by
    have h1 : m < 2 ^ bIdx := lt_two_pow_srchBIdx m
    have h2 : 2 ^ bIdx ≤ Mhi :=
      Nat.pow_le_pow_right (n := 2) (by omega) (by dsimp only [eHi, bIdx, srchEHi_eq]; omega)
    omega
  let mkS (ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' : ℕ) : FixedCardSt :=
    ⟨ph, n, m, bIn, kFn n, Mhi, Bsh, Bst, blk', e', lo', hi', w0', idx', acc', pow2', ret', qm'⟩
  have hv_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm',
      ph ≠ 2 → ph ≠ 4 → ph ≠ 6 → ph ≠ 9 → ph ≠ 13 → ph ≠ 22 →
      (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
        (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
    fun _ _ _ _ _ _ _ _ _ _ _ p2 p4 p6 p9 p13 p22 =>
      fixedCard_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x _
        rfl rfl rfl p2 p4 p6 p9 p13 p22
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
      fixedCard_hS_valid (kFn := kFn) wSpec x _ τ' hph rfl rfl rfl rfl le_rfl le_rfl le_rfl
        hblk' he' hlo' hhi' hw0' hidx' hacc' hpow' hret' hqm' hv
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ rem ih =>
    intro blk τ eArr s3 hsum _ hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 hinv
    rcases s3 with ⟨ph0, n0, m0, bIn0, k0, mhi0, bsh0, bst0, blk0, e0, lo0, hi0, w00, idx0,
      acc0, pow0, ret0, qm0⟩
    dsimp only at hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1
    dsimp only at he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
    subst blk0; subst hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1
    have hblk_lt : blk < m := by omega
    have hblk_c : (blk + 1) * srchBlockLen m ≤ cLen := (Nat.mul_le_mul_right _ hblk_lt).trans hcLen
    have hbeq_blk : BlockEq (m := m) τ₀ τ blk := hinv.2.2.1 blk le_rfl hblk_lt
    set Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    have hwMin_lt : minSubsetWeight F Wblk < Mhi := by
      obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec hne (W := Wblk)
      rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
    set w0 := minSubsetWeight F Wblk
    have hS3 := hS_mk 3 blk e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 τ (by decide) hblk_lt.le
      he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
      (hv_mk 3 blk e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    -- Step 1: `phase 3 -> 4 -> 5 -> 6` finds `w0 = minSubsetWeight F Wblk`.
    let s4C : FixedCardSt := mkS 4 blk e0 0 (Mhi - 1) w00 idx0 acc0 pow0 5 0
    have hS4C_valid : ∀ {lo' hi'}, 0 ≤ lo' → lo' ≤ hi' → hi' ≤ Mhi - 1 →
        let s' := { s4C with lo := lo', hi := hi' }
        s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
        (encFixedCardSt s').length ≤ Smax ∧
        (encFixedCardSt { s' with phase := 5 }).length ≤ Smax ∧
        ({ s' with phase := 5 }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
          x cLen) := by
      intro lo' hi' _ _ hhi' s'
      have hs'_eq : s' = mkS 4 blk e0 lo' hi' w00 idx0 acc0 pow0 5 0 := rfl
      have hs5_eq : { s' with phase := 5 } = mkS 5 blk e0 lo' hi' w00 idx0 acc0 pow0 5 0 := rfl
      have hv' : (mkS 4 blk e0 lo' hi' w00 idx0 acc0 pow0 5 0).toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
        dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [mkS, show (4 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (0 : ℕ) ≠ 3 by decide, or_self, ↓reduceIte]
        have hhi_raw : hi' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) :=
          hhi'.trans (Nat.sub_le _ _)
        have hlo_raw : lo' ≤ hi' := ‹lo' ≤ hi'›
        have hw01_raw : w00 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) := hw01
        have hw0_lt_b : w00 + 1 < 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by
          omega
        have hmid_lt : (lo' + hi') / 2 <
            2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by omega
        exact ⟨rfl, rfl, rfl, hw0_lt_b, hmid_lt, fun _ => by omega,
          fun _ _ => ⟨hblk_c, fun _ => by omega⟩⟩
      have hv5 := hv_mk 5 blk e0 lo' hi' w00 idx0 acc0 pow0 5 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      refine ⟨hs'_eq.symm ▸ hv',
        (hS_mk 4 blk e0 lo' hi' w00 idx0 acc0 pow0 5 0 τ (by decide) hblk_lt.le he1 (by omega)
          (by omega) hw01 hidx1 hacc1 hpow1 (by decide) (by decide) hv').1,
        (hS_mk 5 blk e0 lo' hi' w00 idx0 acc0 pow0 5 0 τ (by decide) hblk_lt.le he1 (by omega)
          (by omega) hw01 hidx1 hacc1 hpow1 (by decide) (by decide) hv5).1,
        hs5_eq.symm ▸ hv5⟩
    have h3_4 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨mkS 3 blk e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0, τ, []⟩ ⟨s4C, τ, []⟩
        1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := fcComp_step3 (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
        (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := [])
        (s := mkS 3 blk e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0) rfl
      exact StepRun.single hst hnh hS3
        ⟨(hS4C_valid le_rfl (Nat.zero_le _) le_rfl).2.1,
          length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
            (Or.inl (hS4C_valid le_rfl (Nat.zero_le _) le_rfl).1)⟩
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    let s5 : FixedCardSt := mkS 5 blk e0 w0 w0 w00 idx0 acc0 pow0 5 0
    have hbinC : ∃ t ≤ bW + 2,
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s4C, τ, []⟩ ⟨s5, τ, []⟩ t Smax Qlen (bW + 1) Pmax := by
      have hrun := run_binSearch (kFn := kFn) wSpec x hm hb R τ [] Bmax hB_base s4C rfl
        rfl rfl (Nat.zero_le _)
          (by dsimp [s4C, mkS]; exact (Nat.sub_le _ _).trans_lt hMhi_lt)
          hS4C_valid Wblk
        (fun {lo' hi'} _ _ _ =>
          searchQueryWeight_uncomp_eq (wIn := wSpec.wIn x) hbeq_blk hblk_c
            ({ s4C with lo := lo', hi := hi' }).toQParams rfl rfl (Or.inl rfl))
        w0 (Nat.zero_le _) (by dsimp [s4C, mkS]; omega)
        (fun t _ _ => by
          obtain ⟨⟨y0, hy0, hy0w⟩, hle⟩ := minSubsetWeight_spec hne (W := Wblk)
          exact ⟨fun ⟨y, hy, hyw⟩ => (hle y hy).trans hyw,
            fun ht => ⟨y0, hy0, hy0w.le.trans ht⟩⟩)
      simpa [s4C, s5, mkS, bW, Smax, Qlen, Pmax] using hrun
    obtain ⟨tC, htC, hrunC⟩ := hbinC
    let s6 (ph e' lo' idx' acc' pow' : ℕ) : FixedCardSt :=
      mkS ph blk e' lo' w0 w0 idx' acc' pow' 5 0
    have h5_6 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s5, τ, []⟩ ⟨s6 6 0 w0 idx0 acc0 pow0, τ, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := fcComp_step5 (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
        (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := [])
        (s := s5) rfl
      exact StepRun.single hst hnh
        ⟨(hS4C_valid (Nat.zero_le w0) le_rfl (by omega)).2.2.1,
          length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
            (Or.inl (hS4C_valid (Nat.zero_le w0) le_rfl (by omega)).2.2.2)⟩
        (fcComp_s6_valid (kFn := kFn) wSpec x blk hblk_lt hblk_c w0 hwMin_lt 6 0 w0 idx0 acc0 pow0
          τ (Or.inl rfl) (Nat.zero_le _) hwMin_lt.le hidx1 hacc1 hpow1).2
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    -- Prefix scan over non-threshold indices `0 .. k - 1`:
    have hscan_prefix : ∀ (k : ℕ) (hk : k ≤ m),
        (∀ j (hj : j < k), ¬ IsThresholdElement F Wblk ⟨j, hj.trans_le hk⟩) →
        ∃ t ≤ k * (bCat + bIn + 4), ∃ idxK accK powK : ℕ,
          idxK ≤ bW ∧ accK ≤ Mhi ∧ powK ≤ 2 ^ bW ∧
          StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s6 6 0 w0 idx0 acc0 pow0, τ, []⟩ ⟨s6 6 k w0 idxK accK powK, τ, []⟩
            t Smax Qlen (bW + 1) Pmax := by
      intro k hk hno
      induction k with
      | zero =>
        exact ⟨0, Nat.zero_le _, idx0, acc0, pow0, hidx1, hacc1, hpow1,
          StepRun.refl (fcComp_s6_valid (kFn := kFn) wSpec x blk hblk_lt hblk_c w0 hwMin_lt
            6 0 w0 idx0 acc0 pow0 τ (Or.inl rfl) (Nat.zero_le _) hwMin_lt.le hidx1 hacc1 hpow1).2⟩
      | succ k ihk =>
        obtain ⟨t0, ht0, idx2, acc2, pow2, hi0, ha0, hp0, hr0⟩ :=
          ihk (by omega) fun j hj => hno j (by omega)
        obtain ⟨t1, ht1, idx3, acc3, pow3, hi1, ha1, hp1, hr1⟩ :=
          (fcComp_test_one (kFn := kFn) hm hb wSpec R x τ₀ τ hne blk hblk_lt hblk_c hbeq_blk
            k (by change k < m; omega) idx2 acc2 pow2 hi0 ha0 hp0).1 (hno k (Nat.lt_succ_self k))
        exact ⟨t0 + t1, by rw [Nat.succ_mul]; dsimp only [bCat, m, bIn, n] at ht0 ht1 ⊢; omega,
          idx3, acc3, pow3, hi1, ha1, hp1, hr0.trans hr1⟩
    -- Branch A vs Branch B:
    by_cases hiso : IsMinIsolating F Wblk
    · obtain ⟨yStar, hyMin, hyUniq⟩ := hiso
      have hno_th : ∀ j (hj : j < m), ¬ IsThresholdElement F Wblk ⟨j, hj⟩ := by
        intro j hj ⟨y, z, hmy, hmz, hye, hze⟩
        have hy : y = yStar := hyUniq y hmy
        have hz : z = yStar := hyUniq z hmz
        rw [hy] at hye; rw [hz] at hze; simp [hye] at hze
      obtain ⟨tSc, htSc, idxM, accM, powM, hiM, haM, hpM, hrunSc⟩ :=
        hscan_prefix m le_rfl hno_th
      obtain ⟨lom, hlom, hrunEmit⟩ := fcComp_iso_emit (kFn := kFn) hm hb wSpec R x τ₀ τ
        blk hblk_lt hblk_c hbeq_blk yStar hyMin hyUniq idxM accM powM hiM haM hpM
      have hout_ok : ValidSearchOutput encBits target (true :: List.ofFn yStar) := by
        have hmin_wIn : IsMinWitness F (wSpec.wIn x) yStar := by
          refine isMinWitness_wIn_of_combinedWeight (Vmax := 2 ^ bCat)
            (fun e => readCatNat_lt _ _ _) ?_ hyMin
          have h1 : m * 2 ^ bCat < 2 ^ bIdx * 2 ^ bCat :=
            Nat.mul_lt_mul_of_pos_right (lt_two_pow_srchBIdx m) (Nat.two_pow_pos _)
          rw [← pow_add, add_comm bIdx bCat] at h1
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by omega) (by
            change bCat + bIdx ≤ srchBShift m; dsimp only [bCat, bIdx, srchBShift_eq]; omega))
        have htar : target (List.ofFn yStar) := ⟨yStar, rfl, hmin_wIn⟩
        dsimp only [ValidSearchOutput_eq]; rw [ite_eq_left ⟨_, htar⟩]
        exact ⟨_, htar, rfl⟩
      obtain ⟨tDec, htDec, sEnd, hEnd99, hrunDec⟩ :=
        fixedCard_run_decompress hm hb wSpec R x hcLen τ₀ hm_pos hne blk τ eArr
          (true :: List.ofFn yStar) (s6 15 m lom idxM accM powM) rfl rfl rfl rfl rfl
          rfl rfl rfl rfl le_rfl hlom
          (show (s6 15 m lom idxM accM powM).hi ≤ Mhi by dsimp only [s6, mkS]; omega)
          (show (s6 15 m lom idxM accM powM).w0 ≤ Mhi by dsimp only [s6, mkS]; omega)
          hiM haM hpM
          (show (s6 15 m lom idxM accM powM).retPhase ≤ 99 by dsimp only [s6, mkS]; decide)
          (show (s6 15 m lom idxM accM powM).qMode ≤ 5 by dsimp only [s6, mkS]; decide) hinv
      have hdec_le : blk * (bIdx + 2 * bW + 4 * bCat + 16) ≤
          m * (bIdx + 2 * bW + 4 * bCat + 16) := Nat.mul_le_mul_right _ hblk_lt.le
      refine ⟨_, ?_, sEnd, true :: List.ofFn yStar, hEnd99, hout_ok,
        ((((h3_4.trans hrunC).trans h5_6).trans hrunSc).trans hrunEmit).trans hrunDec⟩
      have hrem1 : 1 * (bW + m * (bCat + bIn + 6) + 4 * bCat + 16) ≤
          (rem + 1) * (bW + m * (bCat + bIn + 6) + 4 * bCat + 16) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos rem)
      have hsc_le : m * (bCat + bIn + 4) ≤ m * (bCat + bIn + 6) :=
        Nat.mul_le_mul_left m (by omega)
      rw [one_mul] at hrem1; dsimp only [bIdx, bW, bCat, m, bIn, n] at *; omega
    · have hex_th : ∃ e : ℕ, ∃ he : e < m, IsThresholdElement F Wblk ⟨e, he⟩ := by
        obtain ⟨e, hth, _, _, _⟩ := claim1_threshold_of_not_minIsolating hne hiso
        exact ⟨e.val, e.isLt, hth⟩
      set e₀ := Nat.find hex_th
      obtain ⟨he₀_lt, hth_e₀⟩ := Nat.find_spec hex_th
      have hno_before : ∀ j (hj : j < e₀), ¬ IsThresholdElement F Wblk ⟨j, hj.trans he₀_lt⟩ :=
        fun j hj hth => Nat.find_min hex_th hj ⟨hj.trans he₀_lt, hth⟩
      obtain ⟨tSc, htSc, idxE, accE, powE, hiE, haE, hpE, hrunSc⟩ :=
        hscan_prefix e₀ he₀_lt.le hno_before
      obtain ⟨tHit, htHit, acc10, pow10, ha10, hp10, hrunHit⟩ :=
        (fcComp_test_one (kFn := kFn) hm hb wSpec R x τ₀ τ hne blk hblk_lt hblk_c hbeq_blk
          e₀ he₀_lt idxE accE powE hiE haE hpE).2 hth_e₀
      obtain ⟨tC1, τ3, lo10, htC1, hlo10, hinv_next, hrunC1⟩ :=
        fcComp_compress_one_blk (kFn := kFn) hm hb wSpec R x hcLen τ₀ τ hm_pos hne blk hblk_lt
          eArr hinv e₀ he₀_lt hth_e₀ acc10 pow10 ha10 hp10
      have he₀_le_Mhi : e₀ ≤ Mhi := he₀_lt.le.trans hm_le_Mhi
      by_cases hmore : blk + 1 < m
      · rw [ite_eq_left hmore] at hrunC1
        let sNext3 := mkS 3 (blk + 1) e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0
        obtain ⟨tRest, htRest, sEnd, outF, hEnd99, houtF, hrunRest⟩ :=
          ih (blk + 1) τ3 (Function.update eArr blk e₀) sNext3 (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl he₀_lt.le hlo10
            (show sNext3.hi ≤ Mhi by dsimp only [sNext3, mkS]; omega)
            (show sNext3.w0 ≤ Mhi by dsimp only [sNext3, mkS]; omega) hbIdx_le_bW
            ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10
            (show sNext3.retPhase ≤ 99 by dsimp only [sNext3, mkS]; decide)
            (show sNext3.qMode ≤ 5 by dsimp only [sNext3, mkS]; decide) hinv_next
        refine ⟨_, ?_, sEnd, outF, hEnd99, houtF,
          (((((h3_4.trans hrunC).trans h5_6).trans hrunSc).trans hrunHit).trans hrunC1).trans
            hrunRest⟩
        have he0_sc : (e₀ + 1) * (bCat + bIn + 4) ≤ m * (bCat + bIn + 6) :=
          Nat.mul_le_mul he₀_lt (by omega)
        rw [Nat.succ_mul] at he0_sc ⊢
        dsimp only [bIdx, bW, bCat, srchBCat_eq, m, bIn, n] at *
        omega
      · rw [ite_eq_right hmore] at hrunC1
        have hblk_eq_m : blk + 1 = mFn (enc x).length := by dsimp only [m, n] at hsum hmore; omega
        let sNext20 := mkS 20 (blk + 1) e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0
        obtain ⟨tRest, htRest, sEnd, outF, hEnd99, houtF, hrunRest⟩ :=
          fixedCard_run_prefixFix hm hb wSpec R hcard x hcLen τ₀ hm_pos hne hk_le τ3
            (Function.update eArr blk e₀) sNext20 rfl rfl rfl rfl rfl rfl rfl rfl hblk_eq_m
            he₀_lt.le hlo10
            (show sNext20.hi ≤ Mhi by dsimp only [sNext20, mkS]; omega)
            (show sNext20.w0 ≤ Mhi by dsimp only [sNext20, mkS]; omega) hbIdx_le_bW
            ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10
            (show sNext20.retPhase ≤ 99 by dsimp only [sNext20, mkS]; decide)
            (show sNext20.qMode ≤ 5 by dsimp only [sNext20, mkS]; decide)
            (by
              exact (congrArg (fun k => CompInv (m := mFn (enc x).length) F (wSpec.wIn x) τ₀ k τ3
                (Function.update eArr blk e₀)) hblk_eq_m).mp hinv_next)
        refine ⟨_, ?_, sEnd, outF, hEnd99, houtF,
          (((((h3_4.trans hrunC).trans h5_6).trans hrunSc).trans hrunHit).trans hrunC1).trans
            hrunRest⟩
        have he0_sc : (e₀ + 1) * (bCat + bIn + 4) ≤ m * (bCat + bIn + 6) :=
          Nat.mul_le_mul he₀_lt (by omega)
        rw [Nat.succ_mul] at he0_sc ⊢
        dsimp only [bIdx, bW, bCat, srchBCat_eq, m, bIn, n] at *
        omega

end

end Papers.arxiv_2512_09374

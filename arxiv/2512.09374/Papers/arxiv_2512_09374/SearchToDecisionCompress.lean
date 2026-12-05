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


public import Papers.arxiv_2512_09374.SearchToDecisionCompressStep

/-!
# Compression-Loop Trace for General `PSPACE` Catalytic Search

Proves `pspace_run_compress`: starting from `phase 3` with `blk + rem = N`
(`N = pspaceNBlks k m sVal`, `rem > 0`) and `CompInvN N` on blocks `0 .. blk - 1` (with all
VRAM bits `< blk` cleared to `false`), `pspaceSearchMachine` either finds a min-isolating block
(emitting the unique minimum witness and decompressing to `phase 99` with `τ₀` restored) or
compresses all `N` blocks and enters `phase 20` with all `N` VRAM bits initialized to `false`.
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing.MultiTapeTM

private theorem psComp_compress_one_blk {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ τ : Fin cLen → Bool) (sBase : PspaceSrchSt)
    (hn1 : sBase.n = (enc x).length) (hm1 : sBase.m = mFn (enc x).length)
    (hb1 : sBase.bIn = bInFn (enc x).length) (hs1 : sBase.sVal = sFn (enc x).length)
    (hmhi1 : sBase.mhi = 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hbsh1 : sBase.bShiftPow = 2 ^ srchBShift (mFn (enc x).length))
    (hbst1 : sBase.bStep = 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (htm1 : PspaceTmRegsLe sBase (pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen))
    (hm_pos : 0 < mFn (enc x).length)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty)
    (blk : ℕ) (hblk_lt : blk < pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
    (eArr : ℕ → ℕ)
    (hinv : CompInvN (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
      {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ blk τ eArr)
    (hvram_pre : ∀ v (hv : v < blk),
      τ ⟨srchVramPos (mFn (enc x).length) v,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (hv.trans hblk_lt)) hcLen⟩ = false)
    (e₀ : ℕ) (he₀_lt : e₀ < mFn (enc x).length)
    (hth_e₀ : IsThresholdElement {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
      (blockWeight (wSpec.wIn x) τ₀ blk) ⟨e₀, he₀_lt⟩)
    (acc10 pow10 : ℕ)
    (ha10 : acc10 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hp10 : pow10 ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let N := pspaceNBlks k m (sFn n)
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Smax := 60 * (Nat.log2 Bmax + 1) + 30
    let Qlen := n + m * bW + bW
    let Pmax := max n cLen
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let F : Set (Fin m → Bool) := {z | R (x, List.ofFn z)}
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let w0 := minSubsetWeight F Wblk
    let mkS (ph blk' e' lo' hi' w0' idx' acc' pow2' : ℕ) : PspaceSrchSt :=
      { sBase with
        phase := ph, blk := blk', e := e', lo := lo', hi := hi', w0 := w0',
        idx := idx', acc := acc', pow2 := pow2', retPhase := 5, qMode := 0 }
    ∃ (t : ℕ) (τ3 : Fin cLen → Bool) (lo10 : ℕ),
      t ≤ 2 * srchBCat m + srchBIdx m + 2 ∧ lo10 ≤ 2 ^ srchEHi m bIn ∧
      CompInvN N F (wSpec.wIn x) τ₀ (blk + 1) τ3 (Function.update eArr blk e₀) ∧
      (∀ v (hv : v < blk + 1),
        τ3 ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (lt_of_lt_of_le hv hblk_lt)) hcLen⟩ = false) ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10, τ, []⟩
        ⟨if blk + 1 < N then mkS 3 (blk + 1) e₀ lo10 w0 w0 (srchBIdx m) (e₀ / 2 ^ srchBIdx m) pow10
         else { mkS 20 (blk + 1) e₀ lo10 w0 w0 0 (e₀ / 2 ^ srchBIdx m) pow10 with
           hasBest := 0, bestW := 0 }, τ3, []⟩
        t Smax Qlen (bW + 1) Pmax := by
  classical
  intro n m bIn bW N Bmax Smax Qlen Pmax M A qWord F Wblk w0 mkS
  set bIdx := srchBIdx m
  set bCat := srchBCat m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  have h1_le_Mhi : 1 ≤ Mhi := Nat.one_le_two_pow
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (pspaceBmax_base_le ..)
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  have hblk_le_cLen : ∀ j < N, (j + 1) * srchBlockLen m ≤ cLen := fun j hj =>
    (Nat.mul_le_mul_right _ hj).trans hcLen
  have hblk_c : (blk + 1) * srchBlockLen m ≤ cLen := hblk_le_cLen blk hblk_lt
  have hblk_le : blk ≤ cLen := hblk_lt.le.trans hN_le_cLen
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
    psComp_s6_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sBase hn1 hm1 hb1 hs1 hmhi1 hbsh1
      hbst1 htm1 blk hblk_le hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0 τ' hph' he0 hlo0 hi0 ha0 hp0
  have hbl_eq : srchBlockLen m = m * bCat := rfl
  -- Phase 10/11: copy slot `m - 1` -> slot `e₀` when `e₀ < m - 1`.
  have h10_to_12 : ∃ (t10 : ℕ) (τ1 : Fin cLen → Bool) (lo10 : ℕ),
      t10 ≤ 2 * bCat + 1 ∧ lo10 ≤ Mhi ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10, τ, []⟩
        ⟨mkS 12 blk e₀ lo10 w0 w0 0 e₀ pow10, τ1, []⟩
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
    · have hcopy : ∀ j ≤ bCat, ∃ (τj : Fin cLen → Bool) (loj : ℕ), loj ≤ Mhi ∧
          StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10, τ, []⟩
            ⟨mkS 10 blk e₀ loj w0 w0 j acc10 pow10, τj, []⟩
            (2 * j) Smax Qlen (bW + 1) Pmax ∧
          (∀ p : Fin cLen,
            (p.val < blk * srchBlockLen m + e₀ * bCat ∨
              blk * srchBlockLen m + e₀ * bCat + j ≤ p.val) → τj p = τ p) ∧
          (∀ q < j, ∀ h1 : blk * srchBlockLen m + e₀ * bCat + q < cLen,
            ∀ h2 : blk * srchBlockLen m + (m - 1) * bCat + q < cLen,
              τj ⟨blk * srchBlockLen m + e₀ * bCat + q, h1⟩ =
                τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + q, h2⟩) := by
        intro j hj
        induction j with
        | zero =>
          exact ⟨τ, w0, hw0_lt.le, StepRun.refl (hS6 10 e₀ w0 0 acc10 pow10 τ
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) he₀_lt.le hw0_lt.le (Nat.zero_le _)
            ha10 hp10).2, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ j ihj =>
          obtain ⟨τj, loj, hloj, hrunj, houtj, hinj⟩ := ihj (by omega)
          have hjlt : j < bCat := by omega
          have hse_last : blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ cLen :=
            slot_end_le (show m - 1 < m by omega) hblk_c
          have hse_e0 : blk * srchBlockLen m + e₀ * bCat + bCat ≤ cLen := slot_end_le he₀_lt hblk_c
          have hsrc : blk * srchBlockLen m + (m - 1) * bCat + j < cLen := by omega
          have hdst : blk * srchBlockLen m + e₀ * bCat + j < cLen := by omega
          have hdst_lt_src : blk * srchBlockLen m + e₀ * bCat + bCat ≤
              blk * srchBlockLen m + (m - 1) * bCat + j := by
            have h1 : (e₀ + 1) * bCat ≤ (m - 1) * bCat := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          set bit := τj ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hsrc⟩
          have hbit_le : (if bit then (1 : ℕ) else 0) ≤ Mhi := by split_ifs <;> omega
          have hbit_eq : bit = τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hsrc⟩ := by
            dsimp only [bit]
            rw [houtj _ (Or.inr (by dsimp only; omega))]
            refine hbeq_blk _ (by dsimp only; omega) ?_; dsimp only
            have h1 : (m - 1 + 1) * bCat = m * bCat := by rw [Nat.sub_add_cancel hm_pos]
            rw [Nat.succ_mul, hbl_eq]; rw [Nat.add_mul, one_mul] at h1; omega
          obtain ⟨hst1, hnh1, hop1, hne1⟩ := psComp_step10_loop (k := k) (spec := spec)
            (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
            (qWord := qWord) (inp := enc x) (τ := τj) (out := [])
            (s := mkS 10 blk e₀ loj w0 w0 j acc10 pow10) rfl
            (by simpa [mkS, hm1] using he₀_last) (by simpa [mkS, hm1] using hjlt)
            (by simpa [mkS, hm1] using hsrc)
          have hsrc_eq : (⟨blk * srchBlockLen sBase.m + (sBase.m - 1) * srchBCat sBase.m + j,
              by simpa [hm1] using hsrc⟩ : Fin cLen) =
              ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hsrc⟩ :=
            Fin.ext (by dsimp only [bCat, m, n]; rw [hm1])
          have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨mkS 10 blk e₀ loj w0 w0 j acc10 pow10, τj, []⟩
              ⟨mkS 11 blk e₀ (if bit then 1 else 0) w0 w0 j acc10 pow10, τj, []⟩
              1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by simpa [mkS, hsrc_eq, bit] using hst1) hnh1
              (hS6 10 e₀ loj j acc10 pow10 τj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                he₀_lt.le hloj (((by omega : j ≤ bCat).trans hbCat_le_bW).trans hbW_le_B) ha10
                hp10).2
              (hS6 11 e₀ (if bit then 1 else 0) j acc10 pow10 τj
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) he₀_lt.le
                hbit_le (((by omega : j ≤ bCat).trans hbCat_le_bW).trans hbW_le_B) ha10 hp10).2
              (fun op h => by
                rw [hop1 op h]; simp only [mkS, hm1]
                exact ⟨hsrc, (le_of_lt hsrc).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne1)
          set τj1 := Function.update τj ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ bit
          obtain ⟨hst2, hnh2, hop2, hne2⟩ := psComp_step11 (k := k) (spec := spec) (mFn := mFn)
            (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
            (inp := enc x) (τ := τj) (out := [])
            (s := mkS 11 blk e₀ (if bit then 1 else 0) w0 w0 j acc10 pow10) rfl
            (by simpa [mkS, hm1] using hdst)
          have hbdec : decide ((if bit then (1 : ℕ) else 0) = 1) = bit := by cases bit <;> rfl
          have hdst_eq : (⟨blk * srchBlockLen sBase.m + e₀ * srchBCat sBase.m + j,
              by simpa [hm1] using hdst⟩ : Fin cLen) =
              ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ :=
            Fin.ext (by dsimp only [bCat, m, n]; rw [hm1])
          have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨mkS 11 blk e₀ (if bit then 1 else 0) w0 w0 j acc10 pow10, τj, []⟩
              ⟨mkS 10 blk e₀ (if bit then 1 else 0) w0 w0 (j + 1) acc10 pow10, τj1, []⟩
              1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by simpa [mkS, hbdec, hdst_eq, τj1] using hst2) hnh2
              (hS6 11 e₀ (if bit then 1 else 0) j acc10 pow10 τj
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) he₀_lt.le
                hbit_le (((by omega : j ≤ bCat).trans hbCat_le_bW).trans hbW_le_B) ha10 hp10).2
              (hS6 10 e₀ (if bit then 1 else 0) (j + 1) acc10 pow10 τj1
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) he₀_lt.le
                hbit_le ((hj.trans hbCat_le_bW).trans hbW_le_B) ha10 hp10).2
              (fun op h => by
                rw [hop2 op h]; simp only [mkS, hm1]
                exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne2)
          refine ⟨τj1, if bit then 1 else 0, hbit_le,
            by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunj.trans hstep1).trans hstep2,
            fun p hp => ?_, fun q hq h1 h2 => ?_⟩
          · have hne : p ≠ ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            dsimp only [τj1]; rw [Function.update_of_ne hne]; exact houtj p (by omega)
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt' | rfl
            · have hne : (⟨blk * srchBlockLen m + e₀ * bCat + q, h1⟩ : Fin cLen) ≠
                  ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hinj q hlt' h1 h2
            · simp [τj1, hbit_eq]
      obtain ⟨τ1, lo10, hlo10, hrun10, hout10, hin10⟩ := hcopy bCat le_rfl
      obtain ⟨hstE, hnhE, hopE, hneE⟩ := psComp_step10_exit (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ1) (out := []) (s := mkS 10 blk e₀ lo10 w0 w0 bCat acc10 pow10) rfl
        (fun h => Nat.lt_irrefl bCat (by
          have h2 := h.2; dsimp only [mkS] at h2; rw [hm1] at h2; exact h2))
      have hexit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨mkS 10 blk e₀ lo10 w0 w0 bCat acc10 pow10, τ1, []⟩
          ⟨mkS 12 blk e₀ lo10 w0 w0 0 e₀ pow10, τ1, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single hstE hnhE
          (hS6 10 e₀ lo10 bCat acc10 pow10 τ1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            he₀_lt.le hlo10 (hbCat_le_bW.trans hbW_le_B) ha10 hp10).2
          (hS6 12 e₀ lo10 0 e₀ pow10 τ1
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            he₀_lt.le hlo10 (Nat.zero_le _) he₀_le_Mhi hp10).2
          (fun op h => by rw [hopE op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hneE)
      exact ⟨2 * bCat + 1, τ1, lo10, le_rfl, hlo10, hrun10.trans hexit, hout10, fun _ => hin10⟩
    · obtain ⟨hstE, hnhE, hopE, hneE⟩ := psComp_step10_exit (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := []) (s := mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10) rfl
        (fun h => he₀_last (by simpa [mkS, hm1] using h.1))
      have hexit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨mkS 10 blk e₀ w0 w0 w0 0 acc10 pow10, τ, []⟩
          ⟨mkS 12 blk e₀ w0 w0 w0 0 e₀ pow10, τ, []⟩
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
  have h12_loop : ∀ j ≤ bIdx, ∃ τj : Fin cLen → Bool,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨mkS 12 blk e₀ lo10 w0 w0 0 e₀ pow10, τ1, []⟩
        ⟨mkS 12 blk e₀ lo10 w0 w0 j (e₀ / 2 ^ j) pow10, τj, []⟩
        j Smax Qlen (bW + 1) Pmax ∧
      (∀ p : Fin cLen,
        (p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
          blk * srchBlockLen m + (m - 1) * bCat + j ≤ p.val) → τj p = τ1 p) ∧
      (∀ q < j, ∀ h1 : blk * srchBlockLen m + (m - 1) * bCat + q < cLen,
        τj ⟨blk * srchBlockLen m + (m - 1) * bCat + q, h1⟩ = Nat.testBit e₀ q) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨τ1, by simpa using StepRun.refl (hS6 12 e₀ lo10 0 e₀ pow10 τ1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          he₀_lt.le hlo10 (Nat.zero_le _) he₀_le_Mhi hp10).2,
        fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ j ihj =>
      obtain ⟨τj, hrunj, houtj, hinj⟩ := ihj (by omega)
      have hjlt : j < bIdx := by omega
      have hse_last : blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ cLen :=
        slot_end_le (show m - 1 < m by dsimp only [m, n]; omega) hblk_c
      have hbi_lt_bc : bIdx < bCat := by dsimp only [bIdx, bCat, srchBCat_eq]; omega
      have hdst : blk * srchBlockLen m + (m - 1) * bCat + j < cLen := by omega
      set τj1 := Function.update τj ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩
        (decide (e₀ / 2 ^ j % 2 = 1))
      obtain ⟨hst, hnh, hop, hne'⟩ := psComp_step12_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τj) (out := [])
        (s := mkS 12 blk e₀ lo10 w0 w0 j (e₀ / 2 ^ j) pow10) rfl
        (by simpa [mkS, hm1] using hjlt) (by simpa [mkS, hm1] using hdst)
      have hdst_eq : (⟨blk * srchBlockLen sBase.m + (sBase.m - 1) * srchBCat sBase.m + j,
          by simpa [hm1] using hdst⟩ : Fin cLen) =
          ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ :=
        Fin.ext (by dsimp only [bCat, m, n]; rw [hm1])
      have hstep : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨mkS 12 blk e₀ lo10 w0 w0 j (e₀ / 2 ^ j) pow10, τj, []⟩
          ⟨mkS 12 blk e₀ lo10 w0 w0 (j + 1) (e₀ / 2 ^ (j + 1)) pow10, τj1, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          simpa [mkS, hdst_eq, τj1, Nat.div_div_eq_div_mul, ← pow_succ] using hst) hnh
          (hS6 12 e₀ lo10 j (e₀ / 2 ^ j) pow10 τj
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            he₀_lt.le hlo10 (((by omega : j ≤ bIdx).trans hbIdx_le_bW).trans hbW_le_B)
            ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10).2
          (hS6 12 e₀ lo10 (j + 1) (e₀ / 2 ^ (j + 1)) pow10 τj1
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            he₀_lt.le hlo10 ((hj.trans hbIdx_le_bW).trans hbW_le_B)
            ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10).2
          (fun op h => by
            rw [hop op h]; simp only [mkS, hm1]
            exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne')
      refine ⟨τj1, hrunj.trans hstep, fun p hp => ?_, fun q hq h1 => ?_⟩
      · have hne : p ≠ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        dsimp only [τj1]; rw [Function.update_of_ne hne]; exact houtj p (by omega)
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt' | rfl
        · have hne : (⟨blk * srchBlockLen m + (m - 1) * bCat + q, h1⟩ : Fin cLen) ≠
              ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hinj q hlt' h1
        · simp [τj1, ← Nat.testBit_eq_decide_div_mod_eq]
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
  have hvram_post : ∀ v (hv : v < blk + 1),
      τ3 ⟨srchVramPos m v,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (lt_of_lt_of_le hv hblk_lt)) hcLen⟩ = false := by
    intro v hv
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | rfl
    · rw [hout_blk3 _ (Or.inl (by
        have h1 : srchVramPos m v < (v + 1) * srchBlockLen m := srchVramPos_lt hm_pos (by omega)
        have h2 : (v + 1) * srchBlockLen m ≤ blk * srchBlockLen m := Nat.mul_le_mul_right _ hlt
        dsimp only; omega))]
      exact hvram_pre v hlt
    · simp [τ3]
  have hcomp_new : BlockCompressed (m := m) τ₀ τ3 blk e₀ := by
    refine ⟨he₀_lt, ?_, ?_, ?_⟩
    · have hse : blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ cLen :=
        slot_end_le (show m - 1 < m by dsimp only [m, n]; omega) hblk_c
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
  have hinv_next : CompInvN N F (wSpec.wIn x) τ₀ (blk + 1) τ3 eArr' := by
    refine ⟨by dsimp only [N, m, n] at *; omega, fun j hj => ?_,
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
          slot_end_le (show m - 1 < m by dsimp only [m, n]; omega)
            (hblk_le_cLen j (hlt.trans hblk_lt))
        have hse_i : j * srchBlockLen m + (m - 1) * bCat + bIdx ≤ cLen := by omega
        refine readCatNat_congr hse_i hse_i fun i hi =>
          hagree (m - 1) (by dsimp only [m, n]; omega) i (by change i < bIdx at hi; omega) _
      · subst j
        have hupd : eArr' blk = e₀ := Function.update_self blk e₀ eArr
        exact ⟨hupd.symm ▸ he₀_lt, by simpa [hupd] using hth_e₀, by simpa [hupd] using hcomp_new⟩
    · rw [hout_blk3 p (Or.inr (le_trans (Nat.mul_le_mul_right _ hj1) hp1))]
      exact hinv.2.2.1 j (by omega) hj2 p hp1 hp2
    · rw [hout_blk3 p (Or.inr (le_trans (Nat.mul_le_mul_right _ hblk_lt) hp))]
      exact hinv.2.2.2 p hp
  -- Phase 12 final exit step (`idx = bIdx`).
  obtain ⟨hstE, hnhE, hopE, hneE⟩ := psComp_step12_exit (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τ2) (out := [])
    (s := mkS 12 blk e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10) rfl
    (by change ¬ bIdx < srchBIdx sBase.m; rw [hm1]; exact Nat.lt_irrefl _)
    (by simpa [mkS, hm1] using hvram_blk)
  let sEnd : PspaceSrchSt :=
    if blk + 1 < N then mkS 3 (blk + 1) e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10
    else { mkS 20 (blk + 1) e₀ lo10 w0 w0 0 (e₀ / 2 ^ bIdx) pow10 with
      hasBest := 0, bestW := 0 }
  have hvNext : sEnd.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
    pspace_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x sEnd
      (by dsimp only [sEnd, mkS]; split_ifs <;> exact hn1)
      (by dsimp only [sEnd, mkS]; split_ifs <;> exact hm1)
      (by dsimp only [sEnd, mkS]; split_ifs <;> exact hb1)
      (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
      (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
      (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
      (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
      (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
  have htmNext : PspaceTmRegsLe sEnd Bmax := by
    dsimp only [sEnd, mkS]
    split_ifs
    · exact htm1
    · exact ⟨Nat.zero_le _, Nat.zero_le _, htm1.2.2⟩
  have hSnext := pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sEnd τ3
    (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hn1)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hm1)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hb1)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hs1)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hmhi1.le)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hbsh1.le)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hbst1.le)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact (Nat.succ_le_of_lt hblk_lt).trans hN_le_cLen)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact he₀_lt.le)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hlo10)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hw0_lt.le)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hw0_lt.le)
    (by
      dsimp only [sEnd, mkS]; split_ifs
      · exact hbIdx_le_bW.trans hbW_le_B
      · exact Nat.zero_le _)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact (Nat.div_le_self _ _).trans he₀_le_Mhi)
    (by dsimp only [sEnd, mkS]; split_ifs <;> exact hp10)
    (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
    (by dsimp only [sEnd, mkS]; split_ifs <;> simp)
    htmNext hvNext
  have h12_exit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨mkS 12 blk e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10, τ2, []⟩
      ⟨sEnd, τ3, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      rw [hstE]; dsimp only [sEnd, mkS, τ3]; simp only [hm1, hs1]; split_ifs <;> rfl) hnhE
      (hS6 12 e₀ lo10 bIdx (e₀ / 2 ^ bIdx) pow10 τ2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        he₀_lt.le hlo10 (hbIdx_le_bW.trans hbW_le_B)
        ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10).2
      hSnext
      (fun op h => by
        rw [hopE op h]; simp only [mkS, hm1]
        exact ⟨hvram_blk, (le_of_lt hvram_blk).trans (le_max_right _ _)⟩)
      (fun h => absurd h hneE)
  exact ⟨t10 + bIdx + 1, τ3, lo10, by omega, hlo10, hinv_next, hvram_post,
    (hrun10.trans hrun12).trans h12_exit⟩

/-! ### 3. Main Compression-Loop Theorem (`phase 3 -> 99 ∨ phase 20`) -/

/-- Compression-loop trace (`phase 3`): either short-circuits on a min-isolating block to
`phase 99` with `τ₀` restored and a valid minimum witness emitted, or compresses all `N` blocks
and enters `phase 20` with all `N` VRAM bits initialized to `false`. -/
theorem pspace_run_compress {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ : Fin cLen → Bool) (hm_pos : 0 < mFn (enc x).length)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let N := pspaceNBlks k m (sFn n)
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Qlen := n + m * bW + bW
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let target : List Bool → Prop := fun yList =>
      ∃ y : Fin m → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    ∀ (rem blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) (s3 : PspaceSrchSt),
      ∀ (hsum : blk + rem = N) (hrem : 0 < rem),
      s3.phase = 3 → s3.n = n → s3.m = m → s3.bIn = bIn →
      s3.sVal = sFn n → s3.mhi = 2 ^ srchEHi m bIn →
      s3.bShiftPow = 2 ^ srchBShift m → s3.bStep = 2 ^ (bIn + srchBIdx m) →
      s3.blk = blk → s3.e ≤ m → s3.lo ≤ 2 ^ srchEHi m bIn →
      s3.hi ≤ 2 ^ srchEHi m bIn → s3.w0 ≤ 2 ^ srchEHi m bIn →
      s3.idx ≤ Bmax → s3.acc ≤ 2 ^ srchEHi m bIn → s3.pow2 ≤ Bmax →
      s3.retPhase ≤ 99 → s3.qMode ≤ 5 → PspaceTmRegsLe s3 Bmax →
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ blk τ eArr →
      (∀ v (hv : v < blk),
        τ ⟨srchVramPos m v,
          lt_of_lt_of_le
            (srchVramPos_lt hm_pos (hv.trans (by dsimp only [N, m, n] at hsum; omega)))
            hcLen⟩ = false) →
      (∃ t ≤ rem * (bW + m * (srchBCat m + bIn + 6) + 4 * srchBCat m + 16) +
          N * (srchBIdx m + 2 * bW + 4 * srchBCat m + 16) + 1,
        ∃ (sEnd : PspaceSrchSt) (outF : List Bool),
          sEnd.phase = 99 ∧ ValidSearchOutput encBits target outF ∧
          StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s3, τ, []⟩ ⟨sEnd, τ₀, outF⟩ t
            (60 * (Nat.log2 Bmax + 1) + 30) Qlen (bW + 1) (max n cLen)) ∨
      (∃ t ≤ rem * (bW + m * (srchBCat m + bIn + 6) + 4 * srchBCat m + 16),
        ∃ (s20 : PspaceSrchSt) (τF : Fin cLen → Bool) (eArrF : ℕ → ℕ),
          s20.phase = 20 ∧ s20.n = n ∧ s20.m = m ∧ s20.bIn = bIn ∧ s20.sVal = sFn n ∧
          s20.mhi = 2 ^ srchEHi m bIn ∧ s20.bShiftPow = 2 ^ srchBShift m ∧
          s20.bStep = 2 ^ (bIn + srchBIdx m) ∧ s20.blk = N ∧ s20.e ≤ m ∧
          s20.lo ≤ 2 ^ srchEHi m bIn ∧ s20.hi ≤ 2 ^ srchEHi m bIn ∧
          s20.w0 ≤ 2 ^ srchEHi m bIn ∧ s20.idx = 0 ∧ s20.acc ≤ 2 ^ srchEHi m bIn ∧
          s20.pow2 ≤ Bmax ∧ s20.retPhase ≤ 99 ∧ s20.qMode ≤ 5 ∧
          s20.hasBest = 0 ∧ s20.bestW = 0 ∧ PspaceTmRegsLe s20 Bmax ∧
          CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τF eArrF ∧
          (∀ v (hv : v < N),
            τF ⟨srchVramPos m v, lt_of_lt_of_le (srchVramPos_lt hm_pos hv) hcLen⟩ = false) ∧
          StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s3, τ, []⟩ ⟨s20, τF, []⟩ t
            (60 * (Nat.log2 Bmax + 1) + 30) Qlen (bW + 1) (max n cLen)) := by
  classical
  intro n m bIn bW N Bmax Qlen M A qWord target
  set Smax := 60 * (Nat.log2 Bmax + 1) + 30
  set Pmax := max n cLen
  set F : Set (Fin m → Bool) := {z : Fin m → Bool | R (x, List.ofFn z)}
  set bIdx := srchBIdx m
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax := pspaceBmax_base_le ..
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_base
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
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
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ rem ih =>
    intro blk τ eArr s3 hsum _ hph hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 htm1 hinv hvram
    have hblk_lt : blk < N := by omega
    have hblk_le : blk ≤ cLen := hblk_lt.le.trans hN_le_cLen
    have hblk_c : (blk + 1) * srchBlockLen m ≤ cLen := (Nat.mul_le_mul_right _ hblk_lt).trans hcLen
    have hbeq_blk : BlockEq (m := m) τ₀ τ blk := hinv.2.2.1 blk le_rfl hblk_lt
    set Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    have hwMin_lt : minSubsetWeight F Wblk < Mhi := by
      obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec hne (W := Wblk)
      rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
    set w0 := minSubsetWeight F Wblk
    let mkS (ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' : ℕ) : PspaceSrchSt :=
      { s3 with
        phase := ph, blk := blk', e := e', lo := lo', hi := hi', w0 := w0',
        idx := idx', acc := acc', pow2 := pow2', retPhase := ret', qMode := qm' }
    have hv_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm',
        ph ≠ 2 → ph ≠ 4 → ph ≠ 6 → ph ≠ 9 → ph ≠ 13 →
        (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      fun _ _ _ _ _ _ _ _ _ _ _ p2 p4 p6 p9 p13 =>
        pspace_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x _
          hn1 hm1 hb1 p2 p4 p6 p9 p13
    have hS_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' (τ' : Fin cLen → Bool),
        ph ≤ 99 → blk' ≤ N → e' ≤ m → lo' ≤ Mhi → hi' ≤ Mhi → w0' ≤ Mhi →
        idx' ≤ Bmax → acc' ≤ Mhi → pow2' ≤ Bmax → ret' ≤ 99 → qm' ≤ 5 →
        (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
        (encPspaceSrchSt (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm')).length ≤ Smax ∧
        (encSearchQSt (M.qInit (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm', 0))).length ≤
          Smax :=
      fun ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' τ' hph' hblk' he' hlo' hhi' hw0' hidx'
        hacc' hpow' hret' hqm' hv =>
        pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x _ τ' hph' hn1 hm1 hb1 hs1
          hmhi1.le hbsh1.le hbst1.le (hblk'.trans hN_le_cLen) he' hlo' hhi' hw0' hidx' hacc' hpow'
          hret' hqm' htm1 hv
    have hS3 := pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s3 τ
      (by omega) hn1 hm1 hb1 hs1 hmhi1.le hbsh1.le hbst1.le (hblk1.symm ▸ hblk_le) he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 htm1
      (pspace_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x s3
        hn1 hm1 hb1 (by omega) (by omega) (by omega) (by omega) (by omega))
    -- Step 1: `phase 3 -> 4 -> 5 -> 6` finds `w0 = minSubsetWeight F Wblk`.
    let s4C : PspaceSrchSt :=
      mkS 4 blk s3.e 0 (Mhi - 1) s3.w0 s3.idx s3.acc s3.pow2 5 0
    have hS4C_valid : ∀ {lo' hi'}, 0 ≤ lo' → lo' ≤ hi' → hi' ≤ Mhi - 1 →
        let s' := { s4C with lo := lo', hi := hi' }
        s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
        (encPspaceSrchSt s').length ≤ Smax ∧
        (encPspaceSrchSt { s' with phase := 5 }).length ≤ Smax ∧
        ({ s' with phase := 5 }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
          x cLen) := by
      intro lo' hi' _ _ hhi' s'
      have hs'_eq : s' = mkS 4 blk s3.e lo' hi' s3.w0 s3.idx s3.acc s3.pow2 5 0 := rfl
      have hs5_eq : { s' with phase := 5 } =
          mkS 5 blk s3.e lo' hi' s3.w0 s3.idx s3.acc s3.pow2 5 0 := rfl
      have hv' : (mkS 4 blk s3.e lo' hi' s3.w0 s3.idx s3.acc s3.pow2 5 0).toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
        dsimp only [PspaceSrchSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [mkS, hn1, hm1, hb1, show (4 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (0 : ℕ) ≠ 3 by decide, or_self, ↓reduceIte]
        have hhi_raw : hi' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) :=
          hhi'.trans (Nat.sub_le _ _)
        have hlo_raw : lo' ≤ hi' := ‹lo' ≤ hi'›
        have hw0_lt_b : s3.w0 + 1 < 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by
          have hw01' : s3.w0 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) := hw01
          omega
        have hmid_lt : (lo' + hi') / 2 <
            2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by omega
        exact ⟨rfl, rfl, rfl, hw0_lt_b, hmid_lt, fun _ => by omega,
          fun _ _ => ⟨hblk_c, fun _ => by omega⟩⟩
      have hv5 := hv_mk 5 blk s3.e lo' hi' s3.w0 s3.idx s3.acc s3.pow2 5 0 (by decide) (by decide)
        (by decide) (by decide) (by decide)
      refine ⟨hs'_eq.symm ▸ hv',
        (hS_mk 4 blk s3.e lo' hi' s3.w0 s3.idx s3.acc s3.pow2 5 0 τ (by decide) hblk_lt.le he1
          (by omega) (by omega) hw01 hidx1 hacc1 hpow1 (by decide) (by decide) hv').1,
        (hS_mk 5 blk s3.e lo' hi' s3.w0 s3.idx s3.acc s3.pow2 5 0 τ (by decide) hblk_lt.le he1
          (by omega) (by omega) hw01 hidx1 hacc1 hpow1 (by decide) (by decide) hv5).1,
        hs5_eq.symm ▸ hv5⟩
    have h3_4 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s3, τ, []⟩ ⟨s4C, τ, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := psComp_step3 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := []) (s := s3) hph
      exact StepRun.single (by simpa [s4C, mkS, hblk1, hmhi1] using hst) hnh hS3
        ⟨(hS4C_valid le_rfl (Nat.zero_le _) le_rfl).2.1,
          pspace_qInit_zero_le wSpec x _ τ Bmax hB_base
            (Or.inl (hS4C_valid le_rfl (Nat.zero_le _) le_rfl).1)⟩
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    let s5 : PspaceSrchSt := mkS 5 blk s3.e w0 w0 s3.w0 s3.idx s3.acc s3.pow2 5 0
    have hbinC : ∃ t ≤ bW + 2,
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s4C, τ, []⟩ ⟨s5, τ, []⟩ t Smax Qlen (bW + 1) Pmax := by
      have hrun := pspace_run_binSearch (k := k) (spec := spec) (sFn := sFn) wSpec x hm hb R
        τ [] Bmax hB_base s4C rfl hm1 hb1 (Nat.zero_le _)
          (by dsimp [s4C, mkS]; rw [hm1, hb1]; exact (Nat.sub_le _ _).trans_lt hMhi_lt)
          hS4C_valid Wblk
        (fun {lo' hi'} _ _ _ =>
          searchQueryWeight_uncomp_eq (wIn := wSpec.wIn x) hbeq_blk hblk_c
            ({ s4C with lo := lo', hi := hi' }).toQParams rfl
            (by simp [PspaceSrchSt.toQParams_eq, s4C, mkS]) (Or.inl rfl))
        w0 (Nat.zero_le _) (by dsimp [s4C, mkS]; omega)
        (fun t _ _ => by
          obtain ⟨⟨y0, hy0, hy0w⟩, hle⟩ := minSubsetWeight_spec hne (W := Wblk)
          exact ⟨fun ⟨y, hy, hyw⟩ => (hle y hy).trans hyw,
            fun ht => ⟨y0, hy0, hy0w.le.trans ht⟩⟩)
      simpa [s4C, s5, mkS, hm1, hb1, bW, Smax, Qlen, Pmax] using hrun
    obtain ⟨tC, htC, hrunC⟩ := hbinC
    let s6 (ph e' lo' idx' acc' pow' : ℕ) : PspaceSrchSt :=
      mkS ph blk e' lo' w0 w0 idx' acc' pow' 5 0
    have h5_6 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s5, τ, []⟩ ⟨s6 6 0 w0 s3.idx s3.acc s3.pow2, τ, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := psComp_step5 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := []) (s := s5) rfl
      exact StepRun.single hst hnh
        ⟨(hS4C_valid (Nat.zero_le w0) le_rfl (by omega)).2.2.1,
          pspace_qInit_zero_le wSpec x _ τ Bmax hB_base
            (Or.inl (hS4C_valid (Nat.zero_le w0) le_rfl (by omega)).2.2.2)⟩
        (psComp_s6_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s3 hn1 hm1 hb1 hs1 hmhi1
          hbsh1 hbst1 htm1 blk hblk_le hblk_c w0 hwMin_lt 6 0 w0 s3.idx s3.acc s3.pow2 τ
          (Or.inl rfl) (Nat.zero_le _) hwMin_lt.le hidx1 hacc1 hpow1).2
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    -- Prefix scan over non-threshold indices `0 .. j - 1`:
    have hscan_prefix : ∀ (j : ℕ) (hj : j ≤ m),
        (∀ q (hq : q < j), ¬ IsThresholdElement F Wblk ⟨q, hq.trans_le hj⟩) →
        ∃ t ≤ j * (bCat + bIn + 4), ∃ idxK accK powK : ℕ,
          idxK ≤ Bmax ∧ accK ≤ Mhi ∧ powK ≤ Bmax ∧
          StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s6 6 0 w0 s3.idx s3.acc s3.pow2, τ, []⟩ ⟨s6 6 j w0 idxK accK powK, τ, []⟩
            t Smax Qlen (bW + 1) Pmax := by
      intro j hj hno
      induction j with
      | zero =>
        exact ⟨0, Nat.zero_le _, s3.idx, s3.acc, s3.pow2, hidx1, hacc1, hpow1,
          StepRun.refl (psComp_s6_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s3 hn1 hm1
            hb1 hs1 hmhi1 hbsh1 hbst1 htm1 blk hblk_le hblk_c w0 hwMin_lt 6 0 w0 s3.idx s3.acc
            s3.pow2 τ (Or.inl rfl) (Nat.zero_le _) hwMin_lt.le hidx1 hacc1 hpow1).2⟩
      | succ j ihj =>
        obtain ⟨t0, ht0, idx2, acc2, pow2, hi0, ha0, hp0, hr0⟩ :=
          ihj (by omega) fun q hq => hno q (by omega)
        obtain ⟨t1, ht1, idx3, acc3, pow3, hi1, ha1, hp1, hr1⟩ :=
          (psComp_test_one (k := k) (spec := spec) (sFn := sFn) hm hb wSpec R x τ₀ τ s3 hn1 hm1
            hb1 hs1 hmhi1 hbsh1 hbst1 htm1 hne blk hblk_le hblk_c hbeq_blk j
            (by change j < m; omega) idx2 acc2 pow2 hi0 ha0 hp0).1 (hno j (Nat.lt_succ_self j))
        exact ⟨t0 + t1, by rw [Nat.succ_mul]; dsimp only [bCat, m, bIn, n] at ht0 ht1 ⊢; omega,
          idx3, acc3, pow3, hi1, ha1, hp1, hr0.trans hr1⟩
    -- Branch A (min-isolating) vs Branch B (threshold compression):
    by_cases hiso : IsMinIsolating F Wblk
    · left
      obtain ⟨yStar, hyMin, hyUniq⟩ := hiso
      have hno_th : ∀ j (hj : j < m), ¬ IsThresholdElement F Wblk ⟨j, hj⟩ := by
        intro j hj ⟨y, z, hmy, hmz, hye, hze⟩
        have hy : y = yStar := hyUniq y hmy
        have hz : z = yStar := hyUniq z hmz
        rw [hy] at hye; rw [hz] at hze; simp [hye] at hze
      obtain ⟨tSc, htSc, idxM, accM, powM, hiM, haM, hpM, hrunSc⟩ :=
        hscan_prefix m le_rfl hno_th
      obtain ⟨lom, hlom, hrunEmit⟩ := psComp_iso_emit (k := k) (spec := spec) (sFn := sFn) hm hb
        wSpec R x τ₀ τ s3 hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 htm1 blk hblk_le hblk_c hbeq_blk yStar
        hyMin hyUniq idxM accM powM hiM haM hpM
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
        pspace_run_decompress (k := k) (spec := spec) (sFn := sFn) hm hb wSpec R x hcLen τ₀ hm_pos
          hne blk τ eArr (true :: List.ofFn yStar) (s6 15 m lom idxM accM powM) rfl hn1 hm1 hb1 hs1
          hmhi1 hbsh1 hbst1 rfl le_rfl hlom
          (show (s6 15 m lom idxM accM powM).hi ≤ Mhi by dsimp only [s6, mkS]; omega)
          (show (s6 15 m lom idxM accM powM).w0 ≤ Mhi by dsimp only [s6, mkS]; omega)
          hiM haM hpM
          (show (s6 15 m lom idxM accM powM).retPhase ≤ 99 by dsimp only [s6, mkS]; decide)
          (show (s6 15 m lom idxM accM powM).qMode ≤ 5 by dsimp only [s6, mkS]; decide) htm1 hinv
      have hdec_le : blk * (bIdx + 2 * bW + 4 * bCat + 16) ≤
          N * (bIdx + 2 * bW + 4 * bCat + 16) := Nat.mul_le_mul_right _ hblk_lt.le
      refine ⟨_, ?_, sEnd, true :: List.ofFn yStar, hEnd99, hout_ok,
        ((((h3_4.trans hrunC).trans h5_6).trans hrunSc).trans hrunEmit).trans hrunDec⟩
      have hrem1 : 1 * (bW + m * (bCat + bIn + 6) + 4 * bCat + 16) ≤
          (rem + 1) * (bW + m * (bCat + bIn + 6) + 4 * bCat + 16) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos rem)
      have hm_mul : m * (bCat + bIn + 4) + 2 * m = m * (bCat + bIn + 6) := by ring
      rw [one_mul] at hrem1; dsimp only [bIdx, bW, bCat, m, bIn, n, N] at *; omega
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
        (psComp_test_one (k := k) (spec := spec) (sFn := sFn) hm hb wSpec R x τ₀ τ s3 hn1 hm1 hb1
          hs1 hmhi1 hbsh1 hbst1 htm1 hne blk hblk_le hblk_c hbeq_blk e₀ he₀_lt idxE accE powE hiE
          haE hpE).2 hth_e₀
      obtain ⟨tC1, τ3, lo10, htC1, hlo10, hinv_next, hvram_next, hrunC1⟩ :=
        psComp_compress_one_blk (k := k) (spec := spec) (sFn := sFn) hm hb wSpec R x hcLen τ₀ τ s3
          hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 htm1 hm_pos hne blk hblk_lt eArr hinv hvram e₀ he₀_lt
          hth_e₀ acc10 pow10 ha10 hp10
      have he₀_le_Mhi : e₀ ≤ Mhi := he₀_lt.le.trans hm_le_Mhi
      have hpre := ((((h3_4.trans hrunC).trans h5_6).trans hrunSc).trans hrunHit).trans hrunC1
      have he0_sc : (e₀ + 1) * (bCat + bIn + 4) ≤ m * (bCat + bIn + 6) :=
        Nat.mul_le_mul he₀_lt (by omega)
      by_cases hmore : blk + 1 < N
      · rw [ite_eq_left hmore] at hpre
        let sNext3 := mkS 3 (blk + 1) e₀ lo10 w0 w0 bIdx (e₀ / 2 ^ bIdx) pow10 5 0
        rcases ih (blk + 1) τ3 (Function.update eArr blk e₀) sNext3 (by omega) (by omega)
            rfl hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 rfl he₀_lt.le hlo10
            (show sNext3.hi ≤ Mhi by dsimp only [sNext3, mkS]; omega)
            (show sNext3.w0 ≤ Mhi by dsimp only [sNext3, mkS]; omega) (hbIdx_le_bW.trans hbW_le_B)
            ((Nat.div_le_self _ _).trans he₀_le_Mhi) hp10
            (show sNext3.retPhase ≤ 99 by dsimp only [sNext3, mkS]; decide)
            (show sNext3.qMode ≤ 5 by dsimp only [sNext3, mkS]; decide) htm1 hinv_next hvram_next
          with ⟨tRest, htRest, sEnd, outF, hEnd99, houtF, hrunRest⟩ |
               ⟨tRest, htRest, s20, τF, eArrF, h20, h20n, h20m, h20b, h20s, h20mhi, h20bsh, h20bst,
                 h20blk, h20e, h20lo, h20hi, h20w0, h20idx, h20acc, h20pow, h20ret, h20qm, h20hb,
                 h20bw, h20tm, h20inv, h20vr, hrunRest⟩
        · left
          refine ⟨_, ?_, sEnd, outF, hEnd99, houtF, hpre.trans hrunRest⟩
          rw [Nat.succ_mul] at he0_sc ⊢
          dsimp only [bIdx, bW, bCat, srchBCat_eq, m, bIn, n, N] at *; omega
        · right
          refine ⟨_, ?_, s20, τF, eArrF, h20, h20n, h20m, h20b, h20s, h20mhi, h20bsh, h20bst,
            h20blk, h20e, h20lo, h20hi, h20w0, h20idx, h20acc, h20pow, h20ret, h20qm, h20hb,
            h20bw, h20tm, h20inv, h20vr, hpre.trans hrunRest⟩
          rw [Nat.succ_mul] at he0_sc ⊢
          dsimp only [bIdx, bW, bCat, srchBCat_eq, m, bIn, n, N] at *; omega
      · right
        rw [ite_eq_right hmore] at hpre
        have hblk_eq_N : blk + 1 = N := by omega
        let s20 : PspaceSrchSt :=
          { mkS 20 (blk + 1) e₀ lo10 w0 w0 0 (e₀ / 2 ^ bIdx) pow10 5 0 with
            hasBest := 0, bestW := 0 }
        refine ⟨_, ?_, s20, τ3, Function.update eArr blk e₀, rfl, hn1, hm1, hb1, hs1, hmhi1, hbsh1,
          hbst1, hblk_eq_N, he₀_lt.le, hlo10, hwMin_lt.le, hwMin_lt.le, rfl,
          (Nat.div_le_self _ _).trans he₀_le_Mhi, hp10, show 5 ≤ 99 by decide, show 0 ≤ 5 by decide,
          rfl, rfl, ⟨Nat.zero_le _, Nat.zero_le _, htm1.2.2⟩,
          by change CompInvN (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
              _ _ _ N _ _; rw [← hblk_eq_N]; exact hinv_next,
          fun v hv => hvram_next v (by omega), hpre⟩
        rw [Nat.succ_mul] at he0_sc ⊢
        dsimp only [bIdx, bW, bCat, srchBCat_eq, m, bIn, n, N] at *; omega

end

end Papers.arxiv_2512_09374

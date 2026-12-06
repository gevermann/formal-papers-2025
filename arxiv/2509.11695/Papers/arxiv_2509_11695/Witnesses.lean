module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Herzinger, Linus Heise, Daniel
   Loebenberger, Matthias Söllner, "Time-Based State-Management of Hash-Based Signature CAs for
   VPN-Authentication", arXiv:2509.11695, https://arxiv.org/abs/2509.11695. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11695.MerkleAuth
public import Papers.arxiv_2509_11695.NtpQuorum
public import Papers.arxiv_2509_11695.StateMachine

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (`arXiv:2509.11695`)

This module supplies unconditional, concrete, non-degenerate joint-hypothesis witnesses
instantiating every headline definition and security theorem of `arXiv:2509.11695` on the
paper's Figure 4 XMSS-16 schedule (`h = 16`, POSIX `creationDate = 1751720001` s,
`validityTime = 240` min `= 14400` s, `startIndex = 2`, `maxIndex = 65536`), the 2-minute
(`120` s) certificate creation overlap, triple-modular-redundant 3-server NTP voting, and
XMSS Merkle-tree + WOTS+ TBS signature verification.

## Main results

* `witness_xmss16_fig4_invariant`: the Figure 4 XMSS-16 initial state satisfies
  `CAInvariant 16` with `65534` remaining leaf-certificate slots.
* `witness_relTimer_blocks_premature_clock_jump`: concrete demonstration that jumping `sysTime`
  forward by `14400` s before physical `trueTime` elapses is blocked by `RelTimerElapsed`.
* `witness_scenario1_two_day_forward_tamper`: concrete multi-step Scenario 1 execution
  suffering a 2-day (`172800` s) forward clock tamper, halting, notifying the admin,
  repairing the clock, and resuming at index `3` without double signing.
* `witness_scenario2_crash_and_downtime_update`: concrete multi-step Scenario 2 execution
  combining a mid-sign crash, prolonged 15-slot (`216000` s) downtime (`k > 10`), schedule
  update saving XMSS key space, and permanent rejection of prior certificates.
* `witness_overlap_two_minute_handover`: concrete Figure 4 witness showing seamless two-minute
  (`120` s) certificate handover at index `2` and `3`.
* `witness_tmr_ntp_single_byzantine_server`: concrete 3-server TMR NTP witness where a
  delay-`0` Byzantine server forging `9999999999` is filtered out in favor of `1751720001`.
* `witness_merkle_xmss_auth_and_update_rejection`: concrete 16-leaf (`h = 4`) Merkle + WOTS+
  witness satisfying `XMSSLeafAuth`, `wotsVerify` over `leafCertTBS`, and `PeerAcceptsCert`
  before a schedule update and strictly failing `PeerAcceptsCert` afterwards at every timestamp.
-/

public section

namespace Papers.arxiv_2509_11695

open Cslib Cslib.Crypto

/-- Unconditional intended-domain witness: the Figure 4 XMSS-16 initial state satisfies the
full global safety invariant `CAInvariant 16`, matches `TimeSchedule.fig4Example` (with
`creationDate = 1751720001` s and `validityTime = 14400` s `= 240` min), and holds `65534`
remaining leaf-certificate slots (`fig:schedule`, `main.tex:522`). -/
theorem witness_xmss16_fig4_invariant :
    let s₀ := initCAState xmss16Height fig4CreationDate defaultValiditySeconds
    CAInvariant xmss16Height s₀ ∧
    s₀.activeSchedule = TimeSchedule.fig4Example ∧
    s₀.activeSchedule.remainingCapacity = 65534 := by
  refine ⟨initCAState_invariant (by decide) (by decide), rfl, by decide⟩

/-- Concrete witness that `RelTimerElapsed` prevents a premature `tamperClock` jump to the
expected next slot timestamp from bypassing the physical `14400`-second relative timer
(`main.tex:626-636`). -/
theorem witness_relTimer_blocks_premature_clock_jump :
    let s₀ := initCAState xmss16Height fig4CreationDate defaultValiditySeconds
    let s₁ : CAState :=
      { s₀ with
        nextIndex := 3
        usedIndices := [0, 1] ++ [2]
        issuedCerts := [LeafCert.ofSchedule s₀.activeSchedule 2 [true] fig4CreationDate]
        lastCertIndex := some 2
        relTimer := some
          ⟨fig4CreationDate + defaultValiditySeconds,
           fig4CreationDate + defaultValiditySeconds⟩ }
    let sTampered := { s₁ with sysTime := fig4CreationDate + defaultValiditySeconds }
    caLTS.Tr s₀ (.issueCert [true]) s₁ ∧
    caLTS.Tr s₁ (.tamperClock (fig4CreationDate + defaultValiditySeconds)) sTampered ∧
    ¬ ∃ s₂, caLTS.Tr sTampered (.issueCert [false]) s₂ := by
  intro s₀ s₁ sTampered
  have hsched₀ : s₀.activeSchedule.IndexMatchesTime 2 fig4CreationDate := by
    refine ⟨le_rfl, ?_, by decide⟩
    decide
  have h1 : caLTS.Tr s₀ (.issueCert [true]) s₁ :=
    caStep.issueCert rfl trivial trivial hsched₀
  have htamper : caLTS.Tr s₁ (.tamperClock (fig4CreationDate + defaultValiditySeconds))
      sTampered := caStep.tamperClock
  have hblock := relTimer_blocks_premature_clock_jump (s := s₁)
    (tTrig := fig4CreationDate + defaultValiditySeconds)
    (expected := fig4CreationDate + defaultValiditySeconds)
    rfl (by decide) htamper [false]
  exact ⟨h1, htamper, hblock⟩

/-- Concrete Scenario 1 intended-domain trace (`s:scen_ops`, `main.tex:658-667`):
starting from the Figure 4 XMSS-16 CA, the device issues leaf certificate `2`, advances by
one 4-hour (`14400`-second) slot, suffers a 2-day (`172800`-second) forward clock tamper, blocks
issuance, halts with admin alert, recovers via `adminFixTime`, and issues leaf certificate `3`,
preserving `usedIndices.Nodup`. -/
theorem witness_scenario1_two_day_forward_tamper :
    ∃ sFinal,
      caLTS.CanReach (initCAState xmss16Height fig4CreationDate defaultValiditySeconds) sFinal ∧
      sFinal.nextIndex = 4 ∧
      sFinal.issuedCerts.length = 2 ∧
      sFinal.usedIndices.Nodup ∧
      sFinal.halted = false := by
  let s₀ := initCAState xmss16Height fig4CreationDate defaultValiditySeconds
  have hsched₀ : s₀.activeSchedule.IndexMatchesTime 2 fig4CreationDate := by
    refine ⟨le_rfl, ?_, by decide⟩
    decide
  let s₁ : CAState :=
    { s₀ with
      nextIndex := 3
      usedIndices := [0, 1] ++ [2]
      issuedCerts := [LeafCert.ofSchedule s₀.activeSchedule 2 [true, false] fig4CreationDate]
      lastCertIndex := some 2
      relTimer := some
        ⟨fig4CreationDate + defaultValiditySeconds,
         fig4CreationDate + defaultValiditySeconds⟩ }
  have h1 : caLTS.Tr s₀ (.issueCert [true, false]) s₁ :=
    caStep.issueCert rfl trivial trivial hsched₀
  let s₂ : CAState :=
    { s₁ with
      trueTime := s₁.trueTime + defaultValiditySeconds
      sysTime := s₁.sysTime + defaultValiditySeconds }
  have h2 : caLTS.Tr s₁ (.timeAdvance defaultValiditySeconds) s₂ := caStep.timeAdvance
  have hsched₂ : s₂.activeSchedule.IndexMatchesTime s₂.nextIndex
      (fig4CreationDate + defaultValiditySeconds) := by
    refine ⟨by decide, ?_, by decide⟩
    decide
  obtain ⟨sT, sH, sR, sF, htrT, _, htrH, _, _, _, _, htrR, hhaltedR, _, _, htrF, hnextF⟩ :=
    scenario1_tamper_detected_halt_and_recover (s := s₂)
      (tTrig := fig4CreationDate + defaultValiditySeconds)
      (expected := fig4CreationDate + defaultValiditySeconds)
      (tBad := fig4CreationDate + defaultValiditySeconds + 2 * 86400)
      rfl rfl le_rfl hsched₂ (by decide) [false, true]
  have hmtr : caLTS.MTr s₀
      [.issueCert [true, false], .timeAdvance defaultValiditySeconds,
        .tamperClock (fig4CreationDate + defaultValiditySeconds + 2 * 86400),
        .detectAnomalyAndHalt, .adminFixTime (fig4CreationDate + defaultValiditySeconds),
        .issueCert [false, true]] sF :=
    LTS.MTr.stepL h1 (LTS.MTr.stepL h2 (LTS.MTr.stepL htrT
      (LTS.MTr.stepL htrH (LTS.MTr.stepL htrR (LTS.MTr.stepL htrF .refl)))))
  have hreach : caLTS.CanReach s₀ sF := ⟨_, hmtr⟩
  have hsafe := no_double_signing_of_reachable (h := xmss16Height) (t₀ := fig4CreationDate)
    (Δ := defaultValiditySeconds) (by decide) (by decide) hreach
  have hlen : sF.issuedCerts.length = 2 := by
    cases htrT
    cases htrH
    cases htrR
    cases htrF
    rfl
  have hhaltedF : sF.halted = false := by
    cases htrF
    exact hhaltedR
  exact ⟨sF, hreach, hnextF, hlen, hsafe.1, hhaltedF⟩

/-- Concrete Scenario 2 intended-domain trace (`main.tex:668-700`):
starting from the Figure 4 XMSS-16 CA, the device issues leaf certificate `2`, suffers a
mid-sign crash wasting index `3` during a 15-slot (`216000`-second) downtime, synchronizes its
clock via NTP (`k = 13 > 10` slots behind schedule), halts with admin alert, performs a
schedule update using index `4` (saving `12` XMSS keys compared to dummy catch-up), issues
leaf certificate `5` under the updated schedule, and permanently invalidates leaf `2` under
the new schedule. -/
theorem witness_scenario2_crash_and_downtime_update :
    ∃ sFinal,
      caLTS.CanReach (initCAState xmss16Height fig4CreationDate defaultValiditySeconds) sFinal ∧
      sFinal.nextIndex = 6 ∧
      sFinal.usedIndices.Nodup ∧
      ∀ c ∈ sFinal.issuedCerts, c.xmssIndex = 2 →
        ∀ t, ¬ sFinal.activeSchedule.InSlot c.xmssIndex t := by
  let s₀ := initCAState xmss16Height fig4CreationDate defaultValiditySeconds
  have hsched₀ : s₀.activeSchedule.IndexMatchesTime 2 fig4CreationDate := by
    refine ⟨le_rfl, ?_, by decide⟩
    decide
  let s₁ : CAState :=
    { s₀ with
      nextIndex := 3
      usedIndices := [0, 1] ++ [2]
      issuedCerts := [LeafCert.ofSchedule s₀.activeSchedule 2 [true] fig4CreationDate]
      lastCertIndex := some 2
      relTimer := some
        ⟨fig4CreationDate + defaultValiditySeconds,
         fig4CreationDate + defaultValiditySeconds⟩ }
  have h1 : caLTS.Tr s₀ (.issueCert [true]) s₁ := caStep.issueCert rfl trivial trivial hsched₀
  let sCrash : CAState :=
    { s₁ with
      nextIndex := 4
      usedIndices := s₁.usedIndices ++ [3]
      trueTime := s₁.trueTime + 15 * defaultValiditySeconds
      sysTime := fig4CreationDate
      relTimer := none }
  have h2 : caLTS.Tr s₁ (.crashMidSign (15 * defaultValiditySeconds) fig4CreationDate) sCrash :=
    caStep.crashMidSign rfl (by decide)
  let tSync := fig4CreationDate + 15 * defaultValiditySeconds
  let sSync : CAState := { sCrash with sysTime := tSync }
  have h3 : caLTS.Tr sCrash (.ntpSync tSync) sSync := caStep.ntpSync
  have hbehind : sSync.nextIndex < sSync.activeSchedule.scheduledIndex sSync.sysTime := by
    decide
  have hbound : sSync.activeSchedule.scheduledIndex sSync.sysTime <
      sSync.activeSchedule.maxIndex := by
    decide
  obtain ⟨_, sH, _, _, sUpd, sF, htrH, _, _, _, htrUpd, htrF, hnextUpd, _⟩ :=
    scenario2_downtime_behind_schedule_recovery (s := sSync) (Δ' := defaultValiditySeconds)
      rfl trivial (by decide) hbehind hbound (by decide) [false]
  have hmtr : caLTS.MTr s₀
      [.issueCert [true], .crashMidSign (15 * defaultValiditySeconds) fig4CreationDate,
        .ntpSync tSync, .detectAnomalyAndHalt,
        .adminUpdateSchedule defaultValiditySeconds, .issueCert [false]] sF :=
    LTS.MTr.stepL h1 (LTS.MTr.stepL h2 (LTS.MTr.stepL h3
      (LTS.MTr.stepL htrH (LTS.MTr.stepL htrUpd (LTS.MTr.stepL htrF .refl)))))
  have hreach : caLTS.CanReach s₀ sF := ⟨_, hmtr⟩
  have hsafe := no_double_signing_of_reachable (h := xmss16Height) (t₀ := fig4CreationDate)
    (Δ := defaultValiditySeconds) (by decide) (by decide) hreach
  have hnextF : sF.nextIndex = 6 := by
    cases htrF
    change sUpd.nextIndex + 1 = 6
    rw [hnextUpd]
  have hrej : ∀ c ∈ sF.issuedCerts, c.xmssIndex = 2 →
      ∀ t, ¬ sF.activeSchedule.InSlot c.xmssIndex t := by
    intro c _ hc2 t
    cases htrH
    cases htrUpd
    cases htrF
    have hlt : c.xmssIndex < 4 := by omega
    exact sSync.activeSchedule.update_invalidates_prior_cert hlt t
  exact ⟨sF, hreach, hnextF, hsafe.1, hrej⟩

/-- Concrete Figure 4 two-minute (`120` s) certificate overlap witness (`main.tex:453-459`):
at `t = fig4CreationDate + defaultCreationIntervalSeconds` (`1751734281` s), both leaf `2` and
leaf `3` are simultaneously valid under `TimeSchedule.fig4Example.InSlotWithOverlap
defaultOverlapMarginSeconds`, and at most two certificates can ever overlap. -/
theorem witness_overlap_two_minute_handover :
    let sched := TimeSchedule.fig4Example
    let tOverlap := fig4CreationDate + defaultCreationIntervalSeconds
    sched.InSlotWithOverlap defaultOverlapMarginSeconds 2 tOverlap ∧
    sched.InSlotWithOverlap defaultOverlapMarginSeconds 3 tOverlap ∧
    ∀ i₁ i₂ t,
      sched.InSlotWithOverlap defaultOverlapMarginSeconds i₁ t →
      sched.InSlotWithOverlap defaultOverlapMarginSeconds i₂ t →
      i₁ ≤ i₂ + 1 ∧ i₂ ≤ i₁ + 1 := by
  refine ⟨?_, ?_, fun i₁ i₂ t h₁ h₂ ↦ ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · exact TimeSchedule.fig4Example.inSlotWithOverlap_at_most_two (by decide) h₁ h₂

/-- Concrete 3-server TMR NTP intended-domain witness (`main.tex:606-608`):
server `0` is Byzantine with `delay = 0` and forged timestamp `9999999999`, while honest servers
`1` and `2` report `1751720001` with delays `12` and `25`. `tmrSelectNtp` filters out the
delay-`0` forged reply and outputs `some 1751720001`. -/
theorem witness_tmr_ntp_single_byzantine_server :
    let resp : Fin 3 → NtpSample :=
      fun i ↦ match i with
        | ⟨0, _⟩ => ⟨9999999999, 0⟩
        | ⟨1, _⟩ => ⟨1751720001, 12⟩
        | ⟨2, _⟩ => ⟨1751720001, 25⟩
    tmrSelectNtp resp = some 1751720001 := by
  intro resp
  have hF : ({(0 : Fin 3)} : Finset (Fin 3)).card ≤ 1 := by decide
  refine tmr_three_server_single_fault_tolerant (tStar := 1751720001) hF ?_
  intro v hv
  fin_cases v
  · exact absurd (by simp) hv
  · rfl
  · rfl

/-- Fixed-length 4-bit compression function used to construct a concrete 4-level (`16`-leaf)
Merkle tree and WOTS+ chain witness for `XMSSLeafAuth`, `wotsVerify`, and `PeerAcceptsCert`. -/
@[expose]
def witnessFixedHash (_k x : List Bool) : List Bool :=
  (x.take 4) ++ List.replicate (4 - x.length) false

/-- Step-indexed WOTS+ chain compression function derived from `witnessFixedHash`. -/
@[expose]
def witnessStepHash (_chain _step : ℕ) (x : List Bool) : List Bool :=
  witnessFixedHash [] x

/-- Concrete WOTS+ parameters (`w = 2`, `d = 1`, `n0 = 4` digest bits, `n1 = 3` checksum bits,
`1 * 4 < 2 ^ 3`) for the 4-bit witness tree. -/
@[expose]
def witnessWotsParams : WotsParams :=
  { d := 1
    n0 := 4
    n1 := 3
    hd := by decide
    hchk := by decide }

private lemma witnessFixedHash_length (k x : List Bool) :
    (witnessFixedHash k x).length = 4 := by
  simp only [witnessFixedHash, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Concrete depth-4 (`16`-leaf) XMSS Merkle + WOTS+ witness demonstrating both:
1. honest acceptance (`XMSSLeafAuth`, `wotsVerify` over `leafCertTBS cert2`, and
   `PeerAcceptsCert`) for leaf certificate `2` under an initial schedule (`creationDate =
   1751720001` s, `validityTime = 14400` s `= 240` min, `startIndex = 2`, `maxIndex = 16`); and
2. universal rejection (`¬ PeerAcceptsCert`) of that same leaf-`2` certificate at every
   timestamp after a schedule update signed with index `3` (`main.tex:574-582`). -/
theorem witness_merkle_xmss_auth_and_update_rejection :
    let sk2 : List (List Bool) := List.replicate 7 [true, false, true, false]
    let otsPk2 := wotsPkOfSk witnessWotsParams witnessStepHash sk2
    let leaves : List (List Bool) :=
      (List.range 16).map fun i ↦
        if i == 2 then wotsEncodePk otsPk2
        else [i % 2 == 1, (i / 2) % 2 == 1, (i / 4) % 2 == 1, (i / 8) % 2 == 1]
    let caRoot := merkleRoot witnessFixedHash [] leaves
    let sched := TimeSchedule.ofMinutes fig4CreationDate defaultValidityMinutes 2 16
    let cert2 := LeafCert.ofSchedule sched 2 [true, false, true, false] fig4CreationDate
    let otsSig2 := wotsSign witnessWotsParams witnessFixedHash [] witnessStepHash sk2
      (leafCertTBS cert2)
    let path2 := merklePath witnessFixedHash [] leaves 2
    PeerAcceptsCert witnessFixedHash [] witnessStepHash witnessWotsParams 4 caRoot sched cert2
      otsPk2 otsSig2 path2 fig4CreationDate ∧
    ∀ t', ¬ PeerAcceptsCert witnessFixedHash [] witnessStepHash witnessWotsParams 4 caRoot
      (sched.update 3 (fig4CreationDate + defaultValiditySeconds) defaultValiditySeconds)
      cert2 otsPk2 otsSig2 path2 t' := by
  intro sk2 otsPk2 leaves caRoot sched cert2 otsSig2 path2
  have hlen : leaves.length = 16 := by simp [leaves]
  have hclog : Nat.clog 2 leaves.length = 4 := by
    rw [hlen]
    decide
  have hleaf : leaves.getD 2 [] = wotsEncodePk otsPk2 := by
    simp [leaves]
  have hinslot : sched.InSlot 2 fig4CreationDate := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have hacc : PeerAcceptsCert witnessFixedHash [] witnessStepHash witnessWotsParams 4 caRoot
      sched cert2 otsPk2 otsSig2 path2 fig4CreationDate :=
    peerAcceptsCert_honest_complete (witnessFixedHash_length []) hclog (by decide) hleaf hinslot
  refine ⟨hacc, ?_⟩
  intro t'
  exact peerAcceptsCert_rejects_prior_after_update sched (by decide) otsPk2 otsSig2 path2 t'

end Papers.arxiv_2509_11695

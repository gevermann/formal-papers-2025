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

public import Papers.arxiv_2509_11695.Schedule
public import Cslib.Foundations.Semantics.LTS.Basic
import Mathlib.Data.List.Nodup

/-!
# Labeled Transition System and Security Analysis of Time-Based XMSS CAs (`arXiv:2509.11695`)

This module formalizes the stateful protocol execution and scenario-based theoretical security
analysis of Sections 3.2, 3.3, and 4 (`main.tex:481-746`) as a `Cslib.LTS` labeled transition
system (`Cslib.Foundations.Semantics.LTS.Basic`).

## Main definitions

* `Papers.arxiv_2509_11695.CAState`: persistent XMSS state (`nextIndex`, `usedIndices`,
  `issuedCerts`, `lastCertIndex`, `activeSchedule`) together with volatile runtime state
  (`trueTime`, `sysTime`, `relTimer`, `halted`, `adminNotified`).
* `Papers.arxiv_2509_11695.initCAState`: initial post-setup state where index `0` signed the
  CA certificate, index `1` signed the initial schedule, and `nextIndex = 2`
  (`main.tex:537-540`).
* `Papers.arxiv_2509_11695.CAAction`, `caStep`, `caLTS`: transition labels and labeled
  transition system capturing time passage, scheduled certificate issuance, anomaly detection
  and halting, adversarial clock tampering, NTP sync, clean reboots, mid-sign crashes,
  administrator clock repair, dummy-signature catch-up, and schedule updates.
* `Papers.arxiv_2509_11695.CAInvariant`: global safety invariant including double-signing
  freedom (`usedIndices.Nodup`), strict index monotonicity, capacity bounds, and distinctness
  of issued certificate XMSS indices.
* `Papers.arxiv_2509_11695.caLTSWithRollback`: extended transition system with VM snapshot
  rollback (`main.tex:740-744`) for proving necessity of monotonic persisted state.

## Main results

* `caLTS_mtrInv_invariant`, `no_double_signing_of_reachable`, `nextIndex_mono_of_mtr`:
  inductive proof via `Cslib.LTS.mtrInv_of_trInv` that no reachable execution ever reuses an
  XMSS one-time leaf key (`main.tex:488-493, 500-501`).
* `single_cert_per_slot_rate_limit`: prevents repeated certificate creation in the same time
  slot (`main.tex:494-499, 549-555`).
* `scenario1_tamper_blocks_issuance`, `scenario1_tamper_detected_halt_and_recover`,
  `scenario1_schedule_mismatch_blocks_without_relTimer`: Scenario 1 analysis of clock
  manipulation during normal operations (`s:scen_ops`, `main.tex:658-667`).
* `scenario2_reboot_and_crash_index_gap`, `scenario2_quick_reboot_resumes`,
  `scenario2_downtime_behind_schedule_recovery`, `scenario2_faulty_backward_jump_dos_only`,
  `scenario2_faulty_forward_jump_and_update_invalidates_premature`: Scenario 2 analysis of
  downtime, reboots, mid-sign crashes, dummy vs. schedule-update recovery, and gradual/faulty
  time jumps (`main.tex:668-718`).
* `vm_snapshot_rollback_enables_double_signing`: concrete multi-step attack trace showing VM
  snapshot rollback breaks `usedIndices.Nodup` (`main.tex:740-744`).
-/

public section

namespace Papers.arxiv_2509_11695

open Cslib

/-- Armed relative-timer state (`main.tex:624-641`): pairs the physical wall-clock trigger
timestamp (`triggerTrueTime`, ensuring `validityTime` units of physical time elapse independently
of `sysTime`) with the expected absolute system timestamp (`expectedSysTime`, checked against
`sysTime` once the relative timer fires). -/
@[ext]
structure RelTimer where
  /-- Physical wall-clock timestamp at which the relative timer interval has elapsed. -/
  triggerTrueTime : ℕ
  /-- Expected absolute system timestamp calculated when the timer was armed. -/
  expectedSysTime : ℕ
  deriving DecidableEq, Repr

/-- Full state of a VPN device running the time-based XMSS CA protocol
(`main.tex:481-718`). -/
@[ext]
structure CAState where
  /-- Next unused XMSS OTS leaf index persisted in the XMSS implementation. -/
  nextIndex : ℕ
  /-- Audit log of every XMSS leaf index ever consumed by a signing operation. -/
  usedIndices : List ℕ
  /-- Audit log of all leaf certificates issued by the CA. -/
  issuedCerts : List LeafCert
  /-- XMSS index of the most recent leaf certificate persisted on disk (`main.tex:681-688`). -/
  lastCertIndex : Option ℕ
  /-- Currently active signed time-schedule distributed to VPN peers (`main.tex:508-544`). -/
  activeSchedule : TimeSchedule
  /-- Physical wall-clock timestamp (monotonically non-decreasing). -/
  trueTime : ℕ
  /-- Device system clock timestamp (potentially subject to drift or tampering). -/
  sysTime : ℕ
  /-- Armed relative timer recording both physical trigger time and expected system timestamp, or
  `none` when disarmed/lost on reboot (`main.tex:624-641, 673-674`). -/
  relTimer : Option RelTimer
  /-- Whether certificate issuance is halted pending administrator intervention. -/
  halted : Bool
  /-- Whether an anomaly alert has been raised to the administrator. -/
  adminNotified : Bool
  deriving DecidableEq, Repr

/-- Contiguous list `[start, start + 1, ..., start + k - 1]` of XMSS indices consumed by `k`
dummy signatures during catch-up (`main.tex:584-586, 697-700`). -/
@[expose]
def dummyRange (start k : ℕ) : List ℕ :=
  (List.range k).map (start + ·)

private lemma mem_dummyRange_iff {start k x : ℕ} :
    x ∈ dummyRange start k ↔ start ≤ x ∧ x < start + k := by
  simp only [dummyRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨x - start, by omega, by omega⟩

private lemma nodup_dummyRange (start k : ℕ) : (dummyRange start k).Nodup := by
  unfold dummyRange
  exact List.Nodup.map (fun _ _ h ↦ Nat.add_left_cancel h) List.nodup_range

/-- Initial CA state after setup (`main.tex:537-540`): leaf `0` signed the CA certificate,
leaf `1` signed the initial schedule, and leaf `2` is ready for the first leaf certificate. -/
@[expose]
def initCAState (h t₀ Δ : ℕ) : CAState :=
  { nextIndex := 2
    usedIndices := [0, 1]
    issuedCerts := []
    lastCertIndex := none
    activeSchedule :=
      { creationDate := t₀
        validityTime := Δ
        startIndex := 2
        maxIndex := xmssTotalLeaves h }
    trueTime := t₀
    sysTime := t₀
    relTimer := none
    halted := false
    adminNotified := false }

/-- Transition labels of the time-based XMSS CA protocol (`main.tex:481-718`). -/
inductive CAAction where
  /-- Normal passage of `dt` time units on both physical and system clocks. -/
  | timeAdvance (dt : ℕ)
  /-- Scheduled leaf-certificate issuance with classical subject public key `pk`. -/
  | issueCert (pk : List Bool)
  /-- Anomaly detection: mismatch in relative timer or time-schedule halts issuance and alerts
  the administrator (`main.tex:551-555, 637-639, 662-665`). -/
  | detectAnomalyAndHalt
  /-- Adversarial manipulation setting the system clock to `newSysTime`
  (`main.tex:484-505, 658-666`). -/
  | tamperClock (newSysTime : ℕ)
  /-- NTP synchronization updating the system clock to `newSysTime` (`main.tex:593-623`). -/
  | ntpSync (newSysTime : ℕ)
  /-- Clean system reboot with physical downtime `downtime` and post-boot clock `bootSysTime`,
  erasing volatile relative-timer state while preserving persistent XMSS state
  (`main.tex:668-689`). -/
  | reboot (downtime : ℕ) (bootSysTime : ℕ)
  /-- Spontaneous crash occurring after incrementing the XMSS index and before completing the
  certificate signature, wasting one leaf index (`main.tex:684-688`). -/
  | crashMidSign (downtime : ℕ) (bootSysTime : ℕ)
  /-- Administrator clock correction from a halted state (`main.tex:557, 665-666`). -/
  | adminFixTime (correctedSysTime : ℕ)
  /-- Administrator dummy-signature catch-up advancing a stale XMSS index by `k` slots
  (`main.tex:584-586, 696-700`). -/
  | adminDummyCatchUp (k : ℕ)
  /-- Administrator schedule update signing a new schedule with validity duration `newValidity`
  using `nextIndex` (`main.tex:574-591, 698-700`). -/
  | adminUpdateSchedule (newValidity : ℕ)
  deriving DecidableEq, Repr

/-- Relative-timer physical elapsed-interval guard (`main.tex:626-636`): either the relative
timer is disarmed (`none`, e.g., at startup or after reboot) or at least `validityTime` units
of physical `trueTime` have elapsed independently of `sysTime` (`rt.triggerTrueTime ≤ s.trueTime`).
-/
@[expose]
def CAState.RelTimerElapsed (s : CAState) : Prop :=
  match s.relTimer with
  | none => True
  | some rt => rt.triggerTrueTime ≤ s.trueTime

/-- Relative-timer consistency guard for certificate issuance (`main.tex:633-640`): either the
relative timer is disarmed (`none`, e.g. at startup or after reboot) or its expected absolute
timestamp matches `s.sysTime`. -/
@[expose]
def CAState.RelTimerConsistent (s : CAState) : Prop :=
  match s.relTimer with
  | none => True
  | some rt => s.sysTime = rt.expectedSysTime

/-- Anomaly condition triggering halt and administrator notification (`main.tex:551-555,
637-639, 660-665`): once the relative timer has triggered (or is absent), either the armed
relative timer disagrees with `sysTime` or `nextIndex` does not match `activeSchedule` at
`sysTime`. -/
@[expose]
def CAState.HasTimeAnomaly (s : CAState) : Prop :=
  s.RelTimerElapsed ∧
  (¬ s.RelTimerConsistent ∨ ¬ s.activeSchedule.IndexMatchesTime s.nextIndex s.sysTime)

/-- Single-step transition relation of the time-based XMSS CA protocol. -/
inductive caStep : CAState → CAAction → CAState → Prop
  | timeAdvance {s : CAState} {dt : ℕ} :
      caStep s (.timeAdvance dt)
        { s with trueTime := s.trueTime + dt, sysTime := s.sysTime + dt }
  | issueCert {s : CAState} {pk : List Bool}
      (hnotHalted : s.halted = false)
      (htrig : s.RelTimerElapsed)
      (hrel : s.RelTimerConsistent)
      (hsched : s.activeSchedule.IndexMatchesTime s.nextIndex s.sysTime) :
      caStep s (.issueCert pk)
        { s with
          nextIndex := s.nextIndex + 1
          usedIndices := s.usedIndices ++ [s.nextIndex]
          issuedCerts := s.issuedCerts ++
            [LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime]
          lastCertIndex := some s.nextIndex
          relTimer := some
            ⟨s.trueTime + s.activeSchedule.validityTime,
             s.sysTime + s.activeSchedule.validityTime⟩ }
  | detectAnomalyAndHalt {s : CAState}
      (hnotHalted : s.halted = false)
      (hanom : s.HasTimeAnomaly) :
      caStep s .detectAnomalyAndHalt
        { s with halted := true, adminNotified := true }
  | tamperClock {s : CAState} {newSysTime : ℕ} :
      caStep s (.tamperClock newSysTime)
        { s with sysTime := newSysTime }
  | ntpSync {s : CAState} {newSysTime : ℕ} :
      caStep s (.ntpSync newSysTime)
        { s with sysTime := newSysTime }
  | reboot {s : CAState} {downtime bootSysTime : ℕ} :
      caStep s (.reboot downtime bootSysTime)
        { s with
          trueTime := s.trueTime + downtime
          sysTime := bootSysTime
          relTimer := none }
  | crashMidSign {s : CAState} {downtime bootSysTime : ℕ}
      (hnotHalted : s.halted = false)
      (hbound : s.nextIndex < s.activeSchedule.maxIndex) :
      caStep s (.crashMidSign downtime bootSysTime)
        { s with
          nextIndex := s.nextIndex + 1
          usedIndices := s.usedIndices ++ [s.nextIndex]
          trueTime := s.trueTime + downtime
          sysTime := bootSysTime
          relTimer := none }
  | adminFixTime {s : CAState} {correctedSysTime : ℕ}
      (hhalted : s.halted = true)
      (hsched : s.activeSchedule.IndexMatchesTime s.nextIndex correctedSysTime) :
      caStep s (.adminFixTime correctedSysTime)
        { s with
          sysTime := correctedSysTime
          relTimer := none
          halted := false
          adminNotified := false }
  | adminDummyCatchUp {s : CAState} {k : ℕ}
      (hhalted : s.halted = true)
      (hk : 0 < k)
      (hdate : s.activeSchedule.creationDate ≤ s.sysTime)
      (halign : s.nextIndex + k = s.activeSchedule.scheduledIndex s.sysTime)
      (hbound : s.nextIndex + k < s.activeSchedule.maxIndex) :
      caStep s (.adminDummyCatchUp k)
        { s with
          nextIndex := s.nextIndex + k
          usedIndices := s.usedIndices ++ dummyRange s.nextIndex k
          relTimer := none
          halted := false
          adminNotified := false }
  | adminUpdateSchedule {s : CAState} {newValidity : ℕ}
      (hhalted : s.halted = true)
      (hΔ : 0 < newValidity)
      (hbound : s.nextIndex < s.activeSchedule.maxIndex) :
      caStep s (.adminUpdateSchedule newValidity)
        { s with
          nextIndex := s.nextIndex + 1
          usedIndices := s.usedIndices ++ [s.nextIndex]
          activeSchedule := s.activeSchedule.update s.nextIndex s.sysTime newValidity
          relTimer := none
          halted := false
          adminNotified := false }

/-- The labeled transition system (`Cslib.LTS`) of the time-based XMSS CA protocol. -/
@[expose]
def caLTS : LTS CAState CAAction :=
  { Tr := caStep }

/-- Global safety invariant for an XMSS CA of tree height `h`:
1. No XMSS leaf index is ever signed with twice (`usedIndices.Nodup`).
2. Every used XMSS leaf index is strictly below `nextIndex`.
3. `nextIndex ≤ activeSchedule.maxIndex = 2 ^ h`.
4. `activeSchedule` has positive validity duration and `startIndex ≤ nextIndex`.
5. Every issued leaf certificate records an index in `usedIndices`, and all issued leaf
   certificates carry pairwise distinct XMSS indices.
6. Any persisted `lastCertIndex` lies strictly below `nextIndex`. -/
@[expose]
def CAInvariant (h : ℕ) (s : CAState) : Prop :=
  s.usedIndices.Nodup ∧
  (∀ i ∈ s.usedIndices, i < s.nextIndex) ∧
  s.nextIndex ≤ s.activeSchedule.maxIndex ∧
  s.activeSchedule.maxIndex = xmssTotalLeaves h ∧
  0 < s.activeSchedule.validityTime ∧
  s.activeSchedule.startIndex ≤ s.nextIndex ∧
  (∀ c ∈ s.issuedCerts, c.xmssIndex ∈ s.usedIndices) ∧
  s.issuedCerts.Pairwise (fun c₁ c₂ ↦ c₁.xmssIndex ≠ c₂.xmssIndex) ∧
  (∀ i, s.lastCertIndex = some i → i < s.nextIndex)

/-- The initial CA state satisfies `CAInvariant h` whenever `1 ≤ h` (so `2 ≤ 2 ^ h`) and
`0 < Δ`. -/
theorem initCAState_invariant {h t₀ Δ : ℕ} (hh : 1 ≤ h) (hΔ : 0 < Δ) :
    CAInvariant h (initCAState h t₀ Δ) := by
  have htwo : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
  refine ⟨by simp [initCAState], ?_, htwo, rfl, hΔ, le_rfl, ?_, List.Pairwise.nil, ?_⟩
  · intro i hi
    simp only [initCAState, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    rcases hi with rfl | rfl <;> decide
  · intro c hc
    cases hc
  · intro i hi
    cases hi

private lemma nodup_append_singleton_of_lt {l : List ℕ} {n : ℕ}
    (hnodup : l.Nodup) (hlt : ∀ i ∈ l, i < n) :
    (l ++ [n]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hnodup, List.nodup_singleton n, ?_⟩
  intro a ha b hb heq
  simp only [List.mem_singleton] at hb
  subst hb
  have := hlt a ha
  omega

private lemma pairwise_append_singleton_ne {cs : List LeafCert} {c : LeafCert}
    (hpw : cs.Pairwise (fun c₁ c₂ ↦ c₁.xmssIndex ≠ c₂.xmssIndex))
    (hne : ∀ c' ∈ cs, c'.xmssIndex ≠ c.xmssIndex) :
    (cs ++ [c]).Pairwise (fun c₁ c₂ ↦ c₁.xmssIndex ≠ c₂.xmssIndex) := by
  rw [List.pairwise_append]
  refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
  intro c₁ hc₁ c₂ hc₂
  simp only [List.mem_singleton] at hc₂
  subst hc₂
  exact hne c₁ hc₁

/-- Single-step preservation of `CAInvariant h` across all protocol transitions. -/
theorem caLTS_trInv_invariant (h : ℕ) : caLTS.TrInv (CAInvariant h) := by
  intro s₁ μ s₂ htr hinv
  rcases hinv with
    ⟨hnodup, hlt, hmax, hpow, hΔ, hstart, hcerts_mem, hcerts_pw, hlast⟩
  cases htr with
  | timeAdvance =>
    exact ⟨hnodup, hlt, hmax, hpow, hΔ, hstart, hcerts_mem, hcerts_pw, hlast⟩
  | issueCert hnotHalted htrig hrel hsched =>
    refine ⟨nodup_append_singleton_of_lt hnodup hlt, ?_, hsched.2.2, hpow, hΔ,
      Nat.le_succ_of_le hstart, ?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact Nat.lt_succ_of_lt (hlt i hi)
      · simp only [List.mem_singleton] at hi
        subst hi
        exact Nat.lt_succ_self _
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact List.mem_append_left _ (hcerts_mem c hc)
      · simp only [List.mem_singleton] at hc
        subst hc
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · apply pairwise_append_singleton_ne hcerts_pw
      intro c' hc' heq
      have hc'_lt : c'.xmssIndex < s₁.nextIndex := hlt c'.xmssIndex (hcerts_mem c' hc')
      simp only [LeafCert.ofSchedule_xmssIndex] at heq
      omega
    · intro i hi
      cases hi
      exact Nat.lt_succ_self _
  | detectAnomalyAndHalt =>
    exact ⟨hnodup, hlt, hmax, hpow, hΔ, hstart, hcerts_mem, hcerts_pw, hlast⟩
  | tamperClock =>
    exact ⟨hnodup, hlt, hmax, hpow, hΔ, hstart, hcerts_mem, hcerts_pw, hlast⟩
  | ntpSync =>
    exact ⟨hnodup, hlt, hmax, hpow, hΔ, hstart, hcerts_mem, hcerts_pw, hlast⟩
  | reboot =>
    exact ⟨hnodup, hlt, hmax, hpow, hΔ, hstart, hcerts_mem, hcerts_pw, hlast⟩
  | crashMidSign hnotHalted hbound =>
    refine ⟨nodup_append_singleton_of_lt hnodup hlt, ?_, hbound, hpow, hΔ,
      Nat.le_succ_of_le hstart, ?_, hcerts_pw, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact Nat.lt_succ_of_lt (hlt i hi)
      · simp only [List.mem_singleton] at hi
        subst hi
        exact Nat.lt_succ_self _
    · intro c hc
      exact List.mem_append_left _ (hcerts_mem c hc)
    · intro i hi
      exact Nat.lt_succ_of_lt (hlast i hi)
  | adminFixTime =>
    exact ⟨hnodup, hlt, hmax, hpow, hΔ, hstart, hcerts_mem, hcerts_pw, hlast⟩
  | @adminDummyCatchUp k _ hk _ _ hbound =>
    refine ⟨?_, ?_, Nat.le_of_lt hbound, hpow, hΔ, le_trans hstart (Nat.le_add_right _ _),
      ?_, hcerts_pw, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, nodup_dummyRange s₁.nextIndex k, ?_⟩
      intro a ha b hb heq
      subst heq
      have ha_lt := hlt a ha
      have hb_ge := (mem_dummyRange_iff.mp hb).1
      omega
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact lt_of_lt_of_le (hlt i hi) (Nat.le_add_right _ _)
      · exact (mem_dummyRange_iff.mp hi).2
    · intro c hc
      exact List.mem_append_left _ (hcerts_mem c hc)
    · intro i hi
      exact lt_of_lt_of_le (hlast i hi) (Nat.le_add_right _ _)
  | @adminUpdateSchedule newValidity _ hΔ' hbound =>
    refine ⟨nodup_append_singleton_of_lt hnodup hlt, ?_, hbound, hpow, hΔ', le_rfl,
      ?_, hcerts_pw, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact Nat.lt_succ_of_lt (hlt i hi)
      · simp only [List.mem_singleton] at hi
        subst hi
        exact Nat.lt_succ_self _
    · intro c hc
      exact List.mem_append_left _ (hcerts_mem c hc)
    · intro i hi
      exact Nat.lt_succ_of_lt (hlast i hi)

/-- **Multi-Step Inductive Invariance Theorem** (via `Cslib.LTS.mtrInv_of_trInv`):
`CAInvariant h` holds across arbitrary multi-step executions of `caLTS`. -/
theorem caLTS_mtrInv_invariant (h : ℕ) : caLTS.MTrInv (CAInvariant h) :=
  LTS.mtrInv_of_trInv (caLTS_trInv_invariant h)

/-- **Double-Signing Freedom Theorem** (`main.tex:488-493, 500-501`):
every state reachable from `initCAState h t₀ Δ` (`1 ≤ h`, `0 < Δ`) under arbitrary sequences
of certificate issuances, clock tampering, NTP syncs, reboots, mid-sign crashes, dummy
catch-ups, and schedule updates never reuses any XMSS leaf index (`s.usedIndices.Nodup`) and
assigns pairwise distinct XMSS indices to all issued leaf certificates. -/
theorem no_double_signing_of_reachable {h t₀ Δ : ℕ} (hh : 1 ≤ h) (hΔ : 0 < Δ)
    {s : CAState} (hreach : caLTS.CanReach (initCAState h t₀ Δ) s) :
    s.usedIndices.Nodup ∧
    s.issuedCerts.Pairwise (fun c₁ c₂ ↦ c₁.xmssIndex ≠ c₂.xmssIndex) ∧
    s.nextIndex ≤ xmssTotalLeaves h := by
  rcases hreach with ⟨tr, hmtr⟩
  have hinv := caLTS_mtrInv_invariant h (initCAState h t₀ Δ) tr s hmtr
    (initCAState_invariant hh hΔ)
  exact ⟨hinv.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.1 ▸ hinv.2.2.1⟩

/-- Monotonicity of `nextIndex` and `trueTime` across any single transition of `caLTS`. -/
theorem nextIndex_and_trueTime_mono_of_tr {s₁ s₂ : CAState} {μ : CAAction}
    (htr : caLTS.Tr s₁ μ s₂) :
    s₁.nextIndex ≤ s₂.nextIndex ∧ s₁.trueTime ≤ s₂.trueTime := by
  cases htr <;> dsimp <;> constructor <;> omega

/-- **Global Monotonicity of XMSS Index and Physical Time**: across any multi-step trace of
`caLTS`, `nextIndex` and `trueTime` never decrease (`main.tex:181, 491-493`). -/
theorem nextIndex_and_trueTime_mono_of_mtr {s₁ s₂ : CAState} {tr : List CAAction}
    (hmtr : caLTS.MTr s₁ tr s₂) :
    s₁.nextIndex ≤ s₂.nextIndex ∧ s₁.trueTime ≤ s₂.trueTime := by
  induction hmtr with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | stepL hstep _ ih =>
    have h1 := nextIndex_and_trueTime_mono_of_tr hstep
    exact ⟨le_trans h1.1 ih.1, le_trans h1.2 ih.2⟩

/-! ### Section 3.2.1: Anti-Key-Exhaustion Rate Limit -/

/-- **Single-Certificate-Per-Slot Rate Limit** (`main.tex:494-499, 549-555`):
immediately after `issueCert` succeeds in state `s` (producing `s₁`), issuing a second
certificate without advancing `sysTime` is impossible — even if a malfunctioning relative
timer fires immediately again — preventing rapid key exhaustion. -/
theorem single_cert_per_slot_rate_limit {s s₁ : CAState} {pk₁ pk₂ : List Bool}
    (hstep : caLTS.Tr s (.issueCert pk₁) s₁) :
    ¬ ∃ s₂, caLTS.Tr s₁ (.issueCert pk₂) s₂ := by
  rintro ⟨s₂, hstep₂⟩
  cases hstep with
  | issueCert _ _ _ hsched₁ =>
    cases hstep₂ with
    | issueCert _ _ _ hsched₂ =>
      have heq₁ : s.nextIndex = s.activeSchedule.scheduledIndex s.sysTime := hsched₁.2.1
      have heq₂ : s.nextIndex + 1 = s.activeSchedule.scheduledIndex s.sysTime := hsched₂.2.1
      omega

/-! ### Section 3.3.1 (Scenario 1): Time Manipulation during Operations -/

/-- **Relative Timer Blocks Premature Clock Jumps** (`main.tex:626-636`): while an armed
relative timer has not yet elapsed in physical `trueTime` (`s.trueTime < tTrig`), no system
clock manipulation `tamperClock tNew` (even setting `sysTime := expected`) can trigger
certificate issuance prematurely. -/
theorem relTimer_blocks_premature_clock_jump {s s₁ : CAState} {tTrig expected tNew : ℕ}
    (hrel : s.relTimer = some ⟨tTrig, expected⟩) (hearly : s.trueTime < tTrig)
    (htamper : caLTS.Tr s (.tamperClock tNew) s₁) (pk : List Bool) :
    ¬ ∃ s₂, caLTS.Tr s₁ (.issueCert pk) s₂ := by
  rintro ⟨s₂, hissue⟩
  cases htamper
  cases hissue with
  | issueCert _ htrig₁ _ _ =>
    simp only [CAState.RelTimerElapsed, hrel] at htrig₁
    omega

/-- **Scenario 1 — Clock Manipulation Blocks Issuance** (`s:scen_ops`, `main.tex:658-664`):
when the relative timer is armed with expected timestamp `expected` and an attacker tampers
with `sysTime` to any `tBad ≠ expected` (backward or forward), `issueCert` is completely
blocked. -/
theorem scenario1_tamper_blocks_issuance {s s₁ : CAState} {tTrig expected tBad : ℕ}
    (hrel : s.relTimer = some ⟨tTrig, expected⟩) (hne : tBad ≠ expected)
    (htamper : caLTS.Tr s (.tamperClock tBad) s₁) (pk : List Bool) :
    ¬ ∃ s₂, caLTS.Tr s₁ (.issueCert pk) s₂ := by
  rintro ⟨s₂, hissue⟩
  cases htamper
  cases hissue with
  | issueCert _ _ hrel₁ _ =>
    simp only [CAState.RelTimerConsistent, hrel] at hrel₁
    exact hne hrel₁

/-- **Scenario 1 — Full Detection, Halt, and Administrator Recovery** (`s:scen_ops`,
`main.tex:658-667`): starting from an operational state where the armed relative timer
`relTimer = some ⟨tTrig, expected⟩` has elapsed (`tTrig ≤ s.trueTime`) and `expected` is
aligned to `activeSchedule` at `nextIndex`, if an attacker tampers with the clock to
`tBad ≠ expected`:
1. `detectAnomalyAndHalt` immediately transitions to a halted, admin-notified state leaving
   `nextIndex` and `issuedCerts` unchanged (zero keys wasted, zero premature certificates);
2. after the administrator repairs the clock via `adminFixTime expected`, normal operation
   resumes (`halted = false`, `adminNotified = false`) and `issueCert` is re-enabled at the
   exact original `nextIndex`. -/
theorem scenario1_tamper_detected_halt_and_recover {s : CAState} {tTrig expected tBad : ℕ}
    (hnotHalted : s.halted = false)
    (hrel : s.relTimer = some ⟨tTrig, expected⟩)
    (htrig : tTrig ≤ s.trueTime)
    (hsched : s.activeSchedule.IndexMatchesTime s.nextIndex expected)
    (hne : tBad ≠ expected) (pk : List Bool) :
    ∃ sTampered sHalted sRecovered sIssued,
      caLTS.Tr s (.tamperClock tBad) sTampered ∧
      (¬ ∃ s', caLTS.Tr sTampered (.issueCert pk) s') ∧
      caLTS.Tr sTampered .detectAnomalyAndHalt sHalted ∧
      sHalted.halted = true ∧ sHalted.adminNotified = true ∧
      sHalted.nextIndex = s.nextIndex ∧ sHalted.issuedCerts = s.issuedCerts ∧
      caLTS.Tr sHalted (.adminFixTime expected) sRecovered ∧
      sRecovered.halted = false ∧ sRecovered.adminNotified = false ∧
      sRecovered.nextIndex = s.nextIndex ∧
      caLTS.Tr sRecovered (.issueCert pk) sIssued ∧
      sIssued.nextIndex = s.nextIndex + 1 := by
  let sTampered : CAState := { s with sysTime := tBad }
  let sHalted : CAState := { sTampered with halted := true, adminNotified := true }
  let sRecovered : CAState :=
    { sHalted with
      sysTime := expected
      relTimer := none
      halted := false
      adminNotified := false }
  let sIssued : CAState :=
    { sRecovered with
      nextIndex := sRecovered.nextIndex + 1
      usedIndices := sRecovered.usedIndices ++ [sRecovered.nextIndex]
      issuedCerts := sRecovered.issuedCerts ++
        [LeafCert.ofSchedule sRecovered.activeSchedule sRecovered.nextIndex pk sRecovered.trueTime]
      lastCertIndex := some sRecovered.nextIndex
      relTimer := some
        ⟨sRecovered.trueTime + sRecovered.activeSchedule.validityTime,
         sRecovered.sysTime + sRecovered.activeSchedule.validityTime⟩ }
  have htr1 : caLTS.Tr s (.tamperClock tBad) sTampered := caStep.tamperClock
  have hblock : ¬ ∃ s', caLTS.Tr sTampered (.issueCert pk) s' :=
    scenario1_tamper_blocks_issuance hrel hne htr1 pk
  have hanom : sTampered.HasTimeAnomaly := by
    refine ⟨?_, Or.inl fun hcons ↦ ?_⟩
    · simp only [CAState.RelTimerElapsed, sTampered, hrel]
      exact htrig
    · simp only [CAState.RelTimerConsistent, sTampered, hrel] at hcons
      exact hne hcons
  have htr2 : caLTS.Tr sTampered .detectAnomalyAndHalt sHalted :=
    caStep.detectAnomalyAndHalt hnotHalted hanom
  have htr3 : caLTS.Tr sHalted (.adminFixTime expected) sRecovered :=
    caStep.adminFixTime rfl hsched
  have htr4 : caLTS.Tr sRecovered (.issueCert pk) sIssued :=
    caStep.issueCert rfl trivial trivial hsched
  exact ⟨sTampered, sHalted, sRecovered, sIssued, htr1, hblock, htr2, rfl, rfl, rfl, rfl,
    htr3, rfl, rfl, rfl, htr4, rfl⟩

/-- **Scenario 1 — Schedule Mismatch Protection Even Without Relative Timer**
(`main.tex:551-555, 662-664`): whenever `RelTimerElapsed` holds (in particular when
`relTimer = none`), shifting `sysTime` outside the scheduled slot of `nextIndex` (e.g., two
days ahead or behind) blocks `issueCert` and enables `detectAnomalyAndHalt`. -/
theorem scenario1_schedule_mismatch_blocks_without_relTimer {s : CAState}
    (hnotHalted : s.halted = false) (helapsed : s.RelTimerElapsed)
    (hmismatch : ¬ s.activeSchedule.IndexMatchesTime s.nextIndex s.sysTime) (pk : List Bool) :
    (¬ ∃ s', caLTS.Tr s (.issueCert pk) s') ∧
    ∃ sHalted, caLTS.Tr s .detectAnomalyAndHalt sHalted ∧
      sHalted.halted = true ∧ sHalted.adminNotified = true := by
  refine ⟨?_, { s with halted := true, adminNotified := true },
    caStep.detectAnomalyAndHalt hnotHalted ⟨helapsed, Or.inr hmismatch⟩, rfl, rfl⟩
  rintro ⟨s', hissue⟩
  cases hissue with
  | issueCert _ _ _ hsched => exact hmismatch hsched

/-! ### Section 3.3.2 (Scenario 2): Downtime, Reboots, Crashes, and Recovery -/

/-- **Scenario 2 — Reboot vs. Mid-Sign Crash Consistency Gap** (`main.tex:673-688`):
from an operational state where `lastCertIndex = some iCert` and `nextIndex = iCert + 1`:
1. a clean `reboot` clears `relTimer = none` and preserves `nextIndex = iCert + 1` (`0` wasted
   indices);
2. a `crashMidSign` (interrupting between index increment and signature completion) clears
   `relTimer = none`, leaves `lastCertIndex = some iCert`, and advances `nextIndex = iCert + 2`
   (at most `1` wasted index, never decreasing `nextIndex`). -/
theorem scenario2_reboot_and_crash_index_gap {s : CAState} {iCert downtime bootSysTime : ℕ}
    (hnotHalted : s.halted = false)
    (hlast : s.lastCertIndex = some iCert)
    (hnext : s.nextIndex = iCert + 1)
    (hbound : s.nextIndex < s.activeSchedule.maxIndex) :
    ∃ sReboot sCrash,
      caLTS.Tr s (.reboot downtime bootSysTime) sReboot ∧
      sReboot.relTimer = none ∧ sReboot.lastCertIndex = some iCert ∧
      sReboot.nextIndex = iCert + 1 ∧
      caLTS.Tr s (.crashMidSign downtime bootSysTime) sCrash ∧
      sCrash.relTimer = none ∧ sCrash.lastCertIndex = some iCert ∧
      sCrash.nextIndex = iCert + 2 := by
  refine ⟨{ s with trueTime := s.trueTime + downtime, sysTime := bootSysTime, relTimer := none },
    { s with
      nextIndex := s.nextIndex + 1
      usedIndices := s.usedIndices ++ [s.nextIndex]
      trueTime := s.trueTime + downtime
      sysTime := bootSysTime
      relTimer := none },
    caStep.reboot, rfl, hlast, hnext,
    caStep.crashMidSign hnotHalted hbound, rfl, hlast, by dsimp; omega⟩

/-- **Scenario 2 — Quick Reboot Seamless Resumption** (`main.tex:690-693`):
after a quick reboot and NTP clock synchronization to `syncedTime`, if `nextIndex` still
matches `activeSchedule` at `syncedTime`, `issueCert` is immediately re-enabled with no
administrator intervention despite `relTimer` being cleared by the reboot. -/
theorem scenario2_quick_reboot_resumes {s : CAState} {downtime bootSysTime syncedTime : ℕ}
    (hnotHalted : s.halted = false)
    (hsched : s.activeSchedule.IndexMatchesTime s.nextIndex syncedTime) (pk : List Bool) :
    ∃ sReboot sSynced sIssued,
      caLTS.Tr s (.reboot downtime bootSysTime) sReboot ∧
      caLTS.Tr sReboot (.ntpSync syncedTime) sSynced ∧
      caLTS.Tr sSynced (.issueCert pk) sIssued ∧
      sIssued.nextIndex = s.nextIndex + 1 := by
  let sReboot : CAState :=
    { s with trueTime := s.trueTime + downtime, sysTime := bootSysTime, relTimer := none }
  let sSynced : CAState := { sReboot with sysTime := syncedTime }
  let sIssued : CAState :=
    { sSynced with
      nextIndex := sSynced.nextIndex + 1
      usedIndices := sSynced.usedIndices ++ [sSynced.nextIndex]
      issuedCerts := sSynced.issuedCerts ++
        [LeafCert.ofSchedule sSynced.activeSchedule sSynced.nextIndex pk sSynced.trueTime]
      lastCertIndex := some sSynced.nextIndex
      relTimer := some
        ⟨sSynced.trueTime + sSynced.activeSchedule.validityTime,
         sSynced.sysTime + sSynced.activeSchedule.validityTime⟩ }
  exact ⟨sReboot, sSynced, sIssued, caStep.reboot, caStep.ntpSync,
    caStep.issueCert hnotHalted trivial trivial hsched, rfl⟩

/-- **Scenario 2 — Prolonged Downtime Recovery (Dummy Catch-Up vs. Schedule Update)**
(`main.tex:584-591, 693-700`): after reboot and NTP sync to `syncedTime`, suppose `nextIndex`
is behind schedule by `k = activeSchedule.scheduledIndex syncedTime - nextIndex > 0` slots
(with `activeSchedule.scheduledIndex syncedTime < activeSchedule.maxIndex`):
1. `issueCert` is blocked and `detectAnomalyAndHalt` halts and notifies the administrator;
2. `adminDummyCatchUp k` restores alignment at index `nextIndex + k` (consuming `k` keys);
3. `adminUpdateSchedule Δ'` restores alignment at index `nextIndex + 1` (consuming `1` key),
   preserving strictly more XMSS key space whenever `1 < k` (and saving `≥ 10` keys under the
   paper's `k > 10` threshold). -/
theorem scenario2_downtime_behind_schedule_recovery {s : CAState} {Δ' : ℕ}
    (hnotHalted : s.halted = false) (helapsed : s.RelTimerElapsed)
    (hdate : s.activeSchedule.creationDate ≤ s.sysTime)
    (hbehind : s.nextIndex < s.activeSchedule.scheduledIndex s.sysTime)
    (hbound : s.activeSchedule.scheduledIndex s.sysTime < s.activeSchedule.maxIndex)
    (hΔ' : 0 < Δ') (pk : List Bool) :
    let k := s.activeSchedule.scheduledIndex s.sysTime - s.nextIndex
    (¬ ∃ s', caLTS.Tr s (.issueCert pk) s') ∧
    ∃ sHalted sDummy sDummyIssued sUpd sUpdIssued,
      caLTS.Tr s .detectAnomalyAndHalt sHalted ∧
      caLTS.Tr sHalted (.adminDummyCatchUp k) sDummy ∧
      caLTS.Tr sDummy (.issueCert pk) sDummyIssued ∧
      sDummy.nextIndex = s.nextIndex + k ∧
      caLTS.Tr sHalted (.adminUpdateSchedule Δ') sUpd ∧
      caLTS.Tr sUpd (.issueCert pk) sUpdIssued ∧
      sUpd.nextIndex = s.nextIndex + 1 ∧
      (1 < k → sDummy.activeSchedule.maxIndex - sDummy.nextIndex <
        sUpd.activeSchedule.maxIndex - sUpd.nextIndex) := by
  intro k
  have hk_pos : 0 < k := by omega
  have halign : s.nextIndex + k = s.activeSchedule.scheduledIndex s.sysTime := by omega
  have hnext_lt : s.nextIndex < s.activeSchedule.maxIndex := lt_trans hbehind hbound
  have hnext1_lt : s.nextIndex + 1 < s.activeSchedule.maxIndex := by omega
  have hmismatch : ¬ s.activeSchedule.IndexMatchesTime s.nextIndex s.sysTime := by
    rintro ⟨_, heq, _⟩
    omega
  have hblock : ¬ ∃ s', caLTS.Tr s (.issueCert pk) s' :=
    (scenario1_schedule_mismatch_blocks_without_relTimer hnotHalted helapsed hmismatch pk).1
  let sHalted : CAState := { s with halted := true, adminNotified := true }
  let sDummy : CAState :=
    { sHalted with
      nextIndex := s.nextIndex + k
      usedIndices := s.usedIndices ++ dummyRange s.nextIndex k
      relTimer := none
      halted := false
      adminNotified := false }
  let sDummyIssued : CAState :=
    { sDummy with
      nextIndex := sDummy.nextIndex + 1
      usedIndices := sDummy.usedIndices ++ [sDummy.nextIndex]
      issuedCerts := sDummy.issuedCerts ++
        [LeafCert.ofSchedule sDummy.activeSchedule sDummy.nextIndex pk sDummy.trueTime]
      lastCertIndex := some sDummy.nextIndex
      relTimer := some
        ⟨sDummy.trueTime + sDummy.activeSchedule.validityTime,
         sDummy.sysTime + sDummy.activeSchedule.validityTime⟩ }
  let sUpd : CAState :=
    { sHalted with
      nextIndex := s.nextIndex + 1
      usedIndices := s.usedIndices ++ [s.nextIndex]
      activeSchedule := s.activeSchedule.update s.nextIndex s.sysTime Δ'
      relTimer := none
      halted := false
      adminNotified := false }
  let sUpdIssued : CAState :=
    { sUpd with
      nextIndex := sUpd.nextIndex + 1
      usedIndices := sUpd.usedIndices ++ [sUpd.nextIndex]
      issuedCerts := sUpd.issuedCerts ++
        [LeafCert.ofSchedule sUpd.activeSchedule sUpd.nextIndex pk sUpd.trueTime]
      lastCertIndex := some sUpd.nextIndex
      relTimer := some
        ⟨sUpd.trueTime + sUpd.activeSchedule.validityTime,
         sUpd.sysTime + sUpd.activeSchedule.validityTime⟩ }
  have htrHalt : caLTS.Tr s .detectAnomalyAndHalt sHalted :=
    caStep.detectAnomalyAndHalt hnotHalted ⟨helapsed, Or.inr hmismatch⟩
  have htrDummy : caLTS.Tr sHalted (.adminDummyCatchUp k) sDummy :=
    caStep.adminDummyCatchUp rfl hk_pos hdate halign (halign.symm ▸ hbound)
  have htrDummyIss : caLTS.Tr sDummy (.issueCert pk) sDummyIssued :=
    caStep.issueCert rfl trivial trivial ⟨hdate, halign, by dsimp [sDummy, sHalted]; omega⟩
  have htrUpd : caLTS.Tr sHalted (.adminUpdateSchedule Δ') sUpd :=
    caStep.adminUpdateSchedule rfl hΔ' hnext_lt
  have htrUpdIss : caLTS.Tr sUpd (.issueCert pk) sUpdIssued :=
    caStep.issueCert rfl trivial trivial
      (s.activeSchedule.update_indexMatchesTime_at_creation hnext1_lt)
  refine ⟨hblock, sHalted, sDummy, sDummyIssued, sUpd, sUpdIssued,
    htrHalt, htrDummy, htrDummyIss, rfl, htrUpd, htrUpdIss, rfl, ?_⟩
  intro hk1
  simp only [sDummy, sUpd, sHalted, TimeSchedule.update_maxIndex]
  omega

/-- **Scenario 2 — Faulty Backward Jump Causes DoS Only** (`main.tex:702-706`):
if a backward time jump (gradual or faultily accepted) causes `issueCert` to emit a
certificate whose `slotEnd ≤ s.trueTime`, then the newly issued certificate is already expired
at `s.trueTime` and rejected at every future physical time `t ≥ s.trueTime`. -/
theorem scenario2_faulty_backward_jump_dos_only {s s₁ : CAState} {pk : List Bool}
    (hstep : caLTS.Tr s (.issueCert pk) s₁)
    (hpast : s.activeSchedule.slotEnd s.nextIndex ≤ s.trueTime) :
    let c := LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime
    c ∈ s₁.issuedCerts ∧ ∀ t, s.trueTime ≤ t → c.IsExpiredAt t ∧ ¬ c.IsValidAt t := by
  cases hstep with
  | issueCert _ _ _ _ =>
    refine ⟨List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    exact backward_jump_expired_rejected hpast

/-- **Scenario 2 — Premature Forward-Jump Certificate Neutralized by Schedule Update**
(`main.tex:569-582, 707-712`): suppose a device satisfying `CAInvariant h` suffers a forward
clock skew (`s.trueTime < s.activeSchedule.slotStart s.nextIndex`) and issues a premature
certificate `c` at `s.nextIndex`. Then:
1. `c` is not yet valid at `s.trueTime` (causing immediate VPN failures that alert the admin);
2. `c` has a strictly enlarged CRQC exposure window (`c.validityDuration < c.exposureWindow`);
3. once the system is halted and the administrator executes `adminUpdateSchedule Δ'` (using
   the current index `s₁.nextIndex` after optional further steps), EVERY certificate
   `c' ∈ sUpd.issuedCerts` — including the premature certificate `c` — is permanently rejected
   by `sUpd.activeSchedule.InSlot c'.xmssIndex t` at EVERY timestamp `t : ℕ`. -/
theorem scenario2_faulty_forward_jump_and_update_invalidates_premature
    {h : ℕ} {s s₁ sHalted sUpd : CAState} {pk : List Bool} {tr : List CAAction} {Δ' : ℕ}
    (hinv : CAInvariant h s)
    (hissue : caLTS.Tr s (.issueCert pk) s₁)
    (hfuture : s.trueTime < s.activeSchedule.slotStart s.nextIndex)
    (hmtr : caLTS.MTr s₁ tr sHalted)
    (hupd : caLTS.Tr sHalted (.adminUpdateSchedule Δ') sUpd) :
    let c := LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime
    c ∈ s₁.issuedCerts ∧
    c.IsNotYetValidAt s.trueTime ∧
    ¬ c.IsValidAt s.trueTime ∧
    c.validityDuration < c.exposureWindow ∧
    ∀ c' ∈ sUpd.issuedCerts, ∀ t, ¬ sUpd.activeSchedule.InSlot c'.xmssIndex t := by
  have hinv₁ : CAInvariant h s₁ := caLTS_trInv_invariant h s (.issueCert pk) s₁ hissue hinv
  have hinvH : CAInvariant h sHalted := caLTS_mtrInv_invariant h s₁ tr sHalted hmtr hinv₁
  cases hissue with
  | issueCert _ _ _ _ =>
    have hc_mem : LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime ∈
        s.issuedCerts ++ [LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    have hc_nyv :
        (LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime).IsNotYetValidAt
          s.trueTime := hfuture
    have hc_nval :
        ¬ (LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime).IsValidAt
            s.trueTime := LeafCert.not_isValidAt_of_isNotYetValidAt hc_nyv
    have hc_exp :
        (LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime).validityDuration <
          (LeafCert.ofSchedule s.activeSchedule s.nextIndex pk s.trueTime).exposureWindow :=
      (premature_issuance_enlarges_exposure hfuture (Nat.le_add_right _ _)).2
    refine ⟨hc_mem, hc_nyv, hc_nval, hc_exp, ?_⟩
    cases hupd with
    | adminUpdateSchedule _ _ _ =>
      intro c' hc' t
      have hlt : c'.xmssIndex < sHalted.nextIndex :=
        hinvH.2.1 c'.xmssIndex (hinvH.2.2.2.2.2.2.1 c' hc')
      exact sHalted.activeSchedule.update_invalidates_prior_cert hlt t

/-! ### Section 4 Discussion: VM Snapshot Rollback Vulnerability -/

/-- Extended transition labels adding VM snapshot rollback (`main.tex:740-744`). -/
inductive CAActionWithRollback where
  /-- Standard protocol transition from `CAAction`. -/
  | base (a : CAAction)
  /-- VM snapshot restore reverting `nextIndex`, `sysTime`, and `relTimer` to an earlier
  snapshot value `savedNextIndex < s.nextIndex` (`main.tex:740-744`). -/
  | vmSnapshotRollback (savedNextIndex : ℕ) (savedSysTime : ℕ)
  deriving DecidableEq, Repr

/-- Transition relation extending `caStep` with VM snapshot rollback. -/
inductive caStepWithRollback : CAState → CAActionWithRollback → CAState → Prop
  | base {s₁ s₂ : CAState} {a : CAAction} (h : caStep s₁ a s₂) :
      caStepWithRollback s₁ (.base a) s₂
  | vmSnapshotRollback {s : CAState} {savedNextIndex savedSysTime : ℕ}
      (hback : savedNextIndex < s.nextIndex) :
      caStepWithRollback s (.vmSnapshotRollback savedNextIndex savedSysTime)
        { s with
          nextIndex := savedNextIndex
          sysTime := savedSysTime
          relTimer := none
          halted := false }

/-- Labeled transition system with VM snapshot rollback enabled (`main.tex:740-744`). -/
@[expose]
def caLTSWithRollback : LTS CAState CAActionWithRollback :=
  { Tr := caStepWithRollback }

/-- **VM Snapshot Rollback Enables Double Signing** (`main.tex:740-744`):
if persistent XMSS state can be reverted via a VM snapshot (violating monotonicity of
`nextIndex`), there exists a concrete 3-step execution from the Figure 4 XMSS-16 initial state
that signs twice with the exact same XMSS leaf index `2`, breaking `s.usedIndices.Nodup`. -/
theorem vm_snapshot_rollback_enables_double_signing :
    ∃ (tr : List CAActionWithRollback) (s : CAState),
      caLTSWithRollback.MTr
        (initCAState xmss16Height fig4CreationDate defaultValiditySeconds) tr s ∧
      ¬ s.usedIndices.Nodup := by
  let s₀ := initCAState xmss16Height fig4CreationDate defaultValiditySeconds
  have hsched₀ : s₀.activeSchedule.IndexMatchesTime 2 fig4CreationDate := by
    refine ⟨le_rfl, ?_, by decide⟩
    exact (s₀.activeSchedule.scheduledIndex_creationDate).symm
  let s₁ : CAState :=
    { s₀ with
      nextIndex := 3
      usedIndices := [0, 1] ++ [2]
      issuedCerts := [LeafCert.ofSchedule s₀.activeSchedule 2 [true] fig4CreationDate]
      lastCertIndex := some 2
      relTimer := some
        ⟨fig4CreationDate + defaultValiditySeconds,
         fig4CreationDate + defaultValiditySeconds⟩ }
  let s₂ : CAState :=
    { s₁ with
      nextIndex := 2
      sysTime := fig4CreationDate
      relTimer := none
      halted := false }
  let s₃ : CAState :=
    { s₂ with
      nextIndex := 3
      usedIndices := ([0, 1] ++ [2]) ++ [2]
      issuedCerts := s₂.issuedCerts ++
        [LeafCert.ofSchedule s₂.activeSchedule 2 [false] fig4CreationDate]
      lastCertIndex := some 2
      relTimer := some
        ⟨fig4CreationDate + defaultValiditySeconds,
         fig4CreationDate + defaultValiditySeconds⟩ }
  have h1 : caLTSWithRollback.Tr s₀ (.base (.issueCert [true])) s₁ :=
    caStepWithRollback.base (caStep.issueCert rfl trivial trivial hsched₀)
  have h2 : caLTSWithRollback.Tr s₁ (.vmSnapshotRollback 2 fig4CreationDate) s₂ :=
    caStepWithRollback.vmSnapshotRollback (by decide)
  have h3 : caLTSWithRollback.Tr s₂ (.base (.issueCert [false])) s₃ :=
    caStepWithRollback.base (caStep.issueCert rfl trivial trivial hsched₀)
  refine ⟨[.base (.issueCert [true]), .vmSnapshotRollback 2 fig4CreationDate,
    .base (.issueCert [false])], s₃,
    LTS.MTr.stepL h1 (LTS.MTr.stepL h2 (LTS.MTr.stepL h3 .refl)), ?_⟩
  decide

end Papers.arxiv_2509_11695

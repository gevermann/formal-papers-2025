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

public import Mathlib.Data.Nat.Basic

/-!
# Core Definitions for Time-Based XMSS CA State-Management (`arXiv:2509.11695`)

This module formalizes the core data structures and concrete design parameters from
Daniel Herzinger, Linus Heise, Daniel Loebenberger, and Matthias Söllner,
*Time-Based State-Management of Hash-Based Signature CAs for VPN-Authentication*
(`arXiv:2509.11695`, Sections 3.1, 3.2.1, and 4, Figures 1--5).

## Main definitions

* `Papers.arxiv_2509_11695.TimeSchedule`: signed time-schedule mapping XMSS leaf indices
  to contiguous validity intervals (Figure 4, `main.tex:516-530`).
* `Papers.arxiv_2509_11695.TimeSchedule.scheduledIndex`, `slotStart`, `slotEnd`, `InSlot`,
  `IndexMatchesTime`, `update`: deterministic bidirectional coupling between timestamps and
  XMSS leaf indices, plus the schedule-update transformation (`main.tex:532-591`).
* `Papers.arxiv_2509_11695.LeafCert`: short-lived classical leaf certificate issued by the
  XMSS CA (`main.tex:250-298`), with validity predicates and CRQC exposure-window metrics.
* `Papers.arxiv_2509_11695.SigBenchmark`: public-key and signature byte-size records for
  comparing `XMSS_16`, `ML-DSA`, and `SPHINCS+` (`fig:dil_benchmark`, `main.tex:795-824`).
-/

public section

namespace Papers.arxiv_2509_11695

/-- Concrete default XMSS tree height `h = 16` selected in Section 3.1 (`main.tex:304-306`). -/
@[expose]
def xmss16Height : ℕ := 16

/-- Total number of XMSS one-time leaf keys `2 ^ h` for a tree of height `h`. -/
@[expose]
def xmssTotalLeaves (h : ℕ) : ℕ := 2 ^ h

/-- Number of leaf certificates signable by an XMSS CA of height `h` when only leaf `0` is
reserved for the self-signed CA certificate (`main.tex:244-245, 304-306`). -/
@[expose]
def unscheduledCertCapacity (h : ℕ) : ℕ := 2 ^ h - 1

/-- Default leaf-certificate validity period of four hours expressed in minutes
(`main.tex:145, 522, 529`). -/
@[expose]
def defaultValidityMinutes : ℕ := 240

/-- Default overlap margin of two minutes between certificate creation and expiry
(`main.tex:456-459`). -/
@[expose]
def defaultOverlapMarginMinutes : ℕ := 2

/-- Default certificate creation interval of `238` minutes (`4h - 2min`, `main.tex:456-459`). -/
@[expose]
def defaultCreationIntervalMinutes : ℕ :=
  defaultValidityMinutes - defaultOverlapMarginMinutes

/-- Proposed threshold of `10` dummy signatures above which a schedule update is preferred
over dummy-signature catch-up (`main.tex:698-700`). -/
@[expose]
def dummyCatchUpThreshold : ℕ := 10

/-- The proposed dummy-signature catch-up threshold equals `10` (`main.tex:698-700`). -/
theorem dummyCatchUpThreshold_eq : dummyCatchUpThreshold = 10 := rfl

/-- Signed time-schedule structure binding XMSS leaf indices to fixed validity time slots
(`fig:schedule`, `main.tex:516-540`).

`creationDate` is the starting POSIX timestamp, `validityTime` is the slot duration (in the
same time unit as timestamps), `startIndex` is the XMSS index of the first leaf certificate
under this schedule (initially `2`, since index `0` signs the CA and index `1` signs the
initial schedule), and `maxIndex` is the exclusive upper bound `2 ^ h` on XMSS indices. -/
@[ext]
structure TimeSchedule where
  /-- Starting POSIX timestamp of the schedule (`Creation Date`, `main.tex:520`). -/
  creationDate : ℕ
  /-- Duration of each validity interval (`Validity Time`, `main.tex:520`). -/
  validityTime : ℕ
  /-- First XMSS leaf index allocated to leaf certificates (`Current Index`, `main.tex:520`). -/
  startIndex : ℕ
  /-- Exclusive upper bound on XMSS leaf indices (`Max Index`, `main.tex:520`). -/
  maxIndex : ℕ
  deriving DecidableEq, Repr

namespace TimeSchedule

/-- Well-formedness predicate for a `TimeSchedule`: positive slot duration and starting index
not exceeding `maxIndex`. -/
@[expose]
def IsWellFormed (s : TimeSchedule) : Prop :=
  0 < s.validityTime ∧ s.startIndex ≤ s.maxIndex

/-- Number of leaf certificates still allocatable by schedule `s`. -/
@[expose]
def remainingCapacity (s : TimeSchedule) : ℕ :=
  s.maxIndex - s.startIndex

/-- Zero-based slot offset elapsed since `s.creationDate` at timestamp `t`. -/
@[expose]
def slotOfTime (s : TimeSchedule) (t : ℕ) : ℕ :=
  (t - s.creationDate) / s.validityTime

/-- Scheduled XMSS leaf index associated with timestamp `t` (`main.tex:534-537`). -/
@[expose]
def scheduledIndex (s : TimeSchedule) (t : ℕ) : ℕ :=
  s.startIndex + s.slotOfTime t

/-- Inclusive start timestamp of the validity slot assigned to XMSS index `i`. -/
@[expose]
def slotStart (s : TimeSchedule) (i : ℕ) : ℕ :=
  s.creationDate + (i - s.startIndex) * s.validityTime

/-- Exclusive end timestamp of the validity slot assigned to XMSS index `i`. -/
@[expose]
def slotEnd (s : TimeSchedule) (i : ℕ) : ℕ :=
  s.slotStart i + s.validityTime

/-- End of the entire schedule horizon `s.creationDate + s.remainingCapacity * s.validityTime`. -/
@[expose]
def horizonEnd (s : TimeSchedule) : ℕ :=
  s.creationDate + s.remainingCapacity * s.validityTime

/-- Predicate asserting that timestamp `t` falls in the valid schedule slot for XMSS index `i`. -/
@[expose]
def InSlot (s : TimeSchedule) (i t : ℕ) : Prop :=
  s.startIndex ≤ i ∧ i < s.maxIndex ∧ s.slotStart i ≤ t ∧ t < s.slotEnd i

/-- Predicate asserting that `t` is at or after schedule creation and `i` is the exact
in-bounds scheduled XMSS index for `t` (`main.tex:511-514`). -/
@[expose]
def IndexMatchesTime (s : TimeSchedule) (i t : ℕ) : Prop :=
  s.creationDate ≤ t ∧ i = s.scheduledIndex t ∧ i < s.maxIndex

/-- Schedule-update transformation (`main.tex:574-591`): signing the new schedule consumes
XMSS index `signIdx`, starts at timestamp `newCreationDate` with slot duration
`newValidityTime`, and allocates leaf certificates from `signIdx + 1` up to `s.maxIndex`. -/
@[expose]
def update (s : TimeSchedule) (signIdx newCreationDate newValidityTime : ℕ) : TimeSchedule :=
  { creationDate := newCreationDate
    validityTime := newValidityTime
    startIndex := signIdx + 1
    maxIndex := s.maxIndex }

/-- Concrete example schedule from Figure 4 (`fig:schedule`, `main.tex:522`): creation date
`1751720001`, validity time `240` minutes, starting index `2`, max index `65536`. -/
@[expose]
def fig4Example : TimeSchedule :=
  { creationDate := 1751720001
    validityTime := defaultValidityMinutes
    startIndex := 2
    maxIndex := xmssTotalLeaves xmss16Height }

instance (s : TimeSchedule) (i t : ℕ) : Decidable (s.InSlot i t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (s : TimeSchedule) (i t : ℕ) : Decidable (s.IndexMatchesTime i t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The creation timestamp of a schedule update is `newCreationDate`. -/
@[simp]
theorem update_creationDate (s : TimeSchedule) (i t Δ : ℕ) :
    (s.update i t Δ).creationDate = t := rfl

/-- The validity duration of a schedule update is `newValidityTime`. -/
@[simp]
theorem update_validityTime (s : TimeSchedule) (i t Δ : ℕ) :
    (s.update i t Δ).validityTime = Δ := rfl

/-- The starting leaf index of a schedule update signed with index `i` is `i + 1`. -/
@[simp]
theorem update_startIndex (s : TimeSchedule) (i t Δ : ℕ) :
    (s.update i t Δ).startIndex = i + 1 := rfl

/-- A schedule update preserves the XMSS tree upper bound `maxIndex`. -/
@[simp]
theorem update_maxIndex (s : TimeSchedule) (i t Δ : ℕ) :
    (s.update i t Δ).maxIndex = s.maxIndex := rfl

/-- Slot duration between `slotStart` and `slotEnd` equals `s.validityTime`. -/
@[simp]
theorem slotEnd_sub_slotStart (s : TimeSchedule) (i : ℕ) :
    s.slotEnd i - s.slotStart i = s.validityTime := by
  simp [slotEnd]

/-- At the starting index `s.startIndex`, `slotStart` equals `s.creationDate`. -/
@[simp]
theorem slotStart_startIndex (s : TimeSchedule) :
    s.slotStart s.startIndex = s.creationDate := by
  simp [slotStart]

/-- At `s.creationDate`, the slot offset is `0`. -/
@[simp]
theorem slotOfTime_creationDate (s : TimeSchedule) :
    s.slotOfTime s.creationDate = 0 := by
  simp [slotOfTime]

/-- At `s.creationDate`, the scheduled index equals `s.startIndex`. -/
@[simp]
theorem scheduledIndex_creationDate (s : TimeSchedule) :
    s.scheduledIndex s.creationDate = s.startIndex := by
  simp [scheduledIndex]

/-- The slot offset is monotone in the timestamp `t`. -/
@[gcongr]
theorem slotOfTime_mono (s : TimeSchedule) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    s.slotOfTime t₁ ≤ s.slotOfTime t₂ := by
  exact Nat.div_le_div_right (Nat.sub_le_sub_right h s.creationDate)

/-- The scheduled XMSS index is monotone in the timestamp `t`. -/
@[gcongr]
theorem scheduledIndex_mono (s : TimeSchedule) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    s.scheduledIndex t₁ ≤ s.scheduledIndex t₂ := by
  exact Nat.add_le_add_left (s.slotOfTime_mono h) s.startIndex

/-- `slotStart` is monotone in the XMSS index `i`. -/
@[gcongr]
theorem slotStart_mono (s : TimeSchedule) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    s.slotStart i₁ ≤ s.slotStart i₂ := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right s.validityTime (Nat.sub_le_sub_right h _)) _

/-- Updating a schedule with `0 < Δ` and `signIdx < s.maxIndex` produces a well-formed
schedule. -/
theorem update_isWellFormed (s : TimeSchedule) {signIdx t Δ : ℕ}
    (hΔ : 0 < Δ) (hidx : signIdx < s.maxIndex) :
    (s.update signIdx t Δ).IsWellFormed :=
  ⟨hΔ, hidx⟩

/-- The concrete Figure 4 example schedule is well-formed. -/
theorem fig4Example_isWellFormed : fig4Example.IsWellFormed := by
  exact ⟨by decide, by decide⟩

/-- Remaining certificate capacity equals `s.maxIndex - s.startIndex`. -/
theorem remainingCapacity_eq (s : TimeSchedule) :
    s.remainingCapacity = s.maxIndex - s.startIndex := rfl

/-- Slot offset at timestamp `t` equals `(t - s.creationDate) / s.validityTime`. -/
theorem slotOfTime_eq (s : TimeSchedule) (t : ℕ) :
    s.slotOfTime t = (t - s.creationDate) / s.validityTime := rfl

/-- Scheduled XMSS index at timestamp `t` equals `s.startIndex + s.slotOfTime t`. -/
theorem scheduledIndex_eq (s : TimeSchedule) (t : ℕ) :
    s.scheduledIndex t = s.startIndex + s.slotOfTime t := rfl

/-- Start timestamp of index `i` equals `s.creationDate + (i - s.startIndex) * s.validityTime`. -/
theorem slotStart_eq (s : TimeSchedule) (i : ℕ) :
    s.slotStart i = s.creationDate + (i - s.startIndex) * s.validityTime := rfl

/-- End timestamp of index `i` equals `s.slotStart i + s.validityTime`. -/
theorem slotEnd_eq (s : TimeSchedule) (i : ℕ) :
    s.slotEnd i = s.slotStart i + s.validityTime := rfl

/-- Horizon end equals `s.creationDate + s.remainingCapacity * s.validityTime`. -/
theorem horizonEnd_eq (s : TimeSchedule) :
    s.horizonEnd = s.creationDate + s.remainingCapacity * s.validityTime := rfl

/-- Characterization of `TimeSchedule.InSlot`. -/
theorem inSlot_iff (s : TimeSchedule) (i t : ℕ) :
    s.InSlot i t ↔
      s.startIndex ≤ i ∧ i < s.maxIndex ∧ s.slotStart i ≤ t ∧ t < s.slotEnd i :=
  Iff.rfl

/-- Characterization of `TimeSchedule.IndexMatchesTime`. -/
theorem indexMatchesTime_iff (s : TimeSchedule) (i t : ℕ) :
    s.IndexMatchesTime i t ↔
      s.creationDate ≤ t ∧ i = s.scheduledIndex t ∧ i < s.maxIndex :=
  Iff.rfl

end TimeSchedule

/-- Short-lived classical leaf certificate (e.g., ECDSA secp256r1) signed by an XMSS CA leaf
(`fig:rsa_cert_struct`, `main.tex:250-298`).

`issueTime` records the true physical time at which the certificate was generated and exposed
to potential adversaries, enabling exact CRQC exposure-window analysis (`main.tex:285-298,
569-573, 704-712`). -/
@[ext]
structure LeafCert where
  /-- XMSS OTS leaf index that signed this certificate. -/
  xmssIndex : ℕ
  /-- Inclusive validity start timestamp (`Not Before`, `main.tex:262`). -/
  notBefore : ℕ
  /-- Exclusive validity end timestamp (`Not After`, `main.tex:263`). -/
  notAfter : ℕ
  /-- Classical subject public key bytes (e.g., ECDSA public key, `main.tex:267`). -/
  subjectPubKey : List Bool
  /-- Physical wall-clock time at which the certificate was issued. -/
  issueTime : ℕ
  deriving DecidableEq, Repr

namespace LeafCert

/-- A leaf certificate is valid at timestamp `t` when `notBefore ≤ t < notAfter`. -/
@[expose]
def IsValidAt (c : LeafCert) (t : ℕ) : Prop :=
  c.notBefore ≤ t ∧ t < c.notAfter

/-- A leaf certificate has already expired at timestamp `t` when `notAfter ≤ t`. -/
@[expose]
def IsExpiredAt (c : LeafCert) (t : ℕ) : Prop :=
  c.notAfter ≤ t

/-- A leaf certificate is not yet valid at timestamp `t` when `t < notBefore`. -/
@[expose]
def IsNotYetValidAt (c : LeafCert) (t : ℕ) : Prop :=
  t < c.notBefore

/-- Nominal validity duration `notAfter - notBefore` of the leaf certificate. -/
@[expose]
def validityDuration (c : LeafCert) : ℕ :=
  c.notAfter - c.notBefore

/-- Total time window during which a CRQC attacker observing the public key at `issueTime`
could attempt to recover the private key before the certificate expires (`main.tex:287-294,
569-572, 707-709`). -/
@[expose]
def exposureWindow (c : LeafCert) : ℕ :=
  c.notAfter - c.issueTime

/-- A leaf certificate is CRQC-safe against an adversary requiring time `crqcBreakTime` to
break the leaf classical algorithm iff its exposure window is strictly shorter than
`crqcBreakTime` (`main.tex:287-298`). -/
@[expose]
def IsCRQCSafe (c : LeafCert) (crqcBreakTime : ℕ) : Prop :=
  c.exposureWindow < crqcBreakTime

instance (c : LeafCert) (t : ℕ) : Decidable (c.IsValidAt t) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (c : LeafCert) (t : ℕ) : Decidable (c.IsExpiredAt t) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance (c : LeafCert) (t : ℕ) : Decidable (c.IsNotYetValidAt t) :=
  inferInstanceAs (Decidable (_ < _))

/-- Construct a scheduled leaf certificate for XMSS index `i` under schedule `s` at physical
issuance time `trueTime`. -/
@[expose]
def ofSchedule (s : TimeSchedule) (i : ℕ) (pk : List Bool) (trueTime : ℕ) : LeafCert :=
  { xmssIndex := i
    notBefore := s.slotStart i
    notAfter := s.slotEnd i
    subjectPubKey := pk
    issueTime := trueTime }

/-- An expired certificate is not valid at `t`. -/
theorem not_isValidAt_of_isExpiredAt {c : LeafCert} {t : ℕ} (h : c.IsExpiredAt t) :
    ¬ c.IsValidAt t := by
  rintro ⟨_, hlt⟩
  exact Nat.not_lt_of_ge h hlt

/-- A not-yet-valid certificate is not valid at `t`. -/
theorem not_isValidAt_of_isNotYetValidAt {c : LeafCert} {t : ℕ} (h : c.IsNotYetValidAt t) :
    ¬ c.IsValidAt t := by
  rintro ⟨hle, _⟩
  exact Nat.not_le_of_gt h hle

/-- A scheduled certificate has nominal validity duration `s.validityTime`. -/
@[simp]
theorem validityDuration_ofSchedule (s : TimeSchedule) (i : ℕ) (pk : List Bool) (t : ℕ) :
    (ofSchedule s i pk t).validityDuration = s.validityTime := by
  simp [ofSchedule, validityDuration, TimeSchedule.slotEnd]

/-- XMSS leaf index of a scheduled leaf certificate. -/
@[simp]
theorem ofSchedule_xmssIndex (s : TimeSchedule) (i : ℕ) (pk : List Bool) (t : ℕ) :
    (ofSchedule s i pk t).xmssIndex = i := rfl

/-- `notBefore` timestamp of a scheduled leaf certificate. -/
@[simp]
theorem ofSchedule_notBefore (s : TimeSchedule) (i : ℕ) (pk : List Bool) (t : ℕ) :
    (ofSchedule s i pk t).notBefore = s.slotStart i := rfl

/-- `notAfter` timestamp of a scheduled leaf certificate. -/
@[simp]
theorem ofSchedule_notAfter (s : TimeSchedule) (i : ℕ) (pk : List Bool) (t : ℕ) :
    (ofSchedule s i pk t).notAfter = s.slotEnd i := rfl

/-- Physical issuance timestamp of a scheduled leaf certificate. -/
@[simp]
theorem ofSchedule_issueTime (s : TimeSchedule) (i : ℕ) (pk : List Bool) (t : ℕ) :
    (ofSchedule s i pk t).issueTime = t := rfl

/-- Nominal validity duration equals `c.notAfter - c.notBefore`. -/
theorem validityDuration_eq (c : LeafCert) :
    c.validityDuration = c.notAfter - c.notBefore := rfl

/-- CRQC exposure window equals `c.notAfter - c.issueTime`. -/
theorem exposureWindow_eq (c : LeafCert) :
    c.exposureWindow = c.notAfter - c.issueTime := rfl

/-- Characterization of `LeafCert.IsCRQCSafe`. -/
theorem isCRQCSafe_iff (c : LeafCert) (crqcBreakTime : ℕ) :
    c.IsCRQCSafe crqcBreakTime ↔ c.exposureWindow < crqcBreakTime :=
  Iff.rfl

end LeafCert

/-- Public-key and signature byte-size benchmark entry from Figure 5 (`fig:dil_benchmark`,
`main.tex:795-818`). -/
@[ext]
structure SigBenchmark where
  /-- Signature size in bytes. -/
  sigBytes : ℕ
  /-- Public-key size in bytes. -/
  pkBytes : ℕ
  /-- NIST post-quantum security category (`1`, `2`, `3`, or `5`). -/
  nistCategory : ℕ
  deriving DecidableEq, Repr

namespace SigBenchmark

/-- Combined signature and public-key size in bytes (`main.tex:231, 819`). -/
@[expose]
def combinedBytes (b : SigBenchmark) : ℕ :=
  b.sigBytes + b.pkBytes

/-- `ML-DSA-87` (NIST Category 5, `main.tex:803`). -/
@[expose]
def mldsa87 : SigBenchmark := ⟨4627, 2592, 5⟩

/-- `XMSS_16` (NIST Category 5, selected by the paper, `main.tex:806`). -/
@[expose]
def xmss16 : SigBenchmark := ⟨2692, 68, 5⟩

/-- `SPHINCS+256s` (NIST Category 5, primitive for SLH-DSA, `main.tex:811`). -/
@[expose]
def sphincs256s : SigBenchmark := ⟨29792, 64, 5⟩

end SigBenchmark

end Papers.arxiv_2509_11695

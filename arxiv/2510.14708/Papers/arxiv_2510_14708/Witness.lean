module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Xuan Son, Nguyen Quoc Anh, Phat T.
   Tran-Truong, Le Thanh Tuan, Pham Thanh Nghiem, "SLIE: A Secure and Lightweight Cryptosystem
   for Data Sharing in IoT Healthcare Services", arXiv:2510.14708,
   https://arxiv.org/abs/2510.14708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14708.Security
import Mathlib.Data.ZMod.Basic

/-!
# Intended-Domain Clinical Hierarchy and Cryptosystem Non-Vacuity Witnesses

This module instantiates every main definition and theorem of SLIE (`arXiv:2510.14708`) on a
concrete non-degenerate prime-order bilinear pairing group (`q = 5`, `BilinearPairingGroup.zmod 5`)
modeling the clinical hierarchy of `main.tex:147-151` and the role validity windows of
`main.tex:181` over a 32-day binary-tree horizon (`d = 5`).

## Main definitions

- `Papers.arxiv_2510_14708.slieDemoGroup`: concrete prime-order pairing group of order `5 ≥ 3`.
- `Papers.arxiv_2510_14708.doctorAlicePattern`, `Papers.arxiv_2510_14708.nurseCharliePattern`,
  `Papers.arxiv_2510_14708.thirdPartyPattern`: concrete WKD-IBE patterns modeling the three-tier
  clinical hierarchy (`/HC/Data/EHR/full`, `patient_1/record`, `diagnosis`).
- `Papers.arxiv_2510_14708.twoDeptPartition`: concrete disjoint slot partition for two concurrent
  healthcare departments.
- `Papers.arxiv_2510_14708.demoSelectiveAdversary`: concrete two-phase adaptive wildcard-query
  selective-ID adversary on `slieDemoGroup`.

## Main results

- `Papers.arxiv_2510_14708.clinical_hierarchy_strict_delegation`: verifies strict irreversible
  delegation `Doctor ≺ Nurse ≺ Third-Party`.
- `Papers.arxiv_2510_14708.clinical_disjoint_departments_commute`: verifies commutativity and
  cross-department slot isolation on `twoDeptPartition`.
- `Papers.arxiv_2510_14708.clinical_expiry_lifecycle_witness`: verifies role expiry covers,
  day-7/day-8 automatic revocation, and periodic refresh extension.
- `Papers.arxiv_2510_14708.slie_end_to_end_cryptosystem_witness`: unconditional joint non-vacuity
  witness for `slieIBE_correct`, `timeBound_slie_decrypt_sound`, and `slieDelegate_decrypt_correct`.
- `Papers.arxiv_2510_14708.slie_selective_security_witness`: unconditional instantiation of
  `selectiveWKD_advantage_le_two_mul_dbdh` on `demoSelectiveAdversary`.
-/

public section

namespace Papers.arxiv_2510_14708

open Cslib Cslib.Crypto

/-- Concrete non-degenerate prime-order bilinear pairing group of order `5` (`3 ≤ 5`). -/
abbrev slieDemoGroup : BilinearPairingGroup :=
  BilinearPairingGroup.zmod 5 (by decide)

/-- Nonzero unit `2` in `(ZMod 5)ˣ`. -/
def unitTwoFive : (ZMod 5)ˣ :=
  ⟨2, 3, by decide, by decide⟩

/-- Nonzero unit `3` in `(ZMod 5)ˣ`. -/
def unitThreeFive : (ZMod 5)ˣ :=
  ⟨3, 2, by decide, by decide⟩

/-- Nonzero unit `4` in `(ZMod 5)ˣ`. -/
def unitFourFive : (ZMod 5)ˣ :=
  ⟨4, 4, by decide, by decide⟩

/-- Doctor Alice's departmental pattern `(1, ⊥, ⊥)` covering `/HC/Data/EHR/full`
(`main.tex:148`). -/
def doctorAlicePattern : WKDPattern 5 3 :=
  ![some (1 : (ZMod 5)ˣ), none, none]

/-- Nurse Charlie's patient-level pattern `(1, 2, ⊥)` covering `patient_1/record`
(`main.tex:149`). -/
def nurseCharliePattern : WKDPattern 5 3 :=
  ![some (1 : (ZMod 5)ˣ), some unitTwoFive, none]

/-- Third-party provider's diagnostic pattern `(1, 2, 3)` covering `diagnosis` (`main.tex:150`). -/
def thirdPartyPattern : WKDPattern 5 3 :=
  ![some (1 : (ZMod 5)ˣ), some unitTwoFive, some unitThreeFive]

/-- Strict irreversible clinical delegation witness: Doctor Alice delegates to Nurse Charlie,
Nurse Charlie delegates to the Third-Party provider, and neither reverse delegation holds. -/
theorem clinical_hierarchy_strict_delegation :
    doctorAlicePattern.Refines nurseCharliePattern ∧
      nurseCharliePattern.Refines thirdPartyPattern ∧
      ¬ nurseCharliePattern.Refines doctorAlicePattern ∧
      ¬ thirdPartyPattern.Refines nurseCharliePattern := by
  have h12 : doctorAlicePattern.Refines nurseCharliePattern := by
    rw [WKDPattern.refines_iff]
    intro i u hi
    fin_cases i
    · simpa [doctorAlicePattern, nurseCharliePattern] using hi
    · simp [doctorAlicePattern] at hi
    · simp [doctorAlicePattern] at hi
  have h23 : nurseCharliePattern.Refines thirdPartyPattern := by
    rw [WKDPattern.refines_iff]
    intro i u hi
    fin_cases i
    · simpa [nurseCharliePattern, thirdPartyPattern] using hi
    · simpa [nurseCharliePattern, thirdPartyPattern] using hi
    · simp [nurseCharliePattern] at hi
  have hne12 : doctorAlicePattern ≠ nurseCharliePattern := by
    intro h
    have h1 := congrFun h 1
    simp [doctorAlicePattern, nurseCharliePattern] at h1
  have hne23 : nurseCharliePattern ≠ thirdPartyPattern := by
    intro h
    have h2 := congrFun h 2
    simp [nurseCharliePattern, thirdPartyPattern] at h2
  exact ⟨h12, h23, WKDPattern.not_refines_of_strict h12 hne12,
    WKDPattern.not_refines_of_strict h23 hne23⟩

/-- Concrete disjoint slot partition for two concurrent healthcare departments (`false` owns slots
`{0, 1}`, `true` owns slots `{2, 3}`; `main.tex:201`). -/
def twoDeptPartition : DepartmentPartition Bool 4 where
  slots b := if b then {2, 3} else {0, 1}
  pairwise_disjoint := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne

/-- Concrete concurrent-department commutativity and slot-isolation witness on `twoDeptPartition`.
-/
theorem clinical_disjoint_departments_commute :
    let δA : WKDPattern 5 4 := WKDPattern.single 0 (1 : (ZMod 5)ˣ)
    let δB : WKDPattern 5 4 := WKDPattern.single 2 unitTwoFive
    ((WKDPattern.allWildcard 5 4).specialize δA).specialize δB =
        ((WKDPattern.allWildcard 5 4).specialize δB).specialize δA ∧
      ((WKDPattern.allWildcard 5 4).specialize δA) 2 = (WKDPattern.allWildcard 5 4) 2 := by
  intro δA δB
  have hA : δA.SupportedIn (twoDeptPartition.slots false) := by
    rw [WKDPattern.supportedIn_iff]
    simp only [δA, WKDPattern.fixedSlots_single, twoDeptPartition]
    decide
  have hB : δB.SupportedIn (twoDeptPartition.slots true) := by
    rw [WKDPattern.supportedIn_iff]
    simp only [δB, WKDPattern.fixedSlots_single, twoDeptPartition]
    decide
  exact ⟨twoDeptPartition.specialize_comm (by decide) _ δA δB hA hB,
    twoDeptPartition.slot_isolation (d₁ := false) (d₂ := true) (by decide) _ δA hA
      (by simp [twoDeptPartition])⟩

/-- Concrete overlapping-slot non-commutativity witness on `(ZMod 5)ˣ ∪ {⊥}`. -/
theorem clinical_overlapping_roles_noncomm :
    ∃ δ₁ δ₂ : WKDPattern 5 3,
      ((WKDPattern.allWildcard 5 3).specialize δ₁).specialize δ₂ ≠
        ((WKDPattern.allWildcard 5 3).specialize δ₂).specialize δ₁ :=
  WKDPattern.exists_noncomm_specialize (p := 5) (ℓ := 3) (by decide) (by decide) (by decide)

/-- Concrete expiry-cover and periodic-refresh lifecycle witness matching the clinical validity
windows of `main.tex:181` over a 32-day horizon (`d = 5`):
- Nurse Charlie's 7-day key ring has size `≤ 6`, authorizes day 7, and automatically revokes day 8;
- Doctor Alice's 21-day key ring authorizes day 8;
- Refreshing Nurse Charlie from day 7 to day 14 restores day 8 while keeping day 15 revoked. -/
theorem clinical_expiry_lifecycle_witness :
    let hprime : Nat.Prime 5 := by decide
    let hp : 3 ≤ 5 := by decide
    (expiryCover 5 5 hprime hp (maxValidityDays .nurse)).card ≤ 6 ∧
    (∃ Q ∈ expiryCover 5 5 hprime hp (maxValidityDays .nurse),
      Q.Refines (timePattern 5 5 hprime hp 7)) ∧
    (∀ Q ∈ expiryCover 5 5 hprime hp (maxValidityDays .nurse),
      ¬ Q.Refines (timePattern 5 5 hprime hp 8)) ∧
    (∃ Q ∈ expiryCover 5 5 hprime hp (maxValidityDays .doctor),
      Q.Refines (timePattern 5 5 hprime hp 8)) ∧
    (∃ Q ∈ expiryCover 5 5 hprime hp 14, Q.Refines (timePattern 5 5 hprime hp 8)) ∧
    (∀ Q ∈ expiryCover 5 5 hprime hp 14, ¬ Q.Refines (timePattern 5 5 hprime hp 15)) := by
  intro hprime hp
  refine ⟨card_expiryCover_le 5 5 hprime hp _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [maxValidityDays_nurse,
      exists_expiryCover_refines_iff 5 hprime hp (by decide) (by decide), expire_eq_valid_iff]
  · rw [maxValidityDays_nurse]
    exact not_refines_expiryCover_of_expired 5 hprime hp (by decide) (by decide) (by decide)
  · rw [maxValidityDays_doctor,
      exists_expiryCover_refines_iff 5 hprime hp (by decide) (by decide), expire_eq_valid_iff]
    decide
  · rw [exists_expiryCover_refines_iff 5 hprime hp (by decide) (by decide), expire_eq_valid_iff]
    decide
  · exact not_refines_expiryCover_of_expired 5 hprime hp (by decide) (by decide) (by decide)

/-- Unconditional joint non-vacuity witness for the full SLIE cryptosystem on `slieDemoGroup`
(`q = 5`, 3 clinical role slots + 5 binary-tree time slots = 8 slots): verifies `IBE.Correct`,
end-to-end Doctor-to-Third-Party time-bound decryption of a non-zero message `(4 : ZMod 5)` on day
7 under Doctor Alice's 21-day key ring, and simultaneous non-coverage of day 7 under Third-Party's
expired 2-day key ring. -/
theorem slie_end_to_end_cryptosystem_witness :
    let hp : 3 ≤ slieDemoGroup.q := by decide
    (slieIBE slieDemoGroup 8).Correct ∧
    (∀ keys ∈ (ProbComp.eval (slieSetup slieDemoGroup 8)).support,
      ∃ Q ∈ expiryCover slieDemoGroup.q 5 slieDemoGroup.prime_q hp (maxValidityDays .doctor),
        ∀ sk ∈ (ProbComp.eval
          (slieKeyDer slieDemoGroup 8 keys.2 (doctorAlicePattern.append Q))).support,
          ∀ ct ∈ (ProbComp.eval (slieEncrypt slieDemoGroup 8 keys.1
            (thirdPartyPattern.append (timePattern slieDemoGroup.q 5 slieDemoGroup.prime_q hp 7))
            (4 : ZMod 5))).support,
            slieDecrypt slieDemoGroup 8 sk ct = some (4 : ZMod 5)) ∧
    (∀ Q ∈ expiryCover slieDemoGroup.q 5 slieDemoGroup.prime_q hp (maxValidityDays .thirdParty),
      ¬ (thirdPartyPattern.append Q).Refines
          (thirdPartyPattern.append
            (timePattern slieDemoGroup.q 5 slieDemoGroup.prime_q hp 7))) := by
  intro hp
  have hdoc_tp : doctorAlicePattern.Refines thirdPartyPattern :=
    WKDPattern.refines_trans clinical_hierarchy_strict_delegation.1
      clinical_hierarchy_strict_delegation.2.1
  refine ⟨slieIBE_correct slieDemoGroup 8, ?_, ?_⟩
  · intro keys hkeys
    have hτdoc : maxValidityDays .doctor < 2 ^ 5 := by rw [maxValidityDays_doctor]; decide
    have hval : expire (maxValidityDays .doctor) 7 = .valid := by
      rw [maxValidityDays_doctor, expire_eq_valid_iff]; decide
    obtain ⟨Q, hQ, hdec⟩ := timeBound_slie_decrypt_sound slieDemoGroup (ℓ_role := 3) (d := 5)
      (τ := maxValidityDays .doctor) (t := 7) hp hτdoc (by decide)
      doctorAlicePattern thirdPartyPattern hdoc_tp hval hkeys
    exact ⟨Q, hQ, fun sk hsk ct hct ↦ hdec sk hsk (4 : ZMod 5) ct hct⟩
  · intro Q hQ href
    have htime := (WKDPattern.append_refines_iff.mp href).2
    have hτtp : maxValidityDays .thirdParty < 2 ^ 5 := by
      rw [maxValidityDays_thirdParty]; decide
    have hexp : maxValidityDays .thirdParty < 7 := by
      rw [maxValidityDays_thirdParty]; decide
    exact not_refines_expiryCover_of_expired slieDemoGroup.q slieDemoGroup.prime_q hp
      hτtp (by decide) hexp Q hQ htime

/-- Concrete two-phase adaptive selective-ID WKD-IBE adversary on `slieDemoGroup` (`ℓ = 3`)
committing to `target = ![1, 2, 3]` and issuing 1 Phase-1 wildcard query `(1, 4, ⊥)` and 1 Phase-2
wildcard query `(2, ⊥, ⊥)` (both non-refining of `target`). -/
noncomputable def demoSelectiveAdversary : SelectiveWKDAdversary slieDemoGroup 3 Unit Unit where
  target := ![(1 : (ZMod 5)ˣ), unitTwoFive, unitThreeFive]
  preQueryCount := 1
  postQueryCount := 1
  init _ := pure ()
  preStep _ := pure (![some (1 : (ZMod 5)ˣ), some unitFourFive, none], fun _ ↦ ())
  choose _ := pure (((1 : ZMod 5), (4 : ZMod 5)), ())
  postStep _ _ := pure (![some unitTwoFive, none, none], fun _ ↦ ())
  guess _ ct :=
    let x : ZMod 5 := ct.c0
    pure (decide (x = 4))

/-- Unconditional non-vacuity witness instantiating the DBDH selective-ID security bound
`selectiveWKD_advantage_le_two_mul_dbdh` on `demoSelectiveAdversary`. -/
theorem slie_selective_security_witness :
    selectiveWKDAdvantage slieDemoGroup 3 demoSelectiveAdversary ≤
      2 * dbdhAdvantage slieDemoGroup
        (dbdhDistinguisher slieDemoGroup 3 demoSelectiveAdversary) :=
  selectiveWKD_advantage_le_two_mul_dbdh slieDemoGroup 3 demoSelectiveAdversary

end Papers.arxiv_2510_14708

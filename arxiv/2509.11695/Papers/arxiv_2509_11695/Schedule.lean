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

public import Papers.arxiv_2509_11695.Defs
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# XMSS CA Capacity, Certificate Overlap, CRQC Windows, and Signed Time-Schedule Theorems

This module formalizes the quantitative and structural properties of the XMSS CA architecture
and signed time-schedule from `arXiv:2509.11695` (Sections 3.1, 3.2.1, 3.3.2, and 4;
Figures 2--5).

## Main results

* `xmss16_unscheduled_capacity_eq`, `xmss16_fig4_remaining_capacity_eq`,
  `xmss16_theoretical_lifetime_hours`, `xmss16_theoretical_lifetime_years_approx`,
  `xmss16_scheduled_lifetime_gt_ten_years`: exact XMSS-16 certificate counts (`65535`
  unscheduled, `65534` with initial schedule) and CA lifetime bounds (`≈ 29.925` years,
  exceeding a 10-year CA lifetime; `main.tex:304-308, 461-466, 522, 537-540`).
* `overlapCertValid_unique_of_eq`, `overlapCertValid_seamless_coverage`,
  `overlapCertValid_consecutive_overlap_iff`, `overlapCertValid_at_most_two`: exact
  certificate overlap and seamless-handover guarantees (`main.tex:314-315, 453-459`).
* `crqc_safe_of_ontime_issuance`, `premature_issuance_enlarges_exposure`,
  `premature_issuance_breaks_crqc_safety`, `backward_jump_expired_rejected`: CRQC
  exposure-window security and premature/backward clock-jump effects
  (`main.tex:285-298, 569-573, 704-709`).
* `TimeSchedule.inSlot_iff_indexMatchesTime`, `TimeSchedule.slot_disjoint_of_ne`,
  `TimeSchedule.update_invalidates_prior_cert`, `schedule_update_saves_keys_iff`,
  `schedule_update_saves_at_least_ten_above_threshold`,
  `update_interval_shortening_crqc_safe`: bidirectional slot--index coupling, permanent
  invalidation of prematurely issued certificates after schedule update, key-cost comparison
  against dummy-signature catch-up, and cryptographic agility (`main.tex:507-592, 697-700`).
* `xmss16_smaller_than_mldsa87`, `sphincs256s_gt_ten_times_xmss16`: NIST Category 5
  signature-size comparisons (`fig:dil_benchmark`, `main.tex:795-824`).
-/

public section

namespace Papers.arxiv_2509_11695

/-! ### Section 3.1: XMSS CA Capacity and Theoretical Lifetime -/

/-- With `h = 16` and leaf `0` reserved for the self-signed CA certificate, an XMSS private
key can sign `2 ^ 16 - 1 = 65535` leaf certificates (`main.tex:304-306`). -/
theorem xmss16_unscheduled_capacity_eq :
    unscheduledCertCapacity xmss16Height = 65535 := by
  decide

/-- When leaf `0` signs the CA and leaf `1` signs the initial time-schedule (`startIndex = 2`),
an XMSS tree of height `h` has `2 ^ h - 2` remaining leaf-certificate slots
(`main.tex:537-540`). -/
theorem initial_scheduled_capacity_eq (t₀ Δ h : ℕ) :
    (TimeSchedule.mk t₀ Δ 2 (xmssTotalLeaves h)).remainingCapacity = 2 ^ h - 2 := rfl

/-- The Figure 4 initial schedule (`startIndex = 2`, `maxIndex = 65536`) leaves `65534` leaf
certificates after spending index `0` on the CA and index `1` on the initial schedule
(`main.tex:522, 537-540`). -/
theorem xmss16_fig4_remaining_capacity_eq :
    TimeSchedule.fig4Example.remainingCapacity = 65534 := by
  decide

/-- With `65535` certificates of 4-hour validity each, the theoretical XMSS-16 CA lifetime
equals `262140` hours (`main.tex:307-308`). -/
theorem xmss16_theoretical_lifetime_hours :
    unscheduledCertCapacity xmss16Height * 4 = 262140 := by
  decide

/-- In 365-day years (`8760` hours/year), the theoretical XMSS-16 CA lifetime
`65535 * 4 / 8760` lies in `(29.924, 29.925)` and approximates `29.925` years to within
`10⁻³` (`main.tex:307-308`). -/
theorem xmss16_theoretical_lifetime_years_approx :
    (29924 : ℚ) / 1000 < ((unscheduledCertCapacity xmss16Height * 4 : ℕ) : ℚ) / 8760 ∧
    ((unscheduledCertCapacity xmss16Height * 4 : ℕ) : ℚ) / 8760 < (29925 : ℚ) / 1000 ∧
    |((unscheduledCertCapacity xmss16Height * 4 : ℕ) : ℚ) / 8760 - (29925 : ℚ) / 1000| <
      (1 : ℚ) / 1000 := by
  rw [xmss16_theoretical_lifetime_hours]
  norm_num

/-- Even after reserving leaf `1` for the initial signed time-schedule, the initial XMSS-16
scheduled lifetime (`65534 * 4 = 262136` hours) exceeds three standard 10-year CA lifetimes
minus a 1% margin, and in particular strictly exceeds a 10-year (`87600`-hour) CA lifetime
(`main.tex:461-466`). -/
theorem xmss16_scheduled_lifetime_gt_ten_years :
    10 * 8760 < TimeSchedule.fig4Example.remainingCapacity * 4 := by
  decide

/-- In POSIX seconds, the Figure 4 XMSS-16 schedule's `65534` remaining slots of `14400`
seconds (`240` minutes) each provide `943689600` seconds, strictly exceeding `10` 365-day years
(`315360000` s; `main.tex:461-466, 522`). -/
theorem xmss16_fig4_scheduled_lifetime_seconds_gt_ten_years :
    10 * 365 * 86400 <
      TimeSchedule.fig4Example.remainingCapacity * TimeSchedule.fig4Example.validityTime := by
  decide

/-! ### Section 3.1: Certificate Creation-Interval Overlap and Seamless Handover -/

/-- Validity predicate for the `k`-th leaf certificate when certificates are generated every
`createInterval` time units starting at `t₀` and each remains valid for `validDuration` time
units (`main.tex:314-315, 453-459`). -/
@[expose]
def overlapCertValid (t₀ createInterval validDuration k t : ℕ) : Prop :=
  t₀ + k * createInterval ≤ t ∧ t < t₀ + k * createInterval + validDuration

/-- When the creation interval equals the validity duration `Δ`, at most one leaf
certificate is valid at any timestamp `t` (`main.tex:314-315`). -/
theorem overlapCertValid_unique_of_eq {t₀ Δ k₁ k₂ t : ℕ}
    (h₁ : overlapCertValid t₀ Δ Δ k₁ t) (h₂ : overlapCertValid t₀ Δ Δ k₂ t) :
    k₁ = k₂ := by
  rcases h₁ with ⟨hl₁, hr₁⟩
  rcases h₂ with ⟨hl₂, hr₂⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (k₁ + 1) * Δ ≤ k₂ * Δ := Nat.mul_le_mul_right Δ hlt
    nlinarith
  · have hstep : (k₂ + 1) * Δ ≤ k₁ * Δ := Nat.mul_le_mul_right Δ hgt
    nlinarith

/-- Whenever `0 < createInterval ≤ validDuration`, every timestamp `t ≥ t₀` is covered by at
least one valid certificate, eliminating service gaps (`main.tex:453-458`). -/
theorem overlapCertValid_seamless_coverage {t₀ createInterval validDuration t : ℕ}
    (hc : 0 < createInterval) (hle : createInterval ≤ validDuration) (ht : t₀ ≤ t) :
    ∃ k, overlapCertValid t₀ createInterval validDuration k t := by
  refine ⟨(t - t₀) / createInterval, ?_, ?_⟩
  · have hmul : ((t - t₀) / createInterval) * createInterval ≤ t - t₀ :=
      Nat.div_mul_le_self (t - t₀) createInterval
    omega
  · have hlt : t - t₀ < ((t - t₀) / createInterval) * createInterval + createInterval := by
      have hdiv := Nat.div_add_mod (t - t₀) createInterval
      have hmod := Nat.mod_lt (t - t₀) hc
      rw [Nat.mul_comm] at hdiv
      omega
    omega

/-- Consecutive certificates `k` and `k + 1` are simultaneously valid at timestamp `t` if and
only if `t` lies in the overlap window
`[t₀ + (k + 1) * createInterval, t₀ + k * createInterval + validDuration)`
(`main.tex:456-459`). -/
theorem overlapCertValid_consecutive_overlap_iff {t₀ createInterval validDuration k t : ℕ} :
    (overlapCertValid t₀ createInterval validDuration k t ∧
      overlapCertValid t₀ createInterval validDuration (k + 1) t) ↔
      t₀ + (k + 1) * createInterval ≤ t ∧ t < t₀ + k * createInterval + validDuration := by
  constructor
  · rintro ⟨⟨_, hr₁⟩, ⟨hl₂, _⟩⟩
    exact ⟨hl₂, hr₁⟩
  · rintro ⟨hl, hr⟩
    have hmul : k * createInterval ≤ (k + 1) * createInterval :=
      Nat.mul_le_mul_right createInterval (Nat.le_succ k)
    refine ⟨⟨by omega, hr⟩, ⟨hl, ?_⟩⟩
    have hstep : (k + 1) * createInterval = k * createInterval + createInterval := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The exact duration of the two-certificate overlap window is `validDuration - createInterval`,
which equals `2` minutes for the paper's default parameters (`240` min validity, `238` min
creation interval; `main.tex:456-459`). -/
theorem default_overlap_duration_eq_two :
    defaultValidityMinutes - defaultCreationIntervalMinutes = 2 := by
  decide

/-- In seconds, the default overlap window equals `120` seconds (`2` minutes;
`main.tex:456-459`). -/
theorem default_overlap_duration_seconds_eq :
    defaultValiditySeconds - defaultCreationIntervalSeconds = defaultOverlapMarginSeconds := by
  decide

/-- When `createInterval < validDuration ≤ 2 * createInterval`, any two simultaneously valid
certificates have indices differing by at most `1`, so at most two certificates are valid at
any instant (`main.tex:456-459`). -/
theorem overlapCertValid_at_most_two {t₀ createInterval validDuration k₁ k₂ t : ℕ}
    (hbound : validDuration ≤ 2 * createInterval)
    (h₁ : overlapCertValid t₀ createInterval validDuration k₁ t)
    (h₂ : overlapCertValid t₀ createInterval validDuration k₂ t) :
    k₁ ≤ k₂ + 1 ∧ k₂ ≤ k₁ + 1 := by
  rcases h₁ with ⟨hl₁, hr₁⟩
  rcases h₂ with ⟨hl₂, hr₂⟩
  constructor
  · by_contra hgt
    have hge : k₂ + 2 ≤ k₁ := by omega
    have hmul : (k₂ + 2) * createInterval ≤ k₁ * createInterval :=
      Nat.mul_le_mul_right createInterval hge
    nlinarith
  · by_contra hgt
    have hge : k₁ + 2 ≤ k₂ := by omega
    have hmul : (k₁ + 2) * createInterval ≤ k₂ * createInterval :=
      Nat.mul_le_mul_right createInterval hge
    nlinarith

/-- Unification of `TimeSchedule.InSlotWithOverlap` with `overlapCertValid`: an index `i` is
valid at `t` under `s` with pre-expiry overlap margin `overlapMargin` if and only if
`s.startIndex ≤ i < s.maxIndex` and `(i - s.startIndex)` satisfies `overlapCertValid` with
creation interval `s.creationInterval overlapMargin` and validity `s.validityTime`
(`main.tex:453-459`). -/
theorem TimeSchedule.inSlotWithOverlap_iff_overlapCertValid (s : TimeSchedule)
    (overlapMargin i t : ℕ) :
    s.InSlotWithOverlap overlapMargin i t ↔
      s.startIndex ≤ i ∧ i < s.maxIndex ∧
        overlapCertValid s.creationDate (s.creationInterval overlapMargin) s.validityTime
          (i - s.startIndex) t :=
  by rfl

/-- Seamless coverage on a `TimeSchedule` with overlap margin `overlapMargin < s.validityTime`:
every timestamp `t` in `[s.creationDate, s.creationDate + s.remainingCapacity *
s.creationInterval overlapMargin)` is covered by at least one valid in-bounds XMSS index
(`main.tex:453-458`). -/
theorem TimeSchedule.inSlotWithOverlap_seamless_coverage (s : TimeSchedule) {overlapMargin t : ℕ}
    (hmargin : overlapMargin < s.validityTime) (ht_lo : s.creationDate ≤ t)
    (ht_hi : t < s.creationDate + s.remainingCapacity * s.creationInterval overlapMargin) :
    ∃ i, s.InSlotWithOverlap overlapMargin i t := by
  have hc : 0 < s.creationInterval overlapMargin := by
    rw [TimeSchedule.creationInterval_eq]
    omega
  have hle : s.creationInterval overlapMargin ≤ s.validityTime := Nat.sub_le _ _
  obtain ⟨k, hk⟩ := overlapCertValid_seamless_coverage hc hle ht_lo
  have hk_lt : k < s.remainingCapacity := by
    have hmul : k * s.creationInterval overlapMargin <
        s.remainingCapacity * s.creationInterval overlapMargin := by
      have := hk.1
      omega
    exact (Nat.mul_lt_mul_right hc).mp hmul
  refine ⟨s.startIndex + k, Nat.le_add_right _ _, ?_, ?_⟩
  · rw [TimeSchedule.remainingCapacity_eq] at hk_lt
    omega
  · rw [TimeSchedule.overlapSlotEnd_eq, TimeSchedule.overlapSlotStart_eq, Nat.add_sub_cancel_left]
    exact hk

/-- Under a `TimeSchedule` with pre-expiry overlap margin `2 * overlapMargin ≤ s.validityTime`
(in particular, the paper's `2`-minute overlap on a `240`-minute validity period), at most two
consecutive XMSS leaf certificates are simultaneously valid at any timestamp `t`
(`main.tex:456-459`). -/
theorem TimeSchedule.inSlotWithOverlap_at_most_two (s : TimeSchedule) {overlapMargin i₁ i₂ t : ℕ}
    (hmargin : 2 * overlapMargin ≤ s.validityTime)
    (h₁ : s.InSlotWithOverlap overlapMargin i₁ t)
    (h₂ : s.InSlotWithOverlap overlapMargin i₂ t) :
    i₁ ≤ i₂ + 1 ∧ i₂ ≤ i₁ + 1 := by
  have hbound : s.validityTime ≤ 2 * s.creationInterval overlapMargin := by
    rw [TimeSchedule.creationInterval_eq]
    omega
  have ⟨hk₁, hk₂⟩ := overlapCertValid_at_most_two hbound h₁.2.2 h₂.2.2
  have hs₁ := h₁.1
  have hs₂ := h₂.1
  omega

/-- Even with a nonzero pre-expiry overlap margin, a schedule update signed with `signIdx`
permanently invalidates every prior certificate (`c.xmssIndex < signIdx`) at every timestamp
`t'` (`main.tex:574-582`). -/
theorem TimeSchedule.update_invalidates_prior_cert_withOverlap (s : TimeSchedule)
    {overlapMargin signIdx t Δ' : ℕ} {c : LeafCert} (hprior : c.xmssIndex < signIdx) (t' : ℕ) :
    ¬ (s.update signIdx t Δ').InSlotWithOverlap overlapMargin c.xmssIndex t' := by
  intro hin
  have hstart : (s.update signIdx t Δ').startIndex ≤ c.xmssIndex := hin.1
  rw [s.update_startIndex] at hstart
  omega

/-! ### Section 3.1 & 3.3.2: CRQC Exposure Window Analysis -/

/-- A leaf certificate issued on time (`issueTime = notBefore`) whose validity period is
strictly shorter than the CRQC key-recovery time `crqcBreakTime` is CRQC-safe
(`main.tex:285-298`). -/
theorem crqc_safe_of_ontime_issuance {c : LeafCert} {crqcBreakTime : ℕ}
    (hontime : c.issueTime = c.notBefore) (hshort : c.validityDuration < crqcBreakTime) :
    c.IsCRQCSafe crqcBreakTime := by
  rw [LeafCert.isCRQCSafe_iff, LeafCert.exposureWindow_eq, hontime]
  exact hshort

/-- Issuing a leaf certificate prematurely (`issueTime < notBefore`) enlarges the attacker's
CRQC exposure window by the exact clock-skew margin `notBefore - issueTime`
(`main.tex:569-573, 707-709`). -/
theorem premature_issuance_enlarges_exposure {c : LeafCert}
    (hprem : c.issueTime < c.notBefore) (hord : c.notBefore ≤ c.notAfter) :
    c.exposureWindow = (c.notBefore - c.issueTime) + c.validityDuration ∧
    c.validityDuration < c.exposureWindow := by
  rw [LeafCert.exposureWindow_eq, LeafCert.validityDuration_eq]
  omega

/-- If premature issuance pushes `notAfter - issueTime` to at least `crqcBreakTime`, CRQC
safety fails (`main.tex:569-573, 707-709`). -/
theorem premature_issuance_breaks_crqc_safety {c : LeafCert} {crqcBreakTime : ℕ}
    (hprem : c.issueTime < c.notBefore) (hord : c.notBefore ≤ c.notAfter)
    (hbreak : crqcBreakTime ≤ (c.notBefore - c.issueTime) + c.validityDuration) :
    ¬ c.IsCRQCSafe crqcBreakTime := by
  have ⟨heq, _⟩ := premature_issuance_enlarges_exposure hprem hord
  rw [LeafCert.isCRQCSafe_iff]
  omega

/-- A certificate issued for a past validity slot (`notAfter ≤ t_true`) due to a backward clock
jump is already expired and rejected at every future time `t ≥ t_true`, causing DoS without
opening a CRQC impersonation window (`main.tex:704-706`). -/
theorem backward_jump_expired_rejected {c : LeafCert} {t_true : ℕ}
    (hexp : c.notAfter ≤ t_true) :
    ∀ t, t_true ≤ t → c.IsExpiredAt t ∧ ¬ c.IsValidAt t := by
  intro t ht
  have hexp' : c.IsExpiredAt t := le_trans hexp ht
  exact ⟨hexp', LeafCert.not_isValidAt_of_isExpiredAt hexp'⟩

/-! ### Section 3.2.1: Signed Time-Schedule Bijection, Updates, and Catch-Up Cost -/

namespace TimeSchedule

/-- Exact equivalence between timestamp `t` lying in the validity slot of XMSS index `i`
(`InSlot`) and `i` matching the scheduled index for `t` (`IndexMatchesTime`) whenever
`0 < s.validityTime` (`main.tex:508-514, 534-537`). -/
theorem inSlot_iff_indexMatchesTime (s : TimeSchedule) (hΔ : 0 < s.validityTime) (i t : ℕ) :
    s.InSlot i t ↔ s.IndexMatchesTime i t := by
  rw [s.inSlot_iff, s.indexMatchesTime_iff, s.scheduledIndex_eq, s.slotOfTime_eq,
    s.slotEnd_eq, s.slotStart_eq]
  constructor
  · rintro ⟨hstart, hmax, hlo, hhi⟩
    have ht : s.creationDate ≤ t := le_trans (Nat.le_add_right _ _) hlo
    have hdiv_ge : i - s.startIndex ≤ (t - s.creationDate) / s.validityTime := by
      rw [Nat.le_div_iff_mul_le hΔ]
      omega
    have hdiv_lt : (t - s.creationDate) / s.validityTime < (i - s.startIndex) + 1 := by
      rw [Nat.div_lt_iff_lt_mul hΔ]
      have hstep : (i - s.startIndex + 1) * s.validityTime =
          (i - s.startIndex) * s.validityTime + s.validityTime := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨ht, by omega, hmax⟩
  · rintro ⟨ht, heq, hmax⟩
    have hstart : s.startIndex ≤ i := heq ▸ Nat.le_add_right _ _
    have hsub : i - s.startIndex = (t - s.creationDate) / s.validityTime := by
      rw [heq, Nat.add_sub_cancel_left]
    have hdiv := Nat.div_add_mod (t - s.creationDate) s.validityTime
    have hmod := Nat.mod_lt (t - s.creationDate) hΔ
    rw [Nat.mul_comm] at hdiv
    refine ⟨hstart, hmax, ?_, ?_⟩
    · rw [hsub]
      omega
    · rw [hsub]
      omega

/-- Distinct XMSS indices have disjoint validity slots under any schedule with positive slot
duration (`main.tex:508-510, 534-537`). -/
theorem slot_disjoint_of_ne (s : TimeSchedule) (hΔ : 0 < s.validityTime) {i j t : ℕ}
    (hi : s.InSlot i t) (hj : s.InSlot j t) :
    i = j := by
  rw [s.inSlot_iff_indexMatchesTime hΔ] at hi hj
  exact hi.2.1.trans hj.2.1.symm

/-- Advancing the timestamp by at least one validity interval strictly advances the scheduled
XMSS index (`main.tex:534-537`). -/
theorem scheduledIndex_strict_step (s : TimeSchedule) (hΔ : 0 < s.validityTime) {t₁ t₂ : ℕ}
    (ht₁ : s.creationDate ≤ t₁) (hstep : t₁ + s.validityTime ≤ t₂) :
    s.scheduledIndex t₁ < s.scheduledIndex t₂ := by
  rw [s.scheduledIndex_eq, s.scheduledIndex_eq, s.slotOfTime_eq, s.slotOfTime_eq]
  have hle : (t₁ - s.creationDate) / s.validityTime + 1 ≤
      (t₂ - s.creationDate) / s.validityTime := by
    have hadd : (t₁ - s.creationDate + s.validityTime) / s.validityTime =
        (t₁ - s.creationDate) / s.validityTime + 1 := Nat.add_div_right _ hΔ
    rw [← hadd]
    exact Nat.div_le_div_right (by omega)
  omega

/-- A timestamp `t ≥ s.creationDate` maps to an in-bounds XMSS index `< s.maxIndex` if and
only if `t` precedes `s.horizonEnd` (`main.tex:534-537`). -/
theorem scheduledIndex_lt_maxIndex_iff (s : TimeSchedule) (hΔ : 0 < s.validityTime)
    (hstart : s.startIndex ≤ s.maxIndex) {t : ℕ} (ht : s.creationDate ≤ t) :
    s.scheduledIndex t < s.maxIndex ↔ t < s.horizonEnd := by
  rw [s.scheduledIndex_eq, s.slotOfTime_eq, s.horizonEnd_eq, s.remainingCapacity_eq]
  constructor
  · intro hlt
    have hdiv : (t - s.creationDate) / s.validityTime < s.maxIndex - s.startIndex := by omega
    have hmul : t - s.creationDate < (s.maxIndex - s.startIndex) * s.validityTime :=
      (Nat.div_lt_iff_lt_mul hΔ).mp hdiv
    omega
  · intro hlt
    have hmul : t - s.creationDate < (s.maxIndex - s.startIndex) * s.validityTime := by omega
    have hdiv : (t - s.creationDate) / s.validityTime < s.maxIndex - s.startIndex :=
      (Nat.div_lt_iff_lt_mul hΔ).mpr hmul
    omega

/-- Immediately after a schedule update signed with XMSS index `signIdx` at timestamp `t`, the
next XMSS index `signIdx + 1` matches `t` under the updated schedule (`main.tex:574-578`). -/
theorem update_indexMatchesTime_at_creation (s : TimeSchedule) {signIdx t Δ' : ℕ}
    (hnext : signIdx + 1 < s.maxIndex) :
    (s.update signIdx t Δ').IndexMatchesTime (signIdx + 1) t := by
  refine ⟨le_rfl, ?_, hnext⟩
  exact ((s.update signIdx t Δ').scheduledIndex_creationDate).symm

/-- Every XMSS index `j ≤ signIdx` falls outside all slots of the updated schedule
`s.update signIdx t Δ'` at every timestamp `t'` (`main.tex:574-582`). -/
theorem update_invalidates_prior_index (s : TimeSchedule) {signIdx t Δ' j t' : ℕ}
    (hj : j ≤ signIdx) :
    ¬ (s.update signIdx t Δ').InSlot j t' := by
  intro hin
  have hstart : (s.update signIdx t Δ').startIndex ≤ j := hin.1
  rw [s.update_startIndex] at hstart
  omega

/-- **Premature Certificate Invalidation Theorem** (`main.tex:574-582`): any leaf certificate
`c` signed prior to a schedule update at index `signIdx` (so `c.xmssIndex < signIdx`) is
permanently rejected by the schedule check of `s.update signIdx t Δ'` at every timestamp `t'`,
neutralizing prematurely generated future certificates once peers receive the updated
schedule. -/
theorem update_invalidates_prior_cert (s : TimeSchedule) {signIdx t Δ' : ℕ} {c : LeafCert}
    (hprior : c.xmssIndex < signIdx) (t' : ℕ) :
    ¬ (s.update signIdx t Δ').InSlot c.xmssIndex t' :=
  s.update_invalidates_prior_index (Nat.le_of_lt hprior)

end TimeSchedule

/-- **Dummy-Signature Catch-Up vs. Schedule-Update Key-Space Theorem** (`main.tex:584-588,
697-700`): when XMSS index `i` lags `k` slots behind schedule (`i + k ≤ s.maxIndex`), dummy
catch-up leaves `s.maxIndex - (i + k)` keys while a schedule update leaves
`s.maxIndex - (i + 1)` keys. Thus a schedule update preserves strictly more key space if and
only if `1 < k`, saving exactly `k - 1` OTS leaf keys whenever `1 ≤ k`. -/
theorem schedule_update_saves_keys_iff (s : TimeSchedule) {i k : ℕ}
    (hbound : i + k ≤ s.maxIndex) :
    (s.maxIndex - (i + k) < s.maxIndex - (i + 1) ↔ 1 < k) ∧
    (1 ≤ k → (s.maxIndex - (i + 1)) - (s.maxIndex - (i + k)) = k - 1) := by
  have _ := s.maxIndex
  constructor
  · omega
  · intro hk
    omega

/-- Under the paper's threshold policy (`k > 10` triggers a schedule update, `k ≤ 10` uses
dummy signatures; `main.tex:698-700`), a schedule update always saves at least `10` OTS leaf
keys and strictly preserves more capacity than dummy catch-up. -/
theorem schedule_update_saves_at_least_ten_above_threshold (s : TimeSchedule) {i k : ℕ}
    (hbound : i + k ≤ s.maxIndex) (hthresh : dummyCatchUpThreshold < k) :
    10 ≤ (s.maxIndex - (i + 1)) - (s.maxIndex - (i + k)) ∧
    s.maxIndex - (i + k) < s.maxIndex - (i + 1) := by
  rw [dummyCatchUpThreshold_eq] at hthresh
  have hk : 1 < k := by omega
  have ⟨hiff, hdiff⟩ := schedule_update_saves_keys_iff s hbound
  refine ⟨?_, hiff.mpr hk⟩
  rw [hdiff (by omega)]
  omega

/-- **Cryptographic Agility / Interval-Shortening Theorem** (`main.tex:146-150, 588-591`):
updating the schedule validity interval to `Δ' < crqcBreakTime` ensures that every leaf
certificate issued on time under the updated schedule is CRQC-safe against a stronger CRQC
with key-recovery time `crqcBreakTime`. -/
theorem update_interval_shortening_crqc_safe (s : TimeSchedule) {signIdx t Δ' crqcBreakTime : ℕ}
    (hshort : Δ' < crqcBreakTime) (i : ℕ) (pk : List Bool) :
    let s' := s.update signIdx t Δ'
    (LeafCert.ofSchedule s' i pk (s'.slotStart i)).IsCRQCSafe crqcBreakTime := by
  intro s'
  apply crqc_safe_of_ontime_issuance rfl
  simpa [s'] using hshort

/-! ### Section 4 / Figure 5: Post-Quantum Signature Size Comparisons -/

/-- At NIST Category 5, `XMSS_16` has strictly smaller signature size (`2692` B vs `4627` B)
and strictly smaller combined signature-plus-public-key size (`2760` B vs `7219` B) than
`ML-DSA-87` (`fig:dil_benchmark`, `main.tex:803, 806, 821-822`). -/
theorem xmss16_smaller_than_mldsa87 :
    SigBenchmark.xmss16.nistCategory = SigBenchmark.mldsa87.nistCategory ∧
    SigBenchmark.xmss16.sigBytes < SigBenchmark.mldsa87.sigBytes ∧
    SigBenchmark.xmss16.combinedBytes < SigBenchmark.mldsa87.combinedBytes := by
  decide

/-- At NIST Category 5, `SPHINCS+256s` (primitive for SLH-DSA) exceeds `XMSS_16` by a factor
of strictly more than ten in both signature size (`29792 > 10 * 2692`) and combined size
(`29856 > 10 * 2760`; `fig:dil_benchmark`, `main.tex:806, 811, 822-823`). -/
theorem sphincs256s_gt_ten_times_xmss16 :
    SigBenchmark.xmss16.nistCategory = SigBenchmark.sphincs256s.nistCategory ∧
    10 * SigBenchmark.xmss16.sigBytes < SigBenchmark.sphincs256s.sigBytes ∧
    10 * SigBenchmark.xmss16.combinedBytes < SigBenchmark.sphincs256s.combinedBytes := by
  decide

end Papers.arxiv_2509_11695

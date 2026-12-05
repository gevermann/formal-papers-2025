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

public import Papers.arxiv_2510_14708.Patterns
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Time-Bound Key Expiry, Periodic Refresh, and Binary-Tree WKD-IBE Cover

This module formalizes SLIE's time-bound key expiration predicate (`eq:expire`, `main.tex:172-179`),
clinical role validity durations (`main.tex:181`), periodic key refresh (`eq:refresh`,
`main.tex:183-194`), automatic revocation by non-renewal, and the binary-tree WKD-IBE time-interval
encoding (following JEDI, Kumar et al., USENIX Security 2019, cited as `\cite{intro19}`) that
enforces `t ≤ τ` directly inside the pattern space `(ℤ_p* ∪ {⊥})^d` with at most `d + 1` prefix
patterns.

## Main definitions

- `Papers.arxiv_2510_14708.ExpiryStatus`, `Papers.arxiv_2510_14708.expire`: exact formalization
  of Equation (1) (`eq:expire`, `main.tex:172-179`).
- `Papers.arxiv_2510_14708.HealthcareRole`, `Papers.arxiv_2510_14708.maxValidityDays`: clinical
  role validity upper bounds from `main.tex:181`.
- `Papers.arxiv_2510_14708.TimedKey`, `Papers.arxiv_2510_14708.RefreshTransition`: key lifecycle
  and Equation (2) (`eq:refresh`, `main.tex:183-194`).
- `Papers.arxiv_2510_14708.timePattern`, `Papers.arxiv_2510_14708.expiryCover`: binary-tree
  WKD-IBE encoding of timestamps `t < 2^d` and validity prefixes `[0, τ]` over `(ZMod p)ˣ ∪ {⊥}`
  for prime `p ≥ 3`.

## Main results

- `Papers.arxiv_2510_14708.exists_expiryCover_refines_iff`: exact equivalence between WKD-IBE
  pattern refinement from `expiryCover` and `expire τ t = .valid` (`t ≤ τ`).
- `Papers.arxiv_2510_14708.not_refines_expiryCover_of_expired`: automatic revocation by
  non-renewal for every expired timestamp `τ < t < 2^d`.
- `Papers.arxiv_2510_14708.card_expiryCover_le`: logarithmic key-set size `≤ d + 1`.
- `Papers.arxiv_2510_14708.expiryCover_refresh_extends`: periodic refresh from `τ₀` to `τ₁ > τ₀`
  preserves prior validity and strictly extends coverage to `(τ₀, τ₁]`.
- `Papers.arxiv_2510_14708.timeBoundAccess_iff`: joint role-and-time authorization equivalence on
  concatenated clinical/time WKD-IBE patterns.
-/

public section

namespace Papers.arxiv_2510_14708

/-- Validity outcome of SLIE's time-bound key expiration check (`eq:expire`, `main.tex:172-179`).
-/
inductive ExpiryStatus : Type
  /-- The key is within its validity window (`t ≤ τ`). -/
  | valid
  /-- The key has expired (`t > τ`). -/
  | invalid
  deriving DecidableEq, Repr

/-- Time-bound key expiration predicate (`eq:expire`, `main.tex:172-179`): returns `.valid` if
`currentTime ≤ expiry` and `.invalid` if `currentTime > expiry`. -/
def expire (expiry currentTime : ℕ) : ExpiryStatus :=
  if currentTime ≤ expiry then .valid else .invalid

/-- `expire τ t = .valid` iff `t ≤ τ`. -/
theorem expire_eq_valid_iff {τ t : ℕ} : expire τ t = .valid ↔ t ≤ τ := by
  simp only [expire]
  split_ifs with h <;> simp [h]

/-- `expire τ t = .invalid` iff `τ < t`. -/
theorem expire_eq_invalid_iff {τ t : ℕ} : expire τ t = .invalid ↔ τ < t := by
  simp only [expire]
  split_ifs with h
  · simp [Nat.not_lt.mpr h]
  · simp [Nat.lt_of_not_ge h]

/-- Extending an expiry preserves validity. -/
theorem expire_valid_mono_expiry {τ₀ τ₁ t : ℕ} (hle : τ₀ ≤ τ₁)
    (hvalid : expire τ₀ t = .valid) : expire τ₁ t = .valid :=
  expire_eq_valid_iff.mpr ((expire_eq_valid_iff.mp hvalid).trans hle)

/-- Healthcare staff and portal roles considered in SLIE (`main.tex:147-151`, `main.tex:181`). -/
inductive HealthcareRole : Type
  /-- Attending doctor (`/HC/Data/EHR/full`, validity up to 21 days). -/
  | doctor
  /-- Direct-care nurse (`patient_1/record`, validity 6–7 days). -/
  | nurse
  /-- Third-party contractor (`diagnosis`, validity up to 2 days). -/
  | thirdParty
  /-- Patient family member (1-day portal access). -/
  | family
  deriving DecidableEq, Repr

/-- Maximum recommended validity duration in days for each healthcare role (`main.tex:181`). -/
def maxValidityDays : HealthcareRole → ℕ
  | .doctor => 21
  | .nurse => 7
  | .thirdParty => 2
  | .family => 1

/-- Doctor validity upper bound (`21` days, `main.tex:181`). -/
@[simp] theorem maxValidityDays_doctor : maxValidityDays .doctor = 21 := by
  rfl

/-- Nurse validity upper bound (`7` days, `main.tex:181`). -/
@[simp] theorem maxValidityDays_nurse : maxValidityDays .nurse = 7 := by
  rfl

/-- Third-party contractor validity upper bound (`2` days, `main.tex:181`). -/
@[simp] theorem maxValidityDays_thirdParty : maxValidityDays .thirdParty = 2 := by
  rfl

/-- Family portal validity upper bound (`1` day, `main.tex:181`). -/
@[simp] theorem maxValidityDays_family : maxValidityDays .family = 1 := by
  rfl

/-- Role validity upper bounds are strictly ordered by privilege level (`main.tex:181`). -/
theorem role_validity_strict_order :
    maxValidityDays .family < maxValidityDays .thirdParty ∧
      maxValidityDays .thirdParty < maxValidityDays .nurse ∧
      maxValidityDays .nurse < maxValidityDays .doctor := by
  decide

/-- A private key bundled with its expiry timestamp `τ` (`main.tex:184`). -/
@[ext] structure TimedKey (SK : Type*) where
  /-- The underlying secret key material. -/
  secretKey : SK
  /-- The expiry timestamp `τ`. -/
  expiry : ℕ

/-- Evaluate `eq:expire` directly on a `TimedKey` at time `t`. -/
def TimedKey.status {SK : Type*} (k : TimedKey SK) (t : ℕ) : ExpiryStatus :=
  expire k.expiry t

/-- A periodic key-refresh transition (`eq:refresh`, `main.tex:186-191`) issuing a new key
`after` with strictly extended expiry `after.expiry > before.expiry`. -/
@[ext] structure RefreshTransition (SK : Type*) where
  /-- The key prior to refresh `(SK, τ₀)`. -/
  before : TimedKey SK
  /-- The refreshed key `(SK', τ₁)`. -/
  after : TimedKey SK
  /-- Strict expiry extension `τ₁ > τ₀` (`main.tex:186`). -/
  expiry_lt : before.expiry < after.expiry

/-- Every timestamp valid under the pre-refresh key remains valid after refresh (`eq:refresh`). -/
theorem RefreshTransition.valid_preserved {SK : Type*} (r : RefreshTransition SK) {t : ℕ}
    (h : r.before.status t = .valid) : r.after.status t = .valid :=
  expire_valid_mono_expiry (Nat.le_of_lt r.expiry_lt) h

/-- Every timestamp in `(τ₀, τ₁]` is expired under the old key and valid under the refreshed key. -/
theorem RefreshTransition.strictly_extends {SK : Type*} (r : RefreshTransition SK) {t : ℕ}
    (hlo : r.before.expiry < t) (hhi : t ≤ r.after.expiry) :
    r.before.status t = .invalid ∧ r.after.status t = .valid :=
  ⟨expire_eq_invalid_iff.mpr hlo, expire_eq_valid_iff.mpr hhi⟩

/-- Revocation by non-renewal (`main.tex:193`): without refresh, access is `.invalid` for all
`t > k.expiry`. -/
theorem TimedKey.revoked_of_gt {SK : Type*} (k : TimedKey SK) {t : ℕ} (h : k.expiry < t) :
    k.status t = .invalid :=
  expire_eq_invalid_iff.mpr h

section BinaryTreeCover

variable (p : ℕ)

/-- The element `2` as a unit in `(ZMod p)ˣ` for any prime `p ≥ 3`. -/
noncomputable def twoUnit (hprime : p.Prime) (hp : 3 ≤ p) : (ZMod p)ˣ :=
  let : Fact p.Prime := ⟨hprime⟩
  Units.mk0 (2 : ZMod p) <| by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega

/-- Map a Boolean bit into two distinct units `{1, 2} ⊆ (ZMod p)ˣ` for any prime `p ≥ 3`. -/
noncomputable def bitUnit (hprime : p.Prime) (hp : 3 ≤ p) (b : Bool) : (ZMod p)ˣ :=
  if b then twoUnit p hprime hp else 1

/-- `bitUnit p hprime hp` is injective for every prime `p ≥ 3`. -/
theorem bitUnit_injective (hprime : p.Prime) (hp : 3 ≤ p) :
    Function.Injective (bitUnit p hprime hp) := by
  have : Fact p.Prime := ⟨hprime⟩
  have hne : twoUnit p hprime hp ≠ 1 := by
    intro heq
    have hval : (2 : ZMod p) = 1 := congrArg Units.val heq
    have hsub : (2 : ZMod p) - 1 = 1 := by
      rw [show (2 : ZMod p) = 1 + 1 by norm_num, add_sub_cancel_right]
    rw [hval, sub_self] at hsub
    exact one_ne_zero hsub.symm
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    exact hne (by simpa [bitUnit] using h.symm)
  · exfalso
    exact hne (by simpa [bitUnit] using h)
  · rfl

/-- Binary-tree leaf pattern encoding a timestamp `t < 2^d` into `d` WKD-IBE slots (MSB first). -/
noncomputable def timePattern (d : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) (t : ℕ) : WKDPattern p d :=
  fun j ↦ some (bitUnit p hprime hp (t.testBit (d - 1 - j.val)))

/-- `timePattern` has no wildcard slots. -/
theorem isFull_timePattern (d : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) (t : ℕ) :
    (timePattern p d hprime hp t).IsFull := by
  rw [WKDPattern.isFull_iff]
  intro j
  rfl

/-- Prefix pattern at branching depth `j : Fin d`: matches the top `j` bits of `τ`, forces bit
`d - 1 - j` to `0` (`false`), and leaves all lower bits wildcard (`none`). -/
noncomputable def prefixPattern (d : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) (τ : ℕ) (j : Fin d) :
    WKDPattern p d :=
  fun i ↦
    if i.val < j.val then some (bitUnit p hprime hp (τ.testBit (d - 1 - i.val)))
    else if i = j then some (bitUnit p hprime hp false)
    else none

/-- Canonical binary-tree prefix cover of `[0, τ]` in `(ℤ_p* ∪ {⊥})^d` (JEDI `\cite{intro19}`):
contains the leaf `timePattern τ` together with one wildcard prefix pattern for each `1`-bit of `τ`.
-/
noncomputable def expiryCover (d : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) (τ : ℕ) :
    Finset (WKDPattern p d) := by
  classical
  exact insert (timePattern p d hprime hp τ)
    ((Finset.univ.filter fun j : Fin d ↦ τ.testBit (d - 1 - j.val) = true).image
      (prefixPattern p d hprime hp τ))

private theorem nat_eq_of_testBit_eq_lt {d a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (hbits : ∀ k < d, a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · exact hbits k hk
  · have hdk : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hdk),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hdk)]

private theorem mod_lt_of_testBit_false {a k : ℕ} (h : a.testBit k = false) :
    a % 2 ^ (k + 1) < 2 ^ k := by
  have hdiv : (a / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have hlt2 : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne1 : (a / 2 ^ k) % 2 ≠ 1 := by
      intro h1
      simp [h1] at h
    omega
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hdecomp : a % (2 ^ k * 2) = a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) := Nat.mod_mul
  rw [hpow, hdecomp, hdiv, Nat.mul_zero, Nat.add_zero]
  exact Nat.mod_lt a (Nat.two_pow_pos k)

private theorem le_mod_of_testBit_true {b k : ℕ} (h : b.testBit k = true) :
    2 ^ k ≤ b % 2 ^ (k + 1) := by
  have hdiv : (b / 2 ^ k) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    simpa using h
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hdecomp : b % (2 ^ k * 2) = b % 2 ^ k + 2 ^ k * ((b / 2 ^ k) % 2) := Nat.mod_mul
  rw [hpow, hdecomp, hdiv, Nat.mul_one]
  exact Nat.le_add_left (2 ^ k) (b % 2 ^ k)

private theorem nat_lt_of_msb_diff {d a b k : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (hhi : ∀ m, k < m → m < d → a.testBit m = b.testBit m)
    (ha0 : a.testBit k = false) (hb1 : b.testBit k = true) : a < b := by
  have hdiv_eq : a / 2 ^ (k + 1) = b / 2 ^ (k + 1) := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hlt : r + (k + 1) < d
    · exact hhi (r + (k + 1)) (by omega) hlt
    · have hpow : 2 ^ d ≤ 2 ^ (r + (k + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]
  have ha_mod : a % 2 ^ (k + 1) < 2 ^ k := mod_lt_of_testBit_false ha0
  have hb_mod : 2 ^ k ≤ b % 2 ^ (k + 1) := le_mod_of_testBit_true hb1
  have ha_eq := (Nat.div_add_mod a (2 ^ (k + 1))).symm
  have hb_eq := (Nat.div_add_mod b (2 ^ (k + 1))).symm
  rw [ha_eq, hb_eq, hdiv_eq]
  omega

private theorem exists_msb_diff_of_lt {d a b : ℕ} (hab : a < b) (hb : b < 2 ^ d) :
    ∃ k < d, (∀ m, k < m → m < d → a.testBit m = b.testBit m) ∧
      a.testBit k = false ∧ b.testBit k = true := by
  let S : Finset ℕ := (Finset.range d).filter fun k ↦ a.testBit k ≠ b.testBit k
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have heq : a = b := nat_eq_of_testBit_eq_lt (lt_trans hab hb) hb fun k hk ↦ by
      by_contra hne
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty k hmem
    omega
  let k := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  have hk_lt : k < d := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_ne : a.testBit k ≠ b.testBit k := (Finset.mem_filter.mp hk_mem).2
  have hhi : ∀ m, k < m → m < d → a.testBit m = b.testBit m := by
    intro m hkm hmd
    by_contra hne
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmd, hne⟩
    have hle : m ≤ k := Finset.le_max' S m hm_mem
    omega
  cases ha_k : a.testBit k with
  | false =>
    cases hb_k : b.testBit k with
    | false => exact absurd (ha_k.trans hb_k.symm) hk_ne
    | true => exact ⟨k, hk_lt, hhi, ha_k, hb_k⟩
  | true =>
    cases hb_k : b.testBit k with
    | true => exact absurd (ha_k.trans hb_k.symm) hk_ne
    | false =>
      have hba : b < a :=
        nat_lt_of_msb_diff hb (lt_trans hab hb) (fun m h1 h2 ↦ (hhi m h1 h2).symm) hb_k ha_k
      omega

/-- Exact equivalence between binary-tree WKD-IBE pattern refinement from `expiryCover` and SLIE's
`expire` predicate (`eq:expire`, `main.tex:172-179`): for any prime `p ≥ 3` and timestamps
`t, τ < 2^d`, some prefix key in `expiryCover p d hprime hp τ` refines to
`timePattern p d hprime hp t` if and only if `expire τ t = .valid` (`t ≤ τ`). -/
theorem exists_expiryCover_refines_iff {d τ t : ℕ} (hprime : p.Prime) (hp : 3 ≤ p)
    (hτ : τ < 2 ^ d) (ht : t < 2 ^ d) :
    (∃ Q ∈ expiryCover p d hprime hp τ, Q.Refines (timePattern p d hprime hp t)) ↔
      expire τ t = .valid := by
  classical
  rw [expire_eq_valid_iff]
  constructor
  · rintro ⟨Q, hQ, href⟩
    simp only [expiryCover, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hQ
    rcases hQ with rfl | ⟨j, hj_bit, rfl⟩
    · have hEq : t = τ := nat_eq_of_testBit_eq_lt ht hτ fun k hk ↦ by
        let i : Fin d := ⟨d - 1 - k, by omega⟩
        have hstep :=
          href.apply (i := i) (u := bitUnit p hprime hp (τ.testBit (d - 1 - i.val))) rfl
        simp only [timePattern, Option.some.injEq] at hstep
        have hbit := bitUnit_injective p hprime hp hstep
        have hidx : d - 1 - i.val = k := by simp only [i]; omega
        rw [hidx] at hbit
        exact hbit
      omega
    · have hlt : t < τ := by
        refine nat_lt_of_msb_diff (k := d - 1 - j.val) ht hτ ?_ ?_ hj_bit
        · intro m hkm hmd
          let i : Fin d := ⟨d - 1 - m, by omega⟩
          have hij : i.val < j.val := by simp only [i]; omega
          have hpi : prefixPattern p d hprime hp τ j i =
              some (bitUnit p hprime hp (τ.testBit (d - 1 - i.val))) := by
            simp only [prefixPattern, hij, ↓reduceIte]
          have hstep := href.apply hpi
          simp only [timePattern, Option.some.injEq] at hstep
          have hbit := bitUnit_injective p hprime hp hstep
          have hidx : d - 1 - i.val = m := by simp only [i]; omega
          rw [hidx] at hbit
          exact hbit
        · have hpj : prefixPattern p d hprime hp τ j j = some (bitUnit p hprime hp false) := by
            simp only [prefixPattern, lt_irrefl, ↓reduceIte]
          have hstep := href.apply hpj
          simp only [timePattern, Option.some.injEq] at hstep
          exact bitUnit_injective p hprime hp hstep
      omega
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · refine ⟨timePattern p d hprime hp t, ?_, WKDPattern.refines_refl _⟩
      simp only [expiryCover, Finset.mem_insert, true_or]
    · obtain ⟨k, hk_lt, hhi, ht0, hτ1⟩ := exists_msb_diff_of_lt hlt hτ
      let j : Fin d := ⟨d - 1 - k, by omega⟩
      have hj_idx : d - 1 - j.val = k := by simp only [j]; omega
      refine ⟨prefixPattern p d hprime hp τ j, ?_, ?_⟩
      · simp only [expiryCover, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨j, by rw [hj_idx]; exact hτ1, rfl⟩
      · rw [WKDPattern.refines_iff]
        intro i u hpi
        simp only [prefixPattern] at hpi
        split_ifs at hpi with hij heq
        · simp only [Option.some.injEq] at hpi
          subst hpi
          have hm_gt : k < d - 1 - i.val := by simp only [j] at hij; omega
          have hm_lt : d - 1 - i.val < d := by omega
          simp only [timePattern, hhi (d - 1 - i.val) hm_gt hm_lt]
        · simp only [Option.some.injEq] at hpi
          subst hpi
          subst heq
          simp only [timePattern, hj_idx, ht0]

/-- Automatic revocation by non-renewal (`main.tex:193`): if `τ < t < 2^d`, then no pattern in
`expiryCover p d hprime hp τ` refines to `timePattern p d hprime hp t`. -/
theorem not_refines_expiryCover_of_expired {d τ t : ℕ} (hprime : p.Prime) (hp : 3 ≤ p)
    (hτ : τ < 2 ^ d) (ht : t < 2 ^ d) (hexp : τ < t) :
    ∀ Q ∈ expiryCover p d hprime hp τ, ¬ Q.Refines (timePattern p d hprime hp t) := by
  intro Q hQ href
  have hvalid : expire τ t = .valid :=
    (exists_expiryCover_refines_iff p hprime hp hτ ht).mp ⟨Q, hQ, href⟩
  have hle : t ≤ τ := expire_eq_valid_iff.mp hvalid
  omega

/-- Logarithmic key-set bound: the binary-tree expiry cover for any timestamp `τ` over horizon
`2^d` contains at most `d + 1` WKD-IBE patterns. -/
theorem card_expiryCover_le (d : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) (τ : ℕ) :
    (expiryCover p d hprime hp τ).card ≤ d + 1 := by
  classical
  have h1 : (expiryCover p d hprime hp τ).card ≤
      ((Finset.univ.filter fun j : Fin d ↦ τ.testBit (d - 1 - j.val) = true).image
        (prefixPattern p d hprime hp τ)).card + 1 := by
    simpa only [expiryCover] using Finset.card_insert_le _ _
  have h2 : ((Finset.univ.filter fun j : Fin d ↦ τ.testBit (d - 1 - j.val) = true).image
      (prefixPattern p d hprime hp τ)).card ≤
      (Finset.univ.filter fun j : Fin d ↦ τ.testBit (d - 1 - j.val) = true).card :=
    Finset.card_image_le
  have h3 : (Finset.univ.filter fun j : Fin d ↦ τ.testBit (d - 1 - j.val) = true).card ≤
      (Finset.univ : Finset (Fin d)).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_fin] at h3
  omega

/-- Periodic refresh extension (`eq:refresh`, `main.tex:186-191`): extending expiry from `τ₀` to
`τ₁ > τ₀` preserves coverage of all previously valid timestamps and strictly adds coverage of `τ₁`.
-/
theorem expiryCover_refresh_extends {d τ₀ τ₁ : ℕ} (hprime : p.Prime) (hp : 3 ≤ p)
    (hstep : τ₀ < τ₁) (hτ₁ : τ₁ < 2 ^ d) :
    (∀ t < 2 ^ d,
      (∃ Q ∈ expiryCover p d hprime hp τ₀, Q.Refines (timePattern p d hprime hp t)) →
        ∃ Q ∈ expiryCover p d hprime hp τ₁, Q.Refines (timePattern p d hprime hp t)) ∧
    (∃ Q ∈ expiryCover p d hprime hp τ₁, Q.Refines (timePattern p d hprime hp τ₁)) ∧
    (∀ Q ∈ expiryCover p d hprime hp τ₀, ¬ Q.Refines (timePattern p d hprime hp τ₁)) := by
  have hτ₀ : τ₀ < 2 ^ d := lt_trans hstep hτ₁
  refine ⟨fun t ht hcov ↦ ?_, ?_, not_refines_expiryCover_of_expired p hprime hp hτ₀ hτ₁ hstep⟩
  · rw [exists_expiryCover_refines_iff p hprime hp hτ₁ ht]
    rw [exists_expiryCover_refines_iff p hprime hp hτ₀ ht] at hcov
    exact expire_valid_mono_expiry (Nat.le_of_lt hstep) hcov
  · rw [exists_expiryCover_refines_iff p hprime hp hτ₁ hτ₁, expire_eq_valid_iff]

/-- Joint clinical-role and time-bound authorization equivalence (`main.tex:143-197`,
`main.tex:201`): a concatenated key ring `{R.append Q | Q ∈ expiryCover p d hprime hp τ}` authorizes
a record at `(Rtarget, t)` iff `R.Refines Rtarget` and `expire τ t = .valid`. -/
theorem timeBoundAccess_iff {ℓ d τ t : ℕ} (hprime : p.Prime) (hp : 3 ≤ p) (hτ : τ < 2 ^ d)
    (ht : t < 2 ^ d) (R Rtarget : WKDPattern p ℓ) :
    (∃ Q ∈ expiryCover p d hprime hp τ,
      (R.append Q).Refines (Rtarget.append (timePattern p d hprime hp t))) ↔
      R.Refines Rtarget ∧ expire τ t = .valid := by
  constructor
  · rintro ⟨Q, hQ, href⟩
    rcases WKDPattern.append_refines_iff.mp href with ⟨hR, hT⟩
    exact ⟨hR, (exists_expiryCover_refines_iff p hprime hp hτ ht).mp ⟨Q, hQ, hT⟩⟩
  · rintro ⟨hR, hvalid⟩
    obtain ⟨Q, hQ, hT⟩ := (exists_expiryCover_refines_iff p hprime hp hτ ht).mpr hvalid
    exact ⟨Q, hQ, WKDPattern.append_refines_iff.mpr ⟨hR, hT⟩⟩

end BinaryTreeCover

end Papers.arxiv_2510_14708

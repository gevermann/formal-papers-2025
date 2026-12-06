module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Smaller and More Flexible Cuckoo Filters", arXiv:2505.05847,
   https://arxiv.org/abs/2505.05847. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05847.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Addressing Schemes, Window Reconstruction, and Appendix A Hash Functions

This module proves the addressing and hashing results of Schmitz, Zentgraf, and Rahmann,
*Smaller and More Flexible Cuckoo Filters* (`arXiv:2505.05847`):

## Main results

- `Papers.arxiv_2505_05847.xor_closed_iff_isPowTwo`: bitwise XOR keeps bucket addresses in `[B]`
  for all inputs iff `B` is a power of two (`main.tex:329`, `main.tex:372`).
- `Papers.arxiv_2505_05847.nextPowTwo_bounds` and `nextPowTwo_overhead_sharp`: forcing `B` to be
  a power of two incurs up to a factor-of-2 bucket overhead, approached arbitrarily closely at
  `B_min = 2^m + 1` (`main.tex:104`, `main.tex:148`, `main.tex:373`).
- `Papers.arxiv_2505_05847.grafAlt_involution`: Graf–Lemire symmetric addressing is an involution
  on `ZMod B` for arbitrary `B` (`main.tex:375`).
- `Papers.arxiv_2505_05847.altIndex_involution`, `addMod_ne_self`, `addMod_zero`: asymmetric
  signed-offset addressing works for arbitrary `B ≥ 2` without power-of-two restrictions when
  offsets lie in `{1, ..., B - 1}` (`main.tex:378-381`).
- `Papers.arxiv_2505_05847.window_count_eq`, `adjacent_windows_overlap`,
  `interior_slot_belongs_to_l_windows`, `windowSlot_altWindow_exact`: overlapping window geometry
  and keyless window reconstruction from stored choice and offset bits (`main.tex:304`,
  `main.tex:418-425`, `main.tex:434`).
- `Papers.arxiv_2505_05847.linearHashPow2_preimage_card`, `xorShiftRight_bijective`,
  `evenModHash_balanced`: exact uniformity and balance guarantees for the Appendix A multiplicative
  and XOR-shift hash functions (`main.tex:856-862`).
-/

namespace Papers.arxiv_2505_05847

public section

/-! ### Standard XOR Addressing and Power-of-Two Restriction (§2.2, §3.1) -/

/-- Bitwise XOR addressing is an involution: `(b ⊕ h) ⊕ h = b` (`main.tex:328`). -/
theorem xorAlt_involution (b h : ℕ) : xorAlt (xorAlt b h) h = b := by
  rw [xorAlt_eq, xorAlt_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- On a power-of-two bucket count `2 ^ β`, bitwise XOR stays within `[2 ^ β]`
(`main.tex:329`, `main.tex:372`). -/
theorem xorAlt_lt_pow_two {b h β : ℕ} (hb : b < 2 ^ β) (hh : h < 2 ^ β) :
    xorAlt b h < 2 ^ β :=
  Nat.xor_lt_two_pow hb hh

/-- Bitwise XOR addressing on a power-of-two table `Fin (2 ^ β)` (`main.tex:327-329`,
`main.tex:372`). -/
def xorAltFin {β : ℕ} (b h : Fin (2 ^ β)) : Fin (2 ^ β) :=
  ⟨xorAlt b.val h.val, xorAlt_lt_pow_two b.isLt h.isLt⟩

@[simp] theorem xorAltFin_val {β : ℕ} (b h : Fin (2 ^ β)) :
    (xorAltFin b h).val = xorAlt b.val h.val := by rfl

/-- Bitwise XOR addressing on `Fin (2 ^ β)` is an involution: `(b ⊕ h) ⊕ h = b`
(`main.tex:328`). -/
theorem xorAltFin_involution {β : ℕ} (b h : Fin (2 ^ β)) :
    xorAltFin (xorAltFin b h) h = b := by
  apply Fin.ext
  simp [xorAlt_involution]

/-- Fixing `h : Fin (2 ^ β)`, bitwise XOR addressing `b ↦ b ⊕ h` is a bijection on `Fin (2 ^ β)`
(`main.tex:327-329`). -/
theorem xorAltFin_bijective {β : ℕ} (h : Fin (2 ^ β)) :
    Function.Bijective (fun b : Fin (2 ^ β) ↦ xorAltFin b h) :=
  Function.Involutive.bijective (fun b ↦ xorAltFin_involution b h)

/-- Exact characterization of the standard Cuckoo filter power-of-two restriction: for `B ≥ 1`,
`[B]` is closed under bitwise XOR if and only if `B = 2 ^ β` for some `β`
(`main.tex:329`, `main.tex:372`). -/
theorem xor_closed_iff_isPowTwo {B : ℕ} (hB : 1 ≤ B) :
    (∀ b < B, ∀ h < B, xorAlt b h < B) ↔ ∃ β : ℕ, B = 2 ^ β := by
  constructor
  · intro hclosed
    let β := Nat.log 2 B
    have hle : 2 ^ β ≤ B := Nat.pow_log_le_self 2 (by omega)
    have hlt : B < 2 ^ (β + 1) := Nat.lt_pow_succ_log_self (by decide) B
    by_contra hnot
    have hgt : 2 ^ β < B := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact absurd ⟨β, heq.symm⟩ hnot
      · exact hlt'
    have hpred_lt : 2 ^ β - 1 < B := by omega
    have hxor_lt : xorAlt (2 ^ β) (2 ^ β - 1) < B := hclosed (2 ^ β) hgt (2 ^ β - 1) hpred_lt
    have hxor_eq : xorAlt (2 ^ β) (2 ^ β - 1) = 2 ^ (β + 1) - 1 := by
      rw [xorAlt_eq]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow_sub_one]
      by_cases hi : i < β
      · have hne : β ≠ i := by omega
        have hi' : i < β + 1 := by omega
        simp [hi, hne, hi']
      · by_cases heq : i = β
        · subst heq
          simp
        · have hne : β ≠ i := by omega
          have hnotlt : ¬ (i < β + 1) := by omega
          simp [hi, hne, hnotlt]
    omega
  · rintro ⟨β, rfl⟩ b hb h hh
    exact xorAlt_lt_pow_two hb hh

/-- Rounding a minimum required bucket count `B_min ≥ 1` up to the next power of two `2 ^ clog 2 B`
satisfies `B_min ≤ 2 ^ β < 2 * B_min` and is minimal among powers of two (`main.tex:148`,
`main.tex:373`). -/
theorem nextPowTwo_bounds {B_min : ℕ} (hB : 1 ≤ B_min) :
    let β := Nat.clog 2 B_min
    B_min ≤ 2 ^ β ∧ 2 ^ β < 2 * B_min ∧ ∀ γ, B_min ≤ 2 ^ γ → 2 ^ β ≤ 2 ^ γ := by
  intro β
  refine ⟨Nat.le_pow_clog (by decide) B_min, ?_, ?_⟩
  · rcases eq_or_lt_of_le hB with rfl | hgt
    · simp [β]
    · have hpos : 0 < β := Nat.clog_pos (by decide) hgt
      have hprev : 2 ^ (β - 1) < B_min := by
        by_contra hle
        have hclog_le : β ≤ β - 1 :=
          (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr (not_lt.mp hle)
        omega
      have hpow : 2 ^ β = 2 * 2 ^ (β - 1) := by
        cases hβ : β with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      omega
  · intro γ hγ
    have hle : β ≤ γ := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr hγ
    exact Nat.pow_le_pow_right (by decide) hle

/-- Sharpness of the factor-of-2 power-of-two overhead: for `B_min = 2^m + 1`, the next power of
two is `2^(m + 1)`, with exact overhead ratio `2 - 2 / (2^m + 1)` approaching `2`
(`main.tex:104`, `main.tex:373`). -/
theorem nextPowTwo_overhead_sharp (m : ℕ) :
    Nat.clog 2 (2 ^ m + 1) = m + 1 ∧
      ((2 ^ (m + 1) : ℕ) : ℝ) / ((2 ^ m + 1 : ℕ) : ℝ) =
        2 - 2 / ((2 ^ m : ℝ) + 1) := by
  have hclog : Nat.clog 2 (2 ^ m + 1) = m + 1 := by
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (b := 2) (by decide)]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ]
      omega
    · by_contra hlt
      have hle : Nat.clog 2 (2 ^ m + 1) ≤ m := by omega
      have hle_pow := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mp hle
      omega
  refine ⟨hclog, ?_⟩
  have hden : ((2 ^ m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

/-! ### Graf–Lemire Symmetric Addressing (§3.1) -/

/-- Graf–Lemire addressing `b' = -(b + fp) mod B` is an involution on `ZMod B` for arbitrary `B`
(`main.tex:375`). -/
theorem grafAlt_involution {B : ℕ} (b fp : ZMod B) :
    grafAlt (grafAlt b fp) fp = b := by
  rw [grafAlt_eq, grafAlt_eq]
  ring

/-! ### Asymmetric Signed-Offset Addressing (§3.1) -/

/-- Modular backward shift inverts modular forward shift for all `B` and `δ`
(`main.tex:379-380`). -/
theorem subMod_addMod {B : ℕ} (b : Fin B) (δ : ℕ) : subMod (addMod b δ) δ = b := by
  apply Fin.ext
  simp only [subMod_val, addMod_val]
  have hb : b.val < B := b.isLt
  have hmod : δ % B < B := Nat.mod_lt δ b.pos
  have hred : (b.val + δ) % B = (b.val + δ % B) % B := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [hred]
  by_cases hsum : b.val + δ % B < B
  · rw [Nat.mod_eq_of_lt hsum]
    have heq : b.val + δ % B + (B - δ % B) = b.val + B := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hge : B ≤ b.val + δ % B := by omega
    have hlt2 : b.val + δ % B - B < B := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    have heq : b.val + δ % B - B + (B - δ % B) = b.val := by omega
    rw [heq, Nat.mod_eq_of_lt hb]

/-- Modular forward shift inverts modular backward shift for all `B` and `δ`
(`main.tex:379-380`). -/
theorem addMod_subMod {B : ℕ} (b : Fin B) (δ : ℕ) : addMod (subMod b δ) δ = b := by
  apply Fin.ext
  simp only [addMod_val, subMod_val]
  have hb : b.val < B := b.isLt
  have hmod : δ % B < B := Nat.mod_lt δ b.pos
  have hred : ((b.val + (B - δ % B)) % B + δ) % B =
      ((b.val + (B - δ % B)) % B + δ % B) % B := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hred]
  by_cases hsum : b.val + (B - δ % B) < B
  · rw [Nat.mod_eq_of_lt hsum]
    have heq : b.val + (B - δ % B) + δ % B = b.val + B := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hge : B ≤ b.val + (B - δ % B) := by omega
    have hlt2 : b.val + (B - δ % B) - B < B := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    have heq : b.val + (B - δ % B) - B + δ % B = b.val := by omega
    rw [heq, Nat.mod_eq_of_lt hb]

/-- Modular forward shift `b ↦ (b + δ) mod B` is a bijection on `Fin B`. -/
theorem addMod_bijective {B : ℕ} (δ : ℕ) : Function.Bijective (fun b : Fin B ↦ addMod b δ) := by
  refine ⟨fun a b h ↦ ?_, fun y ↦ ⟨subMod y δ, addMod_subMod y δ⟩⟩
  have := congrArg (fun x ↦ subMod x δ) h
  simpa only [subMod_addMod] using this

/-- Modular backward shift `b ↦ (b - δ) mod B` is a bijection on `Fin B`. -/
theorem subMod_bijective {B : ℕ} (δ : ℕ) : Function.Bijective (fun b : Fin B ↦ subMod b δ) := by
  refine ⟨fun a b h ↦ ?_, fun y ↦ ⟨addMod y δ, subMod_addMod y δ⟩⟩
  have := congrArg (fun x ↦ addMod x δ) h
  simpa only [addMod_subMod] using this

/-- A nonzero offset `0 < δ < B` produces a strictly distinct alternative bucket `b' ≠ b`
(`main.tex:379`). -/
theorem addMod_ne_self {B : ℕ} (b : Fin B) {δ : ℕ} (hpos : 0 < δ) (hlt : δ < B) :
    addMod b δ ≠ b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [addMod_val] at hv
  have hb := b.isLt
  by_cases hsum : b.val + δ < B
  · rw [Nat.mod_eq_of_lt hsum] at hv
    omega
  · have hge : B ≤ b.val + δ := by omega
    have hlt2 : b.val + δ - B < B := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hv
    omega

/-- Backward shift by `0 < δ < B` also produces a strictly distinct bucket. -/
theorem subMod_ne_self {B : ℕ} (b : Fin B) {δ : ℕ} (hpos : 0 < δ) (hlt : δ < B) :
    subMod b δ ≠ b := by
  intro h
  have h' : b = addMod b δ := by
    calc b = addMod (subMod b δ) δ := (addMod_subMod b δ).symm
      _ = addMod b δ := by rw [h]
  exact addMod_ne_self b hpos hlt h'.symm

/-- Formalization note witness (`main.tex:259`, `main.tex:378-379`): offset `δ = 0` yields
`addMod b 0 = b`, violating `b' ≠ b`. Hence the offset codomain must be `{1, ..., B - 1}` rather
than `[B - 1] = {0, ..., B - 2}`. -/
theorem addMod_zero {B : ℕ} (b : Fin B) : addMod b 0 = b := by
  apply Fin.ext
  simp [addMod_val, Nat.mod_eq_of_lt b.isLt]

/-- Flipping `(b, choice)` via `altIndex` and `!choice` is an exact involution for arbitrary `B`
and offset `δ` (`main.tex:379-381`). -/
theorem altIndex_involution {B : ℕ} (b : Fin B) (choice : Bool) (δ : ℕ) :
    altIndex (altIndex b choice δ) (!choice) δ = b := by
  cases choice
  · rw [altIndex_false, Bool.not_false, altIndex_true, subMod_addMod]
  · rw [altIndex_true, Bool.not_true, altIndex_false, addMod_subMod]

/-- The two candidate buckets of any key in a `BucketedHashScheme` are always distinct
(`main.tex:379`). -/
theorem BucketedHashScheme.bucket₂_ne_bucket₁ {U F : Type*} {B : ℕ}
    (h : BucketedHashScheme U B F) (x : U) :
    h.bucket₂ x ≠ h.bucket₁ x := by
  rw [BucketedHashScheme.bucket₂_eq]
  exact addMod_ne_self (h.bucket₁ x) (h.offset_pos (h.fp x)) (h.offset_lt (h.fp x))

/-- Applying `altBucket` to a key's bucket and choice bit recovers its other candidate bucket
(`main.tex:379-381`). -/
theorem BucketedHashScheme.altBucket_bucketOf {U F : Type*} {B : ℕ}
    (h : BucketedHashScheme U B F) (x : U) (c : Bool) :
    h.altBucket (h.bucketOf x c) ⟨c, h.fp x⟩ = h.bucketOf x (!c) := by
  rw [h.altBucket_eq]
  cases c
  · simp [h.bucket₂_eq]
  · simp [h.bucket₂_eq, subMod_addMod]

/-- Double application of `altBucket` with flipped choice bit returns to the starting bucket. -/
theorem BucketedHashScheme.altBucket_involution {U F : Type*} {B : ℕ}
    (h : BucketedHashScheme U B F) (b : Fin B) (e : BucketEntry F) :
    h.altBucket (h.altBucket b e) (BucketedHashScheme.flipEntry e) = b := by
  rw [BucketedHashScheme.altBucket_eq, BucketedHashScheme.altBucket_eq]
  simp only [BucketedHashScheme.flipEntry_choice, BucketedHashScheme.flipEntry_fp]
  exact altIndex_involution b e.choice (h.offset e.fp)

/-- The two candidate windows of any key in a `WindowedHashScheme` are always distinct
(`main.tex:379`, `main.tex:434`). -/
theorem WindowedHashScheme.window₂_ne_window₁ {U F : Type*} {W : ℕ}
    (h : WindowedHashScheme U W F) (x : U) :
    h.window₂ x ≠ h.window₁ x := by
  rw [WindowedHashScheme.window₂_eq]
  exact addMod_ne_self (h.window₁ x) (h.offset_pos (h.fp x)) (h.offset_lt (h.fp x))

/-- Applying `altWindow` to a key's candidate window and choice bit recovers its alternative window
(`main.tex:379-381`, `main.tex:434`). -/
theorem WindowedHashScheme.altWindow_windowOf {U F : Type*} {W : ℕ}
    (h : WindowedHashScheme U W F) (x : U) (c : Bool) :
    h.altWindow (h.windowOf x c) c (h.fp x) = h.windowOf x (!c) := by
  rw [h.altWindow_eq]
  cases c
  · simp [h.window₂_eq]
  · simp [h.window₂_eq, subMod_addMod]

/-- Double application of `altWindow` with flipped choice bit returns to the starting window. -/
theorem WindowedHashScheme.altWindow_involution {U F : Type*} {W : ℕ}
    (h : WindowedHashScheme U W F) (w : Fin W) (c : Bool) (f : F) :
    h.altWindow (h.altWindow w c f) (!c) f = w := by
  rw [WindowedHashScheme.altWindow_eq, WindowedHashScheme.altWindow_eq]
  exact altIndex_involution w c (h.offset f)

/-! ### Overlapping-Window Geometry and Keyless Reconstruction (§2.1, §3.2) -/

/-- A linear array of `s ≥ l ≥ 1` slots contains `W = s - l + 1` overlapping windows of size `l`,
matching `s = W + l - 1` (`main.tex:304`). -/
theorem window_count_eq {s l : ℕ} (hl : 1 ≤ l) (hls : l ≤ s) :
    (s - l + 1) + l - 1 = s := by
  omega

/-- Slot set covered by window `w` in a linear windowed array of `W + l - 1` slots. -/
def windowSlots {W l : ℕ} (w : Fin W) : Finset (Fin (W + l - 1)) :=
  Finset.univ.image fun o : Fin l ↦ windowSlot w o

/-- Each window covers exactly `l` distinct slots. -/
theorem card_windowSlots {W l : ℕ} (w : Fin W) : (windowSlots (l := l) w).card = l := by
  unfold windowSlots
  rw [Finset.card_image_of_injective]
  · simp
  · intro o₁ o₂ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [windowSlot_val] at hv
    omega

/-- Any two adjacent windows `w` and `w + 1` overlap in exactly `l - 1` slots
(`main.tex:304`, `main.tex:418`). -/
theorem adjacent_windows_overlap {W l : ℕ} (hl : 1 ≤ l) (w : Fin W) (hw : w.val + 1 < W) :
    (windowSlots (l := l) w ∩ windowSlots (l := l) ⟨w.val + 1, hw⟩).card = l - 1 := by
  have hmem : ∀ i : Fin (W + l - 1),
      i ∈ windowSlots (l := l) w ∩ windowSlots (l := l) ⟨w.val + 1, hw⟩ ↔
        w.val + 1 ≤ i.val ∧ i.val < w.val + l := by
    intro i
    simp only [Finset.mem_inter, windowSlots, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨o₁, h₁⟩, ⟨o₂, h₂⟩⟩
      have hv₁ := congrArg Fin.val h₁
      have hv₂ := congrArg Fin.val h₂
      simp only [windowSlot_val] at hv₁ hv₂
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨⟨i.val - w.val, by omega⟩, Fin.ext (by simp [windowSlot_val]; omega)⟩,
        ⟨⟨i.val - (w.val + 1), by omega⟩, Fin.ext (by simp [windowSlot_val]; omega)⟩⟩
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (l - 1))))
    (fun i hi ↦ (⟨i.val - (w.val + 1), by
      have h := (hmem i).mp hi
      omega⟩ : Fin (l - 1))) ?_ ?_ ?_).trans (by simp)
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    have h₁ := (hmem i₁).mp hi₁
    have h₂ := (hmem i₂).mp hi₂
    have hv := congrArg Fin.val heq
    dsimp only at hv
    apply Fin.ext
    omega
  · intro k _
    let i : Fin (W + l - 1) := ⟨w.val + 1 + k.val, by omega⟩
    refine ⟨i, (hmem i).mpr ⟨by simp [i], by simp [i]; omega⟩, ?_⟩
    apply Fin.ext
    simp [i]

/-- Every interior slot `i` (`l - 1 ≤ i < W`) belongs to exactly `l` distinct windows
(`main.tex:423`). -/
theorem interior_slot_belongs_to_l_windows {W l : ℕ} (i : Fin (W + l - 1))
    (hlo : l - 1 ≤ i.val) (hhi : i.val < W) :
    (Finset.univ.filter fun w : Fin W ↦ i ∈ windowSlots (l := l) w).card = l := by
  have hmem : ∀ w : Fin W,
      i ∈ windowSlots (l := l) w ↔ w.val ≤ i.val ∧ i.val - w.val < l := by
    intro w
    simp only [windowSlots, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨o, ho⟩
      have hv := congrArg Fin.val ho
      simp only [windowSlot_val] at hv
      omega
    · rintro ⟨hle, hlt⟩
      exact ⟨⟨i.val - w.val, hlt⟩, Fin.ext (by simp [windowSlot_val]; omega)⟩
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin l)))
    (fun w hw ↦ (⟨i.val - w.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ((hmem w).mp hw).2⟩ : Fin l)) ?_ ?_ ?_).trans (by simp)
  · intro w _; exact Finset.mem_univ _
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    have h₁ := (hmem w₁).mp hw₁
    have h₂ := (hmem w₂).mp hw₂
    have hv := congrArg Fin.val heq
    dsimp only at hv
    apply Fin.ext
    omega
  · intro o _
    let w : Fin W := ⟨i.val - o.val, by omega⟩
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
      exact ⟨by simp [w], by simp [w]; omega⟩
    · apply Fin.ext
      simp only [w]
      omega

/-- In a cyclic windowed array with `l ≤ W`, every slot belongs to exactly `l` distinct windows
(`main.tex:419`, `main.tex:423`). -/
theorem cyclic_slot_belongs_to_l_windows {W l : ℕ} (hlW : l ≤ W) (i : Fin W) :
    (Finset.univ.filter fun w : Fin W ↦ ∃ o : Fin l, cyclicSlot w o = i).card = l := by
  have hset :
      (Finset.univ.filter fun w : Fin W ↦ ∃ o : Fin l, cyclicSlot w o = i) =
        Finset.univ.image (fun o : Fin l ↦ subMod i o.val) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨o, ho⟩
      refine ⟨o, ?_⟩
      rw [← ho]
      exact subMod_addMod w o.val
    · rintro ⟨o, rfl⟩
      exact ⟨o, addMod_subMod i o.val⟩
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro o₁ o₂ h
    have hv := congrArg Fin.val h
    simp only [subMod_val] at hv
    have hW : 0 < W := i.pos
    have h1 : o₁.val < W := lt_of_lt_of_le o₁.isLt hlW
    have h2 : o₂.val < W := lt_of_lt_of_le o₂.isLt hlW
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    have hi : i.val < W := i.isLt
    apply Fin.ext
    by_cases hlt1 : i.val + (W - o₁.val) < W <;> by_cases hlt2 : i.val + (W - o₂.val) < W
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      omega
    · have hge2 : W ≤ i.val + (W - o₂.val) := by omega
      have hsub2 : i.val + (W - o₂.val) - W < W := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub2] at hv
      omega
    · have hge1 : W ≤ i.val + (W - o₁.val) := by omega
      have hsub1 : i.val + (W - o₁.val) - W < W := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt hlt2] at hv
      omega
    · have hge1 : W ≤ i.val + (W - o₁.val) := by omega
      have hsub1 : i.val + (W - o₁.val) - W < W := by omega
      have hge2 : W ≤ i.val + (W - o₂.val) := by omega
      have hsub2 : i.val + (W - o₂.val) - W < W := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1,
        Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub2] at hv
      omega

/-- Placing an entry with offset `o` at `windowSlot w o` satisfies the placement validity invariant
and `currentWindow` recovers `w` exactly (`main.tex:423-425`). -/
theorem windowSlot_valid {W l : ℕ} (w : Fin W) (o : Fin l) :
    o.val ≤ (windowSlot w o).val ∧ (windowSlot w o).val - o.val < W := by
  simp only [windowSlot_val]
  exact ⟨Nat.le_add_left o.val w.val, by omega⟩

/-- Keyless current-window reconstruction: `currentWindow` applied to `windowSlot w o` and offset
`o` recovers `w` exactly (`main.tex:423-425`, `main.tex:434`). -/
theorem currentWindow_windowSlot {W l : ℕ} {F : Type*} (w : Fin W) (c : Bool) (o : Fin l) (f : F) :
    WindowedTable.currentWindow (e := (⟨c, o, f⟩ : WindowEntry l F))
      (windowSlot_valid w o) = w := by
  apply Fin.ext
  simp [WindowedTable.currentWindow_val, windowSlot_val]

/-- Keyless alternative-window reconstruction: from slot `windowSlot (h.windowOf x c) o` and stored
entry `⟨c, o, h.fp x⟩` alone (without access to `x`), reconstructing the current window and
applying `altWindow` recovers the exact alternative window `h.windowOf x (!c)`
(`main.tex:423-425`, `main.tex:434`). -/
theorem windowSlot_altWindow_exact {U F : Type*} {W l : ℕ}
    (h : WindowedHashScheme U W F) (x : U) (c : Bool) (o : Fin l) :
    h.altWindow (WindowedTable.currentWindow (e := (⟨c, o, h.fp x⟩ : WindowEntry l F))
      (windowSlot_valid (h.windowOf x c) o)) c (h.fp x) = h.windowOf x (!c) := by
  rw [currentWindow_windowSlot]
  exact h.altWindow_windowOf x c

/-! ### Appendix A Hash Functions (`main.tex:853-862`) -/

/-- Power-of-two multiplicative MSB hash on `u`-bit unsigned integers:
`x ↦ (a * x) >> (u - m)` for modulus `b = 2^m` (`main.tex:860`). -/
@[expose] def linearHashPow2 (u m : ℕ) (a x : BitVec u) : BitVec u :=
  (a * x) >>> (u - m)

/-- Right XOR-shift mixing map `y ↦ y ⊕ (y >> q)` on `u`-bit unsigned integers
(`main.tex:861`). -/
@[expose] def xorShiftRight (u q : ℕ) (y : BitVec u) : BitVec u :=
  y ^^^ (y >>> q)

/-- Even non-power-of-two multiplicative XOR-shift hash on `u`-bit unsigned integers:
`x ↦ ((a * x) ⊕ ((a * x) >> q)) mod b` (`main.tex:861`). -/
@[expose] def evenModHash (u q b : ℕ) (a x : BitVec u) : ℕ :=
  (xorShiftRight u q (a * x)).toNat % b

/-- Multiplying by an odd constant `a` is a bijection on `BitVec u` (`main.tex:857-858`). -/
theorem mul_bitvec_bijective_of_odd {u : ℕ} {a : BitVec u} (ha : Odd a.toNat) :
    Function.Bijective (fun x : BitVec u ↦ a * x) := by
  have _ : Finite (BitVec u) := Finite.of_equiv (Fin (2 ^ u)) BitVec.equivFin.symm.toEquiv
  have hcop : Nat.Coprime a.toNat (2 ^ u) :=
    Nat.Coprime.pow_right u (Nat.coprime_two_right.mpr ha)
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  have hmod : (a.toNat * x.toNat) % 2 ^ u = (a.toNat * y.toNat) % 2 ^ u := by
    have hv := congrArg BitVec.toNat hxy
    simpa [BitVec.toNat_mul] using hv
  have hcong : a.toNat * x.toNat ≡ a.toNat * y.toNat [MOD 2 ^ u] := hmod
  have hcancel : x.toNat ≡ y.toNat [MOD 2 ^ u] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
  apply BitVec.eq_of_toNat_eq
  simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hcancel

/-- For `m ≤ u`, the MSB hash `(a * x) >> (u - m)` already takes values strictly below `2^m`,
making the outer `% 2^m` redundant (`main.tex:860`). -/
theorem linearHashPow2_lt {u m : ℕ} (hm : m ≤ u) (a x : BitVec u) :
    (linearHashPow2 u m a x).toNat < 2 ^ m := by
  simp only [linearHashPow2, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt : (a * x).toNat < 2 ^ u := (a * x).isLt
  have hpow : 2 ^ u = 2 ^ m * 2 ^ (u - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (u - m))]
  simpa [hpow, mul_comm] using hlt

/-- Exact uniformity of the power-of-two MSB hash (`main.tex:860`): for `m ≤ u` and odd multiplier
`a`, every output bucket `y ∈ [2^m]` has exact preimage size `2^(u - m)` over `u`-bit keys. -/
theorem linearHashPow2_preimage_card {u m : ℕ} (hm : m ≤ u) {a : BitVec u} (ha : Odd a.toNat)
    (y : Fin (2 ^ m)) :
    (Finset.univ.filter fun x : Fin (2 ^ u) ↦
      (linearHashPow2 u m a (BitVec.ofFin x)).toNat = y.val).card = 2 ^ (u - m) := by
  have hbij := mul_bitvec_bijective_of_odd ha
  let e : Fin (2 ^ u) ≃ Fin (2 ^ u) :=
    BitVec.equivFin.symm.toEquiv.trans ((Equiv.ofBijective _ hbij).trans BitVec.equivFin.toEquiv)
  have he_apply : ∀ x : Fin (2 ^ u), BitVec.ofFin (e x) = a * BitVec.ofFin x := by
    intro x
    change BitVec.ofFin (BitVec.toFin (a * BitVec.ofFin x)) = a * BitVec.ofFin x
    exact BitVec.ofFin_toFin _
  have hstep1 :
      (Finset.univ.filter fun x : Fin (2 ^ u) ↦
        (linearHashPow2 u m a (BitVec.ofFin x)).toNat = y.val).card =
      (Finset.univ.filter fun z : Fin (2 ^ u) ↦ z.val / 2 ^ (u - m) = y.val).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hval : (e x).val = (a * BitVec.ofFin x).toNat := by
        have := congrArg BitVec.toNat (he_apply x)
        simpa using this
      rw [hval]
      simpa [linearHashPow2, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hmul : a * BitVec.ofFin (e.symm z) = BitVec.ofFin z := by
        rw [← he_apply (e.symm z), e.apply_symm_apply]
      rw [linearHashPow2, hmul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofFin]
      exact hz
  rw [hstep1]
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (2 ^ (u - m)))))
    (fun z _ ↦ (⟨z.val % 2 ^ (u - m),
      Nat.mod_lt _ (Nat.two_pow_pos (u - m))⟩ : Fin (2 ^ (u - m)))) ?_ ?_ ?_).trans (by simp)
  · intro z _
    exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    have hmod := congrArg Fin.val heq
    simp only at hmod
    apply Fin.ext
    have h1 := Nat.div_add_mod z₁.val (2 ^ (u - m))
    have h2 := Nat.div_add_mod z₂.val (2 ^ (u - m))
    rw [hz₁] at h1
    rw [hz₂] at h2
    omega
  · intro r _
    have hpow : 2 ^ u = 2 ^ m * 2 ^ (u - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have hval_lt : y.val * 2 ^ (u - m) + r.val < 2 ^ u := by
      have hy : y.val + 1 ≤ 2 ^ m := y.isLt
      have hr : r.val < 2 ^ (u - m) := r.isLt
      calc y.val * 2 ^ (u - m) + r.val
          < y.val * 2 ^ (u - m) + 2 ^ (u - m) := Nat.add_lt_add_left hr _
        _ = (y.val + 1) * 2 ^ (u - m) := by ring
        _ ≤ 2 ^ m * 2 ^ (u - m) := Nat.mul_le_mul_right _ hy
        _ = 2 ^ u := hpow.symm
    let z : Fin (2 ^ u) := ⟨y.val * 2 ^ (u - m) + r.val, hval_lt⟩
    refine ⟨z, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
      rw [mul_comm y.val, Nat.mul_add_div (Nat.two_pow_pos (u - m)),
        Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    · apply Fin.ext
      simp only [z]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- When `u ≤ 2 * q` (in particular for even `u` and `q = u / 2`, such as `u = 64, q = 32`), the
right XOR-shift `y ↦ y ⊕ (y >> q)` is an involution (`main.tex:861`). -/
theorem xorShiftRight_involutive {u q : ℕ} (hq : u ≤ 2 * q) (y : BitVec u) :
    xorShiftRight u q (xorShiftRight u q y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [xorShiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hge : u ≤ q + (q + i) := by omega
  have hfalse : y.getLsbD (q + (q + i)) = false := BitVec.getLsbD_of_ge y (q + (q + i)) hge
  rw [hfalse]
  cases y.getLsbD i <;> cases y.getLsbD (q + i) <;> rfl

/-- For every shift `q ≥ 1`, the XOR-shift mixing map `y ↦ y ⊕ (y >> q)` is a bijection on
`BitVec u` (`main.tex:861`). -/
theorem xorShiftRight_bijective {u q : ℕ} (hq : 1 ≤ q) :
    Function.Bijective (xorShiftRight u q) := by
  have _ : Finite (BitVec u) := Finite.of_equiv (Fin (2 ^ u)) BitVec.equivFin.symm.toEquiv
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  apply BitVec.eq_of_getLsbD_eq
  suffices hbit : ∀ d (i : ℕ), u - i ≤ d → x.getLsbD i = y.getLsbD i by
    intro i _
    exact hbit u i (Nat.sub_le u i)
  intro d
  induction d with
  | zero =>
    intro i hi
    have hge : u ≤ i := by omega
    rw [BitVec.getLsbD_of_ge x i hge, BitVec.getLsbD_of_ge y i hge]
  | succ d ih =>
    intro i hi
    by_cases hge : u ≤ i
    · rw [BitVec.getLsbD_of_ge x i hge, BitVec.getLsbD_of_ge y i hge]
    · have hiq : u - (q + i) ≤ d := by omega
      have hhigh : x.getLsbD (q + i) = y.getLsbD (q + i) := ih (q + i) hiq
      have hx_eq := congrArg (fun v : BitVec u ↦ v.getLsbD i) hxy
      simp only [xorShiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight] at hx_eq
      rw [hhigh] at hx_eq
      cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> cases hz : y.getLsbD (q + i) <;>
        simp_all

/-- Exact balance of the Appendix A even-modulus hash (`main.tex:861`): for any `q ≥ 1`, `b ≥ 1`,
and odd `a`, every residue `r ∈ [b]` has preimage count either `⌊2^u / b⌋` or `⌊2^u / b⌋ + 1`. -/
theorem evenModHash_balanced {u q b : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) {a : BitVec u}
    (ha : Odd a.toNat) (r : Fin b) :
    let c := (Finset.univ.filter fun x : Fin (2 ^ u) ↦
      evenModHash u q b a (BitVec.ofFin x) = r.val).card
    c = 2 ^ u / b ∨ c = 2 ^ u / b + 1 := by
  intro c
  have hbij : Function.Bijective (fun x : BitVec u ↦ xorShiftRight u q (a * x)) :=
    (xorShiftRight_bijective hq).comp (mul_bitvec_bijective_of_odd ha)
  let e : Fin (2 ^ u) ≃ Fin (2 ^ u) :=
    BitVec.equivFin.symm.toEquiv.trans ((Equiv.ofBijective _ hbij).trans BitVec.equivFin.toEquiv)
  have he_apply : ∀ x : Fin (2 ^ u), BitVec.ofFin (e x) = xorShiftRight u q (a * BitVec.ofFin x) :=
    fun x ↦ BitVec.ofFin_toFin _
  have hc_eq : c = (Finset.univ.filter fun z : Fin (2 ^ u) ↦ z.val % b = r.val).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hval : (e x).val = (xorShiftRight u q (a * BitVec.ofFin x)).toNat := by
        have := congrArg BitVec.toNat (he_apply x)
        simpa using this
      rw [hval]
      exact hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hval : xorShiftRight u q (a * BitVec.ofFin (e.symm z)) = BitVec.ofFin z := by
        rw [← he_apply (e.symm z), e.apply_symm_apply]
      rw [evenModHash, hval, BitVec.toNat_ofFin]
      exact hz
  have hcount (m : ℕ) (hm : m = 2 ^ u / b + (if r.val < 2 ^ u % b then 1 else 0)) :
      (Finset.univ.filter fun z : Fin (2 ^ u) ↦ z.val % b = r.val).card = m := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
      (fun z hz ↦ (⟨z.val / b, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hzlt : z.val < 2 ^ u := z.isLt
        have hdiv := Nat.div_add_mod (2 ^ u) b
        have hzdiv := Nat.div_add_mod z.val b
        rw [hz] at hzdiv
        split_ifs at hm with hrem
        · subst hm
          by_contra hge
          have h1 : b * (2 ^ u / b + 1) ≤ b * (z.val / b) := Nat.mul_le_mul_left b (by omega)
          rw [Nat.mul_add, Nat.mul_one] at h1
          have h2 : 2 ^ u % b < b := Nat.mod_lt _ (by omega)
          omega
        · subst hm
          by_contra hge
          have h1 : b * (2 ^ u / b) ≤ b * (z.val / b) := Nat.mul_le_mul_left b (by omega)
          omega⟩ : Fin m)) ?_ ?_ ?_).trans (by simp)
    · intro z _; exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      have hqeq := congrArg Fin.val heq
      simp only at hqeq
      apply Fin.ext
      have h1 := Nat.div_add_mod z₁.val b
      have h2 := Nat.div_add_mod z₂.val b
      rw [hz₁, hqeq] at h1
      rw [hz₂] at h2
      omega
    · intro k _
      have hk : k.val < m := k.isLt
      have hdiv := Nat.div_add_mod (2 ^ u) b
      have hval_lt : b * k.val + r.val < 2 ^ u := by
        split_ifs at hm with hrem
        · subst hm
          have h1 : b * k.val ≤ b * (2 ^ u / b) := Nat.mul_le_mul_left b (by omega)
          omega
        · subst hm
          have h1 : b * (k.val + 1) ≤ b * (2 ^ u / b) := Nat.mul_le_mul_left b (by omega)
          have hr : r.val < b := r.isLt
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega
      let z : Fin (2 ^ u) := ⟨b * k.val + r.val, hval_lt⟩
      refine ⟨z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      · apply Fin.ext
        simp only [z]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  rw [hc_eq, hcount _ rfl]
  split_ifs <;> simp

end

end Papers.arxiv_2505_05847

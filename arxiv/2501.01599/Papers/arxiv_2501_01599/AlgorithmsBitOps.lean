module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryNat
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Time- and Auxiliary-Space-Bounded Multi-Stack Turing Machine & Bit-List Primitives

This module defines the multi-stack time- and auxiliary-space-bounded halting predicate
`TM2OutputsInTimeAndAuxSpace` on `Turing.FinTM2`, step-iteration invariants
(`iterate_step_while`, `iterate_step_seq`, `outputsInTimeAndAuxSpace_of_halt`), and LSB-first
binary bit-list operations (`incBits`, `tzBits`, `onesBits`, `cmpBitsAux`, `subBitsAux`,
`divMsbAux`, `mulLsbAux`) with amortized carry telescoping (`sum_tzBits_iterate_incBits`).
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-! ### Section 1: Time- and Auxiliary-Space-Bounded `Turing.FinTM2` Halting -/

/-- Sum of lengths of all non-input stacks (`k ≠ tm.k₀`) in configuration `c`. -/
def auxSpaceOf {tm : FinTM2} (c : tm.Cfg) : ℕ :=
  let _ := tm.kFin
  (Finset.univ.filter (· ≠ tm.k₀)).sum (fun k ↦ (c.stk k).length)

/-- Auxiliary non-input stack space bound at step `t` of running `tm : Turing.FinTM2` on
input `L`: if step `t` has not yet halted prior to step `t` (`(flip bind tm.step)^[t]`
yields `some c`), then the sum of lengths of all stacks `k ≠ tm.k₀` is at most `S`. -/
def TM2AuxSpaceAt (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (t S : ℕ) : Prop :=
  ∀ c : tm.Cfg, (flip bind tm.step)^[t] (some (initList tm L)) = some c →
    auxSpaceOf c ≤ S

/-- Multi-stack Turing machine halting with simultaneous step budget `T`
(`Nonempty (Turing.TM2OutputsInTime tm L L' T)`) and per-step auxiliary stack space budget `S`
across all non-input stacks `k ≠ tm.k₀`. -/
def TM2OutputsInTimeAndAuxSpace (tm : FinTM2)
    (L : List (tm.Γ tm.k₀)) (L' : Option (List (tm.Γ tm.k₁))) (T S : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime tm L L' T) ∧ ∀ t : ℕ, TM2AuxSpaceAt tm L t S

theorem tm2OutputsInTimeAndAuxSpace_mono {tm : FinTM2}
    {L : List (tm.Γ tm.k₀)} {L' : Option (List (tm.Γ tm.k₁))} {T₁ T₂ S₁ S₂ : ℕ}
    (h : TM2OutputsInTimeAndAuxSpace tm L L' T₁ S₁) (hT : T₁ ≤ T₂) (hS : S₁ ≤ S₂) :
    TM2OutputsInTimeAndAuxSpace tm L L' T₂ S₂ :=
  ⟨⟨h.1.some.mono hT⟩, fun t c hc ↦ (h.2 t c hc).trans hS⟩

private lemma iterate_bind_none_tm2 {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_step_some {tm : FinTM2} (n : ℕ) {c c' : tm.Cfg}
    (h : tm.step c = some c') :
    (flip bind tm.step)^[n + 1] (some c) = (flip bind tm.step)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind tm.step)^[n] (tm.step c) = _; rw [h]

lemma iterate_step_while {tm : FinTM2} {P Q : tm.Cfg → Prop} {meas : tm.Cfg → ℕ} {S : ℕ}
    (hSpaceP : ∀ c, P c → auxSpaceOf c ≤ S) (hSpaceQ : ∀ c, Q c → auxSpaceOf c ≤ S)
    (hStep : ∀ c, P c →
      (∃ c', tm.step c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', tm.step c = some c' ∧ Q c')) :
    ∀ c, P c →
      ∃ k ≤ meas c + 1, ∃ c',
        (flip bind tm.step)^[k] (some c) = some c' ∧ Q c' ∧
        (∀ t ≤ k, ∀ c_t, (flip bind tm.step)^[t] (some c) = some c_t → auxSpaceOf c_t ≤ S) := by
  intro c hc
  induction hmeas : meas c using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    subst hmeas
    rcases hStep c hc with ⟨c', hst, hc', hlt⟩ | ⟨c', hst, hq⟩
    · obtain ⟨k, hk, c'', hev, hq'', hsp⟩ := ih (meas c') hlt c' hc' rfl
      refine ⟨k + 1, by omega, c'', by rw [iterate_step_some k hst, hev], hq'',
        fun t ht c_t hct ↦ ?_⟩
      cases t with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hct
        subst hct; exact hSpaceP c hc
      | succ t' =>
        rw [iterate_step_some t' hst] at hct; exact hsp t' (Nat.le_of_succ_le_succ ht) c_t hct
    · refine ⟨1, by omega, c', by rw [Function.iterate_one]; exact hst, hq, fun t ht c_t hct ↦ ?_⟩
      rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
      · simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hct
        subst hct; exact hSpaceP c hc
      · rw [Function.iterate_one] at hct
        have hst' : (flip bind tm.step) (some c) = some c' := hst
        have heq : c_t = c' := Option.some.inj (hct.symm.trans hst')
        subst heq; exact hSpaceQ _ hq

lemma iterate_step_seq {tm : FinTM2} {c₀ c₁ c₂ : tm.Cfg} {k₁ k₂ S₁ S₂ : ℕ}
    (h₁ : (flip bind tm.step)^[k₁] (some c₀) = some c₁)
    (hsp₁ : ∀ t ≤ k₁, ∀ c_t, (flip bind tm.step)^[t] (some c₀) = some c_t → auxSpaceOf c_t ≤ S₁)
    (h₂ : (flip bind tm.step)^[k₂] (some c₁) = some c₂)
    (hsp₂ : ∀ t ≤ k₂, ∀ c_t, (flip bind tm.step)^[t] (some c₁) = some c_t → auxSpaceOf c_t ≤ S₂) :
    (flip bind tm.step)^[k₁ + k₂] (some c₀) = some c₂ ∧
      (∀ t ≤ k₁ + k₂, ∀ c_t, (flip bind tm.step)^[t] (some c₀) = some c_t →
        auxSpaceOf c_t ≤ max S₁ S₂) := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h₁, h₂], fun t ht c_t hct ↦ ?_⟩
  by_cases ht1 : t ≤ k₁
  · exact (hsp₁ t ht1 c_t hct).trans (le_max_left _ _)
  · obtain ⟨d, rfl⟩ : ∃ d, t = k₁ + d := ⟨t - k₁, by omega⟩
    rw [add_comm k₁ d, Function.iterate_add_apply, h₁] at hct
    exact (hsp₂ d (by omega) c_t hct).trans (le_max_right _ _)

lemma outputsInTimeAndAuxSpace_of_halt {tm : FinTM2}
    {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {steps T S : ℕ}
    (hsteps : steps ≤ T)
    (heval : (flip bind tm.step)^[steps] (some (initList tm L)) = some (haltList tm L'))
    (hsp : ∀ t ≤ steps, ∀ c_t,
      (flip bind tm.step)^[t] (some (initList tm L)) = some c_t → auxSpaceOf c_t ≤ S) :
    TM2OutputsInTimeAndAuxSpace tm L (some L') T S := by
  refine ⟨⟨⟨⟨steps, heval⟩, hsteps⟩⟩, fun t c hc ↦ ?_⟩
  by_cases ht : t ≤ steps
  · exact hsp t ht c hc
  · obtain ⟨d, rfl⟩ : ∃ d, t = steps + (d + 1) := ⟨t - steps - 1, by omega⟩
    rw [add_comm steps (d + 1), Function.iterate_add_apply, heval, Function.iterate_succ_apply]
      at hc
    change (flip bind tm.step)^[d] (tm.step (haltList tm L')) = some c at hc
    have hnone : tm.step (haltList tm L') = none := rfl
    rw [hnone, iterate_bind_none_tm2] at hc; cases hc

/-! ### Section 2: LSB-First Bit-List Arithmetic & Amortized Carry Telescoping -/

/-- Increment an LSB-first Boolean bit list by `1`. -/
def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

theorem incBits_nil : incBits [] = [true] := rfl
theorem incBits_cons_false (bs : List Bool) : incBits (false :: bs) = true :: bs := rfl
theorem incBits_cons_true (bs : List Bool) : incBits (true :: bs) = false :: incBits bs := rfl

/-- Number of leading `true` bits (trailing `1`s in binary) of an LSB-first bit list. -/
def tzBits : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: bs => tzBits bs + 1

theorem tzBits_nil : tzBits [] = 0 := rfl
theorem tzBits_cons_false (bs : List Bool) : tzBits (false :: bs) = 0 := rfl
theorem tzBits_cons_true (bs : List Bool) : tzBits (true :: bs) = tzBits bs + 1 := rfl

/-- Number of `true` bits (Hamming weight) of a bit list. -/
def onesBits (L : List Bool) : ℕ := L.count true

theorem onesBits_def (L : List Bool) : onesBits L = L.count true := rfl

@[simp] theorem natOfBits_incBits (L : List Bool) :
    natOfBits (incBits L) = natOfBits L + 1 := by
  induction L with
  | nil => simp [incBits]
  | cons b bs ih => cases b <;> simp [incBits, ih] <;> omega

private lemma encodeBinaryNat_eq_cons' (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

theorem incBits_encodeBinaryNat (n : ℕ) :
    incBits (encodeBinaryNat n) = encodeBinaryNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [incBits, encodeBinaryNat_eq_cons' 1 (by decide)]
    · rw [encodeBinaryNat_eq_cons' n hn]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk0 : k ≠ 0 := by omega
        rw [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
        simp only [zero_ne_one, decide_false, incBits]
        rw [encodeBinaryNat_eq_cons' (2 * k + 1) (by omega),
          show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
        rfl
      · rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
        simp only [decide_true, incBits, ih k (by omega)]
        rw [encodeBinaryNat_eq_cons' (2 * k + 2) (by omega),
          show (2 * k + 2) % 2 = 0 by omega, show (2 * k + 2) / 2 = k + 1 by omega]
        rfl

theorem length_incBits_le (L : List Bool) : (incBits L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [incBits]
  | cons b _ _ => cases b <;> simp [incBits]; omega

theorem length_encodeBinaryNat_le (n : ℕ) : (encodeBinaryNat n).length ≤ Nat.log2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons' n hn, List.length_cons]
      rcases eq_or_ne (n / 2) 0 with hdiv | hdiv
      · have hn1 : n = 1 := by omega
        subst hn1; simp
      · have hlog : Nat.log2 (n / 2) + 1 = Nat.log2 n := by
          rw [Nat.log2_def n]; simp [show 2 ≤ n by omega]
        have := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)); omega

private lemma two_pow_log2_le {a : ℕ} (ha : a ≠ 0) : 2 ^ Nat.log2 a ≤ a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha2 : a < 2
    · have ha1 : a = 1 := by omega
      subst ha1; simp
    · have hlog : Nat.log2 a = Nat.log2 (a / 2) + 1 := by
        rw [Nat.log2_def a]; simp [show 2 ≤ a by omega]
      rw [hlog, pow_succ']
      have := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (by omega); omega

private lemma log2_le_of_le {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((two_pow_log2_le ha).trans hab)

theorem length_encodeBinaryNat_le_of_le {k m : ℕ} (hkm : k ≤ m) :
    (encodeBinaryNat k).length ≤ Nat.log2 m + 1 :=
  (length_encodeBinaryNat_le k).trans (Nat.add_le_add_right (log2_le_of_le hkm) 1)

theorem log2_succ_le (m : ℕ) : Nat.log2 (m + 1) ≤ Nat.log2 m + 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact (log2_le_of_le (by omega)).trans_eq (Nat.log2_two_mul hm)

theorem log2_le_self (m : ℕ) : Nat.log2 m ≤ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact Nat.le_of_lt ((Nat.log2_lt hm).mpr Nat.lt_two_pow_self)

theorem onesBits_incBits_add_tzBits (L : List Bool) :
    onesBits (incBits L) + tzBits L = onesBits L + 1 := by
  induction L with
  | nil => simp [incBits, tzBits, onesBits]
  | cons b bs ih =>
    cases b <;> simp [incBits, tzBits, onesBits] at ih ⊢ ; omega

theorem sum_tzBits_iterate_incBits (k : ℕ) :
    (∑ j ∈ Finset.range k, (2 * tzBits (encodeBinaryNat j) + 2)) +
      2 * onesBits (encodeBinaryNat k) = 4 * k := by
  induction k with
  | zero => simp [onesBits]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← incBits_encodeBinaryNat k]
    have h1 := onesBits_incBits_add_tzBits (encodeBinaryNat k)
    omega

/-- Compare two LSB-first bit lists lexicographically from MSB down using accumulator `acc`. -/
def cmpBitsAux : List Bool → List Bool → Ordering → Ordering
  | [], [], acc => acc
  | _ :: as, [], _ => cmpBitsAux as [] .gt
  | [], _ :: bs, _ => cmpBitsAux [] bs .lt
  | a :: as, b :: bs, acc =>
    cmpBitsAux as bs (if a == b then acc else if a then .gt else .lt)

theorem cmpBitsAux_nil_nil (acc : Ordering) : cmpBitsAux [] [] acc = acc := by simp [cmpBitsAux]
theorem cmpBitsAux_cons_nil (a : Bool) (as : List Bool) (acc : Ordering) :
    cmpBitsAux (a :: as) [] acc = cmpBitsAux as [] .gt := by simp [cmpBitsAux]
theorem cmpBitsAux_nil_cons (b : Bool) (bs : List Bool) (acc : Ordering) :
    cmpBitsAux [] (b :: bs) acc = cmpBitsAux [] bs .lt := by simp [cmpBitsAux]
theorem cmpBitsAux_cons_cons (a b : Bool) (as bs : List Bool) (acc : Ordering) :
    cmpBitsAux (a :: as) (b :: bs) acc =
      cmpBitsAux as bs (if a == b then acc else if a then .gt else .lt) := by simp [cmpBitsAux]

private lemma cmpBitsAux_nil_right (as : List Bool) : cmpBitsAux as [] .gt = .gt := by
  induction as <;> simp [cmpBitsAux, *]

private lemma cmpBitsAux_nil_left (bs : List Bool) : cmpBitsAux [] bs .lt = .lt := by
  induction bs <;> simp [cmpBitsAux, *]

theorem cmpBitsAux_encodeBinaryNat (a b : ℕ) (acc : Ordering) :
    cmpBitsAux (encodeBinaryNat a) (encodeBinaryNat b) acc =
      if a = b then acc else compare a b := by
  induction a using Nat.strong_induction_on generalizing b acc with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · simp [cmpBitsAux]
    · rw [encodeBinaryNat_zero, encodeBinaryNat_eq_cons' b hb]
      simp [cmpBitsAux, cmpBitsAux_nil_left, hb.symm,
        show compare 0 b = .lt from Nat.compare_eq_lt.mpr (Nat.pos_of_ne_zero hb)]
    · rw [encodeBinaryNat_eq_cons' a ha, encodeBinaryNat_zero]
      simp [cmpBitsAux, cmpBitsAux_nil_right, ha,
        show compare a 0 = .gt from Nat.compare_eq_gt.mpr (Nat.pos_of_ne_zero ha)]
    · rw [encodeBinaryNat_eq_cons' a ha, encodeBinaryNat_eq_cons' b hb]
      simp only [cmpBitsAux]
      rw [ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2)]
      by_cases hdiv : a / 2 = b / 2
      · simp only [hdiv, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
        · simp [hb2, show a = b by omega]
        · have hab : a < b := by omega
          simp [ha2, hb2, Nat.ne_of_lt hab, Nat.compare_eq_lt.mpr hab]
        · have hab : b < a := by omega
          simp [ha2, hb2, Nat.ne_of_gt hab, Nat.compare_eq_gt.mpr hab]
        · simp [hb2, show a = b by omega]
      · have hab : a ≠ b := fun h ↦ hdiv (by rw [h])
        simp only [hdiv, ↓reduceIte, hab]
        rcases lt_or_gt_of_ne hdiv with hlt | hgt
        · rw [Nat.compare_eq_lt.mpr hlt, Nat.compare_eq_lt.mpr (show a < b by omega)]
        · rw [Nat.compare_eq_gt.mpr hgt, Nat.compare_eq_gt.mpr (show b < a by omega)]

/-- Subtract two LSB-first bit lists (`as - bs - borrow`). -/
def subBitsAux : List Bool → List Bool → Bool → List Bool
  | [], [], _ => []
  | a :: as, [], borrow =>
    xor a borrow :: subBitsAux as [] (!a && borrow)
  | [], b :: bs, borrow =>
    xor false (xor b borrow) :: subBitsAux [] bs (b || borrow)
  | a :: as, b :: bs, borrow =>
    xor a (xor b borrow) :: subBitsAux as bs ((!a && (b || borrow)) || (a && b && borrow))

theorem subBitsAux_nil_nil (borrow : Bool) : subBitsAux [] [] borrow = [] := by simp [subBitsAux]
theorem subBitsAux_cons_nil (a : Bool) (as : List Bool) (borrow : Bool) :
    subBitsAux (a :: as) [] borrow =
      xor a borrow :: subBitsAux as [] (!a && borrow) := by simp [subBitsAux]
theorem subBitsAux_nil_cons (b : Bool) (bs : List Bool) (borrow : Bool) :
    subBitsAux [] (b :: bs) borrow =
      xor false (xor b borrow) :: subBitsAux [] bs (b || borrow) := by simp [subBitsAux]
theorem subBitsAux_cons_cons (a b : Bool) (as bs : List Bool) (borrow : Bool) :
    subBitsAux (a :: as) (b :: bs) borrow =
      xor a (xor b borrow) :: subBitsAux as bs ((!a && (b || borrow)) || (a && b && borrow)) := by
  simp [subBitsAux]

theorem length_subBitsAux_le (as bs : List Bool) (borrow : Bool) :
    (subBitsAux as bs borrow).length ≤ max as.length bs.length := by
  induction as generalizing bs borrow with
  | nil =>
    induction bs generalizing borrow with
    | nil => simp [subBitsAux]
    | cons b bs ihb =>
      simp only [subBitsAux, List.length_cons, List.length_nil, zero_max]
      exact Nat.succ_le_succ (ihb (b || borrow))
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [subBitsAux, List.length_cons, List.length_nil]
      have h := ih [] (!a && borrow); simp only [List.length_nil] at h; omega
    | cons b bs =>
      simp only [subBitsAux, List.length_cons]
      have := ih bs ((!a && (b || borrow)) || (a && b && borrow)); omega

private lemma natOfBits_subBitsAux_nil_left (bs : List Bool) (borrow : Bool)
    (h0 : natOfBits bs + (if borrow then 1 else 0) ≤ 0) :
    natOfBits (subBitsAux [] bs borrow) = 0 := by
  induction bs generalizing borrow with
  | nil => simp [subBitsAux]
  | cons b bs ih =>
    simp only [natOfBits_cons] at h0
    have hb : b = false := by cases b <;> simp_all
    have hbr : borrow = false := by cases borrow <;> simp_all
    subst hb hbr
    simp only [subBitsAux, Bool.false_or, Bool.bne_self_left, natOfBits_cons,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    exact Nat.mul_eq_zero.mpr (.inr (ih false (by omega)))

theorem natOfBits_subBitsAux (as bs : List Bool) (borrow : Bool)
    (hle : natOfBits bs + (if borrow then 1 else 0) ≤ natOfBits as) :
    natOfBits (subBitsAux as bs borrow) =
      natOfBits as - (natOfBits bs + if borrow then 1 else 0) := by
  induction as generalizing bs borrow with
  | nil =>
    have h0 := natOfBits_subBitsAux_nil_left bs borrow (by simpa using hle)
    rw [h0]; simp only [natOfBits_nil] at hle ⊢; omega
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [natOfBits_nil, natOfBits_cons] at hle
      simp only [subBitsAux, natOfBits_cons, natOfBits_nil]
      rw [ih [] (!a && borrow) (by cases a <;> cases borrow <;> simp at hle ⊢ ; omega)]
      cases a <;> cases borrow <;> simp at hle ⊢ ; omega
    | cons b bs =>
      simp only [natOfBits_cons] at hle
      simp only [subBitsAux, natOfBits_cons]
      rw [ih bs ((!a && (b || borrow)) || (a && b && borrow))
        (by cases a <;> cases b <;> cases borrow <;> simp at hle ⊢ <;> omega)]
      cases a <;> cases b <;> cases borrow <;> simp at hle ⊢ <;> omega

private lemma length_stripTrailingFalse_le (L : List Bool) :
    (stripTrailingFalse L).length ≤ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih => cases b <;> simp; omega

private lemma stripTrailingFalse_cons_of_ne_nil (b : Bool) {L : List Bool}
    (hne : L ≠ []) (hL : stripTrailingFalse L = L) : stripTrailingFalse (b :: L) = b :: L := by
  induction L using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs last _ =>
    cases last
    · have hlen := congrArg List.length hL
      have hle := length_stripTrailingFalse_le xs
      simp at hlen; omega
    · rw [← List.cons_append, stripTrailingFalse_append_true]

/-- MSB-first division of bit list `bs` by `d > 0`, accumulating canonical LSB-first quotient. -/
def divMsbAux (d : ℕ) : List Bool → ℕ → List Bool → ℕ × List Bool
  | [], rem, acc => (rem, acc)
  | b :: bs, rem, acc =>
    let v := 2 * rem + (if b then 1 else 0)
    let qBit := decide (d ≤ v)
    let acc' := if qBit || !acc.isEmpty then qBit :: acc else []
    divMsbAux d bs (v % d) acc'

theorem divMsbAux_nil (d rem : ℕ) (acc : List Bool) : divMsbAux d [] rem acc = (rem, acc) := rfl
theorem divMsbAux_cons (d : ℕ) (b : Bool) (bs : List Bool) (rem : ℕ) (acc : List Bool) :
    divMsbAux d (b :: bs) rem acc =
      let v := 2 * rem + (if b then 1 else 0)
      let qBit := decide (d ≤ v)
      divMsbAux d bs (v % d) (if qBit || !acc.isEmpty then qBit :: acc else []) := rfl

theorem divMsbAux_spec (d : ℕ) (hd : 0 < d) (bs : List Bool) (rem : ℕ) (hrem : rem < d)
    (acc : List Bool) (hacc : stripTrailingFalse acc = acc) :
    let res := divMsbAux d bs rem acc
    res.1 < d ∧ stripTrailingFalse res.2 = res.2 ∧
      natOfBits res.2 * d + res.1 =
        (natOfBits acc * d + rem) * 2 ^ bs.length + natOfBits bs.reverse := by
  induction bs generalizing rem acc with
  | nil => simp [divMsbAux, hrem, hacc]
  | cons b bs ih =>
    simp only [divMsbAux]
    set v := 2 * rem + (if b then 1 else 0)
    set qBit := decide (d ≤ v)
    set acc' := if qBit || !acc.isEmpty then qBit :: acc else []
    have hvlt : v < 2 * d := by cases b <;> simp [v] <;> omega
    have hqeq : (if qBit then 1 else 0) * d + v % d = v := by
      by_cases hdv : d ≤ v
      · have hmod : v % d = v - d := (Nat.mod_eq_sub_mod hdv).trans (Nat.mod_eq_of_lt (by omega))
        simp [qBit, hdv, hmod]
      · have hmod : v % d = v := Nat.mod_eq_of_lt (by omega); simp [qBit, hdv, hmod]
    have hacc' : stripTrailingFalse acc' = acc' := by
      cases acc with
      | nil =>
        cases hq : qBit
        · simp [acc', hq]
        · simpa [acc', hq] using stripTrailingFalse_append_true []
      | cons a₀ as₀ =>
        simp only [acc', List.isEmpty_cons, Bool.not_false, Bool.or_true, ↓reduceIte]
        exact stripTrailingFalse_cons_of_ne_nil qBit (by simp) hacc
    have hnat' : natOfBits acc' = 2 * natOfBits acc + (if qBit then 1 else 0) := by
      cases acc with
      | nil => cases hq : qBit <;> simp [acc', hq]
      | cons a₀ as₀ =>
        simp only [acc', List.isEmpty_cons, Bool.not_false, Bool.or_true, ↓reduceIte,
          natOfBits_cons]; omega
    obtain ⟨h1, h2, h3⟩ := ih (v % d) (Nat.mod_lt v hd) acc' hacc'
    refine ⟨h1, h2, ?_⟩
    have hbit : natOfBits [b] = if b then 1 else 0 := by cases b <;> simp
    rw [List.length_cons, List.reverse_cons, natOfBits_append, List.length_reverse, hbit, h3,
      hnat', pow_succ']
    calc ((2 * natOfBits acc + if qBit then 1 else 0) * d + v % d) * 2 ^ bs.length +
          natOfBits bs.reverse
      _ = (natOfBits acc * d * 2 + ((if qBit then 1 else 0) * d + v % d)) * 2 ^ bs.length +
            natOfBits bs.reverse := by ring
      _ = (natOfBits acc * d + rem) * (2 * 2 ^ bs.length) +
            (natOfBits bs.reverse + 2 ^ bs.length * if b then 1 else 0) := by
            rw [hqeq]; simp only [v]; ring

/-- Flush remaining carry bits onto reverse accumulator `acc`. -/
def flushCarryBits : ℕ → List Bool → List Bool
  | 0, acc => acc
  | c + 1, acc =>
    flushCarryBits ((c + 1) / 2) (decide ((c + 1) % 2 = 1) :: acc)

theorem flushCarryBits_zero (acc : List Bool) : flushCarryBits 0 acc = acc := by
  simp [flushCarryBits]
theorem flushCarryBits_succ (c : ℕ) (acc : List Bool) :
    flushCarryBits (c + 1) acc =
      flushCarryBits ((c + 1) / 2) (decide ((c + 1) % 2 = 1) :: acc) := by simp [flushCarryBits]

private lemma flushCarryBits_spec (c : ℕ) (acc : List Bool) :
    natOfBits (flushCarryBits c acc).reverse = natOfBits acc.reverse + 2 ^ acc.length * c ∧
    (0 < c ∨ stripTrailingFalse acc.reverse = acc.reverse →
      stripTrailingFalse (flushCarryBits c acc).reverse = (flushCarryBits c acc).reverse) := by
  induction c using Nat.strong_induction_on generalizing acc with
  | ind c ih =>
    rcases eq_or_ne c 0 with rfl | hc
    · simp [flushCarryBits]
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
      simp only [flushCarryBits]
      obtain ⟨hnat, hstrip⟩ := ih ((k + 1) / 2) (Nat.div_lt_self (by omega) (by decide))
        (decide ((k + 1) % 2 = 1) :: acc)
      constructor
      · rw [hnat, List.reverse_cons, natOfBits_append, List.length_reverse, List.length_cons,
          pow_succ']
        have hbit : natOfBits [decide ((k + 1) % 2 = 1)] = (k + 1) % 2 := by
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h <;> simp [h]
        have hdiv : (k + 1) % 2 + 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hbit]; conv_rhs => rw [← hdiv]
        ring
      · intro _; apply hstrip
        rcases eq_or_ne ((k + 1) / 2) 0 with hd | hd
        · right; have hk0 : k = 0 := by omega
          subst hk0; simp [List.reverse_cons]
        · exact .inl (Nat.pos_of_ne_zero hd)

/-- LSB-first multiplication of bit list `bs` by `c`, accumulating reversed bits in `acc`. -/
def mulLsbAux (c : ℕ) : List Bool → ℕ → List Bool → List Bool
  | [], carry, acc => flushCarryBits carry acc
  | b :: bs, carry, acc =>
    let prod := c * (if b then 1 else 0) + carry
    mulLsbAux c bs (prod / 2) (decide (prod % 2 = 1) :: acc)

theorem mulLsbAux_nil (c carry : ℕ) (acc : List Bool) :
    mulLsbAux c [] carry acc = flushCarryBits carry acc := rfl
theorem mulLsbAux_cons (c : ℕ) (b : Bool) (bs : List Bool) (carry : ℕ) (acc : List Bool) :
    mulLsbAux c (b :: bs) carry acc =
      let prod := c * (if b then 1 else 0) + carry
      mulLsbAux c bs (prod / 2) (decide (prod % 2 = 1) :: acc) := rfl

private lemma stripTrailingFalse_tail_of_cons (b : Bool) (bs : List Bool)
    (h : stripTrailingFalse (b :: bs) = b :: bs) : stripTrailingFalse bs = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs last _ =>
    cases last
    · rw [← List.cons_append] at h
      have hlen := congrArg List.length h
      have hle := length_stripTrailingFalse_le (b :: xs)
      simp only [stripTrailingFalse_append_false, List.length_append,
        List.length_singleton] at hlen; omega
    · simp

theorem mulLsbAux_encodeBinaryNat (c a : ℕ) (hc : 0 < c) :
    (mulLsbAux c (encodeBinaryNat a) 0 []).reverse = encodeBinaryNat (a * c) := by
  have h : ∀ (bs : List Bool) (carry : ℕ) (acc : List Bool),
      natOfBits (mulLsbAux c bs carry acc).reverse =
        natOfBits acc.reverse + 2 ^ acc.length * (c * natOfBits bs + carry) ∧
      (stripTrailingFalse bs = bs →
        (bs ≠ [] ∨ 0 < carry ∨ (acc ≠ [] ∧ stripTrailingFalse acc.reverse = acc.reverse)) →
        stripTrailingFalse (mulLsbAux c bs carry acc).reverse =
          (mulLsbAux c bs carry acc).reverse) := by
    intro bs carry acc
    induction bs generalizing carry acc with
    | nil =>
      obtain ⟨hn, hs⟩ := flushCarryBits_spec carry acc
      refine ⟨by simpa [mulLsbAux] using hn, fun _ hor ↦ ?_⟩
      rcases hor with hne | h0 | ⟨_, h0⟩
      · exact absurd rfl hne
      · exact hs (.inl h0)
      · exact hs (.inr h0)
    | cons b bs ih =>
      simp only [mulLsbAux]
      set prod := c * (if b then 1 else 0) + carry
      obtain ⟨hn, hs⟩ := ih (prod / 2) (decide (prod % 2 = 1) :: acc)
      refine ⟨?_, fun hst _ ↦ ?_⟩
      · have hbit : (if decide (prod % 2 = 1) = true then 1 else 0) = prod % 2 := by
          rcases Nat.mod_two_eq_zero_or_one prod with h | h <;> simp [h]
        rw [hn, List.reverse_cons, natOfBits_append, List.length_reverse, List.length_cons,
          pow_succ', natOfBits_cons, natOfBits_cons, natOfBits_nil, mul_zero, add_zero, hbit]
        have hdiv : prod % 2 + 2 * (prod / 2) = prod := by omega
        calc natOfBits acc.reverse + 2 ^ acc.length * (prod % 2) +
              2 * 2 ^ acc.length * (c * natOfBits bs + prod / 2)
          _ = natOfBits acc.reverse + 2 ^ acc.length *
                (2 * c * natOfBits bs + (prod % 2 + 2 * (prod / 2))) := by ring
          _ = natOfBits acc.reverse + 2 ^ acc.length *
                (c * ((if b then 1 else 0) + 2 * natOfBits bs) + carry) := by
                rw [hdiv]; simp only [prod]; ring
      · apply hs (stripTrailingFalse_tail_of_cons b bs hst)
        cases bs with
        | nil =>
          have hb : b = true := by
            cases b
            · have hnil : stripTrailingFalse [false] = [] := by
                simpa using stripTrailingFalse_append_false []
              rw [hnil] at hst; cases hst
            · rfl
          have hpos : 0 < prod := by simp [prod, hb, hc]
          rcases eq_or_ne (prod / 2) 0 with hd | hd
          · right; right
            have hp1 : prod = 1 := by omega
            simp [hp1, List.reverse_cons]
          · exact .inr (.inl (Nat.pos_of_ne_zero hd))
        | cons _ _ => exact .inl (by simp)
  obtain ⟨hnat, hstrip⟩ := h (encodeBinaryNat a) 0 []
  rw [natOfBits_encodeBinaryNat, add_zero, List.reverse_nil, natOfBits_nil,
    List.length_nil, pow_zero, one_mul, zero_add, mul_comm c a] at hnat
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulLsbAux, flushCarryBits]
  · have hne : encodeBinaryNat a ≠ [] := fun heq ↦ by
      have := congrArg natOfBits heq
      simp only [natOfBits_encodeBinaryNat, natOfBits_nil] at this; exact ha this
    have hst := hstrip (stripTrailingFalse_encodeBinaryNat a) (.inl hne)
    rw [stripTrailingFalse_eq_encodeBinaryNat, hnat] at hst; exact hst.symm

end Papers.arxiv_2501_01599

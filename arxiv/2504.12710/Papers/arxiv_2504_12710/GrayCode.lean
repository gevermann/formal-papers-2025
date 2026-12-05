module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2504_12710.PhaseGadget

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `d`-ary Cyclic Gray Code, Parallel Gray Sweep, Lemma 2, Lemma 3, and Algorithm 1

Formalizes the modular `d`-ary cyclic Gray code of Lemma 3 (`lem:dnGraycode`,
`main.tex:423-428`), its cyclic-shift parallelization for Section 3.4, and the exact
`SUM_d`/`R_{d,z}` diagonal-unitary and phase-gadget synthesis of Lemma 2 and Algorithm 1
(`alg:quditphasegaeget`, `main.tex:391-421`).

## Main definitions
* `dAryGrayCode`, `dAryGrayStep`: explicit modular `d`-ary cyclic Gray code on `(ZMod d)^n` and
  its single-coordinate `+1 (mod d)` transition index.
* `cyclicShiftGrayCode`, `parallelGraySweep`: cyclic-shift parallel `d`-ary Gray code sweep over
  `k ≤ s` disjoint targets in depth `2 * d^s` (Section 3.4).
* `IsRzOrSumGate`, `grayBlockCircuit`, `diagGrayCircuit`: Algorithm 1 (`alg:quditphasegaeget`)
  synthesizing all projective lines using only `SUM_d` and `R_{d,z}` gates.

## Main results
* `lemma3_dnGraycode`: existence and properties of the cyclic `d`-ary Gray code on `(ZMod d)^n`
  with exact step-frequency counts (`card_dAryGrayStep_eq_of_lt`, `card_dAryGrayStep_eq_last`)
  and explicit 3-ary 2-digit example (`grayCode_example_three_two`).
* `tracks_parallelGraySweep`: exact wire-state tracking and depth `2 * d^s` bound for the
  parallel `d`-ary Gray code sweep.
* `lemma2_diagUnitary_synthesis`, `lemma2_diagUnitary_synthesis_exact`,
  `lemma2_phaseGadgetList_synthesis`: exact synthesis of any `n`-qudit diagonal unitary or
  phase-gadget circuit using `(d^n - d)/(d - 1) ≤ (d^n - 1)/(d - 1)` `SUM_d` gates and
  `(d^n - 1)/(d - 1)` `R_{d,z}` gates (Lemma 2 and Algorithm 1).
-/

public section

namespace Papers.arxiv_2504_12710

open scoped Matrix
open Matrix

/-! ### 1. Exact `d`-adic valuation helper `maxPowDiv` -/

/-- Largest `k : ℕ` such that `d ^ k ∣ m` (for `d > 1` and `m > 0`; `0` for `m = 0`). -/
def maxPowDiv (d : ℕ) (hd : 1 < d) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if d ∣ (m + 1) then maxPowDiv d hd ((m + 1) / d) + 1 else 0
termination_by m => m
decreasing_by exact Nat.div_lt_self (Nat.succ_pos m) hd

theorem pow_maxPowDiv_dvd {d : ℕ} (hd : 1 < d) :
    ∀ {m : ℕ}, 0 < m → d ^ maxPowDiv d hd m ∣ m
  | 0, hm => absurd hm (by omega)
  | m + 1, _ => by
    rw [maxPowDiv]
    split_ifs with h
    · have hpos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) h) (by omega)
      have ih := pow_maxPowDiv_dvd hd hpos
      rw [pow_succ']
      rcases h with ⟨q, hq⟩
      have hdiv : (m + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv] at ih ⊢
      rw [hq]
      exact Nat.mul_dvd_mul_left d ih
    · simp
termination_by m => m
decreasing_by exact Nat.div_lt_self (Nat.succ_pos m) hd

theorem not_pow_succ_maxPowDiv_dvd {d : ℕ} (hd : 1 < d) :
    ∀ {m : ℕ}, 0 < m → ¬ d ^ (maxPowDiv d hd m + 1) ∣ m
  | 0, hm => absurd hm (by omega)
  | m + 1, _ => by
    rw [maxPowDiv]
    split_ifs with h
    · have hpos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) h) (by omega)
      have ih := not_pow_succ_maxPowDiv_dvd hd hpos
      intro hdvd
      apply ih
      rcases h with ⟨q, hq⟩
      have hdiv : (m + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv] at hdvd ⊢
      rw [pow_succ', hq] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd
    · simpa using h
termination_by m => m
decreasing_by exact Nat.div_lt_self (Nat.succ_pos m) hd

theorem pow_dvd_iff_le_maxPowDiv {d : ℕ} (hd : 1 < d) {m k : ℕ} (hm : 0 < m) :
    d ^ k ∣ m ↔ k ≤ maxPowDiv d hd m := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : d ^ (maxPowDiv d hd m + 1) ∣ d ^ k := Nat.pow_dvd_pow d hlt
    exact not_pow_succ_maxPowDiv_dvd hd hm (dvd_trans h1 h)
  · intro h
    exact dvd_trans (Nat.pow_dvd_pow d h) (pow_maxPowDiv_dvd hd hm)

theorem maxPowDiv_lt_of_lt_pow {d : ℕ} (hd : 1 < d) {m n : ℕ} (hm : 0 < m) (hmn : m < d ^ n) :
    maxPowDiv d hd m < n := by
  by_contra hge
  push Not at hge
  have hdvd : d ^ n ∣ m := (pow_dvd_iff_le_maxPowDiv hd hm).mpr hge
  have hle : d ^ n ≤ m := Nat.le_of_dvd hm hdvd
  omega

private theorem div_pow_succ_of_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) :
    b / a = (b - 1) / a + 1 := by
  rcases h with ⟨q, rfl⟩
  have hq : 0 < q := by
    by_contra h0; push Not at h0
    have : q = 0 := by omega
    subst this; simp at hb
  have h1 : a * q - 1 = a * (q - 1) + (a - 1) := by
    cases q with
    | zero => omega
    | succ q' =>
      rw [Nat.mul_succ, Nat.add_sub_cancel]
      have : a * q' + a - 1 = a * q' + (a - 1) := by omega
      exact this
  rw [Nat.mul_div_cancel_left _ ha, h1, Nat.mul_add_div ha,
    Nat.div_eq_of_lt (by omega : a - 1 < a), add_zero]
  omega

private theorem div_pow_succ_of_not_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ¬ a ∣ b) :
    b / a = (b - 1) / a := by
  have hmod : 0 < b % a := by
    by_contra h0
    push Not at h0
    exact h (Nat.dvd_of_mod_eq_zero (by omega))
  have hlt : b % a < a := Nat.mod_lt b ha
  have h1 : b - 1 = a * (b / a) + (b % a - 1) := by
    have hdm := Nat.div_add_mod b a
    omega
  rw [h1, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega : b % a - 1 < a), add_zero]

/-! ### 2. Modular `d`-ary cyclic Gray code and Lemma 3 (`lem:dnGraycode`) -/

/-- Explicit modular `d`-ary cyclic Gray code `C : Fin (d ^ n) → (Fin n → ZMod d)`:
`C(b)_r = (⌊b / d^r⌋ - ⌊b / d^(r+1)⌋) mod d` for `r + 1 < n`, and `⌊b / d^(n-1)⌋ mod d` for
`r = n - 1`. -/
def dAryGrayCode (d n : ℕ) (b : Fin (d ^ n)) : Fin n → ZMod d :=
  fun r ↦
    if r.1 + 1 < n then
      ((b.1 / d ^ r.1 : ℕ) : ZMod d) - ((b.1 / d ^ (r.1 + 1) : ℕ) : ZMod d)
    else
      ((b.1 / d ^ r.1 : ℕ) : ZMod d)

theorem dAryGrayCode_apply {d n : ℕ} (b : Fin (d ^ n)) (r : Fin n) :
    dAryGrayCode d n b r =
      if r.1 + 1 < n then
        ((b.1 / d ^ r.1 : ℕ) : ZMod d) - ((b.1 / d ^ (r.1 + 1) : ℕ) : ZMod d)
      else
        ((b.1 / d ^ r.1 : ℕ) : ZMod d) := by rfl

theorem dAryGrayCode_zero (d n : ℕ) (h : 0 < d ^ n) :
    dAryGrayCode d n ⟨0, h⟩ = 0 := by
  ext r
  simp [dAryGrayCode]

/-- Telescoping inverse: summing digits `r..n-1` of `dAryGrayCode d n b` recovers
`(⌊b / d^r⌋ : ZMod d)`. -/
theorem dAryGrayCode_tail_sum {d n : ℕ} (b : Fin (d ^ n)) (r : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ j), dAryGrayCode d n b j =
      ((b.1 / d ^ r.1 : ℕ) : ZMod d) := by
  suffices h : ∀ k : ℕ, ∀ (r : Fin n), n - 1 - r.1 = k →
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ j), dAryGrayCode d n b j =
        ((b.1 / d ^ r.1 : ℕ) : ZMod d) from h (n - 1 - r.1) r rfl
  intro k
  induction k with
  | zero =>
    intro r hr
    have hrn : r.1 = n - 1 := by omega
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ r ≤ j) = {r} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hle; ext; omega
      · rintro rfl; exact le_rfl
    rw [hfilt, Finset.sum_singleton, dAryGrayCode_apply]
    have hnot : ¬ (r.1 + 1 < n) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro r hr
    have hlt : r.1 + 1 < n := by omega
    let r' : Fin n := ⟨r.1 + 1, hlt⟩
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ r ≤ j) =
        insert r (Finset.univ.filter (fun j : Fin n ↦ r' ≤ j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff, r']
      omega
    have hnotmem : r ∉ Finset.univ.filter (fun j : Fin n ↦ r' ≤ j) := by
      simp [Fin.le_def, r']
    rw [hfilt, Finset.sum_insert hnotmem, ih r' (by simp [r']; omega), dAryGrayCode_apply,
      ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [r']
    ring

private theorem nat_eq_of_base_digits_eq {d : ℕ} (hd : 0 < d) :
    ∀ {n a b : ℕ}, a < d ^ n → b < d ^ n →
      (∀ r < n, (a / d ^ r) % d = (b / d ^ r) % d) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, hdig => by
    have h0 : a % d = b % d := by simpa using hdig 0 (Nat.succ_pos n)
    have ha' : a / d < d ^ n := by
      rw [Nat.div_lt_iff_lt_mul hd]
      simpa [pow_succ] using ha
    have hb' : b / d < d ^ n := by
      rw [Nat.div_lt_iff_lt_mul hd]
      simpa [pow_succ] using hb
    have hdiv : a / d = b / d := nat_eq_of_base_digits_eq hd ha' hb' fun r hr ↦ by
      have h1 := hdig (r + 1) (Nat.succ_lt_succ hr)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
      exact h1
    have ha_dm := Nat.div_add_mod a d
    have hb_dm := Nat.div_add_mod b d
    have hmul : d * (a / d) = d * (b / d) := by rw [hdiv]
    omega

theorem dAryGrayCode_injective (d n : ℕ) [NeZero d] :
    Function.Injective (dAryGrayCode d n) := by
  intro b₁ b₂ h
  ext
  refine nat_eq_of_base_digits_eq (NeZero.pos d) b₁.2 b₂.2 fun r hr ↦ ?_
  have h1 := dAryGrayCode_tail_sum b₁ ⟨r, hr⟩
  have h2 := dAryGrayCode_tail_sum b₂ ⟨r, hr⟩
  rw [h] at h1
  have hcast : (((b₁.1 / d ^ r : ℕ) : ZMod d)) = ((b₂.1 / d ^ r : ℕ) : ZMod d) := h1.symm.trans h2
  have hval := congr_arg ZMod.val hcast
  simpa [ZMod.val_natCast] using hval

theorem dAryGrayCode_bijective (d n : ℕ) [NeZero d] :
    Function.Bijective (dAryGrayCode d n) := by
  have hcard : Fintype.card (Fin (d ^ n)) = Fintype.card (Fin n → ZMod d) := by
    simp [ZMod.card]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨dAryGrayCode_injective d n, hcard⟩

/-- Equivalence `Fin (d ^ n) ≃ (Fin n → ZMod d)` given by the modular `d`-ary cyclic Gray code. -/
noncomputable def dAryGrayCodeEquiv (d n : ℕ) [NeZero d] : Fin (d ^ n) ≃ (Fin n → ZMod d) :=
  Equiv.ofBijective (dAryGrayCode d n) (dAryGrayCode_bijective d n)

/-- Coordinate incremented by `+1 (mod d)` when stepping from `b` to `(b + 1) mod d^n` in
`dAryGrayCode d n`. -/
def dAryGrayStep (d n : ℕ) (hd : 1 < d) (hn : 1 ≤ n) (b : Fin (d ^ n)) : Fin n :=
  if h : b.1 + 1 < d ^ n then
    ⟨maxPowDiv d hd (b.1 + 1), maxPowDiv_lt_of_lt_pow hd (Nat.succ_pos b.1) h⟩
  else
    ⟨n - 1, by omega⟩

/-- Exact cyclic step identity: transitioning from `b` to `(b + 1) mod d^n` adds `+1 (mod d)`
strictly at coordinate `dAryGrayStep d n hd hn b`. -/
theorem dAryGrayCode_step {d n : ℕ} (hd : 1 < d) (hn : 1 ≤ n) (b : Fin (d ^ n)) :
    dAryGrayCode d n ⟨(b.1 + 1) % d ^ n, Nat.mod_lt _ (pow_pos (by omega) n)⟩ =
      dAryGrayCode d n b + Pi.single (dAryGrayStep d n hd hn b) 1 := by
  have hd_pos : 0 < d := by omega
  by_cases hlt : b.1 + 1 < d ^ n
  · have hmod : (b.1 + 1) % d ^ n = b.1 + 1 := Nat.mod_eq_of_lt hlt
    set k : ℕ := maxPowDiv d hd (b.1 + 1)
    have hstep : dAryGrayStep d n hd hn b = ⟨k, maxPowDiv_lt_of_lt_pow hd (Nat.succ_pos b.1) hlt⟩ :=
      by simp only [dAryGrayStep, hlt, ↓reduceDIte, k]
    have hdiv_le : ∀ r ≤ k, (b.1 + 1) / d ^ r = b.1 / d ^ r + 1 := fun r hr ↦ by
      have hdvd : d ^ r ∣ b.1 + 1 := (pow_dvd_iff_le_maxPowDiv hd (Nat.succ_pos b.1)).mpr hr
      simpa using div_pow_succ_of_dvd (pow_pos hd_pos r) (Nat.succ_pos b.1) hdvd
    have hdiv_gt : ∀ r, k < r → (b.1 + 1) / d ^ r = b.1 / d ^ r := fun r hr ↦ by
      have hndvd : ¬ d ^ r ∣ b.1 + 1 := by
        rw [pow_dvd_iff_le_maxPowDiv hd (Nat.succ_pos b.1)]
        change ¬ r ≤ k
        omega
      simpa using div_pow_succ_of_not_dvd (pow_pos hd_pos r) (Nat.succ_pos b.1) hndvd
    ext r
    simp only [dAryGrayCode_apply, hmod, Pi.add_apply, hstep, Pi.single_apply]
    rcases lt_trichotomy r.1 k with hrk | hrk | hrk
    · have hrn : r.1 + 1 < n := by
        have hklt : k < n := maxPowDiv_lt_of_lt_pow hd (Nat.succ_pos b.1) hlt
        omega
      have hne : r ≠ ⟨k, maxPowDiv_lt_of_lt_pow hd (Nat.succ_pos b.1) hlt⟩ := by
        intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
      simp only [hrn, ↓reduceIte, hne]
      rw [hdiv_le r.1 (by omega), hdiv_le (r.1 + 1) (by omega)]
      push_cast
      ring
    · have heq : r = ⟨k, maxPowDiv_lt_of_lt_pow hd (Nat.succ_pos b.1) hlt⟩ := Fin.ext hrk
      simp only [heq, ↓reduceIte]
      split_ifs with hrn
      · rw [hdiv_le k (le_refl k), hdiv_gt (k + 1) (by omega)]
        push_cast
        ring
      · rw [hdiv_le k (le_refl k)]
        push_cast
        ring
    · have hne : r ≠ ⟨k, maxPowDiv_lt_of_lt_pow hd (Nat.succ_pos b.1) hlt⟩ := by
        intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
      simp only [hne, ↓reduceIte]
      split_ifs with hrn
      · rw [hdiv_gt r.1 hrk, hdiv_gt (r.1 + 1) (by omega)]
        ring
      · rw [hdiv_gt r.1 hrk]
        ring
  · have hb : b.1 = d ^ n - 1 := by omega
    have hmod : (b.1 + 1) % d ^ n = 0 := by
      have : b.1 + 1 = d ^ n := by omega
      rw [this, Nat.mod_self]
    have hstep : dAryGrayStep d n hd hn b = ⟨n - 1, by omega⟩ := by
      simp only [dAryGrayStep, hlt, ↓reduceDIte]
    have hdiv_pow : ∀ r < n, (d ^ n - 1) / d ^ r = d ^ (n - r) - 1 := fun r hr ↦ by
      have hmul : d ^ n = d ^ r * d ^ (n - r) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
      have h1 : d ^ r ∣ d ^ n := ⟨d ^ (n - r), hmul⟩
      have h2 := div_pow_succ_of_dvd (pow_pos hd_pos r) (pow_pos hd_pos n) h1
      have h3 : d ^ n / d ^ r = d ^ (n - r) := by
        rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hd_pos r)]
      have h4 : 1 ≤ d ^ (n - r) := Nat.one_le_pow _ d hd_pos
      rw [h3] at h2
      omega
    have hpow_mod : ∀ t : ℕ, 1 ≤ t → ((d ^ t - 1 : ℕ) : ZMod d) = (-1 : ZMod d) := fun t ht ↦ by
      have h1 : 1 ≤ d ^ t := Nat.one_le_pow t d hd_pos
      have hdvd : d ∣ d ^ t := dvd_pow_self d (by omega)
      have hcast0 : ((d ^ t : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (d ^ t) d).mpr hdvd
      have hsub : ((d ^ t - 1 : ℕ) : ZMod d) + ((1 : ℕ) : ZMod d) = ((d ^ t : ℕ) : ZMod d) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel h1]
      rw [Nat.cast_one, hcast0] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
    have hnext0 : (⟨(b.1 + 1) % d ^ n, Nat.mod_lt _ (pow_pos (by omega) n)⟩ : Fin (d ^ n)) =
        ⟨0, pow_pos hd_pos n⟩ := Fin.ext hmod
    rw [hnext0, dAryGrayCode_zero]
    ext r
    simp only [Pi.zero_apply, Pi.add_apply, dAryGrayCode_apply, hb, hstep, Pi.single_apply]
    by_cases hrn : r.1 + 1 < n
    · have hne : r ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      simp only [hrn, ↓reduceIte, hne]
      rw [hdiv_pow r.1 r.2, hdiv_pow (r.1 + 1) hrn, hpow_mod (n - r.1) (by omega),
        hpow_mod (n - (r.1 + 1)) (by omega)]
      ring
    · have hrval : r.1 = n - 1 := by have := r.2; omega
      have heq : r = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hrval
      rw [heq]
      have hnotlt : ¬ (n - 1 + 1 < n) := by omega
      simp only [hnotlt, ↓reduceIte]
      rw [hdiv_pow (n - 1) (Nat.sub_lt hn Nat.one_pos), hpow_mod (n - (n - 1)) (by omega)]
      ring

/-- Every consecutive cyclic pair in `dAryGrayCode d n` has Hamming distance exactly `1`. -/
theorem dAryGrayCode_hammingDist {d n : ℕ} (hd : 1 < d) (hn : 1 ≤ n)
    (b : Fin (d ^ n)) :
    hammingDist (dAryGrayCode d n b)
      (dAryGrayCode d n ⟨(b.1 + 1) % d ^ n, Nat.mod_lt _ (pow_pos (by omega) n)⟩) = 1 := by
  have : Fact (1 < d) := ⟨hd⟩
  rw [dAryGrayCode_step hd hn b, hammingDist]
  have h1 : (1 : ZMod d) ≠ 0 := one_ne_zero
  have hfilt : Finset.univ.filter (fun i : Fin n ↦
      dAryGrayCode d n b i ≠
        ((dAryGrayCode d n b + Pi.single (dAryGrayStep d n hd hn b) 1 : Fin n → ZMod d) i)) =
      {dAryGrayStep d n hd hn b} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Pi.add_apply,
      Pi.single_apply]
    by_cases hi : i = dAryGrayStep d n hd hn b
    · subst hi
      simp [h1]
    · simp [hi]
  rw [hfilt, Finset.card_singleton]

/-- **Lemma 3 (`lem:dnGraycode`, `main.tex:423-428`)**: For every `d > 1` and `n ≥ 1`, there
exists a cyclic `d`-ary Gray code enumerating all `d^n` strings in `(ZMod d)^n` starting from `0`
such that every consecutive pair (including wrap-around) differs in exactly one coordinate by
`+1 (mod d)` (Hamming distance `1`). -/
theorem lemma3_dnGraycode (d n : ℕ) [NeZero d] (hd : 1 < d) (hn : 1 ≤ n) :
    ∃ (C : Fin (d ^ n) → (Fin n → ZMod d)) (step : Fin (d ^ n) → Fin n),
      Function.Bijective C ∧
      C ⟨0, pow_pos (by omega) n⟩ = 0 ∧
      ∀ b : Fin (d ^ n),
        let next : Fin (d ^ n) := ⟨(b.1 + 1) % d ^ n, Nat.mod_lt _ (pow_pos (by omega) n)⟩
        C next = C b + Pi.single (step b) 1 ∧ hammingDist (C b) (C next) = 1 :=
  ⟨dAryGrayCode d n, dAryGrayStep d n hd hn, dAryGrayCode_bijective d n, dAryGrayCode_zero d n _,
    fun b ↦ ⟨dAryGrayCode_step hd hn b, dAryGrayCode_hammingDist hd hn b⟩⟩

/-- Verification of the explicit 3-ary 2-digit Gray code example in `main.tex:428`
`(00, 01, 02, 12, 10, 11, 21, 22, 20)` (displayed in `(c_1, c_0)` order). -/
theorem grayCode_example_three_two :
    List.ofFn (fun b : Fin (3 ^ 2) ↦ (dAryGrayCode 3 2 b 1, dAryGrayCode 3 2 b 0)) =
      [(0, 0), (0, 1), (0, 2), (1, 2), (1, 0), (1, 1), (2, 1), (2, 2), (2, 0)] := by
  decide

/-! ### 3. Step-frequency counts for `dAryGrayStep` (used in `Connectivity.lean`) -/

private theorem card_multiples_Ico {a m : ℕ} (ha : 0 < a) :
    ((Finset.Ico 1 (a * m)).filter fun k ↦ a ∣ k).card = m - 1 := by
  cases m with
  | zero => simp
  | succ m' =>
    have hbij : ((Finset.Ico 1 (a * (m' + 1))).filter (fun k ↦ a ∣ k)).card =
        (Finset.Ico 1 (m' + 1)).card := by
      symm
      refine Finset.card_bij (fun q _ ↦ a * q) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_Ico] at hq
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, Nat.mul_lt_mul_of_pos_left hq.2 ha⟩, dvd_mul_right a q⟩
        calc 1 = 1 * 1 := by ring
          _ ≤ a * q := Nat.mul_le_mul ha hq.1
      · intro q₁ _ q₂ _ h
        exact Nat.eq_of_mul_eq_mul_left ha h
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        rcases hk.2 with ⟨q, rfl⟩
        refine ⟨q, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0; push Not at h0
          have : q = 0 := by omega
          subst this; simp at hk
        · exact (Nat.mul_lt_mul_left ha).mp hk.1.2
    rw [hbij, Nat.card_Ico]

/-- For any non-top coordinate `r < n - 1`, `dAryGrayStep` selects `r` exactly
`(d - 1) * d ^ (n - 1 - r)` times across the cycle `Fin (d ^ n)`. -/
theorem card_dAryGrayStep_eq_of_lt {d n : ℕ} (hd : 1 < d) (hn : 1 ≤ n)
    (r : Fin n) (hr : r.1 + 1 < n) :
    (Finset.univ.filter fun b : Fin (d ^ n) ↦ dAryGrayStep d n hd hn b = r).card =
      (d - 1) * d ^ (n - 1 - r.1) := by
  have hd_pos : 0 < d := by omega
  let A : Finset ℕ := (Finset.Ico 1 (d ^ n)).filter fun m ↦ d ^ r.1 ∣ m
  let B : Finset ℕ := (Finset.Ico 1 (d ^ n)).filter fun m ↦ d ^ (r.1 + 1) ∣ m
  have hBA : B ⊆ A := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, dvd_trans (Nat.pow_dvd_pow d (Nat.le_succ r.1)) hm.2⟩
  have hbij : (Finset.univ.filter fun b : Fin (d ^ n) ↦ dAryGrayStep d n hd hn b = r).card =
      (A \ B).card := by
    refine Finset.card_bij (fun b _ ↦ b.1 + 1) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hblt : b.1 + 1 < d ^ n := by
        by_contra hge
        have hstep : dAryGrayStep d n hd hn b = ⟨n - 1, by omega⟩ := by
          simp only [dAryGrayStep, hge, ↓reduceDIte]
        rw [hstep] at hb
        have := congr_arg Fin.val hb.2
        dsimp at this; omega
      have hstep : dAryGrayStep d n hd hn b =
          ⟨maxPowDiv d hd (b.1 + 1), maxPowDiv_lt_of_lt_pow hd (Nat.succ_pos b.1) hblt⟩ := by
        simp only [dAryGrayStep, hblt, ↓reduceDIte]
      rw [hstep] at hb
      have hmp : maxPowDiv d hd (b.1 + 1) = r.1 := by simpa using congr_arg Fin.val hb.2
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨⟨by omega, hblt⟩,
        (pow_dvd_iff_le_maxPowDiv hd (Nat.succ_pos b.1)).mpr (by rw [hmp])⟩, ?_⟩
      rintro ⟨_, hdvd⟩
      have hle := (pow_dvd_iff_le_maxPowDiv hd (Nat.succ_pos b.1)).mp hdvd
      rw [hmp] at hle
      omega
    · intro b₁ _ b₂ _ h
      ext; omega
    · intro m hm
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico] at hm
      have hm1 : 1 ≤ m := hm.1.1.1
      have hmn : m < d ^ n := hm.1.1.2
      have hmp_ge : r.1 ≤ maxPowDiv d hd m :=
        (pow_dvd_iff_le_maxPowDiv hd (by omega)).mp hm.1.2
      have hmp_lt : maxPowDiv d hd m < r.1 + 1 := by
        by_contra hge; push Not at hge
        apply hm.2
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hm1, hmn⟩, (pow_dvd_iff_le_maxPowDiv hd (by omega)).mpr hge⟩
      refine ⟨⟨m - 1, by omega⟩, ?_, by dsimp only; omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hblt : (m - 1) + 1 < d ^ n := by omega
      simp only [dAryGrayStep, hblt, ↓reduceDIte]
      ext
      have hm_eq : m - 1 + 1 = m := by omega
      dsimp only
      rw [hm_eq]
      omega
  have hA : A.card = d ^ (n - r.1) - 1 := by
    have hpow : d ^ n = d ^ r.1 * d ^ (n - r.1) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt r.2)]
    simpa [A, hpow] using
      card_multiples_Ico (a := d ^ r.1) (m := d ^ (n - r.1)) (pow_pos hd_pos r.1)
  have hB : B.card = d ^ (n - (r.1 + 1)) - 1 := by
    have hpow : d ^ n = d ^ (r.1 + 1) * d ^ (n - (r.1 + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
    simpa [B, hpow] using
      card_multiples_Ico (a := d ^ (r.1 + 1)) (m := d ^ (n - (r.1 + 1))) (pow_pos hd_pos (r.1 + 1))
  rw [hbij, Finset.card_sdiff_of_subset hBA, hA, hB]
  have h1 : n - r.1 = (n - 1 - r.1) + 1 := by omega
  have h2 : n - (r.1 + 1) = n - 1 - r.1 := by omega
  rw [h1, h2, pow_succ']
  have hle1 : 1 ≤ d ^ (n - 1 - r.1) := Nat.one_le_pow _ d hd_pos
  have hmul : (d - 1) * d ^ (n - 1 - r.1) = d * d ^ (n - 1 - r.1) - d ^ (n - 1 - r.1) := by
    rw [Nat.sub_mul, one_mul]
  rw [hmul]
  have hle2 : d ^ (n - 1 - r.1) ≤ d * d ^ (n - 1 - r.1) := Nat.le_mul_of_pos_left _ hd_pos
  omega

/-- For the top coordinate `r = n - 1`, `dAryGrayStep` selects `r` exactly `d` times across the
cycle `Fin (d ^ n)`. -/
theorem card_dAryGrayStep_eq_last {d n : ℕ} (hd : 1 < d) (hn : 1 ≤ n) :
    (Finset.univ.filter fun b : Fin (d ^ n) ↦
      dAryGrayStep d n hd hn b = ⟨n - 1, by omega⟩).card = d := by
  have hd_pos : 0 < d := by omega
  have htot : ∑ r : Fin n,
      (Finset.univ.filter fun b : Fin (d ^ n) ↦ dAryGrayStep d n hd hn b = r).card = d ^ n := by
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion
          (fun r : Fin n ↦ Finset.univ.filter fun b : Fin (d ^ n) ↦
            dAryGrayStep d n hd hn b = r) = Finset.univ := by
        ext b; simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      rw [Finset.mem_filter] at hb₁ hb₂
      exact hne (hb₁.2.symm.trans hb₂.2)
  let rLast : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)] at htot
  have hrest : ∑ r ∈ Finset.univ.erase rLast,
      (Finset.univ.filter fun b : Fin (d ^ n) ↦ dAryGrayStep d n hd hn b = r).card =
      d ^ n - d := by
    have hsum1 : ∑ r ∈ Finset.univ.erase rLast,
        (Finset.univ.filter fun b : Fin (d ^ n) ↦ dAryGrayStep d n hd hn b = r).card =
        ∑ k ∈ Finset.range (n - 1), (d - 1) * d ^ (n - 1 - k) := by
      refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_erase] at hr
        have hne : r.1 ≠ n - 1 := fun h ↦ hr.1 (Fin.ext h)
        rw [Finset.mem_range]; omega
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
        intro h; have := congr_arg Fin.val h; dsimp [rLast] at this; omega
      · intro r hr
        rw [Finset.mem_erase] at hr
        have hne : r.1 ≠ n - 1 := fun h ↦ hr.1 (Fin.ext h)
        exact card_dAryGrayStep_eq_of_lt hd hn r (by omega)
    rw [hsum1]
    have hrev : ∑ k ∈ Finset.range (n - 1), (d - 1) * d ^ (n - 1 - k) =
        ∑ j ∈ Finset.range (n - 1), (d - 1) * d ^ (j + 1) := by
      refine Finset.sum_bij (fun k _ ↦ n - 2 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨n - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_range] at hk
        congr 2; omega
    rw [hrev]
    have htel : ∀ m : ℕ, ∑ j ∈ Finset.range m, (d - 1) * d ^ (j + 1) = d ^ (m + 1) - d := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have hmul : (d - 1) * d ^ (m + 1) = d ^ (m + 2) - d ^ (m + 1) := by
          rw [Nat.sub_mul, one_mul, ← pow_succ']
        rw [hmul]
        have h1 : d ≤ d ^ (m + 1) := by
          conv_lhs => rw [← pow_one d]
          exact Nat.pow_le_pow_right hd_pos (by omega)
        have h2 : d ^ (m + 1) ≤ d ^ (m + 2) := Nat.pow_le_pow_right hd_pos (by omega)
        have h3 : (d ^ (m + 1) - d) + (d ^ (m + 2) - d ^ (m + 1)) = d ^ (m + 2) - d := by omega
        exact h3
    rw [htel (n - 1), Nat.sub_add_cancel hn]
  have hd_le : d ≤ d ^ n := by
    conv_lhs => rw [← pow_one d]
    exact Nat.pow_le_pow_right hd_pos hn
  rw [hrest] at htot
  have hfin : (Finset.univ.filter fun b : Fin (d ^ n) ↦ dAryGrayStep d n hd hn b = rLast).card =
      d := by omega
  exact hfin

/-! ### 4. Cyclic-shift parallel `d`-ary Gray code sweep (Section 3.4) -/

/-- Cyclic coordinate permutation `i ↦ (i + s - a) mod s` on `Fin s`. -/
def cyclicShiftPerm {s : ℕ} (hs : 1 ≤ s) (a : Fin s) : Equiv.Perm (Fin s) where
  toFun i := ⟨(i.1 + s - a.1) % s, Nat.mod_lt _ (by omega)⟩
  invFun j := ⟨(j.1 + a.1) % s, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext
    dsimp only
    have h1 : ((i.1 + s - a.1) % s + a.1) % s = (i.1 + s - a.1 + a.1) % s := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, Nat.sub_add_cancel (by omega : a.1 ≤ i.1 + s), Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  right_inv j := by
    ext
    dsimp only
    have h1 : ((j.1 + a.1) % s + s - a.1) % s = j.1 := by
      by_cases hj : j.1 + a.1 < s
      · rw [Nat.mod_eq_of_lt hj]
        have : j.1 + a.1 + s - a.1 = j.1 + s := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      · have hmod : (j.1 + a.1) % s = j.1 + a.1 - s := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : j.1 + a.1 - s + s - a.1 = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt j.2]
    exact h1

/-- Cyclically shifted `d`-ary Gray code for target lane `a : Fin s` (Section 3.4). -/
def cyclicShiftGrayCode (d s : ℕ) (hs : 1 ≤ s) (a : Fin s) (b : Fin (d ^ s)) : Fin s → ZMod d :=
  fun i ↦ dAryGrayCode d s b (cyclicShiftPerm hs a i)

theorem cyclicShiftGrayCode_zero {d s : ℕ} (hs : 1 ≤ s) (a : Fin s) (h : 0 < d ^ s) :
    cyclicShiftGrayCode d s hs a ⟨0, h⟩ = 0 := by
  ext i
  rw [cyclicShiftGrayCode, dAryGrayCode_zero]
  rfl

theorem cyclicShiftGrayCode_bijective {d s : ℕ} [NeZero d] (hs : 1 ≤ s) (a : Fin s) :
    Function.Bijective (cyclicShiftGrayCode d s hs a) := by
  have h1 : Function.Bijective (fun f : Fin s → ZMod d ↦ f ∘ cyclicShiftPerm hs a) :=
    (Equiv.arrowCongr (cyclicShiftPerm hs a) (Equiv.refl (ZMod d))).symm.bijective
  exact h1.comp (dAryGrayCode_bijective d s)

theorem cyclicShiftGrayCode_step {d s : ℕ} (hd : 1 < d) (hs : 1 ≤ s) (a : Fin s)
    (b : Fin (d ^ s)) :
    cyclicShiftGrayCode d s hs a
        ⟨(b.1 + 1) % d ^ s, Nat.mod_lt _ (pow_pos (by omega) s)⟩ =
      cyclicShiftGrayCode d s hs a b +
        Pi.single ((cyclicShiftPerm hs a).symm (dAryGrayStep d s hd hs b)) 1 := by
  ext i
  simp only [cyclicShiftGrayCode, dAryGrayCode_step hd hs b, Pi.add_apply, Pi.single_apply]
  congr 1
  by_cases h : cyclicShiftPerm hs a i = dAryGrayStep d s hd hs b
  · have hi : i = (cyclicShiftPerm hs a).symm (dAryGrayStep d s hd hs b) := by
      rw [← h, Equiv.symm_apply_apply]
    simp [hi]
  · have hi : i ≠ (cyclicShiftPerm hs a).symm (dAryGrayStep d s hd hs b) := by
      intro heq; apply h; rw [heq, Equiv.apply_symm_apply]
    simp [h, hi]

private theorem parallelGrayStep_disjoint {d N s k : ℕ} [NeZero d] (hd : 1 < d) (hs : 1 ≤ s)
    (hks : k ≤ s) (ctrl : Fin s → Fin N) (tgt : Fin k → Fin N)
    (hctrl : Function.Injective ctrl) (htgt : Function.Injective tgt)
    (hdisj : ∀ i j, ctrl i ≠ tgt j) (b : Fin (d ^ s)) {a₁ a₂ : Fin k} (hne : a₁ ≠ a₂) :
    Disjoint
      (QuditGate.sum (d := d)
        (ctrl ((cyclicShiftPerm hs ⟨a₁.1, by omega⟩).symm (dAryGrayStep d s hd hs b)))
        (tgt a₁) (hdisj _ a₁)).support
      (QuditGate.sum (d := d)
        (ctrl ((cyclicShiftPerm hs ⟨a₂.1, by omega⟩).symm (dAryGrayStep d s hd hs b)))
        (tgt a₂) (hdisj _ a₂)).support := by
  simp only [QuditGate.support_sum, Finset.disjoint_left, Finset.mem_insert,
    Finset.mem_singleton]
  intro w hw₁ hw₂
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
  · have hval := congr_arg Fin.val (hctrl h)
    simp only [cyclicShiftPerm, Equiv.coe_fn_symm_mk] at hval
    set p := (dAryGrayStep d s hd hs b).1
    have hp : p < s := (dAryGrayStep d s hd hs b).2
    have hm : ∀ x < s, (p + x) % s = if p + x < s then p + x else p + x - s := fun x hx ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm a₁.1 (by omega), hm a₂.1 (by omega)] at hval
    split_ifs at hval <;> exact hne (Fin.ext (by omega))
  · exact hdisj _ _ h
  · exact hdisj _ _ h.symm
  · exact hne (htgt h)

/-- Single parallel `SUM_d` layer of step `b` in the cyclic-shift Gray sweep across `k ≤ s`
disjoint targets `tgt` and `s` controls `ctrl`. -/
def parallelGrayStepLayer {d N s k : ℕ} [NeZero d] (hd : 1 < d) (hs : 1 ≤ s) (hks : k ≤ s)
    (ctrl : Fin s → Fin N) (tgt : Fin k → Fin N)
    (hctrl : Function.Injective ctrl) (htgt : Function.Injective tgt)
    (hdisj : ∀ i j, ctrl i ≠ tgt j) (b : Fin (d ^ s)) : QuditLayer d N :=
  ⟨(List.finRange k).map fun a ↦
      QuditGate.sum (ctrl ((cyclicShiftPerm hs ⟨a.1, by omega⟩).symm (dAryGrayStep d s hd hs b)))
        (tgt a) (hdisj _ a), by
    rw [List.pairwise_map]
    exact (List.nodup_finRange k).imp fun hne ↦
      parallelGrayStep_disjoint hd hs hks ctrl tgt hctrl htgt hdisj b hne⟩

/-- Parallel phase layer on `k` distinct target wires `tgt`. -/
noncomputable def parallelPhaseLayer {d N k : ℕ} [NeZero d] (tgt : Fin k → Fin N)
    (htgt : Function.Injective tgt) (θ : Fin k → ZMod d → ℝ) : QuditLayer d N :=
  ⟨(List.finRange k).map fun a ↦ QuditGate.single (tgt a) (phaseGate (θ a)), by
    rw [List.pairwise_map]
    exact (List.nodup_finRange k).imp fun h ↦ by simp [htgt.ne h]⟩

/-- Cyclic-shift parallel `d`-ary Gray code sweep over `k ≤ s` disjoint targets `tgt` and `s`
controls `ctrl`, executing all `d^s` combinations per target in exact depth `2 * d^s`. -/
noncomputable def parallelGraySweep {d N s k : ℕ} [NeZero d] (hd : 1 < d) (hs : 1 ≤ s)
    (hks : k ≤ s) (ctrl : Fin s → Fin N) (tgt : Fin k → Fin N)
    (hctrl : Function.Injective ctrl) (htgt : Function.Injective tgt)
    (hdisj : ∀ i j, ctrl i ≠ tgt j)
    (θ : Fin k → (Fin s → ZMod d) → ZMod d → ℝ) : QuditCircuit d N :=
  (List.finRange (d ^ s)).flatMap fun b ↦
    [parallelPhaseLayer tgt htgt (fun a ↦ θ a (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b)),
     parallelGrayStepLayer hd hs hks ctrl tgt hctrl htgt hdisj b]

theorem depth_parallelGraySweep {d N s k : ℕ} [NeZero d] (hd : 1 < d) (hs : 1 ≤ s) (hks : k ≤ s)
    (ctrl : Fin s → Fin N) (tgt : Fin k → Fin N)
    (hctrl : Function.Injective ctrl) (htgt : Function.Injective tgt)
    (hdisj : ∀ i j, ctrl i ≠ tgt j)
    (θ : Fin k → (Fin s → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.depth (parallelGraySweep hd hs hks ctrl tgt hctrl htgt hdisj θ) = 2 * d ^ s := by
  rw [QuditCircuit.depth_eq_length, parallelGraySweep, List.length_flatMap]
  simp [Nat.mul_comm]

private theorem size_flatMap {α : Type*} {d N : ℕ} [NeZero d] (L : List α)
    (f : α → QuditCircuit d N) :
    QuditCircuit.size (L.flatMap f) = (L.map fun x ↦ QuditCircuit.size (f x)).sum := by
  induction L with
  | nil => simp
  | cons a l ihl =>
    rw [List.flatMap_cons, QuditCircuit.size_append, ihl, List.map_cons, List.sum_cons]

theorem size_parallelGraySweep {d N s k : ℕ} [NeZero d] (hd : 1 < d) (hs : 1 ≤ s) (hks : k ≤ s)
    (ctrl : Fin s → Fin N) (tgt : Fin k → Fin N) (hctrl : Function.Injective ctrl)
    (htgt : Function.Injective tgt) (hdisj : ∀ i j, ctrl i ≠ tgt j)
    (θ : Fin k → (Fin s → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.size (parallelGraySweep hd hs hks ctrl tgt hctrl htgt hdisj θ) =
      2 * k * d ^ s := by
  rw [parallelGraySweep, size_flatMap]
  have h1 : ∀ b : Fin (d ^ s), QuditCircuit.size
      [parallelPhaseLayer tgt htgt (fun a ↦ θ a (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b)),
       parallelGrayStepLayer hd hs hks ctrl tgt hctrl htgt hdisj b] = 2 * k := fun _ ↦ by
    simp only [QuditCircuit.size_cons, QuditCircuit.size_nil, parallelPhaseLayer,
      parallelGrayStepLayer, List.length_map, List.length_finRange, add_zero]; ring
  simp only [h1, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; ring

theorem allGates_parallelGraySweep {d N s k : ℕ} [NeZero d] (hd : 1 < d) (hs : 1 ≤ s)
    (hks : k ≤ s) (ctrl : Fin s → Fin N) (tgt : Fin k → Fin N) (hctrl : Function.Injective ctrl)
    (htgt : Function.Injective tgt) (hdisj : ∀ i j, ctrl i ≠ tgt j)
    (θ : Fin k → (Fin s → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.AllGates (fun g ↦ g.support ⊆ Finset.univ.image ctrl ∪ Finset.univ.image tgt)
      (parallelGraySweep hd hs hks ctrl tgt hctrl htgt hdisj θ) := by
  rw [QuditCircuit.allGates_iff]; intro L hL g hg
  rcases List.mem_flatMap.mp hL with ⟨b, _, hLb⟩
  rcases List.mem_cons.mp hLb with rfl | hLb2
  · rcases List.mem_map.mp hg with ⟨a, _, rfl⟩; simp
  · rcases List.mem_singleton.mp hLb2 with rfl; rcases List.mem_map.mp hg with ⟨a, _, rfl⟩
    intro w hw; simp only [QuditGate.support_sum, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp

private theorem tracks_parallelPhaseLayer {d n m k : ℕ} [NeZero d]
    (st : Fin (n + m) → (Fin n → ZMod d))
    (tgt : Fin k → Fin (n + m)) (htgt : Function.Injective tgt)
    (θ : Fin k → ZMod d → ℝ) :
    Tracks [parallelPhaseLayer tgt htgt θ] st st
      (fun x ↦ ∑ a : Fin k, θ a (dotProduct (st (tgt a)) x)) := by
  have haux : ∀ (L : List (Fin k)) (hnd : L.Nodup),
      let lay : QuditLayer d (n + m) :=
        ⟨L.map fun a ↦ QuditGate.single (tgt a) (phaseGate (θ a)), by
          rw [List.pairwise_map]; exact hnd.imp fun h ↦ by simp [htgt.ne h]⟩
      Tracks [lay] st st (fun x ↦ (L.map fun a ↦ θ a (dotProduct (st (tgt a)) x)).sum) := by
    intro L hnd
    induction L with
    | nil =>
      intro lay
      refine tracks_of_forall fun x ↦ ?_
      simp [lay, QuditCircuit.eval_cons, Cslib.Quantum.unitaryEquiv_one]
    | cons a l ihl =>
      have hnd' := List.nodup_cons.mp hnd
      intro lay
      refine tracks_of_forall fun x ↦ ?_
      have hlay : lay.eval =
          (QuditLayer.mk (l.map fun a' ↦ QuditGate.single (tgt a') (phaseGate (θ a')))
            (by rw [List.pairwise_map]; exact hnd'.2.imp fun h ↦ by simp [htgt.ne h])).eval *
          (QuditGate.single (tgt a) (phaseGate (θ a))).eval :=
        QuditLayer.eval_gates_cons _ _ _
      simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, hlay,
        Cslib.Quantum.unitaryEquiv_mul]
      have h1 := (tracks_phaseGate st (tgt a) (θ a)).apply x
      simp only [QuditCircuit.eval_ofGate] at h1
      rw [h1, map_smul]
      have h2 := (ihl hnd'.2).apply x
      simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul] at h2
      rw [h2, smul_smul, ← Complex.exp_add]
      simp [mul_add]
  refine tracks_congr (haux (List.finRange k) (List.nodup_finRange k)) rfl ?_
  ext x
  rw [← List.sum_toFinset _ (List.nodup_finRange k)]
  have hto : (List.finRange k).toFinset = Finset.univ := by ext a; simp
  rw [hto]

private theorem tracks_parallelGrayStepLayer {d n m s k : ℕ} [NeZero d]
    (hd : 1 < d) (hs : 1 ≤ s) (hks : k ≤ s)
    (ctrl : Fin s → Fin (n + m)) (tgt : Fin k → Fin (n + m))
    (hctrl : Function.Injective ctrl) (htgt : Function.Injective tgt)
    (hdisj : ∀ i j, ctrl i ≠ tgt j) (b : Fin (d ^ s))
    (st : Fin (n + m) → (Fin n → ZMod d)) :
    let stepWire : Fin k → Fin (n + m) := fun a ↦
      ctrl ((cyclicShiftPerm hs ⟨a.1, by omega⟩).symm (dAryGrayStep d s hd hs b))
    Tracks [parallelGrayStepLayer hd hs hks ctrl tgt hctrl htgt hdisj b] st
      (fun w ↦ if h : ∃ a : Fin k, tgt a = w then st w + st (stepWire h.choose) else st w) 0 := by
  intro stepWire
  have haux : ∀ (L : List (Fin k)) (hnd : L.Nodup) (st' : Fin (n + m) → (Fin n → ZMod d)),
      (∀ a ∈ L, st' (stepWire a) = st (stepWire a)) →
      let lay : QuditLayer d (n + m) :=
        ⟨L.map fun a ↦ QuditGate.sum (stepWire a) (tgt a) (hdisj _ a), by
          rw [List.pairwise_map]
          exact hnd.imp fun hne ↦
            parallelGrayStep_disjoint hd hs hks ctrl tgt hctrl htgt hdisj b hne⟩
      Tracks [lay] st'
        (fun w ↦ if h : ∃ a ∈ L, tgt a = w then st' w + st (stepWire h.choose) else st' w) 0 := by
    intro L
    induction L with
    | nil =>
      intro _ st' _ lay
      refine tracks_of_forall fun x ↦ ?_
      simp [lay, QuditCircuit.eval_cons, Cslib.Quantum.unitaryEquiv_one]
    | cons a l ihl =>
      intro hnd st' hst' lay
      have hnd' := List.nodup_cons.mp hnd
      refine tracks_of_forall fun x ↦ ?_
      have hlay : lay.eval =
          (QuditLayer.mk (l.map fun a' ↦ QuditGate.sum (stepWire a') (tgt a') (hdisj _ a'))
            (by
              rw [List.pairwise_map]
              exact (List.pairwise_map.mp lay.disjoint).of_cons)).eval *
          (QuditGate.sum (stepWire a) (tgt a) (hdisj _ a)).eval :=
        QuditLayer.eval_gates_cons _ _ _
      simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, hlay,
        Cslib.Quantum.unitaryEquiv_mul]
      have h1 := (tracks_sum st' (stepWire a) (tgt a) (hdisj _ a)).apply x
      simp only [QuditCircuit.eval_ofGate, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_smul] at h1
      rw [h1]
      have hst_next : ∀ a' ∈ l,
          Function.update st' (tgt a) (st' (tgt a) + st' (stepWire a)) (stepWire a') =
            st (stepWire a') := fun a' ha' ↦ by
        rw [Function.update_of_ne (hdisj _ a)]
        exact hst' a' (List.mem_cons_of_mem _ ha')
      have h2 := (ihl hnd'.2 _ hst_next).apply x
      simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, Pi.zero_apply,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h2
      rw [h2]
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      congr 1
      ext w
      congr 1
      by_cases hw : w = tgt a
      · subst hw
        have hnotl : ¬ ∃ a' ∈ l, tgt a' = tgt a := by
          rintro ⟨a', ha', heq⟩
          exact hnd'.1 ((htgt heq) ▸ ha')
        have hex : ∃ a' ∈ a :: l, tgt a' = tgt a := ⟨a, List.mem_cons_self, rfl⟩
        have hch : hex.choose = a := htgt hex.choose_spec.2
        simp only [hnotl, hex, ↓reduceDIte, hch, Function.update_self, hst' a List.mem_cons_self]
      · rw [Function.update_of_ne hw]
        by_cases hwl : ∃ a' ∈ l, tgt a' = w
        · have hex : ∃ a' ∈ a :: l, tgt a' = w :=
            ⟨hwl.choose, List.mem_cons_of_mem _ hwl.choose_spec.1, hwl.choose_spec.2⟩
          have hch : hex.choose = hwl.choose :=
            htgt (hex.choose_spec.2.trans hwl.choose_spec.2.symm)
          simp only [hwl, hex, ↓reduceDIte, hch]
        · have hnot : ¬ ∃ a' ∈ a :: l, tgt a' = w := by
            rintro ⟨a', ha', heq⟩
            rcases List.mem_cons.mp ha' with rfl | hl'
            · exact hw heq.symm
            · exact hwl ⟨a', hl', heq⟩
          simp only [hwl, hnot, ↓reduceDIte]
  refine tracks_congr (haux (List.finRange k) (List.nodup_finRange k) st fun _ _ ↦ rfl) ?_ rfl
  ext w j
  by_cases hw : ∃ a : Fin k, tgt a = w
  · have hwl : ∃ a ∈ List.finRange k, tgt a = w := ⟨hw.choose, List.mem_finRange _, hw.choose_spec⟩
    have hch : hwl.choose = hw.choose := htgt (hwl.choose_spec.2.trans hw.choose_spec.symm)
    simp only [hwl, hw, ↓reduceDIte, hch]
  · have hnot : ¬ ∃ a ∈ List.finRange k, tgt a = w := fun ⟨a, _, ha⟩ ↦ hw ⟨a, ha⟩
    simp only [hnot, hw, ↓reduceDIte]

/-- Exact linear-phase tracking for `parallelGraySweep`: every target wire `tgt a` sweeps across
all `d^s` linear combinations `st (tgt a) + ∑ i, c i • st (ctrl i)` and returns cleanly to `st`. -/
theorem tracks_parallelGraySweep {d n m s k : ℕ} [NeZero d] (hd : 1 < d) (hs : 1 ≤ s)
    (hks : k ≤ s) (ctrl : Fin s → Fin (n + m)) (tgt : Fin k → Fin (n + m))
    (hctrl : Function.Injective ctrl) (htgt : Function.Injective tgt)
    (hdisj : ∀ i j, ctrl i ≠ tgt j)
    (st : Fin (n + m) → (Fin n → ZMod d))
    (θ : Fin k → (Fin s → ZMod d) → ZMod d → ℝ) :
    Tracks (parallelGraySweep hd hs hks ctrl tgt hctrl htgt hdisj θ) st st
      (fun x ↦ ∑ a : Fin k, ∑ c : Fin s → ZMod d,
        θ a c (dotProduct (st (tgt a) + ∑ i : Fin s, c i • st (ctrl i)) x)) := by
  let stateAt : ℕ → Fin (n + m) → (Fin n → ZMod d) := fun t w ↦
    if h : ∃ a : Fin k, tgt a = w then
      let a := h.choose
      let b : Fin (d ^ s) := ⟨t % d ^ s, Nat.mod_lt _ (pow_pos (by omega) s)⟩
      st w + ∑ i : Fin s, cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b i • st (ctrl i)
    else st w
  have h0 : ∀ (a : Fin s) (hp : 0 < d ^ s) (i : Fin s),
      cyclicShiftGrayCode d s hs a ⟨0, hp⟩ i = 0 := fun a hp i ↦
    congr_fun (cyclicShiftGrayCode_zero hs a hp) i
  have hstate0 : stateAt 0 = st := by
    ext w j; simp only [stateAt]; split_ifs with h
    · simp only [Nat.zero_mod, Pi.add_apply, h0, zero_smul, Pi.zero_apply, Finset.sum_const_zero,
        add_zero]
    · rfl
  have hstate_end : stateAt (d ^ s) = st := by
    ext w j; simp only [stateAt]; split_ifs with h
    · simp only [Nat.mod_self, Pi.add_apply, h0, zero_smul, Pi.zero_apply, Finset.sum_const_zero,
        add_zero]
    · rfl
  have hstate_ctrl : ∀ t (i : Fin s), stateAt t (ctrl i) = st (ctrl i) := fun t i ↦ by
    simp only [stateAt]
    have hnot : ¬ ∃ a : Fin k, tgt a = ctrl i := fun ⟨a, ha⟩ ↦ hdisj i a ha.symm
    simp only [hnot, ↓reduceDIte]
  have hstep : ∀ t (ht : t < d ^ s),
      let b : Fin (d ^ s) := ⟨t, ht⟩
      Tracks
        [parallelPhaseLayer tgt htgt
          (fun a ↦ θ a (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b)),
         parallelGrayStepLayer hd hs hks ctrl tgt hctrl htgt hdisj b]
        (stateAt t) (stateAt (t + 1))
        (fun x ↦ ∑ a : Fin k,
          θ a (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b)
            (dotProduct (st (tgt a) + ∑ i : Fin s,
              cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b i • st (ctrl i)) x)) := by
    intro t ht b
    have hph := tracks_parallelPhaseLayer (stateAt t) tgt htgt
      (fun a ↦ θ a (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b))
    have hst := tracks_parallelGrayStepLayer hd hs hks ctrl tgt hctrl htgt hdisj b (stateAt t)
    have hcomb := tracks_append hph hst
    refine tracks_congr hcomb ?_ ?_
    · ext w j
      by_cases hw : ∃ a : Fin k, tgt a = w
      · rcases hw with ⟨a, rfl⟩
        have hex : ∃ a' : Fin k, tgt a' = tgt a := ⟨a, rfl⟩
        have hch : hex.choose = a := htgt hex.choose_spec
        simp only [hex, ↓reduceDIte, hch, stateAt, hstate_ctrl]
        have htmod : t % d ^ s = t := Nat.mod_eq_of_lt ht
        have hnext : (⟨(t + 1) % d ^ s, Nat.mod_lt _ (pow_pos (by omega) s)⟩ : Fin (d ^ s)) =
            ⟨(b.1 + 1) % d ^ s, Nat.mod_lt _ (pow_pos (by omega) s)⟩ := rfl
        have hcur : (⟨t % d ^ s, Nat.mod_lt _ (pow_pos (by omega) s)⟩ : Fin (d ^ s)) = b :=
          Fin.ext htmod
        rw [hcur, hnext, cyclicShiftGrayCode_step hd hs ⟨a.1, by omega⟩ b]
        set p : Fin s := (cyclicShiftPerm hs ⟨a.1, by omega⟩).symm (dAryGrayStep d s hd hs b)
        have hsum : (∑ i : Fin s,
            ((cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b + Pi.single p 1 : Fin s → ZMod d) i) •
              st (ctrl i)) =
            (∑ i : Fin s, cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b i • st (ctrl i)) +
              st (ctrl p) := by
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single p]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro hp; exact absurd (Finset.mem_univ p) hp
        rw [hsum, add_assoc]
      · simp only [hw, ↓reduceDIte, stateAt]
    · ext x
      simp only [Pi.add_apply, Pi.zero_apply, add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hex : ∃ a' : Fin k, tgt a' = tgt a := ⟨a, rfl⟩
      have hch : hex.choose = a := htgt hex.choose_spec
      have hcur : (⟨t % d ^ s, Nat.mod_lt _ (pow_pos (by omega) s)⟩ : Fin (d ^ s)) = b :=
        Fin.ext (Nat.mod_eq_of_lt ht)
      simp only [stateAt, hex, ↓reduceDIte, hch, hcur]
  have hpref : ∀ t (ht : t ≤ d ^ s),
      Tracks
        (((List.finRange (d ^ s)).take t).flatMap fun b ↦
          [parallelPhaseLayer tgt htgt
            (fun a ↦ θ a (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b)),
           parallelGrayStepLayer hd hs hks ctrl tgt hctrl htgt hdisj b])
        (stateAt 0) (stateAt t)
        (fun x ↦ ∑ b ∈ Finset.univ.filter (fun b : Fin (d ^ s) ↦ b.1 < t), ∑ a : Fin k,
          θ a (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b)
            (dotProduct (st (tgt a) + ∑ i : Fin s,
              cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩ b i • st (ctrl i)) x)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine tracks_congr (tracks_nil (stateAt 0)) rfl ?_
      ext x; simp
    | succ t iht =>
      intro ht
      have htake : (List.finRange (d ^ s)).take (t + 1) =
          (List.finRange (d ^ s)).take t ++ [⟨t, ht⟩] := by
        have hlen : t < (List.finRange (d ^ s)).length := by simp; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlen]
        simp [List.getElem_finRange]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine tracks_congr (tracks_append (iht (by omega)) (hstep t ht)) rfl ?_
      ext x
      simp only [Pi.add_apply]
      have hfilt : Finset.univ.filter (fun b : Fin (d ^ s) ↦ b.1 < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter (fun b : Fin (d ^ s) ↦ b.1 < t)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨t, ht⟩ : Fin (d ^ s)) ∉
          Finset.univ.filter (fun b : Fin (d ^ s) ↦ b.1 < t) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  have hfull := hpref (d ^ s) le_rfl
  rw [show (List.finRange (d ^ s)).take (d ^ s) = List.finRange (d ^ s) by
    rw [List.take_of_length_le]; simp] at hfull
  rw [hstate0, hstate_end] at hfull
  refine tracks_congr hfull rfl ?_
  ext x
  have huniv : Finset.univ.filter (fun b : Fin (d ^ s) ↦ b.1 < d ^ s) = Finset.univ := by
    ext b; simp
  rw [huniv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let e : Fin (d ^ s) ≃ (Fin s → ZMod d) :=
    Equiv.ofBijective (cyclicShiftGrayCode d s hs ⟨a.1, by omega⟩)
      (cyclicShiftGrayCode_bijective hs ⟨a.1, by omega⟩)
  exact Equiv.sum_comp e fun c ↦
    θ a c (dotProduct (st (tgt a) + ∑ i : Fin s, c i • st (ctrl i)) x)

/-! ### 5. Lemma 2 and Algorithm 1 (`alg:quditphasegaeget`, `main.tex:391-421`) -/

/-- Gate-set predicate for Lemma 2 and Algorithm 1: only `SUM_d` and `R_{d,z}` gates. -/
inductive IsRzOrSumGate {d N : ℕ} [NeZero d] : QuditGate d N → Prop
  | sum (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) : IsRzOrSumGate (QuditGate.sum ctrl tgt hne)
  | rz (w : Fin N) (θ : ZMod d → ℝ) : IsRzOrSumGate (QuditGate.single w (rzGate θ))

/-- Embed a prefix vector `c : Fin m.1 → ZMod d` into a projective representative in
`projRepsAt d n m`: entries `< m` are `c`, entry `m` is `1`, entries `> m` are `0`. -/
def projRepOfPrefix {d n : ℕ} (m : Fin n) (c : Fin m.1 → ZMod d) : Fin n → ZMod d :=
  fun i ↦ if h : i.1 < m.1 then c ⟨i.1, h⟩ else if i = m then 1 else 0

theorem projRepOfPrefix_mem {d n : ℕ} [NeZero d] (m : Fin n) (c : Fin m.1 → ZMod d) :
    projRepOfPrefix m c ∈ projRepsAt d n m := by
  rw [mem_projRepsAt]
  simp only [projRepOfPrefix]
  refine ⟨by simp, fun j hj ↦ ?_⟩
  have hnotlt : ¬ j.1 < m.1 := by
    have : m.1 < j.1 := hj
    omega
  have hne : j ≠ m := ne_of_gt hj
  simp [hnotlt, hne]

theorem projRepOfPrefix_zero {d n : ℕ} (m : Fin n) :
    projRepOfPrefix (d := d) m 0 = Pi.single m 1 := by
  ext i
  simp only [projRepOfPrefix, Pi.zero_apply, Pi.single_apply]
  split_ifs with h1 h2
  · subst h2; exact absurd h1 (lt_irrefl _)
  · rfl
  · rfl
  · rfl

theorem projRepOfPrefix_add_single {d n : ℕ} (m : Fin n) (c : Fin m.1 → ZMod d) (r : Fin m.1) :
    projRepOfPrefix m (c + Pi.single r 1) =
      projRepOfPrefix m c + Pi.single ⟨r.1, lt_trans r.2 m.2⟩ 1 := by
  ext i
  simp only [projRepOfPrefix, Pi.add_apply, Pi.single_apply]
  by_cases hi : i.1 < m.1
  · simp only [hi, ↓reduceDIte]
    by_cases hir : (⟨i.1, hi⟩ : Fin m.1) = r
    · have hi' : i = ⟨r.1, lt_trans r.2 m.2⟩ := Fin.ext (by simpa using congr_arg Fin.val hir)
      simp [hi']
    · have hi' : i ≠ ⟨r.1, lt_trans r.2 m.2⟩ := fun h ↦
        hir (Fin.ext (by simpa using congr_arg Fin.val h))
      simp [hir, hi']
  · have hi' : i ≠ ⟨r.1, lt_trans r.2 m.2⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    simp only [hi, ↓reduceDIte, hi', ↓reduceIte, add_zero]

theorem projRepOfPrefix_bijective {d n : ℕ} [NeZero d] (m : Fin n) :
    Function.Bijective (fun c : Fin m.1 → ZMod d ↦
      (⟨projRepOfPrefix m c, projRepOfPrefix_mem m c⟩ : {v // v ∈ projRepsAt d n m})) := by
  constructor
  · intro c₁ c₂ h
    have hval := congr_arg Subtype.val h
    ext r
    have hr := congr_fun hval ⟨r.1, lt_trans r.2 m.2⟩
    simpa [projRepOfPrefix, r.2] using hr
  · rintro ⟨v, hv⟩
    rw [mem_projRepsAt] at hv
    refine ⟨fun r ↦ v ⟨r.1, lt_trans r.2 m.2⟩, Subtype.ext ?_⟩
    ext i
    simp only [projRepOfPrefix]
    split_ifs with h1 h2
    · rfl
    · subst h2; exact hv.1.symm
    · have hgt : m < i := by
        change m.1 < i.1
        have hne : i.1 ≠ m.1 := fun h ↦ h2 (Fin.ext h)
        omega
      exact (hv.2 i hgt).symm

/-- Sequential Gray-code circuit synthesizing all projective lines in `projRepsAt d n m`
(target wire `m`, controls `0 .. m-1`), using `0` `SUM_d` gates if `m = 0` and `d^m` `SUM_d`
gates if `m ≥ 1`, and `d^m` `R_{d,z}` gates. -/
noncomputable def grayBlockCircuit (d n : ℕ) [NeZero d] (hd : 1 < d) (m : Fin n)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) : QuditCircuit d n :=
  if hm : 1 ≤ m.1 then
    (List.finRange (d ^ m.1)).flatMap fun b ↦
      let v := projRepOfPrefix m (dAryGrayCode d m.1 b)
      let ctrl : Fin n := ⟨(dAryGrayStep d m.1 hd hm b).1,
        lt_trans (dAryGrayStep d m.1 hd hm b).2 m.2⟩
      have hne : ctrl ≠ m := by
        intro h; have := congr_arg Fin.val h; dsimp [ctrl] at this
        have := (dAryGrayStep d m.1 hd hm b).2; omega
      QuditCircuit.ofGate (QuditGate.single m (rzGate (θ v))) ++
        QuditCircuit.ofGate (QuditGate.sum ctrl m hne)
  else
    QuditCircuit.ofGate (QuditGate.single m (rzGate (θ (Pi.single m 1))))

theorem allGates_grayBlockCircuit {d n : ℕ} [NeZero d] (hd : 1 < d) (m : Fin n)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.AllGates IsRzOrSumGate (grayBlockCircuit d n hd m θ) := by
  unfold grayBlockCircuit
  split_ifs with hm
  · rw [QuditCircuit.allGates_iff]
    intro L hL g hg
    rw [List.mem_flatMap] at hL
    rcases hL with ⟨b, _, hb⟩
    simp only [QuditCircuit.ofGate_eq, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;>
      simp only [QuditLayer.gates_singleton, List.mem_singleton] at hg <;> subst hg
    · exact IsRzOrSumGate.rz _ _
    · exact IsRzOrSumGate.sum _ _ _
  · rw [QuditCircuit.allGates_ofGate]
    exact IsRzOrSumGate.rz _ _

private theorem sumCount_flatMap {α : Type*} {d N : ℕ} [NeZero d] (L : List α)
    (f : α → QuditCircuit d N) :
    QuditCircuit.sumCount (L.flatMap f) = (L.map fun x ↦ QuditCircuit.sumCount (f x)).sum := by
  induction L with
  | nil => simp
  | cons a l ihl =>
    rw [List.flatMap_cons, QuditCircuit.sumCount_append, ihl, List.map_cons, List.sum_cons]

private theorem singleCount_flatMap {α : Type*} {d N : ℕ} [NeZero d] (L : List α)
    (f : α → QuditCircuit d N) :
    QuditCircuit.singleCount (L.flatMap f) =
      (L.map fun x ↦ QuditCircuit.singleCount (f x)).sum := by
  induction L with
  | nil => simp
  | cons a l ihl =>
    rw [List.flatMap_cons, QuditCircuit.singleCount_append, ihl, List.map_cons, List.sum_cons]

theorem sumCount_grayBlockCircuit {d n : ℕ} [NeZero d] (hd : 1 < d) (m : Fin n)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.sumCount (grayBlockCircuit d n hd m θ) =
      if m.1 = 0 then 0 else d ^ m.1 := by
  unfold grayBlockCircuit
  split_ifs with hm h0
  · omega
  · rw [sumCount_flatMap]
    simp
  · simp
  · omega

theorem singleCount_grayBlockCircuit {d n : ℕ} [NeZero d] (hd : 1 < d) (m : Fin n)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.singleCount (grayBlockCircuit d n hd m θ) = d ^ m.1 := by
  unfold grayBlockCircuit
  split_ifs with hm
  · rw [singleCount_flatMap]
    simp
  · have hm0 : m.1 = 0 := by omega
    simp [hm0]

theorem tracks_grayBlockCircuit {d n : ℕ} [NeZero d] (hd : 1 < d) (m : Fin n)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) (hθ0 : ∀ v, θ v 0 = 0) :
    Tracks (m := 0) (grayBlockCircuit d n hd m θ)
      (initWireState d n 0) (initWireState d n 0)
      (fun x ↦ ∑ v ∈ projRepsAt d n m, θ v (dotProduct v x)) := by
  unfold grayBlockCircuit
  split_ifs with hm
  · let stateAt : ℕ → Fin (n + 0) → (Fin n → ZMod d) := fun t ↦
      let b : Fin (d ^ m.1) := ⟨t % d ^ m.1, Nat.mod_lt _ (pow_pos (by omega) m.1)⟩
      Function.update (initWireState d n 0) m (projRepOfPrefix m (dAryGrayCode d m.1 b))
    have hst0 : stateAt 0 = initWireState d n 0 := by
      ext w j
      simp only [stateAt]
      by_cases hw : w = m
      · subst w
        simp only [Function.update_self, Nat.zero_mod]
        rw [dAryGrayCode_zero, projRepOfPrefix_zero, initWireState_apply]
        simp [m.2]
      · simp [hw]
    have hst_end : stateAt (d ^ m.1) = initWireState d n 0 := by
      ext w j
      simp only [stateAt]
      by_cases hw : w = m
      · subst w
        simp only [Function.update_self, Nat.mod_self]
        rw [dAryGrayCode_zero, projRepOfPrefix_zero, initWireState_apply]
        simp [m.2]
      · simp [hw]
    have hstep : ∀ t (ht : t < d ^ m.1),
        let b : Fin (d ^ m.1) := ⟨t, ht⟩
        let v := projRepOfPrefix m (dAryGrayCode d m.1 b)
        let ctrl : Fin n := ⟨(dAryGrayStep d m.1 hd hm b).1,
          lt_trans (dAryGrayStep d m.1 hd hm b).2 m.2⟩
        have hne : ctrl ≠ m := by
          intro h; have := congr_arg Fin.val h; dsimp [ctrl] at this
          have := (dAryGrayStep d m.1 hd hm b).2; omega
        Tracks (m := 0)
          (QuditCircuit.ofGate (QuditGate.single m (rzGate (θ v))) ++
            QuditCircuit.ofGate (QuditGate.sum ctrl m hne))
          (stateAt t) (stateAt (t + 1)) (fun x ↦ θ v (dotProduct v x)) := by
      intro t ht b v ctrl hne
      have h1 := tracks_rzGate (m := 0) (stateAt t) m (θ v)
      have h2 := tracks_sum (m := 0) (stateAt t) ctrl m hne
      refine tracks_congr (tracks_append h1 h2) ?_ ?_
      · ext w j
        have htmod : t % d ^ m.1 = t := Nat.mod_eq_of_lt ht
        have hcur : (⟨t % d ^ m.1, Nat.mod_lt _ (pow_pos (by omega) m.1)⟩ : Fin (d ^ m.1)) = b :=
          Fin.ext htmod
        by_cases hw : w = m
        · subst w
          simp only [stateAt, Function.update_self, Function.update_of_ne hne, hcur,
            initWireState_apply, ctrl.2, ↓reduceDIte]
          have hnext : (⟨(t + 1) % d ^ m.1, Nat.mod_lt _ (pow_pos (by omega) m.1)⟩ :
              Fin (d ^ m.1)) =
              ⟨(b.1 + 1) % d ^ m.1, Nat.mod_lt _ (pow_pos (by omega) m.1)⟩ := rfl
          rw [hnext, dAryGrayCode_step hd hm b, projRepOfPrefix_add_single]
        · simp [stateAt, hw]
      · ext x
        have hcur : (⟨t % d ^ m.1, Nat.mod_lt _ (pow_pos (by omega) m.1)⟩ : Fin (d ^ m.1)) = b :=
          Fin.ext (Nat.mod_eq_of_lt ht)
        simp only [Pi.add_apply, Pi.zero_apply, add_zero, stateAt, Function.update_self, hcur]
        split_ifs with h0
        · rw [h0, hθ0]
        · rfl
    have hpref : ∀ t (ht : t ≤ d ^ m.1),
        Tracks (m := 0)
          (((List.finRange (d ^ m.1)).take t).flatMap fun b ↦
            let v := projRepOfPrefix m (dAryGrayCode d m.1 b)
            let ctrl : Fin n := ⟨(dAryGrayStep d m.1 hd hm b).1,
              lt_trans (dAryGrayStep d m.1 hd hm b).2 m.2⟩
            have hne : ctrl ≠ m := by
              intro h; have := congr_arg Fin.val h; dsimp [ctrl] at this
              have := (dAryGrayStep d m.1 hd hm b).2; omega
            QuditCircuit.ofGate (QuditGate.single m (rzGate (θ v))) ++
              QuditCircuit.ofGate (QuditGate.sum ctrl m hne))
          (stateAt 0) (stateAt t)
          (fun x ↦ ∑ b ∈ Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t),
            θ (projRepOfPrefix m (dAryGrayCode d m.1 b))
              (dotProduct (projRepOfPrefix m (dAryGrayCode d m.1 b)) x)) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine tracks_congr (tracks_nil (stateAt 0)) rfl ?_
        ext x; simp
      | succ t iht =>
        intro ht
        have htake : (List.finRange (d ^ m.1)).take (t + 1) =
            (List.finRange (d ^ m.1)).take t ++ [⟨t, ht⟩] := by
          have hlen : t < (List.finRange (d ^ m.1)).length := by simp; omega
          rw [List.take_add_one, List.getElem?_eq_getElem hlen]
          simp [List.getElem_finRange]
        rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine tracks_congr (tracks_append (iht (by omega)) (hstep t ht)) rfl ?_
        ext x
        simp only [Pi.add_apply]
        have hfilt : Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t + 1) =
            insert ⟨t, ht⟩ (Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t)) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨t, ht⟩ : Fin (d ^ m.1)) ∉
            Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t) := by simp
        rw [hfilt, Finset.sum_insert hnotmem, add_comm]
    have hfull := hpref (d ^ m.1) le_rfl
    rw [show (List.finRange (d ^ m.1)).take (d ^ m.1) = List.finRange (d ^ m.1) by
      rw [List.take_of_length_le]; simp] at hfull
    rw [hst0, hst_end] at hfull
    refine tracks_congr hfull rfl ?_
    ext x
    have huniv : Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < d ^ m.1) = Finset.univ := by
      ext b; simp
    rw [huniv]
    have hbij : Function.Bijective (fun b : Fin (d ^ m.1) ↦
        (⟨projRepOfPrefix m (dAryGrayCode d m.1 b), projRepOfPrefix_mem m _⟩ :
          {v // v ∈ projRepsAt d n m})) :=
      (projRepOfPrefix_bijective m).comp (dAryGrayCode_bijective d m.1)
    let e : Fin (d ^ m.1) ≃ {v // v ∈ projRepsAt d n m} := Equiv.ofBijective _ hbij
    rw [← Finset.sum_attach (projRepsAt d n m)]
    exact Equiv.sum_comp e fun v ↦ θ v.1 (dotProduct v.1 x)
  · have hm0 : m.1 = 0 := by omega
    have hset : projRepsAt d n m = {Pi.single m 1} := by
      ext v
      rw [mem_projRepsAt, Finset.mem_singleton]
      constructor
      · rintro ⟨hv1, hv0⟩
        ext i
        by_cases hi : i = m
        · subst hi; simp [hv1]
        · have hgt : m < i := by
            change m.1 < i.1; have : i.1 ≠ m.1 := fun h ↦ hi (Fin.ext h); omega
          simp [Pi.single_eq_of_ne hi, hv0 i hgt]
      · rintro rfl
        refine ⟨by simp, fun j hj ↦ ?_⟩
        simp [Pi.single_eq_of_ne (ne_of_gt hj)]
    refine tracks_congr (tracks_rzGate (m := 0) (initWireState d n 0) m (θ (Pi.single m 1))) rfl ?_
    ext x
    rw [hset, Finset.sum_singleton]
    simp only [initWireState_apply, m.2, ↓reduceDIte]
    split_ifs with h0
    · rw [h0, hθ0]
    · rfl

/-- Full Algorithm 1 (`alg:quditphasegaeget`) Gray-code circuit synthesizing all projective lines
in `projReps d n`. -/
noncomputable def diagGrayCircuit (d n : ℕ) [NeZero d] (hd : 1 < d)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) : QuditCircuit d n :=
  (List.finRange n).flatMap fun m ↦ grayBlockCircuit d n hd m θ

theorem allGates_diagGrayCircuit {d n : ℕ} [NeZero d] (hd : 1 < d)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.AllGates IsRzOrSumGate (diagGrayCircuit d n hd θ) := by
  rw [QuditCircuit.allGates_iff]
  intro L hL g hg
  rw [diagGrayCircuit, List.mem_flatMap] at hL
  rcases hL with ⟨m, _, hm⟩
  exact (QuditCircuit.allGates_iff _ _).mp (allGates_grayBlockCircuit hd m θ) L hm g hg

private theorem sum_range_pow_geom {d : ℕ} (hd : 1 < d) (t : ℕ) :
    (d - 1) * (∑ k ∈ Finset.range t, d ^ k) = d ^ t - 1 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (d - 1) * d ^ k = d ^ (k + 1) - d ^ k := by rw [Nat.sub_mul, one_mul, ← pow_succ']
    have hle1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    have hle2 : d ^ k ≤ d ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [h1]; omega

theorem sumCount_diagGrayCircuit {d n : ℕ} [NeZero d] (hd : 1 < d) (hn : 1 ≤ n)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.sumCount (diagGrayCircuit d n hd θ) = (d ^ n - d) / (d - 1) := by
  rw [diagGrayCircuit, sumCount_flatMap]
  have hsum : ((List.finRange n).map fun m ↦
      QuditCircuit.sumCount (grayBlockCircuit d n hd m θ)).sum =
      ∑ k ∈ Finset.range n, if k = 0 then 0 else d ^ k := by
    simp_rw [sumCount_grayBlockCircuit]
    rw [← List.sum_toFinset _ (List.nodup_finRange n),
      show (List.finRange n).toFinset = Finset.univ by ext m; simp]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then 0 else d ^ k) n
  have hsplit : (∑ k ∈ Finset.range n, if k = 0 then 0 else d ^ k) + 1 =
      ∑ k ∈ Finset.range n, d ^ k := by
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    simp only [↓reduceIte, zero_add, pow_zero]
    have hrest : ∑ k ∈ (Finset.range n).erase 0, (if k = 0 then 0 else d ^ k) =
        ∑ k ∈ (Finset.range n).erase 0, d ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [hrest, add_comm]
  have hgeom := sum_range_pow_geom hd n
  have hmul : (d - 1) * (∑ k ∈ Finset.range n, if k = 0 then 0 else d ^ k) = d ^ n - d := by
    have hle : d ≤ d ^ n := by
      conv_lhs => rw [← pow_one d]
      exact Nat.pow_le_pow_right (by omega) hn
    rw [← hsplit, mul_add, mul_one] at hgeom
    omega
  rw [hsum, ← hmul, Nat.mul_div_cancel_left _ (by omega)]

theorem singleCount_diagGrayCircuit {d n : ℕ} [NeZero d] (hd : 1 < d)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) :
    QuditCircuit.singleCount (diagGrayCircuit d n hd θ) = (d ^ n - 1) / (d - 1) := by
  rw [diagGrayCircuit, singleCount_flatMap]
  have hsum : ((List.finRange n).map fun m ↦
      QuditCircuit.singleCount (grayBlockCircuit d n hd m θ)).sum =
      ∑ k ∈ Finset.range n, d ^ k := by
    simp_rw [singleCount_grayBlockCircuit]
    rw [← List.sum_toFinset _ (List.nodup_finRange n),
      show (List.finRange n).toFinset = Finset.univ by ext m; simp]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ d ^ k) n
  rw [hsum, ← sum_range_pow_geom hd n, Nat.mul_div_cancel_left _ (by omega)]

theorem tracks_diagGrayCircuit {d n : ℕ} [NeZero d] (hd : 1 < d)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) (hθ0 : ∀ v, θ v 0 = 0) :
    Tracks (m := 0) (diagGrayCircuit d n hd θ) (initWireState d n 0) (initWireState d n 0)
      (fun x ↦ ∑ v ∈ projReps d n, θ v (dotProduct v x)) := by
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      Tracks (m := 0) (L.flatMap fun m ↦ grayBlockCircuit d n hd m θ)
        (initWireState d n 0) (initWireState d n 0)
        (fun x ↦ ∑ m ∈ L.toFinset, ∑ v ∈ projRepsAt d n m, θ v (dotProduct v x)) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine tracks_congr (tracks_nil _) rfl ?_
      ext x; simp
    | cons m ms ih =>
      intro hnd
      have hnd' := List.nodup_cons.mp hnd
      rw [List.flatMap_cons]
      refine tracks_congr
        (tracks_append (tracks_grayBlockCircuit hd m θ hθ0) (ih hnd'.2)) rfl ?_
      ext x
      have hnot : m ∉ ms.toFinset := by simpa using hnd'.1
      simp [List.toFinset_cons, Finset.sum_insert hnot]
  refine tracks_congr (haux (List.finRange n) (List.nodup_finRange n)) rfl ?_
  ext x
  have hto : (List.finRange n).toFinset = Finset.univ := by ext m; simp
  rw [hto, projReps_eq_biUnion_projRepsAt,
    Finset.sum_biUnion (projRepsAt_pairwiseDisjoint d n hd)]

theorem eval_diagGrayCircuit {d n : ℕ} [NeZero d] (hd : 1 < d)
    (θ : (Fin n → ZMod d) → ZMod d → ℝ) (hθ0 : ∀ v, θ v 0 = 0) :
    QuditCircuit.eval (diagGrayCircuit d n hd θ) =
      diagUnitary fun x ↦ ∑ v ∈ projReps d n, θ v (dotProduct v x) := by
  have htr := tracks_diagGrayCircuit hd θ hθ0
  have hket : ∀ x : Fin n → ZMod d,
      Cslib.Quantum.unitaryEquiv (QuditCircuit.eval (diagGrayCircuit d n hd θ))
          (Cslib.Quantum.ket x) =
        Cslib.Quantum.unitaryEquiv
          (diagUnitary fun x ↦ ∑ v ∈ projReps d n, θ v (dotProduct v x))
          (Cslib.Quantum.ket x) := by
    intro x
    have hzero : zeroPad (m := 0) x = x := by ext i; simp [zeroPad_apply]
    have hdot : (fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) = x :=
      (initWireState_dot (m := 0) x).trans hzero
    have hx : Cslib.Quantum.unitaryEquiv (QuditCircuit.eval (diagGrayCircuit d n hd θ))
        (Cslib.Quantum.ket fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) =
        Complex.exp (Complex.I * ∑ v ∈ projReps d n, θ v (dotProduct v x)) •
          Cslib.Quantum.ket fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x := htr.apply x
    rw [hdot] at hx
    rw [hx, unitaryEquiv_diagUnitary_ket]
  ext y x
  have hy := congr_arg (fun v : QuditState d n ↦ v.ofLp y) (hket x)
  simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using hy

/-- **Lemma 2 (`main.tex:391-421`, up to global phase)**: Over prime qudit dimension `d` and
`n ≥ 1`, any `n`-qudit diagonal unitary `U` is implemented (up to global phase `e^{i β₀}`) by a
circuit `C` using ONLY `SUM_d` and `R_{d,z}` gates, with `(d^n - d)/(d - 1) ≤ (d^n - 1)/(d - 1)`
`SUM_d` gates and `(d^n - 1)/(d - 1)` `R_{d,z}` gates. -/
theorem lemma2_diagUnitary_synthesis {d n : ℕ} [Fact (Nat.Prime d)] (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ (β₀ : ℝ) (C : QuditCircuit d n),
      QuditCircuit.AllGates IsRzOrSumGate C ∧
      QuditCircuit.sumCount C = (d ^ n - d) / (d - 1) ∧
      QuditCircuit.sumCount C ≤ (d ^ n - 1) / (d - 1) ∧
      QuditCircuit.singleCount C = (d ^ n - 1) / (d - 1) ∧
      U = diagUnitary (fun _ ↦ β₀) * QuditCircuit.eval C := by
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  rcases exists_diagUnitary_of_isDiagonal U hU with ⟨φ, rfl⟩
  rcases exists_projRep_phase_decomp φ with ⟨θ, hθ0, hdecomp⟩
  refine ⟨φ 0, diagGrayCircuit d n hd θ, allGates_diagGrayCircuit hd θ,
    sumCount_diagGrayCircuit hd hn θ, ?_, singleCount_diagGrayCircuit hd θ, ?_⟩
  · rw [sumCount_diagGrayCircuit hd hn θ]
    exact Nat.div_le_div_right (by omega)
  · rw [eval_diagGrayCircuit hd θ hθ0, diagUnitary_mul]
    congr 1; ext x; exact hdecomp x

/-- Exact (zero-global-phase-error) variant of Lemma 2: prepending a single global-phase gate on
wire `0` implements `U` identically with `(d^n - d)/(d - 1)` `SUM_d` gates and
`(d^n - 1)/(d - 1) + 1` single-qudit gates. -/
theorem lemma2_diagUnitary_synthesis_exact {d n : ℕ} [Fact (Nat.Prime d)] (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d n,
      QuditCircuit.sumCount C ≤ (d ^ n - 1) / (d - 1) ∧
      QuditCircuit.singleCount C = (d ^ n - 1) / (d - 1) + 1 ∧
      QuditCircuit.eval C = U := by
  rcases lemma2_diagUnitary_synthesis hn U hU with ⟨β₀, C, _, _, hsum, hsing, hUeq⟩
  let C' : QuditCircuit d n :=
    C ++ QuditCircuit.ofGate (QuditGate.single ⟨0, hn⟩ (phaseGate (fun _ ↦ β₀)))
  refine ⟨C', by simp [C', hsum], by simp [C', hsing], ?_⟩
  rw [hUeq]
  simp [C', QuditCircuit.eval_append, QuditCircuit.eval_ofGate, QuditGate.eval_single,
    placeSingle_phaseGate]

/-- **Algorithm 1 (`alg:quditphasegaeget`, `main.tex:405-421`)**: Over prime qudit dimension `d`
and `n ≥ 1`, any list `L` of qudit phase gadgets is synthesized (up to global phase) by a circuit
using ONLY `SUM_d` and `R_{d,z}` gates with at most `(d^n - 1)/(d - 1)` `SUM_d` gates and
`(d^n - 1)/(d - 1)` `R_{d,z}` gates. -/
theorem lemma2_phaseGadgetList_synthesis {d n : ℕ} [Fact (Nat.Prime d)] (hn : 1 ≤ n)
    (L : List (ℝ × (Fin n → ZMod d) × ZMod d)) :
    ∃ (β₀ : ℝ) (C : QuditCircuit d n),
      QuditCircuit.AllGates IsRzOrSumGate C ∧
      QuditCircuit.sumCount C ≤ (d ^ n - 1) / (d - 1) ∧
      QuditCircuit.singleCount C = (d ^ n - 1) / (d - 1) ∧
      phaseGadgetListProd L = diagUnitary (fun _ ↦ β₀) * QuditCircuit.eval C := by
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  rw [phaseGadgetListProd_eq_diagUnitary]
  let φ : (Fin n → ZMod d) → ℝ :=
    fun x ↦ (L.map fun p ↦ if dotProduct x p.2.1 = p.2.2 then p.1 else 0).sum
  rcases exists_projRep_phase_decomp φ with ⟨θ, hθ0, hdecomp⟩
  refine ⟨φ 0, diagGrayCircuit d n hd θ, allGates_diagGrayCircuit hd θ, ?_,
    singleCount_diagGrayCircuit hd θ, ?_⟩
  · rw [sumCount_diagGrayCircuit hd hn θ]
    exact Nat.div_le_div_right (by omega)
  · rw [eval_diagGrayCircuit hd θ hθ0, diagUnitary_mul]
    congr 1; ext x; exact hdecomp x

end Papers.arxiv_2504_12710

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08462.CounterMachine

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the Four-Counter to Single-Work-Tape Compiler

This module proves `CounterProg.compile_sound`: compiling a four-counter program `P` into a
single-work-tape `ClassicalMachine` preserves its semantics with at most `(2 * S + 6) * T + 1`
steps and work-tape space `< S + 1`, where `S` bounds the binary bit-length of all four registers.
-/

public section

namespace Papers.arxiv_2505_08462

private theorem size_eq_iff' {n s : ℕ} (hs : 0 < s) :
    n.size = s ↔ n < 2 ^ s ∧ 2 ^ (s - 1) ≤ n := by
  constructor
  · rintro rfl
    exact ⟨Nat.lt_size_self n, Nat.lt_size.mp (by omega)⟩
  · rintro ⟨hlt, hge⟩
    apply le_antisymm
    · exact Nat.size_le.mpr hlt
    · have : s - 1 < n.size := Nat.lt_size.mpr hge
      omega

private theorem encTape_zero :
    Function.update (fun _ : ℕ => workBlank) 0 (true, fun _ => none) =
      encTape (fun _ : Fin 4 => 0) := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [encTape_eq]
  · simp [encTape_eq, workBlank_eq, hi]

private theorem bits_getElem?_eq_none_iff (n i : ℕ) :
    n.bits[i]? = none ↔ n.size ≤ i := by
  rw [List.getElem?_eq_none_iff, Nat.size_eq_bits_len]

private theorem bits_getElem?_lt_size {n i : ℕ} (hi : i < n.size) :
    n.bits[i]? = some (n.testBit i) := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp at hi
  | bit b m ih =>
    by_cases h0 : m = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩
      simp at hi
    · have hne : m = 0 → b = true := fun hm => by cases b <;> simp_all
      have hbits : (Nat.bit b m).bits = b :: m.bits := Nat.bits_append_bit m b hne
      have hsz : (Nat.bit b m).size = m.size + 1 := by
        rw [← Nat.size_eq_bits_len, hbits, List.length_cons, Nat.size_eq_bits_len]
      rw [hbits]
      cases i with
      | zero => simp
      | succ i =>
        rw [List.getElem?_cons_succ, Nat.testBit_bit_succ]
        exact ih (by omega)

private theorem testBit_size_sub_one {n : ℕ} (hn : n ≠ 0) :
    n.testBit (n.size - 1) = true := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hsz : 0 < n.size := Nat.size_pos.mpr hpos
  have hlt : n < 2 ^ n.size := Nat.lt_size_self n
  have hge : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have hdiv : n / 2 ^ (n.size - 1) = 1 := by
    have hpow : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
      conv_lhs => rw [show n.size = (n.size - 1) + 1 by omega, pow_succ, mul_comm]
    have h1 : 1 ≤ n / 2 ^ (n.size - 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h2 : n / 2 ^ (n.size - 1) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rfl

private theorem bits_last_true {n : ℕ} (hn : 0 < n) :
    n.bits[n.size - 1]? = some true := by
  have hpos : 0 < n.size := Nat.size_pos.mpr hn
  rw [bits_getElem?_lt_size (by omega)]
  congr 1
  exact testBit_size_sub_one hn.ne'

private theorem encTape_fst (regs : Fin 4 → ℕ) (i : ℕ) : (encTape regs i).1 = decide (i = 0) := rfl

private theorem encTape_eq_of_eq_tracks {regs : Fin 4 → ℕ} {t : ℕ → WorkCell}
    (h0 : ∀ i, (t i).1 = decide (i = 0))
    (hr : ∀ i r, (t i).2 r = (regs r).bits[i]?) : t = encTape regs := by
  funext i
  exact Prod.ext (h0 i) (funext fun r => hr i r)

private theorem rewind_reaches {α : Type} (P : CounterProg α) (w : List α)
    (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (p : ℕ) :
    P.compile.Reaches w
      ⟨.rewind next, posI, p, encTape regs⟩
      ⟨.atLbl next, posI, 0, encTape regs⟩ (p + 1) (p + 1) := by
  induction p with
  | zero =>
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩
      simp [CounterProg.compile_δ, compileDelta_eq, encTape_eq]
    · have hst : P.compile.step w ⟨.rewind next, posI, 0, encTape regs⟩ =
          ⟨.atLbl next, posI, 0, encTape regs⟩ := by
        simp [CounterProg.compile_step_eq, compileDelta_eq, encTape_fst, Move.apply_eq]
      rw [hst]
      exact ClassicalMachine.Reaches.refl (by dsimp; omega)
  | succ p ih =>
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩
      simp [CounterProg.compile_δ, compileDelta_eq, encTape_eq]
    · have hst : P.compile.step w ⟨.rewind next, posI, p + 1, encTape regs⟩ =
          ⟨.rewind next, posI, p, encTape regs⟩ := by
        simp [CounterProg.compile_step_eq, compileDelta_eq, encTape_fst, Move.apply_eq]
      rw [hst]
      exact ih.mono_space (by omega)

-- Helper: `encTape` modified on one track `r` at positions `< p` with constant value `v`.
private def modTape (regs : Fin 4 → ℕ) (r : Fin 4) (p : ℕ) (v : Option Bool) : ℕ → WorkCell :=
  fun i => (decide (i = 0), Function.update (fun r' => (regs r').bits[i]?) r
    (if i < p then v else (regs r).bits[i]?))

private theorem modTape_fst (regs : Fin 4 → ℕ) (r : Fin 4) (p : ℕ) (v : Option Bool) (i : ℕ) :
    (modTape regs r p v i).1 = decide (i = 0) := rfl

private theorem modTape_zero (regs : Fin 4 → ℕ) (r : Fin 4) (v : Option Bool) :
    modTape regs r 0 v = encTape regs := by
  funext i
  refine Prod.ext rfl (funext fun r' => ?_)
  by_cases h : r' = r <;> simp [modTape, encTape_eq, h]

private theorem testBit_add_one_of_trailing_ones {n p : ℕ}
    (h1 : ∀ i < p, n.testBit i = true) (h0 : n.testBit p = false) :
    ∀ i, (n + 1).testBit i = if i < p then false else if i = p then true else n.testBit i := by
  -- Since lowest `p` bits are `1` and bit `p` is `0`, `n = q * 2^(p+1) + (2^p - 1)`.
  have hmod : n % 2 ^ (p + 1) = 2 ^ p - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < p + 1
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hip : i < p
      · rw [h1 i hip, Nat.testBit_two_pow_sub_one, decide_eq_true hip]
      · obtain rfl : i = p := by omega
        rw [h0, Nat.testBit_two_pow_sub_one, decide_eq_false (lt_irrefl _)]
    · simp only [hi, decide_false, Bool.false_and]
      rw [Nat.testBit_two_pow_sub_one, decide_eq_false (by omega)]
  have hdiv : n = 2 ^ (p + 1) * (n / 2 ^ (p + 1)) + (2 ^ p - 1) := by
    rw [← hmod, Nat.div_add_mod]
  have hsucc : n + 1 = 2 ^ (p + 1) * (n / 2 ^ (p + 1)) + 2 ^ p := by
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  intro i
  by_cases hip : i < p
  · simp only [hip, ↓reduceIte]
    rw [hsucc, show 2 ^ (p + 1) * (n / 2 ^ (p + 1)) + 2 ^ p =
        (2 * (n / 2 ^ (p + 1)) + 1) * 2 ^ p by rw [pow_succ]; ring]
    rw [Nat.testBit_mul_two_pow, decide_eq_false (by omega), Bool.false_and]
  · by_cases heq : i = p
    · rw [heq]
      simp only [lt_irrefl, ↓reduceIte]
      rw [hsucc, show 2 ^ (p + 1) * (n / 2 ^ (p + 1)) + 2 ^ p =
          (2 * (n / 2 ^ (p + 1)) + 1) * 2 ^ p by rw [pow_succ]; ring]
      rw [Nat.testBit_mul_two_pow, decide_eq_true le_rfl, Bool.true_and, Nat.sub_self]
      simp [Nat.testBit_zero]
    · have hgt : p + 1 ≤ i := by omega
      simp only [hip, heq, ↓reduceIte]
      have hhi : ∀ a < 2 ^ (p + 1), (2 ^ (p + 1) * (n / 2 ^ (p + 1)) + a).testBit i =
          (n / 2 ^ (p + 1)).testBit (i - (p + 1)) := by
        intro a ha
        have hpow : 2 ^ i = 2 ^ (p + 1) * 2 ^ (i - (p + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.div_div_eq_div_mul,
          add_comm (2 ^ (p + 1) * (n / 2 ^ (p + 1))) a,
          Nat.add_mul_div_left _ _ (show 0 < 2 ^ (p + 1) by positivity),
          Nat.div_eq_of_lt ha, zero_add, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
      rw [hsucc, hhi (2 ^ p) (by rw [pow_succ]; linarith [Nat.one_le_two_pow (n := p)])]
      conv_rhs => rw [hdiv]
      rw [hhi (2 ^ p - 1) (by rw [pow_succ]; omega)]

private theorem testBit_sub_one_of_trailing_zeros {n p : ℕ}
    (h0 : ∀ i < p, n.testBit i = false) (h1 : n.testBit p = true) :
    ∀ i, (n - 1).testBit i = if i < p then true else if i = p then false else n.testBit i := by
  have hn_pos : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this; simp at h1
  have hm := testBit_add_one_of_trailing_ones (n := n - 1) (p := p)
  -- Instead prove directly via `n = q * 2^(p+1) + 2^p`.
  have hmod : n % 2 ^ (p + 1) = 2 ^ p := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < p + 1
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hip : i < p
      · rw [h0 i hip, decide_eq_false (by omega)]
      · obtain rfl : i = p := by omega
        rw [h1, decide_eq_true rfl]
    · simp only [hi, decide_false, Bool.false_and]
      rw [decide_eq_false (by omega)]
  have hdiv : n = 2 ^ (p + 1) * (n / 2 ^ (p + 1)) + 2 ^ p := by
    rw [← hmod, Nat.div_add_mod]
  have hpred : n - 1 = 2 ^ (p + 1) * (n / 2 ^ (p + 1)) + (2 ^ p - 1) := by
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  have htb := testBit_add_one_of_trailing_ones (n := n - 1) (p := p)
    (fun i hi => by
      rw [hpred]
      have : (2 ^ (p + 1) * (n / 2 ^ (p + 1)) + (2 ^ p - 1)) % 2 ^ p = 2 ^ p - 1 := by
        rw [show 2 ^ (p + 1) * (n / 2 ^ (p + 1)) = 2 ^ p * (2 * (n / 2 ^ (p + 1))) by
          rw [pow_succ]; ring, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := p); omega)]
      have hbit := congrArg (fun x => x.testBit i) this
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow_sub_one,
        decide_eq_true hi] at hbit
      exact hbit)
    (by
      rw [hpred]
      have : (2 ^ (p + 1) * (n / 2 ^ (p + 1)) + (2 ^ p - 1)) % 2 ^ (p + 1) = 2 ^ p - 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
      have hbit := congrArg (fun x => x.testBit p) this
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
        Nat.testBit_two_pow_sub_one, decide_eq_false (lt_irrefl _)] at hbit
      exact hbit)
  rw [Nat.sub_add_cancel hn_pos] at htb
  intro i
  by_cases hip : i < p
  · simp only [hip, ↓reduceIte]
    have : (2 ^ (p + 1) * (n / 2 ^ (p + 1)) + (2 ^ p - 1)) % 2 ^ p = 2 ^ p - 1 := by
      rw [show 2 ^ (p + 1) * (n / 2 ^ (p + 1)) = 2 ^ p * (2 * (n / 2 ^ (p + 1))) by
        rw [pow_succ]; ring, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := p); omega)]
    rw [hpred]
    have hbit := congrArg (fun x => x.testBit i) this
    rw [Nat.testBit_mod_two_pow, decide_eq_true hip, Bool.true_and,
      Nat.testBit_two_pow_sub_one, decide_eq_true hip] at hbit
    exact hbit
  · by_cases heq : i = p
    · rw [heq]
      simp only [lt_irrefl, ↓reduceIte]
      have : (2 ^ (p + 1) * (n / 2 ^ (p + 1)) + (2 ^ p - 1)) % 2 ^ (p + 1) = 2 ^ p - 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
      rw [hpred]
      have hbit := congrArg (fun x => x.testBit p) this
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
        Nat.testBit_two_pow_sub_one, decide_eq_false (lt_irrefl _)] at hbit
      exact hbit
    · have := htb i
      simp only [hip, heq, ↓reduceIte] at this ⊢
      exact this.symm

private theorem incCarry_reaches {α : Type} (P : CounterProg α) (w : List α)
    (r : Fin 4) (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (p : ℕ) (hp : p ≤ (regs r).size)
    (h1 : ∀ i < p, (regs r).testBit i = true) :
    ∃ t ≤ 2 * ((regs r).size - p) + p + 1,
      P.compile.Reaches w
        ⟨.incCarry r next, posI, p, modTape regs r p (some false)⟩
        ⟨.atLbl next, posI, 0, encTape (Function.update regs r (regs r + 1))⟩
        t ((regs r).size + 1) := by
  set n := regs r with hn_eq
  -- Strong induction on `n.size - p`.
  obtain ⟨k, hk⟩ : ∃ k, n.size - p = k := ⟨n.size - p, rfl⟩
  induction k generalizing p with
  | zero =>
    obtain rfl : p = n.size := by omega
    have hnone : (modTape regs r n.size (some false) n.size).2 r = none := by
      simp [modTape, ← hn_eq, Nat.size_eq_bits_len]
    have hbits_succ : ∀ i, (n + 1).bits[i]? =
        if i < n.size then some false else if i = n.size then some true else none := by
      have h0 : n.testBit n.size = false := Nat.testBit_eq_false_of_lt (Nat.lt_size_self n)
      have htb := testBit_add_one_of_trailing_ones h1 h0
      have hsize : (n + 1).size = n.size + 1 := by
        have hle : 2 ^ n.size ≤ n + 1 := by
          have : n = 2 ^ n.size - 1 := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_two_pow_sub_one]
            by_cases hi : i < n.size
            · simp [hi, h1 i hi]
            · simp only [hi, decide_false]
              exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self n)
                (Nat.pow_le_pow_right (by norm_num) (by omega)))
          have : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
          omega
        have hlt : n + 1 < 2 ^ (n.size + 1) := by
          have := Nat.lt_size_self n
          rw [pow_succ]; omega
        exact size_eq_iff' (by omega) |>.mpr ⟨hlt, hle⟩
      intro i
      by_cases hi : i < n.size + 1
      · rw [bits_getElem?_lt_size (by omega), htb i]
        by_cases hlt : i < n.size
        · simp [hlt]
        · obtain rfl : i = n.size := by omega
          simp
      · rw [(bits_getElem?_eq_none_iff _ _).mpr (by omega)]
        simp [show ¬ i < n.size by omega, show i ≠ n.size by omega]
    have htape_eq : Function.update (modTape regs r n.size (some false)) n.size
        ((modTape regs r n.size (some false) n.size).setTrack r (some true)) =
        encTape (Function.update regs r (n + 1)) := by
      apply encTape_eq_of_eq_tracks
      · intro i; by_cases hi : i = n.size <;> simp [hi, modTape, WorkCell.setTrack_eq]
      · intro i r'
        by_cases hr' : r' = r
        · subst hr'
          by_cases hi : i = n.size
          · subst hi; simp [WorkCell.setTrack_eq, hbits_succ]
          · by_cases hlt : i < n.size
            · simp [hi, hlt, modTape, ← hn_eq, hbits_succ]
            · simp [hi, hlt, modTape, ← hn_eq, hbits_succ, Nat.size_eq_bits_len]
        · by_cases hi : i = n.size <;> simp [hi, hr', modTape, WorkCell.setTrack_eq]
    by_cases h0 : n.size = 0
    · refine ⟨1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp only [CounterProg.compile_δ, compileDelta_eq, hnone, modTape_fst]
        simp [h0]
      · have hst : P.compile.step w
            ⟨.incCarry r next, posI, n.size, modTape regs r n.size (some false)⟩ =
            ⟨.atLbl next, posI, 0, encTape (Function.update regs r (n + 1))⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hnone, modTape_fst]
          simp only [h0, decide_true, ↓reduceIte, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl next) posI 0)
            (by simpa [h0] using htape_eq)
        rw [hst]
        exact ClassicalMachine.Reaches.refl (by dsimp; omega)
    · refine ⟨n.size + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, hnone, modTape_fst, h0]
      · have hst : P.compile.step w
            ⟨.incCarry r next, posI, n.size, modTape regs r n.size (some false)⟩ =
            ⟨.rewind next, posI, n.size - 1, encTape (Function.update regs r (n + 1))⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hnone, modTape_fst, h0, decide_false, Bool.false_eq_true,
            Move.apply_eq]
          exact congrArg
            (Cfg.mk (M := P.compile) (CompState.rewind next) posI (n.size - 1)) htape_eq
        rw [hst]
        have hrw := rewind_reaches P w next posI hposI (Function.update regs r (n + 1)) (n.size - 1)
        have hstep_eq : n.size - 1 + 1 = n.size := by omega
        rw [hstep_eq] at hrw
        exact hrw.mono_space (by omega)
  | succ k ih =>
    have hlt : p < n.size := by omega
    have hbit : (modTape regs r p (some false) p).2 r = some (n.testBit p) := by
      simp [modTape, ← hn_eq, bits_getElem?_lt_size hlt]
    cases hb : n.testBit p with
    | true =>
      rw [hb] at hbit
      have htape_step : Function.update (modTape regs r p (some false)) p
          ((modTape regs r p (some false) p).setTrack r (some false)) =
          modTape regs r (p + 1) (some false) := by
        funext i
        refine Prod.ext (by by_cases hi : i = p <;> simp [hi, modTape, WorkCell.setTrack_eq])
          (funext fun r' => ?_)
        by_cases hi : i = p
        · subst hi; by_cases hr' : r' = r <;> simp [hr', modTape, WorkCell.setTrack_eq]
        · by_cases hr' : r' = r
          · subst hr'; simp [hi, modTape, show (i < p + 1) ↔ (i < p) by omega]
          · simp [hi, hr', modTape]
      have ⟨t', ht', hreach⟩ := ih (p + 1) (by omega) (fun i hi => by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
        · exact h1 i h
        · exact hb) (by omega)
      refine ⟨t' + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, hbit]
      · have hst : P.compile.step w
            ⟨.incCarry r next, posI, p, modTape regs r p (some false)⟩ =
            ⟨.incCarry r next, posI, p + 1, modTape regs r (p + 1) (some false)⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hbit, Move.apply_eq]
          exact congrArg
            (Cfg.mk (M := P.compile) (CompState.incCarry r next) posI (p + 1)) htape_step
        rw [hst]
        exact hreach
    | false =>
      rw [hb] at hbit
      have htb := testBit_add_one_of_trailing_ones h1 hb
      have hsize : (n + 1).size = n.size := by
        have hpos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by rw [hn0] at hlt; simp at hlt
        have hlo : 2 ^ (n.size - 1) ≤ n + 1 :=
          (size_eq_iff' (Nat.size_pos.mpr hpos) |>.mp rfl).2.trans (Nat.le_succ _)
        have hhi : n + 1 < 2 ^ n.size := by
          have hmsb : n.testBit (n.size - 1) = true := testBit_size_sub_one hpos.ne'
          have hne_all : n ≠ 2 ^ n.size - 1 := by
            intro heq
            have := congrArg (fun x => x.testBit p) heq
            rw [Nat.testBit_two_pow_sub_one, decide_eq_true hlt] at this
            simp [hb] at this
          have := Nat.lt_size_self n
          omega
        exact size_eq_iff' (by omega) |>.mpr ⟨hhi, hlo⟩
      have hbits_succ : ∀ i, (n + 1).bits[i]? =
          if i = p then some true else if i < p then some false else n.bits[i]? := by
        intro i
        by_cases hi : i < n.size
        · rw [bits_getElem?_lt_size (by omega), bits_getElem?_lt_size hi, htb i]
          by_cases hip : i < p
          · simp [hip, show i ≠ p by omega]
          · by_cases heq : i = p
            · simp [heq]
            · simp [hip, heq]
        · rw [(bits_getElem?_eq_none_iff _ _).mpr (by omega),
              (bits_getElem?_eq_none_iff _ _).mpr (by omega)]
          simp [show i ≠ p by omega, show ¬ i < p by omega]
      have htape_eq : Function.update (modTape regs r p (some false)) p
          ((modTape regs r p (some false) p).setTrack r (some true)) =
          encTape (Function.update regs r (n + 1)) := by
        apply encTape_eq_of_eq_tracks
        · intro i; by_cases hi : i = p <;> simp [hi, modTape, WorkCell.setTrack_eq]
        · intro i r'
          by_cases hr' : r' = r
          · subst hr'
            by_cases hi : i = p
            · subst hi; simp [WorkCell.setTrack_eq, hbits_succ]
            · simp [hi, modTape, ← hn_eq, hbits_succ]
          · by_cases hi : i = p <;> simp [hi, hr', modTape, WorkCell.setTrack_eq]
      by_cases hp0 : p = 0
      · subst hp0
        refine ⟨1, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩
          simp [CounterProg.compile_δ, compileDelta_eq, hbit, modTape_fst]
        · have hst : P.compile.step w
              ⟨.incCarry r next, posI, 0, modTape regs r 0 (some false)⟩ =
              ⟨.atLbl next, posI, 0, encTape (Function.update regs r (n + 1))⟩ := by
            simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self,
              ↓reduceIte, compileDelta_eq, hbit, modTape_fst, decide_true, Move.apply_eq]
            exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl next) posI 0) htape_eq
          rw [hst]
          exact ClassicalMachine.Reaches.refl (by dsimp; omega)
      · refine ⟨p + 1, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩
          simp [CounterProg.compile_δ, compileDelta_eq, hbit, modTape_fst, hp0]
        · have hst : P.compile.step w
              ⟨.incCarry r next, posI, p, modTape regs r p (some false)⟩ =
              ⟨.rewind next, posI, p - 1, encTape (Function.update regs r (n + 1))⟩ := by
            simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self,
              ↓reduceIte, compileDelta_eq, hbit, modTape_fst, hp0, decide_false, Bool.false_eq_true,
              Move.apply_eq]
            exact congrArg (Cfg.mk (M := P.compile) (CompState.rewind next) posI (p - 1)) htape_eq
          rw [hst]
          have hrw := rewind_reaches P w next posI hposI (Function.update regs r (n + 1)) (p - 1)
          have hstep_eq : p - 1 + 1 = p := by omega
          rw [hstep_eq] at hrw
          exact hrw.mono_space (by omega)

private theorem decBorrow_reaches {α : Type} (P : CounterProg α) (w : List α)
    (r : Fin 4) (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (hn_pos : 0 < regs r) (p : ℕ) (hp : p < (regs r).size)
    (h0 : ∀ i < p, (regs r).testBit i = false) :
    ∃ t ≤ 2 * ((regs r).size - p) + p + 4,
      P.compile.Reaches w
        ⟨.decBorrow r next, posI, p, modTape regs r p (some true)⟩
        ⟨.atLbl next, posI, 0, encTape (Function.update regs r (regs r - 1))⟩
        t ((regs r).size + 1) := by
  set n := regs r with hn_eq
  obtain ⟨k, hk⟩ : ∃ k, n.size - 1 - p = k := ⟨n.size - 1 - p, rfl⟩
  induction k generalizing p with
  | zero =>
    obtain rfl : p = n.size - 1 := by omega
    have hbit : (modTape regs r (n.size - 1) (some true) (n.size - 1)).2 r = some true := by
      simp [modTape, ← hn_eq, bits_last_true hn_pos]
    have htb1 : n.testBit (n.size - 1) = true := testBit_size_sub_one hn_pos.ne'
    have htb := testBit_sub_one_of_trailing_zeros h0 htb1
    have hnext_none : (modTape regs r (n.size - 1) (some true) n.size).2 r = none := by
      simp [modTape, ← hn_eq, Nat.size_eq_bits_len]
    have hbits_pred : ∀ i, (n - 1).bits[i]? =
        if i < n.size - 1 then some true else none := by
      have hsize : (n - 1).size = n.size - 1 := by
        have heq_pow : n = 2 ^ (n.size - 1) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_two_pow]
          by_cases hi : i < n.size - 1
          · simp [h0 i hi, show n.size - 1 ≠ i by omega]
          · by_cases heq : i = n.size - 1
            · rw [heq]; simp [htb1]
            · have hle_sz : n.size ≤ i := by omega
              simp [show n.size - 1 ≠ i by omega,
                Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self n)
                  (Nat.pow_le_pow_right (by norm_num) hle_sz))]
        conv_lhs => rw [heq_pow]
        rcases Nat.eq_zero_or_pos (n.size - 1) with hz | hz
        · simp [hz]
        · refine (size_eq_iff' hz).mpr ⟨?_, ?_⟩
          · exact Nat.sub_lt (by positivity) one_pos
          · have hlt1 : n.size - 1 - 1 < n.size - 1 := by omega
            have hpow_lt : 2 ^ (n.size - 1 - 1) < 2 ^ (n.size - 1) :=
              Nat.pow_lt_pow_right (by norm_num) hlt1
            omega
      intro i
      by_cases hi : i < n.size - 1
      · rw [bits_getElem?_lt_size (by omega), htb i]; simp [hi]
      · rw [(bits_getElem?_eq_none_iff _ _).mpr (by omega)]; simp [hi]
    have htape_eq : Function.update (modTape regs r (n.size - 1) (some true)) (n.size - 1)
        ((modTape regs r (n.size - 1) (some true) (n.size - 1)).setTrack r none) =
        encTape (Function.update regs r (n - 1)) := by
      apply encTape_eq_of_eq_tracks
      · intro i; by_cases hi : i = n.size - 1 <;> simp [hi, modTape, WorkCell.setTrack_eq]
      · intro i r'
        by_cases hr' : r' = r
        · subst hr'
          by_cases hi : i = n.size - 1
          · subst hi; simp [WorkCell.setTrack_eq, hbits_pred]
          · by_cases hlt : i < n.size - 1
            · simp [hi, hlt, modTape, ← hn_eq, hbits_pred]
            · simp [hi, hlt, modTape, ← hn_eq, hbits_pred, Nat.size_eq_bits_len,
                show n.size ≤ i by omega]
        · by_cases hi : i = n.size - 1 <;> simp [hi, hr', modTape, WorkCell.setTrack_eq]
    -- Step 1: decBorrow → decPeek at `n.size`
    have hstep1 : P.compile.step w
        ⟨.decBorrow r next, posI, n.size - 1, modTape regs r (n.size - 1) (some true)⟩ =
        ⟨.decPeek r next, posI, n.size, modTape regs r (n.size - 1) (some true)⟩ := by
      have hsub : n.size - 1 + 1 = n.size := by omega
      simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
        compileDelta_eq, hbit, Move.apply_eq, hsub]
      congr 1; funext i; by_cases hi : i = n.size - 1 <;> simp [hi]
    -- Step 2: decPeek at `n.size` → decWriteNone at `n.size - 1`
    have hstep2 : P.compile.step w
        ⟨.decPeek r next, posI, n.size, modTape regs r (n.size - 1) (some true)⟩ =
        ⟨.decWriteNone r next, posI, n.size - 1, modTape regs r (n.size - 1) (some true)⟩ := by
      simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
        compileDelta_eq, hnext_none, Move.apply_eq]
      congr 1; funext i; by_cases hi : i = n.size <;> simp [hi]
    by_cases hz : n.size - 1 = 0
    · refine ⟨3, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hbit]
      rw [hstep1]
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, hnext_none]; omega
      rw [hstep2]
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, modTape_fst, hz]
      have hstep3 : P.compile.step w
          ⟨.decWriteNone r next, posI, n.size - 1, modTape regs r (n.size - 1) (some true)⟩ =
          ⟨.atLbl next, posI, 0, encTape (Function.update regs r (n - 1))⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, modTape_fst, hz, decide_true, Move.apply_eq]
        exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl next) posI 0)
          (by simpa [hz] using htape_eq)
      rw [hstep3]; exact ClassicalMachine.Reaches.refl (by dsimp; omega)
    · refine ⟨(n.size - 1) + 3, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hbit]
      rw [hstep1]
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, hnext_none]; omega
      rw [hstep2]
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, modTape_fst, hz]
      have hstep3 : P.compile.step w
          ⟨.decWriteNone r next, posI, n.size - 1, modTape regs r (n.size - 1) (some true)⟩ =
          ⟨.rewind next, posI, n.size - 2, encTape (Function.update regs r (n - 1))⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, modTape_fst, hz, decide_false, Bool.false_eq_true, Move.apply_eq]
        exact congrArg (Cfg.mk (M := P.compile) (CompState.rewind next) posI (n.size - 1 - 1))
          htape_eq
      rw [hstep3]
      have hrw := rewind_reaches P w next posI hposI (Function.update regs r (n - 1)) (n.size - 2)
      have hteq : n.size - 2 + 1 = n.size - 1 := by omega
      rw [hteq] at hrw
      exact hrw.mono_space (by omega)
  | succ k ih =>
    have hlt_msb : p < n.size - 1 := by omega
    have hbit : (modTape regs r p (some true) p).2 r = some (n.testBit p) := by
      simp [modTape, ← hn_eq, bits_getElem?_lt_size hp]
    cases hb : n.testBit p with
    | false =>
      rw [hb] at hbit
      have htape_step : Function.update (modTape regs r p (some true)) p
          ((modTape regs r p (some true) p).setTrack r (some true)) =
          modTape regs r (p + 1) (some true) := by
        funext i
        refine Prod.ext (by by_cases hi : i = p <;> simp [hi, modTape, WorkCell.setTrack_eq])
          (funext fun r' => ?_)
        by_cases hi : i = p
        · subst hi; by_cases hr' : r' = r <;> simp [hr', modTape, WorkCell.setTrack_eq]
        · by_cases hr' : r' = r
          · subst hr'; simp [hi, modTape, show (i < p + 1) ↔ (i < p) by omega]
          · simp [hi, hr', modTape]
      have ⟨t', ht', hreach⟩ := ih (p + 1) (by omega) (fun i hi => by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
        · exact h0 i h
        · exact hb) (by omega)
      refine ⟨t' + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hbit]
      · have hst : P.compile.step w
            ⟨.decBorrow r next, posI, p, modTape regs r p (some true)⟩ =
            ⟨.decBorrow r next, posI, p + 1, modTape regs r (p + 1) (some true)⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hbit, Move.apply_eq]
          exact congrArg
            (Cfg.mk (M := P.compile) (CompState.decBorrow r next) posI (p + 1)) htape_step
        rw [hst]; exact hreach
    | true =>
      rw [hb] at hbit
      have htb := testBit_sub_one_of_trailing_zeros h0 hb
      have hnext_some : (modTape regs r p (some true) (p + 1)).2 r = some (n.testBit (p + 1)) := by
        simp [modTape, ← hn_eq, bits_getElem?_lt_size (show p + 1 < n.size by omega)]
      have hsize : (n - 1).size = n.size := by
        have hlo : 2 ^ (n.size - 1) ≤ n - 1 := by
          have hmsb : n.testBit (n.size - 1) = true := testBit_size_sub_one hn_pos.ne'
          have hgt : 2 ^ (n.size - 1) < n := by
            have hge := (size_eq_iff' (Nat.size_pos.mpr hn_pos) |>.mp rfl).2
            have hne : n ≠ 2 ^ (n.size - 1) := by
              intro heq
              have := congrArg (fun x => x.testBit p) heq
              rw [Nat.testBit_two_pow, decide_eq_false (by omega)] at this
              simp [hb] at this
            omega
          omega
        have hhi : n - 1 < 2 ^ n.size := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_size_self n)
        exact size_eq_iff' (Nat.size_pos.mpr hn_pos) |>.mpr
          ⟨hhi, hlo⟩
      have hbits_pred : ∀ i, (n - 1).bits[i]? =
          if i = p then some false else if i < p then some true else n.bits[i]? := by
        intro i
        by_cases hi : i < n.size
        · rw [bits_getElem?_lt_size (by omega), bits_getElem?_lt_size hi, htb i]
          by_cases hip : i < p
          · simp [hip, show i ≠ p by omega]
          · by_cases heq : i = p
            · simp [heq]
            · simp [hip, heq]
        · rw [(bits_getElem?_eq_none_iff _ _).mpr (by omega),
              (bits_getElem?_eq_none_iff _ _).mpr (by omega)]
          simp [show i ≠ p by omega, show ¬ i < p by omega]
      have htape_eq : Function.update (modTape regs r p (some true)) p
          ((modTape regs r p (some true) p).setTrack r (some false)) =
          encTape (Function.update regs r (n - 1)) := by
        apply encTape_eq_of_eq_tracks
        · intro i; by_cases hi : i = p <;> simp [hi, modTape, WorkCell.setTrack_eq]
        · intro i r'
          by_cases hr' : r' = r
          · subst hr'
            by_cases hi : i = p
            · subst hi; simp [WorkCell.setTrack_eq, hbits_pred]
            · simp [hi, modTape, ← hn_eq, hbits_pred]
          · by_cases hi : i = p <;> simp [hi, hr', modTape, WorkCell.setTrack_eq]
      have hstep1 : P.compile.step w
          ⟨.decBorrow r next, posI, p, modTape regs r p (some true)⟩ =
          ⟨.decPeek r next, posI, p + 1, modTape regs r p (some true)⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, hbit, Move.apply_eq]
        congr 1; funext i; by_cases hi : i = p <;> simp [hi]
      have hstep2 : P.compile.step w
          ⟨.decPeek r next, posI, p + 1, modTape regs r p (some true)⟩ =
          ⟨.decWriteFalse r next, posI, p, modTape regs r p (some true)⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, hnext_some, Move.apply_eq, Nat.add_sub_cancel]
        congr 1; funext i; by_cases hi : i = p + 1 <;> simp [hi]
      by_cases hp0 : p = 0
      · subst hp0
        refine ⟨3, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hbit]
        rw [hstep1]
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hnext_some]
        rw [hstep2]
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, modTape_fst]
        have hstep3 : P.compile.step w
            ⟨.decWriteFalse r next, posI, 0, modTape regs r 0 (some true)⟩ =
            ⟨.atLbl next, posI, 0, encTape (Function.update regs r (n - 1))⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, modTape_fst, decide_true, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl next) posI 0) htape_eq
        rw [hstep3]; exact ClassicalMachine.Reaches.refl (by dsimp; omega)
      · refine ⟨p + 3, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hbit]
        rw [hstep1]
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hnext_some]
        rw [hstep2]
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩
          simp [CounterProg.compile_δ, compileDelta_eq, modTape_fst, hp0]
        have hstep3 : P.compile.step w
            ⟨.decWriteFalse r next, posI, p, modTape regs r p (some true)⟩ =
            ⟨.rewind next, posI, p - 1, encTape (Function.update regs r (n - 1))⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, modTape_fst, hp0, decide_false, Bool.false_eq_true, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.rewind next) posI (p - 1)) htape_eq
        rw [hstep3]
        have hrw := rewind_reaches P w next posI hposI (Function.update regs r (n - 1)) (p - 1)
        have hteq : p - 1 + 1 = p := by omega
        rw [hteq] at hrw
        exact hrw.mono_space (by omega)

-- Prefix-copied tape for `copyGo`.
private def copyTape (regs : Fin 4 → ℕ) (src dst : Fin 4) (p : ℕ) : ℕ → WorkCell :=
  fun i => (decide (i = 0), Function.update (fun r' => (regs r').bits[i]?) dst
    (if i < p then (regs src).bits[i]? else (regs dst).bits[i]?))

private theorem copyTape_fst (regs : Fin 4 → ℕ) (src dst : Fin 4) (p i : ℕ) :
    (copyTape regs src dst p i).1 = decide (i = 0) := rfl

private theorem copyGo_reaches {α : Type} (P : CounterProg α) (w : List α)
    (src dst : Fin 4) (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (p : ℕ) (hp : p ≤ max (regs src).size (regs dst).size) :
    ∃ t ≤ 2 * (max (regs src).size (regs dst).size - p) + p + 1,
      P.compile.Reaches w
        ⟨.copyGo src dst next, posI, p, copyTape regs src dst p⟩
        ⟨.atLbl next, posI, 0, encTape (Function.update regs dst (regs src))⟩
        t (max (regs src).size (regs dst).size + 1) := by
  set M := max (regs src).size (regs dst).size with hM_eq
  obtain ⟨k, hk⟩ : ∃ k, M - p = k := ⟨M - p, rfl⟩
  induction k generalizing p with
  | zero =>
    obtain rfl : p = M := by omega
    have hsrc_none : (copyTape regs src dst M M).2 src = none := by
      by_cases hsd : src = dst <;>
        simp [copyTape, hsd, Nat.size_eq_bits_len, show (regs src).size ≤ M by omega,
          show (regs dst).size ≤ M by omega]
    have hdst_none : (copyTape regs src dst M M).2 dst = none := by
      simp [copyTape, Nat.size_eq_bits_len, show (regs dst).size ≤ M by omega]
    have htape_eq : copyTape regs src dst M = encTape (Function.update regs dst (regs src)) := by
      apply encTape_eq_of_eq_tracks
      · intro i; rfl
      · intro i r'
        by_cases hr' : r' = dst
        · rw [hr']
          by_cases hi : i < M
          · simp [copyTape, hi]
          · simp [copyTape, hi, Nat.size_eq_bits_len, show (regs src).size ≤ i by omega,
              show (regs dst).size ≤ i by omega]
        · simp [copyTape, hr']
    by_cases hM0 : M = 0
    · refine ⟨1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp only [CounterProg.compile_δ, compileDelta_eq, hsrc_none, hdst_none, copyTape_fst]
        simp [hM0]
      · have hst : P.compile.step w ⟨.copyGo src dst next, posI, M, copyTape regs src dst M⟩ =
            ⟨.atLbl next, posI, 0, encTape (Function.update regs dst (regs src))⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hsrc_none, hdst_none, copyTape_fst]
          simp only [hM0, decide_true, ↓reduceIte, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl next) posI 0) (by
            rw [← htape_eq, hM0]; funext i; by_cases hi : i = 0 <;> simp [hi])
        rw [hst]; exact ClassicalMachine.Reaches.refl (by dsimp; omega)
    · refine ⟨M + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, hsrc_none, hdst_none, copyTape_fst, hM0]
      · have hst : P.compile.step w ⟨.copyGo src dst next, posI, M, copyTape regs src dst M⟩ =
            ⟨.rewind next, posI, M - 1, encTape (Function.update regs dst (regs src))⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hsrc_none, hdst_none, copyTape_fst, hM0, decide_false,
            Bool.false_eq_true,
            Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.rewind next) posI (M - 1)) (by
            rw [← htape_eq]; funext i; by_cases hi : i = M <;> simp [hi, copyTape])
        rw [hst]
        have hrw := rewind_reaches P w next posI hposI (Function.update regs dst (regs src)) (M - 1)
        have hteq : M - 1 + 1 = M := by omega
        rw [hteq] at hrw
        exact hrw.mono_space (by omega)
  | succ k ih =>
    have hpM : p < M := by omega
    have hnotboth : ¬ ((copyTape regs src dst p p).2 src = none ∧
        (copyTape regs src dst p p).2 dst = none) := by
      rintro ⟨h1, h2⟩
      have hsrc : (regs src).bits[p]? = none := by
        by_cases hsd : src = dst <;> simpa [copyTape, hsd] using h1
      have hdst : (regs dst).bits[p]? = none := by simpa [copyTape] using h2
      rw [bits_getElem?_eq_none_iff] at hsrc hdst
      omega
    have htape_step : Function.update (copyTape regs src dst p) p
        ((copyTape regs src dst p p).setTrack dst ((copyTape regs src dst p p).2 src)) =
        copyTape regs src dst (p + 1) := by
      have hsrc_val : (copyTape regs src dst p p).2 src = (regs src).bits[p]? := by
        by_cases hsd : src = dst <;> simp [copyTape, hsd]
      funext i
      refine Prod.ext (by by_cases hi : i = p <;> simp [hi, copyTape, WorkCell.setTrack_eq])
        (funext fun r' => ?_)
      by_cases hi : i = p
      · subst hi
        by_cases hr' : r' = dst
        · subst hr'; simp [copyTape, WorkCell.setTrack_eq]
        · simp [copyTape, WorkCell.setTrack_eq, hr']
      · by_cases hr' : r' = dst
        · subst hr'; simp [hi, copyTape, show (i < p + 1) ↔ (i < p) by omega]
        · simp [hi, hr', copyTape]
    have ⟨t', ht', hreach⟩ := ih (p + 1) (by omega) (by omega)
    refine ⟨t' + 1, by omega, ?_⟩
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩
      cases h1 : (copyTape regs src dst p p).2 src <;>
        cases h2 : (copyTape regs src dst p p).2 dst
      · exact absurd ⟨h1, h2⟩ hnotboth
      · simp [CounterProg.compile_δ, compileDelta_eq, h1, h2]
      · simp [CounterProg.compile_δ, compileDelta_eq, h1, h2]
      · simp [CounterProg.compile_δ, compileDelta_eq, h1, h2]
    · have hst : P.compile.step w ⟨.copyGo src dst next, posI, p, copyTape regs src dst p⟩ =
          ⟨.copyGo src dst next, posI, p + 1, copyTape regs src dst (p + 1)⟩ := by
        cases h1 : (copyTape regs src dst p p).2 src <;>
          cases h2 : (copyTape regs src dst p p).2 dst
        · exact absurd ⟨h1, h2⟩ hnotboth
        · simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, h1, h2, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.copyGo src dst next) posI (p + 1))
            (by simpa [h1] using htape_step)
        · simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, h1, h2, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.copyGo src dst next) posI (p + 1))
            (by simpa [h1] using htape_step)
        · simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, h1, h2, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.copyGo src dst next) posI (p + 1))
            (by simpa [h1] using htape_step)
      rw [hst]; exact hreach

private theorem clearGo_reaches {α : Type} (P : CounterProg α) (w : List α)
    (r : Fin 4) (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (p : ℕ) (hp : p ≤ (regs r).size) :
    ∃ t ≤ 2 * ((regs r).size - p) + p + 1,
      P.compile.Reaches w
        ⟨.clearGo r next, posI, p, modTape regs r p none⟩
        ⟨.atLbl next, posI, 0, encTape (Function.update regs r 0)⟩
        t ((regs r).size + 1) := by
  set n := regs r with hn_eq
  obtain ⟨k, hk⟩ : ∃ k, n.size - p = k := ⟨n.size - p, rfl⟩
  induction k generalizing p with
  | zero =>
    obtain rfl : p = n.size := by omega
    have hnone : (modTape regs r n.size none n.size).2 r = none := by
      simp [modTape, ← hn_eq, Nat.size_eq_bits_len]
    have htape_eq : modTape regs r n.size none = encTape (Function.update regs r 0) := by
      apply encTape_eq_of_eq_tracks
      · intro i; rfl
      · intro i r'
        by_cases hr' : r' = r
        · subst hr'
          by_cases hi : i < n.size
          · simp [modTape, hi]
          · simp [modTape, hi, ← hn_eq, Nat.size_eq_bits_len]
        · simp [modTape, hr']
    by_cases h0 : n.size = 0
    · refine ⟨1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp only [CounterProg.compile_δ, compileDelta_eq, hnone, modTape_fst]
        simp [h0]
      · have hst : P.compile.step w ⟨.clearGo r next, posI, n.size, modTape regs r n.size none⟩ =
            ⟨.atLbl next, posI, 0, encTape (Function.update regs r 0)⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hnone, modTape_fst]
          simp only [h0, decide_true, ↓reduceIte, Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl next) posI 0) (by
            rw [← htape_eq, h0]; funext i; by_cases hi : i = 0 <;> simp [hi])
        rw [hst]; exact ClassicalMachine.Reaches.refl (by dsimp; omega)
    · refine ⟨n.size + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, hnone, modTape_fst, h0]
      · have hst : P.compile.step w ⟨.clearGo r next, posI, n.size, modTape regs r n.size none⟩ =
            ⟨.rewind next, posI, n.size - 1, encTape (Function.update regs r 0)⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hnone, modTape_fst, h0, decide_false, Bool.false_eq_true,
            Move.apply_eq]
          exact congrArg (Cfg.mk (M := P.compile) (CompState.rewind next) posI (n.size - 1)) (by
            rw [← htape_eq]; funext i; by_cases hi : i = n.size <;> simp [hi, modTape])
        rw [hst]
        have hrw := rewind_reaches P w next posI hposI (Function.update regs r 0) (n.size - 1)
        have hteq : n.size - 1 + 1 = n.size := by omega
        rw [hteq] at hrw
        exact hrw.mono_space (by omega)
  | succ k ih =>
    have hlt : p < n.size := by omega
    have hsome : (modTape regs r p none p).2 r = some (n.testBit p) := by
      simp [modTape, ← hn_eq, bits_getElem?_lt_size hlt]
    have htape_step : Function.update (modTape regs r p none) p
        ((modTape regs r p none p).setTrack r none) = modTape regs r (p + 1) none := by
      funext i
      refine Prod.ext (by by_cases hi : i = p <;> simp [hi, modTape, WorkCell.setTrack_eq])
        (funext fun r' => ?_)
      by_cases hi : i = p
      · subst hi; by_cases hr' : r' = r <;> simp [hr', modTape, WorkCell.setTrack_eq]
      · by_cases hr' : r' = r
        · subst hr'; simp [hi, modTape, show (i < p + 1) ↔ (i < p) by omega]
        · simp [hi, hr', modTape]
    have ⟨t', ht', hreach⟩ := ih (p + 1) (by omega) (by omega)
    refine ⟨t' + 1, by omega, ?_⟩
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hsome]
    · have hst : P.compile.step w ⟨.clearGo r next, posI, p, modTape regs r p none⟩ =
          ⟨.clearGo r next, posI, p + 1, modTape regs r (p + 1) none⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, hsome, Move.apply_eq]
        exact congrArg (Cfg.mk (M := P.compile) (CompState.clearGo r next) posI (p + 1)) htape_step
      rw [hst]; exact hreach

private theorem bits_div2_getElem? (n i : ℕ) :
    (n / 2).bits[i]? = n.bits[i + 1]? := by
  have hbits : (n / 2).bits = n.bits.tail := by
    simpa [Nat.div2_val] using Nat.div2_bits_eq_tail n
  rw [hbits, List.getElem?_tail]

-- Partially shifted tape during `div2Left` (cells `> p` already shifted down by 1).
private def div2Tape (regs : Fin 4 → ℕ) (r : Fin 4) (p : ℕ) : ℕ → WorkCell :=
  fun i => (decide (i = 0), Function.update (fun r' => (regs r').bits[i]?) r
    (if i ≤ p then (regs r).bits[i]? else (regs r / 2).bits[i]?))

private theorem div2Left_reaches {α : Type} (P : CounterProg α) (w : List α)
    (r : Fin 4) (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (p : ℕ) :
    P.compile.Reaches w
      ⟨.div2Left r ((regs r).bits[p + 1]?) next, posI, p, div2Tape regs r p⟩
      ⟨.atLbl next, posI, 0, encTape (Function.update regs r (regs r / 2))⟩
      (p + 1) (p + 1) := by
  induction p with
  | zero =>
    have htape_eq : Function.update (div2Tape regs r 0) 0
        ((div2Tape regs r 0 0).setTrack r ((regs r).bits[1]?)) =
        encTape (Function.update regs r (regs r / 2)) := by
      apply encTape_eq_of_eq_tracks
      · intro i; by_cases hi : i = 0 <;> simp [hi, div2Tape, WorkCell.setTrack_eq]
      · intro i r'
        by_cases hr' : r' = r
        · subst hr'
          by_cases hi : i = 0
          · subst hi; simp [WorkCell.setTrack_eq, bits_div2_getElem?]
          · simp [hi, div2Tape, show ¬ i ≤ 0 by omega]
        · by_cases hi : i = 0 <;> simp [hi, hr', div2Tape, WorkCell.setTrack_eq]
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, div2Tape]
    · have hst : P.compile.step w
          ⟨.div2Left r ((regs r).bits[1]?) next, posI, 0, div2Tape regs r 0⟩ =
          ⟨.atLbl next, posI, 0, encTape (Function.update regs r (regs r / 2))⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, div2Tape, decide_true, Move.apply_eq]
        exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl next) posI 0) htape_eq
      rw [hst]; exact ClassicalMachine.Reaches.refl (by dsimp; omega)
  | succ p ih =>
    have hold : (div2Tape regs r (p + 1) (p + 1)).2 r = (regs r).bits[p + 1]? := by
      simp [div2Tape]
    have htape_step : Function.update (div2Tape regs r (p + 1)) (p + 1)
        ((div2Tape regs r (p + 1) (p + 1)).setTrack r ((regs r).bits[p + 2]?)) =
        div2Tape regs r p := by
      funext i
      refine Prod.ext (by by_cases hi : i = p + 1 <;> simp [hi, div2Tape, WorkCell.setTrack_eq])
        (funext fun r' => ?_)
      by_cases hi : i = p + 1
      · subst hi
        by_cases hr' : r' = r
        · subst hr'; simp [div2Tape, WorkCell.setTrack_eq, bits_div2_getElem?]
        · simp [div2Tape, WorkCell.setTrack_eq, hr']
      · by_cases hr' : r' = r
        · subst hr'; simp [hi, div2Tape, show (i ≤ p + 1) ↔ (i ≤ p) by omega]
        · simp [hi, hr', div2Tape]
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, div2Tape]
    · have hst : P.compile.step w
          ⟨.div2Left r ((regs r).bits[p + 2]?) next, posI, p + 1, div2Tape regs r (p + 1)⟩ =
          ⟨.div2Left r ((regs r).bits[p + 1]?) next, posI, p, div2Tape regs r p⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, div2Tape, Nat.succ_ne_zero, decide_false, Bool.false_eq_true,
          Move.apply_eq, Nat.add_sub_cancel]
        refine congrArg₂ (Cfg.mk (M := P.compile) · posI p) ?_ htape_step
        simp only [le_refl, ↓reduceIte, Function.update_self]; rfl
      rw [hst]; exact ih.mono_space (by omega)

private theorem div2Right_reaches {α : Type} (P : CounterProg α) (w : List α)
    (r : Fin 4) (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (p : ℕ) (hp : p ≤ (regs r).size) :
    ∃ t ≤ 2 * (regs r).size - p + 1,
      P.compile.Reaches w
        ⟨.div2Right r next, posI, p, encTape regs⟩
        ⟨.atLbl next, posI, 0, encTape (Function.update regs r (regs r / 2))⟩
        t ((regs r).size + 1) := by
  set n := regs r with hn_eq
  obtain ⟨k, hk⟩ : ∃ k, n.size - p = k := ⟨n.size - p, rfl⟩
  induction k generalizing p with
  | zero =>
    obtain rfl : p = n.size := by omega
    have hnone : (encTape regs n.size).2 r = none := by
      simp [encTape_eq, ← hn_eq, Nat.size_eq_bits_len]
    by_cases h0 : n.size = 0
    · have hn0 : n = 0 := Nat.size_eq_zero.mp h0
      have hreg_eq : Function.update regs r (n / 2) = regs := by
        rw [hn0, Nat.zero_div, Function.update_eq_self_iff]
        exact (hn_eq.symm.trans hn0).symm
      refine ⟨1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp only [CounterProg.compile_δ, compileDelta_eq, hnone, encTape_fst]
        simp [h0]
      · have hst : P.compile.step w ⟨.div2Right r next, posI, n.size, encTape regs⟩ =
            ⟨.atLbl next, posI, 0, encTape (Function.update regs r (n / 2))⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hnone, encTape_fst]
          simp only [h0, decide_true, ↓reduceIte, Move.apply_eq, hreg_eq]
          congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hst]; exact ClassicalMachine.Reaches.refl (by dsimp; omega)
    · have hdiv_eq : encTape regs = div2Tape regs r (n.size - 1) := by
        symm
        apply encTape_eq_of_eq_tracks
        · intro i; rfl
        · intro i r'
          by_cases hr' : r' = r
          · subst hr'
            by_cases hi : i ≤ n.size - 1
            · simp [div2Tape, hi]
            · simp [div2Tape, hi, ← hn_eq, bits_div2_getElem?, Nat.size_eq_bits_len,
                show n.size ≤ i by omega, show n.size ≤ i + 1 by omega]
          · simp [div2Tape, hr']
      have hlast_none : n.bits[n.size - 1 + 1]? = none := by
        rw [Nat.sub_add_cancel (by omega), bits_getElem?_eq_none_iff]
      refine ⟨n.size + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        simp [CounterProg.compile_δ, compileDelta_eq, hnone, encTape_fst, h0]
      · have hst : P.compile.step w ⟨.div2Right r next, posI, n.size, encTape regs⟩ =
            ⟨.div2Left r (n.bits[n.size - 1 + 1]?) next, posI, n.size - 1,
              div2Tape regs r (n.size - 1)⟩ := by
          simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
            compileDelta_eq, hnone, encTape_fst, h0, decide_false,
            Bool.false_eq_true, Move.apply_eq,
            hlast_none]
          congr 1
          rw [← hdiv_eq]; funext i; by_cases hi : i = n.size <;> simp [hi]
        rw [hst]
        have hl := div2Left_reaches P w r next posI hposI regs (n.size - 1)
        have hteq : n.size - 1 + 1 = n.size := by omega
        have hl' := hl.mono_space (show n.size - 1 + 1 ≤ n.size + 1 by omega)
        rw [hteq] at hl' ⊢
        simpa [hn_eq] using hl'
  | succ k ih =>
    have hlt : p < n.size := by omega
    have hsome : (encTape regs p).2 r = some (n.testBit p) := by
      simp [encTape_eq, ← hn_eq, bits_getElem?_lt_size hlt]
    have ⟨t', ht', hreach⟩ := ih (p + 1) (by omega) (by omega)
    refine ⟨t' + 1, by omega, ?_⟩
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hsome]
    · have hst : P.compile.step w ⟨.div2Right r next, posI, p, encTape regs⟩ =
          ⟨.div2Right r next, posI, p + 1, encTape regs⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, hsome, Move.apply_eq]
        congr 1; funext i; by_cases hi : i = p <;> simp [hi]
      rw [hst]; exact hreach

private theorem bits_mul2_getElem? {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (2 * n).bits[i]? = if i = 0 then some false else n.bits[i - 1]? := by
  have hbits : (2 * n).bits = false :: n.bits := by
    exact Nat.bit0_bits n hn.ne'
  rw [hbits]
  cases i with
  | zero => rfl
  | succ i => rfl

-- Partially shifted tape during `mul2Shift` (cells `< p` already hold `(2*n).bits`).
private def mul2Tape (regs : Fin 4 → ℕ) (r : Fin 4) (p : ℕ) : ℕ → WorkCell :=
  fun i => (decide (i = 0), Function.update (fun r' => (regs r').bits[i]?) r
    (if i < p then (2 * regs r).bits[i]? else (regs r).bits[i]?))

private theorem mul2Shift_reaches {α : Type} (P : CounterProg α) (w : List α)
    (r : Fin 4) (next : P.L) (posI : ℕ) (hposI : posI ≤ w.length + 1)
    (regs : Fin 4 → ℕ) (hn : 0 < regs r) (p : ℕ) (hp1 : 1 ≤ p) (hp : p ≤ (regs r).size) :
    ∃ t ≤ 2 * (regs r).size - p + 1,
      P.compile.Reaches w
        ⟨.mul2Shift r ((regs r).testBit (p - 1)) next, posI, p, mul2Tape regs r p⟩
        ⟨.atLbl next, posI, 0, encTape (Function.update regs r (2 * regs r))⟩
        t ((regs r).size + 1) := by
  set n := regs r with hn_eq
  obtain ⟨k, hk⟩ : ∃ k, n.size - p = k := ⟨n.size - p, rfl⟩
  induction k generalizing p with
  | zero =>
    obtain rfl : p = n.size := by omega
    have hnone : (mul2Tape regs r n.size n.size).2 r = none := by
      simp [mul2Tape, ← hn_eq, Nat.size_eq_bits_len]
    have htape_eq : Function.update (mul2Tape regs r n.size) n.size
        ((mul2Tape regs r n.size n.size).setTrack r (some (n.testBit (n.size - 1)))) =
        encTape (Function.update regs r (2 * n)) := by
      apply encTape_eq_of_eq_tracks
      · intro i; by_cases hi : i = n.size <;> simp [hi, mul2Tape, WorkCell.setTrack_eq]
      · intro i r'
        by_cases hr' : r' = r
        · subst hr'
          by_cases hi : i = n.size
          · subst hi
            simp [WorkCell.setTrack_eq, bits_mul2_getElem? hn, show n.size ≠ 0 by omega,
              bits_getElem?_lt_size (show n.size - 1 < n.size by omega)]
          · by_cases hlt : i < n.size
            · simp [hi, hlt, mul2Tape, ← hn_eq]
            · simp [hi, hlt, mul2Tape, ← hn_eq, bits_mul2_getElem? hn, Nat.size_eq_bits_len,
                show n.size ≤ i - 1 by omega, show i ≠ 0 by omega]
        · by_cases hi : i = n.size <;> simp [hi, hr', mul2Tape, WorkCell.setTrack_eq]
    refine ⟨n.size + 1, by omega, ?_⟩
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩
      simp [CounterProg.compile_δ, compileDelta_eq, hnone]; omega
    · have hst : P.compile.step w
          ⟨.mul2Shift r (n.testBit (n.size - 1)) next, posI, n.size, mul2Tape regs r n.size⟩ =
          ⟨.rewind next, posI, n.size - 1, encTape (Function.update regs r (2 * n))⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, hnone, Move.apply_eq]
        exact congrArg (Cfg.mk (M := P.compile) (CompState.rewind next) posI (n.size - 1)) htape_eq
      rw [hst]
      have hrw := rewind_reaches P w next posI hposI (Function.update regs r (2 * n)) (n.size - 1)
      have hteq : n.size - 1 + 1 = n.size := by omega
      rw [hteq] at hrw
      exact hrw.mono_space (by omega)
  | succ k ih =>
    have hlt : p < n.size := by omega
    have hsome : (mul2Tape regs r p p).2 r = some (n.testBit p) := by
      simp [mul2Tape, ← hn_eq, bits_getElem?_lt_size hlt]
    have htape_step : Function.update (mul2Tape regs r p) p
        ((mul2Tape regs r p p).setTrack r (some (n.testBit (p - 1)))) =
        mul2Tape regs r (p + 1) := by
      funext i
      refine Prod.ext (by by_cases hi : i = p <;> simp [hi, mul2Tape, WorkCell.setTrack_eq])
        (funext fun r' => ?_)
      by_cases hi : i = p
      · rw [hi]
        by_cases hr' : r' = r
        · subst hr'
          simp [mul2Tape, WorkCell.setTrack_eq, ← hn_eq, bits_mul2_getElem? hn, show p ≠ 0 by omega,
            bits_getElem?_lt_size (show p - 1 < n.size by omega)]
        · simp [mul2Tape, WorkCell.setTrack_eq, hr']
      · by_cases hr' : r' = r
        · subst hr'; simp [hi, mul2Tape, show (i < p + 1) ↔ (i < p) by omega]
        · simp [hi, hr', mul2Tape]
    have ⟨t', ht', hreach⟩ := ih (p + 1) (by omega) (by omega) (by omega)
    refine ⟨t' + 1, by omega, ?_⟩
    apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
    · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hsome]
    · have hst : P.compile.step w
          ⟨.mul2Shift r (n.testBit (p - 1)) next, posI, p, mul2Tape regs r p⟩ =
          ⟨.mul2Shift r (n.testBit p) next, posI, p + 1, mul2Tape regs r (p + 1)⟩ := by
        simp only [CounterProg.compile_step_eq, reduceCtorEq, or_self, ↓reduceIte,
          compileDelta_eq, hsome, Move.apply_eq]
        exact congrArg (Cfg.mk (M := P.compile)
          (CompState.mul2Shift r (n.testBit p) next) posI (p + 1)) htape_step
      rw [hst]; simpa using hreach

/-- Single abstract step simulation lemma. -/
private theorem compile_step_reaches {α : Type} (P : CounterProg α) (w : List α)
    (st : CounterState P.L) {S : ℕ} (hsafe : P.SafeStep w st)
    (hS : maxRegSize st.regs ≤ S) :
    ∃ t ≤ 2 * S + 6,
      P.compile.Reaches w
        ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩
        ⟨.atLbl (P.step w st).lbl, (P.step w st).posI, 0, encTape (P.step w st).regs⟩
        t (S + 1) := by
  by_cases hhalt : st.lbl = P.acc ∨ st.lbl = P.rej
  · refine ⟨0, by omega, ?_⟩
    simp only [CounterProg.step_eq, hhalt, ↓reduceIte]
    exact ClassicalMachine.Reaches.refl (by dsimp; omega)
  · push Not at hhalt
    have hnotacc : CompState.atLbl st.lbl ≠ CompState.atLbl P.acc :=
      fun h => hhalt.1 (CompState.atLbl.inj h)
    have hnotrej : CompState.atLbl st.lbl ≠ CompState.atLbl P.rej :=
      fun h => hhalt.2 (CompState.atLbl.inj h)
    have hcond : ¬ (st.lbl = P.acc ∨ st.lbl = P.rej) := fun h => h.elim hhalt.1 hhalt.2
    have hposI : st.posI ≤ w.length + 1 := hsafe.1
    have hsafe' := hsafe.2 hhalt.1 hhalt.2
    cases hcode : P.code st.lbl with
    | moveI d next =>
      rw [hcode] at hsafe'
      refine ⟨1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩
        dsimp only at hsafe'
        simp only [CounterProg.compile_δ, compileDelta_eq, hcond, hcode, ↓reduceIte, ne_eq,
          reduceCtorEq, not_false_eq_true, implies_true, and_true]
        exact hsafe'
      · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
            ⟨.atLbl next, d.apply st.posI, 0, encTape st.regs⟩ := by
          simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
            ↓reduceIte, compileDelta_eq, hcond, hcode, Move.apply_eq]
          congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
        exact ClassicalMachine.Reaches.refl (by dsimp; omega)
    | branchI f =>
      refine ⟨1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode]
      · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
            ⟨.atLbl (f (readInput w st.posI)), st.posI, 0, encTape st.regs⟩ := by
          simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
            ↓reduceIte, compileDelta_eq, hcond, hcode, Move.apply_eq]
          congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
        exact ClassicalMachine.Reaches.refl (by dsimp; omega)
    | inc r next =>
      have hrS : (st.regs r).size ≤ S := (size_le_maxRegSize st.regs r).trans hS
      have ⟨t', ht', hreach⟩ := incCarry_reaches P w r next st.posI hposI st.regs 0 (Nat.zero_le _)
        (fun _ h => by omega)
      rw [modTape_zero] at hreach
      refine ⟨t' + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode]
      · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
            ⟨.incCarry r next, st.posI, 0, encTape st.regs⟩ := by
          simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
            ↓reduceIte, compileDelta_eq, hcond, hcode, Move.apply_eq]
          congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
        exact hreach.mono_space (by omega)
    | decBranch r onZero onPos =>
      have hrS : (st.regs r).size ≤ S := (size_le_maxRegSize st.regs r).trans hS
      by_cases hz : st.regs r = 0
      · have hnone : (encTape st.regs 0).2 r = none := by simp [encTape_eq, hz]
        refine ⟨1, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩
          simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode, hnone]
        · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
              ⟨.atLbl onZero, st.posI, 0, encTape st.regs⟩ := by
            simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
              ↓reduceIte, compileDelta_eq, hcond, hcode, hnone, Move.apply_eq]
            congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
          rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode, hz]
          exact ClassicalMachine.Reaches.refl (by dsimp; omega)
      · have hpos : 0 < st.regs r := Nat.pos_of_ne_zero hz
        have hsz : 0 < (st.regs r).size := Nat.size_pos.mpr hpos
        have hsome : (encTape st.regs 0).2 r = some ((st.regs r).testBit 0) := by
          simp [encTape_eq, bits_getElem?_lt_size hsz]
        have ⟨t', ht', hreach⟩ := decBorrow_reaches P w r onPos st.posI hposI st.regs hpos 0 hsz
          (fun _ h => by omega)
        rw [modTape_zero] at hreach
        refine ⟨t' + 1, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩
          simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode, hsome]
        · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
              ⟨.decBorrow r onPos, st.posI, 0, encTape st.regs⟩ := by
            simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
              ↓reduceIte, compileDelta_eq, hcond, hcode, hsome, Move.apply_eq]
            congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
          rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode, hz]
          exact hreach.mono_space (by omega)
    | copy src dst next =>
      have hsrcS : (st.regs src).size ≤ S := (size_le_maxRegSize st.regs src).trans hS
      have hdstS : (st.regs dst).size ≤ S := (size_le_maxRegSize st.regs dst).trans hS
      have ⟨t', ht', hreach⟩ := copyGo_reaches P w src dst next st.posI hposI st.regs 0
        (Nat.zero_le _)
      have hc0 : copyTape st.regs src dst 0 = encTape st.regs := by
        apply encTape_eq_of_eq_tracks (fun _ => rfl) fun i r' => by
          by_cases h : r' = dst <;> simp [copyTape, h]
      rw [hc0] at hreach
      refine ⟨t' + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode]
      · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
            ⟨.copyGo src dst next, st.posI, 0, encTape st.regs⟩ := by
          simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
            ↓reduceIte, compileDelta_eq, hcond, hcode, Move.apply_eq]
          congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
        exact hreach.mono_space (by omega)
    | clear r next =>
      have hrS : (st.regs r).size ≤ S := (size_le_maxRegSize st.regs r).trans hS
      have ⟨t', ht', hreach⟩ := clearGo_reaches P w r next st.posI hposI st.regs 0 (Nat.zero_le _)
      rw [modTape_zero] at hreach
      refine ⟨t' + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode]
      · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
            ⟨.clearGo r next, st.posI, 0, encTape st.regs⟩ := by
          simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
            ↓reduceIte, compileDelta_eq, hcond, hcode, Move.apply_eq]
          congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
        exact hreach.mono_space (by omega)
    | div2 r next =>
      have hrS : (st.regs r).size ≤ S := (size_le_maxRegSize st.regs r).trans hS
      have ⟨t', ht', hreach⟩ := div2Right_reaches P w r next st.posI hposI st.regs 0 (Nat.zero_le _)
      refine ⟨t' + 1, by omega, ?_⟩
      apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
      · refine ⟨hposI, fun _ _ => ?_⟩; simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode]
      · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
            ⟨.div2Right r next, st.posI, 0, encTape st.regs⟩ := by
          simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
            ↓reduceIte, compileDelta_eq, hcond, hcode, Move.apply_eq]
          congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
        exact hreach.mono_space (by omega)
    | mul2 r next =>
      have hrS : (st.regs r).size ≤ S := (size_le_maxRegSize st.regs r).trans hS
      by_cases hz : st.regs r = 0
      · have hnone : (encTape st.regs 0).2 r = none := by simp [encTape_eq, hz]
        have hreg_eq : Function.update st.regs r (2 * st.regs r) = st.regs := by
          rw [hz, mul_zero, Function.update_eq_self_iff]; exact hz.symm
        refine ⟨1, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩
          simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode, hnone]
        · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
              ⟨.atLbl next, st.posI, 0, encTape (Function.update st.regs r (2 * st.regs r))⟩ := by
            simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
              ↓reduceIte, compileDelta_eq, hcond, hcode, hnone, Move.apply_eq, hreg_eq]
            congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
          rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
          exact ClassicalMachine.Reaches.refl (by dsimp; omega)
      · have hpos : 0 < st.regs r := Nat.pos_of_ne_zero hz
        have hsz : 0 < (st.regs r).size := Nat.size_pos.mpr hpos
        have hsome : (encTape st.regs 0).2 r = some ((st.regs r).testBit 0) := by
          simp [encTape_eq, bits_getElem?_lt_size hsz]
        have htape1 : Function.update (encTape st.regs) 0
            ((encTape st.regs 0).setTrack r (some false)) = mul2Tape st.regs r 1 := by
          funext i
          refine Prod.ext
            (by by_cases hi : i = 0 <;> simp [hi, encTape_eq, mul2Tape, WorkCell.setTrack_eq])
            (funext fun r' => ?_)
          by_cases hi : i = 0
          · subst hi
            by_cases hr' : r' = r
            · subst hr'; simp [mul2Tape, WorkCell.setTrack_eq, encTape_eq, bits_mul2_getElem? hpos]
            · simp [mul2Tape, WorkCell.setTrack_eq, encTape_eq, hr']
          · by_cases hr' : r' = r
            · subst hr'; simp [hi, mul2Tape, encTape_eq, show ¬ i < 1 by omega]
            · simp [hi, mul2Tape, encTape_eq]
        have ⟨t', ht', hreach⟩ := mul2Shift_reaches P w r next st.posI hposI st.regs hpos
          1 le_rfl hsz
        refine ⟨t' + 1, by omega, ?_⟩
        apply ClassicalMachine.Reaches.step_left (by dsimp; omega)
        · refine ⟨hposI, fun _ _ => ?_⟩
          simp [CounterProg.compile_δ, compileDelta_eq, hcond, hcode, hsome]
        · have hst : P.compile.step w ⟨.atLbl st.lbl, st.posI, 0, encTape st.regs⟩ =
              ⟨.mul2Shift r ((st.regs r).testBit 0) next, st.posI, 1, mul2Tape st.regs r 1⟩ := by
            simp only [CounterProg.compile_step_eq, hnotacc, hnotrej, or_self,
              ↓reduceIte, compileDelta_eq, hcond, hcode, hsome, Move.apply_eq]
            exact congrArg (Cfg.mk (M := P.compile)
              (CompState.mul2Shift r ((st.regs r).testBit 0) next) st.posI 1) htape1
          rw [hst]; simp only [CounterProg.step_eq, hcond, ↓reduceIte, hcode]
          exact hreach.mono_space (by omega)

/-- **Compiler Soundness Theorem**: if a four-counter program `P` reaches `stFinal` from its
initial state in `T` abstract steps while keeping every register's binary size `≤ S`, then its
compiled single-work-tape `ClassicalMachine` reaches `(.atLbl stFinal.lbl, stFinal.posI, 0, ...)`
from `initCfg` in at most `(2 * S + 6) * T + 1` steps, visiting ONLY work-tape cells `< S + 1`. -/
theorem CounterProg.compile_sound {α : Type} (P : CounterProg α) (w : List α)
    {stFinal : CounterState P.L} {T S : ℕ}
    (h : P.Reaches w P.initState stFinal T S) :
    ∃ t ≤ (2 * S + 6) * T + 1,
      P.compile.Reaches w P.compile.initCfg
        ⟨.atLbl stFinal.lbl, stFinal.posI, 0, encTape stFinal.regs⟩ t (S + 1) := by
  -- First prove the multi-step simulation from `.atLbl P.init`.
  suffices hloop : ∀ (T : ℕ) (st₁ st₂ : CounterState P.L),
      P.Reaches w st₁ st₂ T S →
      ∃ t ≤ (2 * S + 6) * T,
        P.compile.Reaches w
          ⟨.atLbl st₁.lbl, st₁.posI, 0, encTape st₁.regs⟩
          ⟨.atLbl st₂.lbl, st₂.posI, 0, encTape st₂.regs⟩ t (S + 1) by
    obtain ⟨t, ht, hreach⟩ := hloop T P.initState stFinal h
    refine ⟨t + 1, by omega, ?_⟩
    apply ClassicalMachine.Reaches.step_left (by simp [ClassicalMachine.initCfg_eq])
    · refine ⟨by simp [ClassicalMachine.initCfg_eq], fun _ _ => ?_⟩
      simp [CounterProg.compile_initCfg_eq, CounterProg.compile_δ, compileDelta_eq]
    · have hboot : P.compile.step w P.compile.initCfg =
          ⟨.atLbl P.init, 0, 0, encTape (fun _ => 0)⟩ := by
        simp only [CounterProg.compile_step_eq, CounterProg.compile_initCfg_eq,
          reduceCtorEq, or_self, ↓reduceIte, compileDelta_eq, Move.apply_eq, workBlank_eq]
        exact congrArg (Cfg.mk (M := P.compile) (CompState.atLbl P.init) 0 0) encTape_zero
      rw [hboot]
      exact hreach
  intro T
  induction T with
  | zero =>
    intro st₁ st₂ h0
    obtain rfl : st₁ = st₂ := h0.1
    exact ⟨0, by omega, ClassicalMachine.Reaches.refl (by dsimp; omega)⟩
  | succ T ih =>
    intro st₁ st₂ hsucc
    have hstep1 : P.SafeStep w st₁ := hsucc.2.2 0 (by omega)
    have hS0 : maxRegSize st₁.regs ≤ S := hsucc.2.1 0 (by omega)
    obtain ⟨t₁, ht₁, hr₁⟩ := compile_step_reaches P w st₁ hstep1 hS0
    have hrest : P.Reaches w (P.step w st₁) st₂ T S :=
      ⟨by simpa [Function.iterate_succ_apply] using hsucc.1,
       fun k hk => by simpa [Function.iterate_succ_apply] using hsucc.2.1 (k + 1) (by omega),
       fun k hk => by simpa [Function.iterate_succ_apply] using hsucc.2.2 (k + 1) (by omega)⟩
    obtain ⟨t₂, ht₂, hr₂⟩ := ih (P.step w st₁) st₂ hrest
    refine ⟨t₁ + t₂, by nlinarith, ?_⟩
    simpa [max_self] using hr₁.trans hr₂

end Papers.arxiv_2505_08462

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.RunDecomposition
public import PaperLib.Computability.AutomaticSequence.SynchronizedSequence

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Digits

/-!
# Automata Verification Engine (`QLinear` and Period-`M` Certificates)

This module provides the shared computable `QLinear` / period-`M` verification engine and
synchronization transfer lemmas used by the explicit finite-automaton proofs for Sections 4–6 of
Jeffrey Shallit, *Cloitre's Self-Generating Sequence* (`arXiv:2501.00784v1`), in Lean with standard
axioms:

1. **Computable `2`-adic evaluator (`QLinear`, `QLinearSeq`)**:
   affine-plus-paperfolding expressions `A * t + B + C * (t % 2) + D * regQBit t`, their exact
   composition rules under `t ↦ 2 * t` and `t ↦ 2 * t + 1` (`shiftScale`), and periodic
   `QLinearSeq M` evaluators matching residue-class formulas modulo `3` and `12`
   (`qlinear12_of_mod3`).
2. **Automaton specification checkers (`dfaoOk`, `dfaOk`)**:
   bounded finite-state transition and dead-state verifiers certifying full-word evaluation of
   least-significant-digit-first `TauCeti.DFAO`s (`dfao_spec_of_ok`, `dfao_output_eval_eq`) and
   all-word acceptance of synchronized `DFA`s (`dfa_spec_of_ok`).
3. **Synchronization shift helper (`isSynchronizedSeq_of_succ`)**:
   preserves `Computability.IsSynchronizedSeq` when shifting `n ↦ f (n + 1)` back to `f`.

## Main declarations

- `Papers.arxiv_2501_00784.QLinear`, `Papers.arxiv_2501_00784.QLinearSeq`,
  `Papers.arxiv_2501_00784.dfaoOk`, `Papers.arxiv_2501_00784.dfaOk`,
  `Papers.arxiv_2501_00784.qlinear12Mod3Rule`.
- `Papers.arxiv_2501_00784.dfao_output_eval_eq`, `Papers.arxiv_2501_00784.dfao_spec_of_ok`,
  `Papers.arxiv_2501_00784.dfa_spec_of_ok`, `Papers.arxiv_2501_00784.qlinear12_of_mod3`,
  `Papers.arxiv_2501_00784.isSynchronizedSeq_of_succ`.

## Source correspondence

- Supports the Walnut-style finite-state verifications in Sections 4–6 (`cloitre.tex`,
  lines 296–589).

## Formalization Notes

None in this verification-engine module.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Computable Indexing and Bounded Quantifiers -/

/-- Total list lookup returning `d` when out of bounds. -/
@[expose] def idx {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, n + 1 => idx d as n

/-- `idx` on the empty list returns the default element. -/
@[simp] theorem idx_nil {α : Type*} (d : α) (n : ℕ) : idx d [] n = d := by
  rfl

/-- `idx` at index `0` on a nonempty list returns the head. -/
@[simp] theorem idx_cons_zero {α : Type*} (d a : α) (as : List α) :
    idx d (a :: as) 0 = a := by
  rfl

/-- `idx` at `n + 1` on a nonempty list steps into the tail. -/
@[simp] theorem idx_cons_succ {α : Type*} (d a : α) (as : List α) (n : ℕ) :
    idx d (a :: as) (n + 1) = idx d as n := by
  rfl

/-- `idx` coincides with `List.getD`. -/
theorem idx_eq_getD {α : Type*} (d : α) (xs : List α) (n : ℕ) :
    idx d xs n = xs.getD n d := by
  induction xs generalizing n with
  | nil => simp
  | cons a as ih => cases n with | zero => simp | succ n => simp [ih]

/-- Bounded universal Boolean check over `{0, ..., n - 1}`. -/
@[expose] def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allLt n p

private lemma allLt_iff {n : ℕ} {p : ℕ → Bool} :
    allLt n p = true ↔ ∀ i : ℕ, i < n → p i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    rw [allLt, Bool.and_eq_true, ih]
    refine ⟨?_, fun h ↦ ⟨h n (Nat.lt_succ_self n), fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩⟩
    rintro ⟨hn, hlt⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;> [exact hlt i hi; exact hn]

/-- Exhaustive Boolean check over `Bool × Bool`. -/
@[expose] def allBool₂ (p : Bool → Bool → Bool) : Bool :=
  p false false && p false true && p true false && p true true

private lemma allBool₂_iff {p : Bool → Bool → Bool} :
    allBool₂ p = true ↔ ∀ b₁ b₂ : Bool, p b₁ b₂ = true := by
  constructor
  · intro h b₁ b₂; simp only [allBool₂, Bool.and_eq_true] at h; cases b₁ <;> cases b₂ <;> tauto
  · intro h; simp [allBool₂, h false false, h false true, h true false, h true true]

/-! ### 2. Computable `regQBit` and `QLinear` Evaluators -/

/-- Fuel-bounded structurally recursive `{0, 1}` regular paperfolding evaluator. -/
@[expose] def regQBitFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n % 2 = 0 then regQBitFuel fuel (n / 2)
    else (n / 2) % 2

/-- Direct computable `{0, 1}` regular paperfolding evaluator matching `regQ`. -/
@[expose] def regQBit (n : ℕ) : ℕ :=
  regQBitFuel n n

private lemma regQBitFuel_eq_regQ : ∀ fuel n : ℕ, n ≤ fuel → regQBitFuel fuel n = regQ n
  | 0, n, hn => by
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    exact regQ_zero.symm
  | fuel + 1, n, hn => by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [regQBitFuel]
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hmod : (2 * k) % 2 = 0 := by omega
        have hk : k ≤ fuel := by omega
        rw [regQBitFuel, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), Nat.mul_div_right k (by decide),
          regQBitFuel_eq_regQ fuel k hk, regQ_two_mul]
      · have hne0 : 2 * k + 1 ≠ 0 := by omega
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        rw [regQBitFuel, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmod),
          show (2 * k + 1) / 2 = k by omega, regQ_two_mul_add_one]

/-- `regQBit` agrees identically with `regQ`. -/
theorem regQBit_eq_regQ (n : ℕ) : regQBit n = regQ n :=
  regQBitFuel_eq_regQ n n le_rfl

/-- Quasilinear expression `A * t + B + C * (t % 2) + D * regQ t` over `ℕ → ℤ`. -/
structure QLinear where
  /-- Linear coefficient of `t`. -/
  A : ℕ
  /-- Constant offset. -/
  B : ℤ
  /-- Coefficient of `t % 2`. -/
  C : ℤ
  /-- Coefficient of `regQ t`. -/
  D : ℤ

/-- Exposed Boolean equality test on `QLinear` for cross-file kernel `decide`. -/
@[expose] def QLinear.beq (r₁ r₂ : QLinear) : Bool :=
  r₁.A == r₂.A && r₁.B == r₂.B && r₁.C == r₂.C && r₁.D == r₂.D

private lemma QLinear.beq_eq_true_iff {r₁ r₂ : QLinear} :
    QLinear.beq r₁ r₂ = true ↔ r₁ = r₂ := by
  cases r₁; cases r₂
  simp only [QLinear.beq, Bool.and_eq_true, beq_iff_eq, QLinear.mk.injEq]
  tauto

/-- Evaluates a `QLinear` rule at `t : ℕ`. -/
@[expose] def QLinear.eval (r : QLinear) (t : ℕ) : ℤ :=
  (r.A : ℤ) * (t : ℤ) + r.B + r.C * ((t % 2 : ℕ) : ℤ) + r.D * (regQBit t : ℤ)

/-- Definitional unfolding of `QLinear.eval` in terms of `regQ`. -/
theorem QLinear.eval_def (r : QLinear) (t : ℕ) :
    r.eval t = (r.A : ℤ) * (t : ℤ) + r.B + r.C * ((t % 2 : ℕ) : ℤ) + r.D * (regQ t : ℤ) := by
  rw [QLinear.eval, regQBit_eq_regQ]

/-- Non-linear parity/paperfolding constant contribution of a `QLinear` rule. -/
@[expose] def QLinear.constPart (r : QLinear) (b₁ b₂ : Bool) : ℤ :=
  r.B + (if b₁ then r.C else 0) + (if b₂ then r.D else 0)

private lemma QLinear.eval_eq_constPart (r : QLinear) (q : ℕ) :
    r.eval q = (r.A : ℤ) * (q : ℤ) +
      r.constPart (decide (q % 2 = 1)) (decide (regQ q = 1)) := by
  rw [QLinear.eval_def, QLinear.constPart]
  rcases Nat.mod_two_eq_zero_or_one q with h1 | h1 <;>
    rcases regQ_eq_zero_or_one q with h2 | h2 <;> simp [h1, h2] <;> ring

/-- Pulls `r` back along `u ↦ 2 * u`. -/
@[expose] def QLinear.compTwoMul (r : QLinear) : QLinear :=
  { A := 2 * r.A, B := r.B, C := 0, D := r.D }

/-- Pulls `r` back along `u ↦ 2 * u + 1`. -/
@[expose] def QLinear.compTwoMulAddOne (r : QLinear) : QLinear :=
  { A := 2 * r.A, B := r.A + r.B + r.C, C := r.D, D := 0 }

private lemma QLinear.compTwoMul_eval (r : QLinear) (u : ℕ) :
    r.compTwoMul.eval u = r.eval (2 * u) := by
  rw [QLinear.eval_def, QLinear.eval_def, QLinear.compTwoMul, Nat.mul_mod_right, regQ_two_mul]
  push_cast; ring

private lemma QLinear.compTwoMulAddOne_eval (r : QLinear) (u : ℕ) :
    r.compTwoMulAddOne.eval u = r.eval (2 * u + 1) := by
  rw [QLinear.eval_def, QLinear.eval_def, QLinear.compTwoMulAddOne,
    show (2 * u + 1) % 2 = 1 by omega, regQ_two_mul_add_one]
  push_cast; ring

/-- Pulls `r` back along `t ↦ 2 ^ k * t + m` for `m < 2 ^ k`. -/
@[expose] def QLinear.shiftScale : ℕ → ℕ → QLinear → QLinear
  | 0, _, r => r
  | k + 1, m, r =>
    QLinear.shiftScale k (m / 2) (if m % 2 = 0 then r.compTwoMul else r.compTwoMulAddOne)

private lemma QLinear.shiftScale_eval (k m : ℕ) (hm : m < 2 ^ k) (r : QLinear) (t : ℕ) :
    (r.shiftScale k m).eval t = r.eval (2 ^ k * t + m) := by
  induction k generalizing m r with
  | zero =>
    obtain rfl : m = 0 := by simpa using hm
    simp [QLinear.shiftScale]
  | succ k ih =>
    have hm2 : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
    have hdm : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    rw [QLinear.shiftScale]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · simp only [hmod, ↓reduceIte]
      rw [ih (m / 2) hm2 r.compTwoMul, QLinear.compTwoMul_eval]
      congr 1
      conv_rhs => rw [← hdm, hmod, pow_succ']
      ring
    · simp only [hmod, one_ne_zero, ↓reduceIte]
      rw [ih (m / 2) hm2 r.compTwoMulAddOne, QLinear.compTwoMulAddOne_eval]
      congr 1
      conv_rhs => rw [← hdm, hmod, pow_succ']
      ring

/-- Period-`M` sequence specified by base values for `n < M` and `QLinear` rules on `n / M ≥ 1`.
-/
structure QLinearSeq (M : ℕ) where
  /-- Values for `n < M`. -/
  baseVals : Fin M → ℤ
  /-- Quasilinear rules on `n / M` for `n ≥ M`. -/
  rules : Fin M → QLinear

/-- Evaluates a `QLinearSeq M` at `n : ℕ`. -/
@[expose] def QLinearSeq.eval {M : ℕ} [NeZero M] (S : QLinearSeq M) (n : ℕ) : ℤ :=
  let q := n / M
  let r : Fin M := ⟨n % M, Nat.mod_lt n (NeZero.pos M)⟩
  if q = 0 then S.baseVals r else (S.rules r).eval q

private lemma two_mul_add_lt_pow {L d v : ℕ} (hv : v < 2 ^ L) (hd : d < 2) :
    2 ^ L * d + v < 2 ^ (L + 1) := by
  rw [pow_succ']
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · have hd0 : d = 0 := by omega
    simp only [hd0, mul_zero, zero_add]; omega
  · have hd1 : d = 1 := by omega
    simp only [hd1, mul_one]; omega

private lemma QLinearSeq.eval_split {K : ℕ} [NeZero K] (S : QLinearSeq (4 * K))
    {L₁' vx₁' E : ℕ} (hvx : vx₁' < 2 ^ L₁') (hE : 2 ≤ E) (hLE : L₁' ≤ E) (x : ℕ) :
    let d := E - L₁'; let r := x % 2 ^ d; let x' := x / 2 ^ d
    let rem := x' % K; let q := x' / K; let off := 2 ^ L₁' * r + vx₁'
    let m := (2 ^ E * rem + off) / (4 * K)
    let j : Fin (4 * K) := ⟨(2 ^ E * rem + off) % (4 * K),
      Nat.mod_lt _ (Nat.mul_pos (by decide) (NeZero.pos K))⟩
    r < 2 ^ d ∧ rem < K ∧
    (q = 0 → S.eval (2 ^ L₁' * x + vx₁') = S.eval (2 ^ E * rem + off)) ∧
    (1 ≤ q → S.eval (2 ^ L₁' * x + vx₁') = ((S.rules j).shiftScale (E - 2) m).eval q) := by
  intro d r x' rem q off m j
  have hK : 0 < K := NeZero.pos K
  have hM : 0 < 4 * K := Nat.mul_pos (by decide) hK
  have hr : r < 2 ^ d := Nat.mod_lt x (Nat.two_pow_pos d)
  have hrem : rem < K := Nat.mod_lt x' hK
  have hL₁'_eq : L₁' + d = E := by omega
  have hoff : off < 2 ^ E := by
    calc off < 2 ^ L₁' * r + 2 ^ L₁' := Nat.add_lt_add_left hvx _
      _ = 2 ^ L₁' * (r + 1) := by ring
      _ ≤ 2 ^ L₁' * 2 ^ d := Nat.mul_le_mul_left _ hr
      _ = 2 ^ (L₁' + d) := (pow_add 2 L₁' d).symm
      _ = 2 ^ E := by rw [hL₁'_eq]
  have harg : 2 ^ L₁' * x + vx₁' = 2 ^ E * (K * q + rem) + off := by
    calc 2 ^ L₁' * x + vx₁'
        = 2 ^ L₁' * (2 ^ d * x' + r) + vx₁' := by rw [Nat.div_add_mod]
      _ = (2 ^ L₁' * 2 ^ d) * x' + (2 ^ L₁' * r + vx₁') := by ring
      _ = 2 ^ E * (K * q + rem) + off := by rw [← pow_add, hL₁'_eq, Nat.div_add_mod]
  refine ⟨hr, hrem, fun hq0 ↦ by rw [harg, hq0, mul_zero, zero_add], fun hq1 ↦ ?_⟩
  have hpow : 2 ^ E = 4 * 2 ^ (E - 2) := by
    conv_lhs => rw [show E = (E - 2) + 2 by omega, pow_add]
    ring
  have hm_lt : m < 2 ^ (E - 2) := by
    rw [Nat.div_lt_iff_lt_mul hM]
    calc 2 ^ E * rem + off < 2 ^ E * rem + 2 ^ E := Nat.add_lt_add_left hoff _
      _ = 2 ^ E * (rem + 1) := by ring
      _ ≤ 2 ^ E * K := Nat.mul_le_mul_left _ hrem
      _ = 2 ^ (E - 2) * (4 * K) := by rw [hpow]; ring
  have hdecomp : 2 ^ E * (K * q + rem) + off = (4 * K) * (2 ^ (E - 2) * q + m) + j.1 := by
    have hdm : (4 * K) * m + j.1 = 2 ^ E * rem + off := Nat.div_add_mod _ (4 * K)
    calc 2 ^ E * (K * q + rem) + off
        = (4 * 2 ^ (E - 2)) * (K * q) + (2 ^ E * rem + off) := by rw [← hpow]; ring
      _ = (4 * K) * (2 ^ (E - 2) * q + m) + j.1 := by rw [← hdm]; ring
  have hdiv : (2 ^ E * (K * q + rem) + off) / (4 * K) = 2 ^ (E - 2) * q + m := by
    rw [hdecomp, Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (2 ^ E * (K * q + rem) + off) % (4 * K) = j.1 := by
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hpos : 2 ^ (E - 2) * q + m ≠ 0 := by
    have h2pos : 1 ≤ 2 ^ (E - 2) := Nat.one_le_two_pow; nlinarith
  rw [harg, QLinearSeq.eval]
  simp only [hdiv, hpos, ↓reduceIte]
  have hj_eq : (⟨(2 ^ E * (K * q + rem) + off) % (4 * K),
      Nat.mod_lt _ hM⟩ : Fin (4 * K)) = j := Fin.ext hmod
  rw [hj_eq, QLinear.shiftScale_eval (E - 2) m hm_lt]

/-! ### 3. Finite-State DFAO and Synchronized DFA Verification Certificates -/

/-- Single-state consistency check for a `TauCeti.DFAO` against a `QLinearSeq (4 * K)`. -/
@[expose] def dfaoStateOk {N K : ℕ} [NeZero K] (M_aut : TauCeti.DFAO (Fin 2) (Fin N) ℕ)
    (L v : Fin N → ℕ) (S : QLinearSeq (4 * K)) (s : Fin N) : Bool :=
  have hM : 0 < 4 * K := Nat.mul_pos (by decide) (NeZero.pos K)
  decide (v s < 2 ^ L s) && ((M_aut.output s : ℤ) == S.eval (v s)) &&
  allLt 2 fun dx ↦ if hdx : dx < 2 then
    let ns := M_aut.step s ⟨dx, hdx⟩
    let L₁' := L s + 1; let v₁' := 2 ^ L s * dx + v s; let L₂ := L ns; let v₂ := v ns
    let Lstar := max L₁' L₂ + 2; let d := Lstar - L₁'; let E₁ := Lstar; let E₂ := L₂ + d
    allLt (2 ^ d) fun r ↦ allLt K fun rem ↦
      let off₁ := 2 ^ L₁' * r + v₁'; let off₂ := 2 ^ L₂ * r + v₂
      let j₁ : Fin (4 * K) := ⟨(2 ^ E₁ * rem + off₁) % (4 * K), Nat.mod_lt _ hM⟩
      let j₂ : Fin (4 * K) := ⟨(2 ^ E₂ * rem + off₂) % (4 * K), Nat.mod_lt _ hM⟩
      (S.eval (2 ^ E₁ * rem + off₁) == S.eval (2 ^ E₂ * rem + off₂)) &&
      QLinear.beq ((S.rules j₁).shiftScale (E₁ - 2) ((2 ^ E₁ * rem + off₁) / (4 * K)))
        ((S.rules j₂).shiftScale (E₂ - 2) ((2 ^ E₂ * rem + off₂) / (4 * K)))
  else false

/-- Decidable certificate verifying a `TauCeti.DFAO` computes a `QLinearSeq (4 * K)`. -/
@[expose] def dfaoOk {N K : ℕ} [NeZero K] (M_aut : TauCeti.DFAO (Fin 2) (Fin N) ℕ)
    (L v : Fin N → ℕ) (S : QLinearSeq (4 * K)) : Bool :=
  allLt N fun s ↦ if hs : s < N then dfaoStateOk M_aut L v S ⟨s, hs⟩ else false

/-- Derives full digit-word evaluation of `M_aut` from `dfaoOk`. -/
theorem dfao_spec_of_ok {N K : ℕ} [NeZero N] [NeZero K]
    (M_aut : TauCeti.DFAO (Fin 2) (Fin N) ℕ) (L v : Fin N → ℕ) (S : QLinearSeq (4 * K))
    (f : ℕ → ℕ) (hf : ∀ n, (f n : ℤ) = S.eval n)
    (hstart : M_aut.start = 0) (hL0 : L 0 = 0) (hv0 : v 0 = 0)
    (hok : dfaoOk M_aut L v S = true) (n : ℕ) :
    M_aut.output (M_aut.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = f n := by
  have hs_ok : ∀ s : Fin N, dfaoStateOk M_aut L v S s = true :=
    fun s ↦ by simpa [s.isLt] using allLt_iff.mp hok s.1 s.isLt
  have hv_lt : ∀ s : Fin N, v s < 2 ^ L s := fun s ↦ by
    have h := hs_ok s
    simp only [dfaoStateOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hout : ∀ s : Fin N, (M_aut.output s : ℤ) = S.eval (v s) := fun s ↦ by
    have h := hs_ok s
    simp only [dfaoStateOk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  have hstep : ∀ (s : Fin N) (dx : Fin 2) (t : ℕ),
      S.eval (2 ^ L (M_aut.step s dx) * t + v (M_aut.step s dx)) =
        S.eval (2 ^ L s * (2 * t + dx.1) + v s) := by
    intro s dx t
    have h := hs_ok s
    simp only [dfaoStateOk, Bool.and_eq_true] at h
    have hdx_ok := allLt_iff.mp h.2 dx.1 dx.isLt
    have hdx_eta : (⟨dx.1, dx.isLt⟩ : Fin 2) = dx := Fin.eta dx _
    simp only [dx.isLt, ↓reduceDIte, hdx_eta] at hdx_ok
    set ns := M_aut.step s dx
    set L₁' := L s + 1; set v₁' := 2 ^ L s * dx.1 + v s
    set Lstar := max L₁' (L ns) + 2; set d := Lstar - L₁'
    obtain ⟨hr_lt, hrem_lt, h1_0, h1_pos⟩ := S.eval_split
      (two_mul_add_lt_pow (hv_lt s) dx.isLt) (by omega : 2 ≤ Lstar) (by omega) t
    obtain ⟨_, _, h2_0, h2_pos⟩ :=
      S.eval_split (hv_lt ns) (by omega : 2 ≤ L ns + d) (by omega) t
    have hE₂_eq : L ns + d - L ns = d := by omega
    rw [hE₂_eq] at h2_0 h2_pos
    have hr_ok := allLt_iff.mp
      (allLt_iff.mp hdx_ok (t % 2 ^ d) hr_lt) ((t / 2 ^ d) % K) hrem_lt
    simp only [Bool.and_eq_true, beq_iff_eq, QLinear.beq_eq_true_iff] at hr_ok
    rw [show 2 ^ L s * (2 * t + dx.1) + v s = 2 ^ L₁' * t + v₁' by rw [pow_succ']; ring]
    by_cases hq0 : (t / 2 ^ d) / K = 0
    · rw [h1_0 hq0, h2_0 hq0]; exact hr_ok.1.symm
    · have hq1 : 1 ≤ (t / 2 ^ d) / K := Nat.pos_of_ne_zero hq0
      rw [h1_pos hq1, h2_pos hq1]
      exact congrArg (fun r ↦ r.eval ((t / 2 ^ d) / K)) hr_ok.2.symm
  have hgen : ∀ (w : List (Fin 2)) (s : Fin N),
      (M_aut.output (M_aut.evalFrom s w) : ℤ) =
        S.eval (2 ^ L s * Nat.ofDigits 2 (w.map Fin.val) + v s) := by
    intro w
    induction w with
    | nil => intro s; simp [hout]
    | cons d w ih =>
      intro s
      rw [TauCeti.DFAO.evalFrom_cons, ih (M_aut.step s d), hstep s d]
      simp [Nat.ofDigits_cons, add_comm]
  refine Nat.cast_injective (?_ : (M_aut.output _ : ℤ) = (f n : ℤ))
  rw [hf n, TauCeti.DFAO.eval_eq_evalFrom, hstart, hgen, hL0, hv0,
    Nat.map_val_map_ofNat_digits (by decide), Nat.ofDigits_digits]
  simp

/-- Derives full digit-word evaluation for a `TauCeti.DFAO` directly from state-function
recurrences `F s (2 * t + d) = F (M.step s d) t`. -/
theorem dfao_output_eval_eq {σ Δ : Type*} (M : TauCeti.DFAO (Fin 2) σ Δ)
    (F : σ → ℕ → Δ) (hout : ∀ s, M.output s = F s 0)
    (hstep : ∀ s (d : Fin 2) t, F (M.step s d) t = F s (2 * t + d.1)) (n : ℕ) :
    M.output (M.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = F M.start n := by
  have hgen : ∀ (w : List (Fin 2)) (s : σ),
      M.output (M.evalFrom s w) = F s (Nat.ofDigits 2 (w.map Fin.val)) := by
    intro w
    induction w with
    | nil => intro s; simp [hout]
    | cons d w ih =>
      intro s
      rw [TauCeti.DFAO.evalFrom_cons, ih (M.step s d), hstep s d]
      simp [Nat.ofDigits_cons, add_comm]
  rw [TauCeti.DFAO.eval_eq_evalFrom, hgen, Nat.map_val_map_ofNat_digits (by decide),
    Nat.ofDigits_digits]

private lemma nat_pow_mul_add_eq_iff_div {L vy : ℕ} {c : ℤ}
    (_hle : (vy : ℤ) ≤ c) (hmod : (c - (vy : ℤ)) % (2 ^ L : ℤ) = 0) (y : ℕ) :
    ((2 ^ L * y + vy : ℕ) : ℤ) = c ↔ (y : ℤ) = (c - (vy : ℤ)) / (2 ^ L : ℤ) := by
  set P : ℤ := (2 ^ L : ℤ)
  have hP : 0 < P := Int.natCast_pos.mpr (Nat.two_pow_pos L)
  have hdm : P * ((c - (vy : ℤ)) / P) + (c - (vy : ℤ)) % P = c - (vy : ℤ) :=
    Int.mul_ediv_add_emod (c - (vy : ℤ)) P
  rw [hmod, add_zero] at hdm
  constructor
  · intro hy
    exact mul_left_cancel₀ hP.ne' (by
      calc P * (y : ℤ) = ((2 ^ L * y + vy : ℕ) : ℤ) - (vy : ℤ) := by push_cast; ring
        _ = c - (vy : ℤ) := by rw [hy]
        _ = P * ((c - (vy : ℤ)) / P) := hdm.symm)
  · intro hy
    calc ((2 ^ L * y + vy : ℕ) : ℤ) = P * (y : ℤ) + (vy : ℤ) := by push_cast; ring
      _ = P * ((c - (vy : ℤ)) / P) + (vy : ℤ) := by rw [hy]
      _ = c - (vy : ℤ) + (vy : ℤ) := by rw [hdm]
      _ = c := by ring

private lemma exists_nat_pow_mul_add_eq (L vy : ℕ) (z : ℤ) :
    (∃ y : ℕ, ((2 ^ L * y + vy : ℕ) : ℤ) = z) ↔
      (vy : ℤ) ≤ z ∧ (z - (vy : ℤ)) % (2 ^ L : ℤ) = 0 := by
  set P : ℤ := (2 ^ L : ℤ)
  have hP : 0 < P := Int.natCast_pos.mpr (Nat.two_pow_pos L)
  constructor
  · rintro ⟨y, rfl⟩
    have hy : 0 ≤ P * (y : ℤ) := mul_nonneg hP.le (Int.natCast_nonneg y)
    have hadd : (vy : ℤ) ≤ ((2 ^ L * y + vy : ℕ) : ℤ) := by
      have hcast : ((2 ^ L * y + vy : ℕ) : ℤ) = P * (y : ℤ) + (vy : ℤ) := by push_cast; ring
      omega
    exact ⟨hadd, by
      rw [show ((2 ^ L * y + vy : ℕ) : ℤ) - (vy : ℤ) = P * (y : ℤ) by push_cast; ring,
        Int.mul_emod_right]⟩
  · rintro ⟨hle, hmod⟩
    set q : ℤ := (z - (vy : ℤ)) / P
    exact ⟨q.toNat, (nat_pow_mul_add_eq_iff_div hle hmod q.toNat).mpr
      (Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hle) hP.le))⟩

private lemma exists_nat_pow_mul_add_eq_qlinear (L vy A : ℕ) (hA : A % 2 ^ L = 0)
    (C_q : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    let z : ℤ := (A : ℤ) * (q : ℤ) + C_q
    let P : ℤ := (2 ^ L : ℤ)
    let val : ℤ := C_q - (vy : ℤ)
    (z - (vy : ℤ)) % P = val % P ∧ (val % P = 0 → 0 ≤ (A : ℤ) + val →
      ∀ y : ℕ, (((2 ^ L * y + vy : ℕ) : ℤ) = z ↔
        (y : ℤ) = ((A / 2 ^ L : ℕ) : ℤ) * (q : ℤ) + val / P)) := by
  intro z P val
  have hP : 0 < P := Int.natCast_pos.mpr (Nat.two_pow_pos L)
  have hA_eq : A = 2 ^ L * (A / 2 ^ L) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hA)).symm
  have hsub : z - (vy : ℤ) = P * (((A / 2 ^ L : ℕ) : ℤ) * (q : ℤ)) + val := by
    dsimp only [z, P, val]; (conv_lhs => rw [hA_eq]); push_cast; ring
  refine ⟨by rw [hsub, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod],
    fun hmod _hnonneg y ↦ ?_⟩
  have hdiv : (z - (vy : ℤ)) / P = ((A / 2 ^ L : ℕ) : ℤ) * (q : ℤ) + val / P := by
    rw [hsub, add_comm, Int.add_mul_ediv_left _ _ hP.ne', add_comm]
  have hle : (vy : ℤ) ≤ z := by
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hAq : (A : ℤ) ≤ (A : ℤ) * (q : ℤ) := le_mul_of_one_le_right (Int.natCast_nonneg A) hq1
    dsimp only [z, val] at *; omega
  have hz_mod : (z - (vy : ℤ)) % P = 0 := by
    rw [hsub, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod, hmod]
  rw [nat_pow_mul_add_eq_iff_div hle hz_mod y, hdiv]

private lemma q0_equiv (L₁ vy₁ L₂ vy₂ : ℕ) (c₁ c₂ : ℤ)
    (hok : (decide ((vy₁ : ℤ) ≤ c₁) && ((c₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) == 0)) =
           (decide ((vy₂ : ℤ) ≤ c₂) && ((c₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) == 0)))
    (hdiv : (decide ((vy₁ : ℤ) ≤ c₁) && ((c₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) == 0)) = true →
            (c₁ - (vy₁ : ℤ)) / (2 ^ L₁ : ℤ) = (c₂ - (vy₂ : ℤ)) / (2 ^ L₂ : ℤ))
    (y : ℕ) : ((2 ^ L₁ * y + vy₁ : ℕ) : ℤ) = c₁ ↔ ((2 ^ L₂ * y + vy₂ : ℕ) : ℤ) = c₂ := by
  set ok₁ := decide ((vy₁ : ℤ) ≤ c₁) && ((c₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) == 0)
  set ok₂ := decide ((vy₂ : ℤ) ≤ c₂) && ((c₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) == 0)
  cases h1 : ok₁
  · have h2 : ok₂ = false := hok.symm.trans h1
    have hn₁ : ¬ ∃ y₀ : ℕ, ((2 ^ L₁ * y₀ + vy₁ : ℕ) : ℤ) = c₁ := by
      rw [exists_nat_pow_mul_add_eq]; rintro ⟨hle, hmod⟩; simp [ok₁, hle, hmod] at h1
    have hn₂ : ¬ ∃ y₀ : ℕ, ((2 ^ L₂ * y₀ + vy₂ : ℕ) : ℤ) = c₂ := by
      rw [exists_nat_pow_mul_add_eq]; rintro ⟨hle, hmod⟩; simp [ok₂, hle, hmod] at h2
    exact ⟨fun hy₁ ↦ absurd ⟨y, hy₁⟩ hn₁, fun hy₂ ↦ absurd ⟨y, hy₂⟩ hn₂⟩
  · have h2 : ok₂ = true := hok.symm.trans h1
    have hdiv' := hdiv h1
    simp only [ok₁, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    simp only [ok₂, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    rw [nat_pow_mul_add_eq_iff_div h1.1 h1.2 y,
      nat_pow_mul_add_eq_iff_div h2.1 h2.2 y, hdiv']

private lemma qpos_equiv (L₁ vy₁ L₂ vy₂ A₁ A₂ : ℕ) (C₁ C₂ : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hA1 : A₁ % 2 ^ L₁ = 0) (hA2 : A₂ % 2 ^ L₂ = 0) (hAdiv : A₁ / 2 ^ L₁ = A₂ / 2 ^ L₂)
    (hmod : ((C₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) == 0) = ((C₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) == 0))
    (htail : ((C₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) == 0) = true →
      0 ≤ (A₁ : ℤ) + (C₁ - (vy₁ : ℤ)) ∧ 0 ≤ (A₂ : ℤ) + (C₂ - (vy₂ : ℤ)) ∧
      (C₁ - (vy₁ : ℤ)) / (2 ^ L₁ : ℤ) = (C₂ - (vy₂ : ℤ)) / (2 ^ L₂ : ℤ)) (y : ℕ) :
    ((2 ^ L₁ * y + vy₁ : ℕ) : ℤ) = (A₁ : ℤ) * (q : ℤ) + C₁ ↔
      ((2 ^ L₂ * y + vy₂ : ℕ) : ℤ) = (A₂ : ℤ) * (q : ℤ) + C₂ := by
  have hql₁ := exists_nat_pow_mul_add_eq_qlinear L₁ vy₁ A₁ hA1 C₁ hq
  have hql₂ := exists_nat_pow_mul_add_eq_qlinear L₂ vy₂ A₂ hA2 C₂ hq
  cases hm1 : ((C₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) == 0)
  · have hm2 : ((C₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) == 0) = false := hmod.symm.trans hm1
    have hne1 : (C₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) ≠ 0 := by simpa using hm1
    have hne2 : (C₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) ≠ 0 := by simpa using hm2
    exact ⟨fun hy₁ ↦ absurd ((exists_nat_pow_mul_add_eq L₁ vy₁ _).mp ⟨y, hy₁⟩).2
        (by rw [hql₁.1]; exact hne1),
      fun hy₂ ↦ absurd ((exists_nat_pow_mul_add_eq L₂ vy₂ _).mp ⟨y, hy₂⟩).2
        (by rw [hql₂.1]; exact hne2)⟩
  · have hm2 : ((C₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) == 0) = true := hmod.symm.trans hm1
    have hmod1 : (C₁ - (vy₁ : ℤ)) % (2 ^ L₁ : ℤ) = 0 := by simpa using hm1
    have hmod2 : (C₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) = 0 := by simpa using hm2
    obtain ⟨hn1, hn2, hdiv⟩ := htail hm1
    rw [hql₁.2 hmod1 hn1 y, hql₂.2 hmod2 hn2 y, hAdiv, hdiv]

/-- Verifies a transition from a live state into a dead state has no valid `y` continuation. -/
@[expose] def dfaDeadCheck {K : ℕ} [NeZero K] (S : QLinearSeq (4 * K))
    (L₁' vx₁' vy₁' : ℕ) : Bool :=
  have hM : 0 < 4 * K := Nat.mul_pos (by decide) (NeZero.pos K)
  let Lstar := max L₁' 2
  allLt (2 ^ (Lstar - L₁')) fun r ↦ allLt K fun rem ↦
    let off₁ := 2 ^ L₁' * r + vx₁'; let c₁ := S.eval (2 ^ Lstar * rem + off₁)
    let ok₀ := decide ((vy₁' : ℤ) ≤ c₁) && ((c₁ - (vy₁' : ℤ)) % (2 ^ L₁' : ℤ) == 0)
    let j₁ : Fin (4 * K) := ⟨(2 ^ Lstar * rem + off₁) % (4 * K), Nat.mod_lt _ hM⟩
    let R₁ := (S.rules j₁).shiftScale (Lstar - 2) ((2 ^ Lstar * rem + off₁) / (4 * K))
    (!ok₀) && (R₁.A % 2 ^ L₁' == 0) &&
    allBool₂ fun b₁ b₂ ↦ (R₁.constPart b₁ b₂ - (vy₁' : ℤ)) % (2 ^ L₁' : ℤ) != 0

/-- Verifies a transition between two live states preserves graph membership equivalence. -/
@[expose] def dfaLiveCheck {K : ℕ} [NeZero K] (S : QLinearSeq (4 * K))
    (L₁' vx₁' vy₁' L₂ vx₂ vy₂ : ℕ) : Bool :=
  have hM : 0 < 4 * K := Nat.mul_pos (by decide) (NeZero.pos K)
  let Lstar := max L₁' L₂ + 2; let d := Lstar - L₁'; let E₁ := Lstar; let E₂ := L₂ + d
  allLt (2 ^ d) fun r ↦ allLt K fun rem ↦
    let off₁ := 2 ^ L₁' * r + vx₁'; let off₂ := 2 ^ L₂ * r + vx₂
    let c₁ := S.eval (2 ^ E₁ * rem + off₁); let c₂ := S.eval (2 ^ E₂ * rem + off₂)
    let ok₁ := decide ((vy₁' : ℤ) ≤ c₁) && ((c₁ - (vy₁' : ℤ)) % (2 ^ L₁' : ℤ) == 0)
    let ok₂ := decide ((vy₂ : ℤ) ≤ c₂) && ((c₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) == 0)
    let q0Ok := (ok₁ == ok₂) &&
      (if ok₁ then
        (c₁ - (vy₁' : ℤ)) / (2 ^ L₁' : ℤ) == (c₂ - (vy₂ : ℤ)) / (2 ^ L₂ : ℤ)
      else true)
    let j₁ : Fin (4 * K) := ⟨(2 ^ E₁ * rem + off₁) % (4 * K), Nat.mod_lt _ hM⟩
    let j₂ : Fin (4 * K) := ⟨(2 ^ E₂ * rem + off₂) % (4 * K), Nat.mod_lt _ hM⟩
    let R₁ := (S.rules j₁).shiftScale (E₁ - 2) ((2 ^ E₁ * rem + off₁) / (4 * K))
    let R₂ := (S.rules j₂).shiftScale (E₂ - 2) ((2 ^ E₂ * rem + off₂) / (4 * K))
    let qPosOk := (R₁.A % 2 ^ L₁' == 0) && (R₂.A % 2 ^ L₂ == 0) &&
      (R₁.A / 2 ^ L₁' == R₂.A / 2 ^ L₂) &&
      allBool₂ fun b₁ b₂ ↦
        let val₁ := R₁.constPart b₁ b₂ - (vy₁' : ℤ)
        let val₂ := R₂.constPart b₁ b₂ - (vy₂ : ℤ)
        let mod₁ := val₁ % (2 ^ L₁' : ℤ) == 0
        (mod₁ == (val₂ % (2 ^ L₂ : ℤ) == 0)) &&
        (if mod₁ then
          decide (0 ≤ (R₁.A : ℤ) + val₁) && decide (0 ≤ (R₂.A : ℤ) + val₂) &&
          (val₁ / (2 ^ L₁' : ℤ) == val₂ / (2 ^ L₂ : ℤ))
        else true)
    q0Ok && qPosOk

/-- Single-state consistency check for a synchronized `DFA` against a `QLinearSeq (4 * K)`. -/
@[expose] def dfaStateOk {N K : ℕ} [NeZero K] (M_dfa : DFA (Fin 2 × Fin 2) (Fin N))
    (isLive : Fin N → Bool) (L vx vy : Fin N → ℕ) (S : QLinearSeq (4 * K))
    (s : Fin N) : Bool :=
  (if isLive s then decide (vx s < 2 ^ L s) && decide (vy s < 2 ^ L s) else true) &&
  allLt 2 fun dx ↦ allLt 2 fun dy ↦
    if hdx : dx < 2 then if hdy : dy < 2 then
      let ns := M_dfa.step s (⟨dx, hdx⟩, ⟨dy, hdy⟩)
      if !isLive s then !isLive ns
      else
        let L₁' := L s + 1; let vx₁' := 2 ^ L s * dx + vx s; let vy₁' := 2 ^ L s * dy + vy s
        if !isLive ns then dfaDeadCheck S L₁' vx₁' vy₁'
        else dfaLiveCheck S L₁' vx₁' vy₁' (L ns) (vx ns) (vy ns)
    else false else false

/-- Decidable certificate verifying a synchronized `DFA` recognizes the graph of a
`QLinearSeq (4 * K)`. -/
@[expose] def dfaOk {N K : ℕ} [NeZero K] (M_dfa : DFA (Fin 2 × Fin 2) (Fin N))
    (isLive : Fin N → Bool) (L vx vy : Fin N → ℕ) (S : QLinearSeq (4 * K)) : Bool :=
  allLt N fun s ↦ if hs : s < N then dfaStateOk M_dfa isLive L vx vy S ⟨s, hs⟩ else false

/-- Derives all-word synchronized graph acceptance of `M_dfa` from `dfaOk`. -/
theorem dfa_spec_of_ok {N K : ℕ} [NeZero K]
    (M_dfa : DFA (Fin 2 × Fin 2) (Fin N))
    (isLive : Fin N → Bool) (L vx vy : Fin N → ℕ) (S : QLinearSeq (4 * K))
    (f : ℕ → ℕ) (hf : ∀ n, (f n : ℤ) = S.eval n)
    (hstart_live : isLive M_dfa.start = true)
    (hstart_L : L M_dfa.start = 0)
    (hstart_vx : vx M_dfa.start = 0)
    (hstart_vy : vy M_dfa.start = 0)
    (hacc : ∀ s : Fin N, s ∈ M_dfa.accept ↔ isLive s = true ∧ S.eval (vx s) = (vy s : ℤ))
    (hok : dfaOk M_dfa isLive L vx vy S = true) :
    ∀ w : List (Fin 2 × Fin 2),
      w ∈ M_dfa.accepts ↔
        Nat.ofDigits 2 (w.map fun p ↦ (p.2 : ℕ)) =
          f (Nat.ofDigits 2 (w.map fun p ↦ (p.1 : ℕ))) := by
  have hM : 0 < 4 * K := Nat.mul_pos (by decide) (NeZero.pos K)
  let P : Fin N → ℕ → ℕ → Prop :=
    fun s x y ↦ isLive s = true ∧ ((2 ^ L s * y + vy s : ℕ) : ℤ) = S.eval (2 ^ L s * x + vx s)
  have hs_ok : ∀ s : Fin N, dfaStateOk M_dfa isLive L vx vy S s = true :=
    fun s ↦ by simpa [s.isLt] using allLt_iff.mp hok s.1 s.isLt
  have hv_lt : ∀ s : Fin N, isLive s = true → vx s < 2 ^ L s ∧ vy s < 2 ^ L s := fun s hs ↦ by
    have h := hs_ok s
    simp only [dfaStateOk, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hacc' : ∀ s : Fin N, s ∈ M_dfa.accept ↔ P s 0 0 := fun s ↦ by
    rw [hacc s]; simp only [P, mul_zero, zero_add]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
  have hstep' : ∀ (s : Fin N) (x y : ℕ) (d : Fin 2 × Fin 2),
      P s (2 * x + d.1.1) (2 * y + d.2.1) ↔ P (M_dfa.step s d) x y := by
    intro s x y ⟨dx, dy⟩
    have h := hs_ok s; simp only [dfaStateOk, Bool.and_eq_true] at h
    have hdd := allLt_iff.mp (allLt_iff.mp h.2 dx.1 dx.isLt) dy.1 dy.isLt
    have hd_eta : ((⟨dx.1, dx.isLt⟩, ⟨dy.1, dy.isLt⟩) : Fin 2 × Fin 2) = (dx, dy) :=
      Prod.ext (Fin.eta dx _) (Fin.eta dy _)
    simp only [dx.isLt, dy.isLt, ↓reduceDIte, hd_eta] at hdd
    set ns := M_dfa.step s (dx, dy)
    cases hsl : isLive s
    · simp [P, hsl, (by simpa [hsl] using hdd : isLive ns = false)]
    · obtain ⟨hvx_s, _⟩ := hv_lt s hsl
      set L₁' := L s + 1
      set vx₁' := 2 ^ L s * dx.1 + vx s
      set vy₁' := 2 ^ L s * dy.1 + vy s
      have hvx₁'_lt : vx₁' < 2 ^ L₁' := two_mul_add_lt_pow hvx_s dx.isLt
      have hx_rw : 2 ^ L s * (2 * x + dx.1) + vx s = 2 ^ L₁' * x + vx₁' := by
        rw [pow_succ']; ring
      have hy_rw : 2 ^ L s * (2 * y + dy.1) + vy s = 2 ^ L₁' * y + vy₁' := by
        rw [pow_succ']; ring
      cases hnsl : isLive ns
      · simp only [hsl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnsl] at hdd
        simp only [P, hsl, hx_rw, hy_rw, true_and, hnsl, Bool.false_eq_true, false_and, iff_false]
        intro hy_eq
        set Lstar := max L₁' 2; set d := Lstar - L₁'
        obtain ⟨hr_lt, hrem_lt, h1_0, h1_pos⟩ :=
          S.eval_split hvx₁'_lt (by omega : 2 ≤ Lstar) (by omega) x
        have hr_ok := allLt_iff.mp
          (allLt_iff.mp hdd (x % 2 ^ d) hr_lt) ((x / 2 ^ d) % K) hrem_lt
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hr_ok
        set q := (x / 2 ^ d) / K
        set rem := (x / 2 ^ d) % K
        set off₁ := 2 ^ L₁' * (x % 2 ^ d) + vx₁'
        by_cases hq0 : q = 0
        · rw [h1_0 hq0] at hy_eq
          obtain ⟨hle, hmod⟩ := (exists_nat_pow_mul_add_eq L₁' vy₁' _).mp ⟨y, hy_eq⟩
          have hf0 := hr_ok.1.1
          rw [decide_eq_true hle, beq_iff_eq.mpr hmod] at hf0
          simp at hf0
        · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
          rw [h1_pos hq1] at hy_eq
          set j₁ : Fin (4 * K) := ⟨(2 ^ Lstar * rem + off₁) % (4 * K), Nat.mod_lt _ hM⟩
          set R₁ := (S.rules j₁).shiftScale (Lstar - 2) ((2 ^ Lstar * rem + off₁) / (4 * K))
          rw [R₁.eval_eq_constPart] at hy_eq
          set b₁ := decide (q % 2 = 1); set b₂ := decide (regQ q = 1)
          have hmod_ne : (R₁.constPart b₁ b₂ - (vy₁' : ℤ)) % (2 ^ L₁' : ℤ) ≠ 0 := by
            simpa using allBool₂_iff.mp hr_ok.2 b₁ b₂
          have hql := (exists_nat_pow_mul_add_eq_qlinear L₁' vy₁' R₁.A hr_ok.1.2
            (R₁.constPart b₁ b₂) hq1).1
          exact hmod_ne (hql ▸ ((exists_nat_pow_mul_add_eq L₁' vy₁' _).mp ⟨y, hy_eq⟩).2)
      · obtain ⟨hvx₂_lt, _⟩ := hv_lt ns hnsl
        simp only [hsl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnsl] at hdd
        simp only [P, hsl, hx_rw, hy_rw, true_and, hnsl]
        set L₂ := L ns; set vx₂ := vx ns; set vy₂ := vy ns
        set Lstar := max L₁' L₂ + 2; set d := Lstar - L₁'; set E₁ := Lstar; set E₂ := L₂ + d
        obtain ⟨hr_lt, hrem_lt, h1_0, h1_pos⟩ :=
          S.eval_split hvx₁'_lt (by omega : 2 ≤ E₁) (by omega) x
        obtain ⟨_, _, h2_0, h2_pos⟩ := S.eval_split hvx₂_lt (by omega : 2 ≤ E₂) (by omega) x
        have hE₂_eq : E₂ - L₂ = d := by omega
        rw [hE₂_eq] at h2_0 h2_pos
        have hr_ok := allLt_iff.mp
          (allLt_iff.mp hdd (x % 2 ^ d) hr_lt) ((x / 2 ^ d) % K) hrem_lt
        simp only [Bool.and_eq_true] at hr_ok
        set q := (x / 2 ^ d) / K; set rem := (x / 2 ^ d) % K
        set off₁ := 2 ^ L₁' * (x % 2 ^ d) + vx₁'; set off₂ := 2 ^ L₂ * (x % 2 ^ d) + vx₂
        by_cases hq0 : q = 0
        · rw [h1_0 hq0, h2_0 hq0]
          have h0 := hr_ok.1; simp only [beq_iff_eq] at h0
          refine q0_equiv L₁' vy₁' L₂ vy₂ _ _ h0.1 (fun h1 ↦ ?_) y
          have h02 := h0.2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
          rw [ite_eq_left_of_eq_true _ _ (eq_true (And.intro (decide_eq_true h1.1) h1.2))] at h02
          exact beq_iff_eq.mp h02
        · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
          rw [h1_pos hq1, h2_pos hq1]
          set j₁ : Fin (4 * K) := ⟨(2 ^ E₁ * rem + off₁) % (4 * K), Nat.mod_lt _ hM⟩
          set j₂ : Fin (4 * K) := ⟨(2 ^ E₂ * rem + off₂) % (4 * K), Nat.mod_lt _ hM⟩
          set R₁ := (S.rules j₁).shiftScale (E₁ - 2) ((2 ^ E₁ * rem + off₁) / (4 * K))
          set R₂ := (S.rules j₂).shiftScale (E₂ - 2) ((2 ^ E₂ * rem + off₂) / (4 * K))
          rw [R₁.eval_eq_constPart, R₂.eval_eq_constPart]
          set b₁ := decide (q % 2 = 1); set b₂ := decide (regQ q = 1)
          have hp := hr_ok.2; simp only [beq_iff_eq] at hp
          have hb := allBool₂_iff.mp hp.2 b₁ b₂
          simp only [Bool.and_eq_true] at hb
          have hb1 : (((R₁.constPart b₁ b₂ - (vy₁' : ℤ)) % (2 ^ L₁' : ℤ) == 0)) =
              (((R₂.constPart b₁ b₂ - (vy₂ : ℤ)) % (2 ^ L₂ : ℤ) == 0)) := beq_iff_eq.mp hb.1
          refine qpos_equiv L₁' vy₁' L₂ vy₂ R₁.A R₂.A (R₁.constPart b₁ b₂)
            (R₂.constPart b₁ b₂) hq1 hp.1.1.1 hp.1.1.2 hp.1.2 hb1 (fun hm1 ↦ ?_) y
          have htail := hb.2
          rw [ite_eq_left_of_eq_true _ _ (eq_true (beq_iff_eq.mp hm1))] at htail
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htail
          exact ⟨htail.1.1, htail.1.2, htail.2⟩
  intro w
  rw [DFA.mem_accepts]
  change M_dfa.evalFrom M_dfa.start w ∈ M_dfa.accept ↔ _
  rw [M_dfa.accepts_iff_of_lsd_invariant P hacc' hstep' M_dfa.start w]
  simp only [P, hstart_live, hstart_L, pow_zero, one_mul, hstart_vx, hstart_vy, add_zero, true_and,
    ← hf]
  rw [Nat.cast_inj, eq_comm]

/-! ### 4. Residue-Class Bridges to `QLinearSeq` and `epsSeq` -/

/-- Value of `epsSeq` at multiples of `4`. -/
theorem epsSeq_four_mul (q : ℕ) : epsSeq (4 * q) = 0 := by
  rw [show 4 * q = 2 * (2 * q) by ring, epsSeq_two_mul]; omega

/-- Value of `epsSeq` at `4 * q + 1`. -/
theorem epsSeq_four_mul_add_one (q : ℕ) : epsSeq (4 * q + 1) = 1 - q % 2 := by
  rw [show 4 * q + 1 = 2 * (2 * q) + 1 by ring, epsSeq_two_mul_add_one, regQ_two_mul_add_one]

/-- Value of `epsSeq` at `4 * q + 2`. -/
theorem epsSeq_four_mul_add_two (q : ℕ) : epsSeq (4 * q + 2) = 1 := by
  rw [show 4 * q + 2 = 2 * (2 * q + 1) by ring, epsSeq_two_mul]; omega

/-- Value of `epsSeq` at `4 * q + 3`. -/
theorem epsSeq_four_mul_add_three (q : ℕ) : epsSeq (4 * q + 3) = 1 - regQ (q + 1) := by
  rw [show 4 * q + 3 = 2 * (2 * q + 1) + 1 by ring, epsSeq_two_mul_add_one,
    show 2 * q + 1 + 1 = 2 * (q + 1) by ring, regQ_two_mul]

/-- Verifies initial values `< 12` of `f` against `S.baseVals` using Table 1 values. -/
theorem hbase_of_table1 (f : ℕ → ℕ) (S : QLinearSeq 12) (L : List ℕ)
    (hf0 : f 0 = 0) (htab : List.ofFn (fun i : Fin 15 ↦ f (i + 1)) = L) (hlen : L.length = 15)
    (hcheck : (allLt 12 fun i ↦ if hi : i < 12 then
      (if i = 0 then (0 : ℤ) else (L[i - 1]'(by omega) : ℤ)) == S.baseVals ⟨i, hi⟩
      else false) = true) :
    ∀ i : Fin 12, (f i.1 : ℤ) = S.baseVals i := by
  intro ⟨i, hi⟩
  have hc := allLt_iff.mp hcheck i hi
  simp only [hi, ↓reduceDIte, beq_iff_eq] at hc
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa [hf0] using hc
  · have h1 : i - 1 < 15 := by omega
    have h2 : i - 1 < L.length := by omega
    have hget := congrArg (fun xs ↦ xs[i - 1]?) htab
    simp only [List.getElem?_ofFn, h1, ↓reduceDIte, List.getElem?_eq_getElem h2,
      Option.some.injEq] at hget
    rw [show i - 1 + 1 = i by omega] at hget
    have hne : ¬ (i = 0) := hi0
    simp only [hne, ↓reduceIte] at hc
    exact (congrArg Nat.cast hget).trans hc

/-- Establishes `(f n : ℤ) = S.eval n` from base values `< M` and rules on `M * q + r`. -/
theorem eq_qlinear_of_mod {M : ℕ} [NeZero M] (f : ℕ → ℕ) (S : QLinearSeq M)
    (hbase : ∀ i : Fin M, (f i.1 : ℤ) = S.baseVals i)
    (hrules : ∀ (q : ℕ) (r : Fin M), 1 ≤ q → (f (M * q + r.1) : ℤ) = (S.rules r).eval q)
    (n : ℕ) : (f n : ℤ) = S.eval n := by
  rw [QLinearSeq.eval]
  set q := n / M; set r : Fin M := ⟨n % M, Nat.mod_lt n (NeZero.pos M)⟩
  by_cases hq0 : q = 0
  · have hlt : n < M := (Nat.div_eq_zero_iff_lt (NeZero.pos M)).mp hq0
    have hn_eq : (⟨n, hlt⟩ : Fin M) = r := Fin.ext (Nat.mod_eq_of_lt hlt).symm
    simpa [hq0, ← hn_eq] using hbase ⟨n, hlt⟩
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hn_eq : M * q + r.1 = n := Nat.div_add_mod n M
    simp only [hq0, ↓reduceIte]; conv_lhs => rw [← hn_eq]
    exact hrules q r hq1

/-- Canonical period-`12` `QLinear` rules matching `a * k + b + c * epsSeq k` on residue classes
`3 * k + 3`, `3 * k + 4`, `3 * k + 5`. -/
@[expose] def qlinear12Mod3Rule (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (r : ℕ) : QLinear :=
  match r with
  | 0 => { A := (4 * a₀).toNat, B := b₀ - a₀ + c₀, C := 0, D := -c₀ }
  | 1 => { A := (4 * a₁).toNat, B := b₁ - a₁ + c₁, C := 0, D := -c₁ }
  | 2 => { A := (4 * a₂).toNat, B := b₂ - a₂ + c₂, C := 0, D := -c₂ }
  | 3 => { A := (4 * a₀).toNat, B := b₀, C := 0, D := 0 }
  | 4 => { A := (4 * a₁).toNat, B := b₁, C := 0, D := 0 }
  | 5 => { A := (4 * a₂).toNat, B := b₂, C := 0, D := 0 }
  | 6 => { A := (4 * a₀).toNat, B := a₀ + b₀ + c₀, C := -c₀, D := 0 }
  | 7 => { A := (4 * a₁).toNat, B := a₁ + b₁ + c₁, C := -c₁, D := 0 }
  | 8 => { A := (4 * a₂).toNat, B := a₂ + b₂ + c₂, C := -c₂, D := 0 }
  | 9 => { A := (4 * a₀).toNat, B := 2 * a₀ + b₀ + c₀, C := 0, D := 0 }
  | 10 => { A := (4 * a₁).toNat, B := 2 * a₁ + b₁ + c₁, C := 0, D := 0 }
  | _ => { A := (4 * a₂).toNat, B := 2 * a₂ + b₂ + c₂, C := 0, D := 0 }

/-- Bridges mod-`3` formulas `a * k + b + c * epsSeq k` directly to a period-`12` `QLinearSeq`. -/
theorem qlinear12_of_mod3 (f : ℕ → ℕ) (S : QLinearSeq 12) (L : List ℕ)
    (hf0 : f 0 = 0) (htab : List.ofFn (fun i : Fin 15 ↦ f (i + 1)) = L) (hlen : L.length = 15)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h3 : ∀ k, (f (3 * k + 3) : ℤ) = a₀ * k + b₀ + c₀ * (epsSeq k : ℤ))
    (h4 : ∀ k, (f (3 * k + 4) : ℤ) = a₁ * k + b₁ + c₁ * (epsSeq k : ℤ))
    (h5 : ∀ k, (f (3 * k + 5) : ℤ) = a₂ * k + b₂ + c₂ * (epsSeq k : ℤ))
    (hbase : (allLt 12 fun i ↦ if hi : i < 12 then
      (if i = 0 then (0 : ℤ) else (L[i - 1]'(by omega) : ℤ)) == S.baseVals ⟨i, hi⟩
      else false) = true)
    (hrules : (allLt 12 fun r ↦ if hr : r < 12 then
      QLinear.beq (S.rules ⟨r, hr⟩) (qlinear12Mod3Rule a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ r)
      else false) = true)
    (n : ℕ) : (f n : ℤ) = S.eval n := by
  refine eq_qlinear_of_mod f S (hbase_of_table1 f S L hf0 htab hlen hbase) ?_ n
  intro q ⟨r, hr⟩ hq1
  rw [show S.rules ⟨r, hr⟩ = qlinear12Mod3Rule a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ r from by
    have h := allLt_iff.mp hrules r hr
    simp only [hr, ↓reduceDIte, QLinear.beq_eq_true_iff] at h
    exact h]
  have hqle : ∀ m, regQ m ≤ 1 := fun m ↦ Nat.le_of_lt_succ (regQ_lt_two m)
  have hmod2 : q % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt q (by decide))
  have ha0' : ((4 * a₀).toNat : ℤ) = 4 * a₀ := Int.toNat_of_nonneg (by omega)
  have ha1' : ((4 * a₁).toNat : ℤ) = 4 * a₁ := Int.toNat_of_nonneg (by omega)
  have ha2' : ((4 * a₂).toNat : ℤ) = 4 * a₂ := Int.toNat_of_nonneg (by omega)
  interval_cases r <;>
    simp only [QLinear.eval_def, qlinear12Mod3Rule, ha0', ha1', ha2']
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [show 12 * (k + 1) + 0 = 3 * (4 * k + 3) + 3 by ring, h3, epsSeq_four_mul_add_three]
    have hle := hqle (k + 1); push_cast; rw [Nat.cast_sub hle]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [show 12 * (k + 1) + 1 = 3 * (4 * k + 3) + 4 by ring, h4, epsSeq_four_mul_add_three]
    have hle := hqle (k + 1); push_cast; rw [Nat.cast_sub hle]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [show 12 * (k + 1) + 2 = 3 * (4 * k + 3) + 5 by ring, h5, epsSeq_four_mul_add_three]
    have hle := hqle (k + 1); push_cast; rw [Nat.cast_sub hle]; ring
  · rw [show 12 * q + 3 = 3 * (4 * q) + 3 by ring, h3, epsSeq_four_mul]; push_cast; ring
  · rw [show 12 * q + 4 = 3 * (4 * q) + 4 by ring, h4, epsSeq_four_mul]; push_cast; ring
  · rw [show 12 * q + 5 = 3 * (4 * q) + 5 by ring, h5, epsSeq_four_mul]; push_cast; ring
  · rw [show 12 * q + 6 = 3 * (4 * q + 1) + 3 by ring, h3, epsSeq_four_mul_add_one]
    push_cast; rw [Nat.cast_sub hmod2, show ((q % 2 : ℕ) : ℤ) = (q : ℤ) % 2 from by simp]; ring
  · rw [show 12 * q + 7 = 3 * (4 * q + 1) + 4 by ring, h4, epsSeq_four_mul_add_one]
    push_cast; rw [Nat.cast_sub hmod2, show ((q % 2 : ℕ) : ℤ) = (q : ℤ) % 2 from by simp]; ring
  · rw [show 12 * q + 8 = 3 * (4 * q + 1) + 5 by ring, h5, epsSeq_four_mul_add_one]
    push_cast; rw [Nat.cast_sub hmod2, show ((q % 2 : ℕ) : ℤ) = (q : ℤ) % 2 from by simp]; ring
  · rw [show 12 * q + 9 = 3 * (4 * q + 2) + 3 by ring, h3, epsSeq_four_mul_add_two]
    push_cast; ring
  · rw [show 12 * q + 10 = 3 * (4 * q + 2) + 4 by ring, h4, epsSeq_four_mul_add_two]
    push_cast; ring
  · rw [show 12 * q + 11 = 3 * (4 * q + 2) + 5 by ring, h5, epsSeq_four_mul_add_two]
    push_cast; ring

/-! ### 5. Synchronization Shift Transfer -/

/-- If `n ↦ f (n + 1)` is `k`-synchronized and `f 0 = 0`, then `f` is `k`-synchronized. -/
theorem isSynchronizedSeq_of_succ {k : ℕ} [NeZero k] (hk : 2 ≤ k) {f : ℕ → ℕ}
    (hf0 : f 0 = 0) (hf : Computability.IsSynchronizedSeq k fun n ↦ f (n + 1)) :
    Computability.IsSynchronizedSeq k f := by
  obtain ⟨σ, _, M, hM⟩ := (Computability.isSynchronizedSeq_iff_exists_dfa_all_words hk _).mp hf
  let kSubOne : Fin k := ⟨k - 1, by omega⟩
  let stepFn : (σ × Bool × Bool) → (Fin k × Fin k) → (σ × Bool × Bool) := fun q d ↦
    if !q.2.1 then
      if d.1.1 = 0 then (M.step q.1 (kSubOne, d.2), false, q.2.2 || decide (d.2.1 ≠ 0))
      else (M.step q.1 (⟨d.1.1 - 1, by omega⟩, d.2), true, false)
    else (M.step q.1 d, true, false)
  let M' : DFA (Fin k × Fin k) (σ × Bool × Bool) :=
    { step := stepFn, start := (M.start, false, false)
      accept := {q | if q.2.1 then q.1 ∈ M.accept else !q.2.2} }
  have hinv : ∀ w : List (Fin k × Fin k),
      let x := Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ))
      let y := Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ))
      (M'.eval w).2.1 = decide (x ≠ 0) ∧
      (x = 0 → (M'.eval w).2.2 = decide (y ≠ 0) ∧
        (M'.eval w).1 = M.eval (w.map fun p ↦ (kSubOne, p.2))) ∧
      (x ≠ 0 → ∃ w₁ : List (Fin k × Fin k),
        w₁.length = w.length ∧ M.eval w₁ = (M'.eval w).1 ∧
        Nat.ofDigits k (w₁.map fun p ↦ (p.1 : ℕ)) = x - 1 ∧
        Nat.ofDigits k (w₁.map fun p ↦ (p.2 : ℕ)) = y) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [M']
    | append_singleton w d ih =>
      rcases d with ⟨d₁, d₂⟩
      set x := Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ))
      set y := Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ))
      obtain ⟨h21, hzero, hnz⟩ := ih
      have hx' : Nat.ofDigits k ((w ++ [(d₁, d₂)]).map fun p ↦ (p.1 : ℕ)) =
          x + k ^ w.length * d₁.1 := by simp [x, Nat.ofDigits_append]
      have hy' : Nat.ofDigits k ((w ++ [(d₁, d₂)]).map fun p ↦ (p.2 : ℕ)) =
          y + k ^ w.length * d₂.1 := by simp [y, Nat.ofDigits_append]
      rw [hx', hy']
      have hkpow : 1 ≤ k ^ w.length := Nat.one_le_pow w.length k (by omega)
      rcases eq_or_ne x 0 with hx0 | hx_ne
      · obtain ⟨h22, heval0⟩ := hzero hx0
        have h21' : (M'.eval w).2.1 = false := by simp [h21, hx0]
        rcases eq_or_ne d₁.1 0 with hd1 | hd1_ne
        · have hx'_zero : x + k ^ w.length * d₁.1 = 0 := by simp [hx0, hd1]
          have hstep : M'.eval (w ++ [(d₁, d₂)]) =
              (M.step (M'.eval w).1 (kSubOne, d₂), false,
                (M'.eval w).2.2 || decide (d₂.1 ≠ 0)) := by
            rw [DFA.eval_append_singleton]; change stepFn (M'.eval w) (d₁, d₂) = _
            have hd1_fin : d₁ = 0 := Fin.ext hd1
            simp [stepFn, h21', hd1_fin]
          rw [hstep]
          refine ⟨by simp [hx'_zero], fun _ ↦ ⟨?_, by simp [heval0]⟩, fun h ↦ absurd hx'_zero h⟩
          rw [h22]
          rcases eq_or_ne y 0 with hy0 | hy_ne <;> rcases eq_or_ne d₂.1 0 with hd2 | hd2_ne
          · simp [hy0, hd2]
          · simp [hy0, hd2_ne, show k ^ w.length * d₂.1 ≠ 0 by positivity]
          · simp [hy_ne, hd2]
          · simp [hy_ne, hd2_ne]
        · have hx'_pos : x + k ^ w.length * d₁.1 ≠ 0 := by
            have hd1_pos : 1 ≤ d₁.1 := Nat.pos_of_ne_zero hd1_ne; nlinarith
          let d₁Pred : Fin k := ⟨d₁.1 - 1, by omega⟩
          have hstep : M'.eval (w ++ [(d₁, d₂)]) =
              (M.step (M'.eval w).1 (d₁Pred, d₂), true, false) := by
            rw [DFA.eval_append_singleton]; change stepFn (M'.eval w) (d₁, d₂) = _
            have hd1_fin : d₁ ≠ 0 := mt (congrArg Fin.val) hd1_ne
            simp [stepFn, h21', hd1_fin, d₁Pred]
          rw [hstep]
          refine ⟨(decide_eq_true hx'_pos).symm, fun h ↦ absurd h hx'_pos, fun _ ↦ ?_⟩
          set w₁₀ := w.map fun p ↦ (kSubOne, p.2)
          have hy10 : w₁₀.map (fun p ↦ (p.2 : ℕ)) = w.map (fun p ↦ (p.2 : ℕ)) := by
            simp [w₁₀, Function.comp_def]
          refine ⟨w₁₀ ++ [(d₁Pred, d₂)], by simp [w₁₀],
            by rw [DFA.eval_append_singleton, heval0], ?_,
            by simp [y, Nat.ofDigits_append, hy10]⟩
          have hrep : (w₁₀.map fun p ↦ (p.1 : ℕ)) = List.replicate w.length (k - 1) := by
            simp [w₁₀, kSubOne, Function.comp_def]
          have hof_rep : Nat.ofDigits k (List.replicate w.length (k - 1)) = k ^ w.length - 1 := by
            induction w.length with
            | zero => simp
            | succ m ihm =>
              have hkm : 1 ≤ k * k ^ m :=
                Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
              rw [List.replicate_succ, Nat.ofDigits_cons, ihm, pow_succ']
              zify [Nat.one_le_pow m k (by omega), show 1 ≤ k by omega, hkm]; ring
          simp only [List.map_append, List.map_singleton, Nat.ofDigits_append,
            Nat.ofDigits_singleton, hrep, List.length_replicate, hof_rep, d₁Pred]
          have hd1_pos : 1 ≤ d₁.1 := Nat.pos_of_ne_zero hd1_ne
          zify [hkpow, hd1_pos, show 1 ≤ x + k ^ w.length * d₁.1 by nlinarith]
          rw [hx0]; push_cast; ring
      · have hx'_pos : x + k ^ w.length * d₁.1 ≠ 0 :=
          Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hx_ne) (Nat.le_add_right _ _))
        have h21' : (M'.eval w).2.1 = true := h21.trans (decide_eq_true hx_ne)
        obtain ⟨w₁, hw₁_len, hw₁_eval, hw₁_fst, hw₁_snd⟩ := hnz hx_ne
        have hstep : M'.eval (w ++ [(d₁, d₂)]) =
            (M.step (M'.eval w).1 (d₁, d₂), true, false) := by
          rw [DFA.eval_append_singleton]; change stepFn (M'.eval w) (d₁, d₂) = _
          simp [stepFn, h21']
        rw [hstep]
        refine ⟨(decide_eq_true hx'_pos).symm, fun h ↦ absurd h hx'_pos, fun _ ↦ ?_⟩
        refine ⟨w₁ ++ [(d₁, d₂)], by simp [hw₁_len],
          by rw [DFA.eval_append_singleton, hw₁_eval], ?_,
          by simp [y, hw₁_snd, hw₁_len, Nat.ofDigits_append]⟩
        simp only [List.map_append, List.map_singleton, Nat.ofDigits_append,
          Nat.ofDigits_singleton, List.length_map, hw₁_len, hw₁_fst]
        omega
  refine Computability.IsSynchronizedSeq.of_all_words hk M' fun w ↦ ?_
  set x := Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ))
  set y := Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ))
  obtain ⟨h21, hzero, hnz⟩ := hinv w
  rw [DFA.mem_accepts]
  have hmem : (M'.eval w ∈ M'.accept) =
      (if (M'.eval w).2.1 then (M'.eval w).1 ∈ M.accept else !(M'.eval w).2.2) := rfl
  rw [hmem]
  rcases eq_or_ne x 0 with hx0 | hx_ne
  · obtain ⟨h22, _⟩ := hzero hx0
    have h21' : (M'.eval w).2.1 = false :=
      h21.trans (decide_eq_false (by simpa [x] using hx0))
    have h22' : (M'.eval w).2.2 = decide (y ≠ 0) := h22
    rw [h21', h22', hx0, hf0]
    simp [y]
  · obtain ⟨w₁, _, hw₁_eval, hw₁_fst, hw₁_snd⟩ := hnz hx_ne
    have h21' : (M'.eval w).2.1 = true := h21.trans (decide_eq_true hx_ne)
    simp only [h21', ↓reduceIte, ← hw₁_eval, ← DFA.mem_accepts, hM, hw₁_fst, hw₁_snd]
    have hx_pos : 1 ≤ Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)) := Nat.pos_of_ne_zero hx_ne
    rw [Nat.sub_add_cancel hx_pos]

end Papers.arxiv_2501_00784

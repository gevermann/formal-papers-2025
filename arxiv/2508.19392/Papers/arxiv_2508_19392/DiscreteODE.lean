module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Ordinary Differential Equations and Length-ODE Schemas

Formalizes Sections 2.1 and 3.1 of Melissa Antonelli, Arnaud Durand, and Juha Kontinen,
*Towards New Characterizations of Small Circuit Classes via Discrete Ordinary Differential
Equations* (`arXiv:2508.19392`, `ArXiv_TCS.tex`):

- Binary length `ell` (`not:ell`), iterated length `ellIter`, jump points `alpha` and `alpha2`
  (`notation: alpha functions`), binary successors `binSucc0`/`binSucc1`, smash `smash`,
  bit extraction `bitFun`, log most significant part `msp`, and binary popcount `bcount`.
- Primitive recursion (`def:PR`), bounded recursion on notation (`defn:BRN`), concatenation
  recursion on notation (Section 2.2.2), discrete ODEs, linear ODEs, `λ`-ODEs, sign/cosign,
  `sg`-polynomial expressions and degree (`def:degree`), essential constancy and linearity,
  and linear `λ`-ODEs, together with uniqueness and explicit closed-form solutions.
- Weak arithmetic expressions (Section 3.1) and the seven length-ODE schemas
  `ℓ-ODE₁`, `ℓ-ODE₂`, `wk-ODE₂`, `ℓ-ODE₃`, `ℓ-ODE₄`, `ℓ-ODE₂*`, and `ℓ-ODE₁*`, together with
  unique-solution theorems, explicit closed forms, bounded quantification (`remark:boundedQ`),
  and formalization-note counterexamples for minor proof-formula slips in `ArXiv_TCS.tex`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset

/-! ### Binary length, jump points, and basic arithmetic functions -/

/-- Binary length `ℓ(x) = ⌈log₂(x + 1)⌉`, with `ℓ(0) = 0` and `ℓ(1) = 1`
(`ArXiv_TCS.tex:643-647`). -/
@[expose] def ell (x : ℕ) : ℕ :=
  Nat.size x

/-- Iterated binary length `ℓ_i(x)` (`ArXiv_TCS.tex:646`). -/
def ellIter : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x => ell (ellIter i x)

/-- Greatest integer of binary length `u`: `α(u) = 2^u - 1`
(`ArXiv_TCS.tex:678-680`). -/
@[expose] def alpha (u : ℕ) : ℕ :=
  2 ^ u - 1

/-- Greatest integer `t` with `ℓ₂(t) = u`: `α₂(u) = 2^(2^u - 1) - 1`
(`ArXiv_TCS.tex:678-680`). -/
@[expose] def alpha2 (u : ℕ) : ℕ :=
  2 ^ (2 ^ u - 1) - 1

/-- Binary successor `s₀(x) = 2x` (`ArXiv_TCS.tex:435`). -/
@[expose] def binSucc0 (x : ℕ) : ℕ :=
  2 * x

/-- Binary successor `s₁(x) = 2x + 1` (`ArXiv_TCS.tex:435`). -/
@[expose] def binSucc1 (x : ℕ) : ℕ :=
  2 * x + 1

/-- Smash function `x # y = 2^(ℓ(x) * ℓ(y))` (`ArXiv_TCS.tex:447, 1090`). -/
@[expose] def smash (x y : ℕ) : ℕ :=
  2 ^ (ell x * ell y)

/-- `y`-th bit of `x` in binary: `BIT(x, y) = ⌊x / 2^y⌋ mod 2` (`ArXiv_TCS.tex:1090`). -/
@[expose] def bitFun (x y : ℕ) : ℕ :=
  (x / 2 ^ y) % 2

/-- Log most significant part `msp(x, y) = ⌊y / 2^(ℓ(x))⌋` (`ArXiv_TCS.tex:1851, 1868`). -/
@[expose] def msp (x y : ℕ) : ℕ :=
  y / 2 ^ ell x

/-- Special bit function `bit(x, y) = ⌊x / 2^(ℓ(y))⌋ mod 2` (`ArXiv_TCS.tex:1855, 1935`). -/
@[expose] def specialBit (x y : ℕ) : ℕ :=
  bitFun x (ell y)

/-- Sign function on `ℤ`: `sg(x) = 1` for `x > 0` and `0` otherwise (`ArXiv_TCS.tex:738-742`). -/
@[expose] def sgInt (x : ℤ) : ℤ :=
  if 0 < x then 1 else 0

/-- Cosign function on `ℤ`: `cosg(x) = 1 - sg(x)` (`ArXiv_TCS.tex:741`). -/
@[expose] def cosgInt (x : ℤ) : ℤ :=
  1 - sgInt x

/-- Sign function on `ℕ`: `sg(x) = 1` for `x > 0` and `0` otherwise. -/
@[expose] def sgNat (x : ℕ) : ℕ :=
  if 0 < x then 1 else 0

/-- Cosign function on `ℕ`: `cosg(x) = 1 - sg(x)`. -/
@[expose] def cosgNat (x : ℕ) : ℕ :=
  1 - sgNat x

/-- Basic conditional `if(x, y, z)`: returns `y` if `x = 0` and `z` otherwise
(`ArXiv_TCS.tex:1886-1890`). -/
@[expose] def ifNat (x y z : ℕ) : ℕ :=
  if x = 0 then y else z

/-- General conditional `cond(x, v, y, z)`: returns `y` if `x < v` and `z` otherwise
(`ArXiv_TCS.tex:1905-1908`). -/
@[expose] def condNat (x v y z : ℕ) : ℕ :=
  if x < v then y else z

/-- Binary counting function `bcount(x)`: sum of binary digits of `x`
(`ArXiv_TCS.tex:2204-2205`). -/
@[expose] def bcount (x : ℕ) : ℕ :=
  ∑ u ∈ range (ell x), bitFun x u

@[simp] theorem ell_zero : ell 0 = 0 := Nat.size_zero

@[simp] theorem ell_one : ell 1 = 1 := Nat.size_one

theorem ell_le_iff {m n : ℕ} : ell m ≤ n ↔ m < 2 ^ n := Nat.size_le

theorem lt_ell_iff {m n : ℕ} : m < ell n ↔ 2 ^ m ≤ n := Nat.lt_size

theorem lt_two_pow_ell (x : ℕ) : x < 2 ^ ell x := Nat.lt_size_self x

theorem two_pow_ell_sub_one_le {x : ℕ} (hx : 0 < x) : 2 ^ (ell x - 1) ≤ x := by
  have hpos : 0 < ell x := Nat.size_pos.mpr hx
  exact lt_ell_iff.mp (by omega)

@[gcongr] theorem ell_mono {m n : ℕ} (h : m ≤ n) : ell m ≤ ell n := Nat.size_le_size h

@[simp] theorem ell_two_pow (n : ℕ) : ell (2 ^ n) = n + 1 := Nat.size_pow

@[simp] theorem ell_alpha (u : ℕ) : ell (alpha u) = u := by
  unfold alpha
  have hle : ell (2 ^ u - 1) ≤ u := ell_le_iff.mpr (Nat.sub_lt (Nat.two_pow_pos u) Nat.one_pos)
  cases u with
  | zero => simp
  | succ u =>
    have hge : u < ell (2 ^ (u + 1) - 1) := by
      rw [lt_ell_iff]
      have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    omega

theorem ell_eq_zero_iff {x : ℕ} : ell x = 0 ↔ x = 0 := Nat.size_eq_zero

theorem ell_pos_iff {x : ℕ} : 0 < ell x ↔ 0 < x := Nat.size_pos

theorem ell_succ_eq (x : ℕ) :
    ell (x + 1) = if x = alpha (ell x) then ell x + 1 else ell x := by
  have hlt : x < 2 ^ ell x := lt_two_pow_ell x
  have hle : ell x ≤ ell (x + 1) := ell_mono (Nat.le_succ x)
  split_ifs with h
  · have hsucc : x + 1 = 2 ^ ell x := by
      have hp : 1 ≤ 2 ^ ell x := Nat.one_le_two_pow
      have hx : x = 2 ^ ell x - 1 := h
      omega
    rw [hsucc, ell_two_pow]
  · have hlt' : x + 1 < 2 ^ ell x := by
      have hp : 1 ≤ 2 ^ ell x := Nat.one_le_two_pow
      have : x ≠ 2 ^ ell x - 1 := h
      omega
    have hge : ell (x + 1) ≤ ell x := ell_le_iff.mpr hlt'
    omega

/-- The discrete length derivative `Δℓ(x) = ℓ(x + 1) - ℓ(x)` is `1` iff `x = α(ℓ(x))` and `0`
otherwise (`ArXiv_TCS.tex:673`). -/
theorem ell_diff_eq (x : ℕ) :
    ell (x + 1) - ell x = if x = alpha (ell x) then 1 else 0 := by
  rw [ell_succ_eq]
  split_ifs <;> omega

/-- Integer form of `Δℓ(x)`. -/
theorem ell_diff_int_eq (x : ℕ) :
    (ell (x + 1) : ℤ) - (ell x : ℤ) = if x = alpha (ell x) then 1 else 0 := by
  rw [ell_succ_eq]
  split_ifs <;> omega

theorem ell_two_mul {x : ℕ} (hx : x ≠ 0) : ell (2 * x) = ell x + 1 := by
  have h1 : ell (2 * x) ≤ ell x + 1 := by
    rw [ell_le_iff, pow_succ']
    have := lt_two_pow_ell x
    omega
  have h2 : ell x < ell (2 * x) := by
    rw [lt_ell_iff]
    have := two_pow_ell_sub_one_le (Nat.pos_of_ne_zero hx)
    have hp : 0 < ell x := ell_pos_iff.mpr (Nat.pos_of_ne_zero hx)
    have : 2 ^ ell x = 2 * 2 ^ (ell x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp]
      rw [pow_succ']
    omega
  omega

theorem ell_two_mul_add_one (x : ℕ) : ell (2 * x + 1) = ell x + 1 := by
  cases x with
  | zero => simp
  | succ x =>
    have h1 : ell (2 * (x + 1) + 1) ≤ ell (x + 1) + 1 := by
      rw [ell_le_iff, pow_succ']
      have := lt_two_pow_ell (x + 1)
      omega
    have h2 : ell (x + 1) < ell (2 * (x + 1) + 1) := by
      rw [lt_ell_iff]
      have hpow : 2 ^ (ell (x + 1) - 1) ≤ x + 1 := two_pow_ell_sub_one_le (by omega)
      have hp : 0 < ell (x + 1) := ell_pos_iff.mpr (by omega)
      have h2pow : 2 ^ ell (x + 1) = 2 * 2 ^ (ell (x + 1) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp]
        rw [pow_succ']
      omega
    omega

theorem ell_alpha2 (u : ℕ) : ellIter 2 (alpha2 u) = u := by
  simp only [ellIter, alpha2]
  change ell (ell (alpha (alpha u))) = u
  rw [ell_alpha, ell_alpha]

theorem ellIter2_succ_eq (x : ℕ) :
    ellIter 2 (x + 1) = if x = alpha2 (ellIter 2 x) then ellIter 2 x + 1 else ellIter 2 x := by
  change ell (ell (x + 1)) = if x = alpha2 (ell (ell x)) then ell (ell x) + 1 else ell (ell x)
  set m := ell x with hm
  set k := ell m with hk
  have hstep : ell (x + 1) = if x = alpha m then m + 1 else m := by
    rw [hm]; exact ell_succ_eq x
  rw [hstep]
  by_cases h1 : x = alpha m
  · rw [ite_eq_left h1]
    have hstep2 : ell (m + 1) = if m = alpha k then k + 1 else k := by
      rw [hk]; exact ell_succ_eq m
    rw [hstep2]
    by_cases h2 : m = alpha k
    · have hx : x = alpha2 k := by
        rw [h1, h2]; rfl
      rw [ite_eq_left h2, ite_eq_left hx]
    · have hnx : x ≠ alpha2 k := by
        intro hx
        apply h2
        have hlen : ell x = ell (alpha2 k) := congrArg ell hx
        rw [← hm] at hlen
        have hal : ell (alpha2 k) = alpha k := by
          change ell (alpha (alpha k)) = alpha k
          exact ell_alpha (alpha k)
        exact hlen.trans hal
      rw [ite_eq_right h2, ite_eq_right hnx]
  · have hnx : x ≠ alpha2 k := by
      intro hx
      apply h1
      have hlen : ell (alpha2 k) = alpha k := by
        change ell (alpha (alpha k)) = alpha k
        exact ell_alpha (alpha k)
      have hm_eq : m = alpha k := by rw [hm, hx, hlen]
      rw [hx, hm_eq]
      rfl
    rw [ite_eq_right h1, ite_eq_right hnx]

theorem bitFun_eq_testBit (x y : ℕ) : bitFun x y = (x.testBit y).toNat := by
  rw [bitFun, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (x / 2 ^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ((x / 2 ^ y) % 2) <;> rfl

theorem bitFun_le_one (x y : ℕ) : bitFun x y ≤ 1 := by
  have := Nat.mod_lt (x / 2 ^ y) (by decide : 0 < 2)
  rw [bitFun]
  omega

theorem bitFun_eq_zero_of_ell_le {x y : ℕ} (h : ell x ≤ y) : bitFun x y = 0 := by
  rw [bitFun, Nat.div_eq_of_lt (lt_of_lt_of_le (lt_two_pow_ell x)
    (Nat.pow_le_pow_right (by decide) h))]

theorem sum_bitFun_mul_two_pow (x : ℕ) :
    ∑ u ∈ range (ell x), bitFun x u * 2 ^ u = x := by
  suffices ∀ n x, x < 2 ^ n → ∑ u ∈ range n, bitFun x u * 2 ^ u = x from
    this (ell x) x (lt_two_pow_ell x)
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero] at hx
    simp [show x = 0 by omega]
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    have hdiv : x / 2 < 2 ^ n := by
      rw [pow_succ'] at hx
      omega
    have hterm : ∀ k, bitFun x (k + 1) * 2 ^ (k + 1) = (bitFun (x / 2) k * 2 ^ k) * 2 := by
      intro k
      simp only [bitFun, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ih (x / 2) hdiv]
    simp only [bitFun, pow_zero, Nat.div_one, mul_one]
    omega

theorem sgInt_pos {x : ℤ} (hx : 0 < x) : sgInt x = 1 := ite_eq_left hx

theorem sgInt_nonpos {x : ℤ} (hx : x ≤ 0) : sgInt x = 0 := ite_eq_right (not_lt.mpr hx)

@[simp] theorem sgNat_zero : sgNat 0 = 0 := rfl

theorem sgNat_pos {x : ℕ} (hx : 0 < x) : sgNat x = 1 := ite_eq_left hx

theorem sgNat_le_one (x : ℕ) : sgNat x ≤ 1 := by
  unfold sgNat; split_ifs <;> omega

@[simp] theorem cosgNat_zero : cosgNat 0 = 1 := rfl

theorem cosgNat_pos {x : ℕ} (hx : 0 < x) : cosgNat x = 0 := by
  simp [cosgNat, sgNat_pos hx]

theorem cosgNat_le_one (x : ℕ) : cosgNat x ≤ 1 := by
  unfold cosgNat; omega

/-! ### Section 2.1: Classical recursion and discrete ODE schemas -/

/-- Primitive recursion schema (`ArXiv_TCS.tex:410-416`). -/
@[expose] def IsPrimitiveRec {p : ℕ} (g : (Fin p → ℕ) → ℕ)
    (h : ℕ → (Fin p → ℕ) → ℕ → ℕ) (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ y, f 0 y = g y) ∧ ∀ x y, f (x + 1) y = h x y (f x y)

/-- Bounded recursion on notation schema (`ArXiv_TCS.tex:428-436`). -/
@[expose] def IsBoundedRecNotation {p : ℕ} (g : (Fin p → ℕ) → ℕ)
    (h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ → ℕ) (k : ℕ → (Fin p → ℕ) → ℕ)
    (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ y, f 0 y = g y) ∧
  (∀ x y, x ≠ 0 → f (binSucc0 x) y = h₀ x y (f x y)) ∧
  (∀ x y, f (binSucc1 x) y = h₁ x y (f x y)) ∧
  (∀ x y, f x y ≤ k x y)

/-- Concatenation recursion on notation schema (`ArXiv_TCS.tex:1047-1057`). -/
@[expose] def IsCRN {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ)
    (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ x y, h₀ x y ≤ 1) ∧
  (∀ x y, h₁ x y ≤ 1) ∧
  (∀ y, f 0 y = g y) ∧
  (∀ x y, x ≠ 0 → f (binSucc0 x) y = 2 * f x y + h₀ x y) ∧
  (∀ x y, f (binSucc1 x) y = 2 * f x y + h₁ x y)

/-- Constructive operator for concatenation recursion on notation. -/
def crnOp {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ) :
    ℕ → (Fin p → ℕ) → ℕ :=
  fun x y => Nat.binaryRec (g y)
    (fun b n acc =>
      if b then 2 * acc + h₁ n y
      else if n = 0 then g y else 2 * acc + h₀ n y) x

theorem crnOp_zero {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ)
    (y : Fin p → ℕ) : crnOp g h₀ h₁ 0 y = g y := by
  simp [crnOp]

theorem crnOp_binSucc0 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ)
    {x : ℕ} (hx : x ≠ 0) (y : Fin p → ℕ) :
    crnOp g h₀ h₁ (binSucc0 x) y = 2 * crnOp g h₀ h₁ x y + h₀ x y := by
  unfold crnOp binSucc0
  have hbit : Nat.bit false x = 2 * x := by simp [Nat.bit]
  rw [← hbit, Nat.binaryRec_eq _ _ (Or.inr fun h => absurd h hx)]
  simp [hx]

theorem crnOp_binSucc1 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    crnOp g h₀ h₁ (binSucc1 x) y = 2 * crnOp g h₀ h₁ x y + h₁ x y := by
  unfold crnOp binSucc1
  have hbit : Nat.bit true x = 2 * x + 1 := by simp [Nat.bit]
  rw [← hbit, Nat.binaryRec_eq _ _ (Or.inl rfl)]
  simp

theorem isCRN_crnOp {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ}
    (hh₀ : ∀ x y, h₀ x y ≤ 1) (hh₁ : ∀ x y, h₁ x y ≤ 1) :
    IsCRN g h₀ h₁ (crnOp g h₀ h₁) :=
  ⟨hh₀, hh₁, crnOp_zero g h₀ h₁, fun _ y hx => crnOp_binSucc0 g h₀ h₁ hx y,
    crnOp_binSucc1 g h₀ h₁⟩

theorem IsCRN.eq_crnOp {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hf : IsCRN g h₀ h₁ f) :
    ∀ x y, f x y = crnOp g h₀ h₁ x y := by
  intro x y
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · rw [hf.2.2.1, crnOp_zero]
    · rcases Nat.even_or_odd x with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm0 : m ≠ 0 := by omega
        have hlt : m < x := by omega
        have hx : x = binSucc0 m := by simp [binSucc0]; omega
        rw [hx, hf.2.2.2.1 m y hm0, crnOp_binSucc0 g h₀ h₁ hm0 y, ih m hlt]
      · have hlt : m < x := by omega
        have hx : x = binSucc1 m := by simp [binSucc1]; omega
        rw [hx, hf.2.2.2.2 m y, crnOp_binSucc1 g h₀ h₁ m y, ih m hlt]

/-- Right discrete derivative `Δf(x) = f(x + 1) - f(x)` (`ArXiv_TCS.tex:498, 538`). -/
def discreteDiff {α : Type*} [Sub α] (f : ℕ → α) (x : ℕ) : α :=
  f (x + 1) - f x

/-- Fundamental theorem of finite calculus (`ArXiv_TCS.tex:522-525`):
`∑_{x = a}^{b - 1} ΔF(x) = F(b) - F(a)` for `a ≤ b`. -/
theorem sum_discreteDiff {G : Type*} [AddCommGroup G] (F : ℕ → G) {a b : ℕ} (hab : a ≤ b) :
    ∑ x ∈ Ico a b, discreteDiff F x = F b - F a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a k),
      ih (Nat.le_add_right a k), discreteDiff]
    abel

/-- Discrete ODE initial value problem over `ℤ^d` (`ArXiv_TCS.tex:555-565`). -/
def IsDiscreteODESol {p d : ℕ} (g : (Fin p → ℕ) → Fin d → ℤ)
    (h : ℕ → (Fin p → ℕ) → (Fin d → ℤ) → Fin d → ℤ)
    (f : ℕ → (Fin p → ℕ) → Fin d → ℤ) : Prop :=
  (∀ y, f 0 y = g y) ∧ ∀ x y, discreteDiff (fun t => f t y) x = h x y (f x y)

/-- Existence and uniqueness of the solution to any discrete ODE IVP (`ArXiv_TCS.tex:546, 560`). -/
theorem existsUnique_discreteODESol {p d : ℕ} (g : (Fin p → ℕ) → Fin d → ℤ)
    (h : ℕ → (Fin p → ℕ) → (Fin d → ℤ) → Fin d → ℤ) :
    ∃! f, IsDiscreteODESol g h f := by
  let sol : ℕ → (Fin p → ℕ) → Fin d → ℤ := fun x y =>
    Nat.rec (g y) (fun t acc => acc + h t y acc) x
  refine ⟨sol, ⟨fun _ => rfl, fun x y => ?_⟩, ?_⟩
  · ext i
    simp [sol, discreteDiff]
  · intro f hf
    funext x y
    induction x with
    | zero => exact hf.1 y
    | succ x ih =>
      have hstep := hf.2 x y
      rw [ih] at hstep
      ext i
      have hi := congrFun hstep i
      simp only [discreteDiff, Pi.sub_apply] at hi
      have hval : f (x + 1) y i = sol x y i + h x y (sol x y) i := by
        have := congrFun ih i
        linarith
      exact hval

/-- Scalar linear discrete ODE IVP (`ArXiv_TCS.tex:584-590`, `k = 1` scalar form). -/
def IsScalarLinearODESol {p : ℕ} (G : (Fin p → ℕ) → ℤ)
    (A B : ℕ → (Fin p → ℕ) → ℤ) (f : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  (∀ y, f 0 y = G y) ∧ ∀ x y, discreteDiff (fun t => f t y) x = A x y * f x y + B x y

/-- Explicit sum-product closed-form solution of a scalar linear discrete ODE
(`ArXiv_TCS.tex:592-600`, citing Bournez–Durand 2023 Lemma 3.15). -/
theorem scalarLinearODESol_closed_form {p : ℕ} {G : (Fin p → ℕ) → ℤ}
    {A B : ℕ → (Fin p → ℕ) → ℤ} {f : ℕ → (Fin p → ℕ) → ℤ}
    (hf : IsScalarLinearODESol G A B f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = (∏ t ∈ range x, (1 + A t y)) * G y +
      ∑ u ∈ range x, (∏ t ∈ Ico (u + 1) x, (1 + A t y)) * B u y := by
  induction x with
  | zero => simp [hf.1 y]
  | succ x ih =>
    have hstep : f (x + 1) y = (1 + A x y) * f x y + B x y := by
      have := hf.2 x y
      simp only [discreteDiff] at this
      linarith
    rw [hstep, ih, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, one_mul, mul_add, Finset.mul_sum]
    have hsum : ∑ u ∈ range x, (1 + A x y) * ((∏ t ∈ Ico (u + 1) x, (1 + A t y)) * B u y) =
        ∑ u ∈ range x, (∏ t ∈ Ico (u + 1) (x + 1), (1 + A t y)) * B u y := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hle : u + 1 ≤ x := Nat.succ_le_of_lt (Finset.mem_range.mp hu)
      rw [Finset.prod_Ico_succ_top hle]
      ring
    rw [hsum]
    ring

/-- `λ`-ODE initial value problem (`ArXiv_TCS.tex:651-661`). -/
def IsLambdaODESol {p : ℕ} (lam : ℕ → (Fin p → ℕ) → ℤ)
    (g : (Fin p → ℕ) → ℤ) (h : ℕ → (Fin p → ℕ) → ℤ → ℤ)
    (f : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y = f x y + (lam (x + 1) y - lam x y) * h x y (f x y)

/-- Length-ODE IVP (`λ(x, y) = ℓ(x)`, `ArXiv_TCS.tex:660`). -/
def IsLenODESol {p : ℕ} (g : (Fin p → ℕ) → ℤ) (h : ℕ → (Fin p → ℕ) → ℤ → ℤ)
    (f : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  IsLambdaODESol (fun x _ => (ell x : ℤ)) g h f

/-- Iterated-length `ℓ₂`-ODE IVP (`λ(x, y) = ℓ₂(x)`, `ArXiv_TCS.tex:670, 713-717`). -/
def IsLen2ODESol {p : ℕ} (g : (Fin p → ℕ) → ℤ) (h : ℕ → (Fin p → ℕ) → ℤ → ℤ)
    (f : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  IsLambdaODESol (fun x _ => (ellIter 2 x : ℤ)) g h f

/-- Explicit jump-sum representation of any `ℓ`-ODE solution (`ArXiv_TCS.tex:708-711`). -/
theorem lenODESol_eq_sum {p : ℕ} {g : (Fin p → ℕ) → ℤ} {h : ℕ → (Fin p → ℕ) → ℤ → ℤ}
    {f : ℕ → (Fin p → ℕ) → ℤ} (hf : IsLenODESol g h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = g y + ∑ u ∈ range (ell x), h (alpha u) y (f (alpha u) y) := by
  induction x with
  | zero => simp [hf.1 y]
  | succ x ih =>
    have hrec := hf.2 x y
    dsimp only at hrec
    rw [hrec, ell_diff_int_eq, ell_succ_eq]
    split_ifs with hjump
    · rw [one_mul, Finset.sum_range_succ, ← hjump]
      linarith
    · rw [zero_mul, add_zero, ih]

/-- Explicit jump-sum representation of any `ℓ₂`-ODE solution (`ArXiv_TCS.tex:713-717`). -/
theorem len2ODESol_eq_sum {p : ℕ} {g : (Fin p → ℕ) → ℤ} {h : ℕ → (Fin p → ℕ) → ℤ → ℤ}
    {f : ℕ → (Fin p → ℕ) → ℤ} (hf : IsLen2ODESol g h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = g y + ∑ u ∈ range (ellIter 2 x), h (alpha2 u) y (f (alpha2 u) y) := by
  induction x with
  | zero => simp [hf.1 y, ellIter]
  | succ x ih =>
    have hrec := hf.2 x y
    dsimp only at hrec
    rw [hrec, ellIter2_succ_eq]
    split_ifs with hjump
    · have hsub : ((ellIter 2 x + 1 : ℕ) : ℤ) - (ellIter 2 x : ℤ) = 1 := by omega
      rw [hsub, one_mul, Finset.sum_range_succ, ← hjump]
      linarith
    · rw [sub_self, zero_mul, add_zero, ih]

/-! ### `sg`-polynomial expressions, degree, and essential linearity (Section 2.1.2) -/

/-- `sg`-polynomial expressions over variables `ι` and integer constants
(`ArXiv_TCS.tex:747-780`). -/
inductive SgPolyExpr (ι : Type*) where
  | const (c : ℤ) : SgPolyExpr ι
  | var (i : ι) : SgPolyExpr ι
  | add (e₁ e₂ : SgPolyExpr ι) : SgPolyExpr ι
  | sub (e₁ e₂ : SgPolyExpr ι) : SgPolyExpr ι
  | mul (e₁ e₂ : SgPolyExpr ι) : SgPolyExpr ι
  | sg (e : SgPolyExpr ι) : SgPolyExpr ι

/-- Evaluation of a `sg`-polynomial expression under an integer assignment. -/
@[expose] def SgPolyExpr.eval {ι : Type*} (v : ι → ℤ) : SgPolyExpr ι → ℤ
  | .const c => c
  | .var i => v i
  | .add e₁ e₂ => e₁.eval v + e₂.eval v
  | .sub e₁ e₂ => e₁.eval v - e₂.eval v
  | .mul e₁ e₂ => e₁.eval v * e₂.eval v
  | .sg e => sgInt (e.eval v)

/-- Degree `deg(S, P)` of a set of variables `S` in a `sg`-polynomial expression `P`
(`ArXiv_TCS.tex:765-780`). -/
@[expose] noncomputable def SgPolyExpr.deg {ι : Type*} (S : Set ι) : SgPolyExpr ι → ℕ
  | .const _ => 0
  | .var i => by classical exact if i ∈ S then 1 else 0
  | .add e₁ e₂ => max (e₁.deg S) (e₂.deg S)
  | .sub e₁ e₂ => max (e₁.deg S) (e₂.deg S)
  | .mul e₁ e₂ => e₁.deg S + e₂.deg S
  | .sg _ => 0

/-- Essentially constant expression in a set of variables `S`: `deg(S, P) = 0`
(`ArXiv_TCS.tex:792-794`). -/
@[expose] def SgPolyExpr.IsEssConst {ι : Type*} (S : Set ι) (P : SgPolyExpr ι) : Prop :=
  P.deg S = 0

/-- Essentially linear expression in a set of variables `S`: `deg(S, P) = 1`
(`ArXiv_TCS.tex:800-802`). -/
@[expose] def SgPolyExpr.IsEssLinear {ι : Type*} (S : Set ι) (P : SgPolyExpr ι) : Prop :=
  P.deg S = 1

/-- Example 2.11 (`ArXiv_TCS.tex:785-788`):
for `P' = 3 * x₁ * sg(x₃) + 2 * x₂ * x₁`, `deg(x₁, P') = deg(x₂, P') = 1`, `deg(x₃, P') = 0`,
and `deg({x₁, x₂, x₃}, P') = 2`. -/
theorem example_sgPolyExpr_deg :
    let P' : SgPolyExpr (Fin 3) :=
      .add (.mul (.mul (.const 3) (.var 0)) (.sg (.var 2)))
        (.mul (.mul (.const 2) (.var 1)) (.var 0))
    P'.deg {0} = 1 ∧ P'.deg {1} = 1 ∧ P'.deg {2} = 0 ∧ P'.deg Set.univ = 2 := by
  dsimp only
  simp [SgPolyExpr.deg]

/-- Linear `λ`-ODE schema (`ArXiv_TCS.tex:830-841`): `u` is a `sg`-polynomial expression
essentially linear in the `f`-variable (`Sum.inl ()`). -/
def IsLinearLambdaODE {p : ℕ} (lam : ℕ → (Fin p → ℕ) → ℤ)
    (g : (Fin p → ℕ) → ℤ) (h : ℕ → (Fin p → ℕ) → ℤ)
    (u : SgPolyExpr (Unit ⊕ Unit ⊕ Unit ⊕ Fin p))
    (f : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  u.IsEssLinear {Sum.inl ()} ∧
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y = f x y + (lam (x + 1) y - lam x y) *
    u.eval (Sum.elim (fun _ => f x y)
      (Sum.elim (fun _ => (x : ℤ))
        (Sum.elim (fun _ => h x y) (fun i => (y i : ℤ)))))

/-- Example 2.16 (`ArXiv_TCS.tex:858-871`):
`x ↦ 2^(ℓ(x))` and `(x, y) ↦ 2^(ℓ(x)) * y` solve `∂f/∂ℓ = f` with initial values `1` and `y`. -/
theorem example_two_pow_ell_sol :
    IsLenODESol (p := 0) (fun _ => 1) (fun _ _ z => z) (fun x _ => (2 ^ ell x : ℤ)) ∧
    IsLenODESol (p := 1) (fun y => (y 0 : ℤ)) (fun _ _ z => z)
      (fun x y => (2 ^ ell x : ℤ) * (y 0 : ℤ)) := by
  constructor
  · refine ⟨fun _ => by simp, fun x _ => ?_⟩
    dsimp only
    rw [ell_diff_int_eq, ell_succ_eq]
    split_ifs <;> ring
  · refine ⟨fun _ => by simp, fun x y => ?_⟩
    dsimp only
    rw [ell_diff_int_eq, ell_succ_eq]
    split_ifs <;> ring

/-! ### Section 3.1: Weak arithmetic expressions and the seven length-ODE schemas -/

/-- Weak arithmetic expressions over `{+, -, ÷ 2}` (`ArXiv_TCS.tex:1309-1313`). -/
inductive WeakArithExpr (ι : Type*) where
  | const (c : ℕ) : WeakArithExpr ι
  | var (i : ι) : WeakArithExpr ι
  | add (e₁ e₂ : WeakArithExpr ι) : WeakArithExpr ι
  | sub (e₁ e₂ : WeakArithExpr ι) : WeakArithExpr ι
  | div2 (e : WeakArithExpr ι) : WeakArithExpr ι

/-- Evaluation of a weak arithmetic expression on `ℕ`. -/
@[expose] def WeakArithExpr.eval {ι : Type*} (v : ι → ℕ) : WeakArithExpr ι → ℕ
  | .const c => c
  | .var i => v i
  | .add e₁ e₂ => e₁.eval v + e₂.eval v
  | .sub e₁ e₂ => e₁.eval v - e₂.eval v
  | .div2 e => e.eval v / 2

/-- `sg`-weak arithmetic expressions over `{+, -, ÷ 2, sg}` (`ArXiv_TCS.tex:1312`). -/
inductive SgWeakArithExpr (ι : Type*) where
  | const (c : ℕ) : SgWeakArithExpr ι
  | var (i : ι) : SgWeakArithExpr ι
  | add (e₁ e₂ : SgWeakArithExpr ι) : SgWeakArithExpr ι
  | sub (e₁ e₂ : SgWeakArithExpr ι) : SgWeakArithExpr ι
  | div2 (e : SgWeakArithExpr ι) : SgWeakArithExpr ι
  | sg (e : WeakArithExpr ι) : SgWeakArithExpr ι

/-- Evaluation of a `sg`-weak arithmetic expression on `ℕ`. -/
@[expose] def SgWeakArithExpr.eval {ι : Type*} (v : ι → ℕ) : SgWeakArithExpr ι → ℕ
  | .const c => c
  | .var i => v i
  | .add e₁ e₂ => e₁.eval v + e₂.eval v
  | .sub e₁ e₂ => e₁.eval v - e₂.eval v
  | .div2 e => e.eval v / 2
  | .sg e => sgNat (e.eval v)

/-- Schema `ℓ-ODE₁` (`ArXiv_TCS.tex:1343-1350`):
`f(0, y) = g(y)`, `∂f/∂ℓ = f(x, y) + h(x, y)` with `h(x, y) ∈ {0, 1}`. -/
@[expose] def IsLenODE1 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ x y, h x y ≤ 1) ∧
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y = f x y + (ell (x + 1) - ell x) * (f x y + h x y)

/-- Constructive solution operator for `ℓ-ODE₁`. -/
@[expose] def lenODE1 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) : ℕ :=
  2 ^ ell x * g y + ∑ u ∈ range (ell x), 2 ^ (ell x - u - 1) * h (alpha u) y

theorem isLenODE1_lenODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : ℕ → (Fin p → ℕ) → ℕ}
    (hh : ∀ x y, h x y ≤ 1) : IsLenODE1 g h (lenODE1 g h) := by
  refine ⟨hh, fun y => by simp [lenODE1], fun x y => ?_⟩
  rw [ell_diff_eq, lenODE1, lenODE1, ell_succ_eq]
  split_ifs with hjump
  · rw [one_mul, pow_succ', Finset.sum_range_succ,
      show ell x + 1 - ell x - 1 = 0 by omega, pow_zero, one_mul, ← hjump]
    have hsum : ∑ u ∈ range (ell x), 2 ^ (ell x + 1 - u - 1) * h (alpha u) y =
        2 * ∑ u ∈ range (ell x), 2 ^ (ell x - u - 1) * h (alpha u) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hlt : u < ell x := Finset.mem_range.mp hu
      have hexp : ell x + 1 - u - 1 = (ell x - u - 1) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsum]
    ring
  · simp

/-- Uniqueness and closed-form solution for `ℓ-ODE₁` (`ArXiv_TCS.tex:1383-1385`). -/
theorem IsLenODE1.eq_lenODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : ℕ → (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hf : IsLenODE1 g h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = lenODE1 g h x y := by
  have hsol := isLenODE1_lenODE1 (g := g) hf.1
  induction x with
  | zero => rw [hf.2.1, hsol.2.1]
  | succ x ih => rw [hf.2.2, hsol.2.2, ih]

/-- Remark 3.10 (`ArXiv_TCS.tex:1413-1444`):
bounded existential and universal quantification over `z ≤ ℓ(x)` via `ℓ-ODE₁`. -/
theorem bounded_exists_via_lenODE1 {p : ℕ} (R : ℕ → (Fin p → ℕ) → Prop)
    [∀ z y, Decidable (R z y)] (x : ℕ) (y : Fin p → ℕ) :
    sgNat (lenODE1 (fun y => if R 0 y then 1 else 0)
      (fun t y => if R (ell (t + 1)) y then 1 else 0) x y) = 1 ↔
      ∃ z ≤ ell x, R z y := by
  rw [lenODE1]
  set S := 2 ^ ell x * (if R 0 y then 1 else 0) +
    ∑ u ∈ range (ell x), 2 ^ (ell x - u - 1) * (if R (ell (alpha u + 1)) y then 1 else 0)
  have hiff : sgNat S = 1 ↔ 0 < S := by
    unfold sgNat; split_ifs with h <;> simp [h]
  rw [hiff]
  constructor
  · intro hpos
    by_cases h0 : R 0 y
    · exact ⟨0, Nat.zero_le _, h0⟩
    · have hsum_pos : 0 < ∑ u ∈ range (ell x),
          2 ^ (ell x - u - 1) * (if R (ell (alpha u + 1)) y then 1 else 0) := by
        dsimp only [S] at hpos
        rw [ite_eq_right h0, mul_zero, zero_add] at hpos
        exact hpos
      obtain ⟨u, hu, hupos⟩ := Finset.sum_pos_iff.mp hsum_pos
      have hult : u < ell x := Finset.mem_range.mp hu
      have hα : ell (alpha u + 1) = u + 1 := by
        have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
        have : alpha u + 1 = 2 ^ u := by simp [alpha]; omega
        rw [this, ell_two_pow]
      rw [hα] at hupos
      by_cases hr : R (u + 1) y
      · exact ⟨u + 1, by omega, hr⟩
      · simp [hr] at hupos
  · rintro ⟨z, hz, hrz⟩
    cases z with
    | zero =>
      dsimp only [S]
      rw [ite_eq_left hrz, mul_one]
      have := Nat.two_pow_pos (ell x)
      omega
    | succ u =>
      have hu : u ∈ range (ell x) := Finset.mem_range.mpr (by omega)
      have hα : ell (alpha u + 1) = u + 1 := by
        have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
        have : alpha u + 1 = 2 ^ u := by simp [alpha]; omega
        rw [this, ell_two_pow]
      have hterm : 0 < 2 ^ (ell x - u - 1) * (if R (ell (alpha u + 1)) y then 1 else 0) := by
        rw [hα, ite_eq_left hrz, mul_one]
        exact Nat.two_pow_pos _
      have hle := Finset.single_le_sum (f := fun u =>
        2 ^ (ell x - u - 1) * (if R (ell (alpha u + 1)) y then 1 else 0))
        (fun _ _ => Nat.zero_le _) hu
      dsimp only [S]
      omega

theorem bounded_forall_via_lenODE1 {p : ℕ} (R : ℕ → (Fin p → ℕ) → Prop)
    [∀ z y, Decidable (R z y)] (x : ℕ) (y : Fin p → ℕ) :
    cosgNat (lenODE1 (fun y => cosgNat (if R 0 y then 1 else 0))
      (fun t y => cosgNat (if R (ell (t + 1)) y then 1 else 0)) x y) = 1 ↔
      ∀ z ≤ ell x, R z y := by
  have hcosg : ∀ P : Prop, [Decidable P] →
      cosgNat (if P then 1 else 0) = if ¬P then 1 else 0 := by
    intro P _
    by_cases hP : P <;> simp [hP, cosgNat, sgNat]
  have h1 := bounded_exists_via_lenODE1 (fun z y => ¬R z y) x y
  simp_rw [← hcosg] at h1
  set v := lenODE1 (fun y => cosgNat (if R 0 y then 1 else 0))
    (fun t y => cosgNat (if R (ell (t + 1)) y then 1 else 0)) x y
  have hle : sgNat v ≤ 1 := sgNat_le_one v
  have hcosg_eq : cosgNat v = 1 ↔ sgNat v = 0 := by
    unfold cosgNat; omega
  rw [hcosg_eq]
  constructor
  · intro h z hz
    by_contra hnr
    have hsg1 : sgNat v = 1 := h1.mpr ⟨z, hz, hnr⟩
    omega
  · intro hall
    have hnot : ¬∃ z ≤ ell x, ¬R z y := by
      rintro ⟨z, hz, hnr⟩
      exact hnr (hall z hz)
    have hsg_ne : sgNat v ≠ 1 := fun h => hnot (h1.mp h)
    omega

/-- Schema `ℓ-ODE₂*` (`ArXiv_TCS.tex:2193-2201`):
`f(0, y) = g(y)`, `∂f/∂ℓ = (2^(ℓ(k(y))) - 1) * f(x, y) + h(x, y)` with `h(x, y) ∈ {0, 1}`. -/
@[expose] def IsLenODE2Star {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ x y, h x y ≤ 1) ∧
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y =
    f x y + (ell (x + 1) - ell x) * ((2 ^ ell (k y) - 1) * f x y + h x y)

/-- Schema `ℓ-ODE₂` (`ArXiv_TCS.tex:1457-1465`): `ℓ-ODE₂*` plus the condition that
`h(x, y) = 1 → k(y) ≠ 0`. -/
@[expose] def IsLenODE2 {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  IsLenODE2Star g k h f ∧ ∀ x y, h x y = 1 → k y ≠ 0

/-- Constructive solution operator for `ℓ-ODE₂` and `ℓ-ODE₂*`. -/
@[expose] def lenODE2 {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) : ℕ :=
  2 ^ (ell (k y) * ell x) * g y +
    ∑ u ∈ range (ell x), 2 ^ (ell (k y) * (ell x - u - 1)) * h (alpha u) y

theorem isLenODE2Star_lenODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : ℕ → (Fin p → ℕ) → ℕ}
    (hh : ∀ x y, h x y ≤ 1) : IsLenODE2Star g k h (lenODE2 g k h) := by
  refine ⟨hh, fun y => by simp [lenODE2], fun x y => ?_⟩
  rw [ell_diff_eq, lenODE2, lenODE2, ell_succ_eq]
  split_ifs with hjump
  · have hp : 1 ≤ 2 ^ ell (k y) := Nat.one_le_two_pow
    have hstep : ∀ z : ℕ, z + 1 * ((2 ^ ell (k y) - 1) * z + h x y) =
        2 ^ ell (k y) * z + h x y := by
      intro z
      rw [one_mul, Nat.sub_mul, one_mul]
      have : z ≤ 2 ^ ell (k y) * z := Nat.le_mul_of_pos_left z hp
      omega
    rw [hstep, Finset.sum_range_succ, show ell x + 1 - ell x - 1 = 0 by omega,
      mul_zero, pow_zero, one_mul, ← hjump]
    have hpow : 2 ^ (ell (k y) * (ell x + 1)) * g y =
        2 ^ ell (k y) * (2 ^ (ell (k y) * ell x) * g y) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      ring
    have hsum : 2 ^ ell (k y) *
        ∑ u ∈ range (ell x), 2 ^ (ell (k y) * (ell x - u - 1)) * h (alpha u) y =
        ∑ u ∈ range (ell x), 2 ^ (ell (k y) * (ell x + 1 - u - 1)) * h (alpha u) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hlt : u < ell x := Finset.mem_range.mp hu
      have hexp : ell (k y) * (ell x + 1 - u - 1) =
          ell (k y) + ell (k y) * (ell x - u - 1) := by
        have : ell x + 1 - u - 1 = (ell x - u - 1) + 1 := by omega
        rw [this]
        ring
      rw [hexp, pow_add, mul_assoc]
    rw [hpow, ← hsum]
    ring
  · simp

theorem IsLenODE2Star.eq_lenODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : ℕ → (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hf : IsLenODE2Star g k h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = lenODE2 g k h x y := by
  have hsol := isLenODE2Star_lenODE2 (g := g) (k := k) hf.1
  induction x with
  | zero => rw [hf.2.1, hsol.2.1]
  | succ x ih => rw [hf.2.2, hsol.2.2, ih]

theorem IsLenODE2.eq_lenODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : ℕ → (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hf : IsLenODE2 g k h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = lenODE2 g k h x y :=
  hf.1.eq_lenODE2 x y

theorem lenODE2_eq_of_k_zero {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) {y : Fin p → ℕ} (hk : k y = 0) :
    lenODE2 g k h x y = g y + ∑ u ∈ range (ell x), h (alpha u) y := by
  simp [lenODE2, hk]

theorem lenODE2_eq_g_of_k_zero_of_isLenODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h : ℕ → (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hf : IsLenODE2 g k h f) (x : ℕ) {y : Fin p → ℕ} (hk : k y = 0) :
    f x y = g y := by
  rw [hf.eq_lenODE2, lenODE2_eq_of_k_zero _ _ _ _ hk]
  have hzero : ∀ u ∈ range (ell x), h (alpha u) y = 0 := fun u _ => by
    have hle := hf.1.1 (alpha u) y
    have hne : h (alpha u) y ≠ 1 := fun h1 => hf.2 (alpha u) y h1 hk
    omega
  rw [Finset.sum_eq_zero hzero, add_zero]

theorem lenODE1_eq_lenODE2 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ) :
    lenODE1 g h = lenODE2 g (fun _ => 1) h := by
  funext x y
  simp [lenODE1, lenODE2]

/-- Schema `wk-ODE₂` (`ArXiv_TCS.tex:1523-1530`):
`f(0, y) = g(y)`, `∂f/∂ℓ = (2^(ℓ(y₀)) - 1) * f(x, y)`. -/
@[expose] def IsWkODE2 {p : ℕ} (g : (Fin (p + 1) → ℕ) → ℕ) (f : ℕ → (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y = f x y + (ell (x + 1) - ell x) * ((2 ^ ell (y 0) - 1) * f x y)

/-- Constructive solution operator for `wk-ODE₂`. -/
@[expose] def wkODE2 {p : ℕ} (g : (Fin (p + 1) → ℕ) → ℕ) (x : ℕ) (y : Fin (p + 1) → ℕ) : ℕ :=
  2 ^ (ell (y 0) * ell x) * g y

theorem isWkODE2_wkODE2 {p : ℕ} (g : (Fin (p + 1) → ℕ) → ℕ) : IsWkODE2 g (wkODE2 g) := by
  have h := isLenODE2Star_lenODE2 (g := g) (k := fun y : Fin (p + 1) → ℕ => y 0)
    (h := fun _ _ => 0) (fun _ _ => Nat.zero_le 1)
  have heq : lenODE2 g (fun y => y 0) (fun _ _ => 0) = wkODE2 g := by
    funext x y; simp [lenODE2, wkODE2]
  rw [heq] at h
  exact ⟨h.2.1, fun x y => by simpa using h.2.2 x y⟩

theorem IsWkODE2.eq_wkODE2 {p : ℕ} {g : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin (p + 1) → ℕ) → ℕ} (hf : IsWkODE2 g f) (x : ℕ) (y : Fin (p + 1) → ℕ) :
    f x y = wkODE2 g x y := by
  have hsol := isWkODE2_wkODE2 g
  induction x with
  | zero => rw [hf.1, hsol.1]
  | succ x ih => rw [hf.2, hsol.2, ih]

/-- Schema `ℓ-ODE₃` (`ArXiv_TCS.tex:1581-1588`):
`f(0, y) = g(y)`, `∂f/∂ℓ = -⌈f(x, y) / 2⌉` where `⌈z / 2⌉ = z - (z / 2)`. -/
@[expose] def IsLenODE3 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y = f x y - (ell (x + 1) - ell x) * (f x y - f x y / 2)

/-- Constructive solution operator for `ℓ-ODE₃`: `g(y) / 2^(ℓ(x))` (`ArXiv_TCS.tex:1646`). -/
@[expose] def lenODE3 {p : ℕ} (g : (Fin p → ℕ) → ℕ) (x : ℕ) (y : Fin p → ℕ) : ℕ :=
  g y / 2 ^ ell x

theorem isLenODE3_lenODE3 {p : ℕ} (g : (Fin p → ℕ) → ℕ) : IsLenODE3 g (lenODE3 g) := by
  refine ⟨fun y => by simp [lenODE3], fun x y => ?_⟩
  rw [ell_diff_eq, lenODE3, lenODE3, ell_succ_eq]
  split_ifs with hjump
  · rw [one_mul, pow_succ, ← Nat.div_div_eq_div_mul]
    set m := g y / 2 ^ ell x
    exact (Nat.sub_sub_self (Nat.div_le_self m 2)).symm
  · simp

theorem IsLenODE3.eq_lenODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hf : IsLenODE3 g f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = lenODE3 g x y := by
  have hsol := isLenODE3_lenODE3 g
  induction x with
  | zero => rw [hf.1, hsol.1]
  | succ x ih => rw [hf.2, hsol.2, ih]

/-- Signed ceiling-shift step for `ℓ-ODE₄` (`ArXiv_TCS.tex:1685-1693, 1747`):
for `dir = true` (`+`), adds `(2^c - 1) * z`; for `dir = false` (`-`), subtracts
`⌈((2^c - 1) * z) / 2^c⌉ = z - ⌊z / 2^c⌋`, yielding exact right-shift `⌊z / 2^c⌋`. -/
@[expose] def IsLenODE4 {p : ℕ} (dir : Bool) (g k : (Fin p → ℕ) → ℕ)
    (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y =
    if dir then
      f x y + (ell (x + 1) - ell x) * ((2 ^ ell (k y) - 1) * f x y)
    else
      f x y - (ell (x + 1) - ell x) *
        (((2 ^ ell (k y) - 1) * f x y + (2 ^ ell (k y) - 1)) / 2 ^ ell (k y))

/-- Constructive solution operator for `ℓ-ODE₄`. -/
@[expose] def lenODE4 {p : ℕ} (dir : Bool) (g k : (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) : ℕ :=
  if dir then 2 ^ (ell (k y) * ell x) * g y else g y / 2 ^ (ell (k y) * ell x)

private theorem ceil_shift_sub (c z : ℕ) :
    z - ((2 ^ c - 1) * z + (2 ^ c - 1)) / 2 ^ c = z / 2 ^ c := by
  have hp : 0 < 2 ^ c := Nat.two_pow_pos c
  set d := 2 ^ c
  set q := z / d
  set r := z % d
  have hq : z = d * q + r := (Nat.div_add_mod z d).symm
  have hmod : r < d := Nat.mod_lt z hp
  have hle : q ≤ z := Nat.div_le_self z d
  have hnum : (d - 1) * z + (d - 1) = d * (z - q) + (d - 1 - r) := by
    zify [hp, hle, (show r ≤ d - 1 by omega)]
    have hqz : (z : ℤ) = (d : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hq
    linarith
  rw [hnum, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : d - 1 - r < d), add_zero]
  exact Nat.sub_sub_self hle

theorem isLenODE4_lenODE4 {p : ℕ} (dir : Bool) (g k : (Fin p → ℕ) → ℕ) :
    IsLenODE4 dir g k (lenODE4 dir g k) := by
  refine ⟨fun y => by cases dir <;> simp [lenODE4], fun x y => ?_⟩
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte, lenODE4]
    rw [ell_diff_eq, ell_succ_eq]
    split_ifs with hjump
    · rw [one_mul, ceil_shift_sub, Nat.div_div_eq_div_mul, ← pow_add,
        show ell (k y) * ell x + ell (k y) = ell (k y) * (ell x + 1) by ring]
    · simp
  · simp only [↓reduceIte, lenODE4]
    rw [ell_diff_eq, ell_succ_eq]
    split_ifs with hjump
    · have hp : 1 ≤ 2 ^ ell (k y) := Nat.one_le_two_pow
      rw [one_mul, Nat.sub_mul, one_mul]
      set z := 2 ^ (ell (k y) * ell x) * g y
      have hle : z ≤ 2 ^ ell (k y) * z := Nat.le_mul_of_pos_left z hp
      have hadd : z + (2 ^ ell (k y) * z - z) = 2 ^ ell (k y) * z := by omega
      rw [hadd]
      dsimp only [z]
      rw [← mul_assoc, ← pow_add,
        show ell (k y) + ell (k y) * ell x = ell (k y) * (ell x + 1) by ring]
    · simp

theorem IsLenODE4.eq_lenODE4 {p : ℕ} {dir : Bool} {g k : (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hf : IsLenODE4 dir g k f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = lenODE4 dir g k x y := by
  have hsol := isLenODE4_lenODE4 dir g k
  induction x with
  | zero => rw [hf.1, hsol.1]
  | succ x ih => rw [hf.2, hsol.2, ih]

/-- Remark 3.17 (`ArXiv_TCS.tex:1697-1699`):
both `wk-ODE₂` and `ℓ-ODE₃` are special cases of `ℓ-ODE₄`. -/
theorem remark_ODE4_subsumes :
    (∀ {p : ℕ} (g : (Fin (p + 1) → ℕ) → ℕ),
      wkODE2 g = lenODE4 true g (fun y => y 0)) ∧
    (∀ {p : ℕ} (g : (Fin p → ℕ) → ℕ),
      lenODE3 g = lenODE4 false g (fun _ => 1)) := by
  constructor
  · intro p g; funext x y; simp [wkODE2, lenODE4]
  · intro p g; funext x y; simp [lenODE3, lenODE4]

/-- Remark 3.18 (`ArXiv_TCS.tex:1702-1704`):
`2^(ℓ(x))` and `2^(ℓ(x)) * y` are instances of `ℓ-ODE₄` with `dir = true` and `k = 1`. -/
theorem remark_2ell_ODE4 :
    (∀ x, lenODE4 (p := 0) true (fun _ => 1) (fun _ => 1) x Fin.elim0 = 2 ^ ell x) ∧
    (∀ x y, lenODE4 (p := 1) true (fun v => v 0) (fun _ => 1) x ![y] = 2 ^ ell x * y) := by
  constructor
  · intro x; simp [lenODE4]
  · intro x y; simp [lenODE4]

/-- Schema `ℓ-ODE₁*` (`ArXiv_TCS.tex:2256-2263`):
`f(0, y) = g(y)`, `∂f/∂ℓ = k(x, y) * f(x, y) + h(x, y)` with `h, k : ℕ^(p+1) → {0, 1}`. -/
@[expose] def IsLenODE1Star {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h k : ℕ → (Fin p → ℕ) → ℕ)
    (f : ℕ → (Fin p → ℕ) → ℕ) : Prop :=
  (∀ x y, h x y ≤ 1) ∧
  (∀ x y, k x y ≤ 1) ∧
  (∀ y, f 0 y = g y) ∧
  ∀ x y, f (x + 1) y =
    f x y + (ell (x + 1) - ell x) * (k x y * f x y + h x y)

/-- Constructive solution operator for `ℓ-ODE₁*`. -/
@[expose] def lenODE1Star {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h k : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) : ℕ :=
  (∏ t ∈ range (ell x), (1 + k (alpha t) y)) * g y +
    ∑ u ∈ range (ell x), (∏ t ∈ Ico (u + 1) (ell x), (1 + k (alpha t) y)) * h (alpha u) y

theorem isLenODE1Star_lenODE1Star {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h k : ℕ → (Fin p → ℕ) → ℕ}
    (hh : ∀ x y, h x y ≤ 1) (hk : ∀ x y, k x y ≤ 1) :
    IsLenODE1Star g h k (lenODE1Star g h k) := by
  refine ⟨hh, hk, fun y => by simp [lenODE1Star], fun x y => ?_⟩
  rw [ell_diff_eq, lenODE1Star, lenODE1Star, ell_succ_eq]
  split_ifs with hjump
  · rw [one_mul, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, one_mul, ← hjump]
    have hsum :
        (1 + k x y) * ∑ u ∈ range (ell x),
          (∏ t ∈ Ico (u + 1) (ell x), (1 + k (alpha t) y)) * h (alpha u) y =
        ∑ u ∈ range (ell x),
          (∏ t ∈ Ico (u + 1) (ell x + 1), (1 + k (alpha t) y)) * h (alpha u) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hle : u + 1 ≤ ell x := Nat.succ_le_of_lt (Finset.mem_range.mp hu)
      rw [Finset.prod_Ico_succ_top hle, ← hjump]
      ring
    rw [← hsum]
    ring
  · simp

theorem IsLenODE1Star.eq_lenODE1Star {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h k : ℕ → (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hf : IsLenODE1Star g h k f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = lenODE1Star g h k x y := by
  have hsol := isLenODE1Star_lenODE1Star (g := g) hf.1 hf.2.1
  induction x with
  | zero => rw [hf.2.2.1, hsol.2.2.1]
  | succ x ih => rw [hf.2.2.2, hsol.2.2.2, ih]

/-- For `{0, 1}`-valued `k`, the product `∏ (1 + k)` in `ℓ-ODE₁*` equals a power of `2`
whose exponent is the sum of `k` over the same index range. -/
theorem prod_one_add_eq_two_pow_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, (1 + a i) = 2 ^ (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add,
      ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))]
    have hle : a i ≤ 1 := ha i (Finset.mem_insert_self i s)
    interval_cases a i <;> simp

/-- `bcount` expressed via `ℓ-ODE₂*` (repaired form of `ex:bcount`, `ArXiv_TCS.tex:2204-2216`):
`f(0, y) = 0`, `∂f/∂ℓ = BIT(y, ℓ(x))` gives `f(x, x) = bcount(x)`. -/
theorem bcount_eq_lenODE2Star (x : ℕ) :
    lenODE2 (p := 1) (fun _ => 0) (fun _ => 0) (fun t y => bitFun (y 0) (ell t)) x ![x] =
      bcount x := by
  rw [lenODE2_eq_of_k_zero _ _ _ _ rfl, zero_add, bcount]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [ell_alpha]

/-! ### Formalization-note counterexamples for minor proof-formula slips in `ArXiv_TCS.tex` -/

/-- Counterexample to the literal `h_aux(t, i) = if(ℓ(t) - i, 1, 0)` formula in the proof of
`bexp` (`ArXiv_TCS.tex:1945-1956`): at `x = 8` (`ℓ(8) = 4`) and `i = 2`, the literal formula
yields `2` (under `ℤ`-subtraction) or `14` (under `ℕ`-subtraction) instead of `2^(4 - 2) = 4`. -/
theorem counterexample_f_aux_literal_formula :
    lenODE1 (p := 1) (fun y => ifNat (y 0) 1 0)
      (fun t y => if (ell t : ℤ) - (y 0 : ℤ) = 0 then 1 else 0) 8 ![2] = 2 ∧
    lenODE1 (p := 1) (fun y => ifNat (y 0) 1 0)
      (fun t y => ifNat (ell t - y 0) 1 0) 8 ![2] = 14 ∧
    2 ^ (ell 8 - 2) = 4 := by
  decide

/-- Counterexample to the literal `∂f/∂ℓ = BIT(y, x)` formula in `ex:bcount`
(`ArXiv_TCS.tex:2208-2212`): at `x = 4` (`bcount 4 = 1`), the literal IVP evaluates to `0`. -/
theorem counterexample_bcount_literal_formula :
    lenODE2 (p := 1) (fun y => bitFun (y 0) 0) (fun _ => 0)
      (fun t y => bitFun (y 0) t) 4 ![4] = 0 ∧ bcount 4 = 1 := by
  decide

/-- Counterexample to literal signed `⌈((2^(-1) - 1) * z) / 2⌉` without pulling the minus sign
outside `×_↑` (`ArXiv_TCS.tex:1692` vs. `1747`): at `z = 3`, `3 + ⌈(-3) / 2⌉ = 2 ≠ ⌊3 / 2⌋ = 1`. -/
theorem counterexample_ode4_signed_ceil :
    (3 : ℤ) + ⌈(-3 : ℚ) / 2⌉ = 2 ∧ (3 : ℕ) / 2 = 1 := by
  norm_num

/-- Counterexample to the reversed sign in `Eval_{3e}` (`ArXiv_TCS.tex:2503`): when a majority gate
has `1` predecessor whose value is `1`, `sg(1 - 2 * 1) = 0 ≠ 1`. -/
theorem counterexample_eval_maj_reversed_sign :
    sgInt ((1 : ℤ) - 2 * 1) = 0 ∧ sgInt (2 * (1 : ℤ) - 1) = 1 := by
  decide

/-! ### Semantic Characterization Lemmas -/

theorem alpha_eq_two_pow_sub_one (u : ℕ) : alpha u = 2 ^ u - 1 := rfl

theorem binSucc0_eq_two_mul (x : ℕ) : binSucc0 x = 2 * x := rfl

theorem binSucc1_eq_two_mul_add_one (x : ℕ) : binSucc1 x = 2 * x + 1 := rfl

theorem smash_eq_pow (x y : ℕ) : smash x y = 2 ^ (ell x * ell y) := rfl

theorem bitFun_eq_div_mod (x y : ℕ) : bitFun x y = (x / 2 ^ y) % 2 := rfl

theorem msp_eq_div (x y : ℕ) : msp x y = y / 2 ^ ell x := rfl

theorem specialBit_eq_bitFun (x y : ℕ) : specialBit x y = bitFun x (ell y) := rfl

theorem sgNat_eq_ite (x : ℕ) : sgNat x = if 0 < x then 1 else 0 := rfl

theorem cosgNat_eq_sub (x : ℕ) : cosgNat x = 1 - sgNat x := rfl

theorem ifNat_eq_ite (x y z : ℕ) : ifNat x y z = if x = 0 then y else z := rfl

theorem condNat_eq_ite (x v y z : ℕ) : condNat x v y z = if x < v then y else z := rfl

theorem bcount_eq_sum (x : ℕ) : bcount x = ∑ u ∈ range (ell x), bitFun x u := rfl

@[simp] theorem SgPolyExpr.deg_const {ι : Type*} (S : Set ι) (c : ℤ) :
    (SgPolyExpr.const c).deg S = 0 := rfl

@[simp] theorem SgPolyExpr.deg_var {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] (i : ι) :
    (SgPolyExpr.var i).deg S = if i ∈ S then 1 else 0 := by
  by_cases h : i ∈ S <;> simp [SgPolyExpr.deg, h]

@[simp] theorem SgPolyExpr.deg_add {ι : Type*} (S : Set ι) (e₁ e₂ : SgPolyExpr ι) :
    (e₁.add e₂).deg S = max (e₁.deg S) (e₂.deg S) := rfl

@[simp] theorem SgPolyExpr.deg_sub {ι : Type*} (S : Set ι) (e₁ e₂ : SgPolyExpr ι) :
    (e₁.sub e₂).deg S = max (e₁.deg S) (e₂.deg S) := rfl

@[simp] theorem SgPolyExpr.deg_mul {ι : Type*} (S : Set ι) (e₁ e₂ : SgPolyExpr ι) :
    (e₁.mul e₂).deg S = e₁.deg S + e₂.deg S := rfl

@[simp] theorem SgPolyExpr.deg_sg {ι : Type*} (S : Set ι) (e : SgPolyExpr ι) :
    e.sg.deg S = 0 := rfl

theorem SgPolyExpr.isEssConst_iff {ι : Type*} (S : Set ι) (P : SgPolyExpr ι) :
    P.IsEssConst S ↔ P.deg S = 0 := Iff.rfl

theorem SgPolyExpr.isEssLinear_iff {ι : Type*} (S : Set ι) (P : SgPolyExpr ι) :
    P.IsEssLinear S ↔ P.deg S = 1 := Iff.rfl

theorem lenODE1_eq_sum {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    lenODE1 g h x y =
      2 ^ ell x * g y + ∑ u ∈ range (ell x), 2 ^ (ell x - u - 1) * h (alpha u) y := rfl

theorem lenODE2_eq_sum {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    lenODE2 g k h x y =
      2 ^ (ell (k y) * ell x) * g y +
        ∑ u ∈ range (ell x), 2 ^ (ell (k y) * (ell x - u - 1)) * h (alpha u) y := rfl

theorem wkODE2_eq_mul_pow {p : ℕ} (g : (Fin (p + 1) → ℕ) → ℕ) (x : ℕ)
    (y : Fin (p + 1) → ℕ) :
    wkODE2 g x y = 2 ^ (ell (y 0) * ell x) * g y := rfl

theorem lenODE3_eq_div_pow {p : ℕ} (g : (Fin p → ℕ) → ℕ) (x : ℕ) (y : Fin p → ℕ) :
    lenODE3 g x y = g y / 2 ^ ell x := rfl

theorem lenODE4_eq_ite {p : ℕ} (dir : Bool) (g k : (Fin p → ℕ) → ℕ) (x : ℕ) (y : Fin p → ℕ) :
    lenODE4 dir g k x y =
      if dir then 2 ^ (ell (k y) * ell x) * g y else g y / 2 ^ (ell (k y) * ell x) := rfl

theorem lenODE1Star_eq_sum {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h k : ℕ → (Fin p → ℕ) → ℕ)
    (x : ℕ) (y : Fin p → ℕ) :
    lenODE1Star g h k x y =
      (∏ t ∈ range (ell x), (1 + k (alpha t) y)) * g y +
        ∑ u ∈ range (ell x),
          (∏ t ∈ Ico (u + 1) (ell x), (1 + k (alpha t) y)) * h (alpha u) y := rfl

end Papers.arxiv_2508_19392

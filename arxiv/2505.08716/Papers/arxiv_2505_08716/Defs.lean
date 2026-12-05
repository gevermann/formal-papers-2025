module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "An Unexpected
   Connection Between the Discrete Zeta Function and the Erdos-Straus Conjecture Under Mballa's
   Conjecture", arXiv:2505.08716, https://arxiv.org/abs/2505.08716. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mballa's Quadratic Parametrization and the Erdős–Straus Conjecture

This module formalizes Sections 1 and 2 of Philemon Urbain Mballa, *"An Unexpected Connection
Between the Discrete Zeta Function and the Erdős–Straus Conjecture Under Mballa's Conjecture"*
(`arXiv:2505.08716v1`), together with formal counterexamples and repairs for two minor boundary
discrepancies in the compiled LaTeX source.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2505.08716».unit_fraction_eq_iff_sub_div_eq`: equivalence of
  $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ with
  $\frac{4x - n}{nx} = \frac{y + z}{yz}$ for positive integers $n \ge 2$ and $x, y, z \ge 1$.
- `Papers.«arxiv-2505.08716».nat_div_four_eq_floor_rat`,
  `Papers.«arxiv-2505.08716».div_four_add_one_le_of_unit_fraction_eq`: identification of natural
  division `n / 4` with $\lfloor n / 4 \rfloor$ and necessity of $x \ge \lfloor n / 4 \rfloor + 1$.
- `Papers.«arxiv-2505.08716».IsMballaSolution`, `Papers.«arxiv-2505.08716».mballaY`,
  `Papers.«arxiv-2505.08716».mballaZ`: Mballa's quadratic parametrization
  $t^2 (4x - n)^2 - 2nxt = q^2$ with $x \ge \lfloor n / 4 \rfloor + 1$, $t \ge 1$,
  $q \in \mathbb{N}$ and associated denominators $y = t(4x - n) - q$, $z = t(4x - n) + q$.
- `Papers.«arxiv-2505.08716».IsMballaSolution.four_div_eq_unit_fractions`,
  `Papers.«arxiv-2505.08716».IsMballaSolution.exists_isErdosStrausSolution`: positivity of $y, z$
  and exact unit-fraction decomposition $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$.
- `Papers.«arxiv-2505.08716».MballaConjecture`,
  `Papers.«arxiv-2505.08716».mballaConjecture_imp_erdosStrausConjecture`: Mballa's Conjecture and
  proof that it implies `Nat.ErdosStrausConjecture`.
- `Papers.«arxiv-2505.08716».exists_isMballaSolution_of_mod_four_ne_one`,
  `Papers.«arxiv-2505.08716».isMballaSolution_five`,
  `Papers.«arxiv-2505.08716».isMballaSolution_two_sq`: unconditional verification for all
  $n \not\equiv 1 \pmod{4}$ and explicit witnesses at $n = 5$ and $n = 2^2 = 4$.
- `Papers.«arxiv-2505.08716».unguarded_mballa_eq_holds_all`,
  `Papers.«arxiv-2505.08716».unguarded_mballa_five_neg_denominators`,
  `Papers.«arxiv-2505.08716».not_exists_strict_mballa_two_sq`: formal verification of the two
  source boundary discrepancies documented in `Papers/arxiv-2505.08716/README.md`
  (`## Formalization Notes`).

## Source correspondence

- `main.tex` (`arXiv:2505.08716v1`):
  - Lines 42–54 (Section 1): `unit_fraction_eq_iff_sub_div_eq`, `nat_div_four_eq_floor_rat`,
    `div_four_add_one_le_of_unit_fraction_eq`.
  - Lines 64–67 and 312 (Section 2, Mballa's Conjecture): `IsMballaSolution`, `MballaConjecture`.
  - Lines 71–82 (Section 2, construction of $y, z \in \mathbb{N}^*$): `mballaY`, `mballaZ`,
    `IsMballaSolution.one_le_mballaY`, `IsMballaSolution.one_le_mballaZ`,
    `IsMballaSolution.four_div_eq_unit_fractions`,
    `IsMballaSolution.exists_isErdosStrausSolution`.
  - Line 84 (Section 2, implication to Erdős–Straus): `mballaConjecture_imp_erdosStrausConjecture`.
  - Line 94 vs. line 137 (Section 3, lower bound on $x_n(s)$): `not_exists_strict_mballa_two_sq`,
    `isMballaSolution_two_sq`.

## Formalization notes

1. In Section 2 (`main.tex:64-67`), the prose statement of Mballa's Conjecture omits the lower
   bound $x \ge \lfloor n / 4 \rfloor + 1$ that was imposed in Section 1 (`main.tex:52-54`),
   explicitly assumed in the constructive step (`main.tex:71`), and restated as part of the
   conjecture in the appendix (`main.tex:312`). Without $x \ge \lfloor n / 4 \rfloor + 1$, the
   equation $t^2(4x - n)^2 - 2nxt = q^2$ holds trivially for every $n \ge 2$ with $q = 0$
   (`unguarded_mballa_eq_holds_all`), and at $n = 5$ the witness $(x, t, q) = (1, 10, 0)$ yields
   negative denominators $y = z = -10 \notin \mathbb{N}^*$
   (`unguarded_mballa_five_neg_denominators`). Retaining $x \ge \lfloor n / 4 \rfloor + 1$ in
   `IsMballaSolution` and `MballaConjecture` matches `main.tex:52, 71, 312` and yields the claimed
   implication to `Nat.ErdosStrausConjecture`.
2. In Section 3 (`main.tex:94`), the lower bound on $x_n(s)$ is written with a strict inequality
   $x_n(s) > \lfloor n^s / 4 \rfloor + 1$, whereas Section 4 (`main.tex:137`) and Section 1
   (`main.tex:52`) write the non-strict inequality $x_n(s) \ge \lfloor n^s / 4 \rfloor + 1$. At
   $(n, s) = (2, 2)$ ($n^s = 4$, $\lfloor 4 / 4 \rfloor + 1 = 2$), no triple $(x, t, q)$ with
   $x > 2$ and $t \ge 1$ satisfies $q^2 = t^2(4x - 4)^2 - 8tx$ (`not_exists_strict_mballa_two_sq`),
   whereas $(x, t, q) = (2, 1, 0)$ satisfies the non-strict inequality (`isMballaSolution_two_sq`).
-/

public section

namespace Papers.arxiv_2505_08716

/-! ### 1. Equivalent Unit-Fraction Equation and Lower Bound on $x$ -/

/-- Over any field of characteristic zero, for integers $n \ge 2$ and $x, y, z \ge 1$, the
Erdős–Straus equation $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ is equivalent to
$\frac{4x - n}{nx} = \frac{y + z}{yz}$. -/
theorem unit_fraction_eq_iff_sub_div_eq {K : Type*} [Field K] [CharZero K] {n x y z : ℕ}
    (hn : 2 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    (4 : K) / n = 1 / x + 1 / y + 1 / z ↔
      (4 * (x : K) - n) / ((n : K) * x) = ((y : K) + z) / ((y : K) * z) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy0 : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : (z : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor <;> intro h
  · field_simp at h ⊢
    linear_combination h
  · field_simp at h ⊢
    linear_combination h

/-- Natural-number division `n / 4` agrees with the integer floor
$\lfloor (n : \mathbb{Q}) / 4 \rfloor$. -/
theorem nat_div_four_eq_floor_rat (n : ℕ) :
    ((n / 4 : ℕ) : ℤ) = ⌊(n : ℚ) / 4⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hmod : n % 4 < 4 := Nat.mod_lt n (by omega)
  constructor
  · rw [Int.cast_natCast]
    have hle : (4 : ℚ) * (n / 4 : ℕ) ≤ n := by exact_mod_cast (by omega : 4 * (n / 4) ≤ n)
    linarith
  · rw [Int.cast_natCast]
    have hlt : (n : ℚ) < 4 * ((n / 4 : ℕ) + 1) := by
      exact_mod_cast (by omega : n < 4 * (n / 4 + 1))
    linarith

/-- Necessary lower bound on the first denominator: if $n \ge 2$ and positive integers
$x, y, z \ge 1$ satisfy $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$, then
$x \ge \lfloor n / 4 \rfloor + 1$ (written `n / 4 + 1 ≤ x`). -/
theorem div_four_add_one_le_of_unit_fraction_eq {n x y z : ℕ} (hn : 2 ≤ n) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (h : (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) :
    n / 4 + 1 ≤ x := by
  have hsub := (unit_fraction_eq_iff_sub_div_eq hn hx hy hz).mp h
  have hrhs : (0 : ℚ) < ((y : ℚ) + z) / ((y : ℚ) * z) := by positivity
  have hnx : (0 : ℚ) < (n : ℚ) * x := by positivity
  rw [← hsub, div_pos_iff_of_pos_right hnx] at hrhs
  have hlt : (n : ℚ) < (4 * x : ℕ) := by push_cast; linarith
  have hlt_nat : n < 4 * x := by exact_mod_cast hlt
  omega

/-! ### 2. Mballa's Quadratic Parametrization and Conjecture -/

/-- Mballa's quadratic parametrization predicate for an integer $n$: parameters
$(x, t, q) \in \mathbb{N}^3$ satisfy $x \ge \lfloor n / 4 \rfloor + 1$, $t \ge 1$, and
$t^2 (4x - n)^2 - 2nxt = q^2$ in $\mathbb{Z}$. -/
def IsMballaSolution (n x t q : ℕ) : Prop :=
  n / 4 + 1 ≤ x ∧ 1 ≤ t ∧
    (t : ℤ) ^ 2 * (4 * (x : ℤ) - n) ^ 2 - 2 * (n : ℤ) * x * t = (q : ℤ) ^ 2

theorem isMballaSolution_def (n x t q : ℕ) :
    IsMballaSolution n x t q =
      (n / 4 + 1 ≤ x ∧ 1 ≤ t ∧
        (t : ℤ) ^ 2 * (4 * (x : ℤ) - n) ^ 2 - 2 * (n : ℤ) * x * t = (q : ℤ) ^ 2) := by
  rfl

@[simp]
theorem isMballaSolution_iff {n x t q : ℕ} :
    IsMballaSolution n x t q ↔
      n / 4 + 1 ≤ x ∧ 1 ≤ t ∧
        (t : ℤ) ^ 2 * (4 * (x : ℤ) - n) ^ 2 - 2 * (n : ℤ) * x * t = (q : ℤ) ^ 2 := by
  exact Iff.rfl

/-- Lower bound $x \ge \lfloor n / 4 \rfloor + 1$ for an Mballa solution. -/
theorem IsMballaSolution.div_four_add_one_le {n x t q : ℕ} (h : IsMballaSolution n x t q) :
    n / 4 + 1 ≤ x :=
  h.1

/-- Strict positivity $1 \le x$ for an Mballa solution. -/
theorem IsMballaSolution.one_le_x {n x t q : ℕ} (h : IsMballaSolution n x t q) : 1 ≤ x := by
  have h1 := h.div_four_add_one_le
  omega

/-- Strict inequality $n < 4x$ for an Mballa solution. -/
theorem IsMballaSolution.lt_four_mul {n x t q : ℕ} (h : IsMballaSolution n x t q) :
    n < 4 * x := by
  have h1 := h.div_four_add_one_le
  omega

/-- Positivity $1 \le t$ of the scaling parameter in an Mballa solution. -/
theorem IsMballaSolution.one_le_t {n x t q : ℕ} (h : IsMballaSolution n x t q) : 1 ≤ t :=
  h.2.1

/-- Quadratic identity $t^2(4x - n)^2 - 2nxt = q^2$ in $\mathbb{Z}$ for an Mballa solution. -/
theorem IsMballaSolution.sq_eq {n x t q : ℕ} (h : IsMballaSolution n x t q) :
    (t : ℤ) ^ 2 * (4 * (x : ℤ) - n) ^ 2 - 2 * (n : ℤ) * x * t = (q : ℤ) ^ 2 :=
  h.2.2

/-- For $n \ge 1$, any Mballa solution satisfies $q < t(4x - n)$ in $\mathbb{N}$, ensuring that
$t(4x - n) - q$ is a positive natural number without truncated subtraction. -/
theorem IsMballaSolution.q_lt_mul_sub {n x t q : ℕ} (hn : 1 ≤ n) (h : IsMballaSolution n x t q) :
    q < t * (4 * x - n) := by
  have hlt : n < 4 * x := h.lt_four_mul
  have hx : 1 ≤ x := h.one_le_x
  have ht : 1 ≤ t := h.one_le_t
  have hpos : (0 : ℤ) < 2 * (n : ℤ) * x * t := by positivity
  have hsub_cast : ((t * (4 * x - n) : ℕ) : ℤ) = (t : ℤ) * (4 * (x : ℤ) - n) := by
    rw [Nat.cast_mul, Nat.cast_sub hlt.le]
    push_cast
    ring
  have hsq : (q : ℤ) ^ 2 < ((t * (4 * x - n) : ℕ) : ℤ) ^ 2 := by
    rw [hsub_cast]
    linarith [h.sq_eq]
  have hnonneg : (0 : ℤ) ≤ ((t * (4 * x - n) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hq_lt : (q : ℤ) < ((t * (4 * x - n) : ℕ) : ℤ) := by nlinarith
  exact_mod_cast hq_lt

/-- Second denominator $y = t(4x - n) - q$ constructed from an Mballa parameter tuple. -/
def mballaY (n x t q : ℕ) : ℕ :=
  t * (4 * x - n) - q

theorem mballaY_def (n x t q : ℕ) : mballaY n x t q = t * (4 * x - n) - q := by
  rfl

/-- Third denominator $z = t(4x - n) + q$ constructed from an Mballa parameter tuple. -/
def mballaZ (n x t q : ℕ) : ℕ :=
  t * (4 * x - n) + q

theorem mballaZ_def (n x t q : ℕ) : mballaZ n x t q = t * (4 * x - n) + q := by
  rfl

/-- For $n \ge 1$, the constructed denominator $y = t(4x - n) - q$ is at least $1$. -/
theorem IsMballaSolution.one_le_mballaY {n x t q : ℕ} (hn : 1 ≤ n)
    (h : IsMballaSolution n x t q) : 1 ≤ mballaY n x t q := by
  have hq := h.q_lt_mul_sub hn
  rw [mballaY_def]
  omega

/-- For $n \ge 1$, the constructed denominator $z = t(4x - n) + q$ is at least $1$. -/
theorem IsMballaSolution.one_le_mballaZ {n x t q : ℕ} (hn : 1 ≤ n)
    (h : IsMballaSolution n x t q) : 1 ≤ mballaZ n x t q := by
  have hy := h.one_le_mballaY hn
  rw [mballaY_def] at hy
  rw [mballaZ_def]
  omega

/-- Ordering $y \le z$ between the two constructed denominators. -/
theorem IsMballaSolution.mballaY_le_mballaZ {n x t q : ℕ} (hn : 1 ≤ n)
    (h : IsMballaSolution n x t q) : mballaY n x t q ≤ mballaZ n x t q := by
  have hq := h.q_lt_mul_sub hn
  rw [mballaY_def, mballaZ_def]
  omega

/-- Integer cast of `mballaY` without truncated subtraction under `IsMballaSolution`. -/
theorem IsMballaSolution.cast_mballaY_int {n x t q : ℕ} (hn : 1 ≤ n)
    (h : IsMballaSolution n x t q) :
    (mballaY n x t q : ℤ) = (t : ℤ) * (4 * (x : ℤ) - n) - q := by
  have hlt := h.lt_four_mul
  have hq := h.q_lt_mul_sub hn
  rw [mballaY_def, Nat.cast_sub hq.le, Nat.cast_mul, Nat.cast_sub hlt.le]
  push_cast
  ring

/-- Integer cast of `mballaZ` without truncated subtraction under `IsMballaSolution`. -/
theorem IsMballaSolution.cast_mballaZ_int {n x t q : ℕ} (h : IsMballaSolution n x t q) :
    (mballaZ n x t q : ℤ) = (t : ℤ) * (4 * (x : ℤ) - n) + q := by
  have hlt := h.lt_four_mul
  rw [mballaZ_def, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlt.le]
  push_cast
  ring

/-- Sum identity $y + z = 2t(4x - n)$ in $\mathbb{N}$ for an Mballa solution with $n \ge 1$. -/
theorem IsMballaSolution.mballaY_add_mballaZ {n x t q : ℕ} (hn : 1 ≤ n)
    (h : IsMballaSolution n x t q) :
    mballaY n x t q + mballaZ n x t q = 2 * t * (4 * x - n) := by
  have hq := h.q_lt_mul_sub hn
  rw [mballaY_def, mballaZ_def, mul_assoc]
  omega

/-- Product identity $yz = 2nxt$ in $\mathbb{N}$ for an Mballa solution with $n \ge 1$. -/
theorem IsMballaSolution.mballaY_mul_mballaZ {n x t q : ℕ} (hn : 1 ≤ n)
    (h : IsMballaSolution n x t q) :
    mballaY n x t q * mballaZ n x t q = 2 * n * x * t := by
  have hz_eq : ((mballaY n x t q * mballaZ n x t q : ℕ) : ℤ) = ((2 * n * x * t : ℕ) : ℤ) := by
    rw [Nat.cast_mul, h.cast_mballaY_int hn, h.cast_mballaZ_int]
    push_cast
    linear_combination h.sq_eq
  exact_mod_cast hz_eq

/-- Constructive unit-fraction identity: over any field of characteristic zero, if $n \ge 2$ and
$(x, t, q)$ satisfies `IsMballaSolution n x t q`, then $y = t(4x - n) - q \ge 1$ and
$z = t(4x - n) + q \ge 1$ satisfy $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$. -/
theorem IsMballaSolution.four_div_eq_unit_fractions {K : Type*} [Field K] [CharZero K]
    {n x t q : ℕ} (hn : 2 ≤ n) (h : IsMballaSolution n x t q) :
    (4 : K) / n = 1 / x + 1 / mballaY n x t q + 1 / mballaZ n x t q := by
  have hn1 : 1 ≤ n := by omega
  have hx1 : 1 ≤ x := h.one_le_x
  have hy1 : 1 ≤ mballaY n x t q := h.one_le_mballaY hn1
  have hz1 : 1 ≤ mballaZ n x t q := h.one_le_mballaZ hn1
  rw [unit_fraction_eq_iff_sub_div_eq hn hx1 hy1 hz1]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht0 : (t : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.one_le_t; omega)
  have hyz0 : ((mballaY n x t q : K) * mballaZ n x t q) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hsum : (mballaY n x t q : K) + mballaZ n x t q = 2 * (t : K) * (4 * (x : K) - n) := by
    have hlt := h.lt_four_mul
    have hcast : ((mballaY n x t q + mballaZ n x t q : ℕ) : ℤ) =
        2 * (t : ℤ) * (4 * (x : ℤ) - n) := by
      rw [h.mballaY_add_mballaZ hn1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le]
      push_cast
      ring
    exact_mod_cast hcast
  have hprod : (mballaY n x t q : K) * mballaZ n x t q = 2 * (n : K) * x * t := by
    exact_mod_cast h.mballaY_mul_mballaZ hn1
  rw [hsum, hprod]
  field_simp

/-- Every Mballa solution for $n \ge 2$ yields an ordered Erdős–Straus solution
`Nat.IsErdosStrausSolution n a b c` obtained by sorting $(x, y, z)$. -/
theorem IsMballaSolution.exists_isErdosStrausSolution {n x t q : ℕ} (hn : 2 ≤ n)
    (h : IsMballaSolution n x t q) :
    ∃ a b c : ℕ, PaperLib.Nat.IsErdosStrausSolution n a b c := by
  have hn1 : 1 ≤ n := by omega
  have hx1 : 1 ≤ x := h.one_le_x
  have hy1 : 1 ≤ mballaY n x t q := h.one_le_mballaY hn1
  have hyz : mballaY n x t q ≤ mballaZ n x t q := h.mballaY_le_mballaZ hn1
  have hrat : (4 : ℚ) / n = 1 / x + 1 / mballaY n x t q + 1 / mballaZ n x t q :=
    h.four_div_eq_unit_fractions hn
  rcases le_total x (mballaY n x t q) with hxy | hyx
  · refine ⟨x, mballaY n x t q, mballaZ n x t q, ?_⟩
    rw [PaperLib.Nat.isErdosStrausSolution_iff_rat]
    exact ⟨by omega, hx1, hxy, hyz, hrat⟩
  · rcases le_total x (mballaZ n x t q) with hxz | hzx
    · refine ⟨mballaY n x t q, x, mballaZ n x t q, ?_⟩
      rw [PaperLib.Nat.isErdosStrausSolution_iff_rat]
      refine ⟨by omega, hy1, hyx, hxz, ?_⟩
      linarith
    · refine ⟨mballaY n x t q, mballaZ n x t q, x, ?_⟩
      rw [PaperLib.Nat.isErdosStrausSolution_iff_rat]
      refine ⟨by omega, hy1, hyz, hzx, ?_⟩
      linarith

/-- **Mballa's Conjecture**: for every natural number $n \ge 2$, there exist
$(x, t, q) \in \mathbb{N}^3$ with $x \ge \lfloor n / 4 \rfloor + 1$ and $t \ge 1$ such that
$t^2 (4x - n)^2 - 2nxt = q^2$. -/
def MballaConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x t q : ℕ, IsMballaSolution n x t q

theorem mballaConjecture_def :
    MballaConjecture = (∀ n : ℕ, 2 ≤ n → ∃ x t q : ℕ, IsMballaSolution n x t q) := by
  rfl

@[simp]
theorem mballaConjecture_iff :
    MballaConjecture ↔ ∀ n : ℕ, 2 ≤ n → ∃ x t q : ℕ, IsMballaSolution n x t q := by
  exact Iff.rfl

/-- Mballa's Conjecture implies the Erdős–Straus Conjecture (`Nat.ErdosStrausConjecture`). -/
theorem mballaConjecture_imp_erdosStrausConjecture (hM : MballaConjecture) :
    PaperLib.Nat.ErdosStrausConjecture := by
  rw [PaperLib.Nat.erdosStrausConjecture_iff]
  intro n hn
  rcases hM n hn with ⟨x, t, q, hsol⟩
  exact hsol.exists_isErdosStrausSolution hn

/-! ### 3. Unconditional Residue Classes and Concrete Witnesses -/

/-- Unconditional verification of Mballa's parametrization for every $n \ge 2$ with
$n \not\equiv 1 \pmod{4}$ ($n \equiv 0, 2, 3 \pmod{4}$), witnessed with $q = 0$. -/
theorem exists_isMballaSolution_of_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 ≠ 1) :
    ∃ x t q : ℕ, IsMballaSolution n x t q := by
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  set k := n / 4
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h2 | h3
  · -- Case `n = 4 * k` (`k ≥ 1`): `k * (k + 1)` is even, take `x = k + 1`, `t = k * (k + 1) / 2`.
    have hk : 1 ≤ k := by omega
    have heven : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    rcases heven with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by nlinarith
    refine ⟨k + 1, m, 0, by omega, hm1, ?_⟩
    have hn_eq : (n : ℤ) = 4 * k := by omega
    have hm_int : (k : ℤ) * ((k : ℤ) + 1) = 2 * m := by
      have hcast : ((k * (k + 1) : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) := congrArg Nat.cast hm
      push_cast at hcast
      exact hcast
    push_cast
    rw [hn_eq]
    nlinarith [hm_int]
  · -- Case `n = 4 * k + 2`: take `x = k + 1`, `t = (2 * k + 1) * (k + 1)`, `q = 0`.
    refine ⟨k + 1, (2 * k + 1) * (k + 1), 0, by omega, by nlinarith, ?_⟩
    have hn_eq : (n : ℤ) = 4 * k + 2 := by omega
    push_cast
    rw [hn_eq]
    ring
  · -- Case `n = 4 * k + 3`: take `x = k + 1`, `t = 2 * n * (k + 1)`, `q = 0`.
    refine ⟨k + 1, 2 * n * (k + 1), 0, by omega, by nlinarith, ?_⟩
    have hn_eq : (n : ℤ) = 4 * k + 3 := by omega
    push_cast
    rw [hn_eq]
    ring

/-- Concrete witness in the remaining residue class $n = 5 \equiv 1 \pmod{4}$:
$(x, t, q) = (2, 4, 8)$ satisfies `IsMballaSolution 5 2 4 8`, yielding $(y, z) = (4, 20)$ and
$\frac{4}{5} = \frac{1}{2} + \frac{1}{4} + \frac{1}{20}$. -/
theorem isMballaSolution_five : IsMballaSolution 5 2 4 8 := by
  rw [isMballaSolution_iff]
  decide

/-- Concrete witness at $(n, s) = (2, 2)$ ($n^s = 4$): $(x, t, q) = (2, 1, 0)$ satisfies
`IsMballaSolution (2 ^ 2) 2 1 0` with equality $x = \lfloor 2^2 / 4 \rfloor + 1 = 2$. -/
theorem isMballaSolution_two_sq : IsMballaSolution (2 ^ 2) 2 1 0 := by
  rw [isMballaSolution_iff]
  decide

/-! ### 4. Formal Verification of Source Boundary Discrepancies (`README.md`) -/

/-- Without the lower bound $x \ge \lfloor n / 4 \rfloor + 1$, the unguarded quadratic equation
$t^2(4x - n)^2 - 2nxt = q^2$ with $x, t \ge 1$ and $q \in \mathbb{N}$ holds unconditionally for
every $n \ge 2$ (using $x = k$, $t = 2nk$, $q = 0$ when $n = 4k + 1$). -/
theorem unguarded_mballa_eq_holds_all {n : ℕ} (hn : 2 ≤ n) :
    ∃ x t q : ℕ, 1 ≤ x ∧ 1 ≤ t ∧
      (t : ℤ) ^ 2 * (4 * (x : ℤ) - n) ^ 2 - 2 * (n : ℤ) * x * t = (q : ℤ) ^ 2 := by
  by_cases hmod : n % 4 = 1
  · have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    set k := n / 4
    have hk : 1 ≤ k := by omega
    refine ⟨k, 2 * n * k, 0, hk, by nlinarith, ?_⟩
    have hn_eq : (n : ℤ) = 4 * k + 1 := by omega
    push_cast
    rw [hn_eq]
    ring
  · rcases exists_isMballaSolution_of_mod_four_ne_one hn hmod with ⟨x, t, q, hsol⟩
    exact ⟨x, t, q, hsol.one_le_x, hsol.one_le_t, hsol.sq_eq⟩

/-- At $n = 5$, the unguarded solution $(x, t, q) = (1, 10, 0)$ satisfies $x, t \ge 1$ and
$t^2(4x - 5)^2 - 10xt = q^2$, yet produces strictly negative denominators
$t(4x - 5) - q = -10 < 0$ and $t(4x - 5) + q = -10 < 0$, showing that
$x \ge \lfloor n / 4 \rfloor + 1$ cannot be omitted in Section 2. -/
theorem unguarded_mballa_five_neg_denominators :
    ∃ x t q : ℕ, 1 ≤ x ∧ 1 ≤ t ∧
      (t : ℤ) ^ 2 * (4 * (x : ℤ) - 5) ^ 2 - 2 * 5 * (x : ℤ) * t = (q : ℤ) ^ 2 ∧
      (t : ℤ) * (4 * (x : ℤ) - 5) - q < 0 ∧
      (t : ℤ) * (4 * (x : ℤ) - 5) + q < 0 := by
  exact ⟨1, 10, 0, by decide, by decide, by decide, by decide, by decide⟩

/-- Disproof of the strict lower bound $x_n(s) > \lfloor n^s / 4 \rfloor + 1$ at $(n, s) = (2, 2)$:
no natural numbers $x, t, q$ with $x > \lfloor 2^2 / 4 \rfloor + 1 = 2$ and $t \ge 1$ satisfy
$t^2 (4x - 2^2)^2 - 2 t x \cdot 2^2 = q^2$, because $t^2(4x - 4)^2 - 8tx$ lies strictly between the
consecutive squares $(4t(x - 1) - 2)^2$ and $(4t(x - 1) - 1)^2$. -/
theorem not_exists_strict_mballa_two_sq :
    ¬ ∃ x t q : ℕ, (2 ^ 2) / 4 + 1 < x ∧ 1 ≤ t ∧
      (t : ℤ) ^ 2 * (4 * (x : ℤ) - (2 : ℤ) ^ 2) ^ 2 -
        2 * (t : ℤ) * x * (2 : ℤ) ^ 2 = (q : ℤ) ^ 2 := by
  rintro ⟨x, t, q, hx, ht, hsq⟩
  have hx3 : (3 : ℤ) ≤ x := by omega
  have ht1 : (1 : ℤ) ≤ t := by omega
  have hq0 : (0 : ℤ) ≤ q := Nat.cast_nonneg q
  set m : ℤ := 4 * (t : ℤ) * ((x : ℤ) - 1)
  have hm_ge : 8 ≤ m := by nlinarith
  have hlow : (m - 2) ^ 2 < (q : ℤ) ^ 2 := by
    have hdiff : (q : ℤ) ^ 2 - (m - 2) ^ 2 = 8 * (t : ℤ) * ((x : ℤ) - 2) - 4 := by
      dsimp only [m]
      linear_combination -hsq
    nlinarith
  have hhigh : (q : ℤ) ^ 2 < (m - 1) ^ 2 := by
    have hdiff : (m - 1) ^ 2 - (q : ℤ) ^ 2 = 8 * (t : ℤ) + 1 := by
      dsimp only [m]
      linear_combination hsq
    nlinarith
  have hlt1 : m - 2 < q := by nlinarith
  have hlt2 : (q : ℤ) < m - 1 := by nlinarith
  omega

end Papers.arxiv_2505_08716

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udvas Acharjee, N. Uday Kiran, "Some
   Generalizations of Totient Function with Elementary Symmetric Sums", arXiv:2511.19502,
   https://arxiv.org/abs/2511.19502. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Polynomial.ModularRoots.PolynomialTotient
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Mod-2 Roots-of-Unity Filter and Lucas Characterization for Elementary Symmetric Totients

This module develops the mod-4 roots-of-unity binomial filters, the binary evaluation of
elementary symmetric polynomials over $\mathbb{F}_2$, and Lucas's bitwise characterization of
$\binom{j}{l} \bmod 2$ for the generalized totients of elementary symmetric polynomial systems
from Udvas Acharjee and N. Uday Kiran, *Some Generalizations of Totient Function with Elementary
Symmetric Sums* (`arXiv:2511.19502`).

## Main declarations

- `Papers.arxiv_2511_19502.symmSystem`, `Papers.arxiv_2511_19502.weakTotient`,
  `Papers.arxiv_2511_19502.strongTotient`, `Papers.arxiv_2511_19502.esymmZeroCount`,
  `Papers.arxiv_2511_19502.esymmUnionCount`: canonical specializations of
  `MvPolynomial.sysWeakTotient`, `MvPolynomial.sysStrongTotient`, `MvPolynomial.sysZeroCount`, and
  `MvPolynomial.sysUnionRootCount` to systems $\{e_j : j \in J\} \subseteq \mathbb{Z}[X_0, \dots,
  X_{k-1}]$, together with `_def` and evaluation API lemmas.
- `Papers.arxiv_2511_19502.binom_sum_mod4_zero`,
  `Papers.arxiv_2511_19502.binom_sum_mod4_one`,
  `Papers.arxiv_2511_19502.binom_sum_mod4_two`,
  `Papers.arxiv_2511_19502.binom_sum_mod4_three`,
  `Papers.arxiv_2511_19502.binom_sum_mod4_zero_or_one`,
  `Papers.arxiv_2511_19502.binom_sum_ne_mod4_three`: mod-4 roots-of-unity filters for binomial
  sums.
- `Papers.arxiv_2511_19502.esymm_eval₂_zmod_two`,
  `Papers.arxiv_2511_19502.esymmZeroCount_two_eq_sum`,
  `Papers.arxiv_2511_19502.esymmUnionCount_two_eq_sum`,
  `Papers.arxiv_2511_19502.even_choose_iff_land_ne`,
  `Papers.arxiv_2511_19502.esymmZeroCount_singleton_two_eq_sum_land`: binary evaluation
  $e_l(x) = \binom{j}{l} \bmod 2$ and Lucas's bitwise AND criterion.
- `Papers.arxiv_2511_19502.esymmZeroCount_two_two`,
  `Papers.arxiv_2511_19502.esymmZeroCount_one_two_two`,
  `Papers.arxiv_2511_19502.esymmZeroCount_three_two`,
  `Papers.arxiv_2511_19502.esymmZeroCount_two_k_two`,
  `Papers.arxiv_2511_19502.esymmZeroCount_one_two_k_two`,
  `Papers.arxiv_2511_19502.esymmUnionCount_one_two_two`,
  `Papers.arxiv_2511_19502.strongTotient_one_two_two_pow`: exact closed forms at modulus $2$
  and $2^l$.

## Source correspondence

Corresponds to the $p = 2$ and Lucas parts of `main.tex`:
- Equations `\label{eq: varphi_J defn}`, `\label{eq: phi_J defn}`: `symmSystem`,
  `weakTotient`, `strongTotient`, `esymmZeroCount`, `esymmUnionCount`.
- Theorem `thm: e2` ($p = 2$): `binom_sum_mod4_zero_or_one`, `esymmZeroCount_two_two`.
- Theorem `thm: e1,e2` ($p = 2$): `binom_sum_mod4_zero`, `esymmZeroCount_one_two_two`.
- Corollaries for $\{2, k\}$ and $\{1, 2, k\}$ at $p = 2$: `esymmZeroCount_two_k_two`,
  `esymmZeroCount_one_two_k_two`.
- Theorem `thm: tot_func2{1,2}` ($n = 2^l$): `esymmUnionCount_one_two_two`,
  `strongTotient_one_two_two_pow`.
- Section 4 concluding remark and Example for $N_k(\{3\}, 2)$: `esymm_eval₂_zmod_two`,
  `even_choose_iff_land_ne`, `esymmZeroCount_singleton_two_eq_sum_land`, `binom_sum_mod4_two`,
  `binom_sum_mod4_three`, `binom_sum_ne_mod4_three`, `esymmZeroCount_three_two`.

## Formalization Notes

- For $p = 2$, the corollaries for $N_k(\{2, k\}, 2)$ and $N_k(\{1, 2, k\}, 2)$ in `main.tex`
  subtract $1$ unconditionally from $N_k(\{2\}, 2)$ and $N_k(\{1, 2\}, 2)$. In fact, the
  all-ones vector $(1, \dots, 1) \in \mathbb{F}_2^k$ is only a root of $e_2$ when
  $k \equiv 0, 1 \pmod{4}$ and of $\{e_1, e_2\}$ when $k \equiv 0 \pmod{4}$; accordingly,
  `esymmZeroCount_two_k_two` and `esymmZeroCount_one_two_k_two` subtract
  `if k % 4 = 0 ∨ k % 4 = 1 then 1 else 0` and `if k % 4 = 0 then 1 else 0` respectively.
- The single-residue mod-4 formulas (`binom_sum_mod4_*`, `binom_sum_ne_mod4_three`,
  `esymmZeroCount_one_two_two`, `esymmZeroCount_three_two`, `esymmZeroCount_one_two_k_two`,
  `esymmUnionCount_one_two_two`) require $k > 0$, and `strongTotient_one_two_two_pow` requires
  $k > 0$ and $l > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2511_19502

section

open Finset PaperLib

/-! ### Canonical Elementary Symmetric Polynomial Systems and Totient Wrappers -/

/-- The finite system $\{e_j : j \in J\} \subseteq \mathbb{Z}[X_0, \dots, X_{k-1}]$ of
elementary symmetric polynomials indexed by `J : Finset ℕ`. -/
noncomputable def symmSystem (k : ℕ) (J : Finset ℕ) : Finset (MvPolynomial (Fin k) ℤ) :=
  J.image (MvPolynomial.esymm (Fin k) ℤ)

/-- Definitional unfolding of `symmSystem`. -/
lemma symmSystem_def (k : ℕ) (J : Finset ℕ) :
    symmSystem k J = J.image (MvPolynomial.esymm (Fin k) ℤ) := rfl

/-- The empty index set produces the empty polynomial system. -/
@[simp, grind =]
lemma symmSystem_empty (k : ℕ) : symmSystem k ∅ = ∅ := by
  simp [symmSystem_def]

/-- A singleton index set $\{l\}$ produces the singleton system $\{e_l\}$. -/
@[simp, grind =]
lemma symmSystem_singleton (k l : ℕ) :
    symmSystem k {l} = {MvPolynomial.esymm (Fin k) ℤ l} := by
  simp [symmSystem_def]

/-- The weak generalized Euler totient $\varphi_J(n)$ for the elementary symmetric system
$\{e_j : j \in J\}$ in $k$ variables, guarded to $0$ at $n = 0$. -/
noncomputable def weakTotient (k : ℕ) (J : Finset ℕ) (n : ℕ) : ℕ :=
  MvPolynomial.sysWeakTotient (symmSystem k J) n

/-- Definitional unfolding of `weakTotient`. -/
lemma weakTotient_def (k : ℕ) (J : Finset ℕ) (n : ℕ) :
    weakTotient k J n = MvPolynomial.sysWeakTotient (symmSystem k J) n := rfl

/-- At modulus $n = 0$, `weakTotient` vanishes by convention. -/
@[simp, grind =]
lemma weakTotient_zero (k : ℕ) (J : Finset ℕ) : weakTotient k J 0 = 0 := by
  simp [weakTotient_def]

/-- At modulus $n = 1$, every tuple satisfies the weak coprimality condition, so
`weakTotient k J 1 = 1`. -/
@[simp, grind =]
lemma weakTotient_one (k : ℕ) (J : Finset ℕ) : weakTotient k J 1 = 1 := by
  simp [weakTotient_def]

/-- Filtered-cardinality characterization of `weakTotient` over `Fin k → ZMod n` when `[NeZero n]`.
-/
lemma weakTotient_eq_card_zmod (k : ℕ) (J : Finset ℕ) {n : ℕ} [NeZero n] :
    weakTotient k J n =
      ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        Nat.Coprime ((symmSystem k J).gcd fun f ↦
          (f.eval₂ (Int.castRingHom (ZMod n)) x).val) n).card := by
  rw [weakTotient_def, MvPolynomial.sysWeakTotient_eq_card_zmod]

/-- The strong generalized Euler totient $\phi_J(n)$ for the elementary symmetric system
$\{e_j : j \in J\}$ in $k$ variables, guarded to $0$ at $n = 0$. -/
noncomputable def strongTotient (k : ℕ) (J : Finset ℕ) (n : ℕ) : ℕ :=
  MvPolynomial.sysStrongTotient (symmSystem k J) n

/-- Definitional unfolding of `strongTotient`. -/
lemma strongTotient_def (k : ℕ) (J : Finset ℕ) (n : ℕ) :
    strongTotient k J n = MvPolynomial.sysStrongTotient (symmSystem k J) n := rfl

/-- At modulus $n = 0$, `strongTotient` vanishes by convention. -/
@[simp, grind =]
lemma strongTotient_zero (k : ℕ) (J : Finset ℕ) : strongTotient k J 0 = 0 := by
  simp [strongTotient_def]

/-- At modulus $n = 1$, every tuple satisfies the strong coprimality condition, so
`strongTotient k J 1 = 1`. -/
@[simp, grind =]
lemma strongTotient_one (k : ℕ) (J : Finset ℕ) : strongTotient k J 1 = 1 := by
  simp [strongTotient_def]

/-- Filtered-cardinality characterization of `strongTotient` over `Fin k → ZMod n` when
`[NeZero n]`, expressed directly via the indices `l ∈ J`. -/
lemma strongTotient_eq_card_zmod (k : ℕ) (J : Finset ℕ) {n : ℕ} [NeZero n] :
    strongTotient k J n =
      ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        ∀ l ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod n)) x).val n).card := by
  rw [strongTotient_def, MvPolynomial.sysStrongTotient_eq_card_zmod]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  simp [symmSystem_def]

/-- Simultaneous modular root count $N_k(J, r)$ of $\{e_l(x) \equiv 0 \pmod r : l \in J\}$
over $\mathbb{Z}/r\mathbb{Z}$, guarded to $0$ at $r = 0$. -/
noncomputable def esymmZeroCount (k : ℕ) (J : Finset ℕ) (r : ℕ) : ℕ :=
  MvPolynomial.sysZeroCount (symmSystem k J) r

/-- Definitional unfolding of `esymmZeroCount`. -/
lemma esymmZeroCount_def (k : ℕ) (J : Finset ℕ) (r : ℕ) :
    esymmZeroCount k J r = MvPolynomial.sysZeroCount (symmSystem k J) r := rfl

/-- At modulus $r = 0$, `esymmZeroCount` vanishes by convention. -/
@[simp, grind =]
lemma esymmZeroCount_zero (k : ℕ) (J : Finset ℕ) : esymmZeroCount k J 0 = 0 := by
  simp [esymmZeroCount_def]

/-- At modulus $r = 1$, every polynomial system has $1$ simultaneous root in
$\mathrm{Fin}\, k \to \mathbb{Z}/1\mathbb{Z}$. -/
@[simp, grind =]
lemma esymmZeroCount_one (k : ℕ) (J : Finset ℕ) : esymmZeroCount k J 1 = 1 := by
  simp [esymmZeroCount_def]

/-- Filtered-cardinality characterization of `esymmZeroCount` over `Fin k → ZMod r` when
`[NeZero r]`, quantified directly over `l ∈ J`. -/
lemma esymmZeroCount_eq_card_zmod (k : ℕ) (J : Finset ℕ) {r : ℕ} [NeZero r] :
    esymmZeroCount k J r =
      ((Finset.univ : Finset (Fin k → ZMod r)).filter fun x ↦
        ∀ l ∈ J,
          (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod r)) x = 0).card := by
  rw [esymmZeroCount_def, MvPolynomial.sysZeroCount_eq_card_zmod]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  simp [symmSystem_def]

/-- Union modular root count $\widetilde{N}_k(J, r)$ of tuples satisfying
$e_l(x) \equiv 0 \pmod r$ for at least one $l \in J$, guarded to $0$ at $r = 0$. -/
noncomputable def esymmUnionCount (k : ℕ) (J : Finset ℕ) (r : ℕ) : ℕ :=
  MvPolynomial.sysUnionRootCount (symmSystem k J) r

/-- Definitional unfolding of `esymmUnionCount`. -/
lemma esymmUnionCount_def (k : ℕ) (J : Finset ℕ) (r : ℕ) :
    esymmUnionCount k J r = MvPolynomial.sysUnionRootCount (symmSystem k J) r := rfl

/-- At modulus $r = 0$, `esymmUnionCount` vanishes by convention. -/
@[simp, grind =]
lemma esymmUnionCount_zero (k : ℕ) (J : Finset ℕ) : esymmUnionCount k J 0 = 0 := by
  simp [esymmUnionCount_def]

/-- At modulus $r = 1$, a nonempty index set $J$ gives `esymmUnionCount k J 1 = 1`. -/
@[simp, grind =]
lemma esymmUnionCount_one_of_nonempty (k : ℕ) {J : Finset ℕ} (hJ : J.Nonempty) :
    esymmUnionCount k J 1 = 1 := by
  rw [esymmUnionCount_def, symmSystem_def,
    MvPolynomial.sysUnionRootCount_one_of_nonempty (hJ.image _)]

/-- For the empty index set $J = \emptyset$, `esymmUnionCount k ∅ r = 0` for all $r$. -/
@[simp, grind =]
lemma esymmUnionCount_empty (k r : ℕ) : esymmUnionCount k ∅ r = 0 := by
  simp [esymmUnionCount_def]

/-- Filtered-cardinality characterization of `esymmUnionCount` over `Fin k → ZMod r` when
`[NeZero r]`, quantified directly over `l ∈ J`. -/
lemma esymmUnionCount_eq_card_zmod (k : ℕ) (J : Finset ℕ) {r : ℕ} [NeZero r] :
    esymmUnionCount k J r =
      ((Finset.univ : Finset (Fin k → ZMod r)).filter fun x ↦
        ∃ l ∈ J,
          (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod r)) x = 0).card := by
  rw [esymmUnionCount_def, MvPolynomial.sysUnionRootCount_eq_card_zmod]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  simp [symmSystem_def]

/-! ### Mod-4 Roots-of-Unity Filters for Binomial Coefficients -/

private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul]
  have hI4 : Complex.I ^ 4 = 1 := by norm_num [Complex.I_sq]
  rw [hI4, one_pow, one_mul]

private lemma mod4_indicator (j a : ℕ) (ha : a < 4) :
    ∑ r ∈ Finset.range 4, (Complex.I ^ j * (-Complex.I) ^ a) ^ r =
      if j % 4 = a then (4 : ℂ) else 0 := by
  have hjpow : Complex.I ^ j = Complex.I ^ (j % 4) := complex_I_pow_mod_four j
  rw [hjpow]
  have hm : j % 4 < 4 := Nat.mod_lt j (by decide)
  interval_cases hjm : j % 4 <;> interval_cases a <;>
    simp [Finset.sum_range_succ, pow_zero, pow_one] <;>
    norm_num [Complex.I_sq, pow_three]

private lemma one_add_I_pow (k : ℕ) :
    (1 + Complex.I) ^ k =
      ((√2 ^ k * Real.cos (k * Real.pi / 4) : ℝ) : ℂ) +
        ((√2 ^ k * Real.sin (k * Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
  have h1 : (1 + Complex.I : ℂ) = (√2 : ℂ) *
      (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (√2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_add, ← mul_assoc, mul_div_assoc',
      ← sq, hsq, div_self (by norm_num), one_mul]
  rw [h1, mul_pow, Complex.cos_add_sin_mul_I_pow]
  have harg : (k : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) = ((k * Real.pi / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
  push_cast
  ring

private lemma one_sub_I_pow (k : ℕ) :
    (1 - Complex.I) ^ k =
      ((√2 ^ k * Real.cos (k * Real.pi / 4) : ℝ) : ℂ) -
        ((√2 ^ k * Real.sin (k * Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
  have h1 : (1 - Complex.I : ℂ) = (√2 : ℂ) *
      (Complex.cos ((-Real.pi / 4 : ℝ) : ℂ) +
        Complex.sin ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (√2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    push_cast
    ring_nf
    rw [hsq]
    ring
  rw [h1, mul_pow, Complex.cos_add_sin_mul_I_pow]
  have harg : (k : ℂ) * ((-Real.pi / 4 : ℝ) : ℂ) = -((k * Real.pi / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_pow]
  push_cast
  ring

private lemma binom_mod4_complex_filter (k a : ℕ) (ha : a < 4) :
    (4 : ℂ) * ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = a), (k.choose j : ℂ) =
      (2 : ℂ) ^ k + (-Complex.I) ^ a * (1 + Complex.I) ^ k +
        (-1 : ℂ) ^ a * (0 : ℂ) ^ k + Complex.I ^ a * (1 - Complex.I) ^ k := by
  have hLHS :
      (4 : ℂ) * ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = a), (k.choose j : ℂ) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * if j % 4 = a then (4 : ℂ) else 0 := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hLHS]
  simp_rw [← mod4_indicator _ a ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (r : ℕ) :
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (Complex.I ^ j * (-Complex.I) ^ a) ^ r =
        ((-Complex.I) ^ a) ^ r * (1 + Complex.I ^ r) ^ k := by
    have hpow : (Complex.I ^ r + 1 : ℂ) ^ k =
        ∑ j ∈ Finset.range (k + 1), (Complex.I ^ r) ^ j * (1 : ℂ) ^ (k - j) * (k.choose j : ℂ) :=
      add_pow (Complex.I ^ r) 1 k
    rw [add_comm (Complex.I ^ r) 1] at hpow
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm j r]
    ring
  simp_rw [hinner]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hr0 : ((-Complex.I) ^ a) ^ 0 * (1 + Complex.I ^ 0) ^ k = (2 : ℂ) ^ k := by
    norm_num
  have hr1 : ((-Complex.I) ^ a) ^ 1 * (1 + Complex.I ^ 1) ^ k =
      (-Complex.I) ^ a * (1 + Complex.I) ^ k := by
    simp
  have hr2 : ((-Complex.I) ^ a) ^ 2 * (1 + Complex.I ^ 2) ^ k =
      (-1 : ℂ) ^ a * (0 : ℂ) ^ k := by
    rw [← pow_mul, mul_comm a 2, pow_mul, Complex.I_sq, add_neg_cancel]
    norm_num [Complex.I_sq]
  have hr3 : ((-Complex.I) ^ a) ^ 3 * (1 + Complex.I ^ 3) ^ k =
      Complex.I ^ a * (1 - Complex.I) ^ k := by
    have h3 : Complex.I ^ (3 : ℕ) = -Complex.I := by norm_num [pow_three, Complex.I_sq]
    have hneg : ((-Complex.I) ^ a) ^ 3 = Complex.I ^ a := by
      rw [← pow_mul, mul_comm a 3, pow_mul]
      have hneg3 : (-Complex.I) ^ 3 = Complex.I := by norm_num [pow_three, Complex.I_sq]
      rw [hneg3]
    rw [h3, hneg, sub_eq_add_neg]
  rw [hr0, hr1, hr2, hr3]

private lemma complex_re_binom_filter (k a : ℕ) :
    ((4 : ℂ) * ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = a), (k.choose j : ℂ)).re =
      4 * ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = a), (k.choose j : ℝ) := by
  have hmul :
      (4 : ℂ) * ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = a), (k.choose j : ℂ) =
        ((4 * ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = a), (k.choose j : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hmul, Complex.ofReal_re]

private lemma ofReal_two_pow (k : ℕ) : ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by
  push_cast; rfl

private lemma ofReal_zero_pow (k : ℕ) : ((0 : ℂ) ^ k) = (((0 : ℝ) ^ k : ℝ) : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk <;> simp [*]

private lemma binom_sum_mod4_zero_all (k : ℕ) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 0), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k + (0 : ℝ) ^ k +
        2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) := by
  have hcomplex := congrArg Complex.re (binom_mod4_complex_filter k 0 (by decide))
  rw [complex_re_binom_filter, pow_zero, pow_zero, pow_zero, one_mul, one_mul, one_mul,
    one_add_I_pow, one_sub_I_pow, ofReal_two_pow, ofReal_zero_pow] at hcomplex
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero] at hcomplex
  linarith

private lemma binom_sum_mod4_one_all (k : ℕ) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 1), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k - (0 : ℝ) ^ k +
        2 * (√2) ^ k * Real.sin (k * Real.pi / 4)) := by
  have hcomplex := congrArg Complex.re (binom_mod4_complex_filter k 1 (by decide))
  rw [complex_re_binom_filter, pow_one, pow_one, pow_one, one_add_I_pow, one_sub_I_pow,
    ofReal_two_pow, ofReal_zero_pow] at hcomplex
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.neg_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
    sub_zero, zero_sub, neg_mul] at hcomplex
  linarith

private lemma binom_sum_mod4_two_all (k : ℕ) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 2), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k + (0 : ℝ) ^ k -
        2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) := by
  have hcomplex := congrArg Complex.re (binom_mod4_complex_filter k 2 (by decide))
  have hnI2 : (-Complex.I) ^ (2 : ℕ) = -1 := by norm_num [Complex.I_sq]
  have hI2 : Complex.I ^ (2 : ℕ) = -1 := Complex.I_sq
  have hm12 : (-1 : ℂ) ^ (2 : ℕ) = 1 := by norm_num
  rw [complex_re_binom_filter, hnI2, hI2, hm12, one_mul, one_add_I_pow, one_sub_I_pow,
    ofReal_two_pow, ofReal_zero_pow] at hcomplex
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, neg_mul] at hcomplex
  linarith

private lemma binom_sum_mod4_three_all (k : ℕ) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 3), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k - (0 : ℝ) ^ k -
        2 * (√2) ^ k * Real.sin (k * Real.pi / 4)) := by
  have hcomplex := congrArg Complex.re (binom_mod4_complex_filter k 3 (by decide))
  have hnI3 : (-Complex.I) ^ (3 : ℕ) = Complex.I := by norm_num [pow_three, Complex.I_sq]
  have hI3 : Complex.I ^ (3 : ℕ) = -Complex.I := by norm_num [pow_three, Complex.I_sq]
  have hm13 : (-1 : ℂ) ^ (3 : ℕ) = -1 := by norm_num
  rw [complex_re_binom_filter, hnI3, hI3, hm13, one_add_I_pow, one_sub_I_pow,
    ofReal_two_pow, ofReal_zero_pow] at hcomplex
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.neg_re, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
    sub_zero, zero_sub, neg_neg, neg_mul] at hcomplex
  linarith

/-- Mod-4 roots-of-unity filter for $\sum_{j \equiv 0 \pmod 4} \binom{k}{j}$ when $k > 0$. -/
theorem binom_sum_mod4_zero {k : ℕ} (hk : 0 < k) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 0), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k + 2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) := by
  rw [binom_sum_mod4_zero_all, zero_pow hk.ne', add_zero]

/-- Mod-4 roots-of-unity filter for $\sum_{j \equiv 1 \pmod 4} \binom{k}{j}$ when $k > 0$. -/
theorem binom_sum_mod4_one {k : ℕ} (hk : 0 < k) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 1), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k + 2 * (√2) ^ k * Real.sin (k * Real.pi / 4)) := by
  rw [binom_sum_mod4_one_all, zero_pow hk.ne', sub_zero]

/-- Mod-4 roots-of-unity filter for $\sum_{j \equiv 2 \pmod 4} \binom{k}{j}$ when $k > 0$. -/
theorem binom_sum_mod4_two {k : ℕ} (hk : 0 < k) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 2), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k - 2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) := by
  rw [binom_sum_mod4_two_all, zero_pow hk.ne', add_zero]

/-- Mod-4 roots-of-unity filter for $\sum_{j \equiv 3 \pmod 4} \binom{k}{j}$ when $k > 0$. -/
theorem binom_sum_mod4_three {k : ℕ} (hk : 0 < k) :
    ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 3), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k - 2 * (√2) ^ k * Real.sin (k * Real.pi / 4)) := by
  rw [binom_sum_mod4_three_all, zero_pow hk.ne', sub_zero]

/-- Combined $\{0, 1\} \bmod 4$ binomial filter, valid unconditionally for all $k \in \mathbb{N}$:
$\sum_{j \equiv 0, 1 \pmod 4} \binom{k}{j} = \frac{1}{4}(2^{k+1} +
2(\sqrt{2})^{k+1}\cos(\frac{\pi}{4} - \frac{k\pi}{4}))$. -/
theorem binom_sum_mod4_zero_or_one (k : ℕ) :
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ j % 4 = 0 ∨ j % 4 = 1), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) +
        2 * (√2) ^ (k + 1) * Real.cos (Real.pi / 4 - k * Real.pi / 4)) := by
  have hdisj : Disjoint
      ((Finset.range (k + 1)).filter (· % 4 = 0))
      ((Finset.range (k + 1)).filter (· % 4 = 1)) := by
    rw [Finset.disjoint_filter]
    intro j _ h0 h1
    omega
  have hunion :
      (Finset.range (k + 1)).filter (fun j ↦ j % 4 = 0 ∨ j % 4 = 1) =
        (Finset.range (k + 1)).filter (· % 4 = 0) ∪
          (Finset.range (k + 1)).filter (· % 4 = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hunion, Finset.sum_union hdisj, binom_sum_mod4_zero_all, binom_sum_mod4_one_all]
  have htrig : Real.cos (Real.pi / 4 - k * Real.pi / 4) =
      (√2 / 2) * (Real.cos (k * Real.pi / 4) + Real.sin (k * Real.pi / 4)) := by
    have hsub_arg : Real.pi / 4 - k * Real.pi / 4 = Real.pi / 4 - (k * Real.pi / 4) := rfl
    rw [hsub_arg, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [htrig, pow_succ (2 : ℝ) k, pow_succ √2 k]
  calc
    (1 / 4 : ℝ) * ((2 : ℝ) ^ k + (0 : ℝ) ^ k + 2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) +
        (1 / 4 : ℝ) * ((2 : ℝ) ^ k - (0 : ℝ) ^ k + 2 * (√2) ^ k * Real.sin (k * Real.pi / 4))
      = (1 / 4 : ℝ) * ((2 : ℝ) ^ k * 2 +
          2 * (√2) ^ k * (Real.cos (k * Real.pi / 4) + Real.sin (k * Real.pi / 4))) := by ring
    _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ k * 2 +
          2 * ((√2) ^ k * (√2 * (√2 / 2))) *
            (Real.cos (k * Real.pi / 4) + Real.sin (k * Real.pi / 4))) := by
        rw [show √2 * (√2 / 2) = (1 : ℝ) by linarith [hsq], mul_one]
    _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ k * 2 +
          2 * ((√2) ^ k * √2) *
            (√2 / 2 * (Real.cos (k * Real.pi / 4) + Real.sin (k * Real.pi / 4)))) := by ring

/-- Mod-4 binomial filter for $j \not\equiv 3 \pmod 4$ when $k > 0$:
$\sum_{j \not\equiv 3 \pmod 4} \binom{k}{j} = \frac{1}{4}(3 \cdot 2^k +
2(\sqrt{2})^k\sin(\frac{k\pi}{4}))$. -/
theorem binom_sum_ne_mod4_three {k : ℕ} (hk : 0 < k) :
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ j % 4 ≠ 3), (k.choose j : ℝ) =
      (1 / 4 : ℝ) * (3 * (2 : ℝ) ^ k + 2 * (√2) ^ k * Real.sin (k * Real.pi / 4)) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun j ↦ j % 4 = 3)
    (fun j ↦ (k.choose j : ℝ))
  have htot : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [htot] at hpart
  have hsum3 := binom_sum_mod4_three hk
  simp only [ne_eq]
  linarith

/-! ### Binary Evaluation Over $\mathbb{F}_2$ and Lucas's Bitwise Characterization -/

/-- Evaluating the $l$-th elementary symmetric polynomial $e_l$ at $x : \mathrm{Fin}\, k \to
\mathbb{Z}/2\mathbb{Z}$ gives $\binom{j}{l} \bmod 2$, where $j = \#\{i : x_i = 1\}$. -/
theorem esymm_eval₂_zmod_two (k l : ℕ) (x : Fin k → ZMod 2) :
    (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod 2)) x =
      (((Finset.univ.filter fun i : Fin k ↦ x i = 1).card.choose l : ℕ) : ZMod 2) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ x i = 1
  rw [MvPolynomial.esymm, MvPolynomial.eval₂_sum]
  have hterm (t : Finset (Fin k)) :
      (∏ i ∈ t, MvPolynomial.X i).eval₂ (Int.castRingHom (ZMod 2)) x =
        if t ⊆ S then (1 : ZMod 2) else 0 := by
    rw [MvPolynomial.eval₂_prod]
    simp only [MvPolynomial.eval₂_X]
    split_ifs with hsub
    · exact Finset.prod_eq_one fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2
    · obtain ⟨i, hit, hiS⟩ := Finset.not_subset.mp hsub
      have hne : x i ≠ 1 := fun h1 ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      have hlt : (x i).val < 2 := ZMod.val_lt (x i)
      have hzero : x i = 0 := by
        rcases Nat.lt_succ_iff.mp hlt with hle
        interval_cases hv : (x i).val
        · rw [← ZMod.natCast_zmod_val (x i), hv]; rfl
        · exfalso; apply hne; rw [← ZMod.natCast_zmod_val (x i), hv]; rfl
      exact Finset.prod_eq_zero hit hzero
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hfilt :
      (Finset.powersetCard l (Finset.univ : Finset (Fin k))).filter (fun t ↦ t ⊆ S) =
        Finset.powersetCard l S := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, and_comm]
  rw [hfilt, Finset.card_powersetCard]

private lemma sum_card_fiber_finset (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Finset (Fin k))).filter fun s ↦ P s.card).card =
      ∑ j ∈ (Finset.range (k + 1)).filter P, k.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := (Finset.range (k + 1)).filter P)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjP : P j := (Finset.mem_filter.mp hj).2
    have hfib :
        ((Finset.univ : Finset (Finset (Fin k))).filter (fun s ↦ P s.card)).filter
          (fun s ↦ s.card = j) =
          Finset.powersetCard j (Finset.univ : Finset (Fin k)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hjP, h⟩⟩
    rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hs ⊢
    exact ⟨Nat.lt_succ_of_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin k)), hs⟩

private noncomputable def zmodTwoEquivFinset (k : ℕ) : (Fin k → ZMod 2) ≃ Finset (Fin k) where
  toFun x := Finset.univ.filter fun i ↦ x i = 1
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : (x i).val < 2 := ZMod.val_lt (x i)
    interval_cases hv : (x i).val
    · have hz : x i = 0 := by rw [← ZMod.natCast_zmod_val (x i), hv]; rfl
      simp [hz]
    · have ho : x i = 1 := by rw [← ZMod.natCast_zmod_val (x i), hv]; rfl
      simp [ho]
  right_inv s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · simp [hi]
    · simp [hi]

/-- Reduction of the simultaneous root count $N_k(J, 2)$ over $\mathbb{F}_2$ to a binomial sum
indexed by Hamming weight $j$:
$N_k(J, 2) = \sum_{j = 0,\, \forall l \in J,\, 2 \mid \binom{j}{l}}^k \binom{k}{j}$. -/
theorem esymmZeroCount_two_eq_sum (k : ℕ) (J : Finset ℕ) :
    esymmZeroCount k J 2 =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ ∀ l ∈ J, Even (j.choose l)), k.choose j := by
  classical
  have : NeZero 2 := ⟨by decide⟩
  rw [esymmZeroCount_eq_card_zmod]
  have hcard :
      ((Finset.univ : Finset (Fin k → ZMod 2)).filter fun x ↦
        ∀ l ∈ J, (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod 2)) x = 0).card =
      ((Finset.univ : Finset (Finset (Fin k))).filter fun s ↦
        ∀ l ∈ J, Even (s.card.choose l)).card := by
    refine Finset.card_bij (fun x _ ↦ zmodTwoEquivFinset k x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ (zmodTwoEquivFinset k).injective h) (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro l hl
      have hxl := hx l hl
      rw [esymm_eval₂_zmod_two, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at hxl
      exact hxl
    · refine ⟨(zmodTwoEquivFinset k).symm s, ?_, (zmodTwoEquivFinset k).apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      intro l hl
      rw [esymm_eval₂_zmod_two, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
      have hcard_eq : (zmodTwoEquivFinset k ((zmodTwoEquivFinset k).symm s)).card = s.card := by
        rw [(zmodTwoEquivFinset k).apply_symm_apply s]
      change Even ((zmodTwoEquivFinset k ((zmodTwoEquivFinset k).symm s)).card.choose l)
      rw [hcard_eq]
      exact hs l hl
  rw [hcard, sum_card_fiber_finset k (fun j ↦ ∀ l ∈ J, Even (j.choose l))]

/-- Reduction of the union root count $\widetilde{N}_k(J, 2)$ over $\mathbb{F}_2$ to a binomial
sum indexed by Hamming weight $j$:
$\widetilde{N}_k(J, 2) = \sum_{j = 0,\, \exists l \in J,\, 2 \mid \binom{j}{l}}^k \binom{k}{j}$. -/
theorem esymmUnionCount_two_eq_sum (k : ℕ) (J : Finset ℕ) :
    esymmUnionCount k J 2 =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ ∃ l ∈ J, Even (j.choose l)), k.choose j := by
  classical
  have : NeZero 2 := ⟨by decide⟩
  rw [esymmUnionCount_eq_card_zmod]
  have hcard :
      ((Finset.univ : Finset (Fin k → ZMod 2)).filter fun x ↦
        ∃ l ∈ J, (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod 2)) x = 0).card =
      ((Finset.univ : Finset (Finset (Fin k))).filter fun s ↦
        ∃ l ∈ J, Even (s.card.choose l)).card := by
    refine Finset.card_bij (fun x _ ↦ zmodTwoEquivFinset k x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ (zmodTwoEquivFinset k).injective h) (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨l, hl, hxl⟩ := hx
      rw [esymm_eval₂_zmod_two, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at hxl
      exact ⟨l, hl, hxl⟩
    · refine ⟨(zmodTwoEquivFinset k).symm s, ?_, (zmodTwoEquivFinset k).apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨l, hl, hse⟩ := hs
      refine ⟨l, hl, ?_⟩
      rw [esymm_eval₂_zmod_two, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
      have hcard_eq : (zmodTwoEquivFinset k ((zmodTwoEquivFinset k).symm s)).card = s.card := by
        rw [(zmodTwoEquivFinset k).apply_symm_apply s]
      change Even ((zmodTwoEquivFinset k ((zmodTwoEquivFinset k).symm s)).card.choose l)
      rwa [hcard_eq]
  rw [hcard, sum_card_fiber_finset k (fun j ↦ ∃ l ∈ J, Even (j.choose l))]

private lemma testBit_eq_true_iff_div_mod (n i : ℕ) :
    n.testBit i = true ↔ n / 2 ^ i % 2 = 1 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_iff_ne, ne_eq]
  have hlt : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private lemma testBit_eq_false_iff_div_mod (n i : ℕ) :
    n.testBit i = false ↔ n / 2 ^ i % 2 = 0 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq]

private lemma two_dvd_prod_iff {α : Type*} (s : Finset α) (f : α → ℕ) :
    (2 ∣ ∏ i ∈ s, f i) ↔ ∃ i ∈ s, 2 ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Nat.prime_two.dvd_mul, ih]
    simp

/-- Lucas's mod-2 bitwise characterization: $\binom{j}{l}$ is even if and only if
$(j \mathbin{\&} l) \neq l$. -/
theorem even_choose_iff_land_ne (j l : ℕ) : Even (j.choose l) ↔ (j &&& l) ≠ l := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a := max j l
  have hj : j < 2 ^ a := lt_of_le_of_lt (le_max_left j l) Nat.lt_two_pow_self
  have hl : l < 2 ^ a := lt_of_le_of_lt (le_max_right j l) Nat.lt_two_pow_self
  have hmod := Choose.choose_modEq_prod_range_choose_nat hj hl
  rw [Nat.ModEq] at hmod
  have hstep1 : Even (j.choose l) ↔
      2 ∣ ∏ i ∈ Finset.range a, (j / 2 ^ i % 2).choose (l / 2 ^ i % 2) := by
    rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
  have hstep2 :
      (2 ∣ ∏ i ∈ Finset.range a, (j / 2 ^ i % 2).choose (l / 2 ^ i % 2)) ↔
        ∃ i ∈ Finset.range a, j.testBit i = false ∧ l.testBit i = true := by
    rw [two_dvd_prod_iff]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    rw [testBit_eq_false_iff_div_mod, testBit_eq_true_iff_div_mod]
    have hj_lt : j / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hl_lt : l / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases hji : j / 2 ^ i % 2 <;> interval_cases hli : l / 2 ^ i % 2 <;> decide
  have hstep3 :
      (∃ i ∈ Finset.range a, j.testBit i = false ∧ l.testBit i = true) ↔
        ∃ i : ℕ, j.testBit i = false ∧ l.testBit i = true := by
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hj0, hl1⟩
      refine ⟨i, Finset.mem_range.mpr ?_, hj0, hl1⟩
      by_contra hge
      rw [not_lt] at hge
      have hli : l < 2 ^ i := lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit_eq_false_of_lt hli] at hl1
      cases hl1
  have hstep4 :
      (∃ i : ℕ, j.testBit i = false ∧ l.testBit i = true) ↔ (j &&& l) ≠ l := by
    rw [← not_iff_not, not_not, not_exists]
    constructor
    · intro h
      refine Nat.eq_of_testBit_eq fun i ↦ ?_
      rw [Nat.testBit_land]
      specialize h i
      cases hji : j.testBit i <;> cases hli : l.testBit i <;> simp_all
    · intro h i
      have hi := congrArg (fun n ↦ n.testBit i) h
      rw [Nat.testBit_land] at hi
      cases hji : j.testBit i <;> cases hli : l.testBit i <;> simp_all
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Lucas bitwise formula for the singleton elementary symmetric root count modulo $2$:
$N_k(\{l\}, 2) = \sum_{j = 0,\, (j \mathbin{\&} l) \neq l}^k \binom{k}{j}$. -/
theorem esymmZeroCount_singleton_two_eq_sum_land (k l : ℕ) :
    esymmZeroCount k {l} 2 =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ (j &&& l) ≠ l), k.choose j := by
  rw [esymmZeroCount_two_eq_sum]
  refine Finset.sum_congr (Finset.filter_congr fun j _ ↦ ?_) fun _ _ ↦ rfl
  simp [even_choose_iff_land_ne]

/-! ### Explicit Mod-2 Root Counts and Strong Totient at Powers of Two -/

private lemma even_choose_two_iff (j : ℕ) : Even (j.choose 2) ↔ j % 4 = 0 ∨ j % 4 = 1 := by
  rw [even_choose_iff_land_ne, show (2 : ℕ) = 2 ^ 1 from rfl, Nat.and_two_pow]
  have hne : ((j.testBit 1).toNat * 2 ^ 1 ≠ 2 ^ 1) ↔ j.testBit 1 = false := by
    cases j.testBit 1 <;> simp
  rw [hne, testBit_eq_false_iff_div_mod, pow_one]
  omega

private lemma land_three_eq_mod_four (j : ℕ) : j &&& 3 = j % 4 := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_land]
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · have h30 : (3 : ℕ).testBit 0 = true := by decide
      rw [h30, Bool.and_true]
      refine Bool.eq_iff_iff.mpr ?_
      rw [testBit_eq_true_iff_div_mod, testBit_eq_true_iff_div_mod, pow_zero, Nat.div_one,
        Nat.div_one]
      omega
    · have h31 : (3 : ℕ).testBit 1 = true := by decide
      rw [h31, Bool.and_true]
      refine Bool.eq_iff_iff.mpr ?_
      rw [testBit_eq_true_iff_div_mod, testBit_eq_true_iff_div_mod, pow_one]
      omega
  · have h34 : (3 : ℕ) < 2 ^ 2 := by decide
    have h3 : (3 : ℕ) < 2 ^ i := lt_of_lt_of_le h34 (Nat.pow_le_pow_right (by decide) hi)
    have hmod4 : j % 4 < 2 ^ 2 := Nat.mod_lt j (by decide)
    have hm : j % 4 < 2 ^ i := lt_of_lt_of_le hmod4 (Nat.pow_le_pow_right (by decide) hi)
    rw [Nat.testBit_eq_false_of_lt h3, Nat.testBit_eq_false_of_lt hm, Bool.and_false]

private lemma even_choose_three_iff (j : ℕ) : Even (j.choose 3) ↔ j % 4 ≠ 3 := by
  rw [even_choose_iff_land_ne, land_three_eq_mod_four]

private lemma even_choose_one_iff (j : ℕ) : Even (j.choose 1) ↔ j % 2 = 0 := by
  rw [Nat.choose_one_right, Nat.even_iff]

/-- Natural-number binomial-sum formula for $N_k(\{2\}, 2)$. -/
theorem esymmZeroCount_two_two_nat (k : ℕ) :
    esymmZeroCount k {2} 2 =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ j % 4 = 0 ∨ j % 4 = 1), k.choose j := by
  rw [esymmZeroCount_two_eq_sum]
  refine Finset.sum_congr (Finset.filter_congr fun j _ ↦ ?_) fun _ _ ↦ rfl
  simp [even_choose_two_iff]

/-- Real closed-form formula for $N_k(\{2\}, 2)$, valid for all $k \in \mathbb{N}$:
$N_k(\{2\}, 2) = \frac{1}{4}(2^{k+1} + 2(\sqrt{2})^{k+1}\cos(\frac{\pi}{4} - \frac{k\pi}{4}))$. -/
theorem esymmZeroCount_two_two (k : ℕ) :
    (esymmZeroCount k {2} 2 : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) +
        2 * (√2) ^ (k + 1) * Real.cos (Real.pi / 4 - k * Real.pi / 4)) := by
  rw [esymmZeroCount_two_two_nat, Nat.cast_sum]
  exact binom_sum_mod4_zero_or_one k

/-- Natural-number binomial-sum formula for $N_k(\{1, 2\}, 2)$. -/
theorem esymmZeroCount_one_two_two_nat (k : ℕ) :
    esymmZeroCount k {1, 2} 2 =
      ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 0), k.choose j := by
  rw [esymmZeroCount_two_eq_sum]
  refine Finset.sum_congr (Finset.filter_congr fun j _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    even_choose_one_iff, even_choose_two_iff]
  omega

/-- Real closed-form formula for $N_k(\{1, 2\}, 2)$ when $k > 0$:
$N_k(\{1, 2\}, 2) = \frac{1}{4}(2^k + 2(\sqrt{2})^k\cos(\frac{k\pi}{4}))$. -/
theorem esymmZeroCount_one_two_two {k : ℕ} (hk : 0 < k) :
    (esymmZeroCount k {1, 2} 2 : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k + 2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) := by
  rw [esymmZeroCount_one_two_two_nat, Nat.cast_sum]
  exact binom_sum_mod4_zero hk

/-- Natural-number binomial-sum formula for $N_k(\{3\}, 2)$. -/
theorem esymmZeroCount_three_two_nat (k : ℕ) :
    esymmZeroCount k {3} 2 =
      ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 ≠ 3), k.choose j := by
  rw [esymmZeroCount_two_eq_sum]
  refine Finset.sum_congr (Finset.filter_congr fun j _ ↦ ?_) fun _ _ ↦ rfl
  simp [even_choose_three_iff]

/-- Real closed-form formula for $N_k(\{3\}, 2)$ when $k > 0$:
$N_k(\{3\}, 2) = \frac{1}{4}(3 \cdot 2^k + 2(\sqrt{2})^k\sin(\frac{k\pi}{4}))$. -/
theorem esymmZeroCount_three_two {k : ℕ} (hk : 0 < k) :
    (esymmZeroCount k {3} 2 : ℝ) =
      (1 / 4 : ℝ) * (3 * (2 : ℝ) ^ k + 2 * (√2) ^ k * Real.sin (k * Real.pi / 4)) := by
  rw [esymmZeroCount_three_two_nat, Nat.cast_sum]
  exact binom_sum_ne_mod4_three hk

private lemma sum_choose_filter_and_lt (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ P j ∧ j < k), k.choose j) =
      (∑ j ∈ (Finset.range (k + 1)).filter P, k.choose j) - if P k then 1 else 0 := by
  have herase :
      (Finset.range (k + 1)).filter (fun j ↦ P j ∧ j < k) =
        ((Finset.range (k + 1)).filter P).erase k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    exact ⟨fun ⟨hj, hP, hlt⟩ ↦ ⟨hlt.ne, hj, hP⟩,
      fun ⟨hne, hj, hP⟩ ↦ ⟨hj, hP, lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne⟩⟩
  rw [herase]
  split_ifs with hPk
  · have hkmem : k ∈ (Finset.range (k + 1)).filter P := by
      simp [hPk]
    have hsum := Finset.add_sum_erase ((Finset.range (k + 1)).filter P) (fun j ↦ k.choose j) hkmem
    rw [Nat.choose_self] at hsum
    exact (Nat.sub_eq_of_eq_add (hsum.symm.trans (add_comm _ _))).symm
  · have hknot : k ∉ (Finset.range (k + 1)).filter P := by
      simp [hPk]
    rw [Finset.erase_eq_of_notMem hknot, Nat.sub_zero]

/-- Exact natural-number relation between $N_k(\{2, k\}, 2)$ and $N_k(\{2\}, 2)$, valid for all
$k \in \mathbb{N}$: the all-ones tuple contributes $1$ precisely when $k \equiv 0, 1 \pmod 4$. -/
theorem esymmZeroCount_two_k_two_nat (k : ℕ) :
    esymmZeroCount k {2, k} 2 =
      esymmZeroCount k {2} 2 - if k % 4 = 0 ∨ k % 4 = 1 then 1 else 0 := by
  rw [esymmZeroCount_two_eq_sum, esymmZeroCount_two_two_nat]
  have hfilt :
      (Finset.range (k + 1)).filter (fun j ↦ ∀ l ∈ ({2, k} : Finset ℕ), Even (j.choose l)) =
        (Finset.range (k + 1)).filter (fun j ↦ (j % 4 = 0 ∨ j % 4 = 1) ∧ j < k) := by
    refine Finset.filter_congr fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      even_choose_two_iff]
    refine and_congr_right fun _ ↦ ?_
    rcases lt_or_eq_of_le hjle with hlt | rfl
    · simp [hlt, Nat.choose_eq_zero_of_lt hlt]
    · simp [Nat.choose_self]
  rw [hfilt, sum_choose_filter_and_lt]

/-- Real closed-form formula for $N_k(\{2, k\}, 2)$, valid for all $k \in \mathbb{N}$. -/
theorem esymmZeroCount_two_k_two (k : ℕ) :
    (esymmZeroCount k {2, k} 2 : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) +
        2 * (√2) ^ (k + 1) * Real.cos (Real.pi / 4 - k * Real.pi / 4)) -
        if k % 4 = 0 ∨ k % 4 = 1 then 1 else 0 := by
  rw [esymmZeroCount_two_k_two_nat]
  have hle : (if k % 4 = 0 ∨ k % 4 = 1 then 1 else 0) ≤ esymmZeroCount k {2} 2 := by
    split_ifs with hk
    · rw [esymmZeroCount_two_two_nat]
      have hkmem : k ∈ (Finset.range (k + 1)).filter (fun j ↦ j % 4 = 0 ∨ j % 4 = 1) := by
        simp [hk]
      calc
        1 = k.choose k := (Nat.choose_self k).symm
        _ ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ j % 4 = 0 ∨ j % 4 = 1), k.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hkmem
    · exact Nat.zero_le _
  rw [Nat.cast_sub hle, esymmZeroCount_two_two]
  split_ifs <;> simp

/-- Exact natural-number relation between $N_k(\{1, 2, k\}, 2)$ and $N_k(\{1, 2\}, 2)$, valid for
all $k \in \mathbb{N}$: the all-ones tuple contributes $1$ precisely when $k \equiv 0 \pmod 4$. -/
theorem esymmZeroCount_one_two_k_two_nat (k : ℕ) :
    esymmZeroCount k {1, 2, k} 2 =
      esymmZeroCount k {1, 2} 2 - if k % 4 = 0 then 1 else 0 := by
  rw [esymmZeroCount_two_eq_sum, esymmZeroCount_one_two_two_nat]
  have hfilt :
      (Finset.range (k + 1)).filter (fun j ↦ ∀ l ∈ ({1, 2, k} : Finset ℕ), Even (j.choose l)) =
        (Finset.range (k + 1)).filter (fun j ↦ j % 4 = 0 ∧ j < k) := by
    refine Finset.filter_congr fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      even_choose_one_iff, even_choose_two_iff]
    constructor
    · rintro ⟨h1, h2, hk⟩
      have h4 : j % 4 = 0 := by omega
      refine ⟨h4, ?_⟩
      by_contra hge
      have hjk : j = k := le_antisymm hjle (not_lt.mp hge)
      subst hjk
      simp [Nat.choose_self] at hk
    · rintro ⟨h4, hlt⟩
      refine ⟨by omega, Or.inl h4, ?_⟩
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hfilt, sum_choose_filter_and_lt]

/-- Real closed-form formula for $N_k(\{1, 2, k\}, 2)$ when $k > 0$. -/
theorem esymmZeroCount_one_two_k_two {k : ℕ} (hk : 0 < k) :
    (esymmZeroCount k {1, 2, k} 2 : ℝ) =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k + 2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) -
        if k % 4 = 0 then 1 else 0 := by
  rw [esymmZeroCount_one_two_k_two_nat]
  have hle : (if k % 4 = 0 then 1 else 0) ≤ esymmZeroCount k {1, 2} 2 := by
    split_ifs with hk4
    · rw [esymmZeroCount_one_two_two_nat]
      have hkmem : k ∈ (Finset.range (k + 1)).filter (· % 4 = 0) := by
        simp [hk4]
      calc
        1 = k.choose k := (Nat.choose_self k).symm
        _ ≤ ∑ j ∈ (Finset.range (k + 1)).filter (· % 4 = 0), k.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hkmem
    · exact Nat.zero_le _
  rw [Nat.cast_sub hle, esymmZeroCount_one_two_two hk]
  split_ifs <;> simp

/-- Real closed-form formula for the union root count $\widetilde{N}_k(\{1, 2\}, 2)$ when $k > 0$:
$\widetilde{N}_k(\{1, 2\}, 2) = \frac{1}{4}(3 \cdot 2^k + 2(\sqrt{2})^k\sin(\frac{k\pi}{4}))$. -/
theorem esymmUnionCount_one_two_two {k : ℕ} (hk : 0 < k) :
    (esymmUnionCount k {1, 2} 2 : ℝ) =
      (1 / 4 : ℝ) * (3 * (2 : ℝ) ^ k + 2 * (√2) ^ k * Real.sin (k * Real.pi / 4)) := by
  rw [esymmUnionCount_two_eq_sum]
  have hfilt :
      (Finset.range (k + 1)).filter (fun j ↦ ∃ l ∈ ({1, 2} : Finset ℕ), Even (j.choose l)) =
        (Finset.range (k + 1)).filter (fun j ↦ j % 4 ≠ 3) := by
    refine Finset.filter_congr fun j _ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      even_choose_one_iff, even_choose_two_iff]
    omega
  rw [hfilt, Nat.cast_sum]
  exact binom_sum_ne_mod4_three hk

/-- Closed-form formula for the strong totient $\phi_{\{1, 2\}}(2^l)$ when $k > 0$ and $l > 0$:
$\phi_{\{1, 2\}}(2^l) = 2^{lk}(\frac{1}{4} - \frac{1}{2(\sqrt{2})^k}\sin(\frac{k\pi}{4}))$. -/
theorem strongTotient_one_two_two_pow {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (strongTotient k {1, 2} (2 ^ l) : ℝ) =
      (2 : ℝ) ^ (l * k) * (1 / 4 - 1 / (2 * (√2) ^ k) * Real.sin (k * Real.pi / 4)) := by
  have hpow := MvPolynomial.sysStrongTotient_prime_pow (symmSystem k {1, 2}) Nat.prime_two hl
  rw [← strongTotient_def, ← esymmUnionCount_def, Fintype.card_fin] at hpow
  have hle : esymmUnionCount k {1, 2} 2 ≤ 2 ^ k := by
    simpa only [esymmUnionCount_def, Fintype.card_fin] using
      MvPolynomial.sysUnionRootCount_le (symmSystem k {1, 2}) 2
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hpow
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat,
    esymmUnionCount_one_two_two hk] at hcast
  have hsq : (2 : ℝ) ^ k = (√2) ^ k * (√2) ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt_ne : (√2 : ℝ) ^ k ≠ 0 := by positivity
  have hl_eq : l - 1 + 1 = l := by omega
  have hexp : (2 : ℝ) ^ ((l - 1) * k) * (2 : ℝ) ^ k = (2 : ℝ) ^ (l * k) := by
    rw [← pow_add, ← add_one_mul, hl_eq]
  rw [hcast]
  calc
    (2 : ℝ) ^ ((l - 1) * k) *
        ((2 : ℝ) ^ k -
          (1 / 4 : ℝ) * (3 * (2 : ℝ) ^ k + 2 * (√2) ^ k * Real.sin (k * Real.pi / 4)))
      = ((2 : ℝ) ^ ((l - 1) * k) * (2 : ℝ) ^ k) *
          (1 / 4 - (√2) ^ k / (2 * (2 : ℝ) ^ k) * Real.sin (k * Real.pi / 4)) := by
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
        ring
    _ = (2 : ℝ) ^ (l * k) * (1 / 4 - 1 / (2 * (√2) ^ k) * Real.sin (k * Real.pi / 4)) := by
        rw [hexp]
        congr 2
        rw [hsq]
        field_simp

end

end Papers.arxiv_2511_19502

module

/-
Source paper attribution (adapted work):
- Title: Small composite numbers in orbits of linear maps
- Author: Jose Reyes
- Source: arXiv:2508.18305 (v1), https://arxiv.org/abs/2508.18305v1
- Copyright: Copyright © 2025 Jose Reyes (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement
  by the author or licensor.
-/

public import Papers.arxiv_2508_18305.Defs
public import Papers.arxiv_2508_18305.OrbitSequence

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Eventual Linear Bound on Rooted Cunningham Chain Lengths

For coprime positive integers $a, b$ with $a > 1$ and the affine linear map $f(z) = a z + b$, this
module establishes the general eventual bound $\ell(z) < z$ on the length of the rooted Cunningham
chain $\{f(z), f^2(z), \dots, f^{\ell(z)}(z)\}$ for all sufficiently large positive integers $z$,
without requiring $z$ to be coprime to $a$. All declarations are isolated inside
`namespace Papers.arxiv_2508_18305`.

Specifically, we prove the rational backward-orbit identity $f^n(s_n / a^n) = z$ and the modular
reduction $f^m(z) \equiv b \sum_{j = 0}^{m + n - 1} a^j \pmod{d}$ for divisors $d \mid s_n$,
construct explicit composite forward iterates from prime divisors $p \mid s_i$ with $p \nmid a$ via
residue-class shifts modulo $p$ (when $p \mid a - 1$) and modulo $p - 1$ using Fermat's little
theorem (when $p \nmid a - 1$), deduce $\ell(z) < p < z$ for every $z$ strictly above
`Nat.cunninghamThreshold a b`, derive the existential eventual length bounds on $\mathbb{N}$ and
$\mathbb{Z}$, and formalize the worked example $f(z) = 2 z + 3$ at root $z = 32 = 2^5$, where
$\gcd(32, 2) \ne 1$, $32 > 21$, $11 \mid f^7(32) = 4477$, and the tight rooted Cunningham chain is
$\{67, 137, 277, 557, 1117, 2237\}$ of length $6$.

## Main declarations (inside `Papers.arxiv_2508_18305`)

- `Rat.iterate_affineLinearMap_orbitDiffSeq_div_pow`,
  `Int.iterate_affineLinearMap_modEq_of_dvd_orbitDiffSeq`: rational preimage identity
  $f^n(s_n / a^n) = z$ and congruence of forward iterates modulo divisors of $s_n$.
- `Nat.exists_isComposite_iterate_le_prime_of_dvd_orbitDiffSeq_of_dvd_sub_one`,
  `Nat.exists_isComposite_iterate_le_pred_prime_of_dvd_orbitDiffSeq_of_not_dvd`,
  `Nat.isRootedCunninghamChain_and_lt_prime_of_dvd_orbitDiffSeq`: Case 1 ($p \mid a - 1$) and
  Case 2 ($p \nmid a$ and $p \nmid a - 1$) composite-iterate constructions and the sharp prime
  divisor bound $\ell(z) < p$.
- `Nat.isRootedCunninghamChain_and_lt_of_cunninghamThreshold_lt`,
  `Nat.rootedCunninghamLength_lt_of_cunninghamThreshold_lt`,
  `Nat.exists_rootedCunninghamLength_lt`, `Nat.exists_isRootedCunninghamChain_and_lt`,
  `Nat.exists_existsUnique_isRootedCunninghamChain_lt`, `Int.exists_rootedCunninghamLength_lt`,
  `Int.exists_isRootedCunninghamChain_and_lt`: explicit threshold bound for $z > M$ and eventual
  linear length bounds on $\mathbb{N}$ and $\mathbb{Z}$.
- `Nat.cunninghamThreshold_two_three_lt_32`,
  `Nat.not_coprime_32_two_and_cunninghamThreshold_lt`, `Nat.iterate_affineLinearMap_2_3_32_7`,
  `Nat.eleven_dvd_iterate_affineLinearMap_2_3_32_7`,
  `Nat.isComposite_iterate_affineLinearMap_2_3_32_7`, `Nat.isRootedCunninghamChain_2_3_32_6`,
  `Nat.rootedCunninghamLength_2_3_32`: worked example and joint non-vacuity witness for
  $f(z) = 2 z + 3$ at root $z = 32$.

## Source correspondence

Cites Jose Reyes, *Small composite numbers in orbits of linear maps*, `arXiv:2508.18305v1`
(`main.tex`, Theorem `\ref{Yay}` and Section 3 `\label{Yaysection}`):

- Section 3 (`Yaysection`, backward-orbit rational preimage $f^{-n}(z) = s_n / a^n$ and modular
  congruence modulo divisors of $s_n$): `Rat.iterate_affineLinearMap_orbitDiffSeq_div_pow`,
  `Int.iterate_affineLinearMap_modEq_of_dvd_orbitDiffSeq`.
- Section 3 (`Yaysection`, Case 1 and Case 2 composite-iterate constructions from prime divisors of
  $s_i$): `Nat.exists_isComposite_iterate_le_prime_of_dvd_orbitDiffSeq_of_dvd_sub_one`,
  `Nat.exists_isComposite_iterate_le_pred_prime_of_dvd_orbitDiffSeq_of_not_dvd`,
  `Nat.isRootedCunninghamChain_and_lt_prime_of_dvd_orbitDiffSeq`.
- Theorem `\label{Yay}` and Section 3 (`Yaysection`, explicit threshold $M = \sum_{j = 0}^{k + 1}
  a^j b$ and eventual bound $\ell(z) < z$):
  `Nat.isRootedCunninghamChain_and_lt_of_cunninghamThreshold_lt`,
  `Nat.rootedCunninghamLength_lt_of_cunninghamThreshold_lt`,
  `Nat.exists_rootedCunninghamLength_lt`, `Nat.exists_isRootedCunninghamChain_and_lt`,
  `Nat.exists_existsUnique_isRootedCunninghamChain_lt`, `Int.exists_rootedCunninghamLength_lt`,
  `Int.exists_isRootedCunninghamChain_and_lt`.
- Section 3 (`Yaysection`, worked example $f(z) = 2 z + 3$ with root $z = 32$):
  `Nat.cunninghamThreshold_two_three_lt_32`,
  `Nat.not_coprime_32_two_and_cunninghamThreshold_lt`, `Nat.iterate_affineLinearMap_2_3_32_7`,
  `Nat.eleven_dvd_iterate_affineLinearMap_2_3_32_7`,
  `Nat.isComposite_iterate_affineLinearMap_2_3_32_7`, `Nat.isRootedCunninghamChain_2_3_32_6`,
  `Nat.rootedCunninghamLength_2_3_32`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_18305

open PaperLib

/-! ### 1. Backward-Orbit Rational Identity and Modular Congruence -/

namespace Rat

/-- Iterating the rational affine map `x ↦ a * x + b` `n` times on the backward-orbit fraction
`s_n / a ^ n` recovers `z` whenever `a ≠ 0`, expressing `f⁻ⁿ(z) = s_n / a ^ n`. -/
theorem iterate_affineLinearMap_orbitDiffSeq_div_pow {a : ℤ} (ha : a ≠ 0) (b z : ℤ) (n : ℕ) :
    (fun x : ℚ ↦ (a : ℚ) * x + (b : ℚ))^[n] ((Int.orbitDiffSeq a b z n : ℚ) / (a : ℚ) ^ n) =
      (z : ℚ) := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hstep :
        (a : ℚ) * ((Int.orbitDiffSeq a b z (n + 1) : ℚ) / (a : ℚ) ^ (n + 1)) + (b : ℚ) =
          (Int.orbitDiffSeq a b z n : ℚ) / (a : ℚ) ^ n := by
      have hanQ : (a : ℚ) ^ n ≠ 0 := pow_ne_zero n haQ
      rw [Int.orbitDiffSeq_succ, Int.cast_sub, Int.cast_mul, Int.cast_pow, pow_succ']
      rw [eq_div_iff hanQ]
      calc ((a : ℚ) * (((Int.orbitDiffSeq a b z n : ℚ) - (a : ℚ) ^ n * (b : ℚ)) /
              ((a : ℚ) * (a : ℚ) ^ n)) + (b : ℚ)) * (a : ℚ) ^ n
          = (a : ℚ) * (a : ℚ) ^ n *
              (((Int.orbitDiffSeq a b z n : ℚ) - (a : ℚ) ^ n * (b : ℚ)) /
                ((a : ℚ) * (a : ℚ) ^ n)) +
              (b : ℚ) * (a : ℚ) ^ n := by ring
        _ = ((Int.orbitDiffSeq a b z n : ℚ) - (a : ℚ) ^ n * (b : ℚ)) +
              (b : ℚ) * (a : ℚ) ^ n := by
          rw [mul_div_cancel₀ _ (mul_ne_zero haQ hanQ)]
        _ = (Int.orbitDiffSeq a b z n : ℚ) := by ring
    rw [hstep, ih]

end Rat

namespace Int

/-- Whenever `d` divides the `n`-th backward-orbit numerator `Int.orbitDiffSeq a b z n`, the `m`-th
forward iterate `(Int.affineLinearMap a b)^[m] z` is congruent modulo `d` to
`b * ∑ j ∈ Finset.range (m + n), a ^ j`. -/
theorem iterate_affineLinearMap_modEq_of_dvd_orbitDiffSeq {a b z d : ℤ} {m n : ℕ}
    (hd : d ∣ Int.orbitDiffSeq a b z n) :
    (Int.affineLinearMap a b)^[m] z ≡ b * ∑ j ∈ Finset.range (m + n), a ^ j [ZMOD d] := by
  have hsum :
      ∑ j ∈ Finset.range (m + n), a ^ j * b = b * ∑ j ∈ Finset.range (m + n), a ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (a ^ j) b
  have hdiff :
      (Int.affineLinearMap a b)^[m] z - b * ∑ j ∈ Finset.range (m + n), a ^ j =
        a ^ m * Int.orbitDiffSeq a b z n := by
    rw [Int.iterate_affineLinearMap, Int.pow_mul_add_sum_eq_pow_mul_orbitDiffSeq_add_sum a b z m n,
      hsum]
    ring
  exact (Int.modEq_iff_dvd.mpr (hdiff ▸ _root_.dvd_mul_of_dvd_right hd (a ^ m))).symm

end Int

/-! ### 2. Composite-Iterate Construction from Prime Divisors of `s_i` -/

namespace Nat

private lemma sub_mod_bounds_and_dvd (i : ℕ) {m : ℕ} (hm : 0 < m) :
    1 ≤ m - i % m ∧ m - i % m ≤ m ∧ m ∣ (m - i % m) + i := by
  have hlt : i % m < m := Nat.mod_lt i hm
  refine ⟨by omega, by omega, i / m + 1, ?_⟩
  have hdiv : m * (i / m) + i % m = i := Nat.div_add_mod i m
  calc (m - i % m) + i = (m - i % m) + (m * (i / m) + i % m) := by rw [hdiv]
    _ = m * (i / m) + ((m - i % m) + i % m) := by ring
    _ = m * (i / m) + m := by rw [Nat.sub_add_cancel (by omega)]
    _ = m * (i / m + 1) := by ring

private lemma sum_pow_modEq_natCast_of_modEq_one {a d : ℤ} (ha : a ≡ 1 [ZMOD d]) (k : ℕ) :
    ∑ j ∈ Finset.range k, a ^ j ≡ (k : ℤ) [ZMOD d] := by
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    exact ih.add ((ha.pow k).trans (by simp [Int.ModEq.refl]))

private lemma isComposite_iterate_of_prime_dvd_orbitDiffSeq {a b z i p r : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hp : p.Prime)
    (hsi_pos : 0 < Int.orbitDiffSeq a b z i) (hsi_lt : Int.orbitDiffSeq a b z i < z)
    (hpdvd : (p : ℤ) ∣ Int.orbitDiffSeq a b z i) (hr1 : 1 ≤ r)
    (hpdvd_iter : p ∣ (Nat.affineLinearMap a b)^[r] z) :
    Nat.IsComposite ((Nat.affineLinearMap a b)^[r] z) := by
  have hp_le_si : (p : ℤ) ≤ Int.orbitDiffSeq a b z i := Int.le_of_dvd hsi_pos hpdvd
  have hp_lt_z : p < z := Nat.cast_lt.mp (lt_of_le_of_lt hp_le_si hsi_lt)
  have hz_lt_iter : z < (Nat.affineLinearMap a b)^[r] z :=
    Nat.lt_iterate_affineLinearMap ha hb hz hr1
  exact Nat.isComposite_of_prime_dvd_of_lt hp (lt_trans hp_lt_z hz_lt_iter) hpdvd_iter

/-- If `1 < a`, `0 < b`, `0 < z`, and a prime `p` divides both `a - 1` and a positive term
`s_i = Int.orbitDiffSeq a b z i` strictly smaller than `z`, then there exists an iterate index `r`
with `1 ≤ r ≤ p` such that `p` divides `(Nat.affineLinearMap a b)^[r] z` and that iterate is
composite. -/
theorem exists_isComposite_iterate_le_prime_of_dvd_orbitDiffSeq_of_dvd_sub_one {a b z i p : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hp : p.Prime)
    (hsi_pos : 0 < Int.orbitDiffSeq a b z i) (hsi_lt : Int.orbitDiffSeq a b z i < z)
    (hpdvd : (p : ℤ) ∣ Int.orbitDiffSeq a b z i) (hpa1 : p ∣ a - 1) :
    ∃ r, 1 ≤ r ∧ r ≤ p ∧ p ∣ (Nat.affineLinearMap a b)^[r] z ∧
      Nat.IsComposite ((Nat.affineLinearMap a b)^[r] z) := by
  set r := p - i % p
  obtain ⟨hr1, hrp, hdvd_ri⟩ := sub_mod_bounds_and_dvd i hp.pos
  have ha1_int : (p : ℤ) ∣ (a : ℤ) - 1 := by
    have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [← hcast]
    exact Int.natCast_dvd_natCast.mpr hpa1
  have ha_mod : (a : ℤ) ≡ 1 [ZMOD (p : ℤ)] := (Int.modEq_iff_dvd.mpr ha1_int).symm
  have hmod_iter := Int.iterate_affineLinearMap_modEq_of_dvd_orbitDiffSeq (m := r) hpdvd
  have hmod_sum :
      (b : ℤ) * ∑ j ∈ Finset.range (r + i), (a : ℤ) ^ j ≡
        (b : ℤ) * ((r + i : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
    (sum_pow_modEq_natCast_of_modEq_one ha_mod (r + i)).mul_left (b : ℤ)
  have hdvd_ri_int : (p : ℤ) ∣ (b : ℤ) * ((r + i : ℕ) : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd_ri) (b : ℤ)
  have hmod_zero :
      (Int.affineLinearMap (a : ℤ) (b : ℤ))^[r] (z : ℤ) ≡ 0 [ZMOD (p : ℤ)] :=
    hmod_iter.trans (hmod_sum.trans (Int.modEq_zero_iff_dvd.mpr hdvd_ri_int))
  have hpdvd_iter_int : (p : ℤ) ∣ ((Nat.affineLinearMap a b)^[r] z : ℤ) := by
    rw [← Int.iterate_affineLinearMap_natCast]
    exact Int.modEq_zero_iff_dvd.mp hmod_zero
  have hpdvd_iter : p ∣ (Nat.affineLinearMap a b)^[r] z :=
    Int.natCast_dvd_natCast.mp hpdvd_iter_int
  refine ⟨r, hr1, hrp, hpdvd_iter, ?_⟩
  exact isComposite_iterate_of_prime_dvd_orbitDiffSeq ha hb hz hp hsi_pos hsi_lt hpdvd hr1
    hpdvd_iter

/-- If `1 < a`, `0 < b`, `0 < z`, and a prime `p` divides a positive term
`s_i = Int.orbitDiffSeq a b z i` strictly smaller than `z` while dividing neither `a` nor `a - 1`,
then there exists an iterate index `r` with `1 ≤ r ≤ p - 1` such that `p` divides
`(Nat.affineLinearMap a b)^[r] z` and that iterate is composite. -/
theorem exists_isComposite_iterate_le_pred_prime_of_dvd_orbitDiffSeq_of_not_dvd {a b z i p : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hp : p.Prime)
    (hsi_pos : 0 < Int.orbitDiffSeq a b z i) (hsi_lt : Int.orbitDiffSeq a b z i < z)
    (hpdvd : (p : ℤ) ∣ Int.orbitDiffSeq a b z i) (hpa : ¬ p ∣ a) (hpa1 : ¬ p ∣ a - 1) :
    ∃ r, 1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ (Nat.affineLinearMap a b)^[r] z ∧
      Nat.IsComposite ((Nat.affineLinearMap a b)^[r] z) := by
  have hp1_pos : 0 < p - 1 := by
    have := hp.two_le
    omega
  set r := (p - 1) - i % (p - 1)
  obtain ⟨hr1, hrp1, m, hm⟩ := sub_mod_bounds_and_dvd i hp1_pos
  have hap : IsCoprime (a : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpa).symm
  have hflt : (a : ℤ) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] :=
    Int.ModEq.pow_card_sub_one_eq_one hp hap
  have hpow : (a : ℤ) ^ (r + i) ≡ 1 [ZMOD (p : ℤ)] := by
    rw [hm, pow_mul]
    simpa using hflt.pow m
  have hdvd_pow : (p : ℤ) ∣ (a : ℤ) ^ (r + i) - 1 := hpow.symm.dvd
  have hmod_iter :=
    (Int.iterate_affineLinearMap_modEq_of_dvd_orbitDiffSeq (m := r) hpdvd).mul_left ((a : ℤ) - 1)
  have hrhs :
      ((a : ℤ) - 1) * ((b : ℤ) * ∑ j ∈ Finset.range (r + i), (a : ℤ) ^ j) =
        (b : ℤ) * ((a : ℤ) ^ (r + i) - 1) := by
    have hcomm :
        (b : ℤ) * ∑ j ∈ Finset.range (r + i), (a : ℤ) ^ j =
          ∑ j ∈ Finset.range (r + i), (a : ℤ) ^ j * (b : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm (b : ℤ) ((a : ℤ) ^ j)
    rw [hcomm, Int.mul_sub_one_sum_pow_mul]
  rw [hrhs, Int.iterate_affineLinearMap_natCast] at hmod_iter
  have hmod_zero :
      ((a : ℤ) - 1) * ((Nat.affineLinearMap a b)^[r] z : ℤ) ≡ 0 [ZMOD (p : ℤ)] :=
    hmod_iter.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd_pow (b : ℤ)))
  have hdvd_mul : (p : ℤ) ∣ ((a : ℤ) - 1) * ((Nat.affineLinearMap a b)^[r] z : ℤ) :=
    Int.modEq_zero_iff_dvd.mp hmod_zero
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_dvd_a1 : ¬ (p : ℤ) ∣ (a : ℤ) - 1 := by
    have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [← hcast]
    exact mt Int.natCast_dvd_natCast.mp hpa1
  have hpdvd_iter : p ∣ (Nat.affineLinearMap a b)^[r] z :=
    Int.natCast_dvd_natCast.mp ((hpZ.dvd_or_dvd hdvd_mul).resolve_left hnot_dvd_a1)
  refine ⟨r, hr1, hrp1, hpdvd_iter, ?_⟩
  exact isComposite_iterate_of_prime_dvd_orbitDiffSeq ha hb hz hp hsi_pos hsi_lt hpdvd hr1
    hpdvd_iter

/-- Whenever `1 < a`, `0 < b`, `0 < z`, and a prime `p` not dividing `a` divides a term
`s_i = Int.orbitDiffSeq a b z i` satisfying `0 < s_i < z`, the rooted Cunningham chain at `z`
terminates with canonical length strictly less than `p`. -/
theorem isRootedCunninghamChain_and_lt_prime_of_dvd_orbitDiffSeq {a b z i p : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hp : p.Prime)
    (hsi_pos : 0 < Int.orbitDiffSeq a b z i) (hsi_lt : Int.orbitDiffSeq a b z i < z)
    (hpdvd : (p : ℤ) ∣ Int.orbitDiffSeq a b z i) (hpa : ¬ p ∣ a) :
    Nat.IsRootedCunninghamChain a b z (Nat.rootedCunninghamLength a b z) ∧
      Nat.rootedCunninghamLength a b z < p := by
  by_cases hpa1 : p ∣ a - 1
  · obtain ⟨r, hr1, hrp, -, hcomp⟩ :=
      exists_isComposite_iterate_le_prime_of_dvd_orbitDiffSeq_of_dvd_sub_one
        ha hb hz hp hsi_pos hsi_lt hpdvd hpa1
    obtain ⟨hchain, hlt⟩ := isRootedCunninghamChain_and_lt_of_isComposite_iterate ha hb hz hr1 hcomp
    exact ⟨hchain, lt_of_lt_of_le hlt hrp⟩
  · obtain ⟨r, hr1, hrp1, -, hcomp⟩ :=
      exists_isComposite_iterate_le_pred_prime_of_dvd_orbitDiffSeq_of_not_dvd
        ha hb hz hp hsi_pos hsi_lt hpdvd hpa hpa1
    obtain ⟨hchain, hlt⟩ := isRootedCunninghamChain_and_lt_of_isComposite_iterate ha hb hz hr1 hcomp
    have hp_pos := hp.pos
    exact ⟨hchain, by omega⟩

/-! ### 3. Explicit Threshold Bound and Eventual Linear Length Bound -/

/-- For coprime positive natural numbers `a, b` with `1 < a` and every `z` strictly exceeding
`Nat.cunninghamThreshold a b`, the rooted Cunningham chain for `f(z) = a * z + b` at root `z` is
well-formed and has canonical length strictly less than `z`. -/
theorem isRootedCunninghamChain_and_lt_of_cunninghamThreshold_lt {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : Nat.cunninghamThreshold a b < z) :
    Nat.IsRootedCunninghamChain a b z (Nat.rootedCunninghamLength a b z) ∧
      Nat.rootedCunninghamLength a b z < z := by
  have hz_pos : 0 < z := lt_trans (Nat.cunninghamThreshold_pos hb) hz
  have hz_int : (Nat.cunninghamThreshold a b : ℤ) < (z : ℤ) := Nat.cast_lt.mpr hz
  obtain ⟨i, -, -, hsi_pos, hsi_lt, p, hp, hpdvd, hpa⟩ :=
    Int.exists_prime_dvd_orbitDiffSeq_of_cunninghamThreshold_lt (by omega) hb hab hz_int
  obtain ⟨hchain, hlt_p⟩ :=
    isRootedCunninghamChain_and_lt_prime_of_dvd_orbitDiffSeq ha hb hz_pos hp hsi_pos hsi_lt hpdvd
      hpa
  have hp_le_si : (p : ℤ) ≤ Int.orbitDiffSeq a b z i := Int.le_of_dvd hsi_pos hpdvd
  have hp_lt_z : p < z := Nat.cast_lt.mp (lt_of_le_of_lt hp_le_si hsi_lt)
  exact ⟨hchain, lt_trans hlt_p hp_lt_z⟩

/-- For coprime positive natural numbers `a, b` with `1 < a` and every `z` strictly exceeding
`Nat.cunninghamThreshold a b`, `Nat.rootedCunninghamLength a b z < z`. -/
theorem rootedCunninghamLength_lt_of_cunninghamThreshold_lt {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : Nat.cunninghamThreshold a b < z) :
    Nat.rootedCunninghamLength a b z < z :=
  (isRootedCunninghamChain_and_lt_of_cunninghamThreshold_lt ha hb hab hz).2

/-- For coprime positive natural numbers `a, b` with `1 < a`, there exists `M > 0` such that every
`z > M` has `Nat.rootedCunninghamLength a b z < z`. -/
theorem exists_rootedCunninghamLength_lt {a b : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ∃ M : ℕ, 0 < M ∧ ∀ z : ℕ, M < z → Nat.rootedCunninghamLength a b z < z :=
  ⟨Nat.cunninghamThreshold a b, Nat.cunninghamThreshold_pos hb,
    fun _ hz ↦ rootedCunninghamLength_lt_of_cunninghamThreshold_lt ha hb hab hz⟩

/-- For coprime positive natural numbers `a, b` with `1 < a`, there exists `M > 0` such that for
every `z > M`, the rooted Cunningham chain at `z` is valid at `Nat.rootedCunninghamLength a b z`
and has length strictly less than `z`. -/
theorem exists_isRootedCunninghamChain_and_lt {a b : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ∃ M : ℕ, 0 < M ∧ ∀ z : ℕ, M < z →
      Nat.IsRootedCunninghamChain a b z (Nat.rootedCunninghamLength a b z) ∧
        Nat.rootedCunninghamLength a b z < z :=
  ⟨Nat.cunninghamThreshold a b, Nat.cunninghamThreshold_pos hb,
    fun _ hz ↦ isRootedCunninghamChain_and_lt_of_cunninghamThreshold_lt ha hb hab hz⟩

/-- For coprime positive natural numbers `a, b` with `1 < a`, there exists `M > 0` such that for
every `z > M`, there exists a unique rooted Cunningham chain length `ℓ` at root `z` and `ℓ < z`. -/
theorem exists_existsUnique_isRootedCunninghamChain_lt {a b : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ∃ M : ℕ, 0 < M ∧ ∀ z : ℕ, M < z → ∃! ℓ : ℕ, Nat.IsRootedCunninghamChain a b z ℓ ∧ ℓ < z := by
  refine ⟨Nat.cunninghamThreshold a b, Nat.cunninghamThreshold_pos hb, fun z hz ↦ ?_⟩
  obtain ⟨hchain, hlt⟩ := isRootedCunninghamChain_and_lt_of_cunninghamThreshold_lt ha hb hab hz
  exact ⟨Nat.rootedCunninghamLength a b z, ⟨hchain, hlt⟩, fun _ h' ↦ h'.1.eq hchain⟩

end Nat

namespace Int

/-- For coprime positive integers `a, b` with `1 < a`, there exists a positive integer `M` such
that for every `z > M`, the rooted Cunningham chain at `z` is valid at
`Int.rootedCunninghamLength a b z` and satisfies `(Int.rootedCunninghamLength a b z : ℤ) < z`. -/
theorem exists_isRootedCunninghamChain_and_lt {a b : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) :
    ∃ M : ℤ, 0 < M ∧ ∀ z : ℤ, M < z →
      Int.IsRootedCunninghamChain a b z (Int.rootedCunninghamLength a b z) ∧
        (Int.rootedCunninghamLength a b z : ℤ) < z := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  have hab₀ : Nat.Coprime a₀ b₀ := Nat.isCoprime_iff_coprime.mp hab
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :=
    Nat.exists_isRootedCunninghamChain_and_lt (a := a₀) (b := b₀) (by omega) (by omega) hab₀
  refine ⟨(M₀ : ℤ), Nat.cast_pos.mpr hM₀_pos, fun z hz ↦ ?_⟩
  lift z to ℕ using (by omega) with z₀
  obtain ⟨hchain, hlt⟩ := hM₀ z₀ (Nat.cast_lt.mp hz)
  rw [Int.rootedCunninghamLength_natCast, Int.isRootedCunninghamChain_natCast_iff]
  exact ⟨hchain, Nat.cast_lt.mpr hlt⟩

/-- For coprime positive integers `a, b` with `1 < a`, there exists a positive integer `M` such
that every `z > M` satisfies `(Int.rootedCunninghamLength a b z : ℤ) < z`. -/
theorem exists_rootedCunninghamLength_lt {a b : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) :
    ∃ M : ℤ, 0 < M ∧ ∀ z : ℤ, M < z → (Int.rootedCunninghamLength a b z : ℤ) < z := by
  obtain ⟨M, hM_pos, hM⟩ := exists_isRootedCunninghamChain_and_lt ha hb hab
  exact ⟨M, hM_pos, fun z hz ↦ (hM z hz).2⟩

end Int

/-! ### 4. Worked Example and Joint Non-Vacuity Witness (`a = 2`, `b = 3`, `z = 32`) -/

namespace Nat

/-- Root `z = 32` strictly exceeds the explicit threshold `Nat.cunninghamThreshold 2 3 = 21`. -/
theorem cunninghamThreshold_two_three_lt_32 : Nat.cunninghamThreshold 2 3 < 32 := by
  rw [Nat.cunninghamThreshold_two_three]
  norm_num

/-- Joint non-vacuity and domain-separation witness: `z = 32` is not coprime with `a = 2` while
strictly exceeding `Nat.cunninghamThreshold 2 3`. -/
theorem not_coprime_32_two_and_cunninghamThreshold_lt :
    ¬ Nat.Coprime 32 2 ∧ Nat.cunninghamThreshold 2 3 < 32 :=
  ⟨by decide, cunninghamThreshold_two_three_lt_32⟩

/-- For `f(z) = 2 * z + 3` and root `z = 32`, the seventh forward iterate equals `4477`. -/
theorem iterate_affineLinearMap_2_3_32_7 : (Nat.affineLinearMap 2 3)^[7] 32 = 4477 := by
  norm_num [Function.iterate_succ_apply']

/-- The prime `11` (arising as `s_3 = 11` at residue `r = 7 ≡ -3 (mod 10)`) divides
`f^[7](32) = 4477`. -/
theorem eleven_dvd_iterate_affineLinearMap_2_3_32_7 :
    11 ∣ (Nat.affineLinearMap 2 3)^[7] 32 := by
  rw [iterate_affineLinearMap_2_3_32_7]
  norm_num

/-- For `f(z) = 2 * z + 3` and root `z = 32`, the seventh iterate `f^[7](32) = 4477 = 11 * 407` is
composite. -/
theorem isComposite_iterate_affineLinearMap_2_3_32_7 :
    Nat.IsComposite ((Nat.affineLinearMap 2 3)^[7] 32) := by
  rw [iterate_affineLinearMap_2_3_32_7, show (4477 : ℕ) = 11 * 407 by norm_num]
  exact Nat.isComposite_of_mul (by omega) (by omega)

/-- Concrete witness: for `f(z) = 2 * z + 3` and root `z = 32`, the full rooted Cunningham chain is
`{67, 137, 277, 557, 1117, 2237}` of length `6`. -/
theorem isRootedCunninghamChain_2_3_32_6 : Nat.IsRootedCunninghamChain 2 3 32 6 := by
  rw [Nat.isRootedCunninghamChain_iff]
  refine ⟨fun j hj1 hj6 ↦ ?_, isComposite_iterate_affineLinearMap_2_3_32_7⟩
  interval_cases j <;> norm_num [Function.iterate_succ_apply']

/-- For `f(z) = 2 * z + 3` and root `z = 32`, the rooted Cunningham chain has tight length `6`
(matching the `s_3 = 11` bound `ℓ(32) ≤ 6`). -/
theorem rootedCunninghamLength_2_3_32 : Nat.rootedCunninghamLength 2 3 32 = 6 :=
  isRootedCunninghamChain_2_3_32_6.rootedCunninghamLength_eq

end Nat

end Papers.arxiv_2508_18305

end

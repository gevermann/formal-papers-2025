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

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Linear Length Bounds for Rooted Cunningham Chains with Coprime Roots

This module formalizes the prime-divisor composite-iterate constructions, the coprime-root length
bound `ℓ(z) < z`, the infinitude of positive integers sharing all prime factors with `a`, the
unconditional chain-termination and universal linear bound `ℓ(z) < a * z + b + 1`, and the worked
orbit example for `f(z) = 2 * z + 3` from `arXiv:2508.18305v1` (*Small composite numbers in orbits
of linear maps* by Jose Reyes). All declarations are isolated inside
`namespace Papers.arxiv_2508_18305`.

Given `a > 1`, `b > 0`, and `z > 0`, any prime divisor `p ∣ z` that does not divide `a` produces an
explicit composite forward iterate of `f(z) = a * z + b` at step `p` when `p ∣ a - 1` and at step
`p - 1` (via Fermat's Little Theorem) when `¬ p ∣ a - 1`. In particular, whenever `z > 1` is
coprime with `a` (and `a, b` are coprime), the rooted Cunningham chain has length `ℓ(z) < z`.
Applying this bound at the shifted root `f(z) = a * z + b` (which is always coprime with `a` when
`gcd(a, b) = 1`) establishes unconditional existence and uniqueness of rooted Cunningham chains for
all `z > 0` together with the universal linear bound `ℓ(z) ≤ ℓ(f(z)) + 1 < a * z + b + 1`.

## Main declarations (inside `Papers.arxiv_2508_18305`)

- `Nat.rootedCunninghamLength_eq_zero_of_not_coprime`: when `z` and `b` are not coprime, `f(z)` is
  already composite so `rootedCunninghamLength a b z = 0`.
- `Nat.dvd_iterate_affineLinearMap_of_dvd_sub_one`,
  `Nat.isComposite_iterate_affineLinearMap_of_dvd_sub_one`: when a prime `p ∣ z` divides `a - 1`,
  `p` divides `f^[p](z)` and `f^[p](z)` is composite.
- `Nat.two_lt_of_not_dvd_of_not_dvd_sub_one`, `Nat.dvd_pow_pred_sub_one_div_sub_one`,
  `Nat.dvd_iterate_affineLinearMap_pred_of_not_dvd`,
  `Nat.isComposite_iterate_affineLinearMap_pred_of_not_dvd`: when a prime `p ∣ z` divides neither
  `a` nor `a - 1`, `2 < p`, `p` divides `(a ^ (p - 1) - 1) / (a - 1)` and `f^[p - 1](z)`, and
  `f^[p - 1](z)` is composite.
- `Nat.exists_isComposite_iterate_le_of_exists_prime_dvd_not_dvd`,
  `Nat.isRootedCunninghamChain_and_lt_of_exists_prime_dvd_not_dvd`,
  `Nat.rootedCunninghamLength_lt_of_exists_prime_dvd_not_dvd`: relaxed prime-divisor bound
  `ℓ(z) < z` whenever `z` has a prime factor not dividing `a`.
- `Nat.exists_prime_dvd_not_dvd_of_coprime`, `Nat.exists_isComposite_iterate_le_of_coprime`,
  `Nat.existsUnique_isRootedCunninghamChain`, `Nat.isRootedCunninghamChain_rootedCunninghamLength`,
  `Int.existsUnique_isRootedCunninghamChain`, `Int.isRootedCunninghamChain_rootedCunninghamLength`:
  unconditional existence and uniqueness of rooted Cunningham chains for all positive roots when
  `a` and `b` are coprime.
- `Nat.rootedCunninghamLength_lt_of_coprime`, `Nat.isRootedCunninghamChain_and_lt_of_coprime`,
  `Nat.existsUnique_isRootedCunninghamChain_lt_of_coprime`,
  `Int.rootedCunninghamLength_lt_of_isCoprime`, `Int.isRootedCunninghamChain_and_lt_of_isCoprime`,
  `Int.existsUnique_isRootedCunninghamChain_lt_of_isCoprime`: coprime-root bound `ℓ(z) < z` on `ℕ`
  and `ℤ`.
- `Nat.infinite_forall_prime_dvd_imp_dvd`: infinitude of
  `{z : ℕ | 0 < z ∧ ∀ p, p.Prime → p ∣ z → p ∣ a}` for `1 < a`.
- `Nat.rootedCunninghamLength_le_succ_apply`, `Nat.rootedCunninghamLength_lt_affineLinearMap_succ`,
  `Int.rootedCunninghamLength_le_succ_apply`, `Int.rootedCunninghamLength_lt_affineLinearMap_succ`:
  one-step shift inequality `ℓ(z) ≤ ℓ(f(z)) + 1` and universal linear bound `ℓ(z) < a * z + b + 1`.
- `Nat.iterate_affineLinearMap_2_3_4_5`, `Nat.isRootedCunninghamChain_2_3_5_3`,
  `Nat.rootedCunninghamLength_2_3_5`, `Nat.rootedCunninghamLength_2_3_1_eq_succ_apply`: concrete
  verification of the worked example `f(z) = 2 * z + 3` at `z = 1` and `f(1) = 5`.

## Source correspondence

- `arXiv:2508.18305v1`, Theorem `Meh`:
  `Nat.rootedCunninghamLength_lt_of_coprime`, `Nat.isRootedCunninghamChain_and_lt_of_coprime`,
  `Nat.existsUnique_isRootedCunninghamChain_lt_of_coprime`,
  `Int.rootedCunninghamLength_lt_of_isCoprime`, `Int.isRootedCunninghamChain_and_lt_of_isCoprime`,
  `Int.existsUnique_isRootedCunninghamChain_lt_of_isCoprime`.
- `arXiv:2508.18305v1`, Section 2 (`MehSection`):
  - Non-coprime `(z, b)` base reduction (`ℓ(z) = 0`):
    `Nat.rootedCunninghamLength_eq_zero_of_not_coprime`.
  - Case 1 (`p ∣ a - 1` gives `p ∣ f^p(z)` and `f^p(z)` composite):
    `Nat.dvd_iterate_affineLinearMap_of_dvd_sub_one`,
    `Nat.isComposite_iterate_affineLinearMap_of_dvd_sub_one`.
  - Case 2 (`¬ p ∣ a - 1` and `¬ p ∣ a` gives `p ∣ (a^{p-1} - 1) / (a - 1)`, `p ∣ f^{p-1}(z)`, and
    `f^{p-1}(z)` composite via Fermat's Little Theorem):
    `Nat.two_lt_of_not_dvd_of_not_dvd_sub_one`, `Nat.dvd_pow_pred_sub_one_div_sub_one`,
    `Nat.dvd_iterate_affineLinearMap_pred_of_not_dvd`,
    `Nat.isComposite_iterate_affineLinearMap_pred_of_not_dvd`.
  - Relaxed condition (`z` has at least one prime factor not dividing `a`):
    `Nat.exists_isComposite_iterate_le_of_exists_prime_dvd_not_dvd`,
    `Nat.isRootedCunninghamChain_and_lt_of_exists_prime_dvd_not_dvd`,
    `Nat.rootedCunninghamLength_lt_of_exists_prime_dvd_not_dvd`.
  - Infinitude of positive integers sharing all prime factors with `a`:
    `Nat.infinite_forall_prime_dvd_imp_dvd`.
  - Shifted-root argument (`f(z) = a * z + b` coprime with `a`, unconditional chain termination, and
    `ℓ(z) ≤ ℓ(f(z)) + 1 < a * z + b + 1`):
    `Nat.existsUnique_isRootedCunninghamChain`,
    `Nat.isRootedCunninghamChain_rootedCunninghamLength`,
    `Int.existsUnique_isRootedCunninghamChain`,
    `Int.isRootedCunninghamChain_rootedCunninghamLength`,
    `Nat.rootedCunninghamLength_le_succ_apply`,
    `Nat.rootedCunninghamLength_lt_affineLinearMap_succ`,
    `Int.rootedCunninghamLength_le_succ_apply`,
    `Int.rootedCunninghamLength_lt_affineLinearMap_succ`.
  - Worked example `f(z) = 2 * z + 3` with root `1` and shifted root `f(1) = 5` (`f^4(5) = 125`):
    `Nat.iterate_affineLinearMap_2_3_4_5`, `Nat.isRootedCunninghamChain_2_3_5_3`,
    `Nat.rootedCunninghamLength_2_3_5`, `Nat.rootedCunninghamLength_2_3_1_eq_succ_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_18305

open PaperLib

namespace Nat

/-! ### 1. Prime-Divisor Composite Iterates (Case 1 and Case 2) -/

/-- When `1 < a`, `0 < b`, `0 < z`, and `z` is not coprime with `b`, the first iterate `f(z)` is
already composite and `rootedCunninghamLength a b z = 0`. -/
theorem rootedCunninghamLength_eq_zero_of_not_coprime {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hnotcop : ¬ Nat.Coprime z b) :
    rootedCunninghamLength a b z = 0 := by
  have hcomp : Nat.IsComposite ((affineLinearMap a b)^[1] z) :=
    isComposite_iterate_affineLinearMap_of_not_coprime ha hb hz hnotcop le_rfl
  have hchain : IsRootedCunninghamChain a b z 0 :=
    isRootedCunninghamChain_iff.mpr ⟨fun _ hj1 hj0 ↦ by omega, hcomp⟩
  exact hchain.rootedCunninghamLength_eq

/-- If `1 < a`, `p ∣ z`, and `p ∣ a - 1`, then `p` divides the `p`-th iterate
`(affineLinearMap a b)^[p] z`. -/
theorem dvd_iterate_affineLinearMap_of_dvd_sub_one {a b z p : ℕ}
    (ha : 1 < a) (hpz : p ∣ z) (hpa1 : p ∣ a - 1) :
    p ∣ (affineLinearMap a b)^[p] z := by
  rw [iterate_affineLinearMap]
  refine dvd_add (dvd_mul_of_dvd_right hpz (a ^ p)) ?_
  rw [← ZMod.natCast_eq_zero_iff]
  have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel (Nat.le_of_lt ha)
  have ha1_zmod : ((a - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a - 1) p).mpr hpa1
  have ha_zmod : (a : ZMod p) = 1 := by
    rw [← ha_eq, Nat.cast_add, ha1_zmod, zero_add, Nat.cast_one]
  push_cast
  simp [ha_zmod]

/-- If `1 < a`, `0 < b`, `0 < z`, and a prime divisor `p` of `z` divides `a - 1`, then
`(affineLinearMap a b)^[p] z` is composite. -/
theorem isComposite_iterate_affineLinearMap_of_dvd_sub_one {a b z p : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hp : p.Prime) (hpz : p ∣ z) (hpa1 : p ∣ a - 1) :
    Nat.IsComposite ((affineLinearMap a b)^[p] z) := by
  have hdvd : p ∣ (affineLinearMap a b)^[p] z :=
    dvd_iterate_affineLinearMap_of_dvd_sub_one ha hpz hpa1
  have hp_le_z : p ≤ z := Nat.le_of_dvd hz hpz
  have hz_lt : z < (affineLinearMap a b)^[p] z := lt_iterate_affineLinearMap ha hb hz hp.pos
  exact Nat.isComposite_of_prime_dvd_of_lt hp (lt_of_le_of_lt hp_le_z hz_lt) hdvd

/-- Any prime `p` dividing neither `a` nor `a - 1` is strictly greater than `2`. -/
theorem two_lt_of_not_dvd_of_not_dvd_sub_one {p a : ℕ}
    (hp : p.Prime) (hpa : ¬ p ∣ a) (hpa1 : ¬ p ∣ a - 1) :
    2 < p := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hlt
  · exfalso
    rcases _root_.Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hpa ⟨k, by ring⟩
    · exact hpa1 ⟨k, by omega⟩
  · exact hlt

/-- For `1 < a` and a prime `p` dividing neither `a` nor `a - 1`, Fermat's Little Theorem and
coprimality of `a - 1` with `p` imply `p ∣ (a ^ (p - 1) - 1) / (a - 1)`. -/
theorem dvd_pow_pred_sub_one_div_sub_one {a p : ℕ}
    (ha : 1 < a) (hp : p.Prime) (hpa : ¬ p ∣ a) (hpa1 : ¬ p ∣ a - 1) :
    p ∣ (a ^ (p - 1) - 1) / (a - 1) := by
  have hcop_a : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa).symm
  have hflt : p ∣ a ^ (p - 1) - 1 :=
    _root_.Nat.dvd_of_mod_eq_zero (_root_.Nat.pow_card_sub_one_sub_one_mod_card hp hcop_a)
  have hcop_a1 : (a - 1).Coprime p := (hp.coprime_iff_not_dvd.mpr hpa1).symm
  have hdvd_a1 : a - 1 ∣ a ^ (p - 1) - 1 := _root_.Nat.sub_one_dvd_pow_sub_one a (p - 1)
  have hmul_dvd : (a - 1) * p ∣ a ^ (p - 1) - 1 := hcop_a1.mul_dvd_of_dvd_of_dvd hdvd_a1 hflt
  rw [← _root_.Nat.mul_div_cancel' hdvd_a1] at hmul_dvd
  exact _root_.Nat.dvd_of_mul_dvd_mul_left (_root_.Nat.sub_pos_of_lt ha) hmul_dvd

/-- If `1 < a` and a prime divisor `p` of `z` divides neither `a` nor `a - 1`, then `p` divides the
`(p - 1)`-th iterate `(affineLinearMap a b)^[p - 1] z`. -/
theorem dvd_iterate_affineLinearMap_pred_of_not_dvd {a b z p : ℕ}
    (ha : 1 < a) (hp : p.Prime) (hpz : p ∣ z) (hpa : ¬ p ∣ a) (hpa1 : ¬ p ∣ a - 1) :
    p ∣ (affineLinearMap a b)^[p - 1] z := by
  rw [iterate_affineLinearMap_eq_add_div ha]
  exact dvd_add (dvd_mul_of_dvd_right hpz (a ^ (p - 1)))
    (dvd_mul_of_dvd_right (dvd_pow_pred_sub_one_div_sub_one ha hp hpa hpa1) b)

/-- If `1 < a`, `0 < b`, `0 < z`, and a prime divisor `p` of `z` divides neither `a` nor `a - 1`,
then `(affineLinearMap a b)^[p - 1] z` is composite. -/
theorem isComposite_iterate_affineLinearMap_pred_of_not_dvd {a b z p : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hp : p.Prime) (hpz : p ∣ z)
    (hpa : ¬ p ∣ a) (hpa1 : ¬ p ∣ a - 1) :
    PaperLib.Nat.IsComposite ((affineLinearMap a b)^[p - 1] z) := by
  have h2lt : 2 < p := two_lt_of_not_dvd_of_not_dvd_sub_one hp hpa hpa1
  have hp1_pos : 1 ≤ p - 1 := _root_.Nat.le_sub_one_of_lt (lt_trans one_lt_two h2lt)
  have hdvd : p ∣ (affineLinearMap a b)^[p - 1] z :=
    dvd_iterate_affineLinearMap_pred_of_not_dvd ha hp hpz hpa hpa1
  have hp_le_z : p ≤ z := _root_.Nat.le_of_dvd hz hpz
  have hz_lt : z < (affineLinearMap a b)^[p - 1] z := lt_iterate_affineLinearMap ha hb hz hp1_pos
  exact PaperLib.Nat.isComposite_of_prime_dvd_of_lt hp (lt_of_le_of_lt hp_le_z hz_lt) hdvd

/-! ### 2. Relaxed Prime-Divisor Bound -/

/-- If `1 < a`, `0 < b`, `0 < z`, and `z` has a prime divisor not dividing `a`, then some forward
iterate `(affineLinearMap a b)^[m] z` with `1 ≤ m ≤ z` is composite. -/
theorem exists_isComposite_iterate_le_of_exists_prime_dvd_not_dvd {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hpz : ∃ p, p.Prime ∧ p ∣ z ∧ ¬ p ∣ a) :
    ∃ m, 1 ≤ m ∧ m ≤ z ∧ PaperLib.Nat.IsComposite ((affineLinearMap a b)^[m] z) := by
  obtain ⟨p, hp, hdiv, hpa⟩ := hpz
  have hp_le_z : p ≤ z := _root_.Nat.le_of_dvd hz hdiv
  by_cases hpa1 : p ∣ a - 1
  · exact ⟨p, hp.pos, hp_le_z,
      isComposite_iterate_affineLinearMap_of_dvd_sub_one ha hb hz hp hdiv hpa1⟩
  · have h2lt : 2 < p := two_lt_of_not_dvd_of_not_dvd_sub_one hp hpa hpa1
    exact ⟨p - 1, _root_.Nat.le_sub_one_of_lt (lt_trans one_lt_two h2lt),
      le_trans (_root_.Nat.sub_le p 1) hp_le_z,
      isComposite_iterate_affineLinearMap_pred_of_not_dvd ha hb hz hp hdiv hpa hpa1⟩

/-- If `1 < a`, `0 < b`, `0 < z`, and `z` has a prime divisor not dividing `a`, then
`rootedCunninghamLength a b z` is a valid rooted Cunningham chain length and satisfies
`rootedCunninghamLength a b z < z`. -/
theorem isRootedCunninghamChain_and_lt_of_exists_prime_dvd_not_dvd {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hpz : ∃ p, p.Prime ∧ p ∣ z ∧ ¬ p ∣ a) :
    IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) ∧
      rootedCunninghamLength a b z < z := by
  obtain ⟨m, hm1, hmz, hcomp⟩ :=
    exists_isComposite_iterate_le_of_exists_prime_dvd_not_dvd ha hb hz hpz
  obtain ⟨hchain, hlt⟩ := isRootedCunninghamChain_and_lt_of_isComposite_iterate ha hb hz hm1 hcomp
  exact ⟨hchain, lt_of_lt_of_le hlt hmz⟩

/-- If `1 < a`, `0 < b`, `0 < z`, and `z` has a prime divisor not dividing `a`, then
`rootedCunninghamLength a b z < z`. -/
theorem rootedCunninghamLength_lt_of_exists_prime_dvd_not_dvd {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hpz : ∃ p, p.Prime ∧ p ∣ z ∧ ¬ p ∣ a) :
    rootedCunninghamLength a b z < z :=
  (isRootedCunninghamChain_and_lt_of_exists_prime_dvd_not_dvd ha hb hz hpz).2

/-! ### 3. Unconditional Chain Termination and Coprime-Root Length Bound -/

/-- Every natural number `z > 1` coprime with `a` has a prime divisor not dividing `a`. -/
theorem exists_prime_dvd_not_dvd_of_coprime {z a : ℕ} (hz : 1 < z) (hza : Nat.Coprime z a) :
    ∃ p, p.Prime ∧ p ∣ z ∧ ¬ p ∣ a := by
  obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hz)
  refine ⟨p, hp, hpz, fun hpa ↦ hp.not_dvd_one ?_⟩
  rw [← hza.gcd_eq_one]
  exact Nat.dvd_gcd hpz hpa

/-- If `1 < a`, `0 < b`, `1 < z`, and `z` is coprime with `a`, then some forward iterate
`(affineLinearMap a b)^[m] z` with `1 ≤ m ≤ z` is composite. -/
theorem exists_isComposite_iterate_le_of_coprime {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 1 < z) (hza : Nat.Coprime z a) :
    ∃ m, 1 ≤ m ∧ m ≤ z ∧ Nat.IsComposite ((affineLinearMap a b)^[m] z) :=
  exists_isComposite_iterate_le_of_exists_prime_dvd_not_dvd ha hb (Nat.zero_lt_of_lt hz)
    (exists_prime_dvd_not_dvd_of_coprime hz hza)

/-- For coprime positive natural numbers `a, b` with `1 < a` and any root `0 < z`, there exists a
unique length `ℓ : ℕ` satisfying `IsRootedCunninghamChain a b z ℓ`. -/
theorem existsUnique_isRootedCunninghamChain {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : 0 < z) :
    ∃! ℓ : ℕ, IsRootedCunninghamChain a b z ℓ := by
  have hz' : 1 < affineLinearMap a b z := lt_of_le_of_lt hz (lt_affineLinearMap ha hb hz)
  have hcop' : Nat.Coprime (affineLinearMap a b z) a := coprime_affineLinearMap_left hab
  obtain ⟨m, _, _, hcomp⟩ := exists_isComposite_iterate_le_of_coprime ha hb hz' hcop'
  rw [← Function.iterate_succ_apply] at hcomp
  exact existsUnique_isRootedCunninghamChain_of_isComposite_iterate ha hb hz (Nat.succ_pos m) hcomp

/-- For coprime positive natural numbers `a, b` with `1 < a` and any root `0 < z`,
`rootedCunninghamLength a b z` is the length of a valid rooted Cunningham chain. -/
theorem isRootedCunninghamChain_rootedCunninghamLength {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : 0 < z) :
    IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) := by
  obtain ⟨ℓ, hℓ, -⟩ := existsUnique_isRootedCunninghamChain ha hb hab hz
  rwa [hℓ.rootedCunninghamLength_eq]

/-- For coprime positive natural numbers `a, b` with `1 < a` and every `1 < z` coprime with `a`,
`rootedCunninghamLength a b z` is a valid rooted Cunningham chain length and is strictly less than
`z`. -/
theorem isRootedCunninghamChain_and_lt_of_coprime {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : 1 < z) (hza : Nat.Coprime z a) :
    IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) ∧
      rootedCunninghamLength a b z < z := by
  have hchain : IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) :=
    isRootedCunninghamChain_rootedCunninghamLength ha hb hab (Nat.zero_lt_of_lt hz)
  obtain ⟨m, hm1, hmz, hcomp⟩ := exists_isComposite_iterate_le_of_coprime ha hb hz hza
  exact ⟨hchain, lt_of_lt_of_le (hchain.lt_of_isComposite hm1 hcomp) hmz⟩

/-- For coprime positive natural numbers `a, b` with `1 < a` and every `1 < z` coprime with `a`, the
rooted Cunningham chain for `f(z) = a * z + b` has length `rootedCunninghamLength a b z < z`. -/
theorem rootedCunninghamLength_lt_of_coprime {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : 1 < z) (hza : Nat.Coprime z a) :
    rootedCunninghamLength a b z < z :=
  (isRootedCunninghamChain_and_lt_of_coprime ha hb hab hz hza).2

/-- For coprime positive natural numbers `a, b` with `1 < a` and every `1 < z` coprime with `a`,
there exists a unique `ℓ : ℕ` satisfying `IsRootedCunninghamChain a b z ℓ` and `ℓ < z`. -/
theorem existsUnique_isRootedCunninghamChain_lt_of_coprime {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : 1 < z) (hza : Nat.Coprime z a) :
    ∃! ℓ : ℕ, IsRootedCunninghamChain a b z ℓ ∧ ℓ < z := by
  have h := isRootedCunninghamChain_and_lt_of_coprime ha hb hab hz hza
  exact ⟨rootedCunninghamLength a b z, h, fun _ h' ↦ h'.1.eq h.1⟩

end Nat

namespace Int

/-- For coprime positive integers `a, b` with `1 < a` and any root `0 < z`, there exists a unique
length `ℓ : ℕ` satisfying `Int.IsRootedCunninghamChain a b z ℓ`. -/
theorem existsUnique_isRootedCunninghamChain {a b z : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) (hz : 0 < z) :
    ∃! ℓ : ℕ, IsRootedCunninghamChain a b z ℓ := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  lift z to ℕ using (by omega) with z₀
  have hab₀ : Nat.Coprime a₀ b₀ := Nat.isCoprime_iff_coprime.mp hab
  simpa only [isRootedCunninghamChain_natCast_iff] using
    Nat.existsUnique_isRootedCunninghamChain (by omega) (by omega) hab₀ (by omega)

/-- For coprime positive integers `a, b` with `1 < a` and any root `0 < z`,
`Int.rootedCunninghamLength a b z` is the length of a valid rooted Cunningham chain. -/
theorem isRootedCunninghamChain_rootedCunninghamLength {a b z : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) (hz : 0 < z) :
    IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) := by
  obtain ⟨ℓ, hℓ, -⟩ := existsUnique_isRootedCunninghamChain ha hb hab hz
  rwa [hℓ.rootedCunninghamLength_eq]

/-- For coprime positive integers `a, b` with `1 < a` and every `1 < z` coprime with `a`,
`Int.rootedCunninghamLength a b z` is a valid rooted Cunningham chain length and satisfies
`(Int.rootedCunninghamLength a b z : ℤ) < z`. -/
theorem isRootedCunninghamChain_and_lt_of_isCoprime {a b z : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) (hz : 1 < z) (hza : IsCoprime z a) :
    IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) ∧
      (rootedCunninghamLength a b z : ℤ) < z := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  lift z to ℕ using (by omega) with z₀
  have hab₀ : Nat.Coprime a₀ b₀ := Nat.isCoprime_iff_coprime.mp hab
  have hza₀ : Nat.Coprime z₀ a₀ := Nat.isCoprime_iff_coprime.mp hza
  obtain ⟨hchain, hlt⟩ :=
    Nat.isRootedCunninghamChain_and_lt_of_coprime (by omega) (by omega) hab₀ (by omega) hza₀
  rw [rootedCunninghamLength_natCast, isRootedCunninghamChain_natCast_iff]
  exact ⟨hchain, by exact_mod_cast hlt⟩

/-- For coprime positive integers `a, b` with `1 < a` and every `1 < z` coprime with `a`, the rooted
Cunningham chain for `f(z) = a * z + b` has length `(Int.rootedCunninghamLength a b z : ℤ) < z`. -/
theorem rootedCunninghamLength_lt_of_isCoprime {a b z : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) (hz : 1 < z) (hza : IsCoprime z a) :
    (rootedCunninghamLength a b z : ℤ) < z :=
  (isRootedCunninghamChain_and_lt_of_isCoprime ha hb hab hz hza).2

/-- For coprime positive integers `a, b` with `1 < a` and every `1 < z` coprime with `a`, there
exists a unique `ℓ : ℕ` satisfying `Int.IsRootedCunninghamChain a b z ℓ` and `(ℓ : ℤ) < z`. -/
theorem existsUnique_isRootedCunninghamChain_lt_of_isCoprime {a b z : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) (hz : 1 < z) (hza : IsCoprime z a) :
    ∃! ℓ : ℕ, IsRootedCunninghamChain a b z ℓ ∧ (ℓ : ℤ) < z := by
  have h := isRootedCunninghamChain_and_lt_of_isCoprime ha hb hab hz hza
  exact ⟨rootedCunninghamLength a b z, h, fun _ h' ↦ h'.1.eq h.1⟩

end Int

namespace Nat

/-! ### 4. Infinitude of Positive Integers Sharing All Prime Factors With `a` -/

/-- For every `1 < a`, the set of positive natural numbers `z` whose prime factors all divide `a` is
infinite (witnessed by positive powers `q ^ (n + 1)` of `a.minFac`). -/
theorem infinite_forall_prime_dvd_imp_dvd {a : ℕ} (ha : 1 < a) :
    {z : ℕ | 0 < z ∧ ∀ p, p.Prime → p ∣ z → p ∣ a}.Infinite := by
  set q := a.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (Nat.ne_of_gt ha)
  have hq_dvd_a : q ∣ a := Nat.minFac_dvd a
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ q ^ (n + 1)) ?_ ?_
  · intro m n hmn
    exact Nat.succ_inj.mp (Nat.pow_right_injective hq_prime.one_lt hmn)
  · intro n
    exact ⟨Nat.pow_pos hq_prime.pos, fun p hp hpq ↦ dvd_trans (hp.dvd_of_dvd_pow hpq) hq_dvd_a⟩

/-! ### 5. Shifted-Root Inequality and Universal Linear Bound -/

/-- Shifting the root from `z` to `f(z) = affineLinearMap a b z` bounds the rooted Cunningham chain
length by `rootedCunninghamLength a b z ≤ rootedCunninghamLength a b (affineLinearMap a b z) + 1`
for all `0 < z` when `1 < a`, `0 < b`, and `Nat.Coprime a b`. -/
theorem rootedCunninghamLength_le_succ_apply {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : 0 < z) :
    rootedCunninghamLength a b z ≤ rootedCunninghamLength a b (affineLinearMap a b z) + 1 := by
  set z' := affineLinearMap a b z
  have hz' : 0 < z' := lt_trans hz (lt_affineLinearMap ha hb hz)
  set ℓ' := rootedCunninghamLength a b z'
  have hchain' : IsRootedCunninghamChain a b z' ℓ' :=
    isRootedCunninghamChain_rootedCunninghamLength ha hb hab hz'
  have hcomp : Nat.IsComposite ((affineLinearMap a b)^[ℓ' + 2] z) := by
    rw [Function.iterate_succ_apply]
    exact (isRootedCunninghamChain_iff.mp hchain').2
  have hchain : IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) :=
    isRootedCunninghamChain_rootedCunninghamLength ha hb hab hz
  have hlt : rootedCunninghamLength a b z < ℓ' + 2 :=
    hchain.lt_of_isComposite (by omega) hcomp
  omega

/-- Universal linear bound: for coprime positive natural numbers `a, b` with `1 < a` and every
`0 < z`, `rootedCunninghamLength a b z < a * z + b + 1`. -/
theorem rootedCunninghamLength_lt_affineLinearMap_succ {a b z : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hz : 0 < z) :
    rootedCunninghamLength a b z < a * z + b + 1 := by
  have hle : rootedCunninghamLength a b z ≤
      rootedCunninghamLength a b (affineLinearMap a b z) + 1 :=
    rootedCunninghamLength_le_succ_apply ha hb hab hz
  have hz' : 1 < affineLinearMap a b z := lt_of_le_of_lt hz (lt_affineLinearMap ha hb hz)
  have hcop' : Nat.Coprime (affineLinearMap a b z) a := coprime_affineLinearMap_left hab
  have hlt : rootedCunninghamLength a b (affineLinearMap a b z) < affineLinearMap a b z :=
    rootedCunninghamLength_lt_of_coprime ha hb hab hz' hcop'
  rw [affineLinearMap_apply] at hle hlt
  omega

end Nat

namespace Int

/-- Shifting the root from `z` to `f(z) = Int.affineLinearMap a b z` bounds the rooted Cunningham
chain length by
`Int.rootedCunninghamLength a b z ≤ Int.rootedCunninghamLength a b (Int.affineLinearMap a b z) + 1`
for all `0 < z` when `1 < a`, `0 < b`, and `IsCoprime a b`. -/
theorem rootedCunninghamLength_le_succ_apply {a b z : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) (hz : 0 < z) :
    rootedCunninghamLength a b z ≤ rootedCunninghamLength a b (affineLinearMap a b z) + 1 := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  lift z to ℕ using (by omega) with z₀
  have hab₀ : Nat.Coprime a₀ b₀ := Nat.isCoprime_iff_coprime.mp hab
  rw [affineLinearMap_natCast, rootedCunninghamLength_natCast, rootedCunninghamLength_natCast]
  exact Nat.rootedCunninghamLength_le_succ_apply (by omega) (by omega) hab₀ (by omega)

/-- Universal linear bound in `ℤ`: for coprime positive integers `a, b` with `1 < a` and every
`0 < z`, `(Int.rootedCunninghamLength a b z : ℤ) < a * z + b + 1`. -/
theorem rootedCunninghamLength_lt_affineLinearMap_succ {a b z : ℤ}
    (ha : 1 < a) (hb : 0 < b) (hab : IsCoprime a b) (hz : 0 < z) :
    (rootedCunninghamLength a b z : ℤ) < a * z + b + 1 := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  lift z to ℕ using (by omega) with z₀
  have hab₀ : Nat.Coprime a₀ b₀ := Nat.isCoprime_iff_coprime.mp hab
  rw [rootedCunninghamLength_natCast]
  exact_mod_cast Nat.rootedCunninghamLength_lt_affineLinearMap_succ
    (by omega) (by omega) hab₀ (by omega)

end Int

namespace Nat

/-! ### 6. Worked Example: `f(z) = 2 * z + 3` at `z = 1` and `f(1) = 5` -/

/-- Fourth iterate of `z ↦ 2 * z + 3` at the shifted root `f(1) = 5`: `f^[4](5) = 125 = 5 ^ 3`. -/
theorem iterate_affineLinearMap_2_3_4_5 : (affineLinearMap 2 3)^[4] 5 = 125 := by
  simp [Function.iterate_succ_apply']

/-- For `f(z) = 2 * z + 3` and shifted root `f(1) = 5`, `{13, 29, 61}` is a rooted Cunningham chain
of length `3` (`f^[4](5) = 125 = 5 * 25`). -/
theorem isRootedCunninghamChain_2_3_5_3 : IsRootedCunninghamChain 2 3 5 3 := by
  rw [isRootedCunninghamChain_iff]
  refine ⟨fun j hj1 hj3 ↦ ?_, ?_⟩
  · interval_cases j <;> norm_num [Function.iterate_succ_apply']
  · rw [iterate_affineLinearMap_2_3_4_5, show (125 : ℕ) = 5 * 25 by rfl]
    exact Nat.isComposite_of_mul (by omega) (by omega)

/-- For `f(z) = 2 * z + 3` and shifted root `f(1) = 5`, `rootedCunninghamLength 2 3 5 = 3`. -/
theorem rootedCunninghamLength_2_3_5 : rootedCunninghamLength 2 3 5 = 3 :=
  isRootedCunninghamChain_2_3_5_3.rootedCunninghamLength_eq

/-- On `f(z) = 2 * z + 3` at root `z = 1` (`f(1) = 5`), the shifted-root inequality is attained with
equality (`rootedCunninghamLength 2 3 1 = 4 = 3 + 1 < 6 = 2 * 1 + 3 + 1`). -/
theorem rootedCunninghamLength_2_3_1_eq_succ_apply :
    rootedCunninghamLength 2 3 1 = rootedCunninghamLength 2 3 (affineLinearMap 2 3 1) + 1 ∧
      rootedCunninghamLength 2 3 1 < 2 * 1 + 3 + 1 := by
  rw [affineLinearMap_apply, show 2 * 1 + 3 = 5 by rfl, rootedCunninghamLength_2_3_1,
    rootedCunninghamLength_2_3_5]
  omega

end Nat

end Papers.arxiv_2508_18305

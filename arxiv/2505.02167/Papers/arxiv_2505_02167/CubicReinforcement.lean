

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Laurent, Paul Underwood, "A Cubic
   Composite Test", arXiv:2505.02167v1, https://arxiv.org/abs/2505.02167v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02167.DiscriminantAndRoots
public import Papers.arxiv_2505_02167.ModCubicRing

import Mathlib.Algebra.Polynomial.SpecificDegree
import Papers.arxiv_2505_02167.CompanionAndGcd

/-!
# Cubic Reinforcement Identity, Prime Dichotomy, and Screening (`arXiv:2505.02167`, Sections 4–6)

Formalization under standard Lean axioms of the modular power condition of Section 4, the
reinforcement identity and prime dichotomy of Section 5, and the modulo-`3` parametric screening
arithmetic of Section 6 of Pierre Laurent and Paul Underwood, *A Cubic Composite Test*
(`main.tex`, `arXiv:2505.02167`):

1. **Computable coordinate multiplication and binary exponentiation**: `mulCoords` and `powCoords`
   implement multiplication and binary square-and-multiply in `(ZMod n × ZMod n × ZMod n)`, proved
   equal under `ofCoords` to ring multiplication and exponentiation in
   `ModRing n (depressedCubic a)` (`ofCoords_mulCoords`, `ofCoords_powCoords`,
   `powCoords_modX_eq`, `modX_pow_eq_one_iff_powCoords`, `reinforcement_modX_pow_iff_powCoords`).
2. **Section 4 necessary prime condition and composite counterexample (`13040299`)**:
   `charP_modRing_depressedCubic` establishes `CharP (ModRing n (depressedCubic a)) n`, yielding
   `modX_pow_three_mul_prime` (`x ^ (3 * n) = a * (x ^ n + 1)`) and
   `modX_pow_three_mul_sub_eq_zero_of_prime` (`x ^ (3 * n) - a * x ^ n - a = 0`) for prime `n`,
   together with the composite pseudoprime witness `witness_modX_pow_13040299` at
   `n = 13040299 = 2833 * 4603` and `a = paramA 262910 = 69121405197` detected by
   `gcd(2 * a - 1, n) = 2833`.
3. **Section 5 reinforcement derivation and algebraic prime dichotomy**:
   line-by-line formalization of the Section 5 derivation in `ModRing n (depressedCubic a)`
   (`modX_pow_three_eq_mul_add_one`, `modX_pow_two_mul_reinforcement_rhs`,
   `reinforcement_iff_pow_two_mul_eq`, `modX_pow_three_mul_sub_pow_three`,
   `modX_pow_three_mul_B_cube_sub_one`, `modX_sq_mul_B_sub_one_mul`,
   `reinforcement_of_isUnit_sub_one`), together with the polynomial syzygy
   `depressedCubic_root_quadDisc_syzygy` and unconditional prime dichotomy `prime_dichotomy_paramA`
   and `prime_reinforcement_of_ne_one` for `paramA k` whenever `n` is prime and
   `Int.gcd (paramA k * (2 * k - 1)) n = 1`.
4. **Section 6 divisibility by `3` for `paramA k`**: `three_dvd_paramA_iff`,
   `three_dvd_paramA_sub_one_iff`, `paramA_mod_three_eq_one_of_prime`,
   `three_dvd_paramA_sub_one_of_prime`, and `three_dvd_paramA_toNat_sub_one_of_prime`.
5. **Concrete witnesses and hypothesis sharpness**: prime witnesses for both dichotomy branches
   (`n = 13, k = 0` with `B = 1` and `n = 11, k = 0` with `B ≠ 1`) and sharpness witnesses showing
   each hypothesis in `prime_dichotomy_paramA` is individually necessary (`n = 9, k = 0`,
   `n = 7, k = 0`, and `n = 5, k = 3`).

## Main declarations

* `CubicCompositeTest.mulCoords`, `CubicCompositeTest.ofCoords_mulCoords`,
  `CubicCompositeTest.powCoords`, `CubicCompositeTest.ofCoords_powCoords`,
  `CubicCompositeTest.powCoords_modX_eq`, `CubicCompositeTest.powCoords_add`,
  `CubicCompositeTest.powCoords_mul`, `CubicCompositeTest.coords_symm_modX_pow`,
  `CubicCompositeTest.modX_pow_eq_one_iff_powCoords`,
  `CubicCompositeTest.reinforcementCoordsLhs`,
  `CubicCompositeTest.reinforcement_modX_pow_iff_powCoords`: computable coordinate multiplication,
  binary exponentiation, and decidable coordinate characterizations in
  `ModRing n (depressedCubic a)`.
* `CubicCompositeTest.charP_modRing_depressedCubic`,
  `CubicCompositeTest.instCharPModRingDepressedCubic`,
  `CubicCompositeTest.intCast_pow_prime_modRing`,
  `CubicCompositeTest.modX_pow_three_mul_prime`,
  `CubicCompositeTest.modX_pow_three_mul_sub_eq_zero_of_prime`,
  `CubicCompositeTest.paramA_262910`,
  `CubicCompositeTest.witness_modX_pow_13040299_eq_zero`,
  `CubicCompositeTest.witness_modX_pow_13040299`: Section 4 prime congruence and composite witness
  `n = 13040299`, `a = 69121405197`.
* `CubicCompositeTest.modX_pow_three_eq_mul_add_one`,
  `CubicCompositeTest.modX_pow_two_mul_reinforcement_rhs`,
  `CubicCompositeTest.reinforcement_iff_pow_two_mul_eq`,
  `CubicCompositeTest.reinforcement_ne_of_eq_one`,
  `CubicCompositeTest.modX_pow_three_mul_sub_pow_three`,
  `CubicCompositeTest.modX_pow_three_mul_B_cube_sub_one`,
  `CubicCompositeTest.modX_sq_mul_B_cube_sub_one`,
  `CubicCompositeTest.modX_sq_mul_B_sub_one_mul`,
  `CubicCompositeTest.reinforcement_of_isUnit_sub_one`: Section 5 reinforcement derivation.
* `CubicCompositeTest.depressedCubic_factor_of_root`,
  `CubicCompositeTest.depressedCubic_root_quadDisc_syzygy`,
  `CubicCompositeTest.prime_modX_pow_sub_one_eq_one_of_isRoot`,
  `CubicCompositeTest.prime_dichotomy_paramA`,
  `CubicCompositeTest.prime_reinforcement_of_ne_one`,
  `CubicCompositeTest.prime_reinforcement_iff_ne_one`,
  `CubicCompositeTest.exists_isRoot_modPoly_of_modX_pow_sub_one_eq_one`,
  `CubicCompositeTest.prime_modX_pow_sub_one_eq_one_iff_exists_isRoot`: Section 5 algebraic prime
  dichotomy for `paramA k`.
* `CubicCompositeTest.three_dvd_paramA_iff`,
  `CubicCompositeTest.three_dvd_paramA_sub_one_iff`,
  `CubicCompositeTest.paramA_mod_three_eq_one_of_prime`,
  `CubicCompositeTest.three_dvd_paramA_sub_one_of_prime`,
  `CubicCompositeTest.three_dvd_paramA_toNat_sub_one_of_prime`: Section 6 divisibility by `3`.
* `CubicCompositeTest.witness_prime_dichotomy_split_13_0`,
  `CubicCompositeTest.witness_prime_dichotomy_reinforce_11_0`,
  `CubicCompositeTest.witness_composite_fails_dichotomy_9_0`,
  `CubicCompositeTest.witness_gcd_paramA_fails_dichotomy_7_0`,
  `CubicCompositeTest.witness_gcd_disc_fails_dichotomy_5_3`: concrete witnesses and sharpness.

## Source correspondence

From `main.tex` (`arXiv:2505.02167`):

* Section 4 (*Third g.c.d.*), necessary condition
  $x^{3n} - a x^n - a \equiv 0 \pmod{n, x^3 - ax - a}$
  for prime $n$ and composite example $n = 13040299$, $a = 69121405197$:
  `CubicCompositeTest.modX_pow_three_mul_sub_eq_zero_of_prime`,
  `CubicCompositeTest.paramA_262910`, `CubicCompositeTest.witness_modX_pow_13040299`.
* Section 5 (*Reinforcing testing over cubic polynomials*), equation `(**)` and derivation
  $x^3 \equiv a(x + 1)$ through $x^2(-x^2 + x + a) \equiv a$:
  `CubicCompositeTest.modX_pow_three_eq_mul_add_one`,
  `CubicCompositeTest.modX_pow_three_mul_prime`,
  `CubicCompositeTest.modX_pow_three_mul_sub_pow_three`,
  `CubicCompositeTest.modX_pow_three_mul_B_cube_sub_one`,
  `CubicCompositeTest.modX_sq_mul_B_cube_sub_one`,
  `CubicCompositeTest.modX_sq_mul_B_sub_one_mul`,
  `CubicCompositeTest.reinforcement_of_isUnit_sub_one`,
  `CubicCompositeTest.modX_pow_two_mul_reinforcement_rhs`,
  `CubicCompositeTest.reinforcement_iff_pow_two_mul_eq`,
  `CubicCompositeTest.prime_dichotomy_paramA`,
  `CubicCompositeTest.prime_reinforcement_of_ne_one`.
* Section 6 (*Accelerating the search for a suitable B*), modulo-`3` structure of
  $a = 7 + k(k - 1)$ for prime and divisible-by-`3` parameters:
  `CubicCompositeTest.three_dvd_paramA_iff`,
  `CubicCompositeTest.paramA_mod_three_eq_one_of_prime`,
  `CubicCompositeTest.three_dvd_paramA_sub_one_of_prime`,
  `CubicCompositeTest.three_dvd_paramA_toNat_sub_one_of_prime`.
* Appendix I (`cubicB` binary exponentiation in $(s, t, u)$ coordinates):
  `CubicCompositeTest.mulCoords`, `CubicCompositeTest.powCoords`,
  `CubicCompositeTest.powCoords_modX_eq`.

-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2505_02167

/-! ### 1. Computable Coordinate Multiplication and Binary Exponentiation -/

section ComputableCoords

/-- Computable multiplication of quadratic coordinate triples `(s, t, u)` representing
`s * x ^ 2 + t * x + u` in `ModRing n (depressedCubic a)`. -/
def mulCoords (n : ℕ) (a : ℤ) (p₁ p₂ : ZMod n × ZMod n × ZMod n) :
    ZMod n × ZMod n × ZMod n :=
  ((a : ZMod n) * p₁.1 * p₂.1 + p₁.1 * p₂.2.2 + p₁.2.1 * p₂.2.1 + p₁.2.2 * p₂.1,
   (a : ZMod n) * p₁.1 * p₂.1 + (a : ZMod n) * (p₁.1 * p₂.2.1 + p₁.2.1 * p₂.1) +
     p₁.2.1 * p₂.2.2 + p₁.2.2 * p₂.2.1,
   (a : ZMod n) * (p₁.1 * p₂.2.1 + p₁.2.1 * p₂.1) + p₁.2.2 * p₂.2.2)

/-- Definitional expansion of `CubicCompositeTest.mulCoords`. -/
theorem mulCoords_def (n : ℕ) (a : ℤ) (p₁ p₂ : ZMod n × ZMod n × ZMod n) :
    mulCoords n a p₁ p₂ =
      ((a : ZMod n) * p₁.1 * p₂.1 + p₁.1 * p₂.2.2 + p₁.2.1 * p₂.2.1 + p₁.2.2 * p₂.1,
       (a : ZMod n) * p₁.1 * p₂.1 + (a : ZMod n) * (p₁.1 * p₂.2.1 + p₁.2.1 * p₂.1) +
         p₁.2.1 * p₂.2.2 + p₁.2.2 * p₂.2.1,
       (a : ZMod n) * (p₁.1 * p₂.2.1 + p₁.2.1 * p₂.1) + p₁.2.2 * p₂.2.2) := rfl

/-- `ofCoords` maps `mulCoords` to ring multiplication in `ModRing n (depressedCubic a)`. -/
@[simp, grind =]
theorem ofCoords_mulCoords (n : ℕ) (a : ℤ) (p₁ p₂ : ZMod n × ZMod n × ZMod n) :
    ofCoords n a (mulCoords n a p₁ p₂).1 (mulCoords n a p₁ p₂).2.1 (mulCoords n a p₁ p₂).2.2 =
      ofCoords n a p₁.1 p₁.2.1 p₁.2.2 * ofCoords n a p₂.1 p₂.2.1 p₂.2.2 :=
  (ofCoords_mul n a p₁.1 p₁.2.1 p₁.2.2 p₂.1 p₂.2.1 p₂.2.2).symm

/-- Left identity `(0, 0, 1)` for `mulCoords`. -/
@[simp]
theorem mulCoords_one_left (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) :
    mulCoords n a (0, 0, 1) p = p := by
  rcases p with ⟨s, t, u⟩
  simp [mulCoords]

/-- Right identity `(0, 0, 1)` for `mulCoords`. -/
@[simp]
theorem mulCoords_one_right (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) :
    mulCoords n a p (0, 0, 1) = p := by
  rcases p with ⟨s, t, u⟩
  simp [mulCoords]

/-- Fuel-bounded structural recursion helper for `CubicCompositeTest.powCoords`. -/
def powCoordsAux (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) :
    ℕ → ℕ → ZMod n × ZMod n × ZMod n
  | 0, _ => (0, 0, 1)
  | fuel + 1, e =>
    if e = 0 then
      (0, 0, 1)
    else
      let half := powCoordsAux n a p fuel (e / 2)
      let sq := mulCoords n a half half
      if e % 2 = 1 then mulCoords n a sq p else sq

private lemma powCoordsAux_eq_of_lt_two_pow (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) :
    ∀ {fuel₁ fuel₂ e : ℕ}, e < 2 ^ fuel₁ → e < 2 ^ fuel₂ →
      powCoordsAux n a p fuel₁ e = powCoordsAux n a p fuel₂ e
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, e, h1, _ => by
    have he0 : e = 0 := by
      rw [pow_zero] at h1
      omega
    subst he0
    rfl
  | _ + 1, 0, e, _, h2 => by
    have he0 : e = 0 := by
      rw [pow_zero] at h2
      omega
    subst he0
    rfl
  | fuel₁ + 1, fuel₂ + 1, e, h1, h2 => by
    simp only [powCoordsAux]
    by_cases he : e = 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      have hlt1 : e / 2 < 2 ^ fuel₁ := by
        rw [pow_succ'] at h1
        omega
      have hlt2 : e / 2 < 2 ^ fuel₂ := by
        rw [pow_succ'] at h2
        omega
      rw [powCoordsAux_eq_of_lt_two_pow n a p hlt1 hlt2]

/-- Computable binary square-and-multiply exponentiation of coordinate triples `(s, t, u)` in
`ModRing n (depressedCubic a)`. -/
def powCoords (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) (e : ℕ) :
    ZMod n × ZMod n × ZMod n :=
  powCoordsAux n a p e e

/-- Logarithmic-fuel reduction for `powCoords`: whenever `e < 2 ^ fuel`, `powCoords n a p e`
agrees with `powCoordsAux n a p fuel e` (enabling `fuel`-step kernel evaluation). -/
theorem powCoords_eq_powCoordsAux (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n)
    {fuel e : ℕ} (h : e < 2 ^ fuel) :
    powCoords n a p e = powCoordsAux n a p fuel e :=
  powCoordsAux_eq_of_lt_two_pow n a p Nat.lt_two_pow_self h

/-- Recursive unfolding of `CubicCompositeTest.powCoords`. -/
theorem powCoords_def (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) (e : ℕ) :
    powCoords n a p e =
      if e = 0 then
        (0, 0, 1)
      else
        let half := powCoords n a p (e / 2)
        let sq := mulCoords n a half half
        if e % 2 = 1 then mulCoords n a sq p else sq := by
  rcases e with _ | k
  · simp [powCoords, powCoordsAux]
  · simp only [powCoords, powCoordsAux, Nat.succ_ne_zero, ↓reduceIte]
    have hlt_k : (k + 1) / 2 < 2 ^ k := by
      have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have hhalf : powCoordsAux n a p k ((k + 1) / 2) =
        powCoordsAux n a p ((k + 1) / 2) ((k + 1) / 2) :=
      powCoordsAux_eq_of_lt_two_pow n a p hlt_k Nat.lt_two_pow_self
    rw [hhalf]

/-- `powCoords` at exponent `0` returns `(0, 0, 1)`. -/
@[simp]
theorem powCoords_zero (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) :
    powCoords n a p 0 = (0, 0, 1) :=
  rfl

/-- `powCoords` at exponent `1` returns `p`. -/
@[simp]
theorem powCoords_one (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) :
    powCoords n a p 1 = p := by
  rw [powCoords_def]
  simp

/-- `ofCoords` intertwines `powCoords` with exponentiation in `ModRing n (depressedCubic a)`. -/
@[simp, grind =]
theorem ofCoords_powCoords (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) (e : ℕ) :
    ofCoords n a (powCoords n a p e).1 (powCoords n a p e).2.1 (powCoords n a p e).2.2 =
      ofCoords n a p.1 p.2.1 p.2.2 ^ e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [powCoords_def]
    by_cases he : e = 0
    · subst he
      simp
    · simp only [he, ↓reduceIte]
      have hlt : e / 2 < e := by omega
      have hhalf := ih (e / 2) hlt
      by_cases hmod : e % 2 = 1
      · simp only [hmod, ↓reduceIte, ofCoords_mulCoords, hhalf, ← pow_add, ← pow_succ]
        congr 1
        omega
      · simp only [hmod, ↓reduceIte, ofCoords_mulCoords, hhalf, ← pow_add]
        congr 1
        omega

/-- Evaluating `powCoords n a (0, 1, 0) e` via `ofCoords` computes
`modX n (depressedCubic a) ^ e`. -/
theorem powCoords_modX_eq (n : ℕ) (a : ℤ) (e : ℕ) :
    ofCoords n a (powCoords n a (0, 1, 0) e).1 (powCoords n a (0, 1, 0) e).2.1
      (powCoords n a (0, 1, 0) e).2.2 = modX n (depressedCubic a) ^ e := by
  rw [ofCoords_powCoords, ofCoords_zero_one_zero]

/-- Addition law in the exponent for `powCoords`:
`powCoords n a p (e₁ + e₂) = mulCoords n a (powCoords n a p e₁) (powCoords n a p e₂)`. -/
theorem powCoords_add (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) (e₁ e₂ : ℕ) :
    powCoords n a p (e₁ + e₂) = mulCoords n a (powCoords n a p e₁) (powCoords n a p e₂) := by
  have heq :
      ofCoords n a (powCoords n a p (e₁ + e₂)).1 (powCoords n a p (e₁ + e₂)).2.1
          (powCoords n a p (e₁ + e₂)).2.2 =
        ofCoords n a (mulCoords n a (powCoords n a p e₁) (powCoords n a p e₂)).1
          (mulCoords n a (powCoords n a p e₁) (powCoords n a p e₂)).2.1
          (mulCoords n a (powCoords n a p e₁) (powCoords n a p e₂)).2.2 := by
    rw [ofCoords_powCoords, ofCoords_mulCoords, ofCoords_powCoords, ofCoords_powCoords, pow_add]
  obtain ⟨h1, h2, h3⟩ := ofCoords_injective heq
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Multiplication law in the exponent for `powCoords`:
`powCoords n a p (e₁ * e₂) = powCoords n a (powCoords n a p e₁) e₂`. -/
theorem powCoords_mul (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) (e₁ e₂ : ℕ) :
    powCoords n a p (e₁ * e₂) = powCoords n a (powCoords n a p e₁) e₂ := by
  have heq :
      ofCoords n a (powCoords n a p (e₁ * e₂)).1 (powCoords n a p (e₁ * e₂)).2.1
          (powCoords n a p (e₁ * e₂)).2.2 =
        ofCoords n a (powCoords n a (powCoords n a p e₁) e₂).1
          (powCoords n a (powCoords n a p e₁) e₂).2.1
          (powCoords n a (powCoords n a p e₁) e₂).2.2 := by
    rw [ofCoords_powCoords, ofCoords_powCoords, ofCoords_powCoords, pow_mul]
  obtain ⟨h1, h2, h3⟩ := ofCoords_injective heq
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Coordinate extraction `(coords n a).symm` on `modX n (depressedCubic a) ^ e` equals
`powCoords n a (0, 1, 0) e`. -/
theorem coords_symm_modX_pow (n : ℕ) (a : ℤ) (e : ℕ) :
    (coords n a).symm (modX n (depressedCubic a) ^ e) = powCoords n a (0, 1, 0) e := by
  rw [← powCoords_modX_eq, coords_symm_ofCoords]

/-- Coordinate characterization of `modX n (depressedCubic a) ^ e = 1` via `powCoords`. -/
theorem modX_pow_eq_one_iff_powCoords (n : ℕ) (a : ℤ) (e : ℕ) :
    modX n (depressedCubic a) ^ e = 1 ↔ powCoords n a (0, 1, 0) e = (0, 0, 1) := by
  rw [← powCoords_modX_eq, ← ofCoords_zero_zero_one n a, ofCoords_eq_ofCoords_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (Prod.ext h2 h3),
    fun h ↦ ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.snd ∘ Prod.snd) h⟩⟩

/-- Computable coordinate triple of `B ^ 2 + B + 1` in `ModRing n (depressedCubic a)` from the
coordinate triple `b` of `B`. -/
def reinforcementCoordsLhs (n : ℕ) (a : ℤ) (b : ZMod n × ZMod n × ZMod n) :
    ZMod n × ZMod n × ZMod n :=
  let b2 := mulCoords n a b b
  (b2.1 + b.1, b2.2.1 + b.2.1, b2.2.2 + b.2.2 + 1)

/-- Definitional expansion of `CubicCompositeTest.reinforcementCoordsLhs`. -/
theorem reinforcementCoordsLhs_def (n : ℕ) (a : ℤ) (b : ZMod n × ZMod n × ZMod n) :
    reinforcementCoordsLhs n a b =
      ((mulCoords n a b b).1 + b.1, (mulCoords n a b b).2.1 + b.2.1,
        (mulCoords n a b b).2.2 + b.2.2 + 1) := rfl

/-- `ofCoords` maps `reinforcementCoordsLhs n a b` to `B ^ 2 + B + 1` for
`B = ofCoords n a b.1 b.2.1 b.2.2`. -/
@[simp, grind =]
theorem ofCoords_reinforcementCoordsLhs (n : ℕ) (a : ℤ) (b : ZMod n × ZMod n × ZMod n) :
    ofCoords n a (reinforcementCoordsLhs n a b).1 (reinforcementCoordsLhs n a b).2.1
      (reinforcementCoordsLhs n a b).2.2 =
      ofCoords n a b.1 b.2.1 b.2.2 ^ 2 + ofCoords n a b.1 b.2.1 b.2.2 + 1 := by
  rw [reinforcementCoordsLhs_def, sq, ← ofCoords_mulCoords, ← ofCoords_zero_zero_one n a,
    ofCoords_add, ofCoords_add]
  simp

/-- Coordinate characterization of the Section 5 reinforcement congruence
`B ^ 2 + B + 1 = -x ^ 2 + x + a` for `B = modX n (depressedCubic a) ^ e` via `powCoords` and
`reinforcementCoordsLhs`. -/
theorem reinforcement_modX_pow_iff_powCoords (n : ℕ) (a : ℤ) (e : ℕ) :
    (modX n (depressedCubic a) ^ e) ^ 2 + modX n (depressedCubic a) ^ e + 1 =
        -(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
          (a : ModRing n (depressedCubic a)) ↔
      reinforcementCoordsLhs n a (powCoords n a (0, 1, 0) e) = (-1, 1, (a : ZMod n)) := by
  have hlhs : (modX n (depressedCubic a) ^ e) ^ 2 + modX n (depressedCubic a) ^ e + 1 =
      ofCoords n a (reinforcementCoordsLhs n a (powCoords n a (0, 1, 0) e)).1
        (reinforcementCoordsLhs n a (powCoords n a (0, 1, 0) e)).2.1
        (reinforcementCoordsLhs n a (powCoords n a (0, 1, 0) e)).2.2 := by
    rw [ofCoords_reinforcementCoordsLhs, powCoords_modX_eq]
  have hrhs : -(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
      (a : ModRing n (depressedCubic a)) = ofCoords n a (-1) 1 (a : ZMod n) := by
    simp only [ofCoords_def, map_neg, map_one, of_intCast_zmod]
    ring
  rw [hlhs, hrhs, ofCoords_eq_ofCoords_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (Prod.ext h2 h3),
    fun h ↦ ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.snd ∘ Prod.snd) h⟩⟩

end ComputableCoords

/-! ### 2. Characteristic of `ModRing` and Section 4 Necessary Prime Condition -/

section Section4PrimeAndWitness

/-- For every `n : ℕ` and `a : ℤ`, `ModRing n (depressedCubic a)` has characteristic `n`. -/
theorem charP_modRing_depressedCubic (n : ℕ) (a : ℤ) :
    CharP (ModRing n (depressedCubic a)) n := by
  refine ⟨fun k ↦ ?_⟩
  have hk : (k : ModRing n (depressedCubic a)) = ofCoords n a 0 0 (k : ZMod n) := by
    simp [ofCoords_def]
  rw [hk, ← ofCoords_zero_zero_zero n a, ofCoords_eq_ofCoords_iff]
  simp [CharP.cast_eq_zero_iff (ZMod n) n k]

/-- Characteristic `n` instance on `ModRing n (depressedCubic a)`. -/
instance instCharPModRingDepressedCubic (n : ℕ) (a : ℤ) :
    CharP (ModRing n (depressedCubic a)) n :=
  charP_modRing_depressedCubic n a

/-- Factored cubic relation `x ^ 3 = a * (x + 1)` in `ModRing n (depressedCubic a)`
(Section 5, line 3 of the derivation). -/
theorem modX_pow_three_eq_mul_add_one (n : ℕ) (a : ℤ) :
    modX n (depressedCubic a) ^ 3 =
      (a : ModRing n (depressedCubic a)) * (modX n (depressedCubic a) + 1) := by
  rw [modX_pow_three']
  ring

/-- Fermat's Little Theorem on integer scalars inside `ModRing n f` for prime `n`:
`(a : ModRing n f) ^ n = (a : ModRing n f)`. -/
theorem intCast_pow_prime_modRing {n : ℕ} [Fact n.Prime] (f : ℤ[X]) (a : ℤ) :
    (a : ModRing n f) ^ n = (a : ModRing n f) := by
  rw [← of_intCast_zmod, ← map_pow, ZMod.pow_card, of_intCast_zmod]

/-- For prime `n`, `x ^ (3 * n) = a * (x ^ n + 1)` in `ModRing n (depressedCubic a)`
(Section 5, lines 4–6 of the derivation). -/
theorem modX_pow_three_mul_prime {n : ℕ} [Fact n.Prime] (a : ℤ) :
    modX n (depressedCubic a) ^ (3 * n) =
      (a : ModRing n (depressedCubic a)) * (modX n (depressedCubic a) ^ n + 1) := by
  calc
    modX n (depressedCubic a) ^ (3 * n)
        = (modX n (depressedCubic a) ^ 3) ^ n := pow_mul _ 3 n
    _ = ((a : ModRing n (depressedCubic a)) * (modX n (depressedCubic a) + 1)) ^ n := by
          rw [modX_pow_three_eq_mul_add_one]
    _ = (a : ModRing n (depressedCubic a)) ^ n * (modX n (depressedCubic a) + 1) ^ n :=
          mul_pow _ _ n
    _ = (a : ModRing n (depressedCubic a)) * (modX n (depressedCubic a) ^ n + 1) := by
          rw [intCast_pow_prime_modRing, add_pow_char, one_pow]

/-- Section 4 necessary prime condition: for prime `n` and any `a : ℤ`,
`x ^ (3 * n) - a * x ^ n - a = 0` in `ModRing n (depressedCubic a)`. -/
theorem modX_pow_three_mul_sub_eq_zero_of_prime {n : ℕ} [Fact n.Prime] (a : ℤ) :
    modX n (depressedCubic a) ^ (3 * n) -
        (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ n -
        (a : ModRing n (depressedCubic a)) = 0 := by
  rw [modX_pow_three_mul_prime]
  ring

/-- The Section 4 witness parameter `69121405197` lies in the parametric family `paramA` at
`k = 262910`. -/
theorem paramA_262910 : paramA 262910 = 69121405197 := by
  rw [paramA_def]
  norm_num

private lemma powCoords_step8 {n : ℕ} {a : ℤ} {p q_val r_val : ZMod n × ZMod n × ZMod n}
    {q r e : ℕ} (he : e = q * 8 + r) (hq : powCoords n a p q = q_val)
    (hstep : mulCoords n a (powCoords n a q_val 8) (powCoords n a p r) = r_val) :
    powCoords n a p e = r_val := by
  rw [he, powCoords_add, powCoords_mul, hq, hstep]

private lemma witness_modX_pow_2833_eq_zero :
    modX 2833 (depressedCubic 69121405197) ^ (3 * 13040299) -
        (69121405197 : ModRing 2833 (depressedCubic 69121405197)) *
          modX 2833 (depressedCubic 69121405197) ^ 13040299 -
        (69121405197 : ModRing 2833 (depressedCubic 69121405197)) = 0 := by
  have hp1 : powCoords 2833 69121405197 (0, 1, 0) 13040299 = (1701, 1700, 2266) :=
    powCoords_step8 (q := 1630037) (r := 3) (q_val := (1236, 980, 618)) (by norm_num)
      (powCoords_step8 (q := 203754) (r := 5) (q_val := (2381, 302, 151)) (by norm_num)
        (powCoords_step8 (q := 25469) (r := 2) (q_val := (410, 2219, 205)) (by norm_num)
          (powCoords_step8 (q := 3183) (r := 5) (q_val := (1697, 1701, 2269)) (by norm_num)
            (powCoords_step8 (q := 397) (r := 7) (q_val := (2064, 2571, 1032)) (by norm_num)
              (powCoords_step8 (q := 49) (r := 5) (q_val := (400, 2234, 200)) (by norm_num)
                (powCoords_step8 (q := 6) (r := 1) (q_val := (2125, 1417, 2125)) (by norm_num)
                  (by decide) (by decide))
                (by decide))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide)
  have hx1 : modX 2833 (depressedCubic 69121405197) ^ 13040299 =
      ofCoords 2833 69121405197 1701 1700 2266 := by
    rw [← powCoords_modX_eq, hp1]
  have hp3 : powCoords 2833 69121405197 (1701, 1700, 2266) 3 = (2267, 850, 2550) := by decide
  have hx3 : modX 2833 (depressedCubic 69121405197) ^ (3 * 13040299) =
      ofCoords 2833 69121405197 2267 850 2550 := by
    rw [mul_comm, pow_mul, hx1, ← ofCoords_powCoords 2833 69121405197 (1701, 1700, 2266) 3, hp3]
  have ha_zmod : ((69121405197 : ℤ) : ZMod 2833) = 1417 := by decide
  have hrhs : (69121405197 : ModRing 2833 (depressedCubic 69121405197)) *
        ofCoords 2833 69121405197 1701 1700 2266 +
        (69121405197 : ModRing 2833 (depressedCubic 69121405197)) =
      ofCoords 2833 69121405197 2267 850 2550 := by
    rw [← Int.cast_ofNat (R := ModRing 2833 (depressedCubic 69121405197)) 69121405197,
      ← intCast_zmod_smul_eq_mul, ha_zmod, ofCoords_smul]
    have ha_const : ((69121405197 : ℤ) : ModRing 2833 (depressedCubic 69121405197)) =
        ofCoords 2833 69121405197 0 0 1417 := by
      rw [← of_intCast_zmod, ha_zmod]
      simp [ofCoords_def]
    rw [ha_const, ofCoords_add]
    have h1 : (1417 : ZMod 2833) * 1701 + 0 = 2267 := by decide
    have h2 : (1417 : ZMod 2833) * 1700 + 0 = 850 := by decide
    have h3 : (1417 : ZMod 2833) * 2266 + 1417 = 2550 := by decide
    rw [h1, h2, h3]
  rw [hx3, hx1]
  linear_combination -hrhs

private lemma witness_modX_pow_4603_eq_zero :
    modX 4603 (depressedCubic 69121405197) ^ (3 * 13040299) -
        (69121405197 : ModRing 4603 (depressedCubic 69121405197)) *
          modX 4603 (depressedCubic 69121405197) ^ 13040299 -
        (69121405197 : ModRing 4603 (depressedCubic 69121405197)) = 0 := by
  have hdvd : (4603 : ℤ) ∣ 69121405197 := ⟨15016599, by norm_num⟩
  have ha0_int : ((69121405197 : ℤ) : ModRing 4603 (depressedCubic 69121405197)) = 0 :=
    intCast_eq_zero_of_dvd _ hdvd
  have ha0 : (69121405197 : ModRing 4603 (depressedCubic 69121405197)) = 0 := by
    simpa using ha0_int
  have hx3 : modX 4603 (depressedCubic 69121405197) ^ 3 = 0 := by
    rw [modX_pow_three', ha0_int]
    ring
  have hx3n : modX 4603 (depressedCubic 69121405197) ^ (3 * 13040299) = 0 := by
    rw [pow_mul, hx3, zero_pow (by norm_num)]
  rw [hx3n, ha0]
  ring

private lemma witness_modX_pow_crt_aux {n : ℕ} (hn : n = 2833 * 4603) :
    modX n (depressedCubic 69121405197) ^ (3 * 13040299) -
        (69121405197 : ModRing n (depressedCubic 69121405197)) *
          modX n (depressedCubic 69121405197) ^ 13040299 -
        (69121405197 : ModRing n (depressedCubic 69121405197)) = 0 := by
  subst hn
  have hcop : Nat.Coprime 2833 4603 := by norm_num
  apply (modRingChineseRemainder hcop (depressedCubic 69121405197)).injective
  rw [map_zero, Prod.ext_iff]
  constructor
  · rw [fst_modRingChineseRemainder]
    simp only [map_sub, map_pow, map_mul, map_ofNat, modRingCastHom_modX, Prod.fst_zero]
    exact witness_modX_pow_2833_eq_zero
  · rw [snd_modRingChineseRemainder]
    simp only [map_sub, map_pow, map_mul, map_ofNat, modRingCastHom_modX, Prod.snd_zero]
    exact witness_modX_pow_4603_eq_zero

/-- In `ModRing 13040299 (depressedCubic 69121405197)`, the composite integer
`n = 13040299 = 2833 * 4603` satisfies the Section 4 necessary prime congruence
`x ^ (3 * n) - a * x ^ n - a = 0`. -/
theorem witness_modX_pow_13040299_eq_zero :
    modX 13040299 (depressedCubic 69121405197) ^ (3 * 13040299) -
        (69121405197 : ModRing 13040299 (depressedCubic 69121405197)) *
          modX 13040299 (depressedCubic 69121405197) ^ 13040299 -
        (69121405197 : ModRing 13040299 (depressedCubic 69121405197)) = 0 :=
  witness_modX_pow_crt_aux (by norm_num)

/-- Complete Section 4 composite pseudoprime witness (`n = 13040299`, `a = 69121405197`):
`a = paramA 262910`, `13040299` is composite, `x ^ (3 * n) - a * x ^ n - a = 0` holds in
`ModRing 13040299 (depressedCubic 69121405197)`, and the third g.c.d. check
`Nat.gcd (2 * a - 1) n = 2833` detects the nontrivial factor `2833` of `13040299`. -/
theorem witness_modX_pow_13040299 :
    paramA 262910 = 69121405197 ∧
      ¬ Nat.Prime 13040299 ∧
      Nat.gcd (2 * 69121405197 - 1) 13040299 = 2833 ∧
      modX 13040299 (depressedCubic 69121405197) ^ (3 * 13040299) -
          (69121405197 : ModRing 13040299 (depressedCubic 69121405197)) *
            modX 13040299 (depressedCubic 69121405197) ^ 13040299 -
          (69121405197 : ModRing 13040299 (depressedCubic 69121405197)) = 0 :=
  ⟨paramA_262910, composite_witness_13040299.1, composite_witness_13040299.2.1,
    witness_modX_pow_13040299_eq_zero⟩

end Section4PrimeAndWitness

/-! ### 3. Section 5 Reinforcement Derivation in `ModRing n (depressedCubic a)` -/

section Section5Derivation

/-- Unconditional ring identity `x ^ 2 * (-x ^ 2 + x + a) = a` in
`ModRing n (depressedCubic a)` (Section 5, lines 14–17 of the derivation). -/
theorem modX_pow_two_mul_reinforcement_rhs (n : ℕ) (a : ℤ) :
    modX n (depressedCubic a) ^ 2 *
        (-(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
          (a : ModRing n (depressedCubic a))) =
      (a : ModRing n (depressedCubic a)) := by
  have hx3 := modX_pow_three' n a
  have hx4 : modX n (depressedCubic a) ^ 4 =
      (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 +
        (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) := by
    rw [modX_pow_four, intCast_zmod_smul_eq_mul, intCast_zmod_smul_eq_mul]
  calc
    modX n (depressedCubic a) ^ 2 *
        (-(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
          (a : ModRing n (depressedCubic a)))
        = -(modX n (depressedCubic a) ^ 4) + modX n (depressedCubic a) ^ 3 +
            (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 := by ring
    _ = -((a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 +
            (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a)) +
          ((a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) +
            (a : ModRing n (depressedCubic a))) +
          (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 := by
        rw [hx4, hx3]
    _ = (a : ModRing n (depressedCubic a)) := by ring

/-- When `Int.gcd a n = 1` (so `modX n (depressedCubic a)` is a unit), any element `B` of
`ModRing n (depressedCubic a)` satisfies the reinforcement equation
`B ^ 2 + B + 1 = -x ^ 2 + x + a` if and only if `x ^ 2 * (B ^ 2 + B + 1) = a`
(Section 5, equivalence between `(**)` and line 13). -/
theorem reinforcement_iff_pow_two_mul_eq {n : ℕ} {a : ℤ} (hgcd : Int.gcd a n = 1)
    (B : ModRing n (depressedCubic a)) :
    B ^ 2 + B + 1 =
        -(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
          (a : ModRing n (depressedCubic a)) ↔
      modX n (depressedCubic a) ^ 2 * (B ^ 2 + B + 1) =
        (a : ModRing n (depressedCubic a)) := by
  have hx2 : IsUnit (modX n (depressedCubic a) ^ 2) :=
    (isUnit_modX_of_gcd_eq_one hgcd).pow 2
  rw [← hx2.mul_right_inj, modX_pow_two_mul_reinforcement_rhs]

/-- For every `n ≠ 1` and `a : ℤ`, `B = 1` never satisfies the reinforcement congruence
`B ^ 2 + B + 1 = -x ^ 2 + x + a` in `ModRing n (depressedCubic a)`. -/
theorem reinforcement_ne_of_eq_one {n : ℕ} (hn : n ≠ 1) (a : ℤ)
    {B : ModRing n (depressedCubic a)} (hB : B = 1) :
    B ^ 2 + B + 1 ≠
      -(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
        (a : ModRing n (depressedCubic a)) := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
  rw [hB]
  intro heq
  have hlhs : (1 : ModRing n (depressedCubic a)) ^ 2 + 1 + 1 = ofCoords n a 0 0 3 := by
    simp only [ofCoords_def, map_zero, zero_mul, zero_add, map_ofNat]
    ring
  have hrhs : -(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
      (a : ModRing n (depressedCubic a)) = ofCoords n a (-1) 1 (a : ZMod n) := by
    simp only [ofCoords_def, map_neg, map_one, of_intCast_zmod]
    ring
  rw [hlhs, hrhs] at heq
  have h01 : (0 : ZMod n) = 1 := (ofCoords_injective heq).2.1
  exact zero_ne_one h01

/-- For prime `n`, `x ^ (3 * n) - x ^ 3 = a * (x ^ n - x)` in `ModRing n (depressedCubic a)`
(Section 5, lines 7–8 of the derivation). -/
theorem modX_pow_three_mul_sub_pow_three {n : ℕ} [Fact n.Prime] (a : ℤ) :
    modX n (depressedCubic a) ^ (3 * n) - modX n (depressedCubic a) ^ 3 =
      (a : ModRing n (depressedCubic a)) *
        (modX n (depressedCubic a) ^ n - modX n (depressedCubic a)) := by
  rw [modX_pow_three_mul_prime, modX_pow_three_eq_mul_add_one]
  ring

/-- For prime `n` and `B = x ^ (n - 1)`, `x ^ 3 * (B ^ 3 - 1) = a * x * (B - 1)` in
`ModRing n (depressedCubic a)` (Section 5, lines 9–10 of the derivation). -/
theorem modX_pow_three_mul_B_cube_sub_one {n : ℕ} [Fact n.Prime] (a : ℤ) :
    let B := modX n (depressedCubic a) ^ (n - 1)
    modX n (depressedCubic a) ^ 3 * (B ^ 3 - 1) =
      (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) * (B - 1) := by
  dsimp only
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (Fact.out : n.Prime).one_le
  have hxB : modX n (depressedCubic a) * modX n (depressedCubic a) ^ (n - 1) =
      modX n (depressedCubic a) ^ n := by
    rw [← pow_succ', hn1]
  have hxB3 : modX n (depressedCubic a) ^ 3 * (modX n (depressedCubic a) ^ (n - 1)) ^ 3 =
      modX n (depressedCubic a) ^ (3 * n) := by
    rw [← mul_pow, hxB, mul_comm 3 n, pow_mul]
  calc
    modX n (depressedCubic a) ^ 3 * ((modX n (depressedCubic a) ^ (n - 1)) ^ 3 - 1)
        = modX n (depressedCubic a) ^ 3 * (modX n (depressedCubic a) ^ (n - 1)) ^ 3 -
            modX n (depressedCubic a) ^ 3 := by ring
    _ = modX n (depressedCubic a) ^ (3 * n) - modX n (depressedCubic a) ^ 3 := by rw [hxB3]
    _ = (a : ModRing n (depressedCubic a)) *
          (modX n (depressedCubic a) ^ n - modX n (depressedCubic a)) :=
        modX_pow_three_mul_sub_pow_three a
    _ = (a : ModRing n (depressedCubic a)) *
          (modX n (depressedCubic a) * modX n (depressedCubic a) ^ (n - 1) -
            modX n (depressedCubic a)) := by rw [hxB]
    _ = (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) *
          (modX n (depressedCubic a) ^ (n - 1) - 1) := by ring

/-- For prime `n` with `Int.gcd a n = 1` and `B = x ^ (n - 1)`,
`x ^ 2 * (B ^ 3 - 1) = a * (B - 1)` in `ModRing n (depressedCubic a)`
(Section 5, line 11 of the derivation, dividing by `x`). -/
theorem modX_sq_mul_B_cube_sub_one {n : ℕ} [Fact n.Prime] {a : ℤ} (hgcd : Int.gcd a n = 1) :
    let B := modX n (depressedCubic a) ^ (n - 1)
    modX n (depressedCubic a) ^ 2 * (B ^ 3 - 1) =
      (a : ModRing n (depressedCubic a)) * (B - 1) := by
  dsimp only
  apply (isUnit_modX_of_gcd_eq_one hgcd).mul_right_inj.mp
  calc
    modX n (depressedCubic a) *
        (modX n (depressedCubic a) ^ 2 * ((modX n (depressedCubic a) ^ (n - 1)) ^ 3 - 1))
        = modX n (depressedCubic a) ^ 3 *
            ((modX n (depressedCubic a) ^ (n - 1)) ^ 3 - 1) := by ring
    _ = (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) *
          (modX n (depressedCubic a) ^ (n - 1) - 1) := modX_pow_three_mul_B_cube_sub_one a
    _ = modX n (depressedCubic a) *
          ((a : ModRing n (depressedCubic a)) *
            (modX n (depressedCubic a) ^ (n - 1) - 1)) := by ring

/-- For prime `n` with `Int.gcd a n = 1` and `B = x ^ (n - 1)`,
`x ^ 2 * (B - 1) * (B ^ 2 + B + 1) = a * (B - 1)` in `ModRing n (depressedCubic a)`
(Section 5, line 12 of the derivation, factoring `B ^ 3 - 1`). -/
theorem modX_sq_mul_B_sub_one_mul {n : ℕ} [Fact n.Prime] {a : ℤ} (hgcd : Int.gcd a n = 1) :
    let B := modX n (depressedCubic a) ^ (n - 1)
    modX n (depressedCubic a) ^ 2 * (B - 1) * (B ^ 2 + B + 1) =
      (a : ModRing n (depressedCubic a)) * (B - 1) := by
  dsimp only
  calc
    modX n (depressedCubic a) ^ 2 * (modX n (depressedCubic a) ^ (n - 1) - 1) *
        ((modX n (depressedCubic a) ^ (n - 1)) ^ 2 + modX n (depressedCubic a) ^ (n - 1) + 1)
        = modX n (depressedCubic a) ^ 2 *
            ((modX n (depressedCubic a) ^ (n - 1)) ^ 3 - 1) := by ring
    _ = (a : ModRing n (depressedCubic a)) * (modX n (depressedCubic a) ^ (n - 1) - 1) :=
        modX_sq_mul_B_cube_sub_one hgcd

/-- Section 5 reinforcement under unit hypotheses: if `n` is prime, `Int.gcd a n = 1` (so `x` is a
unit), and `B - 1` is a unit for `B = x ^ (n - 1)`, then `B ^ 2 + B + 1 = -x ^ 2 + x + a` in
`ModRing n (depressedCubic a)`. -/
theorem reinforcement_of_isUnit_sub_one {n : ℕ} [Fact n.Prime] {a : ℤ}
    (hgcd : Int.gcd a n = 1) (hB : IsUnit (modX n (depressedCubic a) ^ (n - 1) - 1)) :
    let B := modX n (depressedCubic a) ^ (n - 1)
    B ^ 2 + B + 1 =
      -(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
        (a : ModRing n (depressedCubic a)) := by
  dsimp only
  rw [reinforcement_iff_pow_two_mul_eq hgcd]
  apply hB.mul_left_inj.mp
  calc
    modX n (depressedCubic a) ^ 2 *
        ((modX n (depressedCubic a) ^ (n - 1)) ^ 2 + modX n (depressedCubic a) ^ (n - 1) + 1) *
        (modX n (depressedCubic a) ^ (n - 1) - 1)
        = modX n (depressedCubic a) ^ 2 * (modX n (depressedCubic a) ^ (n - 1) - 1) *
            ((modX n (depressedCubic a) ^ (n - 1)) ^ 2 +
              modX n (depressedCubic a) ^ (n - 1) + 1) := by ring
    _ = (a : ModRing n (depressedCubic a)) * (modX n (depressedCubic a) ^ (n - 1) - 1) :=
        modX_sq_mul_B_sub_one_mul hgcd

end Section5Derivation

/-! ### 4. Section 5 Algebraic Prime Dichotomy for `paramA k` -/

section PrimeDichotomy

/-- Over any commutative ring `R`, if `r ^ 3 - a * r - a = 0`, then `X ^ 3 - C a * X - C a`
factors as `(X - C r) * (X ^ 2 + C r * X + C (r ^ 2 - a))`. -/
theorem depressedCubic_factor_of_root {R : Type*} [CommRing R] {a r : R}
    (hr : r ^ 3 - a * r - a = 0) :
    X ^ 3 - C a * X - C a = (X - C r) * (X ^ 2 + C r * X + C (r ^ 2 - a)) := by
  have h0 : C (r ^ 3 - a * r - a) = (0 : R[X]) := by rw [hr, map_zero]
  simp only [map_sub, map_pow, map_mul] at h0 ⊢
  linear_combination h0

/-- Discriminant syzygy for the depressed cubic quotient quadratic: over any commutative ring `R`,
any root `r` of `r ^ 3 - a * r - a = 0` satisfies
`(3 * r ^ 2 - a) ^ 2 * (4 * a - 3 * r ^ 2) = a ^ 2 * (4 * a - 27)`. -/
theorem depressedCubic_root_quadDisc_syzygy {R : Type*} [CommRing R] {a r : R}
    (hr : r ^ 3 - a * r - a = 0) :
    (3 * r ^ 2 - a) ^ 2 * (4 * a - 3 * r ^ 2) = a ^ 2 * (4 * a - 27) := by
  linear_combination -27 * (r ^ 3 - a * r + a) * hr

private lemma gcd_paramA_and_disc_of_mul {k : ℤ} {n : ℕ}
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) :
    Int.gcd (paramA k) n = 1 ∧ Int.gcd (2 * k - 1) n = 1 := by
  have hcop : IsCoprime (paramA k * (2 * k - 1)) (n : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  exact ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_left,
    Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_right⟩

private lemma zmod_intCast_ne_zero_of_gcd_eq_one {n : ℕ} [Nontrivial (ZMod n)] {m : ℤ}
    (hgcd : Int.gcd m n = 1) : (m : ZMod n) ≠ 0 := by
  have hu : IsUnit (m : ZMod n) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    exact hgcd
  exact hu.ne_zero

private lemma isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {u v : K} (huv : u ≠ v) :
    IsCoprime (X - C u) (X - C v) := by
  refine ⟨C (v - u)⁻¹, -C (v - u)⁻¹, ?_⟩
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  calc
    C (v - u)⁻¹ * (X - C u) + -C (v - u)⁻¹ * (X - C v)
        = C (v - u)⁻¹ * (C v - C u) := by ring
    _ = C (v - u)⁻¹ * C (v - u) := by rw [← map_sub]
    _ = C ((v - u)⁻¹ * (v - u)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hvu, map_one]

private lemma modPoly_depressedCubic_eq_X_cube {n : ℕ} (a : ℤ) :
    modPoly n (depressedCubic a) = X ^ 3 - C (a : ZMod n) * X - C (a : ZMod n) := by
  simp only [depressedCubic_def, modPoly_sub, modPoly_pow, modPoly_X, modPoly_mul, modPoly_C]

private lemma not_isRoot_modPoly_two_paramA (k : ℤ) (r : ZMod 2) :
    ¬ (modPoly 2 (depressedCubic (paramA k))).IsRoot r := by
  obtain ⟨m, hm⟩ := odd_paramA k
  have ham : (paramA k : ZMod 2) = 1 := by
    rw [hm]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  rw [modPoly_depressedCubic_eq_X_cube, ham, IsRoot.def]
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_mul]
  fin_cases r <;> decide

private lemma modPoly_paramA_splits_three_distinct_of_isRoot {n : ℕ} [Fact n.Prime] (hn2 : n ≠ 2)
    {k : ℤ} (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) {r₁ : ZMod n}
    (hr₁ : (modPoly n (depressedCubic (paramA k))).IsRoot r₁) :
    ∃ r₂ r₃ : ZMod n,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧
      modPoly n (depressedCubic (paramA k)) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  obtain ⟨hgcd_a, hgcd_k⟩ := gcd_paramA_and_disc_of_mul hgcd
  set am : ZMod n := (paramA k : ZMod n)
  have ham0 : am ≠ 0 := zmod_intCast_ne_zero_of_gcd_eq_one hgcd_a
  have hdisc0 : 2 * (k : ZMod n) - 1 ≠ 0 := by
    have hcast : ((2 * k - 1 : ℤ) : ZMod n) ≠ 0 := zmod_intCast_ne_zero_of_gcd_eq_one hgcd_k
    simpa using hcast
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h20
    have hdvd : n ∣ 2 := (CharP.cast_eq_zero_iff (ZMod n) n 2).mp h20
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hn1 | rfl
    · exact (Fact.out : n.Prime).ne_one hn1
    · exact hn2 rfl
  have hr₁_eq : r₁ ^ 3 - am * r₁ - am = 0 := by
    have h := hr₁
    rw [modPoly_depressedCubic_eq_X_cube, IsRoot.def] at h
    simpa [am] using h
  have hsyz : (3 * r₁ ^ 2 - am) ^ 2 * (4 * am - 3 * r₁ ^ 2) =
      (am * (2 * (k : ZMod n) - 1)) ^ 2 := by
    rw [depressedCubic_root_quadDisc_syzygy hr₁_eq,
      show am = (paramA k : ZMod n) from rfl, four_mul_paramA_cast_sub_twentySeven]
    ring
  have hrhs_ne : (am * (2 * (k : ZMod n) - 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero ham0 hdisc0)
  have h3r_ne : 3 * r₁ ^ 2 - am ≠ 0 := by
    intro h0
    apply hrhs_ne
    rw [← hsyz, h0, zero_pow (by decide), zero_mul]
  let δ : ZMod n := am * (2 * (k : ZMod n) - 1) / (3 * r₁ ^ 2 - am)
  have hδ_ne : δ ≠ 0 := div_ne_zero (mul_ne_zero ham0 hdisc0) h3r_ne
  have hδ_sq : δ ^ 2 = 4 * am - 3 * r₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h3r_ne)
    calc
      (3 * r₁ ^ 2 - am) ^ 2 * δ ^ 2
          = ((3 * r₁ ^ 2 - am) * δ) ^ 2 := by ring
      _ = (am * (2 * (k : ZMod n) - 1)) ^ 2 := by
            rw [mul_div_cancel₀ _ h3r_ne]
      _ = (3 * r₁ ^ 2 - am) ^ 2 * (4 * am - 3 * r₁ ^ 2) := hsyz.symm
  let r₂ : ZMod n := (-r₁ + δ) / 2
  let r₃ : ZMod n := (-r₁ - δ) / 2
  have hsum : r₂ + r₃ = -r₁ := by
    dsimp [r₂, r₃]
    field_simp [h2]
    ring
  have hprod : r₂ * r₃ = r₁ ^ 2 - am := by
    have h4 : (2 : ZMod n) * 2 ≠ 0 := mul_ne_zero h2 h2
    apply mul_left_cancel₀ h4
    have hr2 : 2 * r₂ = -r₁ + δ := mul_div_cancel₀ _ h2
    have hr3 : 2 * r₃ = -r₁ - δ := mul_div_cancel₀ _ h2
    calc
      2 * 2 * (r₂ * r₃) = (2 * r₂) * (2 * r₃) := by ring
      _ = (-r₁ + δ) * (-r₁ - δ) := by rw [hr2, hr3]
      _ = r₁ ^ 2 - δ ^ 2 := by ring
      _ = r₁ ^ 2 - (4 * am - 3 * r₁ ^ 2) := by rw [hδ_sq]
      _ = 2 * 2 * (r₁ ^ 2 - am) := by ring
  have hquad : X ^ 2 + C r₁ * X + C (r₁ ^ 2 - am) = (X - C r₂) * (X - C r₃) := by
    have hc1 : C r₁ = -C (r₂ + r₃) := by
      have hr₁_sum : r₁ = -(r₂ + r₃) := by linear_combination hsum
      rw [hr₁_sum, map_neg]
    have hc0 : C (r₁ ^ 2 - am) = C (r₂ * r₃) := by rw [hprod]
    rw [hc1, hc0, map_add, map_mul]
    ring
  have hfac : modPoly n (depressedCubic (paramA k)) =
      (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [modPoly_depressedCubic_eq_X_cube, depressedCubic_factor_of_root hr₁_eq, hquad, mul_assoc]
  have hroot_ne_zero : ∀ r : ZMod n, (modPoly n (depressedCubic (paramA k))).eval r = 0 →
      r ≠ 0 := by
    intro r hr0 hzero
    subst hzero
    rw [modPoly_depressedCubic_eq_X_cube] at hr0
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, zero_pow (by decide : 3 ≠ 0),
      mul_zero, sub_zero, zero_sub, neg_eq_zero] at hr0
    exact ham0 hr0
  have hr₁0 : r₁ ≠ 0 := hroot_ne_zero r₁ hr₁
  have hr₂0 : r₂ ≠ 0 := by
    refine hroot_ne_zero r₂ ?_
    rw [hfac]
    simp
  have hr₃0 : r₃ ≠ 0 := by
    refine hroot_ne_zero r₃ ?_
    rw [hfac]
    simp
  have h1_ne : ∀ r : ZMod n, 2 * r = -r₁ + δ ∨ 2 * r = -r₁ - δ → r₁ ≠ r := by
    intro r hr heq
    have hsq : 9 * r₁ ^ 2 = 4 * am - 3 * r₁ ^ 2 := by
      rcases hr with hrpos | hrneg
      · rw [← heq] at hrpos
        have h3r : 3 * r₁ = δ := by linear_combination hrpos
        calc
          9 * r₁ ^ 2 = (3 * r₁) ^ 2 := by ring
          _ = δ ^ 2 := by rw [h3r]
          _ = 4 * am - 3 * r₁ ^ 2 := hδ_sq
      · rw [← heq] at hrneg
        have h3r : 3 * r₁ = -δ := by linear_combination hrneg
        calc
          9 * r₁ ^ 2 = (3 * r₁) ^ 2 := by ring
          _ = (-δ) ^ 2 := by rw [h3r]
          _ = δ ^ 2 := by ring
          _ = 4 * am - 3 * r₁ ^ 2 := hδ_sq
    have h40 : (2 : ZMod n) * 2 * (3 * r₁ ^ 2 - am) = 0 := by linear_combination hsq
    exact h3r_ne ((mul_eq_zero.mp h40).resolve_left (mul_ne_zero h2 h2))
  have h12 : r₁ ≠ r₂ := h1_ne r₂ (Or.inl (mul_div_cancel₀ _ h2))
  have h13 : r₁ ≠ r₃ := h1_ne r₃ (Or.inr (mul_div_cancel₀ _ h2))
  have h23 : r₂ ≠ r₃ := by
    intro heq
    have hr2 : 2 * r₂ = -r₁ + δ := mul_div_cancel₀ _ h2
    have hr3 : 2 * r₃ = -r₁ - δ := mul_div_cancel₀ _ h2
    rw [heq] at hr2
    have h2δ : 2 * δ = 0 := by
      calc
        2 * δ = (-r₁ + δ) - (-r₁ - δ) := by ring
        _ = 2 * r₃ - 2 * r₃ := by rw [← hr2, ← hr3]
        _ = 0 := sub_self _
    exact hδ_ne ((mul_eq_zero.mp h2δ).resolve_left h2)
  exact ⟨r₂, r₃, h12, h13, h23, hr₁0, hr₂0, hr₃0, hfac⟩

/-- Root branch of the Section 5 prime dichotomy: if `n` is prime,
`Int.gcd (paramA k * (2 * k - 1)) n = 1`, and `modPoly n (depressedCubic (paramA k))` has a root
in `ZMod n`, then `modX n (depressedCubic (paramA k)) ^ (n - 1) = 1`. -/
theorem prime_modX_pow_sub_one_eq_one_of_isRoot {n : ℕ} [Fact n.Prime] {k : ℤ}
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) {r : ZMod n}
    (hr : (modPoly n (depressedCubic (paramA k))).IsRoot r) :
    modX n (depressedCubic (paramA k)) ^ (n - 1) = 1 := by
  by_cases hn2 : n = 2
  · subst hn2
    exact False.elim (not_isRoot_modPoly_two_paramA k r hr)
  · obtain ⟨r₂, r₃, h12, h13, h23, hr10, hr20, hr30, hfac⟩ :=
      modPoly_paramA_splits_three_distinct_of_isRoot hn2 hgcd hr
    have hdvd_single : ∀ c : ZMod n, c ≠ 0 → (X - C c : (ZMod n)[X]) ∣ X ^ (n - 1) - 1 := by
      intro c hc
      rw [dvd_iff_isRoot, IsRoot.def]
      simp [ZMod.pow_card_sub_one_eq_one hc]
    have hd12 : (X - C r) * (X - C r₂) ∣ X ^ (n - 1) - 1 :=
      (isCoprime_X_sub_C_of_ne h12).mul_dvd (hdvd_single r hr10) (hdvd_single r₂ hr20)
    have hcop12_3 : IsCoprime ((X - C r) * (X - C r₂)) (X - C r₃) :=
      (isCoprime_X_sub_C_of_ne h13).mul_left (isCoprime_X_sub_C_of_ne h23)
    have hdvd_all : modPoly n (depressedCubic (paramA k)) ∣ X ^ (n - 1) - 1 := by
      rw [hfac]
      exact hcop12_3.mul_dvd hd12 (hdvd_single r₃ hr30)
    have hmk : AdjoinRoot.mk (modPoly n (depressedCubic (paramA k))) (X ^ (n - 1) - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hdvd_all
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, ← modX_def] at hmk
    exact sub_eq_zero.mp hmk

private lemma isUnit_adjoinRoot_of_irreducible {K : Type*} [Field K] {f : K[X]}
    (hf : Irreducible f) {z : AdjoinRoot f} (hz : z ≠ 0) : IsUnit z := by
  classical
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  have hndvd : ¬ f ∣ g := fun hdvd ↦ hz (AdjoinRoot.mk_eq_zero.mpr hdvd)
  let d := EuclideanDomain.gcd f g
  obtain ⟨q, hfq⟩ : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hd_unit : IsUnit d := by
    rcases hf.isUnit_or_isUnit hfq with hd | hq
    · exact hd
    · exfalso
      apply hndvd
      have hfd : f ∣ d := by
        obtain ⟨u, hu⟩ := hq
        refine ⟨↑u⁻¹, ?_⟩
        rw [hfq, ← hu, mul_assoc, Units.mul_inv, mul_one]
      exact dvd_trans hfd (EuclideanDomain.gcd_dvd_right f g)
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
  have hmk := congrArg (AdjoinRoot.mk f) hbez
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at hmk
  have hprod_unit : IsUnit (AdjoinRoot.mk f g * AdjoinRoot.mk f (EuclideanDomain.gcdB f g)) := by
    rw [← hmk]
    exact hd_unit.map (AdjoinRoot.mk f)
  exact isUnit_of_mul_isUnit_left hprod_unit

private lemma irreducible_modPoly_of_forall_not_isRoot {n : ℕ} [Fact n.Prime] (a : ℤ)
    (hno : ∀ r : ZMod n, ¬ (modPoly n (depressedCubic a)).IsRoot r) :
    Irreducible (modPoly n (depressedCubic a)) := by
  have hdeg : (modPoly n (depressedCubic a)).natDegree = 3 := modPoly_depressedCubic_natDegree a
  have hp0 : modPoly n (depressedCubic a) ≠ 0 := modPoly_depressedCubic_ne_zero a
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  exact hno r ((mem_roots hp0).mp hr)

/-- **Section 5 Prime Dichotomy for `paramA k`**: for every prime `n` and integer `k` with
`Int.gcd (paramA k * (2 * k - 1)) n = 1`, setting `B = x ^ (n - 1)` in
`ModRing n (depressedCubic (paramA k))`, either `B = 1` or
`B ^ 2 + B + 1 = -x ^ 2 + x + paramA k`. -/
theorem prime_dichotomy_paramA {n : ℕ} [Fact n.Prime] {k : ℤ}
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) :
    let B := modX n (depressedCubic (paramA k)) ^ (n - 1)
    B = 1 ∨
      B ^ 2 + B + 1 =
        -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
          (paramA k : ModRing n (depressedCubic (paramA k))) := by
  dsimp only
  by_cases hroot : ∃ r : ZMod n, (modPoly n (depressedCubic (paramA k))).IsRoot r
  · obtain ⟨r, hr⟩ := hroot
    exact Or.inl (prime_modX_pow_sub_one_eq_one_of_isRoot hgcd hr)
  · push Not at hroot
    by_cases hB1 : modX n (depressedCubic (paramA k)) ^ (n - 1) = 1
    · exact Or.inl hB1
    · right
      have hirr := irreducible_modPoly_of_forall_not_isRoot (paramA k) hroot
      have hunit : IsUnit (modX n (depressedCubic (paramA k)) ^ (n - 1) - 1) :=
        isUnit_adjoinRoot_of_irreducible hirr (sub_ne_zero.mpr hB1)
      exact reinforcement_of_isUnit_sub_one (gcd_paramA_and_disc_of_mul hgcd).1 hunit

/-- For every prime `n` and integer `k` with `Int.gcd (paramA k * (2 * k - 1)) n = 1`, if
`B = x ^ (n - 1) ≠ 1` in `ModRing n (depressedCubic (paramA k))`, then the Section 5
reinforcement congruence `(**)` holds: `B ^ 2 + B + 1 = -x ^ 2 + x + paramA k`. -/
theorem prime_reinforcement_of_ne_one {n : ℕ} [Fact n.Prime] {k : ℤ}
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1)
    (hB : modX n (depressedCubic (paramA k)) ^ (n - 1) ≠ 1) :
    let B := modX n (depressedCubic (paramA k)) ^ (n - 1)
    B ^ 2 + B + 1 =
      -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
        (paramA k : ModRing n (depressedCubic (paramA k))) :=
  (prime_dichotomy_paramA hgcd).resolve_left hB

/-- Exact mutual exclusivity of the Section 5 prime dichotomy: for prime `n` and
`Int.gcd (paramA k * (2 * k - 1)) n = 1`, `B = x ^ (n - 1)` satisfies
`B ^ 2 + B + 1 = -x ^ 2 + x + paramA k` if and only if `B ≠ 1`. -/
theorem prime_reinforcement_iff_ne_one {n : ℕ} [Fact n.Prime] {k : ℤ}
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) :
    (modX n (depressedCubic (paramA k)) ^ (n - 1)) ^ 2 +
        modX n (depressedCubic (paramA k)) ^ (n - 1) + 1 =
        -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
          (paramA k : ModRing n (depressedCubic (paramA k))) ↔
      modX n (depressedCubic (paramA k)) ^ (n - 1) ≠ 1 :=
  ⟨fun h hB1 ↦ reinforcement_ne_of_eq_one (Fact.out : n.Prime).ne_one (paramA k) hB1 h,
    prime_reinforcement_of_ne_one hgcd⟩

/-- For prime `n` and any `a : ℤ`, if `modX n (depressedCubic a) ^ (n - 1) = 1` in
`ModRing n (depressedCubic a)`, then `modPoly n (depressedCubic a)` has a root in `ZMod n`. -/
theorem exists_isRoot_modPoly_of_modX_pow_sub_one_eq_one {n : ℕ} [Fact n.Prime] {a : ℤ}
    (hB1 : modX n (depressedCubic a) ^ (n - 1) = 1) :
    ∃ r : ZMod n, (modPoly n (depressedCubic a)).IsRoot r := by
  have hn2 : 2 ≤ n := (Fact.out : n.Prime).two_le
  have hmk : AdjoinRoot.mk (modPoly n (depressedCubic a)) (X ^ (n - 1) - 1) = 0 := by
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, ← modX_def, hB1, sub_self]
  have hdvd : modPoly n (depressedCubic a) ∣ X ^ (n - 1) - 1 :=
    AdjoinRoot.mk_eq_zero.mp hmk
  let P : (ZMod n)[X] := X ^ (n - 1) - 1
  have hP_deg : P.natDegree = n - 1 := by
    simpa [P] using natDegree_X_pow_sub_C (n := n - 1) (a := (1 : ZMod n))
  have hP_monic : P.Monic := by
    simpa [P] using monic_X_pow_sub_C (1 : ZMod n) (by omega : n - 1 ≠ 0)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  let S : Finset (ZMod n) := Finset.univ.erase 0
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    rw [mem_roots hP_ne, IsRoot.def]
    simp [P, ZMod.pow_card_sub_one_eq_one hc0]
  have hcard_S : S.val.card = n - 1 := by
    change S.card = n - 1
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod n)), Finset.card_univ, ZMod.card]
  have hcard_roots : P.roots.card = P.natDegree := by
    apply le_antisymm (card_roots' P)
    rw [hP_deg, ← hcard_S]
    exact Multiset.card_le_card hsub
  have hP_splits : P.Splits := splits_iff_card_roots.mpr hcard_roots
  have hf_splits : (modPoly n (depressedCubic a)).Splits := hP_splits.of_dvd hP_ne hdvd
  have hf_roots : (modPoly n (depressedCubic a)).roots.card = 3 := by
    rw [splits_iff_card_roots.mp hf_splits, modPoly_depressedCubic_natDegree]
  have hne : (modPoly n (depressedCubic a)).roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hf_roots
    omega
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨r, (mem_roots (modPoly_depressedCubic_ne_zero a)).mp hr⟩

/-- For prime `n` and `Int.gcd (paramA k * (2 * k - 1)) n = 1`,
`modX n (depressedCubic (paramA k)) ^ (n - 1) = 1` holds if and only if
`modPoly n (depressedCubic (paramA k))` has a root in `ZMod n`. -/
theorem prime_modX_pow_sub_one_eq_one_iff_exists_isRoot {n : ℕ} [Fact n.Prime] {k : ℤ}
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) :
    modX n (depressedCubic (paramA k)) ^ (n - 1) = 1 ↔
      ∃ r : ZMod n, (modPoly n (depressedCubic (paramA k))).IsRoot r :=
  ⟨exists_isRoot_modPoly_of_modX_pow_sub_one_eq_one,
    fun ⟨_, hr⟩ ↦ prime_modX_pow_sub_one_eq_one_of_isRoot hgcd hr⟩

end PrimeDichotomy

/-! ### 5. Section 6 Divisibility by `3` for `paramA k` -/

section Section6ModThree

/-- Section 6 modulo-`3` characterization: `(3 : ℤ) ∣ paramA k` if and only if `k % 3 = 2`. -/
theorem three_dvd_paramA_iff (k : ℤ) : (3 : ℤ) ∣ paramA k ↔ k % 3 = 2 := by
  rw [paramA_def]
  have hk : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
  set q : ℤ := k / 3
  set r : ℤ := k % 3
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by decide)
  have hr3 : r < 3 := Int.emod_lt_of_pos k (by decide)
  have hexp : 7 + k * (k - 1) = 3 * (3 * q ^ 2 + 2 * q * r - q + 2) + (1 + r * (r - 1)) := by
    rw [hk]
    ring
  rw [hexp]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr <;> rw [hr] <;> omega

/-- `(3 : ℤ) ∣ paramA k - 1` if and only if `k % 3 = 0 ∨ k % 3 = 1`. -/
theorem three_dvd_paramA_sub_one_iff (k : ℤ) :
    (3 : ℤ) ∣ paramA k - 1 ↔ k % 3 = 0 ∨ k % 3 = 1 := by
  rw [paramA_def]
  have hk : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
  set q : ℤ := k / 3
  set r : ℤ := k % 3
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by decide)
  have hr3 : r < 3 := Int.emod_lt_of_pos k (by decide)
  have hexp : 7 + k * (k - 1) - 1 = 3 * (3 * q ^ 2 + 2 * q * r - q + 2) + r * (r - 1) := by
    rw [hk]
    ring
  rw [hexp]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr <;> rw [hr] <;> omega

/-- Section 6 screening observation: if `(paramA k).natAbs` is prime, then `k % 3 = 0` or
`k % 3 = 1`. -/
theorem paramA_mod_three_eq_one_of_prime {k : ℤ} (hp : Nat.Prime (paramA k).natAbs) :
    k % 3 = 0 ∨ k % 3 = 1 := by
  have h7 : 7 ≤ paramA k := seven_le_paramA k
  have hndvd : ¬ (3 : ℤ) ∣ paramA k := by
    intro hdvd
    have hdvd_nat : 3 ∣ (paramA k).natAbs := Int.natCast_dvd.mp hdvd
    rcases hp.eq_one_or_self_of_dvd 3 hdvd_nat with h1 | hself
    · omega
    · omega
  rw [three_dvd_paramA_iff] at hndvd
  have hr0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
  have hr3 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
  omega

/-- If `(paramA k).natAbs` is prime, then `(3 : ℤ) ∣ paramA k - 1` (justifying the integer
exponent `(a - 1) / 3` in Section 6). -/
theorem three_dvd_paramA_sub_one_of_prime {k : ℤ} (hp : Nat.Prime (paramA k).natAbs) :
    (3 : ℤ) ∣ paramA k - 1 :=
  (three_dvd_paramA_sub_one_iff k).mpr (paramA_mod_three_eq_one_of_prime hp)

/-- Natural-number form of `three_dvd_paramA_sub_one_of_prime`: since `7 ≤ paramA k` for all
`k : ℤ`, `(paramA k).toNat ≥ 7` and `3 ∣ (paramA k).toNat - 1` whenever `(paramA k).natAbs` is
prime. -/
theorem three_dvd_paramA_toNat_sub_one_of_prime {k : ℤ} (hp : Nat.Prime (paramA k).natAbs) :
    3 ∣ (paramA k).toNat - 1 := by
  have h7 : 7 ≤ paramA k := seven_le_paramA k
  obtain ⟨m, hm⟩ := three_dvd_paramA_sub_one_of_prime hp
  have hm_nonneg : 0 ≤ m := by omega
  refine ⟨m.toNat, ?_⟩
  omega

end Section6ModThree

/-! ### 6. Concrete Dichotomy Witnesses and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Concrete witness for the splitting branch (`B = 1`) of `prime_dichotomy_paramA` at prime
`n = 13` and `k = 0` (`paramA 0 = 7`): `1` is a root of `X ^ 3 - 7 * X - 7` over `ZMod 13`,
`modX 13 (depressedCubic (paramA 0)) ^ 12 = 1`, and the reinforcement congruence fails. -/
theorem witness_prime_dichotomy_split_13_0 :
    Nat.Prime 13 ∧
      Int.gcd (paramA 0 * (2 * 0 - 1)) 13 = 1 ∧
      (modPoly 13 (depressedCubic (paramA 0))).IsRoot 1 ∧
      modX 13 (depressedCubic (paramA 0)) ^ 12 = 1 ∧
      let B := modX 13 (depressedCubic (paramA 0)) ^ 12
      B ^ 2 + B + 1 ≠
        -(modX 13 (depressedCubic (paramA 0)) ^ 2) + modX 13 (depressedCubic (paramA 0)) +
          (paramA 0 : ModRing 13 (depressedCubic (paramA 0))) := by
  have hroot : (modPoly 13 (depressedCubic (paramA 0))).IsRoot 1 := by
    rw [paramA_zero, modPoly_depressedCubic_eq_X_cube, IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    decide
  have hgcd : Int.gcd (paramA 0 * (2 * 0 - 1)) 13 = 1 := by
    rw [paramA_zero]
    decide
  have h13 : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hB1 : modX 13 (depressedCubic (paramA 0)) ^ 12 = 1 :=
    prime_modX_pow_sub_one_eq_one_of_isRoot hgcd hroot
  exact ⟨h13.out, hgcd, hroot, hB1, reinforcement_ne_of_eq_one (by decide) (paramA 0) hB1⟩

/-- Concrete witness for the reinforcement branch (`B ≠ 1`) of `prime_dichotomy_paramA` at prime
`n = 11` and `k = 0` (`paramA 0 = 7`): `B = x ^ 10 ≠ 1` and
`B ^ 2 + B + 1 = -x ^ 2 + x + paramA 0`. -/
theorem witness_prime_dichotomy_reinforce_11_0 :
    Nat.Prime 11 ∧
      Int.gcd (paramA 0 * (2 * 0 - 1)) 11 = 1 ∧
      modX 11 (depressedCubic (paramA 0)) ^ 10 ≠ 1 ∧
      let B := modX 11 (depressedCubic (paramA 0)) ^ 10
      B ^ 2 + B + 1 =
        -(modX 11 (depressedCubic (paramA 0)) ^ 2) + modX 11 (depressedCubic (paramA 0)) +
          (paramA 0 : ModRing 11 (depressedCubic (paramA 0))) := by
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hgcd : Int.gcd (paramA 0 * (2 * 0 - 1)) 11 = 1 := by
    rw [paramA_zero]
    decide
  have hB_ne : modX 11 (depressedCubic (paramA 0)) ^ 10 ≠ 1 := by
    rw [paramA_zero, witness_modX_pow_ten_11_7, ← ofCoords_zero_zero_one 11 7]
    intro h
    exact absurd (ofCoords_injective h).1 (by decide)
  exact ⟨h11.out, hgcd, hB_ne, prime_reinforcement_of_ne_one hgcd hB_ne⟩

/-- Sharpness of `Nat.Prime n` in `prime_dichotomy_paramA`: at composite `n = 9` and `k = 0`
(`paramA 0 = 7`), `Int.gcd (paramA 0 * (2 * 0 - 1)) 9 = 1` holds, yet `B = x ^ 8 ≠ 1` and
`B ^ 2 + B + 1 ≠ -x ^ 2 + x + paramA 0`. -/
theorem witness_composite_fails_dichotomy_9_0 :
    ¬ Nat.Prime 9 ∧
      Int.gcd (paramA 0 * (2 * 0 - 1)) 9 = 1 ∧
      modX 9 (depressedCubic (paramA 0)) ^ 8 ≠ 1 ∧
      let B := modX 9 (depressedCubic (paramA 0)) ^ 8
      B ^ 2 + B + 1 ≠
        -(modX 9 (depressedCubic (paramA 0)) ^ 2) + modX 9 (depressedCubic (paramA 0)) +
          (paramA 0 : ModRing 9 (depressedCubic (paramA 0))) := by
  refine ⟨by decide, by rw [paramA_zero]; decide, ?_, ?_⟩
  · rw [paramA_zero, ne_eq, modX_pow_eq_one_iff_powCoords]
    decide
  · dsimp only
    rw [paramA_zero, ne_eq, reinforcement_modX_pow_iff_powCoords,
      show powCoords 9 7 (0, 1, 0) 8 = (5, 3, 2) by decide]
    decide

/-- Sharpness of `Int.gcd (paramA k) n = 1` in `prime_dichotomy_paramA`: at prime `n = 7` and
`k = 0` (`paramA 0 = 7`), `Int.gcd (2 * 0 - 1) 7 = 1` holds, yet `B = x ^ 6 ≠ 1` and
`B ^ 2 + B + 1 ≠ -x ^ 2 + x + paramA 0`. -/
theorem witness_gcd_paramA_fails_dichotomy_7_0 :
    Nat.Prime 7 ∧
      Int.gcd (2 * 0 - 1) 7 = 1 ∧
      Int.gcd (paramA 0) 7 ≠ 1 ∧
      modX 7 (depressedCubic (paramA 0)) ^ 6 ≠ 1 ∧
      let B := modX 7 (depressedCubic (paramA 0)) ^ 6
      B ^ 2 + B + 1 ≠
        -(modX 7 (depressedCubic (paramA 0)) ^ 2) + modX 7 (depressedCubic (paramA 0)) +
          (paramA 0 : ModRing 7 (depressedCubic (paramA 0))) := by
  refine ⟨by decide, by decide, by rw [paramA_zero]; decide, ?_, ?_⟩
  · rw [paramA_zero, ne_eq, modX_pow_eq_one_iff_powCoords]
    decide
  · dsimp only
    rw [paramA_zero, ne_eq, reinforcement_modX_pow_iff_powCoords,
      show powCoords 7 7 (0, 1, 0) 6 = (0, 0, 0) by decide]
    decide

/-- Sharpness of `Int.gcd (2 * k - 1) n = 1` in `prime_dichotomy_paramA`: at prime `n = 5` and
`k = 3` (`paramA 3 = 13`), `Int.gcd (paramA 3) 5 = 1` holds, yet `Int.gcd (2 * 3 - 1) 5 = 5 ≠ 1`,
`B = x ^ 4 ≠ 1`, and `B ^ 2 + B + 1 ≠ -x ^ 2 + x + paramA 3`. -/
theorem witness_gcd_disc_fails_dichotomy_5_3 :
    Nat.Prime 5 ∧
      Int.gcd (paramA 3) 5 = 1 ∧
      Int.gcd (2 * 3 - 1) 5 ≠ 1 ∧
      modX 5 (depressedCubic (paramA 3)) ^ 4 ≠ 1 ∧
      let B := modX 5 (depressedCubic (paramA 3)) ^ 4
      B ^ 2 + B + 1 ≠
        -(modX 5 (depressedCubic (paramA 3)) ^ 2) + modX 5 (depressedCubic (paramA 3)) +
          (paramA 3 : ModRing 5 (depressedCubic (paramA 3))) := by
  have h5 : powCoords 5 13 (0, 1, 0) 4 = (3, 3, 0) := by decide
  have hb1 : modX 5 (depressedCubic 13) ^ 4 ≠ 1 := by
    rw [ne_eq, modX_pow_eq_one_iff_powCoords, h5]
    clear h5
    decide
  have hreinf :
      (modX 5 (depressedCubic 13) ^ 4) ^ 2 + modX 5 (depressedCubic 13) ^ 4 + 1 ≠
        -(modX 5 (depressedCubic 13) ^ 2) + modX 5 (depressedCubic 13) +
          ((13 : ℤ) : ModRing 5 (depressedCubic 13)) := by
    rw [ne_eq, reinforcement_modX_pow_iff_powCoords, h5]
    clear h5 hb1
    decide
  have ha3 : paramA 3 = 13 := by rw [paramA_def]; norm_num
  refine ⟨by decide, by rw [ha3]; decide, by decide, ?_, ?_⟩
  · rwa [ha3]
  · dsimp only
    rwa [ha3]

end WitnessesAndSharpness

end Papers.arxiv_2505_02167

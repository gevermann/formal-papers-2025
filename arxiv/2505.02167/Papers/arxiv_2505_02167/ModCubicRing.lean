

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

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Data.ZMod.Units

/-!
# Modular Quotient Rings and Depressed Cubics (`arXiv:2505.02167`, Sections 1–2)

Formalization of Sections 1 and 2 of Pierre Laurent and Paul Underwood,
*A Cubic Composite Test* (`main.tex`, `arXiv:2505.02167`):

1. **Modular quotient rings $\mathbb{Z}_n[x]/(f)$**: `modPoly n f` reduces an integer polynomial
   `f : ℤ[X]` coefficientwise modulo `n`, `ModRing n f` is `AdjoinRoot (modPoly n f)`, and
   `modX n f` is the adjoined root `x`, satisfying equation `(*)` from Section 1:
   `(n : ModRing n f) = 0` and `AdjoinRoot.mk (modPoly n f) (modPoly n f) = 0`.
2. **Depressed cubic polynomials $f_a = x^3 - ax - a$**: `depressedCubic a` is identified with
   `Cubic.toPoly ⟨1, 0, -a, -a⟩`, proved monic of degree `3` (modulo `n` for `[Nontrivial (ZMod n)]`
   and in particular `1 < n`), and equipped with the relations `modX_pow_three` and
   `modX_pow_four`.
3. **Unique `(s, t, u)` coordinate basis**: `ofCoords n a s t u` and the equivalence
   `coords n a : (ZMod n × ZMod n × ZMod n) ≃ ModRing n (depressedCubic a)`, proved via
   `AdjoinRoot.powerBasis'` for `n ≠ 1` and subsingleton collapse for `n = 1`, together with
   explicit algebraic coordinate formulas including multiplication `ofCoords_mul`.
4. **First g.c.d. (`gcd(a, n) = 1`)**: the identity
   `x * (x ^ 2 - a) = a` (`modX_mul_sub_eq`) showing `isUnit_modX_of_gcd_eq_one` and the exact
   characterization `isUnit_modX_iff : IsUnit (modX n (depressedCubic a)) ↔ IsUnit (a : ZMod n)`.
5. **Reduction and Chinese Remainder homomorphisms**: `modRingCastHom` for `m ∣ n` and
   `modRingChineseRemainder` for `p.Coprime q`, together with concrete non-vacuity witnesses on
   `ModRing 11 (depressedCubic 7)` and `ModRing (3 * 11) (depressedCubic 7)`.

## Main declarations

* `CubicCompositeTest.modPoly`, `CubicCompositeTest.ModRing`, `CubicCompositeTest.modX`,
  `CubicCompositeTest.mk_modPoly_eq_zero`, `CubicCompositeTest.aeval_modX_eq_zero`,
  `CubicCompositeTest.natCast_modRing_eq_zero`: modular quotient ring $\mathbb{Z}_n[x]/(f)$ and
  Section 1 equation `(*)`.
* `CubicCompositeTest.depressedCubic`, `CubicCompositeTest.depressedCubic_eq_cubic_toPoly`,
  `CubicCompositeTest.monic_depressedCubic`, `CubicCompositeTest.natDegree_depressedCubic`,
  `CubicCompositeTest.modPoly_depressedCubic_monic`,
  `CubicCompositeTest.modPoly_depressedCubic_natDegree`, `CubicCompositeTest.modX_pow_three`,
  `CubicCompositeTest.modX_pow_four`: depressed cubic $x^3 - ax - a$ and its degree/reduction API.
* `CubicCompositeTest.ofCoords`, `CubicCompositeTest.ofCoords_injective`,
  `CubicCompositeTest.exists_coords`, `CubicCompositeTest.coords`,
  `CubicCompositeTest.ofCoords_mul`: unique `(s, t, u)` quadratic coordinate representation in
  `ModRing n (depressedCubic a)`.
* `CubicCompositeTest.modX_mul_sub_eq`, `CubicCompositeTest.isUnit_modX_of_gcd_eq_one`,
  `CubicCompositeTest.isUnit_modX_iff`, `CubicCompositeTest.isUnit_modX_iff_gcd_eq_one`:
  Section 2 invertibility of `x` from `gcd(a, n) = 1`.
* `CubicCompositeTest.modRingCastHom`, `CubicCompositeTest.modRingChineseRemainder`:
  modular projection for `m ∣ n` and CRT ring isomorphism for `p.Coprime q`.
* `CubicCompositeTest.witness_nontrivial_modRing_11_7`,
  `CubicCompositeTest.witness_isUnit_modX_11_7`,
  `CubicCompositeTest.witness_modX_pow_ten_11_7`,
  `CubicCompositeTest.witness_cubic_identity_11_7`: concrete witnesses on
  `ModRing 11 (depressedCubic 7)`.

## Source correspondence

From `main.tex` (`arXiv:2505.02167`):

* Section 1 (*Introduction*), definition of $\mathbb{Z}_n[x]/f_a$ and equation `(*)`:
  `CubicCompositeTest.modPoly`, `CubicCompositeTest.ModRing`, `CubicCompositeTest.modX`,
  `CubicCompositeTest.mk_modPoly_eq_zero`, `CubicCompositeTest.aeval_modX_eq_zero`,
  `CubicCompositeTest.natCast_modRing_eq_zero`.
* Section 2 (*First g.c.d.*), $f_a = x^3 - ax - a$ with $\gcd(a, n) = 1$:
  `CubicCompositeTest.depressedCubic`, `CubicCompositeTest.modX_pow_three`,
  `CubicCompositeTest.modX_mul_sub_eq`, `CubicCompositeTest.isUnit_modX_of_gcd_eq_one`,
  `CubicCompositeTest.isUnit_modX_iff`.

-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2505_02167

/-! ### 1. Modular Polynomial Rings $\mathbb{Z}_n[x]/(f)$ -/

section ModRing

/-- Reduction of an integer polynomial `f : ℤ[X]` modulo `n : ℕ` into `(ZMod n)[X]`. -/
noncomputable def modPoly (n : ℕ) (f : ℤ[X]) : (ZMod n)[X] :=
  f.map (Int.castRingHom (ZMod n))

/-- Definitional expansion of `CubicCompositeTest.modPoly`. -/
theorem modPoly_def (n : ℕ) (f : ℤ[X]) :
    modPoly n f = f.map (Int.castRingHom (ZMod n)) := rfl

/-- Coefficients of `modPoly n f` are the integer coefficients of `f` cast to `ZMod n`. -/
@[simp, grind =]
theorem coeff_modPoly (n : ℕ) (f : ℤ[X]) (k : ℕ) :
    (modPoly n f).coeff k = (f.coeff k : ZMod n) := by
  simp [modPoly]

/-- Reduction modulo `n` maps `0` to `0`. -/
@[simp]
theorem modPoly_zero (n : ℕ) : modPoly n 0 = 0 := by
  simp [modPoly]

/-- Reduction modulo `n` maps `1` to `1`. -/
@[simp]
theorem modPoly_one (n : ℕ) : modPoly n 1 = 1 := by
  simp [modPoly]

/-- Reduction modulo `n` maps constant integer polynomials `C c` to `C (c : ZMod n)`. -/
theorem modPoly_C (n : ℕ) (c : ℤ) : modPoly n (C c) = C (c : ZMod n) := by
  simp [modPoly]

/-- Reduction modulo `n` maps integer casts `(c : ℤ[X])` to `C (c : ZMod n)`. -/
@[simp]
theorem modPoly_intCast (n : ℕ) (c : ℤ) : modPoly n (c : ℤ[X]) = C (c : ZMod n) := by
  simp [modPoly]

/-- Reduction modulo `n` preserves the indeterminate `X`. -/
@[simp]
theorem modPoly_X (n : ℕ) : modPoly n X = X := by
  simp [modPoly]

/-- Reduction modulo `n` preserves addition of integer polynomials. -/
@[simp]
theorem modPoly_add (n : ℕ) (f g : ℤ[X]) : modPoly n (f + g) = modPoly n f + modPoly n g := by
  simp [modPoly]

/-- Reduction modulo `n` preserves subtraction of integer polynomials. -/
@[simp]
theorem modPoly_sub (n : ℕ) (f g : ℤ[X]) : modPoly n (f - g) = modPoly n f - modPoly n g := by
  simp [modPoly]

/-- Reduction modulo `n` preserves negation of integer polynomials. -/
@[simp]
theorem modPoly_neg (n : ℕ) (f : ℤ[X]) : modPoly n (-f) = -modPoly n f := by
  simp [modPoly]

/-- Reduction modulo `n` preserves multiplication of integer polynomials. -/
@[simp]
theorem modPoly_mul (n : ℕ) (f g : ℤ[X]) : modPoly n (f * g) = modPoly n f * modPoly n g := by
  simp [modPoly]

/-- Reduction modulo `n` preserves powers of integer polynomials. -/
@[simp]
theorem modPoly_pow (n : ℕ) (f : ℤ[X]) (k : ℕ) : modPoly n (f ^ k) = modPoly n f ^ k := by
  simp [modPoly]

/-- An integer polynomial reduces to `0` modulo `n` if and only if `n` divides every coefficient. -/
theorem modPoly_eq_zero_iff (n : ℕ) (f : ℤ[X]) :
    modPoly n f = 0 ↔ ∀ k : ℕ, (n : ℤ) ∣ f.coeff k := by
  constructor
  · intro h k
    have hk := congrArg (fun p : (ZMod n)[X] ↦ p.coeff k) h
    rw [coeff_modPoly, coeff_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    exact hk
  · intro h
    ext k
    rw [coeff_modPoly, coeff_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h k

/-- If `f : ℤ[X]` is monic, then its reduction `modPoly n f` is monic in `(ZMod n)[X]`. -/
theorem monic_modPoly (n : ℕ) {f : ℤ[X]} (hf : f.Monic) : (modPoly n f).Monic :=
  hf.map (Int.castRingHom (ZMod n))

/-- The quotient ring $\mathbb{Z}_n[x]/(f) = \mathrm{AdjoinRoot}(\mathrm{modPoly}\, n\, f)$. -/
abbrev ModRing (n : ℕ) (f : ℤ[X]) : Type :=
  AdjoinRoot (modPoly n f)

/-- The canonical generator `x` in `ModRing n f`. -/
noncomputable def modX (n : ℕ) (f : ℤ[X]) : ModRing n f :=
  AdjoinRoot.root (modPoly n f)

/-- Definitional expansion of `CubicCompositeTest.modX`. -/
theorem modX_def (n : ℕ) (f : ℤ[X]) : modX n f = AdjoinRoot.root (modPoly n f) := rfl

/-- `modX n f` is the quotient class of `X`. -/
theorem modX_eq_mk_X (n : ℕ) (f : ℤ[X]) :
    modX n f = AdjoinRoot.mk (modPoly n f) X := rfl

/-- Equation `(*)` modulo polynomial part: the polynomial class of `modPoly n f` is `0` in
`ModRing n f`. -/
theorem mk_modPoly_eq_zero (n : ℕ) (f : ℤ[X]) :
    AdjoinRoot.mk (modPoly n f) (modPoly n f) = 0 :=
  AdjoinRoot.mk_self

/-- Evaluating `modPoly n f` at `modX n f` in `ModRing n f` yields `0`. -/
@[simp, grind =]
theorem aeval_modX_eq_zero (n : ℕ) (f : ℤ[X]) :
    Polynomial.aeval (modX n f) (modPoly n f) = 0 := by
  rw [modX_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- Equation `(*)` polynomial evaluation: evaluating `f : ℤ[X]` at `modX n f` yields `0`. -/
@[simp, grind =]
theorem aeval_modX_int_eq_zero (n : ℕ) (f : ℤ[X]) :
    Polynomial.aeval (modX n f) f = 0 := by
  rw [modX, AdjoinRoot.aeval_eq_of_algebra]
  have hmap : f.map (algebraMap ℤ (ZMod n)) = modPoly n f := rfl
  rw [hmap, AdjoinRoot.mk_self]

/-- Equation `(*)` modulus part: `(n : ModRing n f) = 0`. -/
@[simp]
theorem natCast_modRing_eq_zero (n : ℕ) (f : ℤ[X]) : (n : ModRing n f) = 0 := by
  rw [← map_natCast (AdjoinRoot.of (modPoly n f)), ZMod.natCast_self, map_zero]

/-- An integer multiple of `n` vanishes when cast into `ModRing n f`. -/
theorem intCast_eq_zero_of_dvd {n : ℕ} (f : ℤ[X]) {k : ℤ} (hk : (n : ℤ) ∣ k) :
    (k : ModRing n f) = 0 := by
  obtain ⟨m, rfl⟩ := hk
  simp [natCast_modRing_eq_zero]

/-- Scalar multiplication by `c : ZMod n` on `ModRing n f` equals multiplication by
`AdjoinRoot.of (modPoly n f) c`. -/
theorem zmod_smul_eq_of_mul (n : ℕ) (f : ℤ[X]) (c : ZMod n) (y : ModRing n f) :
    c • y = AdjoinRoot.of (modPoly n f) c * y :=
  Algebra.smul_def c y

/-- Scalar multiplication by `(a : ZMod n)` on `ModRing n f` equals multiplication by `(a : ℤ)`. -/
theorem intCast_zmod_smul_eq_mul (n : ℕ) (f : ℤ[X]) (a : ℤ) (y : ModRing n f) :
    (a : ZMod n) • y = (a : ModRing n f) * y := by
  rw [zmod_smul_eq_of_mul, map_intCast]

/-- `AdjoinRoot.of (modPoly n f)` sends `(a : ZMod n)` to `(a : ModRing n f)`. -/
theorem of_intCast_zmod (n : ℕ) (f : ℤ[X]) (a : ℤ) :
    AdjoinRoot.of (modPoly n f) (a : ZMod n) = (a : ModRing n f) :=
  map_intCast _ a

/-- For `n = 1`, `ModRing 1 f` is a subsingleton. -/
theorem modRing_subsingleton_of_one (f : ℤ[X]) : Subsingleton (ModRing 1 f) := by
  refine subsingleton_of_zero_eq_one ?_
  have h1 : (1 : ModRing 1 f) = 0 := by
    simpa only [Nat.cast_one] using natCast_modRing_eq_zero 1 f
  exact h1.symm

end ModRing

/-! ### 2. The Depressed Cubic `x ^ 3 - a * x - a` -/

section DepressedCubic

/-- The depressed cubic polynomial `x ^ 3 - a * x - a` in `ℤ[X]`. -/
noncomputable def depressedCubic (a : ℤ) : ℤ[X] :=
  X ^ 3 - C a * X - C a

/-- Definitional expansion of `CubicCompositeTest.depressedCubic`. -/
theorem depressedCubic_def (a : ℤ) : depressedCubic a = X ^ 3 - C a * X - C a := rfl

/-- Identification of `depressedCubic a` with Mathlib's `Cubic.toPoly ⟨1, 0, -a, -a⟩`. -/
theorem depressedCubic_eq_cubic_toPoly (a : ℤ) :
    depressedCubic a = Cubic.toPoly ⟨1, 0, -a, -a⟩ := by
  simp only [depressedCubic, Cubic.toPoly, C_0, zero_mul, add_zero, C_1, one_mul, C_neg, neg_mul]
  ring

/-- Constant coefficient of `depressedCubic a`. -/
@[simp, grind =]
theorem coeff_depressedCubic_zero (a : ℤ) : (depressedCubic a).coeff 0 = -a := by
  rw [depressedCubic_eq_cubic_toPoly, Cubic.coeff_eq_d]

/-- Linear coefficient of `depressedCubic a`. -/
@[simp, grind =]
theorem coeff_depressedCubic_one (a : ℤ) : (depressedCubic a).coeff 1 = -a := by
  rw [depressedCubic_eq_cubic_toPoly, Cubic.coeff_eq_c]

/-- Quadratic coefficient of `depressedCubic a`. -/
@[simp, grind =]
theorem coeff_depressedCubic_two (a : ℤ) : (depressedCubic a).coeff 2 = 0 := by
  rw [depressedCubic_eq_cubic_toPoly, Cubic.coeff_eq_b]

/-- Cubic coefficient of `depressedCubic a`. -/
@[simp, grind =]
theorem coeff_depressedCubic_three (a : ℤ) : (depressedCubic a).coeff 3 = 1 := by
  rw [depressedCubic_eq_cubic_toPoly, Cubic.coeff_eq_a]

/-- Coefficients of `depressedCubic a` above degree `3` vanish. -/
@[simp, grind =]
theorem coeff_depressedCubic_of_gt_three (a : ℤ) {k : ℕ} (hk : 3 < k) :
    (depressedCubic a).coeff k = 0 := by
  rw [depressedCubic_eq_cubic_toPoly, Cubic.coeff_eq_zero hk]

/-- `depressedCubic a` is monic. -/
theorem monic_depressedCubic (a : ℤ) : (depressedCubic a).Monic := by
  rw [depressedCubic_eq_cubic_toPoly]
  exact Cubic.monic_of_a_eq_one'

/-- `depressedCubic a` is nonzero. -/
theorem depressedCubic_ne_zero (a : ℤ) : depressedCubic a ≠ 0 :=
  (monic_depressedCubic a).ne_zero

/-- `depressedCubic a` has `natDegree` equal to `3`. -/
@[simp]
theorem natDegree_depressedCubic (a : ℤ) : (depressedCubic a).natDegree = 3 := by
  rw [depressedCubic_eq_cubic_toPoly]
  exact Cubic.natDegree_of_a_ne_zero' one_ne_zero

/-- `depressedCubic a` has `degree` equal to `3`. -/
@[simp]
theorem degree_depressedCubic (a : ℤ) : (depressedCubic a).degree = 3 := by
  rw [depressedCubic_eq_cubic_toPoly]
  exact Cubic.degree_of_a_ne_zero' one_ne_zero

/-- Modulo `n`, `modPoly n (depressedCubic a)` equals `Cubic.toPoly ⟨1, 0, -a, -a⟩`. -/
theorem modPoly_depressedCubic_eq_cubic_toPoly (n : ℕ) (a : ℤ) :
    modPoly n (depressedCubic a) = Cubic.toPoly ⟨1, 0, -(a : ZMod n), -(a : ZMod n)⟩ := by
  simp only [depressedCubic_def, modPoly_sub, modPoly_pow, modPoly_X, modPoly_mul, modPoly_C,
    Cubic.toPoly, C_0, zero_mul, add_zero, C_1, one_mul, C_neg, neg_mul]
  ring

/-- `modPoly n (depressedCubic a)` is monic for every `n : ℕ`. -/
theorem modPoly_depressedCubic_monic (n : ℕ) (a : ℤ) :
    (modPoly n (depressedCubic a)).Monic :=
  monic_modPoly n (monic_depressedCubic a)

/-- When `ZMod n` is nontrivial (i.e. `n ≠ 1`, including `1 < n`),
`modPoly n (depressedCubic a)` has `natDegree` equal to `3`. -/
theorem modPoly_depressedCubic_natDegree {n : ℕ} [Nontrivial (ZMod n)] (a : ℤ) :
    (modPoly n (depressedCubic a)).natDegree = 3 := by
  rw [modPoly_depressedCubic_eq_cubic_toPoly]
  exact Cubic.natDegree_of_a_ne_zero' one_ne_zero

/-- When `1 < n`, `modPoly n (depressedCubic a)` has `natDegree` equal to `3`. -/
theorem modPoly_depressedCubic_natDegree_of_one_lt {n : ℕ} (hn : 1 < n) (a : ℤ) :
    (modPoly n (depressedCubic a)).natDegree = 3 := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn.ne'
  exact modPoly_depressedCubic_natDegree a

/-- When `ZMod n` is nontrivial, `modPoly n (depressedCubic a)` has `degree` equal to `3`. -/
theorem modPoly_depressedCubic_degree {n : ℕ} [Nontrivial (ZMod n)] (a : ℤ) :
    (modPoly n (depressedCubic a)).degree = 3 := by
  rw [modPoly_depressedCubic_eq_cubic_toPoly]
  exact Cubic.degree_of_a_ne_zero' one_ne_zero

/-- When `ZMod n` is nontrivial, `modPoly n (depressedCubic a)` is nonzero. -/
theorem modPoly_depressedCubic_ne_zero {n : ℕ} [Nontrivial (ZMod n)] (a : ℤ) :
    modPoly n (depressedCubic a) ≠ 0 := by
  rw [modPoly_depressedCubic_eq_cubic_toPoly]
  exact Cubic.ne_zero_of_a_ne_zero (P := ⟨1, 0, -(a : ZMod n), -(a : ZMod n)⟩) one_ne_zero

/-- Fundamental cubic relation in `ModRing n (depressedCubic a)`:
`x ^ 3 = a • x + a`. -/
theorem modX_pow_three (n : ℕ) (a : ℤ) :
    modX n (depressedCubic a) ^ 3 =
      (a : ZMod n) • modX n (depressedCubic a) + (a : ModRing n (depressedCubic a)) := by
  have h : Polynomial.aeval (modX n (depressedCubic a)) (X ^ 3 - C a * X - C a) = 0 := by
    rw [← depressedCubic_def]
    exact aeval_modX_int_eq_zero n (depressedCubic a)
  rw [map_sub, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_intCast] at h
  rw [intCast_zmod_smul_eq_mul]
  exact eq_add_of_sub_eq' (sub_eq_zero.mp h)

/-- Multiplication form of `modX_pow_three`: `x ^ 3 = a * x + a`. -/
theorem modX_pow_three' (n : ℕ) (a : ℤ) :
    modX n (depressedCubic a) ^ 3 =
      (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) +
        (a : ModRing n (depressedCubic a)) := by
  rw [modX_pow_three, intCast_zmod_smul_eq_mul]

/-- Fourth-power reduction in `ModRing n (depressedCubic a)`:
`x ^ 4 = a • x ^ 2 + a • x`. -/
theorem modX_pow_four (n : ℕ) (a : ℤ) :
    modX n (depressedCubic a) ^ 4 =
      (a : ZMod n) • modX n (depressedCubic a) ^ 2 +
        (a : ZMod n) • modX n (depressedCubic a) := by
  calc
    modX n (depressedCubic a) ^ 4
        = modX n (depressedCubic a) * modX n (depressedCubic a) ^ 3 := by ring
    _ = modX n (depressedCubic a) *
          ((a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) +
            (a : ModRing n (depressedCubic a))) := by rw [modX_pow_three']
    _ = (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 +
          (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) := by ring
    _ = (a : ZMod n) • modX n (depressedCubic a) ^ 2 +
          (a : ZMod n) • modX n (depressedCubic a) := by
        rw [intCast_zmod_smul_eq_mul, intCast_zmod_smul_eq_mul]

end DepressedCubic

/-! ### 3. Canonical Quadratic Coordinate Basis for `ModRing n (depressedCubic a)` -/

section Coordinates

/-- The element `s * x ^ 2 + t * x + u` of `ModRing n (depressedCubic a)`. -/
noncomputable def ofCoords (n : ℕ) (a : ℤ) (s t u : ZMod n) : ModRing n (depressedCubic a) :=
  (s : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 +
    (t : ModRing n (depressedCubic a)) * modX n (depressedCubic a) + u

/-- Definitional expansion of `CubicCompositeTest.ofCoords`. -/
theorem ofCoords_def (n : ℕ) (a : ℤ) (s t u : ZMod n) :
    ofCoords n a s t u =
      (s : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 +
        (t : ModRing n (depressedCubic a)) * modX n (depressedCubic a) + u := rfl

/-- Scalar-multiplication form of `CubicCompositeTest.ofCoords`. -/
theorem ofCoords_eq_smul (n : ℕ) (a : ℤ) (s t u : ZMod n) :
    ofCoords n a s t u =
      s • modX n (depressedCubic a) ^ 2 + t • modX n (depressedCubic a) +
        algebraMap (ZMod n) (ModRing n (depressedCubic a)) u := by
  rw [ofCoords_def, zmod_smul_eq_of_mul, zmod_smul_eq_of_mul, AdjoinRoot.algebraMap_eq]

/-- `ofCoords n a 0 0 0 = 0`. -/
@[simp]
theorem ofCoords_zero_zero_zero (n : ℕ) (a : ℤ) : ofCoords n a 0 0 0 = 0 := by
  simp [ofCoords]

/-- `ofCoords n a 0 0 1 = 1`. -/
@[simp]
theorem ofCoords_zero_zero_one (n : ℕ) (a : ℤ) : ofCoords n a 0 0 1 = 1 := by
  simp [ofCoords]

/-- `ofCoords n a 0 1 0 = modX n (depressedCubic a)`. -/
@[simp]
theorem ofCoords_zero_one_zero (n : ℕ) (a : ℤ) :
    ofCoords n a 0 1 0 = modX n (depressedCubic a) := by
  simp [ofCoords]

/-- `ofCoords n a 1 0 0 = modX n (depressedCubic a) ^ 2`. -/
@[simp]
theorem ofCoords_one_zero_zero (n : ℕ) (a : ℤ) :
    ofCoords n a 1 0 0 = modX n (depressedCubic a) ^ 2 := by
  simp [ofCoords]

/-- `ofCoords` preserves addition componentwise. -/
theorem ofCoords_add (n : ℕ) (a : ℤ) (s₁ t₁ u₁ s₂ t₂ u₂ : ZMod n) :
    ofCoords n a s₁ t₁ u₁ + ofCoords n a s₂ t₂ u₂ =
      ofCoords n a (s₁ + s₂) (t₁ + t₂) (u₁ + u₂) := by
  simp only [ofCoords, map_add]
  ring

/-- `ofCoords` preserves subtraction componentwise. -/
theorem ofCoords_sub (n : ℕ) (a : ℤ) (s₁ t₁ u₁ s₂ t₂ u₂ : ZMod n) :
    ofCoords n a s₁ t₁ u₁ - ofCoords n a s₂ t₂ u₂ =
      ofCoords n a (s₁ - s₂) (t₁ - t₂) (u₁ - u₂) := by
  simp only [ofCoords, map_sub]
  ring

/-- `ofCoords` preserves negation componentwise. -/
theorem ofCoords_neg (n : ℕ) (a : ℤ) (s t u : ZMod n) :
    -ofCoords n a s t u = ofCoords n a (-s) (-t) (-u) := by
  simp only [ofCoords, map_neg]
  ring

/-- `ofCoords` commutes with scalar multiplication by `ZMod n`. -/
theorem ofCoords_smul (n : ℕ) (a : ℤ) (c s t u : ZMod n) :
    c • ofCoords n a s t u = ofCoords n a (c * s) (c * t) (c * u) := by
  simp only [ofCoords, zmod_smul_eq_of_mul, map_mul]
  ring

/-- Multiplication of a quadratic coordinate element by `modX`. -/
theorem ofCoords_mul_modX (n : ℕ) (a : ℤ) (s t u : ZMod n) :
    ofCoords n a s t u * modX n (depressedCubic a) =
      ofCoords n a t ((a : ZMod n) * s + u) ((a : ZMod n) * s) := by
  have hx3 := modX_pow_three' n a
  calc
    ofCoords n a s t u * modX n (depressedCubic a)
        = AdjoinRoot.of _ s * modX n (depressedCubic a) ^ 3 +
            AdjoinRoot.of _ t * modX n (depressedCubic a) ^ 2 +
            AdjoinRoot.of _ u * modX n (depressedCubic a) := by
          rw [ofCoords_def]; ring
    _ = AdjoinRoot.of _ s *
            ((a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) +
              (a : ModRing n (depressedCubic a))) +
          AdjoinRoot.of _ t * modX n (depressedCubic a) ^ 2 +
          AdjoinRoot.of _ u * modX n (depressedCubic a) := by rw [hx3]
    _ = AdjoinRoot.of _ t * modX n (depressedCubic a) ^ 2 +
          AdjoinRoot.of _ ((a : ZMod n) * s + u) * modX n (depressedCubic a) +
          AdjoinRoot.of _ ((a : ZMod n) * s) := by
        simp only [map_add, map_mul, of_intCast_zmod]
        ring
    _ = ofCoords n a t ((a : ZMod n) * s + u) ((a : ZMod n) * s) := rfl

/-- Explicit product formula in `ofCoords` coordinates inside `ModRing n (depressedCubic a)`. -/
theorem ofCoords_mul (n : ℕ) (a : ℤ) (s₁ t₁ u₁ s₂ t₂ u₂ : ZMod n) :
    ofCoords n a s₁ t₁ u₁ * ofCoords n a s₂ t₂ u₂ =
      ofCoords n a
        ((a : ZMod n) * s₁ * s₂ + s₁ * u₂ + t₁ * t₂ + u₁ * s₂)
        ((a : ZMod n) * s₁ * s₂ + (a : ZMod n) * (s₁ * t₂ + t₁ * s₂) + t₁ * u₂ + u₁ * t₂)
        ((a : ZMod n) * (s₁ * t₂ + t₁ * s₂) + u₁ * u₂) := by
  have hx3 := modX_pow_three' n a
  have hx4 : modX n (depressedCubic a) ^ 4 =
      (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 +
        (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) := by
    rw [modX_pow_four, intCast_zmod_smul_eq_mul, intCast_zmod_smul_eq_mul]
  calc
    ofCoords n a s₁ t₁ u₁ * ofCoords n a s₂ t₂ u₂
        = (AdjoinRoot.of _ s₁ * AdjoinRoot.of _ s₂) * modX n (depressedCubic a) ^ 4 +
            (AdjoinRoot.of _ s₁ * AdjoinRoot.of _ t₂ +
              AdjoinRoot.of _ t₁ * AdjoinRoot.of _ s₂) * modX n (depressedCubic a) ^ 3 +
            (AdjoinRoot.of _ s₁ * AdjoinRoot.of _ u₂ + AdjoinRoot.of _ t₁ * AdjoinRoot.of _ t₂ +
              AdjoinRoot.of _ u₁ * AdjoinRoot.of _ s₂) * modX n (depressedCubic a) ^ 2 +
            (AdjoinRoot.of _ t₁ * AdjoinRoot.of _ u₂ +
              AdjoinRoot.of _ u₁ * AdjoinRoot.of _ t₂) * modX n (depressedCubic a) +
            AdjoinRoot.of _ u₁ * AdjoinRoot.of _ u₂ := by
          rw [ofCoords_def, ofCoords_def]; ring
    _ = (AdjoinRoot.of _ s₁ * AdjoinRoot.of _ s₂) *
            ((a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) ^ 2 +
              (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a)) +
          (AdjoinRoot.of _ s₁ * AdjoinRoot.of _ t₂ +
            AdjoinRoot.of _ t₁ * AdjoinRoot.of _ s₂) *
            ((a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) +
              (a : ModRing n (depressedCubic a))) +
          (AdjoinRoot.of _ s₁ * AdjoinRoot.of _ u₂ + AdjoinRoot.of _ t₁ * AdjoinRoot.of _ t₂ +
            AdjoinRoot.of _ u₁ * AdjoinRoot.of _ s₂) * modX n (depressedCubic a) ^ 2 +
          (AdjoinRoot.of _ t₁ * AdjoinRoot.of _ u₂ +
            AdjoinRoot.of _ u₁ * AdjoinRoot.of _ t₂) * modX n (depressedCubic a) +
          AdjoinRoot.of _ u₁ * AdjoinRoot.of _ u₂ := by
        rw [hx4, hx3]
    _ = ofCoords n a
          ((a : ZMod n) * s₁ * s₂ + s₁ * u₂ + t₁ * t₂ + u₁ * s₂)
          ((a : ZMod n) * s₁ * s₂ + (a : ZMod n) * (s₁ * t₂ + t₁ * s₂) + t₁ * u₂ + u₁ * t₂)
          ((a : ZMod n) * (s₁ * t₂ + t₁ * s₂) + u₁ * u₂) := by
        simp only [ofCoords_def, map_add, map_mul, of_intCast_zmod]
        ring

private theorem sum_powerBasis_eq_ofCoords {n : ℕ} [Nontrivial (ZMod n)] (a : ℤ)
    (c : Fin (AdjoinRoot.powerBasis' (modPoly_depressedCubic_monic n a)).dim → ZMod n) :
    let pb := AdjoinRoot.powerBasis' (modPoly_depressedCubic_monic n a)
    let hdeg : pb.dim = 3 := modPoly_depressedCubic_natDegree a
    (∑ i : Fin pb.dim, c i • pb.basis i) =
      ofCoords n a (c (Fin.cast hdeg.symm 2)) (c (Fin.cast hdeg.symm 1))
        (c (Fin.cast hdeg.symm 0)) := by
  intro pb hdeg
  have hsum :
      (∑ i : Fin pb.dim, c i • pb.basis i) =
        ∑ j : Fin 3, c (Fin.cast hdeg.symm j) • pb.basis (Fin.cast hdeg.symm j) := by
    refine Fintype.sum_equiv (finCongr hdeg) _ _ fun i ↦ ?_
    simp
  rw [hsum, Fin.sum_univ_three]
  have h0 : pb.basis (Fin.cast hdeg.symm 0) = 1 := by
    rw [pb.basis_eq_pow, Fin.val_cast]
    simp
  have h1 : pb.basis (Fin.cast hdeg.symm 1) = modX n (depressedCubic a) := by
    rw [pb.basis_eq_pow, Fin.val_cast]
    simp [pb, modX]
  have h2 : pb.basis (Fin.cast hdeg.symm 2) = modX n (depressedCubic a) ^ 2 := by
    rw [pb.basis_eq_pow, Fin.val_cast]
    simp [pb, modX]
  rw [h0, h1, h2, zmod_smul_eq_of_mul, zmod_smul_eq_of_mul, zmod_smul_eq_of_mul, mul_one,
    ofCoords_def]
  ring

/-- Every element of `ModRing n (depressedCubic a)` has a quadratic representation
`s * x ^ 2 + t * x + u`. -/
theorem exists_coords {n : ℕ} {a : ℤ} (z : ModRing n (depressedCubic a)) :
    ∃ s t u : ZMod n, z = ofCoords n a s t u := by
  by_cases hn : n = 1
  · subst hn
    have hsub := modRing_subsingleton_of_one (depressedCubic a)
    exact ⟨0, 0, 0, Subsingleton.elim z (ofCoords 1 a 0 0 0)⟩
  · have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    let pb := AdjoinRoot.powerBasis' (modPoly_depressedCubic_monic n a)
    let hdeg : pb.dim = 3 := modPoly_depressedCubic_natDegree a
    let f := pb.basis.equivFun z
    refine ⟨f (Fin.cast hdeg.symm 2), f (Fin.cast hdeg.symm 1), f (Fin.cast hdeg.symm 0), ?_⟩
    have hz : z = ∑ i : Fin pb.dim, f i • pb.basis i := (pb.basis.sum_equivFun z).symm
    rw [hz]
    exact sum_powerBasis_eq_ofCoords a f

/-- Uniqueness of `(s, t, u)` coordinates in `ModRing n (depressedCubic a)` (via
`AdjoinRoot.powerBasis'` for `n ≠ 1` and subsingleton triviality for `n = 1`). -/
theorem ofCoords_injective {n : ℕ} {a : ℤ} {s₁ t₁ u₁ s₂ t₂ u₂ : ZMod n}
    (h : ofCoords n a s₁ t₁ u₁ = ofCoords n a s₂ t₂ u₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ u₁ = u₂ := by
  by_cases hn : n = 1
  · subst hn
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    let pb := AdjoinRoot.powerBasis' (modPoly_depressedCubic_monic n a)
    let hdeg : pb.dim = 3 := modPoly_depressedCubic_natDegree a
    let v₁ : Fin pb.dim → ZMod n := fun i ↦ ![u₁, t₁, s₁] (Fin.cast hdeg i)
    let v₂ : Fin pb.dim → ZMod n := fun i ↦ ![u₂, t₂, s₂] (Fin.cast hdeg i)
    have hv₁ : (∑ i : Fin pb.dim, v₁ i • pb.basis i) = ofCoords n a s₁ t₁ u₁ := by
      rw [sum_powerBasis_eq_ofCoords a v₁]
      simp [v₁]
    have hv₂ : (∑ i : Fin pb.dim, v₂ i • pb.basis i) = ofCoords n a s₂ t₂ u₂ := by
      rw [sum_powerBasis_eq_ofCoords a v₂]
      simp [v₂]
    have heq : (∑ i, v₁ i • pb.basis i) = ∑ i, v₂ i • pb.basis i := hv₁.trans (h.trans hv₂.symm)
    have hcoeff : v₁ = v₂ := pb.basis.equivFun.symm.injective (by
      rw [pb.basis.equivFun_symm_apply, pb.basis.equivFun_symm_apply, heq])
    have h0 := congr_fun hcoeff (Fin.cast hdeg.symm 0)
    have h1 := congr_fun hcoeff (Fin.cast hdeg.symm 1)
    have h2 := congr_fun hcoeff (Fin.cast hdeg.symm 2)
    simp only [v₁, v₂, Fin.cast_cast] at h0 h1 h2
    exact ⟨h2, h1, h0⟩

/-- Two coordinate triples define the same element of `ModRing n (depressedCubic a)` if and only if
their entries coincide. -/
@[simp, grind =]
theorem ofCoords_eq_ofCoords_iff {n : ℕ} {a : ℤ} {s₁ t₁ u₁ s₂ t₂ u₂ : ZMod n} :
    ofCoords n a s₁ t₁ u₁ = ofCoords n a s₂ t₂ u₂ ↔ s₁ = s₂ ∧ t₁ = t₂ ∧ u₁ = u₂ :=
  ⟨ofCoords_injective, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

/-- The coordinate map `(s, t, u) ↦ ofCoords n a s t u` is bijective. -/
theorem ofCoords_bijective (n : ℕ) (a : ℤ) :
    Function.Bijective (fun p : ZMod n × ZMod n × ZMod n ↦ ofCoords n a p.1 p.2.1 p.2.2) := by
  refine ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := ofCoords_injective hpq
    exact Prod.ext h1 (Prod.ext h2 h3)
  · obtain ⟨s, t, u, rfl⟩ := exists_coords z
    exact ⟨(s, t, u), rfl⟩

/-- Canonical coordinate equivalence between `(ZMod n × ZMod n × ZMod n)` and
`ModRing n (depressedCubic a)`. -/
noncomputable def coords (n : ℕ) (a : ℤ) :
    (ZMod n × ZMod n × ZMod n) ≃ ModRing n (depressedCubic a) :=
  Equiv.ofBijective (fun p : ZMod n × ZMod n × ZMod n ↦ ofCoords n a p.1 p.2.1 p.2.2)
    (ofCoords_bijective n a)

/-- Forward evaluation of `CubicCompositeTest.coords`. -/
@[simp, grind =]
theorem coords_apply (n : ℕ) (a : ℤ) (p : ZMod n × ZMod n × ZMod n) :
    coords n a p = ofCoords n a p.1 p.2.1 p.2.2 := rfl

/-- Left inverse property of `CubicCompositeTest.coords` on `ofCoords`. -/
@[simp, grind =]
theorem coords_symm_ofCoords (n : ℕ) (a : ℤ) (s t u : ZMod n) :
    (coords n a).symm (ofCoords n a s t u) = (s, t, u) :=
  (coords n a).symm_apply_apply (s, t, u)

/-- Right inverse property of `CubicCompositeTest.coords`. -/
@[simp, grind =]
theorem ofCoords_coords_symm (n : ℕ) (a : ℤ) (z : ModRing n (depressedCubic a)) :
    ofCoords n a ((coords n a).symm z).1 ((coords n a).symm z).2.1
      ((coords n a).symm z).2.2 = z :=
  (coords n a).apply_symm_apply z

/-- `(coords n a).symm 0 = (0, 0, 0)`. -/
@[simp]
theorem coords_symm_zero (n : ℕ) (a : ℤ) : (coords n a).symm 0 = (0, 0, 0) := by
  rw [← ofCoords_zero_zero_zero n a, coords_symm_ofCoords]

/-- `(coords n a).symm 1 = (0, 0, 1)`. -/
@[simp]
theorem coords_symm_one (n : ℕ) (a : ℤ) : (coords n a).symm 1 = (0, 0, 1) := by
  rw [← ofCoords_zero_zero_one n a, coords_symm_ofCoords]

/-- `(coords n a).symm (modX n (depressedCubic a)) = (0, 1, 0)`. -/
@[simp]
theorem coords_symm_modX (n : ℕ) (a : ℤ) :
    (coords n a).symm (modX n (depressedCubic a)) = (0, 1, 0) := by
  rw [← ofCoords_zero_one_zero n a, coords_symm_ofCoords]

/-- Every element of `ModRing n (depressedCubic a)` has unique `(s, t, u)` coordinates. -/
theorem existsUnique_coords {n : ℕ} {a : ℤ} (z : ModRing n (depressedCubic a)) :
    ∃! p : ZMod n × ZMod n × ZMod n, z = ofCoords n a p.1 p.2.1 p.2.2 := by
  refine ⟨(coords n a).symm z, (ofCoords_coords_symm n a z).symm, fun q hq ↦ ?_⟩
  dsimp only at hq
  rw [← coords_apply] at hq
  exact ((coords n a).eq_symm_apply).mpr hq.symm

end Coordinates

/-! ### 4. Section 2: First g.c.d. (`gcd(a, n) = 1`) -/

section FirstGcd

/-- Explicit relation `x * (x ^ 2 - a) = a` in `ModRing n (depressedCubic a)`. -/
theorem modX_mul_sub_eq (n : ℕ) (a : ℤ) :
    modX n (depressedCubic a) *
        (modX n (depressedCubic a) ^ 2 - (a : ModRing n (depressedCubic a))) =
      (a : ModRing n (depressedCubic a)) := by
  have hx3 := modX_pow_three' n a
  calc
    modX n (depressedCubic a) *
        (modX n (depressedCubic a) ^ 2 - (a : ModRing n (depressedCubic a)))
        = modX n (depressedCubic a) ^ 3 -
            (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) := by ring
    _ = ((a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) +
            (a : ModRing n (depressedCubic a))) -
          (a : ModRing n (depressedCubic a)) * modX n (depressedCubic a) := by rw [hx3]
    _ = (a : ModRing n (depressedCubic a)) := by ring

/-- If `(a : ZMod n)` is a unit, then `modX n (depressedCubic a)` is a unit in
`ModRing n (depressedCubic a)`. -/
theorem isUnit_modX_of_isUnit {n : ℕ} {a : ℤ} (ha : IsUnit (a : ZMod n)) :
    IsUnit (modX n (depressedCubic a)) := by
  have hcast : IsUnit (a : ModRing n (depressedCubic a)) := by
    rw [← of_intCast_zmod]
    exact ha.map _
  rw [← modX_mul_sub_eq] at hcast
  exact isUnit_of_mul_isUnit_left hcast

/-- Section 2 (First g.c.d.): if `Int.gcd a n = 1`, then `modX n (depressedCubic a)` is a unit
in `ModRing n (depressedCubic a)`. -/
theorem isUnit_modX_of_gcd_eq_one {n : ℕ} {a : ℤ} (hgcd : Int.gcd a n = 1) :
    IsUnit (modX n (depressedCubic a)) := by
  apply isUnit_modX_of_isUnit
  rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  exact hgcd

/-- Exact inverse formula for `modX n (depressedCubic a)` when `(a : ZMod n)` is a unit. -/
theorem modX_mul_inv_eq_one_of_isUnit {n : ℕ} {a : ℤ} (ha : IsUnit (a : ZMod n)) :
    modX n (depressedCubic a) *
        (AdjoinRoot.of (modPoly n (depressedCubic a)) (a : ZMod n)⁻¹ *
          (modX n (depressedCubic a) ^ 2 - (a : ModRing n (depressedCubic a)))) = 1 := by
  have hcop : IsCoprime a (n : ℤ) :=
    isCoprime_comm.mp ((ZMod.isUnit_intCast_iff_isCoprime a n).mp ha)
  calc
    modX n (depressedCubic a) *
        (AdjoinRoot.of (modPoly n (depressedCubic a)) (a : ZMod n)⁻¹ *
          (modX n (depressedCubic a) ^ 2 - (a : ModRing n (depressedCubic a))))
        = (modX n (depressedCubic a) *
            (modX n (depressedCubic a) ^ 2 - (a : ModRing n (depressedCubic a)))) *
            AdjoinRoot.of (modPoly n (depressedCubic a)) (a : ZMod n)⁻¹ := by ring
    _ = (a : ModRing n (depressedCubic a)) *
          AdjoinRoot.of (modPoly n (depressedCubic a)) (a : ZMod n)⁻¹ := by
        rw [modX_mul_sub_eq]
    _ = AdjoinRoot.of (modPoly n (depressedCubic a)) ((a : ZMod n) * (a : ZMod n)⁻¹) := by
        rw [map_mul, of_intCast_zmod]
    _ = 1 := by rw [ZMod.intCast_mul_inv_eq_one hcop, map_one]

/-- `modX n (depressedCubic a)` is a unit in `ModRing n (depressedCubic a)` if and only if
`(a : ZMod n)` is a unit. -/
theorem isUnit_modX_iff (n : ℕ) (a : ℤ) :
    IsUnit (modX n (depressedCubic a)) ↔ IsUnit (a : ZMod n) := by
  refine ⟨fun hx ↦ ?_, isUnit_modX_of_isUnit⟩
  obtain ⟨u, hu⟩ := hx
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : ModRing n (depressedCubic a))
  have hmk : AdjoinRoot.mk (modPoly n (depressedCubic a)) (X * p) = 1 := by
    rw [map_mul, AdjoinRoot.mk_X, ← modX_def, hp, ← hu, Units.mul_inv]
  rw [← map_one (AdjoinRoot.mk (modPoly n (depressedCubic a))), ← sub_eq_zero, ← map_sub,
    AdjoinRoot.mk_eq_zero] at hmk
  obtain ⟨q, hq⟩ := hmk
  have heval := congrArg (Polynomial.eval (0 : ZMod n)) hq
  simp only [eval_sub, eval_mul, eval_X, zero_mul, eval_one, zero_sub] at heval
  have hpoly0 : (modPoly n (depressedCubic a)).eval (0 : ZMod n) = -(a : ZMod n) := by
    rw [modPoly_depressedCubic_eq_cubic_toPoly]
    simp [Cubic.toPoly]
  rw [hpoly0] at heval
  have hneg : (a : ZMod n) * (q.eval 0) = 1 := by
    calc
      (a : ZMod n) * (q.eval 0) = -(-(a : ZMod n) * q.eval 0) := by ring
      _ = -(-1 : ZMod n) := by rw [← heval]
      _ = 1 := by ring
  exact ⟨⟨(a : ZMod n), q.eval 0, hneg, by rw [mul_comm, hneg]⟩, rfl⟩

/-- `modX n (depressedCubic a)` is a unit in `ModRing n (depressedCubic a)` if and only if
`Int.gcd a n = 1`. -/
theorem isUnit_modX_iff_gcd_eq_one (n : ℕ) (a : ℤ) :
    IsUnit (modX n (depressedCubic a)) ↔ Int.gcd a n = 1 := by
  rw [isUnit_modX_iff, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm,
    Int.isCoprime_iff_gcd_eq_one]

end FirstGcd

/-! ### 5. Modular Reduction and Chinese Remainder Homomorphisms -/

section ReductionAndCRT

/-- Mapping `modPoly n f` along `ZMod.castHom hdvd (ZMod m)` for `m ∣ n` yields `modPoly m f`. -/
@[simp]
theorem map_castHom_modPoly {m n : ℕ} (hdvd : m ∣ n) (f : ℤ[X]) :
    (modPoly n f).map (ZMod.castHom hdvd (ZMod m)) = modPoly m f := by
  rw [modPoly_def, modPoly_def, Polynomial.map_map]
  have hcomp : (ZMod.castHom hdvd (ZMod m)).comp (Int.castRingHom (ZMod n)) =
      Int.castRingHom (ZMod m) := by
    ext x
    simp
  rw [hcomp]

/-- Canonical modular projection ring homomorphism `ModRing n f →+* ModRing m f` when `m ∣ n`. -/
noncomputable def modRingCastHom {m n : ℕ} (hdvd : m ∣ n) (f : ℤ[X]) :
    ModRing n f →+* ModRing m f :=
  AdjoinRoot.map (ZMod.castHom hdvd (ZMod m)) (modPoly n f) (modPoly m f)
    (dvd_of_eq (map_castHom_modPoly hdvd f).symm)

/-- Definitional expansion of `CubicCompositeTest.modRingCastHom`. -/
theorem modRingCastHom_def {m n : ℕ} (hdvd : m ∣ n) (f : ℤ[X]) :
    modRingCastHom hdvd f =
      AdjoinRoot.map (ZMod.castHom hdvd (ZMod m)) (modPoly n f) (modPoly m f)
        (dvd_of_eq (map_castHom_modPoly hdvd f).symm) := rfl

/-- `modRingCastHom` maps `modX n f` to `modX m f`. -/
@[simp, grind =]
theorem modRingCastHom_modX {m n : ℕ} (hdvd : m ∣ n) (f : ℤ[X]) :
    modRingCastHom hdvd f (modX n f) = modX m f :=
  AdjoinRoot.map_root ..

/-- `modRingCastHom` maps `AdjoinRoot.of (modPoly n f) c` to
`AdjoinRoot.of (modPoly m f) (ZMod.castHom hdvd (ZMod m) c)`. -/
@[simp, grind =]
theorem modRingCastHom_of {m n : ℕ} (hdvd : m ∣ n) (f : ℤ[X]) (c : ZMod n) :
    modRingCastHom hdvd f (AdjoinRoot.of (modPoly n f) c) =
      AdjoinRoot.of (modPoly m f) (ZMod.castHom hdvd (ZMod m) c) :=
  AdjoinRoot.map_of ..

/-- `modRingCastHom` maps `AdjoinRoot.mk (modPoly n f) g` to
`AdjoinRoot.mk (modPoly m f) (g.map (ZMod.castHom hdvd (ZMod m)))`. -/
@[simp, grind =]
theorem modRingCastHom_mk {m n : ℕ} (hdvd : m ∣ n) (f : ℤ[X]) (g : (ZMod n)[X]) :
    modRingCastHom hdvd f (AdjoinRoot.mk (modPoly n f) g) =
      AdjoinRoot.mk (modPoly m f) (g.map (ZMod.castHom hdvd (ZMod m))) := by
  rw [modRingCastHom, AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
  exact AdjoinRoot.aeval_eq _

/-- `modRingCastHom` preserves `(s, t, u)` coordinates on `ModRing n (depressedCubic a)`. -/
theorem modRingCastHom_ofCoords {m n : ℕ} (hdvd : m ∣ n) (a : ℤ) (s t u : ZMod n) :
    modRingCastHom hdvd (depressedCubic a) (ofCoords n a s t u) =
      ofCoords m a (ZMod.castHom hdvd (ZMod m) s) (ZMod.castHom hdvd (ZMod m) t)
        (ZMod.castHom hdvd (ZMod m) u) := by
  simp [ofCoords_def]

/-- `modRingCastHom` for `n ∣ n` is the identity ring homomorphism. -/
@[simp]
theorem modRingCastHom_self (n : ℕ) (f : ℤ[X]) :
    modRingCastHom dvd_rfl f = RingHom.id (ModRing n f) := by
  apply AdjoinRoot.ringHom_ext
  · ext c
    simp
  · rw [RingHom.id_apply, ← modX_def, modRingCastHom_modX]

/-- `modRingCastHom` composes functorially along divisibility chains `k ∣ m ∣ n`. -/
theorem modRingCastHom_comp {k m n : ℕ} (hkm : k ∣ m) (hmn : m ∣ n) (f : ℤ[X]) :
    (modRingCastHom hkm f).comp (modRingCastHom hmn f) =
      modRingCastHom (dvd_trans hkm hmn) f := by
  apply AdjoinRoot.ringHom_ext
  · ext c
    simp only [RingHom.comp_apply, modRingCastHom_of]
    congr 1
    exact DFunLike.congr_fun (ZMod.castHom_comp hkm hmn) c
  · rw [RingHom.comp_apply, ← modX_def, modRingCastHom_modX, modRingCastHom_modX,
      modRingCastHom_modX]

/-- `modRingCastHom hdvd f` is surjective for every `m ∣ n`. -/
theorem modRingCastHom_surjective {m n : ℕ} (hdvd : m ∣ n) (f : ℤ[X]) :
    Function.Surjective (modRingCastHom hdvd f) := by
  intro y
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨g', rfl⟩ := Polynomial.map_surjective (ZMod.castHom hdvd (ZMod m))
    (ZMod.castHom_surjective hdvd) g
  exact ⟨AdjoinRoot.mk (modPoly n f) g', modRingCastHom_mk hdvd f g'⟩

private theorem chineseRemainder_fst_eq {p q : ℕ} (hcop : p.Coprime q) (c : ZMod (p * q)) :
    (ZMod.chineseRemainder hcop c).1 = ZMod.castHom (dvd_mul_right p q) (ZMod p) c := by
  have hdvd : p.lcm q ∣ p * q := Nat.lcm_dvd (dvd_mul_right p q) (dvd_mul_left q p)
  have h1 : (ZMod.chineseRemainder hcop c).1 = ZMod.cast c := by
    change (ZMod.castHom hdvd (ZMod p × ZMod q) c).1 = _
    rw [ZMod.castHom_apply, Prod.fst_zmod_cast]
  rw [h1, ZMod.castHom_apply]

private theorem chineseRemainder_snd_eq {p q : ℕ} (hcop : p.Coprime q) (c : ZMod (p * q)) :
    (ZMod.chineseRemainder hcop c).2 = ZMod.castHom (dvd_mul_left q p) (ZMod q) c := by
  have hdvd : p.lcm q ∣ p * q := Nat.lcm_dvd (dvd_mul_right p q) (dvd_mul_left q p)
  have h2 : (ZMod.chineseRemainder hcop c).2 = ZMod.cast c := by
    change (ZMod.castHom hdvd (ZMod p × ZMod q) c).2 = _
    rw [ZMod.castHom_apply, Prod.snd_zmod_cast]
  rw [h2, ZMod.castHom_apply]

private noncomputable def crtPolyGlue {p q : ℕ} (hcop : p.Coprime q)
    (g₁ : (ZMod p)[X]) (g₂ : (ZMod q)[X]) : (ZMod (p * q))[X] :=
  ∑ k ∈ g₁.support ∪ g₂.support,
    Polynomial.monomial k ((ZMod.chineseRemainder hcop).symm (g₁.coeff k, g₂.coeff k))

private theorem crtPolyGlue_coeff {p q : ℕ} (hcop : p.Coprime q)
    (g₁ : (ZMod p)[X]) (g₂ : (ZMod q)[X]) (k : ℕ) :
    (crtPolyGlue hcop g₁ g₂).coeff k =
      (ZMod.chineseRemainder hcop).symm (g₁.coeff k, g₂.coeff k) := by
  classical
  rw [crtPolyGlue, finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases hk : k ∈ g₁.support ∪ g₂.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hnk
      exact (hnk hk).elim
  · have h1 : g₁.coeff k = 0 := notMem_support_iff.mp fun h ↦ hk (Finset.mem_union_left _ h)
    have h2 : g₂.coeff k = 0 := notMem_support_iff.mp fun h ↦ hk (Finset.mem_union_right _ h)
    rw [Finset.sum_eq_zero]
    · rw [h1, h2, Prod.mk_zero_zero, map_zero]
    · intro j hj
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      simp [hjk]

private theorem crtPolyGlue_map_fst {p q : ℕ} (hcop : p.Coprime q)
    (g₁ : (ZMod p)[X]) (g₂ : (ZMod q)[X]) :
    (crtPolyGlue hcop g₁ g₂).map (ZMod.castHom (dvd_mul_right p q) (ZMod p)) = g₁ := by
  ext k
  rw [coeff_map, crtPolyGlue_coeff, ← chineseRemainder_fst_eq hcop,
    RingEquiv.apply_symm_apply]

private theorem crtPolyGlue_map_snd {p q : ℕ} (hcop : p.Coprime q)
    (g₁ : (ZMod p)[X]) (g₂ : (ZMod q)[X]) :
    (crtPolyGlue hcop g₁ g₂).map (ZMod.castHom (dvd_mul_left q p) (ZMod q)) = g₂ := by
  ext k
  rw [coeff_map, crtPolyGlue_coeff, ← chineseRemainder_snd_eq hcop,
    RingEquiv.apply_symm_apply]

/-- Forward ring homomorphism for the Chinese Remainder isomorphism on `ModRing (p * q) f`. -/
noncomputable def modRingChineseRemainderHom {p q : ℕ} (_hcop : p.Coprime q) (f : ℤ[X]) :
    ModRing (p * q) f →+* ModRing p f × ModRing q f :=
  RingHom.prod (modRingCastHom (dvd_mul_right p q) f) (modRingCastHom (dvd_mul_left q p) f)

/-- `modRingChineseRemainderHom` is bijective when `p.Coprime q`. -/
theorem modRingChineseRemainderHom_bijective {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X]) :
    Function.Bijective (modRingChineseRemainderHom hcop f) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    have hf1 : AdjoinRoot.mk (modPoly p f)
        (g.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))) = 0 := by
      simpa [modRingChineseRemainderHom] using congrArg Prod.fst hz
    have hf2 : AdjoinRoot.mk (modPoly q f)
        (g.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))) = 0 := by
      simpa [modRingChineseRemainderHom] using congrArg Prod.snd hz
    obtain ⟨h₁, hh₁⟩ := AdjoinRoot.mk_eq_zero.mp hf1
    obtain ⟨h₂, hh₂⟩ := AdjoinRoot.mk_eq_zero.mp hf2
    let h := crtPolyGlue hcop h₁ h₂
    have hfst : (modPoly (p * q) f * h).map (ZMod.castHom (dvd_mul_right p q) (ZMod p)) =
        g.map (ZMod.castHom (dvd_mul_right p q) (ZMod p)) := by
      rw [Polynomial.map_mul, map_castHom_modPoly, crtPolyGlue_map_fst, ← hh₁]
    have hsnd : (modPoly (p * q) f * h).map (ZMod.castHom (dvd_mul_left q p) (ZMod q)) =
        g.map (ZMod.castHom (dvd_mul_left q p) (ZMod q)) := by
      rw [Polynomial.map_mul, map_castHom_modPoly, crtPolyGlue_map_snd, ← hh₂]
    have hg : modPoly (p * q) f * h = g := by
      ext k
      apply (ZMod.chineseRemainder hcop).injective
      ext
      · have h1 := congrArg (fun P : (ZMod p)[X] ↦ P.coeff k) hfst
        rw [coeff_map, coeff_map] at h1
        rw [chineseRemainder_fst_eq, chineseRemainder_fst_eq, h1]
      · have h2 := congrArg (fun P : (ZMod q)[X] ↦ P.coeff k) hsnd
        rw [coeff_map, coeff_map] at h2
        rw [chineseRemainder_snd_eq, chineseRemainder_snd_eq, h2]
    exact AdjoinRoot.mk_eq_zero.mpr ⟨h, hg.symm⟩
  · obtain ⟨y₁, y₂⟩ := y
    obtain ⟨g₁, rfl⟩ := AdjoinRoot.mk_surjective y₁
    obtain ⟨g₂, rfl⟩ := AdjoinRoot.mk_surjective y₂
    refine ⟨AdjoinRoot.mk (modPoly (p * q) f) (crtPolyGlue hcop g₁ g₂), ?_⟩
    simp [modRingChineseRemainderHom, crtPolyGlue_map_fst, crtPolyGlue_map_snd]

/-- **Chinese Remainder Theorem for `ModRing`**: for coprime `p` and `q`,
`ModRing (p * q) f ≃+* ModRing p f × ModRing q f`. -/
noncomputable def modRingChineseRemainder {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X]) :
    ModRing (p * q) f ≃+* ModRing p f × ModRing q f :=
  RingEquiv.ofBijective (modRingChineseRemainderHom hcop f)
    (modRingChineseRemainderHom_bijective hcop f)

/-- Componentwise expansion of `CubicCompositeTest.modRingChineseRemainder`. -/
theorem modRingChineseRemainder_apply {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X])
    (x : ModRing (p * q) f) :
    modRingChineseRemainder hcop f x =
      (modRingCastHom (dvd_mul_right p q) f x, modRingCastHom (dvd_mul_left q p) f x) := rfl

/-- First projection of `CubicCompositeTest.modRingChineseRemainder`. -/
@[simp, grind =]
theorem fst_modRingChineseRemainder {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X])
    (x : ModRing (p * q) f) :
    (modRingChineseRemainder hcop f x).1 = modRingCastHom (dvd_mul_right p q) f x := rfl

/-- Second projection of `CubicCompositeTest.modRingChineseRemainder`. -/
@[simp, grind =]
theorem snd_modRingChineseRemainder {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X])
    (x : ModRing (p * q) f) :
    (modRingChineseRemainder hcop f x).2 = modRingCastHom (dvd_mul_left q p) f x := rfl

/-- `modRingChineseRemainder` sends `modX (p * q) f` to `(modX p f, modX q f)`. -/
@[simp, grind =]
theorem modRingChineseRemainder_modX {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X]) :
    modRingChineseRemainder hcop f (modX (p * q) f) = (modX p f, modX q f) := by
  simp [modRingChineseRemainder_apply]

/-- `modRingChineseRemainder` maps `AdjoinRoot.of (modPoly (p * q) f) c` componentwise via
`ZMod.castHom`. -/
@[simp, grind =]
theorem modRingChineseRemainder_of {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X])
    (c : ZMod (p * q)) :
    modRingChineseRemainder hcop f (AdjoinRoot.of (modPoly (p * q) f) c) =
      (AdjoinRoot.of (modPoly p f) (ZMod.castHom (dvd_mul_right p q) (ZMod p) c),
        AdjoinRoot.of (modPoly q f) (ZMod.castHom (dvd_mul_left q p) (ZMod q) c)) := by
  simp [modRingChineseRemainder_apply]

/-- `modRingChineseRemainder` maps `AdjoinRoot.mk (modPoly (p * q) f) g` componentwise. -/
@[simp, grind =]
theorem modRingChineseRemainder_mk {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X])
    (g : (ZMod (p * q))[X]) :
    modRingChineseRemainder hcop f (AdjoinRoot.mk (modPoly (p * q) f) g) =
      (AdjoinRoot.mk (modPoly p f) (g.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))),
        AdjoinRoot.mk (modPoly q f) (g.map (ZMod.castHom (dvd_mul_left q p) (ZMod q)))) := by
  simp [modRingChineseRemainder_apply]

/-- `(modRingChineseRemainder hcop f).symm` sends `(modX p f, modX q f)` to `modX (p * q) f`. -/
@[simp, grind =]
theorem modRingChineseRemainder_symm_modX {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X]) :
    (modRingChineseRemainder hcop f).symm (modX p f, modX q f) = modX (p * q) f := by
  rw [RingEquiv.symm_apply_eq, modRingChineseRemainder_modX]

/-- `(modRingChineseRemainder hcop f).symm` on scalar pairs `(of _ c₁, of _ c₂)` recovers
`of _ ((ZMod.chineseRemainder hcop).symm (c₁, c₂))`. -/
@[simp, grind =]
theorem modRingChineseRemainder_symm_of {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X])
    (c₁ : ZMod p) (c₂ : ZMod q) :
    (modRingChineseRemainder hcop f).symm
        (AdjoinRoot.of (modPoly p f) c₁, AdjoinRoot.of (modPoly q f) c₂) =
      AdjoinRoot.of (modPoly (p * q) f) ((ZMod.chineseRemainder hcop).symm (c₁, c₂)) := by
  rw [RingEquiv.symm_apply_eq, modRingChineseRemainder_of, ← chineseRemainder_fst_eq hcop,
    ← chineseRemainder_snd_eq hcop, RingEquiv.apply_symm_apply]

/-- Component characterization of `(modRingChineseRemainder hcop f).symm`. -/
theorem modRingChineseRemainder_symm_eq_iff {p q : ℕ} (hcop : p.Coprime q) (f : ℤ[X])
    (y₁ : ModRing p f) (y₂ : ModRing q f) (x : ModRing (p * q) f) :
    (modRingChineseRemainder hcop f).symm (y₁, y₂) = x ↔
      modRingCastHom (dvd_mul_right p q) f x = y₁ ∧
        modRingCastHom (dvd_mul_left q p) f x = y₂ := by
  rw [RingEquiv.symm_apply_eq, modRingChineseRemainder_apply, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

/-- Action of `modRingChineseRemainder` on quadratic coordinates `ofCoords`. -/
theorem modRingChineseRemainder_ofCoords {p q : ℕ} (hcop : p.Coprime q) (a : ℤ)
    (s t u : ZMod (p * q)) :
    modRingChineseRemainder hcop (depressedCubic a) (ofCoords (p * q) a s t u) =
      (ofCoords p a (ZMod.castHom (dvd_mul_right p q) (ZMod p) s)
          (ZMod.castHom (dvd_mul_right p q) (ZMod p) t)
          (ZMod.castHom (dvd_mul_right p q) (ZMod p) u),
        ofCoords q a (ZMod.castHom (dvd_mul_left q p) (ZMod q) s)
          (ZMod.castHom (dvd_mul_left q p) (ZMod q) t)
          (ZMod.castHom (dvd_mul_left q p) (ZMod q) u)) := by
  ext <;> simp [modRingCastHom_ofCoords]

end ReductionAndCRT

/-! ### 6. Concrete Non-Vacuity Witnesses (`ModRing 11 (depressedCubic 7)`) -/

section Witnesses

/-- `ModRing 11 (depressedCubic 7)` is a nontrivial ring. -/
theorem witness_nontrivial_modRing_11_7 : Nontrivial (ModRing 11 (depressedCubic 7)) := by
  have : Nontrivial (ZMod 11) := ZMod.nontrivial_iff.mpr (by decide)
  rw [ModRing, AdjoinRoot.nontrivial_iff_of_monic (modPoly_depressedCubic_monic 11 7),
    Polynomial.degree_eq_natDegree (modPoly_depressedCubic_ne_zero 7),
    modPoly_depressedCubic_natDegree_of_one_lt (by decide) 7]
  decide

/-- In `ModRing 11 (depressedCubic 7)`, `modX 11 (depressedCubic 7)` is a unit because
`gcd(7, 11) = 1`. -/
theorem witness_isUnit_modX_11_7 : IsUnit (modX 11 (depressedCubic 7)) :=
  isUnit_modX_of_gcd_eq_one (by decide)

/-- Distinct coordinate triples `(1, 2, 3)` and `(1, 2, 4)` give distinct elements in
`ModRing 11 (depressedCubic 7)`. -/
theorem witness_distinct_coords_11_7 :
    ofCoords 11 7 1 2 3 ≠ ofCoords 11 7 1 2 4 := by
  intro h
  have h123 := ofCoords_injective h
  have h34 : (3 : ZMod 11) = 4 := h123.2.2
  exact absurd h34 (by decide)

/-- Explicit evaluation of `x ^ 10 = 9 * x ^ 2 + 3 * x + 9` in `ModRing 11 (depressedCubic 7)`. -/
theorem witness_modX_pow_ten_11_7 :
    modX 11 (depressedCubic 7) ^ 10 = ofCoords 11 7 9 3 9 := by
  have hx5 : modX 11 (depressedCubic 7) ^ 5 = ofCoords 11 7 7 5 5 := by
    have hx4 : modX 11 (depressedCubic 7) ^ 4 =
        ofCoords 11 7 7 7 0 := by
      rw [modX_pow_four]
      simp [ofCoords_def, zmod_smul_eq_of_mul]
    have ha1 : ((7 : ℤ) : ZMod 11) * 7 + 0 = 5 := by decide
    have ha2 : ((7 : ℤ) : ZMod 11) * 7 = 5 := by decide
    calc
      modX 11 (depressedCubic 7) ^ 5
          = modX 11 (depressedCubic 7) ^ 4 * modX 11 (depressedCubic 7) := by ring
      _ = ofCoords 11 7 7 7 0 * modX 11 (depressedCubic 7) := by rw [hx4]
      _ = ofCoords 11 7 7 (((7 : ℤ) : ZMod 11) * 7 + 0) (((7 : ℤ) : ZMod 11) * 7) := by
          rw [ofCoords_mul_modX]
      _ = ofCoords 11 7 7 5 5 := by rw [ha1, ha2]
  calc
    modX 11 (depressedCubic 7) ^ 10
        = modX 11 (depressedCubic 7) ^ 5 * modX 11 (depressedCubic 7) ^ 5 := by ring
    _ = ofCoords 11 7 7 5 5 * ofCoords 11 7 7 5 5 := by rw [hx5]
    _ = ofCoords 11 7 9 3 9 := by
        rw [ofCoords_mul]
        have h1 : (7 : ZMod 11) * 7 * 7 + 7 * 5 + 5 * 5 + 5 * 7 = 9 := by decide
        have h2 : (7 : ZMod 11) * 7 * 7 + 7 * (7 * 5 + 5 * 7) + 5 * 5 + 5 * 5 = 3 := by decide
        have h3 : (7 : ZMod 11) * (7 * 5 + 5 * 7) + 5 * 5 = 9 := by decide
        rw [show ((7 : ℤ) : ZMod 11) = 7 by decide, h1, h2, h3]

/-- Concrete check of `B ^ 2 + B + 1 = -x ^ 2 + x + 7` for `B = x ^ 10` in
`ModRing 11 (depressedCubic 7)`. -/
theorem witness_cubic_identity_11_7 :
    let B := modX 11 (depressedCubic 7) ^ 10
    B ^ 2 + B + 1 =
      -(modX 11 (depressedCubic 7) ^ 2) + modX 11 (depressedCubic 7) + 7 := by
  dsimp only
  rw [witness_modX_pow_ten_11_7]
  have hsq : ofCoords 11 7 9 3 9 * ofCoords 11 7 9 3 9 = ofCoords 11 7 1 9 8 := by
    rw [ofCoords_mul]
    have h1 : (7 : ZMod 11) * 9 * 9 + 9 * 9 + 3 * 3 + 9 * 9 = 1 := by decide
    have h2 : (7 : ZMod 11) * 9 * 9 + 7 * (9 * 3 + 3 * 9) + 3 * 9 + 9 * 3 = 9 := by decide
    have h3 : (7 : ZMod 11) * (9 * 3 + 3 * 9) + 9 * 9 = 8 := by decide
    rw [show ((7 : ℤ) : ZMod 11) = 7 by decide, h1, h2, h3]
  have hlhs : ofCoords 11 7 9 3 9 ^ 2 + ofCoords 11 7 9 3 9 + 1 = ofCoords 11 7 10 1 7 := by
    rw [sq, hsq, ← ofCoords_zero_zero_one 11 7, ofCoords_add, ofCoords_add]
    have h1 : (1 : ZMod 11) + 9 + 0 = 10 := by decide
    have h2 : (9 : ZMod 11) + 3 + 0 = 1 := by decide
    have h3 : (8 : ZMod 11) + 9 + 1 = 7 := by decide
    rw [h1, h2, h3]
  rw [hlhs, ofCoords_def]
  have hm1 : ((10 : ZMod 11) : ModRing 11 (depressedCubic 7)) = -1 := by
    have : (10 : ZMod 11) = -1 := by decide
    rw [this, map_neg, map_one]
  have hm7 : ((7 : ZMod 11) : ModRing 11 (depressedCubic 7)) = 7 := by
    rw [show (7 : ZMod 11) = ((7 : ℕ) : ZMod 11) from rfl, map_natCast]
    norm_num
  rw [hm1, map_one, hm7]
  ring

/-- Concrete CRT decomposition witness on `ModRing (3 * 11) (depressedCubic 7)`. -/
theorem witness_crt_3_11_7 :
    modRingChineseRemainder (by decide : Nat.Coprime 3 11) (depressedCubic 7)
        (modX (3 * 11) (depressedCubic 7)) =
      (modX 3 (depressedCubic 7), modX 11 (depressedCubic 7)) :=
  modRingChineseRemainder_modX (by decide) (depressedCubic 7)

end Witnesses

end Papers.arxiv_2505_02167

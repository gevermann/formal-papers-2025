module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Papers.arxiv_2511_15834.GolombWelch

import Mathlib.NumberTheory.Divisors

/-!
# Symmetry Dichotomy and Enumeration of Prime-Order Inscribed Polygons

Direct formalization under standard Lean axioms of Part II (Sections 5–7) of Rolf Haag,
*Circularity and Symmetries of $p$ and $p^{2}$-polygons*:
1. **Prime symmetry dichotomy and category partitions**: for prime `p`, every inscribed
   `p`-polygon (and rotational equivalence class) has `0`, `1`, or `p` symmetry axes, giving
   `|X_1(p)| + |X_p(p)| = |X_{1+}(p)|` and `|X_0(p)| + |X_1(p)| + |X_p(p)| = |X(p)|` for prime
   `p ≥ 3`.
2. **All `p`-polygon equivalence classes (`|X(p)|`)**: specialization of Golomb–Welch (1960) to
   prime `p ≥ 5` (`p.divisors = {1, p}`), yielding `2 * p * |X(p)| = (p - 1)! + (p - 1)^2` and
   `|X(p)| = ((p - 1)! + (p - 1)^2) / (2 * p)`.
3. **Regular `p`-polygon classes (`|X_p(p)|`)**: specialization of Euler–Coxeter to prime `p ≥ 5`,
   yielding `2 * |X_p(p)| = p - 1` and `|X_p(p)| = (p - 1) / 2`.
4. **Symmetric and uniaxial `p`-polygon classes (`|X_{1+}(p)|`, `|X_1(p)|`)**: exact counts for
   prime `p ≥ 5`, via the antipodal bijection of `AntipodalEquiv.lean` and subtraction of
   `|X_p(p)|`.
5. **Asymmetric `p`-polygon classes (`|X_0(p)|`)**: exact count by subtracting `|X_{1+}(p)|` from
   `|X(p)|` (with verified non-underflow of the natural-number subtraction).

## Main declarations

- **Prime symmetry dichotomy & partitions**: `InscribedPolygon.numSymmetryAxes_mem_prime`,
  `InscribedPolygonClass.numSymmetryAxes_mem_prime`, `card_uniAxial_add_card_regular_prime`,
  `card_zeroAxis_add_card_uniAxial_add_card_regular_prime`.
- **All `p`-polygon equivalence classes (`|X(p)|`)**:
  `two_mul_mul_card_inscribedPolygonClass_prime`, `card_inscribedPolygonClass_prime`.
- **Regular `p`-polygons (`|X_p(p)|`)**: `two_mul_card_regularPolygonClass_prime`,
  `card_regularPolygonClass_prime`.
- **Symmetric & uniaxial `p`-polygons (`|X_{1+}(p)|`, `|X_1(p)|`)**:
  `card_symmetricPolygonClass_prime`, `card_uniAxialPolygonClass_prime`.
- **Asymmetric `p`-polygons (`|X_0(p)|`)**: `symmetricTerm_le_totalTerm_prime`,
  `two_mul_mul_card_zeroAxisPolygonClass_prime`, `card_zeroAxisPolygonClass_prime`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex` Part II:
- Section 5:
  `InscribedPolygon.numSymmetryAxes_mem_prime`, `InscribedPolygonClass.numSymmetryAxes_mem_prime`,
  `card_uniAxial_add_card_regular_prime`,
  `card_zeroAxis_add_card_uniAxial_add_card_regular_prime`.
- Sections 6.2 & 7.1:
  `two_mul_mul_card_inscribedPolygonClass_prime`, `card_inscribedPolygonClass_prime`.
- Section 6.3:
  `two_mul_card_regularPolygonClass_prime`, `card_regularPolygonClass_prime`.
- Sections 6.4 & 7.2:
  `card_symmetricPolygonClass_prime`, `card_uniAxialPolygonClass_prime`.
- Sections 6.5 & 7.3:
  `two_mul_mul_card_zeroAxisPolygonClass_prime`, `card_zeroAxisPolygonClass_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Prime Symmetry Dichotomy and Category Partitions -/

section PrimeSymmetryDichotomy

namespace InscribedPolygon

/-- For prime `p`, every inscribed `p`-polygon has `0`, `1`, or `p` symmetry axes. -/
theorem numSymmetryAxes_mem_prime {p : ℕ} (hp : Nat.Prime p) (P : InscribedPolygon p) :
    P.numSymmetryAxes = 0 ∨ P.numSymmetryAxes = 1 ∨ P.numSymmetryAxes = p := by
  by_cases h0 : P.numSymmetryAxes = 0
  · exact Or.inl h0
  · have hpos : 1 ≤ P.numSymmetryAxes := Nat.one_le_iff_ne_zero.mpr h0
    exact Or.inr ((Nat.dvd_prime hp).mp (P.numSymmetryAxes_dvd_of_one_le hpos))

end InscribedPolygon

namespace InscribedPolygonClass

/-- For prime `p`, every rotational equivalence class of `p`-polygons has `0`, `1`, or `p`
symmetry axes. -/
theorem numSymmetryAxes_mem_prime {p : ℕ} (hp : Nat.Prime p) (C : InscribedPolygonClass p) :
    C.numSymmetryAxes = 0 ∨ C.numSymmetryAxes = 1 ∨ C.numSymmetryAxes = p := by
  induction C using ind with
  | h P =>
    rw [numSymmetryAxes_toClass]
    exact P.numSymmetryAxes_mem_prime hp

end InscribedPolygonClass

/-- For prime `p ≥ 3`, symmetric `p`-polygon classes (`≥ 1` axis) partition into uniaxial
(`1`-axis) and regular (`p`-axis) classes: `|X_1(p)| + |X_p(p)| = |X_{1+}(p)|`. -/
theorem card_uniAxial_add_card_regular_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (UniAxialPolygonClass p) + Nat.card (RegularPolygonClass p) =
      Nat.card (SymmetricPolygonClass p) := by
  classical
  have hp_ne1 : p ≠ 1 := by omega
  rw [← Nat.card_sum]
  refine Nat.card_congr ⟨Sum.elim (fun x ↦ ⟨x.1, by simp [x.2]⟩)
    (fun x ↦ ⟨x.1, by rw [x.2]; exact le_trans (by decide : 1 ≤ 3) hp3⟩), fun C ↦
    if h1 : C.1.numSymmetryAxes = 1 then Sum.inl ⟨C.1, h1⟩
    else Sum.inr ⟨C.1, by
      rcases C.1.numSymmetryAxes_mem_prime hp with h0 | h1' | hp'
      · have hle := C.2; omega
      · exact absurd h1' h1
      · exact hp'⟩, ?_, fun C ↦ by
      by_cases h1 : C.1.numSymmetryAxes = 1 <;> simp [h1]⟩
  rintro (⟨C, hC⟩ | ⟨C, hC⟩)
  · simp [hC]
  · simp [hC, hp_ne1]

/-- For prime `p ≥ 3`, rotational equivalence classes of `p`-polygons partition into asymmetric
(`0`-axis), uniaxial (`1`-axis), and regular (`p`-axis) classes:
`|X_0(p)| + |X_1(p)| + |X_p(p)| = |X(p)|`. -/
theorem card_zeroAxis_add_card_uniAxial_add_card_regular_prime {p : ℕ} (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) :
    Nat.card (ZeroAxisPolygonClass p) + Nat.card (UniAxialPolygonClass p) +
        Nat.card (RegularPolygonClass p) =
      Nat.card (InscribedPolygonClass p) := by
  rw [add_assoc, card_uniAxial_add_card_regular_prime hp hp3,
    InscribedPolygonClass.card_zeroAxis_add_card_symmetric p]

end PrimeSymmetryDichotomy

/-! ### 2. All `p`-Polygon Equivalence Classes (`|X(p)|`) -/

section AllPrimePolygons

/-- Cleared-denominator count of all rotational equivalence classes of `p`-polygons (`|X(p)|`)
for prime `p ≥ 5`: `2 * p * |X(p)| = (p - 1)! + (p - 1)^2`. -/
theorem two_mul_mul_card_inscribedPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    2 * p * Nat.card (InscribedPolygonClass p) = (p - 1).factorial + (p - 1) ^ 2 := by
  have hp3 : 3 ≤ p := by omega
  have hp_pos : 0 < p := hp.pos
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hgw := two_mul_sq_mul_card_inscribedPolygonClass hp3 hodd
  have hp_ne1 : (1 : ℕ) ≠ p := hp.ne_one.symm
  have hdiv : p.divisors = {1, p} := Nat.Prime.divisors hp
  have hsum :
      (∑ d ∈ p.divisors, (p / d).totient ^ 2 * d.factorial * (p / d) ^ d) =
        p * ((p - 1).factorial + (p - 1) ^ 2) := by
    rw [hdiv, Finset.sum_pair hp_ne1]
    simp only [Nat.div_one, Nat.factorial_one, pow_one, Nat.div_self hp_pos, Nat.totient_one,
      one_pow, one_mul, mul_one, Nat.totient_prime hp]
    have hfac : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred hp_pos.ne').symm
    rw [hfac]
    ring
  have hmul : p * (2 * p * Nat.card (InscribedPolygonClass p)) =
      p * ((p - 1).factorial + (p - 1) ^ 2) := by
    calc
      p * (2 * p * Nat.card (InscribedPolygonClass p))
        = 2 * p ^ 2 * Nat.card (InscribedPolygonClass p) := by ring
      _ = ∑ d ∈ p.divisors, (p / d).totient ^ 2 * d.factorial * (p / d) ^ d := hgw
      _ = p * ((p - 1).factorial + (p - 1) ^ 2) := hsum
  exact Nat.eq_of_mul_eq_mul_left hp_pos hmul

/-- Exact count of all rotational equivalence classes of `p`-polygons for prime `p ≥ 5`:
`|X(p)| = ((p - 1)! + (p - 1)^2) / (2 * p)`. -/
theorem card_inscribedPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.card (InscribedPolygonClass p) = ((p - 1).factorial + (p - 1) ^ 2) / (2 * p) := by
  have h2p_pos : 0 < 2 * p := by omega
  have h := two_mul_mul_card_inscribedPolygonClass_prime hp hp5
  rw [← h, Nat.mul_div_cancel_left _ h2p_pos]

end AllPrimePolygons

/-! ### 3. Regular `p`-Polygon Classes (`|X_p(p)|`) -/

section RegularPrimePolygons

/-- Twice the number of regular (and regular star) `p`-polygon classes for prime `p ≥ 5`:
`2 * |X_p(p)| = p - 1`. -/
theorem two_mul_card_regularPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    2 * Nat.card (RegularPolygonClass p) = p - 1 := by
  rw [two_mul_card_regularPolygonClass (by omega : 3 ≤ p), Nat.totient_prime hp]

/-- Exact count of regular (and regular star) `p`-polygon classes for prime `p ≥ 5`:
`|X_p(p)| = (p - 1) / 2`. -/
theorem card_regularPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.card (RegularPolygonClass p) = (p - 1) / 2 := by
  have h := two_mul_card_regularPolygonClass_prime hp hp5
  omega

end RegularPrimePolygons

/-! ### 4. Symmetric and Uniaxial `p`-Polygon Classes (`|X_{1+}(p)|`, `|X_1(p)|`) -/

section SymmetricPrimePolygons

/-- Exact count of symmetric `p`-polygon classes (`≥ 1` symmetry axis) for prime `p ≥ 5`:
`|X_{1+}(p)| = ((p - 1) / 2) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2)!`. -/
theorem card_symmetricPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.card (SymmetricPolygonClass p) =
      ((p - 1) / 2) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial :=
  card_symmetricPolygonClass_odd hp5 (hp.odd_of_ne_two (by omega))

/-- Exact count of uniaxial `p`-polygon classes (exactly `1` symmetry axis) for prime `p ≥ 5`:
`|X_1(p)| = ((p - 1) / 2) * (2 ^ ((p - 3) / 2) * ((p - 3) / 2)! - 1)`. -/
theorem card_uniAxialPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.card (UniAxialPolygonClass p) =
      ((p - 1) / 2) * (2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial - 1) := by
  have hpart := card_uniAxial_add_card_regular_prime hp (by omega : 3 ≤ p)
  rw [card_regularPolygonClass_prime hp hp5, card_symmetricPolygonClass_prime hp hp5] at hpart
  have hpos : 1 ≤ 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial :=
    Nat.succ_le_of_lt (by positivity)
  have hmul :
      ((p - 1) / 2) * (2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial - 1) + (p - 1) / 2 =
        ((p - 1) / 2) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial := by
    calc
      ((p - 1) / 2) * (2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial - 1) + (p - 1) / 2
        = ((p - 1) / 2) * (2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial - 1) +
            ((p - 1) / 2) * 1 := by rw [mul_one]
      _ = ((p - 1) / 2) * ((2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial - 1) + 1) := by
          rw [← Nat.mul_add]
      _ = ((p - 1) / 2) * (2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial) := by
          rw [Nat.sub_add_cancel hpos]
      _ = ((p - 1) / 2) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial := by ring
  omega

end SymmetricPrimePolygons

/-! ### 5. Asymmetric `p`-Polygon Classes (`|X_0(p)|`) -/

section AsymmetricPrimePolygons

private lemma two_mul_mul_card_zeroAxis_add_symmetric_prime {p : ℕ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) :
    2 * p * Nat.card (ZeroAxisPolygonClass p) +
        p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial =
      (p - 1) ^ 2 + (p - 1).factorial := by
  have hpart := InscribedPolygonClass.card_zeroAxis_add_card_symmetric p
  have h2p :
      2 * p * Nat.card (ZeroAxisPolygonClass p) + 2 * p * Nat.card (SymmetricPolygonClass p) =
        2 * p * Nat.card (InscribedPolygonClass p) := by
    rw [← Nat.mul_add, hpart]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd
  have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hsym_mul :
      2 * p * Nat.card (SymmetricPolygonClass p) =
        p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial := by
    rw [card_symmetricPolygonClass_prime hp hp5]
    calc
      2 * p * (((p - 1) / 2) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial)
        = p * (2 * ((p - 1) / 2)) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial := by ring
      _ = p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial := by rw [heven]
  rw [hsym_mul, two_mul_mul_card_inscribedPolygonClass_prime hp hp5,
    add_comm (p - 1).factorial] at h2p
  exact h2p

/-- Non-underflow bound for the `|X_0(p)|` numerator (`p ≥ 5` prime):
`p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2)! ≤ (p - 1)^2 + (p - 1)!`. -/
theorem symmetricTerm_le_totalTerm_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial ≤
      (p - 1) ^ 2 + (p - 1).factorial :=
  le_add_self.trans_eq (two_mul_mul_card_zeroAxis_add_symmetric_prime hp hp5)

/-- Cleared-denominator count of asymmetric `p`-polygon classes (`0` symmetry axes, `|X_0(p)|`)
for prime `p ≥ 5`:
`2 * p * |X_0(p)| = (p - 1)^2 + (p - 1)! - p * (p - 1) * 2^((p - 3)/2) * ((p - 3)/2)!`. -/
theorem two_mul_mul_card_zeroAxisPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    2 * p * Nat.card (ZeroAxisPolygonClass p) =
      (p - 1) ^ 2 + (p - 1).factorial -
        p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial :=
  Nat.eq_sub_of_add_eq (two_mul_mul_card_zeroAxis_add_symmetric_prime hp hp5)

/-- Exact count of asymmetric `p`-polygon classes (`0` symmetry axes) for prime `p ≥ 5`:
`|X_0(p)| = ((p - 1)^2 + (p - 1)! - p * (p - 1) * 2^((p - 3)/2) * ((p - 3)/2)!) / (2 * p)`. -/
theorem card_zeroAxisPolygonClass_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.card (ZeroAxisPolygonClass p) =
      ((p - 1) ^ 2 + (p - 1).factorial -
        p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial) / (2 * p) := by
  have h2p_pos : 0 < 2 * p := by omega
  have h := two_mul_mul_card_zeroAxisPolygonClass_prime hp hp5
  rw [← h, Nat.mul_div_cancel_left _ h2p_pos]

end AsymmetricPrimePolygons

end Papers.arxiv_2511_15834

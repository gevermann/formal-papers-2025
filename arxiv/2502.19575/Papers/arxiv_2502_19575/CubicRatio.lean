module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Polynomial Continued
   Fractions for Algebraic Numbers", arXiv:2502.19575, https://arxiv.org/abs/2502.19575.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Polynomial Ratio, Discriminant Relation, and Trinomial Generators

Formalizes Definition 2.4, Lemma 2.5 (`\label{lem1}`), Lemma 2.6 (`\label{lem2}`), and
Corollary 2.7 (`\label{cor2}`) of Henri Cohen's *Polynomial Continued Fractions for Algebraic
Numbers* (`arXiv:2502.19575`).

## Main declarations

- `cubicRatio`, `polyToCubic`, `polyRatio`, `algNumRatio`, `fieldElemRatio`,
  `algNumRatio_eq_charpoly`, `algNumRatio_affine`, `minpoly_discr_ne_zero`: the cubic invariant
  $r(P) = \frac{4(3ac - b^2)^3}{(27a^2 d - 9abc + 2b^3)^2}$ for a cubic polynomial
  $P(x) = ax^3 + bx^2 + cx + d$, a cubic algebraic number $u \in \mathbb{R}$, and an element
  $u \in K$ of a `ℚ`-algebra (Definition 2.4).
- `cubicRatio_add_one_eq`, `cubicRatio_lt_neg_one_of_discr_pos`,
  `neg_one_lt_cubicRatio_of_discr_neg`: the identity
  $r(P) + 1 = -\frac{27a^2 \disc(P)}{(27a^2 d - 9abc + 2b^3)^2}$ and the discriminant sign
  dichotomy $\disc(P) > 0 \implies r(P) < -1$ and $\disc(P) < 0 \implies r(P) > -1$
  (Lemma 2.5 / `\label{lem1}`).
- `exists_cubicRatio_gt`, `numberField_exists_cubicRatio_gt`: unboundedness of $|r(w)|$ for
  $w \in \mathbb{Q}(u)$ and in any abstract cubic number field $K$
  (Lemma 2.6 / `\label{lem2}`).
- `exists_trinomial_generator`, `exists_middle_trinomial_generator`,
  `discr_pos_iff_isTotallyReal`, `exists_trinomial_generator_isTotallyReal`,
  `numberField_exists_trinomial_generator`: existence of a defining trinomial equation
  $x^3 - cx + c = 0$ for $\mathbb{Q}(u)$ and any abstract cubic number field $K$ with $|c|$
  arbitrarily large, satisfying $c > 27/4$ when $\disc > 0$ (totally real) and $c < 27/4$
  (indeed $c < -27/4$) when $\disc < 0$ (Corollary 2.7 / `\label{cor2}`).

## Source correspondence

From `main.tex` (`arXiv:2502.19575`):
- Definition 2.4 (lines 142–154): `cubicRatio`, `polyToCubic`, `polyRatio`, `algNumRatio`,
  `fieldElemRatio`, `fieldElemRatio_def`, `fieldElemRatio_real_eq`,
  `algNumRatio_eq_charpoly`, `algNumRatio_affine`, `cubicRatio_depressed`,
  `cubicRatio_trinomial`.
- Lemma 2.5 (`\label{lem1}`, lines 158–163): `cubicRatio_add_one_eq`,
  `cubicRatio_lt_neg_one_of_discr_pos`, `neg_one_lt_cubicRatio_of_discr_neg`.
- Lemma 2.6 (`\label{lem2}`, lines 165–176): `exists_cubicRatio_gt`,
  `numberField_exists_realEmbedding_of_odd_finrank`, `numberField_exists_cubicRatio_gt`.
- Corollary 2.7 (`\label{cor2}`, lines 178–187): `exists_trinomial_generator`,
  `exists_middle_trinomial_generator`, `discr_pos_iff_isTotallyReal`,
  `exists_trinomial_generator_isTotallyReal`, `numberField_exists_trinomial_generator`.
-/

public section

namespace Papers.arxiv_2502_19575

open Polynomial

/-! ### Ratio $r(P)$ of a cubic polynomial and discriminant identity -/

/-- The cubic ratio $r(P) = \frac{4(3ac - b^2)^3}{(27a^2 d - 9abc + 2b^3)^2}$
for $P(x) = ax^3 + bx^2 + cx + d$. -/
def cubicRatio {F : Type*} [Field F] (P : Cubic F) : F :=
  4 * (3 * P.a * P.c - P.b ^ 2) ^ 3 /
    (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) ^ 2

/-- Unfolding formula for `cubicRatio`. -/
theorem cubicRatio_def {F : Type*} [Field F] (P : Cubic F) :
    cubicRatio P =
      4 * (3 * P.a * P.c - P.b ^ 2) ^ 3 /
        (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) ^ 2 := by rfl

/-- Extract the `Cubic F` record of degree-`≤ 3` coefficients of a polynomial `P : F[X]`. -/
noncomputable def polyToCubic {F : Type*} [Semiring F] (P : F[X]) : Cubic F :=
  ⟨P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0⟩

/-- Unfolding formula for `polyToCubic`. -/
theorem polyToCubic_def {F : Type*} [Semiring F] (P : F[X]) :
    polyToCubic P = ⟨P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0⟩ := by rfl

/-- The cubic ratio $r(P)$ of a polynomial `P : F[X]`. -/
noncomputable def polyRatio {F : Type*} [Field F] (P : F[X]) : F :=
  cubicRatio (polyToCubic P)

/-- Unfolding formula for `polyRatio`. -/
theorem polyRatio_def {F : Type*} [Field F] (P : F[X]) :
    polyRatio P = cubicRatio (polyToCubic P) := by rfl

/-- The cubic ratio $r(u) := r(\mathrm{minpoly}_{\mathbb{Q}}(u))$ of an algebraic number
`u : ℝ`. -/
noncomputable def algNumRatio (u : ℝ) : ℚ :=
  polyRatio (minpoly ℚ u)

/-- Unfolding formula for `algNumRatio`. -/
theorem algNumRatio_def (u : ℝ) : algNumRatio u = polyRatio (minpoly ℚ u) := by rfl

/-- For a depressed cubic $P(x) = x^3 + ax + b$ with $b \ne 0$, $r(P) = 4a^3 / (27b^2)$. -/
theorem cubicRatio_depressed {F : Type*} [Field F] [CharZero F] (a b : F) (hb : b ≠ 0) :
    cubicRatio (⟨1, 0, a, b⟩ : Cubic F) = 4 * a ^ 3 / (27 * b ^ 2) := by
  rw [cubicRatio_def]
  have hden : (27 * (1 : F) ^ 2 * b - 9 * 1 * 0 * a + 2 * 0 ^ 3) ^ 2 ≠ 0 := by
    simp [hb]
  field_simp
  ring

/-- For a trinomial cubic $P(x) = x^3 - cx + c$ with $c \ne 0$, $r(P) = -4c / 27$. -/
theorem cubicRatio_trinomial {F : Type*} [Field F] [CharZero F] (c : F) (hc : c ≠ 0) :
    cubicRatio (⟨1, 0, -c, c⟩ : Cubic F) = -4 * c / 27 := by
  rw [cubicRatio_depressed (-c) c hc]
  field_simp

/-- Whenever $27a^2 d - 9abc + 2b^3 \ne 0$, we have
$r(P) + 1 = -\frac{27 a^2 \disc(P)}{(27a^2 d - 9abc + 2b^3)^2}$. -/
theorem cubicRatio_add_one_eq {F : Type*} [Field F] (P : Cubic F)
    (hden : 27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3 ≠ 0) :
    cubicRatio P + 1 =
      -(27 * P.a ^ 2 * P.discr) /
        (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) ^ 2 := by
  rw [cubicRatio_def, Cubic.discr]
  have hsq : (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hden
  rw [div_add_one hsq]
  congr 1
  ring

/-- For an irreducible cubic polynomial $P \in \mathbb{Q}[X]$ ($P.a \ne 0$), the denominator
$27a^2 d - 9abc + 2b^3$ of $r(P)$ is nonzero (otherwise $-b/(3a)$ would be a rational root). -/
theorem irred_cubic_ratio_den_ne_zero (P : Cubic ℚ) (ha : P.a ≠ 0)
    (hirr : Irreducible P.toPoly) :
    27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3 ≠ 0 := by
  intro hden0
  have hroot : P.toPoly.IsRoot (-P.b / (3 * P.a)) := by
    simp only [IsRoot, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have ha3 : (3 * P.a) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) ha)
    have hid : P.a * (-P.b / (3 * P.a)) ^ 3 + P.b * (-P.b / (3 * P.a)) ^ 2 +
        P.c * (-P.b / (3 * P.a)) + P.d =
        (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) / (27 * P.a ^ 2) := by
      field_simp
      ring
    rw [hid, hden0, zero_div]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  rcases hirr.isUnit_or_isUnit hq with h1 | hq_unit
  · exact Polynomial.not_isUnit_X_sub_C _ h1
  · have hdeg_q : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hdeg_P : P.toPoly.natDegree = 3 := Cubic.natDegree_of_a_ne_zero ha
    have hdeg_mul :
        P.toPoly.natDegree = (X - C (-P.b / (3 * P.a))).natDegree + q.natDegree := by
      rw [hq, natDegree_mul (X_sub_C_ne_zero _) hq_unit.ne_zero]
    rw [hdeg_P, natDegree_X_sub_C, hdeg_q] at hdeg_mul
    omega

/-- If $P \in \mathbb{Q}[X]$ is an irreducible cubic with $\disc(P) > 0$, then $r(P) < -1$. -/
theorem cubicRatio_lt_neg_one_of_discr_pos (P : Cubic ℚ) (ha : P.a ≠ 0)
    (hirr : Irreducible P.toPoly) (hdisc : 0 < P.discr) :
    cubicRatio P < -1 := by
  have hden := irred_cubic_ratio_den_ne_zero P ha hirr
  have hid := cubicRatio_add_one_eq P hden
  have hnum : 0 < 27 * P.a ^ 2 * P.discr :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ha)) hdisc
  have hsq : 0 < (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) ^ 2 :=
    sq_pos_of_ne_zero hden
  have hneg : cubicRatio P + 1 < 0 := by
    rw [hid, neg_div]
    exact neg_lt_zero.mpr (div_pos hnum hsq)
  linarith

/-- If $P \in \mathbb{Q}[X]$ is an irreducible cubic with $\disc(P) < 0$, then $r(P) > -1$. -/
theorem neg_one_lt_cubicRatio_of_discr_neg (P : Cubic ℚ) (ha : P.a ≠ 0)
    (hirr : Irreducible P.toPoly) (hdisc : P.discr < 0) :
    -1 < cubicRatio P := by
  have hden := irred_cubic_ratio_den_ne_zero P ha hirr
  have hid := cubicRatio_add_one_eq P hden
  have hnum : 27 * P.a ^ 2 * P.discr < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_ne_zero ha)) hdisc
  have hsq : 0 < (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) ^ 2 :=
    sq_pos_of_ne_zero hden
  have hpos : 0 < cubicRatio P + 1 := by
    rw [hid, neg_div]
    exact neg_pos.mpr (div_neg_of_neg_of_pos hnum hsq)
  linarith

/-! ### Discriminant nonvanishing, characteristic polynomial, and affine invariance -/

private lemma monic_cubic_eq_toPoly {P : ℚ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3) :
    P = (⟨1, P.coeff 2, P.coeff 1, P.coeff 0⟩ : Cubic ℚ).toPoly := by
  ext n
  rcases lt_or_ge 3 n with hgt | hle
  · have h0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, Cubic.coeff_eq_zero hgt]
  · interval_cases n <;> simp [Cubic.toPoly]
    have hlc : P.coeff 3 = 1 := hdeg ▸ hmon.leadingCoeff
    simp [hlc]

/-- For an algebraic real number `u` of degree `3` over `ℚ`, the discriminant of its
minimal polynomial is nonzero. -/
theorem minpoly_discr_ne_zero {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) :
    (polyToCubic (minpoly ℚ u)).discr ≠ 0 := by
  set P0 := minpoly ℚ u
  have hP0_mon : P0.Monic := minpoly.monic hu
  have hP0_irred : Irreducible P0 := minpoly.irreducible hu
  have hP0_eq : P0 = (⟨1, P0.coeff 2, P0.coeff 1, P0.coeff 0⟩ : Cubic ℚ).toPoly :=
    monic_cubic_eq_toPoly hP0_mon hdeg
  have hp : polyToCubic P0 = ⟨1, P0.coeff 2, P0.coeff 1, P0.coeff 0⟩ := by
    rw [polyToCubic_def, hP0_eq]
    ext <;> simp [Cubic.toPoly]
  rw [hp]
  intro hd0
  let L := P0.SplittingField
  have hsp :
      ((⟨1, P0.coeff 2, P0.coeff 1, P0.coeff 0⟩ : Cubic ℚ).toPoly.map
        (algebraMap ℚ L)).Splits := by
    rw [← hP0_eq]
    exact SplittingField.splits P0
  have hnodup :
      ((⟨1, P0.coeff 2, P0.coeff 1, P0.coeff 0⟩ : Cubic ℚ).map
        (algebraMap ℚ L)).roots.Nodup := by
    rw [Cubic.roots, Cubic.map_toPoly, ← hP0_eq]
    exact Polynomial.nodup_roots hP0_irred.separable.map
  exact ((Cubic.discr_ne_zero_iff_roots_nodup one_ne_zero hsp).mpr hnodup) hd0

/-- For an algebraic real number `u`, `algNumRatio u` equals `polyRatio` applied to the
characteristic polynomial of left multiplication by `u` in `ℚ(u)`. -/
theorem algNumRatio_eq_charpoly {u : ℝ} (hu : IsIntegral ℚ u) :
    polyRatio
        (Algebra.leftMulMatrix (IntermediateField.adjoin.powerBasis hu).basis
          (IntermediateField.adjoin.powerBasis hu).gen).charpoly =
      algNumRatio u := by
  rw [algNumRatio_def, charpoly_leftMulMatrix, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.minpoly_gen]

/-- The cubic ratio `algNumRatio` is invariant under rational affine transformations
`u ↦ A * u + B` with `A ≠ 0`. -/
theorem algNumRatio_affine {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) (A B : ℚ) (hA : A ≠ 0) :
    algNumRatio ((A : ℝ) * u + B) = algNumRatio u := by
  set P0 := minpoly ℚ u
  set a₂ : ℚ := P0.coeff 2
  set a₁ : ℚ := P0.coeff 1
  set a₀ : ℚ := P0.coeff 0
  have hP0_eq : P0 = (⟨1, a₂, a₁, a₀⟩ : Cubic ℚ).toPoly :=
    monic_cubic_eq_toPoly (minpoly.monic hu) hdeg
  have hu_cubic : u ^ 3 + (a₂ : ℝ) * u ^ 2 + (a₁ : ℝ) * u + (a₀ : ℝ) = 0 := by
    have h0 : P0.eval₂ (algebraMap ℚ ℝ) u = 0 := minpoly.aeval ℚ u
    rw [hP0_eq] at h0
    simpa [Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eq_ratCast]
      using h0
  set v : ℝ := (A : ℝ) * u + B
  set b₂ : ℚ := A * a₂ - 3 * B
  set b₁ : ℚ := A ^ 2 * a₁ - 2 * A * B * a₂ + 3 * B ^ 2
  set b₀ : ℚ := A ^ 3 * a₀ - A ^ 2 * B * a₁ + A * B ^ 2 * a₂ - B ^ 3
  set Q : ℚ[X] := (⟨1, b₂, b₁, b₀⟩ : Cubic ℚ).toPoly
  have hQ_mon : Q.Monic := Cubic.monic_of_a_eq_one'
  have hQ_deg : Q.natDegree = 3 := Cubic.natDegree_of_a_ne_zero' one_ne_zero
  have hv_aeval : aeval v Q = 0 := by
    change Q.eval₂ (algebraMap ℚ ℝ) v = 0
    dsimp [Q, b₂, b₁, b₀, v]
    simp only [Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eq_ratCast]
    push_cast
    linear_combination (A : ℝ) ^ 3 * hu_cubic
  have hv_int : IsIntegral ℚ v := ⟨Q, hQ_mon, hv_aeval⟩
  have hadj_v : IntermediateField.adjoin ℚ ({v} : Set ℝ) =
      IntermediateField.adjoin ℚ ({u} : Set ℝ) := by
    have hv_eq : v = u * algebraMap ℚ ℝ A + algebraMap ℚ ℝ B := by
      dsimp [v]; simp only [eq_ratCast]; ring
    rw [hv_eq, IntermediateField.adjoin_simple_add_algebraMap,
      IntermediateField.adjoin_simple_mul_algebraMap u A hA]
  have hv_deg : (minpoly ℚ v).natDegree = 3 := by
    rw [← IntermediateField.adjoin.finrank hv_int, hadj_v,
      IntermediateField.adjoin.finrank hu, hdeg]
  have hmin_v : minpoly ℚ v = Q := by
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ v hv_aeval
    have hm_mon : (minpoly ℚ v).Monic := minpoly.monic hv_int
    have hq_ne : q ≠ 0 := fun h0 ↦ hQ_mon.ne_zero (by rw [hq, h0, mul_zero])
    have hdeg_sum : Q.natDegree = (minpoly ℚ v).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hm_mon.ne_zero hq_ne]
    have hq_mon : q.Monic := by
      have hlc : Q.leadingCoeff = (minpoly ℚ v).leadingCoeff * q.leadingCoeff := by
        rw [hq, leadingCoeff_mul]
      rw [hQ_mon.leadingCoeff, hm_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hq, eq_one_of_monic_natDegree_zero hq_mon (by omega), mul_one]
  rw [algNumRatio_def, algNumRatio_def, polyRatio_def, polyRatio_def]
  have hpv : polyToCubic (minpoly ℚ v) = ⟨1, b₂, b₁, b₀⟩ := by
    rw [hmin_v, polyToCubic_def]
    dsimp [Q]
    ext <;> simp [Cubic.toPoly]
  have hpu : polyToCubic P0 = ⟨1, a₂, a₁, a₀⟩ := by
    rw [hP0_eq, polyToCubic_def]
    ext <;> simp [Cubic.toPoly]
  rw [hpv, hpu, cubicRatio_def, cubicRatio_def]
  have hnum : 4 * (3 * 1 * b₁ - b₂ ^ 2) ^ 3 =
      A ^ 6 * (4 * (3 * 1 * a₁ - a₂ ^ 2) ^ 3) := by
    dsimp [b₂, b₁]; ring
  have hden : (27 * 1 ^ 2 * b₀ - 9 * 1 * b₂ * b₁ + 2 * b₂ ^ 3) ^ 2 =
      A ^ 6 * (27 * 1 ^ 2 * a₀ - 9 * 1 * a₂ * a₁ + 2 * a₂ ^ 3) ^ 2 := by
    dsimp [b₂, b₁, b₀]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 6 hA)]

/-! ### Helper identities for depressed cubics and resultant -/

private noncomputable def quadParamE (a b D : ℝ) : ℝ :=
  a * D ^ 2 + 3 * b * D - a ^ 2 / 3

private noncomputable def quadParamF (a b D : ℝ) : ℝ :=
  b * D ^ 3 - (2 * a ^ 2 / 3) * D ^ 2 - a * b * D - (b ^ 2 + 2 * a ^ 3 / 27)

private lemma depressed_cubic_bezout (a b D : ℝ) :
    (243 * b ^ 2 * D ^ 2 - 108 * a ^ 2 * b * D - (36 * a ^ 4 + 324 * a * b ^ 2)) *
        quadParamE a b D +
      (-243 * a * b * D - (54 * a ^ 3 + 729 * b ^ 2)) * quadParamF a b D =
      (4 * a ^ 3 + 27 * b ^ 2) ^ 2 := by
  dsimp [quadParamE, quadParamF]
  ring

private lemma depressed_cubic_quad_poly {α a b : ℝ} (hα : α ^ 3 + a * α + b = 0) (D : ℝ) :
    (α ^ 2 + D * α + 2 * a / 3) ^ 3 +
      quadParamE a b D * (α ^ 2 + D * α + 2 * a / 3) +
      quadParamF a b D = 0 := by
  dsimp [quadParamE, quadParamF]
  have h1 : (α ^ 2 + D * α + 2 * a / 3) ^ 3 +
      (a * D ^ 2 + 3 * b * D - a ^ 2 / 3) * (α ^ 2 + D * α + 2 * a / 3) +
      (b * D ^ 3 - (2 * a ^ 2 / 3) * D ^ 2 - a * b * D - (b ^ 2 + 2 * a ^ 3 / 27)) =
      (α ^ 3 + a * α + b) *
        (α ^ 3 + 3 * D * α ^ 2 + (3 * D ^ 2 + a) * α + (D ^ 3 + a * D - b)) := by ring
  rw [h1, hα, zero_mul]

private lemma quadParamF_factor {α a b : ℝ} (hα : α ^ 3 + a * α + b = 0) (hα_ne : α ≠ 0)
    (D : ℝ) :
    let Dstar := -(α ^ 2 + 2 * a / 3) / α
    quadParamF a b D = -((D - Dstar) * α) * (((D - Dstar) * α) ^ 2 + quadParamE a b D) := by
  intro Dstar
  have hcube := depressed_cubic_quad_poly hα D
  have hw_eq : α ^ 2 + D * α + 2 * a / 3 = (D - Dstar) * α := by
    dsimp [Dstar]
    field_simp
    ring
  rw [hw_eq] at hcube
  linear_combination hcube

private lemma quadParamF_Dstar_eq_zero {α a b : ℝ} (hα : α ^ 3 + a * α + b = 0) (hα_ne : α ≠ 0) :
    quadParamF a b (-(α ^ 2 + 2 * a / 3) / α) = 0 := by
  rw [quadParamF_factor hα hα_ne]
  simp

private lemma quadParamE_Dstar_ne_zero {α a b : ℝ} (hα : α ^ 3 + a * α + b = 0) (hα_ne : α ≠ 0)
    (h4 : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    quadParamE a b (-(α ^ 2 + 2 * a / 3) / α) ≠ 0 := by
  intro he0
  have hbez := depressed_cubic_bezout a b (-(α ^ 2 + 2 * a / 3) / α)
  rw [he0, quadParamF_Dstar_eq_zero hα hα_ne, mul_zero, mul_zero, add_zero] at hbez
  exact pow_ne_zero 2 h4 hbez.symm

private lemma depressed_cubic_no_three_roots_of_pos {α a b : ℝ} (hα : α ^ 3 + a * α + b = 0)
    (h4 : 0 < 4 * a ^ 3 + 27 * b ^ 2) {α' : ℝ} (hα' : α' ^ 3 + a * α' + b = 0) :
    α' = α := by
  by_contra hne
  have hfac : α' ^ 3 + a * α' + b = (α' - α) * (α' ^ 2 + α * α' + (α ^ 2 + a)) := by
    linear_combination hα
  rw [hfac] at hα'
  have hquad0 : α' ^ 2 + α * α' + (α ^ 2 + a) = 0 :=
    (mul_eq_zero.mp hα').resolve_left (sub_ne_zero.mpr hne)
  have hquad_neg : 3 * α ^ 2 + 4 * a > 0 := by
    have hid : 27 * (-(α ^ 3 + a * α)) ^ 2 + 4 * a ^ 3 =
        (3 * α ^ 2 + 4 * a) * (3 * α ^ 2 + a) ^ 2 := by ring
    have hb_eq : b = -(α ^ 3 + a * α) := by linear_combination hα
    have hpos4 := h4
    rw [hb_eq, add_comm (4 * a ^ 3), hid] at hpos4
    nlinarith [sq_nonneg (3 * α ^ 2 + a)]
  nlinarith [sq_nonneg (α' + α / 2)]

private lemma depressed_cubic_has_distinct_root_of_neg {α a b : ℝ} (hα : α ^ 3 + a * α + b = 0)
    (h4 : 4 * a ^ 3 + 27 * b ^ 2 < 0) :
    ∃ β : ℝ, β ^ 3 + a * β + b = 0 ∧ β ≠ α := by
  have hid : 27 * (-(α ^ 3 + a * α)) ^ 2 + 4 * a ^ 3 =
      (3 * α ^ 2 + 4 * a) * (3 * α ^ 2 + a) ^ 2 := by ring
  have hb_eq : b = -(α ^ 3 + a * α) := by linear_combination hα
  have hneg4 : (3 * α ^ 2 + 4 * a) * (3 * α ^ 2 + a) ^ 2 < 0 := by
    have h4' := h4
    rw [hb_eq, add_comm (4 * a ^ 3), hid] at h4'
    exact h4'
  have hsq_ne : 3 * α ^ 2 + a ≠ 0 := by
    intro h0
    rw [h0] at hneg4
    linarith
  have hneg_fac : 3 * α ^ 2 + 4 * a < 0 := by
    have hsq_pos : 0 < (3 * α ^ 2 + a) ^ 2 := sq_pos_of_ne_zero hsq_ne
    nlinarith
  let Δq : ℝ := -3 * α ^ 2 - 4 * a
  have hΔq_pos : 0 < Δq := by dsimp [Δq]; linarith
  let β : ℝ := (-α + Real.sqrt Δq) / 2
  have hβ_quad : β ^ 2 + α * β + (α ^ 2 + a) = 0 := by
    dsimp [β]
    have hsq : Real.sqrt Δq ^ 2 = Δq := Real.sq_sqrt hΔq_pos.le
    dsimp [Δq] at hsq
    linear_combination hsq / 4
  have hβ_cubic : β ^ 3 + a * β + b = 0 := by
    have hfac : β ^ 3 + a * β + b = (β - α) * (β ^ 2 + α * β + (α ^ 2 + a)) := by
      linear_combination hα
    rw [hfac, hβ_quad, mul_zero]
  refine ⟨β, hβ_cubic, fun hβα ↦ ?_⟩
  rw [hβα] at hβ_quad
  have hquad' : 3 * α ^ 2 + a = 0 := by linear_combination hβ_quad
  exact hsq_ne hquad'

private lemma choose_close_rat_param {α a b M : ℝ} (hα : α ^ 3 + a * α + b = 0)
    (hα_ne : α ≠ 0) (h4 : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hM : 0 < M) :
    ∃ D : ℚ,
      let Dstar := -(α ^ 2 + 2 * a / 3) / α
      let w := ((D : ℝ) - Dstar) * α
      quadParamE a b D ≠ 0 ∧
      quadParamF a b D ≠ 0 ∧
      quadParamE a b D + w ^ 2 ≠ 0 ∧
      w ^ 2 < |quadParamE a b D| / 2 ∧
      M < |quadParamE a b D| ^ 3 / |quadParamF a b D| ^ 2 := by
  let Dstar : ℝ := -(α ^ 2 + 2 * a / 3) / α
  have hf0 : quadParamF a b Dstar = 0 := quadParamF_Dstar_eq_zero hα hα_ne
  have he0 : quadParamE a b Dstar ≠ 0 := quadParamE_Dstar_ne_zero hα hα_ne h4
  let εe : ℝ := |quadParamE a b Dstar| / 2
  have hεe_pos : 0 < εe := half_pos (abs_pos.mpr he0)
  have he_cont : Continuous (quadParamE a b) := by
    change Continuous fun D ↦ a * D ^ 2 + 3 * b * D - a ^ 2 / 3
    fun_prop
  have hf_cont : Continuous (quadParamF a b) := by
    change Continuous fun D ↦
      b * D ^ 3 - (2 * a ^ 2 / 3) * D ^ 2 - a * b * D - (b ^ 2 + 2 * a ^ 3 / 27)
    fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp he_cont.continuousAt εe hεe_pos
  let δ_bound : ℝ := min 1 (εe ^ 3 / (2 * M))
  have hδb_pos : 0 < δ_bound := by positivity
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt δ_bound hδb_pos
  let η : ℝ := min 1 (εe / (4 * (|α| + 1) ^ 2))
  have hη_pos : 0 < η := by positivity
  let δ : ℝ := min (min δ₁ δ₂) (min 1 (η / (|α| + 1)))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨D, hD_gt, hD_lt⟩ := exists_rat_btwn (sub_lt_self Dstar hδ_pos)
  have hD_dist : dist (D : ℝ) Dstar < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have he_big : εe < |quadParamE a b D| := by
    have hd1 : dist (quadParamE a b D) (quadParamE a b Dstar) < εe :=
      hδ₁ (lt_of_lt_of_le hD_dist (le_trans (min_le_left _ _) (min_le_left _ _)))
    rw [Real.dist_eq] at hd1
    have htri := abs_sub_abs_le_abs_sub (quadParamE a b Dstar) (quadParamE a b D)
    rw [abs_sub_comm] at htri
    have hε_eq : 2 * εe = |quadParamE a b Dstar| := by dsimp [εe]; ring
    linarith
  have he_ne : quadParamE a b D ≠ 0 := abs_pos.mp (lt_trans hεe_pos he_big)
  let w : ℝ := ((D : ℝ) - Dstar) * α
  have hw_ne : w ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hD_lt.ne) hα_ne
  have hw_sq_small : w ^ 2 < εe / 4 := by
    have hd_sub : |(D : ℝ) - Dstar| < η / (|α| + 1) :=
      lt_of_lt_of_le hD_dist (le_trans (min_le_right _ _) (min_le_right _ _))
    have hw_abs : |w| < η := by
      dsimp [w]
      rw [abs_mul]
      calc |(D : ℝ) - Dstar| * |α|
          ≤ |(D : ℝ) - Dstar| * (|α| + 1) := by gcongr; linarith
        _ < (η / (|α| + 1)) * (|α| + 1) := mul_lt_mul_of_pos_right hd_sub (by positivity)
        _ = η := div_mul_cancel₀ _ (by positivity)
    have hw_sq_le : w ^ 2 ≤ |w| := by
      have h1 : |w| ≤ 1 := le_trans hw_abs.le (min_le_left _ _)
      have h2 : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      nlinarith [abs_nonneg w]
    have hη_le : η ≤ εe / (4 * (|α| + 1) ^ 2) := min_le_right _ _
    have h4 : εe / (4 * (|α| + 1) ^ 2) ≤ εe / 4 := by
      have hden_ge : (4 : ℝ) ≤ 4 * (|α| + 1) ^ 2 := by nlinarith [abs_nonneg α]
      exact div_le_div_of_nonneg_left hεe_pos.le (by norm_num) hden_ge
    linarith
  have hew_ne : quadParamE a b D + w ^ 2 ≠ 0 := by
    intro h0
    have habs : |quadParamE a b D| = w ^ 2 := by
      have : quadParamE a b D = -w ^ 2 := eq_neg_of_add_eq_zero_left h0
      rw [this, abs_neg, abs_of_nonneg (sq_nonneg w)]
    linarith
  have hf_ne : quadParamF a b D ≠ 0 := by
    rw [quadParamF_factor hα hα_ne]
    exact mul_ne_zero (neg_ne_zero.mpr hw_ne) (by rw [add_comm]; exact hew_ne)
  have hf_small : |quadParamF a b D| < δ_bound := by
    have hd2 : dist (quadParamF a b D) (quadParamF a b Dstar) < δ_bound :=
      hδ₂ (lt_of_lt_of_le hD_dist (le_trans (min_le_left _ _) (min_le_right _ _)))
    rwa [hf0, Real.dist_eq, sub_zero] at hd2
  refine ⟨D, he_ne, hf_ne, hew_ne, by linarith, ?_⟩
  have hf_pos : 0 < |quadParamF a b D| := abs_pos.mpr hf_ne
  have hnum : εe ^ 3 < |quadParamE a b D| ^ 3 := pow_lt_pow_left₀ he_big hεe_pos.le (by decide)
  have hden_le1 : |quadParamF a b D| ≤ 1 := le_trans hf_small.le (min_le_left _ _)
  have hden_sq_le : |quadParamF a b D| ^ 2 ≤ εe ^ 3 / (2 * M) := by
    have hsq : |quadParamF a b D| ^ 2 ≤ |quadParamF a b D| := by
      nlinarith [abs_nonneg (quadParamF a b D)]
    exact le_trans hsq (le_trans hf_small.le (min_le_right _ _))
  have hden_sq_pos : 0 < |quadParamF a b D| ^ 2 := sq_pos_of_pos hf_pos
  calc M < 2 * M := by linarith
    _ = εe ^ 3 / (εe ^ 3 / (2 * M)) := by field_simp
    _ ≤ εe ^ 3 / |quadParamF a b D| ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hden_sq_pos hden_sq_le
    _ < |quadParamE a b D| ^ 3 / |quadParamF a b D| ^ 2 :=
      div_lt_div_of_pos_right hnum hden_sq_pos

private lemma trinomial_three_real_roots {c : ℝ} (hc : 27 / 4 < c) :
    ∃ y₁ y₂ y₃ : ℝ,
      y₁ ≤ -3 ∧ 1 ≤ y₂ ∧ y₂ < 3 / 2 ∧ 3 / 2 < y₃ ∧
      y₁ ^ 3 - c * y₁ + c = 0 ∧
      y₂ ^ 3 - c * y₂ + c = 0 ∧
      y₃ ^ 3 - c * y₃ + c = 0 := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 3 - c * x + c) := by fun_prop
  have hf_left : (-(c + 4)) ^ 3 - c * (-(c + 4)) + c < 0 := by nlinarith [sq_nonneg c]
  have hf_neg3 : 0 < (-3 : ℝ) ^ 3 - c * (-3) + c := by linarith
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := intermediate_value_Icc (by linarith : -(c + 4) ≤ -3)
    hcont.continuousOn ⟨hf_left.le, hf_neg3.le⟩
  have hf_one : 0 < (1 : ℝ) ^ 3 - c * 1 + c := by norm_num
  have hf_mid : (3 / 2 : ℝ) ^ 3 - c * (3 / 2) + c < 0 := by linarith
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 3 / 2)
    hcont.continuousOn ⟨hf_mid.le, hf_one.le⟩
  have hf_right : (c + 4) ^ 3 - c * (c + 4) + c > 0 := by nlinarith [sq_nonneg c]
  obtain ⟨y₃, hy₃_mem, hy₃_eq⟩ := intermediate_value_Icc (by linarith : (3 / 2 : ℝ) ≤ c + 4)
    hcont.continuousOn ⟨hf_mid.le, hf_right.le⟩
  have hy₂_lt : y₂ < 3 / 2 := lt_of_le_of_ne hy₂_mem.2 fun h ↦ by
    rw [h] at hy₂_eq; linarith
  have hy₃_gt : 3 / 2 < y₃ := lt_of_le_of_ne hy₃_mem.1 fun h ↦ by
    rw [← h] at hy₃_eq; linarith
  exact ⟨y₁, y₂, y₃, hy₁_mem.2, hy₂_mem.1, hy₂_lt, hy₃_gt, hy₁_eq, hy₂_eq, hy₃_eq⟩

private lemma trinomial_c_not_neg_of_four_a3_add_27_b2_neg
    {α a b D c v : ℝ} (hα : α ^ 3 + a * α + b = 0)
    (h4_neg : 4 * a ^ 3 + 27 * b ^ 2 < 0)
    (he_ne : quadParamE a b D ≠ 0) (hf_ne : quadParamF a b D ≠ 0)
    (hc_neg : c < 0) (hc_eq : c = -quadParamE a b D ^ 3 / quadParamF a b D ^ 2)
    (hv_eq : v = (-quadParamE a b D / quadParamF a b D) * (α ^ 2 + D * α + 2 * a / 3))
    (hv_cubic : v ^ 3 - c * v + c = 0) : False := by
  obtain ⟨β, hβ_cubic, hβ_ne_α⟩ := depressed_cubic_has_distinct_root_of_neg hα h4_neg
  let wβ : ℝ := β ^ 2 + D * β + 2 * a / 3
  let vβ : ℝ := (-quadParamE a b D / quadParamF a b D) * wβ
  have hvβ_cubic : vβ ^ 3 - c * vβ + c = 0 := by
    have hwβ_cube := depressed_cubic_quad_poly hβ_cubic D
    dsimp [vβ]
    rw [hc_eq]
    field_simp
    linear_combination -quadParamE a b D ^ 3 * hwβ_cube
  have hvβ_eq : vβ = v := by
    have hdiff : vβ ^ 3 - c * vβ + c - (v ^ 3 - c * v + c) =
        (vβ - v) * ((vβ + v / 2) ^ 2 + 3 * v ^ 2 / 4 - c) := by ring
    rw [hvβ_cubic, hv_cubic, sub_zero] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with hsub | hquad
    · exact sub_eq_zero.mp hsub
    · exfalso; nlinarith [sq_nonneg (vβ + v / 2), sq_nonneg v]
  let w : ℝ := α ^ 2 + D * α + 2 * a / 3
  have hwβ_eq : wβ = w := by
    have hv' : v = (-quadParamE a b D / quadParamF a b D) * w := hv_eq
    rw [hv'] at hvβ_eq
    exact mul_left_cancel₀ (div_ne_zero (neg_ne_zero.mpr he_ne) hf_ne) hvβ_eq
  have hsum_zero : β + α + D = 0 := by
    have hdiff_w : wβ - w = (β - α) * (β + α + D) := by dsimp [wβ, w]; ring
    rw [hwβ_eq, sub_self] at hdiff_w
    exact (mul_eq_zero.mp hdiff_w.symm).resolve_left (sub_ne_zero.mpr hβ_ne_α)
  have hβ_quad : β ^ 2 + α * β + (α ^ 2 + a) = 0 := by
    have hfac : β ^ 3 + a * β + b = (β - α) * (β ^ 2 + α * β + (α ^ 2 + a)) := by
      linear_combination hα
    rw [hfac] at hβ_cubic
    exact (mul_eq_zero.mp hβ_cubic).resolve_left (sub_ne_zero.mpr hβ_ne_α)
  have hD_rel : α ^ 2 + D * α + D ^ 2 + a = 0 := by
    have hβ_sub : β = -α - D := by linarith
    rw [hβ_sub] at hβ_quad
    linear_combination hβ_quad
  have hw_cube : w ^ 3 + quadParamE a b D * w + quadParamF a b D = 0 :=
    depressed_cubic_quad_poly hα D
  have h3w2_e : 3 * w ^ 2 + quadParamE a b D = 0 := by
    dsimp [w, quadParamE]
    have hb_eq : b = -(α ^ 3 + a * α) := by linear_combination hα
    rw [hb_eq]
    linear_combination (3 * α ^ 2 + a) * hD_rel
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, sq, mul_zero, mul_zero, zero_add] at h3w2_e
    exact he_ne h3w2_e
  have he_eq : quadParamE a b D = -3 * w ^ 2 := by linarith
  have hf_eq : quadParamF a b D = 2 * w ^ 3 := by
    rw [he_eq] at hw_cube
    linarith
  have hc_pos : c = 27 / 4 := by
    rw [hc_eq, he_eq, hf_eq]
    field_simp
    ring
  linarith

private lemma trinomial_c_not_gt_quarter_of_four_a3_add_27_b2_pos
    {u : ℝ} (hu : IsIntegral ℚ u) (hdeg : (minpoly ℚ u).natDegree = 3)
    {a b : ℚ}
    (hα_cubic : (u + ((minpoly ℚ u).coeff 2 / 3 : ℚ)) ^ 3 +
      (a : ℝ) * (u + ((minpoly ℚ u).coeff 2 / 3 : ℚ)) + (b : ℝ) = 0)
    (h4_pos : 0 < 4 * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2)
    {vK : IntermediateField.adjoin ℚ ({u} : Set ℝ)} {c : ℚ}
    (hv_int : IsIntegral ℚ (vK : ℝ))
    (hminpoly_v : minpoly ℚ (vK : ℝ) = X ^ 3 - C c * X + C c)
    (hc_pos : 27 / 4 < c) : False := by
  let K := IntermediateField.adjoin ℚ ({u} : Set ℝ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hu
  let K_v := IntermediateField.adjoin ℚ ({(vK : ℝ)} : Set ℝ)
  have hKv_eq_K : K_v = K := by
    apply IntermediateField.eq_of_le_of_finrank_eq
    · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr vK.2)
    · rw [IntermediateField.adjoin.finrank hv_int, hminpoly_v,
        IntermediateField.adjoin.finrank hu, hdeg]
      compute_degree!
  have hc_real : (27 / 4 : ℝ) < (c : ℝ) := by
    have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_pos
    norm_num at hlt
    exact hlt
  obtain ⟨y₁, _, y₃, hy₁_le, _, _, hy₃_gt, hy₁_eq, _, hy₃_eq⟩ :=
    trinomial_three_real_roots hc_real
  have hy_ne : ∃ y : ℝ, y ^ 3 - (c : ℝ) * y + (c : ℝ) = 0 ∧ y ≠ (vK : ℝ) := by
    by_cases h1 : y₁ = (vK : ℝ)
    · refine ⟨y₃, hy₃_eq, fun h3 ↦ ?_⟩
      linarith
    · exact ⟨y₁, hy₁_eq, h1⟩
  obtain ⟨y, hy_cubic, hy_ne_v⟩ := hy_ne
  let pbv := IntermediateField.adjoin.powerBasis hv_int
  have hpb_aeval : aeval y (minpoly ℚ pbv.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hminpoly_v]
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast]
    exact hy_cubic
  let liftHom : K_v →ₐ[ℚ] ℝ := pbv.lift y hpb_aeval
  let incl : K →ₐ[ℚ] K_v := IntermediateField.inclusion (le_of_eq hKv_eq_K.symm)
  let σ : K →ₐ[ℚ] ℝ := liftHom.comp incl
  have hσ_v : σ vK = y := by
    change liftHom (incl vK) = y
    have hgen : incl vK = pbv.gen := Subtype.ext rfl
    rw [hgen]
    exact pbv.lift_gen y hpb_aeval
  let a₂ : ℚ := (minpoly ℚ u).coeff 2
  let uK : K := IntermediateField.AdjoinSimple.gen ℚ u
  let αK : K := uK + algebraMap ℚ K (a₂ / 3)
  set α : ℝ := u + (a₂ / 3 : ℚ)
  have hα'_cubic : (σ αK) ^ 3 + (a : ℝ) * (σ αK) + (b : ℝ) = 0 := by
    have hK0 : αK ^ 3 + algebraMap ℚ K a * αK + algebraMap ℚ K b = 0 := by
      ext
      change α ^ 3 + (a : ℝ) * α + (b : ℝ) = 0
      exact hα_cubic
    have h0 := congrArg σ hK0
    simpa [map_add, map_pow, map_mul, map_zero, AlgHom.commutes] using h0
  have hα'_eq_α := depressed_cubic_no_three_roots_of_pos hα_cubic h4_pos hα'_cubic
  have hσ_u : σ uK = u := by
    have hαK_eq : uK = αK - algebraMap ℚ K (a₂ / 3) := by dsimp [αK]; ring
    rw [hαK_eq, map_sub, AlgHom.commutes]
    change σ αK - ((a₂ / 3 : ℚ) : ℝ) = u
    rw [hα'_eq_α]
    dsimp [α]; ring
  have hσ_eq : σ = IntermediateField.val K := by
    apply (IntermediateField.adjoin.powerBasis hu).algHom_ext
    rw [IntermediateField.adjoin.powerBasis_gen]
    exact hσ_u
  have hσ_v' : σ vK = (vK : ℝ) := congrArg (fun f : K →ₐ[ℚ] ℝ ↦ f vK) hσ_eq
  exact hy_ne_v (hσ_v.symm.trans hσ_v')

private lemma trinomial_root_between_one_and_three_halves {c v : ℝ} (hc : 16 < c)
    (hv_lo : 2 / 3 < v) (hv_hi : v < 2) (hv_cub : v ^ 3 - c * v + c = 0) :
    1 < v ∧ v < 3 / 2 := by
  have h1 : c * (v - 1) = v ^ 3 := by linear_combination -hv_cub
  have hv_pos : 0 < v := by linarith
  have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
  have hc_pos : 0 < c := by linarith
  have hsub_pos : 0 < v - 1 := by nlinarith
  have hv_gt : 1 < v := by linarith
  have hv_lt : v < 3 / 2 := by
    by_contra! hge
    have hv3_lt8 : v ^ 3 < 8 := by
      calc v ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ hv_hi hv_pos.le (by decide)
        _ = 8 := by norm_num
    have hcv_gt : 8 < c * (v - 1) := by nlinarith
    linarith
  exact ⟨hv_gt, hv_lt⟩

/-- Given any real algebraic number $u$ of degree $3$ over $\mathbb{Q}$ and any bound $B > 0$,
there exist $v \in \mathbb{Q}(u) \setminus \mathbb{Q}$ and $c \in \mathbb{Q}$ such that:
1. $\mathrm{minpoly}_{\mathbb{Q}}(v) = X^3 - cX + c$,
2. $|c| > B$,
3. if $\disc(\mathrm{minpoly}_{\mathbb{Q}}(u)) > 0$, then $c > 27/4$ and $1 < v < 3/2$;
4. if $\disc(\mathrm{minpoly}_{\mathbb{Q}}(u)) < 0$, then $c < -27/4$. -/
theorem exists_middle_trinomial_generator {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) (B : ℚ) :
    ∃ (v : IntermediateField.adjoin ℚ ({u} : Set ℝ)) (c : ℚ),
      (v : ℝ) ∉ Set.range (algebraMap ℚ ℝ) ∧
      minpoly ℚ (v : ℝ) = X ^ 3 - C c * X + C c ∧
      B < |c| ∧
      (0 < (polyToCubic (minpoly ℚ u)).discr → 27 / 4 < c ∧ 1 < (v : ℝ) ∧ (v : ℝ) < 3 / 2) ∧
      ((polyToCubic (minpoly ℚ u)).discr < 0 → c < -27 / 4) := by
  set P0 := minpoly ℚ u
  have hP0_mon : P0.Monic := minpoly.monic hu
  set a₂ : ℚ := P0.coeff 2
  set a₁ : ℚ := P0.coeff 1
  set a₀ : ℚ := P0.coeff 0
  let K := IntermediateField.adjoin ℚ ({u} : Set ℝ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hu
  let uK : K := IntermediateField.AdjoinSimple.gen ℚ u
  let αK : K := uK + algebraMap ℚ K (a₂ / 3)
  set α : ℝ := u + (a₂ / 3 : ℚ)
  set a : ℚ := a₁ - a₂ ^ 2 / 3
  set b : ℚ := a₀ - a₁ * a₂ / 3 + 2 * a₂ ^ 3 / 27
  have hP0_eq : P0 = (⟨1, a₂, a₁, a₀⟩ : Cubic ℚ).toPoly := monic_cubic_eq_toPoly hP0_mon hdeg
  have hu_cubic : u ^ 3 + (a₂ : ℝ) * u ^ 2 + (a₁ : ℝ) * u + (a₀ : ℝ) = 0 := by
    have h0 : P0.eval₂ (algebraMap ℚ ℝ) u = 0 := minpoly.aeval ℚ u
    rw [hP0_eq] at h0
    simpa [Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eq_ratCast]
      using h0
  have hα_cubic : α ^ 3 + (a : ℝ) * α + (b : ℝ) = 0 := by
    dsimp [α, a, b]
    push_cast
    linear_combination hu_cubic
  have hdisc_rel : (polyToCubic P0).discr = -(4 * a ^ 3 + 27 * b ^ 2) := by
    have hp : polyToCubic P0 = ⟨1, a₂, a₁, a₀⟩ := by
      rw [polyToCubic_def, hP0_eq]
      ext <;> simp [Cubic.toPoly]
    rw [hp, Cubic.discr]
    dsimp [a, b]
    ring
  have hdisc_ne : (polyToCubic P0).discr ≠ 0 := minpoly_discr_ne_zero hu hdeg
  have h4a3_27b2_ne : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 :=
    fun h0 ↦ hdisc_ne (by rw [hdisc_rel, h0, neg_zero])
  have h4_real : 4 * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2 ≠ 0 := by exact_mod_cast h4a3_27b2_ne
  have hα_ne : α ≠ 0 := by
    intro hα0
    rw [hα0] at hα_cubic
    have hu_rat : u = ((-a₂ / 3 : ℚ) : ℝ) := by
      dsimp [α] at hα0
      push_cast at hα0 ⊢
      linarith
    have hdvd := minpoly.dvd ℚ u (by simp [hu_rat] : aeval u (X - C (-a₂ / 3)) = 0)
    have hle : P0.natDegree ≤ (X - C (-a₂ / 3)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (X_sub_C_ne_zero _)
    rw [hdeg, natDegree_X_sub_C] at hle
    omega
  set M : ℝ := max ((|B| : ℝ) + 1) 17
  obtain ⟨D, he_ne, hf_ne, hew_ne, hw_half, hc_big⟩ :=
    choose_close_rat_param hα_cubic hα_ne h4_real (by positivity : 0 < M)
  set Dstar : ℝ := -(α ^ 2 + 2 * (a : ℝ) / 3) / α
  set w : ℝ := ((D : ℝ) - Dstar) * α
  set eQ : ℚ := a * D ^ 2 + 3 * b * D - a ^ 2 / 3
  set fQ : ℚ := b * D ^ 3 - (2 * a ^ 2 / 3) * D ^ 2 - a * b * D - (b ^ 2 + 2 * a ^ 3 / 27)
  have heQ_real : (eQ : ℝ) = quadParamE a b D := by dsimp [eQ, quadParamE]; push_cast; ring
  have hfQ_real : (fQ : ℝ) = quadParamF a b D := by dsimp [fQ, quadParamF]; push_cast; ring
  have heQ_ne : eQ ≠ 0 := fun h0 ↦ he_ne (by rw [← heQ_real, h0, Rat.cast_zero])
  have hfQ_ne : fQ ≠ 0 := fun h0 ↦ hf_ne (by rw [← hfQ_real, h0, Rat.cast_zero])
  set c : ℚ := -eQ ^ 3 / fQ ^ 2
  let wK : K := αK ^ 2 + algebraMap ℚ K D * αK + algebraMap ℚ K (2 * a / 3)
  let vK : K := algebraMap ℚ K (-eQ / fQ) * wK
  have hw_Dstar : α ^ 2 + Dstar * α + 2 * (a : ℝ) / 3 = 0 := by
    dsimp [Dstar]; field_simp; ring
  have hw_eq_poly : α ^ 2 + (D : ℝ) * α + 2 * (a : ℝ) / 3 = w := by
    dsimp [w]
    linear_combination hw_Dstar
  have hwK_val : (wK : ℝ) = w := by
    have h1 : (wK : ℝ) = α ^ 2 + (D : ℝ) * α + 2 * (a : ℝ) / 3 := by
      change (u + ((a₂ / 3 : ℚ) : ℝ)) ^ 2 + (D : ℝ) * (u + ((a₂ / 3 : ℚ) : ℝ)) +
        ((2 * a / 3 : ℚ) : ℝ) = α ^ 2 + (D : ℝ) * α + 2 * (a : ℝ) / 3
      dsimp [α]
      push_cast
      rfl
    rw [h1, hw_eq_poly]
  have hf_fac : quadParamF a b D = -w * (quadParamE a b D + w ^ 2) := by
    have h := quadParamF_factor hα_cubic hα_ne D
    change quadParamF a b D = -w * (w ^ 2 + quadParamE a b D) at h
    rwa [add_comm (w ^ 2)] at h
  have hvK_val : (vK : ℝ) = quadParamE a b D / (quadParamE a b D + w ^ 2) := by
    change ((-eQ / fQ : ℚ) : ℝ) * (wK : ℝ) = _
    rw [hwK_val]
    push_cast
    rw [heQ_real, hfQ_real, hf_fac]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hf_ne
      rw [hf_fac, hw0, neg_zero, zero_mul]
    field_simp
  have hv_def : (vK : ℝ) = (-quadParamE a b D / quadParamF a b D) * w := by
    change ((-eQ / fQ : ℚ) : ℝ) * (wK : ℝ) = _
    rw [hwK_val]; push_cast; rw [heQ_real, hfQ_real]
  have hc_def : (c : ℝ) = -quadParamE a b D ^ 3 / quadParamF a b D ^ 2 := by
    dsimp [c]; push_cast; rw [heQ_real, hfQ_real]
  have hv_cubic : (vK : ℝ) ^ 3 - (c : ℝ) * (vK : ℝ) + (c : ℝ) = 0 := by
    have hw_cube : w ^ 3 + quadParamE a b D * w + quadParamF a b D = 0 := by
      have h1 := depressed_cubic_quad_poly hα_cubic D
      rwa [hw_eq_poly] at h1
    rw [hv_def, hc_def]
    field_simp
    linear_combination -quadParamE a b D ^ 3 * hw_cube
  have hv_not_rat : (vK : ℝ) ∉ Set.range (algebraMap ℚ ℝ) := by
    rintro ⟨q, hq⟩
    have hq' : (q : ℝ) = (vK : ℝ) := hq
    set Qpoly : ℚ[X] :=
      C (-eQ / fQ) * ((X + C (a₂ / 3)) ^ 2 + C D * (X + C (a₂ / 3)) + C (2 * a / 3)) - C q
    have hu_quad : eval₂ (algebraMap ℚ ℝ) u Qpoly = 0 := by
      dsimp [Qpoly]
      simp only [eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, eq_ratCast]
      have hv_expr : (vK : ℝ) = ((-eQ / fQ : ℚ) : ℝ) *
          ((u + (a₂ / 3 : ℚ)) ^ 2 + (D : ℝ) * (u + (a₂ / 3 : ℚ)) + ((2 * a / 3 : ℚ) : ℝ)) := rfl
      rw [← hv_expr, hq', sub_self]
    have hQ_ne : Qpoly ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) h0
      have hc2_val : Qpoly.coeff 2 = -eQ / fQ := by
        have hQexp : Qpoly =
            C (-eQ / fQ) * X ^ 2 +
              C ((-eQ / fQ) * (2 * (a₂ / 3) + D)) * X +
              C ((-eQ / fQ) * ((a₂ / 3) ^ 2 + D * (a₂ / 3) + 2 * a / 3) - q) := by
          dsimp [Qpoly]
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
          ring
        rw [hQexp]
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
      rw [hc2_val] at hc2
      exact div_ne_zero (neg_ne_zero.mpr heQ_ne) hfQ_ne hc2
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ u hu_quad) hQ_ne
    have hQ_deg : Qpoly.natDegree ≤ 2 := by dsimp [Qpoly]; compute_degree!
    change P0.natDegree ≤ Qpoly.natDegree at hle
    rw [hdeg] at hle
    omega
  have hPv_eval : aeval (vK : ℝ) (X ^ 3 - C c * X + C c) = 0 := by
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast]
    exact hv_cubic
  have hv_int : IsIntegral ℚ (vK : ℝ) := ⟨X ^ 3 - C c * X + C c, by
    rw [sub_eq_add_neg, add_assoc]
    exact monic_X_pow_add (by compute_degree!), hPv_eval⟩
  have hminpoly_v : minpoly ℚ (vK : ℝ) = X ^ 3 - C c * X + C c := by
    let P_v : ℚ[X] := X ^ 3 - C c * X + C c
    have hP_v_mon : P_v.Monic := by
      dsimp [P_v]; rw [sub_eq_add_neg, add_assoc]; exact monic_X_pow_add (by compute_degree!)
    have hP_v_deg : P_v.natDegree = 3 := by dsimp [P_v]; compute_degree!
    have hdvd : minpoly ℚ (vK : ℝ) ∣ P_v := minpoly.dvd ℚ (vK : ℝ) hPv_eval
    have hm_mon : (minpoly ℚ (vK : ℝ)).Monic := minpoly.monic hv_int
    have hm_deg_ge : 2 ≤ (minpoly ℚ (vK : ℝ)).natDegree := by
      by_contra! hlt
      have hm_pos : 0 < (minpoly ℚ (vK : ℝ)).natDegree := minpoly.natDegree_pos hv_int
      have hm_eq1 : (minpoly ℚ (vK : ℝ)).natDegree = 1 := by omega
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hm_eq1)
      have hlc1 : (minpoly ℚ (vK : ℝ)).coeff 1 = 1 := hm_eq1 ▸ hm_mon.leadingCoeff
      rw [hlc1, C_1, one_mul] at hlin
      have heval_m : eval₂ (algebraMap ℚ ℝ) (vK : ℝ) (minpoly ℚ (vK : ℝ)) = 0 :=
        minpoly.aeval ℚ (vK : ℝ)
      rw [hlin, eval₂_add, eval₂_X, eval₂_C, eq_ratCast] at heval_m
      apply hv_not_rat
      refine ⟨-(minpoly ℚ (vK : ℝ)).coeff 0, ?_⟩
      simp only [eq_ratCast, Rat.cast_neg]
      exact (eq_neg_iff_add_eq_zero.mpr heval_m).symm
    have hfinK : Module.finrank ℚ K = 3 := by
      rw [IntermediateField.adjoin.finrank hu, hdeg]
    have hdeg_vK : (minpoly ℚ (vK : ℝ)).natDegree = 3 := by
      let Fv := IntermediateField.adjoin ℚ ({vK} : Set K)
      have hle := IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ vK)
      have hmul : Module.finrank ℚ Fv * Module.finrank Fv K = Module.finrank ℚ K :=
        Module.finrank_mul_finrank ℚ Fv K
      rw [hfinK] at hmul
      rw [← minpoly.algHom_eq (IntermediateField.val K) Subtype.val_injective vK] at hle
      change Module.finrank ℚ Fv = (minpoly ℚ (vK : ℝ)).natDegree at hle
      have hdv : (minpoly ℚ (vK : ℝ)).natDegree ∣ 3 := ⟨Module.finrank Fv K, by rw [← hle, hmul]⟩
      have hle3 : (minpoly ℚ (vK : ℝ)).natDegree ≤ 3 := Nat.le_of_dvd (by decide) hdv
      have hne2 : (minpoly ℚ (vK : ℝ)).natDegree ≠ 2 := by
        intro h2
        rw [h2] at hdv
        exact absurd hdv (by decide)
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hdeg_sum : P_v.natDegree = (minpoly ℚ (vK : ℝ)).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hm_mon.ne_zero
        (fun h0 ↦ hP_v_mon.ne_zero (by rw [hq, h0, mul_zero]))]
    have hq_mon : q.Monic := by
      have hlc : P_v.leadingCoeff = (minpoly ℚ (vK : ℝ)).leadingCoeff * q.leadingCoeff := by
        rw [hq, leadingCoeff_mul]
      rw [hP_v_mon.leadingCoeff, hm_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    change minpoly ℚ (vK : ℝ) = P_v
    rw [hq, eq_one_of_monic_natDegree_zero hq_mon (by omega), mul_one]
  have hc_abs_gt_M : M < |(c : ℝ)| := by
    have hc_abs : |(c : ℝ)| = |quadParamE a b D| ^ 3 / |quadParamF a b D| ^ 2 := by
      dsimp [c]; push_cast; rw [heQ_real, hfQ_real, abs_div, abs_neg, abs_pow, abs_pow]
    rwa [hc_abs]
  have hB_lt_abs : B < |c| := by
    have hB_lt_M : (B : ℝ) < M :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _))
    exact_mod_cast lt_trans hB_lt_M hc_abs_gt_M
  have h17_lt_abs : 17 < |c| := by
    have h17_le_M : ((17 : ℚ) : ℝ) ≤ M := by
      norm_num
      exact le_max_right _ _
    exact_mod_cast lt_of_le_of_lt h17_le_M hc_abs_gt_M
  have hquarter_lt_abs : 27 / 4 < |c| := by linarith only [h17_lt_abs]
  refine ⟨vK, c, hv_not_rat, hminpoly_v, hB_lt_abs, ?_, ?_⟩
  · intro hdisc_pos
    have hc_pos : 27 / 4 < c := by
      by_contra! hle
      have hc_neg : c < 0 := by
        by_contra! hnonneg
        rw [abs_of_nonneg hnonneg] at hquarter_lt_abs
        linarith only [hle, hquarter_lt_abs]
      have hc_real_neg : (c : ℝ) < 0 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hc_neg
      have h4_neg_q : 4 * a ^ 3 + 27 * b ^ 2 < 0 := by linarith only [hdisc_rel, hdisc_pos]
      have h4_neg : 4 * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2 < 0 := by
        simpa using (Rat.cast_lt (K := ℝ)).mpr h4_neg_q
      have hv_eq' :
          (vK : ℝ) = (-quadParamE a b D / quadParamF a b D) *
            (α ^ 2 + (D : ℝ) * α + 2 * (a : ℝ) / 3) := by
        rwa [hw_eq_poly]
      exact trinomial_c_not_neg_of_four_a3_add_27_b2_neg hα_cubic h4_neg he_ne hf_ne
        hc_real_neg hc_def hv_eq' hv_cubic
    refine ⟨hc_pos, ?_⟩
    have hv_bounds : 2 / 3 < (vK : ℝ) ∧ (vK : ℝ) < 2 := by
      rw [hvK_val]
      rcases lt_or_gt_of_ne he_ne with he_neg | he_pos
      · have hw2_lt : w ^ 2 < -quadParamE a b D / 2 := by
          rwa [abs_of_neg he_neg] at hw_half
        have hden_neg : quadParamE a b D + w ^ 2 < 0 := by linarith only [he_neg, hw2_lt]
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff_of_neg hden_neg]; linarith only [he_neg, sq_nonneg w]
        · rw [div_lt_iff_of_neg hden_neg]; linarith only [hw2_lt]
      · have hw2_lt : w ^ 2 < quadParamE a b D / 2 := by
          rwa [abs_of_pos he_pos] at hw_half
        have hden_pos : 0 < quadParamE a b D + w ^ 2 := by linarith only [he_pos, sq_nonneg w]
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hden_pos]; linarith only [hw2_lt]
        · rw [div_lt_iff₀ hden_pos]; linarith only [he_pos, sq_nonneg w]
    have hc_gt_17_q : 17 < c := by
      have h0_lt : 0 < c := by linarith only [hc_pos]
      rwa [abs_of_pos h0_lt] at h17_lt_abs
    have hc_gt_16 : (16 : ℝ) < (c : ℝ) := by
      have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_gt_17_q
      norm_num at hlt
      linarith only [hlt]
    exact trinomial_root_between_one_and_three_halves hc_gt_16 hv_bounds.1 hv_bounds.2 hv_cubic
  · intro hdisc_neg
    by_contra! hge
    have hnonneg : 0 ≤ c := by
      by_contra! hneg
      rw [abs_of_neg hneg] at hquarter_lt_abs
      linarith only [hge, hquarter_lt_abs]
    have hc_pos : 27 / 4 < c := by
      have h1 := hquarter_lt_abs
      rw [abs_of_nonneg hnonneg] at h1
      exact h1
    have h4_pos_q : 0 < 4 * a ^ 3 + 27 * b ^ 2 := by linarith only [hdisc_rel, hdisc_neg]
    have h4_pos : 0 < 4 * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr h4_pos_q
    exact trinomial_c_not_gt_quarter_of_four_a3_add_27_b2_pos hu hdeg hα_cubic h4_pos
      hv_int hminpoly_v hc_pos

/-- Every cubic number field $\mathbb{Q}(u)$ has a defining equation $x^3 - cx + c = 0$ with
$|c|$ arbitrarily large, satisfying $c > 27/4$ if $\disc(\mathrm{minpoly}_{\mathbb{Q}}(u)) > 0$
and $c < 27/4$ if $\disc(\mathrm{minpoly}_{\mathbb{Q}}(u)) < 0$. -/
theorem exists_trinomial_generator {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) (B : ℚ) :
    ∃ (v : IntermediateField.adjoin ℚ ({u} : Set ℝ)) (c : ℚ),
      minpoly ℚ (v : ℝ) = X ^ 3 - C c * X + C c ∧
      B < |c| ∧
      (0 < (polyToCubic (minpoly ℚ u)).discr → 27 / 4 < c) ∧
      ((polyToCubic (minpoly ℚ u)).discr < 0 → c < 27 / 4) := by
  obtain ⟨v, c, _, hmin, hB, hpos, hneg⟩ := exists_middle_trinomial_generator hu hdeg B
  exact ⟨v, c, hmin, hB, fun hp ↦ (hpos hp).1, fun hn ↦ by linarith [hneg hn]⟩

/-- In any cubic number field $\mathbb{Q}(u)$, the ratio $|r(v)|$ is unbounded as $v$ ranges
over degree-$3$ elements of $\mathbb{Q}(u)$. -/
theorem exists_cubicRatio_gt {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) (B : ℚ) :
    ∃ v : IntermediateField.adjoin ℚ ({u} : Set ℝ),
      (minpoly ℚ (v : ℝ)).natDegree = 3 ∧ B < |algNumRatio (v : ℝ)| := by
  obtain ⟨v, c, hmin, hB, _, _⟩ :=
    exists_trinomial_generator hu hdeg (max (27 / 4 * (|B| + 1)) 1)
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hB
    have hpos : (0 : ℚ) < max (27 / 4 * (|B| + 1)) 1 := by positivity
    linarith
  have hdeg_v : (minpoly ℚ (v : ℝ)).natDegree = 3 := by
    rw [hmin]
    compute_degree!
  have hr_eq : algNumRatio (v : ℝ) = -4 * c / 27 := by
    rw [algNumRatio_def, polyRatio_def]
    have hp : polyToCubic (minpoly ℚ (v : ℝ)) = ⟨1, 0, -c, c⟩ := by
      rw [polyToCubic_def, hmin]
      ext <;> simp [sub_eq_add_neg]
    rw [hp]
    exact cubicRatio_trinomial c hc_ne
  refine ⟨v, hdeg_v, ?_⟩
  rw [hr_eq, abs_div, abs_mul, abs_neg]
  norm_num
  have h1 : 27 / 4 * (|B| + 1) < |c| :=
    lt_of_le_of_lt (le_max_left _ _) hB
  have hB_le : B ≤ |B| := le_abs_self B
  linarith

/-- For a cubic real algebraic number `u`, the discriminant of `minpoly ℚ u` is positive if
and only if the cubic number field `ℚ(u)` is totally real. -/
theorem discr_pos_iff_isTotallyReal {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) :
    0 < (polyToCubic (minpoly ℚ u)).discr ↔
      NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({u} : Set ℝ)) := by
  let K := IntermediateField.adjoin ℚ ({u} : Set ℝ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hu
  have hdisc_ne : (polyToCubic (minpoly ℚ u)).discr ≠ 0 := minpoly_discr_ne_zero hu hdeg
  obtain ⟨vK, c, _, hmin_v, _, hpos, hneg⟩ :=
    exists_middle_trinomial_generator hu hdeg 0
  have hv_int : IsIntegral ℚ (vK : ℝ) := by
    refine ⟨X ^ 3 - C c * X + C c, ?_, ?_⟩
    · rw [sub_eq_add_neg, add_assoc]
      exact monic_X_pow_add (by compute_degree!)
    · rw [← hmin_v]
      exact minpoly.aeval ℚ (vK : ℝ)
  have hvK_cubic : (vK : ℝ) ^ 3 - (c : ℝ) * (vK : ℝ) + (c : ℝ) = 0 := by
    have h0 := minpoly.aeval ℚ (vK : ℝ)
    rw [hmin_v] at h0
    simpa [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast] using h0
  have hvK_eq_K : vK ^ 3 - algebraMap ℚ K c * vK + algebraMap ℚ K c = 0 := by
    ext
    simpa [map_ratCast] using hvK_cubic
  let K_v := IntermediateField.adjoin ℚ ({(vK : ℝ)} : Set ℝ)
  have hKv_eq_K : K_v = K := by
    apply IntermediateField.eq_of_le_of_finrank_eq
    · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr vK.2)
    · rw [IntermediateField.adjoin.finrank hv_int, hmin_v,
        IntermediateField.adjoin.finrank hu, hdeg]
      compute_degree!
  let pbv := IntermediateField.adjoin.powerBasis hv_int
  constructor
  · intro hdisc_pos
    obtain ⟨hc_pos, _, _⟩ := hpos hdisc_pos
    have hc_real : (27 / 4 : ℝ) < (c : ℝ) := by
      have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_pos
      norm_num at hlt
      exact hlt
    obtain ⟨y₁, y₂, y₃, hy₁_le, hy₂_ge, hy₂_lt, hy₃_gt, hy₁_eq, hy₂_eq, hy₃_eq⟩ :=
      trinomial_three_real_roots hc_real
    let Pℂ : ℂ[X] := X ^ 3 - C (c : ℂ) * X + C (c : ℂ)
    have hPℂ_deg : Pℂ.natDegree = 3 := by dsimp [Pℂ]; compute_degree!
    have hPℂ_ne : Pℂ ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hPℂ_deg; omega
    let S : Finset ℂ := {(y₁ : ℂ), (y₂ : ℂ), (y₃ : ℂ)}
    have h12 : (y₁ : ℂ) ≠ (y₂ : ℂ) :=
      fun h ↦ absurd (Complex.ofReal_injective h) (by linarith)
    have h13 : (y₁ : ℂ) ≠ (y₃ : ℂ) :=
      fun h ↦ absurd (Complex.ofReal_injective h) (by linarith)
    have h23 : (y₂ : ℂ) ≠ (y₃ : ℂ) :=
      fun h ↦ absurd (Complex.ofReal_injective h) (by linarith)
    have hS_card : S.card = 3 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h23
      · simp [h12, h13]
    have hS_sub : S ⊆ Pℂ.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hPℂ_ne, IsRoot]
      dsimp [Pℂ]
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact_mod_cast hy₁_eq
      · rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact_mod_cast hy₂_eq
        · rw [Finset.mem_singleton.mp hz'']
          exact_mod_cast hy₃_eq
    have hroots_eq : Pℂ.roots.toFinset = S := by
      apply (Finset.eq_of_subset_of_card_le hS_sub _).symm
      calc Pℂ.roots.toFinset.card ≤ Pℂ.roots.card := Multiset.toFinset_card_le _
        _ ≤ Pℂ.natDegree := Polynomial.card_roots' Pℂ
        _ = S.card := by rw [hPℂ_deg, hS_card]
    let incl : K_v →ₐ[ℚ] K := IntermediateField.inclusion (le_of_eq hKv_eq_K)
    let incl' : K →ₐ[ℚ] K_v := IntermediateField.inclusion (le_of_eq hKv_eq_K.symm)
    refine ⟨fun w ↦ NumberField.InfinitePlace.isReal_iff.mpr ?_⟩
    rw [NumberField.ComplexEmbedding.isReal_iff]
    set φ := w.embedding
    have hφv_root : φ vK ∈ Pℂ.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hPℂ_ne, IsRoot]
      dsimp [Pℂ]
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      have hmap := congrArg φ hvK_eq_K
      simpa [map_add, map_sub, map_pow, map_mul, map_zero, map_ratCast] using hmap
    rw [hroots_eq] at hφv_root
    have hconj_v : star (φ vK) = φ vK := by
      rcases Finset.mem_insert.mp hφv_root with h | h'
      · rw [h]; exact Complex.conj_ofReal y₁
      · rcases Finset.mem_insert.mp h' with h | h''
        · rw [h]; exact Complex.conj_ofReal y₂
        · rw [Finset.mem_singleton.mp h'']; exact Complex.conj_ofReal y₃
    have hcomp : (NumberField.ComplexEmbedding.conjugate φ).toRatAlgHom.comp incl =
        φ.toRatAlgHom.comp incl := by
      apply pbv.algHom_ext
      change (NumberField.ComplexEmbedding.conjugate φ) (incl pbv.gen) = φ (incl pbv.gen)
      have hgen : incl pbv.gen = vK := Subtype.ext rfl
      rw [hgen, NumberField.ComplexEmbedding.conjugate_coe_eq]
      exact hconj_v
    ext x
    have hx : incl (incl' x) = x := Subtype.ext rfl
    calc (NumberField.ComplexEmbedding.conjugate φ) x
        = ((NumberField.ComplexEmbedding.conjugate φ).toRatAlgHom.comp incl) (incl' x) := by
          rw [AlgHom.comp_apply, hx]; rfl
      _ = (φ.toRatAlgHom.comp incl) (incl' x) := by rw [hcomp]
      _ = φ x := by rw [AlgHom.comp_apply, hx]; rfl
  · intro htr
    by_contra hnot
    have hdisc_neg : (polyToCubic (minpoly ℚ u)).discr < 0 :=
      lt_of_le_of_ne (not_lt.mp hnot) hdisc_ne
    have hc_neg : c < -27 / 4 := hneg hdisc_neg
    have hc_real_neg : (c : ℝ) < 0 := by exact_mod_cast (by linarith : c < 0)
    let s : ℝ := Real.sqrt (3 * (vK : ℝ) ^ 2 / 4 - (c : ℝ))
    have hs_pos : 0 < 3 * (vK : ℝ) ^ 2 / 4 - (c : ℝ) := by
      nlinarith [sq_nonneg (vK : ℝ)]
    have hs_sq : s ^ 2 = 3 * (vK : ℝ) ^ 2 / 4 - (c : ℝ) := Real.sq_sqrt hs_pos.le
    let z : ℂ := ⟨-(vK : ℝ) / 2, s⟩
    have hz_quad :
        z ^ 2 + ((vK : ℝ) : ℂ) * z + (((vK : ℝ) : ℂ) ^ 2 - (c : ℂ)) = 0 := by
      apply Complex.ext
      · simp only [z, Complex.add_re, Complex.mul_re, Complex.sub_re, sq, Complex.ofReal_re,
          Complex.ofReal_im, Complex.ratCast_re, Complex.zero_re]
        linear_combination -hs_sq
      · simp only [z, Complex.add_im, Complex.mul_im, Complex.sub_im, sq, Complex.ofReal_re,
          Complex.ofReal_im, Complex.ratCast_im, Complex.zero_im]
        ring
    have hz_cubic : z ^ 3 - (c : ℂ) * z + (c : ℂ) = 0 := by
      have hvC : ((vK : ℝ) : ℂ) ^ 3 - (c : ℂ) * ((vK : ℝ) : ℂ) + (c : ℂ) = 0 := by
        exact_mod_cast hvK_cubic
      linear_combination (z - ((vK : ℝ) : ℂ)) * hz_quad + hvC
    have hpb_aeval : aeval z (minpoly ℚ pbv.gen) = 0 := by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hmin_v]
      simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast]
      exact hz_cubic
    let φ : K →ₐ[ℚ] ℂ :=
      (pbv.lift z hpb_aeval).comp (IntermediateField.inclusion (le_of_eq hKv_eq_K.symm))
    have hφv : φ vK = z := by
      change (pbv.lift z hpb_aeval) (IntermediateField.inclusion (le_of_eq hKv_eq_K.symm) vK) = z
      have hgen : IntermediateField.inclusion (le_of_eq hKv_eq_K.symm) vK = pbv.gen :=
        Subtype.ext rfl
      rw [hgen, pbv.lift_gen]
    have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal φ.toRingHom
    rw [NumberField.ComplexEmbedding.isReal_iff] at hreal
    have hconj : star (φ vK) = φ vK := by
      have := congrArg (fun f : K →+* ℂ ↦ f vK) hreal
      simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using this
    have him0 : (φ vK).im = 0 := Complex.conj_eq_iff_im.mp hconj
    rw [hφv] at him0
    have hs_gt : 0 < s := Real.sqrt_pos.mpr hs_pos
    exact hs_gt.ne' him0

/-- Every cubic number field $\mathbb{Q}(u)$ has a defining equation $x^3 - cx + c = 0$ with
$|c|$ arbitrarily large, satisfying $c > 27/4$ if $\mathbb{Q}(u)$ is totally real and
$c < 27/4$ otherwise. -/
theorem exists_trinomial_generator_isTotallyReal {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) (B : ℚ) :
    ∃ (v : IntermediateField.adjoin ℚ ({u} : Set ℝ)) (c : ℚ),
      minpoly ℚ (v : ℝ) = X ^ 3 - C c * X + C c ∧
      B < |c| ∧
      (NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({u} : Set ℝ)) → 27 / 4 < c) ∧
      (¬ NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({u} : Set ℝ)) → c < 27 / 4) := by
  obtain ⟨v, c, hmin, hB, hpos, hneg⟩ := exists_trinomial_generator hu hdeg B
  have hiff := discr_pos_iff_isTotallyReal hu hdeg
  have hdisc_ne := minpoly_discr_ne_zero hu hdeg
  refine ⟨v, c, hmin, hB, fun htr ↦ hpos (hiff.mpr htr), fun hntr ↦ hneg ?_⟩
  exact lt_of_le_of_ne (not_lt.mp (fun hlt ↦ hntr (hiff.mp hlt))) hdisc_ne

/-! ### Generalization to abstract cubic number fields -/

/-- The cubic ratio $r(u) := r(\mathrm{minpoly}_{\mathbb{Q}}(u))$ of an element `u` of a
`ℚ`-algebra field `K`. -/
noncomputable def fieldElemRatio {K : Type*} [Field K] [Algebra ℚ K] (u : K) : ℚ :=
  polyRatio (minpoly ℚ u)

/-- Unfolding formula for `fieldElemRatio`. -/
theorem fieldElemRatio_def {K : Type*} [Field K] [Algebra ℚ K] (u : K) :
    fieldElemRatio u = polyRatio (minpoly ℚ u) := by rfl

/-- On `ℝ`, `fieldElemRatio` coincides with `algNumRatio`. -/
@[simp]
theorem fieldElemRatio_real_eq (u : ℝ) : fieldElemRatio u = algNumRatio u := by rfl

/-- Any number field of odd degree over `ℚ` admits a real embedding `K →+* ℝ`. -/
theorem numberField_exists_realEmbedding_of_odd_finrank {K : Type*} [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) : Nonempty (K →+* ℝ) := by
  classical
  have hpos : 0 < NumberField.InfinitePlace.nrRealPlaces K :=
    NumberField.InfinitePlace.nrRealPlaces_pos_of_odd_finrank hodd
  rw [← NumberField.InfinitePlace.card_real_embeddings] at hpos
  obtain ⟨⟨_, hφ⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨hφ.embedding⟩

private lemma cubicNumberField_exists_real_adjoin_equiv {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 3) :
    ∃ u : ℝ, IsIntegral ℚ u ∧
      (minpoly ℚ u).natDegree = 3 ∧
      Nonempty (K ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({u} : Set ℝ)) := by
  obtain ⟨φ⟩ := numberField_exists_realEmbedding_of_odd_finrank (K := K) (by rw [hfin]; decide)
  have hbot_ne_top : (⊥ : IntermediateField ℚ K) ≠ ⊤ := by
    intro hEq
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ K) =
        Module.finrank ℚ (⊤ : IntermediateField ℚ K) := by rw [hEq]
    rw [IntermediateField.finrank_bot, IntermediateField.finrank_top', hfin] at h1
    omega
  obtain ⟨u₀, hu₀_nmem⟩ : ∃ u₀ : K, u₀ ∉ (⊥ : IntermediateField ℚ K) := by
    by_contra! hmem
    exact hbot_ne_top (eq_top_iff.mpr fun x _ ↦ hmem x)
  let K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({u₀} : Set K)
  have hu₀_int : IsIntegral ℚ u₀ := IsIntegral.of_finite ℚ u₀
  have : FiniteDimensional ℚ K₀ := IntermediateField.adjoin.finiteDimensional hu₀_int
  have hdeg_dvd : (minpoly ℚ u₀).natDegree ∣ 3 := by
    have hmul := Module.finrank_mul_finrank ℚ K₀ K
    rw [IntermediateField.adjoin.finrank hu₀_int, hfin] at hmul
    exact ⟨Module.finrank K₀ K, hmul.symm⟩
  have hdeg_ne1 : (minpoly ℚ u₀).natDegree ≠ 1 := by
    intro h1
    have hfinK₀ : Module.finrank ℚ K₀ = 1 := by
      rw [IntermediateField.adjoin.finrank hu₀_int, h1]
    have hbot_eq : (⊥ : IntermediateField ℚ K) = K₀ :=
      IntermediateField.eq_of_le_of_finrank_eq bot_le
        (by rw [IntermediateField.finrank_bot, hfinK₀])
    exact hu₀_nmem (hbot_eq ▸ IntermediateField.mem_adjoin_simple_self ℚ u₀)
  have hdeg_pos : 0 < (minpoly ℚ u₀).natDegree := minpoly.natDegree_pos hu₀_int
  have hdeg_u₀ : (minpoly ℚ u₀).natDegree = 3 := by
    have hle : (minpoly ℚ u₀).natDegree ≤ 3 := Nat.le_of_dvd (by decide) hdeg_dvd
    have hne2 : (minpoly ℚ u₀).natDegree ≠ 2 := by
      intro h2
      rw [h2] at hdeg_dvd
      exact absurd hdeg_dvd (by decide)
    omega
  have hK₀_top : K₀ = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank hu₀_int, hdeg_u₀, IntermediateField.finrank_top', hfin]
  let φAlg : K →ₐ[ℚ] ℝ := φ.toRatAlgHom
  have hrange : φAlg.fieldRange = IntermediateField.adjoin ℚ ({φAlg u₀} : Set ℝ) := by
    rw [AlgHom.fieldRange_eq_map, ← hK₀_top]
    dsimp [K₀]
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  let e : K ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({φAlg u₀} : Set ℝ) :=
    φAlg.equivFieldRange.trans (IntermediateField.equivOfEq hrange)
  have hu_int : IsIntegral ℚ (φAlg u₀) := hu₀_int.map φAlg
  have hdeg_u : (minpoly ℚ (φAlg u₀)).natDegree = 3 := by
    rw [minpoly.algHom_eq φAlg φAlg.injective u₀, hdeg_u₀]
  exact ⟨φAlg u₀, hu_int, hdeg_u, ⟨e⟩⟩

private lemma minpoly_algEquiv_symm_coe_eq {K : Type*} [Field K] [Algebra ℚ K] {u : ℝ}
    (e : K ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({u} : Set ℝ))
    (w : IntermediateField.adjoin ℚ ({u} : Set ℝ)) :
    minpoly ℚ (e.symm w) = minpoly ℚ (w : ℝ) := by
  have h1 : minpoly ℚ (e (e.symm w)) = minpoly ℚ (e.symm w) :=
    minpoly.algHom_eq e.toAlgHom e.injective (e.symm w)
  rw [e.apply_symm_apply] at h1
  have h2 : minpoly ℚ (w : ℝ) = minpoly ℚ w :=
    minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective w
  exact h1.symm.trans h2.symm

/-- In any abstract cubic number field `K`, the ratio $|r(v)|$ is unbounded as `v` ranges over
degree-$3$ elements of `K`. -/
theorem numberField_exists_cubicRatio_gt {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 3) (B : ℚ) :
    ∃ v : K, (minpoly ℚ v).natDegree = 3 ∧ B < |fieldElemRatio v| := by
  obtain ⟨u, hu, hdeg, ⟨e⟩⟩ := cubicNumberField_exists_real_adjoin_equiv hfin
  obtain ⟨w, hw_deg, hw_ratio⟩ := exists_cubicRatio_gt hu hdeg B
  have hmin_eq : minpoly ℚ (e.symm w) = minpoly ℚ (w : ℝ) := minpoly_algEquiv_symm_coe_eq e w
  refine ⟨e.symm w, by rwa [hmin_eq], ?_⟩
  rwa [fieldElemRatio_def, hmin_eq, ← algNumRatio_def]

/-- Every abstract cubic number field `K` admits a defining equation $x^3 - cx + c = 0$ with
$|c|$ arbitrarily large, satisfying $c > 27/4$ if `K` is totally real and $c < 27/4$
otherwise. -/
theorem numberField_exists_trinomial_generator {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 3) (B : ℚ) :
    ∃ (v : K) (c : ℚ),
      minpoly ℚ v = X ^ 3 - C c * X + C c ∧
      B < |c| ∧
      (NumberField.IsTotallyReal K → 27 / 4 < c) ∧
      (¬ NumberField.IsTotallyReal K → c < 27 / 4) := by
  obtain ⟨u, hu, hdeg, ⟨e⟩⟩ := cubicNumberField_exists_real_adjoin_equiv hfin
  obtain ⟨w, c, hw_min, hc_B, hc_pos, hc_neg⟩ :=
    exists_trinomial_generator_isTotallyReal hu hdeg B
  have hmin_eq : minpoly ℚ (e.symm w) = minpoly ℚ (w : ℝ) := minpoly_algEquiv_symm_coe_eq e w
  have htr_iff :
      NumberField.IsTotallyReal K ↔
        NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({u} : Set ℝ)) :=
    NumberField.isTotallyReal_iff_ofRingEquiv e.toRingEquiv
  exact ⟨e.symm w, c, hmin_eq.trans hw_min, hc_B, fun htr ↦ hc_pos (htr_iff.mp htr),
    fun hntr ↦ hc_neg (fun h ↦ hntr (htr_iff.mpr h))⟩

end Papers.arxiv_2502_19575

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import Papers.arxiv_2506_03397.AlgebraicGeometryCodes
public import Papers.arxiv_2506_03397.SeparatedCurves
public import TauCeti.InformationTheory.Coding.Equivalence

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Curve $\mathcal{X} : y^q + y = x^{q - 1}$, Monomial Riemann–Roch Basis, and Monomial Equivalence

This module formalizes the curve $\mathcal{X} : y^q + y = x^m$ with $q - m = 1$ ($m = q - 1$),
its unique rational place at infinity $P_\infty$, its canonical differential divisor
$(dx) = (q^2 - 3q)P_\infty$, the Weierstrass semigroup counting function $T(r)$ at $P_\infty$, the
monomial basis of the Riemann–Roch space $\mathcal{L}(G)$ (Lemma 3.1), and monomial equivalence
between multi-point and one-point Goppa evaluation codes under principal divisor shifts
(Proposition 3.4). The one-point Goppa codes $C_r$, canonical-differential duality (Lemma 3.2),
five-regime dimension formulas (Proposition 3.3), and repaired self-orthogonality criteria
(Theorem 3.5) are formalized in `Papers.«arxiv-2506.03397».OnePointGoppaCodes`, while the
Section 3–4 refutations and non-vacuity witnesses live in
`Papers.«arxiv-2506.03397».SubHermitianRefutations`.

## Main declarations

- `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates`: coordinate predicate for the curve
  $\mathcal{X} : y^q + y = x^{q - 1}$ with $x$ transcendental over $K$ and $F = K(x, y)$.
- `Papers.«arxiv-2506.03397».exists_isSubHermitianCoordinates`: existence of $(F, x, y)$
  satisfying `IsSubHermitianCoordinates K q x y` over every field $K$ for $q \ge 2$.
- `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.inftyPlace`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.degree_inftyPlace`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.poles_x`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.poles_y`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.two_mul_genus_eq`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.weilDifferentialDivisor_dx`: unique rational
  place at infinity $P_\infty$ of degree $1$, pole divisors $(x)_\infty = q P_\infty$ and
  $(y)_\infty = (q - 1) P_\infty$, genus formula $2g = (q - 1)(q - 2)$, and canonical divisor
  $(dx) = (q^2 - 3q) P_\infty$.
- `Papers.«arxiv-2506.03397».monomialPairs`, `Papers.«arxiv-2506.03397».semigroupCount`,
  `Papers.«arxiv-2506.03397».semigroupCount_eq_of_gt`: Weierstrass semigroup index set and
  counting function $T(r) = \#\{(i, j) : i \ge 0, 0 \le j \le q - 1, iq + j(q - 1) \le r\}$ with
  closed form $T(r) = r - \frac{(q - 1)(q - 2)}{2} + 1$ for $r > q^2 - 3q$.
- `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.riemannRochMonomialBasis`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.dim_zsmul_inftyPlace`,
  `IsSubHermitianCoordinates.dim_mul_degreeFactor_inftyPlace_ne_semigroupCount_q3_r7`:
  explicit monomial basis $\{x^i y^j : (i, j) \in \mathrm{monomialPairs}\,q\,R\}$ of
  $\mathcal{L}(R P_\infty)$, dimension formula $\dim_K \mathcal{L}(R P_\infty) = T(R)$, and
  genuine-carrier discrepancy $\dim_K \mathcal{L}(7(3^2 - 3 + 1)P_\infty) = 49 \neq T(7)$.
- `Papers.«arxiv-2506.03397».isMonomialEquivalent_goppaEvalCode_of_sub_eq_principal`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.xyPowSubOneUnit`,
  `Papers.«arxiv-2506.03397».IsSubHermitianCoordinates.poles_xyPowSubOneUnit`,
  `IsSubHermitianCoordinates.isMonomialEquivalent_goppaEvalCode_zeros_xyPowSubOneUnit`,
  `IsSubHermitianCoordinates.sub_zsmul_inftyPlace_ne_principal_of_degree_eq_four_mul`,
  `IsSubHermitianCoordinates.not_isMonomialEquivalent_goppaEvalCode_of_degree_four_q3`:
  monomial equivalence (`TauCeti.IsMonomialEquivalent`) of $C_{\mathcal{L}}(D, G)$ and
  $C_{\mathcal{L}}(D, G')$ under principal divisor shifts, unconditional instantiation on
  $\mathcal{X} : y^q + y = x^{q - 1}$ for $G = r (x y^{q - 1} - 1)_0$ of degree
  $r(q^2 - q + 1)$, and genuine-carrier counterexamples at $q = 3$ for degree-$4r$ divisors.

## Source correspondence

- `new.tex`, Section 3 (`\label{sec:goppa}`, lines 176–263):
  - Lines 178–205: `IsSubHermitianCoordinates`, `exists_isSubHermitianCoordinates`,
    `IsSubHermitianCoordinates.inftyPlace`, `IsSubHermitianCoordinates.poles_x`,
    `IsSubHermitianCoordinates.poles_y`, `IsSubHermitianCoordinates.two_mul_genus_eq`.
  - Lemma 3.1 (`\label{2.11}`, lines 210–222): `monomialPairs`, `semigroupCount`,
    `IsSubHermitianCoordinates.riemannRochMonomialBasis`,
    `IsSubHermitianCoordinates.dim_zsmul_inftyPlace`,
    `IsSubHermitianCoordinates.dim_mul_degreeFactor_inftyPlace`,
    `IsSubHermitianCoordinates.dim_mul_degreeFactor_inftyPlace_ne_semigroupCount_q3_r7`,
    `semigroupCount_three_forty_nine_ne_seven`.
  - Lemma 3.2 canonical differential prerequisite (`\label{2.12}`, line 232):
    `IsSubHermitianCoordinates.differentExponent_ratFunc_eq_zero_of_ne_inftyPlace`,
    `IsSubHermitianCoordinates.weilDifferentialDivisor_dx`.
  - Proposition 3.4 (`\label{prop:monomialEquiv}`, lines 257–263):
    `isMonomialEquivalent_goppaEvalCode_of_sub_eq_principal`,
    `IsSubHermitianCoordinates.poles_xyPowSubOneUnit`,
    `IsSubHermitianCoordinates.zsmul_zeros_xyPowSubOneUnit_sub_zsmul_inftyPlace`,
    `IsSubHermitianCoordinates.isMonomialEquivalent_goppaEvalCode_zeros_xyPowSubOneUnit`,
    `IsSubHermitianCoordinates.sub_zsmul_inftyPlace_ne_principal_of_degree_eq_four_mul`,
    `IsSubHermitianCoordinates.not_isMonomialEquivalent_goppaEvalCode_of_degree_four_q3`.

-/

public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

namespace Papers.arxiv_2506_03397

/-! ### Part 1: The curve $\mathcal{X} : y^q + y = x^{q - 1}$ and its place at infinity -/

universe u

/-- **Sub-Hermitian coordinates** with parameter $q$ on a field extension $F / K$: $x$ is
transcendental over $K$, $x$ and $y$ generate $F$ over $K$, and $y^q + y = x^{q - 1}$
(corresponding to $y^q + y = x^m$ with $q - m = 1$). -/
structure IsSubHermitianCoordinates (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
    (q : ℕ) (x y : F) : Prop where
  /-- $x$ is transcendental over $K$. -/
  transcendental_x : Transcendental K x
  /-- $x$ and $y$ generate $F$ over $K$. -/
  adjoin_eq_top : K⟮x, y⟯ = ⊤
  /-- The defining equation $y^q + y = x^{q - 1}$. -/
  equation : y ^ q + y = x ^ (q - 1)

/-- Over every field $K$ and for every $q \ge 2$, there exists a field extension $F / K$ generated
by elements $x, y \in F$ satisfying `IsSubHermitianCoordinates K q x y`. -/
theorem exists_isSubHermitianCoordinates (K : Type u) [Field K] {q : ℕ} (hq : 2 ≤ q) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F),
      ∃ x y : F, IsSubHermitianCoordinates K q x y := by
  obtain ⟨F, hF, hA, x, y, h⟩ :=
    exists_isSeparatedPlaneCoordinates K (q := q) (m := q - 1) (by omega)
  exact ⟨F, hF, hA, x, y, ⟨h.transcendental_x, h.adjoin_eq_top, h.equation⟩⟩

namespace IsSubHermitianCoordinates
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {q : ℕ} {x y : F} (h : IsSubHermitianCoordinates K q x y)
include h

/-- Conversion from `IsSubHermitianCoordinates K q x y` to
`IsSeparatedPlaneCoordinates K q (q - 1) x y`. -/
theorem toSeparatedPlaneCoordinates : IsSeparatedPlaneCoordinates K q (q - 1) x y :=
  ⟨h.transcendental_x, h.adjoin_eq_top, h.equation⟩

/-- For $q \ge 2$, the coordinate $y$ on $y^q + y = x^{q - 1}$ is transcendental over $K$. -/
theorem transcendental_y (hq : 2 ≤ q) : Transcendental K y :=
  h.toSeparatedPlaneCoordinates.transcendental_y (by omega)

/-- $y$ generates $F$ over $K(x)$. -/
theorem adjoin_adjoin_eq_top : K⟮x⟯⟮y⟯ = ⊤ :=
  h.toSeparatedPlaneCoordinates.adjoin_adjoin_eq_top

/-- $y$ is integral over $K(x)$ for $q \ge 2$. -/
theorem isIntegral_adjoin_x (hq : 2 ≤ q) : IsIntegral K⟮x⟯ y :=
  h.toSeparatedPlaneCoordinates.isIntegral_adjoin_x (by omega)

/-- $F$ is finite-dimensional over $K(x)$ for $q \ge 2$. -/
theorem finiteDimensional_adjoin_x (hq : 2 ≤ q) : FiniteDimensional K⟮x⟯ F :=
  h.toSeparatedPlaneCoordinates.finiteDimensional_adjoin_x (by omega)

/-- A field with sub-Hermitian coordinates and $q \ge 2$ is an algebraic function field over $K$. -/
theorem isFunctionField (hq : 2 ≤ q) : IsFunctionField K F :=
  h.toSeparatedPlaneCoordinates.isFunctionField (by omega)

/-- At any pole $P$ of $x$, $y$ also has a pole and $q \cdot \mathrm{ord}_P(y) = (q - 1) \cdot
\mathrm{ord}_P(x)$. -/
theorem mul_ord_y_eq (hq : 2 ≤ q) {P : Place K F} (hP : P.ord x < 0) :
    (q : ℤ) * P.ord y = ((q - 1 : ℕ) : ℤ) * P.ord x :=
  h.toSeparatedPlaneCoordinates.mul_ord_y_eq (by omega) (by omega) hP

/-- $q$ divides the pole order $\max(-\mathrm{ord}_P(x), 0)$ of $x$ at every place $P$. -/
private theorem dvd_ord_x (hq : 2 ≤ q) (P : Place K F) : (q : ℤ) ∣ -P.ord x ⊔ 0 := by
  by_cases hP : P.ord x < 0
  · rw [max_eq_left (by omega), dvd_neg]
    have hcop : IsCoprime (q : ℤ) ((q - 1 : ℕ) : ℤ) := ⟨1, -1, by omega⟩
    exact hcop.dvd_of_dvd_mul_left ⟨P.ord y, (h.mul_ord_y_eq hq hP).symm⟩
  · rw [max_eq_right (by omega)]; exact dvd_zero _

/-- **Degree over $K(x)$**: $[F : K(x)] = q$ for $q \ge 2$. -/
theorem finrank_adjoin_x (hq : 2 ≤ q) : Module.finrank K⟮x⟯ F = q :=
  h.toSeparatedPlaneCoordinates.finrank_adjoin_x (by omega) (by omega)
    (by rcases q with _ | q' <;> [omega; simp])

/-- The minimal polynomial of $y$ over $K(x)$ is $T^q + T - x^{q - 1}$. -/
theorem minpoly_adjoin_x (hq : 2 ≤ q) :
    minpoly K⟮x⟯ y = X ^ q + X - C (IntermediateField.AdjoinSimple.gen K x ^ (q - 1)) :=
  h.toSeparatedPlaneCoordinates.minpoly_adjoin_x (by omega) (by omega)
    (by rcases q with _ | q' <;> [omega; simp])

/-- Any pole $P$ of $x$ has degree $1$ and satisfies $(x)_\infty = q P$. -/
private theorem poles_x_eq_of_ord_lt_zero (hq : 2 ≤ q) {P : Place K F} (hP : P.ord x < 0) :
    P.degree = 1 ∧
      Divisor.poles (h.isFunctionField hq) (Units.mk0 x h.transcendental_x.ne_zero) =
        (q : ℤ) • WeilDivisor.ofPoint P := by
  have hF := h.isFunctionField hq
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  set ux := Units.mk0 x hx0
  have hdvd : (q : ℤ) ∣ -P.ord x := by
    have := h.dvd_ord_x hq P; rwa [max_eq_left (by omega)] at this
  have hle_ord : (q : ℤ) ≤ -P.ord x := Int.le_of_dvd (by omega) hdvd
  have hle_div : (q : ℤ) • WeilDivisor.ofPoint P ≤ Divisor.poles hF ux := by
    rw [WeilDivisor.le_iff]; intro Q
    rcases eq_or_ne Q P with rfl | hQP
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        Divisor.coeff_poles, Units.val_mk0, max_eq_left (by omega)]
      exact hle_ord
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero]
      exact WeilDivisor.coeff_nonneg (Divisor.poles_nonneg hF ux) Q
  have hdeg_poles : Divisor.degree (Divisor.poles hF ux) = (q : ℤ) := by
    rw [Divisor.degree_poles hF ux h.transcendental_x, Units.val_mk0, h.finrank_adjoin_x hq]
  have hdeg_le := Divisor.degree_le_of_le hle_div
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg_poles] at hdeg_le
  have hPdeg_ge : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
  have hPdeg : P.degree = 1 := by
    have : (P.degree : ℤ) ≤ 1 := by nlinarith
    omega
  refine ⟨hPdeg, (Divisor.eq_of_le_of_degree_eq hF hle_div ?_).symm⟩
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPdeg, Nat.cast_one, mul_one, hdeg_poles]

/-- Existence of a place $P$ of $F / K$ at which $x$ has a pole. -/
theorem exists_ord_x_lt_zero (hq : 2 ≤ q) : ∃ P : Place K F, P.ord x < 0 := by
  have hF := h.isFunctionField hq
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  set ux := Units.mk0 x hx0
  have hdeg : Divisor.degree (Divisor.poles hF ux) = (q : ℤ) := by
    rw [Divisor.degree_poles hF ux h.transcendental_x, Units.val_mk0, h.finrank_adjoin_x hq]
  have hne : (Divisor.poles hF ux).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [Divisor.degree_eq_sum_support, hemp, Finset.sum_empty] at hdeg; omega
  obtain ⟨P, hP⟩ := hne
  exact ⟨P, (Divisor.mem_support_poles_iff hF).mp hP⟩

/-- The **unique place at infinity** $P_\infty$ of $\mathcal{X} : y^q + y = x^{q - 1}$, defined as
the unique pole of $x$. -/
noncomputable def inftyPlace (hq : 2 ≤ q) : Place K F :=
  (h.exists_ord_x_lt_zero hq).choose

/-- $x$ has a pole at `h.inftyPlace hq`. -/
theorem ord_x_inftyPlace_lt_zero (hq : 2 ≤ q) : (h.inftyPlace hq).ord x < 0 :=
  (h.exists_ord_x_lt_zero hq).choose_spec

/-- **Pole divisor of $x$**: $(x)_\infty = q P_\infty$. -/
theorem poles_x (hq : 2 ≤ q) :
    Divisor.poles (h.isFunctionField hq) (Units.mk0 x h.transcendental_x.ne_zero) =
      (q : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq) :=
  (h.poles_x_eq_of_ord_lt_zero hq (h.ord_x_inftyPlace_lt_zero hq)).2

/-- The place at infinity $P_\infty$ is a rational place ($\deg P_\infty = 1$). -/
@[simp, grind =]
theorem degree_inftyPlace (hq : 2 ≤ q) : (h.inftyPlace hq).degree = 1 :=
  (h.poles_x_eq_of_ord_lt_zero hq (h.ord_x_inftyPlace_lt_zero hq)).1

/-- Because $F / K$ possesses the rational place $P_\infty$, $K$ is the exact constant field of $F$
over every base field $K$. -/
theorem isIntegrallyClosedIn (hq : 2 ≤ q) : IsIntegrallyClosedIn K F :=
  (h.inftyPlace hq).isIntegrallyClosedIn_of_degree_eq_one (h.degree_inftyPlace hq)

/-- Exact order of $x$ at $P_\infty$: $\mathrm{ord}_{P_\infty}(x) = -q$. -/
@[simp, grind =]
theorem ord_inftyPlace_x (hq : 2 ≤ q) : (h.inftyPlace hq).ord x = -(q : ℤ) := by
  have hcoeff := congrArg (fun D : Divisor K F ↦ D.coeff (h.inftyPlace hq)) (h.poles_x hq)
  rw [Divisor.coeff_poles, Units.val_mk0,
    max_eq_left (by have := h.ord_x_inftyPlace_lt_zero hq; omega),
    WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hcoeff
  omega

/-- Exact order of $y$ at $P_\infty$: $\mathrm{ord}_{P_\infty}(y) = -(q - 1)$. -/
@[simp, grind =]
theorem ord_inftyPlace_y (hq : 2 ≤ q) : (h.inftyPlace hq).ord y = -((q - 1 : ℕ) : ℤ) := by
  have hmul := h.mul_ord_y_eq hq (h.ord_x_inftyPlace_lt_zero hq)
  rw [h.ord_inftyPlace_x hq] at hmul; nlinarith

/-- Outside $P_\infty$, $x$ is regular ($\mathrm{ord}_Q(x) \ge 0$). -/
theorem ord_x_nonneg_of_ne_inftyPlace (hq : 2 ≤ q) {Q : Place K F} (hQ : Q ≠ h.inftyPlace hq) :
    0 ≤ Q.ord x := by
  have hcoeff := congrArg (fun D : Divisor K F ↦ D.coeff Q) (h.poles_x hq)
  rw [Divisor.coeff_poles, Units.val_mk0, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero] at hcoeff
  omega

/-- Uniqueness of $P_\infty$: a place $Q$ is a pole of $x$ if and only if $Q = P_\infty$. -/
theorem ord_x_lt_zero_iff (hq : 2 ≤ q) {Q : Place K F} :
    Q.ord x < 0 ↔ Q = h.inftyPlace hq := by
  refine ⟨fun hlt ↦ ?_, fun heq ↦ heq ▸ h.ord_x_inftyPlace_lt_zero hq⟩
  by_contra hne; have := h.ord_x_nonneg_of_ne_inftyPlace hq hne; omega

/-- Outside $P_\infty$, $y$ is also regular ($\mathrm{ord}_Q(y) \ge 0$). -/
theorem ord_y_nonneg_of_ne_inftyPlace (hq : 2 ≤ q) {Q : Place K F} (hQ : Q ≠ h.inftyPlace hq) :
    0 ≤ Q.ord y := by
  by_contra hy; push Not at hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hlt : Q.ord (y ^ q) < Q.ord y := by
    rw [Q.ord_pow]; have : (1 : ℤ) < q := by exact_mod_cast (by omega : 1 < q)
    nlinarith
  have hord : Q.ord (y ^ q + y) = (q : ℤ) * Q.ord y := by
    rw [Q.ord_add_eq_min_of_ord_ne (pow_ne_zero q hy0) hy0 hlt.ne, min_eq_left hlt.le, Q.ord_pow]
  rw [h.equation, Q.ord_pow] at hord
  have hx : 0 ≤ Q.ord x := h.ord_x_nonneg_of_ne_inftyPlace hq hQ
  nlinarith

/-- **Pole divisor of $y$**: $(y)_\infty = (q - 1) P_\infty$. -/
theorem poles_y (hq : 2 ≤ q) :
    Divisor.poles (h.isFunctionField hq) (Units.mk0 y (h.transcendental_y hq).ne_zero) =
      ((q - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq) :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (h.isFunctionField hq)
    (h.ord_inftyPlace_y hq) (fun _ hQ ↦ h.ord_y_nonneg_of_ne_inftyPlace hq hQ)

/-- Every evaluation place $Q \neq P_\infty$ has coefficient $0$ in $r P_\infty$. -/
theorem coeff_zsmul_inftyPlace_eq_zero (hq : 2 ≤ q) {ι : Type*} {P : ι → Place K F}
    (hPne : ∀ i, P i ≠ h.inftyPlace hq) (r : ℤ) (i : ι) :
    (r • WeilDivisor.ofPoint (h.inftyPlace hq)).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]

/-- **Genus formula for $\mathcal{X} : y^q + y = x^{q - 1}$**: when $q \ge 2$ and $(q : K) = 0$ in
$K$, $2g = (q - 1)(q - 2)$. -/
theorem two_mul_genus_eq (hq : 2 ≤ q) (hchar : (q : K) = 0) :
    2 * genus K F = (q - 1) * (q - 2) :=
  h.toSeparatedPlaneCoordinates.two_mul_genus_eq_of_sub_eq_one (by omega) (by omega) hchar

/-- Explicit genus formula $g = \frac{(q - 1)(q - 2)}{2}$ for $\mathcal{X} : y^q + y = x^{q - 1}$
when $q \ge 2$ and $(q : K) = 0$. -/
theorem genus_eq (hq : 2 ≤ q) (hchar : (q : K) = 0) :
    genus K F = (q - 1) * (q - 2) / 2 := by
  have hg := h.two_mul_genus_eq hq hchar; omega

/-- Canonical degree identity $2g - 2 = q^2 - 3q$ in $\mathbb{Z}$ for
$\mathcal{X} : y^q + y = x^{q - 1}$ when $q \ge 2$ and $(q : K) = 0$. -/
theorem two_mul_genus_sub_two_eq (hq : 2 ≤ q) (hchar : (q : K) = 0) :
    2 * (genus K F : ℤ) - 2 = (q : ℤ) ^ 2 - 3 * q := by
  have hg : (2 * genus K F : ℤ) = ((q - 1 : ℕ) : ℤ) * ((q - 2 : ℕ) : ℤ) := by
    exact_mod_cast h.two_mul_genus_eq hq hchar
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega : 1 ≤ q)
  have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by omega : 2 ≤ q)
  rw [hq1, hq2] at hg; linarith

/-- For $q \ge 2$ with $(q : K) = 0$, the extension $F / K(x)$ is separable. -/
theorem isSeparable_adjoin_x (hq : 2 ≤ q) (hchar : (q : K) = 0) :
    Algebra.IsSeparable K⟮x⟯ F := by
  have hqKx : (q : K⟮x⟯) = 0 := by
    rw [← map_natCast (algebraMap K K⟮x⟯), hchar, map_zero]
  have hsep : (minpoly K⟮x⟯ y).Separable := by
    rw [h.minpoly_adjoin_x hq]
    simpa [sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C (1 : K⟮x⟯) 1
        (-IntermediateField.AdjoinSimple.gen K x ^ (q - 1)) hqKx isUnit_one
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K⟮x⟯ F).mpr hsep
  rw [h.adjoin_adjoin_eq_top] at this
  exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv

/-- Outside $P_\infty$, every place $Q$ of $F / K$ is unramified over $K(x)$ with different
exponent $0$. -/
theorem differentExponent_ratFunc_eq_zero_of_ne_inftyPlace
    (hq : 2 ≤ q) (hchar : (q : K) = 0) {Q : Place K F} (hQ : Q ≠ h.inftyPlace hq) :
    let _ := ratFuncAlgebraOfTranscendental h.transcendental_x
    let _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
    let _ := isFunctionField_iff_functionField.mp (h.isFunctionField hq)
    let _ := h.isSeparable_adjoin_x hq hchar
    let _ := isSeparable_ratFuncAlgebraOfTranscendental h.transcendental_x
    Place.differentExponent K (RatFunc K) Q = 0 := by
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_x
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  let _ := isFunctionField_iff_functionField.mp (h.isFunctionField hq)
  let _ := h.isSeparable_adjoin_x hq hchar
  let _ := isSeparable_ratFuncAlgebraOfTranscendental h.transcendental_x
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  let ψ : (RatFunc K)[X] :=
    (X ^ q + X : K[X]).map (algebraMap K (RatFunc K)) - C (RatFunc.X ^ (q - 1))
  have hψ_eq : ψ = X ^ q + X - C (RatFunc.X ^ (q - 1)) := by simp [ψ]
  have hψ_monic : ψ.Monic := by
    rw [hψ_eq, add_sub_assoc]
    exact monic_X_pow_add ((degree_X_sub_C_le _).trans_lt (by exact_mod_cast (by omega : 1 < q)))
  have hxQ : algebraMap (RatFunc K) F RatFunc.X ∈ Q.integers := by
    rw [algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq hQ)
  have hX_int : RatFunc.X ∈ (Q.restrict K (RatFunc K)).integers :=
    (Place.mem_integers_restrict_iff K (RatFunc K) Q RatFunc.X).mpr hxQ
  have hcoeff : ∀ i, ψ.coeff i ∈ (Q.restrict K (RatFunc K)).integers := fun i ↦ by
    simp only [ψ, coeff_sub, coeff_map, coeff_C]
    refine sub_mem ((Q.restrict K (RatFunc K)).algebraMap_mem_integers _) ?_
    split_ifs
    · exact pow_mem hX_int (q - 1)
    · exact zero_mem _
  have hy0 : aeval y ψ = 0 := by
    rw [hψ_eq]
    simp [algebraMap_ratFuncAlgebraOfTranscendental_X, h.equation]
  have hqR : (q : RatFunc K) = 0 := by
    rw [← map_natCast (algebraMap K (RatFunc K)), hchar, map_zero]
  have hderiv : derivative ψ = 1 := by
    rw [hψ_eq, derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_C,
      hqR, C_0, zero_mul, zero_add, sub_zero]
  exact Place.differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one K (RatFunc K)
    hgen hψ_monic hcoeff hy0 (by rw [hderiv, map_one, map_one])

/-- **Divisor of $dx$ on $\mathcal{X} : y^q + y = x^{q - 1}$**: when $q \ge 2$ and $(q : K) = 0$,
the Weil differential $dx = \mathrm{weilDifferentialOfSeparating}\,(h.\mathrm{isFunctionField}\,hq)
\,h.\mathrm{transcendental\_x}$ has divisor $(dx) = (q^2 - 3q) P_\infty$. -/
theorem weilDifferentialDivisor_dx (hq : 2 ≤ q) (hchar : (q : K) = 0) :
    let _ := h.isSeparable_adjoin_x hq hchar
    weilDifferentialDivisor (h.isFunctionField hq) (h.isIntegrallyClosedIn hq)
      (weilDifferentialOfSeparating (h.isFunctionField hq) h.transcendental_x).2
      (by simpa using
        weilDifferentialOfSeparating_ne_zero (h.isFunctionField hq) h.transcendental_x) =
      ((q : ℤ) ^ 2 - 3 * q) • WeilDivisor.ofPoint (h.inftyPlace hq) := by
  let _ := h.isSeparable_adjoin_x hq hchar
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_x
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  let _ := isFunctionField_iff_functionField.mp (h.isFunctionField hq)
  let _ := isSeparable_ratFuncAlgebraOfTranscendental h.transcendental_x
  set W := weilDifferentialDivisor (h.isFunctionField hq) (h.isIntegrallyClosedIn hq)
    (weilDifferentialOfSeparating (h.isFunctionField hq) h.transcendental_x).2
    (by simpa using
      weilDifferentialOfSeparating_ne_zero (h.isFunctionField hq) h.transcendental_x)
  have hW_eq : W = (-2 : ℤ) • Divisor.poles (h.isFunctionField hq)
      (Units.mk0 x h.transcendental_x.ne_zero) +
      Divisor.different K F (IsFunctionField.ratFunc K) :=
    weilDifferentialDivisor_weilDifferentialOfSeparating (h.isFunctionField hq)
      (h.isIntegrallyClosedIn hq) h.transcendental_x
  have hW_outside : ∀ Q : Place K F, Q ≠ h.inftyPlace hq → W.coeff Q = 0 := fun Q hQ ↦ by
    rw [hW_eq, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, h.poles_x hq,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, mul_zero, zero_add,
      Divisor.coeff_different, h.differentExponent_ratFunc_eq_zero_of_ne_inftyPlace hq hchar hQ,
      Nat.cast_zero]
  have hW_single : W = W.coeff (h.inftyPlace hq) • WeilDivisor.ofPoint (h.inftyPlace hq) := by
    ext Q
    rcases eq_or_ne Q (h.inftyPlace hq) with rfl | hQ
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
    · rw [hW_outside Q hQ, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero]
  have hdeg : Divisor.degree W = (q : ℤ) ^ 2 - 3 * q := by
    rw [degree_weilDifferentialDivisor, h.two_mul_genus_sub_two_eq hq hchar]
  have hdeg' := congrArg Divisor.degree hW_single
  rw [hdeg, Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
    Nat.cast_one, mul_one] at hdeg'
  rwa [← hdeg'] at hW_single


end IsSubHermitianCoordinates

/-! ### Part 2: Weierstrass semigroup counting function $T(r)$ and monomial basis -/

/-- The pole order $iq + j(q - 1)$ at $P_\infty$ of the monomial $x^i y^j$. -/
def poleWeight (q : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 * q + p.2 * (q - 1)

/-- Definitional formula for `poleWeight`. -/
@[simp, grind =]
theorem poleWeight_def (q : ℕ) (p : ℕ × ℕ) :
    poleWeight q p = p.1 * q + p.2 * (q - 1) := (rfl)

/-- For $q \ge 2$, the pole-weight map $(i, j) \mapsto iq + j(q - 1)$ is injective on pairs with
$0 \le j < q$. -/
theorem poleWeight_injective_of_lt {q : ℕ} (hq : 2 ≤ q) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.2 < q) (hp₂ : p₂.2 < q) (heq : poleWeight q p₁ = poleWeight q p₂) :
    p₁ = p₂ := by
  have heqZ : ((p₁.1 : ℤ) - p₂.1) * (q : ℤ) = ((p₂.2 : ℤ) - p₁.2) * ((q - 1 : ℕ) : ℤ) := by
    have hZ : ((poleWeight q p₁ : ℕ) : ℤ) = ((poleWeight q p₂ : ℕ) : ℤ) := by rw [heq]
    simp only [poleWeight_def, Nat.cast_add, Nat.cast_mul] at hZ; linarith
  have hcop : IsCoprime (q : ℤ) ((q - 1 : ℕ) : ℤ) := ⟨1, -1, by omega⟩
  have hdvd : (q : ℤ) ∣ (p₂.2 : ℤ) - p₁.2 :=
    hcop.dvd_of_dvd_mul_right ⟨(p₁.1 : ℤ) - p₂.1, by linarith⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by nlinarith
  have hj : p₁.2 = p₂.2 := by rw [hk0, mul_zero] at hk; omega
  have hi : p₁.1 = p₂.1 := by
    rw [poleWeight_def, poleWeight_def, hj] at heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel heq)
  exact Prod.ext hi hj

/-- The finite set of monomial exponent pairs
$\{(i, j) \in \mathbb{N}^2 : 0 \le j \le q - 1,\; iq + j(q - 1) \le r\}$ indexing the monomial
basis of $\mathcal{L}(r P_\infty)$. -/
def monomialPairs (q : ℕ) (r : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range (r.toNat + 1) ×ˢ Finset.range q).filter
    fun p ↦ ((poleWeight q p : ℕ) : ℤ) ≤ r

/-- For $q \ge 1$, a pair $(i, j)$ belongs to `monomialPairs q r` if and only if $j < q$ and
$(iq + j(q - 1) : \mathbb{Z}) \le r$. -/
@[simp, grind =]
theorem mem_monomialPairs_iff {q : ℕ} (hq : 1 ≤ q) {r : ℤ} {p : ℕ × ℕ} :
    p ∈ monomialPairs q r ↔ p.2 < q ∧ ((poleWeight q p : ℕ) : ℤ) ≤ r := by
  rw [monomialPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun ⟨hj, hle⟩ ↦ ⟨⟨?_, hj⟩, hle⟩⟩
  have h1 : p.1 ≤ poleWeight q p := by
    rw [poleWeight_def]
    calc p.1 = p.1 * 1 := (Nat.mul_one _).symm
      _ ≤ p.1 * q := Nat.mul_le_mul_left p.1 hq
      _ ≤ p.1 * q + p.2 * (q - 1) := Nat.le_add_right _ _
  omega

/-- Monotonicity of `monomialPairs q` in $r$. -/
theorem monomialPairs_mono {q : ℕ} (hq : 1 ≤ q) {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) :
    monomialPairs q r₁ ⊆ monomialPairs q r₂ := by
  intro p hp; rw [mem_monomialPairs_iff hq] at hp ⊢; exact ⟨hp.1, hp.2.trans hr⟩

/-- For $r < 0$, `monomialPairs q r` is empty. -/
@[simp]
theorem monomialPairs_eq_empty_of_neg {q : ℕ} {r : ℤ} (hr : r < 0) :
    monomialPairs q r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  rw [monomialPairs, Finset.mem_filter] at hp; omega

/-- The Weierstrass semigroup counting function
$T(r) := \#\{(i, j) \in \mathbb{N}^2 : 0 \le j \le q - 1,\; iq + j(q - 1) \le r\}$. -/
def semigroupCount (q : ℕ) (r : ℤ) : ℕ :=
  (monomialPairs q r).card

/-- Definitional formula for `semigroupCount`. -/
theorem semigroupCount_def (q : ℕ) (r : ℤ) :
    semigroupCount q r = (monomialPairs q r).card := (rfl)

/-- For $r < 0$, $T(r) = 0$. -/
@[simp]
theorem semigroupCount_eq_zero_of_neg {q : ℕ} {r : ℤ} (hr : r < 0) :
    semigroupCount q r = 0 := by
  rw [semigroupCount_def, monomialPairs_eq_empty_of_neg hr, Finset.card_empty]

/-- For $q \ge 1$, `monomialPairs q 0 = {(0, 0)}`. -/
theorem monomialPairs_zero {q : ℕ} (hq : 1 ≤ q) :
    monomialPairs q 0 = {(0, 0)} := by
  ext ⟨i, j⟩
  simp only [mem_monomialPairs_iff hq, Finset.mem_singleton, Prod.mk.injEq, poleWeight_def]
  refine ⟨fun ⟨hj, hle⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · have h0 : i * q + j * (q - 1) = 0 := by omega
    have hi0 : i = 0 := by nlinarith
    have hj0 : j = 0 := by
      rcases eq_or_lt_of_le hq with rfl | hq2
      · omega
      · have : 0 < q - 1 := by omega
        nlinarith
    exact ⟨hi0, hj0⟩
  · subst hi; subst hj; exact ⟨hq, by simp⟩

/-- For $q \ge 1$, $T(0) = 1$. -/
@[simp]
theorem semigroupCount_zero {q : ℕ} (hq : 1 ≤ q) :
    semigroupCount q 0 = 1 := by
  rw [semigroupCount_def, monomialPairs_zero hq, Finset.card_singleton]

/-- Monotonicity of $T(r)$ in $r$. -/
theorem semigroupCount_mono {q : ℕ} (hq : 1 ≤ q) {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) :
    semigroupCount q r₁ ≤ semigroupCount q r₂ :=
  Finset.card_le_card (monomialPairs_mono hq hr)

private theorem sum_add_div_eq (q : ℕ) (hq : 0 < q) (M : ℕ) :
    ∑ j ∈ Finset.range q, ((M + j) / q) = M := by
  induction M with
  | zero =>
    refine Finset.sum_eq_zero fun j hj ↦ Nat.div_eq_of_lt ?_
    simpa using Finset.mem_range.mp hj
  | succ M ih =>
    have h1 := Finset.sum_range_succ' (fun k ↦ (M + k) / q) q
    simp only [Finset.sum_range_succ, ih, Nat.add_div_right M hq, Nat.add_zero] at h1
    have hcongr : ∑ j ∈ Finset.range q, ((M + 1 + j) / q) =
        ∑ k ∈ Finset.range q, ((M + (k + 1)) / q) :=
      Finset.sum_congr rfl fun j _ ↦ by ring_nf
    omega

private theorem mul_sub_one_le_add_of_le {q R j : ℕ} (hq : 2 ≤ q)
    (hR : (q - 1) * (q - 2) ≤ R + 1) (hj : j < q) :
    j * (q - 1) ≤ R + q := by
  have hjle : j ≤ q - 1 := by omega
  have hmul : j * (q - 1) ≤ (q - 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) hjle
  have hsq : (q - 1) * (q - 1) = (q - 1) * (q - 2) + (q - 1) := by
    have : 1 ≤ q := by omega
    zify [this, hq]; ring
  omega

/-- Fiber decomposition of `monomialPairs q (R : ℤ)` for $R + 1 \ge (q - 1)(q - 2)$. -/
private theorem monomialPairs_eq_biUnion_of_le {q R : ℕ} (hq : 2 ≤ q)
    (hR : (q - 1) * (q - 2) ≤ R + 1) :
    monomialPairs q (R : ℤ) =
      (Finset.range q).biUnion fun j ↦
        (Finset.range ((R + q - j * (q - 1)) / q)).map
          ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  ext ⟨i, j⟩
  rw [mem_monomialPairs_iff (by omega), Finset.mem_biUnion]
  simp only [Finset.mem_range, Finset.mem_map, poleWeight_def]
  refine ⟨fun ⟨hj, hle⟩ ↦ ⟨j, hj, i, ?_, rfl⟩, ?_⟩
  · have hleN : i * q + j * (q - 1) ≤ R := by exact_mod_cast hle
    have hj_bound := mul_sub_one_le_add_of_le hq hR hj
    have hmul : (i + 1) * q ≤ R + q - j * (q - 1) := by rw [Nat.add_mul, one_mul]; omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hmul; omega
  · rintro ⟨j', hj', i', hi', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨hj', ?_⟩
    have hj_bound := mul_sub_one_le_add_of_le hq hR hj'
    have hmul : (i' + 1) * q ≤ R + q - j' * (q - 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp (by omega)
    have hleN : i' * q + j' * (q - 1) ≤ R := by rw [Nat.add_mul, one_mul] at hmul; omega
    exact_mod_cast hleN

/-- Exact natural-number closed form for $T(R)$ when $R + 1 \ge (q - 1)(q - 2)$:
$T(R) = R + 1 - \frac{(q - 1)(q - 2)}{2}$. -/
theorem semigroupCount_natCast_eq_of_le {q R : ℕ} (hq : 2 ≤ q)
    (hR : (q - 1) * (q - 2) ≤ R + 1) :
    semigroupCount q (R : ℤ) = R + 1 - (q - 1) * (q - 2) / 2 := by
  rw [semigroupCount_def, monomialPairs_eq_biUnion_of_le hq hR, Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_range]
    have hsum_add :
        (∑ j ∈ Finset.range q, ((R + q - j * (q - 1)) / q)) + ∑ j ∈ Finset.range q, j =
        ∑ j ∈ Finset.range q, ((R + q + j) / q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_bound := mul_sub_one_le_add_of_le hq hR (Finset.mem_range.mp hj)
      have hdiv := Nat.add_mul_div_right (R + q - j * (q - 1)) j (by omega : 0 < q)
      have hq1 : 1 ≤ q := by omega
      have hnum : R + q - j * (q - 1) + j * q = R + q + j := by
        have : j * (q - 1) + j = j * q := by zify [hq1]; ring
        omega
      rw [hnum] at hdiv; exact hdiv.symm
    rw [sum_add_div_eq q (by omega) (R + q), Finset.sum_range_id] at hsum_add
    have htri : q * (q - 1) / 2 = (q - 1) * (q - 2) / 2 + (q - 1) := by
      have h1 : q * (q - 1) = (q - 1) * (q - 2) + 2 * (q - 1) := by
        have : 1 ≤ q := by omega
        zify [this, hq]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    omega
  · intro j₁ _ j₂ _ hjne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂; simp only [Finset.mem_map] at hp₁ hp₂
    obtain ⟨i₁, _, rfl⟩ := hp₁; obtain ⟨i₂, _, heq⟩ := hp₂
    exact hjne (Prod.mk.inj heq).2.symm

/-- For every integer $r > q^2 - 3q$, the Weierstrass semigroup counting function satisfies
$(T(r) : \mathbb{Z}) = r - \frac{(q - 1)(q - 2)}{2} + 1$. -/
theorem semigroupCount_eq_of_gt {q : ℕ} (hq : 2 ≤ q) {r : ℤ} (hr : (q : ℤ) ^ 2 - 3 * q < r) :
    (semigroupCount q r : ℤ) = r - ((q - 1) * (q - 2) / 2 : ℕ) + 1 := by
  rcases lt_or_ge r 0 with hrneg | hr0
  · have hq2 : q = 2 := by nlinarith
    have hr1 : r = -1 := by subst hq2; omega
    subst hq2; subst hr1; decide
  · have hrN : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hbound : (q - 1) * (q - 2) ≤ r.toNat + 1 := by
      have hZ : (((q - 1) * (q - 2) : ℕ) : ℤ) ≤ r + 1 := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)]
        push_cast; linarith
      omega
    have hcnt := semigroupCount_natCast_eq_of_le hq hbound; rw [hrN] at hcnt; omega

/-- Strict triangle inequality for a nonempty finite sum of elements with pairwise distinct orders
at a place $P$: the sum is nonzero and its order at $P$ equals the minimum of the summands'
orders. -/
private theorem ord_sum_eq_inf'_of_injOn {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (P : Place K F) {S : Finset ι} (hS : S.Nonempty) {z : ι → F} (hz0 : ∀ i ∈ S, z i ≠ 0)
    (hinj : Set.InjOn (fun i ↦ P.ord (z i)) S) :
    ∑ i ∈ S, z i ≠ 0 ∧ P.ord (∑ i ∈ S, z i) = S.inf' hS (fun i ↦ P.ord (z i)) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simp [hz0 a (Finset.mem_singleton_self a)]
  | cons a S ha hS ih =>
    have hzS : ∀ i ∈ S, z i ≠ 0 := fun i hi ↦ hz0 i (Finset.mem_cons_of_mem hi)
    have hinjS : Set.InjOn (fun i ↦ P.ord (z i)) S :=
      hinj.mono (fun i hi ↦ Finset.mem_cons_of_mem hi)
    obtain ⟨hsum0, hordS⟩ := ih hzS hinjS
    have hza0 : z a ≠ 0 := hz0 a (Finset.mem_cons_self a S)
    obtain ⟨b, hbS, hbinf⟩ := Finset.exists_mem_eq_inf' hS (fun i ↦ P.ord (z i))
    have hab : a ≠ b := fun h ↦ ha (h ▸ hbS)
    have hord_ne : P.ord (z a) ≠ P.ord (∑ i ∈ S, z i) := by
      rw [hordS, hbinf]; intro heq
      exact hab (hinj (Finset.mem_cons_self a S) (Finset.mem_cons_of_mem hbS) heq)
    have hadd0 : z a + ∑ i ∈ S, z i ≠ 0 := fun h0 ↦
      hord_ne (by rw [eq_neg_of_add_eq_zero_left h0, P.ord_neg])
    rw [Finset.sum_cons, Finset.inf'_cons hS]
    exact ⟨hadd0, by rw [P.ord_add_eq_min_of_ord_ne hza0 hsum0 hord_ne, hordS]⟩

namespace IsSubHermitianCoordinates
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {q : ℕ} {x y : F} (h : IsSubHermitianCoordinates K q x y)
include h

/-- Every monomial $x^i y^j$ is nonzero on $\mathcal{X}$. -/
theorem pow_x_mul_pow_y_ne_zero (hq : 2 ≤ q) (i j : ℕ) : x ^ i * y ^ j ≠ 0 :=
  mul_ne_zero (pow_ne_zero i h.transcendental_x.ne_zero)
    (pow_ne_zero j (h.transcendental_y hq).ne_zero)

/-- Exact order of $x^i y^j$ at $P_\infty$:
$\mathrm{ord}_{P_\infty}(x^i y^j) = -(iq + j(q - 1))$. -/
@[simp, grind =]
theorem ord_inftyPlace_pow_x_mul_pow_y (hq : 2 ≤ q) (i j : ℕ) :
    (h.inftyPlace hq).ord (x ^ i * y ^ j) = -((poleWeight q (i, j) : ℕ) : ℤ) := by
  rw [(h.inftyPlace hq).ord_mul (pow_ne_zero i h.transcendental_x.ne_zero)
      (pow_ne_zero j (h.transcendental_y hq).ne_zero),
    (h.inftyPlace hq).ord_pow, (h.inftyPlace hq).ord_pow,
    h.ord_inftyPlace_x hq, h.ord_inftyPlace_y hq, poleWeight_def]
  push_cast; ring

/-- Outside $P_\infty$, every monomial $x^i y^j$ is regular ($\mathrm{ord}_Q(x^i y^j) \ge 0$). -/
theorem ord_pow_x_mul_pow_y_nonneg_of_ne_inftyPlace (hq : 2 ≤ q) {Q : Place K F}
    (hQ : Q ≠ h.inftyPlace hq) (i j : ℕ) :
    0 ≤ Q.ord (x ^ i * y ^ j) := by
  rw [Q.ord_mul (pow_ne_zero i h.transcendental_x.ne_zero)
      (pow_ne_zero j (h.transcendental_y hq).ne_zero), Q.ord_pow, Q.ord_pow]
  have hx := h.ord_x_nonneg_of_ne_inftyPlace hq hQ
  have hy := h.ord_y_nonneg_of_ne_inftyPlace hq hQ; positivity

/-- A monomial $x^i y^j$ belongs to $\mathcal{L}(R P_\infty)$ if and only if
$iq + j(q - 1) \le R$. -/
theorem pow_x_mul_pow_y_mem_riemannRochSpace_iff (hq : 2 ≤ q) (R : ℤ) (i j : ℕ) :
    x ^ i * y ^ j ∈ riemannRochSpace (R • WeilDivisor.ofPoint (h.inftyPlace hq)) ↔
      ((poleWeight q (i, j) : ℕ) : ℤ) ≤ R := by
  rw [mem_riemannRochSpace_iff_neg_le_ord (h.pow_x_mul_pow_y_ne_zero hq i j)]
  refine ⟨fun hmem ↦ ?_, fun hle Q ↦ ?_⟩
  · have hP := hmem (h.inftyPlace hq)
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
      h.ord_inftyPlace_pow_x_mul_pow_y hq] at hP; omega
  · rcases eq_or_ne Q (h.inftyPlace hq) with rfl | hQ
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        h.ord_inftyPlace_pow_x_mul_pow_y hq]; omega
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, neg_zero]
      exact h.ord_pow_x_mul_pow_y_nonneg_of_ne_inftyPlace hq hQ i j

/-- For any finite set $T$ of pairs $(i, j)$ with $j < q$ and coefficients $c : \mathbb{N} \times
\mathbb{N} \to K$, if $T' = \{p \in T : c_p \neq 0\}$ is nonempty, then
$\sum_{p \in T} c_p x^{p.1} y^{p.2}$ is nonzero and its order at $P_\infty$ equals
$\min_{p \in T'} -(p.1 \cdot q + p.2 \cdot (q - 1))$. -/
private theorem ord_inftyPlace_sum_monomial_eq_inf' [DecidableEq K] (hq : 2 ≤ q)
    {T : Finset (ℕ × ℕ)} (hT : ∀ p ∈ T, p.2 < q) {c : ℕ × ℕ → K}
    (hT' : (T.filter fun p ↦ c p ≠ 0).Nonempty) :
    (∑ p ∈ T, c p • (x ^ p.1 * y ^ p.2)) ≠ 0 ∧
      (h.inftyPlace hq).ord (∑ p ∈ T, c p • (x ^ p.1 * y ^ p.2)) =
        (T.filter fun p ↦ c p ≠ 0).inf' hT' (fun p ↦ -((poleWeight q p : ℕ) : ℤ)) := by
  have hsum_eq : ∑ p ∈ T, c p • (x ^ p.1 * y ^ p.2) =
      ∑ p ∈ T.filter (fun p ↦ c p ≠ 0), c p • (x ^ p.1 * y ^ p.2) := by
    refine (Finset.sum_subset (Finset.filter_subset (fun p ↦ c p ≠ 0) T) fun p hp hnot ↦ ?_).symm
    rw [Finset.mem_filter, not_and, not_not] at hnot; rw [hnot hp, zero_smul]
  have hz0 : ∀ p ∈ T.filter (fun p ↦ c p ≠ 0), c p • (x ^ p.1 * y ^ p.2) ≠ 0 := fun p hp ↦
    smul_ne_zero (Finset.mem_filter.mp hp).2 (h.pow_x_mul_pow_y_ne_zero hq p.1 p.2)
  have hord_term : ∀ p ∈ T.filter (fun p ↦ c p ≠ 0),
      (h.inftyPlace hq).ord (c p • (x ^ p.1 * y ^ p.2)) = -((poleWeight q p : ℕ) : ℤ) := by
    intro p hp; have hc : c p ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [Algebra.smul_def,
      (h.inftyPlace hq).ord_mul ((map_ne_zero (algebraMap K F)).mpr hc)
        (h.pow_x_mul_pow_y_ne_zero hq p.1 p.2),
      (h.inftyPlace hq).ord_algebraMap, zero_add, h.ord_inftyPlace_pow_x_mul_pow_y hq]
  have hinj : Set.InjOn (fun p ↦ (h.inftyPlace hq).ord (c p • (x ^ p.1 * y ^ p.2)))
      (T.filter fun p ↦ c p ≠ 0) := by
    intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
    rw [hord_term p₁ hp₁, hord_term p₂ hp₂, neg_inj, Nat.cast_inj] at heq
    exact poleWeight_injective_of_lt hq
      (hT p₁ (Finset.mem_filter.mp hp₁).1) (hT p₂ (Finset.mem_filter.mp hp₂).1) heq
  rw [hsum_eq]
  obtain ⟨hne0, hord⟩ := ord_sum_eq_inf'_of_injOn (h.inftyPlace hq) hT' hz0 hinj
  exact ⟨hne0, hord.trans (Finset.inf'_congr hT' rfl fun p hp ↦ hord_term p hp)⟩

/-- The monomials $x^i y^j$ indexed by `monomialPairs q R` inside
`riemannRochSpace (R • WeilDivisor.ofPoint (h.inftyPlace hq))`. -/
noncomputable def riemannRochMonomialFamily (hq : 2 ≤ q) (R : ℤ)
    (p : monomialPairs q R) :
    riemannRochSpace (R • WeilDivisor.ofPoint (h.inftyPlace hq)) :=
  ⟨x ^ p.1.1 * y ^ p.1.2,
    (h.pow_x_mul_pow_y_mem_riemannRochSpace_iff hq R p.1.1 p.1.2).mpr
      ((mem_monomialPairs_iff (by omega)).mp p.2).2⟩

/-- Coercion of `riemannRochMonomialFamily` to $F$. -/
@[simp, grind =]
theorem coe_riemannRochMonomialFamily (hq : 2 ≤ q) (R : ℤ) (p : monomialPairs q R) :
    (h.riemannRochMonomialFamily hq R p : F) = x ^ p.1.1 * y ^ p.1.2 := (rfl)

/-- The monomial family `{x^i y^j : (i, j) ∈ monomialPairs q R}` is $K$-linearly independent in
$\mathcal{L}(R P_\infty)$. -/
theorem linearIndependent_riemannRochMonomialFamily (hq : 2 ≤ q) (R : ℤ) :
    LinearIndependent K (h.riemannRochMonomialFamily hq R) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg p; by_contra hgp
  let c : ℕ × ℕ → K := fun u ↦ if hu : u ∈ monomialPairs q R then g ⟨u, hu⟩ else 0
  have hsum : ∑ u ∈ monomialPairs q R, c u • (x ^ u.1 * y ^ u.2) = 0 := by
    have hgF : ((∑ i : monomialPairs q R, g i • h.riemannRochMonomialFamily hq R i :
        riemannRochSpace (R • WeilDivisor.ofPoint (h.inftyPlace hq))) : F) = 0 :=
      congrArg Subtype.val hg
    rw [Submodule.coe_sum] at hgF
    rw [← Finset.sum_attach (monomialPairs q R)]
    exact (Finset.sum_congr rfl fun u _ ↦ by simp [c, u.2]).trans hgF
  have hne : ((monomialPairs q R).filter fun u ↦ c u ≠ 0).Nonempty :=
    ⟨p.1, Finset.mem_filter.mpr ⟨p.2, by simpa [c, p.2] using hgp⟩⟩
  have hT : ∀ u ∈ monomialPairs q R, u.2 < q :=
    fun u hu ↦ ((mem_monomialPairs_iff (by omega)).mp hu).1
  exact (h.ord_inftyPlace_sum_monomial_eq_inf' hq hT hne).1 hsum

/-- Lower bound $\dim_K \mathcal{L}(R P_\infty) \ge T(R)$ over any base field $K$. -/
theorem semigroupCount_le_dim_zsmul_inftyPlace (hq : 2 ≤ q) (R : ℤ) :
    semigroupCount q R ≤ Divisor.dim (R • WeilDivisor.ofPoint (h.inftyPlace hq)) := by
  have := finiteDimensional_riemannRochSpace (h.isFunctionField hq)
    (R • WeilDivisor.ofPoint (h.inftyPlace hq))
  rw [Divisor.dim_def, semigroupCount_def, ← Fintype.card_coe]
  exact (h.linearIndependent_riemannRochMonomialFamily hq R).fintype_card_le_finrank

/-- In high degree $R > q^2 - 3q$ with $(q : K) = 0$, $\dim_K \mathcal{L}(R P_\infty) = T(R)$. -/
private theorem dim_zsmul_inftyPlace_of_gt (hq : 2 ≤ q) (hchar : (q : K) = 0) {R : ℤ}
    (hR : (q : ℤ) ^ 2 - 3 * q < R) :
    Divisor.dim (R • WeilDivisor.ofPoint (h.inftyPlace hq)) = semigroupCount q R := by
  have hF := h.isFunctionField hq; have hex := h.isIntegrallyClosedIn hq
  have h2g := h.two_mul_genus_sub_two_eq hq hchar
  have hdeg : Divisor.degree (R • WeilDivisor.ofPoint (h.inftyPlace hq)) = R := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
      Nat.cast_one, mul_one]
  have hhigh : 2 * (genus K F : ℤ) - 1 ≤
      Divisor.degree (R • WeilDivisor.ofPoint (h.inftyPlace hq)) := by rw [hdeg]; omega
  have hdim :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hhigh
  rw [hdeg, h.genus_eq hq hchar] at hdim
  have hcnt := semigroupCount_eq_of_gt hq hR; omega

/-- **Span of the monomials**: for every $R \in \mathbb{Z}$, the monomials
$\{x^i y^j : (i, j) \in \mathrm{monomialPairs}\,q\,R\}$ span $\mathcal{L}(R P_\infty)$. -/
theorem span_riemannRochMonomialFamily_eq_top (hq : 2 ≤ q) (hchar : (q : K) = 0) (R : ℤ) :
    Submodule.span K (Set.range (h.riemannRochMonomialFamily hq R)) = ⊤ := by
  classical
  have hF := h.isFunctionField hq; set Pinf := h.inftyPlace hq
  let R' : ℤ := max R (((q - 1) * (q - 2) : ℕ) : ℤ)
  have hRR' : R ≤ R' := le_max_left _ _
  have hR'gt : (q : ℤ) ^ 2 - 3 * q < R' := by
    have h1 : (((q - 1) * (q - 2) : ℕ) : ℤ) ≤ R' := le_max_right _ _
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] at h1
    push_cast at h1; linarith
  have := finiteDimensional_riemannRochSpace hF (R' • WeilDivisor.ofPoint Pinf)
  have htopR' : Submodule.span K (Set.range (h.riemannRochMonomialFamily hq R')) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card (h.linearIndependent_riemannRochMonomialFamily hq R'),
      Fintype.card_coe, ← semigroupCount_def, ← Divisor.dim_def,
      h.dim_zsmul_inftyPlace_of_gt hq hchar hR'gt]
  let bR' : Module.Basis (monomialPairs q R') K
      (riemannRochSpace (R' • WeilDivisor.ofPoint Pinf)) :=
    Module.Basis.mk (h.linearIndependent_riemannRochMonomialFamily hq R') (by rw [htopR'])
  rw [eq_top_iff]; intro f _
  have hfR' : f.1 ∈ riemannRochSpace (R' • WeilDivisor.ofPoint Pinf) :=
    riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg Pinf) hRR') f.2
  set f' : riemannRochSpace (R' • WeilDivisor.ofPoint Pinf) := ⟨f.1, hfR'⟩
  have hrepr := bR'.sum_repr f'
  let c : ℕ × ℕ → K := fun u ↦ if hu : u ∈ monomialPairs q R' then bR'.repr f' ⟨u, hu⟩ else 0
  have hf_eq : f.1 = ∑ u ∈ monomialPairs q R', c u • (x ^ u.1 * y ^ u.2) := by
    have hval := congrArg Subtype.val hrepr.symm
    rw [Submodule.coe_sum] at hval; rw [hval, ← Finset.sum_attach (monomialPairs q R')]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [bR', c, u.2]
  have hsub : monomialPairs q R ⊆ monomialPairs q R' := monomialPairs_mono (by omega) hRR'
  let S := monomialPairs q R' \ monomialPairs q R
  have hsplit : ∑ u ∈ monomialPairs q R', c u • (x ^ u.1 * y ^ u.2) =
      (∑ u ∈ monomialPairs q R, c u • (x ^ u.1 * y ^ u.2)) +
        ∑ u ∈ S, c u • (x ^ u.1 * y ^ u.2) := by rw [← Finset.sum_sdiff hsub, add_comm]
  set f₁ : riemannRochSpace (R • WeilDivisor.ofPoint Pinf) :=
    ∑ u : monomialPairs q R, c u.1 • h.riemannRochMonomialFamily hq R u
  have hf₁_mem : f₁ ∈ Submodule.span K (Set.range (h.riemannRochMonomialFamily hq R)) :=
    Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have hf₁_val : f₁.1 = ∑ u ∈ monomialPairs q R, c u • (x ^ u.1 * y ^ u.2) := by
    change ((∑ u : monomialPairs q R, c u.1 • h.riemannRochMonomialFamily hq R u :
      riemannRochSpace (R • WeilDivisor.ofPoint Pinf)) : F) = _
    rw [Submodule.coe_sum, ← Finset.sum_attach (monomialPairs q R)]
    exact Finset.sum_congr rfl fun u _ ↦ by simp
  have hS_zero : ∑ u ∈ S, c u • (x ^ u.1 * y ^ u.2) = 0 := by
    by_contra hSne0
    have hSne : (S.filter fun u ↦ c u ≠ 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hSne0
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      by_cases hcu : c u = 0
      · rw [hcu, zero_smul]
      · exact absurd (Finset.mem_filter.mpr ⟨hu, hcu⟩) (by rw [hemp]; simp)
    have hST : ∀ u ∈ S, u.2 < q := fun u hu ↦
      ((mem_monomialPairs_iff (by omega)).mp (Finset.mem_sdiff.mp hu).1).1
    obtain ⟨_, hordS⟩ := h.ord_inftyPlace_sum_monomial_eq_inf' hq hST hSne
    obtain ⟨u₀, hu₀, hinf⟩ := Finset.exists_mem_eq_inf' hSne
      (fun u ↦ -((poleWeight q u : ℕ) : ℤ))
    have hu₀S : u₀ ∈ S := (Finset.mem_filter.mp hu₀).1
    have hu₀_gt : R < ((poleWeight q u₀ : ℕ) : ℤ) := by
      have hnot : u₀ ∉ monomialPairs q R := (Finset.mem_sdiff.mp hu₀S).2
      rw [mem_monomialPairs_iff (by omega), not_and] at hnot
      have := hnot (hST u₀ hu₀S); omega
    have hf₂_mem : (f - f₁).1 ∈ riemannRochSpace (R • WeilDivisor.ofPoint Pinf) := (f - f₁).2
    have hf₂_eq : (f - f₁).1 = ∑ u ∈ S, c u • (x ^ u.1 * y ^ u.2) := by
      change f.1 - f₁.1 = _; rw [hf_eq, hsplit, hf₁_val, add_sub_cancel_left]
    rw [hf₂_eq] at hf₂_mem
    have hge := (mem_riemannRochSpace_iff_neg_le_ord hSne0).mp hf₂_mem Pinf
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one, hordS, hinf] at hge
    omega
  have hff₁ : f = f₁ := Subtype.ext (by rw [hf_eq, hsplit, hS_zero, add_zero, hf₁_val])
  rw [hff₁]; exact hf₁_mem

/-- **Monomial basis of $\mathcal{L}(R P_\infty)$**: for any $R \in \mathbb{Z}$, the monomials
$\{x^i y^j : i \ge 0,\; 0 \le j \le q - 1,\; iq + j(q - 1) \le R\}$ form a $K$-basis of
$\mathcal{L}(R P_\infty)$. -/
noncomputable def riemannRochMonomialBasis (hq : 2 ≤ q) (hchar : (q : K) = 0) (R : ℤ) :
    Module.Basis (monomialPairs q R) K
      (riemannRochSpace (R • WeilDivisor.ofPoint (h.inftyPlace hq))) :=
  Module.Basis.mk (h.linearIndependent_riemannRochMonomialFamily hq R)
    (by rw [h.span_riemannRochMonomialFamily_eq_top hq hchar R])

/-- `riemannRochMonomialBasis` evaluates at $p = (i, j) \in \mathrm{monomialPairs}\,q\,R$ to
$x^i y^j$. -/
@[simp, grind =]
theorem coe_riemannRochMonomialBasis_apply (hq : 2 ≤ q) (hchar : (q : K) = 0) (R : ℤ)
    (p : monomialPairs q R) :
    ((h.riemannRochMonomialBasis hq hchar R p :
      riemannRochSpace (R • WeilDivisor.ofPoint (h.inftyPlace hq))) : F) =
      x ^ p.1.1 * y ^ p.1.2 := by simp [riemannRochMonomialBasis]

/-- **Riemann–Roch dimension at $P_\infty$**: for every $R \in \mathbb{Z}$,
$\dim_K \mathcal{L}(R P_\infty) = T(R)$. -/
theorem dim_zsmul_inftyPlace (hq : 2 ≤ q) (hchar : (q : K) = 0) (R : ℤ) :
    Divisor.dim (R • WeilDivisor.ofPoint (h.inftyPlace hq)) = semigroupCount q R := by
  rw [Divisor.dim_def, Module.finrank_eq_card_basis (h.riemannRochMonomialBasis hq hchar R),
    Fintype.card_coe, semigroupCount_def]

/-- Specialization of `dim_zsmul_inftyPlace` to $G = r(q^2 - q + 1)P_\infty$:
$\dim_K \mathcal{L}(r(q^2 - q + 1)P_\infty) = T(r(q^2 - q + 1))$. -/
theorem dim_mul_degreeFactor_inftyPlace (hq : 2 ≤ q) (hchar : (q : K) = 0) (r : ℤ) :
    Divisor.dim ((r * ((q : ℤ) ^ 2 - q + 1)) • WeilDivisor.ofPoint (h.inftyPlace hq)) =
      semigroupCount q (r * ((q : ℤ) ^ 2 - q + 1)) :=
  h.dim_zsmul_inftyPlace hq hchar (r * ((q : ℤ) ^ 2 - q + 1))

end IsSubHermitianCoordinates

/-- Concrete discrepancy witness at $q = 3, r = 7$: $T(49) = 49 \neq 7 = T(7)$. -/
theorem semigroupCount_three_forty_nine_ne_seven :
    semigroupCount 3 (7 * ((3 : ℤ) ^ 2 - 3 + 1)) = 49 ∧
      semigroupCount 3 7 = 7 ∧
      semigroupCount 3 (7 * ((3 : ℤ) ^ 2 - 3 + 1)) ≠ semigroupCount 3 7 := by decide

/-- Genuine-carrier Riemann–Roch dimension discrepancy on $\mathcal{X} : y^3 + y = x^2$ at
$q = 3, r = 7$: for $G = 7(3^2 - 3 + 1)P_\infty = 49 P_\infty$, $\dim_K \mathcal{L}(G) = 49$,
which is strictly distinct from $T(7) = 7$. -/
theorem IsSubHermitianCoordinates.dim_mul_degreeFactor_inftyPlace_ne_semigroupCount_q3_r7
    {K F : Type*} [Field K] [Field F] [Algebra K F] {x y : F}
    (h : IsSubHermitianCoordinates K 3 x y) (hchar : (3 : K) = 0) :
    Divisor.dim ((7 * ((3 : ℤ) ^ 2 - 3 + 1)) • WeilDivisor.ofPoint (h.inftyPlace (by decide))) =
        49 ∧
      Divisor.dim ((7 * ((3 : ℤ) ^ 2 - 3 + 1)) • WeilDivisor.ofPoint (h.inftyPlace (by decide))) ≠
        semigroupCount 3 7 := by
  have hchar' : ((3 : ℕ) : K) = 0 := by simpa using hchar
  have h49 : Divisor.dim ((7 * ((3 : ℤ) ^ 2 - 3 + 1)) •
      WeilDivisor.ofPoint (h.inftyPlace (by decide))) = 49 :=
    (h.dim_mul_degreeFactor_inftyPlace (by decide) hchar' 7).trans
      semigroupCount_three_forty_nine_ne_seven.1
  exact ⟨h49, by rw [h49, semigroupCount_three_forty_nine_ne_seven.2.1]; decide⟩

/-! ### Part 3: Monomial equivalence under principal divisor shift -/

section MonomialEquivalence
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- If two divisors $G, G'$ both have coefficient $0$ at a place $Q$ and $G - G' = \mathrm{div}(u)$,
then $\mathrm{ord}_Q(u) = 0$. -/
theorem ord_eq_zero_of_sub_eq_principal (hF : IsFunctionField k F) {G G' : Divisor k F}
    {Q : Place k F} (hG : G.coeff Q = 0) (hG' : G'.coeff Q = 0) {u : Fˣ}
    (hu : G - G' = Divisor.principal hF u) :
    Q.ord (u : F) = 0 := by
  have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff Q) hu
  rw [WeilDivisor.coeff_sub, hG, hG', sub_zero, Divisor.coeff_principal] at hcoeff
  exact hcoeff.symm

/-- When $\mathrm{ord}_Q(u) = 0$ at a rational place $Q$, the function $u$ lies in $\mathcal{O}_Q$
and evaluates under `Q.evalAtRational` to a unit in $k^\times$. -/
noncomputable def evalUnitOfOrdEqZero {Q : Place k F} (hQ : Q.degree = 1) {u : Fˣ}
    (hu : Q.ord (u : F) = 0) : kˣ where
  val := Q.evalAtRational hQ ⟨(u : F), Q.mem_integers_iff_ord_nonneg.mpr (by omega)⟩
  inv := Q.evalAtRational hQ
    ⟨((u⁻¹ : Fˣ) : F), Q.mem_integers_iff_ord_nonneg.mpr (by
      rw [Units.val_inv_eq_inv_val, Q.ord_inv]; omega)⟩
  val_inv := by
    rw [← map_mul]
    have h1 : (⟨(u : F), Q.mem_integers_iff_ord_nonneg.mpr (by omega)⟩ : Q.integers) *
        ⟨((u⁻¹ : Fˣ) : F), Q.mem_integers_iff_ord_nonneg.mpr (by
          rw [Units.val_inv_eq_inv_val, Q.ord_inv]; omega)⟩ = 1 := by apply Subtype.ext; simp
    rw [h1, map_one]
  inv_val := by
    rw [← map_mul]
    have h1 : (⟨((u⁻¹ : Fˣ) : F), Q.mem_integers_iff_ord_nonneg.mpr (by
          rw [Units.val_inv_eq_inv_val, Q.ord_inv]; omega)⟩ : Q.integers) *
        ⟨(u : F), Q.mem_integers_iff_ord_nonneg.mpr (by omega)⟩ = 1 := by apply Subtype.ext; simp
    rw [h1, map_one]

/-- Coercion of `evalUnitOfOrdEqZero` to $k$. -/
@[simp, grind =]
theorem coe_evalUnitOfOrdEqZero {Q : Place k F} (hQ : Q.degree = 1) {u : Fˣ}
    (hu : Q.ord (u : F) = 0) :
    (evalUnitOfOrdEqZero hQ hu : k) =
      Q.evalAtRational hQ ⟨(u : F), Q.mem_integers_iff_ord_nonneg.mpr (by omega)⟩ := (rfl)

/-- **Monomial transformation of Goppa evaluation codes under a principal divisor shift**: if
$G - G' = \mathrm{div}(u)$ for some $u \in F^\times$ and both $G$ and $G'$ avoid the rational
evaluation places $P_i$, then multiplication by the coordinate units $u(P_i) \in k^\times$ maps
$C_{\mathcal{L}}(P, G)$ onto $C_{\mathcal{L}}(P, G')$. -/
theorem map_monomialEquiv_goppaEvalCode_of_sub_eq_principal (hF : IsFunctionField k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) {u : Fˣ}
    (hu : G - G' = Divisor.principal hF u) :
    (Divisor.goppaEvalCode hP hG).map
      (TauCeti.monomialEquiv
        (fun i ↦ evalUnitOfOrdEqZero (hP i)
          (ord_eq_zero_of_sub_eq_principal hF (hG i) (hG' i) hu))
        (Equiv.refl ι) : (ι → k) →ₗ[k] (ι → k)) =
      Divisor.goppaEvalCode hP hG' := by
  have hG'eq : G' = G - Divisor.principal hF u := by rw [← hu]; abel
  have hGG' : G' - Divisor.principal hF u⁻¹ = G := by rw [hG'eq, Divisor.principal_inv]; abel
  ext c; rw [Submodule.mem_map, Divisor.mem_goppaEvalCode_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Divisor.mem_goppaEvalCode_iff] at hw; obtain ⟨f, rfl⟩ := hw
    have huf_mem : (u : F) * f.1 ∈ riemannRochSpace G' := by
      rw [hG'eq]; exact mul_mem_riemannRochSpace_sub_principal hF u f.2
    refine ⟨⟨(u : F) * f.1, huf_mem⟩, funext fun i ↦ ?_⟩
    rw [Divisor.goppaEvalLinearMap_apply, LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply,
      Equiv.refl_symm, Equiv.refl_apply, coe_evalUnitOfOrdEqZero, Divisor.goppaEvalLinearMap_apply,
      ← map_mul]
    rfl
  · rintro ⟨g, rfl⟩
    have huinv_mem : ((u⁻¹ : Fˣ) : F) * g.1 ∈ riemannRochSpace G := by
      have h1 := mul_mem_riemannRochSpace_sub_principal hF u⁻¹ g.2; rwa [hGG'] at h1
    refine ⟨Divisor.goppaEvalLinearMap hP hG ⟨((u⁻¹ : Fˣ) : F) * g.1, huinv_mem⟩,
      Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨((u⁻¹ : Fˣ) : F) * g.1, huinv_mem⟩, rfl⟩,
      funext fun i ↦ ?_⟩
    rw [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
      coe_evalUnitOfOrdEqZero, Divisor.goppaEvalLinearMap_apply,
      Divisor.goppaEvalLinearMap_apply, ← map_mul]
    congr 1; apply Subtype.ext
    change (u : F) * (((u⁻¹ : Fˣ) : F) * g.1) = g.1
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- If $G - G' = \mathrm{div}(u)$ for some $u \in F^\times$, then the Goppa evaluation codes
$C_{\mathcal{L}}(P, G)$ and $C_{\mathcal{L}}(P, G')$ are monomially equivalent
(`TauCeti.IsMonomialEquivalent`). -/
theorem isMonomialEquivalent_goppaEvalCode_of_sub_eq_principal (hF : IsFunctionField k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) {u : Fˣ}
    (hu : G - G' = Divisor.principal hF u) :
    TauCeti.IsMonomialEquivalent (Divisor.goppaEvalCode hP hG)
      (Divisor.goppaEvalCode hP hG') := by
  rw [TauCeti.isMonomialEquivalent_iff]
  exact ⟨fun i ↦ evalUnitOfOrdEqZero (hP i) (ord_eq_zero_of_sub_eq_principal hF (hG i) (hG' i) hu),
    Equiv.refl ι, map_monomialEquiv_goppaEvalCode_of_sub_eq_principal hF hP hG hG' hu⟩

end MonomialEquivalence

namespace IsSubHermitianCoordinates
variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

section ConcreteMonomialEquivalence
variable {q : ℕ} {x y : F} (h : IsSubHermitianCoordinates K q x y)
include h

/-- Order of $x y^{q - 1} - 1$ at $P_\infty$:
$\mathrm{ord}_{P_\infty}(x y^{q - 1} - 1) = -(q^2 - q + 1)$. -/
theorem ord_inftyPlace_xyPow_sub_one (hq : 2 ≤ q) :
    (h.inftyPlace hq).ord (x * y ^ (q - 1) - 1) = -((q ^ 2 - q + 1 : ℕ) : ℤ) := by
  have hxy : x * y ^ (q - 1) = x ^ 1 * y ^ (q - 1) := by rw [pow_one]
  have hxy0 : x * y ^ (q - 1) ≠ 0 := by rw [hxy]; exact h.pow_x_mul_pow_y_ne_zero hq 1 (q - 1)
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hq_sq : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
  have hwt : poleWeight q (1, q - 1) = q ^ 2 - q + 1 := by
    rw [poleWeight_def, one_mul]
    have hq1 : 1 ≤ q := by omega
    zify [hq1, hq_sq]; ring
  have hord_xy : (h.inftyPlace hq).ord (x * y ^ (q - 1)) = -((q ^ 2 - q + 1 : ℕ) : ℤ) := by
    rw [hxy, h.ord_inftyPlace_pow_x_mul_pow_y hq, hwt]
  have hlt : (h.inftyPlace hq).ord (x * y ^ (q - 1)) < (h.inftyPlace hq).ord (-1 : F) := by
    rw [hord_xy, (h.inftyPlace hq).ord_neg, (h.inftyPlace hq).ord_one]
    omega
  rw [sub_eq_add_neg, (h.inftyPlace hq).ord_add_eq_min_of_ord_ne hxy0 hm1 hlt.ne,
    min_eq_left hlt.le, hord_xy]

/-- The rational function $x y^{q - 1} - 1$ on $\mathcal{X} : y^q + y = x^{q - 1}$ is nonzero. -/
theorem xyPow_sub_one_ne_zero (hq : 2 ≤ q) : x * y ^ (q - 1) - 1 ≠ 0 := by
  intro h0
  have hord := h.ord_inftyPlace_xyPow_sub_one hq
  rw [h0, (h.inftyPlace hq).ord_zero] at hord
  have : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
  omega

/-- The unit $t = x y^{q - 1} - 1 \in F^\times$ on $\mathcal{X} : y^q + y = x^{q - 1}$. -/
noncomputable def xyPowSubOneUnit (hq : 2 ≤ q) : Fˣ :=
  Units.mk0 (x * y ^ (q - 1) - 1) (h.xyPow_sub_one_ne_zero hq)

/-- Coercion of `xyPowSubOneUnit` to $F$. -/
@[simp, grind =]
theorem coe_xyPowSubOneUnit (hq : 2 ≤ q) :
    (h.xyPowSubOneUnit hq : F) = x * y ^ (q - 1) - 1 := (rfl)

/-- Outside $P_\infty$, $x y^{q - 1} - 1$ is regular ($\mathrm{ord}_Q(x y^{q - 1} - 1) \ge 0$). -/
theorem ord_xyPow_sub_one_nonneg_of_ne_inftyPlace (hq : 2 ≤ q) {Q : Place K F}
    (hQ : Q ≠ h.inftyPlace hq) :
    0 ≤ Q.ord (x * y ^ (q - 1) - 1) := by
  have hxQ : x ∈ Q.integers :=
    Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq hQ)
  have hyQ : y ∈ Q.integers :=
    Q.mem_integers_iff_ord_nonneg.mpr (h.ord_y_nonneg_of_ne_inftyPlace hq hQ)
  exact Q.mem_integers_iff_ord_nonneg.mp
    (sub_mem (mul_mem hxQ (pow_mem hyQ (q - 1))) Q.integers.one_mem)

/-- **Pole divisor of $t = x y^{q - 1} - 1$**:
$(x y^{q - 1} - 1)_\infty = (q^2 - q + 1) P_\infty$. -/
theorem poles_xyPowSubOneUnit (hq : 2 ≤ q) :
    Divisor.poles (h.isFunctionField hq) (h.xyPowSubOneUnit hq) =
      ((q : ℤ) ^ 2 - q + 1) • WeilDivisor.ofPoint (h.inftyPlace hq) := by
  have hq_sq : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
  have hcast : (((q ^ 2 - q + 1 : ℕ) : ℤ)) = (q : ℤ) ^ 2 - q + 1 := by zify [hq_sq]
  rw [← hcast]
  exact Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (h.isFunctionField hq)
    (by simp [h.ord_inftyPlace_xyPow_sub_one hq])
    (fun _ hQ ↦ by simp [h.ord_xyPow_sub_one_nonneg_of_ne_inftyPlace hq hQ])

/-- **Linear equivalence of $r (x y^{q - 1} - 1)_0$ and $r(q^2 - q + 1)P_\infty$**: on
$\mathcal{X} : y^q + y = x^{q - 1}$, for every $r \in \mathbb{Z}$,
$r (t)_0 - r(q^2 - q + 1)P_\infty = \mathrm{div}(t^r)$ where $t = x y^{q - 1} - 1$. -/
theorem zsmul_zeros_xyPowSubOneUnit_sub_zsmul_inftyPlace (hq : 2 ≤ q) (r : ℤ) :
    r • Divisor.zeros (h.isFunctionField hq) (h.xyPowSubOneUnit hq) -
        (r * ((q : ℤ) ^ 2 - q + 1)) • WeilDivisor.ofPoint (h.inftyPlace hq) =
      Divisor.principal (h.isFunctionField hq) ((h.xyPowSubOneUnit hq) ^ r) := by
  have hF := h.isFunctionField hq
  have hdiv : Divisor.zeros hF (h.xyPowSubOneUnit hq) - Divisor.poles hF (h.xyPowSubOneUnit hq) =
      Divisor.principal hF (h.xyPowSubOneUnit hq) := by
    ext Q
    rw [WeilDivisor.coeff_sub, Divisor.coeff_zeros, Divisor.coeff_poles, Divisor.coeff_principal]
    omega
  rw [Divisor.principal_zpow, ← hdiv, smul_sub, h.poles_xyPowSubOneUnit hq, mul_smul]

/-- Vanishing of $r (x y^{q - 1} - 1)_0$ at any place $Q \neq P_\infty$ where
$\mathrm{ord}_Q(x y^{q - 1} - 1) = 0$. -/
theorem coeff_zsmul_zeros_xyPowSubOneUnit_eq_zero (hq : 2 ≤ q) {Q : Place K F}
    (hQ : Q.ord (x * y ^ (q - 1) - 1) = 0) (r : ℤ) :
    (r • Divisor.zeros (h.isFunctionField hq) (h.xyPowSubOneUnit hq)).coeff Q = 0 := by
  rw [WeilDivisor.coeff_zsmul, Divisor.coeff_zeros, coe_xyPowSubOneUnit, hQ]
  simp

/-- **Unconditional monomial equivalence on $\mathcal{X} : y^q + y = x^{q - 1}$**: for the divisor
$G = r (x y^{q - 1} - 1)_0$ of degree $r(q^2 - q + 1)$ and any rational evaluation places $P_i$
away from $P_\infty$ and the zeros of $x y^{q - 1} - 1$, the evaluation code $C_{\mathcal{L}}(P, G)$
is monomially equivalent (`TauCeti.IsMonomialEquivalent`) to the one-point code
$C_{\mathcal{L}}(P, r(q^2 - q + 1)P_\infty)$. -/
theorem isMonomialEquivalent_goppaEvalCode_zeros_xyPowSubOneUnit (hq : 2 ≤ q)
    {P : ι → Place K F} (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hPzero : ∀ i, (P i).ord (x * y ^ (q - 1) - 1) = 0) (r : ℤ) :
    TauCeti.IsMonomialEquivalent
      (Divisor.goppaEvalCode hP
        (fun i ↦ h.coeff_zsmul_zeros_xyPowSubOneUnit_eq_zero hq (hPzero i) r))
      (Divisor.goppaEvalCode hP
        (h.coeff_zsmul_inftyPlace_eq_zero hq hPne (r * ((q : ℤ) ^ 2 - q + 1)))) :=
  isMonomialEquivalent_goppaEvalCode_of_sub_eq_principal (h.isFunctionField hq) hP
    (fun i ↦ h.coeff_zsmul_zeros_xyPowSubOneUnit_eq_zero hq (hPzero i) r)
    (h.coeff_zsmul_inftyPlace_eq_zero hq hPne (r * ((q : ℤ) ^ 2 - q + 1)))
    (h.zsmul_zeros_xyPowSubOneUnit_sub_zsmul_inftyPlace hq r)

end ConcreteMonomialEquivalence

section MonomialEquivalenceCounterexamples
variable {x y : F} (h : IsSubHermitianCoordinates K 3 x y)
include h

/-- **Degree obstruction on $\mathcal{X} : y^3 + y = x^2$ ($q = 3$)**: because
$|\mathcal{X}(\mathbb{F}_3)| = 4 \neq 7 = 3^2 - 3 + 1$, no divisor $G$ of degree $4r$ with
$r \neq 0$ can differ from $r(3^2 - 3 + 1)P_\infty = 7r P_\infty$ by a principal divisor
$\mathrm{div}(u)$. -/
theorem sub_zsmul_inftyPlace_ne_principal_of_degree_eq_four_mul {G : Divisor K F} {r : ℤ}
    (hdeg : Divisor.degree G = 4 * r) (hr : r ≠ 0) (u : Fˣ) :
    G - (r * ((3 : ℤ) ^ 2 - 3 + 1)) • WeilDivisor.ofPoint (h.inftyPlace (by decide)) ≠
      Divisor.principal (h.isFunctionField (by decide)) u := by
  intro heq
  have hdeg_eq := congrArg Divisor.degree heq
  rw [map_sub, hdeg, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    h.degree_inftyPlace (by decide), Nat.cast_one, mul_one,
    Divisor.degree_principal (h.isFunctionField (by decide))] at hdeg_eq
  omega

/-- **Genuine-carrier monomial-equivalence counterexample on $\mathcal{X} : y^3 + y = x^2$ at
$q = 3, r = 1$**: on $|\iota| = 27$ pairwise distinct rational evaluation places outside $P_\infty$,
every divisor $G$ of degree $4$ (such as $\sum_{P \in \mathcal{X}(\mathbb{F}_3)} P$) avoiding $P_i$
yields $\dim_K C_{\mathcal{L}}(P, G) = 4 \neq 7 = \dim_K C_{\mathcal{L}}(P, 7 P_\infty)$, so
$C_{\mathcal{L}}(P, G)$ is not monomially equivalent to $C_{\mathcal{L}}(P, 7 P_\infty)$. -/
theorem not_isMonomialEquivalent_goppaEvalCode_of_degree_four_q3 [Fintype ι] (hchar : (3 : K) = 0)
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace (by decide)) (hcard : Fintype.card ι = 3 ^ 3)
    {G : Divisor K F} (hG : ∀ i, G.coeff (P i) = 0) (hdegG : Divisor.degree G = 4) :
    Module.finrank K (Divisor.goppaEvalCode hP hG) = 4 ∧
      Module.finrank K
        (Divisor.goppaEvalCode hP
          (h.coeff_zsmul_inftyPlace_eq_zero (by decide) hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) = 7 ∧
      ¬ TauCeti.IsMonomialEquivalent (Divisor.goppaEvalCode hP hG)
        (Divisor.goppaEvalCode hP
          (h.coeff_zsmul_inftyPlace_eq_zero (by decide) hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) := by
  have hq : 2 ≤ 3 := by decide
  have hchar' : ((3 : ℕ) : K) = 0 := by simpa using hchar
  have h2g : 2 * (genus K F : ℤ) - 2 = 0 := by
    have hg := h.two_mul_genus_sub_two_eq hq hchar'
    omega
  have hdimG_Z : (Module.finrank K (Divisor.goppaEvalCode hP hG) : ℤ) = 4 := by
    have hrr := finrank_goppaEvalCode_eq_degree_sub_genus_add_one
      (h.isFunctionField hq) (h.isIntegrallyClosedIn hq) hPinj hP hG
      (by rw [h2g, hdegG]; decide) (by rw [hdegG, hcard]; decide)
    have hgenus : (genus K F : ℤ) = 1 := by omega
    rw [hdegG, hgenus] at hrr; linarith
  have hdimG : Module.finrank K (Divisor.goppaEvalCode hP hG) = 4 := by exact_mod_cast hdimG_Z
  set G7 := (1 * ((3 : ℤ) ^ 2 - 3 + 1)) • WeilDivisor.ofPoint (h.inftyPlace hq)
  have hdeg7 : Divisor.degree G7 = 7 := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq, Nat.cast_one, mul_one]
    decide
  have hdim7_Z :
      (Module.finrank K
        (Divisor.goppaEvalCode hP
          (h.coeff_zsmul_inftyPlace_eq_zero hq hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) : ℤ) = 7 := by
    have hrr := finrank_goppaEvalCode_eq_degree_sub_genus_add_one
      (h.isFunctionField hq) (h.isIntegrallyClosedIn hq) hPinj hP
      (h.coeff_zsmul_inftyPlace_eq_zero hq hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))
      (by rw [h2g, hdeg7]; decide) (by rw [hdeg7, hcard]; decide)
    have hgenus : (genus K F : ℤ) = 1 := by omega
    rw [hdeg7, hgenus] at hrr; linarith
  have hdim7 :
      Module.finrank K
        (Divisor.goppaEvalCode hP
          (h.coeff_zsmul_inftyPlace_eq_zero hq hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) = 7 := by
    exact_mod_cast hdim7_Z
  refine ⟨hdimG, hdim7, fun hmon ↦ ?_⟩
  rw [TauCeti.isMonomialEquivalent_iff] at hmon
  obtain ⟨a, π, hmap⟩ := hmon
  have heq_rank : Module.finrank K (Divisor.goppaEvalCode hP hG) =
      Module.finrank K
        (Divisor.goppaEvalCode hP
          (h.coeff_zsmul_inftyPlace_eq_zero hq hPne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) := by
    rw [← hmap, LinearEquiv.finrank_map_eq]
  omega

end MonomialEquivalenceCounterexamples
end IsSubHermitianCoordinates

end Papers.arxiv_2506_03397

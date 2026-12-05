module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "LightDSA: A
   Python-Based Hybrid Digital Signature Library and Performance Analysis of RSA, DSA, ECDSA and
   EdDSA in Variable Configurations, Elliptic Curve Forms and Curves", arXiv:2505.23773,
   https://arxiv.org/abs/2505.23773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.PointCount
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete Abelian Group Laws for Edwards and Twisted Edwards Curves (`arXiv:2505.23773`)

Completes the abelian group structure on `CslibFrontier`'s `EdwardsCurve.Point` (over any field
`F` with `¬ IsSquare E.d`) via an explicit birational additive group isomorphism to
`MontgomeryCurve.toWeierstrass.toAffine.Point` in characteristic `≠ 2` (and direct classification
in characteristic `2`), and extends the complete group law to twisted Edwards curves
`a x² + y² = 1 + d x² y²` (`main.tex:110`, citing Bernstein–Birkner–Joye–Lange–Peters 2008).

## Main definitions

* `Papers.arxiv_2505_23773.edwardsToMontgomery`: birational Montgomery model
  `B v² = u³ + A u² + u` (`A = 2(1 + d)/(1 - d)`, `B = 4/(1 - d)`) of an `EdwardsCurve F`.
* `Papers.arxiv_2505_23773.EdwardsPoint`: bundled `AddCommGroup` carrier on `E.Point` when
  `¬ IsSquare E.d`, wrapping `CslibFrontier`'s `EdwardsCurve.add` without orphan instances.
* `Papers.arxiv_2505_23773.edwardsPointEquivWeierstrass`: explicit additive group isomorphism
  `EdwardsPoint E hd ≃+ (edwardsToMontgomery E h2).toWeierstrass.toAffine.Point`.
* `Papers.arxiv_2505_23773.TwistedEdwardsCurve` and
  `Papers.arxiv_2505_23773.TwistedEdwardsPoint`: twisted Edwards curves
  `a x² + y² = 1 + d x² y²` with square `a = c²` and non-square `d`.

## Main results

* `Papers.arxiv_2505_23773.edwardsCurve_add_assoc`: full associativity of `EdwardsCurve.add`
  over any field `F` with `¬ IsSquare E.d`.
* `Papers.arxiv_2505_23773.TwistedEdwardsPoint.addEquivEdwards`: explicit additive group
  isomorphism `(x, y) ↦ (c * x, y)` to the untwisted Edwards model `d / a`.
* `Papers.arxiv_2505_23773.TwistedEdwardsPoint.add_x`, `TwistedEdwardsPoint.add_y`: explicit
  complete twisted Edwards addition formulas.
-/

public section

namespace Papers.arxiv_2505_23773

section EdwardsGroupLaw

variable {F : Type*} [Field F] (E : EdwardsCurve F)

private lemma mont_toWeierstrass_a₁ (M : MontgomeryCurve F) : M.toWeierstrass.a₁ = 0 := by
  rw [M.toWeierstrass_eq_quadraticTwist]
  simp [WeierstrassCurve.quadraticTwist]

private lemma mont_toWeierstrass_a₂ (M : MontgomeryCurve F) :
    M.toWeierstrass.a₂ = M.A / M.B := by
  rw [M.toWeierstrass_eq_quadraticTwist]
  simp [WeierstrassCurve.quadraticTwist, WeierstrassCurve.ofCubic_a₂, div_eq_mul_inv, mul_comm]

private lemma mont_toWeierstrass_a₃ (M : MontgomeryCurve F) : M.toWeierstrass.a₃ = 0 := by
  rw [M.toWeierstrass_eq_quadraticTwist]
  simp [WeierstrassCurve.quadraticTwist]

private lemma mont_toWeierstrass_a₄ (M : MontgomeryCurve F) :
    M.toWeierstrass.a₄ = 1 / M.B ^ 2 := by
  rw [M.toWeierstrass_eq_quadraticTwist]
  simp [WeierstrassCurve.quadraticTwist, WeierstrassCurve.ofCubic_a₄]

private lemma weierstrass_add_some_of_X_ne' [DecidableEq F] {W : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h₃ : W.toAffine.Nonsingular x₃ y₃) (hx : x₁ ≠ x₂)
    (hX : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = x₃)
    (hY : W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) = y₃) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  congr 1

/-- The unique affine point `(0, -1)` of order `2` on an Edwards curve when `2 ≠ 0`. -/
def edwardsOrder2Point : E.Point :=
  ⟨0, -1, by simp [EdwardsCurve.Equation]⟩

/-- The `x`-coordinate of `edwardsOrder2Point E` is `0`. -/
@[simp] theorem edwardsOrder2Point_x : (edwardsOrder2Point E).x = 0 := by
  rfl

/-- The `y`-coordinate of `edwardsOrder2Point E` is `-1`. -/
@[simp] theorem edwardsOrder2Point_y : (edwardsOrder2Point E).y = -1 := by
  rfl

/-- `P.y = 1` characterizes the identity point `E.zero = (0, 1)`. -/
theorem edwards_y_eq_one_iff (P : E.Point) : P.y = 1 ↔ P = E.zero := by
  constructor
  · intro hy
    have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    rw [hy] at heq
    have h0 : (1 - E.d) * P.x ^ 2 = 0 := by linear_combination heq
    have hx : P.x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left E.one_sub_d_ne_zero)
    ext
    · simpa using hx
    · simpa using hy
  · intro h
    rw [h, EdwardsCurve.zero_y]

/-- `P.y = -1` characterizes the order-`2` point `(0, -1)`. -/
theorem edwards_y_eq_neg_one_iff (P : E.Point) : P.y = -1 ↔ P = edwardsOrder2Point E := by
  constructor
  · intro hy
    have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    rw [hy] at heq
    have h0 : (1 - E.d) * P.x ^ 2 = 0 := by linear_combination heq
    have hx : P.x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left E.one_sub_d_ne_zero)
    ext
    · simpa using hx
    · simpa using hy
  · intro h
    rw [h, edwardsOrder2Point_y]

/-- `P.x = 0` iff `P = (0, 1)` or `P = (0, -1)`. -/
theorem edwards_x_eq_zero_iff (P : E.Point) :
    P.x = 0 ↔ P = E.zero ∨ P = edwardsOrder2Point E := by
  constructor
  · intro hx
    have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    rw [hx] at heq
    have hy2 : P.y ^ 2 = 1 := by linear_combination heq
    rcases sq_eq_one_iff.mp hy2 with hy | hy
    · exact Or.inl ((edwards_y_eq_one_iff E P).mp hy)
    · exact Or.inr ((edwards_y_eq_neg_one_iff E P).mp hy)
  · rintro (rfl | rfl)
    · exact E.zero_x
    · exact edwardsOrder2Point_x E

/-- Adding `(0, -1)` negates both coordinates of any Edwards point. -/
theorem edwards_add_order2Point (hd : ¬ IsSquare E.d) (P : E.Point) :
    E.add hd (edwardsOrder2Point E) P =
      ⟨-P.x, -P.y, by simpa [EdwardsCurve.Equation] using P.eq⟩ := by
  ext
  · simp [EdwardsCurve.add_x]
  · simp [EdwardsCurve.add_y]

/-- Birational Montgomery curve `B v² = u³ + A u² + u` associated to `E` when `2 ≠ 0`,
with `A = 2 (1 + d) / (1 - d)` and `B = 4 / (1 - d)` (Bernstein–Lange 2007, Theorem 3.2). -/
noncomputable def edwardsToMontgomery (h2 : (2 : F) ≠ 0) : MontgomeryCurve F where
  A := 2 * (1 + E.d) / (1 - E.d)
  B := 4 / (1 - E.d)
  nondegenerate := by
    have h1d : 1 - E.d ≠ 0 := E.one_sub_d_ne_zero
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num]
      exact pow_ne_zero 2 h2
    have h16 : (16 : F) ≠ 0 := by
      rw [show (16 : F) = 2 ^ 4 by norm_num]
      exact pow_ne_zero 4 h2
    have hA : (2 * (1 + E.d) / (1 - E.d)) ^ 2 - 4 = 16 * E.d / (1 - E.d) ^ 2 := by
      field_simp [h1d]
      ring
    rw [hA]
    exact mul_ne_zero (div_ne_zero h4 h1d)
      (div_ne_zero (mul_ne_zero h16 E.d_ne_zero) (pow_ne_zero 2 h1d))

private lemma edwardsToMontgomery_A (h2 : (2 : F) ≠ 0) :
    (edwardsToMontgomery E h2).A = 2 * (1 + E.d) / (1 - E.d) :=
  rfl

private lemma edwardsToMontgomery_B (h2 : (2 : F) ≠ 0) :
    (edwardsToMontgomery E h2).B = 4 / (1 - E.d) :=
  rfl

private lemma edwardsToMontgomery_A_add_two (h2 : (2 : F) ≠ 0) :
    (edwardsToMontgomery E h2).A + 2 = (edwardsToMontgomery E h2).B := by
  have h1d := E.one_sub_d_ne_zero
  rw [edwardsToMontgomery_A, edwardsToMontgomery_B]
  field_simp [h1d]
  ring

private lemma edwardsToMontgomery_A_sub_two (h2 : (2 : F) ≠ 0) :
    (edwardsToMontgomery E h2).A - 2 = (edwardsToMontgomery E h2).B * E.d := by
  have h1d := E.one_sub_d_ne_zero
  rw [edwardsToMontgomery_A, edwardsToMontgomery_B]
  field_simp [h1d]
  ring

private lemma mont_u_ne_neg_one (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    {u v : F} (h : (edwardsToMontgomery E h2).Equation u v) : u ≠ -1 := by
  intro hu
  rw [MontgomeryCurve.Equation, hu] at h
  have hBm : (edwardsToMontgomery E h2).A - 2 = (edwardsToMontgomery E h2).B * E.d :=
    edwardsToMontgomery_A_sub_two E h2
  have hB : (edwardsToMontgomery E h2).B ≠ 0 := (edwardsToMontgomery E h2).B_ne_zero
  have hv : (edwardsToMontgomery E h2).B * v ^ 2 = (edwardsToMontgomery E h2).B * E.d := by
    linear_combination h + hBm
  have hsq : v ^ 2 = E.d := mul_left_cancel₀ hB hv
  exact hd ⟨v, by linear_combination -hsq⟩

private lemma mont_v_eq_zero_iff (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    {u v : F} (h : (edwardsToMontgomery E h2).Equation u v) : v = 0 ↔ u = 0 := by
  constructor
  · intro hv
    by_contra hu
    rw [MontgomeryCurve.Equation, hv] at h
    have hquad : u ^ 2 + (edwardsToMontgomery E h2).A * u + 1 = 0 := by
      have hfac : u * (u ^ 2 + (edwardsToMontgomery E h2).A * u + 1) = 0 := by
        linear_combination -h
      exact (mul_eq_zero.mp hfac).resolve_left hu
    have h1d : 1 - E.d ≠ 0 := E.one_sub_d_ne_zero
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num]
      exact pow_ne_zero 2 h2
    refine hd ⟨(2 * u + (edwardsToMontgomery E h2).A) * (1 - E.d) / 4, ?_⟩
    have hdisc : (2 * u + (edwardsToMontgomery E h2).A) ^ 2 =
        16 * E.d / (1 - E.d) ^ 2 := by
      have hA : (edwardsToMontgomery E h2).A ^ 2 - 4 = 16 * E.d / (1 - E.d) ^ 2 := by
        rw [edwardsToMontgomery_A]
        field_simp [h1d]
        ring
      linear_combination 4 * hquad + hA
    field_simp [h4]
    have hmul : (2 * u + (edwardsToMontgomery E h2).A) ^ 2 * (1 - E.d) ^ 2 = 16 * E.d := by
      rw [hdisc]
      field_simp [h1d]
    linear_combination -hmul
  · intro hu
    rw [MontgomeryCurve.Equation, hu] at h
    have hB : (edwardsToMontgomery E h2).B ≠ 0 := (edwardsToMontgomery E h2).B_ne_zero
    have h0 : (edwardsToMontgomery E h2).B * v ^ 2 = 0 := by linear_combination h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hB)

private lemma mont_equation_of_edwards (h2 : (2 : F) ≠ 0) {x y : F}
    (heq : E.Equation x y) (hx : x ≠ 0) (hy : 1 - y ≠ 0) :
    (edwardsToMontgomery E h2).Equation ((1 + y) / (1 - y)) ((1 + y) / ((1 - y) * x)) := by
  rw [MontgomeryCurve.Equation, edwardsToMontgomery_A, edwardsToMontgomery_B]
  have h1d : 1 - E.d ≠ 0 := E.one_sub_d_ne_zero
  have he : x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2 := heq
  field_simp [h1d, hx, hy]
  linear_combination -4 * (1 + y) * he

private lemma edwards_equation_of_mont (h2 : (2 : F) ≠ 0) {u v : F}
    (h : (edwardsToMontgomery E h2).Equation u v) (hv : v ≠ 0) (hu1 : u + 1 ≠ 0) :
    E.Equation (u / v) ((u - 1) / (u + 1)) := by
  rw [EdwardsCurve.Equation]
  have hB : (edwardsToMontgomery E h2).B ≠ 0 := (edwardsToMontgomery E h2).B_ne_zero
  have hAadd : (edwardsToMontgomery E h2).A + 2 = (edwardsToMontgomery E h2).B :=
    edwardsToMontgomery_A_add_two E h2
  have hAsub : (edwardsToMontgomery E h2).A - 2 = (edwardsToMontgomery E h2).B * E.d :=
    edwardsToMontgomery_A_sub_two E h2
  have hM : (edwardsToMontgomery E h2).B * v ^ 2 =
      u ^ 3 + (edwardsToMontgomery E h2).A * u ^ 2 + u := h
  have hEd : E.d = ((edwardsToMontgomery E h2).A - 2) / (edwardsToMontgomery E h2).B :=
    eq_div_of_mul_eq hB (by linear_combination -hAsub)
  rw [hEd]
  field_simp [hB, hv, hu1]
  rw [← hAadd] at hM ⊢
  linear_combination -4 * u * hM

/-- Forward birational bijection `E.Point → (edwardsToMontgomery E h2).Point`. -/
noncomputable def edwardsToMontgomeryPt (h2 : (2 : F) ≠ 0) (P : E.Point) :
    (edwardsToMontgomery E h2).Point := by
  classical
  exact if hy1 : P.y = 1 then
    .zero
  else if hy2 : P.y = -1 then
    .some 0 0 (by simp [MontgomeryCurve.Equation])
  else
    have hx : P.x ≠ 0 := by
      intro hx0
      rcases (edwards_x_eq_zero_iff E P).mp hx0 with rfl | rfl
      · exact hy1 E.zero_y
      · exact hy2 (edwardsOrder2Point_y E)
    have h1y : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    .some ((1 + P.y) / (1 - P.y)) ((1 + P.y) / ((1 - P.y) * P.x))
      (mont_equation_of_edwards E h2 P.eq hx h1y)

/-- Inverse birational bijection `(edwardsToMontgomery E h2).Point → E.Point`. -/
noncomputable def montgomeryToEdwardsPt (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) :
    (edwardsToMontgomery E h2).Point → E.Point
  | .zero => E.zero
  | .some u v h => by
    classical
    exact if hv : v = 0 then
      edwardsOrder2Point E
    else
      have hu1 : u + 1 ≠ 0 := fun h0 =>
        mont_u_ne_neg_one E h2 hd h (by linear_combination h0)
      ⟨u / v, (u - 1) / (u + 1), edwards_equation_of_mont E h2 h hv hu1⟩

private lemma montgomeryToEdwardsPt_some_of_eq_zero (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    {u v : F} (h : (edwardsToMontgomery E h2).Equation u v) (hv : v = 0) :
    montgomeryToEdwardsPt E h2 hd (.some u v h) = edwardsOrder2Point E := by
  simp [montgomeryToEdwardsPt, hv]

private lemma montgomeryToEdwardsPt_some_of_ne_zero (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    {u v : F} (h : (edwardsToMontgomery E h2).Equation u v) (hv : v ≠ 0) (hu1 : u + 1 ≠ 0) :
    montgomeryToEdwardsPt E h2 hd (.some u v h) =
      ⟨u / v, (u - 1) / (u + 1), edwards_equation_of_mont E h2 h hv hu1⟩ := by
  simp [montgomeryToEdwardsPt, hv]

/-- Bijection `E.Point ≃ (edwardsToMontgomery E h2).Point` when `2 ≠ 0` and `¬ IsSquare E.d`. -/
noncomputable def edwardsEquivMontgomery (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) :
    E.Point ≃ (edwardsToMontgomery E h2).Point where
  toFun := edwardsToMontgomeryPt E h2
  invFun := montgomeryToEdwardsPt E h2 hd
  left_inv P := by
    classical
    simp only [edwardsToMontgomeryPt]
    split_ifs with hy1 hy2
    · exact ((edwards_y_eq_one_iff E P).mp hy1).symm
    · simp only [montgomeryToEdwardsPt, ↓reduceDIte]
      exact ((edwards_y_eq_neg_one_iff E P).mp hy2).symm
    · have h1y : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
      have h1py : 1 + P.y ≠ 0 := fun h => hy2 (by linear_combination h)
      have hx : P.x ≠ 0 := fun hx0 => by
        rcases (edwards_x_eq_zero_iff E P).mp hx0 with rfl | rfl
        · exact hy1 E.zero_y
        · exact hy2 (edwardsOrder2Point_y E)
      have hv : (1 + P.y) / ((1 - P.y) * P.x) ≠ 0 :=
        div_ne_zero h1py (mul_ne_zero h1y hx)
      simp only [montgomeryToEdwardsPt, hv, ↓reduceDIte]
      ext
      · dsimp only
        field_simp [h1y, h1py, hx]
      · dsimp only
        have hden : (1 + P.y) / (1 - P.y) + 1 ≠ 0 := by
          rw [show (1 + P.y) / (1 - P.y) + 1 = 2 / (1 - P.y) by field_simp [h1y]; ring]
          exact div_ne_zero h2 h1y
        field_simp [h1y, hden]
        have hsum2 : 1 + P.y + (1 - P.y) ≠ 0 := by
          rwa [show (1 + P.y) + (1 - P.y) = 2 by ring]
        rw [div_eq_iff hsum2]
        ring
  right_inv Q := by
    classical
    cases Q with
    | zero =>
      simp [montgomeryToEdwardsPt, edwardsToMontgomeryPt]
    | some u v h =>
      simp only [montgomeryToEdwardsPt]
      split_ifs with hv
      · have hu : u = 0 := (mont_v_eq_zero_iff E h2 hd h).mp hv
        subst hu hv
        have hneg1 : (-1 : F) ≠ 1 := fun h0 => h2 (by linear_combination -h0)
        simp [edwardsToMontgomeryPt, hneg1]
      · have hu : u ≠ 0 := fun hu0 => hv ((mont_v_eq_zero_iff E h2 hd h).mpr hu0)
        have hu1 : u + 1 ≠ 0 := fun h0 =>
          mont_u_ne_neg_one E h2 hd h (by linear_combination h0)
        have hy1 : (u - 1) / (u + 1) ≠ 1 := by
          intro h1
          have : u - 1 = u + 1 := (div_eq_one_iff_eq hu1).mp h1
          exact h2 (by linear_combination -this)
        have hy2 : (u - 1) / (u + 1) ≠ -1 := by
          intro h1
          have : u - 1 = -1 * (u + 1) := (div_eq_iff hu1).mp h1
          exact mul_ne_zero h2 hu (by linear_combination this)
        simp only [edwardsToMontgomeryPt, hy1, hy2, ↓reduceDIte]
        congr 1
        · field_simp [hu1, h2]
          rw [show u + 1 + (u - 1) = 2 * u by ring, show u + 1 - (u - 1) = 2 by ring]
          exact mul_div_cancel_left₀ u h2
        · field_simp [hu1, hv, hu, h2]
          rw [show u + 1 + (u - 1) = 2 * u by ring, show u + 1 - (u - 1) = 2 by ring]
          exact mul_div_cancel_left₀ u h2

/-- Composition of `edwardsEquivMontgomery` with `MontgomeryCurve.toWeierstrassEquiv`. -/
noncomputable def edwardsEquivWeierstrass (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) :
    E.Point ≃ (edwardsToMontgomery E h2).toWeierstrass.toAffine.Point :=
  (edwardsEquivMontgomery E h2 hd).trans ((edwardsToMontgomery E h2).toWeierstrassEquiv h2)

private lemma edwardsEquivWeierstrass_symm_zero (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) :
    (edwardsEquivWeierstrass E h2 hd).symm 0 = E.zero := by
  simp [edwardsEquivWeierstrass, edwardsEquivMontgomery, montgomeryToEdwardsPt]

private lemma edwardsEquivWeierstrass_symm_some (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    {X Y : F} (h : (edwardsToMontgomery E h2).toWeierstrass.toAffine.Nonsingular X Y) :
    (edwardsEquivWeierstrass E h2 hd).symm (.some X Y h) =
      montgomeryToEdwardsPt E h2 hd
        (.some ((edwardsToMontgomery E h2).B * X) ((edwardsToMontgomery E h2).B * Y)
          (((edwardsToMontgomery E h2).equation_iff_toWeierstrass X Y).mpr h.1)) := by
  simp only [edwardsEquivWeierstrass, Equiv.symm_trans_apply,
    MontgomeryCurve.toWeierstrassEquiv_symm_some, edwardsEquivMontgomery, Equiv.coe_fn_symm_mk]

private lemma edwardsEquivWeierstrass_symm_neg (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    (P : (edwardsToMontgomery E h2).toWeierstrass.toAffine.Point) :
    (edwardsEquivWeierstrass E h2 hd).symm (-P) =
      E.neg ((edwardsEquivWeierstrass E h2 hd).symm P) := by
  classical
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, neg_zero, edwardsEquivWeierstrass_symm_zero]
    ext <;> simp
  | some X Y h =>
    have hnegY : (edwardsToMontgomery E h2).toWeierstrass.toAffine.negY X Y = -Y := by
      simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
        mont_toWeierstrass_a₁, mont_toWeierstrass_a₃]
    have hns_neg : (edwardsToMontgomery E h2).toWeierstrass.toAffine.Nonsingular X (-Y) := by
      rw [← hnegY]
      exact (WeierstrassCurve.Affine.nonsingular_neg X Y).mpr h
    have hnegP : -(WeierstrassCurve.Affine.Point.some X Y h) = .some X (-Y) hns_neg := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      congr 1
    rw [hnegP, edwardsEquivWeierstrass_symm_some, edwardsEquivWeierstrass_symm_some]
    simp only [montgomeryToEdwardsPt]
    by_cases hBY : (edwardsToMontgomery E h2).B * Y = 0
    · have hBY' : (edwardsToMontgomery E h2).B * -Y = 0 := by rw [mul_neg, hBY, neg_zero]
      simp only [hBY, hBY', ↓reduceDIte]
      ext <;> simp
    · have hBY' : (edwardsToMontgomery E h2).B * -Y ≠ 0 := by
        rw [mul_neg]; exact neg_ne_zero.mpr hBY
      simp only [hBY, hBY', ↓reduceDIte]
      ext <;> simp [mul_neg, div_neg]

private lemma chord_edwards_x_identity {K : Type*} [Field K]
    (A B u₁ v₁ u₂ v₂ : K) (hB0 : B ≠ 0) (hB : A + 2 = B)
    (h1 : B * v₁ ^ 2 = u₁ ^ 3 + A * u₁ ^ 2 + u₁)
    (h2 : B * v₂ ^ 2 = u₂ ^ 3 + A * u₂ ^ 2 + u₂) :
    let u₃n := (u₁ + u₂) * (u₁ * u₂ + 1) + 2 * A * u₁ * u₂ - 2 * B * v₁ * v₂
    let du := u₁ - u₂
    let v₃n := -((v₁ - v₂) * (u₃n - u₁ * du ^ 2) + v₁ * du ^ 3)
    let exn := u₁ * v₂ * (u₂ - 1) * (u₁ + 1) + u₂ * v₁ * (u₁ - 1) * (u₂ + 1)
    let exd := B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) + (A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)
    u₃n * du * exd = v₃n * B * exn := by
  have hv1 : v₁ ^ 2 = (u₁ ^ 3 + A * u₁ ^ 2 + u₁) / B :=
    eq_div_of_mul_eq hB0 (by linear_combination h1)
  have hv2 : v₂ ^ 2 = (u₂ ^ 3 + A * u₂ ^ 2 + u₂) / B :=
    eq_div_of_mul_eq hB0 (by linear_combination h2)
  have hv1_3 : v₁ ^ 3 = v₁ * ((u₁ ^ 3 + A * u₁ ^ 2 + u₁) / B) := by rw [pow_succ', hv1]
  have hv2_3 : v₂ ^ 3 = v₂ * ((u₂ ^ 3 + A * u₂ ^ 2 + u₂) / B) := by rw [pow_succ', hv2]
  dsimp only
  subst hB
  ring_nf
  simp only [hv1_3, hv2_3, hv1, hv2]
  field_simp [hB0]
  ring

private lemma chord_edwards_y_identity {K : Type*} [Field K]
    (A B u₁ v₁ u₂ v₂ : K) (hB0 : B ≠ 0) (hB : A + 2 = B)
    (h1 : B * v₁ ^ 2 = u₁ ^ 3 + A * u₁ ^ 2 + u₁)
    (h2 : B * v₂ ^ 2 = u₂ ^ 3 + A * u₂ ^ 2 + u₂) :
    let u₃n := (u₁ + u₂) * (u₁ * u₂ + 1) + 2 * A * u₁ * u₂ - 2 * B * v₁ * v₂
    let du := u₁ - u₂
    let eyn := B * v₁ * v₂ * (u₁ - 1) * (u₂ - 1) - B * u₁ * u₂ * (u₁ + 1) * (u₂ + 1)
    let eyd := B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) - (A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)
    (u₃n - du ^ 2) * eyd = (u₃n + du ^ 2) * eyn := by
  have hv1 : v₁ ^ 2 = (u₁ ^ 3 + A * u₁ ^ 2 + u₁) / B :=
    eq_div_of_mul_eq hB0 (by linear_combination h1)
  have hv2 : v₂ ^ 2 = (u₂ ^ 3 + A * u₂ ^ 2 + u₂) / B :=
    eq_div_of_mul_eq hB0 (by linear_combination h2)
  dsimp only
  subst hB
  ring_nf
  simp only [hv1, hv2]
  field_simp [hB0]
  ring

private lemma double_edwards_identities {K : Type*} [Field K]
    (A B u₁ v₁ : K) (hB0 : B ≠ 0) (hB : A + 2 = B)
    (h1 : B * v₁ ^ 2 = u₁ ^ 3 + A * u₁ ^ 2 + u₁) :
    let den := 4 * B * v₁ ^ 2
    let u₃n := (u₁ ^ 2 - 1) ^ 2
    let lamn := 3 * u₁ ^ 2 + 2 * A * u₁ + 1
    let v₃n := -(lamn * (u₃n - u₁ * den) + 2 * B * v₁ ^ 2 * den)
    let exn := 2 * u₁ * v₁ * (u₁ - 1) * (u₁ + 1)
    let exd := B * v₁ ^ 2 * (u₁ + 1) ^ 2 + (A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2
    let eyn := B * v₁ ^ 2 * (u₁ - 1) ^ 2 - B * u₁ ^ 2 * (u₁ + 1) ^ 2
    let eyd := B * v₁ ^ 2 * (u₁ + 1) ^ 2 - (A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2
    (2 * B * v₁ * u₃n * exd = v₃n * B * exn) ∧
      ((u₃n - den) * eyd = (u₃n + den) * eyn) := by
  have hv1 : v₁ ^ 2 = (u₁ ^ 3 + A * u₁ ^ 2 + u₁) / B :=
    eq_div_of_mul_eq hB0 (by linear_combination h1)
  have hv1_4 : v₁ ^ 4 = ((u₁ ^ 3 + A * u₁ ^ 2 + u₁) / B) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hv1]
  have hv1_3 : v₁ ^ 3 = v₁ * ((u₁ ^ 3 + A * u₁ ^ 2 + u₁) / B) := by rw [pow_succ', hv1]
  have hv1_5 : v₁ ^ 5 = v₁ * ((u₁ ^ 3 + A * u₁ ^ 2 + u₁) / B) ^ 2 := by
    rw [show v₁ ^ 5 = v₁ * v₁ ^ 4 by ring, hv1_4]
  dsimp only
  subst hB
  constructor
  · ring_nf
    simp only [hv1_5, hv1_3]
    field_simp [hB0]
    ring
  · ring_nf
    simp only [hv1_4, hv1]
    field_simp [hB0]
    ring

private lemma edwardsEquivWeierstrass_symm_add_order2 [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    (h00 : (edwardsToMontgomery E h2).toWeierstrass.toAffine.Nonsingular 0 0)
    (Q : (edwardsToMontgomery E h2).toWeierstrass.toAffine.Point) :
    (edwardsEquivWeierstrass E h2 hd).symm
        (WeierstrassCurve.Affine.Point.some 0 0 h00 + Q) =
      E.add hd (edwardsOrder2Point E) ((edwardsEquivWeierstrass E h2 hd).symm Q) := by
  let M := edwardsToMontgomery E h2
  let W := M.toWeierstrass
  have hB0 : M.B ≠ 0 := M.B_ne_zero
  have ha₁ : W.a₁ = 0 := mont_toWeierstrass_a₁ M
  have ha₂ : W.a₂ = M.A / M.B := mont_toWeierstrass_a₂ M
  have ha₃ : W.a₃ = 0 := mont_toWeierstrass_a₃ M
  have hsymm00 : (edwardsEquivWeierstrass E h2 hd).symm
      (WeierstrassCurve.Affine.Point.some 0 0 h00) = edwardsOrder2Point E := by
    rw [edwardsEquivWeierstrass_symm_some]
    simp [montgomeryToEdwardsPt]
  cases Q with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, hsymm00,
      edwardsEquivWeierstrass_symm_zero, E.add_zero hd]
  | some X₂ Y₂ h₂ =>
    have hM₂ : M.Equation (M.B * X₂) (M.B * Y₂) := (M.equation_iff_toWeierstrass X₂ Y₂).mpr h₂.1
    by_cases hX₂ : X₂ = 0
    · have hBY₂ : M.B * Y₂ = 0 :=
        (mont_v_eq_zero_iff E h2 hd hM₂).mpr (by rw [hX₂, mul_zero])
      have hY₂ : Y₂ = 0 := (mul_eq_zero.mp hBY₂).resolve_left hB0
      subst hX₂ hY₂
      have hneg0 : -(WeierstrassCurve.Affine.Point.some 0 0 h00) = .some 0 0 h00 := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        congr 1
        simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
          mont_toWeierstrass_a₁, mont_toWeierstrass_a₃]
      have hsum : WeierstrassCurve.Affine.Point.some 0 0 h00 + .some 0 0 h₂ = 0 := by
        rw [show WeierstrassCurve.Affine.Point.some 0 0 h₂ = .some 0 0 h00 from rfl]
        conv_lhs => rhs; rw [← hneg0]
        exact add_neg_cancel _
      rw [hsum, edwardsEquivWeierstrass_symm_zero]
      have hsymm2 : (edwardsEquivWeierstrass E h2 hd).symm (.some 0 0 h₂) =
          edwardsOrder2Point E := hsymm00
      rw [hsymm2, edwards_add_order2Point]
      ext <;> simp
    · let u₂ := M.B * X₂
      let v₂ := M.B * Y₂
      have hu₂ : u₂ ≠ 0 := mul_ne_zero hB0 hX₂
      have hv₂ : v₂ ≠ 0 := fun hv => hu₂ ((mont_v_eq_zero_iff E h2 hd hM₂).mp hv)
      have hu₂1 : u₂ + 1 ≠ 0 := fun h0 =>
        mont_u_ne_neg_one E h2 hd hM₂ (by linear_combination h0)
      have hsl : W.toAffine.slope 0 X₂ 0 Y₂ = v₂ / u₂ := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne (Ne.symm hX₂)]
        have : Y₂ / X₂ = v₂ / u₂ := by simp only [u₂, v₂]; field_simp [hB0]
        simpa [zero_sub, neg_div_neg_eq] using this
      have hX₃ : W.toAffine.addX 0 X₂ (W.toAffine.slope 0 X₂ 0 Y₂) = 1 / (M.B * u₂) := by
        rw [hsl]
        simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, ha₁, ha₂,
          zero_mul, add_zero, sub_zero]
        have hEq : M.B * v₂ ^ 2 = u₂ ^ 3 + M.A * u₂ ^ 2 + u₂ := hM₂
        have hX2_eq : X₂ = u₂ / M.B := by simp [u₂, hB0]
        rw [hX2_eq]
        field_simp [hB0, hu₂]
        linear_combination hEq
      have hY₃ : W.toAffine.addY 0 X₂ 0 (W.toAffine.slope 0 X₂ 0 Y₂) = -v₂ / (M.B * u₂ ^ 2) := by
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hX₃, hsl]
        simp only [WeierstrassCurve.toAffine, ha₁, ha₃, zero_mul, sub_zero, add_zero]
        field_simp [hB0, hu₂]
      have hns₃ : W.toAffine.Nonsingular (1 / (M.B * u₂)) (-v₂ / (M.B * u₂ ^ 2)) := by
        rw [← hX₃, ← hY₃]
        exact WeierstrassCurve.Affine.nonsingular_add h00 h₂ (fun hxy => hX₂ hxy.1.symm)
      have hadd : WeierstrassCurve.Affine.Point.some 0 0 h00 + .some X₂ Y₂ h₂ =
          .some (1 / (M.B * u₂)) (-v₂ / (M.B * u₂ ^ 2)) hns₃ :=
        weierstrass_add_some_of_X_ne' h00 h₂ hns₃ (Ne.symm hX₂) hX₃ hY₃
      rw [hadd, edwardsEquivWeierstrass_symm_some, edwardsEquivWeierstrass_symm_some]
      simp only [montgomeryToEdwardsPt]
      have hv₃ : M.B * (-v₂ / (M.B * u₂ ^ 2)) ≠ 0 := by
        rw [show M.B * (-v₂ / (M.B * u₂ ^ 2)) = -v₂ / u₂ ^ 2 by field_simp [hB0]]
        exact div_ne_zero (neg_ne_zero.mpr hv₂) (pow_ne_zero 2 hu₂)
      simp only [show (edwardsToMontgomery E h2).B * (-v₂ / (M.B * u₂ ^ 2)) ≠ 0 from hv₃,
        show (edwardsToMontgomery E h2).B * Y₂ ≠ 0 from hv₂, ↓reduceDIte]
      rw [edwards_add_order2Point]
      ext
      · dsimp only
        change M.B * (1 / (M.B * u₂)) / (M.B * (-v₂ / (M.B * u₂ ^ 2))) = -(u₂ / v₂)
        field_simp [hB0, hu₂, hv₂]
      · dsimp only
        change (M.B * (1 / (M.B * u₂)) - 1) / (M.B * (1 / (M.B * u₂)) + 1) =
          -((u₂ - 1) / (u₂ + 1))
        have h1pu2 : 1 + u₂ ≠ 0 := by rwa [add_comm]
        have hden : M.B * (1 / (M.B * u₂)) + 1 ≠ 0 := by
          rw [show M.B * (1 / (M.B * u₂)) + 1 = (1 + u₂) / u₂ by field_simp [hB0, hu₂]]
          exact div_ne_zero h1pu2 hu₂
        field_simp [hB0, hu₂, hu₂1, h1pu2, hden]
        ring

private lemma edwardsEquivWeierstrass_symm_add [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    (P Q : (edwardsToMontgomery E h2).toWeierstrass.toAffine.Point) :
    (edwardsEquivWeierstrass E h2 hd).symm (P + Q) =
      E.add hd ((edwardsEquivWeierstrass E h2 hd).symm P)
        ((edwardsEquivWeierstrass E h2 hd).symm Q) := by
  let M := edwardsToMontgomery E h2
  let W := M.toWeierstrass
  have hB0 : M.B ≠ 0 := M.B_ne_zero
  have ha₁ : W.a₁ = 0 := mont_toWeierstrass_a₁ M
  have ha₂ : W.a₂ = M.A / M.B := mont_toWeierstrass_a₂ M
  have ha₃ : W.a₃ = 0 := mont_toWeierstrass_a₃ M
  have ha₄ : W.a₄ = 1 / M.B ^ 2 := mont_toWeierstrass_a₄ M
  have hB_eq : M.A + 2 = M.B := edwardsToMontgomery_A_add_two E h2
  have hd_eq : M.A - 2 = M.B * E.d := edwardsToMontgomery_A_sub_two E h2
  have h00_ns : W.toAffine.Nonsingular 0 0 := by
    have hM0 : M.Equation 0 0 := by simp [MontgomeryCurve.Equation]
    simpa [zero_div] using M.toWeierstrass_nonsingular_div h2 hM0
  have hsymm00 : (edwardsEquivWeierstrass E h2 hd).symm (.some 0 0 h00_ns) =
      edwardsOrder2Point E := by
    rw [edwardsEquivWeierstrass_symm_some]
    simp [montgomeryToEdwardsPt]
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, edwardsEquivWeierstrass_symm_zero,
      E.zero_add hd]
  | some X₁ Y₁ h₁ =>
    cases Q with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, edwardsEquivWeierstrass_symm_zero,
        E.add_zero hd]
    | some X₂ Y₂ h₂ =>
      by_cases hneg : WeierstrassCurve.Affine.Point.some X₁ Y₁ h₁ = -(.some X₂ Y₂ h₂)
      · rw [hneg, neg_add_cancel, edwardsEquivWeierstrass_symm_zero,
          edwardsEquivWeierstrass_symm_neg, E.neg_add_cancel hd]
      have hM₁ : M.Equation (M.B * X₁) (M.B * Y₁) := (M.equation_iff_toWeierstrass X₁ Y₁).mpr h₁.1
      have hM₂ : M.Equation (M.B * X₂) (M.B * Y₂) := (M.equation_iff_toWeierstrass X₂ Y₂).mpr h₂.1
      by_cases hX₁ : X₁ = 0
      · have hY₁ : Y₁ = 0 :=
          (mul_eq_zero.mp ((mont_v_eq_zero_iff E h2 hd hM₁).mpr
            (by rw [hX₁, mul_zero]))).resolve_left hB0
        subst hX₁ hY₁
        have hsymm1' : (edwardsEquivWeierstrass E h2 hd).symm (.some 0 0 h₁) =
            edwardsOrder2Point E := hsymm00
        rw [hsymm1']
        exact edwardsEquivWeierstrass_symm_add_order2 E h2 hd h₁ (.some X₂ Y₂ h₂)
      by_cases hX₂ : X₂ = 0
      · have hY₂ : Y₂ = 0 :=
          (mul_eq_zero.mp ((mont_v_eq_zero_iff E h2 hd hM₂).mpr
            (by rw [hX₂, mul_zero]))).resolve_left hB0
        subst hX₂ hY₂
        have hsymm2' : (edwardsEquivWeierstrass E h2 hd).symm (.some 0 0 h₂) =
            edwardsOrder2Point E := hsymm00
        rw [add_comm, E.add_comm hd, hsymm2']
        exact edwardsEquivWeierstrass_symm_add_order2 E h2 hd h₂ (.some X₁ Y₁ h₁)
      let u₁ := M.B * X₁
      let v₁ := M.B * Y₁
      let u₂ := M.B * X₂
      let v₂ := M.B * Y₂
      have hu₁ : u₁ ≠ 0 := mul_ne_zero hB0 hX₁
      have hv₁ : v₁ ≠ 0 := fun hv => hu₁ ((mont_v_eq_zero_iff E h2 hd hM₁).mp hv)
      have hu₂ : u₂ ≠ 0 := mul_ne_zero hB0 hX₂
      have hv₂ : v₂ ≠ 0 := fun hv => hu₂ ((mont_v_eq_zero_iff E h2 hd hM₂).mp hv)
      have hu₁1 : u₁ + 1 ≠ 0 := fun h0 => mont_u_ne_neg_one E h2 hd hM₁ (by linear_combination h0)
      have hu₂1 : u₂ + 1 ≠ 0 := fun h0 => mont_u_ne_neg_one E h2 hd hM₂ (by linear_combination h0)
      have hsymm1 : (edwardsEquivWeierstrass E h2 hd).symm (.some X₁ Y₁ h₁) =
          ⟨u₁ / v₁, (u₁ - 1) / (u₁ + 1), edwards_equation_of_mont E h2 hM₁ hv₁ hu₁1⟩ := by
        rw [edwardsEquivWeierstrass_symm_some,
          montgomeryToEdwardsPt_some_of_ne_zero E h2 hd _ hv₁ hu₁1]
      have hsymm2 : (edwardsEquivWeierstrass E h2 hd).symm (.some X₂ Y₂ h₂) =
          ⟨u₂ / v₂, (u₂ - 1) / (u₂ + 1), edwards_equation_of_mont E h2 hM₂ hv₂ hu₂1⟩ := by
        rw [edwardsEquivWeierstrass_symm_some,
          montgomeryToEdwardsPt_some_of_ne_zero E h2 hd _ hv₂ hu₂1]
      by_cases hXeq : X₁ = X₂
      · subst hXeq
        have hYeq : Y₁ = Y₂ := by
          have hsq : v₁ ^ 2 = v₂ ^ 2 := by
            apply mul_left_cancel₀ hB0
            have h1' : M.B * v₁ ^ 2 = u₁ ^ 3 + M.A * u₁ ^ 2 + u₁ := hM₁
            have h2' : M.B * v₂ ^ 2 = u₁ ^ 3 + M.A * u₁ ^ 2 + u₁ := hM₂
            linear_combination h1' - h2'
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · exact mul_left_cancel₀ hB0 h
          · exfalso
            apply hneg
            have hYneg : Y₁ = -Y₂ := mul_left_cancel₀ hB0 (by linear_combination h)
            subst hYneg
            rw [WeierstrassCurve.Affine.Point.neg_some]
            congr 1
            simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
              mont_toWeierstrass_a₁, mont_toWeierstrass_a₃]
        subst hYeq
        have hY₁ : Y₁ ≠ 0 := fun h => hv₁ (by rw [show v₁ = M.B * Y₁ from rfl, h, mul_zero])
        have hne_negY : Y₁ ≠ W.toAffine.negY X₁ Y₁ := by
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, ha₁, ha₃,
            zero_mul, sub_zero]
          intro h
          exact mul_ne_zero h2 hY₁ (by linear_combination h)
        have hsum_pt := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h₁) hne_negY
        rw [show WeierstrassCurve.Affine.Point.some X₁ Y₁ h₂ = .some X₁ Y₁ h₁ from rfl, hsum_pt,
          hsymm1]
        let X₃ := W.toAffine.addX X₁ X₁ (W.toAffine.slope X₁ X₁ Y₁ Y₁)
        let Y₃ := W.toAffine.addY X₁ X₁ Y₁ (W.toAffine.slope X₁ X₁ Y₁ Y₁)
        let h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₁ (fun hxy => hne_negY hxy.right)
        have hM₃ : M.Equation (M.B * X₃) (M.B * Y₃) := (M.equation_iff_toWeierstrass X₃ Y₃).mpr h₃.1
        let u₃ := M.B * X₃
        let v₃ := M.B * Y₃
        have hsl : W.toAffine.slope X₁ X₁ Y₁ Y₁ =
            (3 * u₁ ^ 2 + 2 * M.A * u₁ + 1) / (2 * M.B * v₁) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne_negY]
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, ha₁, ha₂, ha₃, ha₄,
            zero_mul, sub_zero, sub_neg_eq_add]
          have hX1_eq : X₁ = u₁ / M.B := by simp [u₁, hB0]
          have hY1_eq : Y₁ = v₁ / M.B := by simp [v₁, hB0]
          rw [hX1_eq, hY1_eq]
          field_simp [hB0, h2, hv₁]
          have h2i : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
          linear_combination (2 * u₁ * M.A + 3 * u₁ ^ 2 + 1) * h2i
        have hu₃_eq : u₃ = (u₁ ^ 2 - 1) ^ 2 / (4 * M.B * v₁ ^ 2) := by
          change M.B * W.toAffine.addX X₁ X₁ (W.toAffine.slope X₁ X₁ Y₁ Y₁) = _
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, ha₁, ha₂,
            zero_mul, add_zero]
          rw [hsl]
          have hX1_eq : X₁ = u₁ / M.B := by simp [u₁, hB0]
          rw [hX1_eq]
          have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
          field_simp [hB0, h2, h4, hv₁]
          have hEq : M.B * v₁ ^ 2 = u₁ ^ 3 + M.A * u₁ ^ 2 + u₁ := hM₁
          linear_combination -16 * (M.A + 2 * u₁) * hEq
        by_cases hu1_eq : u₁ = 1
        · have hu₃0 : u₃ = 0 := by rw [hu₃_eq, hu1_eq]; simp
          have hv₃0 : v₃ = 0 := (mont_v_eq_zero_iff E h2 hd hM₃).mpr hu₃0
          rw [edwardsEquivWeierstrass_symm_some,
            montgomeryToEdwardsPt_some_of_eq_zero E h2 hd _ hv₃0]
          have hv1_sq : v₁ ^ 2 = 1 := by
            apply mul_left_cancel₀ hB0
            have hEq : M.B * v₁ ^ 2 = u₁ ^ 3 + M.A * u₁ ^ 2 + u₁ := hM₁
            rw [hu1_eq] at hEq
            linear_combination hEq + hB_eq
          ext
          · simp only [edwardsOrder2Point_x, EdwardsCurve.add_x, hu1_eq, sub_self, zero_div]
            ring
          · simp only [edwardsOrder2Point_y, EdwardsCurve.add_y, hu1_eq, sub_self, zero_div]
            field_simp [hv₁]
            linear_combination -hv1_sq
        · have hu₃0 : u₃ ≠ 0 := by
            rw [hu₃_eq]
            have h4 : (4 : F) ≠ 0 := by
              rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
            have hnum : u₁ ^ 2 - 1 ≠ 0 := by
              rw [show u₁ ^ 2 - 1 = (u₁ - 1) * (u₁ + 1) by ring]
              exact mul_ne_zero (sub_ne_zero.mpr hu1_eq) hu₁1
            exact div_ne_zero (pow_ne_zero 2 hnum)
              (mul_ne_zero (mul_ne_zero h4 hB0) (pow_ne_zero 2 hv₁))
          have hv₃0 : v₃ ≠ 0 := fun hv => hu₃0 ((mont_v_eq_zero_iff E h2 hd hM₃).mp hv)
          have hu₃1 : u₃ + 1 ≠ 0 := fun h0 =>
            mont_u_ne_neg_one E h2 hd hM₃ (by linear_combination h0)
          rw [edwardsEquivWeierstrass_symm_some,
            montgomeryToEdwardsPt_some_of_ne_zero E h2 hd _ hv₃0 hu₃1]
          have hden_ed := E.denom_ne_zero hd
            ⟨u₁ / v₁, (u₁ - 1) / (u₁ + 1), edwards_equation_of_mont E h2 hM₁ hv₁ hu₁1⟩
            ⟨u₁ / v₁, (u₁ - 1) / (u₁ + 1), edwards_equation_of_mont E h2 hM₁ hv₁ hu₁1⟩
          have hid := double_edwards_identities M.A M.B u₁ v₁ hB0 hB_eq hM₁
          have hv₃_eq : v₃ = -(((3 * u₁ ^ 2 + 2 * M.A * u₁ + 1) *
              ((u₁ ^ 2 - 1) ^ 2 - u₁ * (4 * M.B * v₁ ^ 2)) +
              2 * M.B * v₁ ^ 2 * (4 * M.B * v₁ ^ 2)) / (2 * M.B * v₁ * (4 * M.B * v₁ ^ 2))) := by
            simp only [v₃, Y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, WeierstrassCurve.toAffine, ha₁, ha₃,
              zero_mul, sub_zero]
            change M.B * -(W.toAffine.slope X₁ X₁ Y₁ Y₁ * (X₃ - X₁) + Y₁) = _
            have hX3_eq : X₃ = u₃ / M.B := by simp [u₃, hB0]
            have hX1_eq : X₁ = u₁ / M.B := by simp [u₁, hB0]
            have hY1_eq : Y₁ = v₁ / M.B := by simp [v₁, hB0]
            rw [hsl, hX3_eq, hX1_eq, hY1_eq, hu₃_eq]
            have h4 : (4 : F) ≠ 0 := by
              rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
            field_simp [hB0, h2, h4, hv₁]
          have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
          have hEd : E.d = (M.A - 2) / M.B := eq_div_of_mul_eq hB0 (by linear_combination -hd_eq)
          have hex_den : M.B * v₁ ^ 2 * (u₁ + 1) ^ 2 + (M.A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2 ≠ 0 := by
            intro h0
            apply hden_ed.1
            dsimp only
            rw [hEd]
            field_simp [hB0, hv₁, hu₁1]
            linear_combination h0
          have hey_den : M.B * v₁ ^ 2 * (u₁ + 1) ^ 2 - (M.A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2 ≠ 0 := by
            intro h0
            apply hden_ed.2
            dsimp only
            rw [hEd]
            field_simp [hB0, hv₁, hu₁1]
            linear_combination h0
          ext
          · simp only [EdwardsCurve.add_x]
            have hrhs : (u₁ / v₁ * ((u₁ - 1) / (u₁ + 1)) + u₁ / v₁ * ((u₁ - 1) / (u₁ + 1))) /
                (1 + E.d * (u₁ / v₁) * (u₁ / v₁) * ((u₁ - 1) / (u₁ + 1)) *
                  ((u₁ - 1) / (u₁ + 1))) =
                M.B * (2 * u₁ * v₁ * (u₁ - 1) * (u₁ + 1)) /
                  (M.B * v₁ ^ 2 * (u₁ + 1) ^ 2 + (M.A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2) := by
              rw [hEd]
              field_simp [hB0, hv₁, hu₁1, hex_den]
              ring
            have hden4 : 4 * M.B * v₁ ^ 2 ≠ 0 :=
              mul_ne_zero (mul_ne_zero h4 hB0) (pow_ne_zero 2 hv₁)
            have h2Bv : 2 * M.B * v₁ ≠ 0 := mul_ne_zero (mul_ne_zero h2 hB0) hv₁
            rw [hrhs, div_eq_div_iff hv₃0 hex_den, hu₃_eq, hv₃_eq]
            apply mul_right_cancel₀ (mul_ne_zero h2Bv hden4)
            have hL : (u₁ ^ 2 - 1) ^ 2 / (4 * M.B * v₁ ^ 2) *
                (M.B * v₁ ^ 2 * (u₁ + 1) ^ 2 + (M.A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2) *
                (2 * M.B * v₁ * (4 * M.B * v₁ ^ 2)) =
                2 * M.B * v₁ * (u₁ ^ 2 - 1) ^ 2 *
                  (M.B * v₁ ^ 2 * (u₁ + 1) ^ 2 + (M.A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2) := by
              field_simp [hden4]
            have hR : M.B * (2 * u₁ * v₁ * (u₁ - 1) * (u₁ + 1)) *
                -(((3 * u₁ ^ 2 + 2 * M.A * u₁ + 1) *
                    ((u₁ ^ 2 - 1) ^ 2 - u₁ * (4 * M.B * v₁ ^ 2)) +
                  2 * M.B * v₁ ^ 2 * (4 * M.B * v₁ ^ 2)) /
                  (2 * M.B * v₁ * (4 * M.B * v₁ ^ 2))) *
                (2 * M.B * v₁ * (4 * M.B * v₁ ^ 2)) =
                -((3 * u₁ ^ 2 + 2 * M.A * u₁ + 1) *
                    ((u₁ ^ 2 - 1) ^ 2 - u₁ * (4 * M.B * v₁ ^ 2)) +
                  2 * M.B * v₁ ^ 2 * (4 * M.B * v₁ ^ 2)) * M.B *
                  (2 * u₁ * v₁ * (u₁ - 1) * (u₁ + 1)) := by
              have h2Bvd : 2 * M.B * v₁ * (4 * M.B * v₁ ^ 2) ≠ 0 := mul_ne_zero h2Bv hden4
              rw [mul_neg, neg_mul, mul_assoc, div_mul_cancel₀ _ h2Bvd]
              ring
            rw [hL, hR]
            exact hid.1
          · simp only [EdwardsCurve.add_y]
            have hrhs : ((u₁ - 1) / (u₁ + 1) * ((u₁ - 1) / (u₁ + 1)) - u₁ / v₁ * (u₁ / v₁)) /
                (1 - E.d * (u₁ / v₁) * (u₁ / v₁) * ((u₁ - 1) / (u₁ + 1)) *
                  ((u₁ - 1) / (u₁ + 1))) =
                (M.B * v₁ ^ 2 * (u₁ - 1) ^ 2 - M.B * u₁ ^ 2 * (u₁ + 1) ^ 2) /
                  (M.B * v₁ ^ 2 * (u₁ + 1) ^ 2 - (M.A - 2) * u₁ ^ 2 * (u₁ - 1) ^ 2) := by
              rw [hEd]
              field_simp [hB0, hv₁, hu₁1, hey_den]
            rw [hrhs, div_eq_div_iff hu₃1 hey_den, hu₃_eq]
            field_simp [hB0, h2, h4, hv₁]
            linear_combination hid.2
      · have hdu : u₁ - u₂ ≠ 0 := by
          rw [show u₁ - u₂ = M.B * (X₁ - X₂) by simp [u₁, u₂]; ring]
          exact mul_ne_zero hB0 (sub_ne_zero.mpr hXeq)
        have hsum_pt := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hXeq
        let X₃ := W.toAffine.addX X₁ X₂ (W.toAffine.slope X₁ X₂ Y₁ Y₂)
        let Y₃ := W.toAffine.addY X₁ X₂ Y₁ (W.toAffine.slope X₁ X₂ Y₁ Y₂)
        let h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hXeq hxy.left)
        by_cases hX₃ : X₃ = 0
        · have hM₃ : M.Equation (M.B * X₃) (M.B * Y₃) :=
            (M.equation_iff_toWeierstrass X₃ Y₃).mpr h₃.1
          have hY₃ : Y₃ = 0 :=
            (mul_eq_zero.mp ((mont_v_eq_zero_iff E h2 hd hM₃).mpr
              (by rw [hX₃, mul_zero]))).resolve_left hB0
          have hPQ00 : WeierstrassCurve.Affine.Point.some X₁ Y₁ h₁ + .some X₂ Y₂ h₂ =
              .some 0 0 h00_ns := by
            rw [hsum_pt]
            change WeierstrassCurve.Affine.Point.some X₃ Y₃ h₃ = .some 0 0 h00_ns
            congr 1
          have hQ_eq : WeierstrassCurve.Affine.Point.some X₂ Y₂ h₂ =
              .some 0 0 h00_ns + -(.some X₁ Y₁ h₁) := by
            rw [← hPQ00]
            abel
          rw [hPQ00, hQ_eq, hsymm00, edwardsEquivWeierstrass_symm_add_order2,
            edwardsEquivWeierstrass_symm_neg, hsymm1, edwards_add_order2Point]
          ext
          · simp [EdwardsCurve.add_x]
          · simp only [edwardsOrder2Point_y, EdwardsCurve.add_y, EdwardsCurve.neg_x,
              EdwardsCurve.neg_y, neg_neg]
            have hEqE := edwards_equation_of_mont E h2 hM₁ hv₁ hu₁1
            rw [EdwardsCurve.Equation] at hEqE
            have hden := (E.denom_ne_zero hd
              ⟨u₁ / v₁, (u₁ - 1) / (u₁ + 1), edwards_equation_of_mont E h2 hM₁ hv₁ hu₁1⟩
              ⟨u₁ / v₁, -((u₁ - 1) / (u₁ + 1)), by
                simpa [EdwardsCurve.Equation] using edwards_equation_of_mont E h2 hM₁ hv₁ hu₁1⟩).2
            dsimp only at hden ⊢
            rw [eq_div_iff (by intro h0; exact hden (by linear_combination h0))]
            linear_combination hEqE
        · rw [hsum_pt, hsymm1, hsymm2]
          have hM₃ : M.Equation (M.B * X₃) (M.B * Y₃) :=
            (M.equation_iff_toWeierstrass X₃ Y₃).mpr h₃.1
          let u₃ := M.B * X₃
          let v₃ := M.B * Y₃
          have hu₃0 : u₃ ≠ 0 := mul_ne_zero hB0 hX₃
          have hv₃0 : v₃ ≠ 0 := fun hv => hu₃0 ((mont_v_eq_zero_iff E h2 hd hM₃).mp hv)
          have hu₃1 : u₃ + 1 ≠ 0 := fun h0 =>
            mont_u_ne_neg_one E h2 hd hM₃ (by linear_combination h0)
          rw [edwardsEquivWeierstrass_symm_some,
            montgomeryToEdwardsPt_some_of_ne_zero E h2 hd _ hv₃0 hu₃1]
          have hsl : W.toAffine.slope X₁ X₂ Y₁ Y₂ = (v₁ - v₂) / (u₁ - u₂) := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hXeq]
            have hX1_eq : X₁ = u₁ / M.B := by simp [u₁, hB0]
            have hY1_eq : Y₁ = v₁ / M.B := by simp [v₁, hB0]
            have hX2_eq : X₂ = u₂ / M.B := by simp [u₂, hB0]
            have hY2_eq : Y₂ = v₂ / M.B := by simp [v₂, hB0]
            rw [hX1_eq, hY1_eq, hX2_eq, hY2_eq]
            field_simp [hB0, hdu]
          let u₃n := (u₁ + u₂) * (u₁ * u₂ + 1) + 2 * M.A * u₁ * u₂ - 2 * M.B * v₁ * v₂
          let v₃n := -((v₁ - v₂) * (u₃n - u₁ * (u₁ - u₂) ^ 2) + v₁ * (u₁ - u₂) ^ 3)
          have hu₃_eq : u₃ = u₃n / (u₁ - u₂) ^ 2 := by
            simp only [u₃, X₃, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, ha₁, ha₂,
              zero_mul, add_zero]
            rw [hsl]
            have hX1_eq : X₁ = u₁ / M.B := by simp [u₁, hB0]
            have hX2_eq : X₂ = u₂ / M.B := by simp [u₂, hB0]
            rw [hX1_eq, hX2_eq]
            field_simp [hB0, hdu]
            have h1' : M.B * v₁ ^ 2 = u₁ ^ 3 + M.A * u₁ ^ 2 + u₁ := hM₁
            have h2' : M.B * v₂ ^ 2 = u₂ ^ 3 + M.A * u₂ ^ 2 + u₂ := hM₂
            dsimp only [u₃n]
            linear_combination h1' + h2'
          have hv₃_eq : v₃ = v₃n / (u₁ - u₂) ^ 3 := by
            simp only [v₃, Y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, WeierstrassCurve.toAffine, ha₁, ha₃,
              zero_mul, sub_zero]
            change M.B * -(W.toAffine.slope X₁ X₂ Y₁ Y₂ * (X₃ - X₁) + Y₁) = _
            have hX3_eq : X₃ = u₃ / M.B := by simp [u₃, hB0]
            have hX1_eq : X₁ = u₁ / M.B := by simp [u₁, hB0]
            have hY1_eq : Y₁ = v₁ / M.B := by simp [v₁, hB0]
            rw [hsl, hX3_eq, hX1_eq, hY1_eq, hu₃_eq]
            dsimp only [v₃n]
            field_simp [hB0, hdu]
          have hden_ed := E.denom_ne_zero hd
            ⟨u₁ / v₁, (u₁ - 1) / (u₁ + 1), edwards_equation_of_mont E h2 hM₁ hv₁ hu₁1⟩
            ⟨u₂ / v₂, (u₂ - 1) / (u₂ + 1), edwards_equation_of_mont E h2 hM₂ hv₂ hu₂1⟩
          have hEd : E.d = (M.A - 2) / M.B := eq_div_of_mul_eq hB0 (by linear_combination -hd_eq)
          have hex_den : M.B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) +
              (M.A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1) ≠ 0 := by
            intro h0
            apply hden_ed.1
            dsimp only
            rw [hEd]
            field_simp [hB0, hv₁, hv₂, hu₁1, hu₂1]
            linear_combination h0
          have hey_den : M.B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) -
              (M.A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1) ≠ 0 := by
            intro h0
            apply hden_ed.2
            dsimp only
            rw [hEd]
            field_simp [hB0, hv₁, hv₂, hu₁1, hu₂1]
            linear_combination h0
          ext
          · simp only [EdwardsCurve.add_x]
            have hrhs : (u₁ / v₁ * ((u₂ - 1) / (u₂ + 1)) + u₂ / v₂ * ((u₁ - 1) / (u₁ + 1))) /
                (1 + E.d * (u₁ / v₁) * (u₂ / v₂) * ((u₁ - 1) / (u₁ + 1)) *
                  ((u₂ - 1) / (u₂ + 1))) =
                M.B * (u₁ * v₂ * (u₂ - 1) * (u₁ + 1) + u₂ * v₁ * (u₁ - 1) * (u₂ + 1)) /
                  (M.B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) +
                    (M.A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)) := by
              rw [hEd]
              field_simp [hB0, hv₁, hv₂, hu₁1, hu₂1, hex_den]
            rw [hrhs, div_eq_div_iff hv₃0 hex_den, hu₃_eq, hv₃_eq]
            field_simp [hdu]
            linear_combination chord_edwards_x_identity M.A M.B u₁ v₁ u₂ v₂ hB0 hB_eq hM₁ hM₂
          · simp only [EdwardsCurve.add_y]
            have hrhs : ((u₁ - 1) / (u₁ + 1) * ((u₂ - 1) / (u₂ + 1)) - u₁ / v₁ * (u₂ / v₂)) /
                (1 - E.d * (u₁ / v₁) * (u₂ / v₂) * ((u₁ - 1) / (u₁ + 1)) *
                  ((u₂ - 1) / (u₂ + 1))) =
                (M.B * v₁ * v₂ * (u₁ - 1) * (u₂ - 1) - M.B * u₁ * u₂ * (u₁ + 1) * (u₂ + 1)) /
                  (M.B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) -
                    (M.A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)) := by
              rw [hEd]
              field_simp [hB0, hv₁, hv₂, hu₁1, hu₂1, hey_den]
            rw [hrhs, div_eq_div_iff hu₃1 hey_den, hu₃_eq]
            field_simp [hdu]
            linear_combination chord_edwards_y_identity M.A M.B u₁ v₁ u₂ v₂ hB0 hB_eq hM₁ hM₂

/-- Associativity of the unified Edwards addition law `EdwardsCurve.add` over **any** field `F`
whenever `¬ IsSquare E.d`. Proved via the birational group isomorphism to
`WeierstrassCurve.Affine.Point` when `(2 : F) ≠ 0`, and directly in characteristic `2` using
`EdwardsCurve.mul_xy_eq_zero_of_two_eq_zero`. -/
theorem edwardsCurve_add_assoc (hd : ¬ IsSquare E.d) (P Q R : E.Point) :
    E.add hd (E.add hd P Q) R = E.add hd P (E.add hd Q R) := by
  classical
  by_cases h2 : (2 : F) = 0
  · have hchar (S : E.Point) : S = E.zero ∨ S = E.order4Point := by
      have hxy := E.mul_xy_eq_zero_of_two_eq_zero h2 hd S
      have heq : S.x ^ 2 + S.y ^ 2 = 1 + E.d * S.x ^ 2 * S.y ^ 2 := S.eq
      rcases mul_eq_zero.mp hxy with hx | hy
      · left
        have hy2 : (S.y - 1) ^ 2 = 0 := by
          linear_combination heq + (1 - S.y) * h2 + (E.d * S.y ^ 2 * S.x - S.x) * hx
        have hy1 : S.y = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hy2)
        ext
        · simpa using hx
        · simpa using hy1
      · right
        have hx2 : (S.x - 1) ^ 2 = 0 := by
          linear_combination heq + (1 - S.x) * h2 + (E.d * S.x ^ 2 * S.y - S.y) * hy
        have hx1 : S.x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx2)
        ext
        · simpa using hx1
        · simpa using hy
    have h44 : E.add hd E.order4Point E.order4Point = E.zero := by
      ext
      · simp [EdwardsCurve.add_x]
      · simp only [EdwardsCurve.add_y, EdwardsCurve.order4Point_x, EdwardsCurve.order4Point_y,
          EdwardsCurve.zero_y]
        linear_combination -h2
    rcases hchar P with rfl | rfl <;> rcases hchar Q with rfl | rfl <;>
      rcases hchar R with rfl | rfl <;>
      simp [E.zero_add, E.add_zero, h44]
  · set e := edwardsEquivWeierstrass E h2 hd
    have hadd (A B : E.Point) : e (E.add hd A B) = e A + e B := by
      apply e.symm.injective
      rw [Equiv.symm_apply_apply, edwardsEquivWeierstrass_symm_add E h2 hd,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply e.injective
    rw [hadd, hadd, hadd, hadd, add_assoc]

/-- Bundled abelian group carrier on the points of an `EdwardsCurve R` with non-square `E.d`,
avoiding orphan instances on upstream `EdwardsCurve.Point`. -/
@[ext]
structure EdwardsPoint {R : Type*} [CommRing R] (E : EdwardsCurve R) (hd : ¬ IsSquare E.d) where
  /-- The underlying `CslibFrontier` `EdwardsCurve.Point`. -/
  pt : E.Point

namespace EdwardsPoint

/-- The `x`-coordinate of an `EdwardsPoint`. -/
def x {R : Type*} [CommRing R] {E : EdwardsCurve R} {hd : ¬ IsSquare E.d}
    (P : EdwardsPoint E hd) : R :=
  P.pt.x

/-- The `y`-coordinate of an `EdwardsPoint`. -/
def y {R : Type*} [CommRing R] {E : EdwardsCurve R} {hd : ¬ IsSquare E.d}
    (P : EdwardsPoint E hd) : R :=
  P.pt.y

/-- `x` of `⟨pt⟩` is `pt.x`. -/
@[simp] theorem x_mk {R : Type*} [CommRing R] {E : EdwardsCurve R} {hd : ¬ IsSquare E.d}
    (pt : E.Point) : (⟨pt⟩ : EdwardsPoint E hd).x = pt.x := by
  rfl

/-- `y` of `⟨pt⟩` is `pt.y`. -/
@[simp] theorem y_mk {R : Type*} [CommRing R] {E : EdwardsCurve R} {hd : ¬ IsSquare E.d}
    (pt : E.Point) : (⟨pt⟩ : EdwardsPoint E hd).y = pt.y := by
  rfl

variable {E} {hd : ¬ IsSquare E.d}

instance : Zero (EdwardsPoint E hd) := ⟨⟨E.zero⟩⟩

instance : Add (EdwardsPoint E hd) := ⟨fun P Q => ⟨E.add hd P.pt Q.pt⟩⟩

instance : Neg (EdwardsPoint E hd) := ⟨fun P => ⟨E.neg P.pt⟩⟩

instance : AddCommGroup (EdwardsPoint E hd) where
  add_assoc P Q R := EdwardsPoint.ext (edwardsCurve_add_assoc E hd P.pt Q.pt R.pt)
  zero_add P := EdwardsPoint.ext (E.zero_add hd P.pt)
  add_zero P := EdwardsPoint.ext (E.add_zero hd P.pt)
  add_comm P Q := EdwardsPoint.ext (E.add_comm hd P.pt Q.pt)
  neg_add_cancel P := EdwardsPoint.ext (E.neg_add_cancel hd P.pt)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `zero` wraps `E.zero`. -/
@[simp] theorem zero_pt : (0 : EdwardsPoint E hd).pt = E.zero := by
  rfl

/-- Addition wraps `E.add hd`. -/
@[simp] theorem add_pt (P Q : EdwardsPoint E hd) : (P + Q).pt = E.add hd P.pt Q.pt := by
  rfl

/-- Negation wraps `E.neg`. -/
@[simp] theorem neg_pt (P : EdwardsPoint E hd) : (-P).pt = E.neg P.pt := by
  rfl

/-- The `x`-coordinate of `0` is `0`. -/
@[simp] theorem x_zero : (0 : EdwardsPoint E hd).x = 0 := by
  simp [x]

/-- The `y`-coordinate of `0` is `1`. -/
@[simp] theorem y_zero : (0 : EdwardsPoint E hd).y = 1 := by
  simp [y]

end EdwardsPoint

/-- Explicit additive group isomorphism between `EdwardsPoint E hd` and
`(edwardsToMontgomery E h2).toWeierstrass.toAffine.Point` when `2 ≠ 0` and `¬ IsSquare E.d`. -/
noncomputable def edwardsPointEquivWeierstrass [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) :
    EdwardsPoint E hd ≃+ (edwardsToMontgomery E h2).toWeierstrass.toAffine.Point where
  toFun P := edwardsEquivWeierstrass E h2 hd P.pt
  invFun Q := ⟨(edwardsEquivWeierstrass E h2 hd).symm Q⟩
  left_inv P := EdwardsPoint.ext ((edwardsEquivWeierstrass E h2 hd).left_inv P.pt)
  right_inv Q := (edwardsEquivWeierstrass E h2 hd).right_inv Q
  map_add' P Q := by
    apply (edwardsEquivWeierstrass E h2 hd).symm.injective
    rw [EdwardsPoint.add_pt, Equiv.symm_apply_apply, edwardsEquivWeierstrass_symm_add E h2 hd,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end EdwardsGroupLaw

/-! ### Twisted Edwards curves (`a x² + y² = 1 + d x² y²`) -/

/-- A twisted Edwards curve `a x² + y² = 1 + d x² y²` over a commutative ring `R`
(`main.tex:110`, citing Bernstein–Birkner–Joye–Lange–Peters 2008), generalizing untwisted
Edwards curves (`a = 1`) and covering Ed25519 (`a = -1`). -/
@[ext]
structure TwistedEdwardsCurve (R : Type*) [CommRing R] where
  /-- The twist parameter `a` in `a x² + y² = 1 + d x² y²`. -/
  a : R
  /-- The curve parameter `d` in `a x² + y² = 1 + d x² y²`. -/
  d : R
  /-- Non-degeneracy condition `a ≠ 0`. -/
  a_ne_zero : a ≠ 0
  /-- Non-degeneracy condition `d ≠ 0`. -/
  d_ne_zero : d ≠ 0
  /-- Non-degeneracy condition `a ≠ d`. -/
  a_ne_d : a ≠ d

namespace TwistedEdwardsCurve

variable {R : Type*} [CommRing R] (T : TwistedEdwardsCurve R)

/-- The affine twisted Edwards equation `a x² + y² = 1 + d x² y²`. -/
def Equation (x y : R) : Prop :=
  T.a * x ^ 2 + y ^ 2 = 1 + T.d * x ^ 2 * y ^ 2

/-- Characterization of `TwistedEdwardsCurve.Equation`. -/
theorem equation_iff (x y : R) :
    T.Equation x y ↔ T.a * x ^ 2 + y ^ 2 = 1 + T.d * x ^ 2 * y ^ 2 :=
  Iff.rfl

/-- An affine point `(x, y)` on the twisted Edwards curve `T`. -/
@[ext]
structure Point where
  /-- The `x`-coordinate. -/
  x : R
  /-- The `y`-coordinate. -/
  y : R
  /-- Proof that `(x, y)` lies on `T`. -/
  eq : T.Equation x y

end TwistedEdwardsCurve

section TwistedEdwardsGroup

variable {F : Type*} [Field F] (T : TwistedEdwardsCurve F)

/-- Rescaling `x ↦ c * x` (with `c ^ 2 = T.a`) transforms `T` into the untwisted
`EdwardsCurve F` with parameter `d / a`. -/
noncomputable def TwistedEdwardsCurve.toEdwards : EdwardsCurve F where
  d := T.d / T.a
  d_ne_zero := div_ne_zero T.d_ne_zero T.a_ne_zero
  d_ne_one := fun h => T.a_ne_d ((div_eq_one_iff_eq T.a_ne_zero).mp h).symm

/-- If `a = c ^ 2` is a square and `d` is a non-square, then `d / a` is also a non-square. -/
theorem TwistedEdwardsCurve.d_div_a_not_square {c : F} (hc : c ^ 2 = T.a) (hd : ¬ IsSquare T.d) :
    ¬ IsSquare T.toEdwards.d := by
  rintro ⟨r, hr⟩
  refine hd ⟨c * r, ?_⟩
  have h1 : T.d / T.a = r * r := hr
  have h2 : T.d = T.a * (r * r) := by
    rw [← h1]
    field_simp [T.a_ne_zero]
  rw [h2, ← hc]
  ring

/-- Complete twisted Edwards point carrier equipped with its abelian group law induced by the
isomorphism `(x, y) ↦ (c * x, y)` to `EdwardsPoint T.toEdwards`. -/
@[ext]
structure TwistedEdwardsPoint {R : Type*} [CommRing R] (T : TwistedEdwardsCurve R)
    {c : R} (hc : c ^ 2 = T.a) (hd : ¬ IsSquare T.d) where
  /-- The underlying affine point on `T`. -/
  pt : T.Point

namespace TwistedEdwardsPoint

/-- The `x`-coordinate of a `TwistedEdwardsPoint`. -/
def x {R : Type*} [CommRing R] {T : TwistedEdwardsCurve R} {c : R} {hc : c ^ 2 = T.a}
    {hd : ¬ IsSquare T.d} (P : TwistedEdwardsPoint T hc hd) : R :=
  P.pt.x

/-- The `y`-coordinate of a `TwistedEdwardsPoint`. -/
def y {R : Type*} [CommRing R] {T : TwistedEdwardsCurve R} {c : R} {hc : c ^ 2 = T.a}
    {hd : ¬ IsSquare T.d} (P : TwistedEdwardsPoint T hc hd) : R :=
  P.pt.y

/-- `x` of `⟨pt⟩` is `pt.x`. -/
@[simp] theorem x_mk {R : Type*} [CommRing R] {T : TwistedEdwardsCurve R} {c : R}
    {hc : c ^ 2 = T.a} {hd : ¬ IsSquare T.d} (pt : T.Point) :
    (⟨pt⟩ : TwistedEdwardsPoint T hc hd).x = pt.x := by
  rfl

/-- `y` of `⟨pt⟩` is `pt.y`. -/
@[simp] theorem y_mk {R : Type*} [CommRing R] {T : TwistedEdwardsCurve R} {c : R}
    {hc : c ^ 2 = T.a} {hd : ¬ IsSquare T.d} (pt : T.Point) :
    (⟨pt⟩ : TwistedEdwardsPoint T hc hd).y = pt.y := by
  rfl

variable {T} {c : F} {hc : c ^ 2 = T.a} {hd : ¬ IsSquare T.d}

private lemma c_ne_zero (T : TwistedEdwardsCurve F) {c : F} (hc : c ^ 2 = T.a) : c ≠ 0 :=
  fun h0 => T.a_ne_zero (by rw [← hc, h0]; ring)

/-- Bijection `(x, y) ↦ (c * x, y)` from `TwistedEdwardsPoint T hc hd` to
`EdwardsPoint T.toEdwards (T.d_div_a_not_square hc hd)`. -/
noncomputable def equivEdwards :
    TwistedEdwardsPoint T hc hd ≃ EdwardsPoint T.toEdwards (T.d_div_a_not_square hc hd) where
  toFun P :=
    ⟨⟨c * P.pt.x, P.pt.y, by
      have heq : T.a * P.pt.x ^ 2 + P.pt.y ^ 2 = 1 + T.d * P.pt.x ^ 2 * P.pt.y ^ 2 := P.pt.eq
      rw [EdwardsCurve.Equation, show T.toEdwards.d = T.d / T.a from rfl]
      have ha : T.a ≠ 0 := T.a_ne_zero
      field_simp [ha]
      linear_combination T.a * heq + (P.pt.x ^ 2 * T.a - P.pt.x ^ 2 * P.pt.y ^ 2 * T.d) * hc⟩⟩
  invFun Q :=
    ⟨⟨Q.pt.x / c, Q.pt.y, by
      have heq : Q.pt.x ^ 2 + Q.pt.y ^ 2 = 1 + (T.d / T.a) * Q.pt.x ^ 2 * Q.pt.y ^ 2 := Q.pt.eq
      rw [TwistedEdwardsCurve.equation_iff]
      have ha : T.a ≠ 0 := T.a_ne_zero
      have hc0 : c ≠ 0 := c_ne_zero T hc
      rw [← hc] at heq ⊢
      field_simp [hc0] at heq ⊢
      linear_combination heq⟩⟩
  left_inv P := by
    apply TwistedEdwardsPoint.ext
    ext
    · dsimp only
      exact mul_div_cancel_left₀ P.pt.x (c_ne_zero T hc)
    · rfl
  right_inv Q := by
    apply EdwardsPoint.ext
    ext
    · dsimp only
      exact mul_div_cancel₀ Q.pt.x (c_ne_zero T hc)
    · rfl

/-- Complete abelian group law on `TwistedEdwardsPoint T hc hd` transferred across
`(x, y) ↦ (c * x, y)`. -/
noncomputable instance : AddCommGroup (TwistedEdwardsPoint T hc hd) :=
  (equivEdwards (hc := hc) (hd := hd)).addCommGroup

/-- Explicit additive group isomorphism
`TwistedEdwardsPoint T hc hd ≃+ EdwardsPoint T.toEdwards`. -/
noncomputable def addEquivEdwards :
    TwistedEdwardsPoint T hc hd ≃+ EdwardsPoint T.toEdwards (T.d_div_a_not_square hc hd) where
  toEquiv := equivEdwards
  map_add' P Q := by
    change equivEdwards (equivEdwards.symm (equivEdwards P + equivEdwards Q)) = _
    exact equivEdwards.apply_symm_apply _

/-- The `x`-coordinate formula of the complete twisted Edwards addition law matches
`(x₁ y₂ + y₁ x₂) / (1 + d x₁ x₂ y₁ y₂)`. -/
theorem add_x (P Q : TwistedEdwardsPoint T hc hd) :
    (P + Q).x = (P.x * Q.y + P.y * Q.x) / (1 + T.d * P.x * Q.x * P.y * Q.y) := by
  have hc0 : c ≠ 0 := c_ne_zero T hc
  have ha : T.a ≠ 0 := T.a_ne_zero
  have hmap := congrArg EdwardsPoint.x ((addEquivEdwards (hc := hc) (hd := hd)).map_add P Q)
  simp only [addEquivEdwards, AddEquiv.coe_mk, equivEdwards, Equiv.coe_fn_mk,
    EdwardsPoint.add_pt, EdwardsPoint.x, EdwardsCurve.add_x,
    show T.toEdwards.d = T.d / T.a from rfl] at hmap
  have hden_eq : 1 + T.d / T.a * (c * P.pt.x) * (c * Q.pt.x) * P.pt.y * Q.pt.y =
      1 + T.d * P.pt.x * Q.pt.x * P.pt.y * Q.pt.y := by
    field_simp [ha]
    linear_combination T.d * P.pt.x * Q.pt.x * P.pt.y * Q.pt.y * hc
  rw [hden_eq] at hmap
  apply mul_left_cancel₀ hc0
  rw [show (P + Q).x = (P + Q).pt.x from rfl, hmap]
  simp only [x, y]
  ring

/-- The `y`-coordinate formula of the complete twisted Edwards addition law matches
`(y₁ y₂ - a x₁ x₂) / (1 - d x₁ x₂ y₁ y₂)`. -/
theorem add_y (P Q : TwistedEdwardsPoint T hc hd) :
    (P + Q).y = (P.y * Q.y - T.a * P.x * Q.x) / (1 - T.d * P.x * Q.x * P.y * Q.y) := by
  have ha : T.a ≠ 0 := T.a_ne_zero
  have hmap := congrArg EdwardsPoint.y ((addEquivEdwards (hc := hc) (hd := hd)).map_add P Q)
  simp only [addEquivEdwards, AddEquiv.coe_mk, equivEdwards, Equiv.coe_fn_mk,
    EdwardsPoint.add_pt, EdwardsPoint.y, EdwardsCurve.add_y,
    show T.toEdwards.d = T.d / T.a from rfl] at hmap
  have hnum_eq : P.pt.y * Q.pt.y - c * P.pt.x * (c * Q.pt.x) =
      P.pt.y * Q.pt.y - T.a * P.pt.x * Q.pt.x := by
    linear_combination -P.pt.x * Q.pt.x * hc
  have hden_eq : 1 - T.d / T.a * (c * P.pt.x) * (c * Q.pt.x) * P.pt.y * Q.pt.y =
      1 - T.d * P.pt.x * Q.pt.x * P.pt.y * Q.pt.y := by
    field_simp [ha]
    linear_combination -T.d * P.pt.x * Q.pt.x * P.pt.y * Q.pt.y * hc
  rw [hnum_eq, hden_eq] at hmap
  exact hmap

/-- Negation on `TwistedEdwardsPoint` negates the `x`-coordinate. -/
theorem neg_x (P : TwistedEdwardsPoint T hc hd) : (-P).x = -P.x := by
  have hc0 : c ≠ 0 := c_ne_zero T hc
  have hmap := congrArg EdwardsPoint.x ((addEquivEdwards (hc := hc) (hd := hd)).map_neg P)
  simp only [addEquivEdwards, AddEquiv.coe_mk, equivEdwards, Equiv.coe_fn_mk,
    EdwardsPoint.neg_pt, EdwardsPoint.x, EdwardsCurve.neg_x] at hmap
  simp only [x]
  exact mul_left_cancel₀ hc0 (by linear_combination hmap)

/-- Negation on `TwistedEdwardsPoint` fixes the `y`-coordinate. -/
theorem neg_y (P : TwistedEdwardsPoint T hc hd) : (-P).y = P.y := by
  have hmap := congrArg EdwardsPoint.y ((addEquivEdwards (hc := hc) (hd := hd)).map_neg P)
  simp only [addEquivEdwards, AddEquiv.coe_mk, equivEdwards, Equiv.coe_fn_mk,
    EdwardsPoint.neg_pt, EdwardsPoint.y, EdwardsCurve.neg_y] at hmap
  exact hmap

/-- Two `TwistedEdwardsPoint`s with equal `x`- and `y`-coordinates are equal. -/
theorem ext_xy {P Q : TwistedEdwardsPoint T hc hd} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  apply TwistedEdwardsPoint.ext
  ext
  · exact hx
  · exact hy

/-- The identity element of `TwistedEdwardsPoint` has `x`-coordinate `0`. -/
@[simp] theorem zero_x : (0 : TwistedEdwardsPoint T hc hd).x = 0 := by
  have hc0 : c ≠ 0 := c_ne_zero T hc
  have hmap := congrArg EdwardsPoint.x ((addEquivEdwards (hc := hc) (hd := hd)).map_zero)
  simp only [addEquivEdwards, AddEquiv.coe_mk, equivEdwards, Equiv.coe_fn_mk,
    EdwardsPoint.zero_pt, EdwardsPoint.x, EdwardsCurve.zero_x] at hmap
  exact (mul_eq_zero.mp hmap).resolve_left hc0

/-- The identity element of `TwistedEdwardsPoint` has `y`-coordinate `1`. -/
@[simp] theorem zero_y : (0 : TwistedEdwardsPoint T hc hd).y = 1 := by
  have hmap := congrArg EdwardsPoint.y ((addEquivEdwards (hc := hc) (hd := hd)).map_zero)
  simp only [addEquivEdwards, AddEquiv.coe_mk, equivEdwards, Equiv.coe_fn_mk,
    EdwardsPoint.zero_pt, EdwardsPoint.y, EdwardsCurve.zero_y] at hmap
  exact hmap

end TwistedEdwardsPoint

end TwistedEdwardsGroup

end Papers.arxiv_2505_23773

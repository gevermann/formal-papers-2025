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

public import Papers.arxiv_2505_23773.EdwardsGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elliptic Curve Forms and Concrete Prime-Order Generators (`arXiv:2505.23773`)

Formalizes the three elliptic curve forms supported by LightDSA — prime-field Weierstrass,
binary-field Koblitz, and prime-field Edwards / Twisted Edwards (`main.tex:93, 106-110, 516,
599-798`) — together with concrete non-degenerate prime-order generators for each family.

## Main definitions

* `Papers.arxiv_2505_23773.weierstrassXCoord`: affine `x`-coordinate projection on
  `WeierstrassCurve.Affine.Point`.
* `Papers.arxiv_2505_23773.koblitzCurve`: binary-field Koblitz curve
  `y² + x y = x³ + a x² + 1` realized as `WeierstrassCurve F`.
* `Papers.arxiv_2505_23773.secp13k1`: prime-field Weierstrass curve `y² = x³ + 7` over `𝔽₁₃`.
* `Papers.arxiv_2505_23773.gf8Poly`, `GF8`: binary finite field `𝔽₈ = 𝔽₂[t]/(t³ + t + 1)`.
* `Papers.arxiv_2505_23773.edwards19`: prime-field Edwards curve `x² + y² = 1 + 2 x² y²` over
  `𝔽₁₉`.
* `Papers.arxiv_2505_23773.twistedEdwards13`: twisted Edwards curve `-x² + y² = 1 + 7 x² y²`
  over `𝔽₁₃`.

## Main results

* `Papers.arxiv_2505_23773.koblitzCurve_Δ_of_char_two` and `koblitzCurve_isElliptic`: every
  binary Koblitz curve in characteristic `2` has discriminant `Δ = 1` and is elliptic.
* `Papers.arxiv_2505_23773.secp13k1_order7_witness`: concrete order-`7` generator `(7, 5)` on
  prime-field Weierstrass curve `secp13k1` over `𝔽₁₃`.
* `Papers.arxiv_2505_23773.koblitz_gf8_order7_witness`: concrete order-`7` generator `(t + 1, 0)`
  on binary-field Koblitz curve `koblitzCurve 1` over `𝔽₈`.
* `Papers.arxiv_2505_23773.edwards19_order5_witness`: concrete order-`5` generator `(4, 14)` on
  prime-field Edwards curve `edwards19` over `𝔽₁₉`.
* `Papers.arxiv_2505_23773.twistedEdwards13_order3_witness`: concrete order-`3` generator
  `(3, 5)` on twisted Edwards curve `twistedEdwards13` over `𝔽₁₃`.
-/

public section

namespace Papers.arxiv_2505_23773

/-! ### Part 1: Prime-field Weierstrass curves -/

/-- Affine `x`-coordinate projection on `WeierstrassCurve.Affine.Point`, returning `0` at the
point at infinity `.zero`. -/
def weierstrassXCoord {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.toAffine.Point → R
  | .zero => 0
  | .some x _ _ => x

/-- `weierstrassXCoord` maps the point at infinity to `0`. -/
@[simp] theorem weierstrassXCoord_zero {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    weierstrassXCoord W 0 = 0 := by
  rfl

/-- `weierstrassXCoord` maps an affine point `(x, y)` to `x`. -/
@[simp] theorem weierstrassXCoord_some {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    {x y : R} (h : W.toAffine.Nonsingular x y) :
    weierstrassXCoord W (.some x y h) = x := by
  rfl

private lemma weierstrass_add_some_of_X_ne {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h₃ : W.toAffine.Nonsingular x₃ y₃) (hx : x₁ ≠ x₂)
    (hX : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = x₃)
    (hY : W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) = y₃) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  congr 1

private lemma weierstrass_add_self_of_Y_ne {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x₁ y₁ x₃ y₃ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₃ : W.toAffine.Nonsingular x₃ y₃)
    (hy : y₁ ≠ W.toAffine.negY x₁ y₁)
    (hX : W.toAffine.addX x₁ x₁ (W.toAffine.slope x₁ x₁ y₁ y₁) = x₃)
    (hY : W.toAffine.addY x₁ x₁ y₁ (W.toAffine.slope x₁ x₁ y₁ y₁) = y₃) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  congr 1

/-- Concrete prime-field short Weierstrass curve `y² = x³ + 7` over `𝔽₁₃` (the secp256k1
equation reduced to `𝔽₁₃`, of prime order `7`). -/
def secp13k1 : WeierstrassCurve (ZMod 13) :=
  ⟨0, 0, 0, 0, 7⟩

/-- `secp13k1` has discriminant `9 ≠ 0` in `𝔽₁₃`, hence is elliptic. -/
theorem secp13k1_isElliptic : secp13k1.IsElliptic := by
  have hΔ : secp13k1.Δ = (9 : ZMod 13) := by
    simp only [secp13k1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    decide
  refine ⟨?_⟩
  rw [hΔ]
  exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩

/-- Concrete prime-field Weierstrass witness: `secp13k1` (`y² = x³ + 7` over `𝔽₁₃`) has an
explicit generator `G = (7, 5)` of exact prime additive order `7` and coordinate encoding
`ZMod.val` satisfying `coordVal (weierstrassXCoord W (2 • G)) % 7 ≠ 0`. -/
theorem secp13k1_order7_witness :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (W : WeierstrassCurve F)
      (G : W.toAffine.Point) (coordVal : F → ℕ),
      W.IsElliptic ∧ G ≠ 0 ∧ (7 : ℕ) • G = 0 ∧ addOrderOf G = 7 ∧
        coordVal (weierstrassXCoord W (2 • G)) % 7 ≠ 0 := by
  have hΔ9 : secp13k1.Δ ≠ (0 : ZMod 13) := by
    simp only [secp13k1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    decide
  have hEq1 : (5 : ZMod 13) ^ 2 + 0 * 7 * 5 + 0 * 5 = 7 ^ 3 + 0 * 7 ^ 2 + 0 * 7 + 7 := by decide
  have hEq2 : (5 : ZMod 13) ^ 2 + 0 * 8 * 5 + 0 * 5 = 8 ^ 3 + 0 * 8 ^ 2 + 0 * 8 + 7 := by decide
  have hEq3 : (8 : ZMod 13) ^ 2 + 0 * 11 * 8 + 0 * 8 = 11 ^ 3 + 0 * 11 ^ 2 + 0 * 11 + 7 := by decide
  have hEq4 : (5 : ZMod 13) ^ 2 + 0 * 11 * 5 + 0 * 5 = 11 ^ 3 + 0 * 11 ^ 2 + 0 * 11 + 7 := by decide
  have h10ne0 : (10 : ZMod 13) ≠ 0 := by decide
  have h1ne0 : (1 : ZMod 13) ≠ 0 := by decide
  have h3x7sq : (3 : ZMod 13) * 7 ^ 2 = 4 := by decide
  have h3x8sq : (3 : ZMod 13) * 8 ^ 2 = 10 := by decide
  have h5p5 : (5 : ZMod 13) + 5 = 10 := by decide
  have h4x4 : (4 : ZMod 13) * 4 = 3 := by decide
  have h10x4 : (10 : ZMod 13) * 4 = 1 := by decide
  have hx2_eq : (3 : ZMod 13) ^ 2 + 0 * 3 - 0 - 7 - 7 = 8 := by decide
  have hy2_eq : -((3 : ZMod 13) * (8 - 7) + 5) - 0 * 8 - 0 = 5 := by decide
  have hx3_eq : (0 : ZMod 13) ^ 2 + 0 * 0 - 0 - 8 - 7 = 11 := by decide
  have hy3_eq : -((0 : ZMod 13) * (11 - 8) + 5) - 0 * 11 - 0 = 8 := by decide
  have hx4_eq : (1 : ZMod 13) ^ 2 + 0 * 1 - 0 - 8 - 8 = 11 := by decide
  have hy4_eq : -((1 : ZMod 13) * (11 - 8) + 5) - 0 * 11 - 0 = 5 := by decide
  have hval8 : (8 : ZMod 13).val % 7 ≠ 0 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hinv10 : ((10 : ZMod 13)⁻¹) = 4 := inv_eq_of_mul_eq_one_right (a := (10 : ZMod 13)) h10x4
  have hG : secp13k1.toAffine.Nonsingular (7 : ZMod 13) 5 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ9,
      WeierstrassCurve.Affine.equation_iff]
    exact hEq1
  have h2G_ns : secp13k1.toAffine.Nonsingular (8 : ZMod 13) 5 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ9,
      WeierstrassCurve.Affine.equation_iff]
    exact hEq2
  have h3G_ns : secp13k1.toAffine.Nonsingular (11 : ZMod 13) 8 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ9,
      WeierstrassCurve.Affine.equation_iff]
    exact hEq3
  have h4G_ns : secp13k1.toAffine.Nonsingular (11 : ZMod 13) 5 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ9,
      WeierstrassCurve.Affine.equation_iff]
    exact hEq4
  let P1 : secp13k1.toAffine.Point := .some 7 5 hG
  let P2 : secp13k1.toAffine.Point := .some 8 5 h2G_ns
  let P3 : secp13k1.toAffine.Point := .some 11 8 h3G_ns
  let P4 : secp13k1.toAffine.Point := .some 11 5 h4G_ns
  have h5_ne : (5 : ZMod 13) ≠ secp13k1.toAffine.negY 7 5 := by
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, secp13k1]
    intro h
    exact h10ne0 (by linear_combination h)
  have h5_ne8 : (5 : ZMod 13) ≠ secp13k1.toAffine.negY 8 5 := by
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, secp13k1]
    intro h
    exact h10ne0 (by linear_combination h)
  have h8_ne7 : (8 : ZMod 13) ≠ 7 := fun h => h1ne0 (by linear_combination h)
  have hsl1 : secp13k1.toAffine.slope (7 : ZMod 13) 7 5 5 = 3 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl h5_ne]
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, secp13k1, sub_zero,
      mul_zero, zero_mul, add_zero, sub_neg_eq_add]
    rw [h3x7sq, h5p5, div_eq_mul_inv, hinv10, h4x4]
  have h2eq : P1 + P1 = P2 := by
    refine weierstrass_add_self_of_Y_ne hG h2G_ns h5_ne ?_ ?_
    · rw [hsl1]; exact hx2_eq
    · rw [hsl1, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY]
      rw [show secp13k1.toAffine.addX 7 7 3 = 8 from hx2_eq]
      exact hy2_eq
  have hsl2 : secp13k1.toAffine.slope (8 : ZMod 13) 7 5 5 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne h8_ne7]
    simp
  have h3eq : P2 + P1 = P3 := by
    refine weierstrass_add_some_of_X_ne h2G_ns hG h3G_ns h8_ne7 ?_ ?_
    · rw [hsl2]; exact hx3_eq
    · rw [hsl2, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY]
      rw [show secp13k1.toAffine.addX 8 7 0 = 11 from hx3_eq]
      exact hy3_eq
  have hsl4 : secp13k1.toAffine.slope (8 : ZMod 13) 8 5 5 = 1 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl h5_ne8]
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, secp13k1, sub_zero,
      mul_zero, zero_mul, add_zero, sub_neg_eq_add]
    rw [h3x8sq, h5p5, div_eq_mul_inv, hinv10, h10x4]
  have h4eq : P2 + P2 = P4 := by
    refine weierstrass_add_self_of_Y_ne h2G_ns h4G_ns h5_ne8 ?_ ?_
    · rw [hsl4]; exact hx4_eq
    · rw [hsl4, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY]
      rw [show secp13k1.toAffine.addX 8 8 1 = 11 from hx4_eq]
      exact hy4_eq
  have hneg : -P3 = P4 := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
  have h7 : (7 : ℕ) • P1 = 0 := by
    have hsplit : (7 : ℕ) • P1 = P3 + P4 := by
      rw [← h3eq, ← h4eq, ← h2eq]
      abel
    rw [hsplit, ← hneg, add_neg_cancel]
  have hP1_ne : P1 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have h2x : (weierstrassXCoord secp13k1 ((2 : ℕ) • P1)).val % 7 ≠ 0 := by
    rw [two_nsmul, h2eq]
    exact hval8
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨ZMod 13, inferInstance, inferInstance, secp13k1, P1, ZMod.val, secp13k1_isElliptic,
    hP1_ne, h7, addOrderOf_eq_prime h7 hP1_ne, h2x⟩

/-! ### Part 2: Binary-field Koblitz curves (`char(F) = 2`) -/

/-- Binary-field Koblitz elliptic curve `y² + x y = x³ + a x² + 1` (`main.tex:110, 629-678`,
citing Koblitz 1991), realized as a Mathlib `WeierstrassCurve F` with
`(a₁, a₂, a₃, a₄, a₆) = (1, a, 0, 0, 1)`. -/
def koblitzCurve {F : Type*} [Field F] (a : F) : WeierstrassCurve F :=
  ⟨1, a, 0, 0, 1⟩

/-- The affine equation of `koblitzCurve a` is `y² + x y = x³ + a x² + 1`. -/
theorem koblitzCurve_equation_iff {F : Type*} [Field F] (a x y : F) :
    (koblitzCurve a).toAffine.Equation x y ↔ y ^ 2 + x * y = x ^ 3 + a * x ^ 2 + 1 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.toAffine, koblitzCurve, one_mul, zero_mul, add_zero]

/-- In characteristic `2`, every Koblitz curve `y² + x y = x³ + a x² + 1` has discriminant
`Δ = 1`. -/
theorem koblitzCurve_Δ_of_char_two {F : Type*} [Field F] [CharP F 2] (a : F) :
    (koblitzCurve a).Δ = 1 := by
  rw [WeierstrassCurve.Δ_of_char_two, WeierstrassCurve.b₈_of_char_two]
  simp [koblitzCurve]

/-- Every binary Koblitz curve over a field of characteristic `2` is nonsingular (elliptic). -/
theorem koblitzCurve_isElliptic {F : Type*} [Field F] [CharP F 2] (a : F) :
    (koblitzCurve a).IsElliptic := by
  refine ⟨?_⟩
  rw [koblitzCurve_Δ_of_char_two]
  exact isUnit_one

/-- Irreducible cubic `X³ + X + 1` over `𝔽₂` defining the binary field `𝔽₈`. -/
noncomputable def gf8Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

/-- `gf8Poly = X³ + X + 1` is irreducible over `𝔽₂`. -/
theorem gf8Poly_irreducible : Irreducible gf8Poly := by
  have h0_ne : (0 : ZMod 2) ^ 3 + 0 + 1 ≠ 0 := by decide
  have h1_ne : (1 : ZMod 2) ^ 3 + 1 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hdeg : gf8Poly.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree = 3 :=
      Polynomial.natDegree_X_pow 3
    have h2 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree < 3 := by
      have : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      omega
    have heq : gf8Poly = Polynomial.X ^ 3 + (Polynomial.X + 1) := by
      simp only [gf8Poly, add_assoc]
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_
  intro x hx
  simp only [Polynomial.IsRoot.def, gf8Poly, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hx
  fin_cases x
  · exact h0_ne hx
  · exact h1_ne hx

/-- Binary finite field `𝔽₈ = 𝔽₂[t] / (t³ + t + 1)` constructed via `AdjoinRoot`. -/
abbrev GF8 : Type :=
  AdjoinRoot gf8Poly

/-- `gf8Poly = X³ + X + 1` is monic over `𝔽₂`. -/
theorem gf8Poly_monic : gf8Poly.Monic := by
  have heq : gf8Poly = Polynomial.X ^ 3 + (Polynomial.X + 1) := by
    simp only [gf8Poly, add_assoc]
  have hlt : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree <
      (Polynomial.X ^ 3 : Polynomial (ZMod 2)).degree := by
    have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    calc (Polynomial.X + 1 : Polynomial (ZMod 2)).degree
        ≤ (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree := Polynomial.degree_le_natDegree
      _ ≤ (1 : ℕ) := by exact_mod_cast h1
      _ < (3 : ℕ) := by decide
      _ = (Polynomial.X ^ 3 : Polynomial (ZMod 2)).degree := by simp
  rw [heq]
  exact (Polynomial.monic_X_pow 3).add_of_left hlt

/-- Standard polynomial-basis bit-vector encoding `𝔽₈ → ℕ` sending
`a₀ + a₁ t + a₂ t²` to `a₀ + 2 a₁ + 4 a₂`. -/
noncomputable def gf8ToNat (x : GF8) : ℕ :=
  let p := AdjoinRoot.modByMonicHom gf8Poly_monic x
  (p.coeff 0).val + 2 * (p.coeff 1).val + 4 * (p.coeff 2).val

/-- Concrete witness of a binary-field Koblitz curve `y² + x y = x³ + x² + 1` over `𝔽₈`
with generator `G = (t + 1, 0)` of exact prime order `7` and polynomial-basis encoding `gf8ToNat`
satisfying `coordVal (weierstrassXCoord (koblitzCurve 1) G) % 7 ≠ 0`. -/
theorem koblitz_gf8_order7_witness :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : CharP F 2)
      (G : (koblitzCurve (1 : F)).toAffine.Point) (coordVal : F → ℕ),
      G ≠ 0 ∧ (7 : ℕ) • G = 0 ∧ addOrderOf G = 7 ∧
        coordVal (weierstrassXCoord (koblitzCurve (1 : F)) G) % 7 ≠ 0 := by
  classical
  have h110 : ((1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0, 0) := by decide
  have h111 : ((1 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0, 0) := by decide
  have h001 : ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0, 0) := by decide
  have h3mod7 : ((1 : ZMod 2).val + 2 * (1 : ZMod 2).val + 4 * (0 : ZMod 2).val) % 7 ≠ 0 := by
    decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Irreducible gf8Poly) := ⟨gf8Poly_irreducible⟩
  have hchar2 : CharP GF8 2 := by
    refine charP_of_injective_algebraMap (R := ZMod 2) (A := GF8) ?_ 2
    rw [AdjoinRoot.algebraMap_eq]
    exact (AdjoinRoot.of gf8Poly).injective
  have h2 : (2 : GF8) = 0 := CharP.cast_eq_zero GF8 2
  let t : GF8 := AdjoinRoot.root gf8Poly
  have ht3 : t ^ 3 = t + 1 := by
    have hroot : (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)).eval₂
        (AdjoinRoot.of gf8Poly) t = 0 := AdjoinRoot.eval₂_root gf8Poly
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at hroot
    linear_combination hroot - (t + 1) * h2
  have htnz : ∀ a b c : ZMod 2, (a, b, c) ≠ (0, 0, 0) →
      AdjoinRoot.of gf8Poly a + AdjoinRoot.of gf8Poly b * t +
        AdjoinRoot.of gf8Poly c * t ^ 2 ≠ 0 := by
    intro a b c habc hzero
    let g : Polynomial (ZMod 2) :=
      Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
    have hmk : AdjoinRoot.mk gf8Poly g = 0 := by
      rw [show AdjoinRoot.mk gf8Poly g =
          AdjoinRoot.of gf8Poly a + AdjoinRoot.of gf8Poly b * t +
            AdjoinRoot.of gf8Poly c * t ^ 2 by
        simp only [g, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, t]]
      exact hzero
    have hg0 : g ≠ 0 := by
      intro h
      apply habc
      have hc0 := congr_arg (fun p => p.coeff 0) h
      have hc1 := congr_arg (fun p => p.coeff 1) h
      have hc2 := congr_arg (fun p => p.coeff 2) h
      simp only [g, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_zero] at hc0 hc1 hc2
      simp only [Prod.mk.injEq]
      exact ⟨by simpa using hc0, by simpa using hc1, by simpa using hc2⟩
    have hdeg_f : gf8Poly.natDegree = 3 := by
      have heq : gf8Poly = Polynomial.X ^ 3 + (Polynomial.X + 1) := by
        simp only [gf8Poly, add_assoc]
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree <
          (Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree := by
        have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        rw [Polynomial.natDegree_X_pow]
        omega
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hdeg_g : g.natDegree < gf8Poly.natDegree := by
      rw [hdeg_f]
      have h0 : (Polynomial.C a : Polynomial (ZMod 2)).natDegree ≤ 2 := by simp
      have h1 : (Polynomial.C b * Polynomial.X : Polynomial (ZMod 2)).natDegree ≤ 2 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h2' : (Polynomial.C c * Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 2 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have hle : g.natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h0 h1)) h2')
      omega
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt gf8Poly_monic hg0 hdeg_g hmk
  have ht1_ne : t + 1 ≠ 0 := by
    simpa [one_mul, zero_mul, add_zero, add_comm] using htnz 1 1 0 h110
  have ht2t1_ne : t ^ 2 + t + 1 ≠ 0 := by
    simpa [one_mul, add_comm, add_left_comm, add_assoc] using htnz 1 1 1 h111
  have ht2_ne : t ^ 2 ≠ 0 := by
    simpa [one_mul, zero_mul, zero_add] using htnz 0 0 1 h001
  have ht1_inv : (t + 1)⁻¹ = t ^ 2 + t := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination ht3 + (t + t ^ 2) * h2
  have ht2t1_inv : (t ^ 2 + t + 1)⁻¹ = t ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (1 + t) * ht3 + (t + t ^ 2) * h2
  let W := koblitzCurve (1 : GF8)
  have : W.IsElliptic := koblitzCurve_isElliptic (1 : GF8)
  have h1_ns : W.toAffine.Nonsingular (t + 1) 0 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, koblitzCurve_equation_iff]
    linear_combination -ht3 + (-2 - 3 * t - 2 * t ^ 2) * h2
  have h2_ns : W.toAffine.Nonsingular (t ^ 2 + t + 1) 0 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, koblitzCurve_equation_iff]
    linear_combination (-13 - 8 * t - 3 * t ^ 2 - t ^ 3) * ht3 +
      (-8 - 13 * t - 10 * t ^ 2) * h2
  have h3_ns : W.toAffine.Nonsingular (t ^ 2 + 1) (t ^ 2 + 1) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, koblitzCurve_equation_iff]
    linear_combination (-1 - 3 * t - t ^ 3) * ht3 + (-1 - 2 * t - 2 * t ^ 2) * h2
  have h4_ns : W.toAffine.Nonsingular (t ^ 2 + 1) 0 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, koblitzCurve_equation_iff]
    linear_combination (-1 - 5 * t - t ^ 3) * ht3 + (-2 - 3 * t - 5 * t ^ 2) * h2
  let P1 : W.toAffine.Point := .some (t + 1) 0 h1_ns
  let P2 : W.toAffine.Point := .some (t ^ 2 + t + 1) 0 h2_ns
  let P3 : W.toAffine.Point := .some (t ^ 2 + 1) (t ^ 2 + 1) h3_ns
  let P4 : W.toAffine.Point := .some (t ^ 2 + 1) 0 h4_ns
  have hny1 : (0 : GF8) ≠ W.toAffine.negY (t + 1) 0 := by
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, W, koblitzCurve]
    intro h
    exact ht1_ne (by linear_combination h)
  have hny2 : (0 : GF8) ≠ W.toAffine.negY (t ^ 2 + t + 1) 0 := by
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, W, koblitzCurve]
    intro h
    exact ht2t1_ne (by linear_combination h)
  have hx21 : t ^ 2 + t + 1 ≠ t + 1 := fun h => ht2_ne (by linear_combination h)
  have hsl1 : W.toAffine.slope (t + 1) (t + 1) 0 0 = t + 1 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny1]
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, W, koblitzCurve,
      neg_zero, zero_sub, sub_zero, mul_zero, add_zero, one_mul, sub_neg_eq_add, zero_add]
    rw [div_eq_mul_inv, ht1_inv]
    linear_combination (11 + 3 * t) * ht3 + (5 + 9 * t + 8 * t ^ 2) * h2
  have h2eq : P1 + P1 = P2 := by
    refine weierstrass_add_self_of_Y_ne h1_ns h2_ns hny1 ?_ ?_
    · rw [hsl1]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, W, koblitzCurve]
      linear_combination -h2
    · rw [hsl1]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.toAffine, W, koblitzCurve]
      linear_combination -ht3 + (1 - t ^ 2) * h2
  have hsl2 : W.toAffine.slope (t ^ 2 + t + 1) (t + 1) 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx21]
    simp
  have h3eq : P2 + P1 = P3 := by
    refine weierstrass_add_some_of_X_ne h2_ns h1_ns h3_ns hx21 ?_ ?_
    · rw [hsl2]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, W, koblitzCurve]
      linear_combination (-2 - t - t ^ 2) * h2
    · rw [hsl2]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.toAffine, W, koblitzCurve]
      linear_combination (1 + t) * h2
  have hsl4 : W.toAffine.slope (t ^ 2 + t + 1) (t ^ 2 + t + 1) 0 0 = t ^ 2 + t + 1 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny2]
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, W, koblitzCurve,
      neg_zero, zero_sub, sub_zero, mul_zero, add_zero, one_mul, sub_neg_eq_add, zero_add]
    rw [div_eq_mul_inv, ht2t1_inv]
    linear_combination (17 + 14 * t + 6 * t ^ 2 + 3 * t ^ 3) * ht3 +
      (8 + 15 * t + 12 * t ^ 2) * h2
  have h4eq : P2 + P2 = P4 := by
    refine weierstrass_add_self_of_Y_ne h2_ns h4_ns hny2 ?_ ?_
    · rw [hsl4]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, W, koblitzCurve]
      linear_combination (2 + t) * ht3 + (2 * t + t ^ 2) * h2
    · rw [hsl4]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.toAffine, W, koblitzCurve]
      linear_combination (-9 - 6 * t - 3 * t ^ 2 - t ^ 3) * ht3 + (-3 - 7 * t - 5 * t ^ 2) * h2
  have hneg : -P3 = P4 := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, W, koblitzCurve]
    linear_combination (-1 - t ^ 2) * h2
  have h7 : (7 : ℕ) • P1 = 0 := by
    have hsplit : (7 : ℕ) • P1 = P3 + P4 := by
      rw [← h3eq, ← h4eq, ← h2eq]
      abel
    rw [hsplit, ← hneg, add_neg_cancel]
  have hP1_ne : P1 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hval_t1 : gf8ToNat (weierstrassXCoord W P1) % 7 ≠ 0 := by
    have hmk_t1 : t + 1 = AdjoinRoot.mk gf8Poly (Polynomial.X + 1) := by
      simp [t, map_add, AdjoinRoot.mk_X]
    have hmod : AdjoinRoot.modByMonicHom gf8Poly_monic (t + 1) = Polynomial.X + 1 := by
      rw [hmk_t1, AdjoinRoot.modByMonicHom_mk]
      refine Polynomial.modByMonic_eq_self_iff gf8Poly_monic |>.mpr ?_
      have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      have hdeg_f : gf8Poly.degree = 3 := by
        have heq : gf8Poly = Polynomial.X ^ 3 + (Polynomial.X + 1) := by
          simp only [gf8Poly, add_assoc]
        have hlt : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree <
            (Polynomial.X ^ 3 : Polynomial (ZMod 2)).degree := by
          calc (Polynomial.X + 1 : Polynomial (ZMod 2)).degree
              ≤ (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree := Polynomial.degree_le_natDegree
            _ ≤ (1 : ℕ) := by exact_mod_cast h1
            _ < (3 : ℕ) := by decide
            _ = (Polynomial.X ^ 3 : Polynomial (ZMod 2)).degree := by simp
        rw [heq, Polynomial.degree_add_eq_left_of_degree_lt hlt]
        simp
      rw [hdeg_f]
      calc (Polynomial.X + 1 : Polynomial (ZMod 2)).degree
          ≤ (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree := Polynomial.degree_le_natDegree
        _ ≤ (1 : ℕ) := by exact_mod_cast h1
        _ < (3 : ℕ) := by decide
    have hxP1 : weierstrassXCoord W P1 = t + 1 := weierstrassXCoord_some W h1_ns
    have hc0 : (Polynomial.X + 1 : Polynomial (ZMod 2)).coeff 0 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]; simp
    have hc1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).coeff 1 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]; simp
    have hc2 : (Polynomial.X + 1 : Polynomial (ZMod 2)).coeff 2 = 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]; simp
    rw [hxP1, gf8ToNat, hmod, hc0, hc1, hc2]
    exact h3mod7
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨GF8, inferInstance, inferInstance, hchar2, P1, gf8ToNat, hP1_ne, h7,
    addOrderOf_eq_prime h7 hP1_ne, hval_t1⟩

/-! ### Part 3: Concrete Prime-Field Edwards & Twisted Edwards Witnesses -/

/-- Concrete prime-field Edwards curve `x² + y² = 1 + 2 x² y²` over `𝔽₁₉` (`d = 2` non-square,
total cardinality `20 = 4 · 5`). -/
def edwards19 : EdwardsCurve (ZMod 19) where
  d := 2
  d_ne_zero := by decide
  d_ne_one := by decide

/-- `2` is not a square in `𝔽₁₉`. -/
theorem edwards19_d_not_square : ¬ IsSquare edwards19.d := by
  rintro ⟨r, hr⟩
  fin_cases r <;> exact absurd hr (by decide)

/-- Concrete prime-field Edwards witness: `edwards19` (`x² + y² = 1 + 2 x² y²` over `𝔽₁₉`) has an
explicit generator `G = (4, 14)` of exact prime additive order `5` and coordinate encoding
`ZMod.val` satisfying `coordVal G.x % 5 ≠ 0`. -/
theorem edwards19_order5_witness :
    ∃ (F : Type) (_ : Field F) (E : EdwardsCurve F) (hd : ¬ IsSquare E.d)
      (G : EdwardsPoint E hd) (coordVal : F → ℕ),
      G ≠ 0 ∧ (5 : ℕ) • G = 0 ∧ addOrderOf G = 5 ∧ coordVal G.x % 5 ≠ 0 := by
  have heq1 : edwards19.Equation 4 14 := by decide
  have heq2 : edwards19.Equation 12 10 := by decide
  have heq3 : edwards19.Equation 7 10 := by decide
  have h4ne0 : (4 : ZMod 19) ≠ 0 := by decide
  have hval4 : (4 : ZMod 19).val % 5 ≠ 0 := by decide
  have hp1_mul : (1 + (2 : ZMod 19) * 4 * 4 * 14 * 14) * 13 = 1 := by decide
  have hm1_mul : (1 - (2 : ZMod 19) * 4 * 4 * 14 * 14) * 18 = 1 := by decide
  have hx2_eq : ((4 : ZMod 19) * 14 + 4 * 14) * 13 = 12 := by decide
  have hy2_eq : ((14 : ZMod 19) * 14 - 4 * 4) * 18 = 10 := by decide
  have hp2_mul : (1 + (2 : ZMod 19) * 12 * 4 * 10 * 14) * 12 = 1 := by decide
  have hm2_mul : (1 - (2 : ZMod 19) * 12 * 4 * 10 * 14) * 3 = 1 := by decide
  have hx3_eq : ((12 : ZMod 19) * 14 + 4 * 10) * 12 = 7 := by decide
  have hy3_eq : ((10 : ZMod 19) * 14 - 12 * 4) * 3 = 10 := by decide
  have hneg12 : -(12 : ZMod 19) = 7 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P1 : EdwardsPoint edwards19 edwards19_d_not_square := ⟨⟨4, 14, heq1⟩⟩
  let P2 : EdwardsPoint edwards19 edwards19_d_not_square := ⟨⟨12, 10, heq2⟩⟩
  let P3 : EdwardsPoint edwards19 edwards19_d_not_square := ⟨⟨7, 10, heq3⟩⟩
  have hinv_p1 : (1 + (2 : ZMod 19) * 4 * 4 * 14 * 14)⁻¹ = 13 :=
    inv_eq_of_mul_eq_one_right hp1_mul
  have hinv_m1 : (1 - (2 : ZMod 19) * 4 * 4 * 14 * 14)⁻¹ = 18 :=
    inv_eq_of_mul_eq_one_right hm1_mul
  have h2eq : P1 + P1 = P2 := by
    apply EdwardsPoint.ext
    ext
    · rw [EdwardsPoint.add_pt, EdwardsCurve.add_x]
      simp only [P1, P2, edwards19]
      rw [div_eq_mul_inv, hinv_p1, hx2_eq]
    · rw [EdwardsPoint.add_pt, EdwardsCurve.add_y]
      simp only [P1, P2, edwards19]
      rw [div_eq_mul_inv, hinv_m1, hy2_eq]
  have hinv_p2 : (1 + (2 : ZMod 19) * 12 * 4 * 10 * 14)⁻¹ = 12 :=
    inv_eq_of_mul_eq_one_right hp2_mul
  have hinv_m2 : (1 - (2 : ZMod 19) * 12 * 4 * 10 * 14)⁻¹ = 3 :=
    inv_eq_of_mul_eq_one_right hm2_mul
  have h3eq : P2 + P1 = P3 := by
    apply EdwardsPoint.ext
    ext
    · rw [EdwardsPoint.add_pt, EdwardsCurve.add_x]
      simp only [P1, P2, P3, edwards19]
      rw [div_eq_mul_inv, hinv_p2, hx3_eq]
    · rw [EdwardsPoint.add_pt, EdwardsCurve.add_y]
      simp only [P1, P2, P3, edwards19]
      rw [div_eq_mul_inv, hinv_m2, hy3_eq]
  have hneg : -P2 = P3 := by
    apply EdwardsPoint.ext
    ext
    · rw [EdwardsPoint.neg_pt, EdwardsCurve.neg_x]
      exact hneg12
    · rw [EdwardsPoint.neg_pt, EdwardsCurve.neg_y]
  have h5 : (5 : ℕ) • P1 = 0 := by
    have hsplit : (5 : ℕ) • P1 = P2 + P3 := by
      rw [← h3eq, ← h2eq]
      abel
    rw [hsplit, ← hneg, add_neg_cancel]
  have hP1_ne : P1 ≠ 0 := by
    intro h
    have hx := congrArg (fun P => P.pt.x) h
    rw [EdwardsPoint.zero_pt, EdwardsCurve.zero_x] at hx
    exact h4ne0 hx
  have hP1x : P1.x.val % 5 ≠ 0 := by
    rw [show P1.x = 4 from EdwardsPoint.x_mk _]
    exact hval4
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨ZMod 19, inferInstance, edwards19, edwards19_d_not_square, P1, ZMod.val, hP1_ne, h5,
    addOrderOf_eq_prime h5 hP1_ne, hP1x⟩

/-- Concrete twisted Edwards curve `-x² + y² = 1 + 7 x² y²` over `𝔽₁₃` (`a = -1 = 5²` square,
`d = 7` non-square, mirroring Ed25519's `a = -1` form). -/
def twistedEdwards13 : TwistedEdwardsCurve (ZMod 13) where
  a := -1
  d := 7
  a_ne_zero := by decide
  d_ne_zero := by decide
  a_ne_d := by decide

/-- In `𝔽₁₃`, `5 ^ 2 = -1 = twistedEdwards13.a`. -/
theorem twistedEdwards13_c_sq : (5 : ZMod 13) ^ 2 = twistedEdwards13.a := by
  decide

/-- In `𝔽₁₃`, `7 = twistedEdwards13.d` is not a square. -/
theorem twistedEdwards13_d_not_square : ¬ IsSquare twistedEdwards13.d := by
  rintro ⟨r, hr⟩
  fin_cases r <;> exact absurd hr (by decide)

/-- Concrete twisted Edwards witness: `twistedEdwards13` (`-x² + y² = 1 + 7 x² y²` over `𝔽₁₃`)
has an explicit generator `G = (3, 5)` of exact prime additive order `3` and coordinate encoding
`ZMod.val` satisfying `coordVal (2 • G).x % 3 ≠ 0`. -/
theorem twistedEdwards13_order3_witness :
    ∃ (F : Type) (_ : Field F) (T : TwistedEdwardsCurve F) (c : F) (hc : c ^ 2 = T.a)
      (hd : ¬ IsSquare T.d) (G : TwistedEdwardsPoint T hc hd) (coordVal : F → ℕ),
      G ≠ 0 ∧ (3 : ℕ) • G = 0 ∧ addOrderOf G = 3 ∧ coordVal ((2 : ℕ) • G).x % 3 ≠ 0 := by
  have heq : twistedEdwards13.Equation 3 5 := by
    rw [TwistedEdwardsCurve.equation_iff]
    simp only [twistedEdwards13]
    decide
  have h3ne0 : (3 : ZMod 13) ≠ 0 := by decide
  have hval10 : (-(3 : ZMod 13)).val % 3 ≠ 0 := by decide
  have hp_mul : (1 + (7 : ZMod 13) * 3 * 3 * 5 * 5) * 9 = 1 := by decide
  have hm_mul : (1 - (7 : ZMod 13) * 3 * 3 * 5 * 5) * 12 = 1 := by decide
  have hx2_eq : ((3 : ZMod 13) * 5 + 5 * 3) * 9 = -(3 : ZMod 13) := by decide
  have hy2_eq : ((5 : ZMod 13) * 5 - (-1) * 3 * 3) * 12 = 5 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let G : TwistedEdwardsPoint twistedEdwards13 twistedEdwards13_c_sq
      twistedEdwards13_d_not_square := ⟨⟨3, 5, heq⟩⟩
  have hinv_p : (1 + (7 : ZMod 13) * 3 * 3 * 5 * 5)⁻¹ = 9 :=
    inv_eq_of_mul_eq_one_right hp_mul
  have hinv_m : (1 - (7 : ZMod 13) * 3 * 3 * 5 * 5)⁻¹ = 12 :=
    inv_eq_of_mul_eq_one_right hm_mul
  have h2eq : G + G = -G := by
    apply TwistedEdwardsPoint.ext_xy
    · rw [TwistedEdwardsPoint.add_x, TwistedEdwardsPoint.neg_x]
      simp only [G, TwistedEdwardsPoint.x_mk, TwistedEdwardsPoint.y_mk]
      simp only [twistedEdwards13]
      rw [div_eq_mul_inv, hinv_p, hx2_eq]
    · rw [TwistedEdwardsPoint.add_y, TwistedEdwardsPoint.neg_y]
      simp only [G, TwistedEdwardsPoint.x_mk, TwistedEdwardsPoint.y_mk]
      simp only [twistedEdwards13]
      rw [div_eq_mul_inv, hinv_m, hy2_eq]
  have h3 : (3 : ℕ) • G = 0 := by
    have hsplit : (3 : ℕ) • G = (G + G) + G := by abel
    rw [hsplit, h2eq, neg_add_cancel]
  have hG_ne : G ≠ 0 := by
    intro h
    have hx := congrArg TwistedEdwardsPoint.x h
    rw [TwistedEdwardsPoint.zero_x, TwistedEdwardsPoint.x_mk] at hx
    exact h3ne0 hx
  have h2x : ((2 : ℕ) • G).x.val % 3 ≠ 0 := by
    rw [two_nsmul, h2eq, TwistedEdwardsPoint.neg_x, TwistedEdwardsPoint.x_mk]
    exact hval10
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨ZMod 13, inferInstance, twistedEdwards13, 5, twistedEdwards13_c_sq,
    twistedEdwards13_d_not_square, G, ZMod.val, hG_ne, h3, addOrderOf_eq_prime h3 hG_ne, h2x⟩

end Papers.arxiv_2505_23773

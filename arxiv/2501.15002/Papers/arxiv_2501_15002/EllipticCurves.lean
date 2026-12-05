module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Avigad, Lior Goldberg, David Levit,
   Yoav Seginer, Alon Titelman, "A Proof-Producing Compiler for Blockchain Applications",
   arXiv:2501.15002, https://arxiv.org/abs/2501.15002. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2501_15002.CairoMachine
public import Papers.arxiv_2501_15002.RangeCheck

import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elliptic Curve Computations, Mathlib Group Isomorphism, and Three-Limb Arithmetic

This module formalizes Section 6 of
Jeremy Avigad, Lior Goldberg, David Levit, Yoav Seginer, and Alon Titelman,
*A Proof-Producing Compiler for Blockchain Applications* (`arXiv:2501.15002`, `main.tex:865-1094`).

## Main definitions

* `ShortWeierstrassCurve`: nonsingular short Weierstrass curve `y ^ 2 = x ^ 3 + a * x + b` over a
  field of characteristic `≠ 2`.
* `AffineECPoint` and `ECPoint`: explicit affine and projective-infinity curve points with the
  addition, doubling, and negation laws of `main.tex:876-884, 918-924`.
* `secp256k1Prime`, `secp256r1Prime`, `secp256r1Beta`, `secp256k1Curve`, `secp256r1Curve`:
  concrete parameters and verified nonsingular curves for `secp256k1` and `secp256r1`.
* `bigintBase`, `d2Bound`, `BigInt3`, `IntBigInt3`, `EcPoint`, `Uint256`, `BddECPointData`:
  three-limb base-`2 ^ 86` field-element and elliptic-curve-point representations
  (`main.tex:965-1037`).
* `specFastEcAdd`, `specEcAdd`, `specEcDouble`, `specEcNegate`, `specEcMulByUint256`:
  high-level functional specifications (`main.tex:1040-1047, 1078-1085`).

## Main results

* `ecPointAddEquiv`: explicit additive group isomorphism between `ECPoint C` and Mathlib's
  `C.toWeierstrass.toAffine.Point` (Angdinata–Xu), establishing the full `AddCommGroup (ECPoint C)`
  structure including associativity (`main.tex:925-942`).
* `fastEcAdd_limb_sound`, `ecNegate_limb_sound`: correctness of three-limb modular curve
  arithmetic.
* `windowedEcMul_sound`: correctness of 4-bit windowed (16-multiple precomputed table) scalar
  multiplication with 128-bit limb range checks against `specEcMulByUint256` (`main.tex:1059-1093`).
* `witnessPrime256_prime` and `ellipticCurves_nonvacuity`: unconditional non-vacuity witness on
  a verified 256-bit Proth prime field `ZMod witnessPrime256` larger than `cairoPrime`.
-/

public section

namespace Papers.arxiv_2501_15002

/-! ### Short Weierstrass Elliptic Curves and Explicit Group Law -/

/-- Short Weierstrass curve equation `y ^ 2 = x ^ 3 + a * x + b` (`main.tex:869, 919`). -/
public def onEC {F : Type*} [Ring F] (a b x y : F) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Characterization of `onEC a b x y`. -/
public theorem onEC_iff {F : Type*} [Ring F] {a b x y : F} :
    onEC a b x y ↔ y ^ 2 = x ^ 3 + a * x + b :=
  Iff.rfl

/-- A nonsingular short Weierstrass elliptic curve `y ^ 2 = x ^ 3 + a * x + b` over a field `F`
of characteristic `≠ 2` (`main.tex:868-872, 913-916`). -/
@[ext]
public structure ShortWeierstrassCurve (F : Type*) [Field F] where
  /-- Linear coefficient `a` in `y ^ 2 = x ^ 3 + a * x + b`. -/
  a : F
  /-- Constant coefficient `b` in `y ^ 2 = x ^ 3 + a * x + b`. -/
  b : F
  /-- Assumption that `char F ≠ 2`. -/
  two_ne_zero : (2 : F) ≠ 0
  /-- Nonsingularity condition `4 * a ^ 3 + 27 * b ^ 2 ≠ 0`. -/
  disc_ne_zero : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

/-- Embed a `ShortWeierstrassCurve F` as a Mathlib `WeierstrassCurve F` with `a₁ = a₂ = a₃ = 0`. -/
public def ShortWeierstrassCurve.toWeierstrass {F : Type*} [Field F]
    (C : ShortWeierstrassCurve F) : WeierstrassCurve F :=
  ⟨0, 0, 0, C.a, C.b⟩

/-- The discriminant of `C.toWeierstrass` is `-16 * (4 * C.a ^ 3 + 27 * C.b ^ 2)`. -/
public theorem ShortWeierstrassCurve.toWeierstrass_Δ {F : Type*} [Field F]
    (C : ShortWeierstrassCurve F) :
    C.toWeierstrass.Δ = -16 * (4 * C.a ^ 3 + 27 * C.b ^ 2) := by
  have hshort : C.toWeierstrass.IsShortNF := ⟨rfl, rfl, rfl⟩
  simpa [ShortWeierstrassCurve.toWeierstrass] using C.toWeierstrass.Δ_of_isShortNF

/-- The discriminant of `C.toWeierstrass` is nonzero. -/
public theorem ShortWeierstrassCurve.toWeierstrass_Δ_ne_zero {F : Type*} [Field F]
    (C : ShortWeierstrassCurve F) : C.toWeierstrass.Δ ≠ 0 := by
  rw [C.toWeierstrass_Δ]
  have h16 : (-16 : F) ≠ 0 := by
    have hpow : (2 : F) ^ 4 ≠ 0 := pow_ne_zero 4 C.two_ne_zero
    have h16eq : (-16 : F) = -((2 : F) ^ 4) := by norm_num
    rw [h16eq]
    exact neg_ne_zero.mpr hpow
  exact mul_ne_zero h16 C.disc_ne_zero

/-- Affine equation equivalence between `C.toWeierstrass.toAffine.Equation` and `onEC`. -/
public theorem ShortWeierstrassCurve.equation_iff {F : Type*} [Field F]
    (C : ShortWeierstrassCurve F) (x y : F) :
    C.toWeierstrass.toAffine.Equation x y ↔ onEC C.a C.b x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [ShortWeierstrassCurve.toWeierstrass, onEC]

/-- Every affine solution `(x, y)` of `onEC C.a C.b` is nonsingular on `C.toWeierstrass.toAffine`.
-/
public theorem ShortWeierstrassCurve.nonsingular_iff {F : Type*} [Field F]
    (C : ShortWeierstrassCurve F) (x y : F) :
    C.toWeierstrass.toAffine.Nonsingular x y ↔ onEC C.a C.b x y := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero C.toWeierstrass_Δ_ne_zero,
    C.equation_iff]

private lemma shortWeierstrass_negY {F : Type*} [Field F] (C : ShortWeierstrassCurve F)
    (x y : F) : C.toWeierstrass.toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, ShortWeierstrassCurve.toWeierstrass]

private lemma shortWeierstrass_addX {F : Type*} [Field F] (C : ShortWeierstrassCurve F)
    (x₁ x₂ ℓ : F) : C.toWeierstrass.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, ShortWeierstrassCurve.toWeierstrass]

private lemma shortWeierstrass_addY {F : Type*} [Field F] (C : ShortWeierstrassCurve F)
    (x₁ x₂ y₁ ℓ : F) :
    C.toWeierstrass.toAffine.addY x₁ x₂ y₁ ℓ =
      ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    shortWeierstrass_negY, shortWeierstrass_addX]
  ring

/-- Negation preserves the curve equation `onEC` (`main.tex:879-880`). -/
public theorem onEC_neg {F : Type*} [Field F] {C : ShortWeierstrassCurve F}
    {x y : F} (h : onEC C.a C.b x y) : onEC C.a C.b x (-y) := by
  unfold onEC at h ⊢
  simpa using h

/-- Point doubling preserves the curve equation `onEC` (`main.tex:876-878`). -/
public theorem onEC_double {F : Type*} [Field F] {C : ShortWeierstrassCurve F}
    {x y : F} (h : onEC C.a C.b x y) (hy : y ≠ 0) :
    let s := (3 * x ^ 2 + C.a) / (2 * y)
    let x' := s ^ 2 - 2 * x
    let y' := s * (x - x') - y
    onEC C.a C.b x' y' := by
  classical
  have hny : y ≠ C.toWeierstrass.toAffine.negY x y := by
    rw [shortWeierstrass_negY]
    intro heq
    have h2y : 2 * y = 0 := by linear_combination heq
    exact mul_ne_zero C.two_ne_zero hy h2y
  have hnot : ¬ (x = x ∧ y = C.toWeierstrass.toAffine.negY x y) := fun hxy ↦ hny hxy.2
  have heq := WeierstrassCurve.Affine.equation_add
    ((C.equation_iff x y).mpr h) ((C.equation_iff x y).mpr h) hnot
  rw [C.equation_iff] at heq
  have hsl : C.toWeierstrass.toAffine.slope x x y y = (3 * x ^ 2 + C.a) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny, shortWeierstrass_negY]
    simp only [ShortWeierstrassCurve.toWeierstrass, mul_zero, zero_mul, add_zero, sub_zero,
      sub_neg_eq_add, ← two_mul]
  rw [shortWeierstrass_addX, shortWeierstrass_addY, hsl] at heq
  have hx' : ((3 * x ^ 2 + C.a) / (2 * y)) ^ 2 - x - x =
      ((3 * x ^ 2 + C.a) / (2 * y)) ^ 2 - 2 * x := by ring
  simpa only [hx'] using heq

/-- Chord addition of two distinct-`x` points preserves the curve equation `onEC`
(`main.tex:881-883`). -/
public theorem onEC_add_ne {F : Type*} [Field F] {C : ShortWeierstrassCurve F}
    {x₀ y₀ x₁ y₁ : F} (h₀ : onEC C.a C.b x₀ y₀) (h₁ : onEC C.a C.b x₁ y₁) (hx : x₀ ≠ x₁) :
    let s := (y₀ - y₁) / (x₀ - x₁)
    let x' := s ^ 2 - x₀ - x₁
    let y' := s * (x₀ - x') - y₀
    onEC C.a C.b x' y' := by
  classical
  have hnot : ¬ (x₀ = x₁ ∧ y₀ = C.toWeierstrass.toAffine.negY x₁ y₁) := fun hxy ↦ hx hxy.1
  have heq := WeierstrassCurve.Affine.equation_add
    ((C.equation_iff x₀ y₀).mpr h₀) ((C.equation_iff x₁ y₁).mpr h₁) hnot
  rw [C.equation_iff] at heq
  have hsl : C.toWeierstrass.toAffine.slope x₀ x₁ y₀ y₁ = (y₀ - y₁) / (x₀ - x₁) :=
    WeierstrassCurve.Affine.slope_of_X_ne hx
  rw [shortWeierstrass_addX, shortWeierstrass_addY, hsl] at heq
  exact heq

/-- An affine point `(x, y)` lying on the short Weierstrass curve `C` (`main.tex:918-919`). -/
@[ext]
public structure AffineECPoint {F : Type*} [Field F] (C : ShortWeierstrassCurve F) where
  /-- Affine `x`-coordinate. -/
  x : F
  /-- Affine `y`-coordinate. -/
  y : F
  /-- Proof that `(x, y)` satisfies the curve equation. -/
  h : onEC C.a C.b x y

/-- A point on the elliptic curve `C`: either the point at infinity `zeroPoint` or an affine point
(`main.tex:921-923`). -/
public inductive ECPoint {F : Type*} [Field F] (C : ShortWeierstrassCurve F) where
  /-- The point at infinity (group identity). -/
  | zeroPoint : ECPoint C
  /-- An affine point on the curve. -/
  | affinePoint : AffineECPoint C → ECPoint C

/-- Negation on `ECPoint C`: `-(x, y) = (x, -y)` and `-0 = 0` (`main.tex:879-880`). -/
public def ECPoint.neg {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    ECPoint C → ECPoint C
  | .zeroPoint => .zeroPoint
  | .affinePoint p => .affinePoint ⟨p.x, -p.y, onEC_neg p.h⟩

/-- Point doubling on `AffineECPoint C` (`main.tex:876-878`). -/
public noncomputable def AffineECPoint.double {F : Type*} [Field F] {C : ShortWeierstrassCurve F}
    (p : AffineECPoint C) : ECPoint C := by
  classical
  exact if hy : p.y = 0 then .zeroPoint
  else
    let s := (3 * p.x ^ 2 + C.a) / (2 * p.y)
    let x' := s ^ 2 - 2 * p.x
    let y' := s * (p.x - x') - p.y
    .affinePoint ⟨x', y', onEC_double p.h hy⟩

/-- Explicit chord-and-tangent addition on `ECPoint C` (`main.tex:876-884`). -/
public noncomputable def ECPoint.add {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    ECPoint C → ECPoint C → ECPoint C
  | .zeroPoint, q => q
  | p, .zeroPoint => p
  | .affinePoint p, .affinePoint q => by
    classical
    exact if hx : p.x = q.x then
      if p.y = -q.y then .zeroPoint
      else p.double
    else
      let s := (p.y - q.y) / (p.x - q.x)
      let x' := s ^ 2 - p.x - q.x
      let y' := s * (p.x - x') - p.y
      .affinePoint ⟨x', y', onEC_add_ne p.h q.h hx⟩

/-- Zero instance on `ECPoint C`. -/
public instance instZeroECPoint {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    Zero (ECPoint C) := ⟨.zeroPoint⟩

/-- Negation instance on `ECPoint C`. -/
public instance instNegECPoint {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    Neg (ECPoint C) := ⟨ECPoint.neg⟩

/-- Addition instance on `ECPoint C`. -/
public noncomputable instance instAddECPoint {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    Add (ECPoint C) := ⟨ECPoint.add⟩

/-- Map `ECPoint C` into Mathlib's `C.toWeierstrass.toAffine.Point` (`main.tex:933-941`). -/
public def ECPoint.toWeierstrassPoint {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    ECPoint C → C.toWeierstrass.toAffine.Point
  | .zeroPoint => 0
  | .affinePoint p => .some p.x p.y ((C.nonsingular_iff p.x p.y).mpr p.h)

/-- Inverse map from Mathlib's `C.toWeierstrass.toAffine.Point` back to `ECPoint C`. -/
public def ECPoint.ofWeierstrassPoint {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    C.toWeierstrass.toAffine.Point → ECPoint C
  | .zero => .zeroPoint
  | .some x y h => .affinePoint ⟨x, y, (C.nonsingular_iff x y).mp h⟩

/-- Bijection between `ECPoint C` and Mathlib's `C.toWeierstrass.toAffine.Point`. -/
public def ecPointEquivWeierstrass {F : Type*} [Field F] (C : ShortWeierstrassCurve F) :
    ECPoint C ≃ C.toWeierstrass.toAffine.Point where
  toFun := ECPoint.toWeierstrassPoint
  invFun := ECPoint.ofWeierstrassPoint
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

/-- `ECPoint.toWeierstrassPoint` preserves `0`. -/
public theorem ECPoint.toWeierstrassPoint_zero {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    (0 : ECPoint C).toWeierstrassPoint = 0 := by
  rfl

/-- `ECPoint.toWeierstrassPoint` preserves negation. -/
public theorem ECPoint.toWeierstrassPoint_neg {F : Type*} [Field F] {C : ShortWeierstrassCurve F}
    (p : ECPoint C) :
    (-p).toWeierstrassPoint = -p.toWeierstrassPoint := by
  cases p with
  | zeroPoint =>
    change (ECPoint.neg .zeroPoint).toWeierstrassPoint = -0
    simp [ECPoint.neg, ECPoint.toWeierstrassPoint]
  | affinePoint p =>
    change (ECPoint.neg (.affinePoint p)).toWeierstrassPoint = _
    simp only [ECPoint.neg, ECPoint.toWeierstrassPoint, WeierstrassCurve.Affine.Point.neg_some,
      shortWeierstrass_negY]

/-- `ECPoint.toWeierstrassPoint` preserves addition (`main.tex:935-937`). -/
public theorem ECPoint.toWeierstrassPoint_add {F : Type*} [Field F] [DecidableEq F]
    {C : ShortWeierstrassCurve F} (p q : ECPoint C) :
    (p + q).toWeierstrassPoint = p.toWeierstrassPoint + q.toWeierstrassPoint := by
  change (ECPoint.add p q).toWeierstrassPoint = p.toWeierstrassPoint + q.toWeierstrassPoint
  cases p with
  | zeroPoint =>
    simp [ECPoint.add, ECPoint.toWeierstrassPoint]
  | affinePoint p =>
    cases q with
    | zeroPoint =>
      simp [ECPoint.add, ECPoint.toWeierstrassPoint]
    | affinePoint q =>
      simp only [ECPoint.add, ECPoint.toWeierstrassPoint]
      by_cases hx : p.x = q.x
      · rcases p with ⟨px, py, hph⟩
        rcases q with ⟨qx, qy, hqh⟩
        dsimp only at hx
        subst hx
        simp only [↓reduceDIte]
        by_cases hy : py = -qy
        · subst hy
          simp only [↓reduceIte]
          have hnegY : -qy = C.toWeierstrass.toAffine.negY px qy := by
            rw [shortWeierstrass_negY]
          exact (WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hnegY).symm
        · simp only [hy, ↓reduceIte, AffineECPoint.double]
          have hpq_y : py = qy := by
            have hsq : py ^ 2 = qy ^ 2 := by
              unfold onEC at hph hqh
              rw [hph, hqh]
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
            · exact h
            · exact absurd h hy
          subst hpq_y
          have hpy_ne : py ≠ 0 := by
            intro h0
            apply hy
            rw [h0, neg_zero]
          simp only [hpy_ne, ↓reduceDIte]
          have hnot : ¬ (px = px ∧ py = C.toWeierstrass.toAffine.negY px py) := by
            rw [shortWeierstrass_negY]
            exact fun h ↦ hy h.2
          rw [WeierstrassCurve.Affine.Point.add_some hnot]
          have hne_negY : py ≠ C.toWeierstrass.toAffine.negY px py := by
            rw [shortWeierstrass_negY]
            exact hy
          have hsl : C.toWeierstrass.toAffine.slope px px py py =
              (3 * px ^ 2 + C.a) / (2 * py) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne_negY, shortWeierstrass_negY]
            simp only [ShortWeierstrassCurve.toWeierstrass, mul_zero, zero_mul, add_zero, sub_zero,
              sub_neg_eq_add, ← two_mul]
          congr 1
          · rw [shortWeierstrass_addX, hsl]; ring
          · rw [shortWeierstrass_addY, hsl]; ring
      · simp only [hx, ↓reduceDIte]
        have hnot : ¬ (p.x = q.x ∧ p.y = C.toWeierstrass.toAffine.negY q.x q.y) := fun h ↦ hx h.1
        rw [WeierstrassCurve.Affine.Point.add_some hnot]
        have hsl : C.toWeierstrass.toAffine.slope p.x q.x p.y q.y = (p.y - q.y) / (p.x - q.x) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx
        congr 1
        · rw [shortWeierstrass_addX, hsl]
        · rw [shortWeierstrass_addY, hsl]

/-- Full abelian group structure on `ECPoint C` (including associativity) transferred from
Mathlib's `WeierstrassCurve.Affine.Point` (`main.tex:928-941`). -/
public noncomputable instance instAddCommGroupECPoint {F : Type*} [Field F]
    {C : ShortWeierstrassCurve F} : AddCommGroup (ECPoint C) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc p q r := by
    classical
    apply (ecPointEquivWeierstrass C).injective
    simp only [ecPointEquivWeierstrass, Equiv.coe_fn_mk, ECPoint.toWeierstrassPoint_add]
    exact add_assoc _ _ _
  zero_add p := by
    classical
    apply (ecPointEquivWeierstrass C).injective
    simp only [ecPointEquivWeierstrass, Equiv.coe_fn_mk, ECPoint.toWeierstrassPoint_add,
      ECPoint.toWeierstrassPoint_zero]
    exact zero_add _
  add_zero p := by
    classical
    apply (ecPointEquivWeierstrass C).injective
    simp only [ecPointEquivWeierstrass, Equiv.coe_fn_mk, ECPoint.toWeierstrassPoint_add,
      ECPoint.toWeierstrassPoint_zero]
    exact add_zero _
  neg_add_cancel p := by
    classical
    apply (ecPointEquivWeierstrass C).injective
    simp only [ecPointEquivWeierstrass, Equiv.coe_fn_mk, ECPoint.toWeierstrassPoint_add,
      ECPoint.toWeierstrassPoint_neg, ECPoint.toWeierstrassPoint_zero]
    exact neg_add_cancel _
  add_comm p q := by
    classical
    apply (ecPointEquivWeierstrass C).injective
    simp only [ecPointEquivWeierstrass, Equiv.coe_fn_mk, ECPoint.toWeierstrassPoint_add]
    exact add_comm _ _

/-- Additive group isomorphism `ECPoint C ≃+ C.toWeierstrass.toAffine.Point`
(`main.tex:935-937`). -/
public noncomputable def ecPointAddEquiv {F : Type*} [Field F] [DecidableEq F]
    (C : ShortWeierstrassCurve F) :
    ECPoint C ≃+ C.toWeierstrass.toAffine.Point where
  toEquiv := ecPointEquivWeierstrass C
  map_add' p q := ECPoint.toWeierstrassPoint_add p q

/-- Zero element of `ECPoint C` is `.zeroPoint`. -/
@[simp]
public theorem ECPoint.zero_eq {F : Type*} [Field F] {C : ShortWeierstrassCurve F} :
    (0 : ECPoint C) = .zeroPoint := rfl

/-- Negation of an affine point flips its `y`-coordinate. -/
@[simp]
public theorem ECPoint.neg_affinePoint {F : Type*} [Field F] {C : ShortWeierstrassCurve F}
    (p : AffineECPoint C) :
    -(ECPoint.affinePoint p) = .affinePoint ⟨p.x, -p.y, onEC_neg p.h⟩ := by
  rfl

/-- Explicit addition formula for two affine points with distinct `x`-coordinates. -/
public theorem ECPoint.add_affinePoint_of_x_ne {F : Type*} [Field F] {C : ShortWeierstrassCurve F}
    (p q : AffineECPoint C) (hx : p.x ≠ q.x) :
    ECPoint.affinePoint p + ECPoint.affinePoint q =
      .affinePoint ⟨((p.y - q.y) / (p.x - q.x)) ^ 2 - p.x - q.x,
        ((p.y - q.y) / (p.x - q.x)) *
          (p.x - (((p.y - q.y) / (p.x - q.x)) ^ 2 - p.x - q.x)) - p.y,
        onEC_add_ne p.h q.h hx⟩ := by
  change ECPoint.add (.affinePoint p) (.affinePoint q) = _
  simp [ECPoint.add, hx]

/-- Explicit doubling formula for an affine point with `y ≠ 0`. -/
public theorem ECPoint.add_self_affinePoint_of_y_ne {F : Type*} [Field F]
    {C : ShortWeierstrassCurve F} (p : AffineECPoint C) (hy : p.y ≠ 0) :
    ECPoint.affinePoint p + ECPoint.affinePoint p =
      .affinePoint ⟨((3 * p.x ^ 2 + C.a) / (2 * p.y)) ^ 2 - 2 * p.x,
        ((3 * p.x ^ 2 + C.a) / (2 * p.y)) *
          (p.x - (((3 * p.x ^ 2 + C.a) / (2 * p.y)) ^ 2 - 2 * p.x)) - p.y,
        onEC_double p.h hy⟩ := by
  have hny : p.y ≠ -p.y := by
    intro h
    have h2y : 2 * p.y = 0 := by linear_combination h
    exact mul_ne_zero C.two_ne_zero hy h2y
  change ECPoint.add (.affinePoint p) (.affinePoint p) = _
  simp [ECPoint.add, AffineECPoint.double, hny, hy]

/-! ### Concrete `secp256k1`, `secp256r1`, and 256-Bit Witness Curves -/

/-- The `secp256k1` field prime `2 ^ 256 - 2 ^ 32 - 977` (`main.tex:906`). -/
@[expose] def secp256k1Prime : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- The `secp256r1` field prime `2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1` (`main.tex:908`). -/
@[expose] def secp256r1Prime : ℕ := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

/-- The `secp256r1` curve constant `b` (`main.tex:909`). -/
@[expose] def secp256r1Beta : ℕ :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- The `secp256k1` elliptic curve `y ^ 2 = x ^ 3 + 7` over any field of characteristic
`secp256k1Prime` (`main.tex:905-906`). -/
public def secp256k1Curve (secpF : Type*) [Field secpF] [CharP secpF secp256k1Prime] :
    ShortWeierstrassCurve secpF where
  a := 0
  b := 7
  two_ne_zero := by
    intro h
    have hcast : ((2 : ℕ) : secpF) = 0 := by simpa using h
    have hdvd := (CharP.cast_eq_zero_iff secpF secp256k1Prime 2).mp hcast
    have : ¬ secp256k1Prime ∣ 2 := by unfold secp256k1Prime; decide
    exact this hdvd
  disc_ne_zero := by
    intro h
    have hcast : ((1323 : ℕ) : secpF) = 0 := by
      have : (4 * (0 : secpF) ^ 3 + 27 * (7 : secpF) ^ 2) = ((1323 : ℕ) : secpF) := by norm_num
      rwa [← this]
    have hdvd := (CharP.cast_eq_zero_iff secpF secp256k1Prime 1323).mp hcast
    have : ¬ secp256k1Prime ∣ 1323 := by unfold secp256k1Prime; decide
    exact this hdvd

/-- The linear coefficient of `secp256k1Curve` is `0`. -/
@[simp]
public theorem secp256k1Curve_a (secpF : Type*) [Field secpF] [CharP secpF secp256k1Prime] :
    (secp256k1Curve secpF).a = 0 := by rfl

/-- The constant coefficient of `secp256k1Curve` is `7`. -/
@[simp]
public theorem secp256k1Curve_b (secpF : Type*) [Field secpF] [CharP secpF secp256k1Prime] :
    (secp256k1Curve secpF).b = 7 := by rfl

/-- The `secp256r1` elliptic curve `y ^ 2 = x ^ 3 - 3 * x + b` over any field of characteristic
`secp256r1Prime` (`main.tex:907-909`). -/
public def secp256r1Curve (secpF : Type*) [Field secpF] [CharP secpF secp256r1Prime] :
    ShortWeierstrassCurve secpF where
  a := -3
  b := (secp256r1Beta : secpF)
  two_ne_zero := by
    intro h
    have hcast : ((2 : ℕ) : secpF) = 0 := by simpa using h
    have hdvd := (CharP.cast_eq_zero_iff secpF secp256r1Prime 2).mp hcast
    have : ¬ secp256r1Prime ∣ 2 := by unfold secp256r1Prime; decide
    exact this hdvd
  disc_ne_zero := by
    intro h
    have hcast : ((27 * secp256r1Beta ^ 2 - 108 : ℕ) : secpF) = 0 := by
      have hge : 108 ≤ 27 * secp256r1Beta ^ 2 := by unfold secp256r1Beta; decide
      rw [Nat.cast_sub hge]
      push_cast
      linear_combination h
    have hdvd := (CharP.cast_eq_zero_iff secpF secp256r1Prime _).mp hcast
    have : ¬ secp256r1Prime ∣ (27 * secp256r1Beta ^ 2 - 108) := by
      unfold secp256r1Prime secp256r1Beta
      decide
    exact this hdvd

/-- A 256-bit Proth prime `207 * 2 ^ 248 + 1` strictly exceeding `cairoPrime` and `< 2 ^ 256`,
used to construct unconditional non-vacuity witnesses for 256-bit curve arithmetic over
`ZMod cairoPrime`. -/
@[expose] def witnessPrime256 : ℕ := 207 * 2 ^ 248 + 1

private def witnessPrime256Cert : List (ℕ × ℕ) :=
  [ (6, 15625),
    (7, 986076131526264756764660706603482787091508043886278755962848663330078125),
    (8, 91618879902954948360660464566454262961259733355425659254006842468896612472277),
    (0, 19504443696385880794718370806533245775729444453415166030774268075276833680374),
    (0, 42282165316824780337012576576582716399370031217810537420878226114862929913147),
    (0, 35518346476850949034161624031675998792802474364608212271556392237729555290584),
    (0, 31094020163161914650163241489285334865183511263998513491625244910992742608867),
    (0, 49615465776020867864343514408249868806405486215055250710159848827459713599244),
    (0, 15773054514625338076007134548343032598797816931093290177639268076797446851875),
    (0, 35537969411550038080483539111950468969268178939045313826376727896502026267024),
    (0, 14270213242736917592655963793814279829063712967037935937487949200431288760672),
    (0, 72345320193142545524060273019399953674848488975769950579750908317645478941246),
    (0, 17743372244647694806821640695546283437557849148864769619202479750088918198662),
    (0, 57783332820005177340366802724988369122064124910308433070424603651304253261442),
    (0, 51625465484087303309562503643749777157070560771845733008398558117957415371662),
    (0, 35999984525796064971363441004818407757615468924345412707398715808585456622898),
    (0, 56376086625856728343923663057651675668032333190760347023717590873043107369574),
    (0, 39125271395493870763147264694325109705494647971002705677423150988177958833140),
    (0, 66857090364825814183157870649937753363882615563810073757080113682846762812165),
    (0, 24940302318749312501914409508373211759913966042359404249887995850327873414278),
    (0, 37877778512506332040318188951740938729065456692584982344197057040250163478744),
    (0, 61545344429876515513283608338833444733552246125337635062261176679459825923539),
    (0, 84297376402657519072970859123974677998195375413898017620548216810470177916351),
    (0, 8612399046269198421072921740543929563468812827908943408980171303088899393633),
    (0, 76071817554485042438141119707344667008279424061492953916963259620436736575815),
    (0, 63336905203178587483215793526632001397548785911326367667164912107596492900703),
    (0, 13731494356235999318366622924562268914988605421088718993072684611115936543185),
    (0, 76376688020134196894451150759035084918397618538798683612577617261058427373356),
    (0, 67751281609644678703187099462329766039494725346164503933648704426441273549689),
    (0, 37592459458084766609348176910037111788316205570067377337037946930592675428030),
    (0, 24980986171374461230835154988956860129547350761860974899269239764353995072021),
    (0, 53863856879647105485342232285710447088166281470542121693868154133710131039227),
    (0, 57010087981184612562766319663066074300725506435664677049118356742057957135433),
    (0, 26561831779402684254221086528549315715968818139938768291461199016357603929663),
    (0, 55335679472817411691884374420185145442110752190727677551454309709114440731821),
    (0, 88787980262119275686037374614522753145315535115735530843832848797352040863934),
    (0, 5200487528495302383571519700782926540274786094582122922641025180702217352916),
    (0, 64489209405770097537046167285657686043746429604920290955283296994451617900036),
    (0, 73852778152745070481164725781646840751939885219983649805271878471698947757101),
    (0, 14745590668611837685945320204673084213812712427062248813030569916579382250917),
    (0, 4938008670544706169102032159921453662972291912198154595715981613035288450100),
    (0, 6846105416410248892195840456228599084713105247742462203203148381056465072786),
    (0, 10074379925336483994918700762861677317474662331419324393957708126716753183901),
    (0, 50724611842245222235164235668233056735018141468252004160275143789329896926197),
    (0, 63191526101403829128170302833882237627558549211891909965055571303684747683858),
    (0, 62080607375258636434262889161816901045272040825587360181709293471939986759307),
    (0, 79936017423898532567667501527454609163883671516160374588560763756283028296857),
    (0, 55422770048821311776722417763922518123294617237332330616488155310275928690402),
    (0, 14488733365650761792924888823988514663953627459217996021456249783692321494641),
    (0, 53304186596444401951085799327645459183912388857174154117244230020909292307493),
    (0, 56151790863898744229424474632683885931704289977372669311266048545198937043672),
    (0, 52133241609798035835223086274939187642366220609031845153556668054948414076030),
    (0, 39487851622341726571778091991534600541565491055539418097779730370786529817654),
    (0, 61132262820027778340432181293177829749218407104782334852204106376944930674834),
    (0, 53186772710707467035078746856987929944202780654200021360791526850788239806733),
    (0, 57253926582183893723924048522108390691158083140542038233840596232671053252391),
    (0, 44840701783404581988614141290776120851348054907327019413637067689850734300696),
    (0, 65658309911877325173492433098939960615071396330391371388974959788166603359521),
    (0, 23065149633044922868676454197860737506345306540847211515024969636950661319688),
    (0, 63190826625106491259384105800512786705521997838872433216863042385785837884047),
    (0, 92770120596217319981126767205275409211088134188212940657356256315119294813418),
    (0, 58168470566886761648081629397325615030872667055472183222320511719942765982613),
    (0, 26259341342881279716364071156062755966074916500388414643839698382533834471425),
    (0, 93628759656736142393278101159368737990730026663232799828780155818898507169792) ]

/-- Unconditional proof that `witnessPrime256` is prime (via Proth's theorem with witness `a = 5`).
-/
public theorem witnessPrime256_prime : Nat.Prime witnessPrime256 := by
  unfold witnessPrime256
  apply nat_prime_proth (a := 5) (by decide) (by decide) (by decide)
  have hexp : evalNibbles 0 witnessPrime256Cert = 207 * 2 ^ (248 - 1) := by
    unfold witnessPrime256Cert
    decide
  rw [← hexp]
  exact checkPow16Chain_sound 5 (207 * 2 ^ 248 + 1) 1 0
    (207 * 2 ^ 248) witnessPrime256Cert (by decide) (by unfold witnessPrime256Cert; decide)

private lemma witnessCurve256_two_ne_zero : (2 : ZMod witnessPrime256) ≠ 0 := by decide

private lemma witnessCurve256_disc_ne_zero :
    4 * (0 : ZMod witnessPrime256) ^ 3 + 27 * (7 : ZMod witnessPrime256) ^ 2 ≠ 0 := by decide

/-- The `y ^ 2 = x ^ 3 + 7` short Weierstrass curve over the verified 256-bit prime field
`ZMod witnessPrime256`. -/
public def witnessCurve256 :
    have : Fact witnessPrime256.Prime := ⟨witnessPrime256_prime⟩
    ShortWeierstrassCurve (ZMod witnessPrime256) := by
  have : Fact witnessPrime256.Prime := ⟨witnessPrime256_prime⟩
  exact ⟨0, 7, witnessCurve256_two_ne_zero, witnessCurve256_disc_ne_zero⟩

/-! ### Three-Limb `BigInt3` Representations and `BddECPointData` -/

/-- The limb base `BASE = 2 ^ 86` used to represent 256-bit integers across three Cairo field
elements (`main.tex:965`). -/
@[expose] def bigintBase : ℤ := 2 ^ 86

/-- The top-limb bound `D2_BOUND = 2 ^ 84` (`86 + 86 + 84 = 256` bits, `main.tex:1025-1026`). -/
@[expose] def d2Bound : ℤ := 2 ^ 84

/-- Three Cairo field elements representing a 256-bit integer in base `2 ^ 86` (`main.tex:966`). -/
@[ext]
public structure BigInt3 (F : Type*) where
  /-- Least-significant limb `d0`. -/
  d0 : F
  /-- Middle limb `d1`. -/
  d1 : F
  /-- Most-significant limb `d2`. -/
  d2 : F

/-- Three integer limbs `(i0, i1, i2)` backing a `BigInt3` (`main.tex:970-982, 1017`). -/
@[ext]
public structure IntBigInt3 where
  /-- Least-significant integer limb `i0`. -/
  i0 : ℤ
  /-- Middle integer limb `i1`. -/
  i1 : ℤ
  /-- Most-significant integer limb `i2`. -/
  i2 : ℤ

/-- Integer value `i0 + i1 * BASE + i2 * BASE ^ 2` represented by `x : IntBigInt3`
(`main.tex:974`). -/
@[expose] def IntBigInt3.val (x : IntBigInt3) : ℤ :=
  x.i0 + x.i1 * bigintBase + x.i2 * bigintBase ^ 2

/-- Cast an `IntBigInt3` componentwise into `BigInt3 F`. -/
@[expose] def IntBigInt3.toBigInt3 {F : Type*} [Ring F] (x : IntBigInt3) : BigInt3 F :=
  ⟨(x.i0 : F), (x.i1 : F), (x.i2 : F)⟩

/-- Uniform absolute-value limb bound `|i0|, |i1|, |i2| ≤ B` (`main.tex:1162-1164`). -/
public def IntBigInt3.bounded (x : IntBigInt3) (B : ℤ) : Prop :=
  |x.i0| ≤ B ∧ |x.i1| ≤ B ∧ |x.i2| ≤ B

/-- Tight asymmetric limb bound `|i0| < BASE`, `|i1| < BASE`, `|i2| < B2` (`main.tex:1025-1026`).
-/
public def IntBigInt3.bounded' (x : IntBigInt3) (B2 : ℤ) : Prop :=
  |x.i0| < bigintBase ∧ |x.i1| < bigintBase ∧ |x.i2| < B2

/-- Canonical base-`2 ^ 86` decomposition of a natural number `n` into three integer limbs. -/
@[expose] def IntBigInt3.ofNat (n : ℕ) : IntBigInt3 :=
  ⟨(n % 2 ^ 86 : ℕ), ((n / 2 ^ 86) % 2 ^ 86 : ℕ), (n / 2 ^ 172 : ℕ)⟩

/-- `IntBigInt3.ofNat n` has exact value `n`. -/
public theorem IntBigInt3.ofNat_val (n : ℕ) : (IntBigInt3.ofNat n).val = (n : ℤ) := by
  unfold IntBigInt3.val IntBigInt3.ofNat bigintBase
  dsimp only
  omega

/-- Every natural number `n < 2 ^ 256` has canonical `IntBigInt3.ofNat n` satisfying
`bounded' d2Bound`. -/
public theorem IntBigInt3.ofNat_bounded' {n : ℕ} (hn : n < 2 ^ 256) :
    (IntBigInt3.ofNat n).bounded' d2Bound := by
  unfold IntBigInt3.bounded' IntBigInt3.ofNat bigintBase d2Bound
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : n % 2 ^ 86 < 2 ^ 86 := Nat.mod_lt n (by decide)
    omega
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : (n / 2 ^ 86) % 2 ^ 86 < 2 ^ 86 := Nat.mod_lt _ (by decide)
    omega
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : n / 2 ^ 172 < 2 ^ 84 := by omega
    omega

/-- Negate an `IntBigInt3` componentwise. -/
@[expose] def IntBigInt3.neg (x : IntBigInt3) : IntBigInt3 :=
  ⟨-x.i0, -x.i1, -x.i2⟩

/-- Componentwise negation negates `IntBigInt3.val`. -/
public theorem IntBigInt3.neg_val (x : IntBigInt3) : x.neg.val = -x.val := by
  unfold IntBigInt3.neg IntBigInt3.val
  ring

/-- Componentwise negation preserves `bounded'`. -/
public theorem IntBigInt3.neg_bounded' {x : IntBigInt3} {B2 : ℤ} (h : x.bounded' B2) :
    x.neg.bounded' B2 := by
  unfold IntBigInt3.bounded' at h ⊢
  unfold IntBigInt3.neg
  simpa [abs_neg] using h

/-- Cairo representation of an elliptic-curve point as a pair of `BigInt3` coordinates
(`main.tex:1010-1013`). -/
@[ext]
public structure EcPoint (F : Type*) where
  /-- Three-limb `x`-coordinate (`⟨0, 0, 0⟩` represents the point at infinity). -/
  x : BigInt3 F
  /-- Three-limb `y`-coordinate. -/
  y : BigInt3 F

/-- Cairo representation of a 256-bit unsigned integer as two 128-bit field elements
(`main.tex:1062-1064, 1082-1083`). -/
@[ext]
public structure Uint256 (F : Type*) where
  /-- Low 128 bits. -/
  low : F
  /-- High 128 bits. -/
  high : F

/-- Witness data certifying that a Cairo `EcPoint F` represents a bounded point on the short
Weierstrass elliptic curve `C` over `secpF` (`main.tex:1022-1030`). -/
public structure BddECPointData {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (pt : EcPoint F) where
  /-- Integer-limb witness for the `x`-coordinate. -/
  ix : IntBigInt3
  /-- Integer-limb witness for the `y`-coordinate. -/
  iy : IntBigInt3
  /-- Bound on the limbs of `ix`. -/
  ixbdd : ix.bounded' d2Bound
  /-- Bound on the limbs of `iy`. -/
  iybdd : iy.bounded' d2Bound
  /-- Cast relation `pt.x = ix.toBigInt3`. -/
  ptxeq : pt.x = ix.toBigInt3
  /-- Cast relation `pt.y = iy.toBigInt3`. -/
  ptyeq : pt.y = iy.toBigInt3
  /-- Either `pt.x = ⟨0, 0, 0⟩` (point at infinity) or `(ix.val, iy.val)` lies on `C`. -/
  onCurve : pt.x = ⟨0, 0, 0⟩ ∨ onEC C.a C.b (ix.val : secpF) (iy.val : secpF)

/-- Interpret `BddECPointData C pt` as an element of the elliptic curve group `ECPoint C`
(`main.tex:1035-1037, 1044-1047`). -/
public noncomputable def BddECPointData.toECPoint {F secpF : Type*} [Field F] [Field secpF]
    {C : ShortWeierstrassCurve secpF} {pt : EcPoint F}
    (h : BddECPointData C pt) : ECPoint C := by
  classical
  exact if h0 : pt.x = ⟨0, 0, 0⟩ then .zeroPoint
  else .affinePoint ⟨(h.ix.val : secpF), (h.iy.val : secpF), h.onCurve.resolve_left h0⟩

/-- `h.toECPoint = 0` iff `pt.x = ⟨0, 0, 0⟩`. -/
public theorem BddECPointData.toECPoint_eq_zero_iff {F secpF : Type*} [Field F] [Field secpF]
    {C : ShortWeierstrassCurve secpF} {pt : EcPoint F} (h : BddECPointData C pt) :
    h.toECPoint = 0 ↔ pt.x = ⟨0, 0, 0⟩ := by
  classical
  unfold BddECPointData.toECPoint
  by_cases h0 : pt.x = ⟨0, 0, 0⟩
  · simp [h0]
  · simp [h0]

/-- Canonical `BddECPointData` for the zero point `⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩`. -/
public def zeroBddECPointData {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) :
    BddECPointData C (⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ : EcPoint F) where
  ix := ⟨0, 0, 0⟩
  iy := ⟨0, 0, 0⟩
  ixbdd := by unfold IntBigInt3.bounded' bigintBase d2Bound; norm_num
  iybdd := by unfold IntBigInt3.bounded' bigintBase d2Bound; norm_num
  ptxeq := by simp [IntBigInt3.toBigInt3]
  ptyeq := by simp [IntBigInt3.toBigInt3]
  onCurve := Or.inl rfl

/-- `zeroBddECPointData` represents `0 : ECPoint C`. -/
public theorem zeroBddECPointData_toECPoint {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) :
    (zeroBddECPointData (F := F) C).toECPoint = 0 := by
  exact (BddECPointData.toECPoint_eq_zero_iff _).mpr rfl

/-! ### High-Level Specifications for Curve Operations and Windowed Scalar Multiplication -/

/-- Specification of `fast_ec_add` (`main.tex:1040-1047`): given bounded curve points `pt0` and
`pt1` whose `x`-coordinates differ (or one of which is `0`), `ret1` represents `pt0 + pt1`. -/
public def specFastEcAdd {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (pt0 pt1 ret1 : EcPoint F) : Prop :=
  ∀ h0 : BddECPointData C pt0,
  ∀ h1 : BddECPointData C pt1,
    ((h0.ix.val : secpF) ≠ (h1.ix.val : secpF) ∨ h0.toECPoint = 0 ∨ h1.toECPoint = 0) →
    ∃ hret : BddECPointData C ret1, hret.toECPoint = h0.toECPoint + h1.toECPoint

/-- Specification of general elliptic-curve addition `ec_add` (`main.tex:1055-1057`). -/
public def specEcAdd {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (pt0 pt1 ret1 : EcPoint F) : Prop :=
  ∀ h0 : BddECPointData C pt0,
  ∀ h1 : BddECPointData C pt1,
    ∃ hret : BddECPointData C ret1, hret.toECPoint = h0.toECPoint + h1.toECPoint

/-- Apply `specEcAdd` to bounded witnesses `h0` and `h1`. -/
public theorem specEcAdd_apply {F secpF : Type*} [Field F] [Field secpF]
    {C : ShortWeierstrassCurve secpF} {pt0 pt1 ret1 : EcPoint F}
    (h : specEcAdd C pt0 pt1 ret1) (h0 : BddECPointData C pt0) (h1 : BddECPointData C pt1) :
    ∃ hret : BddECPointData C ret1, hret.toECPoint = h0.toECPoint + h1.toECPoint :=
  h h0 h1

/-- Specification of elliptic-curve doubling `ec_double`. -/
public def specEcDouble {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (pt ret : EcPoint F) : Prop :=
  ∀ hpt : BddECPointData C pt,
    ∃ hret : BddECPointData C ret, hret.toECPoint = hpt.toECPoint + hpt.toECPoint

/-- Specification of elliptic-curve negation `ec_negate`. -/
public def specEcNegate {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (pt ret : EcPoint F) : Prop :=
  ∀ hpt : BddECPointData C pt,
    ∃ hret : BddECPointData C ret, hret.toECPoint = -hpt.toECPoint

/-- Apply `specEcNegate` to a bounded witness `hpt`. -/
public theorem specEcNegate_apply {F secpF : Type*} [Field F] [Field secpF]
    {C : ShortWeierstrassCurve secpF} {pt ret : EcPoint F}
    (h : specEcNegate C pt ret) (hpt : BddECPointData C pt) :
    ∃ hret : BddECPointData C ret, hret.toECPoint = -hpt.toECPoint :=
  h hpt

/-- Soundness of three-limb negation (`ret.x = pt.x`, `ret.y = -pt.y`): satisfies `specEcNegate`.
-/
public theorem ecNegate_limb_sound {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (pt ret : EcPoint F)
    (hx : ret.x = pt.x)
    (hy0 : ret.y.d0 = -pt.y.d0) (hy1 : ret.y.d1 = -pt.y.d1) (hy2 : ret.y.d2 = -pt.y.d2) :
    specEcNegate C pt ret := by
  intro hpt
  have hret_y : ret.y = hpt.iy.neg.toBigInt3 := by
    ext
    · rw [hy0, hpt.ptyeq]; simp [IntBigInt3.toBigInt3, IntBigInt3.neg]
    · rw [hy1, hpt.ptyeq]; simp [IntBigInt3.toBigInt3, IntBigInt3.neg]
    · rw [hy2, hpt.ptyeq]; simp [IntBigInt3.toBigInt3, IntBigInt3.neg]
  have hon : ret.x = ⟨0, 0, 0⟩ ∨ onEC C.a C.b (hpt.ix.val : secpF) (hpt.iy.neg.val : secpF) := by
    rcases hpt.onCurve with h0 | hon
    · exact Or.inl (hx.trans h0)
    · right
      rw [IntBigInt3.neg_val, Int.cast_neg]
      exact onEC_neg hon
  refine ⟨⟨hpt.ix, hpt.iy.neg, hpt.ixbdd, IntBigInt3.neg_bounded' hpt.iybdd,
    hx.trans hpt.ptxeq, hret_y, hon⟩, ?_⟩
  classical
  unfold BddECPointData.toECPoint
  by_cases h0 : pt.x = ⟨0, 0, 0⟩
  · have h0' : ret.x = ⟨0, 0, 0⟩ := hx.trans h0
    simp only [h0, h0', ↓reduceDIte]
    change (0 : ECPoint C) = -(0 : ECPoint C)
    exact neg_zero.symm
  · have h0' : ret.x ≠ ⟨0, 0, 0⟩ := fun h ↦ h0 (hx.symm.trans h)
    simp only [h0, h0', ↓reduceDIte, ECPoint.neg_affinePoint]
    congr 1
    ext
    · rfl
    · simp [IntBigInt3.neg_val]

/-- Soundness of verified three-limb `fast_ec_add`: if zero-point branches return the other point,
and otherwise verified bounded three-limb outputs `(ix', iy')` and slope `is` satisfy the chord
equations modulo `secpF` with `ret1.x ≠ ⟨0, 0, 0⟩`, then `specFastEcAdd` holds. -/
public theorem fastEcAdd_limb_sound {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (pt0 pt1 ret1 : EcPoint F)
    (h_zero0 : pt0.x = ⟨0, 0, 0⟩ → ret1 = pt1)
    (h_zero1 : pt1.x = ⟨0, 0, 0⟩ → ret1 = pt0)
    (h_nz : ∀ (h0 : BddECPointData C pt0) (h1 : BddECPointData C pt1),
      pt0.x ≠ ⟨0, 0, 0⟩ → pt1.x ≠ ⟨0, 0, 0⟩ → (h0.ix.val : secpF) ≠ (h1.ix.val : secpF) →
      ∃ (s : secpF) (ix' iy' : IntBigInt3),
        ix'.bounded' d2Bound ∧ iy'.bounded' d2Bound ∧
        ret1.x = ix'.toBigInt3 ∧ ret1.y = iy'.toBigInt3 ∧
        ret1.x ≠ ⟨0, 0, 0⟩ ∧
        s * ((h0.ix.val : secpF) - (h1.ix.val : secpF)) =
          (h0.iy.val : secpF) - (h1.iy.val : secpF) ∧
        (ix'.val : secpF) = s ^ 2 - (h0.ix.val : secpF) - (h1.ix.val : secpF) ∧
        (iy'.val : secpF) = s * ((h0.ix.val : secpF) - (ix'.val : secpF)) - (h0.iy.val : secpF)) :
    specFastEcAdd C pt0 pt1 ret1 := by
  classical
  intro h0 h1 hcond
  by_cases hz0 : pt0.x = ⟨0, 0, 0⟩
  · have hret : ret1 = pt1 := h_zero0 hz0
    subst hret
    refine ⟨h1, ?_⟩
    rw [(BddECPointData.toECPoint_eq_zero_iff h0).mpr hz0, zero_add]
  · by_cases hz1 : pt1.x = ⟨0, 0, 0⟩
    · have hret : ret1 = pt0 := h_zero1 hz1
      subst hret
      refine ⟨h0, ?_⟩
      rw [(BddECPointData.toECPoint_eq_zero_iff h1).mpr hz1, add_zero]
    · have hxne : (h0.ix.val : secpF) ≠ (h1.ix.val : secpF) := by
        rcases hcond with hx | h0z | h1z
        · exact hx
        · exact absurd ((BddECPointData.toECPoint_eq_zero_iff h0).mp h0z) hz0
        · exact absurd ((BddECPointData.toECPoint_eq_zero_iff h1).mp h1z) hz1
      obtain ⟨s, ix', iy', hxb, hyb, hrx, hry, hrnz, hs, hx', hy'⟩ :=
        h_nz h0 h1 hz0 hz1 hxne
      have hdx : (h0.ix.val : secpF) - (h1.ix.val : secpF) ≠ 0 := sub_ne_zero.mpr hxne
      have hs_eq : s = ((h0.iy.val : secpF) - (h1.iy.val : secpF)) /
          ((h0.ix.val : secpF) - (h1.ix.val : secpF)) := eq_div_of_mul_eq hdx hs
      have hon0 : onEC C.a C.b (h0.ix.val : secpF) (h0.iy.val : secpF) :=
        h0.onCurve.resolve_left hz0
      have hon1 : onEC C.a C.b (h1.ix.val : secpF) (h1.iy.val : secpF) :=
        h1.onCurve.resolve_left hz1
      have hon' : onEC C.a C.b (ix'.val : secpF) (iy'.val : secpF) := by
        rw [hy', hx', hs_eq]
        exact onEC_add_ne hon0 hon1 hxne
      let hret : BddECPointData C ret1 :=
        ⟨ix', iy', hxb, hyb, hrx, hry, Or.inr hon'⟩
      refine ⟨hret, ?_⟩
      unfold BddECPointData.toECPoint
      simp only [hz0, hz1, hrnz, ↓reduceDIte]
      rw [ECPoint.add_affinePoint_of_x_ne _ _ hxne]
      congr 1
      ext
      · dsimp only [hret]
        rw [hx', hs_eq]
      · dsimp only [hret]
        rw [hy', hx', hs_eq]

/-- Specification of `ec_mul_by_uint256` (`main.tex:1078-1085`): asserts that `scalar.low` and
`scalar.high` represent 128-bit unsigned integers `n0, n1 < 2 ^ 128` and that `ρRes` represents
`(2 ^ 128 * n1 + n0) • point`. -/
public def specEcMulByUint256 {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (_mem : F → F) (_κ : ℕ) (_rangeCheckPtr : F)
    (point : EcPoint F) (scalar : Uint256 F) (_ρRangeCheckPtr : F)
    (ρRes : EcPoint F) : Prop :=
  ∀ hpt : BddECPointData C point,
    ∃ n0 : ℕ, n0 < 2 ^ 128 ∧ scalar.low = (n0 : F) ∧
    ∃ n1 : ℕ, n1 < 2 ^ 128 ∧ scalar.high = (n1 : F) ∧
    ∃ hres : BddECPointData C ρRes,
      hres.toECPoint = (2 ^ 128 * n1 + n0) • hpt.toECPoint

/-- Invariant for the 16-entry precomputed multiples table `[0•P, 1•P, ..., 15•P]` used by
`ec_mul_by_uint256` (`main.tex:1072-1075`). -/
public def IsMulTable16 {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (point : EcPoint F) (table : Fin 16 → EcPoint F) : Prop :=
  ∀ hpt : BddECPointData C point, ∀ d : Fin 16,
    ∃ hd : BddECPointData C (table d), hd.toECPoint = d.val • hpt.toECPoint

/-- Inductive construction of a valid 16-multiple table from `zero` and `specEcAdd`. -/
public theorem buildMulTable16_sound {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (point : EcPoint F) (table : Fin 16 → EcPoint F)
    (h0 : table 0 = ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩)
    (hstep : ∀ i : Fin 15, specEcAdd C (table i.castSucc) point (table i.succ)) :
    IsMulTable16 C point table := by
  intro hpt ⟨k, hk⟩
  induction k with
  | zero =>
    have h0' : table ⟨0, hk⟩ = ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ := h0
    refine ⟨h0'.symm ▸ zeroBddECPointData C, ?_⟩
    simp only [zero_smul]
    exact (BddECPointData.toECPoint_eq_zero_iff _).mpr (congrArg EcPoint.x h0')
  | succ k ih =>
    have hk' : k < 15 := by omega
    obtain ⟨hk_data, hk_eq⟩ := ih (by omega)
    obtain ⟨hsucc_data, hsucc_eq⟩ := hstep ⟨k, hk'⟩ hk_data hpt
    refine ⟨hsucc_data, ?_⟩
    rw [hsucc_eq, hk_eq, succ_nsmul]

/-- One 4-bit Horner window step: given an accumulator representing `m • P` and a nibble `d < 16`
looked up in a valid 16-multiple table, four doublings followed by addition of `table[d]` produces
`(16 * m + d) • P`. -/
public theorem windowedStep_sound {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (point : EcPoint F) (table : Fin 16 → EcPoint F)
    (htab : IsMulTable16 C point table)
    (acc d1 d2 d3 d4 accNext : EcPoint F) (d : Fin 16)
    (hd1 : specEcDouble C acc d1)
    (hd2 : specEcDouble C d1 d2)
    (hd3 : specEcDouble C d2 d3)
    (hd4 : specEcDouble C d3 d4)
    (hadd : specEcAdd C d4 (table d) accNext) :
    ∀ (hpt : BddECPointData C point) (m : ℕ),
      (∃ hacc : BddECPointData C acc, hacc.toECPoint = m • hpt.toECPoint) →
      ∃ hnext : BddECPointData C accNext, hnext.toECPoint = (16 * m + d.val) • hpt.toECPoint := by
  intro hpt m ⟨hacc, hacc_eq⟩
  obtain ⟨h1, heq1⟩ := hd1 hacc
  obtain ⟨h2, heq2⟩ := hd2 h1
  obtain ⟨h3, heq3⟩ := hd3 h2
  obtain ⟨h4, heq4⟩ := hd4 h3
  obtain ⟨hd, hdeq⟩ := htab hpt d
  obtain ⟨hnext, hnext_eq⟩ := hadd h4 hd
  refine ⟨hnext, ?_⟩
  rw [hnext_eq, hdeq, heq4, heq3, heq2, heq1, hacc_eq]
  rw [add_nsmul]
  have h16 : (16 * m) • hpt.toECPoint =
      (((m • hpt.toECPoint + m • hpt.toECPoint) + (m • hpt.toECPoint + m • hpt.toECPoint)) +
        ((m • hpt.toECPoint + m • hpt.toECPoint) + (m • hpt.toECPoint + m • hpt.toECPoint))) +
      (((m • hpt.toECPoint + m • hpt.toECPoint) + (m • hpt.toECPoint + m • hpt.toECPoint)) +
        ((m • hpt.toECPoint + m • hpt.toECPoint) + (m • hpt.toECPoint + m • hpt.toECPoint))) := by
    have hmul : 16 * m = (((m + m) + (m + m)) + ((m + m) + (m + m))) +
        (((m + m) + (m + m)) + ((m + m) + (m + m))) := by omega
    rw [hmul]
    simp only [add_nsmul]
  rw [h16]

/-- Soundness of the full 64-nibble (256-bit) windowed scalar multiplication procedure
(`main.tex:1059-1093`): given range-checked 128-bit limbs `scalar.low` and `scalar.high`, a valid
16-multiple table, and 64 Horner 4-bit window steps (each performing four doublings followed by
adding `table[nibble]`), the output satisfies `specEcMulByUint256`. -/
public theorem windowedEcMul_sound {F secpF : Type*} [Field F] [Field secpF]
    (C : ShortWeierstrassCurve secpF) (mem : F → F) (κ : ℕ) (rangeCheckPtr ρRangeCheckPtr : F)
    (point : EcPoint F) (scalar : Uint256 F) (table : Fin 16 → EcPoint F)
    (accs : Fin 65 → EcPoint F)
    (hlow : isRangeChecked (2 ^ 128) scalar.low)
    (hhigh : isRangeChecked (2 ^ 128) scalar.high)
    (htab : IsMulTable16 C point table)
    (hinit : accs 0 = ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩)
    (hsteps : ∀ n0 n1 : ℕ, n0 < 2 ^ 128 → n1 < 2 ^ 128 →
      scalar.low = (n0 : F) → scalar.high = (n1 : F) →
      ∀ j : Fin 64,
        ∃ d1 d2 d3 d4 : EcPoint F,
          specEcDouble C (accs j.castSucc) d1 ∧
          specEcDouble C d1 d2 ∧
          specEcDouble C d2 d3 ∧
          specEcDouble C d3 d4 ∧
          specEcAdd C d4
            (table ⟨((2 ^ 128 * n1 + n0) / 16 ^ (63 - j.val)) % 16, Nat.mod_lt _ (by decide)⟩)
            (accs j.succ)) :
    specEcMulByUint256 C mem κ rangeCheckPtr point scalar ρRangeCheckPtr (accs (Fin.last 64)) := by
  intro hpt
  obtain ⟨n0, hn0, hlow_eq⟩ := isRangeChecked_iff.mp hlow
  obtain ⟨n1, hn1, hhigh_eq⟩ := isRangeChecked_iff.mp hhigh
  refine ⟨n0, hn0, hlow_eq, n1, hn1, hhigh_eq, ?_⟩
  set N := 2 ^ 128 * n1 + n0
  have hN_lt : N < 16 ^ 64 := by
    have : 16 ^ 64 = 2 ^ 256 := by norm_num
    omega
  have hinv : ∀ k : ℕ, (hk : k ≤ 64) →
      ∃ hacc : BddECPointData C (accs ⟨k, by omega⟩),
        hacc.toECPoint = (N / 16 ^ (64 - k)) • hpt.toECPoint := by
    intro k hk
    induction k with
    | zero =>
      have hdiv0 : N / 16 ^ 64 = 0 := Nat.div_eq_of_lt hN_lt
      have hinit' : accs ⟨0, by omega⟩ = ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ := hinit
      refine ⟨hinit'.symm ▸ zeroBddECPointData C, ?_⟩
      simp only [Nat.sub_zero, hdiv0, zero_smul]
      exact (BddECPointData.toECPoint_eq_zero_iff _).mpr (congrArg EcPoint.x hinit')
    | succ k ih =>
      obtain ⟨hprev, hprev_eq⟩ := ih (by omega)
      obtain ⟨d1, d2, d3, d4, hd1, hd2, hd3, hd4, hadd⟩ :=
        hsteps n0 n1 hn0 hn1 hlow_eq hhigh_eq ⟨k, by omega⟩
      let nib : Fin 16 := ⟨(N / 16 ^ (63 - k)) % 16, Nat.mod_lt _ (by decide)⟩
      obtain ⟨hnext, hnext_eq⟩ :=
        windowedStep_sound C point table htab (accs ⟨k, by omega⟩) d1 d2 d3 d4
          (accs ⟨k + 1, by omega⟩) nib hd1 hd2 hd3 hd4 hadd hpt (N / 16 ^ (64 - k))
          ⟨hprev, hprev_eq⟩
      refine ⟨hnext, ?_⟩
      have hexp : 64 - k = (63 - k) + 1 := by omega
      have hdiv_step : 16 * (N / 16 ^ (64 - k)) + nib.val = N / 16 ^ (64 - (k + 1)) := by
        have hsub : 64 - (k + 1) = 63 - k := by omega
        dsimp only [nib]
        rw [hsub, hexp, pow_succ, ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (N / 16 ^ (63 - k)) 16
        omega
      simpa only [hdiv_step] using hnext_eq
  obtain ⟨hres, hres_eq⟩ := hinv 64 le_rfl
  refine ⟨hres, ?_⟩
  simpa using hres_eq

/-! ### Unconditional Non-Vacuity Witness on `ZMod cairoPrime` and `ZMod witnessPrime256` -/

private def witnessY1 : ℕ :=
  19355464596390947164623646696787005439384261013489883377590874119245455787699

private def witnessY2 : ℕ :=
  42215504949824579108611379455000845218585964082010702457430069056735834788704

private lemma witnessY1_lt : witnessY1 < 2 ^ 256 := by unfold witnessY1; decide
private lemma witnessY2_lt : witnessY2 < 2 ^ 256 := by unfold witnessY2; decide

private lemma witnessP1_onEC_zmod :
    onEC (0 : ZMod witnessPrime256) 7 (1 : ZMod witnessPrime256)
      (witnessY1 : ZMod witnessPrime256) := by
  unfold onEC witnessY1
  decide

private lemma witnessP2_onEC_zmod :
    onEC (0 : ZMod witnessPrime256) 7 (3 : ZMod witnessPrime256)
      (witnessY2 : ZMod witnessPrime256) := by
  unfold onEC witnessY2
  decide

private lemma three_ne_zero_cairo : (3 : ZMod cairoPrime) ≠ 0 := by decide
private lemma one_ne_three_witness256 :
    ((1 : ℕ) : ZMod witnessPrime256) ≠ ((3 : ℕ) : ZMod witnessPrime256) := by decide

/-- Unconditional joint non-vacuity witness for Section 6: over the Cairo field `ZMod cairoPrime`
and the larger 256-bit Proth prime field `ZMod witnessPrime256`, there exist two distinct non-zero
bounded elliptic curve points on `y ^ 2 = x ^ 3 + 7` with distinct `x`-coordinates and verified
`BddECPointData`, inhabiting `ECPoint`, `AddCommGroup`, `specFastEcAdd`, and `specEcMulByUint256`.
-/
public theorem ellipticCurves_nonvacuity :
    have : Fact cairoPrime.Prime := ⟨cairoPrime_prime⟩
    have : Fact witnessPrime256.Prime := ⟨witnessPrime256_prime⟩
    cairoPrime < witnessPrime256 ∧
    ∃ (pt0 pt1 : EcPoint (ZMod cairoPrime))
      (h0 : BddECPointData witnessCurve256 pt0)
      (h1 : BddECPointData witnessCurve256 pt1),
      h0.toECPoint ≠ 0 ∧ h1.toECPoint ≠ 0 ∧
      (h0.ix.val : ZMod witnessPrime256) ≠ (h1.ix.val : ZMod witnessPrime256) ∧
      h0.toECPoint + h1.toECPoint = h1.toECPoint + h0.toECPoint := by
  have hlt : cairoPrime < witnessPrime256 :=
    lt_trans cairoPrime_lt_two_pow_252 (by unfold witnessPrime256; norm_num)
  have : Fact cairoPrime.Prime := ⟨cairoPrime_prime⟩
  have : Fact witnessPrime256.Prime := ⟨witnessPrime256_prime⟩
  let ix0 := IntBigInt3.ofNat 1
  let iy0 := IntBigInt3.ofNat witnessY1
  let ix1 := IntBigInt3.ofNat 3
  let iy1 := IntBigInt3.ofNat witnessY2
  let pt0 : EcPoint (ZMod cairoPrime) := ⟨ix0.toBigInt3, iy0.toBigInt3⟩
  let pt1 : EcPoint (ZMod cairoPrime) := ⟨ix1.toBigInt3, iy1.toBigInt3⟩
  have h0_on : onEC witnessCurve256.a witnessCurve256.b
      (ix0.val : ZMod witnessPrime256) (iy0.val : ZMod witnessPrime256) := by
    simp only [ix0, iy0, IntBigInt3.ofNat_val, Int.cast_natCast, Nat.cast_one]
    exact witnessP1_onEC_zmod
  have h1_on : onEC witnessCurve256.a witnessCurve256.b
      (ix1.val : ZMod witnessPrime256) (iy1.val : ZMod witnessPrime256) := by
    simp only [ix1, iy1, IntBigInt3.ofNat_val, Int.cast_natCast, Nat.cast_ofNat]
    exact witnessP2_onEC_zmod
  let h0 : BddECPointData witnessCurve256 pt0 :=
    ⟨ix0, iy0, IntBigInt3.ofNat_bounded' (by decide), IntBigInt3.ofNat_bounded' witnessY1_lt,
      rfl, rfl, Or.inr h0_on⟩
  let h1 : BddECPointData witnessCurve256 pt1 :=
    ⟨ix1, iy1, IntBigInt3.ofNat_bounded' (by decide), IntBigInt3.ofNat_bounded' witnessY2_lt,
      rfl, rfl, Or.inr h1_on⟩
  refine ⟨hlt, pt0, pt1, h0, h1, ?_, ?_, ?_, add_comm _ _⟩
  · rw [ne_eq, BddECPointData.toECPoint_eq_zero_iff]
    intro heq
    have hd0 := congrArg BigInt3.d0 heq
    change (1 : ZMod cairoPrime) = 0 at hd0
    exact one_ne_zero hd0
  · rw [ne_eq, BddECPointData.toECPoint_eq_zero_iff]
    intro heq
    have hd0 := congrArg BigInt3.d0 heq
    change (3 : ZMod cairoPrime) = 0 at hd0
    exact three_ne_zero_cairo hd0
  · simp only [h0, h1, ix0, ix1, IntBigInt3.ofNat_val, Int.cast_natCast]
    exact one_ne_three_witness256

end Papers.arxiv_2501_15002

end

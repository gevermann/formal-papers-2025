module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Tippeconnic, "Breaking a 5-Bit
   Elliptic Curve Key using a 133-Qubit Quantum Computer", arXiv:2507.10592,
   https://arxiv.org/abs/2507.10592. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 1: Elliptic Curve Cyclic-Subgroup Encoding into `ZMod N`

Formalizes Section 1 ("Group Encoding", `paper.md:34-46`) of Steve Tippeconnic,
*Breaking a 5-Bit Elliptic Curve Key using a 133-Qubit Quantum Computer* (`arXiv:2507.10592`).

## Main definitions

* `Papers.arxiv_2507_10592.cyclicSubgroupEncoding`: the additive group isomorphism
  `ZMod N ≃+ AddSubgroup.zmultiples P` induced by an element `P` of additive order `N` in an
  additive commutative group (in particular, a nonsingular point on an elliptic curve
  `W.toAffine.Point`).
* `Papers.arxiv_2507_10592.ellipticCurve31`: the concrete nonsingular elliptic curve
  `y² = x³ + x` over `ZMod 31` (`𝔽₃₁`), whose rational point group is cyclic of order `32`.
* `Papers.arxiv_2507_10592.generatorP31` and `Papers.arxiv_2507_10592.pointedCurve31`:
  the explicit point `P = (6, 6)` of exact order `32` in `ellipticCurve31.toAffine.Point`.

## Main results

* `Papers.arxiv_2507_10592.cyclicSubgroupEncoding_add`: elliptic-curve point addition on
  `⟨P⟩` corresponds to modular addition `(x • P) + (y • P) = ((x + y) % N) • P`.
* `Papers.arxiv_2507_10592.linearComb_eq_zmod_smul`: for `Q = k • P`,
  `a • P + b • Q = ((a + k * b : ZMod N).val) • P`.
* `Papers.arxiv_2507_10592.addOrderOf_generatorP31` and
  `Papers.arxiv_2507_10592.pointedCurve31_mem_exactOrder`: `ellipticCurve31` is elliptic and
  `generatorP31 = (6, 6)` has exact order `32`, with `7 • generatorP31 = (12, 29)`.
* `Papers.arxiv_2507_10592.paper_qIdx_23_ne_seven`: formal verification of the index
  discrepancy in `paper.md:46, 297` (`7 ≠ 23` in `ZMod 32`, whereas `7 * 23 = 1` in `ZMod 32`).
-/

public section

namespace Papers.arxiv_2507_10592

open WeierstrassCurve

section AbstractEncoding

variable {G : Type*} [AddCommGroup G] {N : ℕ} [NeZero N]

/-- The additive group homomorphism `ZMod N →+ G` mapping `x ↦ x.val • P` when `N • P = 0`
(`paper.md:38-44`). -/
def zmodToGroupHom (P : G) (hN : N • P = 0) : ZMod N →+ G :=
  ZMod.lift N ⟨(zmultiplesHom G P), by simp [hN]⟩

@[simp]
theorem zmodToGroupHom_apply (P : G) (hN : N • P = 0) (x : ZMod N) :
    zmodToGroupHom P hN x = x.val • P := by
  have hcast : ((x.val : ℤ) : ZMod N) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hcast]
  rw [zmodToGroupHom, ZMod.lift_coe]
  simp only [zmultiplesHom_apply, natCast_zsmul]

theorem zmodToGroupHom_natCast (P : G) (hN : N • P = 0) (n : ℕ) :
    zmodToGroupHom P hN (n : ZMod N) = n • P := by
  rw [zmodToGroupHom_apply, ZMod.val_natCast]
  have hdiv := Nat.div_add_mod n N
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hN, smul_zero, zero_add]

theorem zmodToGroupHom_injective (P : G) (hord : addOrderOf P = N) :
    Function.Injective (zmodToGroupHom P (hord ▸ addOrderOf_nsmul_eq_zero P)) := by
  intro x y hxy
  simp only [zmodToGroupHom_apply] at hxy
  have hsub : ((x - y).val : ℕ) • P = 0 := by
    have h1 := map_sub (zmodToGroupHom P (hord ▸ addOrderOf_nsmul_eq_zero P)) x y
    rw [zmodToGroupHom_apply, zmodToGroupHom_apply, zmodToGroupHom_apply, hxy, sub_self] at h1
    exact h1
  have hdvd : N ∣ (x - y).val := by
    have h := addOrderOf_dvd_of_nsmul_eq_zero hsub
    rwa [hord] at h
  have hzero : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (x - y))
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (x - y)).mp hzero)

/-- Section 1 ("Group Encoding", `paper.md:36-44`): the canonical additive group isomorphism
`ZMod N ≃+ AddSubgroup.zmultiples P` mapping `m ↦ m.val • P` for any element `P` of exact
additive order `N`. -/
noncomputable def cyclicSubgroupEncoding (P : G) (hord : addOrderOf P = N) :
    ZMod N ≃+ AddSubgroup.zmultiples P :=
  AddEquiv.ofBijective
    ((zmodToGroupHom P (hord ▸ addOrderOf_nsmul_eq_zero P)).codRestrict
      (AddSubgroup.zmultiples P) fun x ↦ by
        rw [zmodToGroupHom_apply]
        exact AddSubgroup.nsmul_mem (AddSubgroup.zmultiples P)
          (AddSubgroup.mem_zmultiples P) x.val)
    ⟨fun x y hxy ↦ zmodToGroupHom_injective P hord (congrArg Subtype.val hxy), fun ⟨g, hg⟩ ↦ by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
      refine ⟨(k : ZMod N), Subtype.ext ?_⟩
      change zmodToGroupHom P (hord ▸ addOrderOf_nsmul_eq_zero P) (k : ZMod N) = k • P
      rw [zmodToGroupHom, ZMod.lift_coe]
      rfl⟩

@[simp]
theorem coe_cyclicSubgroupEncoding (P : G) (hord : addOrderOf P = N) (x : ZMod N) :
    ((cyclicSubgroupEncoding P hord x : AddSubgroup.zmultiples P) : G) = x.val • P :=
  zmodToGroupHom_apply P (hord ▸ addOrderOf_nsmul_eq_zero P) x

/-- Group law becomes modular addition (`paper.md:41-44`):
`(x • P) + (y • P) = ((x + y) % N) • P` whenever `addOrderOf P = N`. -/
theorem cyclicSubgroupEncoding_add (P : G) (hord : addOrderOf P = N) (x y : ℕ) :
    x • P + y • P = ((x + y) % N) • P := by
  have hN : N • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  rw [← zmodToGroupHom_natCast P hN x, ← zmodToGroupHom_natCast P hN y, ← map_add,
    ← Nat.cast_add, zmodToGroupHom_apply, ZMod.val_natCast]

/-- Encoding of `a • P + b • Q` for a public key `Q = k • P` (`paper.md:66, 80`):
`(a.val • P) + (b.val • Q) = ((a + k * b).val) • P`. -/
theorem linearComb_eq_zmod_smul (P : G) (hord : addOrderOf P = N) (k a b : ZMod N) :
    a.val • P + b.val • (k.val • P) = (a + k * b).val • P := by
  have hN : N • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  calc
    a.val • P + b.val • (k.val • P)
        = (a.val + b.val * k.val) • P := by rw [← mul_nsmul', add_nsmul]
    _ = zmodToGroupHom P hN ((a.val + b.val * k.val : ℕ) : ZMod N) :=
        (zmodToGroupHom_natCast P hN _).symm
    _ = zmodToGroupHom P hN (a + k * b) := by
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
    _ = (a + k * b).val • P := zmodToGroupHom_apply P hN (a + k * b)

/-- General index encoding for arbitrary subgroup indices `(pIdx, qIdx)` (`paper.md:330-339`):
if `P' = pIdx.val • P` and `Q' = qIdx.val • P`, then
`a.val • P' + b.val • Q' = (a * pIdx + b * qIdx).val • P`. -/
theorem linearComb_indices_eq_zmod_smul (P : G) (hord : addOrderOf P = N)
    (pIdx qIdx a b : ZMod N) :
    a.val • (pIdx.val • P) + b.val • (qIdx.val • P) = (a * pIdx + b * qIdx).val • P := by
  have hN : N • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  calc
    a.val • (pIdx.val • P) + b.val • (qIdx.val • P)
        = (a.val * pIdx.val + b.val * qIdx.val) • P := by
          rw [← mul_nsmul', ← mul_nsmul', add_nsmul]
    _ = zmodToGroupHom P hN ((a.val * pIdx.val + b.val * qIdx.val : ℕ) : ZMod N) :=
        (zmodToGroupHom_natCast P hN _).symm
    _ = zmodToGroupHom P hN (a * pIdx + b * qIdx) := by
        congr 1
        push_cast
        simp only [ZMod.natCast_zmod_val]
    _ = (a * pIdx + b * qIdx).val • P := zmodToGroupHom_apply P hN (a * pIdx + b * qIdx)

private lemma sum_nsmul_right {ι : Type*} (s : Finset ι) (f : ι → ℕ) (P : G) :
    (∑ i ∈ s, f i) • P = ∑ i ∈ s, f i • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_nsmul, ih]

/-- Binary expansion of `a • P` matches the paper's bitwise controlled-addition decomposition
(`paper.md:69-70, 331-339`):
`a.val • P = ∑ i : Fin n, (if a.val.testBit i then (2 ^ i) • P else 0)`. -/
theorem nsmul_eq_sum_testBit {n : ℕ} (P : G) (a : ZMod (2 ^ n)) :
    a.val • P = ∑ i : Fin n, if a.val.testBit i.val then (2 ^ i.val) • P else 0 := by
  have hbits : a.val = ∑ i : Fin n, if a.val.testBit i.val then 2 ^ i.val else 0 := by
    have hlt : a.val < 2 ^ n := ZMod.val_lt a
    clear P
    induction n with
    | zero =>
      simp only [pow_zero, Nat.lt_one_iff] at hlt
      simp [hlt]
    | succ n ih =>
      have hdiv_lt : a.val / 2 < 2 ^ n := by
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
        omega
      let a' : ZMod (2 ^ n) := (a.val / 2 : ℕ)
      have ha'_val : a'.val = a.val / 2 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have hrec := ih a' (ha'_val ▸ hdiv_lt)
      rw [ha'_val] at hrec
      rw [Fin.sum_univ_succ]
      have h0 : (if a.val.testBit (0 : Fin (n + 1)).val then
          2 ^ (0 : Fin (n + 1)).val else 0) = a.val % 2 := by
        simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
        cases hmod : a.val % 2 with
        | zero => simp
        | succ m =>
          have hlt2 : a.val % 2 < 2 := Nat.mod_lt _ (by omega)
          have hm : m = 0 := by omega
          subst hm
          simp
      have htail :
          (∑ i : Fin n, if a.val.testBit (i.succ : ℕ) then 2 ^ (i.succ : ℕ) else 0) =
            2 * ∑ i : Fin n, if (a.val / 2).testBit i.val then 2 ^ i.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']
        split_ifs <;> ring
      rw [h0, htail, ← hrec]
      omega
  conv_lhs => rw [hbits]
  rw [sum_nsmul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

end AbstractEncoding

section EllipticCurveEncoding

variable {F : Type*} [Field F] [DecidableEq F]

/-- Specialization of `cyclicSubgroupEncoding` to a pointed elliptic curve
`X ∈ TauCeti.PointedWeierstrassCurve.exactOrder F N` (`paper.md:36-44`). -/
noncomputable def ellipticSubgroupEncoding {N : ℕ} [NeZero N]
    (X : TauCeti.PointedWeierstrassCurve F)
    (hX : X ∈ TauCeti.PointedWeierstrassCurve.exactOrder F N) :
    ZMod N ≃+ AddSubgroup.zmultiples X.point :=
  cyclicSubgroupEncoding X.point
    ((TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff (X := X)).mp hX).2

@[simp]
theorem coe_ellipticSubgroupEncoding {N : ℕ} [NeZero N]
    (X : TauCeti.PointedWeierstrassCurve F)
    (hX : X ∈ TauCeti.PointedWeierstrassCurve.exactOrder F N) (x : ZMod N) :
    ((ellipticSubgroupEncoding X hX x : AddSubgroup.zmultiples X.point) : X.curve.toAffine.Point) =
      x.val • X.point :=
  coe_cyclicSubgroupEncoding X.point _ x

end EllipticCurveEncoding

section ConcreteCurve31

/-- `31` is prime, giving the finite field `ZMod 31` (`𝔽₃₁`). -/
private lemma prime_31 : Nat.Prime 31 := by decide

local instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨prime_31⟩

/-- Concrete non-degenerate elliptic curve `E : y² = x³ + x` over `𝔽₃₁` (`ZMod 31`),
which has `E(𝔽₃₁) ≅ ZMod 32`, providing an intended-domain witness for Section 1
(`paper.md:36-46`). -/
def ellipticCurve31 : WeierstrassCurve (ZMod 31) :=
  ⟨0, 0, 0, 1, 0⟩

theorem ellipticCurve31_Δ : ellipticCurve31.Δ = 29 := by
  decide

/-- `ellipticCurve31` is a nonsingular elliptic curve over `𝔽₃₁` (`Δ = 29 ≠ 0`). -/
theorem ellipticCurve31_isElliptic : ellipticCurve31.IsElliptic := by
  refine ⟨?_⟩
  rw [ellipticCurve31_Δ]
  exact isUnit_iff_ne_zero.mpr (by decide : (29 : ZMod 31) ≠ 0)

private lemma ellipticCurve31_equation_iff (x y : ZMod 31) :
    ellipticCurve31.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 1 * x + 0 ↔ _
  simp only [zero_mul, add_zero, one_mul]

private lemma ellipticCurve31_nonsingular_of_eq {x y : ZMod 31} (h : y ^ 2 = x ^ 3 + x) :
    ellipticCurve31.toAffine.Nonsingular x y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    ellipticCurve31_isElliptic.isUnit.ne_zero).mp ((ellipticCurve31_equation_iff x y).mpr h)

/-- Helper constructor for an affine point `(x, y)` on `ellipticCurve31`. -/
def mkPt31 (x y : ZMod 31) (h : y ^ 2 = x ^ 3 + x) : ellipticCurve31.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some x y (ellipticCurve31_nonsingular_of_eq h)

/-- Explicit generator `P = (6, 6)` of the order-32 elliptic curve group `E(𝔽₃₁)`. -/
def generatorP31 : ellipticCurve31.toAffine.Point :=
  mkPt31 6 6 (by decide)

/-- Explicit public key point `Q = 7 • P = (12, 29)` on `E(𝔽₃₁)`. -/
def publicKeyQ31 : ellipticCurve31.toAffine.Point :=
  mkPt31 12 29 (by decide)

/-- The pointed elliptic curve `(E, P)` over `𝔽₃₁` as a `TauCeti.PointedWeierstrassCurve`. -/
@[expose] def pointedCurve31 : TauCeti.PointedWeierstrassCurve (ZMod 31) :=
  ⟨ellipticCurve31, generatorP31⟩

/-- The distinguished point of `pointedCurve31` is `generatorP31 = (6, 6)`. -/
theorem pointedCurve31_point : pointedCurve31.point = generatorP31 :=
  rfl

private lemma add_mkPt31_double {x₁ y₁ s x₃ y₃ : ZMod 31}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₃ : y₃ ^ 2 = x₃ ^ 3 + x₃)
    (hy0 : (2 * y₁ : ZMod 31) ≠ 0)
    (hs : s * (2 * y₁) = 3 * x₁ ^ 2 + 1)
    (hx : s ^ 2 - x₁ - x₁ = x₃)
    (hy : -(s * (x₃ - x₁) + y₁) = y₃) :
    mkPt31 x₁ y₁ h₁ + mkPt31 x₁ y₁ h₁ = mkPt31 x₃ y₃ h₃ := by
  have hne : y₁ ≠ ellipticCurve31.toAffine.negY x₁ y₁ := by
    intro h
    apply hy0
    change y₁ = -y₁ - 0 * x₁ - 0 at h
    simp only [zero_mul, sub_zero] at h
    calc
      (2 * y₁ : ZMod 31) = y₁ + y₁ := by ring
      _ = y₁ + (-y₁) := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel y₁
  have hslope : ellipticCurve31.toAffine.slope x₁ x₁ y₁ y₁ = s := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    change (3 * x₁ ^ 2 + 2 * 0 * x₁ + 1 - 0 * y₁) / (y₁ - (-y₁ - 0 * x₁ - 0)) = s
    have hnum : (3 * x₁ ^ 2 + 2 * 0 * x₁ + 1 - 0 * y₁ : ZMod 31) = 3 * x₁ ^ 2 + 1 := by ring
    have hden : (y₁ - (-y₁ - 0 * x₁ - 0) : ZMod 31) = 2 * y₁ := by ring
    rw [hnum, hden, div_eq_iff hy0, hs]
  unfold mkPt31
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · rw [hslope]
    change s ^ 2 + 0 * s - 0 - x₁ - x₁ = x₃
    simpa only [zero_mul, add_zero, sub_zero] using hx
  · rw [hslope]
    change -(s * (s ^ 2 + 0 * s - 0 - x₁ - x₁ - x₁) + y₁) - 0 * (s ^ 2 + 0 * s - 0 - x₁ - x₁) - 0
      = y₃
    have hx' : (s ^ 2 + 0 * s - 0 - x₁ - x₁ : ZMod 31) = x₃ := by
      simpa only [zero_mul, add_zero, sub_zero] using hx
    rw [hx']
    simpa only [zero_mul, sub_zero] using hy

private lemma add_mkPt31_ne {x₁ y₁ x₂ y₂ s x₃ y₃ : ZMod 31}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂) (h₃ : y₃ ^ 2 = x₃ ^ 3 + x₃)
    (hxne : x₁ ≠ x₂)
    (hs : s * (x₁ - x₂) = y₁ - y₂)
    (hx : s ^ 2 - x₁ - x₂ = x₃)
    (hy : -(s * (x₃ - x₁) + y₁) = y₃) :
    mkPt31 x₁ y₁ h₁ + mkPt31 x₂ y₂ h₂ = mkPt31 x₃ y₃ h₃ := by
  have hden : (x₁ - x₂ : ZMod 31) ≠ 0 := sub_ne_zero.mpr hxne
  have hslope : ellipticCurve31.toAffine.slope x₁ x₂ y₁ y₂ = s := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, div_eq_iff hden, hs]
  unfold mkPt31
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · rw [hslope]
    change s ^ 2 + 0 * s - 0 - x₁ - x₂ = x₃
    simpa only [zero_mul, add_zero, sub_zero] using hx
  · rw [hslope]
    change -(s * (s ^ 2 + 0 * s - 0 - x₁ - x₂ - x₁) + y₁) - 0 * (s ^ 2 + 0 * s - 0 - x₁ - x₂) - 0
      = y₃
    have hx' : (s ^ 2 + 0 * s - 0 - x₁ - x₂ : ZMod 31) = x₃ := by
      simpa only [zero_mul, add_zero, sub_zero] using hx
    rw [hx']
    simpa only [zero_mul, sub_zero] using hy

private lemma two_smul_generatorP31 :
    2 • generatorP31 = mkPt31 7 3 (by decide) := by
  rw [two_nsmul]
  exact add_mkPt31_double (s := 22) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma four_smul_generatorP31 :
    4 • generatorP31 = mkPt31 2 17 (by decide) := by
  rw [show (4 : ℕ) • generatorP31 = 2 • generatorP31 + 2 • generatorP31 by
      rw [← add_nsmul], two_smul_generatorP31]
  exact add_mkPt31_double (s := 4) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma eight_smul_generatorP31 :
    8 • generatorP31 = mkPt31 1 8 (by decide) := by
  rw [show (8 : ℕ) • generatorP31 = 4 • generatorP31 + 4 • generatorP31 by
      rw [← add_nsmul], four_smul_generatorP31]
  exact add_mkPt31_double (s := 25) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma sixteen_smul_generatorP31 :
    16 • generatorP31 = mkPt31 0 0 (by decide) := by
  rw [show (16 : ℕ) • generatorP31 = 8 • generatorP31 + 8 • generatorP31 by
      rw [← add_nsmul], eight_smul_generatorP31]
  exact add_mkPt31_double (s := 8) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma thirtytwo_smul_generatorP31 :
    32 • generatorP31 = 0 := by
  rw [show (32 : ℕ) • generatorP31 = 16 • generatorP31 + 16 • generatorP31 by
      rw [← add_nsmul], sixteen_smul_generatorP31]
  unfold mkPt31
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by decide)

/-- The point `P = (6, 6)` on `y² = x³ + x` over `𝔽₃₁` has exact additive order `32`. -/
theorem addOrderOf_generatorP31 : addOrderOf generatorP31 = 32 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : addOrderOf generatorP31 = 2 ^ (4 + 1) := by
    refine addOrderOf_eq_prime_pow (x := generatorP31) (p := 2) (n := 4) ?_ ?_
    · rw [show (2 ^ 4 : ℕ) = 16 by norm_num, sixteen_smul_generatorP31]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
    · simpa using thirtytwo_smul_generatorP31
  simpa using hpow

/-- `(ellipticCurve31, generatorP31)` belongs to `TauCeti.PointedWeierstrassCurve.exactOrder`. -/
theorem pointedCurve31_mem_exactOrder :
    pointedCurve31 ∈ TauCeti.PointedWeierstrassCurve.exactOrder (ZMod 31) 32 := by
  rw [TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff]
  exact ⟨ellipticCurve31_isElliptic, addOrderOf_generatorP31⟩

/-- On `E(𝔽₃₁)`, the public key for secret scalar `k = 7` is `7 • (6, 6) = (12, 29)`. -/
theorem seven_smul_generatorP31 : 7 • generatorP31 = publicKeyQ31 := by
  have h3 : 3 • generatorP31 = mkPt31 27 26 (by decide) := by
    rw [show (3 : ℕ) • generatorP31 = 2 • generatorP31 + generatorP31 by
        rw [succ_nsmul], two_smul_generatorP31]
    exact add_mkPt31_ne (s := 28) _ _ _ (by decide) (by decide) (by decide) (by decide)
  rw [show (7 : ℕ) • generatorP31 = 4 • generatorP31 + 3 • generatorP31 by
      rw [← add_nsmul], four_smul_generatorP31, h3]
  exact add_mkPt31_ne (s := 14) _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- Parameter discrepancy note (`paper.md:46, 297`): under `m • P ↦ (m : ZMod 32)` with
`P ↦ 1`, the scalar `k = 7` maps to `7 ≠ 23` in `ZMod 32`, whereas `23 = 7⁻¹` in `ZMod 32`. -/
theorem paper_qIdx_23_ne_seven :
    (7 : ZMod 32) ≠ 23 ∧ (7 : ZMod 32) * 23 = 1 ∧ (7 : ZMod 32)⁻¹ = 23 := by
  have hmul : (7 : ZMod 32) * 23 = 1 := by decide
  have hinv : (7 : ZMod 32)⁻¹ = 23 := by
    calc
      (7 : ZMod 32)⁻¹ = (23 : ZMod 32) * ((7 : ZMod 32) * (7 : ZMod 32)⁻¹) := by
        rw [← mul_assoc, mul_comm (23 : ZMod 32) 7, hmul, one_mul]
      _ = 23 := by
        rw [ZMod.mul_inv_eq_gcd]
        have hgcd : Nat.gcd (7 : ZMod 32).val 32 = 1 := by decide
        rw [hgcd, Nat.cast_one, mul_one]
  exact ⟨by decide, hmul, hinv⟩

end ConcreteCurve31

end Papers.arxiv_2507_10592

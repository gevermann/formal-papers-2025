module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "MST3
   Encryption improvement with three-parameter group of Hermitian function field",
   arXiv:2504.15391, https://arxiv.org/abs/2504.15391. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15391.HermitianFunctionField
public import Papers.arxiv_2504_15391.MST3Scheme
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.Hermitian.Existence

/-!
# Computational validation over `𝔽_{3^6} ≅ 𝔽_3[z] / (z^6 + 2z + 2)`

This module provides a complete kernel-verified formalization of the numerical example in
Gennady Khalimov and Yevgen Kotukh, *"MST3 Encryption improvement with three-parameter group
of Hermitian function field"* (`arXiv:2504.15391`, Section "COMPUTATIONAL VALIDATION OF THE
PROPOSED APPROACH", Steps 1–18, Tables 1–3, lines 156–373), together with non-vacuity witnesses
for the Hermitian function field theorems of `HermitianFunctionField.lean` and a concrete witness
on the authors' own test vector confirming the Steps 6/8/11 formalization note.

## Main definitions

* `Papers.arxiv_2504_15391.F729`: explicit `𝔽_3`-vector representation of
  `𝔽_{3^6} ≅ 𝔽_3[z] / (z^6 + 2z + 2)` equipped with its verified `Field` structure, `CharP 3`,
  `Fintype.card F729 = 729 = 27^2`, and primitive generator `F729.alpha` of order `728`.
* `Papers.arxiv_2504_15391.valV1LogSig`, `valV2LogSig`: the exact tame additive logarithmic
  signatures of Table 1 (`types (27, 9, 3)` and `(9, 3)`) with their triangular Step 13 and
  Step 17 decoders.
* `Papers.arxiv_2504_15391.valSetup`: the complete `MST3KeySetup F729 3 3 ![27, 9, 3] ![9, 3]`
  incorporating all 51 rows of Table 1, all 51 rows of Table 2, and all 6 chaining elements
  `τ_{i(l)}` of Steps 4–5.

## Main results

* `Papers.arxiv_2504_15391.irreducible_gPoly`: `z^6 + 2z + 2` is irreducible over `𝔽_3`.
* `Papers.arxiv_2504_15391.F729.orderOf_alpha`: `α` is a primitive element of `𝔽_{3^6}ˣ`
  (`orderOf α = 728`).
* `Papers.arxiv_2504_15391.valV1LogSig_bijective` and `valV2LogSig_not_subfield`: Table 1's
  `v₁` bijects onto all `729` elements of `𝔽_{3^6}`, while `v₂` bijects onto the `27`-element
  `𝔽_3`-subspace `span {1, α, α²}` (which is not the subfield `𝔽_{27}`).
* `Papers.arxiv_2504_15391.val_steps_4_5_inverses`: exact verification of all six `τ_{i(l)}⁻¹`.
* `Papers.arxiv_2504_15391.val_steps_8_to_18`: exact kernel verification of `Q₁ = 379`,
  `Q₂ = 17`, `g₁(379)`, `g₂(17)`, `y₁, y₂, y₃, y₄`, `D^(1)`, `y₃⁻¹`, `D*(Q)` (recording the
  `α^{23}` vs `α^{32}` transposition note at line 334), `y₂^(1)`, `D^(2)`, `D*(Q₂)`, `w₁(379)`,
  `w₂(17)`, and full decryption `mst3Decrypt = some x`.
* `Papers.arxiv_2504_15391.val_literal_encryption_fails`: concrete disproof showing literal
  `y₃ = f₁(w₁(379))` gives `α^{72} ≠ α^{32}` and literal `y₄ = f₂(w₂(17))` gives `α^4 ≠ α^2`.
* `Papers.arxiv_2504_15391.hermitian_nonvacuity_F729`: unconditional non-degenerate joint
  witness instantiating `IsHermitianCoordinates F729 27 x y` and the full automorphism group
  order formula `27^3 * (27^2 - 1) * (27^3 + 1)`.
-/

public section

open Polynomial

namespace Papers.arxiv_2504_15391

section FieldF729

/-- The defining primitive polynomial `g(z) = z^6 + 2z + 2 ∈ 𝔽_3[z]` of `arXiv:2504.15391`,
line 159. -/
noncomputable def gPoly : (ZMod 3)[X] :=
  X ^ 6 + C 2 * X + C 2

theorem gPoly_monic : gPoly.Monic := by
  unfold gPoly
  rw [add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  have h1 : (C (2 : ZMod 3) * X).degree ≤ 1 := by
    calc (C (2 : ZMod 3) * X).degree ≤ (C (2 : ZMod 3)).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ = 1 := by norm_num
  have h2 : (C (2 : ZMod 3)).degree ≤ 1 := degree_C_le.trans (by norm_num)
  exact (degree_add_le _ _).trans_lt ((max_le h1 h2).trans_lt (by norm_num))

theorem gPoly_natDegree : gPoly.natDegree = 6 := by
  unfold gPoly
  rw [add_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  have h1 : (C (2 : ZMod 3) * X).degree ≤ 1 := by
    calc (C (2 : ZMod 3) * X).degree ≤ (C (2 : ZMod 3)).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ = 1 := by norm_num
  have h2 : (C (2 : ZMod 3)).degree ≤ 1 := degree_C_le.trans (by norm_num)
  exact (degree_add_le _ _).trans_lt ((max_le h1 h2).trans_lt (by norm_num))

/-- `g(z) = z^6 + 2z + 2` is irreducible over `𝔽_3` (Rabin's test via explicit degree-≤ 5
Bézout identities against `X^9 - X` and `X^27 - X`). -/
theorem irreducible_gPoly : Irreducible gPoly := by
  by_contra hred
  have hne0 : gPoly ≠ 0 := gPoly_monic.ne_zero
  have hnotu : ¬ IsUnit gPoly := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [gPoly_natDegree] at h0
    omega
  -- If `gPoly` is reducible of degree 6, it has an irreducible factor `f` of degree `≤ 3`.
  obtain ⟨f, hfirr, hfdvd, hfdeg⟩ :
      ∃ f : (ZMod 3)[X], Irreducible f ∧ f ∣ gPoly ∧ f.natDegree ≤ 3 := by
    have hsplit : ∃ a b : (ZMod 3)[X], gPoly = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra hno
      push Not at hno
      apply hred
      exact ⟨hnotu, fun a b hab ↦ by
        by_contra hboth
        push Not at hboth
        exact hboth.2 (hno a b hab hboth.1)⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hsplit
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hne0 hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hne0 hab
    have hsum : a.natDegree + b.natDegree = 6 := by
      rw [← natDegree_mul ha0 hb0, ← hab, gPoly_natDegree]
    have ha_pos : 0 < a.natDegree := by
      by_contra h0
      have h0' : a.natDegree = 0 := by omega
      exact ha (isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq ha0 |>.mpr h0'))
    have hb_pos : 0 < b.natDegree := by
      by_contra h0
      have h0' : b.natDegree = 0 := by omega
      exact hb (isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq hb0 |>.mpr h0'))
    have hsmall : ∃ c : (ZMod 3)[X], c ∣ gPoly ∧ ¬ IsUnit c ∧ c.natDegree ≤ 3 := by
      by_cases hle : a.natDegree ≤ 3
      · exact ⟨a, hab ▸ dvd_mul_right a b, ha, hle⟩
      · exact ⟨b, hab ▸ dvd_mul_left b a, hb, by omega⟩
    obtain ⟨c, hcdvd, hcnu, hcdeg⟩ := hsmall
    have hc0 : c ≠ 0 := fun h0 ↦ hne0 (zero_dvd_iff.mp (h0 ▸ hcdvd))
    obtain ⟨f, hfirr, hfc⟩ := WfDvdMonoid.exists_irreducible_factor hcnu hc0
    exact ⟨f, hfirr, hfc.trans hcdvd, (natDegree_le_of_dvd hfc hc0).trans hcdeg⟩
  have : Fact (Irreducible f) := ⟨hfirr⟩
  let E := AdjoinRoot f
  let a : E := AdjoinRoot.root f
  have hcharE : CharP E 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) E).injective 3
  have ha_g : a ^ 6 + 2 * a + 2 = 0 := by
    have h0 : Polynomial.aeval a gPoly = 0 := by
      obtain ⟨k, hk⟩ := hfdvd
      rw [hk, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    have h2E : algebraMap (ZMod 3) E 2 = 2 := map_ofNat (algebraMap (ZMod 3) E) 2
    simpa [gPoly, h2E] using h0
  have ha6 : a ^ 6 = a + 1 := by
    have h3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
    linear_combination ha_g - (a + 1) * h3
  have h3E : (3 : E) = 0 := CharP.cast_eq_zero E 3
  have hf_pos : 0 < f.natDegree := by
    by_contra h0
    have h0' : f.natDegree = 0 := by omega
    exact hfirr.not_isUnit (isUnit_iff_degree_eq_zero.mpr
      (degree_eq_iff_natDegree_eq hfirr.ne_zero |>.mpr h0'))
  have hfin : Module.finrank (ZMod 3) E = f.natDegree := by
    let hpb := AdjoinRoot.powerBasis hfirr.ne_zero
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim]
  have : FiniteDimensional (ZMod 3) E := by
    have hpb := AdjoinRoot.powerBasis hfirr.ne_zero
    exact Module.Finite.of_basis hpb.basis
  have : Finite E := Module.finite_of_finite (ZMod 3)
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 3 ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := E), ZMod.card, hfin]
  have ha_pow : a ^ (3 ^ f.natDegree) = a := by
    rw [← hcardE]
    exact _root_.FiniteField.pow_card a
  -- Check the three possible degrees `1, 2, 3`.
  have h123 : f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 := by omega
  rcases h123 with hd1 | hd2 | hd3
  · -- `d = 1`: `a^3 = a`, so `a^9 = a` and `a^4 + a^3 + 2a = 0`.
    rw [hd1, pow_one] at ha_pow
    have ha9 : a ^ 9 = a := by
      calc a ^ 9 = (a ^ 3) ^ 3 := by ring
        _ = a ^ 3 := congrArg (· ^ 3) ha_pow
        _ = a := ha_pow
    have hr9 : a ^ 4 + a ^ 3 + 2 * a = 0 := by
      have ha9' : a ^ 9 = a ^ 4 + a ^ 3 := by
        calc a ^ 9 = a ^ 3 * a ^ 6 := by ring
          _ = a ^ 3 * (a + 1) := by rw [ha6]
          _ = a ^ 4 + a ^ 3 := by ring
      linear_combination ha9 - ha9' + a * h3E
    have h10 : (1 : E) = 0 := by
      linear_combination
        (2 * a ^ 5 + a ^ 4 + a ^ 3 + 2 * a ^ 2 + 2 * a) * hr9 +
        (a ^ 3 + a + 2) * ha_g -
        (a ^ 9 + a ^ 8 + a ^ 7 + 3 * a ^ 6 + 2 * a ^ 5 + 2 * a ^ 4 +
          2 * a ^ 3 + 2 * a ^ 2 + 2 * a + 1) * h3E
    exact one_ne_zero h10
  · -- `d = 2`: `a^9 = a`, so `a^4 + a^3 + 2a = 0`.
    rw [hd2] at ha_pow
    have hr9 : a ^ 4 + a ^ 3 + 2 * a = 0 := by
      have ha9' : a ^ 9 = a ^ 4 + a ^ 3 := by
        calc a ^ 9 = a ^ 3 * a ^ 6 := by ring
          _ = a ^ 3 * (a + 1) := by rw [ha6]
          _ = a ^ 4 + a ^ 3 := by ring
      linear_combination ha_pow - ha9' + a * h3E
    have h10 : (1 : E) = 0 := by
      linear_combination
        (2 * a ^ 5 + a ^ 4 + a ^ 3 + 2 * a ^ 2 + 2 * a) * hr9 +
        (a ^ 3 + a + 2) * ha_g -
        (a ^ 9 + a ^ 8 + a ^ 7 + 3 * a ^ 6 + 2 * a ^ 5 + 2 * a ^ 4 +
          2 * a ^ 3 + 2 * a ^ 2 + 2 * a + 1) * h3E
    exact one_ne_zero h10
  · -- `d = 3`: `a^27 = a`, so `a^4 + a^3 + a^2 + a + 1 = 0`.
    rw [hd3] at ha_pow
    have ha9' : a ^ 9 = a ^ 4 + a ^ 3 := by
      calc a ^ 9 = a ^ 3 * a ^ 6 := by ring
        _ = a ^ 3 * (a + 1) := by rw [ha6]
        _ = a ^ 4 + a ^ 3 := by ring
    have ha27' : a ^ 27 = a ^ 4 + a ^ 3 + a ^ 2 + 2 * a + 1 := by
      have hcube : (a ^ 4 + a ^ 3) ^ 3 = (a ^ 4) ^ 3 + (a ^ 3) ^ 3 := add_pow_char _ _ 3
      calc a ^ 27 = (a ^ 9) ^ 3 := by ring
        _ = (a ^ 4 + a ^ 3) ^ 3 := by rw [ha9']
        _ = (a ^ 4) ^ 3 + (a ^ 3) ^ 3 := hcube
        _ = (a ^ 6) ^ 2 + a ^ 9 := by ring
        _ = (a + 1) ^ 2 + (a ^ 4 + a ^ 3) := by rw [ha6, ha9']
        _ = a ^ 4 + a ^ 3 + a ^ 2 + 2 * a + 1 := by ring
    have hr27 : a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = 0 := by
      linear_combination ha_pow - ha27'
    have h10 : (1 : E) = 0 := by
      linear_combination
        (a ^ 2 + 2 * a) * hr27 - ha_g +
        (1 - a ^ 2 - a ^ 3 - a ^ 4 - a ^ 5) * h3E
    exact one_ne_zero h10

/-- Explicit `𝔽_3`-coordinate representation of `𝔽_{3^6} ≅ 𝔽_3[z] / (z^6 + 2z + 2)`
(`z^6 = z + 1` in `𝔽_3`). -/
@[ext]
structure F729 where
  /-- Constant coefficient `c₀`. -/
  c0 : ZMod 3
  /-- Coefficient `c₁` of `α`. -/
  c1 : ZMod 3
  /-- Coefficient `c₂` of `α²`. -/
  c2 : ZMod 3
  /-- Coefficient `c₃` of `α³`. -/
  c3 : ZMod 3
  /-- Coefficient `c₄` of `α⁴`. -/
  c4 : ZMod 3
  /-- Coefficient `c₅` of `α⁵`. -/
  c5 : ZMod 3
deriving DecidableEq

namespace F729

/-- Fast multiplication in `𝔽_3[z] / (z^6 + 2z + 2)` using `z^6 = z + 1`. -/
def mul (a b : F729) : F729 :=
  let d0 := a.c0 * b.c0
  let d1 := a.c0 * b.c1 + a.c1 * b.c0
  let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let d3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let d4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let d5 := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let d6 := a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1
  let d7 := a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2
  let d8 := a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3
  let d9 := a.c4 * b.c5 + a.c5 * b.c4
  let d10 := a.c5 * b.c5
  ⟨d0 + d6, d1 + d6 + d7, d2 + d7 + d8, d3 + d8 + d9, d4 + d9 + d10, d5 + d10⟩

/-- Componentwise addition in `F729`. -/
def add (a b : F729) : F729 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

/-- Zero element of `F729`. -/
def zero : F729 := ⟨0, 0, 0, 0, 0, 0⟩

/-- Additive inverse in `F729`. -/
def neg (a : F729) : F729 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5⟩

/-- Subtraction in `F729`. -/
def sub (a b : F729) : F729 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩

/-- Multiplicative identity of `F729`. -/
def one : F729 := ⟨1, 0, 0, 0, 0, 0⟩

/-- Natural-number cast into `F729`. -/
def ofNatCast (n : ℕ) : F729 := ⟨(n : ZMod 3), 0, 0, 0, 0, 0⟩

/-- Integer cast into `F729`. -/
def ofIntCast (z : ℤ) : F729 := ⟨(z : ZMod 3), 0, 0, 0, 0, 0⟩

private theorem add_assoc' (a b c : F729) : add (add a b) c = add a (add b c) := by
  apply F729.ext <;> dsimp [add] <;> ring

private theorem zero_add' (a : F729) : add zero a = a := by
  apply F729.ext <;> dsimp [add, zero] <;> ring

private theorem add_zero' (a : F729) : add a zero = a := by
  apply F729.ext <;> dsimp [add, zero] <;> ring

private theorem add_comm' (a b : F729) : add a b = add b a := by
  apply F729.ext <;> dsimp [add] <;> ring

private theorem neg_add_cancel' (a : F729) : add (neg a) a = zero := by
  apply F729.ext <;> dsimp [add, neg, zero] <;> ring

private theorem sub_eq_add_neg' (a b : F729) : sub a b = add a (neg b) := by
  apply F729.ext <;> dsimp [add, neg, sub] <;> ring

private theorem mul_assoc' (a b c : F729) : mul (mul a b) c = mul a (mul b c) := by
  apply F729.ext <;> dsimp [mul] <;> ring

private theorem one_mul' (a : F729) : mul one a = a := by
  apply F729.ext <;> dsimp [mul, one] <;> ring

private theorem mul_one' (a : F729) : mul a one = a := by
  apply F729.ext <;> dsimp [mul, one] <;> ring

private theorem zero_mul' (a : F729) : mul zero a = zero := by
  apply F729.ext <;> dsimp [mul, zero] <;> ring

private theorem mul_zero' (a : F729) : mul a zero = zero := by
  apply F729.ext <;> dsimp [mul, zero] <;> ring

private theorem left_distrib' (a b c : F729) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply F729.ext <;> dsimp [add, mul] <;> ring

private theorem right_distrib' (a b c : F729) : mul (add a b) c = add (mul a c) (mul b c) := by
  apply F729.ext <;> dsimp [add, mul] <;> ring

private theorem mul_comm' (a b : F729) : mul a b = mul b a := by
  apply F729.ext <;> dsimp [mul] <;> ring

private theorem natCast_zero' : ofNatCast 0 = zero := by
  apply F729.ext <;> simp [ofNatCast, zero]

private theorem natCast_succ' (n : ℕ) : ofNatCast (n + 1) = add (ofNatCast n) one := by
  apply F729.ext <;> simp [ofNatCast, add, one]

private theorem intCast_ofNat' (n : ℕ) : ofIntCast (n : ℤ) = ofNatCast n := by
  apply F729.ext <;> simp [ofIntCast, ofNatCast]

private theorem intCast_negSucc' (n : ℕ) :
    ofIntCast (Int.negSucc n) = neg (ofNatCast (n + 1)) := by
  apply F729.ext <;> simp [ofIntCast, ofNatCast, neg]

/-- Natural-number scalar multiplication on `F729`. -/
def nsmulF729 : ℕ → F729 → F729
  | 0, _ => zero
  | n + 1, a => add (nsmulF729 n a) a

/-- Integer scalar multiplication on `F729`. -/
def zsmulF729 : ℤ → F729 → F729
  | Int.ofNat n, a => nsmulF729 n a
  | Int.negSucc n, a => neg (nsmulF729 (n + 1) a)

/-- Internal `CommRing` structure on `F729` used to build the unique `Field F729` instance. -/
@[instance_reducible]
def commRingF729 : CommRing F729 where
  add := add
  zero := zero
  neg := neg
  sub := sub
  nsmul := nsmulF729
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  zsmul := zsmulF729
  zsmul_zero' _ := by rfl
  zsmul_succ' _ _ := by rfl
  zsmul_neg' _ _ := by rfl
  mul := mul
  one := one
  natCast := ofNatCast
  intCast := ofIntCast
  add_assoc a b c := by exact add_assoc' a b c
  zero_add a := by exact zero_add' a
  add_zero a := by exact add_zero' a
  add_comm a b := by exact add_comm' a b
  neg_add_cancel a := by exact neg_add_cancel' a
  sub_eq_add_neg a b := by exact sub_eq_add_neg' a b
  mul_assoc a b c := by exact mul_assoc' a b c
  one_mul a := by exact one_mul' a
  mul_one a := by exact mul_one' a
  zero_mul a := by exact zero_mul' a
  mul_zero a := by exact mul_zero' a
  left_distrib a b c := by exact left_distrib' a b c
  right_distrib a b c := by exact right_distrib' a b c
  mul_comm a b := by exact mul_comm' a b
  natCast_zero := by exact natCast_zero'
  natCast_succ n := by exact natCast_succ' n
  intCast_ofNat n := by exact intCast_ofNat' n
  intCast_negSucc n := by exact intCast_negSucc' n

/-- Equiv identifying `F729` with `Fin 6 → ZMod 3`. -/
def equivFun : F729 ≃ (Fin 6 → ZMod 3) where
  toFun a i := match i with
    | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3 | 4 => a.c4 | 5 => a.c5
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

instance instFintype : Fintype F729 :=
  Fintype.ofEquiv (Fin 6 → ZMod 3) equivFun.symm

theorem card_F729 : Fintype.card F729 = 729 := by
  rw [Fintype.card_congr equivFun, Fintype.card_pi]
  decide

theorem natCard_F729 : Nat.card F729 = (3 ^ 3) ^ 2 := by
  rw [Nat.card_eq_fintype_card, card_F729]
  rfl

/-- Primitive generator `α = (0, 1, 0, 0, 0, 0)` of `𝔽_{3^6}ˣ` (`g(α) = α^6 + 2α + 2 = 0`). -/
def alpha : F729 := ⟨0, 1, 0, 0, 0, 0⟩

/-- Baby-step table `α^i` for `0 ≤ i < 28`. -/
def alphaPowSmall (i : Fin 28) : F729 :=
  match i.1 with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | 6 => ⟨1, 1, 0, 0, 0, 0⟩  | 7 => ⟨0, 1, 1, 0, 0, 0⟩
  | 8 => ⟨0, 0, 1, 1, 0, 0⟩  | 9 => ⟨0, 0, 0, 1, 1, 0⟩
  | 10 => ⟨0, 0, 0, 0, 1, 1⟩ | 11 => ⟨1, 1, 0, 0, 0, 1⟩
  | 12 => ⟨1, 2, 1, 0, 0, 0⟩ | 13 => ⟨0, 1, 2, 1, 0, 0⟩
  | 14 => ⟨0, 0, 1, 2, 1, 0⟩ | 15 => ⟨0, 0, 0, 1, 2, 1⟩
  | 16 => ⟨1, 1, 0, 0, 1, 2⟩ | 17 => ⟨2, 0, 1, 0, 0, 1⟩
  | 18 => ⟨1, 0, 0, 1, 0, 0⟩ | 19 => ⟨0, 1, 0, 0, 1, 0⟩
  | 20 => ⟨0, 0, 1, 0, 0, 1⟩ | 21 => ⟨1, 1, 0, 1, 0, 0⟩
  | 22 => ⟨0, 1, 1, 0, 1, 0⟩ | 23 => ⟨0, 0, 1, 1, 0, 1⟩
  | 24 => ⟨1, 1, 0, 1, 1, 0⟩ | 25 => ⟨0, 1, 1, 0, 1, 1⟩
  | 26 => ⟨1, 1, 1, 1, 0, 1⟩ | 27 => ⟨1, 2, 1, 1, 1, 0⟩
  | _ => zero

/-- Giant-step table `α^(28 * j)` for `0 ≤ j < 26` (`28 * 26 = 728`). -/
def alphaPowStep (j : Fin 26) : F729 :=
  match j.1 with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩  | 1 => ⟨0, 1, 2, 1, 1, 1⟩
  | 2 => ⟨1, 1, 1, 0, 0, 1⟩  | 3 => ⟨0, 1, 1, 0, 0, 1⟩
  | 4 => ⟨0, 0, 2, 2, 2, 0⟩  | 5 => ⟨2, 2, 1, 2, 2, 2⟩
  | 6 => ⟨2, 1, 0, 2, 2, 1⟩  | 7 => ⟨2, 1, 1, 0, 0, 1⟩
  | 8 => ⟨0, 2, 0, 1, 1, 2⟩  | 9 => ⟨1, 1, 0, 2, 2, 1⟩
  | 10 => ⟨2, 0, 2, 2, 2, 0⟩ | 11 => ⟨2, 1, 2, 1, 1, 1⟩
  | 12 => ⟨1, 0, 2, 2, 2, 0⟩ | 13 => ⟨2, 0, 0, 0, 0, 0⟩
  | 14 => ⟨0, 2, 1, 2, 2, 2⟩ | 15 => ⟨2, 2, 2, 0, 0, 2⟩
  | 16 => ⟨0, 2, 2, 0, 0, 2⟩ | 17 => ⟨0, 0, 1, 1, 1, 0⟩
  | 18 => ⟨1, 1, 2, 1, 1, 1⟩ | 19 => ⟨1, 2, 0, 1, 1, 2⟩
  | 20 => ⟨1, 2, 2, 0, 0, 2⟩ | 21 => ⟨0, 1, 0, 2, 2, 1⟩
  | 22 => ⟨2, 2, 0, 1, 1, 2⟩ | 23 => ⟨1, 0, 1, 1, 1, 0⟩
  | 24 => ⟨1, 2, 1, 2, 2, 2⟩ | 25 => ⟨2, 0, 1, 1, 1, 0⟩
  | _ => zero

/-- Constant-depth lookup for `α^k` in `F729` (single depth-1 multiplication of table literals). -/
def alphaPow (k : ℕ) : F729 :=
  mul (alphaPowStep ⟨(k % 728) / 28, by omega⟩) (alphaPowSmall ⟨(k % 728) % 28, by omega⟩)

/-- Internal ring equivalence `AdjoinRoot gPoly ≃+* F729` under `commRingF729`. -/
noncomputable def adjoinRootEquivAux :
    let _ : CommRing F729 := commRingF729
    AdjoinRoot gPoly ≃+* F729 := by
  let _ : CommRing F729 := commRingF729
  have : Fact (Irreducible gPoly) := ⟨irreducible_gPoly⟩
  have hchar3 : CharP F729 3 := by
    refine ⟨fun n ↦ ?_⟩
    constructor
    · intro h
      have h0 : (n : ZMod 3) = 0 := congrArg F729.c0 h
      exact (ZMod.natCast_eq_zero_iff n 3).mp h0
    · intro hdvd
      change ofNatCast n = zero
      apply F729.ext <;> simp [ofNatCast, zero, (ZMod.natCast_eq_zero_iff n 3).mpr hdvd]
  have ha2 : alpha ^ 2 = ⟨0, 0, 1, 0, 0, 0⟩ := by
    rw [sq]; change mul alpha alpha = _; decide
  have ha3 : alpha ^ 3 = ⟨0, 0, 0, 1, 0, 0⟩ := by
    rw [pow_succ, ha2]; change mul ⟨0, 0, 1, 0, 0, 0⟩ alpha = _; decide
  have ha4 : alpha ^ 4 = ⟨0, 0, 0, 0, 1, 0⟩ := by
    rw [pow_succ, ha3]; change mul ⟨0, 0, 0, 1, 0, 0⟩ alpha = _; decide
  have ha5 : alpha ^ 5 = ⟨0, 0, 0, 0, 0, 1⟩ := by
    rw [pow_succ, ha4]; change mul ⟨0, 0, 0, 0, 1, 0⟩ alpha = _; decide
  have ha6 : alpha ^ 6 = ⟨1, 1, 0, 0, 0, 0⟩ := by
    rw [pow_succ, ha5]; change mul ⟨0, 0, 0, 0, 0, 1⟩ alpha = _; decide
  have hroot : alpha ^ 6 + 2 * alpha + 2 = 0 := by
    rw [ha6]
    change add (add ⟨1, 1, 0, 0, 0, 0⟩ (mul (ofNatCast 2) alpha)) (ofNatCast 2) = zero
    decide
  let castZ3 : ZMod 3 →+* F729 := ZMod.castHom (dvd_refl 3) F729
  let toF : AdjoinRoot gPoly →+* F729 :=
    AdjoinRoot.lift castZ3 alpha <| by
      change Polynomial.eval₂ castZ3 alpha gPoly = 0
      have h2 : castZ3 2 = 2 := map_ofNat castZ3 2
      have h : Polynomial.eval₂ castZ3 alpha gPoly = alpha ^ 6 + 2 * alpha + 2 := by
        simp [gPoly, h2]
      rw [h]
      exact hroot
  have hsurj : Function.Surjective toF := by
    intro x
    let p : (ZMod 3)[X] := C x.c0 + C x.c1 * X + C x.c2 * X ^ 2 +
      C x.c3 * X ^ 3 + C x.c4 * X ^ 4 + C x.c5 * X ^ 5
    refine ⟨AdjoinRoot.mk gPoly p, ?_⟩
    have hval : toF (AdjoinRoot.mk gPoly p) =
        castZ3 x.c0 + castZ3 x.c1 * alpha + castZ3 x.c2 * alpha ^ 2 +
        castZ3 x.c3 * alpha ^ 3 + castZ3 x.c4 * alpha ^ 4 +
        castZ3 x.c5 * alpha ^ 5 := by
      simp [toF, p]
    rw [hval]
    have hcast : ∀ c : ZMod 3, castZ3 c = ⟨c, 0, 0, 0, 0, 0⟩ := by
      intro c
      fin_cases c
      · exact map_zero castZ3
      · exact map_one castZ3
      · change castZ3 2 = ⟨2, 0, 0, 0, 0, 0⟩
        rw [map_ofNat]
        rfl
    rw [hcast x.c0, hcast x.c1, hcast x.c2, hcast x.c3, hcast x.c4, hcast x.c5,
      ha2, ha3, ha4, ha5]
    change add (add (add (add (add ⟨x.c0, 0, 0, 0, 0, 0⟩
      (mul ⟨x.c1, 0, 0, 0, 0, 0⟩ alpha))
      (mul ⟨x.c2, 0, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, 0⟩))
      (mul ⟨x.c3, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0⟩))
      (mul ⟨x.c4, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 1, 0⟩))
      (mul ⟨x.c5, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1⟩) = x
    apply F729.ext <;> dsimp [add, mul, alpha] <;> ring
  have : Nontrivial F729 := ⟨⟨0, 1, by change zero ≠ one; decide⟩⟩
  have hinj : Function.Injective toF := toF.injective
  exact RingEquiv.ofBijective toF ⟨hinj, hsurj⟩

/-- `F729` is a field extending `commRingF729` (the unique ring/field instance on `F729`). -/
noncomputable instance instField : Field F729 where
  __ := commRingF729
  exists_pair_ne := ⟨zero, one, by decide⟩
  inv a :=
    have : Fact (Irreducible gPoly) := ⟨irreducible_gPoly⟩
    adjoinRootEquivAux (adjoinRootEquivAux.symm a)⁻¹
  inv_zero := by
    have : Fact (Irreducible gPoly) := ⟨irreducible_gPoly⟩
    change adjoinRootEquivAux (adjoinRootEquivAux.symm zero)⁻¹ = zero
    let _ : CommRing F729 := commRingF729
    change adjoinRootEquivAux (adjoinRootEquivAux.symm 0)⁻¹ = 0
    simp
  mul_inv_cancel a ha := by
    have : Fact (Irreducible gPoly) := ⟨irreducible_gPoly⟩
    let _ : CommRing F729 := commRingF729
    have ha' : adjoinRootEquivAux.symm a ≠ 0 := fun h0 ↦
      ha (adjoinRootEquivAux.symm.injective (h0.trans (map_zero _).symm))
    change mul a (adjoinRootEquivAux (adjoinRootEquivAux.symm a)⁻¹) = one
    change a * adjoinRootEquivAux (adjoinRootEquivAux.symm a)⁻¹ = 1
    calc a * adjoinRootEquivAux (adjoinRootEquivAux.symm a)⁻¹
        = adjoinRootEquivAux (adjoinRootEquivAux.symm a) *
            adjoinRootEquivAux (adjoinRootEquivAux.symm a)⁻¹ := by
          rw [adjoinRootEquivAux.apply_symm_apply]
      _ = adjoinRootEquivAux
            (adjoinRootEquivAux.symm a * (adjoinRootEquivAux.symm a)⁻¹) :=
          (map_mul _ _ _).symm
      _ = 1 := by rw [mul_inv_cancel₀ ha', map_one]
  nnqsmul := _
  qsmul := _

/-- Ring isomorphism `AdjoinRoot gPoly ≃+* F729` sending `AdjoinRoot.root gPoly ↦ alpha`. -/
noncomputable def adjoinRootEquiv : AdjoinRoot gPoly ≃+* F729 where
  toFun := adjoinRootEquivAux
  invFun := adjoinRootEquivAux.symm
  left_inv := adjoinRootEquivAux.left_inv
  right_inv := adjoinRootEquivAux.right_inv
  map_mul' a b := by exact adjoinRootEquivAux.map_mul' a b
  map_add' a b := by exact adjoinRootEquivAux.map_add' a b

instance instCharP : CharP F729 3 := by
  refine ⟨fun n ↦ ?_⟩
  constructor
  · intro h
    have h0 : (n : ZMod 3) = 0 := congrArg F729.c0 h
    exact (ZMod.natCast_eq_zero_iff n 3).mp h0
  · intro hdvd
    change ofNatCast n = zero
    apply F729.ext <;> simp [ofNatCast, zero, (ZMod.natCast_eq_zero_iff n 3).mpr hdvd]

theorem add_eq (a b : F729) : a + b = add a b := by rfl

theorem sub_eq (a b : F729) : a - b = sub a b := by rfl

theorem neg_eq (a : F729) : -a = neg a := by rfl

theorem mul_eq (a b : F729) : a * b = mul a b := by rfl

theorem zero_eq : (0 : F729) = zero := by rfl

theorem one_eq : (1 : F729) = one := by rfl

private theorem alphaPowSmall_eq (i : Fin 28) : alphaPowSmall i = alpha ^ i.1 := by
  have hstep : ∀ j : Fin 27, alphaPowSmall j.succ = mul alpha (alphaPowSmall j.castSucc) := by
    decide
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [pow_zero, one_eq]
    rfl
  | succ m ih =>
    have h1 := hstep ⟨m, by omega⟩
    change alphaPowSmall ⟨m + 1, hn⟩ = mul alpha (alphaPowSmall ⟨m, by omega⟩) at h1
    rw [h1, ← mul_eq, ih (by omega), pow_succ']

private theorem alphaPowStep_eq (j : Fin 26) : alphaPowStep j = alpha ^ (28 * j.1) := by
  have h1 : alphaPowStep 1 = mul alpha (alphaPowSmall ⟨27, by decide⟩) := by decide
  have hbase : alphaPowStep 1 = alpha ^ 28 := by
    rw [h1, ← mul_eq, alphaPowSmall_eq ⟨27, by decide⟩, ← pow_succ']
  have hstep : ∀ i : Fin 25,
      alphaPowStep i.succ = mul (alphaPowStep 1) (alphaPowStep i.castSucc) := by
    decide
  rcases j with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [mul_zero, pow_zero, one_eq]
    rfl
  | succ m ih =>
    have hs := hstep ⟨m, by omega⟩
    change alphaPowStep ⟨m + 1, hn⟩ = mul (alphaPowStep 1) (alphaPowStep ⟨m, by omega⟩) at hs
    rw [hs, ← mul_eq, hbase, ih (by omega), ← pow_add]
    congr 1
    dsimp only
    omega

/-- `α ^ 728 = 1` in `F729`. -/
theorem alpha_pow_728 : alpha ^ 728 = 1 := by
  have h : mul (alphaPowStep ⟨25, by decide⟩) (alphaPowStep 1) = one := by decide
  rw [← mul_eq, ← one_eq, alphaPowStep_eq ⟨25, by decide⟩, alphaPowStep_eq 1, ← pow_add] at h
  exact h

/-- `alphaPow k = alpha ^ k` for every `k : ℕ`. -/
theorem alphaPow_eq (k : ℕ) : alphaPow k = alpha ^ k := by
  have hmod : alpha ^ k = alpha ^ (k % 728) := by
    conv_lhs => rw [← Nat.div_add_mod k 728]
    rw [pow_add, pow_mul, alpha_pow_728, one_pow, one_mul]
  rw [hmod]
  change mul (alphaPowStep ⟨(k % 728) / 28, _⟩) (alphaPowSmall ⟨(k % 728) % 28, _⟩) = _
  rw [← mul_eq, alphaPowStep_eq, alphaPowSmall_eq, ← pow_add]
  congr 1
  exact Nat.div_add_mod (k % 728) 28

theorem alphaPow_mod (k : ℕ) : alphaPow (k % 728) = alphaPow k := by
  rw [alphaPow_eq, alphaPow_eq]
  conv_rhs => rw [← Nat.div_add_mod k 728]
  rw [pow_add, pow_mul, alpha_pow_728, one_pow, one_mul]

theorem alphaPow_mul (a b : ℕ) : alphaPow a * alphaPow b = alphaPow ((a + b) % 728) := by
  rw [alphaPow_mod, alphaPow_eq, alphaPow_eq, alphaPow_eq, pow_add]

theorem alphaPow_pow (a m : ℕ) : alphaPow a ^ m = alphaPow ((a * m) % 728) := by
  rw [alphaPow_mod, alphaPow_eq, alphaPow_eq, pow_mul]

theorem neg_alphaPow (a : ℕ) : -alphaPow a = alphaPow ((a + 364) % 728) := by
  have h364 : alphaPow 364 = -1 := by rw [neg_eq, one_eq]; decide
  rw [← alphaPow_mul, h364, mul_neg, mul_one]

/-- `α` satisfies `α^6 + 2α + 2 = 0`. -/
theorem alpha_root : alpha ^ 6 + 2 * alpha + 2 = 0 := by
  have h2 : (2 : F729) = ofNatCast 2 := by rfl
  rw [← alphaPow_eq 6, h2, mul_eq, add_eq, add_eq, zero_eq]
  decide

theorem alphaPow_div_two (a : ℕ) : alphaPow a / 2 = alphaPow ((a + 364) % 728) := by
  have h2neg : (2 : F729) = -1 := by
    have h2 : (2 : F729) = ofNatCast 2 := by rfl
    rw [h2, neg_eq, one_eq]
    decide
  rw [h2neg, div_neg, div_one, neg_alphaPow]

/-- `α` as a unit of `F729ˣ`, together with `α ^ 728 = 1` and `orderOf α = 728`. -/
def alphaUnit : F729ˣ where
  val := alpha
  inv := alphaPow 727
  val_inv := by
    have h1 : alpha = alphaPow 1 := by decide
    rw [h1, alphaPow_mul, one_eq]; decide
  inv_val := by
    have h1 : alpha = alphaPow 1 := by decide
    rw [h1, alphaPow_mul, one_eq]; decide

/-- Power `α^k` as a unit in `F729ˣ`. -/
def alphaPowUnit (k : ℕ) : F729ˣ where
  val := alphaPow (k % 728)
  inv := alphaPow ((728 - k % 728) % 728)
  val_inv := by
    rw [alphaPow_mul, one_eq]
    have hlt : k % 728 < 728 := Nat.mod_lt k (by decide)
    by_cases h0 : k % 728 = 0
    · rw [h0]
      decide
    · have hmod : (728 - k % 728) % 728 = 728 - k % 728 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, Nat.add_sub_of_le hlt.le]
      decide
  inv_val := by
    rw [mul_comm, alphaPow_mul, one_eq]
    have hlt : k % 728 < 728 := Nat.mod_lt k (by decide)
    by_cases h0 : k % 728 = 0
    · rw [h0]
      decide
    · have hmod : (728 - k % 728) % 728 = 728 - k % 728 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, Nat.add_sub_of_le hlt.le]
      decide

/-- `α` is a primitive element of `𝔽_{3^6}ˣ`: `orderOf alphaUnit = 728`. -/
theorem orderOf_alphaUnit : orderOf alphaUnit = 728 := by
  have h728 : alphaUnit ^ 728 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact alpha_pow_728
  have hdvd : orderOf alphaUnit ∣ 728 := orderOf_dvd_of_pow_eq_one h728
  have hne364 : alphaUnit ^ 364 ≠ 1 := by
    intro h
    have h' : alphaPow 364 = one := by
      rw [alphaPow_eq, ← one_eq]; simpa [alphaUnit] using congrArg Units.val h
    exact absurd h' (by decide)
  have hne104 : alphaUnit ^ 104 ≠ 1 := by
    intro h
    have h' : alphaPow 104 = one := by
      rw [alphaPow_eq, ← one_eq]; simpa [alphaUnit] using congrArg Units.val h
    exact absurd h' (by decide)
  have hne56 : alphaUnit ^ 56 ≠ 1 := by
    intro h
    have h' : alphaPow 56 = one := by
      rw [alphaPow_eq, ← one_eq]; simpa [alphaUnit] using congrArg Units.val h
    exact absurd h' (by decide)
  have hpos : 0 < orderOf alphaUnit := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf alphaUnit ≤ 728 := Nat.le_of_dvd (by decide) hdvd
  by_contra hne
  have hlt : orderOf alphaUnit < 728 := Nat.lt_of_le_of_ne hle hne
  obtain ⟨q, hq⟩ := hdvd
  have hq_gt1 : 1 < q := by nlinarith
  have hq_dvd : q ∣ 728 := ⟨orderOf alphaUnit, by linarith⟩
  have hq_fac : 2 ∣ q ∨ 7 ∣ q ∨ 13 ∣ q := by
    have hq_le : q ≤ 728 := Nat.le_of_dvd (by decide) hq_dvd
    have : ∀ m : ℕ, m ≤ 728 → 1 < m → m ∣ 728 → 2 ∣ m ∨ 7 ∣ m ∨ 13 ∣ m := by
      intro m hm1 hm2 hmd
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hp728 : p ∣ 728 := hpm.trans hmd
      have hp_fac : p = 2 ∨ p = 7 ∨ p = 13 := by
        have h728eq : (728 : ℕ) = 2 ^ 3 * 7 * 13 := by norm_num
        rw [h728eq] at hp728
        rcases hp.dvd_mul.mp hp728 with h27 | h13
        · rcases hp.dvd_mul.mp h27 with h2 | h7
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13))
      rcases hp_fac with rfl | rfl | rfl
      · exact Or.inl hpm
      · exact Or.inr (Or.inl hpm)
      · exact Or.inr (Or.inr hpm)
    exact this q hq_le hq_gt1 hq_dvd
  rcases hq_fac with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · apply hne364
    have : 364 = orderOf alphaUnit * k := by linarith
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  · apply hne104
    have : 104 = orderOf alphaUnit * k := by linarith
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  · apply hne56
    have : 56 = orderOf alphaUnit * k := by linarith
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]

/-- Convenience constructor `S(α^a, β, γ)` in `HermitianExtGroup F729 3 3` using `alphaPow`. -/
def mkS (ea : ℕ) (b c : F729) : HermitianExtGroup F729 3 3 :=
  ⟨alphaPowUnit ea, b, c⟩

/-- Convenience constructor `S(α^a, α^b, α^c)` in `HermitianExtGroup F729 3 3`. -/
def mkS3 (ea eb ec : ℕ) : HermitianExtGroup F729 3 3 :=
  ⟨alphaPowUnit ea, alphaPow eb, alphaPow ec⟩

end F729

end FieldF729

section ValidationTables

open F729

/-- Helper encoding a 6-digit ternary string as `F729`. -/
private def mkV (a b c d e f : ZMod 3) : F729 := ⟨a, b, c, d, e, f⟩

/-- Table 1 block `V_{1(1)}` (27 rows, `c₃ = c₄ = c₅ = 0`). -/
def valV1_1 (j : Fin 27) : F729 :=
  ⟨(j.1 % 3 : ℕ), ((j.1 / 3) % 3 : ℕ), (j.1 / 9 : ℕ), 0, 0, 0⟩

/-- Table 1 block `V_{2(1)}` (9 rows, `c₅ = 0`, `(c₃, c₄) = (j % 3, j / 3)`). -/
def valV2_1 : Fin 9 → F729
  | ⟨0, _⟩ => mkV 2 1 1 0 0 0
  | ⟨1, _⟩ => mkV 2 0 2 1 0 0
  | ⟨2, _⟩ => mkV 1 2 0 2 0 0
  | ⟨3, _⟩ => mkV 1 2 0 0 1 0
  | ⟨4, _⟩ => mkV 2 0 1 1 1 0
  | ⟨5, _⟩ => mkV 1 1 1 2 1 0
  | ⟨6, _⟩ => mkV 0 1 1 0 2 0
  | ⟨7, _⟩ => mkV 2 0 2 1 2 0
  | ⟨8, _⟩ => mkV 2 0 2 2 2 0

/-- Table 1 block `V_{3(1)}` (3 rows, `c₅ = j`). -/
def valV3_1 : Fin 3 → F729
  | ⟨0, _⟩ => mkV 2 2 0 2 1 0
  | ⟨1, _⟩ => mkV 0 2 1 0 0 1
  | ⟨2, _⟩ => mkV 0 1 1 0 2 2

/-- Table 1 block `V_{1(2)}` (9 rows, `c₂ = c₃ = c₄ = c₅ = 0`). -/
def valV1_2 (j : Fin 9) : F729 :=
  ⟨(j.1 % 3 : ℕ), (j.1 / 3 : ℕ), 0, 0, 0, 0⟩

/-- Table 1 block `V_{2(2)}` (3 rows, `c₃ = c₄ = c₅ = 0`, `c₂ = j`). -/
def valV2_2 : Fin 3 → F729
  | ⟨0, _⟩ => mkV 1 2 0 0 0 0
  | ⟨1, _⟩ => mkV 1 1 1 0 0 0
  | ⟨2, _⟩ => mkV 0 2 2 0 0 0

/-- Type `(27, 9, 3)` of `v_(1)` in Table 1. -/
abbrev valR1 : Fin 3 → ℕ := ![27, 9, 3]

/-- Type `(9, 3)` of `v_(2)` in Table 1. -/
abbrev valR2 : Fin 2 → ℕ := ![9, 3]

/-- Exact Step 13 triangular factorization algorithm for `v_(1)` (`arXiv:2504.15391`,
lines 340–346). -/
def valFactorV1 (y : F729) : Option (CoverIndex valR1) :=
  let q2 : Fin 3 := ⟨y.c5.val, y.c5.val_lt⟩
  let r2 := sub y (valV3_1 q2)
  let q1 : Fin 9 := ⟨r2.c3.val + 3 * r2.c4.val, by
    have h3 := r2.c3.val_lt; have h4 := r2.c4.val_lt; omega⟩
  let r1 := sub r2 (valV2_1 q1)
  let q0 : Fin 27 := ⟨r1.c0.val + 3 * r1.c1.val + 9 * r1.c2.val, by
    have h0 := r1.c0.val_lt; have h1 := r1.c1.val_lt; have h2 := r1.c2.val_lt; omega⟩
  some (Fin.cases q0 (Fin.cases q1 (Fin.cases q2 (fun i ↦ i.elim0))))

/-- Table 1's first tame additive logarithmic signature `v_(1)` of type `(27, 9, 3)`. -/
def valV1LogSig : TameAddLogSig F729 valR1 where
  entry := Fin.cases valV1_1 (Fin.cases valV2_1 (Fin.cases valV3_1 (fun i ↦ i.elim0)))
  factor := valFactorV1
  factor_eval q := by
    have hsum : (∑ k : Fin 3,
        Fin.cases (motive := fun k : Fin 3 ↦ Fin (valR1 k) → F729) valV1_1
          (Fin.cases valV2_1 (Fin.cases valV3_1 (fun i ↦ i.elim0))) k (q k)) =
        valV1_1 (q 0) + valV2_1 (q 1) + valV3_1 (q 2) := by
      rw [Fin.sum_univ_three]
      rfl
    rw [hsum]
    have hc5_1 : ∀ j : Fin 27, (valV1_1 j).c5 = 0 := fun _ ↦ rfl
    have hc5_2 : ∀ j : Fin 9, (valV2_1 j).c5 = 0 := by decide
    have hc5_3 : ∀ j : Fin 3, (valV3_1 j).c5.val = j.1 := by decide
    have hq2 : ((valV1_1 (q 0) + valV2_1 (q 1) + valV3_1 (q 2)).c5).val = (q 2).1 := by
      change ((valV1_1 (q 0)).c5 + (valV2_1 (q 1)).c5 + (valV3_1 (q 2)).c5).val = (q 2).1
      rw [hc5_1 (q 0), hc5_2 (q 1), zero_add, zero_add, hc5_3 (q 2)]
    have hc3_1 : ∀ j : Fin 27, (valV1_1 j).c3 = 0 := fun _ ↦ rfl
    have hc4_1 : ∀ j : Fin 27, (valV1_1 j).c4 = 0 := fun _ ↦ rfl
    have hc34_2 : ∀ j : Fin 9, (valV2_1 j).c3.val + 3 * (valV2_1 j).c4.val = j.1 := by decide
    have hc012_1 : ∀ j : Fin 27,
        (valV1_1 j).c0.val + 3 * (valV1_1 j).c1.val + 9 * (valV1_1 j).c2.val = j.1 := by decide
    dsimp only [valFactorV1]
    have hq2_fin : (⟨(valV1_1 (q 0) + valV2_1 (q 1) + valV3_1 (q 2)).c5.val, _⟩ : Fin 3) = q 2 :=
      Fin.ext hq2
    have hr2 : sub (valV1_1 (q 0) + valV2_1 (q 1) + valV3_1 (q 2)) (valV3_1 (q 2)) =
        valV1_1 (q 0) + valV2_1 (q 1) := by
      rw [← sub_eq, add_sub_cancel_right]
    have hq1_fin : (⟨(valV1_1 (q 0) + valV2_1 (q 1)).c3.val +
        3 * (valV1_1 (q 0) + valV2_1 (q 1)).c4.val, by
          have := (valV1_1 (q 0) + valV2_1 (q 1)).c3.val_lt
          have := (valV1_1 (q 0) + valV2_1 (q 1)).c4.val_lt; omega⟩ : Fin 9) = q 1 := by
      apply Fin.ext
      change ((valV1_1 (q 0)).c3 + (valV2_1 (q 1)).c3).val +
        3 * ((valV1_1 (q 0)).c4 + (valV2_1 (q 1)).c4).val = (q 1).1
      rw [hc3_1 (q 0), hc4_1 (q 0), zero_add, zero_add, hc34_2 (q 1)]
    have hr1 : sub (valV1_1 (q 0) + valV2_1 (q 1)) (valV2_1 (q 1)) = valV1_1 (q 0) := by
      rw [← sub_eq, add_sub_cancel_right]
    have hq0_fin : (⟨(valV1_1 (q 0)).c0.val + 3 * (valV1_1 (q 0)).c1.val +
        9 * (valV1_1 (q 0)).c2.val, by
          have := (valV1_1 (q 0)).c0.val_lt; have := (valV1_1 (q 0)).c1.val_lt
          have := (valV1_1 (q 0)).c2.val_lt; omega⟩ : Fin 27) = q 0 :=
      Fin.ext (hc012_1 (q 0))
    congr 1
    funext k
    fin_cases k
    · change (⟨(sub (sub _ _) _).c0.val + 3 * (sub (sub _ _) _).c1.val +
        9 * (sub (sub _ _) _).c2.val, _⟩ : Fin 27) = q 0
      simpa only [hq2_fin, hr2, hq1_fin, hr1] using hq0_fin
    · change (⟨(sub _ _).c3.val + 3 * (sub _ _).c4.val, _⟩ : Fin 9) = q 1
      simpa only [hq2_fin, hr2] using hq1_fin
    · exact hq2_fin

/-- Table 1's `v_(1)` is a bijection onto all `729` elements of `𝔽_{3^6}`. -/
theorem valV1LogSig_bijective : Function.Bijective valV1LogSig.eval :=
  valV1LogSig.eval_bijective_of_card (by
    rw [card_F729, Fin.prod_univ_three]
    rfl)

/-- Exact Step 17 triangular factorization algorithm for `v_(2)` (`arXiv:2504.15391`,
lines 360–367). -/
def valFactorV2 (y : F729) : Option (CoverIndex valR2) :=
  if y.c3 = 0 ∧ y.c4 = 0 ∧ y.c5 = 0 then
    let q1 : Fin 3 := ⟨y.c2.val, y.c2.val_lt⟩
    let r1 := sub y (valV2_2 q1)
    let q0 : Fin 9 := ⟨r1.c0.val + 3 * r1.c1.val, by
      have h0 := r1.c0.val_lt; have h1 := r1.c1.val_lt; omega⟩
    some (Fin.cases q0 (Fin.cases q1 (fun i ↦ i.elim0)))
  else
    none

/-- Table 1's second tame additive logarithmic signature `v_(2)` of type `(9, 3)`. -/
def valV2LogSig : TameAddLogSig F729 valR2 where
  entry := Fin.cases valV1_2 (Fin.cases valV2_2 (fun i ↦ i.elim0))
  factor := valFactorV2
  factor_eval q := by
    have hsum : (∑ k : Fin 2,
        Fin.cases (motive := fun k : Fin 2 ↦ Fin (valR2 k) → F729) valV1_2
          (Fin.cases valV2_2 (fun i ↦ i.elim0)) k (q k)) = valV1_2 (q 0) + valV2_2 (q 1) := by
      rw [Fin.sum_univ_two]
      rfl
    rw [hsum]
    have hc3_1 : ∀ j : Fin 9, (valV1_2 j).c3 = 0 := fun _ ↦ rfl
    have hc4_1 : ∀ j : Fin 9, (valV1_2 j).c4 = 0 := fun _ ↦ rfl
    have hc5_1 : ∀ j : Fin 9, (valV1_2 j).c5 = 0 := fun _ ↦ rfl
    have hc3_2 : ∀ j : Fin 3, (valV2_2 j).c3 = 0 := by decide
    have hc4_2 : ∀ j : Fin 3, (valV2_2 j).c4 = 0 := by decide
    have hc5_2 : ∀ j : Fin 3, (valV2_2 j).c5 = 0 := by decide
    have hc2_1 : ∀ j : Fin 9, (valV1_2 j).c2 = 0 := fun _ ↦ rfl
    have hc2_2 : ∀ j : Fin 3, (valV2_2 j).c2.val = j.1 := by decide
    have hc01_1 : ∀ j : Fin 9, (valV1_2 j).c0.val + 3 * (valV1_2 j).c1.val = j.1 := by decide
    have hzero : (valV1_2 (q 0) + valV2_2 (q 1)).c3 = 0 ∧
        (valV1_2 (q 0) + valV2_2 (q 1)).c4 = 0 ∧
        (valV1_2 (q 0) + valV2_2 (q 1)).c5 = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · change (valV1_2 (q 0)).c3 + (valV2_2 (q 1)).c3 = 0; rw [hc3_1 (q 0), hc3_2 (q 1), add_zero]
      · change (valV1_2 (q 0)).c4 + (valV2_2 (q 1)).c4 = 0; rw [hc4_1 (q 0), hc4_2 (q 1), add_zero]
      · change (valV1_2 (q 0)).c5 + (valV2_2 (q 1)).c5 = 0; rw [hc5_1 (q 0), hc5_2 (q 1), add_zero]
    dsimp only [valFactorV2]
    simp only [hzero, and_self, ↓reduceIte]
    have hq1_fin : (⟨(valV1_2 (q 0) + valV2_2 (q 1)).c2.val,
        (valV1_2 (q 0) + valV2_2 (q 1)).c2.val_lt⟩ : Fin 3) = q 1 := by
      apply Fin.ext
      change ((valV1_2 (q 0)).c2 + (valV2_2 (q 1)).c2).val = (q 1).1
      rw [hc2_1 (q 0), zero_add, hc2_2 (q 1)]
    have hr1 : sub (valV1_2 (q 0) + valV2_2 (q 1)) (valV2_2 (q 1)) = valV1_2 (q 0) := by
      rw [← sub_eq, add_sub_cancel_right]
    have hq0_fin : (⟨(valV1_2 (q 0)).c0.val + 3 * (valV1_2 (q 0)).c1.val, by
        have := (valV1_2 (q 0)).c0.val_lt; have := (valV1_2 (q 0)).c1.val_lt; omega⟩ : Fin 9) =
        q 0 :=
      Fin.ext (hc01_1 (q 0))
    congr 1
    funext k
    fin_cases k
    · change (⟨(sub _ _).c0.val + 3 * (sub _ _).c1.val, _⟩ : Fin 9) = q 0
      simpa only [hq1_fin, hr1] using hq0_fin
    · exact hq1_fin

/-- Formalization note on Table 1's `v_(2)`: its image is the 27-element `𝔽_3`-subspace
`span {1, α, α²}`, which contains `α` (not in `𝔽_{27}` since `α^{27} ≠ α`, nor in `ker(γ^{27}+γ)`
since `α^{27} + α ≠ 0`). -/
theorem valV2LogSig_not_subfield :
    alpha ∈ Set.range valV2LogSig.eval ∧ alpha ^ 27 ≠ alpha ∧ alpha ^ 27 + alpha ≠ 0 := by
  let q : CoverIndex valR2 :=
    Fin.cases ⟨8, by decide⟩ (Fin.cases ⟨0, by decide⟩ (fun i ↦ i.elim0))
  refine ⟨⟨q, ?_⟩, ?_, ?_⟩
  · rw [TameAddLogSig.eval_eq, Fin.sum_univ_two, add_eq]
    change add (valV1_2 ⟨8, by decide⟩) (valV2_2 ⟨0, by decide⟩) = alpha
    decide
  · rw [← alphaPow_eq 27]; decide
  · rw [← alphaPow_eq 27, add_eq, zero_eq]; decide

/-- Table 2 block `W_{1(1)}` (all 27 rows, lines 236–249). -/
def valW1_1 (j : Fin 27) : HermitianExtGroup F729 3 3 :=
  match j.1 with
  | 0 => mkS3 261 135 504  | 1 => mkS3 5 85 560     | 2 => mkS3 689 137 560
  | 3 => mkS3 712 492 308  | 4 => mkS3 275 138 588  | 5 => mkS3 540 309 280
  | 6 => mkS3 459 715 0    | 7 => mkS3 60 195 0     | 8 => mkS3 517 576 476
  | 9 => mkS3 586 709 560  | 10 => mkS3 328 687 672 | 11 => mkS3 687 313 392
  | 12 => mkS3 677 584 700 | 13 => mkS3 347 579 560 | 14 => mkS3 24 75 280
  | 15 => mkS3 126 267 560 | 16 => mkS3 145 416 364 | 17 => mkS3 217 573 392
  | 18 => mkS3 595 312 364 | 19 => mkS3 523 364 364 | 20 => mkS3 578 106 420
  | 21 => mkS3 192 446 476 | 22 => mkS3 689 721 168 | 23 => mkS3 358 494 364
  | 24 => mkS3 587 287 392 | 25 => mkS3 661 597 336 | 26 => mkS3 446 407 112
  | _ => mkS3 0 0 0

/-- Table 2 block `W_{2(1)}` (all 9 rows, lines 236–244). -/
def valW2_1 (j : Fin 9) : HermitianExtGroup F729 3 3 :=
  match j.1 with
  | 0 => mkS3 371 66 28   | 1 => mkS3 577 573 392 | 2 => mkS3 432 507 0
  | 3 => mkS3 464 346 588 | 4 => mkS3 194 54 420  | 5 => mkS3 267 561 56
  | 6 => mkS3 723 9 616   | 7 => mkS3 148 603 504 | 8 => mkS3 209 271 672
  | _ => mkS3 0 0 0

/-- Table 2 block `W_{3(1)}` (all 3 rows, lines 247–249). -/
def valW3_1 (j : Fin 3) : HermitianExtGroup F729 3 3 :=
  match j.1 with
  | 0 => mkS3 574 672 252 | 1 => mkS3 119 167 672 | 2 => mkS3 466 95 112
  | _ => mkS3 0 0 0

/-- Table 2 block `W_{1(2)}` (all 9 rows, lines 236–244). -/
def valW1_2 (j : Fin 9) : HermitianExtGroup F729 3 3 :=
  match j.1 with
  | 0 => mkS3 12 130 364  | 1 => mkS3 536 68 84   | 2 => mkS3 494 438 252
  | 3 => mkS3 77 31 504   | 4 => mkS3 674 523 448 | 5 => mkS3 421 11 672
  | 6 => mkS3 363 425 616 | 7 => mkS3 47 136 532  | 8 => mkS3 59 420 476
  | _ => mkS3 0 0 0

/-- Table 2 block `W_{2(2)}` (all 3 rows, lines 247–249). -/
def valW2_2 (j : Fin 3) : HermitianExtGroup F729 3 3 :=
  match j.1 with
  | 0 => mkS3 400 363 336 | 1 => mkS3 422 635 672 | 2 => mkS3 505 512 140
  | _ => mkS3 0 0 0

/-- Step 4 chaining elements `τ_{0(1)}, …, τ_{3(1)}` (`arXiv:2504.15391`, lines 257–260). -/
def valTau1 (j : Fin 4) : HermitianExtGroup F729 3 3 :=
  match j.1 with
  | 0 => mkS3 267 675 336
  | 1 => mkS3 281 23 280
  | 2 => mkS3 52 490 252
  | 3 => mkS3 660 225 112
  | _ => mkS3 0 0 0

/-- Step 5 chaining elements `τ_{0(2)}, …, τ_{2(2)}` with `τ_{0(2)} = τ_{3(1)}`
(`arXiv:2504.15391`, lines 267–269). -/
def valTau2 (j : Fin 3) : HermitianExtGroup F729 3 3 :=
  match j.1 with
  | 0 => mkS3 660 225 112
  | 1 => mkS3 79 475 560
  | 2 => mkS3 115 415 336
  | _ => mkS3 0 0 0

/-- Complete `MST3KeySetup` reproducing the paper's `𝔽_{3^6}` validation example. -/
noncomputable def valSetup : MST3KeySetup F729 3 3 valR1 valR2 where
  v₁ := valV1LogSig
  v₂ := valV2LogSig
  w₁ := ⟨Fin.cases valW1_1 (Fin.cases valW2_1 (Fin.cases valW3_1 (fun i ↦ i.elim0)))⟩
  w₂ := ⟨Fin.cases valW1_2 (Fin.cases valW2_2 (fun i ↦ i.elim0))⟩
  tau₁ := valTau1
  tau₂ := valTau2
  tau_link := rfl

/-- Helper: exact equality check for `g = h` in `HermitianExtGroup F729 3 3`. -/
private theorem eq_of_coords {g h : HermitianExtGroup F729 3 3}
    (ha : (g.alpha : F729) = h.alpha) (hb : g.beta = h.beta) (hc : g.gamma = h.gamma) :
    g = h :=
  HermitianExtGroup.ext (Units.ext ha) hb hc

/-- Depth-1 multiplication check for `mkS3 * mkS3 = mkS3`. -/
private theorem mkS3_mul_eq (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℕ)
    (ha : (a₁ + a₂) % 728 = a₃ % 728)
    (hb : add (alphaPow ((a₂ + b₁) % 728)) (alphaPow b₂) = alphaPow b₃)
    (hc : add (add (alphaPow ((28 * a₂ + c₁) % 728))
      (alphaPow ((a₂ + 27 * b₂ + b₁) % 728))) (alphaPow c₂) = alphaPow c₃) :
    mkS3 a₁ b₁ c₁ * mkS3 a₂ b₂ c₂ = mkS3 a₃ b₃ c₃ := by
  refine eq_of_coords ?_ ?_ ?_
  · rw [HermitianExtGroup.mul_alpha, Units.val_mul]
    change alphaPow (a₁ % 728) * alphaPow (a₂ % 728) = alphaPow (a₃ % 728)
    rw [alphaPow_mod, alphaPow_mod, alphaPow_mul, ha]
  · rw [HermitianExtGroup.mul_beta]
    change alphaPow (a₂ % 728) * alphaPow b₁ + alphaPow b₂ = alphaPow b₃
    rw [alphaPow_mod, alphaPow_mul, add_eq]
    exact hb
  · rw [HermitianExtGroup.mul_gamma]
    change alphaPow (a₂ % 728) ^ 28 * alphaPow c₁ +
      alphaPow (a₂ % 728) * alphaPow b₂ ^ 27 * alphaPow b₁ + alphaPow c₂ = alphaPow c₃
    rw [alphaPow_mod, alphaPow_pow, alphaPow_mul, alphaPow_pow, alphaPow_mul, alphaPow_mul]
    have h1 : (a₂ * 28 % 728 + c₁) % 728 = (28 * a₂ + c₁) % 728 := by omega
    have h2 : ((a₂ + b₂ * 27 % 728) % 728 + b₁) % 728 = (a₂ + 27 * b₂ + b₁) % 728 := by omega
    rw [h1, h2, add_eq, add_eq]
    exact hc

/-- Depth-1 inverse check for `(mkS3 a b c)⁻¹ = mkS3 a' b' c'`. -/
private theorem mkS3_inv_eq (a b c a' b' c' : ℕ)
    (ha : (728 - a % 728) % 728 = a' % 728)
    (hb : (364 + a' + b) % 728 = b' % 728)
    (hc : add (alphaPow ((364 + 28 * a' + c) % 728))
      (alphaPow ((28 * a' + 28 * b) % 728)) = alphaPow c') :
    (mkS3 a b c)⁻¹ = mkS3 a' b' c' := by
  refine eq_of_coords ?_ ?_ ?_
  · rw [HermitianExtGroup.inv_alpha]
    change alphaPow ((728 - a % 728) % 728) = alphaPow (a' % 728)
    rw [ha]
  · rw [HermitianExtGroup.inv_beta, neg_mul]
    change -(alphaPow ((728 - a % 728) % 728) * alphaPow b) = alphaPow b'
    rw [ha, alphaPow_mod, alphaPow_mul, neg_alphaPow, ← alphaPow_mod b']
    congr 1
    omega
  · rw [HermitianExtGroup.inv_gamma, neg_mul]
    change -(alphaPow ((728 - a % 728) % 728) ^ 28 * alphaPow c) +
      alphaPow ((728 - a % 728) % 728) ^ 28 * alphaPow b ^ 28 = alphaPow c'
    rw [ha, alphaPow_mod, alphaPow_pow, alphaPow_mul, neg_alphaPow, alphaPow_pow, alphaPow_mul]
    have h1 : ((a' * 28 % 728 + c) % 728 + 364) % 728 = (364 + 28 * a' + c) % 728 := by omega
    have h2 : (a' * 28 % 728 + b * 28 % 728) % 728 = (28 * a' + 28 * b) % 728 := by omega
    rw [h1, h2, add_eq]
    exact hc

/-- Depth-1 check for `mkS3 a₁ b₁ c₁ * mkS 0 0 (alphaPow c₂) = mkS3 a₁ b₁ c₃`. -/
private theorem mkS3_mul_z0 (a₁ b₁ c₁ c₂ c₃ : ℕ)
    (hc : add (alphaPow c₁) (alphaPow c₂) = alphaPow c₃) :
    mkS3 a₁ b₁ c₁ * mkS 0 0 (alphaPow c₂) = mkS3 a₁ b₁ c₃ := by
  refine eq_of_coords ?_ ?_ ?_
  · rw [HermitianExtGroup.mul_alpha, Units.val_mul]
    change alphaPow (a₁ % 728) * alphaPow 0 = alphaPow (a₁ % 728)
    rw [alphaPow_mul]; congr 1; omega
  · rw [HermitianExtGroup.mul_beta]
    change alphaPow 0 * alphaPow b₁ + 0 = alphaPow b₁
    rw [alphaPow_mul, add_zero, alphaPow_mod]; simp
  · rw [HermitianExtGroup.mul_gamma]
    change alphaPow 0 ^ 28 * alphaPow c₁ + alphaPow 0 * (0 : F729) ^ 27 * alphaPow b₁ +
      alphaPow c₂ = alphaPow c₃
    simp only [zero_pow (by decide : 27 ≠ 0), mul_zero, zero_mul, add_zero, alphaPow_pow,
      alphaPow_mul, Nat.zero_mod, Nat.zero_add, alphaPow_mod, add_eq]
    exact hc

/-- Depth-1 check for `mkS3 a₁ b₁ c₁ * mkS3 a₂ b₂ c₂ = mkS 0 0 (alphaPow c₃)`. -/
private theorem mkS3_mul_eq_z0 (a₁ b₁ c₁ a₂ b₂ c₂ c₃ : ℕ)
    (ha : (a₁ + a₂) % 728 = 0)
    (hb : add (alphaPow ((a₂ + b₁) % 728)) (alphaPow b₂) = zero)
    (hc : add (add (alphaPow ((28 * a₂ + c₁) % 728))
      (alphaPow ((a₂ + 27 * b₂ + b₁) % 728))) (alphaPow c₂) = alphaPow c₃) :
    mkS3 a₁ b₁ c₁ * mkS3 a₂ b₂ c₂ = mkS 0 0 (alphaPow c₃) := by
  refine eq_of_coords ?_ ?_ ?_
  · rw [HermitianExtGroup.mul_alpha, Units.val_mul]
    change alphaPow (a₁ % 728) * alphaPow (a₂ % 728) = alphaPow 0
    rw [alphaPow_mod, alphaPow_mod, alphaPow_mul, ha]
  · rw [HermitianExtGroup.mul_beta]
    change alphaPow (a₂ % 728) * alphaPow b₁ + alphaPow b₂ = 0
    rw [alphaPow_mod, alphaPow_mul, add_eq, zero_eq]
    exact hb
  · rw [HermitianExtGroup.mul_gamma]
    change alphaPow (a₂ % 728) ^ 28 * alphaPow c₁ +
      alphaPow (a₂ % 728) * alphaPow b₂ ^ 27 * alphaPow b₁ + alphaPow c₂ = alphaPow c₃
    rw [alphaPow_mod, alphaPow_pow, alphaPow_mul, alphaPow_pow, alphaPow_mul, alphaPow_mul]
    have h1 : (a₂ * 28 % 728 + c₁) % 728 = (28 * a₂ + c₁) % 728 := by omega
    have h2 : ((a₂ + b₂ * 27 % 728) % 728 + b₁) % 728 = (a₂ + 27 * b₂ + b₁) % 728 := by omega
    rw [h1, h2, add_eq, add_eq]
    exact hc

/-- Exact verification of all six inverses `τ_{i(l)}⁻¹` in Steps 4–5 (`arXiv:2504.15391`,
lines 257–269). -/
theorem val_steps_4_5_inverses :
    (valTau1 0)⁻¹ = mkS3 461 44 140 ∧
    (valTau1 1)⁻¹ = mkS3 447 106 420 ∧
    (valTau1 2)⁻¹ = mkS3 676 74 252 ∧
    (valTau1 3)⁻¹ = mkS3 68 657 560 ∧
    (valTau2 1)⁻¹ = mkS3 649 32 532 ∧
    (valTau2 2)⁻¹ = mkS3 613 664 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mkS3_inv_eq 267 675 336 461 44 140 (by decide) (by decide) (by decide)
  · exact mkS3_inv_eq 281 23 280 447 106 420 (by decide) (by decide) (by decide)
  · exact mkS3_inv_eq 52 490 252 676 74 252 (by decide) (by decide) (by decide)
  · exact mkS3_inv_eq 660 225 112 68 657 560 (by decide) (by decide) (by decide)
  · exact mkS3_inv_eq 79 475 560 649 32 532 (by decide) (by decide) (by decide)
  · exact mkS3_inv_eq 115 415 336 613 664 28 (by decide) (by decide) (by decide)

/-- Active coin indices `Q₁ = (1, 5, 1)` (`= 379`) and `Q₂ = (8, 1)` (`= 17`). -/
def valQ1 : CoverIndex valR1 := fun k ↦ match k with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨1, by decide⟩

/-- Active second coin index `Q₂ = (8, 1)` (`= 17`). -/
def valQ2 : CoverIndex valR2 := fun k ↦ match k with
  | 0 => ⟨8, by decide⟩
  | 1 => ⟨1, by decide⟩

/-- Plaintext message `x = S(α^1, α^2, α^3)` (Step 10, line 314). -/
def valMessage : HermitianExtGroup F729 3 3 := mkS3 1 2 3

/-- Verification that `x = S(α^1, α^2, α^3)` lies in the ambient extension group
`HermitianExtGroup F729 3 3` outside the Hermitian subgroup `H(P_∞)`. -/
theorem valMessage_not_mem_hermitianSubgroup :
    valMessage ∉ HermitianExtGroup.hermitianSubgroup F729 3 3 := by
  rw [HermitianExtGroup.mem_hermitianSubgroup_iff_of_natCard natCard_F729]
  change alphaPow 3 ^ 27 + alphaPow 3 ≠ alphaPow 2 ^ 28
  rw [alphaPow_pow, alphaPow_pow, add_eq]
  decide

/-- Mixed-radix values `valQ1 ↔ 379` and `valQ2 ↔ 17` (`arXiv:2504.15391`, lines 302, 308). -/
theorem val_mixedRadix :
    mixedRadixVal valR1 valQ1 = 379 ∧ mixedRadixVal valR2 valQ2 = 17 := by
  constructor <;> decide

/-- **Complete kernel verification of Steps 8–18** (`arXiv:2504.15391`, lines 304–373):
checks `g₁(379)`, `g₂(17)`, `y₁, y₂, y₃, y₄`, `D^(1)`, `y₃⁻¹`, `D*(Q)` (whose `β`-coordinate is
`α^{32} ≠ α^{23}`, recording the digit-transposition typo at line 334), `y₂^(1)`, `D^(2)`,
`D*(Q₂)`, `w₁(379)`, `w₂(17)`, and full decryption `mst3Decrypt = some x`. -/
theorem val_steps_8_to_18 :
    let ct := mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)
    let D₁ := valSetup.secretKey.tau₁₀ * ct.y₂ * valSetup.secretKey.tau₂Last⁻¹
    let Dstar₁ := ct.y₃⁻¹ * D₁
    let y₂₁ := (valSetup.publicKey.g₁.eval valQ1)⁻¹ * ct.y₂
    let D₂ := valSetup.secretKey.tau₂₀ * y₂₁ * valSetup.secretKey.tau₂Last⁻¹
    let Dstar₂ := D₂ * ct.y₄⁻¹
    valSetup.publicKey.g₁.eval valQ1 = mkS3 393 91 0 ∧
    valSetup.publicKey.g₂.eval valQ2 = mkS3 183 192 433 ∧
    valSetup.publicKey.w₁.eval valQ1 = mkS3 391 39 36 ∧
    valSetup.publicKey.w₂.eval valQ2 = mkS3 481 52 637 ∧
    ct.y₁ = mkS3 145 602 329 ∧
    ct.y₂ = mkS3 576 370 226 ∧
    ct.y₃ = mkS3 0 394 383 ∧
    ct.y₄ = mkS 0 0 (alphaPow 692) ∧
    D₁ = mkS3 0 273 139 ∧
    ct.y₃⁻¹ = mkS3 0 30 149 ∧
    Dstar₁ = mkS3 0 32 408 ∧
    Dstar₁.beta ≠ alphaPow 23 ∧
    y₂₁ = mkS3 183 192 433 ∧
    D₂ = mkS 0 0 (alphaPow 589) ∧
    Dstar₂ = mkS 0 0 (alphaPow 2) ∧
    mst3Decrypt valSetup.secretKey ct = some valMessage := by
  have ht := val_steps_4_5_inverses
  have h1_alpha : (1 : F729) = alphaPow 0 := by rw [one_eq]; decide
  have hf1_eq : ∀ a b c : ℕ, mst3MapF1 (mkS3 a b c) = mkS3 0 b ((28 * b + 364) % 728) := by
    intro a b c
    refine eq_of_coords (by simp [mkS3, alphaPowUnit, h1_alpha]) (by simp [mkS3]) ?_
    simp only [mst3MapF1_gamma, mkS3]
    rw [alphaPow_pow, alphaPow_div_two]
    congr 1; omega
  have hv1g_eq : ∀ e : ℕ,
      (⟨1, alphaPow e, alphaPow e ^ (3 ^ 3 + 1) / 2⟩ : HermitianExtGroup F729 3 3) =
        mkS3 0 e ((28 * e + 364) % 728) := by
    intro e
    refine eq_of_coords (by simp [mkS3, alphaPowUnit, h1_alpha]) rfl ?_
    change alphaPow e ^ 28 / 2 = alphaPow ((28 * e + 364) % 728)
    rw [alphaPow_pow, alphaPow_div_two]
    congr 1; omega
  have hf2_eq : ∀ a b c : ℕ, mst3MapF2 (mkS3 a b c) = mkS 0 0 (alphaPow b) := fun _ _ _ ↦
    eq_of_coords (by simp [mkS, alphaPowUnit, h1_alpha]) (by simp [mkS]) (by simp [mkS, mkS3])
  have hz0_mul : ∀ c₁ c₂ c₃ : ℕ, add (alphaPow c₁) (alphaPow c₂) = alphaPow c₃ →
      mkS 0 0 (alphaPow c₁) * mkS 0 0 (alphaPow c₂) = mkS 0 0 (alphaPow c₃) := by
    intro c₁ c₂ c₃ hc
    refine eq_of_coords
      (by
        rw [HermitianExtGroup.mul_alpha, Units.val_mul, mul_eq]
        change mul (alphaPow 0) (alphaPow 0) = alphaPow 0
        decide)
      (by simp [mkS, alphaPowUnit]) ?_
    rw [HermitianExtGroup.mul_gamma]
    change alphaPow 0 ^ 28 * alphaPow c₁ + alphaPow 0 * (0 : F729) ^ 27 * 0 +
      alphaPow c₂ = alphaPow c₃
    simp only [zero_pow (by decide : 27 ≠ 0), mul_zero, add_zero, alphaPow_pow, alphaPow_mul,
      Nat.zero_mul, Nat.zero_mod, Nat.zero_add, alphaPow_mod, add_eq]
    exact hc
  have hv11 : valSetup.v₁.entry 0 ⟨1, by decide⟩ = alphaPow 0 := by decide
  have hv21 : valSetup.v₁.entry 1 ⟨5, by decide⟩ = alphaPow 203 := by decide
  have hv31 : valSetup.v₁.entry 2 ⟨1, by decide⟩ = alphaPow 172 := by decide
  have hv12 : valSetup.v₂.entry 0 ⟨8, by decide⟩ = alphaPow 370 := by decide
  have hv22 : valSetup.v₂.entry 1 ⟨1, by decide⟩ = alphaPow 474 := by decide
  have hg11 : valSetup.publicKey.g₁.entry 0 ⟨1, by decide⟩ = mkS3 14 150 232 := by
    rw [MST3KeySetup.publicKey_g₁, MST3KeySetup.g₁_entry]
    have h1 : valSetup.tau₁ (0 : Fin 3).castSucc = valTau1 0 := rfl
    have h2 : valSetup.tau₁ (0 : Fin 3).succ = mkS3 281 23 280 := rfl
    have h3 : valSetup.w₁.entry 0 ⟨1, by decide⟩ = mkS3 5 85 560 := rfl
    rw [h1, h2, h3, hv11, ht.1, hf1_eq, hv1g_eq]
    have hm : mkS3 0 85 560 * mkS3 0 0 364 = mkS3 0 574 321 :=
      mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    have hl : mkS3 461 44 140 * mkS3 0 574 321 = mkS3 461 598 333 :=
      mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rw [hm, hl]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hg21 : valSetup.publicKey.g₁.entry 1 ⟨5, by decide⟩ = mkS3 499 561 678 := by
    rw [MST3KeySetup.publicKey_g₁, MST3KeySetup.g₁_entry]
    have h1 : valSetup.tau₁ (1 : Fin 3).castSucc = valTau1 1 := rfl
    have h2 : valSetup.tau₁ (1 : Fin 3).succ = mkS3 52 490 252 := rfl
    have h3 : valSetup.w₁.entry 1 ⟨5, by decide⟩ = mkS3 267 561 56 := rfl
    rw [h1, h2, h3, hv21, ht.2.1, hf1_eq, hv1g_eq]
    have hm : mkS3 0 561 56 * mkS3 0 203 224 = mkS3 0 198 73 :=
      mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    have hl : mkS3 447 106 420 * mkS3 0 198 73 = mkS3 447 49 330 :=
      mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rw [hm, hl]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hg31 : valSetup.publicKey.g₁.entry 2 ⟨1, by decide⟩ = mkS3 608 24 632 := by
    rw [MST3KeySetup.publicKey_g₁, MST3KeySetup.g₁_entry]
    have h1 : valSetup.tau₁ (2 : Fin 3).castSucc = valTau1 2 := rfl
    have h2 : valSetup.tau₁ (2 : Fin 3).succ = mkS3 660 225 112 := rfl
    have h3 : valSetup.w₁.entry 2 ⟨1, by decide⟩ = mkS3 119 167 672 := rfl
    rw [h1, h2, h3, hv31, ht.2.2.1, hf1_eq, hv1g_eq]
    have hm : mkS3 0 167 672 * mkS3 0 172 84 = mkS3 0 39 150 :=
      mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    have hl : mkS3 676 74 252 * mkS3 0 39 150 = mkS3 676 423 529 :=
      mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rw [hm, hl]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hg12 : valSetup.publicKey.g₂.entry 0 ⟨8, by decide⟩ = mkS3 147 149 328 := by
    rw [MST3KeySetup.publicKey_g₂, MST3KeySetup.g₂_entry]
    have h1 : valSetup.tau₂ (0 : Fin 2).castSucc = valTau1 3 := rfl
    have h2 : valSetup.tau₂ (0 : Fin 2).succ = mkS3 79 475 560 := rfl
    have h3 : valSetup.w₂.entry 0 ⟨8, by decide⟩ = mkS3 59 420 476 := rfl
    rw [h1, h2, h3, hv12, ht.2.2.2.1, hf2_eq]
    have hv : (⟨1, 0, alphaPow 370⟩ : HermitianExtGroup F729 3 3) = mkS 0 0 (alphaPow 370) :=
      eq_of_coords (by simp [mkS, alphaPowUnit, h1_alpha]) rfl rfl
    rw [hv, hz0_mul 420 370 628 (by decide), mkS3_mul_z0 68 657 560 628 17 (by decide)]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hg22 : valSetup.publicKey.g₂.entry 1 ⟨1, by decide⟩ = mkS3 36 697 24 := by
    rw [MST3KeySetup.publicKey_g₂, MST3KeySetup.g₂_entry]
    have h1 : valSetup.tau₂ (1 : Fin 2).castSucc = valTau2 1 := rfl
    have h2 : valSetup.tau₂ (1 : Fin 2).succ = mkS3 115 415 336 := rfl
    have h3 : valSetup.w₂.entry 1 ⟨1, by decide⟩ = mkS3 422 635 672 := rfl
    rw [h1, h2, h3, hv22, ht.2.2.2.2.1, hf2_eq]
    have hv : (⟨1, 0, alphaPow 474⟩ : HermitianExtGroup F729 3 3) = mkS 0 0 (alphaPow 474) :=
      eq_of_coords (by simp [mkS, alphaPowUnit, h1_alpha]) rfl rfl
    rw [hv, hz0_mul 635 474 445 (by decide), mkS3_mul_z0 649 32 532 445 579 (by decide)]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hg1_eval : valSetup.publicKey.g₁.eval valQ1 = mkS3 393 91 0 := by
    rw [Cover.eval_eq_list_prod]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change valSetup.publicKey.g₁.entry 0 ⟨1, by decide⟩ *
      (valSetup.publicKey.g₁.entry 1 ⟨5, by decide⟩ *
        valSetup.publicKey.g₁.entry 2 ⟨1, by decide⟩) = _
    rw [hg11, hg21, hg31,
      mkS3_mul_eq 499 561 678 608 24 632 379 485 561 (by decide) (by decide) (by decide)]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hg2_eval : valSetup.publicKey.g₂.eval valQ2 = mkS3 183 192 433 := by
    rw [Cover.eval_eq_list_prod]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change valSetup.publicKey.g₂.entry 0 ⟨8, by decide⟩ *
      valSetup.publicKey.g₂.entry 1 ⟨1, by decide⟩ = _
    rw [hg12, hg22]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hw1_eval : valSetup.publicKey.w₁.eval valQ1 = mkS3 391 39 36 := by
    rw [MST3KeySetup.publicKey_w₁, Cover.eval_eq_list_prod]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change mkS3 5 85 560 * (mkS3 267 561 56 * mkS3 119 167 672) = _
    rw [mkS3_mul_eq 267 561 56 119 167 672 386 224 234 (by decide) (by decide) (by decide)]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hw2_eval : valSetup.publicKey.w₂.eval valQ2 = mkS3 481 52 637 := by
    rw [MST3KeySetup.publicKey_w₂, Cover.eval_eq_list_prod]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change mkS3 59 420 476 * mkS3 422 635 672 = _
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hy1 : (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₁ = mkS3 145 602 329 := by
    rw [mst3Encrypt_y₁, hw1_eval, hw2_eval]
    change mkS3 391 39 36 * mkS3 481 52 637 * mkS3 1 2 3 = _
    rw [mkS3_mul_eq 391 39 36 481 52 637 144 6 499 (by decide) (by decide) (by decide)]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hy2 : (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₂ = mkS3 576 370 226 := by
    rw [mst3Encrypt_y₂, hg1_eval, hg2_eval]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hy3 : (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₃ = mkS3 0 394 383 := by
    rw [mst3Encrypt_y₃, MST3KeySetup.publicKey_w₁, Cover.eval_eq_list_prod]
    simp only [Cover.map_entry, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one]
    change mst3MapF1 (mkS3 5 85 560) * (mst3MapF1 (mkS3 267 561 56) *
      mst3MapF1 (mkS3 119 167 672)) = _
    rw [hf1_eq, hf1_eq, hf1_eq,
      mkS3_mul_eq 0 561 56 0 167 672 0 144 272 (by decide) (by decide) (by decide)]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hy4 : (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₄ =
      mkS 0 0 (alphaPow 692) := by
    rw [mst3Encrypt_y₄, MST3KeySetup.publicKey_w₂, Cover.eval_eq_list_prod]
    simp only [Cover.map_entry, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one]
    change mst3MapF2 (mkS3 59 420 476) * mst3MapF2 (mkS3 422 635 672) = _
    rw [hf2_eq, hf2_eq]
    exact hz0_mul 420 635 692 (by decide)
  have hD1 :
      valSetup.secretKey.tau₁₀ * (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₂ *
      valSetup.secretKey.tau₂Last⁻¹ = mkS3 0 273 139 := by
    rw [MST3KeySetup.secretKey_tau₁₀, MST3KeySetup.secretKey_tau₂Last, hy2]
    change mkS3 267 675 336 * mkS3 576 370 226 * (valTau2 2)⁻¹ = _
    rw [ht.2.2.2.2.2,
      mkS3_mul_eq 267 675 336 576 370 226 115 550 315 (by decide) (by decide) (by decide)]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hy3_inv : (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₃⁻¹ =
      mkS3 0 30 149 := by
    rw [hy3]
    exact mkS3_inv_eq 0 394 383 0 30 149 (by decide) (by decide) (by decide)
  have hDstar1 : (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₃⁻¹ *
      (valSetup.secretKey.tau₁₀ * (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₂ *
        valSetup.secretKey.tau₂Last⁻¹) = mkS3 0 32 408 := by
    rw [hy3_inv, hD1]
    exact mkS3_mul_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hy21 : (valSetup.publicKey.g₁.eval valQ1)⁻¹ *
      (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₂ = mkS3 183 192 433 := by
    rw [mst3Encrypt_y₂, inv_mul_cancel_left, hg2_eval]
  have hD2 : valSetup.secretKey.tau₂₀ *
      ((valSetup.publicKey.g₁.eval valQ1)⁻¹ *
        (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₂) *
      valSetup.secretKey.tau₂Last⁻¹ = mkS 0 0 (alphaPow 589) := by
    rw [MST3KeySetup.secretKey_tau₂₀, MST3KeySetup.secretKey_tau₂Last, hy21]
    change mkS3 660 225 112 * mkS3 183 192 433 * (valTau2 2)⁻¹ = _
    rw [ht.2.2.2.2.2,
      mkS3_mul_eq 660 225 112 183 192 433 115 415 708 (by decide) (by decide) (by decide)]
    exact mkS3_mul_eq_z0 _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hDstar2 : (valSetup.secretKey.tau₂₀ *
      ((valSetup.publicKey.g₁.eval valQ1)⁻¹ *
        (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₂) *
      valSetup.secretKey.tau₂Last⁻¹) *
      (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₄⁻¹ =
      mkS 0 0 (alphaPow 2) := by
    rw [hD2, hy4]
    have hy4_inv : (mkS 0 0 (alphaPow 692))⁻¹ = mkS 0 0 (alphaPow ((692 + 364) % 728)) := by
      refine eq_of_coords (by simp [mkS, alphaPowUnit]) (by simp [mkS, alphaPowUnit]) ?_
      rw [HermitianExtGroup.inv_gamma, neg_mul]
      change -(alphaPow 0 ^ 28 * alphaPow 692) + alphaPow 0 ^ 28 * (0 : F729) ^ 28 = _
      simp only [zero_pow (by decide : 28 ≠ 0), mul_zero, add_zero, alphaPow_pow, alphaPow_mul,
        Nat.zero_mul, Nat.zero_mod, Nat.zero_add, alphaPow_mod, neg_alphaPow]
      rfl
    rw [hy4_inv]
    exact hz0_mul 589 ((692 + 364) % 728) 2 (by decide)
  refine ⟨hg1_eval, hg2_eval, hw1_eval, hw2_eval, hy1, hy2, hy3, hy4, hD1, hy3_inv, hDstar1,
    ?_, hy21, hD2, hDstar2, mst3Decrypt_encrypt valSetup valMessage (valQ1, valQ2)⟩
  rw [hDstar1]
  change alphaPow 32 ≠ alphaPow 23
  decide

/-- Concrete witness on the paper's own `𝔽_{3^6}` test vector `(379, 17)` confirming that
literal `y₃ = f₁(w₁(379))` gives `D*(Q).beta = α^{72} ≠ α^{32}` and literal
`y₄ = f₂(w₂(17))` gives `D*(Q₂).gamma = α^4 ≠ α^2`. -/
theorem val_literal_encryption_fails :
    let ct := mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)
    let D₁ := valSetup.secretKey.tau₁₀ * ct.y₂ * valSetup.secretKey.tau₂Last⁻¹
    let Dstar₁ := ct.y₃⁻¹ * D₁
    let y₂₁ := (valSetup.publicKey.g₁.eval valQ1)⁻¹ * ct.y₂
    let D₂ := valSetup.secretKey.tau₂₀ * y₂₁ * valSetup.secretKey.tau₂Last⁻¹
    let Dstar₂ := D₂ * ct.y₄⁻¹
    Dstar₁.beta = alphaPow 72 ∧ Dstar₁.beta ≠ alphaPow 32 ∧
    Dstar₂.gamma = alphaPow 4 ∧ Dstar₂.gamma ≠ alphaPow 2 := by
  have h8 := val_steps_8_to_18
  have hw1 : valSetup.publicKey.w₁.eval valQ1 = mkS3 391 39 36 := h8.2.2.1
  have hw2 : valSetup.publicKey.w₂.eval valQ2 = mkS3 481 52 637 := h8.2.2.2.1
  have hy2_eq : (mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)).y₂ =
      (mst3Encrypt valSetup.publicKey valMessage (valQ1, valQ2)).y₂ := by
    rw [mst3EncryptLiteral_y₂, mst3Encrypt_y₂]
  have hD1 : valSetup.secretKey.tau₁₀ *
      (mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)).y₂ *
      valSetup.secretKey.tau₂Last⁻¹ = mkS3 0 273 139 := by
    rw [hy2_eq]; exact h8.2.2.2.2.2.2.2.2.1
  have hD2 : valSetup.secretKey.tau₂₀ *
      ((valSetup.publicKey.g₁.eval valQ1)⁻¹ *
        (mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)).y₂) *
      valSetup.secretKey.tau₂Last⁻¹ = mkS 0 0 (alphaPow 589) := by
    rw [hy2_eq]; exact h8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb : ((mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)).y₃⁻¹ *
      (valSetup.secretKey.tau₁₀ *
        (mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)).y₂ *
        valSetup.secretKey.tau₂Last⁻¹)).beta = alphaPow 72 := by
    rw [hD1, mst3EncryptLiteral_y₃, hw1, HermitianExtGroup.mul_beta, HermitianExtGroup.inv_beta,
      mst3MapF1_alpha, mst3MapF1_beta]
    simp only [inv_one, Units.val_one, neg_one_mul, mkS3, alphaPowUnit, Nat.zero_mod]
    rw [neg_alphaPow, alphaPow_mul, add_eq]
    decide
  have hc : ((valSetup.secretKey.tau₂₀ *
      ((valSetup.publicKey.g₁.eval valQ1)⁻¹ *
        (mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)).y₂) *
      valSetup.secretKey.tau₂Last⁻¹) *
      (mst3EncryptLiteral valSetup.publicKey valMessage (valQ1, valQ2)).y₄⁻¹).gamma =
      alphaPow 4 := by
    rw [hD2, mst3EncryptLiteral_y₄, hw2, HermitianExtGroup.mul_gamma, HermitianExtGroup.inv_alpha,
      HermitianExtGroup.inv_beta, HermitianExtGroup.inv_gamma, mst3MapF2_alpha, mst3MapF2_beta,
      mst3MapF2_gamma]
    simp only [inv_one, Units.val_one, one_pow, one_mul, mul_zero, add_zero, mkS, mkS3]
    rw [zero_pow (by decide : 3 ^ 3 + 1 ≠ 0), add_zero, neg_one_mul, neg_alphaPow, add_eq]
    decide
  refine ⟨hb, ?_, hc, ?_⟩
  · rw [hb]; decide
  · rw [hc]; decide

/-- **Unconditional non-degenerate joint-hypothesis witness**: over `𝔽_{3^6}` (`q = 27`),
there exists a genuine Hermitian function field `F / F729` with `IsHermitianCoordinates F729 27 x y`
whose decomposition group has order `27³(27² - 1) = 14328432` and whose full automorphism group
has order `27³(27² - 1)(27³ + 1) = 282040855488`. -/
theorem hermitian_nonvacuity_F729 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra F729 F) (x y : F),
      TauCeti.IsHermitianCoordinates F729 (3 ^ 3) x y ∧
      Nat.card (hermitianDecompositionGroup F729 3 3 x y) = 27 ^ 3 * (27 ^ 2 - 1) ∧
      Nat.card (F ≃ₐ[F729] F) = 27 ^ 3 * (27 ^ 2 - 1) * (27 ^ 3 + 1) := by
  obtain ⟨F, _, _, x, y, h⟩ := TauCeti.exists_isHermitianCoordinates F729 (q := 3 ^ 3) (by decide)
  exact ⟨F, inferInstance, inferInstance, x, y, h,
    natCard_hermitianDecompositionGroup h natCard_F729,
    natCard_aut_hermitian h natCard_F729⟩

end ValidationTables

end Papers.arxiv_2504_15391

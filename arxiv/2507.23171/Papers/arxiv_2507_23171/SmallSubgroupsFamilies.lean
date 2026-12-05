module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2507_23171.DihedralCharacters
public import Papers.arxiv_2507_23171.McKayProduct
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.TetrahedralCharacters
import Mathlib.NumberTheory.Real.Irrational

/-!
# Small Non-Cyclic Subgroups of $U(2)$: Constructions, Orders, and Smallness

Formalizes the direct-product and twisted dihedral small finite subgroups of $U(2)$ from
Section 4.2.2 (Theorem 4.1) of José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of small
finite subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms:

1. Direct-product Goursat construction `u2ProdSubgroup m R` = `(C_{2m}, C_{2m}; R, R)` with
   `R × C_m ≃* u2ProdSubgroup m R` for odd `m > 0` and `-I ∈ R`.
2. Direct-product small families `BD_{2q} × C_m`, `BT × C_m`, `BO × C_m`, `BI × C_m`, together with
   their exact orders and smallness proofs (`IsSmallU2`).
3. Direct-product Goursat reconstruction and smallness proofs (`IsSmallU2`) for `BD_{2q} × C_m`,
   `BT × C_m`, `BO × C_m`, and `BI × C_m` (`natCard_u2FromGoursat`).
   See `SmallSubgroupsDihedral.lean` and `SmallSubgroupsTetrahedral.lean` for the twisted
   dihedral and twisted tetrahedral families.

## Main declarations
* `su2ToU2Hom`, `quatToU2Hom`, `u2ProdSubgroup`, `u2ProdSubgroup_mulEquiv`,
  `natCard_u2ProdSubgroup`, `u2ProdSubgroup_eq_u2FromGoursat`, `natCard_u2FromGoursat`.
* `smallDihedralProdU2`, `smallTetrahedralProdU2`, `smallOctahedralU2`, `smallIcosahedralU2`,
  with exact orders, `MulEquiv`s, and `IsSmallU2` theorems.

## Source correspondence
* `sssec:sfsU2`, `thm:sfs`, `rem:GxC`: direct-product subgroup families in $U(2)$.

## Formalization notes
See `SmallSubgroupsClassification.lean` for the $q = 1$ boundary analysis of the dihedral family
in Theorem 4.1.
-/

public section

namespace Papers.arxiv_2507_23171

open scoped Quaternion
open Multiplicative (ofAdd toAdd)
open TauCeti (SU2)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

theorem two_pow_split {k : ℕ} (hk : 1 ≤ k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']

theorem coe_u2_pow (u : Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ) :
    ((u ^ n : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (u : Matrix (Fin 2) (Fin 2) ℂ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Submonoid.coe_mul, ih]

/-! ### 1. Embeddings into `U(2)`, Circle Helpers, and Real-Part Exclusions -/

/-- Canonical group embedding `SU(2) →* U(2)`. -/
def su2ToU2Hom : SU2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun r := ⟨r.1, r.2.1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp] theorem coe_su2ToU2Hom (r : SU2) :
    (su2ToU2Hom r : Matrix (Fin 2) (Fin 2) ℂ) = (r : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

theorem su2ToU2Hom_injective : Function.Injective su2ToU2Hom := fun _ _ h ↦
  Subtype.ext (by simpa using congrArg (fun u : U2 ↦ (u : Mat2)) h)

@[simp] theorem u2CoverHom_one_left (r : SU2) : u2CoverHom (1, r) = su2ToU2Hom r :=
  Subtype.ext (by simp [coe_u2CoverHom])

/-- Canonical group embedding `unitary ℍ[ℝ] →* U(2)`. -/
noncomputable def quatToU2Hom : unitary ℍ[ℝ] →* Matrix.unitaryGroup (Fin 2) ℂ :=
  su2ToU2Hom.comp Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

theorem quatToU2Hom_injective : Function.Injective quatToU2Hom :=
  su2ToU2Hom_injective.comp Quaternion.unitaryEquivSpecialUnitaryGroup.injective

@[simp] theorem quatToU2Hom_eq_u2CoverHom (q : unitary ℍ[ℝ]) :
    quatToU2Hom q = u2CoverHom (1, Quaternion.unitaryEquivSpecialUnitaryGroup q) := by
  simp [quatToU2Hom]

theorem quatToU2Hom_neg_one : quatToU2Hom (-1) = u2CoverHom (1, Matrix.su2NegOne) := by
  apply Subtype.ext
  rw [quatToU2Hom_eq_u2CoverHom, coe_u2CoverHom, coe_u2CoverHom, Circle.coe_one, one_smul,
    one_smul, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
    Quaternion.toComplexMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.coe_su2NegOne, Unitary.coe_neg, OneMemClass.coe_one]

instance instFiniteCircleCyclic (n : ℕ) : Finite (circleCyclic n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : circleGen 0 = 1 := by simp [circleGen_def, Circle.exp_zero]
    rw [circleCyclic_def, hz, Subgroup.zpowers_one_eq_bot]; infer_instance
  · exact Nat.finite_of_card_ne_zero (by rw [natCard_circleCyclic hn]; exact hn.ne')

theorem circleGen_pow_nat (n k : ℕ) :
    circleGen n ^ k = Circle.exp ((k : ℝ) * (2 * Real.pi / n)) := by
  induction k with
  | zero => simp [Circle.exp_zero]
  | succ k ih => rw [pow_succ, ih, circleGen_def, ← Circle.exp_add]; congr 1; push_cast; ring

theorem circleGen_pow_int (n : ℕ) (k : ℤ) :
    circleGen n ^ k = Circle.exp ((k : ℝ) * (2 * Real.pi / n)) := by
  induction k using Int.induction_on with
  | zero => simp [Circle.exp_zero]
  | succ m ih => rw [zpow_add_one, ih, circleGen_def, ← Circle.exp_add]; congr 1; push_cast; ring
  | pred m ih =>
    rw [zpow_sub_one, ih, circleGen_def, ← Circle.exp_neg, ← Circle.exp_add]
    congr 1; push_cast; ring

theorem circleGen_pow_self (n : ℕ) : circleGen n ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hord := orderOf_circleGen hn
    simpa [hord] using pow_orderOf_eq_one (circleGen n)

theorem coe_circleGen_eq_zeta (n : ℕ) : (circleGen n : ℂ) = zeta n := by
  rw [circleGen_def, Circle.coe_exp, zeta_def]; congr 1; push_cast; ring

theorem circleGen_pow_mul {m a : ℕ} (ha : 0 < a) : circleGen (a * m) ^ a = circleGen m := by
  rw [circleGen_pow_nat, circleGen_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Circle.exp_zero]
  · congr 1; push_cast
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    field_simp [haR]

theorem circleGen_two_mul_pow_half {m : ℕ} (hm : 0 < m) : circleGen (2 * m) ^ m = -1 := by
  rw [circleGen_pow_nat]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show (m : ℝ) * (2 * Real.pi / ((2 * m : ℕ) : ℝ)) = Real.pi by
    push_cast; field_simp [hmR]]
  exact Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

theorem circleCyclic_dvd_le {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    circleCyclic d ≤ circleCyclic n := by
  rcases hd with ⟨a, rfl⟩
  have ha : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    subst this; simp at hn
  rw [circleCyclic_def, circleCyclic_def, Subgroup.zpowers_le, mul_comm d a,
    ← circleGen_pow_mul (m := d) ha]
  exact pow_mem (Subgroup.mem_zpowers (circleGen (a * d))) a

theorem mem_circleCyclic_pow_eq_one {n : ℕ} {z : Circle} (hz : z ∈ circleCyclic n) :
    z ^ n = 1 := by
  rw [circleCyclic_def, Subgroup.mem_zpowers_iff] at hz
  rcases hz with ⟨k, rfl⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm k n, zpow_mul, zpow_natCast, circleGen_pow_self,
    one_zpow]

theorem odd_coprime_two {m : ℕ} (hodd : Odd m) : Nat.Coprime m 2 :=
  ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h ↦
    Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h)).symm

private theorem coprime_of_coprime_dvd {m a b : ℕ} (h : Nat.Coprime m b) (hd : a ∣ b) :
    Nat.Coprime m a := Nat.Coprime.coprime_dvd_right hd h

theorem odd_of_coprime_even {m n : ℕ} (h : Nat.Coprime m n) (hn : 2 ∣ n) : Odd m := by
  have hc : Nat.Coprime 2 m := (coprime_of_coprime_dvd h hn).symm
  exact Nat.odd_iff.mpr <| by
    have hnd := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc
    omega

private theorem circle_add_inv_eq_two_re (z : Circle) :
    (z : ℂ) + (z : ℂ)⁻¹ = ((2 * (z : ℂ).re : ℝ) : ℂ) := by
  have hinv : (z : ℂ)⁻¹ = ((z⁻¹ : Circle) : ℂ) := by rw [Circle.coe_inv]
  rw [hinv]
  apply Complex.ext
  · simp; ring
  · simp

private theorem circle_eq_one_of_re_eq_one {z : Circle} (h : (z : ℂ).re = 1) : z = 1 := by
  apply Subtype.ext
  have hc := Complex.normSq_eq_norm_sq (z : ℂ)
  have hn : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  rw [hn, one_pow, Complex.normSq_apply] at hc
  have him : (z : ℂ).im = 0 := by nlinarith
  exact Complex.ext h him

private theorem circle_eq_neg_one_of_re_eq_neg_one {z : Circle} (h : (z : ℂ).re = -1) :
    z = -1 := by
  apply Subtype.ext
  have hc := Complex.normSq_eq_norm_sq (z : ℂ)
  have hn : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  rw [hn, one_pow, Complex.normSq_apply] at hc
  have him : (z : ℂ).im = 0 := by nlinarith
  exact Complex.ext h (by simpa using him)

private theorem circle_sq_eq_neg_one_of_re_eq_zero {z : Circle} (h : (z : ℂ).re = 0) :
    z ^ 2 = -1 := by
  have ha := circle_add_inv_eq_two_re z
  rw [h, mul_zero, Complex.ofReal_zero] at ha
  apply Subtype.ext
  have hmul : (z : ℂ) ^ 2 + 1 = 0 := by
    have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
    calc (z : ℂ) ^ 2 + 1 = (z : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹) := by field_simp [hz0]
      _ = 0 := by rw [ha, mul_zero]
  simpa using eq_neg_of_add_eq_zero_left hmul

theorem circle_pow_eq_one_of_pow_mul_gcd {z : Circle} {a b : ℕ}
    (ha : z ^ a = 1) (hb : z ^ b = 1) : z ^ Nat.gcd a b = 1 := by
  let g : ℤ := Nat.gcd a b
  have hbez := Nat.gcd_eq_gcd_ab a b
  have hz : z ^ g = (z ^ a) ^ Nat.gcdA a b * (z ^ b) ^ Nat.gcdB a b := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez]
  rw [ha, hb, one_zpow, one_zpow, mul_one, zpow_natCast] at hz
  exact hz

private theorem circle_mem_circleCyclic_re_cases {m : ℕ} (hodd : Odd m) {z : Circle}
    (hz : z ∈ circleCyclic (2 * m)) :
    ((z : ℂ).re = 1 → z = 1) ∧
    ((z : ℂ).re = -1 → z = -1) ∧
    ((z : ℂ).re = 0 → False) ∧
    (((z : ℂ).re = 1 / 2 ∨ (z : ℂ).re = -1 / 2) → 3 ∣ m) ∧
    (((z : ℂ).re = Real.sqrt 2 / 2 ∨ (z : ℂ).re = -Real.sqrt 2 / 2) → False) ∧
    (((z : ℂ).re = (1 + Real.sqrt 5) / 4 ∨ (z : ℂ).re = -((1 + Real.sqrt 5) / 4) ∨
      (z : ℂ).re = (Real.sqrt 5 - 1) / 4 ∨ (z : ℂ).re = -((Real.sqrt 5 - 1) / 4)) → 5 ∣ m) := by
  have hz2m : z ^ (2 * m) = 1 := mem_circleCyclic_pow_eq_one hz
  refine ⟨circle_eq_one_of_re_eq_one, circle_eq_neg_one_of_re_eq_neg_one, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hsq := circle_sq_eq_neg_one_of_re_eq_zero h0
    have hm1 : (-1 : Circle) ^ m = 1 := by simpa [← hsq, ← pow_mul] using hz2m
    rw [hodd.neg_one_pow] at hm1
    exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hm1) (by norm_num)
  · intro hhalf
    have hsum : (z : ℂ) + (z : ℂ)⁻¹ = 1 ∨ (z : ℂ) + (z : ℂ)⁻¹ = -1 := by
      have ha := circle_add_inv_eq_two_re z
      rcases hhalf with h | h <;> rw [h] at ha
      · left; simpa using ha
      · right; convert ha using 1; norm_num
    have hz6 : z ^ 6 = 1 := by
      apply Subtype.ext; rw [Circle.coe_pow, Circle.coe_one]
      have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
      rcases hsum with hs | hs
      · have h2 : (z : ℂ) ^ 2 - (z : ℂ) + 1 = 0 := by
          calc (z : ℂ) ^ 2 - (z : ℂ) + 1 = (z : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ - 1) := by
                field_simp [hz0]; ring
            _ = 0 := by rw [hs, sub_self, mul_zero]
        exact sub_eq_zero.mp (by
          linear_combination ((z : ℂ) ^ 4 + (z : ℂ) ^ 3 - (z : ℂ) - 1) * h2)
      · have h2 : (z : ℂ) ^ 2 + (z : ℂ) + 1 = 0 := by
          calc (z : ℂ) ^ 2 + (z : ℂ) + 1 = (z : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ + 1) := by
                field_simp [hz0]; ring
            _ = 0 := by rw [hs, neg_add_cancel, mul_zero]
        exact sub_eq_zero.mp (by
          linear_combination ((z : ℂ) ^ 4 - (z : ℂ) ^ 3 + (z : ℂ) - 1) * h2)
    by_contra hndvd
    have hcop : Nat.Coprime m 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndvd).symm
    have hgcd : Nat.gcd (2 * m) 6 = 2 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hz2 : z ^ 2 = 1 := by simpa [hgcd] using circle_pow_eq_one_of_pow_mul_gcd hz2m hz6
    have hzpm : (z : ℂ) = 1 ∨ (z : ℂ) = -1 :=
      sq_eq_one_iff.mp (congrArg (fun x : Circle ↦ (x : ℂ)) hz2)
    rcases hzpm with h | h <;> rcases hsum with hs | hs <;> simp [h] at hs <;> norm_num at hs
  · intro hrt
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hsum : ((z : ℂ) + (z : ℂ)⁻¹) ^ 2 = 2 := by
      have ha := circle_add_inv_eq_two_re z
      rcases hrt with h | h <;> rw [h] at ha <;> rw [ha] <;> push_cast <;> ring_nf <;>
        simp [hsq2]
    have hz8 : z ^ 8 = 1 := by
      apply Subtype.ext; rw [Circle.coe_pow, Circle.coe_one]
      have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
      have h4 : (z : ℂ) ^ 4 + 1 = 0 := by
        calc (z : ℂ) ^ 4 + 1 = (z : ℂ) ^ 2 * (((z : ℂ) + (z : ℂ)⁻¹) ^ 2 - 2) := by
              field_simp [hz0]; ring
          _ = 0 := by rw [hsum, sub_self, mul_zero]
      exact sub_eq_zero.mp (by linear_combination ((z : ℂ) ^ 4 - 1) * h4)
    have hcop : Nat.Coprime m 4 := (odd_coprime_two hodd).pow_right 2
    have hgcd : Nat.gcd (2 * m) 8 = 2 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hz2 : z ^ 2 = 1 := by simpa [hgcd] using circle_pow_eq_one_of_pow_mul_gcd hz2m hz8
    have hzpm : (z : ℂ) = 1 ∨ (z : ℂ) = -1 :=
      sq_eq_one_iff.mp (congrArg (fun x : Circle ↦ (x : ℂ)) hz2)
    rcases hzpm with h | h <;> simp [h] at hsum <;> norm_num at hsum
  · intro h5
    have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hz10 : z ^ 10 = 1 := by
      apply Subtype.ext; rw [Circle.coe_pow, Circle.coe_one]
      have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
      have ha := circle_add_inv_eq_two_re z
      have hw : ((z : ℂ) + (z : ℂ)⁻¹) ^ 2 - ((z : ℂ) + (z : ℂ)⁻¹) - 1 = 0 ∨
          ((z : ℂ) + (z : ℂ)⁻¹) ^ 2 + ((z : ℂ) + (z : ℂ)⁻¹) - 1 = 0 := by
        rcases h5 with h | h | h | h
        · left; rw [ha, h]; push_cast; ring_nf; rw [hsq5]; norm_num
        · right; rw [ha, h]; push_cast; ring_nf; rw [hsq5]; norm_num
        · right; rw [ha, h]; push_cast; ring_nf; rw [hsq5]; norm_num
        · left; rw [ha, h]; push_cast; ring_nf; rw [hsq5]; norm_num
      rcases hw with hw | hw
      · have h4 : (z : ℂ) ^ 4 - (z : ℂ) ^ 3 + (z : ℂ) ^ 2 - (z : ℂ) + 1 = 0 := by
          calc (z : ℂ) ^ 4 - (z : ℂ) ^ 3 + (z : ℂ) ^ 2 - (z : ℂ) + 1
              = (z : ℂ) ^ 2 * (((z : ℂ) + (z : ℂ)⁻¹) ^ 2 - ((z : ℂ) + (z : ℂ)⁻¹) - 1) := by
                  field_simp [hz0]; ring
            _ = 0 := by rw [hw, mul_zero]
        exact sub_eq_zero.mp (by
          linear_combination ((z : ℂ) ^ 6 + (z : ℂ) ^ 5 - (z : ℂ) - 1) * h4)
      · have h4 : (z : ℂ) ^ 4 + (z : ℂ) ^ 3 + (z : ℂ) ^ 2 + (z : ℂ) + 1 = 0 := by
          calc (z : ℂ) ^ 4 + (z : ℂ) ^ 3 + (z : ℂ) ^ 2 + (z : ℂ) + 1
              = (z : ℂ) ^ 2 * (((z : ℂ) + (z : ℂ)⁻¹) ^ 2 + ((z : ℂ) + (z : ℂ)⁻¹) - 1) := by
                  field_simp [hz0]; ring
            _ = 0 := by rw [hw, mul_zero]
        exact sub_eq_zero.mp (by
          linear_combination ((z : ℂ) ^ 6 - (z : ℂ) ^ 5 + (z : ℂ) - 1) * h4)
    by_contra hndvd
    have hcop : Nat.Coprime m 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hndvd).symm
    have hgcd : Nat.gcd (2 * m) 10 = 2 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hz2 : z ^ 2 = 1 := by simpa [hgcd] using circle_pow_eq_one_of_pow_mul_gcd hz2m hz10
    have hzpm : (z : ℂ) = 1 ∨ (z : ℂ) = -1 :=
      sq_eq_one_iff.mp (congrArg (fun x : Circle ↦ (x : ℂ)) hz2)
    have hre1 : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 :=
      hzpm.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    have hirr : Irrational (Real.sqrt 5) := (by decide : Nat.Prime 5).irrational_sqrt
    rcases hre1 with hr | hr <;> rcases h5 with h | h | h | h
    · exact hirr ⟨3, by push_cast; linarith⟩
    · exact hirr ⟨-5, by push_cast; linarith⟩
    · exact hirr ⟨5, by push_cast; linarith⟩
    · exact hirr ⟨-3, by push_cast; linarith⟩
    · exact hirr ⟨-5, by push_cast; linarith⟩
    · exact hirr ⟨3, by push_cast; linarith⟩
    · exact hirr ⟨-3, by push_cast; linarith⟩
    · exact hirr ⟨5, by push_cast; linarith⟩

/-! ### 2. Generic Direct-Product Construction `(C_{2m}, C_{2m}; R, R) ≅ R × C_m` -/

/-- Direct-product subgroup `(C_{2m}, C_{2m}; R, R) = Φ(C_{2m} × R) ≤ U(2)`. -/
noncomputable def u2ProdSubgroup (m : ℕ) (R : Subgroup SU2) :
    Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  ((circleCyclic (2 * m)).prod R).map u2CoverHom

instance instFiniteU2ProdSubgroup (m : ℕ) (R : Subgroup SU2) [Finite R] :
    Finite (u2ProdSubgroup m R) := by
  have _ : Finite ((circleCyclic (2 * m)).prod R) :=
    Finite.of_equiv (circleCyclic (2 * m) × R)
      { toFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        invFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact Finite.of_surjective _ (u2CoverHom.subgroupMap_surjective _)

theorem mem_u2ProdSubgroup_iff (m : ℕ) (R : Subgroup SU2) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    g ∈ u2ProdSubgroup m R ↔ ∃ z ∈ circleCyclic (2 * m), ∃ r ∈ R, u2CoverHom (z, r) = g := by
  simp only [u2ProdSubgroup, Subgroup.mem_map, Subgroup.mem_prod]
  constructor
  · rintro ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩; exact ⟨z, hz, r, hr, rfl⟩
  · rintro ⟨z, hz, r, hr, rfl⟩; exact ⟨(z, r), ⟨hz, hr⟩, rfl⟩

/-- Explicit isomorphism `R × C_m ≃* u2ProdSubgroup m R` when `0 < m`, `Odd m`, and `-I ∈ R`. -/
noncomputable def u2ProdSubgroup_mulEquiv (m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (R : Subgroup SU2) (hneg : Matrix.su2NegOne ∈ R) :
    R × Multiplicative (ZMod m) ≃* u2ProdSubgroup m R := by
  have : NeZero m := ⟨hm.ne'⟩
  have hcm_le : circleCyclic m ≤ circleCyclic (2 * m) :=
    circleCyclic_dvd_le (by omega) ⟨2, by ring⟩
  let φ : R × Multiplicative (ZMod m) →* u2ProdSubgroup m R :=
    { toFun := fun (r, k) ↦
        ⟨u2CoverHom (circleGen m ^ k.toAdd.val, r.1),
          (mem_u2ProdSubgroup_iff m R _).mpr
            ⟨circleGen m ^ k.toAdd.val,
              hcm_le (by rw [circleCyclic_def]
                         exact Subgroup.npow_mem_zpowers _ _), r.1, r.2, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun (r₁, k₁) (r₂, k₂) ↦ Subtype.ext (by
        have hpow : circleGen m ^ (k₁.toAdd + k₂.toAdd).val =
            circleGen m ^ k₁.toAdd.val * circleGen m ^ k₂.toAdd.val := by
          have hmod (a : ℕ) : circleGen m ^ a = circleGen m ^ (a % m) := by
            conv_lhs => rw [← Nat.mod_add_div a m, pow_add, pow_mul, circleGen_pow_self,
              one_pow, mul_one]
          rw [← pow_add, hmod (k₁.toAdd.val + k₂.toAdd.val), ZMod.val_add, ← hmod]
        simp only [toAdd_mul, Subgroup.coe_mul, hpow, ← Prod.mk_mul_mk, map_mul]) }
  refine MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).mpr fun (r, k) h1 ↦ ?_, fun g ↦ ?_⟩
  · have hu : u2CoverHom (circleGen m ^ k.toAdd.val, r.1) = 1 := congrArg Subtype.val h1
    rcases (mem_ker_u2CoverHom _).mp hu with ⟨hz1, hr1⟩ | ⟨hzm1, _⟩
    · have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hz1
      rw [orderOf_circleGen hm] at hdvd
      have hk0 : k.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd k.toAdd.val_lt
      exact Prod.ext (Subtype.ext hr1) (toAdd.injective (ZMod.val_injective m (by simpa using hk0)))
    · exfalso
      have hm1 : (-1 : Circle) ^ m = 1 := by
        have hp := congrArg (· ^ m) hzm1.symm
        rwa [← pow_mul, mul_comm k.toAdd.val m, pow_mul, circleGen_pow_self, one_pow] at hp
      rw [hodd.neg_one_pow] at hm1
      exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hm1) (by norm_num)
  · obtain ⟨z, hz, r, hr, hgr⟩ := (mem_u2ProdSubgroup_iff m R g.1).mp g.2
    rw [circleCyclic_def, Subgroup.mem_zpowers_iff] at hz
    rcases hz with ⟨a, rfl⟩
    have hpow2m (x : ℤ) : circleGen (2 * m) ^ x = circleGen (2 * m) ^ (x % (2 * m : ℤ)).toNat := by
      have hx0 : 0 ≤ x % (2 * m : ℤ) := Int.emod_nonneg x (by omega)
      have hdiv : ((2 * m : ℕ) : ℤ) * (x / (2 * m : ℤ)) + ((x % (2 * m : ℤ)).toNat : ℤ) = x := by
        rw [Int.toNat_of_nonneg hx0]; push_cast; linarith [Int.emod_add_mul_ediv x (2 * m)]
      conv_lhs => rw [← hdiv]
      rw [zpow_add, zpow_mul, zpow_natCast, circleGen_pow_self, one_zpow, one_mul, zpow_natCast]
    set b := (a % (2 * m : ℤ)).toNat
    rcases Nat.even_or_odd' b with ⟨c, hb | hb⟩
    · refine ⟨(⟨r, hr⟩, ofAdd (c : ZMod m)), Subtype.ext ?_⟩
      dsimp [φ]; rw [← hgr]; congr 1; refine Prod.ext ?_ rfl
      have hc : circleGen m ^ ((c : ZMod m).val) = circleGen (2 * m) ^ b := by
        have hmod : circleGen m ^ (c % m) = circleGen m ^ c := by
          conv_rhs => rw [← Nat.mod_add_div c m, pow_add, pow_mul, circleGen_pow_self, one_pow,
            mul_one]
        rw [ZMod.val_natCast, hmod, hb, pow_mul, circleGen_pow_mul (by omega : 0 < 2)]
      rw [hc, ← hpow2m]
    · have ha_eq : circleGen (2 * m) ^ a = (-1 : Circle) * circleGen (2 * m) ^ (2 * c + 1 + m) := by
        have hm2 : circleGen (2 * m) ^ m * circleGen (2 * m) ^ m = 1 := by
          rw [circleGen_two_mul_pow_half hm]; simp
        rw [hpow2m, show (a % (2 * m : ℤ)).toNat = b from rfl, hb]
        rw [pow_add (circleGen (2 * m)) (2 * c + 1) m, ← circleGen_two_mul_pow_half hm]
        rw [mul_left_comm (circleGen (2 * m) ^ m), hm2, mul_one]
      have hsub : ∃ d : ℕ, 2 * c + 1 + m = 2 * d := by
        rcases hodd with ⟨t, rfl⟩; exact ⟨c + t + 1, by ring⟩
      rcases hsub with ⟨d, hd⟩
      refine ⟨(⟨Matrix.su2NegOne * r, mul_mem hneg hr⟩, ofAdd (d : ZMod m)), Subtype.ext ?_⟩
      dsimp [φ]; rw [← hgr]
      have hd_eq : circleGen m ^ ((d : ZMod m).val) = (-1 : Circle) * circleGen (2 * m) ^ a := by
        have hmod : circleGen m ^ (d % m) = circleGen m ^ d := by
          conv_rhs => rw [← Nat.mod_add_div d m, pow_add, pow_mul, circleGen_pow_self, one_pow,
            mul_one]
        rw [ZMod.val_natCast, hmod, ← circleGen_pow_mul (by omega : 0 < 2), ← pow_mul,
          ← hd, ha_eq, ← mul_assoc,
          show (-1 : Circle) * (-1 : Circle) = 1 from by simp, one_mul]
      rw [hd_eq, show ((-1 : Circle) * circleGen (2 * m) ^ a, Matrix.su2NegOne * r) =
          ((-1 : Circle), Matrix.su2NegOne) * (circleGen (2 * m) ^ a, r) from rfl, map_mul,
        show u2CoverHom (-1, Matrix.su2NegOne) = 1 from
          (mem_ker_u2CoverHom _).mpr (.inr ⟨rfl, rfl⟩), one_mul]

theorem coe_u2ProdSubgroup_mulEquiv_apply (m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (R : Subgroup SU2) (hneg : Matrix.su2NegOne ∈ R) (r : R) (k : Multiplicative (ZMod m)) :
    ((u2ProdSubgroup_mulEquiv m hm hodd R hneg (r, k) : u2ProdSubgroup m R) :
        Matrix.unitaryGroup (Fin 2) ℂ) =
      u2CoverHom (circleGen m ^ k.toAdd.val, r.1) := by rfl

theorem natCard_u2ProdSubgroup (m : ℕ) (hm : 0 < m) (hodd : Odd m) (R : Subgroup SU2)
    (hneg : Matrix.su2NegOne ∈ R) : Nat.card (u2ProdSubgroup m R) = Nat.card R * m := by
  rw [← Nat.card_congr (u2ProdSubgroup_mulEquiv m hm hodd R hneg).toEquiv, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem u2ProdSubgroup_eq_u2FromGoursat (m : ℕ) (R : Subgroup SU2) :
    u2ProdSubgroup m R =
      u2FromGoursat (L := circleCyclic (2 * m)) (L_K := ⊤) (R := R) (R_K := ⊤)
        { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1,
          left_inv := fun x ↦ by
            obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
            symm; exact (QuotientGroup.eq_one_iff _).mpr trivial
          right_inv := fun y ↦ by
            obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
            symm; exact (QuotientGroup.eq_one_iff _).mpr trivial
          map_mul' := fun _ _ ↦ (mul_one 1).symm } := by
  ext g
  rw [mem_u2ProdSubgroup_iff, mem_u2FromGoursat_iff]
  constructor
  · rintro ⟨z, hz, r, hr, rfl⟩
    exact ⟨⟨z, hz⟩, ⟨r, hr⟩, ((QuotientGroup.eq_one_iff _).mpr trivial).symm, rfl⟩
  · rintro ⟨z, r, _, rfl⟩; exact ⟨z.1, z.2, r.1, r.2, rfl⟩

/-- Exact cardinality formula `2 * |u2FromGoursat ϕ| = |L| * |R_K|` when `(-1, -I)` lies in
the Goursat subdirect subgroup. -/
theorem natCard_u2FromGoursat {L : Subgroup Circle} {L_K : Subgroup L} [L_K.Normal]
    {R : Subgroup SU2} {R_K : Subgroup R} [R_K.Normal] (ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K))
    [Finite L] [Finite R] (hnegL : (-1 : Circle) ∈ L) (hnegR : Matrix.su2NegOne ∈ R)
    (hpair : ϕ (QuotientGroup.mk ⟨-1, hnegL⟩) = QuotientGroup.mk ⟨Matrix.su2NegOne, hnegR⟩) :
    2 * Nat.card (u2FromGoursat ϕ) = Nat.card L * Nat.card R_K := by
  classical
  let G_sub := QuotientGroup.goursatSubgroup L_K R_K ϕ
  have _ : Finite G_sub := inferInstance
  let fst : G_sub →* L :=
    { toFun := fun p ↦ p.1.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hsurj_fst : Function.Surjective fst := fun z ↦ by
    obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (ϕ (QuotientGroup.mk z))
    exact ⟨⟨(z, r), QuotientGroup.mem_goursatSubgroup_iff.mpr hr.symm⟩, rfl⟩
  have hker_fst : fst.ker ≃* R_K :=
    { toFun := fun ⟨⟨⟨z, r⟩, hmem⟩, hker⟩ ↦ ⟨r, by
        have hz1 : z = 1 := hker
        have hϕ := QuotientGroup.mem_goursatSubgroup_iff.mp hmem
        rw [hz1, QuotientGroup.mk_one, map_one] at hϕ
        exact (QuotientGroup.eq_one_iff _).mp hϕ.symm⟩
      invFun := fun ⟨r, hr⟩ ↦ ⟨⟨(1, r), QuotientGroup.mem_goursatSubgroup_iff.mpr (by
        rw [QuotientGroup.mk_one, map_one, (QuotientGroup.eq_one_iff _).mpr hr])⟩, rfl⟩
      left_inv := fun ⟨⟨⟨z, r⟩, _⟩, hker⟩ ↦ by
        have hz1 : z = 1 := hker; subst hz1; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcard_G : Nat.card G_sub = Nat.card L * Nat.card R_K := by
    have hq := QuotientGroup.quotientKerEquivOfSurjective fst hsurj_fst
    have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup fst.ker
    rwa [Nat.card_congr hq.toEquiv, Nat.card_congr hker_fst.toEquiv] at hc
  let emb : L × R →* Circle × SU2 := L.subtype.prodMap R.subtype
  have hemb_inj : Function.Injective emb :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))
  let S := G_sub.map emb
  have hcard_S : Nat.card S = Nat.card G_sub :=
    Nat.card_congr (Subgroup.equivMapOfInjective G_sub emb hemb_inj).symm.toEquiv
  let _ : Finite S :=
    Finite.of_equiv G_sub (Subgroup.equivMapOfInjective G_sub emb hemb_inj).toEquiv
  let ψ : S →* u2FromGoursat ϕ :=
    { toFun := fun x ↦ ⟨u2CoverHom x.1, by
        rcases x.2 with ⟨⟨z, r⟩, hmem, hxz⟩
        refine (mem_u2FromGoursat_iff ϕ _).mpr
          ⟨z, r, QuotientGroup.mem_goursatSubgroup_iff.mp hmem, ?_⟩
        rw [← hxz]; rfl⟩
      map_one' := Subtype.ext (map_one u2CoverHom)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul u2CoverHom _ _) }
  have hsurj_ψ : Function.Surjective ψ := fun ⟨u, hu⟩ ↦ by
    rcases (mem_u2FromGoursat_iff ϕ _).mp hu with ⟨z, r, hmem, rfl⟩
    exact ⟨⟨emb (z, r), ⟨(z, r), QuotientGroup.mem_goursatSubgroup_iff.mpr hmem, rfl⟩⟩, rfl⟩
  have hker_neg : ((-1 : Circle), Matrix.su2NegOne) ∈ S :=
    ⟨(⟨-1, hnegL⟩, ⟨Matrix.su2NegOne, hnegR⟩),
      QuotientGroup.mem_goursatSubgroup_iff.mpr hpair, rfl⟩
  let k0 : ψ.ker := ⟨1, ψ.ker.one_mem⟩
  let k1 : ψ.ker := ⟨⟨((-1 : Circle), Matrix.su2NegOne), hker_neg⟩,
    MonoidHom.mem_ker.mpr (Subtype.ext ((mem_ker_u2CoverHom _).mpr (.inr ⟨rfl, rfl⟩)))⟩
  have hker_equiv : ψ.ker ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1.1.1 = 1 then 0 else 1
      invFun := fun i ↦ if i = 0 then k0 else k1
      left_inv := fun ⟨⟨p, hpS⟩, hker⟩ ↦ by
        have hker' : p ∈ u2CoverHom.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val
          (MonoidHom.mem_ker.mp hker))
        rcases (mem_ker_u2CoverHom p).mp hker' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp; simp only [h1, ↓reduceIte]
          exact Subtype.ext (Subtype.ext (Prod.ext h1.symm h2.symm))
        · have hne : p.1 ≠ 1 := fun hc ↦ absurd (h1.symm.trans hc) (by
            intro hc2; exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hc2) (by norm_num))
          dsimp; simp only [hne, ↓reduceIte]
          exact Subtype.ext (Subtype.ext (Prod.ext h1.symm h2.symm))
      right_inv := fun i ↦ by
        fin_cases i
        · simp [k0]
        · dsimp [k1]
          split_ifs with h
          · exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) h) (by norm_num)
          · rfl }
  have hcard_ker : Nat.card ψ.ker = 2 := by rw [Nat.card_congr hker_equiv, Nat.card_fin]
  have hq := QuotientGroup.quotientKerEquivOfSurjective ψ hsurj_ψ
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  rw [Nat.card_congr hq.toEquiv, hcard_ker, hcard_S, hcard_G] at hc
  linarith [hc]

/-! ### 3. Direct-Product Families: `BD_{2q} × C_m`, `BT × C_m`, `BO × C_m`, `BI × C_m` -/

/-- Direct-product dihedral small subgroup `D_{n, q} = BD_{2q} × C_m ≤ U(2)` (`2 ≤ q`, `m` odd,
`Coprime m (2*q)`). -/
noncomputable def smallDihedralProdU2 (q m : ℕ) [NeZero q] :
    Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  u2ProdSubgroup m (TauCeti.SU2.binaryDihedralSubgroup q)

theorem smallDihedralProdU2_def (q m : ℕ) [NeZero q] :
    smallDihedralProdU2 q m = u2ProdSubgroup m (TauCeti.SU2.binaryDihedralSubgroup q) := by rfl

/-- Direct-product tetrahedral small subgroup `T_m = BT × C_m ≤ U(2)` (`Coprime m 6`). -/
noncomputable def smallTetrahedralProdU2 (m : ℕ) : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  u2ProdSubgroup m (Quaternion.binaryTetrahedralSubgroup.map
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom)

theorem smallTetrahedralProdU2_def (m : ℕ) :
    smallTetrahedralProdU2 m = u2ProdSubgroup m (Quaternion.binaryTetrahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) := by rfl

/-- Octahedral small subgroup `O_m = BO × C_m ≤ U(2)` (`Coprime m 6`). -/
noncomputable def smallOctahedralU2 (m : ℕ) : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  u2ProdSubgroup m (Quaternion.binaryOctahedralSubgroup.map
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom)

theorem smallOctahedralU2_def (m : ℕ) :
    smallOctahedralU2 m = u2ProdSubgroup m (Quaternion.binaryOctahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) := by rfl

/-- Icosahedral small subgroup `I_m = BI × C_m ≤ U(2)` (`Coprime m 30`). -/
noncomputable def smallIcosahedralU2 (m : ℕ) : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  u2ProdSubgroup m (Quaternion.binaryIcosahedralSubgroup.map
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom)

theorem smallIcosahedralU2_def (m : ℕ) :
    smallIcosahedralU2 m = u2ProdSubgroup m (Quaternion.binaryIcosahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) := by rfl

theorem su2NegOne_mem_binaryDihedral (q : ℕ) [NeZero q] :
    Matrix.su2NegOne ∈ TauCeti.SU2.binaryDihedralSubgroup q := by
  rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q]
  refine ⟨-1, Quaternion.neg_one_mem_binaryDihedralUnitarySubgroup q, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.toComplexMatrix_apply,
      Matrix.coe_su2NegOne, Unitary.coe_neg, OneMemClass.coe_one]

theorem su2NegOne_mem_quat_map {Γ : Subgroup (unitary ℍ[ℝ])}
    (hneg : (-1 : unitary ℍ[ℝ]) ∈ Γ) :
    Matrix.su2NegOne ∈ Γ.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by
  refine ⟨-1, hneg, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.toComplexMatrix_apply,
      Matrix.coe_su2NegOne, Unitary.coe_neg, OneMemClass.coe_one]

theorem smallDihedralProdU2_card_and_equiv (q m : ℕ) [NeZero q] (hcop : Nat.Coprime m (2 * q)) :
    Nat.card (smallDihedralProdU2 q m) = 4 * q * m ∧
    Nonempty (QuaternionGroup q × Multiplicative (ZMod m) ≃* smallDihedralProdU2 q m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨q, rfl⟩
  have hm : 0 < m := hodd.pos
  refine ⟨?_, ⟨(MulEquiv.prodCongr (TauCeti.SU2.binaryDihedralEquiv q) (.refl _)).trans
    (u2ProdSubgroup_mulEquiv m hm hodd _ (su2NegOne_mem_binaryDihedral q))⟩⟩
  rw [smallDihedralProdU2, natCard_u2ProdSubgroup m hm hodd _ (su2NegOne_mem_binaryDihedral q),
    TauCeti.SU2.natCard_binaryDihedralSubgroup]

theorem smallTetrahedralProdU2_card_and_equiv (m : ℕ) (hcop : Nat.Coprime m 6) :
    Nat.card (smallTetrahedralProdU2 m) = 24 * m ∧
    Nonempty (Quaternion.binaryTetrahedralSubgroup × Multiplicative (ZMod m) ≃*
      smallTetrahedralProdU2 m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have hm : 0 < m := hodd.pos
  let eBT := Subgroup.equivMapOfInjective Quaternion.binaryTetrahedralSubgroup
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
    Quaternion.unitaryEquivSpecialUnitaryGroup.injective
  have _ : Finite (Quaternion.binaryTetrahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) :=
    Finite.of_equiv _ eBT.toEquiv
  refine ⟨?_, ⟨(MulEquiv.prodCongr eBT (.refl _)).trans
    (u2ProdSubgroup_mulEquiv m hm hodd _
      (su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryTetrahedralSubgroup))⟩⟩
  rw [smallTetrahedralProdU2,
    natCard_u2ProdSubgroup m hm hodd _
      (su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryTetrahedralSubgroup),
    ← Nat.card_congr eBT.toEquiv, Quaternion.natCard_binaryTetrahedralSubgroup]

theorem smallOctahedralU2_card_and_equiv (m : ℕ) (hcop : Nat.Coprime m 6) :
    Nat.card (smallOctahedralU2 m) = 48 * m ∧
    Nonempty (Quaternion.binaryOctahedralSubgroup × Multiplicative (ZMod m) ≃*
      smallOctahedralU2 m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have hm : 0 < m := hodd.pos
  let eBO := Subgroup.equivMapOfInjective Quaternion.binaryOctahedralSubgroup
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
    Quaternion.unitaryEquivSpecialUnitaryGroup.injective
  have _ : Finite (Quaternion.binaryOctahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) :=
    Finite.of_equiv _ eBO.toEquiv
  refine ⟨?_, ⟨(MulEquiv.prodCongr eBO (.refl _)).trans
    (u2ProdSubgroup_mulEquiv m hm hodd _
      (su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryOctahedralSubgroup))⟩⟩
  rw [smallOctahedralU2,
    natCard_u2ProdSubgroup m hm hodd _
      (su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryOctahedralSubgroup),
    ← Nat.card_congr eBO.toEquiv, Quaternion.natCard_binaryOctahedralSubgroup]

theorem smallIcosahedralU2_card_and_equiv (m : ℕ) (hcop : Nat.Coprime m 30) :
    Nat.card (smallIcosahedralU2 m) = 120 * m ∧
    Nonempty (Quaternion.binaryIcosahedralSubgroup × Multiplicative (ZMod m) ≃*
      smallIcosahedralU2 m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨15, rfl⟩
  have hm : 0 < m := hodd.pos
  let eBI := Subgroup.equivMapOfInjective Quaternion.binaryIcosahedralSubgroup
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
    Quaternion.unitaryEquivSpecialUnitaryGroup.injective
  have _ : Finite (Quaternion.binaryIcosahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) :=
    Finite.of_equiv _ eBI.toEquiv
  refine ⟨?_, ⟨(MulEquiv.prodCongr eBI (.refl _)).trans
    (u2ProdSubgroup_mulEquiv m hm hodd _
      (su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryIcosahedralSubgroup))⟩⟩
  rw [smallIcosahedralU2,
    natCard_u2ProdSubgroup m hm hodd _
      (su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryIcosahedralSubgroup),
    ← Nat.card_congr eBI.toEquiv, Quaternion.natCard_binaryIcosahedralSubgroup]

private lemma unitary_quat_eq_one_of_re {q : unitary ℍ[ℝ]} (hre : (q : ℍ[ℝ]).re = 1) : q = 1 := by
  have hns : (q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 +
      (q : ℍ[ℝ]).imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def'] using (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2
  have hi : (q : ℍ[ℝ]).imI = 0 := by nlinarith
  have hj : (q : ℍ[ℝ]).imJ = 0 := by nlinarith
  have hk : (q : ℍ[ℝ]).imK = 0 := by nlinarith
  exact Subtype.ext (by ext <;> simp [hre, hi, hj, hk])

private lemma unitary_quat_eq_neg_one_of_re {q : unitary ℍ[ℝ]} (hre : (q : ℍ[ℝ]).re = -1) :
    q = -1 := by
  have hns : (q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 +
      (q : ℍ[ℝ]).imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def'] using (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2
  have hi : (q : ℍ[ℝ]).imI = 0 := by nlinarith
  have hj : (q : ℍ[ℝ]).imJ = 0 := by nlinarith
  have hk : (q : ℍ[ℝ]).imK = 0 := by nlinarith
  exact Subtype.ext (by ext <;> simp [Unitary.coe_neg, hre, hi, hj, hk])

private lemma binaryDihedral_re_of_xa {q : ℕ} [NeZero q] (i : ZMod (2 * q)) :
    ((Quaternion.binaryDihedralUnitaryEquiv q (.xa i) : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := by
  have htr := congrArg Matrix.trace (show Quaternion.toComplexMatrix
      ((Quaternion.binaryDihedralUnitaryEquiv q (.xa i) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      (TauCeti.SU2.binaryDihedralHom q (.xa i) : Mat2) by
    rw [← Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
      Quaternion.coe_binaryDihedralUnitaryEquiv_apply])
  rw [Quaternion.trace_toComplexMatrix, TauCeti.SU2.binaryDihedralHom_xa, Submonoid.coe_mul,
    TauCeti.SU2.coe_weylElement_inv, TauCeti.SU2.coe_torusHom,
    show (!![(0 : ℂ), 1; -1, 0] * TauCeti.SU2.torusMatrix (ZMod.toCircle i)).trace = 0 by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero]] at htr
  have hre := congrArg Complex.re htr
  rw [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

theorem isSmallU2_smallDihedralProdU2 (q m : ℕ) [NeZero q] (hcop : Nat.Coprime m (2 * q)) :
    IsSmallU2 (smallDihedralProdU2 q m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨q, rfl⟩
  have hcop_q : Nat.Coprime m q := coprime_of_coprime_dvd hcop ⟨2, by ring⟩
  rw [isSmallU2_iff]; intro g hg hne hdet
  rcases (mem_u2ProdSubgroup_iff m _ g).mp hg with ⟨z, hz, r, hr, rfl⟩
  let rq : QuaternionGroup q := (TauCeti.SU2.binaryDihedralEquiv q).symm ⟨r, hr⟩
  have hr_eq : r = TauCeti.SU2.binaryDihedralHom q rq := by
    have he := congrArg (fun x : TauCeti.SU2.binaryDihedralSubgroup q ↦ (x.1 : SU2))
      ((TauCeti.SU2.binaryDihedralEquiv q).apply_symm_apply ⟨r, hr⟩)
    rw [TauCeti.SU2.coe_binaryDihedralEquiv] at he
    exact he.symm
  rcases rq with i | i
  · rw [coe_u2CoverHom, hr_eq, TauCeti.SU2.binaryDihedralHom_a, TauCeti.SU2.coe_torusHom] at hdet
    let u : ℂ := (ZMod.toCircle i : ℂ)
    have hdiag : ((z : ℂ) • TauCeti.SU2.torusMatrix (ZMod.toCircle i) - 1).det =
        ((z : ℂ) * u - 1) * ((z : ℂ) * u⁻¹ - 1) := by
      have hsub : (z : ℂ) • TauCeti.SU2.torusMatrix (ZMod.toCircle i) - 1 =
          Matrix.diagonal ![(z : ℂ) * u - 1, (z : ℂ) * u⁻¹ - 1] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [u, TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_one_one,
            TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero]
      rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [hdiag, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hdet
    have hu2q : ZMod.toCircle i ^ (2 * q) = 1 := by
      refine mem_circleCyclic_pow_eq_one (n := 2 * q) ?_
      have hcirc : ZMod.toCircle i = circleGen (2 * q) ^ i.val := by
        have hval := ZMod.toCircle_natCast (N := 2 * q) i.val
        rw [ZMod.natCast_zmod_val] at hval
        apply Subtype.ext
        rw [hval, circleGen_pow_nat, Circle.coe_exp]; congr 1; push_cast; ring
      rw [hcirc, circleCyclic_def]; exact Subgroup.npow_mem_zpowers _ i.val
    have hz2q : z ^ (2 * q) = 1 := by
      rcases hdet with hzu | hzu
      · have : z = (ZMod.toCircle i)⁻¹ := Subtype.ext (eq_inv_of_mul_eq_one_left hzu)
        rw [this, inv_pow, hu2q, inv_one]
      · have : z = ZMod.toCircle i := Subtype.ext <| by
          have hz0 := (ZMod.toCircle i).coe_ne_zero
          simpa [u, mul_assoc, inv_mul_cancel₀ hz0] using congrArg (· * u) hzu
        rw [this, hu2q]
    have hz2m : z ^ (2 * m) = 1 := mem_circleCyclic_pow_eq_one hz
    have hgcd : Nat.gcd (2 * m) (2 * q) = 2 := by
      rw [Nat.gcd_mul_left, hcop_q.gcd_eq_one, mul_one]
    have hz2 : z ^ 2 = 1 := by simpa [hgcd] using circle_pow_eq_one_of_pow_mul_gcd hz2m hz2q
    have hzpm : z = 1 ∨ z = -1 := by
      rcases sq_eq_one_iff.mp (congrArg (fun x : Circle ↦ (x : ℂ)) hz2) with h1 | hm1
      exacts [.inl (Subtype.ext h1), .inr (Subtype.ext hm1)]
    have hzu : (ZMod.toCircle i : ℂ) = (z : ℂ) := by
      rcases hdet with h | h
      · have hz_inv : (z : ℂ)⁻¹ = u := (eq_inv_of_mul_eq_one_right h).symm
        have hz_eq : (z : ℂ)⁻¹ = (z : ℂ) := by rcases hzpm with rfl | rfl <;> simp
        exact hz_inv.symm.trans hz_eq
      · have hz0 := (ZMod.toCircle i).coe_ne_zero
        calc (ZMod.toCircle i : ℂ) = 1 * u := (one_mul u).symm
          _ = ((z : ℂ) * u⁻¹) * u := by rw [h]
          _ = (z : ℂ) := by dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
    have hrmat : (r : Mat2) = (z : ℂ) • (1 : Mat2) := by
      rw [hr_eq, TauCeti.SU2.binaryDihedralHom_a, TauCeti.SU2.coe_torusHom]
      have hzi : (z : ℂ)⁻¹ = (z : ℂ) := by rcases hzpm with rfl | rfl <;> simp
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_one_one,
          TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero, hzu, hzi]
    rcases hzpm with rfl | rfl <;> exact hne (Subtype.ext (by simp [coe_u2CoverHom, hrmat]))
  · let q0 := Quaternion.binaryDihedralUnitaryEquiv q (.xa i)
    have hreq : Quaternion.unitaryEquivSpecialUnitaryGroup q0.1 = r := by
      rw [Quaternion.coe_binaryDihedralUnitaryEquiv_apply, hr_eq]
    have hre0 : ((q0.1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := binaryDihedral_re_of_xa i
    rw [coe_u2CoverHom, ← hreq, det_smul_sub_one_eq_zero_iff, hre0] at hdet
    exact (circle_mem_circleCyclic_re_cases hodd hz).2.2.1 hdet

theorem re_binaryTetrahedral_mem (q : unitary ℍ[ℝ])
    (hq : q ∈ Quaternion.binaryTetrahedralSubgroup) :
    (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 ∨ (q : ℍ[ℝ]).re = 0 ∨
    (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2 := by
  let ind (x : ℝ) : ℕ := by classical exact if x = (q : ℍ[ℝ]).re then 1 else 0
  have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re ind
  have hpos : 0 < ∑ g : Quaternion.binaryTetrahedralSubgroup, ind ((g.1 : ℍ[ℝ]).re) := by
    classical
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨q, hq⟩, Finset.mem_univ _, by simp [ind]⟩
  rw [hsum] at hpos; by_contra hnot; simp only [not_or] at hnot
  obtain ⟨h1, hm1, h0, hh, hnh⟩ := hnot
  have hzero {x : ℝ} (h : (q : ℍ[ℝ]).re ≠ x) : ind x = 0 := by classical simp [ind, h.symm]
  rw [hzero h1, hzero hm1, hzero h0, hzero hh, hzero hnh] at hpos
  simp at hpos

private lemma re_binaryOctahedral_mem (q : unitary ℍ[ℝ])
    (hq : q ∈ Quaternion.binaryOctahedralSubgroup) :
    (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 ∨ (q : ℍ[ℝ]).re = 0 ∨
    (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2 ∨
    (q : ℍ[ℝ]).re = Real.sqrt 2 / 2 ∨ (q : ℍ[ℝ]).re = -Real.sqrt 2 / 2 := by
  let ind (x : ℝ) : ℕ := by classical exact if x = (q : ℍ[ℝ]).re then 1 else 0
  have hsum := Quaternion.sum_binaryOctahedralSubgroup_re ind
  have hpos : 0 < ∑ g : Quaternion.binaryOctahedralSubgroup, ind ((g.1 : ℍ[ℝ]).re) := by
    classical
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨q, hq⟩, Finset.mem_univ _, by simp [ind]⟩
  rw [hsum] at hpos; by_contra hnot; simp only [not_or] at hnot
  obtain ⟨h1, hm1, h0, hh, hnh, hs, hns⟩ := hnot
  have hzero {x : ℝ} (h : (q : ℍ[ℝ]).re ≠ x) : ind x = 0 := by classical simp [ind, h.symm]
  rw [hzero h1, hzero hm1, hzero h0, hzero hh, hzero hnh, hzero hs, hzero hns] at hpos
  simp at hpos

private lemma re_binaryIcosahedral_mem (q : unitary ℍ[ℝ])
    (hq : q ∈ Quaternion.binaryIcosahedralSubgroup) :
    (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 ∨ (q : ℍ[ℝ]).re = 0 ∨
    (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2 ∨
    (q : ℍ[ℝ]).re = (1 + Real.sqrt 5) / 4 ∨ (q : ℍ[ℝ]).re = -((1 + Real.sqrt 5) / 4) ∨
    (q : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 ∨ (q : ℍ[ℝ]).re = -((Real.sqrt 5 - 1) / 4) := by
  let ind (x : ℝ) : ℕ := by classical exact if x = (q : ℍ[ℝ]).re then 1 else 0
  have hsum := Quaternion.sum_binaryIcosahedralSubgroup_re ind
  have hpos : 0 < ∑ g : Quaternion.binaryIcosahedralSubgroup, ind ((g.1 : ℍ[ℝ]).re) := by
    classical
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨q, hq⟩, Finset.mem_univ _, by simp [ind]⟩
  rw [hsum] at hpos; by_contra hnot; simp only [not_or] at hnot
  obtain ⟨h1, hm1, h0, hh, hnh, h5a, h5b, h5c, h5d⟩ := hnot
  have hzero {x : ℝ} (h : (q : ℍ[ℝ]).re ≠ x) : ind x = 0 := by classical simp [ind, h.symm]
  rw [hzero h1, hzero hm1, hzero h0, hzero hh, hzero hnh, hzero h5a, hzero h5b, hzero h5c,
    hzero h5d] at hpos
  simp at hpos

private lemma not_small_pair_of_re_one_or_neg_one {z : Circle} {q : unitary ℍ[ℝ]}
    (hre : (z : ℂ).re = (q : ℍ[ℝ]).re)
    (h1 : (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1) :
    u2CoverHom (z, Quaternion.unitaryEquivSpecialUnitaryGroup q) = 1 := by
  rcases h1 with h1 | hm1
  · have hz1 := circle_eq_one_of_re_eq_one (hre.trans h1)
    have hq1 := unitary_quat_eq_one_of_re h1
    simp [hz1, hq1]
  · have hzm1 := circle_eq_neg_one_of_re_eq_neg_one (hre.trans hm1)
    have hqm1 := unitary_quat_eq_neg_one_of_re hm1
    apply Subtype.ext
    rw [hzm1, hqm1, coe_u2CoverHom, Circle.coe_neg, Circle.coe_one, neg_one_smul,
      Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Unitary.coe_neg, OneMemClass.coe_one,
      map_neg, map_one, neg_neg, OneMemClass.coe_one]

private lemma isSmallU2_u2ProdSubgroup_of_quat (m : ℕ)
    (H : Subgroup (unitary ℍ[ℝ]))
    (hH : ∀ (z : Circle) (q : unitary ℍ[ℝ]), z ∈ circleCyclic (2 * m) → q ∈ H →
      ((z : ℂ).re = (q : ℍ[ℝ]).re) →
      u2CoverHom (z, Quaternion.unitaryEquivSpecialUnitaryGroup q) = 1) :
    IsSmallU2
      (u2ProdSubgroup m (H.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom)) := by
  rw [isSmallU2_iff]; intro g hg hne hdet
  rcases (mem_u2ProdSubgroup_iff m _ g).mp hg with ⟨z, hz, _, ⟨q, hq, rfl⟩, rfl⟩
  dsimp only [MulEquiv.coe_toMonoidHom] at hdet
  rw [coe_u2CoverHom, det_smul_sub_one_eq_zero_iff] at hdet
  exact hne (hH z q hz hq hdet)

theorem isSmallU2_smallTetrahedralProdU2 (m : ℕ) (hcop : Nat.Coprime m 6) :
    IsSmallU2 (smallTetrahedralProdU2 m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have hn3 : ¬ 3 ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
      (coprime_of_coprime_dvd hcop ⟨2, rfl⟩).symm
  refine isSmallU2_u2ProdSubgroup_of_quat m _ fun z q hz hq hdet ↦ ?_
  have hrc := circle_mem_circleCyclic_re_cases hodd hz
  rcases re_binaryTetrahedral_mem q hq with h1 | hm1 | h0 | hh | hnh
  · exact not_small_pair_of_re_one_or_neg_one hdet (.inl h1)
  · exact not_small_pair_of_re_one_or_neg_one hdet (.inr hm1)
  · exact (hrc.2.2.1 (hdet.trans h0)).elim
  · exact (hn3 (hrc.2.2.2.1 (.inl (hdet.trans hh)))).elim
  · exact (hn3 (hrc.2.2.2.1 (.inr (hdet.trans hnh)))).elim

theorem isSmallU2_smallOctahedralU2 (m : ℕ) (hcop : Nat.Coprime m 6) :
    IsSmallU2 (smallOctahedralU2 m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have hn3 : ¬ 3 ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
      (coprime_of_coprime_dvd hcop ⟨2, rfl⟩).symm
  refine isSmallU2_u2ProdSubgroup_of_quat m _ fun z q hz hq hdet ↦ ?_
  have hrc := circle_mem_circleCyclic_re_cases hodd hz
  rcases re_binaryOctahedral_mem q hq with h1 | hm1 | h0 | hh | hnh | hs2 | hns2
  · exact not_small_pair_of_re_one_or_neg_one hdet (.inl h1)
  · exact not_small_pair_of_re_one_or_neg_one hdet (.inr hm1)
  · exact (hrc.2.2.1 (hdet.trans h0)).elim
  · exact (hn3 (hrc.2.2.2.1 (.inl (hdet.trans hh)))).elim
  · exact (hn3 (hrc.2.2.2.1 (.inr (hdet.trans hnh)))).elim
  · exact (hrc.2.2.2.2.1 (.inl (hdet.trans hs2))).elim
  · exact (hrc.2.2.2.2.1 (.inr (hdet.trans hns2))).elim

theorem isSmallU2_smallIcosahedralU2 (m : ℕ) (hcop : Nat.Coprime m 30) :
    IsSmallU2 (smallIcosahedralU2 m) := by
  have hodd : Odd m := odd_of_coprime_even hcop ⟨15, rfl⟩
  have hn3 : ¬ 3 ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
      (coprime_of_coprime_dvd hcop ⟨10, rfl⟩).symm
  have hn5 : ¬ 5 ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mp
      (coprime_of_coprime_dvd hcop ⟨6, rfl⟩).symm
  refine isSmallU2_u2ProdSubgroup_of_quat m _ fun z q hz hq hdet ↦ ?_
  have hrc := circle_mem_circleCyclic_re_cases hodd hz
  rcases re_binaryIcosahedral_mem q hq with
    h1 | hm1 | h0 | hh | hnh | h5a | h5b | h5c | h5d
  · exact not_small_pair_of_re_one_or_neg_one hdet (.inl h1)
  · exact not_small_pair_of_re_one_or_neg_one hdet (.inr hm1)
  · exact (hrc.2.2.1 (hdet.trans h0)).elim
  · exact (hn3 (hrc.2.2.2.1 (.inl (hdet.trans hh)))).elim
  · exact (hn3 (hrc.2.2.2.1 (.inr (hdet.trans hnh)))).elim
  · exact (hn5 (hrc.2.2.2.2.2 (.inl (hdet.trans h5a)))).elim
  · exact (hn5 (hrc.2.2.2.2.2 (.inr (.inl (hdet.trans h5b))))).elim
  · exact (hn5 (hrc.2.2.2.2.2 (.inr (.inr (.inl (hdet.trans h5c)))))).elim
  · exact (hn5 (hrc.2.2.2.2.2 (.inr (.inr (.inr (hdet.trans h5d)))))).elim

end Papers.arxiv_2507_23171

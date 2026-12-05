module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptively Secure Distributed
   Broadcast Encryption with Linear-Size Public Parameters", arXiv:2505.17527,
   https://arxiv.org/abs/2505.17527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composite-Order Bilinear Groups and Subgroup Decision Assumptions

This module formalizes Section 2.2 ("Bilinear Groups of Composite Order") and Section 2.3
("Complexity Assumptions") of Kwangsu Lee, *Adaptively Secure Distributed Broadcast Encryption
with Linear-Size Public Parameters* (`arXiv:2505.17527`, `main.tex:326-382`).

## Main definitions

* `Papers.arxiv_2505_17527.CompositeBilinearGroup`: a finite bilinear group `(G, GT, e)` of
  composite order `N = p₁ * p₂ * p₃` for pairwise distinct primes `p₁, p₂, p₃`, equipped with
  subgroup generators `g₁, g₂, g₃` of orders `p₁, p₂, p₃` and a non-degenerate bilinear pairing
  `e : G →* (G →* GT)`.
* `Papers.arxiv_2505_17527.CompositeBilinearGroup.crtEquiv`: the Chinese Remainder Theorem ring
  isomorphism `ZMod N ≃+* ZMod p₁ × ZMod p₂ × ZMod p₃`.
* `Papers.arxiv_2505_17527.SDInstance`, `Papers.arxiv_2505_17527.sdGame0`,
  `Papers.arxiv_2505_17527.sdGame1`, `Papers.arxiv_2505_17527.sdAdvantage`: the Subgroup
  Decision (SD) assumption (`main.tex:354-367`).
* `Papers.arxiv_2505_17527.GSDInstance`, `Papers.arxiv_2505_17527.gsdGame0`,
  `Papers.arxiv_2505_17527.gsdGame1`, `Papers.arxiv_2505_17527.gsdAdvantage`: the General
  Subgroup Decision (GSD) assumption (`main.tex:369-382`).
* `Papers.arxiv_2505_17527.zmodBilinearGroup`: concrete non-degenerate construction of a
  `CompositeBilinearGroup` for any triple of pairwise distinct primes `p₁, p₂, p₃`.

## Main results

* `Papers.arxiv_2505_17527.CompositeBilinearGroup.pairing_orthogonal_p₁_p₂`,
  `pairing_orthogonal_p₁_p₃`, `pairing_orthogonal_p₂_p₃`: the orthogonality property of
  `G_{p₁}`, `G_{p₂}`, `G_{p₃}` (`main.tex:347-348`).
* `Papers.arxiv_2505_17527.CompositeBilinearGroup.orderOf_e_g₂`: non-degeneracy of the pairing
  restricted to the subgroup `G_{p₂}`.
* `Papers.arxiv_2505_17527.CompositeBilinearGroup.map_crtEquiv_uniform`: CRT factorization of
  uniform sampling in `ZMod N` into independent uniform draws in `ZMod p₁ × ZMod p₂ × ZMod p₃`.
-/

public section

namespace Papers.arxiv_2505_17527

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- A bilinear group of composite order `N = p₁ * p₂ * p₃` where `p₁, p₂, p₃` are pairwise
distinct primes (`main.tex:326-350`). The groups `G` and `GT` are finite multiplicative abelian
groups of order `N`, `e : G →* (G →* GT)` is a non-degenerate bilinear map, and `g₁, g₂, g₃` are
generators of the prime-order subgroups `G_{p₁}, G_{p₂}, G_{p₃}`. -/
structure CompositeBilinearGroup where
  /-- First prime factor `p₁` of the group order `N`. -/
  p₁ : ℕ
  /-- Second prime factor `p₂` of the group order `N`. -/
  p₂ : ℕ
  /-- Third prime factor `p₃` of the group order `N`. -/
  p₃ : ℕ
  /-- `p₁` is prime. -/
  prime_p₁ : Nat.Prime p₁
  /-- `p₂` is prime. -/
  prime_p₂ : Nat.Prime p₂
  /-- `p₃` is prime. -/
  prime_p₃ : Nat.Prime p₃
  /-- `p₁` and `p₂` are distinct. -/
  p₁_ne_p₂ : p₁ ≠ p₂
  /-- `p₁` and `p₃` are distinct. -/
  p₁_ne_p₃ : p₁ ≠ p₃
  /-- `p₂` and `p₃` are distinct. -/
  p₂_ne_p₃ : p₂ ≠ p₃
  /-- Source group `G`. -/
  G : Type
  /-- Target group `G_T`. -/
  GT : Type
  /-- Multiplicative commutative group structure on `G`. -/
  [commGroupG : CommGroup G]
  /-- Finiteness of `G`. -/
  [fintypeG : Fintype G]
  /-- Decidable equality on `G`. -/
  [decEqG : DecidableEq G]
  /-- Multiplicative commutative group structure on `GT`. -/
  [commGroupGT : CommGroup GT]
  /-- Finiteness of `GT`. -/
  [fintypeGT : Fintype GT]
  /-- Decidable equality on `GT`. -/
  [decEqGT : DecidableEq GT]
  /-- `G` has order `p₁ * p₂ * p₃`. -/
  card_G : Fintype.card G = p₁ * p₂ * p₃
  /-- `GT` has order `p₁ * p₂ * p₃`. -/
  card_GT : Fintype.card GT = p₁ * p₂ * p₃
  /-- Bilinear pairing `e : G × G → GT`. -/
  e : G →* (G →* GT)
  /-- Non-degeneracy witness `gen ∈ G` whose self-pairing generates `GT`. -/
  gen : G
  /-- Non-degeneracy: `e(gen, gen)` has order `N = p₁ * p₂ * p₃`. -/
  orderOf_e_gen : orderOf (e gen gen) = p₁ * p₂ * p₃
  /-- Generator `g₁` of the subgroup `G_{p₁}` of order `p₁`. -/
  g₁ : G
  /-- Generator `g₂` of the subgroup `G_{p₂}` of order `p₂`. -/
  g₂ : G
  /-- Generator `g₃` of the subgroup `G_{p₃}` of order `p₃`. -/
  g₃ : G
  /-- `g₁` has order `p₁`. -/
  orderOf_g₁ : orderOf g₁ = p₁
  /-- `g₂` has order `p₂`. -/
  orderOf_g₂ : orderOf g₂ = p₂
  /-- `g₃` has order `p₃`. -/
  orderOf_g₃ : orderOf g₃ = p₃

namespace CompositeBilinearGroup

/-- Commutative group instance on the source group `BG.G`. -/
instance instCommGroupG (BG : CompositeBilinearGroup) : CommGroup BG.G := BG.commGroupG

/-- Fintype instance on the source group `BG.G`. -/
instance instFintypeG (BG : CompositeBilinearGroup) : Fintype BG.G := BG.fintypeG

/-- Decidable equality on the source group `BG.G`. -/
instance instDecidableEqG (BG : CompositeBilinearGroup) : DecidableEq BG.G := BG.decEqG

/-- Commutative group instance on the target group `BG.GT`. -/
instance instCommGroupGT (BG : CompositeBilinearGroup) : CommGroup BG.GT := BG.commGroupGT

/-- Fintype instance on the target group `BG.GT`. -/
instance instFintypeGT (BG : CompositeBilinearGroup) : Fintype BG.GT := BG.fintypeGT

/-- Decidable equality on the target group `BG.GT`. -/
instance instDecidableEqGT (BG : CompositeBilinearGroup) : DecidableEq BG.GT := BG.decEqGT

variable (BG : CompositeBilinearGroup)

/-- The composite group order `N = p₁ * p₂ * p₃`. -/
@[expose] def N : ℕ := BG.p₁ * BG.p₂ * BG.p₃

/-- `p₁` is nonzero. -/
instance instNeZeroP₁ : NeZero BG.p₁ := ⟨BG.prime_p₁.ne_zero⟩

/-- `p₂` is nonzero. -/
instance instNeZeroP₂ : NeZero BG.p₂ := ⟨BG.prime_p₂.ne_zero⟩

/-- `p₃` is nonzero. -/
instance instNeZeroP₃ : NeZero BG.p₃ := ⟨BG.prime_p₃.ne_zero⟩

/-- `p₁ * p₂` is nonzero. -/
instance instNeZeroP₁P₂ : NeZero (BG.p₁ * BG.p₂) :=
  ⟨mul_ne_zero BG.prime_p₁.ne_zero BG.prime_p₂.ne_zero⟩

/-- The composite order `N` is nonzero. -/
instance instNeZeroN : NeZero BG.N :=
  ⟨mul_ne_zero (mul_ne_zero BG.prime_p₁.ne_zero BG.prime_p₂.ne_zero) BG.prime_p₃.ne_zero⟩

/-- `p₁` is a `Fact (Nat.Prime p₁)` for field operations on `ZMod p₁`. -/
instance instFactPrimeP₁ : Fact (Nat.Prime BG.p₁) := ⟨BG.prime_p₁⟩

/-- `p₂` is a `Fact (Nat.Prime p₂)` for field operations on `ZMod p₂`. -/
instance instFactPrimeP₂ : Fact (Nat.Prime BG.p₂) := ⟨BG.prime_p₂⟩

/-- `p₃` is a `Fact (Nat.Prime p₃)` for field operations on `ZMod p₃`. -/
instance instFactPrimeP₃ : Fact (Nat.Prime BG.p₃) := ⟨BG.prime_p₃⟩

/-- `p₁` and `p₂` are coprime. -/
theorem coprime_p₁_p₂ : Nat.Coprime BG.p₁ BG.p₂ :=
  (Nat.coprime_primes BG.prime_p₁ BG.prime_p₂).mpr BG.p₁_ne_p₂

/-- `p₁` and `p₃` are coprime. -/
theorem coprime_p₁_p₃ : Nat.Coprime BG.p₁ BG.p₃ :=
  (Nat.coprime_primes BG.prime_p₁ BG.prime_p₃).mpr BG.p₁_ne_p₃

/-- `p₂` and `p₃` are coprime. -/
theorem coprime_p₂_p₃ : Nat.Coprime BG.p₂ BG.p₃ :=
  (Nat.coprime_primes BG.prime_p₂ BG.prime_p₃).mpr BG.p₂_ne_p₃

/-- `p₁ * p₂` and `p₃` are coprime. -/
theorem coprime_p₁p₂_p₃ : Nat.Coprime (BG.p₁ * BG.p₂) BG.p₃ :=
  BG.coprime_p₁_p₃.mul_left BG.coprime_p₂_p₃

/-- `p₁` divides `N`. -/
theorem p₁_dvd_N : BG.p₁ ∣ BG.N := ⟨BG.p₂ * BG.p₃, by simp only [N]; ring⟩

/-- `p₂` divides `N`. -/
theorem p₂_dvd_N : BG.p₂ ∣ BG.N := ⟨BG.p₁ * BG.p₃, by simp only [N]; ring⟩

/-- `p₃` divides `N`. -/
theorem p₃_dvd_N : BG.p₃ ∣ BG.N := ⟨BG.p₁ * BG.p₂, by simp only [N]; ring⟩

/-- `p₁ * p₂` divides `N`. -/
theorem p₁p₂_dvd_N : BG.p₁ * BG.p₂ ∣ BG.N := ⟨BG.p₃, by simp only [N]⟩

/-- Every element of `G` satisfies `x ^ N = 1`. -/
@[simp] theorem pow_N_eq_one (x : BG.G) : x ^ BG.N = 1 := by
  simpa only [N, ← BG.card_G] using pow_card_eq_one (x := x)

/-- Every element of `GT` satisfies `y ^ N = 1`. -/
@[simp] theorem powT_N_eq_one (y : BG.GT) : y ^ BG.N = 1 := by
  simpa only [N, ← BG.card_GT] using pow_card_eq_one (x := y)

/-- Exponentiation of `x ∈ G` by an exponent in `ZMod N`. -/
@[expose] def gpow (x : BG.G) (a : ZMod BG.N) : BG.G := x ^ a.val

/-- Exponentiation of `y ∈ GT` by an exponent in `ZMod N`. -/
@[expose] def gpowT (y : BG.GT) (a : ZMod BG.N) : BG.GT := y ^ a.val

/-- Exponentiation in `G` respects congruence modulo `N`. -/
theorem pow_eq_pow_mod_N (x : BG.G) (m : ℕ) : x ^ m = x ^ (m % BG.N) := by
  conv_lhs => rw [← Nat.div_add_mod m BG.N]
  rw [pow_add, pow_mul, BG.pow_N_eq_one, one_pow, one_mul]

/-- Exponentiation in `GT` respects congruence modulo `N`. -/
theorem powT_eq_pow_mod_N (y : BG.GT) (m : ℕ) : y ^ m = y ^ (m % BG.N) := by
  conv_lhs => rw [← Nat.div_add_mod m BG.N]
  rw [pow_add, pow_mul, BG.powT_N_eq_one, one_pow, one_mul]

/-- `gpow x (m : ZMod N) = x ^ m`. -/
@[simp] theorem gpow_natCast (x : BG.G) (m : ℕ) : BG.gpow x (m : ZMod BG.N) = x ^ m := by
  rw [gpow, ZMod.val_natCast, ← BG.pow_eq_pow_mod_N]

/-- `gpowT y (m : ZMod N) = y ^ m`. -/
@[simp] theorem gpowT_natCast (y : BG.GT) (m : ℕ) : BG.gpowT y (m : ZMod BG.N) = y ^ m := by
  rw [gpowT, ZMod.val_natCast, ← BG.powT_eq_pow_mod_N]

/-- `gpow x 0 = 1`. -/
@[simp] theorem gpow_zero (x : BG.G) : BG.gpow x 0 = 1 := by
  simp [gpow]

/-- `gpow x 1 = x`. -/
@[simp] theorem gpow_one (x : BG.G) : BG.gpow x 1 = x := by
  simpa using BG.gpow_natCast x 1

/-- `gpowT y 0 = 1`. -/
@[simp] theorem gpowT_zero (y : BG.GT) : BG.gpowT y 0 = 1 := by
  simp [gpowT]

/-- `gpowT y 1 = y`. -/
@[simp] theorem gpowT_one (y : BG.GT) : BG.gpowT y 1 = y := by
  simpa using BG.gpowT_natCast y 1

/-- `gpow 1 a = 1`. -/
@[simp] theorem one_gpow (a : ZMod BG.N) : BG.gpow 1 a = 1 := by
  simp [gpow]

/-- `gpowT 1 a = 1`. -/
@[simp] theorem one_gpowT (a : ZMod BG.N) : BG.gpowT 1 a = 1 := by
  simp [gpowT]

/-- `gpow x (a + b) = gpow x a * gpow x b`. -/
theorem gpow_add (x : BG.G) (a b : ZMod BG.N) :
    BG.gpow x (a + b) = BG.gpow x a * BG.gpow x b := by
  rw [gpow, ZMod.val_add, ← BG.pow_eq_pow_mod_N, pow_add, gpow, gpow]

/-- `gpowT y (a + b) = gpowT y a * gpowT y b`. -/
theorem gpowT_add (y : BG.GT) (a b : ZMod BG.N) :
    BG.gpowT y (a + b) = BG.gpowT y a * BG.gpowT y b := by
  rw [gpowT, ZMod.val_add, ← BG.powT_eq_pow_mod_N, pow_add, gpowT, gpowT]

/-- `gpow x (a * b) = gpow (gpow x a) b`. -/
theorem gpow_mul (x : BG.G) (a b : ZMod BG.N) :
    BG.gpow x (a * b) = BG.gpow (BG.gpow x a) b := by
  rw [gpow, ZMod.val_mul, ← BG.pow_eq_pow_mod_N, pow_mul, gpow, gpow]

/-- `gpowT y (a * b) = gpowT (gpowT y a) b`. -/
theorem gpowT_mul (y : BG.GT) (a b : ZMod BG.N) :
    BG.gpowT y (a * b) = BG.gpowT (BG.gpowT y a) b := by
  rw [gpowT, ZMod.val_mul, ← BG.powT_eq_pow_mod_N, pow_mul, gpowT, gpowT]

/-- `gpow (x * y) a = gpow x a * gpow y a`. -/
theorem mul_gpow (x y : BG.G) (a : ZMod BG.N) :
    BG.gpow (x * y) a = BG.gpow x a * BG.gpow y a := by
  simp [gpow, mul_pow]

/-- `gpowT (x * y) a = gpowT x a * gpowT y a`. -/
theorem mul_gpowT (x y : BG.GT) (a : ZMod BG.N) :
    BG.gpowT (x * y) a = BG.gpowT x a * BG.gpowT y a := by
  simp [gpowT, mul_pow]

/-- `gpow x (-a) = (gpow x a)⁻¹`. -/
theorem gpow_neg (x : BG.G) (a : ZMod BG.N) : BG.gpow x (-a) = (BG.gpow x a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← BG.gpow_add, neg_add_cancel, BG.gpow_zero]

/-- `gpow x (a - b) = gpow x a * (gpow x b)⁻¹`. -/
theorem gpow_sub (x : BG.G) (a b : ZMod BG.N) :
    BG.gpow x (a - b) = BG.gpow x a * (BG.gpow x b)⁻¹ := by
  rw [sub_eq_add_neg, BG.gpow_add, BG.gpow_neg]

/-- `gpow (x⁻¹) a = (gpow x a)⁻¹`. -/
theorem inv_gpow (x : BG.G) (a : ZMod BG.N) : BG.gpow x⁻¹ a = (BG.gpow x a)⁻¹ := by
  simp [gpow, inv_pow]

/-- `gpow` of a finite product. -/
theorem prod_gpow {ι : Type*} (s : Finset ι) (f : ι → BG.G) (a : ZMod BG.N) :
    BG.gpow (∏ i ∈ s, f i) a = ∏ i ∈ s, BG.gpow (f i) a := by
  simp [gpow, Finset.prod_pow]

/-- `gpow` of a finite sum in the exponent. -/
theorem gpow_sum {ι : Type*} (s : Finset ι) (x : BG.G) (f : ι → ZMod BG.N) :
    BG.gpow x (∑ i ∈ s, f i) = ∏ i ∈ s, BG.gpow x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, BG.gpow_add, ih]

/-- Bilinearity of `e` with respect to `ZMod N` exponents (`main.tex:333-334`). -/
theorem pairing_gpow (u v : BG.G) (a b : ZMod BG.N) :
    BG.e (BG.gpow u a) (BG.gpow v b) = BG.gpowT (BG.e u v) (a * b) := by
  rw [gpow, gpow, map_pow, map_pow, MonoidHom.pow_apply, ← pow_mul, ← BG.gpowT_natCast,
    Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Left bilinearity of `e` with `gpow`. -/
theorem pairing_gpow_left (u v : BG.G) (a : ZMod BG.N) :
    BG.e (BG.gpow u a) v = BG.gpowT (BG.e u v) a := by
  simpa using BG.pairing_gpow u v a 1

/-- Right bilinearity of `e` with `gpow`. -/
theorem pairing_gpow_right (u v : BG.G) (b : ZMod BG.N) :
    BG.e u (BG.gpow v b) = BG.gpowT (BG.e u v) b := by
  simpa using BG.pairing_gpow u v 1 b

/-- Pairing on a product in the left argument. -/
theorem pairing_prod_left {ι : Type*} (s : Finset ι) (f : ι → BG.G) (v : BG.G) :
    BG.e (∏ i ∈ s, f i) v = ∏ i ∈ s, BG.e (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, MonoidHom.mul_apply, ih]

/-- Pairing on a product in the right argument. -/
theorem pairing_prod_right {ι : Type*} (s : Finset ι) (u : BG.G) (f : ι → BG.G) :
    BG.e u (∏ i ∈ s, f i) = ∏ i ∈ s, BG.e u (f i) := by
  simp [map_prod]

/-- Subgroup `G_{p₁} = {x ∈ G | x ^ p₁ = 1}`. -/
def Gp₁ : Subgroup BG.G where
  carrier := {x | x ^ BG.p₁ = 1}
  mul_mem' hx hy := by simp only [Set.mem_ofPred_eq, mul_pow] at hx hy ⊢; rw [hx, hy, one_mul]
  one_mem' := by simp
  inv_mem' hx := by simp only [Set.mem_ofPred_eq, inv_pow] at hx ⊢; rw [hx, inv_one]

/-- Subgroup `G_{p₂} = {x ∈ G | x ^ p₂ = 1}`. -/
def Gp₂ : Subgroup BG.G where
  carrier := {x | x ^ BG.p₂ = 1}
  mul_mem' hx hy := by simp only [Set.mem_ofPred_eq, mul_pow] at hx hy ⊢; rw [hx, hy, one_mul]
  one_mem' := by simp
  inv_mem' hx := by simp only [Set.mem_ofPred_eq, inv_pow] at hx ⊢; rw [hx, inv_one]

/-- Subgroup `G_{p₃} = {x ∈ G | x ^ p₃ = 1}`. -/
def Gp₃ : Subgroup BG.G where
  carrier := {x | x ^ BG.p₃ = 1}
  mul_mem' hx hy := by simp only [Set.mem_ofPred_eq, mul_pow] at hx hy ⊢; rw [hx, hy, one_mul]
  one_mem' := by simp
  inv_mem' hx := by simp only [Set.mem_ofPred_eq, inv_pow] at hx ⊢; rw [hx, inv_one]

/-- `g₁ ∈ G_{p₁}`. -/
theorem g₁_mem_Gp₁ : BG.g₁ ∈ BG.Gp₁ := by
  change BG.g₁ ^ BG.p₁ = 1
  rw [← BG.orderOf_g₁, pow_orderOf_eq_one]

/-- `g₂ ∈ G_{p₂}`. -/
theorem g₂_mem_Gp₂ : BG.g₂ ∈ BG.Gp₂ := by
  change BG.g₂ ^ BG.p₂ = 1
  rw [← BG.orderOf_g₂, pow_orderOf_eq_one]

/-- `g₃ ∈ G_{p₃}`. -/
theorem g₃_mem_Gp₃ : BG.g₃ ∈ BG.Gp₃ := by
  change BG.g₃ ^ BG.p₃ = 1
  rw [← BG.orderOf_g₃, pow_orderOf_eq_one]

/-- Helper: if `x ^ p = 1`, `y ^ q = 1`, and `p` and `q` are coprime, then `e x y = 1`. -/
private theorem pairing_eq_one_of_pow_eq_one {x y : BG.G} {p q : ℕ}
    (hx : x ^ p = 1) (hy : y ^ q = 1) (hcop : Nat.Coprime p q) : BG.e x y = 1 := by
  have hp : orderOf (BG.e x y) ∣ p := by
    rw [orderOf_dvd_iff_pow_eq_one, ← MonoidHom.pow_apply, ← map_pow, hx, map_one,
      MonoidHom.one_apply]
  have hq : orderOf (BG.e x y) ∣ q := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, hy, map_one]
  have hdvd : orderOf (BG.e x y) ∣ Nat.gcd p q := Nat.dvd_gcd hp hq
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  exact orderOf_eq_one_iff.mp hdvd

/-- Orthogonality of `G_{p₁}` and `G_{p₂}` (`main.tex:347-348`). -/
theorem pairing_orthogonal_p₁_p₂ {h₁ h₂ : BG.G} (hh₁ : h₁ ∈ BG.Gp₁) (hh₂ : h₂ ∈ BG.Gp₂) :
    BG.e h₁ h₂ = 1 :=
  BG.pairing_eq_one_of_pow_eq_one hh₁ hh₂ BG.coprime_p₁_p₂

/-- Orthogonality of `G_{p₂}` and `G_{p₁}` (`main.tex:347-348`). -/
theorem pairing_orthogonal_p₂_p₁ {h₂ h₁ : BG.G} (hh₂ : h₂ ∈ BG.Gp₂) (hh₁ : h₁ ∈ BG.Gp₁) :
    BG.e h₂ h₁ = 1 :=
  BG.pairing_eq_one_of_pow_eq_one hh₂ hh₁ BG.coprime_p₁_p₂.symm

/-- Orthogonality of `G_{p₁}` and `G_{p₃}` (`main.tex:347-348`). -/
theorem pairing_orthogonal_p₁_p₃ {h₁ h₃ : BG.G} (hh₁ : h₁ ∈ BG.Gp₁) (hh₃ : h₃ ∈ BG.Gp₃) :
    BG.e h₁ h₃ = 1 :=
  BG.pairing_eq_one_of_pow_eq_one hh₁ hh₃ BG.coprime_p₁_p₃

/-- Orthogonality of `G_{p₃}` and `G_{p₁}` (`main.tex:347-348`). -/
theorem pairing_orthogonal_p₃_p₁ {h₃ h₁ : BG.G} (hh₃ : h₃ ∈ BG.Gp₃) (hh₁ : h₁ ∈ BG.Gp₁) :
    BG.e h₃ h₁ = 1 :=
  BG.pairing_eq_one_of_pow_eq_one hh₃ hh₁ BG.coprime_p₁_p₃.symm

/-- Orthogonality of `G_{p₂}` and `G_{p₃}` (`main.tex:347-348`). -/
theorem pairing_orthogonal_p₂_p₃ {h₂ h₃ : BG.G} (hh₂ : h₂ ∈ BG.Gp₂) (hh₃ : h₃ ∈ BG.Gp₃) :
    BG.e h₂ h₃ = 1 :=
  BG.pairing_eq_one_of_pow_eq_one hh₂ hh₃ BG.coprime_p₂_p₃

/-- Orthogonality of `G_{p₃}` and `G_{p₂}` (`main.tex:347-348`). -/
theorem pairing_orthogonal_p₃_p₂ {h₃ h₂ : BG.G} (hh₃ : h₃ ∈ BG.Gp₃) (hh₂ : h₂ ∈ BG.Gp₂) :
    BG.e h₃ h₂ = 1 :=
  BG.pairing_eq_one_of_pow_eq_one hh₃ hh₂ BG.coprime_p₂_p₃.symm

/-- Associativity ring isomorphism for triple products. -/
private def ringEquivProdAssoc (R₁ R₂ R₃ : Type*) [Semiring R₁] [Semiring R₂] [Semiring R₃] :
    (R₁ × R₂) × R₃ ≃+* R₁ × R₂ × R₃ where
  toEquiv := Equiv.prodAssoc R₁ R₂ R₃
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The canonical CRT ring isomorphism `ZMod N ≃+* ZMod p₁ × ZMod p₂ × ZMod p₃`. -/
noncomputable def crtEquiv : ZMod BG.N ≃+* ZMod BG.p₁ × ZMod BG.p₂ × ZMod BG.p₃ :=
  (ZMod.chineseRemainder BG.coprime_p₁p₂_p₃).trans
    ((RingEquiv.prodCongr (ZMod.chineseRemainder BG.coprime_p₁_p₂) (RingEquiv.refl _)).trans
      (ringEquivProdAssoc _ _ _))

/-- First CRT projection `ZMod N →+* ZMod p₁`. -/
def crt₁ : ZMod BG.N →+* ZMod BG.p₁ := ZMod.castHom BG.p₁_dvd_N (ZMod BG.p₁)

/-- Second CRT projection `ZMod N →+* ZMod p₂`. -/
def crt₂ : ZMod BG.N →+* ZMod BG.p₂ := ZMod.castHom BG.p₂_dvd_N (ZMod BG.p₂)

/-- Third CRT projection `ZMod N →+* ZMod p₃`. -/
def crt₃ : ZMod BG.N →+* ZMod BG.p₃ := ZMod.castHom BG.p₃_dvd_N (ZMod BG.p₃)

/-- Explicit components of `crtEquiv`. -/
theorem crtEquiv_apply (a : ZMod BG.N) :
    BG.crtEquiv a = (BG.crt₁ a, BG.crt₂ a, BG.crt₃ a) := by
  rw [← ZMod.natCast_zmod_val a]
  simp only [map_natCast]
  rfl

/-- `gpow` on an element of `G_{p₁}` depends only on `crt₁`. -/
theorem gpow_eq_pow_crt₁ {x : BG.G} (hx : x ∈ BG.Gp₁) (a : ZMod BG.N) :
    BG.gpow x a = x ^ (BG.crt₁ a).val := by
  have hmod : x ^ a.val = x ^ (a.val % BG.p₁) := by
    conv_lhs => rw [← Nat.div_add_mod a.val BG.p₁]
    rw [pow_add, pow_mul, show x ^ BG.p₁ = 1 from hx, one_pow, one_mul]
  have hcast : (BG.crt₁ a).val = a.val % BG.p₁ := by
    have h1 : BG.crt₁ a = (a.val : ZMod BG.p₁) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [map_natCast]
    rw [h1, ZMod.val_natCast]
  rw [gpow, hmod, hcast]

/-- `gpow` on an element of `G_{p₂}` depends only on `crt₂`. -/
theorem gpow_eq_pow_crt₂ {x : BG.G} (hx : x ∈ BG.Gp₂) (a : ZMod BG.N) :
    BG.gpow x a = x ^ (BG.crt₂ a).val := by
  have hmod : x ^ a.val = x ^ (a.val % BG.p₂) := by
    conv_lhs => rw [← Nat.div_add_mod a.val BG.p₂]
    rw [pow_add, pow_mul, show x ^ BG.p₂ = 1 from hx, one_pow, one_mul]
  have hcast : (BG.crt₂ a).val = a.val % BG.p₂ := by
    have h1 : BG.crt₂ a = (a.val : ZMod BG.p₂) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [map_natCast]
    rw [h1, ZMod.val_natCast]
  rw [gpow, hmod, hcast]

/-- `gpow` on an element of `G_{p₃}` depends only on `crt₃`. -/
theorem gpow_eq_pow_crt₃ {x : BG.G} (hx : x ∈ BG.Gp₃) (a : ZMod BG.N) :
    BG.gpow x a = x ^ (BG.crt₃ a).val := by
  have hmod : x ^ a.val = x ^ (a.val % BG.p₃) := by
    conv_lhs => rw [← Nat.div_add_mod a.val BG.p₃]
    rw [pow_add, pow_mul, show x ^ BG.p₃ = 1 from hx, one_pow, one_mul]
  have hcast : (BG.crt₃ a).val = a.val % BG.p₃ := by
    have h1 : BG.crt₃ a = (a.val : ZMod BG.p₃) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [map_natCast]
    rw [h1, ZMod.val_natCast]
  rw [gpow, hmod, hcast]

/-- `x ^ p = 1` implies `x ^ (a + b).val = x ^ a.val * x ^ b.val` for `a, b : ZMod p`. -/
theorem pow_zmod_add {M : Type*} [CommGroup M] {p : ℕ} [NeZero p] {x : M} (hx : x ^ p = 1)
    (a b : ZMod p) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add]
  have hmod : ∀ m : ℕ, x ^ (m % p) = x ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, pow_mul, hx, one_pow, one_mul]
  rw [hmod, pow_add]

/-- `x ^ p = 1` implies `x ^ (a * b).val = (x ^ a.val) ^ b.val` for `a, b : ZMod p`. -/
theorem pow_zmod_mul {M : Type*} [CommGroup M] {p : ℕ} {x : M} (hx : x ^ p = 1)
    (a b : ZMod p) : x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul]
  have hmod : ∀ m : ℕ, x ^ (m % p) = x ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, pow_mul, hx, one_pow, one_mul]
  rw [hmod, pow_mul]

/-- The element `gen` has order `N`. -/
theorem orderOf_gen : orderOf BG.gen = BG.N := by
  have hdvd1 : BG.N ∣ orderOf BG.gen := by
    rw [N, ← BG.orderOf_e_gen, orderOf_dvd_iff_pow_eq_one, ← MonoidHom.pow_apply, ← map_pow,
      pow_orderOf_eq_one, map_one, MonoidHom.one_apply]
  have hdvd2 : orderOf BG.gen ∣ BG.N := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact BG.pow_N_eq_one BG.gen
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Every element of `G` is a power of `gen`. -/
theorem exists_pow_gen (x : BG.G) : ∃ m : ℕ, BG.gen ^ m = x := by
  have hfin : Nat.card (Subgroup.zpowers BG.gen) = Nat.card BG.G := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_zpowers, BG.orderOf_gen,
      BG.card_G, N]
  have htop : Subgroup.zpowers BG.gen = ⊤ := Subgroup.eq_top_of_card_eq _ hfin
  have hx : x ∈ Subgroup.zpowers BG.gen := by rw [htop]; trivial
  obtain ⟨k, rfl⟩ := hx
  refine ⟨((k : ZMod BG.N).val), ?_⟩
  change BG.gen ^ (k : ZMod BG.N).val = BG.gen ^ k
  have hdiv : (BG.N : ℤ) ∣ k - (k : ZMod BG.N).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨q, hq⟩ := hdiv
  have hk : k = (k : ZMod BG.N).val + (BG.N : ℤ) * q := by linarith
  conv_rhs => rw [hk]
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, BG.pow_N_eq_one, one_zpow, mul_one]

/-- Helper: any generator `h` of order `p` (where `p ∈ {p₁, p₂, p₃}`) has non-degenerate pairing
`orderOf (e h h) = p`. -/
private theorem orderOf_e_of_orderOf {h : BG.G} {p q : ℕ} (hp : Nat.Prime p)
    (hN : BG.N = p * q) (hcop : Nat.Coprime p q) (hh : orderOf h = p) :
    orderOf (BG.e h h) = p := by
  obtain ⟨m, hm⟩ := BG.exists_pow_gen h
  have hqdvd : q ∣ m := by
    have hpow : BG.gen ^ (m * p) = 1 := by
      rw [pow_mul, hm, ← hh, pow_orderOf_eq_one]
    have hNdvd : p * q ∣ m * p := by
      rw [← hN, ← BG.orderOf_gen]
      exact orderOf_dvd_of_pow_eq_one hpow
    rw [mul_comm m p] at hNdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hNdvd
  obtain ⟨c, rfl⟩ := hqdvd
  have hcp : ¬ p ∣ c := by
    intro hpc
    have hNdvd : BG.N ∣ q * c := by
      rw [hN, mul_comm q c]
      exact mul_dvd_mul hpc dvd_rfl
    have h1 : h = 1 := by
      rw [← hm]
      obtain ⟨k, hk⟩ := hNdvd
      rw [hk, pow_mul, BG.pow_N_eq_one, one_pow]
    have hord1 : orderOf h = 1 := by rw [h1, orderOf_one]
    linarith [hp.two_le]
  have he : BG.e h h = (BG.e BG.gen BG.gen) ^ ((q * c) * (q * c)) := by
    rw [← hm, map_pow, map_pow, MonoidHom.pow_apply, ← pow_mul]
  have hp_dvd : orderOf (BG.e h h) ∣ p := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← hh, pow_orderOf_eq_one, map_one]
  rcases hp.eq_one_or_self_of_dvd _ hp_dvd with h1 | hself
  · exfalso
    have he1 : BG.e h h = 1 := orderOf_eq_one_iff.mp h1
    rw [he] at he1
    have hNdvd : p * q ∣ (q * c) * (q * c) := by
      rw [← hN, show BG.N = orderOf (BG.e BG.gen BG.gen) from BG.orderOf_e_gen.symm]
      exact orderOf_dvd_of_pow_eq_one he1
    have hpdvd : p ∣ (q * c) ^ 2 := by
      rw [sq]
      exact dvd_trans (dvd_mul_right p q) hNdvd
    have hpc2 : p ∣ q * c := hp.dvd_of_dvd_pow hpdvd
    have hpc : p ∣ c := hcop.dvd_of_dvd_mul_left hpc2
    exact hcp hpc
  · exact hself

/-- Non-degeneracy of the pairing restricted to `G_{p₁}`: `orderOf (e g₁ g₁) = p₁`. -/
theorem orderOf_e_g₁ : orderOf (BG.e BG.g₁ BG.g₁) = BG.p₁ :=
  BG.orderOf_e_of_orderOf BG.prime_p₁ (by simp only [N]; ring)
    (BG.coprime_p₁_p₂.mul_right BG.coprime_p₁_p₃) BG.orderOf_g₁

/-- Non-degeneracy of the pairing restricted to `G_{p₂}`: `orderOf (e g₂ g₂) = p₂`. -/
theorem orderOf_e_g₂ : orderOf (BG.e BG.g₂ BG.g₂) = BG.p₂ :=
  BG.orderOf_e_of_orderOf BG.prime_p₂ (by simp only [N]; ring)
    (BG.coprime_p₁_p₂.symm.mul_right BG.coprime_p₂_p₃) BG.orderOf_g₂

/-- Non-degeneracy of the pairing restricted to `G_{p₃}`: `orderOf (e g₃ g₃) = p₃`. -/
theorem orderOf_e_g₃ : orderOf (BG.e BG.g₃ BG.g₃) = BG.p₃ :=
  BG.orderOf_e_of_orderOf BG.prime_p₃ (by simp only [N]; ring)
    (BG.coprime_p₁_p₃.symm.mul_right BG.coprime_p₂_p₃.symm) BG.orderOf_g₃

/-- Injectivity of `x : ZMod p ↦ h ^ x.val` whenever `orderOf h = p`. -/
theorem pow_zmod_injective_of_orderOf {M : Type*} [CommGroup M] {p : ℕ} [NeZero p] {h : M}
    (hh : orderOf h = p) : Function.Injective (fun x : ZMod p ↦ h ^ x.val) := by
  intro a b hab
  have hmod : a.val % orderOf h = b.val % orderOf h :=
    pow_eq_pow_iff_modEq.mp hab
  rw [hh, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hmod
  exact ZMod.val_injective p hmod

/-- The map `a : ZMod p₁ ↦ g₁ ^ a.val` is injective. -/
theorem pow_g₁_injective : Function.Injective (fun a : ZMod BG.p₁ ↦ BG.g₁ ^ a.val) :=
  pow_zmod_injective_of_orderOf BG.orderOf_g₁

/-- The map `a : ZMod p₂ ↦ g₂ ^ a.val` is injective. -/
theorem pow_g₂_injective : Function.Injective (fun a : ZMod BG.p₂ ↦ BG.g₂ ^ a.val) :=
  pow_zmod_injective_of_orderOf BG.orderOf_g₂

/-- The map `a : ZMod p₃ ↦ g₃ ^ a.val` is injective. -/
theorem pow_g₃_injective : Function.Injective (fun a : ZMod BG.p₃ ↦ BG.g₃ ^ a.val) :=
  pow_zmod_injective_of_orderOf BG.orderOf_g₃

/-- The map `a : ZMod p₂ ↦ (e g₂ g₂) ^ a.val` is injective. -/
theorem pow_e_g₂_injective :
    Function.Injective (fun a : ZMod BG.p₂ ↦ BG.e BG.g₂ BG.g₂ ^ a.val) :=
  pow_zmod_injective_of_orderOf BG.orderOf_e_g₂

/-- The map `a : ZMod p₁ ↦ (e g₁ g₁) ^ a.val` is injective. -/
theorem pow_e_g₁_injective :
    Function.Injective (fun a : ZMod BG.p₁ ↦ BG.e BG.g₁ BG.g₁ ^ a.val) :=
  pow_zmod_injective_of_orderOf BG.orderOf_e_g₁

/-- The map `a : ZMod p₃ ↦ (e g₃ g₃) ^ a.val` is injective. -/
theorem pow_e_g₃_injective :
    Function.Injective (fun a : ZMod BG.p₃ ↦ BG.e BG.g₃ BG.g₃ ^ a.val) :=
  pow_zmod_injective_of_orderOf BG.orderOf_e_g₃

/-- Every element of `G` decomposes uniquely as `g₁^a₁ * g₂^a₂ * g₃^a₃`. -/
theorem decomp_bijective :
    Function.Bijective
      (fun t : ZMod BG.p₁ × ZMod BG.p₂ × ZMod BG.p₃ ↦
        BG.g₁ ^ t.1.val * BG.g₂ ^ t.2.1.val * BG.g₃ ^ t.2.2.val) := by
  have hcard : Fintype.card (ZMod BG.p₁ × ZMod BG.p₂ × ZMod BG.p₃) = Fintype.card BG.G := by
    simp [BG.card_G, mul_assoc]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
  have h1 : BG.g₁ ^ (a₁.val * (BG.p₂ * BG.p₃)) = BG.g₁ ^ (b₁.val * (BG.p₂ * BG.p₃)) := by
    have hp := congrArg (· ^ (BG.p₂ * BG.p₃)) h
    simp only [mul_pow, ← pow_mul] at hp
    have hg2 : ∀ k, BG.g₂ ^ (k * (BG.p₂ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₂ * BG.p₃) = BG.p₂ * (k * BG.p₃) by ring, pow_mul,
        show BG.g₂ ^ BG.p₂ = 1 from BG.g₂_mem_Gp₂, one_pow]
    have hg3 : ∀ k, BG.g₃ ^ (k * (BG.p₂ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₂ * BG.p₃) = BG.p₃ * (k * BG.p₂) by ring, pow_mul,
        show BG.g₃ ^ BG.p₃ = 1 from BG.g₃_mem_Gp₃, one_pow]
    simpa only [hg2, hg3, mul_one] using hp
  have h2 : BG.g₂ ^ (a₂.val * (BG.p₁ * BG.p₃)) = BG.g₂ ^ (b₂.val * (BG.p₁ * BG.p₃)) := by
    have hp := congrArg (· ^ (BG.p₁ * BG.p₃)) h
    simp only [mul_pow, ← pow_mul] at hp
    have hg1 : ∀ k, BG.g₁ ^ (k * (BG.p₁ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₃) = BG.p₁ * (k * BG.p₃) by ring, pow_mul,
        show BG.g₁ ^ BG.p₁ = 1 from BG.g₁_mem_Gp₁, one_pow]
    have hg3 : ∀ k, BG.g₃ ^ (k * (BG.p₁ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₃) = BG.p₃ * (k * BG.p₁) by ring, pow_mul,
        show BG.g₃ ^ BG.p₃ = 1 from BG.g₃_mem_Gp₃, one_pow]
    simpa only [hg1, hg3, one_mul, mul_one] using hp
  have h3 : BG.g₃ ^ (a₃.val * (BG.p₁ * BG.p₂)) = BG.g₃ ^ (b₃.val * (BG.p₁ * BG.p₂)) := by
    have hp := congrArg (· ^ (BG.p₁ * BG.p₂)) h
    simp only [mul_pow, ← pow_mul] at hp
    have hg1 : ∀ k, BG.g₁ ^ (k * (BG.p₁ * BG.p₂)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₂) = BG.p₁ * (k * BG.p₂) by ring, pow_mul,
        show BG.g₁ ^ BG.p₁ = 1 from BG.g₁_mem_Gp₁, one_pow]
    have hg2 : ∀ k, BG.g₂ ^ (k * (BG.p₁ * BG.p₂)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₂) = BG.p₂ * (k * BG.p₁) by ring, pow_mul,
        show BG.g₂ ^ BG.p₂ = 1 from BG.g₂_mem_Gp₂, one_pow]
    simpa only [hg1, hg2, one_mul] using hp
  have ha1 : a₁ = b₁ := by
    have hcop : Nat.Coprime BG.p₁ (BG.p₂ * BG.p₃) :=
      BG.coprime_p₁_p₂.mul_right BG.coprime_p₁_p₃
    have hmod : a₁.val * (BG.p₂ * BG.p₃) ≡ b₁.val * (BG.p₂ * BG.p₃) [MOD BG.p₁] := by
      simpa only [BG.orderOf_g₁] using pow_eq_pow_iff_modEq.mp h1
    have hmod' : a₁.val ≡ b₁.val [MOD BG.p₁] := Nat.ModEq.cancel_right_of_coprime hcop hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt a₁.val_lt, Nat.mod_eq_of_lt b₁.val_lt] at hmod'
    exact ZMod.val_injective _ hmod'
  have ha2 : a₂ = b₂ := by
    have hcop : Nat.Coprime BG.p₂ (BG.p₁ * BG.p₃) :=
      BG.coprime_p₁_p₂.symm.mul_right BG.coprime_p₂_p₃
    have hmod : a₂.val * (BG.p₁ * BG.p₃) ≡ b₂.val * (BG.p₁ * BG.p₃) [MOD BG.p₂] := by
      simpa only [BG.orderOf_g₂] using pow_eq_pow_iff_modEq.mp h2
    have hmod' : a₂.val ≡ b₂.val [MOD BG.p₂] := Nat.ModEq.cancel_right_of_coprime hcop hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt a₂.val_lt, Nat.mod_eq_of_lt b₂.val_lt] at hmod'
    exact ZMod.val_injective _ hmod'
  have ha3 : a₃ = b₃ := by
    have hcop : Nat.Coprime BG.p₃ (BG.p₁ * BG.p₂) := BG.coprime_p₁p₂_p₃.symm
    have hmod : a₃.val * (BG.p₁ * BG.p₂) ≡ b₃.val * (BG.p₁ * BG.p₂) [MOD BG.p₃] := by
      simpa only [BG.orderOf_g₃] using pow_eq_pow_iff_modEq.mp h3
    have hmod' : a₃.val ≡ b₃.val [MOD BG.p₃] := Nat.ModEq.cancel_right_of_coprime hcop hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt a₃.val_lt, Nat.mod_eq_of_lt b₃.val_lt] at hmod'
    exact ZMod.val_injective _ hmod'
  exact Prod.ext ha1 (Prod.ext ha2 ha3)

/-- Every element of `GT` decomposes uniquely as
`e(g₁, g₁)^a₁ * e(g₂, g₂)^a₂ * e(g₃, g₃)^a₃`. -/
theorem decompGT_bijective :
    Function.Bijective
      (fun t : ZMod BG.p₁ × ZMod BG.p₂ × ZMod BG.p₃ ↦
        BG.e BG.g₁ BG.g₁ ^ t.1.val * BG.e BG.g₂ BG.g₂ ^ t.2.1.val *
          BG.e BG.g₃ BG.g₃ ^ t.2.2.val) := by
  have hcard : Fintype.card (ZMod BG.p₁ × ZMod BG.p₂ × ZMod BG.p₃) = Fintype.card BG.GT := by
    simp [BG.card_GT, mul_assoc]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
  have he1 : BG.e BG.g₁ BG.g₁ ^ BG.p₁ = 1 := by
    rw [← BG.orderOf_e_g₁, pow_orderOf_eq_one]
  have he2 : BG.e BG.g₂ BG.g₂ ^ BG.p₂ = 1 := by
    rw [← BG.orderOf_e_g₂, pow_orderOf_eq_one]
  have he3 : BG.e BG.g₃ BG.g₃ ^ BG.p₃ = 1 := by
    rw [← BG.orderOf_e_g₃, pow_orderOf_eq_one]
  have h1 : BG.e BG.g₁ BG.g₁ ^ (a₁.val * (BG.p₂ * BG.p₃)) =
      BG.e BG.g₁ BG.g₁ ^ (b₁.val * (BG.p₂ * BG.p₃)) := by
    have hp := congrArg (· ^ (BG.p₂ * BG.p₃)) h
    simp only [mul_pow, ← pow_mul] at hp
    have hg2 : ∀ k, BG.e BG.g₂ BG.g₂ ^ (k * (BG.p₂ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₂ * BG.p₃) = BG.p₂ * (k * BG.p₃) by ring, pow_mul, he2, one_pow]
    have hg3 : ∀ k, BG.e BG.g₃ BG.g₃ ^ (k * (BG.p₂ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₂ * BG.p₃) = BG.p₃ * (k * BG.p₂) by ring, pow_mul, he3, one_pow]
    simpa only [hg2, hg3, mul_one] using hp
  have h2 : BG.e BG.g₂ BG.g₂ ^ (a₂.val * (BG.p₁ * BG.p₃)) =
      BG.e BG.g₂ BG.g₂ ^ (b₂.val * (BG.p₁ * BG.p₃)) := by
    have hp := congrArg (· ^ (BG.p₁ * BG.p₃)) h
    simp only [mul_pow, ← pow_mul] at hp
    have hg1 : ∀ k, BG.e BG.g₁ BG.g₁ ^ (k * (BG.p₁ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₃) = BG.p₁ * (k * BG.p₃) by ring, pow_mul, he1, one_pow]
    have hg3 : ∀ k, BG.e BG.g₃ BG.g₃ ^ (k * (BG.p₁ * BG.p₃)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₃) = BG.p₃ * (k * BG.p₁) by ring, pow_mul, he3, one_pow]
    simpa only [hg1, hg3, one_mul, mul_one] using hp
  have h3 : BG.e BG.g₃ BG.g₃ ^ (a₃.val * (BG.p₁ * BG.p₂)) =
      BG.e BG.g₃ BG.g₃ ^ (b₃.val * (BG.p₁ * BG.p₂)) := by
    have hp := congrArg (· ^ (BG.p₁ * BG.p₂)) h
    simp only [mul_pow, ← pow_mul] at hp
    have hg1 : ∀ k, BG.e BG.g₁ BG.g₁ ^ (k * (BG.p₁ * BG.p₂)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₂) = BG.p₁ * (k * BG.p₂) by ring, pow_mul, he1, one_pow]
    have hg2 : ∀ k, BG.e BG.g₂ BG.g₂ ^ (k * (BG.p₁ * BG.p₂)) = 1 := fun k => by
      rw [show k * (BG.p₁ * BG.p₂) = BG.p₂ * (k * BG.p₁) by ring, pow_mul, he2, one_pow]
    simpa only [hg1, hg2, one_mul] using hp
  have ha1 : a₁ = b₁ := by
    have hcop : Nat.Coprime BG.p₁ (BG.p₂ * BG.p₃) :=
      BG.coprime_p₁_p₂.mul_right BG.coprime_p₁_p₃
    have hmod : a₁.val * (BG.p₂ * BG.p₃) ≡ b₁.val * (BG.p₂ * BG.p₃) [MOD BG.p₁] := by
      simpa only [BG.orderOf_e_g₁] using pow_eq_pow_iff_modEq.mp h1
    have hmod' : a₁.val ≡ b₁.val [MOD BG.p₁] := Nat.ModEq.cancel_right_of_coprime hcop hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt a₁.val_lt, Nat.mod_eq_of_lt b₁.val_lt] at hmod'
    exact ZMod.val_injective _ hmod'
  have ha2 : a₂ = b₂ := by
    have hcop : Nat.Coprime BG.p₂ (BG.p₁ * BG.p₃) :=
      BG.coprime_p₁_p₂.symm.mul_right BG.coprime_p₂_p₃
    have hmod : a₂.val * (BG.p₁ * BG.p₃) ≡ b₂.val * (BG.p₁ * BG.p₃) [MOD BG.p₂] := by
      simpa only [BG.orderOf_e_g₂] using pow_eq_pow_iff_modEq.mp h2
    have hmod' : a₂.val ≡ b₂.val [MOD BG.p₂] := Nat.ModEq.cancel_right_of_coprime hcop hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt a₂.val_lt, Nat.mod_eq_of_lt b₂.val_lt] at hmod'
    exact ZMod.val_injective _ hmod'
  have ha3 : a₃ = b₃ := by
    have hcop : Nat.Coprime BG.p₃ (BG.p₁ * BG.p₂) := BG.coprime_p₁p₂_p₃.symm
    have hmod : a₃.val * (BG.p₁ * BG.p₂) ≡ b₃.val * (BG.p₁ * BG.p₂) [MOD BG.p₃] := by
      simpa only [BG.orderOf_e_g₃] using pow_eq_pow_iff_modEq.mp h3
    have hmod' : a₃.val ≡ b₃.val [MOD BG.p₃] := Nat.ModEq.cancel_right_of_coprime hcop hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt a₃.val_lt, Nat.mod_eq_of_lt b₃.val_lt] at hmod'
    exact ZMod.val_injective _ hmod'
  exact Prod.ext ha1 (Prod.ext ha2 ha3)

/-- Uniform distribution on the subgroup `G_{p₁}`. -/
@[expose] noncomputable def uniformGp₁ : PMF BG.G :=
  (PMF.uniformOfFintype (ZMod BG.p₁)).map (fun a ↦ BG.g₁ ^ a.val)

/-- Uniform distribution on the subgroup `G_{p₂}`. -/
@[expose] noncomputable def uniformGp₂ : PMF BG.G :=
  (PMF.uniformOfFintype (ZMod BG.p₂)).map (fun a ↦ BG.g₂ ^ a.val)

/-- Characterization of `uniformGp₂` as the pushforward of uniform `ZMod p₂` exponents. -/
theorem uniformGp₂_eq_map_pow :
    BG.uniformGp₂ = (PMF.uniformOfFintype (ZMod BG.p₂)).map (fun a ↦ BG.g₂ ^ a.val) :=
  rfl

/-- Uniform distribution on the subgroup `G_{p₃}`. -/
@[expose] noncomputable def uniformGp₃ : PMF BG.G :=
  (PMF.uniformOfFintype (ZMod BG.p₃)).map (fun a ↦ BG.g₃ ^ a.val)

/-- Uniform distribution on `ZMod N`. -/
@[expose] noncomputable def uniformZN : PMF (ZMod BG.N) :=
  PMF.uniformOfFintype (ZMod BG.N)

/-- Every element in the support of `uniformGp₁` belongs to `G_{p₁}`. -/
theorem mem_Gp₁_of_mem_support_uniformGp₁ {x : BG.G} (hx : x ∈ BG.uniformGp₁.support) :
    x ∈ BG.Gp₁ := by
  rw [uniformGp₁, PMF.mem_support_map_iff] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact Subgroup.pow_mem BG.Gp₁ BG.g₁_mem_Gp₁ _

/-- Every element in the support of `uniformGp₂` belongs to `G_{p₂}`. -/
theorem mem_Gp₂_of_mem_support_uniformGp₂ {x : BG.G} (hx : x ∈ BG.uniformGp₂.support) :
    x ∈ BG.Gp₂ := by
  rw [uniformGp₂, PMF.mem_support_map_iff] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact Subgroup.pow_mem BG.Gp₂ BG.g₂_mem_Gp₂ _

/-- Every element in the support of `uniformGp₃` belongs to `G_{p₃}`. -/
theorem mem_Gp₃_of_mem_support_uniformGp₃ {x : BG.G} (hx : x ∈ BG.uniformGp₃.support) :
    x ∈ BG.Gp₃ := by
  rw [uniformGp₃, PMF.mem_support_map_iff] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact Subgroup.pow_mem BG.Gp₃ BG.g₃_mem_Gp₃ _

/-- The identity `1` lies in the support of `uniformGp₁`. -/
theorem one_mem_support_uniformGp₁ : (1 : BG.G) ∈ BG.uniformGp₁.support := by
  rw [uniformGp₁, PMF.mem_support_map_iff]
  exact ⟨0, PMF.mem_support_uniformOfFintype _, by simp⟩

/-- The identity `1` lies in the support of `uniformGp₃`. -/
theorem one_mem_support_uniformGp₃ : (1 : BG.G) ∈ BG.uniformGp₃.support := by
  rw [uniformGp₃, PMF.mem_support_map_iff]
  exact ⟨0, PMF.mem_support_uniformOfFintype _, by simp⟩

/-- Every element of `ZMod N` lies in the support of `uniformZN`. -/
theorem mem_support_uniformZN (a : ZMod BG.N) : a ∈ BG.uniformZN.support :=
  PMF.mem_support_uniformOfFintype a

/-- CRT factorization of a uniform draw in `ZMod N`. -/
theorem uniformZN_bind_crt {γ : Type*} (f : ZMod BG.N → PMF γ) :
    BG.uniformZN.bind f =
      (PMF.uniformOfFintype (ZMod BG.p₁)).bind fun a₁ ↦
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun a₂ ↦
      (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun a₃ ↦
        f (BG.crtEquiv.symm (a₁, a₂, a₃)) := by
  symm
  calc
    _ = (PMF.uniformOfFintype (ZMod BG.p₁)).bind fun a₁ ↦
        (PMF.uniformOfFintype (ZMod BG.p₂ × ZMod BG.p₃)).bind fun p ↦
          f (BG.crtEquiv.symm (a₁, p)) := by
      congr 1; funext a₁
      exact PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (ZMod BG.p₂ × ZMod BG.p₃))
        (fun p ↦ f (BG.crtEquiv.symm (a₁, p)))
    _ = (PMF.uniformOfFintype (ZMod BG.p₁ × ZMod BG.p₂ × ZMod BG.p₃)).bind
          (fun t ↦ f (BG.crtEquiv.symm t)) :=
      PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.refl (ZMod BG.p₁ × (ZMod BG.p₂ × ZMod BG.p₃)))
        (fun t ↦ f (BG.crtEquiv.symm t))
    _ = BG.uniformZN.bind f :=
      PMF.uniformOfFintype_bind_bijective BG.crtEquiv.symm.bijective fun _ ↦ rfl

/-- First coordinate of `crtEquiv.symm`. -/
@[simp] theorem crt₁_crtEquiv_symm (a₁ : ZMod BG.p₁) (a₂ : ZMod BG.p₂) (a₃ : ZMod BG.p₃) :
    BG.crt₁ (BG.crtEquiv.symm (a₁, a₂, a₃)) = a₁ := by
  have h := BG.crtEquiv_apply (BG.crtEquiv.symm (a₁, a₂, a₃))
  rw [RingEquiv.apply_symm_apply] at h
  exact (Prod.mk.inj h).1.symm

/-- Second coordinate of `crtEquiv.symm`. -/
@[simp] theorem crt₂_crtEquiv_symm (a₁ : ZMod BG.p₁) (a₂ : ZMod BG.p₂) (a₃ : ZMod BG.p₃) :
    BG.crt₂ (BG.crtEquiv.symm (a₁, a₂, a₃)) = a₂ := by
  have h := BG.crtEquiv_apply (BG.crtEquiv.symm (a₁, a₂, a₃))
  rw [RingEquiv.apply_symm_apply] at h
  exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm

/-- Third coordinate of `crtEquiv.symm`. -/
@[simp] theorem crt₃_crtEquiv_symm (a₁ : ZMod BG.p₁) (a₂ : ZMod BG.p₂) (a₃ : ZMod BG.p₃) :
    BG.crt₃ (BG.crtEquiv.symm (a₁, a₂, a₃)) = a₃ := by
  have h := BG.crtEquiv_apply (BG.crtEquiv.symm (a₁, a₂, a₃))
  rw [RingEquiv.apply_symm_apply] at h
  exact (Prod.mk.inj (Prod.mk.inj h).2).2.symm

/-- `gpow` preserves membership in `G_{p₁}`. -/
theorem gpow_mem_Gp₁ {x : BG.G} (hx : x ∈ BG.Gp₁) (a : ZMod BG.N) : BG.gpow x a ∈ BG.Gp₁ :=
  Subgroup.pow_mem BG.Gp₁ hx a.val

/-- `gpow` preserves membership in `G_{p₂}`. -/
theorem gpow_mem_Gp₂ {x : BG.G} (hx : x ∈ BG.Gp₂) (a : ZMod BG.N) : BG.gpow x a ∈ BG.Gp₂ :=
  Subgroup.pow_mem BG.Gp₂ hx a.val

/-- `gpow` preserves membership in `G_{p₃}`. -/
theorem gpow_mem_Gp₃ {x : BG.G} (hx : x ∈ BG.Gp₃) (a : ZMod BG.N) : BG.gpow x a ∈ BG.Gp₃ :=
  Subgroup.pow_mem BG.Gp₃ hx a.val

/-- Pushing `uniformZN` through `gpow g₁` gives `uniformGp₁`. -/
theorem map_gpow_g₁_uniformZN : BG.uniformZN.map (BG.gpow BG.g₁) = BG.uniformGp₁ := by
  rw [PMF.map, uniformZN_bind_crt, uniformGp₁, PMF.map]
  congr 1; funext a₁
  simp only [Function.comp_def, BG.gpow_eq_pow_crt₁ BG.g₁_mem_Gp₁, crt₁_crtEquiv_symm,
    PMF.bind_const]

/-- Pushing `uniformZN` through `gpow g₂` gives `uniformGp₂`. -/
theorem map_gpow_g₂_uniformZN : BG.uniformZN.map (BG.gpow BG.g₂) = BG.uniformGp₂ := by
  rw [PMF.map, uniformZN_bind_crt, uniformGp₂, PMF.map]
  simp only [Function.comp_def, BG.gpow_eq_pow_crt₂ BG.g₂_mem_Gp₂, crt₂_crtEquiv_symm,
    PMF.bind_const]

/-- Pushing `uniformZN` through `gpow g₃` gives `uniformGp₃`. -/
theorem map_gpow_g₃_uniformZN : BG.uniformZN.map (BG.gpow BG.g₃) = BG.uniformGp₃ := by
  rw [PMF.map, uniformZN_bind_crt, uniformGp₃, PMF.map]
  simp only [Function.comp_def, BG.gpow_eq_pow_crt₃ BG.g₃_mem_Gp₃, crt₃_crtEquiv_symm,
    PMF.bind_const]

/-- Every element of `G_{p₃}` is a power of `g₃`. -/
theorem exists_pow_g₃_of_mem_Gp₃ {y : BG.G} (hy : y ∈ BG.Gp₃) :
    ∃ a₃ : ZMod BG.p₃, y = BG.g₃ ^ a₃.val := by
  obtain ⟨⟨a₁, a₂, a₃⟩, ht⟩ := BG.decomp_bijective.surjective y
  dsimp only at ht
  refine ⟨a₃, ?_⟩
  have h12 : BG.g₁ ^ a₁.val * BG.g₂ ^ a₂.val = 1 := by
    have hp3 : y ^ BG.p₃ = 1 := hy
    have hg3p : (BG.g₃ ^ a₃.val) ^ BG.p₃ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, show BG.g₃ ^ BG.p₃ = 1 from BG.g₃_mem_Gp₃, one_pow]
    rw [← ht, mul_pow, mul_pow, hg3p, mul_one, ← pow_mul, ← pow_mul] at hp3
    have h1 : BG.g₁ ^ a₁.val = 1 := by
      have hq := congrArg (· ^ BG.p₂) hp3
      have hg2p : (BG.g₂ ^ (a₂.val * BG.p₃)) ^ BG.p₂ = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, show BG.g₂ ^ BG.p₂ = 1 from BG.g₂_mem_Gp₂, one_pow]
      rw [mul_pow, hg2p, mul_one, one_pow, ← pow_mul, mul_assoc] at hq
      have hdvd : BG.p₁ ∣ a₁.val * (BG.p₃ * BG.p₂) := by
        have hord := orderOf_dvd_of_pow_eq_one hq
        rwa [BG.orderOf_g₁] at hord
      have hcop : Nat.Coprime BG.p₁ (BG.p₃ * BG.p₂) :=
        BG.coprime_p₁_p₃.mul_right BG.coprime_p₁_p₂
      obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right hdvd
      rw [hk, pow_mul, show BG.g₁ ^ BG.p₁ = 1 from BG.g₁_mem_Gp₁, one_pow]
    have h2 : BG.g₂ ^ a₂.val = 1 := by
      have hg1p : BG.g₁ ^ (a₁.val * BG.p₃) = 1 := by rw [pow_mul, h1, one_pow]
      rw [hg1p, one_mul] at hp3
      have hdvd : BG.p₂ ∣ a₂.val * BG.p₃ := by
        have hord := orderOf_dvd_of_pow_eq_one hp3
        rwa [BG.orderOf_g₂] at hord
      obtain ⟨k, hk⟩ := BG.coprime_p₂_p₃.dvd_of_dvd_mul_right hdvd
      rw [hk, pow_mul, show BG.g₂ ^ BG.p₂ = 1 from BG.g₂_mem_Gp₂, one_pow]
    rw [h1, h2, one_mul]
  rw [← ht, h12, one_mul]

/-- Every element of `G_{p₁}` is a power of `g₁`. -/
theorem exists_pow_g₁_of_mem_Gp₁ {x : BG.G} (hx : x ∈ BG.Gp₁) :
    ∃ a₁ : ZMod BG.p₁, x = BG.g₁ ^ a₁.val := by
  obtain ⟨⟨a₁, a₂, a₃⟩, ht⟩ := BG.decomp_bijective.surjective x
  dsimp only at ht
  refine ⟨a₁, ?_⟩
  have h23 : BG.g₂ ^ a₂.val * BG.g₃ ^ a₃.val = 1 := by
    have hp1 : x ^ BG.p₁ = 1 := hx
    have hg1p : (BG.g₁ ^ a₁.val) ^ BG.p₁ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, show BG.g₁ ^ BG.p₁ = 1 from BG.g₁_mem_Gp₁, one_pow]
    rw [← ht, mul_pow, mul_pow, hg1p, one_mul, ← pow_mul, ← pow_mul] at hp1
    have h2 : BG.g₂ ^ a₂.val = 1 := by
      have hq := congrArg (· ^ BG.p₃) hp1
      have hg3p : (BG.g₃ ^ (a₃.val * BG.p₁)) ^ BG.p₃ = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, show BG.g₃ ^ BG.p₃ = 1 from BG.g₃_mem_Gp₃, one_pow]
      rw [mul_pow, hg3p, mul_one, one_pow, ← pow_mul, mul_assoc] at hq
      have hdvd : BG.p₂ ∣ a₂.val * (BG.p₁ * BG.p₃) := by
        have hord := orderOf_dvd_of_pow_eq_one hq
        rwa [BG.orderOf_g₂] at hord
      have hcop : Nat.Coprime BG.p₂ (BG.p₁ * BG.p₃) :=
        BG.coprime_p₁_p₂.symm.mul_right BG.coprime_p₂_p₃
      obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right hdvd
      rw [hk, pow_mul, show BG.g₂ ^ BG.p₂ = 1 from BG.g₂_mem_Gp₂, one_pow]
    have h3 : BG.g₃ ^ a₃.val = 1 := by
      have hg2p : BG.g₂ ^ (a₂.val * BG.p₁) = 1 := by rw [pow_mul, h2, one_pow]
      rw [hg2p, one_mul] at hp1
      have hdvd : BG.p₃ ∣ a₃.val * BG.p₁ := by
        have hord := orderOf_dvd_of_pow_eq_one hp1
        rwa [BG.orderOf_g₃] at hord
      obtain ⟨k, hk⟩ := BG.coprime_p₁_p₃.symm.dvd_of_dvd_mul_right hdvd
      rw [hk, pow_mul, show BG.g₃ ^ BG.p₃ = 1 from BG.g₃_mem_Gp₃, one_pow]
    rw [h2, h3, one_mul]
  rw [← ht, mul_assoc, h23, mul_one]

/-- Multiplying a uniform draw in `G_{p₃}` by any element of `G_{p₃}` preserves `uniformGp₃`. -/
theorem map_mul_uniformGp₃ {y : BG.G} (hy : y ∈ BG.Gp₃) :
    BG.uniformGp₃.map (fun z ↦ y * z) = BG.uniformGp₃ := by
  obtain ⟨a₃, rfl⟩ := BG.exists_pow_g₃_of_mem_Gp₃ hy
  rw [uniformGp₃, PMF.map_comp, PMF.map, PMF.map]
  have hfun : ∀ z : ZMod BG.p₃, BG.g₃ ^ a₃.val * BG.g₃ ^ z.val = BG.g₃ ^ (a₃ + z).val :=
    fun z => (pow_zmod_add BG.g₃_mem_Gp₃ a₃ z).symm
  simp only [Function.comp_def, hfun]
  exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft a₃) (fun z ↦ PMF.pure (BG.g₃ ^ z.val))

/-- Multiplying a uniform draw in `G_{p₃}` on the right by any element of `G_{p₃}` preserves
`uniformGp₃`. -/
theorem map_mul_right_uniformGp₃ {y : BG.G} (hy : y ∈ BG.Gp₃) :
    BG.uniformGp₃.map (fun z ↦ z * y) = BG.uniformGp₃ := by
  simpa only [mul_comm] using BG.map_mul_uniformGp₃ hy

/-- `uniformGp₃.bind` is invariant under left-multiplication by an element of `G_{p₃}`. -/
theorem uniformGp₃_bind_mul_left {γ : Type*} {y : BG.G} (hy : y ∈ BG.Gp₃) (f : BG.G → PMF γ) :
    BG.uniformGp₃.bind (fun z ↦ f (y * z)) = BG.uniformGp₃.bind f := by
  conv_rhs => rw [← BG.map_mul_uniformGp₃ hy]
  rw [PMF.bind_map]
  rfl

/-- `uniformGp₃.bind` is invariant under right-multiplication by an element of `G_{p₃}`. -/
theorem uniformGp₃_bind_mul_right {γ : Type*} {y : BG.G} (hy : y ∈ BG.Gp₃) (f : BG.G → PMF γ) :
    BG.uniformGp₃.bind (fun z ↦ f (z * y)) = BG.uniformGp₃.bind f := by
  conv_rhs => rw [← BG.map_mul_right_uniformGp₃ hy]
  rw [PMF.bind_map]
  rfl

end CompositeBilinearGroup

/-! ### Subgroup Decision (SD) and General Subgroup Decision (GSD) Assumptions -/

/-- The challenge tuple `D = (g₁, g₃)` and challenge element `Z` of the Subgroup Decision (SD)
assumption (`main.tex:354-367`). The group description `(N, G, G_T, e)` is fixed in `BG`. -/
structure SDInstance (BG : CompositeBilinearGroup) where
  /-- Generator `g₁` of `G_{p₁}`. -/
  g₁ : BG.G
  /-- Generator `g₃` of `G_{p₃}`. -/
  g₃ : BG.G
  /-- Challenge element `Z`, drawn from either `G_{p₁}` or `G_{p₁ p₂}`. -/
  Z : BG.G

/-- A distinguisher for the Subgroup Decision assumption over `BG`. -/
abbrev SDDistinguisher (BG : CompositeBilinearGroup) : Type := SDInstance BG → PMF Bool

/-- Left SD experiment (`Z = Z₀ = X₁ ← G_{p₁}`), outputting the distinguisher's bit
(`main.tex:360-366`). -/
@[expose] noncomputable def sdGame0 (BG : CompositeBilinearGroup) (A : SDDistinguisher BG) : Game :=
  BG.uniformGp₁.bind fun X₁ ↦ A ⟨BG.g₁, BG.g₃, X₁⟩

/-- Expansion of `sdGame0` as a bind over `BG.uniformGp₁`. -/
theorem sdGame0_eq_bind (BG : CompositeBilinearGroup) (A : SDDistinguisher BG) :
    sdGame0 BG A = BG.uniformGp₁.bind fun X₁ ↦ A ⟨BG.g₁, BG.g₃, X₁⟩ :=
  rfl

/-- Right SD experiment (`Z = Z₁ = X₁ * R₁` with `X₁ ← G_{p₁}, R₁ ← G_{p₂}`), outputting the
distinguisher's bit (`main.tex:361-366`). -/
@[expose] noncomputable def sdGame1 (BG : CompositeBilinearGroup) (A : SDDistinguisher BG) : Game :=
  BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₂.bind fun R₁ ↦ A ⟨BG.g₁, BG.g₃, X₁ * R₁⟩

/-- Expansion of `sdGame1` as nested binds over `BG.uniformGp₁` and `BG.uniformGp₂`. -/
theorem sdGame1_eq_bind (BG : CompositeBilinearGroup) (A : SDDistinguisher BG) :
    sdGame1 BG A =
      BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₂.bind fun R₁ ↦ A ⟨BG.g₁, BG.g₃, X₁ * R₁⟩ :=
  rfl

/-- The Subgroup Decision advantage
`Adv_A^{SD} = |Pr[A(D, Z₀) = 0] - Pr[A(D, Z₁) = 0]|` (`main.tex:363-364`).
Since `Pr[g = false] = 1 - Pr[g = true]`, this equals
`Game.advantage (sdGame0 BG A) (sdGame1 BG A)`. -/
@[expose] noncomputable def sdAdvantage (BG : CompositeBilinearGroup) (A : SDDistinguisher BG) :
    ℝ≥0 :=
  Game.advantage (sdGame0 BG A) (sdGame1 BG A)

/-- Characterization of `sdAdvantage` as `Game.advantage` between `sdGame0` and `sdGame1`. -/
theorem sdAdvantage_eq_advantage (BG : CompositeBilinearGroup) (A : SDDistinguisher BG) :
    sdAdvantage BG A = Game.advantage (sdGame0 BG A) (sdGame1 BG A) :=
  rfl

/-- `sdAdvantage` equals the exact `|Pr[A(D, Z₀) = false] - Pr[A(D, Z₁) = false]|` formula in
`main.tex:363-364`. -/
theorem coe_sdAdvantage_eq_failProbability (BG : CompositeBilinearGroup) (A : SDDistinguisher BG) :
    (sdAdvantage BG A : ℝ) =
      |(Game.failProbability (sdGame0 BG A) : ℝ) - Game.failProbability (sdGame1 BG A)| := by
  rw [sdAdvantage, Game.coe_advantage, Game.failProbability_eq, Game.failProbability_eq,
    NNReal.coe_sub (Game.succProbability_le_one _),
    NNReal.coe_sub (Game.succProbability_le_one _), NNReal.coe_one, sub_sub_sub_cancel_left,
    abs_sub_comm]

/-- The challenge tuple `D = (g₁, g₃, X₁ R₁, R₂ Y₁)` and challenge element `Z` of the General
Subgroup Decision (GSD) assumption (`main.tex:369-382`). -/
structure GSDInstance (BG : CompositeBilinearGroup) where
  /-- Generator `g₁` of `G_{p₁}`. -/
  g₁ : BG.G
  /-- Generator `g₃` of `G_{p₃}`. -/
  g₃ : BG.G
  /-- Element `X₁ * R₁ ∈ G_{p₁ p₂}`. -/
  T₁ : BG.G
  /-- Element `R₂ * Y₁ ∈ G_{p₂ p₃}`. -/
  T₂ : BG.G
  /-- Challenge element `Z`, drawn from either `G_{p₁ p₃}` or `G_{p₁ p₂ p₃}`. -/
  Z : BG.G

/-- A distinguisher for the General Subgroup Decision assumption over `BG`. -/
abbrev GSDDistinguisher (BG : CompositeBilinearGroup) : Type := GSDInstance BG → PMF Bool

/-- Left GSD experiment (`Z = Z₀ = X₂ * Y₂ ∈ G_{p₁ p₃}`, `main.tex:374-381`). -/
@[expose] noncomputable def gsdGame0 (BG : CompositeBilinearGroup) (A : GSDDistinguisher BG) :
    Game :=
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₁.bind fun X₂ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  BG.uniformGp₂.bind fun R₂ ↦
  BG.uniformGp₃.bind fun Y₁ ↦
  BG.uniformGp₃.bind fun Y₂ ↦
    A ⟨BG.g₁, BG.g₃, X₁ * R₁, R₂ * Y₁, X₂ * Y₂⟩

/-- Expansion of `gsdGame0` as nested subgroup binds. -/
theorem gsdGame0_eq_bind (BG : CompositeBilinearGroup) (A : GSDDistinguisher BG) :
    gsdGame0 BG A =
      BG.uniformGp₁.bind fun X₁ ↦
      BG.uniformGp₁.bind fun X₂ ↦
      BG.uniformGp₂.bind fun R₁ ↦
      BG.uniformGp₂.bind fun R₂ ↦
      BG.uniformGp₃.bind fun Y₁ ↦
      BG.uniformGp₃.bind fun Y₂ ↦
        A ⟨BG.g₁, BG.g₃, X₁ * R₁, R₂ * Y₁, X₂ * Y₂⟩ :=
  rfl

/-- Right GSD experiment (`Z = Z₁ = X₂ * R₃ * Y₂ ∈ G_{p₁ p₂ p₃}`, `main.tex:374-381`). -/
@[expose] noncomputable def gsdGame1 (BG : CompositeBilinearGroup) (A : GSDDistinguisher BG) :
    Game :=
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₁.bind fun X₂ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  BG.uniformGp₂.bind fun R₂ ↦
  BG.uniformGp₂.bind fun R₃ ↦
  BG.uniformGp₃.bind fun Y₁ ↦
  BG.uniformGp₃.bind fun Y₂ ↦
    A ⟨BG.g₁, BG.g₃, X₁ * R₁, R₂ * Y₁, X₂ * R₃ * Y₂⟩

/-- Expansion of `gsdGame1` as nested subgroup binds. -/
theorem gsdGame1_eq_bind (BG : CompositeBilinearGroup) (A : GSDDistinguisher BG) :
    gsdGame1 BG A =
      BG.uniformGp₁.bind fun X₁ ↦
      BG.uniformGp₁.bind fun X₂ ↦
      BG.uniformGp₂.bind fun R₁ ↦
      BG.uniformGp₂.bind fun R₂ ↦
      BG.uniformGp₂.bind fun R₃ ↦
      BG.uniformGp₃.bind fun Y₁ ↦
      BG.uniformGp₃.bind fun Y₂ ↦
        A ⟨BG.g₁, BG.g₃, X₁ * R₁, R₂ * Y₁, X₂ * R₃ * Y₂⟩ :=
  rfl

/-- The General Subgroup Decision advantage
`Adv_A^{GSD} = |Pr[A(D, Z₀) = 0] - Pr[A(D, Z₁) = 0]|` (`main.tex:378-379`). -/
@[expose] noncomputable def gsdAdvantage (BG : CompositeBilinearGroup) (A : GSDDistinguisher BG) :
    ℝ≥0 :=
  Game.advantage (gsdGame0 BG A) (gsdGame1 BG A)

/-- `gsdAdvantage` equals the exact `|Pr[A(D, Z₀) = false] - Pr[A(D, Z₁) = false]|` formula in
`main.tex:378-379`. -/
theorem coe_gsdAdvantage_eq_failProbability (BG : CompositeBilinearGroup)
    (A : GSDDistinguisher BG) :
    (gsdAdvantage BG A : ℝ) =
      |(Game.failProbability (gsdGame0 BG A) : ℝ) - Game.failProbability (gsdGame1 BG A)| := by
  rw [gsdAdvantage, Game.coe_advantage, Game.failProbability_eq, Game.failProbability_eq,
    NNReal.coe_sub (Game.succProbability_le_one _),
    NNReal.coe_sub (Game.succProbability_le_one _), NNReal.coe_one, sub_sub_sub_cancel_left,
    abs_sub_comm]

/-- Asymptotic Subgroup Decision assumption over a family of composite-order bilinear groups for a
class `Admissible` of distinguisher families (`main.tex:354-367`). -/
@[expose] def SDAssumption (BG : ℕ → CompositeBilinearGroup)
    (Admissible : (∀ n, SDDistinguisher (BG n)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n ↦ sdGame0 (BG n) (A n))
    (fun A n ↦ sdGame1 (BG n) (A n))
    Admissible

/-- Asymptotic General Subgroup Decision assumption over a family of composite-order bilinear
groups for a class `Admissible` of distinguisher families (`main.tex:369-382`). -/
@[expose] def GSDAssumption (BG : ℕ → CompositeBilinearGroup)
    (Admissible : (∀ n, GSDDistinguisher (BG n)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n ↦ gsdGame0 (BG n) (A n))
    (fun A n ↦ gsdGame1 (BG n) (A n))
    Admissible

/-! ### Concrete Non-Degenerate Instantiation -/

/-- Helper: in `Multiplicative (ZMod N)`, the element `ofAdd 1` has order `N`. -/
private theorem orderOf_multiplicative_one {N : ℕ} [NeZero N] :
    orderOf (Multiplicative.ofAdd (1 : ZMod N)) = N := by
  have h1 : ∀ k : ℕ, Multiplicative.ofAdd (1 : ZMod N) ^ k =
      Multiplicative.ofAdd ((k : ZMod N)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      apply Multiplicative.toAdd.injective
      simp
  have hpow : Multiplicative.ofAdd (1 : ZMod N) ^ N = 1 := by
    rw [h1, ZMod.natCast_self]; rfl
  have hdvd : orderOf (Multiplicative.ofAdd (1 : ZMod N)) ∣ N :=
    orderOf_dvd_of_pow_eq_one hpow
  have hge : N ≤ orderOf (Multiplicative.ofAdd (1 : ZMod N)) := by
    have hord := pow_orderOf_eq_one (x := Multiplicative.ofAdd (1 : ZMod N))
    rw [h1] at hord
    have hz : ((orderOf (Multiplicative.ofAdd (1 : ZMod N)) : ℕ) : ZMod N) = 0 :=
      Multiplicative.ofAdd.injective hord
    have hNdvd : N ∣ orderOf (Multiplicative.ofAdd (1 : ZMod N)) :=
      (ZMod.natCast_eq_zero_iff _ N).mp hz
    exact Nat.le_of_dvd (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨N, NeZero.pos N, hpow⟩)) hNdvd
  exact Nat.le_antisymm (Nat.le_of_dvd (NeZero.pos N) hdvd) hge

/-- Bilinear pairing `e(ofAdd x, ofAdd y) = ofAdd (x * y)` on `Multiplicative (ZMod N)`. -/
def zmodPairing (N : ℕ) :
    Multiplicative (ZMod N) →* (Multiplicative (ZMod N) →* Multiplicative (ZMod N)) where
  toFun x :=
    { toFun := fun y ↦ Multiplicative.ofAdd (Multiplicative.toAdd x * Multiplicative.toAdd y)
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by simp [mul_add] }
  map_one' := by ext y; simp
  map_mul' := fun x₁ x₂ ↦ by ext y; simp [add_mul]

/-- Concrete, non-degenerate `CompositeBilinearGroup` on `Multiplicative (ZMod (p₁ * p₂ * p₃))`
for any triple of pairwise distinct primes `p₁, p₂, p₃`. -/
@[expose] def zmodBilinearGroup (p₁ p₂ p₃ : ℕ) (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hp₃ : Nat.Prime p₃) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    CompositeBilinearGroup :=
  let _ : NeZero (p₁ * p₂ * p₃) :=
    ⟨mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero⟩
  { p₁ := p₁
    p₂ := p₂
    p₃ := p₃
    prime_p₁ := hp₁
    prime_p₂ := hp₂
    prime_p₃ := hp₃
    p₁_ne_p₂ := h₁₂
    p₁_ne_p₃ := h₁₃
    p₂_ne_p₃ := h₂₃
    G := Multiplicative (ZMod (p₁ * p₂ * p₃))
    GT := Multiplicative (ZMod (p₁ * p₂ * p₃))
    card_G := by simp
    card_GT := by simp
    e := zmodPairing (p₁ * p₂ * p₃)
    gen := Multiplicative.ofAdd 1
    orderOf_e_gen := by
      have he : zmodPairing (p₁ * p₂ * p₃) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
          Multiplicative.ofAdd 1 := by simp [zmodPairing]
      rw [he]
      exact orderOf_multiplicative_one
    g₁ := Multiplicative.ofAdd (1 : ZMod (p₁ * p₂ * p₃)) ^ (p₂ * p₃)
    g₂ := Multiplicative.ofAdd (1 : ZMod (p₁ * p₂ * p₃)) ^ (p₁ * p₃)
    g₃ := Multiplicative.ofAdd (1 : ZMod (p₁ * p₂ * p₃)) ^ (p₁ * p₂)
    orderOf_g₁ := by
      rw [orderOf_pow (Multiplicative.ofAdd (1 : ZMod (p₁ * p₂ * p₃))),
        orderOf_multiplicative_one]
      have hgcd : Nat.gcd (p₁ * p₂ * p₃) (p₂ * p₃) = p₂ * p₃ := by
        rw [mul_assoc]
        exact Nat.gcd_eq_right (dvd_mul_left _ _)
      rw [hgcd, mul_assoc, Nat.mul_div_cancel _ (mul_pos hp₂.pos hp₃.pos)]
    orderOf_g₂ := by
      rw [orderOf_pow (Multiplicative.ofAdd (1 : ZMod (p₁ * p₂ * p₃))),
        orderOf_multiplicative_one]
      have hgcd : Nat.gcd (p₁ * p₂ * p₃) (p₁ * p₃) = p₁ * p₃ := by
        rw [show p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) by ring]
        exact Nat.gcd_eq_right (dvd_mul_left _ _)
      rw [hgcd, show p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) by ring,
        Nat.mul_div_cancel _ (mul_pos hp₁.pos hp₃.pos)]
    orderOf_g₃ := by
      rw [orderOf_pow (Multiplicative.ofAdd (1 : ZMod (p₁ * p₂ * p₃))),
        orderOf_multiplicative_one]
      have hgcd : Nat.gcd (p₁ * p₂ * p₃) (p₁ * p₂) = p₁ * p₂ :=
        Nat.gcd_eq_right (dvd_mul_right _ _)
      rw [hgcd, Nat.mul_div_cancel_left _ (mul_pos hp₁.pos hp₂.pos)] }

end Papers.arxiv_2505_17527

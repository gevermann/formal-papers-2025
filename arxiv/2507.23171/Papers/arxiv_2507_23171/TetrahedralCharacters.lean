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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.CharacterTable.Table
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Tetrahedral Presentations, Conjugacy Classes, and Character Tables
Formalization of $P'_{8 \cdot 3^k}$ (presentation, $Q_8 \rtimes \mathbf{C}_{3^k}$, $k = 1$ binary
tetrahedral isomorphism, abelianization, conjugacy classes, irreps $\alpha_j, \varrho_j,
\varsigma_s$, smallness of $\varrho_1$, $\varsigma_{3^{k-1}+s} \cong \varsigma_s$, and
character table) from Cisneros-Molina & Tosun, *"McKay quivers of small finite subgroups of
$GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms.

## Source correspondence
* `definition`, `eq:271bf2`, `lem:Ab.P`, `consequences-of-the-relations`, `eq:907aee`–`eq:4a1c10`:
  `TetraPresented`, `tetraPresentedEquivSemidirect`, `tetraPresentedOneEquivBinaryTetrahedral`,
  `abelianizationTetraEquiv`, `tetra_eq_yxy`..`tetraY_conj_tetraZ`.
* `conjugacy-classes.P`, `eq:81d8c1`, `eq:4eeb11`, `lem:394310`, `eq:1f7a51`, `eq:5a5486`:
  `tetraZ_cube_conj`..`tetraY_conj_tetraZ_zpow`, `tetraClassOne`..`Six`, `tetraConjClassesEquiv`.
* `irreducible-representations.P`, `eq:2drPp83k`, `eq:3drPp83k`, `eq:ch.val.vss`,
  `prop:3-dim.iso`, `tab:CT.P`: `tetraAlpha`, `tetraRho`, `tetraRho_small`, `tetraVarsigma`,
  `tetraVarsigma_add_equiv`, `tetraIrreducibleCharactersEquiv`, `tetra_character_table`.
-/

public section

namespace Papers.arxiv_2507_23171

open Multiplicative (ofAdd toAdd)
open SemidirectProduct (inl inr)
open TauCeti (card_irreducibleCharacters character_mem_irreducibleCharacters
  irreducibleCharacters)
open TauCeti.ClassFunction (characterPairing characterPairing_ofCharacter
  characterPairing_ofCharacter_eq_finrank ofCharacter)
open scoped Quaternion

private theorem tetra_bij_of_inj {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hf : Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f :=
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simpa [← Nat.card_eq_fintype_card]⟩
private theorem tetra_bij_of_surj {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hf : Function.Surjective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f :=
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, by simpa [← Nat.card_eq_fintype_card]⟩
private def tetraZModHom {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicative (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    change Additive.ofMul (g ^ (n : ℤ)) = 0; rw [zpow_natCast, hg]; rfl⟩)
private theorem tetraZModHom_natCast {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1)
    (m : ℕ) : tetraZModHom n g hg (ofAdd (m : ZMod n)) = g ^ m := by
  have hi (z : ℤ) : tetraZModHom n g hg (ofAdd (z : ZMod n)) = g ^ z := by
    change Additive.toMul (ZMod.lift n _ (z : ZMod n)) = g ^ z; rw [ZMod.lift_coe]; rfl
  simpa using hi m
@[simp] private theorem tetraZModHom_one {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    tetraZModHom n g hg (ofAdd 1) = g := by simpa using tetraZModHom_natCast n g hg 1
private theorem tetraZMod_hom_ext {H : Type*} [Group H] {n : ℕ}
    {f g : Multiplicative (ZMod n) →* H} (h : f (ofAdd 1) = g (ofAdd 1)) : f = g :=
  MonoidHom.ext fun m ↦ by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective m.toAdd
    rw [show m = ofAdd 1 ^ z by rw [← ofAdd_zsmul, zsmul_one, hz, ofAdd_toAdd], map_zpow,
      map_zpow, h]
private theorem three_pow_split {k : ℕ} (hk : 1 ≤ k) : 3 * 3 ^ (k - 1) = 3 ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
private theorem q8_a (i : ZMod 4) : (.a i : QuaternionGroup 2) = .a 1 ^ i.val := by
  revert i; decide
private theorem q8_xa (i : ZMod 4) : (.xa i : QuaternionGroup 2) = .xa 0 * .a 1 ^ i.val := by
  revert i; decide
private theorem q8_hom_eq {G : Type*} [Group G] {f g : QuaternionGroup 2 →* G}
    (ha : f (.a 1) = g (.a 1)) (hxa : f (.xa 0) = g (.xa 0)) : f = g := by
  ext q; rcases q with i | i
  · rw [q8_a i, map_pow, map_pow, ha]
  · rw [q8_xa i, map_mul, map_mul, map_pow, map_pow, ha, hxa]

/-! ### Roots of Unity $\zeta_3$ and $\zeta_{3^k}$ -/
/-- The primitive cube root of unity $\zeta_3 = \exp(2\pi i / 3)$. -/
noncomputable def tetraOmega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
theorem tetraOmega3_def : tetraOmega3 = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl
/-- The primitive $3^k$-th root of unity $\zeta_{3^k} = \exp(2\pi i / 3^k)$. -/
noncomputable def tetraZeta (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 ^ k : ℕ))
theorem tetraZeta_def (k : ℕ) :
    tetraZeta k = Complex.exp (2 * Real.pi * Complex.I / (3 ^ k : ℕ)) := by rfl
theorem isPrimitiveRoot_tetraZeta (k : ℕ) : IsPrimitiveRoot (tetraZeta k) (3 ^ k) :=
  Complex.isPrimitiveRoot_exp (3 ^ k) (pow_ne_zero k (by decide))
@[simp] theorem tetraZeta_ne_zero (k : ℕ) : tetraZeta k ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem tetraZeta_pow_self (k : ℕ) : tetraZeta k ^ (3 ^ k) = 1 :=
  (isPrimitiveRoot_tetraZeta k).pow_eq_one
@[simp] theorem tetraOmega3_cube : tetraOmega3 ^ 3 = 1 := by
  simpa [tetraOmega3, tetraZeta] using tetraZeta_pow_self 1
theorem tetraOmega3_sq_add_add_one : tetraOmega3 ^ 2 + tetraOmega3 + 1 = 0 :=
  (mul_eq_zero.mp (show (tetraOmega3 - 1) * (tetraOmega3 ^ 2 + tetraOmega3 + 1) = 0 by
    linear_combination tetraOmega3_cube)).resolve_left (sub_ne_zero.mpr
    (IsPrimitiveRoot.ne_one (by simpa [tetraOmega3, tetraZeta] using isPrimitiveRoot_tetraZeta 1)
      (by decide)))

/-! ### Presentation and Relation Consequences of `P'_{8·3^k}` -/
/-- Defining relators of $P'_{8 \cdot 3^k}$ on `Fin 3` ($0 \mapsto x, 1 \mapsto y, 2 \mapsto z$).
-/
def tetraRels (k : ℕ) : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 0 ^ 2 * ((FreeGroup.of 0 * FreeGroup.of 1) ^ 2)⁻¹,
   (FreeGroup.of 0 * FreeGroup.of 1) ^ 2 * (FreeGroup.of 1 ^ 2)⁻¹,
   FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹,
   FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹,
   FreeGroup.of 2 ^ (3 ^ k)}
/-- The presented group $P'_{8 \cdot 3^k}$. -/
abbrev TetraPresented (k : ℕ) : Type := PresentedGroup (tetraRels k)
/-- Generator $x$ of `TetraPresented k`. -/
def tetraX (k : ℕ) : TetraPresented k := PresentedGroup.of 0
/-- Generator $y$ of `TetraPresented k`. -/
def tetraY (k : ℕ) : TetraPresented k := PresentedGroup.of 1
/-- Generator $z$ of `TetraPresented k`. -/
def tetraZ (k : ℕ) : TetraPresented k := PresentedGroup.of 2
private theorem tetra_mk_eq {k : ℕ} {a b : FreeGroup (Fin 3)} (h : a * b⁻¹ ∈ tetraRels k) :
    PresentedGroup.mk (tetraRels k) a = PresentedGroup.mk (tetraRels k) b :=
  mul_inv_eq_one.mp (by rw [← map_inv, ← map_mul]; exact PresentedGroup.one_of_mem h)
theorem tetraX_sq_eq_mul_sq (k : ℕ) : tetraX k ^ 2 = (tetraX k * tetraY k) ^ 2 := by
  simpa [tetraX, tetraY, PresentedGroup.of, ← map_mul, ← map_pow] using
    tetra_mk_eq (k := k) (by simp [tetraRels])
theorem tetraMul_sq_eq_tetraY_sq (k : ℕ) : (tetraX k * tetraY k) ^ 2 = tetraY k ^ 2 := by
  simpa [tetraX, tetraY, PresentedGroup.of, ← map_mul, ← map_pow] using
    tetra_mk_eq (k := k) (by simp [tetraRels])
theorem tetraX_sq_eq_tetraY_sq (k : ℕ) : tetraX k ^ 2 = tetraY k ^ 2 :=
  (tetraX_sq_eq_mul_sq k).trans (tetraMul_sq_eq_tetraY_sq k)
theorem tetraZ_conj_tetraX (k : ℕ) : tetraZ k * tetraX k * (tetraZ k)⁻¹ = tetraY k := by
  simpa [tetraX, tetraY, tetraZ, PresentedGroup.of, ← map_mul, ← map_inv] using
    tetra_mk_eq (k := k) (by simp [tetraRels])
theorem tetraZ_conj_tetraY (k : ℕ) :
    tetraZ k * tetraY k * (tetraZ k)⁻¹ = tetraX k * tetraY k := by
  simpa [tetraX, tetraY, tetraZ, PresentedGroup.of, ← map_mul, ← map_inv] using
    tetra_mk_eq (k := k) (by simp [tetraRels])
@[simp] theorem tetraZ_pow (k : ℕ) : tetraZ k ^ (3 ^ k) = 1 := by
  simpa [tetraZ, PresentedGroup.of, ← map_pow] using
    PresentedGroup.one_of_mem (show FreeGroup.of 2 ^ (3 ^ k) ∈ tetraRels k by simp [tetraRels])
section Lift
variable {G : Type*} [Group G] {k : ℕ} (gx gy gz : G) (h1 : gx ^ 2 = (gx * gy) ^ 2)
  (h2 : (gx * gy) ^ 2 = gy ^ 2) (h3 : gz * gx * gz⁻¹ = gy) (h4 : gz * gy * gz⁻¹ = gx * gy)
  (h5 : gz ^ (3 ^ k) = 1)
/-- Universal-property constructor for homomorphisms out of `TetraPresented k`. -/
def tetraPresentedLift : TetraPresented k →* G := PresentedGroup.toGroup (f := ![gx, gy, gz])
  (by rintro w (rfl | rfl | rfl | rfl | rfl) <;> simp [h1, h2, h3, h4, h5])
@[simp] theorem tetraPresentedLift_x :
    tetraPresentedLift gx gy gz h1 h2 h3 h4 h5 (tetraX k) = gx := PresentedGroup.toGroup.of _
@[simp] theorem tetraPresentedLift_y :
    tetraPresentedLift gx gy gz h1 h2 h3 h4 h5 (tetraY k) = gy := PresentedGroup.toGroup.of _
@[simp] theorem tetraPresentedLift_z :
    tetraPresentedLift gx gy gz h1 h2 h3 h4 h5 (tetraZ k) = gz := PresentedGroup.toGroup.of _
end Lift
@[ext] theorem tetraPresented_hom_ext {G : Type*} [Group G] {k : ℕ}
    {f g : TetraPresented k →* G} (hx : f (tetraX k) = g (tetraX k))
    (hy : f (tetraY k) = g (tetraY k)) (hz : f (tetraZ k) = g (tetraZ k)) : f = g :=
  PresentedGroup.ext fun i ↦ by fin_cases i; exacts [hx, hy, hz]
theorem tetra_eq_yxy (k : ℕ) : tetraX k = tetraY k * tetraX k * tetraY k := by
  have h := tetraX_sq_eq_mul_sq k; simp only [sq, mul_assoc] at h; exact mul_left_cancel h
theorem tetra_eq_xyx (k : ℕ) : tetraY k = tetraX k * tetraY k * tetraX k := by
  have h := (tetraMul_sq_eq_tetraY_sq k).symm; simp only [sq, ← mul_assoc] at h
  exact mul_right_cancel h
theorem tetraX_pow_four (k : ℕ) : tetraX k ^ 4 = 1 := by
  have hxy := eq_mul_inv_of_mul_eq (tetra_eq_xyx k).symm
  have hi : tetraX k ^ 2 = (tetraX k ^ 2)⁻¹ := mul_left_cancel
    ((by rw [tetraX_sq_eq_tetraY_sq, sq, mul_assoc] :
        tetraX k ^ 2 * tetraY k = tetraY k * tetraX k ^ 2).symm.trans
      (by rw [sq, mul_assoc, hxy, ← mul_assoc, hxy, mul_assoc, mul_inv_rev]))
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; nth_rw 2 [hi]; exact mul_inv_cancel _
theorem tetra_rel_d71836 (k : ℕ) :
    tetraY k * tetraX k = tetraX k * (tetraY k)⁻¹ ∧
    (tetraY k)⁻¹ * tetraX k = tetraX k * tetraY k ∧
    tetraY k * (tetraX k)⁻¹ = tetraX k * tetraY k ∧
    (tetraY k)⁻¹ * (tetraX k)⁻¹ = (tetraX k)⁻¹ * tetraY k ∧
    (tetraX k)⁻¹ * tetraY k = tetraX k * (tetraY k)⁻¹ := by
  have h1 := eq_mul_inv_of_mul_eq (tetra_eq_yxy k).symm
  have h3 := (eq_mul_inv_of_mul_eq (tetra_eq_xyx k).symm).symm
  have h5 : (tetraX k)⁻¹ * tetraY k = tetraX k * (tetraY k)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← sq, tetraX_sq_eq_tetraY_sq, sq]; group
  have hi := congrArg Inv.inv h3; simp only [mul_inv_rev, inv_inv] at hi
  exact ⟨h1, by (conv_lhs => rw [tetra_eq_yxy k]); group, h3, hi.symm.trans h5.symm, h5⟩
theorem tetraX_conj_tetraY (k : ℕ) : tetraX k * tetraY k * (tetraX k)⁻¹ = (tetraY k)⁻¹ := by
  rw [← (tetra_rel_d71836 k).2.2.1, mul_assoc, ← mul_inv_rev, ← sq, tetraX_sq_eq_tetraY_sq, sq]
  group
theorem tetraY_conj_tetraX (k : ℕ) : tetraY k * tetraX k * (tetraY k)⁻¹ = (tetraX k)⁻¹ := by
  rw [(tetra_rel_d71836 k).1, mul_assoc, ← mul_inv_rev, ← sq, ← tetraX_sq_eq_tetraY_sq, sq]; group
theorem tetra_rel_ed1372 (k : ℕ) :
    tetraZ k * tetraX k = tetraY k * tetraZ k ∧
    tetraZ k * (tetraX k)⁻¹ = (tetraY k)⁻¹ * tetraZ k ∧
    (tetraZ k)⁻¹ * tetraY k = tetraX k * (tetraZ k)⁻¹ ∧
    (tetraZ k)⁻¹ * (tetraY k)⁻¹ = (tetraX k)⁻¹ * (tetraZ k)⁻¹ := by
  have h1 := eq_mul_of_mul_inv_eq (tetraZ_conj_tetraX k)
  have h2 : tetraZ k * (tetraX k)⁻¹ = (tetraY k)⁻¹ * tetraZ k := eq_mul_of_mul_inv_eq
    (by simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv (tetraZ_conj_tetraX k))
  exact ⟨h1, h2, by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1]; group,
    by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h2]; group⟩
theorem tetraX_conj_tetraZ (k : ℕ) :
    tetraX k * tetraZ k * (tetraX k)⁻¹ = tetraZ k * (tetraY k)⁻¹ :=
  mul_inv_eq_iff_eq_mul.mpr (by
    rw [mul_assoc, (tetra_rel_d71836 k).2.1, ← mul_assoc, (tetra_rel_ed1372 k).1, mul_assoc,
      eq_mul_of_mul_inv_eq (tetraZ_conj_tetraY k), ← mul_assoc, ← mul_assoc, ← tetra_eq_yxy])
theorem tetra_rel_35c845 (k : ℕ) :
    ((tetraZ k)⁻¹ * tetraX k = tetraY k * (tetraZ k)⁻¹ * (tetraY k)⁻¹ ∧
     tetraY k * (tetraZ k)⁻¹ * (tetraY k)⁻¹ = tetraY k * (tetraX k)⁻¹ * (tetraZ k)⁻¹) ∧
    ((tetraZ k)⁻¹ * (tetraX k)⁻¹ = (tetraY k)⁻¹ * (tetraZ k)⁻¹ * (tetraY k)⁻¹ ∧
     (tetraY k)⁻¹ * (tetraZ k)⁻¹ * (tetraY k)⁻¹ = (tetraX k)⁻¹ * tetraY k * (tetraZ k)⁻¹) ∧
    tetraZ k * tetraY k = tetraX k * tetraY k * tetraZ k ∧
    (tetraZ k * (tetraY k)⁻¹ = (tetraY k)⁻¹ * (tetraX k)⁻¹ * tetraZ k ∧
     (tetraY k)⁻¹ * (tetraX k)⁻¹ * tetraZ k = tetraX k * (tetraY k)⁻¹ * tetraZ k) := by
  have hzy := eq_mul_of_mul_inv_eq (tetraZ_conj_tetraY k)
  have hzyi : tetraZ k * (tetraY k)⁻¹ = (tetraY k)⁻¹ * (tetraX k)⁻¹ * tetraZ k :=
    eq_mul_of_mul_inv_eq
      (by simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv (tetraZ_conj_tetraY k))
  have hxy := tetra_rel_d71836 k; have hzx := tetra_rel_ed1372 k
  exact ⟨⟨inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, ← mul_assoc, hzy]; group),
      by rw [mul_assoc, hzx.2.2.2, mul_assoc]⟩,
    ⟨inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, ← mul_assoc, hzyi, hxy.2.2.2.1]; group),
      by rw [mul_assoc, hzx.2.2.2, ← mul_assoc, hxy.2.2.2.1]⟩,
    hzy, ⟨hzyi, by rw [hxy.2.2.2.1, hxy.2.2.2.2]⟩⟩
theorem tetraY_conj_tetraZ (k : ℕ) :
    tetraY k * tetraZ k * (tetraY k)⁻¹ = (tetraX k)⁻¹ * tetraZ k := by
  simpa [mul_inv_rev, mul_assoc] using (congrArg Inv.inv (tetra_rel_35c845 k).1.1).symm

/-! ### Semidirect Product, Normal Form, Binary Tetrahedral Case, and Abelianization -/
private def tetraQ8CycleFun : QuaternionGroup 2 → QuaternionGroup 2
  | .a i => match i.val with | 0 => .a 0 | 1 => .xa 0 | 2 => .a 2 | _ => .xa 2
  | .xa i => match i.val with | 0 => .xa 3 | 1 => .a 3 | 2 => .xa 1 | _ => .a 1
private def tetraQ8CyclePow (m : Fin 3) (q : QuaternionGroup 2) : QuaternionGroup 2 :=
  match m.val with | 0 => q | 1 => tetraQ8CycleFun q | _ => tetraQ8CycleFun (tetraQ8CycleFun q)
/-- Order-3 automorphism of $Q_8$ cycling $i \mapsto j \mapsto k \mapsto i$. -/
def tetraQ8Cycle : MulAut (QuaternionGroup 2) :=
  { toFun := tetraQ8CycleFun, invFun := fun a ↦ tetraQ8CycleFun (tetraQ8CycleFun a),
    left_inv := by decide, right_inv := by decide, map_mul' := by decide }
private theorem tetraQ8Cycle_cube : tetraQ8Cycle ^ 3 = 1 := DFunLike.ext _ _ (by decide)
private theorem tetraQ8Cycle_pow_apply (m : Fin 3) (q : QuaternionGroup 2) :
    (tetraQ8Cycle ^ m.val) q = tetraQ8CyclePow m q := by fin_cases m <;> rfl
/-- Twist action of $\mathbf{C}_{3^k}$ on $Q_8$ via `tetraQ8Cycle` modulo $3$. -/
def tetraTwist (k : ℕ) (hk : 1 ≤ k) :
    Multiplicative (ZMod (3 ^ k)) →* MulAut (QuaternionGroup 2) :=
  tetraZModHom (3 ^ k) tetraQ8Cycle
    (by rw [← three_pow_split hk, pow_mul, tetraQ8Cycle_cube, one_pow])
private theorem tetraX_inv_eq_cube (k : ℕ) : (tetraX k)⁻¹ = tetraX k ^ 3 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', tetraX_pow_four])
/-- Explicit isomorphism $P'_{8 \cdot 3^k} \cong Q_8 \rtimes \mathbf{C}_{3^k}$ for $1 \le k$. -/
def tetraPresentedEquivSemidirect (k : ℕ) (hk : 1 ≤ k) :
    TetraPresented k ≃* (QuaternionGroup 2 ⋊[tetraTwist k hk] Multiplicative (ZMod (3 ^ k))) := by
  let φ := tetraTwist k hk
  let fwd := tetraPresentedLift (inl (φ := φ) (.a 1)) (inl (.xa 0)) (inr (ofAdd 1))
    (by simp [← map_pow, ← map_mul]) (by simp [← map_pow, ← map_mul])
    (by rw [← map_inv, ← SemidirectProduct.inl_aut]; congr 1; simp [φ, tetraTwist]; rfl)
    (by rw [← map_inv, ← SemidirectProduct.inl_aut, ← map_mul]
        congr 1; simp [φ, tetraTwist]; rfl)
    (by rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one])
  have hxmy (m : ℕ) : tetraX k ^ m * tetraY k = tetraY k * (tetraX k)⁻¹ ^ m := by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ, mul_assoc, ← (tetra_rel_d71836 k).2.2.1, ← mul_assoc, ih, mul_assoc, pow_succ]
  have hmod4 (m : ℕ) : tetraX k ^ (m % 4) = tetraX k ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, tetraX_pow_four, one_pow, mul_one]
  have hadd (i j : ZMod 4) : tetraX k ^ (i + j).val = tetraX k ^ i.val * tetraX k ^ j.val := by
    rw [← pow_add, ZMod.val_add, hmod4]
  have hsub (i j : ZMod 4) : tetraX k ^ (j - i).val =
      (tetraX k)⁻¹ ^ i.val * tetraX k ^ j.val := by
    rw [tetraX_inv_eq_cube, ← pow_mul, ← pow_add, ← hmod4, ← hmod4 (3 * i.val + j.val)]
    congr 1; revert i j; decide
  let fn : QuaternionGroup 2 →* TetraPresented k :=
    { toFun := fun | .a i => tetraX k ^ i.val | .xa i => tetraY k * tetraX k ^ i.val
      map_one' := rfl
      map_mul' := fun q₁ q₂ ↦ by
        rcases q₁ with i | i <;> rcases q₂ with j | j
        · exact hadd i j
        · change tetraY k * tetraX k ^ (j - i).val = _; rw [← mul_assoc, hxmy, mul_assoc, hsub]
        · change tetraY k * tetraX k ^ (i + j).val = _; rw [mul_assoc, hadd]
        · change tetraX k ^ (2 + j - i).val = _; rw [add_sub_assoc, hadd (2 : ZMod 4) (j - i)]
          change tetraX k ^ 2 * tetraX k ^ (j - i).val = _
          rw [tetraX_sq_eq_tetraY_sq, hsub,
            show tetraY k ^ 2 * ((tetraX k)⁻¹ ^ i.val * tetraX k ^ j.val) =
              tetraY k * (tetraY k * (tetraX k)⁻¹ ^ i.val) * tetraX k ^ j.val by rw [sq]; group,
            ← hxmy]; group }
  let fg := tetraZModHom (3 ^ k) (tetraZ k) (tetraZ_pow k)
  have hfn_z : fn.comp tetraQ8Cycle.toMonoidHom = (MulAut.conj (tetraZ k)).toMonoidHom.comp fn :=
    q8_hom_eq (by change tetraY k * tetraX k ^ 0 = tetraZ k * tetraX k ^ 1 * (tetraZ k)⁻¹
                  simp [tetraZ_conj_tetraX]) (by
      change tetraY k * tetraX k ^ 3 = tetraZ k * (tetraY k * tetraX k ^ 0) * (tetraZ k)⁻¹
      rw [← tetraX_inv_eq_cube, (tetra_rel_d71836 k).2.2.1, pow_zero, mul_one,
        tetraZ_conj_tetraY])
  have hfn_zpow (r : ℕ) (q : QuaternionGroup 2) :
      fn ((tetraQ8Cycle ^ r) q) = tetraZ k ^ r * fn q * (tetraZ k ^ r)⁻¹ := by
    induction r with | zero => simp | succ r ih =>
      have hz := DFunLike.congr_fun hfn_z ((tetraQ8Cycle ^ r) q)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hz
      rw [pow_succ', MulAut.mul_apply, hz, ih, pow_succ', mul_inv_rev]; group
  let bwd := SemidirectProduct.lift (φ := φ) fn fg fun g ↦ MonoidHom.ext fun q ↦ by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, ofAdd (r : ZMod (3 ^ k)) = g :=
      ⟨g.toAdd.val, congrArg ofAdd (ZMod.natCast_zmod_val g.toAdd)⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, φ, tetraTwist,
      fg, tetraZModHom_natCast]; exact hfn_zpow r q
  have hL : bwd.comp fwd = MonoidHom.id _ := tetraPresented_hom_ext
    (by simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, fwd, bwd,
          tetraPresentedLift_x, SemidirectProduct.lift_inl]; exact pow_one _)
    (by simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, fwd, bwd,
          tetraPresentedLift_y, SemidirectProduct.lift_inl]
        change tetraY k * tetraX k ^ 0 = _; simp) (by simp [fwd, bwd, fg])
  have hR : fwd.comp bwd = MonoidHom.id _ := SemidirectProduct.hom_ext
    (q8_hom_eq (by simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, bwd,
          SemidirectProduct.lift_inl]; change fwd (tetraX k ^ 1) = _; simp [fwd])
      (by simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, bwd,
          SemidirectProduct.lift_inl]; change fwd (tetraY k * tetraX k ^ 0) = _; simp [fwd]))
    (tetraZMod_hom_ext (by simp [fwd, bwd, fg]))
  exact ⟨⟨fwd, bwd, DFunLike.congr_fun hL, DFunLike.congr_fun hR⟩, map_mul fwd⟩
@[simp] theorem tetraPresentedEquivSemidirect_x (k : ℕ) (hk : 1 ≤ k) :
    tetraPresentedEquivSemidirect k hk (tetraX k) = inl (.a 1) := by
  dsimp [tetraPresentedEquivSemidirect]; exact tetraPresentedLift_x ..
@[simp] theorem tetraPresentedEquivSemidirect_y (k : ℕ) (hk : 1 ≤ k) :
    tetraPresentedEquivSemidirect k hk (tetraY k) = inl (.xa 0) := by
  dsimp [tetraPresentedEquivSemidirect]; exact tetraPresentedLift_y ..
@[simp] theorem tetraPresentedEquivSemidirect_z (k : ℕ) (hk : 1 ≤ k) :
    tetraPresentedEquivSemidirect k hk (tetraZ k) = inr (ofAdd 1) := by
  dsimp [tetraPresentedEquivSemidirect]; exact tetraPresentedLift_z ..
private instance instSubsingletonTetraZero : Subsingleton (TetraPresented 0) := by
  have hz : tetraZ 0 = 1 := by simpa using tetraZ_pow 0
  have hxy : tetraX 0 = tetraY 0 := by simpa [hz] using tetraZ_conj_tetraX 0
  have hx : tetraX 0 = 1 := mul_right_cancel (b := tetraY 0) (by
    have h := tetraZ_conj_tetraY 0; simp only [hz, one_mul, inv_one, mul_one] at h
    rw [one_mul, ← h])
  have hall (g : TetraPresented 0) : g = 1 := Subgroup.closure_induction (p := fun g _ ↦ g = 1)
    (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [hx, hxy.symm.trans hx, hz]) rfl
    (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2, mul_one]) (fun _ _ h1 ↦ by rw [h1, inv_one])
    (PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top g)
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
instance instFiniteTetraPresented (k : ℕ) : Finite (TetraPresented k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · infer_instance
  exact Finite.of_equiv _ (SemidirectProduct.equivProd.symm.trans
    (tetraPresentedEquivSemidirect k hk).symm.toEquiv)
/-- Scoped `Fintype` instance on `TetraPresented k`. -/
noncomputable scoped instance instFintypeTetraPresented (k : ℕ) : Fintype (TetraPresented k) :=
  Fintype.ofFinite _
theorem card_tetraPresented (k : ℕ) (hk : 1 ≤ k) : Nat.card (TetraPresented k) = 8 * 3 ^ k := by
  rw [Nat.card_congr (tetraPresentedEquivSemidirect k hk).toEquiv, SemidirectProduct.card,
    Nat.card_eq_fintype_card, QuaternionGroup.card, ← Nat.card_congr ofAdd, Nat.card_zmod]
private theorem tetraNormal_semidirect {k : ℕ} (hk : 1 ≤ k) (p q r : ℕ) :
    tetraPresentedEquivSemidirect k hk (tetraX k ^ p * tetraY k ^ q * tetraZ k ^ r) =
      ⟨(.a 1 : QuaternionGroup 2) ^ p * (.xa 0) ^ q, ofAdd (r : ZMod (3 ^ k))⟩ := by
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, tetraPresentedEquivSemidirect_x,
    tetraPresentedEquivSemidirect_y, tetraPresentedEquivSemidirect_z]
  simp_rw [← map_pow (inl (φ := tetraTwist k hk)), ← map_pow (inr (φ := tetraTwist k hk))]
  rw [← ofAdd_nsmul, nsmul_one, ← map_mul]; exact (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm
private noncomputable def q8NormalFormEquiv : Fin 4 × Fin 2 ≃ QuaternionGroup 2 :=
  Equiv.ofBijective (fun pq ↦ (.a 1 : QuaternionGroup 2) ^ pq.1.val * (.xa 0) ^ pq.2.val)
    (tetra_bij_of_inj (by decide) (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin,
      Nat.card_eq_fintype_card, QuaternionGroup.card]))
/-- Canonical normal-form bijection `(p, q, r) ↦ x ^ p * y ^ q * z ^ r` on `TetraPresented k`. -/
noncomputable def tetraNormalFormEquiv (k : ℕ) (hk : 1 ≤ k) :
    Fin 4 × Fin 2 × Fin (3 ^ k) ≃ TetraPresented k :=
  Equiv.ofBijective (fun pqr ↦ tetraX k ^ pqr.1.val * tetraY k ^ pqr.2.1.val *
    tetraZ k ^ pqr.2.2.val) (tetra_bij_of_inj (by
      rintro ⟨p₁, q₁, r₁⟩ ⟨p₂, q₂, r₂⟩ h
      have h' := congrArg (tetraPresentedEquivSemidirect k hk) h
      rw [tetraNormal_semidirect hk, tetraNormal_semidirect hk, SemidirectProduct.ext_iff,
        ofAdd.injective.eq_iff] at h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (q8NormalFormEquiv.injective
        (show q8NormalFormEquiv (p₁, q₁) = q8NormalFormEquiv (p₂, q₂) from h'.1))
      have hr := congrArg ZMod.val h'.2
      rw [ZMod.val_natCast_of_lt r₁.isLt, ZMod.val_natCast_of_lt r₂.isLt] at hr
      exact congrArg _ (congrArg _ (Fin.ext hr)))
    (by rw [card_tetraPresented k hk, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      Nat.card_fin]; ring))
@[simp] theorem tetraNormalFormEquiv_apply (k : ℕ) (hk : 1 ≤ k)
    (pqr : Fin 4 × Fin 2 × Fin (3 ^ k)) : tetraNormalFormEquiv k hk pqr =
      tetraX k ^ pqr.1.val * tetraY k ^ pqr.2.1.val * tetraZ k ^ pqr.2.2.val := by rfl
private def evalQ8 (u v : QuaternionGroup 2) : QuaternionGroup 2 → QuaternionGroup 2
  | .a i => u ^ i.val | .xa i => v * u ^ i.val
private theorem btZ0_exists : ∃ g : Quaternion.binaryTetrahedralSubgroup,
    (g.1 : ℍ[ℝ]).re = -(1 / 2 : ℝ) := by
  have hsum : (∑ g : Quaternion.binaryTetrahedralSubgroup,
      (if (g.1 : ℍ[ℝ]).re = -(1 / 2 : ℝ) then 1 else 0 : ℕ)) ≠ 0 := by
    rw [Quaternion.sum_binaryTetrahedralSubgroup_re (fun x : ℝ ↦
      if x = -(1 / 2 : ℝ) then (1 : ℕ) else 0)]; norm_num
  obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨g, by by_contra hc; exact hg (ite_eq_right_iff.mpr fun h ↦ absurd h hc)⟩
private noncomputable def btZ0 : Quaternion.binaryTetrahedralSubgroup := btZ0_exists.choose
private theorem btZ0_cube : btZ0 ^ 3 = 1 := by
  have hnorm := Quaternion.normSq_def' (btZ0.1 : ℍ[ℝ]) ▸
    (Quaternion.mem_unitary_iff_normSq_eq_one (btZ0.1 : ℍ[ℝ])).mp btZ0.1.2
  have hre : (btZ0.1 : ℍ[ℝ]).re = -(1 / 2 : ℝ) := btZ0_exists.choose_spec
  have hq : ((btZ0.1 : ℍ[ℝ]) ^ 2 + (btZ0.1 : ℍ[ℝ]) + 1) = 0 := by
    simp only [sq, hre] at hnorm; ext <;> simp [sq, hre] <;> linarith
  have h3 : (btZ0.1 : ℍ[ℝ]) ^ 3 - 1 =
      ((btZ0.1 : ℍ[ℝ]) - 1) * ((btZ0.1 : ℍ[ℝ]) ^ 2 + btZ0.1 + 1) := by noncomm_ring
  rw [hq, mul_zero] at h3; exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h3))
private noncomputable def btKerEquiv :
    QuaternionGroup 2 ≃* Quaternion.binaryTetrahedralCubicHom.ker :=
  (Quaternion.binaryDihedralUnitaryEquiv 2).trans ((Subgroup.subgroupOfEquivOfLe
    Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup).symm.trans
    (MulEquiv.subgroupCongr Quaternion.ker_binaryTetrahedralCubicHom.symm))
private noncomputable def btEmb : QuaternionGroup 2 →* Quaternion.binaryTetrahedralSubgroup :=
  Quaternion.binaryTetrahedralCubicHom.ker.subtype.comp btKerEquiv.toMonoidHom
/-- Explicit isomorphism $P'_{24} \cong \mathrm{B}\mathbf{T}$
(`Quaternion.binaryTetrahedralSubgroup`). -/
noncomputable def tetraPresentedOneEquivBinaryTetrahedral :
    TetraPresented 1 ≃* Quaternion.binaryTetrahedralSubgroup := by
  let conj : Quaternion.binaryTetrahedralCubicHom.ker →*
      Quaternion.binaryTetrahedralCubicHom.ker :=
    { toFun := fun u ↦ ⟨btZ0 * u.1 * btZ0⁻¹, MonoidHom.mem_ker.mpr (by
        have hu : Quaternion.binaryTetrahedralCubicHom u.1 = 1 := u.2; simp [hu])⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
  let btAut := btKerEquiv.symm.toMonoidHom.comp (conj.comp btKerEquiv.toMonoidHom)
  let pick (u v : QuaternionGroup 2) : QuaternionGroup 2 × QuaternionGroup 2 :=
    if evalQ8 u v u = .a 1 * u then (.a 1, u) else (.a 3, u⁻¹)
  let p := pick (btAut (.a 1)) (btAut (.xa 0))
  have hba (q : QuaternionGroup 2) : btEmb (btAut q) = btZ0 * btEmb q * btZ0⁻¹ := by
    change (btKerEquiv (btKerEquiv.symm _)).1 = _; rw [btKerEquiv.apply_symm_apply]; rfl
  have hev (q : QuaternionGroup 2) : btAut q = evalQ8 (btAut (.a 1)) (btAut (.xa 0)) q := by
    rcases q with i | i
    · conv_lhs => rw [q8_a i, map_pow]
      rfl
    · conv_lhs => rw [q8_xa i, map_mul, map_pow]
      rfl
  have hcube (q : QuaternionGroup 2) : btAut (btAut (btAut q)) = q := by
    refine (Subtype.val_injective.comp btKerEquiv.injective) ?_; change btEmb _ = btEmb q
    rw [hba, hba, hba, show btZ0 * (btZ0 * (btZ0 * btEmb q * btZ0⁻¹) * btZ0⁻¹) * btZ0⁻¹ =
      btZ0 ^ 3 * btEmb q * (btZ0 ^ 3)⁻¹ by simp [pow_succ]; group, btZ0_cube]; simp
  have hne : ¬ (btAut (.a 1) = .a 1 ∧ btAut (.xa 0) = .xa 0) := fun ⟨h1, h2⟩ ↦ by
    have hcomm : ∀ u ∈ Quaternion.binaryDihedralUnitarySubgroup 2,
        (btZ0.1 : ℍ[ℝ]) * u = (u : ℍ[ℝ]) * btZ0.1 := fun u hu ↦ by
      obtain ⟨q, hq⟩ := (Quaternion.binaryDihedralUnitaryEquiv 2).surjective ⟨u, hu⟩
      have hEq : btZ0 * btEmb q = btEmb q * btZ0 := eq_mul_of_mul_inv_eq ((hba q).symm.trans
        (congrArg btEmb (DFunLike.congr_fun (q8_hom_eq (g := MonoidHom.id _) h1 h2) q)))
      have hval : ((btEmb q).1 : ℍ[ℝ]) = u :=
        congrArg (fun x : Quaternion.binaryDihedralUnitarySubgroup 2 ↦ (x.1 : ℍ[ℝ])) hq
      simpa [hval] using
        congrArg (fun w : Quaternion.binaryTetrahedralSubgroup ↦ (w.1 : ℍ[ℝ])) hEq
    have hi := hcomm Quaternion.unitI (by
      rw [show Quaternion.unitI = Quaternion.binaryDihedralUnitaryRotation 2 by ext <;> simp]
      exact Quaternion.binaryDihedralUnitaryRotation_mem 2)
    have hj := hcomm Quaternion.unitJ (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)
    have hi0 : (btZ0.1 : ℍ[ℝ]).imI = 0 := by have := congrArg (·.imK) hj; simp at this; linarith
    have hj0 : (btZ0.1 : ℍ[ℝ]).imJ = 0 := by have := congrArg (·.imK) hi; simp at this; linarith
    have hk0 : (btZ0.1 : ℍ[ℝ]).imK = 0 := by have := congrArg (·.imJ) hi; simp at this; linarith
    have hnorm := Quaternion.normSq_def' (btZ0.1 : ℍ[ℝ]) ▸
      (Quaternion.mem_unitary_iff_normSq_eq_one (btZ0.1 : ℍ[ℝ])).mp btZ0.1.2
    have hre : (btZ0.1 : ℍ[ℝ]).re = -(1 / 2 : ℝ) := btZ0_exists.choose_spec
    rw [hre, hi0, hj0, hk0] at hnorm; norm_num at hnorm
  have hspec := (by decide : ∀ u v : QuaternionGroup 2, u ^ 2 = (u * v) ^ 2 →
      (u * v) ^ 2 = v ^ 2 → evalQ8 u v (evalQ8 u v u) = .a 1 →
      evalQ8 u v (evalQ8 u v v) = .xa 0 → ¬ (u = .a 1 ∧ v = .xa 0) → let q := pick u v
      evalQ8 u v q.1 = q.2 ∧ evalQ8 u v q.2 = q.1 * q.2 ∧ q.1 ^ 2 = (q.1 * q.2) ^ 2 ∧
      (q.1 * q.2) ^ 2 = q.2 ^ 2 ∧ (∃ a : Fin 4, q.1 ^ a.val = .a 1) ∧
      (∃ b : Fin 4, q.2 * q.1 ^ b.val = .xa 0)) (btAut (.a 1)) (btAut (.xa 0))
    (by rw [← map_pow, ← map_mul, ← map_pow]; congr 1)
    (by rw [← map_pow, ← map_mul, ← map_pow]; congr 1)
    (by rw [← hev, ← hev, hcube]) (by rw [← hev, ← hev, hcube]) hne
  let fwd := tetraPresentedLift (k := 1) (btEmb p.1) (btEmb p.2) btZ0
    (by rw [← map_pow, ← map_mul, ← map_pow, hspec.2.2.1])
    (by rw [← map_pow, ← map_mul, ← map_pow, hspec.2.2.2.1])
    (by rw [← hba, hev, hspec.1]) (by rw [← hba, hev, hspec.2.1, map_mul])
    (by simpa [pow_one] using btZ0_cube)
  refine MulEquiv.ofBijective fwd (tetra_bij_of_surj (fun g ↦ ?_) (by
    rw [card_tetraPresented 1 le_rfl, Quaternion.natCard_binaryTetrahedralSubgroup]; norm_num))
  obtain ⟨a, ha⟩ := hspec.2.2.2.2.1; obtain ⟨b, hb⟩ := hspec.2.2.2.2.2
  have hx1 : btEmb p.1 ∈ fwd.range := ⟨tetraX 1, tetraPresentedLift_x ..⟩
  have ha1 : btEmb (.a 1) ∈ fwd.range := by rw [← ha, map_pow]; exact fwd.range.pow_mem hx1 _
  have hxa0 : btEmb (.xa 0) ∈ fwd.range := by
    rw [← hb, map_mul, map_pow]
    exact fwd.range.mul_mem ⟨tetraY 1, tetraPresentedLift_y ..⟩ (fwd.range.pow_mem hx1 _)
  have hQ8 (q : QuaternionGroup 2) : btEmb q ∈ fwd.range := by
    rcases q with i | i
    · rw [q8_a i, map_pow]; exact fwd.range.pow_mem ha1 _
    · rw [q8_xa i, map_mul, map_pow]; exact fwd.range.mul_mem hxa0 (fwd.range.pow_mem ha1 _)
  have hz_ne : Quaternion.binaryTetrahedralCubicHom btZ0 ≠ 1 := fun h ↦ by
    obtain ⟨q, hq⟩ := btKerEquiv.surjective ⟨btZ0, MonoidHom.mem_ker.mpr h⟩
    have hz4 : btZ0 ^ 4 = 1 := by
      rw [← show btEmb q = btZ0 from congrArg Subtype.val hq, ← map_pow,
        (by decide : ∀ u : QuaternionGroup 2, u ^ 4 = 1) q, map_one]
    have hre := congrArg (fun u : Quaternion.binaryTetrahedralSubgroup ↦ (u.1 : ℍ[ℝ]).re)
      (show btZ0 = 1 by rw [show btZ0 = btZ0 ^ 4 * (btZ0 ^ 3)⁻¹ by rw [pow_succ]; group, hz4,
        btZ0_cube, mul_inv_cancel])
    simp [show (btZ0.1 : ℍ[ℝ]).re = -(1 / 2 : ℝ) from btZ0_exists.choose_spec] at hre
    norm_num at hre
  obtain ⟨m, hm⟩ := (by decide : ∀ a b : ZMod 3, a ≠ 0 → ∃ m : Fin 3, b - m.val • a = 0)
    (Quaternion.binaryTetrahedralCubicHom btZ0).toAdd
    (Quaternion.binaryTetrahedralCubicHom g).toAdd (fun h ↦ hz_ne (toAdd.injective h))
  obtain ⟨q, hq⟩ := btKerEquiv.surjective ⟨g * (btZ0 ^ m.val)⁻¹, MonoidHom.mem_ker.mpr
    (toAdd.injective (by simpa [map_mul, map_inv, map_pow, sub_eq_add_neg] using hm))⟩
  simpa [show btEmb q = g * (btZ0 ^ m.val)⁻¹ from congrArg Subtype.val hq, inv_mul_cancel_right]
    using fwd.range.mul_mem (hQ8 q) (fwd.range.pow_mem ⟨tetraZ 1, tetraPresentedLift_z ..⟩ m.val)
/-- Explicit isomorphism $\mathrm{Ab}(P'_{8 \cdot 3^k}) \cong \mathbf{C}_{3^k}$. -/
def abelianizationTetraEquiv (k : ℕ) :
    Group.Abelianization (TetraPresented k) ≃* Multiplicative (ZMod (3 ^ k)) := by
  let fwd := Group.Abelianization.lift (tetraPresentedLift 1 1 (ofAdd (1 : ZMod (3 ^ k)))
    (by simp) (by simp) (by simp) (by simp)
    (by rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]))
  let bwd := tetraZModHom (3 ^ k) (Group.Abelianization.of (tetraZ k))
    (by rw [← map_pow, tetraZ_pow, map_one])
  have hab {a b : TetraPresented k} (h : tetraZ k * a * (tetraZ k)⁻¹ = b) :
      Group.Abelianization.of a = Group.Abelianization.of b := by
    have h' := congrArg Group.Abelianization.of h; simp only [map_mul, map_inv] at h'
    rwa [mul_comm (Group.Abelianization.of (tetraZ k)), mul_assoc, mul_inv_cancel, mul_one] at h'
  have hx_one : Group.Abelianization.of (tetraX k) = 1 := mul_right_cancel
    (b := Group.Abelianization.of (tetraY k)) (by
      rw [one_mul, ← map_mul, ← hab (tetraZ_conj_tetraY k)])
  have hL : bwd.comp fwd = MonoidHom.id _ := by
    apply Group.Abelianization.hom_ext
    ext <;> simp [fwd, bwd, hx_one, (hab (tetraZ_conj_tetraX k)).symm.trans hx_one]
  have hR : fwd.comp bwd = MonoidHom.id _ := tetraZMod_hom_ext (by simp [fwd, bwd])
  exact ⟨⟨fwd, bwd, DFunLike.congr_fun hL, DFunLike.congr_fun hR⟩, map_mul fwd⟩
@[simp] theorem abelianizationTetraEquiv_of_z (k : ℕ) :
    abelianizationTetraEquiv k (Group.Abelianization.of (tetraZ k)) = ofAdd 1 := by
  simp [abelianizationTetraEquiv]
@[simp] theorem abelianizationTetraEquiv_of_x (k : ℕ) :
    abelianizationTetraEquiv k (Group.Abelianization.of (tetraX k)) = 1 := by
  simp [abelianizationTetraEquiv]
@[simp] theorem abelianizationTetraEquiv_of_y (k : ℕ) :
    abelianizationTetraEquiv k (Group.Abelianization.of (tetraY k)) = 1 := by
  simp [abelianizationTetraEquiv]

/-! ### Conjugacy Lemmas and the $7 \cdot 3^{k-1}$ Conjugacy Classes of `P'_{8·3^k}` -/
theorem tetraZ_cube_conj (k : ℕ) (p : ℤ) :
    tetraZ k * tetraX k ^ p * (tetraZ k)⁻¹ = tetraY k ^ p ∧
    tetraZ k * tetraY k ^ p * (tetraZ k)⁻¹ = (tetraX k * tetraY k) ^ p ∧
    tetraZ k * (tetraX k * tetraY k) ^ p * (tetraZ k)⁻¹ = tetraX k ^ p ∧
    tetraZ k ^ 3 * tetraX k ^ p * tetraZ k ^ (-3 : ℤ) = tetraX k ^ p ∧
    tetraZ k ^ 3 * tetraY k ^ p * tetraZ k ^ (-3 : ℤ) = tetraY k ^ p := by
  have h1 : tetraZ k * tetraX k ^ p * (tetraZ k)⁻¹ = tetraY k ^ p := by
    simpa [MulAut.conj_apply, tetraZ_conj_tetraX] using
      map_zpow (MulAut.conj (tetraZ k)) (tetraX k) p
  have h2 : tetraZ k * tetraY k ^ p * (tetraZ k)⁻¹ = (tetraX k * tetraY k) ^ p := by
    simpa [MulAut.conj_apply, tetraZ_conj_tetraY] using
      map_zpow (MulAut.conj (tetraZ k)) (tetraY k) p
  have h3_base : tetraZ k * (tetraX k * tetraY k) * (tetraZ k)⁻¹ = tetraX k := by
    rw [show tetraZ k * (tetraX k * tetraY k) * (tetraZ k)⁻¹ = (tetraZ k * tetraX k *
      (tetraZ k)⁻¹) * (tetraZ k * tetraY k * (tetraZ k)⁻¹) by group, tetraZ_conj_tetraX,
      tetraZ_conj_tetraY, ← mul_assoc, ← tetra_eq_yxy]
  have h3 : tetraZ k * (tetraX k * tetraY k) ^ p * (tetraZ k)⁻¹ = tetraX k ^ p := by
    simpa [MulAut.conj_apply, h3_base] using
      map_zpow (MulAut.conj (tetraZ k)) (tetraX k * tetraY k) p
  have h3c (u : TetraPresented k) : tetraZ k ^ 3 * u * tetraZ k ^ (-3 : ℤ) =
      tetraZ k * (tetraZ k * (tetraZ k * u * (tetraZ k)⁻¹) * (tetraZ k)⁻¹) * (tetraZ k)⁻¹ := by
    simp [pow_succ, zpow_neg]; group
  exact ⟨h1, h2, h3, by rw [h3c, h1, h2, h3], by rw [h3c, h2, h3, h1]⟩
private theorem conj_invol_zpow {G : Type*} [Group G] {a b c : G}
    (hbc : a * b * a⁻¹ = c) (hcb : a * c * a⁻¹ = b) (r : ℤ) :
    a * b ^ r * a⁻¹ = c ^ r ∧ a * c ^ r * a⁻¹ = b ^ r ∧ a ^ 2 * b ^ r * a ^ (-2 : ℤ) = b ^ r := by
  have h1 : a * b ^ r * a⁻¹ = c ^ r := by
    simpa [MulAut.conj_apply, hbc] using map_zpow (MulAut.conj a) b r
  have h2 : a * c ^ r * a⁻¹ = b ^ r := by
    simpa [MulAut.conj_apply, hcb] using map_zpow (MulAut.conj a) c r
  exact ⟨h1, h2, by
    rw [show a ^ 2 * b ^ r * a ^ (-2 : ℤ) = a * (a * b ^ r * a⁻¹) * a⁻¹ by
      simp [sq, zpow_neg]; group, h1, h2]⟩
private theorem conj_eq_self_of_comm {G : Type*} [Group G] {a b : G}
    (h : b * a * b⁻¹ = a) : a * b * a⁻¹ = b :=
  mul_inv_eq_iff_eq_mul.mpr (eq_mul_of_mul_inv_eq h).symm
theorem tetraX_sq_conj_tetraZ (k : ℕ) (r : ℤ) :
    tetraX k * tetraZ k ^ r * (tetraX k)⁻¹ = (tetraZ k * (tetraY k)⁻¹) ^ r ∧
    tetraX k * (tetraZ k * (tetraY k)⁻¹) ^ r * (tetraX k)⁻¹ = tetraZ k ^ r ∧
    tetraX k ^ 2 * tetraZ k ^ r * tetraX k ^ (-2 : ℤ) = tetraZ k ^ r :=
  conj_invol_zpow (tetraX_conj_tetraZ k) (by
    have hi : tetraX k * (tetraY k)⁻¹ * (tetraX k)⁻¹ = tetraY k := by
      simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv (tetraX_conj_tetraY k)
    rw [show tetraX k * (tetraZ k * (tetraY k)⁻¹) * (tetraX k)⁻¹ = (tetraX k * tetraZ k *
      (tetraX k)⁻¹) * (tetraX k * (tetraY k)⁻¹ * (tetraX k)⁻¹) by group, tetraX_conj_tetraZ, hi]
    group) r
private theorem tetra_conj_zpow_mod3 {k : ℕ} (a u₁ u₂ : TetraPresented k) (r : ℤ)
    (h1 : a * tetraZ k * a⁻¹ = u₁ * tetraZ k) (h2 : a * tetraZ k ^ 2 * a⁻¹ = u₂ * tetraZ k ^ 2)
    (h3 : a * tetraZ k ^ 3 * a⁻¹ = tetraZ k ^ 3) :
    a * tetraZ k ^ r * a⁻¹ = if r % 3 = 0 then tetraZ k ^ r
      else if r % 3 = 1 then u₁ * tetraZ k ^ r else u₂ * tetraZ k ^ r := by
  have h3q (q : ℤ) : a * tetraZ k ^ (3 * q) * a⁻¹ = tetraZ k ^ (3 * q) := by
    have h := map_zpow (MulAut.conj a) (tetraZ k ^ 3) q
    rw [MulAut.conj_apply, MulAut.conj_apply, h3, ← zpow_natCast, ← zpow_mul] at h; exact h
  have hdiv : r = r % 3 + 3 * (r / 3) := by omega
  have hsplit : a * tetraZ k ^ r * a⁻¹ =
      (a * tetraZ k ^ (r % 3) * a⁻¹) * tetraZ k ^ (3 * (r / 3)) := by
    conv_lhs => rw [hdiv, zpow_add]
    rw [show a * (tetraZ k ^ (r % 3) * tetraZ k ^ (3 * (r / 3))) * a⁻¹ =
      (a * tetraZ k ^ (r % 3) * a⁻¹) * (a * tetraZ k ^ (3 * (r / 3)) * a⁻¹) by group, h3q]
  have hz2 : tetraZ k ^ (2 : ℤ) = tetraZ k ^ 2 := zpow_natCast (tetraZ k) 2
  rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with hm | hm | hm
  · rw [ite_eq_left_iff.mpr (absurd hm ·), hsplit, hm, zpow_zero, mul_one, mul_inv_cancel,
      one_mul]; conv_rhs => rw [hdiv, hm, zero_add]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (absurd hm ·), hsplit, hm, zpow_one,
      h1, mul_assoc, ← zpow_one_add]; conv_rhs => rw [hdiv, hm]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hsplit, hm, hz2, h2,
      mul_assoc, ← hz2, ← zpow_add]; conv_rhs => rw [hdiv, hm]
theorem tetraX_conj_tetraZ_zpow (k : ℕ) (r : ℤ) :
    tetraX k * tetraZ k ^ r * (tetraX k)⁻¹ = if r % 3 = 0 then tetraZ k ^ r
      else if r % 3 = 1 then tetraX k * (tetraY k)⁻¹ * tetraZ k ^ r
      else tetraY k * tetraZ k ^ r := by
  have h1 : tetraX k * tetraZ k * (tetraX k)⁻¹ = tetraX k * (tetraY k)⁻¹ * tetraZ k := by
    rw [mul_assoc, (tetra_rel_ed1372 k).2.1, mul_assoc]
  have h2 : tetraX k * tetraZ k ^ 2 * (tetraX k)⁻¹ = tetraY k * tetraZ k ^ 2 := by
    simp only [sq]
    rw [show tetraX k * (tetraZ k * tetraZ k) * (tetraX k)⁻¹ = (tetraX k * tetraZ k *
      (tetraX k)⁻¹) * (tetraX k * tetraZ k * (tetraX k)⁻¹) by group, h1,
      show tetraX k * (tetraY k)⁻¹ * tetraZ k * (tetraX k * (tetraY k)⁻¹ * tetraZ k) =
        tetraX k * (tetraY k)⁻¹ * (tetraZ k * tetraX k) * (tetraY k)⁻¹ * tetraZ k by group,
      (tetra_rel_ed1372 k).1, show tetraX k * (tetraY k)⁻¹ * (tetraY k * tetraZ k) *
      (tetraY k)⁻¹ * tetraZ k = tetraX k * (tetraZ k * (tetraY k)⁻¹) * tetraZ k by group,
      (tetra_rel_35c845 k).2.2.2.1, (tetra_rel_d71836 k).2.2.2.1]; group
  exact tetra_conj_zpow_mod3 _ _ _ r h1 h2
    (conj_eq_self_of_comm (by simpa [zpow_neg] using (tetraZ_cube_conj k 1).2.2.2.1))
theorem tetraY_sq_conj_tetraZ (k : ℕ) (r : ℤ) :
    tetraY k * tetraZ k ^ r * (tetraY k)⁻¹ = ((tetraX k)⁻¹ * tetraZ k) ^ r ∧
    tetraY k * ((tetraX k)⁻¹ * tetraZ k) ^ r * (tetraY k)⁻¹ = tetraZ k ^ r ∧
    tetraY k ^ 2 * tetraZ k ^ r * tetraY k ^ (-2 : ℤ) = tetraZ k ^ r :=
  conj_invol_zpow (tetraY_conj_tetraZ k) (by
    have hi : tetraY k * (tetraX k)⁻¹ * (tetraY k)⁻¹ = tetraX k := by
      simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv (tetraY_conj_tetraX k)
    rw [show tetraY k * ((tetraX k)⁻¹ * tetraZ k) * (tetraY k)⁻¹ = (tetraY k * (tetraX k)⁻¹ *
      (tetraY k)⁻¹) * (tetraY k * tetraZ k * (tetraY k)⁻¹) by group, hi, tetraY_conj_tetraZ]
    group) r
theorem tetraY_conj_tetraZ_zpow (k : ℕ) (r : ℤ) :
    tetraY k * tetraZ k ^ r * (tetraY k)⁻¹ = if r % 3 = 0 then tetraZ k ^ r
      else if r % 3 = 1 then (tetraX k)⁻¹ * tetraZ k ^ r
      else tetraX k * tetraY k * tetraZ k ^ r := by
  have h1 := tetraY_conj_tetraZ k
  have h2 : tetraY k * tetraZ k ^ 2 * (tetraY k)⁻¹ = tetraX k * tetraY k * tetraZ k ^ 2 := by
    have hxi : (tetraX k)⁻¹ * (tetraY k)⁻¹ = tetraX k * tetraY k := by
      have hi := congrArg Inv.inv (tetra_rel_d71836 k).1; simp only [mul_inv_rev, inv_inv] at hi
      exact hi.trans (tetra_rel_d71836 k).2.2.1
    simp only [sq]
    rw [show tetraY k * (tetraZ k * tetraZ k) * (tetraY k)⁻¹ = (tetraY k * tetraZ k *
      (tetraY k)⁻¹) * (tetraY k * tetraZ k * (tetraY k)⁻¹) by group, h1,
      show (tetraX k)⁻¹ * tetraZ k * ((tetraX k)⁻¹ * tetraZ k) = (tetraX k)⁻¹ *
        (tetraZ k * (tetraX k)⁻¹) * tetraZ k by group, (tetra_rel_ed1372 k).2.1,
      show (tetraX k)⁻¹ * ((tetraY k)⁻¹ * tetraZ k) * tetraZ k =
        ((tetraX k)⁻¹ * (tetraY k)⁻¹) * (tetraZ k * tetraZ k) by group, hxi]
  exact tetra_conj_zpow_mod3 _ _ _ r h1 h2
    (conj_eq_self_of_comm (by simpa [zpow_neg] using (tetraZ_cube_conj k 1).2.2.2.2))
private def tetraQ8Tag (q : QuaternionGroup 2) (m : Fin 3) : Fin 7 :=
  match m.val, q with
  | 0, .a i => if i.val = 0 then 0 else if i.val = 2 then 1 else 6 | 0, .xa _ => 6
  | 1, .a i => if i.val = 0 ∨ i.val = 3 then 2 else 4
  | 1, .xa i => if i.val = 1 ∨ i.val = 2 then 2 else 4
  | _, .a i => if i.val = 0 ∨ i.val = 1 then 3 else 5
  | _, .xa i => if i.val = 0 ∨ i.val = 3 then 3 else 5
private def tetraQ8Rep : Fin 7 → QuaternionGroup 2 × Fin 3
  | 0 => (.a 0, 0) | 1 => (.a 2, 0) | 2 => (.a 0, 1) | 3 => (.a 0, 2)
  | 4 => (.a 1, 1) | 5 => (.a 2, 2) | 6 => (.a 1, 0)
private theorem tetraQ8Tag_conj (c q : QuaternionGroup 2) (h m : Fin 3) :
    tetraQ8Tag (c * tetraQ8CyclePow h q * tetraQ8CyclePow m c⁻¹) m = tetraQ8Tag q m := by
  revert c q h m; decide
/-- Representative of the $(t, l)$-th conjugacy class of `TetraPresented k`. -/
@[expose] def tetraClassRep (k : ℕ) (t : Fin 7) (l : Fin (3 ^ (k - 1))) : TetraPresented k :=
  match t with
  | 0 => tetraZ k ^ (3 * l.val) | 1 => tetraX k ^ 2 * tetraZ k ^ (3 * l.val)
  | 2 => tetraZ k ^ (3 * l.val + 1) | 3 => tetraZ k ^ (3 * l.val + 2)
  | 4 => tetraX k * tetraZ k ^ (3 * l.val + 1) | 5 => tetraX k ^ 2 * tetraZ k ^ (3 * l.val + 2)
  | 6 => tetraX k * tetraZ k ^ (3 * l.val)
section ClassDefs
variable (k : ℕ) (l : Fin (3 ^ (k - 1)))
/-- Singleton conjugacy class $\mathsf{1}_l = \{z^{3l}\}$. -/
def tetraClassOne : ConjClasses (TetraPresented k) := ConjClasses.mk (tetraClassRep k 0 l)
/-- Singleton conjugacy class $\mathsf{1}_l^+ = \{x^2 z^{3l}\}$. -/
def tetraClassOnePlus : ConjClasses (TetraPresented k) := ConjClasses.mk (tetraClassRep k 1 l)
/-- Four-element conjugacy class $\mathsf{4}_l^{\mathsf{a}}$ represented by $z^{3l+1}$. -/
def tetraClassFourA : ConjClasses (TetraPresented k) := ConjClasses.mk (tetraClassRep k 2 l)
/-- Four-element conjugacy class $\mathsf{4}_l^{\mathsf{b}}$ represented by $z^{3l+2}$. -/
def tetraClassFourB : ConjClasses (TetraPresented k) := ConjClasses.mk (tetraClassRep k 3 l)
/-- Four-element conjugacy class $\mathsf{4}_l^{\mathsf{c}}$ represented by $x z^{3l+1}$. -/
def tetraClassFourC : ConjClasses (TetraPresented k) := ConjClasses.mk (tetraClassRep k 4 l)
/-- Four-element conjugacy class $\mathsf{4}_l^{\mathsf{d}}$ represented by $x^2 z^{3l+2}$. -/
def tetraClassFourD : ConjClasses (TetraPresented k) := ConjClasses.mk (tetraClassRep k 5 l)
/-- Six-element conjugacy class $\mathsf{6}_l$ represented by $x z^{3l}$. -/
def tetraClassSix : ConjClasses (TetraPresented k) := ConjClasses.mk (tetraClassRep k 6 l)
end ClassDefs
private def tetraMod3 {k : ℕ} (u : Multiplicative (ZMod (3 ^ k))) : Fin 3 :=
  ⟨u.toAdd.val % 3, Nat.mod_lt _ (by decide)⟩
private theorem tetraTwist_apply {k : ℕ} (hk : 1 ≤ k) (u : Multiplicative (ZMod (3 ^ k)))
    (q : QuaternionGroup 2) : tetraTwist k hk u q = tetraQ8CyclePow (tetraMod3 u) q := by
  have hu : u = ofAdd (u.toAdd.val : ZMod (3 ^ k)) := by rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
  conv_lhs => rw [hu, tetraTwist, tetraZModHom_natCast]
  rw [← tetraQ8Cycle_pow_apply]; congr 1
  conv_lhs =>
    rw [← Nat.mod_add_div u.toAdd.val 3, pow_add, pow_mul, tetraQ8Cycle_cube, one_pow, mul_one]
  rfl
private def tetraClassKey {k : ℕ} (hk : 1 ≤ k) (g : TetraPresented k) :
    Fin 7 × Fin (3 ^ (k - 1)) :=
  let s := tetraPresentedEquivSemidirect k hk g; let r := s.right.toAdd.val
  (tetraQ8Tag s.left (tetraMod3 s.right),
    ⟨r / 3, by have := three_pow_split hk; have := s.right.toAdd.val_lt; omega⟩)
private theorem tetraClassKey_eq_iff {k : ℕ} (hk : 1 ≤ k) (g₁ g₂ : TetraPresented k) :
    IsConj g₁ g₂ ↔ tetraClassKey hk g₁ = tetraClassKey hk g₂ := by
  let e := tetraPresentedEquivSemidirect k hk
  have hkey : tetraClassKey hk g₁ = tetraClassKey hk g₂ ↔ (e g₁).right = (e g₂).right ∧
      tetraQ8Tag (e g₁).left (tetraMod3 (e g₁).right) =
        tetraQ8Tag (e g₂).left (tetraMod3 (e g₂).right) := by
    refine ⟨fun h ↦ ?_, fun ⟨hR, hT⟩ ↦ Prod.ext hT (Fin.ext (by
      change (e g₁).right.toAdd.val / 3 = (e g₂).right.toAdd.val / 3; rw [hR]))⟩
    obtain ⟨hT, hL⟩ := Prod.mk.inj h
    have hm : tetraMod3 (e g₁).right = tetraMod3 (e g₂).right := by
      have hm1 := (by decide : ∀ q u, (tetraQ8Rep (tetraQ8Tag q u)).2 = u) (e g₁).left
        (tetraMod3 (e g₁).right)
      have hm2 := (by decide : ∀ q u, (tetraQ8Rep (tetraQ8Tag q u)).2 = u) (e g₂).left
        (tetraMod3 (e g₂).right)
      rw [← hm1, ← hm2, hT]
    have hval : (e g₁).right.toAdd.val = (e g₂).right.toAdd.val := by
      have h1 := congrArg Fin.val hL; have h2 := congrArg Fin.val hm
      change (e g₁).right.toAdd.val / 3 = (e g₂).right.toAdd.val / 3 at h1
      change (e g₁).right.toAdd.val % 3 = (e g₂).right.toAdd.val % 3 at h2; omega
    exact ⟨toAdd.injective (ZMod.val_injective _ hval), hT⟩
  rw [hkey, show IsConj g₁ g₂ ↔ IsConj (e g₁) (e g₂) from by
    rw [isConj_iff, isConj_iff]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨e c, by rw [← map_mul, ← map_inv, ← map_mul, hc]⟩,
      fun ⟨c, hc⟩ ↦ ⟨e.symm c, e.injective (by simp [hc])⟩⟩, isConj_iff]
  have hsemi (c h : _) (s : QuaternionGroup 2 ⋊[tetraTwist k hk] Multiplicative (ZMod (3 ^ k))) :
      (⟨c, h⟩ * s * (⟨c, h⟩ : _ ⋊[tetraTwist k hk] _)⁻¹ : _ ⋊[tetraTwist k hk] _) =
        ⟨c * tetraQ8CyclePow (tetraMod3 h) s.left *
          tetraQ8CyclePow (tetraMod3 s.right) c⁻¹, s.right⟩ := by
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left]
      rw [← MulAut.mul_apply, ← map_mul,
        show h * s.right * h⁻¹ = s.right by rw [mul_comm h, mul_assoc, mul_inv_cancel, mul_one],
        tetraTwist_apply, tetraTwist_apply]
    · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  refine ⟨fun ⟨⟨c, h⟩, hEq⟩ ↦ ?_, fun ⟨hR, hT⟩ ↦ ?_⟩
  · rw [hsemi] at hEq; obtain ⟨hL, hR⟩ := SemidirectProduct.ext_iff.mp hEq
    exact ⟨hR, by rw [← hL, ← hR, tetraQ8Tag_conj]⟩
  · let m := tetraMod3 (e g₁).right; have h3le : 3 ≤ 3 ^ k := by
      have := three_pow_split hk; have : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide); omega
    have hw (q : QuaternionGroup 2) : ∃ (c : QuaternionGroup 2)
        (v : Multiplicative (ZMod (3 ^ k))), c * tetraQ8CyclePow (tetraMod3 v)
          (tetraQ8Rep (tetraQ8Tag q m)).1 * tetraQ8CyclePow m c⁻¹ = q := by
      obtain ⟨c, h, hc⟩ := (by decide : ∀ (q : QuaternionGroup 2) (m : Fin 3), ∃ c h,
        c * tetraQ8CyclePow h (tetraQ8Rep (tetraQ8Tag q m)).1 * tetraQ8CyclePow m c⁻¹ = q) q m
      refine ⟨c, ofAdd (h.val : ZMod (3 ^ k)), ?_⟩
      have hv : tetraMod3 (ofAdd (h.val : ZMod (3 ^ k))) = h := Fin.ext (by
        simp only [tetraMod3, toAdd_ofAdd]
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le h.isLt h3le), Nat.mod_eq_of_lt h.isLt])
      rwa [hv]
    obtain ⟨c₁, v₁, hc₁⟩ := hw (e g₁).left; obtain ⟨c₂, v₂, hc₂⟩ := hw (e g₂).left
    have hT' : tetraQ8Tag (e g₁).left m = tetraQ8Tag (e g₂).left m := by simpa [m, ← hR] using hT
    let s₀ : QuaternionGroup 2 ⋊[tetraTwist k hk] Multiplicative (ZMod (3 ^ k)) :=
      ⟨(tetraQ8Rep (tetraQ8Tag (e g₁).left m)).1, (e g₁).right⟩
    have hs₁ : (⟨c₁, v₁⟩ : _ ⋊[tetraTwist k hk] _) * s₀ * (⟨c₁, v₁⟩)⁻¹ = e g₁ := by
      rw [hsemi]; ext; exacts [hc₁, rfl]
    have hs₂ : (⟨c₂, v₂⟩ : _ ⋊[tetraTwist k hk] _) * s₀ * (⟨c₂, v₂⟩)⁻¹ = e g₂ := by
      rw [hsemi]; ext; · simpa [s₀, m, ← hR, congrArg (fun x ↦ (tetraQ8Rep x).1) hT'] using hc₂
      · exact hR
    exact ⟨⟨c₂, v₂⟩ * (⟨c₁, v₁⟩)⁻¹, by rw [← hs₁, ← hs₂]; group⟩
private theorem tetraClassKey_rep {k : ℕ} (hk : 1 ≤ k) (t : Fin 7) (l : Fin (3 ^ (k - 1))) :
    tetraClassKey hk (tetraClassRep k t l) = (t, l) := by
  have hrep : tetraPresentedEquivSemidirect k hk (tetraClassRep k t l) =
      ⟨(tetraQ8Rep t).1, ofAdd ((3 * l.val + (tetraQ8Rep t).2.val : ℕ) : ZMod (3 ^ k))⟩ := by
    have h0 (r : ℕ) := tetraNormal_semidirect hk 0 0 r
    have h1 (r : ℕ) := tetraNormal_semidirect hk 1 0 r
    have h2 (r : ℕ) := tetraNormal_semidirect hk 2 0 r
    simp only [pow_zero, one_mul, pow_one, mul_one,
      show (.a 1 : QuaternionGroup 2) ^ 2 = .a 2 by decide] at h0 h1 h2
    fin_cases t <;> first | exact h0 _ | exact h1 _ | exact h2 _
  have hlt : 3 * l.val + (tetraQ8Rep t).2.val < 3 ^ k := by
    have := three_pow_split hk; have := l.isLt; have := (tetraQ8Rep t).2.isLt; omega
  have hm : tetraMod3 (ofAdd ((3 * l.val + (tetraQ8Rep t).2.val : ℕ) : ZMod (3 ^ k))) =
      (tetraQ8Rep t).2 := Fin.ext (by
    simp only [tetraMod3, toAdd_ofAdd]
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (tetraQ8Rep t).2.isLt])
  refine Prod.ext ?_ (Fin.ext ?_)
  · simp only [tetraClassKey, hrep, hm]
    exact (by decide : ∀ u : Fin 7, tetraQ8Tag (tetraQ8Rep u).1 (tetraQ8Rep u).2 = u) t
  · simp only [tetraClassKey, hrep, toAdd_ofAdd, ZMod.val_natCast_of_lt hlt]
    have := (tetraQ8Rep t).2.isLt; omega
private theorem tetra_carrier_set {k : ℕ} (hk : 1 ≤ k) (t : Fin 7) (l : Fin (3 ^ (k - 1)))
    (m : ℕ) (hm : (tetraQ8Rep t).2.val = m) (S : Finset (Fin 4 × Fin 2))
    (hS : ∀ q : QuaternionGroup 2, tetraQ8Tag q (tetraQ8Rep t).2 = t ↔
      ∃ pq ∈ S, (.a 1 : QuaternionGroup 2) ^ pq.1.val * (.xa 0) ^ pq.2.val = q) :
    (ConjClasses.mk (tetraClassRep k t l)).carrier =
      (fun pq : Fin 4 × Fin 2 ↦ tetraX k ^ pq.1.val * tetraY k ^ pq.2.val *
        tetraZ k ^ (3 * l.val + m)) '' S ∧
    Nat.card (ConjClasses.mk (tetraClassRep k t l)).carrier = S.card := by
  subst hm; have hlt : 3 * l.val + (tetraQ8Rep t).2.val < 3 ^ k := by
    have := three_pow_split hk; have := l.isLt; have := (tetraQ8Rep t).2.isLt; omega
  have hcar : (ConjClasses.mk (tetraClassRep k t l)).carrier = (fun pq : Fin 4 × Fin 2 ↦
      tetraX k ^ pq.1.val * tetraY k ^ pq.2.val *
        tetraZ k ^ (3 * l.val + (tetraQ8Rep t).2.val)) '' S := by
    ext g; rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      tetraClassKey_eq_iff hk, tetraClassKey_rep hk, Set.mem_image]
    refine ⟨fun hk_eq ↦ ?_, ?_⟩
    · obtain ⟨hT, hL⟩ := Prod.mk.inj hk_eq
      have hm' : tetraMod3 (tetraPresentedEquivSemidirect k hk g).right = (tetraQ8Rep t).2 := by
        have := (by decide : ∀ q u, (tetraQ8Rep (tetraQ8Tag q u)).2 = u)
          (tetraPresentedEquivSemidirect k hk g).left
          (tetraMod3 (tetraPresentedEquivSemidirect k hk g).right)
        rw [hT] at this; exact this.symm
      rw [hm'] at hT; obtain ⟨pq, hpq, hu⟩ := (hS _).mp hT
      refine ⟨pq, hpq, (tetraPresentedEquivSemidirect k hk).injective (by
        rw [tetraNormal_semidirect hk, hu, SemidirectProduct.ext_iff]; refine ⟨rfl, ?_⟩
        apply toAdd.injective; apply ZMod.val_injective; simp only [toAdd_ofAdd]
        rw [ZMod.val_natCast_of_lt hlt]
        have h1 : (tetraPresentedEquivSemidirect k hk g).right.toAdd.val / 3 = l.val :=
          congrArg Fin.val hL
        have h2 : (tetraPresentedEquivSemidirect k hk g).right.toAdd.val % 3 =
            (tetraQ8Rep t).2.val := congrArg Fin.val hm'
        omega)⟩
    · rintro ⟨pq, hpq, rfl⟩; refine Prod.ext ?_ (Fin.ext ?_)
      · simp only [tetraClassKey, tetraNormal_semidirect hk, tetraMod3, toAdd_ofAdd,
          ZMod.val_natCast_of_lt hlt]
        rw [show (⟨(3 * l.val + (tetraQ8Rep t).2.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
          (tetraQ8Rep t).2 from Fin.ext (by
            dsimp only; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (tetraQ8Rep t).2.isLt])]
        exact (hS _).mpr ⟨pq, hpq, rfl⟩
      · simp only [tetraClassKey, tetraNormal_semidirect hk, toAdd_ofAdd,
          ZMod.val_natCast_of_lt hlt]; have := (tetraQ8Rep t).2.isLt; omega
  refine ⟨hcar, ?_⟩
  rw [hcar, Nat.card_image_of_injective (fun a b h ↦ by
    have h' := congrArg (tetraPresentedEquivSemidirect k hk) h
    rw [tetraNormal_semidirect hk, tetraNormal_semidirect hk, SemidirectProduct.ext_iff] at h'
    exact q8NormalFormEquiv.injective h'.1), Nat.card_coe_set_eq, Set.ncard_coe_finset]
section ClassCarriers
variable {k : ℕ} (hk : 1 ≤ k) (l : Fin (3 ^ (k - 1)))
include hk
theorem carrier_tetraClassOne : (tetraClassOne k l).carrier = {tetraZ k ^ (3 * l.val)} := by
  simpa [tetraClassOne] using (tetra_carrier_set hk 0 l 0 rfl {(0, 0)} (by decide)).1
theorem card_tetraClassOne : Nat.card (tetraClassOne k l).carrier = 1 :=
  (tetra_carrier_set hk 0 l 0 rfl {(0, 0)} (by decide)).2
theorem carrier_tetraClassOnePlus :
    (tetraClassOnePlus k l).carrier = {tetraX k ^ 2 * tetraZ k ^ (3 * l.val)} := by
  simpa [tetraClassOnePlus] using (tetra_carrier_set hk 1 l 0 rfl {(2, 0)} (by decide)).1
theorem card_tetraClassOnePlus : Nat.card (tetraClassOnePlus k l).carrier = 1 :=
  (tetra_carrier_set hk 1 l 0 rfl {(2, 0)} (by decide)).2
theorem carrier_tetraClassFourA : (tetraClassFourA k l).carrier =
    {tetraZ k ^ (3 * l.val + 1), tetraX k ^ 3 * tetraZ k ^ (3 * l.val + 1),
     tetraX k ^ 2 * tetraY k * tetraZ k ^ (3 * l.val + 1),
     tetraX k ^ 3 * tetraY k * tetraZ k ^ (3 * l.val + 1)} := by
  simpa [tetraClassFourA, Set.image_insert_eq, Set.insert_comm] using
    (tetra_carrier_set hk 2 l 1 rfl {(0, 0), (3, 0), (2, 1), (3, 1)} (by decide)).1
theorem card_tetraClassFourA : Nat.card (tetraClassFourA k l).carrier = 4 :=
  (tetra_carrier_set hk 2 l 1 rfl {(0, 0), (3, 0), (2, 1), (3, 1)} (by decide)).2
theorem carrier_tetraClassFourB : (tetraClassFourB k l).carrier =
    {tetraZ k ^ (3 * l.val + 2), tetraX k * tetraZ k ^ (3 * l.val + 2),
     tetraY k * tetraZ k ^ (3 * l.val + 2), tetraX k * tetraY k * tetraZ k ^ (3 * l.val + 2)} :=
  by simpa [tetraClassFourB, Set.image_insert_eq, Set.insert_comm] using
    (tetra_carrier_set hk 3 l 2 rfl {(0, 0), (1, 0), (0, 1), (1, 1)} (by decide)).1
theorem card_tetraClassFourB : Nat.card (tetraClassFourB k l).carrier = 4 :=
  (tetra_carrier_set hk 3 l 2 rfl {(0, 0), (1, 0), (0, 1), (1, 1)} (by decide)).2
theorem carrier_tetraClassFourC : (tetraClassFourC k l).carrier =
    {tetraX k * tetraZ k ^ (3 * l.val + 1), tetraX k ^ 2 * tetraZ k ^ (3 * l.val + 1),
     tetraY k * tetraZ k ^ (3 * l.val + 1), tetraX k * tetraY k * tetraZ k ^ (3 * l.val + 1)} :=
  by simpa [tetraClassFourC, Set.image_insert_eq, Set.insert_comm] using
    (tetra_carrier_set hk 4 l 1 rfl {(1, 0), (2, 0), (0, 1), (1, 1)} (by decide)).1
theorem card_tetraClassFourC : Nat.card (tetraClassFourC k l).carrier = 4 :=
  (tetra_carrier_set hk 4 l 1 rfl {(1, 0), (2, 0), (0, 1), (1, 1)} (by decide)).2
theorem carrier_tetraClassFourD : (tetraClassFourD k l).carrier =
    {tetraX k ^ 2 * tetraZ k ^ (3 * l.val + 2), tetraX k ^ 3 * tetraZ k ^ (3 * l.val + 2),
     tetraX k ^ 2 * tetraY k * tetraZ k ^ (3 * l.val + 2),
     tetraX k ^ 3 * tetraY k * tetraZ k ^ (3 * l.val + 2)} := by
  simpa [tetraClassFourD, Set.image_insert_eq, Set.insert_comm] using
    (tetra_carrier_set hk 5 l 2 rfl {(2, 0), (3, 0), (2, 1), (3, 1)} (by decide)).1
theorem card_tetraClassFourD : Nat.card (tetraClassFourD k l).carrier = 4 :=
  (tetra_carrier_set hk 5 l 2 rfl {(2, 0), (3, 0), (2, 1), (3, 1)} (by decide)).2
theorem carrier_tetraClassSix : (tetraClassSix k l).carrier =
    {tetraX k * tetraZ k ^ (3 * l.val), tetraY k * tetraZ k ^ (3 * l.val),
     tetraX k ^ 3 * tetraZ k ^ (3 * l.val), tetraX k * tetraY k * tetraZ k ^ (3 * l.val),
     tetraX k ^ 2 * tetraY k * tetraZ k ^ (3 * l.val),
     tetraX k ^ 3 * tetraY k * tetraZ k ^ (3 * l.val)} := by
  let S : Finset (Fin 4 × Fin 2) := {(1, 0), (0, 1), (3, 0), (1, 1), (2, 1), (3, 1)}
  simpa [tetraClassSix, S, Set.image_insert_eq, Set.insert_comm] using
    (tetra_carrier_set hk 6 l 0 rfl S (by decide)).1
theorem card_tetraClassSix : Nat.card (tetraClassSix k l).carrier = 6 :=
  (tetra_carrier_set hk 6 l 0 rfl {(1, 0), (0, 1), (3, 0), (1, 1), (2, 1), (3, 1)} (by decide)).2
end ClassCarriers
/-- Bijection between `Fin 7 × Fin (3 ^ (k - 1))` and `ConjClasses (TetraPresented k)`. -/
noncomputable def tetraConjClassesEquiv (k : ℕ) (hk : 1 ≤ k) :
    Fin 7 × Fin (3 ^ (k - 1)) ≃ ConjClasses (TetraPresented k) :=
  Equiv.ofBijective (fun tl ↦ ConjClasses.mk (tetraClassRep k tl.1 tl.2))
    ⟨fun ⟨t₁, l₁⟩ ⟨t₂, l₂⟩ h ↦ by
      have := (tetraClassKey_eq_iff hk _ _).mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      rwa [tetraClassKey_rep hk, tetraClassKey_rep hk] at this,
    fun C ↦ by
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      exact ⟨tetraClassKey hk g, ConjClasses.mk_eq_mk_iff_isConj.mpr
        ((tetraClassKey_eq_iff hk _ _).mpr (tetraClassKey_rep hk _ _))⟩⟩
@[simp] theorem tetraConjClassesEquiv_apply (k : ℕ) (hk : 1 ≤ k)
    (tl : Fin 7 × Fin (3 ^ (k - 1))) :
    tetraConjClassesEquiv k hk tl = ConjClasses.mk (tetraClassRep k tl.1 tl.2) := by rfl
theorem card_conjClasses_tetraPresented (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (ConjClasses (TetraPresented k)) = 7 * 3 ^ (k - 1) := by
  rw [← Nat.card_congr (tetraConjClassesEquiv k hk), Nat.card_prod, Nat.card_fin, Nat.card_fin]
private theorem sum_over_tetra_conjClasses {k : ℕ} (hk : 1 ≤ k) (f : TetraPresented k → ℂ)
    (hf : ∀ c g, f (c * g * c⁻¹) = f g) : ∑ g : TetraPresented k, f g =
      ∑ l : Fin (3 ^ (k - 1)), (f (tetraClassRep k 0 l) + f (tetraClassRep k 1 l) +
        4 * f (tetraClassRep k 2 l) + 4 * f (tetraClassRep k 3 l) + 4 * f (tetraClassRep k 4 l) +
        4 * f (tetraClassRep k 5 l) + 6 * f (tetraClassRep k 6 l)) := by
  classical
  rw [(Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (ConjClasses (TetraPresented k))))
      (g := ConjClasses.mk) (fun _ _ ↦ Finset.mem_univ _) f).symm,
    ← Equiv.sum_comp (tetraConjClassesEquiv k hk), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm (t : Fin 7) :
      ∑ g ∈ Finset.univ.filter (fun x ↦ ConjClasses.mk x = ConjClasses.mk (tetraClassRep k t l)),
        f g = (Nat.card (ConjClasses.mk (tetraClassRep k t l)).carrier : ℂ) *
          f (tetraClassRep k t l) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ f (tetraClassRep k t l)) fun g hg ↦ by
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (Finset.mem_filter.mp hg).2).symm; rw [← hc, hf], Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast; rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [Fin.sum_univ_seven]; simp_rw [tetraConjClassesEquiv_apply, hterm]
  have h0 := card_tetraClassOne hk l; have h1 := card_tetraClassOnePlus hk l
  have h2 := card_tetraClassFourA hk l; have h3 := card_tetraClassFourB hk l
  have h4 := card_tetraClassFourC hk l; have h5 := card_tetraClassFourD hk l
  have h6 := card_tetraClassSix hk l
  simp only [tetraClassOne, tetraClassOnePlus, tetraClassFourA, tetraClassFourB, tetraClassFourC,
    tetraClassFourD, tetraClassSix] at h0 h1 h2 h3 h4 h5 h6
  rw [h0, h1, h2, h3, h4, h5, h6]; push_cast; ring

/-! ### Irreducible Representations and Character Table of `P'_{8·3^k}` -/
private noncomputable def tetraAlphaChar (k j : ℕ) : TetraPresented k →* ℂˣ :=
  tetraPresentedLift 1 1 (Units.mk0 (tetraZeta k ^ j) (pow_ne_zero j (tetraZeta_ne_zero k)))
    (by simp) (by simp) (by simp) (by simp) (Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← pow_mul, mul_comm j (3 ^ k), pow_mul, tetraZeta_pow_self, one_pow]))
/-- One-dimensional representation $\alpha_j$ of `TetraPresented k`. -/
noncomputable def tetraAlpha (k j : ℕ) : Representation ℂ (TetraPresented k) ℂ where
  toFun g := (tetraAlphaChar k j g : ℂ) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := LinearMap.ext fun z ↦ by
    simp only [map_mul, Units.val_mul, Module.End.mul_eq_comp, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.comp_apply, smul_eq_mul]; ring
/-- Character $\chi_j$ of the one-dimensional representation $\alpha_j$. -/
noncomputable def tetraChi (k j : ℕ) : TetraPresented k → ℂ := (tetraAlpha k j).character
theorem tetraChi_def (k j : ℕ) : tetraChi k j = (tetraAlpha k j).character := by rfl
instance isIrreducible_tetraAlpha (k j : ℕ) : (tetraAlpha k j).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
theorem character_tetraAlpha_normalForm (k j p q r : ℕ) :
    (tetraAlpha k j).character (tetraX k ^ p * tetraY k ^ q * tetraZ k ^ r) =
      tetraZeta k ^ (r * j) := by
  rw [← mul_comm j r, pow_mul]; simp [Representation.character, tetraAlpha, tetraAlphaChar]
private structure TetraMatSpec (n : ℕ) where
  (X Y Z0 : Matrix (Fin n) (Fin n) ℂ) (ε : ℂ) (hε : ε ^ 2 = 1)
  (hx2 : X ^ 2 = ε • 1) (hy2 : Y ^ 2 = ε • 1) (hxy2 : (X * Y) ^ 2 = ε • 1)
  (hz3 : Z0 ^ 3 = 1) (hzx : Z0 * X = Y * Z0) (hzy : Z0 * Y = X * Y * Z0)
private noncomputable def tetraMatrixLift {n k : ℕ} (hk : 1 ≤ k) (m : ℕ) (S : TetraMatSpec n) :
    TetraPresented k →* (Matrix (Fin n) (Fin n) ℂ)ˣ := by
  have he (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ^ 2 = S.ε • 1) :
      M * (S.ε • M) = 1 ∧ (S.ε • M) * M = 1 := by
    have h : S.ε • M ^ 2 = 1 := by rw [hM, smul_smul, ← sq, S.hε, one_smul]
    exact ⟨by rwa [mul_smul_comm, ← sq], by rwa [smul_mul_assoc, ← sq]⟩
  let ux : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨S.X, S.ε • S.X, (he S.X S.hx2).1, (he S.X S.hx2).2⟩
  let uy : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨S.Y, S.ε • S.Y, (he S.Y S.hy2).1, (he S.Y S.hy2).2⟩
  let uz : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨tetraZeta k ^ m • S.Z0, (tetraZeta k ^ m)⁻¹ • S.Z0 ^ 2,
    by simp [smul_smul, ← pow_succ', S.hz3], by simp [smul_smul, ← pow_succ, S.hz3]⟩
  refine tetraPresentedLift ux uy uz (Units.ext (by simp [ux, uy, S.hx2, S.hxy2]))
    (Units.ext (by simp [ux, uy, S.hy2, S.hxy2])) (Units.ext ?_) (Units.ext ?_) (Units.ext ?_)
  · change (tetraZeta k ^ m • S.Z0) * S.X * ((tetraZeta k ^ m)⁻¹ • S.Z0 ^ 2) = S.Y
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero m (tetraZeta_ne_zero k)), one_smul, S.hzx, mul_assoc,
      ← pow_succ', S.hz3, mul_one]
  · change (tetraZeta k ^ m • S.Z0) * S.Y * ((tetraZeta k ^ m)⁻¹ • S.Z0 ^ 2) = S.X * S.Y
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero m (tetraZeta_ne_zero k)), one_smul, S.hzy,
      mul_assoc, mul_assoc, ← pow_succ', S.hz3, mul_one]
  · change (tetraZeta k ^ m • S.Z0) ^ (3 ^ k) = 1
    rw [smul_pow, ← pow_mul, mul_comm m, pow_mul, tetraZeta_pow_self, one_pow, one_smul,
      ← three_pow_split hk, pow_mul, S.hz3, one_pow]
private theorem tetraMatrixLift_x {n k : ℕ} (hk : 1 ≤ k) (m : ℕ) (S : TetraMatSpec n) :
    (tetraMatrixLift hk m S (tetraX k) : Matrix (Fin n) (Fin n) ℂ) = S.X := by
  simp [tetraMatrixLift]
private theorem tetraMatrixLift_x2 {n k : ℕ} (hk : 1 ≤ k) (m : ℕ) (S : TetraMatSpec n) :
    (tetraMatrixLift hk m S (tetraX k ^ 2) : Matrix (Fin n) (Fin n) ℂ) = S.ε • 1 := by
  rw [map_pow, Units.val_pow_eq_pow_val, tetraMatrixLift_x, S.hx2]
private theorem tetraMatrixLift_zpow {n k : ℕ} (hk : 1 ≤ k) (m r : ℕ) (S : TetraMatSpec n) :
    (tetraMatrixLift hk m S (tetraZ k ^ r) : Matrix (Fin n) (Fin n) ℂ) =
      tetraZeta k ^ (r * m) • S.Z0 ^ (r % 3) := by
  have hz : (tetraMatrixLift hk m S (tetraZ k) : Matrix (Fin n) (Fin n) ℂ) =
      tetraZeta k ^ m • S.Z0 := by simp [tetraMatrixLift]
  rw [map_pow, Units.val_pow_eq_pow_val, hz, smul_pow, ← pow_mul, mul_comm m r]; congr 1
  conv_lhs => rw [← Nat.mod_add_div r 3]
  rw [pow_add, pow_mul, S.hz3, one_pow, mul_one]
private noncomputable def tetraMatRep {n k : ℕ}
    (φ : TetraPresented k →* (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Representation ℂ (TetraPresented k) (Fin n → ℂ) where
  toFun g := ((φ g : Matrix (Fin n) (Fin n) ℂ)).toLin'
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := by simp [Module.End.mul_eq_comp, Matrix.toLin'_mul]
private theorem tetraMatRep_char {n k : ℕ}
    (φ : TetraPresented k →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (g : TetraPresented k) :
    (tetraMatRep φ).character g = (φ g : Matrix (Fin n) (Fin n) ℂ).trace := by
  rw [Representation.character, tetraMatRep, MonoidHom.coe_mk, OneHom.coe_mk]
  exact Matrix.trace_toLin'_eq _
private theorem tetraMatRep_char_reps {n k : ℕ} (hk : 1 ≤ k) (m : ℕ) (S : TetraMatSpec n)
    (l : Fin (3 ^ (k - 1))) :
    (tetraMatRep (tetraMatrixLift hk m S)).character (tetraClassRep k 0 l) =
      tetraZeta k ^ (3 * l.val * m) * (n : ℂ) ∧
    (tetraMatRep (tetraMatrixLift hk m S)).character (tetraClassRep k 1 l) =
      S.ε * tetraZeta k ^ (3 * l.val * m) * (n : ℂ) ∧
    (tetraMatRep (tetraMatrixLift hk m S)).character (tetraClassRep k 2 l) =
      tetraZeta k ^ ((3 * l.val + 1) * m) * S.Z0.trace ∧
    (tetraMatRep (tetraMatrixLift hk m S)).character (tetraClassRep k 3 l) =
      tetraZeta k ^ ((3 * l.val + 2) * m) * (S.Z0 ^ 2).trace ∧
    (tetraMatRep (tetraMatrixLift hk m S)).character (tetraClassRep k 4 l) =
      tetraZeta k ^ ((3 * l.val + 1) * m) * (S.X * S.Z0).trace ∧
    (tetraMatRep (tetraMatrixLift hk m S)).character (tetraClassRep k 5 l) =
      S.ε * tetraZeta k ^ ((3 * l.val + 2) * m) * (S.Z0 ^ 2).trace ∧
    (tetraMatRep (tetraMatrixLift hk m S)).character (tetraClassRep k 6 l) =
      tetraZeta k ^ (3 * l.val * m) * S.X.trace := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tetraMatRep_char, tetraClassRep, map_mul,
    Units.val_mul, tetraMatrixLift_x, tetraMatrixLift_x2, tetraMatrixLift_zpow]
  · simp [Nat.mul_mod_right]
  · simp [Nat.mul_mod_right]; ring
  · rw [show (3 * l.val + 1) % 3 = 1 by omega]; simp
  · rw [show (3 * l.val + 2) % 3 = 2 by omega]; simp
  · rw [show (3 * l.val + 1) % 3 = 1 by omega]; simp
  · rw [show (3 * l.val + 2) % 3 = 2 by omega]; simp; ring
  · rw [show (3 * l.val) % 3 = 0 by omega]; simp
private theorem tetraMatRep_pairing {n k : ℕ} (hk : 1 ≤ k) (m : ℕ) (S : TetraMatSpec n)
    (h24 : 2 * (n : ℂ) ^ 2 + 12 * S.Z0.trace * (S.Z0 ^ 2).trace +
      4 * S.ε * (S.X * S.Z0).trace * (S.Z0 ^ 2 * S.X).trace + 6 * S.ε * S.X.trace ^ 2 = 24) :
    characterPairing (ofCharacter (tetraMatRep (tetraMatrixLift hk m S)))
      (ofCharacter (tetraMatRep (tetraMatrixLift hk m S))) = 1 := by
  set φ := tetraMatrixLift hk m S; set ρ := tetraMatRep φ
  have hε0 : S.ε ≠ 0 := fun h ↦ by have := S.hε; rw [h] at this; norm_num at this
  have hinv (g : TetraPresented k) (a : ℂ) (M Minv : Matrix (Fin n) (Fin n) ℂ)
      (hM : (φ g : Matrix (Fin n) (Fin n) ℂ) = a • M) (ha : a ≠ 0) (hMinv : M * Minv = 1) :
      ρ.character g⁻¹ = a⁻¹ * Minv.trace := by
    have h1 : (φ g : Matrix (Fin n) (Fin n) ℂ) * (a⁻¹ • Minv) = 1 := by
      rw [hM, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ ha, one_smul, hMinv]
    have hgi : (φ g⁻¹ : Matrix (Fin n) (Fin n) ℂ) = a⁻¹ • Minv := by
      simpa [← mul_assoc, ← Units.val_mul, ← map_mul] using
        (congrArg (fun X ↦ (φ g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X) h1).symm
    rw [tetraMatRep_char, hgi, Matrix.trace_smul, smul_eq_mul]
  have hXi : S.X * (S.ε • S.X) = 1 := by
    rw [mul_smul_comm, ← sq, S.hx2, smul_smul, ← sq, S.hε, one_smul]
  have hz0i : S.Z0 * S.Z0 ^ 2 = 1 := by rw [← pow_succ', S.hz3]
  have hz02i : S.Z0 ^ 2 * S.Z0 = 1 := by rw [← pow_succ, S.hz3]
  have hXZ0i : (S.X * S.Z0) * (S.Z0 ^ 2 * (S.ε • S.X)) = 1 := by
    rw [mul_assoc, ← mul_assoc S.Z0, hz0i, one_mul, hXi]
  rw [characterPairing_ofCharacter]; change _ * ∑ g, ρ.character g * ρ.character g⁻¹ = 1
  rw [sum_over_tetra_conjClasses hk (fun g ↦ ρ.character g * ρ.character g⁻¹) (fun c g ↦ by
    rw [Representation.char_conj ρ g c, show (c * g * c⁻¹)⁻¹ = c * g⁻¹ * c⁻¹ by group,
      Representation.char_conj ρ g⁻¹ c])]
  rw [Finset.sum_congr rfl (g := fun _ ↦ (24 : ℂ)) fun l _ ↦ ?_, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card_tetraPresented k hk,
    ← three_pow_split hk]
  · have h3p : (3 ^ (k - 1) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; field_simp [h3p]; ring
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := tetraMatRep_char_reps hk m S l
    have hzn := fun e ↦ pow_ne_zero e (tetraZeta_ne_zero k)
    have hi0 := hinv (tetraClassRep k 0 l) _ 1 1 (by
      rw [tetraClassRep, tetraMatrixLift_zpow, show (3 * l.val) % 3 = 0 by omega, pow_zero])
      (hzn _) (mul_one _)
    have hi1 := hinv (tetraClassRep k 1 l) (S.ε * tetraZeta k ^ (3 * l.val * m)) 1 1 (by
      rw [tetraClassRep, map_mul, Units.val_mul, tetraMatrixLift_x2, tetraMatrixLift_zpow,
        show (3 * l.val) % 3 = 0 by omega, pow_zero]; simp [smul_smul, mul_comm S.ε])
      (mul_ne_zero hε0 (hzn _)) (mul_one _)
    have hi2 := hinv (tetraClassRep k 2 l) _ _ _ (by
      rw [tetraClassRep, tetraMatrixLift_zpow, show (3 * l.val + 1) % 3 = 1 by omega, pow_one])
      (hzn _) hz0i
    have hi3 := hinv (tetraClassRep k 3 l) _ _ _ (by
      rw [tetraClassRep, tetraMatrixLift_zpow, show (3 * l.val + 2) % 3 = 2 by omega])
      (hzn _) hz02i
    have hi4 := hinv (tetraClassRep k 4 l) _ _ _ (by
      rw [tetraClassRep, map_mul, Units.val_mul, tetraMatrixLift_x, tetraMatrixLift_zpow,
        show (3 * l.val + 1) % 3 = 1 by omega, pow_one, Matrix.mul_smul]) (hzn _) hXZ0i
    have hi5 := hinv (tetraClassRep k 5 l) (S.ε * tetraZeta k ^ ((3 * l.val + 2) * m)) _ _ (by
      rw [tetraClassRep, map_mul, Units.val_mul, tetraMatrixLift_x2, tetraMatrixLift_zpow,
        show (3 * l.val + 2) % 3 = 2 by omega]; simp [smul_smul, mul_comm S.ε])
      (mul_ne_zero hε0 (hzn _)) hz02i
    have hi6 := hinv (tetraClassRep k 6 l) _ _ _ (by
      rw [tetraClassRep, map_mul, Units.val_mul, tetraMatrixLift_x, tetraMatrixLift_zpow,
        show (3 * l.val) % 3 = 0 by omega, pow_zero, Matrix.mul_smul, mul_one]) (hzn _) hXi
    rw [c0, c1, c2, c3, c4, c5, c6, hi0, hi1, hi2, hi3, hi4, hi5, hi6]
    simp only [Matrix.trace_one, Fintype.card_fin, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    field_simp [hε0, hzn (3 * l.val * m), hzn ((3 * l.val + 1) * m), hzn ((3 * l.val + 2) * m)]
    linear_combination h24
private theorem tetra_isIrreducible_of_pairing {k n : ℕ} (hk : 1 ≤ k)
    (ρ : Representation ℂ (TetraPresented k) (Fin n → ℂ))
    (hpair : characterPairing (ofCharacter ρ) (ofCharacter ρ) = 1) : ρ.IsIrreducible := by
  have : NeZero (Nat.card (TetraPresented k) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (by rw [card_tetraPresented k hk]; positivity)⟩
  let _ : Invertible (Nat.card (TetraPresented k) : ℂ) := invertibleOfNonzero (NeZero.ne _)
  rw [characterPairing_ofCharacter_eq_finrank] at hpair
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (by exact_mod_cast hpair)
/-- Generator matrix $\varrho_j(x)$ of the two-dimensional representation $\varrho_j$. -/
noncomputable def tetraRhoMatrixX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, tetraOmega3 ^ 2], ![-tetraOmega3, 0]]
/-- Generator matrix $\varrho_j(y)$ of the two-dimensional representation $\varrho_j$. -/
noncomputable def tetraRhoMatrixY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![tetraOmega3 ^ 2, 1], ![tetraOmega3 ^ 2, -tetraOmega3 ^ 2]]
/-- Base generator matrix $\varrho_0(z)$ of the two-dimensional representation $\varrho_0$. -/
noncomputable def tetraRhoMatrixZ0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, tetraOmega3], ![-tetraOmega3 ^ 2, -1]]
/-- Generator matrix $\varrho_j(z) = \zeta_{3^k}^j \varrho_0(z)$. -/
noncomputable def tetraRhoMatrixZ (k j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tetraZeta k ^ j • tetraRhoMatrixZ0
private noncomputable def om3Mat (p : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ (p.1 i j : ℂ) + (p.2 i j : ℂ) * tetraOmega3
private def om3Mul (p q : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
private theorem om3Mat_mul (p q : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    om3Mat p * om3Mat q = om3Mat (om3Mul p q) := by
  ext i j; simp only [om3Mat, om3Mul, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination ((p.2 i 0 : ℂ) * q.2 0 j + (p.2 i 1 : ℂ) * q.2 1 j) *
    tetraOmega3_sq_add_add_one
private def rhoXInt : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  (Matrix.of ![![0, -1], ![0, 0]], Matrix.of ![![0, -1], ![-1, 0]])
private def rhoYInt : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  (Matrix.of ![![-1, 1], ![-1, 1]], Matrix.of ![![-1, 0], ![-1, 1]])
private def rhoZ0Int : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  (Matrix.of ![![0, 0], ![1, -1]], Matrix.of ![![0, 1], ![1, 0]])
private theorem rho_om3_eqs : tetraRhoMatrixX = om3Mat rhoXInt ∧
    tetraRhoMatrixY = om3Mat rhoYInt ∧ tetraRhoMatrixZ0 = om3Mat rhoZ0Int := by
  have hp2 : tetraOmega3 ^ 2 = -tetraOmega3 - 1 := by
    linear_combination tetraOmega3_sq_add_add_one
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [tetraRhoMatrixX, tetraRhoMatrixY, tetraRhoMatrixZ0, om3Mat, rhoXInt, rhoYInt,
      rhoZ0Int, hp2] <;> ring
private noncomputable def tetraRhoSpec : TetraMatSpec 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ : om3Mul rhoXInt rhoXInt = (-1, 0) ∧
    om3Mul rhoYInt rhoYInt = (-1, 0) ∧
    om3Mul (om3Mul rhoXInt rhoYInt) (om3Mul rhoXInt rhoYInt) = (-1, 0) ∧
    om3Mul (om3Mul rhoZ0Int rhoZ0Int) rhoZ0Int = (1, 0) ∧
    om3Mul rhoZ0Int rhoXInt = om3Mul rhoYInt rhoZ0Int ∧
    om3Mul rhoZ0Int rhoYInt = om3Mul (om3Mul rhoXInt rhoYInt) rhoZ0Int := by decide
  have hone : om3Mat (1, 0) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [om3Mat]
  have hmone : om3Mat (-1, 0) = (-1 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [om3Mat]
  obtain ⟨hx, hy, hz⟩ := rho_om3_eqs
  exact ⟨tetraRhoMatrixX, tetraRhoMatrixY, tetraRhoMatrixZ0, -1, by norm_num,
    by rw [hx, sq, om3Mat_mul, h1, hmone], by rw [hy, sq, om3Mat_mul, h2, hmone],
    by rw [hx, hy, sq, om3Mat_mul, om3Mat_mul, h3, hmone],
    by rw [hz, pow_succ, sq, om3Mat_mul, om3Mat_mul, h4, hone],
    by rw [hz, hx, hy, om3Mat_mul, om3Mat_mul, h5],
    by rw [hz, hx, hy, om3Mat_mul, om3Mat_mul, om3Mat_mul, h6]⟩
private theorem tetraRho_traces :
    tetraRhoMatrixZ0.trace = -1 ∧ (tetraRhoMatrixZ0 ^ 2).trace = -1 ∧
    (tetraRhoMatrixX * tetraRhoMatrixZ0).trace = 1 ∧ tetraRhoMatrixX.trace = 0 ∧
    (tetraRhoMatrixZ0 ^ 2 * tetraRhoMatrixX).trace = -1 := by
  have hom_tr (p : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
      (om3Mat p).trace = (p.1.trace : ℂ) + (p.2.trace : ℂ) * tetraOmega3 := by
    simp [om3Mat, Matrix.trace_fin_two]; ring
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, e1, e2⟩ : rhoZ0Int.1.trace = -1 ∧ rhoZ0Int.2.trace = 0 ∧
      (om3Mul rhoZ0Int rhoZ0Int).1.trace = -1 ∧ (om3Mul rhoZ0Int rhoZ0Int).2.trace = 0 ∧
      (om3Mul rhoXInt rhoZ0Int).1.trace = 1 ∧ (om3Mul rhoXInt rhoZ0Int).2.trace = 0 ∧
      rhoXInt.1.trace = 0 ∧ rhoXInt.2.trace = 0 ∧
      (om3Mul (om3Mul rhoZ0Int rhoZ0Int) rhoXInt).1.trace = -1 ∧
      (om3Mul (om3Mul rhoZ0Int rhoZ0Int) rhoXInt).2.trace = 0 := by decide
  obtain ⟨hx, _, hz⟩ := rho_om3_eqs
  exact ⟨by rw [hz, hom_tr, a1, a2]; norm_num,
    by rw [hz, sq, om3Mat_mul, hom_tr, b1, b2]; norm_num,
    by rw [hx, hz, om3Mat_mul, hom_tr, c1, c2]; norm_num,
    by rw [hx, hom_tr, d1, d2]; norm_num,
    by rw [hz, hx, sq, om3Mat_mul, om3Mat_mul, hom_tr, e1, e2]; norm_num⟩
section RhoDefs
variable (k : ℕ) (hk : 1 ≤ k) (j : ℕ)
/-- Matrix homomorphism `TetraPresented k →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ` for $\varrho_j$. -/
noncomputable def tetraRhoHom : TetraPresented k →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  tetraMatrixLift hk j tetraRhoSpec
/-- Two-dimensional representation $\varrho_j$ of `TetraPresented k`. -/
noncomputable def tetraRho : Representation ℂ (TetraPresented k) (Fin 2 → ℂ) :=
  tetraMatRep (tetraRhoHom k hk j)
/-- Character $\psi_j$ of the two-dimensional representation $\varrho_j$. -/
noncomputable def tetraPsi : TetraPresented k → ℂ := (tetraRho k hk j).character
theorem tetraPsi_def : tetraPsi k hk j = (tetraRho k hk j).character := by rfl
theorem character_tetraRho_reps (l : Fin (3 ^ (k - 1))) :
    (tetraRho k hk j).character (tetraClassRep k 0 l) = 2 * tetraZeta k ^ (3 * l.val * j) ∧
    (tetraRho k hk j).character (tetraClassRep k 1 l) = -2 * tetraZeta k ^ (3 * l.val * j) ∧
    (tetraRho k hk j).character (tetraClassRep k 2 l) = -tetraZeta k ^ ((3 * l.val + 1) * j) ∧
    (tetraRho k hk j).character (tetraClassRep k 3 l) = -tetraZeta k ^ ((3 * l.val + 2) * j) ∧
    (tetraRho k hk j).character (tetraClassRep k 4 l) = tetraZeta k ^ ((3 * l.val + 1) * j) ∧
    (tetraRho k hk j).character (tetraClassRep k 5 l) = tetraZeta k ^ ((3 * l.val + 2) * j) ∧
    (tetraRho k hk j).character (tetraClassRep k 6 l) = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := tetraMatRep_char_reps hk j tetraRhoSpec l
  obtain ⟨tz0, tz02, txz0, tx, _⟩ := tetraRho_traces
  exact ⟨by rw [tetraRho, tetraRhoHom, c0]; ring,
    by rw [tetraRho, tetraRhoHom, c1]; simp only [tetraRhoSpec]; ring,
    by rw [tetraRho, tetraRhoHom, c2]; simp only [tetraRhoSpec, tz0]; ring,
    by rw [tetraRho, tetraRhoHom, c3]; simp only [tetraRhoSpec, tz02]; ring,
    by rw [tetraRho, tetraRhoHom, c4]; simp only [tetraRhoSpec, txz0]; ring,
    by rw [tetraRho, tetraRhoHom, c5]; simp only [tetraRhoSpec, tz02]; ring,
    by rw [tetraRho, tetraRhoHom, c6]; simp only [tetraRhoSpec, tx]; ring⟩
theorem characterPairing_tetraRho_self :
    characterPairing (ofCharacter (tetraRho k hk j)) (ofCharacter (tetraRho k hk j)) = 1 :=
  tetraMatRep_pairing hk j tetraRhoSpec (by
    obtain ⟨tz0, tz02, txz0, tx, tz2x⟩ := tetraRho_traces
    simp only [tetraRhoSpec, tz0, tz02, txz0, tx, tz2x]; norm_num)
theorem isIrreducible_tetraRho : (tetraRho k hk j).IsIrreducible :=
  tetra_isIrreducible_of_pairing hk _ (characterPairing_tetraRho_self k hk j)
end RhoDefs
theorem tetraRho_det_sub_one_ne_zero {k : ℕ} (hk : 2 ≤ k) {g : TetraPresented k} (hg : g ≠ 1) :
    ((tetraRhoHom k (by omega) 1 g : Matrix (Fin 2) (Fin 2) ℂ) - 1).det ≠ 0 := by
  have hk1 : 1 ≤ k := by omega
  have hdet_eq (h : TetraPresented k) :
      ((tetraRhoHom k hk1 1 h : Matrix (Fin 2) (Fin 2) ℂ) - 1).det =
        (tetraRhoHom k hk1 1 h : Matrix (Fin 2) (Fin 2) ℂ).det -
          (tetraRho k hk1 1).character h + 1 := by
    rw [tetraRho, tetraMatRep_char]; simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  have hdet_gen (h : TetraPresented k) :
      (tetraRhoHom k hk1 1 h : Matrix (Fin 2) (Fin 2) ℂ).det = tetraAlphaChar k 2 h := by
    have heq : (Units.map Matrix.detMonoidHom).comp (tetraRhoHom k hk1 1) =
        tetraAlphaChar k 2 := by
      refine tetraPresented_hom_ext (Units.ext ?_) (Units.ext ?_) (Units.ext ?_) <;>
        simp only [MonoidHom.comp_apply, Units.coe_map, Matrix.coe_detMonoidHom, tetraRhoHom,
          tetraAlphaChar, tetraMatrixLift, tetraRhoSpec, tetraPresentedLift_x,
          tetraPresentedLift_y, tetraPresentedLift_z, Units.val_one, Units.val_mk0]
      · simp [tetraRhoMatrixX, Matrix.det_fin_two]; linear_combination tetraOmega3_cube
      · simp [tetraRhoMatrixY, Matrix.det_fin_two]
        linear_combination -tetraOmega3 * tetraOmega3_cube - tetraOmega3_sq_add_add_one
      · simp [tetraRhoMatrixZ0, Matrix.det_fin_two]
        linear_combination tetraZeta k ^ 2 * tetraOmega3_cube
    exact congrArg Units.val (DFunLike.congr_fun heq h)
  obtain ⟨⟨t, l⟩, htl⟩ := (tetraConjClassesEquiv k hk1).surjective (ConjClasses.mk g)
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (tetraConjClassesEquiv_apply k hk1 (t, l) ▸ htl))
  rw [show ((tetraRhoHom k hk1 1 g : Matrix (Fin 2) (Fin 2) ℂ) - 1).det =
      ((tetraRhoHom k hk1 1 (tetraClassRep k t l) : Matrix (Fin 2) (Fin 2) ℂ) - 1).det by
    rw [hdet_eq, hdet_eq, hdet_gen, hdet_gen, ← hc,
      Representation.char_conj (tetraRho k hk1 1) (tetraClassRep k t l) c]
    simp [map_mul, map_inv], hdet_eq, hdet_gen]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := character_tetraRho_reps k hk1 1 l
  have h3k := three_pow_split hk1; have hprim := isPrimitiveRoot_tetraZeta k
  have hal (p r : ℕ) : (tetraAlphaChar k 2 (tetraX k ^ p * tetraZ k ^ r) : ℂ) =
      tetraZeta k ^ (2 * r) := by simp [tetraAlphaChar, ← pow_mul, mul_comm]
  have halz (r : ℕ) : (tetraAlphaChar k 2 (tetraZ k ^ r) : ℂ) = tetraZeta k ^ (2 * r) := by
    simpa using hal 0 r
  have hal1 (r : ℕ) : (tetraAlphaChar k 2 (tetraX k * tetraZ k ^ r) : ℂ) =
      tetraZeta k ^ (2 * r) := by simpa using hal 1 r
  have hnot3 (m : ℕ) (hm : ¬ 3 ∣ m) (hs : tetraZeta k ^ (2 * m) + tetraZeta k ^ m + 1 = 0 ∨
      tetraZeta k ^ (2 * m) - tetraZeta k ^ m + 1 = 0) : False := by
    have hz6 : tetraZeta k ^ (3 * (2 * m)) = 1 := by
      set w := tetraZeta k ^ m
      have hsq : tetraZeta k ^ (2 * m) = w ^ 2 := by rw [← pow_mul, mul_comm]
      rw [show 3 * (2 * m) = m * 6 by ring, pow_mul]; rcases hs with h | h <;> rw [hsq] at h
      · exact sub_eq_zero.mp (by linear_combination (w ^ 4 - w ^ 3 + w - 1) * h)
      · exact sub_eq_zero.mp (by linear_combination (w ^ 4 + w ^ 3 - w - 1) * h)
    have hdvd : 3 ^ (k - 1) ∣ 2 * m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
      (h3k.symm ▸ hprim.dvd_of_pow_eq_one _ hz6)
    have := dvd_trans (dvd_pow_self 3 (by omega) : 3 ∣ 3 ^ (k - 1)) hdvd; omega
  have hl_of_cop (a : ℕ) (hcop : Nat.Coprime (3 ^ (k - 1)) a)
      (hpow : tetraZeta k ^ (3 * (a * l.val)) = 1) : l.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
        (h3k.symm ▸ hprim.dvd_of_pow_eq_one _ hpow))) l.isLt
  match t with
  | 0 =>
    rw [c0, tetraClassRep, halz, mul_one]; intro h0
    have hl0 := hl_of_cop 1 (Nat.coprime_one_right _) (by
      rw [one_mul]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [sub_sq, ← pow_mul, mul_comm (3 * l.val) 2]; linear_combination h0)))
    exact hg (by rw [← hc]; simp [tetraClassRep, hl0])
  | 1 =>
    rw [c1, tetraClassRep, hal, mul_one]; intro h0
    have hzm1 : tetraZeta k ^ (3 * l.val) = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp
      (by rw [add_sq, ← pow_mul, mul_comm (3 * l.val) 2]; linear_combination h0))
    have hl0 := hl_of_cop 2 (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (by decide)).pow_left _) (by
        rw [show 3 * (2 * l.val) = 3 * l.val * 2 by ring, pow_mul, hzm1]; norm_num)
    rw [hl0, mul_zero, pow_zero] at hzm1; norm_num at hzm1
  | 2 => rw [c2, tetraClassRep, halz, mul_one]
         exact fun h0 ↦ hnot3 (3 * l.val + 1) (by omega) (Or.inl (by linear_combination h0))
  | 3 => rw [c3, tetraClassRep, halz, mul_one]
         exact fun h0 ↦ hnot3 (3 * l.val + 2) (by omega) (Or.inl (by linear_combination h0))
  | 4 => rw [c4, tetraClassRep, hal1, mul_one]
         exact fun h0 ↦ hnot3 (3 * l.val + 1) (by omega) (Or.inr h0)
  | 5 => rw [c5, tetraClassRep, hal, mul_one]
         exact fun h0 ↦ hnot3 (3 * l.val + 2) (by omega) (Or.inr h0)
  | 6 =>
    rw [c6, tetraClassRep, hal1]; intro h0
    have hm1 : tetraZeta k ^ (2 * (3 * l.val)) = -1 := by linear_combination h0
    have hl0 := hl_of_cop 4 (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (by decide)).pow_left _) (by
        rw [show 3 * (4 * l.val) = 2 * (3 * l.val) * 2 by ring, pow_mul, hm1]; norm_num)
    rw [hl0, mul_zero, mul_zero, pow_zero] at h0; norm_num at h0
theorem tetraRho_small {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (tetraRho k (by omega) 1) ∧
    ∀ g : TetraPresented k, g ≠ 1 → ∀ v : Fin 2 → ℂ, v ≠ 0 →
      tetraRho k (by omega) 1 g v ≠ v := by
  have hsmall (g : TetraPresented k) (hg : g ≠ 1) (v : Fin 2 → ℂ) (hv : v ≠ 0)
      (heig : tetraRho k (by omega) 1 g v = v) : False := by
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      (tetraRhoHom k (by omega) 1 g : Matrix (Fin 2) (Fin 2) ℂ) - 1
    have hAv : A.mulVec v = 0 := by
      have h1 : (tetraRhoHom k (by omega) 1 g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v := heig
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_self]
    have hsmul : A.det • v = 0 := by
      have := congrArg A.adjugate.mulVec hAv
      rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    exact hv ((smul_eq_zero.mp hsmul).resolve_left (tetraRho_det_sub_one_ne_zero hk hg))
  refine ⟨(injective_iff_map_eq_one _).mpr fun g hg ↦ ?_, hsmall⟩; by_contra hne
  exact hsmall g hne ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0))
    (by simpa [Module.End.one_eq_id] using DFunLike.congr_fun hg ![1, 0])
private def tetraVarIntX : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![-1, -1, -1], ![0, 0, 1], ![0, 1, 0]]
private def tetraVarIntY : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 0, 1], ![-1, -1, -1], ![1, 0, 0]]
private def tetraVarIntZ0 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![-1, -1, -1], ![0, 1, 0], ![1, 0, 0]]
private def tetraMapIntMat : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) ℂ :=
  RingHom.mapMatrix (Int.castRingHom ℂ)
/-- Generator matrix $\varsigma_s(x)$ of the three-dimensional representation $\varsigma_s$. -/
def tetraVarsigmaMatrixX : Matrix (Fin 3) (Fin 3) ℂ := tetraMapIntMat tetraVarIntX
/-- Generator matrix $\varsigma_s(y)$ of the three-dimensional representation $\varsigma_s$. -/
def tetraVarsigmaMatrixY : Matrix (Fin 3) (Fin 3) ℂ := tetraMapIntMat tetraVarIntY
/-- Base generator matrix $\varsigma_0(z)$ of the three-dimensional representation $\varsigma_0$.
-/
def tetraVarsigmaMatrixZ0 : Matrix (Fin 3) (Fin 3) ℂ := tetraMapIntMat tetraVarIntZ0
/-- Generator matrix $\varsigma_s(z) = \zeta_{3^k}^s \varsigma_0(z)$. -/
noncomputable def tetraVarsigmaMatrixZ (k s : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  tetraZeta k ^ s • tetraVarsigmaMatrixZ0
private noncomputable def tetraVarsigmaSpec : TetraMatSpec 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :
      tetraVarIntX ^ 2 = 1 ∧ tetraVarIntY ^ 2 = 1 ∧ (tetraVarIntX * tetraVarIntY) ^ 2 = 1 ∧
      tetraVarIntZ0 ^ 3 = 1 ∧ tetraVarIntZ0 * tetraVarIntX = tetraVarIntY * tetraVarIntZ0 ∧
      tetraVarIntZ0 * tetraVarIntY = tetraVarIntX * tetraVarIntY * tetraVarIntZ0 := by decide
  refine ⟨tetraVarsigmaMatrixX, tetraVarsigmaMatrixY, tetraVarsigmaMatrixZ0, 1, one_pow 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [tetraVarsigmaMatrixX, tetraVarsigmaMatrixY, tetraVarsigmaMatrixZ0, one_smul,
      ← map_pow, ← map_mul, h1, h2, h3, h4, h5, h6, map_one]
private theorem tetraVarsigma_traces : tetraVarsigmaMatrixZ0.trace = 0 ∧
    (tetraVarsigmaMatrixZ0 ^ 2).trace = 0 ∧
    (tetraVarsigmaMatrixX * tetraVarsigmaMatrixZ0).trace = 0 ∧
    tetraVarsigmaMatrixX.trace = -1 := by
  have htr (M : Matrix (Fin 3) (Fin 3) ℤ) : (tetraMapIntMat M).trace = (M.trace : ℂ) := by
    simp [tetraMapIntMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  exact ⟨by rw [tetraVarsigmaMatrixZ0, htr]; exact_mod_cast (by decide : tetraVarIntZ0.trace = 0),
    by rw [tetraVarsigmaMatrixZ0, ← map_pow, htr]
       exact_mod_cast (by decide : (tetraVarIntZ0 ^ 2).trace = 0),
    by rw [tetraVarsigmaMatrixX, tetraVarsigmaMatrixZ0, ← map_mul, htr]
       exact_mod_cast (by decide : (tetraVarIntX * tetraVarIntZ0).trace = 0),
    by rw [tetraVarsigmaMatrixX, htr]; exact_mod_cast (by decide : tetraVarIntX.trace = -1)⟩
section VarsigmaDefs
variable (k : ℕ) (hk : 1 ≤ k) (s : ℕ)
/-- Matrix homomorphism `TetraPresented k →* (Matrix (Fin 3) (Fin 3) ℂ)ˣ` for $\varsigma_s$. -/
noncomputable def tetraVarsigmaHom : TetraPresented k →* (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  tetraMatrixLift hk s tetraVarsigmaSpec
/-- Three-dimensional representation $\varsigma_s$ of `TetraPresented k`. -/
noncomputable def tetraVarsigma : Representation ℂ (TetraPresented k) (Fin 3 → ℂ) :=
  tetraMatRep (tetraVarsigmaHom k hk s)
/-- Character $\varphi_s$ of the three-dimensional representation $\varsigma_s$. -/
noncomputable def tetraVarphi : TetraPresented k → ℂ := (tetraVarsigma k hk s).character
theorem tetraVarphi_def : tetraVarphi k hk s = (tetraVarsigma k hk s).character := by rfl
theorem character_tetraVarsigma_reps (l : Fin (3 ^ (k - 1))) :
    (tetraVarsigma k hk s).character (tetraClassRep k 0 l) = 3 * tetraZeta k ^ (3 * l.val * s) ∧
    (tetraVarsigma k hk s).character (tetraClassRep k 1 l) = 3 * tetraZeta k ^ (3 * l.val * s) ∧
    (tetraVarsigma k hk s).character (tetraClassRep k 2 l) = 0 ∧
    (tetraVarsigma k hk s).character (tetraClassRep k 3 l) = 0 ∧
    (tetraVarsigma k hk s).character (tetraClassRep k 4 l) = 0 ∧
    (tetraVarsigma k hk s).character (tetraClassRep k 5 l) = 0 ∧
    (tetraVarsigma k hk s).character (tetraClassRep k 6 l) = -tetraZeta k ^ (3 * l.val * s) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := tetraMatRep_char_reps hk s tetraVarsigmaSpec l
  obtain ⟨hz0, hz02, hxz0, hx⟩ := tetraVarsigma_traces
  exact ⟨by rw [tetraVarsigma, tetraVarsigmaHom, c0]; ring,
    by rw [tetraVarsigma, tetraVarsigmaHom, c1]; simp only [tetraVarsigmaSpec]; ring,
    by rw [tetraVarsigma, tetraVarsigmaHom, c2]; simp only [tetraVarsigmaSpec, hz0]; ring,
    by rw [tetraVarsigma, tetraVarsigmaHom, c3]; simp only [tetraVarsigmaSpec, hz02]; ring,
    by rw [tetraVarsigma, tetraVarsigmaHom, c4]; simp only [tetraVarsigmaSpec, hxz0]; ring,
    by rw [tetraVarsigma, tetraVarsigmaHom, c5]; simp only [tetraVarsigmaSpec, hz02]; ring,
    by rw [tetraVarsigma, tetraVarsigmaHom, c6]; simp only [tetraVarsigmaSpec, hx]; ring⟩
theorem characterPairing_tetraVarsigma_self :
    characterPairing (ofCharacter (tetraVarsigma k hk s))
      (ofCharacter (tetraVarsigma k hk s)) = 1 :=
  tetraMatRep_pairing hk s tetraVarsigmaSpec (by
    obtain ⟨hz0, hz02, hxz0, hx⟩ := tetraVarsigma_traces
    simp only [tetraVarsigmaSpec, hz0, hz02, hxz0, hx]; norm_num)
theorem isIrreducible_tetraVarsigma : (tetraVarsigma k hk s).IsIrreducible :=
  tetra_isIrreducible_of_pairing hk _ (characterPairing_tetraVarsigma_self k hk s)
end VarsigmaDefs
/-- Periodicity isomorphism $\varsigma_{3^{k-1}+s} \cong \varsigma_s$. -/
theorem tetraVarsigma_add_equiv (k : ℕ) (hk : 1 ≤ k) (s : ℕ) :
    Nonempty ((tetraVarsigma k hk (3 ^ (k - 1) + s)).Equiv (tetraVarsigma k hk s)) := by
  apply Representation.nonempty_equiv_of_character_eq; ext g
  obtain ⟨⟨t, l⟩, htl⟩ := (tetraConjClassesEquiv k hk).surjective (ConjClasses.mk g)
  obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (tetraConjClassesEquiv_apply k hk (t, l) ▸ htl))
  rw [Representation.char_conj, Representation.char_conj]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := character_tetraVarsigma_reps k hk (3 ^ (k - 1) + s) l
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := character_tetraVarsigma_reps k hk s l
  have hsh : tetraZeta k ^ (3 * l.val * (3 ^ (k - 1) + s)) = tetraZeta k ^ (3 * l.val * s) := by
    rw [mul_add, pow_add, show 3 * l.val * 3 ^ (k - 1) = 3 ^ k * l.val by
      rw [← three_pow_split hk]; ring, pow_mul, tetraZeta_pow_self, one_pow, one_mul]
  match t with
  | 0 => rw [a0, b0, hsh] | 1 => rw [a1, b1, hsh] | 2 => rw [a2, b2]
  | 3 => rw [a3, b3] | 4 => rw [a4, b4] | 5 => rw [a5, b5] | 6 => rw [a6, b6, hsh]
/-- Bijection between the $3^k + 3^k + 3^{k-1} = 7 \cdot 3^{k-1}$ irreducible representations
$\alpha_j, \varrho_j, \varsigma_s$ and `TauCeti.irreducibleCharacters ℂ (TetraPresented k)`. -/
noncomputable def tetraIrreducibleCharactersEquiv (k : ℕ) (hk : 1 ≤ k) :
    (Fin (3 ^ k) ⊕ Fin (3 ^ k) ⊕ Fin (3 ^ (k - 1))) ≃
      irreducibleCharacters ℂ (TetraPresented k) := by
  let f : (Fin (3 ^ k) ⊕ Fin (3 ^ k) ⊕ Fin (3 ^ (k - 1))) →
      irreducibleCharacters ℂ (TetraPresented k)
    | .inl j => ⟨(tetraAlpha k j.val).character, character_mem_irreducibleCharacters _⟩
    | .inr (.inl j) => have := isIrreducible_tetraRho k hk j.val
      ⟨(tetraRho k hk j.val).character, character_mem_irreducibleCharacters _⟩
    | .inr (.inr s) => have := isIrreducible_tetraVarsigma k hk s.val
      ⟨(tetraVarsigma k hk s.val).character, character_mem_irreducibleCharacters _⟩
  have h3k := three_pow_split hk; have hprim := isPrimitiveRoot_tetraZeta k
  have hdim {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (ρ₁ : Representation ℂ (TetraPresented k) V₁) (ρ₂ : Representation ℂ (TetraPresented k) V₂)
      (he : ρ₁.character = ρ₂.character) (hn : Module.finrank ℂ V₁ ≠ Module.finrank ℂ V₂) :
      False := by
    have h1 := congrFun he 1; rw [Representation.char_one, Representation.char_one] at h1
    exact hn (Nat.cast_injective h1)
  refine Equiv.ofBijective f (tetra_bij_of_inj (fun u₁ u₂ heq ↦ ?_) ?_)
  · have hfun : (f u₁).1 = (f u₂).1 := congrArg Subtype.val heq
    rcases u₁ with j₁ | (j₁ | s₁) <;> rcases u₂ with j₂ | (j₂ | s₂) <;> dsimp only [f] at hfun <;>
      try (exfalso; refine hdim _ _ hfun ?_
           simp only [Module.finrank_self, Module.finrank_fin_fun]; decide)
    · have hz := congrFun hfun (tetraX k ^ 0 * tetraY k ^ 0 * tetraZ k ^ 1)
      rw [character_tetraAlpha_normalForm, character_tetraAlpha_normalForm, one_mul, one_mul] at hz
      exact congrArg Sum.inl (Fin.ext (hprim.pow_inj j₁.isLt j₂.isLt hz))
    · have hz := congrFun hfun (tetraClassRep k 2 ⟨0, by positivity⟩)
      rw [(character_tetraRho_reps k hk j₁.val _).2.2.1,
        (character_tetraRho_reps k hk j₂.val _).2.2.1] at hz
      simp only [mul_zero, zero_add, one_mul, neg_inj] at hz
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (hprim.pow_inj j₁.isLt j₂.isLt hz))
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by
          have := s₁.isLt; have := s₂.isLt; simp at this ⊢))
      · have hl1 : 1 < 3 ^ (k - 1) :=
          lt_of_lt_of_le (by decide : 1 < 3)
            (Nat.le_of_dvd (by positivity) (dvd_pow_self 3 (by omega)))
        have hz := congrFun hfun (tetraClassRep k 0 ⟨1, hl1⟩)
        rw [(character_tetraVarsigma_reps k hk s₁.val _).1,
          (character_tetraVarsigma_reps k hk s₂.val _).1] at hz
        simp only [mul_one] at hz
        have hs := hprim.pow_inj (by have := s₁.isLt; omega) (by have := s₂.isLt; omega)
          (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) hz)
        exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
  · have : NeZero (Nat.card (TetraPresented k) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr (by rw [card_tetraPresented k hk]; positivity)⟩
    let _ : Invertible (Nat.card (TetraPresented k) : ℂ) := invertibleOfNonzero (NeZero.ne _)
    rw [card_irreducibleCharacters, card_conjClasses_tetraPresented k hk]
    simp only [Nat.card_sum, Nat.card_fin]; omega
@[simp] theorem tetraIrreducibleCharactersEquiv_inl (k : ℕ) (hk : 1 ≤ k) (j : Fin (3 ^ k)) :
    (tetraIrreducibleCharactersEquiv k hk (.inl j)).1 = (tetraAlpha k j.val).character := by rfl
@[simp] theorem tetraIrreducibleCharactersEquiv_inr_inl (k : ℕ) (hk : 1 ≤ k) (j : Fin (3 ^ k)) :
    (tetraIrreducibleCharactersEquiv k hk (.inr (.inl j))).1 =
      (tetraRho k hk j.val).character := by rfl
@[simp] theorem tetraIrreducibleCharactersEquiv_inr_inr (k : ℕ) (hk : 1 ≤ k)
    (s : Fin (3 ^ (k - 1))) :
    (tetraIrreducibleCharactersEquiv k hk (.inr (.inr s))).1 =
      (tetraVarsigma k hk s.val).character := by rfl
/-- Complete character table of $P'_{8 \cdot 3^k}$ on all seven conjugacy class families. -/
theorem tetra_character_table (k : ℕ) (hk : 1 ≤ k) (j s : ℕ) (l : Fin (3 ^ (k - 1))) :
    (tetraChi k j (tetraClassRep k 0 l) = tetraZeta k ^ (3 * l.val * j) ∧
     tetraChi k j (tetraClassRep k 1 l) = tetraZeta k ^ (3 * l.val * j) ∧
     tetraChi k j (tetraClassRep k 2 l) = tetraZeta k ^ ((3 * l.val + 1) * j) ∧
     tetraChi k j (tetraClassRep k 3 l) = tetraZeta k ^ ((3 * l.val + 2) * j) ∧
     tetraChi k j (tetraClassRep k 4 l) = tetraZeta k ^ ((3 * l.val + 1) * j) ∧
     tetraChi k j (tetraClassRep k 5 l) = tetraZeta k ^ ((3 * l.val + 2) * j) ∧
     tetraChi k j (tetraClassRep k 6 l) = tetraZeta k ^ (3 * l.val * j)) ∧
    (tetraPsi k hk j (tetraClassRep k 0 l) = 2 * tetraZeta k ^ (3 * l.val * j) ∧
     tetraPsi k hk j (tetraClassRep k 1 l) = -2 * tetraZeta k ^ (3 * l.val * j) ∧
     tetraPsi k hk j (tetraClassRep k 2 l) = -tetraZeta k ^ ((3 * l.val + 1) * j) ∧
     tetraPsi k hk j (tetraClassRep k 3 l) = -tetraZeta k ^ ((3 * l.val + 2) * j) ∧
     tetraPsi k hk j (tetraClassRep k 4 l) = tetraZeta k ^ ((3 * l.val + 1) * j) ∧
     tetraPsi k hk j (tetraClassRep k 5 l) = tetraZeta k ^ ((3 * l.val + 2) * j) ∧
     tetraPsi k hk j (tetraClassRep k 6 l) = 0) ∧
    (tetraVarphi k hk s (tetraClassRep k 0 l) = 3 * tetraZeta k ^ (3 * l.val * s) ∧
     tetraVarphi k hk s (tetraClassRep k 1 l) = 3 * tetraZeta k ^ (3 * l.val * s) ∧
     tetraVarphi k hk s (tetraClassRep k 2 l) = 0 ∧
     tetraVarphi k hk s (tetraClassRep k 3 l) = 0 ∧
     tetraVarphi k hk s (tetraClassRep k 4 l) = 0 ∧
     tetraVarphi k hk s (tetraClassRep k 5 l) = 0 ∧
     tetraVarphi k hk s (tetraClassRep k 6 l) = -tetraZeta k ^ (3 * l.val * s)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, character_tetraRho_reps k hk j l,
    character_tetraVarsigma_reps k hk s l⟩ <;>
  · rw [tetraChi, tetraClassRep]
    simp [Representation.character, tetraAlpha, tetraAlphaChar, ← pow_mul, mul_comm]
end Papers.arxiv_2507_23171

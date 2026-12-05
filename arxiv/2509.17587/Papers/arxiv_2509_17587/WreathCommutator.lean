module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2509_17587.Mathieu22
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Group

/-!
# The Wreath Product `C₂ ≀ M₂₂` and Its Derived Subgroup `GMacHale`

This module constructs the group `WreathH = C₂ ≀ M22` and its derived subgroup
`GMacHale = commutator WreathH` from Section 1 of Skresanov (`arXiv:2509.17587v1`), together with
the isomorphism `GMacHale ≃* G_perm44` to the 4-generator degree-44 permutation group of Section 2.

## Main declarations

* `C2`, `c2Gen`, `c2Bit`, `zmod2ToC2`: the cyclic group `Equiv.Perm Bool` of order `2` and its
  explicit `ZMod 2` bit encoding.
* `WreathH`, `natCard_wreathH`: the permutation wreath product `C₂ ≀ M22` of order `2^22 * 7920`.
* `wreathParityHom`, `GMacHale`, `GMacHale_eq_ker`, `natCard_GMacHale`: identification of
  `GMacHale = commutator WreathH` as the index-`2` even-parity kernel of order `16609443840`.
* `IsEvenVec`, `permActVec`, `evenBasisVec`, `mkGMacHale`, `commVec`,
  `commutatorElement_mkGMacHale`: coordinate API and exact commutator formula in `GMacHale`.
* `tNoncomm`, `center_GMacHale_eq_zpowers`, `natCard_center_GMacHale`: the unique nonidentity
  central element `tNoncomm` (all-ones base vector) and `|Z(GMacHale)| = 2`.
* `wreathHToPerm44`, `gMacHaleEquivGPerm44`, `natCard_G_perm44`: explicit isomorphism
  `GMacHale ≃* G_perm44`.
* `localWord22`, `coe_wordToM22`, `maskToVec`, `evenWeight22`, `foldl_xor_finRange_eq_sum`:
  bitmask and word utilities exported for `NonIdCommutators` and `BaseCommutators`.
-/

public section

namespace Papers.arxiv_2509_17587

open scoped commutatorElement

/-! ### 1. The cyclic group `C2` of order `2` and `ZMod 2` bit encoding -/

/-- The cyclic group of order `2`, realized concretely as `Equiv.Perm Bool`. -/
abbrev C2 : Type := Equiv.Perm Bool

/-- The unique nonidentity element of `C2`. -/
def c2Gen : C2 := Equiv.swap false true

theorem c2Gen_def : c2Gen = Equiv.swap false true := by rw [c2Gen]

theorem natCard_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_bool]
  decide

@[simp]
theorem c2Gen_sq : c2Gen ^ 2 = 1 := by decide

theorem c2Gen_ne_one : c2Gen ≠ 1 := by decide

@[simp]
theorem c2Gen_inv : c2Gen⁻¹ = c2Gen := by decide

@[simp]
theorem c2Gen_mul_c2Gen : c2Gen * c2Gen = 1 := by decide

theorem c2_eq_one_or_gen (d : C2) : d = 1 ∨ d = c2Gen := by
  revert d
  decide

private theorem c2_inv (d : C2) : d⁻¹ = d := by
  rcases c2_eq_one_or_gen d with rfl | rfl <;> decide

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Encode an element of `C2` as a bit in `ZMod 2`. -/
def c2Bit (d : C2) : ZMod 2 :=
  if d = 1 then 0 else 1

@[simp]
theorem c2Bit_one : c2Bit 1 = 0 := by rfl

@[simp]
theorem c2Bit_c2Gen : c2Bit c2Gen = 1 := by decide

@[simp]
theorem c2Bit_inv (d : C2) : c2Bit d⁻¹ = c2Bit d := by
  rcases c2_eq_one_or_gen d with rfl | rfl <;> decide

@[simp]
theorem c2Bit_mul (d₁ d₂ : C2) : c2Bit (d₁ * d₂) = c2Bit d₁ + c2Bit d₂ := by
  rcases c2_eq_one_or_gen d₁ with rfl | rfl <;>
    rcases c2_eq_one_or_gen d₂ with rfl | rfl <;> decide

@[simp]
theorem c2Bit_eq_zero_iff (d : C2) : c2Bit d = 0 ↔ d = 1 := by
  rcases c2_eq_one_or_gen d with rfl | rfl <;> decide

theorem c2Bit_injective : Function.Injective c2Bit := by
  intro d₁ d₂ h
  rcases c2_eq_one_or_gen d₁ with rfl | rfl <;>
    rcases c2_eq_one_or_gen d₂ with rfl | rfl <;> revert h <;> decide

/-- Decode a bit in `ZMod 2` to an element of `C2`. -/
def zmod2ToC2 (b : ZMod 2) : C2 :=
  if b = 0 then 1 else c2Gen

@[simp]
theorem zmod2ToC2_zero : zmod2ToC2 0 = 1 := by rfl

@[simp]
theorem zmod2ToC2_one : zmod2ToC2 1 = c2Gen := by decide

@[simp]
theorem zmod2ToC2_add (b₁ b₂ : ZMod 2) :
    zmod2ToC2 (b₁ + b₂) = zmod2ToC2 b₁ * zmod2ToC2 b₂ := by
  rcases zmod_two_cases b₁ with rfl | rfl <;>
    rcases zmod_two_cases b₂ with rfl | rfl <;> decide

@[simp]
theorem c2Bit_zmod2ToC2 (b : ZMod 2) : c2Bit (zmod2ToC2 b) = b := by
  rcases zmod_two_cases b with rfl | rfl <;> decide

@[simp]
theorem zmod2ToC2_c2Bit (d : C2) : zmod2ToC2 (c2Bit d) = d := by
  rcases c2_eq_one_or_gen d with rfl | rfl <;> decide

/-- Explicit multiplicative equivalence `C2 ≃* Multiplicative (ZMod 2)`. -/
def c2EquivMultZMod2 : C2 ≃* Multiplicative (ZMod 2) where
  toFun d := Multiplicative.ofAdd (c2Bit d)
  invFun x := zmod2ToC2 (Multiplicative.toAdd x)
  left_inv d := zmod2ToC2_c2Bit d
  right_inv x := by simp
  map_mul' d₁ d₂ := by simp [ofAdd_add]

@[simp]
theorem c2EquivMultZMod2_apply (d : C2) :
    c2EquivMultZMod2 d = Multiplicative.ofAdd (c2Bit d) := by
  rfl

@[simp]
theorem c2EquivMultZMod2_symm_apply (x : Multiplicative (ZMod 2)) :
    c2EquivMultZMod2.symm x = zmod2ToC2 (Multiplicative.toAdd x) := by
  rfl

/-! ### 2. Computable `Fin 22` word evaluation and bitmask parity utilities -/

private def m3Local22 : Equiv.Perm (Fin 22) where
  toFun := ![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12]
  invFun := ![12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6]
  left_inv := by decide
  right_inv := by decide

private def m4Local22 : Equiv.Perm (Fin 22) where
  toFun := ![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1]
  invFun := ![20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4]
  left_inv := by decide
  right_inv := by decide

private theorem coe_m3Elem_eq22 : (m3Elem : Equiv.Perm (Fin 22)) = m3Local22 := by
  ext i
  rw [coe_m3Elem, m3Perm_apply]
  rfl

private theorem coe_m4Elem_eq22 : (m4Elem : Equiv.Perm (Fin 22)) = m4Local22 := by
  ext i
  rw [coe_m4Elem, m4Perm_apply]
  rfl

private def localChar22 (c : Char) : Equiv.Perm (Fin 22) :=
  if c = 'a' then m3Local22
  else if c = 'A' then m3Local22⁻¹
  else if c = 'b' then m4Local22
  else if c = 'B' then m4Local22⁻¹
  else 1

/-- Computable permutation on `Fin 22` matching `wordToM22 w` on underlying permutations. -/
def localWord22 (w : String) : Equiv.Perm (Fin 22) :=
  (w.toList.map localChar22).prod

theorem coe_wordToM22 (w : String) :
    (wordToM22 w : Equiv.Perm (Fin 22)) = localWord22 w := by
  rw [wordToM22_def, localWord22]
  induction w.toList with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul]
    rw [ih]
    congr 1
    rcases eq_or_ne c 'a' with rfl | ha
    · dsimp only [localChar22]; simp only [↓reduceIte, coe_m3Elem_eq22]
    rcases eq_or_ne c 'A' with rfl | hA
    · dsimp only [localChar22]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m3Elem_eq22]
    rcases eq_or_ne c 'b' with rfl | hb
    · dsimp only [localChar22]; simp only [Char.reduceEq, ↓reduceIte, coe_m4Elem_eq22]
    rcases eq_or_ne c 'B' with rfl | hB
    · dsimp only [localChar22]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m4Elem_eq22]
    have hL : localChar22 c = 1 := by
      simp only [localChar22, ha, hA, hb, hB, ↓reduceIte]
    rw [hL]
    split <;> simp_all

/-- Convert a `Bool` XOR fold over `List α` into a `ZMod 2` sum. -/
theorem foldl_xor_toNat_eq_sum {α : Type*} (l : List α) (b : Bool) (f : α → Bool) :
    ((l.foldl (fun acc x ↦ acc != f x) b).toNat : ZMod 2) =
      (b.toNat : ZMod 2) + ((l.map fun x ↦ ((f x).toNat : ZMod 2)).sum) := by
  have hxor : ∀ a c : Bool, ((a != c).toNat : ZMod 2) = (a.toNat : ZMod 2) + (c.toNat : ZMod 2) :=
    by decide
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (b != f a), hxor, add_assoc]

/-- Convert a `Bool` XOR fold over `List.finRange n` into a `Finset.univ` sum in `ZMod 2`. -/
theorem foldl_xor_finRange_eq_sum {n : ℕ} (f : Fin n → Bool) :
    (((List.finRange n).foldl (fun acc i ↦ acc != f i) false).toNat : ZMod 2) =
      ∑ i : Fin n, ((f i).toNat : ZMod 2) := by
  have h := foldl_xor_toNat_eq_sum (List.finRange n) false f
  simp only [Bool.toNat_false, Nat.cast_zero, zero_add] at h
  rw [h, ← Fin.sum_univ_def]

/-- Decode a 22-bit natural number into a vector `Fin 22 → ZMod 2`. -/
def maskToVec (mask : ℕ) : Fin 22 → ZMod 2 :=
  fun i ↦ ((mask.testBit i.1).toNat : ZMod 2)

@[simp]
theorem maskToVec_apply (mask : ℕ) (i : Fin 22) :
    maskToVec mask i = ((mask.testBit i.1).toNat : ZMod 2) := by
  rfl

theorem maskToVec_xor (a b : ℕ) :
    maskToVec (a ^^^ b) = maskToVec a + maskToVec b := by
  ext i
  simp only [maskToVec_apply, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i.1 <;> cases b.testBit i.1 <;> decide

theorem maskToVec_zero : maskToVec 0 = 0 := by
  ext i
  simp [maskToVec]

/-- Boolean check that `mask` has even Hamming weight on the lower `22` bits. -/
def evenWeight22 (mask : ℕ) : Bool :=
  !((List.finRange 22).foldl (fun b i ↦ b != mask.testBit i.1) false)

/-! ### 3. The wreath product `WreathH = C₂ ≀ M22` and even-weight base vectors -/

/-- The wreath product `H = C₂ ≀ M22` from Section 1. -/
abbrev WreathH : Type :=
  TauCeti.PermSubgroupWreathProduct C2 (Fin 22) M22

/-- `WreathH` has order `2 ^ 22 * 7920 = 33218887680`. -/
theorem natCard_wreathH : Nat.card WreathH = 2 ^ 22 * 7920 := by
  rw [TauCeti.PermSubgroupWreathProduct.card, natCard_C2, Nat.card_fin, natCard_M22]

/-- A vector in `Fin 22 → ZMod 2` has even weight if its coordinates sum to `0`. -/
def IsEvenVec (v : Fin 22 → ZMod 2) : Prop :=
  ∑ i : Fin 22, v i = 0

@[simp]
theorem isEvenVec_iff (v : Fin 22 → ZMod 2) :
    IsEvenVec v ↔ ∑ i : Fin 22, v i = 0 := by
  rw [IsEvenVec]

theorem isEvenVec_zero : IsEvenVec 0 := by
  simp

theorem isEvenVec_add {u v : Fin 22 → ZMod 2} (hu : IsEvenVec u) (hv : IsEvenVec v) :
    IsEvenVec (u + v) := by
  rw [isEvenVec_iff] at hu hv ⊢
  simp [Finset.sum_add_distrib, hu, hv]

theorem isEvenVec_smul (c : ZMod 2) {v : Fin 22 → ZMod 2} (hv : IsEvenVec v) :
    IsEvenVec (c • v) := by
  rw [isEvenVec_iff] at hv ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv, mul_zero]

theorem isEvenVec_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 22 → ZMod 2)
    (hf : ∀ i ∈ s, IsEvenVec (f i)) : IsEvenVec (∑ i ∈ s, f i) := by
  rw [isEvenVec_iff]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi

theorem isEvenVec_maskToVec_iff (mask : ℕ) :
    IsEvenVec (maskToVec mask) ↔ evenWeight22 mask = true := by
  rw [isEvenVec_iff, evenWeight22]
  have h := foldl_xor_finRange_eq_sum (fun i : Fin 22 ↦ mask.testBit i.1)
  change (∑ i : Fin 22, ((mask.testBit i.1).toNat : ZMod 2)) = 0 ↔ _
  rw [← h]
  cases (List.finRange 22).foldl (fun b (i : Fin 22) ↦ b != mask.testBit i.1) false <;> decide

/-- Left permutation action of `M22` on `Fin 22 → ZMod 2`, matching `TauCeti`'s wreath
multiplication: `(m • v) i = v (m⁻¹ • i)`. -/
def permActVec (m : M22) (v : Fin 22 → ZMod 2) : Fin 22 → ZMod 2 :=
  fun i ↦ v (m⁻¹ • i)

@[simp]
theorem permActVec_apply (m : M22) (v : Fin 22 → ZMod 2) (i : Fin 22) :
    permActVec m v i = v (m⁻¹ • i) := by
  rfl

@[simp]
theorem permActVec_one (v : Fin 22 → ZMod 2) : permActVec 1 v = v := by
  ext i
  simp

@[simp]
theorem permActVec_mul (m₁ m₂ : M22) (v : Fin 22 → ZMod 2) :
    permActVec (m₁ * m₂) v = permActVec m₁ (permActVec m₂ v) := by
  ext i
  simp [mul_inv_rev, mul_smul]

@[simp]
theorem permActVec_add (m : M22) (u v : Fin 22 → ZMod 2) :
    permActVec m (u + v) = permActVec m u + permActVec m v := by
  ext i
  simp

@[simp]
theorem permActVec_smul (m : M22) (c : ZMod 2) (v : Fin 22 → ZMod 2) :
    permActVec m (c • v) = c • permActVec m v := by
  ext i
  rfl

@[simp]
theorem permActVec_zero (m : M22) : permActVec m 0 = 0 := by
  ext i
  simp

@[simp]
theorem permActVec_sum {ι : Type*} (m : M22) (s : Finset ι) (f : ι → Fin 22 → ZMod 2) :
    permActVec m (∑ i ∈ s, f i) = ∑ i ∈ s, permActVec m (f i) := by
  ext j
  simp

theorem sum_permActVec (m : M22) (v : Fin 22 → ZMod 2) :
    ∑ i : Fin 22, permActVec m v i = ∑ i : Fin 22, v i :=
  Fintype.sum_bijective (fun i : Fin 22 ↦ m⁻¹ • i) (MulAction.bijective (m⁻¹))
    (permActVec m v) v (fun _ ↦ rfl)

theorem isEvenVec_permActVec (m : M22) {v : Fin 22 → ZMod 2} (hv : IsEvenVec v) :
    IsEvenVec (permActVec m v) := by
  rw [isEvenVec_iff, sum_permActVec]
  exact hv

theorem isEvenVec_add_permActVec (m : M22) (v : Fin 22 → ZMod 2) :
    IsEvenVec (v + permActVec m v) := by
  rw [isEvenVec_iff]
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_permActVec]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

/-- Standard basis `e₀ + e_{i + 1}` (`i : Fin 21`) of the 21-dimensional even-weight subspace. -/
def evenBasisVec (i : Fin 21) : Fin 22 → ZMod 2 :=
  fun j ↦ (((j.1 == 0) != (j.1 == i.1 + 1)).toNat : ZMod 2)

@[simp]
theorem evenBasisVec_apply (i : Fin 21) (j : Fin 22) :
    evenBasisVec i j = (((j.1 == 0) != (j.1 == i.1 + 1)).toNat : ZMod 2) := by
  rfl

theorem isEvenVec_evenBasisVec (i : Fin 21) : IsEvenVec (evenBasisVec i) := by
  rw [isEvenVec_iff]
  have h : ∑ j : Fin 22, (((j.1 == 0) != (j.1 == i.1 + 1)).toNat : ZMod 2) = 0 := by
    revert i
    decide
  exact h

/-- Every even-weight vector in `Fin 22 → ZMod 2` expands uniquely in `evenBasisVec`. -/
theorem eq_sum_evenBasisVec {w : Fin 22 → ZMod 2} (hw : IsEvenVec w) :
    w = ∑ i : Fin 21, w i.succ • evenBasisVec i := by
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, evenBasisVec_apply]
  rcases eq_or_ne j 0 with rfl | hj0
  · have h0 : ∀ i : Fin 21,
        ((((0 : Fin 22).1 == 0) != ((0 : Fin 22).1 == i.1 + 1)).toNat : ZMod 2) = 1 :=
      fun i ↦ by simp
    simp only [h0, mul_one]
    have hwsum : ∑ i : Fin 22, w i = 0 := hw
    rw [Fin.sum_univ_succ] at hwsum
    have hneg : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hneg _ _ hwsum
  · have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
    let i₀ : Fin 21 := ⟨j.1 - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have hneq : (j.1 == 0) = false := beq_false_of_ne (by omega)
      have heq : (j.1 == i₀.1 + 1) = true := beq_iff_eq.mpr (by simp [i₀]; omega)
      have h1 : (((j.1 == 0) != (j.1 == i₀.1 + 1)).toNat : ZMod 2) = 1 := by
        rw [hneq, heq]
        decide
      rw [h1, mul_one]
      exact congrArg w (Fin.ext (by simp [i₀]; omega))
    · intro i _ hi
      have hneq0 : (j.1 == 0) = false := beq_false_of_ne (by omega)
      have hneqi : (j.1 == i.1 + 1) = false := beq_false_of_ne fun h ↦ by
        apply hi
        ext
        simp [i₀, h]
      simp [hneq0, hneqi]
    · intro h
      exact (h (Finset.mem_univ i₀)).elim

/-- Base-coordinate parity homomorphism `WreathH →* Multiplicative (ZMod 2)`. -/
def wreathParityHom : WreathH →* Multiplicative (ZMod 2) where
  toFun w := Multiplicative.ofAdd (∑ i : Fin 22, c2Bit (w.left i))
  map_one' := by simp
  map_mul' a b := by
    have hsum : ∑ i : Fin 22, c2Bit (b.left (a.right⁻¹ • i)) =
        ∑ i : Fin 22, c2Bit (b.left i) :=
      Fintype.sum_bijective (fun i : Fin 22 ↦ a.right⁻¹ • i) (MulAction.bijective a.right⁻¹)
        (fun i ↦ c2Bit (b.left (a.right⁻¹ • i))) (fun i ↦ c2Bit (b.left i)) (fun _ ↦ rfl)
    simp only [TauCeti.PermutationWreathProduct.mul_left, c2Bit_mul, Finset.sum_add_distrib,
      hsum, ofAdd_add]

@[simp]
theorem wreathParityHom_apply (w : WreathH) :
    wreathParityHom w = Multiplicative.ofAdd (∑ i : Fin 22, c2Bit (w.left i)) := by
  rfl

theorem mem_ker_wreathParityHom_iff (w : WreathH) :
    w ∈ wreathParityHom.ker ↔ ∑ i : Fin 22, c2Bit (w.left i) = 0 := by
  rw [MonoidHom.mem_ker, wreathParityHom_apply, ofAdd_eq_one]

private theorem commutator_M22_eq_top : commutator M22 = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator M22) with hbot | htop
  · exfalso
    have hmem : ⁅m3Elem, m4Elem⁆ ∈ commutator M22 :=
      Subgroup.commutator_mem_commutator (by trivial) (by trivial)
    rw [hbot, Subgroup.mem_bot] at hmem
    have hcoe : ((⁅m3Elem, m4Elem⁆ : M22) : Equiv.Perm (Fin 22)) = 1 := congrArg Subtype.val hmem
    rw [commutatorElement_def] at hcoe
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_m3Elem_eq22, coe_m4Elem_eq22] at hcoe
    have hne : m3Local22 * m4Local22 * m3Local22⁻¹ * m4Local22⁻¹ ≠ 1 := by decide +kernel
    exact hne hcoe
  · exact htop

private theorem inl_pair_mem_commutator_wreathH (i j : Fin 22) :
    (SemidirectProduct.inl (Pi.mulSingle i c2Gen * Pi.mulSingle j c2Gen) : WreathH) ∈
      commutator WreathH := by
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M22 i j
  let a : WreathH := SemidirectProduct.inl (Pi.mulSingle i c2Gen)
  let b : WreathH := SemidirectProduct.inr m
  have ha_inv : a⁻¹ = SemidirectProduct.inl (Pi.mulSingle i c2Gen) := by
    rw [← map_inv]
    congr 1
    ext z
    by_cases hz : z = i <;> simp [hz]
  have hb_inv : b⁻¹ = SemidirectProduct.inr m⁻¹ := (map_inv _ _).symm
  have hcomm : ⁅a, b⁆ =
      SemidirectProduct.inl (Pi.mulSingle i c2Gen * Pi.mulSingle j c2Gen) := by
    apply SemidirectProduct.ext
    · funext k
      rw [commutatorElement_def, mul_assoc, ha_inv, hb_inv]
      simp only [a, b, TauCeti.PermutationWreathProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr, Pi.mul_apply, Pi.one_apply,
        mul_one, inv_one, one_smul]
      congr 1
      by_cases hkj : k = j
      · have hmk : m⁻¹ • j = i := by rw [← hm, inv_smul_smul]
        simp [hkj, hmk]
      · have hmk : m⁻¹ • k ≠ i := fun h ↦ hkj (by rw [← hm, ← h, smul_inv_smul])
        simp [hkj, hmk]
    · rw [commutatorElement_def, ha_inv, hb_inv]
      simp [a, b, SemidirectProduct.right_inl, SemidirectProduct.right_inr]
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (by trivial) (by trivial)

private lemma sum_c2Bit_eq_card_of_iff (f : Fin 22 → C2) (S : Finset (Fin 22))
    (hS : ∀ i, i ∈ S ↔ f i = c2Gen) :
    ∑ i : Fin 22, c2Bit (f i) = (S.card : ZMod 2) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  have h0 : ∑ i ∈ Finset.univ \ S, c2Bit (f i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne : f i ≠ c2Gen := fun h ↦ (Finset.mem_sdiff.mp hi).2 ((hS i).mpr h)
      rw [(c2_eq_one_or_gen (f i)).resolve_right hne, c2Bit_one]
  have h1 : ∑ i ∈ S, c2Bit (f i) = (S.card : ZMod 2) := by
    have hconst : ∑ i ∈ S, c2Bit (f i) = ∑ _ ∈ S, (1 : ZMod 2) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(hS i).mp hi, c2Bit_c2Gen]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h0, h1, zero_add]

private theorem inl_mem_commutator_wreathH_of_even (f : Fin 22 → C2)
    (hf : ∑ i : Fin 22, c2Bit (f i) = 0) :
    (SemidirectProduct.inl f : WreathH) ∈ commutator WreathH := by
  suffices h : ∀ (n : ℕ) (g : Fin 22 → C2) (S : Finset (Fin 22)),
      S.card = n → (∀ k, k ∈ S ↔ g k = c2Gen) → (S.card : ZMod 2) = 0 →
      (SemidirectProduct.inl g : WreathH) ∈ commutator WreathH by
    let S : Finset (Fin 22) := Finset.univ.filter fun i ↦ f i = c2Gen
    have hS_iff : ∀ k, k ∈ S ↔ f k = c2Gen := fun k ↦ by simp [S]
    exact h S.card f S rfl hS_iff (by rw [← sum_c2Bit_eq_card_of_iff f S hS_iff]; exact hf)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g S hn hS_iff hS_even
    rcases eq_or_ne S.card 0 with h0 | hpos
    · have hg1 : g = 1 := funext fun k ↦ by
        have hkS : k ∉ S := by rw [Finset.card_eq_zero.mp h0]; simp
        exact (c2_eq_one_or_gen (g k)).resolve_right (fun h ↦ hkS ((hS_iff k).mpr h))
      rw [hg1, map_one]
      exact one_mem _
    · have hne1 : S.card ≠ 1 := fun h1 ↦ by rw [h1] at hS_even; revert hS_even; decide
      have h2 : 2 ≤ S.card := by omega
      obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨j, hjS, hij⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
      let pair : Fin 22 → C2 := Pi.mulSingle i c2Gen * Pi.mulSingle j c2Gen
      let g' : Fin 22 → C2 := g * pair
      let S' : Finset (Fin 22) := (S.erase j).erase i
      have hiS' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij.symm, hiS⟩
      have hcard' : S'.card + 2 = n := by
        have hc1 : (S.erase j).card + 1 = S.card := Finset.card_erase_add_one hjS
        have hc2 : S'.card + 1 = (S.erase j).card := Finset.card_erase_add_one hiS'
        rw [← hn]
        omega
      have hS'_iff : ∀ k, k ∈ S' ↔ g' k = c2Gen := fun k ↦ by
        simp only [S', g', pair, Pi.mul_apply, Finset.mem_erase, ne_eq]
        by_cases hki : k = i
        · rw [hki]
          refine iff_of_false (fun h ↦ h.1 rfl) ?_
          rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm, mul_one,
            (hS_iff i).mp hiS, c2Gen_mul_c2Gen]
          exact c2Gen_ne_one.symm
        · by_cases hkj : k = j
          · rw [hkj]
            refine iff_of_false (fun h ↦ h.2.1 rfl) ?_
            rw [Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_same, one_mul,
              (hS_iff j).mp hjS, c2Gen_mul_c2Gen]
            exact c2Gen_ne_one.symm
          · simp [hki, hkj, hS_iff k]
      have hS'_even : (S'.card : ZMod 2) = 0 := by
        have hsc : S.card = S'.card + 2 := by omega
        rw [hsc, Nat.cast_add] at hS_even
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rwa [h2z, add_zero] at hS_even
      have hmem' := ih S'.card (by omega) g' S' rfl hS'_iff hS'_even
      have hg_eq : g = g' * pair := by
        ext k
        simp only [g', pair, Pi.mul_apply]
        by_cases hki : k = i
        · simp [hki, hij.symm, mul_assoc]
        · by_cases hkj : k = j
          · simp [hkj, hij, mul_assoc]
          · simp [hki, hkj]
      rw [hg_eq, map_mul]
      exact mul_mem hmem' (inl_pair_mem_commutator_wreathH i j)

/-! ### 4. `GMacHale`, order `16609443840`, coordinate API, and center -/

/-- The group `G_{MacHale} = [H, H]` of Section 1. -/
def GMacHale : Subgroup WreathH := commutator WreathH

theorem GMacHale_def : GMacHale = commutator WreathH := by rw [GMacHale]

/-- `GMacHale` equals the kernel of `wreathParityHom`. -/
theorem GMacHale_eq_ker : GMacHale = wreathParityHom.ker := by
  rw [GMacHale_def]
  refine le_antisymm ?_ ?_
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def,
      mul_comm (wreathParityHom a) (wreathParityHom b), mul_assoc (wreathParityHom b),
      mul_inv_cancel, mul_one, mul_inv_cancel]
  · intro w hw
    rw [mem_ker_wreathParityHom_iff] at hw
    rw [← SemidirectProduct.inl_left_mul_inr_right w]
    have hinl : (SemidirectProduct.inl w.left : WreathH) ∈ commutator WreathH :=
      inl_mem_commutator_wreathH_of_even w.left hw
    have hinr : (SemidirectProduct.inr w.right : WreathH) ∈ commutator WreathH := by
      have hm : w.right ∈ commutator M22 := commutator_M22_eq_top ▸ Subgroup.mem_top _
      have hmem : (SemidirectProduct.inr w.right : WreathH) ∈
          Subgroup.map SemidirectProduct.inr (commutator M22) :=
        Subgroup.mem_map_of_mem _ hm
      rw [commutator_def, Subgroup.map_commutator] at hmem
      exact Subgroup.commutator_mono le_top le_top hmem
    exact mul_mem hinl hinr

theorem mem_GMacHale_iff (w : WreathH) :
    w ∈ GMacHale ↔ ∑ i : Fin 22, c2Bit (w.left i) = 0 := by
  rw [GMacHale_eq_ker, mem_ker_wreathParityHom_iff]

/-- The derived subgroup `GMacHale` has order `16609443840 = 2^21 * 7920`. -/
theorem natCard_GMacHale : Nat.card GMacHale = 16609443840 := by
  have hsurj : Function.Surjective wreathParityHom := by
    intro y
    refine ⟨SemidirectProduct.inl (Pi.mulSingle 0 (zmod2ToC2 (Multiplicative.toAdd y))), ?_⟩
    rw [wreathParityHom_apply]
    have hsum : ∑ i : Fin 22,
        c2Bit ((SemidirectProduct.inl (Pi.mulSingle 0 (zmod2ToC2 (Multiplicative.toAdd y))) :
          WreathH).left i) = Multiplicative.toAdd y := by
      rw [SemidirectProduct.left_inl, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        simp [hj0]
      · intro h0
        exact (h0 (Finset.mem_univ 0)).elim
    rw [hsum, ofAdd_toAdd]
  have hindex : GMacHale.index = 2 := by
    rw [GMacHale_eq_ker, Subgroup.index_eq_card]
    have e := QuotientGroup.quotientKerEquivOfSurjective wreathParityHom hsurj
    rw [Nat.card_congr e.toEquiv]
    simp
  have hmul := GMacHale.card_mul_index
  rw [hindex, natCard_wreathH] at hmul
  omega

/-- Construct an element of `GMacHale` from an even-weight `ZMod 2` vector and an element of
`M22`. -/
def mkGMacHale (v : Fin 22 → ZMod 2) (hv : IsEvenVec v) (m : M22) : GMacHale :=
  ⟨⟨fun i ↦ zmod2ToC2 (v i), m⟩, (mem_GMacHale_iff _).mpr (by simpa using hv)⟩

@[simp]
theorem mkGMacHale_left (v : Fin 22 → ZMod 2) (hv : IsEvenVec v) (m : M22) (i : Fin 22) :
    (mkGMacHale v hv m).1.left i = zmod2ToC2 (v i) := by
  rfl

@[simp]
theorem mkGMacHale_right (v : Fin 22 → ZMod 2) (hv : IsEvenVec v) (m : M22) :
    (mkGMacHale v hv m).1.right = m := by
  rfl

theorem mkGMacHale_eq_iff {u v : Fin 22 → ZMod 2} {hu : IsEvenVec u} {hv : IsEvenVec v}
    {m₁ m₂ : M22} :
    mkGMacHale u hu m₁ = mkGMacHale v hv m₂ ↔ u = v ∧ m₁ = m₂ := by
  constructor
  · intro h
    have hl : (mkGMacHale u hu m₁).1.left = (mkGMacHale v hv m₂).1.left :=
      congrArg (fun z : GMacHale ↦ z.1.left) h
    have hr : (mkGMacHale u hu m₁).1.right = (mkGMacHale v hv m₂).1.right :=
      congrArg (fun z : GMacHale ↦ z.1.right) h
    refine ⟨funext fun i ↦ ?_, hr⟩
    simpa using congrArg c2Bit (congrFun hl i)
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_mkGMacHale (g : GMacHale) :
    ∃ (v : Fin 22 → ZMod 2) (hv : IsEvenVec v) (m : M22), g = mkGMacHale v hv m := by
  refine ⟨fun i ↦ c2Bit (g.1.left i), (mem_GMacHale_iff g.1).mp g.2, g.1.right, ?_⟩
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext i
    exact (zmod2ToC2_c2Bit (g.1.left i)).symm
  · rfl

@[simp]
theorem mkGMacHale_one : mkGMacHale 0 isEvenVec_zero 1 = 1 := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext i
    simp
  · rfl

@[simp]
theorem mkGMacHale_mul (u v : Fin 22 → ZMod 2) (hu : IsEvenVec u) (hv : IsEvenVec v)
    (x y : M22) :
    mkGMacHale u hu x * mkGMacHale v hv y =
      mkGMacHale (u + permActVec x v) (isEvenVec_add hu (isEvenVec_permActVec x hv)) (x * y) := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext i
    simp
  · rfl

@[simp]
theorem mkGMacHale_inv (u : Fin 22 → ZMod 2) (hu : IsEvenVec u) (x : M22) :
    (mkGMacHale u hu x)⁻¹ =
      mkGMacHale (permActVec x⁻¹ u) (isEvenVec_permActVec x⁻¹ hu) x⁻¹ := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext i
    simp [TauCeti.PermutationWreathProduct.inv_left, c2_inv]
  · rfl

/-- Base-coordinate commutator operator in `GMacHale`:
`commVec x y u v = (u + permActVec (⁅x, y⁆ * y) u) + (permActVec x v + permActVec ⁅x, y⁆ v)`. -/
def commVec (x y : M22) (u v : Fin 22 → ZMod 2) : Fin 22 → ZMod 2 :=
  (u + permActVec (⁅x, y⁆ * y) u) + (permActVec x v + permActVec ⁅x, y⁆ v)

@[simp]
theorem commVec_apply (x y : M22) (u v : Fin 22 → ZMod 2) (i : Fin 22) :
    commVec x y u v i =
      (u i + u ((⁅x, y⁆ * y)⁻¹ • i)) + (v (x⁻¹ • i) + v (⁅x, y⁆⁻¹ • i)) := by
  rfl

theorem commVec_add (x y : M22) (u₁ u₂ v₁ v₂ : Fin 22 → ZMod 2) :
    commVec x y (u₁ + u₂) (v₁ + v₂) = commVec x y u₁ v₁ + commVec x y u₂ v₂ := by
  ext i
  simp only [commVec_apply, Pi.add_apply]
  have hadd : ∀ a b c d e f g h : ZMod 2,
      a + b + (c + d) + (e + f + (g + h)) =
        a + c + (e + g) + (b + d + (f + h)) := by decide
  exact hadd _ _ _ _ _ _ _ _

theorem commVec_smul (x y : M22) (c : ZMod 2) (u v : Fin 22 → ZMod 2) :
    commVec x y (c • u) (c • v) = c • commVec x y u v := by
  rcases zmod_two_cases c with rfl | rfl
  · ext i; simp
  · ext i; simp

theorem commVec_sum_smul {n : ℕ} (x y : M22) (c : Fin n → ZMod 2)
    (u v : Fin n → Fin 22 → ZMod 2) :
    commVec x y (∑ k : Fin n, c k • u k) (∑ k : Fin n, c k • v k) =
      ∑ k : Fin n, c k • commVec x y (u k) (v k) := by
  have hsum : ∀ s : Finset (Fin n),
      commVec x y (∑ k ∈ s, c k • u k) (∑ k ∈ s, c k • v k) =
        ∑ k ∈ s, c k • commVec x y (u k) (v k) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => ext i; simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk,
        commVec_add, ih, commVec_smul]
  exact hsum Finset.univ

theorem isEvenVec_commVec (x y : M22) (u v : Fin 22 → ZMod 2) :
    IsEvenVec (commVec x y u v) :=
  isEvenVec_add (isEvenVec_add_permActVec _ u)
    (by
      rw [isEvenVec_iff]
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_permActVec]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2 _)

/-- Exact commutator formula in `GMacHale`:
`⁅(u, x), (v, y)⁆ = (commVec x y u v, ⁅x, y⁆)`. -/
theorem commutatorElement_mkGMacHale (u v : Fin 22 → ZMod 2) (hu : IsEvenVec u)
    (hv : IsEvenVec v) (x y : M22) :
    ⁅mkGMacHale u hu x, mkGMacHale v hv y⁆ =
      mkGMacHale (commVec x y u v) (isEvenVec_commVec x y u v) ⁅x, y⁆ := by
  rw [commutatorElement_def, mkGMacHale_inv, mkGMacHale_inv, mkGMacHale_mul, mkGMacHale_mul,
    mkGMacHale_mul, mkGMacHale_eq_iff]
  refine ⟨?_, by simp [commutatorElement_def, mul_assoc]⟩
  have hxy_inv : x * y * x⁻¹ = ⁅x, y⁆ * y := by
    rw [commutatorElement_def]
    group
  have hxy_inv_y : x * y * x⁻¹ * y⁻¹ = ⁅x, y⁆ := by
    rw [commutatorElement_def]
  simp only [← permActVec_mul]
  rw [hxy_inv_y, hxy_inv]
  ext i
  simp only [commVec_apply, Pi.add_apply, permActVec_apply]
  have hadd : ∀ a b c d : ZMod 2, a + b + c + d = a + c + (b + d) := by decide
  exact hadd (u i) (v (x⁻¹ • i)) (u ((⁅x, y⁆ * y)⁻¹ • i)) (v (⁅x, y⁆⁻¹ • i))

theorem commutatorElement_mkGMacHale_one_left (u : Fin 22 → ZMod 2) (hu : IsEvenVec u) (m : M22) :
    ⁅mkGMacHale u hu 1, mkGMacHale 0 isEvenVec_zero m⁆ =
      mkGMacHale (u + permActVec m u) (isEvenVec_add_permActVec m u) 1 := by
  rw [commutatorElement_mkGMacHale, mkGMacHale_eq_iff]
  refine ⟨?_, commutatorElement_one_left m⟩
  simp [commVec, commutatorElement_one_left]

/-- Conjugating `(w, m)` by `(0, c)` in `GMacHale` sends `w ↦ permActVec c w` and
`m ↦ c * m * c⁻¹`. -/
theorem conj_mkGMacHale (c : M22) (w : Fin 22 → ZMod 2) (hw : IsEvenVec w) (m : M22) :
    mkGMacHale 0 isEvenVec_zero c * mkGMacHale w hw m *
        (mkGMacHale 0 isEvenVec_zero c)⁻¹ =
      mkGMacHale (permActVec c w) (isEvenVec_permActVec c hw) (c * m * c⁻¹) := by
  simp [mkGMacHale_mul, mkGMacHale_inv]

/-- Conjugacy closure of `commutatorSet` specialized to `mkGMacHale`. -/
theorem mem_commutatorSet_mkGMacHale_of_conj (c : M22) {w : Fin 22 → ZMod 2} {hw : IsEvenVec w}
    {m : M22}
    (hconj : mkGMacHale (permActVec c w) (isEvenVec_permActVec c hw) (c * m * c⁻¹) ∈
      commutatorSet GMacHale) :
    mkGMacHale w hw m ∈ commutatorSet GMacHale := by
  rw [← conj_mkGMacHale c w hw m] at hconj
  rcases hconj with ⟨a, b, hab⟩
  let d := mkGMacHale 0 isEvenVec_zero c
  refine ⟨d⁻¹ * a * d, d⁻¹ * b * d, ?_⟩
  calc
    ⁅d⁻¹ * a * d, d⁻¹ * b * d⁆ = d⁻¹ * ⁅a, b⁆ * d := by
      rw [commutatorElement_def, commutatorElement_def]; group
    _ = d⁻¹ * (d * mkGMacHale w hw m * d⁻¹) * d := by rw [hab]
    _ = mkGMacHale w hw m := by group

/-- The all-ones vector in `Fin 22 → ZMod 2`. -/
def allOnesVec : Fin 22 → ZMod 2 := fun _ ↦ 1

@[simp]
theorem allOnesVec_apply (i : Fin 22) : allOnesVec i = 1 := by rfl

theorem isEvenVec_allOnesVec : IsEvenVec allOnesVec := by
  rw [isEvenVec_iff]
  decide

@[simp]
theorem permActVec_allOnesVec (m : M22) : permActVec m allOnesVec = allOnesVec := by
  ext i
  rfl

/-- The distinguished central involution `tNoncomm = (allOnesVec, 1)` of `GMacHale`. -/
def tNoncomm : GMacHale :=
  mkGMacHale allOnesVec isEvenVec_allOnesVec 1

theorem tNoncomm_def : tNoncomm = mkGMacHale allOnesVec isEvenVec_allOnesVec 1 := by
  rw [tNoncomm]

@[simp]
theorem tNoncomm_sq : tNoncomm ^ 2 = 1 := by
  rw [sq, tNoncomm_def, mkGMacHale_mul]
  rw [← mkGMacHale_one, mkGMacHale_eq_iff]
  refine ⟨?_, by simp⟩
  ext i
  simp only [permActVec_allOnesVec, Pi.add_apply, allOnesVec_apply, Pi.zero_apply]
  decide

theorem tNoncomm_ne_one : tNoncomm ≠ 1 := by
  intro h
  rw [tNoncomm_def, ← mkGMacHale_one, mkGMacHale_eq_iff] at h
  have h0 := congrFun h.1 0
  revert h0
  decide

theorem tNoncomm_mem_center : tNoncomm ∈ Subgroup.center GMacHale := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨v, hv, m, rfl⟩ := exists_mkGMacHale g
  rw [tNoncomm_def, mkGMacHale_mul, mkGMacHale_mul, mkGMacHale_eq_iff]
  refine ⟨?_, by simp⟩
  rw [permActVec_allOnesVec, permActVec_one, add_comm]

/-- `Subgroup.center GMacHale` equals the 2-element subgroup generated by `tNoncomm`. -/
theorem center_GMacHale_eq_zpowers :
    Subgroup.center GMacHale = Subgroup.zpowers tNoncomm := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr tNoncomm_mem_center)
  intro g hg
  obtain ⟨v, hv, m, rfl⟩ := exists_mkGMacHale g
  have hm_center : m ∈ Subgroup.center M22 := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hc := Subgroup.mem_center_iff.mp hg (mkGMacHale 0 isEvenVec_zero x)
    rw [mkGMacHale_mul, mkGMacHale_mul, mkGMacHale_eq_iff] at hc
    exact hc.2
  have hm1 : m = 1 := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center M22) with hbot | htop
    · exact Subgroup.mem_bot.mp (hbot ▸ hm_center)
    · exfalso
      have hcomm : m3Elem * m4Elem = m4Elem * m3Elem := by
        have h3 : m3Elem ∈ Subgroup.center M22 := htop ▸ Subgroup.mem_top _
        exact (Subgroup.mem_center_iff.mp h3 m4Elem).symm
      have hcoe := congrArg Subtype.val hcomm
      rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_m3Elem_eq22, coe_m4Elem_eq22] at hcoe
      have hne : m3Local22 * m4Local22 ≠ m4Local22 * m3Local22 := by decide +kernel
      exact hne hcoe
  subst hm1
  have hv_const : ∀ x : M22, permActVec x v = v := by
    intro x
    have hc := Subgroup.mem_center_iff.mp hg (mkGMacHale 0 isEvenVec_zero x)
    rw [mkGMacHale_mul, mkGMacHale_mul, mkGMacHale_eq_iff] at hc
    simpa using hc.1
  have hv_all : ∀ i : Fin 22, v i = v 0 := by
    intro i
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq M22 i 0
    have h0 := congrFun (hv_const x) 0
    rw [permActVec_apply] at h0
    have hinv : x⁻¹ • (0 : Fin 22) = i := by
      rw [← hx, inv_smul_smul]
    rw [hinv] at h0
    exact h0
  rcases zmod_two_cases (v 0) with h0 | h0
  · have hv0 : v = 0 := funext fun i ↦ (hv_all i).trans h0
    subst hv0
    rw [mkGMacHale_one]
    exact Subgroup.one_mem _
  · have hv1 : v = allOnesVec := funext fun i ↦ (hv_all i).trans h0
    subst hv1
    rw [← tNoncomm_def]
    exact Subgroup.mem_zpowers tNoncomm

/-- The center of `GMacHale` has order `2`. -/
theorem natCard_center_GMacHale : Nat.card (Subgroup.center GMacHale) = 2 := by
  rw [center_GMacHale_eq_zpowers, Nat.card_zpowers]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime tNoncomm_sq tNoncomm_ne_one

/-! ### 5. Isomorphism `GMacHale ≃* G_perm44` -/

private instance instFaithfulSMulC2Bool : FaithfulSMul C2 Bool where
  eq_of_smul_eq_smul h := Equiv.ext h

/-- Canonical embedding of `WreathH` into `Equiv.Perm (Fin 44)` via `blockEquiv`. -/
def wreathHToPerm44 : WreathH →* Equiv.Perm (Fin 44) :=
  blockEquiv.permCongrHom.toMonoidHom.comp
    ((TauCeti.WreathProduct.imprimitiveToPerm C2 (Fin 22) Bool).comp
      { toFun := fun w ↦ ⟨w.left, w.right.1⟩
        map_one' := rfl
        map_mul' := fun a b ↦ by
          apply SemidirectProduct.ext
          · funext i
            simp [TauCeti.PermutationWreathProduct.mul_left]
            rfl
          · rfl })

theorem wreathHToPerm44_apply (w : WreathH) (x : Fin 22 × Bool) :
    wreathHToPerm44 w (blockEquiv x) =
      blockEquiv (w.right.1 x.1, w.left (w.right.1 x.1) • x.2) := by
  simp only [wreathHToPerm44, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Equiv.permCongrHom_coe, Equiv.permCongr_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    TauCeti.WreathProduct.imprimitiveToPerm_apply, Equiv.symm_apply_apply]

theorem wreathHToPerm44_injective : Function.Injective wreathHToPerm44 := by
  intro w₁ w₂ h
  have h1 := blockEquiv.permCongrHom.injective h
  have h2 := TauCeti.WreathProduct.imprimitiveToPerm_injective C2 (Fin 22) Bool h1
  apply SemidirectProduct.ext
  · simpa using congrArg SemidirectProduct.left h2
  · exact Subtype.ext (by simpa using congrArg SemidirectProduct.right h2)

private def v1Mask : ℕ := (1 <<< 0) ||| (1 <<< 21)
private def v2Mask : ℕ := (1 <<< 0) ||| (1 <<< 10)
private def v4Mask : ℕ := (1 <<< 1) ||| (1 <<< 2)

private theorem v1Mask_even : IsEvenVec (maskToVec v1Mask) :=
  (isEvenVec_maskToVec_iff v1Mask).mpr (by decide +kernel)

private theorem v2Mask_even : IsEvenVec (maskToVec v2Mask) :=
  (isEvenVec_maskToVec_iff v2Mask).mpr (by decide +kernel)

private theorem v4Mask_even : IsEvenVec (permActVec m4Elem (maskToVec v4Mask)) :=
  isEvenVec_permActVec m4Elem ((isEvenVec_maskToVec_iff v4Mask).mpr (by decide +kernel))

private theorem wreathHToPerm44_g1 :
    wreathHToPerm44 (mkGMacHale (maskToVec v1Mask) v1Mask_even 1).1 = g1Perm := by
  refine Equiv.Perm.ext fun i ↦ ?_
  obtain ⟨x, rfl⟩ := blockEquiv.surjective i
  apply blockEquiv.symm.injective
  rw [wreathHToPerm44_apply, blockEquiv.symm_apply_apply]
  ext
  · rw [blockEquiv_symm_g1Perm_fst]; simp
  · rw [blockEquiv_symm_g1Perm_snd]
    simp only [mkGMacHale_right, OneMemClass.coe_one, Equiv.Perm.one_apply, mkGMacHale_left]
    have hif : (if x.1 = 0 ∨ x.1 = 21 then !x.2 else x.2) =
        zmod2ToC2 (maskToVec v1Mask x.1) x.2 := by
      revert x; decide +kernel
    exact hif.symm

private theorem wreathHToPerm44_g2 :
    wreathHToPerm44 (mkGMacHale (maskToVec v2Mask) v2Mask_even 1).1 = g2Perm := by
  refine Equiv.Perm.ext fun i ↦ ?_
  obtain ⟨x, rfl⟩ := blockEquiv.surjective i
  apply blockEquiv.symm.injective
  rw [wreathHToPerm44_apply, blockEquiv.symm_apply_apply]
  ext
  · rw [blockEquiv_symm_g2Perm_fst]; simp
  · rw [blockEquiv_symm_g2Perm_snd]
    simp only [mkGMacHale_right, OneMemClass.coe_one, Equiv.Perm.one_apply, mkGMacHale_left]
    have hif : (if x.1 = 0 ∨ x.1 = 10 then !x.2 else x.2) =
        zmod2ToC2 (maskToVec v2Mask x.1) x.2 := by
      revert x; decide +kernel
    exact hif.symm

private theorem wreathHToPerm44_g3 :
    wreathHToPerm44 (mkGMacHale 0 isEvenVec_zero m3Elem).1 = g3Perm := by
  refine Equiv.Perm.ext fun i ↦ ?_
  obtain ⟨x, rfl⟩ := blockEquiv.surjective i
  apply blockEquiv.symm.injective
  rw [wreathHToPerm44_apply, blockEquiv.symm_apply_apply]
  ext
  · rw [blockEquiv_symm_g3Perm_fst]; simp [coe_m3Elem]
  · rw [blockEquiv_symm_g3Perm_snd]; simp

private theorem wreathHToPerm44_g4 :
    wreathHToPerm44 (mkGMacHale (permActVec m4Elem (maskToVec v4Mask)) v4Mask_even m4Elem).1 =
      g4Perm := by
  refine Equiv.Perm.ext fun i ↦ ?_
  obtain ⟨x, rfl⟩ := blockEquiv.surjective i
  apply blockEquiv.symm.injective
  rw [wreathHToPerm44_apply, blockEquiv.symm_apply_apply]
  ext
  · rw [blockEquiv_symm_g4Perm_fst]; simp [coe_m4Elem]
  · rw [blockEquiv_symm_g4Perm_snd]
    simp only [mkGMacHale_right, coe_m4Elem, mkGMacHale_left, permActVec_apply]
    have hinv : m4Elem⁻¹ • (m4Perm x.1) = x.1 := by
      rw [Subgroup.smul_def, Subgroup.coe_inv, coe_m4Elem, Equiv.Perm.smul_def,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hinv]
    clear hinv
    have hif : (if x.1 = 1 ∨ x.1 = 2 then !x.2 else x.2) =
        zmod2ToC2 (maskToVec v4Mask x.1) x.2 := by
      revert x; decide +kernel
    exact hif.symm

private def wreath21Spec : List (Bool × String) :=
  [(true, ""), (false, ""), (true, "a"), (false, "a"), (true, "A"), (false, "A"),
   (true, "b"), (false, "b"), (true, "B"), (false, "B"), (true, "aa"), (false, "aa"),
   (true, "ab"), (false, "ab"), (true, "aB"), (false, "AA"), (true, "Ab"), (true, "AB"),
   (true, "ba"), (true, "BB"), (true, "aba")]

private def wreath21Sol : List ℕ :=
  [0x4d0, 0x1007d0, 0x8001, 0x7d0, 0x80410, 0x400, 0x207d0, 0x2000, 0x41c, 0x2, 0x490,
   0x410, 0x47d0, 0xc00, 0x407d0, 0x430, 0x147d0, 0x3000, 0x414, 0x6d0, 0x1]

private def wreath21TermBit (i : Fin 21) (j : Fin 22) (k : Fin 21) : Bool :=
  let p := wreath21Spec.getD k.1 (true, "")
  let base := if p.1 then v1Mask else v2Mask
  (wreath21Sol.getD i.1 0).testBit k.1 && base.testBit (((localWord22 p.2)⁻¹) j).1

private theorem wreath21_basis_check :
    ∀ i : Fin 21, ∀ j : Fin 22,
      (List.finRange 21).foldl (fun acc k ↦ acc != wreath21TermBit i j k) false =
        ((j.1 == 0) != (j.1 == i.1 + 1)) := by
  decide +kernel

private theorem lift_M22_to_G_perm44 (x : M22) :
    ∃ u : Fin 22 → ZMod 2, ∃ hu : IsEvenVec u,
      wreathHToPerm44 (mkGMacHale u hu x).1 ∈ G_perm44 := by
  let S : Subgroup M22 :=
    { carrier := { m : M22 | ∃ u : Fin 22 → ZMod 2, ∃ hu : IsEvenVec u,
        wreathHToPerm44 (mkGMacHale u hu m).1 ∈ G_perm44 }
      one_mem' := ⟨0, isEvenVec_zero, by
        rw [mkGMacHale_one, OneMemClass.coe_one, map_one]; exact one_mem _⟩
      mul_mem' := by
        rintro a b ⟨ua, hua, ha⟩ ⟨ub, hub, hb⟩
        refine ⟨ua + permActVec a ub, isEvenVec_add hua (isEvenVec_permActVec a hub), ?_⟩
        rw [show (mkGMacHale (ua + permActVec a ub) _ (a * b)).1 =
          (mkGMacHale ua hua a).1 * (mkGMacHale ub hub b).1 from by
          rw [← Subgroup.coe_mul, mkGMacHale_mul], map_mul]
        exact mul_mem ha hb
      inv_mem' := by
        rintro a ⟨ua, hua, ha⟩
        refine ⟨permActVec a⁻¹ ua, isEvenVec_permActVec a⁻¹ hua, ?_⟩
        rw [show (mkGMacHale (permActVec a⁻¹ ua) _ a⁻¹).1 =
          ((mkGMacHale ua hua a).1)⁻¹ from by
          rw [← Subgroup.coe_inv, mkGMacHale_inv], map_inv]
        exact inv_mem ha }
  have hSTop : S = ⊤ := by
    rw [eq_top_iff, ← closure_m3Elem_m4Elem_eq_top, Subgroup.closure_le]
    rintro m (rfl | rfl)
    · exact ⟨0, isEvenVec_zero, by rw [wreathHToPerm44_g3]; exact g3Perm_mem_G_perm44⟩
    · exact ⟨_, v4Mask_even, by rw [wreathHToPerm44_g4]; exact g4Perm_mem_G_perm44⟩
  exact (hSTop ▸ Subgroup.mem_top x : x ∈ S)

private theorem conj_base_mem_G_perm44 (c : M22) {w : Fin 22 → ZMod 2} (hw : IsEvenVec w)
    (hw_mem : wreathHToPerm44 (mkGMacHale w hw 1).1 ∈ G_perm44) :
    wreathHToPerm44 (mkGMacHale (permActVec c w) (isEvenVec_permActVec c hw) 1).1 ∈ G_perm44 := by
  obtain ⟨uc, huc, hc_mem⟩ := lift_M22_to_G_perm44 c
  have hconj : (mkGMacHale uc huc c).1 * (mkGMacHale w hw 1).1 * ((mkGMacHale uc huc c).1)⁻¹ =
      (mkGMacHale (permActVec c w) (isEvenVec_permActVec c hw) 1).1 := by
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul,
      mkGMacHale_inv, mkGMacHale_mul, mkGMacHale_mul]
    congr 1
    rw [mkGMacHale_eq_iff]
    refine ⟨?_, by group⟩
    ext i
    have hadd : ∀ a b : ZMod 2, a + b + a = b := by decide
    simpa [add_assoc] using hadd (uc i) (permActVec c w i)
  rw [← hconj, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hc_mem hw_mem) (inv_mem hc_mem)

private theorem wreathHToPerm44_mk_sum_mem {n : ℕ} (f : Fin n → Fin 22 → ZMod 2)
    (hf : ∀ k, IsEvenVec (f k))
    (hmem : ∀ k, wreathHToPerm44 (mkGMacHale (f k) (hf k) 1).1 ∈ G_perm44) :
    wreathHToPerm44 (mkGMacHale (∑ k : Fin n, f k)
      (isEvenVec_sum Finset.univ f fun k _ ↦ hf k) 1).1 ∈ G_perm44 := by
  have hS : ∀ S : Finset (Fin n),
      wreathHToPerm44 (mkGMacHale (∑ k ∈ S, f k)
        (isEvenVec_sum S f fun k _ ↦ hf k) 1).1 ∈ G_perm44 := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      have h1 : mkGMacHale (∑ k ∈ (∅ : Finset (Fin n)), f k)
          (isEvenVec_sum ∅ f fun k _ ↦ hf k) 1 = 1 := by
        rw [← mkGMacHale_one, mkGMacHale_eq_iff]; exact ⟨by simp, rfl⟩
      rw [h1, OneMemClass.coe_one, map_one]
      exact one_mem _
    | @insert k S' hk ih =>
      have hmul : wreathHToPerm44 (mkGMacHale (∑ m ∈ insert k S', f m)
          (isEvenVec_sum _ f fun m _ ↦ hf m) 1).1 =
          wreathHToPerm44 (mkGMacHale (f k) (hf k) 1).1 *
          wreathHToPerm44 (mkGMacHale (∑ m ∈ S', f m)
            (isEvenVec_sum S' f fun m _ ↦ hf m) 1).1 := by
        rw [← map_mul, ← Subgroup.coe_mul, mkGMacHale_mul]
        congr 2
        exact mkGMacHale_eq_iff.mpr ⟨by rw [permActVec_one, Finset.sum_insert hk], by simp⟩
      rw [hmul]
      exact mul_mem (hmem k) ih
  exact hS Finset.univ

private theorem evenBasisVec_mem_G_perm44 (i : Fin 21) :
    wreathHToPerm44 (mkGMacHale (evenBasisVec i) (isEvenVec_evenBasisVec i) 1).1 ∈ G_perm44 := by
  let gen : Fin 21 → Fin 22 → ZMod 2 := fun k ↦
    let p := wreath21Spec.getD k.1 (true, "")
    permActVec (wordToM22 p.2) (maskToVec (if p.1 then v1Mask else v2Mask))
  have hgen_even : ∀ k, IsEvenVec (gen k) := fun k ↦ by
    apply isEvenVec_permActVec
    split_ifs <;> [exact v1Mask_even; exact v2Mask_even]
  have hgen_mem : ∀ k, wreathHToPerm44 (mkGMacHale (gen k) (hgen_even k) 1).1 ∈ G_perm44 := by
    intro k
    dsimp only [gen]
    split_ifs
    · exact conj_base_mem_G_perm44 _ v1Mask_even
        (by rw [wreathHToPerm44_g1]; exact g1Perm_mem_G_perm44)
    · exact conj_base_mem_G_perm44 _ v2Mask_even
        (by rw [wreathHToPerm44_g2]; exact g2Perm_mem_G_perm44)
  let term : Fin 21 → Fin 22 → ZMod 2 :=
    fun k ↦ if (wreath21Sol.getD i.1 0).testBit k.1 then gen k else 0
  have hterm_even : ∀ k, IsEvenVec (term k) := fun k ↦ by
    dsimp only [term]; split_ifs <;> [exact hgen_even k; exact isEvenVec_zero]
  have hterm_mem : ∀ k, wreathHToPerm44 (mkGMacHale (term k) (hterm_even k) 1).1 ∈ G_perm44 := by
    intro k
    by_cases hbit : (wreath21Sol.getD i.1 0).testBit k.1 = true
    · have hmk : mkGMacHale (term k) (hterm_even k) 1 = mkGMacHale (gen k) (hgen_even k) 1 :=
        mkGMacHale_eq_iff.mpr ⟨ite_eq_left_iff.mpr fun h ↦ absurd hbit h, rfl⟩
      rw [hmk]; exact hgen_mem k
    · have hmk : mkGMacHale (term k) (hterm_even k) 1 = 1 := by
        rw [← mkGMacHale_one, mkGMacHale_eq_iff]
        exact ⟨ite_eq_right_iff.mpr fun h ↦ absurd h hbit, rfl⟩
      rw [hmk, OneMemClass.coe_one, map_one]; exact one_mem _
  have hbasis_eq : evenBasisVec i = ∑ k : Fin 21, term k := by
    ext j
    rw [Finset.sum_apply, evenBasisVec_apply, ← wreath21_basis_check i j,
      foldl_xor_finRange_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hperm : ((wordToM22 (wreath21Spec.getD k.1 (true, "")).2)⁻¹ • j) =
        (localWord22 (wreath21Spec.getD k.1 (true, "")).2)⁻¹ j := by
      change ((wordToM22 (wreath21Spec.getD k.1 (true, "")).2 : Equiv.Perm (Fin 22))⁻¹) j = _
      rw [coe_wordToM22]
    dsimp only [term, gen, wreath21TermBit]
    rcases Bool.eq_false_or_eq_true ((wreath21Sol.getD i.1 0).testBit k.1) with h1 | h1
    · rw [h1]
      simp only [↓reduceIte, Bool.true_and, permActVec_apply, maskToVec_apply, hperm]
    · rw [h1]; simp
  have heq : mkGMacHale (evenBasisVec i) (isEvenVec_evenBasisVec i) 1 =
      mkGMacHale (∑ k : Fin 21, term k)
        (isEvenVec_sum Finset.univ term fun k _ ↦ hterm_even k) 1 :=
    mkGMacHale_eq_iff.mpr ⟨hbasis_eq, rfl⟩
  rw [heq]
  exact wreathHToPerm44_mk_sum_mem term hterm_even hterm_mem

private theorem evenBase_mem_G_perm44 (w : Fin 22 → ZMod 2) (hw : IsEvenVec w) :
    wreathHToPerm44 (mkGMacHale w hw 1).1 ∈ G_perm44 := by
  let term : Fin 21 → Fin 22 → ZMod 2 := fun i ↦ w i.succ • evenBasisVec i
  have hterm_even : ∀ i, IsEvenVec (term i) :=
    fun i ↦ isEvenVec_smul _ (isEvenVec_evenBasisVec i)
  have hterm_mem : ∀ i, wreathHToPerm44 (mkGMacHale (term i) (hterm_even i) 1).1 ∈ G_perm44 := by
    intro i
    rcases zmod_two_cases (w i.succ) with hwi | hwi
    · have h0 : mkGMacHale (term i) (hterm_even i) 1 = 1 := by
        rw [← mkGMacHale_one, mkGMacHale_eq_iff]; exact ⟨by simp [term, hwi], rfl⟩
      rw [h0, OneMemClass.coe_one, map_one]; exact one_mem _
    · have h1 : mkGMacHale (term i) (hterm_even i) 1 =
          mkGMacHale (evenBasisVec i) (isEvenVec_evenBasisVec i) 1 :=
        mkGMacHale_eq_iff.mpr ⟨by simp [term, hwi], rfl⟩
      rw [h1]; exact evenBasisVec_mem_G_perm44 i
  have heq : mkGMacHale w hw 1 =
      mkGMacHale (∑ i : Fin 21, term i)
        (isEvenVec_sum Finset.univ term fun i _ ↦ hterm_even i) 1 :=
    mkGMacHale_eq_iff.mpr ⟨eq_sum_evenBasisVec hw, rfl⟩
  rw [heq]
  exact wreathHToPerm44_mk_sum_mem term hterm_even hterm_mem

private theorem range_wreathHToPerm44_GMacHale_eq :
    (wreathHToPerm44.comp GMacHale.subtype).range = G_perm44 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    obtain ⟨v, hv, m, rfl⟩ := exists_mkGMacHale g
    obtain ⟨u, hu, hu_mem⟩ := lift_M22_to_G_perm44 m
    have hv_diff : IsEvenVec (permActVec m⁻¹ (v + u)) :=
      isEvenVec_permActVec m⁻¹ (isEvenVec_add hv hu)
    have hmul_eq : (mkGMacHale v hv m).1 =
        (mkGMacHale u hu m).1 * (mkGMacHale (permActVec m⁻¹ (v + u)) hv_diff 1).1 := by
      rw [← Subgroup.coe_mul, mkGMacHale_mul]
      congr 1
      rw [mkGMacHale_eq_iff]
      refine ⟨?_, by simp⟩
      rw [← permActVec_mul, mul_inv_cancel, permActVec_one]
      ext i
      have hadd : ∀ a b : ZMod 2, a + (b + a) = b := by decide
      exact (hadd (u i) (v i)).symm
    change wreathHToPerm44 (mkGMacHale v hv m).1 ∈ G_perm44
    rw [hmul_eq, map_mul]
    exact mul_mem hu_mem (evenBase_mem_G_perm44 _ hv_diff)
  · rw [G_perm44_def, Subgroup.closure_le]
    rintro σ (rfl | rfl | rfl | rfl)
    · exact ⟨mkGMacHale (maskToVec v1Mask) v1Mask_even 1, wreathHToPerm44_g1⟩
    · exact ⟨mkGMacHale (maskToVec v2Mask) v2Mask_even 1, wreathHToPerm44_g2⟩
    · exact ⟨mkGMacHale 0 isEvenVec_zero m3Elem, wreathHToPerm44_g3⟩
    · exact ⟨mkGMacHale (permActVec m4Elem (maskToVec v4Mask)) v4Mask_even m4Elem,
        wreathHToPerm44_g4⟩

/-- Explicit group isomorphism `GMacHale ≃* G_perm44` between `[H, H]` and the 4-generator
degree-44 permutation group of Section 2. -/
noncomputable def gMacHaleEquivGPerm44 : GMacHale ≃* G_perm44 :=
  (MulEquiv.ofBijective (wreathHToPerm44.comp GMacHale.subtype).rangeRestrict
    ⟨fun _ _ h ↦ Subtype.ext (wreathHToPerm44_injective (congrArg Subtype.val h)),
     (wreathHToPerm44.comp GMacHale.subtype).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr range_wreathHToPerm44_GMacHale_eq)

@[simp]
theorem gMacHaleEquivGPerm44_apply (g : GMacHale) :
    ((gMacHaleEquivGPerm44 g : G_perm44) : Equiv.Perm (Fin 44)) = wreathHToPerm44 g.1 := by
  rfl

/-- The degree-44 permutation group `G_perm44` has order `16609443840`. -/
theorem natCard_G_perm44 : Nat.card G_perm44 = 16609443840 := by
  rw [← Nat.card_congr gMacHaleEquivGPerm44.toEquiv, natCard_GMacHale]

end Papers.arxiv_2509_17587

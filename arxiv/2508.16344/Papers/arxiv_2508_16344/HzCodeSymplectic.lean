module

/- Source paper attribution (adapted work):
Title: Symplectic Quasi Self-dual, Self-dual, and LCD Codes over Non-unital Rings of Order Six
Authors: Altaf Alshuhail
Source: arXiv:2508.16344 (v1), https://arxiv.org/abs/2508.16344
Copyright: Copyright (c) 2025 Altaf Alshuhail
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2508_16344.HzCodes
public import Papers.arxiv_2508_16344.SymplecticEnumeration
public import TauCeti.InformationTheory.Coding.Additive.Equivalence

import Mathlib.Tactic.FinCases

/-!
# Symplectic Inner Product, Duality Predicates, and Examples over `H₂₃` and `H₃₂`

This module formalizes the symplectic inner product decomposition over `OrderSixRing z`, symplectic
duals, symplectic self-orthogonal, self-dual, quasi self-dual (QSD), nice, and LCD predicates,
coordinate permutation equivalence on `HzCode z n`, and the two Section 3 examples from Altaf
Alshuhail (`arXiv:2508.16344v1`).

## Main declarations

- **Symplectic inner product over `OrderSixRing z`**:
  `Papers.arxiv_2508_16344.symplecticDot_h23`,
  `Papers.arxiv_2508_16344.symplecticDot_h32`,
  `Papers.arxiv_2508_16344.symplecticDot_aVec_add_bVec`,
  `Papers.arxiv_2508_16344.symplecticDot_h23_eq`,
  `Papers.arxiv_2508_16344.symplecticDot_h32_eq`,
  `Papers.arxiv_2508_16344.symplecticDot_h23_eq_zero_iff`, and
  `Papers.arxiv_2508_16344.symplecticDot_h32_eq_zero_iff`.
- **Symplectic duality and permutation equivalence on `HzCode`**:
  `Papers.arxiv_2508_16344.HzCode.symplecticDual`,
  `Papers.arxiv_2508_16344.HzCode.IsSymplecticSelfOrthogonal`,
  `Papers.arxiv_2508_16344.HzCode.IsSymplecticSelfDual`,
  `Papers.arxiv_2508_16344.HzCode.IsSymplecticQSD`,
  `Papers.arxiv_2508_16344.HzCode.IsSymplecticNice`,
  `Papers.arxiv_2508_16344.HzCode.IsSymplecticLCD`,
  `Papers.arxiv_2508_16344.HzCode.perm`, and
  `Papers.arxiv_2508_16344.HzCode.IsPermutationEquivalent`.
- **Section 3 code examples**: `Papers.arxiv_2508_16344.example1Code`,
  `Papers.arxiv_2508_16344.example1Code_symplecticDual_eq`,
  `Papers.arxiv_2508_16344.mem_example1Code_symplecticDual_iff`,
  `Papers.arxiv_2508_16344.example1Code_isSymplecticQSD`,
  `Papers.arxiv_2508_16344.example1Code_not_isSymplecticSelfDual`,
  `Papers.arxiv_2508_16344.example2Code`,
  `Papers.arxiv_2508_16344.example2Code_isSymplecticQSD`, and
  `Papers.arxiv_2508_16344.example2Code_not_euclideanSelfOrthogonal`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`),
  Remark 3.1 (lines 277–297): decomposition of the symplectic inner product on `H_z`.
- Section 3 (lines 299–344): symplectic dual, SO, SD, QSD, nice, LCD, permutation
  equivalence, length-`2` repetition QSD non-SD code (`example1Code`), and length-`4` symplectic
  QSD non-Euclidean-SO code (`example2Code`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16344

/-! ### Part 1: Symplectic Inner Product on `OrderSixRing z` -/

section SymplecticDotOrderSix

private def fstHomH23 : H23 →ₙ+* ZMod 2 where
  toFun := OrderSixRing.fst; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl
private def sndAddHomH23 : H23 →+ ZMod 3 where
  toFun := OrderSixRing.snd; map_zero' := rfl; map_add' _ _ := rfl
private def fstAddHomH32 : H32 →+ ZMod 2 where
  toFun := OrderSixRing.fst; map_zero' := rfl; map_add' _ _ := rfl
private def sndHomH32 : H32 →ₙ+* ZMod 3 where
  toFun := OrderSixRing.snd; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl
private lemma nsmul_a_eq (k : ZMod 2) {z : OrderSixKind} :
    k.val • (a : OrderSixRing z) = ⟨k, 0⟩ := by ext <;> simp [nsmul_eq_mul]
private lemma nsmul_b_eq (k : ZMod 3) {z : OrderSixKind} :
    k.val • (b : OrderSixRing z) = ⟨0, k⟩ := by ext <;> simp [nsmul_eq_mul]

/-- Over `H₂₃`, the symplectic inner product reduces to the binary symplectic inner product in the
`a`-coordinate. -/
theorem symplecticDot_h23 (m : ℕ) (x y : Fin (2 * m) → H23) :
    symplecticDot m H23 x y =
      ⟨symplecticDot m (ZMod 2) (fun i ↦ (x i).fst) (fun i ↦ (y i).fst), 0⟩ := by
  ext
  · exact (symplecticDot_map fstHomH23 x y).symm
  · rw [symplecticDot_def]
    exact (_root_.map_sum sndAddHomH23 _ _).trans (Finset.sum_eq_zero fun _ _ ↦ rfl)

/-- Over `H₃₂`, the symplectic inner product reduces to the ternary symplectic inner product in
the `b`-coordinate. -/
theorem symplecticDot_h32 (m : ℕ) (x y : Fin (2 * m) → H32) :
    symplecticDot m H32 x y =
      ⟨0, symplecticDot m (ZMod 3) (fun i ↦ (x i).snd) (fun i ↦ (y i).snd)⟩ := by
  ext
  · rw [symplecticDot_def]
    exact (_root_.map_sum fstAddHomH32 _ _).trans (Finset.sum_eq_zero fun _ _ ↦ rfl)
  · exact (symplecticDot_map sndHomH32 x y).symm

/-- Decomposition of the symplectic inner product on `OrderSixRing z` into binary and ternary
symplectic pairings weighted by `a * a` and `b * b`. -/
theorem symplecticDot_aVec_add_bVec {z : OrderSixKind} {m : ℕ}
    (u₁ u₂ : Fin (2 * m) → ZMod 2) (v₁ v₂ : Fin (2 * m) → ZMod 3) :
    symplecticDot m (OrderSixRing z) (aVec u₁ + bVec v₁) (aVec u₂ + bVec v₂) =
      (symplecticDot m (ZMod 2) u₁ u₂).val • (a (z := z) * a) +
        (symplecticDot m (ZMod 3) v₁ v₂).val • (b (z := z) * b) := by
  cases z
  · rw [symplecticDot_h23]
    simp only [a_mul_a_h23, b_mul_b_h23, nsmul_a_eq, smul_zero, add_zero]; ext <;> simp
  · rw [symplecticDot_h32]
    simp only [a_mul_a_h32, b_mul_b_h32, nsmul_b_eq, smul_zero, zero_add]; ext <;> simp

/-- Specialization of the symplectic inner product over `H₂₃` to decomposed codewords. -/
theorem symplecticDot_h23_eq {m : ℕ} (u₁ u₂ : Fin (2 * m) → ZMod 2)
    (v₁ v₂ : Fin (2 * m) → ZMod 3) :
    symplecticDot m H23 (aVec u₁ + bVec v₁) (aVec u₂ + bVec v₂) =
      ⟨symplecticDot m (ZMod 2) u₁ u₂, 0⟩ := by rw [symplecticDot_h23]; ext <;> simp

/-- Scalar-multiple form of `symplecticDot_h23_eq`:
`⟨c₁, c₂⟩_S = (symplecticDot m (ZMod 2) u₁ u₂).val • a`. -/
theorem symplecticDot_h23_eq_nsmul {m : ℕ} (u₁ u₂ : Fin (2 * m) → ZMod 2)
    (v₁ v₂ : Fin (2 * m) → ZMod 3) :
    symplecticDot m H23 (aVec u₁ + bVec v₁) (aVec u₂ + bVec v₂) =
      (symplecticDot m (ZMod 2) u₁ u₂).val • (a : H23) := by rw [symplecticDot_h23_eq, nsmul_a_eq]

/-- Specialization of the symplectic inner product over `H₃₂` to decomposed codewords. -/
theorem symplecticDot_h32_eq {m : ℕ} (u₁ u₂ : Fin (2 * m) → ZMod 2)
    (v₁ v₂ : Fin (2 * m) → ZMod 3) :
    symplecticDot m H32 (aVec u₁ + bVec v₁) (aVec u₂ + bVec v₂) =
      ⟨0, symplecticDot m (ZMod 3) v₁ v₂⟩ := by rw [symplecticDot_h32]; ext <;> simp

/-- Scalar-multiple form of `symplecticDot_h32_eq`:
`⟨c₁, c₂⟩_S = (symplecticDot m (ZMod 3) v₁ v₂).val • b`. -/
theorem symplecticDot_h32_eq_nsmul {m : ℕ} (u₁ u₂ : Fin (2 * m) → ZMod 2)
    (v₁ v₂ : Fin (2 * m) → ZMod 3) :
    symplecticDot m H32 (aVec u₁ + bVec v₁) (aVec u₂ + bVec v₂) =
      (symplecticDot m (ZMod 3) v₁ v₂).val • (b : H32) := by rw [symplecticDot_h32_eq, nsmul_b_eq]

/-- Vanishing criterion for the symplectic inner product over `H₂₃` on arbitrary vectors. -/
theorem symplecticDot_h23_eq_zero_iff {m : ℕ} (x y : Fin (2 * m) → H23) :
    symplecticDot m H23 x y = 0 ↔
      symplecticDot m (ZMod 2) (fun i ↦ (x i).fst) (fun i ↦ (y i).fst) = 0 := by
  rw [symplecticDot_h23, OrderSixRing.ext_iff]; simp

/-- Vanishing criterion for the symplectic inner product over `H₃₂` on arbitrary vectors. -/
theorem symplecticDot_h32_eq_zero_iff {m : ℕ} (x y : Fin (2 * m) → H32) :
    symplecticDot m H32 x y = 0 ↔
      symplecticDot m (ZMod 3) (fun i ↦ (x i).snd) (fun i ↦ (y i).snd) = 0 := by
  rw [symplecticDot_h32, OrderSixRing.ext_iff]; simp

private lemma symplecticDot_mul_right {z : OrderSixKind} {m : ℕ} (r : OrderSixRing z)
    (x y : Fin (2 * m) → OrderSixRing z) :
    symplecticDot m (OrderSixRing z) x (fun i ↦ r * y i) =
      r * symplecticDot m (OrderSixRing z) x y := by
  rw [symplecticDot_def, symplecticDot_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sympLeft_apply, sympRight_apply]; rw [mul_sub, mul_left_comm _ r, mul_left_comm _ r]

end SymplecticDotOrderSix

/-! ### Part 2: Symplectic Duality and Permutation Equivalence on `HzCode` -/

namespace HzCode

section SymplecticDuality

variable {z : OrderSixKind} {m : ℕ}

/-- The symplectic dual `C^{\perp_s}` of an `H_z`-code `C` of even length `2 * m`. -/
@[expose] def symplecticDual (C : HzCode z (2 * m)) : HzCode z (2 * m) where
  carrier := {y | ∀ x ∈ C, symplecticDot m (OrderSixRing z) x y = 0}
  zero_mem' := fun x _ ↦ symplecticDot_zero_right x
  add_mem' := fun hy₁ hy₂ x hx ↦ by rw [symplecticDot_add_right, hy₁ x hx, hy₂ x hx, add_zero]
  neg_mem' := fun hy x hx ↦ by rw [symplecticDot_neg_right, hy x hx, neg_zero]
  smul_mem' := fun r {y} hy x hx ↦ by rw [symplecticDot_mul_right, hy x hx, mul_zero]

/-- Definitional characterization of `HzCode.symplecticDual`. -/
lemma symplecticDual_def (C : HzCode z (2 * m)) :
    (C.symplecticDual : Set (Fin (2 * m) → OrderSixRing z)) =
      {y | ∀ x ∈ C, symplecticDot m (OrderSixRing z) x y = 0} := rfl

@[simp] lemma mem_symplecticDual {C : HzCode z (2 * m)} {y : Fin (2 * m) → OrderSixRing z} :
    y ∈ C.symplecticDual ↔ ∀ x ∈ C, symplecticDot m (OrderSixRing z) x y = 0 := Iff.rfl

/-- Symplectic dual membership expressed with the tested vector on the left. -/
lemma mem_symplecticDual' {C : HzCode z (2 * m)} {y : Fin (2 * m) → OrderSixRing z} :
    y ∈ C.symplecticDual ↔ ∀ x ∈ C, symplecticDot m (OrderSixRing z) y x = 0 := by
  rw [mem_symplecticDual]
  exact forall₂_congr fun x _ ↦ ⟨fun h ↦ by rw [symplecticDot_antisymm, h, neg_zero],
    fun h ↦ by rw [symplecticDot_antisymm, h, neg_zero]⟩

@[simp] lemma symplecticDual_bot : (⊥ : HzCode z (2 * m)).symplecticDual = ⊤ := by ext y; simp

/-- Symplectic duality on `HzCode` reverses code inclusion. -/
theorem symplecticDual_antitone : Antitone (symplecticDual (z := z) (m := m)) :=
  fun _ _ h _ hy x hx ↦ hy x (h hx)

@[simp] lemma symplecticDual_sup (C D : HzCode z (2 * m)) :
    (C ⊔ D).symplecticDual = C.symplecticDual ⊓ D.symplecticDual := by
  ext y; simp only [mem_symplecticDual, mem_sup, mem_inf]
  refine ⟨fun hy ↦ ⟨fun x hx ↦ hy x ⟨x, hx, 0, D.zero_mem', add_zero x⟩,
    fun w hw ↦ hy w ⟨0, C.zero_mem', w, hw, zero_add w⟩⟩,
    fun ⟨hyC, hyD⟩ _ ⟨x, hx, w, hw, hxw⟩ ↦ by
      subst hxw; rw [symplecticDot_add_left, hyC x hx, hyD w hw, add_zero]⟩

/-- Symplectic orthogonality between two `H_z`-codes is symmetric. -/
theorem le_symplecticDual_comm {C D : HzCode z (2 * m)} :
    C ≤ D.symplecticDual ↔ D ≤ C.symplecticDual := by
  constructor <;> intro h x hx <;> rw [mem_symplecticDual] <;> intro y hy
  · exact (mem_symplecticDual'.mp (h hy)) x hx
  · exact (mem_symplecticDual'.mp (h hy)) x hx

/-- An `H_z`-code `C` is symplectic self-orthogonal when `C ≤ C.symplecticDual`. -/
@[expose] def IsSymplecticSelfOrthogonal (C : HzCode z (2 * m)) : Prop := C ≤ C.symplecticDual

/-- Definitional unfolding of `HzCode.IsSymplecticSelfOrthogonal`. -/
lemma isSymplecticSelfOrthogonal_def (C : HzCode z (2 * m)) :
    C.IsSymplecticSelfOrthogonal = (C ≤ C.symplecticDual) := rfl

/-- Pointwise characterization of `HzCode.IsSymplecticSelfOrthogonal`. -/
theorem isSymplecticSelfOrthogonal_iff {C : HzCode z (2 * m)} :
    C.IsSymplecticSelfOrthogonal ↔
      ∀ x ∈ C, ∀ y ∈ C, symplecticDot m (OrderSixRing z) x y = 0 :=
  ⟨fun h x hx _ hy ↦ mem_symplecticDual.mp (h hy) x hx,
   fun h _ hy ↦ mem_symplecticDual.mpr fun x hx ↦ h x hx _ hy⟩

/-- A symplectic self-orthogonal `H_z`-code is contained in its symplectic dual. -/
lemma IsSymplecticSelfOrthogonal.le_symplecticDual {C : HzCode z (2 * m)}
    (hC : C.IsSymplecticSelfOrthogonal) : C ≤ C.symplecticDual := hC

@[simp] lemma isSymplecticSelfOrthogonal_bot :
    (⊥ : HzCode z (2 * m)).IsSymplecticSelfOrthogonal := by
  rw [isSymplecticSelfOrthogonal_def]; exact bot_le

/-- Symplectic self-orthogonality passes downward to subcodes. -/
theorem IsSymplecticSelfOrthogonal.mono {C D : HzCode z (2 * m)}
    (hD : D.IsSymplecticSelfOrthogonal) (hCD : C ≤ D) : C.IsSymplecticSelfOrthogonal :=
  hCD.trans (hD.le_symplecticDual.trans (symplecticDual_antitone hCD))

/-- An `H_z`-code `C` is symplectic self-dual when `C = C.symplecticDual`. -/
@[expose] def IsSymplecticSelfDual (C : HzCode z (2 * m)) : Prop := C = C.symplecticDual

/-- Definitional unfolding of `HzCode.IsSymplecticSelfDual`. -/
lemma isSymplecticSelfDual_def (C : HzCode z (2 * m)) :
    C.IsSymplecticSelfDual = (C = C.symplecticDual) := rfl

/-- Characterization of `HzCode.IsSymplecticSelfDual` as equality with the symplectic dual. -/
theorem isSymplecticSelfDual_iff {C : HzCode z (2 * m)} :
    C.IsSymplecticSelfDual ↔ C = C.symplecticDual := Iff.rfl

/-- Every symplectic self-dual `H_z`-code is symplectic self-orthogonal. -/
theorem IsSymplecticSelfDual.isSymplecticSelfOrthogonal {C : HzCode z (2 * m)}
    (hC : C.IsSymplecticSelfDual) : C.IsSymplecticSelfOrthogonal :=
  (isSymplecticSelfDual_iff.mp hC).le

/-- The symplectic dual of a symplectic self-dual `H_z`-code equals the code itself. -/
theorem IsSymplecticSelfDual.symplecticDual_eq {C : HzCode z (2 * m)}
    (hC : C.IsSymplecticSelfDual) : C.symplecticDual = C := (isSymplecticSelfDual_iff.mp hC).symm

/-- An `H_z`-code `C` of length `2 * m` is symplectic quasi self-dual (symplectic-QSD) when it
is symplectic self-orthogonal and has cardinality `6 ^ m`. -/
@[expose] def IsSymplecticQSD (C : HzCode z (2 * m)) : Prop :=
  C.IsSymplecticSelfOrthogonal ∧ Nat.card C = 6 ^ m

/-- Definitional unfolding of `HzCode.IsSymplecticQSD`. -/
lemma isSymplecticQSD_def (C : HzCode z (2 * m)) :
    C.IsSymplecticQSD = (C.IsSymplecticSelfOrthogonal ∧ Nat.card C = 6 ^ m) := rfl

/-- Characterization of `HzCode.IsSymplecticQSD`. -/
theorem isSymplecticQSD_iff {C : HzCode z (2 * m)} :
    C.IsSymplecticQSD ↔ C.IsSymplecticSelfOrthogonal ∧ Nat.card C = 6 ^ m := Iff.rfl

/-- Every symplectic-QSD `H_z`-code is symplectic self-orthogonal. -/
lemma IsSymplecticQSD.isSymplecticSelfOrthogonal {C : HzCode z (2 * m)}
    (hC : C.IsSymplecticQSD) : C.IsSymplecticSelfOrthogonal := hC.1

/-- Every symplectic-QSD `H_z`-code of length `2 * m` has cardinality `6 ^ m`. -/
lemma IsSymplecticQSD.natCard_eq {C : HzCode z (2 * m)} (hC : C.IsSymplecticQSD) :
    Nat.card C = 6 ^ m := hC.2

/-- An `H_z`-code `C` of length `2 * m` is symplectic nice when
`Nat.card C * Nat.card C.symplecticDual = 36 ^ m`. -/
@[expose] def IsSymplecticNice (C : HzCode z (2 * m)) : Prop :=
  Nat.card C * Nat.card C.symplecticDual = 36 ^ m

/-- Definitional unfolding of `HzCode.IsSymplecticNice`. -/
lemma isSymplecticNice_def (C : HzCode z (2 * m)) :
    C.IsSymplecticNice = (Nat.card C * Nat.card C.symplecticDual = 36 ^ m) := rfl

/-- Characterization of `HzCode.IsSymplecticNice`. -/
theorem isSymplecticNice_iff {C : HzCode z (2 * m)} :
    C.IsSymplecticNice ↔ Nat.card C * Nat.card C.symplecticDual = 36 ^ m := Iff.rfl

/-- An `H_z`-code `C` is symplectic LCD (linear code with complementary dual) when
`C ⊓ C.symplecticDual = ⊥`. -/
@[expose] def IsSymplecticLCD (C : HzCode z (2 * m)) : Prop := C ⊓ C.symplecticDual = ⊥

/-- Definitional unfolding of `HzCode.IsSymplecticLCD`. -/
lemma isSymplecticLCD_def (C : HzCode z (2 * m)) :
    C.IsSymplecticLCD = (C ⊓ C.symplecticDual = ⊥) := rfl

/-- Disjointness characterization of `HzCode.IsSymplecticLCD`. -/
theorem isSymplecticLCD_iff_disjoint {C : HzCode z (2 * m)} :
    C.IsSymplecticLCD ↔ Disjoint C C.symplecticDual := disjoint_iff.symm

/-- Elementwise characterization of `HzCode.IsSymplecticLCD`. -/
theorem isSymplecticLCD_iff_forall {C : HzCode z (2 * m)} :
    C.IsSymplecticLCD ↔
      ∀ x ∈ C, (∀ y ∈ C, symplecticDot m (OrderSixRing z) x y = 0) → x = 0 := by
  rw [isSymplecticLCD_def, HzCode.ext_iff]
  simp only [mem_inf, mem_bot, mem_symplecticDual']
  refine ⟨fun h x hx hy ↦ (h x).mp ⟨hx, hy⟩, fun h x ↦ ⟨fun ⟨hx, hy⟩ ↦ h x hx hy, ?_⟩⟩
  rintro rfl; exact ⟨C.zero_mem', fun y _ ↦ symplecticDot_zero_left y⟩

@[simp] lemma isSymplecticLCD_bot : (⊥ : HzCode z (2 * m)).IsSymplecticLCD := by
  rw [isSymplecticLCD_iff_disjoint]; exact disjoint_bot_left

end SymplecticDuality

section Permutations

variable {z : OrderSixKind} {n : ℕ}

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin n)` on an `H_z`-code `C`, transporting
each codeword `x ∈ C` to `fun j ↦ x (σ.symm j)`. -/
@[expose] def perm (σ : Equiv.Perm (Fin n)) (C : HzCode z n) : HzCode z n where
  carrier := {v | v ∘ σ ∈ C}
  zero_mem' := C.zero_mem'; add_mem' := fun hx hy ↦ C.add_mem' hx hy
  neg_mem' := fun hx ↦ C.neg_mem' hx; smul_mem' := fun r _ hx ↦ C.smul_mem' r hx

/-- Definitional characterization of `HzCode.perm`. -/
lemma perm_def (σ : Equiv.Perm (Fin n)) (C : HzCode z n) :
    (C.perm σ : Set (Fin n → OrderSixRing z)) = {v | v ∘ σ ∈ C} := rfl

@[simp] lemma mem_perm {σ : Equiv.Perm (Fin n)} {C : HzCode z n} {v : Fin n → OrderSixRing z} :
    v ∈ C.perm σ ↔ v ∘ σ ∈ C := Iff.rfl
@[simp] lemma perm_one (C : HzCode z n) : C.perm (1 : Equiv.Perm (Fin n)) = C := by
  ext v; simp [mem_perm (C := C)]
@[simp] lemma perm_mul (σ τ : Equiv.Perm (Fin n)) (C : HzCode z n) :
    C.perm (σ * τ) = (C.perm τ).perm σ := by
  ext v; rw [mem_perm, mem_perm, mem_perm (C := C), Equiv.Perm.mul_def]; rfl
@[simp] lemma perm_inv_perm (σ : Equiv.Perm (Fin n)) (C : HzCode z n) :
    (C.perm σ).perm σ⁻¹ = C := by rw [← perm_mul σ⁻¹ σ C, inv_mul_cancel, perm_one C]
@[simp] lemma perm_perm_inv (σ : Equiv.Perm (Fin n)) (C : HzCode z n) :
    (C.perm σ⁻¹).perm σ = C := by rw [← perm_mul σ σ⁻¹ C, mul_inv_cancel, perm_one C]
@[simp] lemma perm_bot (σ : Equiv.Perm (Fin n)) : (⊥ : HzCode z n).perm σ = ⊥ := by
  ext v; rw [mem_perm, mem_bot, mem_bot]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i), fun h ↦ by subst h; rfl⟩
@[simp] lemma perm_top (σ : Equiv.Perm (Fin n)) : (⊤ : HzCode z n).perm σ = ⊤ := by ext v; simp
@[simp] lemma perm_sup (σ : Equiv.Perm (Fin n)) (C D : HzCode z n) :
    (C ⊔ D).perm σ = C.perm σ ⊔ D.perm σ := by
  ext v; rw [mem_perm, mem_sup, mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x ∘ σ.symm, ?_, y ∘ σ.symm, ?_, funext fun i ↦ ?_⟩
    · rw [mem_perm]; simpa [Function.comp_assoc] using hx
    · rw [mem_perm]; simpa [Function.comp_assoc] using hy
    · simpa [Pi.add_apply] using congrFun hxy (σ.symm i)
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x ∘ σ, hx, y ∘ σ, hy, rfl⟩
@[simp] lemma perm_inf (σ : Equiv.Perm (Fin n)) (C D : HzCode z n) :
    (C ⊓ D).perm σ = C.perm σ ⊓ D.perm σ := by ext v; simp

/-- Coordinate permutation distributes over component assembly `assemble C₁ C₂`. -/
@[simp] theorem perm_assemble (σ : Equiv.Perm (Fin n))
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)) (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    (assemble (z := z) C₁ C₂).perm σ =
      assemble (permLinearCode σ C₁) (permLinearCode σ C₂) := by
  ext v; rw [mem_perm, mem_assemble, mem_assemble, mem_permLinearCode, mem_permLinearCode]; rfl

@[simp] lemma compA_perm (σ : Equiv.Perm (Fin n)) (C : HzCode z n) :
    compA (C.perm σ) = permLinearCode σ (compA C) := by
  ext u; rw [mem_compA, mem_perm (C := C), mem_permLinearCode, mem_compA]; rfl
@[simp] lemma compB_perm (σ : Equiv.Perm (Fin n)) (C : HzCode z n) :
    compB (C.perm σ) = permLinearCode σ (compB C) := by
  ext v; rw [mem_compB, mem_perm (C := C), mem_permLinearCode, mem_compB]; rfl
@[simp↓] lemma natCard_perm (σ : Equiv.Perm (Fin n)) (C : HzCode z n) :
    Nat.card (C.perm σ) = Nat.card C := by
  let e : C.perm σ ≃ C :=
    ⟨fun v ↦ ⟨v.1 ∘ σ, v.2⟩,
     fun w ↦ ⟨w.1 ∘ σ.symm, by rw [mem_perm]; simp [Function.comp_assoc, w.2]⟩,
     fun _ ↦ Subtype.ext (funext fun i ↦ by simp), fun _ ↦ Subtype.ext (funext fun i ↦ by simp)⟩
  exact Nat.card_congr e

/-- For each fixed permutation `σ`, `HzCode.perm σ` is injective on `H_z`-codes. -/
theorem perm_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (HzCode.perm (z := z) (n := n) σ) := fun C D h ↦ by
  simpa using congrArg (HzCode.perm σ⁻¹) h

/-- Two `H_z`-codes of length `n` are permutation equivalent when a coordinate permutation maps
one onto the other. -/
@[expose] def IsPermutationEquivalent (C D : HzCode z n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), C.perm σ = D

/-- Definitional unfolding of `HzCode.IsPermutationEquivalent`. -/
lemma isPermutationEquivalent_def (C D : HzCode z n) :
    C.IsPermutationEquivalent D = (∃ σ : Equiv.Perm (Fin n), C.perm σ = D) := rfl

/-- Characterization of `HzCode.IsPermutationEquivalent`. -/
lemma isPermutationEquivalent_iff {C D : HzCode z n} :
    C.IsPermutationEquivalent D ↔ ∃ σ : Equiv.Perm (Fin n), C.perm σ = D := Iff.rfl

/-- Permutation equivalence on `HzCode z n` agrees with additive permutation equivalence
`TauCeti.AdditiveCode.IsPermutationEquivalent` on underlying additive codes. -/
theorem isPermutationEquivalent_iff_additiveCode {C D : HzCode z n} :
    C.IsPermutationEquivalent D ↔
      TauCeti.AdditiveCode.IsPermutationEquivalent C.toAdditiveCode D.toAdditiveCode := by
  rw [isPermutationEquivalent_iff, TauCeti.AdditiveCode.isPermutationEquivalent_iff]
  constructor
  · rintro ⟨σ, hσ⟩; refine ⟨σ.symm, ?_⟩; ext v
    rw [TauCeti.AdditiveCode.mem_reindex, Equiv.symm_symm, mem_toAdditiveCode,
      mem_toAdditiveCode, ← hσ, mem_perm]
  · rintro ⟨e, he⟩; refine ⟨e.symm, ?_⟩; ext v
    rw [mem_perm, ← mem_toAdditiveCode, ← mem_toAdditiveCode (C := D), ← he,
      TauCeti.AdditiveCode.mem_reindex]

/-- Two assembled `H_z`-codes are permutation equivalent if and only if a single permutation
simultaneously carries the binary and ternary components onto one another. -/
theorem isPermutationEquivalent_assemble_iff {C₁ D₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {C₂ D₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} :
    (assemble (z := z) C₁ C₂).IsPermutationEquivalent (assemble D₁ D₂) ↔
      ∃ σ : Equiv.Perm (Fin n), permLinearCode σ C₁ = D₁ ∧ permLinearCode σ C₂ = D₂ := by
  simp only [isPermutationEquivalent_iff, perm_assemble, assemble_inj]

/-- Reflexivity of `HzCode.IsPermutationEquivalent`. -/
@[refl] theorem IsPermutationEquivalent.refl (C : HzCode z n) : C.IsPermutationEquivalent C :=
  ⟨1, perm_one C⟩

/-- Symmetry of `HzCode.IsPermutationEquivalent`. -/
@[symm] theorem IsPermutationEquivalent.symm {C D : HzCode z n}
    (h : C.IsPermutationEquivalent D) : D.IsPermutationEquivalent C := by
  obtain ⟨σ, rfl⟩ := h; exact ⟨σ⁻¹, perm_inv_perm σ C⟩

/-- Transitivity of `HzCode.IsPermutationEquivalent`. -/
@[trans] theorem IsPermutationEquivalent.trans {C D E : HzCode z n}
    (h₁ : C.IsPermutationEquivalent D) (h₂ : D.IsPermutationEquivalent E) :
    C.IsPermutationEquivalent E := by
  obtain ⟨σ, rfl⟩ := h₁; obtain ⟨τ, rfl⟩ := h₂; exact ⟨τ * σ, perm_mul τ σ C⟩

/-- Permutation-equivalent `H_z`-codes have the same cardinality. -/
theorem IsPermutationEquivalent.natCard_eq {C D : HzCode z n}
    (h : C.IsPermutationEquivalent D) : Nat.card C = Nat.card D := by
  obtain ⟨σ, rfl⟩ := h; exact (natCard_perm σ C).symm

end Permutations

end HzCode

/-! ### Part 3: Section 3 Examples -/

section Examples

/-- The length-`2` repetition code `R₂ = {00, aa, bb, cc, dd, ee}` over `H₂₃`. -/
@[expose] def example1Code : HzCode .h23 2 :=
  assemble (Submodule.span (ZMod 2) {![1, 1]}) (Submodule.span (ZMod 3) {![1, 1]})

private lemma mem_span_rep {F : Type*} [Ring F] {u : Fin 2 → F} :
    u ∈ Submodule.span F {![1, 1]} ↔ u 0 = u 1 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨_, hk⟩ ↦ by simpa using (congrFun hk 0).symm.trans (congrFun hk 1),
    fun h ↦ ⟨u 0, by ext i; fin_cases i <;> simp [h]⟩⟩

private lemma mem_example1Code_iff_eq (x : Fin 2 → H23) : x ∈ example1Code ↔ x 0 = x 1 := by
  simp only [example1Code, mem_assemble, mem_span_rep, OrderSixRing.ext_iff]

/-- Exact 6-codeword membership characterization of `example1Code`:
`{00, aa, bb, cc, dd, ee}`. -/
theorem mem_example1Code_iff (x : Fin 2 → H23) :
    x ∈ example1Code ↔
      x = ![0, 0] ∨ x = ![a, a] ∨ x = ![b, b] ∨
        x = ![c, c] ∨ x = ![d, d] ∨ x = ![e, e] := by
  rw [mem_example1Code_iff_eq]; constructor
  · intro h
    have mk (r : H23) (hr : x 0 = r) : x = ![r, r] :=
      funext fun i ↦ by fin_cases i <;> simp [hr, ← h]
    rcases orderSixRing_eq_cases (x 0) with h0 | h0 | h0 | h0 | h0 | h0 <;> simp [mk _ h0]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- `example1Code` has cardinality `6`. -/
theorem natCard_example1Code : Nat.card example1Code = 6 := by
  have heq : example1Code ≃ H23 :=
    ⟨fun x ↦ x.1 0, fun r ↦ ⟨![r, r], (mem_example1Code_iff_eq ![r, r]).mpr rfl⟩,
     fun x ↦ Subtype.ext <| funext fun i ↦ by
       fin_cases i <;> simp [((mem_example1Code_iff_eq x.1).mp x.2).symm], fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, natCard_orderSixRing]

/-- `example1Code` is symplectic self-orthogonal. -/
theorem example1Code_isSymplecticSelfOrthogonal :
    HzCode.IsSymplecticSelfOrthogonal (m := 1) example1Code := by
  rw [HzCode.isSymplecticSelfOrthogonal_iff]; intro x hx y hy
  have hx0 : x 0 = x 1 := (mem_example1Code_iff_eq x).mp hx
  have hy0 : y 0 = y 1 := (mem_example1Code_iff_eq y).mp hy
  rw [symplecticDot_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    sympLeft_apply, sympRight_apply]
  change x 0 * y 1 - x 1 * y 0 = 0
  rw [← hx0, ← hy0, mul_comm (x 0) (y 0), sub_self]

/-- `example1Code` is symplectic-QSD. -/
theorem example1Code_isSymplecticQSD :
    HzCode.IsSymplecticQSD (m := 1) example1Code :=
  ⟨example1Code_isSymplecticSelfOrthogonal, by simpa using natCard_example1Code⟩

/-- The symplectic dual of `example1Code` equals `assemble (span {![1, 1]}) ⊤`. -/
theorem example1Code_symplecticDual_eq :
    HzCode.symplecticDual (m := 1) example1Code =
      assemble (Submodule.span (ZMod 2) {![1, 1]}) ⊤ := by
  ext y; rw [HzCode.mem_symplecticDual, mem_assemble, mem_span_rep]
  simp only [Submodule.mem_top, and_true]; constructor
  · intro hy
    have ha := hy ![a, a] ((mem_example1Code_iff_eq ![a, a]).mpr rfl)
    rw [symplecticDot_h23_eq_zero_iff, symplecticDot_def] at ha
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      sympLeft_apply, sympRight_apply] at ha
    change (![a, a] 0).fst * (y 1).fst - (![a, a] 1).fst * (y 0).fst = 0 at ha
    simp only [Matrix.cons_val_zero, fst_a, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at ha
    rw [sub_eq_zero] at ha; exact ha.symm
  · intro hy x hx
    have hx0 : (x 0).fst = (x 1).fst :=
      congrArg OrderSixRing.fst ((mem_example1Code_iff_eq x).mp hx)
    rw [symplecticDot_h23_eq_zero_iff, symplecticDot_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      sympLeft_apply, sympRight_apply]
    change (x 0).fst * (y 1).fst - (x 1).fst * (y 0).fst = 0
    rw [← hx0, ← hy, mul_comm ((x 0).fst) ((y 0).fst), sub_self]

/-- Explicit 18-codeword characterization of the symplectic dual of `example1Code`. -/
theorem mem_example1Code_symplecticDual_iff (x : Fin 2 → H23) :
    x ∈ HzCode.symplecticDual (m := 1) example1Code ↔
      x ∈ ({ ![0, 0], ![0, b], ![0, d], ![b, 0], ![b, b], ![b, d],
             ![d, 0], ![d, b], ![d, d], ![a, a], ![a, c], ![a, e],
             ![c, a], ![c, c], ![c, e], ![e, a], ![e, c], ![e, e] } :
            Set (Fin 2 → H23)) := by
  rw [example1Code_symplecticDual_eq, mem_assemble, mem_span_rep]
  simp only [Submodule.mem_top, and_true, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hx0 := orderSixRing_eq_cases (x 0)
    have hx1 := orderSixRing_eq_cases (x 1)
    have mk (r₀ r₁ : H23) (h₀ : x 0 = r₀) (h₁ : x 1 = r₁) : x = ![r₀, r₁] :=
      funext fun i ↦ by fin_cases i <;> simp [h₀, h₁]
    rcases hx0 with h0 | h0 | h0 | h0 | h0 | h0 <;>
      rcases hx1 with h1 | h1 | h1 | h1 | h1 | h1
    all_goals
      first
      | (rw [h0, h1] at h; simp at h; done)
      | (have hx := mk _ _ h0 h1; simp [hx])
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- The symplectic dual of `example1Code` has cardinality `18`. -/
theorem natCard_example1Code_symplecticDual :
    Nat.card (HzCode.symplecticDual (m := 1) example1Code) = 18 := by
  rw [example1Code_symplecticDual_eq, natCard_assemble]
  have h1 : Nat.card (Submodule.span (ZMod 2) ({![1, 1]} : Set (Fin 2 → ZMod 2))) = 2 := by
    have e1 : Submodule.span (ZMod 2) ({![1, 1]} : Set (Fin 2 → ZMod 2)) ≃ ZMod 2 :=
      ⟨fun u ↦ u.1 0, fun k ↦ ⟨![k, k], mem_span_rep.mpr rfl⟩,
       fun u ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [(mem_span_rep.mp u.2).symm],
       fun _ ↦ rfl⟩
    rw [Nat.card_congr e1, Nat.card_zmod]
  have h2 : Nat.card (⊤ : TauCeti.LinearCode (ZMod 3) (Fin 2)) = 9 := by
    rw [Nat.card_congr (Submodule.topEquiv (R := ZMod 3) (M := Fin 2 → ZMod 3)).toEquiv,
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  rw [h1, h2]

/-- `example1Code` is strictly contained in its symplectic dual. -/
theorem example1Code_lt_symplecticDual :
    example1Code < HzCode.symplecticDual (m := 1) example1Code := by
  refine lt_of_le_of_ne example1Code_isSymplecticSelfOrthogonal ?_
  intro h; have hcard := congrArg (fun C : HzCode .h23 2 ↦ Nat.card C) h
  rw [natCard_example1Code, natCard_example1Code_symplecticDual] at hcard; omega

/-- `example1Code` is not symplectic self-dual. -/
theorem example1Code_not_isSymplecticSelfDual :
    ¬ HzCode.IsSymplecticSelfDual (m := 1) example1Code := by
  rw [HzCode.isSymplecticSelfDual_iff]; exact example1Code_lt_symplecticDual.ne

/-- The length-`4` `H₂₃`-code supported on the first two coordinates (`(x₀, x₁, 0, 0)`). -/
@[expose] def example2Code : HzCode .h23 4 :=
  assemble (Submodule.span (ZMod 2) {![1, 0, 0, 0], ![0, 1, 0, 0]})
    (Submodule.span (ZMod 3) {![1, 0, 0, 0], ![0, 1, 0, 0]})

private lemma mem_span_firstTwo {F : Type*} [Ring F] {u : Fin 4 → F} :
    u ∈ Submodule.span F {![1, 0, 0, 0], ![0, 1, 0, 0]} ↔ u 2 = 0 ∧ u 3 = 0 := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, hab⟩ ↦ by subst hab; simp,
    fun ⟨hu2, hu3⟩ ↦ ⟨u 0, u 1, by ext i; fin_cases i <;> simp [hu2, hu3]⟩⟩

/-- Membership characterization of `example2Code`: `x ∈ example2Code ↔ x 2 = 0 ∧ x 3 = 0`. -/
theorem mem_example2Code_iff (x : Fin 4 → H23) : x ∈ example2Code ↔ x 2 = 0 ∧ x 3 = 0 := by
  simp only [example2Code, mem_assemble, mem_span_firstTwo, OrderSixRing.ext_iff,
    fst_zero, snd_zero]; tauto

/-- `example2Code` has cardinality `36`. -/
theorem natCard_example2Code : Nat.card example2Code = 36 := by
  have heq : example2Code ≃ H23 × H23 :=
    ⟨fun x ↦ (x.1 0, x.1 1),
     fun p ↦ ⟨![p.1, p.2, 0, 0], (mem_example2Code_iff ![p.1, p.2, 0, 0]).mpr ⟨rfl, rfl⟩⟩,
     fun x ↦ Subtype.ext <| funext fun i ↦ by
       have hx := (mem_example2Code_iff x.1).mp x.2; fin_cases i <;> simp [hx.1, hx.2],
     fun _ ↦ Prod.ext rfl rfl⟩
  rw [Nat.card_congr heq, Nat.card_prod, natCard_orderSixRing]

/-- `example2Code` is symplectic self-orthogonal. -/
theorem example2Code_isSymplecticSelfOrthogonal :
    HzCode.IsSymplecticSelfOrthogonal (m := 2) example2Code := by
  rw [HzCode.isSymplecticSelfOrthogonal_iff]; intro x hx y hy
  have hx0 := (mem_example2Code_iff x).mp hx; have hy0 := (mem_example2Code_iff y).mp hy
  rw [symplecticDot_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [sympLeft_apply, sympRight_apply]; fin_cases i <;> simp [hx0.1, hx0.2, hy0.1, hy0.2]

/-- `example2Code` is symplectic-QSD. -/
theorem example2Code_isSymplecticQSD :
    HzCode.IsSymplecticQSD (m := 2) example2Code :=
  ⟨example2Code_isSymplecticSelfOrthogonal, by simpa using natCard_example2Code⟩

/-- `example2Code` is not Euclidean self-orthogonal, witnessed by `![a, 0, 0, 0]`. -/
theorem example2Code_not_euclideanSelfOrthogonal :
    ∃ x ∈ example2Code, ∃ y ∈ example2Code, x ⬝ᵥ y ≠ 0 := by
  let x : Fin 4 → H23 := ![a, 0, 0, 0]
  have hx : x ∈ example2Code := (mem_example2Code_iff x).mpr ⟨rfl, rfl⟩
  refine ⟨x, hx, x, hx, ?_⟩
  have hdot : x ⬝ᵥ x = a := by rw [dotProduct, Fin.sum_univ_four]; simp [x, add_zero]
  rw [hdot]; exact zero_ne_a.symm

end Examples

end Papers.arxiv_2508_16344

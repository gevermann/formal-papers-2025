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

public import Papers.arxiv_2508_16344.OrderSixRings
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.LinearAlgebra.Span.Defs

/-!
# `H_z`-Linear Codes and Canonical Component Decomposition

This module formalizes linear codes over `OrderSixRing z` (`HzCode z n`), their complete lattice
and `TauCeti.AdditiveCode` equivalences, and the canonical binary-ternary component decomposition
`C = a C_a ⊕ b C_b` (`assemble`, `compA`, `compB`).

## Main declarations

- **`H_z`-linear codes and lattice structure**: `Papers.arxiv_2508_16344.HzCode`,
  `Papers.arxiv_2508_16344.HzCode.toAdditiveCode`, and
  `Papers.arxiv_2508_16344.HzCode.orderIsoAdditiveCode`.
- **Component decomposition and cardinality**: `Papers.arxiv_2508_16344.aVec`,
  `Papers.arxiv_2508_16344.bVec`, `Papers.arxiv_2508_16344.aCode`,
  `Papers.arxiv_2508_16344.bCode`, `Papers.arxiv_2508_16344.assemble`,
  `Papers.arxiv_2508_16344.compA`, `Papers.arxiv_2508_16344.compB`,
  `Papers.arxiv_2508_16344.assemble_compA_compB`,
  `Papers.arxiv_2508_16344.disjoint_aCode_bCode`,
  `Papers.arxiv_2508_16344.aCode_sup_bCode`,
  `Papers.arxiv_2508_16344.orderIsoProd`,
  `Papers.arxiv_2508_16344.natCard_assemble`, and
  `Papers.arxiv_2508_16344.natCard_hzCode_eq`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`),
  Section 3 (lines 267–276): `H_z`-codes and the canonical component decomposition
  `C = a C_a ⊕ b C_b`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16344

/-! ### Part 1: `H_z`-Linear Codes and Complete Lattice Structure -/

/-- A linear `H_z`-code of length `n`: an additive subgroup of `Fin n → OrderSixRing z` closed
under coordinatewise multiplication by scalars in `OrderSixRing z`. -/
structure HzCode (z : OrderSixKind) (n : ℕ) where
  /-- The underlying set of codewords. -/
  carrier : Set (Fin n → OrderSixRing z)
  /-- The zero codeword belongs to the code. -/
  zero_mem' : (0 : Fin n → OrderSixRing z) ∈ carrier
  /-- The code is closed under addition. -/
  add_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- The code is closed under negation. -/
  neg_mem' : ∀ {x}, x ∈ carrier → -x ∈ carrier
  /-- The code is closed under `OrderSixRing z`-scalar multiplication. -/
  smul_mem' : ∀ r : OrderSixRing z, ∀ {x}, x ∈ carrier → (fun i ↦ r * x i) ∈ carrier

namespace HzCode

section Lattice

variable {z : OrderSixKind} {n : ℕ}

/-- `SetLike` instance viewing `HzCode z n` as a set of length-`n` words over `OrderSixRing z`. -/
instance instSetLikeHzCode : SetLike (HzCode z n) (Fin n → OrderSixRing z) where
  coe C := C.carrier
  coe_injective C D h := by cases C; cases D; congr

/-- `AddSubgroupClass` instance for `HzCode z n`. -/
instance instAddSubgroupClassHzCode : AddSubgroupClass (HzCode z n) (Fin n → OrderSixRing z) where
  zero_mem C := C.zero_mem'
  add_mem {C} := C.add_mem'
  neg_mem {C} := C.neg_mem'

/-- Inclusion partial order on `HzCode z n`. -/
instance instPartialOrderHzCode : PartialOrder (HzCode z n) := .ofSetLike (HzCode z n)

/-- Extensionality for `HzCode z n`. -/
@[ext]
lemma ext {C D : HzCode z n} (h : ∀ x, x ∈ C ↔ x ∈ D) : C = D := SetLike.ext h

@[simp] lemma mem_mk (carrier : Set (Fin n → OrderSixRing z)) (h0 hadd hneg hsmul)
    (x : Fin n → OrderSixRing z) :
    x ∈ (⟨carrier, h0, hadd, hneg, hsmul⟩ : HzCode z n) ↔ x ∈ carrier := Iff.rfl
@[simp] lemma coe_mk (carrier : Set (Fin n → OrderSixRing z)) (h0 hadd hneg hsmul) :
    ((⟨carrier, h0, hadd, hneg, hsmul⟩ : HzCode z n) : Set (Fin n → OrderSixRing z)) =
      carrier := rfl

/-- Subcode order characterized by codeword inclusion. -/
lemma le_def {C D : HzCode z n} : C ≤ D ↔ ∀ x ∈ C, x ∈ D := Iff.rfl

/-- An `HzCode` is closed under multiplication by any scalar `r : OrderSixRing z`. -/
lemma smul_mem (C : HzCode z n) (r : OrderSixRing z) {x : Fin n → OrderSixRing z}
    (hx : x ∈ C) : (fun i ↦ r * x i) ∈ C := C.smul_mem' r hx

/-- The trivial zero code `{0}` in `HzCode z n`. -/
instance instBotHzCode : Bot (HzCode z n) where
  bot :=
    { carrier := {0}, zero_mem' := rfl
      add_mem' := fun hx hy ↦ by simp only [Set.mem_singleton_iff] at hx hy ⊢; simp [hx, hy]
      neg_mem' := fun hx ↦ by simp only [Set.mem_singleton_iff] at hx ⊢; simp [hx]
      smul_mem' := fun r {x} hx ↦ by
        simp only [Set.mem_singleton_iff] at hx ⊢; subst hx; ext i <;> simp }

@[simp] lemma mem_bot {x : Fin n → OrderSixRing z} : x ∈ (⊥ : HzCode z n) ↔ x = 0 := Iff.rfl

/-- The full ambient space code `⊤` in `HzCode z n`. -/
instance instTopHzCode : Top (HzCode z n) where
  top :=
    { carrier := Set.univ, zero_mem' := trivial, add_mem' := fun _ _ ↦ trivial
      neg_mem' := fun _ ↦ trivial, smul_mem' := fun _ {_} _ ↦ trivial }

@[simp] lemma mem_top (x : Fin n → OrderSixRing z) : x ∈ (⊤ : HzCode z n) := trivial

/-- Intersection `C ⊓ D` of two `HzCode`s. -/
instance instMinHzCode : Min (HzCode z n) where
  min C D :=
    { carrier := (C : Set _) ∩ (D : Set _), zero_mem' := ⟨C.zero_mem', D.zero_mem'⟩
      add_mem' := fun hx hy ↦ ⟨C.add_mem' hx.1 hy.1, D.add_mem' hx.2 hy.2⟩
      neg_mem' := fun hx ↦ ⟨C.neg_mem' hx.1, D.neg_mem' hx.2⟩
      smul_mem' := fun r {_} hx ↦ ⟨C.smul_mem' r hx.1, D.smul_mem' r hx.2⟩ }

@[simp] lemma mem_inf {C D : HzCode z n} {x : Fin n → OrderSixRing z} :
    x ∈ C ⊓ D ↔ x ∈ C ∧ x ∈ D := Iff.rfl

/-- Sum `C ⊔ D` of two `HzCode`s. -/
instance instMaxHzCode : Max (HzCode z n) where
  max C D :=
    { carrier := {w | ∃ x ∈ C, ∃ y ∈ D, x + y = w}
      zero_mem' := ⟨0, C.zero_mem', 0, D.zero_mem', zero_add 0⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
        exact ⟨x₁ + x₂, C.add_mem' hx₁ hx₂, y₁ + y₂, D.add_mem' hy₁ hy₂, add_add_add_comm ..⟩
      neg_mem' := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨-x, C.neg_mem' hx, -y, D.neg_mem' hy, (neg_add x y).symm⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨fun i ↦ r * x i, C.smul_mem' r hx, fun i ↦ r * y i, D.smul_mem' r hy,
          funext fun i ↦ (mul_add r (x i) (y i)).symm⟩ }

@[simp] lemma mem_sup {C D : HzCode z n} {w : Fin n → OrderSixRing z} :
    w ∈ C ⊔ D ↔ ∃ x ∈ C, ∃ y ∈ D, x + y = w := Iff.rfl

/-- Arbitrary intersection `sInf S` of a family of `HzCode`s. -/
instance instInfSetHzCode : InfSet (HzCode z n) where
  sInf S :=
    { carrier := ⋂ C ∈ S, (C : Set (Fin n → OrderSixRing z))
      zero_mem' := Set.mem_iInter₂.mpr fun C _ ↦ C.zero_mem'
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun C hC ↦
        C.add_mem' (Set.mem_iInter₂.mp hx C hC) (Set.mem_iInter₂.mp hy C hC)
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun C hC ↦
        C.neg_mem' (Set.mem_iInter₂.mp hx C hC)
      smul_mem' := fun r {_} hx ↦ Set.mem_iInter₂.mpr fun C hC ↦
        C.smul_mem' r (Set.mem_iInter₂.mp hx C hC) }

@[simp] lemma mem_sInf {S : Set (HzCode z n)} {x : Fin n → OrderSixRing z} :
    x ∈ sInf S ↔ ∀ C ∈ S, x ∈ C := Set.mem_iInter₂

/-- Arbitrary join `sSup S` of a family of `HzCode`s. -/
instance instSupSetHzCode : SupSet (HzCode z n) where
  sSup S :=
    { carrier := AddSubgroup.closure (⋃ C ∈ S, (C : Set (Fin n → OrderSixRing z)))
      zero_mem' := AddSubgroup.zero_mem _, add_mem' := AddSubgroup.add_mem _
      neg_mem' := AddSubgroup.neg_mem _
      smul_mem' := fun r {_} hx ↦ by
        let mulHom : (Fin n → OrderSixRing z) →+ (Fin n → OrderSixRing z) :=
          { toFun := fun w i ↦ r * w i
            map_zero' := by ext i <;> simp
            map_add' := fun u v ↦ by ext i <;> simp [mul_add] }
        have hmap : AddSubgroup.closure (⋃ C ∈ S, (C : Set (Fin n → OrderSixRing z))) ≤
            (AddSubgroup.closure (⋃ C ∈ S, (C : Set (Fin n → OrderSixRing z)))).comap
              mulHom := by
          rw [AddSubgroup.closure_le]
          rintro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨C, hCS, hyC⟩
          exact AddSubgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨C, hCS, C.smul_mem r hyC⟩)
        exact hmap hx }

@[simp] lemma mem_sSup {S : Set (HzCode z n)} {x : Fin n → OrderSixRing z} :
    x ∈ sSup S ↔ x ∈ AddSubgroup.closure (⋃ C ∈ S, (C : Set (Fin n → OrderSixRing z))) :=
  Iff.rfl

/-- Complete lattice structure on `HzCode z n`. -/
instance instCompleteLatticeHzCode : CompleteLattice (HzCode z n) where
  toPartialOrder := inferInstance; sup := max; inf := min
  le_sup_left C D x hx := ⟨x, hx, 0, D.zero_mem', add_zero x⟩
  le_sup_right C D y hy := ⟨0, C.zero_mem', y, hy, zero_add y⟩
  sup_le C D E hCE hDE _ := by rintro ⟨x, hx, y, hy, rfl⟩; exact E.add_mem' (hCE hx) (hDE hy)
  inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩; le_top _ _ _ := trivial
  bot_le C _ := by rintro rfl; exact C.zero_mem'
  isLUB_sSup S :=
    ⟨fun C hCS x hx ↦ AddSubgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨C, hCS, hx⟩),
     fun U hU x hx ↦ by
      let AU : AddSubgroup (Fin n → OrderSixRing z) :=
        { carrier := U.carrier, zero_mem' := U.zero_mem'
          add_mem' := U.add_mem', neg_mem' := U.neg_mem' }
      have hle : AddSubgroup.closure (⋃ C ∈ S, (C : Set (Fin n → OrderSixRing z))) ≤ AU := by
        rw [AddSubgroup.closure_le]
        intro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨C, hCS, hyC⟩; exact hU hCS hyC
      exact hle hx⟩
  isGLB_sInf S :=
    ⟨fun C hCS _ hx ↦ mem_sInf.mp hx C hCS, fun _ hL _ hx ↦ mem_sInf.mpr fun C hCS ↦ hL hCS hx⟩

end Lattice

section Additive

variable {z : OrderSixKind} {n : ℕ}

private lemma three_nsmul_zmodTwo : ∀ x : ZMod 2, (3 : ℕ) • x = x := by decide
private lemma three_nsmul_zmodThree : ∀ x : ZMod 3, (3 : ℕ) • x = 0 := by decide
private lemma four_nsmul_zmodTwo : ∀ x : ZMod 2, (4 : ℕ) • x = 0 := by decide
private lemma four_nsmul_zmodThree : ∀ x : ZMod 3, (4 : ℕ) • x = x := by decide
private lemma two_nsmul_zmodTwo : ∀ x : ZMod 2, (2 : ℕ) • x = 0 := by decide
private lemma two_mul_zmodThree : ∀ x : ZMod 3, (2 : ZMod 3) * x = (2 : ℕ) • x := by decide

private lemma zmodTwo_eq_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmodThree_eq_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private lemma exists_nsmul_eq_mul (r : OrderSixRing z) :
    ∃ k : ℕ, ∀ x : OrderSixRing z, r * x = k • x := by
  cases z
  · rcases zmodTwo_eq_cases r.fst with h0 | h1
    · exact ⟨0, fun x ↦ by ext <;> simp [h0]⟩
    · exact ⟨3, fun x ↦ OrderSixRing.ext
        (by rw [fst_mul_h23, h1, one_mul, fst_nsmul, three_nsmul_zmodTwo])
        (by rw [snd_mul_h23, snd_nsmul, three_nsmul_zmodThree])⟩
  · rcases zmodThree_eq_cases r.snd with h0 | h1 | h2
    · exact ⟨0, fun x ↦ by ext <;> simp [h0]⟩
    · exact ⟨4, fun x ↦ OrderSixRing.ext
        (by rw [fst_mul_h32, fst_nsmul, four_nsmul_zmodTwo])
        (by rw [snd_mul_h32, h1, one_mul, snd_nsmul, four_nsmul_zmodThree])⟩
    · exact ⟨2, fun x ↦ OrderSixRing.ext
        (by rw [fst_mul_h32, fst_nsmul, two_nsmul_zmodTwo])
        (by rw [snd_mul_h32, h2, snd_nsmul, two_mul_zmodThree])⟩

/-- Forgetting scalar closure turns an `HzCode z n` into a `TauCeti.AdditiveCode`. -/
@[expose] def toAdditiveCode (C : HzCode z n) : TauCeti.AdditiveCode (OrderSixRing z) (Fin n) where
  carrier := C.carrier; zero_mem' := C.zero_mem'; add_mem' := C.add_mem'; neg_mem' := C.neg_mem'

@[simp] lemma mem_toAdditiveCode {C : HzCode z n} {x : Fin n → OrderSixRing z} :
    x ∈ C.toAdditiveCode ↔ x ∈ C := Iff.rfl

/-- Every additive subgroup of `Fin n → OrderSixRing z` is automatically closed under scalar
multiplication by `OrderSixRing z`, yielding an order isomorphism
`HzCode z n ≃o TauCeti.AdditiveCode (OrderSixRing z) (Fin n)`. -/
@[expose] def orderIsoAdditiveCode :
    HzCode z n ≃o TauCeti.AdditiveCode (OrderSixRing z) (Fin n) where
  toFun := toAdditiveCode
  invFun A :=
    { carrier := A.carrier, zero_mem' := A.zero_mem', add_mem' := A.add_mem'
      neg_mem' := A.neg_mem'
      smul_mem' := fun r {x} hx ↦ by
        obtain ⟨k, hk⟩ := exists_nsmul_eq_mul r
        have hkx : (fun i ↦ r * x i) = k • x :=
          funext fun i ↦ (hk (x i)).trans (Pi.smul_apply k x i).symm
        rw [hkx]; exact A.nsmul_mem hx k }
  left_inv C := by ext; rfl
  right_inv A := by ext; rfl
  map_rel_iff' := Iff.rfl

@[simp] lemma orderIsoAdditiveCode_apply (C : HzCode z n) :
    orderIsoAdditiveCode C = C.toAdditiveCode := rfl
@[simp] lemma mem_orderIsoAdditiveCode_symm {A : TauCeti.AdditiveCode (OrderSixRing z) (Fin n)}
    {x : Fin n → OrderSixRing z} :
    x ∈ orderIsoAdditiveCode.symm A ↔ x ∈ A := Iff.rfl

/-- `toAdditiveCode` preserves codeword cardinality. -/
lemma natCard_toAdditiveCode (C : HzCode z n) : Nat.card C.toAdditiveCode = Nat.card C := rfl

end Additive

end HzCode

/-! ### Part 2: Binary-Ternary Component Decomposition `C = a C_a ⊕ b C_b` -/

section ComponentDecomposition

variable {z : OrderSixKind} {n : ℕ}

/-- Embeds a binary vector `u : Fin n → ZMod 2` into `Fin n → OrderSixRing z` via `J_a`. -/
@[expose] def aVec {z : OrderSixKind} {n : ℕ} (u : Fin n → ZMod 2) : Fin n → OrderSixRing z :=
  fun i ↦ ⟨u i, 0⟩

/-- Embeds a ternary vector `v : Fin n → ZMod 3` into `Fin n → OrderSixRing z` via `J_b`. -/
@[expose] def bVec {z : OrderSixKind} {n : ℕ} (v : Fin n → ZMod 3) : Fin n → OrderSixRing z :=
  fun i ↦ ⟨0, v i⟩

@[simp] lemma aVec_apply (u : Fin n → ZMod 2) (i : Fin n) : aVec (z := z) u i = ⟨u i, 0⟩ := rfl
@[simp] lemma bVec_apply (v : Fin n → ZMod 3) (i : Fin n) : bVec (z := z) v i = ⟨0, v i⟩ := rfl
@[simp] lemma fst_aVec (u : Fin n → ZMod 2) (i : Fin n) : (aVec (z := z) u i).fst = u i := rfl
@[simp] lemma snd_aVec (u : Fin n → ZMod 2) (i : Fin n) : (aVec (z := z) u i).snd = 0 := rfl
@[simp] lemma fst_bVec (v : Fin n → ZMod 3) (i : Fin n) : (bVec (z := z) v i).fst = 0 := rfl
@[simp] lemma snd_bVec (v : Fin n → ZMod 3) (i : Fin n) : (bVec (z := z) v i).snd = v i := rfl
@[simp] lemma aVec_zero : aVec (z := z) (0 : Fin n → ZMod 2) = 0 := rfl
@[simp] lemma bVec_zero : bVec (z := z) (0 : Fin n → ZMod 3) = 0 := rfl
@[simp] lemma aVec_add (u₁ u₂ : Fin n → ZMod 2) :
    aVec (z := z) (u₁ + u₂) = aVec u₁ + aVec u₂ := rfl
@[simp] lemma bVec_add (v₁ v₂ : Fin n → ZMod 3) :
    bVec (z := z) (v₁ + v₂) = bVec v₁ + bVec v₂ := rfl
@[simp] lemma aVec_neg (u : Fin n → ZMod 2) : aVec (z := z) (-u) = -aVec u := by ext <;> simp
@[simp] lemma bVec_neg (v : Fin n → ZMod 3) : bVec (z := z) (-v) = -bVec v := by ext <;> simp
@[simp] lemma aVec_sub (u₁ u₂ : Fin n → ZMod 2) :
    aVec (z := z) (u₁ - u₂) = aVec u₁ - aVec u₂ := by ext <;> simp
@[simp] lemma bVec_sub (v₁ v₂ : Fin n → ZMod 3) :
    bVec (z := z) (v₁ - v₂) = bVec v₁ - bVec v₂ := by ext <;> simp

/-- Natural-number scalar multiplication commutes with `aVec`. -/
lemma aVec_nsmul (k : ℕ) (u : Fin n → ZMod 2) : aVec (z := z) (k • u) = k • aVec u := by
  ext i <;> simp

/-- Natural-number scalar multiplication commutes with `bVec`. -/
lemma bVec_nsmul (k : ℕ) (v : Fin n → ZMod 3) : bVec (z := z) (k • v) = k • bVec v := by
  ext i <;> simp

/-- `aVec` is injective. -/
lemma aVec_injective : Function.Injective (aVec (z := z) (n := n)) := fun _ _ h ↦ by
  ext i; exact congrArg (fun w ↦ (w i).fst) h

/-- `bVec` is injective. -/
lemma bVec_injective : Function.Injective (bVec (z := z) (n := n)) := fun _ _ h ↦ by
  ext i; exact congrArg (fun w ↦ (w i).snd) h

@[simp] lemma aVec_inj {u₁ u₂ : Fin n → ZMod 2} : aVec (z := z) u₁ = aVec u₂ ↔ u₁ = u₂ :=
  aVec_injective.eq_iff
@[simp] lemma bVec_inj {v₁ v₂ : Fin n → ZMod 3} : bVec (z := z) v₁ = bVec v₂ ↔ v₁ = v₂ :=
  bVec_injective.eq_iff

/-- Characterization of `aVec u + bVec v = x` in terms of coordinates of `x`. -/
lemma aVec_add_bVec_eq_iff {u : Fin n → ZMod 2} {v : Fin n → ZMod 3}
    {x : Fin n → OrderSixRing z} :
    aVec u + bVec v = x ↔ (fun i ↦ (x i).fst) = u ∧ (fun i ↦ (x i).snd) = v := by
  refine ⟨fun h ↦ by subst h; exact ⟨by ext; simp, by ext; simp⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  ext i <;> simp [← hu, ← hv]

/-- Reconstructs `x` from its `J_a` and `J_b` coordinate projections. -/
lemma aVec_add_bVec_fst_snd (x : Fin n → OrderSixRing z) :
    aVec (fun i ↦ (x i).fst) + bVec (fun i ↦ (x i).snd) = x := by ext i <;> simp

private lemma three_nsmul_eq_aVec (x : Fin n → OrderSixRing z) :
    (3 : ℕ) • x = aVec (fun i ↦ (x i).fst) := by
  ext i <;> [exact HzCode.three_nsmul_zmodTwo _; exact HzCode.three_nsmul_zmodThree _]

private lemma four_nsmul_eq_bVec (x : Fin n → OrderSixRing z) :
    (4 : ℕ) • x = bVec (fun i ↦ (x i).snd) := by
  ext i <;> [exact HzCode.four_nsmul_zmodTwo _; exact HzCode.four_nsmul_zmodThree _]

/-- The `a`-summand `H_z`-code `a C₁` associated with a binary linear code `C₁`. -/
@[expose] def aCode (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)) : HzCode z n where
  carrier := {x | (fun i ↦ (x i).fst) ∈ C₁ ∧ ∀ i, (x i).snd = 0}
  zero_mem' := ⟨C₁.zero_mem, fun _ ↦ rfl⟩
  add_mem' := fun hx hy ↦ ⟨C₁.add_mem hx.1 hy.1, fun i ↦ by simp [hx.2 i, hy.2 i]⟩
  neg_mem' := fun hx ↦ ⟨C₁.neg_mem hx.1, fun i ↦ by simp [hx.2 i]⟩
  smul_mem' := fun r {x} hx ↦ by
    cases z
    · exact ⟨by simpa [Pi.smul_def] using C₁.smul_mem r.fst hx.1, fun _ ↦ rfl⟩
    · exact ⟨by convert C₁.zero_mem, fun i ↦ by simp [hx.2 i]⟩

/-- The `b`-summand `H_z`-code `b C₂` associated with a ternary linear code `C₂`. -/
@[expose] def bCode (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) : HzCode z n where
  carrier := {x | (∀ i, (x i).fst = 0) ∧ (fun i ↦ (x i).snd) ∈ C₂}
  zero_mem' := ⟨fun _ ↦ rfl, C₂.zero_mem⟩
  add_mem' := fun hx hy ↦ ⟨fun i ↦ by simp [hx.1 i, hy.1 i], C₂.add_mem hx.2 hy.2⟩
  neg_mem' := fun hx ↦ ⟨fun i ↦ by simp [hx.1 i], C₂.neg_mem hx.2⟩
  smul_mem' := fun r {x} hx ↦ by
    cases z
    · exact ⟨fun i ↦ by simp [hx.1 i], by convert C₂.zero_mem⟩
    · exact ⟨fun _ ↦ rfl, by simpa [Pi.smul_def] using C₂.smul_mem r.snd hx.2⟩

@[simp] lemma mem_aCode {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)} {x : Fin n → OrderSixRing z} :
    x ∈ aCode (z := z) C₁ ↔ (fun i ↦ (x i).fst) ∈ C₁ ∧ ∀ i, (x i).snd = 0 := Iff.rfl
@[simp] lemma mem_bCode {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} {x : Fin n → OrderSixRing z} :
    x ∈ bCode (z := z) C₂ ↔ (∀ i, (x i).fst = 0) ∧ (fun i ↦ (x i).snd) ∈ C₂ := Iff.rfl

/-- Membership of `aVec u` in `aCode C₁`. -/
lemma aVec_mem_aCode {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)} {u : Fin n → ZMod 2} :
    aVec (z := z) u ∈ aCode C₁ ↔ u ∈ C₁ := by simp

/-- Membership of `bVec v` in `bCode C₂`. -/
lemma bVec_mem_bCode {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} {v : Fin n → ZMod 3} :
    bVec (z := z) v ∈ bCode C₂ ↔ v ∈ C₂ := by simp

/-- Assembles a binary linear code `C₁` and a ternary linear code `C₂` into the `H_z`-code
`a C₁ ⊕ b C₂`. -/
@[expose] def assemble (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) : HzCode z n where
  carrier := {x | (fun i ↦ (x i).fst) ∈ C₁ ∧ (fun i ↦ (x i).snd) ∈ C₂}
  zero_mem' := ⟨C₁.zero_mem, C₂.zero_mem⟩
  add_mem' := fun hx hy ↦ ⟨C₁.add_mem hx.1 hy.1, C₂.add_mem hx.2 hy.2⟩
  neg_mem' := fun hx ↦ ⟨C₁.neg_mem hx.1, C₂.neg_mem hx.2⟩
  smul_mem' := fun r {x} hx ↦ by
    cases z
    · exact ⟨by simpa [Pi.smul_def] using C₁.smul_mem r.fst hx.1, by convert C₂.zero_mem⟩
    · exact ⟨by convert C₁.zero_mem, by simpa [Pi.smul_def] using C₂.smul_mem r.snd hx.2⟩

/-- The binary component `C_a` of an `H_z`-code `C`. -/
@[expose] def compA (C : HzCode z n) : TauCeti.LinearCode (ZMod 2) (Fin n) where
  carrier := {u | aVec (z := z) u ∈ C}
  zero_mem' := by change aVec (0 : Fin n → ZMod 2) ∈ C; rw [aVec_zero]; exact zero_mem C
  add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
    change aVec (u₁ + u₂) ∈ C; rw [aVec_add]; exact add_mem hu₁ hu₂
  smul_mem' := fun k {u} hu ↦ by
    change aVec (k • u) ∈ C
    have hk : k • u = k.val • u := by
      ext i; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hk, aVec_nsmul]; exact nsmul_mem hu k.val

/-- The ternary component `C_b` of an `H_z`-code `C`. -/
@[expose] def compB (C : HzCode z n) : TauCeti.LinearCode (ZMod 3) (Fin n) where
  carrier := {v | bVec (z := z) v ∈ C}
  zero_mem' := by change bVec (0 : Fin n → ZMod 3) ∈ C; rw [bVec_zero]; exact zero_mem C
  add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
    change bVec (v₁ + v₂) ∈ C; rw [bVec_add]; exact add_mem hv₁ hv₂
  smul_mem' := fun k {v} hv ↦ by
    change bVec (k • v) ∈ C
    have hk : k • v = k.val • v := by
      ext i; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hk, bVec_nsmul]; exact nsmul_mem hv k.val

@[simp] lemma mem_assemble {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} {x : Fin n → OrderSixRing z} :
    x ∈ assemble (z := z) C₁ C₂ ↔
      (fun i ↦ (x i).fst) ∈ C₁ ∧ (fun i ↦ (x i).snd) ∈ C₂ := Iff.rfl
@[simp] lemma mem_compA {C : HzCode z n} {u : Fin n → ZMod 2} :
    u ∈ compA C ↔ aVec (z := z) u ∈ C := Iff.rfl
@[simp] lemma mem_compB {C : HzCode z n} {v : Fin n → ZMod 3} :
    v ∈ compB C ↔ bVec (z := z) v ∈ C := Iff.rfl

/-- Membership in `compA C` is equivalent to appearing as the `fst`-projection of a codeword in
`C`. -/
lemma mem_compA_iff_exists {C : HzCode z n} {u : Fin n → ZMod 2} :
    u ∈ compA C ↔ ∃ x ∈ C, (fun i ↦ (x i).fst) = u := by
  refine ⟨fun hu ↦ ⟨aVec u, hu, rfl⟩, fun ⟨x, hx, hxu⟩ ↦ ?_⟩
  rw [← hxu, mem_compA, ← three_nsmul_eq_aVec]; exact nsmul_mem hx 3

/-- Membership in `compB C` is equivalent to appearing as the `snd`-projection of a codeword in
`C`. -/
lemma mem_compB_iff_exists {C : HzCode z n} {v : Fin n → ZMod 3} :
    v ∈ compB C ↔ ∃ x ∈ C, (fun i ↦ (x i).snd) = v := by
  refine ⟨fun hv ↦ ⟨bVec v, hv, rfl⟩, fun ⟨x, hx, hxv⟩ ↦ ?_⟩
  rw [← hxv, mem_compB, ← four_nsmul_eq_bVec]; exact nsmul_mem hx 4

@[simp] lemma compA_assemble (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    compA (assemble (z := z) C₁ C₂) = C₁ := by
  ext u; rw [mem_compA, mem_assemble]; exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, C₂.zero_mem⟩⟩

@[simp] lemma compB_assemble (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    compB (assemble (z := z) C₁ C₂) = C₂ := by
  ext v; rw [mem_compB, mem_assemble]; exact ⟨fun h ↦ h.2, fun hv ↦ ⟨C₁.zero_mem, hv⟩⟩

/-- Every `H_z`-code decomposes canonically as `assemble C.compA C.compB`. -/
@[simp]
theorem assemble_compA_compB (C : HzCode z n) : assemble (compA C) (compB C) = C := by
  ext x
  rw [mem_assemble, mem_compA, mem_compB]
  constructor
  · rintro ⟨hx₁, hx₂⟩; rw [← aVec_add_bVec_fst_snd x]; exact add_mem hx₁ hx₂
  · intro hx; rw [← three_nsmul_eq_aVec, ← four_nsmul_eq_bVec]
    exact ⟨nsmul_mem hx 3, nsmul_mem hx 4⟩

/-- Expresses `aCode C₁` as `assemble C₁ ⊥`. -/
lemma aCode_eq_assemble (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    aCode (z := z) C₁ = assemble C₁ ⊥ := by ext x; simp [funext_iff]

/-- Expresses `bCode C₂` as `assemble ⊥ C₂`. -/
lemma bCode_eq_assemble (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    bCode (z := z) C₂ = assemble ⊥ C₂ := by ext x; simp [funext_iff]

/-- The `a`-summand and `b`-summand codes are disjoint for every pair of component codes. -/
theorem disjoint_aCode_bCode (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    Disjoint (aCode (z := z) C₁) (bCode (z := z) C₂) := by
  rw [disjoint_iff, HzCode.ext_iff]; intro x
  simp only [HzCode.mem_inf, mem_aCode, mem_bCode, HzCode.mem_bot]
  exact ⟨fun ⟨⟨_, hsnd⟩, ⟨hfst, _⟩⟩ ↦ funext fun i ↦ OrderSixRing.ext (hfst i) (hsnd i),
    fun h ↦ by subst h; exact ⟨⟨C₁.zero_mem, fun _ ↦ rfl⟩, ⟨fun _ ↦ rfl, C₂.zero_mem⟩⟩⟩

/-- `assemble C₁ C₂` equals the lattice join `aCode C₁ ⊔ bCode C₂`. -/
theorem assemble_eq_aCode_sup_bCode (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    assemble (z := z) C₁ C₂ = aCode C₁ ⊔ bCode C₂ := by
  ext w; rw [mem_assemble, HzCode.mem_sup]
  constructor
  · rintro ⟨hw₁, hw₂⟩
    exact ⟨aVec (fun i ↦ (w i).fst), ⟨hw₁, fun _ ↦ rfl⟩,
      bVec (fun i ↦ (w i).snd), ⟨fun _ ↦ rfl, hw₂⟩, aVec_add_bVec_fst_snd w⟩
  · rintro ⟨x, ⟨hx₁, hx₂⟩, y, ⟨hy₁, hy₂⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have hx' : (fun i ↦ ((x + y) i).fst) = fun i ↦ (x i).fst := by ext i; simp [hy₁ i]
      rw [hx']; exact hx₁
    · have hy' : (fun i ↦ ((x + y) i).snd) = fun i ↦ (y i).snd := by ext i; simp [hx₂ i]
      rw [hy']; exact hy₂

/-- Direct sum decomposition `C = a C_a ⊕ b C_b` in the lattice of `H_z`-codes. -/
theorem aCode_sup_bCode (C : HzCode z n) : aCode (compA C) ⊔ bCode (compB C) = C := by
  rw [← assemble_eq_aCode_sup_bCode, assemble_compA_compB C]

/-- Equality of assembled `H_z`-codes is equivalent to componentwise equality. -/
lemma assemble_inj {C₁ D₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {C₂ D₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} :
    assemble (z := z) C₁ C₂ = assemble D₁ D₂ ↔ C₁ = D₁ ∧ C₂ = D₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg compA h, by simpa using congrArg compB h⟩,
   fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

/-- `assemble` is injective in its pair of component codes. -/
theorem assemble_injective : Function.Injective2 (assemble (z := z) (n := n)) :=
  fun _ _ _ _ h ↦ assemble_inj.mp h

@[simp] lemma assemble_bot_bot : assemble (z := z) (n := n) ⊥ ⊥ = ⊥ := by
  ext x; simp [OrderSixRing.ext_iff, funext_iff, forall_and]
@[simp] lemma assemble_top_top : assemble (z := z) (n := n) ⊤ ⊤ = ⊤ := by ext x; simp
@[simp] lemma assemble_inf (C₁ D₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ D₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    assemble (z := z) (C₁ ⊓ D₁) (C₂ ⊓ D₂) = assemble C₁ C₂ ⊓ assemble D₁ D₂ := by
  ext x; simp only [mem_assemble, Submodule.mem_inf, HzCode.mem_inf]; tauto

@[simp] lemma assemble_sup (C₁ D₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ D₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    assemble (z := z) (C₁ ⊔ D₁) (C₂ ⊔ D₂) = assemble C₁ C₂ ⊔ assemble D₁ D₂ := by
  ext w; simp only [mem_assemble, Submodule.mem_sup, HzCode.mem_sup]
  constructor
  · rintro ⟨⟨u₁, hu₁, u₂, hu₂, hwu⟩, ⟨v₁, hv₁, v₂, hv₂, hwv⟩⟩
    exact ⟨aVec u₁ + bVec v₁, ⟨by simpa, by simpa⟩, aVec u₂ + bVec v₂, ⟨by simpa, by simpa⟩,
      funext fun i ↦ OrderSixRing.ext (by simpa using congrFun hwu i)
        (by simpa using congrFun hwv i)⟩
  · rintro ⟨x, ⟨hx₁, hx₂⟩, y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ⟨⟨_, hx₁, _, hy₁, rfl⟩, ⟨_, hx₂, _, hy₂, rfl⟩⟩

/-- Order characterization for `assemble`: `assemble C₁ C₂ ≤ assemble D₁ D₂ ↔ C₁ ≤ D₁ ∧ C₂ ≤ D₂`.
-/
lemma assemble_le_assemble_iff {C₁ D₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {C₂ D₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} :
    assemble (z := z) C₁ C₂ ≤ assemble D₁ D₂ ↔ C₁ ≤ D₁ ∧ C₂ ≤ D₂ := by
  constructor
  · intro h
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hmem := h (show aVec (z := z) u ∈ assemble C₁ C₂ from
        mem_assemble.mpr ⟨hu, C₂.zero_mem⟩)
      exact (mem_assemble.mp hmem).1
    · have hmem := h (show bVec (z := z) v ∈ assemble C₁ C₂ from
        mem_assemble.mpr ⟨C₁.zero_mem, hv⟩)
      exact (mem_assemble.mp hmem).2
  · rintro ⟨h₁, h₂⟩ x hx; rw [mem_assemble] at hx ⊢; exact ⟨h₁ hx.1, h₂ hx.2⟩

/-- Order isomorphism between pairs `(C₁, C₂)` of binary and ternary linear codes and
`H_z`-linear codes `HzCode z n`. -/
@[expose] def orderIsoProd (z : OrderSixKind) (n : ℕ) :
    (TauCeti.LinearCode (ZMod 2) (Fin n) × TauCeti.LinearCode (ZMod 3) (Fin n)) ≃o HzCode z n where
  toFun p := assemble p.1 p.2
  invFun C := (compA C, compB C)
  left_inv p := by ext <;> simp
  right_inv C := assemble_compA_compB C
  map_rel_iff' := assemble_le_assemble_iff

@[simp] lemma orderIsoProd_apply (z : OrderSixKind) (n : ℕ)
    (p : TauCeti.LinearCode (ZMod 2) (Fin n) × TauCeti.LinearCode (ZMod 3) (Fin n)) :
    orderIsoProd z n p = assemble p.1 p.2 := rfl
@[simp] lemma orderIsoProd_symm_apply (z : OrderSixKind) (n : ℕ) (C : HzCode z n) :
    (orderIsoProd z n).symm C = (compA C, compB C) := rfl

/-- The cardinality of `assemble C₁ C₂` is `Nat.card C₁ * Nat.card C₂`. -/
@[simp↓]
theorem natCard_assemble (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) :
    Nat.card (assemble (z := z) C₁ C₂) = Nat.card C₁ * Nat.card C₂ := by
  let e : assemble (z := z) C₁ C₂ ≃ C₁ × C₂ :=
    ⟨fun x ↦ (⟨fun i ↦ (x.1 i).fst, (mem_assemble.mp x.2).1⟩,
        ⟨fun i ↦ (x.1 i).snd, (mem_assemble.mp x.2).2⟩),
     fun p ↦ ⟨aVec p.1.1 + bVec p.2.1, by simp [p.1.2, p.2.2]⟩,
     fun x ↦ Subtype.ext (aVec_add_bVec_fst_snd x.1),
     fun _ ↦ Prod.ext (Subtype.ext (by ext; simp)) (Subtype.ext (by ext; simp))⟩
  rw [Nat.card_congr e, Nat.card_prod]

/-- The cardinality of any `H_z`-code `C` equals `Nat.card (compA C) * Nat.card (compB C)`. -/
theorem natCard_hzCode_eq (C : HzCode z n) :
    Nat.card C = Nat.card (compA C) * Nat.card (compB C) := by
  calc Nat.card C = Nat.card (assemble (compA C) (compB C)) := by rw [assemble_compA_compB]
    _ = Nat.card (compA C) * Nat.card (compB C) := natCard_assemble _ _

end ComponentDecomposition

end Papers.arxiv_2508_16344

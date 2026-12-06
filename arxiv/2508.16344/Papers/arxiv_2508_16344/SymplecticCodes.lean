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

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Symplectic Inner Product, Bilinear Form, and Symplectic Duality of Linear Codes

This module formalizes the coordinate-half splitting, the standard symplectic inner product over
non-unital and unital commutative rings, the associated nondegenerate alternating bilinear form, and
the basic lattice-theoretic notions of symplectic dual, symplectic self-orthogonal, symplectic
self-dual, and symplectic LCD linear codes of even length `2 * m`.

## Main declarations

- **Coordinate splitting and symplectic inner product**: `Papers.arxiv_2508_16344.sympLeft`,
  `Papers.arxiv_2508_16344.sympRight`, `Papers.arxiv_2508_16344.funext_symp`,
  `Papers.arxiv_2508_16344.symplecticDot`, `Papers.arxiv_2508_16344.symplecticDot_def`,
  `Papers.arxiv_2508_16344.symplecticDot_add_left`,
  `Papers.arxiv_2508_16344.symplecticDot_add_right`,
  `Papers.arxiv_2508_16344.symplecticDot_smul_left`,
  `Papers.arxiv_2508_16344.symplecticDot_smul_right`,
  `Papers.arxiv_2508_16344.symplecticDot_self`,
  `Papers.arxiv_2508_16344.symplecticDot_antisymm`,
  `Papers.arxiv_2508_16344.symplecticDot_map`,
  `Papers.arxiv_2508_16344.symplecticDot_zmodTwo`, and
  `Papers.arxiv_2508_16344.symplecticDot_eq_dotProduct_sub`.
- **Symplectic bilinear form and code predicates**: `Papers.arxiv_2508_16344.symplecticBilin`,
  `Papers.arxiv_2508_16344.isAlt_symplecticBilin`,
  `Papers.arxiv_2508_16344.isRefl_symplecticBilin`,
  `Papers.arxiv_2508_16344.nondegenerate_symplecticBilin`,
  `Papers.arxiv_2508_16344.symplecticDual`,
  `Papers.arxiv_2508_16344.symplecticDual_antitone`,
  `Papers.arxiv_2508_16344.le_symplecticDual_comm`,
  `Papers.arxiv_2508_16344.IsSymplecticSelfOrthogonal`,
  `Papers.arxiv_2508_16344.IsSymplecticSelfDual`, and
  `Papers.arxiv_2508_16344.IsSymplecticLCD`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`), Section 2
  (lines 118–165): symplectic inner products on binary and ternary vector spaces (`symplecticDot`,
  `symplecticDot_zmodTwo`, `symplecticDot_eq_dotProduct_sub`), symplectic duals
  (`symplecticDual`), and symplectic self-orthogonal, self-dual, and LCD codes
  (`IsSymplecticSelfOrthogonal`, `IsSymplecticSelfDual`, `IsSymplecticLCD`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16344

open LinearMap (BilinForm)
open Module Submodule

/-! ### Part 1: Coordinate Splitting and Symplectic Inner Product -/

section SympSplit

variable {m : ℕ} {R : Type*}

/-- The first `m` coordinates `v 0, ..., v (m - 1)` of a vector `v : Fin (2 * m) → R`. -/
@[expose] def sympLeft (v : Fin (2 * m) → R) : Fin m → R :=
  fun i ↦ v ⟨i.1, by omega⟩

/-- The last `m` coordinates `v m, ..., v (2 * m - 1)` of a vector `v : Fin (2 * m) → R`. -/
@[expose] def sympRight (v : Fin (2 * m) → R) : Fin m → R :=
  fun i ↦ v ⟨m + i.1, by omega⟩

/-- Definitional unfolding of `sympLeft`. -/
lemma sympLeft_def (v : Fin (2 * m) → R) :
    sympLeft v = fun i ↦ v ⟨i.1, by omega⟩ := rfl

/-- Definitional unfolding of `sympRight`. -/
lemma sympRight_def (v : Fin (2 * m) → R) :
    sympRight v = fun i ↦ v ⟨m + i.1, by omega⟩ := rfl

@[simp, grind =]
lemma sympLeft_apply (v : Fin (2 * m) → R) (i : Fin m) :
    sympLeft v i = v ⟨i.1, by omega⟩ := rfl

@[simp, grind =]
lemma sympRight_apply (v : Fin (2 * m) → R) (i : Fin m) :
    sympRight v i = v ⟨m + i.1, by omega⟩ := rfl

@[simp]
lemma sympLeft_zero [Zero R] : sympLeft (0 : Fin (2 * m) → R) = 0 := rfl

@[simp]
lemma sympRight_zero [Zero R] : sympRight (0 : Fin (2 * m) → R) = 0 := rfl

@[simp]
lemma sympLeft_add [Add R] (x y : Fin (2 * m) → R) :
    sympLeft (x + y) = sympLeft x + sympLeft y := rfl

@[simp]
lemma sympRight_add [Add R] (x y : Fin (2 * m) → R) :
    sympRight (x + y) = sympRight x + sympRight y := rfl

@[simp]
lemma sympLeft_neg [Neg R] (x : Fin (2 * m) → R) :
    sympLeft (-x) = -sympLeft x := rfl

@[simp]
lemma sympRight_neg [Neg R] (x : Fin (2 * m) → R) :
    sympRight (-x) = -sympRight x := rfl

@[simp]
lemma sympLeft_sub [Sub R] (x y : Fin (2 * m) → R) :
    sympLeft (x - y) = sympLeft x - sympLeft y := rfl

@[simp]
lemma sympRight_sub [Sub R] (x y : Fin (2 * m) → R) :
    sympRight (x - y) = sympRight x - sympRight y := rfl

@[simp]
lemma sympLeft_smul {α : Type*} [SMul α R] (c : α) (x : Fin (2 * m) → R) :
    sympLeft (c • x) = c • sympLeft x := rfl

@[simp]
lemma sympRight_smul {α : Type*} [SMul α R] (c : α) (x : Fin (2 * m) → R) :
    sympRight (c • x) = c • sympRight x := rfl

@[simp]
lemma sympLeft_comp {S : Type*} (f : R → S) (x : Fin (2 * m) → R) :
    sympLeft (f ∘ x) = f ∘ sympLeft x := rfl

@[simp]
lemma sympRight_comp {S : Type*} (f : R → S) (x : Fin (2 * m) → R) :
    sympRight (f ∘ x) = f ∘ sympRight x := rfl

/-- Two vectors of length `2 * m` are equal if and only if both their left and right `m`-halves
agree. -/
theorem funext_symp {x y : Fin (2 * m) → R} :
    x = y ↔ sympLeft x = sympLeft y ∧ sympRight x = sympRight y := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  funext j
  rcases lt_or_ge j.1 m with hj | hj
  · have h := congrFun hL ⟨j.1, hj⟩
    simpa [sympLeft_apply] using h
  · have h := congrFun hR ⟨j.1 - m, by omega⟩
    have hj_eq : (⟨m + (j.1 - m), by omega⟩ : Fin (2 * m)) = j := Fin.ext (Nat.add_sub_of_le hj)
    simpa [sympRight_apply, hj_eq] using h

end SympSplit

section SymplecticDot

/-- The standard symplectic inner product on `Fin (2 * m) → R` over a non-unital commutative
ring `R`: `∑ i, (sympLeft x i * sympRight y i - sympRight x i * sympLeft y i)`. -/
@[expose] def symplecticDot (m : ℕ) (R : Type*) [NonUnitalCommRing R] (x y : Fin (2 * m) → R) : R :=
  ∑ i : Fin m, (sympLeft x i * sympRight y i - sympRight x i * sympLeft y i)

/-- Definitional unfolding of `symplecticDot`. -/
lemma symplecticDot_def (m : ℕ) (R : Type*) [NonUnitalCommRing R] (x y : Fin (2 * m) → R) :
    symplecticDot m R x y =
      ∑ i : Fin m, (sympLeft x i * sympRight y i - sympRight x i * sympLeft y i) := rfl

section SymplecticDotProps

variable {m : ℕ} {R : Type*} [NonUnitalCommRing R]

@[simp]
lemma symplecticDot_zero_left (y : Fin (2 * m) → R) :
    symplecticDot m R 0 y = 0 := by
  simp [symplecticDot_def]

@[simp]
lemma symplecticDot_zero_right (x : Fin (2 * m) → R) :
    symplecticDot m R x 0 = 0 := by
  simp [symplecticDot_def]

/-- Left additivity of `symplecticDot`. -/
theorem symplecticDot_add_left (x₁ x₂ y : Fin (2 * m) → R) :
    symplecticDot m R (x₁ + x₂) y = symplecticDot m R x₁ y + symplecticDot m R x₂ y := by
  simp only [symplecticDot_def, sympLeft_add, sympRight_add, Pi.add_apply, add_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  abel

/-- Right additivity of `symplecticDot`. -/
theorem symplecticDot_add_right (x y₁ y₂ : Fin (2 * m) → R) :
    symplecticDot m R x (y₁ + y₂) = symplecticDot m R x y₁ + symplecticDot m R x y₂ := by
  simp only [symplecticDot_def, sympLeft_add, sympRight_add, Pi.add_apply, mul_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  abel

@[simp]
lemma symplecticDot_neg_left (x y : Fin (2 * m) → R) :
    symplecticDot m R (-x) y = -symplecticDot m R x y := by
  simp only [symplecticDot_def, sympLeft_neg, sympRight_neg, Pi.neg_apply, neg_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  abel

@[simp]
lemma symplecticDot_neg_right (x y : Fin (2 * m) → R) :
    symplecticDot m R x (-y) = -symplecticDot m R x y := by
  simp only [symplecticDot_def, sympLeft_neg, sympRight_neg, Pi.neg_apply, mul_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  abel

/-- Left subtraction rule for `symplecticDot`. -/
theorem symplecticDot_sub_left (x₁ x₂ y : Fin (2 * m) → R) :
    symplecticDot m R (x₁ - x₂) y = symplecticDot m R x₁ y - symplecticDot m R x₂ y := by
  rw [sub_eq_add_neg, symplecticDot_add_left, symplecticDot_neg_left, ← sub_eq_add_neg]

/-- Right subtraction rule for `symplecticDot`. -/
theorem symplecticDot_sub_right (x y₁ y₂ : Fin (2 * m) → R) :
    symplecticDot m R x (y₁ - y₂) = symplecticDot m R x y₁ - symplecticDot m R x y₂ := by
  rw [sub_eq_add_neg, symplecticDot_add_right, symplecticDot_neg_right, ← sub_eq_add_neg]

/-- Every vector is orthogonal to itself under `symplecticDot` over any non-unital commutative
ring. -/
@[simp]
theorem symplecticDot_self (x : Fin (2 * m) → R) : symplecticDot m R x x = 0 := by
  simp only [symplecticDot_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_comm (sympRight x i), sub_self]

/-- Antisymmetry of `symplecticDot` over any non-unital commutative ring. -/
theorem symplecticDot_antisymm (x y : Fin (2 * m) → R) :
    symplecticDot m R x y = -symplecticDot m R y x := by
  simp only [symplecticDot_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_sub, mul_comm (sympLeft x i), mul_comm (sympRight x i)]

/-- Non-unital ring homomorphisms commute with `symplecticDot`. -/
@[simp]
theorem symplecticDot_map {S : Type*} [NonUnitalCommRing S] (f : R →ₙ+* S)
    (x y : Fin (2 * m) → R) :
    symplecticDot m S (f ∘ x) (f ∘ y) = f (symplecticDot m R x y) := by
  simp only [symplecticDot_def, sympLeft_comp, sympRight_comp, Function.comp_apply, map_sum,
    map_sub, map_mul]

/-- Dot-product decomposition of `symplecticDot` over any non-unital commutative ring. -/
theorem symplecticDot_eq_dotProduct_sub (x y : Fin (2 * m) → R) :
    symplecticDot m R x y = sympLeft x ⬝ᵥ sympRight y - sympRight x ⬝ᵥ sympLeft y := by
  rw [symplecticDot_def, Finset.sum_sub_distrib]
  rfl

/-- Binary symplectic inner product in characteristic `2`:
`symplecticDot m (ZMod 2) x y = sympLeft x ⬝ᵥ sympRight y + sympRight x ⬝ᵥ sympLeft y`. -/
theorem symplecticDot_zmodTwo (x y : Fin (2 * m) → ZMod 2) :
    symplecticDot m (ZMod 2) x y = sympLeft x ⬝ᵥ sympRight y + sympRight x ⬝ᵥ sympLeft y := by
  rw [symplecticDot_eq_dotProduct_sub, sub_eq_add_neg]
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  rw [hneg]

end SymplecticDotProps

end SymplecticDot

section SymplecticDotCommRing

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Left scalar linearity of `symplecticDot` over a commutative ring. -/
theorem symplecticDot_smul_left (c : R) (x y : Fin (2 * m) → R) :
    symplecticDot m R (c • x) y = c * symplecticDot m R x y := by
  simp only [symplecticDot_def, sympLeft_smul, sympRight_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right scalar linearity of `symplecticDot` over a commutative ring. -/
theorem symplecticDot_smul_right (c : R) (x y : Fin (2 * m) → R) :
    symplecticDot m R x (c • y) = c * symplecticDot m R x y := by
  simp only [symplecticDot_def, sympLeft_smul, sympRight_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end SymplecticDotCommRing

/-! ### Part 2: Symplectic Bilinear Form, Duals, and Code Predicates -/

section SymplecticBilin

/-- The symplectic inner product on `Fin (2 * m) → R` packaged as a `LinearMap.BilinForm`. -/
@[expose] def symplecticBilin (m : ℕ) (R : Type*) [CommRing R] :
    BilinForm R (Fin (2 * m) → R) :=
  LinearMap.mk₂ R (symplecticDot m R)
    symplecticDot_add_left symplecticDot_smul_left
    symplecticDot_add_right symplecticDot_smul_right

/-- Definitional unfolding of `symplecticBilin`. -/
lemma symplecticBilin_def (m : ℕ) (R : Type*) [CommRing R] :
    symplecticBilin m R =
      LinearMap.mk₂ R (symplecticDot m R)
        symplecticDot_add_left symplecticDot_smul_left
        symplecticDot_add_right symplecticDot_smul_right := rfl

@[simp, grind =]
lemma symplecticBilin_apply {m : ℕ} {R : Type*} [CommRing R] (x y : Fin (2 * m) → R) :
    symplecticBilin m R x y = symplecticDot m R x y := rfl

/-- `symplecticBilin m R` is alternating over any commutative ring. -/
theorem isAlt_symplecticBilin (m : ℕ) (R : Type*) [CommRing R] :
    (symplecticBilin m R).IsAlt :=
  fun x ↦ symplecticDot_self x

/-- `symplecticBilin m R` is reflexive over any commutative ring. -/
theorem isRefl_symplecticBilin (m : ℕ) (R : Type*) [CommRing R] :
    (symplecticBilin m R).IsRefl :=
  (isAlt_symplecticBilin m R).isRefl

private lemma sympLeft_single_right {m : ℕ} {R : Type*} [Zero R] (j : Fin m) (r : R) :
    sympLeft (Pi.single (⟨m + j.1, by omega⟩ : Fin (2 * m)) r) = 0 := by
  ext i
  rw [sympLeft_apply, Pi.zero_apply, Pi.single_eq_of_ne]
  intro h
  have hval : i.1 = m + j.1 := congrArg Fin.val h
  omega

private lemma sympRight_single_right {m : ℕ} {R : Type*} [Zero R] (j : Fin m) (r : R) :
    sympRight (Pi.single (⟨m + j.1, by omega⟩ : Fin (2 * m)) r) = Pi.single j r := by
  ext i
  rw [sympRight_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne]
    intro h
    have hval : m + i.1 = m + j.1 := congrArg Fin.val h
    exact hij (Fin.ext (by omega))

private lemma sympLeft_single_left {m : ℕ} {R : Type*} [Zero R] (j : Fin m) (r : R) :
    sympLeft (Pi.single (⟨j.1, by omega⟩ : Fin (2 * m)) r) = Pi.single j r := by
  ext i
  rw [sympLeft_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne]
    intro h
    have hval : (i : ℕ) = (j : ℕ) := congrArg (Fin.val : Fin (2 * m) → ℕ) h
    exact hij (Fin.ext hval)

private lemma sympRight_single_left {m : ℕ} {R : Type*} [Zero R] (j : Fin m) (r : R) :
    sympRight (Pi.single (⟨j.1, by omega⟩ : Fin (2 * m)) r) = 0 := by
  ext i
  rw [sympRight_apply, Pi.zero_apply, Pi.single_eq_of_ne]
  intro h
  have hval : m + i.1 = j.1 := congrArg Fin.val h
  omega

/-- `symplecticBilin m R` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_symplecticBilin (m : ℕ) (R : Type*) [CommRing R] :
    (symplecticBilin m R).Nondegenerate := by
  have hleft : (symplecticBilin m R).SeparatingLeft := by
    intro x hx
    rw [funext_symp, sympLeft_zero, sympRight_zero]
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · have h := hx (Pi.single ⟨m + j.1, by omega⟩ (1 : R))
      rw [symplecticBilin_apply, symplecticDot_eq_dotProduct_sub, sympLeft_single_right,
        sympRight_single_right, dotProduct_zero, sub_zero, dotProduct_single_one] at h
      exact h
    · have h := hx (Pi.single ⟨j.1, by omega⟩ (1 : R))
      rw [symplecticBilin_apply, symplecticDot_eq_dotProduct_sub, sympLeft_single_left,
        sympRight_single_left, dotProduct_zero, zero_sub, dotProduct_single_one,
        neg_eq_zero] at h
      exact h
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (isRefl_symplecticBilin m R) x y (hy x)⟩

end SymplecticBilin

section SymplecticDual

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The symplectic dual of a linear code `C` of length `2 * m` over a commutative ring `R`:
the orthogonal complement of `C` with respect to `symplecticBilin m R`. -/
@[expose] def symplecticDual (C : TauCeti.LinearCode R (Fin (2 * m))) :
    TauCeti.LinearCode R (Fin (2 * m)) :=
  (symplecticBilin m R).orthogonal C

/-- Definitional unfolding of `symplecticDual`. -/
lemma symplecticDual_def (C : TauCeti.LinearCode R (Fin (2 * m))) :
    symplecticDual C = (symplecticBilin m R).orthogonal C := rfl

@[simp]
lemma mem_symplecticDual {C : TauCeti.LinearCode R (Fin (2 * m))} {y : Fin (2 * m) → R} :
    y ∈ symplecticDual C ↔ ∀ x ∈ C, symplecticDot m R x y = 0 := by
  simp only [symplecticDual_def, BilinForm.mem_orthogonal_iff, symplecticBilin_apply]

/-- Symplectic dual membership expressed with the tested vector on the left. -/
lemma mem_symplecticDual' {C : TauCeti.LinearCode R (Fin (2 * m))} {y : Fin (2 * m) → R} :
    y ∈ symplecticDual C ↔ ∀ x ∈ C, symplecticDot m R y x = 0 := by
  rw [mem_symplecticDual]
  exact forall₂_congr fun x _ ↦ by rw [symplecticDot_antisymm y x, neg_eq_zero]

@[simp high]
lemma mem_symplecticDual_span {s : Set (Fin (2 * m) → R)} {y : Fin (2 * m) → R} :
    y ∈ symplecticDual (Submodule.span R s) ↔ ∀ x ∈ s, symplecticDot m R x y = 0 := by
  simp only [symplecticDual_def, BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    symplecticBilin_apply]

@[simp]
lemma symplecticDual_bot :
    symplecticDual (⊥ : TauCeti.LinearCode R (Fin (2 * m))) = ⊤ := by
  simp [symplecticDual_def]

@[simp]
lemma symplecticDual_top :
    symplecticDual (⊤ : TauCeti.LinearCode R (Fin (2 * m))) = ⊥ := by
  simpa only [symplecticDual_def] using
    BilinForm.orthogonal_top_eq_bot (nondegenerate_symplecticBilin m R)

/-- Symplectic duality reverses submodule inclusion. -/
theorem symplecticDual_antitone :
    Antitone (symplecticDual (m := m) (R := R)) :=
  fun _ _ h ↦ BilinForm.orthogonal_le h

@[simp]
lemma symplecticDual_sup (C D : TauCeti.LinearCode R (Fin (2 * m))) :
    symplecticDual (C ⊔ D) = symplecticDual C ⊓ symplecticDual D := by
  simp only [symplecticDual_def, BilinForm.orthogonal]
  exact Submodule.orthogonalBilin_sup (B := symplecticBilin m R) C D

/-- Symplectic orthogonality between two linear codes is symmetric. -/
theorem le_symplecticDual_comm {C D : TauCeti.LinearCode R (Fin (2 * m))} :
    C ≤ symplecticDual D ↔ D ≤ symplecticDual C := by
  constructor <;> intro h x hx <;> rw [mem_symplecticDual] <;> intro y hy
  · exact (mem_symplecticDual'.mp (h hy)) x hx
  · exact (mem_symplecticDual'.mp (h hy)) x hx

/-- A linear code `C` is symplectic self-orthogonal when `C ≤ symplecticDual C`. -/
@[expose] def IsSymplecticSelfOrthogonal (C : TauCeti.LinearCode R (Fin (2 * m))) : Prop :=
  C ≤ symplecticDual C

/-- Definitional unfolding of `IsSymplecticSelfOrthogonal`. -/
lemma isSymplecticSelfOrthogonal_def (C : TauCeti.LinearCode R (Fin (2 * m))) :
    IsSymplecticSelfOrthogonal C = (C ≤ symplecticDual C) := rfl

/-- Pointwise characterization of `IsSymplecticSelfOrthogonal`. -/
theorem isSymplecticSelfOrthogonal_iff {C : TauCeti.LinearCode R (Fin (2 * m))} :
    IsSymplecticSelfOrthogonal C ↔ ∀ x ∈ C, ∀ y ∈ C, symplecticDot m R x y = 0 := by
  rw [isSymplecticSelfOrthogonal_def]
  exact ⟨fun h x hx y hy ↦ mem_symplecticDual.mp (h hy) x hx,
    fun h y hy ↦ mem_symplecticDual.mpr fun x hx ↦ h x hx y hy⟩

/-- Equivalence between `IsSymplecticSelfOrthogonal` and `BilinForm.IsIsotropic` for
`symplecticBilin m R`. -/
theorem isSymplecticSelfOrthogonal_iff_isIsotropic {C : TauCeti.LinearCode R (Fin (2 * m))} :
    IsSymplecticSelfOrthogonal C ↔
      PaperLib.LinearMap.BilinForm.IsIsotropic (symplecticBilin m R) C := by
  rw [isSymplecticSelfOrthogonal_def, symplecticDual_def,
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_le]

/-- A symplectic self-orthogonal code is contained in its symplectic dual. -/
lemma IsSymplecticSelfOrthogonal.le_symplecticDual {C : TauCeti.LinearCode R (Fin (2 * m))}
    (hC : IsSymplecticSelfOrthogonal C) : C ≤ symplecticDual C := hC

@[simp]
lemma isSymplecticSelfOrthogonal_bot :
    IsSymplecticSelfOrthogonal (⊥ : TauCeti.LinearCode R (Fin (2 * m))) := by
  rw [isSymplecticSelfOrthogonal_def]
  exact bot_le

/-- Symplectic self-orthogonality passes downward to subcodes. -/
theorem IsSymplecticSelfOrthogonal.mono {C D : TauCeti.LinearCode R (Fin (2 * m))}
    (hD : IsSymplecticSelfOrthogonal D) (hCD : C ≤ D) : IsSymplecticSelfOrthogonal C :=
  hCD.trans (hD.le_symplecticDual.trans (symplecticDual_antitone hCD))

/-- A linear code `C` is symplectic self-dual when `C = symplecticDual C`. -/
@[expose] def IsSymplecticSelfDual (C : TauCeti.LinearCode R (Fin (2 * m))) : Prop :=
  C = symplecticDual C

/-- Definitional unfolding of `IsSymplecticSelfDual`. -/
lemma isSymplecticSelfDual_def (C : TauCeti.LinearCode R (Fin (2 * m))) :
    IsSymplecticSelfDual C = (C = symplecticDual C) := rfl

/-- Characterization of `IsSymplecticSelfDual` as equality with the symplectic dual. -/
theorem isSymplecticSelfDual_iff {C : TauCeti.LinearCode R (Fin (2 * m))} :
    IsSymplecticSelfDual C ↔ C = symplecticDual C := Iff.rfl

/-- Equivalence between `IsSymplecticSelfDual` and `BilinForm.IsLagrangian` for
`symplecticBilin m R`. -/
theorem isSymplecticSelfDual_iff_isLagrangian {C : TauCeti.LinearCode R (Fin (2 * m))} :
    IsSymplecticSelfDual C ↔
      PaperLib.LinearMap.BilinForm.IsLagrangian (symplecticBilin m R) C := by
  rw [isSymplecticSelfDual_def, symplecticDual_def,
    PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq, eq_comm]

/-- Every symplectic self-dual code is symplectic self-orthogonal. -/
theorem IsSymplecticSelfDual.isSymplecticSelfOrthogonal {C : TauCeti.LinearCode R (Fin (2 * m))}
    (hC : IsSymplecticSelfDual C) : IsSymplecticSelfOrthogonal C :=
  (isSymplecticSelfDual_iff.mp hC).le

/-- The symplectic dual of a symplectic self-dual code equals the code itself. -/
theorem IsSymplecticSelfDual.symplecticDual_eq {C : TauCeti.LinearCode R (Fin (2 * m))}
    (hC : IsSymplecticSelfDual C) : symplecticDual C = C :=
  (isSymplecticSelfDual_iff.mp hC).symm

/-- A linear code `C` is symplectic LCD (linear code with complementary dual) when
`Disjoint C (symplecticDual C)`. -/
@[expose] def IsSymplecticLCD (C : TauCeti.LinearCode R (Fin (2 * m))) : Prop :=
  Disjoint C (symplecticDual C)

/-- Definitional unfolding of `IsSymplecticLCD`. -/
lemma isSymplecticLCD_def (C : TauCeti.LinearCode R (Fin (2 * m))) :
    IsSymplecticLCD C = Disjoint C (symplecticDual C) := rfl

/-- Intersection characterization of `IsSymplecticLCD`. -/
theorem isSymplecticLCD_iff_inf_eq_bot {C : TauCeti.LinearCode R (Fin (2 * m))} :
    IsSymplecticLCD C ↔ C ⊓ symplecticDual C = ⊥ :=
  disjoint_iff

/-- Elementwise characterization of `IsSymplecticLCD`. -/
theorem isSymplecticLCD_iff_forall {C : TauCeti.LinearCode R (Fin (2 * m))} :
    IsSymplecticLCD C ↔ ∀ x ∈ C, (∀ y ∈ C, symplecticDot m R x y = 0) → x = 0 := by
  rw [isSymplecticLCD_def, Submodule.disjoint_def]
  exact forall₂_congr fun x _ ↦ by rw [mem_symplecticDual']

@[simp]
lemma isSymplecticLCD_bot :
    IsSymplecticLCD (⊥ : TauCeti.LinearCode R (Fin (2 * m))) := by
  rw [isSymplecticLCD_def]
  exact disjoint_bot_left

@[simp]
lemma isSymplecticLCD_top :
    IsSymplecticLCD (⊤ : TauCeti.LinearCode R (Fin (2 * m))) := by
  rw [isSymplecticLCD_def, symplecticDual_top]
  exact disjoint_bot_right

/-- Any code that is both symplectic LCD and symplectic self-orthogonal is trivial. -/
theorem IsSymplecticLCD.eq_bot_of_isSymplecticSelfOrthogonal
    {C : TauCeti.LinearCode R (Fin (2 * m))} (hLCD : IsSymplecticLCD C)
    (hSO : IsSymplecticSelfOrthogonal C) : C = ⊥ := by
  have h : C ≤ C ⊓ symplecticDual C := le_inf le_rfl hSO.le_symplecticDual
  rwa [isSymplecticLCD_iff_inf_eq_bot.mp hLCD, le_bot_iff] at h

end SymplecticDual

end Papers.arxiv_2508_16344

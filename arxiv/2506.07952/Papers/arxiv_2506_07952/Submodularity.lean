module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Sublattice
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submodularity, Modularity, and DS Functions (`arXiv:2506.07952`)

Core lattice predicates, `TauCeti.IsSubmodular` bridge, algebraic closure laws, and `n ≤ 1`
degeneracies from George Orfanides, Tim Hoheisel, and Marwa El Halabi, *Discrete and Continuous
Difference of Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **Core predicates & API**: `Papers.arxiv_2506_07952.IsSubmodularOn`,
  `Papers.arxiv_2506_07952.IsStrictlySubmodularOn`,
  `Papers.arxiv_2506_07952.IsModularOn`,
  `Papers.arxiv_2506_07952.IsSupermodularOn`,
  `Papers.arxiv_2506_07952.IsStrictlySupermodularOn`,
  `Papers.arxiv_2506_07952.IsNormalizedOn`,
  `Papers.arxiv_2506_07952.IsDSOn`.
- **Sublattice bridge & closure laws**: `Papers.arxiv_2506_07952.isSublattice_pi`,
  `Papers.arxiv_2506_07952.isSubmodularOn_pi_iff_tauCeti`,
  `Papers.arxiv_2506_07952.isModularOn_iff_isSubmodularOn_and_isSupermodularOn`,
  `Papers.arxiv_2506_07952.isModularOn_const`,
  `Papers.arxiv_2506_07952.isSubmodularOn_const`,
  `Papers.arxiv_2506_07952.isNormalizedOn_sub_const`,
  `Papers.arxiv_2506_07952.isModularOn_of_subsingleton`,
  `Papers.arxiv_2506_07952.isStrictlySubmodularOn_of_subsingleton`.

## Source correspondence

- `preliminaries.tex`: lattice submodularity, strict submodularity,
  modularity, supermodularity, normalization, DS property, cone/restriction closure, and `n ≤ 1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section CoreDefs
variable {α : Type*}

/-- Submodularity on `S : Set α`: `F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y` for `x, y ∈ S`. -/
def IsSubmodularOn [Lattice α] (S : Set α) (F : α → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y

/-- Strict submodularity on `S`: strict inequality for incomparable `x, y ∈ S`. -/
def IsStrictlySubmodularOn [Lattice α] (S : Set α) (F : α → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x → F (x ⊔ y) + F (x ⊓ y) < F x + F y

/-- Modularity on `S : Set α`: `F (x ⊔ y) + F (x ⊓ y) = F x + F y` for `x, y ∈ S`. -/
def IsModularOn [Lattice α] (S : Set α) (F : α → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, F (x ⊔ y) + F (x ⊓ y) = F x + F y

/-- Supermodularity on `S : Set α`: `-F` is submodular on `S`. -/
def IsSupermodularOn [Lattice α] (S : Set α) (F : α → ℝ) : Prop := IsSubmodularOn S (-F)

/-- Strict supermodularity on `S : Set α`: `-F` is strictly submodular on `S`. -/
def IsStrictlySupermodularOn [Lattice α] (S : Set α) (F : α → ℝ) : Prop :=
  IsStrictlySubmodularOn S (-F)

/-- Normalization on `S : Set α`: `S` has a least element `xMin` with `F xMin = 0`. -/
def IsNormalizedOn [PartialOrder α] (S : Set α) (F : α → ℝ) : Prop :=
  ∃ xMin ∈ S, (∀ x ∈ S, xMin ≤ x) ∧ F xMin = 0

/-- DS function on `S`: `F = G - H` on `S` for normalized submodular `G, H` on `S`. -/
def IsDSOn [Lattice α] (S : Set α) (F : α → ℝ) : Prop :=
  ∃ G H : α → ℝ, IsNormalizedOn S G ∧ IsNormalizedOn S H ∧
    IsSubmodularOn S G ∧ IsSubmodularOn S H ∧ ∀ x ∈ S, F x = G x - H x

theorem isSubmodularOn_def [Lattice α] (S : Set α) (F : α → ℝ) :
    IsSubmodularOn S F = ∀ x ∈ S, ∀ y ∈ S, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y := rfl

@[simp, grind =] theorem isSubmodularOn_iff [Lattice α] (S : Set α) (F : α → ℝ) :
    IsSubmodularOn S F ↔ ∀ x ∈ S, ∀ y ∈ S, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y := Iff.rfl

theorem isStrictlySubmodularOn_def [Lattice α] (S : Set α) (F : α → ℝ) :
    IsStrictlySubmodularOn S F =
      ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x → F (x ⊔ y) + F (x ⊓ y) < F x + F y := rfl

@[simp, grind =] theorem isStrictlySubmodularOn_iff [Lattice α] (S : Set α) (F : α → ℝ) :
    IsStrictlySubmodularOn S F ↔
      ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x → F (x ⊔ y) + F (x ⊓ y) < F x + F y := Iff.rfl

theorem isModularOn_def [Lattice α] (S : Set α) (F : α → ℝ) :
    IsModularOn S F = ∀ x ∈ S, ∀ y ∈ S, F (x ⊔ y) + F (x ⊓ y) = F x + F y := rfl

@[simp, grind =] theorem isModularOn_iff [Lattice α] (S : Set α) (F : α → ℝ) :
    IsModularOn S F ↔ ∀ x ∈ S, ∀ y ∈ S, F (x ⊔ y) + F (x ⊓ y) = F x + F y := Iff.rfl

theorem isSupermodularOn_def [Lattice α] (S : Set α) (F : α → ℝ) :
    IsSupermodularOn S F = IsSubmodularOn S (-F) := rfl

@[simp, grind =] theorem isSupermodularOn_iff [Lattice α] (S : Set α) (F : α → ℝ) :
    IsSupermodularOn S F ↔ ∀ x ∈ S, ∀ y ∈ S, F x + F y ≤ F (x ⊔ y) + F (x ⊓ y) := by
  simp only [IsSupermodularOn, isSubmodularOn_iff, Pi.neg_apply]
  exact ⟨fun h x hx y hy ↦ by linarith [h x hx y hy], fun h x hx y hy ↦ by linarith [h x hx y hy]⟩

theorem isStrictlySupermodularOn_def [Lattice α] (S : Set α) (F : α → ℝ) :
    IsStrictlySupermodularOn S F = IsStrictlySubmodularOn S (-F) := rfl

@[simp, grind =] theorem isStrictlySupermodularOn_iff [Lattice α] (S : Set α) (F : α → ℝ) :
    IsStrictlySupermodularOn S F ↔
      ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x → F x + F y < F (x ⊔ y) + F (x ⊓ y) := by
  simp only [IsStrictlySupermodularOn, isStrictlySubmodularOn_iff, Pi.neg_apply]
  exact ⟨fun h x hx y hy h₁ h₂ ↦ by linarith [h x hx y hy h₁ h₂],
    fun h x hx y hy h₁ h₂ ↦ by linarith [h x hx y hy h₁ h₂]⟩

theorem isNormalizedOn_def [PartialOrder α] (S : Set α) (F : α → ℝ) :
    IsNormalizedOn S F = ∃ xMin ∈ S, (∀ x ∈ S, xMin ≤ x) ∧ F xMin = 0 := rfl

@[simp, grind =] theorem isNormalizedOn_iff [PartialOrder α] (S : Set α) (F : α → ℝ) :
    IsNormalizedOn S F ↔ ∃ xMin ∈ S, (∀ x ∈ S, xMin ≤ x) ∧ F xMin = 0 := Iff.rfl

theorem isDSOn_def [Lattice α] (S : Set α) (F : α → ℝ) :
    IsDSOn S F = ∃ G H : α → ℝ, IsNormalizedOn S G ∧ IsNormalizedOn S H ∧
      IsSubmodularOn S G ∧ IsSubmodularOn S H ∧ ∀ x ∈ S, F x = G x - H x := rfl

@[simp, grind =] theorem isDSOn_iff [Lattice α] (S : Set α) (F : α → ℝ) :
    IsDSOn S F ↔ ∃ G H : α → ℝ, IsNormalizedOn S G ∧ IsNormalizedOn S H ∧
      IsSubmodularOn S G ∧ IsSubmodularOn S H ∧ ∀ x ∈ S, F x = G x - H x := Iff.rfl

end CoreDefs

section TauCetiBridge

/-- Any product `Set.univ.pi X` of real subsets is a sublattice of `Fin n → ℝ`. -/
theorem isSublattice_pi {n : ℕ} (X : Fin n → Set ℝ) : IsSublattice (Set.univ.pi X) := by
  constructor <;> intro x hx y hy i _ <;> rcases le_total (x i) (y i) with h | h
  · simpa [max_eq_right h] using hy i (Set.mem_univ i)
  · simpa [max_eq_left h] using hx i (Set.mem_univ i)
  · simpa [min_eq_left h] using hx i (Set.mem_univ i)
  · simpa [min_eq_right h] using hy i (Set.mem_univ i)

/-- Submodularity on `Set.univ.pi X` equals `TauCeti.IsSubmodular` on the induced sublattice. -/
theorem isSubmodularOn_pi_iff_tauCeti {n : ℕ} (X : Fin n → Set ℝ) (F : (Fin n → ℝ) → ℝ) :
    IsSubmodularOn (Set.univ.pi X) F ↔
      TauCeti.IsSubmodular
        (fun x : Sublattice.ofIsSublattice (Set.univ.pi X) (isSublattice_pi X) ↦ F x) := by
  rw [isSubmodularOn_iff, TauCeti.isSubmodular_def]
  exact ⟨fun h a b ↦ h a.1 a.2 b.1 b.2, fun h x hx y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩⟩

end TauCetiBridge

section ClosureAndBasic
section LatticeOps
variable {α : Type*} [Lattice α] {S S' : Set α} {F G : α → ℝ}

/-- Every strictly submodular function on `S` is submodular on `S`. -/
theorem IsStrictlySubmodularOn.isSubmodularOn (hF : IsStrictlySubmodularOn S F) :
    IsSubmodularOn S F := fun x hx y hy ↦ by
  by_cases hxy : x ≤ y
  · rw [sup_of_le_right hxy, inf_of_le_left hxy, add_comm]
  · by_cases hyx : y ≤ x
    · rw [sup_of_le_left hyx, inf_of_le_right hyx, add_comm]
    · exact (hF x hx y hy hxy hyx).le

/-- A function is modular on `S` iff it is both submodular and supermodular on `S`. -/
theorem isModularOn_iff_isSubmodularOn_and_isSupermodularOn (S : Set α) (F : α → ℝ) :
    IsModularOn S F ↔ IsSubmodularOn S F ∧ IsSupermodularOn S F := by
  simp only [isModularOn_iff, isSubmodularOn_iff, isSupermodularOn_iff]
  exact ⟨fun h ↦ ⟨fun x hx y hy ↦ (h x hx y hy).le, fun x hx y hy ↦ (h x hx y hy).ge⟩,
    fun ⟨h₁, h₂⟩ x hx y hy ↦ le_antisymm (h₁ x hx y hy) (h₂ x hx y hy)⟩

/-- A modular function on `S` is submodular on `S`. -/
theorem IsModularOn.isSubmodularOn (hF : IsModularOn S F) : IsSubmodularOn S F :=
  ((isModularOn_iff_isSubmodularOn_and_isSupermodularOn S F).mp hF).1

/-- A modular function on `S` is supermodular on `S`. -/
theorem IsModularOn.isSupermodularOn (hF : IsModularOn S F) : IsSupermodularOn S F :=
  ((isModularOn_iff_isSubmodularOn_and_isSupermodularOn S F).mp hF).2

/-- A constant function is modular on any `S`. -/
theorem isModularOn_const (S : Set α) (c : ℝ) : IsModularOn S (fun _ ↦ c) := fun _ _ _ _ ↦ rfl

/-- A constant function is submodular on any `S`. -/
theorem isSubmodularOn_const (S : Set α) (c : ℝ) : IsSubmodularOn S (fun _ ↦ c) :=
  (isModularOn_const S c).isSubmodularOn

/-- Sum of two submodular functions on `S` is submodular. -/
theorem IsSubmodularOn.add (hF : IsSubmodularOn S F) (hG : IsSubmodularOn S G) :
    IsSubmodularOn S (F + G) :=
  fun x hx y hy ↦ by simp only [Pi.add_apply]; linarith [hF x hx y hy, hG x hx y hy]

/-- Nonnegative scalar multiple of a submodular function is submodular. -/
theorem IsSubmodularOn.smul_nonneg (hF : IsSubmodularOn S F) {c : ℝ} (hc : 0 ≤ c) :
    IsSubmodularOn S (c • F) := fun x hx y hy ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left (hF x hx y hy) hc]

/-- Positive scalar multiple of a submodular function is submodular. -/
theorem IsSubmodularOn.smul_pos (hF : IsSubmodularOn S F) {c : ℝ} (hc : 0 < c) :
    IsSubmodularOn S (c • F) := hF.smul_nonneg hc.le

/-- Restriction of a submodular function to `S' ⊆ S` is submodular. -/
theorem IsSubmodularOn.mono (hF : IsSubmodularOn S F) (hsub : S' ⊆ S) : IsSubmodularOn S' F :=
  fun x hx y hy ↦ hF x (hsub hx) y (hsub hy)

/-- Adding a constant preserves submodularity on `S`. -/
theorem IsSubmodularOn.add_const (hF : IsSubmodularOn S F) (c : ℝ) :
    IsSubmodularOn S (fun x ↦ F x + c) := hF.add (isSubmodularOn_const S c)

/-- Subtracting a constant preserves submodularity on `S`. -/
theorem IsSubmodularOn.sub_const (hF : IsSubmodularOn S F) (c : ℝ) :
    IsSubmodularOn S (fun x ↦ F x - c) := by
  simpa only [sub_eq_add_neg] using hF.add_const (-c)

/-- Sum of two strictly submodular functions on `S` is strictly submodular. -/
theorem IsStrictlySubmodularOn.add (hF : IsStrictlySubmodularOn S F)
    (hG : IsStrictlySubmodularOn S G) : IsStrictlySubmodularOn S (F + G) := fun x hx y hy h₁ h₂ ↦
  by simp only [Pi.add_apply]; linarith [hF x hx y hy h₁ h₂, hG x hx y hy h₁ h₂]

/-- Sum of a strictly submodular and a submodular function is strictly submodular. -/
theorem IsStrictlySubmodularOn.add_submodular (hF : IsStrictlySubmodularOn S F)
    (hG : IsSubmodularOn S G) : IsStrictlySubmodularOn S (F + G) :=
  fun x hx y hy h₁ h₂ ↦ by simp only [Pi.add_apply]; linarith [hF x hx y hy h₁ h₂, hG x hx y hy]

/-- Sum of a submodular and a strictly submodular function is strictly submodular. -/
theorem IsStrictlySubmodularOn.submodular_add (hF : IsSubmodularOn S F)
    (hG : IsStrictlySubmodularOn S G) : IsStrictlySubmodularOn S (F + G) := by
  rw [add_comm]; exact hG.add_submodular hF

/-- Positive scalar multiple of a strictly submodular function is strictly submodular. -/
theorem IsStrictlySubmodularOn.smul_pos (hF : IsStrictlySubmodularOn S F) {c : ℝ}
    (hc : 0 < c) : IsStrictlySubmodularOn S (c • F) := fun x hx y hy h₁ h₂ ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith [mul_lt_mul_of_pos_left (hF x hx y hy h₁ h₂) hc]

/-- Restriction of a strictly submodular function to `S' ⊆ S` is strictly submodular. -/
theorem IsStrictlySubmodularOn.mono (hF : IsStrictlySubmodularOn S F) (hsub : S' ⊆ S) :
    IsStrictlySubmodularOn S' F := fun x hx y hy h₁ h₂ ↦ hF x (hsub hx) y (hsub hy) h₁ h₂

/-- Adding a constant preserves strict submodularity on `S`. -/
theorem IsStrictlySubmodularOn.add_const (hF : IsStrictlySubmodularOn S F) (c : ℝ) :
    IsStrictlySubmodularOn S (fun x ↦ F x + c) := hF.add_submodular (isSubmodularOn_const S c)

/-- Subtracting a constant preserves strict submodularity on `S`. -/
theorem IsStrictlySubmodularOn.sub_const (hF : IsStrictlySubmodularOn S F) (c : ℝ) :
    IsStrictlySubmodularOn S (fun x ↦ F x - c) := by
  simpa only [sub_eq_add_neg] using hF.add_const (-c)

/-- Sum of two modular functions on `S` is modular. -/
theorem IsModularOn.add (hF : IsModularOn S F) (hG : IsModularOn S G) : IsModularOn S (F + G) :=
  fun x hx y hy ↦ by simp only [Pi.add_apply]; linarith [hF x hx y hy, hG x hx y hy]

/-- Negation of a modular function on `S` is modular. -/
theorem IsModularOn.neg (hF : IsModularOn S F) : IsModularOn S (-F) :=
  fun x hx y hy ↦ by simp only [Pi.neg_apply]; linarith [hF x hx y hy]

/-- Arbitrary real scalar multiple of a modular function on `S` is modular. -/
theorem IsModularOn.smul (hF : IsModularOn S F) (c : ℝ) : IsModularOn S (c • F) :=
  fun x hx y hy ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hF x hx y hy]

/-- Restriction of a modular function to `S' ⊆ S` is modular. -/
theorem IsModularOn.mono (hF : IsModularOn S F) (hsub : S' ⊆ S) : IsModularOn S' F :=
  fun x hx y hy ↦ hF x (hsub hx) y (hsub hy)

/-- Shift of a function by its value at the least element of `S` is normalized on `S`. -/
theorem isNormalizedOn_sub_const {β : Type*} [PartialOrder β] {T : Set β} {xMin : β}
    (hxMin : xMin ∈ T) (hmin : ∀ x ∈ T, xMin ≤ x) (f : β → ℝ) :
    IsNormalizedOn T (fun x ↦ f x - f xMin) := ⟨xMin, hxMin, hmin, sub_self _⟩

/-- Every DS function on `S` is normalized on `S`. -/
theorem IsDSOn.isNormalizedOn (hF : IsDSOn S F) : IsNormalizedOn S F := by
  rcases hF with ⟨G, H, ⟨x₁, hx₁, hx₁min, hG0⟩, ⟨x₂, hx₂, hx₂min, hH0⟩, _, _, hEq⟩
  obtain rfl : x₁ = x₂ := le_antisymm (hx₁min x₂ hx₂) (hx₂min x₁ hx₁)
  exact ⟨x₁, hx₁, hx₁min, by rw [hEq x₁ hx₁, hG0, hH0, sub_zero]⟩

/-- A normalized submodular function on `S` is DS on `S`. -/
theorem IsDSOn.of_isSubmodularOn (hnorm : IsNormalizedOn S F) (hsub : IsSubmodularOn S F) :
    IsDSOn S F := by
  rcases hnorm with ⟨xMin, hxMin, hmin, hF0⟩
  exact ⟨F, 0, ⟨xMin, hxMin, hmin, hF0⟩, ⟨xMin, hxMin, hmin, rfl⟩,
    hsub, isSubmodularOn_const S 0, fun x _ ↦ by simp⟩

/-- The sum of two DS functions on `S` is DS on `S`. -/
theorem IsDSOn.add {F₁ F₂ : α → ℝ} (h₁ : IsDSOn S F₁) (h₂ : IsDSOn S F₂) :
    IsDSOn S (F₁ + F₂) := by
  rcases h₁ with ⟨G₁, H₁, ⟨x₁, hx₁, hmin₁, hG₁0⟩, ⟨y₁, hy₁, hminy₁, hH₁0⟩, hsG₁, hsH₁, heq₁⟩
  rcases h₂ with ⟨G₂, H₂, ⟨x₂, hx₂, hmin₂, hG₂0⟩, ⟨y₂, hy₂, hminy₂, hH₂0⟩, hsG₂, hsH₂, heq₂⟩
  obtain rfl : x₁ = x₂ := le_antisymm (hmin₁ x₂ hx₂) (hmin₂ x₁ hx₁)
  obtain rfl : x₁ = y₁ := le_antisymm (hmin₁ y₁ hy₁) (hminy₁ x₁ hx₁)
  obtain rfl : x₁ = y₂ := le_antisymm (hmin₁ y₂ hy₂) (hminy₂ x₁ hx₁)
  exact ⟨G₁ + G₂, H₁ + H₂, ⟨x₁, hx₁, hmin₁, by simp [hG₁0, hG₂0]⟩,
    ⟨x₁, hx₁, hmin₁, by simp [hH₁0, hH₂0]⟩, hsG₁.add hsG₂, hsH₁.add hsH₂,
    fun x hx ↦ by simp only [Pi.add_apply, heq₁ x hx, heq₂ x hx]; ring⟩

/-- The negation of a DS function on `S` is DS on `S`. -/
theorem IsDSOn.neg (hF : IsDSOn S F) : IsDSOn S (-F) := by
  rcases hF with ⟨G, H, hGn, hHn, hGs, hHs, heq⟩
  exact ⟨H, G, hHn, hGn, hHs, hGs, fun x hx ↦ by simp [heq x hx]⟩

/-- Arbitrary real scalar multiple of a DS function on `S` is DS on `S`. -/
theorem IsDSOn.smul (hF : IsDSOn S F) (c : ℝ) : IsDSOn S (c • F) := by
  rcases hF with ⟨G, H, ⟨x₁, hx₁, hmin₁, hG0⟩, ⟨x₂, hx₂, hmin₂, hH0⟩, hGs, hHs, heq⟩
  obtain rfl : x₁ = x₂ := le_antisymm (hmin₁ x₂ hx₂) (hmin₂ x₁ hx₁)
  by_cases hc : 0 ≤ c
  · exact ⟨c • G, c • H, ⟨x₁, hx₁, hmin₁, by simp [hG0]⟩, ⟨x₁, hx₁, hmin₁, by simp [hH0]⟩,
      hGs.smul_nonneg hc, hHs.smul_nonneg hc,
      fun x hx ↦ by simp only [Pi.smul_apply, smul_eq_mul, heq x hx]; ring⟩
  · exact ⟨(-c) • H, (-c) • G, ⟨x₁, hx₁, hmin₁, by simp [hH0]⟩, ⟨x₁, hx₁, hmin₁, by simp [hG0]⟩,
      hHs.smul_nonneg (by linarith), hGs.smul_nonneg (by linarith),
      fun x hx ↦ by simp only [Pi.smul_apply, smul_eq_mul, heq x hx]; ring⟩

/-- Restricting a DS function on `S` to `S' ⊆ S` with least element `xMin'` preserves `IsDSOn`
after normalizing at `xMin'`. -/
theorem IsDSOn.mono_sub (hF : IsDSOn S F) (hsub : S' ⊆ S) {xMin' : α} (hxMin' : xMin' ∈ S')
    (hmin' : ∀ x ∈ S', xMin' ≤ x) : IsDSOn S' (fun x ↦ F x - F xMin') := by
  rcases hF with ⟨G, H, _, _, hGs, hHs, heq⟩
  refine ⟨fun x ↦ G x - G xMin', fun x ↦ H x - H xMin', isNormalizedOn_sub_const hxMin' hmin' G,
    isNormalizedOn_sub_const hxMin' hmin' H, (hGs.mono hsub).sub_const _,
    (hHs.mono hsub).sub_const _, fun x hx ↦ ?_⟩
  dsimp only; rw [heq x (hsub hx), heq xMin' (hsub hxMin')]; ring

/-- Restricting a DS function on `S` to `S' ⊆ S` on which `F` is normalized preserves `IsDSOn`. -/
theorem IsDSOn.mono (hF : IsDSOn S F) (hsub : S' ⊆ S) (hnorm' : IsNormalizedOn S' F) :
    IsDSOn S' F := by
  rcases hnorm' with ⟨xMin', hxMin', hmin', hF0⟩
  simpa only [hF0, sub_zero] using hF.mono_sub hsub hxMin' hmin'

end LatticeOps

private lemma le_or_ge_of_subsingleton {n : ℕ} [Subsingleton (Fin n)] (x y : Fin n → ℝ) :
    x ≤ y ∨ y ≤ x := by
  by_cases hne : IsEmpty (Fin n)
  · exact Or.inl fun i ↦ (IsEmpty.false i).elim
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hne
    rcases le_total (x i₀) (y i₀) with h | h
    · exact Or.inl fun i ↦ by simpa only [Subsingleton.elim i i₀] using h
    · exact Or.inr fun i ↦ by simpa only [Subsingleton.elim i i₀] using h

/-- When `Fin n` is a `Subsingleton` (`n ≤ 1`), every function on `S` is modular. -/
theorem isModularOn_of_subsingleton {n : ℕ} [Subsingleton (Fin n)]
    (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : IsModularOn S F := fun x _ y _ ↦ by
  rcases le_or_ge_of_subsingleton x y with h | h <;>
    [rw [sup_of_le_right h, inf_of_le_left h, add_comm];
     rw [sup_of_le_left h, inf_of_le_right h, add_comm]]

/-- When `Fin n` is a `Subsingleton` (`n ≤ 1`), every function on `S` is strictly submodular. -/
theorem isStrictlySubmodularOn_of_subsingleton {n : ℕ} [Subsingleton (Fin n)]
    (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : IsStrictlySubmodularOn S F :=
  fun x _ y _ hxy hyx ↦ by
    rcases le_or_ge_of_subsingleton x y with h | h <;> [exact (hxy h).elim; exact (hyx h).elim]

end ClosureAndBasic

end Papers.arxiv_2506_07952

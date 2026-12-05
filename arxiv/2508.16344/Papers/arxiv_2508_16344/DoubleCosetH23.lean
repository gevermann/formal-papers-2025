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

public import Mathlib.GroupTheory.DoubleCoset
public import Papers.arxiv_2508_16344.Duality

/-!
# Double-Coset Equivalence Criteria and Fixed-Component `H₂₃` Classification

This module formalizes the double-coset permutation-equivalence criteria for assembled `H_z`-codes
and the fixed-component double-coset classification of symplectic self-orthogonal `H₂₃`-codes from
Section 5 of Altaf Alshuhail (`arXiv:2508.16344v1`).

## Main declarations

- **Double-coset permutation-equivalence criteria and component self-orthogonality**:
  `Papers.arxiv_2508_16344.isPermutationEquivalent_assemble_perm_right_iff`,
  `Papers.arxiv_2508_16344.isPermutationEquivalent_assemble_perm_left_iff`,
  `Papers.arxiv_2508_16344.h23_isSymplecticSelfOrthogonal_assemble_perm`, and
  `Papers.arxiv_2508_16344.h32_isSymplecticSelfOrthogonal_assemble_perm`.
- **Double-coset representative extraction and `H₂₃` fixed-component classification**:
  `Papers.arxiv_2508_16344.exists_finset_doubleCoset_reps`,
  `Papers.arxiv_2508_16344.doubleCosetFamilyH23`,
  `Papers.arxiv_2508_16344.doubleCosetFamilyH23_isSymplecticSelfOrthogonal`,
  `Papers.arxiv_2508_16344.isPermutationEquivalent_doubleCosetFamilyH23_iff`,
  `Papers.arxiv_2508_16344.not_isPermutationEquivalent_doubleCosetFamilyH23`,
  `Papers.arxiv_2508_16344.doubleCosetFamilyH23_injective`,
  `existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_assemble_perm`
  (in `Papers.arxiv_2508_16344`),
  `Papers.arxiv_2508_16344.existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_of_comp`,
  `Papers.arxiv_2508_16344.natCard_range_doubleCosetFamilyH23`,
  `Papers.arxiv_2508_16344.h23_doubleCoset_classification`,
  `Papers.arxiv_2508_16344.doubleCosetFinsetH23`, and
  `Papers.arxiv_2508_16344.h23_doubleCoset_finset_classification`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`), `\label{Hclass}`:
  - `\label{H23SDR}` (lines 933–946), `z = 23` case: double-coset parameterization and
    cardinality formula for symplectic self-orthogonal `H₂₃`-codes
    (`h23_doubleCoset_classification`, `h23_doubleCoset_finset_classification`).

## Formalization Notes

None (the `z = 32` discrepancy in `\label{H23SDR}` is repaired in
`Papers/arxiv_2508_16344/Classification.lean` and witnessed in
`Papers/arxiv_2508_16344/ClassificationErrata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2508_16344

/-! ### Part 1: Double-Coset Equivalence and Component Self-Orthogonality -/

section DoubleCosetEquiv

private lemma exists_perm_eq_iff_doubleCoset_mk_eq {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {n : ℕ} {C : TauCeti.LinearCode R₁ (Fin n)} {D : TauCeti.LinearCode R₂ (Fin n)}
    {σ τ : Equiv.Perm (Fin n)} :
    (∃ π : Equiv.Perm (Fin n),
        permLinearCode π C = C ∧ permLinearCode π (permLinearCode σ D) = permLinearCode τ D) ↔
      DoubleCoset.mk (permAut C) (permAut D) σ = DoubleCoset.mk (permAut C) (permAut D) τ := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨π, hπC, hπD⟩
    refine ⟨π, mem_permAut.mpr hπC, σ⁻¹ * π⁻¹ * τ, mem_permAut.mpr ?_, ?_⟩
    · calc
        permLinearCode (σ⁻¹ * π⁻¹ * τ) D
          = permLinearCode σ⁻¹ (permLinearCode π⁻¹ (permLinearCode τ D)) := by
              rw [permLinearCode_mul, permLinearCode_mul]
        _ = permLinearCode σ⁻¹ (permLinearCode π⁻¹ (permLinearCode π (permLinearCode σ D))) := by
              rw [← hπD]
        _ = D := by rw [permLinearCode_inv_permLinearCode, permLinearCode_inv_permLinearCode]
    · simp only [mul_assoc, mul_inv_cancel_left]
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, mem_permAut.mp hh, ?_⟩
    rw [permLinearCode_mul, permLinearCode_mul, mem_permAut.mp hk]

/-- Two assembled `H_z`-codes with fixed binary component `C₁` and permuted ternary components
`permLinearCode σ C₂` and `permLinearCode τ C₂` are permutation equivalent if and only if `σ` and
`τ` represent the same double coset in `permAut C₁ \ Perm (Fin n) / permAut C₂`. -/
theorem isPermutationEquivalent_assemble_perm_right_iff {z : OrderSixKind} {n : ℕ}
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)} {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)}
    {σ τ : Equiv.Perm (Fin n)} :
    (assemble (z := z) C₁ (permLinearCode σ C₂)).IsPermutationEquivalent
        (assemble C₁ (permLinearCode τ C₂)) ↔
      DoubleCoset.mk (permAut C₁) (permAut C₂) σ =
        DoubleCoset.mk (permAut C₁) (permAut C₂) τ := by
  rw [HzCode.isPermutationEquivalent_assemble_iff, exists_perm_eq_iff_doubleCoset_mk_eq]

/-- Two assembled `H_z`-codes with permuted binary components `permLinearCode σ C₁` and
`permLinearCode τ C₁` and fixed ternary component `C₂` are permutation equivalent if and only if
`σ` and `τ` represent the same double coset in `permAut C₂ \ Perm (Fin n) / permAut C₁`. -/
theorem isPermutationEquivalent_assemble_perm_left_iff {z : OrderSixKind} {n : ℕ}
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)} {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)}
    {σ τ : Equiv.Perm (Fin n)} :
    (assemble (z := z) (permLinearCode σ C₁) C₂).IsPermutationEquivalent
        (assemble (permLinearCode τ C₁) C₂) ↔
      DoubleCoset.mk (permAut C₂) (permAut C₁) σ =
        DoubleCoset.mk (permAut C₂) (permAut C₁) τ := by
  rw [HzCode.isPermutationEquivalent_assemble_iff, ← exists_perm_eq_iff_doubleCoset_mk_eq]
  exact exists_congr fun _ ↦ and_comm

/-- For any binary symplectic self-orthogonal code `C₁`, arbitrary ternary linear code `C₂`, and
coordinate permutation `σ`, the assembled `H₂₃`-code `a C₁ ⊕ b σ(C₂)` is symplectic
self-orthogonal. -/
theorem h23_isSymplecticSelfOrthogonal_assemble_perm {m : ℕ}
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))} (hC₁ : IsSymplecticSelfOrthogonal C₁)
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))) (σ : Equiv.Perm (Fin (2 * m))) :
    (assemble (z := .h23) C₁ (permLinearCode σ C₂)).IsSymplecticSelfOrthogonal :=
  h23_assemble_isSymplecticSelfOrthogonal (permLinearCode σ C₂) hC₁

/-- For any binary linear code `C₁`, ternary symplectic self-orthogonal code `C₂`, and coordinate
permutation `σ`, the assembled `H₃₂`-code `a σ(C₁) ⊕ b C₂` is symplectic self-orthogonal. -/
theorem h32_isSymplecticSelfOrthogonal_assemble_perm {m : ℕ}
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))} (hC₂ : IsSymplecticSelfOrthogonal C₂)
    (σ : Equiv.Perm (Fin (2 * m))) :
    (assemble (z := .h32) (permLinearCode σ C₁) C₂).IsSymplecticSelfOrthogonal :=
  h32_assemble_isSymplecticSelfOrthogonal (permLinearCode σ C₁) hC₂

end DoubleCosetEquiv

/-! ### Part 2: Double-Coset Code Family and Fixed-Component Classification over `H₂₃` -/

section DoubleCosetH23

/-- Every double-coset quotient of `Equiv.Perm (Fin n)` admits a finite set of distinct
representatives bijecting onto `Set.univ`. -/
theorem exists_finset_doubleCoset_reps {n : ℕ} (H K : Subgroup (Equiv.Perm (Fin n))) :
    ∃ s : Finset (Equiv.Perm (Fin n)),
      Set.BijOn (DoubleCoset.mk H K) (s : Set (Equiv.Perm (Fin n))) Set.univ := by
  classical
  let Q := DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin n))) (K : Set (Equiv.Perm (Fin n)))
  have hsurj : Function.Surjective (DoubleCoset.mk H K) :=
    fun q ↦ ⟨Quotient.out q, DoubleCoset.out_eq' q⟩
  have _ : Finite Q := Finite.of_surjective (DoubleCoset.mk H K) hsurj
  let fQ : Fintype Q := Fintype.ofFinite Q
  refine ⟨fQ.elems.image Quotient.out, fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ hmk
    rcases Finset.mem_image.mp hσ₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hσ₂ with ⟨q₂, _, rfl⟩
    have hq : q₁ = q₂ :=
      (DoubleCoset.out_eq' (H := H) (K := K) q₁).symm.trans
        (hmk.trans (DoubleCoset.out_eq' (H := H) (K := K) q₂))
    rw [hq]
  · intro q _
    exact ⟨Quotient.out q, Finset.mem_image.mpr ⟨q, fQ.complete q, rfl⟩,
      DoubleCoset.out_eq' q⟩

/-- Card of a finite set in bijection with `Set.univ : Set β` equals `Nat.card β`. -/
lemma card_eq_natCard_of_bijOn {α β : Type*} {f : α → β} {s : Finset α}
    (hs : Set.BijOn f (s : Set α) Set.univ) : s.card = Nat.card β := by
  calc
    s.card = Nat.card (s : Set α) := by simp
    _ = Nat.card (Set.univ : Set β) := Nat.card_congr hs.equiv
    _ = Nat.card β := Nat.card_congr (Equiv.Set.univ β)

private lemma perm_eq_assemble_perm_right {z : OrderSixKind} {n : ℕ}
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)} {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)}
    {D : HzCode z n} {α β : Equiv.Perm (Fin n)}
    (hα : permLinearCode α (compA D) = C₁) (hβ : permLinearCode β (compB D) = C₂) :
    D.perm α = assemble C₁ (permLinearCode (α * β⁻¹) C₂) := by
  calc
    D.perm α = (assemble (compA D) (compB D)).perm α := by rw [assemble_compA_compB]
    _ = assemble (permLinearCode α (compA D)) (permLinearCode α (compB D)) :=
        HzCode.perm_assemble α (compA D) (compB D)
    _ = assemble C₁ (permLinearCode α (permLinearCode β⁻¹ C₂)) := by
        rw [hα, ← hβ, permLinearCode_inv_permLinearCode]
    _ = assemble C₁ (permLinearCode (α * β⁻¹) C₂) := by rw [permLinearCode_mul]

/-- The double-coset family of `H₂₃`-codes `q ↦ a C₁ ⊕ b (rep q)(C₂)` indexed by
`DoubleCoset.Quotient (permAut C₁ : Set _) (permAut C₂ : Set _)`. -/
def doubleCosetFamilyH23 {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n)))) : HzCode .h23 n :=
  assemble C₁ (permLinearCode (rep q) C₂)

/-- Definitional unfolding of `doubleCosetFamilyH23`. -/
lemma doubleCosetFamilyH23_def {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n)) :
    doubleCosetFamilyH23 C₁ C₂ rep =
      fun q ↦ assemble (z := .h23) C₁ (permLinearCode (rep q) C₂) := rfl

@[simp, grind =]
lemma doubleCosetFamilyH23_apply {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n)))) :
    doubleCosetFamilyH23 C₁ C₂ rep q = assemble C₁ (permLinearCode (rep q) C₂) := rfl

section H23FamilyProps

variable {n : ℕ} {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
  {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)}
  {rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
    (permAut C₂ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n)}

/-- Binary component of `doubleCosetFamilyH23 C₁ C₂ rep q`. -/
lemma compA_doubleCosetFamilyH23 (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n)))) :
    compA (doubleCosetFamilyH23 C₁ C₂ rep q) = C₁ := by simp

/-- Ternary component of `doubleCosetFamilyH23 C₁ C₂ rep q`. -/
lemma compB_doubleCosetFamilyH23 (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n)))) :
    compB (doubleCosetFamilyH23 C₁ C₂ rep q) = permLinearCode (rep q) C₂ := by simp

/-- Ternary component of `doubleCosetFamilyH23 C₁ C₂ rep q` is permutation equivalent to `C₂`. -/
lemma isPermutationEquivalent_compB_doubleCosetFamilyH23
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)) (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n)))) :
    TauCeti.IsPermutationEquivalent (compB (doubleCosetFamilyH23 C₁ C₂ rep q)) C₂ := by
  rw [compB_doubleCosetFamilyH23, isPermutationEquivalent_iff_exists_permLinearCode]
  exact ⟨(rep q)⁻¹, permLinearCode_inv_permLinearCode (rep q) C₂⟩

/-- Two members of `doubleCosetFamilyH23 C₁ C₂ rep` for a double-coset section `rep` are
permutation equivalent if and only if their double-coset indices are equal. -/
theorem isPermutationEquivalent_doubleCosetFamilyH23_iff
    (hrep : ∀ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep q) = q)
    {q₁ q₂ : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n)))} :
    (doubleCosetFamilyH23 C₁ C₂ rep q₁).IsPermutationEquivalent
        (doubleCosetFamilyH23 C₁ C₂ rep q₂) ↔ q₁ = q₂ := by
  rw [doubleCosetFamilyH23_apply, doubleCosetFamilyH23_apply,
    isPermutationEquivalent_assemble_perm_right_iff, hrep q₁, hrep q₂]

/-- Distinct indices in `doubleCosetFamilyH23 C₁ C₂ rep` yield permutation-inequivalent
`H₂₃`-codes. -/
theorem not_isPermutationEquivalent_doubleCosetFamilyH23
    (hrep : ∀ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep q) = q)
    {q₁ q₂ : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
      (permAut C₂ : Set (Equiv.Perm (Fin n)))} (hne : q₁ ≠ q₂) :
    ¬ (doubleCosetFamilyH23 C₁ C₂ rep q₁).IsPermutationEquivalent
        (doubleCosetFamilyH23 C₁ C₂ rep q₂) :=
  mt (isPermutationEquivalent_doubleCosetFamilyH23_iff hrep).mp hne

/-- `doubleCosetFamilyH23 C₁ C₂ rep` is injective when `rep` is a section of `DoubleCoset.mk`. -/
theorem doubleCosetFamilyH23_injective
    (hrep : ∀ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep q) = q) :
    Function.Injective (doubleCosetFamilyH23 C₁ C₂ rep) := fun q₁ _ h ↦
  (isPermutationEquivalent_doubleCosetFamilyH23_iff hrep).mp
    (h ▸ HzCode.IsPermutationEquivalent.refl (doubleCosetFamilyH23 C₁ C₂ rep q₁))

/-- Every code `assemble C₁ (permLinearCode τ C₂)` is permutation equivalent to a unique member of
`doubleCosetFamilyH23 C₁ C₂ rep`. -/
theorem existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_assemble_perm
    (hrep : ∀ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep q) = q)
    (τ : Equiv.Perm (Fin n)) :
    ∃! q, (assemble (z := .h23) C₁ (permLinearCode τ C₂)).IsPermutationEquivalent
      (doubleCosetFamilyH23 C₁ C₂ rep q) := by
  refine ⟨DoubleCoset.mk (permAut C₁) (permAut C₂) τ, ?_, ?_⟩
  · dsimp only
    rw [doubleCosetFamilyH23_apply, isPermutationEquivalent_assemble_perm_right_iff, hrep]
  · intro q hq
    rw [doubleCosetFamilyH23_apply, isPermutationEquivalent_assemble_perm_right_iff, hrep] at hq
    exact hq.symm

/-- Every `H₂₃`-code `D` whose binary and ternary components are permutation equivalent to `C₁`
and `C₂` is permutation equivalent to a unique member of `doubleCosetFamilyH23 C₁ C₂ rep`. -/
theorem existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_of_comp
    (hrep : ∀ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep q) = q)
    {D : HzCode .h23 n} (hA : TauCeti.IsPermutationEquivalent (compA D) C₁)
    (hB : TauCeti.IsPermutationEquivalent (compB D) C₂) :
    ∃! q, D.IsPermutationEquivalent (doubleCosetFamilyH23 C₁ C₂ rep q) := by
  obtain ⟨α, hα⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hA
  obtain ⟨β, hβ⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hB
  have hstep : D.IsPermutationEquivalent (assemble C₁ (permLinearCode (α * β⁻¹) C₂)) :=
    HzCode.isPermutationEquivalent_iff.mpr ⟨α, perm_eq_assemble_perm_right hα hβ⟩
  have hiff : ∀ E : HzCode .h23 n, D.IsPermutationEquivalent E ↔
      (assemble (z := .h23) C₁ (permLinearCode (α * β⁻¹) C₂)).IsPermutationEquivalent E :=
    fun _ ↦ ⟨fun h ↦ hstep.symm.trans h, fun h ↦ hstep.trans h⟩
  simpa only [hiff] using
    existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_assemble_perm hrep (α * β⁻¹)

/-- The number of codes in the range of `doubleCosetFamilyH23 C₁ C₂ rep` equals the double-coset
cardinality `Nat.card (DoubleCoset.Quotient (permAut C₁ : Set _) (permAut C₂ : Set _))`. -/
theorem natCard_range_doubleCosetFamilyH23
    (hrep : ∀ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep q) = q) :
    Nat.card (Set.range (doubleCosetFamilyH23 C₁ C₂ rep)) =
      Nat.card (DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin n)))
        (permAut C₂ : Set (Equiv.Perm (Fin n)))) :=
  (Nat.card_congr
    (Equiv.ofInjective (doubleCosetFamilyH23 C₁ C₂ rep)
      (doubleCosetFamilyH23_injective hrep))).symm

end H23FamilyProps

/-- Every code in `doubleCosetFamilyH23 C₁ C₂ rep` is symplectic self-orthogonal when `C₁` is
binary symplectic self-orthogonal. -/
theorem doubleCosetFamilyH23_isSymplecticSelfOrthogonal {m : ℕ}
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))} (hC₁ : IsSymplecticSelfOrthogonal C₁)
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))
      (permAut C₂ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)))
    (q : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))
      (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))) :
    (doubleCosetFamilyH23 C₁ C₂ rep q).IsSymplecticSelfOrthogonal :=
  h23_isSymplecticSelfOrthogonal_assemble_perm hC₁ C₂ (rep q)

/-- Double-coset classification of symplectic self-orthogonal `H₂₃`-codes of length `2 * m` for a
fixed binary symplectic self-orthogonal code `C₁`, ternary linear code `C₂`, and double-coset
transversal `rep`. -/
theorem h23_doubleCoset_classification {m : ℕ}
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (hC₁ : IsSymplecticSelfOrthogonal C₁)
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)))
    (rep : DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))
      (permAut C₂ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)))
    (hrep : ∀ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep q) = q) :
    (∀ q, (doubleCosetFamilyH23 C₁ C₂ rep q).IsSymplecticSelfOrthogonal) ∧
      (∀ q, compA (doubleCosetFamilyH23 C₁ C₂ rep q) = C₁ ∧
        TauCeti.IsPermutationEquivalent (compB (doubleCosetFamilyH23 C₁ C₂ rep q)) C₂) ∧
      (∀ q₁ q₂, q₁ ≠ q₂ →
        ¬ (doubleCosetFamilyH23 C₁ C₂ rep q₁).IsPermutationEquivalent
            (doubleCosetFamilyH23 C₁ C₂ rep q₂)) ∧
      (∀ τ : Equiv.Perm (Fin (2 * m)),
        ∃! q, (assemble (z := .h23) C₁ (permLinearCode τ C₂)).IsPermutationEquivalent
          (doubleCosetFamilyH23 C₁ C₂ rep q)) ∧
      (∀ D : HzCode .h23 (2 * m),
        TauCeti.IsPermutationEquivalent (compA D) C₁ →
          TauCeti.IsPermutationEquivalent (compB D) C₂ →
            ∃! q, D.IsPermutationEquivalent (doubleCosetFamilyH23 C₁ C₂ rep q)) ∧
      Nat.card (Set.range (doubleCosetFamilyH23 C₁ C₂ rep)) =
        Nat.card (DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))
          (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))) :=
  ⟨doubleCosetFamilyH23_isSymplecticSelfOrthogonal hC₁ C₂ rep,
    fun q ↦ ⟨compA_doubleCosetFamilyH23 C₁ C₂ rep q,
      isPermutationEquivalent_compB_doubleCosetFamilyH23 C₁ C₂ rep q⟩,
    fun _ _ hne ↦ not_isPermutationEquivalent_doubleCosetFamilyH23 hrep hne,
    existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_assemble_perm hrep,
    fun _ hA hB ↦ existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_of_comp hrep hA hB,
    natCard_range_doubleCosetFamilyH23 hrep⟩

/-- The finite set `S_{C₁, C₂} = {a C₁ ⊕ b σ(C₂) | σ ∈ s}` of `H₂₃`-codes attached to a finite set
`s` of coordinate permutations. -/
noncomputable def doubleCosetFinsetH23 {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) (s : Finset (Equiv.Perm (Fin n))) :
    Finset (HzCode .h23 n) := by
  classical
  exact s.image fun σ ↦ assemble C₁ (permLinearCode σ C₂)

@[simp]
lemma mem_doubleCosetFinsetH23 {n : ℕ} {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} {s : Finset (Equiv.Perm (Fin n))}
    {E : HzCode .h23 n} :
    E ∈ doubleCosetFinsetH23 C₁ C₂ s ↔
      ∃ σ ∈ s, assemble (z := .h23) C₁ (permLinearCode σ C₂) = E := by
  classical
  simp [doubleCosetFinsetH23]

@[simp]
lemma coe_doubleCosetFinsetH23 {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) (s : Finset (Equiv.Perm (Fin n))) :
    (doubleCosetFinsetH23 C₁ C₂ s : Set (HzCode .h23 n)) =
      (fun σ ↦ assemble (z := .h23) C₁ (permLinearCode σ C₂)) ''
        (s : Set (Equiv.Perm (Fin n))) := by
  ext E
  simp

/-- Finite-set formulation of the double-coset classification over `H₂₃` for any finite system `s`
of distinct representatives of `permAut C₁ \ Perm (Fin (2 * m)) / permAut C₂`. -/
theorem h23_doubleCoset_finset_classification {m : ℕ}
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (hC₁ : IsSymplecticSelfOrthogonal C₁)
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)))
    (s : Finset (Equiv.Perm (Fin (2 * m))))
    (hs : Set.BijOn (DoubleCoset.mk (permAut C₁) (permAut C₂))
      (s : Set (Equiv.Perm (Fin (2 * m)))) Set.univ) :
    (∀ E ∈ doubleCosetFinsetH23 C₁ C₂ s, E.IsSymplecticSelfOrthogonal) ∧
      (∀ E ∈ doubleCosetFinsetH23 C₁ C₂ s,
        compA E = C₁ ∧ TauCeti.IsPermutationEquivalent (compB E) C₂) ∧
      ((doubleCosetFinsetH23 C₁ C₂ s : Set (HzCode .h23 (2 * m))).Pairwise
        fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) ∧
      (∀ D : HzCode .h23 (2 * m),
        TauCeti.IsPermutationEquivalent (compA D) C₁ →
          TauCeti.IsPermutationEquivalent (compB D) C₂ →
            ∃! E, E ∈ doubleCosetFinsetH23 C₁ C₂ s ∧ D.IsPermutationEquivalent E) ∧
      (doubleCosetFinsetH23 C₁ C₂ s).card =
        Nat.card (DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))
          (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))) := by
  classical
  have hinj : Set.InjOn (fun σ ↦ assemble (z := .h23) C₁ (permLinearCode σ C₂))
      (s : Set (Equiv.Perm (Fin (2 * m)))) := fun σ₁ hσ₁ σ₂ hσ₂ hEq ↦ by
    dsimp only at hEq
    have hEqv : (assemble (z := .h23) C₁ (permLinearCode σ₁ C₂)).IsPermutationEquivalent
        (assemble C₁ (permLinearCode σ₂ C₂)) := by rw [hEq]
    exact hs.injOn hσ₁ hσ₂ (isPermutationEquivalent_assemble_perm_right_iff.mp hEqv)
  have hpw : ((doubleCosetFinsetH23 C₁ C₂ s : Set (HzCode .h23 (2 * m))).Pairwise
      fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) := by
    intro E₁ hE₁ E₂ hE₂ hne hEqv
    rcases mem_doubleCosetFinsetH23.mp hE₁ with ⟨σ₁, hσ₁, rfl⟩
    rcases mem_doubleCosetFinsetH23.mp hE₂ with ⟨σ₂, hσ₂, rfl⟩
    exact hne (congrArg (fun σ ↦ assemble C₁ (permLinearCode σ C₂))
      (hs.injOn hσ₁ hσ₂ (isPermutationEquivalent_assemble_perm_right_iff.mp hEqv)))
  refine ⟨?_, ?_, hpw, ?_, ?_⟩
  · intro E hE
    rcases mem_doubleCosetFinsetH23.mp hE with ⟨σ, _, rfl⟩
    exact h23_isSymplecticSelfOrthogonal_assemble_perm hC₁ C₂ σ
  · intro E hE
    rcases mem_doubleCosetFinsetH23.mp hE with ⟨σ, _, rfl⟩
    rw [compA_assemble, compB_assemble, isPermutationEquivalent_iff_exists_permLinearCode]
    exact ⟨rfl, σ⁻¹, permLinearCode_inv_permLinearCode σ C₂⟩
  · intro D hA hB
    obtain ⟨α, hα⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hA
    obtain ⟨β, hβ⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hB
    obtain ⟨σ, hσs, hσmk⟩ := hs.surjOn
      (Set.mem_univ (DoubleCoset.mk (permAut C₁) (permAut C₂) (α * β⁻¹)))
    have hD_eqv : D.IsPermutationEquivalent (assemble C₁ (permLinearCode σ C₂)) :=
      (HzCode.isPermutationEquivalent_iff.mpr ⟨α, perm_eq_assemble_perm_right hα hβ⟩).trans
        (isPermutationEquivalent_assemble_perm_right_iff.mpr hσmk.symm)
    have hmem : assemble C₁ (permLinearCode σ C₂) ∈ doubleCosetFinsetH23 C₁ C₂ s :=
      mem_doubleCosetFinsetH23.mpr ⟨σ, hσs, rfl⟩
    refine ⟨assemble C₁ (permLinearCode σ C₂), ⟨hmem, hD_eqv⟩, fun E' ⟨hE's, hDE'⟩ ↦ ?_⟩
    by_contra hne
    exact hpw hE's hmem hne (hDE'.symm.trans hD_eqv)
  · change (s.image fun σ ↦ assemble (z := .h23) C₁ (permLinearCode σ C₂)).card = _
    rw [Finset.card_image_of_injOn hinj, card_eq_natCard_of_bijOn hs]

end DoubleCosetH23

end Papers.arxiv_2508_16344

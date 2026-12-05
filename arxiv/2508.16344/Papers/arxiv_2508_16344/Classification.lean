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

public import Papers.arxiv_2508_16344.DoubleCosetH23

/-!
# Double-Coset `H₃₂` Classification and Global Transversal Classification

This module completes the double-coset classification framework of Section 5 of Altaf Alshuhail
(`arXiv:2508.16344v1`), proving the repaired fixed-component classification over `H₃₂` (fixing
`C₂` and permuting `C₁`), the global transversal classification theorems over `H₂₃` and `H₃₂`,
and explicit joint-satisfiability instantiations for every `m : ℕ`.

## Main declarations

- **Fixed-component double-coset family and classification over `H₃₂`**:
  `Papers.arxiv_2508_16344.doubleCosetFamilyH32`,
  `Papers.arxiv_2508_16344.doubleCosetFamilyH32_isSymplecticSelfOrthogonal`,
  `Papers.arxiv_2508_16344.isPermutationEquivalent_doubleCosetFamilyH32_iff`,
  `Papers.arxiv_2508_16344.not_isPermutationEquivalent_doubleCosetFamilyH32`,
  `Papers.arxiv_2508_16344.doubleCosetFamilyH32_injective`,
  `existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_assemble_perm`
  (in `Papers.arxiv_2508_16344`),
  `Papers.arxiv_2508_16344.existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_of_comp`,
  `Papers.arxiv_2508_16344.natCard_range_doubleCosetFamilyH32`,
  `Papers.arxiv_2508_16344.h32_doubleCoset_classification`,
  `Papers.arxiv_2508_16344.doubleCosetFinsetH32`, and
  `Papers.arxiv_2508_16344.h32_doubleCoset_finset_classification`.
- **Global classification over component transversals**:
  `Papers.arxiv_2508_16344.exists_symplecticSO_transversal`,
  `Papers.arxiv_2508_16344.exists_linearCode_transversal`,
  `Papers.arxiv_2508_16344.h23_symplecticSO_classification`,
  `Papers.arxiv_2508_16344.h32_symplecticSO_classification`,
  `Papers.arxiv_2508_16344.exists_h23_symplecticSO_classification`, and
  `Papers.arxiv_2508_16344.exists_h32_symplecticSO_classification`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`), `\label{Hclass}`:
  - `\label{H23SDR}` (lines 933–946), repaired `z = 32` case (`h32_doubleCoset_classification`,
    `h32_doubleCoset_finset_classification`).
  - Unlabelled Corollary (lines 949–957): global union classification over inequivalent component
    codes (`h23_symplecticSO_classification`, `h32_symplecticSO_classification`).

## Formalization Notes

1. **`\label{H23SDR}` (`arXiv:2508.16344v1`, lines 933–946) for `z = 32`**: The displayed family
   `S_{C_a, C_b} = {a C_a + b σ_i(C_b) | 1 ≤ i ≤ r}` fixes `C_a` and permutes `C_b` across
   `\mathrm{Aut}(C_a) \backslash S_n / \mathrm{Aut}(C_b)`. For `H₃₂`, symplectic
   self-orthogonality depends on `C_b` and coordinate permutations need not preserve the
   symplectic form (`ClassificationErrata.lean`, `erratum_h23sdr_h32_counterexample`). Here we
   prove the repaired `H₃₂` theorem fixing `C₂` and permuting `C₁` across
   `\mathrm{Aut}(C₂) \backslash S_{2m} / \mathrm{Aut}(C₁)` (`h32_doubleCoset_classification`,
   `h32_doubleCoset_finset_classification`).
2. **Unlabelled Section 5 Corollary (`arXiv:2508.16344v1`, lines 949–957)**: Restricting both
   `L_a` and `L_b` to symplectic self-orthogonal codes bounds every generated code by cardinality
   `6 ^ m`, omitting symplectic self-orthogonal `H_z`-codes whose unconstrained summand has larger
   cardinality (`ClassificationErrata.lean`, `erratum_sec5_corollary_h23_counterexample` and
   `erratum_sec5_corollary_h32_counterexample`). Here we prove the repaired classification
   theorems (`h23_symplecticSO_classification`, `h32_symplecticSO_classification`) in which the
   unconstrained summand ranges over a complete transversal of all linear codes of length `2 * m`.
-/

@[expose] public section

namespace Papers.arxiv_2508_16344

/-! ### Part 1: Double-Coset Code Family and Fixed-Component Classification over `H₃₂` -/

section H32Family

private lemma perm_eq_assemble_perm_left {z : OrderSixKind} {n : ℕ}
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)} {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)}
    {D : HzCode z n} {α β : Equiv.Perm (Fin n)}
    (hα : permLinearCode α (compA D) = C₁) (hβ : permLinearCode β (compB D) = C₂) :
    D.perm β = assemble (permLinearCode (β * α⁻¹) C₁) C₂ := by
  calc
    D.perm β = (assemble (compA D) (compB D)).perm β := by rw [assemble_compA_compB]
    _ = assemble (permLinearCode β (compA D)) (permLinearCode β (compB D)) :=
        HzCode.perm_assemble β (compA D) (compB D)
    _ = assemble (permLinearCode β (permLinearCode α⁻¹ C₁)) C₂ := by
        rw [hβ, ← hα, permLinearCode_inv_permLinearCode]
    _ = assemble (permLinearCode (β * α⁻¹) C₁) C₂ := by rw [permLinearCode_mul]

/-- The double-coset family of `H₃₂`-codes `q ↦ a (rep q)(C₁) ⊕ b C₂` indexed by
`DoubleCoset.Quotient (permAut C₂ : Set _) (permAut C₁ : Set _)`. -/
def doubleCosetFamilyH32 {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n)))) : HzCode .h32 n :=
  assemble (permLinearCode (rep q) C₁) C₂

/-- Definitional unfolding of `doubleCosetFamilyH32`. -/
lemma doubleCosetFamilyH32_def {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n)) :
    doubleCosetFamilyH32 C₁ C₂ rep =
      fun q ↦ assemble (z := .h32) (permLinearCode (rep q) C₁) C₂ := rfl

@[simp, grind =]
lemma doubleCosetFamilyH32_apply {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n)))) :
    doubleCosetFamilyH32 C₁ C₂ rep q = assemble (permLinearCode (rep q) C₁) C₂ := rfl

section H32FamilyProps

variable {n : ℕ} {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
  {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)}
  {rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
    (permAut C₁ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n)}

/-- Binary component of `doubleCosetFamilyH32 C₁ C₂ rep q`. -/
lemma compA_doubleCosetFamilyH32 (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n)))) :
    compA (doubleCosetFamilyH32 C₁ C₂ rep q) = permLinearCode (rep q) C₁ := by simp

/-- Ternary component of `doubleCosetFamilyH32 C₁ C₂ rep q`. -/
lemma compB_doubleCosetFamilyH32 (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n)))) :
    compB (doubleCosetFamilyH32 C₁ C₂ rep q) = C₂ := by simp

/-- Binary component of `doubleCosetFamilyH32 C₁ C₂ rep q` is permutation equivalent to `C₁`. -/
lemma isPermutationEquivalent_compA_doubleCosetFamilyH32
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)) (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n))
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n))) → Equiv.Perm (Fin n))
    (q : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n)))) :
    TauCeti.IsPermutationEquivalent (compA (doubleCosetFamilyH32 C₁ C₂ rep q)) C₁ := by
  rw [compA_doubleCosetFamilyH32, isPermutationEquivalent_iff_exists_permLinearCode]
  exact ⟨(rep q)⁻¹, permLinearCode_inv_permLinearCode (rep q) C₁⟩

/-- Two members of `doubleCosetFamilyH32 C₁ C₂ rep` for a double-coset section `rep` are
permutation equivalent if and only if their double-coset indices are equal. -/
theorem isPermutationEquivalent_doubleCosetFamilyH32_iff
    (hrep : ∀ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep q) = q)
    {q₁ q₂ : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n)))} :
    (doubleCosetFamilyH32 C₁ C₂ rep q₁).IsPermutationEquivalent
        (doubleCosetFamilyH32 C₁ C₂ rep q₂) ↔ q₁ = q₂ := by
  rw [doubleCosetFamilyH32_apply, doubleCosetFamilyH32_apply,
    isPermutationEquivalent_assemble_perm_left_iff, hrep q₁, hrep q₂]

/-- Distinct indices in `doubleCosetFamilyH32 C₁ C₂ rep` yield permutation-inequivalent
`H₃₂`-codes. -/
theorem not_isPermutationEquivalent_doubleCosetFamilyH32
    (hrep : ∀ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep q) = q)
    {q₁ q₂ : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
      (permAut C₁ : Set (Equiv.Perm (Fin n)))} (hne : q₁ ≠ q₂) :
    ¬ (doubleCosetFamilyH32 C₁ C₂ rep q₁).IsPermutationEquivalent
        (doubleCosetFamilyH32 C₁ C₂ rep q₂) :=
  mt (isPermutationEquivalent_doubleCosetFamilyH32_iff hrep).mp hne

/-- `doubleCosetFamilyH32 C₁ C₂ rep` is injective when `rep` is a section of `DoubleCoset.mk`. -/
theorem doubleCosetFamilyH32_injective
    (hrep : ∀ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep q) = q) :
    Function.Injective (doubleCosetFamilyH32 C₁ C₂ rep) := fun q₁ _ h ↦
  (isPermutationEquivalent_doubleCosetFamilyH32_iff hrep).mp
    (h ▸ HzCode.IsPermutationEquivalent.refl (doubleCosetFamilyH32 C₁ C₂ rep q₁))

/-- Every code `assemble (permLinearCode τ C₁) C₂` is permutation equivalent to a unique member of
`doubleCosetFamilyH32 C₁ C₂ rep`. -/
theorem existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_assemble_perm
    (hrep : ∀ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep q) = q)
    (τ : Equiv.Perm (Fin n)) :
    ∃! q, (assemble (z := .h32) (permLinearCode τ C₁) C₂).IsPermutationEquivalent
      (doubleCosetFamilyH32 C₁ C₂ rep q) := by
  refine ⟨DoubleCoset.mk (permAut C₂) (permAut C₁) τ, ?_, ?_⟩
  · dsimp only
    rw [doubleCosetFamilyH32_apply, isPermutationEquivalent_assemble_perm_left_iff, hrep]
  · intro q hq
    rw [doubleCosetFamilyH32_apply, isPermutationEquivalent_assemble_perm_left_iff, hrep] at hq
    exact hq.symm

/-- Every `H₃₂`-code `D` whose binary and ternary components are permutation equivalent to `C₁`
and `C₂` is permutation equivalent to a unique member of `doubleCosetFamilyH32 C₁ C₂ rep`. -/
theorem existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_of_comp
    (hrep : ∀ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep q) = q)
    {D : HzCode .h32 n} (hA : TauCeti.IsPermutationEquivalent (compA D) C₁)
    (hB : TauCeti.IsPermutationEquivalent (compB D) C₂) :
    ∃! q, D.IsPermutationEquivalent (doubleCosetFamilyH32 C₁ C₂ rep q) := by
  obtain ⟨α, hα⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hA
  obtain ⟨β, hβ⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hB
  have hstep : D.IsPermutationEquivalent (assemble (permLinearCode (β * α⁻¹) C₁) C₂) :=
    HzCode.isPermutationEquivalent_iff.mpr ⟨β, perm_eq_assemble_perm_left hα hβ⟩
  have hiff : ∀ E : HzCode .h32 n, D.IsPermutationEquivalent E ↔
      (assemble (z := .h32) (permLinearCode (β * α⁻¹) C₁) C₂).IsPermutationEquivalent E :=
    fun _ ↦ ⟨fun h ↦ hstep.symm.trans h, fun h ↦ hstep.trans h⟩
  simpa only [hiff] using
    existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_assemble_perm hrep (β * α⁻¹)

/-- The number of codes in the range of `doubleCosetFamilyH32 C₁ C₂ rep` equals the double-coset
cardinality `Nat.card (DoubleCoset.Quotient (permAut C₂ : Set _) (permAut C₁ : Set _))`. -/
theorem natCard_range_doubleCosetFamilyH32
    (hrep : ∀ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep q) = q) :
    Nat.card (Set.range (doubleCosetFamilyH32 C₁ C₂ rep)) =
      Nat.card (DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin n)))
        (permAut C₁ : Set (Equiv.Perm (Fin n)))) :=
  (Nat.card_congr
    (Equiv.ofInjective (doubleCosetFamilyH32 C₁ C₂ rep)
      (doubleCosetFamilyH32_injective hrep))).symm

end H32FamilyProps

/-- Every code in `doubleCosetFamilyH32 C₁ C₂ rep` is symplectic self-orthogonal when `C₂` is
ternary symplectic self-orthogonal. -/
theorem doubleCosetFamilyH32_isSymplecticSelfOrthogonal {m : ℕ}
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))} (hC₂ : IsSymplecticSelfOrthogonal C₂)
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))
      (permAut C₁ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)))
    (q : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))
      (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))) :
    (doubleCosetFamilyH32 C₁ C₂ rep q).IsSymplecticSelfOrthogonal :=
  h32_isSymplecticSelfOrthogonal_assemble_perm C₁ hC₂ (rep q)

/-- Repaired double-coset classification of symplectic self-orthogonal `H₃₂`-codes of length
`2 * m` for a binary linear code `C₁`, ternary symplectic self-orthogonal code `C₂`, and
double-coset transversal `rep` of `permAut C₂ \ Perm (Fin (2 * m)) / permAut C₁`. -/
theorem h32_doubleCoset_classification {m : ℕ}
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))) (hC₂ : IsSymplecticSelfOrthogonal C₂)
    (rep : DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))
      (permAut C₁ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)))
    (hrep : ∀ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep q) = q) :
    (∀ q, (doubleCosetFamilyH32 C₁ C₂ rep q).IsSymplecticSelfOrthogonal) ∧
      (∀ q, TauCeti.IsPermutationEquivalent (compA (doubleCosetFamilyH32 C₁ C₂ rep q)) C₁ ∧
        compB (doubleCosetFamilyH32 C₁ C₂ rep q) = C₂) ∧
      (∀ q₁ q₂, q₁ ≠ q₂ →
        ¬ (doubleCosetFamilyH32 C₁ C₂ rep q₁).IsPermutationEquivalent
            (doubleCosetFamilyH32 C₁ C₂ rep q₂)) ∧
      (∀ τ : Equiv.Perm (Fin (2 * m)),
        ∃! q, (assemble (z := .h32) (permLinearCode τ C₁) C₂).IsPermutationEquivalent
          (doubleCosetFamilyH32 C₁ C₂ rep q)) ∧
      (∀ D : HzCode .h32 (2 * m),
        TauCeti.IsPermutationEquivalent (compA D) C₁ →
          TauCeti.IsPermutationEquivalent (compB D) C₂ →
            ∃! q, D.IsPermutationEquivalent (doubleCosetFamilyH32 C₁ C₂ rep q)) ∧
      Nat.card (Set.range (doubleCosetFamilyH32 C₁ C₂ rep)) =
        Nat.card (DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))
          (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))) :=
  ⟨doubleCosetFamilyH32_isSymplecticSelfOrthogonal C₁ hC₂ rep,
    fun q ↦ ⟨isPermutationEquivalent_compA_doubleCosetFamilyH32 C₁ C₂ rep q,
      compB_doubleCosetFamilyH32 C₁ C₂ rep q⟩,
    fun _ _ hne ↦ not_isPermutationEquivalent_doubleCosetFamilyH32 hrep hne,
    existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_assemble_perm hrep,
    fun _ hA hB ↦ existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_of_comp hrep hA hB,
    natCard_range_doubleCosetFamilyH32 hrep⟩

/-- The finite set `S'_{C₁, C₂} = {a σ(C₁) ⊕ b C₂ | σ ∈ s}` of `H₃₂`-codes attached to a finite
set `s` of coordinate permutations. -/
noncomputable def doubleCosetFinsetH32 {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) (s : Finset (Equiv.Perm (Fin n))) :
    Finset (HzCode .h32 n) := by
  classical
  exact s.image fun σ ↦ assemble (permLinearCode σ C₁) C₂

@[simp]
lemma mem_doubleCosetFinsetH32 {n : ℕ} {C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)} {s : Finset (Equiv.Perm (Fin n))}
    {E : HzCode .h32 n} :
    E ∈ doubleCosetFinsetH32 C₁ C₂ s ↔
      ∃ σ ∈ s, assemble (z := .h32) (permLinearCode σ C₁) C₂ = E := by
  classical
  simp [doubleCosetFinsetH32]

@[simp]
lemma coe_doubleCosetFinsetH32 {n : ℕ} (C₁ : TauCeti.LinearCode (ZMod 2) (Fin n))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin n)) (s : Finset (Equiv.Perm (Fin n))) :
    (doubleCosetFinsetH32 C₁ C₂ s : Set (HzCode .h32 n)) =
      (fun σ ↦ assemble (z := .h32) (permLinearCode σ C₁) C₂) ''
        (s : Set (Equiv.Perm (Fin n))) := by
  ext E
  simp

/-- Repaired finite-set formulation of the double-coset classification over `H₃₂` for any finite
system `s` of distinct representatives of `permAut C₂ \ Perm (Fin (2 * m)) / permAut C₁`. -/
theorem h32_doubleCoset_finset_classification {m : ℕ}
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))) (hC₂ : IsSymplecticSelfOrthogonal C₂)
    (s : Finset (Equiv.Perm (Fin (2 * m))))
    (hs : Set.BijOn (DoubleCoset.mk (permAut C₂) (permAut C₁))
      (s : Set (Equiv.Perm (Fin (2 * m)))) Set.univ) :
    (∀ E ∈ doubleCosetFinsetH32 C₁ C₂ s, E.IsSymplecticSelfOrthogonal) ∧
      (∀ E ∈ doubleCosetFinsetH32 C₁ C₂ s,
        TauCeti.IsPermutationEquivalent (compA E) C₁ ∧ compB E = C₂) ∧
      ((doubleCosetFinsetH32 C₁ C₂ s : Set (HzCode .h32 (2 * m))).Pairwise
        fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) ∧
      (∀ D : HzCode .h32 (2 * m),
        TauCeti.IsPermutationEquivalent (compA D) C₁ →
          TauCeti.IsPermutationEquivalent (compB D) C₂ →
            ∃! E, E ∈ doubleCosetFinsetH32 C₁ C₂ s ∧ D.IsPermutationEquivalent E) ∧
      (doubleCosetFinsetH32 C₁ C₂ s).card =
        Nat.card (DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))
          (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))) := by
  classical
  have hinj : Set.InjOn (fun σ ↦ assemble (z := .h32) (permLinearCode σ C₁) C₂)
      (s : Set (Equiv.Perm (Fin (2 * m)))) := fun σ₁ hσ₁ σ₂ hσ₂ hEq ↦ by
    dsimp only at hEq
    have hEqv : (assemble (z := .h32) (permLinearCode σ₁ C₁) C₂).IsPermutationEquivalent
        (assemble (permLinearCode σ₂ C₁) C₂) := by rw [hEq]
    exact hs.injOn hσ₁ hσ₂ (isPermutationEquivalent_assemble_perm_left_iff.mp hEqv)
  have hpw : ((doubleCosetFinsetH32 C₁ C₂ s : Set (HzCode .h32 (2 * m))).Pairwise
      fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) := by
    intro E₁ hE₁ E₂ hE₂ hne hEqv
    rcases mem_doubleCosetFinsetH32.mp hE₁ with ⟨σ₁, hσ₁, rfl⟩
    rcases mem_doubleCosetFinsetH32.mp hE₂ with ⟨σ₂, hσ₂, rfl⟩
    exact hne (congrArg (fun σ ↦ assemble (permLinearCode σ C₁) C₂)
      (hs.injOn hσ₁ hσ₂ (isPermutationEquivalent_assemble_perm_left_iff.mp hEqv)))
  refine ⟨?_, ?_, hpw, ?_, ?_⟩
  · intro E hE
    rcases mem_doubleCosetFinsetH32.mp hE with ⟨σ, _, rfl⟩
    exact h32_isSymplecticSelfOrthogonal_assemble_perm C₁ hC₂ σ
  · intro E hE
    rcases mem_doubleCosetFinsetH32.mp hE with ⟨σ, _, rfl⟩
    rw [compA_assemble, compB_assemble, isPermutationEquivalent_iff_exists_permLinearCode]
    exact ⟨⟨σ⁻¹, permLinearCode_inv_permLinearCode σ C₁⟩, rfl⟩
  · intro D hA hB
    obtain ⟨α, hα⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hA
    obtain ⟨β, hβ⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp hB
    obtain ⟨σ, hσs, hσmk⟩ := hs.surjOn
      (Set.mem_univ (DoubleCoset.mk (permAut C₂) (permAut C₁) (β * α⁻¹)))
    have hD_eqv : D.IsPermutationEquivalent (assemble (permLinearCode σ C₁) C₂) :=
      (HzCode.isPermutationEquivalent_iff.mpr ⟨β, perm_eq_assemble_perm_left hα hβ⟩).trans
        (isPermutationEquivalent_assemble_perm_left_iff.mpr hσmk.symm)
    have hmem : assemble (permLinearCode σ C₁) C₂ ∈ doubleCosetFinsetH32 C₁ C₂ s :=
      mem_doubleCosetFinsetH32.mpr ⟨σ, hσs, rfl⟩
    refine ⟨assemble (permLinearCode σ C₁) C₂, ⟨hmem, hD_eqv⟩, fun E' ⟨hE's, hDE'⟩ ↦ ?_⟩
    by_contra hne
    exact hpw hE's hmem hne (hDE'.symm.trans hD_eqv)
  · change (s.image fun σ ↦ assemble (z := .h32) (permLinearCode σ C₁) C₂).card = _
    rw [Finset.card_image_of_injOn hinj, card_eq_natCard_of_bijOn hs]

end H32Family

/-! ### Part 2: Global Classification Across Component Transversals -/

section GlobalClassification

private lemma exists_pred_transversal {R : Type*} [Semiring R] {n : ℕ}
    (P : TauCeti.LinearCode R (Fin n) → Prop) :
    ∃ L : Set (TauCeti.LinearCode R (Fin n)),
      (∀ C ∈ L, P C) ∧
      (L.Pairwise fun C₁ C₂ ↦ ¬ TauCeti.IsPermutationEquivalent C₁ C₂) ∧
      (∀ C : TauCeti.LinearCode R (Fin n), P C →
        ∃ C' ∈ L, TauCeti.IsPermutationEquivalent C C') := by
  let s : Setoid {C : TauCeti.LinearCode R (Fin n) // P C} :=
    { r := fun x y ↦ TauCeti.IsPermutationEquivalent x.1 y.1
      iseqv := ⟨fun x ↦ .refl x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  refine ⟨Set.range (fun q : Quotient s ↦ (Quotient.out q).1), ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (Quotient.out q).2
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hEqv
    apply hne
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hEqv
    rw [hq]
  · intro C hPC
    let q : Quotient s := Quotient.mk s ⟨C, hPC⟩
    exact ⟨(Quotient.out q).1, ⟨q, rfl⟩, Quotient.exact (Quotient.out_eq q).symm⟩

/-- Every length `2 * m` over a commutative ring `R` admits a complete set of
permutation-inequivalent symplectic self-orthogonal linear codes. -/
theorem exists_symplecticSO_transversal (R : Type*) [CommRing R] (m : ℕ) :
    ∃ L : Set (TauCeti.LinearCode R (Fin (2 * m))),
      (∀ C ∈ L, IsSymplecticSelfOrthogonal C) ∧
      (L.Pairwise fun C₁ C₂ ↦ ¬ TauCeti.IsPermutationEquivalent C₁ C₂) ∧
      (∀ C : TauCeti.LinearCode R (Fin (2 * m)), IsSymplecticSelfOrthogonal C →
        ∃ C' ∈ L, TauCeti.IsPermutationEquivalent C C') :=
  exists_pred_transversal IsSymplecticSelfOrthogonal

/-- Every length `n` over a semiring `R` admits a complete set of permutation-inequivalent linear
codes. -/
theorem exists_linearCode_transversal (R : Type*) [Semiring R] (n : ℕ) :
    ∃ L : Set (TauCeti.LinearCode R (Fin n)),
      (L.Pairwise fun C₁ C₂ ↦ ¬ TauCeti.IsPermutationEquivalent C₁ C₂) ∧
      (∀ C : TauCeti.LinearCode R (Fin n), ∃ C' ∈ L, TauCeti.IsPermutationEquivalent C C') := by
  obtain ⟨L, _, hpw, hcomp⟩ := exists_pred_transversal (R := R) (n := n) (fun _ ↦ True)
  exact ⟨L, hpw, fun C ↦ hcomp C trivial⟩

/-- Global double-coset classification of symplectic self-orthogonal `H₂₃`-codes of length
`2 * m`: if `L_a` is a complete set of permutation-inequivalent binary symplectic self-orthogonal
codes and `L_b` is a complete set of permutation-inequivalent ternary linear codes, then the union
of `Set.range (doubleCosetFamilyH23 C₁ C₂ (rep C₁ C₂))` over `C₁ ∈ L_a, C₂ ∈ L_b` consists of
symplectic self-orthogonal `H₂₃`-codes, is pairwise permutation-inequivalent, and represents every
symplectic self-orthogonal `H₂₃`-code of length `2 * m` uniquely up to permutation equivalence. -/
theorem h23_symplecticSO_classification {m : ℕ}
    (L_a : Set (TauCeti.LinearCode (ZMod 2) (Fin (2 * m))))
    (hLa_so : ∀ C₁ ∈ L_a, IsSymplecticSelfOrthogonal C₁)
    (hLa_pw : L_a.Pairwise fun C₁ C₁' ↦ ¬ TauCeti.IsPermutationEquivalent C₁ C₁')
    (hLa_complete : ∀ C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)),
      IsSymplecticSelfOrthogonal C₁ → ∃ C₁' ∈ L_a, TauCeti.IsPermutationEquivalent C₁ C₁')
    (L_b : Set (TauCeti.LinearCode (ZMod 3) (Fin (2 * m))))
    (hLb_pw : L_b.Pairwise fun C₂ C₂' ↦ ¬ TauCeti.IsPermutationEquivalent C₂ C₂')
    (hLb_complete : ∀ C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)),
      ∃ C₂' ∈ L_b, TauCeti.IsPermutationEquivalent C₂ C₂')
    (rep : ∀ (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
        (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))),
      DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))
        (permAut C₂ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)))
    (hrep : ∀ C₁ C₂ q, DoubleCoset.mk (permAut C₁) (permAut C₂) (rep C₁ C₂ q) = q) :
    let U : Set (HzCode .h23 (2 * m)) :=
      ⋃ C₁ ∈ L_a, ⋃ C₂ ∈ L_b, Set.range (doubleCosetFamilyH23 C₁ C₂ (rep C₁ C₂))
    (∀ E ∈ U, E.IsSymplecticSelfOrthogonal) ∧
      (U.Pairwise fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) ∧
      (∀ D : HzCode .h23 (2 * m), D.IsSymplecticSelfOrthogonal →
        ∃! E, E ∈ U ∧ D.IsPermutationEquivalent E) := by
  intro U
  have hpw : U.Pairwise fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂ := by
    intro E₁ hE₁ E₂ hE₂ hne hEqv
    simp only [U, Set.mem_iUnion, Set.mem_range] at hE₁ hE₂
    rcases hE₁ with ⟨C₁, hC₁, C₂, hC₂, q₁, rfl⟩
    rcases hE₂ with ⟨C₁', hC₁', C₂', hC₂', q₂, rfl⟩
    rw [doubleCosetFamilyH23_apply, doubleCosetFamilyH23_apply,
      HzCode.isPermutationEquivalent_assemble_iff] at hEqv
    rcases hEqv with ⟨π, hπ₁, hπ₂⟩
    have hC₁_eq : C₁ = C₁' := by
      by_contra hne₁
      exact hLa_pw hC₁ hC₁' hne₁
        (isPermutationEquivalent_iff_exists_permLinearCode.mpr ⟨π, hπ₁⟩)
    subst hC₁_eq
    have hC₂_eq : C₂ = C₂' := by
      by_contra hne₂
      refine hLb_pw hC₂ hC₂' hne₂ (isPermutationEquivalent_iff_exists_permLinearCode.mpr
        ⟨(rep C₁ C₂' q₂)⁻¹ * π * rep C₁ C₂ q₁, ?_⟩)
      rw [permLinearCode_mul, permLinearCode_mul, hπ₂, permLinearCode_inv_permLinearCode]
    subst hC₂_eq
    have hq_eq : q₁ = q₂ :=
      (isPermutationEquivalent_doubleCosetFamilyH23_iff (hrep C₁ C₂)).mp
        (HzCode.isPermutationEquivalent_assemble_iff.mpr ⟨π, hπ₁, hπ₂⟩)
    exact hne (congrArg (doubleCosetFamilyH23 C₁ C₂ (rep C₁ C₂)) hq_eq)
  refine ⟨?_, hpw, ?_⟩
  · intro E hE
    simp only [U, Set.mem_iUnion, Set.mem_range] at hE
    rcases hE with ⟨C₁, hC₁, C₂, _, q, rfl⟩
    exact doubleCosetFamilyH23_isSymplecticSelfOrthogonal (hLa_so C₁ hC₁) C₂ (rep C₁ C₂) q
  · intro D hD
    obtain ⟨C₁, hC₁, heqvA⟩ :=
      hLa_complete (compA D) ((h23_isSymplecticSelfOrthogonal_iff D).mp hD)
    obtain ⟨C₂, hC₂, heqvB⟩ := hLb_complete (compB D)
    obtain ⟨q, hDq, _⟩ :=
      existsUnique_isPermutationEquivalent_doubleCosetFamilyH23_of_comp
        (hrep C₁ C₂) heqvA heqvB
    have hmem : doubleCosetFamilyH23 C₁ C₂ (rep C₁ C₂) q ∈ U := by
      simp only [U, Set.mem_iUnion, Set.mem_range]
      exact ⟨C₁, hC₁, C₂, hC₂, q, rfl⟩
    refine ⟨doubleCosetFamilyH23 C₁ C₂ (rep C₁ C₂) q, ⟨hmem, hDq⟩, fun E' ⟨hE'U, hDE'⟩ ↦ ?_⟩
    by_contra hne
    exact hpw hE'U hmem hne (hDE'.symm.trans hDq)

/-- Global double-coset classification of symplectic self-orthogonal `H₃₂`-codes of length
`2 * m`: if `L_a` is a complete set of permutation-inequivalent binary linear codes and `L_b` is a
complete set of permutation-inequivalent ternary symplectic self-orthogonal codes, then the union
of `Set.range (doubleCosetFamilyH32 C₁ C₂ (rep C₁ C₂))` over `C₁ ∈ L_a, C₂ ∈ L_b` consists of
symplectic self-orthogonal `H₃₂`-codes, is pairwise permutation-inequivalent, and represents every
symplectic self-orthogonal `H₃₂`-code of length `2 * m` uniquely up to permutation equivalence. -/
theorem h32_symplecticSO_classification {m : ℕ}
    (L_a : Set (TauCeti.LinearCode (ZMod 2) (Fin (2 * m))))
    (hLa_pw : L_a.Pairwise fun C₁ C₁' ↦ ¬ TauCeti.IsPermutationEquivalent C₁ C₁')
    (hLa_complete : ∀ C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)),
      ∃ C₁' ∈ L_a, TauCeti.IsPermutationEquivalent C₁ C₁')
    (L_b : Set (TauCeti.LinearCode (ZMod 3) (Fin (2 * m))))
    (hLb_so : ∀ C₂ ∈ L_b, IsSymplecticSelfOrthogonal C₂)
    (hLb_pw : L_b.Pairwise fun C₂ C₂' ↦ ¬ TauCeti.IsPermutationEquivalent C₂ C₂')
    (hLb_complete : ∀ C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)),
      IsSymplecticSelfOrthogonal C₂ → ∃ C₂' ∈ L_b, TauCeti.IsPermutationEquivalent C₂ C₂')
    (rep : ∀ (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
        (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))),
      DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))
        (permAut C₁ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)))
    (hrep : ∀ C₁ C₂ q, DoubleCoset.mk (permAut C₂) (permAut C₁) (rep C₁ C₂ q) = q) :
    let U : Set (HzCode .h32 (2 * m)) :=
      ⋃ C₁ ∈ L_a, ⋃ C₂ ∈ L_b, Set.range (doubleCosetFamilyH32 C₁ C₂ (rep C₁ C₂))
    (∀ E ∈ U, E.IsSymplecticSelfOrthogonal) ∧
      (U.Pairwise fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) ∧
      (∀ D : HzCode .h32 (2 * m), D.IsSymplecticSelfOrthogonal →
        ∃! E, E ∈ U ∧ D.IsPermutationEquivalent E) := by
  intro U
  have hpw : U.Pairwise fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂ := by
    intro E₁ hE₁ E₂ hE₂ hne hEqv
    simp only [U, Set.mem_iUnion, Set.mem_range] at hE₁ hE₂
    rcases hE₁ with ⟨C₁, hC₁, C₂, hC₂, q₁, rfl⟩
    rcases hE₂ with ⟨C₁', hC₁', C₂', hC₂', q₂, rfl⟩
    rw [doubleCosetFamilyH32_apply, doubleCosetFamilyH32_apply,
      HzCode.isPermutationEquivalent_assemble_iff] at hEqv
    rcases hEqv with ⟨π, hπ₁, hπ₂⟩
    have hC₂_eq : C₂ = C₂' := by
      by_contra hne₂
      exact hLb_pw hC₂ hC₂' hne₂
        (isPermutationEquivalent_iff_exists_permLinearCode.mpr ⟨π, hπ₂⟩)
    subst hC₂_eq
    have hC₁_eq : C₁ = C₁' := by
      by_contra hne₁
      refine hLa_pw hC₁ hC₁' hne₁ (isPermutationEquivalent_iff_exists_permLinearCode.mpr
        ⟨(rep C₁' C₂ q₂)⁻¹ * π * rep C₁ C₂ q₁, ?_⟩)
      rw [permLinearCode_mul, permLinearCode_mul, hπ₁, permLinearCode_inv_permLinearCode]
    subst hC₁_eq
    have hq_eq : q₁ = q₂ :=
      (isPermutationEquivalent_doubleCosetFamilyH32_iff (hrep C₁ C₂)).mp
        (HzCode.isPermutationEquivalent_assemble_iff.mpr ⟨π, hπ₁, hπ₂⟩)
    exact hne (congrArg (doubleCosetFamilyH32 C₁ C₂ (rep C₁ C₂)) hq_eq)
  refine ⟨?_, hpw, ?_⟩
  · intro E hE
    simp only [U, Set.mem_iUnion, Set.mem_range] at hE
    rcases hE with ⟨C₁, _, C₂, hC₂, q, rfl⟩
    exact doubleCosetFamilyH32_isSymplecticSelfOrthogonal C₁ (hLb_so C₂ hC₂) (rep C₁ C₂) q
  · intro D hD
    obtain ⟨C₁, hC₁, heqvA⟩ := hLa_complete (compA D)
    obtain ⟨C₂, hC₂, heqvB⟩ :=
      hLb_complete (compB D) ((h32_isSymplecticSelfOrthogonal_iff D).mp hD)
    obtain ⟨q, hDq, _⟩ :=
      existsUnique_isPermutationEquivalent_doubleCosetFamilyH32_of_comp
        (hrep C₁ C₂) heqvA heqvB
    have hmem : doubleCosetFamilyH32 C₁ C₂ (rep C₁ C₂) q ∈ U := by
      simp only [U, Set.mem_iUnion, Set.mem_range]
      exact ⟨C₁, hC₁, C₂, hC₂, q, rfl⟩
    refine ⟨doubleCosetFamilyH32 C₁ C₂ (rep C₁ C₂) q, ⟨hmem, hDq⟩, fun E' ⟨hE'U, hDE'⟩ ↦ ?_⟩
    by_contra hne
    exact hpw hE'U hmem hne (hDE'.symm.trans hDq)

/-- For every `m : ℕ`, there exists a complete transversal `U` of permutation-inequivalent
symplectic self-orthogonal `H₂₃`-codes of length `2 * m` satisfying the hypotheses of
`h23_symplecticSO_classification`. -/
theorem exists_h23_symplecticSO_classification (m : ℕ) :
    ∃ U : Set (HzCode .h23 (2 * m)),
      (∀ E ∈ U, E.IsSymplecticSelfOrthogonal) ∧
      (U.Pairwise fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) ∧
      (∀ D : HzCode .h23 (2 * m), D.IsSymplecticSelfOrthogonal →
        ∃! E, E ∈ U ∧ D.IsPermutationEquivalent E) := by
  obtain ⟨L_a, hLa_so, hLa_pw, hLa_comp⟩ := exists_symplecticSO_transversal (ZMod 2) m
  obtain ⟨L_b, hLb_pw, hLb_comp⟩ := exists_linearCode_transversal (ZMod 3) (2 * m)
  let rep : ∀ (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
      (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))),
      DoubleCoset.Quotient (permAut C₁ : Set (Equiv.Perm (Fin (2 * m))))
        (permAut C₂ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)) :=
    fun _ _ q ↦ Quotient.out q
  refine ⟨⋃ C₁ ∈ L_a, ⋃ C₂ ∈ L_b, Set.range (doubleCosetFamilyH23 C₁ C₂ (rep C₁ C₂)), ?_⟩
  exact h23_symplecticSO_classification L_a hLa_so hLa_pw hLa_comp L_b hLb_pw hLb_comp rep
    fun C₁ C₂ q ↦ DoubleCoset.out_eq' q

/-- For every `m : ℕ`, there exists a complete transversal `U` of permutation-inequivalent
symplectic self-orthogonal `H₃₂`-codes of length `2 * m` satisfying the hypotheses of
`h32_symplecticSO_classification`. -/
theorem exists_h32_symplecticSO_classification (m : ℕ) :
    ∃ U : Set (HzCode .h32 (2 * m)),
      (∀ E ∈ U, E.IsSymplecticSelfOrthogonal) ∧
      (U.Pairwise fun E₁ E₂ ↦ ¬ E₁.IsPermutationEquivalent E₂) ∧
      (∀ D : HzCode .h32 (2 * m), D.IsSymplecticSelfOrthogonal →
        ∃! E, E ∈ U ∧ D.IsPermutationEquivalent E) := by
  obtain ⟨L_a, hLa_pw, hLa_comp⟩ := exists_linearCode_transversal (ZMod 2) (2 * m)
  obtain ⟨L_b, hLb_so, hLb_pw, hLb_comp⟩ := exists_symplecticSO_transversal (ZMod 3) m
  let rep : ∀ (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
      (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))),
      DoubleCoset.Quotient (permAut C₂ : Set (Equiv.Perm (Fin (2 * m))))
        (permAut C₁ : Set (Equiv.Perm (Fin (2 * m)))) → Equiv.Perm (Fin (2 * m)) :=
    fun _ _ q ↦ Quotient.out q
  refine ⟨⋃ C₁ ∈ L_a, ⋃ C₂ ∈ L_b, Set.range (doubleCosetFamilyH32 C₁ C₂ (rep C₁ C₂)), ?_⟩
  exact h32_symplecticSO_classification L_a hLa_pw hLa_comp L_b hLb_so hLb_pw hLb_comp rep
    fun C₁ C₂ q ↦ DoubleCoset.out_eq' q

end GlobalClassification

end Papers.arxiv_2508_16344

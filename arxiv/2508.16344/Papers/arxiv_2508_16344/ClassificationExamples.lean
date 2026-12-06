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

import Mathlib.Tactic.FinCases

/-!
# Worked Length-`2` Double-Coset Classification Example over `H₂₃`

This module formalizes the worked length-`2` double-coset enumeration example from Section 5 of
Altaf Alshuhail (`arXiv:2508.16344v1`), verifying the component codes, automorphism groups,
double-coset counts summing to `7`, and pairwise permutation-inequivalence and completeness of the
seven assembled `H₂₃`-codes.

## Main declarations

- **Component codes and automorphism subgroups**: `Papers.arxiv_2508_16344.A₁`,
  `Papers.arxiv_2508_16344.A₂`, `Papers.arxiv_2508_16344.B₁`,
  `Papers.arxiv_2508_16344.B₂`, `Papers.arxiv_2508_16344.B₃` (`A₁_def`, `A₂_def`, `B₁_def`,
  `B₂_def`, `B₃_def`), `Papers.arxiv_2508_16344.isSymplecticSelfOrthogonal_A₁` through
  `Papers.arxiv_2508_16344.isSymplecticSelfOrthogonal_B₃`, and
  `Papers.arxiv_2508_16344.permAut_A₁` through `Papers.arxiv_2508_16344.permAut_B₃`.
- **Double-coset counts and seven `H₂₃`-codes**:
  `Papers.arxiv_2508_16344.natCard_doubleCoset_A₁_B₁` through
  `Papers.arxiv_2508_16344.natCard_doubleCoset_A₂_B₃`,
  `Papers.arxiv_2508_16344.natCard_doubleCoset_example_sum`,
  `Papers.arxiv_2508_16344.exampleC₁` through `Papers.arxiv_2508_16344.exampleC₇`
  (`exampleC₁_def` through `exampleC₇_def`,
  `Papers.arxiv_2508_16344.exampleC₂_eq_assemble_perm`),
  `Papers.arxiv_2508_16344.exampleCodes_symplecticQSD_and_card`,
  `Papers.arxiv_2508_16344.exampleCodes_list_pairwise_not_isPermutationEquivalent`,
  `Papers.arxiv_2508_16344.exampleCodes_set_pairwise_not_isPermutationEquivalent`, and
  `Papers.arxiv_2508_16344.existsUnique_exampleCodes_isPermutationEquivalent`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`), Section 5:
  - Example 5.3 (lines 998–1033): enumeration of the `7` permutation-inequivalent symplectic
    self-orthogonal `H₂₃`-codes of length `2` built from `L_a = {A₁, A₂}` and
    `L_b = {B₁, B₂, B₃}` (`exampleC₁`–`exampleC₇`).

## Formalization Notes

None (Section 5 statement discrepancy counterexamples reside in
`Papers/arxiv_2508_16344/ClassificationErrata.lean`).
-/

public section

namespace Papers.arxiv_2508_16344

/-! ### Worked Classification Example of Length `2` over `H₂₃` -/

section LengthTwoExample

/-- Binary component code `A₁ = ⟨(1, 0)⟩` in `(ZMod 2)^2`. -/
@[expose] def A₁ : TauCeti.LinearCode (ZMod 2) (Fin 2) := Submodule.span (ZMod 2) {![1, 0]}

/-- Binary component code `A₂ = ⟨(1, 1)⟩` in `(ZMod 2)^2`. -/
@[expose] def A₂ : TauCeti.LinearCode (ZMod 2) (Fin 2) := Submodule.span (ZMod 2) {![1, 1]}

/-- Ternary component code `B₁ = ⟨(1, 0)⟩` in `(ZMod 3)^2`. -/
@[expose] def B₁ : TauCeti.LinearCode (ZMod 3) (Fin 2) := Submodule.span (ZMod 3) {![1, 0]}

/-- Ternary component code `B₂ = ⟨(1, 1)⟩` in `(ZMod 3)^2`. -/
@[expose] def B₂ : TauCeti.LinearCode (ZMod 3) (Fin 2) := Submodule.span (ZMod 3) {![1, 1]}

/-- Ternary component code `B₃ = ⟨(1, 2)⟩` in `(ZMod 3)^2`. -/
@[expose] def B₃ : TauCeti.LinearCode (ZMod 3) (Fin 2) := Submodule.span (ZMod 3) {![1, 2]}

lemma A₁_def : A₁ = Submodule.span (ZMod 2) {![1, 0]} := rfl
lemma A₂_def : A₂ = Submodule.span (ZMod 2) {![1, 1]} := rfl
lemma B₁_def : B₁ = Submodule.span (ZMod 3) {![1, 0]} := rfl
lemma B₂_def : B₂ = Submodule.span (ZMod 3) {![1, 1]} := rfl
lemma B₃_def : B₃ = Submodule.span (ZMod 3) {![1, 2]} := rfl

/-- `A₁ = ⟨(1, 0)⟩` is binary symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_A₁ : IsSymplecticSelfOrthogonal (m := 1) A₁ := by
  rw [A₁_def]; exact isSymplecticSelfOrthogonal_span_singleton (m := 1) (F := ZMod 2) ![1, 0]

/-- `A₂ = ⟨(1, 1)⟩` is binary symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_A₂ : IsSymplecticSelfOrthogonal (m := 1) A₂ := by
  rw [A₂_def]; exact isSymplecticSelfOrthogonal_span_singleton (m := 1) (F := ZMod 2) ![1, 1]

/-- `B₁ = ⟨(1, 0)⟩` is ternary symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_B₁ : IsSymplecticSelfOrthogonal (m := 1) B₁ := by
  rw [B₁_def]; exact isSymplecticSelfOrthogonal_span_singleton (m := 1) (F := ZMod 3) ![1, 0]

/-- `B₂ = ⟨(1, 1)⟩` is ternary symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_B₂ : IsSymplecticSelfOrthogonal (m := 1) B₂ := by
  rw [B₂_def]; exact isSymplecticSelfOrthogonal_span_singleton (m := 1) (F := ZMod 3) ![1, 1]

/-- `B₃ = ⟨(1, 2)⟩` is ternary symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_B₃ : IsSymplecticSelfOrthogonal (m := 1) B₃ := by
  rw [B₃_def]; exact isSymplecticSelfOrthogonal_span_singleton (m := 1) (F := ZMod 3) ![1, 2]

private lemma mem_span_10_iff {F : Type*} [Ring F] {v : Fin 2 → F} :
    v ∈ Submodule.span F ({![1, 0]} : Set (Fin 2 → F)) ↔ v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; simp, fun hv1 ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [hv1]

private lemma natCard_span_10 (p : ℕ) :
    Nat.card (Submodule.span (ZMod p) ({![1, 0]} : Set (Fin 2 → ZMod p))) = p := by
  let e : Submodule.span (ZMod p) ({![1, 0]} : Set (Fin 2 → ZMod p)) ≃ ZMod p :=
    ⟨fun v ↦ v.1 0, fun k ↦ ⟨![k, 0], mem_span_10_iff.mpr rfl⟩,
     fun v ↦ Subtype.ext <| funext fun i ↦ by
       have hv1 := mem_span_10_iff.mp v.2; fin_cases i <;> simp [hv1],
     fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma mem_span_11_iff {F : Type*} [Ring F] {v : Fin 2 → F} :
    v ∈ Submodule.span F ({![1, 1]} : Set (Fin 2 → F)) ↔ v 0 = v 1 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; simp, fun hv ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [hv]

private lemma zmodThree_mul_two_of_add_eq_zero :
    ∀ x y : ZMod 3, x + y = 0 → x * 2 = y := by decide

private lemma mem_B₃_iff {v : Fin 2 → ZMod 3} : v ∈ B₃ ↔ v 0 + v 1 = 0 := by
  rw [B₃_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, Matrix.cons_val_one]
    fin_cases k <;> decide
  · intro hv
    refine ⟨v 0, ?_⟩
    have hv1 : v 0 * 2 = v 1 := zmodThree_mul_two_of_add_eq_zero (v 0) (v 1) hv
    ext i; fin_cases i <;> simp [hv1]

private lemma natCard_A₁ : Nat.card A₁ = 2 := natCard_span_10 2
private lemma natCard_B₁ : Nat.card B₁ = 3 := natCard_span_10 3

private lemma natCard_span_11 (p : ℕ) :
    Nat.card (Submodule.span (ZMod p) ({![1, 1]} : Set (Fin 2 → ZMod p))) = p := by
  let e : Submodule.span (ZMod p) ({![1, 1]} : Set (Fin 2 → ZMod p)) ≃ ZMod p :=
    ⟨fun v ↦ v.1 0, fun k ↦ ⟨![k, k], mem_span_11_iff.mpr rfl⟩,
     fun v ↦ Subtype.ext <| funext fun i ↦ by
       have hv := mem_span_11_iff.mp v.2; fin_cases i <;> simp [hv],
     fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma natCard_A₂ : Nat.card A₂ = 2 := natCard_span_11 2
private lemma natCard_B₂ : Nat.card B₂ = 3 := natCard_span_11 3

private lemma natCard_B₃ : Nat.card B₃ = 3 := by
  let e : B₃ ≃ ZMod 3 :=
    ⟨fun v ↦ v.1 0, fun k ↦ ⟨![k, -k], mem_B₃_iff.mpr (add_neg_cancel k)⟩,
     fun v ↦ Subtype.ext <| funext fun i ↦ by
       have hv : v.1 1 = -v.1 0 := eq_neg_of_add_eq_zero_right (mem_B₃_iff.mp v.2)
       fin_cases i <;> simp [hv],
     fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by generalize σ 0 = j; fin_cases j <;> simp
  rcases h0 with h0 | h0
  · left
    have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ 0 := fun hc ↦ absurd (σ.injective (hc.trans h0.symm)) (by decide)
      generalize σ 1 = j at hne ⊢; fin_cases j <;> [contradiction; rfl]
    ext i; fin_cases i <;> simp [h0, h1]
  · right
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ 1 := fun hc ↦ absurd (σ.injective (hc.trans h0.symm)) (by decide)
      generalize σ 1 = j at hne ⊢; fin_cases j <;> [rfl; contradiction]
    ext i; fin_cases i <;> simp [h0, h1]

private lemma swap_not_mem_permAut_span_10 {F : Type*} [Ring F] [Nontrivial F] :
    Equiv.swap (0 : Fin 2) 1 ∉ permAut (Submodule.span F ({![1, 0]} : Set (Fin 2 → F))) := by
  intro h
  have hmem : (![0, 1] : Fin 2 → F) ∈
      permLinearCode (Equiv.swap 0 1) (Submodule.span F {![1, 0]}) := by
    rw [mem_permLinearCode, mem_span_10_iff]; simp
  rw [mem_permAut.mp h, mem_span_10_iff] at hmem
  exact one_ne_zero hmem

private lemma swap_mem_permAut_span_11 {F : Type*} [Ring F] :
    Equiv.swap (0 : Fin 2) 1 ∈ permAut (Submodule.span F ({![1, 1]} : Set (Fin 2 → F))) := by
  rw [mem_permAut]
  ext v; rw [mem_permLinearCode, mem_span_11_iff, mem_span_11_iff]; simp [eq_comm]

/-- The permutation automorphism subgroup of `A₁ = ⟨(1, 0)⟩` in `Equiv.Perm (Fin 2)` is trivial. -/
@[simp]
theorem permAut_A₁ : permAut A₁ = ⊥ := by
  rw [eq_bot_iff]; intro σ hσ
  rcases perm_fin_two_cases σ with rfl | rfl
  · exact Subgroup.one_mem _
  · exact absurd hσ swap_not_mem_permAut_span_10

/-- The permutation automorphism subgroup of `A₂ = ⟨(1, 1)⟩` in `Equiv.Perm (Fin 2)` is `⊤`. -/
@[simp]
theorem permAut_A₂ : permAut A₂ = ⊤ := by
  rw [eq_top_iff]; intro σ _
  rcases perm_fin_two_cases σ with rfl | rfl
  · exact (permAut A₂).one_mem
  · exact swap_mem_permAut_span_11

/-- The permutation automorphism subgroup of `B₁ = ⟨(1, 0)⟩` in `Equiv.Perm (Fin 2)` is trivial. -/
@[simp]
theorem permAut_B₁ : permAut B₁ = ⊥ := by
  rw [eq_bot_iff]; intro σ hσ
  rcases perm_fin_two_cases σ with rfl | rfl
  · exact Subgroup.one_mem _
  · exact absurd hσ swap_not_mem_permAut_span_10

/-- The permutation automorphism subgroup of `B₂ = ⟨(1, 1)⟩` in `Equiv.Perm (Fin 2)` is `⊤`. -/
@[simp]
theorem permAut_B₂ : permAut B₂ = ⊤ := by
  rw [eq_top_iff]; intro σ _
  rcases perm_fin_two_cases σ with rfl | rfl
  · exact (permAut B₂).one_mem
  · exact swap_mem_permAut_span_11

/-- The permutation automorphism subgroup of `B₃ = ⟨(1, 2)⟩` in `Equiv.Perm (Fin 2)` is `⊤`. -/
@[simp]
theorem permAut_B₃ : permAut B₃ = ⊤ := by
  rw [eq_top_iff]; intro σ _
  rcases perm_fin_two_cases σ with rfl | rfl
  · exact (permAut B₃).one_mem
  · rw [mem_permAut]; ext v; rw [mem_permLinearCode, mem_B₃_iff, mem_B₃_iff]; simp [add_comm]

private lemma natCard_doubleCoset_top_left {G : Type*} [Group G] (K : Subgroup G) :
    Nat.card (DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) (K : Set G)) = 1 := by
  have _ : Subsingleton (DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) (K : Set G)) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦
      DoubleCoset.eq.mpr ⟨g₂ * g₁⁻¹, Subgroup.mem_top _, 1, K.one_mem, by simp⟩⟩
  let _ : Unique (DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) (K : Set G)) := Unique.mk' _
  exact Nat.card_unique

private lemma natCard_doubleCoset_top_right {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (DoubleCoset.Quotient (H : Set G) ((⊤ : Subgroup G) : Set G)) = 1 := by
  have _ : Subsingleton (DoubleCoset.Quotient (H : Set G) ((⊤ : Subgroup G) : Set G)) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦
      DoubleCoset.eq.mpr ⟨1, H.one_mem, g₁⁻¹ * g₂, Subgroup.mem_top _, by simp⟩⟩
  let _ : Unique (DoubleCoset.Quotient (H : Set G) ((⊤ : Subgroup G) : Set G)) := Unique.mk' _
  exact Nat.card_unique

private lemma natCard_doubleCoset_bot_bot (G : Type*) [Group G] :
    Nat.card (DoubleCoset.Quotient ((⊥ : Subgroup G) : Set G) ((⊥ : Subgroup G) : Set G)) =
      Nat.card G := by
  have hbij : Function.Bijective (DoubleCoset.mk (⊥ : Subgroup G) (⊥ : Subgroup G)) := by
    refine ⟨fun g₁ g₂ h ↦ ?_, fun q ↦ ⟨Quotient.out q, DoubleCoset.out_eq' q⟩⟩
    rcases DoubleCoset.eq.mp h with ⟨h', hh', k', hk', rfl⟩
    rw [Subgroup.mem_bot.mp hh', Subgroup.mem_bot.mp hk', one_mul, mul_one]
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

/-- The double-coset space `permAut A₁ \ Perm (Fin 2) / permAut B₁` has cardinality `2`. -/
theorem natCard_doubleCoset_A₁_B₁ :
    Nat.card (DoubleCoset.Quotient (permAut A₁ : Set (Equiv.Perm (Fin 2)))
      (permAut B₁ : Set (Equiv.Perm (Fin 2)))) = 2 := by
  rw [permAut_A₁, permAut_B₁, natCard_doubleCoset_bot_bot, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The double-coset space `permAut A₁ \ Perm (Fin 2) / permAut B₂` has cardinality `1`. -/
theorem natCard_doubleCoset_A₁_B₂ :
    Nat.card (DoubleCoset.Quotient (permAut A₁ : Set (Equiv.Perm (Fin 2)))
      (permAut B₂ : Set (Equiv.Perm (Fin 2)))) = 1 := by
  rw [permAut_B₂]; exact natCard_doubleCoset_top_right (permAut A₁)

/-- The double-coset space `permAut A₁ \ Perm (Fin 2) / permAut B₃` has cardinality `1`. -/
theorem natCard_doubleCoset_A₁_B₃ :
    Nat.card (DoubleCoset.Quotient (permAut A₁ : Set (Equiv.Perm (Fin 2)))
      (permAut B₃ : Set (Equiv.Perm (Fin 2)))) = 1 := by
  rw [permAut_B₃]; exact natCard_doubleCoset_top_right (permAut A₁)

/-- The double-coset space `permAut A₂ \ Perm (Fin 2) / permAut B₁` has cardinality `1`. -/
theorem natCard_doubleCoset_A₂_B₁ :
    Nat.card (DoubleCoset.Quotient (permAut A₂ : Set (Equiv.Perm (Fin 2)))
      (permAut B₁ : Set (Equiv.Perm (Fin 2)))) = 1 := by
  rw [permAut_A₂]; exact natCard_doubleCoset_top_left (permAut B₁)

/-- The double-coset space `permAut A₂ \ Perm (Fin 2) / permAut B₂` has cardinality `1`. -/
theorem natCard_doubleCoset_A₂_B₂ :
    Nat.card (DoubleCoset.Quotient (permAut A₂ : Set (Equiv.Perm (Fin 2)))
      (permAut B₂ : Set (Equiv.Perm (Fin 2)))) = 1 := by
  rw [permAut_A₂]; exact natCard_doubleCoset_top_left (permAut B₂)

/-- The double-coset space `permAut A₂ \ Perm (Fin 2) / permAut B₃` has cardinality `1`. -/
theorem natCard_doubleCoset_A₂_B₃ :
    Nat.card (DoubleCoset.Quotient (permAut A₂ : Set (Equiv.Perm (Fin 2)))
      (permAut B₃ : Set (Equiv.Perm (Fin 2)))) = 1 := by
  rw [permAut_A₂]; exact natCard_doubleCoset_top_left (permAut B₃)

/-- Across `(A_i, B_j) ∈ {A₁, A₂} × {B₁, B₂, B₃}`, the double-coset counts sum to `7`. -/
theorem natCard_doubleCoset_example_sum :
    Nat.card (DoubleCoset.Quotient (permAut A₁ : Set (Equiv.Perm (Fin 2)))
        (permAut B₁ : Set (Equiv.Perm (Fin 2)))) +
      Nat.card (DoubleCoset.Quotient (permAut A₁ : Set (Equiv.Perm (Fin 2)))
        (permAut B₂ : Set (Equiv.Perm (Fin 2)))) +
      Nat.card (DoubleCoset.Quotient (permAut A₁ : Set (Equiv.Perm (Fin 2)))
        (permAut B₃ : Set (Equiv.Perm (Fin 2)))) +
      Nat.card (DoubleCoset.Quotient (permAut A₂ : Set (Equiv.Perm (Fin 2)))
        (permAut B₁ : Set (Equiv.Perm (Fin 2)))) +
      Nat.card (DoubleCoset.Quotient (permAut A₂ : Set (Equiv.Perm (Fin 2)))
        (permAut B₂ : Set (Equiv.Perm (Fin 2)))) +
      Nat.card (DoubleCoset.Quotient (permAut A₂ : Set (Equiv.Perm (Fin 2)))
        (permAut B₃ : Set (Equiv.Perm (Fin 2)))) = 7 := by
  rw [natCard_doubleCoset_A₁_B₁, natCard_doubleCoset_A₁_B₂, natCard_doubleCoset_A₁_B₃,
    natCard_doubleCoset_A₂_B₁, natCard_doubleCoset_A₂_B₂, natCard_doubleCoset_A₂_B₃]

/-- First worked example code: `C₁ = a ⟨(1, 0)⟩ ⊕ b ⟨(1, 0)⟩` over `H₂₃`. -/
@[expose] def exampleC₁ : HzCode .h23 2 := assemble A₁ B₁

/-- Second worked example code: `C₂ = a ⟨(1, 0)⟩ ⊕ b ⟨(0, 1)⟩` over `H₂₃`. -/
@[expose] def exampleC₂ : HzCode .h23 2 := assemble A₁ (Submodule.span (ZMod 3) {![0, 1]})

/-- Third worked example code: `C₃ = a ⟨(1, 0)⟩ ⊕ b ⟨(1, 1)⟩` over `H₂₃`. -/
@[expose] def exampleC₃ : HzCode .h23 2 := assemble A₁ B₂

/-- Fourth worked example code: `C₄ = a ⟨(1, 0)⟩ ⊕ b ⟨(1, 2)⟩` over `H₂₃`. -/
@[expose] def exampleC₄ : HzCode .h23 2 := assemble A₁ B₃

/-- Fifth worked example code: `C₅ = a ⟨(1, 1)⟩ ⊕ b ⟨(1, 0)⟩` over `H₂₃`. -/
@[expose] def exampleC₅ : HzCode .h23 2 := assemble A₂ B₁

/-- Sixth worked example code: `C₆ = a ⟨(1, 1)⟩ ⊕ b ⟨(1, 1)⟩` over `H₂₃`. -/
@[expose] def exampleC₆ : HzCode .h23 2 := assemble A₂ B₂

/-- Seventh worked example code: `C₇ = a ⟨(1, 1)⟩ ⊕ b ⟨(1, 2)⟩` over `H₂₃`. -/
@[expose] def exampleC₇ : HzCode .h23 2 := assemble A₂ B₃

lemma exampleC₁_def : exampleC₁ = assemble A₁ B₁ := rfl
lemma exampleC₂_def : exampleC₂ = assemble A₁ (Submodule.span (ZMod 3) {![0, 1]}) := rfl
lemma exampleC₃_def : exampleC₃ = assemble A₁ B₂ := rfl
lemma exampleC₄_def : exampleC₄ = assemble A₁ B₃ := rfl
lemma exampleC₅_def : exampleC₅ = assemble A₂ B₁ := rfl
lemma exampleC₆_def : exampleC₆ = assemble A₂ B₂ := rfl
lemma exampleC₇_def : exampleC₇ = assemble A₂ B₃ := rfl

private lemma mem_span_01_iff {F : Type*} [Ring F] {v : Fin 2 → F} :
    v ∈ Submodule.span F ({![0, 1]} : Set (Fin 2 → F)) ↔ v 0 = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; simp, fun hv0 ↦ ⟨v 1, ?_⟩⟩
  ext i; fin_cases i <;> simp [hv0]

private lemma permLinearCode_swap_B₁ :
    permLinearCode (Equiv.swap 0 1) B₁ = Submodule.span (ZMod 3) {![0, 1]} := by
  ext v; rw [mem_permLinearCode, B₁_def, mem_span_10_iff, mem_span_01_iff]; simp

/-- `exampleC₂ = a ⟨(1, 0)⟩ ⊕ b ⟨(0, 1)⟩` is realized by applying `Equiv.swap 0 1` to `B₁`. -/
theorem exampleC₂_eq_assemble_perm :
    exampleC₂ = assemble A₁ (permLinearCode (Equiv.swap 0 1) B₁) := by
  rw [exampleC₂_def, permLinearCode_swap_B₁]

/-- Each of `exampleC₁` through `exampleC₇` is symplectic self-orthogonal over `H₂₃`, has
cardinality `6`, and is therefore symplectic-QSD. -/
theorem exampleCodes_symplecticQSD_and_card :
    ∀ C ∈ ([exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆, exampleC₇] :
        List (HzCode .h23 2)),
      HzCode.IsSymplecticSelfOrthogonal (m := 1) C ∧
        Nat.card C = 6 ∧
        HzCode.IsSymplecticQSD (m := 1) C := by
  have mkQSD {X : TauCeti.LinearCode (ZMod 2) (Fin 2)} (hX : IsSymplecticSelfOrthogonal (m := 1) X)
      (hXc : Nat.card X = 2) {Y : TauCeti.LinearCode (ZMod 3) (Fin 2)} (hYc : Nat.card Y = 3) :
      HzCode.IsSymplecticSelfOrthogonal (m := 1) (assemble (z := .h23) X Y) ∧
        Nat.card (assemble (z := .h23) X Y) = 6 ∧
        HzCode.IsSymplecticQSD (m := 1) (assemble (z := .h23) X Y) := by
    have hSO := h23_assemble_isSymplecticSelfOrthogonal Y hX
    have hCard : Nat.card (assemble (z := .h23) X Y) = 6 := by rw [natCard_assemble, hXc, hYc]
    exact ⟨hSO, hCard, HzCode.isSymplecticQSD_iff.mpr ⟨hSO, hCard⟩⟩
  have hB1swap_card :
      Nat.card (Submodule.span (ZMod 3) ({![0, 1]} : Set (Fin 2 → ZMod 3))) = 3 := by
    rw [← permLinearCode_swap_B₁, natCard_permLinearCode, natCard_B₁]
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkQSD isSymplecticSelfOrthogonal_A₁ natCard_A₁ natCard_B₁
  · exact mkQSD isSymplecticSelfOrthogonal_A₁ natCard_A₁ hB1swap_card
  · exact mkQSD isSymplecticSelfOrthogonal_A₁ natCard_A₁ natCard_B₂
  · exact mkQSD isSymplecticSelfOrthogonal_A₁ natCard_A₁ natCard_B₃
  · exact mkQSD isSymplecticSelfOrthogonal_A₂ natCard_A₂ natCard_B₁
  · exact mkQSD isSymplecticSelfOrthogonal_A₂ natCard_A₂ natCard_B₂
  · exact mkQSD isSymplecticSelfOrthogonal_A₂ natCard_A₂ natCard_B₃

private lemma not_permEquiv_of_permAut_eq_top {R : Type*} [Semiring R]
    {C D : TauCeti.LinearCode R (Fin 2)} (hAut : permAut D = ⊤) (hne : C ≠ D) :
    ¬ TauCeti.IsPermutationEquivalent C D := by
  intro h
  obtain ⟨σ, hσ⟩ := isPermutationEquivalent_iff_exists_permLinearCode.mp h.symm
  have hfix : permLinearCode σ D = D := mem_permAut.mp (hAut.symm ▸ Subgroup.mem_top σ)
  exact hne (hσ.symm.trans hfix)

private lemma not_isPermutationEquivalent_A₁_A₂ : ¬ TauCeti.IsPermutationEquivalent A₁ A₂ :=
  not_permEquiv_of_permAut_eq_top permAut_A₂ fun h ↦ one_ne_zero <| by
    have hmem : (![1, 0] : Fin 2 → ZMod 2) ∈ A₁ := mem_span_10_iff.mpr rfl
    rwa [h, A₂_def, mem_span_11_iff] at hmem

private lemma not_isPermutationEquivalent_B₁_B₂ : ¬ TauCeti.IsPermutationEquivalent B₁ B₂ :=
  not_permEquiv_of_permAut_eq_top permAut_B₂ fun h ↦ one_ne_zero <| by
    have hmem : (![1, 0] : Fin 2 → ZMod 3) ∈ B₁ := mem_span_10_iff.mpr rfl
    rwa [h, B₂_def, mem_span_11_iff] at hmem

private lemma not_isPermutationEquivalent_B₁_B₃ : ¬ TauCeti.IsPermutationEquivalent B₁ B₃ :=
  not_permEquiv_of_permAut_eq_top permAut_B₃ fun h ↦ by
    have hmem : (![1, 0] : Fin 2 → ZMod 3) ∈ B₁ := mem_span_10_iff.mpr rfl
    rw [h, mem_B₃_iff] at hmem
    exact absurd hmem (by decide)

private lemma not_isPermutationEquivalent_B₂_B₃ : ¬ TauCeti.IsPermutationEquivalent B₂ B₃ :=
  not_permEquiv_of_permAut_eq_top permAut_B₃ fun h ↦ by
    have hmem : (![1, 1] : Fin 2 → ZMod 3) ∈ B₂ := mem_span_11_iff.mpr rfl
    rw [h, mem_B₃_iff] at hmem
    exact absurd hmem (by decide)

private lemma not_permEquiv_of_not_compA {C₁ D₁ : TauCeti.LinearCode (ZMod 2) (Fin 2)}
    {C₂ D₂ : TauCeti.LinearCode (ZMod 3) (Fin 2)}
    (h : ¬ TauCeti.IsPermutationEquivalent C₁ D₁) :
    ¬ (assemble (z := .h23) C₁ C₂).IsPermutationEquivalent (assemble D₁ D₂) := fun hEqv ↦ by
  obtain ⟨σ, h₁, _⟩ := HzCode.isPermutationEquivalent_assemble_iff.mp hEqv
  exact h (isPermutationEquivalent_iff_exists_permLinearCode.mpr ⟨σ, h₁⟩)

private lemma not_permEquiv_of_not_compB {C₁ D₁ : TauCeti.LinearCode (ZMod 2) (Fin 2)}
    {C₂ D₂ : TauCeti.LinearCode (ZMod 3) (Fin 2)}
    (h : ¬ TauCeti.IsPermutationEquivalent C₂ D₂) :
    ¬ (assemble (z := .h23) C₁ C₂).IsPermutationEquivalent (assemble D₁ D₂) := fun hEqv ↦ by
  obtain ⟨σ, _, h₂⟩ := HzCode.isPermutationEquivalent_assemble_iff.mp hEqv
  exact h (isPermutationEquivalent_iff_exists_permLinearCode.mpr ⟨σ, h₂⟩)

private lemma not_isPermutationEquivalent_exampleC₁_exampleC₂ :
    ¬ exampleC₁.IsPermutationEquivalent exampleC₂ := by
  rw [exampleC₁_def, exampleC₂_eq_assemble_perm]
  nth_rw 1 [← permLinearCode_one B₁]
  rw [isPermutationEquivalent_assemble_perm_right_iff, permAut_A₁, permAut_B₁, DoubleCoset.eq]
  rintro ⟨h, hh, k, hk, hswap⟩
  rw [Subgroup.mem_bot.mp hh, Subgroup.mem_bot.mp hk, one_mul, mul_one] at hswap
  exact absurd (congrArg (fun π : Equiv.Perm (Fin 2) ↦ π 0) hswap) (by decide)

/-- The seven `H₂₃`-codes `exampleC₁` through `exampleC₇` are pairwise permutation-inequivalent. -/
theorem exampleCodes_list_pairwise_not_isPermutationEquivalent :
    ([exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆, exampleC₇] :
        List (HzCode .h23 2)).Pairwise
      (fun X Y ↦ ¬ X.IsPermutationEquivalent Y) := by
  have hB1swap_eqv : TauCeti.IsPermutationEquivalent
      (Submodule.span (ZMod 3) ({![0, 1]} : Set (Fin 2 → ZMod 3))) B₁ := by
    rw [← permLinearCode_swap_B₁, isPermutationEquivalent_iff_exists_permLinearCode]
    exact ⟨(Equiv.swap 0 1)⁻¹, permLinearCode_inv_permLinearCode _ B₁⟩
  have hB1swap_B₂ : ¬ TauCeti.IsPermutationEquivalent
      (Submodule.span (ZMod 3) ({![0, 1]} : Set (Fin 2 → ZMod 3))) B₂ :=
    fun h ↦ not_isPermutationEquivalent_B₁_B₂ (hB1swap_eqv.symm.trans h)
  have hB1swap_B₃ : ¬ TauCeti.IsPermutationEquivalent
      (Submodule.span (ZMod 3) ({![0, 1]} : Set (Fin 2 → ZMod 3))) B₃ :=
    fun h ↦ not_isPermutationEquivalent_B₁_B₃ (hB1swap_eqv.symm.trans h)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  exact
    ⟨⟨not_isPermutationEquivalent_exampleC₁_exampleC₂,
      not_permEquiv_of_not_compB not_isPermutationEquivalent_B₁_B₂,
      not_permEquiv_of_not_compB not_isPermutationEquivalent_B₁_B₃,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂⟩,
     ⟨not_permEquiv_of_not_compB hB1swap_B₂,
      not_permEquiv_of_not_compB hB1swap_B₃,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂⟩,
     ⟨not_permEquiv_of_not_compB not_isPermutationEquivalent_B₂_B₃,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂⟩,
     ⟨not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂,
      not_permEquiv_of_not_compA not_isPermutationEquivalent_A₁_A₂⟩,
     ⟨not_permEquiv_of_not_compB not_isPermutationEquivalent_B₁_B₂,
      not_permEquiv_of_not_compB not_isPermutationEquivalent_B₁_B₃⟩,
     not_permEquiv_of_not_compB not_isPermutationEquivalent_B₂_B₃⟩

private lemma set_pairwise_of_list_pairwise {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ {x y}, r x y → r y x) :
    ∀ {l : List α}, l.Pairwise r → {x | x ∈ l}.Pairwise r
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    intro x hx y hy hne
    rw [Set.mem_ofPred_eq] at hx hy
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact ha y hy'
    · exact hsymm (ha x hx')
    · exact set_pairwise_of_list_pairwise hsymm hl hx' hy' hne

/-- Set-level pairwise permutation-inequivalence of `{exampleC₁, ..., exampleC₇}`. -/
theorem exampleCodes_set_pairwise_not_isPermutationEquivalent :
    ({exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆, exampleC₇} :
        Set (HzCode .h23 2)).Pairwise
      (fun X Y ↦ ¬ X.IsPermutationEquivalent Y) := by
  have h := set_pairwise_of_list_pairwise (fun h hEqv ↦ h hEqv.symm)
    exampleCodes_list_pairwise_not_isPermutationEquivalent
  have hset : {x | x ∈ [exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆,
      exampleC₇]} =
      ({exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆, exampleC₇} :
        Set (HzCode .h23 2)) := by
    ext x; simp
  rwa [hset] at h

/-- Every `H₂₃`-code `assemble C₁ (permLinearCode σ C₂)` with `C₁ ∈ {A₁, A₂}`,
`C₂ ∈ {B₁, B₂, B₃}`, and `σ : Equiv.Perm (Fin 2)` is permutation equivalent to a unique code in
`{exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆, exampleC₇}`. -/
theorem existsUnique_exampleCodes_isPermutationEquivalent
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin 2)} (hC₁ : C₁ ∈ ({A₁, A₂} : Set _))
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin 2)} (hC₂ : C₂ ∈ ({B₁, B₂, B₃} : Set _))
    (σ : Equiv.Perm (Fin 2)) :
    ∃! E, E ∈ ({exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆, exampleC₇} :
        Set (HzCode .h23 2)) ∧
      (assemble (z := .h23) C₁ (permLinearCode σ C₂)).IsPermutationEquivalent E := by
  let S : Set (HzCode .h23 2) :=
    {exampleC₁, exampleC₂, exampleC₃, exampleC₄, exampleC₅, exampleC₆, exampleC₇}
  have hex : ∃ E ∈ S,
      (assemble (z := .h23) C₁ (permLinearCode σ C₂)).IsPermutationEquivalent E := by
    have hB₂_fix : permLinearCode σ B₂ = B₂ :=
      mem_permAut.mp (permAut_B₂.symm ▸ Subgroup.mem_top σ)
    have hB₃_fix : permLinearCode σ B₃ = B₃ :=
      mem_permAut.mp (permAut_B₃.symm ▸ Subgroup.mem_top σ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC₁ hC₂
    rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl
    · rcases perm_fin_two_cases σ with rfl | rfl
      · exact ⟨exampleC₁, by simp [S], by rw [permLinearCode_one, ← exampleC₁_def]⟩
      · exact ⟨exampleC₂, by simp [S], by rw [← exampleC₂_eq_assemble_perm]⟩
    · exact ⟨exampleC₃, by simp [S], by rw [hB₂_fix, ← exampleC₃_def]⟩
    · exact ⟨exampleC₄, by simp [S], by rw [hB₃_fix, ← exampleC₄_def]⟩
    · rcases perm_fin_two_cases σ with rfl | rfl
      · exact ⟨exampleC₅, by simp [S], by rw [permLinearCode_one, ← exampleC₅_def]⟩
      · refine ⟨exampleC₅, by simp [S],
          HzCode.isPermutationEquivalent_assemble_iff.mpr ⟨Equiv.swap 0 1, ?_, ?_⟩⟩
        · exact mem_permAut.mp (permAut_A₂.symm ▸ Subgroup.mem_top (Equiv.swap 0 1))
        · rw [← permLinearCode_mul, Equiv.swap_mul_self, permLinearCode_one]
    · exact ⟨exampleC₆, by simp [S], by rw [hB₂_fix, ← exampleC₆_def]⟩
    · exact ⟨exampleC₇, by simp [S], by rw [hB₃_fix, ← exampleC₇_def]⟩
  obtain ⟨E, hES, hEqv⟩ := hex
  refine ⟨E, ⟨hES, hEqv⟩, fun E' ⟨hE'S, hEqv'⟩ ↦ ?_⟩
  by_contra hne
  exact exampleCodes_set_pairwise_not_isPermutationEquivalent hE'S hES hne
    (hEqv'.symm.trans hEqv)

end LengthTwoExample

end Papers.arxiv_2508_16344

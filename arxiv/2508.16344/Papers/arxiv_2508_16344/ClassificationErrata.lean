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
# Section 5 Discrepancy Counterexamples for `H₂₃` and `H₃₂` Classification

This module constructs explicit finite counterexamples on the paper's `H₂₃` and `H₃₂`
coding-theoretic carriers witnessing the two Section 5 statement discrepancies of
Altaf Alshuhail (`arXiv:2508.16344v1`) repaired in
`Papers/arxiv_2508_16344/Classification.lean`.

## Main declarations

- `Papers.arxiv_2508_16344.erratum_h23sdr_h32_counterexample`: witnesses a length-`4` (`m = 2`)
  pair `(C₁, C₂)` of binary and ternary symplectic self-orthogonal codes and a double coset in
  `permAut C₁ \ Equiv.Perm (Fin 4) / permAut C₂` whose every representative fails to yield a
  symplectic self-orthogonal `H₃₂`-code `assemble C₁ (permLinearCode τ C₂)`.
- `Papers.arxiv_2508_16344.erratum_sec5_corollary_h23_counterexample`: witnesses a length-`2`
  symplectic self-orthogonal `H₂₃`-code of cardinality `18` not permutation equivalent to any code
  built from two symplectic self-orthogonal component codes.
- `Papers.arxiv_2508_16344.erratum_sec5_corollary_h32_counterexample`: witnesses a length-`2`
  symplectic self-orthogonal `H₃₂`-code of cardinality `12` not permutation equivalent to any code
  built from two symplectic self-orthogonal component codes.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`), `\label{Hclass}`:
  counterexamples for `\label{H23SDR}` (`z = 32`, lines 933–946) and the unlabelled Section 5
  Corollary (lines 949–957).

## Formalization Notes

1. **`\label{H23SDR}` (`arXiv:2508.16344v1`, lines 933–946) for `z = 32`**: At `m = 2` (`n = 4`),
   `erratum_h23sdr_h32_counterexample` exhibits a binary symplectic self-orthogonal code `C₁`, a
   ternary symplectic self-dual code `C₂`, and a double coset in
   `\mathrm{Aut}(C₁) \backslash S_4 / \mathrm{Aut}(C₂)` for which no representative `τ` yields a
   symplectic self-orthogonal `H₃₂`-code `a C₁ ⊕ b τ(C₂)`.
2. **Unlabelled Section 5 Corollary (`arXiv:2508.16344v1`, lines 949–957)**: At `m = 1` (`n = 2`),
   `erratum_sec5_corollary_h23_counterexample` (cardinality `18` over `H₂₃`) and
   `erratum_sec5_corollary_h32_counterexample` (cardinality `12` over `H₃₂`) exhibit symplectic
   self-orthogonal `H_z`-codes not permutation equivalent to any code assembled from component
   pairs in which both binary and ternary summands are symplectic self-orthogonal.
-/

@[expose] public section

namespace Papers.arxiv_2508_16344

/-! ### Section 5 Statement Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma mem_span_1010_iff {u : Fin 4 → ZMod 2} :
    u ∈ Submodule.span (ZMod 2) ({![1, 0, 1, 0]} : Set (Fin 4 → ZMod 2)) ↔
      u = 0 ∨ u = ![1, 0, 1, 0] := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    fin_cases c <;> [exact Or.inl (by ext i; fin_cases i <;> rfl);
      exact Or.inr (by ext i; fin_cases i <;> rfl)]
  · rintro (rfl | rfl) <;> [exact ⟨0, by ext i; fin_cases i <;> rfl⟩;
      exact ⟨1, by ext i; fin_cases i <;> rfl⟩]

private lemma fin4_vec1010_eq_one_iff (j : Fin 4) :
    (![1, 0, 1, 0] : Fin 4 → ZMod 2) j = 1 ↔ j = 0 ∨ j = 2 := by
  fin_cases j <;> decide

private lemma fin4_ne_zero_ne_two (j : Fin 4) (h0 : j ≠ 0) (h2 : j ≠ 2) :
    (![1, 0, 0, 0] : Fin 4 → ZMod 3) j = 0 ∧ (![0, 0, 1, 0] : Fin 4 → ZMod 3) j = 0 := by
  fin_cases j <;> [contradiction; exact ⟨rfl, rfl⟩; contradiction; exact ⟨rfl, rfl⟩]

private lemma mem_span_firstTwo_zmodThree {v : Fin 4 → ZMod 3} :
    v ∈ Submodule.span (ZMod 3) ({![1, 0, 0, 0], ![0, 1, 0, 0]} : Set (Fin 4 → ZMod 3)) ↔
      v 2 = 0 ∧ v 3 = 0 := by
  rw [Submodule.mem_span_pair]
  refine ⟨fun ⟨_, _, hv⟩ ↦ by subst hv; simp, fun ⟨hv2, hv3⟩ ↦ ⟨v 0, v 1, ?_⟩⟩
  ext i
  fin_cases i <;> simp [hv2, hv3]

private lemma permAut_firstTwo_apply {k : Equiv.Perm (Fin 4)}
    (hk : permLinearCode k
      (Submodule.span (ZMod 3) ({![1, 0, 0, 0], ![0, 1, 0, 0]} : Set (Fin 4 → ZMod 3))) =
      Submodule.span (ZMod 3) {![1, 0, 0, 0], ![0, 1, 0, 0]})
    {i : Fin 4} (hi : i = 0 ∨ i = 1) : k i = 0 ∨ k i = 1 := by
  have he : Pi.single i (1 : ZMod 3) ∘ k.symm ∈
      Submodule.span (ZMod 3) ({![1, 0, 0, 0], ![0, 1, 0, 0]} : Set (Fin 4 → ZMod 3)) := by
    rw [← hk, mem_permLinearCode]
    have hcomp : (Pi.single i (1 : ZMod 3) ∘ k.symm) ∘ k = Pi.single i 1 := by ext j; simp
    rw [hcomp, mem_span_firstTwo_zmodThree]
    rcases hi with rfl | rfl <;> decide
  obtain ⟨h2, h3⟩ := mem_span_firstTwo_zmodThree.mp he
  have hne2 : k i ≠ 2 := fun hc ↦ by simp [← hc] at h2
  have hne3 : k i ≠ 3 := fun hc ↦ by simp [← hc] at h3
  generalize k i = j at hne2 hne3 ⊢
  fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl; contradiction; contradiction]

/-- Counterexample at length `4` (`m = 2`) showing that for `H₃₂`, permuting the ternary
symplectic self-orthogonal component `C₂` while fixing `C₁` fails across an entire double coset:
with `C₁ = span {![1, 0, 1, 0]}` and `C₂ = span {![1, 0, 0, 0], ![0, 1, 0, 0]}`, `C₁` is binary
symplectic self-orthogonal, `C₂` is ternary symplectic self-dual (hence symplectic
self-orthogonal), yet for every representative `τ` in
`DoubleCoset.doubleCoset (Equiv.swap 1 2) (permAut C₁) (permAut C₂)`, the assembled `H₃₂`-code
`assemble C₁ (permLinearCode τ C₂)` is not symplectic self-orthogonal. -/
theorem erratum_h23sdr_h32_counterexample :
    let C₁ : TauCeti.LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {![1, 0, 1, 0]}
    let C₂ : TauCeti.LinearCode (ZMod 3) (Fin 4) :=
      Submodule.span (ZMod 3) {![1, 0, 0, 0], ![0, 1, 0, 0]}
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    IsSymplecticSelfOrthogonal (m := 2) C₁ ∧
      IsSymplecticSelfDual (m := 2) C₂ ∧
      IsSymplecticSelfOrthogonal (m := 2) C₂ ∧
      (∀ τ ∈ DoubleCoset.doubleCoset σ
          (permAut C₁ : Set (Equiv.Perm (Fin 4))) (permAut C₂ : Set (Equiv.Perm (Fin 4))),
        ¬ HzCode.IsSymplecticSelfOrthogonal (m := 2)
            (assemble (z := .h32) C₁ (permLinearCode τ C₂))) := by
  intro C₁ C₂ σ
  have hC₁ : IsSymplecticSelfOrthogonal (m := 2) C₁ :=
    isSymplecticSelfOrthogonal_span_singleton (m := 2) (F := ZMod 2) ![1, 0, 1, 0]
  have hC₂_so : IsSymplecticSelfOrthogonal (m := 2) C₂ := by
    rw [isSymplecticSelfOrthogonal_iff]
    intro x hx y hy
    obtain ⟨hx2, hx3⟩ := mem_span_firstTwo_zmodThree.mp hx
    obtain ⟨hy2, hy3⟩ := mem_span_firstTwo_zmodThree.mp hy
    rw [symplecticDot_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [sympLeft_apply, sympRight_apply]
    fin_cases i <;> simp [hx2, hx3, hy2, hy3]
  have hC₂_card : Nat.card C₂ = 9 := by
    let e : C₂ ≃ ZMod 3 × ZMod 3 :=
      ⟨fun v ↦ (v.1 0, v.1 1),
       fun p ↦ ⟨![p.1, p.2, 0, 0], mem_span_firstTwo_zmodThree.mpr ⟨rfl, rfl⟩⟩,
       fun v ↦ Subtype.ext <| funext fun i ↦ by
         obtain ⟨hv2, hv3⟩ := mem_span_firstTwo_zmodThree.mp v.2
         fin_cases i <;> simp [hv2, hv3],
       fun _ ↦ Prod.ext rfl rfl⟩
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  have hC₂_sd : IsSymplecticSelfDual (m := 2) C₂ :=
    isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_natCard_eq_zmodThree.mpr
      ⟨hC₂_so, hC₂_card⟩
  refine ⟨hC₁, hC₂_sd, hC₂_so, fun τ hτ hSO ↦ ?_⟩
  rcases DoubleCoset.mem_doubleCoset.mp hτ with ⟨h, hh, k, hk, rfl⟩
  have hh_aut : permLinearCode h C₁ = C₁ := mem_permAut.mp hh
  have hk_aut : permLinearCode k C₂ = C₂ := mem_permAut.mp hk
  have hw_eq : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∘ h.symm = ![1, 0, 1, 0] := by
    have hw_mem : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∘ h.symm ∈ C₁ := by
      rw [← hh_aut, mem_permLinearCode]
      have hcomp : ((![1, 0, 1, 0] : Fin 4 → ZMod 2) ∘ h.symm) ∘ h = ![1, 0, 1, 0] := by
        ext i; simp
      rw [hcomp]; exact mem_span_1010_iff.mpr (Or.inr rfl)
    rcases mem_span_1010_iff.mp hw_mem with hzero | heq
    · exfalso
      have h0 := congrFun hzero (h 0)
      simp at h0
    · exact heq
  have hh0 : h 0 = 0 ∨ h 0 = 2 := by
    have hval := congrFun hw_eq (h 0)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.cons_val_zero] at hval
    exact (fin4_vec1010_eq_one_iff (h 0)).mp hval.symm
  have hh2 : h 2 = 0 ∨ h 2 = 2 := by
    have hval := congrFun hw_eq (h 2)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hval
    have hw2 : (![1, 0, 1, 0] : Fin 4 → ZMod 2) 2 = 1 := rfl
    rw [hw2] at hval
    exact (fin4_vec1010_eq_one_iff (h 2)).mp hval.symm
  have hk0 := permAut_firstTwo_apply hk_aut (Or.inl rfl)
  have hk1 := permAut_firstTwo_apply hk_aut (Or.inr rfl)
  have hτ_set : ((h * σ * k) 0 = 0 ∧ (h * σ * k) 1 = 2) ∨
      ((h * σ * k) 0 = 2 ∧ (h * σ * k) 1 = 0) := by
    have hk_ne : k 0 ≠ k 1 := fun heq ↦ absurd (k.injective heq) (by decide)
    have hh_ne : h 0 ≠ h 2 := fun heq ↦ absurd (h.injective heq) (by decide)
    have hσ0 : σ 0 = 0 := by decide
    have hσ1 : σ 1 = 2 := by decide
    simp only [Equiv.Perm.mul_apply]
    rcases hk0 with hk0' | hk0' <;> rcases hk1 with hk1' | hk1'
    · exact absurd (hk0'.trans hk1'.symm) hk_ne
    · rw [hk0', hk1', hσ0, hσ1]
      rcases hh0 with hh0' | hh0' <;> rcases hh2 with hh2' | hh2'
      · exact absurd (hh0'.trans hh2'.symm) hh_ne
      · exact Or.inl ⟨hh0', hh2'⟩
      · exact Or.inr ⟨hh0', hh2'⟩
      · exact absurd (hh0'.trans hh2'.symm) hh_ne
    · rw [hk0', hk1', hσ0, hσ1]
      rcases hh0 with hh0' | hh0' <;> rcases hh2 with hh2' | hh2'
      · exact absurd (hh0'.trans hh2'.symm) hh_ne
      · exact Or.inr ⟨hh2', hh0'⟩
      · exact Or.inl ⟨hh2', hh0'⟩
      · exact absurd (hh0'.trans hh2'.symm) hh_ne
    · exact absurd (hk0'.trans hk1'.symm) hk_ne
  let p := h * σ * k
  have hp_miss : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → p j ≠ 0 ∧ p j ≠ 2 := fun j hj0 hj1 ↦ by
    rcases hτ_set with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · exact ⟨fun hc ↦ hj0 (p.injective (hc.trans hp0.symm)),
        fun hc ↦ hj1 (p.injective (hc.trans hp1.symm))⟩
    · exact ⟨fun hc ↦ hj1 (p.injective (hc.trans hp1.symm)),
        fun hc ↦ hj0 (p.injective (hc.trans hp0.symm))⟩
  obtain ⟨h2_ne0, h2_ne2⟩ := hp_miss 2 (by decide) (by decide)
  obtain ⟨h3_ne0, h3_ne2⟩ := hp_miss 3 (by decide) (by decide)
  have hv0_mem : (![1, 0, 0, 0] : Fin 4 → ZMod 3) ∈ permLinearCode p C₂ := by
    rw [mem_permLinearCode, mem_span_firstTwo_zmodThree]; simp only [Function.comp_apply]
    exact ⟨(fin4_ne_zero_ne_two (p 2) h2_ne0 h2_ne2).1,
      (fin4_ne_zero_ne_two (p 3) h3_ne0 h3_ne2).1⟩
  have hv2_mem : (![0, 0, 1, 0] : Fin 4 → ZMod 3) ∈ permLinearCode p C₂ := by
    rw [mem_permLinearCode, mem_span_firstTwo_zmodThree]; simp only [Function.comp_apply]
    exact ⟨(fin4_ne_zero_ne_two (p 2) h2_ne0 h2_ne2).2,
      (fin4_ne_zero_ne_two (p 3) h3_ne0 h3_ne2).2⟩
  have hSO_B : IsSymplecticSelfOrthogonal (m := 2) (permLinearCode p C₂) := by
    simpa only [h32_isSymplecticSelfOrthogonal_iff, compB_assemble] using hSO
  have hdot := (isSymplecticSelfOrthogonal_iff.mp hSO_B)
    ![1, 0, 0, 0] hv0_mem ![0, 0, 1, 0] hv2_mem
  rw [symplecticDot_def, Fin.sum_univ_two] at hdot
  simp only [sympLeft_apply, sympRight_apply] at hdot
  exact absurd hdot (by decide)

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

private lemma natCard_top_fin_two (p : ℕ) :
    Nat.card (⊤ : TauCeti.LinearCode (ZMod p) (Fin 2)) = p ^ 2 := by
  rw [Nat.card_congr (Submodule.topEquiv (R := ZMod p) (M := Fin 2 → ZMod p)).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Counterexample at length `2` (`m = 1`) over `H₂₃` showing that restricting both `L_a` and
`L_b` to symplectic self-orthogonal codes omits symplectic self-orthogonal `H₂₃`-codes:
`D = assemble (span {![1, 0]}) ⊤` is symplectic self-orthogonal of cardinality `18`, whereas any
`assemble C₁ (permLinearCode σ C₂)` built from binary and ternary symplectic self-orthogonal codes
`C₁, C₂` of length `2` has cardinality at most `6`, so `D` is not permutation equivalent to any
such code. -/
theorem erratum_sec5_corollary_h23_counterexample :
    let D : HzCode .h23 2 :=
      assemble (Submodule.span (ZMod 2) {![1, 0]}) (⊤ : TauCeti.LinearCode (ZMod 3) (Fin 2))
    HzCode.IsSymplecticSelfOrthogonal (m := 1) D ∧
      Nat.card D = 18 ∧
      ∀ (C₁ : TauCeti.LinearCode (ZMod 2) (Fin 2)), IsSymplecticSelfOrthogonal (m := 1) C₁ →
        ∀ (C₂ : TauCeti.LinearCode (ZMod 3) (Fin 2)), IsSymplecticSelfOrthogonal (m := 1) C₂ →
          ∀ σ : Equiv.Perm (Fin 2),
            Nat.card (assemble (z := .h23) C₁ (permLinearCode σ C₂)) ≤ 6 ∧
              ¬ D.IsPermutationEquivalent (assemble (z := .h23) C₁ (permLinearCode σ C₂)) := by
  intro D
  have hD_so : HzCode.IsSymplecticSelfOrthogonal (m := 1) D :=
    h23_assemble_isSymplecticSelfOrthogonal ⊤
      (isSymplecticSelfOrthogonal_span_singleton (m := 1) (F := ZMod 2) ![1, 0])
  have hD_card : Nat.card D = 18 := by
    change Nat.card (assemble (z := .h23) (Submodule.span (ZMod 2) {![1, 0]}) ⊤) = 18
    rw [natCard_assemble, natCard_span_10 2, natCard_top_fin_two 3]
    norm_num
  refine ⟨hD_so, hD_card, fun C₁ hC₁ C₂ hC₂ σ ↦ ?_⟩
  have h1 : Nat.card C₁ ≤ 2 := by simpa using hC₁.natCard_le_zmodTwo
  have h2 : Nat.card C₂ ≤ 3 := by simpa using hC₂.natCard_le_zmodThree
  have hle : Nat.card (assemble (z := .h23) C₁ (permLinearCode σ C₂)) ≤ 6 := by
    rw [natCard_assemble, natCard_permLinearCode]
    exact Nat.mul_le_mul h1 h2
  exact ⟨hle, fun hEqv ↦ by have := hEqv.natCard_eq; omega⟩

/-- Counterexample at length `2` (`m = 1`) over `H₃₂` showing that restricting both `L_a` and
`L_b` to symplectic self-orthogonal codes omits symplectic self-orthogonal `H₃₂`-codes:
`D = assemble ⊤ (span {![1, 0]})` is symplectic self-orthogonal of cardinality `12`, whereas any
code `assemble C₁ (permLinearCode σ C₂)` or `assemble (permLinearCode σ C₁) C₂` built from binary
and ternary symplectic self-orthogonal codes `C₁, C₂` of length `2` has cardinality at most `6`,
so `D` is not permutation equivalent to any such code. -/
theorem erratum_sec5_corollary_h32_counterexample :
    let D : HzCode .h32 2 :=
      assemble (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 2)) (Submodule.span (ZMod 3) {![1, 0]})
    HzCode.IsSymplecticSelfOrthogonal (m := 1) D ∧
      Nat.card D = 12 ∧
      ∀ (C₁ : TauCeti.LinearCode (ZMod 2) (Fin 2)), IsSymplecticSelfOrthogonal (m := 1) C₁ →
        ∀ (C₂ : TauCeti.LinearCode (ZMod 3) (Fin 2)), IsSymplecticSelfOrthogonal (m := 1) C₂ →
          ∀ σ : Equiv.Perm (Fin 2),
            Nat.card (assemble (z := .h32) C₁ (permLinearCode σ C₂)) ≤ 6 ∧
              Nat.card (assemble (z := .h32) (permLinearCode σ C₁) C₂) ≤ 6 ∧
              ¬ D.IsPermutationEquivalent (assemble (z := .h32) C₁ (permLinearCode σ C₂)) ∧
              ¬ D.IsPermutationEquivalent (assemble (z := .h32) (permLinearCode σ C₁) C₂) := by
  intro D
  have hD_so : HzCode.IsSymplecticSelfOrthogonal (m := 1) D :=
    h32_assemble_isSymplecticSelfOrthogonal ⊤
      (isSymplecticSelfOrthogonal_span_singleton (m := 1) (F := ZMod 3) ![1, 0])
  have hD_card : Nat.card D = 12 := by
    change Nat.card (assemble (z := .h32) ⊤ (Submodule.span (ZMod 3) {![1, 0]})) = 12
    rw [natCard_assemble, natCard_top_fin_two 2, natCard_span_10 3]
    norm_num
  refine ⟨hD_so, hD_card, fun C₁ hC₁ C₂ hC₂ σ ↦ ?_⟩
  have h1 : Nat.card C₁ ≤ 2 := by simpa using hC₁.natCard_le_zmodTwo
  have h2 : Nat.card C₂ ≤ 3 := by simpa using hC₂.natCard_le_zmodThree
  have hleR : Nat.card (assemble (z := .h32) C₁ (permLinearCode σ C₂)) ≤ 6 := by
    rw [natCard_assemble, natCard_permLinearCode]; exact Nat.mul_le_mul h1 h2
  have hleL : Nat.card (assemble (z := .h32) (permLinearCode σ C₁) C₂) ≤ 6 := by
    rw [natCard_assemble, natCard_permLinearCode]; exact Nat.mul_le_mul h1 h2
  exact ⟨hleR, hleL, fun hEqv ↦ by have := hEqv.natCard_eq; omega,
    fun hEqv ↦ by have := hEqv.natCard_eq; omega⟩

end ErrataCounterexamples

end Papers.arxiv_2508_16344

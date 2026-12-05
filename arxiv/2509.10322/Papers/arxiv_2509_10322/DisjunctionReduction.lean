module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, German Mejia,
   "Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic",
   arXiv:2509.10322, https://arxiv.org/abs/2509.10322. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10322.Defs

/-!
# Multi-Succedent Disjunction Reduction and Semantic Remarks

This module formalizes Corollary 3.14, Theorem 3.15, and Remarks (II)–(III) of Section 3 of
Victor Barroso-Nascimento and German Mejia, *Effects of the Strict-Tolerant Approach on
Intuitionistic and Minimal Logic* (`arXiv:2509.10322`).

## Main results

- `stClassicalEntails_iff_classicalEntails`: single-succedent classical strict-tolerant
  consequence coincides with classical consequence.
- `stMultiEntails_classical_iff_classicalEntails_bigOr`: Corollary 3.14, reducing multi-succedent
  classical strict-tolerant inferences with nonempty finite succedent `Δ` to classical consequence
  of `bigOr Δ hΔ`.
- `stMultiEntails_minimal_iff_stMinimalEntails_bigOr` and
  `stMultiEntails_intuitionistic_iff_stIntuitionisticEntails_bigOr`: Theorem 3.15, reducing
  multi-succedent minimal and intuitionistic strict-tolerant inferences with nonempty finite
  succedent `Δ` to single-succedent strict-tolerant inferences with conclusion `bigOr Δ hΔ`.
- `exists_intuitionistic_neither_true_nor_false` and `exists_minimal_true_and_false`: witnesses
  for Remarks (II) and (III) of Section 3.
-/

public section

namespace Papers.arxiv_2509_10322

open Cslib.Logic.PL

universe u

variable {Atom : Type u}

/-- In any interpretation, the disjunction `bigOr Δ hΔ` is false iff every formula in `Δ` is
false. -/
theorem Interpretation.isFalse_bigOr_iff (I : Interpretation Atom)
    (Δ : List (Formula Atom)) (hΔ : Δ ≠ []) :
    I.IsFalse (bigOr Δ hΔ) ↔ ∀ B ∈ Δ, I.IsFalse B := by
  simp only [Interpretation.isFalse_iff, Interpretation.forces_neg]
  constructor
  · intro hFalse B hB w w' hR hFw'
    exact hFalse w w' hR ((I.forces_bigOr_iff w' Δ hΔ).mpr ⟨B, hB, hFw'⟩)
  · intro hAll w w' hR hOr
    obtain ⟨B, hB, hFw'⟩ := (I.forces_bigOr_iff w' Δ hΔ).mp hOr
    exact hAll B hB w w' hR hFw'

/-- In any interpretation, strict-tolerant satisfaction of `Γ ⇒ Δ` (for nonempty finite `Δ`) is
equivalent to strict-tolerant satisfaction of the single-succedent inference
`Γ ⇒ bigOr Δ hΔ`. -/
theorem Interpretation.satisfiesMultiST_iff_satisfiesST_bigOr (I : Interpretation Atom)
    (Γ : Set (Formula Atom)) (Δ : List (Formula Atom)) (hΔ : Δ ≠ []) :
    I.SatisfiesMultiST Γ {B | B ∈ Δ} ↔ I.SatisfiesST ⟨Γ, bigOr Δ hΔ⟩ := by
  rw [Interpretation.satisfiesMultiST_iff, Interpretation.satisfiesST_iff]
  simp only [Set.mem_ofPred_eq, I.isFalse_bigOr_iff Δ hΔ]

/-- General form of Theorem 3.15 for any class `P` of interpretations. -/
theorem stMultiEntails_iff_bigOr (P : Interpretation Atom → Prop)
    (Γ : Set (Formula Atom)) (Δ : List (Formula Atom)) (hΔ : Δ ≠ []) :
    stMultiEntails P Γ {B | B ∈ Δ} ↔ ∀ I, P I → I.SatisfiesST ⟨Γ, bigOr Δ hΔ⟩ := by
  rw [stMultiEntails_iff]
  exact forall_congr' fun I ↦ imp_congr_right fun _ ↦
    I.satisfiesMultiST_iff_satisfiesST_bigOr Γ Δ hΔ

/-- Theorem 3.15 (minimal interpretations): for a nonempty finite succedent `Δ`, the
multi-succedent strict-tolerant inference `Γ ⇒ Δ` holds over minimal interpretations iff
`Γ ⊨_{ST}^m (A₁ ∨ ... ∨ Aₙ)`. -/
theorem stMultiEntails_minimal_iff_stMinimalEntails_bigOr
    (Γ : Set (Formula Atom)) (Δ : List (Formula Atom)) (hΔ : Δ ≠ []) :
    stMultiEntails Interpretation.IsMinimal Γ {B | B ∈ Δ} ↔
      stMinimalEntails Γ (bigOr Δ hΔ) := by
  rw [stMinimalEntails_iff]
  exact stMultiEntails_iff_bigOr Interpretation.IsMinimal Γ Δ hΔ

/-- Theorem 3.15 (intuitionistic interpretations): for a nonempty finite succedent `Δ`, the
multi-succedent strict-tolerant inference `Γ ⇒ Δ` holds over intuitionistic interpretations iff
`Γ ⊨_{ST}^i (A₁ ∨ ... ∨ Aₙ)`. -/
theorem stMultiEntails_intuitionistic_iff_stIntuitionisticEntails_bigOr
    (Γ : Set (Formula Atom)) (Δ : List (Formula Atom)) (hΔ : Δ ≠ []) :
    stMultiEntails Interpretation.IsIntuitionistic Γ {B | B ∈ Δ} ↔
      stIntuitionisticEntails Γ (bigOr Δ hΔ) := by
  rw [stIntuitionisticEntails_iff]
  exact stMultiEntails_iff_bigOr Interpretation.IsIntuitionistic Γ Δ hΔ

/-- Single-succedent classical strict-tolerant consequence coincides with classical
consequence. -/
theorem stClassicalEntails_iff_classicalEntails (Γ : Set (Formula Atom)) (A : Formula Atom) :
    stClassicalEntails Γ A ↔ classicalEntails Γ A := by
  classical
  rw [stClassicalEntails_iff, classicalEntails_iff]
  constructor
  · intro h I hI hΓ
    have hNotFalse : ¬I.IsFalse A := (I.satisfiesST_iff ⟨Γ, A⟩).mp (h I hI) hΓ
    rw [hI.isFalse_iff_not_isTrue] at hNotFalse
    exact not_not.mp hNotFalse
  · intro h I hI
    rw [I.satisfiesST_iff]
    intro hΓ
    rw [hI.isFalse_iff_not_isTrue]
    exact not_not.mpr (h I hI hΓ)

/-- Corollary 3.14: for a nonempty finite succedent `Δ`, the strict-tolerant inference `Γ ⇒ Δ`
holds under classical interpretations iff `Γ ⊨_c (A₁ ∨ ... ∨ Aₙ)`. -/
theorem stMultiEntails_classical_iff_classicalEntails_bigOr
    (Γ : Set (Formula Atom)) (Δ : List (Formula Atom)) (hΔ : Δ ≠ []) :
    stMultiEntails Interpretation.IsClassical Γ {B | B ∈ Δ} ↔
      classicalEntails Γ (bigOr Δ hΔ) := by
  rw [stMultiEntails_iff_bigOr Interpretation.IsClassical Γ Δ hΔ, ← stClassicalEntails_iff]
  exact stClassicalEntails_iff_classicalEntails Γ (bigOr Δ hΔ)

/-- Remark (II) of Section 3: an atomic formula can be neither true nor false in an
intuitionistic (and hence minimal) interpretation. -/
theorem exists_intuitionistic_neither_true_nor_false (a : Atom) :
    ∃ I : Interpretation Atom,
      I.IsIntuitionistic ∧ ¬I.IsTrue (.atom a) ∧ ¬I.IsFalse (.atom a) := by
  let I : Interpretation Atom :=
    { World := ULift.{u} Bool
      nonempty := ⟨ULift.up false⟩
      rel := fun w₁ w₂ ↦ w₁.down = false ∨ w₂.down = true
      refl := fun w ↦ by cases w.down <;> simp
      trans := fun {w₁ w₂ w₃} h₁₂ h₂₃ ↦ by
        rcases h₁₂ with h₁ | h₂
        · exact Or.inl h₁
        · rcases h₂₃ with h₂' | h₃
          · exact absurd (h₂.symm.trans h₂') Bool.false_ne_true.symm
          · exact Or.inr h₃
      atomVal := fun w _ ↦ w.down = true
      botVal := fun _ ↦ False }
  have hInt : I.IsIntuitionistic := by
    rw [Interpretation.isIntuitionistic_iff_atomic]
    refine ⟨fun _ w₁ w₂ hR h₁ ↦ ?_, fun _ h ↦ h⟩
    rcases hR with hFalse | hTrue
    · exact absurd (h₁.symm.trans hFalse) Bool.false_ne_true.symm
    · exact hTrue
  refine ⟨I, hInt, ?_, ?_⟩
  · intro hT
    exact Bool.false_ne_true ((I.isTrue_iff _).mp hT (ULift.up false))
  · intro hF
    exact (I.isFalse_iff _).mp hF (ULift.up true) (ULift.up true) (I.refl _) rfl

/-- The trivial one-world minimal interpretation in which every atom and `⊥` are true
(used in Remark (III) of Section 3 and Theorem 4.7). -/
def trivialMinimalInterpretation (Atom : Type u) : Interpretation Atom where
  World := PUnit.{u + 1}
  nonempty := ⟨PUnit.unit⟩
  rel _ _ := True
  refl _ := trivial
  trans _ _ := trivial
  atomVal _ (_ : Atom) := True
  botVal _ := True

/-- `trivialMinimalInterpretation` is a minimal interpretation. -/
theorem isMinimal_trivialMinimalInterpretation (Atom : Type u) :
    (trivialMinimalInterpretation Atom).IsMinimal := by
  rw [Interpretation.isMinimal_iff_atomic]
  exact ⟨fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- Every formula is forced at the unique world of `trivialMinimalInterpretation`
(the induction step in the proof of Theorem 4.7). -/
theorem forces_trivialMinimalInterpretation (w : (trivialMinimalInterpretation Atom).World)
    (A : Formula Atom) :
    (trivialMinimalInterpretation Atom).forces w A := by
  induction A with
  | atom _ => trivial
  | falsum => trivial
  | and A B ihA ihB => exact ⟨ihA, ihB⟩
  | or A _ ihA _ => exact Or.inl ihA
  | imp A B _ ihB =>
    intro w' _ _
    exact ihB

/-- Remark (III) of Section 3: in minimal logic, a formula can be simultaneously true and
false. -/
theorem exists_minimal_true_and_false (A : Formula Atom) :
    ∃ I : Interpretation Atom, I.IsMinimal ∧ I.IsTrue A ∧ I.IsFalse A := by
  refine ⟨trivialMinimalInterpretation Atom, isMinimal_trivialMinimalInterpretation Atom, ?_, ?_⟩
  · exact (Interpretation.isTrue_iff _ _).mpr fun w ↦ forces_trivialMinimalInterpretation w A
  · exact (Interpretation.isFalse_iff _ _).mpr fun w ↦
      forces_trivialMinimalInterpretation w (neg A)

end Papers.arxiv_2509_10322

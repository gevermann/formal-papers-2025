module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Sobota, "A small remark on
   small-dimensional normed barrelled spaces", arXiv:2511.13355,
   https://arxiv.org/abs/2511.13355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.NullCovering
public import PaperLib.SetTheory.Cardinal.MeagerUniformity
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Analysis.RCLike.Basic

/-!
# Shared Definitions for arXiv:2511.13355

Shared definitions and cardinal characteristic abbreviations for the formalization of Damian
Sobota's note on the algebraic dimension of normed barrelled spaces inside infinite-dimensional
Banach spaces (`arXiv:2511.13355`, `main-rev-02.tex`).

## Main definitions

* `Papers.arxiv_2511_13355.IsIntervalPartition`: partition of `ℕ` into consecutive nonempty
  finite intervals `I m = Finset.Icc a b`.
* `Papers.arxiv_2511_13355.SatisfiesDaggerPrime`: property $(\dagger')$ for a normed space
  `E` over `𝕜` (`RCLike 𝕜`).
* `Papers.arxiv_2511_13355.covLebesgueNull`, `nonMeager`, `boundingNumber`: canonical
  abbreviations for `cov(𝓝)`, `non(𝓜)`, and `𝔟`.

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_13355

/-- A partition of `ℕ` into consecutive nonempty finite intervals `I m`. -/
def IsIntervalPartition (I : ℕ → Finset ℕ) : Prop :=
  (∀ m : ℕ, (I m).Nonempty) ∧
    (∀ m : ℕ, ∃ a b : ℕ, a ≤ b ∧ I m = Finset.Icc a b) ∧
    (∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (I m₁) (I m₂)) ∧
    (∀ k : ℕ, ∃ m : ℕ, k ∈ I m) ∧
    (∀ m₁ m₂ : ℕ, m₁ < m₂ → ∀ i ∈ I m₁, ∀ j ∈ I m₂, i < j)

/-- Unfolding lemma for `IsIntervalPartition`. -/
theorem isIntervalPartition_def (I : ℕ → Finset ℕ) :
    IsIntervalPartition I =
      ((∀ m : ℕ, (I m).Nonempty) ∧
        (∀ m : ℕ, ∃ a b : ℕ, a ≤ b ∧ I m = Finset.Icc a b) ∧
        (∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (I m₁) (I m₂)) ∧
        (∀ k : ℕ, ∃ m : ℕ, k ∈ I m) ∧
        (∀ m₁ m₂ : ℕ, m₁ < m₂ → ∀ i ∈ I m₁, ∀ j ∈ I m₂, i < j)) := by
  rfl

/-- Characterization of `IsIntervalPartition` as a conjunction. -/
@[simp]
theorem isIntervalPartition_iff {I : ℕ → Finset ℕ} :
    IsIntervalPartition I ↔
      (∀ m : ℕ, (I m).Nonempty) ∧
        (∀ m : ℕ, ∃ a b : ℕ, a ≤ b ∧ I m = Finset.Icc a b) ∧
        (∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (I m₁) (I m₂)) ∧
        (∀ k : ℕ, ∃ m : ℕ, k ∈ I m) ∧
        (∀ m₁ m₂ : ℕ, m₁ < m₂ → ∀ i ∈ I m₁, ∀ j ∈ I m₂, i < j) := by
  rw [isIntervalPartition_def]

/-- Every block `I m` of an interval partition of `ℕ` is nonempty. -/
theorem nonempty_of_isIntervalPartition {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) (m : ℕ) :
    (I m).Nonempty :=
  (isIntervalPartition_iff.mp hI).1 m

/-- Every block `I m` of an interval partition of `ℕ` has strictly positive cardinality. -/
theorem card_pos_of_isIntervalPartition {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) (m : ℕ) :
    0 < (I m).card :=
  Finset.card_pos.mpr (nonempty_of_isIntervalPartition hI m)

/-- Every block `I m` of an interval partition of `ℕ` has nonzero cardinality in `ℝ`. -/
theorem card_cast_pos_of_isIntervalPartition {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    (m : ℕ) : (0 : ℝ) < ((I m).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos_of_isIntervalPartition hI m)

/-- Distinct blocks of an interval partition of `ℕ` are disjoint. -/
theorem disjoint_of_isIntervalPartition {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) : Disjoint (I m₁) (I m₂) :=
  (isIntervalPartition_iff.mp hI).2.2.1 m₁ m₂ hne

/-- Every natural number `k` belongs to some block `I m` of an interval partition. -/
theorem exists_mem_of_isIntervalPartition {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    (k : ℕ) : ∃ m : ℕ, k ∈ I m :=
  (isIntervalPartition_iff.mp hI).2.2.2.1 k

/-- Blocks of an interval partition are strictly increasing in index order. -/
theorem lt_of_isIntervalPartition {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    {m₁ m₂ : ℕ} (hm : m₁ < m₂) {i j : ℕ} (hi : i ∈ I m₁) (hj : j ∈ I m₂) : i < j :=
  (isIntervalPartition_iff.mp hI).2.2.2.2 m₁ m₂ hm i hi j hj

/-- Property $(\dagger')$ for a normed space `E` over `𝕜`: there exist unit functionals
`eStar : ℕ → StrongDual 𝕜 E` and an interval partition `I` of `ℕ` such that for every unit
vector `e : E`, the ratios `|{i ∈ I m : 1 / (m + 1) ≤ ‖eStar i e‖}| / |I m|` are summable. -/
def SatisfiesDaggerPrime (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ (eStar : ℕ → StrongDual 𝕜 E) (I : ℕ → Finset ℕ),
    (∀ k : ℕ, ‖eStar k‖ = 1) ∧ IsIntervalPartition I ∧
      ∀ e : E, ‖e‖ = 1 →
        Summable fun m : ℕ ↦
          (((I m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖).card : ℝ) /
            ((I m).card : ℝ)

/-- Unfolding lemma for `SatisfiesDaggerPrime`. -/
theorem satisfiesDaggerPrime_def (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    SatisfiesDaggerPrime 𝕜 E =
      (∃ (eStar : ℕ → StrongDual 𝕜 E) (I : ℕ → Finset ℕ),
        (∀ k : ℕ, ‖eStar k‖ = 1) ∧ IsIntervalPartition I ∧
          ∀ e : E, ‖e‖ = 1 →
            Summable fun m : ℕ ↦
              (((I m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖).card : ℝ) /
                ((I m).card : ℝ)) := by
  rfl

/-- Characterization of `SatisfiesDaggerPrime`. -/
theorem satisfiesDaggerPrime_iff (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    SatisfiesDaggerPrime 𝕜 E ↔
      ∃ (eStar : ℕ → StrongDual 𝕜 E) (I : ℕ → Finset ℕ),
        (∀ k : ℕ, ‖eStar k‖ = 1) ∧ IsIntervalPartition I ∧
          ∀ e : E, ‖e‖ = 1 →
            Summable fun m : ℕ ↦
              (((I m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖).card : ℝ) /
                ((I m).card : ℝ) := by
  rw [satisfiesDaggerPrime_def]

/-- Covering number `cov(𝓝)` of the Lebesgue null ideal on `ℝ`. -/
noncomputable abbrev covLebesgueNull : Cardinal.{0} := PaperLib.Cardinal.covLebesgueNull

/-- Uniformity number `non(𝓜)` of the meager ideal on `ℝ`. -/
noncomputable abbrev nonMeager : Cardinal.{0} := Cardinal.nonMeager

/-- Bounding number `𝔟` of `(ℕ → ℕ, ≤*)`. -/
noncomputable abbrev boundingNumber : Cardinal.{0} := Cardinal.boundingNumber

end Papers.arxiv_2511_13355

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.Perturbation

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Generalized Triple Operator Integrals (GTOI) and Norm Bounds

This module formalizes the definition and norm bounds for Generalized Triple Operator Integrals
(GTOIs) in Section 6.1 of Shih-Yu Chang, *Generalized Double Operator Integrals: Finite
Dimensions* (`arXiv:2503.16239v1`):

1. **Generalized Triple Operator Integrals (`gtoi`, Eq. `eq1:  GTOI def`)**, its eight spectral
   components `gtoiPartsVec`, algebraic linearity in the matrix arguments, and two-variable
   reductions when the symbol `β` is independent of one variable (`gtoi_of_indep_fst`,
   `gtoi_of_indep_snd`, `gtoi_of_indep_snd_eq`, `gtoi_of_indep_trd`).
2. **GTOI Norm Bounds (Theorem 8)**:
   - Hermitian upper bound `‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ ≤ M * ‖Y₁‖ * ‖Y₂‖`
     (`gtoi_norm_le_of_isHermitian`, `gtoi_norm_le_sup_of_isHermitian`).
   - General non-Hermitian projector- and nilpotent-weighted upper bound (`gtoi_norm_le`).
   - Unconditional reverse-triangle lower bound (`gtoi_norm_lower_bound_perm`,
     `exists_gtoi_norm_lower_bound_sorted`).
   - Counterexamples showing that Eq. (`eq1: thm: GTOI norm`) fails for non-Hermitian matrices
     (`counterexample_thm_gtoi_norm_upper`) and Eq. (`eq3: thm: GTOI norm`) fails even for
     Hermitian matrices (`counterexample_thm_gtoi_norm_lower_hermitian`).

## Main declarations

* `Papers.arxiv_2503_16239.gtoi`, `Papers.arxiv_2503_16239.gtoiPartsVec`,
  `Papers.arxiv_2503_16239.gtoi_eq_sum_partsVec`: GTOI and its 8-component expansion.
* `Papers.arxiv_2503_16239.gtoi_linear_comb`, `Papers.arxiv_2503_16239.gtoi_of_indep_fst`,
  `Papers.arxiv_2503_16239.gtoi_of_indep_snd`, `Papers.arxiv_2503_16239.gtoi_of_indep_trd`,
  `Papers.arxiv_2503_16239.gtoi_of_indep_snd_eq`: algebraic and two-variable reductions.
* `Papers.arxiv_2503_16239.gtoi_norm_le_of_isHermitian`,
  `Papers.arxiv_2503_16239.gtoi_norm_le_sup_of_isHermitian`,
  `Papers.arxiv_2503_16239.gtoi_norm_le`,
  `Papers.arxiv_2503_16239.gtoi_norm_lower_bound_perm`,
  `Papers.arxiv_2503_16239.exists_gtoi_norm_lower_bound_sorted`: Theorem 8 norm bounds.
* `Papers.arxiv_2503_16239.counterexample_thm_gtoi_norm_upper`,
  `Papers.arxiv_2503_16239.counterexample_thm_gtoi_norm_lower_hermitian`: counterexamples.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex`:
  - Section 6, Eq. (`eq1:  GTOI def`, lines 1358–1369).
  - Theorem 8 (`\label{thm: GTOI norm}`, lines 1373–1429).

## Formalization Notes

* Theorem 8 (`\label{thm: GTOI norm}`, lines 1377–1422): Eq. (`eq1: thm: GTOI norm`) with
  projector-free `max |β|` coefficients holds for Hermitian matrices (`gtoi_norm_le_of_isHermitian`)
  but fails for non-Hermitian matrices with oblique spectral projectors
  (`counterexample_thm_gtoi_norm_upper`); Eq. (`eq3: thm: GTOI norm`) fails even for Hermitian
  matrices because `‖P₁ Y₁ P₂ Y₂ P₃‖` can vanish for nonzero `Y₁, Y₂` with orthogonal supports
  (`counterexample_thm_gtoi_norm_lower_hermitian`).
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix Topology
open scoped Matrix.Norms.Frobenius BigOperators InnerProductSpace

/-! ### 1. Generalized Triple Operator Integrals (GTOI) -/

section GTOIDefinition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized Triple Operator Integral `T_β^{X₁, X₂, X₃}(Y₁, Y₂)` (`eq1:  GTOI def`) for
arbitrary complex matrices `X₁, X₂, X₃, Y₁, Y₂ : Matrix ι ι ℂ`. -/
noncomputable def gtoi (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset X₃,
    ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
    ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
    ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
      (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
        ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
        (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
          spectralFactor X₃ lam₃ q₃)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gtoi`. -/
theorem gtoi_def (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ Y₁ Y₂ =
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset X₃,
        ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
              spectralFactor X₃ lam₃ q₃) := rfl

/-- Individual `P`/`N` sector component `A₁, ..., A₈` (`eq1-1: thm: GTOI norm`) indexed by
three booleans `(s₁, s₂, s₃)` selecting projector (`false`) or nilpotent (`true`) ranges. -/
noncomputable def gtoiPart (s₁ s₂ s₃ : Bool) (β : ℂ × ℂ × ℂ → ℂ)
    (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let rng (X : Matrix ι ι ℂ) (lam : ℂ) (s : Bool) : Finset ℕ :=
    if s then Finset.Ico 1 (nilpotencyClass (spectralNilp X lam)) else {0}
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset X₃,
    ∑ q₁ ∈ rng X₁ lam₁ s₁, ∑ q₂ ∈ rng X₂ lam₂ s₂, ∑ q₃ ∈ rng X₃ lam₃ s₃,
      (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
        ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
        (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
          spectralFactor X₃ lam₃ q₃)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gtoiPart`. -/
theorem gtoiPart_def (s₁ s₂ s₃ : Bool) (β : ℂ × ℂ × ℂ → ℂ)
    (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) :
    gtoiPart s₁ s₂ s₃ β X₁ X₂ X₃ Y₁ Y₂ =
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset X₃,
        ∑ q₁ ∈ (if s₁ then Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)) else {0}),
        ∑ q₂ ∈ (if s₂ then Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)) else {0}),
        ∑ q₃ ∈ (if s₃ then Finset.Ico 1 (nilpotencyClass (spectralNilp X₃ lam₃)) else {0}),
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
              spectralFactor X₃ lam₃ q₃) := rfl

/-- The 8-vector `[A₁, ..., A₈]` of GTOI components (`eq1-1: thm: GTOI norm`), indexed by
`Fin 8` in order `PPP, PPN, PNP, NPP, PNN, NPN, NNP, NNN`. -/
noncomputable def gtoiPartsVec (β : ℂ × ℂ × ℂ → ℂ)
    (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) : Fin 8 → Matrix ι ι ℂ :=
  ![gtoiPart false false false β X₁ X₂ X₃ Y₁ Y₂,
    gtoiPart false false true β X₁ X₂ X₃ Y₁ Y₂,
    gtoiPart false true false β X₁ X₂ X₃ Y₁ Y₂,
    gtoiPart true false false β X₁ X₂ X₃ Y₁ Y₂,
    gtoiPart false true true β X₁ X₂ X₃ Y₁ Y₂,
    gtoiPart true false true β X₁ X₂ X₃ Y₁ Y₂,
    gtoiPart true true false β X₁ X₂ X₃ Y₁ Y₂,
    gtoiPart true true true β X₁ X₂ X₃ Y₁ Y₂]

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gtoiPartsVec`. -/
theorem gtoiPartsVec_def (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) :
    gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ =
      ![gtoiPart false false false β X₁ X₂ X₃ Y₁ Y₂,
        gtoiPart false false true β X₁ X₂ X₃ Y₁ Y₂,
        gtoiPart false true false β X₁ X₂ X₃ Y₁ Y₂,
        gtoiPart true false false β X₁ X₂ X₃ Y₁ Y₂,
        gtoiPart false true true β X₁ X₂ X₃ Y₁ Y₂,
        gtoiPart true false true β X₁ X₂ X₃ Y₁ Y₂,
        gtoiPart true true false β X₁ X₂ X₃ Y₁ Y₂,
        gtoiPart true true true β X₁ X₂ X₃ Y₁ Y₂] := rfl

private lemma sum_range_split_of_one_le {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → M) :
    (∑ q ∈ Finset.range n, f q) =
      (∑ q ∈ ({0} : Finset ℕ), f q) + ∑ q ∈ Finset.Ico 1 n, f q := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, Finset.sum_singleton]

private lemma sum_three_range_split {M : Type*} [AddCommGroup M] {n₁ n₂ n₃ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃) (f : ℕ → ℕ → ℕ → M) :
    (∑ q₁ ∈ Finset.range n₁, ∑ q₂ ∈ Finset.range n₂, ∑ q₃ ∈ Finset.range n₃, f q₁ q₂ q₃) =
      (∑ q₁ ∈ ({0} : Finset ℕ), ∑ q₂ ∈ ({0} : Finset ℕ), ∑ q₃ ∈ ({0} : Finset ℕ), f q₁ q₂ q₃) +
      (∑ q₁ ∈ ({0} : Finset ℕ), ∑ q₂ ∈ ({0} : Finset ℕ),
        ∑ q₃ ∈ Finset.Ico 1 n₃, f q₁ q₂ q₃) +
      (∑ q₁ ∈ ({0} : Finset ℕ), ∑ q₂ ∈ Finset.Ico 1 n₂,
        ∑ q₃ ∈ ({0} : Finset ℕ), f q₁ q₂ q₃) +
      (∑ q₁ ∈ Finset.Ico 1 n₁, ∑ q₂ ∈ ({0} : Finset ℕ),
        ∑ q₃ ∈ ({0} : Finset ℕ), f q₁ q₂ q₃) +
      (∑ q₁ ∈ ({0} : Finset ℕ), ∑ q₂ ∈ Finset.Ico 1 n₂,
        ∑ q₃ ∈ Finset.Ico 1 n₃, f q₁ q₂ q₃) +
      (∑ q₁ ∈ Finset.Ico 1 n₁, ∑ q₂ ∈ ({0} : Finset ℕ),
        ∑ q₃ ∈ Finset.Ico 1 n₃, f q₁ q₂ q₃) +
      (∑ q₁ ∈ Finset.Ico 1 n₁, ∑ q₂ ∈ Finset.Ico 1 n₂,
        ∑ q₃ ∈ ({0} : Finset ℕ), f q₁ q₂ q₃) +
      (∑ q₁ ∈ Finset.Ico 1 n₁, ∑ q₂ ∈ Finset.Ico 1 n₂,
        ∑ q₃ ∈ Finset.Ico 1 n₃, f q₁ q₂ q₃) := by
  have hs2 : ∀ q₁,
      (∑ q₂ ∈ Finset.range n₂, ∑ q₃ ∈ Finset.range n₃, f q₁ q₂ q₃) =
        (∑ q₂ ∈ ({0} : Finset ℕ), ∑ q₃ ∈ ({0} : Finset ℕ), f q₁ q₂ q₃) +
        (∑ q₂ ∈ ({0} : Finset ℕ), ∑ q₃ ∈ Finset.Ico 1 n₃, f q₁ q₂ q₃) +
        (∑ q₂ ∈ Finset.Ico 1 n₂, ∑ q₃ ∈ ({0} : Finset ℕ), f q₁ q₂ q₃) +
        (∑ q₂ ∈ Finset.Ico 1 n₂, ∑ q₃ ∈ Finset.Ico 1 n₃, f q₁ q₂ q₃) := by
    intro q₁
    simp_rw [sum_range_split_of_one_le hn₃, Finset.sum_add_distrib]
    rw [sum_range_split_of_one_le hn₂, sum_range_split_of_one_le hn₂]
    abel
  rw [Finset.sum_congr rfl fun q₁ _ ↦ hs2 q₁]
  simp only [Finset.sum_add_distrib]
  rw [sum_range_split_of_one_le hn₁, sum_range_split_of_one_le hn₁,
    sum_range_split_of_one_le hn₁, sum_range_split_of_one_le hn₁]
  abel

/-- Eight-part expansion `gtoi β X₁ X₂ X₃ Y₁ Y₂ = ∑ k : Fin 8, gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ k`
(`eq1-1: thm: GTOI norm`). -/
theorem gtoi_eq_sum_partsVec (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ Y₁ Y₂ = ∑ k : Fin 8, gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ k := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoiPartsVec_def, Fin.sum_univ_eight]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [gtoi_def, gtoiPart_def, Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₂ _ ↦
    Finset.sum_congr rfl fun lam₃ _ ↦
      sum_three_range_split (one_le_nilpotencyClass_spectralNilp X₁ lam₁)
        (one_le_nilpotencyClass_spectralNilp X₂ lam₂) (one_le_nilpotencyClass_spectralNilp X₃ lam₃)
        (fun q₁ q₂ q₃ ↦ (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
          ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
          (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
            spectralFactor X₃ lam₃ q₃))]
  simp only [Finset.sum_add_distrib]

@[simp, grind =]
theorem gtoi_zero_left (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₂ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ 0 Y₂ = 0 := by simp [gtoi_def]

@[simp, grind =]
theorem gtoi_zero_right (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ Y₁ 0 = 0 := by simp [gtoi_def]

@[simp, grind =]
theorem gtoi_add_left (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₁' Y₂ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ (Y₁ + Y₁') Y₂ = gtoi β X₁ X₂ X₃ Y₁ Y₂ + gtoi β X₁ X₂ X₃ Y₁' Y₂ := by
  simp only [gtoi_def, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem gtoi_sub_left (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₁' Y₂ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ (Y₁ - Y₁') Y₂ = gtoi β X₁ X₂ X₃ Y₁ Y₂ - gtoi β X₁ X₂ X₃ Y₁' Y₂ := by
  simp only [gtoi_def, mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem gtoi_add_right (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ Y₂' : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ Y₁ (Y₂ + Y₂') = gtoi β X₁ X₂ X₃ Y₁ Y₂ + gtoi β X₁ X₂ X₃ Y₁ Y₂' := by
  simp only [gtoi_def, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem gtoi_sub_right (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ Y₂' : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ Y₁ (Y₂ - Y₂') = gtoi β X₁ X₂ X₃ Y₁ Y₂ - gtoi β X₁ X₂ X₃ Y₁ Y₂' := by
  simp only [gtoi_def, mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem gtoi_smul_left (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ : Matrix ι ι ℂ) (c : ℂ)
    (Y₁ Y₂ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ (c • Y₁) Y₂ = c • gtoi β X₁ X₂ X₃ Y₁ Y₂ := by
  simp only [gtoi_def, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_comm c]

@[simp, grind =]
theorem gtoi_smul_right (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ : Matrix ι ι ℂ) (c : ℂ)
    (Y₂ : Matrix ι ι ℂ) :
    gtoi β X₁ X₂ X₃ Y₁ (c • Y₂) = c • gtoi β X₁ X₂ X₃ Y₁ Y₂ := by
  simp only [gtoi_def, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_comm c]

/-- Symbol linearity for `gtoi` when `β₁, β₂` are jointly analytic on `eigFinset X₁ ×ˢ ...`. -/
theorem gtoi_linear_comb (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) (c₁ c₂ : ℂ)
    {β₁ β₂ : ℂ × ℂ × ℂ → ℂ}
    (h₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      AnalyticAt ℂ β₁ (lam₁, lam₂, lam₃))
    (h₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      AnalyticAt ℂ β₂ (lam₁, lam₂, lam₃)) :
    gtoi (fun p ↦ c₁ * β₁ p + c₂ * β₂ p) X₁ X₂ X₃ Y₁ Y₂ =
      c₁ • gtoi β₁ X₁ X₂ X₃ Y₁ Y₂ + c₂ • gtoi β₂ X₁ X₂ X₃ Y₁ Y₂ := by
  rw [gtoi_def, gtoi_def, gtoi_def]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun l₂ hl₂ ↦
    Finset.sum_congr rfl fun l₃ hl₃ ↦ Finset.sum_congr rfl fun q₁ _ ↦
      Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₃ _ ↦ ?_
  have han₁ := h₁ l₁ hl₁ l₂ hl₂ l₃ hl₃
  have han₂ := h₂ l₁ hl₁ l₂ hl₂ l₃ hl₃
  rw [trivarPartialDeriv_add (β₁ := fun p ↦ c₁ * β₁ p) (β₂ := fun p ↦ c₂ * β₂ p)
      (analyticAt_const.mul han₁) (analyticAt_const.mul han₂),
    trivarPartialDeriv_const_mul, trivarPartialDeriv_const_mul, add_div, add_smul,
    smul_smul, smul_smul, mul_div_assoc', mul_div_assoc']

/-- Extending derivative summation bounds in `gtoi` above `nilpotencyClass` leaves `gtoi`
unchanged. -/
theorem gtoi_eq_sum_of_le (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ)
    {M₁ M₂ M₃ : ℂ → ℕ}
    (hM₁ : ∀ lam₁ ∈ eigFinset X₁, nilpotencyClass (spectralNilp X₁ lam₁) ≤ M₁ lam₁)
    (hM₂ : ∀ lam₂ ∈ eigFinset X₂, nilpotencyClass (spectralNilp X₂ lam₂) ≤ M₂ lam₂)
    (hM₃ : ∀ lam₃ ∈ eigFinset X₃, nilpotencyClass (spectralNilp X₃ lam₃) ≤ M₃ lam₃) :
    gtoi β X₁ X₂ X₃ Y₁ Y₂ =
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset X₃,
        ∑ q₁ ∈ Finset.range (M₁ lam₁),
        ∑ q₂ ∈ Finset.range (M₂ lam₂),
        ∑ q₃ ∈ Finset.range (M₃ lam₃),
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
              spectralFactor X₃ lam₃ q₃) := by
  rw [gtoi_def]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
    Finset.sum_congr rfl fun lam₃ hl₃ ↦ ?_
  refine (Finset.sum_subset (Finset.range_mono (hM₁ lam₁ hl₁)) fun q₁ _ hq₁ ↦ ?_).trans ?_
  · have hge := not_lt.mp (Finset.mem_range.not.mp hq₁)
    refine Finset.sum_eq_zero fun q₂ _ ↦ Finset.sum_eq_zero fun q₃ _ ↦ ?_
    rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₁ lam₁ hge, zero_mul, zero_mul, zero_mul,
      zero_mul, smul_zero]
  · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    refine (Finset.sum_subset (Finset.range_mono (hM₂ lam₂ hl₂)) fun q₂ _ hq₂ ↦ ?_).trans ?_
    · have hge := not_lt.mp (Finset.mem_range.not.mp hq₂)
      refine Finset.sum_eq_zero fun q₃ _ ↦ ?_
      rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₂ lam₂ hge, mul_zero, zero_mul, zero_mul,
        smul_zero]
    · refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      exact Finset.sum_subset (Finset.range_mono (hM₃ lam₃ hl₃)) fun q₃ _ hq₃ ↦ by
        have hge := not_lt.mp (Finset.mem_range.not.mp hq₃)
        rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₃ lam₃ hge, mul_zero, smul_zero]

/-- If `β(z₁, z₂, z₃) = γ(z₁, z₃)` is independent of `z₂`, then
`gtoi β X₁ X₂ X₃ 1 Y = gdoi γ X₁ X₃ Y`. -/
theorem gtoi_of_indep_snd (γ : ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y : Matrix ι ι ℂ) :
    gtoi (fun p ↦ γ (p.1, p.2.2)) X₁ X₂ X₃ 1 Y = gdoi γ X₁ X₃ Y := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_def, gdoi_def]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  have hdrop₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₃ ∈ eigFinset X₃, ∀ lam₂ ∈ eigFinset X₂,
      (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ γ (p.1, p.2.2)) lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * 1 * spectralFactor X₂ lam₂ q₂ * Y *
              spectralFactor X₃ lam₃ q₃)) =
      ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (bivarPartialDeriv q₁ q₃ γ lam₁ lam₃ / ((q₁.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * spectralProj X₂ lam₂ * Y * spectralFactor X₃ lam₃ q₃) :=
    fun lam₁ _ lam₃ _ lam₂ _ ↦ by
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
      rw [trivarPartialDeriv_of_indep_snd, ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one,
        mul_one, spectralFactor_zero, mul_one]
    · intro q₂ _ hq₂
      exact Finset.sum_eq_zero fun q₃ _ ↦ by
        rw [trivarPartialDeriv_of_indep_snd, ite_eq_right hq₂, zero_div, zero_smul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (one_le_nilpotencyClass_spectralNilp X₂ lam₂)) h0
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₃ hl₃ ↦ ?_
  rw [Finset.sum_congr rfl fun lam₂ hl₂ ↦ hdrop₂ lam₁ hl₁ lam₃ hl₃ lam₂ hl₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  simp only [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_spectralProj, mul_one]

/-- If `β(z₁, z₂, z₃) = γ(z₂, z₃)` is independent of `z₁`, then
`gtoi β X₁ X₂ X₃ 1 Y = gdoi γ X₂ X₃ Y`. -/
theorem gtoi_of_indep_fst (γ : ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y : Matrix ι ι ℂ) :
    gtoi (fun p ↦ γ (p.2.1, p.2.2)) X₁ X₂ X₃ 1 Y = gdoi γ X₂ X₃ Y := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_def, gdoi_def]
  have hdrop₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ γ (p.2.1, p.2.2)) lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * 1 * spectralFactor X₂ lam₂ q₂ * Y *
              spectralFactor X₃ lam₃ q₃)) =
      ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (bivarPartialDeriv q₂ q₃ γ lam₂ lam₃ / ((q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralProj X₁ lam₁ * spectralFactor X₂ lam₂ q₂ * Y * spectralFactor X₃ lam₃ q₃) :=
    fun lam₁ _ lam₂ _ lam₃ _ ↦ by
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₃ _ ↦ ?_
      rw [trivarPartialDeriv_of_indep_fst, ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one,
        one_mul, spectralFactor_zero, mul_one]
    · intro q₁ _ hq₁
      exact Finset.sum_eq_zero fun q₂ _ ↦ Finset.sum_eq_zero fun q₃ _ ↦ by
        rw [trivarPartialDeriv_of_indep_fst, ite_eq_right hq₁, zero_div, zero_smul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (one_le_nilpotencyClass_spectralNilp X₁ lam₁)) h0
  refine (Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
    Finset.sum_congr rfl fun lam₃ hl₃ ↦ hdrop₁ lam₁ hl₁ lam₂ hl₂ lam₃ hl₃).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₃ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  simp only [← Finset.smul_sum, ← Finset.sum_mul, sum_spectralProj, one_mul]

/-- Right-slot independent-of-third-variable reduction:
`gtoi (fun p ↦ γ (p.1, p.2.1)) X₁ X₂ X₃ Y 1 = gdoi γ X₁ X₂ Y`. -/
theorem gtoi_of_indep_trd (γ : ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y : Matrix ι ι ℂ) :
    gtoi (fun p ↦ γ (p.1, p.2.1)) X₁ X₂ X₃ Y 1 = gdoi γ X₁ X₂ Y := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_def, gdoi_def]
  have htrd : ∀ q₁ q₂ q₃ z₁ z₂ z₃,
      trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ γ (p.1, p.2.1)) z₁ z₂ z₃ =
        if q₃ = 0 then bivarPartialDeriv q₁ q₂ γ z₁ z₂ else 0 := by
    intro q₁ q₂ q₃ z₁ z₂ z₃
    split_ifs with h
    · subst h; simp [trivarPartialDeriv_def, bivarPartialDeriv_def]
    · simp [trivarPartialDeriv_def, iteratedDeriv_const, h]
  have hdrop₃ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ γ (p.1, p.2.1)) lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂ * 1 *
              spectralFactor X₃ lam₃ q₃)) =
      ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv q₁ q₂ γ lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂ * spectralProj X₃ lam₃) :=
    fun lam₁ _ lam₂ _ lam₃ _ ↦ by
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · rw [htrd, ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one, mul_one,
        spectralFactor_zero, mul_one]
    · intro q₃ _ hq₃
      rw [htrd, ite_eq_right hq₃, zero_div, zero_smul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (one_le_nilpotencyClass_spectralNilp X₃ lam₃)) h0
  refine (Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
    Finset.sum_congr rfl fun lam₃ hl₃ ↦ hdrop₃ lam₁ hl₁ lam₂ hl₂ lam₃ hl₃).trans ?_
  refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [← Finset.smul_sum, ← Finset.mul_sum, sum_spectralProj, mul_one]

/-- General independent-of-second-variable reduction:
`gtoi (fun p ↦ γ (p.1, p.2.2)) X₁ X₂ X₃ Y₁ Y₂ = gdoi γ X₁ X₃ (Y₁ * Y₂)`. -/
theorem gtoi_of_indep_snd_eq (γ : ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) :
    gtoi (fun p ↦ γ (p.1, p.2.2)) X₁ X₂ X₃ Y₁ Y₂ =
      gdoi γ X₁ X₃ (Y₁ * Y₂) := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_def, gdoi_def]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₃ _ ↦ ?_
  have hdrop₂ : ∀ lam₂ ∈ eigFinset X₂,
      (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ γ (p.1, p.2.2)) lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
              spectralFactor X₃ lam₃ q₃)) =
      ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (bivarPartialDeriv q₁ q₃ γ lam₁ lam₃ / ((q₁.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralProj X₂ lam₂ * Y₂ *
              spectralFactor X₃ lam₃ q₃) := fun lam₂ _ ↦ by
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
      rw [trivarPartialDeriv_of_indep_snd, ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one,
        mul_one, spectralFactor_zero]
    · intro q₂ _ hq₂
      exact Finset.sum_eq_zero fun q₃ _ ↦ by
        rw [trivarPartialDeriv_of_indep_snd, ite_eq_right hq₂, zero_div, zero_smul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (one_le_nilpotencyClass_spectralNilp X₂ lam₂)) h0
  rw [Finset.sum_congr rfl hdrop₂, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  simp only [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, sum_spectralProj,
    one_mul]

end GTOIDefinition

/-! ### 2. Theorem 8: GTOI Norm Bounds and Counterexamples -/

section GTOINormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma frobenius_norm_sum_sq_eq_sum_sq_of_orth {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (horth : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ⟪f x, f y⟫_ℂ = 0) :
    ‖∑ x ∈ s, f x‖ ^ 2 = ∑ x ∈ s, ‖f x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum0 : ⟪f a, ∑ x ∈ t, f x⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun x hx ↦
        horth a (Finset.mem_insert_self a t) x (Finset.mem_insert_of_mem hx)
          (ne_of_mem_of_not_mem hx ha).symm
    have hadd := @norm_add_sq ℂ (Matrix ι ι ℂ) _ _ _ (f a) (∑ x ∈ t, f x)
    rw [hsum0, map_zero, mul_zero, add_zero] at hadd
    rw [hadd, ih fun x hx y hy hxy ↦
      horth x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy]

private lemma frobenius_norm_sq_eq_sum_hermitian_left_tr {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ lam ∈ eigFinset X, ‖spectralProj X lam * A‖ ^ 2 := by
  have hsum : ∑ lam ∈ eigFinset X, spectralProj X lam * A = A := by
    rw [← Finset.sum_mul, sum_spectralProj, one_mul]
  have horth : ∀ lam ∈ eigFinset X, ∀ mu ∈ eigFinset X, lam ≠ mu →
      ⟪spectralProj X lam * A, spectralProj X mu * A⟫_ℂ = 0 := by
    intro lam _ mu _ hne
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_spectralProj_of_isHermitian hX lam).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (spectralProj X lam) (spectralProj X mu) A,
      spectralProj_mul_of_ne hne, zero_mul, mul_zero, Matrix.trace_zero]
  conv_lhs => rw [← hsum]
  exact frobenius_norm_sum_sq_eq_sum_sq_of_orth (eigFinset X) _ horth

private lemma frobenius_norm_sum_trilateral_sq_of_isHermitian
    {X₁ X₃ : Matrix ι ι ℂ} (hX₁ : X₁.IsHermitian) (hX₃ : X₃.IsHermitian)
    (Z : ℂ → ℂ → Matrix ι ι ℂ) :
    ‖∑ lam₁ ∈ eigFinset X₁, ∑ lam₃ ∈ eigFinset X₃,
        spectralProj X₁ lam₁ * Z lam₁ lam₃ * spectralProj X₃ lam₃‖ ^ 2 =
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₃ ∈ eigFinset X₃,
        ‖spectralProj X₁ lam₁ * Z lam₁ lam₃ * spectralProj X₃ lam₃‖ ^ 2 := by
  have houter : ∀ lam₁ ∈ eigFinset X₁, ∀ mu₁ ∈ eigFinset X₁, lam₁ ≠ mu₁ →
      ⟪∑ lam₃ ∈ eigFinset X₃, spectralProj X₁ lam₁ * Z lam₁ lam₃ * spectralProj X₃ lam₃,
        ∑ mu₃ ∈ eigFinset X₃, spectralProj X₁ mu₁ * Z mu₁ mu₃ * spectralProj X₃ mu₃⟫_ℂ = 0 := by
    intro lam₁ _ mu₁ _ hne
    have hL : (∑ lam₃ ∈ eigFinset X₃,
          spectralProj X₁ lam₁ * Z lam₁ lam₃ * spectralProj X₃ lam₃) =
        spectralProj X₁ lam₁ * ∑ lam₃ ∈ eigFinset X₃, Z lam₁ lam₃ * spectralProj X₃ lam₃ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    have hR : (∑ mu₃ ∈ eigFinset X₃,
          spectralProj X₁ mu₁ * Z mu₁ mu₃ * spectralProj X₃ mu₃) =
        spectralProj X₁ mu₁ * ∑ mu₃ ∈ eigFinset X₃, Z mu₁ mu₃ * spectralProj X₃ mu₃ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hL, hR, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_spectralProj_of_isHermitian hX₁ lam₁).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (spectralProj X₁ lam₁) (spectralProj X₁ mu₁),
      spectralProj_mul_of_ne hne, zero_mul, mul_zero, Matrix.trace_zero]
  rw [frobenius_norm_sum_sq_eq_sum_sq_of_orth (eigFinset X₁) _ houter]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
  have hinner : ∀ lam₃ ∈ eigFinset X₃, ∀ mu₃ ∈ eigFinset X₃, lam₃ ≠ mu₃ →
      ⟪spectralProj X₁ lam₁ * Z lam₁ lam₃ * spectralProj X₃ lam₃,
        spectralProj X₁ lam₁ * Z lam₁ mu₃ * spectralProj X₃ mu₃⟫_ℂ = 0 := by
    intro lam₃ _ mu₃ _ hne
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_spectralProj_of_isHermitian hX₃ lam₃).eq, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Matrix.mul_assoc (spectralProj X₁ lam₁ * Z lam₁ mu₃)
        (spectralProj X₃ mu₃) (spectralProj X₃ lam₃),
      spectralProj_mul_of_ne hne.symm, mul_zero, zero_mul, Matrix.trace_zero]
  exact frobenius_norm_sum_sq_eq_sum_sq_of_orth (eigFinset X₃) _ hinner

/-- Hermitian Theorem 8 upper bound (`eq1: thm: GTOI norm`): when `X₁, X₂, X₃` are Hermitian and
`0 ≤ M` bounds `‖β (lam₁, lam₂, lam₃)‖` on `eigFinset X₁ × eigFinset X₂ × eigFinset X₃`,
`‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ ≤ M * ‖Y₁‖ * ‖Y₂‖`. -/
theorem gtoi_norm_le_of_isHermitian (β : ℂ × ℂ × ℂ → ℂ) {X₁ X₂ X₃ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (hX₃ : X₃.IsHermitian)
    (Y₁ Y₂ : Matrix ι ι ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      ‖β (lam₁, lam₂, lam₃)‖ ≤ M) :
    ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ ≤ M * ‖Y₁‖ * ‖Y₂‖ := by
  by_cases hι : IsEmpty ι
  · have hz : gtoi β X₁ X₂ X₃ Y₁ Y₂ = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg hM0 (norm_nonneg Y₁)) (norm_nonneg Y₂)
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let Z (lam₁ lam₃ : ℂ) : Matrix ι ι ℂ :=
    ∑ lam₂ ∈ eigFinset X₂,
      β (lam₁, lam₂, lam₃) • (Y₁ * spectralProj X₂ lam₂)
  have hg_eq : gtoi β X₁ X₂ X₃ Y₁ Y₂ =
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₃ ∈ eigFinset X₃,
        spectralProj X₁ lam₁ * (Z lam₁ lam₃ * Y₂) * spectralProj X₃ lam₃ := by
    rw [gtoi_def]
    refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam₃ _ ↦ ?_
    have h2 : ∀ lam₂ ∈ eigFinset X₂,
        (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
            (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
              ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
              (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
                spectralFactor X₃ lam₃ q₃)) =
        β (lam₁, lam₂, lam₃) •
          (spectralProj X₁ lam₁ * Y₁ * spectralProj X₂ lam₂ * Y₂ * spectralProj X₃ lam₃) := by
      intro lam₂ _
      simp [nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₁,
        nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₂,
        nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₃]
    rw [Finset.sum_congr rfl h2]
    dsimp only [Z]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hsq : ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ ^ 2 ≤ (M * ‖Y₁‖ * ‖Y₂‖) ^ 2 := by
    rw [hg_eq, frobenius_norm_sum_trilateral_sq_of_isHermitian hX₁ hX₃ (fun l₁ l₃ ↦ Z l₁ l₃ * Y₂)]
    have hterm : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₃ ∈ eigFinset X₃,
        ‖spectralProj X₁ lam₁ * (Z lam₁ lam₃ * Y₂) * spectralProj X₃ lam₃‖ ^ 2 ≤
          M ^ 2 * ‖spectralProj X₁ lam₁ * Y₁‖ ^ 2 * ‖Y₂ * spectralProj X₃ lam₃‖ ^ 2 := by
      intro lam₁ hl₁ lam₃ hl₃
      have hcomm : spectralProj X₁ lam₁ * Z lam₁ lam₃ =
          ∑ lam₂ ∈ eigFinset X₂,
            β (lam₁, lam₂, lam₃) • ((spectralProj X₁ lam₁ * Y₁) * spectralProj X₂ lam₂) := by
        dsimp only [Z]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_; rw [mul_smul_comm, mul_assoc]
      have hnormZ : ‖spectralProj X₁ lam₁ * Z lam₁ lam₃‖ ≤
          M * ‖spectralProj X₁ lam₁ * Y₁‖ := by
        rw [hcomm]
        exact norm_sum_spectralProj_mul_le_of_isHermitian hX₂ (spectralProj X₁ lam₁ * Y₁)
          (fun lam₂ ↦ β (lam₁, lam₂, lam₃)) hM0 fun lam₂ hl₂ ↦ hM lam₁ hl₁ lam₂ hl₂ lam₃ hl₃
      have hsplit : spectralProj X₁ lam₁ * (Z lam₁ lam₃ * Y₂) * spectralProj X₃ lam₃ =
          (spectralProj X₁ lam₁ * Z lam₁ lam₃) * (Y₂ * spectralProj X₃ lam₃) := by
        simp only [mul_assoc]
      have hnorm : ‖spectralProj X₁ lam₁ * (Z lam₁ lam₃ * Y₂) * spectralProj X₃ lam₃‖ ≤
          M * ‖spectralProj X₁ lam₁ * Y₁‖ * ‖Y₂ * spectralProj X₃ lam₃‖ := by
        rw [hsplit]
        exact (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right hnormZ (norm_nonneg _))
      calc
        ‖spectralProj X₁ lam₁ * (Z lam₁ lam₃ * Y₂) * spectralProj X₃ lam₃‖ ^ 2
            ≤ (M * ‖spectralProj X₁ lam₁ * Y₁‖ * ‖Y₂ * spectralProj X₃ lam₃‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = M ^ 2 * ‖spectralProj X₁ lam₁ * Y₁‖ ^ 2 * ‖Y₂ * spectralProj X₃ lam₃‖ ^ 2 := by ring
    calc
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₃ ∈ eigFinset X₃,
          ‖spectralProj X₁ lam₁ * (Z lam₁ lam₃ * Y₂) * spectralProj X₃ lam₃‖ ^ 2
          ≤ ∑ lam₁ ∈ eigFinset X₁, ∑ lam₃ ∈ eigFinset X₃,
              M ^ 2 * ‖spectralProj X₁ lam₁ * Y₁‖ ^ 2 * ‖Y₂ * spectralProj X₃ lam₃‖ ^ 2 :=
            Finset.sum_le_sum fun l₁ hl₁ ↦ Finset.sum_le_sum fun l₃ hl₃ ↦ hterm l₁ hl₁ l₃ hl₃
      _ = M ^ 2 * (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁ * Y₁‖ ^ 2) *
            ∑ lam₃ ∈ eigFinset X₃, ‖Y₂ * spectralProj X₃ lam₃‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = M ^ 2 * ‖Y₁‖ ^ 2 * ‖Y₂‖ ^ 2 := by
          rw [← frobenius_norm_sq_eq_sum_hermitian_left_tr hX₁ Y₁]
          have hright : ∑ lam₃ ∈ eigFinset X₃, ‖Y₂ * spectralProj X₃ lam₃‖ ^ 2 = ‖Y₂‖ ^ 2 := by
            have hid : ∑ lam₃ ∈ eigFinset X₃, Y₂ * spectralProj X₃ lam₃ = Y₂ := by
              rw [← Finset.mul_sum, sum_spectralProj, mul_one]
            have horth : ∀ l ∈ eigFinset X₃, ∀ m ∈ eigFinset X₃, l ≠ m →
                ⟪Y₂ * spectralProj X₃ l, Y₂ * spectralProj X₃ m⟫_ℂ = 0 := by
              intro l _ m _ hne
              rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
                (isHermitian_spectralProj_of_isHermitian hX₃ l).eq, Matrix.trace_mul_comm,
                ← Matrix.mul_assoc, Matrix.mul_assoc Y₂ (spectralProj X₃ m) (spectralProj X₃ l),
                spectralProj_mul_of_ne hne.symm, mul_zero, zero_mul, Matrix.trace_zero]
            conv_rhs => rw [← hid]
            symm
            exact frobenius_norm_sum_sq_eq_sum_sq_of_orth (eigFinset X₃) _ horth
          rw [hright]
      _ = (M * ‖Y₁‖ * ‖Y₂‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hM0 (norm_nonneg Y₁))
    (norm_nonneg Y₂))).mp hsq

/-- Supremum specialization of `gtoi_norm_le_of_isHermitian` matching the literal `max |β|`
coefficient of Theorem 8 (`eq1: thm: GTOI norm`) for Hermitian matrices. -/
theorem gtoi_norm_le_sup_of_isHermitian [Nonempty ι] (β : ℂ × ℂ × ℂ → ℂ)
    {X₁ X₂ X₃ : Matrix ι ι ℂ} (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (hX₃ : X₃.IsHermitian) (Y₁ Y₂ : Matrix ι ι ℂ) :
    ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ ≤
      ((eigFinset X₁ ×ˢ eigFinset X₂ ×ˢ eigFinset X₃).sup'
        ((eigFinset_nonempty X₁).product
          ((eigFinset_nonempty X₂).product (eigFinset_nonempty X₃)))
        (fun p ↦ ‖β p‖)) * ‖Y₁‖ * ‖Y₂‖ := by
  have hne := (eigFinset_nonempty X₁).product
    ((eigFinset_nonempty X₂).product (eigFinset_nonempty X₃))
  obtain ⟨p₀, hp₀⟩ := hne
  exact gtoi_norm_le_of_isHermitian β hX₁ hX₂ hX₃ Y₁ Y₂
    ((norm_nonneg (β p₀)).trans (Finset.le_sup' (fun p : ℂ × ℂ × ℂ ↦ ‖β p‖) hp₀))
    fun lam₁ h₁ lam₂ h₂ lam₃ h₃ ↦
      Finset.le_sup' (fun p : ℂ × ℂ × ℂ ↦ ‖β p‖)
        (Finset.mem_product.mpr ⟨h₁, Finset.mem_product.mpr ⟨h₂, h₃⟩⟩)

private lemma frobenius_norm_mul5_le (A Y₁ B Y₂ C : Matrix ι ι ℂ) :
    ‖A * Y₁ * B * Y₂ * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖Y₁‖ * ‖Y₂‖ := by
  calc
    ‖A * Y₁ * B * Y₂ * C‖ ≤ ‖A * Y₁ * B * Y₂‖ * ‖C‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖A * Y₁ * B‖ * ‖Y₂‖) * ‖C‖ :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖A * Y₁‖ * ‖B‖) * ‖Y₂‖) * ‖C‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
          (norm_nonneg _)
    _ ≤ (((‖A‖ * ‖Y₁‖) * ‖B‖) * ‖Y₂‖) * ‖C‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖A‖ * ‖B‖ * ‖C‖ * ‖Y₁‖ * ‖Y₂‖ := by ring

/-- General projector- and nilpotent-weighted Theorem 8 upper bound (`eq1: thm: GTOI norm`) for
arbitrary non-Hermitian matrices `X₁, X₂, X₃`. -/
theorem gtoi_norm_le (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) :
    ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ ≤
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset X₃,
        ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp X₃ lam₃)),
          (‖trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃‖ /
            ((q₁.factorial : ℝ) * (q₂.factorial : ℝ) * (q₃.factorial : ℝ))) *
            ‖spectralFactor X₁ lam₁ q₁‖ * ‖spectralFactor X₂ lam₂ q₂‖ *
              ‖spectralFactor X₃ lam₃ q₃‖) * ‖Y₁‖ * ‖Y₂‖ := by
  rw [gtoi_def, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₁ _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₂ _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam₃ _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₃ _ ↦ ?_)
  rw [norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul5_le _ Y₁ _ Y₂ _)
    (by positivity)).trans_eq (by ring)

/-- Unconditional Theorem 8 lower bound (`eq2: thm: GTOI norm`): for any permutation `σ` of `Fin 8`,
`max 0 (‖A_{σ 0}‖ - ∑ i : Fin 7, ‖A_{σ i.succ}‖) ≤ ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖`. -/
theorem gtoi_norm_lower_bound_perm (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ)
    (σ : Equiv.Perm (Fin 8)) :
    max 0 (‖gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ (σ 0)‖ -
        ∑ i : Fin 7, ‖gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ (σ i.succ)‖) ≤
      ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ := by
  rw [gtoi_eq_sum_partsVec β X₁ X₂ X₃ Y₁ Y₂]
  exact converse_triangle_frobenius_norm_perm (gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂) σ

/-- Existence of a norm-decreasing permutation `σ` satisfying Theorem 8 (`eq2: thm: GTOI norm`). -/
theorem exists_gtoi_norm_lower_bound_sorted (β : ℂ × ℂ × ℂ → ℂ)
    (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ) :
    ∃ σ : Equiv.Perm (Fin 8),
      Antitone (fun i ↦ ‖gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ (σ i)‖) ∧
        max 0 (‖gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ (σ 0)‖ -
            ∑ i : Fin 7, ‖gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ (σ i.succ)‖) ≤
          ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ := by
  obtain ⟨σ, hanti⟩ := exists_perm_antitone_norm (gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂)
  exact ⟨σ, hanti, gtoi_norm_lower_bound_perm β X₁ X₂ X₃ Y₁ Y₂ σ⟩

/-- Counterexample showing that Eq. (`eq1: thm: GTOI norm`) of Theorem 8 fails for general
non-Hermitian matrices: taking `X₂ = X₃ = Y₂ = 1`, `X₁ = !![0, 10; 0, 1]`, `Y₁ = !![10, 0; -1, 0]`,
and the entire trivariate polynomial `β (z₁, z₂, z₃) = 1 - 2 * z₁`, all nilpotent parts vanish,
`‖β‖ = 1` on the spectrum, yet `‖Y₁‖ * ‖Y₂‖ < ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖`. -/
theorem counterexample_thm_gtoi_norm_upper :
    ∃ (X₁ X₂ X₃ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) (β : ℂ × ℂ × ℂ → ℂ),
      AnalyticOnNhd ℂ β Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, spectralNilp X₁ lam₁ = 0) ∧
      (∀ lam₂ ∈ eigFinset X₂, spectralNilp X₂ lam₂ = 0) ∧
      (∀ lam₃ ∈ eigFinset X₃, spectralNilp X₃ lam₃ = 0) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
        ‖β (lam₁, lam₂, lam₃)‖ = 1) ∧
      ‖Y₁‖ * ‖Y₂‖ < ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ := by
  let β2 : ℂ × ℂ → ℂ := fun p ↦ 1 - 2 * p.1
  let β3 : ℂ × ℂ × ℂ → ℂ := fun p ↦ 1 - 2 * p.1
  have hβ3 : AnalyticOnNhd ℂ β3 Set.univ := fun _ _ ↦
    analyticAt_const.sub (analyticAt_const.mul analyticAt_fst)
  let Z₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 10], ![0, 1]]
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let W₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![10, 0], ![-1, 0]]
  have heig1 : eigFinset Z₁ = {0, 1} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_insert, Finset.mem_singleton]
    have hdet : (z • I₂ - Z₁).det = z * (z - 1) := by
      simp [Z₁, I₂, Matrix.det_fin_two]
    rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero]
  have heigI : eigFinset I₂ = {1} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_singleton]
    have hdet : (z • I₂ - I₂).det = (z - 1) ^ 2 := by
      simp [I₂, Matrix.det_fin_two]; ring
    rw [hdet, isUnit_iff_ne_zero, not_not, pow_eq_zero_iff (by norm_num), sub_eq_zero]
  have hZ1_sq : Z₁ * (1 - Z₁) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z₁, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have h1Z1 : (Z₁ - 1) * Z₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z₁, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hN1_0 : spectralNilp Z₁ 0 = 0 := by
    have hnsq : (spectralNilp Z₁ 0) ^ 2 = 0 := by
      simpa only [Fintype.card_fin] using
        pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp Z₁ 0)
    have hkill : spectralNilp Z₁ 0 * (1 - Z₁) = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, zero_smul, sub_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc Z₁, (commute_self_spectralProj Z₁ 0).eq, Matrix.mul_assoc, hZ1_sq,
        mul_zero]
    have hP0_mul : Z₁ * spectralProj Z₁ 0 = spectralNilp Z₁ 0 := by
      simpa only [zero_smul, zero_add] using mul_spectralProj_eq Z₁ 0
    have hkill' : spectralNilp Z₁ 0 * (spectralProj Z₁ 0 - spectralNilp Z₁ 0) = 0 := by
      calc spectralNilp Z₁ 0 * (spectralProj Z₁ 0 - spectralNilp Z₁ 0)
          = spectralNilp Z₁ 0 * ((1 - Z₁) * spectralProj Z₁ 0) := by
            rw [sub_mul, one_mul, hP0_mul]
        _ = (spectralNilp Z₁ 0 * (1 - Z₁)) * spectralProj Z₁ 0 := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_sub, spectralNilp_mul_spectralProj Z₁ 0 0, ite_eq_left rfl, ← sq, hnsq,
      sub_zero] at hkill'
    exact hkill'
  have hN1_1 : spectralNilp Z₁ 1 = 0 := by
    have hnsq : (spectralNilp Z₁ 1) ^ 2 = 0 := by
      simpa only [Fintype.card_fin] using
        pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp Z₁ 1)
    have hkill : spectralNilp Z₁ 1 * Z₁ = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, one_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Z₁ - 1),
        ((commute_self_spectralProj Z₁ 1).sub_left (Commute.one_left _)).eq,
        Matrix.mul_assoc, h1Z1, mul_zero]
    have hP1_mul : Z₁ * spectralProj Z₁ 1 = spectralProj Z₁ 1 + spectralNilp Z₁ 1 := by
      simpa only [one_smul] using mul_spectralProj_eq Z₁ 1
    have hkill' : spectralNilp Z₁ 1 * (spectralProj Z₁ 1 + spectralNilp Z₁ 1) = 0 := by
      rw [← hP1_mul, ← Matrix.mul_assoc, hkill, zero_mul]
    rw [mul_add, spectralNilp_mul_spectralProj Z₁ 1 1, ite_eq_left rfl, ← sq, hnsq,
      add_zero] at hkill'
    exact hkill'
  have hNI : ∀ lam, spectralNilp I₂ lam = 0 := fun lam ↦
    spectralNilp_eq_zero_of_isHermitian Matrix.isHermitian_one lam
  have hP1_eq : spectralProj Z₁ 1 = Z₁ := by
    have hX := eq_sum_spectralProj_add_sum_spectralNilp Z₁
    rw [heig1, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), zero_smul, one_smul,
      hN1_0, hN1_1, add_zero, zero_add, add_zero] at hX
    exact hX.symm
  have hP0_eq : spectralProj Z₁ 0 = 1 - Z₁ := by
    have hs := sum_spectralProj Z₁
    rw [heig1, Finset.sum_pair (by norm_num), hP1_eq] at hs
    exact eq_sub_of_add_eq hs
  have hPI_eq : spectralProj I₂ 1 = 1 := by
    have hs := sum_spectralProj I₂
    rwa [heigI, Finset.sum_singleton] at hs
  refine ⟨Z₁, I₂, I₂, W₁, I₂, β3, hβ3, ?_, fun l _ ↦ hNI l, fun l _ ↦ hNI l, ?_, ?_⟩
  · intro l hl
    rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  · intro l₁ hl₁ _ _ _ _
    rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rcases hl₁ with rfl | rfl <;> norm_num [β3]
  · have hcol : gtoi β3 Z₁ I₂ I₂ W₁ I₂ = gdoi β2 Z₁ I₂ (W₁ * I₂) :=
      gtoi_of_indep_snd_eq β2 Z₁ I₂ I₂ W₁ I₂
    have heval : gdoi β2 Z₁ I₂ (W₁ * I₂) = Matrix.of ![![30, 0], ![1, 0]] := by
      rw [mul_one, gdoi_eq_add_parts]
      have h0PN : gdoiPartPN β2 Z₁ I₂ W₁ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ by
          simp [nilpotencyClass_eq_one.mpr (hNI l₂)]
      have h0NP : gdoiPartNP β2 Z₁ I₂ W₁ = 0 :=
        Finset.sum_eq_zero fun l₁ hl₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl₁
          have hn : spectralNilp Z₁ l₁ = 0 := by rcases hl₁ with rfl | rfl <;> assumption
          simp [nilpotencyClass_eq_one.mpr hn]
      have h0NN : gdoiPartNN β2 Z₁ I₂ W₁ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ by
          simp [nilpotencyClass_eq_one.mpr (hNI l₂)]
      rw [h0PN, h0NP, h0NN, add_zero, add_zero, add_zero, gdoiPartPP_def, heig1, heigI,
        Finset.sum_pair (by norm_num), Finset.sum_singleton, Finset.sum_singleton, hPI_eq,
        hP0_eq, hP1_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [β2, Z₁, W₁, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Fin.sum_univ_two] <;> norm_num
    have hW1 : ‖W₁‖ ^ 2 = 101 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [W₁, Complex.normSq_apply]; norm_num
    have hI2 : ‖I₂‖ ^ 2 = 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [I₂, Complex.normSq_apply]; norm_num
    have hgn : ‖gtoi β3 Z₁ I₂ I₂ W₁ I₂‖ ^ 2 = 901 := by
      rw [hcol, heval, Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Complex.normSq_apply]; norm_num
    refine (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, hW1, hI2, hgn]; norm_num

private lemma gtoiPartsVec_succ (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ)
    (k : Fin 7) :
    gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ k.succ =
      match k with
      | 0 => gtoiPart false false true β X₁ X₂ X₃ Y₁ Y₂
      | 1 => gtoiPart false true false β X₁ X₂ X₃ Y₁ Y₂
      | 2 => gtoiPart true false false β X₁ X₂ X₃ Y₁ Y₂
      | 3 => gtoiPart false true true β X₁ X₂ X₃ Y₁ Y₂
      | 4 => gtoiPart true false true β X₁ X₂ X₃ Y₁ Y₂
      | 5 => gtoiPart true true false β X₁ X₂ X₃ Y₁ Y₂
      | 6 => gtoiPart true true true β X₁ X₂ X₃ Y₁ Y₂ := by
  fin_cases k <;> rfl

/-- Counterexample showing that Eq. (`eq3: thm: GTOI norm`) of Theorem 8 fails **even for Hermitian
matrices** `X₁ = X₂ = X₃ = 1`: with the entire constant symbol `β ≡ 1` (so `A₂ = ⋯ = A₈ = 0`) and
orthogonal rank-1 matrices `Y₁ = Matrix.single 0 0 1`, `Y₂ = Matrix.single 1 1 1`, we have
`‖Y₁‖ = ‖Y₂‖ = 1` and `β = 1` everywhere, yet `gtoi β X₁ X₂ X₃ Y₁ Y₂ = Y₁ * Y₂ = 0 < 1 * 1 * 1`. -/
theorem counterexample_thm_gtoi_norm_lower_hermitian :
    ∃ (X₁ X₂ X₃ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) (β : ℂ × ℂ × ℂ → ℂ),
      AnalyticOnNhd ℂ β Set.univ ∧
      X₁.IsHermitian ∧ X₂.IsHermitian ∧ X₃.IsHermitian ∧
      (∀ p, β p = 1) ∧
      (∀ k : Fin 7, gtoiPartsVec β X₁ X₂ X₃ Y₁ Y₂ k.succ = 0) ∧
      ‖gtoi β X₁ X₂ X₃ Y₁ Y₂‖ < 1 * ‖Y₁‖ * ‖Y₂‖ := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Y₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let Y₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let β : ℂ × ℂ × ℂ → ℂ := fun _ ↦ 1
  have hβ : AnalyticOnNhd ℂ β Set.univ := fun _ _ ↦ analyticAt_const
  have hH : I₂.IsHermitian := Matrix.isHermitian_one
  have hpart0 : ∀ s₁ s₂ s₃, (s₁ = true ∨ s₂ = true ∨ s₃ = true) →
      gtoiPart s₁ s₂ s₃ β I₂ I₂ I₂ Y₁ Y₂ = 0 := by
    intro s₁ s₂ s₃ hor
    simp only [gtoiPart]
    refine Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦
      Finset.sum_eq_zero fun l₃ _ ↦ ?_
    have hidx : ∀ l, nilpotencyClass (spectralNilp I₂ l) = 1 := fun l ↦
      nilpotencyClass_spectralNilp_eq_one_of_isHermitian hH l
    rcases hor with rfl | rfl | rfl <;> simp [hidx]
  have hgt0 : gtoi β I₂ I₂ I₂ Y₁ Y₂ = 0 := by
    rw [gtoi_eq_sum_partsVec, Fin.sum_univ_eight]
    dsimp only [gtoiPartsVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hpart0 false false true (Or.inr (Or.inr rfl)),
      hpart0 false true false (Or.inr (Or.inl rfl)),
      hpart0 true false false (Or.inl rfl),
      hpart0 false true true (Or.inr (Or.inl rfl)),
      hpart0 true false true (Or.inl rfl),
      hpart0 true true false (Or.inl rfl),
      hpart0 true true true (Or.inl rfl)]
    simp only [add_zero, gtoiPart, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton,
      trivarPartialDeriv_zero_zero_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      spectralFactor_zero, one_smul, β]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_spectralProj, one_mul, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, Y₂, Matrix.mul_apply, Matrix.single]
  have hY1 : ‖Y₁‖ = 1 := by
    rw [Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Y₁, Matrix.single]
  have hY2 : ‖Y₂‖ = 1 := by
    rw [Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Y₂, Matrix.single]
  refine ⟨I₂, I₂, I₂, Y₁, Y₂, β, hβ, hH, hH, hH, fun _ ↦ rfl, ?_, ?_⟩
  · intro k
    rw [gtoiPartsVec_succ]
    fin_cases k <;> exact hpart0 _ _ _ (by decide)
  · rw [hgt0, norm_zero, hY1, hY2]; norm_num

end GTOINormBounds

end Papers.arxiv_2503_16239

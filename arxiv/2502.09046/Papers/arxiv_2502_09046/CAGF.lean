module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, "Criteria-Aware Graph Filtering: Extremely Fast Yet
Accurate Multi-Criteria Recommendation", arXiv:2502.09046 (v1), https://arxiv.org/abs/2502.09046v1,
published in WWW '25 (DOI 10.1145/3696410.3714799). Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_09046.Metrics
public import Papers.arxiv_2502_09046.SpectralFiltering

import Mathlib.Algebra.Order.Star.Real

/-!
# Criteria-Aware Graph Filtering (CA-GF)

This module formalizes Section 3, Section 4.4, Section 4.6, Appendix B, Appendix D, and
Appendix E.5 of Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, *"Criteria-Aware Graph Filtering:
Extremely Fast Yet Accurate Multi-Criteria Recommendation"* (`arXiv:2502.09046v1`):

1. **Multi-criteria user-expansion graph & adjustment** (Section 3.2):
   `Papers.arxiv_2502_09046.mcExpansionMatrix`,
   `Papers.arxiv_2502_09046.normMCExpansionMatrix`,
   `Papers.arxiv_2502_09046.mcItemSimMatrix`, `Papers.arxiv_2502_09046.hadamardPower`,
   spectral enclosures in `[0, 1]`, and the `C = 0` single-criterion reduction.
2. **Criterion-specific graph filtering & preference-infused aggregation** (Section 3.3,
   Appendix B): `Papers.arxiv_2502_09046.criterionFilterMatrix`,
   `Papers.arxiv_2502_09046.criterionFilteredScores`,
   `Papers.arxiv_2502_09046.userCriterionSumMatrix`, `Papers.arxiv_2502_09046.normPrefMat`
   (repaired left normalization $D_X^{-1} X$), `Papers.arxiv_2502_09046.criterionSimMatrix`,
   `Papers.arxiv_2502_09046.adjCriterionSimMatrix`,
   `Papers.arxiv_2502_09046.criteriaPrefMatrix`, `Papers.arxiv_2502_09046.cagfScores`,
   `Papers.arxiv_2502_09046.cagfAlgorithm`, and connections to `topKRecommendation`,
   `recallAtK`, and `ndcgAtK`.
3. **Interpretability, ablation variants & sparse complexity** (Sections 4.4, 4.6, Appendix D,
   Appendix E.5): `Papers.arxiv_2502_09046.criterionAttribution`,
   `Papers.arxiv_2502_09046.cagfNoMC`, `Papers.arxiv_2502_09046.cagfNoAdjust`,
   `Papers.arxiv_2502_09046.cagfLinearOnly`, `Papers.arxiv_2502_09046.cagfSimpleAgg`,
   `Papers.arxiv_2502_09046.cagfPerCriterionGraph`, and nonzero support identities
   `Papers.arxiv_2502_09046.matrixNnz_mcExpansionMatrix_eq` and
   `Papers.arxiv_2502_09046.matrixNnz_mcUnnormItemCooccur_eq`.
4. **Intended-domain non-vacuity**: concrete multi-criterion recommendation instances on
   `Fin 2 × Fin 3` (`C = 2`).

## Source correspondence

- Section 3.2.1: `mcExpansionMatrix`, `normMCExpansionMatrix`.
- Section 3.2.2: `mcItemSimMatrix`, `hadamardPower`,
  `spectrum_mcItemSimMatrix_subset_Icc`, `spectrum_one_sub_mcItemSimMatrix_subset_Icc`.
- Section 3.3.1: `criterionFilterMatrix`,
  `criterionFilteredScores`, `criterionFilteredScores_row_eq_graphConv`.
- Section 3.3.3: `invDiag`,
  `userCriterionSumMatrix`, `normPrefMat`, `criterionSimMatrix`, `adjCriterionSimMatrix`,
  `criteriaPrefMatrix`, `cagfScores`.
- Appendix B (Algorithm 1): `cagfAlgorithm`,
  `cagfAlgorithm_eq_cagfScores`.
- Section 4.6 (RQ5): `criterionAttribution`, `cagfScores_apply_eq_sum_criterionAttribution`.
- Section 4.4 & Appendix E.5 (RQ3 ablations): `cagfNoMC`, `cagfNoAdjust`, `cagfLinearOnly`,
  `cagfSimpleAgg`, `cagfPerCriterionGraph`, and their collapse lemmas.
- Appendix D: `matrixNnz`, `mcRatingsCount`,
  `matrixNnz_mcExpansionMatrix_eq`, `matrixNnz_mcUnnormItemCooccur_eq`,
  `matrixNnz_mcUnnormUserCooccur_eq`.

## Formalization Notes

- In Eq. (16), $\tilde{X} = X D_X^{-1} X$ with
  $D_X^{-1} = \mathrm{diag}(X\mathbf{1})$ is notationally malformed and ill-typed when
  $|\mathcal{U}| \neq C + 1$; the intended row-stochastic normalization $\tilde{X} = D_X^{-1} X$
  is formalized as `normPrefMat`.
- In Appendix D, $\mathrm{nnz}(P)$ for $P = R_{MC}^{\mathsf{T}} R_{MC}$
  counts ordered item pairs sharing a common criterion-user (`matrixNnz_mcUnnormItemCooccur_eq`),
  whereas user-pair co-occurrences correspond to $R_{MC} R_{MC}^{\mathsf{T}}$.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2502_09046

noncomputable section

section HadamardAndDiag

/-- Diagonal inverse scaling matrix `diag((d v)⁻¹)` with `0⁻¹ = 0`. -/
def invDiag {α : Type*} [DecidableEq α] (d : α → ℝ) : Matrix α α ℝ :=
  Matrix.diagonal fun v ↦ (d v)⁻¹

/-- Definitional expansion of `invDiag`. -/
theorem invDiag_def {α : Type*} [DecidableEq α] (d : α → ℝ) :
    invDiag d = Matrix.diagonal fun v ↦ (d v)⁻¹ :=
  rfl

/-- Diagonal entry of `invDiag`. -/
@[simp, grind =]
theorem invDiag_apply_self {α : Type*} [DecidableEq α] (d : α → ℝ) (v : α) :
    invDiag d v v = (d v)⁻¹ := by
  simp [invDiag_def]

/-- Off-diagonal entries of `invDiag` vanish. -/
@[simp, grind =]
theorem invDiag_apply_of_ne {α : Type*} [DecidableEq α] (d : α → ℝ) {u v : α} (h : u ≠ v) :
    invDiag d u v = 0 := by
  simp [invDiag_def, h]

/-- Symmetry of `invDiag`. -/
theorem isSymm_invDiag {α : Type*} [DecidableEq α] (d : α → ℝ) : (invDiag d).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Guarded elementwise Hadamard power $A^{\circ s}$ (Eq. `\label{adjustment_criterion}`): equals
$(A_{i,j})^s$ when `0 ≤ A i j` and `0 < s`, and `0` otherwise so `0 ^ 0 = 1` fill-in is avoided. -/
def hadamardPower {α β : Type*} (A : Matrix α β ℝ) (s : ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ if 0 ≤ A i j ∧ 0 < s then (A i j) ^ s else 0

/-- Definitional expansion of `hadamardPower`. -/
theorem hadamardPower_def {α β : Type*} (A : Matrix α β ℝ) (s : ℝ) :
    hadamardPower A s = Matrix.of fun i j ↦ if 0 ≤ A i j ∧ 0 < s then (A i j) ^ s else 0 :=
  rfl

/-- Entrywise evaluation of `hadamardPower`. -/
@[simp, grind =]
theorem hadamardPower_apply {α β : Type*} (A : Matrix α β ℝ) (s : ℝ) (i : α) (j : β) :
    hadamardPower A s i j = if 0 ≤ A i j ∧ 0 < s then (A i j) ^ s else 0 :=
  rfl

/-- Entrywise evaluation of `hadamardPower` on nonnegative entries with positive exponent. -/
theorem hadamardPower_apply_of_nonneg {α β : Type*} {A : Matrix α β ℝ} {s : ℝ} {i : α} {j : β}
    (hA : 0 ≤ A i j) (hs : 0 < s) :
    hadamardPower A s i j = (A i j) ^ s := by
  simp [hadamardPower_apply, hA, hs]

/-- Zero entries remain zero under `hadamardPower` for every exponent `s`. -/
theorem hadamardPower_zero_entry {α β : Type*} {A : Matrix α β ℝ} {s : ℝ} {i : α} {j : β}
    (h0 : A i j = 0) :
    hadamardPower A s i j = 0 := by
  rw [hadamardPower_apply, h0]
  split_ifs with h
  · exact Real.zero_rpow h.2.ne'
  · rfl

/-- `hadamardPower A s` is entrywise nonnegative for all `A` and `s`. -/
theorem hadamardPower_nonneg {α β : Type*} (A : Matrix α β ℝ) (s : ℝ) (i : α) (j : β) :
    0 ≤ hadamardPower A s i j := by
  rw [hadamardPower_apply]
  split_ifs with h
  · exact Real.rpow_nonneg h.1 s
  · exact le_rfl

/-- Raising an entrywise nonnegative matrix to power `1` returns itself. -/
theorem hadamardPower_one {α β : Type*} {A : Matrix α β ℝ} (hnn : ∀ i j, 0 ≤ A i j) :
    hadamardPower A 1 = A := by
  ext i j
  rw [hadamardPower_apply_of_nonneg (hnn i j) zero_lt_one, Real.rpow_one]

/-- Symmetry is preserved by `hadamardPower`. -/
theorem isSymm_hadamardPower {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) (s : ℝ) :
    (hadamardPower A s).IsSymm := by
  ext i j
  simp [hadamardPower_apply, hA.apply j i]

/-- Hermitian property is preserved by `hadamardPower` on symmetric real matrices. -/
theorem isHermitian_hadamardPower {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) (s : ℝ) :
    (hadamardPower A s).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_hadamardPower hA s

end HadamardAndDiag

section ExpansionDef

variable {U I : Type*}

/-- Multi-criteria user-expansion rating matrix $R_{\mathrm{MC}} \in \mathbb{R}^{(C+1)|\mathcal{U}|
\times |\mathcal{I}|}$ stacking $R_0, R_1, \dots, R_C$ vertically so
$R_{\mathrm{MC}}^{\mathsf{T}} = R_0^{\mathsf{T}} \parallel \dots \parallel R_C^{\mathsf{T}}$
(Section 3.2.1). -/
def mcExpansionMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) : Matrix (Fin (C + 1) × U) I ℝ :=
  Matrix.of fun cu i ↦ R cu.1 cu.2 i

/-- Definitional expansion of `mcExpansionMatrix`. -/
theorem mcExpansionMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    mcExpansionMatrix R = Matrix.of fun cu i ↦ R cu.1 cu.2 i :=
  rfl

/-- Entrywise evaluation of `mcExpansionMatrix`. -/
@[simp, grind =]
theorem mcExpansionMatrix_apply {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (c : Fin (C + 1)) (u : U) (i : I) :
    mcExpansionMatrix R (c, u) i = R c u i :=
  rfl

end ExpansionDef

section GraphConstruction

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Degree-normalized multi-criteria expansion matrix $\tilde{R}_{\mathrm{MC}} =
D_U^{-1/2} R_{\mathrm{MC}} D_I^{-1/2}$ (Eq. `\label{tild_r_mc}`). -/
def normMCExpansionMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    Matrix (Fin (C + 1) × U) I ℝ :=
  normBipartiteMatrix (mcExpansionMatrix R)

/-- Definitional expansion of `normMCExpansionMatrix`. -/
theorem normMCExpansionMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    normMCExpansionMatrix R = normBipartiteMatrix (mcExpansionMatrix R) :=
  rfl

/-- Normalized multi-criteria item--item similarity graph $\tilde{P}_{\mathrm{MC}} =
\tilde{R}_{\mathrm{MC}}^{\mathsf{T}} \tilde{R}_{\mathrm{MC}}$ (Section 3.2.2). -/
def mcItemSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) : Matrix I I ℝ :=
  itemSimMatrix (mcExpansionMatrix R)

/-- Definitional expansion of `mcItemSimMatrix`. -/
theorem mcItemSimMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    mcItemSimMatrix R = itemSimMatrix (mcExpansionMatrix R) :=
  rfl

/-- Symmetry of `mcItemSimMatrix`. -/
theorem isSymm_mcItemSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    (mcItemSimMatrix R).IsSymm := by
  rw [mcItemSimMatrix_def]
  exact isSymm_itemSimMatrix (mcExpansionMatrix R)

/-- Hermitian property of `mcItemSimMatrix`. -/
theorem isHermitian_mcItemSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    (mcItemSimMatrix R).IsHermitian := by
  rw [mcItemSimMatrix_def]
  exact isHermitian_itemSimMatrix (mcExpansionMatrix R)

/-- Positive semidefiniteness of `mcItemSimMatrix`. -/
theorem posSemidef_mcItemSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    (mcItemSimMatrix R).PosSemidef := by
  rw [mcItemSimMatrix_def]
  exact posSemidef_itemSimMatrix (mcExpansionMatrix R)

/-- Entrywise nonnegativity of `mcItemSimMatrix` when all ratings are nonnegative. -/
theorem mcItemSimMatrix_nonneg {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (i j : I) :
    0 ≤ mcItemSimMatrix R i j := by
  rw [mcItemSimMatrix_def]
  exact itemSimMatrix_nonneg (R := mcExpansionMatrix R) (fun cu k ↦ hR cu.1 cu.2 k) i j

/-- Spectral containment `spectrum ℝ (mcItemSimMatrix R) ⊆ [0, 1]` for nonnegative ratings. -/
theorem spectrum_mcItemSimMatrix_subset_Icc {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) :
    spectrum ℝ (mcItemSimMatrix R) ⊆ Set.Icc 0 1 := by
  rw [mcItemSimMatrix_def]
  exact spectrum_itemSimMatrix_subset_Icc (R := mcExpansionMatrix R) fun cu i ↦ hR cu.1 cu.2 i

/-- Spectral containment `spectrum ℝ (1 - mcItemSimMatrix R) ⊆ [0, 1]` for nonnegative ratings. -/
theorem spectrum_one_sub_mcItemSimMatrix_subset_Icc {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) :
    spectrum ℝ (1 - mcItemSimMatrix R) ⊆ Set.Icc 0 1 := by
  rw [mcItemSimMatrix_def]
  exact spectrum_one_sub_itemSimMatrix_subset_Icc (R := mcExpansionMatrix R) fun cu i ↦
    hR cu.1 cu.2 i

/-- When there is only a single criterion (`C = 0`), `mcItemSimMatrix R` reduces exactly to
`itemSimMatrix (R 0)`. -/
theorem mcItemSimMatrix_zero_eq_itemSimMatrix (R : Fin 1 → Matrix U I ℝ) :
    mcItemSimMatrix R = itemSimMatrix (R 0) := by
  have hrow : ∀ u : U, (mcExpansionMatrix R *ᵥ 1) (0, u) = (R 0 *ᵥ 1) u := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, mcExpansionMatrix_apply]
  have hcol : ∀ i : I, (1 ᵥ* mcExpansionMatrix R) i = (1 ᵥ* R 0) i := fun i ↦ by
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Fintype.sum_prod_type,
      mcExpansionMatrix_apply]
    rw [Fin.sum_univ_one]
  ext i j
  rw [mcItemSimMatrix_def, itemSimMatrix_def, itemSimMatrix_def, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Matrix.transpose_apply, normBipartiteMatrix_apply, mcExpansionMatrix_apply,
    hrow u, hcol i, hcol j]

private lemma itemSimMatrix_mulVec_sqrt_colSum {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) :
    itemSimMatrix R *ᵥ (fun i ↦ Real.sqrt ((1 ᵥ* R) i)) =
      fun i ↦ Real.sqrt ((1 ᵥ* R) i) := by
  let v : I → ℝ := fun i ↦ Real.sqrt ((1 ᵥ* R) i)
  have hstep1 :
      normBipartiteMatrix R *ᵥ v = fun u ↦ Real.sqrt ((R *ᵥ 1) u) := by
    ext u
    rw [Matrix.mulVec, dotProduct]
    have hsum :
        ∑ i : I, normBipartiteMatrix R u i * v i =
          (Real.sqrt ((R *ᵥ 1) u))⁻¹ * ∑ i : I, R u i := by
      calc
        ∑ i : I, normBipartiteMatrix R u i * v i
            = ∑ i : I, (Real.sqrt ((R *ᵥ 1) u))⁻¹ *
                (R u i * ((Real.sqrt ((1 ᵥ* R) i))⁻¹ * Real.sqrt ((1 ᵥ* R) i))) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [normBipartiteMatrix_apply]
                  ring
        _ = ∑ i : I, (Real.sqrt ((R *ᵥ 1) u))⁻¹ * R u i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases h0 : (1 ᵥ* R) i = 0
              · have hsum0 : ∑ v' : U, R v' i = 0 := by
                  simpa [Matrix.vecMul, dotProduct] using h0
                have hRui : R u i = 0 := le_antisymm
                  ((Finset.single_le_sum (fun v' _ ↦ hR v' i) (Finset.mem_univ u)).trans_eq
                    hsum0)
                  (hR u i)
                simp [hRui]
              · have hd_nn : 0 ≤ (1 ᵥ* R) i := by
                  simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
                  exact Finset.sum_nonneg fun v' _ ↦ hR v' i
                have hs_ne : Real.sqrt ((1 ᵥ* R) i) ≠ 0 :=
                  (Real.sqrt_pos.mpr (lt_of_le_of_ne hd_nn (Ne.symm h0))).ne'
                rw [inv_mul_cancel₀ hs_ne, mul_one]
        _ = (Real.sqrt ((R *ᵥ 1) u))⁻¹ * ∑ i : I, R u i := (Finset.mul_sum _ _ _).symm
    rw [hsum]
    have hdU : ∑ i : I, R u i = (R *ᵥ 1) u := by simp [Matrix.mulVec, dotProduct]
    have hdU_nn : 0 ≤ (R *ᵥ 1) u := by
      rw [← hdU]
      exact Finset.sum_nonneg fun i _ ↦ hR u i
    rw [hdU]
    by_cases h0 : (R *ᵥ 1) u = 0
    · simp [h0]
    · have hs_pos : 0 < Real.sqrt ((R *ᵥ 1) u) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne hdU_nn (Ne.symm h0))
      calc
        (Real.sqrt ((R *ᵥ 1) u))⁻¹ * (R *ᵥ 1) u
            = (Real.sqrt ((R *ᵥ 1) u))⁻¹ *
                (Real.sqrt ((R *ᵥ 1) u) * Real.sqrt ((R *ᵥ 1) u)) := by
                  rw [Real.mul_self_sqrt hdU_nn]
        _ = Real.sqrt ((R *ᵥ 1) u) := by
              rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
  rw [itemSimMatrix_def, ← Matrix.mulVec_mulVec, hstep1]
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hsum2 :
      ∑ u : U, (normBipartiteMatrix R)ᵀ i u * Real.sqrt ((R *ᵥ 1) u) =
        (Real.sqrt ((1 ᵥ* R) i))⁻¹ * ∑ u : U, R u i := by
    calc
      ∑ u : U, (normBipartiteMatrix R)ᵀ i u * Real.sqrt ((R *ᵥ 1) u)
          = ∑ u : U, (Real.sqrt ((1 ᵥ* R) i))⁻¹ *
              (R u i * ((Real.sqrt ((R *ᵥ 1) u))⁻¹ * Real.sqrt ((R *ᵥ 1) u))) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Matrix.transpose_apply, normBipartiteMatrix_apply]
                ring
      _ = ∑ u : U, (Real.sqrt ((1 ᵥ* R) i))⁻¹ * R u i := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases h0 : (R *ᵥ 1) u = 0
            · have hsum0 : ∑ i' : I, R u i' = 0 := by
                simpa [Matrix.mulVec, dotProduct] using h0
              have hRui : R u i = 0 := le_antisymm
                ((Finset.single_le_sum (fun i' _ ↦ hR u i') (Finset.mem_univ i)).trans_eq hsum0)
                (hR u i)
              simp [hRui]
            · have hd_nn : 0 ≤ (R *ᵥ 1) u := by
                simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
                exact Finset.sum_nonneg fun i' _ ↦ hR u i'
              have hs_ne : Real.sqrt ((R *ᵥ 1) u) ≠ 0 :=
                (Real.sqrt_pos.mpr (lt_of_le_of_ne hd_nn (Ne.symm h0))).ne'
              rw [inv_mul_cancel₀ hs_ne, mul_one]
      _ = (Real.sqrt ((1 ᵥ* R) i))⁻¹ * ∑ u : U, R u i := (Finset.mul_sum _ _ _).symm
  rw [hsum2]
  have hdI : ∑ u : U, R u i = (1 ᵥ* R) i := by simp [Matrix.vecMul, dotProduct]
  have hdI_nn : 0 ≤ (1 ᵥ* R) i := by
    rw [← hdI]
    exact Finset.sum_nonneg fun u _ ↦ hR u i
  rw [hdI]
  by_cases h0 : (1 ᵥ* R) i = 0
  · simp [h0]
  · have hs_pos : 0 < Real.sqrt ((1 ᵥ* R) i) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hdI_nn (Ne.symm h0))
    calc
      (Real.sqrt ((1 ᵥ* R) i))⁻¹ * (1 ᵥ* R) i
          = (Real.sqrt ((1 ᵥ* R) i))⁻¹ *
              (Real.sqrt ((1 ᵥ* R) i) * Real.sqrt ((1 ᵥ* R) i)) := by
                rw [Real.mul_self_sqrt hdI_nn]
      _ = Real.sqrt ((1 ᵥ* R) i) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]

/-- Whenever `R` is nonnegative and has at least one strictly positive entry, `0` is an
eigenvalue of `1 - itemSimMatrix R` (witnessed by `(√((1 ᵥ* R) i))_i`). -/
theorem zero_mem_spectrum_one_sub_itemSimMatrix {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (hpos : ∃ u i, 0 < R u i) :
    (0 : ℝ) ∈ spectrum ℝ (1 - itemSimMatrix R) := by
  let v : I → ℝ := fun i ↦ Real.sqrt ((1 ᵥ* R) i)
  obtain ⟨u₀, i₀, hRpos⟩ := hpos
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hvi₀ : v i₀ = 0 := congrFun hv0 i₀
    have hcol_pos : 0 < (1 ᵥ* R) i₀ := by
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
      exact lt_of_lt_of_le hRpos
        (Finset.single_le_sum (fun u _ ↦ hR u i₀) (Finset.mem_univ u₀))
    exact (Real.sqrt_pos.mpr hcol_pos).ne' hvi₀
  have heig : (1 - itemSimMatrix R) *ᵥ v = (0 : ℝ) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, itemSimMatrix_mulVec_sqrt_colSum hR, sub_self,
      zero_smul]
  apply spectrum.of_algebraMap_mem ℝ
  rw [← Matrix.spectrum_toLpLin 2]
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by
    simpa [x] using congrArg (fun y : EuclideanSpace ℝ I ↦ y i) h0)
  have hx_eig : Matrix.toEuclideanLin (1 - itemSimMatrix R) x = (0 : ℝ) • x := by
    apply PiLp.ext
    intro i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at heig
    have hi := congrFun heig i
    simpa [x, Matrix.toLpLin_apply] using hi
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hx_eig, hx_ne⟩ |>.mem_spectrum

/-- Consequently, the smallest ascending eigenvalue of `1 - itemSimMatrix R` is `0` whenever `R`
is nonnegative with a positive entry. -/
theorem ascEigenvalue_zero_one_sub_itemSimMatrix {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (hpos : ∃ u i, 0 < R u i) [Nonempty I] :
    ascEigenvalue (isHermitian_one_sub (isSymm_itemSimMatrix R)) ⟨0, Fintype.card_pos⟩ = 0 := by
  let hL := isHermitian_one_sub (isSymm_itemSimMatrix R)
  have h0_mem : (0 : ℝ) ∈ Set.range (ascEigenvalue hL) := by
    rw [range_ascEigenvalue_eq_spectrum]
    exact zero_mem_spectrum_one_sub_itemSimMatrix hR hpos
  obtain ⟨k, hk⟩ := h0_mem
  have hge0 : 0 ≤ ascEigenvalue hL ⟨0, Fintype.card_pos⟩ :=
    (spectrum_one_sub_itemSimMatrix_subset_Icc hR (ascEigenvalue_mem_spectrum hL _)).1
  have hle0 : ascEigenvalue hL ⟨0, Fintype.card_pos⟩ ≤ 0 := by
    have h0k : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card I)) ≤ k := Fin.zero_le k
    exact (ascEigenvalue_mono hL h0k).trans_eq hk
  exact le_antisymm hle0 hge0

end GraphConstruction

section CriterionFiltering

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Adjusted similarity matrix $\bar{P}_{f_c} = \tilde{P}_{\mathrm{MC}}^{\circ s_{f_c}}$ for
criterion $c$ (Section 3.2.2, Eq. `\label{adjustment_criterion}`). -/
def criterionAdjItemSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (c : Fin (C + 1)) :
    Matrix I I ℝ :=
  hadamardPower (mcItemSimMatrix R) (sFilter (filterOf c))

/-- Definitional expansion of `criterionAdjItemSimMatrix`. -/
theorem criterionAdjItemSimMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (c : Fin (C + 1)) :
    criterionAdjItemSimMatrix R filterOf sFilter c =
      hadamardPower (mcItemSimMatrix R) (sFilter (filterOf c)) :=
  rfl

/-- Criterion-specific polynomial graph filter $f(\bar{P}_f, c)$ (Section 3.3.1–3.3.2). -/
def criterionFilterMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (c : Fin (C + 1)) :
    Matrix I I ℝ :=
  applyFilterKind (filterOf c) (criterionAdjItemSimMatrix R filterOf sFilter c)

/-- Definitional expansion of `criterionFilterMatrix`. -/
theorem criterionFilterMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (c : Fin (C + 1)) :
    criterionFilterMatrix R filterOf sFilter c =
      applyFilterKind (filterOf c) (criterionAdjItemSimMatrix R filterOf sFilter c) :=
  rfl

/-- Symmetry of `criterionFilterMatrix`. -/
theorem isSymm_criterionFilterMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (c : Fin (C + 1)) :
    (criterionFilterMatrix R filterOf sFilter c).IsSymm := by
  rw [criterionFilterMatrix_def]
  exact isSymm_applyFilterKind (filterOf c)
    (isSymm_hadamardPower (isSymm_mcItemSimMatrix R) _)

/-- Filtered criterion score matrix with rows $\mathbf{s}_{u,c} = \mathbf{r}_{u,c} f(\bar{P}_f, c)$
(Eq. `\label{criteria-aware graph filtering}`). -/
def criterionFilteredScores {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (c : Fin (C + 1)) :
    Matrix U I ℝ :=
  R c * criterionFilterMatrix R filterOf sFilter c

/-- Definitional expansion of `criterionFilteredScores`. -/
theorem criterionFilteredScores_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (c : Fin (C + 1)) :
    criterionFilteredScores R filterOf sFilter c =
      R c * criterionFilterMatrix R filterOf sFilter c :=
  rfl

/-- Row evaluation matching Eq. `\label{criteria-aware graph filtering}`:
$\mathbf{s}_{u,c} = \mathbf{r}_{u,c} f(\bar{P}_f, c)$. -/
@[simp, grind =]
theorem criterionFilteredScores_row {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ)
    (c : Fin (C + 1)) (u : U) :
    criterionFilteredScores R filterOf sFilter c u =
      (R c u) ᵥ* criterionFilterMatrix R filterOf sFilter c := by
  ext i
  simp [criterionFilteredScores_def, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Spectral graph-convolution characterization of `criterionFilteredScores`: each user row equals
`graphConv (graphFilter hL (filterResponse (filterOf c))) (R c u)`. -/
theorem criterionFilteredScores_row_eq_graphConv {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ)
    (c : Fin (C + 1)) (u : U) :
    criterionFilteredScores R filterOf sFilter c u =
      graphConv
        (graphFilter
          (isHermitian_one_sub
            (isSymm_hadamardPower (isSymm_mcItemSimMatrix R) (sFilter (filterOf c))))
          (filterResponse (filterOf c)))
        (R c u) := by
  let hL := isHermitian_one_sub
    (isSymm_hadamardPower (isSymm_mcItemSimMatrix R) (sFilter (filterOf c)))
  rw [criterionFilteredScores_row, criterionFilterMatrix_def, criterionAdjItemSimMatrix_def,
    applyFilterKind_eq_graphFilter (filterOf c) hL, vecMul_graphFilter_eq_graphConv hL]

end CriterionFiltering

section UserCriterionSum

variable {U I : Type*} [Fintype I]

/-- User--criterion sum matrix $X = (R_0 \mathbf{1}) \parallel \dots \parallel (R_C \mathbf{1})
\in \mathbb{R}^{|\mathcal{U}| \times (C + 1)}$ (Section 3.3.3, Eq. `\label{pref_mat}`). -/
def userCriterionSumMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    Matrix U (Fin (C + 1)) ℝ :=
  Matrix.of fun u c ↦ (R c *ᵥ 1) u

/-- Definitional expansion of `userCriterionSumMatrix`. -/
theorem userCriterionSumMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    userCriterionSumMatrix R = Matrix.of fun u c ↦ (R c *ᵥ 1) u :=
  rfl

/-- Entrywise evaluation of `userCriterionSumMatrix`. -/
@[simp, grind =]
theorem userCriterionSumMatrix_apply {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (u : U) (c : Fin (C + 1)) :
    userCriterionSumMatrix R u c = ∑ i : I, R c u i := by
  simp [userCriterionSumMatrix_def, Matrix.mulVec, dotProduct]

/-- `userCriterionSumMatrix` is entrywise nonnegative when all ratings are nonnegative. -/
theorem userCriterionSumMatrix_nonneg {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (u : U) (c : Fin (C + 1)) :
    0 ≤ userCriterionSumMatrix R u c := by
  rw [userCriterionSumMatrix_apply]
  exact Finset.sum_nonneg fun i _ ↦ hR c u i

end UserCriterionSum

section CriteriaPreferences

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U]

/-- Row-normalized criterion preference matrix $\tilde{X} = D_X^{-1} X$ where
$D_X = \mathrm{diag}(X \mathbf{1})$ (repaired Eq. `\label{pref_mat}`). -/
def normPrefMat {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) : Matrix U (Fin (C + 1)) ℝ :=
  invDiag (userCriterionSumMatrix R *ᵥ 1) * userCriterionSumMatrix R

/-- Definitional expansion of `normPrefMat`. -/
theorem normPrefMat_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    normPrefMat R = invDiag (userCriterionSumMatrix R *ᵥ 1) * userCriterionSumMatrix R :=
  rfl

/-- Entrywise evaluation of `normPrefMat`. -/
@[simp, grind =]
theorem normPrefMat_apply {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (u : U) (c : Fin (C + 1)) :
    normPrefMat R u c =
      ((userCriterionSumMatrix R *ᵥ 1) u)⁻¹ * userCriterionSumMatrix R u c := by
  simp [normPrefMat_def, invDiag_def, Matrix.diagonal_mul]

/-- `normPrefMat` is entrywise nonnegative when all ratings are nonnegative. -/
theorem normPrefMat_nonneg {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (u : U) (c : Fin (C + 1)) :
    0 ≤ normPrefMat R u c := by
  rw [normPrefMat_apply]
  have hrow : 0 ≤ (userCriterionSumMatrix R *ᵥ 1) u := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun c' _ ↦ userCriterionSumMatrix_nonneg hR u c'
  exact mul_nonneg (inv_nonneg.mpr hrow) (userCriterionSumMatrix_nonneg hR u c)

/-- Active user rows of `normPrefMat` sum to `1`. -/
theorem normPrefMat_row_sum_eq_one {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) {u : U}
    (hu : (userCriterionSumMatrix R *ᵥ 1) u ≠ 0) :
    ∑ c : Fin (C + 1), normPrefMat R u c = 1 := by
  simp only [normPrefMat_apply, ← Finset.mul_sum]
  have hsum : ∑ c : Fin (C + 1), userCriterionSumMatrix R u c =
      (userCriterionSumMatrix R *ᵥ 1) u := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsum, inv_mul_cancel₀ hu]

/-- Criterion--criterion similarity graph $T = \tilde{X}^{\mathsf{T}} \tilde{X} \in
\mathbb{R}^{(C + 1) \times (C + 1)}$ (Eq. `\label{pref_mat}`). -/
def criterionSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    Matrix (Fin (C + 1)) (Fin (C + 1)) ℝ :=
  (normPrefMat R)ᵀ * normPrefMat R

/-- Definitional expansion of `criterionSimMatrix`. -/
theorem criterionSimMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    criterionSimMatrix R = (normPrefMat R)ᵀ * normPrefMat R :=
  rfl

/-- Symmetry of `criterionSimMatrix`. -/
theorem isSymm_criterionSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    (criterionSimMatrix R).IsSymm := by
  rw [criterionSimMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `criterionSimMatrix`. -/
theorem posSemidef_criterionSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    (criterionSimMatrix R).PosSemidef := by
  rw [criterionSimMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (normPrefMat R)

/-- Entrywise nonnegativity of `criterionSimMatrix` when ratings are nonnegative. -/
theorem criterionSimMatrix_nonneg {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (c₁ c₂ : Fin (C + 1)) :
    0 ≤ criterionSimMatrix R c₁ c₂ := by
  rw [criterionSimMatrix_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun u _ ↦
    mul_nonneg (normPrefMat_nonneg hR u c₁) (normPrefMat_nonneg hR u c₂)

/-- Adjusted criterion--criterion similarity graph $\bar{T} = T^{\circ s}$
(Eq. `\label{pref_mat}`, Appendix E.3 `\label{app:hyper_cagf}`). -/
def adjCriterionSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) (sPref : ℝ) :
    Matrix (Fin (C + 1)) (Fin (C + 1)) ℝ :=
  hadamardPower (criterionSimMatrix R) sPref

/-- Definitional expansion of `adjCriterionSimMatrix`. -/
theorem adjCriterionSimMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) (sPref : ℝ) :
    adjCriterionSimMatrix R sPref = hadamardPower (criterionSimMatrix R) sPref :=
  rfl

/-- Symmetry of `adjCriterionSimMatrix`. -/
theorem isSymm_adjCriterionSimMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) (sPref : ℝ) :
    (adjCriterionSimMatrix R sPref).IsSymm :=
  isSymm_hadamardPower (isSymm_criterionSimMatrix R) sPref

/-- Criteria preference matrix $\hat{C} = \tilde{X} \bar{T} \in
\mathbb{R}^{|\mathcal{U}| \times (C + 1)}$ (Eq. `\label{pref_mat}`). -/
def criteriaPrefMatrix {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) (sPref : ℝ) :
    Matrix U (Fin (C + 1)) ℝ :=
  normPrefMat R * adjCriterionSimMatrix R sPref

/-- Definitional expansion of `criteriaPrefMatrix`. -/
theorem criteriaPrefMatrix_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) (sPref : ℝ) :
    criteriaPrefMatrix R sPref = normPrefMat R * adjCriterionSimMatrix R sPref :=
  rfl

/-- Entrywise nonnegativity of `criteriaPrefMatrix` when ratings are nonnegative. -/
theorem criteriaPrefMatrix_nonneg {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (sPref : ℝ) (u : U) (c : Fin (C + 1)) :
    0 ≤ criteriaPrefMatrix R sPref u c := by
  rw [criteriaPrefMatrix_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun c' _ ↦
    mul_nonneg (normPrefMat_nonneg hR u c') (hadamardPower_nonneg _ sPref c' c)

end CriteriaPreferences

section CAGFScoresAndAlgorithm

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- End-to-end `CA-GF` predicted rating matrix $\mathbf{s}_u = \frac{1}{C + 1} \sum_{c=0}^C
\hat{C}_{u,c} \mathbf{s}_{u,c}$ (Eq. `\label{cri_pref_agg}`). -/
def cagfScores {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    Matrix U I ℝ :=
  ((C + 1 : ℝ)⁻¹) • Matrix.of fun u i ↦
    ∑ c : Fin (C + 1),
      criteriaPrefMatrix R sPref u c * criterionFilteredScores R filterOf sFilter c u i

/-- Definitional expansion of `cagfScores`. -/
theorem cagfScores_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    cagfScores R filterOf sFilter sPref =
      ((C + 1 : ℝ)⁻¹) • Matrix.of fun u i ↦
        ∑ c : Fin (C + 1),
          criteriaPrefMatrix R sPref u c * criterionFilteredScores R filterOf sFilter c u i :=
  rfl

/-- Entrywise evaluation of `cagfScores`. -/
@[simp, grind =]
theorem cagfScores_apply {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ)
    (u : U) (i : I) :
    cagfScores R filterOf sFilter sPref u i =
      ((C + 1 : ℝ)⁻¹) * ∑ c : Fin (C + 1),
        criteriaPrefMatrix R sPref u c * criterionFilteredScores R filterOf sFilter c u i :=
  rfl

/-- User-row vector evaluation of `cagfScores` matching Eq. `\label{cri_pref_agg}`. -/
theorem cagfScores_row {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) (u : U) :
    cagfScores R filterOf sFilter sPref u =
      ((C + 1 : ℝ)⁻¹) • ∑ c : Fin (C + 1),
        criteriaPrefMatrix R sPref u c • criterionFilteredScores R filterOf sFilter c u := by
  ext i
  simp [cagfScores_apply, Finset.sum_apply]

/-- Staged Algorithm 1 computing $\tilde{R}_{\mathrm{MC}}$,
$\tilde{P}_{\mathrm{MC}}$, $\bar{P}_f$, $\hat{C}$, $\mathbf{s}_{u,c}$, and $\mathbf{s}_u$. -/
def cagfAlgorithm {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    Matrix U I ℝ :=
  let rNorm := normMCExpansionMatrix R
  let pTilde := rNormᵀ * rNorm
  let pBar : FilterKind → Matrix I I ℝ := fun f ↦ hadamardPower pTilde (sFilter f)
  let cHat := criteriaPrefMatrix R sPref
  Matrix.of fun u i ↦
    ((C + 1 : ℝ)⁻¹) * ∑ c : Fin (C + 1),
      cHat u c * (R c * applyFilterKind (filterOf c) (pBar (filterOf c))) u i

/-- Definitional equivalence between Algorithm 1 (`cagfAlgorithm`) and `cagfScores`. -/
theorem cagfAlgorithm_eq_cagfScores {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    cagfAlgorithm R filterOf sFilter sPref = cagfScores R filterOf sFilter sPref := by
  ext u i
  simp only [cagfAlgorithm, Matrix.of_apply, cagfScores_apply, mul_eq_mul_left_iff]
  left
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [criterionFilteredScores_def, criterionFilterMatrix_def, criterionAdjItemSimMatrix_def,
    mcItemSimMatrix_def, itemSimMatrix_def, normMCExpansionMatrix_def]

/-- Top-$K$ recommendation list induced by `CA-GF` scores for user `u`. -/
def cagfTopKRecommendation {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ)
    (interacted : Finset I) (u : U) (K : ℕ) : Finset I :=
  topKRecommendation interacted (cagfScores R filterOf sFilter sPref u) K

/-- Optimality specification of `cagfTopKRecommendation` (Definition 1). -/
theorem cagfTopKRecommendation_spec {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ)
    (interacted : Finset I) (u : U) (K : ℕ) :
    IsTopKRecommendation interacted (cagfScores R filterOf sFilter sPref u) K
      (cagfTopKRecommendation R filterOf sFilter sPref interacted u K) :=
  topKRecommendation_spec interacted (cagfScores R filterOf sFilter sPref u) K

end CAGFScoresAndAlgorithm

section RankingMetricBounds

variable {I : Type*} [DecidableEq I]

/-- `Recall@K` evaluation of a `CA-GF` recommendation list lies in `[0, 1]`. -/
theorem cagfRecallAtK_mem_Icc (rec : List I) (pos : Finset I) (K : ℕ) :
    recallAtK rec pos K ∈ Set.Icc 0 1 :=
  ⟨recallAtK_nonneg rec pos K, recallAtK_le_one rec pos K⟩

/-- `NDCG@K` evaluation of a duplicate-free `CA-GF` recommendation list lies in `[0, 1]`. -/
theorem cagfNdcgAtK_mem_Icc {rec : List I} (hnodup : rec.Nodup) (pos : Finset I) (K : ℕ) :
    ndcgAtK rec pos K ∈ Set.Icc 0 1 :=
  ⟨ndcgAtK_nonneg rec pos K, ndcgAtK_le_one hnodup pos K⟩

end RankingMetricBounds

section InterpretabilityAndAblations

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- RQ5 attribution map $\hat{C}_{u,c} \mathbf{s}_{u,c}$ measuring the contribution of criterion
$c$ to user $u$'s predicted scores (Section 4.6). -/
def criterionAttribution {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ)
    (c : Fin (C + 1)) (u : U) : I → ℝ :=
  fun i ↦ criteriaPrefMatrix R sPref u c * criterionFilteredScores R filterOf sFilter c u i

/-- Definitional expansion of `criterionAttribution`. -/
theorem criterionAttribution_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ)
    (c : Fin (C + 1)) (u : U) :
    criterionAttribution R filterOf sFilter sPref c u =
      fun i ↦ criteriaPrefMatrix R sPref u c * criterionFilteredScores R filterOf sFilter c u i :=
  rfl

/-- Exact reconstruction of `cagfScores` from the criterion attribution map. -/
theorem cagfScores_apply_eq_sum_criterionAttribution {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ)
    (u : U) (i : I) :
    cagfScores R filterOf sFilter sPref u i =
      ((C + 1 : ℝ)⁻¹) *
        ∑ c : Fin (C + 1), criterionAttribution R filterOf sFilter sPref c u i :=
  rfl

private lemma applyFilterKind_nonneg_of_ne_outward {P : Matrix I I ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {kind : FilterKind} (hk : kind ≠ .outward) (i j : I) :
    0 ≤ applyFilterKind kind P i j := by
  cases kind with
  | linear =>
    rw [applyFilterKind_linear, linearFilter_def]
    exact hP i j
  | inward =>
    rw [applyFilterKind_inward, inwardFilter_def, sq, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP i k) (hP k j)
  | outward => exact absurd rfl hk

/-- Nonnegativity of `criterionAttribution` when ratings are nonnegative and
`filterOf c ≠ .outward`. -/
theorem criterionAttribution_nonneg_of_ne_outward {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (filterOf : Fin (C + 1) → FilterKind)
    (sFilter : FilterKind → ℝ) (sPref : ℝ) {c : Fin (C + 1)} (hc : filterOf c ≠ .outward)
    (u : U) (i : I) :
    0 ≤ criterionAttribution R filterOf sFilter sPref c u i := by
  rw [criterionAttribution_def]
  refine mul_nonneg (criteriaPrefMatrix_nonneg hR sPref u c) ?_
  rw [criterionFilteredScores_def, Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hR c u j) ?_
  rw [criterionFilterMatrix_def, criterionAdjItemSimMatrix_def]
  exact applyFilterKind_nonneg_of_ne_outward (fun a b ↦ hadamardPower_nonneg _ _ a b) hc j i

/-- Ablation variant `CA-GF-m` (Section 4.4, Table 4): replaces `mcItemSimMatrix R` with the
single-criterion item--item similarity graph `itemSimMatrix (R 0)`. -/
def cagfNoMC {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    Matrix U I ℝ :=
  ((C + 1 : ℝ)⁻¹) • Matrix.of fun u i ↦
    ∑ c : Fin (C + 1),
      criteriaPrefMatrix R sPref u c *
        (R c * applyFilterKind (filterOf c)
          (hadamardPower (itemSimMatrix (R 0)) (sFilter (filterOf c)))) u i

/-- Ablation variant `CA-GF-s` (Section 4.4): disables power adjustment by setting `sFilter = 1`
and `sPref = 1`. -/
def cagfNoAdjust {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) : Matrix U I ℝ :=
  cagfScores R filterOf (fun _ ↦ 1) 1

/-- Ablation variant `CA-GF-f` (Section 4.4): uses the linear filter for every criterion. -/
def cagfLinearOnly {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (sFilter : FilterKind → ℝ) (sPref : ℝ) : Matrix U I ℝ :=
  cagfScores R (fun _ ↦ .linear) sFilter sPref

/-- Ablation variant `CA-GF-p` (Section 4.4): replaces criteria preference weights with uniform
averaging $\frac{1}{C + 1} \sum_{c=0}^C \mathbf{s}_{u,c}$. -/
def cagfSimpleAgg {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) : Matrix U I ℝ :=
  ((C + 1 : ℝ)⁻¹) • ∑ c : Fin (C + 1), criterionFilteredScores R filterOf sFilter c

/-- Ablation variant `CA-GF_MC` (Appendix E.5, Table 6): constructs an individual item--item
similarity graph `itemSimMatrix (R c)` per criterion. -/
def cagfPerCriterionGraph {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ)
    (filterOf : Fin (C + 1) → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    Matrix U I ℝ :=
  ((C + 1 : ℝ)⁻¹) • Matrix.of fun u i ↦
    ∑ c : Fin (C + 1),
      criteriaPrefMatrix R sPref u c *
        (R c * applyFilterKind (filterOf c)
          (hadamardPower (itemSimMatrix (R c)) (sFilter (filterOf c)))) u i

/-- `cagfNoMC` coincides with `cagfScores` when `C = 0`. -/
theorem cagfNoMC_eq_cagfScores_of_zero (R : Fin 1 → Matrix U I ℝ)
    (filterOf : Fin 1 → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    cagfNoMC R filterOf sFilter sPref = cagfScores R filterOf sFilter sPref := by
  ext u i
  simp only [cagfNoMC, cagfScores_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [criterionFilteredScores_def, criterionFilterMatrix_def, criterionAdjItemSimMatrix_def,
    mcItemSimMatrix_zero_eq_itemSimMatrix]

/-- `cagfPerCriterionGraph` coincides with `cagfScores` when `C = 0`. -/
theorem cagfPerCriterionGraph_eq_cagfScores_of_zero (R : Fin 1 → Matrix U I ℝ)
    (filterOf : Fin 1 → FilterKind) (sFilter : FilterKind → ℝ) (sPref : ℝ) :
    cagfPerCriterionGraph R filterOf sFilter sPref = cagfScores R filterOf sFilter sPref := by
  ext u i
  simp only [cagfPerCriterionGraph, cagfScores_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc0 : c = 0 := Fin.eq_zero c
  rw [criterionFilteredScores_def, criterionFilterMatrix_def, criterionAdjItemSimMatrix_def,
    mcItemSimMatrix_zero_eq_itemSimMatrix, hc0]

/-- Without adjustment (`sFilter = 1`), the graph filter in `cagfNoAdjust` equals the spectral
graph filter on `1 - mcItemSimMatrix R`. -/
theorem criterionFilterMatrix_noAdjust_eq_graphFilter {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (filterOf : Fin (C + 1) → FilterKind) (c : Fin (C + 1)) :
    criterionFilterMatrix R filterOf (fun _ ↦ 1) c =
      graphFilter (isHermitian_one_sub (isSymm_mcItemSimMatrix R))
        (filterResponse (filterOf c)) := by
  rw [criterionFilterMatrix_def, criterionAdjItemSimMatrix_def,
    hadamardPower_one (mcItemSimMatrix_nonneg hR),
    applyFilterKind_eq_graphFilter (filterOf c)]

/-- Under `sFilter = 1` (as in `CA-GF-s`), every criterion filter in `CA-GF` satisfies
`IsKLowPassFilter` at cutoff `k` whenever `1 ≤ k < |I|` and `λ_{k-1} < 1`. -/
theorem isKLowPassFilter_cagfNoAdjust {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (filterOf : Fin (C + 1) → FilterKind) (c : Fin (C + 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Fintype.card I)
    (hcut :
      ascEigenvalue (isHermitian_one_sub (isSymm_mcItemSimMatrix R))
        ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2⟩ < 1) :
    IsKLowPassFilter (isHermitian_one_sub (isSymm_mcItemSimMatrix R))
      (filterResponse (filterOf c)) k :=
  isKLowPassFilter_filterResponse (isHermitian_one_sub (isSymm_mcItemSimMatrix R))
    (spectrum_one_sub_mcItemSimMatrix_subset_Icc hR) (filterOf c) hk1 hk2 hcut

end InterpretabilityAndAblations

section ComplexityAnalysis

/-- Number of nonzero entries `nnz(A)` of a finite real matrix `A`. -/
def matrixNnz {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : α × β ↦ A p.1 p.2 ≠ 0).card

/-- Definitional equivalence between `matrixNnz A` and filtered `Finset.card` for any
`DecidablePred`. -/
theorem matrixNnz_eq_card_filter {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (d : DecidablePred fun p : α × β ↦ A p.1 p.2 ≠ 0) :
    matrixNnz A = (@Finset.filter (α × β) (fun p ↦ A p.1 p.2 ≠ 0) d Finset.univ).card := by
  rw [matrixNnz]
  congr 1
  ext p
  simp

/-- Total number of nonzero multi-criteria ratings
$n_{\mathrm{mc}} = \sum_{c=0}^C \mathrm{nnz}(R_c)$ (Appendix D). -/
def mcRatingsCount {U I : Type*} [Fintype U] [Fintype I] {C : ℕ}
    (R : Fin (C + 1) → Matrix U I ℝ) : ℕ :=
  ∑ c : Fin (C + 1), matrixNnz (R c)

/-- Definitional expansion of `mcRatingsCount`. -/
theorem mcRatingsCount_def {U I : Type*} [Fintype U] [Fintype I] {C : ℕ}
    (R : Fin (C + 1) → Matrix U I ℝ) :
    mcRatingsCount R = ∑ c : Fin (C + 1), matrixNnz (R c) :=
  rfl

/-- `nnz(R_{MC}) = n_{mc}` (Appendix D). -/
theorem matrixNnz_mcExpansionMatrix_eq {U I : Type*} [Fintype U] [Fintype I]
    {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) :
    matrixNnz (mcExpansionMatrix R) = mcRatingsCount R := by
  classical
  rw [matrixNnz_eq_card_filter _ (inferInstance), mcRatingsCount_def]
  simp only [matrixNnz]
  let φ : (Fin (C + 1) × U) × I ≃ Σ c : Fin (C + 1), U × I :=
    { toFun := fun ⟨⟨c, u⟩, i⟩ ↦ ⟨c, (u, i)⟩
      invFun := fun ⟨c, ⟨u, i⟩⟩ ↦ ⟨⟨c, u⟩, i⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hcard :
      (Finset.univ.filter fun p : (Fin (C + 1) × U) × I ↦
        mcExpansionMatrix R p.1 p.2 ≠ 0).card =
      (Finset.univ.filter fun q : Σ c : Fin (C + 1), U × I ↦
        R q.1 q.2.1 q.2.2 ≠ 0).card := by
    refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
    · intro ⟨⟨c, u⟩, i⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mcExpansionMatrix_apply] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact φ.injective h
    · intro ⟨c, ⟨u, i⟩⟩ hq
      refine ⟨((c, u), i), ?_, rfl⟩
      simpa [mcExpansionMatrix_apply] using hq
  rw [hcard]
  have hdisj :
      Finset.univ.filter (fun q : Σ c : Fin (C + 1), U × I ↦ R q.1 q.2.1 q.2.2 ≠ 0) =
        Finset.univ.sigma fun c : Fin (C + 1) ↦
          Finset.univ.filter fun p : U × I ↦ R c p.1 p.2 ≠ 0 := by
    ext ⟨c, p⟩
    simp
  rw [hdisj, Finset.card_sigma]

/-- For nonnegative ratings, entry `(i, j)` of $P = R_{\mathrm{MC}}^{\mathsf{T}} R_{\mathrm{MC}}$
is nonzero iff items `i` and `j` share a common criterion-user `(c, u)` with nonzero ratings. -/
theorem mcUnnormItemCooccur_apply_ne_zero_iff {U I : Type*} [Fintype U]
    {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (i j : I) :
    ((mcExpansionMatrix R)ᵀ * mcExpansionMatrix R) i j ≠ 0 ↔
      ∃ c : Fin (C + 1), ∃ u : U, R c u i ≠ 0 ∧ R c u j ≠ 0 := by
  have hnonneg :
      ∀ cu : Fin (C + 1) × U,
        0 ≤ (mcExpansionMatrix R)ᵀ i cu * mcExpansionMatrix R cu j := fun cu ↦
    mul_nonneg (hR cu.1 cu.2 i) (hR cu.1 cu.2 j)
  rw [Matrix.mul_apply]
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    have hzero : ∑ cu : Fin (C + 1) × U, (mcExpansionMatrix R)ᵀ i cu * mcExpansionMatrix R cu j =
        0 := by
      refine Finset.sum_eq_zero fun ⟨c, u⟩ _ ↦ ?_
      rw [Matrix.transpose_apply, mcExpansionMatrix_apply, mcExpansionMatrix_apply]
      by_cases hi : R c u i = 0
      · simp [hi]
      · simp [hnone c u hi]
    exact hne hzero
  · rintro ⟨c, u, hi, hj⟩
    have hpos : 0 < (mcExpansionMatrix R)ᵀ i (c, u) * mcExpansionMatrix R (c, u) j := by
      rw [Matrix.transpose_apply, mcExpansionMatrix_apply, mcExpansionMatrix_apply]
      exact mul_pos (lt_of_le_of_ne (hR c u i) (Ne.symm hi))
        (lt_of_le_of_ne (hR c u j) (Ne.symm hj))
    exact (lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ ↦ hnonneg x)
      (Finset.mem_univ (c, u)))).ne'

/-- For nonnegative ratings, entry `((c₁, u₁), (c₂, u₂))` of
$R_{\mathrm{MC}} R_{\mathrm{MC}}^{\mathsf{T}}$ is nonzero iff `(c₁, u₁)` and `(c₂, u₂)` share
a common item with nonzero ratings. -/
theorem mcUnnormUserCooccur_apply_ne_zero_iff {U I : Type*} [Fintype I]
    {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) (cu₁ cu₂ : Fin (C + 1) × U) :
    (mcExpansionMatrix R * (mcExpansionMatrix R)ᵀ) cu₁ cu₂ ≠ 0 ↔
      ∃ i : I, R cu₁.1 cu₁.2 i ≠ 0 ∧ R cu₂.1 cu₂.2 i ≠ 0 := by
  have hnonneg :
      ∀ i : I, 0 ≤ mcExpansionMatrix R cu₁ i * (mcExpansionMatrix R)ᵀ i cu₂ := fun i ↦
    mul_nonneg (hR cu₁.1 cu₁.2 i) (hR cu₂.1 cu₂.2 i)
  rw [Matrix.mul_apply]
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : I, mcExpansionMatrix R cu₁ i * (mcExpansionMatrix R)ᵀ i cu₂ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.transpose_apply, mcExpansionMatrix_apply, mcExpansionMatrix_apply]
      by_cases h1 : R cu₁.1 cu₁.2 i = 0
      · simp [h1]
      · simp [hnone i h1]
    exact hne hzero
  · rintro ⟨i, h1, h2⟩
    have hpos : 0 < mcExpansionMatrix R cu₁ i * (mcExpansionMatrix R)ᵀ i cu₂ := by
      rw [Matrix.transpose_apply, mcExpansionMatrix_apply, mcExpansionMatrix_apply]
      exact mul_pos (lt_of_le_of_ne (hR cu₁.1 cu₁.2 i) (Ne.symm h1))
        (lt_of_le_of_ne (hR cu₂.1 cu₂.2 i) (Ne.symm h2))
    exact (lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ ↦ hnonneg x)
      (Finset.mem_univ i))).ne'

/-- `nnz(R_{MC}ᵀ R_{MC})` equals the number of ordered item pairs `(i, j)` sharing a common
criterion-user `(c, u)` with nonzero ratings (correcting Appendix D `\label{app:complexity}`). -/
theorem matrixNnz_mcUnnormItemCooccur_eq {U I : Type*} [Fintype U] [Fintype I]
    {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) :
    matrixNnz ((mcExpansionMatrix R)ᵀ * mcExpansionMatrix R) =
      by
        classical
        exact (Finset.univ.filter fun p : I × I ↦
          ∃ c : Fin (C + 1), ∃ u : U, R c u p.1 ≠ 0 ∧ R c u p.2 ≠ 0).card := by
  classical
  rw [matrixNnz_eq_card_filter _ (inferInstance)]
  congr 1
  ext ⟨i, j⟩
  simp [mcUnnormItemCooccur_apply_ne_zero_iff hR i j]

/-- `nnz(R_{MC} R_{MC}ᵀ)` equals the number of ordered criterion-user pairs sharing a common
item. -/
theorem matrixNnz_mcUnnormUserCooccur_eq {U I : Type*} [Fintype U] [Fintype I]
    {C : ℕ} {R : Fin (C + 1) → Matrix U I ℝ}
    (hR : ∀ c u i, 0 ≤ R c u i) :
    matrixNnz (mcExpansionMatrix R * (mcExpansionMatrix R)ᵀ) =
      by
        classical
        exact (Finset.univ.filter fun p : (Fin (C + 1) × U) × (Fin (C + 1) × U) ↦
          ∃ i : I, R p.1.1 p.1.2 i ≠ 0 ∧ R p.2.1 p.2.2 i ≠ 0).card := by
  classical
  rw [matrixNnz_eq_card_filter _ (inferInstance)]
  congr 1
  ext ⟨cu₁, cu₂⟩
  simp [mcUnnormUserCooccur_apply_ne_zero_iff hR cu₁ cu₂]

end ComplexityAnalysis

section IntendedDomainWitnesses

/-- Concrete 2-user, 3-item, 3-criterion sparse rating tensor (scale `1..5` plus `0` for missing
interactions, modeled on the running overview example with `O`, `C1`, `C2`). -/
def sampleRatings : Fin 3 → Matrix (Fin 2) (Fin 3) ℝ
  | 0 => Matrix.of fun u i ↦ match u, i with
    | 0, 0 => 4
    | 0, 1 => 4
    | 1, 1 => 4
    | 1, 2 => 3
    | _, _ => 0
  | 1 => Matrix.of fun u i ↦ match u, i with
    | 0, 0 => 3
    | 0, 1 => 3
    | 1, 2 => 2
    | _, _ => 0
  | 2 => Matrix.of fun u i ↦ match u, i with
    | 0, 0 => 2
    | 1, 1 => 4
    | 1, 2 => 1
    | _, _ => 0

/-- Definitional evaluation of `sampleRatings` on criterion `0` (overall). -/
@[simp]
theorem sampleRatings_zero (u : Fin 2) (i : Fin 3) :
    sampleRatings 0 u i = match u, i with
      | 0, 0 => 4
      | 0, 1 => 4
      | 1, 1 => 4
      | 1, 2 => 3
      | _, _ => 0 :=
  rfl

/-- Definitional evaluation of `sampleRatings` on criterion `1`. -/
@[simp]
theorem sampleRatings_one (u : Fin 2) (i : Fin 3) :
    sampleRatings 1 u i = match u, i with
      | 0, 0 => 3
      | 0, 1 => 3
      | 1, 2 => 2
      | _, _ => 0 :=
  rfl

/-- Definitional evaluation of `sampleRatings` on criterion `2`. -/
@[simp]
theorem sampleRatings_two (u : Fin 2) (i : Fin 3) :
    sampleRatings 2 u i = match u, i with
      | 0, 0 => 2
      | 1, 1 => 4
      | 1, 2 => 1
      | _, _ => 0 :=
  rfl

/-- Nonnegativity of `sampleRatings`. -/
theorem sampleRatings_nonneg (c : Fin 3) (u : Fin 2) (i : Fin 3) :
    0 ≤ sampleRatings c u i := by
  fin_cases c <;> fin_cases u <;> fin_cases i <;> norm_num [sampleRatings]

private lemma matrixNnz_eq_bool_card' {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (b : α → β → Bool) (hb : ∀ i j, A i j ≠ 0 ↔ b i j = true) :
    matrixNnz A = (Finset.univ.filter fun p : α × β ↦ b p.1 p.2 = true).card := by
  classical
  rw [matrixNnz_eq_card_filter _ (inferInstance)]
  congr 1
  ext p
  simp [hb]

/-- Nonzero rating count `mcRatingsCount sampleRatings = 10`. -/
theorem mcRatingsCount_sampleRatings : mcRatingsCount sampleRatings = 10 := by
  rw [mcRatingsCount_def, Fin.sum_univ_three]
  have h0 :
      matrixNnz (sampleRatings 0) =
        (Finset.univ.filter fun p : Fin 2 × Fin 3 ↦
          decide (p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (1, 2)) = true).card := by
    refine matrixNnz_eq_bool_card' (sampleRatings 0)
      (fun u i ↦ decide ((u, i) = (0, 0) ∨ (u, i) = (0, 1) ∨ (u, i) = (1, 1) ∨ (u, i) = (1, 2)))
      ?_
    intro u i
    fin_cases u <;> fin_cases i <;> norm_num [sampleRatings]
  have h1 :
      matrixNnz (sampleRatings 1) =
        (Finset.univ.filter fun p : Fin 2 × Fin 3 ↦
          decide (p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 2)) = true).card := by
    refine matrixNnz_eq_bool_card' (sampleRatings 1)
      (fun u i ↦ decide ((u, i) = (0, 0) ∨ (u, i) = (0, 1) ∨ (u, i) = (1, 2))) ?_
    intro u i
    fin_cases u <;> fin_cases i <;> norm_num [sampleRatings]
  have h2 :
      matrixNnz (sampleRatings 2) =
        (Finset.univ.filter fun p : Fin 2 × Fin 3 ↦
          decide (p = (0, 0) ∨ p = (1, 1) ∨ p = (1, 2)) = true).card := by
    refine matrixNnz_eq_bool_card' (sampleRatings 2)
      (fun u i ↦ decide ((u, i) = (0, 0) ∨ (u, i) = (1, 1) ∨ (u, i) = (1, 2))) ?_
    intro u i
    fin_cases u <;> fin_cases i <;> norm_num [sampleRatings]
  rw [h0, h1, h2]
  decide

/-- Spectral `[0, 1]` enclosure and 1-low-pass certification on the intended multi-criterion
`sampleRatings` graph under `sFilter = 1`. -/
theorem isKLowPassFilter_sampleRatings_one (c : Fin 3) :
    IsKLowPassFilter (isHermitian_one_sub (isSymm_mcItemSimMatrix sampleRatings))
      (filterResponse (![.outward, .linear, .inward] c)) 1 := by
  refine isKLowPassFilter_cagfNoAdjust sampleRatings_nonneg
    (![.outward, .linear, .inward]) c (by decide) (by decide) ?_
  have hpos : ∃ cu : Fin 3 × Fin 2, ∃ i : Fin 3, 0 < mcExpansionMatrix sampleRatings cu i :=
    ⟨(0, 0), 0, by norm_num [sampleRatings]⟩
  have h0 := ascEigenvalue_zero_one_sub_itemSimMatrix
    (R := mcExpansionMatrix sampleRatings)
    (fun (cu : Fin 3 × Fin 2) i ↦ sampleRatings_nonneg cu.1 cu.2 i) hpos
  have h0' :
      ascEigenvalue (isHermitian_one_sub (isSymm_mcItemSimMatrix sampleRatings))
        ⟨0, Fintype.card_pos⟩ = 0 := by
    convert h0
    exact mcItemSimMatrix_def sampleRatings
  exact h0'.trans_lt zero_lt_one

/-- Non-empty top-1 recommendation for user `0` on `sampleRatings` given interacted set `{0, 1}`. -/
theorem sampleRatings_top1_eq_singleton :
    cagfTopKRecommendation sampleRatings (![.outward, .linear, .inward])
      (fun k ↦ match k with | .linear => 0.5 | .inward => 1 | .outward => 1.2) 2
      ({0, 1} : Finset (Fin 3)) 0 1 = {2} := by
  have hspec := cagfTopKRecommendation_spec sampleRatings (![.outward, .linear, .inward])
    (fun k ↦ match k with | .linear => 0.5 | .inward => 1 | .outward => 1.2) 2
    ({0, 1} : Finset (Fin 3)) 0 1
  rw [isTopKRecommendation_iff] at hspec
  have hdiff : Finset.univ \ ({0, 1} : Finset (Fin 3)) = {2} := by decide
  rw [hdiff, Finset.card_singleton] at hspec
  have hcard1 :
      (cagfTopKRecommendation sampleRatings (![.outward, .linear, .inward])
        (fun k ↦ match k with | .linear => 0.5 | .inward => 1 | .outward => 1.2) 2
        ({0, 1} : Finset (Fin 3)) 0 1).card = 1 := by
    simpa using hspec.2.1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (hcard1 ▸ zero_lt_one)
  have hx2 : x = 2 := Finset.mem_singleton.mp (hspec.1 hx)
  subst hx2
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hx, fun y hy ↦ Finset.mem_singleton.mp (hspec.1 hy)⟩

end IntendedDomainWitnesses

end

end Papers.arxiv_2502_09046

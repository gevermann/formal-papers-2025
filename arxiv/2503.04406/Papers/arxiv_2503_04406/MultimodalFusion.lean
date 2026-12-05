module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Seung Roh, Joo-Young Kim, Jin-Duk Park,
   Won-Yong Shin, "Training-free Adjustable Polynomial Graph Filtering for Ultra-fast Multimodal
   Recommendation", arXiv:2503.04406 (v3), https://arxiv.org/abs/2503.04406. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2503_04406.PolynomialFilter

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Multimodal Graph Filter Fusion and Recommendation Score Prediction

This module formalizes the multimodal polynomial graph filter fusion (`mmgfFilterGen`,
`mmgfFilter`) and user preference score prediction (`mmgfScore`, `mmgfScoreMatrix`) of
`arXiv:2503.04406v3` ("Training-free Adjustable Polynomial Graph Filtering for Ultra-fast
Multimodal Recommendation" by Roh, Kim, Park, and Shin) under standard Lean axioms.

## Main Contents
1. **Multimodal fusion filters and recommendation scores**: general per-modality polynomial order
   and coefficient fusion (`mmgfFilterGen`), shared-order fusion (`mmgfFilter`), user preference
   score vectors (`mmgfScore`), and full score matrices (`mmgfScoreMatrix`), together with
   symmetry, Hermiticity, ablation identities, linear low-pass modality specialization, positive
   semidefiniteness under nonnegative coefficients and fusion weights, and `L²`-operator norm
   bounds.
2. **Concrete non-vacuous multimodal recommendation witness**: explicit user-item interaction
   matrix `mmgfWitnessR`, textual features `mmgfWitnessXtxt`, visual features `mmgfWitnessXimg`,
   and positive polynomial coefficients `mmgfWitnessCoeff` witnessing strictly positive spectral
   spans across all three similarity graphs, positive semidefiniteness, and nonvanishing filter
   and recommendation score outputs.
-/

public section

namespace Papers.arxiv_2503_04406

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Multimodal Fusion Filter and Recommendation Scores -/

section MultimodalFusionFilter

variable {U I D₁ D₂ : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I] [Nonempty I]
  [Fintype D₁] [Fintype D₂]

/-- General multimodal graph filter combining an interaction polynomial filter of order `K` and
coefficients `a` with weighted textual (`β`) and visual (`γ`) modality polynomial filters of
orders `Ktxt`, `Kimg` and coefficients `atxt`, `aimg`. -/
noncomputable def mmgfFilterGen (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (Ktxt : ℕ) (atxt : ℕ → ℝ)
    (Kimg : ℕ) (aimg : ℕ → ℝ) (β γ : ℝ) : Matrix I I ℝ :=
  polyFilterMatrix (isHermitian_interactionGraph R α s) K a +
    β • polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) Ktxt atxt +
    γ • polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) Kimg aimg

/-- Definitional expansion of `mmgfFilterGen`. -/
theorem mmgfFilterGen_def (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (Ktxt : ℕ) (atxt : ℕ → ℝ)
    (Kimg : ℕ) (aimg : ℕ → ℝ) (β γ : ℝ) :
    mmgfFilterGen R Xtxt Ximg α s k K a Ktxt atxt Kimg aimg β γ =
      polyFilterMatrix (isHermitian_interactionGraph R α s) K a +
        β • polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) Ktxt atxt +
        γ • polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) Kimg aimg := by
  rfl

/-- Shared-order multimodal graph filter combining the interaction, textual, and visual polynomial
graph filters of order `K` and weights `a` with modality balancing factors `β` and `γ`. -/
noncomputable def mmgfFilter (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) : Matrix I I ℝ :=
  mmgfFilterGen R Xtxt Ximg α s k K a K a K a β γ

/-- Definitional expansion of `mmgfFilter` in terms of `mmgfFilterGen`. -/
theorem mmgfFilter_def (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) :
    mmgfFilter R Xtxt Ximg α s k K a β γ =
      mmgfFilterGen R Xtxt Ximg α s k K a K a K a β γ := by
  rfl

/-- Expansion of `mmgfFilter` as the weighted sum of interaction, textual, and visual polynomial
graph filters. -/
theorem mmgfFilter_eq_sum (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) :
    mmgfFilter R Xtxt Ximg α s k K a β γ =
      polyFilterMatrix (isHermitian_interactionGraph R α s) K a +
        β • polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) K a +
        γ • polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) K a := by
  rw [mmgfFilter_def, mmgfFilterGen_def]

/-- Predicted recommendation score vector for user `u`, obtained by left-multiplying the
multimodal fusion filter `mmgfFilter` by user `u`'s interaction row `R u`. -/
noncomputable def mmgfScore (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) (u : U) : I → ℝ :=
  (R u) ᵥ* mmgfFilter R Xtxt Ximg α s k K a β γ

/-- Definitional expansion of `mmgfScore`. -/
theorem mmgfScore_def (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) (u : U) :
    mmgfScore R Xtxt Ximg α s k K a β γ u =
      (R u) ᵥ* mmgfFilter R Xtxt Ximg α s k K a β γ := by
  rfl

/-- Entrywise expansion of the predicted recommendation score for user `u` on item `j`. -/
@[simp]
theorem mmgfScore_apply (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) (u : U) (j : I) :
    mmgfScore R Xtxt Ximg α s k K a β γ u j =
      ∑ i : I, R u i * mmgfFilter R Xtxt Ximg α s k K a β γ i j := by
  simp [mmgfScore_def, Matrix.vecMul, dotProduct]

/-- Full user-by-item recommendation score matrix `R * mmgfFilter ...`. -/
noncomputable def mmgfScoreMatrix (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) : Matrix U I ℝ :=
  R * mmgfFilter R Xtxt Ximg α s k K a β γ

/-- Definitional expansion of `mmgfScoreMatrix`. -/
theorem mmgfScoreMatrix_def (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) :
    mmgfScoreMatrix R Xtxt Ximg α s k K a β γ =
      R * mmgfFilter R Xtxt Ximg α s k K a β γ := by
  rfl

/-- Row `u` of `mmgfScoreMatrix` equals the user score vector `mmgfScore ... u`. -/
theorem mmgfScoreMatrix_row_eq_mmgfScore (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) (u : U) :
    mmgfScoreMatrix R Xtxt Ximg α s k K a β γ u =
      mmgfScore R Xtxt Ximg α s k K a β γ u := by
  ext j
  rw [mmgfScoreMatrix_def, Matrix.mul_apply, mmgfScore_apply]

/-- The general multimodal fusion filter `mmgfFilterGen` is symmetric. -/
theorem isSymm_mmgfFilterGen (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (Ktxt : ℕ) (atxt : ℕ → ℝ)
    (Kimg : ℕ) (aimg : ℕ → ℝ) (β γ : ℝ) :
    (mmgfFilterGen R Xtxt Ximg α s k K a Ktxt atxt Kimg aimg β γ).IsSymm := by
  rw [Matrix.IsSymm, mmgfFilterGen_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul,
    (isSymm_polyFilterMatrix (isHermitian_interactionGraph R α s) K a).eq,
    (isSymm_polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) Ktxt atxt).eq,
    (isSymm_polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) Kimg aimg).eq]

/-- The general multimodal fusion filter `mmgfFilterGen` is Hermitian. -/
theorem isHermitian_mmgfFilterGen (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (Ktxt : ℕ) (atxt : ℕ → ℝ)
    (Kimg : ℕ) (aimg : ℕ → ℝ) (β γ : ℝ) :
    (mmgfFilterGen R Xtxt Ximg α s k K a Ktxt atxt Kimg aimg β γ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_mmgfFilterGen R Xtxt Ximg α s k K a Ktxt atxt Kimg aimg β γ

/-- The multimodal fusion filter `mmgfFilter` is symmetric. -/
theorem isSymm_mmgfFilter (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) :
    (mmgfFilter R Xtxt Ximg α s k K a β γ).IsSymm := by
  rw [mmgfFilter_def]
  exact isSymm_mmgfFilterGen R Xtxt Ximg α s k K a K a K a β γ

/-- The multimodal fusion filter `mmgfFilter` is Hermitian. -/
theorem isHermitian_mmgfFilter (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) :
    (mmgfFilter R Xtxt Ximg α s k K a β γ).IsHermitian := by
  rw [mmgfFilter_def]
  exact isHermitian_mmgfFilterGen R Xtxt Ximg α s k K a K a K a β γ

/-- Ablation identity setting the textual weight `β = 0`. -/
theorem mmgfFilter_ablation_no_text (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (γ : ℝ) :
    mmgfFilter R Xtxt Ximg α s k K a 0 γ =
      polyFilterMatrix (isHermitian_interactionGraph R α s) K a +
        γ • polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) K a := by
  rw [mmgfFilter_eq_sum, zero_smul, add_zero]

/-- Ablation identity setting both modality weights `β = 0` and `γ = 0`. -/
theorem mmgfFilter_ablation_interaction_only (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) :
    mmgfFilter R Xtxt Ximg α s k K a 0 0 =
      polyFilterMatrix (isHermitian_interactionGraph R α s) K a := by
  rw [mmgfFilter_ablation_no_text, zero_smul, add_zero]

/-- Recommendation scores under interaction-only ablation (`β = 0, γ = 0`). -/
theorem mmgfScore_interaction_only (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (u : U) :
    mmgfScore R Xtxt Ximg α s k K a 0 0 u =
      (R u) ᵥ* polyFilterMatrix (isHermitian_interactionGraph R α s) K a := by
  rw [mmgfScore_def, mmgfFilter_ablation_interaction_only]

/-- Specialization of `mmgfFilterGen` with linear low-pass filters (`K = 1`, unit coefficient) on
the textual and visual modalities. -/
theorem mmgfFilterGen_linear_modalities (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) :
    mmgfFilterGen R Xtxt Ximg α s k K a 1 (fun _ ↦ 1) 1 (fun _ ↦ 1) β γ =
      polyFilterMatrix (isHermitian_interactionGraph R α s) K a +
        β • (modalityGraph Xtxt k α s -
          minEigenvalue (isHermitian_modalityGraph Xtxt k α s) • (1 : Matrix I I ℝ)) +
        γ • (modalityGraph Ximg k α s -
          minEigenvalue (isHermitian_modalityGraph Ximg k α s) • (1 : Matrix I I ℝ)) := by
  rw [mmgfFilterGen_def, polyFilterMatrix_one, polyFilterMatrix_one, one_smul, one_smul]

/-- When all coefficients `a k` for `1 ≤ k ≤ K` are nonnegative, the polynomial graph filter
matrix `polyFilterMatrix hP K a` is positive semidefinite. -/
theorem posSemidef_polyFilterMatrix_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian) {K : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k ∈ Finset.Icc 1 K, 0 ≤ a k) :
    (polyFilterMatrix hP K a).PosSemidef := by
  have hH := isHermitian_polyFilterMatrix hP K a
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hspec : hH.eigenvalues i ∈ spectrum ℝ (polyFilterMatrix hP K a) :=
    hH.eigenvalues_mem_spectrum_real i
  rw [spectrum_polyFilterMatrix] at hspec
  obtain ⟨lam, hlam, heq⟩ := hspec
  rw [← heq, polyFilterResponse_eq_sum]
  refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk) ?_
  exact (polyBasisResponse_mem_Icc (spectralSpan_nonneg hP) (Finset.mem_Icc.mp hk).1
    (spectrum_shiftedLaplacian_subset_Icc hP hlam)).1

/-- When all filter coefficients `a j` (`1 ≤ j ≤ K`) and modality weights `β, γ` are nonnegative,
the multimodal fusion filter `mmgfFilter` is positive semidefinite. -/
theorem posSemidef_mmgfFilter_of_nonneg (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) {a : ℕ → ℝ}
    (ha : ∀ j ∈ Finset.Icc 1 K, 0 ≤ a j) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (mmgfFilter R Xtxt Ximg α s k K a β γ).PosSemidef := by
  rw [mmgfFilter_eq_sum]
  exact ((posSemidef_polyFilterMatrix_of_nonneg (isHermitian_interactionGraph R α s) ha).add
    ((posSemidef_polyFilterMatrix_of_nonneg (isHermitian_modalityGraph Xtxt k α s) ha).smul
      hβ)).add
    ((posSemidef_polyFilterMatrix_of_nonneg (isHermitian_modalityGraph Ximg k α s) ha).smul hγ)

/-- Euclidean `L²`-operator norm bound for an arbitrary polynomial graph filter matrix
`polyFilterMatrix hP K a`. -/
theorem l2_opNorm_polyFilterMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (K : ℕ) (a : ℕ → ℝ) :
    ‖polyFilterMatrix hP K a‖ ≤ (∑ k ∈ Finset.Icc 1 K, |a k|) * spectralSpan hP := by
  have hH := isHermitian_polyFilterMatrix hP K a
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (spectralSpan_nonneg hP))).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact spectrum_polyFilterMatrix_abs_le hP K a _ (hH.eigenvalues_mem_spectrum_real i)

/-- Triangle-inequality bound on the Euclidean `L²`-operator norm of `mmgfFilter`. -/
theorem l2_opNorm_mmgfFilter_le (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) :
    ‖mmgfFilter R Xtxt Ximg α s k K a β γ‖ ≤
      (∑ j ∈ Finset.Icc 1 K, |a j|) *
        (spectralSpan (isHermitian_interactionGraph R α s) +
          |β| * spectralSpan (isHermitian_modalityGraph Xtxt k α s) +
          |γ| * spectralSpan (isHermitian_modalityGraph Ximg k α s)) := by
  rw [mmgfFilter_eq_sum]
  have h0 := l2_opNorm_polyFilterMatrix_le (isHermitian_interactionGraph R α s) K a
  have h1 := l2_opNorm_polyFilterMatrix_le (isHermitian_modalityGraph Xtxt k α s) K a
  have h2 := l2_opNorm_polyFilterMatrix_le (isHermitian_modalityGraph Ximg k α s) K a
  calc ‖polyFilterMatrix (isHermitian_interactionGraph R α s) K a +
          β • polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) K a +
          γ • polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) K a‖
      ≤ ‖polyFilterMatrix (isHermitian_interactionGraph R α s) K a +
            β • polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) K a‖ +
          ‖γ • polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) K a‖ := norm_add_le _ _
    _ ≤ ‖polyFilterMatrix (isHermitian_interactionGraph R α s) K a‖ +
          ‖β • polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) K a‖ +
          ‖γ • polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) K a‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = ‖polyFilterMatrix (isHermitian_interactionGraph R α s) K a‖ +
          |β| * ‖polyFilterMatrix (isHermitian_modalityGraph Xtxt k α s) K a‖ +
          |γ| * ‖polyFilterMatrix (isHermitian_modalityGraph Ximg k α s) K a‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ (∑ j ∈ Finset.Icc 1 K, |a j|) * spectralSpan (isHermitian_interactionGraph R α s) +
          |β| * ((∑ j ∈ Finset.Icc 1 K, |a j|) *
            spectralSpan (isHermitian_modalityGraph Xtxt k α s)) +
          |γ| * ((∑ j ∈ Finset.Icc 1 K, |a j|) *
            spectralSpan (isHermitian_modalityGraph Ximg k α s)) := by
        refine add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (abs_nonneg β)))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg γ))
    _ = (∑ j ∈ Finset.Icc 1 K, |a j|) *
          (spectralSpan (isHermitian_interactionGraph R α s) +
            |β| * spectralSpan (isHermitian_modalityGraph Xtxt k α s) +
            |γ| * spectralSpan (isHermitian_modalityGraph Ximg k α s)) := by
        ring

/-- Euclidean norm bound on a user's predicted recommendation score vector `mmgfScore ... u` in
terms of the `L²`-operator norm of `mmgfFilter` and the Euclidean norm of the user row `R u`. -/
theorem norm_mmgfScore_le (R : Matrix U I ℝ) (Xtxt : Matrix I D₁ ℝ)
    (Ximg : Matrix I D₂ ℝ) (α s : ℝ) (k K : ℕ) (a : ℕ → ℝ) (β γ : ℝ) (u : U) :
    ‖WithLp.toLp 2 (mmgfScore R Xtxt Ximg α s k K a β γ u)‖ ≤
      ‖mmgfFilter R Xtxt Ximg α s k K a β γ‖ * ‖WithLp.toLp 2 (R u)‖ := by
  have hsym : mmgfScore R Xtxt Ximg α s k K a β γ u =
      mmgfFilter R Xtxt Ximg α s k K a β γ *ᵥ R u := by
    rw [mmgfScore_def, ← Matrix.vecMul_transpose,
      (isSymm_mmgfFilter R Xtxt Ximg α s k K a β γ).eq]
  rw [hsym]
  simpa using Matrix.l2_opNorm_mulVec (mmgfFilter R Xtxt Ximg α s k K a β γ) (WithLp.toLp 2 (R u))

end MultimodalFusionFilter

/-! ### 2. Full Concrete Non-Vacuous Multimodal Recommendation Witness -/

section ConcreteWitness

/-- Concrete `2 × 3` user-item interaction matrix for non-vacuity verification. -/
def mmgfWitnessR : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 1]]

/-- Definitional expansion of `mmgfWitnessR`. -/
theorem mmgfWitnessR_def :
    mmgfWitnessR = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 1]] := by
  rfl

/-- Entrywise formula for `mmgfWitnessR`. -/
@[simp]
theorem mmgfWitnessR_apply (u : Fin 2) (i : Fin 3) :
    mmgfWitnessR u i = ![![(1 : ℝ), 0, 0], ![0, 1, 1]] u i := by
  rfl

/-- Concrete `3 × 2` textual item-feature matrix for non-vacuity verification. -/
def mmgfWitnessXtxt : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 1], ![-1, 2]]

/-- Definitional expansion of `mmgfWitnessXtxt`. -/
theorem mmgfWitnessXtxt_def :
    mmgfWitnessXtxt = Matrix.of ![![(1 : ℝ), 0], ![1, 1], ![-1, 2]] := by
  rfl

/-- Entrywise formula for `mmgfWitnessXtxt`. -/
@[simp]
theorem mmgfWitnessXtxt_apply (i : Fin 3) (d : Fin 2) :
    mmgfWitnessXtxt i d = ![![(1 : ℝ), 0], ![1, 1], ![-1, 2]] i d := by
  rfl

/-- Concrete `3 × 2` visual item-feature matrix for non-vacuity verification. -/
def mmgfWitnessXimg : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![2, -1], ![1, 1], ![0, 3]]

/-- Definitional expansion of `mmgfWitnessXimg`. -/
theorem mmgfWitnessXimg_def :
    mmgfWitnessXimg = Matrix.of ![![(2 : ℝ), -1], ![1, 1], ![0, 3]] := by
  rfl

/-- Entrywise formula for `mmgfWitnessXimg`. -/
@[simp]
theorem mmgfWitnessXimg_apply (i : Fin 3) (d : Fin 2) :
    mmgfWitnessXimg i d = ![![(2 : ℝ), -1], ![1, 1], ![0, 3]] i d := by
  rfl

/-- Concrete positive third-order polynomial filter coefficients for non-vacuity verification. -/
noncomputable def mmgfWitnessCoeff : ℕ → ℝ :=
  fun k ↦ if k = 1 then (7 / 10 : ℝ) else if k = 2 then 9 / 5 else if k = 3 then 3 / 2 else 0

/-- Definitional expansion of `mmgfWitnessCoeff`. -/
theorem mmgfWitnessCoeff_def :
    mmgfWitnessCoeff = fun k ↦
      if k = 1 then (7 / 10 : ℝ) else if k = 2 then 9 / 5 else if k = 3 then 3 / 2 else 0 := by
  rfl

/-- Evaluation formula for `mmgfWitnessCoeff`. -/
@[simp]
theorem mmgfWitnessCoeff_apply (k : ℕ) :
    mmgfWitnessCoeff k =
      if k = 1 then (7 / 10 : ℝ) else if k = 2 then 9 / 5 else if k = 3 then 3 / 2 else 0 := by
  rfl

private lemma spectralSpan_modalityGraph_pos_of_witness {D : Type*} [Fintype D]
    {X : Matrix (Fin 3) D ℝ} {i j a : Fin 3} (hij : i ≠ j) (haj : a ≠ j)
    (hXa : 0 < X a ⬝ᵥ X a) (hXj : 0 < X j ⬝ᵥ X j) (hXi : 0 < X i ⬝ᵥ X i)
    (hneg : X i ⬝ᵥ X a < 0) (hpos : 0 < X i ⬝ᵥ X j) (α s : ℝ) :
    0 < spectralSpan (isHermitian_modalityGraph X 2 α s) := by
  set S := cosineSimilarity X
  set M := topKBinary S 2
  have hSia_neg : S i a < 0 := by
    rw [show S i a = (X i ⬝ᵥ X a) / (Real.sqrt (X i ⬝ᵥ X i) * Real.sqrt (X a ⬝ᵥ X a)) from
      cosineSimilarity_apply X i a]
    exact div_neg_of_neg_of_pos hneg
      (mul_pos (Real.sqrt_pos.mpr hXi) (Real.sqrt_pos.mpr hXa))
  have hSij_pos : 0 < S i j := by
    rw [show S i j = (X i ⬝ᵥ X j) / (Real.sqrt (X i ⬝ᵥ X i) * Real.sqrt (X j ⬝ᵥ X j)) from
      cosineSimilarity_apply X i j]
    exact div_pos hpos (mul_pos (Real.sqrt_pos.mpr hXi) (Real.sqrt_pos.mpr hXj))
  have hMij : M i j = 1 := by
    rw [show M i j = topKBinary S 2 i j from rfl, topKBinary_apply, ite_eq_left_iff.mpr]
    intro hnot
    exfalso
    apply hnot
    have hsub : (Finset.univ.filter fun l : Fin 3 ↦ S i j < S i l) ⊆
        (Finset.univ \ {j, a} : Finset (Fin 3)) := by
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ l, ?_⟩
      rintro (rfl | rfl)
      · exact lt_irrefl _ hl.2
      · linarith
    have hcard_sub := Finset.card_le_card hsub
    have hcard_diff : (Finset.univ \ ({j, a} : Finset (Fin 3))).card = 1 := by
      have hpair : ({j, a} : Finset (Fin 3)).card = 2 := Finset.card_pair haj.symm
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair]
    omega
  have hXj_ne : X j ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hXj
    exact lt_irrefl _ hXj
  have hMjj : M j j = 1 := by
    rw [show M j j = topKBinary S 2 j j from rfl, topKBinary_apply, ite_eq_left_iff.mpr]
    intro hnot
    exfalso
    apply hnot
    have hempty : (Finset.univ.filter fun l : Fin 3 ↦ S j j < S j l) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _ hlt
      have hdiag : S j j = 1 := cosineSimilarity_diag_of_ne_zero hXj_ne
      have hle : S j l ≤ 1 := (abs_le.mp (abs_cosineSimilarity_le_one X j l)).2
      linarith
    rw [hempty, Finset.card_empty]
    omega
  have hMnn : ∀ r c, 0 ≤ M r c := topKBinary_nonneg S 2
  have hrow_i : 0 < rowDegree M i := by
    rw [rowDegree_apply]
    have hle : M i j ≤ ∑ l : Fin 3, M i l :=
      Finset.single_le_sum (fun l _ ↦ hMnn i l) (Finset.mem_univ j)
    linarith
  have hrow_j : 0 < rowDegree M j := by
    rw [rowDegree_apply]
    have hle : M j j ≤ ∑ l : Fin 3, M j l :=
      Finset.single_le_sum (fun l _ ↦ hMnn j l) (Finset.mem_univ j)
    linarith
  have hcol_j : 0 < colDegree M j := by
    rw [colDegree_apply]
    have hle : M j j ≤ ∑ r : Fin 3, M r j :=
      Finset.single_le_sum (fun r _ ↦ hMnn r j) (Finset.mem_univ j)
    linarith
  have hasym_ij : 0 < asymNorm M α i j := by
    rw [asymNorm_apply, hMij]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hrow_i _) one_pos)
      (Real.rpow_pos_of_pos hcol_j _)
  have hasym_jj : 0 < asymNorm M α j j := by
    rw [asymNorm_apply, hMjj]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hrow_j _) one_pos)
      (Real.rpow_pos_of_pos hcol_j _)
  have hraw_pos : 0 < modalityRawGraph X 2 α i j := by
    rw [modalityRawGraph_apply]
    have hle : asymNorm M α i j * asymNorm M α j j ≤
        ∑ l : Fin 3, asymNorm M α i l * asymNorm M α j l :=
      Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (asymNorm_nonneg hMnn α i l) (asymNorm_nonneg hMnn α j l))
        (Finset.mem_univ j)
    exact lt_of_lt_of_le (mul_pos hasym_ij hasym_jj) hle
  have hgraph_pos : 0 < modalityGraph X 2 α s i j := by
    rw [modalityGraph_apply]
    exact Real.rpow_pos_of_pos hraw_pos s
  exact spectralSpan_pos_of_offDiag_ne_zero (isHermitian_modalityGraph X 2 α s) hij
    hgraph_pos.ne'

private lemma pow_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (μ : ℝ) (hAv : A *ᵥ v = μ • v) (k : ℕ) :
    (A ^ k) *ᵥ v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm]

/-- Joint non-vacuity and nondegeneracy witness for `mmgfFilter` and `mmgfScore`: all three
underlying similarity graphs have strictly positive spectral span, the multimodal fusion filter is
positive semidefinite and nonzero, and user `0` receives a nonzero recommendation score vector. -/
theorem mmgfWitness_nondegenerate :
    0 < spectralSpan (isHermitian_interactionGraph mmgfWitnessR (7 / 10) (3 / 5)) ∧
      0 < spectralSpan (isHermitian_modalityGraph mmgfWitnessXtxt 2 (7 / 10) (3 / 5)) ∧
      0 < spectralSpan (isHermitian_modalityGraph mmgfWitnessXimg 2 (7 / 10) (3 / 5)) ∧
      (mmgfFilter mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg (7 / 10) (3 / 5) 2 3
        mmgfWitnessCoeff (19 / 10) (1 / 2)).PosSemidef ∧
      mmgfFilter mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg (7 / 10) (3 / 5) 2 3
        mmgfWitnessCoeff (19 / 10) (1 / 2) ≠ 0 ∧
      mmgfScore mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg (7 / 10) (3 / 5) 2 3
        mmgfWitnessCoeff (19 / 10) (1 / 2) 0 ≠ 0 := by
  let α : ℝ := 7 / 10
  let s : ℝ := 3 / 5
  let β : ℝ := 19 / 10
  let γ : ℝ := 1 / 2
  let P := interactionGraph mmgfWitnessR α s
  let hP := isHermitian_interactionGraph mmgfWitnessR α s
  have hP12_pos : 0 < P 1 2 := by
    change 0 < interactionGraph mmgfWitnessR α s 1 2
    rw [interactionGraph_apply]
    refine Real.rpow_pos_of_pos ?_ s
    rw [interactionRawGraph_apply, Fin.sum_univ_two]
    have hRnn : ∀ u i, 0 ≤ mmgfWitnessR u i := by
      intro u i
      fin_cases u <;> fin_cases i <;> simp
    have h0_nn : 0 ≤ asymNorm mmgfWitnessR α 0 1 * asymNorm mmgfWitnessR α 0 2 :=
      mul_nonneg (asymNorm_nonneg hRnn α 0 1) (asymNorm_nonneg hRnn α 0 2)
    have hrow1 : rowDegree mmgfWitnessR 1 = 2 := by
      rw [rowDegree_apply, Fin.sum_univ_three]
      simp [mmgfWitnessR_apply]
      norm_num
    have hcol1 : colDegree mmgfWitnessR 1 = 1 := by
      rw [colDegree_apply, Fin.sum_univ_two]
      simp [mmgfWitnessR_apply]
    have hcol2 : colDegree mmgfWitnessR 2 = 1 := by
      rw [colDegree_apply, Fin.sum_univ_two]
      simp [mmgfWitnessR_apply]
    have h11_pos : 0 < asymNorm mmgfWitnessR α 1 1 := by
      rw [asymNorm_apply, hrow1, hcol1]
      have hval : mmgfWitnessR 1 1 = 1 := by simp [mmgfWitnessR_apply]
      rw [hval]
      positivity
    have h12_pos : 0 < asymNorm mmgfWitnessR α 1 2 := by
      rw [asymNorm_apply, hrow1, hcol2]
      have hval : mmgfWitnessR 1 2 = 1 := by simp [mmgfWitnessR_apply]
      rw [hval]
      positivity
    linarith [mul_pos h11_pos h12_pos]
  have hspan_R : 0 < spectralSpan hP :=
    spectralSpan_pos_of_offDiag_ne_zero hP (by decide : (1 : Fin 3) ≠ 2) hP12_pos.ne'
  have hspan_txt : 0 < spectralSpan (isHermitian_modalityGraph mmgfWitnessXtxt 2 α s) := by
    refine spectralSpan_modalityGraph_pos_of_witness (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (2 : Fin 3) ≠ 1) ?_ ?_ ?_ ?_ ?_ α s <;>
      norm_num [dotProduct, Fin.sum_univ_two, mmgfWitnessXtxt_apply]
  have hspan_img : 0 < spectralSpan (isHermitian_modalityGraph mmgfWitnessXimg 2 α s) := by
    refine spectralSpan_modalityGraph_pos_of_witness (by decide : (2 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1) ?_ ?_ ?_ ?_ ?_ α s <;>
      norm_num [dotProduct, Fin.sum_univ_two, mmgfWitnessXimg_apply]
  have hcoeff_nn : ∀ j ∈ Finset.Icc 1 3, 0 ≤ mmgfWitnessCoeff j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_eq : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_eq with rfl | rfl | rfl <;> simp <;> norm_num
  have hpsd : (mmgfFilter mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3
      mmgfWitnessCoeff β γ).PosSemidef :=
    posSemidef_mmgfFilter_of_nonneg mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3
      hcoeff_nn (by norm_num [β]) (by norm_num [γ])
  let e₀ : Fin 3 → ℝ := mmgfWitnessR 0
  have he₀_vec : e₀ = ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [e₀, mmgfWitnessR_apply]
  have hPe₀ : P *ᵥ e₀ = e₀ := by
    have hP00 : P 0 0 = 1 := by
      change interactionGraph mmgfWitnessR α s 0 0 = 1
      rw [interactionGraph_apply, interactionRawGraph_apply, Fin.sum_univ_two]
      have h00 : asymNorm mmgfWitnessR α 0 0 = 1 := by
        rw [asymNorm_apply, rowDegree_apply, Fin.sum_univ_three, colDegree_apply,
          Fin.sum_univ_two]
        simp [mmgfWitnessR_apply]
      have h10 : asymNorm mmgfWitnessR α 1 0 = 0 := by
        rw [asymNorm_apply]
        simp [mmgfWitnessR_apply]
      rw [h00, h10]
      norm_num
    have hPi0 : ∀ i : Fin 3, i ≠ 0 → P i 0 = 0 := by
      intro i hi
      change interactionGraph mmgfWitnessR α s i 0 = 0
      rw [interactionGraph_apply, interactionRawGraph_apply, Fin.sum_univ_two]
      have h0i : asymNorm mmgfWitnessR α 0 i = 0 := by
        rw [asymNorm_apply]
        fin_cases i <;> simp [mmgfWitnessR_apply] at hi ⊢
      have h10 : asymNorm mmgfWitnessR α 1 0 = 0 := by
        rw [asymNorm_apply]
        simp [mmgfWitnessR_apply]
      rw [h0i, h10, zero_mul, mul_zero, add_zero, Real.zero_rpow (by norm_num [s])]
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, he₀_vec]
    fin_cases i
    · simp [hP00]
    · simp [hPi0 1 (by decide)]
    · simp [hPi0 2 (by decide)]
  have hmin_le : minEigenvalue hP ≤ 0 := by
    let v : Fin 3 → ℝ := ![0, 1, -1]
    have hPv : P *ᵥ v = 0 := by
      have hasym_eq : ∀ u : Fin 2, asymNorm mmgfWitnessR α u 1 = asymNorm mmgfWitnessR α u 2 := by
        intro u
        have hcol : colDegree mmgfWitnessR 1 = colDegree mmgfWitnessR 2 := by
          simp [colDegree_apply, Fin.sum_univ_two, mmgfWitnessR_apply]
        have hR : mmgfWitnessR u 1 = mmgfWitnessR u 2 := by
          fin_cases u <;> simp [mmgfWitnessR_apply]
        rw [asymNorm_apply, asymNorm_apply, hR, hcol]
      have hPeq : ∀ i : Fin 3, P i 1 = P i 2 := by
        intro i
        change interactionGraph mmgfWitnessR α s i 1 = interactionGraph mmgfWitnessR α s i 2
        simp only [interactionGraph_apply, interactionRawGraph_apply, Fin.sum_univ_two, hasym_eq]
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp [v, hPeq i]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
    have hray := hP.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin y
    have hnorm : ‖y‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [y, v]
      norm_num
    have hquad : ⟪y, P.toEuclideanLin y⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change v ⬝ᵥ (P *ᵥ v) = 0
      rw [hPv, dotProduct_zero]
    rw [hnorm, hquad, ← minEigenvalue_def hP] at hray
    linarith
  have hpoly_e₀ :
      polyFilterMatrix hP 3 mmgfWitnessCoeff *ᵥ e₀ =
        (∑ k ∈ Finset.Icc 1 3,
          (mmgfWitnessCoeff k / (spectralSpan hP) ^ (k - 1)) *
            (1 - minEigenvalue hP) ^ k) • e₀ := by
    rw [polyFilterMatrix_def, Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec]
    have hsub : (P - minEigenvalue hP • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ e₀ =
        (1 - minEigenvalue hP) • e₀ := by
      rw [Matrix.sub_mulVec, hPe₀, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul, one_smul]
    rw [pow_mulVec_eq_smul _ e₀ (1 - minEigenvalue hP) hsub k, smul_smul]
  have hc_pos : 0 < ∑ k ∈ Finset.Icc 1 3,
      (mmgfWitnessCoeff k / (spectralSpan hP) ^ (k - 1)) * (1 - minEigenvalue hP) ^ k := by
    have hmu : 0 < 1 - minEigenvalue hP := by linarith
    have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ht1 : 0 < (mmgfWitnessCoeff 1 / (spectralSpan hP) ^ (1 - 1)) *
        (1 - minEigenvalue hP) ^ 1 := by
      simp [mmgfWitnessCoeff_apply]
      linarith
    have ht2 : 0 ≤ (mmgfWitnessCoeff 2 / (spectralSpan hP) ^ (2 - 1)) *
        (1 - minEigenvalue hP) ^ 2 := by
      have hc2 : 0 ≤ mmgfWitnessCoeff 2 := by simp; norm_num
      exact mul_nonneg (div_nonneg hc2 (pow_nonneg hspan_R.le _)) (pow_nonneg hmu.le _)
    have ht3 : 0 ≤ (mmgfWitnessCoeff 3 / (spectralSpan hP) ^ (3 - 1)) *
        (1 - minEigenvalue hP) ^ 3 := by
      have hc3 : 0 ≤ mmgfWitnessCoeff 3 := by simp; norm_num
      exact mul_nonneg (div_nonneg hc3 (pow_nonneg hspan_R.le _)) (pow_nonneg hmu.le _)
    linarith
  have hscore_pos : 0 < e₀ ⬝ᵥ
      mmgfScore mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3 mmgfWitnessCoeff β γ 0 := by
    have hsym_score :
        mmgfScore mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3 mmgfWitnessCoeff β γ 0 =
          mmgfFilter mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3
            mmgfWitnessCoeff β γ *ᵥ e₀ := by
      rw [mmgfScore_def, ← Matrix.vecMul_transpose,
        (isSymm_mmgfFilter mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3
          mmgfWitnessCoeff β γ).eq]
    rw [hsym_score, mmgfFilter_eq_sum, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hpoly_e₀, dotProduct_smul, smul_eq_mul]
    have he₀_norm : e₀ ⬝ᵥ e₀ = 1 := by
      rw [he₀_vec, dotProduct, Fin.sum_univ_three]
      norm_num
    have htxt_psd := posSemidef_polyFilterMatrix_of_nonneg
      (isHermitian_modalityGraph mmgfWitnessXtxt 2 α s) hcoeff_nn
    have himg_psd := posSemidef_polyFilterMatrix_of_nonneg
      (isHermitian_modalityGraph mmgfWitnessXimg 2 α s) hcoeff_nn
    have htxt_nn : 0 ≤ e₀ ⬝ᵥ
        (polyFilterMatrix (isHermitian_modalityGraph mmgfWitnessXtxt 2 α s) 3
          mmgfWitnessCoeff *ᵥ e₀) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp htxt_psd).2 e₀
    have himg_nn : 0 ≤ e₀ ⬝ᵥ
        (polyFilterMatrix (isHermitian_modalityGraph mmgfWitnessXimg 2 α s) 3
          mmgfWitnessCoeff *ᵥ e₀) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp himg_psd).2 e₀
    rw [he₀_norm, mul_one]
    nlinarith [show (0 : ℝ) ≤ β by norm_num [β], show (0 : ℝ) ≤ γ by norm_num [γ]]
  have hscore_ne : mmgfScore mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3
      mmgfWitnessCoeff β γ 0 ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hscore_pos
    exact lt_irrefl _ hscore_pos
  have hfilter_ne : mmgfFilter mmgfWitnessR mmgfWitnessXtxt mmgfWitnessXimg α s 2 3
      mmgfWitnessCoeff β γ ≠ 0 := by
    intro hzero
    apply hscore_ne
    rw [mmgfScore_def, hzero, Matrix.vecMul_zero]
  exact ⟨hspan_R, hspan_txt, hspan_img, hpsd, hfilter_ne, hscore_ne⟩

end ConcreteWitness

end Papers.arxiv_2503_04406

end

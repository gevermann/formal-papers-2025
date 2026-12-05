module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John M. Mango and Ronald Katende, "Preserving Extreme Singular Values with One Oblivious Sketch",
arXiv:2511.12802 (v1), https://arxiv.org/abs/2511.12802v1, arXiv math.NA (2025). Original paper
copyright (c) 2025 John M. Mango, Ronald Katende, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Conjecture
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Preliminaries and the Single-Sketch Extreme-Values Conjecture

This module formalizes Section 1 and Section 1.1 of John M. Mango and Ronald Katende,
*Preserving Extreme Singular Values with One Oblivious Sketch* (`arXiv:2511.12802v1`):

1. **Single-Sketch Extreme-Values Conjecture and Condition-Number Consequences**:
   unpacks `Matrix.SingleSketchExtremeValuesConjecture` and derives its implied rank preservation,
   smallest-positive singular-value identification, and uniform constant-factor control of the
   rank-relative condition number `Matrix.rankCondNumber` (`(c₁ / C₂) * κ_r(A) ≤ κ_r(S * A) ≤
   (C₁ / c₂) * κ_r(A)`) with probability at least `1 - δ`.
2. **Oblivious Subspace Embedding Equivalence**: connects the paper's range-form OSE formulation
   over every rank-`r` matrix `A : Matrix (Fin m) (Fin n) ℝ` to
   `Matrix.IsObliviousSubspaceEmbedding μ r ε δ` whenever `r ≤ min m n`.
3. **Concrete Non-Vacuity Witness**: provides a `Fin 2 × Fin 2` witness exhibiting
   `rankCondNumber` and `IsNormSubspaceEmbedding` on non-degenerate matrices.

## Main declarations

- `Papers.arxiv_2511_12802.singleSketchExtremeValues_implies_rank_and_minPosSingularValue`
- `Papers.arxiv_2511_12802.singleSketchExtremeValues_implies_rankCondNumber_bounds`
- `Papers.arxiv_2511_12802.isObliviousSubspaceEmbedding_iff_forall_matrix_range`
- `Papers.arxiv_2511_12802.singleSketchExtremeValues_rankCondNumber_witness_fin_two`

## Source correspondence

- `preprint.tex` (`arXiv:2511.12802v1`), Section 1 and Section 1.1:
  - Conjecture (Single Sketch Extreme Values) & Contributions item 1:
    `Matrix.SingleSketchExtremeValuesConjecture`,
    `Papers.arxiv_2511_12802.singleSketchExtremeValues_implies_rank_and_minPosSingularValue`,
    `Papers.arxiv_2511_12802.singleSketchExtremeValues_implies_rankCondNumber_bounds`.
  - Section 1.1 OSE display:
    `Papers.arxiv_2511_12802.isObliviousSubspaceEmbedding_iff_forall_matrix_range`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_12802

open Matrix MeasureTheory

section ConjectureImplications

/-- Assuming `Matrix.SingleSketchExtremeValuesConjecture`, for every `(m, n, r, s)` satisfying
`1 ≤ r ≤ min m n` and `s ≥ C * r * log (r + 1)`, the guaranteed oblivious sketch `μ` preserves
rank `r`, identifies `σ_{r-1}(S * A) = (S * A).minPosSingularValue`, and preserves both extreme
singular values within `[c₁, C₁]` and `[c₂, C₂]` with probability at least `1 - δ`. -/
theorem singleSketchExtremeValues_implies_rank_and_minPosSingularValue
    (hconj : SingleSketchExtremeValuesConjecture) :
    ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
      0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
      ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n → C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
        ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
          ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
            1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
              (S * A).rank = r ∧
                (S * A).minPosSingularValue = (toEuclideanLin (S * A)).singularValues (r - 1) ∧
                c₁ * (toEuclideanLin A).singularValues 0 ≤
                  (toEuclideanLin (S * A)).singularValues 0 ∧
                (toEuclideanLin (S * A)).singularValues 0 ≤
                  C₁ * (toEuclideanLin A).singularValues 0 ∧
                c₂ * A.minPosSingularValue ≤ (S * A).minPosSingularValue ∧
                (S * A).minPosSingularValue ≤ C₂ * A.minPosSingularValue} := by
  obtain ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ1, hmain⟩ :=
    SingleSketchExtremeValuesConjecture.exists_rank_and_minPosSingularValue_preserving hconj
  refine ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ1,
    fun m n r s hr hrm hs ↦ ?_⟩
  obtain ⟨μ, hprob, hA⟩ := hmain m n r s hr hrm hs
  refine ⟨μ, hprob, fun A hAr ↦ (hA A hAr).trans (measureReal_mono fun S hS ↦ ?_)⟩
  rcases hS with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, ?_, h2, h3, h4, h5⟩
  rw [minPosSingularValue_def, h1]

/-- Assuming `Matrix.SingleSketchExtremeValuesConjecture`, for every rank-`r` matrix
`A : Matrix (Fin m) (Fin n) ℝ` (`1 ≤ r ≤ min m n`) and `s ≥ C * r * log (r + 1)`, the guaranteed
oblivious sketch `μ` satisfies `(c₁ / C₂) * κ_r(A) ≤ κ_r(S * A) ≤ (C₁ / c₂) * κ_r(A)` with
probability at least `1 - δ`. -/
theorem singleSketchExtremeValues_implies_rankCondNumber_bounds
    (hconj : SingleSketchExtremeValuesConjecture) :
    ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
      0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
      ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n → C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
        ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
          ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
            1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
              (S * A).rank = r ∧
                (c₁ / C₂) * A.rankCondNumber ≤ (S * A).rankCondNumber ∧
                (S * A).rankCondNumber ≤ (C₁ / c₂) * A.rankCondNumber} :=
  SingleSketchExtremeValuesConjecture.exists_rankCondNumber_sandwich hconj

end ConjectureImplications

section OSEBridge

private lemma exists_rank_matrix_range_eq {m n r : ℕ} (hrn : r ≤ n)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hW : Module.finrank ℝ W = r) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      A.rank = r ∧ LinearMap.range A.toEuclideanLin = W := by
  let e : OrthonormalBasis (Fin r) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let A : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if h : (j : ℕ) < r then (e ⟨j, h⟩ : EuclideanSpace ℝ (Fin m)).ofLp i else 0
  have hA_apply (x : EuclideanSpace ℝ (Fin n)) :
      A.toEuclideanLin x =
        ∑ k : Fin r, x.ofLp (Fin.castLE hrn k) • (e k : EuclideanSpace ℝ (Fin m)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun j : Fin n ↦ (j : ℕ) < r)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(j : ℕ) < r),
        (if h : (j : ℕ) < r then (e ⟨j, h⟩ : EuclideanSpace ℝ (Fin m)).ofLp i else 0) *
          x.ofLp j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : ¬(j : ℕ) < r := (Finset.mem_filter.mp hj).2
      simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k _
      refine ⟨Fin.castLE hrn k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, ?_⟩
      ext
      rfl
    · intro j hj
      have hjr : (j : ℕ) < r := (Finset.mem_filter.mp hj).2
      simp [hjr, mul_comm]
  have hrange : LinearMap.range A.toEuclideanLin = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hA_apply]
      exact Submodule.sum_mem W fun k _ ↦ W.smul_mem _ (e k).2
    · intro w hw
      refine ⟨WithLp.toLp 2 (fun j : Fin n ↦
        if h : (j : ℕ) < r then e.repr ⟨w, hw⟩ ⟨j, h⟩ else 0), ?_⟩
      rw [hA_apply]
      have hrepr : (⟨w, hw⟩ : W) = ∑ k : Fin r, e.repr ⟨w, hw⟩ k • e k :=
        (e.sum_repr ⟨w, hw⟩).symm
      have hval := congrArg Subtype.val hrepr.symm
      simpa using hval
  have hrank : A.rank = r := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange, hW]
  exact ⟨A, hrank, hrange⟩

/-- Equivalence between the matrix-range OSE condition over all rank-`r` matrices
`A : Matrix (Fin m) (Fin n) ℝ` (`r ≤ min m n`) and `Matrix.IsObliviousSubspaceEmbedding μ r ε δ`.
-/
theorem isObliviousSubspaceEmbedding_iff_forall_matrix_range {s m n r : ℕ}
    (hr : r ≤ min m n) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ) :
    IsObliviousSubspaceEmbedding μ r ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
            ∀ x : EuclideanSpace ℝ (Fin n),
              (1 - ε) * ‖A.toEuclideanLin x‖ ≤ ‖(S * A).toEuclideanLin x‖ ∧
                ‖(S * A).toEuclideanLin x‖ ≤ (1 + ε) * ‖A.toEuclideanLin x‖} := by
  have hpred : ∀ (A : Matrix (Fin m) (Fin n) ℝ),
      {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} =
      {S : Matrix (Fin s) (Fin m) ℝ |
        (0 ≤ ε ∧ ε < 1) ∧
          ∀ x : EuclideanSpace ℝ (Fin n),
            (1 - ε) * ‖A.toEuclideanLin x‖ ≤ ‖(S * A).toEuclideanLin x‖ ∧
              ‖(S * A).toEuclideanLin x‖ ≤ (1 + ε) * ‖A.toEuclideanLin x‖} := by
    intro A
    ext S
    rw [Set.mem_ofPred_eq, isNormSubspaceEmbedding_iff, Set.mem_ofPred_eq, ← and_assoc]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h x
      have hcomp : S.toEuclideanLin (A.toEuclideanLin x) = (S * A).toEuclideanLin x := by
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [← hcomp]
      exact h (A.toEuclideanLin x) ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩
      have hcomp : S.toEuclideanLin (A.toEuclideanLin x) = (S * A).toEuclideanLin x := by
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp]
      exact h x
  constructor
  · intro hμ
    refine ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg, hμ.eps_lt_one, hμ.delta_nonneg,
      hμ.delta_le_one, fun A hAr ↦ ?_⟩
    have hrankW : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = r := by
      rw [← A.rank_eq_finrank_range_toEuclideanLin, hAr]
    have hprob := hμ.prob_subspace_ge hrankW
    rw [hpred A] at hprob
    convert hprob using 2
    ext S
    simp [hμ.eps_nonneg, hμ.eps_lt_one]
  · rintro ⟨hprob, hε0, hε1, hδ0, hδ1, hmat⟩
    refine ⟨hprob, hε0, hε1, hδ0, hδ1, fun W hW ↦ ?_⟩
    obtain ⟨A, hAr, hrange⟩ := exists_rank_matrix_range_eq (le_trans hr (min_le_right _ _)) W hW
    have hA := hmat A hAr
    rw [← hrange]
    rw [hpred A]
    simpa [hε0, hε1] using hA

end OSEBridge

section Witness

/-- Concrete `Fin 2` non-vacuity witness illustrating `Matrix.rankCondNumber` on a well-conditioned
rank-2 matrix (`diagonal ![3, 1]`) and `Matrix.IsNormSubspaceEmbedding` on `1 : Matrix (Fin 2)
(Fin 2) ℝ`. -/
theorem singleSketchExtremeValues_rankCondNumber_witness_fin_two :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 2 ∧
      A.rankCondNumber = 3 ∧
      S.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) (1 / 4) ∧
      (S * A).rank = 2 ∧
      (S * A).rankCondNumber = 3 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  have hdiag := rankCondNumber_diagonal_three_one_fin_two
  have hrank : A.rank = 2 := by
    have hinj : Function.Injective A.toEuclideanLin := by
      intro x y hxy
      apply WithLp.ofLp_injective 2
      have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hdiag.1
      have hm := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ A⁻¹ *ᵥ z.ofLp) hxy
      simpa [A, toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet] using hm
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hinj,
      finrank_euclideanSpace_fin]
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsNormSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin) (1 / 4) :=
    isNormSubspaceEmbedding_one (by norm_num) (by norm_num)
  exact ⟨A, 1, hrank, hdiag.2.1, hS, by simpa using hrank, by simpa using hdiag.2.1⟩

end Witness

end Papers.arxiv_2511_12802

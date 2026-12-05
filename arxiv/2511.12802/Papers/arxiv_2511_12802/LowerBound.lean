module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John M. Mango and Ronald Katende, "Preserving Extreme Singular Values with One Oblivious Sketch",
arXiv:2511.12802 (v1), https://arxiv.org/abs/2511.12802v1, arXiv math.NA (2025). Original paper
copyright (c) 2025 John M. Mango, Ronald Katende, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Balancing
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.LowerBound

import Mathlib.Analysis.Asymptotics.Defs
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Oblivious Lower Bound for Extreme Singular Values and Counterexamples (Theorem 2)

This module formalizes Section 2.2 (Impossibility Route, Theorem 2) of John M. Mango and Ronald
Katende, *Preserving Extreme
Singular Values with One Oblivious Sketch* (`arXiv:2511.12802v1`), together with compiling
counterexamples for the missing hypotheses in its printed statement, the repaired theorem, the
`s = o(r / ε²)` impossibility corollary, and concrete Gaussian non-vacuity witnesses:

1. **Counterexamples for the printed Theorem 2**:
   - `Papers.arxiv_2511_12802.thm2_unbounded_eps_counterexample`: for every `c₀ > 0`, taking
     `m = n = s = 2`, `r = 1`, `δ = 1 / 4`, `ε = min (1 / 4) (√(c₀ / 4))`, and
     `μ = Measure.dirac 1`, `μ` preserves all singular values of every rank-1 `2 × 2` matrix with
     probability `1 ≥ 1 - δ`, while `s = 2 < c₀ * ((r + log (1 / δ)) / ε ^ 2)`. Thus the ambient
     cap `min m ...` is essential.
   - `Papers.arxiv_2511_12802.thm2_zero_rank_counterexample`: for every `c₀ > 0`, at `r = 0`,
     `m = n = 2`, `s = 0`, `ε = 1 / 4`, `δ = 1 / 10`, `Measure.dirac 0` satisfies the empty
     `∀ i : Fin 0` hypothesis while `s = 0 < c₀ * min m ((0 + log (1 / δ)) / ε ^ 2)`. Thus
     `1 ≤ r` is essential.
   - `Papers.arxiv_2511_12802.thm2_over_rank_counterexample`: for every `c₀ > 0`, at
     `m = n = 1`, `r = 2`, `s = 0`, `ε = 1 / 4`, `δ = 1 / 10`, `Measure.dirac 0` satisfies the
     rank-`r` singular-value hypothesis vacuously (`min m n < r`) while
     `s = 0 < c₀ * min m ((r + log (1 / δ)) / ε ^ 2)`. Thus `r ≤ min m n` is essential.
2. **Singular-Value Preservation to OSE Reduction**
   (`isObliviousSubspaceEmbedding_of_forall_rank_singularValues_preserving`):
   Proves under standard Lean axioms that any distribution `μ` preserving the first `r` singular
   values of every rank-`r` matrix `A : Matrix (Fin m) (Fin n) ℝ` within `[1 - ε, 1 + ε]` with
   probability at least `1 - δ` (`r ≤ min m n`) is an `(r, ε, δ)`-oblivious subspace embedding via
   `A = U * Vᵀ`.
3. **Repaired Theorem 2 and `s = o(r / ε²)` Impossibility Corollary**:
   - `Papers.arxiv_2511_12802.thm2_impossible_grassmann_repaired` and
     `Papers.arxiv_2511_12802.thm2_impossible_grassmann_subambient` combine the reduction with
     `Matrix.nelsonNguyen_obliviousSubspaceEmbedding_lowerBound` and its sub-ambient corollary to
     yield `c₀ * min m ((r + log (1 / δ)) / ε ^ 2) ≤ s`.
   - `Papers.arxiv_2511_12802.thm2_no_little_o_sketch` derives the `s = o(r / ε²)` impossibility
     corollary (`preprint.tex:388`).
   - `Papers.arxiv_2511_12802.thm2_nonvacuity_witness` and
     `Papers.arxiv_2511_12802.thm2_subambient_nonvacuity_witness` instantiate joint satisfiability
     with `Matrix.scaledGaussianMatrixMeasure` (at `m = 2` and sub-ambient `m = 200`) and
     concrete asymptotic schedules.

## Main declarations

- `Papers.arxiv_2511_12802.thm2_unbounded_eps_counterexample`
- `Papers.arxiv_2511_12802.thm2_zero_rank_counterexample`
- `Papers.arxiv_2511_12802.thm2_over_rank_counterexample`
- `Papers.arxiv_2511_12802.isObliviousSubspaceEmbedding_of_forall_rank_singularValues_preserving`
- `Papers.arxiv_2511_12802.thm2_impossible_grassmann_repaired`
- `Papers.arxiv_2511_12802.thm2_impossible_grassmann_subambient`
- `Papers.arxiv_2511_12802.thm2_no_little_o_sketch`
- `Papers.arxiv_2511_12802.thm2_nonvacuity_witness`
- `Papers.arxiv_2511_12802.thm2_subambient_nonvacuity_witness`

## Source correspondence

- `preprint.tex` (`arXiv:2511.12802v1`), Section 2.2:
  - Theorem 2 (`\label{thm:impossible-grassmann}`, lines 373–445):
    `isObliviousSubspaceEmbedding_of_forall_rank_singularValues_preserving`,
    `Papers.arxiv_2511_12802.thm2_impossible_grassmann_repaired`,
    `Papers.arxiv_2511_12802.thm2_impossible_grassmann_subambient`,
    `Papers.arxiv_2511_12802.thm2_no_little_o_sketch`.

## Formalization Notes

In `preprint.tex` (`arXiv:2511.12802v1`, Section 2.2, Theorem 2, lines 373–445), the printed
statement omits the rank range
`1 ≤ r ≤ min m n` (used in `preprint.tex:400` to form `U ∈ ℝ^{m × r}` and `V ∈ ℝ^{n × r}` with
orthonormal columns) and omits the ambient cap `min m ...` in
`s ≥ c₀ * min m ((r + log (1 / δ)) / ε ^ 2)`. Both omissions are witnessed by
`Papers.arxiv_2511_12802.thm2_unbounded_eps_counterexample`,
`Papers.arxiv_2511_12802.thm2_zero_rank_counterexample`, and
`Papers.arxiv_2511_12802.thm2_over_rank_counterexample`, and repaired in
`Papers.arxiv_2511_12802.thm2_impossible_grassmann_repaired`,
`Papers.arxiv_2511_12802.thm2_impossible_grassmann_subambient`, and
`Papers.arxiv_2511_12802.thm2_no_little_o_sketch`.
-/

@[expose] public section

namespace Papers.arxiv_2511_12802

open Matrix MeasureTheory

section Theorem2Counterexamples

/-- Counterexample showing that dropping the ambient cap `min m ...` from the oblivious
singular-value preservation lower bound fails for every `c₀ > 0`: at `m = n = s = 2`, `r = 1`,
`δ = 1 / 4`, `μ = Measure.dirac 1`, and `ε = min (1 / 4) (√(c₀ / 4))`, `μ` preserves all singular
values of every rank-1 matrix in `Matrix (Fin 2) (Fin 2) ℝ` with probability `1 ≥ 1 - δ`, yet
`s < c₀ * ((r + log (1 / δ)) / ε ^ 2)`. -/
theorem thm2_unbounded_eps_counterexample (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ (m n s r : ℕ) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ),
      1 ≤ r ∧ r ≤ min m n ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 3 ∧
      IsProbabilityMeasure μ ∧
      (∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = r →
        1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
          ∀ i : Fin r,
            (1 - ε) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + ε) * A.toEuclideanLin.singularValues i}) ∧
      (s : ℝ) < c₀ * (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) := by
  let ε : ℝ := min (1 / 4) (Real.sqrt (c₀ / 4))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hε_le_fourth : ε ≤ 1 / 4 := min_le_left _ _
  have hε12 : ε < 1 / 2 := hε_le_fourth.trans_lt (by norm_num)
  have hε_sq : ε ^ 2 ≤ c₀ / 4 := by
    have hle : ε ≤ Real.sqrt (c₀ / 4) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hε0.le hle 2
    rwa [Real.sq_sqrt (by linarith)] at hsq
  let μ : Measure (Matrix (Fin 2) (Fin 2) ℝ) := Measure.dirac 1
  have hprob : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.rank = 1 →
      1 - (1 / 4 : ℝ) ≤ μ.real {S : Matrix (Fin 2) (Fin 2) ℝ |
        ∀ i : Fin 1,
          (1 - ε) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * A.toEuclideanLin.singularValues i} := by
    intro A _
    have hset : {S : Matrix (Fin 2) (Fin 2) ℝ |
        ∀ i : Fin 1,
          (1 - ε) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * A.toEuclideanLin.singularValues i} ⊇ {(1 : Matrix (Fin 2) (Fin 2) ℝ)} := by
      intro S hS
      rw [Set.mem_singleton_iff] at hS
      subst hS
      intro i
      rw [Matrix.one_mul]
      have hnn : 0 ≤ A.toEuclideanLin.singularValues i := LinearMap.singularValues_nonneg _ _
      exact ⟨by nlinarith, by nlinarith⟩
    have hdirac : μ.real {(1 : Matrix (Fin 2) (Fin 2) ℝ)} = 1 := by
      rw [Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ENNReal.toReal_one]
    have hle : μ.real {(1 : Matrix (Fin 2) (Fin 2) ℝ)} ≤ μ.real _ :=
      measureReal_mono hset
    linarith
  have hlog_pos : 0 < Real.log (1 / (1 / 4 : ℝ)) := Real.log_pos (by norm_num)
  have hc_div : 4 ≤ c₀ / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    linarith
  have hlt : (2 : ℝ) < c₀ * ((((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ))) / ε ^ 2) := by
    have h1 : 1 ≤ ((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ)) := by norm_num; linarith
    have h2 : 4 ≤ c₀ * ((((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ))) / ε ^ 2) := by
      calc (4 : ℝ) ≤ c₀ / ε ^ 2 := hc_div
        _ = c₀ * (1 / ε ^ 2) := by ring
        _ ≤ c₀ * ((((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ))) / ε ^ 2) := by gcongr
    linarith
  exact ⟨2, 2, 2, 1, μ, ε, 1 / 4, le_rfl, by omega, hε0, hε12, by norm_num, by norm_num,
    inferInstance, hprob, hlt⟩

/-- Counterexample showing that dropping `1 ≤ r` from the oblivious singular-value preservation
lower bound fails for every `c₀ > 0`: at `r = 0`, `m = n = 2`, `s = 0`, `μ = Measure.dirac 0`
vacuously satisfies the `∀ i : Fin 0` singular-value condition while
`s = 0 < c₀ * min m ((0 + log (1 / δ)) / ε ^ 2)`. -/
theorem thm2_zero_rank_counterexample (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ (m n s : ℕ) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ),
      0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 3 ∧
      IsProbabilityMeasure μ ∧
      (∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = 0 →
        1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
          ∀ i : Fin 0,
            (1 - ε) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + ε) * A.toEuclideanLin.singularValues i}) ∧
      (s : ℝ) < c₀ * min (m : ℝ) (((0 : ℕ) + Real.log (1 / δ)) / ε ^ 2) := by
  let μ : Measure (Matrix (Fin 0) (Fin 2) ℝ) := Measure.dirac 0
  have hprob : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.rank = 0 →
      1 - (1 / 10 : ℝ) ≤ μ.real {S : Matrix (Fin 0) (Fin 2) ℝ |
        ∀ i : Fin 0,
          (1 - (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i} := by
    intro A _
    have huniv : {S : Matrix (Fin 0) (Fin 2) ℝ |
        ∀ i : Fin 0,
          (1 - (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i} = Set.univ := by
      ext S
      simp
    rw [huniv, probReal_univ]
    norm_num
  have hlog_pos : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have hmin_pos : 0 < min ((2 : ℕ) : ℝ) (((0 : ℕ) + Real.log (1 / (1 / 10 : ℝ))) / (1 / 4) ^ 2) :=
    lt_min (by norm_num) (by positivity)
  exact ⟨2, 2, 0, μ, 1 / 4, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    inferInstance, hprob, by simpa using mul_pos hc₀ hmin_pos⟩

/-- Counterexample showing that dropping `r ≤ min m n` from the oblivious singular-value
preservation lower bound fails for every `c₀ > 0`: at `m = n = 1`, `r = 2`, `s = 0`,
`ε = 1 / 4`, `δ = 1 / 10`, and `μ = Measure.dirac 0`, we have `min m n < r`, the singular-value
preservation hypothesis over rank-`r` `1 × 1` matrices holds vacuously (`1 - δ ≤ 1`), and
`s = 0 < c₀ * min m ((r + log (1 / δ)) / ε ^ 2)`. -/
theorem thm2_over_rank_counterexample (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ (m n s r : ℕ) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ),
      1 ≤ r ∧ min m n < r ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 3 ∧
      IsProbabilityMeasure μ ∧
      (∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = r →
        1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
          ∀ i : Fin r,
            (1 - ε) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + ε) * A.toEuclideanLin.singularValues i}) ∧
      (s : ℝ) < c₀ * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) := by
  let μ : Measure (Matrix (Fin 0) (Fin 1) ℝ) := Measure.dirac 0
  have hprob : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, A.rank = 2 →
      1 - (1 / 10 : ℝ) ≤ μ.real {S : Matrix (Fin 0) (Fin 1) ℝ |
        ∀ i : Fin 2,
          (1 - (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i} := by
    intro A hAr
    have hle : A.rank ≤ 1 := A.rank_le_height
    omega
  have hlog_pos : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have hmin_pos :
      0 < min ((1 : ℕ) : ℝ) ((((2 : ℕ) : ℝ) + Real.log (1 / (1 / 10 : ℝ))) / (1 / 4) ^ 2) :=
    lt_min (by norm_num) (by positivity)
  exact ⟨1, 1, 0, 2, μ, 1 / 4, 1 / 10, by omega, by omega, by norm_num, by norm_num,
    by norm_num, by norm_num, inferInstance, hprob, by simpa using mul_pos hc₀ hmin_pos⟩

end Theorem2Counterexamples

section ReductionAndRepairedTheoremTwo

private lemma exists_prefixOrthonormalCols {n r : ℕ} (hrn : r ≤ n) :
    ∃ V : Matrix (Fin n) (Fin r) ℝ, Vᵀ * V = 1 := by
  let V : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  refine ⟨V, ?_⟩
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ i : Fin n, Vᵀ j₁ i * V i j₂ =
      ∑ i : Fin n, if i = Fin.castLE hrn j₁ ∧ i = Fin.castLE hrn j₂ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [V, Matrix.transpose_apply, Matrix.of_apply, ← Fin.val_castLE hrn j₁,
      ← Fin.val_castLE hrn j₂, ← Fin.ext_iff]
    by_cases h1 : i = Fin.castLE hrn j₁ <;> simp [h1]
  rw [hsum]
  by_cases hj : j₁ = j₂
  · subst hj
    simp
  · have hne : Fin.castLE hrn j₁ ≠ Fin.castLE hrn j₂ :=
      fun h ↦ hj (Fin.castLE_injective hrn h)
    have hzero : ∀ i : Fin n,
        ¬(i = Fin.castLE hrn j₁ ∧ i = Fin.castLE hrn j₂) := fun i ⟨h1, h2⟩ ↦
      hne (h1.symm.trans h2)
    simp [hj, hzero]

private lemma isometry_toEuclideanLin_of_orthonormalCols {p q : ℕ}
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin q)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hq := Q.inner_toEuclideanLin_toEuclideanLin 1 x
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial, hQ] at hq
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq

/-- **Singular-Value Preservation to OSE Reduction (proved under standard Lean axioms)**:
if `r ≤ min m n`, `0 ≤ ε < 1`, `0 ≤ δ ≤ 1`, and a probability measure `μ` on
`Matrix (Fin s) (Fin m) ℝ` preserves the first `r` singular values of every rank-`r` matrix
`A : Matrix (Fin m) (Fin n) ℝ` within `[1 - ε, 1 + ε]` with probability at least `1 - δ`, then `μ`
is an `(r, ε, δ)`-oblivious subspace embedding. -/
theorem isObliviousSubspaceEmbedding_of_forall_rank_singularValues_preserving
    {s m n r : ℕ} (hrm : r ≤ min m n) {μ : Measure (Matrix (Fin s) (Fin m) ℝ)}
    (hμ : IsProbabilityMeasure μ) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hpres : ∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = r →
      1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
        ∀ i : Fin r,
          (1 - ε) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * A.toEuclideanLin.singularValues i}) :
    IsObliviousSubspaceEmbedding μ r ε δ := by
  rw [isObliviousSubspaceEmbedding_iff_orthonormal_cols]
  refine ⟨hμ, hε0, hε1, hδ0, hδ1, fun U hU ↦ ?_⟩
  obtain ⟨V, hV⟩ := exists_prefixOrthonormalCols (le_trans hrm (min_le_right _ _))
  let A : Matrix (Fin m) (Fin n) ℝ := U * Vᵀ
  let U_iso : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨U.toEuclideanLin, isometry_toEuclideanLin_of_orthonormalCols hU⟩
  let V_iso : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨V.toEuclideanLin, isometry_toEuclideanLin_of_orthonormalCols hV⟩
  have hVadj : LinearMap.adjoint V_iso.toLinearMap = Vᵀ.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  have hA_lin : A.toEuclideanLin =
      U_iso.toLinearMap ∘ₗ (LinearMap.id ∘ₗ LinearMap.adjoint V_iso.toLinearMap) := by
    rw [hVadj, LinearMap.id_comp]
    simp [A, U_iso, toEuclideanLin, toLpLin_mul_same]
  have hid_sv : ∀ k : ℕ,
      (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin r)).singularValues k = if k < r then 1 else 0 := by
    intro k
    have hid_le : ∀ j : ℕ, (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin r)).singularValues j ≤ 1 := fun j ↦ by
      have h0 := (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin r)).singularValues_antitone (Nat.zero_le j)
      have htop : (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin r)).singularValues 0 ≤ 1 := by
        have h1id : (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin r)) = (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin := by
          simp [toEuclideanLin, toLpLin_one]
        rw [h1id, ← l2_opNorm_eq_singularValues_zero]
        exact Matrix.l2_opNorm_one_le
      exact h0.trans htop
    split_ifs with hk
    · refine le_antisymm (hid_le k) ?_
      let I : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) := LinearMap.id
      have hle : k < Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
        simpa [finrank_euclideanSpace_fin] using hk
      have hmem : I.rightSingularBasis ⟨k, hle⟩ ∈
          I.rightSingularBasis.spanIndices {j | k ≤ (j : ℕ)} :=
        OrthonormalBasis.mem_spanIndices_of_mem _ (show k ≤ (⟨k, hle⟩ : Fin _).1 from le_rfl)
      have hge := I.norm_apply_le_singularValues_mul_norm hmem
      rw [OrthonormalBasis.norm_eq_one, mul_one, LinearMap.id_apply,
        OrthonormalBasis.norm_eq_one] at hge
      exact hge
    · refine LinearMap.singularValues_of_finrank_le _ ?_
      rw [finrank_euclideanSpace_fin]
      omega
  have hA_sv : ∀ k : ℕ, A.toEuclideanLin.singularValues k = if k < r then 1 else 0 := fun k ↦ by
    rw [hA_lin, LinearMap.singularValues_linearIsometry_comp,
      LinearMap.singularValues_comp_adjoint_linearIsometry, hid_sv]
  have hA_rank : A.rank = r := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have h_inj : Function.Injective U.toEuclideanLin := U_iso.injective
    have hV_surj : Function.Surjective Vᵀ.toEuclideanLin := by
      intro x
      refine ⟨V.toEuclideanLin x, ?_⟩
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← toEuclideanLin, hV]
      simp [toEuclideanLin, toLpLin_one]
    have hrange : LinearMap.range A.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
      rw [show A.toEuclideanLin = U.toEuclideanLin ∘ₗ Vᵀ.toEuclideanLin by
        simp [A, toEuclideanLin, toLpLin_mul_same], LinearMap.range_comp,
        LinearMap.range_eq_top.mpr hV_surj, Submodule.map_top]
    rw [hrange, LinearMap.finrank_range_of_inj h_inj, finrank_euclideanSpace_fin]
  have hSA_sv : ∀ (S : Matrix (Fin s) (Fin m) ℝ) (k : ℕ),
      (S * A).toEuclideanLin.singularValues k = (S * U).toEuclideanLin.singularValues k :=
    fun S k ↦ by
    have hlin : (S * A).toEuclideanLin =
        (S * U).toEuclideanLin ∘ₗ LinearMap.adjoint V_iso.toLinearMap := by
      rw [hVadj]
      simp [A, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_assoc]
    rw [hlin, LinearMap.singularValues_comp_adjoint_linearIsometry]
  have hsub : {S : Matrix (Fin s) (Fin m) ℝ |
        ∀ i : Fin r,
          (1 - ε) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * A.toEuclideanLin.singularValues i} ⊆
      {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} := by
    intro S hS
    have hU' : Uᴴ * U = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hU
    rw [Set.mem_ofPred_eq, isNormSubspaceEmbedding_range_iff_singularValues (Θ := S) hU']
    refine ⟨hε0, hε1, fun i ↦ ?_⟩
    have hi := hS (Fin.cast (Fintype.card_fin r) i)
    have hlt : (i : ℕ) < r := i.isLt.trans_eq (Fintype.card_fin r)
    rw [hA_sv _, hSA_sv S _, Fin.val_cast] at hi
    rw [show (if (i : ℕ) < r then (1 : ℝ) else 0) = 1 from by simp [hlt]] at hi
    simpa [mul_one] using hi
  exact (hpres A hA_rank).trans (measureReal_mono hsub)

/-- **Oblivious Lower Bound for Extreme Singular Values**: there exists an absolute constant
`c₀ > 0` such that for all `1 ≤ r ≤ min m n`, `0 < ε < 1 / 2`, `0 < δ < 1 / 3`, and every
probability measure `μ` on `Matrix (Fin s) (Fin m) ℝ` preserving the first `r` singular values of
every rank-`r` matrix `A : Matrix (Fin m) (Fin n) ℝ` within `[1 - ε, 1 + ε]` with probability at
least `1 - δ`, one has `c₀ * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ)`. -/
theorem thm2_impossible_grassmann_repaired :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {m n s r : ℕ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ},
        1 ≤ r → r ≤ min m n → 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 3 →
        IsProbabilityMeasure μ →
        (∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = r →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
            ∀ i : Fin r,
              (1 - ε) * A.toEuclideanLin.singularValues i ≤
                  (S * A).toEuclideanLin.singularValues i ∧
                (S * A).toEuclideanLin.singularValues i ≤
                  (1 + ε) * A.toEuclideanLin.singularValues i}) →
          c₀ * min (m : ℝ) (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ) := by
  rcases nelsonNguyen_obliviousSubspaceEmbedding_lowerBound with ⟨c₀, hc₀, hbound⟩
  refine ⟨c₀, hc₀, fun {m n s r μ ε δ} hr hrm hε0 hε1 hδ0 hδ1 hμ hpres ↦ ?_⟩
  have hOSE : IsObliviousSubspaceEmbedding μ r ε δ :=
    isObliviousSubspaceEmbedding_of_forall_rank_singularValues_preserving
      hrm hμ hε0.le (hε1.trans (by norm_num)) hδ0.le (by linarith) hpres
  exact hbound hr (le_trans hrm (min_le_left _ _)) hε0 hε1 hδ0 hδ1 hOSE

/-- **Oblivious Lower Bound for Extreme Singular Values (Sub-Ambient Regime)**: whenever
`((r : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (m : ℝ)`, the lower bound simplifies to
`c₀ * (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ)`. -/
theorem thm2_impossible_grassmann_subambient :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {m n s r : ℕ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ},
        1 ≤ r → r ≤ min m n → 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 3 →
        ((r : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (m : ℝ) →
        IsProbabilityMeasure μ →
        (∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = r →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
            ∀ i : Fin r,
              (1 - ε) * A.toEuclideanLin.singularValues i ≤
                  (S * A).toEuclideanLin.singularValues i ∧
                (S * A).toEuclideanLin.singularValues i ≤
                  (1 + ε) * A.toEuclideanLin.singularValues i}) →
          c₀ * (((r : ℝ) + Real.log (1 / δ)) / ε ^ 2) ≤ (s : ℝ) := by
  rcases nelsonNguyen_obliviousSubspaceEmbedding_lowerBound_of_le_dim with ⟨c₀, hc₀, hbound⟩
  refine ⟨c₀, hc₀, fun {m n s r μ ε δ} hr hrm hε0 hε1 hδ0 hδ1 hdim hμ hpres ↦ ?_⟩
  have hOSE : IsObliviousSubspaceEmbedding μ r ε δ :=
    isObliviousSubspaceEmbedding_of_forall_rank_singularValues_preserving
      hrm hμ hε0.le (hε1.trans (by norm_num)) hδ0.le (by linarith) hpres
  exact hbound hr (le_trans hrm (min_le_left _ _)) hε0 hε1 hδ0 hδ1 hdim hOSE

/-- **Impossibility of `s = o(r / ε²)` Oblivious Singular-Value Sketches** (`preprint.tex:388`):
for any fixed `δ ∈ (0, 1 / 3)` and parameter sequences `(m, n, r, s, ε)` in the sub-ambient
regime `1 ≤ r k ≤ min (m k) (n k)`, `0 < ε k < 1 / 2`, and
`((r k : ℝ) + Real.log (1 / δ)) / (ε k) ^ 2 ≤ (m k : ℝ)`, if `s k = o(r k / (ε k) ^ 2)` as
`k → ∞`, then no sequence of probability distributions `μ_k` on `Matrix (Fin (s k)) (Fin (m k)) ℝ`
can preserve all `r k` singular values of every rank-`(r k)` matrix within `[1 - ε k, 1 + ε k]`
with probability at least `1 - δ` for all `k`. -/
theorem thm2_no_little_o_sketch {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (m n r s : ℕ → ℕ) (ε : ℕ → ℝ)
    (hr_lo : ∀ k, 1 ≤ r k) (hr_hi : ∀ k, r k ≤ min (m k) (n k))
    (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k < 1 / 2)
    (hdim : ∀ k, ((r k : ℝ) + Real.log (1 / δ)) / (ε k) ^ 2 ≤ (m k : ℝ))
    (ho : (fun k ↦ (s k : ℝ)) =o[Filter.atTop] fun k ↦ (r k : ℝ) / (ε k) ^ 2) :
    ¬ ∀ k, ∃ μ : Measure (Matrix (Fin (s k)) (Fin (m k)) ℝ),
      IsProbabilityMeasure μ ∧
      ∀ A : Matrix (Fin (m k)) (Fin (n k)) ℝ, A.rank = r k →
        1 - δ ≤ μ.real {S : Matrix (Fin (s k)) (Fin (m k)) ℝ |
          ∀ i : Fin (r k),
            (1 - ε k) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + ε k) * A.toEuclideanLin.singularValues i} := by
  intro hforall
  obtain ⟨c₀, hc₀, hbound⟩ := thm2_impossible_grassmann_subambient
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hlower : ∀ k : ℕ, c₀ * ((r k : ℝ) / (ε k) ^ 2) ≤ (s k : ℝ) := by
    intro k
    obtain ⟨μ, hμ, hpres⟩ := hforall k
    have hk_bound :=
      hbound (hr_lo k) (hr_hi k) (hε0 k) (hε1 k) hδ0 hδ1 (hdim k) hμ hpres
    have hdiv_le : (r k : ℝ) / (ε k) ^ 2 ≤ ((r k : ℝ) + Real.log (1 / δ)) / (ε k) ^ 2 :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hlog_nn) (sq_nonneg (ε k))
    exact (mul_le_mul_of_nonneg_left hdiv_le hc₀.le).trans hk_bound
  have hev := Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp ho (half_pos hc₀))
  obtain ⟨N, hN⟩ := hev
  have hN_upper := hN N le_rfl
  have hsN_nn : 0 ≤ (s N : ℝ) := Nat.cast_nonneg _
  have hqN_pos : 0 < (r N : ℝ) / (ε N) ^ 2 := by
    have hrN_pos : (0 : ℝ) < (r N : ℝ) := Nat.cast_pos.mpr (hr_lo N)
    exact div_pos hrN_pos (sq_pos_of_pos (hε0 N))
  rw [Real.norm_of_nonneg hsN_nn, Real.norm_of_nonneg hqN_pos.le] at hN_upper
  have hN_lower := hlower N
  have hhalf_pos : 0 < (c₀ / 2) * ((r N : ℝ) / (ε N) ^ 2) :=
    mul_pos (half_pos hc₀) hqN_pos
  linarith

/-- Joint non-vacuity witness for `thm2_impossible_grassmann_repaired`: the scaled Gaussian
embedding `Matrix.scaledGaussianMatrixMeasure 11000 2` satisfies all singular-value preservation
hypotheses at `m = n = 2`, `r = 1`, `s = 11000`, `ε = 1 / 4`, `δ = 1 / 100`. -/
theorem thm2_nonvacuity_witness :
    ∃ (m n s r : ℕ) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ),
      1 ≤ r ∧ r ≤ min m n ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 3 ∧
      IsProbabilityMeasure μ ∧
      (∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = r →
        1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
          ∀ i : Fin r,
            (1 - ε) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + ε) * A.toEuclideanLin.singularValues i}) := by
  have hOSE := exists_scaledGaussian_obliviousSubspaceEmbedding_witness
  refine ⟨2, 2, 11000, 1, scaledGaussianMatrixMeasure 11000 2, 1 / 4, 1 / 100,
    le_rfl, by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    hOSE.isProbabilityMeasure, fun A hAr ↦ ?_⟩
  have hrankW : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = 1 := by
    rw [← A.rank_eq_finrank_range_toEuclideanLin, hAr]
  refine (hOSE.prob_subspace_ge hrankW).trans (measureReal_mono fun S hS i ↦ ?_)
  exact IsNormSubspaceEmbedding.singularValues_mul_le hS i

private lemma log_hundred_lt_seven : Real.log 100 < 7 := by
  have hexp : (100 : ℝ) < Real.exp 7 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ (Real.exp 1) ^ (7 : ℕ) := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

private lemma subambient_gaussian_ose_witness :
    IsObliviousSubspaceEmbedding (scaledGaussianMatrixMeasure 11000 200) 1 (1 / 4) (1 / 100) := by
  have hlog100 : Real.log 100 < 7 := log_hundred_lt_seven
  refine isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hlog_div : Real.log (((1 : ℕ) : ℝ) / (1 / 100 : ℝ)) = Real.log 100 := by
    congr 1
    norm_num
  rw [hlog_div]
  norm_num
  linarith

private lemma subambient_schedule_dim (k : ℕ) :
    (((k + 1 : ℕ) : ℝ) + Real.log (1 / (1 / 100 : ℝ))) / (1 / 4 : ℝ) ^ 2 ≤
      ((16 * (k + 10) : ℕ) : ℝ) := by
  have hlog100 : Real.log 100 < 7 := log_hundred_lt_seven
  have hlog_inv : Real.log (1 / (1 / 100 : ℝ)) = Real.log 100 := by
    congr 1
    norm_num
  rw [hlog_inv]
  have hdiv : (((k + 1 : ℕ) : ℝ) + Real.log 100) / (1 / 4 : ℝ) ^ 2 =
      16 * ((k : ℝ) + 1 + Real.log 100) := by
    push_cast
    ring
  rw [hdiv]
  push_cast
  linarith

private lemma subambient_schedule_littleO :
    (fun k ↦ ((Nat.sqrt (k + 1) : ℕ) : ℝ)) =o[Filter.atTop]
      fun k ↦ ((k + 1 : ℕ) : ℝ) / (1 / 4 : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 / (16 * c)) ^ 2)
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  let x : ℝ := ((Nat.sqrt (k + 1) : ℕ) : ℝ)
  let y : ℝ := ((k + 1 : ℕ) : ℝ)
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hx_sq : x ^ 2 ≤ y := by
    dsimp [x, y]
    exact_mod_cast Nat.sqrt_le' (k + 1)
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hy_ge : (1 / (16 * c)) ^ 2 ≤ y := by
    have hy_eq : y = (k : ℝ) + 1 := by push_cast [y]; ring
    linarith
  have hprod_sq : (x * (1 / (16 * c))) ^ 2 ≤ y ^ 2 := by
    calc (x * (1 / (16 * c))) ^ 2
        = x ^ 2 * (1 / (16 * c)) ^ 2 := by ring
      _ ≤ y * y := mul_le_mul hx_sq hy_ge (sq_nonneg _) hy0
      _ = y ^ 2 := by ring
  have hprod_le : x * (1 / (16 * c)) ≤ y :=
    (sq_le_sq₀ (mul_nonneg hx0 (by positivity)) hy0).mp hprod_sq
  have hxy : x ≤ c * (y / (1 / 4 : ℝ) ^ 2) := by
    have h16c : (0 : ℝ) < 16 * c := by positivity
    have hmul := mul_le_mul_of_nonneg_right hprod_le h16c.le
    have hlhs : x * (1 / (16 * c)) * (16 * c) = x := by
      field_simp [h16c.ne']
    have hrhs : y * (16 * c) = c * (y / (1 / 4 : ℝ) ^ 2) := by ring
    linarith
  have hrhs_nn : 0 ≤ y / (1 / 4 : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hx0, Real.norm_of_nonneg hrhs_nn]
  exact hxy

/-- Joint non-vacuity witness for `thm2_impossible_grassmann_subambient` and
`thm2_no_little_o_sketch`:
1. At `m = n = 200`, `r = 1`, `s = 11000`, `ε = 1 / 4`, and `δ = 1 / 100`, the strictly
   sub-ambient condition `((r : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (m : ℝ)` holds and
   `Matrix.scaledGaussianMatrixMeasure 11000 200` satisfies all singular-value preservation
   hypotheses.
2. Concrete schedules `r k = k + 1`, `ε k = 1 / 4`, `s k = Nat.sqrt (k + 1)`, and
   `m k = n k = 16 * (k + 10)` at `δ = 1 / 100` satisfy all parameter and asymptotic hypotheses
   `hr_lo`, `hr_hi`, `hε0`, `hε1`, `hdim`, and `ho` of `thm2_no_little_o_sketch`. -/
theorem thm2_subambient_nonvacuity_witness :
    (∃ (m n s r : ℕ) (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ),
      1 ≤ r ∧ r ≤ min m n ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 3 ∧
      ((r : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (m : ℝ) ∧
      IsProbabilityMeasure μ ∧
      (∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank = r →
        1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
          ∀ i : Fin r,
            (1 - ε) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + ε) * A.toEuclideanLin.singularValues i})) ∧
    (∃ (δ : ℝ) (m n r s : ℕ → ℕ) (ε : ℕ → ℝ),
      0 < δ ∧ δ < 1 / 3 ∧
      (∀ k, 1 ≤ r k) ∧ (∀ k, r k ≤ min (m k) (n k)) ∧
      (∀ k, 0 < ε k) ∧ (∀ k, ε k < 1 / 2) ∧
      (∀ k, ((r k : ℝ) + Real.log (1 / δ)) / (ε k) ^ 2 ≤ (m k : ℝ)) ∧
      ((fun k ↦ (s k : ℝ)) =o[Filter.atTop] fun k ↦ (r k : ℝ) / (ε k) ^ 2)) := by
  have hlog100 : Real.log 100 < 7 := log_hundred_lt_seven
  have hOSE := subambient_gaussian_ose_witness
  have hdim_sub :
      (((1 : ℕ) : ℝ) + Real.log (1 / (1 / 100 : ℝ))) / (1 / 4 : ℝ) ^ 2 ≤ ((200 : ℕ) : ℝ) := by
    have hlog_inv : Real.log (1 / (1 / 100 : ℝ)) = Real.log 100 := by
      congr 1
      norm_num
    rw [hlog_inv]
    norm_num
    linarith
  have hpres : ∀ A : Matrix (Fin 200) (Fin 200) ℝ, A.rank = 1 →
      1 - (1 / 100 : ℝ) ≤ (scaledGaussianMatrixMeasure 11000 200).real
        {S : Matrix (Fin 11000) (Fin 200) ℝ |
          ∀ i : Fin 1,
            (1 - (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + (1 / 4 : ℝ)) * A.toEuclideanLin.singularValues i} := by
    intro A hAr
    have hrankW : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = 1 := by
      rw [← A.rank_eq_finrank_range_toEuclideanLin, hAr]
    refine (hOSE.prob_subspace_ge hrankW).trans (measureReal_mono fun S hS i ↦ ?_)
    exact IsNormSubspaceEmbedding.singularValues_mul_le hS i
  refine ⟨⟨200, 200, 11000, 1, scaledGaussianMatrixMeasure 11000 200, 1 / 4, 1 / 100,
    le_rfl, by omega, by norm_num, by norm_num, by norm_num, by norm_num, hdim_sub,
    hOSE.isProbabilityMeasure, hpres⟩, ?_⟩
  exact ⟨1 / 100, fun k ↦ 16 * (k + 10), fun k ↦ 16 * (k + 10), fun k ↦ k + 1,
    fun k ↦ Nat.sqrt (k + 1), fun _ ↦ 1 / 4, by norm_num, by norm_num,
    fun k ↦ by dsimp only; omega, fun k ↦ by dsimp only; omega,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, subambient_schedule_dim, subambient_schedule_littleO⟩

end ReductionAndRepairedTheoremTwo

end Papers.arxiv_2511_12802

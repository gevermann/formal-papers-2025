module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wang, Lei-Hong Zhang, Ren-Cang Li, "An
   NEPv Approach for Feature Selection via Orthogonal OCCA with the (2,1)-norm Regularization",
   arXiv:2502.18633v1, https://arxiv.org/abs/2502.18633v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Analysis.Matrix.StiefelTraceOptimization
public import Papers.arxiv_2502_18633.NEPvMonotonicity
public import Papers.arxiv_2502_18633.RowNormAndEligibility

import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Practical NEPv Stopping Criterion and Self-Consistent-Field Iteration (Algorithm 1)

Formalization of Section 3.2 of Wang, Zhang, and Li, *An NEPv Approach for Feature Selection via
Orthogonal OCCA with the `(2,1)`-norm Regularization* (`arXiv:2502.18633`):

1. **Row-norm average bound**: existence of a row of `P ∈ 𝕆^{n × k}` with squared `2`-norm in
   `[k / n, 1]`.
2. **Stiefel Riemannian gradient and normalized KKT residual**: skew-symmetry of
   `Pᵀ ℛ(P)`, equivalence between `ℛ(P) = 0`, `ε_{KKT}(P) = 0`, and `IsKKTPointEps`, and the
   Frobenius norm upper bound showing `ε_{KKT}(P) ∈ [0, 1]`.
3. **Self-consistent-field NEPv iteration (Algorithm 1)**: initialization into `ℙ`, top-`k`
   eigenspace step construction, preservation of `ℙ`, monotonic ascent of `f_{ε₀}`, global upper
   boundedness on `𝕆^{n × k}`, and convergence of objective values with vanishing spectral gap.

## Main declarations

- **Row-norm bound & KKT residual**: `exists_rowL2Norm_sq_ge_div`, `stiefelGradEps_skew_symm`,
  `stiefelGradEps_eq_zero_iff_isKKTPointEps`, `gradPerturbed_frobeniusNorm_le`,
  `kktResidualEps_nonneg`, `kktResidualEps_le_one`, `kktResidualEps_eq_zero_iff_isKKTPointEps`.
- **SCF NEPv iteration**: `scfInit`, `scfInit_mem_psdCrossSet`, `occa21EpsObj_scfInit_ge`,
  `IsTopKEigenspaceBasis`, `exists_topKEigenspaceBasis`, `scfStep`, `scfSeq`,
  `scfSeq_mem_psdCrossSet`, `scfSeq_ascent`, `scfSeq_monotone`, `occa21EpsObj_bddAbove`,
  `scfSeq_tendsto_sup_and_gain_tendsto_zero`.

## Source correspondence

- `OLSRL21V2.tex` (`arXiv:2502.18633`), Section 3.2:
  Algorithm 1 (`\label{alg:NEPvSCF4OLSR+L21}`) and Equation `(3.16)` (`\label{eq:stop-1}`).
-/

public section

namespace Papers.arxiv_2502_18633

open Filter Matrix Topology
open scoped InnerProductSpace

/-! ### 1. Row-Norm Average Bound -/

/-- For every `P ∈ 𝕆^{n × k}` with `0 < n`, there is at least one row `i` whose squared `2`-norm
lies in `[k / n, 1]`. -/
theorem exists_rowL2Norm_sq_ge_div {n k : ℕ} (hn : 0 < n) {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    ∃ i : Fin n, (k : ℝ) / (n : ℝ) ≤ P.rowL2Norm i ^ 2 ∧ P.rowL2Norm i ^ 2 ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, P.rowL2Norm i ^ 2 = (k : ℝ) := sum_rowL2Norm_sq_eq hP
  by_contra hall
  push Not at hall
  have hlt (i : Fin n) : P.rowL2Norm i ^ 2 < (k : ℝ) / (n : ℝ) := by
    have hle1 : P.rowL2Norm i ^ 2 ≤ 1 := by
      have h0 := Matrix.rowL2Norm_nonneg P i
      have h1 := rowL2Norm_le_one hP i
      nlinarith
    by_contra hge
    exact not_lt_of_ge hle1 (hall i (not_lt.mp hge))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum_lt : ∑ i : Fin n, P.rowL2Norm i ^ 2 < ∑ _i : Fin n, (k : ℝ) / (n : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
  have hrhs : ∑ _i : Fin n, (k : ℝ) / (n : ℝ) = (k : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith

/-! ### 2. Stiefel Riemannian Gradient and Normalized KKT Residual -/

/-- For every `P ∈ 𝕆^{n × k}`, the Stiefel Riemannian gradient `ℛ(P)` satisfies the tangent-space
skew-symmetry condition `ℛ(P)ᵀ P + Pᵀ ℛ(P) = 0`. -/
theorem stiefelGradEps_skew_symm {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    (stiefelGradEps A D α ε₀ P)ᵀ * P + Pᵀ * stiefelGradEps A D α ε₀ P = 0 := by
  rw [stiefelGradEps_def]
  exact Matrix.mem_stiefelTangentSubspace_iff.mp
    (Matrix.stiefelTangentProj_mem_stiefelTangentSubspace hP _)

/-- On the Stiefel manifold `P ∈ 𝕆^{n × k}`, vanishing of the Riemannian gradient `ℛ(P) = 0` is
equivalent to the perturbed KKT condition `IsKKTPointEps A D α ε₀ P`. -/
theorem stiefelGradEps_eq_zero_iff_isKKTPointEps {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    stiefelGradEps A D α ε₀ P = 0 ↔ IsKKTPointEps A D α ε₀ P := by
  rw [stiefelGradEps_def, Matrix.stiefelTangentProj_eq_zero_iff_exists_isSymm hP, isKKTPointEps_iff]
  exact ⟨fun h ↦ ⟨hP, h⟩, fun ⟨_, h⟩ ↦ h⟩

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2OpNorm_mul_transpose_self_le_one {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    ‖P * Pᵀ‖ ≤ 1 := by
  have hPP : Pᵀ * P = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hP)
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
  have hidem : (P * Pᵀ) * (P * Pᵀ) = P * Pᵀ := by
    calc (P * Pᵀ) * (P * Pᵀ)
        = P * (Pᵀ * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Pᵀ := by rw [hPP, Matrix.mul_one]
  have hsym : (P * Pᵀ)ᴴ = P * Pᵀ := by
    simp [conjTranspose_eq_transpose_of_trivial, transpose_mul]
  have h1 : 1 - (P * Pᵀ)ᴴ * (P * Pᵀ) = (1 - P * Pᵀ)ᴴ * (1 - P * Pᵀ) := by
    calc 1 - (P * Pᵀ)ᴴ * (P * Pᵀ)
        = 1 - (P * Pᵀ) * (P * Pᵀ) := by rw [hsym]
      _ = 1 - P * Pᵀ := by rw [hidem]
      _ = (1 - P * Pᵀ) * (1 - P * Pᵀ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hidem,
            sub_self, sub_zero]
      _ = (1 - P * Pᵀ)ᴴ * (1 - P * Pᵀ) := by
          rw [conjTranspose_sub, conjTranspose_one, hsym]
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end L2OpHelpers

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

private lemma frobeniusNorm_mul_stiefel_le {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    ‖M * P‖ ≤ ‖M‖ := by
  have hMM_psd : (Mᵀ * M).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self M
  have hsq : ‖M * P‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    have htr : ((M * P)ᵀ * (M * P)).trace = ((P * Pᵀ) * (Mᵀ * M)).trace := by
      calc ((M * P)ᵀ * (M * P)).trace
          = (Pᵀ * ((Mᵀ * M) * P)).trace := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (((Mᵀ * M) * P) * Pᵀ).trace := Matrix.trace_mul_comm _ _
        _ = ((P * Pᵀ) * (Mᵀ * M)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [htr]
    exact Matrix.trace_mul_le_trace_of_opNorm_le_one_of_posSemidef
      (l2OpNorm_mul_transpose_self_le_one hP) hMM_psd
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma trace_rankOneBasis_mul_eq {n k : ℕ}
    (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (Pᵀ * rankOneBasis n i * P).trace = ∑ j : Fin k, P i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
    rankOneBasis_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro r _ hri; simp [hri]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Frobenius norm upper bound on `ℋ_{ε₀}(P)` justifying the normalization denominator of
`kktResidualEps` (`eq:stop-1`). -/
theorem gradPerturbed_frobeniusNorm_le {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) {α ε₀ : ℝ} (hα : 0 ≤ α) (hε : ε₀ ≠ 0)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hh : 0 ≤ optimalScaling A D P) :
    ‖gradPerturbed A D α ε₀ P‖ ≤
      2 * optimalScaling A D P * (‖D‖ + optimalScaling A D P * ‖A‖) + (n : ℝ) * α := by
  rw [gradPerturbed_def]
  set h := optimalScaling A D P
  have h1 : ‖(2 * h) • (D - h • (A * P))‖ ≤ 2 * h * (‖D‖ + h * ‖A‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖D - h • (A * P)‖
        ≤ ‖D‖ + ‖h • (A * P)‖ := norm_sub_le _ _
      _ = ‖D‖ + h * ‖A * P‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      _ ≤ ‖D‖ + h * ‖A‖ := by
          gcongr
          exact frobeniusNorm_mul_stiefel_le A hP
  have h2 :
      ‖α • ∑ i : Fin n,
          (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ •
            (rankOneBasis n i * P)‖ ≤
        (n : ℝ) * α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
    have hsum_le :
        ‖∑ i : Fin n,
            (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ •
              (rankOneBasis n i * P)‖ ≤
          (n : ℝ) := by
      calc ‖∑ i : Fin n,
              (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ •
                (rankOneBasis n i * P)‖
          ≤ ∑ i : Fin n,
              ‖(Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ •
                (rankOneBasis n i * P)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have htr_nonneg : 0 ≤ (Pᵀ * rankOneBasis n i * P).trace := by
                rw [trace_rankOneBasis_mul_eq]
                exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hε_pos : 0 < ε₀ ^ 2 := sq_pos_of_ne_zero hε
              have hdenom_pos :
                  0 < Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2) :=
                Real.sqrt_pos.mpr (by linarith)
              have hnum_sq :
                  ‖rankOneBasis n i * P‖ ^ 2 = (Pᵀ * rankOneBasis n i * P).trace := by
                rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
                have hbasis_sq : (rankOneBasis n i)ᵀ * rankOneBasis n i = rankOneBasis n i := by
                  ext r c
                  simp only [Matrix.mul_apply, transpose_apply, rankOneBasis_apply, mul_ite,
                    mul_one, mul_zero]
                  rw [Finset.sum_eq_single i]
                  · by_cases hri : r = i
                    · subst hri; simp
                    · simp [hri]
                  · intro x _ hxi; simp [hxi]
                  · intro h; exact absurd (Finset.mem_univ i) h
                calc ((rankOneBasis n i * P)ᵀ * (rankOneBasis n i * P)).trace
                    = (Pᵀ * ((rankOneBasis n i)ᵀ * rankOneBasis n i) * P).trace := by
                      rw [transpose_mul]; simp only [Matrix.mul_assoc]
                  _ = (Pᵀ * rankOneBasis n i * P).trace := by rw [hbasis_sq]
              have hnum_eq :
                  ‖rankOneBasis n i * P‖ = Real.sqrt (Pᵀ * rankOneBasis n i * P).trace := by
                rw [← hnum_sq, Real.sqrt_sq (norm_nonneg _)]
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdenom_pos.le),
                hnum_eq, inv_mul_le_iff₀ hdenom_pos, mul_one]
              exact Real.sqrt_le_sqrt (by linarith)
        _ = (n : ℝ) := by simp
    calc α * ‖∑ i : Fin n,
            (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ •
              (rankOneBasis n i * P)‖
        ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le hα
      _ = (n : ℝ) * α := mul_comm _ _
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- The normalized KKT stopping residual `ε_{KKT}(P)` is nonnegative whenever `0 ≤ α` and
`0 ≤ h(P)`. -/
theorem kktResidualEps_nonneg {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) {α : ℝ} (hα : 0 ≤ α) (ε₀ : ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (hh : 0 ≤ optimalScaling A D P) :
    0 ≤ kktResidualEps A D α ε₀ P := by
  rw [kktResidualEps_def]
  have hden :
      0 ≤ 2 * optimalScaling A D P * (‖D‖ + optimalScaling A D P * ‖A‖) + (n : ℝ) * α := by
    have hD := norm_nonneg D
    have hA := norm_nonneg A
    positivity
  exact div_nonneg (norm_nonneg _) hden

/-- On the Stiefel manifold `P ∈ 𝕆^{n × k}`, the orthogonal projection `ℛ(P)` satisfies
`‖ℛ(P)‖_F ≤ ‖ℋ_{ε₀}(P)‖_F`, so `ε_{KKT}(P) ≤ 1` whenever `0 < n`, `0 < α`, `ε₀ ≠ 0`, and
`0 ≤ h(P)` (`eq:stop-1`). -/
theorem kktResidualEps_le_one {n k : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) {α ε₀ : ℝ} (hα : 0 < α) (hε : ε₀ ≠ 0)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hh : 0 ≤ optimalScaling A D P) :
    kktResidualEps A D α ε₀ P ≤ 1 := by
  rw [kktResidualEps_def, stiefelGradEps_def]
  have hden_pos :
      0 < 2 * optimalScaling A D P * (‖D‖ + optimalScaling A D P * ‖A‖) + (n : ℝ) * α := by
    have hD := norm_nonneg D
    have hA := norm_nonneg A
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  rw [div_le_one hden_pos]
  have hproj_le :
      ‖Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)‖ ≤
        ‖gradPerturbed A D α ε₀ P‖ := by
    have hsq :
        ‖Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)‖ ^ 2 ≤
          ‖gradPerturbed A D α ε₀ P‖ ^ 2 := by
      have horth :
          ‖gradPerturbed A D α ε₀ P‖ ^ 2 =
            ‖Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)‖ ^ 2 +
              ‖gradPerturbed A D α ε₀ P -
                Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)‖ ^ 2 := by
        have hmemT := Matrix.stiefelTangentProj_mem_stiefelTangentSubspace hP
          (gradPerturbed A D α ε₀ P)
        have hmemN := Matrix.sub_stiefelTangentProj_mem_stiefelNormalSubspace P
          (gradPerturbed A D α ε₀ P)
        have hinner :=
          Matrix.inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace
            hmemT hmemN
        have hdecomp : gradPerturbed A D α ε₀ P =
            Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P) +
              (gradPerturbed A D α ε₀ P -
                Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)) := by abel
        calc ‖gradPerturbed A D α ε₀ P‖ ^ 2
            = ⟪gradPerturbed A D α ε₀ P, gradPerturbed A D α ε₀ P⟫_ℝ :=
              (real_inner_self_eq_norm_sq _).symm
          _ = ⟪Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P) +
                (gradPerturbed A D α ε₀ P -
                  Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)),
                Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P) +
                (gradPerturbed A D α ε₀ P -
                  Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P))⟫_ℝ := by
              conv_lhs => rw [hdecomp]
          _ = ⟪Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P),
                Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)⟫_ℝ +
              2 * ⟪Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P),
                gradPerturbed A D α ε₀ P -
                  Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)⟫_ℝ +
              ⟪gradPerturbed A D α ε₀ P -
                Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P),
                gradPerturbed A D α ε₀ P -
                  Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)⟫_ℝ := by
              rw [real_inner_add_add_self]
          _ = ‖Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)‖ ^ 2 +
              ‖gradPerturbed A D α ε₀ P -
                Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)‖ ^ 2 := by
              rw [hinner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
              ring
      linarith [sq_nonneg
        ‖gradPerturbed A D α ε₀ P - Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact hproj_le.trans (gradPerturbed_frobeniusNorm_le A D hα.le hε hP hh)

/-- For `P ∈ 𝕆^{n × k}` with `0 < n`, `0 < α`, and `0 ≤ h(P)`, `ε_{KKT}(P) = 0` if and only if
`P` satisfies the perturbed KKT condition `IsKKTPointEps A D α ε₀ P`. -/
theorem kktResidualEps_eq_zero_iff_isKKTPointEps {n k : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ) {α : ℝ} (hα : 0 < α)
    (ε₀ : ℝ) {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hh : 0 ≤ optimalScaling A D P) :
    kktResidualEps A D α ε₀ P = 0 ↔ IsKKTPointEps A D α ε₀ P := by
  rw [← stiefelGradEps_eq_zero_iff_isKKTPointEps A D α ε₀ hP, kktResidualEps_def]
  have hden_pos :
      0 < 2 * optimalScaling A D P * (‖D‖ + optimalScaling A D P * ‖A‖) + (n : ℝ) * α := by
    have hD := norm_nonneg D
    have hA := norm_nonneg A
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne', norm_eq_zero]

end FrobeniusBounds

/-! ### 3. Self-Consistent-Field NEPv Iteration (Algorithm 1) -/

section SCF

open scoped Matrix.Norms.L2Operator

/-- Step 1 of Algorithm 1 (`alg:NEPvSCF4OLSR+L21`): project an initial Stiefel matrix `P₀` into `ℙ`
by right-multiplying by an orthogonal polar factor of `P₀ᵀ D` whenever `P₀ᵀ D ⋡ 0`. -/
noncomputable def scfInit {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ)
    (P₀ : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ := by
  classical
  exact if (P₀ᵀ * D).PosSemidef then P₀
    else P₀ * Classical.choose (exists_orthogonalPolarFactor (P₀ᵀ * D))

@[simp]
theorem scfInit_of_posSemidef {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ)
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hpsd : (P₀ᵀ * D).PosSemidef) :
    scfInit D P₀ = P₀ := by
  classical
  simp [scfInit, hpsd]

/-- `scfInit D P₀` belongs to `ℙ = {P ∈ 𝕆^{n × k} : Pᵀ D ⪰ 0}` for every `P₀ ∈ 𝕆^{n × k}`. -/
theorem scfInit_mem_psdCrossSet {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ)
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hP₀ : P₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    scfInit D P₀ ∈ psdCrossSet D := by
  classical
  by_cases hpsd : (P₀ᵀ * D).PosSemidef
  · have heq : scfInit D P₀ = P₀ := by simp [scfInit, hpsd]
    rw [heq]
    exact mem_psdCrossSet_iff.mpr ⟨hP₀, hpsd⟩
  · have heq : scfInit D P₀ = P₀ * Classical.choose (exists_orthogonalPolarFactor (P₀ᵀ * D)) := by
      simp [scfInit, hpsd]
    rw [heq]
    exact mul_polarFactor_mem_psdCrossSet hP₀
      (Classical.choose_spec (exists_orthogonalPolarFactor (P₀ᵀ * D)))

/-- Initialization in `ℙ` never decreases the perturbed objective `f_{ε₀}`. -/
theorem occa21EpsObj_scfInit_ge {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hk : 0 < k) (hrank : n - k < A.rank) (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ)
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hP₀ : P₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    occa21EpsObj A D α ε₀ P₀ ≤ occa21EpsObj A D α ε₀ (scfInit D P₀) := by
  classical
  by_cases hpsd : (P₀ᵀ * D).PosSemidef
  · have heq : scfInit D P₀ = P₀ := by simp [scfInit, hpsd]
    rw [heq]
  · set Q := Classical.choose (exists_orthogonalPolarFactor (P₀ᵀ * D))
    have hQ := Classical.choose_spec (exists_orthogonalPolarFactor (P₀ᵀ * D))
    have heq : scfInit D P₀ = P₀ * Q := by simp [scfInit, hpsd, Q]
    rw [heq, isOrthogonalPolarFactor_iff] at *
    have ha_pos : 0 < (P₀ᵀ * A * P₀).trace :=
      Matrix.trace_transpose_mul_posSemidef_pos_of_rank_gt hA hP₀ hk (by simpa using hrank)
    have ha_eq : ((P₀ * Q)ᵀ * A * (P₀ * Q)).trace = (P₀ᵀ * A * P₀).trace := by
      calc ((P₀ * Q)ᵀ * A * (P₀ * Q)).trace
          = (Qᵀ * (P₀ᵀ * A * P₀) * Q).trace := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (Q * Qᵀ * (P₀ᵀ * A * P₀)).trace := trace_mul_cycle _ _ _
        _ = (P₀ᵀ * A * P₀).trace := by rw [mul_eq_one_comm.mp hQ.1, Matrix.one_mul]
    have hr_eq : ∀ i : Fin n, ((P₀ * Q)ᵀ * rankOneBasis n i * (P₀ * Q)).trace =
        (P₀ᵀ * rankOneBasis n i * P₀).trace := fun i ↦ by
      calc ((P₀ * Q)ᵀ * rankOneBasis n i * (P₀ * Q)).trace
          = (Qᵀ * (P₀ᵀ * rankOneBasis n i * P₀) * Q).trace := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (Q * Qᵀ * (P₀ᵀ * rankOneBasis n i * P₀)).trace := trace_mul_cycle _ _ _
        _ = (P₀ᵀ * rankOneBasis n i * P₀).trace := by rw [mul_eq_one_comm.mp hQ.1, Matrix.one_mul]
    have hb_abs : |(P₀ᵀ * D).trace| ≤ ((P₀ * Q)ᵀ * D).trace := by
      have h1_op : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
        rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
        simpa using (PosSemidef.zero : (0 : Matrix (Fin k) (Fin k) ℝ).PosSemidef)
      have h1 : |((P₀ᵀ * D) * (1 : Matrix (Fin k) (Fin k) ℝ)).trace| ≤
          (P₀ᵀ * D).nuclearNorm :=
        Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one h1_op
      rw [Matrix.mul_one] at h1
      have h2 : ((P₀ * Q)ᵀ * D).trace = (P₀ᵀ * D).nuclearNorm := by
        rw [transpose_mul, Matrix.mul_assoc]
        exact hQ.2.2
      linarith
    have hsq : (P₀ᵀ * D).trace ^ 2 ≤ ((P₀ * Q)ᵀ * D).trace ^ 2 := by
      have hsq' : |(P₀ᵀ * D).trace| ^ 2 ≤ ((P₀ * Q)ᵀ * D).trace ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
      simpa [sq_abs] using hsq'
    rw [occa21EpsObj_def, occa21EpsObj_def, ha_eq]
    simp_rw [hr_eq]
    have hdiv : (P₀ᵀ * D).trace ^ 2 / (P₀ᵀ * A * P₀).trace ≤
        ((P₀ * Q)ᵀ * D).trace ^ 2 / (P₀ᵀ * A * P₀).trace :=
      div_le_div_of_nonneg_right hsq ha_pos.le
    linarith

/-- Predicate asserting that `Phat ∈ 𝕆^{n × k}` (`k ≤ n`) spans the top-`k` eigenspace of a
Hermitian matrix `H`, achieving the Ky Fan maximum `∑_{j=0}^{k-1} λ_j(H)`. -/
def IsTopKEigenspaceBasis {n k : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (hkn : k ≤ n) (Phat : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Phat ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
    (Phatᵀ * H * Phat).trace =
      ∑ j : Fin k, hH.eigenvalues₀ ⟨j, by simp; omega⟩

theorem isTopKEigenspaceBasis_iff {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {hH : H.IsHermitian}
    {hkn : k ≤ n} {Phat : Matrix (Fin n) (Fin k) ℝ} :
    IsTopKEigenspaceBasis H hH hkn Phat ↔
      Phat ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
        (Phatᵀ * H * Phat).trace =
          ∑ j : Fin k, hH.eigenvalues₀ ⟨j, by simp; omega⟩ := by
  unfold IsTopKEigenspaceBasis; rfl

/-- Every `n × n` real Hermitian matrix admits an orthonormal basis `Phat ∈ 𝕆^{n × k}` (`k ≤ n`)
achieving the Ky Fan top-`k` eigenvalue trace sum. -/
theorem exists_topKEigenspaceBasis {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hkn : k ≤ n) :
    ∃ Phat : Matrix (Fin n) (Fin k) ℝ, IsTopKEigenspaceBasis H hH hkn Phat := by
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hkn
  obtain ⟨Phat, hPhat, htr⟩ := hH.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀ hk'
  exact ⟨Phat, hPhat, htr⟩

/-- One self-consistent-field NEPv step (Lines 3–6 of Algorithm 1, `alg:NEPvSCF4OLSR+L21`):
compute `H = H_{ε₀}(P)`, select a top-`k` eigenvector basis `Phat` of `H`, and rotate by an
orthogonal polar factor `Q` of `Phatᵀ D`. -/
noncomputable def scfStep {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (hkn : k ≤ n)
    (P : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  let hH := nepvMatrixPerturbed_isHermitian hA D α ε₀ P
  let Phat := Classical.choose (exists_topKEigenspaceBasis hH hkn)
  let Q := Classical.choose (exists_orthogonalPolarFactor (Phatᵀ * D))
  Phat * Q

/-- `scfStep` always maps into `ℙ`. -/
theorem scfStep_mem_psdCrossSet {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (hkn : k ≤ n)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    scfStep A hA D α ε₀ hkn P ∈ psdCrossSet D := by
  let hH := nepvMatrixPerturbed_isHermitian hA D α ε₀ P
  have hPhat : (Classical.choose (exists_topKEigenspaceBasis hH hkn)) ∈
      Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
    (Classical.choose_spec (exists_topKEigenspaceBasis hH hkn)).1
  have hQ := Classical.choose_spec
    (exists_orthogonalPolarFactor ((Classical.choose (exists_topKEigenspaceBasis hH hkn))ᵀ * D))
  exact mul_polarFactor_mem_psdCrossSet hPhat hQ

/-- Exact one-step objective ascent of `scfStep` by half the top-`k` Ky Fan spectral gain
`η = ∑_{j=0}^{k-1} λ_j(H_{ε₀}(P)) - tr(Pᵀ H_{ε₀}(P) P) ≥ 0`. -/
theorem scfStep_ascent {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hk : 0 < k) (hrank : n - k < A.rank) {α : ℝ} (hα : 0 ≤ α) {ε₀ : ℝ} (hε : ε₀ ≠ 0)
    (D : Matrix (Fin n) (Fin k) ℝ) (hkn : k ≤ n)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ psdCrossSet D) :
    let hH := nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ P
    let η := (∑ j : Fin k, hH.eigenvalues₀ ⟨j, by simp; omega⟩) -
      (Pᵀ * nepvMatrixPerturbed A D α ε₀ P * P).trace
    0 ≤ η ∧
      occa21EpsObj A D α ε₀ (scfStep A hA.isHermitian D α ε₀ hkn P) ≥
        occa21EpsObj A D α ε₀ P + η / 2 := by
  intro hH η
  let H := nepvMatrixPerturbed A D α ε₀ P
  have hP_stiefel : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
    (mem_psdCrossSet_iff.mp hP).1
  obtain ⟨hPhat_mem, hPhat_tr⟩ := Classical.choose_spec (exists_topKEigenspaceBasis hH hkn)
  set Phat := Classical.choose (exists_topKEigenspaceBasis hH hkn)
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hkn
  have hη_nonneg : 0 ≤ η := by
    have hle := hH.trace_transpose_mul_le_sum_eigenvalues₀ hk' hP_stiefel
    change (Pᵀ * H * P).trace ≤ ∑ j : Fin k, hH.eigenvalues₀ ⟨j, by simp; omega⟩ at hle
    dsimp only [η]
    linarith
  have hgain : (Phatᵀ * H * Phat).trace ≥ (Pᵀ * H * P).trace + η := by
    dsimp only [η]
    linarith
  have hQ := Classical.choose_spec (exists_orthogonalPolarFactor (Phatᵀ * D))
  exact ⟨hη_nonneg,
    (occa21EpsObj_ascent_of_nepv_gain hA hk hrank hα hε hP hPhat_mem hQ hgain).2⟩

/-- The full iterate sequence `{P^{(j)}}_{j ≥ 0}` produced by Algorithm 1 (`alg:NEPvSCF4OLSR+L21`)
starting from `P₀ ∈ 𝕆^{n × k}`. -/
noncomputable def scfSeq {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (hkn : k ≤ n)
    (P₀ : Matrix (Fin n) (Fin k) ℝ) : ℕ → Matrix (Fin n) (Fin k) ℝ
  | 0 => scfInit D P₀
  | j + 1 => scfStep A hA D α ε₀ hkn (scfSeq A hA D α ε₀ hkn P₀ j)

/-- Every iterate `P^{(j)}` of Algorithm 1 lies in `ℙ`. -/
theorem scfSeq_mem_psdCrossSet {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (hkn : k ≤ n)
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hP₀ : P₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (j : ℕ) :
    scfSeq A hA D α ε₀ hkn P₀ j ∈ psdCrossSet D := by
  cases j with
  | zero => exact scfInit_mem_psdCrossSet D hP₀
  | succ j => exact scfStep_mem_psdCrossSet A hA D α ε₀ hkn _

/-- Monotonicity of the perturbed objective `f_{ε₀}` along Algorithm 1 (`alg:NEPvSCF4OLSR+L21`). -/
theorem scfSeq_monotone {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hk : 0 < k) (hrank : n - k < A.rank) {α : ℝ} (hα : 0 ≤ α) {ε₀ : ℝ} (hε : ε₀ ≠ 0)
    (D : Matrix (Fin n) (Fin k) ℝ) (hkn : k ≤ n)
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hP₀ : P₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    Monotone (fun j ↦ occa21EpsObj A D α ε₀ (scfSeq A hA.isHermitian D α ε₀ hkn P₀ j)) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have hPj := scfSeq_mem_psdCrossSet A hA.isHermitian D α ε₀ hkn hP₀ j
  obtain ⟨_, hasc⟩ := scfStep_ascent hA hk hrank hα hε D hkn hPj
  change occa21EpsObj A D α ε₀ (scfSeq A hA.isHermitian D α ε₀ hkn P₀ j) ≤
    occa21EpsObj A D α ε₀ (scfStep A hA.isHermitian D α ε₀ hkn
      (scfSeq A hA.isHermitian D α ε₀ hkn P₀ j))
  linarith

/-- Global upper bound on `f_{ε₀}(P)` over the Stiefel manifold `𝕆^{n × k}` when `A ⪰ 0`,
`rank(A) > n - k`, `k > 0`, and `α ≥ 0`. -/
theorem occa21EpsObj_bddAbove {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hk : 0 < k) (hrank : n - k < A.rank) {α : ℝ} (hα : 0 ≤ α) (ε₀ : ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) :
    BddAbove ((fun P ↦ occa21EpsObj A D α ε₀ P) '' Matrix.stiefelMatrixSet (Fin n) (Fin k)) := by
  by_cases hkn : k ≤ n
  · let hAherm : A.IsHermitian := hA.isHermitian
    let c : ℝ := hAherm.eigenvalues₀ ⟨Fintype.card (Fin n) - k, by simp; omega⟩
    have hc_pos : 0 < c := by
      by_contra hle
      have h0 : c = 0 :=
        le_antisymm (not_lt.mp hle) (Matrix.PosSemidef.eigenvalues₀_nonneg hA _)
      have hrank_le : A.rank ≤ Fintype.card (Fin n) - k := by
        rw [Matrix.PosSemidef.rank_le_iff_eigenvalues₀_eq_zero hA]
        intro i hi
        exact le_antisymm ((hAherm.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi)).trans h0.le)
          (Matrix.PosSemidef.eigenvalues₀_nonneg hA i)
      simp only [Fintype.card_fin] at hrank_le
      omega
    refine ⟨(Matrix.nuclearNorm D) ^ 2 / c, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have hP_eq : Pᵀ * P = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hP)
    have hP_op : ‖P‖ ≤ 1 := by
      rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
        conjTranspose_eq_transpose_of_trivial, hP_eq, sub_self]
      exact PosSemidef.zero
    have hPt_op : ‖Pᵀ‖ ≤ 1 := by
      simpa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hP_op
    have hD_abs : |(Pᵀ * D).trace| ≤ Matrix.nuclearNorm D := by
      rw [Matrix.trace_mul_comm]
      exact abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hPt_op
    have hD_sq : (Pᵀ * D).trace ^ 2 ≤ (Matrix.nuclearNorm D) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hD_abs 2
      simpa [sq_abs] using h1
    have hA_ge : c ≤ (Pᵀ * A * P).trace := by
      have hP_orth : P.IsOrthonormalCols := mem_stiefelMatrixSet_iff.mp hP
      have hkn' : k ≤ Fintype.card (Fin n) := by simpa using hkn
      have hPAP_psd : (Pᵀ * A * P).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same P
      have hPAP_herm : (Pᵀ * A * P).IsHermitian := hPAP_psd.isHermitian
      have hsymA : A.toEuclideanLin.IsSymmetric := by
        intro x y
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
          toLpLin_apply]
        have hAt : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hAherm.eq
        calc dotProduct y.ofLp (A *ᵥ x.ofLp)
            = dotProduct (y.ofLp ᵥ* A) x.ofLp := Matrix.dotProduct_mulVec y.ofLp A x.ofLp
          _ = dotProduct (Aᵀ *ᵥ y.ofLp) x.ofLp := by rw [Matrix.mulVec_transpose]
          _ = dotProduct (A *ᵥ y.ofLp) x.ofLp := by rw [hAt]
      have hsymPAP : (Pᵀ * A * P).toEuclideanLin.IsSymmetric := by
        intro x y
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
          toLpLin_apply]
        have hPt : (Pᵀ * A * P)ᵀ = Pᵀ * A * P := by
          simpa [conjTranspose_eq_transpose_of_trivial] using hPAP_herm.eq
        calc dotProduct y.ofLp ((Pᵀ * A * P) *ᵥ x.ofLp)
            = dotProduct (y.ofLp ᵥ* (Pᵀ * A * P)) x.ofLp :=
              Matrix.dotProduct_mulVec y.ofLp (Pᵀ * A * P) x.ofLp
          _ = dotProduct ((Pᵀ * A * P)ᵀ *ᵥ y.ofLp) x.ofLp := by rw [Matrix.mulVec_transpose]
          _ = dotProduct ((Pᵀ * A * P) *ᵥ y.ofLp) x.ofLp := by rw [hPt]
      let ιP : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        LinearMap.isometryOfInner P.toEuclideanLin fun x y ↦ by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            conjTranspose_eq_transpose_of_trivial]
          change ⟪x, (Pᵀ.toEuclideanLin ∘ₗ P.toEuclideanLin) y⟫_ℝ = ⟪x, y⟫_ℝ
          rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hP_eq,
            Matrix.toLpLin_one, LinearMap.id_apply]
      have hquad (x : EuclideanSpace ℝ (Fin k)) :
          ⟪(Pᵀ * A * P).toEuclideanLin x, x⟫_ℝ = ⟪A.toEuclideanLin (ιP x), ιP x⟫_ℝ := by
        have hι : (ιP x).ofLp = P *ᵥ x.ofLp := rfl
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
          toLpLin_apply, hι]
        calc dotProduct x.ofLp ((Pᵀ * A * P) *ᵥ x.ofLp)
            = dotProduct x.ofLp (Pᵀ *ᵥ (A *ᵥ (P *ᵥ x.ofLp))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = dotProduct (x.ofLp ᵥ* Pᵀ) (A *ᵥ (P *ᵥ x.ofLp)) :=
              Matrix.dotProduct_mulVec x.ofLp Pᵀ (A *ᵥ (P *ᵥ x.ofLp))
          _ = dotProduct (P *ᵥ x.ofLp) (A *ᵥ (P *ᵥ x.ofLp)) := by rw [Matrix.vecMul_transpose]
      have hinterlace := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
        hsymA hsymPAP finrank_euclideanSpace
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) ιP hquad hkn'
      have hj := hinterlace ⟨0, hk⟩
      have heq_lhs :
          c = hsymA.eigenvalues finrank_euclideanSpace
            (Fin.cast (by omega) ((⟨0, hk⟩ : Fin k).addNat (Fintype.card (Fin n) - k))) := by
        refine (LinearMap.IsSymmetric.eigenvalues_cast hsymA finrank_euclideanSpace
          finrank_euclideanSpace rfl ⟨Fintype.card (Fin n) - k, by simp; omega⟩).trans ?_
        exact congrArg (hsymA.eigenvalues finrank_euclideanSpace) (Fin.ext (Nat.zero_add _).symm)
      have heq_rhs :
          hPAP_herm.eigenvalues₀ ⟨0, by simp; omega⟩ =
            hsymPAP.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) ⟨0, hk⟩ :=
        LinearMap.IsSymmetric.eigenvalues_cast hsymPAP finrank_euclideanSpace
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) (Fintype.card_fin k)
          ⟨0, by simp; omega⟩
      have htr_eq :
          (Pᵀ * A * P).trace = ∑ j : Fin (Fintype.card (Fin k)), hPAP_herm.eigenvalues₀ j := by
        rw [hPAP_herm.trace_eq_sum_eigenvalues]
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
        rw [← e.sum_comp]
        exact Finset.sum_congr rfl fun i _ ↦ hPAP_herm.eigenvalues_apply_equivOfCardEq i
      have h0_le_tr : hPAP_herm.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ (Pᵀ * A * P).trace := by
        rw [htr_eq]
        exact Finset.single_le_sum (fun j _ ↦ hPAP_psd.eigenvalues₀_nonneg j)
          (Finset.mem_univ (⟨0, by simp; omega⟩ : Fin (Fintype.card (Fin k))))
      exact (heq_lhs ▸ hj).trans (heq_rhs ▸ h0_le_tr)
    have hreg_nonneg :
        0 ≤ α * ∑ i : Fin n, Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2) :=
      mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    dsimp only
    rw [occa21EpsObj_def]
    have hdiv_le : (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace ≤ (Matrix.nuclearNorm D) ^ 2 / c :=
      (div_le_div_of_nonneg_right hD_sq (lt_of_lt_of_le hc_pos hA_ge).le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hc_pos hA_ge)
    linarith
  · refine ⟨0, fun _ hy ↦ ?_⟩
    rcases hy with ⟨P, hP, rfl⟩
    exact False.elim (hkn (mem_stiefelMatrixSet_iff.mp hP).le_of_fin)

/-- Convergence of the objective sequence `j ↦ f_{ε₀}(P^{(j)})` of Algorithm 1 to its supremum,
together with vanishing of the top-`k` Ky Fan spectral gain `η_j → 0`. -/
theorem scfSeq_tendsto_sup_and_gain_tendsto_zero {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank) {α : ℝ} (hα : 0 ≤ α)
    {ε₀ : ℝ} (hε : ε₀ ≠ 0) (D : Matrix (Fin n) (Fin k) ℝ) (hkn : k ≤ n)
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hP₀ : P₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    let P := scfSeq A hA.isHermitian D α ε₀ hkn P₀
    Tendsto (fun j ↦ occa21EpsObj A D α ε₀ (P j)) atTop
        (𝓝 (⨆ j, occa21EpsObj A D α ε₀ (P j))) ∧
      Tendsto (fun j ↦
        (∑ r : Fin k,
          (nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ (P j)).eigenvalues₀
            ⟨r, by simp; omega⟩) -
          ((P j)ᵀ * nepvMatrixPerturbed A D α ε₀ (P j) * P j).trace)
        atTop (𝓝 0) := by
  intro P
  have hmono : Monotone (fun j ↦ occa21EpsObj A D α ε₀ (P j)) :=
    scfSeq_monotone hA hk hrank hα hε D hkn hP₀
  have hbdd : BddAbove (Set.range fun j ↦ occa21EpsObj A D α ε₀ (P j)) := by
    obtain ⟨B, hB⟩ := occa21EpsObj_bddAbove hA hk hrank hα ε₀ D
    refine ⟨B, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hB ⟨P j, (mem_psdCrossSet_iff.mp
      (scfSeq_mem_psdCrossSet A hA.isHermitian D α ε₀ hkn hP₀ j)).1, rfl⟩
  have htend : Tendsto (fun j ↦ occa21EpsObj A D α ε₀ (P j)) atTop
      (𝓝 (⨆ j, occa21EpsObj A D α ε₀ (P j))) :=
    tendsto_atTop_ciSup hmono hbdd
  refine ⟨htend, ?_⟩
  let η : ℕ → ℝ := fun j ↦
    (∑ r : Fin k,
      (nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ (P j)).eigenvalues₀
        ⟨r, by simp; omega⟩) -
      ((P j)ᵀ * nepvMatrixPerturbed A D α ε₀ (P j) * P j).trace
  have hdiff_tend :
      Tendsto (fun j ↦ 2 * (occa21EpsObj A D α ε₀ (P (j + 1)) - occa21EpsObj A D α ε₀ (P j)))
        atTop (𝓝 0) := by
    have htend_succ : Tendsto (fun j ↦ occa21EpsObj A D α ε₀ (P (j + 1))) atTop
        (𝓝 (⨆ j, occa21EpsObj A D α ε₀ (P j))) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    simpa using (htend_succ.sub htend).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
    (fun j ↦ ?_) (fun j ↦ ?_)
  · exact (scfStep_ascent hA hk hrank hα hε D hkn
      (scfSeq_mem_psdCrossSet A hA.isHermitian D α ε₀ hkn hP₀ j)).1
  · have hasc := (scfStep_ascent hA hk hrank hα hε D hkn
      (scfSeq_mem_psdCrossSet A hA.isHermitian D α ε₀ hkn hP₀ j)).2
    change occa21EpsObj A D α ε₀ (P (j + 1)) ≥ occa21EpsObj A D α ε₀ (P j) + η j / 2 at hasc
    dsimp only
    linarith

end SCF

end Papers.arxiv_2502_18633

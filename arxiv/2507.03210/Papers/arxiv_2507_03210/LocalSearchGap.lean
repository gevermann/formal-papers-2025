module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Ahipasaoglu, Stefano Cipolla, Jacek
   Gondzio, "A column generation approach to exact experimental design", arXiv:2507.03210,
   https://arxiv.org/abs/2507.03210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03210.ColumnGeneration
public import Papers.arxiv_2507_03210.LocalSearch

/-!
# End-to-End `ColGen-LS` Pipeline, Relative MIP Optimality Gaps, and Benchmarks

This module formalizes, under standard Lean axioms, the combined `ColGen-LS` column-generation
and local-search pipeline, the relative MIP optimality gap analysis from Section 5.3 of
Ahipasaoglu, Cipolla, and Gondzio (arXiv:2507.03210), and non-degenerate intended-domain
benchmarks:

1. **Combined `ColGen-LS` pipeline and end-to-end worst-case guarantee**:
   `colGenLS` composing Harman–Pronzato column generation (`hpColumnGen`) with best-improvement
   single-exchange local search (`bestLocalSearch`) on the identified optimal support, together
   with `colGenLS_worst_case_guarantee` establishing finite termination, primal-dual KKT
   optimality, exact-design feasibility, logarithmic and multiplicative worst-case approximation
   bounds, and nonnegativity of the scale-consistent relative MIP gaps, plus
   `exists_colGenLS_of_rank_eq` discharging all initializations from `X.rank = n` and `n ≤ N`.
2. **Unscaled relative MIP gap and scale-mismatch counterexample**:
   The unscaled relative gap `rawRelativeGap` comparing `fisherMatrix X u_star` (`∑ u = 1`)
   against the unnormalized size-`N` Gram matrix `G`, its exact lower bound
   `rawRelativeGap_ge_bestRawGap`, and the concrete non-degenerate counterexample
   `rawRelativeGap_neg_counterexample` (`n = 2`, `m = 4`, `N = 2`, `rawRelativeGap = -1`).
3. **Scale-consistent relative MIP gaps**:
   The normalized gap `normalizedRelativeGap` (comparing `fisherMatrix X u_star` with
   `(1 / N) • G`) and the scaled gap `scaledRelativeGap` (comparing `X (N U*) Xᵀ` with `G`),
   both proved nonnegative and bounded below by the exact optimum gap.
4. **Joint intended-domain benchmarks and Harman–Pronzato elimination witness**:
   `intended_domain_benchmark_fin2_fin4_N3` (`n = 2`, `m = 4`, `N = 3`) verifying full row rank,
   exact KKT pair with strict support reduction, local-search stationarity, existence of an exact
   $D$-optimal design, and the worst-case multiplicative determinant bound; and
   `harmanPronzato_elimination_witness_fin2_fin4` exhibiting an exact rational suboptimal iterate
   eliminating both interior points while retaining both optimal support points.

## Main declarations

* `Papers.arxiv_2507_03210.colGenLS`,
  `Papers.arxiv_2507_03210.colGenLS_worst_case_guarantee`,
  `Papers.arxiv_2507_03210.exists_colGenLS_of_rank_eq`.
* `Papers.arxiv_2507_03210.rawRelativeGap`,
  `Papers.arxiv_2507_03210.rawRelativeGap_ge_bestRawGap`,
  `Papers.arxiv_2507_03210.rawRelativeGap_neg_counterexample`.
* `Papers.arxiv_2507_03210.normalizedRelativeGap`,
  `Papers.arxiv_2507_03210.normalizedRelativeGap_bounds`,
  `Papers.arxiv_2507_03210.scaledRelativeGap`,
  `Papers.arxiv_2507_03210.scaledRelativeGap_bounds`.
* `Papers.arxiv_2507_03210.intended_domain_benchmark_fin2_fin4_N3`,
  `Papers.arxiv_2507_03210.harmanPronzato_elimination_witness_fin2_fin4`.

## Source correspondence

* Section 3.3 (`\label{HPconstant}`, lines 468–479):
  `harmanPronzato_elimination_witness_fin2_fin4`.
* Section 5.3 (`\label{sec:exact-D_optimal-experiments}`, line 1032, `ColGen-LS` pipeline):
  `colGenLS`, `colGenLS_worst_case_guarantee`, `exists_colGenLS_of_rank_eq`,
  `intended_domain_benchmark_fin2_fin4_N3`.
* Section 5.3 (lines 1126–1134, Relative MIP Gap
  `(log det(X U* Xᵀ) - log det G) / |log det(X U* Xᵀ)|`):
  `rawRelativeGap`, `rawRelativeGap_ge_bestRawGap`, `rawRelativeGap_neg_counterexample`,
  `normalizedRelativeGap`, `normalizedRelativeGap_bounds`, `scaledRelativeGap`,
  `scaledRelativeGap_bounds`.

## Formalization notes

* In Section 5.3 (`Exact_D_Optimal_Revision.tex`, lines 1128–1133), the relative MIP gap is stated
  using the unnormalized Gram matrix `G` (summing `N` trials) directly against the normalized
  continuous Fisher matrix `X U* Xᵀ` (summing to `1`), without rescaling by `N` or `1 / N`; when
  `N > 1`, this ratio can be strictly negative (formalized in `rawRelativeGap_neg_counterexample`).
  The scale-consistent formulations `normalizedRelativeGap` and `scaledRelativeGap` restore
  nonnegativity.
-/

public section

namespace Papers.arxiv_2507_03210

open scoped Matrix

section RelativeGapAndBenchmarks

/-- Unscaled relative MIP optimality gap:
`(log det(X U* Xᵀ) - log det G) / |log det(X U* Xᵀ)|`.
Because `fisherMatrix X u_star` uses unit-simplex weights (`∑ u = 1`) while `G` is unnormalized
(`∑ count_I = N`), this quantity can be strictly negative when `N > 1`. -/
noncomputable def rawRelativeGap {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.log (fisherMatrix X u_star).det - Real.log G.det) / |Real.log (fisherMatrix X u_star).det|

theorem rawRelativeGap_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    rawRelativeGap X u_star G =
      (Real.log (fisherMatrix X u_star).det - Real.log G.det) /
        |Real.log (fisherMatrix X u_star).det| := by
  unfold rawRelativeGap; rfl

/-- Lower bound on `rawRelativeGap` against the best achievable exact design of size `N`. -/
theorem rawRelativeGap_ge_bestRawGap {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ} {S : Finset κ} {N : ℕ}
    {I : Multiset κ} (hN : 0 < N) (hE : IsExactDOptimal X N u_E_star)
    (hvalid : IsLocalSearchValidInput X S N I) :
    rawRelativeGap X u_star (gramMultiset X I) ≥
      (Real.log (fisherMatrix X u_star).det -
        Real.log (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det) /
        |Real.log (fisherMatrix X u_star).det| := by
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdet_le := hE.det_le (isExactFeasible_multisetWeights hN hvalid.card_eq)
  have hN_pow_pos : 0 < (N : ℝ) ^ n := pow_pos hN_real_pos n
  have hG_eq :
      (gramMultiset X I).det = (N : ℝ) ^ n * (fisherMatrix X (multisetWeights N I)).det := by
    rw [← mul_smul_diagonal_multisetWeights_mul_transpose X hN I, Matrix.mul_smul,
      Matrix.smul_mul, ← fisherMatrix_def, Matrix.det_smul, Fintype.card_fin]
  have hE_eq :
      (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det =
        (N : ℝ) ^ n * (fisherMatrix X u_E_star).det := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← fisherMatrix_def, Matrix.det_smul, Fintype.card_fin]
  have hdet_GE :
      (gramMultiset X I).det ≤ (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det := by
    rw [hG_eq, hE_eq]
    exact mul_le_mul_of_nonneg_left hdet_le hN_pow_pos.le
  have hlog_le :
      Real.log (gramMultiset X I).det ≤
        Real.log (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det :=
    (Real.log_le_log_iff hvalid.posDef.det_pos
      (hE_eq ▸ mul_pos hN_pow_pos hE.posDef.det_pos)).mpr hdet_GE
  rw [rawRelativeGap_def]
  exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)

/-- **Concrete Counterexample to `rawRelativeGap ≥ 0`**:
for `n = 2`, `m = 4`, `N = 2`, `X_cex = [2e₁ | 2e₂ | e₁ | e₂]` has rank `2`,
`u_cex = (1/2, 1/2, 0, 0)` is both continuous primal-optimal (`log det = log 4 ≠ 0`) and exact
`D`-optimal, `I_cex = {0, 1}` is a valid stationary fixed point of `bestLocalSearch` on
`S_cex = primalSupport u_cex`, yet
`rawRelativeGap X_cex u_cex (bestLocalSearch X_cex S_cex I_cex).1 = -1 < 0`. -/
theorem rawRelativeGap_neg_counterexample :
    let X_cex : Matrix (Fin 2) (Fin 4) ℝ :=
      designMatrix fun i j ↦
        match i, j with
        | 0, 0 => 2 | 0, 1 => 0
        | 1, 0 => 0 | 1, 1 => 2
        | 2, 0 => 1 | 2, 1 => 0
        | 3, 0 => 0 | 3, 1 => 1
    let u_cex : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    let I_cex : Multiset (Fin 4) := ({0, 1} : Multiset (Fin 4))
    let S_cex : Finset (Fin 4) := primalSupport u_cex
    X_cex.rank = 2 ∧
      IsPrimalOptimal X_cex u_cex ∧
      Real.log (fisherMatrix X_cex u_cex).det ≠ 0 ∧
      IsExactDOptimal X_cex 2 u_cex ∧
      IsLocalSearchValidInput X_cex S_cex 2 I_cex ∧
      bestLocalSearch X_cex S_cex I_cex = (gramMultiset X_cex I_cex, I_cex) ∧
      rawRelativeGap X_cex u_cex (bestLocalSearch X_cex S_cex I_cex).1 = -1 ∧
      rawRelativeGap X_cex u_cex (bestLocalSearch X_cex S_cex I_cex).1 < 0 := by
  intro X_cex u_cex I_cex S_cex
  have hM_eq : fisherMatrix X_cex u_cex = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fisherMatrix_eq_sum_elemInfoMatrix]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, ProbabilityTheory.elemInfoMatrix_apply, X_cex, u_cex]
  have hM_pd : (fisherMatrix X_cex u_cex).PosDef :=
    hM_eq ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hu_feas : IsPrimalFeasible u_cex := by
    rw [isPrimalFeasible_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [u_cex]⟩
    simp [Fin.sum_univ_four, u_cex]; norm_num
  have hrank : X_cex.rank = 2 := fisherMatrix_posDef_imp_rank_eq hu_feas.nonneg hM_pd
  have hM_inv : (fisherMatrix X_cex u_cex)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hopt : IsPrimalOptimal X_cex u_cex := by
    rw [isPrimalOptimal_iff_quadForm_le X_cex hu_feas hM_pd]
    intro i; rw [hM_inv]
    fin_cases i <;>
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_cex, designMatrix_apply] <;> norm_num
  have hM_det : (fisherMatrix X_cex u_cex).det = 4 := by
    rw [hM_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  have hex_feas : IsExactFeasible 2 u_cex := by
    rw [isExactFeasible_iff]
    refine ⟨by omega, hu_feas.sum_eq_one, hu_feas.nonneg, fun i ↦ ?_⟩
    fin_cases i <;> [exact ⟨1, by norm_num [u_cex]⟩; exact ⟨1, by norm_num [u_cex]⟩;
      exact ⟨0, by norm_num [u_cex]⟩; exact ⟨0, by norm_num [u_cex]⟩]
  have hex_opt : IsExactDOptimal X_cex 2 u_cex :=
    (isExactDOptimal_iff_det_le X_cex 2 u_cex).mpr
      ⟨hex_feas, hM_pd, fun u hu ↦ hopt.det_le hu.isPrimalFeasible⟩
  have hS_eq : S_cex = ({0, 1} : Finset (Fin 4)) := by
    ext i; rw [mem_primalSupport_iff]; fin_cases i <;> norm_num [u_cex]
  have hG_eq : gramMultiset X_cex I_cex = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hI : I_cex = (0 : Fin 4) ::ₘ (1 : Fin 4) ::ₘ 0 := rfl
    rw [hI, gramMultiset_cons, gramMultiset_cons, gramMultiset_zero, add_zero]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ProbabilityTheory.elemInfoMatrix_apply, X_cex] <;> norm_num
  have hG_det : (gramMultiset X_cex I_cex).det = 16 := by
    rw [hG_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  have hvalid : IsLocalSearchValidInput X_cex S_cex 2 I_cex := by
    rw [isLocalSearchValidInput_iff]
    refine ⟨rfl, fun i hi ↦ ?_, by rw [hG_det]; norm_num⟩
    rw [hS_eq]
    rcases (by simpa [I_cex] using hi : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  have hstat : IsLocalSearchStationary X_cex S_cex I_cex := by
    rw [isLocalSearchStationary_iff]
    intro i hi j hj; rw [hS_eq] at hj; rw [hG_det]
    rcases (by simpa [I_cex] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl
    · rw [sub_add_cancel, hG_det]
    · have hmat :
          gramMultiset X_cex I_cex - ProbabilityTheory.elemInfoMatrix (col X_cex 0) +
              ProbabilityTheory.elemInfoMatrix (col X_cex 1) = Matrix.diagonal ![0, 8] := by
        rw [hG_eq]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [ProbabilityTheory.elemInfoMatrix_apply, X_cex] <;> norm_num
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    · have hmat :
          gramMultiset X_cex I_cex - ProbabilityTheory.elemInfoMatrix (col X_cex 1) +
              ProbabilityTheory.elemInfoMatrix (col X_cex 0) = Matrix.diagonal ![8, 0] := by
        rw [hG_eq]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [ProbabilityTheory.elemInfoMatrix_apply, X_cex] <;> norm_num
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    · rw [sub_add_cancel, hG_det]
  have hbls : bestLocalSearch X_cex S_cex I_cex = (gramMultiset X_cex I_cex, I_cex) :=
    bestLocalSearch_eq_of_stationary X_cex S_cex hstat
  have hgap : rawRelativeGap X_cex u_cex (bestLocalSearch X_cex S_cex I_cex).1 = -1 := by
    rw [hbls, rawRelativeGap_def, hM_det, hG_det]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog16 : Real.log (16 : ℝ) = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog16, abs_of_pos hlog4_pos]
    field_simp [hlog4_pos.ne']; ring
  exact ⟨hrank, hopt, by rw [hM_det]; exact ne_of_gt (Real.log_pos (by norm_num)),
    hex_opt, hvalid, hbls, hgap, by linarith⟩

/-- Scale-consistent normalized relative MIP optimality gap: compares `fisherMatrix X u_star`
with the normalized exact Fisher matrix `(1 / N) • G`. -/
noncomputable def normalizedRelativeGap {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) (N : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.log (fisherMatrix X u_star).det - Real.log (((1 / (N : ℝ)) • G).det)) /
    |Real.log (fisherMatrix X u_star).det|

theorem normalizedRelativeGap_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) (N : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) :
    normalizedRelativeGap X u_star N G =
      (Real.log (fisherMatrix X u_star).det - Real.log (((1 / (N : ℝ)) • G).det)) /
        |Real.log (fisherMatrix X u_star).det| := by
  unfold normalizedRelativeGap; rfl

/-- Scale-consistent unnormalized relative MIP optimality gap: compares
`X * (N • diagonal u_star) * Xᵀ` with the size-`N` Gram matrix `G`. -/
noncomputable def scaledRelativeGap {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) (N : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det - Real.log G.det) /
    |Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det|

theorem scaledRelativeGap_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) (N : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) :
    scaledRelativeGap X u_star N G =
      (Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det - Real.log G.det) /
        |Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det| := by
  unfold scaledRelativeGap; rfl

/-- Nonnegativity and exact-optimum lower bound for `normalizedRelativeGap`. -/
theorem normalizedRelativeGap_bounds {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ} {S : Finset κ} {N : ℕ}
    {I : Multiset κ} (hN : 0 < N) (hopt : IsPrimalOptimal X u_star)
    (hE : IsExactDOptimal X N u_E_star) (hvalid : IsLocalSearchValidInput X S N I) :
    let bestNormGap :=
      (Real.log (fisherMatrix X u_star).det - Real.log (fisherMatrix X u_E_star).det) /
        |Real.log (fisherMatrix X u_star).det|
    0 ≤ bestNormGap ∧
      bestNormGap ≤ normalizedRelativeGap X u_star N (gramMultiset X I) ∧
      0 ≤ normalizedRelativeGap X u_star N (gramMultiset X I) := by
  have hM_I_eq : fisherMatrix X (multisetWeights N I) = (1 / (N : ℝ)) • gramMultiset X I :=
    fisherMatrix_multisetWeights X N I
  have hM_I_pos : (fisherMatrix X (multisetWeights N I)).PosDef := by
    rw [hM_I_eq, one_div]
    exact hvalid.posDef.smul (inv_pos.mpr (Nat.cast_pos.mpr hN))
  have hE_rel := primalObj_exact_le_primalObj_rel hE.isExactFeasible hE.posDef hopt
  have hI_E := hE.primalObj_le (isExactFeasible_multisetWeights hN hvalid.card_eq) hM_I_pos
  have h0_best :
      0 ≤ (Real.log (fisherMatrix X u_star).det - Real.log (fisherMatrix X u_E_star).det) /
        |Real.log (fisherMatrix X u_star).det| := by
    rw [primalObj_def, primalObj_def] at hE_rel
    exact div_nonneg (by linarith) (abs_nonneg _)
  have hbest_le :
      (Real.log (fisherMatrix X u_star).det - Real.log (fisherMatrix X u_E_star).det) /
          |Real.log (fisherMatrix X u_star).det| ≤
        normalizedRelativeGap X u_star N (gramMultiset X I) := by
    rw [normalizedRelativeGap_def, ← hM_I_eq]
    rw [primalObj_def, primalObj_def] at hI_E
    exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
  exact ⟨h0_best, hbest_le, h0_best.trans hbest_le⟩

/-- Nonnegativity and exact-optimum lower bound for `scaledRelativeGap`. -/
theorem scaledRelativeGap_bounds {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ} {S : Finset κ} {N : ℕ}
    {I : Multiset κ} (hN : 0 < N) (hopt : IsPrimalOptimal X u_star)
    (hE : IsExactDOptimal X N u_E_star) (hvalid : IsLocalSearchValidInput X S N I) :
    let bestScaledGap :=
      (Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det -
        Real.log (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det) /
        |Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det|
    0 ≤ bestScaledGap ∧
      bestScaledGap ≤ scaledRelativeGap X u_star N (gramMultiset X I) ∧
      0 ≤ scaledRelativeGap X u_star N (gramMultiset X I) := by
  have hN_pow_pos : 0 < (N : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hN) n
  have hG_eq :
      (gramMultiset X I).det = (N : ℝ) ^ n * (fisherMatrix X (multisetWeights N I)).det := by
    rw [← mul_smul_diagonal_multisetWeights_mul_transpose X hN I, Matrix.mul_smul,
      Matrix.smul_mul, ← fisherMatrix_def, Matrix.det_smul, Fintype.card_fin]
  have hE_eq :
      (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det =
        (N : ℝ) ^ n * (fisherMatrix X u_E_star).det := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← fisherMatrix_def, Matrix.det_smul, Fintype.card_fin]
  have hstar_eq :
      (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det =
        (N : ℝ) ^ n * (fisherMatrix X u_star).det := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← fisherMatrix_def, Matrix.det_smul, Fintype.card_fin]
  have hE_det_pos : 0 < (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det :=
    hE_eq ▸ mul_pos hN_pow_pos hE.posDef.det_pos
  have hstar_det_pos : 0 < (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det :=
    hstar_eq ▸ mul_pos hN_pow_pos hopt.posDef.det_pos
  have hlog_E_star :
      Real.log (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det ≤
        Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det := by
    refine (Real.log_le_log_iff hE_det_pos hstar_det_pos).mpr ?_
    rw [hE_eq, hstar_eq]
    exact mul_le_mul_of_nonneg_left (det_exact_le_det_rel hE.isExactFeasible hopt) hN_pow_pos.le
  have hlog_G_E :
      Real.log (gramMultiset X I).det ≤
        Real.log (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det := by
    refine (Real.log_le_log_iff hvalid.posDef.det_pos hE_det_pos).mpr ?_
    rw [hG_eq, hE_eq]
    exact mul_le_mul_of_nonneg_left (hE.det_le (isExactFeasible_multisetWeights hN hvalid.card_eq))
      hN_pow_pos.le
  have h0_best :
      0 ≤ (Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det -
        Real.log (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det) /
        |Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det| :=
    div_nonneg (by linarith) (abs_nonneg _)
  have hbest_le :
      (Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det -
          Real.log (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det) /
          |Real.log (X * ((N : ℝ) • Matrix.diagonal u_star) * Xᵀ).det| ≤
        scaledRelativeGap X u_star N (gramMultiset X I) := by
    rw [scaledRelativeGap_def]
    exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
  exact ⟨h0_best, hbest_le, h0_best.trans hbest_le⟩

/-- **Non-Degenerate Intended-Domain Benchmark (`n = 2`, `m = 4`, `N = 3`)**:
on `X_bench = [2e₁ | 2e₂ | (1/2)e₁ | (1/2)e₂]` with `N = 3 > 2 = n`, verifies full row rank,
exact KKT witness `(u_star, H_star)` with strict support reduction `|S| = 2 < 4`, local-search
validity and stationarity of `I₀ = {0, 1, 1}` on `S = primalSupport u_star`, existence of an
exact $D$-optimal design `u_E_star`, and explicit satisfaction of the multiplicative determinant
bound. -/
theorem intended_domain_benchmark_fin2_fin4_N3 :
    let X_bench : Matrix (Fin 2) (Fin 4) ℝ :=
      designMatrix fun i j ↦
        match i, j with
        | 0, 0 => 2     | 0, 1 => 0
        | 1, 0 => 0     | 1, 1 => 2
        | 2, 0 => 1 / 2 | 2, 1 => 0
        | 3, 0 => 0     | 3, 1 => 1 / 2
    let u_star : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    let H_star : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 2]
    let I₀ : Multiset (Fin 4) := ({0, 1, 1} : Multiset (Fin 4))
    X_bench.rank = 2 ∧
      IsKKTPair X_bench u_star H_star ∧
      (primalSupport u_star).card = 2 ∧
      (primalSupport u_star).card < 4 ∧
      IsLocalSearchValidInput X_bench (primalSupport u_star) 3 I₀ ∧
      IsLocalSearchStationary X_bench (primalSupport u_star) I₀ ∧
      ∃ u_E_star : Fin 4 → ℝ, IsExactDOptimal X_bench 3 u_E_star ∧
        (gramMultiset X_bench I₀).det ≥
          (((3 : ℝ) - (2 : ℝ) + 1) / (3 : ℝ)) ^ 2 *
            (X_bench * ((3 : ℝ) • Matrix.diagonal u_E_star) * X_benchᵀ).det := by
  intro X_bench u_star H_star I₀
  have hM_eq : fisherMatrix X_bench u_star = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fisherMatrix_eq_sum_elemInfoMatrix]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, ProbabilityTheory.elemInfoMatrix_apply, X_bench, u_star]
  have hH_eq : H_star = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [H_star]
  have hM_pd : (fisherMatrix X_bench u_star).PosDef :=
    hM_eq ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hrank : X_bench.rank = 2 :=
    fisherMatrix_posDef_imp_rank_eq (fun i ↦ by fin_cases i <;> norm_num [u_star]) hM_pd
  have hH_inv : H_star⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [hH_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hkkt : IsKKTPair X_bench u_star H_star := by
    rw [isKKTPair_iff]
    refine ⟨hH_eq ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2), fun i ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [u_star], fun i ↦ ?_, ?_⟩
    · rw [hH_eq]; fin_cases i <;>
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench, designMatrix_apply]
      all_goals norm_num
    · rw [hH_eq]; fin_cases i <;>
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench, u_star,
          designMatrix_apply]
    · rw [hH_inv, hM_eq, neg_add_cancel]
  have hS_eq : primalSupport u_star = ({0, 1} : Finset (Fin 4)) := by
    ext i; rw [mem_primalSupport_iff]; fin_cases i <;> norm_num [u_star]
  have hG_eq : gramMultiset X_bench I₀ = Matrix.diagonal ![4, 8] := by
    have hI : I₀ = (0 : Fin 4) ::ₘ (1 : Fin 4) ::ₘ (1 : Fin 4) ::ₘ 0 := rfl
    rw [hI, gramMultiset_cons, gramMultiset_cons, gramMultiset_cons, gramMultiset_zero, add_zero]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ProbabilityTheory.elemInfoMatrix_apply, X_bench] <;> norm_num
  have hG_det : (gramMultiset X_bench I₀).det = 32 := by
    rw [hG_eq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hvalid : IsLocalSearchValidInput X_bench (primalSupport u_star) 3 I₀ := by
    rw [isLocalSearchValidInput_iff]
    refine ⟨rfl, fun i hi ↦ ?_, by rw [hG_det]; norm_num⟩
    rw [hS_eq]
    rcases (by simpa [I₀] using hi : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  have hstat : IsLocalSearchStationary X_bench (primalSupport u_star) I₀ := by
    rw [isLocalSearchStationary_iff]
    intro i hi j hj; rw [hS_eq] at hj; rw [hG_det]
    rcases (by simpa [I₀] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl
    · rw [sub_add_cancel, hG_det]
    · have hmat :
          gramMultiset X_bench I₀ - ProbabilityTheory.elemInfoMatrix (col X_bench 0) +
              ProbabilityTheory.elemInfoMatrix (col X_bench 1) = Matrix.diagonal ![0, 12] := by
        rw [hG_eq]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [ProbabilityTheory.elemInfoMatrix_apply, X_bench] <;> norm_num
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    · have hmat :
          gramMultiset X_bench I₀ - ProbabilityTheory.elemInfoMatrix (col X_bench 1) +
              ProbabilityTheory.elemInfoMatrix (col X_bench 0) = Matrix.diagonal ![8, 4] := by
        rw [hG_eq]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [ProbabilityTheory.elemInfoMatrix_apply, X_bench] <;> norm_num
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    · rw [sub_add_cancel, hG_det]
  obtain ⟨u_E_star, hE_opt⟩ := exists_isExactDOptimal X_bench (N := 3) hrank (by norm_num)
  have hopt : IsPrimalOptimal X_bench u_star :=
    ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal X_bench u_star H_star).mp hkkt).1
  have hS_card : (primalSupport u_star).card = 2 := by rw [hS_eq]; decide
  exact ⟨hrank, hkkt, hS_card, by omega, hvalid, hstat, u_E_star, hE_opt,
    det_ge_pow_mul_det_exactOptimal hopt Finset.Subset.rfl hE_opt hvalid hstat⟩

/-- Combined `ColGen-LS` pipeline: computes a global continuous primal-dual optimal solution
`(u_star, H_star)` via Harman–Pronzato column generation `hpColumnGen`, then runs best-improvement
single-exchange local search `bestLocalSearch` restricted to `primalSupport u_star` starting from
`I₀`. -/
noncomputable def colGenLS {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef)
    (I₀ : Multiset κ) :
    ((κ → ℝ) × Matrix (Fin n) (Fin n) ℝ) × (Matrix (Fin n) (Fin n) ℝ × Multiset κ) :=
  let cg := hpColumnGen X n₀ hn₀ u₀ hu₀ hpd
  (cg, bestLocalSearch X (primalSupport cg.1) I₀)

theorem colGenLS_def {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef)
    (I₀ : Multiset κ) :
    colGenLS X n₀ hn₀ u₀ hu₀ hpd I₀ =
      (hpColumnGen X n₀ hn₀ u₀ hu₀ hpd,
        bestLocalSearch X (primalSupport (hpColumnGen X n₀ hn₀ u₀ hu₀ hpd).1) I₀) := by
  unfold colGenLS; rfl

/-- **End-to-End `ColGen-LS` Worst-Case Guarantee**:
for any valid initial multiset `I₀` of size `N` on the optimal support identified by
`hpColumnGen` and any exact $D$-optimal design `u_E_star` of size `N`, the combined pipeline
`out = colGenLS X n₀ hn₀ u₀ hu₀ hpd I₀` jointly guarantees:
1. finite column-generation termination in strictly fewer than `2 ^ Fintype.card κ` iterations;
2. global KKT, primal, and dual optimality of `(out.1.1, out.1.2)`;
3. Gram consistency, input validity, and single-exchange stationarity of `(out.2.1, out.2.2)` on
   `primalSupport out.1.1`;
4. exact size-`N` design feasibility of `multisetWeights N out.2.2`;
5. the logarithmic worst-case bounds against both `primalObj X out.1.1` and `primalObj X u_E_star`;
6. the multiplicative determinant bound against `(X * (N • diagonal u_E_star) * Xᵀ).det`; and
7. nonnegativity of both scale-consistent relative MIP optimality gaps. -/
theorem colGenLS_worst_case_guarantee {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef)
    {N : ℕ} {I₀ : Multiset κ} {u_E_star : κ → ℝ}
    (hvalid : IsLocalSearchValidInput X (primalSupport (hpColumnGen X n₀ hn₀ u₀ hu₀ hpd).1) N I₀)
    (hE : IsExactDOptimal X N u_E_star) :
    let out := colGenLS X n₀ hn₀ u₀ hu₀ hpd I₀
    hpColumnGenSteps X n₀ hn₀ u₀ hu₀ hpd < 2 ^ Fintype.card κ ∧
      (IsKKTPair X out.1.1 out.1.2 ∧ IsPrimalOptimal X out.1.1 ∧ IsDualOptimal X out.1.2) ∧
      (out.2.1 = gramMultiset X out.2.2 ∧
        IsLocalSearchValidInput X (primalSupport out.1.1) N out.2.2 ∧
        IsLocalSearchStationary X (primalSupport out.1.1) out.2.2) ∧
      IsExactFeasible N (multisetWeights N out.2.2) ∧
      (Real.log (((1 / (N : ℝ)) • out.2.1).det) ≥ -localSearchLoss n N + primalObj X out.1.1 ∧
        -localSearchLoss n N + primalObj X out.1.1 ≥ -localSearchLoss n N + primalObj X u_E_star) ∧
      out.2.1.det ≥
        (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
          (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det ∧
      (0 ≤ normalizedRelativeGap X out.1.1 N out.2.1 ∧
        0 ≤ scaledRelativeGap X out.1.1 N out.2.1) := by
  dsimp only
  rw [colGenLS_def]
  dsimp only
  have hterm := hpColumnGen_terminates X n₀ hn₀ u₀ hu₀ hpd
  have hkkt := hpColumnGen_isKKTPair X n₀ hn₀ u₀ hu₀ hpd
  obtain ⟨hG, hval_out, _, _, hstat_out⟩ := bestLocalSearch_spec hvalid
  have hN_pos : 0 < N := lt_of_lt_of_le (NeZero.pos n) hvalid.le_N
  have hloss :=
    log_det_inv_smul_ge_sub_localSearchLoss_bestLocalSearch hkkt.2.1 Finset.Subset.rfl hE hvalid
  have hdet :=
    det_ge_pow_mul_det_exactOptimal_bestLocalSearch hkkt.2.1 Finset.Subset.rfl hE hvalid
  have hnorm_gap := (normalizedRelativeGap_bounds hN_pos hkkt.2.1 hE hval_out).2.2
  have hscal_gap := (scaledRelativeGap_bounds hN_pos hkkt.2.1 hE hval_out).2.2
  exact ⟨hterm, hkkt, ⟨hG, hval_out, hstat_out⟩,
    isExactFeasible_multisetWeights hN_pos hval_out.card_eq,
    hloss, hdet, ⟨hG.symm ▸ hnorm_gap, hG.symm ▸ hscal_gap⟩⟩

/-- **Full-Rank End-to-End `ColGen-LS` Existence & Guarantee**:
starting solely from `X.rank = n` (`n ≥ 1`), batch size `n₀ > 0`, and budget `n ≤ N`,
`u₀ := initCoreWeights hX` initializes `hpColumnGen`, yields a valid size-`N` multiset `I₀` on
the identified optimal support and an exact $D$-optimal design `u_E_star`, and satisfies all
worst-case guarantees of `colGenLS_worst_case_guarantee`. -/
theorem exists_colGenLS_of_rank_eq {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) (n₀ : ℕ) (hn₀ : 0 < n₀) {N : ℕ} (hN : n ≤ N) :
    let u₀ := initCoreWeights hX
    let hu₀ := (isPrimalFeasible_initCoreWeights hX).nonneg
    let hpd := fisherMatrix_initCoreWeights_posDef hX
    ∃ (I₀ : Multiset κ) (u_E_star : κ → ℝ),
      IsLocalSearchValidInput X (primalSupport (hpColumnGen X n₀ hn₀ u₀ hu₀ hpd).1) N I₀ ∧
      IsExactDOptimal X N u_E_star ∧
      let out := colGenLS X n₀ hn₀ u₀ hu₀ hpd I₀
      hpColumnGenSteps X n₀ hn₀ u₀ hu₀ hpd < 2 ^ Fintype.card κ ∧
        (IsKKTPair X out.1.1 out.1.2 ∧ IsPrimalOptimal X out.1.1 ∧ IsDualOptimal X out.1.2) ∧
        (out.2.1 = gramMultiset X out.2.2 ∧
          IsLocalSearchValidInput X (primalSupport out.1.1) N out.2.2 ∧
          IsLocalSearchStationary X (primalSupport out.1.1) out.2.2) ∧
        IsExactFeasible N (multisetWeights N out.2.2) ∧
        (Real.log (((1 / (N : ℝ)) • out.2.1).det) ≥ -localSearchLoss n N + primalObj X out.1.1 ∧
          -localSearchLoss n N + primalObj X out.1.1 ≥
            -localSearchLoss n N + primalObj X u_E_star) ∧
        out.2.1.det ≥
          (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
            (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det ∧
        (0 ≤ normalizedRelativeGap X out.1.1 N out.2.1 ∧
          0 ≤ scaledRelativeGap X out.1.1 N out.2.1) := by
  intro u₀ hu₀ hpd
  have hkkt := (hpColumnGen_isKKTPair X n₀ hn₀ u₀ hu₀ hpd).1
  obtain ⟨I₀, hvalid⟩ := exists_validLocalSearchInit_of_kkt hkkt hN
  obtain ⟨u_E_star, hE⟩ := exists_isExactDOptimal X hX hN
  exact ⟨I₀, u_E_star, hvalid, hE,
    colGenLS_worst_case_guarantee X n₀ hn₀ u₀ hu₀ hpd hvalid hE⟩

/-- **Exact Rational Harman–Pronzato Support-Elimination Witness (`n = 2`, `m = 4`)**:
on `X_bench = [2e₁ | 2e₂ | (1/2)e₁ | (1/2)e₂]` with strictly positive suboptimal weights
`u₀ = ![11/30, 11/30, 2/15, 2/15]`, the Fisher matrix is `(3/2) • 1` with inverse `(2/3) • 1`,
the pricing violation is `2/3`, the Harman–Pronzato threshold is `h_2(2/3) = 4/3`, both suboptimal
interior columns `2, 3` satisfy `MeetsHPCondition` (`1/6 < 4/3`) and are eliminated, while both
optimal support columns `0, 1` fail `MeetsHPCondition` (`8/3 ≥ 4/3`) and are retained. -/
theorem harmanPronzato_elimination_witness_fin2_fin4 :
    let X_bench : Matrix (Fin 2) (Fin 4) ℝ :=
      designMatrix fun i j ↦
        match i, j with
        | 0, 0 => 2     | 0, 1 => 0
        | 1, 0 => 0     | 1, 1 => 2
        | 2, 0 => 1 / 2 | 2, 1 => 0
        | 3, 0 => 0     | 3, 1 => 1 / 2
    let u₀ : Fin 4 → ℝ := ![11 / 30, 11 / 30, 2 / 15, 2 / 15]
    IsPrimalFeasible u₀ ∧
      (fisherMatrix X_bench u₀).PosDef ∧
      harmanPronzatoConst 2 (pricingViolation X_bench (fisherMatrix X_bench u₀)⁻¹) = 4 / 3 ∧
      MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 2) ∧
      MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 3) ∧
      ¬ MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 0) ∧
      ¬ MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 1) := by
  intro X_bench u₀
  have hu₀_feas : IsPrimalFeasible u₀ := by
    rw [isPrimalFeasible_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [u₀]⟩
    simp [Fin.sum_univ_four, u₀]; norm_num
  have hM_eq : fisherMatrix X_bench u₀ = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fisherMatrix_eq_sum_elemInfoMatrix]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, ProbabilityTheory.elemInfoMatrix_apply, X_bench, u₀] <;> norm_num
  have hM_pd : (fisherMatrix X_bench u₀).PosDef :=
    hM_eq ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3 / 2)
  have hM_inv :
      (fisherMatrix X_bench u₀)⁻¹ = (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hpv : pricingViolation X_bench (fisherMatrix X_bench u₀)⁻¹ = 2 / 3 := by
    apply le_antisymm
    · rw [pricingViolation_def, pricingViolationOn_le_iff]
      refine ⟨by norm_num, fun i _ ↦ ?_⟩
      rw [hM_inv]
      fin_cases i <;>
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench] <;> norm_num
    · have h0 := sub_le_pricingViolation X_bench (fisherMatrix X_bench u₀)⁻¹ 0
      have hq0 :
          col X_bench 0 ⬝ᵥ ((fisherMatrix X_bench u₀)⁻¹ *ᵥ col X_bench 0) - (2 : ℝ) = 2 / 3 := by
        rw [hM_inv]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench]
        norm_num
      linarith
  have hhp : harmanPronzatoConst 2 (pricingViolation X_bench (fisherMatrix X_bench u₀)⁻¹) =
      4 / 3 := by
    rw [hpv, harmanPronzatoConst_def]
    push_cast
    have hrad : (2 / 3 : ℝ) * (4 + 2 / 3 - 4 / (2 : ℝ)) = (4 / 3 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    norm_num
  have h2 : MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 2) := by
    rw [meetsHPCondition_iff, hhp, hM_inv]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench]
    norm_num
  have h3 : MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 3) := by
    rw [meetsHPCondition_iff, hhp, hM_inv]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench]
    norm_num
  have h0 : ¬ MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 0) := by
    rw [meetsHPCondition_iff, hhp, hM_inv]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench]
    norm_num
  have h1 : ¬ MeetsHPCondition X_bench (fisherMatrix X_bench u₀)⁻¹ (col X_bench 1) := by
    rw [meetsHPCondition_iff, hhp, hM_inv]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X_bench]
    norm_num
  exact ⟨hu₀_feas, hM_pd, hhp, h2, h3, h0, h1⟩

end RelativeGapAndBenchmarks

end Papers.arxiv_2507_03210

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Cristian Conde,
   "Semi-inner product and angles in Schatten ideals", arXiv:2512.00227,
   https://arxiv.org/abs/2512.00227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00227.SemiAngles
public import Papers.arxiv_2512_00227.SemiInnerProduct

/-!
# Concrete Matrix Examples in Schatten Ideals

Formalization of the finite-dimensional matrix examples in Tamara Bottazzi and Cristian Conde,
*"Semi-inner product and angles in Schatten ideals"* (`arXiv:2512.00227`):

- `Papers.arxiv_2512_00227.trace_class_polar_nonuniqueness_example` and
  `Papers.arxiv_2512_00227.erratum_ex24_zero_trace_diag_counterexample` (Example 2.4):
  non-uniqueness of `[D, A]_1` at `p = 1` across different polar decompositions of the nonzero
  rank-one projector `A` in `M_3(ℂ)` for any diagonal matrix `D` with `tr(D) ≠ 0`, together with
  the counterexample `D = diag(1, -1, 0) ≠ 0` satisfying `tr(I D) = 0`.
- `Papers.arxiv_2512_00227.matrix_two_refinement_example` (Example 3.8 (1)):
  strict refinement `δ_p(Z_0) > 0` of the modulus Cauchy--Schwarz inequality in `M_2(ℂ)` for
  `X = diag(2, 1)`, `Y = !![0, 1; 1, 0]`, and `Z_0 = !![-1, 1; 1, 2^{(p-1)/2}]` with explicit
  formula `δ_p(Z_0) = (2^{(p-1)/2} + 1)^2 (2^{p-1} + 1) (2^p + 1)^{(4 - 2p)/p}`.
- `Papers.arxiv_2512_00227.even_diag_semiInner_one_symm`,
  `Papers.arxiv_2512_00227.odd_diag_semiInner_one_symm`,
  `Papers.arxiv_2512_00227.semiAngleAlpha_symm_not_scalar_multiple`, and
  `Papers.arxiv_2512_00227.erratum_ex49_norm_formulas_counterexample` (Example 4.9 and converse
  of Corollary 4.4): non-trivial even- and odd-dimensional alternating diagonal matrices with
  `[I, Z]_p = [Z, I]_p`, explicit `2 × 2` non-scalar symmetry witness `Z = diag(1, -1)` for
  `α_{Z, I} = α_{I, Z}`, and `M_3(ℂ)` counterexample at `p = 3` to the printed norm power
  formulas `‖I‖_p = n^{2/p - 1}` and `‖Z‖_p^{2 - p} = n^{2/p - 1} a^{2 - p}`.
- `Papers.arxiv_2512_00227.erratum_ex410_two_by_two_zero_trace` and
  `Papers.arxiv_2512_00227.trace_zero_non_symm_three_by_three_example` (Section 4.1,
  lines 1117--1165): verification that for `Z = !![1, 2; -2, -1]`, the printed factor
  `W = (1 / √5) Z` is not a partial isometry, `|Z| ≠ √5 I`, and `[I, Z]_p = [Z, I]_p = 0` for
  all `p > 1`, together with the repaired `3 × 3` trace-zero matrix `Z = diag(1, 1, -2) ∈ M_3(ℂ)`
  satisfying `[Z, I]_p = 0 ≠ [I, Z]_p` for all `p > 1`, `p ≠ 2`.

## Source correspondence

`Semi_inner_product_in_bp.tex`:
- Section 2: Example 2.4 (lines 298--313).
- Section 3: Example 3.8 (1) (lines 591--645).
- Section 4.1: converse of Corollary 4.4 (line 963), Example 4.9 (`\label{ej no trivial}`,
  lines 1079--1104), and trace-zero non-symmetry example (lines 1117--1165).

## Formalization Notes

- Example 2.4 (`Semi_inner_product_in_bp.tex`, lines 305--308): the prose claim that any nonzero
  diagonal matrix `D` satisfies `tr(I D) ≠ 0` fails when `tr(D) = 0`
  (`erratum_ex24_zero_trace_diag_counterexample`, e.g., `D = diag(1, -1, 0)`);
  `trace_class_polar_nonuniqueness_example` includes the required hypothesis `∑ i, d i ≠ 0`.
- Example 4.9 (`Semi_inner_product_in_bp.tex`, lines 1089 and 1096): line 1089 prints
  `‖I‖_p = n^{2/p - 1}` (which is `‖I‖_p^{2 - p}`, whereas `‖I‖_p = n^{1/p}`), and line 1096
  prints `‖Z‖_p^{2 - p} = n^{2/p - 1} a^{2 - p}` for odd `n = 2m + 1` (ignoring the zero last
  entry, which gives `(2m)^{2/p - 1} a^{2 - p}`); both are refuted at `n = 3, p = 3` in
  `erratum_ex49_norm_formulas_counterexample`.
- Section 4.1 (`Semi_inner_product_in_bp.tex`, lines 1117--1165; `README.md#formalization-notes`
  Item 5): invalid
  polar factorization `W = (1 / √5) Z` and `W^*_{22}` sign discrepancy for
  `Z = !![1, 2; -2, -1]` (`erratum_ex410_two_by_two_zero_trace`) and its `3 × 3` repair
  `trace_zero_non_symm_three_by_three_example`.
-/

public section

noncomputable section

open Finset InnerProductSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal
open scoped NormedSpace

namespace Papers.arxiv_2512_00227

open TauCeti TauCeti.SchattenEnd

section FiniteDimHelpers

/-- Rank-one matrix unit `|e_i⟩⟨e_j|` on `EuclideanSpace ℂ (Fin n)`. -/
def rankOneBasis {n : ℕ} (i j : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  (innerSL ℂ (e j)).smulRight (e i)

private lemma clm_fin_ext {n : ℕ}
    {A B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (h : ∀ k : Fin n,
      A (EuclideanSpace.basisFun (Fin n) ℂ k) = B (EuclideanSpace.basisFun (Fin n) ℂ k)) :
    A = B := by
  apply ContinuousLinearMap.coe_inj.mp
  apply (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext
  exact h

private lemma vec_fin_ext {n : ℕ}
    {u v : EuclideanSpace ℂ (Fin n)}
    (h : ∀ k : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℂ k, u⟫_ℂ =
      ⟪EuclideanSpace.basisFun (Fin n) ℂ k, v⟫_ℂ) :
    u = v := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  apply e.repr.injective
  ext k
  rw [e.repr_apply_apply, e.repr_apply_apply]
  exact h k

private lemma rankOneBasis_apply {n : ℕ} (i j k : Fin n) :
    rankOneBasis i j (EuclideanSpace.basisFun (Fin n) ℂ k) =
      if j = k then EuclideanSpace.basisFun (Fin n) ℂ i else 0 := by
  have horth := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal
  change (innerSL ℂ ((EuclideanSpace.basisFun (Fin n) ℂ) j)).smulRight
    ((EuclideanSpace.basisFun (Fin n) ℂ) i) ((EuclideanSpace.basisFun (Fin n) ℂ) k) =
    if j = k then (EuclideanSpace.basisFun (Fin n) ℂ) i else 0
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, horth.1 j]
    norm_num
  · simp only [hjk, ↓reduceIte, horth.2 hjk, zero_smul]

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma rankOneBasis_adjoint {n : ℕ} (i j : Fin n) :
    (rankOneBasis i j)† = rankOneBasis j i := by
  have horth := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal
  refine clm_fin_ext fun k ↦ ?_
  refine vec_fin_ext fun l ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [rankOneBasis_apply]
  split_ifs with h1 h2 h2
  · subst h1; subst h2
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      horth.1, horth.1]
  · rw [horth.2 h2, inner_zero_right]
  · rw [inner_zero_left, horth.2 (Ne.symm h1)]
  · simp

private lemma operatorTrace_rankOneBasis {n : ℕ} (i j : Fin n) :
    (rankOneBasis i j).operatorTrace = if i = j then 1 else 0 := by
  have horth := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal
  have hmem : rankOneBasis i j ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one]
    exact mem_schatten_of_finiteRank 1 le_rfl inferInstance
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem
    (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis, tsum_fintype]
  simp only [OrthonormalBasis.coe_toHilbertBasis, rankOneBasis_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, horth.1 i]
      norm_num
    · intro b _ hbi
      have hne : ¬i = b := Ne.symm hbi
      simp only [hne, ↓reduceIte, inner_zero_right]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hjb : j = b
    · subst hjb
      simp only [↓reduceIte]
      exact horth.2 (Ne.symm hij)
    · simp only [hjb, ↓reduceIte, inner_zero_right]

private lemma hilbertSchmidtInner_fin {n : ℕ}
    (A B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    A.hilbertSchmidtInner B =
      ∑ i : Fin n, ⟪A (EuclideanSpace.basisFun (Fin n) ℂ i),
        B (EuclideanSpace.basisFun (Fin n) ℂ i)⟫_ℂ := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum hA hB
    (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis, tsum_fintype]
  simp only [OrthonormalBasis.coe_toHilbertBasis]

private lemma finMemTraceClass {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).finiteSubmodule := by
  rw [← OperatorIdealFamily.schatten_one]
  exact mem_schatten_of_finiteRank 1 le_rfl inferInstance

private lemma finOperatorTrace_add {n : ℕ}
    (A B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (A + B).operatorTrace = A.operatorTrace + B.operatorTrace := by
  let Ac : ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).Carrier :=
    ⟨A, finMemTraceClass A⟩
  let Bc : ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).Carrier :=
    ⟨B, finMemTraceClass B⟩
  have h := map_add (TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin n))) Ac Bc
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
    TauCeti.traceClassTraceCLM_apply] at h
  exact h

private lemma finOperatorTrace_sub {n : ℕ}
    (A B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (A - B).operatorTrace = A.operatorTrace - B.operatorTrace := by
  let Ac : ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).Carrier :=
    ⟨A, finMemTraceClass A⟩
  let Bc : ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).Carrier :=
    ⟨B, finMemTraceClass B⟩
  have h := map_sub (TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin n))) Ac Bc
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
    TauCeti.traceClassTraceCLM_apply] at h
  exact h

private lemma finOperatorTrace_smul {n : ℕ} (c : ℂ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (c • A).operatorTrace = c * A.operatorTrace := by
  let Ac : ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).Carrier :=
    ⟨A, finMemTraceClass A⟩
  have h := map_smul (TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin n))) c Ac
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply, smul_eq_mul] at h
  exact h

/-- Diagonal operator `diag(d_0, ..., d_{n-1})` on `EuclideanSpace ℂ (Fin n)`. -/
def finDiagOp {n : ℕ} (d : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ∑ i : Fin n, d i • rankOneBasis i i

private lemma finDiagOp_apply {n : ℕ} (d : Fin n → ℂ) (k : Fin n) :
    finDiagOp d (EuclideanSpace.basisFun (Fin n) ℂ k) =
      d k • EuclideanSpace.basisFun (Fin n) ℂ k := by
  dsimp only [finDiagOp]
  simp only [sum_apply, smul_apply,
    rankOneBasis_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma finDiagOp_adjoint {n : ℕ} (d : Fin n → ℂ) :
    (finDiagOp d)† = finDiagOp (fun i ↦ star (d i)) := by
  dsimp only [finDiagOp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ContinuousLinearMap.adjoint (d i • rankOneBasis i i) =
      star (d i) • (rankOneBasis i i)† := star_smul (d i) (rankOneBasis i i)
  rw [h1, rankOneBasis_adjoint]

private lemma finDiagOp_real_adjoint {n : ℕ} (d : Fin n → ℝ) :
    (finDiagOp (fun i ↦ (d i : ℂ)))† = finDiagOp (fun i ↦ (d i : ℂ)) := by
  rw [finDiagOp_adjoint]
  congr 1; ext i
  simp [Complex.conj_ofReal]

private lemma finDiagOp_comp {n : ℕ} (d₁ d₂ : Fin n → ℂ) :
    finDiagOp d₁ ∘L finDiagOp d₂ = finDiagOp (fun i ↦ d₁ i * d₂ i) := by
  refine clm_fin_ext fun k ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, finDiagOp_apply, map_smul, smul_smul, mul_comm]

private lemma operatorTrace_finDiagOp {n : ℕ} (d : Fin n → ℂ) :
    (finDiagOp d).operatorTrace = ∑ i : Fin n, d i := by
  let H := EuclideanSpace ℂ (Fin n)
  let hmem : ∀ T : H →L[ℂ] H,
      T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := fun _ ↦ by
    rw [← OperatorIdealFamily.schatten_one]
    exact mem_schatten_of_finiteRank 1 le_rfl inferInstance
  let f : Fin n → ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
    fun i ↦ ⟨d i • rankOneBasis i i, hmem _⟩
  have h1 : TauCeti.traceClassTraceCLM ℂ H (∑ i : Fin n, f i) =
      ∑ i : Fin n, TauCeti.traceClassTraceCLM ℂ H (f i) :=
    map_sum (TauCeti.traceClassTraceCLM ℂ H) f Finset.univ
  have hcoe_s : ∀ s : Finset (Fin n),
      (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (f a).toContinuousLinearMap + (∑ i ∈ s, f i).toContinuousLinearMap = _
        rw [ih]
  have hcoe : (∑ i : Fin n, f i).toContinuousLinearMap = finDiagOp d := hcoe_s Finset.univ
  rw [TauCeti.traceClassTraceCLM_apply, hcoe] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let rᵢ : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
    ⟨rankOneBasis i i, hmem _⟩
  have h2 := map_smul (TauCeti.traceClassTraceCLM ℂ H) (d i) rᵢ
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply] at h2
  change (d i • rankOneBasis i i).operatorTrace = d i * (rankOneBasis i i).operatorTrace at h2
  rw [TauCeti.traceClassTraceCLM_apply]
  change (d i • rankOneBasis i i).operatorTrace = d i
  rw [h2, operatorTrace_rankOneBasis]
  simp

private lemma finDiagOp_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ finDiagOp (fun i ↦ (d i : ℂ)) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨?_, ?_⟩
  · rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, isSelfAdjoint_iff,
      ContinuousLinearMap.star_eq_adjoint, finDiagOp_adjoint]
    simp [Complex.conj_ofReal]
  · intro x
    have hx : x = ∑ i : Fin n,
        ⟪(EuclideanSpace.basisFun (Fin n) ℂ) i, x⟫_ℂ •
          (EuclideanSpace.basisFun (Fin n) ℂ) i := by
      simpa only [(EuclideanSpace.basisFun (Fin n) ℂ).repr_apply_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr x).symm
    have happly : finDiagOp (fun i ↦ (d i : ℂ)) x =
        ∑ i : Fin n,
          ((d i : ℂ) * ⟪(EuclideanSpace.basisFun (Fin n) ℂ) i, x⟫_ℂ) •
            (EuclideanSpace.basisFun (Fin n) ℂ) i := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, finDiagOp_apply, smul_smul, mul_comm]
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, happly, sum_inner, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.re_to_complex, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hd i) (sq_nonneg _)

private lemma finDiagOp_modulus {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (finDiagOp (fun i ↦ (d i : ℂ))).modulus = finDiagOp (fun i ↦ (d i : ℂ)) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (finDiagOp_nonneg hd)).modulus_eq

private lemma finDiagOp_rpow {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {r : ℝ} (hr : 0 < r) :
    (finDiagOp (fun i ↦ (d i : ℂ))) ^ r = finDiagOp (fun i ↦ ((d i ^ r : ℝ) : ℂ)) := by
  have horth := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal
  have hA := finDiagOp_nonneg hd
  have hA_sa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (spectrum ℝ (finDiagOp (fun i ↦ (d i : ℂ)))) :=
    (Real.continuous_rpow_const hr.le).continuousOn
  refine clm_fin_ext fun k ↦ ?_
  rw [CFC.rpow_eq_cfc_real hA, finDiagOp_apply]
  have he_ne : (EuclideanSpace.basisFun (Fin n) ℂ) k ≠ 0 := by
    intro h0
    have h1 := horth.1 k
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  exact ContinuousLinearMap.cfc_apply_of_eigenvector hA_sa he_ne (finDiagOp_apply _ k) hcont

end FiniteDimHelpers

section WorkedExamples

/-- **Non-uniqueness of the `p = 1` semi-inner product across polar decompositions (Example 2.4):**
in `M_3(ℂ)`, the nonzero rank-one all-ones positive operator `A` admits three distinct
partial-isometry polar decompositions `A = I |A| = U_1 |A| = U_2 |A|` (`U_1, U_2` cyclic
permutations) such that for any diagonal matrix `D = diag(d_0, d_1, d_2)` with
`tr(D) = ∑ i, d_i ≠ 0`, `tr(U_1† D) = tr(U_2† D) = 0` while `tr(I† D) = tr(D) ≠ 0`. -/
theorem trace_class_polar_nonuniqueness_example (d : Fin 3 → ℂ)
    (hd : ∑ i : Fin 3, d i ≠ 0) :
    let A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      ∑ i : Fin 3, ∑ j : Fin 3, rankOneBasis i j
    let U₁ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      rankOneBasis 0 1 + rankOneBasis 1 2 + rankOneBasis 2 0
    let U₂ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      rankOneBasis 0 2 + rankOneBasis 1 0 + rankOneBasis 2 1
    let D : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := finDiagOp d
    A ≠ 0 ∧ 0 ≤ A ∧ A.modulus = A ∧
      (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).IsPartialIsometry ∧
      U₁.IsPartialIsometry ∧ U₂.IsPartialIsometry ∧
      (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) ∘L A.modulus = A ∧
      U₁ ∘L A.modulus = A ∧ U₂ ∘L A.modulus = A ∧
      (U₁† ∘L D).operatorTrace = 0 ∧
      (U₂† ∘L D).operatorTrace = 0 ∧
      ((1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))† ∘L
        D).operatorTrace ≠ 0 := by
  intro A U₁ U₂ D
  have horth := (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal
  have hA_apply : ∀ k : Fin 3,
      A (EuclideanSpace.basisFun (Fin 3) ℂ k) =
        (EuclideanSpace.basisFun (Fin 3) ℂ) 0 + (EuclideanSpace.basisFun (Fin 3) ℂ) 1 +
        (EuclideanSpace.basisFun (Fin 3) ℂ) 2 := by
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp only [A, add_apply, Fin.sum_univ_three, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, add_assoc]
  have hA_ne : A ≠ 0 := by
    intro h0
    have h0' : A ((EuclideanSpace.basisFun (Fin 3) ℂ) 0) = 0 := by
      simp [h0]
    have hnorm := congrArg
      (fun v : EuclideanSpace ℂ (Fin 3) ↦ ⟪(EuclideanSpace.basisFun (Fin 3) ℂ) 0, v⟫_ℂ) h0'
    rw [hA_apply 0, inner_add_right, inner_add_right, inner_zero_right,
      inner_self_eq_norm_sq_to_K, horth.1 0,
      horth.2 (by decide : (0 : Fin 3) ≠ 1),
      horth.2 (by decide : (0 : Fin 3) ≠ 2)] at hnorm
    norm_num at hnorm
  have hA_nonneg : 0 ≤ A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨?_, ?_⟩
    · rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, isSelfAdjoint_iff,
        ContinuousLinearMap.star_eq_adjoint]
      dsimp only [A]
      rw [map_sum]
      simp_rw [map_sum, rankOneBasis_adjoint]
      rw [Finset.sum_comm]
    · intro x
      have hx : x = ∑ k : Fin 3,
          ⟪(EuclideanSpace.basisFun (Fin 3) ℂ) k, x⟫_ℂ •
            (EuclideanSpace.basisFun (Fin 3) ℂ) k := by
        simpa only [(EuclideanSpace.basisFun (Fin 3) ℂ).repr_apply_apply] using
          ((EuclideanSpace.basisFun (Fin 3) ℂ).sum_repr x).symm
      set s : ℂ := ∑ k : Fin 3, ⟪(EuclideanSpace.basisFun (Fin 3) ℂ) k, x⟫_ℂ
      have hAx : A x = s • ((EuclideanSpace.basisFun (Fin 3) ℂ) 0 +
          (EuclideanSpace.basisFun (Fin 3) ℂ) 1 + (EuclideanSpace.basisFun (Fin 3) ℂ) 2) := by
        conv_lhs => rw [hx]
        simp only [map_sum, map_smul, hA_apply, Finset.sum_smul, s]
      have hxs' : ⟪(EuclideanSpace.basisFun (Fin 3) ℂ) 0 +
          (EuclideanSpace.basisFun (Fin 3) ℂ) 1 + (EuclideanSpace.basisFun (Fin 3) ℂ) 2,
          x⟫_ℂ = s := by
        rw [inner_add_left, inner_add_left]
        simp only [s, Fin.sum_univ_three, add_assoc]
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, hAx, inner_smul_left, hxs']
      change 0 ≤ (star s * s).re
      have hsq : star s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hsq, Complex.ofReal_re]
      positivity
  have hA_mod : A.modulus = A :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nonneg).modulus_eq
  have hU1_apply :
      U₁ ((EuclideanSpace.basisFun (Fin 3) ℂ) 0) = (EuclideanSpace.basisFun (Fin 3) ℂ) 2 ∧
      U₁ ((EuclideanSpace.basisFun (Fin 3) ℂ) 1) = (EuclideanSpace.basisFun (Fin 3) ℂ) 0 ∧
      U₁ ((EuclideanSpace.basisFun (Fin 3) ℂ) 2) = (EuclideanSpace.basisFun (Fin 3) ℂ) 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [U₁, add_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  have hU2_apply :
      U₂ ((EuclideanSpace.basisFun (Fin 3) ℂ) 0) = (EuclideanSpace.basisFun (Fin 3) ℂ) 1 ∧
      U₂ ((EuclideanSpace.basisFun (Fin 3) ℂ) 1) = (EuclideanSpace.basisFun (Fin 3) ℂ) 2 ∧
      U₂ ((EuclideanSpace.basisFun (Fin 3) ℂ) 2) = (EuclideanSpace.basisFun (Fin 3) ℂ) 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [U₂, add_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  have hU1_pi : U₁.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff]
    refine clm_fin_ext fun k ↦ ?_
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp only [U₁, map_add, rankOneBasis_adjoint, ContinuousLinearMap.comp_apply,
        add_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  have hU2_pi : U₂.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff]
    refine clm_fin_ext fun k ↦ ?_
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp only [U₂, map_add, rankOneBasis_adjoint, ContinuousLinearMap.comp_apply,
        add_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  have hU1A : U₁ ∘L A.modulus = A := by
    rw [hA_mod]
    refine clm_fin_ext fun k ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hA_apply k, map_add, map_add,
      hU1_apply.1, hU1_apply.2.1, hU1_apply.2.2]
    abel
  have hU2A : U₂ ∘L A.modulus = A := by
    rw [hA_mod]
    refine clm_fin_ext fun k ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hA_apply k, map_add, map_add,
      hU2_apply.1, hU2_apply.2.1, hU2_apply.2.2]
    abel
  have htr1 : (U₁† ∘L D).operatorTrace = 0 := by
    have heq : U₁† ∘L D =
        d 0 • rankOneBasis 1 0 + d 1 • rankOneBasis 2 1 + d 2 • rankOneBasis 0 2 := by
      refine clm_fin_ext fun k ↦ ?_
      rcases fin3_cases k with rfl | rfl | rfl <;>
        simp only [U₁, D, map_add, rankOneBasis_adjoint, ContinuousLinearMap.comp_apply,
          finDiagOp_apply, map_smul, add_apply, smul_apply, rankOneBasis_apply,
          Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero, zero_add]
    rw [heq, finOperatorTrace_add, finOperatorTrace_add, finOperatorTrace_smul,
      finOperatorTrace_smul, finOperatorTrace_smul, operatorTrace_rankOneBasis,
      operatorTrace_rankOneBasis, operatorTrace_rankOneBasis]
    simp
  have htr2 : (U₂† ∘L D).operatorTrace = 0 := by
    have heq : U₂† ∘L D =
        d 0 • rankOneBasis 2 0 + d 1 • rankOneBasis 0 1 + d 2 • rankOneBasis 1 2 := by
      refine clm_fin_ext fun k ↦ ?_
      rcases fin3_cases k with rfl | rfl | rfl <;>
        simp only [U₂, D, map_add, rankOneBasis_adjoint, ContinuousLinearMap.comp_apply,
          finDiagOp_apply, map_smul, add_apply, smul_apply, rankOneBasis_apply,
          Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero, zero_add]
    rw [heq, finOperatorTrace_add, finOperatorTrace_add, finOperatorTrace_smul,
      finOperatorTrace_smul, finOperatorTrace_smul, operatorTrace_rankOneBasis,
      operatorTrace_rankOneBasis, operatorTrace_rankOneBasis]
    simp
  have htrI : ((1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))† ∘L
      D).operatorTrace ≠ 0 := by
    rw [ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
    dsimp only [D]
    rw [operatorTrace_finDiagOp]
    exact hd
  refine ⟨hA_ne, hA_nonneg, hA_mod, ?_, hU1_pi, hU2_pi, ?_, hU1A, hU2A, htr1, htr2, htrI⟩
  · rw [ContinuousLinearMap.isPartialIsometry_iff, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  · rw [hA_mod, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- **Erratum verification for Example 2.4 (lines 305--308):**
for `D = diag(1, -1, 0) ∈ M_3(ℂ)`, `D ≠ 0` yet `tr(I D) = 0`, showing that the prose claim
that any nonzero diagonal matrix `D` satisfies `tr(I D) ≠ 0` requires `tr(D) ≠ 0`. -/
theorem erratum_ex24_zero_trace_diag_counterexample :
    let D : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      finDiagOp (![1, -1, 0] : Fin 3 → ℂ)
    D ≠ 0 ∧
      ((1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) ∘L
        D).operatorTrace = 0 := by
  intro D
  have horth := (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal
  have hD_ne : D ≠ 0 := by
    intro h0
    have h0' : D ((EuclideanSpace.basisFun (Fin 3) ℂ) 0) = 0 := by
      simp [h0]
    have hnorm := congrArg
      (fun v : EuclideanSpace ℂ (Fin 3) ↦ ⟪(EuclideanSpace.basisFun (Fin 3) ℂ) 0, v⟫_ℂ) h0'
    dsimp only [D] at hnorm
    simp only [finDiagOp_apply, Matrix.cons_val_zero, one_smul, inner_self_eq_norm_sq_to_K,
      horth.1, inner_zero_right] at hnorm
    norm_num at hnorm
  have htr : ((1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) ∘L
      D).operatorTrace = 0 := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    dsimp only [D]
    rw [operatorTrace_finDiagOp, Fin.sum_univ_three]
    norm_num
  exact ⟨hD_ne, htr⟩

/-- **Concrete `2 × 2` strict refinement of the modulus Cauchy--Schwarz inequality
(Example 3.8 (1)):** for any `p > 1`, `X = diag(2, 1)`, `Y = !![0, 1; 1, 0]`, and
`Z_0 = !![-1, 1; 1, 2^{(p-1)/2}]` in `M_2(ℂ)` satisfy
`Z_0 ∈ {A}⊥`, `Z_0 ∉ {B}⊥`, and
`δ_p(Z_0) = (2^{(p-1)/2} + 1)^2 (2^{p-1} + 1) (2^p + 1)^{(4 - 2p)/p} > 0`. -/
theorem matrix_two_refinement_example {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p) :
    let X_op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      finDiagOp (fun i : Fin 2 ↦ ((![2, 1] : Fin 2 → ℝ) i : ℂ))
    let Y_op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      rankOneBasis 0 1 + rankOneBasis 1 0
    let I₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let Z₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (-1 : ℂ) • rankOneBasis 0 0 + rankOneBasis 0 1 + rankOneBasis 1 0 +
        (((2 : ℝ) ^ ((p - 1) / 2) : ℝ) : ℂ) • rankOneBasis 1 1
    let X : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 2)) p hp :=
      ⟨X_op, mem_schatten_of_finiteRank p hp inferInstance⟩
    let Y : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 2)) p hp :=
      ⟨Y_op, mem_schatten_of_finiteRank p hp inferInstance⟩
    I₂.IsPartialIsometry ∧ I₂ ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap ∧
      Y_op.IsPartialIsometry ∧ Y_op ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap ∧
      Z₀.IsHilbertSchmidt ∧
      Z₀.hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) = 0 ∧
      Z₀.hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L I₂† ∘L Y_op ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) ≠ 0 ∧
      0 < refinementDelta X Y I₂ Y_op Z₀ ∧
      refinementDelta X Y I₂ Y_op Z₀ =
        ((2 : ℝ) ^ ((p - 1) / 2) + 1) ^ 2 * ((2 : ℝ) ^ (p - 1) + 1) *
          ((2 : ℝ) ^ p + 1) ^ ((4 - 2 * p) / p) := by
  intro X_op Y_op I₂ Z₀ X Y
  have horth := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  let dX : Fin 2 → ℝ := ![2, 1]
  have hdX : ∀ i, 0 ≤ dX i := fun i ↦ by fin_cases i <;> norm_num [dX]
  have hX_mod : X_op.modulus = X_op := finDiagOp_modulus hdX
  have hY_pi : Y_op.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff]
    refine clm_fin_ext fun k ↦ ?_
    rcases fin2_cases k with rfl | rfl <;>
      simp only [Y_op, map_add, rankOneBasis_adjoint, ContinuousLinearMap.comp_apply,
        add_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  have hY_mod : Y_op.modulus = I₂ := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
    · dsimp only [I₂]
      exact ContinuousLinearMap.nonneg_iff_isPositive.mp zero_le_one
    · dsimp only [I₂]
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      refine clm_fin_ext fun k ↦ ?_
      rcases fin2_cases k with rfl | rfl <;>
        simp only [Y_op, map_add, rankOneBasis_adjoint, ContinuousLinearMap.comp_apply,
          add_apply, rankOneBasis_apply, ContinuousLinearMap.id_apply,
          Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  set r : ℝ := (2 : ℝ) ^ ((p - 1) / 2)
  have hZ0_hs : Z₀.IsHilbertSchmidt :=
    (mem_schatten_two_iff_isHilbertSchmidt Z₀).mp
      (mem_schatten_of_finiteRank 2 one_le_two inferInstance)
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L I₂† ∘L Y_op ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  have hA_eq : A = (r : ℂ) • rankOneBasis 0 0 + rankOneBasis 1 1 := by
    dsimp only [A, X, Y, X_op]
    rw [hX_mod, hY_mod]
    dsimp only [I₂]
    rw [CFC.one_rpow, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      finDiagOp_rpow hdX (half_pos hp1_pos)]
    refine clm_fin_ext fun k ↦ ?_
    rcases fin2_cases k with rfl | rfl
    · dsimp only [dX, r]
      simp only [finDiagOp_apply, Matrix.cons_val_zero, add_apply, smul_apply,
        rankOneBasis_apply, Fin.reduceEq, ite_true, ite_false, add_zero]
    · dsimp only [dX, r]
      simp only [finDiagOp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.one_rpow, Complex.ofReal_one, one_smul, add_apply, smul_apply,
        rankOneBasis_apply, Fin.reduceEq, ite_true, ite_false, smul_zero, zero_add]
  have hB_eq : B = (r : ℂ) • rankOneBasis 0 1 + rankOneBasis 1 0 := by
    dsimp only [B, X, Y, I₂, X_op]
    rw [ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp, hX_mod, hY_mod, CFC.one_rpow,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      finDiagOp_rpow hdX (half_pos hp1_pos)]
    refine clm_fin_ext fun k ↦ ?_
    rcases fin2_cases k with rfl | rfl
    · dsimp only [dX, r]
      simp only [ContinuousLinearMap.comp_apply, finDiagOp_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow, Complex.ofReal_one,
        one_smul, add_apply, smul_apply, Y_op, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, smul_zero, zero_add]
    · dsimp only [dX, r]
      simp only [ContinuousLinearMap.comp_apply, finDiagOp_apply,
        Matrix.cons_val_zero, add_apply, smul_apply, Y_op, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero]
  have hZ0_A : Z₀.hilbertSchmidtInner A = 0 := by
    have hA_hs : A.IsHilbertSchmidt :=
      (mem_schatten_two_iff_isHilbertSchmidt A).mp
        (mem_schatten_of_finiteRank 2 one_le_two inferInstance)
    rw [hilbertSchmidtInner_fin Z₀ A hZ0_hs hA_hs, Fin.sum_univ_two]
    simp only [Z₀, hA_eq, r, add_apply, smul_apply, rankOneBasis_apply,
      Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero, zero_add,
      inner_add_left, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, horth.1,
      horth.2 (by decide : (1 : Fin 2) ≠ 0),
      horth.2 (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hB_Z0 : B.hilbertSchmidtInner Z₀ = ((r + 1 : ℝ) : ℂ) := by
    have hB_hs : B.IsHilbertSchmidt :=
      (mem_schatten_two_iff_isHilbertSchmidt B).mp
        (mem_schatten_of_finiteRank 2 one_le_two inferInstance)
    rw [hilbertSchmidtInner_fin B Z₀ hB_hs hZ0_hs, Fin.sum_univ_two]
    simp only [Z₀, hB_eq, add_apply, smul_apply, rankOneBasis_apply,
      Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero, zero_add,
      inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, horth.1, Complex.ofReal_one,
      horth.2 (by decide : (1 : Fin 2) ≠ 0),
      horth.2 (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, Complex.conj_ofReal, Complex.ofReal_add]
    norm_num
    ring
  have hZ0_B : Z₀.hilbertSchmidtInner B ≠ 0 := by
    rw [← ContinuousLinearMap.hilbertSchmidtInner_conj_symm, hB_Z0]
    have hr_pos : 0 < r + 1 := by positivity
    exact star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  have hA_norm_sq : A.hilbertSchmidtNorm ^ 2 = (2 : ℝ) ^ (p - 1) + 1 := by
    have hA_hs : A.IsHilbertSchmidt :=
      (mem_schatten_two_iff_isHilbertSchmidt A).mp
        (mem_schatten_of_finiteRank 2 one_le_two inferInstance)
    have h1 := ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) A
    rw [hilbertSchmidtInner_fin A A hA_hs hA_hs, Fin.sum_univ_two] at h1
    simp only [hA_eq, add_apply, smul_apply, rankOneBasis_apply,
      Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero, zero_add,
      inner_self_eq_norm_sq_to_K, horth.1, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_one] at h1
    rw [← hA_eq] at h1
    have hreal : A.hilbertSchmidtNorm ^ 2 = |r| ^ 2 + 1 := by
      have h1' := congrArg Complex.re h1.symm
      simpa [← Complex.ofReal_pow, RCLike.ofReal_one, Complex.ofReal_one] using h1'
    have habs : |r| ^ 2 = r * r := by rw [sq_abs, sq]
    have hrr : r * r = (2 : ℝ) ^ (p - 1) := by
      dsimp only [r]
      rw [← Real.rpow_add two_pos]
      congr 1; ring
    linarith
  have hX_norm_pow : ‖X‖ ^ (4 - 2 * p) = ((2 : ℝ) ^ p + 1) ^ ((4 - 2 * p) / p) := by
    have hXp : ((‖X‖ ^ p : ℝ) : ℂ) = (((2 : ℝ) ^ p + 1 : ℝ) : ℂ) := by
      rw [← operatorTrace_rpow_modulus_self X]
      dsimp only [X]
      rw [hX_mod, finDiagOp_rpow hdX hp0, operatorTrace_finDiagOp, Fin.sum_univ_two]
      dsimp only [dX]
      simp [Real.one_rpow]
    have hXp_real : ‖X‖ ^ p = (2 : ℝ) ^ p + 1 := by exact_mod_cast hXp
    have hX_eq : ‖X‖ = ((2 : ℝ) ^ p + 1) ^ (1 / p) := by
      calc ‖X‖ = (‖X‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ = ((2 : ℝ) ^ p + 1) ^ (1 / p) := by rw [hXp_real]
    rw [hX_eq, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hdelta_eq : refinementDelta X Y I₂ Y_op Z₀ =
      ((2 : ℝ) ^ ((p - 1) / 2) + 1) ^ 2 * ((2 : ℝ) ^ (p - 1) + 1) *
        ((2 : ℝ) ^ p + 1) ^ ((4 - 2 * p) / p) := by
    rw [refinementDelta_def]
    change ‖B.hilbertSchmidtInner Z₀‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 * ‖X‖ ^ (4 - 2 * p) = _
    rw [hB_Z0, Complex.norm_real, Real.norm_of_nonneg (by positivity), hA_norm_sq, hX_norm_pow]
  have hdelta_pos : 0 < refinementDelta X Y I₂ Y_op Z₀ := by
    rw [hdelta_eq]
    positivity
  refine ⟨?_, ?_, hY_pi, ?_, hZ0_hs, hZ0_A, hZ0_B, hdelta_pos, hdelta_eq⟩
  · dsimp only [I₂]
    rw [ContinuousLinearMap.isPartialIsometry_iff, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  · dsimp only [X, I₂]; rw [hX_mod, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  · rw [hY_mod]; dsimp only [I₂]; rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- **Non-trivial even-dimensional diagonal symmetric example (Example 4.9, even `n`):**
for `n = 2 * m` (`m ≥ 1`), `a > 0`, and `p > 1`, the alternating diagonal matrix
`Z = diag(a, -a, ..., a, -a) ∈ M_n(ℂ)` satisfies `[I, Z]_p = [Z, I]_p`. -/
theorem even_diag_semiInner_one_symm (m : ℕ) (hm : 1 ≤ m) {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {a : ℝ} (ha : 0 < a) :
    let n := 2 * m
    let d : Fin n → ℝ := fun i ↦ if Even i.val then a else -a
    let Z_op : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      finDiagOp (fun i ↦ (d i : ℂ))
    let Z : SchattenEnd ℂ (EuclideanSpace ℂ (Fin n)) p hp :=
      ⟨Z_op, mem_schatten_of_finiteRank p hp inferInstance⟩
    semiInner Z (one (EuclideanSpace ℂ (Fin n)) p hp) =
      semiInner (one (EuclideanSpace ℂ (Fin n)) p hp) Z := by
  intro n d Z_op Z
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hn_pos : 0 < n := by omega
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n :=
    finrank_euclideanSpace.trans (Fintype.card_fin n)
  have hZ_mod : Z_op.modulus = finDiagOp (fun _ : Fin n ↦ (a : ℂ)) := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp (finDiagOp_nonneg (n := n) fun _ ↦ ha.le),
        ?_⟩).symm
    dsimp only [Z_op]
    rw [finDiagOp_adjoint, finDiagOp_comp, finDiagOp_comp]
    congr 1; ext i
    dsimp only [d]
    split_ifs <;> simp [Complex.conj_ofReal]
  have hZ_tr : Z_op.operatorTrace = 0 := by
    dsimp only [Z_op]
    rw [operatorTrace_finDiagOp]
    have hsum : ∀ k : ℕ,
        ∑ i : Fin (2 * k), (if Even i.val then (a : ℂ) else (-a : ℂ)) = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
            Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hev : Even (2 * k) := even_two_mul k
          simp [ih, hev]
    calc ∑ i : Fin (2 * m), (d i : ℂ)
        = ∑ i : Fin (2 * m), (if Even i.val then (a : ℂ) else (-a : ℂ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [d]; split_ifs <;> simp
      _ = 0 := hsum m
  have hU_apply : Z_op.polarFactor ∘L Z_op.modulus = Z_op :=
    Z_op.polarFactor_comp_modulus
  have htfae := matrix_semiInner_one_symm_tfae
    (hdim.symm ▸ hn_pos) hp1 Z hU_apply
  refine (htfae.out 2 1).mp ?_
  have hZ_adj_self : Z_op† = Z_op := finDiagOp_real_adjoint d
  have h1 : Z_op.modulus ∘L Z_op.polarFactor† = Z_op := by
    rw [Z_op.modulus_comp_adjoint_polarFactor, hZ_adj_self]
  have h2 : (Z_op.modulus ^ (p - 1)) ∘L Z_op.polarFactor† =
      ((a ^ (p - 2) : ℝ) : ℂ) • Z_op := by
    have hmod_p1 : Z_op.modulus ^ (p - 1) =
        ((a ^ (p - 2) : ℝ) : ℂ) • Z_op.modulus := by
      rw [hZ_mod, finDiagOp_rpow (fun _ ↦ ha.le) hp1_pos]
      refine clm_fin_ext fun i ↦ ?_
      simp only [finDiagOp_apply, smul_apply, smul_smul, ← Complex.ofReal_mul]
      congr 2
      rw [← Real.rpow_add_one ha.ne']
      congr 1; ring
    rw [hmod_p1, ContinuousLinearMap.smul_comp, h1]
  change (((((Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) : ℝ) ^ (2 / p - 1) : ℝ) : ℂ) •
      (Z_op.polarFactor ∘L Z.toContinuousLinearMap.modulus) -
    ((‖Z‖ ^ (2 - p) : ℝ) : ℂ) •
      ((Z.toContinuousLinearMap.modulus ^ (p - 1)) ∘L Z_op.polarFactor†))).operatorTrace = 0
  dsimp only [Z]
  rw [finOperatorTrace_sub, finOperatorTrace_smul, finOperatorTrace_smul, hU_apply, h2,
    finOperatorTrace_smul, hZ_tr]
  simp

/-- **Non-trivial odd-dimensional diagonal symmetric example (Example 4.9, odd `n`):**
for `n = 2 * m + 1` (`m ≥ 1`), `a > 0`, and `p > 1`, the alternating diagonal matrix
`Z = diag(a, -a, ..., a, -a, 0) ∈ M_n(ℂ)` satisfies `[I, Z]_p = [Z, I]_p`. -/
theorem odd_diag_semiInner_one_symm (m : ℕ) (hm : 1 ≤ m) {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {a : ℝ} (ha : 0 < a) :
    let n := 2 * m + 1
    let d : Fin n → ℝ := fun i ↦ if i.val = 2 * m then 0 else if Even i.val then a else -a
    let Z_op : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      finDiagOp (fun i ↦ (d i : ℂ))
    let Z : SchattenEnd ℂ (EuclideanSpace ℂ (Fin n)) p hp :=
      ⟨Z_op, mem_schatten_of_finiteRank p hp inferInstance⟩
    semiInner Z (one (EuclideanSpace ℂ (Fin n)) p hp) =
      semiInner (one (EuclideanSpace ℂ (Fin n)) p hp) Z := by
  intro n d Z_op Z
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hn_pos : 0 < n := by omega
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n :=
    finrank_euclideanSpace.trans (Fintype.card_fin n)
  let absD : Fin n → ℝ := fun i ↦ if i.val = 2 * m then 0 else a
  have habsD_nn : ∀ i, 0 ≤ absD i := fun i ↦ by dsimp only [absD]; split_ifs <;> linarith
  have hZ_mod : Z_op.modulus = finDiagOp (fun i ↦ (absD i : ℂ)) := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp (finDiagOp_nonneg (n := n) habsD_nn),
        ?_⟩).symm
    dsimp only [Z_op]
    rw [finDiagOp_adjoint, finDiagOp_comp, finDiagOp_comp]
    congr 1; ext i
    dsimp only [d, absD]
    split_ifs <;> simp [Complex.conj_ofReal]
  have hZ_tr : Z_op.operatorTrace = 0 := by
    dsimp only [Z_op]
    rw [operatorTrace_finDiagOp, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, Complex.ofReal_zero, add_zero, d]
    have hsum : ∀ k : ℕ,
        ∑ i : Fin (2 * k), (if Even i.val then (a : ℂ) else (-a : ℂ)) = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
            Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hev : Even (2 * k) := even_two_mul k
          simp [ih, hev]
    have hne' : ∀ i : Fin (2 * m), i.val ≠ 2 * m := fun i ↦ by omega
    rw [← hsum m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc, hne' i, ↓reduceIte]
    split_ifs <;> simp
  have hU_apply : Z_op.polarFactor ∘L Z_op.modulus = Z_op :=
    Z_op.polarFactor_comp_modulus
  have htfae := matrix_semiInner_one_symm_tfae
    (hdim.symm ▸ hn_pos) hp1 Z hU_apply
  refine (htfae.out 2 1).mp ?_
  have hZ_adj_self : Z_op† = Z_op := finDiagOp_real_adjoint d
  have h1 : Z_op.modulus ∘L Z_op.polarFactor† = Z_op := by
    rw [Z_op.modulus_comp_adjoint_polarFactor, hZ_adj_self]
  have h2 : (Z_op.modulus ^ (p - 1)) ∘L Z_op.polarFactor† =
      ((a ^ (p - 2) : ℝ) : ℂ) • Z_op := by
    have hmod_p1 : Z_op.modulus ^ (p - 1) =
        ((a ^ (p - 2) : ℝ) : ℂ) • Z_op.modulus := by
      rw [hZ_mod, finDiagOp_rpow habsD_nn hp1_pos]
      refine clm_fin_ext fun i ↦ ?_
      simp only [finDiagOp_apply, smul_apply, smul_smul, ← Complex.ofReal_mul]
      congr 2
      dsimp only [absD]
      by_cases hi : i.val = 2 * m
      · simp [hi, Real.zero_rpow hp1_pos.ne']
      · simp only [hi, ↓reduceIte]
        rw [← Real.rpow_add_one ha.ne']
        congr 1; ring
    rw [hmod_p1, ContinuousLinearMap.smul_comp, h1]
  change (((((Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) : ℝ) ^ (2 / p - 1) : ℝ) : ℂ) •
      (Z_op.polarFactor ∘L Z.toContinuousLinearMap.modulus) -
    ((‖Z‖ ^ (2 - p) : ℝ) : ℂ) •
      ((Z.toContinuousLinearMap.modulus ^ (p - 1)) ∘L Z_op.polarFactor†))).operatorTrace = 0
  dsimp only [Z]
  rw [finOperatorTrace_sub, finOperatorTrace_smul, finOperatorTrace_smul, hU_apply, h2,
    finOperatorTrace_smul, hZ_tr]
  simp

/-- **Converse failure for symmetry of `α_{Y, X}` (line 963, converse of Corollary 4.4):**
for any `p > 1`, the diagonal matrix `Z = diag(1, -1) ∈ M_2(ℂ)` satisfies `α_{Z, I} = α_{I, Z}`
while `Z ≠ c • I` for every `c ∈ ℂ`. -/
theorem semiAngleAlpha_symm_not_scalar_multiple {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p) :
    let Z_op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      finDiagOp (fun i : Fin 2 ↦ ((if Even i.val then (1 : ℝ) else -1 : ℝ) : ℂ))
    let Z : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 2)) p hp :=
      ⟨Z_op, mem_schatten_of_finiteRank p hp inferInstance⟩
    semiAngleAlpha Z (one (EuclideanSpace ℂ (Fin 2)) p hp) =
      semiAngleAlpha (one (EuclideanSpace ℂ (Fin 2)) p hp) Z ∧
    ∀ c : ℂ, Z ≠ c • one (EuclideanSpace ℂ (Fin 2)) p hp := by
  intro Z_op Z
  refine ⟨?_, ?_⟩
  · rw [semiAngleAlpha_def, semiAngleAlpha_def,
      even_diag_semiInner_one_symm 1 le_rfl hp1 zero_lt_one,
      mul_comm ‖one (EuclideanSpace ℂ (Fin 2)) p hp‖ ‖Z‖]
  · intro c hc
    have horth := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
    have h0 := congrArg
      (fun W : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 2)) p hp ↦
        ⟪(EuclideanSpace.basisFun (Fin 2) ℂ) 0,
          W.toContinuousLinearMap ((EuclideanSpace.basisFun (Fin 2) ℂ) 0)⟫_ℂ) hc
    have h1 := congrArg
      (fun W : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 2)) p hp ↦
        ⟪(EuclideanSpace.basisFun (Fin 2) ℂ) 1,
          W.toContinuousLinearMap ((EuclideanSpace.basisFun (Fin 2) ℂ) 1)⟫_ℂ) hc
    dsimp only [Z, Z_op] at h0 h1
    simp only [finDiagOp_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, horth.1] at h0 h1
    norm_num at h0 h1
    have hs0 : ⟪(EuclideanSpace.single (0 : Fin 2) (1 : ℂ)),
        EuclideanSpace.single 0 1⟫_ℂ = 1 := by
      simp
    have hs1 : ⟪(EuclideanSpace.single (1 : Fin 2) (1 : ℂ)),
        EuclideanSpace.single 1 1⟫_ℂ = 1 := by
      simp
    rw [inner_smul_right, hs0, mul_one] at h0
    rw [inner_smul_right, hs1, mul_one] at h1
    rw [← h0] at h1
    norm_num at h1

/-- **Erratum verification for Example 4.9 (lines 1089 and 1096):**
for `n = 3`, `p = 3`, `a = 1`, and `Z = diag(1, -1, 0) ∈ M_3(ℂ)`, the printed norm power
formulas `‖I‖_p = n^{2/p - 1}` (line 1089) and `‖Z‖_p^{2 - p} = n^{2/p - 1} a^{2 - p}` (line 1096)
both fail: `‖I‖_3 = 3^{1/3} ≠ 3^{-1/3}` and `‖Z‖_3^{-1} = 2^{-1/3} ≠ 3^{-1/3}`. -/
theorem erratum_ex49_norm_formulas_counterexample :
    let hp3 : (1 : ℝ) ≤ 3 := by norm_num
    let H₃ := EuclideanSpace ℂ (Fin 3)
    let d : Fin 3 → ℝ := fun i ↦ if i.val = 2 then 0 else if Even i.val then 1 else -1
    let Z_op : H₃ →L[ℂ] H₃ := finDiagOp (fun i ↦ (d i : ℂ))
    let Z : SchattenEnd ℂ H₃ 3 hp3 :=
      ⟨Z_op, mem_schatten_of_finiteRank 3 hp3 inferInstance⟩
    ‖one H₃ 3 hp3‖ ≠ (3 : ℝ) ^ ((2 : ℝ) / 3 - 1) ∧
    ‖Z‖ ^ ((2 : ℝ) - 3) ≠ (3 : ℝ) ^ ((2 : ℝ) / 3 - 1) * (1 : ℝ) ^ ((2 : ℝ) - 3) := by
  intro hp3 H₃ d Z_op Z
  have hI3 : ((‖one H₃ 3 hp3‖ ^ (3 : ℝ) : ℝ) : ℂ) = 3 := by
    rw [← operatorTrace_rpow_modulus_self (one H₃ 3 hp3), toContinuousLinearMap_one,
      ContinuousLinearMap.modulus_one, CFC.one_rpow]
    have h1 : (1 : H₃ →L[ℂ] H₃) = finDiagOp (fun _ : Fin 3 ↦ (1 : ℂ)) := by
      refine clm_fin_ext fun k ↦ ?_
      rw [finDiagOp_apply, one_smul]
      rfl
    rw [h1, operatorTrace_finDiagOp, Fin.sum_univ_three]
    norm_num
  have hI3_real : ‖one H₃ 3 hp3‖ ^ (3 : ℝ) = 3 := by exact_mod_cast hI3
  have hI_ne : ‖one H₃ 3 hp3‖ ≠ (3 : ℝ) ^ ((2 : ℝ) / 3 - 1) := by
    intro hI_eq
    have hpow := congrArg (fun x : ℝ ↦ x ^ (3 : ℝ)) hI_eq
    rw [hI3_real, ← Real.rpow_mul (by positivity)] at hpow
    have hexp : ((2 : ℝ) / 3 - 1) * 3 = (-1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one] at hpow
    norm_num at hpow
  let absD : Fin 3 → ℝ := fun i ↦ if i.val = 2 then 0 else 1
  have habsD_nn : ∀ i, 0 ≤ absD i := fun i ↦ by dsimp only [absD]; split_ifs <;> norm_num
  have hZ_mod : Z_op.modulus = finDiagOp (fun i ↦ (absD i : ℂ)) := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp (finDiagOp_nonneg habsD_nn), ?_⟩).symm
    dsimp only [Z_op]
    rw [finDiagOp_adjoint, finDiagOp_comp, finDiagOp_comp]
    congr 1; ext i
    dsimp only [d, absD]
    fin_cases i <;> simp
  have hZ3 : ((‖Z‖ ^ (3 : ℝ) : ℝ) : ℂ) = 2 := by
    rw [← operatorTrace_rpow_modulus_self Z]
    dsimp only [Z]
    rw [hZ_mod, finDiagOp_rpow habsD_nn (by norm_num), operatorTrace_finDiagOp,
      Fin.sum_univ_three]
    dsimp only [absD]
    norm_num
  have hZ3_real : ‖Z‖ ^ (3 : ℝ) = 2 := by exact_mod_cast hZ3
  have hZ_ne : ‖Z‖ ^ ((2 : ℝ) - 3) ≠ (3 : ℝ) ^ ((2 : ℝ) / 3 - 1) * (1 : ℝ) ^ ((2 : ℝ) - 3) := by
    intro hZ_eq
    have hpow := congrArg (fun x : ℝ ↦ x ^ (3 : ℝ)) hZ_eq
    rw [← Real.rpow_mul (norm_nonneg _), mul_comm ((2 : ℝ) - 3) 3,
      Real.rpow_mul (norm_nonneg _), hZ3_real, Real.one_rpow, mul_one,
      ← Real.rpow_mul (by positivity)] at hpow
    have hexp : ((2 : ℝ) / 3 - 1) * 3 = (-1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one] at hpow
    norm_num at hpow
  exact ⟨hI_ne, hZ_ne⟩

/-- **Erratum verification for the `2 × 2` matrix in Section 4.1 (lines 1117--1165):**
for `Z = !![1, 2; -2, -1] ∈ M_2(ℂ)`:
1. `tr(Z) = 0`,
2. the printed factorization `Z = W (√5 I)` with `W = (1 / √5) Z` fails to be a polar
   decomposition because `Z† Z = !![5, 4; 4, 5] ≠ 5 I` and `W` is not a partial isometry,
3. the true polar decomposition is `Z = U |Z|` with unitary `U = !![0, 1; -1, 0]` and
   positive modulus `|Z| = !![2, 1; 1, 2]`, and
4. `[Z, I]_p = [I, Z]_p = 0` for every `p > 1` (due to `U†_{22}` and the true polar
   decomposition). -/
theorem erratum_ex410_two_by_two_zero_trace {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p) :
    let Z_op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      rankOneBasis 0 0 + (2 : ℂ) • rankOneBasis 0 1 +
        (-2 : ℂ) • rankOneBasis 1 0 + (-1 : ℂ) • rankOneBasis 1 1
    let W : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • Z_op
    let Z : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 2)) p hp :=
      ⟨Z_op, mem_schatten_of_finiteRank p hp inferInstance⟩
    Z_op.operatorTrace = 0 ∧
      ¬W.IsPartialIsometry ∧
      Z_op.modulus ≠ ((Real.sqrt 5 : ℝ) : ℂ) • 1 ∧
      semiInner Z (one (EuclideanSpace ℂ (Fin 2)) p hp) = 0 ∧
      semiInner (one (EuclideanSpace ℂ (Fin 2)) p hp) Z = 0 ∧
      semiInner Z (one (EuclideanSpace ℂ (Fin 2)) p hp) =
        semiInner (one (EuclideanSpace ℂ (Fin 2)) p hp) Z := by
  intro Z_op W Z
  have horth := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hZ_tr : Z_op.operatorTrace = 0 := by
    dsimp only [Z_op]
    rw [finOperatorTrace_add, finOperatorTrace_add, finOperatorTrace_add,
      finOperatorTrace_smul, finOperatorTrace_smul, finOperatorTrace_smul,
      operatorTrace_rankOneBasis, operatorTrace_rankOneBasis,
      operatorTrace_rankOneBasis, operatorTrace_rankOneBasis]
    simp
  have hZ_adj : Z_op† =
      rankOneBasis 0 0 + (-2 : ℂ) • rankOneBasis 0 1 +
        (2 : ℂ) • rankOneBasis 1 0 + (-1 : ℂ) • rankOneBasis 1 1 := by
    dsimp only [Z_op]
    rw [map_add, map_add, map_add,
      show ContinuousLinearMap.adjoint ((2 : ℂ) • rankOneBasis 0 1) =
        star (2 : ℂ) • (rankOneBasis 0 1)† from star_smul _ _,
      show ContinuousLinearMap.adjoint ((-2 : ℂ) • rankOneBasis 1 0) =
        star (-2 : ℂ) • (rankOneBasis 1 0)† from star_smul _ _,
      show ContinuousLinearMap.adjoint ((-1 : ℂ) • rankOneBasis 1 1) =
        star (-1 : ℂ) • (rankOneBasis 1 1)† from star_smul _ _,
      rankOneBasis_adjoint, rankOneBasis_adjoint, rankOneBasis_adjoint, rankOneBasis_adjoint]
    simp only [Complex.star_def, map_neg, map_ofNat, map_one]
    abel
  let M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      rankOneBasis 0 1 + rankOneBasis 1 0
  let U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    rankOneBasis 0 1 + (-1 : ℂ) • rankOneBasis 1 0
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have hM_e0 : M e0 = (2 : ℂ) • e0 + e1 := by
    simp only [M, e0, e1, add_apply, smul_apply, one_apply_eq_self, rankOneBasis_apply,
      Fin.reduceEq, ite_true, ite_false, add_zero]
  have hM_e1 : M e1 = e0 + (2 : ℂ) • e1 := by
    simp only [M, e0, e1, add_apply, smul_apply, one_apply_eq_self, rankOneBasis_apply,
      Fin.reduceEq, ite_true, ite_false]
    abel
  have hZ_sq_e0 : (Z_op† ∘L Z_op) e0 = (5 : ℂ) • e0 + (4 : ℂ) • e1 := by
    simp only [Z_op, hZ_adj, e0, e1, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      rankOneBasis_apply, map_add, map_smul, smul_zero, ite_true, ite_false, Fin.reduceEq,
      add_zero, zero_add]
    module
  have hZ_sq_e1 : (Z_op† ∘L Z_op) e1 = (4 : ℂ) • e0 + (5 : ℂ) • e1 := by
    simp only [Z_op, hZ_adj, e0, e1, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      rankOneBasis_apply, map_add, map_smul, smul_zero, ite_true, ite_false, Fin.reduceEq,
      add_zero, zero_add]
    module
  have hW_not_pi : ¬W.IsPartialIsometry := by
    intro hpi
    rw [ContinuousLinearMap.isPartialIsometry_iff] at hpi
    have hpi_e0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ⟪e1, T e0⟫_ℂ) hpi
    have hW_adj : W† = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (Z_op†) := by
      have h1 : ContinuousLinearMap.adjoint ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • Z_op) =
          star (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (Z_op†) := star_smul _ Z_op
      dsimp only [W]
      rw [h1, Complex.star_def, Complex.conj_ofReal]
    have hLHS : (W ∘L (W† ∘L W)) e0 =
        ((((Real.sqrt 5)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) • (Z_op ((5 : ℂ) • e0 + (4 : ℂ) • e1)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        show (W†) (W e0) = ((((Real.sqrt 5)⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) • ((Z_op† ∘L Z_op) e0) by
          dsimp only [W]
          rw [hW_adj, ContinuousLinearMap.comp_apply, smul_apply, smul_apply, map_smul,
            smul_smul, ← Complex.ofReal_mul, ← sq],
        hZ_sq_e0]
      dsimp only [W]
      rw [smul_apply, map_smul, smul_smul, ← Complex.ofReal_mul]
      congr 2
      ring
    have hZ_v : Z_op ((5 : ℂ) • e0 + (4 : ℂ) • e1) = (13 : ℂ) • e0 + (-14 : ℂ) • e1 := by
      have hZe0 : Z_op e0 = e0 + (-2 : ℂ) • e1 := by
        simp only [Z_op, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
          Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero]
      have hZe1 : Z_op e1 = (2 : ℂ) • e0 + (-1 : ℂ) • e1 := by
        simp only [Z_op, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
          Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero, zero_add]
      rw [map_add, map_smul, map_smul, hZe0, hZe1]
      module
    have hRHS : W e0 = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (e0 + (-2 : ℂ) • e1) := by
      have hZe0 : Z_op e0 = e0 + (-2 : ℂ) • e1 := by
        simp only [Z_op, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
          Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero]
      dsimp only [W]
      rw [smul_apply, hZe0]
    rw [hLHS, hZ_v, hRHS] at hpi_e0
    have he10 : ⟪e1, e0⟫_ℂ = 0 := horth.2 (by decide : (1 : Fin 2) ≠ 0)
    have he11 : ⟪e1, e1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
    simp only [inner_smul_right, inner_add_right, he10, he11, mul_zero, mul_one, zero_add] at hpi_e0
    have h14_eq : (((Real.sqrt 5)⁻¹ ^ 3 * (-14) : ℝ) : ℂ) = (((Real.sqrt 5)⁻¹ * (-2) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat] using hpi_e0
    have h14_r : (Real.sqrt 5)⁻¹ ^ 3 * (-14) = (Real.sqrt 5)⁻¹ * (-2) :=
      Complex.ofReal_inj.mp h14_eq
    have hne : (Real.sqrt 5)⁻¹ ^ 3 * (-14) ≠ (Real.sqrt 5)⁻¹ * (-2) := by
      have hsq : (Real.sqrt 5)⁻¹ ^ 2 = (5 : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]
      have hcalc : (Real.sqrt 5)⁻¹ ^ 3 * (-14) = (Real.sqrt 5)⁻¹ * (-14 / 5) := by
        rw [pow_succ, mul_assoc, hsq]; ring
      rw [hcalc]
      intro h
      have h2 := mul_left_cancel₀ (inv_ne_zero hs5_pos.ne') h
      norm_num at h2
    exact hne h14_r
  have hM_nonneg : 0 ≤ M := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨?_, ?_⟩
    · rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, isSelfAdjoint_iff,
        ContinuousLinearMap.star_eq_adjoint]
      dsimp only [M]
      rw [map_add, map_add,
        show ContinuousLinearMap.adjoint
          ((2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
          star (2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))† from
          star_smul _ _,
        ContinuousLinearMap.adjoint_one, rankOneBasis_adjoint, rankOneBasis_adjoint]
      simp only [Complex.star_def, map_ofNat]
      abel
    · intro x
      have hx : x = ⟪e0, x⟫_ℂ • e0 + ⟪e1, x⟫_ℂ • e1 := by
        have hsum := ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr x).symm
        rw [Fin.sum_univ_two] at hsum
        simpa only [(EuclideanSpace.basisFun (Fin 2) ℂ).repr_apply_apply] using hsum
      set a : ℂ := ⟪e0, x⟫_ℂ
      set b : ℂ := ⟪e1, x⟫_ℂ
      have hMx : M x = (2 * a + b) • e0 + (a + 2 * b) • e1 := by
        conv_lhs => rw [hx]
        rw [map_add, map_smul, map_smul, hM_e0, hM_e1]
        module
      have he0_x : ⟪e0, a • e0 + b • e1⟫_ℂ = a := by
        have he00 : ⟪e0, e0⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
        have he01 : ⟪e0, e1⟫_ℂ = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
        rw [inner_add_right, inner_smul_right, inner_smul_right, he00, he01, mul_one, mul_zero,
          add_zero]
      have he1_x : ⟪e1, a • e0 + b • e1⟫_ℂ = b := by
        have he10 : ⟪e1, e0⟫_ℂ = 0 := horth.2 (by decide : (1 : Fin 2) ≠ 0)
        have he11 : ⟪e1, e1⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
        rw [inner_add_right, inner_smul_right, inner_smul_right, he10, he11, mul_zero, mul_one,
          zero_add]
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, hMx, inner_add_left, inner_smul_left,
        inner_smul_left]
      have hx' : x = a • e0 + b • e1 := hx
      rw [hx', he0_x, he1_x]
      change 0 ≤ ((starRingEnd ℂ) (2 * a + b) * a + (starRingEnd ℂ) (a + 2 * b) * b).re
      have hquad : ((starRingEnd ℂ) (2 * a + b) * a + (starRingEnd ℂ) (a + 2 * b) * b).re =
          2 * a.re ^ 2 + 2 * a.re * b.re + 2 * b.re ^ 2 +
            (2 * a.im ^ 2 + 2 * a.im * b.im + 2 * b.im ^ 2) := by
        simp only [Complex.add_re, Complex.mul_re, map_add, map_mul, Complex.conj_ofNat,
          Complex.conj_re, Complex.conj_im]
        norm_num
        ring
      rw [hquad]
      nlinarith [sq_nonneg a.re, sq_nonneg b.re, sq_nonneg (a.re + b.re),
        sq_nonneg a.im, sq_nonneg b.im, sq_nonneg (a.im + b.im)]
  have hZ_mod : Z_op.modulus = M := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hM_nonneg, ?_⟩).symm
    refine clm_fin_ext fun k ↦ ?_
    rcases fin2_cases k with rfl | rfl
    · change (M ∘L M) e0 = (Z_op† ∘L Z_op) e0
      rw [ContinuousLinearMap.comp_apply, hM_e0, map_add, map_smul, hM_e0, hM_e1, hZ_sq_e0]
      module
    · change (M ∘L M) e1 = (Z_op† ∘L Z_op) e1
      rw [ContinuousLinearMap.comp_apply, hM_e1, map_add, map_smul, hM_e0, hM_e1, hZ_sq_e1]
      module
  have hZ_mod_ne : Z_op.modulus ≠ ((Real.sqrt 5 : ℝ) : ℂ) • 1 := by
    intro h
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ⟪e1, T e0⟫_ℂ) h
    have he10 : ⟪e1, e0⟫_ℂ = 0 := horth.2 (by decide : (1 : Fin 2) ≠ 0)
    have he11 : ⟪e1, e1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
    rw [hZ_mod, hM_e0, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right,
      inner_smul_right, he10, he11] at h1
    norm_num at h1
  have hU_e0 : U e0 = (-1 : ℂ) • e1 := by
    simp only [U, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
      Fin.reduceEq, ite_true, ite_false, zero_add]
  have hU_e1 : U e1 = e0 := by
    simp only [U, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
      Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero]
  have hUZ : U ∘L Z_op.modulus = Z_op := by
    rw [hZ_mod]
    refine clm_fin_ext fun k ↦ ?_
    rcases fin2_cases k with rfl | rfl
    · change U (M e0) = Z_op e0
      rw [hM_e0, map_add, map_smul, hU_e0, hU_e1]
      simp only [Z_op, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero]
      module
    · change U (M e1) = Z_op e1
      rw [hM_e1, map_add, map_smul, hU_e0, hU_e1]
      simp only [Z_op, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero, zero_add]
      module
  have hsemi_ZI : semiInner Z (one (EuclideanSpace ℂ (Fin 2)) p hp) = 0 := by
    rw [semiInner_one_right hp1]
    dsimp only [Z]
    rw [hZ_tr, mul_zero]
  have hsemi_IZ : semiInner (one (EuclideanSpace ℂ (Fin 2)) p hp) Z = 0 := by
    rw [semiInner_eq_of_isPartialIsometry hp1 (one (EuclideanSpace ℂ (Fin 2)) p hp) Z hUZ,
      toContinuousLinearMap_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    dsimp only [Z]
    let v_plus : EuclideanSpace ℂ (Fin 2) := e0 + e1
    let v_minus : EuclideanSpace ℂ (Fin 2) := e0 - e1
    have hv_plus_ne : v_plus ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ ⟪e0, v⟫_ℂ) h0
      have he00 : ⟪e0, e0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
      have he01 : ⟪e0, e1⟫_ℂ = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
      simp only [v_plus, inner_add_right, inner_zero_right, he00, he01, add_zero,
        one_ne_zero] at h1
    have hv_minus_ne : v_minus ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ ⟪e0, v⟫_ℂ) h0
      have he00 : ⟪e0, e0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
      have he01 : ⟪e0, e1⟫_ℂ = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
      simp only [v_minus, inner_sub_right, inner_zero_right, he00, he01, sub_zero,
        one_ne_zero] at h1
    have hM_sa : IsSelfAdjoint Z_op.modulus :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (ContinuousLinearMap.modulus_nonneg Z_op)).isSelfAdjoint
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (spectrum ℝ Z_op.modulus) :=
      (Real.continuous_rpow_const hp1_pos.le).continuousOn
    have heig_plus : Z_op.modulus v_plus = ((3 : ℝ) : ℂ) • v_plus := by
      rw [hZ_mod]
      dsimp only [v_plus]
      rw [map_add, hM_e0, hM_e1]
      module
    have heig_minus : Z_op.modulus v_minus = ((1 : ℝ) : ℂ) • v_minus := by
      rw [hZ_mod]
      dsimp only [v_minus]
      rw [map_sub, hM_e0, hM_e1]
      module
    have hrpow_plus : (Z_op.modulus ^ (p - 1)) v_plus = (((3 : ℝ) ^ (p - 1) : ℝ) : ℂ) • v_plus := by
      rw [CFC.rpow_eq_cfc_real (ContinuousLinearMap.modulus_nonneg Z_op)]
      exact ContinuousLinearMap.cfc_apply_of_eigenvector hM_sa hv_plus_ne heig_plus hcont
    have hrpow_minus : (Z_op.modulus ^ (p - 1)) v_minus = v_minus := by
      rw [CFC.rpow_eq_cfc_real (ContinuousLinearMap.modulus_nonneg Z_op),
        ContinuousLinearMap.cfc_apply_of_eigenvector hM_sa hv_minus_ne heig_minus hcont,
        Real.one_rpow, Complex.ofReal_one, one_smul]
    have hU_adj : U† = rankOneBasis 1 0 + (-1 : ℂ) • rankOneBasis 0 1 := by
      dsimp only [U]
      rw [map_add,
        show ContinuousLinearMap.adjoint ((-1 : ℂ) • rankOneBasis 1 0) =
          star (-1 : ℂ) • (rankOneBasis 1 0)† from star_smul _ _,
        rankOneBasis_adjoint, rankOneBasis_adjoint]
      simp only [Complex.star_def, map_neg, map_one]
    have hU_adj_e0 : (U†) e0 = e1 := by
      simp only [hU_adj, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, smul_zero, add_zero]
    have hU_adj_e1 : (U†) e1 = (-1 : ℂ) • e0 := by
      simp only [hU_adj, e0, e1, add_apply, smul_apply, rankOneBasis_apply,
        Fin.reduceEq, ite_true, ite_false, zero_add]
    have he0_split : e0 = ((1 / 2 : ℂ)) • (v_plus + v_minus) := by
      dsimp only [v_plus, v_minus]; module
    have he1_split : e1 = ((1 / 2 : ℂ)) • (v_plus - v_minus) := by
      dsimp only [v_plus, v_minus]; module
    have hrpow_e0 : (Z_op.modulus ^ (p - 1)) e0 =
        ((1 / 2 : ℂ)) • ((((3 : ℝ) ^ (p - 1) : ℝ) : ℂ) • v_plus + v_minus) := by
      conv_lhs => rw [he0_split]
      rw [map_smul, map_add, hrpow_plus, hrpow_minus]
    have hrpow_e1 : (Z_op.modulus ^ (p - 1)) e1 =
        ((1 / 2 : ℂ)) • ((((3 : ℝ) ^ (p - 1) : ℝ) : ℂ) • v_plus - v_minus) := by
      conv_lhs => rw [he1_split]
      rw [map_smul, map_sub, hrpow_plus, hrpow_minus]
    have hterm0 : ⟪e0, ((Z_op.modulus ^ (p - 1)) ∘L U†) e0⟫_ℂ =
        (((3 : ℝ) ^ (p - 1) : ℝ) : ℂ) / 2 - 1 / 2 := by
      have he00 : ⟪e0, e0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
      have he01 : ⟪e0, e1⟫_ℂ = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
      rw [ContinuousLinearMap.comp_apply, hU_adj_e0, hrpow_e1]
      simp only [v_plus, v_minus, inner_smul_right, inner_sub_right, inner_add_right,
        he00, he01]
      ring
    have hterm1 : ⟪e1, ((Z_op.modulus ^ (p - 1)) ∘L U†) e1⟫_ℂ =
        -((((3 : ℝ) ^ (p - 1) : ℝ) : ℂ) / 2 - 1 / 2) := by
      have he10 : ⟪e1, e0⟫_ℂ = 0 := horth.2 (by decide : (1 : Fin 2) ≠ 0)
      have he11 : ⟪e1, e1⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
      rw [ContinuousLinearMap.comp_apply, hU_adj_e1, map_smul, hrpow_e0]
      simp only [v_plus, v_minus, inner_smul_right, inner_add_right, inner_sub_right,
        he10, he11]
      ring
    have htr_prod : ((Z_op.modulus ^ (p - 1)) ∘L U†).operatorTrace = 0 := by
      have hmem : (Z_op.modulus ^ (p - 1)) ∘L U† ∈
          ((OperatorIdealFamily.traceClass ℂ).operatorGauge
            (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).finiteSubmodule :=
        finMemTraceClass _
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem
        (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis, tsum_fintype, Fin.sum_univ_two]
      simp only [OrthonormalBasis.coe_toHilbertBasis]
      change ⟪e0, ((Z_op.modulus ^ (p - 1)) ∘L U†) e0⟫_ℂ +
        ⟪e1, ((Z_op.modulus ^ (p - 1)) ∘L U†) e1⟫_ℂ = 0
      rw [hterm0, hterm1, add_neg_cancel]
    rw [htr_prod, mul_zero]
  exact ⟨hZ_tr, hW_not_pi, hZ_mod_ne, hsemi_ZI, hsemi_IZ, hsemi_ZI.trans hsemi_IZ.symm⟩

/-- **Repaired trace-zero non-symmetry example in `M_3(ℂ)` (Section 4.1, lines 1117--1165):**
for every `p > 1` with `p ≠ 2`, the trace-zero matrix `Z = diag(1, 1, -2) ∈ M_3(ℂ)` has
`tr(Z) = 0`, `[Z, I]_p = 0`, and `[I, Z]_p = ‖Z‖_p^{2 - p} (2 - 2^{p - 1}) ≠ 0`, showing
that `tr(Z) = 0` alone does not force `[I, Z]_p = [Z, I]_p`. -/
theorem trace_zero_non_symm_three_by_three_example {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (hp2 : p ≠ 2) :
    let d : Fin 3 → ℝ := fun i ↦ if i = 2 then -2 else 1
    let Z_op : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      finDiagOp (fun i ↦ (d i : ℂ))
    let Z : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 3)) p hp :=
      ⟨Z_op, mem_schatten_of_finiteRank p hp inferInstance⟩
    Z_op.operatorTrace = 0 ∧
      semiInner Z (one (EuclideanSpace ℂ (Fin 3)) p hp) = 0 ∧
      semiInner (one (EuclideanSpace ℂ (Fin 3)) p hp) Z =
        ((‖Z‖ ^ (2 - p) * (2 - (2 : ℝ) ^ (p - 1)) : ℝ) : ℂ) ∧
      semiInner Z (one (EuclideanSpace ℂ (Fin 3)) p hp) ≠
        semiInner (one (EuclideanSpace ℂ (Fin 3)) p hp) Z := by
  intro d Z_op Z
  have horth := (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  let absD : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
  have habsD_nn : ∀ i, 0 ≤ absD i := fun i ↦ by dsimp only [absD]; split_ifs <;> norm_num
  have hZ_mod : Z_op.modulus = finDiagOp (fun i ↦ (absD i : ℂ)) := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp (finDiagOp_nonneg habsD_nn), ?_⟩).symm
    dsimp only [Z_op]
    rw [finDiagOp_adjoint, finDiagOp_comp, finDiagOp_comp]
    congr 1; ext i
    dsimp only [d, absD]
    fin_cases i <;> simp
  have hZ_tr : Z_op.operatorTrace = 0 := by
    dsimp only [Z_op]
    rw [operatorTrace_finDiagOp, Fin.sum_univ_three]
    simp [d]
    norm_num
  have hU_apply : Z_op.polarFactor ∘L Z_op.modulus = Z_op :=
    Z_op.polarFactor_comp_modulus
  have hsemi_ZI : semiInner Z (one (EuclideanSpace ℂ (Fin 3)) p hp) = 0 := by
    rw [semiInner_one_right hp1]
    dsimp only [Z]
    rw [hZ_tr, mul_zero]
  have hsemi_IZ : semiInner (one (EuclideanSpace ℂ (Fin 3)) p hp) Z =
      ((‖Z‖ ^ (2 - p) * (2 - (2 : ℝ) ^ (p - 1)) : ℝ) : ℂ) := by
    rw [semiInner_eq_of_isPartialIsometry hp1 (one (EuclideanSpace ℂ (Fin 3)) p hp) Z hU_apply,
      toContinuousLinearMap_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    dsimp only [Z]
    let scaleOp : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      finDiagOp (fun i ↦ if i = 2 then (((2 : ℝ) ^ (p - 2) : ℝ) : ℂ) else 1)
    have hmod_p1 : Z_op.modulus ^ (p - 1) = scaleOp ∘L Z_op.modulus := by
      rw [hZ_mod, finDiagOp_rpow habsD_nn hp1_pos, finDiagOp_comp]
      congr 1; ext i
      dsimp only [absD]
      fin_cases i
      · simp
      · simp
      · simp only [Fin.reduceFinMk, ↓reduceIte]
        have h2 : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 2) * 2 := by
          rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        rw [h2, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hZ_adj_self : Z_op† = Z_op := finDiagOp_real_adjoint d
    have hprod : (Z_op.modulus ^ (p - 1)) ∘L Z_op.polarFactor† =
        finDiagOp (fun i : Fin 3 ↦ if i = 2 then (-(((2 : ℝ) ^ (p - 1) : ℝ) : ℂ)) else 1) := by
      rw [hmod_p1, ContinuousLinearMap.comp_assoc,
        Z_op.modulus_comp_adjoint_polarFactor, hZ_adj_self]
      dsimp only [scaleOp, Z_op]
      rw [finDiagOp_comp]
      congr 1; ext i
      dsimp only [d]
      fin_cases i
      · simp
      · simp
      · simp only [Fin.reduceFinMk, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_ofNat,
          mul_neg]
        congr 1
        have h2 : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 2) * 2 := by
          rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        rw [h2, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hprod, operatorTrace_finDiagOp, Fin.sum_univ_three]
    simp only [Fin.reduceEq, ↓reduceIte,
      Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_mul]
    ring
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have h0' : Z_op ((EuclideanSpace.basisFun (Fin 3) ℂ) 0) = 0 := by
      have hZ0 : Z.toContinuousLinearMap = 0 := by rw [h0]; rfl
      exact congrFun (congrArg DFunLike.coe hZ0) ((EuclideanSpace.basisFun (Fin 3) ℂ) 0)
    have hnorm := congrArg
      (fun v : EuclideanSpace ℂ (Fin 3) ↦ ⟪(EuclideanSpace.basisFun (Fin 3) ℂ) 0, v⟫_ℂ) h0'
    dsimp only [Z_op] at hnorm
    simp only [finDiagOp_apply, d, Fin.reduceEq, ↓reduceIte, Complex.ofReal_one, one_smul,
      inner_self_eq_norm_sq_to_K, horth.1,
      inner_zero_right] at hnorm
    norm_num at hnorm
  have h2_ne : 2 - (2 : ℝ) ^ (p - 1) ≠ 0 := by
    intro hzero
    have heq : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      linarith
    have hp_eq : p - 1 = 1 :=
      (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp heq
    exact hp2 (by linarith)
  have hne : semiInner Z (one (EuclideanSpace ℂ (Fin 3)) p hp) ≠
      semiInner (one (EuclideanSpace ℂ (Fin 3)) p hp) Z := by
    rw [hsemi_ZI, hsemi_IZ]
    have hprod_ne : ‖Z‖ ^ (2 - p) * (2 - (2 : ℝ) ^ (p - 1)) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr hZ_ne) _).ne' h2_ne
    exact Ne.symm (Complex.ofReal_ne_zero.mpr hprod_ne)
  exact ⟨hZ_tr, hsemi_ZI, hsemi_IZ, hne⟩

end WorkedExamples

end Papers.arxiv_2512_00227

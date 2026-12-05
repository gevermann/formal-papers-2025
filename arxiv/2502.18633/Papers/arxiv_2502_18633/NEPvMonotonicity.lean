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

public import PaperLib.Analysis.Matrix.KyFan
public import PaperLib.Analysis.Matrix.StiefelTraceOptimization
public import Papers.arxiv_2502_18633.Defs

/-!
# Monotonicity of the NEPv Iterations and Global Maximizer Structure

Formalization of orthogonal polar factor properties, the monotonicity theorems for the
unperturbed and perturbed NEPv iterations (`thm:main-NEPv-cvx` and `thm:main-NEPv-cvx-eps`(a)),
the NEPv and eigenvalue characterization of global maximizers of `f_{ε₀}`
(`thm:main-NEPv-cvx-eps`(b)), and the `1 × 1` counterexample showing that `P_* ∈ ℙ` requires
`0 ≤ tr(P_*ᵀ D)`.

## Main declarations

- **Orthogonal polar factors and nuclear norm trace bounds**: `exists_orthogonalPolarFactor`,
  `isOrthogonalPolarFactor_unique_of_det_ne_zero`, `stiefel_mul_orthogonal_mem`,
  `mul_polarFactor_mem_psdCrossSet`, `trace_le_nuclearNorm`,
  `trace_lt_nuclearNorm_of_not_posSemidef`.
- **NEPv operator symmetry and ascent theorems**: `nepvMatrixUnperturbed_isHermitian`,
  `nepvMatrixPerturbed_isHermitian`, `occa21Obj_ascent_of_nepv_gain`,
  `occa21EpsObj_ascent_of_nepv_gain`.
- **Global maximizers of `f_{ε₀}` and counterexample**:
  `maximizer_occa21EpsObj_mul_polarFactor_mem_psdCrossSet`,
  `maximizer_occa21EpsObj_mem_psdCrossSet_of_trace_nonneg`,
  `maximizer_occa21EpsObj_nepv_and_eig`,
  `maximizer_occa21EpsObj_not_mem_psdCrossSet_counterexample`.

## Source correspondence

- `OLSRL21V2.tex` (`arXiv:2502.18633`), Section 1 (polar
  factor uniqueness, line 443) and Section 3: Theorem 3.3 (`\label{thm:main-NEPv-cvx}`),
  Theorem 3.5(a) & 3.5(b) (`\label{thm:main-NEPv-cvx-eps}`).

## Formalization notes

- In Theorem 3.5(b) (`thm:main-NEPv-cvx-eps`), the claim `P_* ∈ ℙ` holds when
  `0 ≤ tr(P_*ᵀ D)` (`maximizer_occa21EpsObj_mem_psdCrossSet_of_trace_nonneg`), whereas an arbitrary
  maximizer `P_*` may satisfy `tr(P_*ᵀ D) < 0`
  (`maximizer_occa21EpsObj_not_mem_psdCrossSet_counterexample`); updating `P_*` to `P_* Q` always
  yields a maximizer in `ℙ` (`maximizer_occa21EpsObj_mul_polarFactor_mem_psdCrossSet`), and the
  NEPv and eigenvalue claims hold for every maximizer (`maximizer_occa21EpsObj_nepv_and_eig`).
-/

public section

namespace Papers.arxiv_2502_18633

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Orthogonal Polar Factors, Nuclear Norm Trace Bounds, and `psdCrossSet` -/

private lemma l2_opNorm_le_one_of_orth {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : ‖Q‖ ≤ 1 := by
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    conjTranspose_eq_transpose_of_trivial, hQ, sub_self]
  exact PosSemidef.zero

private lemma orth_entry_sq_sum_eq_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : Mᵀ * M = 1) :
    (∀ j : Fin k, ∑ r : Fin k, M r j ^ 2 = 1) ∧
      (∀ i : Fin k, ∑ c : Fin k, M i c ^ 2 = 1) := by
  have hMMt : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have h := congrFun (congrFun hM j) j
    simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply, sq] using h
  · have h := congrFun (congrFun hMMt i) i
    simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply, sq] using h

private lemma orth_diag_le_one_and_off_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : Mᵀ * M = 1) (i : Fin k) :
    M i i ≤ 1 ∧ (M i i = 1 → (∀ r : Fin k, r ≠ i → M r i = 0) ∧
      (∀ c : Fin k, c ≠ i → M i c = 0)) := by
  obtain ⟨hcol, hrow⟩ := orth_entry_sq_sum_eq_one hM
  have hdiag_sq : M i i ^ 2 ≤ 1 := by
    have h1 := hcol i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h1
    have hnonneg : 0 ≤ ∑ r ∈ Finset.univ.erase i, M r i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hdiag_le : M i i ≤ 1 := by
    nlinarith [sq_nonneg (1 - M i i)]
  refine ⟨hdiag_le, fun hii ↦ ⟨fun r hri ↦ ?_, fun c hci ↦ ?_⟩⟩
  · have hsum0 : ∑ a ∈ Finset.univ.erase i, M a i ^ 2 = 0 := by
      have h1 := hcol i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hii, one_pow] at h1
      linarith
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 r
      (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩)
    exact sq_eq_zero_iff.mp hr
  · have hsum0 : ∑ a ∈ Finset.univ.erase i, M i a ^ 2 = 0 := by
      have h1 := hrow i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hii, one_pow] at h1
      linarith
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 c
      (Finset.mem_erase.mpr ⟨hci, Finset.mem_univ c⟩)
    exact sq_eq_zero_iff.mp hc

/-- Every square real matrix `C ∈ ℝ^{k × k}` admits an orthogonal polar factor `Q ∈ 𝕆^{k × k}`
satisfying `Qᵀ * Q = 1`, `(Qᵀ * C).PosSemidef`, and `(Qᵀ * C).trace = Matrix.nuclearNorm C`. -/
theorem exists_orthogonalPolarFactor {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    ∃ Q : Matrix (Fin k) (Fin k) ℝ, IsOrthogonalPolarFactor C Q := by
  obtain ⟨U, V, σ, hU, hV, hσ, hC⟩ := Matrix.exists_real_svd C
  refine ⟨U * Vᵀ, ?_⟩
  rw [isOrthogonalPolarFactor_iff]
  have hVUt_C : (U * Vᵀ)ᵀ * C = V * diagonal σ * Vᵀ := by
    calc (U * Vᵀ)ᵀ * C
        = V * (Uᵀ * U) * diagonal σ * Vᵀ := by
          rw [hC, transpose_mul, transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = V * diagonal σ * Vᵀ := by rw [hU, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · calc (U * Vᵀ)ᵀ * (U * Vᵀ)
        = V * (Uᵀ * U) * Vᵀ := by
          rw [transpose_mul, transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hU, Matrix.mul_one]
      _ = 1 := mul_eq_one_comm.mp hV
  · rw [hVUt_C]
    have hdiag_psd : (diagonal σ).PosSemidef := posSemidef_diagonal_iff.mpr hσ
    simpa [conjTranspose_eq_transpose_of_trivial] using hdiag_psd.mul_mul_conjTranspose_same V
  · rw [hVUt_C]
    calc (V * diagonal σ * Vᵀ).trace
        = (Vᵀ * (V * diagonal σ)).trace := trace_mul_comm _ _
      _ = (diagonal σ).trace := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
      _ = ∑ i : Fin k, σ i := trace_diagonal σ
      _ = C.nuclearNorm := by rw [hC, nuclearNorm_of_svd hU hV hσ]

/-- When `C ∈ ℝ^{k × k}` is nonsingular (`C.det ≠ 0`), its orthogonal polar factor is unique
(`OLSRL21V2.tex`, line 443). -/
theorem isOrthogonalPolarFactor_unique_of_det_ne_zero {k : ℕ}
    {C Q₁ Q₂ : Matrix (Fin k) (Fin k) ℝ} (hdet : C.det ≠ 0)
    (hQ₁ : IsOrthogonalPolarFactor C Q₁) (hQ₂ : IsOrthogonalPolarFactor C Q₂) :
    Q₁ = Q₂ := by
  rw [isOrthogonalPolarFactor_iff] at hQ₁ hQ₂
  obtain ⟨Q₀, _, hsing⟩ :=
    Matrix.exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero hdet
  have hmem₁ : Q₁ᵀ ∈ Matrix.traceMaximizerSet C := by
    rw [Matrix.mem_traceMaximizerSet_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Q₁ᵀᵀ * Q₁ᵀ = 1 := by
        rw [transpose_transpose]
        exact mul_eq_one_comm.mp hQ₁.1
      exact l2_opNorm_le_one_of_orth h1
    · rw [Matrix.trace_mul_comm]
      exact hQ₁.2.2
  have hmem₂ : Q₂ᵀ ∈ Matrix.traceMaximizerSet C := by
    rw [Matrix.mem_traceMaximizerSet_iff]
    refine ⟨?_, ?_⟩
    · have h2 : Q₂ᵀᵀ * Q₂ᵀ = 1 := by
        rw [transpose_transpose]
        exact mul_eq_one_comm.mp hQ₂.1
      exact l2_opNorm_le_one_of_orth h2
    · rw [Matrix.trace_mul_comm]
      exact hQ₂.2.2
  rw [hsing, Set.mem_singleton_iff] at hmem₁ hmem₂
  calc Q₁ = Q₁ᵀᵀ := (transpose_transpose Q₁).symm
    _ = Q₀ᵀ := congrArg Matrix.transpose hmem₁
    _ = Q₂ᵀᵀ := (congrArg Matrix.transpose hmem₂).symm
    _ = Q₂ := transpose_transpose Q₂

/-- Right multiplication by an orthogonal matrix preserves membership in
`Matrix.stiefelMatrixSet`. -/
theorem stiefel_mul_orthogonal_mem {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hQ : Qᵀ * Q = 1) : P * Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff] at hP ⊢
  calc (P * Q)ᵀ * (P * Q)
      = Qᵀ * (Pᵀ * P) * Q := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Qᵀ * Q := by rw [hP, Matrix.mul_one]
    _ = 1 := hQ

/-- Multiplying `P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)` on the right by an orthogonal polar
factor `Q` of `Pᵀ * D` produces `P * Q ∈ psdCrossSet D`. -/
theorem mul_polarFactor_mem_psdCrossSet {n k : ℕ} {D : Matrix (Fin n) (Fin k) ℝ}
    {P : Matrix (Fin n) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hQ : IsOrthogonalPolarFactor (Pᵀ * D) Q) : P * Q ∈ psdCrossSet D := by
  rw [isOrthogonalPolarFactor_iff] at hQ
  rw [mem_psdCrossSet_iff]
  refine ⟨stiefel_mul_orthogonal_mem hP hQ.1, ?_⟩
  simpa [transpose_mul, Matrix.mul_assoc] using hQ.2.1

/-- For every square real matrix `C`, `C.trace ≤ Matrix.nuclearNorm C`. -/
theorem trace_le_nuclearNorm {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    C.trace ≤ Matrix.nuclearNorm C := by
  obtain ⟨Q, hQ⟩ := exists_orthogonalPolarFactor C
  rw [isOrthogonalPolarFactor_iff] at hQ
  have hC_eq : C = Q * (Qᵀ * C) := by
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hQ.1, Matrix.one_mul]
  calc C.trace = (Q * (Qᵀ * C)).trace := by rw [← hC_eq]
    _ ≤ (Qᵀ * C).trace :=
        trace_mul_le_trace_of_opNorm_le_one_of_posSemidef (l2_opNorm_le_one_of_orth hQ.1) hQ.2.1
    _ = C.nuclearNorm := hQ.2.2

/-- If `C ∈ ℝ^{k × k}` is not positive semidefinite, then `C.trace < Matrix.nuclearNorm C`
(`[zhwb:2022, Lemma 3]`). -/
theorem trace_lt_nuclearNorm_of_not_posSemidef {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : ¬ C.PosSemidef) : C.trace < Matrix.nuclearNorm C := by
  refine lt_of_le_of_ne (trace_le_nuclearNorm C) fun heq ↦ hC ?_
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := Matrix.exists_real_svd C
  let M : Matrix (Fin k) (Fin k) ℝ := Vᵀ * U
  have hM_orth : Mᵀ * M = 1 := by
    calc Mᵀ * M = Uᵀ * (V * Vᵀ) * U := by
          simp only [M, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [mul_eq_one_comm.mp hV, Matrix.mul_one]
      _ = 1 := hU
  have htr : C.trace = ∑ i : Fin k, M i i * σ i := by
    calc C.trace = (U * diagonal σ * Vᵀ).trace := by rw [hSVD]
      _ = (Vᵀ * (U * diagonal σ)).trace := trace_mul_comm _ _
      _ = (M * diagonal σ).trace := by simp only [M, Matrix.mul_assoc]
      _ = ∑ i : Fin k, M i i * σ i := by simp [trace, Matrix.mul_apply, diagonal]
  have hnuc : C.nuclearNorm = ∑ i : Fin k, σ i := by
    rw [hSVD, nuclearNorm_of_svd hU hV hσ]
  have hdiff : ∑ i : Fin k, (1 - M i i) * σ i = 0 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [← hnuc, ← htr, heq, sub_self]
  have hMdiag : M * diagonal σ = diagonal σ := by
    ext r c
    simp only [Matrix.mul_apply, diagonal, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases eq_or_lt_of_le (hσ c) with hc0 | hcpos
    · rcases eq_or_ne r c with rfl | hrc
      · simp [← hc0]
      · simp [← hc0, hrc]
    · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (sub_nonneg.mpr (orth_diag_le_one_and_off_zero hM_orth i).1) (hσ i)).mp
        hdiff c (Finset.mem_univ c)
      rcases mul_eq_zero.mp hterm with h1 | h0
      · have hcc : M c c = 1 := (sub_eq_zero.mp h1).symm
        rcases eq_or_ne r c with rfl | hrc
        · simp [hcc]
        · simp [hrc, (orth_diag_le_one_and_off_zero hM_orth c).2 hcc |>.1 r hrc]
      · exact absurd h0 hcpos.ne'
  have hC_psd : C = V * diagonal σ * Vᵀ := by
    calc C = U * diagonal σ * Vᵀ := hSVD
      _ = (V * Vᵀ) * U * diagonal σ * Vᵀ := by rw [mul_eq_one_comm.mp hV, Matrix.one_mul]
      _ = V * (M * diagonal σ) * Vᵀ := by simp only [M, Matrix.mul_assoc]
      _ = V * diagonal σ * Vᵀ := by rw [hMdiag]
  rw [hC_psd]
  have hdiag_psd : (diagonal σ).PosSemidef := posSemidef_diagonal_iff.mpr hσ
  simpa [conjTranspose_eq_transpose_of_trivial] using hdiag_psd.mul_mul_conjTranspose_same V

/-! ### 2. Monotonicity of the Unperturbed and Perturbed NEPv Iterations -/

private lemma rankOneBasis_isHermitian (n : ℕ) (i : Fin n) :
    (rankOneBasis n i).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext r c
  simp only [transpose_apply, rankOneBasis_apply]
  by_cases hrc : r = i ∧ c = i
  · simp [hrc]
  · have hcr : ¬ (c = i ∧ r = i) := fun h ↦ hrc ⟨h.2, h.1⟩
    simp [hrc, hcr]

private lemma trace_transpose_rankOneBasis_mul_self {n k : ℕ}
    (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (Pᵀ * rankOneBasis n i * P).trace = ∑ j : Fin k, P i j ^ 2 := by
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, rankOneBasis_apply,
    mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro r _ hri; simp [hri]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro c _ hci; simp [hci]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma rowL2Norm_eq_sqrt_trace {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    P.rowL2Norm i = Real.sqrt (Pᵀ * rankOneBasis n i * P).trace := by
  rw [Matrix.rowL2Norm_def, trace_transpose_rankOneBasis_mul_self]

private lemma trace_transpose_rankOneBasis_nonneg {n k : ℕ}
    (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    0 ≤ (Pᵀ * rankOneBasis n i * P).trace := by
  rw [trace_transpose_rankOneBasis_mul_self]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma l21Norm_eq_sum_sqrt_trace {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    P.rowL2L1Norm = ∑ i : Fin n, Real.sqrt (Pᵀ * rankOneBasis n i * P).trace := by
  rw [Matrix.rowL2L1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ rowL2Norm_eq_sqrt_trace P i

private lemma trace_conj_orth_eq {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    ((P * Q)ᵀ * M * (P * Q)).trace = (Pᵀ * M * P).trace := by
  calc ((P * Q)ᵀ * M * (P * Q)).trace
      = (Qᵀ * (Pᵀ * M * P) * Q).trace := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (Q * Qᵀ * (Pᵀ * M * P)).trace := trace_mul_cycle _ _ _
    _ = (Pᵀ * M * P).trace := by rw [mul_eq_one_comm.mp hQ, Matrix.one_mul]

/-- The unperturbed NEPv matrix `H(P)` is Hermitian whenever `A` is Hermitian. -/
theorem nepvMatrixUnperturbed_isHermitian {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    (nepvMatrixUnperturbed A D α P).IsHermitian := by
  rw [nepvMatrixUnperturbed_def, IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hAt : Aᵀ = A := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA
  ext r c
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_sum, transpose_mul,
    transpose_transpose, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hAt, add_comm ((P * Dᵀ) r c)]
  congr 2
  have hi (i : Fin n) : (rankOneBasis n i)ᵀ = rankOneBasis n i := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using rankOneBasis_isHermitian n i
  simp only [hi]

/-- The perturbed NEPv matrix `H_{ε₀}(P)` is Hermitian whenever `A` is Hermitian. -/
theorem nepvMatrixPerturbed_isHermitian {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    (nepvMatrixPerturbed A D α ε₀ P).IsHermitian := by
  rw [nepvMatrixPerturbed_def, IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hAt : Aᵀ = A := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA
  ext r c
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_sum, transpose_mul,
    transpose_transpose, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hAt, add_comm ((P * Dᵀ) r c)]
  congr 2
  have hi (i : Fin n) : (rankOneBasis n i)ᵀ = rankOneBasis n i := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using rankOneBasis_isHermitian n i
  simp only [hi]

private lemma quad_ratio_tangent_lower_bound {a b x₁ x₂ : ℝ} (ha : 0 < a) (hx₁ : 0 < x₁) :
    x₂ ^ 2 / x₁ - b ^ 2 / a ≥ 2 * (b / a) * (x₂ - b) - (b / a) ^ 2 * (x₁ - a) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hx₁_ne : x₁ ≠ 0 := hx₁.ne'
  have hdiff : x₂ ^ 2 / x₁ - b ^ 2 / a -
      (2 * (b / a) * (x₂ - b) - (b / a) ^ 2 * (x₁ - a)) =
      (x₂ - (b / a) * x₁) ^ 2 / x₁ := by
    field_simp
    ring
  have hnonneg : 0 ≤ (x₂ - (b / a) * x₁) ^ 2 / x₁ :=
    div_nonneg (sq_nonneg _) hx₁.le
  linarith

private lemma sqrt_tangent_upper_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    Real.sqrt u - Real.sqrt v ≤ (1 / 2) * (Real.sqrt v)⁻¹ * (u - v) := by
  have hsqrt_v_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsqrt_v_ne : Real.sqrt v ≠ 0 := hsqrt_v_pos.ne'
  have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hid : (1 / 2) * (Real.sqrt v)⁻¹ * (u - v) - (Real.sqrt u - Real.sqrt v) =
      (Real.sqrt u - Real.sqrt v) ^ 2 / (2 * Real.sqrt v) := by
    calc (1 / 2) * (Real.sqrt v)⁻¹ * (u - v) - (Real.sqrt u - Real.sqrt v)
        = (1 / 2) * (Real.sqrt v)⁻¹ * (Real.sqrt u ^ 2 - Real.sqrt v ^ 2) -
            (Real.sqrt u - Real.sqrt v) := by rw [hsq_u, hsq_v]
      _ = (Real.sqrt u - Real.sqrt v) ^ 2 / (2 * Real.sqrt v) := by
          field_simp
          ring
  have hnonneg : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 / (2 * Real.sqrt v) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma trace_cross_term_le_two_mul_trace {n k : ℕ} {D : Matrix (Fin n) (Fin k) ℝ}
    {P Ptilde : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hPtilde : Ptilde ∈ psdCrossSet D) :
    (Ptildeᵀ * (D * Pᵀ + P * Dᵀ) * Ptilde).trace ≤ 2 * (Ptildeᵀ * D).trace := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff] at hP
  rw [mem_psdCrossSet_iff, mem_stiefelMatrixSet_iff, isOrthonormalCols_iff] at hPtilde
  have hP_op : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_orth hP
  have hPt_op : ‖Pᵀ‖ ≤ 1 := by
    simpa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hP_op
  have hPtilde_op : ‖Ptilde‖ ≤ 1 := l2_opNorm_le_one_of_orth hPtilde.1
  have hPtPtilde_op : ‖Pᵀ * Ptilde‖ ≤ 1 := by
    calc ‖Pᵀ * Ptilde‖ ≤ ‖Pᵀ‖ * ‖Ptilde‖ := l2_opNorm_mul Pᵀ Ptilde
      _ ≤ 1 * 1 := mul_le_mul hPt_op hPtilde_op (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h1 : (Ptildeᵀ * (D * Pᵀ) * Ptilde).trace ≤ (Ptildeᵀ * D).trace := by
    have hcyc : (Ptildeᵀ * (D * Pᵀ) * Ptilde).trace = ((Pᵀ * Ptilde) * (Ptildeᵀ * D)).trace := by
      calc (Ptildeᵀ * (D * Pᵀ) * Ptilde).trace
          = ((Ptildeᵀ * D) * (Pᵀ * Ptilde)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Pᵀ * Ptilde) * (Ptildeᵀ * D)).trace := trace_mul_comm _ _
    rw [hcyc]
    exact trace_mul_le_trace_of_opNorm_le_one_of_posSemidef hPtPtilde_op hPtilde.2
  have h2 : (Ptildeᵀ * (P * Dᵀ) * Ptilde).trace ≤ (Ptildeᵀ * D).trace := by
    have hcyc : (Ptildeᵀ * (P * Dᵀ) * Ptilde).trace = ((Pᵀ * Ptilde) * (Ptildeᵀ * D)).trace := by
      calc (Ptildeᵀ * (P * Dᵀ) * Ptilde).trace
          = ((Ptildeᵀ * P * Dᵀ) * Ptilde).trace := by simp only [Matrix.mul_assoc]
        _ = (Ptilde * (Ptildeᵀ * P * Dᵀ)).trace := trace_mul_comm _ _
        _ = ((Ptilde * (Ptildeᵀ * P * Dᵀ))ᵀ).trace := (trace_transpose _).symm
        _ = (D * (Pᵀ * Ptilde) * Ptildeᵀ).trace := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = ((Pᵀ * Ptilde) * Ptildeᵀ * D).trace := (trace_mul_cycle _ _ _).symm
        _ = ((Pᵀ * Ptilde) * (Ptildeᵀ * D)).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    exact trace_mul_le_trace_of_opNorm_le_one_of_posSemidef hPtPtilde_op hPtilde.2
  have hsplit : (Ptildeᵀ * (D * Pᵀ + P * Dᵀ) * Ptilde).trace =
      (Ptildeᵀ * (D * Pᵀ) * Ptilde).trace + (Ptildeᵀ * (P * Dᵀ) * Ptilde).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  linarith

private lemma scalar_regularized_ascent {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {α η : ℝ} {w r rtilde : Fin n → ℝ}
    {P Phat : Matrix (Fin n) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank) (hα : 0 ≤ α)
    (hP : P ∈ psdCrossSet D)
    (hPhat : Phat ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hQ : IsOrthogonalPolarFactor (Phatᵀ * D) Q)
    (hr_bound : ∀ i : Fin n,
      rtilde i - r i ≤ (1 / 2) * w i *
        (((Phat * Q)ᵀ * rankOneBasis n i * (Phat * Q)).trace - (Pᵀ * rankOneBasis n i * P).trace))
    (hgain :
      let H := (2 * optimalScaling A D P) • ((D * Pᵀ + P * Dᵀ) - optimalScaling A D P • A) -
        α • ∑ i : Fin n, w i • rankOneBasis n i
      (Phatᵀ * H * Phat).trace ≥ (Pᵀ * H * P).trace + η) :
    let Ptilde := Phat * Q
    Ptilde ∈ psdCrossSet D ∧
      (((Ptildeᵀ * D).trace ^ 2 / (Ptildeᵀ * A * Ptilde).trace - α * ∑ i : Fin n, rtilde i) ≥
        ((Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace - α * ∑ i : Fin n, r i) + η / 2) := by
  intro Ptilde
  have hPtilde_mem : Ptilde ∈ psdCrossSet D := mul_polarFactor_mem_psdCrossSet hPhat hQ
  refine ⟨hPtilde_mem, ?_⟩
  have hP_stiefel : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := (mem_psdCrossSet_iff.mp hP).1
  have hP_orth : Pᵀ * P = 1 :=
    isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hP_stiefel)
  have hPtilde_stiefel : Ptilde ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
    (mem_psdCrossSet_iff.mp hPtilde_mem).1
  have ha_pos : 0 < (Pᵀ * A * P).trace :=
    trace_transpose_mul_posSemidef_pos_of_rank_gt hA hP_stiefel hk (by simpa using hrank)
  have hatilde_pos : 0 < (Ptildeᵀ * A * Ptilde).trace :=
    trace_transpose_mul_posSemidef_pos_of_rank_gt hA hPtilde_stiefel hk (by simpa using hrank)
  have hb_nonneg : 0 ≤ (Pᵀ * D).trace := (mem_psdCrossSet_iff.mp hP).2.trace_nonneg
  set h : ℝ := optimalScaling A D P
  have hh_eq : h = (Pᵀ * D).trace / (Pᵀ * A * P).trace := optimalScaling_def A D P
  have hh_nonneg : 0 ≤ h := by rw [hh_eq]; exact div_nonneg hb_nonneg ha_pos.le
  have hquad : (Ptildeᵀ * D).trace ^ 2 / (Ptildeᵀ * A * Ptilde).trace -
      (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace ≥
      2 * h * ((Ptildeᵀ * D).trace - (Pᵀ * D).trace) -
        h ^ 2 * ((Ptildeᵀ * A * Ptilde).trace - (Pᵀ * A * P).trace) := by
    rw [hh_eq]
    exact quad_ratio_tangent_lower_bound ha_pos hatilde_pos
  have hquad2 :
      2 * (2 * h * ((Ptildeᵀ * D).trace - (Pᵀ * D).trace) -
        h ^ 2 * ((Ptildeᵀ * A * Ptilde).trace - (Pᵀ * A * P).trace)) =
      (4 * h * (Ptildeᵀ * D).trace - 2 * h ^ 2 * (Ptildeᵀ * A * Ptilde).trace) -
        (4 * h * (Pᵀ * D).trace - 2 * h ^ 2 * (Pᵀ * A * P).trace) := by
    ring
  have hreg_sum : 2 * (α * ∑ i : Fin n, rtilde i - α * ∑ i : Fin n, r i) ≤
      α * ((∑ i : Fin n, w i * (Ptildeᵀ * rankOneBasis n i * Ptilde).trace) -
        (∑ i : Fin n, w i * (Pᵀ * rankOneBasis n i * P).trace)) := by
    have h1 : α * ∑ i : Fin n, rtilde i - α * ∑ i : Fin n, r i =
        α * ∑ i : Fin n, (rtilde i - r i) := by
      rw [← mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin n, (rtilde i - r i) ≤
        (1 / 2) * ((∑ i : Fin n, w i * (Ptildeᵀ * rankOneBasis n i * Ptilde).trace) -
          (∑ i : Fin n, w i * (Pᵀ * rankOneBasis n i * P).trace)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_sub, ← mul_assoc]
      exact hr_bound i
    rw [h1]
    calc 2 * (α * ∑ i : Fin n, (rtilde i - r i))
        ≤ 2 * (α * ((1 / 2) *
            ((∑ i : Fin n, w i * (Ptildeᵀ * rankOneBasis n i * Ptilde).trace) -
              (∑ i : Fin n, w i * (Pᵀ * rankOneBasis n i * P).trace)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hα) (by norm_num)
      _ = α * ((∑ i : Fin n, w i * (Ptildeᵀ * rankOneBasis n i * Ptilde).trace) -
            (∑ i : Fin n, w i * (Pᵀ * rankOneBasis n i * P).trace)) := by
          ring
  let H : Matrix (Fin n) (Fin n) ℝ :=
    (2 * h) • ((D * Pᵀ + P * Dᵀ) - h • A) - α • ∑ i : Fin n, w i • rankOneBasis n i
  have hgain' : (Phatᵀ * H * Phat).trace ≥ (Pᵀ * H * P).trace + η := by
    dsimp only at hgain
    exact hgain
  have hHP : (Pᵀ * H * P).trace =
      4 * h * (Pᵀ * D).trace - 2 * h ^ 2 * (Pᵀ * A * P).trace -
        α * ∑ i : Fin n, w i * (Pᵀ * rankOneBasis n i * P).trace := by
    have hcrossP : (Pᵀ * (D * Pᵀ + P * Dᵀ) * P).trace = 2 * (Pᵀ * D).trace := by
      calc (Pᵀ * (D * Pᵀ + P * Dᵀ) * P).trace
          = (Pᵀ * D * (Pᵀ * P) + (Pᵀ * P) * Dᵀ * P).trace := by
            rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = (Pᵀ * D + (Pᵀ * D)ᵀ).trace := by
            rw [hP_orth, Matrix.mul_one, Matrix.one_mul, transpose_mul, transpose_transpose]
        _ = 2 * (Pᵀ * D).trace := by
            rw [trace_add, trace_transpose]; ring
    have hsumP : (Pᵀ * (∑ i : Fin n, w i • rankOneBasis n i) * P).trace =
        ∑ i : Fin n, w i * (Pᵀ * rankOneBasis n i * P).trace := by
      rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    calc (Pᵀ * H * P).trace
        = ((2 * h) • (Pᵀ * ((D * Pᵀ + P * Dᵀ) - h • A) * P) -
            α • (Pᵀ * (∑ i : Fin n, w i • rankOneBasis n i) * P)).trace := by
          simp only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (2 * h) * ((Pᵀ * (D * Pᵀ + P * Dᵀ) * P).trace - h * (Pᵀ * A * P).trace) -
            α * (Pᵀ * (∑ i : Fin n, w i • rankOneBasis n i) * P).trace := by
          rw [trace_sub, trace_smul, trace_smul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul, smul_eq_mul,
            smul_eq_mul]
      _ = 4 * h * (Pᵀ * D).trace - 2 * h ^ 2 * (Pᵀ * A * P).trace -
            α * ∑ i : Fin n, w i * (Pᵀ * rankOneBasis n i * P).trace := by
          rw [hcrossP, hsumP]; ring
  have hHPtilde_le : (Ptildeᵀ * H * Ptilde).trace ≤
      4 * h * (Ptildeᵀ * D).trace - 2 * h ^ 2 * (Ptildeᵀ * A * Ptilde).trace -
        α * ∑ i : Fin n, w i * (Ptildeᵀ * rankOneBasis n i * Ptilde).trace := by
    have hcrossPt : (Ptildeᵀ * (D * Pᵀ + P * Dᵀ) * Ptilde).trace ≤ 2 * (Ptildeᵀ * D).trace :=
      trace_cross_term_le_two_mul_trace hP_stiefel hPtilde_mem
    have hsumPt : (Ptildeᵀ * (∑ i : Fin n, w i • rankOneBasis n i) * Ptilde).trace =
        ∑ i : Fin n, w i * (Ptildeᵀ * rankOneBasis n i * Ptilde).trace := by
      rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    have hEq : (Ptildeᵀ * H * Ptilde).trace =
        (2 * h) * ((Ptildeᵀ * (D * Pᵀ + P * Dᵀ) * Ptilde).trace -
          h * (Ptildeᵀ * A * Ptilde).trace) -
          α * ∑ i : Fin n, w i * (Ptildeᵀ * rankOneBasis n i * Ptilde).trace := by
      calc (Ptildeᵀ * H * Ptilde).trace
          = ((2 * h) • (Ptildeᵀ * ((D * Pᵀ + P * Dᵀ) - h • A) * Ptilde) -
              α • (Ptildeᵀ * (∑ i : Fin n, w i • rankOneBasis n i) * Ptilde)).trace := by
            simp only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = (2 * h) * ((Ptildeᵀ * (D * Pᵀ + P * Dᵀ) * Ptilde).trace -
              h * (Ptildeᵀ * A * Ptilde).trace) -
              α * (Ptildeᵀ * (∑ i : Fin n, w i • rankOneBasis n i) * Ptilde).trace := by
            rw [trace_sub, trace_smul, trace_smul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul, smul_eq_mul,
              smul_eq_mul]
        _ = _ := by rw [hsumPt]
    rw [hEq]
    have hmul : (2 * h) * (Ptildeᵀ * (D * Pᵀ + P * Dᵀ) * Ptilde).trace ≤
        (2 * h) * (2 * (Ptildeᵀ * D).trace) :=
      mul_le_mul_of_nonneg_left hcrossPt (by linarith)
    linarith
  have hQ_orth : Qᵀ * Q = 1 := (isOrthogonalPolarFactor_iff.mp hQ).1
  have hHPhat : (Ptildeᵀ * H * Ptilde).trace = (Phatᵀ * H * Phat).trace :=
    trace_conj_orth_eq H Phat hQ_orth
  linarith

/-- **Theorem 3.3 (`thm:main-NEPv-cvx`)**: if `P ∈ ℙ` has no zero rows and `Phat ∈ 𝕆^{n × k}`
achieves `tr(Phatᵀ H(P) Phat) ≥ tr(Pᵀ H(P) P) + η`, then `Ptilde = Phat * Q ∈ ℙ` (where `Q` is an
orthogonal polar factor of `Phatᵀ * D`) satisfies `f(Ptilde) ≥ f(P) + η / 2`. -/
theorem occa21Obj_ascent_of_nepv_gain {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {α η : ℝ}
    {P Phat : Matrix (Fin n) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank) (hα : 0 ≤ α)
    (hP : P ∈ psdCrossSet D) (hP_nz : HasNoZeroRows P)
    (hPhat : Phat ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hQ : IsOrthogonalPolarFactor (Phatᵀ * D) Q)
    (hgain : (Phatᵀ * nepvMatrixUnperturbed A D α P * Phat).trace ≥
      (Pᵀ * nepvMatrixUnperturbed A D α P * P).trace + η) :
    Phat * Q ∈ psdCrossSet D ∧ occa21Obj A D α (Phat * Q) ≥ occa21Obj A D α P + η / 2 := by
  rw [hasNoZeroRows_iff] at hP_nz
  rw [occa21Obj_def, occa21Obj_def, l21Norm_eq_sum_sqrt_trace, l21Norm_eq_sum_sqrt_trace]
  rw [nepvMatrixUnperturbed_def] at hgain
  refine scalar_regularized_ascent hA hk hrank hα hP hPhat hQ (fun i ↦ ?_) hgain
  have hvi_pos : 0 < (Pᵀ * rankOneBasis n i * P).trace := by
    have hne : Real.sqrt (Pᵀ * rankOneBasis n i * P).trace ≠ 0 := by
      rw [← rowL2Norm_eq_sqrt_trace]
      exact hP_nz i
    exact lt_of_le_of_ne (trace_transpose_rankOneBasis_nonneg P i) fun h0 ↦ hne (by simp [← h0])
  exact sqrt_tangent_upper_bound (trace_transpose_rankOneBasis_nonneg (Phat * Q) i) hvi_pos

/-- **Theorem 3.5(a) (`thm:main-NEPv-cvx-eps`)**: for `ε₀ ≠ 0`, if `P ∈ ℙ` and `Phat ∈ 𝕆^{n × k}`
satisfy `tr(Phatᵀ H_{ε₀}(P) Phat) ≥ tr(Pᵀ H_{ε₀}(P) P) + η`, then `Ptilde = Phat * Q ∈ ℙ` (where
`Q` is an orthogonal polar factor of `Phatᵀ * D`) satisfies `f_{ε₀}(Ptilde) ≥ f_{ε₀}(P) + η / 2`. -/
theorem occa21EpsObj_ascent_of_nepv_gain {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ η : ℝ}
    {P Phat : Matrix (Fin n) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank) (hα : 0 ≤ α) (hε : ε₀ ≠ 0)
    (hP : P ∈ psdCrossSet D)
    (hPhat : Phat ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hQ : IsOrthogonalPolarFactor (Phatᵀ * D) Q)
    (hgain : (Phatᵀ * nepvMatrixPerturbed A D α ε₀ P * Phat).trace ≥
      (Pᵀ * nepvMatrixPerturbed A D α ε₀ P * P).trace + η) :
    Phat * Q ∈ psdCrossSet D ∧
      occa21EpsObj A D α ε₀ (Phat * Q) ≥ occa21EpsObj A D α ε₀ P + η / 2 := by
  rw [occa21EpsObj_def, occa21EpsObj_def]
  rw [nepvMatrixPerturbed_def] at hgain
  refine scalar_regularized_ascent hA hk hrank hα hP hPhat hQ (fun i ↦ ?_) hgain
  have hε_pos : 0 < ε₀ ^ 2 := sq_pos_of_ne_zero hε
  have hui : 0 ≤ ((Phat * Q)ᵀ * rankOneBasis n i * (Phat * Q)).trace + ε₀ ^ 2 := by
    linarith [trace_transpose_rankOneBasis_nonneg (Phat * Q) i]
  have hvi : 0 < (Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2 := by
    linarith [trace_transpose_rankOneBasis_nonneg P i]
  have hsub : (((Phat * Q)ᵀ * rankOneBasis n i * (Phat * Q)).trace + ε₀ ^ 2) -
      ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2) =
      ((Phat * Q)ᵀ * rankOneBasis n i * (Phat * Q)).trace -
        (Pᵀ * rankOneBasis n i * P).trace := by ring
  have hb := sqrt_tangent_upper_bound hui hvi
  rw [hsub] at hb
  exact hb

/-! ### 3. Global Maximizers of `f_{ε₀}` and Counterexample -/

private lemma occa21EpsObj_neg {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    occa21EpsObj A D α ε₀ (-P) = occa21EpsObj A D α ε₀ P := by
  rw [occa21EpsObj_def, occa21EpsObj_def]
  have hD : ((-P)ᵀ * D).trace ^ 2 = (Pᵀ * D).trace ^ 2 := by
    simp [transpose_neg]
  have hA : ((-P)ᵀ * A * (-P)).trace = (Pᵀ * A * P).trace := by
    simp [transpose_neg]
  have hr : ∀ i : Fin n, ((-P)ᵀ * rankOneBasis n i * (-P)).trace =
      (Pᵀ * rankOneBasis n i * P).trace := fun i ↦ by
    simp [transpose_neg]
  simp_rw [hD, hA, hr]

private lemma nepvMatrixPerturbed_neg {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    nepvMatrixPerturbed A D α ε₀ (-P) = nepvMatrixPerturbed A D α ε₀ P := by
  rw [nepvMatrixPerturbed_def, nepvMatrixPerturbed_def]
  have hh : optimalScaling A D (-P) = -optimalScaling A D P := by
    rw [optimalScaling_def, optimalScaling_def]
    simp [transpose_neg, neg_div]
  have hr : ∀ i : Fin n, ((-P)ᵀ * rankOneBasis n i * (-P)).trace =
      (Pᵀ * rankOneBasis n i * P).trace := fun i ↦ by
    simp [transpose_neg]
  simp_rw [hh, hr]
  congr 1
  ext r c
  simp [transpose_neg]
  ring

private lemma neg_mem_stiefelMatrixSet {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    -P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff] at hP ⊢
  simp [transpose_neg, hP]

/-- For every global maximizer `P_* ∈ 𝕆^{n × k}` of `f_{ε₀}` and any orthogonal polar factor `Q`
of `P_*ᵀ * D`, the rotated point `P_* * Q` lies in `ℙ` and is also a global maximizer of
`f_{ε₀}` on `𝕆^{n × k}`. -/
theorem maximizer_occa21EpsObj_mul_polarFactor_mem_psdCrossSet {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ}
    {P_star : Matrix (Fin n) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank)
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hmax : ∀ P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k),
      occa21EpsObj A D α ε₀ P ≤ occa21EpsObj A D α ε₀ P_star)
    (hQ : IsOrthogonalPolarFactor (P_starᵀ * D) Q) :
    P_star * Q ∈ psdCrossSet D ∧
      ∀ P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k),
        occa21EpsObj A D α ε₀ P ≤ occa21EpsObj A D α ε₀ (P_star * Q) := by
  have hmem : P_star * Q ∈ psdCrossSet D := mul_polarFactor_mem_psdCrossSet hP_star hQ
  refine ⟨hmem, fun P hP ↦ (hmax P hP).trans ?_⟩
  rw [isOrthogonalPolarFactor_iff] at hQ
  have ha_pos : 0 < (P_starᵀ * A * P_star).trace :=
    trace_transpose_mul_posSemidef_pos_of_rank_gt hA hP_star hk (by simpa using hrank)
  have ha_eq : ((P_star * Q)ᵀ * A * (P_star * Q)).trace = (P_starᵀ * A * P_star).trace :=
    trace_conj_orth_eq A P_star hQ.1
  have hr_eq : ∀ i : Fin n, ((P_star * Q)ᵀ * rankOneBasis n i * (P_star * Q)).trace =
      (P_starᵀ * rankOneBasis n i * P_star).trace := fun i ↦
    trace_conj_orth_eq (rankOneBasis n i) P_star hQ.1
  have hb_abs : |(P_starᵀ * D).trace| ≤ ((P_star * Q)ᵀ * D).trace := by
    have h1_op : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 :=
      l2_opNorm_le_one_of_orth (by simp)
    have h1 : |((P_starᵀ * D) * (1 : Matrix (Fin k) (Fin k) ℝ)).trace| ≤
        (P_starᵀ * D).nuclearNorm :=
      abs_trace_mul_le_nuclearNorm_of_opNorm_le_one h1_op
    rw [Matrix.mul_one] at h1
    have h2 : ((P_star * Q)ᵀ * D).trace = (P_starᵀ * D).nuclearNorm := by
      rw [transpose_mul, Matrix.mul_assoc]
      exact hQ.2.2
    linarith
  have hsq : (P_starᵀ * D).trace ^ 2 ≤ ((P_star * Q)ᵀ * D).trace ^ 2 := by
    have hsq' : |(P_starᵀ * D).trace| ^ 2 ≤ ((P_star * Q)ᵀ * D).trace ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
    simpa [sq_abs] using hsq'
  rw [occa21EpsObj_def, occa21EpsObj_def, ha_eq]
  simp_rw [hr_eq]
  have hdiv : (P_starᵀ * D).trace ^ 2 / (P_starᵀ * A * P_star).trace ≤
      ((P_star * Q)ᵀ * D).trace ^ 2 / (P_starᵀ * A * P_star).trace :=
    div_le_div_of_nonneg_right hsq ha_pos.le
  linarith

/-- If a global maximizer `P_* ∈ 𝕆^{n × k}` of `f_{ε₀}` satisfies `0 ≤ tr(P_*ᵀ D)`, then
`P_* ∈ ℙ` (`P_*ᵀ D ⪰ 0`). -/
theorem maximizer_occa21EpsObj_mem_psdCrossSet_of_trace_nonneg {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ}
    {P_star : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank)
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hmax : ∀ P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k),
      occa21EpsObj A D α ε₀ P ≤ occa21EpsObj A D α ε₀ P_star)
    (htr : 0 ≤ (P_starᵀ * D).trace) :
    P_star ∈ psdCrossSet D := by
  rw [mem_psdCrossSet_iff]
  refine ⟨hP_star, ?_⟩
  by_contra hnot_psd
  obtain ⟨Q, hQ⟩ := exists_orthogonalPolarFactor (P_starᵀ * D)
  have hPtilde_stiefel : P_star * Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
    (mem_psdCrossSet_iff.mp (mul_polarFactor_mem_psdCrossSet hP_star hQ)).1
  rw [isOrthogonalPolarFactor_iff] at hQ
  have ha_pos : 0 < (P_starᵀ * A * P_star).trace :=
    trace_transpose_mul_posSemidef_pos_of_rank_gt hA hP_star hk (by simpa using hrank)
  have ha_eq : ((P_star * Q)ᵀ * A * (P_star * Q)).trace = (P_starᵀ * A * P_star).trace :=
    trace_conj_orth_eq A P_star hQ.1
  have hr_eq : ∀ i : Fin n, ((P_star * Q)ᵀ * rankOneBasis n i * (P_star * Q)).trace =
      (P_starᵀ * rankOneBasis n i * P_star).trace := fun i ↦
    trace_conj_orth_eq (rankOneBasis n i) P_star hQ.1
  have hb_lt : (P_starᵀ * D).trace < ((P_star * Q)ᵀ * D).trace := by
    have h1 := trace_lt_nuclearNorm_of_not_posSemidef hnot_psd
    have h2 : ((P_star * Q)ᵀ * D).trace = (P_starᵀ * D).nuclearNorm := by
      rw [transpose_mul, Matrix.mul_assoc]
      exact hQ.2.2
    linarith
  have hsq_lt : (P_starᵀ * D).trace ^ 2 < ((P_star * Q)ᵀ * D).trace ^ 2 :=
    pow_lt_pow_left₀ hb_lt htr (by norm_num)
  have hobj_lt : occa21EpsObj A D α ε₀ P_star < occa21EpsObj A D α ε₀ (P_star * Q) := by
    rw [occa21EpsObj_def, occa21EpsObj_def, ha_eq]
    simp_rw [hr_eq]
    have hdiv : (P_starᵀ * D).trace ^ 2 / (P_starᵀ * A * P_star).trace <
        ((P_star * Q)ᵀ * D).trace ^ 2 / (P_starᵀ * A * P_star).trace :=
      div_lt_div_of_pos_right hsq_lt ha_pos
    linarith
  exact not_lt_of_ge (hmax (P_star * Q) hPtilde_stiefel) hobj_lt

private lemma maximizer_occa21EpsObj_nepv_and_eig_of_psdCrossSet {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ}
    {P_star : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank) (hα : 0 ≤ α) (hε : ε₀ ≠ 0)
    (hP_star_psd : P_star ∈ psdCrossSet D)
    (hmax : ∀ P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k),
      occa21EpsObj A D α ε₀ P ≤ occa21EpsObj A D α ε₀ P_star) :
    IsNEPvSolutionEps A D α ε₀ P_star ∧
      ∀ (hΩ : (P_starᵀ * nepvMatrixPerturbed A D α ε₀ P_star * P_star).IsHermitian)
        (j : Fin k),
        hΩ.eigenvalues₀ ⟨j, by simp⟩ =
          (nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ P_star).eigenvalues₀
            ⟨j, by
              have hj := j.2
              have hkn := (mem_stiefelMatrixSet_iff.mp
                (mem_psdCrossSet_iff.mp hP_star_psd).1).le_of_fin
              simp; omega⟩ := by
  have hP_star : P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
    (mem_psdCrossSet_iff.mp hP_star_psd).1
  have hkn : k ≤ n := (mem_stiefelMatrixSet_iff.mp hP_star).le_of_fin
  have hkn_card : k ≤ Fintype.card (Fin n) := by simpa using hkn
  let H_star := nepvMatrixPerturbed A D α ε₀ P_star
  have hH_herm : H_star.IsHermitian :=
    nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ P_star
  have hH_max : ∀ Phat ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k),
      (Phatᵀ * H_star * Phat).trace ≤ (P_starᵀ * H_star * P_star).trace := by
    intro Phat hPhat
    obtain ⟨Q, hQ⟩ := exists_orthogonalPolarFactor (Phatᵀ * D)
    set η : ℝ := (Phatᵀ * H_star * Phat).trace - (P_starᵀ * H_star * P_star).trace
    have hgain : (Phatᵀ * nepvMatrixPerturbed A D α ε₀ P_star * Phat).trace ≥
        (P_starᵀ * nepvMatrixPerturbed A D α ε₀ P_star * P_star).trace + η := by
      change (Phatᵀ * H_star * Phat).trace ≥ (P_starᵀ * H_star * P_star).trace + η
      linarith
    obtain ⟨hmem_tilde, hasc⟩ :=
      occa21EpsObj_ascent_of_nepv_gain hA hk hrank hα hε hP_star_psd hPhat hQ hgain
    have hle := hmax (Phat * Q) (mem_psdCrossSet_iff.mp hmem_tilde).1
    linarith
  obtain ⟨P₀, hP₀_mem, hP₀_tr⟩ :=
    hH_herm.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀ hkn_card
  have htr_eq : (P_starᵀ * H_star * P_star).trace =
      ∑ j : Fin k, hH_herm.eigenvalues₀ (Fin.castLE hkn_card j) := by
    refine le_antisymm (hH_herm.trace_transpose_mul_le_sum_eigenvalues₀ hkn_card hP_star) ?_
    rw [← hP₀_tr]
    exact hH_max P₀ hP₀_mem
  have heq := hH_herm.mul_eq_mul_transpose_mul_of_trace_eq hkn_card hP_star htr_eq
  have heig_iff := (hH_herm.trace_transpose_mul_eq_sum_eigenvalues₀_iff hkn_card hP_star).mp htr_eq
  refine ⟨?_, ?_⟩
  · rw [isNEPvSolutionEps_iff]
    refine ⟨hP_star, P_starᵀ * H_star * P_star, ?_, heq⟩
    exact (hH_herm.transpose_mul_mul P_star).isSymm
  · intro hΩ j
    have hirr : hΩ = hH_herm.transpose_mul_mul P_star := Subsingleton.elim _ _
    subst hirr
    exact heig_iff.2 j

/-- **Theorem 3.5(b) (`thm:main-NEPv-cvx-eps`)**: every global maximizer `P_* ∈ 𝕆^{n × k}` of
`f_{ε₀}` solves the perturbed NEPv `H_{ε₀}(P_*) P_* = P_* Ω_*` (`Ω_* = P_*ᵀ H_{ε₀}(P_*) P_*`),
and the eigenvalues of `Ω_*` equal the `k` largest eigenvalues of `H_{ε₀}(P_*)`. -/
theorem maximizer_occa21EpsObj_nepv_and_eig {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ}
    {P_star : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank) (hα : 0 ≤ α) (hε : ε₀ ≠ 0)
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hmax : ∀ P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k),
      occa21EpsObj A D α ε₀ P ≤ occa21EpsObj A D α ε₀ P_star) :
    IsNEPvSolutionEps A D α ε₀ P_star ∧
      ∀ (hΩ : (P_starᵀ * nepvMatrixPerturbed A D α ε₀ P_star * P_star).IsHermitian)
        (j : Fin k),
        hΩ.eigenvalues₀ ⟨j, by simp⟩ =
          (nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ P_star).eigenvalues₀
            ⟨j, by
              have hj := j.2
              have hkn := (mem_stiefelMatrixSet_iff.mp hP_star).le_of_fin
              simp; omega⟩ := by
  have hkn : k ≤ n := (mem_stiefelMatrixSet_iff.mp hP_star).le_of_fin
  by_cases htr : 0 ≤ (P_starᵀ * D).trace
  · have hP_psd :=
      maximizer_occa21EpsObj_mem_psdCrossSet_of_trace_nonneg hA hk hrank hP_star hmax htr
    exact maximizer_occa21EpsObj_nepv_and_eig_of_psdCrossSet hA hk hrank hα hε hP_psd hmax
  · push Not at htr
    have hneg_stiefel : -P_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
      neg_mem_stiefelMatrixSet hP_star
    have hneg_max : ∀ P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k),
        occa21EpsObj A D α ε₀ P ≤ occa21EpsObj A D α ε₀ (-P_star) := fun P hP ↦ by
      rw [occa21EpsObj_neg]
      exact hmax P hP
    have hneg_tr : 0 ≤ ((-P_star)ᵀ * D).trace := by
      simp only [transpose_neg, Matrix.neg_mul, trace_neg]
      linarith
    have hneg_psd := maximizer_occa21EpsObj_mem_psdCrossSet_of_trace_nonneg
      hA hk hrank hneg_stiefel hneg_max hneg_tr
    obtain ⟨hnepv_neg, heig_neg⟩ :=
      maximizer_occa21EpsObj_nepv_and_eig_of_psdCrossSet hA hk hrank hα hε hneg_psd hneg_max
    have hH_neg : nepvMatrixPerturbed A D α ε₀ (-P_star) =
        nepvMatrixPerturbed A D α ε₀ P_star :=
      nepvMatrixPerturbed_neg A D α ε₀ P_star
    have hΩ_neg : (-P_star)ᵀ * nepvMatrixPerturbed A D α ε₀ (-P_star) * (-P_star) =
        P_starᵀ * nepvMatrixPerturbed A D α ε₀ P_star * P_star := by
      rw [hH_neg]
      simp [transpose_neg]
    refine ⟨?_, ?_⟩
    · rw [isNEPvSolutionEps_iff] at hnepv_neg ⊢
      obtain ⟨_, Ω, hΩ_symm, hmul⟩ := hnepv_neg
      rw [hH_neg] at hmul
      have hmul' : -(nepvMatrixPerturbed A D α ε₀ P_star * P_star) = -(P_star * Ω) := by
        simpa [Matrix.mul_neg, Matrix.neg_mul] using hmul
      exact ⟨hP_star, Ω, hΩ_symm, neg_inj.mp hmul'⟩
    · intro hΩ j
      have hΩ' : ((-P_star)ᵀ * nepvMatrixPerturbed A D α ε₀ (-P_star) * (-P_star)).IsHermitian := by
        rw [hΩ_neg]; exact hΩ
      have hj := heig_neg hΩ' j
      have hcongr1 : hΩ'.eigenvalues₀ ⟨j, by simp⟩ = hΩ.eigenvalues₀ ⟨j, by simp⟩ := by
        have hfun : ∀ {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ}
            (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian), M₁ = M₂ →
            h₁.eigenvalues₀ = h₂.eigenvalues₀ := by
          rintro _ _ h₁ h₂ rfl; rfl
        exact congrFun (hfun hΩ' hΩ hΩ_neg) ⟨j, by simp⟩
      have hcongr2 :
          (nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ (-P_star)).eigenvalues₀
            ⟨j, by have := j.2; simp; omega⟩ =
          (nepvMatrixPerturbed_isHermitian hA.isHermitian D α ε₀ P_star).eigenvalues₀
            ⟨j, by have := j.2; simp; omega⟩ := by
        have hfun : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
            (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian), M₁ = M₂ →
            h₁.eigenvalues₀ = h₂.eigenvalues₀ := by
          rintro _ _ h₁ h₂ rfl; rfl
        exact congrFun (hfun _ _ hH_neg) ⟨j, by have := j.2; simp; omega⟩
      linarith

/-- **Counterexample to the unconditional `P_* ∈ ℙ` claim in Theorem 3.5(b)**: for
`n = k = 1`, `A = 1`, `D = 1`, `α = 1`, and `ε₀ = 1`, the matrix `P_* = -1 ∈ 𝕆^{1 × 1}`
is a global maximizer of `f_{ε₀}` on `𝕆^{1 × 1}` (since `f_{ε₀}(P) = 1 - √2` identically on
`𝕆^{1 × 1}`), yet `P_*ᵀ D = -1 ⋡ 0`, so `P_* ∉ ℙ`. -/
theorem maximizer_occa21EpsObj_not_mem_psdCrossSet_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P_star : Matrix (Fin 1) (Fin 1) ℝ := -1
    A.PosSemidef ∧ 0 < (1 : ℕ) ∧ 1 - 1 < A.rank ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≠ 0 ∧
      P_star ∈ Matrix.stiefelMatrixSet (Fin 1) (Fin 1) ∧
      (∀ P ∈ Matrix.stiefelMatrixSet (Fin 1) (Fin 1),
        occa21EpsObj A D 1 1 P ≤ occa21EpsObj A D 1 1 P_star) ∧
      P_star ∉ psdCrossSet D := by
  intro A D P_star
  have hP_star_stiefel : P_star ∈ Matrix.stiefelMatrixSet (Fin 1) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [P_star, Matrix.mul_apply]
  have hobj_const : ∀ P ∈ Matrix.stiefelMatrixSet (Fin 1) (Fin 1),
      occa21EpsObj A D 1 1 P = 1 - Real.sqrt 2 := by
    intro P hP
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff] at hP
    have hP00 : P 0 0 ^ 2 = 1 := by
      have h := congrFun (congrFun hP 0) 0
      simpa [Matrix.mul_apply, sq] using h
    rw [occa21EpsObj_def]
    have htrD : (Pᵀ * D).trace ^ 2 = 1 := by
      simpa [D, trace] using hP00
    have htrA : (Pᵀ * A * P).trace = 1 := by
      simpa [A, trace, Matrix.mul_apply, sq] using hP00
    have htrE : ∑ i : Fin 1, Real.sqrt ((Pᵀ * rankOneBasis 1 i * P).trace + 1 ^ 2) =
        Real.sqrt 2 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      rw [trace_transpose_rankOneBasis_mul_self]
      simp [hP00]
      norm_num
    rw [htrD, htrA, htrE]
    ring
  refine ⟨PosSemidef.one, zero_lt_one, ?_, zero_le_one, one_ne_zero, hP_star_stiefel, ?_, ?_⟩
  · simp [A, Matrix.rank_one]
  · intro P hP
    rw [hobj_const P hP, hobj_const P_star hP_star_stiefel]
  · rw [mem_psdCrossSet_iff, not_and]
    intro _ hpsd
    have hquad := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    simp [P_star, D, dotProduct, mulVec] at hquad
    linarith

end Papers.arxiv_2502_18633

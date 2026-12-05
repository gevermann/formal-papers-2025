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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2502_18633.SCFAlgorithm

/-!
# LOCG Subspace Reduction and Accelerated NEPv Iteration (Section 3.3 & Algorithm 2)

Formalization of Section 3.3 of Wang, Zhang, and Li, *An NEPv Approach for Feature Selection via
Orthogonal OCCA with the `(2,1)`-norm Regularization* (`arXiv:2502.18633`):

1. **Orthonormal subspace basis and warm-start structure (`eq:W-compute`, Remark 3.1(ii))**:
   existence of an orthonormal extension `W ∈ 𝕆^{n × m}` (`k ≤ m ≤ n`) keeping `P ∈ 𝕆^{n × k}` as
   its first `k` columns, and the identity `W * [I_k; 0] = P`.
2. **Exact subspace reduction identities (`eq:LOCGsub`–`eq:NEPv-LOCG`)**: exact identities for
   `f̃_{ε₀}(Z) = f_{ε₀}(W Z)`, `ℋ̃_{ε₀}(Z) = Wᵀ ℋ_{ε₀}(W Z)`, and
   `H̃_{ε₀}(Z) = Wᵀ H_{ε₀}(W Z) W`, reduced NEPv–gradient identity, reduced KKT–NEPv
   eligibility equivalence, and reduced monotonic ascent.
3. **LOCG-accelerated NEPv iteration (Algorithm 2 & Remark 3.1(iii)–(iv))**: preservation of `ℙ`,
   monotonic ascent of `f_{ε₀}` along `locgSeq`, matrix-product reuse identities
   `A (W Z) = (A W) Z` and `(W Z)ᵀ A (W Z) = Zᵀ (Wᵀ A W) Z`, and strict positivity of the
   adaptive inner tolerance `(1 / 8) * ε_{KKT}(P)` away from KKT points.

## Main declarations

- **Subspace basis & warm start**: `firstColsEye`, `firstColsEye_mem_stiefel`,
  `mul_firstColsEye_eq_of_first_cols_eq`, `stiefel_mul_mem_stiefel`,
  `exists_stiefel_extension_of_stiefel`.
- **Reduced subspace theory**: `reducedOcca21EpsObj_eq`, `reducedGradEps_eq`,
  `reducedNepvMatrixEps_eq`, `reducedNepvMatrixEps_isHermitian`,
  `reducedNepvMatrixEps_mul_sub_reducedGradEps`, `reduced_eligibility_iff`,
  `reducedOcca21EpsObj_ascent_of_nepv_gain`.
- **Algorithm 2 & Remark 3.1**: `reducedScfStep`, `reducedScfSeq`, `reducedScfSeq_mem_psdCrossSet`,
  `locgStep`, `locgStep_mem_psdCrossSet`, `occa21EpsObj_locgStep_ge`, `locgSeq`,
  `locgSeq_mem_psdCrossSet`, `locgSeq_monotone`, `locg_matrix_product_reuse`,
  `inner_tol_pos_of_not_isKKTPointEps`.

## Source correspondence

- `OLSRL21V2.tex` (`arXiv:2502.18633`), Section 3.3:
  Equations `(3.17)`–`(3.24)` (`\label{eq:LOCG}`, `\label{eq:R(P)}`, `\label{eq:W-compute}`,
  `\label{eq:LOCGsub}`, `\label{eq:KKT-LOCG}`, `\label{eq:NEPv-LOCG}`), Algorithm 2
  (`\label{alg:NEPvLOCG}`), and Remark 3.1 (`\label{rk:SCF4npd+LOCG}`).
-/

public section

namespace Papers.arxiv_2502_18633

open Matrix

/-! ### 1. Subspace Basis Extension and Warm-Start Identity -/

/-- The `m × k` matrix `[I_k; 0]` consisting of the first `k` columns of `I_m` (Line 5 of
Algorithm 2, `alg:NEPvLOCG`). -/
def firstColsEye (m k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

theorem firstColsEye_def (m k : ℕ) :
    firstColsEye m k =
      Matrix.of fun (i : Fin m) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  unfold firstColsEye; rfl

@[simp]
theorem firstColsEye_apply (m k : ℕ) (i : Fin m) (j : Fin k) :
    firstColsEye m k i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  unfold firstColsEye; rfl

/-- For `k ≤ m`, `firstColsEye m k` belongs to the Stiefel manifold `𝕆^{m × k}`. -/
theorem firstColsEye_mem_stiefel {m k : ℕ} (hkm : k ≤ m) :
    firstColsEye m k ∈ Matrix.stiefelMatrixSet (Fin m) (Fin k) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, firstColsEye_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨a, Nat.lt_of_lt_of_le a.2 hkm⟩]
  · simp [Fin.ext_iff]
  · intro r _ hr
    have hne : (r : ℕ) ≠ (a : ℕ) := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Remark 3.1(ii): if the first `k` columns of `W ∈ ℝ^{n × m}` equal `P ∈ ℝ^{n × k}`, then
`W * firstColsEye m k = P`. -/
theorem mul_firstColsEye_eq_of_first_cols_eq {n m k : ℕ} (hkm : k ≤ m)
    {W : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hfirst : ∀ (i : Fin n) (j : Fin k), W i ⟨j, Nat.lt_of_lt_of_le j.2 hkm⟩ = P i j) :
    W * firstColsEye m k = P := by
  ext i j
  simp only [Matrix.mul_apply, firstColsEye_apply]
  rw [Finset.sum_eq_single ⟨j, Nat.lt_of_lt_of_le j.2 hkm⟩]
  · simp [hfirst i j]
  · intro r _ hr
    have hne : (r : ℕ) ≠ (j : ℕ) := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If `W ∈ 𝕆^{n × m}` and `Z ∈ 𝕆^{m × k}`, then `W * Z ∈ 𝕆^{n × k}` (`eq:LOCGsub:Y`). -/
theorem stiefel_mul_mem_stiefel {n m k : ℕ} {W : Matrix (Fin n) (Fin m) ℝ}
    {Z : Matrix (Fin m) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m))
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin m) (Fin k)) :
    W * Z ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff] at hW hZ ⊢
  calc (W * Z)ᵀ * (W * Z)
      = Zᵀ * (Wᵀ * W) * Z := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Zᵀ * Z := by rw [hW, Matrix.mul_one]
    _ = 1 := hZ

/-- Existence of an orthonormal subspace basis `W ∈ 𝕆^{n × m}` (`k ≤ m ≤ n`) whose first `k`
columns agree with `P ∈ 𝕆^{n × k}` (`eq:W-compute`, Remark 3.1(ii)). -/
theorem exists_stiefel_extension_of_stiefel {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    ∃ W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m),
      ∀ (i : Fin n) (j : Fin k), W i ⟨j, Nat.lt_of_lt_of_le j.2 hkm⟩ = P i j := by
  have hkn : k ≤ n := hkm.trans hmn
  have hP_orth : P.IsOrthonormalCols := mem_stiefelMatrixSet_iff.mp hP
  obtain ⟨P_perp, hP_perp_orth, hPt_perp, _⟩ := Matrix.exists_isOrthonormalCols_compl hP_orth
  have hPP : Pᵀ * P = 1 := isOrthonormalCols_iff.mp hP_orth
  have hPperpPperp : P_perpᵀ * P_perp = 1 := isOrthonormalCols_iff.mp hP_perp_orth
  have hPerpPt : P_perpᵀ * P = 0 := by
    calc P_perpᵀ * P = (Pᵀ * P_perp)ᵀ := by rw [transpose_mul, transpose_transpose]
      _ = (0 : Matrix (Fin k) (Fin (n - k)) ℝ)ᵀ := by rw [hPt_perp]
      _ = 0 := transpose_zero
  let W : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun (i : Fin n) (c : Fin m) ↦
      if hc : (c : ℕ) < k then P i ⟨c, hc⟩
      else P_perp i ⟨(c : ℕ) - k, by omega⟩
  refine ⟨W, ?_, fun i j ↦ ?_⟩
  · rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b
    simp only [Matrix.mul_apply, transpose_apply, W, of_apply, Matrix.one_apply]
    by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k
    · simp only [ha, hb, ↓reduceDIte]
      have hcol := congrFun (congrFun hPP ⟨a, ha⟩) ⟨b, hb⟩
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hcol
    · simp only [ha, hb, ↓reduceDIte]
      have hcol := congrFun (congrFun hPt_perp ⟨a, ha⟩) ⟨(b : ℕ) - k, by omega⟩
      have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      simpa [Matrix.mul_apply, hne] using hcol
    · simp only [ha, hb, ↓reduceDIte]
      have hcol := congrFun (congrFun hPerpPt ⟨(a : ℕ) - k, by omega⟩) ⟨b, hb⟩
      have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      simpa [Matrix.mul_apply, hne] using hcol
    · simp only [ha, hb, ↓reduceDIte]
      have hcol := congrFun (congrFun hPperpPperp ⟨(a : ℕ) - k, by omega⟩)
        ⟨(b : ℕ) - k, by omega⟩
      have hidx : (⟨(a : ℕ) - k, by omega⟩ : Fin (n - k)) = ⟨(b : ℕ) - k, by omega⟩ ↔ a = b := by
        simp only [Fin.ext_iff]
        omega
      simpa [Matrix.mul_apply, Matrix.one_apply, hidx] using hcol
  · simp [W, j.2]

/-! ### 2. Exact Subspace Reduction Identities -/

/-- Exact subspace objective identity `f̃_{ε₀}(Z) = f_{ε₀}(W Z)` (`eq:LOCGsub-2`). -/
theorem reducedOcca21EpsObj_eq {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) :
    reducedOcca21EpsObj A D W α ε₀ Z = occa21EpsObj A D α ε₀ (W * Z) := by
  rw [reducedOcca21EpsObj_def, occa21EpsObj_def]
  dsimp only
  simp only [transpose_mul, Matrix.mul_assoc]

/-- Exact reduced Euclidean gradient identity `ℋ̃_{ε₀}(Z) = Wᵀ ℋ_{ε₀}(W Z)` (`eq:KKT-LOCG-2`). -/
theorem reducedGradEps_eq {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) :
    reducedGradEps A D W α ε₀ Z = Wᵀ * gradPerturbed A D α ε₀ (W * Z) := by
  rw [reducedGradEps_def, gradPerturbed_def, optimalScaling_def]
  dsimp only
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum]

/-- Exact reduced symmetric NEPv operator identity `H̃_{ε₀}(Z) = Wᵀ H_{ε₀}(W Z) W`
(`eq:NEPv-LOCG-2`) for `W ∈ 𝕆^{n × m}`. -/
theorem reducedNepvMatrixEps_eq {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m))
    (α ε₀ : ℝ) (Z : Matrix (Fin m) (Fin k) ℝ) :
    reducedNepvMatrixEps A D W α ε₀ Z = Wᵀ * nepvMatrixPerturbed A D α ε₀ (W * Z) * W := by
  have hWW : Wᵀ * W = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hW)
  rw [reducedNepvMatrixEps_def, nepvMatrixPerturbed_def, optimalScaling_def]
  dsimp only
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  have h1 : Wᵀ * (D * (Zᵀ * (Wᵀ * W))) = Wᵀ * (D * Zᵀ) := by
    rw [hWW, Matrix.mul_one]
  have h2 : Wᵀ * (W * (Z * (Dᵀ * W))) = Z * (Dᵀ * W) := by
    rw [← Matrix.mul_assoc Wᵀ W, hWW, Matrix.one_mul]
  rw [h1, h2]

/-- The reduced NEPv operator `H̃_{ε₀}(Z) ∈ ℝ^{m × m}` is Hermitian whenever `A` is Hermitian and
`W ∈ 𝕆^{n × m}`. -/
theorem reducedNepvMatrixEps_isHermitian {n m k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (D : Matrix (Fin n) (Fin k) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m))
    (α ε₀ : ℝ) (Z : Matrix (Fin m) (Fin k) ℝ) :
    (reducedNepvMatrixEps A D W α ε₀ Z).IsHermitian := by
  rw [reducedNepvMatrixEps_eq A D hW, IsHermitian, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hH_t : (nepvMatrixPerturbed A D α ε₀ (W * Z))ᵀ =
      nepvMatrixPerturbed A D α ε₀ (W * Z) := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      nepvMatrixPerturbed_isHermitian hA D α ε₀ (W * Z)
  rw [hH_t]

/-- Fundamental reduced NEPv–gradient identity `H̃_{ε₀}(Z) Z - ℋ̃_{ε₀}(Z) = Z [2 h̃(Z) D̃ᵀ Z]` for
`W ∈ 𝕆^{n × m}` and `Z ∈ 𝕆^{m × k}`. -/
theorem reducedNepvMatrixEps_mul_sub_reducedGradEps {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m))
    (α ε₀ : ℝ) {Z : Matrix (Fin m) (Fin k) ℝ}
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin m) (Fin k)) :
    reducedNepvMatrixEps A D W α ε₀ Z * Z - reducedGradEps A D W α ε₀ Z =
      Z * ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
  have hWW : Wᵀ * W = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hW)
  have hWZ := stiefel_mul_mem_stiefel hW hZ
  have hid := nepvMatrixPerturbed_mul_sub_gradPerturbed A D α ε₀ hWZ
  have hh_eq : optimalScaling A D (W * Z) = optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z := by
    rw [optimalScaling_def, optimalScaling_def]
    simp only [transpose_mul, Matrix.mul_assoc]
  calc reducedNepvMatrixEps A D W α ε₀ Z * Z - reducedGradEps A D W α ε₀ Z
      = Wᵀ * (nepvMatrixPerturbed A D α ε₀ (W * Z) * (W * Z) -
          gradPerturbed A D α ε₀ (W * Z)) := by
        rw [reducedNepvMatrixEps_eq A D hW, reducedGradEps_eq, Matrix.mul_sub, Matrix.mul_assoc,
          Matrix.mul_assoc]
    _ = Wᵀ * ((W * Z) * ((2 * optimalScaling A D (W * Z)) • (Dᵀ * (W * Z)))) := by rw [hid]
    _ = ((Wᵀ * W) * Z) * ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
        rw [hh_eq]
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_smul]
    _ = Z * ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
        rw [hWW, Matrix.one_mul]

/-- Reduced NEPv–KKT eligibility equivalence on the LOCG subspace (`eq:KKT-LOCG`, `eq:NEPv-LOCG`)
when `A` is symmetric, `W ∈ 𝕆^{n × m}`, and `h̃(Z) ≠ 0`. -/
theorem reduced_eligibility_iff {n m k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (D : Matrix (Fin n) (Fin k) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m)) (α ε₀ : ℝ)
    {Z : Matrix (Fin m) (Fin k) ℝ}
    (hh : optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z ≠ 0) :
    (Z ∈ Matrix.stiefelMatrixSet (Fin m) (Fin k) ∧
        ∃ Λ : Matrix (Fin k) (Fin k) ℝ, Λ.IsSymm ∧ reducedGradEps A D W α ε₀ Z = Z * Λ) ↔
      (Z ∈ Matrix.stiefelMatrixSet (Fin m) (Fin k) ∧
        ∃ Ω : Matrix (Fin k) (Fin k) ℝ, Ω.IsSymm ∧
          reducedNepvMatrixEps A D W α ε₀ Z * Z = Z * Ω) ∧
      ((Wᵀ * D)ᵀ * Z).IsSymm := by
  have hA_herm : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  have hH_symm : (reducedNepvMatrixEps A D W α ε₀ Z).IsSymm :=
    (reducedNepvMatrixEps_isHermitian hA_herm D hW α ε₀ Z).isSymm
  refine ⟨?_, ?_⟩
  · rintro ⟨hZ, Λ, hΛ_symm, hgrad⟩
    have hZZ : Zᵀ * Z = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hZ)
    have hid := reducedNepvMatrixEps_mul_sub_reducedGradEps A D hW α ε₀ hZ
    let Ω : Matrix (Fin k) (Fin k) ℝ :=
      Λ + (2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)
    have hHZ : reducedNepvMatrixEps A D W α ε₀ Z * Z = Z * Ω := by
      calc reducedNepvMatrixEps A D W α ε₀ Z * Z
          = reducedGradEps A D W α ε₀ Z +
              Z * ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
            rw [← hid]; abel
        _ = Z * Λ +
              Z * ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
            rw [hgrad]
        _ = Z * Ω := by rw [← Matrix.mul_add]
    have hΩ_eq : Ω = Zᵀ * (reducedNepvMatrixEps A D W α ε₀ Z * Z) := by
      calc Ω = 1 * Ω := (Matrix.one_mul Ω).symm
        _ = (Zᵀ * Z) * Ω := by rw [hZZ]
        _ = Zᵀ * (Z * Ω) := Matrix.mul_assoc Zᵀ Z Ω
        _ = Zᵀ * (reducedNepvMatrixEps A D W α ε₀ Z * Z) := by rw [hHZ]
    have hΩ_symm : Ω.IsSymm := by
      rw [Matrix.IsSymm, hΩ_eq, transpose_mul, transpose_mul, transpose_transpose, hH_symm.eq,
        Matrix.mul_assoc]
    have hscaled_symm :
        ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)).IsSymm := by
      have hdiff :
          (2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z) = Ω - Λ := by
        dsimp only [Ω]; abel
      rw [Matrix.IsSymm, hdiff, transpose_sub, hΩ_symm.eq, hΛ_symm.eq]
    have h2h_ne : 2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z ≠ 0 :=
      mul_ne_zero two_ne_zero hh
    have hDtZ_symm : ((Wᵀ * D)ᵀ * Z).IsSymm := by
      rw [Matrix.IsSymm]
      have ht := hscaled_symm.eq
      rw [transpose_smul] at ht
      calc ((Wᵀ * D)ᵀ * Z)ᵀ
          = (2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z)⁻¹ •
              ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)ᵀ) := by
            rw [smul_smul, inv_mul_cancel₀ h2h_ne, one_smul]
        _ = (2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z)⁻¹ •
              ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
            rw [ht]
        _ = (Wᵀ * D)ᵀ * Z := by rw [smul_smul, inv_mul_cancel₀ h2h_ne, one_smul]
    exact ⟨⟨hZ, Ω, hΩ_symm, hHZ⟩, hDtZ_symm⟩
  · rintro ⟨⟨hZ, Ω, hΩ_symm, hHZ⟩, hDtZ_symm⟩
    have hid := reducedNepvMatrixEps_mul_sub_reducedGradEps A D hW α ε₀ hZ
    refine ⟨hZ, Ω - (2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z), ?_, ?_⟩
    · rw [Matrix.IsSymm, transpose_sub, transpose_smul, hΩ_symm.eq, hDtZ_symm.eq]
    · rw [Matrix.mul_sub]
      calc reducedGradEps A D W α ε₀ Z
          = reducedNepvMatrixEps A D W α ε₀ Z * Z -
              Z * ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
            rw [← hid]; abel
        _ = Z * Ω -
              Z * ((2 * optimalScaling (Wᵀ * A * W) (Wᵀ * D) Z) • ((Wᵀ * D)ᵀ * Z)) := by
            rw [hHZ]

/-- Reduced monotonicity theorem on the LOCG subspace: if `Z ∈ 𝕆^{m × k}` satisfies `Zᵀ D̃ ⪰ 0`,
`Zhat ∈ 𝕆^{m × k}` satisfies `tr(Zhatᵀ H̃_{ε₀}(Z) Zhat) ≥ tr(Zᵀ H̃_{ε₀}(Z) Z) + η`, and `Q` is an
orthogonal polar factor of `Zhatᵀ D̃`, then `Ztilde = Zhat * Q` satisfies `Ztildeᵀ D̃ ⪰ 0` and
`f̃_{ε₀}(Ztilde) ≥ f̃_{ε₀}(Z) + η / 2`. -/
theorem reducedOcca21EpsObj_ascent_of_nepv_gain {n m k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hk : 0 < k) (hrank : n - k < A.rank) {α : ℝ} (hα : 0 ≤ α)
    {ε₀ : ℝ} (hε : ε₀ ≠ 0) (D : Matrix (Fin n) (Fin k) ℝ)
    {W : Matrix (Fin n) (Fin m) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m))
    {Z Zhat : Matrix (Fin m) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ} {η : ℝ}
    (hZ : Z ∈ psdCrossSet (Wᵀ * D))
    (hZhat : Zhat ∈ Matrix.stiefelMatrixSet (Fin m) (Fin k))
    (hQ : IsOrthogonalPolarFactor (Zhatᵀ * (Wᵀ * D)) Q)
    (hgain : (Zhatᵀ * reducedNepvMatrixEps A D W α ε₀ Z * Zhat).trace ≥
      (Zᵀ * reducedNepvMatrixEps A D W α ε₀ Z * Z).trace + η) :
    Zhat * Q ∈ psdCrossSet (Wᵀ * D) ∧
      reducedOcca21EpsObj A D W α ε₀ (Zhat * Q) ≥ reducedOcca21EpsObj A D W α ε₀ Z + η / 2 := by
  have hWZ : W * Z ∈ psdCrossSet D := by
    rw [mem_psdCrossSet_iff] at hZ ⊢
    refine ⟨stiefel_mul_mem_stiefel hW hZ.1, ?_⟩
    simpa [transpose_mul, Matrix.mul_assoc] using hZ.2
  have hWZhat : W * Zhat ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
    stiefel_mul_mem_stiefel hW hZhat
  have hQ' : IsOrthogonalPolarFactor ((W * Zhat)ᵀ * D) Q := by
    simpa [transpose_mul, Matrix.mul_assoc] using hQ
  have hgain' : ((W * Zhat)ᵀ * nepvMatrixPerturbed A D α ε₀ (W * Z) * (W * Zhat)).trace ≥
      ((W * Z)ᵀ * nepvMatrixPerturbed A D α ε₀ (W * Z) * (W * Z)).trace + η := by
    rw [reducedNepvMatrixEps_eq A D hW] at hgain
    simpa [transpose_mul, Matrix.mul_assoc] using hgain
  obtain ⟨hmem_P, hasc_P⟩ :=
    occa21EpsObj_ascent_of_nepv_gain hA hk hrank hα hε hWZ hWZhat hQ' hgain'
  refine ⟨?_, ?_⟩
  · rw [mem_psdCrossSet_iff] at hmem_P ⊢
    refine ⟨stiefel_mul_orthogonal_mem hZhat (isOrthogonalPolarFactor_iff.mp hQ).1, ?_⟩
    have hpsd := hmem_P.2
    simpa [transpose_mul, Matrix.mul_assoc] using hpsd
  · rw [reducedOcca21EpsObj_eq, reducedOcca21EpsObj_eq, ← Matrix.mul_assoc]
    exact hasc_P

/-! ### 3. Algorithm 2 (LOCG-Accelerated NEPv) and Remark 3.1 -/

/-- One inner SCF step on the LOCG subspace using `H̃_{ε₀}(Z)` (`eq:NEPv-LOCG-2`). -/
noncomputable def reducedScfStep {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m)) (α ε₀ : ℝ) (hkm : k ≤ m)
    (Z : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  let hH := reducedNepvMatrixEps_isHermitian hA D hW α ε₀ Z
  let Zhat := Classical.choose (exists_topKEigenspaceBasis hH hkm)
  let Q := Classical.choose (exists_orthogonalPolarFactor (Zhatᵀ * (Wᵀ * D)))
  Zhat * Q

/-- Inner SCF sequence on the LOCG subspace initialized at `Z⁽⁰⁾ = firstColsEye m k` (Line 5 of
Algorithm 2, `alg:NEPvLOCG`). -/
noncomputable def reducedScfSeq {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m)) (α ε₀ : ℝ) (hkm : k ≤ m) :
    ℕ → Matrix (Fin m) (Fin k) ℝ
  | 0 => scfInit (Wᵀ * D) (firstColsEye m k)
  | s + 1 => reducedScfStep A hA D hW α ε₀ hkm (reducedScfSeq A hA D hW α ε₀ hkm s)

/-- Every inner LOCG iterate `Z^{(s)}` lies in `ℙ̃ = {Z ∈ 𝕆^{m × k} : Zᵀ D̃ ⪰ 0}`. -/
theorem reducedScfSeq_mem_psdCrossSet {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (D : Matrix (Fin n) (Fin k) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m))
    (α ε₀ : ℝ) (hkm : k ≤ m) (s : ℕ) :
    reducedScfSeq A hA D hW α ε₀ hkm s ∈ psdCrossSet (Wᵀ * D) := by
  cases s with
  | zero => exact scfInit_mem_psdCrossSet (Wᵀ * D) (firstColsEye_mem_stiefel hkm)
  | succ s =>
      let hH := reducedNepvMatrixEps_isHermitian hA D hW α ε₀
        (reducedScfSeq A hA D hW α ε₀ hkm s)
      have hZhat :=
        (isTopKEigenspaceBasis_iff.mp (Classical.choose_spec (exists_topKEigenspaceBasis hH hkm))).1
      have hQ := Classical.choose_spec
        (exists_orthogonalPolarFactor
          ((Classical.choose (exists_topKEigenspaceBasis hH hkm))ᵀ * (Wᵀ * D)))
      exact mul_polarFactor_mem_psdCrossSet hZhat hQ

/-- One LOCG subspace step (Lines 4–6 of Algorithm 2, `alg:NEPvLOCG`): given subspace basis
`W ∈ 𝕆^{n × m}` (`k ≤ m`) and inner SCF step count `t`, solve the reduced `m × m` NEPv
starting from `Z⁽⁰⁾ = firstColsEye m k` and lift `P_next = W * Z_opt`. -/
noncomputable def locgStep {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (hkm : k ≤ m) (t : ℕ)
    {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m)) : Matrix (Fin n) (Fin k) ℝ :=
  W * reducedScfSeq A hA D hW α ε₀ hkm t

/-- `locgStep` preserves membership in `ℙ` whenever `W ∈ 𝕆^{n × m}` (`k ≤ m`). -/
theorem locgStep_mem_psdCrossSet {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (hkm : k ≤ m) (t : ℕ)
    {W : Matrix (Fin n) (Fin m) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m)) :
    locgStep A hA D α ε₀ hkm t hW ∈ psdCrossSet D := by
  have hZopt := reducedScfSeq_mem_psdCrossSet A hA D hW α ε₀ hkm t
  rw [mem_psdCrossSet_iff] at hZopt ⊢
  refine ⟨stiefel_mul_mem_stiefel hW hZopt.1, ?_⟩
  simpa [locgStep, transpose_mul, Matrix.mul_assoc] using hZopt.2

/-- Single-step objective ascent of Algorithm 2 (`alg:NEPvLOCG`): when `W ∈ 𝕆^{n × m}` (`k ≤ m`)
has its first `k` columns equal to `P ∈ ℙ` (Remark 3.1(ii)), `f_{ε₀}(locgStep ...) ≥ f_{ε₀}(P)`. -/
theorem occa21EpsObj_locgStep_ge {n m k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hk : 0 < k) (hrank : n - k < A.rank) {α : ℝ} (hα : 0 ≤ α) {ε₀ : ℝ} (hε : ε₀ ≠ 0)
    (D : Matrix (Fin n) (Fin k) ℝ) (hkm : k ≤ m) (t : ℕ)
    {W : Matrix (Fin n) (Fin m) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m))
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ psdCrossSet D)
    (hfirst : ∀ (i : Fin n) (j : Fin k), W i ⟨j, Nat.lt_of_lt_of_le j.2 hkm⟩ = P i j) :
    occa21EpsObj A D α ε₀ P ≤
      occa21EpsObj A D α ε₀ (locgStep A hA.isHermitian D α ε₀ hkm t hW) := by
  let Z := reducedScfSeq A hA.isHermitian D hW α ε₀ hkm
  have hZ0_eq : W * Z 0 = P := by
    have hZ0_psd : ((firstColsEye m k)ᵀ * (Wᵀ * D)).PosSemidef := by
      have hmul : (firstColsEye m k)ᵀ * (Wᵀ * D) = Pᵀ * D := by
        calc (firstColsEye m k)ᵀ * (Wᵀ * D)
            = (W * firstColsEye m k)ᵀ * D := by rw [transpose_mul, Matrix.mul_assoc]
          _ = Pᵀ * D := by rw [mul_firstColsEye_eq_of_first_cols_eq hkm hfirst]
      rw [hmul]
      exact (mem_psdCrossSet_iff.mp hP).2
    have hZ0_def : Z 0 = firstColsEye m k := by
      simp [Z, reducedScfSeq, hZ0_psd]
    rw [hZ0_def]
    exact mul_firstColsEye_eq_of_first_cols_eq hkm hfirst
  have hkm' : k ≤ Fintype.card (Fin m) := by simpa using hkm
  have hstep (s : ℕ) :
      occa21EpsObj A D α ε₀ (W * Z s) ≤ occa21EpsObj A D α ε₀ (W * Z (s + 1)) := by
    have hZs : Z s ∈ psdCrossSet (Wᵀ * D) :=
      reducedScfSeq_mem_psdCrossSet A hA.isHermitian D hW α ε₀ hkm s
    let hHtilde := reducedNepvMatrixEps_isHermitian hA.isHermitian D hW α ε₀ (Z s)
    obtain ⟨hZhat_mem, hZhat_tr⟩ :=
      isTopKEigenspaceBasis_iff.mp (Classical.choose_spec (exists_topKEigenspaceBasis hHtilde hkm))
    set Zhat := Classical.choose (exists_topKEigenspaceBasis hHtilde hkm)
    have hZs_stiefel : Z s ∈ Matrix.stiefelMatrixSet (Fin m) (Fin k) :=
      (mem_psdCrossSet_iff.mp hZs).1
    have hgain : (Zhatᵀ * reducedNepvMatrixEps A D W α ε₀ (Z s) * Zhat).trace ≥
        ((Z s)ᵀ * reducedNepvMatrixEps A D W α ε₀ (Z s) * Z s).trace + 0 := by
      rw [add_zero, hZhat_tr]
      have hle := hHtilde.trace_transpose_mul_le_sum_eigenvalues₀ hkm' hZs_stiefel
      exact hle
    have hQ := Classical.choose_spec (exists_orthogonalPolarFactor (Zhatᵀ * (Wᵀ * D)))
    have hasc :=
      (reducedOcca21EpsObj_ascent_of_nepv_gain hA hk hrank hα hε D hW hZs hZhat_mem hQ hgain).2
    rw [reducedOcca21EpsObj_eq, reducedOcca21EpsObj_eq] at hasc
    change occa21EpsObj A D α ε₀ (W * reducedScfStep A hA.isHermitian D hW α ε₀ hkm (Z s)) ≥
      occa21EpsObj A D α ε₀ (W * Z s) + 0 / 2 at hasc
    change occa21EpsObj A D α ε₀ (W * Z s) ≤
      occa21EpsObj A D α ε₀ (W * reducedScfStep A hA.isHermitian D hW α ε₀ hkm (Z s))
    linarith
  have hmono_W : ∀ s : ℕ, occa21EpsObj A D α ε₀ (W * Z 0) ≤ occa21EpsObj A D α ε₀ (W * Z s) := by
    intro s
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact ih.trans (hstep s)
  simpa [locgStep, Z, hZ0_eq] using hmono_W t

/-- The LOCG-accelerated NEPv iterate sequence `{P^{(j)}}_{j ≥ 0}` of Algorithm 2
(`alg:NEPvLOCG`), parameterized at step `j` by the subspace dimension `m j ≥ k`, inner SCF
step count `t j`, and Stiefel subspace basis `W j ∈ 𝕆^{n × m j}`. -/
noncomputable def locgSeq {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ)
    (m : ℕ → ℕ) (hm : ∀ j, k ≤ m j) (t : ℕ → ℕ)
    (W : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ)
    (hW : ∀ j, W j ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (m j)))
    (P₀ : Matrix (Fin n) (Fin k) ℝ) : ℕ → Matrix (Fin n) (Fin k) ℝ
  | 0 => scfInit D P₀
  | j + 1 => locgStep A hA D α ε₀ (hm j) (t j) (hW j)

/-- Every iterate `P^{(j)}` of Algorithm 2 (`alg:NEPvLOCG`) lies in `ℙ`. -/
theorem locgSeq_mem_psdCrossSet {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ)
    (m : ℕ → ℕ) (hm : ∀ j, k ≤ m j) (t : ℕ → ℕ)
    (W : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ)
    (hW : ∀ j, W j ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (m j)))
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hP₀ : P₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (j : ℕ) :
    locgSeq A hA D α ε₀ m hm t W hW P₀ j ∈ psdCrossSet D := by
  cases j with
  | zero => exact scfInit_mem_psdCrossSet D hP₀
  | succ j => exact locgStep_mem_psdCrossSet A hA D α ε₀ (hm j) (t j) (hW j)

/-- Monotonicity of `f_{ε₀}` along Algorithm 2 (`alg:NEPvLOCG`) whenever each subspace basis `W j`
is orthonormal and keeps `P^{(j)}` as its first `k` columns. -/
theorem locgSeq_monotone {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hk : 0 < k) (hrank : n - k < A.rank) {α : ℝ} (hα : 0 ≤ α) {ε₀ : ℝ} (hε : ε₀ ≠ 0)
    (D : Matrix (Fin n) (Fin k) ℝ)
    (m : ℕ → ℕ) (hm : ∀ j, k ≤ m j) (t : ℕ → ℕ)
    (W : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ)
    (hW : ∀ j, W j ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (m j)))
    {P₀ : Matrix (Fin n) (Fin k) ℝ} (hP₀ : P₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hfirst : ∀ (j : ℕ) (i : Fin n) (c : Fin k),
      W j i ⟨c, Nat.lt_of_lt_of_le c.2 (hm j)⟩ =
        locgSeq A hA.isHermitian D α ε₀ m hm t W hW P₀ j i c) :
    Monotone
      (fun j ↦ occa21EpsObj A D α ε₀ (locgSeq A hA.isHermitian D α ε₀ m hm t W hW P₀ j)) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have hPj := locgSeq_mem_psdCrossSet A hA.isHermitian D α ε₀ m hm t W hW hP₀ j
  exact occa21EpsObj_locgStep_ge hA hk hrank hα hε D (hm j) (t j) (hW j) hPj (hfirst j)

/-- Remark 3.1(iii) (`rk:SCF4npd+LOCG`): matrix-product reuse identities
`A (W Z) = (A W) Z` and `(W Z)ᵀ A (W Z) = Zᵀ (Wᵀ A W) Z`. -/
theorem locg_matrix_product_reuse {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin k) ℝ) :
    A * (W * Z) = (A * W) * Z ∧ (W * Z)ᵀ * A * (W * Z) = Zᵀ * (Wᵀ * A * W) * Z := by
  refine ⟨(Matrix.mul_assoc A W Z).symm, ?_⟩
  simp only [transpose_mul, Matrix.mul_assoc]

/-- Remark 3.1(iv) (`rk:SCF4npd+LOCG`): whenever `P ∈ 𝕆^{n × k}` is not yet a perturbed KKT
point (`¬ IsKKTPointEps A D α ε₀ P`), the adaptive inner stopping tolerance
`(1 / 8) * ε_{KKT}(P)` is strictly positive. -/
theorem inner_tol_pos_of_not_isKKTPointEps {n k : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ) {α : ℝ} (hα : 0 < α)
    (ε₀ : ℝ) {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hh : 0 ≤ optimalScaling A D P) (hnot : ¬ IsKKTPointEps A D α ε₀ P) :
    0 < (1 / 8 : ℝ) * kktResidualEps A D α ε₀ P := by
  have hnonneg := kktResidualEps_nonneg A D hα.le ε₀ P hh
  have hne : kktResidualEps A D α ε₀ P ≠ 0 :=
    fun h0 ↦ hnot ((kktResidualEps_eq_zero_iff_isKKTPointEps hn A D hα ε₀ hP hh).mp h0)
  have hpos : 0 < kktResidualEps A D α ε₀ P := lt_of_le_of_ne hnonneg hne.symm
  positivity

end Papers.arxiv_2502_18633

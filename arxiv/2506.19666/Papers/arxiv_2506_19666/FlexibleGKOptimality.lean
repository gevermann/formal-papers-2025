module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19666.FlexibleGK

/-!
# Structural Factorizations and Optimality of FLSQR

Formalization of the structural factorizations and least-squares optimality properties of
Flexible Golub–Kahan (FGK) bidiagonalization and Flexible LSQR (FLSQR) from Section 2 of
Eva Mikušová and Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for Efficient
Large-Scale Regularization" (`arXiv:2506.19666v1`):

1. **Matrix shapes and basis orthonormality**: upper triangularity of `fgkTMat`, rectangular
   upper Hessenberg structure of `fgkNMat`, and column orthonormality of `fgkUMat` and `fgkVMat`
   under `FGKNoBreakdown`.
2. **FGK factorizations (`\eqref{FGKdecomposition}`)**: exact matrix identities
   $A \tilde{Z}_k = \tilde{U}_{k+1} \tilde{N}_{k+}$ and
   $A^T \tilde{U}_k = \tilde{V}_k \tilde{T}_k$, plus full column rank of $\tilde{N}_{k+}$ and
   linear independence of $\{\tilde{z}_0, \dots, \tilde{z}_{k-1}\}$.
3. **FLSQR optimality (`\eqref{FGKsolution}`)**: projected residual norm reduction
   `‖b - A(x₀ + Z̃_k y)‖ = ‖Ñ_{k+} y - β₁ e₁‖` and existence and uniqueness of the FLSQR
   least-squares minimizer `flsqrIterate` over $x_0 + \mathrm{span}\{\tilde{z}_0, \dots,
   \tilde{z}_{k-1}\}$.

## Main declarations

* `Papers.«arxiv-2506.19666».fgkTMat_isUpperTriangular`,
  `Papers.«arxiv-2506.19666».fgkNMat_isRectUpperHessenberg`,
  `Papers.«arxiv-2506.19666».fgkU_orthonormal`,
  `Papers.«arxiv-2506.19666».fgkUMat_isUnitaryCols`,
  `Papers.«arxiv-2506.19666».fgkV_orthonormal`,
  `Papers.«arxiv-2506.19666».fgkVMat_isUnitaryCols`.
* `Papers.«arxiv-2506.19666».fgk_mul_ZMat`,
  `Papers.«arxiv-2506.19666».fgk_transpose_mul_UMat`,
  `Papers.«arxiv-2506.19666».fgkNMat_toEuclideanLin_injective`,
  `Papers.«arxiv-2506.19666».fgkZMat_toEuclideanLin_injective`,
  `Papers.«arxiv-2506.19666».fgkZ_linearIndependent`,
  `Papers.«arxiv-2506.19666».fgk_norm_residual_eq`.
* `Papers.«arxiv-2506.19666».flsqrCoeff`,
  `Papers.«arxiv-2506.19666».flsqrIterate`,
  `Papers.«arxiv-2506.19666».flsqrCoeff_isLeastSquaresSol`,
  `Papers.«arxiv-2506.19666».flsqrIterate_isLeast_norm_residual`,
  `Papers.«arxiv-2506.19666».flsqrIterate_unique_minimizer`,
  `Papers.«arxiv-2506.19666».flsqrIterate_existsUnique_minimizer`.

## Source correspondence

Corresponds to Section 2 of `arxivSubmission.tex`
(`arXiv:2506.19666v1`):
* `\eqref{FGKdecomposition}`: `fgkTMat_isUpperTriangular`, `fgkNMat_isRectUpperHessenberg`,
  `fgkU_orthonormal`, `fgkUMat_isUnitaryCols`, `fgkUMat_isUnitaryCols_of_le`,
  `fgkV_orthonormal`, `fgkVMat_isUnitaryCols`, `fgk_mul_ZMat`, `fgk_transpose_mul_UMat`.
* `\eqref{FGKsolution}`: `fgkNMat_toEuclideanLin_injective`, `fgkZMat_toEuclideanLin_injective`,
  `fgkZ_linearIndependent`, `fgk_norm_residual_eq`, `flsqrCoeff`, `flsqrIterate`,
  `flsqrCoeff_isLeastSquaresSol`, `flsqrCoeff_unique`, `flsqrIterate_isLeast_norm_residual`,
  `flsqrIterate_unique_minimizer`, `flsqrIterate_existsUnique_minimizer`.

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section FGKTheorems

variable {m n : ℕ}

/-- The FGK coefficient matrix `fgkTMat A b x₀ M k` is upper triangular. -/
theorem fgkTMat_isUpperTriangular (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (fgkTMat A b x₀ M k).IsUpperTriangular := fun _ _ hij ↦
  fgkTMat_apply_gt A b x₀ M hij

/-- The FGK coefficient matrix `fgkNMat A b x₀ M k` is rectangular upper Hessenberg. -/
theorem fgkNMat_isRectUpperHessenberg (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (fgkNMat A b x₀ M k).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]
  intro i j hij
  exact fgkNMat_apply_gt A b x₀ M hij

private lemma isUnitaryCols_of_orthonormal {p k : ℕ} {q : Fin k → EuclideanSpace ℝ (Fin p)}
    (hq : Orthonormal ℝ q) : (Matrix.of fun i j ↦ q j i).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext r s
  have hinner : ⟪q r, q s⟫_ℝ = if r = s then 1 else 0 := orthonormal_iff_ite.mp hq r s
  rw [Matrix.mul_apply, Matrix.one_apply, ← hinner, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma orthonormal_snoc_gramSchmidt {p k : ℕ} {q : Fin k → EuclideanSpace ℝ (Fin p)}
    (hq : Orthonormal ℝ q) (w : EuclideanSpace ℝ (Fin p))
    (hw : 0 < ‖w - ∑ j : Fin k, ⟪w, q j⟫_ℝ • q j‖) :
    let raw := w - ∑ j : Fin k, ⟪w, q j⟫_ℝ • q j
    Orthonormal ℝ (Fin.snoc q (‖raw‖⁻¹ • raw)) := by
  intro raw
  have hraw_orth : ∀ i : Fin k, ⟪raw, q i⟫_ℝ = 0 := fun i ↦ by
    dsimp [raw]
    rw [inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp hq]
    simp
  have hnorm : ‖‖raw‖⁻¹ • raw‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg raw), inv_mul_cancel₀ (ne_of_gt hw)]
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.snoc_last, ↓reduceIte, real_inner_self_eq_norm_sq, hnorm, one_pow]
    · have hne : Fin.last k ≠ j'.castSucc := Fin.ne_of_gt j'.castSucc_lt_last
      simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte, real_inner_smul_left,
        hraw_orth j', mul_zero]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hne : i'.castSucc ≠ Fin.last k := Fin.ne_of_lt i'.castSucc_lt_last
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hne, ↓reduceIte]
      rw [real_inner_comm, real_inner_smul_left, hraw_orth i', mul_zero]
    · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact orthonormal_iff_ite.mp hq i' j'

/-- **Orthonormality of left FGK vectors.** Under `FGKNoBreakdown A b x₀ M k`, the `k + 1` vectors
`fgkU A b x₀ M 0, ..., fgkU A b x₀ M k` are orthonormal in `EuclideanSpace ℝ (Fin m)`. -/
theorem fgkU_orthonormal {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    Orthonormal ℝ (fun i : Fin (k + 1) ↦ fgkU A b x₀ M i) := by
  induction k with
  | zero =>
    rw [fgkNoBreakdown_iff] at hnb
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    simp only [Fin.val_zero, ↓reduceIte, real_inner_self_eq_norm_sq, fgkU_zero, norm_smul,
      norm_inv, Real.norm_of_nonneg (fgkBetaZero_nonneg A b x₀), ← fgkBetaZero_def,
      inv_mul_cancel₀ (ne_of_gt hnb.1), one_pow]
  | succ k ih =>
    have hprev := ih (hnb.mono (Nat.le_succ k))
    have hpos : 0 < ‖A.toEuclideanLin (fgkZ A b x₀ M k) -
        ∑ j : Fin (k + 1), ⟪A.toEuclideanLin (fgkZ A b x₀ M k), fgkU A b x₀ M j⟫_ℝ •
          fgkU A b x₀ M j‖ := by
      have hsub := (fgkNoBreakdown_iff.mp hnb).2.2 k (Nat.lt_succ_self k)
      simpa only [fgkNSubdiag_eq, fgkURaw_succ, fgkNCoeff_def] using hsub
    have hsnoc := orthonormal_snoc_gramSchmidt hprev (A.toEuclideanLin (fgkZ A b x₀ M k)) hpos
    have hfun : (fun i : Fin (k + 2) ↦ fgkU A b x₀ M i) =
        Fin.snoc (fun i : Fin (k + 1) ↦ fgkU A b x₀ M i)
          (‖A.toEuclideanLin (fgkZ A b x₀ M k) -
            ∑ j : Fin (k + 1), ⟪A.toEuclideanLin (fgkZ A b x₀ M k), fgkU A b x₀ M j⟫_ℝ •
              fgkU A b x₀ M j‖⁻¹ •
            (A.toEuclideanLin (fgkZ A b x₀ M k) -
              ∑ j : Fin (k + 1), ⟪A.toEuclideanLin (fgkZ A b x₀ M k), fgkU A b x₀ M j⟫_ℝ •
                fgkU A b x₀ M j)) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, Fin.val_last, fgkU_succ, fgkNSubdiag_eq, fgkURaw_succ]
        simp only [fgkNCoeff_def]
      · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    rw [hfun]
    exact hsnoc

/-- Under `FGKNoBreakdown A b x₀ M k`, `fgkUMat A b x₀ M (k + 1)` has orthonormal columns. -/
theorem fgkUMat_isUnitaryCols {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    (fgkUMat A b x₀ M (k + 1)).IsUnitaryCols := by
  rw [fgkUMat_def]
  exact isUnitaryCols_of_orthonormal (fgkU_orthonormal hnb)

/-- Under `FGKNoBreakdown A b x₀ M k`, every leading prefix `fgkUMat A b x₀ M j` (`j ≤ k + 1`)
has orthonormal columns. -/
theorem fgkUMat_isUnitaryCols_of_le {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {j k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) (hjk : j ≤ k + 1) :
    (fgkUMat A b x₀ M j).IsUnitaryCols := by
  have horth : Orthonormal ℝ (fun i : Fin j ↦ fgkU A b x₀ M i) := by
    have hcomp := (fgkU_orthonormal hnb).comp (Fin.castLE hjk) (Fin.castLE_injective hjk)
    simpa [Function.comp_def] using hcomp
  rw [fgkUMat_def]
  exact isUnitaryCols_of_orthonormal horth

/-- **Orthonormality of right FGK vectors.** Under `FGKNoBreakdown A b x₀ M k`, the `k` vectors
`fgkV A b x₀ M 0, ..., fgkV A b x₀ M (k - 1)` are orthonormal in `EuclideanSpace ℝ (Fin n)`. -/
theorem fgkV_orthonormal {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    Orthonormal ℝ (fun i : Fin k ↦ fgkV A b x₀ M i) := by
  induction k with
  | zero =>
    rw [orthonormal_iff_ite]
    intro i; exact Fin.elim0 i
  | succ k ih =>
    have hprev := ih (hnb.mono (Nat.le_succ k))
    have hpos : 0 < ‖Aᵀ.toEuclideanLin (fgkU A b x₀ M k) -
        ∑ j : Fin k, ⟪Aᵀ.toEuclideanLin (fgkU A b x₀ M k), fgkV A b x₀ M j⟫_ℝ •
          fgkV A b x₀ M j‖ := by
      have hdiag := (fgkNoBreakdown_iff.mp hnb).2.1 k (Nat.lt_succ_self k)
      simpa only [fgkTDiag_eq, fgkVRaw_eq, fgkTCoeff_def] using hdiag
    have hsnoc := orthonormal_snoc_gramSchmidt hprev (Aᵀ.toEuclideanLin (fgkU A b x₀ M k)) hpos
    have hfun : (fun i : Fin (k + 1) ↦ fgkV A b x₀ M i) =
        Fin.snoc (fun i : Fin k ↦ fgkV A b x₀ M i)
          (‖Aᵀ.toEuclideanLin (fgkU A b x₀ M k) -
            ∑ j : Fin k, ⟪Aᵀ.toEuclideanLin (fgkU A b x₀ M k), fgkV A b x₀ M j⟫_ℝ •
              fgkV A b x₀ M j‖⁻¹ •
            (Aᵀ.toEuclideanLin (fgkU A b x₀ M k) -
              ∑ j : Fin k, ⟪Aᵀ.toEuclideanLin (fgkU A b x₀ M k), fgkV A b x₀ M j⟫_ℝ •
                fgkV A b x₀ M j)) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, Fin.val_last, fgkV_eq, fgkTDiag_eq, fgkVRaw_eq]
        simp only [fgkTCoeff_def]
      · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    rw [hfun]
    exact hsnoc

/-- Under `FGKNoBreakdown A b x₀ M k`, `fgkVMat A b x₀ M k` has orthonormal columns. -/
theorem fgkVMat_isUnitaryCols {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    (fgkVMat A b x₀ M k).IsUnitaryCols := by
  rw [fgkVMat_def]
  exact isUnitaryCols_of_orthonormal (fgkV_orthonormal hnb)

private lemma sum_fin_eq_sum_lt_add_self {N : ℕ} (f : Fin N → ℝ) (m₀ : Fin N)
    (hzero : ∀ i : Fin N, (m₀ : ℕ) < (i : ℕ) → f i = 0) :
    ∑ i : Fin N, f i = (∑ r : Fin (m₀ : ℕ), f ⟨r.1, by omega⟩) + f m₀ := by
  let emb : Fin (m₀ : ℕ) ↪ Fin N :=
    ⟨fun r ↦ ⟨r.1, lt_trans r.isLt m₀.isLt⟩,
      fun _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) hab)⟩
  have hfilt : ∑ i : Fin N, f i =
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i : Fin N ↦ (i : ℕ) ≤ (m₀ : ℕ)), f i := by
    symm
    refine Finset.sum_filter_of_ne fun i _ hi ↦ ?_
    by_contra hle
    push Not at hle
    exact hi (hzero i hle)
  rw [hfilt]
  have heq : (Finset.univ : Finset (Fin N)).filter (fun i : Fin N ↦ (i : ℕ) ≤ (m₀ : ℕ)) =
      insert m₀ ((Finset.univ : Finset (Fin (m₀ : ℕ))).map emb) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro hi
      by_cases h : (i : ℕ) = (m₀ : ℕ)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact le_rfl
      · exact le_of_lt r.isLt
  rw [heq, Finset.sum_insert (by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro r hr
    have hval : (r : ℕ) = (m₀ : ℕ) := congrArg Fin.val hr
    exact absurd hval (ne_of_lt r.isLt)),
    Finset.sum_map, add_comm]
  rfl

/-- **First FGK matrix relation (`A * Z̃_k = Ũ_{k+1} * Ñ_{k+}`).** Holds unconditionally for every
step `k : ℕ`. -/
theorem fgk_mul_ZMat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    A * fgkZMat A b x₀ M k = fgkUMat A b x₀ M (k + 1) * fgkNMat A b x₀ M k := by
  ext p j
  have hrec : A.toEuclideanLin (fgkZ A b x₀ M j) =
      (∑ r : Fin ((j : ℕ) + 1), fgkNCoeff A b x₀ M r j • fgkU A b x₀ M r) +
        fgkNSubdiag A b x₀ M j • fgkU A b x₀ M ((j : ℕ) + 1) := by
    rw [fgkNSubdiag_smul_fgkU_succ, fgkURaw_succ, add_sub_cancel]
  have hcol : (A * fgkZMat A b x₀ M k) p j = (A.toEuclideanLin (fgkZ A b x₀ M j)) p := by
    simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcol, hrec]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply, fgkUMat_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply,
    sum_fin_eq_sum_lt_add_self
      (fun i : Fin (k + 1) ↦ fgkU A b x₀ M i p * fgkNMat A b x₀ M k i j) j.succ
      (fun i hi ↦ by rw [fgkNMat_apply_gt A b x₀ M (by simpa using hi), mul_zero]),
    fgkNMat_apply_subdiag]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [fgkNMat_apply_le A b x₀ M (by dsimp; omega), mul_comm]
  · simp [mul_comm]

/-- **Second FGK matrix relation (`Aᵀ * Ũ_k = Ṽ_k * T̃_k`).** Holds unconditionally for every
step `k : ℕ`. -/
theorem fgk_transpose_mul_UMat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Aᵀ * fgkUMat A b x₀ M k = fgkVMat A b x₀ M k * fgkTMat A b x₀ M k := by
  ext p j
  have hrec : Aᵀ.toEuclideanLin (fgkU A b x₀ M j) =
      (∑ r : Fin (j : ℕ), fgkTCoeff A b x₀ M r j • fgkV A b x₀ M r) +
        fgkTDiag A b x₀ M j • fgkV A b x₀ M j := by
    rw [fgkTDiag_smul_fgkV, fgkVRaw_eq, add_sub_cancel]
  have hcol : (Aᵀ * fgkUMat A b x₀ M k) p j = (Aᵀ.toEuclideanLin (fgkU A b x₀ M j)) p := by
    simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcol, hrec]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply, fgkVMat_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply,
    sum_fin_eq_sum_lt_add_self
      (fun i : Fin k ↦ fgkV A b x₀ M i p * fgkTMat A b x₀ M k i j) j
      (fun i hi ↦ by rw [fgkTMat_apply_gt A b x₀ M hi, mul_zero]),
    fgkTMat_apply_self]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [fgkTMat_apply_lt A b x₀ M (by dsimp; exact r.isLt), mul_comm]
  · rw [mul_comm]

/-- **Full column rank of `fgkNMat A b x₀ M k`.** Under `FGKNoBreakdown A b x₀ M k`,
`(fgkNMat A b x₀ M k).toEuclideanLin` is injective. -/
theorem fgkNMat_toEuclideanLin_injective {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    Function.Injective (fgkNMat A b x₀ M k).toEuclideanLin := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  suffices hzero : ∀ d : ℕ, ∀ j : Fin k, k - (j : ℕ) ≤ d → y j = 0 by
    apply WithLp.ofLp_injective 2
    ext j
    exact hzero k j (Nat.sub_le k j)
  intro d
  induction d with
  | zero =>
    intro j hj
    omega
  | succ d ih =>
    intro j hj
    have hrow : ((fgkNMat A b x₀ M k).toEuclideanLin y) j.succ = 0 := by
      rw [hy]; rfl
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hrow
    have hsingle :
        ∑ r : Fin k, fgkNMat A b x₀ M k j.succ r * y r =
          fgkNMat A b x₀ M k j.succ j * y j := by
      refine Finset.sum_eq_single j (fun r _ hr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
      by_cases hlt : (r : ℕ) < (j : ℕ)
      · rw [fgkNMat_apply_gt A b x₀ M (by simp; omega), zero_mul]
      · have hgt : (j : ℕ) < (r : ℕ) := by
          have hne : (r : ℕ) ≠ (j : ℕ) := fun h ↦ hr (Fin.ext h)
          omega
        rw [ih r (by omega), mul_zero]
    rw [hsingle, fgkNMat_apply_subdiag] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left
      (ne_of_gt ((fgkNoBreakdown_iff.mp hnb).2.2 j j.isLt))

/-- Under `FGKNoBreakdown A b x₀ M k`, `(fgkZMat A b x₀ M k).toEuclideanLin` is injective. -/
theorem fgkZMat_toEuclideanLin_injective {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    Function.Injective (fgkZMat A b x₀ M k).toEuclideanLin := by
  have hUN : Function.Injective
      (fgkUMat A b x₀ M (k + 1) * fgkNMat A b x₀ M k).toEuclideanLin := by
    have hU : Function.Injective (fgkUMat A b x₀ M (k + 1)).toEuclideanLin := by
      intro x y hxy
      apply WithLp.ofLp_injective 2
      exact (fgkUMat_isUnitaryCols hnb).mulVec_injective (congrArg WithLp.ofLp hxy)
    have hcomp :
        (fgkUMat A b x₀ M (k + 1) * fgkNMat A b x₀ M k).toEuclideanLin =
          (fgkUMat A b x₀ M (k + 1)).toEuclideanLin.comp
            (fgkNMat A b x₀ M k).toEuclideanLin := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp]
    exact hU.comp (fgkNMat_toEuclideanLin_injective hnb)
  have hAZ : Function.Injective
      (A.toEuclideanLin.comp (fgkZMat A b x₀ M k).toEuclideanLin) := by
    have hcomp :
        A.toEuclideanLin.comp (fgkZMat A b x₀ M k).toEuclideanLin =
          (A * fgkZMat A b x₀ M k).toEuclideanLin := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, fgk_mul_ZMat]
    exact hUN
  rw [LinearMap.coe_comp] at hAZ
  exact Function.Injective.of_comp hAZ

/-- **Linear independence of FGK search directions.** Under `FGKNoBreakdown A b x₀ M k`, the
vectors `fgkZ A b x₀ M 0, ..., fgkZ A b x₀ M (k - 1)` are linearly independent over `ℝ`. -/
theorem fgkZ_linearIndependent {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    LinearIndependent ℝ (fun j : Fin k ↦ fgkZ A b x₀ M j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlin : (fgkZMat A b x₀ M k).toEuclideanLin (WithLp.toLp 2 c) = 0 := by
    rw [fgkZMat_toEuclideanLin_eq_sum]
    exact hc
  have hzero : WithLp.toLp 2 c = 0 :=
    fgkZMat_toEuclideanLin_injective hnb (hlin.trans (map_zero _).symm)
  intro j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v j) hzero

/-- **Projected FLSQR residual identity.** Under `FGKNoBreakdown A b x₀ M k`, for every coefficient
vector `y : EuclideanSpace ℝ (Fin k)`,
`‖b - A (x₀ + Z̃_k y)‖ = ‖Ñ_{k+} y - β₁ e₁‖`. -/
theorem fgk_norm_residual_eq {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) (y : EuclideanSpace ℝ (Fin k)) :
    ‖b - A.toEuclideanLin (x₀ + (fgkZMat A b x₀ M k).toEuclideanLin y)‖ =
      ‖(fgkNMat A b x₀ M k).toEuclideanLin y -
        fgkBetaZero A b x₀ • EuclideanSpace.single 0 1‖ := by
  have hr₀ : b - A.toEuclideanLin x₀ =
      (fgkUMat A b x₀ M (k + 1)).toEuclideanLin
        (fgkBetaZero A b x₀ • EuclideanSpace.single 0 1) := by
    rw [map_smul, fgkUMat_toEuclideanLin_eq_sum]
    rw [Finset.sum_eq_single (0 : Fin (k + 1)) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [fgkBetaZero_smul_fgkU_zero]
  have hAZ : A.toEuclideanLin ((fgkZMat A b x₀ M k).toEuclideanLin y) =
      (fgkUMat A b x₀ M (k + 1)).toEuclideanLin ((fgkNMat A b x₀ M k).toEuclideanLin y) := by
    have hcomp : (A * fgkZMat A b x₀ M k).toEuclideanLin y =
        (fgkUMat A b x₀ M (k + 1) * fgkNMat A b x₀ M k).toEuclideanLin y := by
      rw [fgk_mul_ZMat]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  have hres : b - A.toEuclideanLin (x₀ + (fgkZMat A b x₀ M k).toEuclideanLin y) =
      (fgkUMat A b x₀ M (k + 1)).toEuclideanLin
        (fgkBetaZero A b x₀ • EuclideanSpace.single 0 1 -
          (fgkNMat A b x₀ M k).toEuclideanLin y) := by
    rw [map_add, sub_add_eq_sub_sub, hr₀, hAZ, map_sub]
  rw [hres, (fgkUMat_isUnitaryCols hnb).norm_toEuclideanLin, norm_sub_rev]

/-- Canonical FLSQR projected coefficient vector
`ỹ_k = Ñ_{k+}⁺ (β₁ e₁) : EuclideanSpace ℝ (Fin k)`. -/
noncomputable def flsqrCoeff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  (fgkNMat A b x₀ M k).pinv.toEuclideanLin (fgkBetaZero A b x₀ • EuclideanSpace.single 0 1)

/-- Definitional formula for `flsqrCoeff`. -/
theorem flsqrCoeff_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    flsqrCoeff A b x₀ M k =
      (fgkNMat A b x₀ M k).pinv.toEuclideanLin
        (fgkBetaZero A b x₀ • EuclideanSpace.single 0 1) := by rfl

/-- The `k`-th FLSQR approximate solution `x̃_k = x₀ + Z̃_k ỹ_k`. -/
noncomputable def flsqrIterate (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  x₀ + (fgkZMat A b x₀ M k).toEuclideanLin (flsqrCoeff A b x₀ M k)

/-- Definitional formula for `flsqrIterate`. -/
theorem flsqrIterate_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    flsqrIterate A b x₀ M k =
      x₀ + (fgkZMat A b x₀ M k).toEuclideanLin (flsqrCoeff A b x₀ M k) := by rfl

/-- `flsqrCoeff A b x₀ M k` is a Euclidean least-squares solution of the projected Hessenberg
problem `Ñ_{k+} y ≈ β₁ e₁`. -/
theorem flsqrCoeff_isLeastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (fgkNMat A b x₀ M k).IsLeastSquaresSol
      (fgkBetaZero A b x₀ • EuclideanSpace.single 0 1) (flsqrCoeff A b x₀ M k) := by
  rw [flsqrCoeff_def]
  exact Matrix.isLeastSquaresSol_pinv _ _

/-- Under `FGKNoBreakdown A b x₀ M k`, `flsqrCoeff A b x₀ M k` is the unique least-squares solution
of `Ñ_{k+} y ≈ β₁ e₁`. -/
theorem flsqrCoeff_unique {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) {y : EuclideanSpace ℝ (Fin k)}
    (hy : (fgkNMat A b x₀ M k).IsLeastSquaresSol
      (fgkBetaZero A b x₀ • EuclideanSpace.single 0 1) y) :
    y = flsqrCoeff A b x₀ M k := by
  have heq : (fgkNMat A b x₀ M k).toEuclideanLin y =
      (fgkNMat A b x₀ M k).toEuclideanLin (flsqrCoeff A b x₀ M k) := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hy,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (flsqrCoeff_isLeastSquaresSol A b x₀ M k)]
  exact fgkNMat_toEuclideanLin_injective hnb heq

/-- The update `flsqrIterate A b x₀ M k - x₀` lies in `span {z̃_0, ..., z̃_{k-1}}`. -/
theorem flsqrIterate_sub_mem_span (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    flsqrIterate A b x₀ M k - x₀ ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j) := by
  rw [flsqrIterate_def, add_sub_cancel_left, ← range_fgkZMat_eq_span]
  exact ⟨flsqrCoeff A b x₀ M k, rfl⟩

/-- Under `FGKNoBreakdown A b x₀ M k`, `flsqrIterate A b x₀ M k` has residual norm at most that of
any `x` in the affine search space `x₀ + span {z̃_0, ..., z̃_{k-1}}`. -/
theorem norm_residual_flsqrIterate_le {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j)) :
    ‖b - A.toEuclideanLin (flsqrIterate A b x₀ M k)‖ ≤ ‖b - A.toEuclideanLin x‖ := by
  rw [← range_fgkZMat_eq_span] at hx
  rcases hx with ⟨y, hy⟩
  have hx_eq : x = x₀ + (fgkZMat A b x₀ M k).toEuclideanLin y := by
    rw [hy, add_sub_cancel]
  rw [flsqrIterate_def, hx_eq, fgk_norm_residual_eq hnb, fgk_norm_residual_eq hnb]
  exact flsqrCoeff_isLeastSquaresSol A b x₀ M k y

/-- **FLSQR least-squares optimality.** Under `FGKNoBreakdown A b x₀ M k`,
`flsqrIterate A b x₀ M k` attains the minimum residual norm `‖b - A x‖` over
`x₀ + span {z̃_0, ..., z̃_{k-1}}`. -/
theorem flsqrIterate_isLeast_norm_residual {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    IsLeast
      ((fun x ↦ ‖b - A.toEuclideanLin x‖) ''
        {x | x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j)})
      ‖b - A.toEuclideanLin (flsqrIterate A b x₀ M k)‖ := by
  refine ⟨⟨flsqrIterate A b x₀ M k, flsqrIterate_sub_mem_span A b x₀ M k, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact norm_residual_flsqrIterate_le hnb hx

/-- **Uniqueness of the FLSQR minimizer.** Under `FGKNoBreakdown A b x₀ M k`, any minimizer `x` of
`‖b - A x‖` in `x₀ + span {z̃_0, ..., z̃_{k-1}}` equals `flsqrIterate A b x₀ M k`. -/
theorem flsqrIterate_unique_minimizer {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j))
    (hmin : ∀ z : EuclideanSpace ℝ (Fin n),
      z - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j) →
        ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖) :
    x = flsqrIterate A b x₀ M k := by
  rw [← range_fgkZMat_eq_span] at hx
  rcases hx with ⟨y, hy⟩
  have hx_eq : x = x₀ + (fgkZMat A b x₀ M k).toEuclideanLin y := by
    rw [hy, add_sub_cancel]
  have hy_ls : (fgkNMat A b x₀ M k).IsLeastSquaresSol
      (fgkBetaZero A b x₀ • EuclideanSpace.single 0 1) y := by
    intro y'
    have hz : x₀ + (fgkZMat A b x₀ M k).toEuclideanLin y' - x₀ ∈
        Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j) := by
      rw [add_sub_cancel_left, ← range_fgkZMat_eq_span]
      exact ⟨y', rfl⟩
    have hle := hmin (x₀ + (fgkZMat A b x₀ M k).toEuclideanLin y') hz
    rwa [hx_eq, fgk_norm_residual_eq hnb, fgk_norm_residual_eq hnb] at hle
  rw [hx_eq, flsqrIterate_def, flsqrCoeff_unique hnb hy_ls]

/-- **Existence and uniqueness of the FLSQR minimizer.** Under `FGKNoBreakdown A b x₀ M k`,
`flsqrIterate A b x₀ M k` is the unique minimizer of `‖b - A x‖` over
`x₀ + span {z̃_0, ..., z̃_{k-1}}`. -/
theorem flsqrIterate_existsUnique_minimizer {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hnb : FGKNoBreakdown A b x₀ M k) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j) ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        z - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j) →
          ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖ :=
  ⟨flsqrIterate A b x₀ M k,
    ⟨flsqrIterate_sub_mem_span A b x₀ M k, fun _ hz ↦ norm_residual_flsqrIterate_le hnb hz⟩,
    fun _ ⟨hx, hmin⟩ ↦ flsqrIterate_unique_minimizer hnb hx hmin⟩

end FGKTheorems

end Papers.arxiv_2506_19666

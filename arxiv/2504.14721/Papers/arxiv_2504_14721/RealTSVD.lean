module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao,
   Anqi Dong, Ren Wang, Can Chen, "Data-driven model order reduction for T-Product-Based
   dynamical systems", arXiv:2504.14721 (v1), https://arxiv.org/abs/2504.14721. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14721.GramiansAndLyapunov

/-!
# Real T-Singular Value Decomposition, Real PSD Factorizations, and F-Diagonal Square Roots

This module establishes the existence of the real T-singular value decomposition (T-SVD)
`\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^\top` for real
third-order tensors `\mathscr{A} \in \mathbb{R}^{n \times m \times s}`, symmetric positive
semidefinite and positive definite T-SVD and Cholesky-type factorizations
`\mathscr{W} = \mathscr{Z} \circledast \mathscr{Z}^\top` for T-symmetric Gramian tensors, and
real F-diagonal square roots `\mathscr{S}^{1/2}` and `\mathscr{S}^{-1/2}` from Sections II-A-2
and III-A of `arXiv:2504.14721v1` in Lean with standard axioms.

## Main declarations

1. **Conjugate symmetry of real DFTs & real inverse Fourier transform**:
   `realFourierBlock_neg_eq_map_star`, `realFourierBlock_im_eq_zero_of_neg_eq`,
   `realFourierBlockRe`, `realFourierBlock_eq_map_ofReal_of_neg_eq`, `realInvFourierTensor`,
   `im_invFourierTensor_eq_zero_of_conj_symm`, `mapTensor3_ofReal_realInvFourierTensor`,
   `realFourierBlock_realInvFourierTensor`, `realInvFourierTensor_realFourierBlock`,
   `isTOrthogonal_realInvFourierTensor`, `isFRectDiag_realInvFourierTensor`,
   `isFDiag_realInvFourierTensor`, `isTSymm_realInvFourierTensor`.
2. **Existence of real T-SVD**:
   `exists_real_tsvd`, `exists_isTSVD`.
3. **Real F-diagonal square roots & Fourier invertibility**:
   `realFDiagSqrt`, `realFDiagInvSqrt`, `isFDiag_realFDiagSqrt`, `isFDiag_realFDiagInvSqrt`,
   `isTSymm_realFDiagSqrt`, `isTSymm_realFDiagInvSqrt`, `realFourierBlock_realFDiagSqrt`,
   `realFourierBlock_realFDiagInvSqrt`, `tProd_realFDiagSqrt_self`,
   `tProd_realFDiagSqrt_realFDiagInvSqrt`, `tProd_realFDiagInvSqrt_realFDiagSqrt`,
   `isTInvertible_iff_realFourierBlock_isUnit`, `isTInvertible_of_realFourierBlock_isUnit`.
4. **Real symmetric PSD/PD T-SVD and Cholesky-type factorizations**:
   `posSemidef_bcirc_iff_posSemidef_realFourierBlock`, `exists_real_tsvd_of_isTSymm_posSemidef`,
   `exists_real_tsvd_of_isTSymm_posDef`, `exists_real_factor_of_isTSymm_posSemidef`,
   `exists_real_factor_of_isTSymm_posDef`.

## Source correspondence

- Section II-A-2, Definition 7 & Eq. (2) (lines 152–178, real T-SVD via conjugate-paired
  Fourier blocks): `realFourierBlock_neg_eq_map_star`, `realInvFourierTensor`,
  `isTOrthogonal_realInvFourierTensor`, `exists_real_tsvd`, `exists_isTSVD`.
- Section III-A, Eq. (9) and lines 357–374 (T-SVD and `\mathscr{Z} \circledast \mathscr{Z}^\top`
  factorization of T-symmetric positive semidefinite/definite Gramians, and real F-diagonal
  fractional powers `\mathscr{S}^{1/2}`, `\mathscr{S}^{-1/2}`): `realFDiagSqrt`,
  `realFDiagInvSqrt`, `tProd_realFDiagSqrt_self`, `tProd_realFDiagSqrt_realFDiagInvSqrt`,
  `exists_real_tsvd_of_isTSymm_posSemidef`, `exists_real_tsvd_of_isTSymm_posDef`,
  `exists_real_factor_of_isTSymm_posSemidef`, `exists_real_factor_of_isTSymm_posDef`.
-/

public section

open scoped BigOperators Kronecker Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. Conjugate symmetry of real DFTs and the real inverse Fourier transform -/

private lemma exp_two_pi_I_neg_freq {s : ℕ} (k d : Fin s) :
    Complex.exp (2 * Real.pi * Complex.I * ((-k : Fin s) : ℂ) * (d : ℂ) / (s : ℂ)) =
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ))) := by
  have hs_pos : 0 < s := Fin.pos k
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  rw [← Complex.exp_conj, show starRingEnd ℂ
      (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) =
      -(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_div]]
  by_cases hk0 : (k : ℕ) = 0
  · have hneg_val : ((-k : Fin s) : ℕ) = 0 := by
      rw [Fin.val_neg' k, hk0, Nat.sub_zero, Nat.mod_self]
    rw [hneg_val, hk0]; simp
  · have hneg : ((-k : Fin s) : ℕ) = s - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.cast_sub k.isLt.le,
      show 2 * Real.pi * Complex.I * ((s : ℂ) - (k : ℂ)) * (d : ℂ) / (s : ℂ) =
        ((d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ))) by
        field_simp [hs_ne]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Conjugate symmetry of Fourier frequency blocks of a real third-order tensor:
`\textbf{A}_{-k} = \overline{\textbf{A}_k}`. -/
theorem realFourierBlock_neg_eq_map_star {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlock A (-k) = (realFourierBlock A k).map star := by
  ext i j
  simp only [realFourierBlock_def, fourierBlock_apply, Matrix.map_apply, mapTensor3_apply,
    RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [exp_two_pi_I_neg_freq k d]

/-- At self-conjugate frequencies (`-k = k`, i.e. `k = 0` or `2k = s`), every Fourier block entry
of a real tensor has zero imaginary part. -/
theorem realFourierBlock_im_eq_zero_of_neg_eq {n m s : ℕ} (A : Tensor3 n m s ℝ) {k : Fin s}
    (hk : -k = k) (i : Fin n) (j : Fin m) :
    (realFourierBlock A k i j).im = 0 := by
  have hconj : starRingEnd ℂ (realFourierBlock A k i j) = realFourierBlock A k i j := by
    have h1 := congrFun (congrFun (realFourierBlock_neg_eq_map_star A k) i) j
    rw [hk] at h1
    simpa [Matrix.map_apply, RCLike.star_def] using h1.symm
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Real-part matrix of the `k`-th Fourier frequency block of a real third-order tensor. -/
@[expose] noncomputable def realFourierBlockRe {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (realFourierBlock A k i j).re

theorem realFourierBlockRe_def {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlockRe A k = Matrix.of fun i j ↦ (realFourierBlock A k i j).re := rfl

@[simp, grind =] theorem realFourierBlockRe_apply {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s)
    (i : Fin n) (j : Fin m) :
    realFourierBlockRe A k i j = (realFourierBlock A k i j).re := rfl

/-- At self-conjugate frequencies (`-k = k`), the complex Fourier frequency block equals the
real-embedded matrix `(realFourierBlockRe A k).map Complex.ofReal`. -/
theorem realFourierBlock_eq_map_ofReal_of_neg_eq {n m s : ℕ} (A : Tensor3 n m s ℝ) {k : Fin s}
    (hk : -k = k) :
    realFourierBlock A k = (realFourierBlockRe A k).map Complex.ofReal := by
  ext i j
  apply Complex.ext
  · simp [realFourierBlockRe_apply]
  · simp [realFourierBlock_im_eq_zero_of_neg_eq A hk i j]

/-- Real inverse discrete Fourier transform along the third mode, extracting the real parts of
`invFourierTensor B`. -/
@[expose] noncomputable def realInvFourierTensor {n m s : ℕ}
    (B : Fin s → Matrix (Fin n) (Fin m) ℂ) : Tensor3 n m s ℝ :=
  fun d ↦ Matrix.of fun i j ↦ (invFourierTensor B d i j).re

theorem realInvFourierTensor_def {n m s : ℕ} (B : Fin s → Matrix (Fin n) (Fin m) ℂ) (d : Fin s) :
    realInvFourierTensor B d = Matrix.of fun i j ↦ (invFourierTensor B d i j).re := rfl

@[simp, grind =] theorem realInvFourierTensor_apply {n m s : ℕ}
    (B : Fin s → Matrix (Fin n) (Fin m) ℂ) (d : Fin s) (i : Fin n) (j : Fin m) :
    realInvFourierTensor B d i j =
      ((s : ℂ)⁻¹ *
        ∑ k : Fin s,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) * B k i j).re := by
  rw [realInvFourierTensor_def, Matrix.of_apply, invFourierTensor_apply]

/-- If `B : Fin s → Matrix (Fin n) (Fin m) ℂ` is conjugate-symmetric (`B (-k) = (B k).map star`),
then `invFourierTensor B` is purely real entrywise. -/
theorem im_invFourierTensor_eq_zero_of_conj_symm {n m s : ℕ}
    {B : Fin s → Matrix (Fin n) (Fin m) ℂ}
    (hB : ∀ k : Fin s, B (-k) = (B k).map star) (d : Fin s) (i : Fin n) (j : Fin m) :
    (invFourierTensor B d i j).im = 0 := by
  have hconj : starRingEnd ℂ (invFourierTensor B d i j) = invFourierTensor B d i j := by
    rw [invFourierTensor_apply, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.neg (Fin s)) _ _ fun k ↦ ?_).symm
    have hBk : starRingEnd ℂ (B (-k) i j) = B k i j := by
      have h1 := congrFun (congrFun (hB k) i) j
      simpa [Matrix.map_apply, RCLike.star_def] using congrArg (starRingEnd ℂ) h1
    have hexp :
        starRingEnd ℂ
            (Complex.exp (-2 * Real.pi * Complex.I * ((-k : Fin s) : ℂ) * (d : ℂ) / (s : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) := by
      have hneg := exp_two_pi_I_neg_freq k d
      have hrewrite :
          ∀ x : ℂ, -2 * Real.pi * Complex.I * x * (d : ℂ) / (s : ℂ) =
            -(2 * Real.pi * Complex.I * x * (d : ℂ) / (s : ℂ)) := fun x ↦ by ring
      rw [hrewrite ((-k : Fin s) : ℂ), hrewrite (k : ℂ), Complex.exp_neg, Complex.exp_neg,
        hneg, map_inv₀, starRingEnd_self_apply]
    simp only [Equiv.neg_apply, map_mul, hexp, hBk]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Embedding `realInvFourierTensor B` into `ℂ` recovers `invFourierTensor B` whenever `B` is
conjugate-symmetric. -/
theorem mapTensor3_ofReal_realInvFourierTensor {n m s : ℕ}
    {B : Fin s → Matrix (Fin n) (Fin m) ℂ}
    (hB : ∀ k : Fin s, B (-k) = (B k).map star) :
    mapTensor3 Complex.ofReal (realInvFourierTensor B) = invFourierTensor B := by
  ext d i j
  apply Complex.ext
  · simp only [mapTensor3_apply, Complex.ofReal_re, realInvFourierTensor_apply,
      invFourierTensor_apply]
  · simp only [mapTensor3_apply, Complex.ofReal_im]
    exact (im_invFourierTensor_eq_zero_of_conj_symm hB d i j).symm

/-- Fourier frequency blocks of `realInvFourierTensor B` recover `B` when `B` is
conjugate-symmetric. -/
theorem realFourierBlock_realInvFourierTensor {n m s : ℕ} [NeZero s]
    {B : Fin s → Matrix (Fin n) (Fin m) ℂ}
    (hB : ∀ k : Fin s, B (-k) = (B k).map star) (k : Fin s) :
    realFourierBlock (realInvFourierTensor B) k = B k := by
  rw [realFourierBlock_def, mapTensor3_ofReal_realInvFourierTensor hB,
    fourierBlock_invFourierTensor]

/-- Reconstructing a real third-order tensor from its Fourier frequency blocks via
`realInvFourierTensor` recovers the original tensor. -/
theorem realInvFourierTensor_realFourierBlock {n m s : ℕ} [NeZero s] (A : Tensor3 n m s ℝ) :
    realInvFourierTensor (realFourierBlock A) = A := by
  apply eq_of_realFourierBlock_eq fun k ↦ ?_
  exact realFourierBlock_realInvFourierTensor (realFourierBlock_neg_eq_map_star A) k

/-- If `U : Fin s → Matrix (Fin n) (Fin n) ℂ` is pointwise unitary and conjugate-symmetric, then
`realInvFourierTensor U` is a real T-orthogonal tensor. -/
theorem isTOrthogonal_realInvFourierTensor {n s : ℕ} [NeZero s]
    {U : Fin s → Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ k : Fin s, U k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hsym : ∀ k : Fin s, U (-k) = (U k).map star) :
    IsTOrthogonal (realInvFourierTensor U) := by
  have hunit : IsTUnitary (invFourierTensor U) := isTUnitary_invFourierTensor hU
  rw [← mapTensor3_ofReal_realInvFourierTensor hsym] at hunit
  have hreal_inj : Function.Injective (mapTensor3 Complex.ofReal : Tensor3 n n s ℝ → _) := by
    intro X Y hXY
    ext d i j
    exact Complex.ofReal_inj.mp (congrFun (congrFun (congrFun hXY d) i) j)
  have hmapT :
      tConjTranspose (mapTensor3 Complex.ofReal (realInvFourierTensor U)) =
        mapTensor3 Complex.ofReal (tTranspose (realInvFourierTensor U)) := by
    ext d i j
    simp [RCLike.star_def]
  have hmapId :
      (tId n s : Tensor3 n n s ℂ) = mapTensor3 Complex.ofReal (tId n s : Tensor3 n n s ℝ) := by
    ext d i j
    by_cases hd : d = 0
    · subst hd; simp [tId_apply_zero, Matrix.one_apply]; split_ifs <;> simp
    · simp [tId_apply_ne_zero hd]
  have hmapProd :
      ∀ (A B : Tensor3 n n s ℝ),
        mapTensor3 Complex.ofReal (tProd A B) =
          tProd (mapTensor3 Complex.ofReal A) (mapTensor3 Complex.ofReal B) :=
    fun A B ↦ map_tProd Complex.ofRealHom A B
  refine ⟨hreal_inj ?_, hreal_inj ?_⟩
  · rw [hmapProd, ← hmapT, ← hmapId]
    exact hunit.1
  · rw [hmapProd, ← hmapT, ← hmapId]
    exact hunit.2

/-- If every frequency block `B k` is rectangular diagonal, then `realInvFourierTensor B` is
F-rectangle diagonal. -/
theorem isFRectDiag_realInvFourierTensor {n m s : ℕ}
    {B : Fin s → Matrix (Fin n) (Fin m) ℂ}
    (hB : ∀ (k : Fin s) (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → B k i j = 0) :
    IsFRectDiag (realInvFourierTensor B) := fun d i j hij ↦ by
  rw [realInvFourierTensor_def, Matrix.of_apply]
  have h0 : invFourierTensor B d i j = 0 := isFRectDiag_invFourierTensor hB d i j hij
  rw [h0, Complex.zero_re]

/-- If every frequency block `B k` is diagonal, then `realInvFourierTensor B` is F-diagonal. -/
theorem isFDiag_realInvFourierTensor {n s : ℕ} {B : Fin s → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ (k : Fin s) (i j : Fin n), i ≠ j → B k i j = 0) :
    IsFDiag (realInvFourierTensor B) := fun d i j hij ↦ by
  rw [realInvFourierTensor_def, Matrix.of_apply]
  have h0 : invFourierTensor B d i j = 0 := isFDiag_invFourierTensor hB d i j hij
  rw [h0, Complex.zero_re]

/-- If `B : Fin s → Matrix (Fin n) (Fin n) ℂ` is conjugate-symmetric and pointwise Hermitian,
then `realInvFourierTensor B` is T-symmetric. -/
theorem isTSymm_realInvFourierTensor {n s : ℕ} [NeZero s]
    {B : Fin s → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ k : Fin s, B (-k) = (B k).map star)
    (hH : ∀ k : Fin s, (B k).IsHermitian) :
    IsTSymm (realInvFourierTensor B) := by
  apply eq_of_realFourierBlock_eq fun k ↦ ?_
  rw [realFourierBlock_tTranspose, realFourierBlock_realInvFourierTensor hB k]
  exact hH k

/-! ### 2. Existence of the real T-SVD -/

private lemma matrix_map_mul_ofReal {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma matrix_map_mul_star {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin p) ℂ) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

private lemma ofReal_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    U.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  have hstar : star (U.map Complex.ofReal) = (star U).map Complex.ofReal := by
    ext i j; simp [Matrix.star_eq_conjTranspose, RCLike.star_def]
  rw [hstar, ← matrix_map_mul_ofReal, hU]
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

private lemma ofReal_isUnitaryFullSVD {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix.unitaryGroup (Fin n) ℝ} {σ : Fin (min n m) → ℝ}
    {V : Matrix.unitaryGroup (Fin m) ℝ}
    (h : Matrix.IsUnitaryFullSVD A U σ V) :
    Matrix.IsUnitaryFullSVD (A.map Complex.ofReal)
      ⟨(U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal, ofReal_mem_unitaryGroup U.2⟩
      σ
      ⟨(V : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal, ofReal_mem_unitaryGroup V.2⟩ := by
  obtain ⟨hpos, hanti, hA⟩ := (Matrix.isUnitaryFullSVD_def _ _ _ _).mp h
  refine (Matrix.isUnitaryFullSVD_def _ _ _ _).mpr ⟨hpos, hanti, ?_⟩
  have hVstar :
      (((V : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal)ᴴ) =
        ((V : Matrix (Fin m) (Fin m) ℝ)ᴴ).map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply, RCLike.star_def]
  have hS :
      Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) =
        (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℝ))).map Complex.ofReal := by
    ext i j; simp only [Matrix.rectDiagMatrix_apply, Matrix.map_apply]; split_ifs <;> simp
  calc
    A.map Complex.ofReal
      = ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℝ)) *
          (V : Matrix (Fin m) (Fin m) ℝ)ᴴ).map Complex.ofReal := congrArg (·.map Complex.ofReal) hA
    _ = (U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *
          Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
          ((V : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal)ᴴ := by
        rw [matrix_map_mul_ofReal, matrix_map_mul_ofReal, ← hS, ← hVstar]

private lemma map_star_isUnitaryFullSVD {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℂ}
    {U : Matrix.unitaryGroup (Fin n) ℂ} {σ : Fin (min n m) → ℝ}
    {V : Matrix.unitaryGroup (Fin m) ℂ}
    (h : Matrix.IsUnitaryFullSVD A U σ V) :
    Matrix.IsUnitaryFullSVD (A.map star)
      (Matrix.UnitaryGroup.map_star U) σ (Matrix.UnitaryGroup.map_star V) := by
  obtain ⟨hpos, hanti, hA⟩ := (Matrix.isUnitaryFullSVD_def _ _ _ _).mp h
  refine (Matrix.isUnitaryFullSVD_def _ _ _ _).mpr ⟨hpos, hanti, ?_⟩
  have hVstar :
      ((Matrix.UnitaryGroup.map_star V : Matrix.unitaryGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ)ᴴ =
        ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ).map star := by
    ext i j; simp [Matrix.conjTranspose_apply, RCLike.star_def]
  have hS :
      Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) =
        (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))).map star := by
    ext i j; simp only [Matrix.rectDiagMatrix_apply, Matrix.map_apply]; split_ifs <;> simp
  calc
    A.map star
      = ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
          (V : Matrix (Fin m) (Fin m) ℂ)ᴴ).map star := congrArg (·.map star) hA
    _ = (Matrix.UnitaryGroup.map_star U : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
          ((Matrix.UnitaryGroup.map_star V : Matrix.unitaryGroup (Fin m) ℂ) :
            Matrix (Fin m) (Fin m) ℂ)ᴴ := by
        rw [matrix_map_mul_star, matrix_map_mul_star, ← hS, ← hVstar]; rfl

/-- **Existence of real T-SVD**: every real third-order tensor `\mathscr{A} \in \mathbb{R}^{n
\times m \times s}` (`s ≠ 0`) admits a real T-SVD
`\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^\top` with
`\mathscr{U} \in \mathbb{R}^{n \times n \times s}` and
`\mathscr{V} \in \mathbb{R}^{m \times m \times s}` T-orthogonal,
`\mathscr{S} \in \mathbb{R}^{n \times m \times s}` F-rectangle diagonal, and Fourier-domain
singular values matching `(Matrix.toEuclideanLin (realFourierBlock A k)).singularValues`. -/
theorem exists_real_tsvd {n m s : ℕ} [NeZero s] (A : Tensor3 n m s ℝ) :
    ∃ (U : Tensor3 n n s ℝ) (S : Tensor3 n m s ℝ) (V : Tensor3 m m s ℝ)
      (σ : Fin s → Fin (min n m) → ℝ),
      IsTSVD A U S V ∧
        (∀ (k : Fin s) (i : Fin (min n m)), 0 ≤ σ k i) ∧
        (∀ k : Fin s, Antitone (σ k)) ∧
        (∀ k : Fin s, σ (-k) = σ k) ∧
        (∀ k : Fin s, realFourierBlock S k = Matrix.rectDiagMatrix fun i ↦ (σ k i : ℂ)) ∧
        (∀ (k : Fin s) (i : Fin (min n m)),
          σ k i = (Matrix.toEuclideanLin (realFourierBlock A k)).singularValues i) := by
  classical
  have hreal : ∀ k : Fin s,
      ∃ (Uk : Matrix.unitaryGroup (Fin n) ℝ) (Vk : Matrix.unitaryGroup (Fin m) ℝ)
        (σk : Fin (min n m) → ℝ),
        Matrix.IsUnitaryFullSVD (realFourierBlockRe A k) Uk σk Vk := fun k ↦
    let ⟨Uk, Vk, σk, h, _⟩ := Matrix.exists_unitary_full_svd (realFourierBlockRe A k)
    ⟨Uk, Vk, σk, h⟩
  choose Ur Vr σr hUr using hreal
  have hcplx : ∀ k : Fin s,
      ∃ (Uk : Matrix.unitaryGroup (Fin n) ℂ) (Vk : Matrix.unitaryGroup (Fin m) ℂ)
        (σk : Fin (min n m) → ℝ),
        Matrix.IsUnitaryFullSVD (realFourierBlock A k) Uk σk Vk := fun k ↦
    let ⟨Uk, Vk, σk, h, _⟩ := Matrix.exists_unitary_full_svd (realFourierBlock A k)
    ⟨Uk, Vk, σk, h⟩
  choose Uc Vc σc hUc using hcplx
  let Uf : Fin s → Matrix.unitaryGroup (Fin n) ℂ := fun k ↦
    if hk : -k = k then
      ⟨(Ur k : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal, ofReal_mem_unitaryGroup (Ur k).2⟩
    else if (k : ℕ) < (-k : Fin s).val then
      Uc k
    else
      Matrix.UnitaryGroup.map_star (Uc (-k))
  let Vf : Fin s → Matrix.unitaryGroup (Fin m) ℂ := fun k ↦
    if hk : -k = k then
      ⟨(Vr k : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal, ofReal_mem_unitaryGroup (Vr k).2⟩
    else if (k : ℕ) < (-k : Fin s).val then
      Vc k
    else
      Matrix.UnitaryGroup.map_star (Vc (-k))
  let σ : Fin s → Fin (min n m) → ℝ := fun k ↦
    if hk : -k = k then σr k
    else if (k : ℕ) < (-k : Fin s).val then σc k
    else σc (-k)
  have hSVD : ∀ k : Fin s, Matrix.IsUnitaryFullSVD (realFourierBlock A k) (Uf k) (σ k) (Vf k) := by
    intro k
    dsimp only [Uf, Vf, σ]
    split_ifs with hk hlt
    · rw [realFourierBlock_eq_map_ofReal_of_neg_eq A hk]
      exact ofReal_isUnitaryFullSVD (hUr k)
    · exact hUc k
    · have hneg_svd :
          Matrix.IsUnitaryFullSVD (realFourierBlock A (-k)) (Uc (-k)) (σc (-k)) (Vc (-k)) :=
        hUc (-k)
      have hstar := map_star_isUnitaryFullSVD hneg_svd
      rw [← realFourierBlock_neg_eq_map_star A (-k), neg_neg] at hstar
      exact hstar
  have hU_sym : ∀ k : Fin s, (Uf (-k) : Matrix (Fin n) (Fin n) ℂ) =
      (Uf k : Matrix (Fin n) (Fin n) ℂ).map star := by
    intro k
    dsimp only [Uf]
    by_cases hk : -k = k
    · have hk' : -(-k) = -k := by simp [hk]
      rw [dite_eq_left hk', dite_eq_left hk]
      ext i j; simp [hk, RCLike.star_def]
    · have hk' : -(-k) ≠ -k := fun h ↦ hk (by rw [neg_neg] at h; exact h.symm)
      have hne_val : (k : ℕ) ≠ (-k : Fin s).val := fun h ↦ hk (Fin.ext h.symm)
      rw [dite_eq_right hk', dite_eq_right hk]
      by_cases hlt : (k : ℕ) < (-k : Fin s).val
      · have hnot : ¬ ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        rw [neg_neg]; rfl
      · have hlt' : ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        ext i j; simp
  have hV_sym : ∀ k : Fin s, (Vf (-k) : Matrix (Fin m) (Fin m) ℂ) =
      (Vf k : Matrix (Fin m) (Fin m) ℂ).map star := by
    intro k
    dsimp only [Vf]
    by_cases hk : -k = k
    · have hk' : -(-k) = -k := by simp [hk]
      rw [dite_eq_left hk', dite_eq_left hk]
      ext i j; simp [hk, RCLike.star_def]
    · have hk' : -(-k) ≠ -k := fun h ↦ hk (by rw [neg_neg] at h; exact h.symm)
      have hne_val : (k : ℕ) ≠ (-k : Fin s).val := fun h ↦ hk (Fin.ext h.symm)
      rw [dite_eq_right hk', dite_eq_right hk]
      by_cases hlt : (k : ℕ) < (-k : Fin s).val
      · have hnot : ¬ ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        rw [neg_neg]; rfl
      · have hlt' : ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        ext i j; simp
  have hσ_sym : ∀ k : Fin s, σ (-k) = σ k := by
    intro k
    by_cases hk : -k = k
    · rw [hk]
    · dsimp only [σ]
      have hk' : -(-k) ≠ -k := fun h ↦ hk (by rw [neg_neg] at h; exact h.symm)
      have hne_val : (k : ℕ) ≠ (-k : Fin s).val := fun h ↦ hk (Fin.ext h.symm)
      rw [dite_eq_right hk', dite_eq_right hk]
      by_cases hlt : (k : ℕ) < (-k : Fin s).val
      · have hnot : ¬ ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        rw [neg_neg]
      · have hlt' : ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        rfl
  let S_c : Fin s → Matrix (Fin n) (Fin m) ℂ := fun k ↦
    Matrix.rectDiagMatrix fun i ↦ (σ k i : ℂ)
  have hS_sym : ∀ k : Fin s, S_c (-k) = (S_c k).map star := by
    intro k
    ext i j
    simp only [S_c, Matrix.rectDiagMatrix_apply, Matrix.map_apply, hσ_sym k]
    split_ifs <;> simp [RCLike.star_def]
  let U : Tensor3 n n s ℝ := realInvFourierTensor fun k ↦ (Uf k : Matrix (Fin n) (Fin n) ℂ)
  let S : Tensor3 n m s ℝ := realInvFourierTensor S_c
  let V : Tensor3 m m s ℝ := realInvFourierTensor fun k ↦ (Vf k : Matrix (Fin m) (Fin m) ℂ)
  refine ⟨U, S, V, σ,
    ⟨isTOrthogonal_realInvFourierTensor (fun k ↦ (Uf k).2) hU_sym,
     isTOrthogonal_realInvFourierTensor (fun k ↦ (Vf k).2) hV_sym,
     isFRectDiag_realInvFourierTensor fun k i j hij ↦ by
       simp [S_c, Matrix.rectDiagMatrix_apply, hij],
     eq_of_realFourierBlock_eq fun k ↦ ?_⟩,
    fun k ↦ ((Matrix.isUnitaryFullSVD_def _ _ _ _).mp (hSVD k)).1,
    fun k ↦ ((Matrix.isUnitaryFullSVD_def _ _ _ _).mp (hSVD k)).2.1,
    hσ_sym,
    fun k ↦ realFourierBlock_realInvFourierTensor hS_sym k,
    fun k i ↦ Matrix.singularValues_eq_of_isUnitaryFullSVD (hSVD k) i⟩
  rw [realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose,
    realFourierBlock_realInvFourierTensor hU_sym,
    realFourierBlock_realInvFourierTensor hS_sym,
    realFourierBlock_realInvFourierTensor hV_sym]
  exact ((Matrix.isUnitaryFullSVD_def _ _ _ _).mp (hSVD k)).2.2

/-- Every real third-order tensor `\mathscr{A} \in \mathbb{R}^{n \times m \times s}` (`s ≠ 0`)
admits a real T-SVD. -/
theorem exists_isTSVD {n m s : ℕ} [NeZero s] (A : Tensor3 n m s ℝ) :
    ∃ (U : Tensor3 n n s ℝ) (S : Tensor3 n m s ℝ) (V : Tensor3 m m s ℝ), IsTSVD A U S V :=
  let ⟨U, S, V, _, h, _⟩ := exists_real_tsvd A
  ⟨U, S, V, h⟩

/-! ### 3. Real F-diagonal square roots and Fourier invertibility -/

/-- Real principal F-diagonal square root `\mathscr{S}^{1/2} \in \mathbb{R}^{r \times r \times s}`
constructed in the Fourier domain via `realInvFourierTensor`. -/
@[expose] noncomputable def realFDiagSqrt {r s : ℕ} (S : Tensor3 r r s ℝ) : Tensor3 r r s ℝ :=
  realInvFourierTensor fun k ↦
    Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (Matrix.diag (realFourierBlock S k) i).re : ℂ)

theorem realFDiagSqrt_def {r s : ℕ} (S : Tensor3 r r s ℝ) :
    realFDiagSqrt S =
      realInvFourierTensor fun k ↦
        Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (Matrix.diag (realFourierBlock S k) i).re : ℂ) :=
  rfl

@[simp, grind =] theorem realFDiagSqrt_apply {r s : ℕ} (S : Tensor3 r r s ℝ)
    (d : Fin s) (i j : Fin r) :
    realFDiagSqrt S d i j =
      ((s : ℂ)⁻¹ *
        ∑ k : Fin s,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) *
            Matrix.diagonal
              (fun a : Fin r ↦ (Real.sqrt (Matrix.diag (realFourierBlock S k) a).re : ℂ))
              i j).re := by
  rw [realFDiagSqrt_def, realInvFourierTensor_apply]

/-- Real inverse F-diagonal square root `\mathscr{S}^{-1/2} \in \mathbb{R}^{r \times r \times s}`
constructed in the Fourier domain via `realInvFourierTensor`. -/
@[expose] noncomputable def realFDiagInvSqrt {r s : ℕ} (S : Tensor3 r r s ℝ) : Tensor3 r r s ℝ :=
  realInvFourierTensor fun k ↦
    Matrix.diagonal fun i : Fin r ↦ ((Real.sqrt (Matrix.diag (realFourierBlock S k) i).re)⁻¹ : ℂ)

theorem realFDiagInvSqrt_def {r s : ℕ} (S : Tensor3 r r s ℝ) :
    realFDiagInvSqrt S =
      realInvFourierTensor fun k ↦
        Matrix.diagonal fun i : Fin r ↦
          ((Real.sqrt (Matrix.diag (realFourierBlock S k) i).re)⁻¹ : ℂ) :=
  rfl

@[simp, grind =] theorem realFDiagInvSqrt_apply {r s : ℕ} (S : Tensor3 r r s ℝ)
    (d : Fin s) (i j : Fin r) :
    realFDiagInvSqrt S d i j =
      ((s : ℂ)⁻¹ *
        ∑ k : Fin s,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (s : ℂ)) *
            Matrix.diagonal
              (fun a : Fin r ↦ ((Real.sqrt (Matrix.diag (realFourierBlock S k) a).re)⁻¹ : ℂ))
              i j).re := by
  rw [realFDiagInvSqrt_def, realInvFourierTensor_apply]

theorem isFDiag_realFDiagSqrt {r s : ℕ} (S : Tensor3 r r s ℝ) : IsFDiag (realFDiagSqrt S) :=
  isFDiag_realInvFourierTensor fun _ _ _ hij ↦ Matrix.diagonal_apply_ne _ hij

theorem isFDiag_realFDiagInvSqrt {r s : ℕ} (S : Tensor3 r r s ℝ) : IsFDiag (realFDiagInvSqrt S) :=
  isFDiag_realInvFourierTensor fun _ _ _ hij ↦ Matrix.diagonal_apply_ne _ hij

private lemma conj_symm_diag_sqrt {r s : ℕ} (S : Tensor3 r r s ℝ) (k : Fin s) :
    Matrix.diagonal
        (fun i : Fin r ↦ (Real.sqrt (Matrix.diag (realFourierBlock S (-k)) i).re : ℂ)) =
      (Matrix.diagonal
        (fun i : Fin r ↦ (Real.sqrt (Matrix.diag (realFourierBlock S k) i).re : ℂ))).map star := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hneg := congrFun (congrFun (realFourierBlock_neg_eq_map_star S k) i) i
    simp only [Matrix.map_apply, RCLike.star_def] at hneg
    simp [Matrix.diag_apply, hneg, RCLike.star_def]
  · simp [hij]

private lemma conj_symm_diag_inv_sqrt {r s : ℕ} (S : Tensor3 r r s ℝ) (k : Fin s) :
    Matrix.diagonal
        (fun i : Fin r ↦ ((Real.sqrt (Matrix.diag (realFourierBlock S (-k)) i).re)⁻¹ : ℂ)) =
      (Matrix.diagonal
        (fun i : Fin r ↦ ((Real.sqrt (Matrix.diag (realFourierBlock S k) i).re)⁻¹ : ℂ))).map
        star := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hneg := congrFun (congrFun (realFourierBlock_neg_eq_map_star S k) i) i
    simp only [Matrix.map_apply, RCLike.star_def] at hneg
    simp [Matrix.diag_apply, hneg, RCLike.star_def]
  · simp [hij]

@[simp] theorem realFourierBlock_realFDiagSqrt {r s : ℕ} [NeZero s]
    (S : Tensor3 r r s ℝ) (k : Fin s) :
    realFourierBlock (realFDiagSqrt S) k =
      Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (Matrix.diag (realFourierBlock S k) i).re : ℂ) :=
  realFourierBlock_realInvFourierTensor (conj_symm_diag_sqrt S) k

@[simp] theorem realFourierBlock_realFDiagInvSqrt {r s : ℕ} [NeZero s]
    (S : Tensor3 r r s ℝ) (k : Fin s) :
    realFourierBlock (realFDiagInvSqrt S) k =
      Matrix.diagonal fun i : Fin r ↦
        ((Real.sqrt (Matrix.diag (realFourierBlock S k) i).re)⁻¹ : ℂ) :=
  realFourierBlock_realInvFourierTensor (conj_symm_diag_inv_sqrt S) k

theorem isTSymm_realFDiagSqrt {r s : ℕ} [NeZero s] (S : Tensor3 r r s ℝ) :
    IsTSymm (realFDiagSqrt S) := by
  refine isTSymm_realInvFourierTensor (conj_symm_diag_sqrt S) fun k ↦ ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [RCLike.star_def]
  · simp [hij, Ne.symm hij]

theorem isTSymm_realFDiagInvSqrt {r s : ℕ} [NeZero s] (S : Tensor3 r r s ℝ) :
    IsTSymm (realFDiagInvSqrt S) := by
  refine isTSymm_realInvFourierTensor (conj_symm_diag_inv_sqrt S) fun k ↦ ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [RCLike.star_def]
  · simp [hij, Ne.symm hij]

/-- When the Fourier frequency blocks of a real F-diagonal tensor `\mathscr{S}` are diagonal
with nonnegative real entries `\sigma_k`,
`\mathscr{S}^{1/2} \circledast \mathscr{S}^{1/2} = \mathscr{S}`. -/
theorem tProd_realFDiagSqrt_self {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℝ}
    {σ : Fin s → Fin r → ℝ}
    (hS : ∀ k : Fin s, realFourierBlock S k = Matrix.diagonal fun i ↦ (σ k i : ℂ))
    (hσ : ∀ (k : Fin s) (i : Fin r), 0 ≤ σ k i) :
    tProd (realFDiagSqrt S) (realFDiagSqrt S) = S := by
  refine eq_of_realFourierBlock_eq fun k ↦ ?_
  rw [realFourierBlock_tProd, realFourierBlock_realFDiagSqrt, Matrix.diagonal_mul_diagonal, hS k]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ k i)]

/-- When the Fourier frequency blocks of `\mathscr{S}` are diagonal with strictly positive real
entries `\sigma_k`, `\mathscr{S}^{1/2} \circledast \mathscr{S}^{-1/2} = \mathscr{I}`. -/
theorem tProd_realFDiagSqrt_realFDiagInvSqrt {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℝ}
    {σ : Fin s → Fin r → ℝ}
    (hS : ∀ k : Fin s, realFourierBlock S k = Matrix.diagonal fun i ↦ (σ k i : ℂ))
    (hσ : ∀ (k : Fin s) (i : Fin r), 0 < σ k i) :
    tProd (realFDiagSqrt S) (realFDiagInvSqrt S) = tId r s := by
  refine eq_of_realFourierBlock_eq fun k ↦ ?_
  rw [realFourierBlock_tProd, realFourierBlock_realFDiagSqrt, realFourierBlock_realFDiagInvSqrt,
    Matrix.diagonal_mul_diagonal, realFourierBlock_tId, hS k, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hne : (Real.sqrt (σ k i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hσ k i)).ne'
  simp [hne]

/-- When the Fourier frequency blocks of `\mathscr{S}` are diagonal with strictly positive real
entries `\sigma_k`, `\mathscr{S}^{-1/2} \circledast \mathscr{S}^{1/2} = \mathscr{I}`. -/
theorem tProd_realFDiagInvSqrt_realFDiagSqrt {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℝ}
    {σ : Fin s → Fin r → ℝ}
    (hS : ∀ k : Fin s, realFourierBlock S k = Matrix.diagonal fun i ↦ (σ k i : ℂ))
    (hσ : ∀ (k : Fin s) (i : Fin r), 0 < σ k i) :
    tProd (realFDiagInvSqrt S) (realFDiagSqrt S) = tId r s := by
  refine eq_of_realFourierBlock_eq fun k ↦ ?_
  rw [realFourierBlock_tProd, realFourierBlock_realFDiagSqrt, realFourierBlock_realFDiagInvSqrt,
    Matrix.diagonal_mul_diagonal, realFourierBlock_tId, hS k, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hne : (Real.sqrt (σ k i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hσ k i)).ne'
  simp [hne]

/-- A real square third-order tensor `T` (`s ≠ 0`) is T-invertible if and only if every Fourier
frequency block `realFourierBlock T k` is an invertible complex matrix. -/
theorem isTInvertible_iff_realFourierBlock_isUnit {n s : ℕ} [NeZero s] (T : Tensor3 n n s ℝ) :
    IsTInvertible T ↔ ∀ k : Fin s, IsUnit (realFourierBlock T k) := by
  refine ⟨fun ⟨B, hTB, hBT⟩ k ↦ ?_, fun h ↦ ?_⟩
  · have h1 : realFourierBlock T k * realFourierBlock B k = 1 := by
      simpa only [realFourierBlock_tProd, realFourierBlock_tId] using
        congrArg (fun X ↦ realFourierBlock X k) hTB
    have h2 : realFourierBlock B k * realFourierBlock T k = 1 := by
      simpa only [realFourierBlock_tProd, realFourierBlock_tId] using
        congrArg (fun X ↦ realFourierBlock X k) hBT
    exact ⟨⟨realFourierBlock T k, realFourierBlock B k, h1, h2⟩, rfl⟩
  · choose u hu using h
    let B : Fin s → Matrix (Fin n) (Fin n) ℂ := fun k ↦ ((u k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    have hB_sym : ∀ k : Fin s, B (-k) = (B k).map star := by
      intro k
      have hleft : (B k).map star * realFourierBlock T (-k) = 1 := by
        rw [realFourierBlock_neg_eq_map_star]
        have hmul : B k * realFourierBlock T k = 1 := by
          rw [← hu k]; exact Units.inv_mul (u k)
        change (B k).map (starRingEnd ℂ) * (realFourierBlock T k).map (starRingEnd ℂ) = 1
        rw [← Matrix.map_mul (f := starRingEnd ℂ), hmul]
        ext i j; simp [Matrix.one_apply]
      have hright : realFourierBlock T (-k) * B (-k) = 1 := by
        rw [← hu (-k)]; exact Units.mul_inv (u (-k))
      calc
        B (-k) = 1 * B (-k) := (Matrix.one_mul _).symm
        _ = ((B k).map star * realFourierBlock T (-k)) * B (-k) := by rw [hleft]
        _ = (B k).map star * (realFourierBlock T (-k) * B (-k)) := Matrix.mul_assoc _ _ _
        _ = (B k).map star := by rw [hright, Matrix.mul_one]
    refine ⟨realInvFourierTensor B, eq_of_realFourierBlock_eq fun k ↦ ?_,
      eq_of_realFourierBlock_eq fun k ↦ ?_⟩
    · rw [realFourierBlock_tProd, realFourierBlock_realInvFourierTensor hB_sym k,
        realFourierBlock_tId, ← hu k]
      exact Units.mul_inv (u k)
    · rw [realFourierBlock_tProd, realFourierBlock_realInvFourierTensor hB_sym k,
        realFourierBlock_tId, ← hu k]
      exact Units.inv_mul (u k)

/-- If every Fourier frequency block of a real tensor `T` is invertible, then `T` is
T-invertible. -/
theorem isTInvertible_of_realFourierBlock_isUnit {n s : ℕ} [NeZero s] {T : Tensor3 n n s ℝ}
    (h : ∀ k : Fin s, IsUnit (realFourierBlock T k)) : IsTInvertible T :=
  (isTInvertible_iff_realFourierBlock_isUnit T).mpr h

/-- Every T-orthogonal tensor is T-invertible. -/
theorem isTInvertible_of_isTOrthogonal {n s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] [One R]
    {U : Tensor3 n n s R} (hU : IsTOrthogonal U) : IsTInvertible U :=
  ⟨tTranspose U, hU.1, hU.2⟩

/-- The T-product of two T-invertible tensors is T-invertible. -/
theorem isTInvertible_tProd {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    {A B : Tensor3 n n s R} (hA : IsTInvertible A) (hB : IsTInvertible B) :
    IsTInvertible (tProd A B) := by
  obtain ⟨Ainv, hA1, hA2⟩ := hA
  obtain ⟨Binv, hB1, hB2⟩ := hB
  refine ⟨tProd Binv Ainv, ?_, ?_⟩
  · rw [tProd_assoc, ← tProd_assoc B, hB1, tId_tProd, hA1]
  · rw [tProd_assoc, ← tProd_assoc Ainv, hA2, tId_tProd, hB2]

/-! ### 4. Real symmetric PSD/PD T-SVD and Cholesky-type factorizations -/

private lemma posSemidef_map_ofReal_iff {ι : Type*} [Finite ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).PosSemidef ↔ M.PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hquad⟩ ↦ ⟨?_, fun x ↦ ?_⟩, fun ⟨hH, hquad⟩ ↦ ⟨?_, fun z ↦ ?_⟩⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j
  · have hq := hquad (fun p ↦ (x p : ℂ))
    have hdot :
        star (fun p : ι ↦ (x p : ℂ)) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ fun p : ι ↦ (x p : ℂ)) =
          ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Complex.ofReal_sum]
    rw [hdot] at hq
    exact Complex.zero_le_real.mp (by simpa using hq)
  · ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal (congrFun (congrFun hH i) j)
  · have hsymm : ∀ p q : ι, M q p = M p q := fun p q ↦ by
      simpa using congrFun (congrFun hH p) q
    have hdot :
        star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) =
          ((star (fun p ↦ (z p).re) ⬝ᵥ (M *ᵥ fun p ↦ (z p).re) +
            star (fun p ↦ (z p).im) ⬝ᵥ (M *ᵥ fun p ↦ (z p).im) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, star_trivial,
          Matrix.map_apply, Finset.mul_sum, Complex.re_sum, Complex.ofReal_add, Complex.add_re,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
          Matrix.map_apply, Finset.mul_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        have hskew :
            (∑ x : ι, ∑ x_1 : ι, (z x).re * (M x x_1 * (z x_1).im) -
              ∑ x : ι, ∑ x_1 : ι, (z x).im * (M x x_1 * (z x_1).re)) = 0 := by
          rw [sub_eq_zero]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hsymm p q]; ring
        calc
          ∑ x : ι, ∑ x_1 : ι,
              ((z x).re * (M x x_1 * (z x_1).im) + -(z x).im * (M x x_1 * (z x_1).re))
            = (∑ x : ι, ∑ x_1 : ι, (z x).re * (M x x_1 * (z x_1).im)) -
                ∑ x : ι, ∑ x_1 : ι, (z x).im * (M x x_1 * (z x_1).re) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun q _ ↦ by ring
          _ = 0 := hskew
    rw [hdot]
    have hnonneg :
        0 ≤ star (fun p ↦ (z p).re) ⬝ᵥ (M *ᵥ fun p ↦ (z p).re) +
          star (fun p ↦ (z p).im) ⬝ᵥ (M *ᵥ fun p ↦ (z p).im) :=
      add_nonneg (hquad (fun p ↦ (z p).re)) (hquad (fun p ↦ (z p).im))
    exact_mod_cast hnonneg

private lemma posSemidef_blockDiagRect_iff {ι α R : Type*} [DecidableEq ι] [Finite ι] [Finite α]
    [Ring R] [PartialOrder R] [StarRing R] [IsOrderedCancelAddMonoid R] (B : ι → Matrix α α R) :
    (Matrix.blockDiagRect B).PosSemidef ↔ ∀ k : ι, (B k).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hsub : (Matrix.blockDiagRect B).submatrix (fun i ↦ (k, i)) (fun i ↦ (k, i)) = B k := by
      ext i j; simp [Matrix.blockDiagRect_apply]
    rw [← hsub]
    exact h.submatrix fun i ↦ (k, i)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.blockDiagRect_conjTranspose]
      exact congrArg Matrix.blockDiagRect (funext fun k ↦ (h k).isHermitian)
    · have hdot :
          star z ⬝ᵥ (Matrix.blockDiagRect B *ᵥ z) =
            ∑ k : ι, star (fun i ↦ z (k, i)) ⬝ᵥ (B k *ᵥ fun i ↦ z (k, i)) := by
        rw [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [dotProduct, Pi.star_apply, Matrix.blockDiagRect_mulVec]
      rw [hdot]
      exact Finset.sum_nonneg fun k _ ↦ (h k).dotProduct_mulVec_nonneg (fun i ↦ z (k, i))

/-- The block-circulant matrix `\xi(W)` of a real third-order tensor `W` is positive semidefinite
if and only if every Fourier frequency block `realFourierBlock W k` is positive semidefinite. -/
theorem posSemidef_bcirc_iff_posSemidef_realFourierBlock {n s : ℕ} [NeZero s]
    (W : Tensor3 n n s ℝ) :
    (bcirc W).PosSemidef ↔ ∀ k : Fin s, (realFourierBlock W k).PosSemidef := by
  let U : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ :=
    Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
  have hU₂ : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_conjTranspose_mul_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hdft :
      U * bcirc (mapTensor3 Complex.ofReal W) * Uᴴ =
        Matrix.blockDiagRect (realFourierBlock W) := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      dft_kronecker_bcirc_mul_conjTranspose]
    rfl
  rw [← posSemidef_map_ofReal_iff (bcirc W), map_bcirc, ← posSemidef_blockDiagRect_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hdft]
    exact h.mul_mul_conjTranspose_same U
  · have hconj : (Uᴴ * Matrix.blockDiagRect (realFourierBlock W) * U).PosSemidef :=
      h.conjTranspose_mul_mul_same U
    rwa [← hdft, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂, Matrix.one_mul,
      Matrix.mul_assoc, hU₂, Matrix.mul_one] at hconj

private lemma isHermitian_realFourierBlockRe_of_isTSymm {n s : ℕ} {W : Tensor3 n n s ℝ}
    (hW : IsTSymm W) {k : Fin s} (hk : -k = k) :
    (realFourierBlockRe W k).IsHermitian := by
  have hH := isHermitian_realFourierBlock_of_isTSymm hW k
  rw [realFourierBlock_eq_map_ofReal_of_neg_eq W hk] at hH
  ext i j
  have hij := congrFun (congrFun hH i) j
  simpa [Matrix.conjTranspose_apply] using hij

private lemma conj_spectral_theorem_complex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {U : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℝ}
    (hspec : A = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) :
    A.map star =
      (U.map star) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U.map star)ᴴ := by
  have hUstar : (U.map star)ᴴ = (Uᴴ).map star := by
    ext i j; simp [Matrix.conjTranspose_apply, RCLike.star_def]
  have hD :
      Matrix.diagonal (fun i ↦ (d i : ℂ)) =
        (Matrix.diagonal (fun i ↦ (d i : ℂ))).map star := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.map_apply]
    split_ifs <;> simp [RCLike.star_def]
  calc
    A.map star
      = (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ).map star := congrArg (·.map star) hspec
    _ = (U.map star) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U.map star)ᴴ := by
        rw [matrix_map_mul_star, matrix_map_mul_star, ← hD, ← hUstar]

/-- **Symmetric PSD T-SVD of a T-symmetric positive semidefinite tensor**: if
`W : Tensor3 n n s ℝ` (`s ≠ 0`) is T-symmetric and `(bcirc W).PosSemidef`, then there exist real
`U S : Tensor3 n n s ℝ` and `eig : Fin s → Fin n → ℝ` such that `IsTOrthogonal U`, `IsFDiag S`,
`W = tProd (tProd U S) (tTranspose U)` (so `IsTSVD W U S U`),
`realFourierBlock S k = Matrix.diagonal (fun i ↦ (eig k i : ℂ))`, and `0 ≤ eig k i`. -/
theorem exists_real_tsvd_of_isTSymm_posSemidef {n s : ℕ} [NeZero s] {W : Tensor3 n n s ℝ}
    (hW : IsTSymm W) (hPSD : (bcirc W).PosSemidef) :
    ∃ (U S : Tensor3 n n s ℝ) (eig : Fin s → Fin n → ℝ),
      IsTOrthogonal U ∧ IsFDiag S ∧
        W = tProd (tProd U S) (tTranspose U) ∧
        (∀ (k : Fin s) (i : Fin n), 0 ≤ eig k i) ∧
        (∀ k : Fin s, eig (-k) = eig k) ∧
        ∀ k : Fin s, realFourierBlock S k = Matrix.diagonal fun i ↦ (eig k i : ℂ) := by
  have hPSD_blk : ∀ k : Fin s, (realFourierBlock W k).PosSemidef :=
    (posSemidef_bcirc_iff_posSemidef_realFourierBlock W).mp hPSD
  have hH_blk : ∀ k : Fin s, (realFourierBlock W k).IsHermitian :=
    isHermitian_realFourierBlock_of_isTSymm hW
  let Uf : Fin s → Matrix.unitaryGroup (Fin n) ℂ := fun k ↦
    if hk : -k = k then
      let hRk := isHermitian_realFourierBlockRe_of_isTSymm hW hk
      ⟨(hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal,
        ofReal_mem_unitaryGroup hRk.eigenvectorUnitary.2⟩
    else if (k : ℕ) < (-k : Fin s).val then
      (hH_blk k).eigenvectorUnitary
    else
      Matrix.UnitaryGroup.map_star (hH_blk (-k)).eigenvectorUnitary
  let ev : Fin s → Fin n → ℝ := fun k ↦
    if hk : -k = k then
      (isHermitian_realFourierBlockRe_of_isTSymm hW hk).eigenvalues
    else if (k : ℕ) < (-k : Fin s).val then
      (hH_blk k).eigenvalues
    else
      (hH_blk (-k)).eigenvalues
  have hspec : ∀ k : Fin s,
      realFourierBlock W k =
        (Uf k : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i ↦ (ev k i : ℂ)) *
          (Uf k : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    intro k
    dsimp only [Uf, ev]
    split_ifs with hk hlt
    · let hRk := isHermitian_realFourierBlockRe_of_isTSymm hW hk
      have hR_spec :
          realFourierBlockRe W k =
            (hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              Matrix.diagonal hRk.eigenvalues *
              (hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ :=
        hRk.spectral_theorem
      have hUstar :
          (((hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)ᴴ) =
            ((hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ).map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply, RCLike.star_def]
      have hD :
          Matrix.diagonal (fun i ↦ (hRk.eigenvalues i : ℂ)) =
            (Matrix.diagonal hRk.eigenvalues).map Complex.ofReal := by
        ext i j; simp only [Matrix.diagonal_apply, Matrix.map_apply]; split_ifs <;> simp
      calc
        realFourierBlock W k
          = (realFourierBlockRe W k).map Complex.ofReal :=
              realFourierBlock_eq_map_ofReal_of_neg_eq W hk
        _ = ((hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              Matrix.diagonal hRk.eigenvalues *
              (hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ).map Complex.ofReal :=
              congrArg (·.map Complex.ofReal) hR_spec
        _ = (hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *
              Matrix.diagonal (fun i ↦ (hRk.eigenvalues i : ℂ)) *
              (((hRk.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)ᴴ) := by
            rw [matrix_map_mul_ofReal, matrix_map_mul_ofReal, ← hD, ← hUstar]
    · exact (hH_blk k).spectral_theorem
    · have hneg_spec :
          realFourierBlock W (-k) =
            ((hH_blk (-k)).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.diagonal (fun i ↦ ((hH_blk (-k)).eigenvalues i : ℂ)) *
              ((hH_blk (-k)).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
        (hH_blk (-k)).spectral_theorem
      have hconj := conj_spectral_theorem_complex hneg_spec
      rw [← realFourierBlock_neg_eq_map_star W (-k), neg_neg] at hconj
      exact hconj
  have hnonneg : ∀ (k : Fin s) (i : Fin n), 0 ≤ ev k i := by
    intro k i
    dsimp only [ev]
    split_ifs with hk hlt
    · have hR_psd : (realFourierBlockRe W k).PosSemidef := by
        have h1 := hPSD_blk k
        rw [realFourierBlock_eq_map_ofReal_of_neg_eq W hk, posSemidef_map_ofReal_iff] at h1
        exact h1
      exact hR_psd.eigenvalues_nonneg i
    · exact (hPSD_blk k).eigenvalues_nonneg i
    · exact (hPSD_blk (-k)).eigenvalues_nonneg i
  have hU_sym : ∀ k : Fin s, (Uf (-k) : Matrix (Fin n) (Fin n) ℂ) =
      (Uf k : Matrix (Fin n) (Fin n) ℂ).map star := by
    intro k
    dsimp only [Uf]
    by_cases hk : -k = k
    · have hk' : -(-k) = -k := by simp [hk]
      rw [dite_eq_left hk', dite_eq_left hk]
      ext i j; simp [hk, RCLike.star_def]
    · have hk' : -(-k) ≠ -k := fun h ↦ hk (by rw [neg_neg] at h; exact h.symm)
      have hne_val : (k : ℕ) ≠ (-k : Fin s).val := fun h ↦ hk (Fin.ext h.symm)
      rw [dite_eq_right hk', dite_eq_right hk]
      by_cases hlt : (k : ℕ) < (-k : Fin s).val
      · have hnot : ¬ ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        rw [neg_neg]; rfl
      · have hlt' : ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        ext i j; simp
  have hev_sym : ∀ k : Fin s, ev (-k) = ev k := by
    intro k
    by_cases hk : -k = k
    · rw [hk]
    · dsimp only [ev]
      have hk' : -(-k) ≠ -k := fun h ↦ hk (by rw [neg_neg] at h; exact h.symm)
      have hne_val : (k : ℕ) ≠ (-k : Fin s).val := fun h ↦ hk (Fin.ext h.symm)
      rw [dite_eq_right hk', dite_eq_right hk]
      by_cases hlt : (k : ℕ) < (-k : Fin s).val
      · have hnot : ¬ ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        rw [neg_neg]
      · have hlt' : ((-k : Fin s) : ℕ) < (-(-k) : Fin s).val := by rw [neg_neg]; omega
        split_ifs
        rfl
  let D_c : Fin s → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    Matrix.diagonal fun i ↦ (ev k i : ℂ)
  have hD_sym : ∀ k : Fin s, D_c (-k) = (D_c k).map star := by
    intro k
    ext i j
    simp only [D_c, Matrix.diagonal_apply, Matrix.map_apply, hev_sym k]
    split_ifs <;> simp [RCLike.star_def]
  let U : Tensor3 n n s ℝ := realInvFourierTensor fun k ↦ (Uf k : Matrix (Fin n) (Fin n) ℂ)
  let S : Tensor3 n n s ℝ := realInvFourierTensor D_c
  refine ⟨U, S, ev,
    isTOrthogonal_realInvFourierTensor (fun k ↦ (Uf k).2) hU_sym,
    isFDiag_realInvFourierTensor fun k i j hij ↦ Matrix.diagonal_apply_ne _ hij,
    eq_of_realFourierBlock_eq fun k ↦ ?_,
    hnonneg,
    hev_sym,
    fun k ↦ realFourierBlock_realInvFourierTensor hD_sym k⟩
  rw [realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose,
    realFourierBlock_realInvFourierTensor hU_sym,
    realFourierBlock_realInvFourierTensor hD_sym]
  exact hspec k

/-- **Symmetric positive definite T-SVD of a T-symmetric positive definite tensor**: if
`W : Tensor3 n n s ℝ` (`s ≠ 0`) is T-symmetric and `(bcirc W).PosDef`, then the Fourier-domain
diagonal entries `\lambda_{k,i}` are strictly positive (`0 < \lambda_{k,i}`). -/
theorem exists_real_tsvd_of_isTSymm_posDef {n s : ℕ} [NeZero s] {W : Tensor3 n n s ℝ}
    (hW : IsTSymm W) (hPD : (bcirc W).PosDef) :
    ∃ (U S : Tensor3 n n s ℝ) (eig : Fin s → Fin n → ℝ),
      IsTOrthogonal U ∧ IsFDiag S ∧
        W = tProd (tProd U S) (tTranspose U) ∧
        (∀ (k : Fin s) (i : Fin n), 0 < eig k i) ∧
        (∀ k : Fin s, eig (-k) = eig k) ∧
        ∀ k : Fin s, realFourierBlock S k = Matrix.diagonal fun i ↦ (eig k i : ℂ) := by
  obtain ⟨U, S, ev, hU, hS, hW_eq, _, hev_sym, hS_blk⟩ :=
    exists_real_tsvd_of_isTSymm_posSemidef hW hPD.posSemidef
  have hPD_blk : ∀ k : Fin s, (realFourierBlock W k).PosDef :=
    (posDef_bcirc_iff_posDef_realFourierBlock W).mp hPD
  refine ⟨U, S, ev, hU, hS, hW_eq, fun k i ↦ ?_, hev_sym, hS_blk⟩
  have hblk_eq :
      realFourierBlock W k =
        realFourierBlock U k * Matrix.diagonal (fun j ↦ (ev k j : ℂ)) *
          (realFourierBlock U k)ᴴ := by
    have h1 := congrArg (fun X ↦ realFourierBlock X k) hW_eq
    rw [realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose,
      hS_blk k] at h1
    exact h1
  have hU_unit : realFourierBlock U k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    have hUU : realFourierBlock U k * (realFourierBlock U k)ᴴ = 1 := by
      simpa only [realFourierBlock_tProd, realFourierBlock_tTranspose, realFourierBlock_tId] using
        congrArg (fun X ↦ realFourierBlock X k) hU.1
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hUU
  have hU_inj : Function.Injective (realFourierBlock U k).mulVec := fun x y hxy ↦ by
    have hUU' : (realFourierBlock U k)ᴴ * realFourierBlock U k = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU_unit]
    have := congrArg ((realFourierBlock U k)ᴴ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hUU'] using this
  have hdiag_pd : (Matrix.diagonal fun j : Fin n ↦ (ev k j : ℂ)).PosDef := by
    have hconj :
        ((realFourierBlock U k)ᴴ * realFourierBlock W k * realFourierBlock U k).PosDef :=
      (hPD_blk k).conjTranspose_mul_mul_same hU_inj
    have hUU' : (realFourierBlock U k)ᴴ * realFourierBlock U k = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU_unit]
    rwa [hblk_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul,
      Matrix.mul_assoc, hUU', Matrix.mul_one] at hconj
  have hpos_c : (0 : ℂ) < (ev k i : ℂ) := by
    simpa using hdiag_pd.diag_pos (i := i)
  exact Complex.zero_lt_real.mp (by simpa using hpos_c)

/-- **Real Cholesky-type factorization of T-symmetric positive semidefinite tensors**: if
`W : Tensor3 n n s ℝ` (`s ≠ 0`) is T-symmetric with `(bcirc W).PosSemidef`, then
`\mathscr{W} = \mathscr{Z} \circledast \mathscr{Z}^\top` for some real tensor
`\mathscr{Z} = \mathscr{U} \circledast \mathscr{S}^{1/2} \in \mathbb{R}^{n \times n \times s}`. -/
theorem exists_real_factor_of_isTSymm_posSemidef {n s : ℕ} [NeZero s] {W : Tensor3 n n s ℝ}
    (hW : IsTSymm W) (hPSD : (bcirc W).PosSemidef) :
    ∃ Z : Tensor3 n n s ℝ, W = tProd Z (tTranspose Z) := by
  obtain ⟨U, S, ev, _, _, hW_eq, hnonneg, _, hS_blk⟩ :=
    exists_real_tsvd_of_isTSymm_posSemidef hW hPSD
  refine ⟨tProd U (realFDiagSqrt S), ?_⟩
  rw [tTranspose_tProd, isTSymm_realFDiagSqrt S, tProd_assoc,
    ← tProd_assoc (realFDiagSqrt S), tProd_realFDiagSqrt_self hS_blk hnonneg,
    ← tProd_assoc U, hW_eq]

/-- **Invertible real Cholesky-type factorization of T-symmetric positive definite tensors**: if
`W : Tensor3 n n s ℝ` (`s ≠ 0`) is T-symmetric with `(bcirc W).PosDef`, then
`\mathscr{W} = \mathscr{Z} \circledast \mathscr{Z}^\top` for a T-invertible real tensor
`\mathscr{Z} = \mathscr{U} \circledast \mathscr{S}^{1/2} \in \mathbb{R}^{n \times n \times s}`. -/
theorem exists_real_factor_of_isTSymm_posDef {n s : ℕ} [NeZero s] {W : Tensor3 n n s ℝ}
    (hW : IsTSymm W) (hPD : (bcirc W).PosDef) :
    ∃ Z : Tensor3 n n s ℝ, IsTInvertible Z ∧ W = tProd Z (tTranspose Z) := by
  obtain ⟨U, S, ev, hU, _, hW_eq, hpos, _, hS_blk⟩ :=
    exists_real_tsvd_of_isTSymm_posDef hW hPD
  have hS_inv : IsTInvertible (realFDiagSqrt S) :=
    ⟨realFDiagInvSqrt S, tProd_realFDiagSqrt_realFDiagInvSqrt hS_blk hpos,
      tProd_realFDiagInvSqrt_realFDiagSqrt hS_blk hpos⟩
  refine ⟨tProd U (realFDiagSqrt S),
    isTInvertible_tProd (isTInvertible_of_isTOrthogonal hU) hS_inv, ?_⟩
  rw [tTranspose_tProd, isTSymm_realFDiagSqrt S, tProd_assoc,
    ← tProd_assoc (realFDiagSqrt S),
    tProd_realFDiagSqrt_self hS_blk (fun k i ↦ (hpos k i).le),
    ← tProd_assoc U, hW_eq]

end Papers.arxiv_2504_14721

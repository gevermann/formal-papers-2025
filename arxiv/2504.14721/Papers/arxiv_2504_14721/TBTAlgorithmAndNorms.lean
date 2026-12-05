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

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import Papers.arxiv_2504_14721.RealTSVD

/-!
# T-Balanced Truncation Algorithm, Complexity Remarks, and TPDS $\mathcal{H}_\infty$ Norm

This module formalizes T-Balanced Truncation (T-BT, Algorithm 1 and Eqs. (9)–(10)), the parameter
count, non-block-circulant structure, and computational complexity comparisons (Remarks 1–2), TPDS
Schur stability, the TPDS transfer function $\mathscr{G}(z)$ (Definition 10), the TPDS
$\mathcal{H}_\infty$ norm $\|\mathscr{G}\|_\infty$ (Definition 11), and unitary discrete Fourier
transform operator-norm decoupling from Section III-A of `arXiv:2504.14721v1` under standard Lean
axioms.

## Main declarations

1. **T-BT Hankel tensor, balancing transformations, and reduced TPDS (Algorithm 1)**:
   `hankelFromFactors`, `tbtTransformP`, `tbtTransformQ`, `tbtReduce`,
   `tTranspose_tbtTransformQ_tProd_tbtTransformP`, `balanced_ctrlGramian_eq_S`,
   `balanced_obsGramian_eq_S`, `realFourierBlock_tbtReduce_A`, `realFourierBlock_tbtReduce_B`,
   `realFourierBlock_tbtReduce_C`.
2. **Parameter counts, structural non-representability, and complexity (Remarks 1–2)**:
   `tpdsParamCount`, `linearSystemParamCount`, `tpdsParamCount_eq_sum_tensor3ParamCount`,
   `tpdsParamCount_le_linearSystemParamCount`, `tpdsParamCount_lt_linearSystemParamCount`,
   `not_exists_state_equiv_of_not_dvd`, `exists_linearSystem_not_bcirc_tpds`,
   `tbtComplexity`, `btUnfoldedComplexity`, `tbtComplexity_le_two_mul_btUnfoldedComplexity`,
   `tbtComplexity_isBigO_btUnfoldedComplexity`.
3. **TPDS Schur stability, transfer function, $\mathcal{H}_\infty$ norm, and DFT decoupling**:
   `IsTPDSSchurStable`, `isTPDSSchurStable_iff_realFourierBlock`,
   `IsTPDSSchurStable.hasSummableCtrlGramian`, `IsTPDSSchurStable.hasSummableObsGramian`,
   `tpdsTransferFun`, `fourierBlock_tpdsTransferFun`,
   `IsTPDSSchurStable.isUnit_smul_one_sub_realFourierBlock`, `transferHInftyNorm`,
   `tpdsHInftyNorm`, `transferHInftyNorm_eq_hInftyNorm`, `opNorm_bcirc_eq_sup_fourierBlock`,
   `transferHInftyNorm_le_of_fourierBlock_le`, `transferHInftyNorm_eq_max_fourier`,
   `tpdsHInftyNorm_eq_max_fourier`.

## Source correspondence

- Section III-A, Eqs. (9)–(10) & Algorithm 1 (lines 357–402): `hankelFromFactors`,
  `tbtTransformP`, `tbtTransformQ`, `tbtReduce`, `tTranspose_tbtTransformQ_tProd_tbtTransformP`,
  `realFourierBlock_tbtReduce_A`, `realFourierBlock_tbtReduce_B`, `realFourierBlock_tbtReduce_C`.
- Section III-A, Remark 1 (`rm:1`, lines 406–408): `tpdsParamCount`, `linearSystemParamCount`,
  `tpdsParamCount_le_linearSystemParamCount`, `tpdsParamCount_lt_linearSystemParamCount`,
  `not_exists_state_equiv_of_not_dvd`, `exists_linearSystem_not_bcirc_tpds`.
- Section III-A, Remark 2 (lines 410–416): `tbtComplexity`, `btUnfoldedComplexity`,
  `tbtComplexity_le_two_mul_btUnfoldedComplexity`, `tbtComplexity_isBigO_btUnfoldedComplexity`.
- Section III-A, Definitions 10 & 11 (lines 421–435): `IsTPDSSchurStable`,
  `isTPDSSchurStable_iff_realFourierBlock`, `tpdsTransferFun`, `fourierBlock_tpdsTransferFun`,
  `transferHInftyNorm`, `tpdsHInftyNorm`, `transferHInftyNorm_eq_hInftyNorm`,
  `opNorm_bcirc_eq_sup_fourierBlock`, `transferHInftyNorm_eq_max_fourier`,
  `tpdsHInftyNorm_eq_max_fourier`.
-/

public section

open scoped BigOperators Kronecker Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. T-Balanced Truncation (Algorithm 1) and biorthogonality -/

/-- Hankel tensor `\mathscr{H} = \mathscr{Z}_{\text{o}}^\top \circledast \mathscr{Z}_{\text{c}}
\in R^{q \times p \times s}` formed from Gramian factors `\mathscr{Z}_{\text{c}}` and
`\mathscr{Z}_{\text{o}}`. -/
def hankelFromFactors {n p q s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (Zc : Tensor3 n p s R) (Zo : Tensor3 n q s R) : Tensor3 q p s R :=
  tProd (tTranspose Zo) Zc

theorem hankelFromFactors_def {n p q s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (Zc : Tensor3 n p s R) (Zo : Tensor3 n q s R) :
    hankelFromFactors Zc Zo = tProd (tTranspose Zo) Zc := by rfl

@[simp, grind =] theorem hankelFromFactors_apply {n p q s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (Zc : Tensor3 n p s R) (Zo : Tensor3 n q s R)
    (d : Fin s) (i : Fin q) (j : Fin p) :
    hankelFromFactors Zc Zo d i j = tProd (tTranspose Zo) Zc d i j := by rfl

theorem realFourierBlock_hankelFromFactors {n p q s : ℕ}
    (Zc : Tensor3 n p s ℝ) (Zo : Tensor3 n q s ℝ) (k : Fin s) :
    realFourierBlock (hankelFromFactors Zc Zo) k =
      (realFourierBlock Zo k)ᴴ * realFourierBlock Zc k := by
  rw [hankelFromFactors_def, realFourierBlock_tProd, realFourierBlock_tTranspose]

/-- Right T-BT balancing transformation tensor
`\mathscr{P} = \mathscr{Z}_{\text{c}} \circledast \mathscr{V} \circledast \mathscr{S}^{-1/2}
\in \mathbb{R}^{n \times r \times s}`. -/
noncomputable def tbtTransformP {n p r s : ℕ}
    (Zc : Tensor3 n p s ℝ) (V : Tensor3 p r s ℝ) (S : Tensor3 r r s ℝ) : Tensor3 n r s ℝ :=
  tProd (tProd Zc V) (realFDiagInvSqrt S)

theorem tbtTransformP_def {n p r s : ℕ}
    (Zc : Tensor3 n p s ℝ) (V : Tensor3 p r s ℝ) (S : Tensor3 r r s ℝ) :
    tbtTransformP Zc V S = tProd (tProd Zc V) (realFDiagInvSqrt S) := by rfl

@[simp, grind =] theorem tbtTransformP_apply {n p r s : ℕ}
    (Zc : Tensor3 n p s ℝ) (V : Tensor3 p r s ℝ) (S : Tensor3 r r s ℝ)
    (d : Fin s) (i : Fin n) (j : Fin r) :
    tbtTransformP Zc V S d i j = tProd (tProd Zc V) (realFDiagInvSqrt S) d i j := by rfl

/-- Left T-BT balancing transformation tensor
`\mathscr{Q} = \mathscr{Z}_{\text{o}} \circledast \mathscr{U} \circledast \mathscr{S}^{-1/2}
\in \mathbb{R}^{n \times r \times s}`. -/
noncomputable def tbtTransformQ {n q r s : ℕ}
    (Zo : Tensor3 n q s ℝ) (U : Tensor3 q r s ℝ) (S : Tensor3 r r s ℝ) : Tensor3 n r s ℝ :=
  tProd (tProd Zo U) (realFDiagInvSqrt S)

theorem tbtTransformQ_def {n q r s : ℕ}
    (Zo : Tensor3 n q s ℝ) (U : Tensor3 q r s ℝ) (S : Tensor3 r r s ℝ) :
    tbtTransformQ Zo U S = tProd (tProd Zo U) (realFDiagInvSqrt S) := by rfl

@[simp, grind =] theorem tbtTransformQ_apply {n q r s : ℕ}
    (Zo : Tensor3 n q s ℝ) (U : Tensor3 q r s ℝ) (S : Tensor3 r r s ℝ)
    (d : Fin s) (i : Fin n) (j : Fin r) :
    tbtTransformQ Zo U S d i j = tProd (tProd Zo U) (realFDiagInvSqrt S) d i j := by rfl

/-- Reduced input-output TPDS produced by Petrov–Galerkin T-product projection
`(\mathscr{Q}^\top \circledast \mathscr{A} \circledast \mathscr{P},
\mathscr{Q}^\top \circledast \mathscr{B}, \mathscr{C} \circledast \mathscr{P})`. -/
def tbtReduce {n m l r s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (P Q : Tensor3 n r s R) : TPDS r m l s R where
  A := tProd (tProd (tTranspose Q) sys.A) P
  B := tProd (tTranspose Q) sys.B
  C := tProd sys.C P

theorem tbtReduce_def {n m l r s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (P Q : Tensor3 n r s R) :
    tbtReduce sys P Q =
      { A := tProd (tProd (tTranspose Q) sys.A) P
        B := tProd (tTranspose Q) sys.B
        C := tProd sys.C P } := by rfl

@[simp, grind =] theorem tbtReduce_A {n m l r s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (sys : TPDS n m l s R) (P Q : Tensor3 n r s R) :
    (tbtReduce sys P Q).A = tProd (tProd (tTranspose Q) sys.A) P := by rfl

@[simp, grind =] theorem tbtReduce_B {n m l r s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (sys : TPDS n m l s R) (P Q : Tensor3 n r s R) :
    (tbtReduce sys P Q).B = tProd (tTranspose Q) sys.B := by rfl

@[simp, grind =] theorem tbtReduce_C {n m l r s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (sys : TPDS n m l s R) (P Q : Tensor3 n r s R) :
    (tbtReduce sys P Q).C = tProd sys.C P := by rfl

theorem realFourierBlock_tbtReduce_A {n m l r s : ℕ}
    (sys : TPDS n m l s ℝ) (P Q : Tensor3 n r s ℝ) (k : Fin s) :
    realFourierBlock (tbtReduce sys P Q).A k =
      (realFourierBlock Q k)ᴴ * realFourierBlock sys.A k * realFourierBlock P k := by
  rw [tbtReduce_A, realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose]

theorem realFourierBlock_tbtReduce_B {n m l r s : ℕ}
    (sys : TPDS n m l s ℝ) (P Q : Tensor3 n r s ℝ) (k : Fin s) :
    realFourierBlock (tbtReduce sys P Q).B k =
      (realFourierBlock Q k)ᴴ * realFourierBlock sys.B k := by
  rw [tbtReduce_B, realFourierBlock_tProd, realFourierBlock_tTranspose]

theorem realFourierBlock_tbtReduce_C {n m l r s : ℕ}
    (sys : TPDS n m l s ℝ) (P Q : Tensor3 n r s ℝ) (k : Fin s) :
    realFourierBlock (tbtReduce sys P Q).C k =
      realFourierBlock sys.C k * realFourierBlock P k := by
  rw [tbtReduce_C, realFourierBlock_tProd]

private lemma realFourierBlock_fdiag_eq_diagonal {r s : ℕ} {S : Tensor3 r r s ℝ}
    (hFDiag : IsFDiag S) (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (k : Fin s) :
    realFourierBlock S k = Matrix.diagonal fun i : Fin r ↦ ((realFourierBlock S k i i).re : ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact Complex.ext rfl (hS_re k i)
  · simp only [Matrix.diagonal_apply_ne _ hij, realFourierBlock_def, fourierBlock_apply,
      mapTensor3_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [hFDiag d i j hij, Complex.ofReal_zero, mul_zero]

private theorem tProd_realFDiagInvSqrt_mul_self {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℝ}
    (hFDiag : IsFDiag S)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) :
    tProd (realFDiagInvSqrt S) S = realFDiagSqrt S := by
  have hS_diag := realFourierBlock_fdiag_eq_diagonal hFDiag hS_re
  refine eq_of_realFourierBlock_eq fun k ↦ ?_
  rw [realFourierBlock_tProd, realFourierBlock_realFDiagInvSqrt,
    realFourierBlock_realFDiagSqrt, hS_diag k, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hpos := hS_pos k i
  rw [hS_diag k]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  exact (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpos).ne').mpr
    (Real.mul_self_sqrt hpos.le).symm

/-- **Biorthogonality of T-BT transformation tensors**: for a truncated T-SVD
`\mathscr{H} = \mathscr{Z}_{\text{o}}^\top \circledast \mathscr{Z}_{\text{c}} =
\mathscr{U} \circledast \mathscr{S} \circledast \mathscr{V}^\top` whose Fourier-domain
diagonal singular values are strictly positive, `\mathscr{Q}^\top \circledast \mathscr{P} =
\mathscr{I}_r`. -/
theorem tTranspose_tbtTransformQ_tProd_tbtTransformP {n p q r s : ℕ} [NeZero s]
    {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q r s ℝ} {S : Tensor3 r r s ℝ} {V : Tensor3 p r s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) :
    tProd (tTranspose (tbtTransformQ Zo U S)) (tbtTransformP Zc V S) = tId r s := by
  obtain ⟨hU, hV, hFDiag, hH⟩ := hTSVD
  have hProd :
      tProd (tTranspose (tbtTransformQ Zo U S)) (tbtTransformP Zc V S) =
        tProd (tProd (realFDiagInvSqrt S) S) (realFDiagInvSqrt S) := by
    refine eq_of_realFourierBlock_eq fun k ↦ ?_
    have hSinv_herm : (realFourierBlock (realFDiagInvSqrt S) k)ᴴ =
        realFourierBlock (realFDiagInvSqrt S) k := by
      rw [← realFourierBlock_tTranspose, isTSymm_realFDiagInvSqrt S]
    have hUk : (realFourierBlock U k)ᴴ * realFourierBlock U k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hU, realFourierBlock_tId]
    have hVk : (realFourierBlock V k)ᴴ * realFourierBlock V k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hV, realFourierBlock_tId]
    have hHk : (realFourierBlock Zo k)ᴴ * realFourierBlock Zc k =
        realFourierBlock U k * realFourierBlock S k * (realFourierBlock V k)ᴴ := by
      rw [← realFourierBlock_hankelFromFactors, hH, realFourierBlock_tProd, realFourierBlock_tProd,
        realFourierBlock_tTranspose]
    simp only [tbtTransformQ_def, tbtTransformP_def, realFourierBlock_tProd,
      realFourierBlock_tTranspose, hSinv_herm, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (realFourierBlock Zo k)ᴴ, hHk, Matrix.mul_assoc (realFourierBlock U k),
      Matrix.mul_assoc (realFourierBlock U k), ← Matrix.mul_assoc (realFourierBlock U k)ᴴ,
      hUk, Matrix.one_mul, Matrix.mul_assoc (realFourierBlock S k),
      ← Matrix.mul_assoc (realFourierBlock V k)ᴴ, hVk, Matrix.one_mul]
  rw [hProd, tProd_realFDiagInvSqrt_mul_self hFDiag hS_re hS_pos]
  exact tProd_realFDiagSqrt_realFDiagInvSqrt
    (realFourierBlock_fdiag_eq_diagonal hFDiag hS_re) hS_pos

/-- Under a full-order balancing transformation (`r = n`), the transformed controllability
Gramian `\mathscr{Q}^\top \circledast \mathscr{W}^{\text{c}} \circledast \mathscr{Q}` equals the
diagonal Hankel singular-value tensor `\tilde{\mathscr{S}}`. -/
theorem balanced_ctrlGramian_eq_S {n p q r s : ℕ} [NeZero s]
    {Wc : Tensor3 n n s ℝ} {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q r s ℝ} {S : Tensor3 r r s ℝ} {V : Tensor3 p r s ℝ}
    (hWc : Wc = tProd Zc (tTranspose Zc))
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) :
    tProd (tProd (tTranspose (tbtTransformQ Zo U S)) Wc)
      (tbtTransformQ Zo U S) = S := by
  obtain ⟨hU, hV, hFDiag, hH⟩ := hTSVD
  have hS_diag := realFourierBlock_fdiag_eq_diagonal hFDiag hS_re
  have hQZc :
      tProd (tTranspose (tbtTransformQ Zo U S)) Zc =
        tProd (realFDiagSqrt S) (tTranspose V) := by
    rw [← tProd_realFDiagInvSqrt_mul_self hFDiag hS_re hS_pos]
    refine eq_of_realFourierBlock_eq fun k ↦ ?_
    have hSinv_herm : (realFourierBlock (realFDiagInvSqrt S) k)ᴴ =
        realFourierBlock (realFDiagInvSqrt S) k := by
      rw [← realFourierBlock_tTranspose, isTSymm_realFDiagInvSqrt S]
    have hUk : (realFourierBlock U k)ᴴ * realFourierBlock U k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hU, realFourierBlock_tId]
    have hHk : (realFourierBlock Zo k)ᴴ * realFourierBlock Zc k =
        realFourierBlock U k * realFourierBlock S k * (realFourierBlock V k)ᴴ := by
      rw [← realFourierBlock_hankelFromFactors, hH, realFourierBlock_tProd, realFourierBlock_tProd,
        realFourierBlock_tTranspose]
    simp only [tbtTransformQ_def, realFourierBlock_tProd, realFourierBlock_tTranspose,
      hSinv_herm, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hHk, ← Matrix.mul_assoc (realFourierBlock U k)ᴴ,
      ← Matrix.mul_assoc (realFourierBlock U k)ᴴ, hUk, Matrix.one_mul]
  have hQuad :
      tProd (tProd (tTranspose (tbtTransformQ Zo U S)) Wc) (tbtTransformQ Zo U S) =
        tProd (realFDiagSqrt S) (realFDiagSqrt S) := by
    refine eq_of_realFourierBlock_eq fun k ↦ ?_
    have hSsqrt_herm : (realFourierBlock (realFDiagSqrt S) k)ᴴ =
        realFourierBlock (realFDiagSqrt S) k := by
      rw [← realFourierBlock_tTranspose, isTSymm_realFDiagSqrt S]
    have hVk : (realFourierBlock V k)ᴴ * realFourierBlock V k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hV, realFourierBlock_tId]
    have hQZc_k :
        (realFourierBlock (tbtTransformQ Zo U S) k)ᴴ * realFourierBlock Zc k =
          realFourierBlock (realFDiagSqrt S) k * (realFourierBlock V k)ᴴ := by
      simpa [realFourierBlock_tProd, realFourierBlock_tTranspose] using
        congrArg (fun T ↦ realFourierBlock T k) hQZc
    have hQZc_adj :
        (realFourierBlock Zc k)ᴴ * realFourierBlock (tbtTransformQ Zo U S) k =
          realFourierBlock V k * realFourierBlock (realFDiagSqrt S) k := by
      calc (realFourierBlock Zc k)ᴴ * realFourierBlock (tbtTransformQ Zo U S) k
          = ((realFourierBlock (tbtTransformQ Zo U S) k)ᴴ * realFourierBlock Zc k)ᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = (realFourierBlock (realFDiagSqrt S) k * (realFourierBlock V k)ᴴ)ᴴ := by rw [hQZc_k]
        _ = realFourierBlock V k * realFourierBlock (realFDiagSqrt S) k := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSsqrt_herm]
    simp only [hWc, realFourierBlock_tProd, realFourierBlock_tTranspose, Matrix.mul_assoc]
    rw [hQZc_adj, ← Matrix.mul_assoc (realFourierBlock (tbtTransformQ Zo U S) k)ᴴ, hQZc_k,
      Matrix.mul_assoc (realFourierBlock (realFDiagSqrt S) k),
      ← Matrix.mul_assoc (realFourierBlock V k)ᴴ, hVk, Matrix.one_mul]
  rw [hQuad]
  exact tProd_realFDiagSqrt_self hS_diag fun k i ↦ (hS_pos k i).le

/-- Under a full-order balancing transformation (`r = n`), the transformed observability
Gramian `\mathscr{P}^\top \circledast \mathscr{W}^{\text{o}} \circledast \mathscr{P}` equals the
diagonal Hankel singular-value tensor `\tilde{\mathscr{S}}`. -/
theorem balanced_obsGramian_eq_S {n p q r s : ℕ} [NeZero s]
    {Wo : Tensor3 n n s ℝ} {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q r s ℝ} {S : Tensor3 r r s ℝ} {V : Tensor3 p r s ℝ}
    (hWo : Wo = tProd Zo (tTranspose Zo))
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) :
    tProd (tProd (tTranspose (tbtTransformP Zc V S)) Wo)
      (tbtTransformP Zc V S) = S := by
  obtain ⟨hU, hV, hFDiag, hH⟩ := hTSVD
  have hS_diag := realFourierBlock_fdiag_eq_diagonal hFDiag hS_re
  have hPZo :
      tProd (tTranspose (tbtTransformP Zc V S)) Zo =
        tProd (realFDiagSqrt S) (tTranspose U) := by
    rw [← tProd_realFDiagInvSqrt_mul_self hFDiag hS_re hS_pos]
    refine eq_of_realFourierBlock_eq fun k ↦ ?_
    have hSinv_herm : (realFourierBlock (realFDiagInvSqrt S) k)ᴴ =
        realFourierBlock (realFDiagInvSqrt S) k := by
      rw [← realFourierBlock_tTranspose, isTSymm_realFDiagInvSqrt S]
    have hVk : (realFourierBlock V k)ᴴ * realFourierBlock V k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hV, realFourierBlock_tId]
    have hHk_adj : (realFourierBlock Zc k)ᴴ * realFourierBlock Zo k =
        realFourierBlock V k * realFourierBlock S k * (realFourierBlock U k)ᴴ := by
      have hHk : (realFourierBlock Zo k)ᴴ * realFourierBlock Zc k =
          realFourierBlock U k * realFourierBlock S k * (realFourierBlock V k)ᴴ := by
        rw [← realFourierBlock_hankelFromFactors, hH, realFourierBlock_tProd,
          realFourierBlock_tProd, realFourierBlock_tTranspose]
      have hS_herm : (realFourierBlock S k)ᴴ = realFourierBlock S k := by
        rw [hS_diag k]
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      calc (realFourierBlock Zc k)ᴴ * realFourierBlock Zo k
          = ((realFourierBlock Zo k)ᴴ * realFourierBlock Zc k)ᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = (realFourierBlock U k * realFourierBlock S k * (realFourierBlock V k)ᴴ)ᴴ := by
              rw [hHk]
        _ = realFourierBlock V k * realFourierBlock S k * (realFourierBlock U k)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS_herm,
                Matrix.mul_assoc]
    simp only [tbtTransformP_def, realFourierBlock_tProd, realFourierBlock_tTranspose,
      hSinv_herm, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hHk_adj, ← Matrix.mul_assoc (realFourierBlock V k)ᴴ,
      ← Matrix.mul_assoc (realFourierBlock V k)ᴴ, hVk, Matrix.one_mul]
  have hQuad :
      tProd (tProd (tTranspose (tbtTransformP Zc V S)) Wo) (tbtTransformP Zc V S) =
        tProd (realFDiagSqrt S) (realFDiagSqrt S) := by
    refine eq_of_realFourierBlock_eq fun k ↦ ?_
    have hSsqrt_herm : (realFourierBlock (realFDiagSqrt S) k)ᴴ =
        realFourierBlock (realFDiagSqrt S) k := by
      rw [← realFourierBlock_tTranspose, isTSymm_realFDiagSqrt S]
    have hUk : (realFourierBlock U k)ᴴ * realFourierBlock U k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hU, realFourierBlock_tId]
    have hPZo_k :
        (realFourierBlock (tbtTransformP Zc V S) k)ᴴ * realFourierBlock Zo k =
          realFourierBlock (realFDiagSqrt S) k * (realFourierBlock U k)ᴴ := by
      simpa [realFourierBlock_tProd, realFourierBlock_tTranspose] using
        congrArg (fun T ↦ realFourierBlock T k) hPZo
    have hPZo_adj :
        (realFourierBlock Zo k)ᴴ * realFourierBlock (tbtTransformP Zc V S) k =
          realFourierBlock U k * realFourierBlock (realFDiagSqrt S) k := by
      calc (realFourierBlock Zo k)ᴴ * realFourierBlock (tbtTransformP Zc V S) k
          = ((realFourierBlock (tbtTransformP Zc V S) k)ᴴ * realFourierBlock Zo k)ᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = (realFourierBlock (realFDiagSqrt S) k * (realFourierBlock U k)ᴴ)ᴴ := by rw [hPZo_k]
        _ = realFourierBlock U k * realFourierBlock (realFDiagSqrt S) k := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSsqrt_herm]
    simp only [hWo, realFourierBlock_tProd, realFourierBlock_tTranspose, Matrix.mul_assoc]
    rw [hPZo_adj, ← Matrix.mul_assoc (realFourierBlock (tbtTransformP Zc V S) k)ᴴ, hPZo_k,
      Matrix.mul_assoc (realFourierBlock (realFDiagSqrt S) k),
      ← Matrix.mul_assoc (realFourierBlock U k)ᴴ, hUk, Matrix.one_mul]
  rw [hQuad]
  exact tProd_realFDiagSqrt_self hS_diag fun k i ↦ (hS_pos k i).le

/-! ### 2. Parameter counts, structural non-representability, and complexity (Remarks 1–2) -/

/-- Total number of scalar parameters `(n ^ 2 + n * m + n * l) * s` in a TPDS of dimensions
`(n, m, l, s)`. -/
@[expose] def tpdsParamCount (n m l s : ℕ) : ℕ :=
  n ^ 2 * s + n * m * s + n * l * s

theorem tpdsParamCount_def (n m l s : ℕ) :
    tpdsParamCount n m l s = n ^ 2 * s + n * m * s + n * l * s := rfl

@[simp, grind =] theorem tpdsParamCount_apply (n m l s : ℕ) :
    tpdsParamCount n m l s = n ^ 2 * s + n * m * s + n * l * s := rfl

theorem tpdsParamCount_eq_sum_tensor3ParamCount (n m l s : ℕ) :
    tpdsParamCount n m l s =
      tensor3ParamCount n n s + tensor3ParamCount n m s + tensor3ParamCount l n s := by
  simp only [tpdsParamCount_def, tensor3ParamCount_def, sq]
  ring

/-- Total number of scalar parameters `n ^ 2 + n * m + n * l` in a discrete-time LTI system
of dimensions `(n, m, l)`. -/
@[expose] def linearSystemParamCount (n m l : ℕ) : ℕ :=
  n ^ 2 + n * m + n * l

theorem linearSystemParamCount_def (n m l : ℕ) :
    linearSystemParamCount n m l = n ^ 2 + n * m + n * l := rfl

@[simp, grind =] theorem linearSystemParamCount_apply (n m l : ℕ) :
    linearSystemParamCount n m l = n ^ 2 + n * m + n * l := rfl

/-- Parameter count comparison (Remark 1): truncating `k` singular tuples in T-BT uses at most
as many scalar parameters as truncating `k` singular values in standard BT on the unfolded LTI
system. -/
theorem tpdsParamCount_le_linearSystemParamCount {n m l k s : ℕ} (hs : 1 ≤ s) (hk : k ≤ n) :
    tpdsParamCount (n - k) m l s ≤ linearSystemParamCount (n * s - k) (m * s) (l * s) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hrs : r * s ≤ (k + r) * s - k := by
    rw [Nat.add_mul, Nat.sub_add_comm (Nat.le_mul_of_pos_right k hs)]
    exact Nat.le_add_left _ _
  have hr_le : r ≤ r * s := Nat.le_mul_of_pos_right _ (by omega)
  simp only [Nat.add_sub_cancel_left, tpdsParamCount_def, linearSystemParamCount_def, sq]
  have h1 : r * r * s ≤ ((k + r) * s - k) * ((k + r) * s - k) := by
    calc r * r * s
        = r * (r * s) := Nat.mul_assoc _ _ _
      _ ≤ ((k + r) * s - k) * ((k + r) * s - k) := Nat.mul_le_mul (hr_le.trans hrs) hrs
  have h2 : r * m * s ≤ ((k + r) * s - k) * (m * s) := by
    calc r * m * s
        = (r * s) * m := by ring
      _ ≤ ((k + r) * s - k) * (m * s) :=
        Nat.mul_le_mul hrs (Nat.le_mul_of_pos_right m (by omega))
  have h3 : r * l * s ≤ ((k + r) * s - k) * (l * s) := by
    calc r * l * s
        = (r * s) * l := by ring
      _ ≤ ((k + r) * s - k) * (l * s) :=
        Nat.mul_le_mul hrs (Nat.le_mul_of_pos_right l (by omega))
  omega

/-- Strict parameter reduction (Remark 1) whenever `s ≥ 2` and the reduced order `n - k > 0`. -/
theorem tpdsParamCount_lt_linearSystemParamCount {n m l k s : ℕ} (hs : 2 ≤ s) (hk : k < n) :
    tpdsParamCount (n - k) m l s < linearSystemParamCount (n * s - k) (m * s) (l * s) := by
  have hrs : (n - k) * s ≤ n * s - k := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right k (by omega)) (n * s)
  have hr_pos : 0 < n - k := by omega
  have hr_lt : n - k < (n - k) * s := by nlinarith
  simp only [tpdsParamCount_def, linearSystemParamCount_def, sq]
  have h1 : (n - k) * (n - k) * s < (n * s - k) * (n * s - k) := by
    calc (n - k) * (n - k) * s
        = (n - k) * ((n - k) * s) := Nat.mul_assoc _ _ _
      _ < ((n - k) * s) * ((n - k) * s) := Nat.mul_lt_mul_of_pos_right hr_lt (by nlinarith)
      _ ≤ (n * s - k) * (n * s - k) := Nat.mul_le_mul hrs hrs
  have h2 : (n - k) * m * s ≤ (n * s - k) * (m * s) := by
    calc (n - k) * m * s
        = ((n - k) * s) * m := by ring
      _ ≤ (n * s - k) * (m * s) :=
        Nat.mul_le_mul hrs (Nat.le_mul_of_pos_right m (by omega))
  have h3 : (n - k) * l * s ≤ (n * s - k) * (l * s) := by
    calc (n - k) * l * s
        = ((n - k) * s) * l := by ring
      _ ≤ (n * s - k) * (l * s) :=
        Nat.mul_le_mul hrs (Nat.le_mul_of_pos_right l (by omega))
  omega

/-- Dimension obstruction (Remark 1): when `s > 0` does not divide the truncation count `k`,
the unfolded reduced state space `Fin (n * s - k)` cannot even be isomorphic to `Fin s × Fin r`
for any reduced TPDS state dimension `r`. -/
theorem not_exists_state_equiv_of_not_dvd {n k s : ℕ} (hs : 0 < s) (hk : k ≤ n * s)
    (hndvd : ¬ s ∣ k) :
    ¬ ∃ (r : ℕ), Nonempty (Fin (n * s - k) ≃ Fin s × Fin r) := by
  rintro ⟨r, ⟨e⟩⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  have h1 := Nat.sub_add_cancel hk
  rw [Nat.mul_comm n s] at hcard h1
  have hr_le : r ≤ n := Nat.le_of_mul_le_mul_left (by omega : s * r ≤ s * n) hs
  apply hndvd
  refine ⟨n - r, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Structural obstruction (Remark 1): even when `s = 2` divides the reduced LTI state dimension
`2 = 2 * 1`, a reduced `2 × 2` LTI system need not have a block-circulant transition matrix
`\xi(\mathscr{A}_{\text{red}})`. -/
theorem exists_linearSystem_not_bcirc_tpds :
    ∃ sys : LinearSystem 2 2 2 ℝ,
      ∀ A_tpds : Tensor3 1 1 2 ℝ,
        Matrix.reindex (Equiv.prodUnique (Fin 2) (Fin 1))
          (Equiv.prodUnique (Fin 2) (Fin 1)) (bcirc A_tpds) ≠ sys.A := by
  refine ⟨⟨Matrix.diagonal ![1, 0], 1, 1⟩, fun A_tpds h ↦ ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  simp [Matrix.reindex_apply, Equiv.prodUnique] at h0 h1
  linarith

/-- Leading operation count of T-BT (Remark 2):
`(n ^ 2 + n * m + n * l) * s * log s + (n ^ 3 * s + n ^ 2 * m * s + n ^ 2 * l * s)`. -/
@[expose] noncomputable def tbtComplexity (n m l s : ℕ) : ℝ :=
  ((n ^ 2 + n * m + n * l : ℕ) : ℝ) * (s : ℝ) * Real.log s +
    ((n ^ 3 * s + n ^ 2 * m * s + n ^ 2 * l * s : ℕ) : ℝ)

theorem tbtComplexity_def (n m l s : ℕ) :
    tbtComplexity n m l s =
      ((n ^ 2 + n * m + n * l : ℕ) : ℝ) * (s : ℝ) * Real.log s +
        ((n ^ 3 * s + n ^ 2 * m * s + n ^ 2 * l * s : ℕ) : ℝ) := rfl

@[simp, grind =] theorem tbtComplexity_apply (n m l s : ℕ) :
    tbtComplexity n m l s =
      ((n ^ 2 + n * m + n * l : ℕ) : ℝ) * (s : ℝ) * Real.log s +
        ((n ^ 3 * s + n ^ 2 * m * s + n ^ 2 * l * s : ℕ) : ℝ) := rfl

/-- Leading operation count of standard BT on the unfolded LTI system (Remark 2):
`n ^ 3 * s ^ 3 + n ^ 2 * m * s ^ 3 + n ^ 2 * l * s ^ 3`. -/
@[expose] noncomputable def btUnfoldedComplexity (n m l s : ℕ) : ℝ :=
  ((n ^ 3 * s ^ 3 + n ^ 2 * m * s ^ 3 + n ^ 2 * l * s ^ 3 : ℕ) : ℝ)

theorem btUnfoldedComplexity_def (n m l s : ℕ) :
    btUnfoldedComplexity n m l s =
      ((n ^ 3 * s ^ 3 + n ^ 2 * m * s ^ 3 + n ^ 2 * l * s ^ 3 : ℕ) : ℝ) := rfl

@[simp, grind =] theorem btUnfoldedComplexity_apply (n m l s : ℕ) :
    btUnfoldedComplexity n m l s =
      ((n ^ 3 * s ^ 3 + n ^ 2 * m * s ^ 3 + n ^ 2 * l * s ^ 3 : ℕ) : ℝ) := rfl

/-- Explicit complexity domination (Remark 2): for all `n ≥ 1` and `s ≥ 1`, T-BT complexity is
bounded by `2 * btUnfoldedComplexity n m l s`. -/
theorem tbtComplexity_le_two_mul_btUnfoldedComplexity {n m l s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    tbtComplexity n m l s ≤ 2 * btUnfoldedComplexity n m l s := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hlog : Real.log s ≤ s := Real.log_le_self hs0
  have hnat1 : (n ^ 2 + n * m + n * l) * s * s ≤
      n ^ 3 * s ^ 3 + n ^ 2 * m * s ^ 3 + n ^ 2 * l * s ^ 3 := by
    have hns : n ^ 2 + n * m + n * l ≤ n ^ 3 + n ^ 2 * m + n ^ 2 * l := by
      have : n ^ 2 ≤ n ^ 3 := by nlinarith
      have : n * m ≤ n ^ 2 * m := by nlinarith
      have : n * l ≤ n ^ 2 * l := by nlinarith
      omega
    have hs23 : s * s ≤ s ^ 3 := by
      calc s * s = s ^ 2 * 1 := by ring
        _ ≤ s ^ 2 * s := Nat.mul_le_mul_left _ hs
        _ = s ^ 3 := by ring
    calc (n ^ 2 + n * m + n * l) * s * s
        = (n ^ 2 + n * m + n * l) * (s * s) := Nat.mul_assoc _ _ _
      _ ≤ (n ^ 3 + n ^ 2 * m + n ^ 2 * l) * s ^ 3 := Nat.mul_le_mul hns hs23
      _ = n ^ 3 * s ^ 3 + n ^ 2 * m * s ^ 3 + n ^ 2 * l * s ^ 3 := by ring
  have hnat2 : n ^ 3 * s + n ^ 2 * m * s + n ^ 2 * l * s ≤
      n ^ 3 * s ^ 3 + n ^ 2 * m * s ^ 3 + n ^ 2 * l * s ^ 3 := by
    have hs13 : s ≤ s ^ 3 := by
      calc s = s * 1 := by ring
        _ ≤ s * (s * s) := Nat.mul_le_mul_left s (Nat.mul_pos hs hs)
        _ = s ^ 3 := by ring
    have : n ^ 3 * s ≤ n ^ 3 * s ^ 3 := Nat.mul_le_mul_left _ hs13
    have : n ^ 2 * m * s ≤ n ^ 2 * m * s ^ 3 := Nat.mul_le_mul_left _ hs13
    have : n ^ 2 * l * s ≤ n ^ 2 * l * s ^ 3 := Nat.mul_le_mul_left _ hs13
    omega
  have hterm1 :
      ((n ^ 2 + n * m + n * l : ℕ) : ℝ) * (s : ℝ) * Real.log s ≤ btUnfoldedComplexity n m l s := by
    have hmul :
        ((n ^ 2 + n * m + n * l : ℕ) : ℝ) * (s : ℝ) * Real.log s ≤
          ((n ^ 2 + n * m + n * l : ℕ) : ℝ) * (s : ℝ) * (s : ℝ) := by
      gcongr
    have hcast :
        ((n ^ 2 + n * m + n * l : ℕ) : ℝ) * (s : ℝ) * (s : ℝ) ≤ btUnfoldedComplexity n m l s := by
      rw [btUnfoldedComplexity_def]
      exact_mod_cast hnat1
    exact hmul.trans hcast
  have hterm2 :
      ((n ^ 3 * s + n ^ 2 * m * s + n ^ 2 * l * s : ℕ) : ℝ) ≤ btUnfoldedComplexity n m l s := by
    rw [btUnfoldedComplexity_def]
    exact_mod_cast hnat2
  rw [tbtComplexity_def]
  linarith

/-- Asymptotic complexity bound (Remark 2): as `s → ∞`, T-BT complexity is
`O(btUnfoldedComplexity)`. -/
theorem tbtComplexity_isBigO_btUnfoldedComplexity {n m l : ℕ} (hn : 1 ≤ n) :
    (fun s : ℕ ↦ tbtComplexity n m l s) =O[Filter.atTop]
      (fun s : ℕ ↦ btUnfoldedComplexity n m l s) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have ht0 : 0 ≤ tbtComplexity n m l s := by
    rw [tbtComplexity_def]
    positivity
  have hb0 : 0 ≤ btUnfoldedComplexity n m l s := by
    rw [btUnfoldedComplexity_def]
    positivity
  rw [Real.norm_of_nonneg ht0, Real.norm_of_nonneg hb0]
  exact tbtComplexity_le_two_mul_btUnfoldedComplexity hn hs

/-! ### 3. TPDS Schur stability, transfer function, and $\mathcal{H}_\infty$ norm -/

/-- A real discrete-time TPDS is **Schur stable** if its unfolded block-circulant state
transition matrix `\xi(\mathscr{A})` is Schur stable (`\xi(\mathscr{A})^k \to 0`). -/
def IsTPDSSchurStable {n m l s : ℕ} (sys : TPDS n m l s ℝ) : Prop :=
  (bcirc sys.A).IsSchurStable

theorem isTPDSSchurStable_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    IsTPDSSchurStable sys ↔ (bcirc sys.A).IsSchurStable := Iff.rfl

@[simp, grind =] theorem isTPDSSchurStable_iff {n m l s : ℕ} {sys : TPDS n m l s ℝ} :
    IsTPDSSchurStable sys ↔ (bcirc sys.A).IsSchurStable := Iff.rfl

private lemma isUnit_blockDiagRect_iff {ι α R : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]
    [DecidableEq α] [Ring R] (B : ι → Matrix α α R) :
    IsUnit (Matrix.blockDiagRect B) ↔ ∀ k : ι, IsUnit (B k) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h
    let Vk : Matrix α α R := ((u⁻¹ : (Matrix (ι × α) (ι × α) R)ˣ) :
      Matrix (ι × α) (ι × α) R).submatrix (fun i ↦ (k, i)) (fun i ↦ (k, i))
    have hmul1 : B k * Vk = 1 := by
      ext i j
      have h1 := congrFun (congrFun u.mul_inv (k, i)) (k, j)
      rw [hu, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h1
      have hinner :
          (∑ x : ι, ∑ y : α,
            Matrix.blockDiagRect B (k, i) (x, y) *
              ((u⁻¹ : (Matrix (ι × α) (ι × α) R)ˣ) : Matrix (ι × α) (ι × α) R) (x, y) (k, j)) =
            ∑ y : α, B k i y * Vk y j := by
        rw [Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [Matrix.blockDiagRect_apply, Vk]
        · intro x _ hxk
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          simp [Matrix.blockDiagRect_apply, Ne.symm hxk]
        · intro hk_not
          exact absurd (Finset.mem_univ k) hk_not
      rw [hinner] at h1
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    have hmul2 : Vk * B k = 1 := by
      ext i j
      have h2 := congrFun (congrFun u.inv_mul (k, i)) (k, j)
      rw [hu, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h2
      have hinner :
          (∑ x : ι, ∑ y : α,
            ((u⁻¹ : (Matrix (ι × α) (ι × α) R)ˣ) : Matrix (ι × α) (ι × α) R) (k, i) (x, y) *
              Matrix.blockDiagRect B (x, y) (k, j)) =
            ∑ y : α, Vk i y * B k y j := by
        rw [Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [Matrix.blockDiagRect_apply, Vk]
        · intro x _ hxk
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          simp [Matrix.blockDiagRect_apply, hxk]
        · intro hk_not
          exact absurd (Finset.mem_univ k) hk_not
      rw [hinner] at h2
      simpa [Matrix.mul_apply, Matrix.one_apply] using h2
    exact ⟨⟨B k, Vk, hmul1, hmul2⟩, rfl⟩
  · choose u hu using h
    refine ⟨⟨Matrix.blockDiagRect B,
      Matrix.blockDiagRect fun k ↦ ((u k)⁻¹ : (Matrix α α R)ˣ), ?_, ?_⟩, rfl⟩
    · rw [Matrix.blockDiagRect_mul, ← Matrix.blockDiagRect_one]
      refine congrArg Matrix.blockDiagRect (funext fun k ↦ ?_)
      rw [← hu k]
      exact Units.mul_inv (u k)
    · rw [Matrix.blockDiagRect_mul, ← Matrix.blockDiagRect_one]
      refine congrArg Matrix.blockDiagRect (funext fun k ↦ ?_)
      rw [← hu k]
      exact Units.inv_mul (u k)

private lemma mem_spectrum_blockDiagRect_iff {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]
    [DecidableEq α] (B : ι → Matrix α α ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ (Matrix.blockDiagRect B) ↔ ∃ k : ι, μ ∈ spectrum ℂ (B k) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← Matrix.blockDiagRect_one,
    ← Matrix.blockDiagRect_smul, ← Matrix.blockDiagRect_sub, isUnit_blockDiagRect_iff]
  push Not
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]

/-- **Spectral characterization of TPDS Schur stability**: a real TPDS is Schur stable if and
only if every complex eigenvalue of every Fourier frequency block `\textbf{A}_k` lies strictly
inside the open unit disk. -/
theorem isTPDSSchurStable_iff_realFourierBlock {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) :
    IsTPDSSchurStable sys ↔
      ∀ k : Fin s, ∀ μ ∈ spectrum ℂ (realFourierBlock sys.A k), ‖μ‖ < 1 := by
  rw [isTPDSSchurStable_iff, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  let U : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ :=
    Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
  have hU_mul_Uh : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hUh_mul_U : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_conjTranspose_mul_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_mul_Uh, hUh_mul_U⟩, rfl⟩
  have hUh_unit : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hUh_mul_U, hU_mul_Uh⟩, rfl⟩
  have hspec_eq :
      spectrum ℂ ((bcirc sys.A).map Complex.ofRealHom) =
        spectrum ℂ (Matrix.blockDiagRect (realFourierBlock sys.A)) := by
    ext μ
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have hmap :
        (bcirc sys.A).map Complex.ofRealHom = bcirc (mapTensor3 Complex.ofReal sys.A) := by
      ext p q; rfl
    have hconj :
        μ • (1 : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ) -
            Matrix.blockDiagRect (realFourierBlock sys.A) =
          U * (μ • (1 : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ) -
            (bcirc sys.A).map Complex.ofRealHom) * Uᴴ := by
      rw [hmap, Matrix.mul_sub, Matrix.sub_mul, Algebra.mul_smul_comm, Matrix.mul_one,
        Algebra.smul_mul_assoc, hU_mul_Uh]
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        dft_kronecker_bcirc_mul_conjTranspose]
      rfl
    rw [hconj, not_iff_not]
    exact (hUh_unit.mul_right_iff.trans hU_unit.mul_left_iff).symm
  rw [hspec_eq]
  simp only [mem_spectrum_blockDiagRect_iff]
  exact ⟨fun h k μ hμ ↦ h μ ⟨k, hμ⟩, fun h μ ⟨k, hμ⟩ ↦ h k μ hμ⟩

/-- A Schur-stable real TPDS has an unconditionally entrywise summable controllability Gramian
series. -/
theorem IsTPDSSchurStable.hasSummableCtrlGramian {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (hA : IsTPDSSchurStable sys) : HasSummableCtrlGramian sys := by
  intro d i j
  have : NeZero s := ⟨(Fin.pos d).ne'⟩
  have hAt : (bcirc sys.A)ᵀ.IsSchurStable := (isTPDSSchurStable_iff.mp hA).transpose
  have hsum := hAt.summable_steinSeries (bcirc sys.B * (bcirc sys.B)ᵀ)
  have hentry := (Pi.summable.mp (Pi.summable.mp hsum (d, i))) (0, j)
  refine hentry.congr fun k ↦ ?_
  rw [← bcirc_col_zero (ctrlGramianTerm sys k) d i j, bcirc_ctrlGramianTerm,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- A Schur-stable real TPDS has an unconditionally entrywise summable observability Gramian
series. -/
theorem IsTPDSSchurStable.hasSummableObsGramian {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (hA : IsTPDSSchurStable sys) : HasSummableObsGramian sys := by
  intro d i j
  have : NeZero s := ⟨(Fin.pos d).ne'⟩
  have hsum := (isTPDSSchurStable_iff.mp hA).summable_steinSeries ((bcirc sys.C)ᵀ * bcirc sys.C)
  have hentry := (Pi.summable.mp (Pi.summable.mp hsum (d, i))) (0, j)
  refine hentry.congr fun k ↦ ?_
  rw [← bcirc_col_zero (obsGramianTerm sys k) d i j, bcirc_obsGramianTerm]
  simp only [Matrix.mul_assoc]

/-- Transfer function
`\mathscr{G}(z) = \mathscr{C} \circledast (z\mathscr{I} - \mathscr{A})^{-1} \circledast \mathscr{B}
\in \mathbb{C}^{l \times m \times s}` of a real input-output TPDS (Definition 10). -/
@[expose] noncomputable def tpdsTransferFun {n m l s : ℕ} (sys : TPDS n m l s ℝ) (z : ℂ) :
    Tensor3 l m s ℂ :=
  tProd
    (tProd (mapTensor3 Complex.ofReal sys.C)
      (tInv (z • (tId n s : Tensor3 n n s ℂ) - mapTensor3 Complex.ofReal sys.A)))
    (mapTensor3 Complex.ofReal sys.B)

theorem tpdsTransferFun_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) (z : ℂ) :
    tpdsTransferFun sys z =
      tProd
        (tProd (mapTensor3 Complex.ofReal sys.C)
          (tInv (z • (tId n s : Tensor3 n n s ℂ) - mapTensor3 Complex.ofReal sys.A)))
        (mapTensor3 Complex.ofReal sys.B) := rfl

@[simp, grind =] theorem tpdsTransferFun_apply {n m l s : ℕ} (sys : TPDS n m l s ℝ) (z : ℂ)
    (d : Fin s) (i : Fin l) (j : Fin m) :
    tpdsTransferFun sys z d i j =
      tProd
        (tProd (mapTensor3 Complex.ofReal sys.C)
          (tInv (z • (tId n s : Tensor3 n n s ℂ) - mapTensor3 Complex.ofReal sys.A)))
        (mapTensor3 Complex.ofReal sys.B) d i j := rfl

private lemma fourierBlock_smul {n m s : ℕ} (c : ℂ) (A : Tensor3 n m s ℂ) (k : Fin s) :
    fourierBlock (c • A) k = c • fourierBlock A k := by
  ext i j
  simp only [fourierBlock_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- Fourier-domain decoupling of the TPDS transfer function: when `z • 1 - \textbf{A}_k` is
invertible at every frequency `k`, `\textbf{G}_k(z) = \textbf{C}_k (z\textbf{I} - \textbf{A}_k)^{-1}
\textbf{B}_k`. -/
theorem fourierBlock_tpdsTransferFun {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {z : ℂ}
    (hz : ∀ k : Fin s, IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k))
    (k : Fin s) :
    fourierBlock (tpdsTransferFun sys z) k =
      realFourierBlock sys.C k *
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k)⁻¹ *
        realFourierBlock sys.B k := by
  let M : Tensor3 n n s ℂ :=
    z • (tId n s : Tensor3 n n s ℂ) - mapTensor3 Complex.ofReal sys.A
  have hM_blk : ∀ j : Fin s,
      fourierBlock M j = z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A j := fun j ↦ by
    simp [M, fourierBlock_sub, fourierBlock_smul, realFourierBlock_def]
  choose u hu using fun j ↦ hM_blk j ▸ hz j
  let Minv : Tensor3 n n s ℂ :=
    invFourierTensor fun j ↦ ((u j)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  have hMinv : IsTInverse M Minv := by
    refine ⟨eq_of_fourierBlock_eq fun j ↦ ?_, eq_of_fourierBlock_eq fun j ↦ ?_⟩
    · rw [fourierBlock_tProd, fourierBlock_invFourierTensor, fourierBlock_tId, ← hu j]
      exact Units.mul_inv (u j)
    · rw [fourierBlock_tProd, fourierBlock_invFourierTensor, fourierBlock_tId, ← hu j]
      exact Units.inv_mul (u j)
  have htInv_eq : tInv M = Minv := tInv_eq_of_isTInverse hMinv
  have hinv_blk :
      fourierBlock (tInv M) k =
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k)⁻¹ := by
    rw [htInv_eq, fourierBlock_invFourierTensor, ← hM_blk k, ← hu k]
    refine (Matrix.inv_eq_right_inv ?_).symm
    exact Units.mul_inv (u k)
  rw [tpdsTransferFun_def, fourierBlock_tProd, fourierBlock_tProd, ← realFourierBlock_def,
    ← realFourierBlock_def, hinv_blk]

/-- For a Schur-stable real TPDS, `z • 1 - \textbf{A}_k` is invertible at every frequency `k`
whenever `1 ≤ ‖z‖` (in particular on the unit circle `‖z‖ = 1`). -/
theorem IsTPDSSchurStable.isUnit_smul_one_sub_realFourierBlock {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hA : IsTPDSSchurStable sys) {z : ℂ} (hz : 1 ≤ ‖z‖) (k : Fin s) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k) := by
  by_contra hnu
  have hmem : z ∈ spectrum ℂ (realFourierBlock sys.A k) := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  exact not_lt_of_ge hz ((isTPDSSchurStable_iff_realFourierBlock sys).mp hA k z hmem)

/-- Continuous-frequency $\mathcal{H}_\infty$ norm of a discrete-time tensor transfer function
`G : ℂ → Tensor3 l m s ℂ` over `\omega \in (-\pi, \pi]`, defined via the spectral operator norm of
`\xi(\mathscr{G}(e^{j\omega}))` (Definition 11). -/
@[expose] noncomputable def transferHInftyNorm {l m s : ℕ} (G : ℂ → Tensor3 l m s ℂ) : ℝ :=
  sSup (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
    ‖(bcirc (G (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap‖)

theorem transferHInftyNorm_def {l m s : ℕ} (G : ℂ → Tensor3 l m s ℂ) :
    transferHInftyNorm G =
      sSup (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
        ‖(bcirc (G (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap‖) := rfl

@[simp, grind =] theorem transferHInftyNorm_apply {l m s : ℕ} (G : ℂ → Tensor3 l m s ℂ) :
    transferHInftyNorm G =
      sSup (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
        ‖(bcirc (G (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap‖) := rfl

/-- The $\mathcal{H}_\infty$ norm `\|\mathscr{G}\|_\infty` of a real input-output TPDS. -/
@[expose] noncomputable def tpdsHInftyNorm {n m l s : ℕ} (sys : TPDS n m l s ℝ) : ℝ :=
  transferHInftyNorm (tpdsTransferFun sys)

theorem tpdsHInftyNorm_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    tpdsHInftyNorm sys = transferHInftyNorm (tpdsTransferFun sys) := rfl

@[simp, grind =] theorem tpdsHInftyNorm_apply {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    tpdsHInftyNorm sys = transferHInftyNorm (tpdsTransferFun sys) := rfl

theorem transferHInftyNorm_nonneg {l m s : ℕ} (G : ℂ → Tensor3 l m s ℂ) :
    0 ≤ transferHInftyNorm G :=
  Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _

/-- By `2\pi`-periodicity of `\omega \mapsto e^{j\omega}`, the supremum over `(-\pi, \pi]` in
`transferHInftyNorm` coincides with the all-frequency `RobustControl.hInftyNorm`. -/
theorem transferHInftyNorm_eq_hInftyNorm {l m s : ℕ} (G : ℂ → Tensor3 l m s ℂ) :
    transferHInftyNorm G =
      RobustControl.hInftyNorm fun ω : ℝ ↦
        (bcirc (G (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap := by
  rw [transferHInftyNorm_def, RobustControl.hInftyNorm_def]
  refine congrArg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨ω, rfl⟩
    exact ⟨ω.1, rfl⟩
  · rintro _ ⟨ω, rfl⟩
    have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    let k : ℤ := ⌈(ω - Real.pi) / (2 * Real.pi)⌉
    have hceil1 : (ω - Real.pi) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
    have hceil2 : (k : ℝ) < (ω - Real.pi) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hmul1 : ω - Real.pi ≤ (k : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hceil1
    have hmul2 : (k : ℝ) * (2 * Real.pi) < ω + Real.pi := by
      have h := (lt_div_iff₀ h2pi).mp (show (k : ℝ) - 1 < (ω - Real.pi) / (2 * Real.pi) by
        linarith)
      linarith
    let ω₀ : ℝ := ω - (k : ℝ) * (2 * Real.pi)
    have hmem : ω₀ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by dsimp [ω₀]; linarith, by dsimp [ω₀]; linarith⟩
    refine ⟨⟨ω₀, hmem⟩, ?_⟩
    have hexp : Complex.exp (Complex.I * (ω₀ : ℂ)) = Complex.exp (Complex.I * (ω : ℂ)) := by
      have harg :
          Complex.I * (ω : ℂ) =
            Complex.I * (ω₀ : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
        dsimp [ω₀]
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hexp]

private lemma norm_toLp_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : Wᴴ * W = 1) (x : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.ofReal_inj]
  push_cast
  change (RCLike.ofReal (K := ℂ) ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖) ^ 2 =
    (RCLike.ofReal (K := ℂ) ‖x‖) ^ 2
  rw [← @inner_self_eq_norm_sq_to_K ℂ, ← @inner_self_eq_norm_sq_to_K ℂ,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm _ (star (WithLp.toLp 2 (W *ᵥ x.ofLp)).ofLp),
    dotProduct_comm x.ofLp (star x.ofLp)]
  change star (W *ᵥ x.ofLp) ⬝ᵥ (W *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hW, Matrix.vecMul_one]

private lemma opNorm_blockDiagRect_eq_sup {l m s : ℕ} [NeZero s]
    (B : Fin s → Matrix (Fin l) (Fin m) ℂ) :
    ‖(Matrix.blockDiagRect B).toEuclideanLin.toContinuousLinearMap‖ =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin s ↦
        ‖(B k).toEuclideanLin.toContinuousLinearMap‖ := by
  let N : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin s ↦
      ‖(B k).toEuclideanLin.toContinuousLinearMap‖
  have hN_nonneg : 0 ≤ N := by
    have ⟨k, hk⟩ := Finset.univ_nonempty (α := Fin s)
    exact (norm_nonneg _).trans (Finset.le_sup' (fun j : Fin s ↦
      ‖(B j).toEuclideanLin.toContinuousLinearMap‖) hk)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hN_nonneg fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hN_nonneg (norm_nonneg _))).mp ?_
    have hnorm_block :
        ‖(Matrix.blockDiagRect B).toEuclideanLin.toContinuousLinearMap x‖ ^ 2 =
          ∑ k : Fin s,
            ‖(B k).toEuclideanLin.toContinuousLinearMap
              (WithLp.toLp 2 fun j : Fin m ↦ x.ofLp (k, j))‖ ^ 2 := by
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.blockDiagRect_mulVec]
    have hnorm_x :
        ‖x‖ ^ 2 = ∑ k : Fin s, ‖WithLp.toLp 2 (fun j : Fin m ↦ x.ofLp (k, j))‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    rw [hnorm_block, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le :
        ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ N :=
      Finset.le_sup' (fun j : Fin s ↦ ‖(B j).toEuclideanLin.toContinuousLinearMap‖)
        (Finset.mem_univ k)
    have hvec_le :
        ‖(B k).toEuclideanLin.toContinuousLinearMap
            (WithLp.toLp 2 fun j : Fin m ↦ x.ofLp (k, j))‖ ≤
          N * ‖WithLp.toLp 2 (fun j : Fin m ↦ x.ofLp (k, j))‖ :=
      ((B k).toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hk_le (norm_nonneg _))
    calc
      ‖(B k).toEuclideanLin.toContinuousLinearMap
          (WithLp.toLp 2 fun j : Fin m ↦ x.ofLp (k, j))‖ ^ 2
        ≤ (N * ‖WithLp.toLp 2 (fun j : Fin m ↦ x.ofLp (k, j))‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hN_nonneg (norm_nonneg _))).mpr hvec_le
      _ = N ^ 2 * ‖WithLp.toLp 2 (fun j : Fin m ↦ x.ofLp (k, j))‖ ^ 2 := mul_pow _ _ _
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let x : EuclideanSpace ℂ (Fin s × Fin m) :=
      WithLp.toLp 2 fun p : Fin s × Fin m ↦ if p.1 = k then v.ofLp p.2 else 0
    have hx_norm : ‖x‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [x, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk_not
        exact absurd (Finset.mem_univ k) hk_not
    have hv_le :
        ‖(B k).toEuclideanLin.toContinuousLinearMap v‖ ≤
          ‖(Matrix.blockDiagRect B).toEuclideanLin.toContinuousLinearMap x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [x, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ k)).trans_eq' ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : (Matrix.blockDiagRect B *ᵥ fun p : Fin s × Fin m ↦
          if p.1 = k then v.ofLp p.2 else 0) (k, i) = (B k *ᵥ v.ofLp) i := by
        rw [Matrix.blockDiagRect_mulVec]
        simp
      rw [hrow]
    calc
      ‖(B k).toEuclideanLin.toContinuousLinearMap v‖
        ≤ ‖(Matrix.blockDiagRect B).toEuclideanLin.toContinuousLinearMap x‖ := hv_le
      _ ≤ ‖(Matrix.blockDiagRect B).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ :=
          (Matrix.blockDiagRect B).toEuclideanLin.toContinuousLinearMap.le_opNorm x
      _ = ‖(Matrix.blockDiagRect B).toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by
          rw [hx_norm]

/-- **Unitary DFT operator-norm decoupling**: because `\textbf{F}_s \otimes \textbf{I}` is
unitary, the spectral (`\ell^2 \to \ell^2`) operator norm of `\xi(\mathscr{M})` equals the
maximum spectral operator norm of its `s` Fourier frequency blocks `\textbf{M}_k`. -/
theorem opNorm_bcirc_eq_sup_fourierBlock {l m s : ℕ} [NeZero s] (M : Tensor3 l m s ℂ) :
    ‖(bcirc M).toEuclideanLin.toContinuousLinearMap‖ =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin s ↦
        ‖(fourierBlock M k).toEuclideanLin.toContinuousLinearMap‖ := by
  let Ul : Matrix (Fin s × Fin l) (Fin s × Fin l) ℂ :=
    Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)
  let Um : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ :=
    Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hUl : (Ulᴴ)ᴴ * Ulᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    simp only [Ul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hUm : Umᴴ * Um = 1 := by
    simp only [Um, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_conjTranspose_mul_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hUm' : Um * Umᴴ = 1 := by
    simp only [Um, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hbcirc_eq :
      bcirc M = Ulᴴ * Matrix.blockDiagRect (fourierBlock M) * Um := by
    dsimp only [Ul, Um]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact bcirc_eq_conjTranspose_dft_kronecker_mul_blockDiagRect M
  have hop_eq :
      ‖(bcirc M).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(Matrix.blockDiagRect (fourierBlock M)).toEuclideanLin.toContinuousLinearMap‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hvec :
          (bcirc M).toEuclideanLin.toContinuousLinearMap x =
            WithLp.toLp 2 (Ulᴴ *ᵥ (Matrix.blockDiagRect (fourierBlock M) *ᵥ (Um *ᵥ x.ofLp))) := by
        simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, hbcirc_eq, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hvec, norm_toLp_unitary_mulVec hUl]
      let y : EuclideanSpace ℂ (Fin s × Fin m) := WithLp.toLp 2 (Um *ᵥ x.ofLp)
      have hy : ‖y‖ = ‖x‖ := norm_toLp_unitary_mulVec hUm x
      calc
        ‖WithLp.toLp 2 (Matrix.blockDiagRect (fourierBlock M) *ᵥ (Um *ᵥ x.ofLp))‖
          = ‖(Matrix.blockDiagRect (fourierBlock M)).toEuclideanLin.toContinuousLinearMap y‖ := rfl
        _ ≤ ‖(Matrix.blockDiagRect (fourierBlock M)).toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ :=
            (Matrix.blockDiagRect (fourierBlock M)).toEuclideanLin.toContinuousLinearMap.le_opNorm y
        _ = ‖(Matrix.blockDiagRect (fourierBlock M)).toEuclideanLin.toContinuousLinearMap‖ *
              ‖x‖ := by
            rw [hy]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      let x : EuclideanSpace ℂ (Fin s × Fin m) := WithLp.toLp 2 (Umᴴ *ᵥ y.ofLp)
      have hUm_inv : (Umᴴ)ᴴ * Umᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
      have hx : ‖x‖ = ‖y‖ := norm_toLp_unitary_mulVec hUm_inv y
      have hvec :
          (bcirc M).toEuclideanLin.toContinuousLinearMap x =
            WithLp.toLp 2 (Ulᴴ *ᵥ (Matrix.blockDiagRect (fourierBlock M) *ᵥ y.ofLp)) := by
        have hmat : bcirc M *ᵥ (Umᴴ *ᵥ y.ofLp) =
            Ulᴴ *ᵥ (Matrix.blockDiagRect (fourierBlock M) *ᵥ y.ofLp) := by
          rw [hbcirc_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          refine congrArg (· *ᵥ y.ofLp) ?_
          rw [Matrix.mul_assoc _ Um, hUm', Matrix.mul_one]
        simp only [x, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, hmat]
      calc
        ‖(Matrix.blockDiagRect (fourierBlock M)).toEuclideanLin.toContinuousLinearMap y‖
          = ‖WithLp.toLp 2 (Matrix.blockDiagRect (fourierBlock M) *ᵥ y.ofLp)‖ := rfl
        _ = ‖WithLp.toLp 2 (Ulᴴ *ᵥ (Matrix.blockDiagRect (fourierBlock M) *ᵥ y.ofLp))‖ :=
            (norm_toLp_unitary_mulVec hUl _).symm
        _ = ‖(bcirc M).toEuclideanLin.toContinuousLinearMap x‖ := by rw [hvec]
        _ ≤ ‖(bcirc M).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ :=
            (bcirc M).toEuclideanLin.toContinuousLinearMap.le_opNorm x
        _ = ‖(bcirc M).toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ := by rw [hx]
  rw [hop_eq, opNorm_blockDiagRect_eq_sup]

/-- Uniform upper bound on `transferHInftyNorm G` from a uniform spectral operator-norm bound `c`
across all Fourier frequency blocks on the unit circle `‖z‖ = 1`. -/
theorem transferHInftyNorm_le_of_fourierBlock_le {l m s : ℕ} [NeZero s]
    {G : ℂ → Tensor3 l m s ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (k : Fin s) (z : ℂ), ‖z‖ = 1 →
      ‖(fourierBlock (G z) k).toEuclideanLin.toContinuousLinearMap‖ ≤ c) :
    transferHInftyNorm G ≤ c := by
  rw [transferHInftyNorm_def]
  refine Real.sSup_le ?_ hc
  rintro _ ⟨ω, rfl⟩
  dsimp only
  rw [opNorm_bcirc_eq_sup_fourierBlock]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ h k _ ?_
  simp [Complex.norm_exp_I_mul_ofReal]

/-- **Fourier-domain decoupling of the continuous $\mathcal{H}_\infty$ norm**: when each
frequency block has bounded operator norm on `(-\pi, \pi]`, `transferHInftyNorm G` equals the
maximum over `k \in \{0, \dots, s-1\}` of the single-frequency $\mathcal{H}_\infty$ norms. -/
theorem transferHInftyNorm_eq_max_fourier {l m s : ℕ} [NeZero s]
    (G : ℂ → Tensor3 l m s ℂ)
    (hbd : ∀ k : Fin s, BddAbove (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
      ‖LinearMap.toContinuousLinearMap
        (fourierBlock (G (Complex.exp (Complex.I * ω))) k).toEuclideanLin‖)) :
    transferHInftyNorm G =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin s ↦
        sSup (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
          ‖LinearMap.toContinuousLinearMap
            (fourierBlock (G (Complex.exp (Complex.I * ω))) k).toEuclideanLin‖) := by
  let f (k : Fin s) (ω : Set.Ioc (-Real.pi) Real.pi) : ℝ :=
    ‖LinearMap.toContinuousLinearMap
      (fourierBlock (G (Complex.exp (Complex.I * ω))) k).toEuclideanLin‖
  let S (k : Fin s) : ℝ := sSup (Set.range (f k))
  have hS_nonneg : ∀ k : Fin s, 0 ≤ S k := fun k ↦
    Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty S
  have hM_nonneg : 0 ≤ M := by
    have ⟨k, hk⟩ := Finset.univ_nonempty (α := Fin s)
    exact (hS_nonneg k).trans (Finset.le_sup' S hk)
  have hpt_le_M : ∀ ω : Set.Ioc (-Real.pi) Real.pi,
      ‖(bcirc (G (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap‖ ≤ M := by
    intro ω
    rw [opNorm_bcirc_eq_sup_fourierBlock]
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    exact (le_csSup (hbd k) ⟨ω, rfl⟩).trans (Finset.le_sup' S (Finset.mem_univ k))
  have hbdd_total : BddAbove (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
      ‖(bcirc (G (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap‖) :=
    ⟨M, by rintro _ ⟨ω, rfl⟩; exact hpt_le_M ω⟩
  refine le_antisymm ?_ ?_
  · rw [transferHInftyNorm_def]
    refine Real.sSup_le ?_ hM_nonneg
    rintro _ ⟨ω, rfl⟩
    exact hpt_le_M ω
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    refine Real.sSup_le ?_ (transferHInftyNorm_nonneg G)
    rintro _ ⟨ω, rfl⟩
    have h1 : f k ω ≤
        ‖(bcirc (G (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap‖ := by
      rw [opNorm_bcirc_eq_sup_fourierBlock]
      exact Finset.le_sup' (fun j : Fin s ↦ f j ω) (Finset.mem_univ k)
    exact h1.trans (le_csSup hbdd_total ⟨ω, rfl⟩)

/-- Boundedness of the frequency-block transfer matrix norm on `(-\pi, \pi]` for any
Schur-stable real TPDS. -/
theorem IsTPDSSchurStable.bddAbove_fourierBlock_tpdsTransferFun {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hA : IsTPDSSchurStable sys) (k : Fin s) :
    BddAbove (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
      ‖LinearMap.toContinuousLinearMap
        (fourierBlock (tpdsTransferFun sys (Complex.exp (Complex.I * ω))) k).toEuclideanLin‖) := by
  let F : ℝ → ℝ := fun ω ↦
    ‖LinearMap.toContinuousLinearMap
      (realFourierBlock sys.C k *
        (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          realFourierBlock sys.A k)⁻¹ *
        realFourierBlock sys.B k).toEuclideanLin‖
  have hcont : Continuous F := by
    have hM_cont :
        Continuous fun ω : ℝ ↦
          Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
            realFourierBlock sys.A k := by
      fun_prop
    have hdet_ne :
        ∀ ω : ℝ,
          (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
            realFourierBlock sys.A k).det ≠ 0 := by
      intro ω
      have hz : ‖Complex.exp (Complex.I * (ω : ℂ))‖ = 1 := by
        simp [Complex.norm_exp_I_mul_ofReal]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (hA.isUnit_smul_one_sub_realFourierBlock hz.ge k)).ne_zero
    have hinv_cont :
        Continuous fun ω : ℝ ↦
          (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
            realFourierBlock sys.A k)⁻¹ := by
      have heq :
          (fun ω : ℝ ↦
            (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
              realFourierBlock sys.A k)⁻¹) =
            fun ω : ℝ ↦
              ((Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
                realFourierBlock sys.A k).det)⁻¹ •
                (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
                  realFourierBlock sys.A k).adjugate := by
        ext ω
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      refine Continuous.smul (Continuous.inv₀ ?_ hdet_ne) ?_
      · exact hM_cont.matrix_det
      · exact hM_cont.matrix_adjugate
    have hG_cont :
        Continuous fun ω : ℝ ↦
          realFourierBlock sys.C k *
            (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin n) (Fin n) ℂ) -
              realFourierBlock sys.A k)⁻¹ *
            realFourierBlock sys.B k :=
      (continuous_const.matrix_mul hinv_cont).matrix_mul continuous_const
    let toCLM : Matrix (Fin l) (Fin m) ℂ →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin l)) :=
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.toEuclideanLin
        map_add' := fun M N ↦ by ext x i; simp [Matrix.toEuclideanLin]
        map_smul' := fun c M ↦ by ext x i; simp [Matrix.toEuclideanLin] }
    exact (toCLM.continuous_of_finiteDimensional.comp hG_cont).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨B, ?_⟩
  rintro _ ⟨ω, rfl⟩
  dsimp only
  have hz : ‖Complex.exp (Complex.I * (ω.1 : ℂ))‖ = 1 := by
    simp [Complex.norm_exp_I_mul_ofReal]
  rw [fourierBlock_tpdsTransferFun sys (hA.isUnit_smul_one_sub_realFourierBlock hz.ge) k]
  exact hB ⟨ω.1, Set.Ioc_subset_Icc_self ω.2, rfl⟩

/-- **Fourier-domain decoupling of `tpdsHInftyNorm`**: for any Schur-stable real TPDS,
`\|\mathscr{G}\|_\infty` equals the maximum over `k \in \{0, \dots, s-1\}` of the single-frequency
$\mathcal{H}_\infty$ norms of `\textbf{G}_k(e^{j\omega})`. -/
theorem tpdsHInftyNorm_eq_max_fourier {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hA : IsTPDSSchurStable sys) :
    tpdsHInftyNorm sys =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin s ↦
        sSup (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
          ‖LinearMap.toContinuousLinearMap
            (fourierBlock (tpdsTransferFun sys (Complex.exp (Complex.I * ω))) k).toEuclideanLin‖) :=
  transferHInftyNorm_eq_max_fourier (tpdsTransferFun sys)
    hA.bddAbove_fourierBlock_tpdsTransferFun

end Papers.arxiv_2504_14721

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

public import Papers.arxiv_2504_14721.DiscreteBTBound
public import Papers.arxiv_2504_14721.TBTAlgorithmAndNorms

/-!
# TPDS Similarity Transformations and Full T-BT Balancing

This module formalizes TPDS state-space similarity transformations, the full-order (`r = n`) T-BT
balancing transformation `tbtFullBalanceTransform`, two-sided T-invertibility of the balancing
matrices `(\mathscr{P}, \mathscr{Q}^\top)`, and preservation of transfer functions, Schur
stability, Gramians, controllability, and observability under both general T-invertible similarity
and full T-BT balancing from Section III-A of `arXiv:2504.14721v1` under standard Lean axioms.

## Main declarations

1. **TPDS similarity transformations and full balancing**: `tpdsSimilarityTransform`,
   `isTInverse_of_tProd_eq_tId`, `isTInvertible_tTranspose`, `IsTSVD.isTruncatedTSVD`,
   `tProd_tbtTransformP_tTranspose_tbtTransformQ`,
   `isTInverse_tbtTransformP_tTranspose_tbtTransformQ`, `tbtFullBalanceTransform`.
2. **Preservation under similarity and full balancing**: `tpdsTransferFun_similarity`,
   `isTPDSSchurStable_similarity`, `ctrlGramian_similarity`, `obsGramian_similarity`,
   `posDef_conj_of_tInverse`, `isTPDSControllable_similarity`, `isTPDSObservable_similarity`,
   `isTPDSSchurStable_tbtReduce_full`, `tpdsTransferFun_tbtReduce_full`,
   `ctrlGramian_tbtReduce_full`, `obsGramian_tbtReduce_full`, `isTPDSControllable_tbtReduce_full`,
   `isTPDSObservable_tbtReduce_full`.

## Source correspondence

- Section III-A, Eq. (10) & Proposition 4 proof setup (lines 375–381, 444–454):
  `tpdsSimilarityTransform`, `isTInverse_of_tProd_eq_tId`, `isTInvertible_tTranspose`,
  `IsTSVD.isTruncatedTSVD`, `tProd_tbtTransformP_tTranspose_tbtTransformQ`,
  `isTInverse_tbtTransformP_tTranspose_tbtTransformQ`, `tbtFullBalanceTransform`,
  `tpdsTransferFun_similarity`, `isTPDSSchurStable_similarity`, `ctrlGramian_similarity`,
  `obsGramian_similarity`, `posDef_conj_of_tInverse`, `isTPDSControllable_similarity`,
  `isTPDSObservable_similarity`, `isTPDSSchurStable_tbtReduce_full`,
  `tpdsTransferFun_tbtReduce_full`, `ctrlGramian_tbtReduce_full`, `obsGramian_tbtReduce_full`,
  `isTPDSControllable_tbtReduce_full`, `isTPDSObservable_tbtReduce_full`.
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. TPDS similarity transformations and full balancing -/

/-- State-space similarity transformation of a TPDS by tensors `T, Tinv : Tensor3 n n s R`,
producing `(Tinv ⊛ A ⊛ T, Tinv ⊛ B, C ⊛ T)`. -/
def tpdsSimilarityTransform {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (T Tinv : Tensor3 n n s R) : TPDS n m l s R where
  A := tProd (tProd Tinv sys.A) T
  B := tProd Tinv sys.B
  C := tProd sys.C T

theorem tpdsSimilarityTransform_def {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (T Tinv : Tensor3 n n s R) :
    tpdsSimilarityTransform sys T Tinv =
      { A := tProd (tProd Tinv sys.A) T
        B := tProd Tinv sys.B
        C := tProd sys.C T } := by rfl

@[simp, grind =] theorem tpdsSimilarityTransform_A {n m l s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (sys : TPDS n m l s R) (T Tinv : Tensor3 n n s R) :
    (tpdsSimilarityTransform sys T Tinv).A = tProd (tProd Tinv sys.A) T := by rfl

@[simp, grind =] theorem tpdsSimilarityTransform_B {n m l s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (sys : TPDS n m l s R) (T Tinv : Tensor3 n n s R) :
    (tpdsSimilarityTransform sys T Tinv).B = tProd Tinv sys.B := by rfl

@[simp, grind =] theorem tpdsSimilarityTransform_C {n m l s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (sys : TPDS n m l s R) (T Tinv : Tensor3 n n s R) :
    (tpdsSimilarityTransform sys T Tinv).C = tProd sys.C T := by rfl

theorem realFourierBlock_tpdsSimilarityTransform_A {n m l s : ℕ}
    (sys : TPDS n m l s ℝ) (T Tinv : Tensor3 n n s ℝ) (k : Fin s) :
    realFourierBlock (tpdsSimilarityTransform sys T Tinv).A k =
      realFourierBlock Tinv k * realFourierBlock sys.A k * realFourierBlock T k := by
  rw [tpdsSimilarityTransform_A, realFourierBlock_tProd, realFourierBlock_tProd]

theorem realFourierBlock_tpdsSimilarityTransform_B {n m l s : ℕ}
    (sys : TPDS n m l s ℝ) (T Tinv : Tensor3 n n s ℝ) (k : Fin s) :
    realFourierBlock (tpdsSimilarityTransform sys T Tinv).B k =
      realFourierBlock Tinv k * realFourierBlock sys.B k := by
  rw [tpdsSimilarityTransform_B, realFourierBlock_tProd]

theorem realFourierBlock_tpdsSimilarityTransform_C {n m l s : ℕ}
    (sys : TPDS n m l s ℝ) (T Tinv : Tensor3 n n s ℝ) (k : Fin s) :
    realFourierBlock (tpdsSimilarityTransform sys T Tinv).C k =
      realFourierBlock sys.C k * realFourierBlock T k := by
  rw [tpdsSimilarityTransform_C, realFourierBlock_tProd]

theorem tbtReduce_eq_tpdsSimilarityTransform {n m l s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (sys : TPDS n m l s R) (P Q : Tensor3 n n s R) :
    tbtReduce sys P Q = tpdsSimilarityTransform sys P (tTranspose Q) := by
  rw [tbtReduce_def, tpdsSimilarityTransform_def]

/-- For square third-order tensors over a commutative ring (`s ≠ 0`), any left T-inverse is a
two-sided T-inverse. -/
theorem isTInverse_of_tProd_eq_tId {n s : ℕ} [NeZero s] {R : Type*} [CommRing R]
    {T B : Tensor3 n n s R} (h : tProd B T = tId n s) : IsTInverse T B := by
  rw [isTInverse_iff_bcirc]
  have hBT : bcirc B * bcirc T = 1 := by
    simpa only [bcirc_tProd, bcirc_tId] using congrArg bcirc h
  exact ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin s × Fin n))).mp hBT, hBT⟩

/-- T-transposition preserves T-invertibility over a commutative semiring. -/
theorem isTInvertible_tTranspose {n s : ℕ} {R : Type*} [CommSemiring R]
    {A : Tensor3 n n s R} (h : IsTInvertible A) : IsTInvertible (tTranspose A) := by
  obtain ⟨B, hAB, hBA⟩ := h
  refine ⟨tTranspose B, ?_, ?_⟩
  · rw [← tTranspose_tProd, hBA, tTranspose_tId]
  · rw [← tTranspose_tProd, hAB, tTranspose_tId]

/-- Every full-size square real T-SVD also satisfies the truncated T-SVD predicate. -/
theorem IsTSVD.isTruncatedTSVD {n s : ℕ} {A U S V : Tensor3 n n s ℝ}
    (h : IsTSVD A U S V) : IsTruncatedTSVD A U S V :=
  ⟨h.1.hasTOrthogonalCols, h.2.1.hasTOrthogonalCols, isFDiag_iff_isFRectDiag.mpr h.2.2.1, h.2.2.2⟩

/-- Right-inverse identity for full-order (`r = n`) T-BT balancing transformations:
`\mathscr{P} \circledast \mathscr{Q}^\top = \mathscr{I}_n`. -/
theorem tProd_tbtTransformP_tTranspose_tbtTransformQ {n p q s : ℕ} [NeZero s]
    {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    tProd (tbtTransformP Zc V S) (tTranspose (tbtTransformQ Zo U S)) = tId n s :=
  (isTInverse_of_tProd_eq_tId (tTranspose_tbtTransformQ_tProd_tbtTransformP hTSVD hS_re hS_pos)).1

/-- Full-order (`r = n`) T-BT balancing yields a two-sided T-inverse pair
`(\mathscr{P}, \mathscr{Q}^\top)`. -/
theorem isTInverse_tbtTransformP_tTranspose_tbtTransformQ {n p q s : ℕ} [NeZero s]
    {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    IsTInverse (tbtTransformP Zc V S) (tTranspose (tbtTransformQ Zo U S)) :=
  isTInverse_of_tProd_eq_tId
    (tTranspose_tbtTransformQ_tProd_tbtTransformP hTSVD hS_re hS_pos)

/-- Full-order T-BT balancing transformation `tbtReduce sys \mathscr{P} \mathscr{Q}` formed from
Gramian factors `\mathscr{Z}_{\text{c}}, \mathscr{Z}_{\text{o}}` and a full-order T-SVD
`(\mathscr{U}, \mathscr{S}, \mathscr{V})`. -/
noncomputable def tbtFullBalanceTransform {n m l p q s : ℕ}
    (sys : TPDS n m l s ℝ) (Zc : Tensor3 n p s ℝ) (Zo : Tensor3 n q s ℝ)
    (U : Tensor3 q n s ℝ) (S : Tensor3 n n s ℝ) (V : Tensor3 p n s ℝ) : TPDS n m l s ℝ :=
  tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S)

theorem tbtFullBalanceTransform_def {n m l p q s : ℕ}
    (sys : TPDS n m l s ℝ) (Zc : Tensor3 n p s ℝ) (Zo : Tensor3 n q s ℝ)
    (U : Tensor3 q n s ℝ) (S : Tensor3 n n s ℝ) (V : Tensor3 p n s ℝ) :
    tbtFullBalanceTransform sys Zc Zo U S V =
      tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S) := by rfl

theorem tbtFullBalanceTransform_eq_tpdsSimilarityTransform {n m l p q s : ℕ}
    (sys : TPDS n m l s ℝ) (Zc : Tensor3 n p s ℝ) (Zo : Tensor3 n q s ℝ)
    (U : Tensor3 q n s ℝ) (S : Tensor3 n n s ℝ) (V : Tensor3 p n s ℝ) :
    tbtFullBalanceTransform sys Zc Zo U S V =
      tpdsSimilarityTransform sys (tbtTransformP Zc V S)
        (tTranspose (tbtTransformQ Zo U S)) := by
  rw [tbtFullBalanceTransform_def, tbtReduce_eq_tpdsSimilarityTransform]

@[simp, grind =] theorem tbtFullBalanceTransform_A {n m l p q s : ℕ}
    (sys : TPDS n m l s ℝ) (Zc : Tensor3 n p s ℝ) (Zo : Tensor3 n q s ℝ)
    (U : Tensor3 q n s ℝ) (S : Tensor3 n n s ℝ) (V : Tensor3 p n s ℝ) :
    (tbtFullBalanceTransform sys Zc Zo U S V).A =
      tProd (tProd (tTranspose (tbtTransformQ Zo U S)) sys.A) (tbtTransformP Zc V S) := by
  rw [tbtFullBalanceTransform_def, tbtReduce_A]

@[simp, grind =] theorem tbtFullBalanceTransform_B {n m l p q s : ℕ}
    (sys : TPDS n m l s ℝ) (Zc : Tensor3 n p s ℝ) (Zo : Tensor3 n q s ℝ)
    (U : Tensor3 q n s ℝ) (S : Tensor3 n n s ℝ) (V : Tensor3 p n s ℝ) :
    (tbtFullBalanceTransform sys Zc Zo U S V).B =
      tProd (tTranspose (tbtTransformQ Zo U S)) sys.B := by
  rw [tbtFullBalanceTransform_def, tbtReduce_B]

@[simp, grind =] theorem tbtFullBalanceTransform_C {n m l p q s : ℕ}
    (sys : TPDS n m l s ℝ) (Zc : Tensor3 n p s ℝ) (Zo : Tensor3 n q s ℝ)
    (U : Tensor3 q n s ℝ) (S : Tensor3 n n s ℝ) (V : Tensor3 p n s ℝ) :
    (tbtFullBalanceTransform sys Zc Zo U S V).C =
      tProd sys.C (tbtTransformP Zc V S) := by
  rw [tbtFullBalanceTransform_def, tbtReduce_C]

/-! ### 2. Preservation under T-invertible similarity and full balancing -/

private lemma fourierBlock_isUnit_of_isTInverse {n s : ℕ} [NeZero s]
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) (k : Fin s) :
    IsUnit (realFourierBlock T k) ∧ IsUnit (realFourierBlock Tinv k) ∧
      realFourierBlock T k * realFourierBlock Tinv k = 1 ∧
      realFourierBlock Tinv k * realFourierBlock T k = 1 ∧
      (realFourierBlock Tinv k)⁻¹ = realFourierBlock T k := by
  have h1 : realFourierBlock T k * realFourierBlock Tinv k = 1 := by
    rw [← realFourierBlock_tProd, hT.1, realFourierBlock_tId]
  have h2 : realFourierBlock Tinv k * realFourierBlock T k = 1 := by
    rw [← realFourierBlock_tProd, hT.2, realFourierBlock_tId]
  exact ⟨⟨⟨realFourierBlock T k, realFourierBlock Tinv k, h1, h2⟩, rfl⟩,
    ⟨⟨realFourierBlock Tinv k, realFourierBlock T k, h2, h1⟩, rfl⟩,
    h1, h2, Matrix.inv_eq_right_inv h2⟩

/-- Similarity transformation by a two-sided T-inverse pair preserves the TPDS transfer function
`\mathscr{G}(z)` at every frequency `z : ℂ` in the resolvent set. -/
theorem tpdsTransferFun_similarity {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) {z : ℂ}
    (hz : ∀ k : Fin s, IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k)) :
    tpdsTransferFun (tpdsSimilarityTransform sys T Tinv) z = tpdsTransferFun sys z := by
  let sys' := tpdsSimilarityTransform sys T Tinv
  have hz' : ∀ k : Fin s,
      IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys'.A k) := by
    intro k
    obtain ⟨hUT, hUTi, _, h2, _⟩ := fourierBlock_isUnit_of_isTInverse hT k
    have hconj : z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys'.A k =
        realFourierBlock Tinv k * (z • 1 - realFourierBlock sys.A k) * realFourierBlock T k := by
      simp only [sys', realFourierBlock_tpdsSimilarityTransform_A, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2]
    rw [hconj]
    exact (hUTi.mul (hz k)).mul hUT
  refine eq_of_fourierBlock_eq fun k ↦ ?_
  obtain ⟨_, hUTi, _, _, hinv⟩ := fourierBlock_isUnit_of_isTInverse hT k
  rw [fourierBlock_tpdsTransferFun sys' hz' k, fourierBlock_tpdsTransferFun sys hz k,
    ← ltiTransferMatrix_def, ← ltiTransferMatrix_def]
  simp only [sys', realFourierBlock_tpdsSimilarityTransform_A,
    realFourierBlock_tpdsSimilarityTransform_B, realFourierBlock_tpdsSimilarityTransform_C, ← hinv]
  exact ltiTransferMatrix_conj (realFourierBlock sys.A k) (realFourierBlock sys.B k)
    (realFourierBlock sys.C k) hUTi z

private lemma bcirc_pow_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Semiring R]
    (A T Tinv : Matrix ι ι R) (h1 : T * Tinv = 1) (h2 : Tinv * T = 1) (k : ℕ) :
    (Tinv * A * T) ^ k = Tinv * A ^ k * T := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (Tinv * A ^ k * T) * (Tinv * A * T)
        = Tinv * A ^ k * (T * Tinv) * A * T := by simp only [Matrix.mul_assoc]
      _ = Tinv * (A ^ k * A) * T := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Similarity transformation by a two-sided T-inverse pair preserves TPDS Schur stability. -/
theorem isTPDSSchurStable_similarity {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) :
    IsTPDSSchurStable (tpdsSimilarityTransform sys T Tinv) ↔ IsTPDSSchurStable sys := by
  have hbc := isTInverse_iff_bcirc.mp hT
  have hpow : ∀ k : ℕ,
      (bcirc (tpdsSimilarityTransform sys T Tinv).A) ^ k =
        bcirc Tinv * (bcirc sys.A) ^ k * bcirc T := fun k ↦ by
    rw [tpdsSimilarityTransform_A, bcirc_tProd, bcirc_tProd]
    exact bcirc_pow_conj (bcirc sys.A) (bcirc T) (bcirc Tinv) hbc.1 hbc.2 k
  have hpow_rev : ∀ k : ℕ,
      (bcirc sys.A) ^ k =
        bcirc T * (bcirc (tpdsSimilarityTransform sys T Tinv).A) ^ k * bcirc Tinv := fun k ↦ by
    calc (bcirc sys.A) ^ k
        = (bcirc T * bcirc Tinv) * (bcirc sys.A) ^ k * (bcirc T * bcirc Tinv) := by
            rw [hbc.1, Matrix.one_mul, Matrix.mul_one]
      _ = bcirc T * (bcirc Tinv * (bcirc sys.A) ^ k * bcirc T) * bcirc Tinv := by
            simp only [Matrix.mul_assoc]
      _ = bcirc T * (bcirc (tpdsSimilarityTransform sys T Tinv).A) ^ k * bcirc Tinv := by
            rw [hpow k]
  have ht : ∀ (L R : Matrix (Fin s × Fin n) (Fin s × Fin n) ℝ)
      {M : Matrix (Fin s × Fin n) (Fin s × Fin n) ℝ},
      Filter.Tendsto (fun k ↦ M ^ k) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k ↦ L * M ^ k * R) Filter.atTop (nhds 0) := by
    intro L R M hM
    have hc : Continuous (fun X : Matrix (Fin s × Fin n) (Fin s × Fin n) ℝ ↦ L * X * R) :=
      (continuous_const.mul continuous_id).mul continuous_const
    simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] using
      (hc.tendsto 0).comp hM
  simp only [isTPDSSchurStable_iff, Matrix.isSchurStable_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [← hpow_rev] using ht (bcirc T) (bcirc Tinv) h
  · simpa only [← hpow] using ht (bcirc Tinv) (bcirc T) h

private lemma tPow_conj {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (A T Tinv : Tensor3 n n s R) (h1 : tProd T Tinv = tId n s) (h2 : tProd Tinv T = tId n s)
    (k : ℕ) :
    tPow (tProd (tProd Tinv A) T) k = tProd (tProd Tinv (tPow A k)) T := by
  induction k with
  | zero => simp [tPow_zero, tProd_tId, h2]
  | succ k ih =>
    rw [tPow_succ, ih, tPow_succ]
    calc tProd (tProd (tProd Tinv (tPow A k)) T) (tProd (tProd Tinv A) T)
        = tProd (tProd Tinv (tPow A k)) (tProd (tProd T Tinv) (tProd A T)) := by
            simp only [tProd_assoc]
      _ = tProd (tProd Tinv (tProd (tPow A k) A)) T := by
            rw [h1, tId_tProd]; simp only [tProd_assoc]

theorem ctrlGramianTerm_similarity {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) (k : ℕ) :
    ctrlGramianTerm (tpdsSimilarityTransform sys T Tinv) k =
      tProd (tProd Tinv (ctrlGramianTerm sys k)) (tTranspose Tinv) := by
  rw [ctrlGramianTerm_eq_tProd_tTranspose, ctrlGramianTerm_eq_tProd_tTranspose,
    tpdsSimilarityTransform_A, tpdsSimilarityTransform_B, tPow_conj sys.A T Tinv hT.1 hT.2 k]
  have hM : tProd (tProd (tProd Tinv (tPow sys.A k)) T) (tProd Tinv sys.B) =
      tProd Tinv (tProd (tPow sys.A k) sys.B) := by
    calc tProd (tProd (tProd Tinv (tPow sys.A k)) T) (tProd Tinv sys.B)
        = tProd (tProd Tinv (tPow sys.A k)) (tProd (tProd T Tinv) sys.B) := by
            simp only [tProd_assoc]
      _ = tProd Tinv (tProd (tPow sys.A k) sys.B) := by rw [hT.1, tId_tProd, tProd_assoc]
  rw [hM, tTranspose_tProd]
  simp only [tProd_assoc]

theorem obsGramianTerm_similarity {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) (k : ℕ) :
    obsGramianTerm (tpdsSimilarityTransform sys T Tinv) k =
      tProd (tProd (tTranspose T) (obsGramianTerm sys k)) T := by
  rw [obsGramianTerm_eq_tTranspose_tProd, obsGramianTerm_eq_tTranspose_tProd,
    tpdsSimilarityTransform_A, tpdsSimilarityTransform_C, tPow_conj sys.A T Tinv hT.1 hT.2 k]
  have hN : tProd (tProd sys.C T) (tProd (tProd Tinv (tPow sys.A k)) T) =
      tProd (tProd sys.C (tPow sys.A k)) T := by
    calc tProd (tProd sys.C T) (tProd (tProd Tinv (tPow sys.A k)) T)
        = tProd (tProd sys.C (tProd (tProd T Tinv) (tPow sys.A k))) T := by
            simp only [tProd_assoc]
      _ = tProd (tProd sys.C (tPow sys.A k)) T := by rw [hT.1, tId_tProd]
  rw [hN, tTranspose_tProd]
  simp only [tProd_assoc]

private lemma summable_tProd_sandwich {n s : ℕ} (L R : Tensor3 n n s ℝ)
    {X : ℕ → Tensor3 n n s ℝ}
    (hX : ∀ (d : Fin s) (i j : Fin n), Summable (fun k ↦ X k d i j))
    (d : Fin s) (i j : Fin n) :
    Summable (fun k ↦ tProd (tProd L (X k)) R d i j) := by
  simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  exact summable_sum fun c _ ↦ summable_sum fun u _ ↦ summable_sum fun b _ ↦
    summable_sum fun v _ ↦ ((hX u v b).mul_left _).mul_right _

private lemma tProd_sandwich_tsum {n s : ℕ} (L R : Tensor3 n n s ℝ)
    {X : ℕ → Tensor3 n n s ℝ}
    (hX : ∀ (d : Fin s) (i j : Fin n), Summable (fun k ↦ X k d i j))
    (d : Fin s) (i j : Fin n) :
    tProd (tProd L (fun c ↦ Matrix.of fun a b ↦ ∑' k, X k c a b)) R d i j =
      ∑' k, tProd (tProd L (X k)) R d i j := by
  let g : Fin s → Fin s → Fin n → Fin n → ℕ → ℝ :=
    fun c u b v k ↦ L (d - c - u) i v * X k u v b * R c b j
  have hS : ∀ c u b v, Summable (g c u b v) :=
    fun c u b v ↦ ((hX u v b).mul_left _).mul_right _
  simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_mul]
  have hL : ∀ c u b v,
      L (d - c - u) i v * (∑' k, X k u v b) * R c b j = ∑' k, g c u b v k := fun c u b v ↦ by
    rw [← Summable.tsum_mul_left _ (hX u v b),
      ← Summable.tsum_mul_right _ ((hX u v b).mul_left _)]
  simp_rw [hL]
  rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun b _ ↦ (Summable.tsum_finsetSum fun v _ ↦ hS c u b v).symm]
  rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦
    (Summable.tsum_finsetSum fun b _ ↦ summable_sum fun v _ ↦ hS c u b v).symm]
  rw [Finset.sum_congr rfl fun c _ ↦
    (Summable.tsum_finsetSum fun u _ ↦
      summable_sum fun b _ ↦ summable_sum fun v _ ↦ hS c u b v).symm]
  exact (Summable.tsum_finsetSum fun c _ ↦ summable_sum fun u _ ↦
    summable_sum fun b _ ↦ summable_sum fun v _ ↦ hS c u b v).symm

private lemma tProd_tId_conj_ctrl {n s : ℕ} [NeZero s] {T Tinv : Tensor3 n n s ℝ}
    (h1 : tProd T Tinv = tId n s) (X : Tensor3 n n s ℝ) :
    tProd (tProd T (tProd (tProd Tinv X) (tTranspose Tinv))) (tTranspose T) = X := by
  calc tProd (tProd T (tProd (tProd Tinv X) (tTranspose Tinv))) (tTranspose T)
      = tProd (tProd (tProd T Tinv) X) (tProd (tTranspose Tinv) (tTranspose T)) := by
          simp only [tProd_assoc]
    _ = X := by rw [h1, ← tTranspose_tProd, h1, tId_tProd, tTranspose_tId, tProd_tId]

private lemma tProd_tId_conj_obs {n s : ℕ} [NeZero s] {T Tinv : Tensor3 n n s ℝ}
    (h1 : tProd T Tinv = tId n s) (X : Tensor3 n n s ℝ) :
    tProd (tProd (tTranspose Tinv) (tProd (tProd (tTranspose T) X) T)) Tinv = X := by
  calc tProd (tProd (tTranspose Tinv) (tProd (tProd (tTranspose T) X) T)) Tinv
      = tProd (tProd (tProd (tTranspose Tinv) (tTranspose T)) X) (tProd T Tinv) := by
          simp only [tProd_assoc]
    _ = X := by rw [← tTranspose_tProd, h1, tTranspose_tId, tId_tProd, tProd_tId]

theorem hasSummableCtrlGramian_similarity_iff {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) :
    HasSummableCtrlGramian (tpdsSimilarityTransform sys T Tinv) ↔
      HasSummableCtrlGramian sys := by
  refine ⟨fun h d i j ↦ ?_, fun h d i j ↦ ?_⟩
  · have hterm : ∀ k : ℕ, ctrlGramianTerm sys k =
        tProd (tProd T (ctrlGramianTerm (tpdsSimilarityTransform sys T Tinv) k))
          (tTranspose T) := fun k ↦ by
      rw [ctrlGramianTerm_similarity sys hT k, tProd_tId_conj_ctrl hT.1]
    simp_rw [hterm]
    exact summable_tProd_sandwich T (tTranspose T) h d i j
  · simp_rw [ctrlGramianTerm_similarity sys hT]
    exact summable_tProd_sandwich Tinv (tTranspose Tinv) h d i j

theorem hasSummableObsGramian_similarity_iff {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) :
    HasSummableObsGramian (tpdsSimilarityTransform sys T Tinv) ↔ HasSummableObsGramian sys := by
  refine ⟨fun h d i j ↦ ?_, fun h d i j ↦ ?_⟩
  · have hterm : ∀ k : ℕ, obsGramianTerm sys k =
        tProd (tProd (tTranspose Tinv) (obsGramianTerm (tpdsSimilarityTransform sys T Tinv) k))
          Tinv := fun k ↦ by
      rw [obsGramianTerm_similarity sys hT k, tProd_tId_conj_obs hT.1]
    simp_rw [hterm]
    exact summable_tProd_sandwich (tTranspose Tinv) Tinv h d i j
  · simp_rw [obsGramianTerm_similarity sys hT]
    exact summable_tProd_sandwich (tTranspose T) T h d i j

theorem ctrlGramian_similarity {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableCtrlGramian sys) {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) :
    ctrlGramian (tpdsSimilarityTransform sys T Tinv) =
      tProd (tProd Tinv (ctrlGramian sys)) (tTranspose Tinv) := by
  ext d i j
  rw [ctrlGramian_apply, tsum_congr fun k ↦
    congrFun (congrFun (congrFun (ctrlGramianTerm_similarity sys hT k) d) i) j,
    ← tProd_sandwich_tsum Tinv (tTranspose Tinv) h d i j]
  rfl

theorem obsGramian_similarity {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableObsGramian sys) {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) :
    obsGramian (tpdsSimilarityTransform sys T Tinv) =
      tProd (tProd (tTranspose T) (obsGramian sys)) T := by
  ext d i j
  rw [obsGramian_apply, tsum_congr fun k ↦
    congrFun (congrFun (congrFun (obsGramianTerm_similarity sys hT k) d) i) j,
    ← tProd_sandwich_tsum (tTranspose T) T h d i j]
  rfl

private lemma vecMul_injective_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [Semiring R] {A B : Matrix ι ι R} (hAB : A * B = 1) :
    Function.Injective A.vecMul := by
  intro x y hxy
  simpa [Matrix.vecMul_vecMul, hAB] using congrArg (· ᵥ* B) hxy

/-- Congruence transformation `\mathscr{L} \circledast \mathscr{W} \circledast \mathscr{L}^\top`
preserves positive definiteness of the block-circulant matrix whenever `\mathscr{L}` admits a
right T-inverse. -/
theorem posDef_conj_of_tInverse {n s : ℕ} [NeZero s] {W L R : Tensor3 n n s ℝ}
    (hLR : tProd L R = tId n s) (hW : (bcirc W).PosDef) :
    (bcirc (tProd (tProd L W) (tTranspose L))).PosDef := by
  have hmul : bcirc L * bcirc R = 1 := by
    simpa only [bcirc_tProd, bcirc_tId] using congrArg bcirc hLR
  have hinj : Function.Injective (bcirc L).vecMul := vecMul_injective_of_mul_eq_one hmul
  rw [bcirc_tProd, bcirc_tProd, bcirc_tTranspose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hW.mul_mul_conjTranspose_same hinj

/-- Similarity transformation by a two-sided T-inverse pair preserves TPDS controllability. -/
theorem isTPDSControllable_similarity {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) :
    IsTPDSControllable (tpdsSimilarityTransform sys T Tinv) ↔ IsTPDSControllable sys := by
  refine ⟨fun ⟨hs, hpd⟩ ↦ ?_, fun ⟨hs, hpd⟩ ↦ ?_⟩
  · have hs0 := (hasSummableCtrlGramian_similarity_iff sys hT).mp hs
    refine ⟨hs0, ?_⟩
    rw [← tProd_tId_conj_ctrl hT.1 (ctrlGramian sys), ← ctrlGramian_similarity hs0 hT]
    exact posDef_conj_of_tInverse hT.1 hpd
  · refine ⟨(hasSummableCtrlGramian_similarity_iff sys hT).mpr hs, ?_⟩
    rw [ctrlGramian_similarity hs hT]
    exact posDef_conj_of_tInverse hT.2 hpd

/-- Similarity transformation by a two-sided T-inverse pair preserves TPDS observability. -/
theorem isTPDSObservable_similarity {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ)
    {T Tinv : Tensor3 n n s ℝ} (hT : IsTInverse T Tinv) :
    IsTPDSObservable (tpdsSimilarityTransform sys T Tinv) ↔ IsTPDSObservable sys := by
  refine ⟨fun ⟨hs, hpd⟩ ↦ ?_, fun ⟨hs, hpd⟩ ↦ ?_⟩
  · have hs0 := (hasSummableObsGramian_similarity_iff sys hT).mp hs
    refine ⟨hs0, ?_⟩
    have hconjTinv : tProd (tTranspose Tinv) (tTranspose T) = tId n s := by
      rw [← tTranspose_tProd, hT.1, tTranspose_tId]
    rw [← tProd_tId_conj_obs hT.1 (obsGramian sys), ← obsGramian_similarity hs0 hT,
      ← tTranspose_tTranspose Tinv]
    simpa only [tTranspose_tTranspose] using posDef_conj_of_tInverse hconjTinv hpd
  · refine ⟨(hasSummableObsGramian_similarity_iff sys hT).mpr hs, ?_⟩
    rw [obsGramian_similarity hs hT]
    have hconjT : tProd (tTranspose T) (tTranspose Tinv) = tId n s := by
      rw [← tTranspose_tProd, hT.2, tTranspose_tId]
    simpa only [tTranspose_tTranspose] using posDef_conj_of_tInverse hconjT hpd

/-- Full-order (`r = n`) T-BT balancing preserves TPDS Schur stability. -/
theorem isTPDSSchurStable_tbtReduce_full {n m l p q s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    IsTPDSSchurStable (tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S)) ↔
      IsTPDSSchurStable sys := by
  rw [tbtReduce_eq_tpdsSimilarityTransform]
  exact isTPDSSchurStable_similarity sys
    (isTInverse_tbtTransformP_tTranspose_tbtTransformQ hTSVD hS_re hS_pos)

/-- Full-order (`r = n`) T-BT balancing preserves the TPDS transfer function on the resolvent
set. -/
theorem tpdsTransferFun_tbtReduce_full {n m l p q s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) {z : ℂ}
    (hz : ∀ k : Fin s, IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k)) :
    tpdsTransferFun (tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S)) z =
      tpdsTransferFun sys z := by
  rw [tbtReduce_eq_tpdsSimilarityTransform]
  exact tpdsTransferFun_similarity sys
    (isTInverse_tbtTransformP_tTranspose_tbtTransformQ hTSVD hS_re hS_pos) hz

/-- Under full-order (`r = n`) T-BT balancing, the controllability Gramian equals `\mathscr{S}`. -/
theorem ctrlGramian_tbtReduce_full {n m l p q s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hsum : HasSummableCtrlGramian sys)
    {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hZc : ctrlGramian sys = tProd Zc (tTranspose Zc))
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    ctrlGramian (tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S)) = S := by
  rw [tbtReduce_eq_tpdsSimilarityTransform,
    ctrlGramian_similarity hsum
      (isTInverse_tbtTransformP_tTranspose_tbtTransformQ hTSVD hS_re hS_pos),
    tTranspose_tTranspose]
  exact balanced_ctrlGramian_eq_S hZc hTSVD hS_re hS_pos

/-- Under full-order (`r = n`) T-BT balancing, the observability Gramian equals `\mathscr{S}`. -/
theorem obsGramian_tbtReduce_full {n m l p q s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hsum : HasSummableObsGramian sys)
    {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hZo : obsGramian sys = tProd Zo (tTranspose Zo))
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    obsGramian (tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S)) = S := by
  rw [tbtReduce_eq_tpdsSimilarityTransform,
    obsGramian_similarity hsum
      (isTInverse_tbtTransformP_tTranspose_tbtTransformQ hTSVD hS_re hS_pos)]
  exact balanced_obsGramian_eq_S hZo hTSVD hS_re hS_pos

/-- Full-order (`r = n`) T-BT balancing preserves TPDS controllability. -/
theorem isTPDSControllable_tbtReduce_full {n m l p q s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    IsTPDSControllable (tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S)) ↔
      IsTPDSControllable sys := by
  rw [tbtReduce_eq_tpdsSimilarityTransform]
  exact isTPDSControllable_similarity sys
    (isTInverse_tbtTransformP_tTranspose_tbtTransformQ hTSVD hS_re hS_pos)

/-- Full-order (`r = n`) T-BT balancing preserves TPDS observability. -/
theorem isTPDSObservable_tbtReduce_full {n m l p q s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {Zc : Tensor3 n p s ℝ} {Zo : Tensor3 n q s ℝ}
    {U : Tensor3 q n s ℝ} {S : Tensor3 n n s ℝ} {V : Tensor3 p n s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    IsTPDSObservable (tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S)) ↔
      IsTPDSObservable sys := by
  rw [tbtReduce_eq_tpdsSimilarityTransform]
  exact isTPDSObservable_similarity sys
    (isTInverse_tbtTransformP_tTranspose_tbtTransformQ hTSVD hS_re hS_pos)

end Papers.arxiv_2504_14721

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

public import Papers.arxiv_2504_14721.SimilarityBalancing

/-!
# Truncated T-Balanced Truncation, $\mathcal{H}_\infty$ Error Bound, and Proof Errata Witnesses

This module formalizes truncated T-BT subsystems and Stein uniqueness, stability preservation under
truncation, Proposition 4 (the T-BT $\mathcal{H}_\infty$ error bound), and concrete counterexample
witnesses for the two algebraic errata in the source proof of Proposition 4 in `arXiv:2504.14721v1`
under standard Lean axioms.

## Main declarations

1. **Truncated subsystems, Stein uniqueness, and truncated stability**: `submatrixTensor`,
   `tpdsPrefix`, `realFDiagInvSqrt_submatrix_castAdd`, `tbtTransformP_submatrix_castAdd`,
   `tbtTransformQ_submatrix_castAdd`, `tbtReduce_submatrix_castAdd`,
   `tbtReduce_trunc_eq_tpdsPrefix_full`, `isTPDSSchurStable_tpdsPrefix_of_balanced`,
   `posSemidef_realFourierBlock_tpdsPrefix_ctrl_lyapunov`,
   `posSemidef_realFourierBlock_tpdsPrefix_obs_lyapunov`,
   `ctrlGramian_eq_of_satisfiesCtrlTLyapunov`, `obsGramian_eq_of_satisfiesObsTLyapunov`,
   `isTPDSControllable_of_satisfiesCtrlTLyapunov_posDef`,
   `isTPDSObservable_of_satisfiesObsTLyapunov_posDef`, `isTPDSSchurStable_tbtReduce_trunc`.
2. **Existence of balanced T-SVD and Proposition 4 ($\mathcal{H}_\infty$ error bound)**:
   `exists_balanced_tsvd_of_controllable_observable`, `tbt_hInfty_error_bound_of_factors`,
   `tbt_hInfty_error_bound`.
3. **Counterexample witnesses for source proof errata**:
   `exists_full_balance_inv_formula_missing_transpose_false`,
   `exists_schur_complement_nonreal_and_not_unconjugated_lyapunov`.

## Source correspondence

- Section III-A, Proposition 4 (lines 437–513): `submatrixTensor`, `tpdsPrefix`,
  `tbtTransformP_submatrix_castAdd`, `tbtTransformQ_submatrix_castAdd`,
  `tbtReduce_trunc_eq_tpdsPrefix_full`, `isTPDSSchurStable_tpdsPrefix_of_balanced`,
  `posSemidef_realFourierBlock_tpdsPrefix_ctrl_lyapunov`,
  `posSemidef_realFourierBlock_tpdsPrefix_obs_lyapunov`,
  `ctrlGramian_eq_of_satisfiesCtrlTLyapunov`, `obsGramian_eq_of_satisfiesObsTLyapunov`,
  `isTPDSSchurStable_tbtReduce_trunc`, `exists_balanced_tsvd_of_controllable_observable`,
  `tbt_hInfty_error_bound_of_factors`, `tbt_hInfty_error_bound`,
  `exists_full_balance_inv_formula_missing_transpose_false`,
  `exists_schur_complement_nonreal_and_not_unconjugated_lyapunov`.
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. Truncated subsystems, Stein uniqueness, and truncated stability -/

/-- Frontal-slice submatrix restriction `(A d).submatrix f g` of a third-order tensor. -/
def submatrixTensor {n m n' m' s : ℕ} {R : Type*}
    (f : Fin n' → Fin n) (g : Fin m' → Fin m) (A : Tensor3 n m s R) : Tensor3 n' m' s R :=
  fun d ↦ (A d).submatrix f g

theorem submatrixTensor_def {n m n' m' s : ℕ} {R : Type*}
    (f : Fin n' → Fin n) (g : Fin m' → Fin m) (A : Tensor3 n m s R) :
    submatrixTensor f g A = fun d ↦ (A d).submatrix f g := by rfl

@[simp, grind =] theorem submatrixTensor_apply {n m n' m' s : ℕ} {R : Type*}
    (f : Fin n' → Fin n) (g : Fin m' → Fin m) (A : Tensor3 n m s R)
    (d : Fin s) (i : Fin n') (j : Fin m') :
    submatrixTensor f g A d i j = A d (f i) (g j) := by rfl

theorem tTranspose_submatrixTensor {n m n' m' s : ℕ} {R : Type*}
    (f : Fin n' → Fin n) (g : Fin m' → Fin m) (A : Tensor3 n m s R) :
    tTranspose (submatrixTensor f g A) = submatrixTensor g f (tTranspose A) := by rfl

theorem realFourierBlock_submatrixTensor {n m n' m' s : ℕ}
    (f : Fin n' → Fin n) (g : Fin m' → Fin m) (A : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlock (submatrixTensor f g A) k = (realFourierBlock A k).submatrix f g := by
  ext i j
  simp [realFourierBlock_def, fourierBlock_apply]

theorem tProd_submatrixTensor_left_right {n m h n' h' s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (f : Fin n' → Fin n) (g : Fin h' → Fin h)
    (A : Tensor3 n m s R) (B : Tensor3 m h s R) :
    tProd (submatrixTensor f id A) (submatrixTensor id g B) =
      submatrixTensor f g (tProd A B) := by
  ext d i j
  simp [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply]

theorem tProd_submatrixTensor_fdiag_castAdd {p r k s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (V : Tensor3 p (r + k) s R) {D : Tensor3 (r + k) (r + k) s R} (hD : IsFDiag D) :
    tProd (submatrixTensor id (Fin.castAdd k) V)
        (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) D) =
      submatrixTensor id (Fin.castAdd k) (tProd V D) := by
  ext d a b
  simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply, submatrixTensor_apply, id_eq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single b, Finset.sum_eq_single (Fin.castAdd k b)]
  · intro y _ hy
    rw [hD c y (Fin.castAdd k b) hy, mul_zero]
  · intro hb_not
    exact absurd (Finset.mem_univ (Fin.castAdd k b)) hb_not
  · intro x _ hxb
    have hne : Fin.castAdd k x ≠ Fin.castAdd k b :=
      fun h ↦ hxb (Fin.castAdd_injective _ k h)
    rw [hD c (Fin.castAdd k x) (Fin.castAdd k b) hne, mul_zero]
  · intro hb_not
    exact absurd (Finset.mem_univ b) hb_not

private lemma diagonal_submatrix_castAdd {r k : ℕ} {R : Type*} [Zero R]
    (f : Fin (r + k) → R) :
    (Matrix.diagonal f).submatrix (Fin.castAdd k) (Fin.castAdd k) =
      Matrix.diagonal (fun i : Fin r ↦ f (Fin.castAdd k i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Fin.castAdd k i ≠ Fin.castAdd k j :=
      fun h ↦ hij (Fin.castAdd_injective _ k h)
    simp [hij, hne]

/-- Leading `r`-state prefix subsystem `(A₁₁, B₁, C₁)` obtained by restricting an `n`-state TPDS
to the first `r ≤ n` state coordinates. -/
def tpdsPrefix {n m l s : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s R) : TPDS r m l s R where
  A := submatrixTensor (Fin.castLE hr) (Fin.castLE hr) sys.A
  B := submatrixTensor (Fin.castLE hr) id sys.B
  C := submatrixTensor id (Fin.castLE hr) sys.C

theorem tpdsPrefix_def {n m l s : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s R) :
    tpdsPrefix r hr sys =
      { A := submatrixTensor (Fin.castLE hr) (Fin.castLE hr) sys.A
        B := submatrixTensor (Fin.castLE hr) id sys.B
        C := submatrixTensor id (Fin.castLE hr) sys.C } := by rfl

@[simp, grind =] theorem tpdsPrefix_A {n m l s : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s R) :
    (tpdsPrefix r hr sys).A = submatrixTensor (Fin.castLE hr) (Fin.castLE hr) sys.A := by rfl

@[simp, grind =] theorem tpdsPrefix_B {n m l s : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s R) :
    (tpdsPrefix r hr sys).B = submatrixTensor (Fin.castLE hr) id sys.B := by rfl

@[simp, grind =] theorem tpdsPrefix_C {n m l s : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s R) :
    (tpdsPrefix r hr sys).C = submatrixTensor id (Fin.castLE hr) sys.C := by rfl

theorem realFourierBlock_tpdsPrefix_A {n m l s : ℕ} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s ℝ) (k : Fin s) :
    realFourierBlock (tpdsPrefix r hr sys).A k =
      (realFourierBlock sys.A k).submatrix (Fin.castLE hr) (Fin.castLE hr) :=
  realFourierBlock_submatrixTensor _ _ _ k

theorem realFourierBlock_tpdsPrefix_B {n m l s : ℕ} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s ℝ) (k : Fin s) :
    realFourierBlock (tpdsPrefix r hr sys).B k =
      (realFourierBlock sys.B k).submatrix (Fin.castLE hr) id :=
  realFourierBlock_submatrixTensor _ _ _ k

theorem realFourierBlock_tpdsPrefix_C {n m l s : ℕ} (r : ℕ) (hr : r ≤ n)
    (sys : TPDS n m l s ℝ) (k : Fin s) :
    realFourierBlock (tpdsPrefix r hr sys).C k =
      (realFourierBlock sys.C k).submatrix id (Fin.castLE hr) :=
  realFourierBlock_submatrixTensor _ _ _ k

/-- Taking the top-left `r × r` subtensor commutes with `realFDiagInvSqrt` whenever the
Fourier frequency blocks of `\mathscr{S}` are real-diagonal. -/
theorem realFDiagInvSqrt_submatrix_castAdd {r k s : ℕ} [NeZero s]
    {S : Tensor3 (r + k) (r + k) s ℝ} {σ : Fin s → Fin (r + k) → ℝ}
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) :
    realFDiagInvSqrt (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S) =
      submatrixTensor (Fin.castAdd k) (Fin.castAdd k) (realFDiagInvSqrt S) := by
  refine eq_of_realFourierBlock_eq fun idx ↦ ?_
  have hS_sub :
      realFourierBlock (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S) idx =
        Matrix.diagonal fun i : Fin r ↦ (σ idx (Fin.castAdd k i) : ℂ) := by
    rw [realFourierBlock_submatrixTensor, hS idx, diagonal_submatrix_castAdd]
  rw [realFourierBlock_submatrixTensor, realFourierBlock_realFDiagInvSqrt,
    realFourierBlock_realFDiagInvSqrt, hS_sub, hS idx, diagonal_submatrix_castAdd]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp

/-- Truncating `V` and `S` before forming `tbtTransformP` produces the first `r` columns of the
full transformation tensor `\mathscr{P}`. -/
theorem tbtTransformP_submatrix_castAdd {r k p s : ℕ} [NeZero s]
    (Zc : Tensor3 (r + k) p s ℝ) (V : Tensor3 p (r + k) s ℝ)
    {S : Tensor3 (r + k) (r + k) s ℝ} {σ : Fin s → Fin (r + k) → ℝ}
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) :
    tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
        (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S) =
      submatrixTensor id (Fin.castAdd k) (tbtTransformP Zc V S) := by
  rw [tbtTransformP_def, tbtTransformP_def, realFDiagInvSqrt_submatrix_castAdd hS,
    tProd_assoc, tProd_assoc,
    tProd_submatrixTensor_fdiag_castAdd V (isFDiag_realFDiagInvSqrt S),
    ← tProd_submatrixTensor_left_right id (Fin.castAdd k) Zc _]
  rfl

/-- Truncating `U` and `S` before forming `tbtTransformQ` produces the first `r` columns of the
full transformation tensor `\mathscr{Q}`. -/
theorem tbtTransformQ_submatrix_castAdd {r k q s : ℕ} [NeZero s]
    (Zo : Tensor3 (r + k) q s ℝ) (U : Tensor3 q (r + k) s ℝ)
    {S : Tensor3 (r + k) (r + k) s ℝ} {σ : Fin s → Fin (r + k) → ℝ}
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) :
    tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
        (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S) =
      submatrixTensor id (Fin.castAdd k) (tbtTransformQ Zo U S) := by
  simpa only [tbtTransformQ_def, ← tbtTransformP_def] using
    tbtTransformP_submatrix_castAdd Zo U hS

/-- Projecting by the first `r` columns of `P, Q` equals taking the leading `r`-state prefix of
the full transformation system `tbtReduce sys P Q`. -/
theorem tbtReduce_submatrix_castAdd {r k m l s : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (sys : TPDS (r + k) m l s R) (P Q : Tensor3 (r + k) (r + k) s R) :
    tbtReduce sys (submatrixTensor id (Fin.castAdd k) P)
        (submatrixTensor id (Fin.castAdd k) Q) =
      tpdsPrefix r (Nat.le_add_right r k) (tbtReduce sys P Q) := by
  have hcast : (Fin.castLE (Nat.le_add_right r k) : Fin r → Fin (r + k)) = Fin.castAdd k := by
    ext i; rfl
  rw [tbtReduce_def, tpdsPrefix_def, tbtReduce_def]
  simp only [TPDS.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hcast, tTranspose_submatrixTensor]
    rw [show sys.A = submatrixTensor id id sys.A from rfl,
      tProd_submatrixTensor_left_right (Fin.castAdd k) id (tTranspose Q) sys.A,
      tProd_submatrixTensor_left_right (Fin.castAdd k) (Fin.castAdd k)
        (tProd (tTranspose Q) sys.A) P]
    rfl
  · simp only [hcast, tTranspose_submatrixTensor]
    exact tProd_submatrixTensor_left_right (Fin.castAdd k) id (tTranspose Q) sys.B
  · simp only [hcast]
    exact tProd_submatrixTensor_left_right id (Fin.castAdd k) sys.C P

/-- Truncated T-BT reduction coincides with the leading `r`-state prefix of the full balanced
system `tbtFullBalanceTransform`. -/
theorem tbtReduce_trunc_eq_tpdsPrefix_full {r k m l p q s : ℕ} [NeZero s]
    (sys : TPDS (r + k) m l s ℝ)
    (Zc : Tensor3 (r + k) p s ℝ) (Zo : Tensor3 (r + k) q s ℝ)
    (U : Tensor3 q (r + k) s ℝ) (S : Tensor3 (r + k) (r + k) s ℝ) (V : Tensor3 p (r + k) s ℝ)
    {σ : Fin s → Fin (r + k) → ℝ}
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) :
    tbtReduce sys
        (tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))
        (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)) =
      tpdsPrefix r (Nat.le_add_right r k) (tbtFullBalanceTransform sys Zc Zo U S V) := by
  rw [tbtTransformP_submatrix_castAdd Zc V hS, tbtTransformQ_submatrix_castAdd Zo U hS,
    tbtReduce_submatrix_castAdd, tbtFullBalanceTransform_def]

private lemma diagonal_submatrix_finSumFinEquiv {r k : ℕ} (σ : Fin (r + k) → ℝ) :
    (Matrix.diagonal fun i ↦ (σ i : ℂ)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
        (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) := by
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply, Fin.ext_iff] <;> omega

private lemma complex_blk_posSemidef_ctrl {r k m : ℕ}
    (A : Matrix (Fin (r + k)) (Fin (r + k)) ℂ) (B : Matrix (Fin (r + k)) (Fin m) ℂ)
    (σ : Fin (r + k) → ℝ)
    (hLyap : A * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Aᴴ -
        Matrix.diagonal (fun i ↦ (σ i : ℂ)) = -(B * Bᴴ)) :
    (Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
          (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) -
        A.submatrix finSumFinEquiv finSumFinEquiv *
          Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
            (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) *
          (A.submatrix finSumFinEquiv finSumFinEquiv)ᴴ -
        B.submatrix finSumFinEquiv id * (B.submatrix finSumFinEquiv id)ᴴ).PosSemidef := by
  let e : Fin r ⊕ Fin k ≃ Fin (r + k) := finSumFinEquiv
  have hzero : Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
      A * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Aᴴ - B * Bᴴ = 0 := by
    have h1 := congrArg (-·) hLyap
    simp only [neg_sub, neg_neg] at h1
    rw [h1, sub_self]
  have hsub :
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
          (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) -
        A.submatrix e e *
          Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
            (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) *
          (A.submatrix e e)ᴴ -
        B.submatrix e id * (B.submatrix e id)ᴴ =
      (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
        A * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Aᴴ - B * Bᴴ).submatrix e e := by
    simp only [Matrix.submatrix_sub, Pi.sub_apply, diagonal_submatrix_finSumFinEquiv, e,
      Matrix.submatrix_mul _ _ _ _ _ finSumFinEquiv.bijective,
      Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    rfl
  rw [hsub, hzero]
  exact Matrix.PosSemidef.zero

private lemma complex_blk_posSemidef_obs {r k l : ℕ}
    (A : Matrix (Fin (r + k)) (Fin (r + k)) ℂ) (C : Matrix (Fin l) (Fin (r + k)) ℂ)
    (σ : Fin (r + k) → ℝ)
    (hLyap : Aᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * A -
        Matrix.diagonal (fun i ↦ (σ i : ℂ)) = -(Cᴴ * C)) :
    (Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
          (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) -
        (A.submatrix finSumFinEquiv finSumFinEquiv)ᴴ *
          Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
            (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) *
          A.submatrix finSumFinEquiv finSumFinEquiv -
        (C.submatrix id finSumFinEquiv)ᴴ * C.submatrix id finSumFinEquiv).PosSemidef := by
  let e : Fin r ⊕ Fin k ≃ Fin (r + k) := finSumFinEquiv
  have hzero : Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
      Aᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * A - Cᴴ * C = 0 := by
    have h1 := congrArg (-·) hLyap
    simp only [neg_sub, neg_neg] at h1
    rw [h1, sub_self]
  have hsub :
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
          (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) -
        (A.submatrix e e)ᴴ *
          Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
            (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) *
          A.submatrix e e -
        (C.submatrix id e)ᴴ * C.submatrix id e =
      (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
        Aᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * A - Cᴴ * C).submatrix e e := by
    simp only [Matrix.submatrix_sub, Pi.sub_apply, diagonal_submatrix_finSumFinEquiv, e,
      Matrix.submatrix_mul _ _ _ _ _ finSumFinEquiv.bijective,
      Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    rfl
  rw [hsub, hzero]
  exact Matrix.PosSemidef.zero

/-- Any leading `r`-state truncation of a Schur-stable balanced TPDS whose observability Gramian
is positive Fourier-diagonal is Schur stable. -/
theorem isTPDSSchurStable_tpdsPrefix_of_balanced {r k m l s : ℕ} [NeZero s]
    {sys : TPDS (r + k) m l s ℝ} (hStab : IsTPDSSchurStable sys)
    {S : Tensor3 (r + k) (r + k) s ℝ} {σ : Fin s → Fin (r + k) → ℝ}
    (hWo : obsGramian sys = S)
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ))
    (hσ : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i) :
    IsTPDSSchurStable (tpdsPrefix r (Nat.le_add_right r k) sys) := by
  rw [isTPDSSchurStable_iff_realFourierBlock]
  intro idx
  have hObs := (realFourierBlock_obsGramian_lyapunov hStab.hasSummableObsGramian).1 idx
  rw [hWo, hS idx, Matrix.neg_mul] at hObs
  have hPo_blk := complex_blk_posSemidef_obs (realFourierBlock sys.A idx)
    (realFourierBlock sys.C idx) (σ idx) hObs
  have hPo_lyap : (Matrix.fromBlocks
        (Matrix.diagonal fun i : Fin r ↦ (σ idx (Fin.castAdd k i) : ℂ)) 0 0
        (Matrix.diagonal fun j : Fin k ↦ (σ idx (Fin.natAdd r j) : ℂ)) -
      ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv)ᴴ *
        Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ idx (Fin.castAdd k i) : ℂ)) 0 0
          (Matrix.diagonal fun j : Fin k ↦ (σ idx (Fin.natAdd r j) : ℂ)) *
        (realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv).PosSemidef := by
    simpa [sub_add_cancel] using
      hPo_blk.add (Matrix.posSemidef_conjTranspose_mul_self
        ((realFourierBlock sys.C idx).submatrix id finSumFinEquiv))
  have hP₁ : (Matrix.diagonal fun i : Fin r ↦ (σ idx (Fin.castAdd k i) : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by exact_mod_cast hσ idx _
  have hP₂ : (Matrix.diagonal fun j : Fin k ↦ (σ idx (Fin.natAdd r j) : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ by exact_mod_cast hσ idx _
  have hA_blk : IsComplexSchurStable
      ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv) :=
    (isComplexSchurStable_submatrix_equiv finSumFinEquiv (realFourierBlock sys.A idx)).mpr
      ((isComplexSchurStable_iff).mpr ((isTPDSSchurStable_iff_realFourierBlock sys).mp hStab idx))
  have htop := isComplexSchurStable_topLeft_of_lyapunov
    ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv)
    hA_blk hP₁ hP₂ hPo_lyap
  have hsubA :
      ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
        realFourierBlock (tpdsPrefix r (Nat.le_add_right r k) sys).A idx := by
    rw [realFourierBlock_tpdsPrefix_A]; ext i j; rfl
  rw [hsubA] at htop
  exact (isComplexSchurStable_iff).mp htop

/-- Every Fourier frequency block of a truncated balanced TPDS satisfies the discrete
controllability Lyapunov PSD inequality with the truncated diagonal Gramian `S₁`. -/
theorem posSemidef_realFourierBlock_tpdsPrefix_ctrl_lyapunov {r k m l s : ℕ} [NeZero s]
    {sys : TPDS (r + k) m l s ℝ} (hStab : IsTPDSSchurStable sys)
    {S : Tensor3 (r + k) (r + k) s ℝ} {σ : Fin s → Fin (r + k) → ℝ}
    (hWc : ctrlGramian sys = S)
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ))
    (hσ : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i) (idx : Fin s) :
    let P₁ : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.diagonal fun i ↦ (σ idx (Fin.castAdd k i) : ℂ)
    let sys_red := tpdsPrefix r (Nat.le_add_right r k) sys
    (P₁ - realFourierBlock sys_red.A idx * P₁ * (realFourierBlock sys_red.A idx)ᴴ -
      realFourierBlock sys_red.B idx * (realFourierBlock sys_red.B idx)ᴴ).PosSemidef := by
  have hCtrl := (realFourierBlock_ctrlGramian_lyapunov hStab.hasSummableCtrlGramian).1 idx
  rw [hWc, hS idx] at hCtrl
  have hCtrl' :
      realFourierBlock sys.A idx * Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) *
          (realFourierBlock sys.A idx)ᴴ -
        Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) =
        -(realFourierBlock sys.B idx * (realFourierBlock sys.B idx)ᴴ) := by
    rw [← neg_sub (Matrix.diagonal (fun i ↦ (σ idx i : ℂ))), hCtrl]
  have hPc_blk := complex_blk_posSemidef_ctrl (realFourierBlock sys.A idx)
    (realFourierBlock sys.B idx) (σ idx) hCtrl'
  have hP₂ : (Matrix.diagonal fun j : Fin k ↦ (σ idx (Fin.natAdd r j) : ℂ)).PosSemidef :=
    (Matrix.PosDef.diagonal fun j ↦ by exact_mod_cast hσ idx _).posSemidef
  have htop := posSemidef_topLeft_lyapunov_ctrl
    ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv)
    ((realFourierBlock sys.B idx).submatrix finSumFinEquiv id) hP₂ hPc_blk
  have hsubA :
      ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
        realFourierBlock (tpdsPrefix r (Nat.le_add_right r k) sys).A idx := by
    rw [realFourierBlock_tpdsPrefix_A]; ext i j; rfl
  have hsubB :
      Matrix.of (fun i j ↦
          ((realFourierBlock sys.B idx).submatrix finSumFinEquiv id) (Sum.inl i) j) =
        realFourierBlock (tpdsPrefix r (Nat.le_add_right r k) sys).B idx := by
    rw [realFourierBlock_tpdsPrefix_B]; ext i j; rfl
  simpa only [hsubA, hsubB] using htop

/-- Every Fourier frequency block of a truncated balanced TPDS satisfies the discrete
observability Lyapunov PSD inequality with the truncated diagonal Gramian `S₁`. -/
theorem posSemidef_realFourierBlock_tpdsPrefix_obs_lyapunov {r k m l s : ℕ} [NeZero s]
    {sys : TPDS (r + k) m l s ℝ} (hStab : IsTPDSSchurStable sys)
    {S : Tensor3 (r + k) (r + k) s ℝ} {σ : Fin s → Fin (r + k) → ℝ}
    (hWo : obsGramian sys = S)
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ))
    (hσ : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i) (idx : Fin s) :
    let P₁ : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.diagonal fun i ↦ (σ idx (Fin.castAdd k i) : ℂ)
    let sys_red := tpdsPrefix r (Nat.le_add_right r k) sys
    (P₁ - (realFourierBlock sys_red.A idx)ᴴ * P₁ * realFourierBlock sys_red.A idx -
      (realFourierBlock sys_red.C idx)ᴴ * realFourierBlock sys_red.C idx).PosSemidef := by
  have hObs := (realFourierBlock_obsGramian_lyapunov hStab.hasSummableObsGramian).1 idx
  rw [hWo, hS idx, Matrix.neg_mul] at hObs
  have hPo_blk := complex_blk_posSemidef_obs (realFourierBlock sys.A idx)
    (realFourierBlock sys.C idx) (σ idx) hObs
  have hP₂ : (Matrix.diagonal fun j : Fin k ↦ (σ idx (Fin.natAdd r j) : ℂ)).PosSemidef :=
    (Matrix.PosDef.diagonal fun j ↦ by exact_mod_cast hσ idx _).posSemidef
  have htop := posSemidef_topLeft_lyapunov_obs
    ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv)
    ((realFourierBlock sys.C idx).submatrix id finSumFinEquiv) hP₂ hPo_blk
  have hsubA :
      ((realFourierBlock sys.A idx).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
        realFourierBlock (tpdsPrefix r (Nat.le_add_right r k) sys).A idx := by
    rw [realFourierBlock_tpdsPrefix_A]; ext i j; rfl
  have hsubC :
      Matrix.of (fun i j ↦
          ((realFourierBlock sys.C idx).submatrix id finSumFinEquiv) i (Sum.inl j)) =
        realFourierBlock (tpdsPrefix r (Nat.le_add_right r k) sys).C idx := by
    rw [realFourierBlock_tpdsPrefix_C]; ext i j; rfl
  simpa only [hsubA, hsubC] using htop

/-- Uniqueness of controllability T-Lyapunov solutions for Schur-stable TPDSs via Stein's
theorem. -/
theorem ctrlGramian_eq_of_satisfiesCtrlTLyapunov {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hStab : IsTPDSSchurStable sys) {W : Tensor3 n n s ℝ}
    (hLyap : SatisfiesCtrlTLyapunov sys W) : ctrlGramian sys = W := by
  have hAt : (bcirc sys.A)ᵀ.IsSchurStable := (isTPDSSchurStable_iff.mp hStab).transpose
  have hW_stein :
      Matrix.steinLinearMap (bcirc sys.A)ᵀ (bcirc W) = bcirc sys.B * (bcirc sys.B)ᵀ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    exact (satisfiesCtrlTLyapunov_iff_bcirc sys W).mp hLyap
  have hG_stein :
      Matrix.steinLinearMap (bcirc sys.A)ᵀ (bcirc (ctrlGramian sys)) =
        bcirc sys.B * (bcirc sys.B)ᵀ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    exact (satisfiesCtrlTLyapunov_iff_bcirc sys (ctrlGramian sys)).mp
      (ctrlGramian_satisfiesCtrlTLyapunov hStab.hasSummableCtrlGramian)
  have hbc : bcirc (ctrlGramian sys) = bcirc W := by
    rw [hAt.eq_steinSeries_of_steinLinearMap_eq hG_stein,
      hAt.eq_steinSeries_of_steinLinearMap_eq hW_stein]
  exact bcirc_injective hbc

/-- Uniqueness of observability T-Lyapunov solutions for Schur-stable TPDSs via Stein's theorem. -/
theorem obsGramian_eq_of_satisfiesObsTLyapunov {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hStab : IsTPDSSchurStable sys) {W : Tensor3 n n s ℝ}
    (hLyap : SatisfiesObsTLyapunov sys W) : obsGramian sys = W := by
  have hA : (bcirc sys.A).IsSchurStable := isTPDSSchurStable_iff.mp hStab
  have hW_stein :
      Matrix.steinLinearMap (bcirc sys.A) (bcirc W) = (bcirc sys.C)ᵀ * bcirc sys.C := by
    rw [Matrix.steinLinearMap_apply]
    have h := (satisfiesObsTLyapunov_iff_bcirc sys W).mp hLyap
    simpa [Matrix.neg_mul] using congrArg (-·) h
  have hG_stein :
      Matrix.steinLinearMap (bcirc sys.A) (bcirc (obsGramian sys)) =
        (bcirc sys.C)ᵀ * bcirc sys.C := by
    rw [Matrix.steinLinearMap_apply]
    have h := (satisfiesObsTLyapunov_iff_bcirc sys (obsGramian sys)).mp
      (obsGramian_satisfiesObsTLyapunov hStab.hasSummableObsGramian)
    simpa [Matrix.neg_mul] using congrArg (-·) h
  have hbc : bcirc (obsGramian sys) = bcirc W := by
    rw [hA.eq_steinSeries_of_steinLinearMap_eq hG_stein,
      hA.eq_steinSeries_of_steinLinearMap_eq hW_stein]
  exact bcirc_injective hbc

/-- Any Schur-stable TPDS admitting a positive-definite controllability T-Lyapunov solution is
controllable. -/
theorem isTPDSControllable_of_satisfiesCtrlTLyapunov_posDef {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hStab : IsTPDSSchurStable sys) {W : Tensor3 n n s ℝ}
    (hLyap : SatisfiesCtrlTLyapunov sys W) (hPD : (bcirc W).PosDef) :
    IsTPDSControllable sys :=
  ⟨hStab.hasSummableCtrlGramian, (ctrlGramian_eq_of_satisfiesCtrlTLyapunov hStab hLyap).symm ▸ hPD⟩

/-- Any Schur-stable TPDS admitting a positive-definite observability T-Lyapunov solution is
observable. -/
theorem isTPDSObservable_of_satisfiesObsTLyapunov_posDef {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hStab : IsTPDSSchurStable sys) {W : Tensor3 n n s ℝ}
    (hLyap : SatisfiesObsTLyapunov sys W) (hPD : (bcirc W).PosDef) :
    IsTPDSObservable sys :=
  ⟨hStab.hasSummableObsGramian, (obsGramian_eq_of_satisfiesObsTLyapunov hStab hLyap).symm ▸ hPD⟩

/-- Truncated T-BT preserves Schur stability when reducing a Schur-stable TPDS. -/
theorem isTPDSSchurStable_tbtReduce_trunc {r k m l p q s : ℕ} [NeZero s]
    {sys : TPDS (r + k) m l s ℝ} (hStab : IsTPDSSchurStable sys)
    {Zc : Tensor3 (r + k) p s ℝ} {Zo : Tensor3 (r + k) q s ℝ}
    {U : Tensor3 q (r + k) s ℝ} {S : Tensor3 (r + k) (r + k) s ℝ}
    {V : Tensor3 p (r + k) s ℝ} {σ : Fin s → Fin (r + k) → ℝ}
    (hZo : obsGramian sys = tProd Zo (tTranspose Zo))
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ))
    (hσ : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i) :
    IsTPDSSchurStable
      (tbtReduce sys
        (tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))
        (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))) := by
  have hS_re : ∀ (idx : Fin s) (i : Fin (r + k)), (realFourierBlock S idx i i).im = 0 := by
    intro idx i; rw [hS idx]; simp
  have hS_pos : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < (realFourierBlock S idx i i).re := by
    intro idx i; rw [hS idx]; simpa using hσ idx i
  have hStab_bal :
      IsTPDSSchurStable (tbtFullBalanceTransform sys Zc Zo U S V) := by
    rw [tbtFullBalanceTransform_def]
    exact (isTPDSSchurStable_tbtReduce_full sys hTSVD hS_re hS_pos).mpr hStab
  have hWo_bal : obsGramian (tbtFullBalanceTransform sys Zc Zo U S V) = S := by
    rw [tbtFullBalanceTransform_def]
    exact obsGramian_tbtReduce_full hStab.hasSummableObsGramian hZo hTSVD hS_re hS_pos
  rw [tbtReduce_trunc_eq_tpdsPrefix_full sys Zc Zo U S V hS]
  exact isTPDSSchurStable_tpdsPrefix_of_balanced hStab_bal hWo_bal hS hσ

/-! ### 2. Existence of balanced T-SVD and Proposition 4 ($\mathcal{H}_\infty$ error bound) -/

private lemma pos_of_isUnit_diagonal {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hU : IsUnit (Matrix.diagonal fun i ↦ (d i : ℂ))) (i : Fin n) :
    0 < d i := by
  refine lt_of_le_of_ne (hd i) (fun h0 ↦ ?_)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hU
  have hzero : (Matrix.diagonal fun j ↦ (d j : ℂ)) *ᵥ Pi.single i (1 : ℂ) =
      (Matrix.diagonal fun j ↦ (d j : ℂ)) *ᵥ 0 := by
    ext j
    by_cases hij : j = i
    · subst hij; simp [h0]
    · simp [hij]
  have hpi := congrFun (hinj hzero) i
  simp at hpi

/-- Existence of invertible Gramian factors `\mathscr{Z}_{\text{c}}, \mathscr{Z}_{\text{o}}`
and a complete real T-SVD of the Hankel tensor `\mathscr{H} = \mathscr{Z}_{\text{o}}^\top
\circledast \mathscr{Z}_{\text{c}}` with strictly positive, antitone Fourier singular values for
any controllable and observable TPDS. -/
theorem exists_balanced_tsvd_of_controllable_observable {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hCtrl : IsTPDSControllable sys) (hObs : IsTPDSObservable sys) :
    ∃ (Zc Zo U S V : Tensor3 n n s ℝ) (σ : Fin s → Fin n → ℝ),
      IsTInvertible Zc ∧ ctrlGramian sys = tProd Zc (tTranspose Zc) ∧
      IsTInvertible Zo ∧ obsGramian sys = tProd Zo (tTranspose Zo) ∧
      IsTSVD (hankelFromFactors Zc Zo) U S V ∧
      (∀ (idx : Fin s) (i : Fin n), 0 < σ idx i) ∧
      (∀ idx : Fin s, Antitone (σ idx)) ∧
      (∀ idx : Fin s, σ (-idx) = σ idx) ∧
      (∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) ∧
      (∀ (idx : Fin s) (i : Fin n),
        σ idx i =
          (Matrix.toEuclideanLin
            (realFourierBlock (hankelFromFactors Zc Zo) idx)).singularValues
              (Fin.cast (Nat.min_self n).symm i)) := by
  obtain ⟨Zc, hZc_inv, hZc⟩ :=
    exists_real_factor_of_isTSymm_posDef (isTSymm_ctrlGramian sys) hCtrl.2
  obtain ⟨Zo, hZo_inv, hZo⟩ :=
    exists_real_factor_of_isTSymm_posDef (isTSymm_obsGramian sys) hObs.2
  have hH_inv : IsTInvertible (hankelFromFactors Zc Zo) := by
    rw [hankelFromFactors_def]
    exact isTInvertible_tProd (isTInvertible_tTranspose hZo_inv) hZc_inv
  obtain ⟨U, S, V, σ₀, hTSVD, hσ₀_nonneg, hσ₀_anti, hσ₀_sym, hS_rect, hσ₀_sv⟩ :=
    exists_real_tsvd (hankelFromFactors Zc Zo)
  let σ : Fin s → Fin n → ℝ := fun idx i ↦ σ₀ idx (Fin.cast (Nat.min_self n).symm i)
  have hS_diag : ∀ idx : Fin s,
      realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ) := by
    intro idx
    rw [hS_rect idx]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.rectDiagMatrix_apply, Matrix.diagonal_apply_eq]
      rfl
    · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      simp [hij, hne, Matrix.rectDiagMatrix_apply]
  have hσ_pos : ∀ (idx : Fin s) (i : Fin n), 0 < σ idx i := by
    intro idx i
    have hH_unit : IsUnit (realFourierBlock (hankelFromFactors Zc Zo) idx) :=
      (isTInvertible_iff_realFourierBlock_isUnit _).mp hH_inv idx
    have hU_unit : IsUnit (realFourierBlock U idx) :=
      (isTInvertible_iff_realFourierBlock_isUnit U).mp
        (isTInvertible_of_isTOrthogonal hTSVD.1) idx
    have hVt_unit : IsUnit (realFourierBlock V idx)ᴴ := by
      rw [← realFourierBlock_tTranspose]
      exact (isTInvertible_iff_realFourierBlock_isUnit (tTranspose V)).mp
        (isTInvertible_tTranspose (isTInvertible_of_isTOrthogonal hTSVD.2.1)) idx
    have hS_unit : IsUnit (realFourierBlock S idx) := by
      have hH_eq : realFourierBlock (hankelFromFactors Zc Zo) idx =
          realFourierBlock U idx * realFourierBlock S idx * (realFourierBlock V idx)ᴴ := by
        have h1 := congrArg (fun T ↦ realFourierBlock T idx) hTSVD.2.2.2
        rwa [realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose] at h1
      rw [hH_eq] at hH_unit
      exact hU_unit.mul_left_iff.mp (hVt_unit.mul_right_iff.mp hH_unit)
    rw [hS_diag idx] at hS_unit
    exact pos_of_isUnit_diagonal (fun j ↦ hσ₀_nonneg idx _) hS_unit i
  refine ⟨Zc, Zo, U, S, V, σ, hZc_inv, hZc, hZo_inv, hZo, hTSVD, hσ_pos, ?_, ?_, hS_diag, ?_⟩
  · intro idx i j hij
    exact hσ₀_anti idx hij
  · intro idx
    ext i
    exact congrFun (hσ₀_sym idx) (Fin.cast (Nat.min_self n).symm i)
  · intro idx i
    exact hσ₀_sv idx (Fin.cast (Nat.min_self n).symm i)

/-- **Proposition 4 (Factor-Explicit Form)**: T-BT $\mathcal{H}_\infty$ error bound
`\|\mathscr{G} - \mathscr{G}_{\text{red}}\|_\infty \le 2 \max_i \sum_{j=r}^{r+k-1} \sigma_j^{(i)}`
for any Schur-stable TPDS given Gramian factorizations and a T-SVD of the Hankel tensor. -/
theorem tbt_hInfty_error_bound_of_factors {r k m l p q s : ℕ} [NeZero s]
    {sys : TPDS (r + k) m l s ℝ} (hStab : IsTPDSSchurStable sys)
    {Zc : Tensor3 (r + k) p s ℝ} {Zo : Tensor3 (r + k) q s ℝ}
    (hZc : ctrlGramian sys = tProd Zc (tTranspose Zc))
    (hZo : obsGramian sys = tProd Zo (tTranspose Zo))
    {U : Tensor3 q (r + k) s ℝ} {S : Tensor3 (r + k) (r + k) s ℝ}
    {V : Tensor3 p (r + k) s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    {σ : Fin s → Fin (r + k) → ℝ}
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ))
    (hσ : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i) :
    let P_red :=
      tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
        (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)
    let Q_red :=
      tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
        (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)
    let sys_red := tbtReduce sys P_red Q_red
    IsTPDSSchurStable sys_red ∧
      transferHInftyNorm (fun z ↦ tpdsTransferFun sys z - tpdsTransferFun sys_red z) ≤
        2 * Finset.univ.sup' Finset.univ_nonempty
          (fun idx : Fin s ↦ ∑ j : Fin k, σ idx (Fin.natAdd r j)) := by
  have hS_re : ∀ (idx : Fin s) (i : Fin (r + k)), (realFourierBlock S idx i i).im = 0 := by
    intro idx i; rw [hS idx]; simp
  have hS_pos : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < (realFourierBlock S idx i i).re := by
    intro idx i; rw [hS idx]; simpa using hσ idx i
  let sys_bal := tbtFullBalanceTransform sys Zc Zo U S V
  let sys_red_pre := tpdsPrefix r (Nat.le_add_right r k) sys_bal
  have hred_eq :
      tbtReduce sys
          (tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
            (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))
          (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
            (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)) =
        sys_red_pre :=
    tbtReduce_trunc_eq_tpdsPrefix_full sys Zc Zo U S V hS
  have hsys_bal :
      sys_bal = tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S) :=
    tbtFullBalanceTransform_def sys Zc Zo U S V
  have hStab_bal : IsTPDSSchurStable sys_bal := by
    rw [hsys_bal]
    exact (isTPDSSchurStable_tbtReduce_full sys hTSVD hS_re hS_pos).mpr hStab
  have hStab_red : IsTPDSSchurStable sys_red_pre := by
    rw [← hred_eq]
    exact isTPDSSchurStable_tbtReduce_trunc hStab hZo hTSVD hS hσ
  have hWc_bal : ctrlGramian sys_bal = S := by
    rw [hsys_bal]
    exact ctrlGramian_tbtReduce_full hStab.hasSummableCtrlGramian hZc hTSVD hS_re hS_pos
  have hWo_bal : obsGramian sys_bal = S := by
    rw [hsys_bal]
    exact obsGramian_tbtReduce_full hStab.hasSummableObsGramian hZo hTSVD hS_re hS_pos
  refine ⟨by rwa [hred_eq], ?_⟩
  rw [hred_eq]
  have hc_nonneg :
      0 ≤ 2 * Finset.univ.sup' Finset.univ_nonempty
        (fun idx : Fin s ↦ ∑ j : Fin k, σ idx (Fin.natAdd r j)) := by
    obtain ⟨idx₀, hidx₀⟩ := Finset.univ_nonempty (α := Fin s)
    have hsum0 : 0 ≤ ∑ j : Fin k, σ idx₀ (Fin.natAdd r j) :=
      Finset.sum_nonneg fun j _ ↦ (hσ idx₀ _).le
    have hsup0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun idx : Fin s ↦ ∑ j : Fin k, σ idx (Fin.natAdd r j)) :=
      hsum0.trans (Finset.le_sup' (fun idx : Fin s ↦ ∑ j : Fin k, σ idx (Fin.natAdd r j)) hidx₀)
    positivity
  refine transferHInftyNorm_le_of_fourierBlock_le hc_nonneg fun idx z hz ↦ ?_
  have hz_ge : 1 ≤ ‖z‖ := le_of_eq hz.symm
  have hTf_bal : tpdsTransferFun sys z = tpdsTransferFun sys_bal z := by
    rw [hsys_bal]
    exact (tpdsTransferFun_tbtReduce_full sys hTSVD hS_re hS_pos
      (hStab.isUnit_smul_one_sub_realFourierBlock hz_ge)).symm
  have hG_bal_blk :
      fourierBlock (tpdsTransferFun sys_bal z) idx =
        ltiTransferMatrix (realFourierBlock sys_bal.A idx) (realFourierBlock sys_bal.B idx)
          (realFourierBlock sys_bal.C idx) z := by
    rw [fourierBlock_tpdsTransferFun sys_bal
      (hStab_bal.isUnit_smul_one_sub_realFourierBlock hz_ge), ltiTransferMatrix_def]
  have hG_red_blk :
      fourierBlock (tpdsTransferFun sys_red_pre z) idx =
        ltiTransferMatrix
          ((realFourierBlock sys_bal.A idx).submatrix (Fin.castAdd k) (Fin.castAdd k))
          ((realFourierBlock sys_bal.B idx).submatrix (Fin.castAdd k) id)
          ((realFourierBlock sys_bal.C idx).submatrix id (Fin.castAdd k)) z := by
    rw [fourierBlock_tpdsTransferFun sys_red_pre
      (hStab_red.isUnit_smul_one_sub_realFourierBlock hz_ge), ltiTransferMatrix_def]
    have hcast : (Fin.castLE (Nat.le_add_right r k) : Fin r → Fin (r + k)) = Fin.castAdd k := by
      ext i; rfl
    rw [show sys_red_pre = tpdsPrefix r (Nat.le_add_right r k) sys_bal from rfl,
      realFourierBlock_tpdsPrefix_A, realFourierBlock_tpdsPrefix_B, realFourierBlock_tpdsPrefix_C,
      hcast]
  have hA_cplx : IsComplexSchurStable (realFourierBlock sys_bal.A idx) :=
    (isComplexSchurStable_iff).mpr
      ((isTPDSSchurStable_iff_realFourierBlock sys_bal).mp hStab_bal idx)
  have hPc_eq :
      Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) -
        realFourierBlock sys_bal.A idx * Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) *
          (realFourierBlock sys_bal.A idx)ᴴ -
        realFourierBlock sys_bal.B idx * (realFourierBlock sys_bal.B idx)ᴴ = 0 := by
    have hL := (realFourierBlock_ctrlGramian_lyapunov hStab_bal.hasSummableCtrlGramian).1 idx
    rw [hWc_bal, hS idx] at hL
    rw [hL, sub_self]
  have hPo_eq :
      Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) -
        (realFourierBlock sys_bal.A idx)ᴴ * Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) *
          realFourierBlock sys_bal.A idx -
        (realFourierBlock sys_bal.C idx)ᴴ * realFourierBlock sys_bal.C idx = 0 := by
    have hL := (realFourierBlock_obsGramian_lyapunov hStab_bal.hasSummableObsGramian).1 idx
    rw [hWo_bal, hS idx, Matrix.neg_mul] at hL
    have h1 := congrArg (-·) hL
    simp only [neg_sub, neg_neg] at h1
    rw [h1, sub_self]
  have hblk_bd :=
    discrete_bt_error_bound_opNorm (realFourierBlock sys_bal.A idx)
      (realFourierBlock sys_bal.B idx) (realFourierBlock sys_bal.C idx) (σ idx) (hσ idx)
      hA_cplx (hPc_eq ▸ Matrix.PosSemidef.zero) (hPo_eq ▸ Matrix.PosSemidef.zero) hz
  have hsub_blk :
      fourierBlock (tpdsTransferFun sys z - tpdsTransferFun sys_red_pre z) idx =
        ltiTransferMatrix (realFourierBlock sys_bal.A idx) (realFourierBlock sys_bal.B idx)
            (realFourierBlock sys_bal.C idx) z -
          ltiTransferMatrix
            ((realFourierBlock sys_bal.A idx).submatrix (Fin.castAdd k) (Fin.castAdd k))
            ((realFourierBlock sys_bal.B idx).submatrix (Fin.castAdd k) id)
            ((realFourierBlock sys_bal.C idx).submatrix id (Fin.castAdd k)) z := by
    rw [fourierBlock_sub, hTf_bal, hG_bal_blk, hG_red_blk]
  rw [hsub_blk]
  refine hblk_bd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Finset.le_sup' (fun i : Fin s ↦ ∑ j : Fin k, σ i (Fin.natAdd r j)) (Finset.mem_univ idx)

/-- **Proposition 4 (T-BT $\mathcal{H}_\infty$ Error Bound)**: for any Schur-stable, controllable,
and observable TPDS of state dimension `r + k`, there exist Gramian factors and a full real T-SVD
with antitone positive Fourier Hankel singular values `\sigma` such that truncating the last `k`
singular tuples yields a Schur-stable `r`-state reduced TPDS satisfying
`\|\mathscr{G} - \mathscr{G}_{\text{red}}\|_\infty \le 2 \max_i \sum_{j=r}^{r+k-1} \sigma_j^{(i)}`.
-/
theorem tbt_hInfty_error_bound {r k m l s : ℕ} [NeZero s]
    (sys : TPDS (r + k) m l s ℝ) (hStab : IsTPDSSchurStable sys)
    (hCtrl : IsTPDSControllable sys) (hObs : IsTPDSObservable sys) :
    ∃ (Zc Zo U S V : Tensor3 (r + k) (r + k) s ℝ) (σ : Fin s → Fin (r + k) → ℝ),
      ctrlGramian sys = tProd Zc (tTranspose Zc) ∧
      obsGramian sys = tProd Zo (tTranspose Zo) ∧
      IsTSVD (hankelFromFactors Zc Zo) U S V ∧
      (∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i) ∧
      (∀ idx : Fin s, Antitone (σ idx)) ∧
      (∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) ∧
      (let P_red :=
        tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)
      let Q_red :=
        tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)
      let sys_red := tbtReduce sys P_red Q_red
      IsTPDSSchurStable sys_red ∧
        transferHInftyNorm (fun z ↦ tpdsTransferFun sys z - tpdsTransferFun sys_red z) ≤
          2 * Finset.univ.sup' Finset.univ_nonempty
            (fun idx : Fin s ↦ ∑ j : Fin k, σ idx (Fin.natAdd r j))) := by
  obtain ⟨Zc, Zo, U, S, V, σ, _, hZc, _, hZo, hTSVD, hσ_pos, hσ_anti, _, hS_diag, _⟩ :=
    exists_balanced_tsvd_of_controllable_observable hCtrl hObs
  obtain ⟨hRed_stab, hBound⟩ :=
    tbt_hInfty_error_bound_of_factors hStab hZc hZo hTSVD.isTruncatedTSVD hS_diag hσ_pos
  exact ⟨Zc, Zo, U, S, V, σ, hZc, hZo, hTSVD, hσ_pos, hσ_anti, hS_diag, hRed_stab, hBound⟩

/-! ### 3. Concrete counterexamples for Proposition 4 proof errata -/

private noncomputable def witnessZc : Tensor3 2 2 1 ℝ := fun _ ↦ !![2, 1; 0, 1]
private noncomputable def witnessZcInv : Tensor3 2 2 1 ℝ := fun _ ↦ !![1 / 2, -1 / 2; 0, 1]
private noncomputable def witnessZo : Tensor3 2 2 1 ℝ := fun _ ↦ !![2, 0; -2, 1]
private noncomputable def witnessZoInv : Tensor3 2 2 1 ℝ := fun _ ↦ !![1 / 2, 0; 1, 1]
private noncomputable def witnessS : Tensor3 2 2 1 ℝ := fun _ ↦ Matrix.diagonal ![4, 1]

private noncomputable def witnessInvErrTPDS : TPDS 2 2 2 1 ℝ where
  A := 0
  B := witnessZc
  C := tTranspose witnessZo

private lemma tProd_witnessZc_inv : tProd witnessZc witnessZcInv = tId 2 1 := by
  ext d i j
  fin_cases d; fin_cases i <;> fin_cases j
  all_goals simp [tProd_frontalSlice, witnessZc, witnessZcInv]
  norm_num

private lemma tProd_witnessZo_inv : tProd witnessZo witnessZoInv = tId 2 1 := by
  ext d i j
  fin_cases d; fin_cases i <;> fin_cases j <;>
    simp [tProd_frontalSlice, witnessZo, witnessZoInv]

private lemma tPow_zero_succ (k : ℕ) : tPow (0 : Tensor3 2 2 1 ℝ) (k + 1) = 0 := by
  rw [tPow_succ, tProd_zero]

private lemma realFourierBlock_sOne {n m : ℕ} (A : Tensor3 n m 1 ℝ) :
    realFourierBlock A 0 = (A 0).map Complex.ofReal := by
  ext i j
  simp [realFourierBlock_def, fourierBlock_apply]

/-- **Counterexample to the transposed balancing inverse formula**: there exists a Schur-stable,
controllable, and observable real TPDS (`n = m = l = 2, s = 1`) with Gramian factors
`\mathscr{Z}_{\text{c}}, \mathscr{Z}_{\text{o}}` and complete T-SVD
`\mathscr{H} = \tilde{\mathscr{U}} \circledast \tilde{\mathscr{S}} \circledast`
`\tilde{\mathscr{V}}^\top` such that `\mathscr{T} = \mathscr{Z}_{\text{c}} \circledast`
`\tilde{\mathscr{V}} \circledast \tilde{\mathscr{S}}^{-1/2}` has true two-sided inverse
`\mathscr{T}^{-1} = (\mathscr{Z}_{\text{o}} \circledast \tilde{\mathscr{U}} \circledast
\tilde{\mathscr{S}}^{-1/2})^\top`, whereas the untransposed expression
`\mathscr{Z}_{\text{o}} \circledast \tilde{\mathscr{U}} \circledast \tilde{\mathscr{S}}^{-1/2}`
is neither a left nor a right T-inverse of `\mathscr{T}`. -/
theorem exists_full_balance_inv_formula_missing_transpose_false :
    ∃ (sys : TPDS 2 2 2 1 ℝ) (Zc Zo U S V : Tensor3 2 2 1 ℝ) (σ : Fin 1 → Fin 2 → ℝ),
      IsTPDSSchurStable sys ∧
      IsTPDSControllable sys ∧
      IsTPDSObservable sys ∧
      ctrlGramian sys = tProd Zc (tTranspose Zc) ∧
      obsGramian sys = tProd Zo (tTranspose Zo) ∧
      IsTSVD (hankelFromFactors Zc Zo) U S V ∧
      (∀ idx : Fin 1, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) ∧
      (∀ (idx : Fin 1) (i : Fin 2), 0 < σ idx i) ∧
      IsTInverse (tbtTransformP Zc V S) (tTranspose (tbtTransformQ Zo U S)) ∧
      tProd (tbtTransformQ Zo U S) (tbtTransformP Zc V S) ≠ tId 2 1 ∧
      tProd (tbtTransformP Zc V S) (tbtTransformQ Zo U S) ≠ tId 2 1 := by
  let U : Tensor3 2 2 1 ℝ := tId 2 1
  let V : Tensor3 2 2 1 ℝ := tId 2 1
  let σ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![4, 1]
  have hStab : IsTPDSSchurStable witnessInvErrTPDS := by
    rw [isTPDSSchurStable_iff, Matrix.isSchurStable_iff]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    cases k with
    | zero => omega
    | succ k =>
      change (bcirc (0 : Tensor3 2 2 1 ℝ)) ^ (k + 1) = 0
      rw [bcirc_zero, zero_pow (Nat.succ_ne_zero k)]
  have hCtrlTerm : ∀ k : ℕ, ctrlGramianTerm witnessInvErrTPDS (k + 1) = 0 := fun k ↦ by
    rw [ctrlGramianTerm_def]
    change tProd (tProd (tPow (0 : Tensor3 2 2 1 ℝ) (k + 1)) witnessZc) _ = 0
    rw [tPow_zero_succ, zero_tProd, zero_tProd]
  have hObsTerm : ∀ k : ℕ, obsGramianTerm witnessInvErrTPDS (k + 1) = 0 := fun k ↦ by
    rw [obsGramianTerm_def]
    change tProd (tProd (tPow (tTranspose (0 : Tensor3 2 2 1 ℝ)) (k + 1)) _) _ = 0
    rw [tTranspose_zero, tPow_zero_succ, zero_tProd, zero_tProd]
  have hCtrlEq : ctrlGramian witnessInvErrTPDS = tProd witnessZc (tTranspose witnessZc) := by
    ext d i j
    rw [ctrlGramian_apply, tsum_eq_single 0]
    · simp [ctrlGramianTerm_zero, witnessInvErrTPDS]
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => rw [hCtrlTerm k]; rfl
  have hObsEq : obsGramian witnessInvErrTPDS = tProd witnessZo (tTranspose witnessZo) := by
    ext d i j
    rw [obsGramian_apply, tsum_eq_single 0]
    · simp [obsGramianTerm_zero, witnessInvErrTPDS, tTranspose_tTranspose]
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => rw [hObsTerm k]; rfl
  have hIdPD : (bcirc (tId 2 1 : Tensor3 2 2 1 ℝ)).PosDef := by
    rw [bcirc_tId]; exact Matrix.PosDef.one
  have hCtrl : IsTPDSControllable witnessInvErrTPDS := by
    refine ⟨hStab.hasSummableCtrlGramian, ?_⟩
    rw [hCtrlEq]
    simpa only [tProd_tId] using posDef_conj_of_tInverse tProd_witnessZc_inv hIdPD
  have hObs : IsTPDSObservable witnessInvErrTPDS := by
    refine ⟨hStab.hasSummableObsGramian, ?_⟩
    rw [hObsEq]
    simpa only [tProd_tId] using posDef_conj_of_tInverse tProd_witnessZo_inv hIdPD
  have hTSVD : IsTSVD (hankelFromFactors witnessZc witnessZo) U witnessS V := by
    refine ⟨isTOrthogonal_tId, isTOrthogonal_tId, ?_, ?_⟩
    · intro d i j hij
      fin_cases d
      exact Matrix.diagonal_apply_ne _ (Fin.ne_of_val_ne hij)
    · rw [tId_tProd, tTranspose_tId, tProd_tId]
      ext d i j
      fin_cases d; fin_cases i <;> fin_cases j <;>
        simp [tProd_frontalSlice, tTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
          witnessZc, witnessZo, witnessS];
        norm_num
  have hS_blk : ∀ idx : Fin 1,
      realFourierBlock witnessS idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ) := by
    intro idx
    obtain rfl : idx = 0 := Subsingleton.elim idx 0
    rw [realFourierBlock_sOne]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessS, σ]
  have hσ_pos : ∀ (idx : Fin 1) (i : Fin 2), 0 < σ idx i := by
    intro idx i; fin_cases i <;> simp [σ]
  have hS_re : ∀ (idx : Fin 1) (i : Fin 2), (realFourierBlock witnessS idx i i).im = 0 := by
    intro idx i; rw [hS_blk idx]; simp
  have hS_pos' : ∀ (idx : Fin 1) (i : Fin 2), 0 < (realFourierBlock witnessS idx i i).re := by
    intro idx i; rw [hS_blk idx]; simpa using hσ_pos idx i
  have hInv : IsTInverse (tbtTransformP witnessZc V witnessS)
      (tTranspose (tbtTransformQ witnessZo U witnessS)) :=
    isTInverse_tbtTransformP_tTranspose_tbtTransformQ hTSVD.isTruncatedTSVD hS_re hS_pos'
  have hS_invSqrt : realFDiagInvSqrt witnessS = fun _ ↦ Matrix.diagonal ![1 / 2, 1] := by
    refine eq_of_realFourierBlock_eq fun idx ↦ ?_
    obtain rfl : idx = 0 := Subsingleton.elim idx 0
    rw [realFourierBlock_realFDiagInvSqrt, hS_blk 0, realFourierBlock_sOne]
    ext i j
    have h4 : (Real.sqrt 4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i <;> fin_cases j <;> simp [σ, h4]
  have hP_eq : tbtTransformP witnessZc V witnessS = fun _ ↦ !![1, 1; 0, 1] := by
    rw [tbtTransformP_def, tProd_tId, hS_invSqrt]
    ext d i j
    fin_cases d; fin_cases i <;> fin_cases j <;>
      simp [tProd_frontalSlice, witnessZc, Matrix.vecMul_diagonal]
  have hQ_eq : tbtTransformQ witnessZo U witnessS = fun _ ↦ !![1, 0; -1, 1] := by
    rw [tbtTransformQ_def, tProd_tId, hS_invSqrt]
    ext d i j
    fin_cases d; fin_cases i <;> fin_cases j <;>
      simp [tProd_frontalSlice, witnessZo, Matrix.vecMul_diagonal]
  refine ⟨witnessInvErrTPDS, witnessZc, witnessZo, U, witnessS, V, σ,
    hStab, hCtrl, hObs, hCtrlEq, hObsEq, hTSVD, hS_blk, hσ_pos, hInv, ?_, ?_⟩
  · intro hbad
    have h01 := congrFun (congrFun (congrFun hbad 0) 0) 1
    rw [hP_eq, hQ_eq] at h01
    simp [tProd_frontalSlice] at h01
  · intro hbad
    have h01 := congrFun (congrFun (congrFun hbad 0) 0) 1
    rw [hP_eq, hQ_eq] at h01
    simp [tProd_frontalSlice] at h01

private noncomputable def witnessSkewA : Tensor3 2 2 1 ℝ :=
  fun _ ↦ (3 / 5 : ℝ) • !![0, 1; -1, 0]

private noncomputable def witnessBalancedB : Tensor3 2 2 1 ℝ :=
  fun _ ↦ (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def witnessSchurTPDS : TPDS 2 2 2 1 ℝ where
  A := witnessSkewA
  B := witnessBalancedB
  C := witnessBalancedB

/-- **Counterexample to real Schur-complement matrices and unconjugated Lyapunov equations**:
there exists a Schur-stable, controllable, observable, and already-balanced real TPDS
(`n = m = l = 2, s = 1`) with `ctrlGramian sys = obsGramian sys = tId 2 1` such that, for
`z = Complex.I` on the unit circle, the Schur-complement state matrix `schurAhat` has strictly
nonzero imaginary part, the true conjugate-transpose Schur Lyapunov equation holds, and the
unconjugated-transpose Lyapunov equation fails. -/
theorem exists_schur_complement_nonreal_and_not_unconjugated_lyapunov :
    ∃ sys : TPDS 2 2 2 1 ℝ,
      IsTPDSSchurStable sys ∧
      IsTPDSControllable sys ∧
      IsTPDSObservable sys ∧
      ctrlGramian sys = tId 2 1 ∧
      obsGramian sys = tId 2 1 ∧
      let A_blk : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
        (realFourierBlock sys.A 0).submatrix finSumFinEquiv finSumFinEquiv
      let B_blk : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℂ :=
        (realFourierBlock sys.B 0).submatrix finSumFinEquiv id
      let Ahat := schurAhat A_blk Complex.I
      let Bhat := schurBhat A_blk B_blk Complex.I
      (Ahat 0 0).im ≠ 0 ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) - Ahat * 1 * Ahatᴴ - Bhat * Bhatᴴ).PosSemidef ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ) - Ahat * 1 * Ahatᵀ - Bhat * Bhatᵀ ≠ 0 := by
  have hStab : IsTPDSSchurStable witnessSchurTPDS := by
    rw [isTPDSSchurStable_iff, Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
    refine ⟨1, (16 / 25 : ℝ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ),
      Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), ?_⟩
    ext ⟨d, i⟩ ⟨e, j⟩
    fin_cases d; fin_cases e; fin_cases i <;> fin_cases j <;>
      simp [Matrix.steinLinearMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, bcirc_apply, witnessSchurTPDS, witnessSkewA] <;>
      norm_num
  have hCtrlLyap : SatisfiesCtrlTLyapunov witnessSchurTPDS (tId 2 1) := by
    rw [satisfiesCtrlTLyapunov_iff_bcirc]
    ext ⟨d, i⟩ ⟨e, j⟩
    fin_cases d; fin_cases e; fin_cases i <;> fin_cases j <;>
      simp [bcirc_tId, bcirc_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, witnessSchurTPDS, witnessSkewA, witnessBalancedB] <;> norm_num
  have hObsLyap : SatisfiesObsTLyapunov witnessSchurTPDS (tId 2 1) := by
    rw [satisfiesObsTLyapunov_iff_bcirc]
    ext ⟨d, i⟩ ⟨e, j⟩
    fin_cases d; fin_cases e; fin_cases i <;> fin_cases j <;>
      simp [bcirc_tId, bcirc_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, witnessSchurTPDS, witnessSkewA, witnessBalancedB] <;> norm_num
  have hCtrlEq : ctrlGramian witnessSchurTPDS = tId 2 1 :=
    ctrlGramian_eq_of_satisfiesCtrlTLyapunov hStab hCtrlLyap
  have hObsEq : obsGramian witnessSchurTPDS = tId 2 1 :=
    obsGramian_eq_of_satisfiesObsTLyapunov hStab hObsLyap
  have hCtrl : IsTPDSControllable witnessSchurTPDS :=
    ⟨hStab.hasSummableCtrlGramian, by rw [hCtrlEq, bcirc_tId]; exact Matrix.PosDef.one⟩
  have hObs : IsTPDSObservable witnessSchurTPDS :=
    ⟨hStab.hasSummableObsGramian, by rw [hObsEq, bcirc_tId]; exact Matrix.PosDef.one⟩
  let A_blk : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
    (realFourierBlock witnessSchurTPDS.A 0).submatrix finSumFinEquiv finSumFinEquiv
  let B_blk : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℂ :=
    (realFourierBlock witnessSchurTPDS.B 0).submatrix finSumFinEquiv id
  have hl : finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = (0 : Fin 2) := by
    rw [finSumFinEquiv_apply_left]; rfl
  have hr : finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = (1 : Fin 2) := by
    rw [finSumFinEquiv_apply_right]; rfl
  have hA11 : Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) - A_blk.toBlocks₁₁ =
      Matrix.of fun _ _ ↦ Complex.I := by
    ext i j; fin_cases i; fin_cases j
    simp [A_blk, Matrix.toBlocks₁₁, realFourierBlock_sOne, witnessSchurTPDS, witnessSkewA, hl]
  have hA11_inv : (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) - A_blk.toBlocks₁₁)⁻¹ =
      Matrix.of fun _ _ ↦ -Complex.I := by
    rw [hA11]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Complex.I_mul_I]
  have hAhat : schurAhat A_blk Complex.I = Matrix.of fun _ _ ↦ (9 / 25 : ℂ) * Complex.I := by
    rw [schurAhat_def, hA11_inv]
    ext i j; fin_cases i; fin_cases j
    simp [A_blk, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
      realFourierBlock_sOne, witnessSchurTPDS, witnessSkewA, Matrix.mul_apply, hl, hr]
    ring
  have hBhat : schurBhat A_blk B_blk Complex.I =
      !![(12 / 25 : ℂ) * Complex.I, (4 / 5 : ℂ)] := by
    rw [schurBhat_def, hA11_inv]
    ext i j; fin_cases i; fin_cases j
    · simp only [witnessSchurTPDS, Fin.isValue, realFourierBlock_sOne, witnessBalancedB,
        Nat.reduceAdd, Matrix.submatrix_apply, id_eq, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Matrix.toBlocks₂₁, witnessSkewA, Matrix.smul_of, Matrix.smul_cons, mul_zero, mul_one,
        Matrix.smul_empty, mul_neg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_neg_distrib, Finset.sum_singleton, neg_mul, Matrix.cons_val_zero, B_blk, A_blk]
      rw [hl, hr]; norm_num; ring
    · simp only [witnessSchurTPDS, Fin.isValue, realFourierBlock_sOne, witnessBalancedB,
        Nat.reduceAdd, Matrix.submatrix_apply, id_eq, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Matrix.toBlocks₂₁, witnessSkewA, Matrix.smul_of, Matrix.smul_cons, mul_zero, mul_one,
        Matrix.smul_empty, mul_neg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_neg_distrib, Finset.sum_singleton, neg_mul,
        Matrix.cons_val_one, B_blk, A_blk]
      rw [hl, hr]; norm_num
  have hIm : (schurAhat A_blk Complex.I 0 0).im ≠ 0 := by
    rw [hAhat]; simp
  have hPSD :
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) -
        schurAhat A_blk Complex.I * 1 * (schurAhat A_blk Complex.I)ᴴ -
        schurBhat A_blk B_blk Complex.I * (schurBhat A_blk B_blk Complex.I)ᴴ).PosSemidef := by
    have hzero :
        (1 : Matrix (Fin 1) (Fin 1) ℂ) -
          schurAhat A_blk Complex.I * 1 * (schurAhat A_blk Complex.I)ᴴ -
          schurBhat A_blk B_blk Complex.I * (schurBhat A_blk B_blk Complex.I)ᴴ = 0 := by
      rw [hAhat, hBhat]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, map_ofNat]
      ring_nf
      norm_num [Complex.I_sq]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  have hNe :
      (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        schurAhat A_blk Complex.I * 1 * (schurAhat A_blk Complex.I)ᵀ -
        schurBhat A_blk B_blk Complex.I * (schurBhat A_blk B_blk Complex.I)ᵀ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hAhat, hBhat] at h00
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    ring_nf at h00
    norm_num [Complex.I_sq] at h00
  exact ⟨witnessSchurTPDS, hStab, hCtrl, hObs, hCtrlEq, hObsEq, hIm, hPSD, hNe⟩

end Papers.arxiv_2504_14721

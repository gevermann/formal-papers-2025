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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Papers.arxiv_2504_14721.TProductAlgebra

/-!
# Controllability and Observability Gramians, Spectral Criteria, and T-Lyapunov Equations

This module formalizes the finite- and infinite-horizon controllability and observability Gramians
of discrete-time T-product-based dynamical systems (TPDSs), the Fourier-domain spectral
characterization of TPDS controllability and observability, the associated T-Lyapunov equations,
and the Kronecker discrete Fourier transform decoupling into frequency-block matrix Lyapunov
equations from Section III-A of `arXiv:2504.14721v1` in Lean with standard axioms.

## Main declarations

1. **Gramian summands, finite-horizon Gramians, and infinite-horizon Gramians**:
   `ctrlGramianTerm`, `obsGramianTerm`, `finiteCtrlGramian`, `finiteObsGramian`,
   `HasSummableCtrlGramian`, `HasSummableObsGramian`, `ctrlGramian`, `obsGramian`,
   `bcirc_ctrlGramianTerm`, `bcirc_obsGramianTerm`, `bcirc_finiteCtrlGramian`,
   `bcirc_finiteObsGramian`, `bcirc_ctrlGramian`, `bcirc_obsGramian`,
   `isTSymm_ctrlGramianTerm`, `isTSymm_obsGramianTerm`, `isTSymm_finiteCtrlGramian`,
   `isTSymm_finiteObsGramian`, `isTSymm_ctrlGramian`, `isTSymm_obsGramian`,
   `posSemidef_bcirc_ctrlGramianTerm`, `posSemidef_bcirc_obsGramianTerm`,
   `posSemidef_bcirc_finiteCtrlGramian`, `posSemidef_bcirc_finiteObsGramian`,
   `posSemidef_bcirc_ctrlGramian`, `posSemidef_bcirc_obsGramian`.
2. **Fourier-domain spectral criterion for TPDS controllability and observability**:
   `isHermitian_bcirc_of_isTSymm`, `isHermitian_realFourierBlock_of_isTSymm`,
   `posDef_bcirc_iff_posDef_realFourierBlock`,
   `posDef_bcirc_iff_eigenvalues_realFourierBlock_pos`, `exists_isTEVD_of_isTSymm`,
   `IsTPDSControllable`, `IsTPDSObservable`, `isTPDSControllable_iff_posDef_realFourierBlock`,
   `isTPDSObservable_iff_posDef_realFourierBlock`,
   `isTPDSControllable_iff_fourier_eigenvalues_pos`,
   `isTPDSObservable_iff_fourier_eigenvalues_pos`.
3. **T-Lyapunov equations**:
   `SatisfiesCtrlTLyapunov`, `SatisfiesObsTLyapunov`, `satisfiesCtrlTLyapunov_iff_bcirc`,
   `satisfiesObsTLyapunov_iff_bcirc`, `finiteCtrlGramian_tLyapunov_step`,
   `finiteObsGramian_tLyapunov_step`, `ctrlGramian_satisfiesCtrlTLyapunov`,
   `obsGramian_satisfiesObsTLyapunov`.
4. **Fourier-domain decoupling of T-Lyapunov equations and mode-3 evenness**:
   `realFourierBlock_tProd`, `realFourierBlock_tTranspose`, `eq_of_realFourierBlock_eq`,
   `mapTensor3_ofReal_eq_invFourierTensor_realFourierBlock`,
   `satisfiesCtrlTLyapunov_iff_realFourierBlock`, `satisfiesObsTLyapunov_iff_realFourierBlock`,
   `realFourierBlock_ctrlGramian_lyapunov`, `realFourierBlock_obsGramian_lyapunov`,
   `IsMode3Even`, `conjTranspose_realFourierBlock_eq_transpose_of_isMode3Even`,
   `satisfiesCtrlTLyapunov_iff_realFourierBlock_transposeLyapunov_of_isMode3Even`,
   `satisfiesObsTLyapunov_iff_realFourierBlock_transposeLyapunov_of_isMode3Even`,
   `exists_real_tpds_ctrlGramian_not_unconjugated_fourier_lyapunov`.

## Source correspondence

- Section III-A, Definition 9 (Eq. (7), lines 282–291): `ctrlGramianTerm`, `obsGramianTerm`,
  `finiteCtrlGramian`, `finiteObsGramian`, `HasSummableCtrlGramian`, `HasSummableObsGramian`,
  `ctrlGramian`, `obsGramian`.
- Section III-A, Proposition 1 (`prop:control`, lines 294–305):
  `isHermitian_realFourierBlock_of_isTSymm`, `posDef_bcirc_iff_posDef_realFourierBlock`,
  `posDef_bcirc_iff_eigenvalues_realFourierBlock_pos`, `exists_isTEVD_of_isTSymm`,
  `IsTPDSControllable`, `IsTPDSObservable`, `isTPDSControllable_iff_fourier_eigenvalues_pos`,
  `isTPDSObservable_iff_fourier_eigenvalues_pos`.
- Section III-A, Proposition 2 (`prop:lyapunov`, Eq. (8), lines 307–331):
  `SatisfiesCtrlTLyapunov`, `SatisfiesObsTLyapunov`, `satisfiesCtrlTLyapunov_iff_bcirc`,
  `satisfiesObsTLyapunov_iff_bcirc`, `ctrlGramian_satisfiesCtrlTLyapunov`,
  `obsGramian_satisfiesObsTLyapunov`.
- Section III-A, Corollary 3 (`coro:gramians`, lines 335–357):
  `satisfiesCtrlTLyapunov_iff_realFourierBlock`, `satisfiesObsTLyapunov_iff_realFourierBlock`,
  `realFourierBlock_ctrlGramian_lyapunov`, `realFourierBlock_obsGramian_lyapunov`,
  `IsMode3Even`, `satisfiesCtrlTLyapunov_iff_realFourierBlock_transposeLyapunov_of_isMode3Even`,
  `exists_real_tpds_ctrlGramian_not_unconjugated_fourier_lyapunov`.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. Controllability and observability Gramians -/

/-- The `k`-th summand `\mathscr{A}^k \circledast \mathscr{B} \circledast \mathscr{B}^\top
\circledast (\mathscr{A}^\top)^k` of the TPDS controllability Gramian series. -/
def ctrlGramianTerm {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) : Tensor3 n n s R :=
  tProd (tProd (tPow sys.A k) sys.B) (tProd (tTranspose sys.B) (tPow (tTranspose sys.A) k))

theorem ctrlGramianTerm_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    ctrlGramianTerm sys k =
      tProd (tProd (tPow sys.A k) sys.B)
        (tProd (tTranspose sys.B) (tPow (tTranspose sys.A) k)) := rfl

/-- The `k`-th summand `(\mathscr{A}^\top)^k \circledast \mathscr{C}^\top \circledast \mathscr{C}
\circledast \mathscr{A}^k` of the TPDS observability Gramian series. -/
def obsGramianTerm {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) : Tensor3 n n s R :=
  tProd (tProd (tPow (tTranspose sys.A) k) (tTranspose sys.C)) (tProd sys.C (tPow sys.A k))

theorem obsGramianTerm_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    obsGramianTerm sys k =
      tProd (tProd (tPow (tTranspose sys.A) k) (tTranspose sys.C))
        (tProd sys.C (tPow sys.A k)) := rfl

/-- Finite-horizon `K`-step controllability Gramian
`\sum_{k=0}^{K-1} \mathscr{A}^k \circledast \mathscr{B} \circledast \mathscr{B}^\top
\circledast (\mathscr{A}^\top)^k`. -/
def finiteCtrlGramian {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) : Tensor3 n n s R :=
  ∑ k ∈ Finset.range K, ctrlGramianTerm sys k

theorem finiteCtrlGramian_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    finiteCtrlGramian sys K = ∑ k ∈ Finset.range K, ctrlGramianTerm sys k := rfl

@[simp] theorem finiteCtrlGramian_zero {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) : finiteCtrlGramian sys 0 = 0 := by
  simp [finiteCtrlGramian]

theorem finiteCtrlGramian_succ {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    finiteCtrlGramian sys (K + 1) = finiteCtrlGramian sys K + ctrlGramianTerm sys K :=
  Finset.sum_range_succ _ K

theorem finiteCtrlGramian_succ' {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    finiteCtrlGramian sys (K + 1) =
      (∑ k ∈ Finset.range K, ctrlGramianTerm sys (k + 1)) + ctrlGramianTerm sys 0 :=
  Finset.sum_range_succ' _ K

/-- Finite-horizon `K`-step observability Gramian
`\sum_{k=0}^{K-1} (\mathscr{A}^\top)^k \circledast \mathscr{C}^\top \circledast \mathscr{C}
\circledast \mathscr{A}^k`. -/
def finiteObsGramian {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) : Tensor3 n n s R :=
  ∑ k ∈ Finset.range K, obsGramianTerm sys k

theorem finiteObsGramian_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    finiteObsGramian sys K = ∑ k ∈ Finset.range K, obsGramianTerm sys k := rfl

@[simp] theorem finiteObsGramian_zero {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) : finiteObsGramian sys 0 = 0 := by
  simp [finiteObsGramian]

theorem finiteObsGramian_succ {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    finiteObsGramian sys (K + 1) = finiteObsGramian sys K + obsGramianTerm sys K :=
  Finset.sum_range_succ _ K

theorem finiteObsGramian_succ' {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    finiteObsGramian sys (K + 1) =
      (∑ k ∈ Finset.range K, obsGramianTerm sys (k + 1)) + obsGramianTerm sys 0 :=
  Finset.sum_range_succ' _ K

/-- Entrywise summability of the infinite-horizon controllability Gramian series of a real TPDS. -/
def HasSummableCtrlGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) : Prop :=
  ∀ (d : Fin s) (i j : Fin n), Summable (fun k : ℕ ↦ ctrlGramianTerm sys k d i j)

theorem hasSummableCtrlGramian_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    HasSummableCtrlGramian sys ↔
      ∀ (d : Fin s) (i j : Fin n), Summable (fun k : ℕ ↦ ctrlGramianTerm sys k d i j) := Iff.rfl

@[simp, grind =] theorem hasSummableCtrlGramian_iff {n m l s : ℕ} {sys : TPDS n m l s ℝ} :
    HasSummableCtrlGramian sys ↔
      ∀ (d : Fin s) (i j : Fin n), Summable (fun k : ℕ ↦ ctrlGramianTerm sys k d i j) := Iff.rfl

/-- Entrywise summability of the infinite-horizon observability Gramian series of a real TPDS. -/
def HasSummableObsGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) : Prop :=
  ∀ (d : Fin s) (i j : Fin n), Summable (fun k : ℕ ↦ obsGramianTerm sys k d i j)

theorem hasSummableObsGramian_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    HasSummableObsGramian sys ↔
      ∀ (d : Fin s) (i j : Fin n), Summable (fun k : ℕ ↦ obsGramianTerm sys k d i j) := Iff.rfl

@[simp, grind =] theorem hasSummableObsGramian_iff {n m l s : ℕ} {sys : TPDS n m l s ℝ} :
    HasSummableObsGramian sys ↔
      ∀ (d : Fin s) (i j : Fin n), Summable (fun k : ℕ ↦ obsGramianTerm sys k d i j) := Iff.rfl

/-- Infinite-horizon controllability Gramian
`\mathscr{W}^{\text{c}} = \sum_{k=0}^\infty \mathscr{A}^k \circledast \mathscr{B} \circledast
\mathscr{B}^\top \circledast (\mathscr{A}^\top)^k \in \mathbb{R}^{n \times n \times s}`. -/
noncomputable def ctrlGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) : Tensor3 n n s ℝ :=
  fun d ↦ Matrix.of fun i j ↦ ∑' k : ℕ, ctrlGramianTerm sys k d i j

theorem ctrlGramian_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    ctrlGramian sys = fun d ↦ Matrix.of fun i j ↦ ∑' k : ℕ, ctrlGramianTerm sys k d i j := rfl

@[simp, grind =] theorem ctrlGramian_apply {n m l s : ℕ} (sys : TPDS n m l s ℝ)
    (d : Fin s) (i j : Fin n) :
    ctrlGramian sys d i j = ∑' k : ℕ, ctrlGramianTerm sys k d i j := rfl

/-- Infinite-horizon observability Gramian
`\mathscr{W}^{\text{o}} = \sum_{k=0}^\infty (\mathscr{A}^\top)^k \circledast \mathscr{C}^\top
\circledast \mathscr{C} \circledast \mathscr{A}^k \in \mathbb{R}^{n \times n \times s}`. -/
noncomputable def obsGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) : Tensor3 n n s ℝ :=
  fun d ↦ Matrix.of fun i j ↦ ∑' k : ℕ, obsGramianTerm sys k d i j

theorem obsGramian_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    obsGramian sys = fun d ↦ Matrix.of fun i j ↦ ∑' k : ℕ, obsGramianTerm sys k d i j := rfl

@[simp, grind =] theorem obsGramian_apply {n m l s : ℕ} (sys : TPDS n m l s ℝ)
    (d : Fin s) (i j : Fin n) :
    obsGramian sys d i j = ∑' k : ℕ, obsGramianTerm sys k d i j := rfl

/-- Factorization of `ctrlGramianTerm sys k` as `\mathscr{M}_k \circledast \mathscr{M}_k^\top`
where `\mathscr{M}_k = \mathscr{A}^k \circledast \mathscr{B}`. -/
theorem ctrlGramianTerm_eq_tProd_tTranspose {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    ctrlGramianTerm sys k =
      tProd (tProd (tPow sys.A k) sys.B) (tTranspose (tProd (tPow sys.A k) sys.B)) := by
  rw [ctrlGramianTerm_def, tTranspose_tProd, tTranspose_tPow]

/-- Factorization of `obsGramianTerm sys k` as `\mathscr{N}_k^\top \circledast \mathscr{N}_k`
where `\mathscr{N}_k = \mathscr{C} \circledast \mathscr{A}^k`. -/
theorem obsGramianTerm_eq_tTranspose_tProd {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    obsGramianTerm sys k =
      tProd (tTranspose (tProd sys.C (tPow sys.A k))) (tProd sys.C (tPow sys.A k)) := by
  rw [obsGramianTerm_def, tTranspose_tProd, tTranspose_tPow]

@[simp] theorem ctrlGramianTerm_zero {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) :
    ctrlGramianTerm sys 0 = tProd sys.B (tTranspose sys.B) := by
  rw [ctrlGramianTerm_def, tPow_zero, tPow_zero, tId_tProd, tProd_tId]

@[simp] theorem obsGramianTerm_zero {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) :
    obsGramianTerm sys 0 = tProd (tTranspose sys.C) sys.C := by
  rw [obsGramianTerm_def, tPow_zero, tPow_zero, tId_tProd, tProd_tId]

theorem ctrlGramianTerm_succ {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    ctrlGramianTerm sys (k + 1) =
      tProd (tProd sys.A (ctrlGramianTerm sys k)) (tTranspose sys.A) := by
  rw [ctrlGramianTerm_def, ctrlGramianTerm_def, tPow_succ' sys.A k,
    tPow_succ (tTranspose sys.A) k]
  simp only [tProd_assoc]

theorem obsGramianTerm_succ {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    obsGramianTerm sys (k + 1) =
      tProd (tProd (tTranspose sys.A) (obsGramianTerm sys k)) sys.A := by
  rw [obsGramianTerm_def, obsGramianTerm_def, tPow_succ' (tTranspose sys.A) k,
    tPow_succ sys.A k]
  simp only [tProd_assoc]

/-- Block-circulant representation of the `k`-th controllability Gramian summand:
`\xi(\mathscr{A}^k \circledast \mathscr{B} \circledast \mathscr{B}^\top \circledast
(\mathscr{A}^\top)^k) = \xi(\mathscr{A})^k \xi(\mathscr{B}) \xi(\mathscr{B})^\top
(\xi(\mathscr{A})^\top)^k`. -/
theorem bcirc_ctrlGramianTerm {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    bcirc (ctrlGramianTerm sys k) =
      (bcirc sys.A) ^ k * bcirc sys.B * (bcirc sys.B)ᵀ * ((bcirc sys.A)ᵀ) ^ k := by
  rw [ctrlGramianTerm_def, bcirc_tProd, bcirc_tProd, bcirc_tProd, bcirc_tPow, bcirc_tPow,
    bcirc_tTranspose, bcirc_tTranspose]
  simp only [Matrix.mul_assoc]

/-- Block-circulant representation of the `k`-th observability Gramian summand:
`\xi((\mathscr{A}^\top)^k \circledast \mathscr{C}^\top \circledast \mathscr{C} \circledast
\mathscr{A}^k) = (\xi(\mathscr{A})^\top)^k \xi(\mathscr{C})^\top \xi(\mathscr{C})
\xi(\mathscr{A})^k`. -/
theorem bcirc_obsGramianTerm {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (k : ℕ) :
    bcirc (obsGramianTerm sys k) =
      ((bcirc sys.A)ᵀ) ^ k * (bcirc sys.C)ᵀ * bcirc sys.C * (bcirc sys.A) ^ k := by
  rw [obsGramianTerm_def, bcirc_tProd, bcirc_tProd, bcirc_tProd, bcirc_tPow, bcirc_tPow,
    bcirc_tTranspose, bcirc_tTranspose]
  simp only [Matrix.mul_assoc]

private lemma bcirc_sum {ι : Type*} {n m s : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset ι) (f : ι → Tensor3 n m s R) :
    bcirc (∑ x ∈ S, f x) = ∑ x ∈ S, bcirc (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, bcirc_add, ih, Finset.sum_insert ha]

/-- Block-circulant representation of the `K`-step finite-horizon controllability Gramian. -/
theorem bcirc_finiteCtrlGramian {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    bcirc (finiteCtrlGramian sys K) =
      ∑ k ∈ Finset.range K,
        (bcirc sys.A) ^ k * bcirc sys.B * (bcirc sys.B)ᵀ * ((bcirc sys.A)ᵀ) ^ k := by
  rw [finiteCtrlGramian_def, bcirc_sum]
  exact Finset.sum_congr rfl fun k _ ↦ bcirc_ctrlGramianTerm sys k

/-- Block-circulant representation of the `K`-step finite-horizon observability Gramian. -/
theorem bcirc_finiteObsGramian {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    bcirc (finiteObsGramian sys K) =
      ∑ k ∈ Finset.range K,
        ((bcirc sys.A)ᵀ) ^ k * (bcirc sys.C)ᵀ * bcirc sys.C * (bcirc sys.A) ^ k := by
  rw [finiteObsGramian_def, bcirc_sum]
  exact Finset.sum_congr rfl fun k _ ↦ bcirc_obsGramianTerm sys k

/-- Under `HasSummableCtrlGramian sys`, every entry of the unfolded block-circulant controllability
Gramian series is summable. -/
theorem summable_bcirc_ctrlGramianTerm {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (h : HasSummableCtrlGramian sys) (p q : Fin s × Fin n) :
    Summable (fun k : ℕ ↦ bcirc (ctrlGramianTerm sys k) p q) :=
  h (p.1 - q.1) p.2 q.2

/-- Under `HasSummableObsGramian sys`, every entry of the unfolded block-circulant observability
Gramian series is summable. -/
theorem summable_bcirc_obsGramianTerm {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (h : HasSummableObsGramian sys) (p q : Fin s × Fin n) :
    Summable (fun k : ℕ ↦ bcirc (obsGramianTerm sys k) p q) :=
  h (p.1 - q.1) p.2 q.2

/-- The block-circulant matrix `\xi(\mathscr{W}^{\text{c}})` of the controllability Gramian equals
the entrywise infinite sum `\textbf{W}^{\text{c}} = \sum_{k=0}^\infty \xi(\mathscr{A})^k
\xi(\mathscr{B})\xi(\mathscr{B})^\top (\xi(\mathscr{A})^\top)^k`. -/
theorem bcirc_ctrlGramian {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableCtrlGramian sys) :
    bcirc (ctrlGramian sys) =
      (Matrix.of fun p q ↦
        ∑' k : ℕ,
          ((bcirc sys.A) ^ k * bcirc sys.B * (bcirc sys.B)ᵀ * ((bcirc sys.A)ᵀ) ^ k) p q) ∧
      ∀ p q : Fin s × Fin n,
        Summable fun k : ℕ ↦
          ((bcirc sys.A) ^ k * bcirc sys.B * (bcirc sys.B)ᵀ * ((bcirc sys.A)ᵀ) ^ k) p q := by
  refine ⟨?_, fun p q ↦ ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [bcirc_apply, ctrlGramian_apply, Matrix.of_apply]
    exact tsum_congr fun k ↦ by rw [← bcirc_apply (ctrlGramianTerm sys k), bcirc_ctrlGramianTerm]
  · simpa only [bcirc_ctrlGramianTerm] using summable_bcirc_ctrlGramianTerm h p q

/-- The block-circulant matrix `\xi(\mathscr{W}^{\text{o}})` of the observability Gramian equals
the entrywise infinite sum `\textbf{W}^{\text{o}} = \sum_{k=0}^\infty (\xi(\mathscr{A})^\top)^k
\xi(\mathscr{C})^\top \xi(\mathscr{C}) \xi(\mathscr{A})^k`. -/
theorem bcirc_obsGramian {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableObsGramian sys) :
    bcirc (obsGramian sys) =
      (Matrix.of fun p q ↦
        ∑' k : ℕ,
          (((bcirc sys.A)ᵀ) ^ k * (bcirc sys.C)ᵀ * bcirc sys.C * (bcirc sys.A) ^ k) p q) ∧
      ∀ p q : Fin s × Fin n,
        Summable fun k : ℕ ↦
          (((bcirc sys.A)ᵀ) ^ k * (bcirc sys.C)ᵀ * bcirc sys.C * (bcirc sys.A) ^ k) p q := by
  refine ⟨?_, fun p q ↦ ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [bcirc_apply, obsGramian_apply, Matrix.of_apply]
    exact tsum_congr fun k ↦ by rw [← bcirc_apply (obsGramianTerm sys k), bcirc_obsGramianTerm]
  · simpa only [bcirc_obsGramianTerm] using summable_bcirc_obsGramianTerm h p q

/-- Each summand of the controllability Gramian is T-symmetric. -/
theorem isTSymm_ctrlGramianTerm {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (k : ℕ) : IsTSymm (ctrlGramianTerm sys k) := by
  rw [ctrlGramianTerm_eq_tProd_tTranspose]
  exact isTSymm_tProd_tTranspose_self _

/-- Each summand of the observability Gramian is T-symmetric. -/
theorem isTSymm_obsGramianTerm {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (k : ℕ) : IsTSymm (obsGramianTerm sys k) := by
  rw [obsGramianTerm_eq_tTranspose_tProd]
  exact isTSymm_tTranspose_tProd_self _

private lemma isTSymm_sum {ι : Type*} {n s : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset ι) {f : ι → Tensor3 n n s R} (hf : ∀ x ∈ S, IsTSymm (f x)) :
    IsTSymm (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih =>
    rw [isTSymm_iff, Finset.sum_insert ha, tTranspose_add,
      hf a (Finset.mem_insert_self a S),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

/-- The finite-horizon controllability Gramian is T-symmetric. -/
theorem isTSymm_finiteCtrlGramian {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (K : ℕ) : IsTSymm (finiteCtrlGramian sys K) :=
  isTSymm_sum _ fun k _ ↦ isTSymm_ctrlGramianTerm sys k

/-- The finite-horizon observability Gramian is T-symmetric. -/
theorem isTSymm_finiteObsGramian {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (K : ℕ) : IsTSymm (finiteObsGramian sys K) :=
  isTSymm_sum _ fun k _ ↦ isTSymm_obsGramianTerm sys k

/-- The infinite-horizon controllability Gramian `\mathscr{W}^{\text{c}}` is T-symmetric. -/
theorem isTSymm_ctrlGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    IsTSymm (ctrlGramian sys) := by
  ext d i j
  simp only [tTranspose_apply, ctrlGramian_apply]
  refine tsum_congr fun k ↦ ?_
  exact congrFun (congrFun (congrFun (isTSymm_ctrlGramianTerm sys k) d) i) j

/-- The infinite-horizon observability Gramian `\mathscr{W}^{\text{o}}` is T-symmetric. -/
theorem isTSymm_obsGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    IsTSymm (obsGramian sys) := by
  ext d i j
  simp only [tTranspose_apply, obsGramian_apply]
  refine tsum_congr fun k ↦ ?_
  exact congrFun (congrFun (congrFun (isTSymm_obsGramianTerm sys k) d) i) j

/-- Positive semidefiniteness of the block-circulant matrix of each controllability Gramian
summand. -/
theorem posSemidef_bcirc_ctrlGramianTerm {n m l s : ℕ} (sys : TPDS n m l s ℝ) (k : ℕ) :
    (bcirc (ctrlGramianTerm sys k)).PosSemidef := by
  rw [ctrlGramianTerm_eq_tProd_tTranspose, bcirc_tProd, bcirc_tTranspose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Positive semidefiniteness of the block-circulant matrix of each observability Gramian
summand. -/
theorem posSemidef_bcirc_obsGramianTerm {n m l s : ℕ} (sys : TPDS n m l s ℝ) (k : ℕ) :
    (bcirc (obsGramianTerm sys k)).PosSemidef := by
  rw [obsGramianTerm_eq_tTranspose_tProd, bcirc_tProd, bcirc_tTranspose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Positive semidefiniteness of the block-circulant matrix of the finite-horizon controllability
Gramian. -/
theorem posSemidef_bcirc_finiteCtrlGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) (K : ℕ) :
    (bcirc (finiteCtrlGramian sys K)).PosSemidef := by
  rw [finiteCtrlGramian_def, bcirc_sum]
  exact Matrix.posSemidef_sum _ fun k _ ↦ posSemidef_bcirc_ctrlGramianTerm sys k

/-- Positive semidefiniteness of the block-circulant matrix of the finite-horizon observability
Gramian. -/
theorem posSemidef_bcirc_finiteObsGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) (K : ℕ) :
    (bcirc (finiteObsGramian sys K)).PosSemidef := by
  rw [finiteObsGramian_def, bcirc_sum]
  exact Matrix.posSemidef_sum _ fun k _ ↦ posSemidef_bcirc_obsGramianTerm sys k

private lemma posSemidef_matrix_of_tsum {ι : Type*} [Finite ι]
    {M : ℕ → Matrix ι ι ℝ} (hM : ∀ k : ℕ, (M k).PosSemidef)
    (hsum : ∀ p q : ι, Summable (fun k : ℕ ↦ M k p q)) :
    (Matrix.of fun p q : ι ↦ ∑' k : ℕ, M k p q).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    refine tsum_congr fun k ↦ ?_
    simpa using congrFun (congrFun (hM k).isHermitian p) q
  · have hquad_sum : ∀ p q : ι, Summable (fun k : ℕ ↦ x p * (M k p q * x q)) :=
      fun p q ↦ ((hsum p q).mul_right (x q)).mul_left (x p)
    have hquad_eq :
        star x ⬝ᵥ ((Matrix.of fun p q : ι ↦ ∑' k : ℕ, M k p q) *ᵥ x) =
          ∑' k : ℕ, star x ⬝ᵥ (M k *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
      have h1 : ∀ p q : ι,
          x p * ((∑' k : ℕ, M k p q) * x q) = ∑' k : ℕ, x p * (M k p q * x q) :=
        fun p q ↦ by
          rw [← Summable.tsum_mul_right (x q) (hsum p q),
            ← Summable.tsum_mul_left (x p) ((hsum p q).mul_right (x q))]
      simp_rw [h1, ← Summable.tsum_finsetSum (fun q _ ↦ hquad_sum _ q)]
      rw [← Summable.tsum_finsetSum fun p _ ↦ summable_sum fun q _ ↦ hquad_sum p q]
    rw [hquad_eq]
    exact tsum_nonneg fun k ↦ (hM k).dotProduct_mulVec_nonneg x

/-- Under `HasSummableCtrlGramian sys`, the block-circulant matrix `\xi(\mathscr{W}^{\text{c}})`
of the infinite-horizon controllability Gramian is positive semidefinite. -/
theorem posSemidef_bcirc_ctrlGramian {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (h : HasSummableCtrlGramian sys) :
    (bcirc (ctrlGramian sys)).PosSemidef :=
  posSemidef_matrix_of_tsum (posSemidef_bcirc_ctrlGramianTerm sys)
    (summable_bcirc_ctrlGramianTerm h)

/-- Under `HasSummableObsGramian sys`, the block-circulant matrix `\xi(\mathscr{W}^{\text{o}})`
of the infinite-horizon observability Gramian is positive semidefinite. -/
theorem posSemidef_bcirc_obsGramian {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (h : HasSummableObsGramian sys) :
    (bcirc (obsGramian sys)).PosSemidef :=
  posSemidef_matrix_of_tsum (posSemidef_bcirc_obsGramianTerm sys)
    (summable_bcirc_obsGramianTerm h)

/-! ### 2. Fourier-domain spectral criterion for TPDS controllability and observability -/

/-- If `W` is T-symmetric, then `\xi(W)` is a symmetric matrix. -/
theorem isSymm_bcirc_of_isTSymm {n s : ℕ} {R : Type*} {W : Tensor3 n n s R} (hW : IsTSymm W) :
    (bcirc W).IsSymm := by
  rw [Matrix.IsSymm, ← bcirc_tTranspose, hW]

/-- If `W : Tensor3 n n s ℝ` is T-symmetric, then `\xi(W)` is Hermitian. -/
theorem isHermitian_bcirc_of_isTSymm {n s : ℕ} {W : Tensor3 n n s ℝ} (hW : IsTSymm W) :
    (bcirc W).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact isSymm_bcirc_of_isTSymm hW

/-- Embedding a T-symmetric real tensor into complex entries yields a T-Hermitian complex
tensor. -/
theorem isTHermitian_mapTensor3_ofReal_of_isTSymm {n s : ℕ} {W : Tensor3 n n s ℝ}
    (hW : IsTSymm W) : IsTHermitian (mapTensor3 Complex.ofReal W) := by
  ext d i j
  simp only [tConjTranspose_apply, mapTensor3_apply, RCLike.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun (congrFun hW d) i) j)

/-- For any T-symmetric real tensor `W`, every Fourier frequency block `realFourierBlock W k` is a
Hermitian complex matrix. -/
theorem isHermitian_realFourierBlock_of_isTSymm {n s : ℕ} {W : Tensor3 n n s ℝ}
    (hW : IsTSymm W) (k : Fin s) : (realFourierBlock W k).IsHermitian := by
  rw [Matrix.IsHermitian, realFourierBlock_def, ← fourierBlock_tConjTranspose,
    isTHermitian_mapTensor3_ofReal_of_isTSymm hW]

private lemma isHermitian_map_ofReal_iff {ι : Type*} (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).IsHermitian ↔ M.IsHermitian := by
  simp only [Matrix.IsHermitian]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij := congrFun (congrFun h i) j
    simpa [Matrix.conjTranspose_apply] using hij
  · have hij := congrFun (congrFun h i) j
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal hij

private lemma dotProduct_map_ofReal_mulVec_of_isHermitian {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (z : ι → ℂ) :
    star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) =
      ((star (fun p ↦ (z p).re) ⬝ᵥ (M *ᵥ fun p ↦ (z p).re) +
        star (fun p ↦ (z p).im) ⬝ᵥ (M *ᵥ fun p ↦ (z p).im) : ℝ) : ℂ) := by
  have hsymm : ∀ p q : ι, M q p = M p q := fun p q ↦ by
    simpa using congrFun (congrFun hM p) q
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

private lemma posDef_map_ofReal_iff {ι : Type*} [Finite ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).PosDef ↔ M.PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
    isHermitian_map_ofReal_iff]
  refine and_congr_right fun hM ↦ ⟨fun h x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz : (fun p : ι ↦ (x p : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      ext p
      exact Complex.ofReal_eq_zero.mp (congrFun h0 p)
    have hpos := h hz
    rw [dotProduct_map_ofReal_mulVec_of_isHermitian hM] at hpos
    exact Complex.zero_lt_real.mp (by simpa using hpos)
  · rw [dotProduct_map_ofReal_mulVec_of_isHermitian hM]
    suffices hre :
        0 < star (fun p ↦ (z p).re) ⬝ᵥ (M *ᵥ fun p ↦ (z p).re) +
          star (fun p ↦ (z p).im) ⬝ᵥ (M *ᵥ fun p ↦ (z p).im) by
      exact_mod_cast hre
    let x : ι → ℝ := fun p ↦ (z p).re
    let y : ι → ℝ := fun p ↦ (z p).im
    have hnonneg : ∀ v : ι → ℝ, 0 ≤ star v ⬝ᵥ (M *ᵥ v) := fun v ↦ by
      by_cases hv : v = 0
      · subst hv; simp
      · exact (h hv).le
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hz
      ext p
      exact Complex.ext (congrFun hnot.1 p) (congrFun hnot.2 p)
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (h hx) (hnonneg y)
    · exact add_pos_of_nonneg_of_pos (hnonneg x) (h hy)

private lemma isHermitian_blockDiagRect_iff {ι α R : Type*} [DecidableEq ι]
    [AddMonoid R] [StarAddMonoid R] (B : ι → Matrix α α R) :
    (Matrix.blockDiagRect B).IsHermitian ↔ ∀ k : ι, (B k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagRect_conjTranspose]
  refine ⟨fun h k ↦ ?_, fun h ↦ congrArg Matrix.blockDiagRect (funext h)⟩
  ext i j
  simpa [Matrix.blockDiagRect_apply] using congrFun (congrFun h (k, i)) (k, j)

private lemma dotProduct_blockDiagRect_mulVec {ι α R : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype α] [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    (B : ι → Matrix α α R) (z : ι × α → R) :
    star z ⬝ᵥ (Matrix.blockDiagRect B *ᵥ z) =
      ∑ k : ι, star (fun i ↦ z (k, i)) ⬝ᵥ (B k *ᵥ fun i ↦ z (k, i)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [dotProduct, Pi.star_apply, Matrix.blockDiagRect_mulVec]

private lemma posDef_blockDiagRect_iff {ι α R : Type*} [DecidableEq ι] [Finite ι] [Finite α]
    [Ring R] [PartialOrder R] [StarRing R] [IsOrderedCancelAddMonoid R] (B : ι → Matrix α α R) :
    (Matrix.blockDiagRect B).PosDef ↔ ∀ k : ι, (B k).PosDef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hsub : (Matrix.blockDiagRect B).submatrix (fun i ↦ (k, i)) (fun i ↦ (k, i)) = B k := by
      ext i j; simp [Matrix.blockDiagRect_apply]
    rw [← hsub]
    exact h.submatrix fun i j hij ↦ congrArg Prod.snd hij
  · rw [Matrix.posDef_iff_dotProduct_mulVec, isHermitian_blockDiagRect_iff]
    refine ⟨fun k ↦ (h k).isHermitian, fun z hz ↦ ?_⟩
    rw [dotProduct_blockDiagRect_mulVec]
    obtain ⟨⟨k₀, i₀⟩, hne⟩ : ∃ p : ι × α, z p ≠ 0 := Function.ne_iff.mp hz
    have hzk₀ : (fun i ↦ z (k₀, i)) ≠ 0 := fun h0 ↦ hne (congrFun h0 i₀)
    refine Finset.sum_pos'
      (fun k _ ↦ (h k).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ z (k, i)))
      ⟨k₀, Finset.mem_univ k₀, (h k₀).dotProduct_mulVec_pos hzk₀⟩

/-- The block-circulant matrix `\xi(W)` of a real third-order tensor `W` is positive definite if
and only if every Fourier frequency block `realFourierBlock W k` is positive definite. -/
theorem posDef_bcirc_iff_posDef_realFourierBlock {n s : ℕ} [NeZero s] (W : Tensor3 n n s ℝ) :
    (bcirc W).PosDef ↔ ∀ k : Fin s, (realFourierBlock W k).PosDef := by
  let U : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ :=
    Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
  have hU₁ : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hU₂ : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_conjTranspose_mul_self s,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hUinj : Function.Injective U.mulVec := fun x y h ↦ by
    have := congrArg (Uᴴ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hU₂] using this
  have hUHinj : Function.Injective Uᴴ.mulVec := fun x y h ↦ by
    have := congrArg (U *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hU₁] using this
  have hdft :
      U * bcirc (mapTensor3 Complex.ofReal W) * Uᴴ =
        Matrix.blockDiagRect (realFourierBlock W) := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      dft_kronecker_bcirc_mul_conjTranspose]
    rfl
  rw [← posDef_map_ofReal_iff (bcirc W), map_bcirc, ← posDef_blockDiagRect_iff]
  constructor
  · intro h
    have hconj : (U * bcirc (mapTensor3 Complex.ofReal W) * Uᴴ).PosDef := by
      simpa [Matrix.conjTranspose_conjTranspose] using
        h.conjTranspose_mul_mul_same hUHinj
    rwa [hdft] at hconj
  · intro h
    have hconj : (Uᴴ * Matrix.blockDiagRect (realFourierBlock W) * U).PosDef :=
      h.conjTranspose_mul_mul_same hUinj
    rwa [← hdft, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂, Matrix.one_mul,
      Matrix.mul_assoc, hU₂, Matrix.mul_one] at hconj

/-- For a T-symmetric real tensor `W`, `\xi(W)` is positive definite if and only if all eigenvalues
of every Fourier frequency block `realFourierBlock W k` are strictly positive. -/
theorem posDef_bcirc_iff_eigenvalues_realFourierBlock_pos {n s : ℕ} [NeZero s]
    {W : Tensor3 n n s ℝ} (hW : IsTSymm W) :
    (bcirc W).PosDef ↔
      ∀ (k : Fin s) (i : Fin n),
        0 < (isHermitian_realFourierBlock_of_isTSymm hW k).eigenvalues i := by
  rw [posDef_bcirc_iff_posDef_realFourierBlock]
  exact forall_congr' fun k ↦
    (isHermitian_realFourierBlock_of_isTSymm hW k).posDef_iff_eigenvalues_pos

/-- Every T-symmetric real tensor `W` admits a T-eigenvalue decomposition
`\mathscr{W} = \mathscr{U} \circledast \mathscr{D} \circledast \mathscr{U}^*` whose F-diagonal
factor `\mathscr{D}` has Fourier frequency blocks equal to the diagonal matrices of eigenvalues of
`realFourierBlock W k`. -/
theorem exists_isTEVD_of_isTSymm {n s : ℕ} [NeZero s] {W : Tensor3 n n s ℝ} (hW : IsTSymm W) :
    ∃ (U D : Tensor3 n n s ℂ),
      IsTUnitary U ∧
        IsTEVD (mapTensor3 Complex.ofReal W) U D (tConjTranspose U) ∧
        ∀ (k : Fin s) (i : Fin n),
          fourierBlock D k i i =
            ((isHermitian_realFourierBlock_of_isTSymm hW k).eigenvalues i : ℂ) := by
  let hH := isHermitian_realFourierBlock_of_isTSymm hW
  let U : Tensor3 n n s ℂ :=
    invFourierTensor fun k ↦ ((hH k).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let D : Tensor3 n n s ℂ :=
    invFourierTensor fun k ↦ Matrix.diagonal (RCLike.ofReal ∘ (hH k).eigenvalues)
  have hU : IsTUnitary U := isTUnitary_invFourierTensor fun k ↦ ((hH k).eigenvectorUnitary).2
  have hD : IsFDiag D :=
    isFDiag_invFourierTensor fun k i j hij ↦ Matrix.diagonal_apply_ne _ hij
  refine ⟨U, D, hU, ⟨hU, hD, eq_of_fourierBlock_eq fun k ↦ ?_⟩, fun k i ↦ ?_⟩
  · rw [fourierBlock_tProd, fourierBlock_tProd, fourierBlock_tConjTranspose,
      fourierBlock_invFourierTensor, fourierBlock_invFourierTensor]
    exact (hH k).spectral_theorem
  · change fourierBlock (invFourierTensor _) k i i = _
    rw [fourierBlock_invFourierTensor]
    simp

/-- A discrete-time real TPDS is **controllable** if its controllability Gramian series is entrywise
summable and the block-circulant controllability Gramian `\xi(\mathscr{W}^{\text{c}})` is positive
definite. -/
def IsTPDSControllable {n m l s : ℕ} (sys : TPDS n m l s ℝ) : Prop :=
  HasSummableCtrlGramian sys ∧ (bcirc (ctrlGramian sys)).PosDef

theorem isTPDSControllable_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    IsTPDSControllable sys ↔
      HasSummableCtrlGramian sys ∧ (bcirc (ctrlGramian sys)).PosDef := Iff.rfl

@[simp, grind =] theorem isTPDSControllable_iff {n m l s : ℕ} {sys : TPDS n m l s ℝ} :
    IsTPDSControllable sys ↔
      HasSummableCtrlGramian sys ∧ (bcirc (ctrlGramian sys)).PosDef := Iff.rfl

/-- A discrete-time real TPDS is **observable** if its observability Gramian series is entrywise
summable and the block-circulant observability Gramian `\xi(\mathscr{W}^{\text{o}})` is positive
definite. -/
def IsTPDSObservable {n m l s : ℕ} (sys : TPDS n m l s ℝ) : Prop :=
  HasSummableObsGramian sys ∧ (bcirc (obsGramian sys)).PosDef

theorem isTPDSObservable_def {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    IsTPDSObservable sys ↔
      HasSummableObsGramian sys ∧ (bcirc (obsGramian sys)).PosDef := Iff.rfl

@[simp, grind =] theorem isTPDSObservable_iff {n m l s : ℕ} {sys : TPDS n m l s ℝ} :
    IsTPDSObservable sys ↔
      HasSummableObsGramian sys ∧ (bcirc (obsGramian sys)).PosDef := Iff.rfl

/-- A real TPDS is controllable if and only if its controllability Gramian series is summable and
every Fourier frequency block of `\mathscr{W}^{\text{c}}` is positive definite. -/
theorem isTPDSControllable_iff_posDef_realFourierBlock {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) :
    IsTPDSControllable sys ↔
      HasSummableCtrlGramian sys ∧
        ∀ k : Fin s, (realFourierBlock (ctrlGramian sys) k).PosDef := by
  rw [isTPDSControllable_iff, posDef_bcirc_iff_posDef_realFourierBlock]

/-- A real TPDS is observable if and only if its observability Gramian series is summable and
every Fourier frequency block of `\mathscr{W}^{\text{o}}` is positive definite. -/
theorem isTPDSObservable_iff_posDef_realFourierBlock {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) :
    IsTPDSObservable sys ↔
      HasSummableObsGramian sys ∧
        ∀ k : Fin s, (realFourierBlock (obsGramian sys) k).PosDef := by
  rw [isTPDSObservable_iff, posDef_bcirc_iff_posDef_realFourierBlock]

/-- **Spectral characterization of TPDS controllability**: the input-output TPDS is controllable if
and only if its controllability Gramian series is summable and all eigenvalues of every Fourier
frequency block of `\mathscr{W}^{\text{c}}` are strictly positive. -/
theorem isTPDSControllable_iff_fourier_eigenvalues_pos {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) :
    IsTPDSControllable sys ↔
      HasSummableCtrlGramian sys ∧
        ∀ (k : Fin s) (i : Fin n),
          0 < (isHermitian_realFourierBlock_of_isTSymm
            (isTSymm_ctrlGramian sys) k).eigenvalues i := by
  rw [isTPDSControllable_iff,
    posDef_bcirc_iff_eigenvalues_realFourierBlock_pos (isTSymm_ctrlGramian sys)]

/-- **Spectral characterization of TPDS observability**: the input-output TPDS is observable if and
only if its observability Gramian series is summable and all eigenvalues of every Fourier frequency
block of `\mathscr{W}^{\text{o}}` are strictly positive. -/
theorem isTPDSObservable_iff_fourier_eigenvalues_pos {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) :
    IsTPDSObservable sys ↔
      HasSummableObsGramian sys ∧
        ∀ (k : Fin s) (i : Fin n),
          0 < (isHermitian_realFourierBlock_of_isTSymm
            (isTSymm_obsGramian sys) k).eigenvalues i := by
  rw [isTPDSObservable_iff,
    posDef_bcirc_iff_eigenvalues_realFourierBlock_pos (isTSymm_obsGramian sys)]

/-! ### 3. T-Lyapunov equations for controllability and observability Gramians -/

/-- Controllability T-Lyapunov equation predicate:
`\mathscr{W}^{\text{c}} - \mathscr{A} \circledast \mathscr{W}^{\text{c}} \circledast
\mathscr{A}^\top = \mathscr{B} \circledast \mathscr{B}^\top`. -/
def SatisfiesCtrlTLyapunov {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (sys : TPDS n m l s R) (Wc : Tensor3 n n s R) : Prop :=
  Wc - tProd (tProd sys.A Wc) (tTranspose sys.A) = tProd sys.B (tTranspose sys.B)

theorem satisfiesCtrlTLyapunov_def {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (sys : TPDS n m l s R) (Wc : Tensor3 n n s R) :
    SatisfiesCtrlTLyapunov sys Wc ↔
      Wc - tProd (tProd sys.A Wc) (tTranspose sys.A) = tProd sys.B (tTranspose sys.B) := Iff.rfl

@[simp, grind =] theorem satisfiesCtrlTLyapunov_iff {n m l s : ℕ} {R : Type*}
    [NonUnitalNonAssocRing R] {sys : TPDS n m l s R} {Wc : Tensor3 n n s R} :
    SatisfiesCtrlTLyapunov sys Wc ↔
      Wc - tProd (tProd sys.A Wc) (tTranspose sys.A) = tProd sys.B (tTranspose sys.B) := Iff.rfl

/-- Observability T-Lyapunov equation predicate:
`\mathscr{A}^\top \circledast \mathscr{W}^{\text{o}} \circledast \mathscr{A} -
\mathscr{W}^{\text{o}} = -\mathscr{C}^\top \circledast \mathscr{C}`. -/
def SatisfiesObsTLyapunov {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (sys : TPDS n m l s R) (Wo : Tensor3 n n s R) : Prop :=
  tProd (tProd (tTranspose sys.A) Wo) sys.A - Wo = -tProd (tTranspose sys.C) sys.C

theorem satisfiesObsTLyapunov_def {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (sys : TPDS n m l s R) (Wo : Tensor3 n n s R) :
    SatisfiesObsTLyapunov sys Wo ↔
      tProd (tProd (tTranspose sys.A) Wo) sys.A - Wo = -tProd (tTranspose sys.C) sys.C := Iff.rfl

@[simp, grind =] theorem satisfiesObsTLyapunov_iff {n m l s : ℕ} {R : Type*}
    [NonUnitalNonAssocRing R] {sys : TPDS n m l s R} {Wo : Tensor3 n n s R} :
    SatisfiesObsTLyapunov sys Wo ↔
      tProd (tProd (tTranspose sys.A) Wo) sys.A - Wo = -tProd (tTranspose sys.C) sys.C := Iff.rfl

/-- Equivalence between the controllability T-Lyapunov equation and the matrix Lyapunov equation
for the unfolded block-circulant representation. -/
theorem satisfiesCtrlTLyapunov_iff_bcirc {n m l s : ℕ} [NeZero s] {R : Type*}
    [NonUnitalNonAssocRing R] (sys : TPDS n m l s R) (Wc : Tensor3 n n s R) :
    SatisfiesCtrlTLyapunov sys Wc ↔
      bcirc Wc - bcirc sys.A * bcirc Wc * (bcirc sys.A)ᵀ = bcirc sys.B * (bcirc sys.B)ᵀ := by
  rw [satisfiesCtrlTLyapunov_iff, ← bcirc_inj, bcirc_sub, bcirc_tProd, bcirc_tProd,
    bcirc_tTranspose, bcirc_tProd, bcirc_tTranspose]

/-- Equivalence between the observability T-Lyapunov equation and the matrix Lyapunov equation
for the unfolded block-circulant representation. -/
theorem satisfiesObsTLyapunov_iff_bcirc {n m l s : ℕ} [NeZero s] {R : Type*}
    [NonUnitalNonAssocRing R] (sys : TPDS n m l s R) (Wo : Tensor3 n n s R) :
    SatisfiesObsTLyapunov sys Wo ↔
      (bcirc sys.A)ᵀ * bcirc Wo * bcirc sys.A - bcirc Wo = -(bcirc sys.C)ᵀ * bcirc sys.C := by
  rw [satisfiesObsTLyapunov_iff, ← bcirc_inj, bcirc_sub, bcirc_tProd, bcirc_tProd,
    bcirc_tTranspose, bcirc_neg, bcirc_tProd, bcirc_tTranspose, Matrix.neg_mul]

private lemma tProd_sum_right {ι : Type*} {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Tensor3 n m s R) (S : Finset ι) (f : ι → Tensor3 m h s R) :
    tProd A (∑ x ∈ S, f x) = ∑ x ∈ S, tProd A (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, tProd_add, ih, Finset.sum_insert ha]

private lemma tProd_sum_left {ι : Type*} {n m h s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (S : Finset ι) (f : ι → Tensor3 n m s R) (B : Tensor3 m h s R) :
    tProd (∑ x ∈ S, f x) B = ∑ x ∈ S, tProd (f x) B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, add_tProd, ih, Finset.sum_insert ha]

/-- Finite-horizon telescoping T-Lyapunov step for the controllability Gramian:
`\mathscr{W}^{\text{c}}_{K+1} - \mathscr{A} \circledast \mathscr{W}^{\text{c}}_K \circledast
\mathscr{A}^\top = \mathscr{B} \circledast \mathscr{B}^\top`. -/
theorem finiteCtrlGramian_tLyapunov_step {n m l s : ℕ} [NeZero s] {R : Type*} [Ring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    finiteCtrlGramian sys (K + 1) -
        tProd (tProd sys.A (finiteCtrlGramian sys K)) (tTranspose sys.A) =
      tProd sys.B (tTranspose sys.B) := by
  rw [finiteCtrlGramian_succ', ctrlGramianTerm_zero, finiteCtrlGramian_def,
    tProd_sum_right, tProd_sum_left]
  have hsum :
      (∑ k ∈ Finset.range K, ctrlGramianTerm sys (k + 1)) =
        ∑ k ∈ Finset.range K,
          tProd (tProd sys.A (ctrlGramianTerm sys k)) (tTranspose sys.A) :=
    Finset.sum_congr rfl fun k _ ↦ ctrlGramianTerm_succ sys k
  rw [hsum, add_sub_cancel_left]

/-- Finite-horizon telescoping T-Lyapunov step for the observability Gramian:
`\mathscr{A}^\top \circledast \mathscr{W}^{\text{o}}_K \circledast \mathscr{A} -
\mathscr{W}^{\text{o}}_{K+1} = -\mathscr{C}^\top \circledast \mathscr{C}`. -/
theorem finiteObsGramian_tLyapunov_step {n m l s : ℕ} [NeZero s] {R : Type*} [Ring R]
    (sys : TPDS n m l s R) (K : ℕ) :
    tProd (tProd (tTranspose sys.A) (finiteObsGramian sys K)) sys.A -
        finiteObsGramian sys (K + 1) =
      -tProd (tTranspose sys.C) sys.C := by
  rw [finiteObsGramian_succ', obsGramianTerm_zero, finiteObsGramian_def,
    tProd_sum_right, tProd_sum_left]
  have hsum :
      (∑ k ∈ Finset.range K, obsGramianTerm sys (k + 1)) =
        ∑ k ∈ Finset.range K,
          tProd (tProd (tTranspose sys.A) (obsGramianTerm sys k)) sys.A :=
    Finset.sum_congr rfl fun k _ ↦ obsGramianTerm_succ sys k
  rw [← hsum, sub_add_cancel_left]

private lemma summable_tProd_right {n m h s : ℕ} (A : Tensor3 n m s ℝ)
    {B : ℕ → Tensor3 m h s ℝ}
    (hB : ∀ (d : Fin s) (i : Fin m) (j : Fin h), Summable (fun k : ℕ ↦ B k d i j))
    (d : Fin s) (i : Fin n) (j : Fin h) :
    Summable (fun k : ℕ ↦ tProd A (B k) d i j) := by
  have hfn :
      (fun k : ℕ ↦ tProd A (B k) d i j) =
        fun k : ℕ ↦ ∑ c : Fin s, ∑ r : Fin m, A (d - c) i r * B k c r j := by
    ext k
    simp [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply]
  rw [hfn]
  exact summable_sum fun c _ ↦ summable_sum fun r _ ↦ (hB c r j).mul_left (A (d - c) i r)

private lemma tProd_tsum_right {n m h s : ℕ} (A : Tensor3 n m s ℝ)
    {B : ℕ → Tensor3 m h s ℝ}
    (hB : ∀ (d : Fin s) (i : Fin m) (j : Fin h), Summable (fun k : ℕ ↦ B k d i j))
    (d : Fin s) (i : Fin n) (j : Fin h) :
    tProd A (fun c ↦ Matrix.of fun r q ↦ ∑' k : ℕ, B k c r q) d i j =
      ∑' k : ℕ, tProd A (B k) d i j := by
  simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
  have h1 : ∀ c : Fin s, ∀ r : Fin m,
      A (d - c) i r * ∑' k : ℕ, B k c r j = ∑' k : ℕ, A (d - c) i r * B k c r j :=
    fun c r ↦ (Summable.tsum_mul_left (A (d - c) i r) (hB c r j)).symm
  simp_rw [h1, ← Summable.tsum_finsetSum (fun r _ ↦ (hB _ r j).mul_left (A (d - _) i r))]
  rw [← Summable.tsum_finsetSum fun c _ ↦
    summable_sum fun r _ ↦ (hB c r j).mul_left (A (d - c) i r)]

private lemma summable_tProd_left {n m h s : ℕ} {A : ℕ → Tensor3 n m s ℝ}
    (hA : ∀ (d : Fin s) (i : Fin n) (j : Fin m), Summable (fun k : ℕ ↦ A k d i j))
    (B : Tensor3 m h s ℝ) (d : Fin s) (i : Fin n) (j : Fin h) :
    Summable (fun k : ℕ ↦ tProd (A k) B d i j) := by
  have hfn :
      (fun k : ℕ ↦ tProd (A k) B d i j) =
        fun k : ℕ ↦ ∑ c : Fin s, ∑ r : Fin m, A k (d - c) i r * B c r j := by
    ext k
    simp [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply]
  rw [hfn]
  exact summable_sum fun c _ ↦ summable_sum fun r _ ↦ (hA (d - c) i r).mul_right (B c r j)

private lemma tProd_tsum_left {n m h s : ℕ} {A : ℕ → Tensor3 n m s ℝ}
    (hA : ∀ (d : Fin s) (i : Fin n) (j : Fin m), Summable (fun k : ℕ ↦ A k d i j))
    (B : Tensor3 m h s ℝ) (d : Fin s) (i : Fin n) (j : Fin h) :
    tProd (fun c ↦ Matrix.of fun r q ↦ ∑' k : ℕ, A k c r q) B d i j =
      ∑' k : ℕ, tProd (A k) B d i j := by
  simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
  have h1 : ∀ c : Fin s, ∀ r : Fin m,
      (∑' k : ℕ, A k (d - c) i r) * B c r j = ∑' k : ℕ, A k (d - c) i r * B c r j :=
    fun c r ↦ (Summable.tsum_mul_right (B c r j) (hA (d - c) i r)).symm
  simp_rw [h1, ← Summable.tsum_finsetSum (fun r _ ↦ (hA (d - _) i r).mul_right (B _ r j))]
  rw [← Summable.tsum_finsetSum fun c _ ↦
    summable_sum fun r _ ↦ (hA (d - c) i r).mul_right (B c r j)]

/-- **Controllability T-Lyapunov theorem**: when the controllability Gramian series is summable,
`\mathscr{W}^{\text{c}}` satisfies the controllability T-Lyapunov equation
`\mathscr{W}^{\text{c}} - \mathscr{A} \circledast \mathscr{W}^{\text{c}} \circledast
\mathscr{A}^\top = \mathscr{B} \circledast \mathscr{B}^\top`. -/
theorem ctrlGramian_satisfiesCtrlTLyapunov {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableCtrlGramian sys) :
    SatisfiesCtrlTLyapunov sys (ctrlGramian sys) := by
  rw [satisfiesCtrlTLyapunov_iff]
  ext d i j
  have hAW :
      tProd sys.A (ctrlGramian sys) =
        fun c ↦ Matrix.of fun r q ↦ ∑' k : ℕ, tProd sys.A (ctrlGramianTerm sys k) c r q := by
    ext c r q
    exact tProd_tsum_right sys.A h c r q
  have hAWA :
      tProd (tProd sys.A (ctrlGramian sys)) (tTranspose sys.A) d i j =
        ∑' k : ℕ, ctrlGramianTerm sys (k + 1) d i j := by
    rw [hAW, tProd_tsum_left (summable_tProd_right sys.A h) (tTranspose sys.A) d i j]
    exact tsum_congr fun k ↦ by rw [ctrlGramianTerm_succ]
  simp only [Pi.sub_apply, Matrix.sub_apply, ctrlGramian_apply, hAWA]
  rw [(h d i j).tsum_eq_zero_add, ctrlGramianTerm_zero, add_sub_cancel_right]

/-- **Observability T-Lyapunov theorem**: when the observability Gramian series is summable,
`\mathscr{W}^{\text{o}}` satisfies the observability T-Lyapunov equation
`\mathscr{A}^\top \circledast \mathscr{W}^{\text{o}} \circledast \mathscr{A} -
\mathscr{W}^{\text{o}} = -\mathscr{C}^\top \circledast \mathscr{C}`. -/
theorem obsGramian_satisfiesObsTLyapunov {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableObsGramian sys) :
    SatisfiesObsTLyapunov sys (obsGramian sys) := by
  rw [satisfiesObsTLyapunov_iff]
  ext d i j
  have hAW :
      tProd (tTranspose sys.A) (obsGramian sys) =
        fun c ↦ Matrix.of fun r q ↦
          ∑' k : ℕ, tProd (tTranspose sys.A) (obsGramianTerm sys k) c r q := by
    ext c r q
    exact tProd_tsum_right (tTranspose sys.A) h c r q
  have hAWA :
      tProd (tProd (tTranspose sys.A) (obsGramian sys)) sys.A d i j =
        ∑' k : ℕ, obsGramianTerm sys (k + 1) d i j := by
    rw [hAW, tProd_tsum_left (summable_tProd_right (tTranspose sys.A) h) sys.A d i j]
    exact tsum_congr fun k ↦ by rw [obsGramianTerm_succ]
  simp only [Pi.sub_apply, Matrix.sub_apply, Pi.neg_apply, Matrix.neg_apply,
    obsGramian_apply, hAWA]
  rw [(h d i j).tsum_eq_zero_add, obsGramianTerm_zero, sub_add_cancel_right]

/-! ### 4. Fourier-domain decoupling of T-Lyapunov equations and mode-3 evenness -/

@[simp] theorem realFourierBlock_zero {n m s : ℕ} (k : Fin s) :
    realFourierBlock (0 : Tensor3 n m s ℝ) k = 0 := by
  ext i j; simp [realFourierBlock_def, fourierBlock_apply]

theorem realFourierBlock_add {n m s : ℕ} (A B : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlock (A + B) k = realFourierBlock A k + realFourierBlock B k := by
  ext i j; simp [realFourierBlock_def, fourierBlock_apply, mul_add, Finset.sum_add_distrib]

theorem realFourierBlock_sub {n m s : ℕ} (A B : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlock (A - B) k = realFourierBlock A k - realFourierBlock B k := by
  ext i j; simp [realFourierBlock_def, fourierBlock_apply, mul_sub, Finset.sum_sub_distrib]

theorem realFourierBlock_neg {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlock (-A) k = -realFourierBlock A k := by
  ext i j; simp [realFourierBlock_def, fourierBlock_apply, ← Finset.sum_neg_distrib]

/-- Pointwise matrix multiplication of `realFourierBlock` under the T-product. -/
theorem realFourierBlock_tProd {n m h s : ℕ} (A : Tensor3 n m s ℝ) (B : Tensor3 m h s ℝ)
    (k : Fin s) :
    realFourierBlock (tProd A B) k = realFourierBlock A k * realFourierBlock B k := by
  rw [realFourierBlock_def, realFourierBlock_def, realFourierBlock_def, ← fourierBlock_tProd]
  exact congrFun (congrArg fourierBlock (map_tProd Complex.ofRealHom A B)) k

/-- The `k`-th Fourier frequency block of `\mathscr{A}^\top` for a real tensor `\mathscr{A}` is the
conjugate transpose `(realFourierBlock A k)ᴴ`. -/
@[simp] theorem realFourierBlock_tTranspose {n m s : ℕ} (A : Tensor3 n m s ℝ) (k : Fin s) :
    realFourierBlock (tTranspose A) k = (realFourierBlock A k)ᴴ := by
  rw [realFourierBlock_def, realFourierBlock_def, ← fourierBlock_tConjTranspose]
  refine congrFun (congrArg fourierBlock ?_) k
  ext d i j
  simp [RCLike.star_def]

@[simp] theorem realFourierBlock_tId {n s : ℕ} [NeZero s] (k : Fin s) :
    realFourierBlock (tId n s) k = 1 := by
  have hmap : mapTensor3 Complex.ofReal (tId n s) = (tId n s : Tensor3 n n s ℂ) := by
    ext d i j
    by_cases hd : d = 0
    · subst hd; simp [tId_apply_zero, Matrix.one_apply]; split_ifs <;> simp
    · simp [tId_apply_ne_zero hd]
  rw [realFourierBlock_def, hmap, fourierBlock_tId]

/-- Two real third-order tensors are equal if all their Fourier frequency blocks coincide. -/
theorem eq_of_realFourierBlock_eq {n m s : ℕ} [NeZero s] {A B : Tensor3 n m s ℝ}
    (h : ∀ k : Fin s, realFourierBlock A k = realFourierBlock B k) : A = B := by
  have hmap : mapTensor3 Complex.ofReal A = mapTensor3 Complex.ofReal B :=
    eq_of_fourierBlock_eq h
  ext d i j
  exact Complex.ofReal_inj.mp (congrFun (congrFun (congrFun hmap d) i) j)

/-- Reconstruction of a real third-order tensor (embedded in `\mathbb{C}`) from its Fourier
frequency blocks via `invFourierTensor`. -/
theorem mapTensor3_ofReal_eq_invFourierTensor_realFourierBlock {n m s : ℕ} [NeZero s]
    (W : Tensor3 n m s ℝ) :
    mapTensor3 Complex.ofReal W = invFourierTensor (realFourierBlock W) :=
  (invFourierTensor_fourierBlock (mapTensor3 Complex.ofReal W)).symm

/-- Inverse Kronecker DFT reconstruction of `\xi(\mathscr{W})` from its Fourier frequency blocks
`realFourierBlock W`. -/
theorem bcirc_mapTensor3_ofReal_eq_dft_kronecker_blockDiagRect {n m s : ℕ} [NeZero s]
    (W : Tensor3 n m s ℝ) :
    bcirc (mapTensor3 Complex.ofReal W) =
      ((Matrix.posDFTMatrix s)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.blockDiagRect (realFourierBlock W) *
        (Matrix.posDFTMatrix s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) :=
  bcirc_eq_conjTranspose_dft_kronecker_mul_blockDiagRect (mapTensor3 Complex.ofReal W)

/-- **Universal Fourier-domain decoupling of the controllability T-Lyapunov equation**:
a real tensor `\mathscr{W}^{\text{c}}` satisfies the controllability T-Lyapunov equation if and
only if its Fourier frequency blocks `\textbf{W}^{\text{c}}_k` satisfy the decoupled matrix
Lyapunov equations
`\textbf{W}^{\text{c}}_k - \textbf{A}_k \textbf{W}^{\text{c}}_k \textbf{A}_k^* =
\textbf{B}_k \textbf{B}_k^*` for all `k : Fin s`. -/
theorem satisfiesCtrlTLyapunov_iff_realFourierBlock {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) (Wc : Tensor3 n n s ℝ) :
    SatisfiesCtrlTLyapunov sys Wc ↔
      ∀ k : Fin s,
        realFourierBlock Wc k -
          realFourierBlock sys.A k * realFourierBlock Wc k * (realFourierBlock sys.A k)ᴴ =
          realFourierBlock sys.B k * (realFourierBlock sys.B k)ᴴ := by
  rw [satisfiesCtrlTLyapunov_iff]
  refine ⟨fun h k ↦ ?_, fun h ↦ eq_of_realFourierBlock_eq fun k ↦ ?_⟩
  · have hk := congrArg (fun T ↦ realFourierBlock T k) h
    simpa only [realFourierBlock_sub, realFourierBlock_tProd, realFourierBlock_tTranspose] using hk
  · simpa only [realFourierBlock_sub, realFourierBlock_tProd, realFourierBlock_tTranspose]
      using h k

/-- **Universal Fourier-domain decoupling of the observability T-Lyapunov equation**:
a real tensor `\mathscr{W}^{\text{o}}` satisfies the observability T-Lyapunov equation if and only
if its Fourier frequency blocks `\textbf{W}^{\text{o}}_k` satisfy the decoupled matrix Lyapunov
equations
`\textbf{A}_k^* \textbf{W}^{\text{o}}_k \textbf{A}_k - \textbf{W}^{\text{o}}_k =
-\textbf{C}_k^* \textbf{C}_k` for all `k : Fin s`. -/
theorem satisfiesObsTLyapunov_iff_realFourierBlock {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) (Wo : Tensor3 n n s ℝ) :
    SatisfiesObsTLyapunov sys Wo ↔
      ∀ k : Fin s,
        (realFourierBlock sys.A k)ᴴ * realFourierBlock Wo k * realFourierBlock sys.A k -
          realFourierBlock Wo k =
          -(realFourierBlock sys.C k)ᴴ * realFourierBlock sys.C k := by
  rw [satisfiesObsTLyapunov_iff]
  refine ⟨fun h k ↦ ?_, fun h ↦ eq_of_realFourierBlock_eq fun k ↦ ?_⟩
  · have hk := congrArg (fun T ↦ realFourierBlock T k) h
    simpa only [realFourierBlock_sub, realFourierBlock_neg, realFourierBlock_tProd,
      realFourierBlock_tTranspose, Matrix.neg_mul] using hk
  · simpa only [realFourierBlock_sub, realFourierBlock_neg, realFourierBlock_tProd,
      realFourierBlock_tTranspose, Matrix.neg_mul] using h k

/-- Under `HasSummableCtrlGramian sys`, the Fourier frequency blocks of the controllability Gramian
satisfy `\textbf{W}^{\text{c}}_k - \textbf{A}_k \textbf{W}^{\text{c}}_k \textbf{A}_k^* =
\textbf{B}_k \textbf{B}_k^*` and reconstruct `\mathscr{W}^{\text{c}}` via the inverse Fourier
transform. -/
theorem realFourierBlock_ctrlGramian_lyapunov {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableCtrlGramian sys) :
    (∀ k : Fin s,
      realFourierBlock (ctrlGramian sys) k -
        realFourierBlock sys.A k * realFourierBlock (ctrlGramian sys) k *
          (realFourierBlock sys.A k)ᴴ =
        realFourierBlock sys.B k * (realFourierBlock sys.B k)ᴴ) ∧
      mapTensor3 Complex.ofReal (ctrlGramian sys) =
        invFourierTensor (realFourierBlock (ctrlGramian sys)) :=
  ⟨(satisfiesCtrlTLyapunov_iff_realFourierBlock sys (ctrlGramian sys)).mp
      (ctrlGramian_satisfiesCtrlTLyapunov h),
    mapTensor3_ofReal_eq_invFourierTensor_realFourierBlock (ctrlGramian sys)⟩

/-- Under `HasSummableObsGramian sys`, the Fourier frequency blocks of the observability Gramian
satisfy `\textbf{A}_k^* \textbf{W}^{\text{o}}_k \textbf{A}_k - \textbf{W}^{\text{o}}_k =
-\textbf{C}_k^* \textbf{C}_k` and reconstruct `\mathscr{W}^{\text{o}}` via the inverse Fourier
transform. -/
theorem realFourierBlock_obsGramian_lyapunov {n m l s : ℕ} [NeZero s] {sys : TPDS n m l s ℝ}
    (h : HasSummableObsGramian sys) :
    (∀ k : Fin s,
      (realFourierBlock sys.A k)ᴴ * realFourierBlock (obsGramian sys) k *
          realFourierBlock sys.A k -
        realFourierBlock (obsGramian sys) k =
        -(realFourierBlock sys.C k)ᴴ * realFourierBlock sys.C k) ∧
      mapTensor3 Complex.ofReal (obsGramian sys) =
        invFourierTensor (realFourierBlock (obsGramian sys)) :=
  ⟨(satisfiesObsTLyapunov_iff_realFourierBlock sys (obsGramian sys)).mp
      (obsGramian_satisfiesObsTLyapunov h),
    mapTensor3_ofReal_eq_invFourierTensor_realFourierBlock (obsGramian sys)⟩

/-- A third-order tensor `A` is **mode-3 even** (reflection-symmetric along frontal slices) if
`A (-k) = A k` for all `k : Fin s`. -/
def IsMode3Even {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) : Prop :=
  ∀ k : Fin s, A (-k) = A k

theorem isMode3Even_def {n m s : ℕ} {R : Type*} (A : Tensor3 n m s R) :
    IsMode3Even A ↔ ∀ k : Fin s, A (-k) = A k := Iff.rfl

@[simp, grind =] theorem isMode3Even_iff {n m s : ℕ} {R : Type*} {A : Tensor3 n m s R} :
    IsMode3Even A ↔ ∀ k : Fin s, A (-k) = A k := Iff.rfl

/-- Every tensor with `s ≤ 2` frontal slices is automatically mode-3 even. -/
theorem isMode3Even_of_le_two {n m s : ℕ} {R : Type*} (hs : s ≤ 2) (A : Tensor3 n m s R) :
    IsMode3Even A := fun k ↦ by
  have hk : -k = k := by
    ext
    rcases k with ⟨v, hv⟩
    by_cases hv0 : v = 0
    · subst hv0; simp [Fin.val_neg']
    · have hs2 : s = 2 ∧ v = 1 := by omega
      rcases hs2 with ⟨rfl, rfl⟩
      rfl
  rw [hk]

/-- For a mode-3 even real tensor `A`, the `k`-th Fourier block of `tTranspose A` equals the
unconjugated matrix transpose `(realFourierBlock A k)ᵀ`. -/
theorem realFourierBlock_tTranspose_eq_transpose_of_isMode3Even {n m s : ℕ}
    {A : Tensor3 n m s ℝ} (hA : IsMode3Even A) (k : Fin s) :
    realFourierBlock (tTranspose A) k = (realFourierBlock A k)ᵀ := by
  ext i j
  simp only [realFourierBlock_def, fourierBlock_apply, mapTensor3_apply, tTranspose_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [hA d]

/-- For a mode-3 even real tensor `A`, the conjugate transpose of every Fourier frequency block
coincides with its unconjugated transpose: `(realFourierBlock A k)ᴴ = (realFourierBlock A k)ᵀ`. -/
theorem conjTranspose_realFourierBlock_eq_transpose_of_isMode3Even {n m s : ℕ}
    {A : Tensor3 n m s ℝ} (hA : IsMode3Even A) (k : Fin s) :
    (realFourierBlock A k)ᴴ = (realFourierBlock A k)ᵀ := by
  rw [← realFourierBlock_tTranspose, realFourierBlock_tTranspose_eq_transpose_of_isMode3Even hA]

/-- When `sys.A` and `sys.B` are mode-3 even, the controllability T-Lyapunov equation decouples
into the unconjugated transpose frequency-block Lyapunov equations
`\textbf{W}^{\text{c}}_k - \textbf{A}_k \textbf{W}^{\text{c}}_k \textbf{A}_k^\top =
\textbf{B}_k \textbf{B}_k^\top`. -/
theorem satisfiesCtrlTLyapunov_iff_realFourierBlock_transposeLyapunov_of_isMode3Even
    {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ) (Wc : Tensor3 n n s ℝ)
    (hA : IsMode3Even sys.A) (hB : IsMode3Even sys.B) :
    SatisfiesCtrlTLyapunov sys Wc ↔
      ∀ k : Fin s,
        realFourierBlock Wc k -
          realFourierBlock sys.A k * realFourierBlock Wc k * (realFourierBlock sys.A k)ᵀ =
          realFourierBlock sys.B k * (realFourierBlock sys.B k)ᵀ := by
  rw [satisfiesCtrlTLyapunov_iff_realFourierBlock]
  refine forall_congr' fun k ↦ ?_
  rw [conjTranspose_realFourierBlock_eq_transpose_of_isMode3Even hA k,
    conjTranspose_realFourierBlock_eq_transpose_of_isMode3Even hB k]

/-- When `sys.A` and `sys.C` are mode-3 even, the observability T-Lyapunov equation decouples
into the unconjugated transpose frequency-block Lyapunov equations
`\textbf{A}_k^\top \textbf{W}^{\text{o}}_k \textbf{A}_k - \textbf{W}^{\text{o}}_k =
-\textbf{C}_k^\top \textbf{C}_k`. -/
theorem satisfiesObsTLyapunov_iff_realFourierBlock_transposeLyapunov_of_isMode3Even
    {n m l s : ℕ} [NeZero s] (sys : TPDS n m l s ℝ) (Wo : Tensor3 n n s ℝ)
    (hA : IsMode3Even sys.A) (hC : IsMode3Even sys.C) :
    SatisfiesObsTLyapunov sys Wo ↔
      ∀ k : Fin s,
        (realFourierBlock sys.A k)ᵀ * realFourierBlock Wo k * realFourierBlock sys.A k -
          realFourierBlock Wo k =
          -(realFourierBlock sys.C k)ᵀ * realFourierBlock sys.C k := by
  rw [satisfiesObsTLyapunov_iff_realFourierBlock]
  refine forall_congr' fun k ↦ ?_
  rw [conjTranspose_realFourierBlock_eq_transpose_of_isMode3Even hA k,
    conjTranspose_realFourierBlock_eq_transpose_of_isMode3Even hC k]

/-! ### 5. Concrete counterexample to the unconjugated transpose Fourier Lyapunov equation -/

/-- Cyclic shift state transition tensor `\mathscr{A} \in \mathbb{R}^{1 \times 1 \times 3}` with
`\mathscr{A}_{::1} = \frac{1}{2} I_1` and `\mathscr{A}_{::0} = \mathscr{A}_{::2} = 0`. -/
private noncomputable def shiftHalfTensor3 : Tensor3 1 1 3 ℝ :=
  fun d ↦ if d = 1 then (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0

/-- Concrete controllable stable real TPDS with `n = 1, m = 1, l = 1, s = 3` and non-even state
transition tensor `shiftHalfTensor3`. -/
private noncomputable def shiftHalfTPDS : TPDS 1 1 1 3 ℝ where
  A := shiftHalfTensor3
  B := tId 1 3
  C := tId 1 3

private lemma tProd_shiftHalfTensor3_tTranspose :
    tProd shiftHalfTensor3 (tTranspose shiftHalfTensor3) = (1 / 4 : ℝ) • tId 1 3 := by
  ext d i j
  fin_cases i; fin_cases j
  rw [tProd_frontalSlice, Fin.sum_univ_three]
  have hn1 : -(1 : Fin 3) = 2 := rfl
  have hn2 : -(2 : Fin 3) = 1 := rfl
  fin_cases d <;>
    simp [shiftHalfTensor3, tTranspose_apply, tId_def, hn1, hn2];
    norm_num

private lemma ctrlGramianTerm_shiftHalfTPDS (k : ℕ) :
    ctrlGramianTerm shiftHalfTPDS k = ((1 / 4 : ℝ) ^ k) • tId 1 3 := by
  induction k with
  | zero =>
    rw [ctrlGramianTerm_zero, shiftHalfTPDS, tTranspose_tId, tProd_tId, pow_zero, one_smul]
  | succ k ih =>
    rw [ctrlGramianTerm_succ, ih, shiftHalfTPDS, tProd_smul, smul_tProd, tProd_tId,
      tProd_shiftHalfTensor3_tTranspose, smul_smul, pow_succ]

private lemma hasSummableCtrlGramian_shiftHalfTPDS :
    HasSummableCtrlGramian shiftHalfTPDS := fun d i j ↦ by
  simp_rw [ctrlGramianTerm_shiftHalfTPDS, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (tId 1 3 d i j)

private lemma ctrlGramian_shiftHalfTPDS :
    ctrlGramian shiftHalfTPDS = (4 / 3 : ℝ) • tId 1 3 := by
  ext d i j
  rw [ctrlGramian_apply]
  simp_rw [ctrlGramianTerm_shiftHalfTPDS, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Summable.tsum_mul_right (tId 1 3 d i j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private lemma isTPDSControllable_shiftHalfTPDS :
    IsTPDSControllable shiftHalfTPDS := by
  refine ⟨hasSummableCtrlGramian_shiftHalfTPDS, ?_⟩
  rw [ctrlGramian_shiftHalfTPDS, bcirc_smul, bcirc_tId]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4 / 3)

private lemma realFourierBlock_ctrlGramian_shiftHalfTPDS_one :
    realFourierBlock (ctrlGramian shiftHalfTPDS) 1 0 0 = (4 / 3 : ℂ) := by
  rw [ctrlGramian_shiftHalfTPDS, realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_three]
  simp [tId_def]

private lemma realFourierBlock_B_shiftHalfTPDS_one :
    realFourierBlock shiftHalfTPDS.B 1 0 0 = 1 := by
  change realFourierBlock (tId 1 3) 1 0 0 = 1
  rw [realFourierBlock_tId]
  rfl

private lemma realFourierBlock_A_shiftHalfTPDS_one :
    realFourierBlock shiftHalfTPDS.A 1 0 0 =
      (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_three]
  have h0 : shiftHalfTPDS.A 0 0 0 = 0 := rfl
  have h1 : shiftHalfTPDS.A 1 0 0 = 1 / 2 := by simp [shiftHalfTPDS, shiftHalfTensor3]
  have h2 : shiftHalfTPDS.A 2 0 0 = 0 := rfl
  have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  simp only [mapTensor3_apply, h0, h1, h2, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
    hv1, Nat.cast_one, mul_one]
  push_cast
  ring

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_three]
  ring

/-- **Counterexample to the unconjugated transpose Fourier Lyapunov equation for non-even real
TPDSs**: there exists a controllable, asymptotically stable real TPDS with `n = m = l = 1` and
`s = 3` whose controllability Gramian series is summable and satisfies the controllability
T-Lyapunov equation, yet at frequency block `k = 1 : Fin 3`, `\textbf{W}^{\text{c}}_1` has
non-real Fourier block `\textbf{A}_1` (`(\textbf{A}_1)_{0,0}.\mathrm{im} \ne 0`) and fails the
unconjugated transpose equation
`\textbf{W}^{\text{c}}_1 - \textbf{A}_1 \textbf{W}^{\text{c}}_1 \textbf{A}_1^\top =
\textbf{B}_1 \textbf{B}_1^\top`. -/
theorem exists_real_tpds_ctrlGramian_not_unconjugated_fourier_lyapunov :
    ∃ sys : TPDS 1 1 1 3 ℝ,
      HasSummableCtrlGramian sys ∧
        IsTPDSControllable sys ∧
        SatisfiesCtrlTLyapunov sys (ctrlGramian sys) ∧
        (realFourierBlock sys.A 1 0 0).im ≠ 0 ∧
        realFourierBlock (ctrlGramian sys) 1 -
            realFourierBlock sys.A 1 * realFourierBlock (ctrlGramian sys) 1 *
              (realFourierBlock sys.A 1)ᵀ ≠
          realFourierBlock sys.B 1 * (realFourierBlock sys.B 1)ᵀ := by
  refine ⟨shiftHalfTPDS, hasSummableCtrlGramian_shiftHalfTPDS,
    isTPDSControllable_shiftHalfTPDS,
    ctrlGramian_satisfiesCtrlTLyapunov hasSummableCtrlGramian_shiftHalfTPDS, ?_, ?_⟩
  · have harg :
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3) =
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (↑(2 * Real.pi / 3) * Complex.I) := by
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    rw [realFourierBlock_A_shiftHalfTPDS_one, harg,
      Complex.im_ofReal_mul, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num
  · intro hbad
    have h00 := congrArg Complex.re (congrFun (congrFun hbad 0) 0)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
      realFourierBlock_ctrlGramian_shiftHalfTPDS_one, realFourierBlock_B_shiftHalfTPDS_one,
      realFourierBlock_A_shiftHalfTPDS_one, mul_one, Complex.one_re] at h00
    have hexp :
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3) * (4 / 3 : ℂ) *
            ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) =
          ((1 / 3 : ℝ) : ℂ) * Complex.exp (↑(4 * Real.pi / 3) * Complex.I) := by
      calc
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3) * (4 / 3 : ℂ) *
            ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))
          = (1 / 3 : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I / 3) *
                Complex.exp (2 * Real.pi * Complex.I / 3)) := by ring
        _ = ((1 / 3 : ℝ) : ℂ) * Complex.exp (↑(4 * Real.pi / 3) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          · norm_num
          · congr 1; push_cast; ring
    have hre :
        ((4 / 3 : ℂ) -
          (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3) * (4 / 3 : ℂ) *
            ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))).re = 3 / 2 := by
      rw [hexp, show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, cos_four_pi_div_three]
      ring
    linarith

end Papers.arxiv_2504_14721

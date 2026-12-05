module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_17774.AutonomousIdentification
public import Papers.arxiv_2503_17774.TensorIdentification
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Input-Output and Noisy HPDS System Identification

This module formalizes data-driven system identification for discrete-time sampled tensor-based
homogeneous polynomial dynamical systems (HPDSs) with linear control inputs, linear output
measurements, and additive measurement/process noise, together with an intended-domain
fourth-order (`n = 2`, `k = 4`, `d = 3`) non-symmetric benchmark, formalized under standard Lean
axioms:

1. **State-space basis-change gauge calculus**: leading/trailing snapshot window operators
   `firstCols` and `tailCols`, square-matrix Kronecker powers `gaugeKroneckerPow`, and left
   multiplication covariance `khatriRaoPow_mul_left` and `isAlmostSymmMatrix_mul_gaugeKroneckerPow`.
2. **Input-output HPDS identifiability and gauge-repaired SVD reconstruction**: exact rank `n`
   equivalence for `GL_n(ℝ)` output-factorization uniqueness (`prop_3_5_output_gauge_iff`),
   state-input rank equivalence (`prop_3_5_state_input_iff`), combined input-output identifiability
   (`prop_3_5_iosysid`), gauge invariance of the stacked Khatri–Rao/input rank
   (`rank_vertStack_gauge_invariant`), a non-degenerate counterexample refuting the
   unshifted/unscaled formula (`erratum_prop_3_6_counterexample`), and exact gauge-covariant SVD
   reconstruction (`prop_3_6_repaired`).
3. **Noisy Frobenius least-squares HPDS regression and TTD/HTD extension**: Frobenius squared-norm
   regression objective `ioFrobeniusLoss`, closed-form Moore–Penrose estimators
   `noisyLSDriftTensor`, `noisyLSInputMat`, and `noisyLSOutputMat`, automatic almost-symmetry
   `isAlmostSymmetric_noisyLSDriftTensor`, global optimality `noisyLS_is_global_minimizer`, unique
   minimizer rank characterization `noisyLS_unique_minimizer_iff`, and exact TTD/HTD decomposition
   transfer `noisyLS_ttd_htd_extension`.
4. **Intended-domain `n = 2, k = 4` (`d = 3`) benchmark**: explicit non-symmetric almost-symmetric
   cubic HPDS `sysidBenchCubicTensor` and four-sample data matrix `sysidBenchSampleMat` achieving
   full almost-symmetric Khatri–Rao rank `4`, certifying joint non-vacuity across full-tensor, TTD,
   and HTD identification (`benchCubicHPDS_identifiable`).

## Main declarations

* `Papers.arxiv_2503_17774.firstCols`, `Papers.arxiv_2503_17774.tailCols`,
  `Papers.arxiv_2503_17774.gaugeKroneckerPow`,
  `Papers.arxiv_2503_17774.khatriRaoPow_mul_left`,
  `Papers.arxiv_2503_17774.isAlmostSymmMatrix_mul_gaugeKroneckerPow`: window slicing and
  state-space gauge Kronecker powers.
* `Papers.arxiv_2503_17774.prop_3_5_output_gauge_iff`,
  `Papers.arxiv_2503_17774.prop_3_5_state_input_iff`,
  `Papers.arxiv_2503_17774.prop_3_5_iosysid`,
  `Papers.arxiv_2503_17774.rank_vertStack_gauge_invariant`,
  `Papers.arxiv_2503_17774.erratum_prop_3_5_gauge_counterexample`,
  `Papers.arxiv_2503_17774.erratum_prop_3_6_counterexample`,
  `Papers.arxiv_2503_17774.prop_3_6_repaired`: input-output identifiability and repaired
  SVD-gauge parameter recovery.
* `Papers.arxiv_2503_17774.frobeniusNormSq`,
  `Papers.arxiv_2503_17774.frobeniusNormSq_eq_sum_sq`,
  `Papers.arxiv_2503_17774.ioFrobeniusLoss`,
  `Papers.arxiv_2503_17774.noisyLSDriftTensor`,
  `Papers.arxiv_2503_17774.noisyLSInputMat`,
  `Papers.arxiv_2503_17774.noisyLSOutputMat`,
  `Papers.arxiv_2503_17774.isAlmostSymmetric_noisyLSDriftTensor`,
  `Papers.arxiv_2503_17774.noisyLS_is_global_minimizer`,
  `Papers.arxiv_2503_17774.noisyLS_unique_minimizer_iff`,
  `Papers.arxiv_2503_17774.noisyLS_ttd_htd_extension`: noisy Frobenius least-squares regression
  and TTD/HTD extension.
* `Papers.arxiv_2503_17774.sysidBenchCubicTensor`,
  `Papers.arxiv_2503_17774.sysidBenchSampleMat`,
  `Papers.arxiv_2503_17774.benchCubicHPDS_identifiable`: intended-domain `n = 2, k = 4`
  non-symmetric cubic HPDS benchmark.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`), Section 3.3
(`\label{sec: sysid}`, lines 315–406):
* Proposition 3.5 (`\label{thm: iosysid}`, lines 360–380):
  `prop_3_5_output_gauge_iff`, `prop_3_5_state_input_iff`, `prop_3_5_iosysid`,
  `rank_vertStack_gauge_invariant`, `erratum_prop_3_5_gauge_counterexample`.
* Proposition 3.6 (lines 384–392): `erratum_prop_3_6_counterexample`, `prop_3_6_repaired`.
* Noisy input-output Frobenius regression (`\label{eq: noise}`, lines 394–406) and TTD/HTD
  extension: `frobeniusNormSq`, `ioFrobeniusLoss`, `noisyLSDriftTensor`, `noisyLSInputMat`,
  `noisyLSOutputMat`, `isAlmostSymmetric_noisyLSDriftTensor`, `noisyLS_is_global_minimizer`,
  `noisyLS_unique_minimizer_iff`, `noisyLS_ttd_htd_extension`.

## Formalization Notes

1. In `arXiv:2503.17774v1`, Proposition 3.5 (`\label{thm: iosysid}`, line 361) identifies
   $(A_{(k)}, B, C)$ from output measurements $Y_0 = C_0 X$ up to the intrinsic state-space
   similarity gauge $P \in \mathrm{GL}_n(\mathbb{R})$ ($C = C_0 P^{-1}$, $\tilde{X} = P X$,
   $\tilde{A}_{(k)} = P A_{(k)} (P^{-1})^{\otimes (k-1)}$, $\tilde{B} = P B$), since $(C_0, X)$ and
   $(C_0 P^{-1}, P X)$ produce identical outputs $Y_0$ (even with $l \ge n$ and fixed initial state
   $x(0)$, certified on a nonlinear `n = 2, k = 3` trajectory by
   `erratum_prop_3_5_gauge_counterexample`); the proof on line 369 also contains a minor dimension
   typo $U \in \mathbb{R}^{m \times n}$ for $U \in \mathbb{R}^{l \times n}$.
2. In `arXiv:2503.17774v1`, Proposition 3.6 (lines 384–389) omits the state difference $- X_0$ and
   sampling factor $\tau^{-1}$ in $A_{(k)} = X_1 T_1$ and $B = X_1 T_2$ (certified on non-zero
   parameters by `erratum_prop_3_6_counterexample`), writes horizontal $[\hat{X}_0 \ U_0]^\top$
   rather than vertical $[\hat{X}_0; U_0]^\top$, and swaps $U_1$ and $V_1$ in the pseudoinverse of
   that transpose (`prop_3_6_repaired`).
-/

public section

namespace Papers.arxiv_2503_17774

open scoped Kronecker Matrix

/-! ### 1. Time-shifted snapshot windows and state-space gauge Kronecker powers -/

/-- First `S` columns `X(:, 0 .. S - 1)` of an `n × (S + 1)` state trajectory matrix. -/
def firstCols {n S : ℕ} (X : Matrix (Fin n) (Fin (S + 1)) ℝ) :
    Matrix (Fin n) (Fin S) ℝ :=
  X.submatrix id Fin.castSucc

/-- Definitional expansion of `firstCols`. -/
theorem firstCols_def {n S : ℕ} (X : Matrix (Fin n) (Fin (S + 1)) ℝ) :
    firstCols X = X.submatrix id Fin.castSucc := by
  rfl

/-- Entrywise evaluation of `firstCols`. -/
@[simp, grind =]
theorem firstCols_apply {n S : ℕ} (X : Matrix (Fin n) (Fin (S + 1)) ℝ) (i : Fin n) (t : Fin S) :
    firstCols X i t = X i t.castSucc := by
  rfl

/-- Trailing `S` columns `X(:, 1 .. S)` of an `n × (S + 1)` state trajectory matrix. -/
def tailCols {n S : ℕ} (X : Matrix (Fin n) (Fin (S + 1)) ℝ) :
    Matrix (Fin n) (Fin S) ℝ :=
  X.submatrix id Fin.succ

/-- Definitional expansion of `tailCols`. -/
theorem tailCols_def {n S : ℕ} (X : Matrix (Fin n) (Fin (S + 1)) ℝ) :
    tailCols X = X.submatrix id Fin.succ := by
  rfl

/-- Entrywise evaluation of `tailCols`. -/
@[simp, grind =]
theorem tailCols_apply {n S : ℕ} (X : Matrix (Fin n) (Fin (S + 1)) ℝ) (i : Fin n) (t : Fin S) :
    tailCols X i t = X i t.succ := by
  rfl

/-- Left matrix multiplication commutes with `firstCols`. -/
@[simp, grind =]
theorem mul_firstCols {l n S : ℕ} (P : Matrix (Fin l) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (S + 1)) ℝ) :
    P * firstCols X = firstCols (P * X) := by
  ext i j; simp [Matrix.mul_apply]

/-- Left matrix multiplication commutes with `tailCols`. -/
@[simp, grind =]
theorem mul_tailCols {l n S : ℕ} (P : Matrix (Fin l) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (S + 1)) ℝ) :
    P * tailCols X = tailCols (P * X) := by
  ext i j; simp [Matrix.mul_apply]

/-- Iterated `d`-fold Kronecker power $P^{\otimes d} \in \mathbb{R}^{n^d \times n^d}$ of a square
state-space gauge matrix `P`, aligned with `cubicPsiEquiv` and `kroneckerVecPow`. -/
def gaugeKroneckerPow {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    (d : ℕ) → Matrix (Fin (n ^ d)) (Fin (n ^ d)) ℝ
  | 0 => 1
  | d + 1 =>
      (kroneckerMat P (gaugeKroneckerPow P d)).submatrix
        (finCongr ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n)))
        (finCongr ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n)))

/-- Zeroth Kronecker power `gaugeKroneckerPow P 0 = 1`. -/
@[simp, grind =]
theorem gaugeKroneckerPow_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    gaugeKroneckerPow P 0 = 1 := by
  rfl

/-- Successor recursion for `gaugeKroneckerPow`. -/
@[simp, grind =]
theorem gaugeKroneckerPow_succ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    gaugeKroneckerPow P (d + 1) =
      (kroneckerMat P (gaugeKroneckerPow P d)).submatrix
        (finCongr ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n)))
        (finCongr ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n))) := by
  rfl

/-- `gaugeKroneckerPow` of the identity matrix is the identity matrix. -/
@[simp, grind =]
theorem gaugeKroneckerPow_one {n : ℕ} (d : ℕ) :
    gaugeKroneckerPow (1 : Matrix (Fin n) (Fin n) ℝ) d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [gaugeKroneckerPow_succ, ih, kroneckerMat_one]
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]

/-- Multiplicativity `(P * Q)^{\otimes d} = P^{\otimes d} * Q^{\otimes d}` of
`gaugeKroneckerPow`. -/
theorem gaugeKroneckerPow_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    gaugeKroneckerPow (P * Q) d = gaugeKroneckerPow P d * gaugeKroneckerPow Q d := by
  induction d with
  | zero =>
    change (1 : Matrix (Fin (n ^ 0)) (Fin (n ^ 0)) ℝ) = 1 * 1
    rw [Matrix.one_mul]
  | succ d ih =>
    simp only [gaugeKroneckerPow_succ, ih, kroneckerMat_mul, Matrix.submatrix_mul_equiv]

/-- Entrywise evaluation of `gaugeKroneckerPow P d` at multi-indices `cubicPsiEquiv d n idx` and
`cubicPsiEquiv d n jdx`. -/
theorem gaugeKroneckerPow_apply_cubicPsiEquiv {n d : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (idx jdx : Fin d → Fin n) :
    gaugeKroneckerPow P d (cubicPsiEquiv d n idx) (cubicPsiEquiv d n jdx) =
      ∏ p : Fin d, P (idx p) (jdx p) := by
  induction d with
  | zero =>
    rw [gaugeKroneckerPow_zero, Subsingleton.elim idx jdx, Matrix.one_apply_eq,
      Finset.univ_eq_empty, Finset.prod_empty]
  | succ d ih =>
    let idx₀ : Fin d → Fin n := fun p ↦ idx p.castSucc
    let jdx₀ : Fin d → Fin n := fun p ↦ jdx p.castSucc
    have hidx : idx = Fin.snoc idx₀ (idx (Fin.last d)) := funext fun q ↦
      Fin.lastCases (by simp) (fun p ↦ by simp [idx₀]) q
    have hjdx : jdx = Fin.snoc jdx₀ (jdx (Fin.last d)) := funext fun q ↦
      Fin.lastCases (by simp) (fun p ↦ by simp [jdx₀]) q
    rw [hidx, hjdx, gaugeKroneckerPow_succ, Matrix.submatrix_apply]
    change kroneckerMat P (gaugeKroneckerPow P d)
      (Fin.cast ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n))
        (cubicPsiEquiv (d + 1) n (Fin.snoc idx₀ (idx (Fin.last d)))))
      (Fin.cast ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n))
        (cubicPsiEquiv (d + 1) n (Fin.snoc jdx₀ (jdx (Fin.last d))))) = _
    rw [cubicPsiEquiv_snoc, cubicPsiEquiv_snoc, kroneckerMat_finMulEquiv, ih,
      Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_last]
    simp_rw [Fin.snoc_castSucc]
    rw [mul_comm]

/-- Left basis-change identity
`khatriRaoPow (P * X₀) d = gaugeKroneckerPow P d * khatriRaoPow X₀ d`. -/
theorem khatriRaoPow_mul_left {n T d : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Matrix (Fin n) (Fin T) ℝ) :
    khatriRaoPow (P * X₀) d = gaugeKroneckerPow P d * khatriRaoPow X₀ d := by
  ext u t
  obtain ⟨idx, rfl⟩ := (cubicPsiEquiv d n).surjective u
  rw [Matrix.mul_apply, ← (cubicPsiEquiv d n).sum_comp]
  simp only [gaugeKroneckerPow_apply_cubicPsiEquiv, khatriRaoPow_apply,
    kroneckerVecPow_cubicPsiEquiv, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun p j ↦ P (idx p) j * X₀ j t)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib

/-- Right multiplication by `gaugeKroneckerPow Q d` preserves `IsAlmostSymmMatrix`. -/
theorem isAlmostSymmMatrix_mul_gaugeKroneckerPow {d n : ℕ}
    {M : Matrix (Fin n) (Fin (n ^ d)) ℝ} (hM : IsAlmostSymmMatrix M)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsAlmostSymmMatrix (M * gaugeKroneckerPow Q d) := by
  rw [isAlmostSymmMatrix_def] at hM ⊢
  intro σ idx i
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (cubicPsiEquiv d n).sum_comp,
    ← (cubicPsiEquiv d n).sum_comp, ← (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))).sum_comp]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  have hc : Equiv.arrowCongr σ.symm (Equiv.refl (Fin n)) jdx = jdx ∘ σ := rfl
  rw [hc, gaugeKroneckerPow_apply_cubicPsiEquiv, gaugeKroneckerPow_apply_cubicPsiEquiv,
    hM σ jdx i]
  congr 1
  exact Equiv.prod_comp σ (fun p ↦ Q (jdx p) (idx p))

/-! ### 2. Input-output HPDS identifiability and repaired SVD-gauge reconstruction -/

private lemma exists_padded_factor_of_rank_lt {l n T : ℕ} {Y : Matrix (Fin l) (Fin T) ℝ}
    (hlt : Y.rank < n) :
    ∃ (C : Matrix (Fin l) (Fin n) ℝ) (X : Matrix (Fin n) (Fin T) ℝ),
      Y = C * X ∧ C.rank ≤ Y.rank ∧ X.rank ≤ Y.rank := by
  obtain ⟨L, R, hLR⟩ := Y.exists_eq_mul_fin_rank
  let C : Matrix (Fin l) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if h : j.1 < Y.rank then L i ⟨j.1, h⟩ else 0
  let X : Matrix (Fin n) (Fin T) ℝ :=
    Matrix.of fun j t ↦ if h : j.1 < Y.rank then R ⟨j.1, h⟩ t else 0
  have hCX : Y = C * X := by
    ext i t
    rw [hLR, Matrix.mul_apply, Matrix.mul_apply]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hlt.le)))]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hlt.le hab)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [C, X, s.2]
    · intro j _ hj
      simp [C, X, show ¬ j.1 < Y.rank from
        fun hjlt ↦ hj (Finset.mem_image.mpr ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, rfl⟩)]
  have hCL : C = L * Matrix.of fun (s : Fin Y.rank) (j : Fin n) ↦
      if s.1 = j.1 then (1 : ℝ) else 0 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j.1 < Y.rank
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp [C, hj]
      · intro s _ hs; simp [show s.1 ≠ j.1 from fun h ↦ hs (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [C, Matrix.of_apply, dite_eq_right hj]
      exact (Finset.sum_eq_zero fun s _ ↦ by simp [show s.1 ≠ j.1 from by omega]).symm
  have hXR : X = (Matrix.of fun (j : Fin n) (s : Fin Y.rank) ↦
      if j.1 = s.1 then (1 : ℝ) else 0) * R := by
    ext j t
    rw [Matrix.mul_apply]
    by_cases hj : j.1 < Y.rank
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp [X, hj]
      · intro s _ hs; simp [show j.1 ≠ s.1 from fun h ↦ hs (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [X, Matrix.of_apply, dite_eq_right hj]
      exact (Finset.sum_eq_zero fun s _ ↦ by simp [show j.1 ≠ s.1 from by omega]).symm
  exact ⟨C, X, hCX,
    hCL ▸ (Matrix.rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width),
    hXR ▸ (Matrix.rank_mul_le_right _ _).trans (by simpa using R.rank_le_card_height)⟩

/-- Output-matrix factorization `Y₀ = C₀ * X_full` determines `(C, X)` uniquely up to a unique
invertible state-space similarity gauge `P ∈ GL_n(ℝ)` (`C = C₀ * P⁻¹`, `X = P * X_full`) if and
only if `Y₀.rank = n`. -/
theorem prop_3_5_output_gauge_iff {l n T : ℕ}
    {C₀ : Matrix (Fin l) (Fin n) ℝ} {X_full : Matrix (Fin n) (Fin T) ℝ}
    {Y₀ : Matrix (Fin l) (Fin T) ℝ} (hY : Y₀ = C₀ * X_full) :
    Y₀.rank = n ↔
      ∀ (C : Matrix (Fin l) (Fin n) ℝ) (X : Matrix (Fin n) (Fin T) ℝ), Y₀ = C * X →
        ∃! P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ C = C₀ * P⁻¹ ∧ X = P * X_full := by
  refine ⟨fun hrank C X hCX ↦ ?_, fun huniq ↦ ?_⟩
  · have hC0_rank : C₀.rank = Fintype.card (Fin n) := by
      have h1 : Y₀.rank ≤ C₀.rank := hY ▸ Matrix.rank_mul_le_left C₀ X_full
      rw [hrank] at h1
      exact le_antisymm C₀.rank_le_card_width ((Fintype.card_fin n).trans_le h1)
    have hX0_rank : X_full.rank = Fintype.card (Fin n) := by
      have h1 : Y₀.rank ≤ X_full.rank := hY ▸ Matrix.rank_mul_le_right C₀ X_full
      rw [hrank] at h1
      exact le_antisymm X_full.rank_le_card_height ((Fintype.card_fin n).trans_le h1)
    have hX_rank : X.rank = Fintype.card (Fin n) := by
      have h1 : Y₀.rank ≤ X.rank := hCX ▸ Matrix.rank_mul_le_right C X
      rw [hrank] at h1
      exact le_antisymm X.rank_le_card_height ((Fintype.card_fin n).trans_le h1)
    have hX0_inj := (Matrix.rank_eq_card_iff_vecMul_injective X_full).mp hX0_rank
    have hXX : IsUnit (X * Xᵀ) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card X).mpr hX_rank
    have hX0X0 : IsUnit (X_full * X_fullᵀ) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card X_full).mpr hX0_rank
    have hCC0 : IsUnit (C₀ᵀ * C₀) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card C₀).mpr hC0_rank
    let Q := X_full * Xᵀ * (X * Xᵀ)⁻¹
    let R := X * X_fullᵀ * (X_full * X_fullᵀ)⁻¹
    have hC0Q : C₀ * Q = C := by
      calc C₀ * Q = (C₀ * X_full) * Xᵀ * (X * Xᵀ)⁻¹ := by simp only [Q, Matrix.mul_assoc]
        _ = C * ((X * Xᵀ) * (X * Xᵀ)⁻¹) := by rw [← hY, hCX]; simp only [Matrix.mul_assoc]
        _ = C := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hXX), Matrix.mul_one]
    have hCR : C * R = C₀ := by
      calc C * R = (C * X) * X_fullᵀ * (X_full * X_fullᵀ)⁻¹ := by simp only [R, Matrix.mul_assoc]
        _ = C₀ * ((X_full * X_fullᵀ) * (X_full * X_fullᵀ)⁻¹) := by
            rw [← hCX, hY]; simp only [Matrix.mul_assoc]
        _ = C₀ := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX0X0),
              Matrix.mul_one]
    have hQR1 : Q * R = 1 := by
      have hmul : (C₀ᵀ * C₀) * (Q * R) = (C₀ᵀ * C₀) * 1 := by
        calc (C₀ᵀ * C₀) * (Q * R) = C₀ᵀ * ((C₀ * Q) * R) := by simp only [Matrix.mul_assoc]
          _ = (C₀ᵀ * C₀) * 1 := by rw [hC0Q, hCR, Matrix.mul_one]
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hCC0), Matrix.one_mul] using
        congrArg ((C₀ᵀ * C₀)⁻¹ * ·) hmul
    have hRinv : R⁻¹ = Q := Matrix.inv_eq_right_inv (mul_eq_one_comm.mp hQR1)
    have hPX : X = R * X_full := by
      have hmul : (C₀ᵀ * C₀) * (Q * X) = (C₀ᵀ * C₀) * X_full := by
        calc (C₀ᵀ * C₀) * (Q * X) = C₀ᵀ * ((C₀ * Q) * X) := by simp only [Matrix.mul_assoc]
          _ = (C₀ᵀ * C₀) * X_full := by rw [hC0Q, ← hCX, hY]; simp only [Matrix.mul_assoc]
      have hQX : Q * X = X_full := by
        simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp hCC0), Matrix.one_mul] using
          congrArg ((C₀ᵀ * C₀)⁻¹ * ·) hmul
      calc X = (R * Q) * X := by rw [mul_eq_one_comm.mp hQR1, Matrix.one_mul]
        _ = R * X_full := by rw [Matrix.mul_assoc, hQX]
    refine ⟨R, ⟨⟨⟨R, Q, mul_eq_one_comm.mp hQR1, hQR1⟩, rfl⟩, by rw [hRinv, hC0Q], hPX⟩,
      fun P' ⟨_, _, hP'X⟩ ↦ ?_⟩
    ext i j
    refine congr_fun (hX0_inj ?_) j
    ext t
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using
      congr_fun (congr_fun (hP'X.symm.trans hPX) i) t
  · have hle_n : Y₀.rank ≤ n := (hY ▸ Matrix.rank_mul_le_left _ _).trans
      (by simpa using C₀.rank_le_card_width)
    by_contra hne
    have hlt : Y₀.rank < n := lt_of_le_of_ne hle_n hne
    by_cases hC_full : C₀.rank = n
    · obtain ⟨C, X, hCX, hCr, _⟩ := exists_padded_factor_of_rank_lt hlt
      obtain ⟨P, ⟨hPu, hCP, _⟩, _⟩ := huniq C X hCX
      have hmul_det : IsUnit (P⁻¹.det * P.det) := by
        rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hPu),
          Matrix.det_one]
        exact isUnit_one
      have hPinv_det : IsUnit P⁻¹.det := isUnit_of_mul_isUnit_left hmul_det
      have hCn : C.rank = n := by
        rw [hCP]; exact (Matrix.rank_mul_eq_left_of_isUnit_det P⁻¹ C₀ hPinv_det).trans hC_full
      omega
    · by_cases hX_full : X_full.rank = n
      · obtain ⟨C, X, hCX, _, hXr⟩ := exists_padded_factor_of_rank_lt hlt
        obtain ⟨P, ⟨hPu, _, hXP⟩, _⟩ := huniq C X hCX
        have hXn : X.rank = n := by
          rw [hXP]; exact (Matrix.rank_mul_eq_right_of_isUnit_det P X_full
            ((Matrix.isUnit_iff_isUnit_det P).mp hPu)).trans hX_full
        omega
      · have hv : ∃ v : Fin n → ℝ, v ≠ 0 ∧ C₀ *ᵥ v = 0 := by
          have hnot : ¬ Function.Injective C₀.mulVec := fun hi ↦
            hC_full (((Matrix.rank_eq_card_iff_mulVec_injective C₀).mpr hi).trans
              (Fintype.card_fin n))
          by_contra hall
          push Not at hall
          refine hnot fun v₁ v₂ hv ↦ sub_eq_zero.mp ?_
          by_contra hsub
          exact hall (v₁ - v₂) hsub (by rw [Matrix.mulVec_sub, hv, sub_self])
        have hw : ∃ w : Fin n → ℝ, w ≠ 0 ∧ w ᵥ* X_full = 0 := by
          have hnot : ¬ Function.Injective X_full.vecMul := fun hi ↦
            hX_full (((Matrix.rank_eq_card_iff_vecMul_injective X_full).mpr hi).trans
              (Fintype.card_fin n))
          by_contra hall
          push Not at hall
          refine hnot fun w₁ w₂ hw ↦ sub_eq_zero.mp ?_
          by_contra hsub
          exact hall (w₁ - w₂) hsub
            (by dsimp only at hw; rw [Matrix.sub_vecMul, hw, sub_self])
        obtain ⟨v, hv_ne, hv_ker⟩ := hv
        obtain ⟨w, hw_ne, hw_ker⟩ := hw
        let E := Matrix.vecMulVec v w
        let s := w ⬝ᵥ v
        let c : ℝ := if s = -1 then -1 else 1
        have hc0 : c ≠ 0 := by dsimp [c]; split_ifs <;> norm_num
        have hden : 1 + c * s ≠ 0 := by
          dsimp [c]
          split_ifs with hs
          · rw [hs]; norm_num
          · intro h; apply hs; linarith
        let P := 1 + c • E
        let Q := 1 - (c / (1 + c * s)) • E
        have hEE : E * E = s • E := by
          ext i j
          simp only [E, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
            smul_eq_mul, s, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hPQ : P * Q = 1 := by
          calc P * Q = 1 + (c - c / (1 + c * s) - c * (c / (1 + c * s)) * s) • E := by
                simp only [P, Q, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                  Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEE]
                ext i j; simp; ring
            _ = 1 := by
                rw [show c - c / (1 + c * s) - c * (c / (1 + c * s)) * s = 0 by field_simp; ring,
                  zero_smul, add_zero]
        have hC0E : C₀ * E = 0 := by
          ext i j
          have hv' : ∑ k, C₀ i k * v k = 0 := congr_fun hv_ker i
          calc (C₀ * E) i j = (∑ k, C₀ i k * v k) * w j := by
                simp only [E, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ = (0 : Matrix (Fin l) (Fin n) ℝ) i j := by rw [hv', zero_mul, Matrix.zero_apply]
        have hEX0 : E * X_full = 0 := by
          ext i t
          have hw' : ∑ k, w k * X_full k t = 0 := congr_fun hw_ker t
          calc (E * X_full) i t = v i * ∑ k, w k * X_full k t := by
                simp only [E, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ = (0 : Matrix (Fin n) (Fin T) ℝ) i t := by rw [hw', mul_zero, Matrix.zero_apply]
        obtain ⟨P₀, _, hP₀⟩ := huniq C₀ X_full hY
        have hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
        have hP1 := (hP₀ P ⟨⟨⟨P, Q, hPQ, mul_eq_one_comm.mp hPQ⟩, rfl⟩,
          by rw [hPinv]; simp [Q, Matrix.mul_sub, Matrix.mul_smul, hC0E],
          by simp [P, Matrix.add_mul, Matrix.smul_mul, hEX0]⟩).trans
          (hP₀ 1 ⟨isUnit_one, by simp, by simp⟩).symm
        have hE0 : c • E = 0 := by rw [← add_eq_left.mp hP1]
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv_ne (funext h)
        obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
        have hij := congr_fun (congr_fun hE0 i) j
        simp only [Matrix.smul_apply, smul_eq_mul, E, Matrix.vecMulVec_apply,
          Matrix.zero_apply] at hij
        exact absurd hij (mul_ne_zero hc0 (mul_ne_zero hi hj))

/-- Necessary and sufficient rank condition for unique identification of `(𝒜₀, B₀)` from discrete
finite-difference state-input data `X₁ - X₀ = τ • (A_{(k)} X̂₀) + B₀ U₀` (`1 ≤ d`, `1 ≤ n`,
`τ ≠ 0`). -/
theorem prop_3_5_state_input_iff {d n m S : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {X₀ X₁ : Matrix (Fin n) (Fin S) ℝ}
    {U₀ : Matrix (Fin m) (Fin S) ℝ}
    (hdata : X₁ - X₀ = τ • (lastModeMatricize 𝒜₀ * khatriRaoPow X₀ d) + B₀ * U₀) :
    (∀ (𝒜 : CubicOrderTensor (d + 1) n) (B : Matrix (Fin n) (Fin m) ℝ), IsAlmostSymmetric 𝒜 →
        X₁ - X₀ = τ • (lastModeMatricize 𝒜 * khatriRaoPow X₀ d) + B * U₀ → 𝒜 = 𝒜₀ ∧ B = B₀) ↔
      (vertStack (khatriRaoPow X₀ d) U₀).rank = almostSymmColDim d n + m := by
  have h := ausys_or_iosys_unique_iff hd (Or.inl hn) hτ h𝒜₀ hdata
  exact ⟨fun hu ↦ h.mp fun 𝒜 B h𝒜 hm ↦ hu 𝒜 B h𝒜 hm.symm,
    fun hr 𝒜 B h𝒜 hm ↦ h.mpr hr 𝒜 B h𝒜 hm.symm⟩

/-- Necessary and sufficient joint rank characterization for input-output HPDS identification:
`Y_full` determines `(C, X)` uniquely up to `GL_n(ℝ)` gauge and `(X_full, U₀)` uniquely identifies
`(𝒜₀, B₀)` if and only if `Y_full.rank = n` and
`(vertStack (khatriRaoPow (firstCols X_full) d) U₀).rank = almostSymmColDim d n + m`. -/
theorem prop_3_5_iosysid {l n m d S : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {C₀ : Matrix (Fin l) (Fin n) ℝ} {X_full : Matrix (Fin n) (Fin (S + 1)) ℝ}
    {Y_full : Matrix (Fin l) (Fin (S + 1)) ℝ}
    {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {U₀ : Matrix (Fin m) (Fin S) ℝ}
    (hY : Y_full = C₀ * X_full)
    (hDyn : tailCols X_full - firstCols X_full =
      τ • (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) d) + B₀ * U₀) :
    ((∀ (C : Matrix (Fin l) (Fin n) ℝ) (X : Matrix (Fin n) (Fin (S + 1)) ℝ), Y_full = C * X →
        ∃! P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ C = C₀ * P⁻¹ ∧ X = P * X_full) ∧
      (∀ (𝒜 : CubicOrderTensor (d + 1) n) (B : Matrix (Fin n) (Fin m) ℝ), IsAlmostSymmetric 𝒜 →
        tailCols X_full - firstCols X_full =
          τ • (lastModeMatricize 𝒜 * khatriRaoPow (firstCols X_full) d) + B * U₀ →
        𝒜 = 𝒜₀ ∧ B = B₀)) ↔
      Y_full.rank = n ∧
        (vertStack (khatriRaoPow (firstCols X_full) d) U₀).rank = almostSymmColDim d n + m :=
  and_congr (prop_3_5_output_gauge_iff hY).symm (prop_3_5_state_input_iff hd hn hτ h𝒜₀ hDyn)

/-- Gauge invariance of the stacked Khatri–Rao/input rank under invertible state-space coordinate
changes `X₀ ↦ P * X₀`. -/
theorem rank_vertStack_gauge_invariant {n m S d : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P) (X₀ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ) :
    (vertStack (khatriRaoPow (P * X₀) d) U₀).rank = (vertStack (khatriRaoPow X₀ d) U₀).rank := by
  have hPinv := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hK : IsUnit (gaugeKroneckerPow P d) :=
    ⟨⟨gaugeKroneckerPow P d, gaugeKroneckerPow P⁻¹ d,
      by rw [← gaugeKroneckerPow_mul, Matrix.mul_nonsing_inv _ hPinv, gaugeKroneckerPow_one],
      by rw [← gaugeKroneckerPow_mul, Matrix.nonsing_inv_mul _ hPinv, gaugeKroneckerPow_one]⟩,
      rfl⟩
  rw [khatriRaoPow_mul_left, rank_vertStack_mul_left_of_isUnit hK]

/-- Non-degenerate two-dimensional quadratic (`n = 2`, `l = 2 ≥ n`, `m = 1`, `k = 3`, `d = 2`)
single-trajectory counterexample demonstrating that full output rank `Y_full.rank = n`, full
stacked Khatri–Rao/input rank `(vertStack (khatriRaoPow (firstCols X_full) 2) U₀).rank =
almostSymmColDim 2 2 + m`, and even a fixed known initial state `X_alt · 0 = X_full · 0` determine
`(𝒜, B, C, X)` from `(U₀, Y_full)` only up to `GL_n(ℝ)` similarity gauge rather than uniquely on
the nose: both `(𝒜₀, B₀, C₀, X_full)` and `(𝒜₁, B₁, C₁, X_alt)` satisfy all standing assumptions
with identical input/output trajectories and initial state, yet `𝒜₁ ≠ 𝒜₀`, `B₁ ≠ B₀`, `C₁ ≠ C₀`,
and `X_alt ≠ X_full`. -/
theorem erratum_prop_3_5_gauge_counterexample :
    ∃ (τ : ℝ) (C₀ C₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (X_full X_alt : Matrix (Fin 2) (Fin 5) ℝ)
      (Y_full : Matrix (Fin 2) (Fin 5) ℝ)
      (𝒜₀ 𝒜₁ : CubicOrderTensor 3 2)
      (B₀ B₁ : Matrix (Fin 2) (Fin 1) ℝ)
      (U₀ : Matrix (Fin 1) (Fin 4) ℝ),
      0 < τ ∧ 𝒜₀ ≠ 0 ∧ B₀ ≠ 0 ∧
      IsAlmostSymmetric 𝒜₀ ∧ ¬ IsSymmetricTensor 𝒜₀ ∧ IsAlmostSymmetric 𝒜₁ ∧
      Y_full = C₀ * X_full ∧ Y_full = C₁ * X_alt ∧
      (∀ i : Fin 2, X_alt i 0 = X_full i 0) ∧
      Y_full.rank = 2 ∧
      (vertStack (khatriRaoPow (firstCols X_full) 2) U₀).rank = almostSymmColDim 2 2 + 1 ∧
      (vertStack (khatriRaoPow (firstCols X_alt) 2) U₀).rank = almostSymmColDim 2 2 + 1 ∧
      tailCols X_full - firstCols X_full =
        τ • (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) 2) + B₀ * U₀ ∧
      tailCols X_alt - firstCols X_alt =
        τ • (lastModeMatricize 𝒜₁ * khatriRaoPow (firstCols X_alt) 2) + B₁ * U₀ ∧
      𝒜₁ ≠ 𝒜₀ ∧ B₁ ≠ B₀ ∧ C₁ ≠ C₀ ∧ X_alt ≠ X_full := by
  let τ : ℝ := 2
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let C₁ : Matrix (Fin 2) (Fin 2) ℝ := C₀ * P
  let X_full : Matrix (Fin 2) (Fin 5) ℝ :=
    Matrix.of ![![1, 0, 1, 2, 2], ![0, 1, 2, 5, 13]]
  let X_alt : Matrix (Fin 2) (Fin 5) ℝ := P * X_full
  let Y_full : Matrix (Fin 2) (Fin 5) ℝ := C₀ * X_full
  let 𝒜₀ : CubicOrderTensor 3 2 := fun j ↦
    if j (Fin.last 2) = 1 ∧ (∀ p : Fin 2, j p.castSucc = 0) then 1 else 0
  let A₁ : Matrix (Fin 2) (Fin (2 ^ 2)) ℝ :=
    P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P 2
  let 𝒜₁ : CubicOrderTensor 3 2 := (lastModeMatricizeEquiv 2 2).symm A₁
  let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let B₁ : Matrix (Fin 2) (Fin 1) ℝ := P * B₀
  let U₀ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![-1, 1, 1, 0]]
  have hPP : P * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_unit : IsUnit P := ⟨⟨P, P, hPP, hPP⟩, rfl⟩
  have h𝒜₀_ne : 𝒜₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h ![0, 0, 1]
    have hc : (![0, 0, 1] : Fin 3 → Fin 2) (Fin.last 2) = 1 ∧
        ∀ p : Fin 2, (![0, 0, 1] : Fin 3 → Fin 2) p.castSucc = 0 := by decide
    dsimp only [𝒜₀] at h0
    rw [ite_eq_left_iff.mpr fun hnc ↦ absurd hc hnc] at h0
    exact one_ne_zero h0
  have hB₀_ne : B₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0
    simp [B₀] at h0
  have h𝒜₀_symm : IsAlmostSymmetric 𝒜₀ := by
    rw [isAlmostSymmetric_def]
    intro σ idx i
    have heq : (∀ p : Fin 2, idx (σ p) = 0) ↔ ∀ p : Fin 2, idx p = 0 :=
      ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩
    simp only [𝒜₀, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, heq]
  have h𝒜₀_nsym : ¬ IsSymmetricTensor 𝒜₀ := fun hsym ↦ by
    rw [isSymmetricTensor_def] at hsym
    have h := hsym (Equiv.swap 0 (Fin.last 2)) ![0, 0, 1]
    let w : Fin 3 → Fin 2 := ![0, 0, 1] ∘ ⇑(Equiv.swap (0 : Fin 3) (Fin.last 2))
    have hw : ¬ (w (Fin.last 2) = 1 ∧ ∀ p : Fin 2, w p.castSucc = 0) := by decide
    have hv : (![0, 0, 1] : Fin 3 → Fin 2) (Fin.last 2) = 1 ∧
        ∀ p : Fin 2, (![0, 0, 1] : Fin 3 → Fin 2) p.castSucc = 0 := by decide
    change 𝒜₀ w = 𝒜₀ ![0, 0, 1] at h
    dsimp only [𝒜₀] at h
    rw [ite_eq_right_iff.mpr fun hcw ↦ absurd hcw hw,
      ite_eq_left_iff.mpr fun hnv ↦ absurd hv hnv] at h
    exact zero_ne_one h
  have h𝒜₁_symm : IsAlmostSymmetric 𝒜₁ :=
    (isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff A₁).mpr
      (isAlmostSymmMatrix_mul_gaugeKroneckerPow
        (isAlmostSymmMatrix_mul_left P ((isAlmostSymmMatrix_lastModeMatricize_iff 𝒜₀).mpr h𝒜₀_symm))
        P)
  have hY_alt : Y_full = C₁ * X_alt := by
    symm
    calc C₁ * X_alt = C₀ * ((P * P) * X_full) := by simp only [C₁, X_alt, Matrix.mul_assoc]
      _ = Y_full := by rw [hPP, Matrix.one_mul]
  have hinit : ∀ i : Fin 2, X_alt i 0 = X_full i 0 := fun i ↦ by
    fin_cases i <;> simp [X_alt, P, X_full, Matrix.mul_apply, Fin.sum_univ_two]
  have hY_rank : Y_full.rank = 2 := by
    refine le_antisymm ((Y_full.rank_le_card_height).trans_eq (Fintype.card_fin 2)) ?_
    let subY := Y_full.submatrix id ![0, 1]
    have hsubY : subY = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [subY, Y_full, C₀, X_full]
    have hr2 : subY.rank = 2 := by rw [hsubY]; simp
    have hle := Matrix.rank_submatrix_le Y_full id ![0, 1]
    rw [hr2] at hle; exact hle
  have hdim22 : almostSymmColDim 2 2 = 3 := by
    rw [almostSymmColDim_eq_choose (by decide)]; decide
  have hM_rank : (vertStack (khatriRaoPow (firstCols X_full) 2) U₀).rank =
      almostSymmColDim 2 2 + 1 := by
    rw [hdim22]
    let M := vertStack (khatriRaoPow (firstCols X_full) 2) U₀
    refine le_antisymm ((M.rank_le_card_width).trans_eq (Fintype.card_fin 4)) ?_
    let r₀ : Fin (2 ^ 2 + 1) := finSumFinEquiv (Sum.inl (cubicPsiEquiv 2 2 ![0, 0]))
    let r₁ : Fin (2 ^ 2 + 1) := finSumFinEquiv (Sum.inl (cubicPsiEquiv 2 2 ![0, 1]))
    let r₂ : Fin (2 ^ 2 + 1) := finSumFinEquiv (Sum.inl (cubicPsiEquiv 2 2 ![1, 1]))
    let r₃ : Fin (2 ^ 2 + 1) := finSumFinEquiv (Sum.inr (0 : Fin 1))
    let sub4 := M.submatrix ![r₀, r₁, r₂, r₃] id
    have heval : ∀ (idx : Fin 2 → Fin 2) (t : Fin 4),
        khatriRaoPow (firstCols X_full) 2 (cubicPsiEquiv 2 2 idx) t =
          firstCols X_full (idx 0) t * firstCols X_full (idx 1) t := fun idx t ↦ by
      rw [khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv, Fin.prod_univ_two]
    have hsub4 : sub4 =
        Matrix.of ![![1, 0, 1, 4], ![0, 0, 2, 10], ![0, 1, 4, 25], ![-1, 1, 1, 0]] := by
      ext a t
      fin_cases a
      · change M r₀ t = _
        dsimp only [M, r₀]
        rw [vertStack_finSumFinEquiv_inl, heval]; fin_cases t <;> simp [X_full]; norm_num
      · change M r₁ t = _
        dsimp only [M, r₁]
        rw [vertStack_finSumFinEquiv_inl, heval]; fin_cases t <;> simp [X_full]; norm_num
      · change M r₂ t = _
        dsimp only [M, r₂]
        rw [vertStack_finSumFinEquiv_inl, heval]; fin_cases t <;> simp [X_full] <;> norm_num
      · change M r₃ t = _
        dsimp only [M, r₃]
        rw [vertStack_finSumFinEquiv_inr]; fin_cases t <;> simp [U₀]
    have hinj : Function.Injective sub4.mulVec := by
      intro v₁ v₂ hv
      let w := v₁ - v₂
      have hw : sub4 *ᵥ w = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
      have h0 : w 0 + w 2 + 4 * w 3 = 0 := by
        have h0' := congr_fun hw 0
        simp [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0'; linarith
      have h1 : 2 * w 2 + 10 * w 3 = 0 := by
        have h1' := congr_fun hw 1
        simp [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1'; linarith
      have h2 : w 1 + 4 * w 2 + 25 * w 3 = 0 := by
        have h2' := congr_fun hw 2
        simp [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h2'; linarith
      have h3 : -w 0 + w 1 + w 2 = 0 := by
        have h3' := congr_fun hw 3
        simp [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h3'; linarith
      have hw0 : w 0 = 0 := by linarith
      have hw1 : w 1 = 0 := by linarith
      have hw2 : w 2 = 0 := by linarith
      have hw3 : w 3 = 0 := by linarith
      refine sub_eq_zero.mp (funext fun j ↦ ?_)
      fin_cases j
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
    have hr4 : sub4.rank = 4 :=
      ((Matrix.rank_eq_card_iff_mulVec_injective sub4).mpr hinj).trans (Fintype.card_fin 4)
    have hle := Matrix.rank_submatrix_le M ![r₀, r₁, r₂, r₃] id
    rw [hr4] at hle; exact hle
  have hM_alt_rank : (vertStack (khatriRaoPow (firstCols X_alt) 2) U₀).rank =
      almostSymmColDim 2 2 + 1 := by
    dsimp only [X_alt]
    rw [← mul_firstCols, rank_vertStack_gauge_invariant hP_unit]
    exact hM_rank
  let z2 : Fin 2 → Fin 2 := ![0, 0]
  have h𝒜₀_zero_of_ne : ∀ (idx : Fin 2 → Fin 2) (i : Fin 2),
      idx ≠ z2 → 𝒜₀ (Fin.snoc idx i) = 0 := fun idx i hne ↦ by
    dsimp only [𝒜₀]
    refine ite_eq_right_iff.mpr fun ⟨_, hall⟩ ↦ absurd (funext fun p ↦ ?_) hne
    have hp := hall p
    rw [Fin.snoc_castSucc] at hp
    fin_cases p <;> exact hp
  have hsnoc : ∀ k : Fin 2, 𝒜₀ (Fin.snoc z2 k) = if k = 1 then 1 else 0 := fun k ↦ by
    dsimp only [𝒜₀]
    have hall : ∀ p : Fin 2, (Fin.snoc (α := fun _ ↦ Fin 2) z2 k) p.castSucc = 0 := fun p ↦ by
      rw [Fin.snoc_castSucc]; fin_cases p <;> rfl
    rw [Fin.snoc_last]
    simp [hall]
  have hdyn₀ : tailCols X_full - firstCols X_full =
      τ • (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) 2) + B₀ * U₀ := by
    ext i t
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      ← (cubicPsiEquiv 2 2).sum_comp]
    simp only [lastModeMatricize_cubicPsiEquiv, khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv,
      Fin.prod_univ_two]
    rw [Finset.sum_eq_single z2
      (fun idx _ hne ↦ by rw [h𝒜₀_zero_of_ne idx i hne, zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
      hsnoc i, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases t <;> simp [z2, X_full, B₀, U₀, τ] <;> norm_num
  have hA₁_mat : lastModeMatricize 𝒜₁ = A₁ := by
    rw [← lastModeMatricizeEquiv_apply, LinearEquiv.apply_symm_apply]
  have hdyn₁ : tailCols X_alt - firstCols X_alt =
      τ • (lastModeMatricize 𝒜₁ * khatriRaoPow (firstCols X_alt) 2) + B₁ * U₀ := by
    dsimp only [X_alt, B₁]
    rw [← mul_tailCols, ← mul_firstCols, ← Matrix.mul_sub, hdyn₀, Matrix.mul_add,
      Matrix.mul_smul, hA₁_mat, khatriRaoPow_mul_left,
      show A₁ * (gaugeKroneckerPow P 2 * khatriRaoPow (firstCols X_full) 2) =
        P * (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) 2) by
        calc P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P 2 *
              (gaugeKroneckerPow P 2 * khatriRaoPow (firstCols X_full) 2)
            = P * lastModeMatricize 𝒜₀ *
                (gaugeKroneckerPow (P * P) 2 * khatriRaoPow (firstCols X_full) 2) := by
              rw [gaugeKroneckerPow_mul]; simp only [Matrix.mul_assoc]
          _ = P * (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) 2) := by
              rw [hPP, gaugeKroneckerPow_one, Matrix.one_mul, Matrix.mul_assoc],
      Matrix.mul_assoc P B₀ U₀]
  have h𝒜_ne : 𝒜₁ ≠ 𝒜₀ := fun h ↦ by
    have hmat := congr_fun (congr_fun (hA₁_mat.symm.trans (congr_arg lastModeMatricize h)) 1)
      (cubicPsiEquiv 2 2 z2)
    dsimp only [A₁] at hmat
    rw [Matrix.mul_apply, ← (cubicPsiEquiv 2 2).sum_comp, lastModeMatricize_cubicPsiEquiv] at hmat
    simp only [gaugeKroneckerPow_apply_cubicPsiEquiv, Fin.prod_univ_two, Matrix.mul_apply,
      Fin.sum_univ_two, lastModeMatricize_cubicPsiEquiv] at hmat
    rw [Finset.sum_eq_single z2
      (fun idx _ hne ↦ by
        rw [h𝒜₀_zero_of_ne idx 0 hne, h𝒜₀_zero_of_ne idx 1 hne]
        ring)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem), hsnoc 0, hsnoc 1] at hmat
    simp [z2, P] at hmat
    norm_num at hmat
  have hB_ne : B₁ ≠ B₀ := fun h ↦ by
    have h1 := congr_fun (congr_fun h 1) 0
    simp [B₁, P, B₀, Matrix.mul_apply, Fin.sum_univ_two] at h1
    norm_num at h1
  have hC_ne : C₁ ≠ C₀ := fun h ↦ by
    have h1 := congr_fun (congr_fun h 1) 1
    simp [C₁, P, C₀] at h1
    norm_num at h1
  have hX_ne : X_alt ≠ X_full := fun h ↦ by
    have h1 := congr_fun (congr_fun h 1) 1
    simp [X_alt, P, X_full, Matrix.mul_apply, Fin.sum_univ_two] at h1
    norm_num at h1
  exact ⟨τ, C₀, C₁, X_full, X_alt, Y_full, 𝒜₀, 𝒜₁, B₀, B₁, U₀, by norm_num, h𝒜₀_ne, hB₀_ne,
    h𝒜₀_symm, h𝒜₀_nsym, h𝒜₁_symm, rfl, hY_alt, hinit, hY_rank, hM_rank, hM_alt_rank,
    hdyn₀, hdyn₁, h𝒜_ne, hB_ne, hC_ne, hX_ne⟩

/-- Gauge-covariant compact-SVD reconstruction of `(C, A_{(k)}, B)` from input-output data
`(U₀, Y_full)`: given compact SVDs `Y_full = U * diag(σ) * Vᵀ` and
`[khatriRaoPow X₀_t d; U₀]ᵀ = U₁ * diag(σ₁) * V₁ᵀ` where `X_tilde = diag(σ) * Vᵀ`, the matrix
`P = Uᵀ * C₀` is invertible and the repaired difference/scaled formulas recover
`U = C₀ * P⁻¹`, `A_rec = P * A_{(k)} * (P⁻¹)^{\otimes d}`, and `B_rec = P * B₀`. -/
theorem prop_3_6_repaired {l n m d S r₁ : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {C₀ : Matrix (Fin l) (Fin n) ℝ} {X_full : Matrix (Fin n) (Fin (S + 1)) ℝ}
    {Y_full : Matrix (Fin l) (Fin (S + 1)) ℝ}
    {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {U₀ : Matrix (Fin m) (Fin S) ℝ}
    (hY : Y_full = C₀ * X_full)
    (hDyn : tailCols X_full - firstCols X_full =
      τ • (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) d) + B₀ * U₀)
    (hrankY : Y_full.rank = n)
    (hrankM : (vertStack (khatriRaoPow (firstCols X_full) d) U₀).rank = almostSymmColDim d n + m)
    {U : Matrix (Fin l) (Fin n) ℝ} {σ : Fin n → ℝ} {V : Matrix (Fin (S + 1)) (Fin n) ℝ}
    (hSVD_Y : Matrix.IsUnitaryReducedSVD Y_full U σ V)
    {U₁ : Matrix (Fin S) (Fin r₁) ℝ} {σ₁ : Fin r₁ → ℝ}
    {V₁ : Matrix (Fin (n ^ d + m)) (Fin r₁) ℝ}
    (hSVD_M : Matrix.IsUnitaryReducedSVD
      (vertStack (khatriRaoPow (firstCols (Matrix.diagonal σ * Vᵀ)) d) U₀)ᵀ U₁ σ₁ V₁) :
    let X_tilde := Matrix.diagonal σ * Vᵀ
    let X₀_t := firstCols X_tilde
    let X₁_t := tailCols X_tilde
    let T_pinv := U₁ * (Matrix.diagonal σ₁).pinv * V₁ᵀ
    let A_rec := τ⁻¹ • ((X₁_t - X₀_t) * leftBlock (n ^ d) m T_pinv)
    let B_rec := (X₁_t - X₀_t) * rightBlock (n ^ d) m T_pinv
    let P := Uᵀ * C₀
    IsUnit P ∧ U = C₀ * P⁻¹ ∧ X_tilde = P * X_full ∧ IsAlmostSymmMatrix A_rec ∧
      A_rec = P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P⁻¹ d ∧ B_rec = P * B₀ := by
  intro X_tilde X₀_t X₁_t T_pinv A_rec B_rec P
  obtain ⟨hU_orth, _, _, _, hY_svd⟩ := (Matrix.isUnitaryReducedSVD_def Y_full U σ V).mp hSVD_Y
  have hUU : Uᵀ * U = 1 := by simpa using Matrix.isUnitaryCols_iff.mp hU_orth
  have hY_fac : Y_full = U * X_tilde := by simpa [X_tilde, Matrix.mul_assoc] using hY_svd
  obtain ⟨P', ⟨hP'_unit, hCP', hXP'⟩, _⟩ :=
    (prop_3_5_output_gauge_iff hY).mp hrankY U X_tilde hY_fac
  have hPP' : P = P' := by
    have h1 : (Uᵀ * C₀) * P'⁻¹ = Uᵀ * U := by rw [Matrix.mul_assoc, ← hCP']
    rw [hUU] at h1
    have hP'_det : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det P').mp hP'_unit
    calc P = ((Uᵀ * C₀) * P'⁻¹) * P' := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP'_det, Matrix.mul_one]
      _ = P' := by rw [h1, Matrix.one_mul]
  have hP_unit : IsUnit P := hPP' ▸ hP'_unit
  have hCP : U = C₀ * P⁻¹ := hPP' ▸ hCP'
  have hXP : X_tilde = P * X_full := hPP' ▸ hXP'
  have hP_det := (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
  let M_tilde := vertStack (khatriRaoPow X₀_t d) U₀
  have hSVD_MT : Matrix.IsUnitaryReducedSVD M_tilde V₁ σ₁ U₁ := by
    simpa [M_tilde, X₀_t, X_tilde] using Matrix.isUnitaryReducedSVD_conjTranspose hSVD_M
  have hSymm_A : IsAlmostSymmMatrix A_rec := by
    rw [isAlmostSymmMatrix_def]
    intro σp idx i
    have hrow : V₁ (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n (idx ∘ σp)))) =
        V₁ (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n idx))) :=
      leftFactor_row_eq_of_row_eq hSVD_MT fun j ↦ by
        simp only [M_tilde, vertStack_finSumFinEquiv_inl, khatriRaoPow_apply,
          kroneckerVecPow_cubicPsiEquiv]
        exact Equiv.prod_comp σp (fun p ↦ X₀_t (idx p) j)
    have hcol : ∀ s, T_pinv s (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n (idx ∘ σp)))) =
        T_pinv s (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n idx))) := fun s ↦ by
      simp only [T_pinv, Matrix.mul_apply, Matrix.transpose_apply, congr_fun hrow]
    simp only [A_rec, leftBlock_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hcol s]
  let A_true := P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P⁻¹ d
  let 𝒜_true := (lastModeMatricizeEquiv d n).symm A_true
  have hA_true : lastModeMatricize 𝒜_true = A_true := by
    rw [← lastModeMatricizeEquiv_apply, LinearEquiv.apply_symm_apply]
  have hSymm_true : IsAlmostSymmetric 𝒜_true :=
    (isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff A_true).mpr
      (isAlmostSymmMatrix_mul_gaugeKroneckerPow
        (isAlmostSymmMatrix_mul_left P ((isAlmostSymmMatrix_lastModeMatricize_iff 𝒜₀).mpr h𝒜₀))
        P⁻¹)
  have hX₀t : X₀_t = P * firstCols X_full := by rw [mul_firstCols, ← hXP]
  have hX₁t : X₁_t = P * tailCols X_full := by rw [mul_tailCols, ← hXP]
  have hDyn_true : X₁_t - X₀_t = τ • (lastModeMatricize 𝒜_true * khatriRaoPow X₀_t d) +
      (P * B₀) * U₀ := by
    rw [hA_true, hX₀t, hX₁t, ← Matrix.mul_sub, hDyn, Matrix.mul_add, Matrix.mul_smul,
      khatriRaoPow_mul_left,
      show A_true * (gaugeKroneckerPow P d * khatriRaoPow (firstCols X_full) d) =
        P * (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) d) by
        calc P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P⁻¹ d *
              (gaugeKroneckerPow P d * khatriRaoPow (firstCols X_full) d)
            = P * lastModeMatricize 𝒜₀ * (gaugeKroneckerPow (P⁻¹ * P) d *
                khatriRaoPow (firstCols X_full) d) := by
              rw [gaugeKroneckerPow_mul]; simp only [Matrix.mul_assoc]
          _ = P * (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) d) := by
              rw [Matrix.nonsing_inv_mul _ hP_det, gaugeKroneckerPow_one, Matrix.one_mul,
                Matrix.mul_assoc],
      Matrix.mul_assoc P B₀ U₀]
  have hpinv_eq : T_pinv = M_tilde.pinv := (pinv_eq_of_isUnitaryReducedSVD hSVD_MT).symm
  have hA_rec : lastModeMatricize ((lastModeMatricizeEquiv d n).symm A_rec) = A_rec := by
    rw [← lastModeMatricizeEquiv_apply, LinearEquiv.apply_symm_apply]
  have hDyn_rec : X₁_t - X₀_t = τ • (lastModeMatricize ((lastModeMatricizeEquiv d n).symm A_rec) *
      khatriRaoPow X₀_t d) + B_rec * U₀ := by
    rw [hA_rec]
    have h1 : τ • (A_rec * khatriRaoPow X₀_t d) + B_rec * U₀ =
        (X₁_t - X₀_t) * (M_tilde.pinv * M_tilde) := by
      have hτA : τ • A_rec = (X₁_t - X₀_t) * leftBlock (n ^ d) m T_pinv := by
        dsimp only [A_rec]; rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]
      calc τ • (A_rec * khatriRaoPow X₀_t d) + B_rec * U₀
          = (τ • A_rec) * khatriRaoPow X₀_t d + B_rec * U₀ := by rw [← Matrix.smul_mul]
        _ = horizStack ((X₁_t - X₀_t) * leftBlock (n ^ d) m T_pinv)
              ((X₁_t - X₀_t) * rightBlock (n ^ d) m T_pinv) * M_tilde := by
            dsimp only [B_rec, M_tilde]
            rw [hτA, horizStack_mul_vertStack]
        _ = (X₁_t - X₀_t) * T_pinv * M_tilde := by
            rw [← leftBlock_mul, ← rightBlock_mul, horizStack_leftBlock_rightBlock]
        _ = (X₁_t - X₀_t) * (M_tilde.pinv * M_tilde) := by rw [hpinv_eq, Matrix.mul_assoc]
    symm
    rw [h1, hDyn_true]
    have hfac : τ • (lastModeMatricize 𝒜_true * khatriRaoPow X₀_t d) + (P * B₀) * U₀ =
        horizStack (τ • lastModeMatricize 𝒜_true) (P * B₀) * M_tilde := by
      rw [horizStack_mul_vertStack, Matrix.smul_mul]
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc M_tilde, Matrix.mul_pinv_mul_self]
  have hrank_t : M_tilde.rank = almostSymmColDim d n + m := by
    dsimp only [M_tilde]
    rw [hX₀t, rank_vertStack_gauge_invariant hP_unit]
    exact hrankM
  obtain ⟨h𝒜_eq, hB_eq⟩ := (prop_3_5_state_input_iff hd hn hτ hSymm_true hDyn_true).mpr hrank_t
    ((lastModeMatricizeEquiv d n).symm A_rec) B_rec
    ((isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff A_rec).mpr hSymm_A) hDyn_rec
  have hA_eq := (congr_arg (lastModeMatricizeEquiv d n) h𝒜_eq).trans
    (by simpa only [lastModeMatricizeEquiv_apply] using hA_true)
  exact ⟨hP_unit, hCP, hXP, hSymm_A,
    by simpa only [LinearEquiv.apply_symm_apply] using hA_eq, hB_eq⟩

/-- Non-degenerate counterexample (`𝒜₀ ≠ 0`, `B₀ ≠ 0`, `0 < τ`, full output and stacked ranks)
refuting the unshifted/unscaled formula `X₁ * T₁ = lastModeMatricize 𝒜₀` while verifying the
repaired difference/scaled gauge formula
`τ⁻¹ • ((X₁ - X₀) * T₁) = P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P⁻¹ 1`. -/
theorem erratum_prop_3_6_counterexample :
    ∃ (τ : ℝ) (C₀ : Matrix (Fin 1) (Fin 1) ℝ) (X_full : Matrix (Fin 1) (Fin 3) ℝ)
      (Y_full : Matrix (Fin 1) (Fin 3) ℝ) (𝒜₀ : CubicOrderTensor 2 1)
      (B₀ : Matrix (Fin 1) (Fin 1) ℝ) (U₀ : Matrix (Fin 1) (Fin 2) ℝ)
      (U : Matrix (Fin 1) (Fin 1) ℝ) (σ : Fin 1 → ℝ) (V : Matrix (Fin 3) (Fin 1) ℝ)
      (U₁ : Matrix (Fin 2) (Fin 2) ℝ) (σ₁ : Fin 2 → ℝ) (V₁ : Matrix (Fin 2) (Fin 2) ℝ),
      let X_tilde := Matrix.diagonal σ * Vᵀ
      let X₀ := firstCols X_tilde
      let X₁ := tailCols X_tilde
      let M_stack := vertStack (khatriRaoPow X₀ 1) U₀
      let T_pinv := U₁ * (Matrix.diagonal σ₁).pinv * V₁ᵀ
      let P := Uᵀ * C₀
      0 < τ ∧ 𝒜₀ ≠ 0 ∧ B₀ ≠ 0 ∧
      Y_full = C₀ * X_full ∧ Y_full.rank = 1 ∧ M_stack.rank = almostSymmColDim 1 1 + 1 ∧
      IsAlmostSymmetric 𝒜₀ ∧
      tailCols X_full - firstCols X_full =
        τ • (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) 1) + B₀ * U₀ ∧
      Matrix.IsUnitaryReducedSVD Y_full U σ V ∧
      Matrix.IsUnitaryReducedSVD M_stackᵀ U₁ σ₁ V₁ ∧
      X₁ * leftBlock (1 ^ 1) 1 T_pinv ≠ lastModeMatricize 𝒜₀ ∧
      X₁ * leftBlock (1 ^ 1) 1 T_pinv ≠ P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P⁻¹ 1 ∧
      τ⁻¹ • ((X₁ - X₀) * leftBlock (1 ^ 1) 1 T_pinv) =
        P * lastModeMatricize 𝒜₀ * gaugeKroneckerPow P⁻¹ 1 := by
  let τ : ℝ := 2
  let C₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X_full : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![2, 2, 1]]
  let Y_full : Matrix (Fin 1) (Fin 3) ℝ := C₀ * X_full
  let 𝒜₀ : CubicOrderTensor 2 1 := fun _ ↦ -1 / 8
  let B₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1 / 2]]
  let U₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, 1]]
  let U : Matrix (Fin 1) (Fin 1) ℝ := 1
  let σ : Fin 1 → ℝ := fun _ ↦ 3
  let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![2 / 3], ![2 / 3], ![1 / 3]]
  let s2 := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / s2, -(1 / s2)], ![1 / s2, 1 / s2]]
  let σ₁ : Fin 2 → ℝ := ![2 * s2, s2]
  let V₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hXt_eq : Matrix.diagonal σ * Vᵀ = X_full := by
    ext i j
    fin_cases i; fin_cases j <;> simp [σ, V, X_full, Matrix.mul_apply] <;> norm_num
  have hY_svd : Matrix.IsUnitaryReducedSVD Y_full U σ V := by
    rw [Matrix.isUnitaryReducedSVD_iff]
    refine ⟨by simp [U], ?_, fun _ ↦ by norm_num [σ], fun _ _ _ ↦ le_rfl, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simp [V, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · simp [Y_full, C₀, U, hXt_eq]
  have hM_val : vertStack (khatriRaoPow (firstCols (Matrix.diagonal σ * Vᵀ)) 1) U₀ =
      Matrix.of ![![2, 2], ![-1, 1]] := by
    rw [hXt_eq]
    ext r j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    rcases s with i | i
    · rw [show i = 0 from Fin.ext (by omega), vertStack_finSumFinEquiv_inl,
        khatriRaoPow_one_eq_submatrix]
      change firstCols X_full 0 j = Matrix.of ![![2, 2], ![-1, 1]] 0 j
      fin_cases j <;> simp [X_full]
    · rw [show i = 0 from Fin.ext (by omega), vertStack_finSumFinEquiv_inr]
      change U₀ 0 j = Matrix.of ![![2, 2], ![-1, 1]] 1 j
      fin_cases j <;> simp [U₀]
  have hU1_orth : U₁ᴴ * U₁ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hs2]
  have hσ1_pos : ∀ i : Fin 2, 0 < σ₁ i := fun i ↦ by
    fin_cases i <;> simp [σ₁] <;> linarith
  have hM_svd : Matrix.IsUnitaryReducedSVD
      (vertStack (khatriRaoPow (firstCols (Matrix.diagonal σ * Vᵀ)) 1) U₀)ᵀ U₁ σ₁ V₁ := by
    rw [hM_val, Matrix.isUnitaryReducedSVD_iff]
    refine ⟨hU1_orth, by simp [V₁], hσ1_pos, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; simp [σ₁]; linarith
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U₁, σ₁, V₁, Matrix.vecMul_diagonal] <;> field_simp
  have hY_rank : Y_full.rank = 1 := by
    refine le_antisymm ((Y_full.rank_le_card_height).trans_eq (Fintype.card_fin 1)) ?_
    have hdet : (Y_full.submatrix id (fun _ : Fin 1 ↦ 0)).det ≠ 0 := by simp [Y_full, C₀, X_full]
    simpa [Matrix.rank_of_det_ne_zero hdet] using
      Matrix.rank_submatrix_le Y_full id (fun _ : Fin 1 ↦ (0 : Fin 3))
  have hM_rank_full : (vertStack (khatriRaoPow (firstCols X_full) 1) U₀).rank =
      almostSymmColDim 1 1 + 1 := by
    have hM_val' : vertStack (khatriRaoPow (firstCols X_full) 1) U₀ =
        Matrix.of ![![2, 2], ![-1, 1]] := by rwa [hXt_eq] at hM_val
    rw [hM_val', almostSymmColDim_one]
    simpa using Matrix.rank_of_det_ne_zero
      (by rw [Matrix.det_fin_two]; norm_num : (Matrix.of ![![(2 : ℝ), 2], ![-1, 1]]).det ≠ 0)
  have hM_rank : (vertStack (khatriRaoPow (firstCols (Matrix.diagonal σ * Vᵀ)) 1) U₀).rank =
      almostSymmColDim 1 1 + 1 := by rw [hXt_eq]; exact hM_rank_full
  have hdyn : tailCols X_full - firstCols X_full =
      τ • (lastModeMatricize 𝒜₀ * khatriRaoPow (firstCols X_full) 1) + B₀ * U₀ := by
    ext i j
    fin_cases i; fin_cases j <;>
      simp [khatriRaoPow_one_eq_submatrix, lastModeMatricize_apply, X_full, 𝒜₀, B₀, U₀, τ,
        Matrix.mul_apply] <;> norm_num
  have hrep := prop_3_6_repaired (d := 1) le_rfl le_rfl (by norm_num : τ ≠ 0)
    (isAlmostSymmetric_one 𝒜₀) (rfl : Y_full = C₀ * X_full) hdyn hY_rank hM_rank_full hY_svd hM_svd
  have hP1 : Uᵀ * C₀ = 1 := by simp [U, C₀]
  have hne : tailCols (Matrix.diagonal σ * Vᵀ) *
      leftBlock (1 ^ 1) 1 (U₁ * (Matrix.diagonal σ₁).pinv * V₁ᵀ) ≠ lastModeMatricize 𝒜₀ := by
    rw [hXt_eq]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have hinl : (finSumFinEquiv (Sum.inl (0 : Fin (1 ^ 1))) : Fin (1 ^ 1 + 1)) = 0 := rfl
    rw [pinv_diagonal_of_pos hσ1_pos, lastModeMatricize_apply] at h00
    simp [X_full, 𝒜₀, leftBlock_apply, hinl, U₁, V₁, σ₁, Matrix.mul_apply,
      Matrix.vecMul_diagonal, Fin.sum_univ_two] at h00
    field_simp [hs2pos.ne'] at h00
    nlinarith [hs2, h00]
  have hne_gauge : tailCols (Matrix.diagonal σ * Vᵀ) *
      leftBlock (1 ^ 1) 1 (U₁ * (Matrix.diagonal σ₁).pinv * V₁ᵀ) ≠
      (Uᵀ * C₀) * lastModeMatricize 𝒜₀ * gaugeKroneckerPow (Uᵀ * C₀)⁻¹ 1 := by
    rw [hP1, inv_one, gaugeKroneckerPow_one, Matrix.one_mul, Matrix.mul_one]
    exact hne
  have h𝒜_ne : 𝒜₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (fun _ ↦ 0); simp [𝒜₀] at h0
  have hB_ne : B₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; simp [B₀] at h0
  exact ⟨τ, C₀, X_full, Y_full, 𝒜₀, B₀, U₀, U, σ, V, U₁, σ₁, V₁,
    by norm_num [τ], h𝒜_ne, hB_ne, rfl, hY_rank, hM_rank, isAlmostSymmetric_one 𝒜₀,
    hdyn, hY_svd, hM_svd, hne, hne_gauge, hrep.2.2.2.2.1⟩

/-! ### 3. Frobenius least-squares regression for noisy input-output HPDSs -/

section NoisyLeastSquares

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm `‖A‖_F²` of a real matrix `A`. -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖A‖ ^ 2

/-- Definitional expansion of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ‖A‖ ^ 2 := by
  rfl

/-- Entrywise sum-of-squares formula `frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2`. -/
theorem frobeniusNormSq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [frobeniusNormSq_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_ls_pythagoras {n p S : ℕ} (Z : Matrix (Fin n) (Fin S) ℝ)
    (M : Matrix (Fin p) (Fin S) ℝ) (Θ : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusNormSq (Z - Θ * M) =
      frobeniusNormSq (Z - (Z * M.pinv) * M) + frobeniusNormSq ((Z * M.pinv - Θ) * M) := by
  let G := Z * M.pinv
  have hsplit : Z - Θ * M = (Z - G * M) + (G - Θ) * M := by rw [Matrix.sub_mul]; abel
  have hMM : (M.pinv * M) * Mᵀ = Mᵀ := by
    have hh : (M.pinv * M)ᵀ = M.pinv * M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul M).eq
    calc (M.pinv * M) * Mᵀ = (M.pinv * M)ᵀ * Mᵀ := by rw [hh]
      _ = (M * (M.pinv * M))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = Mᵀ := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have horth : inner ℝ (Z - G * M) ((G - Θ) * M) = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
    have hinner : (Z - G * M) * Mᵀ = 0 := by
      calc (Z - G * M) * Mᵀ
          = Z * Mᵀ - (Z * M.pinv) * M * Mᵀ := Matrix.sub_mul Z (G * M) Mᵀ
        _ = Z * Mᵀ - Z * ((M.pinv * M) * Mᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hMM, sub_self]
    have hprod : ((G - Θ) * M) * (Z - G * M)ᵀ = 0 := by
      calc (G - Θ) * M * (Z - G * M)ᵀ
          = (G - Θ) * ((Z - G * M) * Mᵀ)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [hinner, Matrix.transpose_zero, Matrix.mul_zero]
    rw [hprod, Matrix.trace_zero]
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, hsplit, norm_add_sq_real,
    horth, mul_zero, add_zero]

/-- Multivariate Frobenius least-squares objective
`‖X₁ - X₀ - τ A_{(k)} X̂₀ - B U₀‖_F² + ‖Y₀ - C X₀‖_F²` for noisy input-output HPDS
identification. -/
noncomputable def ioFrobeniusLoss {l n m d S : ℕ} (τ : ℝ)
    (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ)
    (Y₀ : Matrix (Fin l) (Fin S) ℝ) (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin l) (Fin n) ℝ) : ℝ :=
  frobeniusNormSq (X₁ - X₀ - τ • (lastModeMatricize 𝒜 * khatriRaoPow X₀ d) - B * U₀) +
    frobeniusNormSq (Y₀ - C * X₀)

/-- Definitional expansion of `ioFrobeniusLoss`. -/
theorem ioFrobeniusLoss_def {l n m d S : ℕ} (τ : ℝ)
    (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ)
    (Y₀ : Matrix (Fin l) (Fin S) ℝ) (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin l) (Fin n) ℝ) :
    ioFrobeniusLoss τ X₀ X₁ U₀ Y₀ 𝒜 B C =
      frobeniusNormSq (X₁ - X₀ - τ • (lastModeMatricize 𝒜 * khatriRaoPow X₀ d) - B * U₀) +
        frobeniusNormSq (Y₀ - C * X₀) := by
  rfl

/-- Closed-form Moore–Penrose least-squares unfolded drift matrix estimator for noisy input-output
data. -/
noncomputable def noisyLSDriftMat {n m d S : ℕ} (τ : ℝ)
    (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ) :
    Matrix (Fin n) (Fin (n ^ d)) ℝ :=
  τ⁻¹ • leftBlock (n ^ d) m ((X₁ - X₀) * (vertStack (khatriRaoPow X₀ d) U₀).pinv)

/-- Closed-form Moore–Penrose least-squares `(d + 1)`-th order drift tensor estimator for noisy
input-output data. -/
noncomputable def noisyLSDriftTensor {n m d S : ℕ} (τ : ℝ)
    (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ) :
    CubicOrderTensor (d + 1) n :=
  (lastModeMatricizeEquiv d n).symm (noisyLSDriftMat τ X₀ X₁ U₀)

/-- Closed-form Moore–Penrose least-squares control matrix estimator `B̂` for noisy input-output
data. -/
noncomputable def noisyLSInputMat {n m d S : ℕ} (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ)
    (U₀ : Matrix (Fin m) (Fin S) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  rightBlock (n ^ d) m ((X₁ - X₀) * (vertStack (khatriRaoPow X₀ d) U₀).pinv)

/-- Closed-form Moore–Penrose least-squares output matrix estimator `Ĉ = Y₀ * X₀⁺` for noisy
input-output data. -/
noncomputable def noisyLSOutputMat {l n S : ℕ} (X₀ : Matrix (Fin n) (Fin S) ℝ)
    (Y₀ : Matrix (Fin l) (Fin S) ℝ) : Matrix (Fin l) (Fin n) ℝ :=
  Y₀ * X₀.pinv

/-- The unconstrained Moore–Penrose estimator `noisyLSDriftTensor` is automatically almost
symmetric for any data `(X₀, X₁, U₀)`. -/
theorem isAlmostSymmetric_noisyLSDriftTensor {n m d S : ℕ} (τ : ℝ)
    (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ) :
    IsAlmostSymmetric (noisyLSDriftTensor (d := d) τ X₀ X₁ U₀) := by
  rw [noisyLSDriftTensor, isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff, isAlmostSymmMatrix_def]
  let M := vertStack (khatriRaoPow X₀ d) U₀
  let svd := Matrix.exists_unitary_reduced_svd M
  let U_M := svd.choose
  let V_M := svd.choose_spec.choose
  let σ_M := svd.choose_spec.choose_spec.choose
  have hSVD := svd.choose_spec.choose_spec.choose_spec.1
  have hpinv : M.pinv = V_M * (Matrix.diagonal σ_M).pinv * U_Mᵀ :=
    pinv_eq_of_isUnitaryReducedSVD hSVD
  intro σ idx i
  have hrow : U_M (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n (idx ∘ σ)))) =
      U_M (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n idx))) :=
    leftFactor_row_eq_of_row_eq hSVD fun j ↦ by
      simp only [M, vertStack_finSumFinEquiv_inl, khatriRaoPow_apply,
        kroneckerVecPow_cubicPsiEquiv]
      exact Equiv.prod_comp σ (fun p ↦ X₀ (idx p) j)
  have hcol : ∀ s, M.pinv s (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n (idx ∘ σ)))) =
      M.pinv s (finSumFinEquiv (Sum.inl (cubicPsiEquiv d n idx))) := fun s ↦ by
    simp only [hpinv, Matrix.mul_apply, Matrix.transpose_apply, congr_fun hrow]
  simp only [noisyLSDriftMat, Matrix.smul_apply, smul_eq_mul, leftBlock_apply, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hcol s]

/-- Global optimality (`τ ≠ 0`): `(noisyLSDriftTensor, noisyLSInputMat, noisyLSOutputMat)` minimizes
`ioFrobeniusLoss` over all `(𝒜, B, C)`. -/
theorem noisyLS_is_global_minimizer {l n m d S : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ)
    (Y₀ : Matrix (Fin l) (Fin S) ℝ) (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin l) (Fin n) ℝ) :
    ioFrobeniusLoss τ X₀ X₁ U₀ Y₀ (noisyLSDriftTensor (d := d) τ X₀ X₁ U₀)
        (noisyLSInputMat (d := d) X₀ X₁ U₀) (noisyLSOutputMat X₀ Y₀) ≤
      ioFrobeniusLoss τ X₀ X₁ U₀ Y₀ 𝒜 B C := by
  let M := vertStack (khatriRaoPow X₀ d) U₀
  have hloss_eq : ∀ (𝒜' : CubicOrderTensor (d + 1) n) (B' : Matrix (Fin n) (Fin m) ℝ),
      X₁ - X₀ - τ • (lastModeMatricize 𝒜' * khatriRaoPow X₀ d) - B' * U₀ =
        (X₁ - X₀) - horizStack (τ • lastModeMatricize 𝒜') B' * M := fun 𝒜' B' ↦ by
    rw [horizStack_mul_vertStack, Matrix.smul_mul, sub_sub]
  have hls_eq : horizStack (τ • lastModeMatricize (noisyLSDriftTensor (d := d) τ X₀ X₁ U₀))
      (noisyLSInputMat (d := d) X₀ X₁ U₀) = (X₁ - X₀) * M.pinv := by
    have hA : lastModeMatricize (noisyLSDriftTensor (d := d) τ X₀ X₁ U₀) =
        noisyLSDriftMat τ X₀ X₁ U₀ := by
      rw [noisyLSDriftTensor, ← lastModeMatricizeEquiv_apply, LinearEquiv.apply_symm_apply]
    rw [hA, noisyLSDriftMat, smul_smul, mul_inv_cancel₀ hτ, one_smul, noisyLSInputMat,
      horizStack_leftBlock_rightBlock]
  have h1 := frobenius_ls_pythagoras (X₁ - X₀) M (horizStack (τ • lastModeMatricize 𝒜) B)
  have h2 := frobenius_ls_pythagoras Y₀ X₀ C
  rw [ioFrobeniusLoss_def, ioFrobeniusLoss_def, hloss_eq, hloss_eq, hls_eq, h1, h2]
  dsimp only [noisyLSOutputMat]
  have hnn1 : 0 ≤ frobeniusNormSq
      (((X₁ - X₀) * M.pinv - horizStack (τ • lastModeMatricize 𝒜) B) * M) := by
    rw [frobeniusNormSq_def]; exact sq_nonneg _
  have hnn2 : 0 ≤ frobeniusNormSq ((Y₀ * X₀.pinv - C) * X₀) := by
    rw [frobeniusNormSq_def]; exact sq_nonneg _
  linarith

/-- Necessary and sufficient rank condition for `(noisyLSDriftTensor, noisyLSInputMat,
noisyLSOutputMat)` to be the unique almost-symmetric global minimizer of `ioFrobeniusLoss`
(`1 ≤ d`, `1 ≤ n`, `1 ≤ l`, `τ ≠ 0`): `X₀.rank = n` and
`(vertStack (khatriRaoPow X₀ d) U₀).rank = almostSymmColDim d n + m`. -/
theorem noisyLS_unique_minimizer_iff {l n m d S : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hl : 1 ≤ l)
    {τ : ℝ} (hτ : τ ≠ 0) (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ)
    (U₀ : Matrix (Fin m) (Fin S) ℝ) (Y₀ : Matrix (Fin l) (Fin S) ℝ) :
    (∀ (𝒜 : CubicOrderTensor (d + 1) n) (B : Matrix (Fin n) (Fin m) ℝ)
        (C : Matrix (Fin l) (Fin n) ℝ), IsAlmostSymmetric 𝒜 →
        ioFrobeniusLoss τ X₀ X₁ U₀ Y₀ 𝒜 B C =
          ioFrobeniusLoss τ X₀ X₁ U₀ Y₀ (noisyLSDriftTensor (d := d) τ X₀ X₁ U₀)
            (noisyLSInputMat (d := d) X₀ X₁ U₀) (noisyLSOutputMat X₀ Y₀) →
        𝒜 = noisyLSDriftTensor (d := d) τ X₀ X₁ U₀ ∧ B = noisyLSInputMat (d := d) X₀ X₁ U₀ ∧
          C = noisyLSOutputMat X₀ Y₀) ↔
      X₀.rank = n ∧ (vertStack (khatriRaoPow X₀ d) U₀).rank = almostSymmColDim d n + m := by
  let 𝒜ls := noisyLSDriftTensor (d := d) τ X₀ X₁ U₀
  let Bls := noisyLSInputMat (d := d) X₀ X₁ U₀
  let Cls := noisyLSOutputMat X₀ Y₀
  let M := vertStack (khatriRaoPow X₀ d) U₀
  have hls_eq : horizStack (τ • lastModeMatricize 𝒜ls) Bls = (X₁ - X₀) * M.pinv := by
    have hA : lastModeMatricize 𝒜ls = noisyLSDriftMat τ X₀ X₁ U₀ := by
      rw [← lastModeMatricizeEquiv_apply]; exact LinearEquiv.apply_symm_apply _ _
    rw [hA, noisyLSDriftMat, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    dsimp only [Bls, noisyLSInputMat]
    exact horizStack_leftBlock_rightBlock _
  have hloss_sub : ∀ (𝒜 : CubicOrderTensor (d + 1) n) (B : Matrix (Fin n) (Fin m) ℝ),
      X₁ - X₀ - τ • (lastModeMatricize 𝒜 * khatriRaoPow X₀ d) - B * U₀ =
        (X₁ - X₀) - horizStack (τ • lastModeMatricize 𝒜) B * M := fun 𝒜 B ↦ by
    rw [horizStack_mul_vertStack, Matrix.smul_mul, sub_sub]
  have hfrob_zero : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ), frobeniusNormSq A = 0 ↔ A = 0 :=
    fun A ↦ by rw [frobeniusNormSq_def, sq_eq_zero_iff, norm_eq_zero]
  have heq_iff : ∀ (𝒜 : CubicOrderTensor (d + 1) n) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin l) (Fin n) ℝ),
      ioFrobeniusLoss τ X₀ X₁ U₀ Y₀ 𝒜 B C = ioFrobeniusLoss τ X₀ X₁ U₀ Y₀ 𝒜ls Bls Cls ↔
      τ • (lastModeMatricize 𝒜 * khatriRaoPow X₀ d) + B * U₀ =
        τ • (lastModeMatricize 𝒜ls * khatriRaoPow X₀ d) + Bls * U₀ ∧ C * X₀ = Cls * X₀ := by
    intro 𝒜 B C
    have h1 := frobenius_ls_pythagoras (X₁ - X₀) M (horizStack (τ • lastModeMatricize 𝒜) B)
    have h2 := frobenius_ls_pythagoras Y₀ X₀ C
    have hnn1 : 0 ≤ frobeniusNormSq
        (((X₁ - X₀) * M.pinv - horizStack (τ • lastModeMatricize 𝒜) B) * M) := by
      rw [frobeniusNormSq_def]; exact sq_nonneg _
    have hnn2 : 0 ≤ frobeniusNormSq ((Y₀ * X₀.pinv - C) * X₀) := by
      rw [frobeniusNormSq_def]; exact sq_nonneg _
    rw [ioFrobeniusLoss_def, ioFrobeniusLoss_def, hloss_sub, hloss_sub, hls_eq, h1, h2]
    change (frobeniusNormSq (X₁ - X₀ - (X₁ - X₀) * M.pinv * M) +
          frobeniusNormSq (((X₁ - X₀) * M.pinv - horizStack (τ • lastModeMatricize 𝒜) B) * M)) +
          (frobeniusNormSq (Y₀ - Y₀ * X₀.pinv * X₀) + frobeniusNormSq ((Y₀ * X₀.pinv - C) * X₀)) =
        frobeniusNormSq (X₁ - X₀ - (X₁ - X₀) * M.pinv * M) +
          frobeniusNormSq (Y₀ - Cls * X₀) ↔ _
    have hCls_eq : Cls = Y₀ * X₀.pinv := rfl
    rw [hCls_eq]
    have hsum0 : (frobeniusNormSq (X₁ - X₀ - (X₁ - X₀) * M.pinv * M) +
          frobeniusNormSq (((X₁ - X₀) * M.pinv - horizStack (τ • lastModeMatricize 𝒜) B) * M)) +
          (frobeniusNormSq (Y₀ - Y₀ * X₀.pinv * X₀) + frobeniusNormSq ((Y₀ * X₀.pinv - C) * X₀)) =
        frobeniusNormSq (X₁ - X₀ - (X₁ - X₀) * M.pinv * M) +
          frobeniusNormSq (Y₀ - Y₀ * X₀.pinv * X₀) ↔
        frobeniusNormSq (((X₁ - X₀) * M.pinv - horizStack (τ • lastModeMatricize 𝒜) B) * M) = 0 ∧
          frobeniusNormSq ((Y₀ * X₀.pinv - C) * X₀) = 0 :=
      ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ by linarith⟩
    dsimp only [M]
    rw [hsum0, hfrob_zero, hfrob_zero,
      Matrix.sub_mul ((X₁ - X₀) * (vertStack (khatriRaoPow X₀ d) U₀).pinv)
        (horizStack (τ • lastModeMatricize 𝒜) B) (vertStack (khatriRaoPow X₀ d) U₀),
      Matrix.sub_mul (Y₀ * X₀.pinv) C X₀, sub_eq_zero, sub_eq_zero]
    change (((X₁ - X₀) * M.pinv) * vertStack (khatriRaoPow X₀ d) U₀ =
        horizStack (τ • lastModeMatricize 𝒜) B * vertStack (khatriRaoPow X₀ d) U₀ ∧
        (Y₀ * X₀.pinv) * X₀ = C * X₀) ↔ _
    rw [← hls_eq, horizStack_mul_vertStack, horizStack_mul_vertStack, Matrix.smul_mul,
      Matrix.smul_mul]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb.symm⟩, fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb.symm⟩⟩
  let Z_ls := τ • (lastModeMatricize 𝒜ls * khatriRaoPow X₀ d) + Bls * U₀
  let X₁_eff := Z_ls + X₀
  have hX₁_eff : X₁_eff - X₀ = Z_ls := by dsimp [X₁_eff]; abel
  have hAB_iff := prop_3_5_state_input_iff hd hn hτ
    (isAlmostSymmetric_noisyLSDriftTensor τ X₀ X₁ U₀) hX₁_eff
  have hC_iff :
      (∀ C : Matrix (Fin l) (Fin n) ℝ, C * X₀ = Cls * X₀ → C = Cls) ↔ X₀.rank = n := by
    refine ⟨fun huniq ↦ ?_, fun hrank C hCX ↦ ?_⟩
    · by_contra hne
      have hni : ¬ Function.Injective X₀.vecMul := fun hi ↦
        hne (((Matrix.rank_eq_card_iff_vecMul_injective X₀).mpr hi).trans (Fintype.card_fin n))
      have hker : ∃ w : Fin n → ℝ, w ≠ 0 ∧ w ᵥ* X₀ = 0 := by
        by_contra hall
        push Not at hall
        refine hni fun w₁ w₂ hw ↦ sub_eq_zero.mp ?_
        by_contra hs
        exact hall (w₁ - w₂) hs (by dsimp only at hw; rw [Matrix.sub_vecMul, hw, sub_self])
      obtain ⟨w, hw_ne, hw_ker⟩ := hker
      let ΔC : Matrix (Fin l) (Fin n) ℝ := Matrix.of fun i j ↦ if i = ⟨0, hl⟩ then w j else 0
      have hmul : (Cls + ΔC) * X₀ = Cls * X₀ := by
        rw [Matrix.add_mul]
        convert add_zero (Cls * X₀) using 2
        ext i t
        by_cases hi : i = ⟨0, hl⟩
        · subst hi
          simpa [Matrix.mul_apply, ΔC, Matrix.vecMul, dotProduct] using congr_fun hw_ker t
        · simp [Matrix.mul_apply, ΔC, hi]
      have hΔ0 : ΔC = 0 := add_eq_left.mp (huniq (Cls + ΔC) hmul)
      exact hw_ne (funext fun j ↦ by simpa [ΔC] using congr_fun (congr_fun hΔ0 ⟨0, hl⟩) j)
    · have hinj := (Matrix.rank_eq_card_iff_vecMul_injective X₀).mp
        (hrank.trans (Fintype.card_fin n).symm)
      ext i j
      refine congr_fun (hinj ?_) j
      ext t
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congr_fun (congr_fun hCX i) t
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hrX, hrM⟩ 𝒜 B C h𝒜 hloss ↦ ?_⟩
  · exact hC_iff.mp fun C hC ↦ (hall 𝒜ls Bls C
      (isAlmostSymmetric_noisyLSDriftTensor τ X₀ X₁ U₀)
      ((heq_iff 𝒜ls Bls C).mpr ⟨rfl, hC⟩)).2.2
  · refine hAB_iff.mp fun 𝒜 B h𝒜 hAB ↦ ?_
    have h := hall 𝒜 B Cls h𝒜 ((heq_iff 𝒜 B Cls).mpr ⟨(hX₁_eff ▸ hAB).symm, rfl⟩)
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨hAB, hC⟩ := (heq_iff 𝒜 B C).mp hloss
    have h1 := hAB_iff.mpr hrM 𝒜 B h𝒜 (hX₁_eff.symm ▸ hAB.symm)
    exact ⟨h1.1, h1.2, hC_iff.mpr hrX C hC⟩

/-- Definitional expansion of `noisyLSDriftTensor`. -/
theorem noisyLSDriftTensor_def {n m d S : ℕ} (τ : ℝ)
    (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ) (U₀ : Matrix (Fin m) (Fin S) ℝ) :
    noisyLSDriftTensor (d := d) τ X₀ X₁ U₀ =
      (lastModeMatricizeEquiv d n).symm (noisyLSDriftMat (d := d) τ X₀ X₁ U₀) := by
  rfl

/-- Direct extension of TTD and HTD decomposition procedures to the least-squares drift matrix
`noisyLSDriftMat τ X₀ X₁ U₀`, producing exact TTD and HTD representations of `noisyLSDriftTensor`
and its HPDS drift map. -/
theorem noisyLS_ttd_htd_extension {n m d S : ℕ} (τ : ℝ) (X₀ X₁ : Matrix (Fin n) (Fin S) ℝ)
    (U₀ : Matrix (Fin m) (Fin S) ℝ) (t : HTDTree (d + 1)) (ht : t.IsValid) :
    let 𝒜ls := noisyLSDriftTensor (d := d) τ X₀ X₁ U₀
    let E_ttd := exactTTDOfLastModeMat (noisyLSDriftMat (d := d) τ X₀ X₁ U₀)
    let E_htd := exactHTDOfAlmostSymm (noisyLSDriftMat (d := d) τ X₀ X₁ U₀)
      (noisyLSDriftTensor_def τ X₀ X₁ U₀ ▸
        isAlmostSymmetric_noisyLSDriftTensor (d := d) τ X₀ X₁ U₀) t ht
    have : NeZero (E_ttd.ranks 0) := ⟨by rw [E_ttd.rank_zero]; exact one_ne_zero⟩
    have : NeZero (E_ttd.ranks (Fin.last (d + 1))) := ⟨by rw [E_ttd.rank_last]; exact one_ne_zero⟩
    have : 0 < E_htd.ranks .here := by rw [E_htd.root_rank_one]; omega
    E_ttd.tt.eval = 𝒜ls ∧ (∀ x, ttdHpdsDrift E_ttd.tt x = hpdsDrift 𝒜ls x) ∧
      (∀ idx, E_htd.factors.basisMat (validTreeFlattenEquiv (fun _ ↦ n) E_htd.valid_tree idx)
        ⟨0, this⟩ = 𝒜ls idx) ∧
      ∀ x, htdHpdsDrift E_htd x = hpdsDrift 𝒜ls x := by
  intro 𝒜ls E_ttd E_htd _ _ _
  have h𝒜 : (lastModeMatricizeEquiv d n).symm (noisyLSDriftMat (d := d) τ X₀ X₁ U₀) = 𝒜ls := rfl
  exact ⟨E_ttd.eval_eq.trans h𝒜,
    fun x ↦ by rw [ttdHpdsDrift_eq_hpdsDrift, E_ttd.eval_eq.trans h𝒜],
    fun idx ↦ (E_htd.eval_eq idx).trans (congr_fun h𝒜 idx),
    fun x ↦ (htdHpdsDrift_eq_hpdsDrift E_htd x).trans (by rw [h𝒜])⟩

end NoisyLeastSquares

/-! ### 4. Intended-domain `n = 2, k = 4` (`d = 3`) benchmark -/

/-- Explicit 4th-order (`k = 4`, cubic polynomial degree `d = 3`, `ẋ₀ = x₀³`, `ẋ₁ = x₀³ + x₁³`)
cubical tensor on `Fin 2` that is almost symmetric on its first three modes yet not fully symmetric
across all four modes. -/
def sysidBenchCubicTensor : CubicOrderTensor 4 2 := fun j ↦
  if j (Fin.last 3) = 0 then
    if ∀ p : Fin 3, j p.castSucc = 0 then 1 else 0
  else
    if ∀ p q : Fin 3, j p.castSucc = j q.castSucc then 1 else 0

/-- Four-sample state matrix `X₀ ∈ ℝ^{2 × 4}` achieving full almost-symmetric Khatri–Rao rank
`(khatriRaoPow X₀ 3).rank = almostSymmColDim 3 2 = 4`. -/
def sysidBenchSampleMat : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, -1]]

/-- End-to-end intended-domain verification on `sysidBenchCubicTensor` (`n = 2`, `k = 4`, `d = 3`)
and `sysidBenchSampleMat`: certifies `IsAlmostSymmetric`, `¬ IsSymmetricTensor`,
`(khatriRaoPow X₀ 3).rank = almostSymmColDim 3 2 = 4`, unique autonomous HPDS identifiability, and
exact full-tensor, TTD, and balanced-tree HTD reconstruction. -/
theorem benchCubicHPDS_identifiable :
    let 𝒜₀ := sysidBenchCubicTensor
    let X₀ := sysidBenchSampleMat
    let X₁ := lastModeMatricize 𝒜₀ * khatriRaoPow X₀ 3
    let svd := Matrix.exists_unitary_reduced_svd (khatriRaoPow X₀ 3)
    let U₀ := svd.choose
    let V₀ := svd.choose_spec.choose
    let σ₀ := svd.choose_spec.choose_spec.choose
    have hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ 3) U₀ σ₀ V₀ :=
      svd.choose_spec.choose_spec.choose_spec.1
    let t4 : HTDTree 4 := .branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 2) (.leaf 3))
    have ht4 : t4.IsValid := ⟨by decide, fun p ↦ by fin_cases p <;> decide⟩
    let E_ttd := alg1ReconstructTTD X₁ U₀ σ₀ V₀
    let E_htd := alg2ReconstructHTD X₁ U₀ σ₀ V₀ hSVD t4 ht4
    have : NeZero (E_ttd.ranks 0) := ⟨by rw [E_ttd.rank_zero]; exact one_ne_zero⟩
    have : NeZero (E_ttd.ranks (Fin.last 4)) := ⟨by rw [E_ttd.rank_last]; exact one_ne_zero⟩
    IsAlmostSymmetric 𝒜₀ ∧ ¬ IsSymmetricTensor 𝒜₀ ∧
      almostSymmColDim 3 2 = 4 ∧
      (khatriRaoPow X₀ 3).rank = almostSymmColDim 3 2 ∧
      (∀ 𝒜 : CubicOrderTensor 4 2,
        IsAlmostSymmetric 𝒜 → lastModeMatricize 𝒜 * khatriRaoPow X₀ 3 = X₁ → 𝒜 = 𝒜₀) ∧
      (lastModeMatricizeEquiv 3 2).symm (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ) = 𝒜₀ ∧
      E_ttd.tt.eval = 𝒜₀ ∧
      (∀ x : Fin 2 → ℝ, ttdHpdsDrift E_ttd.tt x = hpdsDrift 𝒜₀ x) ∧
      (∀ x : Fin 2 → ℝ, htdHpdsDrift E_htd x = hpdsDrift 𝒜₀ x) := by
  intro 𝒜₀ X₀ X₁ svd U₀ V₀ σ₀ hSVD t4 ht4 E_ttd E_htd _ _
  have halm : IsAlmostSymmetric 𝒜₀ := by
    rw [isAlmostSymmetric_def]
    intro σ idx i
    have h0 : (∀ p : Fin 3, idx (σ p) = 0) ↔ ∀ p : Fin 3, idx p = 0 :=
      ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩
    have heq : (∀ p q : Fin 3, idx (σ p) = idx (σ q)) ↔ ∀ p q : Fin 3, idx p = idx q :=
      ⟨fun h p q ↦ by simpa using h (σ.symm p) (σ.symm q), fun h p q ↦ h (σ p) (σ q)⟩
    simp only [𝒜₀, sysidBenchCubicTensor, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply,
      h0, heq]
  have hnsym : ¬ IsSymmetricTensor 𝒜₀ := fun hsym ↦ by
    rw [isSymmetricTensor_def] at hsym
    have h := hsym (Equiv.swap 0 (Fin.last 3)) ![0, 0, 0, 1]
    let w : Fin 4 → Fin 2 := ![0, 0, 0, 1] ∘ ⇑(Equiv.swap (0 : Fin 4) (Fin.last 3))
    have hL : sysidBenchCubicTensor w = 0 := by
      have hw3 : w (Fin.last 3) = 0 := by decide
      have hw0 : ¬ ∀ p : Fin 3, w p.castSucc = 0 := by decide
      dsimp only [sysidBenchCubicTensor]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hw3 hc,
        ite_eq_right_iff.mpr fun hall ↦ absurd hall hw0]
    have hR : sysidBenchCubicTensor ![0, 0, 0, 1] = 1 := by
      have hv3 : (![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.last 3) ≠ 0 := by decide
      have hveq : ∀ p q : Fin 3,
          (![0, 0, 0, 1] : Fin 4 → Fin 2) p.castSucc =
            (![0, 0, 0, 1] : Fin 4 → Fin 2) q.castSucc := by decide
      dsimp only [sysidBenchCubicTensor]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hv3,
        ite_eq_left_iff.mpr fun hc ↦ absurd hveq hc]
    change sysidBenchCubicTensor w = sysidBenchCubicTensor ![0, 0, 0, 1] at h
    linarith
  have hdim32 : almostSymmColDim 3 2 = 4 := by
    rw [almostSymmColDim_eq_choose (by decide)]
    decide
  have hrank : (khatriRaoPow X₀ 3).rank = almostSymmColDim 3 2 := by
    refine le_antisymm (rank_khatriRaoPow_le_almostSymmColDim X₀ (by decide)) ?_
    rw [hdim32]
    let u₀ := cubicPsiEquiv 3 2 ![0, 0, 0]
    let u₁ := cubicPsiEquiv 3 2 ![1, 0, 0]
    let u₂ := cubicPsiEquiv 3 2 ![1, 1, 0]
    let u₃ := cubicPsiEquiv 3 2 ![1, 1, 1]
    let sub4 := (khatriRaoPow X₀ 3).submatrix ![u₀, u₁, u₂, u₃] id
    have heval : ∀ (idx : Fin 3 → Fin 2) (t : Fin 4),
        khatriRaoPow X₀ 3 (cubicPsiEquiv 3 2 idx) t =
          X₀ (idx 0) t * X₀ (idx 1) t * X₀ (idx 2) t := fun idx t ↦ by
      rw [khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv, Fin.prod_univ_three]
    have hsub4 : sub4 =
        Matrix.of ![![1, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, 1, -1]] := by
      ext a t
      fin_cases a
      · change khatriRaoPow X₀ 3 (cubicPsiEquiv 3 2 ![0, 0, 0]) t = _
        rw [heval]; fin_cases t <;> simp [X₀, sysidBenchSampleMat]
      · change khatriRaoPow X₀ 3 (cubicPsiEquiv 3 2 ![1, 0, 0]) t = _
        rw [heval]; fin_cases t <;> simp [X₀, sysidBenchSampleMat]
      · change khatriRaoPow X₀ 3 (cubicPsiEquiv 3 2 ![1, 1, 0]) t = _
        rw [heval]; fin_cases t <;> simp [X₀, sysidBenchSampleMat]
      · change khatriRaoPow X₀ 3 (cubicPsiEquiv 3 2 ![1, 1, 1]) t = _
        rw [heval]; fin_cases t <;> simp [X₀, sysidBenchSampleMat]
    have hinj : Function.Injective sub4.mulVec := by
      intro v₁ v₂ hv
      let w := v₁ - v₂
      have hw : sub4 *ᵥ w = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
      have h0 : w 0 + w 2 + w 3 = 0 := by
        simpa [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hw 0
      have h1 : w 2 - w 3 = 0 := by
        have h1' := congr_fun hw 1
        simp [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1'
        linarith
      have h2 : w 2 + w 3 = 0 := by
        simpa [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hw 2
      have h3 : w 1 + w 2 - w 3 = 0 := by
        have h3' := congr_fun hw 3
        simp [hsub4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h3'
        linarith
      have hw2 : w 2 = 0 := by linarith
      have hw3 : w 3 = 0 := by linarith
      have hw0 : w 0 = 0 := by linarith
      have hw1 : w 1 = 0 := by linarith
      refine sub_eq_zero.mp (funext fun j ↦ ?_)
      fin_cases j
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
    have hrank4 : sub4.rank = 4 :=
      ((Matrix.rank_eq_card_iff_mulVec_injective sub4).mpr hinj).trans (Fintype.card_fin 4)
    have hle : sub4.rank ≤ (khatriRaoPow X₀ 3).rank :=
      Matrix.rank_submatrix_le (khatriRaoPow X₀ 3) ![u₀, u₁, u₂, u₃] id
    rw [hrank4] at hle
    exact hle
  have hd3 : 1 ≤ 3 := by decide
  have huniq := (prop_3_1_ausysid hd3 halm
    (rfl : X₁ = lastModeMatricize 𝒜₀ * khatriRaoPow X₀ 3)).mpr hrank
  have hrec := (prop_3_2_auconstruct hd3 halm rfl hrank hSVD).2.2.2
  have httd := alg1_ttd_exact_reconstruction hd3 halm rfl hrank hSVD
  have hhtd := (alg2_htd_exact_reconstruction hd3 halm rfl hrank hSVD t4 ht4).2
  exact ⟨halm, hnsym, hdim32, hrank, huniq, hrec, httd.1, httd.2, hhtd⟩

end Papers.arxiv_2503_17774

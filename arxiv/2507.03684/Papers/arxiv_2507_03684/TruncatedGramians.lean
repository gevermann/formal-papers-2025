module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heike Faßbender, Serkan Gugercin, and Till Peters, "Bilinear quadratic output systems and
balanced truncation", arXiv:2507.03684 (v1), https://arxiv.org/abs/2507.03684. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_03684.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Truncated Gramians, Padhi Decomposition, Loewner Bounds, and Input Rescaling

Formalization of Section 5 (Approximation and truncation of Gramians), Remark 6.2 (Loewner
comparisons of full and truncated Gramians), the Padhi decomposition identities from Section 3.2,
input rescaling in Section 7, and the heat-equation quadratic-output inequality from Section 7.2 of
Heike Faßbender, Serkan Gugercin, and Till Peters, *Bilinear quadratic output systems and balanced
truncation* (`arXiv:2507.03684v1`).

## Main declarations

- **Truncated reachability Gramian**:
  `Papers.arxiv_2507_03684.truncReachGramian`,
  `Papers.arxiv_2507_03684.truncReachGramian_eq_reachPartialSum`,
  `Papers.arxiv_2507_03684.truncReachGramian_lyapunov`,
  `Papers.arxiv_2507_03684.eq_truncReachGramian_of_lyapunov`,
  `Papers.arxiv_2507_03684.truncReachRHSFactor`,
  `Papers.arxiv_2507_03684.truncReachRHSFactor_mul_transpose`,
  `Papers.arxiv_2507_03684.exists_factor_reachTerm_one`,
  `Papers.arxiv_2507_03684.posSemidef_reachTerm`,
  `Papers.arxiv_2507_03684.posSemidef_truncReachGramian`,
  `Papers.arxiv_2507_03684.posSemidef_truncReachGramian_sub_one`.
- **Truncated standard observability Gramian**:
  `Papers.arxiv_2507_03684.obsStdTwoSum`, `Papers.arxiv_2507_03684.truncObsStdGramian`,
  `Papers.arxiv_2507_03684.obsStdTwoSum_lyapunov`,
  `Papers.arxiv_2507_03684.truncObsStdGramian_lyapunov`,
  `Papers.arxiv_2507_03684.truncObsStdGramian_lyapunov_of_isSymmOutput`,
  `Papers.arxiv_2507_03684.eq_truncObsStdGramian_of_lyapunov`,
  `Papers.arxiv_2507_03684.posSemidef_obsStdTerm`,
  `Papers.arxiv_2507_03684.posSemidef_truncObsStdGramian`.
- **Bilinear & Padhi Gramians, antidiagonal decomposition, and `\label{alg3}`**:
  `Papers.arxiv_2507_03684.integrableOn_barQB_outer`,
  `Papers.arxiv_2507_03684.integrableOn_barQPair_outer`,
  `Papers.arxiv_2507_03684.obsBilinearTerm_one_lyapunov`,
  `Papers.arxiv_2507_03684.obsBilinearTerm_succ_lyapunov`,
  `Papers.arxiv_2507_03684.obsPadhiPairTerm_one_lyapunov`,
  `Papers.arxiv_2507_03684.obsPadhiPairTerm_succ_lyapunov`,
  `Papers.arxiv_2507_03684.obsStdTerm_one_eq_obsBilinearTerm_one`,
  `Papers.arxiv_2507_03684.obsStdTerm_eq_obsBilinearTerm_add_sum_obsPadhiPairTerm`,
  `Papers.arxiv_2507_03684.hatObsPadhiGramian`, `Papers.arxiv_2507_03684.truncObsPadhiGramian`,
  `Papers.arxiv_2507_03684.hatObsPadhiGramian_lyapunov`,
  `Papers.arxiv_2507_03684.truncObsPadhiGramian_lyapunov`,
  `Papers.arxiv_2507_03684.eq_truncObsPadhiGramian_of_lyapunov`,
  `Papers.arxiv_2507_03684.posSemidef_obsBilinearTerm`,
  `Papers.arxiv_2507_03684.posSemidef_obsPadhiPairTerm`,
  `Papers.arxiv_2507_03684.posSemidef_truncObsPadhiGramian`.
- **Truncated alternative observability Gramian & Loewner bounds**:
  `Papers.arxiv_2507_03684.truncObsAltGramian`,
  `Papers.arxiv_2507_03684.truncObsAltGramian_lyapunov`,
  `Papers.arxiv_2507_03684.truncObsAltGramian_eq_hatObsPadhiGramian`,
  `Papers.arxiv_2507_03684.posSemidef_obsAltTerm`,
  `Papers.arxiv_2507_03684.posSemidef_truncObsAltGramian`,
  `Papers.arxiv_2507_03684.posSemidef_obsStdTerm_sub_obsAltTerm`,
  `Papers.arxiv_2507_03684.posSemidef_obsStdGramian_sub_obsAltGramian`,
  `Papers.arxiv_2507_03684.posSemidef_truncObsStdGramian_sub_truncObsAltGramian`,
  `Papers.arxiv_2507_03684.posSemidef_truncObsPadhiGramian_sub_truncObsAltGramian`.
- **Input rescaling and quadratic-output comparison**:
  `Papers.arxiv_2507_03684.System.rescaleInput`,
  `Papers.arxiv_2507_03684.System.stateRHS_rescaleInput`,
  `Papers.arxiv_2507_03684.reachGramian_rescaleInput_lyapunov`,
  `Papers.arxiv_2507_03684.obsStdGramian_rescaleInput_lyapunov`,
  `Papers.arxiv_2507_03684.obsAltGramian_rescaleInput_lyapunov`,
  `Papers.arxiv_2507_03684.heatQuadraticOutput_le`.

## Source correspondence

Corresponds to `bqo_bt.tex` (`arXiv:2507.03684v1`):
- Lines 504–547: single-step
  Lyapunov equations for `Q^B_i` and `Q_{i,j}` and the antidiagonal identity
  `Q^S_i = Q^B_i + ∑_{l=1}^{i-1} Q_{l, i-l}`.
- Lines 862–937 (`\label{sec:6}`,
  `\label{alg1}`–`\label{alg4}`, Algorithms 5.1–5.4): truncated Gramians `P_T`, `Q^S_T`, `Q^P_T`,
  `Q^A_T`, Cholesky RHS factorization, and `Q^A_T = \hat{Q}^P`.
- Lines 1038–1044 (`\label{rem:hsv}`, Remark 6.2): Loewner orderings `Q^S ≥ Q^A`, `Q^S_T ≥ Q^A_T`,
  `Q^P_T ≥ Q^A_T`.
- Lines 1065–1083: input rescaling `u ↦ γ⁻¹ u` and adapted Lyapunov equations.
- Line 1188: quadratic output comparison `xᵀ (k⁻⁴ 𝟏_{k²}) x ≤ xᵀ (k⁻² I_{k²}) x`.

## Formalization Notes

- Line 1079 of `bqo_bt.tex` (`arXiv:2507.03684v1`) prints
  `Aᵀ \tilde{Q}^A + \tilde{Q}^A + ∑_{j=1}^p M_j \tilde{P} M_j + Cᵀ C = 0`, omitting the right
  factor `A` on the second term `\tilde{Q}^A A`; `obsAltGramian_rescaleInput_lyapunov` proves the
  repaired equation with `\tilde{Q}^A * A`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Kronecker Matrix

namespace Papers.arxiv_2507_03684

/-! ### 1. Positive Semidefiniteness Helpers for Matrix Integrals and Series -/

section PosSemidefHelpers

private lemma posSemidef_of_isSymm_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hS : A.IsSymm) (hQ : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ by simpa [star_trivial] using hQ x
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq

private lemma posSemidef_sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_mul_transpose {n c : Type*} [Finite n] [Fintype c] (X : Matrix n c ℝ) :
    (X * Xᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose X

private lemma posSemidef_cong_transpose {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (G : Matrix n n ℝ) : (G * A * Gᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same G

private lemma posSemidef_transpose_cong {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (G : Matrix n n ℝ) : (Gᵀ * A * G).PosSemidef := by
  simpa only [Matrix.transpose_transpose] using posSemidef_cong_transpose hA Gᵀ

open scoped Matrix.Norms.L2Operator in
private lemma posSemidef_integral {n β : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace β]
    {μ : Measure β} {F : β → Matrix n n ℝ} (hF : Integrable F μ)
    (hpsd : ∀ x, (F x).PosSemidef) : (∫ x, F x ∂μ).PosSemidef := by
  let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c X ↦ by rw [Matrix.transpose_smul, RingHom.id_apply]
      cont := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp (continuous_apply j) }
  have hSymm : (∫ x, F x ∂μ).IsSymm := by
    change trCLM (∫ x, F x ∂μ) = ∫ x, F x ∂μ
    rw [← trCLM.integral_comp_comm hF]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change (F x)ᵀ = F x
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hpsd x).isHermitian.eq)
  refine posSemidef_of_isSymm_nonneg hSymm fun v ↦ ?_
  let qCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ v ⬝ᵥ (X *ᵥ v)
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c X ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]
      cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
  change 0 ≤ qCLM (∫ x, F x ∂μ)
  rw [← qCLM.integral_comp_comm hF]
  exact integral_nonneg fun x ↦ by
    simpa [qCLM, star_trivial] using (hpsd x).dotProduct_mulVec_nonneg v

private lemma posSemidef_tsum {n : Type*} {f : ℕ → Matrix n n ℝ} (hf : Summable f)
    (hpsd : ∀ i, (f i).PosSemidef) : (∑' i : ℕ, f i).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto hf.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N ↦ posSemidef_sum (Finset.range N) f fun i _ ↦ hpsd i)

open scoped Matrix.Norms.L2Operator in
private lemma posSemidef_hurwitz_lyapunov {n : Type*} [Fintype n] [DecidableEq n]
    {M Q X : Matrix n n ℝ} (hM : M.IsHurwitzStable) (hQ : Q.PosSemidef)
    (hX : M * X + X * Mᵀ + Q = 0) : X.PosSemidef := by
  let I := ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • Mᵀ)
  have hXI : X = I := hM.eq_of_mul_add_mul_transpose_eq <|
    (eq_neg_of_add_eq_zero_left hX).trans
      (eq_neg_of_add_eq_zero_left (hurwitz_lyapunov_integral_eq hM Q)).symm
  rw [hXI]
  refine posSemidef_integral (hM.integrableOn_exp_smul_mul_exp_smul_transpose Q) fun t ↦ ?_
  have hT : NormedSpace.exp (t • Mᵀ) = (NormedSpace.exp (t • M))ᵀ := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [hT]; exact posSemidef_cong_transpose hQ (NormedSpace.exp (t • M))

private lemma posSemidef_hurwitz_lyapunov_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A Q X : Matrix n n ℝ} (hA : A.IsHurwitzStable) (hQ : Q.PosSemidef)
    (hX : Aᵀ * X + X * A + Q = 0) : X.PosSemidef :=
  posSemidef_hurwitz_lyapunov hA.transpose hQ (by simpa only [Matrix.transpose_transpose] using hX)

private lemma eq_of_hurwitz_lyapunov_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A X₁ X₂ Q : Matrix n n ℝ} (hA : A.IsHurwitzStable) (h₁ : Aᵀ * X₁ + X₁ * A + Q = 0)
    (h₂ : Aᵀ * X₂ + X₂ * A + Q = 0) : X₁ = X₂ :=
  hA.transpose.eq_of_mul_add_mul_transpose_eq <| by
    simpa only [Matrix.transpose_transpose] using
      (eq_neg_of_add_eq_zero_left h₁).trans (eq_neg_of_add_eq_zero_left h₂).symm

private lemma sum_M_symm_eq {n m p : Type*} [Fintype n] [Fintype p] {sys : System n m p}
    (hSymm : sys.IsSymmOutput) (P : Matrix n n ℝ) :
    (∑ j : p, sys.M j * P * (sys.M j)ᵀ) = ∑ j : p, sys.M j * P * sys.M j :=
  Finset.sum_congr rfl fun j _ ↦ by rw [(hSymm j).eq]

end PosSemidefHelpers

/-! ### 2. Truncated Reachability Gramian (Eqs. (5.1)–(5.2) and Algorithm 1) -/

section TruncatedReachability

universe u v

variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Truncated reachability Gramian `P_T = P₁ + P₂`. -/
def truncReachGramian (sys : System n m p) : Matrix n n ℝ :=
  reachTerm sys 1 + reachTerm sys 2

/-- `P_T` agrees with the two-term partial sum `reachPartialSum sys 2`. -/
theorem truncReachGramian_eq_reachPartialSum (sys : System n m p) :
    truncReachGramian sys = reachPartialSum sys 2 := by
  change reachTerm sys 1 + reachTerm sys 2 = ∑ i ∈ Finset.Icc 1 2, reachTerm sys i
  simp [Finset.sum_Icc_succ_top]

/-- Every reachability Gramian term `P_i` is symmetric positive semidefinite when `A` is Hurwitz
stable. -/
theorem posSemidef_reachTerm {sys : System n m p} (hA : sys.A.IsHurwitzStable) (i : ℕ) :
    (reachTerm sys i).PosSemidef := by
  cases i with
  | zero => exact Matrix.PosSemidef.zero
  | succ k =>
      exact posSemidef_integral (integrableOn_barP_outer hA k) fun t ↦
        posSemidef_mul_transpose (barP sys k t)

/-- The truncated reachability Gramian `P_T` is symmetric positive semidefinite. -/
theorem posSemidef_truncReachGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    (truncReachGramian sys).PosSemidef :=
  (posSemidef_reachTerm hA 1).add (posSemidef_reachTerm hA 2)

/-- Loewner dominance `P_T ≥ P₁`, i.e. `P_T - P₁` is positive semidefinite. -/
theorem posSemidef_truncReachGramian_sub_one {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    (truncReachGramian sys - reachTerm sys 1).PosSemidef := by
  simpa only [truncReachGramian, add_sub_cancel_left] using posSemidef_reachTerm hA 2

/-- Under Hurwitz stability of `sys.A`, the truncated reachability Gramian `P_T` solves
`A P_T + P_T Aᵀ + ∑ k, N_k P₁ N_kᵀ + B Bᵀ = 0`. -/
theorem truncReachGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.A * truncReachGramian sys + truncReachGramian sys * sys.Aᵀ +
      (∑ k : m, sys.N k * reachTerm sys 1 * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0 := by
  rw [truncReachGramian_eq_reachPartialSum]
  have h1 : reachPartialSum sys 1 = reachTerm sys 1 := by
    change ∑ i ∈ Finset.Icc 1 1, reachTerm sys i = reachTerm sys 1; simp
  have h := reachPartialSum_lyapunov hA (ℓ := 2) le_rfl
  rwa [show 2 - 1 = 1 from rfl, h1] at h

/-- Uniqueness of the truncated reachability Gramian `P_T` as a solution of its standard Lyapunov
equation when `sys.A` is Hurwitz stable. -/
theorem eq_truncReachGramian_of_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    {X : Matrix n n ℝ}
    (hX : sys.A * X + X * sys.Aᵀ +
      (∑ k : m, sys.N k * reachTerm sys 1 * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0) :
    X = truncReachGramian sys :=
  hA.eq_of_mul_add_mul_transpose_eq <|
    (eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hX)).trans
      (eq_neg_of_add_eq_zero_left (by
        simpa only [add_assoc] using truncReachGramian_lyapunov hA)).symm

/-- Right-hand side block factor `\breve{B} = [N₁ L₁, ..., N_m L₁, B]` for the truncated
reachability Lyapunov equation. -/
def truncReachRHSFactor {c : Type*} (sys : System n m p) (L₁ : Matrix n c ℝ) :
    Matrix n ((m × c) ⊕ m) ℝ :=
  Matrix.fromCols (blockRow fun k ↦ sys.N k * L₁) sys.B

/-- **Square-root / Cholesky RHS factorization**: whenever `P₁ = L₁ L₁ᵀ`,
`\breve{B} \breve{B}ᵀ = ∑ k, N_k P₁ N_kᵀ + B Bᵀ`. -/
theorem truncReachRHSFactor_mul_transpose {c : Type*} [Fintype c] (sys : System n m p)
    {L₁ : Matrix n c ℝ} (hL₁ : reachTerm sys 1 = L₁ * L₁ᵀ) :
    truncReachRHSFactor sys L₁ * (truncReachRHSFactor sys L₁)ᵀ =
      (∑ k : m, sys.N k * reachTerm sys 1 * (sys.N k)ᵀ) + sys.B * sys.Bᵀ := by
  classical
  rw [truncReachRHSFactor, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  congr 1
  have h1 : (1 : Matrix (m × c) (m × c) ℝ) = (1 : Matrix m m ℝ) ⊗ₖ (1 : Matrix c c ℝ) :=
    Matrix.one_kronecker_one.symm
  have hrow := blockRow_mul_one_kronecker_mul_blockRow_transpose
    (fun k ↦ sys.N k * L₁) (1 : Matrix c c ℝ)
  rw [← h1, Matrix.mul_one] at hrow
  rw [hrow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hL₁, Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Existence of a symmetric positive semidefinite factor `L₁` with `P₁ = L₁ L₁ᵀ` under Hurwitz
stability of `A`. -/
theorem exists_factor_reachTerm_one {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    ∃ L₁ : Matrix n n ℝ, L₁.PosSemidef ∧ reachTerm sys 1 = L₁ * L₁ᵀ := by
  open scoped MatrixOrder in
  have hP1 : (0 : Matrix n n ℝ) ≤ reachTerm sys 1 :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_reachTerm hA 1)
  have hsqrt : (CFC.sqrt (reachTerm sys 1)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (reachTerm sys 1))
  refine ⟨CFC.sqrt (reachTerm sys 1), hsqrt, ?_⟩
  have hsym : (CFC.sqrt (reachTerm sys 1))ᵀ = CFC.sqrt (reachTerm sys 1) := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hsqrt.isHermitian.eq
  rw [hsym, CFC.sqrt_mul_sqrt_self (reachTerm sys 1) hP1]

end TruncatedReachability

/-! ### 3. Truncated Standard Observability Gramian -/

section TruncatedObsStd

universe u v

variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- Two-term standard observability partial sum `\hat{Q}^S = Q^S₁ + Q^S₂`. -/
def obsStdTwoSum (sys : System n m p) : Matrix n n ℝ :=
  obsStdTerm sys 1 + obsStdTerm sys 2

/-- Truncated standard observability Gramian `Q^S_T = Q^S₁ + Q^S₂ + Q^S₃`. -/
def truncObsStdGramian (sys : System n m p) : Matrix n n ℝ :=
  obsStdTerm sys 1 + obsStdTerm sys 2 + obsStdTerm sys 3

/-- `\hat{Q}^S` equals `obsStdPartialSum sys 2`. -/
theorem obsStdTwoSum_eq_obsStdPartialSum (sys : System n m p) :
    obsStdTwoSum sys = obsStdPartialSum sys 2 := by
  change obsStdTerm sys 1 + obsStdTerm sys 2 = ∑ i ∈ Finset.Icc 1 2, obsStdTerm sys i
  simp [Finset.sum_Icc_succ_top]

/-- `Q^S_T` equals `obsStdPartialSum sys 3`. -/
theorem truncObsStdGramian_eq_obsStdPartialSum (sys : System n m p) :
    truncObsStdGramian sys = obsStdPartialSum sys 3 := by
  change obsStdTerm sys 1 + obsStdTerm sys 2 + obsStdTerm sys 3 =
    ∑ i ∈ Finset.Icc 1 3, obsStdTerm sys i
  simp [Finset.sum_Icc_succ_top, add_assoc]

/-- Every standard observability Gramian term `Q^S_i` is symmetric positive semidefinite. -/
theorem posSemidef_obsStdTerm {sys : System n m p} (hA : sys.A.IsHurwitzStable) (i : ℕ) :
    (obsStdTerm sys i).PosSemidef := by
  cases i with
  | zero => exact Matrix.PosSemidef.zero
  | succ k =>
      exact posSemidef_integral (integrableOn_barQS_outer hA k) fun t ↦
        posSemidef_mul_transpose (barQS sys k t)

/-- The truncated standard observability Gramian `Q^S_T` is symmetric positive semidefinite. -/
theorem posSemidef_truncObsStdGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    (truncObsStdGramian sys).PosSemidef :=
  ((posSemidef_obsStdTerm hA 1).add (posSemidef_obsStdTerm hA 2)).add (posSemidef_obsStdTerm hA 3)

/-- Under Hurwitz stability of `sys.A`, `\hat{Q}^S = Q^S₁ + Q^S₂` solves
`Aᵀ \hat{Q}^S + \hat{Q}^S A + ∑ k, N_kᵀ Q^S₁ N_k + ∑ j, M_j P₁ M_jᵀ + Cᵀ C = 0`. -/
theorem obsStdTwoSum_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * obsStdTwoSum sys + obsStdTwoSum sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdTerm sys 1 * sys.N k) +
      (∑ j : p, sys.M j * reachTerm sys 1 * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  rw [obsStdTwoSum_eq_obsStdPartialSum]
  have hQ1 : obsStdPartialSum sys 1 = obsStdTerm sys 1 := by
    change ∑ i ∈ Finset.Icc 1 1, obsStdTerm sys i = obsStdTerm sys 1; simp
  have hP1 : reachPartialSum sys 1 = reachTerm sys 1 := by
    change ∑ i ∈ Finset.Icc 1 1, reachTerm sys i = reachTerm sys 1; simp
  have h := obsStdPartialSum_lyapunov hA (ℓ := 2) le_rfl
  rwa [show 2 - 1 = 1 from rfl, hQ1, hP1] at h

/-- Symmetric-output form of `obsStdTwoSum_lyapunov` under `sys.IsSymmOutput`. -/
theorem obsStdTwoSum_lyapunov_of_isSymmOutput {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) :
    sys.Aᵀ * obsStdTwoSum sys + obsStdTwoSum sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdTerm sys 1 * sys.N k) +
      (∑ j : p, sys.M j * reachTerm sys 1 * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm_eq hSymm]; exact obsStdTwoSum_lyapunov hA

/-- Under Hurwitz stability of `sys.A`, `Q^S_T = Q^S₁ + Q^S₂ + Q^S₃` solves
`Aᵀ Q^S_T + Q^S_T A + ∑ k, N_kᵀ \hat{Q}^S N_k + ∑ j, M_j P_T M_jᵀ + Cᵀ C = 0`. -/
theorem truncObsStdGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * truncObsStdGramian sys + truncObsStdGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdTwoSum sys * sys.N k) +
      (∑ j : p, sys.M j * truncReachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  rw [truncObsStdGramian_eq_obsStdPartialSum, obsStdTwoSum_eq_obsStdPartialSum,
    truncReachGramian_eq_reachPartialSum]
  exact obsStdPartialSum_lyapunov hA (ℓ := 3) (by omega)

/-- Symmetric-output form of `truncObsStdGramian_lyapunov` under `sys.IsSymmOutput`. -/
theorem truncObsStdGramian_lyapunov_of_isSymmOutput {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) :
    sys.Aᵀ * truncObsStdGramian sys + truncObsStdGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdTwoSum sys * sys.N k) +
      (∑ j : p, sys.M j * truncReachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm_eq hSymm]; exact truncObsStdGramian_lyapunov hA

/-- Uniqueness of the truncated standard observability Gramian `Q^S_T` as a solution of its
standard Lyapunov equation when `sys.A` is Hurwitz stable. -/
theorem eq_truncObsStdGramian_of_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    {X : Matrix n n ℝ}
    (hX : sys.Aᵀ * X + X * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdTwoSum sys * sys.N k) +
      (∑ j : p, sys.M j * truncReachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0) :
    X = truncObsStdGramian sys :=
  eq_of_hurwitz_lyapunov_transpose hA (by simpa only [add_assoc] using hX)
    (by simpa only [add_assoc] using truncObsStdGramian_lyapunov hA)

end TruncatedObsStd

/-! ### 4. Bilinear & Padhi Terms, Antidiagonal Decomposition, and Truncated Padhi Gramian -/

section PadhiAndAlgorithm3

universe u v

variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n]

section OrthantProdHelpers

open scoped Matrix.Norms.L2Operator

omit [DecidableEq n] in
private def congOneCLM {q : Type*} [Fintype q] (G : q → Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := ∑ k : q, G k * X * (G k)ᵀ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
  cont := continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_const (y := G k)).mul continuous_id).mul (continuous_const (y := (G k)ᵀ))

omit [DecidableEq n] in
private def conjCLM (L R : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := L * X * R
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := ((continuous_const (y := L)).mul continuous_id).mul (continuous_const (y := R))

private lemma integrableOn_congOne {q β : Type*} [Fintype q] [MeasurableSpace β] {ν : Measure β}
    {S : Set β} (G : q → Matrix n n ℝ) {F : β → Matrix n n ℝ} (hF : IntegrableOn F S ν) :
    IntegrableOn (fun s ↦ ∑ k : q, G k * F s * (G k)ᵀ) S ν := by
  convert (congOneCLM G).integrableOn_comp hF using 2; rfl

private lemma integral_congOne {q β : Type*} [Fintype q] [MeasurableSpace β] {ν : Measure β}
    {S : Set β} (G : q → Matrix n n ℝ) {F : β → Matrix n n ℝ} (hF : IntegrableOn F S ν) :
    (∫ s in S, ∑ k : q, G k * F s * (G k)ᵀ ∂ν) = ∑ k : q, G k * (∫ s in S, F s ∂ν) * (G k)ᵀ :=
  (congOneCLM G).integral_comp_comm hF

private lemma continuous_exp_smul_mat (M : Matrix n n ℝ) :
    Continuous fun r : ℝ ↦ NormedSpace.exp (r • M) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma integrableOn_exp_conj_prod_aux {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    {Q : β → Matrix n n ℝ} {S : Set β} (hQ : IntegrableOn Q S ν) :
    IntegrableOn (fun z : ℝ × β ↦ NormedSpace.exp (z.1 • M) * Q z.2 * NormedSpace.exp (z.1 • Mᵀ))
      (Set.Ici (0 : ℝ) ×ˢ S) (volume.prod ν) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  obtain ⟨K, α, hK, hα, hdecay⟩ := hM.exists_l2_opNorm_exp_smul_le
  let μ := (volume.restrict (Set.Ici (0 : ℝ))).prod (ν.restrict S)
  have h1 : AEStronglyMeasurable (fun z : ℝ × β ↦ NormedSpace.exp (z.1 • M)) μ :=
    ((continuous_exp_smul_mat M).measurable.comp measurable_fst).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun z : ℝ × β ↦ NormedSpace.exp (z.1 • Mᵀ)) μ :=
    ((continuous_exp_smul_mat Mᵀ).measurable.comp measurable_fst).aestronglyMeasurable
  have h_exp : IntegrableOn (fun r : ℝ ↦ K ^ 2 * Real.exp (-(2 * α) * r)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul (K ^ 2))
  refine (h_exp.mul_prod hQ.norm).mono' ((h1.mul hQ.aestronglyMeasurable.comp_snd).mul h3) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)]
    with z hz
  have hL := hdecay z.1 hz
  have hR : ‖NormedSpace.exp (z.1 • Mᵀ)‖ ≤ K * Real.exp (-α * z.1) := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (NormedSpace.exp (z.1 • M))).le.trans hL
  have hexp : Real.exp (-α * z.1) * Real.exp (-α * z.1) = Real.exp (-(2 * α) * z.1) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp (z.1 • M) * Q z.2 * NormedSpace.exp (z.1 • Mᵀ)‖
      ≤ (‖NormedSpace.exp (z.1 • M)‖ * ‖Q z.2‖) * ‖NormedSpace.exp (z.1 • Mᵀ)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ((K * Real.exp (-α * z.1)) * ‖Q z.2‖) * (K * Real.exp (-α * z.1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
          (by positivity)
    _ = (K ^ 2 * Real.exp (-(2 * α) * z.1)) * ‖Q z.2‖ := by rw [← hexp]; ring

private def orthEquivOne : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
private def orthEquivSucc (k : ℕ) : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
private lemma orthEquivSucc_last {k : ℕ} (r : ℝ) (s : Fin k → ℝ) :
    orthEquivSucc k (r, s) (Fin.last k) = r :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last k) r s
private lemma orthEquivSucc_init {k : ℕ} (r : ℝ) (s : Fin k → ℝ) :
    Fin.init (orthEquivSucc k (r, s)) = s := by
  ext j; change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last k) r s (Fin.castSucc j) = s j
  rw [← Fin.succAbove_last_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last k) r s j
private lemma orthEquivSucc_preimage (k : ℕ) :
    orthEquivSucc k ⁻¹' nonnegOrthant (k + 1) = Set.Ici (0 : ℝ) ×ˢ nonnegOrthant k := by
  ext ⟨r, s⟩; simp only [Set.mem_preimage, mem_nonnegOrthant_iff, Set.mem_prod, Set.mem_Ici]
  rw [(Fin.last k).forall_iff_succAbove]
  simp only [orthEquivSucc, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma integrableOn_orthSucc {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (k : ℕ)
    {G : (Fin (k + 1) → ℝ) → Matrix n n ℝ} (hG : IntegrableOn G (nonnegOrthant (k + 1))) :
    IntegrableOn (fun t : Fin (k + 2) → ℝ ↦
      NormedSpace.exp (t (Fin.last (k + 1)) • M) * G (Fin.init t) *
        NormedSpace.exp (t (Fin.last (k + 1)) • Mᵀ)) (nonnegOrthant (k + 2)) := by
  have hmp : MeasurePreserving (orthEquivSucc (k + 1)) volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ)
      (Fin.last (k + 1))).symm _
  rw [← hmp.integrableOn_comp_preimage (orthEquivSucc (k + 1)).measurableEmbedding,
    orthEquivSucc_preimage]
  have heq : (fun t : Fin (k + 2) → ℝ ↦
      NormedSpace.exp (t (Fin.last (k + 1)) • M) * G (Fin.init t) *
        NormedSpace.exp (t (Fin.last (k + 1)) • Mᵀ)) ∘ orthEquivSucc (k + 1) =
      fun z : ℝ × (Fin (k + 1) → ℝ) ↦
        NormedSpace.exp (z.1 • M) * G z.2 * NormedSpace.exp (z.1 • Mᵀ) := by
    ext ⟨r, s⟩ i j; simp [orthEquivSucc_last, orthEquivSucc_init]
  rw [heq]; exact integrableOn_exp_conj_prod_aux hM hG

private lemma lyapunov_orthSucc {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (k : ℕ)
    {G : (Fin (k + 1) → ℝ) → Matrix n n ℝ} (hG : IntegrableOn G (nonnegOrthant (k + 1))) :
    let X := ∫ t in nonnegOrthant (k + 2),
      NormedSpace.exp (t (Fin.last (k + 1)) • M) * G (Fin.init t) *
        NormedSpace.exp (t (Fin.last (k + 1)) • Mᵀ)
    M * X + X * Mᵀ + ∫ s in nonnegOrthant (k + 1), G s = 0 := by
  intro X
  have hX : X = ∫ r in Set.Ici (0 : ℝ), NormedSpace.exp (r • M) *
      (∫ s in nonnegOrthant (k + 1), G s) * NormedSpace.exp (r • Mᵀ) := by
    rw [show X = ∫ r in Set.Ici (0 : ℝ), ∫ s in nonnegOrthant (k + 1),
        NormedSpace.exp (r • M) * G s * NormedSpace.exp (r • Mᵀ) from
      setIntegral_nonnegOrthant_succ
        (f := fun r s ↦ NormedSpace.exp (r • M) * G s * NormedSpace.exp (r • Mᵀ))
        (integrableOn_orthSucc hM k hG)]
    exact setIntegral_congr_fun measurableSet_Ici fun r _ ↦
      (conjCLM (NormedSpace.exp (r • M)) (NormedSpace.exp (r • Mᵀ))).integral_comp_comm hG
  rw [hX]; exact hurwitz_lyapunov_integral_eq hM (∫ s in nonnegOrthant (k + 1), G s)

private def orthProdOne {β : Type*} [MeasurableSpace β] : ℝ × β ≃ᵐ (Fin 1 → ℝ) × β :=
  orthEquivOne.prodCongr (MeasurableEquiv.refl β)
private def orthProdSucc {β : Type*} [MeasurableSpace β] (k : ℕ) :
    ℝ × ((Fin k → ℝ) × β) ≃ᵐ (Fin (k + 1) → ℝ) × β :=
  (MeasurableEquiv.prodAssoc : (ℝ × (Fin k → ℝ)) × β ≃ᵐ ℝ × ((Fin k → ℝ) × β)).symm.trans
    ((orthEquivSucc k).prodCongr (MeasurableEquiv.refl β))

private lemma orthProdOne_mp {β : Type*} [MeasureSpace β] [SigmaFinite (volume : Measure β)] :
    MeasurePreserving (orthProdOne (β := β)) volume volume :=
  ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _).prod (MeasurePreserving.id volume)
private lemma orthProdOne_preimage {β : Type*} [MeasurableSpace β] (S : Set β) :
    orthProdOne ⁻¹' (nonnegOrthant 1 ×ˢ S) = Set.Ici (0 : ℝ) ×ˢ S := by
  ext ⟨r, b⟩; change orthEquivOne r ∈ nonnegOrthant 1 ∧ b ∈ S ↔ 0 ≤ r ∧ b ∈ S
  simp [orthEquivOne, mem_nonnegOrthant_iff]
private lemma orthProdSucc_mp {β : Type*} [MeasureSpace β] [SigmaFinite (volume : Measure β)]
    (k : ℕ) : MeasurePreserving (orthProdSucc (β := β) k) volume volume :=
  (((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
    (Fin.last k)).symm _).prod (MeasurePreserving.id volume)).comp
    (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := Fin k → ℝ) (γ₁ := β)).symm
private lemma orthProdSucc_preimage {β : Type*} [MeasurableSpace β] (k : ℕ) (S : Set β) :
    orthProdSucc k ⁻¹' (nonnegOrthant (k + 1) ×ˢ S) =
      Set.Ici (0 : ℝ) ×ˢ (nonnegOrthant k ×ˢ S) := by
  ext ⟨r, s, b⟩
  change orthEquivSucc k (r, s) ∈ nonnegOrthant (k + 1) ∧ b ∈ S ↔
    0 ≤ r ∧ s ∈ nonnegOrthant k ∧ b ∈ S
  have hmem : orthEquivSucc k (r, s) ∈ nonnegOrthant (k + 1) ↔
      (r, s) ∈ Set.Ici (0 : ℝ) ×ˢ nonnegOrthant k := by
    rw [← Set.mem_preimage, orthEquivSucc_preimage]
  simp [hmem, and_assoc]

private lemma integrableOn_orthProdOne {β : Type*} [MeasureSpace β]
    [SigmaFinite (volume : Measure β)] {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    {G : β → Matrix n n ℝ} {S : Set β} (hG : IntegrableOn G S volume) :
    IntegrableOn (fun z : (Fin 1 → ℝ) × β ↦
      NormedSpace.exp (z.1 0 • M) * G z.2 * NormedSpace.exp (z.1 0 • Mᵀ))
      (nonnegOrthant 1 ×ˢ S) := by
  rw [← (orthProdOne_mp (β := β)).integrableOn_comp_preimage
    (orthProdOne (β := β)).measurableEmbedding, orthProdOne_preimage]
  exact integrableOn_exp_conj_prod_aux hM hG

private lemma integrableOn_orthProdSucc {β : Type*} [MeasureSpace β]
    [SigmaFinite (volume : Measure β)] {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (k : ℕ)
    {G : ((Fin (k + 1) → ℝ) × β) → Matrix n n ℝ} {S : Set β}
    (hG : IntegrableOn G (nonnegOrthant (k + 1) ×ˢ S)) :
    IntegrableOn (fun z : (Fin (k + 2) → ℝ) × β ↦
      NormedSpace.exp (z.1 (Fin.last (k + 1)) • M) * G (Fin.init z.1, z.2) *
        NormedSpace.exp (z.1 (Fin.last (k + 1)) • Mᵀ)) (nonnegOrthant (k + 2) ×ˢ S) := by
  rw [← (orthProdSucc_mp (β := β) (k + 1)).integrableOn_comp_preimage
    (orthProdSucc (β := β) (k + 1)).measurableEmbedding, orthProdSucc_preimage]
  have heq : (fun z : (Fin (k + 2) → ℝ) × β ↦
      NormedSpace.exp (z.1 (Fin.last (k + 1)) • M) * G (Fin.init z.1, z.2) *
        NormedSpace.exp (z.1 (Fin.last (k + 1)) • Mᵀ)) ∘ orthProdSucc (k + 1) =
      fun z : ℝ × ((Fin (k + 1) → ℝ) × β) ↦
        NormedSpace.exp (z.1 • M) * G z.2 * NormedSpace.exp (z.1 • Mᵀ) := by
    ext ⟨r, s, b⟩ i j
    change (NormedSpace.exp ((orthEquivSucc (k + 1) (r, s)) (Fin.last (k + 1)) • M) *
      G (Fin.init (orthEquivSucc (k + 1) (r, s)), b) *
      NormedSpace.exp ((orthEquivSucc (k + 1) (r, s)) (Fin.last (k + 1)) • Mᵀ)) i j = _
    rw [orthEquivSucc_last, orthEquivSucc_init]
  rw [heq]; exact integrableOn_exp_conj_prod_aux hM hG

private lemma lyapunov_prod_step {β : Type*} [MeasureSpace β] [SigmaFinite (volume : Measure β)]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) {G : β → Matrix n n ℝ} {S : Set β}
    (hG : IntegrableOn G S volume) :
    let X := ∫ z in Set.Ici (0 : ℝ) ×ˢ S,
      NormedSpace.exp (z.1 • M) * G z.2 * NormedSpace.exp (z.1 • Mᵀ)
    M * X + X * Mᵀ + ∫ b in S, G b = 0 := by
  intro X
  have hint : IntegrableOn (fun z : ℝ × β ↦
      NormedSpace.exp (z.1 • M) * G z.2 * NormedSpace.exp (z.1 • Mᵀ))
      (Set.Ici (0 : ℝ) ×ˢ S) volume := integrableOn_exp_conj_prod_aux hM hG
  have hX : X = ∫ r in Set.Ici (0 : ℝ), NormedSpace.exp (r • M) * (∫ b in S, G b) *
      NormedSpace.exp (r • Mᵀ) :=
    (MeasureTheory.setIntegral_prod
      (fun z : ℝ × β ↦ NormedSpace.exp (z.1 • M) * G z.2 * NormedSpace.exp (z.1 • Mᵀ))
      hint).trans (setIntegral_congr_fun measurableSet_Ici fun r _ ↦
        (conjCLM (NormedSpace.exp (r • M)) (NormedSpace.exp (r • Mᵀ))).integral_comp_comm hG)
  rw [hX]; exact hurwitz_lyapunov_integral_eq hM (∫ b in S, G b)

private lemma lyapunov_orthProdOne {β : Type*} [MeasureSpace β] [SigmaFinite (volume : Measure β)]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) {G : β → Matrix n n ℝ} {S : Set β}
    (hG : IntegrableOn G S volume) :
    let X := ∫ z in nonnegOrthant 1 ×ˢ S,
      NormedSpace.exp (z.1 0 • M) * G z.2 * NormedSpace.exp (z.1 0 • Mᵀ)
    M * X + X * Mᵀ + ∫ b in S, G b = 0 := by
  have hpre : (∫ z in nonnegOrthant 1 ×ˢ S,
      NormedSpace.exp (z.1 0 • M) * G z.2 * NormedSpace.exp (z.1 0 • Mᵀ)) =
      ∫ z in Set.Ici (0 : ℝ) ×ˢ S,
        NormedSpace.exp (z.1 • M) * G z.2 * NormedSpace.exp (z.1 • Mᵀ) := by
    rw [((orthProdOne_mp (β := β)).setIntegral_preimage_emb
      (orthProdOne (β := β)).measurableEmbedding
      (fun z : (Fin 1 → ℝ) × β ↦
        NormedSpace.exp (z.1 0 • M) * G z.2 * NormedSpace.exp (z.1 0 • Mᵀ))
      (nonnegOrthant 1 ×ˢ S)).symm, orthProdOne_preimage]; rfl
  simpa only [hpre] using lyapunov_prod_step hM hG

private lemma lyapunov_orthProdSucc {β : Type*} [MeasureSpace β]
    [SigmaFinite (volume : Measure β)] {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (k : ℕ)
    {G : ((Fin (k + 1) → ℝ) × β) → Matrix n n ℝ} {S : Set β} (hS : MeasurableSet S)
    (hG : IntegrableOn G (nonnegOrthant (k + 1) ×ˢ S)) :
    let X := ∫ z in nonnegOrthant (k + 2) ×ˢ S,
      NormedSpace.exp (z.1 (Fin.last (k + 1)) • M) * G (Fin.init z.1, z.2) *
        NormedSpace.exp (z.1 (Fin.last (k + 1)) • Mᵀ)
    M * X + X * Mᵀ + ∫ q in nonnegOrthant (k + 1) ×ˢ S, G q = 0 := by
  have hpre : (∫ z in nonnegOrthant (k + 2) ×ˢ S,
      NormedSpace.exp (z.1 (Fin.last (k + 1)) • M) * G (Fin.init z.1, z.2) *
        NormedSpace.exp (z.1 (Fin.last (k + 1)) • Mᵀ)) =
      ∫ z in Set.Ici (0 : ℝ) ×ˢ (nonnegOrthant (k + 1) ×ˢ S),
        NormedSpace.exp (z.1 • M) * G z.2 * NormedSpace.exp (z.1 • Mᵀ) := by
    rw [((orthProdSucc_mp (β := β) (k + 1)).setIntegral_preimage_emb
      (orthProdSucc (β := β) (k + 1)).measurableEmbedding
      (fun z : (Fin (k + 2) → ℝ) × β ↦
        NormedSpace.exp (z.1 (Fin.last (k + 1)) • M) * G (Fin.init z.1, z.2) *
          NormedSpace.exp (z.1 (Fin.last (k + 1)) • Mᵀ))
      (nonnegOrthant (k + 2) ×ˢ S)).symm, orthProdSucc_preimage]
    refine setIntegral_congr_fun
      (measurableSet_Ici.prod ((measurableSet_nonnegOrthant (k + 1)).prod hS))
      fun ⟨r, s, b⟩ _ ↦ ?_
    change NormedSpace.exp ((orthEquivSucc (k + 1) (r, s)) (Fin.last (k + 1)) • M) *
        G (Fin.init (orthEquivSucc (k + 1) (r, s)), b) *
        NormedSpace.exp ((orthEquivSucc (k + 1) (r, s)) (Fin.last (k + 1)) • Mᵀ) = _
    rw [orthEquivSucc_last, orthEquivSucc_init]
  simpa only [hpre] using lyapunov_prod_step hM hG

end OrthantProdHelpers

section BilinearAndPadhiTerms

open scoped Matrix.Norms.L2Operator

variable [Fintype m] [DecidableEq m]

/-- Under Hurwitz stability of `A`, `\bar{Q}^B_{k+1} (\bar{Q}^B_{k+1})ᵀ` is integrable on
`nonnegOrthant (k + 1)`. -/
theorem integrableOn_barQB_outer [Fintype p] {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (k : ℕ) :
    IntegrableOn (fun t ↦ barQB sys k t * (barQB sys k t)ᵀ) (nonnegOrthant (k + 1)) := by
  induction k with
  | zero =>
      simp only [barQB_zero_mul_transpose]
      have hmp : MeasurePreserving orthEquivOne volume volume :=
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _
      have hpre : orthEquivOne ⁻¹' nonnegOrthant 1 = Set.Ici (0 : ℝ) := by
        ext r; simp [orthEquivOne, mem_nonnegOrthant_iff]
      rw [← hmp.integrableOn_comp_preimage orthEquivOne.measurableEmbedding, hpre]
      exact (by simpa only [Matrix.transpose_transpose] using
        hA.transpose.integrableOn_exp_smul_mul_exp_smul_transpose (sys.Cᵀ * sys.C) :
        IntegrableOn (fun v : ℝ ↦
          NormedSpace.exp (v • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (v • sys.A))
          (Set.Ici 0))
  | succ k ih =>
      simp only [barQB_succ_mul_transpose]
      have hG := integrableOn_congOne (fun r ↦ (sys.N r)ᵀ) ih
      simp only [Matrix.transpose_transpose] at hG
      simpa only [Matrix.transpose_transpose] using integrableOn_orthSucc hA.transpose k hG

/-- Every bilinear observability term `Q^B_i` is symmetric positive semidefinite. -/
theorem posSemidef_obsBilinearTerm [Fintype p] {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (i : ℕ) : (obsBilinearTerm sys i).PosSemidef := by
  cases i with
  | zero => exact Matrix.PosSemidef.zero
  | succ k =>
      exact posSemidef_integral (integrableOn_barQB_outer hA k) fun t ↦
        posSemidef_mul_transpose (barQB sys k t)

/-- Base bilinear observability Lyapunov equation: `Aᵀ Q^B₁ + Q^B₁ A + Cᵀ C = 0`. -/
theorem obsBilinearTerm_one_lyapunov [Fintype p] {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * obsBilinearTerm sys 1 + obsBilinearTerm sys 1 * sys.A + sys.Cᵀ * sys.C = 0 := by
  change (sys.Aᵀ * ∫ t in nonnegOrthant 1, barQB sys 0 t * (barQB sys 0 t)ᵀ) +
    (∫ t in nonnegOrthant 1, barQB sys 0 t * (barQB sys 0 t)ᵀ) * sys.A + sys.Cᵀ * sys.C = 0
  simp_rw [barQB_zero_mul_transpose]
  rw [setIntegral_nonnegOrthant_one (f := fun r ↦
    NormedSpace.exp (r • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (r • sys.A))]
  simpa only [Matrix.transpose_transpose] using
    hurwitz_lyapunov_integral_eq hA.transpose (sys.Cᵀ * sys.C)

/-- Inductive bilinear observability Lyapunov equation for `i ≥ 2`:
`Aᵀ Q^B_i + Q^B_i A + ∑ k, N_kᵀ Q^B_{i-1} N_k = 0`. -/
theorem obsBilinearTerm_succ_lyapunov [Fintype p] {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) {i : ℕ} (hi : 2 ≤ i) :
    sys.Aᵀ * obsBilinearTerm sys i + obsBilinearTerm sys i * sys.A +
      ∑ k : m, (sys.N k)ᵀ * obsBilinearTerm sys (i - 1) * sys.N k = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  change sys.Aᵀ * (∫ t in nonnegOrthant (k + 2), barQB sys (k + 1) t * (barQB sys (k + 1) t)ᵀ) +
    (∫ t in nonnegOrthant (k + 2), barQB sys (k + 1) t * (barQB sys (k + 1) t)ᵀ) * sys.A +
    ∑ r : m, (sys.N r)ᵀ * (∫ t in nonnegOrthant (k + 1), barQB sys k t * (barQB sys k t)ᵀ) *
      sys.N r = 0
  simp_rw [barQB_succ_mul_transpose]
  have ih := integrableOn_barQB_outer hA k
  have hG := integrableOn_congOne (fun r ↦ (sys.N r)ᵀ) ih
  simp only [Matrix.transpose_transpose] at hG
  have hstep := lyapunov_orthSucc hA.transpose k hG
  have hI := integral_congOne (fun r ↦ (sys.N r)ᵀ) ih
  simp only [Matrix.transpose_transpose] at hI hstep
  rwa [hI] at hstep

variable [Fintype p] [DecidableEq p]

/-- Under Hurwitz stability of `A`, `\bar{Q}_{k+1, l+1} (\bar{Q}_{k+1, l+1})ᵀ` is integrable on
`nonnegOrthant (k + 1) ×ˢ nonnegOrthant (l + 1)`. -/
theorem integrableOn_barQPair_outer {sys : System n m p} (hA : sys.A.IsHurwitzStable) (k l : ℕ) :
    IntegrableOn (fun z : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
        barQPair sys k l z.1 z.2 * (barQPair sys k l z.1 z.2)ᵀ)
      (nonnegOrthant (k + 1) ×ˢ nonnegOrthant (l + 1)) := by
  induction k with
  | zero =>
      simp only [barQPair_zero_mul_transpose]
      have hG := integrableOn_congOne sys.M (integrableOn_barP_outer hA l)
      simpa only [Matrix.transpose_transpose] using integrableOn_orthProdOne hA.transpose hG
  | succ k ih =>
      simp only [barQPair_succ_mul_transpose]
      have hG := integrableOn_congOne (fun r ↦ (sys.N r)ᵀ) ih
      simp only [Matrix.transpose_transpose] at hG
      simpa only [Matrix.transpose_transpose] using integrableOn_orthProdSucc hA.transpose k hG

/-- Every mixed pair observability term `Q_{i, j}` is symmetric positive semidefinite. -/
theorem posSemidef_obsPadhiPairTerm {sys : System n m p} (hA : sys.A.IsHurwitzStable) (i j : ℕ) :
    (obsPadhiPairTerm sys i j).PosSemidef := by
  cases i with
  | zero => exact Matrix.PosSemidef.zero
  | succ k =>
      cases j with
      | zero => exact Matrix.PosSemidef.zero
      | succ l =>
          exact posSemidef_integral (integrableOn_barQPair_outer hA k l)
            fun (z : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ)) ↦
              posSemidef_mul_transpose (barQPair sys k l z.1 z.2)

/-- Base pair Lyapunov equation for `j ≥ 1`:
`Aᵀ Q_{1, j} + Q_{1, j} A + ∑ r, M_r P_j M_rᵀ = 0`. -/
theorem obsPadhiPairTerm_one_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    {j : ℕ} (hj : 1 ≤ j) :
    sys.Aᵀ * obsPadhiPairTerm sys 1 j + obsPadhiPairTerm sys 1 j * sys.A +
      ∑ r : p, sys.M r * reachTerm sys j * (sys.M r)ᵀ = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  change sys.Aᵀ * (∫ z in nonnegOrthant 1 ×ˢ nonnegOrthant (l + 1),
      barQPair sys 0 l z.1 z.2 * (barQPair sys 0 l z.1 z.2)ᵀ) +
    (∫ z in nonnegOrthant 1 ×ˢ nonnegOrthant (l + 1),
      barQPair sys 0 l z.1 z.2 * (barQPair sys 0 l z.1 z.2)ᵀ) * sys.A +
    ∑ r : p, sys.M r * (∫ t in nonnegOrthant (l + 1), barP sys l t * (barP sys l t)ᵀ) *
      (sys.M r)ᵀ = 0
  simp_rw [barQPair_zero_mul_transpose]
  have ihP := integrableOn_barP_outer hA l
  have hG := integrableOn_congOne sys.M ihP
  have hstep := lyapunov_orthProdOne hA.transpose hG
  simp only [Matrix.transpose_transpose] at hstep
  rwa [integral_congOne sys.M ihP] at hstep

/-- Inductive pair Lyapunov equation for `i ≥ 2, j ≥ 1`:
`Aᵀ Q_{i, j} + Q_{i, j} A + ∑ k, N_kᵀ Q_{i-1, j} N_k = 0`. -/
theorem obsPadhiPairTerm_succ_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) :
    sys.Aᵀ * obsPadhiPairTerm sys i j + obsPadhiPairTerm sys i j * sys.A +
      ∑ k : m, (sys.N k)ᵀ * obsPadhiPairTerm sys (i - 1) j * sys.N k = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  change sys.Aᵀ * (∫ z in nonnegOrthant (k + 2) ×ˢ nonnegOrthant (l + 1),
      barQPair sys (k + 1) l z.1 z.2 * (barQPair sys (k + 1) l z.1 z.2)ᵀ) +
    (∫ z in nonnegOrthant (k + 2) ×ˢ nonnegOrthant (l + 1),
      barQPair sys (k + 1) l z.1 z.2 * (barQPair sys (k + 1) l z.1 z.2)ᵀ) * sys.A +
    ∑ r : m, (sys.N r)ᵀ * (∫ z in nonnegOrthant (k + 1) ×ˢ nonnegOrthant (l + 1),
      barQPair sys k l z.1 z.2 * (barQPair sys k l z.1 z.2)ᵀ) * sys.N r = 0
  simp_rw [barQPair_succ_mul_transpose]
  have ih := integrableOn_barQPair_outer hA k l
  have hG := integrableOn_congOne (fun r ↦ (sys.N r)ᵀ) ih
  simp only [Matrix.transpose_transpose] at hG
  have hstep := lyapunov_orthProdSucc hA.transpose k (measurableSet_nonnegOrthant (l + 1)) hG
  have hI := integral_congOne (fun r ↦ (sys.N r)ᵀ) ih
  simp only [Matrix.transpose_transpose] at hI hstep
  rwa [hI] at hstep

/-- First-term comparison identity `Q^S₁ = Q^B₁`. -/
theorem obsStdTerm_one_eq_obsBilinearTerm_one (sys : System n m p) :
    obsStdTerm sys 1 = obsBilinearTerm sys 1 := by
  change ∫ t in nonnegOrthant 1, barQS sys 0 t * (barQS sys 0 t)ᵀ =
    ∫ t in nonnegOrthant 1, barQB sys 0 t * (barQB sys 0 t)ᵀ
  simp_rw [barQS_zero_mul_transpose, barQB_zero_mul_transpose]

/-- **Padhi antidiagonal decomposition**: for every `i ≥ 1`,
`Q^S_i = Q^B_i + ∑_{l=1}^{i-1} Q_{l, i-l}`. -/
theorem obsStdTerm_eq_obsBilinearTerm_add_sum_obsPadhiPairTerm {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) :
    ∀ i : ℕ, 1 ≤ i →
      obsStdTerm sys i = obsBilinearTerm sys i +
        ∑ l ∈ Finset.Icc 1 (i - 1), obsPadhiPairTerm sys l (i - l)
  | 0, hi => by omega
  | 1, _ => by simp [obsStdTerm_one_eq_obsBilinearTerm_one]
  | k + 2, _ => by
      have ih := obsStdTerm_eq_obsBilinearTerm_add_sum_obsPadhiPairTerm hA (k + 1) (by omega)
      have hQS0 := obsStdTerm_succ_lyapunov hA (i := k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 from rfl] at hQS0
      have hQS : sys.Aᵀ * obsStdTerm sys (k + 2) + obsStdTerm sys (k + 2) * sys.A +
          ((∑ r : m, (sys.N r)ᵀ * obsStdTerm sys (k + 1) * sys.N r) +
            ∑ j : p, sys.M j * reachTerm sys (k + 1) * (sys.M j)ᵀ) = 0 := by
        simpa only [add_assoc] using hQS0
      let R := obsBilinearTerm sys (k + 2) +
        ∑ l ∈ Finset.Icc 1 (k + 1), obsPadhiPairTerm sys l (k + 2 - l)
      have hQB : sys.Aᵀ * obsBilinearTerm sys (k + 2) + obsBilinearTerm sys (k + 2) * sys.A +
          ∑ r : m, (sys.N r)ᵀ * obsBilinearTerm sys (k + 1) * sys.N r = 0 := by
        have h := obsBilinearTerm_succ_lyapunov hA (i := k + 2) (by omega)
        rwa [show k + 2 - 1 = k + 1 from rfl] at h
      have hpair_split : ∑ l ∈ Finset.Icc 1 (k + 1), obsPadhiPairTerm sys l (k + 2 - l) =
          obsPadhiPairTerm sys 1 (k + 1) +
            ∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys (l + 1) (k + 1 - l) := by
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ k + 1)]
        congr 1
        refine Finset.sum_bij (fun l _ ↦ l - 1)
          (fun l hl ↦ by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hl ⊢; omega)
          (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Ioc] at hl₁ hl₂; omega)
          (fun l hl ↦ ⟨l + 1, by simp only [Finset.mem_Icc, Finset.mem_Ioc] at hl ⊢; omega,
            by omega⟩)
          (fun l hl ↦ by
            simp only [Finset.mem_Ioc] at hl
            have h1 : l - 1 + 1 = l := by omega
            have h2 : k + 1 - (l - 1) = k + 2 - l := by omega
            rw [h1, h2])
      have hsum_pair : sys.Aᵀ * (∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys (l + 1) (k + 1 - l)) +
          (∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys (l + 1) (k + 1 - l)) * sys.A +
          ∑ r : m, (sys.N r)ᵀ * (∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys l (k + 1 - l)) *
            sys.N r = 0 := by
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ)]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl' := Finset.mem_Icc.mp hl
        simpa only [Nat.add_sub_cancel] using
          obsPadhiPairTerm_succ_lyapunov hA (i := l + 1) (j := k + 1 - l) (by omega) (by omega)
      have h1 := obsPadhiPairTerm_one_lyapunov hA (j := k + 1) (by omega)
      have hR : sys.Aᵀ * R + R * sys.A +
          ((∑ r : m, (sys.N r)ᵀ * obsStdTerm sys (k + 1) * sys.N r) +
            ∑ j : p, sys.M j * reachTerm sys (k + 1) * (sys.M j)ᵀ) = 0 := by
        have hih : obsStdTerm sys (k + 1) = obsBilinearTerm sys (k + 1) +
            ∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys l (k + 1 - l) := by
          simpa only [Nat.add_sub_cancel] using ih
        rw [hih]; dsimp only [R]; rw [hpair_split]
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        have hsum3 : (sys.Aᵀ * obsBilinearTerm sys (k + 2) + obsBilinearTerm sys (k + 2) * sys.A +
            ∑ r : m, (sys.N r)ᵀ * obsBilinearTerm sys (k + 1) * sys.N r) +
          (sys.Aᵀ * obsPadhiPairTerm sys 1 (k + 1) + obsPadhiPairTerm sys 1 (k + 1) * sys.A +
            ∑ j : p, sys.M j * reachTerm sys (k + 1) * (sys.M j)ᵀ) +
          (sys.Aᵀ * (∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys (l + 1) (k + 1 - l)) +
            (∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys (l + 1) (k + 1 - l)) * sys.A +
            ∑ r : m, (sys.N r)ᵀ * (∑ l ∈ Finset.Icc 1 k, obsPadhiPairTerm sys l (k + 1 - l)) *
              sys.N r) = 0 := by rw [hQB, h1, hsum_pair, add_zero, add_zero]
        rw [← hsum3]; abel
      exact eq_of_hurwitz_lyapunov_transpose hA hQS hR

/-- Intermediate Padhi observability Gramian `\hat{Q}^P = Q^B₁ + Q_{1,1} + Q_{1,2}`. -/
def hatObsPadhiGramian (sys : System n m p) : Matrix n n ℝ :=
  obsBilinearTerm sys 1 + obsPadhiPairTerm sys 1 1 + obsPadhiPairTerm sys 1 2

/-- Truncated Padhi observability Gramian
`Q^P_T = Q^B₁ + Q^B₂ + Q_{1,1} + Q_{1,2} + Q_{2,1} + Q_{2,2}`. -/
def truncObsPadhiGramian (sys : System n m p) : Matrix n n ℝ :=
  obsBilinearTerm sys 1 + obsBilinearTerm sys 2 +
    obsPadhiPairTerm sys 1 1 + obsPadhiPairTerm sys 1 2 +
    obsPadhiPairTerm sys 2 1 + obsPadhiPairTerm sys 2 2

/-- The truncated Padhi observability Gramian `Q^P_T` is symmetric positive semidefinite. -/
theorem posSemidef_truncObsPadhiGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    (truncObsPadhiGramian sys).PosSemidef :=
  ((((((posSemidef_obsBilinearTerm hA 1).add (posSemidef_obsBilinearTerm hA 2)).add
    (posSemidef_obsPadhiPairTerm hA 1 1)).add (posSemidef_obsPadhiPairTerm hA 1 2)).add
    (posSemidef_obsPadhiPairTerm hA 2 1)).add (posSemidef_obsPadhiPairTerm hA 2 2))

/-- Under Hurwitz stability of `sys.A`, `\hat{Q}^P` solves
`Aᵀ \hat{Q}^P + \hat{Q}^P A + ∑ j, M_j P_T M_jᵀ + Cᵀ C = 0`. -/
theorem hatObsPadhiGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * hatObsPadhiGramian sys + hatObsPadhiGramian sys * sys.A +
      (∑ j : p, sys.M j * truncReachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  have hB1 := obsBilinearTerm_one_lyapunov hA
  have h11 := obsPadhiPairTerm_one_lyapunov hA (j := 1) le_rfl
  have h12 := obsPadhiPairTerm_one_lyapunov hA (j := 2) (by omega)
  have hsum : (sys.Aᵀ * obsBilinearTerm sys 1 + obsBilinearTerm sys 1 * sys.A + sys.Cᵀ * sys.C) +
      (sys.Aᵀ * obsPadhiPairTerm sys 1 1 + obsPadhiPairTerm sys 1 1 * sys.A +
        ∑ j : p, sys.M j * reachTerm sys 1 * (sys.M j)ᵀ) +
      (sys.Aᵀ * obsPadhiPairTerm sys 1 2 + obsPadhiPairTerm sys 1 2 * sys.A +
        ∑ j : p, sys.M j * reachTerm sys 2 * (sys.M j)ᵀ) = 0 := by
    rw [hB1, h11, h12, add_zero, add_zero]
  dsimp only [hatObsPadhiGramian, truncReachGramian]
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  rw [← hsum]; abel

/-- Symmetric-output form of `hatObsPadhiGramian_lyapunov` under `sys.IsSymmOutput`. -/
theorem hatObsPadhiGramian_lyapunov_of_isSymmOutput {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) :
    sys.Aᵀ * hatObsPadhiGramian sys + hatObsPadhiGramian sys * sys.A +
      (∑ j : p, sys.M j * truncReachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm_eq hSymm]; exact hatObsPadhiGramian_lyapunov hA

/-- Under Hurwitz stability of `sys.A`, `Q^P_T` solves
`Aᵀ Q^P_T + Q^P_T A + ∑ k, N_kᵀ \hat{Q}^P N_k + ∑ j, M_j P_T M_jᵀ + Cᵀ C = 0`. -/
theorem truncObsPadhiGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * truncObsPadhiGramian sys + truncObsPadhiGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * hatObsPadhiGramian sys * sys.N k) +
      (∑ j : p, sys.M j * truncReachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  have hhat := hatObsPadhiGramian_lyapunov hA
  have hB2 : sys.Aᵀ * obsBilinearTerm sys 2 + obsBilinearTerm sys 2 * sys.A +
      ∑ k : m, (sys.N k)ᵀ * obsBilinearTerm sys 1 * sys.N k = 0 := by
    simpa only [Nat.reduceSub] using obsBilinearTerm_succ_lyapunov hA (i := 2) le_rfl
  have h21 : sys.Aᵀ * obsPadhiPairTerm sys 2 1 + obsPadhiPairTerm sys 2 1 * sys.A +
      ∑ k : m, (sys.N k)ᵀ * obsPadhiPairTerm sys 1 1 * sys.N k = 0 := by
    simpa only [Nat.reduceSub] using
      obsPadhiPairTerm_succ_lyapunov hA (i := 2) (j := 1) le_rfl le_rfl
  have h22 : sys.Aᵀ * obsPadhiPairTerm sys 2 2 + obsPadhiPairTerm sys 2 2 * sys.A +
      ∑ k : m, (sys.N k)ᵀ * obsPadhiPairTerm sys 1 2 * sys.N k = 0 := by
    simpa only [Nat.reduceSub] using
      obsPadhiPairTerm_succ_lyapunov hA (i := 2) (j := 2) le_rfl (by omega)
  have hsum : (sys.Aᵀ * hatObsPadhiGramian sys + hatObsPadhiGramian sys * sys.A +
        (∑ j : p, sys.M j * truncReachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C) +
      (sys.Aᵀ * obsBilinearTerm sys 2 + obsBilinearTerm sys 2 * sys.A +
        ∑ k : m, (sys.N k)ᵀ * obsBilinearTerm sys 1 * sys.N k) +
      (sys.Aᵀ * obsPadhiPairTerm sys 2 1 + obsPadhiPairTerm sys 2 1 * sys.A +
        ∑ k : m, (sys.N k)ᵀ * obsPadhiPairTerm sys 1 1 * sys.N k) +
      (sys.Aᵀ * obsPadhiPairTerm sys 2 2 + obsPadhiPairTerm sys 2 2 * sys.A +
        ∑ k : m, (sys.N k)ᵀ * obsPadhiPairTerm sys 1 2 * sys.N k) = 0 := by
    rw [hhat, hB2, h21, h22, add_zero, add_zero, add_zero]
  dsimp only [truncObsPadhiGramian, hatObsPadhiGramian] at hsum ⊢
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib] at hsum ⊢
  rw [← hsum]; abel

/-- Symmetric-output form of `truncObsPadhiGramian_lyapunov` under `sys.IsSymmOutput`. -/
theorem truncObsPadhiGramian_lyapunov_of_isSymmOutput {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) :
    sys.Aᵀ * truncObsPadhiGramian sys + truncObsPadhiGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * hatObsPadhiGramian sys * sys.N k) +
      (∑ j : p, sys.M j * truncReachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm_eq hSymm]; exact truncObsPadhiGramian_lyapunov hA

/-- Uniqueness of the truncated Padhi observability Gramian `Q^P_T` as a solution of its standard
Lyapunov equation when `sys.A` is Hurwitz stable. -/
theorem eq_truncObsPadhiGramian_of_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    {X : Matrix n n ℝ}
    (hX : sys.Aᵀ * X + X * sys.A +
      (∑ k : m, (sys.N k)ᵀ * hatObsPadhiGramian sys * sys.N k) +
      (∑ j : p, sys.M j * truncReachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0) :
    X = truncObsPadhiGramian sys :=
  eq_of_hurwitz_lyapunov_transpose hA (by simpa only [add_assoc] using hX)
    (by simpa only [add_assoc] using truncObsPadhiGramian_lyapunov hA)

end BilinearAndPadhiTerms

end PadhiAndAlgorithm3

/-! ### 5. Truncated Alternative Observability Gramian and Loewner Bounds -/

section TruncatedObsAltAndLoewner

universe u v

variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- Truncated alternative observability Gramian `Q^A_T = Q^A₁ + Q^A₂ + Q^A₃`. -/
def truncObsAltGramian (sys : System n m p) : Matrix n n ℝ :=
  obsAltTerm sys 1 + obsAltTerm sys 2 + obsAltTerm sys 3

/-- Definitional expansion of `Papers.arxiv_2507_03684.truncObsAltGramian`. -/
theorem truncObsAltGramian_def (sys : System n m p) :
    truncObsAltGramian sys = obsAltTerm sys 1 + obsAltTerm sys 2 + obsAltTerm sys 3 := rfl

/-- Every alternative observability term `Q^A_i` is symmetric positive semidefinite. -/
theorem posSemidef_obsAltTerm {sys : System n m p} (hA : sys.A.IsHurwitzStable) (i : ℕ) :
    (obsAltTerm sys i).PosSemidef := by
  cases i with
  | zero => exact Matrix.PosSemidef.zero
  | succ k =>
      exact posSemidef_integral (integrableOn_barQA_outer hA k) fun t ↦
        posSemidef_mul_transpose (barQA sys k t)

/-- The truncated alternative observability Gramian `Q^A_T` is symmetric positive semidefinite. -/
theorem posSemidef_truncObsAltGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    (truncObsAltGramian sys).PosSemidef :=
  ((posSemidef_obsAltTerm hA 1).add (posSemidef_obsAltTerm hA 2)).add (posSemidef_obsAltTerm hA 3)

/-- Under Hurwitz stability of `sys.A`, `Q^A_T` solves
`Aᵀ Q^A_T + Q^A_T A + ∑ j, M_j P_T M_jᵀ + Cᵀ C = 0`. -/
theorem truncObsAltGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * truncObsAltGramian sys + truncObsAltGramian sys * sys.A +
      (∑ j : p, sys.M j * truncReachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  have h1 := obsAltTerm_one_lyapunov hA
  have h2 : sys.Aᵀ * obsAltTerm sys 2 + obsAltTerm sys 2 * sys.A +
      ∑ j : p, sys.M j * reachTerm sys 1 * (sys.M j)ᵀ = 0 := by
    simpa only [Nat.reduceSub] using obsAltTerm_succ_lyapunov hA (i := 2) le_rfl
  have h3 : sys.Aᵀ * obsAltTerm sys 3 + obsAltTerm sys 3 * sys.A +
      ∑ j : p, sys.M j * reachTerm sys 2 * (sys.M j)ᵀ = 0 := by
    simpa only [Nat.reduceSub] using obsAltTerm_succ_lyapunov hA (i := 3) (by omega)
  have hsum : (sys.Aᵀ * obsAltTerm sys 1 + obsAltTerm sys 1 * sys.A + sys.Cᵀ * sys.C) +
      (sys.Aᵀ * obsAltTerm sys 2 + obsAltTerm sys 2 * sys.A +
        ∑ j : p, sys.M j * reachTerm sys 1 * (sys.M j)ᵀ) +
      (sys.Aᵀ * obsAltTerm sys 3 + obsAltTerm sys 3 * sys.A +
        ∑ j : p, sys.M j * reachTerm sys 2 * (sys.M j)ᵀ) = 0 := by
    rw [h1, h2, h3, add_zero, add_zero]
  dsimp only [truncObsAltGramian, truncReachGramian]
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  rw [← hsum]; abel

/-- Symmetric-output form of `truncObsAltGramian_lyapunov` under `sys.IsSymmOutput`. -/
theorem truncObsAltGramian_lyapunov_of_isSymmOutput {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) :
    sys.Aᵀ * truncObsAltGramian sys + truncObsAltGramian sys * sys.A +
      (∑ j : p, sys.M j * truncReachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm_eq hSymm]; exact truncObsAltGramian_lyapunov hA

/-- `truncObsAltGramian sys` (`Q^A_T`) coincides with `hatObsPadhiGramian sys` (`\hat{Q}^P`)
under Hurwitz stability of `sys.A`. -/
theorem truncObsAltGramian_eq_hatObsPadhiGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) :
    truncObsAltGramian sys = hatObsPadhiGramian sys :=
  eq_of_hurwitz_lyapunov_transpose hA
    (by simpa only [add_assoc] using truncObsAltGramian_lyapunov hA)
    (by simpa only [add_assoc] using hatObsPadhiGramian_lyapunov hA)

/-- Term-by-term Loewner dominance `Q^S_i ≥ Q^A_i` for every `i : ℕ`. -/
theorem posSemidef_obsStdTerm_sub_obsAltTerm {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (i : ℕ) : (obsStdTerm sys i - obsAltTerm sys i).PosSemidef := by
  cases i with
  | zero =>
      change ((0 : Matrix n n ℝ) - 0).PosSemidef
      simpa only [sub_self] using Matrix.PosSemidef.zero
  | succ k =>
      cases k with
      | zero =>
          have heq : obsStdTerm sys 1 = obsAltTerm sys 1 :=
            eq_of_hurwitz_lyapunov_transpose hA (obsStdTerm_one_lyapunov hA)
              (obsAltTerm_one_lyapunov hA)
          simpa only [heq, sub_self] using Matrix.PosSemidef.zero
      | succ k =>
          have hS := obsStdTerm_succ_lyapunov hA (i := k + 2) (by omega)
          have hA' := obsAltTerm_succ_lyapunov hA (i := k + 2) (by omega)
          have hdiff : sys.Aᵀ * (obsStdTerm sys (k + 2) - obsAltTerm sys (k + 2)) +
              (obsStdTerm sys (k + 2) - obsAltTerm sys (k + 2)) * sys.A +
              ∑ r : m, (sys.N r)ᵀ * obsStdTerm sys (k + 1) * sys.N r = 0 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
            have h0 : (sys.Aᵀ * obsStdTerm sys (k + 2) + obsStdTerm sys (k + 2) * sys.A +
                  (∑ r : m, (sys.N r)ᵀ * obsStdTerm sys (k + 1) * sys.N r) +
                  ∑ j : p, sys.M j * reachTerm sys (k + 1) * (sys.M j)ᵀ) -
                (sys.Aᵀ * obsAltTerm sys (k + 2) + obsAltTerm sys (k + 2) * sys.A +
                  ∑ j : p, sys.M j * reachTerm sys (k + 1) * (sys.M j)ᵀ) = 0 := by
              rw [show k + 2 - 1 = k + 1 from rfl] at hS hA'
              rw [hS, hA', sub_self]
            rw [← h0]; abel
          refine posSemidef_hurwitz_lyapunov_transpose hA ?_ hdiff
          exact posSemidef_sum Finset.univ _ fun r _ ↦
            posSemidef_transpose_cong (posSemidef_obsStdTerm hA (k + 1)) (sys.N r)

/-- Full Loewner dominance `Q^S ≥ Q^A`: `Q^S - Q^A` is positive semidefinite whenever both
Gramians exist and `sys.A` is Hurwitz stable. -/
theorem posSemidef_obsStdGramian_sub_obsAltGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hQS : ExistsObsStdGramian sys) (hQA : ExistsObsAltGramian sys) :
    (obsStdGramian sys - obsAltGramian sys).PosSemidef := by
  change ((∑' i : ℕ, obsStdTerm sys i) - ∑' i : ℕ, obsAltTerm sys i).PosSemidef
  rw [← hQS.2.tsum_sub hQA.2]
  exact posSemidef_tsum (hQS.2.sub hQA.2) fun i ↦ posSemidef_obsStdTerm_sub_obsAltTerm hA i

/-- Truncated Loewner dominance `Q^S_T ≥ Q^A_T` under Hurwitz stability of `sys.A`. -/
theorem posSemidef_truncObsStdGramian_sub_truncObsAltGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) :
    (truncObsStdGramian sys - truncObsAltGramian sys).PosSemidef := by
  have hsub : truncObsStdGramian sys - truncObsAltGramian sys =
      (obsStdTerm sys 1 - obsAltTerm sys 1) + (obsStdTerm sys 2 - obsAltTerm sys 2) +
        (obsStdTerm sys 3 - obsAltTerm sys 3) := by
    dsimp only [truncObsStdGramian, truncObsAltGramian]; abel
  rw [hsub]
  exact ((posSemidef_obsStdTerm_sub_obsAltTerm hA 1).add
    (posSemidef_obsStdTerm_sub_obsAltTerm hA 2)).add (posSemidef_obsStdTerm_sub_obsAltTerm hA 3)

/-- Truncated Padhi Loewner dominance `Q^P_T ≥ Q^A_T` under Hurwitz stability of `sys.A`. -/
theorem posSemidef_truncObsPadhiGramian_sub_truncObsAltGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) :
    (truncObsPadhiGramian sys - truncObsAltGramian sys).PosSemidef := by
  rw [truncObsAltGramian_eq_hatObsPadhiGramian hA]
  have hsub : truncObsPadhiGramian sys - hatObsPadhiGramian sys =
      obsBilinearTerm sys 2 + obsPadhiPairTerm sys 2 1 + obsPadhiPairTerm sys 2 2 := by
    dsimp only [truncObsPadhiGramian, hatObsPadhiGramian]; abel
  rw [hsub]
  exact ((posSemidef_obsBilinearTerm hA 2).add (posSemidef_obsPadhiPairTerm hA 2 1)).add
    (posSemidef_obsPadhiPairTerm hA 2 2)

end TruncatedObsAltAndLoewner

/-! ### 6. Input Rescaling and Heat-Equation Output Inequality -/

section InputRescalingAndHeatInequality

universe u v

/-- Input-rescaled BQO system `(A, γ B, C, γ N, M)` corresponding to `u ↦ γ⁻¹ u`. -/
def System.rescaleInput {n m p : Type*} (sys : System n m p) (γ : ℝ) : System n m p where
  A := sys.A
  B := γ • sys.B
  C := sys.C
  N k := γ • sys.N k
  M := sys.M

/-- Input rescaling leaves `System.IsSymmOutput` invariant. -/
theorem System.isSymmOutput_rescaleInput {n m p : Type*} {sys : System n m p}
    (hSymm : sys.IsSymmOutput) (γ : ℝ) : (sys.rescaleInput γ).IsSymmOutput := hSymm

/-- For `γ ≠ 0`, the rescaled system evaluated at `γ⁻¹ • u` has the exact same state vector field
as `sys` evaluated at `u`. -/
theorem System.stateRHS_rescaleInput {n m p : Type*} [Fintype n] [Fintype m]
    (sys : System n m p) {γ : ℝ} (hγ : γ ≠ 0) (u : m → ℝ) (x : n → ℝ) :
    (sys.rescaleInput γ).stateRHS (γ⁻¹ • u) x = sys.stateRHS u x := by
  ext i
  change (sys.A *ᵥ x + (∑ k : m, (γ⁻¹ * u k) • ((γ • sys.N k) *ᵥ x)) +
      (γ • sys.B) *ᵥ (γ⁻¹ • u)) i =
    (sys.A *ᵥ x + (∑ k : m, u k • (sys.N k *ᵥ x)) + sys.B *ᵥ u) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Finset.sum_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hγ]
  · field_simp [hγ]

variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Rescaled reachability Lyapunov equation:
`A \tilde{P} + \tilde{P} Aᵀ + γ² ∑ k, N_k \tilde{P} N_kᵀ + γ² B Bᵀ = 0`. -/
theorem reachGramian_rescaleInput_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (γ : ℝ) (hP : ExistsReachGramian (sys.rescaleInput γ)) :
    sys.A * reachGramian (sys.rescaleInput γ) + reachGramian (sys.rescaleInput γ) * sys.Aᵀ +
      γ ^ 2 • (∑ k : m, sys.N k * reachGramian (sys.rescaleInput γ) * (sys.N k)ᵀ) +
      γ ^ 2 • (sys.B * sys.Bᵀ) = 0 := by
  have h := reachGramian_lyapunov (sys := sys.rescaleInput γ) hA hP
  have hN : (∑ k : m, (sys.rescaleInput γ).N k * reachGramian (sys.rescaleInput γ) *
        ((sys.rescaleInput γ).N k)ᵀ) =
      γ ^ 2 • ∑ k : m, sys.N k * reachGramian (sys.rescaleInput γ) * (sys.N k)ᵀ := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [System.rescaleInput, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, sq]
  have hB : (sys.rescaleInput γ).B * (sys.rescaleInput γ).Bᵀ = γ ^ 2 • (sys.B * sys.Bᵀ) := by
    simp only [System.rescaleInput, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, sq]
  rwa [hN, hB] at h

variable [Fintype p] [DecidableEq p]

/-- Rescaled standard observability Lyapunov equation:
`Aᵀ \tilde{Q}^S + \tilde{Q}^S A + γ² ∑ k, N_kᵀ \tilde{Q}^S N_k + ∑ j, M_j \tilde{P} M_j + Cᵀ C = 0`.
-/
theorem obsStdGramian_rescaleInput_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) (γ : ℝ) (hP : ExistsReachGramian (sys.rescaleInput γ))
    (hQS : ExistsObsStdGramian (sys.rescaleInput γ)) :
    sys.Aᵀ * obsStdGramian (sys.rescaleInput γ) + obsStdGramian (sys.rescaleInput γ) * sys.A +
      γ ^ 2 • (∑ k : m, (sys.N k)ᵀ * obsStdGramian (sys.rescaleInput γ) * sys.N k) +
      (∑ j : p, sys.M j * reachGramian (sys.rescaleInput γ) * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  have h := obsStdGramian_lyapunov_of_isSymmOutput (sys := sys.rescaleInput γ) hA hSymm hP hQS
  have hN : (∑ k : m, ((sys.rescaleInput γ).N k)ᵀ * obsStdGramian (sys.rescaleInput γ) *
        (sys.rescaleInput γ).N k) =
      γ ^ 2 • ∑ k : m, (sys.N k)ᵀ * obsStdGramian (sys.rescaleInput γ) * sys.N k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [System.rescaleInput, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, sq]
  rwa [hN] at h

/-- Rescaled alternative observability Lyapunov equation:
`Aᵀ \tilde{Q}^A + \tilde{Q}^A A + ∑ j, M_j \tilde{P} M_j + Cᵀ C = 0`. -/
theorem obsAltGramian_rescaleInput_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) (γ : ℝ) (hP : ExistsReachGramian (sys.rescaleInput γ))
    (hQA : ExistsObsAltGramian (sys.rescaleInput γ)) :
    sys.Aᵀ * obsAltGramian (sys.rescaleInput γ) + obsAltGramian (sys.rescaleInput γ) * sys.A +
      (∑ j : p, sys.M j * reachGramian (sys.rescaleInput γ) * sys.M j) + sys.Cᵀ * sys.C = 0 :=
  obsAltGramian_lyapunov_of_isSymmOutput (sys := sys.rescaleInput γ) hA hSymm hP hQA

/-- For any `k ≥ 1` and `x : Fin (k ^ 2) → ℝ`, the all-ones quadratic output
`(1/k⁴) xᵀ 𝟏_{k²} x` is bounded above by the scaled identity quadratic output
`(1/k²) xᵀ I_{k²} x`. -/
theorem heatQuadraticOutput_le {k : ℕ} (hk : 1 ≤ k) (x : Fin (k ^ 2) → ℝ) :
    x ⬝ᵥ (((1 / (k : ℝ) ^ 4) • Matrix.of (fun (_ _ : Fin (k ^ 2)) ↦ (1 : ℝ))) *ᵥ x) ≤
      x ⬝ᵥ (((1 / (k : ℝ) ^ 2) • (1 : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) ℝ)) *ᵥ x) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hL : x ⬝ᵥ (((1 / (k : ℝ) ^ 4) • Matrix.of (fun (_ _ : Fin (k ^ 2)) ↦ (1 : ℝ))) *ᵥ x) =
      (1 / (k : ℝ) ^ 4) * (∑ i : Fin (k ^ 2), x i) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hR : x ⬝ᵥ (((1 / (k : ℝ) ^ 2) • (1 : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) ℝ)) *ᵥ x) =
      (1 / (k : ℝ) ^ 2) * ∑ i : Fin (k ^ 2), (x i) ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, sq]
  rw [hL, hR]
  have hcs : (∑ i : Fin (k ^ 2), x i) ^ 2 ≤ (k : ℝ) ^ 2 * ∑ i : Fin (k ^ 2), (x i) ^ 2 := by
    simpa [Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (k ^ 2)))) (f := x)
  have hscale : (1 / (k : ℝ) ^ 4) * (∑ i : Fin (k ^ 2), x i) ^ 2 ≤
      (1 / (k : ℝ) ^ 4) * ((k : ℝ) ^ 2 * ∑ i : Fin (k ^ 2), (x i) ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsimp : (1 / (k : ℝ) ^ 4) * ((k : ℝ) ^ 2 * ∑ i : Fin (k ^ 2), (x i) ^ 2) =
      (1 / (k : ℝ) ^ 2) * ∑ i : Fin (k ^ 2), (x i) ^ 2 := by
    field_simp [ne_of_gt hkpos]
  linarith

end InputRescalingAndHeatInequality

end Papers.arxiv_2507_03684

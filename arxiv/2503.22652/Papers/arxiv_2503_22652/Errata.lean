module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Matrix.Sqrt
public import Papers.arxiv_2503_22652.Chebyshev
public import Papers.arxiv_2503_22652.SubspaceAngle

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Statement Discrepancies and Counterexamples for Inexact ChFSI and R-ChFSI

This module formalizes counterexamples to printed discrepancies in `arXiv:2503.22652v5` (and
earlier `v1` preprint typos resolved in `v5`) on canonical real `Matrix` and `EuclideanSpace`
carriers (`Fin 3`, $n = 1, k = 2$) satisfying all standing and local assumptions of the paper:

1. **Printed `σ_{k+1}` recurrence (`arXiv:2503.22652v1`, `eqn:ChFSIrecurrence`, fixed in `v5`)**:
   `printedChebSigma` and `printedChfsiIter` implement the `v1` formula
   $\sigma_{k+1} = 1 / (\sigma_k - 2 / \sigma_1)$, and
   `errata_eqn_ChFSIrecurrence_sigma_counterexample` shows that on `Fin 3` with
   `A = diag(0, 1, 3)`, `B = I`, `X = [3/5; 4/5; 0]`, `a_low = 0 = λ_1`, `λ_T = 1 = λ_2`,
   `λ_max = 3 = λ_3`, the degree-2 iterate has `(0, 0)` entry `-3/5` whereas $(C_2(H) X)_{0,0} =
   3/5$.
2. **Swapped return register (`arXiv:2503.22652v1`, `alg:chebFilt`, fixed in `v5`)**:
   `printedAlgChebFilt` models the `v1` loop returning `X` after `swap(X, Y)`, and
   `errata_alg_chebFilt_return_counterexample` shows on `Fin 3` (`A = diag(0, 1, 3)`, `B = I`,
   `X = [3/5; 4/5; 0]`, `a_low = 0 = λ_1`, `λ_T = 1 = λ_2`, `λ_max = 3 = λ_3`) that for both
   `p = 1` and `p = 2` it returns $Y_{p-1}$ rather than $Y_p = C_p(H) X$.
3. **Missing $B^{\pm 1/2}$ metric factors (`arXiv:2503.22652v5`, Lemma A.4 `lem:TwoNormBound`)**:
   `errata_lem_TwoNormBound_counterexample` constructs a `B`-orthonormal trial vector on `Fin 3`
   with `A = diag(1/10000, 2, 4)` and `B = diag(1/10000, 1, 1)` where
   $\|R^{(i)}\| \ge 192 / 5 > 32 / 5 = 2 \|H\| \sin \angle(\mathcal{S}^{(i)}, \mathcal{S})$.
4. **Converse direction in Theorem 3.5 (`v5`) and omitted $\zeta = \|D^{-1} - B^{-1}\|$ term in
`v1`**:
   `printedInexactRChFSIIter` implements `eqn:rChFSIrecurrenceMP` together with
   $\underline{Y}_k^{(i)} = D^{-1} \underline{Z}_k^{(i)} + X^{(i)} \Lambda_k^{(i)}$;
   `errata_thm_rChFSI_not_necessary_counterexample` proves on `Fin 3` (`A = diag(0, 1, 3)`, `B = I`,
   `X = [4/5; 3/5; 0]`, `a_low = 0 = λ_1`, `λ_T = 1 = λ_2`, `λ_max = 3 = λ_3`) that the inequality
   in Theorem 3.5 (`v5`) is not necessary (when $\gamma_m = 1$ and $D = B = I$ with exact
   products), and `errata_thm_rChFSI_missing_zeta_counterexample` records that the `v1` statement
   (which omitted $\zeta \tilde{\eta}_p$) was not sufficient when $\gamma_m = 0$ and
   $D = \mathrm{diag}(1, 1/100, 1) \ne B$.

## Main declarations

* `Papers.«arxiv-2503.22652».printedChebSigma`, `Papers.«arxiv-2503.22652».printedChfsiIter`,
  `Papers.«arxiv-2503.22652».errata_eqn_ChFSIrecurrence_sigma_counterexample`.
* `Papers.«arxiv-2503.22652».printedAlgChebFiltStep`,
  `Papers.«arxiv-2503.22652».printedAlgChebFilt`,
  `Papers.«arxiv-2503.22652».errata_alg_chebFilt_return_counterexample`.
* `Papers.«arxiv-2503.22652».errata_lem_TwoNormBound_counterexample`.
* `Papers.«arxiv-2503.22652».printedRChFSILamIter`,
  `Papers.«arxiv-2503.22652».printedInexactRChFSIZIter`,
  `Papers.«arxiv-2503.22652».printedInexactRChFSIIter`,
  `Papers.«arxiv-2503.22652».errata_thm_rChFSI_missing_zeta_counterexample`,
  `Papers.«arxiv-2503.22652».errata_thm_rChFSI_not_necessary_counterexample`.

## Source correspondence

Formalizes counterexamples to printed discrepancies in `arXiv:2503.22652v5` and earlier `v1`
preprint typos resolved in `v5`:
* Section 2.1, `eqn:ChFSIrecurrence` (`arXiv:2503.22652v1`; fixed in `v5`): `printedChebSigma`,
  `printedChfsiIter`, `errata_eqn_ChFSIrecurrence_sigma_counterexample`.
* Section 2.1, `alg:chebFilt` (`arXiv:2503.22652v1`; fixed in `v5`): `printedAlgChebFiltStep`,
  `printedAlgChebFilt`, `errata_alg_chebFilt_return_counterexample`.
* Appendix A, Lemma A.4 (`lem:TwoNormBound`, `arXiv:2503.22652v5`):
  `errata_lem_TwoNormBound_counterexample`.
* Section 3.2.2, `eqn:rChFSIrecurrenceMP` and Theorem 3.5 (`arXiv:2503.22652v5`, and `v1`
  missing-$\zeta$ variant): `printedRChFSILamIter`, `printedInexactRChFSIZIter`,
  `printedInexactRChFSIIter`, `errata_thm_rChFSI_missing_zeta_counterexample`,
  `errata_thm_rChFSI_not_necessary_counterexample`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2503_22652

/-! ### Private spectral, diagonal, and `Fin 3` principal-angle helpers -/

section Helpers

private lemma cfcSqrt_diagonal {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ √(d i)) := by
  have h1 : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ Matrix.diagonal d :=
    Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_diagonal_iff.2 hd)
  have h2 : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ Matrix.diagonal (fun i ↦ √(d i)) :=
    Matrix.nonneg_iff_posSemidef.2
      (Matrix.posSemidef_diagonal_iff.2 fun i ↦ Real.sqrt_nonneg (d i))
  refine (CFC.sqrt_eq_iff (Matrix.diagonal d) (Matrix.diagonal (fun i ↦ √(d i))) h1 h2).2 ?_
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (hd i)

private lemma inv_diagonal_of_ne_zero {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i)]

private lemma isUnit_diagonal_of_ne_zero {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) :=
  Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ isUnit_iff_ne_zero.2 (hd i))

private lemma aeval_diagonal {m : ℕ} (d : Fin m → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  have hU : (1 : Matrix (Fin m) (Fin m) ℝ) ∈ Matrix.unitaryGroup (Fin m) ℝ :=
    Matrix.mem_unitaryGroup_iff.2 (by simp)
  simpa using aeval_conj_unitary hU d p

private lemma mat_ne_of_apply_ne {m n : ℕ} {M N : Matrix (Fin m) (Fin n) ℝ} (i : Fin m) (j : Fin n)
    (h : M i j ≠ N i j) : M ≠ N :=
  fun hEq ↦ h (congrFun (congrFun hEq i) j)

private lemma l2_opNorm_diagonal_eq_of_le {m : ℕ} (d : Fin m → ℝ) (i₀ : Fin m) (c : ℝ)
    (hc : c = |d i₀|) (hle : ∀ i, |d i| ≤ c) :
    ‖Matrix.diagonal d‖ = c := by
  rw [Matrix.l2_opNorm_diagonal]
  have hc0 : 0 ≤ c := hc ▸ abs_nonneg _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hc0).2 fun i ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using hle i
  · exact hc.trans_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i₀)

private lemma l2_opNorm_col_finTwo_eq_abs (M : Matrix (Fin 2) (Fin 1) ℝ) (h1 : M 1 0 = 0) :
    ‖M‖ = |M 0 0| := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
    change ‖M.toEuclideanLin v‖ ≤ |M 0 0| * ‖v‖
    have hv : ‖v‖ = |v.ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
    have hMv : ‖M.toEuclideanLin v‖ = |M 0 0| * |v.ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (M.toEuclideanLin v).ofLp 0 = M 0 0 * v.ofLp 0 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have h1' : (M.toEuclideanLin v).ofLp 1 = 0 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, h1]
      rw [h0, h1', norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs, abs_mul]
    rw [hMv, hv]
  · simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M 0 0

private lemma maxPrincipalAngle_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U₁ U₂ V₁ V₂ : Submodule ℝ E}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hV : V₁ = V₂) :
    U₁.maxPrincipalAngle V₁ = U₂.maxPrincipalAngle V₂ := by
  subst hU hV; rfl

private lemma blockTopId_one_two_eq :
    blockTopId (𝕜 := ℝ) 1 2 = Matrix.of ![![(1 : ℝ)], ![0], ![0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma blockBotId_one_two_eq :
    blockBotId (𝕜 := ℝ) 1 2 = Matrix.of ![![(0 : ℝ), 0], ![1, 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma tan_maxPrincipalAngle_finThree_col {X : Matrix (Fin 3) (Fin 1) ℝ}
    (hx0 : X 0 0 ≠ 0) (hx2 : X 2 0 = 0) :
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
    let SX : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin X)
    SX.maxPrincipalAngle S < Real.pi / 2 ∧
      Real.tan (SX.maxPrincipalAngle S) = |X 1 0| / |X 0 0| := by
  dsimp only
  have htop_eq : (blockTopId (𝕜 := ℝ) 1 2)ᴴ * X = Matrix.of ![![X 0 0]] := by
    ext i j; fin_cases i; fin_cases j
    rw [blockTopId_one_two_eq, Matrix.mul_apply, Fin.sum_univ_three]; simp
  have hbot_eq : (blockBotId (𝕜 := ℝ) 1 2)ᴴ * X = Matrix.of ![![X 1 0], ![X 2 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [blockBotId_one_two_eq, Matrix.mul_apply, Fin.sum_univ_three]; simp)
  have hunit : IsUnit ((blockTopId (𝕜 := ℝ) 1 2)ᴴ * X) := by
    rw [htop_eq]
    refine ⟨⟨Matrix.of ![![X 0 0]], Matrix.of ![![(X 0 0)⁻¹]], ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hx0]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, inv_mul_cancel₀ hx0]
  have hinv_eq : ((blockTopId (𝕜 := ℝ) 1 2)ᴴ * X)⁻¹ = Matrix.of ![![(X 0 0)⁻¹]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [htop_eq]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hx0]
  have hprod_eq : ((blockBotId (𝕜 := ℝ) 1 2)ᴴ * X) * ((blockTopId (𝕜 := ℝ) 1 2)ᴴ * X)⁻¹ =
      Matrix.of ![![X 1 0 * (X 0 0)⁻¹], ![0]] := by
    rw [hbot_eq, hinv_eq, hx2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hres := tan_maxPrincipalAngle_range_blockTopId (n := 1) (k := 2) hunit
  have hS_eq : LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := ℝ) 1 2)) =
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]])) := by
    rw [blockTopId_one_two_eq]
  have htan : Real.tan
      ((LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := ℝ) 1 2)))) =
      |X 1 0| / |X 0 0| := by
    rw [hres.2, hprod_eq, l2_opNorm_col_finTwo_eq_abs _ rfl]
    simp [abs_mul, div_eq_mul_inv]
  rw [maxPrincipalAngle_congr rfl hS_eq] at hres htan
  exact ⟨hres.1, htan⟩

private lemma maxPrincipalAngle_pos_of_tan_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U W : Submodule ℝ E}
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (htan : 0 < Real.tan (U.maxPrincipalAngle W)) :
    0 < U.maxPrincipalAngle W := by
  refine lt_of_le_of_ne (U.maxPrincipalAngle_nonneg W) fun heq ↦ ?_
  rw [← heq, Real.tan_zero] at htan
  exact lt_irrefl 0 htan

private lemma maxPrincipalAngle_lt_of_tan_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V W : Submodule ℝ E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hU : U.maxPrincipalAngle W < Real.pi / 2)
    (hV : V.maxPrincipalAngle W < Real.pi / 2)
    (htan : Real.tan (U.maxPrincipalAngle W) < Real.tan (V.maxPrincipalAngle W)) :
    U.maxPrincipalAngle W < V.maxPrincipalAngle W := by
  have hU_lo : -(Real.pi / 2) < U.maxPrincipalAngle W := by
    linarith [U.maxPrincipalAngle_nonneg W, Real.pi_pos]
  have hV_lo : -(Real.pi / 2) < V.maxPrincipalAngle W := by
    linarith [V.maxPrincipalAngle_nonneg W, Real.pi_pos]
  have h := Real.arctan_strictMono htan
  rwa [Real.arctan_tan hU_lo hU, Real.arctan_tan hV_lo hV] at h

private lemma cheb_T_one_nat :
    Polynomial.Chebyshev.T ℝ (1 : ℕ) = Polynomial.X := by
  exact_mod_cast Polynomial.Chebyshev.T_one ℝ

private lemma cheb_T_two_nat :
    Polynomial.Chebyshev.T ℝ (2 : ℕ) = 2 * Polynomial.X ^ 2 - 1 := by
  exact_mod_cast Polynomial.Chebyshev.T_two ℝ

private lemma diagZeroOneThree_props :
    let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    Monotone lam ∧ A.IsHermitian ∧ B.PosDef ∧ ghepOp B A = A ∧
      ‖ghepOp B A‖ = 3 ∧ CFC.sqrt B = 1 := by
  dsimp only
  let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hmono : Monotone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [lam]
    · exact le_rfl
    · norm_num
    · norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
    · norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hA : A.IsHermitian := Matrix.isHermitian_diagonal _
  have hB : B.PosDef := Matrix.PosDef.one
  have hH : ghepOp B A = A := by rw [ghepOp_def]; simp [B]
  have hH_norm : ‖ghepOp B A‖ = 3 := by
    rw [hH]
    exact l2_opNorm_diagonal_eq_of_le lam 2 3 (by norm_num [lam]) fun i ↦ by
      fin_cases i <;> norm_num [lam]
  have hB_sqrt : CFC.sqrt B = 1 := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![(1 : ℝ), 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [show B = Matrix.diagonal ![(1 : ℝ), 1, 1] from h1,
      cfcSqrt_diagonal _ (fun i ↦ by fin_cases i <;> norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact ⟨hmono, hA, hB, hH, hH_norm, hB_sqrt⟩

end Helpers

/-! ### Erratum 1: Sign inversion in the printed `σ_{k+1}` scaling recurrence -/

section Erratum1

/-- Scaling parameter sequence with reversed denominator sign `σ_{k+1} = 1 / (σ_k - 2 / σ_1)`
instead of `σ_{k+1} = 1 / (2 / σ_1 - σ_k)`. -/
def printedChebSigma (aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax)
  | k + 2 =>
      1 / (printedChebSigma aLow lamT lamMax (k + 1) -
        2 / printedChebSigma aLow lamT lamMax 1)

/-- Evaluation of `printedChebSigma` at `0`. -/
@[simp, grind =]
theorem printedChebSigma_zero (aLow lamT lamMax : ℝ) :
    printedChebSigma aLow lamT lamMax 0 = 0 := by
  simp [printedChebSigma]

/-- Evaluation of `printedChebSigma` at `1`. -/
@[simp, grind =]
theorem printedChebSigma_one (aLow lamT lamMax : ℝ) :
    printedChebSigma aLow lamT lamMax 1 =
      chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax) := by
  simp [printedChebSigma]

/-- Recurrence step of `printedChebSigma` at `k + 2`. -/
@[simp, grind =]
theorem printedChebSigma_succ_succ (aLow lamT lamMax : ℝ) (k : ℕ) :
    printedChebSigma aLow lamT lamMax (k + 2) =
      1 / (printedChebSigma aLow lamT lamMax (k + 1) -
        2 / printedChebSigma aLow lamT lamMax 1) :=
  printedChebSigma.eq_3 aLow lamT lamMax k

/-- Three-term Chebyshev subspace recurrence driven by `printedChebSigma`. -/
def printedChfsiIter {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) : ℕ → Matrix (Fin m) (Fin n) 𝕜
  | 0 => X
  | 1 =>
      (printedChebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X)
  | k + 2 =>
      (2 * printedChebSigma aLow lamT lamMax (k + 2) / chebHalfWidth lamT lamMax) •
          (H * printedChfsiIter H aLow lamT lamMax X (k + 1)) -
        (2 * printedChebSigma aLow lamT lamMax (k + 2) * chebCenter lamT lamMax /
          chebHalfWidth lamT lamMax) •
          printedChfsiIter H aLow lamT lamMax X (k + 1) -
        (printedChebSigma aLow lamT lamMax (k + 1) *
          printedChebSigma aLow lamT lamMax (k + 2)) •
          printedChfsiIter H aLow lamT lamMax X k

/-- Evaluation of `printedChfsiIter` at `0`. -/
@[simp, grind =]
theorem printedChfsiIter_zero {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) :
    printedChfsiIter H aLow lamT lamMax X 0 = X := rfl

/-- Evaluation of `printedChfsiIter` at `1`. -/
@[simp, grind =]
theorem printedChfsiIter_one {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) :
    printedChfsiIter H aLow lamT lamMax X 1 =
      (printedChebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X) := rfl

/-- Recurrence step of `printedChfsiIter` at `k + 2`. -/
@[simp, grind =]
theorem printedChfsiIter_succ_succ {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    printedChfsiIter H aLow lamT lamMax X (k + 2) =
      (2 * printedChebSigma aLow lamT lamMax (k + 2) / chebHalfWidth lamT lamMax) •
          (H * printedChfsiIter H aLow lamT lamMax X (k + 1)) -
        (2 * printedChebSigma aLow lamT lamMax (k + 2) * chebCenter lamT lamMax /
          chebHalfWidth lamT lamMax) •
          printedChfsiIter H aLow lamT lamMax X (k + 1) -
        (printedChebSigma aLow lamT lamMax (k + 1) *
          printedChebSigma aLow lamT lamMax (k + 2)) •
          printedChfsiIter H aLow lamT lamMax X k := rfl

/-- **Counterexample to the reversed-sign `σ_{k+1}` recurrence**: on `Fin 3` (`n = 1, k = 2`) with
`A = diag(0, 1, 3)`, `B = I`, `X = [3/5; 4/5; 0]`, `a_low = 0 = λ_1`, `λ_T = 1 = λ_2`, and
`λ_max = 3 = λ_3`, all standing spectral and subspace assumptions hold (`0 < θ_0 < π / 2`), yet
the degree-2 iterate `printedChfsiIter` disagrees with `C_2(H) X`. -/
theorem errata_eqn_ChFSIrecurrence_sigma_counterexample :
    let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![4 / 5], ![0]]
    let aLow : ℝ := lam 0
    let lamT : ℝ := lam 1
    let lamMax : ℝ := lam 2
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
    let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    Monotone lam ∧ A.IsHermitian ∧ B.PosDef ∧ Xᴴ * B * X = 1 ∧
      aLow ≤ lam 0 ∧ lam 0 < lamT ∧ lam 1 ≤ lamT ∧ lamT < lamMax ∧ (∀ i, lam i ≤ lamMax) ∧
      0 < S₀.maxPrincipalAngle S ∧ S₀.maxPrincipalAngle S < Real.pi / 2 ∧
      printedChfsiIter (ghepOp B A) aLow lamT lamMax X 2 ≠
        Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 2) * X := by
  dsimp only
  let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![4 / 5], ![0]]
  let aLow : ℝ := lam 0
  let lamT : ℝ := lam 1
  let lamMax : ℝ := lam 2
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
  obtain ⟨hmono, hA, hB, hH, _, hB_sqrt⟩ := diagZeroOneThree_props
  have hXBX : Xᴴ * B * X = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [X, B, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hS₀_eq : S₀ = LinearMap.range (Matrix.toEuclideanLin X) := by
    dsimp only [S₀]; rw [hB_sqrt, Matrix.one_mul]
  have hang₀ := tan_maxPrincipalAngle_finThree_col (X := X)
    (by change (3 / 5 : ℝ) ≠ 0; norm_num) rfl
  have htan₀ : Real.tan (S₀.maxPrincipalAngle S) = 4 / 3 := by
    rw [maxPrincipalAngle_congr hS₀_eq rfl, hang₀.2]
    change |(4 / 5 : ℝ)| / |(3 / 5 : ℝ)| = 4 / 3; norm_num
  have hθ₀_lt : S₀.maxPrincipalAngle S < Real.pi / 2 := by
    rw [maxPrincipalAngle_congr hS₀_eq rfl]; exact hang₀.1
  have hθ₀_pos : 0 < S₀.maxPrincipalAngle S :=
    maxPrincipalAngle_pos_of_tan_pos (by rw [htan₀]; norm_num)
  have hc : chebCenter lamT lamMax = 2 := by rw [chebCenter_def]; norm_num [lamT, lamMax, lam]
  have he : chebHalfWidth lamT lamMax = 1 := by
    rw [chebHalfWidth_def]; norm_num [lamT, lamMax, lam]
  have hσ₁ : printedChebSigma aLow lamT lamMax 1 = -1 / 2 := by
    rw [printedChebSigma_one, hc, he]; norm_num [aLow, lam]
  have hσ₂ : printedChebSigma aLow lamT lamMax 2 = 2 / 7 := by
    rw [printedChebSigma_succ_succ, hσ₁]; norm_num
  have hY₁_00 : printedChfsiIter (ghepOp B A) aLow lamT lamMax X 1 0 0 = 3 / 5 := by
    rw [printedChfsiIter_one, hH, hσ₁, hc, he]
    simp [X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_eq_diagonal]
    norm_num
  have hHY₁_00 : (ghepOp B A * printedChfsiIter (ghepOp B A) aLow lamT lamMax X 1) 0 0 = 0 := by
    rw [hH, Matrix.mul_apply, Fin.sum_univ_three]; simp
  have hY₂_00 : printedChfsiIter (ghepOp B A) aLow lamT lamMax X 2 0 0 = -(3 / 5) := by
    rw [printedChfsiIter_succ_succ, printedChfsiIter_zero]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hσ₁, hσ₂, hc, he, hY₁_00, hHY₁_00]
    have hX00 : X 0 0 = 3 / 5 := rfl
    rw [hX00]; norm_num
  have hexact_00 :
      (Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 2) * X) 0 0 = 3 / 5 := by
    rw [hH]
    change (Polynomial.aeval (Matrix.diagonal lam)
      (scaledChebPoly aLow lamT lamMax 2) * X) 0 0 = 3 / 5
    rw [aeval_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
    have hne01 : (0 : Fin 3) ≠ 1 := by decide
    have hne02 : (0 : Fin 3) ≠ 2 := by decide
    have hX00 : X 0 0 = 3 / 5 := rfl
    simp only [Matrix.diagonal_apply, ↓reduceIte, hne01, hne02, zero_mul, add_zero,
      eval_scaledChebPoly, chebAffineScalar_def, hc, he, cheb_T_two_nat, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hX00]
    norm_num [aLow, lam]
  refine ⟨hmono, hA, hB, hXBX, le_rfl, by norm_num [lamT, lam], le_rfl,
    by norm_num [lamT, lamMax, lam], fun i ↦ by fin_cases i <;> norm_num [lamMax, lam],
    hθ₀_pos, hθ₀_lt, mat_ne_of_apply_ne 0 0 ?_⟩
  rw [hY₂_00, hexact_00]; norm_num

end Erratum1

/-! ### Erratum 2: Swapped return register in the two-register Chebyshev filter -/

section Erratum2

/-- Single loop-body step updating `(X, Y, σ)` via `σ₂ ← 1 / (γ - σ)`,
`X ← (2 σ₂ / e) H Y - (2 σ₂ c / e) Y - σ σ₂ X`, `swap(X, Y)`, and `σ ← σ₂`. -/
def printedAlgChebFiltStep {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (e c γ : ℝ)
    (state : Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin n) 𝕜 × ℝ) :
    Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin n) 𝕜 × ℝ :=
  (state.2.1,
    (2 * (1 / (γ - state.2.2)) / e) • (H * state.2.1) -
      (2 * (1 / (γ - state.2.2)) * c / e) • state.2.1 -
      (state.2.2 * (1 / (γ - state.2.2))) • state.1,
    1 / (γ - state.2.2))

/-- Definitional expansion of `printedAlgChebFiltStep`. -/
theorem printedAlgChebFiltStep_def {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (e c γ : ℝ)
    (state : Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin n) 𝕜 × ℝ) :
    printedAlgChebFiltStep H e c γ state =
      (state.2.1,
        (2 * (1 / (γ - state.2.2)) / e) • (H * state.2.1) -
          (2 * (1 / (γ - state.2.2)) * c / e) • state.2.1 -
          (state.2.2 * (1 / (γ - state.2.2))) • state.1,
        1 / (γ - state.2.2)) := rfl

/-- Two-register Chebyshev filter loop executing `p - 1` iterations with `swap(X, Y)` and
returning the first register `X`. -/
def printedAlgChebFilt {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (p : ℕ) : Matrix (Fin m) (Fin n) 𝕜 :=
  let e := chebHalfWidth lamT lamMax
  let c := chebCenter lamT lamMax
  let σ₁ := e / (aLow - c)
  let γ := 2 / σ₁
  let Y₀ := X
  let Y₁ := (σ₁ / e) • ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) c) * X)
  (Nat.iterate (printedAlgChebFiltStep H e c γ) (p - 1) (Y₀, Y₁, σ₁)).1

/-- Definitional expansion of `printedAlgChebFilt`. -/
theorem printedAlgChebFilt_def {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (p : ℕ) :
    printedAlgChebFilt H aLow lamT lamMax X p =
      (Nat.iterate
        (printedAlgChebFiltStep H (chebHalfWidth lamT lamMax) (chebCenter lamT lamMax)
          (2 / (chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax))))
        (p - 1)
        (X,
          ((chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax)) /
            chebHalfWidth lamT lamMax) •
            ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X),
          chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax))).1 := rfl

/-- At `p = 1`, `printedAlgChebFilt` executes `0` loop iterations and returns `X`. -/
@[simp, grind =]
theorem printedAlgChebFilt_one {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) :
    printedAlgChebFilt H aLow lamT lamMax X 1 = X := rfl

/-- **Counterexample to returning register `X` after `swap(X, Y)`**: on `Fin 3` (`n = 1, k = 2`)
with `A = diag(0, 1, 3)`, `B = I`, `X = [3/5; 4/5; 0]`, `a_low = 0 = λ_1`, `λ_T = 1 = λ_2`, and
`λ_max = 3 = λ_3`, `printedAlgChebFilt` returns `Y_{p-1}` instead of `Y_p = C_p(H) X`, failing
both at `p = 1` (`4/5 ≠ 2/5` in row `1`) and at `p = 2` (`2/5 ≠ 4/35` in row `1`). -/
theorem errata_alg_chebFilt_return_counterexample :
    let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![4 / 5], ![0]]
    let aLow : ℝ := lam 0
    let lamT : ℝ := lam 1
    let lamMax : ℝ := lam 2
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
    let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    Monotone lam ∧ A.IsHermitian ∧ B.PosDef ∧ Xᴴ * B * X = 1 ∧
      aLow ≤ lam 0 ∧ lam 0 < lamT ∧ lam 1 ≤ lamT ∧ lamT < lamMax ∧ (∀ i, lam i ≤ lamMax) ∧
      0 < S₀.maxPrincipalAngle S ∧ S₀.maxPrincipalAngle S < Real.pi / 2 ∧
      printedAlgChebFilt (ghepOp B A) aLow lamT lamMax X 1 ≠
        Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 1) * X ∧
      printedAlgChebFilt (ghepOp B A) aLow lamT lamMax X 2 ≠
        Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 2) * X := by
  dsimp only
  let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![4 / 5], ![0]]
  let aLow : ℝ := lam 0
  let lamT : ℝ := lam 1
  let lamMax : ℝ := lam 2
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
  obtain ⟨hmono, hA, hB, hH, _, hB_sqrt⟩ := diagZeroOneThree_props
  have hXBX : Xᴴ * B * X = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [X, B, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hS₀_eq : S₀ = LinearMap.range (Matrix.toEuclideanLin X) := by
    dsimp only [S₀]; rw [hB_sqrt, Matrix.one_mul]
  have hang₀ := tan_maxPrincipalAngle_finThree_col (X := X)
    (by change (3 / 5 : ℝ) ≠ 0; norm_num) rfl
  have htan₀ : Real.tan (S₀.maxPrincipalAngle S) = 4 / 3 := by
    rw [maxPrincipalAngle_congr hS₀_eq rfl, hang₀.2]
    change |(4 / 5 : ℝ)| / |(3 / 5 : ℝ)| = 4 / 3; norm_num
  have hθ₀_lt : S₀.maxPrincipalAngle S < Real.pi / 2 := by
    rw [maxPrincipalAngle_congr hS₀_eq rfl]; exact hang₀.1
  have hθ₀_pos : 0 < S₀.maxPrincipalAngle S :=
    maxPrincipalAngle_pos_of_tan_pos (by rw [htan₀]; norm_num)
  have hc : chebCenter lamT lamMax = 2 := by rw [chebCenter_def]; norm_num [lamT, lamMax, lam]
  have he : chebHalfWidth lamT lamMax = 1 := by
    rw [chebHalfWidth_def]; norm_num [lamT, lamMax, lam]
  have hX10 : X 1 0 = 4 / 5 := rfl
  have hne10 : (1 : Fin 3) ≠ 0 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hexact1_10 :
      (Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 1) * X) 1 0 = 2 / 5 := by
    rw [hH]
    change (Polynomial.aeval (Matrix.diagonal lam)
      (scaledChebPoly aLow lamT lamMax 1) * X) 1 0 = 2 / 5
    rw [aeval_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.diagonal_apply, ↓reduceIte, hne10, hne12, zero_mul, zero_add, add_zero,
      eval_scaledChebPoly, chebAffineScalar_def, hc, he, cheb_T_one_nat, Polynomial.eval_X, hX10]
    norm_num [aLow, lam]
  have hexact2_10 :
      (Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 2) * X) 1 0 = 4 / 35 := by
    rw [hH]
    change (Polynomial.aeval (Matrix.diagonal lam)
      (scaledChebPoly aLow lamT lamMax 2) * X) 1 0 = 4 / 35
    rw [aeval_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.diagonal_apply, ↓reduceIte, hne10, hne12, zero_mul, zero_add, add_zero,
      eval_scaledChebPoly, chebAffineScalar_def, hc, he, cheb_T_two_nat, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hX10]
    norm_num [aLow, lam]
  have hne1 : printedAlgChebFilt (ghepOp B A) aLow lamT lamMax X 1 ≠
      Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 1) * X := by
    refine mat_ne_of_apply_ne 1 0 ?_
    rw [printedAlgChebFilt_one, hX10, hexact1_10]; norm_num
  have hne2 : printedAlgChebFilt (ghepOp B A) aLow lamT lamMax X 2 ≠
      Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 2) * X := by
    refine mat_ne_of_apply_ne 1 0 ?_
    rw [printedAlgChebFilt_def]
    change (((chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax)) /
      chebHalfWidth lamT lamMax) •
      ((ghepOp B A - algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) (chebCenter lamT lamMax)) * X)) 1 0 ≠
      (Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax 2) * X) 1 0
    rw [hexact2_10, hc, he, hH]
    simp [X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_eq_diagonal]
    norm_num [aLow, lam]
  exact ⟨hmono, hA, hB, hXBX, le_rfl, by norm_num [lamT, lam], le_rfl,
    by norm_num [lamT, lamMax, lam], fun i ↦ by fin_cases i <;> norm_num [lamMax, lam],
    hθ₀_pos, hθ₀_lt, hne1, hne2⟩

end Erratum2

/-! ### Erratum 3: Omitted `B^{±1/2}` metric factors in the generalized residual bound -/

section Erratum3

/-- **Counterexample to omitting `B^{±1/2}` metric factors in the residual norm bound**: on `Fin 3`
(`n = 1, k = 2`) with `A = diag(1/10000, 2, 4)`, `B = diag(1/10000, 1, 1)`, `X = [60; 4/5; 0]`,
and `Lam = Xᴴ A X`, `X` is `B`-orthonormal (`Xᴴ B X = 1`) and `H_hat = diag(1, 2, 4)` has wanted
eigenspace `S = span{[1; 0; 0]}`, yet
`‖H X - X Lam‖ ≥ 192 / 5 > 32 / 5 = 2 ‖H‖ sin ∠(S^{(i)}, S)`. -/
theorem errata_lem_TwoNormBound_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 / 10000 : ℝ), 2, 4]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 / 10000 : ℝ), 1, 1]
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(60 : ℝ)], ![4 / 5], ![0]]
    let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
    let Si : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    A.IsHermitian ∧ B.PosDef ∧ Xᴴ * B * X = 1 ∧
      (Xᴴ * A * X) * 1 = (Xᴴ * B * X) * 1 * Lam ∧
      transformedHermitian B A = Matrix.diagonal ![(1 : ℝ), 2, 4] ∧
      2 * ‖ghepOp B A‖ * Real.sin (Si.maxPrincipalAngle S) = 32 / 5 ∧
      192 / 5 ≤ ‖ghepOp B A * X - X * Lam‖ ∧
      ‖ghepOp B A * X - X * Lam‖ > 2 * ‖ghepOp B A‖ * Real.sin (Si.maxPrincipalAngle S) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 / 10000 : ℝ), 2, 4]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 / 10000 : ℝ), 1, 1]
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(60 : ℝ)], ![4 / 5], ![0]]
  let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
  let U₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0], ![0]]
  let Uperp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0], ![0, 1]]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.range (Matrix.toEuclideanLin U₁)
  let Si : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
  have hA : A.IsHermitian := Matrix.isHermitian_diagonal _
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  have hXBX : Xᴴ * B * X = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [X, B, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hRR : (Xᴴ * A * X) * 1 = (Xᴴ * B * X) * 1 * Lam := by
    rw [hXBX, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have hB_sqrt : CFC.sqrt B = Matrix.diagonal ![(1 / 100 : ℝ), 1, 1] := by
    rw [cfcSqrt_diagonal _ (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i
    · have h100 : √(10000 : ℝ) = 100 := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [h100]
    · simp
    · simp
  have hHhat : transformedHermitian B A = Matrix.diagonal ![(1 : ℝ), 2, 4] := by
    have hB_sqrt_ne : ∀ i : Fin 3, ![(1 / 100 : ℝ), 1, 1] i ≠ 0 := fun i ↦ by
      fin_cases i <;> norm_num
    rw [transformedHermitian_def, hB_sqrt, inv_diagonal_of_ne_zero hB_sqrt_ne,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num [A]
  have hH : ghepOp B A = Matrix.diagonal ![(1 : ℝ), 2, 4] := by
    have hB_ne : ∀ i : Fin 3, ![(1 / 10000 : ℝ), 1, 1] i ≠ 0 := fun i ↦ by
      fin_cases i <;> norm_num
    rw [ghepOp_def]; simp only [B]
    rw [inv_diagonal_of_ne_zero hB_ne, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num [A]
  have hH_norm : ‖ghepOp B A‖ = 4 := by
    rw [hH]
    exact l2_opNorm_diagonal_eq_of_le ![(1 : ℝ), 2, 4] 2 4 (by norm_num) fun i ↦ by
      fin_cases i <;> norm_num
  let Yhat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![4 / 5], ![0]]
  let Yperp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![-(4 / 5 : ℝ), 0], ![3 / 5, 0], ![0, 1]]
  have hBX_eq : CFC.sqrt B * X = Yhat := by
    rw [hB_sqrt]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply];
       dsimp [X, Yhat]; norm_num)
  have hYhat : Yhatᴴ * Yhat = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_three,
      Matrix.one_apply, ↓reduceIte]
    dsimp [Yhat]; norm_num
  have hU₁ : U₁ᴴ * U₁ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hYp : Yperpᴴ * Yperp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_three,
        Matrix.one_apply];
       dsimp [Yperp]; norm_num)
  have hUp : Uperpᴴ * Uperp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Uperp, Matrix.mul_apply, Fin.sum_univ_three]
  have hY_comp : Yhat * Yhatᴴ + Yperp * Yperpᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.one_apply];
       dsimp [Yhat, Yperp]; norm_num)
  have hU_comp : U₁ * U₁ᴴ + Uperp * Uperpᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.one_apply];
       dsimp [U₁, Uperp]; norm_num)
  have hsin : Real.sin (Si.maxPrincipalAngle S) = 4 / 5 := by
    have hSi_eq : Si = LinearMap.range (Matrix.toEuclideanLin Yhat) := by
      dsimp only [Si]; rw [hBX_eq]
    rw [maxPrincipalAngle_congr hSi_eq rfl]
    have h := (sin_maxPrincipalAngle_range_eq_l2OpNorm_conjTranspose_mul
      hYhat hU₁ hYp hUp hY_comp hU_comp).1
    rw [h]
    have hprod : Uperpᴴ * Yhat = Matrix.of ![![(4 / 5 : ℝ)], ![0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Uperp, Yhat, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hprod, l2_opNorm_col_finTwo_eq_abs _ rfl]; norm_num
  have hrhs : 2 * ‖ghepOp B A‖ * Real.sin (Si.maxPrincipalAngle S) = 32 / 5 := by
    rw [hH_norm, hsin]; norm_num
  have hLam_00 : Lam 0 0 = 41 / 25 := by
    dsimp only [Lam]; simp [X, A, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hR_00 : (ghepOp B A * X - X * Lam) 0 0 = -(192 / 5) := by
    rw [hH, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_one]
    have hX00 : X 0 0 = 60 := rfl
    have hX10 : X 1 0 = 4 / 5 := rfl
    have hX20 : X 2 0 = 0 := rfl
    simp only [Matrix.diagonal_apply, ↓reduceIte, hLam_00, hX00, hX10, hX20, Matrix.cons_val_zero]
    norm_num
  have hlhs : 192 / 5 ≤ ‖ghepOp B A * X - X * Lam‖ := by
    have h := Matrix.norm_apply_le_l2_opNorm (ghepOp B A * X - X * Lam) 0 0
    rw [hR_00, Real.norm_eq_abs] at h
    linarith [abs_neg (192 / 5 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 192 / 5)]
  exact ⟨hA, hB, hXBX, hRR, hHhat, hrhs, hlhs, by linarith⟩

end Erratum3

/-! ### Erratum 4: Converse direction and omitted `ζ = ‖D⁻¹ - B⁻¹‖` term -/

section Erratum4

/-- Eigenvalue-matrix recurrence `Λ_k^{(i)}` with `Λ_0 = I`, `Λ_1 = (σ_1 / e) (Λ - c I)`, and
`Λ_{k+2} = a_{k+1} Λ_{k+1} Λ + b_{k+1} Λ_{k+1} + c_{k+1} Λ_k`. -/
def printedRChFSILamIter {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) 𝕜
  | 0 => 1
  | 1 =>
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        (Lam - algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) (chebCenter lamT lamMax))
  | k + 2 =>
      chebRecCoeffA aLow lamT lamMax (k + 1) •
          (printedRChFSILamIter Lam aLow lamT lamMax (k + 1) * Lam) +
        chebRecCoeffB aLow lamT lamMax (k + 1) •
          printedRChFSILamIter Lam aLow lamT lamMax (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) •
          printedRChFSILamIter Lam aLow lamT lamMax k

/-- Evaluation of `printedRChFSILamIter` at `0`. -/
@[simp, grind =]
theorem printedRChFSILamIter_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ) :
    printedRChFSILamIter Lam aLow lamT lamMax 0 = 1 := rfl

/-- Evaluation of `printedRChFSILamIter` at `1`. -/
@[simp, grind =]
theorem printedRChFSILamIter_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ) :
    printedRChFSILamIter Lam aLow lamT lamMax 1 =
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        (Lam - algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) (chebCenter lamT lamMax)) := rfl

/-- Recurrence step of `printedRChFSILamIter` at `k + 2`. -/
@[simp, grind =]
theorem printedRChFSILamIter_succ_succ {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ) (k : ℕ) :
    printedRChFSILamIter Lam aLow lamT lamMax (k + 2) =
      chebRecCoeffA aLow lamT lamMax (k + 1) •
          (printedRChFSILamIter Lam aLow lamT lamMax (k + 1) * Lam) +
        chebRecCoeffB aLow lamT lamMax (k + 1) •
          printedRChFSILamIter Lam aLow lamT lamMax (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) •
          printedRChFSILamIter Lam aLow lamT lamMax k := rfl

/-- Mixed-precision weighted-residual recurrence `\underline{Z}_k^{(i)}` driven by `mulApprox` and
`D⁻¹`. -/
def printedInexactRChFSIZIter {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B D : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 →
      Matrix (Fin m) (Fin n) 𝕜) : ℕ → Matrix (Fin m) (Fin n) 𝕜
  | 0 => 0
  | 1 =>
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        (B * (ghepOp B A * X - X * Lam))
  | k + 2 =>
      chebRecCoeffA aLow lamT lamMax (k + 1) •
          mulApprox A (mulApprox D⁻¹
            (printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox (k + 1))) +
        chebRecCoeffB aLow lamT lamMax (k + 1) •
          printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) •
          printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox k +
        chebRecCoeffA aLow lamT lamMax (k + 1) •
          (B * (ghepOp B A * X - X * Lam) * printedRChFSILamIter Lam aLow lamT lamMax (k + 1))

/-- Evaluation of `printedInexactRChFSIZIter` at `0`. -/
@[simp, grind =]
theorem printedInexactRChFSIZIter_zero {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B D : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 →
      Matrix (Fin m) (Fin n) 𝕜) :
    printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox 0 = 0 := rfl

/-- Evaluation of `printedInexactRChFSIZIter` at `1`. -/
@[simp, grind =]
theorem printedInexactRChFSIZIter_one {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B D : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 →
      Matrix (Fin m) (Fin n) 𝕜) :
    printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox 1 =
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        (B * (ghepOp B A * X - X * Lam)) := rfl

/-- Recurrence step of `printedInexactRChFSIZIter` at `k + 2`. -/
@[simp, grind =]
theorem printedInexactRChFSIZIter_succ_succ {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B D : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 →
      Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox (k + 2) =
      chebRecCoeffA aLow lamT lamMax (k + 1) •
          mulApprox A (mulApprox D⁻¹
            (printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox (k + 1))) +
        chebRecCoeffB aLow lamT lamMax (k + 1) •
          printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) •
          printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox k +
        chebRecCoeffA aLow lamT lamMax (k + 1) •
          (B * (ghepOp B A * X - X * Lam) *
            printedRChFSILamIter Lam aLow lamT lamMax (k + 1)) := rfl

/-- Mixed-precision R-ChFSI filtered subspace iterate
`\underline{Y}_k^{(i)} = D^{-1} \underline{Z}_k^{(i)} + X^{(i)} \Lambda_k^{(i)}`. -/
def printedInexactRChFSIIter {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B D : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 →
      Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) : Matrix (Fin m) (Fin n) 𝕜 :=
  D⁻¹ * printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox k +
    X * printedRChFSILamIter Lam aLow lamT lamMax k

/-- Definitional expansion of `printedInexactRChFSIIter`. -/
theorem printedInexactRChFSIIter_def {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B D : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 →
      Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    printedInexactRChFSIIter A B D X Lam aLow lamT lamMax mulApprox k =
      D⁻¹ * printedInexactRChFSIZIter A B D X Lam aLow lamT lamMax mulApprox k +
        X * printedRChFSILamIter Lam aLow lamT lamMax k := rfl

private lemma cheb_zero_one_three_vals :
    chebCenter 1 3 = 2 ∧ chebHalfWidth 1 3 = 1 ∧
      chebSigma 0 1 3 1 = -1 / 2 ∧ chebSigma 0 1 3 2 = -2 / 7 ∧
      chebRecCoeffA 0 1 3 1 = -4 / 7 ∧ chebRecCoeffB 0 1 3 1 = 8 / 7 ∧
      chebRecCoeffC 0 1 3 1 = -1 / 7 ∧
      |(scaledChebPoly 0 1 3 2).eval 0| - |(scaledChebPoly 0 1 3 2).eval 1| = 6 / 7 := by
  have hc : chebCenter 1 3 = 2 := by rw [chebCenter_def]; norm_num
  have he : chebHalfWidth 1 3 = 1 := by rw [chebHalfWidth_def]; norm_num
  have hσ₁ : chebSigma 0 1 3 1 = -1 / 2 := by rw [chebSigma_one, hc, he]; norm_num
  have hσ₂ : chebSigma 0 1 3 2 = -2 / 7 := by rw [chebSigma_succ_succ, hσ₁]; norm_num
  have ha₁ : chebRecCoeffA 0 1 3 1 = -4 / 7 := by rw [chebRecCoeffA_def, hσ₂, he]; norm_num
  have hb₁ : chebRecCoeffB 0 1 3 1 = 8 / 7 := by rw [chebRecCoeffB_def, hσ₂, hc, he]; norm_num
  have hc₁ : chebRecCoeffC 0 1 3 1 = -1 / 7 := by rw [chebRecCoeffC_def, hσ₁, hσ₂]; norm_num
  have hgap : |(scaledChebPoly 0 1 3 2).eval 0| - |(scaledChebPoly 0 1 3 2).eval 1| = 6 / 7 := by
    simp only [eval_scaledChebPoly, chebAffineScalar_def, hc, he, cheb_T_two_nat,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  exact ⟨hc, he, hσ₁, hσ₂, ha₁, hb₁, hc₁, hgap⟩

private lemma rChFSI_counterexample_setup :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(0 : ℝ), 1, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(4 / 5 : ℝ)], ![3 / 5], ![0]]
    let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
    let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    Xᴴ * B * X = 1 ∧ Lam 0 0 = 9 / 25 ∧
      (B * (ghepOp B A * X - X * Lam)) 0 0 = -(36 / 125) ∧
      (B * (ghepOp B A * X - X * Lam)) 1 0 = 48 / 125 ∧
      (B * (ghepOp B A * X - X * Lam)) 2 0 = 0 ∧
      printedRChFSILamIter Lam 0 1 3 1 0 0 = 41 / 50 ∧
      printedRChFSILamIter Lam 0 1 3 2 0 0 = 2737 / 4375 ∧
      printedInexactRChFSIZIter A B (Matrix.diagonal ![(1 : ℝ), 1 / 100, 1])
        X Lam 0 1 3 (· * ·) 2 0 0 = 6552 / 21875 ∧
      printedInexactRChFSIZIter A B (Matrix.diagonal ![(1 : ℝ), 1 / 100, 1])
        X Lam 0 1 3 (· * ·) 2 1 0 = 231264 / 21875 ∧
      printedInexactRChFSIZIter A B (Matrix.diagonal ![(1 : ℝ), 1 / 100, 1])
        X Lam 0 1 3 (· * ·) 2 2 0 = 0 ∧
      printedInexactRChFSIZIter A B B X Lam 0 1 3 (· * ·) 2 0 0 = 6552 / 21875 ∧
      printedInexactRChFSIZIter A B B X Lam 0 1 3 (· * ·) 2 1 0 = -(6336 / 21875) ∧
      printedInexactRChFSIZIter A B B X Lam 0 1 3 (· * ·) 2 2 0 = 0 ∧
      0 < S₀.maxPrincipalAngle S ∧ S₀.maxPrincipalAngle S < Real.pi / 2 ∧
      Real.tan (S₀.maxPrincipalAngle S) = 3 / 4 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(0 : ℝ), 1, 3]
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(4 / 5 : ℝ)], ![3 / 5], ![0]]
  let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
  obtain ⟨_, _, _, hH, _, hB_sqrt⟩ := diagZeroOneThree_props
  obtain ⟨hc, he, hσ₁, _, ha₁, hb₁, hc₁, _⟩ := cheb_zero_one_three_vals
  have hXBX : Xᴴ * B * X = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [X, B, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hLam_00 : Lam 0 0 = 9 / 25 := by
    dsimp only [Lam]
    simp [X, A, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hR_00 : (ghepOp B A * X - X * Lam) 0 0 = -(36 / 125) := by
    rw [hH]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, hLam_00]
    dsimp [A, X]; norm_num
  have hR_10 : (ghepOp B A * X - X * Lam) 1 0 = 48 / 125 := by
    rw [hH]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, hLam_00]
    dsimp [A, X]; norm_num
  have hR_20 : (ghepOp B A * X - X * Lam) 2 0 = 0 := by
    rw [hH]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, hLam_00]
    dsimp [A, X]; norm_num
  have hBR_00 : (B * (ghepOp B A * X - X * Lam)) 0 0 = -(36 / 125) := by
    dsimp only [B]; rw [Matrix.one_mul, hR_00]
  have hBR_10 : (B * (ghepOp B A * X - X * Lam)) 1 0 = 48 / 125 := by
    dsimp only [B]; rw [Matrix.one_mul, hR_10]
  have hBR_20 : (B * (ghepOp B A * X - X * Lam)) 2 0 = 0 := by
    dsimp only [B]; rw [Matrix.one_mul, hR_20]
  have hLam1_00 : printedRChFSILamIter Lam 0 1 3 1 0 0 = 41 / 50 := by
    rw [printedRChFSILamIter_one, hσ₁, hc, he]
    simp [Matrix.algebraMap_eq_diagonal, hLam_00]; norm_num
  have hLam2_00 : printedRChFSILamIter Lam 0 1 3 2 0 0 = 2737 / 4375 := by
    rw [printedRChFSILamIter_succ_succ, printedRChFSILamIter_zero, ha₁, hb₁, hc₁]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.one_apply, ↓reduceIte, hLam1_00, hLam_00]
    norm_num
  have hZ1_00 : ∀ D : Matrix (Fin 3) (Fin 3) ℝ,
      printedInexactRChFSIZIter A B D X Lam 0 1 3 (· * ·) 1 0 0 = 18 / 125 := fun D ↦ by
    rw [printedInexactRChFSIZIter_one, hσ₁, he]; simp [hBR_00]; norm_num
  have hZ1_10 : ∀ D : Matrix (Fin 3) (Fin 3) ℝ,
      printedInexactRChFSIZIter A B D X Lam 0 1 3 (· * ·) 1 1 0 = -(24 / 125) := fun D ↦ by
    rw [printedInexactRChFSIZIter_one, hσ₁, he]; simp [hBR_10]; norm_num
  have hZ1_20 : ∀ D : Matrix (Fin 3) (Fin 3) ℝ,
      printedInexactRChFSIZIter A B D X Lam 0 1 3 (· * ·) 1 2 0 = 0 := fun D ↦ by
    rw [printedInexactRChFSIZIter_one, hσ₁, he]; simp [hBR_20]
  let D₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 100, 1]
  have hD₁_inv : D₁⁻¹ = Matrix.diagonal ![(1 : ℝ), 100, 1] := by
    have hD₁_ne : ∀ i : Fin 3, ![(1 : ℝ), 1 / 100, 1] i ≠ 0 := fun i ↦ by
      fin_cases i <;> norm_num
    rw [inv_diagonal_of_ne_zero hD₁_ne]; congr 1; ext i; fin_cases i <;> norm_num
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne10 : (1 : Fin 3) ≠ 0 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hne21 : (2 : Fin 3) ≠ 1 := by decide
  have hBR_eq : B * (ghepOp B A * X - X * Lam) = ghepOp B A * X - X * Lam := Matrix.one_mul _
  have hZD1_00 : printedInexactRChFSIZIter A B D₁ X Lam 0 1 3 (· * ·) 2 0 0 = 6552 / 21875 := by
    rw [printedInexactRChFSIZIter_succ_succ, printedInexactRChFSIZIter_zero, ha₁, hb₁, hc₁,
      hD₁_inv, hBR_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero,
      add_zero, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, hZ1_00 D₁, hLam1_00,
      A, Matrix.diagonal_apply, ↓reduceIte, hne01, hne02, Matrix.cons_val_zero]
    rw [hR_00]; norm_num
  have hZD1_10 : printedInexactRChFSIZIter A B D₁ X Lam 0 1 3 (· * ·) 2 1 0 = 231264 / 21875 := by
    rw [printedInexactRChFSIZIter_succ_succ, printedInexactRChFSIZIter_zero, ha₁, hb₁, hc₁,
      hD₁_inv, hBR_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero,
      add_zero, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, hZ1_10 D₁, hLam1_00,
      A, Matrix.diagonal_apply, ↓reduceIte, hne10, hne12, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hR_10]; norm_num
  have hZD1_20 : printedInexactRChFSIZIter A B D₁ X Lam 0 1 3 (· * ·) 2 2 0 = 0 := by
    rw [printedInexactRChFSIZIter_succ_succ, printedInexactRChFSIZIter_zero, ha₁, hb₁, hc₁,
      hD₁_inv, hBR_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero,
      add_zero, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, hZ1_20 D₁, hLam1_00,
      A, Matrix.diagonal_apply, ↓reduceIte, hne20, hne21]
    rw [hR_20]; norm_num
  have hZB_00 : printedInexactRChFSIZIter A B B X Lam 0 1 3 (· * ·) 2 0 0 = 6552 / 21875 := by
    rw [printedInexactRChFSIZIter_succ_succ, printedInexactRChFSIZIter_zero, ha₁, hb₁, hc₁]
    simp only [B, inv_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, mul_zero, add_zero]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [A, Matrix.diagonal_apply, ↓reduceIte, hne01, hne02, hLam1_00,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [hZ1_00 B, hR_00]; norm_num
  have hZB_10 : printedInexactRChFSIZIter A B B X Lam 0 1 3 (· * ·) 2 1 0 = -(6336 / 21875) := by
    rw [printedInexactRChFSIZIter_succ_succ, printedInexactRChFSIZIter_zero, ha₁, hb₁, hc₁]
    simp only [B, inv_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, mul_zero, add_zero]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [A, Matrix.diagonal_apply, ↓reduceIte, hne10, hne12, hLam1_00,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hZ1_10 B, hR_10]; norm_num
  have hZB_20 : printedInexactRChFSIZIter A B B X Lam 0 1 3 (· * ·) 2 2 0 = 0 := by
    rw [printedInexactRChFSIZIter_succ_succ, printedInexactRChFSIZIter_zero, ha₁, hb₁, hc₁]
    simp only [B, inv_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, mul_zero, add_zero]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [A, Matrix.diagonal_apply, ↓reduceIte, hne20, hne21, hLam1_00,
      Matrix.mul_apply, Fin.sum_univ_one]
    rw [hZ1_20 B, hR_20]; norm_num
  have hS₀_eq : S₀ = LinearMap.range (Matrix.toEuclideanLin X) := by
    dsimp only [S₀]; rw [hB_sqrt, Matrix.one_mul]
  have hang₀ := tan_maxPrincipalAngle_finThree_col (X := X)
    (by change (4 / 5 : ℝ) ≠ 0; norm_num) rfl
  have htan₀ : Real.tan (S₀.maxPrincipalAngle S) = 3 / 4 := by
    rw [maxPrincipalAngle_congr hS₀_eq rfl, hang₀.2]
    change |(3 / 5 : ℝ)| / |(4 / 5 : ℝ)| = 3 / 4; norm_num
  have hθ₀_lt : S₀.maxPrincipalAngle S < Real.pi / 2 := by
    rw [maxPrincipalAngle_congr hS₀_eq rfl]; exact hang₀.1
  have hθ₀_pos : 0 < S₀.maxPrincipalAngle S :=
    maxPrincipalAngle_pos_of_tan_pos (by rw [htan₀]; norm_num)
  exact ⟨hXBX, hLam_00, hBR_00, hBR_10, hBR_20, hLam1_00, hLam2_00,
    hZD1_00, hZD1_10, hZD1_20, hZB_00, hZB_10, hZB_20, hθ₀_pos, hθ₀_lt, htan₀⟩

/-- **Counterexample to sufficiency when `ζ = ‖D⁻¹ - B⁻¹‖` is omitted**: on `Fin 3`
(`n = 1, k = 2`) with `A = diag(0, 1, 3)`, `B = I`, `D = diag(1, 1/100, 1)`, `X = [4/5; 3/5; 0]`,
`Lam = Xᴴ A X`, `a_low = 0 = λ_1`, `λ_T = 1 = λ_2`, `λ_max = 3 = λ_3`, `p = 2`, and `γ_m = 0`,
the inequality `|C_2(λ_1)| - |C_2(λ_2)| > 2 ‖H‖ γ_m \tilde{\eta}_2 (1 + \tan \theta_0)` holds
(`6 / 7 > 0` for every `\tilde{\eta}_2 : ℝ`), yet the filtered subspace angle strictly increases
from `\tan \theta_0 = 3 / 4` to `\tan \theta_1 = 23134611 / 17500`. -/
theorem errata_thm_rChFSI_missing_zeta_counterexample (etaTilde : ℝ) :
    let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 100, 1]
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(4 / 5 : ℝ)], ![3 / 5], ![0]]
    let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
    let aLow : ℝ := lam 0
    let lamT : ℝ := lam 1
    let lamMax : ℝ := lam 2
    let gammaM : ℝ := 0
    let C₂ : Polynomial ℝ := scaledChebPoly aLow lamT lamMax 2
    let Y₂ : Matrix (Fin 3) (Fin 1) ℝ :=
      printedInexactRChFSIIter A B D X Lam aLow lamT lamMax (· * ·) 2
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
    let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y₂))
    Monotone lam ∧ A.IsHermitian ∧ B.PosDef ∧ D.PosDef ∧ IsUnit D ∧ Xᴴ * B * X = 1 ∧
      aLow ≤ lam 0 ∧ lam 0 < lamT ∧ lam 1 ≤ lamT ∧ lamT < lamMax ∧ (∀ i, lam i ≤ lamMax) ∧
      0 < S₀.maxPrincipalAngle S ∧ S₀.maxPrincipalAngle S < Real.pi / 2 ∧
      |C₂.eval (lam 0)| - |C₂.eval (lam 1)| = 6 / 7 ∧
      Real.tan (S₀.maxPrincipalAngle S) = 3 / 4 ∧
      Real.tan (S₁.maxPrincipalAngle S) = 23134611 / 17500 ∧
      |C₂.eval (lam 0)| - |C₂.eval (lam 1)| >
        2 * ‖ghepOp B A‖ * gammaM * etaTilde * (1 + Real.tan (S₀.maxPrincipalAngle S)) ∧
      S₁.maxPrincipalAngle S > S₀.maxPrincipalAngle S := by
  dsimp only
  let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 100, 1]
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(4 / 5 : ℝ)], ![3 / 5], ![0]]
  let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
  let aLow : ℝ := lam 0
  let lamT : ℝ := lam 1
  let lamMax : ℝ := lam 2
  let gammaM : ℝ := 0
  let C₂ : Polynomial ℝ := scaledChebPoly aLow lamT lamMax 2
  let Y₂ : Matrix (Fin 3) (Fin 1) ℝ :=
    printedInexactRChFSIIter A B D X Lam aLow lamT lamMax (· * ·) 2
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
  let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y₂))
  obtain ⟨hmono, hA, hB, _, _, hB_sqrt⟩ := diagZeroOneThree_props
  obtain ⟨_, _, _, _, _, _, _, hgap⟩ := cheb_zero_one_three_vals
  obtain ⟨hXBX, _, _, _, _, _, hLam2_00, hZD1_00, hZD1_10, hZD1_20, _, _, _,
    hθ₀_pos, hθ₀_lt, htan₀⟩ := rChFSI_counterexample_setup
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  have hD_unit : IsUnit D := isUnit_diagonal_of_ne_zero fun i ↦ by fin_cases i <;> norm_num
  have hD_inv : D⁻¹ = Matrix.diagonal ![(1 : ℝ), 100, 1] := by
    have hD_ne : ∀ i : Fin 3, ![(1 : ℝ), 1 / 100, 1] i ≠ 0 := fun i ↦ by
      fin_cases i <;> norm_num
    rw [inv_diagonal_of_ne_zero hD_ne]; congr 1; ext i; fin_cases i <;> norm_num
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne10 : (1 : Fin 3) ≠ 0 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hne21 : (2 : Fin 3) ≠ 1 := by decide
  have haLow : aLow = 0 := rfl
  have hlamT : lamT = 1 := rfl
  have hlamMax : lamMax = 3 := rfl
  have hY₂_00 : Y₂ 0 0 = 17500 / 21875 := by
    dsimp only [Y₂]
    rw [haLow, hlamT, hlamMax, printedInexactRChFSIIter_def, hD_inv, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.diagonal_apply, ↓reduceIte, hne01, hne02, Matrix.cons_val_zero]
    rw [hZD1_00, hLam2_00]; dsimp [X]; norm_num
  have hY₂_10 : Y₂ 1 0 = 23134611 / 21875 := by
    dsimp only [Y₂]
    rw [haLow, hlamT, hlamMax, printedInexactRChFSIIter_def, hD_inv, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.diagonal_apply, ↓reduceIte, hne10, hne12, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hZD1_10, hLam2_00]; dsimp [X]; norm_num
  have hY₂_20 : Y₂ 2 0 = 0 := by
    dsimp only [Y₂]
    rw [haLow, hlamT, hlamMax, printedInexactRChFSIIter_def, hD_inv, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.diagonal_apply, ↓reduceIte, hne20, hne21]
    rw [hZD1_20, hLam2_00]; dsimp [X]; norm_num
  have hS₁_eq : S₁ = LinearMap.range (Matrix.toEuclideanLin Y₂) := by
    dsimp only [S₁]; rw [hB_sqrt, Matrix.one_mul]
  have hang₁ := tan_maxPrincipalAngle_finThree_col (X := Y₂) (by rw [hY₂_00]; norm_num) hY₂_20
  have htan₁ : Real.tan (S₁.maxPrincipalAngle S) = 23134611 / 17500 := by
    rw [maxPrincipalAngle_congr hS₁_eq rfl, hang₁.2, hY₂_00, hY₂_10]; norm_num
  have hgap' : |C₂.eval (lam 0)| - |C₂.eval (lam 1)| = 6 / 7 := hgap
  have hineq : |C₂.eval (lam 0)| - |C₂.eval (lam 1)| >
      2 * ‖ghepOp B A‖ * gammaM * etaTilde * (1 + Real.tan (S₀.maxPrincipalAngle S)) := by
    rw [hgap']; dsimp only [gammaM]; simp only [mul_zero, zero_mul]; norm_num
  have hθ_gt : S₁.maxPrincipalAngle S > S₀.maxPrincipalAngle S := by
    rw [maxPrincipalAngle_congr hS₁_eq rfl]
    exact maxPrincipalAngle_lt_of_tan_lt hθ₀_lt hang₁.1
      (by rw [htan₀, ← maxPrincipalAngle_congr hS₁_eq rfl, htan₁]; norm_num)
  exact ⟨hmono, hA, hB, hD, hD_unit, hXBX, le_rfl, by norm_num [lamT, lam], le_rfl,
    by norm_num [lamT, lamMax, lam], fun i ↦ by fin_cases i <;> norm_num [lamMax, lam],
    hθ₀_pos, hθ₀_lt, hgap', htan₀, htan₁, hineq, hθ_gt⟩

/-- **Counterexample to necessity when `γ_m = 1` and `D = B = I` with exact products**: on `Fin 3`
(`n = 1, k = 2`) with `A = diag(0, 1, 3)`, `B = D = I`, `X = [4/5; 3/5; 0]`, `Lam = Xᴴ A X`,
`a_low = 0 = λ_1`, `λ_T = 1 = λ_2`, `λ_max = 3 = λ_3`, `p = 2`, `γ_m = 1`, and exact matrix
multiplication `mulApprox = (*)`, the filtered subspace angle strictly decreases from
`\tan \theta_0 = 3 / 4` to `\tan \theta_1 = 3 / 28`, yet for every `\tilde{\eta}_2 \ge 1` the
claimed necessary inequality fails (`6 / 7 \le (21 / 2) \tilde{\eta}_2`). -/
theorem errata_thm_rChFSI_not_necessary_counterexample (etaTilde : ℝ) (heta : 1 ≤ etaTilde) :
    let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let D : Matrix (Fin 3) (Fin 3) ℝ := B
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(4 / 5 : ℝ)], ![3 / 5], ![0]]
    let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
    let aLow : ℝ := lam 0
    let lamT : ℝ := lam 1
    let lamMax : ℝ := lam 2
    let gammaM : ℝ := 1
    let C₂ : Polynomial ℝ := scaledChebPoly aLow lamT lamMax 2
    let Y₂ : Matrix (Fin 3) (Fin 1) ℝ :=
      printedInexactRChFSIIter A B D X Lam aLow lamT lamMax (· * ·) 2
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
    let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y₂))
    Monotone lam ∧ A.IsHermitian ∧ B.PosDef ∧ D.PosDef ∧ IsUnit D ∧ Xᴴ * B * X = 1 ∧
      aLow ≤ lam 0 ∧ lam 0 < lamT ∧ lam 1 ≤ lamT ∧ lamT < lamMax ∧ (∀ i, lam i ≤ lamMax) ∧
      0 < S₀.maxPrincipalAngle S ∧ S₀.maxPrincipalAngle S < Real.pi / 2 ∧
      |C₂.eval (lam 0)| - |C₂.eval (lam 1)| = 6 / 7 ∧
      Real.tan (S₀.maxPrincipalAngle S) = 3 / 4 ∧
      Real.tan (S₁.maxPrincipalAngle S) = 3 / 28 ∧
      S₁.maxPrincipalAngle S < S₀.maxPrincipalAngle S ∧
      ¬(|C₂.eval (lam 0)| - |C₂.eval (lam 1)| >
        2 * ‖ghepOp B A‖ * gammaM * etaTilde * (1 + Real.tan (S₀.maxPrincipalAngle S))) := by
  dsimp only
  let lam : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1
  let D : Matrix (Fin 3) (Fin 3) ℝ := B
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(4 / 5 : ℝ)], ![3 / 5], ![0]]
  let Lam : Matrix (Fin 1) (Fin 1) ℝ := Xᴴ * A * X
  let aLow : ℝ := lam 0
  let lamT : ℝ := lam 1
  let lamMax : ℝ := lam 2
  let gammaM : ℝ := 1
  let C₂ : Polynomial ℝ := scaledChebPoly aLow lamT lamMax 2
  let Y₂ : Matrix (Fin 3) (Fin 1) ℝ :=
    printedInexactRChFSIIter A B D X Lam aLow lamT lamMax (· * ·) 2
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (Matrix.of ![![(1 : ℝ)], ![0], ![0]]))
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
  let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y₂))
  obtain ⟨hmono, hA, hB, _, hH_norm, hB_sqrt⟩ := diagZeroOneThree_props
  obtain ⟨_, _, _, _, _, _, _, hgap⟩ := cheb_zero_one_three_vals
  obtain ⟨hXBX, _, _, _, _, _, hLam2_00, _, _, _, hZB_00, hZB_10, hZB_20,
    hθ₀_pos, hθ₀_lt, htan₀⟩ := rChFSI_counterexample_setup
  have hD_unit : IsUnit D := isUnit_one
  have haLow : aLow = 0 := rfl
  have hlamT : lamT = 1 := rfl
  have hlamMax : lamMax = 3 := rfl
  have hD_eq1 : D⁻¹ = 1 := by dsimp [D, B]; exact inv_one
  have hY₂_00 : Y₂ 0 0 = 4 / 5 := by
    dsimp only [Y₂]
    rw [haLow, hlamT, hlamMax, printedInexactRChFSIIter_def, hD_eq1, Matrix.one_mul,
      Matrix.add_apply, hZB_00, Matrix.mul_apply, Fin.sum_univ_one, hLam2_00]
    dsimp [X]; norm_num
  have hY₂_10 : Y₂ 1 0 = 3 / 35 := by
    dsimp only [Y₂]
    rw [haLow, hlamT, hlamMax, printedInexactRChFSIIter_def, hD_eq1, Matrix.one_mul,
      Matrix.add_apply, hZB_10, Matrix.mul_apply, Fin.sum_univ_one, hLam2_00]
    dsimp [X]; norm_num
  have hY₂_20 : Y₂ 2 0 = 0 := by
    dsimp only [Y₂]
    rw [haLow, hlamT, hlamMax, printedInexactRChFSIIter_def, hD_eq1, Matrix.one_mul,
      Matrix.add_apply, hZB_20, Matrix.mul_apply, Fin.sum_univ_one, hLam2_00]
    dsimp [X]; norm_num
  have hS₁_eq : S₁ = LinearMap.range (Matrix.toEuclideanLin Y₂) := by
    dsimp only [S₁]; rw [hB_sqrt, Matrix.one_mul]
  have hang₁ := tan_maxPrincipalAngle_finThree_col (X := Y₂) (by rw [hY₂_00]; norm_num) hY₂_20
  have htan₁ : Real.tan (S₁.maxPrincipalAngle S) = 3 / 28 := by
    rw [maxPrincipalAngle_congr hS₁_eq rfl, hang₁.2, hY₂_00, hY₂_10]; norm_num
  have hθ_lt : S₁.maxPrincipalAngle S < S₀.maxPrincipalAngle S := by
    rw [maxPrincipalAngle_congr hS₁_eq rfl]
    exact maxPrincipalAngle_lt_of_tan_lt hang₁.1 hθ₀_lt
      (by rw [← maxPrincipalAngle_congr hS₁_eq rfl, htan₁, htan₀]; norm_num)
  have hgap' : |C₂.eval (lam 0)| - |C₂.eval (lam 1)| = 6 / 7 := hgap
  have hnot : ¬(|C₂.eval (lam 0)| - |C₂.eval (lam 1)| >
      2 * ‖ghepOp B A‖ * gammaM * etaTilde * (1 + Real.tan (S₀.maxPrincipalAngle S))) := by
    rw [hgap', hH_norm, htan₀]; dsimp only [gammaM]; linarith
  exact ⟨hmono, hA, hB, hB, hD_unit, hXBX, le_rfl, by norm_num [lamT, lam], le_rfl,
    by norm_num [lamT, lamMax, lam], fun i ↦ by fin_cases i <;> norm_num [lamMax, lam],
    hθ₀_pos, hθ₀_lt, hgap', htan₀, htan₁, hθ_lt, hnot⟩

end Erratum4

end Papers.arxiv_2503_22652

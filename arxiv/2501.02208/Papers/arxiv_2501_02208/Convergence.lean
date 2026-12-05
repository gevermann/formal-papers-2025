module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Deng, Tianming Wang, "Robust
   Multi-Dimensional Scaling via Accelerated Alternating Projections", arXiv:2501.02208 (v1),
   https://arxiv.org/abs/2501.02208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02208.Defs
public import Papers.arxiv_2501_02208.SpectralLemmas
public import Papers.arxiv_2501_02208.SubspacePerturbation
public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Convergence Analysis of RMDS-AAP

Formalizes the complete convergence analysis of RMDS-AAP (Algorithm 1) under standard Lean axioms:

1. **Incoherence and automatic parameter bounds**: entrywise $\ell_\infty$ bounds on $L^\star$ and
   $D^\star = \mathcal{A}(L^\star)$ under $\mu$-incoherence, together with automatic positivity and
   dimension bounds $n \ge 2$, $\mu \ge 1$, $\alpha \ge 0$, and $\|D^\star\|_\infty > 0$.
2. **Rank-`r` PSD spectral truncation perturbation**: Weyl tail-residual bound
   $\|(L^\star + E) - \mathcal{H}_r^+(L^\star + E)\|_2 \le \|E\|_2$, quasi-optimal spectral
   perturbation bound $\|\mathcal{H}_r^+(L^\star + E) - L^\star\|_2 \le 2\|E\|_2$, and an explicit
   $2 \times 2$ counterexample showing $\|\mathcal{H}_1^+(L^\star - E) - L^\star\|_2 > \|E\|_2$.
3. **Initialization phase (`sec:3.2`)**: outlier thresholding guarantee for $S^0$, spectral bound
   on $E^0 = \mathcal{B}(S^0 - S^\star)$, row-wise $(2,\infty)$ bound on $\Delta^1$, and entrywise
   bound $\|L^1 - L^\star\|_\infty \le \frac{1}{4}\|D^\star\|_\infty \gamma$.
4. **Iterative phase (`sec:3.3`) and main convergence theorem (`thm:main`)**: perturbation sequence
   `rmdsE`, inductive invariant `rmds_iteration_invariant` for all $k \ge 0$, and linear
   convergence in both Gram/EDM form (`rmds_aap_linear_convergence`) and point-cloud form
   (`rmds_aap_linear_convergence_points`).

## Source correspondence

- `main.tex` (arXiv:2501.02208v1):
  Section 1.1 (`main.tex:104-114`), Section 2 (Theorem 1, `main.tex:154-167`),
  Section 4.2 (`sec:3.2`, `main.tex:294-416`), and
  Section 4.3 (`sec:3.3`, `main.tex:417-541`).

Note: `psdRankTrunc_sub_gt_perturbation_counterexample` refutes the intermediate non-expansiveness
step $\|L^k - L^\star\|_2 \le \|E^{k-1}\|_2$ written at `main.tex:462, 500`, while
`spectralNorm_psdRankTrunc_sub_le_two_mul` establishes $\|L^k - L^\star\|_2 \le 2\|E^{k-1}\|_2$ and
recovers the exact $B_1 \le 3\sqrt{\mu r / n}\|E^{k-1}\|_2$ estimate and exact constant $1/1624$ of
Theorem 1.
-/

public section

namespace Papers.arxiv_2501_02208

open Matrix

/-! ### Incoherence Consequences and Automatic Parameter Positivity -/

section AssumptionConsequences

private lemma one_le_mu_and_sq_le_of_isIncoherent {n r : ℕ} (hr : 1 ≤ r)
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {μ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hinc : IsIncoherent Ustar μ) :
    1 ≤ μ ∧ Ustar.maxRowEuclideanNorm ^ 2 ≤ μ * r / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hr.trans (le_of_isOrthonormalCols hUstar))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum_r : (∑ i : Fin n, ∑ j : Fin r, (Ustar i j) ^ 2) = (r : ℝ) := by
    calc ∑ i : Fin n, ∑ j : Fin r, (Ustar i j) ^ 2
        = ∑ j : Fin r, ∑ i : Fin n, Ustarᵀ j i * Ustar i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
      _ = ∑ j : Fin r, (Ustarᵀ * Ustar) j j := by simp [Matrix.mul_apply]
      _ = (r : ℝ) := by rw [Matrix.isOrthonormalCols_iff.mp hUstar]; simp
  have hrow_sum : (r : ℝ) ≤ (n : ℝ) * Ustar.maxRowEuclideanNorm ^ 2 := by
    rw [← hsum_r]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    simpa only [Real.norm_eq_abs, sq_abs] using Ustar.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i
  have hnorm_pos : 0 < Ustar.maxRowEuclideanNorm := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) Ustar.maxRowEuclideanNorm_nonneg] at hrow_sum; linarith
  have hinc' := (isIncoherent_def Ustar μ).mp hinc
  have hsqrt_pos : 0 < Real.sqrt (μ * r / n) := hnorm_pos.trans_le hinc'
  have harg_pos : 0 < μ * r / n := by
    by_contra hle
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)] at hsqrt_pos
    exact lt_irrefl 0 hsqrt_pos
  have hsq_le : Ustar.maxRowEuclideanNorm ^ 2 ≤ μ * r / n :=
    (pow_le_pow_left₀ Ustar.maxRowEuclideanNorm_nonneg hinc' 2).trans_eq
      (Real.sq_sqrt harg_pos.le)
  have hmr : (r : ℝ) ≤ μ * r :=
    (hrow_sum.trans (mul_le_mul_of_nonneg_left hsq_le hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  exact ⟨(le_mul_iff_one_le_left hr_pos).mp hmr, hsq_le⟩

/-- Under $\mu$-incoherence of $U^\star$, the Gram matrix
$L^\star = U^\star \Lambda^\star (U^\star)^T$ satisfies
$\|L^\star\|_\infty \le \frac{\mu r}{n} \lambda_1^\star$. -/
theorem entryInfNorm_Lstar_le_of_isIncoherent {n r : ℕ} (hr : 1 ≤ r)
    {Lstar : Matrix (Fin n) (Fin n) ℝ} {Ustar : Matrix (Fin n) (Fin r) ℝ}
    {lamstar : Fin r → ℝ} {μ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ) (hinc : IsIncoherent Ustar μ) :
    entryInfNorm Lstar ≤ (μ * r / n) * lamstar ⟨0, hr⟩ := by
  obtain ⟨_, hsq_le⟩ := one_le_mu_and_sq_le_of_isIncoherent hr hUstar hinc
  exact (entryInfNorm_le_maxRowEuclideanNorm_sq_mul hLstar (fun j ↦ (hpos j).le)
    (fun j ↦ hanti (Fin.le_def.mpr (Nat.zero_le _))) (hpos ⟨0, hr⟩).le).trans
    (mul_le_mul_of_nonneg_right hsq_le (hpos ⟨0, hr⟩).le)

/-- Under $\mu$-incoherence of $U^\star$, the clean squared-distance matrix
$D^\star = \mathcal{A}(L^\star)$ satisfies
$\|D^\star\|_\infty \le 4 \frac{\mu r}{n} \lambda_1^\star$. -/
theorem entryInfNorm_opA_Lstar_le_of_isIncoherent {n r : ℕ} (hr : 1 ≤ r)
    {Lstar : Matrix (Fin n) (Fin n) ℝ} {Ustar : Matrix (Fin n) (Fin r) ℝ}
    {lamstar : Fin r → ℝ} {μ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ) (hinc : IsIncoherent Ustar μ) :
    entryInfNorm (opA Lstar) ≤ 4 * (μ * r / n) * lamstar ⟨0, hr⟩ := by
  have hL := entryInfNorm_Lstar_le_of_isIncoherent hr hUstar hanti hpos hLstar hinc
  linarith [entryInfNorm_opA_le Lstar]

/-- The standing model assumptions ($r \ge 1$, orthonormal $U^\star$, positive eigenvalues,
$L^\star \mathbf{1} = 0$, $\mu$-incoherence, and $\alpha$-sparsity) automatically imply
$2 \le n$, $1 \le \mu$, $0 \le \alpha$, and $0 < \|\mathcal{A}(L^\star)\|_\infty$. -/
theorem params_pos_of_assumptions {n r : ℕ} (hr : 1 ≤ r)
    {Lstar Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar) :
    2 ≤ n ∧ 1 ≤ μ ∧ 0 ≤ α ∧ 0 < entryInfNorm (opA Lstar) := by
  have hn1 : 1 ≤ n := hr.trans (le_of_isOrthonormalCols hUstar)
  obtain ⟨hμ, _⟩ := one_le_mu_and_sq_le_of_isIncoherent hr hUstar hinc
  have hn_ne_one : n ≠ 1 := by
    rintro rfl
    have hvec := ones_vecMul_of_eq_mul_diagonal hUstar hpos hLstar h1
    have hU0 : Ustar = 0 := by
      ext i j; fin_cases i; simpa [Matrix.vecMul, dotProduct] using congrFun hvec j
    have horth := Matrix.isOrthonormalCols_iff.mp hUstar
    rw [hU0, Matrix.transpose_zero, Matrix.zero_mul] at horth
    exact absurd (congrFun (congrFun horth ⟨0, hr⟩) ⟨0, hr⟩) (by simp)
  have hDstar_pos : 0 < entryInfNorm (opA Lstar) := by
    refine lt_of_le_of_ne (entryInfNorm_nonneg _) (Ne.symm fun hzero ↦ ?_)
    have hopA0 : opA Lstar = 0 := (entryInfNorm_eq_zero_iff _).mp hzero
    have hL0 : Lstar = 0 := by
      rw [← opB_opA_eq_self hn1 (isSymm_of_eq_mul_diagonal hLstar) h1, hopA0, opB_zero]
    have hdiag : Ustarᵀ * Lstar * Ustar = Matrix.diagonal lamstar := by
      rw [hLstar]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ustarᵀ Ustar, Matrix.isOrthonormalCols_iff.mp hUstar,
        Matrix.one_mul, Matrix.mul_one]
    rw [hL0, Matrix.mul_zero, Matrix.zero_mul] at hdiag
    have hlam0 := congrFun (congrFun hdiag ⟨0, hr⟩) ⟨0, hr⟩
    simp only [Matrix.zero_apply, Matrix.diagonal_apply_eq] at hlam0
    exact (hpos ⟨0, hr⟩).ne' hlam0.symm
  exact ⟨by omega, hμ, hSstar.nonneg_alpha hn1, hDstar_pos⟩

end AssumptionConsequences

/-! ### Rank-`r` PSD Spectral Truncation Perturbation Bounds and Counterexample -/

section TruncationPerturbation

/-- Weyl tail-residual bound: when $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$, the spectral error
between $L^\star + E$ and its rank-$r$ PSD truncation $\mathcal{H}_r^+(L^\star + E)$ is at most
$\|E\|_2$. -/
theorem spectralNorm_sub_psdRankTrunc_le {n r : ℕ} (hr : 1 ≤ r)
    {Lstar E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩) :
    Matrix.spectralNorm ((Lstar + E) - psdRankTrunc r (Lstar + E)) ≤
      Matrix.spectralNorm E := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  have hL_symm : Lstar.IsSymm := isSymm_of_eq_mul_diagonal hLstar
  have hZ : (Lstar + E).IsSymm := hL_symm.add hE_symm
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ orderedEigVec hZ i a
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, dotProduct] using dotProduct_orderedEigVec hZ i j
  let c : Fin n → ℝ := fun i ↦
    if r ≤ (i : ℕ) then
      (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i)
    else 0
  have hdiff_eq : (Lstar + E) - psdRankTrunc r (Lstar + E) = Q * Matrix.diagonal c * Qᵀ := by
    have hsum : (Lstar + E) - psdRankTrunc r (Lstar + E) =
        ∑ i : Fin n, c i • Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i) := by
      rw [psdRankTrunc_eq_sum r hZ]
      refine (congrArg (· - _) (isSymm_eq_sum_orderedEigVec hZ)).trans ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hir : (i : ℕ) < r
      · have hhalf := topEigVals_add_ge_half_of_pert hr hrn hUstar hanti_star hpos_star
          hLstar hE_symm hE ⟨i.1, hir⟩
        rw [topEigVals_def] at hhalf
        have hnn : 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm i) :=
          (mul_pos (by norm_num) (hpos_star ⟨r - 1, by omega⟩)).le.trans hhalf
        simp [c, hir, not_le.mpr hir, max_eq_left hnn]
      · simp [c, hir, not_lt.mp hir]
    rw [hsum]; ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Q, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL_psd : Lstar.PosSemidef := by
    let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lamstar j)
    have hDD : D * Dᵀ = Matrix.diagonal lamstar := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; exact Real.mul_self_sqrt (hpos_star j).le
    have hEq : Lstar = (Ustar * D) * (Ustar * D)ᴴ := by
      rw [hLstar, ← hDD]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_assoc]
    rw [hEq]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hL_rk : Lstar.rank ≤ r := by
    rw [hLstar, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_width Ustar)
  rw [hdiff_eq, Matrix.mul_assoc, hQ.spectralNorm_mul_left, hQ.spectralNorm_mul_transpose_right]
  refine spectralNorm_diagonal_le c (Matrix.spectralNorm_nonneg E) fun i ↦ ?_
  dsimp only [c]; split_ifs with hir
  · have hzero := hL_psd.eigenvalues₀_eq_zero_of_rank_le hL_rk
      (Fin.cast (Fintype.card_fin n).symm i) (by simpa using hir)
    have hweyl := (Matrix.isHermitian_iff_isSymm.mpr hZ).abs_eigenvalues₀_sub_le_norm
      (Matrix.isHermitian_iff_isSymm.mpr hL_symm) (Fin.cast (Fintype.card_fin n).symm i)
    rwa [hzero, sub_zero, show Lstar + E - Lstar = E by abel,
      ← Matrix.spectralNorm_eq_l2OpNorm] at hweyl
  · rw [abs_zero]; exact Matrix.spectralNorm_nonneg E

/-- Quasi-optimal rank-`r` PSD truncation bound: when $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$,
$\|\mathcal{H}_r^+(L^\star + E) - L^\star\|_2 \le 2\|E\|_2$. -/
theorem spectralNorm_psdRankTrunc_sub_le_two_mul {n r : ℕ} (hr : 1 ≤ r)
    {Lstar E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩) :
    Matrix.spectralNorm (psdRankTrunc r (Lstar + E) - Lstar) ≤
      2 * Matrix.spectralNorm E := by
  rw [show psdRankTrunc r (Lstar + E) - Lstar =
    E - ((Lstar + E) - psdRankTrunc r (Lstar + E)) by abel]
  have htail := spectralNorm_sub_psdRankTrunc_le hr hUstar hanti_star hpos_star hLstar hE_symm hE
  linarith [Matrix.spectralNorm_sub_le E ((Lstar + E) - psdRankTrunc r (Lstar + E))]

/-- Explicit $2 \times 2$ rank-$1$ counterexample showing that rank-$r$ PSD truncation is not
1-Lipschitz around $L^\star$: even with $\|E\|_2 \le 12 \le \frac{1}{2}\lambda_1^\star$,
$\|\mathcal{H}_1^+(L^\star - E) - L^\star\|_2 \ge 15 > \|E\|_2$. -/
theorem psdRankTrunc_sub_gt_perturbation_counterexample :
    ∃ (Lstar E : Matrix (Fin 2) (Fin 2) ℝ)
      (Ustar : Matrix (Fin 2) (Fin 1) ℝ) (lamstar : Fin 1 → ℝ),
      Ustar.IsOrthonormalCols ∧ Antitone lamstar ∧ (∀ j, 0 < lamstar j) ∧
      Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧ E.IsSymm ∧
      Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨0, by decide⟩ ∧
      Matrix.spectralNorm E < Matrix.spectralNorm (psdRankTrunc 1 (Lstar - E) - Lstar) := by
  let Ustar : Matrix (Fin 2) (Fin 1) ℝ := !![4 / 5; -3 / 5]
  let lamstar : Fin 1 → ℝ := ![25]
  let Lstar : Matrix (Fin 2) (Fin 2) ℝ := Ustar * Matrix.diagonal lamstar * Ustarᵀ
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, -12; -12, 0]
  have hUstar : Ustar.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Ustar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hanti : Antitone lamstar := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  have hpos : ∀ j, 0 < lamstar j := fun j ↦ by fin_cases j; simp [lamstar]
  have hE_symm : E.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hE_norm : Matrix.spectralNorm E ≤ 12 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : (E.toEuclideanLin x).ofLp 0 = -12 * x.ofLp 1 := by
      change (E *ᵥ x.ofLp) 0 = -12 * x.ofLp 1
      simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (E.toEuclideanLin x).ofLp 1 = -12 * x.ofLp 0 := by
      change (E *ᵥ x.ofLp) 1 = -12 * x.ofLp 0
      simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]; linarith
  have hE_half : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨0, by decide⟩ := by
    have hval : lamstar ⟨0, by decide⟩ = 25 := rfl
    linarith
  have hLstar_mat : Lstar = !![16, -12; -12, 9] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Lstar, Ustar, lamstar, Matrix.vecMul, dotProduct] <;> norm_num
  have hZ_mat : Lstar + (-E) = !![16, 0; 0, 9] := by
    rw [hLstar_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hnegE_half : Matrix.spectralNorm (-E) ≤ (1 / 2 : ℝ) * lamstar ⟨1 - 1, by omega⟩ := by
    rw [Matrix.spectralNorm_neg]; exact hE_half
  obtain ⟨U, lam, hU, hanti_lam, hlam_pos, hLU⟩ :=
    exists_decomp_of_psdRankTrunc (by decide : 1 ≤ 1) hUstar hanti hpos rfl hE_symm.neg
      hnegE_half rfl
  obtain ⟨_, hZ_mul, _, hlam_ge, _⟩ :=
    lam_eq_topEigVals_and_add_mul (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) hUstar hanti hpos rfl
      hE_symm.neg hnegE_half rfl hU hanti_lam hlam_pos hLU
  have hlam0_gt : 9 < lam 0 := by
    have hge : (1 / 2 : ℝ) * 25 ≤ lam 0 := by simpa [lamstar] using hlam_ge 0
    linarith
  have hU10 : U 1 0 = 0 := by
    have hrow1 := congrFun (congrFun hZ_mul 1) 0
    rw [hZ_mat] at hrow1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply_eq, zero_mul, zero_add] at hrow1
    nlinarith
  have hU00_sq : U 0 0 * U 0 0 = 1 := by
    have horth := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU) 0) 0
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hU10, mul_zero,
      add_zero, Matrix.one_apply_eq] using horth
  have hlam0_eq : lam 0 = 16 := by
    have hrow0 := congrFun (congrFun hZ_mul 0) 0
    rw [hZ_mat] at hrow0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply_eq, hU10, mul_zero, add_zero] at hrow0
    have hne : U 0 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hU00_sq; norm_num at hU00_sq
    exact mul_left_cancel₀ hne (by linarith)
  have htrunc_mat : psdRankTrunc 1 (Lstar - E) = !![16, 0; 0, 0] := by
    have h00 : (U * Matrix.diagonal lam * Uᵀ) 0 0 = 16 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
        Fin.sum_univ_one, hlam0_eq]
      nlinarith [hU00_sq]
    rw [sub_eq_add_neg, hLU]
    ext i j; fin_cases i <;> fin_cases j
    · exact h00
    · simp [Matrix.mul_apply, hU10]
    · simp [Matrix.mul_apply, hU10]
    · simp [Matrix.mul_apply, hU10]
  have hdiff_mat : psdRankTrunc 1 (Lstar - E) - Lstar = !![0, 12; 12, -9] := by
    rw [htrunc_mat, hLstar_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he1_sq : ‖e1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1, Fin.sum_univ_two]
  have he1_norm : ‖e1‖ = 1 := by nlinarith [norm_nonneg e1]
  have hact_sq : ‖(psdRankTrunc 1 (Lstar - E) - Lstar).toEuclideanLin e1‖ ^ 2 = 225 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hv0 : ((psdRankTrunc 1 (Lstar - E) - Lstar).toEuclideanLin e1).ofLp 0 = 12 := by
      change ((psdRankTrunc 1 (Lstar - E) - Lstar) *ᵥ e1.ofLp) 0 = 12
      rw [hdiff_mat]; simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : ((psdRankTrunc 1 (Lstar - E) - Lstar).toEuclideanLin e1).ofLp 1 = -9 := by
      change ((psdRankTrunc 1 (Lstar - E) - Lstar) *ᵥ e1.ofLp) 1 = -9
      rw [hdiff_mat]; simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hv0, hv1, Real.norm_eq_abs, sq_abs]; norm_num
  have hact_norm : (15 : ℝ) ≤ ‖(psdRankTrunc 1 (Lstar - E) - Lstar).toEuclideanLin e1‖ := by
    nlinarith [norm_nonneg ((psdRankTrunc 1 (Lstar - E) - Lstar).toEuclideanLin e1)]
  have hge15 : (15 : ℝ) ≤ Matrix.spectralNorm (psdRankTrunc 1 (Lstar - E) - Lstar) := by
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm
      (psdRankTrunc 1 (Lstar - E) - Lstar) e1
    rw [he1_norm, mul_one] at hle
    exact hact_norm.trans hle
  exact ⟨Lstar, E, Ustar, lamstar, hUstar, hanti, hpos, rfl, hE_symm, hE_half, by linarith⟩

end TruncationPerturbation

/-! ### Effective Perturbation Sequence `rmdsE` and Reusable Single-Step Helpers -/

section PerturbationSequence

/-- Effective symmetric perturbation sequence $E^k$ of RMDS-AAP satisfying
$L^{k+1} = \mathcal{H}_r^+(L^\star - E^k)$ for every $k \ge 0$. -/
noncomputable def rmdsE {n : ℕ} (D Sstar Lstar : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (ξ0 γ : ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => opB (rmdsS D r ξ0 γ 0 - Sstar)
  | k + 1 =>
    (Lstar - Matrix.lowRankTangentProj (rmdsL D r ξ0 γ (k + 1)) Lstar) +
      Matrix.lowRankTangentProj (rmdsL D r ξ0 γ (k + 1))
        (opB (rmdsS D r ξ0 γ (k + 1) - Sstar))

/-- Initial perturbation $E^0 = \mathcal{B}(S^0 - S^\star)$. -/
@[simp]
theorem rmdsE_zero {n : ℕ} (D Sstar Lstar : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (ξ0 γ : ℝ) :
    rmdsE D Sstar Lstar r ξ0 γ 0 = opB (rmdsS D r ξ0 γ 0 - Sstar) := by
  rw [rmdsE.eq_1]

/-- Iterative perturbation $E^{k+1} = (I - \mathcal{P}_{T^{k+1}})(L^\star) +
\mathcal{P}_{T^{k+1}}(\mathcal{B}(S^{k+1} - S^\star))$. -/
@[simp]
theorem rmdsE_succ {n : ℕ} (D Sstar Lstar : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    rmdsE D Sstar Lstar r ξ0 γ (k + 1) =
      (Lstar - Matrix.lowRankTangentProj (rmdsL D r ξ0 γ (k + 1)) Lstar) +
        Matrix.lowRankTangentProj (rmdsL D r ξ0 γ (k + 1))
          (opB (rmdsS D r ξ0 γ (k + 1) - Sstar)) := by
  rw [rmdsE.eq_2]

private lemma lowRankTangentProj_isSymm {n : ℕ} {L Z : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (hZ : Z.IsSymm) :
    (Matrix.lowRankTangentProj L Z).IsSymm := by
  change (Matrix.lowRankTangentProj L Z)ᵀ = Matrix.lowRankTangentProj L Z
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hL.eq, hZ.eq] using
    Matrix.conjTranspose_lowRankTangentProj L Z

/-- Symmetry of every perturbation matrix `rmdsE D Sstar Lstar r ξ0 γ k`. -/
theorem rmdsE_isSymm {n : ℕ} {D Sstar Lstar : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hSstar : Sstar.IsSymm) (hLstar : Lstar.IsSymm)
    (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    (rmdsE D Sstar Lstar r ξ0 γ k).IsSymm := by
  cases k with
  | zero =>
      rw [rmdsE_zero]
      exact opB_isSymm ((rmdsS_isSymm hD r ξ0 γ 0).sub hSstar)
  | succ k =>
      rw [rmdsE_succ]
      have hLk := rmdsL_isSymm D r ξ0 γ (k + 1)
      have hB := opB_isSymm ((rmdsS_isSymm hD r ξ0 γ (k + 1)).sub hSstar)
      exact (hLstar.sub (lowRankTangentProj_isSymm hLk hLstar)).add
        (lowRankTangentProj_isSymm hLk hB)

/-- Uniform truncation representation $L^{k+1} = \mathcal{H}_r^+(L^\star - E^k)$ for all $k \ge 0$.
-/
theorem rmdsL_succ_eq_psdRankTrunc_sub_rmdsE {n : ℕ} (hn : 1 ≤ n)
    {D Sstar Lstar : Matrix (Fin n) (Fin n) ℝ}
    (hLstar : Lstar.IsSymm) (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hD : D = opA Lstar + Sstar) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    rmdsL D r ξ0 γ (k + 1) = psdRankTrunc r (Lstar - rmdsE D Sstar Lstar r ξ0 γ k) := by
  have hopB_L : opB (opA Lstar) = Lstar := opB_opA_eq_self hn hLstar h1
  cases k with
  | zero =>
      rw [rmdsL_one, rmdsE_zero, show D - rmdsS D r ξ0 γ 0 =
        opA Lstar - (rmdsS D r ξ0 γ 0 - Sstar) by rw [hD]; abel, opB_sub, hopB_L]
  | succ k =>
      rw [rmdsL_succ_succ, rmdsE_succ]
      set Lk := rmdsL D r ξ0 γ (k + 1)
      set Sk := rmdsS D r ξ0 γ (k + 1)
      have hopB_eq : opB (D - Sk) = Lstar + (-opB (Sk - Sstar)) := by
        rw [show D - Sk = opA Lstar - (Sk - Sstar) by rw [hD]; abel, opB_sub, hopB_L,
          sub_eq_add_neg]
      rw [hopB_eq, Matrix.lowRankTangentProj_add, Matrix.lowRankTangentProj_neg]
      congr 1; abel

private lemma matSupport_sub_subset_right {m n : Type*} {A B : Matrix m n ℝ}
    (h : matSupport A ⊆ matSupport B) :
    matSupport (A - B) ⊆ matSupport B := by
  intro ⟨i, j⟩ hij
  rw [mem_matSupport_iff] at hij ⊢
  intro hB0; rw [Matrix.sub_apply, hB0, sub_zero] at hij
  exact (mem_matSupport_iff B (i, j)).mp (h ((mem_matSupport_iff A (i, j)).mpr hij)) hB0

private lemma hardThresh_step_bounds {n : ℕ} {Dstar Sstar S Dest : Matrix (Fin n) (Fin n) ℝ}
    {α ξ0 g : ℝ} (hSstar : IsAlphaSparse α Sstar) (hS_symm : S.IsSymm)
    (hS_eq : S = hardThresh (ξ0 * g) (Dstar + Sstar - Dest))
    (hξ_lo : entryInfNorm Dstar ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm Dstar)
    (hg_nn : 0 ≤ g) (hDest : entryInfNorm (Dest - Dstar) ≤ entryInfNorm Dstar * g) :
    matSupport S ⊆ matSupport Sstar ∧
    entryInfNorm (S - Sstar) ≤ (4 * entryInfNorm Dstar) * g ∧
    IsAlphaSparse α (S - Sstar) := by
  have hle_xi : entryInfNorm (Dest - Dstar) ≤ ξ0 * g :=
    hDest.trans (mul_le_mul_of_nonneg_right hξ_lo hg_nn)
  have hsupp : matSupport S ⊆ matSupport Sstar := hS_eq ▸ matSupport_hardThresh_subset hle_xi
  have hinf : entryInfNorm (S - Sstar) ≤ (4 * entryInfNorm Dstar) * g := by
    have hle := entryInfNorm_hardThresh_sub_le (Sstar := Sstar) hle_xi
    rw [← hS_eq] at hle
    linarith [mul_le_mul_of_nonneg_right hξ_hi hg_nn]
  exact ⟨hsupp, hinf, hSstar.of_supp_subset (hS_symm.sub hSstar.isSymm)
    (matSupport_sub_subset_right hsupp)⟩

private lemma maxRowEuclideanNorm_opB_mul_le {n r : ℕ} (hn : 1 ≤ n) {α : ℝ}
    {Sdiff : Matrix (Fin n) (Fin n) ℝ} (hS : IsAlphaSparse α Sdiff)
    {Z : Matrix (Fin n) (Fin r) ℝ} (hJZ : centeringMatrix n * Z = Z) :
    (opB Sdiff * Z).maxRowEuclideanNorm ≤
      α * n * entryInfNorm Sdiff * Z.maxRowEuclideanNorm := by
  have heq : opB Sdiff * Z = (-(1 / 2 : ℝ)) • (centeringMatrix n * (Sdiff * Z)) := by
    rw [opB_def, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hJZ]
  rw [heq, maxRowEuclideanNorm_smul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  linarith [maxRowEuclideanNorm_centeringMatrix_mul_le hn (Sdiff * Z),
    maxRowEuclideanNorm_mul_le_of_isAlphaSparse hS Z]

private lemma spectralNorm_opB_sparse_le {n : ℕ} (hn : 1 ≤ n) {α b : ℝ}
    {Sdiff : Matrix (Fin n) (Fin n) ℝ} (hS : IsAlphaSparse α Sdiff)
    (hinf : entryInfNorm Sdiff ≤ b) :
    Matrix.spectralNorm (opB Sdiff) ≤ (1 / 2 : ℝ) * (α * n * b) := by
  have hα : 0 ≤ α := hS.nonneg_alpha hn
  calc Matrix.spectralNorm (opB Sdiff)
      ≤ (1 / 2 : ℝ) * (α * n * entryInfNorm Sdiff) :=
        (spectralNorm_opB_le hn _).trans
          (mul_le_mul_of_nonneg_left (spectralNorm_le_of_isAlphaSparse hS) (by norm_num))
    _ ≤ (1 / 2 : ℝ) * (α * n * b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinf (by positivity)) (by norm_num)

private lemma subspace_delta_step_bound {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {lamstar lam : Fin r → ℝ} {μ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hinc : IsIncoherent Ustar μ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hL : L = psdRankTrunc r (Lstar - E))
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ)
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U)) :
    (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
      6 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) *
          (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) *
          Real.sqrt (μ * r / n) +
        (2 / lamstar ⟨r - 1, by omega⟩) * (E * U).maxRowEuclideanNorm := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  have hnegE : Matrix.spectralNorm (-E) ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
    rwa [Matrix.spectralNorm_neg]
  have hL' : L = psdRankTrunc r (Lstar + (-E)) := by rwa [← sub_eq_add_neg]
  obtain ⟨_, hmul_eq, hdiff, hlam_ge, _⟩ := lam_eq_topEigVals_and_add_mul hr hrn hUstar
    hanti_star hpos_star hLstar hE_symm.neg hnegE hL' hU hanti hlam_pos hLU
  set G := svd.U * svd.Vᵀ
  set Lamstar := Matrix.diagonal lamstar
  set Lamstar_inv := Matrix.diagonal fun j ↦ (lamstar j)⁻¹
  set Lam_inv := Matrix.diagonal fun j ↦ (lam j)⁻¹
  set κ := lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩
  have hlamr_pos : 0 < lamstar ⟨r - 1, by omega⟩ := hpos_star ⟨r - 1, by omega⟩
  have hκ_ge_one : 1 ≤ κ :=
    (one_le_div hlamr_pos).mpr (hanti_star (Fin.le_def.mpr (Nat.zero_le _)))
  have hLam_mul_inv : Matrix.diagonal lam * Lam_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, (hlam_pos i).ne']
  have hLamstar_mul_inv : Lamstar * Lamstar_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, (hpos_star i).ne']
  have hU_eq : U = (Lstar - E) * U * Lam_inv := by
    calc U = U * (Matrix.diagonal lam * Lam_inv) := by rw [hLam_mul_inv, Matrix.mul_one]
      _ = ((Lstar + (-E)) * U) * Lam_inv := by rw [← Matrix.mul_assoc, ← hmul_eq]
      _ = (Lstar - E) * U * Lam_inv := by rw [← sub_eq_add_neg]
  let T1 := Ustar * ((Lamstar * (Ustarᵀ * U) - G * Lamstar) * Lamstar_inv)
  let T2 := Ustar * (Lamstar * (Ustarᵀ * U) * (Lam_inv - Lamstar_inv))
  let T3 := (E * U) * Lam_inv
  have hDelta_eq : U - Ustar * G = T1 + T2 - T3 := by
    have hUG : Ustar * G = Ustar * (G * Lamstar * Lamstar_inv) := by
      rw [Matrix.mul_assoc G Lamstar Lamstar_inv, hLamstar_mul_inv, Matrix.mul_one]
    calc U - Ustar * G
        = (Lstar - E) * U * Lam_inv - Ustar * (G * Lamstar * Lamstar_inv) := by
          conv_lhs => rw [hU_eq, hUG]
      _ = (Ustar * Lamstar * Ustarᵀ) * U * Lam_inv - E * U * Lam_inv -
            Ustar * (G * Lamstar * Lamstar_inv) := by
          rw [hLstar, Matrix.sub_mul, Matrix.sub_mul]
      _ = T1 + T2 - T3 := by
          dsimp only [T1, T2, T3]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
  have hinc' := (isIncoherent_def Ustar μ).mp hinc
  have hLam_inv_le : Matrix.spectralNorm Lam_inv ≤ 2 / lamstar ⟨r - 1, by omega⟩ := by
    rw [spectralNorm_diagonal_inv_eq hr lam hlam_pos hanti]
    exact (inv_anti₀ (by positivity) (hlam_ge ⟨r - 1, by omega⟩)).trans_eq
      (by field_simp [hlamr_pos.ne'])
  have hT1 : T1.maxRowEuclideanNorm ≤
      (2 + 2 * κ) * (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) *
        Real.sqrt (μ * r / n) := by
    have hcomm := spectralNorm_diagonal_mul_sub_mul_diagonal_of_svd hr hUstar hanti_star
      hpos_star hLstar hE_symm.neg hnegE hL' hU hanti hlam_pos hLU hsvd
    rw [Matrix.spectralNorm_neg] at hcomm
    have hdiv_le : lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) ≤
        2 * κ := by
      have hden : (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ ≤
          lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E := by linarith
      exact (div_le_div_of_nonneg_left (hpos_star ⟨0, hr⟩).le (by positivity) hden).trans_eq
        (by dsimp only [κ]; field_simp [hlamr_pos.ne'])
    have hcomm' : Matrix.spectralNorm (Lamstar * (Ustarᵀ * U) - G * Lamstar) ≤
        (2 + 2 * κ) * Matrix.spectralNorm E :=
      hcomm.trans (mul_le_mul_of_nonneg_right (by linarith) (Matrix.spectralNorm_nonneg E))
    calc T1.maxRowEuclideanNorm
        ≤ Real.sqrt (μ * r / n) *
            (Matrix.spectralNorm (Lamstar * (Ustarᵀ * U) - G * Lamstar) *
              Matrix.spectralNorm Lamstar_inv) :=
          (maxRowEuclideanNorm_mul_le _ _).trans
            (mul_le_mul hinc' (Matrix.spectralNorm_mul_le _ _)
              (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt (μ * r / n) *
            (((2 + 2 * κ) * Matrix.spectralNorm E) * (lamstar ⟨r - 1, by omega⟩)⁻¹) := by
          rw [spectralNorm_diagonal_inv_eq hr lamstar hpos_star hanti_star]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcomm' (inv_nonneg.mpr hlamr_pos.le))
            (Real.sqrt_nonneg _)
      _ = (2 + 2 * κ) * (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) *
            Real.sqrt (μ * r / n) := by rw [div_eq_mul_inv]; ring
  have hT2 : T2.maxRowEuclideanNorm ≤
      (2 * κ) * (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) *
        Real.sqrt (μ * r / n) := by
    have hb_nn : 0 ≤ 2 * Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩ ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (Matrix.spectralNorm_nonneg E)) (sq_nonneg _)
    have hinv_diff : Matrix.spectralNorm (Lam_inv - Lamstar_inv) ≤
        2 * Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩ ^ 2 := by
      rw [show Lam_inv - Lamstar_inv =
          Matrix.diagonal fun j ↦ (lam j)⁻¹ - (lamstar j)⁻¹ by
        ext i j; by_cases hij : i = j <;> simp [Lam_inv, Lamstar_inv, hij]]
      refine spectralNorm_diagonal_le _ hb_nn fun j ↦ ?_
      have hj_pos : 0 < lam j * lamstar j := mul_pos (hlam_pos j) (hpos_star j)
      rw [show (lam j)⁻¹ - (lamstar j)⁻¹ = (lamstar j - lam j) / (lam j * lamstar j) by
        field_simp [(hlam_pos j).ne', (hpos_star j).ne'],
        abs_div, abs_of_pos hj_pos, abs_sub_comm]
      have hnum : |lam j - lamstar j| ≤ Matrix.spectralNorm E := by
        simpa only [Matrix.spectralNorm_neg] using hdiff j
      have hden : (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ ^ 2 ≤ lam j * lamstar j := by
        have h2 : lamstar ⟨r - 1, by omega⟩ ≤ lamstar j :=
          hanti_star (show j ≤ ⟨r - 1, by omega⟩ from Fin.le_def.mpr (Nat.le_pred_of_lt j.2))
        exact (by ring : (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ ^ 2 =
          ((1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩) * lamstar ⟨r - 1, by omega⟩).trans_le
          (mul_le_mul (hlam_ge j) h2 hlamr_pos.le (hlam_pos j).le)
      exact (div_le_div₀ (Matrix.spectralNorm_nonneg E) hnum (by positivity) hden).trans_eq
        (by field_simp [hlamr_pos.ne'])
    have hH_le : Matrix.spectralNorm (Ustarᵀ * U) ≤ 1 :=
      (spectralNorm_transpose_mul_le_isOrthonormalCols hUstar U).trans hU.spectralNorm_le_one
    have hprod_le : Matrix.spectralNorm (Lamstar * (Ustarᵀ * U) * (Lam_inv - Lamstar_inv)) ≤
        (2 * κ) * (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) := by
      calc Matrix.spectralNorm (Lamstar * (Ustarᵀ * U) * (Lam_inv - Lamstar_inv))
          ≤ (Matrix.spectralNorm Lamstar * Matrix.spectralNorm (Ustarᵀ * U)) *
              (2 * Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩ ^ 2) :=
            (Matrix.spectralNorm_mul_le _ _).trans
              (mul_le_mul (Matrix.spectralNorm_mul_le _ _) hinv_diff
                (Matrix.spectralNorm_nonneg _)
                (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)))
        _ ≤ (lamstar ⟨0, hr⟩ * 1) *
              (2 * Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩ ^ 2) := by
            rw [spectralNorm_diagonal_eq hr lamstar (fun j ↦ (hpos_star j).le) hanti_star]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hH_le (hpos_star ⟨0, hr⟩).le) hb_nn
        _ = (2 * κ) * (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) := by
            dsimp only [κ]; field_simp [hlamr_pos.ne']
    exact (maxRowEuclideanNorm_mul_le _ _).trans
      ((mul_le_mul hinc' hprod_le (Matrix.spectralNorm_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hT3 : T3.maxRowEuclideanNorm ≤
      (2 / lamstar ⟨r - 1, by omega⟩) * (E * U).maxRowEuclideanNorm :=
    (maxRowEuclideanNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hLam_inv_le
        (E * U).maxRowEuclideanNorm_nonneg).trans_eq (mul_comm _ _))
  have htri : (U - Ustar * G).maxRowEuclideanNorm ≤
      T1.maxRowEuclideanNorm + T2.maxRowEuclideanNorm + T3.maxRowEuclideanNorm := by
    rw [hDelta_eq]
    linarith [maxRowEuclideanNorm_sub_le (T1 + T2) T3, maxRowEuclideanNorm_add_le T1 T2]
  have h6k := mul_le_mul_of_nonneg_right (by linarith : 2 + 2 * κ + 2 * κ ≤ 6 * κ)
    (mul_nonneg (div_nonneg (Matrix.spectralNorm_nonneg E) hlamr_pos.le)
      (Real.sqrt_nonneg (μ * r / n)))
  linarith

private lemma lam_le_twenty_one_div_twenty {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {lamstar lam : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE20 : Matrix.spectralNorm E ≤ (1 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hL : L = psdRankTrunc r (Lstar - E))
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ)
    (j : Fin r) :
    lam j ≤ (21 / 20 : ℝ) * lamstar ⟨0, hr⟩ := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  have hE : Matrix.spectralNorm (-E) ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
    rw [Matrix.spectralNorm_neg]; linarith [hpos_star ⟨r - 1, by omega⟩]
  have hL' : L = psdRankTrunc r (Lstar + (-E)) := by rwa [← sub_eq_add_neg]
  obtain ⟨_, _, hdiff, _, _⟩ := lam_eq_topEigVals_and_add_mul hr hrn hUstar hanti_star
    hpos_star hLstar hE_symm.neg hE hL' hU hanti hlam_pos hLU
  have hj_weyl : lam j - lamstar j ≤ Matrix.spectralNorm E := by
    simpa only [Matrix.spectralNorm_neg] using (abs_sub_le_iff.mp (hdiff j)).1
  linarith [hanti_star (show (⟨0, hr⟩ : Fin r) ≤ j from Fin.le_def.mpr (Nat.zero_le _)),
    hanti_star (show (⟨0, hr⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ from Fin.le_def.mpr (Nat.zero_le _))]

private lemma maxRowEuclideanNorm_U_le_two {n r : ℕ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {μ : ℝ}
    (hinc : IsIncoherent Ustar μ)
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U))
    (hDelta : (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n)) :
    U.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n) := by
  obtain ⟨hGtG, _⟩ := orthogonal_rotation_of_isCompactSVD hsvd
  calc U.maxRowEuclideanNorm
      ≤ (Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm +
          (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm := by
        conv_lhs => rw [show U = Ustar * (svd.U * svd.Vᵀ) + (U - Ustar * (svd.U * svd.Vᵀ)) by abel]
        exact maxRowEuclideanNorm_add_le _ _
    _ = Ustar.maxRowEuclideanNorm + (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm := by
        rw [maxRowEuclideanNorm_mul_of_orthogonal Ustar hGtG]
    _ ≤ Real.sqrt (μ * r / n) + Real.sqrt (μ * r / n) :=
        add_le_add ((isIncoherent_def Ustar μ).mp hinc) hDelta
    _ = 2 * Real.sqrt (μ * r / n) := by ring

private lemma entryInfNorm_sub_Lstar_step {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {lamstar lam : Fin r → ℝ}
    {μ α cD cE g : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar)
    (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hinc : IsIncoherent Ustar μ)
    (hα_nn : 0 ≤ α) (hcE_nn : 0 ≤ cE) (hg_nn : 0 ≤ g)
    (hE_symm : E.IsSymm)
    (hE20 : Matrix.spectralNorm E ≤ (1 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hE_op : Matrix.spectralNorm E ≤ cE * (α * n) * entryInfNorm (opA Lstar) * g)
    (hL : L = psdRankTrunc r (Lstar - E))
    (hU : U.IsOrthonormalCols) (hanti_lam : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ)
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U))
    (hDelta : (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
      cD * (α * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) * n) *
        (entryInfNorm (opA Lstar) / lamstar ⟨r - 1, by omega⟩) *
        Real.sqrt (μ * r / n) * g)
    (hU_row : U.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n))
    (hlam_le : ∀ j, lam j ≤ (21 / 20 : ℝ) * lamstar ⟨0, hr⟩) :
    entryInfNorm (L - Lstar) ≤
      ((63 / 20 : ℝ) * cD + 7 * cE) *
        (α * μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2) *
        entryInfNorm (opA Lstar) * g := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hr.trans (le_of_isOrthonormalCols hUstar))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlamr_pos : 0 < lamstar ⟨r - 1, by omega⟩ := hpos ⟨r - 1, by omega⟩
  obtain ⟨hμ1, hsq_u⟩ := one_le_mu_and_sq_le_of_isIncoherent hr hUstar hinc
  set Dstar := opA Lstar
  set κ := lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩
  have hκ_ge_one : 1 ≤ κ :=
    (one_le_div hlamr_pos).mpr (hanti (Fin.le_def.mpr (Nat.zero_le _)))
  have hE_half : Matrix.spectralNorm (-E) ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
    rw [Matrix.spectralNorm_neg]; linarith
  have hL_add : L = psdRankTrunc r (Lstar + (-E)) := by rwa [← sub_eq_add_neg]
  have hL_pert := entryInfNorm_sub_le_of_psdRankTrunc hr hUstar hanti hpos hLstar
    hE_symm.neg hE_half hL_add hU hanti_lam hlam_pos hLU hsvd
  rw [Matrix.spectralNorm_neg] at hL_pert
  have hdiag_le : Matrix.spectralNorm (Matrix.diagonal lam) ≤
      (21 / 20 : ℝ) * lamstar ⟨0, hr⟩ := by
    rw [spectralNorm_diagonal_eq hr lam (fun j ↦ (hlam_pos j).le) hanti_lam]
    exact hlam_le ⟨0, hr⟩
  have hsqrt_sq : Real.sqrt (μ * r / n) * Real.sqrt (μ * r / n) = μ * r / n :=
    Real.mul_self_sqrt (by positivity)
  have hsum_row : U.maxRowEuclideanNorm + Ustar.maxRowEuclideanNorm ≤
      3 * Real.sqrt (μ * r / n) := by linarith [(isIncoherent_def Ustar μ).mp hinc]
  have hcD_rhs_nn : 0 ≤ cD * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
      Real.sqrt (μ * r / n) * g :=
    (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm_nonneg.trans hDelta
  have hpart1 : (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm *
      (U.maxRowEuclideanNorm + Ustar.maxRowEuclideanNorm) *
      Matrix.spectralNorm (Matrix.diagonal lam) ≤
      ((63 / 20 : ℝ) * cD) * (α * μ * r * κ ^ 2) * entryInfNorm Dstar * g := by
    calc (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm *
            (U.maxRowEuclideanNorm + Ustar.maxRowEuclideanNorm) *
            Matrix.spectralNorm (Matrix.diagonal lam)
        ≤ (cD * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
            Real.sqrt (μ * r / n) * g) *
            (3 * Real.sqrt (μ * r / n)) * ((21 / 20 : ℝ) * lamstar ⟨0, hr⟩) := by
          refine mul_le_mul (mul_le_mul hDelta hsum_row
            (add_nonneg U.maxRowEuclideanNorm_nonneg Ustar.maxRowEuclideanNorm_nonneg)
            hcD_rhs_nn) hdiag_le (Matrix.spectralNorm_nonneg _)
            (mul_nonneg hcD_rhs_nn (by positivity))
      _ = ((63 / 20 : ℝ) * cD) * (α * κ * (n * (Real.sqrt (μ * r / n) * Real.sqrt (μ * r / n))) *
            (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) * entryInfNorm Dstar * g := by ring
      _ = ((63 / 20 : ℝ) * cD) * (α * μ * r * κ ^ 2) * entryInfNorm Dstar * g := by
          rw [hsqrt_sq]; dsimp only [κ]; field_simp [hn_pos.ne']
  have hα_k1 : α * μ * r * κ ≤ α * μ * r * κ ^ 2 :=
    (mul_one (α * μ * r * κ)).symm.trans_le
      ((mul_le_mul_of_nonneg_left hκ_ge_one (by positivity)).trans_eq (by ring))
  have hpart2 : (3 + 4 * κ) * Ustar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E ≤
      (7 * cE) * (α * μ * r * κ ^ 2) * entryInfNorm Dstar * g := by
    calc (3 + 4 * κ) * Ustar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E
        ≤ (7 * κ) * (μ * r / n) * (cE * (α * n) * entryInfNorm Dstar * g) :=
          mul_le_mul (mul_le_mul (by linarith) hsq_u (sq_nonneg _) (by positivity))
            hE_op (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = (7 * cE) * (α * μ * r * κ) * (entryInfNorm Dstar * g) := by field_simp [hn_pos.ne']
      _ ≤ (7 * cE) * (α * μ * r * κ ^ 2) * (entryInfNorm Dstar * g) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hα_k1 (by positivity))
            (mul_nonneg (entryInfNorm_nonneg _) hg_nn)
      _ = (7 * cE) * (α * μ * r * κ ^ 2) * entryInfNorm Dstar * g := by ring
  linarith

end PerturbationSequence

/-! ### Initialization Phase (`sec:3.2`) -/

section InitializationPhase

/-- Initialization guarantees of RMDS-AAP: under
$\alpha \le \frac{1}{560} \frac{\gamma}{\mu r \kappa^2}$ with $\gamma \in [\frac{1}{3}, 1]$,
$S^0$ has support inside $\mathrm{supp}(S^\star)$,
$\|S^0 - S^\star\|_\infty \le 4\|D^\star\|_\infty$,
$\|E^0\|_2 \le 2(\alpha n)\|D^\star\|_\infty \le \frac{1}{20}\lambda_r^\star$,
$\|\Delta^1\|_{2,\infty} \le 40(\alpha\kappa n)\frac{\|D^\star\|_\infty}{\lambda_r^\star}
\sqrt{\frac{\mu r}{n}}$, and $\|L^1 - L^\star\|_\infty \le \frac{1}{4}\|D^\star\|_\infty \gamma$. -/
theorem rmds_init_bounds {n r : ℕ} (hr : 1 ≤ r)
    {D Lstar Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar)
    (hD : D = opA Lstar + Sstar)
    (hξ_lo : entryInfNorm (opA Lstar) ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm (opA Lstar))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ ≤ 1)
    (hα : α ≤ (1 / 560 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2))) :
    matSupport (rmdsS D r ξ0 γ 0) ⊆ matSupport Sstar ∧
    entryInfNorm (rmdsS D r ξ0 γ 0 - Sstar) ≤ 4 * entryInfNorm (opA Lstar) ∧
    Matrix.spectralNorm (rmdsE D Sstar Lstar r ξ0 γ 0) ≤
      2 * (α * n) * entryInfNorm (opA Lstar) ∧
    Matrix.spectralNorm (rmdsE D Sstar Lstar r ξ0 γ 0) ≤
      (1 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩ ∧
    (∃ (U : Matrix (Fin n) (Fin r) ℝ) (lam : Fin r → ℝ),
      U.IsOrthonormalCols ∧ Antitone lam ∧ (∀ j, 0 < lam j) ∧
        rmdsL D r ξ0 γ 1 = U * Matrix.diagonal lam * Uᵀ) ∧
    (∀ (U : Matrix (Fin n) (Fin r) ℝ) (lam : Fin r → ℝ),
      U.IsOrthonormalCols → Antitone lam → (∀ j, 0 < lam j) →
      rmdsL D r ξ0 γ 1 = U * Matrix.diagonal lam * Uᵀ →
      ∀ (svd : Matrix.CompactSVD r r r), svd.IsCompactSVD (Ustarᵀ * U) →
        (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
          40 * (α * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) * n) *
            (entryInfNorm (opA Lstar) / lamstar ⟨r - 1, by omega⟩) *
            Real.sqrt (μ * r / n) ∧
        U.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n) ∧
        (∀ j, lam j ≤ (21 / 20 : ℝ) * lamstar ⟨0, hr⟩)) ∧
    entryInfNorm (rmdsL D r ξ0 γ 1 - Lstar) ≤ (entryInfNorm (opA Lstar) / 4) * γ := by
  obtain ⟨hn2, hμ1, hα_nn, hDstar_pos⟩ :=
    params_pos_of_assumptions hr hUstar hpos hLstar h1 hinc hSstar
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlamr_pos : 0 < lamstar ⟨r - 1, by omega⟩ := hpos ⟨r - 1, by omega⟩
  set Dstar := opA Lstar
  set κ := lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩
  have hκ_ge_one : 1 ≤ κ :=
    (one_le_div hlamr_pos).mpr (hanti (Fin.le_def.mpr (Nat.zero_le _)))
  have hden_pos : 0 < μ * r * κ ^ 2 := by positivity
  have hα_prod : α * μ * r * κ ^ 2 ≤ (1 / 560 : ℝ) * γ :=
    (by ring : α * μ * r * κ ^ 2 = α * (μ * r * κ ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_right hα hden_pos.le).trans_eq (by field_simp [hden_pos.ne']))
  have hα_k1 : α * μ * r * κ ≤ α * μ * r * κ ^ 2 :=
    (mul_one (α * μ * r * κ)).symm.trans_le
      ((mul_le_mul_of_nonneg_left hκ_ge_one (by positivity)).trans_eq (by ring))
  have hDstar_div_lamr : (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) ≤
      4 * (α * μ * r * κ) :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (entryInfNorm_opA_Lstar_le_of_isIncoherent hr hUstar hanti hpos hLstar hinc)
        hlamr_pos.le) (by positivity)).trans_eq
      (by dsimp only [κ]; field_simp [hn_pos.ne', hlamr_pos.ne'])
  have hLstar_symm : Lstar.IsSymm := isSymm_of_eq_mul_diagonal hLstar
  have hD_symm : D.IsSymm := hD ▸ (opA_isSymm hLstar_symm).add hSstar.isSymm
  obtain ⟨hS0_supp, hS0_inf, hS0_sparse⟩ :=
    hardThresh_step_bounds (Dest := 0) (g := 1) hSstar (rmdsS_isSymm hD_symm r ξ0 γ 0)
      (by rw [rmdsS_zero, mul_one, hD, sub_zero]) hξ_lo hξ_hi zero_le_one
      (by simp [entryInfNorm_neg])
  rw [mul_one] at hS0_inf
  set E0 := rmdsE D Sstar Lstar r ξ0 γ 0
  have hE0_symm : E0.IsSymm := rmdsE_isSymm hD_symm hSstar.isSymm hLstar_symm r ξ0 γ 0
  have hE0_op : Matrix.spectralNorm E0 ≤ 2 * (α * n) * entryInfNorm Dstar := by
    dsimp only [E0]; rw [rmdsE_zero]
    exact (spectralNorm_opB_sparse_le hn1 hS0_sparse hS0_inf).trans_eq (by ring)
  have hE0_small : Matrix.spectralNorm E0 ≤ (1 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
    have hm := mul_le_mul_of_nonneg_right hDstar_div_lamr hlamr_pos.le
    rw [show (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
        lamstar ⟨r - 1, by omega⟩ = (α * n) * entryInfNorm Dstar by
      field_simp [hlamr_pos.ne']] at hm
    exact (hE0_op.trans (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith : 8 * (α * μ * r * κ) ≤ 1 / 20) hlamr_pos.le)
  have hE0_half : Matrix.spectralNorm (-E0) ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
    rw [Matrix.spectralNorm_neg]; linarith
  have hL1_eq : rmdsL D r ξ0 γ 1 = psdRankTrunc r (Lstar - E0) :=
    rmdsL_succ_eq_psdRankTrunc_sub_rmdsE hn1 hLstar_symm h1 hD r ξ0 γ 0
  have hL1_eq_add : rmdsL D r ξ0 γ 1 = psdRankTrunc r (Lstar + (-E0)) := by
    rwa [← sub_eq_add_neg]
  have hex_decomp := exists_decomp_of_psdRankTrunc hr hUstar hanti hpos hLstar
    hE0_symm.neg hE0_half hL1_eq_add
  have hsubspace : ∀ (U : Matrix (Fin n) (Fin r) ℝ) (lam : Fin r → ℝ),
      U.IsOrthonormalCols → Antitone lam → (∀ j, 0 < lam j) →
      rmdsL D r ξ0 γ 1 = U * Matrix.diagonal lam * Uᵀ →
      ∀ (svd : Matrix.CompactSVD r r r), svd.IsCompactSVD (Ustarᵀ * U) →
        (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
          40 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
            Real.sqrt (μ * r / n) ∧
        U.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n) ∧
        (∀ j, lam j ≤ (21 / 20 : ℝ) * lamstar ⟨0, hr⟩) := by
    intro U lam hU hanti_lam hlam_pos hLU svd hsvd
    set G := svd.U * svd.Vᵀ
    set Delta := U - Ustar * G
    obtain ⟨hGtG, _⟩ := orthogonal_rotation_of_isCompactSVD hsvd
    have hJUstar := centeringMatrix_mul_of_eq_mul_diagonal hn1 hUstar hpos hLstar h1
    have hJU := centeringMatrix_mul_of_eq_mul_diagonal hn1 hU hlam_pos hLU
      (rmdsL_mulVec_ones hn1 hD_symm r ξ0 γ 1)
    have hJDelta : centeringMatrix n * Delta = Delta := by
      dsimp only [Delta]; rw [Matrix.mul_sub, hJU, ← Matrix.mul_assoc, hJUstar]
    have hE0_U : (E0 * U).maxRowEuclideanNorm ≤
        4 * (α * n) * entryInfNorm Dstar * Real.sqrt (μ * r / n) +
          4 * (α * n) * entryInfNorm Dstar * Delta.maxRowEuclideanNorm := by
      have hterm1 : (E0 * Ustar).maxRowEuclideanNorm ≤
          4 * (α * n) * entryInfNorm Dstar * Real.sqrt (μ * r / n) := by
        dsimp only [E0]; rw [rmdsE_zero]
        exact (maxRowEuclideanNorm_opB_mul_le hn1 hS0_sparse hJUstar).trans <|
          (mul_le_mul (mul_le_mul_of_nonneg_left hS0_inf (by positivity))
            ((isIncoherent_def Ustar μ).mp hinc)
            Ustar.maxRowEuclideanNorm_nonneg (by positivity)).trans_eq (by ring)
      have hterm2 : (E0 * Delta).maxRowEuclideanNorm ≤
          4 * (α * n) * entryInfNorm Dstar * Delta.maxRowEuclideanNorm := by
        dsimp only [E0]; rw [rmdsE_zero]
        exact (maxRowEuclideanNorm_opB_mul_le hn1 hS0_sparse hJDelta).trans <|
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS0_inf (by positivity))
            Delta.maxRowEuclideanNorm_nonneg).trans_eq (by ring)
      rw [show E0 * U = (E0 * Ustar) * G + E0 * Delta by
        dsimp only [Delta]; rw [Matrix.mul_sub, Matrix.mul_assoc]; abel]
      linarith [maxRowEuclideanNorm_add_le ((E0 * Ustar) * G) (E0 * Delta),
        maxRowEuclideanNorm_mul_of_orthogonal (E0 * Ustar) hGtG]
    have hstep := subspace_delta_step_bound hr hUstar hanti hpos hLstar hinc hE0_symm
      (by linarith) hL1_eq hU hanti_lam hlam_pos hLU hsvd
    have hhalf_delta : (2 / lamstar ⟨r - 1, by omega⟩) *
        (4 * (α * n) * entryInfNorm Dstar * Delta.maxRowEuclideanNorm) ≤
        (1 / 2 : ℝ) * Delta.maxRowEuclideanNorm := by
      have hcoeff : (2 / lamstar ⟨r - 1, by omega⟩) * (4 * (α * n) * entryInfNorm Dstar) ≤
          1 / 2 := by
        rw [show (2 / lamstar ⟨r - 1, by omega⟩) * (4 * (α * n) * entryInfNorm Dstar) =
            8 * ((α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩)) by ring]
        linarith
      exact (by ring : (2 / lamstar ⟨r - 1, by omega⟩) *
        (4 * (α * n) * entryInfNorm Dstar * Delta.maxRowEuclideanNorm) =
        ((2 / lamstar ⟨r - 1, by omega⟩) * (4 * (α * n) * entryInfNorm Dstar)) *
          Delta.maxRowEuclideanNorm).trans_le
        (mul_le_mul_of_nonneg_right hcoeff Delta.maxRowEuclideanNorm_nonneg)
    have hDelta_raw : Delta.maxRowEuclideanNorm ≤
        (12 * κ * (Matrix.spectralNorm E0 / lamstar ⟨r - 1, by omega⟩) +
          16 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩)) *
          Real.sqrt (μ * r / n) := by
      have hmul_T3 := mul_le_mul_of_nonneg_left hE0_U (by positivity : 0 ≤ 2 / lamstar ⟨r - 1, _⟩)
      have hdist : (2 / lamstar ⟨r - 1, by omega⟩) *
          (4 * (α * n) * entryInfNorm Dstar * Real.sqrt (μ * r / n) +
            4 * (α * n) * entryInfNorm Dstar * Delta.maxRowEuclideanNorm) =
          8 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
            Real.sqrt (μ * r / n) +
          (2 / lamstar ⟨r - 1, by omega⟩) *
            (4 * (α * n) * entryInfNorm Dstar * Delta.maxRowEuclideanNorm) := by ring
      linarith
    have hDelta_40 : Delta.maxRowEuclideanNorm ≤
        40 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
          Real.sqrt (μ * r / n) := by
      have h12 : 12 * κ * (Matrix.spectralNorm E0 / lamstar ⟨r - 1, by omega⟩) ≤
          24 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE0_op hlamr_pos.le)
          (by positivity)).trans_eq (by ring)
      have h16 : 16 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) ≤
          16 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) :=
        (by ring : 16 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) =
          1 * (16 * α * n * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩))).trans_le
          ((mul_le_mul_of_nonneg_right hκ_ge_one (by positivity)).trans_eq (by ring))
      exact hDelta_raw.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    have hDelta_one : Delta.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := by
      have hm := mul_le_mul_of_nonneg_left hDstar_div_lamr (by positivity : 0 ≤ 40 * κ)
      exact (hDelta_40.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.sqrt_nonneg _))).trans_eq (one_mul _)
    exact ⟨hDelta_40, maxRowEuclideanNorm_U_le_two hinc hsvd hDelta_one, fun j ↦
      lam_le_twenty_one_div_twenty hr hUstar hanti hpos hLstar hE0_symm hE0_small hL1_eq
        hU hanti_lam hlam_pos hLU j⟩
  have hL1_inf : entryInfNorm (rmdsL D r ξ0 γ 1 - Lstar) ≤ (entryInfNorm Dstar / 4) * γ := by
    obtain ⟨U1, lam1, hU1, hanti1, hpos1, hLU1⟩ := hex_decomp
    let svd1 : Matrix.CompactSVD r r r :=
      (Matrix.canonicalThinSVD (Ustarᵀ * U1)).castRank (min_self r)
    have hsvd1 : svd1.IsCompactSVD (Ustarᵀ * U1) :=
      (Matrix.isOrderedThinSVD_canonicalThinSVD (Ustarᵀ * U1)).1.castRank (min_self r)
    obtain ⟨hDelta1, hU1_row, hlam1_le⟩ :=
      hsubspace U1 lam1 hU1 hanti1 hpos1 hLU1 svd1 hsvd1
    have hstep := entryInfNorm_sub_Lstar_step hr hUstar hanti hpos hLstar hinc hα_nn
      (by norm_num : (0 : ℝ) ≤ 2) zero_le_one hE0_symm hE0_small (by simpa using hE0_op) hL1_eq
      hU1 hanti1 hpos1 hLU1 hsvd1 (by simpa using hDelta1) hU1_row hlam1_le
    calc entryInfNorm (rmdsL D r ξ0 γ 1 - Lstar)
        ≤ 140 * (α * μ * r * κ ^ 2) * entryInfNorm Dstar := by linarith
      _ ≤ 140 * ((1 / 560 : ℝ) * γ) * entryInfNorm Dstar :=
          mul_le_mul_of_nonneg_right (by linarith) hDstar_pos.le
      _ = (entryInfNorm Dstar / 4) * γ := by ring
  exact ⟨hS0_supp, hS0_inf, hE0_op, hE0_small, hex_decomp, hsubspace, hL1_inf⟩

end InitializationPhase

/-! ### Iteration Phase (`sec:3.3`) and Main Linear Convergence Theorem (`thm:main`) -/

section IterationPhase

private lemma b1_row_bound {n r : ℕ} (hr : 1 ≤ r)
    {Lstar Lk Ek : Matrix (Fin n) (Fin n) ℝ}
    {Ustar Uk : Matrix (Fin n) (Fin r) ℝ} {lamstar lamk : Fin r → ℝ} {μ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hEk_symm : Ek.IsSymm)
    (hEk20 : Matrix.spectralNorm Ek ≤ (1 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hLk_eq : Lk = psdRankTrunc r (Lstar - Ek))
    (hUk : Uk.IsOrthonormalCols) (hantik : Antitone lamk) (hlamk_pos : ∀ j, 0 < lamk j)
    (hLUk : Lk = Uk * Matrix.diagonal lamk * Ukᵀ)
    {svdk : Matrix.CompactSVD r r r} (hsvdk : svdk.IsCompactSVD (Ustarᵀ * Uk))
    (hDeltak : (Uk - Ustar * (svdk.U * svdk.Vᵀ)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n))
    (hUk_row : Uk.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n)) :
    (Lstar - Matrix.lowRankTangentProj Lk Lstar).maxRowEuclideanNorm ≤
      3 * Real.sqrt (μ * r / n) * Matrix.spectralNorm Ek := by
  have hlamr_pos : 0 < lamstar ⟨r - 1, by omega⟩ := hpos_star ⟨r - 1, by omega⟩
  have hEk_half : Matrix.spectralNorm (-Ek) ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
    rw [Matrix.spectralNorm_neg]; linarith
  have hLk_add : Lk = psdRankTrunc r (Lstar + (-Ek)) := by rwa [← sub_eq_add_neg]
  set Pk := Uk * Ukᵀ
  set Gk := svdk.U * svdk.Vᵀ
  set Deltak := Uk - Ustar * Gk
  obtain ⟨hGktGk, hGkGkt⟩ := orthogonal_rotation_of_isCompactSVD hsvdk
  have hGkt_orth : Gkᵀᵀ * Gkᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hGkGkt
  have hLstar_proj : Ustar * Ustarᵀ * Lstar = Lstar := by
    rw [hLstar]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ustarᵀ Ustar, Matrix.isOrthonormalCols_iff.mp hUstar, Matrix.one_mul]
  have hLk_perp : Lk * (1 - Pk) = 0 := by
    dsimp only [Pk]; rw [hLUk, Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ukᵀ Uk, Matrix.isOrthonormalCols_iff.mp hUk, Matrix.one_mul, sub_self]
  have hfact : Lstar - Matrix.lowRankTangentProj Lk Lstar =
      ((1 - Pk) * Ustar) * (Ustarᵀ * (Lstar - Lk) * (1 - Pk)) := by
    have hcompl : Lstar - Matrix.lowRankTangentProj Lk Lstar = (1 - Pk) * Lstar * (1 - Pk) := by
      rw [lowRankTangentProj_eq_proj_formula hUk hlamk_pos hLUk]
      dsimp only [Pk]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hrhs : Ustarᵀ * (Lstar - Lk) * (1 - Pk) = Ustarᵀ * Lstar * (1 - Pk) := by
      rw [Matrix.mul_sub Ustarᵀ Lstar Lk, Matrix.sub_mul, Matrix.mul_assoc Ustarᵀ Lk (1 - Pk),
        hLk_perp, Matrix.mul_zero, sub_zero]
    rw [hcompl, hrhs]
    conv_lhs => rw [← hLstar_proj]
    simp only [Matrix.mul_assoc]
  have hperp_Uk : (1 - Pk) * Uk = 0 := by
    dsimp only [Pk]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hUk,
      Matrix.mul_one, sub_self]
  have hperp_Ustar : (1 - Pk) * Ustar = -(Deltak - Uk * (Ukᵀ * Deltak)) * Gkᵀ := by
    have hUstar_eq : Ustar = Uk * Gkᵀ - Deltak * Gkᵀ := by
      dsimp only [Deltak]
      rw [Matrix.sub_mul, Matrix.mul_assoc Ustar Gk Gkᵀ, hGkGkt, Matrix.mul_one, sub_sub_cancel]
    have hPD : (1 - Pk) * Deltak = Deltak - Uk * (Ukᵀ * Deltak) := by
      dsimp only [Pk]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hUstar_eq, Matrix.mul_sub, ← Matrix.mul_assoc (1 - Pk) Uk, hperp_Uk, Matrix.zero_mul,
      zero_sub, ← Matrix.mul_assoc (1 - Pk) Deltak, hPD, Matrix.neg_mul]
  have hrot := spectralNorm_sub_rotation_le hr hUstar hanti_star hpos_star hLstar hEk_symm.neg
    hEk_half hLk_add hUk hantik hlamk_pos hLUk hsvdk
  rw [Matrix.spectralNorm_neg] at hrot
  have hrot_19 : Matrix.spectralNorm (Ustarᵀ * Uk - Gk) ≤ 1 / 19 := by
    have hden : (19 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩ ≤
        lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm Ek := by linarith
    exact (hrot.trans (div_le_div₀ (by positivity) hEk20 (by positivity) hden)).trans_eq
      (by field_simp [hlamr_pos.ne'])
  have hUktD_norm : Matrix.spectralNorm (Ukᵀ * Deltak) ≤ 1 / 19 := by
    have hUkt_Deltak : Ukᵀ * Deltak = -(Ustarᵀ * Uk - Gk)ᵀ * Gk := by
      dsimp only [Deltak]
      rw [Matrix.mul_sub, Matrix.isOrthonormalCols_iff.mp hUk, Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.transpose_transpose, neg_sub, Matrix.sub_mul, hGktGk,
        Matrix.mul_assoc]
    rw [hUkt_Deltak, Matrix.neg_mul, Matrix.spectralNorm_neg]
    exact (spectralNorm_mul_le_isOrthonormalCols_right _
      (Matrix.isOrthonormalCols_iff.mpr hGktGk)).trans
      ((Matrix.spectralNorm_transpose _).le.trans hrot_19)
  have hleft_row : ((1 - Pk) * Ustar).maxRowEuclideanNorm ≤
      (21 / 19 : ℝ) * Real.sqrt (μ * r / n) := by
    rw [hperp_Ustar, maxRowEuclideanNorm_mul_of_orthogonal _ hGkt_orth, maxRowEuclideanNorm_neg]
    have hmul_row := maxRowEuclideanNorm_mul_le Uk (Ukᵀ * Deltak)
    have hprod_le : Uk.maxRowEuclideanNorm * Matrix.spectralNorm (Ukᵀ * Deltak) ≤
        (2 * Real.sqrt (μ * r / n)) * (1 / 19 : ℝ) :=
      mul_le_mul hUk_row hUktD_norm (Matrix.spectralNorm_nonneg _) (by positivity)
    linarith [maxRowEuclideanNorm_sub_le Deltak (Uk * (Ukᵀ * Deltak))]
  have hright_spec : Matrix.spectralNorm (Ustarᵀ * (Lstar - Lk) * (1 - Pk)) ≤
      2 * Matrix.spectralNorm Ek := by
    have h2Ek := spectralNorm_psdRankTrunc_sub_le_two_mul hr hUstar hanti_star hpos_star hLstar
      hEk_symm.neg hEk_half
    rw [← hLk_add, Matrix.spectralNorm_neg] at h2Ek
    exact (((Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul (spectralNorm_transpose_mul_le_isOrthonormalCols hUstar _)
        hUk.spectralNorm_one_sub_mul_transpose_self_le_one
        (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))).trans_eq
      (by rw [mul_one, Matrix.spectralNorm_sub_rev])).trans h2Ek
  rw [hfact]
  have hprod := (maxRowEuclideanNorm_mul_le _ _).trans
    (mul_le_mul hleft_row hright_spec (Matrix.spectralNorm_nonneg _) (by positivity))
  have hnn := mul_nonneg (Real.sqrt_nonneg (μ * r / n)) (Matrix.spectralNorm_nonneg Ek)
  linarith

/-- Full inductive convergence invariant of RMDS-AAP: under
$\alpha \le \frac{1}{1624} \frac{\gamma}{\mu r \kappa^2}$ and $\gamma \in [\frac{1}{3}, 1]$,
every iterate $k \ge 0$ satisfies the spectral perturbation bound on $E^k$, the row-wise
$(2,\infty)$ subspace alignment bound on $\Delta^{k+1}$, and the entrywise $\ell_\infty$ bounds on
$S^k - S^\star$ and $L^{k+1} - L^\star$. -/
theorem rmds_iteration_invariant {n r : ℕ} (hr : 1 ≤ r)
    {D Lstar Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar)
    (hD : D = opA Lstar + Sstar)
    (hξ_lo : entryInfNorm (opA Lstar) ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm (opA Lstar))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ ≤ 1)
    (hα : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2)))
    (k : ℕ) :
    Matrix.spectralNorm (rmdsE D Sstar Lstar r ξ0 γ k) ≤
      4 * (α * n) * entryInfNorm (opA Lstar) * γ ^ k ∧
    Matrix.spectralNorm (rmdsE D Sstar Lstar r ξ0 γ k) ≤
      (1 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩ ∧
    (∀ (U : Matrix (Fin n) (Fin r) ℝ) (lam : Fin r → ℝ),
      U.IsOrthonormalCols → Antitone lam → (∀ j, 0 < lam j) →
      rmdsL D r ξ0 γ (k + 1) = U * Matrix.diagonal lam * Uᵀ →
      ∀ (svd : Matrix.CompactSVD r r r), svd.IsCompactSVD (Ustarᵀ * U) →
        (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
          120 * (α * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) * n) *
            (entryInfNorm (opA Lstar) / lamstar ⟨r - 1, by omega⟩) *
            Real.sqrt (μ * r / n) * γ ^ k ∧
        U.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n) ∧
        (∀ j, lam j ≤ (21 / 20 : ℝ) * lamstar ⟨0, hr⟩)) ∧
    (∃ (U : Matrix (Fin n) (Fin r) ℝ) (lam : Fin r → ℝ),
      U.IsOrthonormalCols ∧ Antitone lam ∧ (∀ j, 0 < lam j) ∧
        rmdsL D r ξ0 γ (k + 1) = U * Matrix.diagonal lam * Uᵀ) ∧
    entryInfNorm (rmdsL D r ξ0 γ (k + 1) - Lstar) ≤
      (entryInfNorm (opA Lstar) / 4) * γ ^ (k + 1) ∧
    matSupport (rmdsS D r ξ0 γ k) ⊆ matSupport Sstar ∧
    entryInfNorm (rmdsS D r ξ0 γ k - Sstar) ≤
      (4 * entryInfNorm (opA Lstar)) * γ ^ k := by
  obtain ⟨hn2, hμ1, hα_nn, hDstar_pos⟩ :=
    params_pos_of_assumptions hr hUstar hpos hLstar h1 hinc hSstar
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlamr_pos : 0 < lamstar ⟨r - 1, by omega⟩ := hpos ⟨r - 1, by omega⟩
  have hγ_pos : 0 < γ := by linarith
  set Dstar := opA Lstar
  set κ := lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩
  have hκ_ge_one : 1 ≤ κ :=
    (one_le_div hlamr_pos).mpr (hanti (Fin.le_def.mpr (Nat.zero_le _)))
  have hden_pos : 0 < μ * r * κ ^ 2 := by positivity
  have hα_prod : α * μ * r * κ ^ 2 ≤ (1 / 1624 : ℝ) * γ :=
    (by ring : α * μ * r * κ ^ 2 = α * (μ * r * κ ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_right hα hden_pos.le).trans_eq (by field_simp [hden_pos.ne']))
  have hα_k1 : α * μ * r * κ ≤ α * μ * r * κ ^ 2 :=
    (mul_one (α * μ * r * κ)).symm.trans_le
      ((mul_le_mul_of_nonneg_left hκ_ge_one (by positivity)).trans_eq (by ring))
  have hDstar_div_lamr : (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) ≤
      4 * (α * μ * r * κ) :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (entryInfNorm_opA_Lstar_le_of_isIncoherent hr hUstar hanti hpos hLstar hinc)
        hlamr_pos.le) (by positivity)).trans_eq
      (by dsimp only [κ]; field_simp [hn_pos.ne', hlamr_pos.ne'])
  have hLstar_symm : Lstar.IsSymm := isSymm_of_eq_mul_diagonal hLstar
  have hD_symm : D.IsSymm := hD ▸ (opA_isSymm hLstar_symm).add hSstar.isSymm
  induction k with
  | zero =>
      have hα_560 : α ≤ (1 / 560 : ℝ) * (γ / (μ * r * κ ^ 2)) :=
        hα.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      obtain ⟨hS0_supp, hS0_inf, hE0_op, hE0_small, hex1, hsub1, hL1_inf⟩ :=
        rmds_init_bounds hr hUstar hanti hpos hLstar h1 hinc hSstar hD hξ_lo hξ_hi
          hγ_lo hγ_hi hα_560
      refine ⟨?_, hE0_small, ?_, hex1, ?_, hS0_supp, ?_⟩
      · rw [pow_zero, mul_one]; linarith [show 0 ≤ (α * n) * entryInfNorm Dstar by positivity]
      · intro U lam hU hanti_lam hlam_pos hLU svd hsvd
        obtain ⟨hD40, hUrow, hlam_le⟩ := hsub1 U lam hU hanti_lam hlam_pos hLU svd hsvd
        refine ⟨?_, hUrow, hlam_le⟩
        rw [pow_zero, mul_one]
        linarith [show 0 ≤ (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
          Real.sqrt (μ * r / n) by positivity]
      · simpa only [Nat.zero_add, pow_one] using hL1_inf
      · simpa only [pow_zero, mul_one] using hS0_inf
  | succ k ih =>
      obtain ⟨ih_E_op, ih_E_small, ih_sub, ih_ex, ih_L_inf, _, _⟩ := ih
      set Lk1 := rmdsL D r ξ0 γ (k + 1)
      set Sk1 := rmdsS D r ξ0 γ (k + 1)
      set Ek := rmdsE D Sstar Lstar r ξ0 γ k
      set Ek1 := rmdsE D Sstar Lstar r ξ0 γ (k + 1)
      set Lk2 := rmdsL D r ξ0 γ (k + 2)
      have hγk_nn : 0 ≤ γ ^ k := pow_nonneg hγ_pos.le k
      have hγk_le_one : γ ^ k ≤ 1 := pow_le_one₀ hγ_pos.le hγ_hi
      have hγk1_nn : 0 ≤ γ ^ (k + 1) := pow_nonneg hγ_pos.le (k + 1)
      have hγk1_le_one : γ ^ (k + 1) ≤ 1 := pow_le_one₀ hγ_pos.le hγ_hi
      have hSk1_eq : Sk1 = hardThresh (ξ0 * γ ^ (k + 1)) (Dstar + Sstar - opA Lk1) := by
        dsimp only [Sk1]; rw [rmdsS_succ]
        change hardThresh (ξ0 * γ ^ (k + 1)) (D - opA Lk1) = _; rw [hD]
      obtain ⟨hSk1_supp, hSk1_inf, hSk1_sparse⟩ :=
        hardThresh_step_bounds hSstar (rmdsS_isSymm hD_symm r ξ0 γ (k + 1)) hSk1_eq
          hξ_lo hξ_hi hγk1_nn (by
            rw [show opA Lk1 - Dstar = opA (Lk1 - Lstar) from (opA_sub Lk1 Lstar).symm]
            linarith [entryInfNorm_opA_le (Lk1 - Lstar)])
      have hBmat_spec : Matrix.spectralNorm (opB (Sk1 - Sstar)) ≤
          2 * (α * n) * entryInfNorm Dstar * γ ^ (k + 1) :=
        (spectralNorm_opB_sparse_le hn1 hSk1_sparse hSk1_inf).trans_eq (by ring)
      have hEk_symm : Ek.IsSymm := rmdsE_isSymm hD_symm hSstar.isSymm hLstar_symm r ξ0 γ k
      have hEk1_symm : Ek1.IsSymm :=
        rmdsE_isSymm hD_symm hSstar.isSymm hLstar_symm r ξ0 γ (k + 1)
      have hLk1_eq : Lk1 = psdRankTrunc r (Lstar - Ek) :=
        rmdsL_succ_eq_psdRankTrunc_sub_rmdsE hn1 hLstar_symm h1 hD r ξ0 γ k
      have hEk_half : Matrix.spectralNorm (-Ek) ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
        rw [Matrix.spectralNorm_neg]; linarith
      have hLk1_sub_le : Matrix.spectralNorm (Lk1 - Lstar) ≤ 2 * Matrix.spectralNorm Ek := by
        have h := spectralNorm_psdRankTrunc_sub_le_two_mul hr hUstar hanti hpos hLstar
          hEk_symm.neg hEk_half
        rwa [← sub_eq_add_neg, ← hLk1_eq, Matrix.spectralNorm_neg] at h
      have hEk1_op : Matrix.spectralNorm Ek1 ≤
          4 * (α * n) * entryInfNorm Dstar * γ ^ (k + 1) := by
        have hcurv : Matrix.spectralNorm (Lstar - Matrix.lowRankTangentProj Lk1 Lstar) ≤
            (4 / 3 : ℝ) * (α * n) * entryInfNorm Dstar * γ ^ (k + 1) := by
          have ht := spectralNorm_sub_lowRankTangentProj_le hr Lk1 hUstar hanti hpos hLstar
          have hsq : Matrix.spectralNorm (Lk1 - Lstar) ^ 2 / lamstar ⟨r - 1, by omega⟩ ≤
              4 * (Matrix.spectralNorm Ek / lamstar ⟨r - 1, by omega⟩) *
                Matrix.spectralNorm Ek :=
            (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hLk1_sub_le 2)
              hlamr_pos.le).trans_eq (by ring)
          have h1_step : Matrix.spectralNorm Ek / lamstar ⟨r - 1, by omega⟩ ≤
              16 * (α * μ * r * κ) := by
            have h1 := div_le_div_of_nonneg_right
              (ih_E_op.trans (mul_le_mul_of_nonneg_left hγk_le_one (by positivity))) hlamr_pos.le
            have h2 : (4 * (α * n) * entryInfNorm Dstar * 1) / lamstar ⟨r - 1, by omega⟩ =
                4 * ((α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩)) := by ring
            linarith
          exact ((ht.trans hsq).trans
            (mul_le_mul (by linarith : 4 * (Matrix.spectralNorm Ek / lamstar ⟨r - 1, by omega⟩) ≤
              (1 / 3 : ℝ) * γ) ih_E_op (Matrix.spectralNorm_nonneg _) (by positivity))).trans_eq
            (by rw [pow_succ]; ring)
        have ht := spectralNorm_lowRankTangentProj_le (rmdsL_isSymm D r ξ0 γ (k + 1))
          (opB (Sk1 - Sstar))
        dsimp only [Ek1]; rw [rmdsE_succ]
        linarith [Matrix.spectralNorm_add_le (Lstar - Matrix.lowRankTangentProj Lk1 Lstar)
          (Matrix.lowRankTangentProj Lk1 (opB (Sk1 - Sstar)))]
      have hEk1_small : Matrix.spectralNorm Ek1 ≤ (1 / 20 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
        have hm := mul_le_mul_of_nonneg_right hDstar_div_lamr hlamr_pos.le
        rw [show (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
            lamstar ⟨r - 1, by omega⟩ = (α * n) * entryInfNorm Dstar by
          field_simp [hlamr_pos.ne']] at hm
        have h1 := mul_le_mul_of_nonneg_left hγk1_le_one
          (by positivity : 0 ≤ 4 * (α * n) * entryInfNorm Dstar)
        exact (hEk1_op.trans (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith : 16 * (α * μ * r * κ) ≤ 1 / 20) hlamr_pos.le)
      have hEk1_half : Matrix.spectralNorm (-Ek1) ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ := by
        rw [Matrix.spectralNorm_neg]; linarith
      have hLk2_eq : Lk2 = psdRankTrunc r (Lstar - Ek1) :=
        rmdsL_succ_eq_psdRankTrunc_sub_rmdsE hn1 hLstar_symm h1 hD r ξ0 γ (k + 1)
      have hLk2_add : Lk2 = psdRankTrunc r (Lstar + (-Ek1)) := by rwa [← sub_eq_add_neg]
      have hEk1_row : Ek1.maxRowEuclideanNorm ≤
          3 * Real.sqrt (μ * r / n) * Matrix.spectralNorm Ek +
            12 * (α * n) * entryInfNorm Dstar * γ ^ (k + 1) * Real.sqrt (μ * r / n) := by
        obtain ⟨Uk, lamk, hUk, hantik, hlamk_pos, hLUk⟩ := ih_ex
        let svdk : Matrix.CompactSVD r r r :=
          (Matrix.canonicalThinSVD (Ustarᵀ * Uk)).castRank (min_self r)
        have hsvdk : svdk.IsCompactSVD (Ustarᵀ * Uk) :=
          (Matrix.isOrderedThinSVD_canonicalThinSVD (Ustarᵀ * Uk)).1.castRank (min_self r)
        obtain ⟨hDeltak_120, hUk_row, _⟩ := ih_sub Uk lamk hUk hantik hlamk_pos hLUk svdk hsvdk
        have hDeltak_one :
            (Uk - Ustar * (svdk.U * svdk.Vᵀ)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := by
          have hm := mul_le_mul_of_nonneg_left hDstar_div_lamr (by positivity : 0 ≤ 120 * κ)
          have hgk := mul_le_mul_of_nonneg_left hγk_le_one
            (by positivity :
              0 ≤ 120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩))
          rw [show 120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
              Real.sqrt (μ * r / n) * γ ^ k =
              (120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) * γ ^ k) *
              Real.sqrt (μ * r / n) by ring] at hDeltak_120
          exact (hDeltak_120.trans (mul_le_mul_of_nonneg_right (by linarith)
            (Real.sqrt_nonneg _))).trans_eq (one_mul _)
        have hB1 := b1_row_bound hr hUstar hanti hpos hLstar hEk_symm ih_E_small hLk1_eq
          hUk hantik hlamk_pos hLUk hsvdk hDeltak_one hUk_row
        set Bmat := opB (Sk1 - Sstar)
        set Pk := Uk * Ukᵀ
        have hB2_split : Matrix.lowRankTangentProj Lk1 Bmat =
            Uk * (Ukᵀ * Bmat * (1 - Pk)) + (Bmat * Uk) * Ukᵀ := by
          rw [lowRankTangentProj_eq_proj_formula hUk hlamk_pos hLUk]
          dsimp only [Pk]; simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
        have hB21 : (Uk * (Ukᵀ * Bmat * (1 - Pk))).maxRowEuclideanNorm ≤
            4 * (α * n) * entryInfNorm Dstar * γ ^ (k + 1) * Real.sqrt (μ * r / n) := by
          have hmid : Matrix.spectralNorm (Ukᵀ * Bmat * (1 - Pk)) ≤ Matrix.spectralNorm Bmat :=
            ((Matrix.spectralNorm_mul_le _ _).trans
              (mul_le_mul (spectralNorm_transpose_mul_le_isOrthonormalCols hUk Bmat)
                hUk.spectralNorm_one_sub_mul_transpose_self_le_one
                (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))).trans_eq (mul_one _)
          exact ((maxRowEuclideanNorm_mul_le _ _).trans
            (mul_le_mul hUk_row (hmid.trans hBmat_spec)
              (Matrix.spectralNorm_nonneg _) (by positivity))).trans_eq (by ring)
        have hJUk := centeringMatrix_mul_of_eq_mul_diagonal hn1 hUk hlamk_pos hLUk
          (rmdsL_mulVec_ones hn1 hD_symm r ξ0 γ (k + 1))
        have hB22 : ((Bmat * Uk) * Ukᵀ).maxRowEuclideanNorm ≤
            8 * (α * n) * entryInfNorm Dstar * γ ^ (k + 1) * Real.sqrt (μ * r / n) := by
          have hUkt_le : Matrix.spectralNorm Ukᵀ ≤ 1 := by
            rw [Matrix.spectralNorm_transpose]; exact hUk.spectralNorm_le_one
          exact (((maxRowEuclideanNorm_mul_le _ _).trans
            ((mul_le_mul_of_nonneg_left hUkt_le
              (Bmat * Uk).maxRowEuclideanNorm_nonneg).trans_eq (mul_one _))).trans
            ((maxRowEuclideanNorm_opB_mul_le hn1 hSk1_sparse hJUk).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hSk1_inf (by positivity))
                hUk_row Uk.maxRowEuclideanNorm_nonneg (by positivity)))).trans_eq (by ring)
        dsimp only [Ek1]; rw [rmdsE_succ, hB2_split]
        linarith [maxRowEuclideanNorm_add_le (Lstar - Matrix.lowRankTangentProj Lk1 Lstar)
            (Uk * (Ukᵀ * Bmat * (1 - Pk)) + (Bmat * Uk) * Ukᵀ),
          maxRowEuclideanNorm_add_le (Uk * (Ukᵀ * Bmat * (1 - Pk))) ((Bmat * Uk) * Ukᵀ)]
      have hex2 := exists_decomp_of_psdRankTrunc hr hUstar hanti hpos hLstar
        hEk1_symm.neg hEk1_half hLk2_add
      have hsub2 : ∀ (U : Matrix (Fin n) (Fin r) ℝ) (lam : Fin r → ℝ),
          U.IsOrthonormalCols → Antitone lam → (∀ j, 0 < lam j) →
          Lk2 = U * Matrix.diagonal lam * Uᵀ →
          ∀ (svd : Matrix.CompactSVD r r r), svd.IsCompactSVD (Ustarᵀ * U) →
            (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
              120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                Real.sqrt (μ * r / n) * γ ^ (k + 1) ∧
            U.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n) ∧
            (∀ j, lam j ≤ (21 / 20 : ℝ) * lamstar ⟨0, hr⟩) := by
        intro U lam hU hanti_lam hlam_pos hLU svd hsvd
        have hstep := subspace_delta_step_bound hr hUstar hanti hpos hLstar hinc hEk1_symm
          (by linarith) hLk2_eq hU hanti_lam hlam_pos hLU hsvd
        have hEk1U : (Ek1 * U).maxRowEuclideanNorm ≤ Ek1.maxRowEuclideanNorm :=
          (maxRowEuclideanNorm_mul_le _ _).trans
            ((mul_le_mul_of_nonneg_left hU.spectralNorm_le_one
              Ek1.maxRowEuclideanNorm_nonneg).trans_eq (mul_one _))
        have hT3_le : (2 / lamstar ⟨r - 1, by omega⟩) * (Ek1 * U).maxRowEuclideanNorm ≤
            (6 * (Matrix.spectralNorm Ek / lamstar ⟨r - 1, by omega⟩) +
              24 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) * γ ^ (k + 1)) *
              Real.sqrt (μ * r / n) :=
          (mul_le_mul_of_nonneg_left (hEk1U.trans hEk1_row) (by positivity)).trans_eq (by ring)
        have hDelta_120 : (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
            120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
              Real.sqrt (μ * r / n) * γ ^ (k + 1) := by
          have hterm_Ek1 : 6 * κ * (Matrix.spectralNorm Ek1 / lamstar ⟨r - 1, by omega⟩) ≤
              24 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                γ ^ (k + 1) :=
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hEk1_op hlamr_pos.le)
              (by positivity)).trans_eq (by ring)
          have h3g : γ ^ k ≤ 3 * γ ^ (k + 1) := by
            rw [pow_succ]
            exact (mul_one (γ ^ k)).symm.trans_le
              ((mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 3 * γ) hγk_nn).trans_eq
                (by ring))
          have hterm_Ek : 6 * (Matrix.spectralNorm Ek / lamstar ⟨r - 1, by omega⟩) ≤
              72 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                γ ^ (k + 1) := by
            have h1 : 6 * (Matrix.spectralNorm Ek / lamstar ⟨r - 1, by omega⟩) ≤
                24 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) * γ ^ k :=
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ih_E_op hlamr_pos.le)
                (by norm_num)).trans_eq (by ring)
            have h2 : 24 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) * γ ^ k ≤
                1 * (72 * α * n * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                  γ ^ (k + 1)) :=
              (mul_le_mul_of_nonneg_left h3g (by positivity)).trans_eq (by ring)
            exact (h1.trans h2).trans
              ((mul_le_mul_of_nonneg_right hκ_ge_one (by positivity)).trans_eq (by ring))
          have hterm_24 : 24 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
              γ ^ (k + 1) ≤
              24 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                γ ^ (k + 1) :=
            (by ring : 24 * (α * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                γ ^ (k + 1) =
              1 * (24 * α * n * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                γ ^ (k + 1))).trans_le
              ((mul_le_mul_of_nonneg_right hκ_ge_one (by positivity)).trans_eq (by ring))
          have hsum_coeff := mul_le_mul_of_nonneg_right
            (add_le_add hterm_Ek1 (add_le_add hterm_Ek hterm_24)) (Real.sqrt_nonneg (μ * r / n))
          linarith
        have hDelta_one : (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm ≤
            Real.sqrt (μ * r / n) := by
          have hm := mul_le_mul_of_nonneg_left hDstar_div_lamr (by positivity : 0 ≤ 120 * κ)
          have hgk := mul_le_mul_of_nonneg_left hγk1_le_one
            (by positivity :
              0 ≤ 120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩))
          rw [show 120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
              Real.sqrt (μ * r / n) * γ ^ (k + 1) =
              (120 * (α * κ * n) * (entryInfNorm Dstar / lamstar ⟨r - 1, by omega⟩) *
                γ ^ (k + 1)) * Real.sqrt (μ * r / n) by ring] at hDelta_120
          exact (hDelta_120.trans (mul_le_mul_of_nonneg_right (by linarith)
            (Real.sqrt_nonneg _))).trans_eq (one_mul _)
        exact ⟨hDelta_120, maxRowEuclideanNorm_U_le_two hinc hsvd hDelta_one, fun j ↦
          lam_le_twenty_one_div_twenty hr hUstar hanti hpos hLstar hEk1_symm hEk1_small hLk2_eq
            hU hanti_lam hlam_pos hLU j⟩
      have hLk2_inf : entryInfNorm (Lk2 - Lstar) ≤ (entryInfNorm Dstar / 4) * γ ^ (k + 2) := by
        obtain ⟨U2, lam2, hU2, hanti2, hpos2, hLU2⟩ := hex2
        let svd2 := (Matrix.canonicalThinSVD (Ustarᵀ * U2)).castRank (min_self r)
        have hsvd2 : svd2.IsCompactSVD (Ustarᵀ * U2) :=
          (Matrix.isOrderedThinSVD_canonicalThinSVD (Ustarᵀ * U2)).1.castRank (min_self r)
        obtain ⟨hDelta2, hU2_row, hlam2_le⟩ := hsub2 U2 lam2 hU2 hanti2 hpos2 hLU2 svd2 hsvd2
        have hstep := entryInfNorm_sub_Lstar_step hr hUstar hanti hpos hLstar hinc hα_nn
          (by norm_num : (0 : ℝ) ≤ 4) hγk1_nn hEk1_symm hEk1_small hEk1_op hLk2_eq
          hU2 hanti2 hpos2 hLU2 hsvd2 hDelta2 hU2_row hlam2_le
        exact ((by linarith : entryInfNorm (Lk2 - Lstar) ≤
            406 * (α * μ * r * κ ^ 2) * (entryInfNorm Dstar * γ ^ (k + 1))).trans
          (mul_le_mul_of_nonneg_right
            (by linarith : 406 * (α * μ * r * κ ^ 2) ≤ (1 / 4 : ℝ) * γ) (by positivity))).trans_eq
          (by rw [pow_succ _ (k + 1)]; ring)
      exact ⟨hEk1_op, hEk1_small, hsub2, hex2, hLk2_inf, hSk1_supp, hSk1_inf⟩

/-- Main linear convergence guarantee of RMDS-AAP in Gram/EDM form: if
$\|D^\star\|_\infty \le \xi^0 \le 3\|D^\star\|_\infty$, $\gamma \in [\frac{1}{3}, 1)$, and
$\alpha \le \frac{1}{1624} \frac{\gamma}{\mu r \kappa^2}$, then for every $k \ge 0$,
$\mathrm{supp}(S^k) \subseteq \mathrm{supp}(S^\star)$,
$\|S^k - S^\star\|_\infty \le (4\|D^\star\|_\infty)\gamma^k$, and
$\|L^{k+1} - L^\star\|_\infty \le \frac{\|D^\star\|_\infty}{4}\gamma^{k+1}$. -/
theorem rmds_aap_linear_convergence {n r : ℕ} (hr : 1 ≤ r)
    {D Lstar Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar) (hD : D = opA Lstar + Sstar)
    (hξ_lo : entryInfNorm (opA Lstar) ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm (opA Lstar))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ < 1)
    (hα : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2))) (k : ℕ) :
    matSupport (rmdsS D r ξ0 γ k) ⊆ matSupport Sstar ∧
    entryInfNorm (rmdsS D r ξ0 γ k - Sstar) ≤ (4 * entryInfNorm (opA Lstar)) * γ ^ k ∧
    entryInfNorm (rmdsL D r ξ0 γ (k + 1) - Lstar) ≤
      (entryInfNorm (opA Lstar) / 4) * γ ^ (k + 1) := by
  obtain ⟨_, _, _, _, hL_inf, hS_supp, hS_inf⟩ :=
    rmds_iteration_invariant hr hUstar hanti hpos hLstar h1 hinc hSstar hD hξ_lo hξ_hi
      hγ_lo hγ_hi.le hα k
  exact ⟨hS_supp, hS_inf, hL_inf⟩

/-- Point-cloud form of the RMDS-AAP linear convergence guarantee for an $n \times r$ configuration
matrix $X$ with centered Gram matrix $L^\star = X_c X_c^T$ and clean squared-distance matrix
$D^\star = \mathrm{edmFromPoints}(X)$. -/
theorem rmds_aap_linear_convergence_points {n r : ℕ} (hr : 1 ≤ r) (X : Matrix (Fin n) (Fin r) ℝ)
    {D Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hgram : centeredMatrix X * (centeredMatrix X)ᵀ =
      Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar)
    (hD : D = edmFromPoints X + Sstar)
    (hξ_lo : entryInfNorm (edmFromPoints X) ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm (edmFromPoints X))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ < 1)
    (hα : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2))) (k : ℕ) :
    matSupport (rmdsS D r ξ0 γ k) ⊆ matSupport Sstar ∧
    entryInfNorm (rmdsS D r ξ0 γ k - Sstar) ≤ (4 * entryInfNorm (edmFromPoints X)) * γ ^ k ∧
    entryInfNorm (rmdsL D r ξ0 γ (k + 1) - centeredMatrix X * (centeredMatrix X)ᵀ) ≤
      (entryInfNorm (edmFromPoints X) / 4) * γ ^ (k + 1) := by
  have hn1 : 1 ≤ n := hr.trans (le_of_isOrthonormalCols hUstar)
  have h1 := centered_gram_mulVec_ones hn1 X
  rw [edmFromPoints_eq_opA_centered X] at hD hξ_lo hξ_hi ⊢
  exact rmds_aap_linear_convergence hr hUstar hanti hpos hgram h1 hinc hSstar hD hξ_lo hξ_hi
    hγ_lo hγ_hi hα k

/-- Concrete non-degenerate $4$-point centered configuration inhabiting all hypotheses of
`rmds_aap_linear_convergence`. -/
theorem rmds_aap_assumptions_nonvacuous :
    ∃ (D Lstar Sstar : Matrix (Fin 4) (Fin 4) ℝ)
      (Ustar : Matrix (Fin 4) (Fin 1) ℝ) (lamstar : Fin 1 → ℝ) (μ α ξ0 γ : ℝ),
      Ustar.IsOrthonormalCols ∧ Antitone lamstar ∧ (∀ j, 0 < lamstar j) ∧
      Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧
      Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
      IsIncoherent Ustar μ ∧ IsAlphaSparse α Sstar ∧
      D = opA Lstar + Sstar ∧
      entryInfNorm (opA Lstar) ≤ ξ0 ∧ ξ0 ≤ 3 * entryInfNorm (opA Lstar) ∧
      (1 / 3 : ℝ) ≤ γ ∧ γ < 1 ∧
      α ≤ (1 / 1624 : ℝ) *
        (γ / (μ * (1 : ℕ) * (lamstar ⟨0, by decide⟩ / lamstar ⟨0, by decide⟩) ^ 2)) := by
  let Ustar : Matrix (Fin 4) (Fin 1) ℝ := !![1 / 2; 1 / 2; -1 / 2; -1 / 2]
  let lamstar : Fin 1 → ℝ := ![4]
  let Lstar : Matrix (Fin 4) (Fin 4) ℝ := Ustar * Matrix.diagonal lamstar * Ustarᵀ
  let Sstar : Matrix (Fin 4) (Fin 4) ℝ := 0
  let D : Matrix (Fin 4) (Fin 4) ℝ := opA Lstar + Sstar
  refine ⟨D, Lstar, Sstar, Ustar, lamstar, 1, 0, entryInfNorm (opA Lstar), 1 / 2,
    ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, le_rfl, ?_, by norm_num, by norm_num, by positivity⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Ustar, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  · intro i j _; fin_cases i; fin_cases j; rfl
  · intro j; fin_cases j; simp [lamstar]
  · have hU1 : Ustarᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
      ext j; fin_cases j; simp [Ustar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    dsimp only [Lstar]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU1, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  · rw [isIncoherent_def]
    have hsqrt : Real.sqrt ((1 : ℝ) * (1 : ℕ) / (4 : ℕ)) = 1 / 2 := by
      rw [show ((1 : ℝ) * (1 : ℕ) / (4 : ℕ)) = (1 / 2 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    refine (Matrix.maxRowEuclideanNorm_le_iff _ (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> simp [Ustar]
  · rw [isAlphaSparse_def]; exact ⟨Matrix.isSymm_zero, fun _ ↦ by simp [Sstar]⟩
  · linarith [entryInfNorm_nonneg (opA Lstar)]

end IterationPhase

end Papers.arxiv_2501_02208

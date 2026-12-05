module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Selime Gürol, John W.
   Pearson, Anthony T. Weaver, "Block Alpha-Circulant Preconditioners for All-at-Once
   Diffusion-Based Covariance Operators", arXiv:2506.03947, https://arxiv.org/abs/2506.03947.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2506_03947.Defs
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Convergence of Nested Chebyshev Semi-Iteration for Shifted Block Systems

Formalizes Section 3 (`sec:ApproxPrecond`, Sections 3.0–3.3) of `arXiv:2506.03947`
(`Resubmission.tex`): spectral geometry of the scaled $\ell$-th roots of unity $\lambda_j$ and
normal shifted blocks $B_j = A - \lambda_j I_n$, exact operator-norm error identities for
polynomial iterative methods, Axelsson's Chebyshev iteration count for real SPD shifts
(Theorem 3), the complex shifted Chebyshev residual bound and guaranteed convergence
(Proposition 1), the asymptotic convergence factor bound (Lemma 3), the real-part comparison
theorem $\rho(\lambda_j) < \rho(\Re(\lambda_j)) = \sigma_j$ (Theorem 4), and the
Opfer–Schober degree-$1$ minimax optimality comparison (Proposition 2).

## Main declarations

- `Papers.arxiv_2506_03947.norm_scaledRoot`, `Papers.arxiv_2506_03947.scaledRoot_zero`,
  `Papers.arxiv_2506_03947.scaledRoot_half`, `Papers.arxiv_2506_03947.scaledRoot_conj`,
  `Papers.arxiv_2506_03947.scaledRoot_im_ne_zero`,
  `Papers.arxiv_2506_03947.scaledRoot_re_strictAnti_firstHalf`,
  `Papers.arxiv_2506_03947.scaledRoot_re_strictMono_secondHalf`.
- `Papers.arxiv_2506_03947.shiftedBlock_isNormal`,
  `Papers.arxiv_2506_03947.shiftedBlock_eq_unitary_conj`,
  `Papers.arxiv_2506_03947.shiftedBlock_eigenvalue_im_eq`,
  `Papers.arxiv_2506_03947.shiftedBlock_real_posDef`.
- `Papers.arxiv_2506_03947.l2_opNorm_aeval_shiftedBlock_eq_sup`,
  `Papers.arxiv_2506_03947.error_norm_le_opNorm_mul`.
- `Papers.arxiv_2506_03947.axelssonIterBound`,
  `Papers.arxiv_2506_03947.axelsson_chebyshev_iteration_bound`,
  `Papers.arxiv_2506_03947.axelssonIterBound_mul_log_inv_sigma`,
  `Papers.arxiv_2506_03947.chebConvFactor_strictMono`,
  `Papers.arxiv_2506_03947.axelssonIterBound_real_zero_gt_half`.
- `Papers.arxiv_2506_03947.chebT_eq_half_pow_add`,
  `Papers.arxiv_2506_03947.re_complex_sqrt_sq_sub_one_pos`,
  `Papers.arxiv_2506_03947.norm_lt_norm_add_sqrt_sq_sub_one`,
  `Papers.arxiv_2506_03947.isGreatest_norm_complexChebResidualPoly_on_segment`,
  `Papers.arxiv_2506_03947.prop_errorbound`.
- `Papers.arxiv_2506_03947.matrixAsympConvFactor`,
  `Papers.arxiv_2506_03947.tendsto_opNorm_complexChebResidualPoly_rpow_inv`,
  `Papers.arxiv_2506_03947.lem_asymptoticrate`,
  `Papers.arxiv_2506_03947.norm_add_sqrt_sq_sub_one_gt_re`,
  `Papers.arxiv_2506_03947.thm_convergence_strict`,
  `Papers.arxiv_2506_03947.thm_convergence_le`.
- `Papers.arxiv_2506_03947.opferSchoberPoly1`,
  `Papers.arxiv_2506_03947.opferSchoberPoly1_mem_residualPolySet`,
  `Papers.arxiv_2506_03947.isGreatest_norm_opferSchoberPoly1_on_segment`,
  `Papers.arxiv_2506_03947.opferSchoberPoly1_isMinimaxOptimal`,
  `Papers.arxiv_2506_03947.prop_opferSchober_lt_chebyshev1`.

## Source correspondence

- Section 3.0 (Fig. 1, Lemma 2, Eqs. `eq:Bdecomp`, `ep_error`, `eq:norm_bound`), Section 3.1
  (Theorem 3 `thm:AxelssonIteration`), Section 3.2 (Proposition 1 `prop:errorbound`, Lemma 3
  `lem:asymptoticrate`, Theorem 4 `thm:convergence`), and Section 3.3 (Proposition 2) of
  `arXiv:2506.03947` (`Resubmission.tex`, lines 329–594).

## Formalization Notes

Lemma 2 (`lem:evals`) in `Resubmission.tex` states the imaginary part of the eigenvalues of
$B_j = A - \lambda_j I_n$ as $\Im(\lambda_j)$, whereas the proof immediately writes
$\mu_k - \Re(\lambda_j) - i\Im(\lambda_j)$; `shiftedBlock_eigenvalue_im_eq` proves the
corrected sign $-\Im(\lambda_j)$. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2506_03947

open Matrix Polynomial Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology

public section

/-! ### Section 3.0: Scaled roots of unity -/

section ScaledRoots

private lemma scaledRoot_eq_polar (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) :
    scaledRoot ℓ α j = ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j.1 : ℝ) / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [scaledRoot_def]; congr 2; push_cast; ring

private lemma scaledRoot_re_eq (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) :
    (scaledRoot ℓ α j).re =
      α ^ ((ℓ : ℝ)⁻¹) * Real.cos (2 * Real.pi * (j.1 : ℝ) / (ℓ : ℝ)) := by
  rw [scaledRoot_eq_polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re]

private lemma scaledRoot_im_eq (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) :
    (scaledRoot ℓ α j).im =
      α ^ ((ℓ : ℝ)⁻¹) * Real.sin (2 * Real.pi * (j.1 : ℝ) / (ℓ : ℝ)) := by
  rw [scaledRoot_eq_polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.exp_ofReal_mul_I_im]

/-- Every scaled $\ell$-th root of unity $\lambda_j$ has modulus $\alpha^{1/\ell}$ and real part
at most $\alpha^{1/\ell}$ for $\alpha > 0$. -/
theorem norm_scaledRoot {ℓ : ℕ} {α : ℝ} (hα : 0 < α) (j : Fin ℓ) :
    ‖scaledRoot ℓ α j‖ = α ^ ((ℓ : ℝ)⁻¹) ∧ (scaledRoot ℓ α j).re ≤ α ^ ((ℓ : ℝ)⁻¹) := by
  have hnorm : ‖scaledRoot ℓ α j‖ = α ^ ((ℓ : ℝ)⁻¹) := by
    rw [scaledRoot_eq_polar, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hα.le _), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact ⟨hnorm, hnorm ▸ Complex.re_le_norm (scaledRoot ℓ α j)⟩

/-- The $0$-th scaled root of unity equals $\alpha^{1/\ell}$. -/
theorem scaledRoot_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ℝ) :
    scaledRoot ℓ α ⟨0, hℓ⟩ = ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) := by
  rw [scaledRoot_eq_polar]; simp

/-- For even $\ell > 0$, the $(\ell/2)$-th scaled root of unity equals $-\alpha^{1/\ell}$. -/
theorem scaledRoot_half {ℓ : ℕ} (hℓ : 0 < ℓ) (heven : Even ℓ) (α : ℝ) :
    scaledRoot ℓ α ⟨ℓ / 2, Nat.div_lt_self hℓ one_lt_two⟩ = -((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) := by
  rcases heven with ⟨m, rfl⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * Real.pi * (((m + m) / 2 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = Real.pi := by
    rw [show (m + m) / 2 = m by omega]; push_cast; field_simp [hm]; ring
  rw [scaledRoot_eq_polar]; dsimp only; rw [harg, Complex.exp_pi_mul_I, mul_neg_one]

/-- Conjugate symmetry $\lambda_j = \overline{\lambda_{\ell - j}}$ for $0 < j < \ell$. -/
theorem scaledRoot_conj {ℓ : ℕ} (α : ℝ) {j : Fin ℓ} (hj : 0 < j.1) :
    scaledRoot ℓ α j =
      starRingEnd ℂ (scaledRoot ℓ α ⟨ℓ - j.1, Nat.sub_lt (Nat.zero_lt_of_lt j.2) hj⟩) := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt j.2).ne'
  have hangle : 2 * Real.pi * ((ℓ - j.1 : ℕ) : ℝ) / (ℓ : ℝ) =
      2 * Real.pi - 2 * Real.pi * (j.1 : ℝ) / (ℓ : ℝ) := by
    rw [Nat.cast_sub j.2.le]; field_simp [hℓ]
  apply Complex.ext
  · simp only [Complex.conj_re, scaledRoot_re_eq, hangle, Real.cos_two_pi_sub]
  · simp only [Complex.conj_im, scaledRoot_im_eq, hangle, Real.sin_two_pi_sub, mul_neg, neg_neg]

/-- For even $\ell$ and $\alpha > 0$, scaled roots with $0 < j < \ell / 2$ have strictly positive
imaginary part. -/
theorem scaledRoot_im_pos_of_lt_half {ℓ : ℕ} (heven : Even ℓ) {α : ℝ} (hα : 0 < α)
    {j : Fin ℓ} (hj0 : 0 < j.1) (hjh : j.1 < ℓ / 2) : 0 < (scaledRoot ℓ α j).im := by
  rw [scaledRoot_im_eq]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hjpos : (0 : ℝ) < (j.1 : ℝ) := Nat.cast_pos.mpr hj0
  have hθ_lt : 2 * Real.pi * (j.1 : ℝ) / (ℓ : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hℓpos]
    rcases heven with ⟨m, rfl⟩
    have : 2 * (j.1 : ℝ) < ((m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j.1 < m + m)
    nlinarith [Real.pi_pos]
  exact mul_pos (Real.rpow_pos_of_pos hα _)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos]) hθ_lt)

/-- For even $\ell$ and $\alpha > 0$, scaled roots with $\ell / 2 < j < \ell$ have strictly
negative imaginary part. -/
theorem scaledRoot_im_neg_of_half_lt {ℓ : ℕ} (heven : Even ℓ) {α : ℝ} (hα : 0 < α)
    {j : Fin ℓ} (hjh : ℓ / 2 < j.1) : (scaledRoot ℓ α j).im < 0 := by
  have hj0 : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le _) hjh
  have him : (scaledRoot ℓ α j).im =
      -(scaledRoot ℓ α ⟨ℓ - j.1, Nat.sub_lt (Nat.zero_lt_of_lt j.2) hj0⟩).im := by
    simpa [Complex.conj_im] using congr_arg Complex.im (scaledRoot_conj α hj0)
  rw [him, neg_lt_zero]
  rcases heven with ⟨m, rfl⟩
  exact scaledRoot_im_pos_of_lt_half ⟨m, rfl⟩ hα (by dsimp; omega) (by dsimp; omega)

/-- For even $\ell$ and $\alpha > 0$, every non-real scaled root ($j \ne 0, \ell / 2$) has nonzero
imaginary part. -/
theorem scaledRoot_im_ne_zero {ℓ : ℕ} (heven : Even ℓ) {α : ℝ} (hα : 0 < α)
    {j : Fin ℓ} (hj0 : j.1 ≠ 0) (hjh : j.1 ≠ ℓ / 2) : (scaledRoot ℓ α j).im ≠ 0 := by
  rcases lt_or_gt_of_ne hjh with hlt | hgt
  · exact (scaledRoot_im_pos_of_lt_half heven hα (Nat.pos_of_ne_zero hj0) hlt).ne'
  · exact (scaledRoot_im_neg_of_half_lt heven hα hgt).ne

/-- On the upper half-circle ($0 \le k < j \le \ell / 2$), $\Re(\lambda_j) < \Re(\lambda_k)$. -/
theorem scaledRoot_re_strictAnti_firstHalf {ℓ : ℕ} (heven : Even ℓ) {α : ℝ} (hα : 0 < α)
    {j k : Fin ℓ} (hkj : k.1 < j.1) (hj : j.1 ≤ ℓ / 2) :
    (scaledRoot ℓ α j).re < (scaledRoot ℓ α k).re := by
  rw [scaledRoot_re_eq, scaledRoot_re_eq]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hθj_le : 2 * Real.pi * (j.1 : ℝ) / (ℓ : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hℓpos]
    rcases heven with ⟨m, rfl⟩
    have : 2 * (j.1 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j.1 ≤ m + m)
    nlinarith [Real.pi_pos]
  exact mul_lt_mul_of_pos_left
    (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity [Real.pi_pos]) hθj_le (by gcongr))
    (Real.rpow_pos_of_pos hα _)

/-- On the lower half-circle ($\ell / 2 \le j < k < \ell$), $\Re(\lambda_j) < \Re(\lambda_k)$. -/
theorem scaledRoot_re_strictMono_secondHalf {ℓ : ℕ} (heven : Even ℓ) {α : ℝ} (hα : 0 < α)
    {j k : Fin ℓ} (hj : ℓ / 2 ≤ j.1) (hjk : j.1 < k.1) :
    (scaledRoot ℓ α j).re < (scaledRoot ℓ α k).re := by
  rcases heven with ⟨m, rfl⟩
  have hj0 : 0 < j.1 := by omega
  have hk0 : 0 < k.1 := by omega
  have hre_j : (scaledRoot (m + m) α j).re =
      (scaledRoot (m + m) α ⟨m + m - j.1, Nat.sub_lt (by omega) hj0⟩).re := by
    simpa [Complex.conj_re] using congr_arg Complex.re (scaledRoot_conj α hj0)
  have hre_k : (scaledRoot (m + m) α k).re =
      (scaledRoot (m + m) α ⟨m + m - k.1, Nat.sub_lt (by omega) hk0⟩).re := by
    simpa [Complex.conj_re] using congr_arg Complex.re (scaledRoot_conj α hk0)
  rw [hre_j, hre_k]
  exact scaledRoot_re_strictAnti_firstHalf ⟨m, rfl⟩ hα (by dsimp; omega) (by dsimp; omega)

end ScaledRoots

/-! ### Section 3.0: Lemma 2 (spectral structure of shifted blocks) and operator-norm bounds -/

section ShiftedBlockSpectral

private lemma realSymm_sub_smul_commute_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℂ) :
    Commute (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ))
      (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ))ᴴ := by
  have hH : (A.map Complex.ofReal)ᴴ = A.map Complex.ofReal := by
    ext i j
    simp only [conjTranspose_apply, map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congr_arg Complex.ofReal (congr_fun (congr_fun hA.eq i) j)
  rw [conjTranspose_sub, hH, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Commute,
    SemiconjBy]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub, smul_smul, mul_comm lam (starRingEnd ℂ lam)]
  abel

private lemma realSymm_sub_smul_eq_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (lam : ℂ) :
    ∃ V : Matrix.unitaryGroup n ℂ,
      A.map Complex.ofReal - lam • (1 : Matrix n n ℂ) =
        (V : Matrix n n ℂ) *
          Matrix.diagonal (fun k ↦ ((hA.eigenvalues k : ℝ) : ℂ) - lam) *
          (V : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := U.map Complex.ofReal
  have hV_conj : Vᴴ = Uᴴ.map Complex.ofReal := by ext i j; simp [V, conjTranspose_apply]
  have hmap_mul : ∀ X Y : Matrix n n ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hmap_one : (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hUUh : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hVVh : V * Vᴴ = 1 := by rw [hV_conj, ← hmap_mul, hUUh, hmap_one]
  have hVhV : Vᴴ * V = 1 := by rw [hV_conj, ← hmap_mul, hUhU, hmap_one]
  refine ⟨⟨V, Unitary.mem_iff.mpr ⟨hVhV, hVVh⟩⟩, ?_⟩
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hAmap : A.map Complex.ofReal =
      V * Matrix.diagonal (fun k ↦ (hA.eigenvalues k : ℂ)) * Vᴴ := by
    conv_lhs => rw [hspec]
    rw [hmap_mul, hmap_mul, ← hV_conj]
    congr 2; ext i j; simp [diagonal_apply]; split_ifs <;> simp
  have hlam : lam • (1 : Matrix n n ℂ) = V * Matrix.diagonal (fun _ ↦ lam) * Vᴴ := by
    rw [show Matrix.diagonal (fun _ : n ↦ lam) = lam • (1 : Matrix n n ℂ) by
      ext i j; simp [diagonal_apply, Matrix.one_apply]]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVh]
  rw [hAmap, hlam, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j; simp [diagonal_apply]; split_ifs <;> simp

private lemma isHermitian_eigenvalues_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : n) :
    hA.eigenvalues k ∈ Set.Icc hA.isSymm.minEigenvalue hA.isSymm.maxEigenvalue := by
  have hv_ne : (⇑(hA.eigenvectorBasis k) : n → ℝ) ≠ 0 := fun h0 ↦ by
    have hnorm := hA.eigenvectorBasis.orthonormal.1 k
    have hvec : hA.eigenvectorBasis k = 0 := WithLp.ofLp_injective 2 h0
    simp [hvec] at hnorm
  exact hA.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne (hA.mulVec_eigenvectorBasis k)

private lemma exists_eigenvalue_eq_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ k : n, hA.eigenvalues k = hA.isSymm.minEigenvalue := by
  have hmem : hA.isSymm.minEigenvalue ∈
      Set.range (by classical exact
        (isHermitian_iff_isSymm.mpr hA.isSymm).eigenvalues : n → ℝ) := by
    rw [IsSymm.minEigenvalue_def]
    exact (Set.range_nonempty _).csInf_mem (Set.finite_range _)
  rcases hmem with ⟨k, hk⟩
  exact ⟨k, by convert hk⟩

private lemma pi_norm_eq_sup' {n : Type*} [Fintype n] [Nonempty n] {α : Type*}
    [SeminormedAddCommGroup α] (f : n → α) :
    ‖f‖ = Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ ‖f k‖) := by
  obtain ⟨k₀⟩ := ‹Nonempty n›
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ ‖f k‖) :=
    le_trans (norm_nonneg (f k₀)) (Finset.le_sup' (fun k : n ↦ ‖f k‖) (Finset.mem_univ k₀))
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg hnn).mpr fun k ↦
      Finset.le_sup' (fun i : n ↦ ‖f i‖) (Finset.mem_univ k))
    (Finset.sup'_le _ _ fun k _ ↦ norm_le_pi_norm f k)

private lemma l2_opNorm_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (V : Matrix.unitaryGroup n 𝕜) (d : n → 𝕜) :
    ‖(V : Matrix n n 𝕜) * Matrix.diagonal d * (V : Matrix n n 𝕜)ᴴ‖ = ‖d‖ := by
  have hstar : (V : Matrix n n 𝕜)ᴴ = ((star V : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := rfl
  rw [hstar, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]

private lemma aeval_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (V : Matrix.unitaryGroup n 𝕜) (d : n → 𝕜) (Ω : Polynomial 𝕜) :
    Polynomial.aeval ((V : Matrix n n 𝕜) * Matrix.diagonal d * (V : Matrix n n 𝕜)ᴴ) Ω =
      (V : Matrix n n 𝕜) * Matrix.diagonal (fun k ↦ Ω.eval (d k)) * (V : Matrix n n 𝕜)ᴴ := by
  have hVVh : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := Unitary.mul_star_self_of_mem V.2
  have hVhV : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 := Unitary.star_mul_self_of_mem V.2
  have hVinv : (V : Matrix n n 𝕜)⁻¹ = (V : Matrix n n 𝕜)ᴴ := Matrix.inv_eq_right_inv hVVh
  have hunit : IsUnit (V : Matrix n n 𝕜) := ⟨⟨V, (V : Matrix n n 𝕜)ᴴ, hVVh, hVhV⟩, rfl⟩
  have h := Matrix.aeval_conj_diagonal (V := (V : Matrix n n 𝕜))
    (A := (V : Matrix n n 𝕜) * Matrix.diagonal d * (V : Matrix n n 𝕜)⁻¹) hunit d rfl Ω
  simpa only [hVinv] using h

private lemma l2_opNorm_aeval_realSymm_sub_smul_eq_sup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (lam : ℂ) (Ω : Polynomial ℂ) :
    ‖Polynomial.aeval (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ)) Ω‖ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : n ↦ ‖Ω.eval (((hA.eigenvalues k : ℝ) : ℂ) - lam)‖) := by
  obtain ⟨V, hV⟩ := realSymm_sub_smul_eq_unitary_conj hA lam
  rw [hV, aeval_unitary_conj_diagonal, l2_opNorm_unitary_conj_diagonal, pi_norm_eq_sup']

private lemma l2_opNorm_aeval_real_hermitian_eq_sup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsHermitian) (Ω : Polynomial ℝ) :
    ‖Polynomial.aeval M Ω‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ |Ω.eval (hM.eigenvalues k)|) := by
  have hspec : M = (hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
  conv_lhs => rw [hspec]
  rw [aeval_unitary_conj_diagonal, l2_opNorm_unitary_conj_diagonal, pi_norm_eq_sup']
  rfl

private lemma rpow_inv_lt_of_lt_pow {ℓ : ℕ} (hℓ : 0 < ℓ) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (h : α < μ ^ ℓ) : α ^ ((ℓ : ℝ)⁻¹) < μ := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have h1 := Real.rpow_lt_rpow hα.le h (inv_pos.mpr hℓpos)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hμ.le, mul_inv_cancel₀ hℓpos.ne', Real.rpow_one] at h1

private lemma scaledRoot_re_lt_of_lt_pow {ℓ : ℕ} {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (h : α < μ ^ ℓ) (j : Fin ℓ) : (scaledRoot ℓ α j).re < μ :=
  lt_of_le_of_lt (norm_scaledRoot hα j).2 (rpow_inv_lt_of_lt_pow (Nat.zero_lt_of_lt j.2) hα hμ h)

/-- Each shifted block matrix $B_j = A - \lambda_j I_n$ is normal when $A$ is SPD
(commutes with its conjugate transpose). -/
theorem shiftedBlock_isNormal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) :
    Commute (shiftedBlock ℓ α A j) (shiftedBlock ℓ α A j)ᴴ := by
  rw [shiftedBlock_def]
  exact realSymm_sub_smul_commute_conjTranspose hA.isHermitian.isSymm (scaledRoot ℓ α j)

/-- Unitary diagonalization (Eq. `eq:Bdecomp`): $B_j = V \mathrm{diag}(\mu_k - \lambda_j) V^*$
for a unitary matrix $V \in U(n, \mathbb{C})$ (the real orthogonal eigenvector matrix of $A$). -/
theorem shiftedBlock_eq_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) :
    ∃ V : Matrix.unitaryGroup n ℂ,
      shiftedBlock ℓ α A j =
        (V : Matrix n n ℂ) *
          Matrix.diagonal (fun k ↦ ((hA.isHermitian.eigenvalues k : ℝ) : ℂ) - scaledRoot ℓ α j) *
          (V : Matrix n n ℂ)ᴴ := by
  rw [shiftedBlock_def]
  exact realSymm_sub_smul_eq_unitary_conj hA.isHermitian (scaledRoot ℓ α j)

/-- Lemma 2 (`lem:evals`, repaired imaginary-part sign): every eigenvalue
$\xi_j^{(k)} = \mu_k - \lambda_j$ of $B_j$ has imaginary part $-\Im(\lambda_j)$ and lies on the
horizontal segment $S_j = [\mu_{\min} - \lambda_j, \mu_{\max} - \lambda_j]$. -/
theorem shiftedBlock_eigenvalue_im_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) (k : n) :
    let ξ : ℂ := ((hA.isHermitian.eigenvalues k : ℝ) : ℂ) - scaledRoot ℓ α j
    ξ.im = -(scaledRoot ℓ α j).im ∧
      ξ ∈ eigenSegment hA.isHermitian.isSymm.minEigenvalue hA.isHermitian.isSymm.maxEigenvalue
        (scaledRoot ℓ α j) := by
  dsimp only
  refine ⟨by simp, (mem_eigenSegment_iff hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue).mpr
    ⟨hA.isHermitian.eigenvalues k, isHermitian_eigenvalues_mem_Icc hA.isHermitian k, rfl⟩⟩

/-- Real shift spectral characterization: for $r < \mu_{\min}(A)$, the matrix $A - r I_n$ is SPD
with extreme eigenvalues $\mu_{\min} - r$ and $\mu_{\max} - r$, condition number
$(\mu_{\max} - r) / (\mu_{\min} - r)$, and eigenvalues in
$[\mu_{\min} - r, \mu_{\max} - r]$. -/
theorem shiftedBlock_real_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {r : ℝ} (hr : r < hA.isHermitian.isSymm.minEigenvalue) :
    ∃ hM : (A - r • (1 : Matrix n n ℝ)).PosDef,
      hM.isHermitian.isSymm.minEigenvalue = hA.isHermitian.isSymm.minEigenvalue - r ∧
      hM.isHermitian.isSymm.maxEigenvalue = hA.isHermitian.isSymm.maxEigenvalue - r ∧
      hM.spectralCond =
        (hA.isHermitian.isSymm.maxEigenvalue - r) / (hA.isHermitian.isSymm.minEigenvalue - r) ∧
      ∀ k : n, hM.isHermitian.eigenvalues k ∈
        Set.Icc (hA.isHermitian.isSymm.minEigenvalue - r)
          (hA.isHermitian.isSymm.maxEigenvalue - r) := by
  set μmin := hA.isHermitian.isSymm.minEigenvalue
  set μmax := hA.isHermitian.isSymm.maxEigenvalue
  set M : Matrix n n ℝ := A - r • (1 : Matrix n n ℝ)
  have hMsym : M.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_smul, transpose_one, hA.isHermitian.isSymm.eq]
  have hquad : ∀ c : n → ℝ,
      dotProduct c (M *ᵥ c) = dotProduct c (A *ᵥ c) - r * dotProduct c c := fun c ↦ by
    simp only [M, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hlo : ∀ c : n → ℝ, (μmin - r) * dotProduct c c ≤ dotProduct c (M *ᵥ c) := fun c ↦ by
    rw [hquad, sub_mul]; linarith [hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le c]
  have hhi : ∀ c : n → ℝ, dotProduct c (M *ᵥ c) ≤ (μmax - r) * dotProduct c c := fun c ↦ by
    rw [hquad, sub_mul]; linarith [hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul c]
  have hMpd : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hMsym) fun c hc ↦ ?_
    have hcc : 0 < dotProduct c c := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := c)).mpr hc
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos (sub_pos.mpr hr) hcc) (hlo c)
  have hmin : hMpd.isHermitian.isSymm.minEigenvalue = μmin - r := by
    refine le_antisymm ?_ (hMpd.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le hlo)
    obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have h := hMpd.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v
    rwa [hquad, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
  have hmax : hMpd.isHermitian.isSymm.maxEigenvalue = μmax - r := by
    refine le_antisymm (hMpd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct hhi) ?_
    obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have h := hMpd.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [hquad, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
  refine ⟨hMpd, hmin, hmax, by rw [PosDef.spectralCond_def, hmin, hmax], fun k ↦ ?_⟩
  simpa only [hmin, hmax] using isHermitian_eigenvalues_mem_Icc hMpd.isHermitian k

/-- Real-root specialization ($j = 0$): for $0 < \alpha < \mu_{\min}^\ell$, $B_0$ is the complex
cast of the SPD matrix $A - \alpha^{1/\ell} I_n$. -/
theorem shiftedBlock_zero_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα0 : 0 < α)
    (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ) :
    shiftedBlock ℓ α A ⟨0, hℓ⟩ =
      (A - (α ^ ((ℓ : ℝ)⁻¹)) • (1 : Matrix n n ℝ)).map Complex.ofReal ∧
      (A - (α ^ ((ℓ : ℝ)⁻¹)) • (1 : Matrix n n ℝ)).PosDef := by
  refine ⟨?_, (shiftedBlock_real_posDef hA
      (rpow_inv_lt_of_lt_pow hℓ hα0 hA.isSymm_minEigenvalue_pos hα_lt)).1⟩
  rw [shiftedBlock_def, scaledRoot_zero hℓ α]
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

/-- Real-root specialization ($j = \ell / 2$, $\ell$ even): for $\alpha > 0$, $B_{\ell / 2}$ is
the complex cast of the SPD matrix $A + \alpha^{1/\ell} I_n$. -/
theorem shiftedBlock_half_posDef {n : Type*} [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {ℓ : ℕ} (hℓ : 0 < ℓ) (heven : Even ℓ)
    {α : ℝ} (hα0 : 0 < α) :
    shiftedBlock ℓ α A ⟨ℓ / 2, Nat.div_lt_self hℓ one_lt_two⟩ =
      (A + (α ^ ((ℓ : ℝ)⁻¹)) • (1 : Matrix n n ℝ)).map Complex.ofReal ∧
      (A + (α ^ ((ℓ : ℝ)⁻¹)) • (1 : Matrix n n ℝ)).PosDef := by
  refine ⟨?_, hA.add (Matrix.PosDef.one.smul (Real.rpow_pos_of_pos hα0 _))⟩
  rw [shiftedBlock_def, scaledRoot_half hℓ heven α]
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

/-- Eq. `eq:norm_bound`: for any polynomial $\Omega \in \mathbb{C}[X]$, the Euclidean operator
norm of $\Omega(B_j)$ equals $\max_k |\Omega(\mu_k - \lambda_j)|$. -/
theorem l2_opNorm_aeval_shiftedBlock_eq_sup {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) (Ω : Polynomial ℂ) :
    ‖Polynomial.aeval (shiftedBlock ℓ α A j) Ω‖ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : n ↦ ‖Ω.eval (((hA.isHermitian.eigenvalues k : ℝ) : ℂ) - scaledRoot ℓ α j)‖) := by
  rw [shiftedBlock_def]
  exact l2_opNorm_aeval_realSymm_sub_smul_eq_sup hA.isHermitian (scaledRoot ℓ α j) Ω

/-- Eq. `ep_error`: Euclidean error norm bound
$\|\Omega(B_j) e_0\|_2 \le \|\Omega(B_j)\|_2 \|e_0\|_2$. -/
theorem error_norm_le_opNorm_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) (Ω : Polynomial ℂ)
    (e₀ : EuclideanSpace ℂ n) :
    ‖(Polynomial.aeval (shiftedBlock ℓ α A j) Ω).toEuclideanLin e₀‖ ≤
      ‖Polynomial.aeval (shiftedBlock ℓ α A j) Ω‖ * ‖e₀‖ :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Polynomial.aeval (shiftedBlock ℓ α A j) Ω)).le_opNorm e₀

end ShiftedBlockSpectral

/-! ### Section 3.1: Theorem 3 (Axelsson Chebyshev iteration count for real SPD shifts) -/

section RealChebyshev

/-- Axelsson's continuous Chebyshev iteration count $p^*$ to achieve relative error tolerance
$\varepsilon \in (0, 1]$ on an SPD spectrum contained in $[\upsilon_{\min}, \upsilon_{\max}]$. -/
noncomputable def axelssonIterBound (υmin υmax ε : ℝ) : ℝ :=
  Real.log (1 / ε + Real.sqrt (1 / ε ^ 2 - 1)) /
    Real.log ((1 + Real.sqrt (υmin / υmax)) / (1 - Real.sqrt (υmin / υmax)))

/-- Definitional expansion of `axelssonIterBound`. -/
theorem axelssonIterBound_def (υmin υmax ε : ℝ) :
    axelssonIterBound υmin υmax ε =
      Real.log (1 / ε + Real.sqrt (1 / ε ^ 2 - 1)) /
        Real.log ((1 + Real.sqrt (υmin / υmax)) / (1 - Real.sqrt (υmin / υmax))) := by
  rfl

private lemma cosh_log_axelsson_denom {υmin υmax : ℝ} (hυmin : 0 < υmin) (hυ : υmin < υmax) :
    0 < Real.log ((1 + Real.sqrt (υmin / υmax)) / (1 - Real.sqrt (υmin / υmax))) ∧
    Real.cosh (Real.log ((1 + Real.sqrt (υmin / υmax)) / (1 - Real.sqrt (υmin / υmax)))) =
      (υmax + υmin) / (υmax - υmin) := by
  have hυmax : 0 < υmax := lt_trans hυmin hυ
  set s := Real.sqrt (υmin / υmax)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hυmin hυmax)
  have hs_sq : s ^ 2 = υmin / υmax := Real.sq_sqrt (div_pos hυmin hυmax).le
  have hs_lt : s < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (div_pos hυmin hυmax).le
    ((div_lt_one hυmax).mpr hυ)
  have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt
  have h1ps : 0 < 1 + s := by linarith
  have hq_gt : 1 < (1 + s) / (1 - s) := (one_lt_div h1ms).mpr (by linarith)
  have hq_pos : 0 < (1 + s) / (1 - s) := lt_trans zero_lt_one hq_gt
  refine ⟨Real.log_pos hq_gt, ?_⟩
  rw [Real.cosh_eq, Real.exp_log hq_pos, Real.exp_neg, Real.exp_log hq_pos, inv_div]
  have h1ms2 : 1 - s ^ 2 = (υmax - υmin) / υmax := by rw [hs_sq]; field_simp [hυmax.ne']
  have h1ps2 : 1 + s ^ 2 = (υmax + υmin) / υmax := by rw [hs_sq]; field_simp [hυmax.ne']
  have h1ms2_ne : 1 - s ^ 2 ≠ 0 := by rw [h1ms2]; exact div_ne_zero (sub_pos.mpr hυ).ne' hυmax.ne'
  calc ((1 + s) / (1 - s) + (1 - s) / (1 + s)) / 2
      = (1 + s ^ 2) / (1 - s ^ 2) := by field_simp [h1ms.ne', h1ps.ne', h1ms2_ne]; ring
    _ = ((υmax + υmin) / υmax) / ((υmax - υmin) / υmax) := by rw [h1ps2, h1ms2]
    _ = (υmax + υmin) / (υmax - υmin) := div_div_div_cancel_right₀ hυmax.ne' _ _

private lemma cosh_log_inv_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ Real.log (1 / ε + Real.sqrt (1 / ε ^ 2 - 1)) ∧
    Real.cosh (Real.log (1 / ε + Real.sqrt (1 / ε ^ 2 - 1))) = 1 / ε := by
  have hinv_ge : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hsq_nn : 0 ≤ 1 / ε ^ 2 - 1 := by
    rw [sub_nonneg, one_le_div (sq_pos_of_pos hε0)]; nlinarith
  set w := 1 / ε + Real.sqrt (1 / ε ^ 2 - 1)
  have hw_ge : 1 ≤ w := by linarith [Real.sqrt_nonneg (1 / ε ^ 2 - 1)]
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge
  have hwinv : w⁻¹ = 1 / ε - Real.sqrt (1 / ε ^ 2 - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : w * (1 / ε - Real.sqrt (1 / ε ^ 2 - 1)) =
        (1 / ε) ^ 2 - (Real.sqrt (1 / ε ^ 2 - 1)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hsq_nn, div_pow, one_pow]; ring
  refine ⟨Real.log_nonneg hw_ge, ?_⟩
  rw [Real.cosh_eq, Real.exp_log hw_pos, Real.exp_neg, Real.exp_log hw_pos, hwinv]; ring

private lemma cosh_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp y * Real.exp (-(x + y)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp x * Real.exp (-(x + y)) = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(x + y)) ≤ 1 := Real.exp_zero ▸ Real.exp_le_exp.mpr (by linarith)
  have h4 := mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)) (sub_nonneg.mpr h3)
  linarith [show (Real.exp y + Real.exp (-y)) - (Real.exp x + Real.exp (-x)) =
    (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) by linear_combination h1 - h2]

/-- Theorem 3 (`thm:AxelssonIteration`, Axelsson 1996, Sec. 5.3): for an SPD matrix $M$ with
eigenvalues in $[\upsilon_{\min}, \upsilon_{\max}]$ ($0 < \upsilon_{\min} < \upsilon_{\max}$)
and tolerance $\varepsilon \in (0, 1]$, any integer step count $p \ge p^*$ achieves
$\|r_p(M) e_0\|_2 \le \varepsilon \|e_0\|_2$. -/
theorem axelsson_chebyshev_iteration_bound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {υmin υmax ε : ℝ} (hυmin : 0 < υmin)
    (hυ : υmin < υmax) (heig : ∀ k : n, hM.isHermitian.eigenvalues k ∈ Set.Icc υmin υmax)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {p : ℕ} (hp : axelssonIterBound υmin υmax ε ≤ p)
    (e₀ : EuclideanSpace ℝ n) :
    ‖(Polynomial.aeval M (Polynomial.chebyshevResidualPoly p υmin υmax)).toEuclideanLin e₀‖ ≤
      ε * ‖e₀‖ := by
  suffices hop : ‖Polynomial.aeval M (Polynomial.chebyshevResidualPoly p υmin υmax)‖ ≤ ε from
    le_trans ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) _).le_opNorm e₀)
      (mul_le_mul_of_nonneg_right hop (norm_nonneg e₀))
  obtain ⟨hθ_pos, hcosh_θ⟩ := cosh_log_axelsson_denom hυmin hυ
  obtain ⟨hlogw_nn, hcosh_w⟩ := cosh_log_inv_eps hε0 hε1
  have hlogw_le : Real.log (1 / ε + Real.sqrt (1 / ε ^ 2 - 1)) ≤
      (p : ℝ) * Real.log ((1 + Real.sqrt (υmin / υmax)) / (1 - Real.sqrt (υmin / υmax))) := by
    rw [axelssonIterBound_def] at hp; exact (div_le_iff₀ hθ_pos).mp hp
  have hT_ge : 1 / ε ≤ (Chebyshev.T ℝ (p : ℤ)).eval ((υmax + υmin) / (υmax - υmin)) := by
    rw [← hcosh_θ, Chebyshev.T_real_cosh, Int.cast_natCast, ← hcosh_w]
    exact cosh_mono_nonneg hlogw_nn hlogw_le
  have hT_inv : ((Chebyshev.T ℝ (p : ℤ)).eval ((υmax + υmin) / (υmax - υmin)))⁻¹ ≤ ε := by
    simpa [one_div] using inv_anti₀ (div_pos zero_lt_one hε0) hT_ge
  rw [l2_opNorm_aeval_real_hermitian_eq_sup hM.isHermitian]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simpa [Polynomial.chebyshevResidualPoly_def] using hT_inv
  · exact le_trans (Polynomial.abs_eval_chebyshevResidualPoly_le hp_pos hυmin hυ (heig k)) hT_inv

/-- Relative-error ratio form of Theorem 3 (`thm:AxelssonIteration`) for $e_0 \ne 0$. -/
theorem axelsson_chebyshev_iteration_ratio_bound {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : M.PosDef) {υmin υmax ε : ℝ} (hυmin : 0 < υmin)
    (hυ : υmin < υmax) (heig : ∀ k : n, hM.isHermitian.eigenvalues k ∈ Set.Icc υmin υmax)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {p : ℕ} (hp : axelssonIterBound υmin υmax ε ≤ p)
    {e₀ : EuclideanSpace ℝ n} (he₀ : e₀ ≠ 0) :
    ‖(Polynomial.aeval M (Polynomial.chebyshevResidualPoly p υmin υmax)).toEuclideanLin e₀‖ /
      ‖e₀‖ ≤ ε :=
  (div_le_iff₀ (norm_pos_iff.mpr he₀)).mpr
    (axelsson_chebyshev_iteration_bound hM hυmin hυ heig hε0 hε1 hp e₀)

private lemma axelsson_denom_eq_inv_chebConvFactor {μmin μmax r : ℝ}
    (hμ : μmin < μmax) (hr : r < μmin) :
    (1 + Real.sqrt ((μmin - r) / (μmax - r))) / (1 - Real.sqrt ((μmin - r) / (μmax - r))) =
      1 / chebConvFactor μmin μmax r := by
  rw [chebConvFactor_def]
  have hlo : 0 < μmin - r := sub_pos.mpr hr
  set κ := (μmax - r) / (μmin - r)
  have hκ_gt : 1 < κ := (one_lt_div hlo).mpr (by linarith)
  have hs_gt : 1 < Real.sqrt κ := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hκ_gt
  have hs_pos : 0 < Real.sqrt κ := lt_trans zero_lt_one hs_gt
  have hinv_sqrt : Real.sqrt ((μmin - r) / (μmax - r)) = (Real.sqrt κ)⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hinv_sqrt, one_div_div]
  have h1 : 1 - (Real.sqrt κ)⁻¹ ≠ 0 := by
    have : (Real.sqrt κ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt
    linarith
  field_simp [hs_pos.ne', h1, (sub_pos.mpr hs_gt).ne']

/-- Strict monotonicity of the real-shift Chebyshev convergence factor $\sigma(r)$ in the shift
$r < \mu_{\min}$, with $0 < \sigma(r_1) < \sigma(r_2) < 1$ for $r_1 < r_2 < \mu_{\min}$. -/
theorem chebConvFactor_strictMono {μmin μmax r₁ r₂ : ℝ} (hμ : μmin < μmax)
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < μmin) :
    0 < chebConvFactor μmin μmax r₁ ∧
      chebConvFactor μmin μmax r₁ < chebConvFactor μmin μmax r₂ ∧
      chebConvFactor μmin μmax r₂ < 1 := by
  have hlo₁ : 0 < μmin - r₁ := sub_pos.mpr (lt_trans hr₁₂ hr₂)
  have hhi₁ : 0 < μmax - r₁ := by linarith
  have hlo₂ : 0 < μmin - r₂ := sub_pos.mpr hr₂
  set s₁ := Real.sqrt ((μmax - r₁) / (μmin - r₁))
  set s₂ := Real.sqrt ((μmax - r₂) / (μmin - r₂))
  have hs₁_gt : 1 < s₁ := Real.sqrt_one ▸
    Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hlo₁).mpr (by linarith))
  have hs₂_gt : 1 < s₂ := Real.sqrt_one ▸
    Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hlo₂).mpr (by linarith))
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt (div_nonneg hhi₁.le hlo₁.le)
    ((div_lt_div_iff₀ hlo₁ hlo₂).mpr (by nlinarith))
  rw [chebConvFactor_def, chebConvFactor_def]
  refine ⟨div_pos (by linarith) (by linarith), ?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Iteration-count identity (Section 3.1): $p^*(r) \ln(1 / \sigma(r)) =
\ln(1/\varepsilon + \sqrt{1/\varepsilon^2 - 1})$ for every real shift $r < \mu_{\min}$. -/
theorem axelssonIterBound_mul_log_inv_sigma {μmin μmax r ε : ℝ}
    (hμ : μmin < μmax) (hr : r < μmin) :
    axelssonIterBound (μmin - r) (μmax - r) ε * Real.log (1 / chebConvFactor μmin μmax r) =
      Real.log (1 / ε + Real.sqrt (1 / ε ^ 2 - 1)) := by
  have hlog_pos : 0 < Real.log (1 / chebConvFactor μmin μmax r) := by
    rw [← axelsson_denom_eq_inv_chebConvFactor hμ hr]
    exact (cosh_log_axelsson_denom (sub_pos.mpr hr) (sub_lt_sub_right hμ r)).1
  rw [axelssonIterBound_def, axelsson_denom_eq_inv_chebConvFactor hμ hr,
    div_mul_cancel₀ _ hlog_pos.ne']

/-- Comparison of the two real blocks $B_0$ and $B_{\ell/2}$ (Section 3.1): for
$0 < \alpha < \mu_{\min}^\ell$, $\mu_{\min} < \mu_{\max}$, and $0 < \varepsilon < 1$,
$p^*_{\ell/2} < p^*_0$. -/
theorem axelssonIterBound_real_zero_gt_half {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α ε : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    axelssonIterBound (μmin + α ^ ((ℓ : ℝ)⁻¹)) (μmax + α ^ ((ℓ : ℝ)⁻¹)) ε <
      axelssonIterBound (μmin - α ^ ((ℓ : ℝ)⁻¹)) (μmax - α ^ ((ℓ : ℝ)⁻¹)) ε := by
  set r := α ^ ((ℓ : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hα0 _
  have hr_lt : r < μmin := rpow_inv_lt_of_lt_pow hℓ hα0 hμmin hα_lt
  obtain ⟨hσ1_pos, hσ_lt, hσ2_lt⟩ := chebConvFactor_strictMono hμ (by linarith : -r < r) hr_lt
  have hσ2_pos : 0 < chebConvFactor μmin μmax r := lt_trans hσ1_pos hσ_lt
  have hinv_gt1 : 1 < 1 / chebConvFactor μmin μmax r := (one_lt_div hσ2_pos).mpr hσ2_lt
  have hlog_pos : 0 < Real.log (1 / chebConvFactor μmin μmax r) := Real.log_pos hinv_gt1
  have hlog_lt : Real.log (1 / chebConvFactor μmin μmax r) <
      Real.log (1 / chebConvFactor μmin μmax (-r)) :=
    Real.log_lt_log (lt_trans zero_lt_one hinv_gt1) (one_div_lt_one_div_of_lt hσ1_pos hσ_lt)
  have hnum_pos : 0 < Real.log (1 / ε + Real.sqrt (1 / ε ^ 2 - 1)) := Real.log_pos (by
    linarith [(one_lt_div hε0).mpr hε1, Real.sqrt_nonneg (1 / ε ^ 2 - 1)])
  rw [show μmin + r = μmin - (-r) by ring, show μmax + r = μmax - (-r) by ring,
    axelssonIterBound_def, axelssonIterBound_def,
    axelsson_denom_eq_inv_chebConvFactor hμ (by linarith : -r < μmin),
    axelsson_denom_eq_inv_chebConvFactor hμ hr_lt]
  exact div_lt_div_of_pos_left hnum_pos hlog_pos hlog_lt

end RealChebyshev

/-! ### Section 3.2: Complex Chebyshev polynomials, Proposition 1, Lemma 3, and Theorem 4 -/

section ComplexChebyshev

/-- Explicit complex Chebyshev formula: if $w^2 = x^2 - 1$, then
$T_p(x) = \frac{1}{2}((x + w)^p + (x - w)^p)$ for all $p \in \mathbb{N}$. -/
theorem chebT_eq_half_pow_add {x w : ℂ} (hw : w ^ 2 = x ^ 2 - 1) :
    ∀ p : ℕ, (Chebyshev.T ℂ (p : ℤ)).eval x = ((x + w) ^ p + (x - w) ^ p) / 2
  | 0 => by simp
  | 1 => by simp
  | p + 2 => by
      have h1 : ((p + 2 : ℕ) : ℤ) = (p : ℤ) + 2 := by push_cast; ring
      have h2 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, h2,
        chebT_eq_half_pow_add hw (p + 1), chebT_eq_half_pow_add hw p]
      linear_combination -(1 / 2 : ℂ) * ((x + w) ^ p + (x - w) ^ p) * hw

private lemma complex_sqrt_parts (a : ℂ) :
    (Complex.sqrt a).re = Real.sqrt ((‖a‖ + a.re) / 2) ∧
    (Complex.sqrt a).im =
      (if 0 ≤ a.im then (1 : ℝ) else -1) * Real.sqrt ((‖a‖ - a.re) / 2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  constructor
  · split_ifs <;> simp
  · split_ifs <;> simp

private lemma complex_sqrt_sq (a : ℂ) : (Complex.sqrt a) ^ 2 = a := by
  have habs := abs_le.mp (Complex.abs_re_le_norm a)
  have h1 : 0 ≤ (‖a‖ + a.re) / 2 := by linarith
  have h2 : 0 ≤ (‖a‖ - a.re) / 2 := by linarith
  have hnorm : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hmul : Real.sqrt ((‖a‖ + a.re) / 2) * Real.sqrt ((‖a‖ - a.re) / 2) = |a.im| / 2 := by
    rw [← Real.sqrt_mul h1, show ((‖a‖ + a.re) / 2) * ((‖a‖ - a.re) / 2) = (a.im / 2) ^ 2 by
      linear_combination (1 / 4 : ℝ) * hnorm, Real.sqrt_sq_eq_abs, abs_div, abs_two]
  obtain ⟨hre, him⟩ := complex_sqrt_parts a
  apply Complex.ext
  · rw [sq, Complex.mul_re, hre, him]
    split_ifs <;> nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
  · rw [sq, Complex.mul_im, hre, him]
    split_ifs with h
    · linarith [hmul, abs_of_nonneg h]
    · linarith [hmul, abs_of_neg (not_le.mp h)]

private lemma sq_sub_one_parts (x : ℂ) :
    (x ^ 2 - 1).re = x.re ^ 2 - x.im ^ 2 - 1 ∧
    (x ^ 2 - 1).im = 2 * x.re * x.im ∧
    ‖x ^ 2 - 1‖ ^ 2 = (x.re ^ 2 + x.im ^ 2 - 1) ^ 2 + 4 * x.im ^ 2 := by
  have hre : (x ^ 2 - 1).re = x.re ^ 2 - x.im ^ 2 - 1 := by simp [sq]
  have him : (x ^ 2 - 1).im = 2 * x.re * x.im := by simp [sq]; ring
  refine ⟨hre, him, ?_⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring

private lemma re_complex_sqrt_sq_sub_one_ge (x : ℂ) :
    Real.sqrt (x.re ^ 2 - 1) ≤ (Complex.sqrt (x ^ 2 - 1)).re := by
  obtain ⟨hre, -, hnsq⟩ := sq_sub_one_parts x
  have hnorm_ge : x.re ^ 2 + x.im ^ 2 - 1 ≤ ‖x ^ 2 - 1‖ := by
    nlinarith [norm_nonneg (x ^ 2 - 1)]
  rw [(complex_sqrt_parts (x ^ 2 - 1)).1]
  exact Real.sqrt_le_sqrt (by linarith)

/-- For $\Re(x) > 1$, the principal square root $\sqrt{x^2 - 1}$ satisfies
$\Re(\sqrt{x^2 - 1}) > 0$ and $(\sqrt{x^2 - 1})^2 = x^2 - 1$. -/
theorem re_complex_sqrt_sq_sub_one_pos {x : ℂ} (hx : 1 < x.re) :
    0 < (Complex.sqrt (x ^ 2 - 1)).re ∧ (Complex.sqrt (x ^ 2 - 1)) ^ 2 = x ^ 2 - 1 :=
  ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr (by nlinarith)) (re_complex_sqrt_sq_sub_one_ge x),
    complex_sqrt_sq (x ^ 2 - 1)⟩

/-- For $\Re(x) > 1$, $1 < |x| < |x + \sqrt{x^2 - 1}|$. -/
theorem norm_lt_norm_add_sqrt_sq_sub_one {x : ℂ} (hx : 1 < x.re) :
    1 < ‖x‖ ∧ ‖x‖ < ‖x + Complex.sqrt (x ^ 2 - 1)‖ := by
  refine ⟨lt_of_lt_of_le hx (Complex.re_le_norm x), ?_⟩
  set w := Complex.sqrt (x ^ 2 - 1)
  have hw_re : 0 < w.re := (re_complex_sqrt_sq_sub_one_pos hx).1
  have him_sign : 0 ≤ x.im * w.im := by
    rw [(complex_sqrt_parts (x ^ 2 - 1)).2, (sq_sub_one_parts x).2.1]
    have hnn : 0 ≤ Real.sqrt ((‖x ^ 2 - 1‖ - (x ^ 2 - 1).re) / 2) := Real.sqrt_nonneg _
    by_cases hxim : 0 ≤ x.im
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by nlinarith : 0 ≤ 2 * x.re * x.im) h, one_mul]
      exact mul_nonneg hxim hnn
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by nlinarith : ¬ (0 ≤ 2 * x.re * x.im)),
        neg_one_mul, mul_neg]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hxim) hnn)
  have hsq : ‖x‖ ^ 2 < ‖x + w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [mul_pos (by linarith : 0 < x.re) hw_re, sq_nonneg w.re, sq_nonneg w.im]
  nlinarith [norm_nonneg x, norm_nonneg (x + w)]

private lemma chebT_norm_bounds {x : ℂ} (hx : 1 < x.re) :
    let z := x + Complex.sqrt (x ^ 2 - 1)
    let c := (1 - (‖z‖ ^ 2)⁻¹) / 2
    0 < c ∧ 1 < ‖z‖ ∧
      ∀ p : ℕ, 1 ≤ p → c * ‖z‖ ^ p ≤ ‖(Chebyshev.T ℂ (p : ℤ)).eval x‖ ∧
        ‖(Chebyshev.T ℂ (p : ℤ)).eval x‖ ≤ ‖z‖ ^ p := by
  dsimp only
  set w := Complex.sqrt (x ^ 2 - 1)
  set z := x + w
  have hw_sq : w ^ 2 = x ^ 2 - 1 := (re_complex_sqrt_sq_sub_one_pos hx).2
  have hz_gt : 1 < ‖z‖ := lt_trans (norm_lt_norm_add_sqrt_sq_sub_one hx).1
    (norm_lt_norm_add_sqrt_sq_sub_one hx).2
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz_gt
  have hsub : x - w = z⁻¹ := (inv_eq_of_mul_eq_one_right (by linear_combination -hw_sq)).symm
  have hc_pos : 0 < (1 - (‖z‖ ^ 2)⁻¹) / 2 := by
    linarith [inv_lt_one_of_one_lt₀ (by nlinarith : 1 < ‖z‖ ^ 2)]
  refine ⟨hc_pos, hz_gt, fun p hp ↦ ?_⟩
  rw [chebT_eq_half_pow_add hw_sq p, hsub, norm_div, Complex.norm_ofNat]
  have htri := norm_add_le (z ^ p) ((z⁻¹) ^ p)
  have hrev : ‖z ^ p‖ - ‖(z⁻¹) ^ p‖ ≤ ‖z ^ p + (z⁻¹) ^ p‖ := by
    simpa using norm_sub_norm_le (z ^ p) (-(z⁻¹) ^ p)
  rw [norm_pow, norm_pow, norm_inv] at htri hrev
  have hhi : ‖z ^ p + (z⁻¹) ^ p‖ / 2 ≤ ‖z‖ ^ p := by
    have : (‖z‖⁻¹) ^ p ≤ ‖z‖ ^ p := pow_le_pow_left₀ (inv_nonneg.mpr hz_pos.le)
      (by linarith [inv_lt_one_of_one_lt₀ hz_gt]) p
    linarith
  have hinv_pow : (‖z‖⁻¹) ^ p = ‖z‖ ^ p * (‖z‖ ^ (2 * p))⁻¹ := by
    rw [inv_pow, two_mul, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hz_pos p).ne', one_mul]
  have hinv2p : (‖z‖ ^ (2 * p))⁻¹ ≤ (‖z‖ ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hz_pos) (pow_le_pow_right₀ hz_gt.le (by omega))
  exact ⟨by rw [hinv_pow] at hrev; nlinarith [pow_pos hz_pos p], hhi⟩

/-- For $\Re(x) > 1$ and every $p \in \mathbb{N}$, $T_p(x) \ne 0$. -/
theorem chebT_eval_ne_zero_of_one_lt_re {x : ℂ} (hx : 1 < x.re) (p : ℕ) :
    (Chebyshev.T ℂ (p : ℤ)).eval x ≠ 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · obtain ⟨hc, hz, hbd⟩ := chebT_norm_bounds hx
    exact norm_ne_zero_iff.mp
      (lt_of_lt_of_le (mul_pos hc (pow_pos (lt_trans zero_lt_one hz) p)) (hbd p hp).1).ne'

/-- For $\Re(x) > 1$, $|T_p(x)|^{-1} \to 0$ as $p \to \infty$. -/
theorem tendsto_inv_norm_chebT_zero {x : ℂ} (hx : 1 < x.re) :
    Tendsto (fun p : ℕ ↦ ‖(Chebyshev.T ℂ (p : ℤ)).eval x‖⁻¹) atTop (𝓝 0) := by
  obtain ⟨hc, hz, hbd⟩ := chebT_norm_bounds hx
  set z := x + Complex.sqrt (x ^ 2 - 1)
  set c := (1 - (‖z‖ ^ 2)⁻¹) / 2
  have htop : Tendsto (fun p : ℕ ↦ c⁻¹ * (‖z‖⁻¹) ^ p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (lt_trans zero_lt_one hz).le) (inv_lt_one_of_one_lt₀ hz)).const_mul c⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun p ↦ inv_nonneg.mpr (norm_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hpos : 0 < c * ‖z‖ ^ p := mul_pos hc (pow_pos (lt_trans zero_lt_one hz) p)
  simpa [mul_inv, inv_pow, mul_comm] using inv_anti₀ hpos (hbd p hp).1

private lemma complexChebRatio_parts (μmin μmax : ℝ) (lam : ℂ) :
    (complexChebRatio μmin μmax lam).re = (μmax + μmin - 2 * lam.re) / (μmax - μmin) ∧
    (complexChebRatio μmin μmax lam).im = -(2 * lam.im) / (μmax - μmin) := by
  rw [complexChebRatio_def, ← Complex.ofReal_sub]
  constructor
  · rw [Complex.div_ofReal_re]
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  · rw [Complex.div_ofReal_im]
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]

/-- For $\mu_{\min} < \mu_{\max}$ and $\Re(\lambda) < \mu_{\min}$, $\Re(x(\lambda)) > 1$. -/
theorem one_lt_re_complexChebRatio {μmin μmax : ℝ} (hμ : μmin < μmax)
    {lam : ℂ} (hlam : lam.re < μmin) : 1 < (complexChebRatio μmin μmax lam).re := by
  rw [(complexChebRatio_parts μmin μmax lam).1, one_lt_div (sub_pos.mpr hμ)]; linarith

/-- Normalization at the origin: $\Omega_p(0) = 1$ whenever $\mu_{\min} < \mu_{\max}$ and
$\Re(\lambda) < \mu_{\min}$. -/
theorem complexChebResidualPoly_eval_zero (p : ℕ) {μmin μmax : ℝ} (hμ : μmin < μmax)
    {lam : ℂ} (hlam : lam.re < μmin) :
    (complexChebResidualPoly p μmin μmax lam).eval 0 = 1 := by
  rw [complexChebResidualPoly_eval,
    show ((μmax : ℂ) + (μmin : ℂ) - 2 * lam - 2 * 0) / ((μmax : ℂ) - (μmin : ℂ)) =
      complexChebRatio μmin μmax lam by rw [complexChebRatio_def]; ring]
  exact div_self (chebT_eval_ne_zero_of_one_lt_re (one_lt_re_complexChebRatio hμ hlam) p)

/-- Degree bound $\deg(\Omega_p) \le p$ for `complexChebResidualPoly`. -/
theorem complexChebResidualPoly_natDegree_le (p : ℕ) (μmin μmax : ℝ) (lam : ℂ) :
    (complexChebResidualPoly p μmin μmax lam).natDegree ≤ p := by
  rw [complexChebResidualPoly_def]
  have haff : (complexChebAffineMap μmin μmax lam).natDegree ≤ 1 := by
    rw [complexChebAffineMap_def]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hT : (Chebyshev.T ℂ (p : ℤ)).natDegree ≤ p := by simp
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hT haff).trans_eq (mul_one p)))

/-- Membership of `complexChebResidualPoly` in `Polynomial.residualPolySet ℂ p`. -/
theorem complexChebResidualPoly_mem_residualPolySet (p : ℕ) {μmin μmax : ℝ}
    (hμ : μmin < μmax) {lam : ℂ} (hlam : lam.re < μmin) :
    complexChebResidualPoly p μmin μmax lam ∈ Polynomial.residualPolySet ℂ p :=
  Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_of_natDegree_le (complexChebResidualPoly_natDegree_le p μmin μmax lam)),
    complexChebResidualPoly_eval_zero p hμ hlam⟩

private lemma complexChebResidualPoly_eval_min {μmin μmax : ℝ} (hμ : μmin < μmax)
    (lam : ℂ) (p : ℕ) :
    ‖(complexChebResidualPoly p μmin μmax lam).eval ((μmin : ℂ) - lam)‖ =
      ‖(Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax lam)‖⁻¹ := by
  have hne : ((μmax : ℂ) - (μmin : ℂ)) ≠ 0 :=
    Complex.ofReal_sub μmax μmin ▸ Complex.ofReal_ne_zero.mpr (sub_pos.mpr hμ).ne'
  have hT1 : (Chebyshev.T ℂ (p : ℤ)).eval 1 = 1 := by simp
  rw [complexChebResidualPoly_eval,
    show ((μmax : ℂ) + (μmin : ℂ) - 2 * lam - 2 * ((μmin : ℂ) - lam)) /
      ((μmax : ℂ) - (μmin : ℂ)) = 1 by field_simp [hne]; ring,
    hT1, norm_div, norm_one, one_div]

/-- Exact maximum modulus of `complexChebResidualPoly` on the horizontal eigenvalue segment
$S(\lambda) = [\mu_{\min} - \lambda, \mu_{\max} - \lambda]$: for $\Re(\lambda) < \mu_{\min}$,
the denominator $T_p(x(\lambda))$ is nonzero and the maximum is attained at
$z = \mu_{\min} - \lambda$ with value $|T_p(x(\lambda))|^{-1}$. -/
theorem isGreatest_norm_complexChebResidualPoly_on_segment (p : ℕ) {μmin μmax : ℝ}
    (hμ : μmin < μmax) {lam : ℂ} (hlam : lam.re < μmin) :
    (Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax lam) ≠ 0 ∧
    IsGreatest
      ((fun z ↦ ‖(complexChebResidualPoly p μmin μmax lam).eval z‖) ''
        eigenSegment μmin μmax lam)
      ‖(Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax lam)‖⁻¹ := by
  have hsub_pos : 0 < μmax - μmin := sub_pos.mpr hμ
  have hsub_ne : ((μmax : ℂ) - (μmin : ℂ)) ≠ 0 :=
    Complex.ofReal_sub μmax μmin ▸ Complex.ofReal_ne_zero.mpr hsub_pos.ne'
  refine ⟨chebT_eval_ne_zero_of_one_lt_re (one_lt_re_complexChebRatio hμ hlam) p, ?_, ?_⟩
  · exact ⟨(μmin : ℂ) - lam, (mem_eigenSegment_iff hμ.le).mpr ⟨μmin, ⟨le_rfl, hμ.le⟩, rfl⟩,
      complexChebResidualPoly_eval_min hμ lam p⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases (mem_eigenSegment_iff hμ.le).mp hz with ⟨μ, ⟨hlo, hhi⟩, rfl⟩
    dsimp only
    rw [complexChebResidualPoly_eval,
      show ((μmax : ℂ) + (μmin : ℂ) - 2 * lam - 2 * ((μ : ℂ) - lam)) /
        ((μmax : ℂ) - (μmin : ℂ)) = (((μmax + μmin - 2 * μ) / (μmax - μmin) : ℝ) : ℂ) by
          push_cast; field_simp [hsub_ne]; ring,
      ← Chebyshev.complex_ofReal_eval_T, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : |(μmax + μmin - 2 * μ) / (μmax - μmin)| ≤ 1 := by
      rw [abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]; constructor <;> linarith
    simpa [one_div] using div_le_div_of_nonneg_right
      (Chebyshev.abs_eval_T_real_le_one (p : ℤ) hle1) (norm_nonneg _)

private lemma l2_opNorm_aeval_complexChebResidualPoly {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {lam : ℂ} (hlam : lam.re < hA.isHermitian.isSymm.minEigenvalue) (p : ℕ) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    ‖Polynomial.aeval (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ))
      (complexChebResidualPoly p μmin μmax lam)‖ =
      ‖(Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax lam)‖⁻¹ := by
  dsimp only
  set μmin := hA.isHermitian.isSymm.minEigenvalue
  set μmax := hA.isHermitian.isSymm.maxEigenvalue
  have hgr := (isGreatest_norm_complexChebResidualPoly_on_segment p hμ hlam).2
  rw [l2_opNorm_aeval_realSymm_sub_smul_eq_sup hA.isHermitian lam]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ hgr.2 ⟨_, (mem_eigenSegment_iff hμ.le).mpr
      ⟨hA.isHermitian.eigenvalues k, isHermitian_eigenvalues_mem_Icc hA.isHermitian k, rfl⟩, rfl⟩)
    ?_
  obtain ⟨k₀, hk₀⟩ := exists_eigenvalue_eq_minEigenvalue hA.isHermitian
  have hk₀' : hA.isHermitian.eigenvalues k₀ = μmin := hk₀
  rw [← complexChebResidualPoly_eval_min hμ lam p]
  have hle := Finset.le_sup' (fun k : n ↦ ‖(complexChebResidualPoly p μmin μmax lam).eval
    (((hA.isHermitian.eigenvalues k : ℝ) : ℂ) - lam)‖) (Finset.mem_univ k₀)
  rwa [hk₀'] at hle

/-- Proposition 1 (`prop:errorbound`): for $0 < \alpha < \mu_{\min}^\ell$ and every scaled root
$\lambda_j$, the shifted Chebyshev residual operator norm equals $|T_p(x(\lambda_j))|^{-1}$,
every iterate satisfies $\|e_p\|_2 \le |T_p(x(\lambda_j))|^{-1} \|e_0\|_2$, and the operator
norm converges to $0$ as $p \to \infty$. -/
theorem prop_errorbound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {ℓ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ)
    (j : Fin ℓ) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    (∀ p : ℕ,
      ‖Polynomial.aeval (shiftedBlock ℓ α A j)
        (complexChebResidualPoly p μmin μmax (scaledRoot ℓ α j))‖ =
      ‖(Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax (scaledRoot ℓ α j))‖⁻¹) ∧
    (∀ (p : ℕ) (e₀ : EuclideanSpace ℂ n),
      ‖(Polynomial.aeval (shiftedBlock ℓ α A j)
        (complexChebResidualPoly p μmin μmax (scaledRoot ℓ α j))).toEuclideanLin e₀‖ ≤
      ‖(Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax (scaledRoot ℓ α j))‖⁻¹ * ‖e₀‖) ∧
    Tendsto
      (fun p : ℕ ↦ ‖Polynomial.aeval (shiftedBlock ℓ α A j)
        (complexChebResidualPoly p μmin μmax (scaledRoot ℓ α j))‖)
      atTop (𝓝 0) := by
  dsimp only
  have hlam := scaledRoot_re_lt_of_lt_pow hα0 hA.isSymm_minEigenvalue_pos hα_lt j
  have heq : ∀ p : ℕ,
      ‖Polynomial.aeval (shiftedBlock ℓ α A j)
        (complexChebResidualPoly p hA.isHermitian.isSymm.minEigenvalue
          hA.isHermitian.isSymm.maxEigenvalue (scaledRoot ℓ α j))‖ =
      ‖(Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio hA.isHermitian.isSymm.minEigenvalue
          hA.isHermitian.isSymm.maxEigenvalue (scaledRoot ℓ α j))‖⁻¹ := fun p ↦ by
    rw [shiftedBlock_def]; exact l2_opNorm_aeval_complexChebResidualPoly hA hμ hlam p
  refine ⟨heq, fun p e₀ ↦ by
      simpa only [heq p] using error_norm_le_opNorm_mul A ℓ α j
        (complexChebResidualPoly p hA.isHermitian.isSymm.minEigenvalue
          hA.isHermitian.isSymm.maxEigenvalue (scaledRoot ℓ α j)) e₀,
    by simp_rw [heq]; exact tendsto_inv_norm_chebT_zero (one_lt_re_complexChebRatio hμ hlam)⟩

/-- Asymptotic $p$-th root limit for complex Chebyshev polynomials: for $\Re(x) > 1$,
$|T_p(x)|^{1/p} \to |x + \sqrt{x^2 - 1}|$ as $p \to \infty$. -/
theorem tendsto_norm_chebT_rpow_inv {x : ℂ} (hx : 1 < x.re) :
    Tendsto (fun p : ℕ ↦ ‖(Chebyshev.T ℂ (p : ℤ)).eval x‖ ^ ((p : ℝ)⁻¹))
      atTop (𝓝 ‖x + Complex.sqrt (x ^ 2 - 1)‖) := by
  obtain ⟨hc, hz, hbd⟩ := chebT_norm_bounds hx
  set z := x + Complex.sqrt (x ^ 2 - 1)
  set c := (1 - (‖z‖ ^ 2)⁻¹) / 2
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz
  have hc_tend : Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹) * ‖z‖) atTop (𝓝 ‖z‖) := by
    have h1 : Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hexp :
          Tendsto (fun p : ℕ ↦ Real.exp (Real.log c * ((p : ℝ)⁻¹))) atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp
          (by simpa using
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log c))
      rw [Real.exp_zero] at hexp
      exact hexp.congr fun p ↦ (Real.rpow_def_of_pos hc _).symm
    simpa using h1.mul_const ‖z‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have h2 : (c * ‖z‖ ^ p) ^ ((p : ℝ)⁻¹) = c ^ ((p : ℝ)⁻¹) * ‖z‖ := by
      rw [Real.mul_rpow hc.le (pow_nonneg hz_pos.le p), ← Real.rpow_natCast,
        ← Real.rpow_mul hz_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    exact h2 ▸ Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hz_pos.le p)) (hbd p hp).1
      (inv_nonneg.mpr hp_pos.le)
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have h2 : (‖z‖ ^ p) ^ ((p : ℝ)⁻¹) = ‖z‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le,
        mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    exact h2 ▸ Real.rpow_le_rpow (norm_nonneg _) (hbd p hp).2 (inv_nonneg.mpr hp_pos.le)

/-- Asymptotic convergence factor $\rho(\lambda)$ of Chebyshev semi-iteration applied to
$A - \lambda I_n$, defined as $\limsup_{p \to \infty} \|\Omega_p(A - \lambda I_n)\|_2^{1/p}$. -/
noncomputable def matrixAsympConvFactor {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (μmin μmax : ℝ) (lam : ℂ) : ℝ :=
  limsup
    (fun p : ℕ ↦
      ‖Polynomial.aeval (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ))
        (complexChebResidualPoly p μmin μmax lam)‖ ^ ((p : ℝ)⁻¹))
    atTop

/-- Definitional expansion of `matrixAsympConvFactor`. -/
theorem matrixAsympConvFactor_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (μmin μmax : ℝ) (lam : ℂ) :
    matrixAsympConvFactor A μmin μmax lam =
      limsup
        (fun p : ℕ ↦
          ‖Polynomial.aeval (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ))
            (complexChebResidualPoly p μmin μmax lam)‖ ^ ((p : ℝ)⁻¹))
        atTop := by
  rfl

/-- Exact limit of $\|\Omega_p(A - \lambda I_n)\|_2^{1/p}$ for $\Re(\lambda) < \mu_{\min}$:
equals $|x(\lambda) + \sqrt{x(\lambda)^2 - 1}|^{-1}$. -/
theorem tendsto_opNorm_complexChebResidualPoly_rpow_inv {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {lam : ℂ} (hlam : lam.re < hA.isHermitian.isSymm.minEigenvalue) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    let x := complexChebRatio μmin μmax lam
    Tendsto
      (fun p : ℕ ↦
        ‖Polynomial.aeval (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ))
          (complexChebResidualPoly p μmin μmax lam)‖ ^ ((p : ℝ)⁻¹))
      atTop (𝓝 ‖x + Complex.sqrt (x ^ 2 - 1)‖⁻¹) := by
  dsimp only
  set μmin := hA.isHermitian.isSymm.minEigenvalue
  set μmax := hA.isHermitian.isSymm.maxEigenvalue
  set x := complexChebRatio μmin μmax lam
  have hx : 1 < x.re := one_lt_re_complexChebRatio hμ hlam
  have hne : ‖x + Complex.sqrt (x ^ 2 - 1)‖ ≠ 0 := by
    obtain ⟨h1, h2⟩ := norm_lt_norm_add_sqrt_sq_sub_one hx; linarith
  refine ((tendsto_norm_chebT_rpow_inv hx).inv₀ hne).congr fun p ↦ ?_
  rw [l2_opNorm_aeval_complexChebResidualPoly hA hμ hlam p, Real.inv_rpow (norm_nonneg _)]

private lemma matrixAsympConvFactor_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {lam : ℂ} (hlam : lam.re < hA.isHermitian.isSymm.minEigenvalue) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    let x := complexChebRatio μmin μmax lam
    matrixAsympConvFactor A μmin μmax lam = ‖x + Complex.sqrt (x ^ 2 - 1)‖⁻¹ := by
  dsimp only
  rw [matrixAsympConvFactor_def]
  exact (tendsto_opNorm_complexChebResidualPoly_rpow_inv hA hμ hlam).limsup_eq

/-- Lemma 3 (`lem:asymptoticrate`, Axelsson 1996, p. 187): the asymptotic convergence factor
$\rho(\lambda_j)$ equals $|x(\lambda_j) + \sqrt{x(\lambda_j)^2 - 1}|^{-1}$, coinciding with
both $\lim_{p \to \infty} (\max_{z \in S_j} |\Omega_p(z)|)^{1/p}$ and
$\lim_{p \to \infty} (|T_p(x(\lambda_j))|^{1/p})^{-1}$. -/
theorem lem_asymptoticrate {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {ℓ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ)
    (j : Fin ℓ) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    let lam := scaledRoot ℓ α j
    let x := complexChebRatio μmin μmax lam
    matrixAsympConvFactor A μmin μmax lam = ‖x + Complex.sqrt (x ^ 2 - 1)‖⁻¹ ∧
    Tendsto
      (fun p : ℕ ↦
        (sSup ((fun z ↦ ‖(complexChebResidualPoly p μmin μmax lam).eval z‖) ''
          eigenSegment μmin μmax lam)) ^ ((p : ℝ)⁻¹))
      atTop (𝓝 (matrixAsympConvFactor A μmin μmax lam)) ∧
    Tendsto
      (fun p : ℕ ↦ (‖(Chebyshev.T ℂ (p : ℤ)).eval x‖ ^ ((p : ℝ)⁻¹))⁻¹)
      atTop (𝓝 (matrixAsympConvFactor A μmin μmax lam)) := by
  dsimp only
  have hlam := scaledRoot_re_lt_of_lt_pow hα0 hA.isSymm_minEigenvalue_pos hα_lt j
  have hval := matrixAsympConvFactor_eq hA hμ hlam
  have hlim := tendsto_opNorm_complexChebResidualPoly_rpow_inv hA hμ hlam
  refine ⟨hval, hval.symm ▸ hlim.congr fun p ↦ ?_, hval.symm ▸ hlim.congr fun p ↦ ?_⟩
  · rw [l2_opNorm_aeval_complexChebResidualPoly hA hμ hlam p,
      (isGreatest_norm_complexChebResidualPoly_on_segment p hμ hlam).2.csSup_eq]
  · rw [l2_opNorm_aeval_complexChebResidualPoly hA hμ hlam p, Real.inv_rpow (norm_nonneg _)]

/-- Non-strict comparison $|x + \sqrt{x^2 - 1}| \ge \Re(x) + \sqrt{\Re(x)^2 - 1}$ for all
$x \in \mathbb{C}$. -/
theorem norm_add_sqrt_sq_sub_one_ge_re (x : ℂ) :
    x.re + Real.sqrt (x.re ^ 2 - 1) ≤ ‖x + Complex.sqrt (x ^ 2 - 1)‖ :=
  le_trans (by rw [Complex.add_re]; linarith [re_complex_sqrt_sq_sub_one_ge x])
    (Complex.re_le_norm _)

/-- Core inequality of Theorem 4 (`Eq:inequality_complex_real`): for $\Re(x) > 1$ and
$\Im(x) \ne 0$, $|x + \sqrt{x^2 - 1}| > \Re(x) + \sqrt{\Re(x)^2 - 1}$. -/
theorem norm_add_sqrt_sq_sub_one_gt_re {x : ℂ} (hx : 1 < x.re) (him : x.im ≠ 0) :
    x.re + Real.sqrt (x.re ^ 2 - 1) < ‖x + Complex.sqrt (x ^ 2 - 1)‖ := by
  obtain ⟨hre, -, hnsq⟩ := sq_sub_one_parts x
  have hnorm_gt : x.re ^ 2 + x.im ^ 2 - 1 < ‖x ^ 2 - 1‖ := by
    have hb2 : 0 < x.im ^ 2 := sq_pos_of_ne_zero him
    nlinarith [norm_nonneg (x ^ 2 - 1)]
  have hre_strict : Real.sqrt (x.re ^ 2 - 1) < (Complex.sqrt (x ^ 2 - 1)).re := by
    rw [(complex_sqrt_parts (x ^ 2 - 1)).1]; exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
  exact lt_of_lt_of_le (by rw [Complex.add_re]; linarith) (Complex.re_le_norm _)

/-- Real-part algebraic identity: for $\mu_{\min} < \mu_{\max}$ and $r < \mu_{\min}$,
$(x(r) + \sqrt{x(r)^2 - 1})^{-1} = \sigma(r)$. -/
theorem inv_add_sqrt_sq_sub_one_eq_chebConvFactor {μmin μmax r : ℝ}
    (hμ : μmin < μmax) (hr : r < μmin) :
    ((complexChebRatio μmin μmax (r : ℂ)).re +
      Real.sqrt ((complexChebRatio μmin μmax (r : ℂ)).re ^ 2 - 1))⁻¹ =
      chebConvFactor μmin μmax r := by
  have hlo : 0 < μmin - r := sub_pos.mpr hr
  set κ := (μmax - r) / (μmin - r)
  have hκ_gt : 1 < κ := (one_lt_div hlo).mpr (by linarith)
  set s := Real.sqrt κ
  have hs_gt : 1 < s := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hκ_gt
  have hs_sq : s ^ 2 = κ := Real.sq_sqrt (lt_trans zero_lt_one hκ_gt).le
  have hκm1 : κ - 1 ≠ 0 := (sub_pos.mpr hκ_gt).ne'
  have hre : (complexChebRatio μmin μmax (r : ℂ)).re = (κ + 1) / (κ - 1) := by
    rw [(complexChebRatio_parts μmin μmax (r : ℂ)).1, Complex.ofReal_re]
    have h1 : κ - 1 = (μmax - μmin) / (μmin - r) := by dsimp [κ]; field_simp [hlo.ne']; ring
    have h2 : κ + 1 = (μmax + μmin - 2 * r) / (μmin - r) := by dsimp [κ]; field_simp [hlo.ne']; ring
    rw [h2, h1, div_div_div_cancel_right₀ hlo.ne']
  have hsqrt : Real.sqrt (((κ + 1) / (κ - 1)) ^ 2 - 1) = 2 * s / (κ - 1) := by
    rw [show ((κ + 1) / (κ - 1)) ^ 2 - 1 = (2 * s / (κ - 1)) ^ 2 by
      rw [← hs_sq]; field_simp [show s ^ 2 - 1 ≠ 0 by nlinarith]; ring]
    exact Real.sqrt_sq (by positivity [sub_pos.mpr hκ_gt])
  rw [hre, hsqrt, chebConvFactor_def,
    show (κ + 1) / (κ - 1) + 2 * s / (κ - 1) = (s + 1) / (s - 1) by
      rw [← hs_sq]; field_simp [show s ^ 2 - 1 ≠ 0 by nlinarith, (sub_pos.mpr hs_gt).ne']; ring,
    inv_div]

/-- For a real shift $\Re(\lambda) < \mu_{\min}$, the asymptotic convergence factor equals the
real-shift Chebyshev factor $\sigma(\Re(\lambda))$. -/
theorem thm_convergence_real_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {lam : ℂ} (hlam : lam.re < hA.isHermitian.isSymm.minEigenvalue) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    matrixAsympConvFactor A μmin μmax ((lam.re : ℝ) : ℂ) =
      chebConvFactor μmin μmax lam.re := by
  dsimp only
  set μmin := hA.isHermitian.isSymm.minEigenvalue
  set μmax := hA.isHermitian.isSymm.maxEigenvalue
  set x := complexChebRatio μmin μmax ((lam.re : ℝ) : ℂ)
  have hlam' : (((lam.re : ℝ) : ℂ)).re < μmin := by simpa using hlam
  have hx_re : 1 < x.re := one_lt_re_complexChebRatio hμ hlam'
  have hx_real : x = (x.re : ℂ) := Complex.ext rfl (by
    rw [(complexChebRatio_parts _ _ _).2]; simp)
  have hx2_eq : x ^ 2 - 1 = (((x.re ^ 2 - 1 : ℝ) : ℂ)) := by
    conv_lhs => rw [hx_real]
    push_cast; ring
  have hx2_nn : 0 ≤ x.re ^ 2 - 1 := by nlinarith
  have hsqrt : Complex.sqrt (x ^ 2 - 1) = ((Real.sqrt (x.re ^ 2 - 1) : ℝ) : ℂ) := by
    rw [hx2_eq, Complex.sqrt_eq_real_add_ite]
    simp only [Complex.norm_real, Real.norm_of_nonneg hx2_nn, Complex.ofReal_re, Complex.ofReal_im,
      le_refl, ↓reduceIte, sub_self, zero_div, Real.sqrt_zero, Complex.ofReal_zero, mul_zero,
      zero_mul, add_zero]
    congr 2; ring
  have hnorm : ‖x + Complex.sqrt (x ^ 2 - 1)‖ = x.re + Real.sqrt (x.re ^ 2 - 1) := by
    have hadd : x + Complex.sqrt (x ^ 2 - 1) = ((x.re + Real.sqrt (x.re ^ 2 - 1) : ℝ) : ℂ) := by
      rw [hsqrt]
      apply Complex.ext
      · simp
      · have hxim : x.im = 0 := by rw [(complexChebRatio_parts _ _ _).2]; simp
        simp [hxim]
    rw [hadd, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [Real.sqrt_nonneg (x.re ^ 2 - 1)])]
  rw [matrixAsympConvFactor_eq hA hμ hlam', hnorm]
  exact inv_add_sqrt_sq_sub_one_eq_chebConvFactor hμ hlam

/-- Theorem 4 (`thm:convergence`, strict inequality for complex roots): for
$0 < \alpha < \mu_{\min}^\ell$ and any scaled root $\lambda_j$ with $\Im(\lambda_j) \ne 0$,
$\rho(\lambda_j) < \rho(\Re(\lambda_j)) = \sigma_j$. -/
theorem thm_convergence_strict {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {ℓ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ)
    {j : Fin ℓ} (him : (scaledRoot ℓ α j).im ≠ 0) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    matrixAsympConvFactor A μmin μmax (scaledRoot ℓ α j) <
      matrixAsympConvFactor A μmin μmax (((scaledRoot ℓ α j).re : ℝ) : ℂ) ∧
    matrixAsympConvFactor A μmin μmax (((scaledRoot ℓ α j).re : ℝ) : ℂ) =
      chebConvFactor μmin μmax (scaledRoot ℓ α j).re := by
  dsimp only
  set μmin := hA.isHermitian.isSymm.minEigenvalue
  set μmax := hA.isHermitian.isSymm.maxEigenvalue
  have hlam := scaledRoot_re_lt_of_lt_pow hα0 hA.isSymm_minEigenvalue_pos hα_lt j
  have hreal_eq := thm_convergence_real_eq hA hμ hlam
  refine ⟨?_, hreal_eq⟩
  rw [matrixAsympConvFactor_eq hA hμ hlam, hreal_eq]
  set x := complexChebRatio μmin μmax (scaledRoot ℓ α j)
  have hx_re : 1 < x.re := one_lt_re_complexChebRatio hμ hlam
  have hx_im : x.im ≠ 0 := by
    rw [(complexChebRatio_parts μmin μmax _).2]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero him)) (sub_pos.mpr hμ).ne'
  have hx_re_eq : x.re = (complexChebRatio μmin μmax (((scaledRoot ℓ α j).re : ℝ) : ℂ)).re := by
    rw [(complexChebRatio_parts μmin μmax _).1, (complexChebRatio_parts μmin μmax _).1,
      Complex.ofReal_re]
  rw [← inv_add_sqrt_sq_sub_one_eq_chebConvFactor hμ hlam, ← hx_re_eq]
  exact inv_strictAnti₀ (by linarith [Real.sqrt_nonneg (x.re ^ 2 - 1)])
    (norm_add_sqrt_sq_sub_one_gt_re hx_re hx_im)

/-- Non-strict version of Theorem 4 valid for every scaled root $\lambda_j$ (real or complex):
$\rho(\lambda_j) \le \sigma_j$. -/
theorem thm_convergence_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hμ : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {ℓ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ)
    (j : Fin ℓ) :
    let μmin := hA.isHermitian.isSymm.minEigenvalue
    let μmax := hA.isHermitian.isSymm.maxEigenvalue
    matrixAsympConvFactor A μmin μmax (scaledRoot ℓ α j) ≤
      chebConvFactor μmin μmax (scaledRoot ℓ α j).re := by
  dsimp only
  by_cases him : (scaledRoot ℓ α j).im = 0
  · have hreal : scaledRoot ℓ α j = (((scaledRoot ℓ α j).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [him])
    have hlam := scaledRoot_re_lt_of_lt_pow hα0 hA.isSymm_minEigenvalue_pos hα_lt j
    conv_lhs => rw [hreal]
    rw [thm_convergence_real_eq hA hμ hlam]
  · obtain ⟨hlt, heq⟩ := thm_convergence_strict hA hμ hα0 hα_lt him
    exact heq ▸ hlt.le

/-- Complex conjugate roots share the same real-part upper bound $\sigma(\overline{\lambda}) =
\sigma(\lambda)$. -/
theorem chebConvFactor_conj (μmin μmax : ℝ) (lam : ℂ) :
    chebConvFactor μmin μmax (starRingEnd ℂ lam).re = chebConvFactor μmin μmax lam.re := by
  simp

/-- Monotonicity of the Theorem 4 upper bounds across scaled roots:
$\Re(\lambda_m) < \Re(\lambda_k) \implies \sigma_m < \sigma_k$. -/
theorem chebConvFactor_mono_roots {ℓ : ℕ} {μmin μmax α : ℝ} (hμmin : 0 < μmin)
    (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ)
    {m k : Fin ℓ} (hre : (scaledRoot ℓ α m).re < (scaledRoot ℓ α k).re) :
    chebConvFactor μmin μmax (scaledRoot ℓ α m).re <
      chebConvFactor μmin μmax (scaledRoot ℓ α k).re :=
  (chebConvFactor_strictMono hμ hre (scaledRoot_re_lt_of_lt_pow hα0 hμmin hα_lt k)).2.1

/-- For even $\ell$, the real-part bound $\sigma_j$ of every other scaled root ($j \ne \ell / 2$)
is strictly bounded below by $\sigma_{\ell / 2}$. -/
theorem chebConvFactor_half_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (heven : Even ℓ)
    {μmin μmax α : ℝ} (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α)
    (hα_lt : α < μmin ^ ℓ) {j : Fin ℓ} (hjh : j.1 ≠ ℓ / 2) :
    chebConvFactor μmin μmax (scaledRoot ℓ α ⟨ℓ / 2, Nat.div_lt_self hℓ one_lt_two⟩).re <
      chebConvFactor μmin μmax (scaledRoot ℓ α j).re := by
  apply chebConvFactor_mono_roots hμmin hμ hα0 hα_lt
  rcases lt_or_gt_of_ne hjh with hlt | hgt
  · exact scaledRoot_re_strictAnti_firstHalf heven hα0 hlt le_rfl
  · exact scaledRoot_re_strictMono_secondHalf heven hα0 le_rfl hgt

end ComplexChebyshev

/-! ### Section 3.3: Proposition 2 (Opfer–Schober optimal degree-1 polynomial) -/

section OpferSchober

/-- Opfer–Schober (1984, Example 5.1) optimal degree-$1$ residual polynomial on the complex
segment $[z_N, z_1]$:
$\Omega_1^*(z) = 1 - \frac{z}{|z_1| + |z_N|}\left(\frac{|z_1|}{z_1} + \frac{|z_N|}{z_N}\right)$. -/
noncomputable def opferSchoberPoly1 (z₁ zN : ℂ) : Polynomial ℂ :=
  1 - C (((‖z₁‖ : ℂ) / z₁ + (‖zN‖ : ℂ) / zN) / ((‖z₁‖ + ‖zN‖ : ℝ) : ℂ)) * X

/-- Definitional expansion of `opferSchoberPoly1`. -/
theorem opferSchoberPoly1_def (z₁ zN : ℂ) :
    opferSchoberPoly1 z₁ zN =
      1 - C (((‖z₁‖ : ℂ) / z₁ + (‖zN‖ : ℂ) / zN) / ((‖z₁‖ + ‖zN‖ : ℝ) : ℂ)) * X := by
  rfl

/-- `opferSchoberPoly1` belongs to `Polynomial.residualPolySet ℂ 1`. -/
theorem opferSchoberPoly1_mem_residualPolySet (z₁ zN : ℂ) :
    opferSchoberPoly1 z₁ zN ∈ Polynomial.residualPolySet ℂ 1 := by
  rw [Polynomial.mem_residualPolySet_iff, opferSchoberPoly1_def]
  exact ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sub_le _ _).trans (max_le
    (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1)))
    (Polynomial.degree_C_mul_X_le _))), by simp⟩

/-- Exact maximum modulus of `opferSchoberPoly1` on the segment $[z_N, z_1]$ (Opfer–Schober 1984,
Eq. (5.6)): when $\Re(z_1) > 0$ and $\Re(z_N) > 0$, the maximum equals
$|z_1 - z_N| / (|z_1| + |z_N|) < 1$. -/
theorem isGreatest_norm_opferSchoberPoly1_on_segment {z₁ zN : ℂ}
    (hz₁ : 0 < z₁.re) (hzN : 0 < zN.re) :
    IsGreatest
      ((fun z ↦ ‖(opferSchoberPoly1 z₁ zN).eval z‖) '' segment ℝ zN z₁)
      (‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖)) ∧
    ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) < 1 := by
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by simp [h] at hz₁
  have hzN_ne : zN ≠ 0 := fun h ↦ by simp [h] at hzN
  have hsum_pos : 0 < ‖z₁‖ + ‖zN‖ := add_pos (norm_pos_iff.mpr hz₁_ne) (norm_pos_iff.mpr hzN_ne)
  have hsum_ne : ((‖z₁‖ + ‖zN‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  have heval1 : ‖(opferSchoberPoly1 z₁ zN).eval z₁‖ = ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) := by
    rw [show (opferSchoberPoly1 z₁ zN).eval z₁ =
        ((‖zN‖ : ℂ) / zN) * ((zN - z₁) / ((‖z₁‖ + ‖zN‖ : ℝ) : ℂ)) by
      simp only [opferSchoberPoly1_def, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      push_cast; field_simp [hz₁_ne, hzN_ne, hsum_ne]; ring]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg zN),
      div_self (norm_pos_iff.mpr hzN_ne).ne', one_mul, norm_div, norm_sub_rev, Complex.norm_real,
      Real.norm_of_nonneg hsum_pos.le]
  have hevalN : ‖(opferSchoberPoly1 z₁ zN).eval zN‖ = ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) := by
    rw [show (opferSchoberPoly1 z₁ zN).eval zN =
        ((‖z₁‖ : ℂ) / z₁) * ((z₁ - zN) / ((‖z₁‖ + ‖zN‖ : ℝ) : ℂ)) by
      simp only [opferSchoberPoly1_def, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      push_cast; field_simp [hz₁_ne, hzN_ne, hsum_ne]; ring]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z₁),
      div_self (norm_pos_iff.mpr hz₁_ne).ne', one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hsum_pos.le]
  refine ⟨⟨⟨z₁, right_mem_segment ℝ zN z₁, heval1⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases (segment_eq_image ℝ zN z₁ ▸ hz) with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    rw [show (opferSchoberPoly1 z₁ zN).eval ((1 - t) • zN + t • z₁) =
        (1 - t) • (opferSchoberPoly1 z₁ zN).eval zN + t • (opferSchoberPoly1 z₁ zN).eval z₁ by
      simp only [opferSchoberPoly1_def, eval_sub, eval_one, eval_mul, eval_C, eval_X,
        Complex.real_smul]; push_cast; ring]
    calc ‖(1 - t) • (opferSchoberPoly1 z₁ zN).eval zN + t • (opferSchoberPoly1 z₁ zN).eval z₁‖
        ≤ (1 - t) * ‖(opferSchoberPoly1 z₁ zN).eval zN‖ +
            t * ‖(opferSchoberPoly1 z₁ zN).eval z₁‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
            Real.norm_of_nonneg ht0]
      _ = ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) := by rw [heval1, hevalN]; ring
  · rw [div_lt_one hsum_pos]
    have h1 : ‖z₁ - zN‖ ^ 2 = ‖z₁‖ ^ 2 + ‖zN‖ ^ 2 - 2 * (z₁.re * zN.re + z₁.im * zN.im) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im]; ring
    have him_bd : -z₁.im * zN.im ≤ ‖z₁‖ * ‖zN‖ :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (Complex.abs_im_le_norm z₁) (Complex.abs_im_le_norm zN)
          (abs_nonneg _) (norm_nonneg _)
    nlinarith [mul_pos hz₁ hzN, norm_nonneg (z₁ - zN)]

/-- Minimax optimality of `opferSchoberPoly1` over `Polynomial.residualPolySet ℂ 1`: for every
$q \in \mathcal{P}_1^{(1)}(\mathbb{C})$, the Opfer–Schober bound is at most
$\max(|q(z_1)|, |q(z_N)|)$ and hence at most $\sup_{z \in [z_N, z_1]} |q(z)|$. -/
theorem opferSchoberPoly1_isMinimaxOptimal {z₁ zN : ℂ} (hz₁ : z₁ ≠ 0) (hzN : zN ≠ 0)
    {q : Polynomial ℂ} (hq : q ∈ Polynomial.residualPolySet ℂ 1) :
    ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) ≤ max ‖q.eval z₁‖ ‖q.eval zN‖ ∧
    ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) ≤ sSup ((fun z ↦ ‖q.eval z‖) '' segment ℝ zN z₁) := by
  obtain ⟨r, hr_lt, hq_eq⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hq
  have hr_const : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero <| by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hlt := Polynomial.mem_degreeLT.mp hr_lt
      rw [Polynomial.degree_eq_natDegree hr0] at hlt
      have : r.natDegree < 1 := WithBot.coe_lt_coe.mp hlt
      omega
  set a := r.coeff 0
  have heval : ∀ z : ℂ, q.eval z = 1 - a * z := fun z ↦ by
    rw [hq_eq, hr_const]; simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C]; ring
  set M := max ‖q.eval z₁‖ ‖q.eval zN‖
  have hsum_pos : 0 < ‖z₁‖ + ‖zN‖ := add_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hzN)
  have hmax : ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) ≤ M := by
    rw [div_le_iff₀ hsum_pos]
    have h1 : ‖z₁ - zN‖ = ‖zN * (1 - a * z₁) - z₁ * (1 - a * zN)‖ := by
      rw [norm_sub_rev]; congr 1; ring
    have h2 : ‖zN * (1 - a * z₁) - z₁ * (1 - a * zN)‖ ≤
        ‖zN‖ * ‖q.eval z₁‖ + ‖z₁‖ * ‖q.eval zN‖ := by
      rw [heval, heval, ← norm_mul, ← norm_mul]; exact norm_sub_le _ _
    nlinarith [le_max_left ‖q.eval z₁‖ ‖q.eval zN‖, le_max_right ‖q.eval z₁‖ ‖q.eval zN‖,
      norm_nonneg z₁, norm_nonneg zN]
  have hbdd : BddAbove ((fun z ↦ ‖q.eval z‖) '' segment ℝ zN z₁) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases (segment_eq_image ℝ zN z₁ ▸ hz) with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    have hlin : q.eval ((1 - t) • zN + t • z₁) = (1 - t) • q.eval zN + t • q.eval z₁ := by
      simp only [heval, Complex.real_smul]; push_cast; ring
    rw [hlin]
    have hstep := norm_add_le ((1 - t) • q.eval zN) (t • q.eval z₁)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
      Real.norm_of_nonneg ht0] at hstep
    nlinarith [le_max_left ‖q.eval z₁‖ ‖q.eval zN‖, le_max_right ‖q.eval z₁‖ ‖q.eval zN‖]
  exact ⟨hmax, le_trans hmax (max_le
    (le_csSup hbdd ⟨z₁, right_mem_segment ℝ zN z₁, rfl⟩)
    (le_csSup hbdd ⟨zN, left_mem_segment ℝ zN z₁, rfl⟩))⟩

/-- Non-strict degree-$1$ comparison (Proposition 2, all $\lambda$ with
$\Re(\lambda) < \mu_{\min}$):
$|z_1 - z_N| / (|z_1| + |z_N|) \le |T_1(x(\lambda))|^{-1} = |z_1 - z_N| / |z_1 + z_N|$. -/
theorem prop_opferSchober_le_chebyshev1 {μmin μmax : ℝ} (hμ : μmin < μmax)
    {lam : ℂ} (hlam : lam.re < μmin) :
    let z₁ : ℂ := (μmax : ℂ) - lam
    let zN : ℂ := (μmin : ℂ) - lam
    ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) ≤
      ‖(Chebyshev.T ℂ 1).eval (complexChebRatio μmin μmax lam)‖⁻¹ ∧
    ‖(Chebyshev.T ℂ 1).eval (complexChebRatio μmin μmax lam)‖⁻¹ = ‖z₁ - zN‖ / ‖z₁ + zN‖ := by
  dsimp only
  set z₁ : ℂ := (μmax : ℂ) - lam
  set zN : ℂ := (μmin : ℂ) - lam
  have hT1 : ‖(Chebyshev.T ℂ 1).eval (complexChebRatio μmin μmax lam)‖⁻¹ =
      ‖z₁ - zN‖ / ‖z₁ + zN‖ := by
    rw [Chebyshev.T_one, eval_X, complexChebRatio_eq_endpoints, norm_div, inv_div]
  have hpos : 0 < ‖z₁ + zN‖ := lt_of_lt_of_le (by simp [z₁, zN]; linarith) (Complex.re_le_norm _)
  exact ⟨hT1.symm ▸ div_le_div_of_nonneg_left (norm_nonneg _) hpos (norm_add_le z₁ zN), hT1⟩

/-- Proposition 2 (Section 3.3): for $\mu_{\min} < \mu_{\max}$, $\Re(\lambda) < \mu_{\min}$, and
$\Im(\lambda) \ne 0$, the Opfer–Schober degree-$1$ minimax polynomial achieves strictly smaller
maximum modulus on $S(\lambda)$ than the degree-$1$ shifted Chebyshev polynomial. -/
theorem prop_opferSchober_lt_chebyshev1 {μmin μmax : ℝ} (hμ : μmin < μmax)
    {lam : ℂ} (hlam : lam.re < μmin) (him : lam.im ≠ 0) :
    let z₁ : ℂ := (μmax : ℂ) - lam
    let zN : ℂ := (μmin : ℂ) - lam
    ‖z₁ - zN‖ / (‖z₁‖ + ‖zN‖) <
      ‖(Chebyshev.T ℂ 1).eval (complexChebRatio μmin μmax lam)‖⁻¹ ∧
    ‖(Chebyshev.T ℂ 1).eval (complexChebRatio μmin μmax lam)‖⁻¹ = ‖z₁ - zN‖ / ‖z₁ + zN‖ := by
  dsimp only
  set z₁ : ℂ := (μmax : ℂ) - lam
  set zN : ℂ := (μmin : ℂ) - lam
  have hT1 := (prop_opferSchober_le_chebyshev1 hμ hlam).2
  refine ⟨?_, hT1⟩
  rw [hT1]
  have hdiff : 0 < ‖z₁ - zN‖ := lt_of_lt_of_le (by simp [z₁, zN]; linarith) (Complex.re_le_norm _)
  have hsum : 0 < ‖z₁ + zN‖ := lt_of_lt_of_le (by simp [z₁, zN]; linarith) (Complex.re_le_norm _)
  have hcross_pos : 0 < (z₁.re * zN.im - z₁.im * zN.re) ^ 2 := by
    rw [show z₁.re * zN.im - z₁.im * zN.re = -(μmax - μmin) * lam.im by simp [z₁, zN]; ring]
    exact sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_pos.mpr hμ).ne') him)
  have hlag : (‖z₁‖ * ‖zN‖) ^ 2 =
      (z₁.re * zN.re + z₁.im * zN.im) ^ 2 + (z₁.re * zN.im - z₁.im * zN.re) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]; ring
  have hdot_pos : 0 < z₁.re * zN.re + z₁.im * zN.im := by
    have : z₁.re * zN.re + z₁.im * zN.im =
        (μmax - lam.re) * (μmin - lam.re) + lam.im ^ 2 := by simp [z₁, zN]; ring
    nlinarith [sq_nonneg lam.im]
  have hdot_lt : z₁.re * zN.re + z₁.im * zN.im < ‖z₁‖ * ‖zN‖ := by
    nlinarith [mul_nonneg (norm_nonneg z₁) (norm_nonneg zN)]
  have hsum_sq : ‖z₁ + zN‖ ^ 2 = ‖z₁‖ ^ 2 + ‖zN‖ ^ 2 + 2 * (z₁.re * zN.re + z₁.im * zN.im) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
      Complex.add_re, Complex.add_im]; ring
  have hstrict : ‖z₁ + zN‖ < ‖z₁‖ + ‖zN‖ := by
    nlinarith [norm_nonneg (z₁ + zN), norm_nonneg z₁, norm_nonneg zN]
  exact div_lt_div_of_pos_left hdiff hsum hstrict

end OpferSchober

end

end Papers.arxiv_2506_03947

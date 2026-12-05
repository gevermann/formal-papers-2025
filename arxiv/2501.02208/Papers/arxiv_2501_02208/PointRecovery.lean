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
public import Papers.arxiv_2501_02208.Implementation
public import Papers.arxiv_2501_02208.RotationPerturbation
public import Papers.arxiv_2501_02208.Convergence
public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Point-Cloud Recovery and Intended-Domain Witnesses for RMDS-AAP

Establishes uniform row-wise Euclidean point-location linear convergence for RMDS-AAP under
standard Lean axioms, together with Orthogonal Procrustes alignment for centered point clouds,
a centered counterexample to $1$-Lipschitz rank-$1$ spectral truncation, and a concrete
intended-domain witness with nonzero sparse outliers and condition number $\kappa > 1$:

1. **Uniform point-location linear convergence**:
   - `rmds_aap_point_recovery_raw`: explicit pre-threshold bound with constant
     $1004 = 492 + 16 + 48 + 448$ on $\|X^{k+1} - X^\star R^{k+1}\|_{2,\infty}$.
   - `rmds_aap_point_recovery`: contracted bound
     $$\|X^{k+1} - X^\star R^{k+1}\|_{2,\infty} \le
       \sqrt{\frac{\mu r \kappa \lambda_1^\star}{n}}\,\gamma^{k+1}$$
     under $\alpha \le \frac{1}{1624}\frac{\gamma}{\mu r \kappa^2}$.
   - `exists_rmds_point_estimate_and_svd`: unconditional existence of the rank-$r$ spectral factor
     $(U^{k+1}, \Lambda^{k+1})$ and compact singular value decomposition achieving the recovery
     bound at every iterate $k \ge 0$.
2. **Centered point-cloud recovery via Orthogonal Procrustes alignment**:
   - `rmds_aap_point_recovery_centered`: combines $X_c = X^\star Q^\star$ and Procrustes trace
     maximization to show $(Q^\star)^T R^{k+1} \in \mathcal{O}(r)$ minimizes
     $\|X^{k+1} - X_c G\|_{\mathrm{F}}$ over $\mathcal{O}(r)$ while achieving uniform row-wise
     $\ell_2$ contraction.
3. **Centered counterexample to $1$-Lipschitz rank-$1$ PSD truncation**:
   - `psdRankTrunc_sub_gt_perturbation_centered_counterexample`: exhibits centered $4 \times 4$
     symmetric matrices ($L^\star \mathbf{1} = 0$, $E \mathbf{1} = 0$, $1$-incoherent $U^\star$)
     with $\|E\|_2 \le 12 < \frac{1}{2}\lambda_1^\star$ and
     $\|\mathcal{H}_1^+(L^\star - E) - L^\star\|_2 \ge 15 > \|E\|_2$.
4. **Intended-domain non-vacuity witness**:
   - `rmds_aap_intended_domain_witness`: constructs a concrete centered rank-$2$ configuration of
     $n = 40000$ points in $\mathbb{R}^2$ with $\kappa = 9/4 > 1$, $\mu = 1$, and nonzero
     symmetric outlier matrix $S^\star \ne 0$ ($\alpha = 1/40000 > 0$) simultaneously inhabiting
     all hypotheses and conclusions of the point-cloud convergence and recovery theorems.

## Source correspondence

- `main.tex` (arXiv:2501.02208v1):
  Section 2 (Proposition 1, `main.tex:171-176`, and Remark 2, `main.tex:178-182`),
  Section 4.3 (`main.tex:462, 500` centered counterexample), and
  Section 4.4 (`sec:3.4`, `main.tex:542-604`).

Note: `psdRankTrunc_sub_gt_perturbation_centered_counterexample` refutes the intermediate inequality
$\|L^k - L^\star\|_2 \le \|E^{k-1}\|_2$ written at `main.tex:462, 500` even on centered subspaces
annihilating $\mathbf{1}$ under $1$-incoherence; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_02208

open Matrix

/-! ### Helper Power and Rational Root Estimates -/

section PowerHelpers

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have hexp : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
  rw [hexp, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma rpow_five_div_two_eq_sq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  have hexp : ((5 : ℝ) / 2) = (2 : ℝ) + (1 : ℝ) / 2 := by norm_num
  rw [hexp, Real.rpow_add hx, Real.rpow_two, ← Real.sqrt_eq_rpow]

private lemma sqrt_twenty_one_div_twenty_le :
    Real.sqrt (21 / 20 : ℝ) ≤ 41 / 40 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

end PowerHelpers

/-! ### Uniform Point-Location Linear Convergence -/

section PointRecoveryBounds

/-- Uncontracted four-term point-recovery error bound: under the standing convergence assumptions,
for any iterate $k \ge 0$, any orthonormal rank-$r$ eigendecomposition
$L^{k+1} = U^{k+1} \Lambda^{k+1} (U^{k+1})^T$, and any compact singular value decomposition of
$(X^\star)^T X^{k+1}$ yielding $R^{k+1} = Y^{k+1} (Z^{k+1})^T$, the reconstructed configuration
$X^{k+1} = U^{k+1} (\Lambda^{k+1})^{1/2}$ satisfies
$$\|X^{k+1} - X^\star R^{k+1}\|_{2,\infty} \le
  1004 (\alpha \mu r \kappa^{5/2}) \sqrt{\frac{\mu r}{n}} \sqrt{\lambda_1^\star}\,\gamma^k.$$ -/
theorem rmds_aap_point_recovery_raw {n r : ℕ} (hr : 1 ≤ r)
    {D Lstar Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar) (hD : D = opA Lstar + Sstar)
    (hξ_lo : entryInfNorm (opA Lstar) ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm (opA Lstar))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ < 1)
    (hα : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2)))
    (k : ℕ) {Uk1 : Matrix (Fin n) (Fin r) ℝ} {lamk1 : Fin r → ℝ}
    (hUk1 : Uk1.IsOrthonormalCols) (hantik1 : Antitone lamk1) (hposk1 : ∀ j, 0 < lamk1 j)
    (hLk1 : rmdsL D r ξ0 γ (k + 1) = Uk1 * Matrix.diagonal lamk1 * Uk1ᵀ)
    {svdX : Matrix.CompactSVD r r r}
    (hsvdX : svdX.IsCompactSVD
      ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
        (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j))))) :
    (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)) -
        (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) *
          (svdX.U * svdX.Vᵀ)).maxRowEuclideanNorm ≤
      1004 *
        (α * μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ ((5 : ℝ) / 2)) *
        Real.sqrt (μ * r / n) * Real.sqrt (lamstar ⟨0, hr⟩) * γ ^ k := by
  obtain ⟨hn2, hμ1, hα_nn, _⟩ :=
    params_pos_of_assumptions hr hUstar hpos hLstar h1 hinc hSstar
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hγ_pos : 0 < γ := by linarith
  have hγk_nn : 0 ≤ γ ^ k := pow_nonneg hγ_pos.le k
  set lam1 : ℝ := lamstar ⟨0, hr⟩
  set lamr : ℝ := lamstar ⟨r - 1, by omega⟩
  set κ : ℝ := lam1 / lamr
  set Dstar : Matrix (Fin n) (Fin n) ℝ := opA Lstar
  set Ek : Matrix (Fin n) (Fin n) ℝ := rmdsE D Sstar Lstar r ξ0 γ k
  set Sk1 : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lamk1 j)
  set Sstar_d : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lamstar j)
  have hlam1_pos : 0 < lam1 := hpos ⟨0, hr⟩
  have hlamr_pos : 0 < lamr := hpos ⟨r - 1, by omega⟩
  have hκ_ge_one : 1 ≤ κ :=
    (one_le_div hlamr_pos).mpr (hanti (Fin.le_def.mpr (Nat.zero_le _)))
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge_one
  have hsqrt_κ_ge_one : 1 ≤ Real.sqrt κ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ_ge_one
  have hκ_sq_ge_one : 1 ≤ κ ^ 2 := by nlinarith
  have hκ_le_sq : κ ≤ κ ^ 2 := by nlinarith
  have hrpow5 : κ ^ ((5 : ℝ) / 2) = κ ^ 2 * Real.sqrt κ :=
    rpow_five_div_two_eq_sq_mul_sqrt hκ_pos
  have hrpow3 : κ ^ ((3 : ℝ) / 2) = κ * Real.sqrt κ :=
    rpow_three_div_two_eq_mul_sqrt hκ_pos
  have hκ2_le_rpow5 : κ ^ 2 ≤ κ ^ ((5 : ℝ) / 2) := by
    rw [hrpow5]; exact le_mul_of_one_le_right (sq_nonneg κ) hsqrt_κ_ge_one
  have hsqrt_le_rpow5 : Real.sqrt κ ≤ κ ^ ((5 : ℝ) / 2) := by
    rw [hrpow5]; exact le_mul_of_one_le_left (Real.sqrt_nonneg κ) hκ_sq_ge_one
  have hκ32_le_rpow5 : κ * Real.sqrt κ ≤ κ ^ ((5 : ℝ) / 2) := by
    rw [hrpow5]; exact mul_le_mul_of_nonneg_right hκ_le_sq (Real.sqrt_nonneg κ)
  have hDstar_le : entryInfNorm Dstar ≤ 4 * (μ * r / n) * lam1 :=
    entryInfNorm_opA_Lstar_le_of_isIncoherent hr hUstar hanti hpos hLstar hinc
  have hDstar_div_lamr : (α * n) * (entryInfNorm Dstar / lamr) ≤ 4 * (α * μ * r * κ) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDstar_le hlamr_pos.le)
      (by positivity)).trans_eq (by dsimp only [κ]; field_simp [hn_pos.ne', hlamr_pos.ne'])
  have hlam1_div_sqrt_lamr : lam1 / Real.sqrt lamr = Real.sqrt κ * Real.sqrt lam1 := by
    have hsq : Real.sqrt lam1 * Real.sqrt lam1 = lam1 := Real.mul_self_sqrt hlam1_pos.le
    rw [show Real.sqrt κ = Real.sqrt lam1 / Real.sqrt lamr from
      (Real.sqrt_div hlam1_pos.le lamr)]
    calc lam1 / Real.sqrt lamr
        = (Real.sqrt lam1 * Real.sqrt lam1) / Real.sqrt lamr := by rw [hsq]
      _ = (Real.sqrt lam1 / Real.sqrt lamr) * Real.sqrt lam1 := by ring
  have hDstar_div_sqrt_lamr :
      (α * n) * (entryInfNorm Dstar / Real.sqrt lamr) ≤
        4 * (α * μ * r * Real.sqrt κ) * Real.sqrt lam1 := by
    have hsqrt_pos : 0 < Real.sqrt lamr := Real.sqrt_pos.mpr hlamr_pos
    calc (α * n) * (entryInfNorm Dstar / Real.sqrt lamr)
        ≤ (α * n) * ((4 * (μ * r / n) * lam1) / Real.sqrt lamr) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDstar_le hsqrt_pos.le)
            (by positivity)
      _ = 4 * (α * μ * r) * (lam1 / Real.sqrt lamr) := by field_simp [hn_pos.ne']
      _ = 4 * (α * μ * r * Real.sqrt κ) * Real.sqrt lam1 := by
          rw [hlam1_div_sqrt_lamr]; ring
  obtain ⟨hEk_op, hEk_small, hsub, _, _, _, _⟩ :=
    rmds_iteration_invariant hr hUstar hanti hpos hLstar h1 hinc hSstar hD hξ_lo hξ_hi
      hγ_lo hγ_hi.le hα k
  obtain ⟨svdH, hsvdH⟩ := exists_isCompactSVD_square (Ustarᵀ * Uk1)
  set Gk1 : Matrix (Fin r) (Fin r) ℝ := svdH.U * svdH.Vᵀ
  set Rk1 : Matrix (Fin r) (Fin r) ℝ := svdX.U * svdX.Vᵀ
  obtain ⟨hGktGk, _⟩ := orthogonal_rotation_of_isCompactSVD hsvdH
  obtain ⟨hDelta, _, hlamk1_le⟩ :=
    hsub Uk1 lamk1 hUk1 hantik1 hposk1 hLk1 svdH hsvdH
  have hLstar_symm : Lstar.IsSymm := isSymm_of_eq_mul_diagonal hLstar
  have hD_symm : D.IsSymm := hD ▸ (opA_isSymm hLstar_symm).add hSstar.isSymm
  have hEk_symm : Ek.IsSymm := rmdsE_isSymm hD_symm hSstar.isSymm hLstar_symm r ξ0 γ k
  have hnegEk_half : Matrix.spectralNorm (-Ek) ≤ (1 / 2 : ℝ) * lamr := by
    rw [Matrix.spectralNorm_neg]; linarith
  have hLk1_add : rmdsL D r ξ0 γ (k + 1) = psdRankTrunc r (Lstar + (-Ek)) := by
    rw [← sub_eq_add_neg]
    exact rmdsL_succ_eq_psdRankTrunc_sub_rmdsE hn1 hLstar_symm h1 hD r ξ0 γ k
  have hinc_u : Ustar.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) :=
    (isIncoherent_def Ustar μ).mp hinc
  have hSstar_norm : Matrix.spectralNorm Sstar_d ≤ Real.sqrt lam1 := by
    refine spectralNorm_diagonal_le _ (Real.sqrt_nonneg lam1) fun j ↦ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hanti (Fin.le_def.mpr (Nat.zero_le _)))
  have hSk1_norm : Matrix.spectralNorm Sk1 ≤ (41 / 40 : ℝ) * Real.sqrt lam1 := by
    have hsqrt_21 : Matrix.spectralNorm Sk1 ≤ Real.sqrt (21 / 20 : ℝ) * Real.sqrt lam1 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21 / 20) lam1]
      refine spectralNorm_diagonal_le _ (Real.sqrt_nonneg _) fun j ↦ ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hlamk1_le j)
    exact hsqrt_21.trans (mul_le_mul_of_nonneg_right sqrt_twenty_one_div_twenty_le
      (Real.sqrt_nonneg lam1))
  set T1 : Matrix (Fin n) (Fin r) ℝ := (Uk1 - Ustar * Gk1) * Sk1
  set T2 : Matrix (Fin n) (Fin r) ℝ := (Ustar * Gk1) * (Sk1 - Sstar_d)
  set T3 : Matrix (Fin n) (Fin r) ℝ := Ustar * (Gk1 * Sstar_d - Sstar_d * Gk1)
  set T4 : Matrix (Fin n) (Fin r) ℝ := (Ustar * Sstar_d) * (Gk1 - Rk1)
  have hsplit :
      Uk1 * Sk1 - (Ustar * Sstar_d) * Rk1 = T1 + T2 + T3 + T4 := by
    dsimp only [T1, T2, T3, T4]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  set W : ℝ := Real.sqrt (μ * r / n) * Real.sqrt lam1 * γ ^ k
  have hW_nn : 0 ≤ W := by positivity
  have hI1 : T1.maxRowEuclideanNorm ≤ 492 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W := by
    have h120 : 120 * (α * κ * n) * (entryInfNorm Dstar / lamr) ≤
        480 * (α * μ * r * κ ^ 2) := by
      calc 120 * (α * κ * n) * (entryInfNorm Dstar / lamr)
          = (120 * κ) * ((α * n) * (entryInfNorm Dstar / lamr)) := by ring
        _ ≤ (120 * κ) * (4 * (α * μ * r * κ)) :=
            mul_le_mul_of_nonneg_left hDstar_div_lamr (by positivity)
        _ = 480 * (α * μ * r * κ ^ 2) := by ring
    have hDelta' : (Uk1 - Ustar * Gk1).maxRowEuclideanNorm ≤
        480 * (α * μ * r * κ ^ 2) * Real.sqrt (μ * r / n) * γ ^ k :=
      hDelta.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h120 (Real.sqrt_nonneg _)) hγk_nn)
    calc T1.maxRowEuclideanNorm
        ≤ (Uk1 - Ustar * Gk1).maxRowEuclideanNorm * Matrix.spectralNorm Sk1 :=
          maxRowEuclideanNorm_mul_le _ _
      _ ≤ (480 * (α * μ * r * κ ^ 2) * Real.sqrt (μ * r / n) * γ ^ k) *
            ((41 / 40 : ℝ) * Real.sqrt lam1) :=
          mul_le_mul hDelta' hSk1_norm (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = 492 * (α * μ * r * κ ^ 2) * W := by dsimp only [W]; ring
      _ ≤ 492 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hκ2_le_rpow5 (by positivity)) (by norm_num)) hW_nn
  have hEk_div_sqrt :
      Matrix.spectralNorm Ek / Real.sqrt lamr ≤
        16 * (α * μ * r * Real.sqrt κ) * Real.sqrt lam1 * γ ^ k := by
    have hsqrt_pos : 0 < Real.sqrt lamr := Real.sqrt_pos.mpr hlamr_pos
    calc Matrix.spectralNorm Ek / Real.sqrt lamr
        ≤ (4 * (α * n) * entryInfNorm Dstar * γ ^ k) / Real.sqrt lamr :=
          div_le_div_of_nonneg_right hEk_op hsqrt_pos.le
      _ = 4 * ((α * n) * (entryInfNorm Dstar / Real.sqrt lamr)) * γ ^ k := by ring
      _ ≤ 4 * (4 * (α * μ * r * Real.sqrt κ) * Real.sqrt lam1) * γ ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDstar_div_sqrt_lamr (by norm_num)) hγk_nn
      _ = 16 * (α * μ * r * Real.sqrt κ) * Real.sqrt lam1 * γ ^ k := by ring
  have hI2 : T2.maxRowEuclideanNorm ≤ 16 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W := by
    have hSS : Matrix.spectralNorm (Sk1 - Sstar_d) ≤
        Matrix.spectralNorm Ek / Real.sqrt lamr := by
      simpa only [Matrix.spectralNorm_neg] using
        spectralNorm_sqrt_diagonal_sub_le_of_psdRankTrunc hr hUstar hanti hpos hLstar
          hEk_symm.neg hnegEk_half hLk1_add hUk1 hantik1 hposk1 hLk1
    have hUG_row : (Ustar * Gk1).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := by
      rw [maxRowEuclideanNorm_mul_of_orthogonal Ustar hGktGk]; exact hinc_u
    calc T2.maxRowEuclideanNorm
        ≤ (Ustar * Gk1).maxRowEuclideanNorm * Matrix.spectralNorm (Sk1 - Sstar_d) :=
          maxRowEuclideanNorm_mul_le _ _
      _ ≤ Real.sqrt (μ * r / n) *
            (16 * (α * μ * r * Real.sqrt κ) * Real.sqrt lam1 * γ ^ k) :=
          mul_le_mul hUG_row (hSS.trans hEk_div_sqrt) (Matrix.spectralNorm_nonneg _)
            (Real.sqrt_nonneg _)
      _ = 16 * (α * μ * r * Real.sqrt κ) * W := by dsimp only [W]; ring
      _ ≤ 16 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_le_rpow5 (by positivity)) (by norm_num)) hW_nn
  have hI3 : T3.maxRowEuclideanNorm ≤ 48 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W := by
    have hcomm : Matrix.spectralNorm (Gk1 * Sstar_d - Sstar_d * Gk1) ≤
        3 * κ * (Matrix.spectralNorm Ek / Real.sqrt lamr) := by
      simpa only [Matrix.spectralNorm_neg] using
        spectralNorm_rotation_sqrt_comm_le hr hUstar hanti hpos hLstar hEk_symm.neg
          hnegEk_half hLk1_add hUk1 hantik1 hposk1 hLk1 hsvdH
    have hcomm' : Matrix.spectralNorm (Gk1 * Sstar_d - Sstar_d * Gk1) ≤
        48 * (α * μ * r * (κ * Real.sqrt κ)) * Real.sqrt lam1 * γ ^ k :=
      (hcomm.trans (mul_le_mul_of_nonneg_left hEk_div_sqrt (by positivity))).trans_eq (by ring)
    calc T3.maxRowEuclideanNorm
        ≤ Ustar.maxRowEuclideanNorm * Matrix.spectralNorm (Gk1 * Sstar_d - Sstar_d * Gk1) :=
          maxRowEuclideanNorm_mul_le _ _
      _ ≤ Real.sqrt (μ * r / n) *
            (48 * (α * μ * r * (κ * Real.sqrt κ)) * Real.sqrt lam1 * γ ^ k) :=
          mul_le_mul hinc_u hcomm' (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = 48 * (α * μ * r * (κ * Real.sqrt κ)) * W := by dsimp only [W]; ring
      _ ≤ 48 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hκ32_le_rpow5 (by positivity)) (by norm_num)) hW_nn
  have hI4 : T4.maxRowEuclideanNorm ≤ 448 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W := by
    have hGR : Matrix.spectralNorm (Gk1 - Rk1) ≤
        28 * κ ^ ((3 : ℝ) / 2) * (Matrix.spectralNorm Ek / lamr) := by
      simpa only [Matrix.spectralNorm_neg] using
        spectralNorm_rotation_sub_le hr hUstar hanti hpos hLstar hEk_symm.neg hnegEk_half
          hLk1_add hUk1 hantik1 hposk1 hLk1 hsvdH hsvdX
    have hEk_div_lamr : Matrix.spectralNorm Ek / lamr ≤ 16 * (α * μ * r * κ) * γ ^ k := by
      calc Matrix.spectralNorm Ek / lamr
          ≤ (4 * (α * n) * entryInfNorm Dstar * γ ^ k) / lamr :=
            div_le_div_of_nonneg_right hEk_op hlamr_pos.le
        _ = 4 * ((α * n) * (entryInfNorm Dstar / lamr)) * γ ^ k := by ring
        _ ≤ 4 * (4 * (α * μ * r * κ)) * γ ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDstar_div_lamr (by norm_num))
              hγk_nn
        _ = 16 * (α * μ * r * κ) * γ ^ k := by ring
    have hGR' : Matrix.spectralNorm (Gk1 - Rk1) ≤
        448 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * γ ^ k := by
      rw [hrpow3] at hGR
      rw [hrpow5]
      exact (hGR.trans (mul_le_mul_of_nonneg_left hEk_div_lamr (by positivity))).trans_eq
        (by ring)
    have hXstar_row : (Ustar * Sstar_d).maxRowEuclideanNorm ≤
        Real.sqrt (μ * r / n) * Real.sqrt lam1 :=
      (maxRowEuclideanNorm_mul_le _ _).trans
        (mul_le_mul hinc_u hSstar_norm (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _))
    calc T4.maxRowEuclideanNorm
        ≤ (Ustar * Sstar_d).maxRowEuclideanNorm * Matrix.spectralNorm (Gk1 - Rk1) :=
          maxRowEuclideanNorm_mul_le _ _
      _ ≤ (Real.sqrt (μ * r / n) * Real.sqrt lam1) *
            (448 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * γ ^ k) :=
          mul_le_mul hXstar_row hGR' (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = 448 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * W := by dsimp only [W]; ring
  rw [hsplit]
  have htri : (T1 + T2 + T3 + T4).maxRowEuclideanNorm ≤
      T1.maxRowEuclideanNorm + T2.maxRowEuclideanNorm +
        T3.maxRowEuclideanNorm + T4.maxRowEuclideanNorm := by
    linarith [maxRowEuclideanNorm_add_le (T1 + T2 + T3) T4,
      maxRowEuclideanNorm_add_le (T1 + T2) T3,
      maxRowEuclideanNorm_add_le T1 T2]
  dsimp only [W] at hI1 hI2 hI3 hI4
  linarith

/-- Uniform row-wise Euclidean point-location linear convergence of RMDS-AAP: under the standing
assumptions of the main convergence guarantee, for every $k \ge 0$, any orthonormal rank-$r$
eigendecomposition $L^{k+1} = U^{k+1} \Lambda^{k+1} (U^{k+1})^T$, and any compact singular value
decomposition of $(X^\star)^T X^{k+1}$ with orthogonal polar factor
$R^{k+1} = Y^{k+1} (Z^{k+1})^T$,
$$\|X^{k+1} - X^\star R^{k+1}\|_{2,\infty} \le
  \sqrt{\frac{\mu r \kappa \lambda_1^\star}{n}}\,\gamma^{k+1}.$$ -/
theorem rmds_aap_point_recovery {n r : ℕ} (hr : 1 ≤ r)
    {D Lstar Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar) (hD : D = opA Lstar + Sstar)
    (hξ_lo : entryInfNorm (opA Lstar) ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm (opA Lstar))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ < 1)
    (hα : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2)))
    (k : ℕ) {Uk1 : Matrix (Fin n) (Fin r) ℝ} {lamk1 : Fin r → ℝ}
    (hUk1 : Uk1.IsOrthonormalCols) (hantik1 : Antitone lamk1) (hposk1 : ∀ j, 0 < lamk1 j)
    (hLk1 : rmdsL D r ξ0 γ (k + 1) = Uk1 * Matrix.diagonal lamk1 * Uk1ᵀ)
    {svdX : Matrix.CompactSVD r r r}
    (hsvdX : svdX.IsCompactSVD
      ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
        (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j))))) :
    (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)) -
        (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) *
          (svdX.U * svdX.Vᵀ)).maxRowEuclideanNorm ≤
      Real.sqrt
        (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) * lamstar ⟨0, hr⟩ / n) *
        γ ^ (k + 1) := by
  have hraw := rmds_aap_point_recovery_raw hr hUstar hanti hpos hLstar h1 hinc hSstar hD
    hξ_lo hξ_hi hγ_lo hγ_hi hα k hUk1 hantik1 hposk1 hLk1 hsvdX
  obtain ⟨hn2, hμ1, _, _⟩ :=
    params_pos_of_assumptions hr hUstar hpos hLstar h1 hinc hSstar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hγ_pos : 0 < γ := by linarith
  set lam1 : ℝ := lamstar ⟨0, hr⟩
  set lamr : ℝ := lamstar ⟨r - 1, by omega⟩
  set κ : ℝ := lam1 / lamr
  have hlam1_pos : 0 < lam1 := hpos ⟨0, hr⟩
  have hlamr_pos : 0 < lamr := hpos ⟨r - 1, by omega⟩
  have hκ_pos : 0 < κ := div_pos hlam1_pos hlamr_pos
  have hden_pos : 0 < μ * r * κ ^ 2 := by positivity
  have hα_prod : α * μ * r * κ ^ 2 ≤ (1 / 1624 : ℝ) * γ :=
    (by ring : α * μ * r * κ ^ 2 = α * (μ * r * κ ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_right hα hden_pos.le).trans_eq (by field_simp [hden_pos.ne']))
  have h1004_le : 1004 * (α * μ * r * κ ^ 2) ≤ γ := by linarith
  have hrpow5 : κ ^ ((5 : ℝ) / 2) = κ ^ 2 * Real.sqrt κ :=
    rpow_five_div_two_eq_sq_mul_sqrt hκ_pos
  have hsqrt_prod :
      Real.sqrt κ * Real.sqrt (μ * r / n) * Real.sqrt lam1 =
        Real.sqrt (μ * r * κ * lam1 / n) := by
    rw [← Real.sqrt_mul hκ_pos.le (μ * r / n),
      ← Real.sqrt_mul (by positivity : 0 ≤ κ * (μ * r / n)) lam1]
    congr 1
    ring
  refine hraw.trans ?_
  calc 1004 * (α * μ * r * κ ^ ((5 : ℝ) / 2)) * Real.sqrt (μ * r / n) * Real.sqrt lam1 * γ ^ k
      = (1004 * (α * μ * r * κ ^ 2)) *
          ((Real.sqrt κ * Real.sqrt (μ * r / n) * Real.sqrt lam1) * γ ^ k) := by
        rw [hrpow5]; ring
    _ ≤ γ * ((Real.sqrt κ * Real.sqrt (μ * r / n) * Real.sqrt lam1) * γ ^ k) :=
        mul_le_mul_of_nonneg_right h1004_le (by positivity)
    _ = Real.sqrt (μ * r * κ * lam1 / n) * γ ^ (k + 1) := by
        rw [hsqrt_prod, pow_succ]; ring

/-- Unconditional existence of the positive rank-$r$ spectral factorization of $L^{k+1}$ and the
compact singular value decomposition of $(X^\star)^T X^{k+1}$ achieving the uniform Euclidean
point-recovery bound at every iterate $k \ge 0$. -/
theorem exists_rmds_point_estimate_and_svd {n r : ℕ} (hr : 1 ≤ r)
    {D Lstar Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (h1 : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar) (hD : D = opA Lstar + Sstar)
    (hξ_lo : entryInfNorm (opA Lstar) ≤ ξ0) (hξ_hi : ξ0 ≤ 3 * entryInfNorm (opA Lstar))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ < 1)
    (hα : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2)))
    (k : ℕ) :
    ∃ (Uk1 : Matrix (Fin n) (Fin r) ℝ) (lamk1 : Fin r → ℝ) (svdX : Matrix.CompactSVD r r r),
      Uk1.IsOrthonormalCols ∧ Antitone lamk1 ∧ (∀ j, 0 < lamk1 j) ∧
      rmdsL D r ξ0 γ (k + 1) = Uk1 * Matrix.diagonal lamk1 * Uk1ᵀ ∧
      svdX.IsCompactSVD
        ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
          (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)))) ∧
      (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)) -
          (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) *
            (svdX.U * svdX.Vᵀ)).maxRowEuclideanNorm ≤
        Real.sqrt
          (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) * lamstar ⟨0, hr⟩ / n) *
          γ ^ (k + 1) := by
  obtain ⟨_, _, _, ⟨Uk1, lamk1, hUk1, hantik1, hposk1, hLk1⟩, _, _, _⟩ :=
    rmds_iteration_invariant hr hUstar hanti hpos hLstar h1 hinc hSstar hD hξ_lo hξ_hi
      hγ_lo hγ_hi.le hα k
  obtain ⟨svdX, hsvdX⟩ := exists_isCompactSVD_square
    ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
      (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j))))
  refine ⟨Uk1, lamk1, svdX, hUk1, hantik1, hposk1, hLk1, hsvdX, ?_⟩
  exact rmds_aap_point_recovery hr hUstar hanti hpos hLstar h1 hinc hSstar hD
    hξ_lo hξ_hi hγ_lo hγ_hi hα k hUk1 hantik1 hposk1 hLk1 hsvdX

end PointRecoveryBounds

/-! ### Centered Point-Cloud Recovery via Orthogonal Procrustes Alignment -/

section CenteredProcrustesRecovery

/-- Centered point-cloud linear convergence under optimal Orthogonal Procrustes alignment: for a
configuration $X \in \mathbb{R}^{n \times r}$ satisfying the point-cloud convergence hypotheses,
there exists an orthogonal factor $Q^\star \in \mathcal{O}(r)$ with $X_c = X^\star Q^\star$ such
that at every iterate $k \ge 0$, the alignment matrix $Q_{\mathrm{align}} = (Q^\star)^T R^{k+1}$
is orthogonal, satisfies $X^{k+1} - X^\star R^{k+1} = X^{k+1} - X_c Q_{\mathrm{align}}$, minimizes
the Frobenius alignment error $\|X^{k+1} - X_c G\|_{\mathrm{F}}$ over $\mathcal{O}(r)$, and
contracts uniformly across all rows at rate $\gamma^{k+1}$. -/
theorem rmds_aap_point_recovery_centered {n r : ℕ} (hr : 1 ≤ r) (X : Matrix (Fin n) (Fin r) ℝ)
    {D Sstar : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ} {μ α ξ0 γ : ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti : Antitone lamstar) (hpos : ∀ j, 0 < lamstar j)
    (hgram : centeredMatrix X * (centeredMatrix X)ᵀ =
      Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hinc : IsIncoherent Ustar μ) (hSstar : IsAlphaSparse α Sstar)
    (hD : D = edmFromPoints X + Sstar)
    (hξ_lo : entryInfNorm (edmFromPoints X) ≤ ξ0)
    (hξ_hi : ξ0 ≤ 3 * entryInfNorm (edmFromPoints X))
    (hγ_lo : (1 / 3 : ℝ) ≤ γ) (hγ_hi : γ < 1)
    (hα : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ 2))) :
    ∃ Qstar : Matrix (Fin r) (Fin r) ℝ,
      Qstarᵀ * Qstar = 1 ∧
      centeredMatrix X =
        (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) * Qstar ∧
      ∀ (k : ℕ) (Uk1 : Matrix (Fin n) (Fin r) ℝ) (lamk1 : Fin r → ℝ),
        Uk1.IsOrthonormalCols → Antitone lamk1 → (∀ j, 0 < lamk1 j) →
        rmdsL D r ξ0 γ (k + 1) = Uk1 * Matrix.diagonal lamk1 * Uk1ᵀ →
        ∀ (svdX : Matrix.CompactSVD r r r),
          svdX.IsCompactSVD
            ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
              (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)))) →
          let Xk1 := Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j))
          let Rk1 := svdX.U * svdX.Vᵀ
          let Qalign := Qstarᵀ * Rk1
          Qalignᵀ * Qalign = 1 ∧
          Xk1 - (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) * Rk1 =
            Xk1 - centeredMatrix X * Qalign ∧
          (open scoped Matrix.Norms.Frobenius in
            ∀ G : Matrix (Fin r) (Fin r) ℝ, Gᵀ * G = 1 →
              ‖Xk1 - centeredMatrix X * Qalign‖ ≤ ‖Xk1 - centeredMatrix X * G‖) ∧
          (Xk1 - centeredMatrix X * Qalign).maxRowEuclideanNorm ≤
            Real.sqrt
              (μ * r * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) * lamstar ⟨0, hr⟩ / n) *
              γ ^ (k + 1) := by
  obtain ⟨Qstar, hQorth, hXc⟩ := exists_orthogonal_centeredMatrix_eq hUstar hpos hgram
  refine ⟨Qstar, hQorth, hXc, ?_⟩
  intro k Uk1 lamk1 hUk1 hantik1 hposk1 hLk1 svdX hsvdX
  dsimp only
  obtain ⟨hQalign_orth, hXstarR, _, hFrob_min, _, _⟩ :=
    procrustes_alignment_optimal hQorth hXc svdX hsvdX
  have hsub_eq :
      Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)) -
          (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) * (svdX.U * svdX.Vᵀ) =
        Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)) -
          centeredMatrix X * (Qstarᵀ * (svdX.U * svdX.Vᵀ)) := by
    rw [hXstarR]
  refine ⟨hQalign_orth, hsub_eq, hFrob_min, ?_⟩
  rw [← hsub_eq]
  have hn1 : 1 ≤ n := hr.trans (le_of_isOrthonormalCols hUstar)
  have h1 := centered_gram_mulVec_ones hn1 X
  rw [edmFromPoints_eq_opA_centered X] at hD hξ_lo hξ_hi
  exact rmds_aap_point_recovery hr hUstar hanti hpos hgram h1 hinc hSstar hD
    hξ_lo hξ_hi hγ_lo hγ_hi hα k hUk1 hantik1 hposk1 hLk1 hsvdX

end CenteredProcrustesRecovery

/-! ### Centered Counterexample and Intended-Domain Non-Vacuity Witness -/

section CounterexampleAndWitness

private noncomputable def b4Frame : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 1 / 2
    | 1, 1 => -1 / 2
    | 2, 0 => -1 / 2
    | 2, 1 => 1 / 2
    | 3, 0 => -1 / 2
    | 3, 1 => -1 / 2
    | _, _ => 0

private lemma b4Frame_isOrthonormalCols : b4Frame.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [b4Frame, Matrix.mul_apply, Function.swap, Fin.sum_univ_four] <;> norm_num

private lemma ones_vecMul_b4Frame : (fun _ : Fin 4 ↦ (1 : ℝ)) ᵥ* b4Frame = 0 := by
  ext j
  fin_cases j <;>
    simp [b4Frame, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> norm_num

private lemma b4Frame_transpose_mulVec_ones : b4Frameᵀ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
  rw [Matrix.mulVec_transpose]
  exact ones_vecMul_b4Frame

/-- Centered $4 \times 4$ rank-$1$ counterexample showing that $\mathcal{H}_1^+$ is not
$1$-Lipschitz around $L^\star$ in spectral norm even when $L^\star \mathbf{1} = 0$,
$E \mathbf{1} = 0$, and $U^\star$ is $1$-incoherent: with $\lambda_1^\star = 25$ and
$\|E\|_2 \le 12 < \frac{1}{2}\lambda_1^\star$, one has
$\|\mathcal{H}_1^+(L^\star - E) - L^\star\|_2 \ge 15 > \|E\|_2$. -/
theorem psdRankTrunc_sub_gt_perturbation_centered_counterexample :
    ∃ (Lstar E : Matrix (Fin 4) (Fin 4) ℝ)
      (Ustar : Matrix (Fin 4) (Fin 1) ℝ) (lamstar : Fin 1 → ℝ),
      Ustar.IsOrthonormalCols ∧ Antitone lamstar ∧ (∀ j, 0 < lamstar j) ∧
      Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧
      Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧ IsIncoherent Ustar 1 ∧
      E.IsSymm ∧ E *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
      Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨0, by decide⟩ ∧
      Matrix.spectralNorm E < Matrix.spectralNorm (psdRankTrunc 1 (Lstar - E) - Lstar) := by
  let Q2 : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, -3 / 5; 3 / 5, 4 / 5]
  let P : Matrix (Fin 4) (Fin 2) ℝ := b4Frame * Q2
  let Ustar2 : Matrix (Fin 2) (Fin 1) ℝ := !![4 / 5; -3 / 5]
  let lamstar : Fin 1 → ℝ := ![25]
  let Lstar2 : Matrix (Fin 2) (Fin 2) ℝ := Ustar2 * Matrix.diagonal lamstar * Ustar2ᵀ
  let E2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -12; -12, 0]
  let Ustar : Matrix (Fin 4) (Fin 1) ℝ := P * Ustar2
  let Lstar : Matrix (Fin 4) (Fin 4) ℝ := P * Lstar2 * Pᵀ
  let E : Matrix (Fin 4) (Fin 4) ℝ := P * E2 * Pᵀ
  have hQ2_orth : Q2.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hP_orth : P.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc (b4Frame * Q2)ᵀ * (b4Frame * Q2)
        = Q2ᵀ * (b4Frameᵀ * b4Frame) * Q2 := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Q2ᵀ * Q2 := by
          rw [Matrix.isOrthonormalCols_iff.mp b4Frame_isOrthonormalCols, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hQ2_orth
  have hPt_ones : Pᵀ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
    dsimp only [P]
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, b4Frame_transpose_mulVec_ones,
      Matrix.mulVec_zero]
  have hUstar2_orth : Ustar2.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Ustar2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hUstar_orth : Ustar.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc (P * Ustar2)ᵀ * (P * Ustar2)
        = Ustar2ᵀ * (Pᵀ * P) * Ustar2 := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Ustar2ᵀ * Ustar2 := by rw [Matrix.isOrthonormalCols_iff.mp hP_orth, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hUstar2_orth
  have hUstar_mat : Ustar = !![1 / 2; 1 / 2; -1 / 2; -1 / 2] := by
    let e0 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    have hQU : Q2 * Ustar2 = e0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q2, Ustar2, e0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    calc Ustar = b4Frame * (Q2 * Ustar2) := Matrix.mul_assoc _ _ _
      _ = b4Frame * e0 := by rw [hQU]
      _ = !![1 / 2; 1 / 2; -1 / 2; -1 / 2] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [b4Frame, e0, Matrix.mul_apply, Fin.sum_univ_two]
  have hanti : Antitone lamstar := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  have hpos : ∀ j, 0 < lamstar j := fun j ↦ by fin_cases j; simp [lamstar]
  have hLstar_eq : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ := by
    dsimp only [Lstar, Lstar2, Ustar]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hLstar_ones : Lstar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    dsimp only [Lstar]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPt_ones, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hinc : IsIncoherent Ustar 1 := by
    rw [isIncoherent_def, hUstar_mat]
    have hsqrt : Real.sqrt ((1 : ℝ) * (1 : ℕ) / (4 : ℕ)) = 1 / 2 := by
      rw [show ((1 : ℝ) * (1 : ℕ) / (4 : ℕ)) = (1 / 2 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    refine (Matrix.maxRowEuclideanNorm_le_iff _ (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> simp
  have hE2_symm : E2.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2]
  have hE_symm : E.IsSymm := by
    change (P * E2 * Pᵀ)ᵀ = P * E2 * Pᵀ
    have h1 : (P * E2 * Pᵀ)ᵀ = (Pᵀ)ᵀ * (P * E2)ᵀ := Matrix.transpose_mul (P * E2) Pᵀ
    rw [h1, Matrix.transpose_transpose P, Matrix.transpose_mul P E2, hE2_symm.eq]
    dsimp only [P]
    simp only [Matrix.mul_assoc]
  have hE_ones : E *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    dsimp only [E]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPt_ones, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hE2_norm : Matrix.spectralNorm E2 ≤ 12 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : (E2.toEuclideanLin x).ofLp 0 = -12 * x.ofLp 1 := by
      change (E2 *ᵥ x.ofLp) 0 = -12 * x.ofLp 1
      simp [E2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (E2.toEuclideanLin x).ofLp 1 = -12 * x.ofLp 0 := by
      change (E2 *ᵥ x.ofLp) 1 = -12 * x.ofLp 0
      simp [E2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]; linarith
  have hE_norm : Matrix.spectralNorm E ≤ 12 := by
    have heq : Matrix.spectralNorm E = Matrix.spectralNorm E2 := by
      dsimp only [E]
      rw [Matrix.mul_assoc, hP_orth.spectralNorm_mul_left,
        hP_orth.spectralNorm_mul_transpose_right]
    exact heq.trans_le hE2_norm
  have hE_half : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨0, by decide⟩ := by
    have hval : lamstar ⟨0, by decide⟩ = 25 := rfl
    linarith
  have hLstar2_mat : Lstar2 = !![16, -12; -12, 9] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Lstar2, Ustar2, lamstar, Matrix.vecMul, dotProduct] <;> norm_num
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := Lstar2 - E2
  have hM2_diag : M2 = Matrix.diagonal ![16, 9] := by
    dsimp only [M2]; rw [hLstar2_mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2]
  have hM2_symm : M2.IsSymm := by
    rw [hM2_diag]; exact Matrix.isSymm_diagonal _
  have hM2_eig : ∀ j : Fin 2, topEigVals 2 le_rfl hM2_symm j = (![16, 9] : Fin 2 → ℝ) j := by
    have h1_orth : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_one, Matrix.mul_one]
    have h16_anti : Antitone (![16, 9] : Fin 2 → ℝ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢; norm_num
    have h16_pos : ∀ j : Fin 2, 0 < (![16, 9] : Fin 2 → ℝ) j := fun j ↦ by
      fin_cases j <;> simp
    have hM2_fac : M2 = 1 * Matrix.diagonal ![16, 9] * 1ᵀ := by
      rw [hM2_diag, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact topEigVals_of_eq_mul_diagonal le_rfl hM2_symm h1_orth h16_anti h16_pos hM2_fac
  have htrunc_conj : psdRankTrunc 1 (Lstar - E) = P * psdRankTrunc 1 M2 * Pᵀ := by
    have hsub_P : Lstar - E = P * M2 * Pᵀ := by
      dsimp only [Lstar, E, M2]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub_P]
    refine psdRankTrunc_conj_isOrthonormalCols_of_pos_gap 1 (by decide) hP_orth hM2_symm ?_ ?_
    · intro j; fin_cases j
      have h0 := hM2_eig 0
      rw [topEigVals_def] at h0 ⊢
      simpa using (show (0 : ℝ) < 16 by norm_num).trans_eq h0.symm
    · intro i j hi hj
      have hi0 : i = 0 := Fin.ext (by omega)
      have hj1 : j = 1 := Fin.ext (by omega)
      subst hi0 hj1
      have h0 := hM2_eig 0
      have h1 := hM2_eig 1
      rw [topEigVals_def, show Fin.castLE (le_rfl : 2 ≤ 2) 0 = 0 from Fin.ext rfl] at h0
      rw [topEigVals_def, show Fin.castLE (le_rfl : 2 ≤ 2) 1 = 1 from Fin.ext rfl] at h1
      rw [h1, h0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hM2_trunc : psdRankTrunc 1 M2 = !![16, 0; 0, 0] := by
    have hnegE2_half : Matrix.spectralNorm (-E2) ≤ (1 / 2 : ℝ) * lamstar ⟨1 - 1, by omega⟩ := by
      rw [Matrix.spectralNorm_neg]; change Matrix.spectralNorm E2 ≤ (1 / 2 : ℝ) * 25; linarith
    have hM2_add : M2 = Lstar2 + (-E2) := sub_eq_add_neg Lstar2 E2
    obtain ⟨U2, lam2, hU2, hanti2, hpos2, hLU2⟩ :=
      exists_decomp_of_psdRankTrunc (by decide : 1 ≤ 1) hUstar2_orth hanti hpos rfl
        hE2_symm.neg hnegE2_half (by rw [← hM2_add])
    obtain ⟨_, hZ_mul, _, hlam2_ge, _⟩ :=
      lam_eq_topEigVals_and_add_mul (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) hUstar2_orth
        hanti hpos rfl hE2_symm.neg hnegE2_half (by rw [← hM2_add]) hU2 hanti2 hpos2 hLU2
    rw [← hM2_add, hM2_diag] at hZ_mul
    have hlam0_gt : 9 < lam2 0 := by
      have hge : (1 / 2 : ℝ) * 25 ≤ lam2 0 := by simpa [lamstar] using hlam2_ge 0
      linarith
    have hU10 : U2 1 0 = 0 := by
      have hrow1 := congrFun (congrFun hZ_mul 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.diagonal_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, zero_add] at hrow1
      change (9 : ℝ) * U2 1 0 = U2 1 0 * lam2 0 at hrow1
      nlinarith
    have hU00_sq : U2 0 0 * U2 0 0 = 1 := by
      have horth := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU2) 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hU10, mul_zero,
        add_zero, Matrix.one_apply_eq] using horth
    have hlam0_eq : lam2 0 = 16 := by
      have hrow0 := congrFun (congrFun hZ_mul 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.diagonal_apply, Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, add_zero] at hrow0
      change (16 : ℝ) * U2 0 0 = U2 0 0 * lam2 0 at hrow0
      have hne : U2 0 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hU00_sq; norm_num at hU00_sq
      exact mul_left_cancel₀ hne (by linarith)
    have h00 : (U2 * Matrix.diagonal lam2 * U2ᵀ) 0 0 = 16 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
        Fin.sum_univ_one, hlam0_eq]
      nlinarith [hU00_sq]
    rw [hLU2]
    ext i j; fin_cases i <;> fin_cases j
    · exact h00
    · simp [Matrix.mul_apply, hU10]
    · simp [Matrix.mul_apply, hU10]
    · simp [Matrix.mul_apply, hU10]
  have hdiff2_mat : psdRankTrunc 1 M2 - Lstar2 = !![0, 12; 12, -9] := by
    rw [hM2_trunc, hLstar2_mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he1_sq : ‖e1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1, Fin.sum_univ_two]
  have he1_norm : ‖e1‖ = 1 := by nlinarith [norm_nonneg e1]
  have hact_sq : ‖(psdRankTrunc 1 M2 - Lstar2).toEuclideanLin e1‖ ^ 2 = 225 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hv0 : ((psdRankTrunc 1 M2 - Lstar2).toEuclideanLin e1).ofLp 0 = 12 := by
      change ((psdRankTrunc 1 M2 - Lstar2) *ᵥ e1.ofLp) 0 = 12
      rw [hdiff2_mat]; simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : ((psdRankTrunc 1 M2 - Lstar2).toEuclideanLin e1).ofLp 1 = -9 := by
      change ((psdRankTrunc 1 M2 - Lstar2) *ᵥ e1.ofLp) 1 = -9
      rw [hdiff2_mat]; simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hv0, hv1, Real.norm_eq_abs, sq_abs]; norm_num
  have hge15_2 : (15 : ℝ) ≤ Matrix.spectralNorm (psdRankTrunc 1 M2 - Lstar2) := by
    have hact : (15 : ℝ) ≤ ‖(psdRankTrunc 1 M2 - Lstar2).toEuclideanLin e1‖ := by
      nlinarith [norm_nonneg ((psdRankTrunc 1 M2 - Lstar2).toEuclideanLin e1)]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (psdRankTrunc 1 M2 - Lstar2) e1
    rw [he1_norm, mul_one] at hle
    exact hact.trans hle
  have hge15 : (15 : ℝ) ≤ Matrix.spectralNorm (psdRankTrunc 1 (Lstar - E) - Lstar) := by
    have hnorm_eq : Matrix.spectralNorm (psdRankTrunc 1 (Lstar - E) - Lstar) =
        Matrix.spectralNorm (psdRankTrunc 1 M2 - Lstar2) := by
      rw [htrunc_conj]
      dsimp only [Lstar]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_assoc,
        hP_orth.spectralNorm_mul_left, hP_orth.spectralNorm_mul_transpose_right]
    exact hge15_2.trans_eq hnorm_eq.symm
  exact ⟨Lstar, E, Ustar, lamstar, hUstar_orth, hanti, hpos, hLstar_eq, hLstar_ones, hinc,
    hE_symm, hE_ones, hE_half, by linarith⟩

/-- Concrete intended-domain witness of $n = 40000$ centered points in $\mathbb{R}^2$ ($r = 2$)
with non-unit condition number $\kappa = 9/4 > 1$, optimal incoherence $\mu = 1$, and nonzero
symmetric sparse outlier corruption $S^\star \ne 0$ ($\alpha = 1/40000 > 0$), simultaneously
satisfying all hypotheses and conclusions of `rmds_aap_linear_convergence_points` and
`rmds_aap_point_recovery_centered`. -/
theorem rmds_aap_intended_domain_witness :
    ∃ (X : Matrix (Fin 40000) (Fin 2) ℝ)
      (D Sstar : Matrix (Fin 40000) (Fin 40000) ℝ)
      (Ustar : Matrix (Fin 40000) (Fin 2) ℝ)
      (lamstar : Fin 2 → ℝ) (μ α ξ0 γ : ℝ),
      Sstar ≠ 0 ∧ 0 < α ∧
      1 < lamstar ⟨0, by decide⟩ / lamstar ⟨1, by decide⟩ ∧
      centeredMatrix X = X ∧
      Ustar.IsOrthonormalCols ∧ Antitone lamstar ∧ (∀ j, 0 < lamstar j) ∧
      centeredMatrix X * (centeredMatrix X)ᵀ = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧
      IsIncoherent Ustar μ ∧ IsAlphaSparse α Sstar ∧
      D = edmFromPoints X + Sstar ∧
      entryInfNorm (edmFromPoints X) ≤ ξ0 ∧ ξ0 ≤ 3 * entryInfNorm (edmFromPoints X) ∧
      (1 / 3 : ℝ) ≤ γ ∧ γ < 1 ∧
      α ≤ (1 / 1624 : ℝ) *
        (γ / (μ * (2 : ℕ) * (lamstar ⟨0, by decide⟩ / lamstar ⟨1, by decide⟩) ^ 2)) ∧
      (∀ k : ℕ,
        matSupport (rmdsS D 2 ξ0 γ k) ⊆ matSupport Sstar ∧
        entryInfNorm (rmdsS D 2 ξ0 γ k - Sstar) ≤
          (4 * entryInfNorm (edmFromPoints X)) * γ ^ k ∧
        entryInfNorm (rmdsL D 2 ξ0 γ (k + 1) - centeredMatrix X * (centeredMatrix X)ᵀ) ≤
          (entryInfNorm (edmFromPoints X) / 4) * γ ^ (k + 1)) ∧
      (∃ Qstar : Matrix (Fin 2) (Fin 2) ℝ,
        Qstarᵀ * Qstar = 1 ∧
        centeredMatrix X =
          (Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) * Qstar ∧
        ∀ k : ℕ, ∃ (Uk1 : Matrix (Fin 40000) (Fin 2) ℝ) (lamk1 : Fin 2 → ℝ)
          (svdX : Matrix.CompactSVD 2 2 2),
          Uk1.IsOrthonormalCols ∧ Antitone lamk1 ∧ (∀ j, 0 < lamk1 j) ∧
          rmdsL D 2 ξ0 γ (k + 1) = Uk1 * Matrix.diagonal lamk1 * Uk1ᵀ ∧
          svdX.IsCompactSVD
            ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
              (Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j)))) ∧
          let Xk1 := Uk1 * Matrix.diagonal (fun j ↦ Real.sqrt (lamk1 j))
          let Qalign := Qstarᵀ * (svdX.U * svdX.Vᵀ)
          Qalignᵀ * Qalign = 1 ∧
          (open scoped Matrix.Norms.Frobenius in
            ∀ G : Matrix (Fin 2) (Fin 2) ℝ, Gᵀ * G = 1 →
              ‖Xk1 - centeredMatrix X * Qalign‖ ≤ ‖Xk1 - centeredMatrix X * G‖) ∧
          (Xk1 - centeredMatrix X * Qalign).maxRowEuclideanNorm ≤
            Real.sqrt
              (μ * (2 : ℕ) * (lamstar ⟨0, by decide⟩ / lamstar ⟨1, by decide⟩) *
                lamstar ⟨0, by decide⟩ / (40000 : ℕ)) * γ ^ (k + 1)) := by
  let e : Fin 4 × Fin 10000 ≃ Fin 40000 := finProdFinEquiv
  let Ustar : Matrix (Fin 40000) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ b4Frame (e.symm i).1 j / 100
  let lamstar : Fin 2 → ℝ := ![9 / 4, 1]
  let svec : Fin 2 → ℝ := ![3 / 2, 1]
  let X : Matrix (Fin 40000) (Fin 2) ℝ := Ustar * Matrix.diagonal svec
  let i0 : Fin 40000 := ⟨0, by omega⟩
  let i1 : Fin 40000 := ⟨1, by omega⟩
  let Sstar : Matrix (Fin 40000) (Fin 40000) ℝ :=
    Matrix.of fun i j ↦ if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then 100 else 0
  let μ : ℝ := 1
  let α : ℝ := 1 / 40000
  let ξ0 : ℝ := 2 * entryInfNorm (edmFromPoints X)
  let γ : ℝ := 3 / 4
  let D : Matrix (Fin 40000) (Fin 40000) ℝ := edmFromPoints X + Sstar
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  have hSstar_ne : Sstar ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 i0) i1
    simp [Sstar] at h01
  have hα_pos : 0 < α := by dsimp only [α]; norm_num
  have hκ_gt : 1 < lamstar ⟨0, by decide⟩ / lamstar ⟨1, by decide⟩ := by
    simp [lamstar]; norm_num
  have hUstar_orth : Ustar.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j1 j2
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← e.sum_comp]
    simp only [Ustar, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 4,
        (∑ _b : Fin 10000, (b4Frame a j1 / 100) * (b4Frame a j2 / 100)) =
          b4Frame a j1 * b4Frame a j2 := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    simp_rw [hinner]
    have hb4 := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp b4Frame_isOrthonormalCols)
      j1) j2
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hb4
  have hUstar_ones : (fun _ : Fin 40000 ↦ (1 : ℝ)) ᵥ* Ustar = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply]
    rw [← e.sum_comp]
    simp only [Ustar, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 4, (∑ _b : Fin 10000, b4Frame a j / 100) = 100 * b4Frame a j := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hb4 := congrFun ones_vecMul_b4Frame j
    simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at hb4
    rw [hb4, mul_zero]
  have hXc_eq : centeredMatrix X = X := by
    rw [centeredMatrix_def]
    dsimp only [X]
    rw [← Matrix.mul_assoc, centeringMatrix_mul_of_ones_vecMul (by omega) hUstar_ones]
  have hanti : Antitone lamstar := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [lamstar] at hab ⊢; norm_num
  have hpos : ∀ j, 0 < lamstar j := fun j ↦ by fin_cases j <;> simp [lamstar]
  have hgram :
      centeredMatrix X * (centeredMatrix X)ᵀ = Ustar * Matrix.diagonal lamstar * Ustarᵀ := by
    rw [hXc_eq]
    dsimp only [X]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc Ustar]
    rw [← Matrix.mul_assoc (Matrix.diagonal svec) (Matrix.diagonal svec) Ustarᵀ,
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    have hdiag : (fun j : Fin 2 ↦ svec j * svec j) = lamstar := by
      funext j; fin_cases j <;> simp [svec, lamstar]; norm_num
    rw [hdiag]
  have hinc : IsIncoherent Ustar μ := by
    rw [isIncoherent_def]
    refine (Matrix.maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    refine Real.sqrt_le_sqrt ?_
    simp only [Ustar, Matrix.of_apply, μ, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    generalize (e.symm i).1 = a
    fin_cases a <;> simp [b4Frame] <;> norm_num
  have hSstar_symm : Sstar.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Sstar, Matrix.of_apply]
    by_cases h : (j = i0 ∧ i = i1) ∨ (j = i1 ∧ i = i0)
    · have h' : (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) := by tauto
      simp [h, h']
    · have h' : ¬ ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) := by tauto
      simp [h, h']
  have hSstar_sparse : IsAlphaSparse α Sstar := by
    rw [isAlphaSparse_def]
    refine ⟨hSstar_symm, fun i ↦ ?_⟩
    have hαn : α * (40000 : ℕ) = 1 := by dsimp only [α]; norm_num
    rw [hαn]
    have hcard : (Finset.univ.filter fun j : Fin 40000 ↦ Sstar i j ≠ 0).card ≤ 1 := by
      by_cases hi0 : i = i0
      · subst hi0
        refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq (Finset.card_singleton i1)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sstar, Matrix.of_apply,
          ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
        rcases hj.1 with ⟨_, rfl⟩ | ⟨h10, _⟩
        · exact Finset.mem_singleton_self i1
        · exact absurd h10 hi01
      · by_cases hi1 : i = i1
        · subst hi1
          refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq (Finset.card_singleton i0)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sstar, Matrix.of_apply,
            ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
          rcases hj.1 with ⟨h01, _⟩ | ⟨_, rfl⟩
          · exact absurd h01 hi01.symm
          · exact Finset.mem_singleton_self i0
        · have hempty : (Finset.univ.filter fun j : Fin 40000 ↦ Sstar i j ≠ 0) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j _
            simp [Sstar, hi0, hi1]
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le 1
    exact_mod_cast hcard
  have hξ_lo : entryInfNorm (edmFromPoints X) ≤ ξ0 := by
    dsimp only [ξ0]; linarith [entryInfNorm_nonneg (edmFromPoints X)]
  have hξ_hi : ξ0 ≤ 3 * entryInfNorm (edmFromPoints X) := by
    dsimp only [ξ0]; linarith [entryInfNorm_nonneg (edmFromPoints X)]
  have hγ_lo : (1 / 3 : ℝ) ≤ γ := by dsimp only [γ]; norm_num
  have hγ_hi : γ < 1 := by dsimp only [γ]; norm_num
  have hα_le : α ≤ (1 / 1624 : ℝ) *
      (γ / (μ * (2 : ℕ) * (lamstar ⟨0, by decide⟩ / lamstar ⟨1, by decide⟩) ^ 2)) := by
    simp only [α, γ, μ, lamstar]
    norm_num
  have hconv : ∀ k : ℕ,
      matSupport (rmdsS D 2 ξ0 γ k) ⊆ matSupport Sstar ∧
      entryInfNorm (rmdsS D 2 ξ0 γ k - Sstar) ≤
        (4 * entryInfNorm (edmFromPoints X)) * γ ^ k ∧
      entryInfNorm (rmdsL D 2 ξ0 γ (k + 1) - centeredMatrix X * (centeredMatrix X)ᵀ) ≤
        (entryInfNorm (edmFromPoints X) / 4) * γ ^ (k + 1) :=
    rmds_aap_linear_convergence_points (by decide : 1 ≤ 2) X hUstar_orth hanti hpos hgram
      hinc hSstar_sparse rfl hξ_lo hξ_hi hγ_lo hγ_hi hα_le
  obtain ⟨Qstar, hQorth, hXc_Q, hrec_all⟩ :=
    rmds_aap_point_recovery_centered (by decide : 1 ≤ 2) X hUstar_orth hanti hpos hgram
      hinc hSstar_sparse rfl hξ_lo hξ_hi hγ_lo hγ_hi hα_le
  have h1_gram : (centeredMatrix X * (centeredMatrix X)ᵀ) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    centered_gram_mulVec_ones (by omega) X
  have hD_opA : D = opA (centeredMatrix X * (centeredMatrix X)ᵀ) + Sstar := by
    dsimp only [D]; rw [edmFromPoints_eq_opA_centered X]
  have hξ_lo_opA : entryInfNorm (opA (centeredMatrix X * (centeredMatrix X)ᵀ)) ≤ ξ0 := by
    rwa [← edmFromPoints_eq_opA_centered X]
  have hξ_hi_opA : ξ0 ≤ 3 * entryInfNorm (opA (centeredMatrix X * (centeredMatrix X)ᵀ)) := by
    rwa [← edmFromPoints_eq_opA_centered X]
  refine ⟨X, D, Sstar, Ustar, lamstar, μ, α, ξ0, γ,
    hSstar_ne, hα_pos, hκ_gt, hXc_eq, hUstar_orth, hanti, hpos, hgram, hinc, hSstar_sparse,
    rfl, hξ_lo, hξ_hi, hγ_lo, hγ_hi, hα_le, hconv, ⟨Qstar, hQorth, hXc_Q, fun k ↦ ?_⟩⟩
  obtain ⟨Uk1, lamk1, svdX, hUk1, hantik1, hposk1, hLk1, hsvdX, _⟩ :=
    exists_rmds_point_estimate_and_svd (by decide : 1 ≤ 2) hUstar_orth hanti hpos hgram
      h1_gram hinc hSstar_sparse hD_opA hξ_lo_opA hξ_hi_opA hγ_lo hγ_hi hα_le k
  obtain ⟨hQalign_orth, _, hFrob_min, hrow_le⟩ :=
    hrec_all k Uk1 lamk1 hUk1 hantik1 hposk1 hLk1 svdX hsvdX
  exact ⟨Uk1, lamk1, svdX, hUk1, hantik1, hposk1, hLk1, hsvdX,
    hQalign_orth, hFrob_min, hrow_le⟩

end CounterexampleAndWitness

end Papers.arxiv_2501_02208

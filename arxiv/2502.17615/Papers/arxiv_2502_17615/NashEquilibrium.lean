module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Wenyi Su, Anastasios
   Kyrillidis, "Provable Model-Parallel Distributed Principal Component Analysis with Parallel
   Deflation", arXiv:2502.17615 (v1), https://arxiv.org/abs/2502.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2502_17615.Algorithms
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Projectivization.UnitSphere
import TauCeti.Topology.Algebra.Projectivization

/-!
# Game-Theoretic Formulation and Strict Nash Equilibrium of Parallel Deflation

This module formalizes the game-theoretic properties of the parallel-deflation utility and its
connection to the EigenGame utility, proves the characterization and strictness up to sign of
Nash equilibria on the unit sphere and on real projective space `ℙ ℝ (EuclideanSpace ℝ (Fin d))`,
and establishes a concrete counterexample when $K < d$ and $\lambda_K^\star = \lambda_{K+1}^\star$
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_17615.deflationUtility_congr_lt`,
  `Papers.arxiv_2502_17615.eigenGameUtility_congr_lt`: dependence only on players `k' ≤ k`.
* `Papers.arxiv_2502_17615.deflationUtility_of_prev_pm_uStar`,
  `Papers.arxiv_2502_17615.deflationUtility_eq_eigenGameUtility_of_prev_pm_uStar`: spectral
  tail-sum expansion and coincidence with `eigenGameUtility` at exact predecessor eigenvectors.
* `Papers.arxiv_2502_17615.deflationUtility_update_le_lamStar_of_prev_pm_uStar`,
  `Papers.arxiv_2502_17615.deflationUtility_update_eq_lamStar_iff_of_prev_pm_uStar`,
  `Papers.arxiv_2502_17615.deflationUtility_update_lt_lamStar_of_prev_pm_uStar`: single-player
  variational upper bound, equality characterization, and strict optimality up to sign.
* `Papers.arxiv_2502_17615.isNashEquilibriumOn_deflationUtility_iff`,
  `Papers.arxiv_2502_17615.deflationUtility_strict_best_response_of_pm_uStar`,
  `Papers.arxiv_2502_17615.isNashEquilibriumOn_deflationUtility_full_iff`,
  `Papers.arxiv_2502_17615.deflationUtility_strict_best_response_full_of_pm_uStar`: Nash
  equilibrium characterization and strictness up to sign for general $K \le d$ and $K = d$.
* `Papers.arxiv_2502_17615.deflationUtilityProj`,
  `Papers.arxiv_2502_17615.deflationUtilityProj_mk`,
  `Papers.arxiv_2502_17615.uStarProj`,
  `Papers.arxiv_2502_17615.isNashEquilibrium_deflationUtilityProj_iff`,
  `Papers.arxiv_2502_17615.existsUnique_isNashEquilibrium_deflationUtilityProj`,
  `Papers.arxiv_2502_17615.deflationUtilityProj_strict_nash`: unique strict Nash equilibrium on
  real projective space `ℙ ℝ (EuclideanSpace ℝ (Fin d))`.
* `Papers.arxiv_2502_17615.not_unique_nash_deflationUtility_of_zero_gap`: empirical covariance
  counterexample ($d = 3$, $K = 2$, $\mathbf{S} = \mathrm{diag}(2, 1, 1)$) refuting uniqueness and
  strictness up to sign when $K < d$ and $\lambda_K^\star = \lambda_{K+1}^\star$.

## Source correspondence

* Section 3 (`main.tex`, lines 272–292, `arXiv:2502.17615v1`):
  `\label{eq:eiggame_util}`, dependence on the first $k - 1$ players
  (line 284), utility coincidence (line 286), and `\label{theo:nash_eq}` (lines 289–292).
* Appendix A (`main.tex`, lines 446–468, `arXiv:2502.17615v1`):
  spectral expansion and inductive proof of `\label{theo:nash_eq}`.

## Formalization Notes

* In `\label{theo:nash_eq}` (`main.tex`, lines 289–292, `arXiv:2502.17615v1`), assuming only
  $\lambda_1^\star > \dots > \lambda_K^\star > 0$ for $K < d$ allows $\lambda_K^\star =
  \lambda_{K+1}^\star$, in which case player $K$'s deflated objective is maximized across the
  two-dimensional eigenspace spanned by $\mathbf{u}_K^\star$ and $\mathbf{u}_{K+1}^\star$;
  uniqueness and strictness up to sign require $\lambda_K^\star > \lambda_{K+1}^\star$ (automatic
  for $K = d$ under $\lambda_{d+1}^\star = 0$; see
  `not_unique_nash_deflationUtility_of_zero_gap`).
* Minor typographical indexing slips occur in the proof (`main.tex`, lines 455, 459, 463), where
  $\mathbf{v}_{k'}^\top \mathbf{v}$ stands for $\mathbf{u}_{k'}^{\star\top} \mathbf{v}$ and
  $\sum_{k'=k}^{k-1}$ stands for the spectral tail sum $\sum_{j=k}^d$.
-/

public section

open scoped InnerProductSpace BigOperators Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2502_17615

/-! ### Independence from higher-indexed players -/

/-- Player `k`'s parallel-deflation utility depends only on player `k`'s strategy and the
strategies of lower-indexed players `k' < k`. -/
theorem deflationUtility_congr_lt {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    {v₁ v₂ : Fin K → EuclideanSpace ℝ (Fin d)} (hk : v₁ k = v₂ k)
    (hlt : ∀ k' < k, v₁ k' = v₂ k') :
    deflationUtility S k v₁ = deflationUtility S k v₂ := by
  rw [deflationUtility_eq_sub_sum, deflationUtility_eq_sub_sum, hk]
  congr 1
  exact Finset.sum_congr rfl fun k' hk' ↦ by rw [hlt k' (Finset.mem_filter.mp hk').2]

/-- Player `k`'s EigenGame utility depends only on player `k`'s strategy and the strategies of
lower-indexed players `k' < k`. -/
theorem eigenGameUtility_congr_lt {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    {v₁ v₂ : Fin K → EuclideanSpace ℝ (Fin d)} (hk : v₁ k = v₂ k)
    (hlt : ∀ k' < k, v₁ k' = v₂ k') :
    eigenGameUtility S k v₁ = eigenGameUtility S k v₂ := by
  rw [eigenGameUtility_def, eigenGameUtility_def, hk]
  congr 1
  exact Finset.sum_congr rfl fun k' hk' ↦ by rw [hlt k' (Finset.mem_filter.mp hk').2]

/-! ### Coincidence with EigenGame utility and spectral tail-sum expansion -/

private lemma inner_uStar_toEuclideanLin {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪uStar j, Matrix.toEuclideanLin S x⟫_ℝ = lamStar j * ⟪uStar j, x⟫_ℝ := by
  conv_lhs => rw [← uStar.sum_repr' x]
  rw [map_sum, inner_sum]
  have hterm : ∀ i : Fin d, ⟪uStar j, Matrix.toEuclideanLin S (⟪uStar i, x⟫_ℝ • uStar i)⟫_ℝ =
      if j = i then lamStar j * ⟪uStar j, x⟫_ℝ else 0 := fun i ↦ by
    rw [map_smul, hEigen i, smul_smul, real_inner_smul_right, uStar.inner_eq_ite]
    split_ifs with hji
    · subst hji; ring
    · ring
  simp_rw [hterm]
  simp

/-- When every predecessor player `k' < k` plays `±uStar (Fin.castLE hKd k')`, player `k`'s
deflation utility equals both the deflated Rayleigh difference over `k' < k` and the spectral
tail sum $\sum_{j \ge k} \lambda_j^\star \langle \mathbf{u}_j^\star, \mathbf{v}_k \rangle^2$. -/
theorem deflationUtility_of_prev_pm_uStar {d K : ℕ} (hKd : K ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    {k : Fin K} {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k')) :
    deflationUtility S k v =
        rayleighForm S (v k) -
          ∑ k' ∈ Finset.univ.filter (· < k),
            lamStar (Fin.castLE hKd k') * ⟪uStar (Fin.castLE hKd k'), v k⟫_ℝ ^ 2 ∧
      deflationUtility S k v =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k.1 ≤ j.1),
          lamStar j * ⟪uStar j, v k⟫_ℝ ^ 2 := by
  have hray_u : ∀ j : Fin d, rayleighForm S (uStar j) = lamStar j := fun j ↦ by
    rw [rayleighForm_def, hEigen j, real_inner_smul_right, uStar.inner_eq_one, mul_one]
  have hfirst : deflationUtility S k v = rayleighForm S (v k) -
      ∑ k' ∈ Finset.univ.filter (· < k),
        lamStar (Fin.castLE hKd k') * ⟪uStar (Fin.castLE hKd k'), v k⟫_ℝ ^ 2 := by
    rw [deflationUtility_eq_sub_sum]
    congr 1
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rcases hprev k' (Finset.mem_filter.mp hk').2 with hpos | hneg
    · rw [hpos, hray_u]
    · rw [hneg, rayleighForm_neg, hray_u, inner_neg_left, neg_sq]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen (v k),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < k.1)
      (fun j ↦ lamStar j * ⟪uStar j, v k⟫_ℝ ^ 2)]
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1),
        lamStar j * ⟪uStar j, v k⟫_ℝ ^ 2 =
      ∑ k' ∈ Finset.univ.filter (· < k),
        lamStar (Fin.castLE hKd k') * ⟪uStar (Fin.castLE hKd k'), v k⟫_ℝ ^ 2 :=
    Finset.sum_bij (fun j hj ↦ ⟨j.1, Nat.lt_trans (Finset.mem_filter.mp hj).2 k.2⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k' hk' ↦ ⟨Fin.castLE hKd k',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hnot_lt : Finset.univ.filter (fun j : Fin d ↦ ¬ j.1 < k.1) =
      Finset.univ.filter (fun j : Fin d ↦ k.1 ≤ j.1) := by ext j; simp [not_lt]
  rw [hbij, hnot_lt, add_sub_cancel_left]

/-- When every predecessor player `k' < k` plays `±uStar (Fin.castLE hKd k')` with nonzero
eigenvalue `lamStar (Fin.castLE hKd k') ≠ 0`, `deflationUtility` and `eigenGameUtility` coincide
for player `k`. -/
theorem deflationUtility_eq_eigenGameUtility_of_prev_pm_uStar {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    {k : Fin K} {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hlam : ∀ k' < k, lamStar (Fin.castLE hKd k') ≠ 0)
    (hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k')) :
    deflationUtility S k v = eigenGameUtility S k v := by
  rw [(deflationUtility_of_prev_pm_uStar hKd uStar lamStar hEigen hprev).1, eigenGameUtility_def]
  congr 1
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hk'_lt : k' < k := (Finset.mem_filter.mp hk').2
  have hray_j : rayleighForm S (uStar (Fin.castLE hKd k')) = lamStar (Fin.castLE hKd k') := by
    rw [rayleighForm_def, hEigen, real_inner_smul_right, uStar.inner_eq_one, mul_one]
  have hne : lamStar (Fin.castLE hKd k') ≠ 0 := hlam k' hk'_lt
  rcases hprev k' hk'_lt with hpos | hneg
  · rw [hpos, hray_j, inner_uStar_toEuclideanLin uStar lamStar hEigen (Fin.castLE hKd k') (v k)]
    field_simp [hne]
  · rw [hneg, rayleighForm_neg, hray_j, inner_neg_left, neg_sq,
      inner_uStar_toEuclideanLin uStar lamStar hEigen (Fin.castLE hKd k') (v k)]
    field_simp [hne]

/-! ### Single-player strict optimality up to sign -/

private lemma inner_sq_eq_one_iff_eq_or_eq_neg {d : ℕ} {u w : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ⟪u, w⟫_ℝ ^ 2 = 1 ↔ w = u ∨ w = -u := by
  refine ⟨fun hsq ↦ ?_, ?_⟩
  · rcases sq_eq_one_iff.mp hsq with h1 | hneg1
    · left
      have hnorm : ‖w - u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_comm u w, hw, hu, h1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    · right
      have hnorm : ‖w + u‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, real_inner_comm u w, hw, hu, hneg1]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · rintro (rfl | rfl)
    · rw [real_inner_self_eq_norm_sq, hu, one_pow, one_pow]
    · rw [inner_neg_right, real_inner_self_eq_norm_sq, hu, one_pow, neg_sq, one_pow]

private lemma extEigenvalue_nonneg {d : ℕ} {lamStar : Fin d → ℝ}
    (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j) (i : ℕ) : 0 ≤ extEigenvalue lamStar i := by
  rw [extEigenvalue_def]; split_ifs with hi; exacts [hNonneg ⟨i, hi⟩, le_rfl]

private lemma deflationUtility_update_defect_bound {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) {k : Fin K} {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k'))
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    let sLt := ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1), ⟪uStar j, w⟫_ℝ ^ 2
    let sGt := ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k.1 < j.1), ⟪uStar j, w⟫_ℝ ^ 2
    (sLt + ⟪uStar (Fin.castLE hKd k), w⟫_ℝ ^ 2 + sGt = 1) ∧
      deflationUtility S k (Function.update v k w) ≤
        lamStar (Fin.castLE hKd k) - lamStar (Fin.castLE hKd k) * sLt -
          (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)) * sGt := by
  intro sLt sGt
  let j₀ : Fin d := Fin.castLE hKd k
  have hprev_upd : ∀ k' < k, Function.update v k w k' = uStar (Fin.castLE hKd k') ∨
      Function.update v k w k' = -uStar (Fin.castLE hKd k') := fun k' hk' ↦ by
    rw [Function.update_of_ne (ne_of_lt hk')]; exact hprev k' hk'
  have htail := (deflationUtility_of_prev_pm_uStar hKd uStar lamStar hEigen hprev_upd).2
  rw [Function.update_self] at htail
  have hfilter_ge : Finset.univ.filter (fun j : Fin d ↦ k.1 ≤ j.1) =
      insert j₀ (Finset.univ.filter (fun j : Fin d ↦ k.1 < j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀,
      Fin.val_castLE]
    omega
  have hj₀_not_gt : j₀ ∉ Finset.univ.filter (fun j : Fin d ↦ k.1 < j.1) := by simp [j₀]
  have hsum_one : ∑ j : Fin d, ⟪uStar j, w⟫_ℝ ^ 2 = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, hw, one_pow] using uStar.sum_sq_norm_inner_right w
  have hpart : sLt + ⟪uStar j₀, w⟫_ℝ ^ 2 + sGt = 1 := by
    rw [← hsum_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ j.1 < k.1) (fun j ↦ ⟪uStar j, w⟫_ℝ ^ 2)]
    have hnot_lt : Finset.univ.filter (fun j : Fin d ↦ ¬ j.1 < k.1) =
        Finset.univ.filter (fun j : Fin d ↦ k.1 ≤ j.1) := by ext j; simp [not_lt]
    rw [hnot_lt, hfilter_ge, Finset.sum_insert hj₀_not_gt]; dsimp [sLt, sGt]; ring
  refine ⟨hpart, ?_⟩
  rw [htail, hfilter_ge, Finset.sum_insert hj₀_not_gt]
  have hgt_le : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k.1 < j.1),
      lamStar j * ⟪uStar j, w⟫_ℝ ^ 2 ≤ extEigenvalue lamStar (k.1 + 1) * sGt := by
    dsimp [sGt]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hk_lt_j : k.1 < j.1 := (Finset.mem_filter.mp hj).2
    rw [extEigenvalue_of_lt lamStar (Nat.lt_of_le_of_lt hk_lt_j j.2)]
    exact mul_le_mul_of_nonneg_right (hAnti (Fin.mk_le_mk.mpr hk_lt_j)) (sq_nonneg _)
  have hj₀_sq : ⟪uStar j₀, w⟫_ℝ ^ 2 = 1 - sLt - sGt := by linarith
  linarith [show lamStar j₀ * ⟪uStar j₀, w⟫_ℝ ^ 2 + extEigenvalue lamStar (k.1 + 1) * sGt =
    lamStar j₀ - lamStar j₀ * sLt - (lamStar j₀ - extEigenvalue lamStar (k.1 + 1)) * sGt by
    rw [hj₀_sq]; ring]

/-- When all players `k' ≤ k` play `±uStar (Fin.castLE hKd k')`, player `k` attains utility
`lamStar (Fin.castLE hKd k)`. -/
theorem deflationUtility_eq_lamStar_of_pm_uStar {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    {k : Fin K} {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k'))
    (hk : v k = uStar (Fin.castLE hKd k) ∨ v k = -uStar (Fin.castLE hKd k)) :
    deflationUtility S k v = lamStar (Fin.castLE hKd k) := by
  let j₀ : Fin d := Fin.castLE hKd k
  rw [(deflationUtility_of_prev_pm_uStar hKd uStar lamStar hEigen hprev).2]
  have hsq : ∀ j : Fin d, ⟪uStar j, v k⟫_ℝ ^ 2 = if j = j₀ then 1 else 0 := fun j ↦ by
    rcases hk with hpos | hneg
    · rw [hpos, uStar.inner_eq_ite]; split_ifs <;> ring
    · rw [hneg, inner_neg_right, neg_sq, uStar.inner_eq_ite]; split_ifs <;> ring
  simp_rw [hsq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin d ↦ k.1 ≤ j.1) := by simp [j₀]
  simp [hj₀_mem, j₀]

/-- Single-player upper bound: when predecessor players `k' < k` play `±uStar (Fin.castLE hKd k')`
and `lamStar` is antitone and nonnegative, any unit vector `w` yields utility at most
`lamStar (Fin.castLE hKd k)` for player `k`. -/
theorem deflationUtility_update_le_lamStar_of_prev_pm_uStar {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    {k : Fin K} (hGap : extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k'))
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    deflationUtility S k (Function.update v k w) ≤ lamStar (Fin.castLE hKd k) := by
  have hbound := (deflationUtility_update_defect_bound hKd uStar lamStar hEigen hAnti hprev hw).2
  have hlam_pos : 0 < lamStar (Fin.castLE hKd k) :=
    lt_of_le_of_lt (extEigenvalue_nonneg hNonneg (k.1 + 1)) hGap
  have h1 : 0 ≤ lamStar (Fin.castLE hKd k) *
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1), ⟪uStar j, w⟫_ℝ ^ 2) :=
    mul_nonneg hlam_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)) *
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k.1 < j.1), ⟪uStar j, w⟫_ℝ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hGap.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Single-player equality characterization: under `extEigenvalue lamStar (k.1 + 1) <
lamStar (Fin.castLE hKd k)`, a unit vector `w` attains the maximum utility
`lamStar (Fin.castLE hKd k)` for player `k` if and only if `w = ±uStar (Fin.castLE hKd k)`. -/
theorem deflationUtility_update_eq_lamStar_iff_of_prev_pm_uStar {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    {k : Fin K} (hGap : extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k'))
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    deflationUtility S k (Function.update v k w) = lamStar (Fin.castLE hKd k) ↔
      w = uStar (Fin.castLE hKd k) ∨ w = -uStar (Fin.castLE hKd k) := by
  let j₀ : Fin d := Fin.castLE hKd k
  refine ⟨fun heq ↦ ?_, fun hw_pm ↦ ?_⟩
  · obtain ⟨hpart, hbound⟩ :=
      deflationUtility_update_defect_bound hKd uStar lamStar hEigen hAnti hprev hw
    have hlam_pos : 0 < lamStar j₀ :=
      lt_of_le_of_lt (extEigenvalue_nonneg hNonneg (k.1 + 1)) hGap
    have hgap_pos : 0 < lamStar j₀ - extEigenvalue lamStar (k.1 + 1) := sub_pos.mpr hGap
    let sLt := ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1), ⟪uStar j, w⟫_ℝ ^ 2
    let sGt := ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k.1 < j.1), ⟪uStar j, w⟫_ℝ ^ 2
    have hterm1 : 0 ≤ lamStar j₀ * sLt :=
      mul_nonneg hlam_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm2 : 0 ≤ (lamStar j₀ - extEigenvalue lamStar (k.1 + 1)) * sGt :=
      mul_nonneg hgap_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsLt_zero : sLt = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hlam_pos.ne'
    have hsGt_zero : sGt = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hgap_pos.ne'
    have hsq_one : ⟪uStar j₀, w⟫_ℝ ^ 2 = 1 := by change sLt + _ + sGt = 1 at hpart; linarith
    exact (inner_sq_eq_one_iff_eq_or_eq_neg (uStar.orthonormal.1 j₀) hw).mp hsq_one
  · have hprev_upd : ∀ k' < k, Function.update v k w k' = uStar (Fin.castLE hKd k') ∨
        Function.update v k w k' = -uStar (Fin.castLE hKd k') := fun k' hk' ↦ by
      rw [Function.update_of_ne (ne_of_lt hk')]; exact hprev k' hk'
    exact deflationUtility_eq_lamStar_of_pm_uStar hKd uStar lamStar hEigen hprev_upd
      (by simpa [j₀] using hw_pm)

/-- Single-player strict optimality up to sign: any unit vector `w` distinct from
`±uStar (Fin.castLE hKd k)` yields utility strictly below `lamStar (Fin.castLE hKd k)`. -/
theorem deflationUtility_update_lt_lamStar_of_prev_pm_uStar {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    {k : Fin K} (hGap : extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k'))
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (hne_pos : w ≠ uStar (Fin.castLE hKd k)) (hne_neg : w ≠ -uStar (Fin.castLE hKd k)) :
    deflationUtility S k (Function.update v k w) < lamStar (Fin.castLE hKd k) := by
  refine lt_of_le_of_ne (deflationUtility_update_le_lamStar_of_prev_pm_uStar hKd uStar lamStar
    hEigen hAnti hNonneg hGap hprev hw) fun heq ↦ ?_
  exact ((deflationUtility_update_eq_lamStar_iff_of_prev_pm_uStar hKd uStar lamStar hEigen hAnti
    hNonneg hGap hprev hw).mp heq).elim hne_pos hne_neg

/-! ### Nash equilibrium characterization on the unit sphere -/

/-- General $K \le d$ Nash equilibrium characterization for `deflationUtility` on
`unitSphereGameDomain d K`: when `lamStar` is antitone and nonnegative and every sought component
has a positive eigengap `extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k)`, a profile
`v` is a constrained Nash equilibrium if and only if `v k = ±uStar (Fin.castLE hKd k)` for all
`k`. -/
theorem isNashEquilibriumOn_deflationUtility_iff {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {v : Fin K → EuclideanSpace ℝ (Fin d)} :
    GameTheory.IsNashEquilibriumOn (unitSphereGameDomain d K) (deflationUtility S) v ↔
      ∀ k : Fin K, v k = uStar (Fin.castLE hKd k) ∨ v k = -uStar (Fin.castLE hKd k) := by
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun ⟨hmem, hopt⟩ ↦ ?_, fun hv ↦ ⟨fun k ↦ ?_, fun k w hw ↦ ?_⟩⟩
  · have hstrong : ∀ (m : ℕ) (hm : m < K),
        v ⟨m, hm⟩ = uStar (Fin.castLE hKd ⟨m, hm⟩) ∨
          v ⟨m, hm⟩ = -uStar (Fin.castLE hKd ⟨m, hm⟩) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        let k : Fin K := ⟨m, hm⟩
        let j₀ : Fin d := Fin.castLE hKd k
        have hprev : ∀ k' < k,
            v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k') :=
          fun k' hk' ↦ ih k'.1 hk' k'.2
        have hvk_norm : ‖v k‖ = 1 := (mem_unitSphereGameDomain_iff k (v k)).mp (hmem k)
        have hu_mem : uStar j₀ ∈ unitSphereGameDomain d K k :=
          (mem_unitSphereGameDomain_iff k (uStar j₀)).mpr (uStar.orthonormal.1 j₀)
        have heq_u : deflationUtility S k (Function.update v k (uStar j₀)) = lamStar j₀ :=
          (deflationUtility_update_eq_lamStar_iff_of_prev_pm_uStar hKd uStar lamStar hEigen hAnti
            hNonneg (hGap k) hprev (uStar.orthonormal.1 j₀)).mpr (Or.inl rfl)
        have hge_lam : lamStar j₀ ≤ deflationUtility S k v := heq_u ▸ hopt k (uStar j₀) hu_mem
        have hle_lam : deflationUtility S k (Function.update v k (v k)) ≤ lamStar j₀ :=
          deflationUtility_update_le_lamStar_of_prev_pm_uStar hKd uStar lamStar hEigen hAnti
            hNonneg (hGap k) hprev hvk_norm
        have heq_lam : deflationUtility S k (Function.update v k (v k)) = lamStar j₀ := by
          rw [Function.update_eq_self] at hle_lam ⊢; exact le_antisymm hle_lam hge_lam
        exact (deflationUtility_update_eq_lamStar_iff_of_prev_pm_uStar hKd uStar lamStar hEigen
          hAnti hNonneg (hGap k) hprev hvk_norm).mp heq_lam
    exact fun k ↦ hstrong k.1 k.2
  · rw [mem_unitSphereGameDomain_iff]
    rcases hv k with hpos | hneg
    · rw [hpos, uStar.orthonormal.1]
    · rw [hneg, norm_neg, uStar.orthonormal.1]
  · have hw_norm : ‖w‖ = 1 := (mem_unitSphereGameDomain_iff k w).mp hw
    have hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k') :=
      fun k' _ ↦ hv k'
    rw [deflationUtility_eq_lamStar_of_pm_uStar hKd uStar lamStar hEigen hprev (hv k)]
    exact deflationUtility_update_le_lamStar_of_prev_pm_uStar hKd uStar lamStar hEigen hAnti
      hNonneg (hGap k) hprev hw_norm

/-- Strictness up to sign for general $K \le d$: at any equilibrium profile
`v k = ±uStar (Fin.castLE hKd k)`, every unilateral unit-sphere deviation `w` with `w ≠ v k` and
`w ≠ -v k` strictly decreases player `k`'s utility. -/
theorem deflationUtility_strict_best_response_of_pm_uStar {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ k : Fin K, v k = uStar (Fin.castLE hKd k) ∨ v k = -uStar (Fin.castLE hKd k))
    (k : Fin K) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ unitSphereGameDomain d K k)
    (hne_self : w ≠ v k) (hne_neg : w ≠ -v k) :
    deflationUtility S k (Function.update v k w) < deflationUtility S k v := by
  have hw_norm : ‖w‖ = 1 := (mem_unitSphereGameDomain_iff k w).mp hw
  have hprev : ∀ k' < k, v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k') :=
    fun k' _ ↦ hv k'
  have hne_u : w ≠ uStar (Fin.castLE hKd k) ∧ w ≠ -uStar (Fin.castLE hKd k) := by
    rcases hv k with hpos | hneg
    · exact ⟨by rwa [← hpos], by rwa [← hpos]⟩
    · exact ⟨fun hw_eq ↦ hne_neg (by rw [hneg, neg_neg, hw_eq]), by rwa [← hneg]⟩
  rw [deflationUtility_eq_lamStar_of_pm_uStar hKd uStar lamStar hEigen hprev (hv k)]
  exact deflationUtility_update_lt_lamStar_of_prev_pm_uStar hKd uStar lamStar hEigen hAnti
    hNonneg (hGap k) hprev hw_norm hne_u.1 hne_u.2

private lemma extEigenvalue_succ_lt_of_strictAnti_pos {d : ℕ} {lamStar : Fin d → ℝ}
    (hStrict : StrictAnti lamStar) (hPos : ∀ j : Fin d, 0 < lamStar j) (k : Fin d) :
    extEigenvalue lamStar (k.1 + 1) < lamStar k := by
  by_cases hk1 : k.1 + 1 < d
  · rw [extEigenvalue_of_lt lamStar hk1]; exact hStrict (Nat.lt_succ_self k.1)
  · rw [extEigenvalue_of_ge lamStar (not_lt.mp hk1)]; exact hPos k

/-- Full-spectrum ($K = d$) Nash equilibrium characterization: assuming only strictly decreasing
positive eigenvalues $\lambda_1^\star > \dots > \lambda_d^\star > 0$, a profile `v` is a Nash
equilibrium of `deflationUtility` on `unitSphereGameDomain d d` if and only if `v k = ±uStar k`
for all `k : Fin d`. -/
theorem isNashEquilibriumOn_deflationUtility_full_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hStrict : StrictAnti lamStar) (hPos : ∀ j : Fin d, 0 < lamStar j)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} :
    GameTheory.IsNashEquilibriumOn (unitSphereGameDomain d d) (deflationUtility S) v ↔
      ∀ k : Fin d, v k = uStar k ∨ v k = -uStar k :=
  isNashEquilibriumOn_deflationUtility_iff le_rfl uStar lamStar hEigen hStrict.antitone
    (fun j ↦ (hPos j).le) (fun k ↦ extEigenvalue_succ_lt_of_strictAnti_pos hStrict hPos k)

/-- Full-spectrum ($K = d$) strict best-response property up to sign under strictly decreasing
positive eigenvalues $\lambda_1^\star > \dots > \lambda_d^\star > 0$. -/
theorem deflationUtility_strict_best_response_full_of_pm_uStar {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hStrict : StrictAnti lamStar) (hPos : ∀ j : Fin d, 0 < lamStar j)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : ∀ k : Fin d, v k = uStar k ∨ v k = -uStar k)
    (k : Fin d) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ unitSphereGameDomain d d k)
    (hne_self : w ≠ v k) (hne_neg : w ≠ -v k) :
    deflationUtility S k (Function.update v k w) < deflationUtility S k v :=
  deflationUtility_strict_best_response_of_pm_uStar le_rfl uStar lamStar hEigen hStrict.antitone
    (fun j ↦ (hPos j).le) (fun j ↦ extEigenvalue_succ_lt_of_strictAnti_pos hStrict hPos j)
    hv k hw hne_self hne_neg

/-! ### Real projective space and unique strict Nash equilibrium -/

private noncomputable def rayleighFormProj {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (p : ℙ ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Projectivization.lift
    (fun x : { v : EuclideanSpace ℝ (Fin d) // v ≠ 0 } ↦ rayleighForm S x.1 / ‖x.1‖ ^ 2)
    (fun a b t ht ↦ by
      have ha_ne : a.1 ≠ 0 := a.2
      have hb_norm : ‖b.1‖ ≠ 0 := norm_ne_zero_iff.mpr b.2
      have ht_ne : t ≠ 0 := by
        rintro rfl
        exact ha_ne (by simpa using ht)
      rw [ht, rayleighForm_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
      field_simp)
    p

private noncomputable def innerSqProj {d : ℕ}
    (p₁ p₂ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Projectivization.lift
    (fun x : { v : EuclideanSpace ℝ (Fin d) // v ≠ 0 } ↦
      Projectivization.lift
        (fun y : { w : EuclideanSpace ℝ (Fin d) // w ≠ 0 } ↦
          ⟪x.1, y.1⟫_ℝ ^ 2 / (‖x.1‖ ^ 2 * ‖y.1‖ ^ 2))
        (fun a b t ht ↦ by
          have ha_ne : a.1 ≠ 0 := a.2
          have hx_norm : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
          have hb_norm : ‖b.1‖ ≠ 0 := norm_ne_zero_iff.mpr b.2
          have ht_ne : t ≠ 0 := by
            rintro rfl
            exact ha_ne (by simpa using ht)
          rw [ht, real_inner_smul_right, mul_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
          field_simp)
        p₂)
    (fun a b t ht ↦ by
      induction p₂ using Projectivization.ind with | h y hy =>
      simp only [Projectivization.lift_mk]
      have ha_ne : a.1 ≠ 0 := a.2
      have hb_norm : ‖b.1‖ ≠ 0 := norm_ne_zero_iff.mpr b.2
      have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have ht_ne : t ≠ 0 := by
        rintro rfl
        exact ha_ne (by simpa using ht)
      rw [ht, real_inner_smul_left, mul_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
      field_simp)
    p₁

/-- Parallel-deflation utility descended to real projective space
`ℙ ℝ (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def deflationUtilityProj {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    (q : Fin K → ℙ ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  rayleighFormProj S (q k) -
    ∑ k' ∈ Finset.univ.filter (· < k),
      rayleighFormProj S (q k') * innerSqProj (q k') (q k)

/-- Evaluating `deflationUtilityProj` on projective classes of unit-sphere vectors recovers
`deflationUtility` on those representatives. -/
theorem deflationUtilityProj_mk {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv_ne : ∀ i, v i ≠ 0) (hv_norm : ∀ i, ‖v i‖ = 1) :
    deflationUtilityProj S k (fun i ↦ Projectivization.mk ℝ (v i) (hv_ne i)) =
      deflationUtility S k v := by
  rw [deflationUtility_eq_sub_sum]
  simp only [deflationUtilityProj, rayleighFormProj, innerSqProj, Projectivization.lift_mk]
  simp_rw [hv_norm, one_pow, mul_one, div_one]

private lemma deflationUtilityProj_update_mk {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {s : Fin K → EuclideanSpace ℝ (Fin d)} (hs_ne : ∀ i, s i ≠ 0) (hs_norm : ∀ i, ‖s i‖ = 1)
    (k : Fin K) {y : EuclideanSpace ℝ (Fin d)} (hy_ne : y ≠ 0) (hy_norm : ‖y‖ = 1) :
    deflationUtilityProj S k
        (Function.update (fun i ↦ Projectivization.mk ℝ (s i) (hs_ne i)) k
          (Projectivization.mk ℝ y hy_ne)) =
      deflationUtility S k (Function.update s k y) := by
  have hupd_ne : ∀ i, Function.update s k y i ≠ 0 := fun i ↦ by
    by_cases hik : i = k <;> simp [hik, hy_ne, hs_ne i]
  have hupd_norm : ∀ i, ‖Function.update s k y i‖ = 1 := fun i ↦ by
    by_cases hik : i = k <;> simp [hik, hy_norm, hs_norm i]
  have hupd : Function.update (fun i ↦ Projectivization.mk ℝ (s i) (hs_ne i)) k
        (Projectivization.mk ℝ y hy_ne) =
      fun i ↦ Projectivization.mk ℝ (Function.update s k y i) (hupd_ne i) := by
    ext i
    by_cases hik : i = k <;> simp [hik]
  rw [hupd, deflationUtilityProj_mk S k hupd_ne hupd_norm]

/-- Canonical profile in `ℙ ℝ (EuclideanSpace ℝ (Fin d))` given by the projective classes of the
first $K$ eigenvectors of `uStar`. -/
noncomputable def uStarProj {d K : ℕ} (hKd : K ≤ d)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (k : Fin K) :
    ℙ ℝ (EuclideanSpace ℝ (Fin d)) :=
  Projectivization.mk ℝ (uStar (Fin.castLE hKd k))
    (uStar.orthonormal.ne_zero (Fin.castLE hKd k))

/-- On `ℙ ℝ (EuclideanSpace ℝ (Fin d))`, `uStarProj hKd uStar` is the unique Nash equilibrium of
`deflationUtilityProj` under positive eigengaps `extEigenvalue lamStar (k.1 + 1) <
lamStar (Fin.castLE hKd k)`. -/
theorem isNashEquilibrium_deflationUtilityProj_iff {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {q : Fin K → ℙ ℝ (EuclideanSpace ℝ (Fin d))} :
    GameTheory.IsNashEquilibrium (deflationUtilityProj S) q ↔ q = uStarProj hKd uStar := by
  have hrep : ∀ i : Fin K, ∃ v : EuclideanSpace ℝ (Fin d), ∃ hv : v ≠ 0,
      ‖v‖ = 1 ∧ Projectivization.mk ℝ v hv = q i :=
    fun i ↦ Projectivization.exists_norm_eq_one_mk_eq (q i)
  choose s hs_ne hs_norm hs_eq using hrep
  have hq_eq : q = fun i ↦ Projectivization.mk ℝ (s i) (hs_ne i) :=
    funext fun i ↦ (hs_eq i).symm
  have hnash_equiv : GameTheory.IsNashEquilibrium (deflationUtilityProj S) q ↔
      GameTheory.IsNashEquilibriumOn (unitSphereGameDomain d K) (deflationUtility S) s := by
    rw [GameTheory.isNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff]
    have hmem : ∀ i : Fin K, s i ∈ unitSphereGameDomain d K i := fun i ↦
      (mem_unitSphereGameDomain_iff i (s i)).mpr (hs_norm i)
    refine ⟨fun h ↦ ⟨hmem, fun k w hw ↦ ?_⟩, fun ⟨_, h⟩ k p ↦ ?_⟩
    · have hw_norm : ‖w‖ = 1 := (mem_unitSphereGameDomain_iff k w).mp hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
      have hle := h k (Projectivization.mk ℝ w hw_ne)
      rw [hq_eq, deflationUtilityProj_update_mk S hs_ne hs_norm k hw_ne hw_norm,
        deflationUtilityProj_mk S k hs_ne hs_norm] at hle
      exact hle
    · obtain ⟨y, hy_ne, hy_norm, rfl⟩ := Projectivization.exists_norm_eq_one_mk_eq p
      rw [hq_eq, deflationUtilityProj_update_mk S hs_ne hs_norm k hy_ne hy_norm,
        deflationUtilityProj_mk S k hs_ne hs_norm]
      exact h k y ((mem_unitSphereGameDomain_iff k y).mpr hy_norm)
  rw [hnash_equiv,
    isNashEquilibriumOn_deflationUtility_iff hKd uStar lamStar hEigen hAnti hNonneg hGap]
  refine ⟨fun hv ↦ funext fun k ↦ ?_, fun hq k ↦ ?_⟩
  · rw [← hs_eq k, uStarProj,
      Projectivization.mk_eq_mk_iff_of_norm_eq_one (hs_norm k) (uStar.orthonormal.1 _)]
    exact hv k
  · have hk : Projectivization.mk ℝ (s k) (hs_ne k) = uStarProj hKd uStar k := by rw [hs_eq k, hq]
    exact (Projectivization.mk_eq_mk_iff_of_norm_eq_one (hs_norm k)
      (uStar.orthonormal.1 (Fin.castLE hKd k))).mp hk

/-- Existence and uniqueness of the pure Nash equilibrium of `deflationUtilityProj` on
`ℙ ℝ (EuclideanSpace ℝ (Fin d))`. -/
theorem existsUnique_isNashEquilibrium_deflationUtilityProj {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k)) :
    ∃! q : Fin K → ℙ ℝ (EuclideanSpace ℝ (Fin d)),
      GameTheory.IsNashEquilibrium (deflationUtilityProj S) q :=
  ⟨uStarProj hKd uStar,
    (isNashEquilibrium_deflationUtilityProj_iff hKd uStar lamStar hEigen hAnti hNonneg hGap).mpr
      rfl,
    fun _ hq ↦
      (isNashEquilibrium_deflationUtilityProj_iff hKd uStar lamStar hEigen hAnti hNonneg hGap).mp
        hq⟩

/-- Strict Nash equilibrium property on `ℙ ℝ (EuclideanSpace ℝ (Fin d))`: every unilateral
deviation `w ≠ uStarProj hKd uStar k` strictly reduces player `k`'s projective payoff. -/
theorem deflationUtilityProj_strict_nash {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j : Fin d, 0 ≤ lamStar j)
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    (k : Fin K) {w : ℙ ℝ (EuclideanSpace ℝ (Fin d))} (hw : w ≠ uStarProj hKd uStar k) :
    deflationUtilityProj S k (Function.update (uStarProj hKd uStar) k w) <
      deflationUtilityProj S k (uStarProj hKd uStar) := by
  obtain ⟨y, hy_ne, hy_norm, rfl⟩ := Projectivization.exists_norm_eq_one_mk_eq w
  let sStar : Fin K → EuclideanSpace ℝ (Fin d) := fun i ↦ uStar (Fin.castLE hKd i)
  have hs_ne : ∀ i, sStar i ≠ 0 := fun i ↦ uStar.orthonormal.ne_zero (Fin.castLE hKd i)
  have hs_norm : ∀ i, ‖sStar i‖ = 1 := fun i ↦ uStar.orthonormal.1 (Fin.castLE hKd i)
  have hu_eq : uStarProj hKd uStar = fun i ↦ Projectivization.mk ℝ (sStar i) (hs_ne i) := rfl
  rw [hu_eq, deflationUtilityProj_update_mk S hs_ne hs_norm k hy_ne hy_norm,
    deflationUtilityProj_mk S k hs_ne hs_norm]
  have hnot_pm : ¬ (y = uStar (Fin.castLE hKd k) ∨ y = -uStar (Fin.castLE hKd k)) :=
    fun hpm ↦ hw ((Projectivization.mk_eq_mk_iff_of_norm_eq_one hy_norm
      (uStar.orthonormal.1 (Fin.castLE hKd k))).mpr hpm)
  push Not at hnot_pm
  have hy_mem : y ∈ unitSphereGameDomain d K k :=
    (mem_unitSphereGameDomain_iff k y).mpr hy_norm
  exact deflationUtility_strict_best_response_of_pm_uStar hKd uStar lamStar hEigen hAnti hNonneg
    hGap (fun _ ↦ Or.inl rfl) k hy_mem hnot_pm.1 hnot_pm.2

/-! ### Counterexample when $K < d$ and $\lambda_K^\star = \lambda_{K+1}^\star$ -/

/-- When $d = 3$, $K = 2$, and $\mathbf{Y} = \mathrm{diag}(\sqrt{2}, 1, 1)$, the positive-definite
empirical covariance matrix $\mathbf{S} = \mathbf{Y}^\top \mathbf{Y} = \mathrm{diag}(2, 1, 1)$ has
orthonormal eigenbasis `EuclideanSpace.basisFun (Fin 3) ℝ` and positive eigenvalues
$(\lambda_1^\star, \lambda_2^\star, \lambda_3^\star) = (2, 1, 1)$ satisfying
$\lambda_1^\star = 2 > \lambda_2^\star = 1 > 0$, yet both `![e₀, e₁]` and `![e₀, e₂]` are
constrained Nash equilibria of `deflationUtility S` on `unitSphereGameDomain 3 2` with
`e₂ ≠ ±e₁` and `deflationUtility S 1 (Function.update ![e₀, e₁] 1 e₂) =
deflationUtility S 1 ![e₀, e₁]`. -/
theorem not_unique_nash_deflationUtility_of_zero_gap :
    let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![Real.sqrt 2, 1, 1]
    let S : Matrix (Fin 3) (Fin 3) ℝ := empiricalCov Y
    let uStar : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      EuclideanSpace.basisFun (Fin 3) ℝ
    let lamStar : Fin 3 → ℝ := ![2, 1, 1]
    let v₁ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![uStar 0, uStar 1]
    let v₂ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![uStar 0, uStar 2]
    (∀ j : Fin 3, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j) ∧
      Antitone lamStar ∧
      (∀ j : Fin 3, 0 < lamStar j) ∧
      StrictAnti (fun k : Fin 2 ↦ lamStar (Fin.castLE (by decide : 2 ≤ 3) k)) ∧
      GameTheory.IsNashEquilibriumOn (unitSphereGameDomain 3 2) (deflationUtility S) v₁ ∧
      GameTheory.IsNashEquilibriumOn (unitSphereGameDomain 3 2) (deflationUtility S) v₂ ∧
      (v₂ 1 ≠ v₁ 1 ∧ v₂ 1 ≠ -v₁ 1) ∧
      deflationUtility S 1 (Function.update v₁ 1 (uStar 2)) = deflationUtility S 1 v₁ := by
  intro Y S uStar lamStar v₁ v₂
  have hS_diag : S = Matrix.diagonal lamStar := by
    dsimp only [S, Y]
    rw [empiricalCov_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; fin_cases j <;> simp [lamStar]
  have hEigen : ∀ j : Fin 3, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j := by
    intro j; ext i; rw [hS_diag]
    simp [uStar, EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.smul_apply]
  have hAnti : Antitone lamStar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lamStar]
  have hPos : ∀ j : Fin 3, 0 < lamStar j := fun j ↦ by fin_cases j <;> norm_num [lamStar]
  have hStrictTop2 : StrictAnti (fun k : Fin 2 ↦ lamStar (Fin.castLE (by decide : 2 ≤ 3) k)) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lamStar]
  have hKd : 2 ≤ 3 := by decide
  have hGap0 : extEigenvalue lamStar ((0 : Fin 2).1 + 1) < lamStar (Fin.castLE hKd 0) := by
    change extEigenvalue lamStar 1 < lamStar 0
    rw [extEigenvalue_of_lt lamStar (by decide : 1 < 3)]; norm_num [lamStar]
  have hPlayer1_tail : ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)), v 0 = uStar 0 →
      ∀ w : EuclideanSpace ℝ (Fin 3),
        deflationUtility S 1 (Function.update v 1 w) =
          ⟪uStar 1, w⟫_ℝ ^ 2 + ⟪uStar 2, w⟫_ℝ ^ 2 := by
    intro v hv0 w
    have hprev : ∀ k' < (1 : Fin 2), Function.update v 1 w k' = uStar (Fin.castLE hKd k') ∨
        Function.update v 1 w k' = -uStar (Fin.castLE hKd k') := fun k' hk' ↦ by
      have hk'1 : k'.1 < 1 := hk'
      have hk'0 : k' = 0 := Fin.ext (by omega)
      subst hk'0; left; simpa using hv0
    rw [(deflationUtility_of_prev_pm_uStar hKd uStar lamStar hEigen hprev).2]
    have hfilter : Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 2).1 ≤ j.1) = {1, 2} := by
      ext j; fin_cases j <;> decide
    rw [hfilter, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; simp [lamStar]
  have hPlayer1_le_one : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 →
      ⟪uStar 1, w⟫_ℝ ^ 2 + ⟪uStar 2, w⟫_ℝ ^ 2 ≤ 1 := fun w hw ↦ by
    have hsum : ∑ j : Fin 3, ⟪uStar j, w⟫_ℝ ^ 2 = 1 := by
      simpa only [Real.norm_eq_abs, sq_abs, hw, one_pow] using uStar.sum_sq_norm_inner_right w
    rw [Fin.sum_univ_three] at hsum; linarith [sq_nonneg ⟪uStar 0, w⟫_ℝ]
  have hNash_of_second : ∀ (j₁ : Fin 3), (j₁ = 1 ∨ j₁ = 2) →
      GameTheory.IsNashEquilibriumOn (unitSphereGameDomain 3 2) (deflationUtility S)
        ![uStar 0, uStar j₁] := by
    intro j₁ hj₁
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![uStar 0, uStar j₁]
    rw [GameTheory.isNashEquilibriumOn_iff]
    refine ⟨fun k ↦ ?_, fun k w hw ↦ ?_⟩
    · rw [mem_unitSphereGameDomain_iff]; fin_cases k <;> simp [uStar.orthonormal.1]
    · have hw_norm : ‖w‖ = 1 := (mem_unitSphereGameDomain_iff k w).mp hw
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · have hprev0 : ∀ k' < (0 : Fin 2),
            v k' = uStar (Fin.castLE hKd k') ∨ v k' = -uStar (Fin.castLE hKd k') :=
          fun _ hk' ↦ absurd hk' (Nat.not_lt_zero _)
        change deflationUtility S 0 (Function.update v 0 w) ≤ deflationUtility S 0 v
        rw [deflationUtility_eq_lamStar_of_pm_uStar hKd uStar lamStar hEigen hprev0 (Or.inl rfl)]
        exact deflationUtility_update_le_lamStar_of_prev_pm_uStar hKd uStar lamStar hEigen hAnti
          (fun j ↦ (hPos j).le) hGap0 hprev0 hw_norm
      · change deflationUtility S 1 (Function.update v 1 w) ≤ deflationUtility S 1 v
        have hv_self : deflationUtility S 1 v = 1 := by
          have h := hPlayer1_tail v rfl (v 1)
          rw [Function.update_eq_self] at h; rw [h]
          rcases hj₁ with rfl | rfl
          · simp [v, uStar.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
          · simp [v, uStar.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]
        rw [hv_self, hPlayer1_tail v rfl w]
        exact hPlayer1_le_one w hw_norm
  have hne_pos : v₂ 1 ≠ v₁ 1 := fun h ↦ by
    have h1 : ⟪uStar 2, v₂ 1⟫_ℝ = 1 := by simp [v₂]
    have h0 : ⟪uStar 2, v₁ 1⟫_ℝ = 0 := by
      simp [v₁, uStar.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
    linarith [h ▸ h1]
  have hne_neg : v₂ 1 ≠ -v₁ 1 := fun h ↦ by
    have h1 : ⟪uStar 2, v₂ 1⟫_ℝ = 1 := by simp [v₂]
    have h0 : ⟪uStar 2, -v₁ 1⟫_ℝ = 0 := by
      simp [v₁, inner_neg_right, uStar.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
    linarith [h ▸ h1]
  have htie :
      deflationUtility S 1 (Function.update v₁ 1 (uStar 2)) = deflationUtility S 1 v₁ := by
    have hlhs := hPlayer1_tail v₁ rfl (uStar 2)
    have hrhs := hPlayer1_tail v₁ rfl (v₁ 1)
    rw [Function.update_eq_self] at hrhs; rw [hlhs, hrhs]
    simp [v₁, uStar.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2),
      uStar.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
  exact ⟨hEigen, hAnti, hPos, hStrictTop2, hNash_of_second 1 (Or.inl rfl),
    hNash_of_second 2 (Or.inr rfl), ⟨hne_pos, hne_neg⟩, htie⟩

end Papers.arxiv_2502_17615

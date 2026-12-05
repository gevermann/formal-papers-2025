module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08181.LocalContraction

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Superlinear and Quadratic Convergence Rates and Non-Quadratic Witnesses

This module formalizes the local superlinear and quadratic convergence rate theorems from
Subsection 3.2 of `arXiv:2506.08181v1` over `EuclideanSpace ℝ (Fin n)`, together with joint
bi-objective (`n = 2, m = 2`) non-vacuity witnesses including a genuinely non-quadratic smooth
objective with strictly positive Hessian Lipschitz constants, proved under standard Lean axioms:

- **Local superlinear convergence**: coupled error bounds `local_superlinear_bounds` relating
  `‖x_{t+1} - xStar‖`, `‖g_{t+1}‖`, `‖g̃_t‖`, and `‖g_t‖ * ‖x_t - xStar‖`, asymptotic linear-factor
  vanishing `local_superlinear_rate`, and guarded quotient rate `tendsto_div_norm_sub_limit_zero`.
- **Local quadratic convergence under exact derivatives**: `local_quadratic_convergence` proving
  `‖x_{t+1} - xStar‖ ≤ D * ‖x_t - xStar‖ ^ 2` eventually when gradients and Hessians are exact.
- **Intended-domain bi-objective (`n = 2, m = 2`) joint witnesses**: exact quadratic witness
  `exactQuadratic_satisfies_A3_exact_and_A4` and genuinely non-quadratic trigonometric-perturbed
  witness `exists_nonquadratic_multiobjective_local_witness` (`L_vec = fun _ ↦ 1 / 10 > 0`,
  non-constant Hessian, `x₀ ≠ x₁`, non-critical initial iterate `x₁`, non-stationary step
  `tr.x 2 ≠ tr.x 1`, and joint satisfaction of all standing and local assumptions).

## Main declarations

- `Papers.arxiv_2506_08181.local_superlinear_bounds`,
  `Papers.arxiv_2506_08181.local_superlinear_rate`,
  `Papers.arxiv_2506_08181.tendsto_div_norm_sub_limit_zero`
- `Papers.arxiv_2506_08181.local_quadratic_convergence`
- `Papers.arxiv_2506_08181.exactQuadratic_satisfies_A3_exact_and_A4`,
  `Papers.arxiv_2506_08181.nonquadLocalObj`,
  `Papers.arxiv_2506_08181.hasLipschitzHessian_nonquadLocalObj`,
  `Papers.arxiv_2506_08181.hasLowerBound_nonquadLocalObj`,
  `Papers.arxiv_2506_08181.nonquadLocalConfig`,
  `Papers.arxiv_2506_08181.exists_nonquadratic_multiobjective_local_witness`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`,
Subsection 3.2 `\label{sec:local}`, lines 852–948; note the shared SIAM `[theorem]` counter across
Section 3):
- Theorem 3.7 (`\label{theorem:superlinearconvergence}`, lines 852–920):
  `local_superlinear_bounds`, `local_superlinear_rate`, `tendsto_div_norm_sub_limit_zero`.
- Theorem 3.8 (`\label{Theorem:quadraticConvergence}`,
  lines 927–948): `local_quadratic_convergence`.

## Formalization Notes

None in Theorems 3.7–3.8; see `README.md#formalization-notes` (Item 1) regarding **(A3)** for
`t₀ > 1`.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient ContDiff

section SuperlinearAndQuadraticRates

/-- Coupled tail error bounds around the limit point `xStar`: under `HasLipschitzHessian`,
`HasLowerBound`, `HasLevelSetStrongHessian`, and `HasLocalInexactCondition` with `tr.x → xStar`,
there exist constants `C₁, C₂, C₃ > 0` and an index `t₂ ≥ max t₀ 2` such that for all `t ≥ t₂`:
1. `‖tr.x (t + 1) - xStar‖ ≤ C₁ * ‖tr.gSeq (t + 1)‖`,
2. `‖tr.gTildeSeq t‖ ≤ C₂ * min ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - xStar‖`,
3. `‖tr.x (t + 1) - xStar‖ ≤ C₃ * ‖tr.gSeq t‖ * ‖tr.x t - xStar‖`. -/
theorem local_superlinear_bounds {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {μ : ℝ} {t₀ : ℕ}
    (hA3 : HasLevelSetStrongHessian F tr.x tr.σ μ t₀) {ζ : ℝ}
    (hA4 : HasLocalInexactCondition tr ζ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto tr.x atTop (𝓝 xStar)) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∃ t₂ ≥ max t₀ 2, ∀ t ≥ t₂,
      ‖tr.x (t + 1) - xStar‖ ≤ C₁ * ‖tr.gSeq (t + 1)‖ ∧
        ‖tr.gTildeSeq t‖ ≤ C₂ * min ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - xStar‖ ∧
        ‖tr.x (t + 1) - xStar‖ ≤ C₃ * ‖tr.gSeq t‖ * ‖tr.x t - xStar‖ := by
  let L := maxLipschitzConst L_vec
  have hL_nn : 0 ≤ L := maxLipschitzConst_nonneg hF.nonneg
  have hμ := (hasLevelSetStrongHessian_iff.mp hA3).1
  have hA4' := hasLocalInexactCondition_iff.mp hA4
  have hζ := hA4'.1
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  obtain ⟨t₁, ht₁_ge, hstep, _, hhalf⟩ := local_step_and_quad_decrease hF hB tr hA3 hA4
  let C₁ : ℝ := 8 / μ
  have hC₁_pos : 0 < C₁ := by positivity
  have hbound1 : ∀ t ≥ t₁, ‖tr.x (t + 1) - xStar‖ ≤ C₁ * ‖tr.gSeq (t + 1)‖ := by
    intro t ht
    have hg_pow : ∀ l : ℕ, ‖tr.gSeq (t + 1 + l)‖ ≤ (1 / 2 : ℝ) ^ l * ‖tr.gSeq (t + 1)‖ := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        calc
          ‖tr.gSeq (t + 1 + (l + 1))‖ = ‖tr.gSeq (t + 1 + l + 1)‖ := by congr 1
          _ ≤ (1 / 2 : ℝ) * ‖tr.gSeq (t + 1 + l)‖ := hhalf (t + 1 + l) (by omega)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l * ‖tr.gSeq (t + 1)‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (l + 1) * ‖tr.gSeq (t + 1)‖ := by ring
    have htail_le : ∀ s ≥ t + 1, ‖tr.x (s + 1) - tr.x (t + 1)‖ ≤ C₁ * ‖tr.gSeq (t + 1)‖ := by
      intro s hs
      have htri : ‖tr.x (s + 1) - tr.x (t + 1)‖ ≤
          ∑ k ∈ Finset.Ico (t + 1) (s + 1), ‖tr.x (k + 1) - tr.x k‖ := by
        have hIco : ∀ r : ℕ, t + 1 ≤ r →
            ∑ k ∈ Finset.Ico (t + 1) r, (tr.x (k + 1) - tr.x k) = tr.x r - tr.x (t + 1) := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base => simp
          | succ u hu ihu =>
            rw [Finset.sum_Ico_succ_top hu, ihu]
            abel
        rw [← hIco (s + 1) (by omega)]
        exact norm_sum_le _ _
      have hdx_k : ∀ k ∈ Finset.Ico (t + 1) (s + 1),
          ‖tr.x (k + 1) - tr.x k‖ ≤ (4 / μ : ℝ) * ‖tr.gSeq k‖ := fun k hk ↦ by
        have hk_ge : t₁ ≤ k := by simp only [Finset.mem_Ico] at hk; omega
        have hk2 : 2 ≤ k := le_trans (le_max_right t₀ 2) (ht₁_ge.trans hk_ge)
        rcases tr.lam_mem_simplex hk2 with ⟨hnn, hsum⟩
        rw [tr.gSeq_apply]
        exact hstep k hk_ge (tr.lam k) hnn hsum
      have hsum_g :
          ∑ k ∈ Finset.Ico (t + 1) (s + 1), (4 / μ : ℝ) * ‖tr.gSeq k‖ ≤ C₁ * ‖tr.gSeq (t + 1)‖ := by
        have hshift : ∑ k ∈ Finset.Ico (t + 1) (s + 1), ‖tr.gSeq k‖ =
            ∑ l ∈ Finset.range (s - t), ‖tr.gSeq (t + 1 + l)‖ := by
          refine Finset.sum_bij (fun k _ ↦ k - (t + 1)) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
            omega
          · intro k₁ hk₁ k₂ hk₂ heq
            simp only [Finset.mem_Ico] at hk₁ hk₂
            omega
          · intro l hl
            refine ⟨t + 1 + l, ?_, by omega⟩
            simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢
            omega
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            rw [Nat.add_sub_cancel' hk.1]
        have hgeo : ∑ l ∈ Finset.range (s - t), (1 / 2 : ℝ) ^ l ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s - t) := by positivity
          have hdiv : ((1 / 2 : ℝ) ^ (s - t) - 1) / ((1 / 2 : ℝ) - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (s - t) := by ring
          linarith
        calc
          ∑ k ∈ Finset.Ico (t + 1) (s + 1), (4 / μ : ℝ) * ‖tr.gSeq k‖
              = (4 / μ : ℝ) * ∑ k ∈ Finset.Ico (t + 1) (s + 1), ‖tr.gSeq k‖ :=
                (Finset.mul_sum _ _ _).symm
          _ = (4 / μ : ℝ) * ∑ l ∈ Finset.range (s - t), ‖tr.gSeq (t + 1 + l)‖ := by rw [hshift]
          _ ≤ (4 / μ : ℝ) * ∑ l ∈ Finset.range (s - t), (1 / 2 : ℝ) ^ l * ‖tr.gSeq (t + 1)‖ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hg_pow l) (by positivity)
          _ = (4 / μ : ℝ) *
                ((∑ l ∈ Finset.range (s - t), (1 / 2 : ℝ) ^ l) * ‖tr.gSeq (t + 1)‖) := by
              rw [Finset.sum_mul]
          _ ≤ (4 / μ : ℝ) * (2 * ‖tr.gSeq (t + 1)‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeo (norm_nonneg _))
                (by positivity)
          _ = C₁ * ‖tr.gSeq (t + 1)‖ := by simp only [C₁]; ring
      exact htri.trans ((Finset.sum_le_sum hdx_k).trans hsum_g)
    have htend_norm :
        Tendsto (fun s : ℕ ↦ ‖tr.x (s + 1) - tr.x (t + 1)‖) atTop (𝓝 ‖xStar - tr.x (t + 1)‖) :=
      ((hx_lim.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).norm
    have hle := le_of_tendsto htend_norm (eventually_atTop.mpr ⟨t + 1, htail_le⟩)
    rwa [norm_sub_rev] at hle
  have hhess_bd :
      ∃ Λ : ℝ, 0 < Λ ∧ ∀ t ≥ 1, ∀ j : Fin m, ‖tr.hTrial t (tr.iAcc t) j‖ ≤ Λ := by
    have hbd_x : ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℕ, ‖tr.x t - tr.x 0‖ ≤ R := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_lim 1 zero_lt_one
      have htail : ∀ t ≥ N, ‖tr.x t - tr.x 0‖ ≤ 1 + ‖xStar - tr.x 0‖ := fun t ht ↦ by
        have hd : ‖tr.x t - xStar‖ < 1 := by
          have hb := hN t ht
          rwa [dist_eq_norm] at hb
        calc
          ‖tr.x t - tr.x 0‖ = ‖(tr.x t - xStar) + (xStar - tr.x 0)‖ := by congr 1; abel
          _ ≤ ‖tr.x t - xStar‖ + ‖xStar - tr.x 0‖ := norm_add_le _ _
          _ ≤ 1 + ‖xStar - tr.x 0‖ := add_le_add hd.le le_rfl
      let M_init : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun t ↦ ‖tr.x t - tr.x 0‖
      refine ⟨max M_init (1 + ‖xStar - tr.x 0‖), le_max_of_le_right (by positivity), fun t ↦ ?_⟩
      by_cases ht : t < N + 1
      · exact (Finset.le_sup' (fun k ↦ ‖tr.x k - tr.x 0‖) (Finset.mem_range.mpr ht)).trans
          (le_max_left _ _)
      · exact (htail t (by omega)).trans (le_max_right _ _)
    obtain ⟨R, hR_nn, hR_bd⟩ := hbd_x
    let M0 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖hessianOp (fun y ↦ F y j) (tr.x 0)‖
    have hM0_bd : ∀ j : Fin m, ‖hessianOp (fun y ↦ F y j) (tr.x 0)‖ ≤ M0 := fun j ↦
      Finset.le_sup' (fun j : Fin m ↦ ‖hessianOp (fun y ↦ F y j) (tr.x 0)‖) (Finset.mem_univ j)
    have hbd_res : ∃ M_res : ℝ, 0 ≤ M_res ∧ ∀ t ≥ 1, ∀ j : Fin m,
        ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ ≤ M_res := by
      obtain ⟨N_dx, hN_dx⟩ :=
        Metric.tendsto_atTop.mp (tendsto_norm_step_zero hF hB tr) 1 zero_lt_one
      have hdx_bd : ∃ R_dx : ℝ, 0 ≤ R_dx ∧ ∀ t : ℕ, ‖tr.x t - tr.x (t - 1)‖ ≤ R_dx := by
        let M_dx := (Finset.range (N_dx + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N_dx)⟩ fun t ↦ ‖tr.x t - tr.x (t - 1)‖
        refine ⟨max M_dx 1, le_max_of_le_right zero_le_one, fun t ↦ ?_⟩
        by_cases ht : t < N_dx + 1
        · exact (Finset.le_sup' (fun k ↦ ‖tr.x k - tr.x (k - 1)‖)
            (Finset.mem_range.mpr ht)).trans (le_max_left _ _)
        · have hd := hN_dx t (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
          exact hd.le.trans (le_max_right _ _)
      obtain ⟨R_dx, hRdx_nn, hRdx_bd⟩ := hdx_bd
      refine ⟨cfg.α * cfg.κHBar * R_dx,
        mul_nonneg (mul_nonneg hα_pos.le cfg.hκH) hRdx_nn, fun t ht j ↦ ?_⟩
      have hi_ge := (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht)).1
      have hH_res := (hA4'.2 t ht (tr.iAcc t) le_rfl hi_ge).2 j
      exact hH_res.trans (mul_le_mul (kappaHBar_div_zpow_le cfg (tr.iAcc t))
        ((min_le_left _ _).trans (hRdx_bd t)) (by positivity) (mul_nonneg hα_pos.le cfg.hκH))
    obtain ⟨M_res, hMres_nn, hMres_bd⟩ := hbd_res
    have hM0_nn : 0 ≤ M0 := (norm_nonneg _).trans (hM0_bd ⟨0, NeZero.pos m⟩)
    refine ⟨M0 + L * R + M_res + 1, by positivity, fun t ht j ↦ ?_⟩
    have hsplit : tr.hTrial t (tr.iAcc t) j = hessianOp (fun y ↦ F y j) (tr.x 0) +
        (hessianOp (fun y ↦ F y j) (tr.x t) - hessianOp (fun y ↦ F y j) (tr.x 0)) -
        hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j := by
      rw [hessResidual_def]
      abel
    have hlip : ‖hessianOp (fun y ↦ F y j) (tr.x t) - hessianOp (fun y ↦ F y j) (tr.x 0)‖ ≤
        L * ‖tr.x t - tr.x 0‖ :=
      (hF.lipschitz j (tr.x t) (tr.x 0)).trans
        (mul_le_mul_of_nonneg_right (le_maxLipschitzConst L_vec j) (norm_nonneg _))
    calc
      ‖tr.hTrial t (tr.iAcc t) j‖
          ≤ ‖hessianOp (fun y ↦ F y j) (tr.x 0) +
              (hessianOp (fun y ↦ F y j) (tr.x t) - hessianOp (fun y ↦ F y j) (tr.x 0))‖ +
            ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ := by
              rw [hsplit]
              exact norm_sub_le _ _
      _ ≤ ‖hessianOp (fun y ↦ F y j) (tr.x 0)‖ +
            ‖hessianOp (fun y ↦ F y j) (tr.x t) - hessianOp (fun y ↦ F y j) (tr.x 0)‖ +
            ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ M0 + L * R + M_res := by
          gcongr
          · exact hM0_bd j
          · exact hlip.trans (mul_le_mul_of_nonneg_left (hR_bd t) hL_nn)
          · exact hMres_bd t ht j
      _ ≤ M0 + L * R + M_res + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨Λ, hΛ_pos, hΛ_bd⟩ := hhess_bd
  obtain ⟨N_dx, hN_dx⟩ := Metric.tendsto_atTop.mp (tendsto_norm_step_zero hF hB tr) 1 zero_lt_one
  let t1a : ℕ := max t₁ N_dx
  let C₂_tilde : ℝ := Λ + cfg.α * sigmaMax cfg L + cfg.θ
  have hC₂_tilde_pos : 0 < C₂_tilde := by
    have := sigmaMax_pos cfg hL_nn
    have := cfg.hθ
    positivity
  have hgtilde_dx : ∀ t ≥ t1a, ‖tr.gTildeSeq t‖ ≤ C₂_tilde * ‖tr.x (t + 1) - tr.x t‖ := by
    intro t ht
    have ht_t1 : t₁ ≤ t := (le_max_left t₁ N_dx).trans ht
    have ht2 : 2 ≤ t := le_trans (le_max_right t₀ 2) (ht₁_ge.trans ht_t1)
    have ht1 : 1 ≤ t := by omega
    rcases isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1) with ⟨hi_ge, _, _, hkkt⟩
    have hkkt' := isApproxKKTPair_iff.mp hkkt
    rcases hA4'.2 t ht1 (tr.iAcc t) le_rfl hi_ge with ⟨hg_ex, _⟩
    have hdx_lt1 : ‖tr.x (t + 1) - tr.x t‖ ≤ 1 := by
      have hd := hN_dx (t + 1) (by have := le_max_right t₁ N_dx; omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Nat.add_sub_cancel] at hd
      exact hd.le
    have hgrad_m : ∀ j : Fin m,
        gradient (cubicModelComp (tr.gTrial t (tr.iAcc t)) (tr.hTrial t (tr.iAcc t))
            (tr.x t) (cfg.α ^ tr.iAcc t * tr.σ t) j) (tr.x (t + 1)) =
          gradient (fun y ↦ F y j) (tr.x t) +
            (1 / 2 : ℝ) • (tr.hTrial t (tr.iAcc t) j + (tr.hTrial t (tr.iAcc t) j).adjoint)
              (tr.x (t + 1) - tr.x t) +
            ((cfg.α ^ tr.iAcc t * tr.σ t) / 2 * ‖tr.x (t + 1) - tr.x t‖) •
              (tr.x (t + 1) - tr.x t) := fun j ↦ by
      rw [← hg_ex j]
      exact (hasGradientAt_cubicModelComp (tr.gTrial t (tr.iAcc t)) (tr.hTrial t (tr.iAcc t))
        (tr.x t) (cfg.α ^ tr.iAcc t * tr.σ t) j (tr.x (t + 1))).gradient
    have hkkt_sum := hkkt'.2.2.2
    rw [← tr.hx_next t ht1, ← tr.hlam_next t ht1] at hkkt_sum
    rcases tr.lam_mem_simplex (by omega : 2 ≤ t + 1) with ⟨hlam_nn, hlam_sum⟩
    let dx := tr.x (t + 1) - tr.x t
    let symPart : EuclideanSpace ℝ (Fin n) := ∑ j : Fin m, tr.lam (t + 1) j •
      ((1 / 2 : ℝ) • (tr.hTrial t (tr.iAcc t) j + (tr.hTrial t (tr.iAcc t) j).adjoint) dx)
    let cubPart : EuclideanSpace ℝ (Fin n) :=
      ∑ j : Fin m, tr.lam (t + 1) j • (((cfg.α ^ tr.iAcc t * tr.σ t) / 2 * ‖dx‖) • dx)
    have hsplit :
        ∑ j : Fin m, tr.lam (t + 1) j •
            gradient (cubicModelComp (tr.gTrial t (tr.iAcc t)) (tr.hTrial t (tr.iAcc t))
              (tr.x t) (cfg.α ^ tr.iAcc t * tr.σ t) j) (tr.x (t + 1)) =
          tr.gTildeSeq t + symPart + cubPart := by
      rw [tr.gTildeSeq_apply]
      dsimp only [symPart, cubPart, dx]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgrad_m j, smul_add, smul_add]
    have hsym_bd : ‖symPart‖ ≤ Λ * ‖dx‖ := by
      have hterm : ∀ j : Fin m,
          ‖(1 / 2 : ℝ) • (tr.hTrial t (tr.iAcc t) j + (tr.hTrial t (tr.iAcc t) j).adjoint) dx‖ ≤
            Λ * ‖dx‖ := fun j ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), add_apply]
        have h1 : ‖tr.hTrial t (tr.iAcc t) j dx‖ ≤ Λ * ‖dx‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hΛ_bd t ht1 j) (norm_nonneg _))
        have h2 : ‖(tr.hTrial t (tr.iAcc t) j).adjoint dx‖ ≤ Λ * ‖dx‖ := by
          have hadj : ‖(tr.hTrial t (tr.iAcc t) j).adjoint‖ = ‖tr.hTrial t (tr.iAcc t) j‖ :=
            ContinuousLinearMap.adjoint.norm_map _
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hadj ▸ hΛ_bd t ht1 j) (norm_nonneg _))
        linarith [norm_add_le (tr.hTrial t (tr.iAcc t) j dx)
          ((tr.hTrial t (tr.iAcc t) j).adjoint dx)]
      calc
        ‖symPart‖ ≤ ∑ j : Fin m, ‖tr.lam (t + 1) j • ((1 / 2 : ℝ) •
            (tr.hTrial t (tr.iAcc t) j + (tr.hTrial t (tr.iAcc t) j).adjoint) dx)‖ :=
          norm_sum_le _ _
        _ = ∑ j : Fin m, tr.lam (t + 1) j * ‖(1 / 2 : ℝ) •
            (tr.hTrial t (tr.iAcc t) j + (tr.hTrial t (tr.iAcc t) j).adjoint) dx‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hlam_nn j)]
        _ ≤ ∑ j : Fin m, tr.lam (t + 1) j * (Λ * ‖dx‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (hlam_nn j)
        _ = Λ * ‖dx‖ := by rw [← Finset.sum_mul, hlam_sum, one_mul]
    have hcub_bd : ‖cubPart‖ ≤ (cfg.α * sigmaMax cfg L / 2 : ℝ) * ‖dx‖ ^ 2 := by
      have hpow_i := tr.pow_iAcc_mul_sigma_eq ht1
      have hσ_le := sigma_le_sigmaMax hF tr (t + 1) (by omega)
      have hcub_eq : cubPart = (((cfg.α ^ tr.iAcc t * tr.σ t) / 2 * ‖dx‖) • dx) := by
        simp only [cubPart, ← Finset.sum_smul, hlam_sum, one_smul]
      rw [hcub_eq, norm_smul, Real.norm_of_nonneg (by have := (sigma_pos tr ht1).le; positivity)]
      have hle_sig : cfg.α ^ tr.iAcc t * tr.σ t ≤ cfg.α * sigmaMax cfg L := by
        rw [hpow_i]
        exact mul_le_mul_of_nonneg_left hσ_le hα_pos.le
      calc
        cfg.α ^ tr.iAcc t * tr.σ t / 2 * ‖dx‖ * ‖dx‖
            = (cfg.α ^ tr.iAcc t * tr.σ t / 2) * ‖dx‖ ^ 2 := by ring
        _ ≤ (cfg.α * sigmaMax cfg L / 2) * ‖dx‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_sig (by norm_num))
            (sq_nonneg _)
    have htri : ‖tr.gTildeSeq t‖ ≤
        ‖tr.gTildeSeq t + symPart + cubPart‖ + ‖symPart‖ + ‖cubPart‖ := by
      have h1 : tr.gTildeSeq t = (tr.gTildeSeq t + symPart + cubPart) - (symPart + cubPart) := by
        abel
      calc
        ‖tr.gTildeSeq t‖
            ≤ ‖tr.gTildeSeq t + symPart + cubPart‖ + ‖symPart + cubPart‖ := by
              conv_lhs => rw [h1]
              exact norm_sub_le _ _
        _ ≤ ‖tr.gTildeSeq t + symPart + cubPart‖ + ‖symPart‖ + ‖cubPart‖ := by
            linarith [norm_add_le symPart cubPart]
    rw [hsplit] at hkkt_sum
    have hsq_le : ‖dx‖ ^ 2 ≤ ‖dx‖ := by
      calc
        ‖dx‖ ^ 2 = ‖dx‖ * ‖dx‖ := sq _
        _ ≤ 1 * ‖dx‖ := mul_le_mul_of_nonneg_right hdx_lt1 (norm_nonneg _)
        _ = ‖dx‖ := one_mul _
    calc
      ‖tr.gTildeSeq t‖
          ≤ cfg.θ * ‖dx‖ ^ 2 + Λ * ‖dx‖ + (cfg.α * sigmaMax cfg L / 2) * ‖dx‖ ^ 2 := by linarith
      _ ≤ cfg.θ * ‖dx‖ ^ 2 + Λ * ‖dx‖ + (cfg.α * sigmaMax cfg L) * ‖dx‖ ^ 2 := by
          have h0 : 0 ≤ (cfg.α * sigmaMax cfg L / 2) * ‖dx‖ ^ 2 := by
            have := sigmaMax_pos cfg hL_nn
            positivity
          linarith
      _ = Λ * ‖dx‖ + (cfg.α * sigmaMax cfg L + cfg.θ) * ‖dx‖ ^ 2 := by ring
      _ ≤ Λ * ‖dx‖ + (cfg.α * sigmaMax cfg L + cfg.θ) * ‖dx‖ := by
          have hnn : 0 ≤ cfg.α * sigmaMax cfg L + cfg.θ := by
            have := sigmaMax_pos cfg hL_nn
            have := cfg.hθ
            positivity
          gcongr
      _ = C₂_tilde * ‖dx‖ := by simp only [C₂_tilde]; ring
  let C₁_tilde : ℝ := localC cfg L μ ζ
  have hC₁_tilde_pos : 0 < C₁_tilde := localC_pos cfg hL_nn hμ hζ
  have hg_succ_tilde : ∀ t ≥ t₁,
      ‖tr.gSeq (t + 1)‖ ≤ C₁_tilde * ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖ := by
    intro t ht
    have ht2 : 2 ≤ t := le_trans (le_max_right t₀ 2) (ht₁_ge.trans ht)
    have ht1 : 1 ≤ t := by omega
    have hi_ge := (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1)).1
    rcases hA4'.2 t ht1 (tr.iAcc t) le_rfl hi_ge with ⟨hg_ex, hH_res⟩
    have hH_bd : ∀ j : Fin m, ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ ≤
        cfg.α * cfg.κHBar * ζ * ‖tr.gSeq t‖ := fun j ↦ by
      calc
        ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖
            ≤ cfg.κHBar / cfg.α ^ ((tr.iAcc t : ℤ) - 1) *
                min ‖tr.x t - tr.x (t - 1)‖ (ζ * ‖tr.gSeq t‖) := hH_res j
        _ ≤ (cfg.α * cfg.κHBar) * (ζ * ‖tr.gSeq t‖) :=
            mul_le_mul (kappaHBar_div_zpow_le cfg (tr.iAcc t)) (min_le_right _ _)
              (by positivity) (mul_nonneg hα_pos.le cfg.hκH)
        _ = cfg.α * cfg.κHBar * ζ * ‖tr.gSeq t‖ := by ring
    have hlem := tr.norm_gSeq_succ_le_of_exact_grad hF ht1 hg_ex hH_bd
    rcases tr.lam_mem_simplex (by omega : 2 ≤ t + 1) with ⟨hlam_next_nn, hlam_next_sum⟩
    have hdx_tilde : ‖tr.x (t + 1) - tr.x t‖ ≤ (4 / μ : ℝ) * ‖tr.gTildeSeq t‖ := by
      rw [tr.gTildeSeq_apply]
      exact hstep t ht (tr.lam (t + 1)) hlam_next_nn hlam_next_sum
    rcases tr.lam_mem_simplex ht2 with ⟨hlam_nn, hlam_sum⟩
    have hdx_g : ‖tr.x (t + 1) - tr.x t‖ ≤ (4 / μ : ℝ) * ‖tr.gSeq t‖ := by
      rw [tr.gSeq_apply]
      exact hstep t ht (tr.lam t) hlam_nn hlam_sum
    have hprod : ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤
        ((4 / μ : ℝ) * ‖tr.gTildeSeq t‖) * ((4 / μ : ℝ) * ‖tr.gSeq t‖) := by
      rw [sq]
      exact mul_le_mul hdx_tilde hdx_g (norm_nonneg _) (by positivity)
    have hcoef_nn : 0 ≤ (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / 2 := by
      have := sigmaMax_pos cfg hL_nn
      have := cfg.hθ
      positivity
    have hterm1 :
        ((L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / 2 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤
          (8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 : ℝ) *
            ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖ :=
      (mul_le_mul_of_nonneg_left hprod hcoef_nn).trans_eq (by ring)
    have hterm2 : cfg.α * cfg.κHBar * ζ * ‖tr.gSeq t‖ * ‖tr.x (t + 1) - tr.x t‖ ≤
        (4 * cfg.α * cfg.κHBar * ζ / μ : ℝ) * ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖ :=
      (mul_le_mul_of_nonneg_left hdx_tilde
        (mul_nonneg (mul_nonneg (mul_nonneg hα_pos.le cfg.hκH) hζ.le)
          (norm_nonneg (tr.gSeq t)))).trans_eq (by ring)
    have hsum_C1 :
        (8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 : ℝ) *
              ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖ +
            (4 * cfg.α * cfg.κHBar * ζ / μ : ℝ) * ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖ =
          C₁_tilde * ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖ := by
      simp only [C₁_tilde, localC_apply]
      ring
    linarith
  obtain ⟨N_g, hN_g⟩ := Metric.tendsto_atTop.mp (tr.tendsto_norm_gSeq_zero hF hB)
    (1 / (2 * C₂_tilde * C₁ * C₁_tilde)) (by positivity)
  let t₂ : ℕ := max t1a N_g
  let C₂ : ℝ := max C₂_tilde (2 * C₂_tilde)
  let C₃ : ℝ := C₁ * C₁_tilde * C₂
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hC₂_tilde_pos (le_max_left _ _)
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨C₁, C₂, C₃, hC₁_pos, hC₂_pos, hC₃_pos, t₂,
    le_trans ht₁_ge (le_trans (le_max_left _ _) (le_max_left _ _)), fun t ht ↦ ?_⟩
  have ht_t1 : t₁ ≤ t := le_trans (le_max_left _ _) ((le_max_left _ _).trans ht)
  have ht_t1a : t1a ≤ t := (le_max_left _ _).trans ht
  have ht_Ng : N_g ≤ t := (le_max_right _ _).trans ht
  have hb1 := hbound1 t ht_t1
  have hg_lt : ‖tr.gSeq t‖ ≤ 1 / (2 * C₂_tilde * C₁ * C₁_tilde) := by
    have hd := hN_g t ht_Ng
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    exact hd.le
  have hgt_dx := hgtilde_dx t ht_t1a
  have hgt_succ := hg_succ_tilde t ht_t1
  have htri_x : (1 / (2 * C₂_tilde) : ℝ) * ‖tr.gTildeSeq t‖ ≤ ‖tr.x t - xStar‖ := by
    have htri : ‖tr.x (t + 1) - tr.x t‖ ≤ ‖tr.x t - xStar‖ + ‖tr.x (t + 1) - xStar‖ := by
      have h : tr.x (t + 1) - tr.x t = (tr.x (t + 1) - xStar) - (tr.x t - xStar) := by abel
      rw [h]
      linarith [norm_sub_le (tr.x (t + 1) - xStar) (tr.x t - xStar)]
    have hdx_lb : (1 / C₂_tilde : ℝ) * ‖tr.gTildeSeq t‖ ≤ ‖tr.x (t + 1) - tr.x t‖ := by
      rw [one_div_mul_eq_div, div_le_iff₀ hC₂_tilde_pos]
      linarith
    have hC1_bd : C₁ * C₁_tilde * ‖tr.gSeq t‖ ≤ 1 / (2 * C₂_tilde) := by
      calc
        C₁ * C₁_tilde * ‖tr.gSeq t‖
            ≤ C₁ * C₁_tilde * (1 / (2 * C₂_tilde * C₁ * C₁_tilde)) :=
              mul_le_mul_of_nonneg_left hg_lt (by positivity)
        _ = 1 / (2 * C₂_tilde) := by
            field_simp [hC₁_pos.ne', hC₁_tilde_pos.ne', hC₂_tilde_pos.ne']
    have h2 : C₁ * ‖tr.gSeq (t + 1)‖ ≤ (1 / (2 * C₂_tilde) : ℝ) * ‖tr.gTildeSeq t‖ := by
      calc
        C₁ * ‖tr.gSeq (t + 1)‖
            ≤ C₁ * (C₁_tilde * ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖) :=
              mul_le_mul_of_nonneg_left hgt_succ hC₁_pos.le
        _ = (C₁ * C₁_tilde * ‖tr.gSeq t‖) * ‖tr.gTildeSeq t‖ := by ring
        _ ≤ (1 / (2 * C₂_tilde)) * ‖tr.gTildeSeq t‖ :=
            mul_le_mul_of_nonneg_right hC1_bd (norm_nonneg _)
    linarith [show (1 / C₂_tilde : ℝ) * ‖tr.gTildeSeq t‖ - (1 / (2 * C₂_tilde) : ℝ) *
        ‖tr.gTildeSeq t‖ = (1 / (2 * C₂_tilde) : ℝ) * ‖tr.gTildeSeq t‖ from by
      field_simp [hC₂_tilde_pos.ne']
      ring]
  have hgt_xStar : ‖tr.gTildeSeq t‖ ≤ (2 * C₂_tilde) * ‖tr.x t - xStar‖ := by
    have h := mul_le_mul_of_nonneg_left htri_x (by positivity : 0 ≤ 2 * C₂_tilde)
    have heq : (2 * C₂_tilde) * ((1 / (2 * C₂_tilde) : ℝ) * ‖tr.gTildeSeq t‖) =
        ‖tr.gTildeSeq t‖ := by field_simp [hC₂_tilde_pos.ne']
    linarith
  have hb2 : ‖tr.gTildeSeq t‖ ≤ C₂ * min ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - xStar‖ := by
    rw [mul_min_of_nonneg _ _ hC₂_pos.le]
    exact le_min (hgt_dx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (hgt_xStar.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hb3 : ‖tr.x (t + 1) - xStar‖ ≤ C₃ * ‖tr.gSeq t‖ * ‖tr.x t - xStar‖ := by
    calc
      ‖tr.x (t + 1) - xStar‖ ≤ C₁ * ‖tr.gSeq (t + 1)‖ := hb1
      _ ≤ C₁ * (C₁_tilde * ‖tr.gTildeSeq t‖ * ‖tr.gSeq t‖) :=
          mul_le_mul_of_nonneg_left hgt_succ hC₁_pos.le
      _ = C₁ * C₁_tilde * ‖tr.gSeq t‖ * ‖tr.gTildeSeq t‖ := by ring
      _ ≤ C₁ * C₁_tilde * ‖tr.gSeq t‖ * (C₂ * ‖tr.x t - xStar‖) :=
          mul_le_mul_of_nonneg_left
            (hb2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂_pos.le)) (by positivity)
      _ = C₃ * ‖tr.gSeq t‖ * ‖tr.x t - xStar‖ := by simp only [C₃]; ring
  exact ⟨hb1, hb2, hb3⟩

/-- Local superlinear convergence rate: under `HasLipschitzHessian`, `HasLowerBound`,
`HasLevelSetStrongHessian`, and `HasLocalInexactCondition` with `tr.x → xStar`, for every `ε > 0`,
eventually `‖tr.x (t + 1) - xStar‖ ≤ ε * ‖tr.x t - xStar‖`. -/
theorem local_superlinear_rate {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {μ : ℝ} {t₀ : ℕ}
    (hA3 : HasLevelSetStrongHessian F tr.x tr.σ μ t₀) {ζ : ℝ}
    (hA4 : HasLocalInexactCondition tr ζ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto tr.x atTop (𝓝 xStar)) :
    ∀ ε > 0, ∀ᶠ t : ℕ in atTop, ‖tr.x (t + 1) - xStar‖ ≤ ε * ‖tr.x t - xStar‖ := by
  obtain ⟨_, _, C₃, _, _, hC₃_pos, t₂, _, hbd⟩ := local_superlinear_bounds hF hB tr hA3 hA4 hx_lim
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tr.tendsto_norm_gSeq_zero hF hB)
    (ε / C₃) (div_pos hε hC₃_pos)
  refine eventually_atTop.mpr ⟨max t₂ N, fun t ht ↦ ?_⟩
  have hd := hN t ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
  have hmul : C₃ * ‖tr.gSeq t‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hd.le hC₃_pos.le).trans_eq (mul_div_cancel₀ _ hC₃_pos.ne')
  exact (hbd t ((le_max_left _ _).trans ht)).2.2.trans
    (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))

/-- Quotient form of local superlinear convergence for non-terminating iterate sequences
(`∀ t, tr.x t ≠ xStar`): `‖tr.x (t + 1) - xStar‖ / ‖tr.x t - xStar‖ → 0` as `t → ∞`. -/
theorem tendsto_div_norm_sub_limit_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {μ : ℝ} {t₀ : ℕ}
    (hA3 : HasLevelSetStrongHessian F tr.x tr.σ μ t₀) {ζ : ℝ}
    (hA4 : HasLocalInexactCondition tr ζ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto tr.x atTop (𝓝 xStar))
    (hne : ∀ t : ℕ, tr.x t ≠ xStar) :
    Tendsto (fun t : ℕ ↦ ‖tr.x (t + 1) - xStar‖ / ‖tr.x t - xStar‖) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (local_superlinear_rate hF hB tr hA3 hA4 hx_lim (ε / 2) (half_pos hε))
  refine ⟨N, fun t ht ↦ ?_⟩
  have hpos : 0 < ‖tr.x t - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne t))
  have hdiv : ‖tr.x (t + 1) - xStar‖ / ‖tr.x t - xStar‖ ≤ ε / 2 :=
    (div_le_iff₀ hpos).mpr (hN t ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
  exact hdiv.trans_lt (half_lt_self hε)

/-- Local quadratic convergence under exact gradient and Hessian evaluations: given
`HasLipschitzHessian`, `HasLowerBound`, `HasLevelSetStrongHessian`, and `HasExactDerivatives` with
`tr.x → xStar`, there exists `D > 0` such that eventually
`‖tr.x (t + 1) - xStar‖ ≤ D * ‖tr.x t - xStar‖ ^ 2`. -/
theorem local_quadratic_convergence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {μ : ℝ} {t₀ : ℕ}
    (hA3 : HasLevelSetStrongHessian F tr.x tr.σ μ t₀) (hex : HasExactDerivatives tr)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto tr.x atTop (𝓝 xStar)) :
    ∃ D > 0, ∀ᶠ t : ℕ in atTop, ‖tr.x (t + 1) - xStar‖ ≤ D * ‖tr.x t - xStar‖ ^ 2 := by
  let L := maxLipschitzConst L_vec
  have hL_nn : 0 ≤ L := maxLipschitzConst_nonneg hF.nonneg
  have hμ := (hasLevelSetStrongHessian_iff.mp hA3).1
  have hA4 := hex.to_hasLocalInexactCondition
  obtain ⟨t₁, ht₁_ge, hstep, _, _⟩ := local_step_and_quad_decrease hF hB tr hA3 hA4
  obtain ⟨C₁, C₂, _, hC₁_pos, hC₂_pos, _, t₂, _, hbd⟩ :=
    local_superlinear_bounds hF hB tr hA3 hA4 hx_lim
  let C_tilde : ℝ := 8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2
  have hC_tilde_pos : 0 < C_tilde := by
    have := sigmaMax_pos cfg hL_nn
    have := cfg.hα
    have := cfg.hθ
    positivity
  let D : ℝ := C₁ * C_tilde * C₂ ^ 2
  refine ⟨D, by positivity, eventually_atTop.mpr ⟨max t₁ t₂, fun t ht ↦ ?_⟩⟩
  have ht_t1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht_t2 : t₂ ≤ t := (le_max_right _ _).trans ht
  have ht2 : 2 ≤ t := le_trans (le_max_right t₀ 2) (ht₁_ge.trans ht_t1)
  have ht1 : 1 ≤ t := by omega
  have hi_ge := (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1)).1
  rcases hasExactDerivatives_iff.mp hex t ht1 (tr.iAcc t) le_rfl hi_ge with ⟨hg_ex, hH_ex⟩
  have hH0 : ∀ j : Fin m, ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ ≤ 0 := fun j ↦ by
    rw [hessResidual_def, hH_ex j, sub_self, norm_zero]
  have hlem := tr.norm_gSeq_succ_le_of_exact_grad hF ht1 hg_ex hH0
  rw [ zero_mul, add_zero] at hlem
  rcases tr.lam_mem_simplex (by omega : 2 ≤ t + 1) with ⟨hlam_nn, hlam_sum⟩
  have hdx_tilde : ‖tr.x (t + 1) - tr.x t‖ ≤ (4 / μ : ℝ) * ‖tr.gTildeSeq t‖ := by
    rw [tr.gTildeSeq_apply]
    exact hstep t ht_t1 (tr.lam (t + 1)) hlam_nn hlam_sum
  have hsq : ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤ (16 / μ ^ 2 : ℝ) * ‖tr.gTildeSeq t‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hdx_tilde 2
    refine hp.trans_eq ?_
    ring
  have hcoef_nn : 0 ≤ (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / 2 := by
    have := sigmaMax_pos cfg hL_nn
    have := cfg.hα
    have := cfg.hθ
    positivity
  have hg_sq : ‖tr.gSeq (t + 1)‖ ≤ C_tilde * ‖tr.gTildeSeq t‖ ^ 2 :=
    hlem.trans ((mul_le_mul_of_nonneg_left hsq hcoef_nn).trans_eq (by simp only [C_tilde]; ring))
  have hb1 := (hbd t ht_t2).1
  have hb2 := (hbd t ht_t2).2.1
  have hgt_sq : ‖tr.gTildeSeq t‖ ^ 2 ≤ C₂ ^ 2 * ‖tr.x t - xStar‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _)
      (hb2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂_pos.le)) 2
    rwa [mul_pow] at hp
  calc
    ‖tr.x (t + 1) - xStar‖ ≤ C₁ * ‖tr.gSeq (t + 1)‖ := hb1
    _ ≤ C₁ * (C_tilde * ‖tr.gTildeSeq t‖ ^ 2) := mul_le_mul_of_nonneg_left hg_sq hC₁_pos.le
    _ ≤ C₁ * (C_tilde * (C₂ ^ 2 * ‖tr.x t - xStar‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgt_sq hC_tilde_pos.le) hC₁_pos.le
    _ = D * ‖tr.x t - xStar‖ ^ 2 := by simp only [D]; ring

end SuperlinearAndQuadraticRates

section JointNonVacuityWitnesses

/-- `exactQuadraticMCRMTrace` satisfies both `HasPaperA3` and `HasLevelSetStrongHessian` at
`t₀ = 1` with strong convexity modulus `μ = 1`. -/
theorem exactQuadraticMCRMTrace_satisfies_A3 :
    HasPaperA3 exactQuadraticObj exactQuadraticMCRMTrace.x exactQuadraticConfig.x₀
      exactQuadraticConfig.x₁ exactQuadraticConfig.σ₁ 1 1 ∧
      HasLevelSetStrongHessian exactQuadraticObj exactQuadraticMCRMTrace.x
        exactQuadraticMCRMTrace.σ 1 1 := by
  have hA3_lit : HasPaperA3 exactQuadraticObj exactQuadraticMCRMTrace.x exactQuadraticConfig.x₀
      exactQuadraticConfig.x₁ exactQuadraticConfig.σ₁ 1 1 := by
    refine hasPaperA3_iff.mpr ⟨zero_lt_one, le_rfl, fun j y _ v ↦ ?_⟩
    rw [hessianOp_exactQuadraticObj]
    simp
  exact ⟨hA3_lit, hA3_lit.to_hasLevelSetStrongHessian_of_t0_eq_one exactQuadraticMCRMTrace⟩

/-- Joint non-vacuity witness on `exactQuadraticObj` and `exactQuadraticConfig` (`n = 2, m = 2`):
there exists a valid execution trace simultaneously satisfying `HasPaperA3` at `t₀ = 1` (`μ = 1`),
`HasLevelSetStrongHessian`, `HasExactDerivatives`, and `HasLocalInexactCondition`. -/
theorem exactQuadratic_satisfies_A3_exact_and_A4 :
    ∃ tr : MCRMTrace exactQuadraticObj exactQuadraticConfig,
      HasPaperA3 exactQuadraticObj tr.x exactQuadraticConfig.x₀
        exactQuadraticConfig.x₁ exactQuadraticConfig.σ₁ 1 1 ∧
      HasLevelSetStrongHessian exactQuadraticObj tr.x tr.σ 1 1 ∧
      HasExactDerivatives tr ∧
      HasLocalInexactCondition tr 1 := by
  have hα_pos : 0 < exactQuadraticConfig.α := zero_lt_one.trans exactQuadraticConfig.hα
  obtain ⟨tr, htr_deriv⟩ := exists_mcrmTrace_of_step11 hasLipschitzHessian_exactQuadraticObj
    exactQuadraticConfig
    (fun _ xc _ _ j ↦ gradient (fun y ↦ exactQuadraticObj y j) xc)
    (fun _ xc _ _ j ↦ hessianOp (fun y ↦ exactQuadraticObj y j) xc)
    (fun xp xc {_sc} _hsc i _hiσ ↦ by
      have hpow_pos : 0 ≤ exactQuadraticConfig.α ^ ((i : ℤ) - 1) := (zpow_pos hα_pos _).le
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · rw [gradResidual_def, sub_self, norm_zero]
        exact mul_nonneg (div_nonneg exactQuadraticConfig.hκG hpow_pos) (sq_nonneg _)
      · rw [hessResidual_def, sub_self, norm_zero]
        exact mul_nonneg (div_nonneg exactQuadraticConfig.hκH hpow_pos) (norm_nonneg _))
  have hA3_lit : HasPaperA3 exactQuadraticObj tr.x exactQuadraticConfig.x₀
      exactQuadraticConfig.x₁ exactQuadraticConfig.σ₁ 1 1 := by
    refine hasPaperA3_iff.mpr ⟨zero_lt_one, le_rfl, fun j y _ v ↦ ?_⟩
    rw [hessianOp_exactQuadraticObj]
    simp
  have hex : HasExactDerivatives tr := by
    rw [hasExactDerivatives_iff]
    intro t ht k _ _
    rcases htr_deriv t ht k with ⟨hg, hH⟩
    exact ⟨fun j ↦ congr_fun hg j, fun j ↦ congr_fun hH j⟩
  exact ⟨tr, hA3_lit, hA3_lit.to_hasLevelSetStrongHessian_of_t0_eq_one tr, hex,
    hex.to_hasLocalInexactCondition⟩

/-- Non-quadratic strongly convex bi-objective test map on `ℝ²` (`n = 2, m = 2`):
`F(y)_0 = (1 / 2) * ‖y‖ ^ 2 + (1 / 10) * cos(y_0)` and
`F(y)_1 = (1 / 2) * ‖y - e_0‖ ^ 2 + (1 / 10) * cos(y_1)`. -/
noncomputable def nonquadLocalObj (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℝ :=
  if j = 0 then (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 10 : ℝ) * Real.cos (y.ofLp 0)
  else (1 / 2 : ℝ) * ‖y - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 +
    (1 / 10 : ℝ) * Real.cos (y.ofLp 1)

/-- Definitional unfolding of `nonquadLocalObj`. -/
theorem nonquadLocalObj_def :
    nonquadLocalObj = fun (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) ↦
      if j = 0 then (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 10 : ℝ) * Real.cos (y.ofLp 0)
      else (1 / 2 : ℝ) * ‖y - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 +
        (1 / 10 : ℝ) * Real.cos (y.ofLp 1) := by
  rfl

/-- Evaluation formula for `nonquadLocalObj`. -/
@[simp, grind =]
theorem nonquadLocalObj_apply (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    nonquadLocalObj y j =
      if j = 0 then (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 10 : ℝ) * Real.cos (y.ofLp 0)
      else (1 / 2 : ℝ) * ‖y - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 +
        (1 / 10 : ℝ) * Real.cos (y.ofLp 1) := by
  rfl

/-- Coordinate projection `y ↦ y.ofLp i` on `EuclideanSpace ℝ (Fin 2)` equals `innerSL ℝ e_i`. -/
private theorem innerSL_single_apply_eq_ofLp (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y = y.ofLp i := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
    one_mul]

/-- Rank-one self-adjoint coordinate projection operator `v ↦ (v.ofLp i) • e_i` on
`EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def coordRankOneCLM (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight (EuclideanSpace.single i (1 : ℝ))

private theorem coordRankOneCLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordRankOneCLM i v = (v.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  simp [coordRankOneCLM, innerSL_single_apply_eq_ofLp]

private theorem norm_ofLp_le (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    |v.ofLp i| ≤ ‖v‖ := by
  have hcs := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) v
  have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul, he,
    one_mul] at hcs
  exact hcs

private theorem opNorm_coordRankOneCLM_le_one (i : Fin 2) :
    ‖coordRankOneCLM i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [coordRankOneCLM_apply, norm_smul, Real.norm_eq_abs, one_mul]
  have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  rw [he, mul_one]
  exact norm_ofLp_le i v

private theorem abs_cos_sub_cos_le_abs_sub (a b : ℝ) :
    |Real.cos a - Real.cos b| ≤ |a - b| := by
  have hmvt :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.cos) (C := 1)
      (fun s _ ↦ (Real.hasDerivAt_cos s).hasDerivWithinAt)
      (fun s _ ↦ by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one s)
      (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private theorem hasFDerivAt_cos_coord (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * Real.cos (z.ofLp i))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((-(1 / 10 : ℝ) * Real.sin (y.ofLp i)) • EuclideanSpace.single i (1 : ℝ))) y := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * Real.cos (z.ofLp i)) =
      fun z ↦ (1 / 10 : ℝ) * Real.cos (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) z) := by
    ext z
    rw [innerSL_single_apply_eq_ofLp]
  rw [hfn]
  have hcos : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * Real.cos s)
      (-(1 / 10 : ℝ) * Real.sin (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y))
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y) := by
    convert (Real.hasDerivAt_cos (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y)).const_mul
      (1 / 10 : ℝ) using 1
    ring
  have hcomp := hcos.comp_hasFDerivAt y (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  rw [smul_apply, innerSL_single_apply_eq_ofLp, innerSL_single_apply_eq_ofLp,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul, smul_eq_mul]

private theorem hasFDerivAt_grad_cos_coord (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (-(1 / 10 : ℝ) * Real.sin (z.ofLp i)) • EuclideanSpace.single i (1 : ℝ))
      ((-(1 / 10 : ℝ) * Real.cos (y.ofLp i)) • coordRankOneCLM i) y := by
  have hfn :
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (-(1 / 10 : ℝ) * Real.sin (z.ofLp i)) • EuclideanSpace.single i (1 : ℝ)) =
      fun z ↦ (-(1 / 10 : ℝ) * Real.sin (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) z)) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext z
    rw [innerSL_single_apply_eq_ofLp]
  rw [hfn]
  have hsin : HasDerivAt (fun s : ℝ ↦ -(1 / 10 : ℝ) * Real.sin s)
      (-(1 / 10 : ℝ) * Real.cos (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y))
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y) := by
    convert (Real.hasDerivAt_sin (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y)).const_mul
      (-(1 / 10 : ℝ)) using 1
  have hsc := hsin.comp_hasFDerivAt y (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  refine (hsc.smul_const (EuclideanSpace.single i (1 : ℝ))).congr_fderiv ?_
  ext v k
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, coordRankOneCLM,
    innerSL_single_apply_eq_ofLp, smul_smul, smul_eq_mul]

private theorem fin_two_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

/-- Explicit Fréchet gradient of `nonquadLocalObj · j` at `y`. -/
theorem hasGradientAt_nonquadLocalObj (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasGradientAt (fun z ↦ nonquadLocalObj z j)
      (if j = 0 then
          y + (-(1 / 10 : ℝ) * Real.sin (y.ofLp 0)) • EuclideanSpace.single 0 (1 : ℝ)
       else
          (y - EuclideanSpace.single 0 (1 : ℝ)) +
            (-(1 / 10 : ℝ) * Real.sin (y.ofLp 1)) • EuclideanSpace.single 1 (1 : ℝ)) y := by
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hasGradientAt_iff_hasFDerivAt, map_add]
    have hfn : (fun z ↦ nonquadLocalObj z 0) =
        fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 10 : ℝ) * Real.cos (z.ofLp 0) := by
      ext z
      simp [nonquadLocalObj_apply]
    rw [hfn]
    have hq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y) y := by
      refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    exact hq.add (hasFDerivAt_cos_coord 0 y)
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hasGradientAt_iff_hasFDerivAt, map_add]
    have hfn : (fun z ↦ nonquadLocalObj z 1) =
        fun z ↦ (1 / 2 : ℝ) * ‖z - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 +
          (1 / 10 : ℝ) * Real.cos (z.ofLp 1) := by
      ext z
      simp [nonquadLocalObj_apply, hne]
    rw [hfn]
    have hq : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * ‖z - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (y - EuclideanSpace.single 0 (1 : ℝ))) y := by
      have hsub :
          HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - EuclideanSpace.single 0 (1 : ℝ))
            (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const _
      have hc := ((hasStrictFDerivAt_norm_sq
        (y - EuclideanSpace.single 0 (1 : ℝ))).hasFDerivAt.comp y hsub).const_mul (1 / 2 : ℝ)
      refine hc.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    exact hq.add (hasFDerivAt_cos_coord 1 y)

/-- Explicit `hessianOp` of `nonquadLocalObj · j` at `y`. -/
theorem hessianOp_nonquadLocalObj (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    hessianOp (fun z ↦ nonquadLocalObj z j) y =
      ContinuousLinearMap.id ℝ _ +
        (-(1 / 10 : ℝ) * Real.cos (y.ofLp j)) •
          ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).smulRight
            (EuclideanSpace.single j (1 : ℝ))) := by
  have hgrad_eq : gradient (fun w ↦ nonquadLocalObj w j) = fun z ↦
      if j = 0 then
        z + (-(1 / 10 : ℝ) * Real.sin (z.ofLp 0)) • EuclideanSpace.single 0 (1 : ℝ)
      else
        (z - EuclideanSpace.single 0 (1 : ℝ)) +
          (-(1 / 10 : ℝ) * Real.sin (z.ofLp 1)) • EuclideanSpace.single 1 (1 : ℝ) :=
    funext fun z ↦ (hasGradientAt_nonquadLocalObj z j).gradient
  rw [hessianOp_def, hgrad_eq]
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · simp only [↓reduceIte]
    exact ((hasFDerivAt_id y).add (hasFDerivAt_grad_cos_coord 0 y)).fderiv
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    exact (((hasFDerivAt_id y).sub_const _).add (hasFDerivAt_grad_cos_coord 1 y)).fderiv

/-- `HasLipschitzHessian` holds for `nonquadLocalObj` with strictly positive Lipschitz constants
`L_vec = fun _ ↦ 1 / 10`. -/
theorem hasLipschitzHessian_nonquadLocalObj :
    HasLipschitzHessian nonquadLocalObj (fun _ ↦ (1 / 10 : ℝ)) := by
  rw [hasLipschitzHessian_iff]
  intro j
  refine ⟨?_, by norm_num, fun y z ↦ ?_⟩
  · have hcos_cd : ∀ i : Fin 2,
        ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * Real.cos (w.ofLp i)) := by
      intro i
      have hfn : (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * Real.cos (w.ofLp i)) =
          fun w ↦ (1 / 10 : ℝ) * Real.cos (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) w) := by
        ext w
        rw [innerSL_single_apply_eq_ofLp]
      rw [hfn]
      exact contDiff_const.mul
        ((Real.contDiff_cos : ContDiff ℝ 2 Real.cos).comp
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff)
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · have hfn : (fun w ↦ nonquadLocalObj w 0) =
          fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + (1 / 10 : ℝ) * Real.cos (w.ofLp 0) := by
        ext w
        simp [nonquadLocalObj_apply]
      rw [hfn]
      exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add (hcos_cd 0)
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      have hfn : (fun w ↦ nonquadLocalObj w 1) =
          fun w ↦ (1 / 2 : ℝ) * ‖w - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 +
            (1 / 10 : ℝ) * Real.cos (w.ofLp 1) := by
        ext w
        simp [nonquadLocalObj_apply, hne]
      rw [hfn]
      exact (contDiff_const.mul
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).add (hcos_cd 1)
  · rw [hessianOp_nonquadLocalObj, hessianOp_nonquadLocalObj]
    change ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          (-(1 / 10 : ℝ) * Real.cos (y.ofLp j)) • coordRankOneCLM j) -
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          (-(1 / 10 : ℝ) * Real.cos (z.ofLp j)) • coordRankOneCLM j)‖ ≤
      (1 / 10 : ℝ) * ‖y - z‖
    have hsub :
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
            (-(1 / 10 : ℝ) * Real.cos (y.ofLp j)) • coordRankOneCLM j) -
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
            (-(1 / 10 : ℝ) * Real.cos (z.ofLp j)) • coordRankOneCLM j) =
        (-(1 / 10 : ℝ) * (Real.cos (y.ofLp j) - Real.cos (z.ofLp j))) • coordRankOneCLM j := by
      ext v k
      simp only [sub_apply, add_apply, smul_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have habs : |-(1 / 10 : ℝ) * (Real.cos (y.ofLp j) - Real.cos (z.ofLp j))| =
        (1 / 10 : ℝ) * |Real.cos (y.ofLp j) - Real.cos (z.ofLp j)| := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    rw [habs]
    have hcos_le : |Real.cos (y.ofLp j) - Real.cos (z.ofLp j)| ≤ ‖y - z‖ :=
      (abs_cos_sub_cos_le_abs_sub (y.ofLp j) (z.ofLp j)).trans (norm_ofLp_le j (y - z))
    calc
      (1 / 10 : ℝ) * |Real.cos (y.ofLp j) - Real.cos (z.ofLp j)| * ‖coordRankOneCLM j‖
          ≤ (1 / 10 : ℝ) * |Real.cos (y.ofLp j) - Real.cos (z.ofLp j)| * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_coordRankOneCLM_le_one j) (by positivity)
      _ = (1 / 10 : ℝ) * |Real.cos (y.ofLp j) - Real.cos (z.ofLp j)| := mul_one _
      _ ≤ (1 / 10 : ℝ) * ‖y - z‖ := mul_le_mul_of_nonneg_left hcos_le (by norm_num)

/-- `HasLowerBound` holds for `nonquadLocalObj` with lower bound `-1 / 10` on each objective. -/
theorem hasLowerBound_nonquadLocalObj :
    HasLowerBound nonquadLocalObj (fun _ ↦ (-1 / 10 : ℝ)) := by
  rw [hasLowerBound_iff]
  intro j y
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · simp only [nonquadLocalObj_apply, ↓reduceIte]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by positivity
    have h2 := Real.neg_one_le_cos (y.ofLp 0)
    linarith
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [nonquadLocalObj_apply, hne, ↓reduceIte]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖y - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 := by positivity
    have h2 := Real.neg_one_le_cos (y.ofLp 1)
    linarith

/-- Uniform global strong convexity
`⟪hessianOp (nonquadLocalObj · j) y v, v⟫_ℝ ≥ (9 / 10) * ‖v‖ ^ 2` for all `y, v ∈ ℝ²` and
`j : Fin 2`. -/
theorem hessianOp_nonquadLocalObj_ge_nine_tenths (j : Fin 2)
    (y v : EuclideanSpace ℝ (Fin 2)) :
    (9 / 10 : ℝ) * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ nonquadLocalObj z j) y v, v⟫_ℝ := by
  rw [hessianOp_nonquadLocalObj]
  change (9 / 10 : ℝ) * ‖v‖ ^ 2 ≤
    ⟪(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (-(1 / 10 : ℝ) * Real.cos (y.ofLp j)) • coordRankOneCLM j) v, v⟫_ℝ
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, coordRankOneCLM_apply,
    inner_add_left, real_inner_self_eq_norm_sq, inner_smul_left, starRingEnd_apply, star_trivial,
    EuclideanSpace.inner_single_left, one_mul]
  have hcoord_sq : (v.ofLp j) ^ 2 ≤ ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (v.ofLp j)) (norm_ofLp_le j v) 2
    rwa [sq_abs] at h
  have hcos_le : -(1 / 10 : ℝ) ≤ -(1 / 10 : ℝ) * Real.cos (y.ofLp j) := by
    linarith [Real.cos_le_one (y.ofLp j)]
  have hprod : -(1 / 10 : ℝ) * ‖v‖ ^ 2 ≤
      -(1 / 10 : ℝ) * Real.cos (y.ofLp j) * (v.ofLp j * v.ofLp j) := by
    calc
      -(1 / 10 : ℝ) * ‖v‖ ^ 2 ≤ -(1 / 10 : ℝ) * (v.ofLp j) ^ 2 := by linarith
      _ ≤ (-(1 / 10 : ℝ) * Real.cos (y.ofLp j)) * (v.ofLp j) ^ 2 :=
        mul_le_mul_of_nonneg_right hcos_le (sq_nonneg _)
      _ = -(1 / 10 : ℝ) * Real.cos (y.ofLp j) * (v.ofLp j * v.ofLp j) := by ring
  linarith

/-- Concrete configuration for `nonquadLocalObj` on `ℝ²` (`n = 2, m = 2`) with `x₀ = 0`,
`x₁ = 2 • e_1 = (0, 2)`, `σ₁ = 1`, `θ = 0`, `α = 2`, `κGBar = 0`, and `κHBar = 1`. -/
noncomputable def nonquadLocalConfig : MCRMConfig 2 2 where
  x₀ := 0
  x₁ := (2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  σ₁ := 1
  θ := 0
  α := 2
  κGBar := 0
  κHBar := 1
  hσ₁ := zero_lt_one
  hθ := le_rfl
  hα := one_lt_two
  hκG := le_rfl
  hκH := zero_le_one

/-- Distinctness `nonquadLocalConfig.x₀ ≠ nonquadLocalConfig.x₁` of the initial points, and
non-criticality `¬ Multiobjective.IsParetoCritical nonquadLocalObj nonquadLocalConfig.x₁` at
`x₁ = (0, 2)`. -/
theorem nonquadLocalConfig_x0_ne_x1_and_not_isParetoCritical :
    nonquadLocalConfig.x₀ ≠ nonquadLocalConfig.x₁ ∧
      ¬ Multiobjective.IsParetoCritical nonquadLocalObj nonquadLocalConfig.x₁ := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) heq
    simp [nonquadLocalConfig] at hcoord
  · intro hcrit
    rw [Multiobjective.isParetoCritical_iff_gradient] at hcrit
    obtain ⟨lam, hnn, hsum, hgrad0⟩ := hcrit
    have hg0 : (gradient (fun y ↦ nonquadLocalObj y 0) nonquadLocalConfig.x₁).ofLp 1 = 2 := by
      rw [(hasGradientAt_nonquadLocalObj nonquadLocalConfig.x₁ 0).gradient]
      simp [nonquadLocalConfig]
    have hg1 : (gradient (fun y ↦ nonquadLocalObj y 1) nonquadLocalConfig.x₁).ofLp 1 =
        2 - (1 / 10 : ℝ) * Real.sin 2 := by
      rw [(hasGradientAt_nonquadLocalObj nonquadLocalConfig.x₁ 1).gradient]
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp [nonquadLocalConfig, hne10]
      ring
    have hcoord1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hgrad0
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, hg0, hg1] at hcoord1
    have hsum2 : lam 0 + lam 1 = 1 := by simpa only [Fin.sum_univ_two] using hsum
    have hsin_le : Real.sin 2 ≤ 1 := Real.sin_le_one 2
    have h0_nn : 0 ≤ lam 0 := hnn 0
    have h1_nn : 0 ≤ lam 1 := hnn 1
    nlinarith

/-- Genuinely non-quadratic 2D bi-objective (`n = 2, m = 2`) local convergence witness:
`nonquadLocalObj` has strictly positive Hessian Lipschitz constants `1 / 10 > 0` and non-constant
Hessian (`hessianOp · 0 ≠ hessianOp · (π • e_0)`), satisfies `HasLowerBound`, starts from distinct
points `x₀ ≠ x₁` with `¬ Multiobjective.IsParetoCritical nonquadLocalObj x₁`, and admits a valid
execution trace `tr : MCRMTrace nonquadLocalObj nonquadLocalConfig` taking a nonzero step
`tr.x 2 ≠ tr.x 1` while jointly satisfying `HasPaperA3`, `HasLevelSetStrongHessian` (`μ = 9 / 10`),
`HasExactDerivatives`, and `HasLocalInexactCondition`, hence converging quadratically to an
unconstrained locally Pareto efficient limit `xStar`. -/
theorem exists_nonquadratic_multiobjective_local_witness :
    HasLipschitzHessian nonquadLocalObj (fun _ ↦ (1 / 10 : ℝ)) ∧
      hessianOp (fun w ↦ nonquadLocalObj w 0) 0 ≠
        hessianOp (fun w ↦ nonquadLocalObj w 0) (Real.pi • EuclideanSpace.single 0 (1 : ℝ)) ∧
      HasLowerBound nonquadLocalObj (fun _ ↦ (-1 / 10 : ℝ)) ∧
      nonquadLocalConfig.x₀ ≠ nonquadLocalConfig.x₁ ∧
      ¬ Multiobjective.IsParetoCritical nonquadLocalObj nonquadLocalConfig.x₁ ∧
      ∃ tr : MCRMTrace nonquadLocalObj nonquadLocalConfig,
        tr.x 2 ≠ tr.x 1 ∧
        HasPaperA3 nonquadLocalObj tr.x nonquadLocalConfig.x₀ nonquadLocalConfig.x₁
          nonquadLocalConfig.σ₁ (9 / 10) 1 ∧
        HasLevelSetStrongHessian nonquadLocalObj tr.x tr.σ (9 / 10) 1 ∧
        HasExactDerivatives tr ∧
        HasLocalInexactCondition tr 1 ∧
        ∃ xStar : EuclideanSpace ℝ (Fin 2),
          Tendsto tr.x atTop (𝓝 xStar) ∧
          Multiobjective.IsLocallyEfficient Set.univ nonquadLocalObj xStar ∧
          ∃ D > 0, ∀ᶠ t : ℕ in atTop, ‖tr.x (t + 1) - xStar‖ ≤ D * ‖tr.x t - xStar‖ ^ 2 := by
  have hF := hasLipschitzHessian_nonquadLocalObj
  have hB := hasLowerBound_nonquadLocalObj
  rcases nonquadLocalConfig_x0_ne_x1_and_not_isParetoCritical with ⟨hne01, hnot_crit⟩
  have hnonconst :
      hessianOp (fun w ↦ nonquadLocalObj w 0) 0 ≠
        hessianOp (fun w ↦ nonquadLocalObj w 0) (Real.pi • EuclideanSpace.single 0 (1 : ℝ)) := by
    intro heq
    have happ := congr_arg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        (L (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0) heq
    dsimp only at happ
    rw [hessianOp_nonquadLocalObj 0 0,
      hessianOp_nonquadLocalObj (Real.pi • EuclideanSpace.single 0 (1 : ℝ)) 0] at happ
    simp [innerSL_single_apply_eq_ofLp, Real.cos_pi] at happ
    norm_num at happ
  have hα_pos : 0 < nonquadLocalConfig.α := zero_lt_one.trans nonquadLocalConfig.hα
  obtain ⟨tr, htr_deriv⟩ := exists_mcrmTrace_of_step11 hF nonquadLocalConfig
    (fun _ xc _ _ j ↦ gradient (fun y ↦ nonquadLocalObj y j) xc)
    (fun _ xc _ _ j ↦ hessianOp (fun y ↦ nonquadLocalObj y j) xc)
    (fun xp xc {_sc} _hsc i _hiσ ↦ by
      have hpow_pos : 0 ≤ nonquadLocalConfig.α ^ ((i : ℤ) - 1) := (zpow_pos hα_pos _).le
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · rw [gradResidual_def, sub_self, norm_zero]
        exact mul_nonneg (div_nonneg nonquadLocalConfig.hκG hpow_pos) (sq_nonneg _)
      · rw [hessResidual_def, sub_self, norm_zero]
        exact mul_nonneg (div_nonneg nonquadLocalConfig.hκH hpow_pos) (norm_nonneg _))
  have hex : HasExactDerivatives tr := by
    rw [hasExactDerivatives_iff]
    intro t ht k _ _
    rcases htr_deriv t ht k with ⟨hg, hH⟩
    exact ⟨fun j ↦ congr_fun hg j, fun j ↦ congr_fun hH j⟩
  have hA4 : HasLocalInexactCondition tr 1 := hex.to_hasLocalInexactCondition
  have hA3_paper : HasPaperA3 nonquadLocalObj tr.x nonquadLocalConfig.x₀ nonquadLocalConfig.x₁
      nonquadLocalConfig.σ₁ (9 / 10) 1 :=
    hasPaperA3_iff.mpr ⟨by norm_num, le_rfl, fun j y _ v ↦
      hessianOp_nonquadLocalObj_ge_nine_tenths j y v⟩
  have hA3 : HasLevelSetStrongHessian nonquadLocalObj tr.x tr.σ (9 / 10) 1 :=
    hA3_paper.to_hasLevelSetStrongHessian_of_t0_eq_one tr
  have hstep_ne : tr.x 2 ≠ tr.x 1 := by
    intro h21
    have hkkt := isApproxKKTPair_iff.mp
      (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep (le_rfl : 1 ≤ 1))).2.2.2
    rw [← tr.hx_next 1 le_rfl, ← tr.hlam_next 1 le_rfl, h21, sub_self, norm_zero] at hkkt
    have hθ0 : nonquadLocalConfig.θ * (0 : ℝ) ^ 2 = 0 := by ring
    rw [hθ0, norm_le_zero_iff] at hkkt
    have hg_eq : (tr.gTrial 1 (tr.iAcc 1)) =
        fun j ↦ gradient (fun y ↦ nonquadLocalObj y j) (tr.x 1) :=
      (htr_deriv 1 le_rfl (tr.iAcc 1)).1
    have hgrad_base : ∀ j : Fin 2,
        gradient (cubicModelComp (tr.gTrial 1 (tr.iAcc 1)) (tr.hTrial 1 (tr.iAcc 1))
          (tr.x 1) (nonquadLocalConfig.α ^ tr.iAcc 1 * tr.σ 1) j) (tr.x 1) =
        gradient (fun y ↦ nonquadLocalObj y j) nonquadLocalConfig.x₁ := fun j ↦ by
      rw [(hasGradientAt_cubicModelComp _ _ _ _ j (tr.x 1)).gradient]
      simp [hg_eq, tr.hx1]
    have hsum0 :
        ∑ j : Fin 2, tr.lam 2 j • gradient (fun y ↦ nonquadLocalObj y j) nonquadLocalConfig.x₁ =
          0 := by
      simpa only [hgrad_base] using hkkt.2.2.2
    exact hnot_crit (Multiobjective.isParetoCritical_iff_gradient.mpr
      ⟨tr.lam 2, hkkt.2.1, hkkt.2.2.1, hsum0⟩)
  obtain ⟨xStar, hx_lim, heff⟩ :=
    exists_limit_isLocallyEfficient_of_hasPaperA3_one hF hB tr hA3_paper hA4
  obtain ⟨D, hD_pos, hquad⟩ := local_quadratic_convergence hF hB tr hA3 hex hx_lim
  exact ⟨hF, hnonconst, hB, hne01, hnot_crit, tr, hstep_ne, hA3_paper, hA3, hex, hA4,
    xStar, hx_lim, heff, D, hD_pos, hquad⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2506_08181

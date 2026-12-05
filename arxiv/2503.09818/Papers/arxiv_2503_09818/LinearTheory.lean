module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.FunctionSpaces
public import Papers.arxiv_2503_09818.RadialZeroModePos
public import Papers.arxiv_2503_09818.RadialZeroModeSolvers

import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2503_09818.AprioriEstimates
import Papers.arxiv_2503_09818.DriftPerturbation
import Papers.arxiv_2503_09818.LinearKernel
import Papers.arxiv_2503_09818.PuncturedShellCompactness
import Papers.arxiv_2503_09818.RadialModel
import Papers.arxiv_2503_09818.ZeroMeanApprox

/-!
# Linear Solvability of Scalar Operators `L_t^±` and Coupled Linearized System

This module completes the linear solvability theory for the scalar radial-drift operators `L_t^+`
and `L_t^-` and for the coupled linearized system around `radialModel N p t` across all parameters
`0 ≤ t < ∞` when `3 ≤ N` and `N / (N - 1) < p < 2`:

1. **`t = 0` solvability on the zero-spherical-mean subspaces**: combining the finite-mode
   approximation sequence (`exists_zeroMean_t_zero_approx_seq`), the uniform zero-mean a priori
   estimate (`apriori_estimate_zeroMean`), and punctured-ball shell `C^{1, 1/2}` compactness
   (`exists_subseq_tendsto_puncturedBall_shell`), every `f ∈ zeroMeanC0Subspace N p` admits a
   unique weak solution `φ ∈ zeroMeanC1Subspace N p` of `L_0^± φ = f`.
2. **Banach fixed-point continuation in `t ≥ 0` on `zeroMeanC1Subspace N p`**: using kernel
   uniqueness, the `t`-independent a priori constant `C₀`, and the bounded drift-difference
   operator `ltDriftDiffZeroMean`, Banach's fixed-point theorem advances unique solvability by a
   uniform parameter step `δ_step > 0` to all `t ≥ 0`, yielding the bundled continuous linear
   inverse `zeroMeanSolver` and Corollary 2.6 (`exists_zeroMean_lt_pos_solution`).
3. **Full-space scalar solvers and Proposition 2.2**: recombining
   `zeroMeanSolver` on `zeroMeanPartC0 f` with the explicit radial mode solvers
   `radialZeroSolverPos` and `radialZeroSolverNeg` on `radialMeanC0 f` yields the bounded linear
   right-inverses `ltSolverPos` and `ltSolverNeg` with `t`-independent norm bounds
   (`exists_lt_solution`).
4. **Coupled linearized system solver and Proposition 2.1**:
   decoupling via `ζ₁ = φ + ψ` and `ζ₂ = φ - ψ` (`solvesLinearSystem_of_solvesLt`) produces the
   bundled continuous linear right-inverse `linearSystemSolver` into `CoupledC1Space N p` with
   uniform `t`-independent operator norm (`exists_linear_system_solution`).

## Main declarations

- `Papers.arxiv_2503_09818.exists_zeroMean_t_zero_solution`: unique solvability of `L_0^± φ = f`
  for `f ∈ zeroMeanC0Subspace N p` and `φ ∈ zeroMeanC1Subspace N p`.
- `Papers.arxiv_2503_09818.exists_zeroMean_lt_solution`,
  `Papers.arxiv_2503_09818.exists_zeroMean_lt_pos_solution`,
  `Papers.arxiv_2503_09818.zeroMeanSolver`,
  `Papers.arxiv_2503_09818.solvesLt_zeroMeanSolver`,
  `Papers.arxiv_2503_09818.exists_norm_zeroMeanSolver_le`: unique solvability and bundled
  continuous linear solver `zeroMeanC0Subspace N p →L[ℝ] zeroMeanC1Subspace N p` with
  `t`-independent norm bound.
- `Papers.arxiv_2503_09818.ltSolverPos`, `Papers.arxiv_2503_09818.ltSolverNeg`,
  `Papers.arxiv_2503_09818.solvesLt_ltSolverPos`,
  `Papers.arxiv_2503_09818.solvesLt_ltSolverNeg`,
  `Papers.arxiv_2503_09818.exists_norm_ltSolver_le`,
  `Papers.arxiv_2503_09818.exists_lt_solution`: full-space bounded linear right-inverses for
  `L_t^+` and `L_t^-` on `WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p` (Proposition 2.2).
- `Papers.arxiv_2503_09818.linearSystemSolver`,
  `Papers.arxiv_2503_09818.solvesLinearSystem_linearSystemSolver`,
  `Papers.arxiv_2503_09818.exists_norm_linearSystemSolver_le`,
  `Papers.arxiv_2503_09818.exists_linear_system_solution`: bundled continuous linear solver
  `(WeightedC0Space N p × WeightedC0Space N p) →L[ℝ] CoupledC1Space N p` and Proposition 2.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.09818`):
- Corollary 2.6 (`main.tex:921-923`): `Papers.arxiv_2503_09818.exists_zeroMean_lt_pos_solution`,
  `Papers.arxiv_2503_09818.exists_zeroMean_lt_solution`.
- Proposition 2.2: `Papers.arxiv_2503_09818.ltSolverPos`,
  `Papers.arxiv_2503_09818.ltSolverNeg`, `Papers.arxiv_2503_09818.exists_lt_solution`.
- Proposition 2.1:
  `Papers.arxiv_2503_09818.linearSystemSolver`,
  `Papers.arxiv_2503_09818.solvesLinearSystem_linearSystemSolver`,
  `Papers.arxiv_2503_09818.exists_norm_linearSystemSolver_le`,
  `Papers.arxiv_2503_09818.exists_linear_system_solution`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### 1. Zero-Mean Solvability at `t = 0` via Finite-Mode Approximation and Shell Compactness -/

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private lemma locallyIntegrableOn_t_zero_rhs {N : ℕ} {p κ : ℝ}
    (f : WeightedC0Space N p) {φ : Euc N → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (puncturedBallOpens N 1)) :
    LocallyIntegrableOn
      (fun x ↦ f x - (κ / (0 * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
        (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2))
      (puncturedBallOpens N 1) volume := by
  have hf_cont : ContinuousOn (f : Euc N → ℝ) (puncturedBallOpens N 1) := by
    rw [coe_puncturedBallOpens]; exact f.continuousOn_puncturedBall
  have hgrad_cont : ContinuousOn (∇ φ) (puncturedBallOpens N 1) :=
    (toDual ℝ (Euc N)).symm.continuous.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen (puncturedBallOpens N 1).isOpen le_rfl)
  have hrad_cont : ContinuousOn
      (fun x : Euc N ↦ (κ / (0 * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
        (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2))
      (puncturedBallOpens N 1) := by
    refine ContinuousOn.mul ?_ ((continuousOn_id.inner hgrad_cont).div
      (continuous_norm.pow 2).continuousOn fun x hx ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2))
    exact (continuousOn_const (c := κ / betaParam N p)).congr fun x _ ↦ by simp
  exact (hf_cont.sub hrad_cont).locallyIntegrableOn
    (puncturedBallOpens N 1).isOpen.measurableSet

private lemma tendstoUniformlyOn_t_zero_drift {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    {u_seq : ℕ → Euc N → ℝ} {φ : Euc N → ℝ} {K : Set (Euc N)}
    (hK_sub : K ⊆ puncturedBall N 1) (hK_cpt : IsCompact K)
    (hgrad_unif : TendstoUniformlyOn (fun k ↦ ∇ (u_seq k)) (∇ φ) atTop K) :
    TendstoUniformlyOn
      (fun k x ↦ (κ / (0 * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
        (⟪x, ∇ (u_seq k) x⟫_ℝ / ‖x‖ ^ 2))
      (fun x ↦ (κ / (0 * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
        (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2)) atTop K := by
  by_cases hKe : K = ∅
  · subst hKe; simp [tendstoUniformlyOn_empty]
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  obtain ⟨xm, hxm_K, hxm⟩ :=
    hK_cpt.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hKe) continuous_norm.continuousOn
  have ham : 0 < ‖xm‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp (hK_sub hxm_K)).2
  let M : ℝ := (|κ| + 1) / (betaParam N p * ‖xm‖)
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hgrad_unif) (ε / M)
    (div_pos hε hM_pos)] with k hk x hxK
  have hax : ‖xm‖ ≤ ‖x‖ := hxm hxK
  have hx_pos : 0 < ‖x‖ := ham.trans_le hax
  rw [Real.dist_eq]; simp only [zero_mul, zero_add]
  have hdiff : (κ / betaParam N p) * (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2) -
      (κ / betaParam N p) * (⟪x, ∇ (u_seq k) x⟫_ℝ / ‖x‖ ^ 2) =
      (κ / betaParam N p) * (⟪x, ∇ φ x - ∇ (u_seq k) x⟫_ℝ / ‖x‖ ^ 2) := by
    rw [inner_sub_right, sub_div, mul_sub]
  rw [hdiff, abs_mul, abs_div, abs_of_pos hβ, abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
  have hcs : |⟪x, ∇ φ x - ∇ (u_seq k) x⟫_ℝ| / ‖x‖ ^ 2 ≤ ‖∇ φ x - ∇ (u_seq k) x‖ / ‖xm‖ := by
    have h1 : |⟪x, ∇ φ x - ∇ (u_seq k) x⟫_ℝ| / ‖x‖ ^ 2 ≤ ‖∇ φ x - ∇ (u_seq k) x‖ / ‖x‖ := by
      have h := abs_real_inner_le_norm x (∇ φ x - ∇ (u_seq k) x)
      rw [sq, ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀' hx_pos).mpr h) hx_pos.le
    exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg _) ham hax)
  have hlt_g : ‖∇ φ x - ∇ (u_seq k) x‖ < ε / M := by simpa [dist_eq_norm] using hk x hxK
  calc (|κ| / betaParam N p) * (|⟪x, ∇ φ x - ∇ (u_seq k) x⟫_ℝ| / ‖x‖ ^ 2)
      ≤ ((|κ| + 1) / betaParam N p) * (‖∇ φ x - ∇ (u_seq k) x‖ / ‖xm‖) :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith) hβ.le) hcs
          (by positivity) (by positivity)
    _ = M * ‖∇ φ x - ∇ (u_seq k) x‖ := by dsimp only [M]; ring
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt_g hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Zero-mean solvability at `t = 0`.** For `3 ≤ N`, `N / (N - 1) < p < 2`, `κ = p` or `κ = -p`,
and `f ∈ zeroMeanC0Subspace N p`, there exists a unique `φ ∈ zeroMeanC1Subspace N p` solving
`solvesLt N p 0 κ φ f`. -/
theorem exists_zeroMean_t_zero_solution {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (f : zeroMeanC0Subspace N p) :
    ∃! φ : zeroMeanC1Subspace N p,
      solvesLt N p 0 κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  obtain ⟨C₀, hC₀_pos, hapriori⟩ := apriori_estimate_zeroMean hN hp_lo hp_hi hκ
  obtain ⟨g_seq, φ_seq, hg_zm, hφ_zm, hsol, hgnorm, hg_unif⟩ :=
    exists_zeroMean_t_zero_approx_seq hN hp_lo hp_hi hκ (f : WeightedC0Space N p) f.2
  have hφ_bound : ∀ m, ‖φ_seq m‖ ≤ C₀ * (‖(f : WeightedC0Space N p)‖ + 1 / ((m : ℝ) + 1)) :=
    fun m ↦ (hapriori le_rfl (hφ_zm m) (hg_zm m) (hsol m)).trans
      (mul_le_mul_of_nonneg_left (hgnorm m) hC₀_pos.le)
  let C_X : ℝ := C₀ * (‖(f : WeightedC0Space N p)‖ + 1)
  have hCX_nonneg : 0 ≤ C_X := by dsimp only [C_X]; positivity
  have hφ_CX : ∀ m, ‖φ_seq m‖ ≤ C_X := fun m ↦ by
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (hφ_bound m).trans (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le)
  let u_seq : ℕ → Euc N → ℝ := fun m ↦ (φ_seq m : Euc N → ℝ)
  let rhs_seq : ℕ → Euc N → ℝ := fun m x ↦
    g_seq m x - (κ / (0 * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
      (⟪x, ∇ (u_seq m) x⟫_ℝ / ‖x‖ ^ 2)
  have hsol_u : ∀ m, solvesNegLaplacianOn (puncturedBallOpens N 1) (u_seq m) (rhs_seq m) :=
    fun m ↦ (solvesLt_def N p 0 κ (φ_seq m) (g_seq m)).mp (hsol m)
  have hX_bdd : ∀ m, ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |u_seq m x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (u_seq m) x‖ ≤ C_X :=
    fun m x hx ↦ ((φ_seq m).sum_weighted_le_norm hx).trans (hφ_CX m)
  have hg_shell : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ G_r ≥ 0,
      ∀ m, ∀ x ∈ puncturedBall N 1, r ≤ ‖x‖ → |rhs_seq m x| ≤ G_r := by
    intro r hr
    let G_r : ℝ := (‖(f : WeightedC0Space N p)‖ + 1 + (|κ| / betaParam N p) * C_X) /
      r ^ (sigmaParam p + 2)
    refine ⟨G_r, div_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _), fun m x hx hrx ↦ ?_⟩
    have hrpow_pos : 0 < r ^ (sigmaParam p + 2) := Real.rpow_pos_of_pos hr.1 _
    have hpow : r ^ (sigmaParam p + 2) ≤ ‖x‖ ^ (sigmaParam p + 2) :=
      Real.rpow_le_rpow hr.1.le hrx
        (by linarith [sigmaParam_pos (one_lt_p_of_div_lt hN hp_lo) hp_hi])
    have hg_le : |g_seq m x| ≤ (‖(f : WeightedC0Space N p)‖ + 1) / r ^ (sigmaParam p + 2) := by
      have h1 := (g_seq m).abs_apply_le_of_mem_puncturedBall hx
      have hdiv1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hm1 : ‖g_seq m‖ ≤ ‖(f : WeightedC0Space N p)‖ + 1 := (hgnorm m).trans (by linarith)
      exact h1.trans ((div_le_div_of_nonneg_right hm1 (Real.rpow_nonneg (norm_nonneg x) _)).trans
        (div_le_div_of_nonneg_left (by positivity) hrpow_pos hpow))
    have hdr_le : |(κ / (0 * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
        (⟪x, ∇ (u_seq m) x⟫_ℝ / ‖x‖ ^ 2)| ≤
        ((|κ| / betaParam N p) * C_X) / r ^ (sigmaParam p + 2) := by
      have hx_pos : 0 < ‖x‖ := hr.1.trans_le hrx
      have hgrad_le : ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (u_seq m) x‖ ≤ C_X :=
        ((φ_seq m).weighted_grad_le_norm hx).trans (hφ_CX m)
      have hcs : |⟪x, ∇ (u_seq m) x⟫_ℝ / ‖x‖ ^ 2| ≤ C_X / ‖x‖ ^ (sigmaParam p + 2) := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
        have h1 : |⟪x, ∇ (u_seq m) x⟫_ℝ| ≤ ‖x‖ * ‖∇ (u_seq m) x‖ :=
          abs_real_inner_le_norm x _
        have h2 : ‖∇ (u_seq m) x‖ ≤ C_X / ‖x‖ ^ (sigmaParam p + 1) :=
          (le_div_iff₀' (Real.rpow_pos_of_pos hx_pos _)).mpr hgrad_le
        calc |⟪x, ∇ (u_seq m) x⟫_ℝ| / ‖x‖ ^ 2
            ≤ (‖x‖ * ‖∇ (u_seq m) x‖) / ‖x‖ ^ 2 :=
              div_le_div_of_nonneg_right h1 (sq_nonneg ‖x‖)
          _ = ‖∇ (u_seq m) x‖ / ‖x‖ := by rw [sq]; field_simp [hx_pos.ne']
          _ ≤ (C_X / ‖x‖ ^ (sigmaParam p + 1)) / ‖x‖ :=
              div_le_div_of_nonneg_right h2 hx_pos.le
          _ = C_X / ‖x‖ ^ (sigmaParam p + 2) := by
              rw [div_div, ← Real.rpow_add_one hx_pos.ne', add_assoc, one_add_one_eq_two]
      simp only [zero_mul, zero_add]
      rw [abs_mul, abs_div, abs_of_pos hβ]
      calc (|κ| / betaParam N p) * |⟪x, ∇ (u_seq m) x⟫_ℝ / ‖x‖ ^ 2|
          ≤ (|κ| / betaParam N p) * (C_X / ‖x‖ ^ (sigmaParam p + 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((|κ| / betaParam N p) * C_X) / ‖x‖ ^ (sigmaParam p + 2) := (mul_div_assoc _ _ _).symm
        _ ≤ ((|κ| / betaParam N p) * C_X) / r ^ (sigmaParam p + 2) :=
            div_le_div_of_nonneg_left (by positivity) hrpow_pos hpow
    calc |rhs_seq m x|
        ≤ |g_seq m x| + |(κ / (0 * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
            (⟪x, ∇ (u_seq m) x⟫_ℝ / ‖x‖ ^ 2)| := abs_sub _ _
      _ ≤ (‖(f : WeightedC0Space N p)‖ + 1) / r ^ (sigmaParam p + 2) +
            ((|κ| / betaParam N p) * C_X) / r ^ (sigmaParam p + 2) := add_le_add hg_le hdr_le
      _ = G_r := by dsimp only [G_r]; ring
  obtain ⟨φ_lim, ψ, hψ_mono, hφ_c1, hφ_cont, hφ_bdry, hφ_unif, -⟩ :=
    exists_subseq_tendsto_puncturedBall_shell (by omega) p hsol_u
      (fun m ↦ (φ_seq m).continuousOn_puncturedClosedBall)
      (fun m x hx ↦ (φ_seq m).apply_eq_zero_of_mem_sphere hx)
      hCX_nonneg hX_bdd hg_shell
  have hφ_pt_bdd : ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |φ_lim x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ_lim x‖ ≤ C_X :=
    fun x hx ↦ by
      have ht_val := (hφ_unif {x} (singleton_subset_iff.mpr hx) isCompact_singleton).1.tendsto_at
        (mem_singleton x)
      have ht_grad := (hφ_unif {x} (singleton_subset_iff.mpr hx) isCompact_singleton).2.tendsto_at
        (mem_singleton x)
      exact le_of_tendsto ((ht_val.abs.const_mul _).add (ht_grad.norm.const_mul _))
        (Eventually.of_forall fun k ↦ hX_bdd (ψ k) x hx)
  let φ_X : WeightedC1ZeroSpace N p :=
    WeightedC1ZeroSpace.ofBoundaryZero φ_lim hφ_c1 hφ_cont hφ_bdry hCX_nonneg hφ_pt_bdd
  have hφ_X_zm : φ_X ∈ zeroMeanC1Subspace N p := by
    rw [mem_zeroMeanC1Subspace_iff_hasZeroSphericalMeanOn, hasZeroSphericalMeanOn_def]
    intro r hr0 hr1
    have hr_lt : r < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ENNReal.ofReal_one] using hr1)
    let μ := (volume : Measure (Euc N)).toSphere
    have hsph_sub : Metric.sphere (0 : Euc N) r ⊆ puncturedBall N 1 := fun x hx ↦ by
      have hxn : ‖x‖ = r := by simpa using hx
      exact mem_puncturedBall_iff.mpr ⟨hxn.trans_lt hr_lt, norm_ne_zero_iff.mp (by linarith)⟩
    have hunif_r := (hφ_unif (Metric.sphere 0 r) hsph_sub (isCompact_sphere 0 r)).1
    have hsm_mem : ∀ θ : Metric.sphere (0 : Euc N) 1,
        r • (θ : Euc N) ∈ puncturedClosedBall N 1 := fun θ ↦ by
      have hn : ‖r • (θ : Euc N)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
      exact mem_puncturedClosedBall_iff.mpr
        ⟨hn.trans_le hr_lt.le, norm_ne_zero_iff.mp (by linarith)⟩
    have hφX_int : Integrable (fun θ : Metric.sphere (0 : Euc N) 1 ↦ φ_X (r • (θ : Euc N))) μ :=
      (φ_X.continuousOn_puncturedClosedBall.comp_continuous
        (continuous_subtype_val.const_smul r) hsm_mem).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hle_zero : |∫ θ : Metric.sphere (0 : Euc N) 1, φ_X (r • (θ : Euc N)) ∂μ| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := ε / (μ.real Set.univ + 1)
      obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif_r) δ (by positivity)).exists
      have hseq_int : Integrable
          (fun θ : Metric.sphere (0 : Euc N) 1 ↦ φ_seq (ψ k) (r • (θ : Euc N))) μ :=
        ((φ_seq (ψ k)).continuousOn_puncturedClosedBall.comp_continuous
          (continuous_subtype_val.const_smul r) hsm_mem).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hzero_k : ∫ θ : Metric.sphere (0 : Euc N) 1, φ_seq (ψ k) (r • (θ : Euc N)) ∂μ = 0 :=
        mem_zeroMeanC1Subspace_iff.mp (hφ_zm (ψ k)) r ⟨hr0, hr_lt.le⟩
      rw [show ∫ θ : Metric.sphere (0 : Euc N) 1, φ_X (r • (θ : Euc N)) ∂μ =
          ∫ θ : Metric.sphere (0 : Euc N) 1,
            (φ_X (r • (θ : Euc N)) - φ_seq (ψ k) (r • (θ : Euc N))) ∂μ by
        rw [integral_sub hφX_int hseq_int, hzero_k, sub_zero]]
      calc |∫ θ : Metric.sphere (0 : Euc N) 1,
              (φ_X (r • (θ : Euc N)) - φ_seq (ψ k) (r • (θ : Euc N))) ∂μ|
          ≤ ∫ _θ : Metric.sphere (0 : Euc N) 1, δ ∂μ := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (integrable_const δ) (ae_of_all _ fun θ ↦ ?_)
            have hmem : r • (θ : Euc N) ∈ Metric.sphere (0 : Euc N) r := by
              simp [norm_smul, norm_eq_of_mem_sphere θ, abs_of_pos hr0]
            have hpb : r • (θ : Euc N) ∈ puncturedBall N 1 := hsph_sub hmem
            rw [Real.norm_eq_abs, WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall
              _ _ _ _ _ _ hpb]
            simpa [Real.dist_eq] using (hk (r • (θ : Euc N)) hmem).le
        _ = μ.real Set.univ * δ := by rw [integral_const, smul_eq_mul]
        _ ≤ ε := by
            dsimp only [δ]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
    exact abs_nonpos_iff.mp hle_zero
  have hφ_lim_sol : solvesLt N p 0 κ φ_lim (f : WeightedC0Space N p) := by
    rw [solvesLt_def]
    have hφ_c1_op : ContDiffOn ℝ 1 φ_lim (puncturedBallOpens N 1) := by
      rwa [coe_puncturedBallOpens]
    refine solvesNegLaplacianOn_of_tendstoUniformlyOn
      (u_seq := fun k ↦ u_seq (ψ k)) (g_seq := fun k ↦ rhs_seq (ψ k))
      (fun k ↦ hsol_u (ψ k)) hφ_c1_op
      (locallyIntegrableOn_t_zero_rhs (f : WeightedC0Space N p) hφ_c1_op)
      (fun K hK_sub hK_cpt ↦ (hφ_unif K (by rwa [coe_puncturedBallOpens] at hK_sub) hK_cpt).2)
      fun K hK_sub hK_cpt ↦ ?_
    have hK_pb : K ⊆ puncturedBall N 1 := by rwa [coe_puncturedBallOpens] at hK_sub
    have hg_sub : TendstoUniformlyOn (fun k x ↦ g_seq (ψ k) x)
        (f : WeightedC0Space N p) atTop K :=
      ((hg_unif K hK_pb hK_cpt).tendstoUniformlyOnFilter.mono_left
        hψ_mono.tendsto_atTop).tendstoUniformlyOn
    exact hg_sub.sub (tendstoUniformlyOn_t_zero_drift hN hp_lo hK_pb hK_cpt
      (hφ_unif K hK_pb hK_cpt).2)
  have hφ_X_sol : solvesLt N p 0 κ (φ_X : Euc N → ℝ) (f : WeightedC0Space N p) := by
    rw [solvesLt_def] at hφ_lim_sol ⊢
    refine (solvesNegLaplacianOn_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_)).mp hφ_lim_sol
    · exact (WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _
        (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))).symm
    · rw [WeightedC1ZeroSpace.gradient_ofBoundaryZero_of_mem_puncturedBall _ _ _ _ _ _
        (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))]
  refine ⟨⟨φ_X, hφ_X_zm⟩, hφ_X_sol, fun ψ_other hψ_sol ↦ Subtype.ext ?_⟩
  have hdiff_sol : solvesLt N p 0 κ ((ψ_other : WeightedC1ZeroSpace N p) - φ_X :
      WeightedC1ZeroSpace N p) 0 := by
    simpa [WeightedC1ZeroSpace.coe_sub, sub_self] using solvesLt_sub hψ_sol hφ_X_sol
  exact sub_eq_zero.mp (eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt_zero hN hp_lo hp_hi hκ
    (Submodule.sub_mem _ ψ_other.2 hφ_X_zm) hdiff_sol)

/-! ### 2. Banach Fixed-Point Continuation in `t ≥ 0` on `zeroMeanC1Subspace` (Corollary 2.6) -/

private noncomputable def zeroMeanCLMOfSurj {N : ℕ} {p t κ C₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht : 0 ≤ t) (hκ : κ = p ∨ κ = -p)
    (hapriori : ∀ {φ : WeightedC1ZeroSpace N p} {f : WeightedC0Space N p},
      φ ∈ zeroMeanC1Subspace N p → f ∈ zeroMeanC0Subspace N p →
      solvesLt N p t κ φ f → ‖φ‖ ≤ C₀ * ‖f‖)
    (hsurj : ∀ f : zeroMeanC0Subspace N p, ∃ φ : zeroMeanC1Subspace N p,
      solvesLt N p t κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p)) :
    zeroMeanC0Subspace N p →L[ℝ] zeroMeanC1Subspace N p := by
  classical
  let solFun : zeroMeanC0Subspace N p → zeroMeanC1Subspace N p :=
    fun f ↦ Classical.choose (hsurj f)
  have hsol : ∀ f, solvesLt N p t κ (solFun f : WeightedC1ZeroSpace N p)
      (f : WeightedC0Space N p) := fun f ↦ Classical.choose_spec (hsurj f)
  have huniq : ∀ (f : zeroMeanC0Subspace N p) (φ : zeroMeanC1Subspace N p),
      solvesLt N p t κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) →
      φ = solFun f := fun f φ hφ ↦ by
    apply Subtype.ext
    have hd : solvesLt N p t κ
        ((φ : WeightedC1ZeroSpace N p) - (solFun f : WeightedC1ZeroSpace N p) :
          WeightedC1ZeroSpace N p) 0 := by
      simpa [WeightedC1ZeroSpace.coe_sub, sub_self] using solvesLt_sub hφ (hsol f)
    exact sub_eq_zero.mp (eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt hN hp_lo hp_hi ht hκ
      (Submodule.sub_mem _ φ.2 (solFun f).2) hd)
  refine LinearMap.mkContinuous
    { toFun := solFun
      map_add' := fun f g ↦ (huniq (f + g) (solFun f + solFun g) (by
        simpa [Submodule.coe_add, WeightedC1ZeroSpace.coe_add, WeightedC0Space.coe_add] using
          solvesLt_add (hsol f) (hsol g))).symm
      map_smul' := fun c f ↦ (huniq (c • f) (c • solFun f) (by
        simpa [RingHom.id_apply, Submodule.coe_smul, WeightedC1ZeroSpace.coe_smul,
          WeightedC0Space.coe_smul] using solvesLt_smul c (hsol f))).symm }
    C₀ fun f ↦ hapriori (solFun f).2 f.2 (hsol f)

private lemma solvesLt_zeroMeanCLMOfSurj {N : ℕ} {p t κ C₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht : 0 ≤ t) (hκ : κ = p ∨ κ = -p)
    (hapriori : ∀ {φ : WeightedC1ZeroSpace N p} {f : WeightedC0Space N p},
      φ ∈ zeroMeanC1Subspace N p → f ∈ zeroMeanC0Subspace N p →
      solvesLt N p t κ φ f → ‖φ‖ ≤ C₀ * ‖f‖)
    (hsurj : ∀ f : zeroMeanC0Subspace N p, ∃ φ : zeroMeanC1Subspace N p,
      solvesLt N p t κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p))
    (f : zeroMeanC0Subspace N p) :
    solvesLt N p t κ
      (zeroMeanCLMOfSurj hN hp_lo hp_hi ht hκ hapriori hsurj f : WeightedC1ZeroSpace N p)
      (f : WeightedC0Space N p) :=
  Classical.choose_spec (hsurj f)

private lemma norm_zeroMeanCLMOfSurj_le {N : ℕ} {p t κ C₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht : 0 ≤ t) (hκ : κ = p ∨ κ = -p) (hC₀ : 0 ≤ C₀)
    (hapriori : ∀ {φ : WeightedC1ZeroSpace N p} {f : WeightedC0Space N p},
      φ ∈ zeroMeanC1Subspace N p → f ∈ zeroMeanC0Subspace N p →
      solvesLt N p t κ φ f → ‖φ‖ ≤ C₀ * ‖f‖)
    (hsurj : ∀ f : zeroMeanC0Subspace N p, ∃ φ : zeroMeanC1Subspace N p,
      solvesLt N p t κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p)) :
    ‖zeroMeanCLMOfSurj hN hp_lo hp_hi ht hκ hapriori hsurj‖ ≤ C₀ := by
  unfold zeroMeanCLMOfSurj
  exact LinearMap.mkContinuous_norm_le _ hC₀ _

private lemma zeroMean_continuation_step {N : ℕ} {p t₀ t' κ C₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht₀ : 0 ≤ t₀) (ht' : 0 ≤ t') (hκ : κ = p ∨ κ = -p) (hC₀ : 0 < C₀)
    (hapriori : ∀ {φ : WeightedC1ZeroSpace N p} {f : WeightedC0Space N p},
      φ ∈ zeroMeanC1Subspace N p → f ∈ zeroMeanC0Subspace N p →
      solvesLt N p t₀ κ φ f → ‖φ‖ ≤ C₀ * ‖f‖)
    (hsurj₀ : ∀ f : zeroMeanC0Subspace N p, ∃ φ : zeroMeanC1Subspace N p,
      solvesLt N p t₀ κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p))
    (hstep : |t' - t₀| ≤ betaParam N p ^ 2 / (2 * (|κ| + 1) * C₀))
    (f : zeroMeanC0Subspace N p) :
    ∃ φ : zeroMeanC1Subspace N p,
      solvesLt N p t' κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  let S₀ := zeroMeanCLMOfSurj hN hp_lo hp_hi ht₀ hκ hapriori hsurj₀
  have hS₀_norm : ‖S₀‖ ≤ C₀ :=
    norm_zeroMeanCLMOfSurj_le hN hp_lo hp_hi ht₀ hκ hC₀.le hapriori hsurj₀
  let Φ : zeroMeanC1Subspace N p → zeroMeanC1Subspace N p :=
    fun ψ ↦ S₀ (f + ltDriftDiffZeroMean N p t₀ t' κ ψ)
  have hContract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    have hdiff : Φ ψ₁ - Φ ψ₂ = S₀ (ltDriftDiffZeroMean N p t₀ t' κ (ψ₁ - ψ₂)) := by
      dsimp only [Φ]; rw [← map_sub, add_sub_add_left_eq_sub, ← map_sub]
    rw [hdiff]
    have h1 : ‖S₀ (ltDriftDiffZeroMean N p t₀ t' κ (ψ₁ - ψ₂))‖ ≤
        C₀ * ‖ltDriftDiffZeroMean N p t₀ t' κ (ψ₁ - ψ₂)‖ :=
      (S₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS₀_norm (norm_nonneg _))
    have h2 := norm_ltDriftDiffZeroMean_apply_le (κ := κ) hN hp_lo ht₀ ht' (ψ₁ - ψ₂)
    have hcoeff : C₀ * ((|κ| / betaParam N p ^ 2) * |t' - t₀|) ≤ 1 / 2 := by
      calc C₀ * ((|κ| / betaParam N p ^ 2) * |t' - t₀|)
          ≤ C₀ * ((|κ| / betaParam N p ^ 2) * (betaParam N p ^ 2 / (2 * (|κ| + 1) * C₀))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity)) hC₀.le
        _ = |κ| / (2 * (|κ| + 1)) := by
            have hβ2 : betaParam N p ^ 2 ≠ 0 := (sq_pos_of_pos hβ).ne'
            have hden : 2 * (|κ| + 1) * C₀ ≠ 0 := by positivity
            field_simp [hβ2, hden, hC₀.ne']
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [abs_nonneg κ]
    calc ‖S₀ (ltDriftDiffZeroMean N p t₀ t' κ (ψ₁ - ψ₂))‖
        ≤ C₀ * ((|κ| / betaParam N p ^ 2) * |t' - t₀| * ‖ψ₁ - ψ₂‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
      _ = (C₀ * ((|κ| / betaParam N p ^ 2) * |t' - t₀|)) * ‖ψ₁ - ψ₂‖ := by ring
      _ ≤ (1 / 2) * ‖ψ₁ - ψ₂‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  let φ := hContract.fixedPoint Φ
  have hfp : S₀ (f + ltDriftDiffZeroMean N p t₀ t' κ φ) = φ := hContract.fixedPoint_isFixedPt
  have hsol_t₀ : solvesLt N p t₀ κ (φ : WeightedC1ZeroSpace N p)
      ((f + ltDriftDiffZeroMean N p t₀ t' κ φ : zeroMeanC0Subspace N p) :
        WeightedC0Space N p) := by
    have hsol_S₀ := solvesLt_zeroMeanCLMOfSurj hN hp_lo hp_hi ht₀ hκ hapriori hsurj₀
      (f + ltDriftDiffZeroMean N p t₀ t' κ φ)
    rwa [show zeroMeanCLMOfSurj hN hp_lo hp_hi ht₀ hκ hapriori hsurj₀
        (f + ltDriftDiffZeroMean N p t₀ t' κ φ) = φ from hfp] at hsol_S₀
  exact ⟨φ, (solvesLt_iff_solvesLt_add_ltDriftDiffZeroMean hN hp_lo ht₀ ht' φ f).mpr hsol_t₀⟩

/-- **Unique solvability and uniform a priori bound for `L_t^±` on the zero-mean subspaces across
all `t ≥ 0`.** -/
theorem exists_zeroMean_lt_solution {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ f : zeroMeanC0Subspace N p,
      ∃ φ : zeroMeanC1Subspace N p,
        solvesLt N p t κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) ∧
        ‖φ‖ ≤ C * ‖f‖ ∧
        ∀ ψ : zeroMeanC1Subspace N p,
          solvesLt N p t κ (ψ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) → ψ = φ := by
  obtain ⟨C₀, hC₀_pos, hapriori⟩ := apriori_estimate_zeroMean hN hp_lo hp_hi hκ
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  let δ_step : ℝ := betaParam N p ^ 2 / (2 * (|κ| + 1) * C₀)
  have hδ_pos : 0 < δ_step := by dsimp only [δ_step]; positivity
  have hind : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (k : ℝ) * δ_step →
      ∀ f : zeroMeanC0Subspace N p, ∃ φ : zeroMeanC1Subspace N p,
        solvesLt N p t κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) := by
    intro k
    induction k with
    | zero =>
      intro t ht0 htle f
      have ht_eq : t = 0 := le_antisymm (by simpa using htle) ht0
      subst ht_eq
      exact ⟨_, (exists_zeroMean_t_zero_solution hN hp_lo hp_hi hκ f).exists.choose_spec⟩
    | succ k ih =>
      intro t ht0 htle f
      rcases le_or_gt t ((k : ℝ) * δ_step) with hle_k | hgt_k
      · exact ih ht0 hle_k f
      · let t₀ : ℝ := (k : ℝ) * δ_step
        have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
        have hsurj₀ : ∀ g : zeroMeanC0Subspace N p, ∃ φ : zeroMeanC1Subspace N p,
            solvesLt N p t₀ κ (φ : WeightedC1ZeroSpace N p) (g : WeightedC0Space N p) :=
          ih ht₀_nn le_rfl
        have hstep : |t - t₀| ≤ δ_step := by
          rw [abs_of_pos (sub_pos.mpr hgt_k)]
          push_cast at htle
          linarith [show t₀ = (k : ℝ) * δ_step from rfl]
        exact zeroMean_continuation_step hN hp_lo hp_hi ht₀_nn ht0 hκ hC₀_pos
          (fun hφ hf hsol ↦ hapriori ht₀_nn hφ hf hsol) hsurj₀ hstep f
  refine ⟨C₀, hC₀_pos, fun {t} ht f ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (t / δ_step)
  have htk : t ≤ (k : ℝ) * δ_step := ((div_lt_iff₀ hδ_pos).mp hk).le
  obtain ⟨φ, hsol⟩ := hind k ht htk f
  refine ⟨φ, hsol, hapriori ht φ.2 f.2 hsol, fun ψ hψ_sol ↦ Subtype.ext ?_⟩
  have hd : solvesLt N p t κ ((ψ : WeightedC1ZeroSpace N p) - (φ : WeightedC1ZeroSpace N p) :
      WeightedC1ZeroSpace N p) 0 := by
    simpa [WeightedC1ZeroSpace.coe_sub, sub_self] using solvesLt_sub hψ_sol hsol
  exact sub_eq_zero.mp (eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt hN hp_lo hp_hi ht hκ
    (Submodule.sub_mem _ ψ.2 φ.2) hd)

/-- For `3 ≤ N` and `N / (N - 1) < p < 2`, there exists a positive constant `C > 0` such that for
all `0 ≤ t` and `f ∈ zeroMeanC0Subspace N p`, there is a function `φ ∈ zeroMeanC1Subspace N p`
solving `L_t^+ φ = f` on `B_1 \ {0}` with `φ = 0` on `∂B_1` and `‖φ‖ ≤ C * ‖f‖`. -/
theorem exists_zeroMean_lt_pos_solution {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {f : WeightedC0Space N p},
      f ∈ zeroMeanC0Subspace N p →
      ∃ φ : WeightedC1ZeroSpace N p,
        φ ∈ zeroMeanC1Subspace N p ∧ solvesLt N p t p φ f ∧ ‖φ‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hsol⟩ := exists_zeroMean_lt_solution hN hp_lo hp_hi (Or.inl rfl)
  refine ⟨C, hC, fun {t} ht {f} hf ↦ ?_⟩
  obtain ⟨φ, hφ_sol, hφ_norm, -⟩ := hsol ht ⟨f, hf⟩
  exact ⟨φ.1, φ.2, hφ_sol, hφ_norm⟩

private noncomputable def zeroMeanSolverAux (N : ℕ) (p t κ : ℝ)
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht : 0 ≤ t) (hκ : κ = p ∨ κ = -p) :
    zeroMeanC0Subspace N p →L[ℝ] zeroMeanC1Subspace N p :=
  let hex_ap := apriori_estimate_zeroMean hN hp_lo hp_hi hκ
  let hex_sol := exists_zeroMean_lt_solution hN hp_lo hp_hi hκ
  zeroMeanCLMOfSurj hN hp_lo hp_hi ht hκ
    (fun hφ hf hsol ↦ (Classical.choose_spec hex_ap).2 ht hφ hf hsol)
    (fun f ↦ ⟨_, ((Classical.choose_spec hex_sol).2 ht f).choose_spec.1⟩)

/-- Bundled continuous linear inverse `zeroMeanC0Subspace N p →L[ℝ] zeroMeanC1Subspace N p` for
`L_t^κ` (`0 ≤ t`, `κ = p` or `κ = -p`), extended by `0` outside the admissible parameter regime. -/
noncomputable def zeroMeanSolver (N : ℕ) (p t κ : ℝ) :
    zeroMeanC0Subspace N p →L[ℝ] zeroMeanC1Subspace N p := by
  classical
  exact if h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ p < 2 ∧ 0 ≤ t ∧ (κ = p ∨ κ = -p) then
    zeroMeanSolverAux N p t κ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  else 0

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, `0 ≤ t`, and `κ = p ∨ κ = -p`,
`zeroMeanSolver N p t κ f` solves `solvesLt N p t κ` for `f`. -/
theorem solvesLt_zeroMeanSolver {N : ℕ} {p t κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht : 0 ≤ t) (hκ : κ = p ∨ κ = -p) (f : zeroMeanC0Subspace N p) :
    solvesLt N p t κ
      (zeroMeanSolver N p t κ f : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) := by
  have heq : zeroMeanSolver N p t κ = zeroMeanSolverAux N p t κ hN hp_lo hp_hi ht hκ := by
    unfold zeroMeanSolver
    split_ifs with h
    · rfl
    · exact absurd ⟨hN, hp_lo, hp_hi, ht, hκ⟩ h
  rw [heq]; unfold zeroMeanSolverAux
  let hex_ap := apriori_estimate_zeroMean hN hp_lo hp_hi hκ
  let hex_sol := exists_zeroMean_lt_solution hN hp_lo hp_hi hκ
  exact solvesLt_zeroMeanCLMOfSurj (C₀ := Classical.choose hex_ap) hN hp_lo hp_hi ht hκ
    (fun hφ hf hsol ↦ (Classical.choose_spec hex_ap).2 ht hφ hf hsol)
    (fun g ↦ ⟨_, ((Classical.choose_spec hex_sol).2 ht g).choose_spec.1⟩) f

/-- Uniqueness characterization of `zeroMeanSolver N p t κ f` on `zeroMeanC1Subspace N p`. -/
theorem zeroMeanSolver_unique {N : ℕ} {p t κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht : 0 ≤ t) (hκ : κ = p ∨ κ = -p)
    {φ : zeroMeanC1Subspace N p} {f : zeroMeanC0Subspace N p}
    (hsol : solvesLt N p t κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p)) :
    φ = zeroMeanSolver N p t κ f := by
  apply Subtype.ext
  have hsol0 := solvesLt_zeroMeanSolver hN hp_lo hp_hi ht hκ f
  have hd : solvesLt N p t κ
      ((φ : WeightedC1ZeroSpace N p) - (zeroMeanSolver N p t κ f : WeightedC1ZeroSpace N p) :
        WeightedC1ZeroSpace N p) 0 := by
    simpa [WeightedC1ZeroSpace.coe_sub, sub_self] using solvesLt_sub hsol hsol0
  exact sub_eq_zero.mp (eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt hN hp_lo hp_hi ht hκ
    (Submodule.sub_mem _ φ.2 (zeroMeanSolver N p t κ f).2) hd)

/-- Uniform (`t`-independent) operator norm bound for `zeroMeanSolver N p t κ` across `t ≥ 0` and
`κ ∈ {p, -p}`. -/
theorem exists_norm_zeroMeanSolver_le {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {κ : ℝ}, (κ = p ∨ κ = -p) →
      ‖zeroMeanSolver N p t κ‖ ≤ C := by
  obtain ⟨C_pos, hCp, hap_pos⟩ := apriori_estimate_zeroMean hN hp_lo hp_hi (Or.inl rfl)
  obtain ⟨C_neg, hCn, hap_neg⟩ := apriori_estimate_zeroMean hN hp_lo hp_hi (Or.inr rfl)
  refine ⟨C_pos + C_neg, add_pos hCp hCn, fun {t} ht {κ} hκ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hsol := solvesLt_zeroMeanSolver hN hp_lo hp_hi ht hκ f
  rcases hκ with hpos | hneg
  · rw [hpos] at hsol ⊢
    exact (hap_pos ht (zeroMeanSolver N p t p f).2 f.2 hsol).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
  · rw [hneg] at hsol ⊢
    exact (hap_neg ht (zeroMeanSolver N p t (-p) f).2 f.2 hsol).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))

/-! ### 3. Full-Space Scalar Solvers `ltSolverPos`, `ltSolverNeg` and Proposition 2.2 -/

/-- Bundled continuous linear right-inverse `WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p`
for `L_t^+` (`κ = p`), combining `radialZeroSolverPos` on `radialMeanC0 f` with `zeroMeanSolver`
on `zeroMeanPartC0 f`. -/
noncomputable def ltSolverPos (N : ℕ) (p t : ℝ) :
    WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p :=
  radialZeroSolverPos N p t +
    (zeroMeanC1Subspace N p).subtypeL.comp ((zeroMeanSolver N p t p).comp zeroMeanPartC0)

/-- Definitional expansion of `ltSolverPos`. -/
theorem ltSolverPos_def (N : ℕ) (p t : ℝ) (f : WeightedC0Space N p) :
    ltSolverPos N p t f = radialZeroSolverPos N p t f +
      (zeroMeanSolver N p t p (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p) := by rfl

/-- Bundled continuous linear right-inverse `WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p`
for `L_t^-` (`κ = -p`), combining `radialZeroSolverNeg` on `radialMeanC0 f` with `zeroMeanSolver`
on `zeroMeanPartC0 f`. -/
noncomputable def ltSolverNeg (N : ℕ) (p t : ℝ) :
    WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p :=
  radialZeroSolverNeg N p t +
    (zeroMeanC1Subspace N p).subtypeL.comp ((zeroMeanSolver N p t (-p)).comp zeroMeanPartC0)

/-- Definitional expansion of `ltSolverNeg`. -/
theorem ltSolverNeg_def (N : ℕ) (p t : ℝ) (f : WeightedC0Space N p) :
    ltSolverNeg N p t f = radialZeroSolverNeg N p t f +
      (zeroMeanSolver N p t (-p) (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p) := by rfl

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, and `0 ≤ t`, `ltSolverPos N p t f` solves
`L_t^+ φ = f` on `puncturedBallOpens N 1`. -/
theorem solvesLt_ltSolverPos {N : ℕ} {p t : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (f : WeightedC0Space N p) :
    solvesLt N p t p (ltSolverPos N p t f) f := by
  rw [ltSolverPos_def, WeightedC1ZeroSpace.coe_add]
  have h0 := solvesLt_radialZeroSolverPos hN hp_lo hp_hi ht f
  have h1 := solvesLt_zeroMeanSolver hN hp_lo hp_hi ht (Or.inl rfl) (zeroMeanPartC0 f)
  have hsum := solvesLt_add h0 h1
  rwa [← WeightedC0Space.coe_add, ← eq_radialMeanC0_add_zeroMeanPartC0 f] at hsum

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, and `0 ≤ t`, `ltSolverNeg N p t f` solves
`L_t^- φ = f` on `puncturedBallOpens N 1`. -/
theorem solvesLt_ltSolverNeg {N : ℕ} {p t : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (f : WeightedC0Space N p) :
    solvesLt N p t (-p) (ltSolverNeg N p t f) f := by
  rw [ltSolverNeg_def, WeightedC1ZeroSpace.coe_add]
  have h0 := solvesLt_radialZeroSolverNeg hN hp_lo hp_hi ht f
  have h1 := solvesLt_zeroMeanSolver hN hp_lo hp_hi ht (Or.inr rfl) (zeroMeanPartC0 f)
  have hsum := solvesLt_add h0 h1
  rwa [← WeightedC0Space.coe_add, ← eq_radialMeanC0_add_zeroMeanPartC0 f] at hsum

/-- Uniform (`t`-independent) operator norm bound for both `ltSolverPos` and `ltSolverNeg` across
all `0 ≤ t`. -/
theorem exists_norm_ltSolver_le {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
      ‖ltSolverPos N p t‖ ≤ C ∧ ‖ltSolverNeg N p t‖ ≤ C := by
  obtain ⟨C_rp, hCrp, hrp⟩ := norm_radialZeroSolverPos_le hN hp_lo hp_hi
  obtain ⟨C_rn, hCrn, hrn⟩ := norm_radialZeroSolverNeg_le hN hp_lo hp_hi
  obtain ⟨C_zm, hCzm, hzm⟩ := exists_norm_zeroMeanSolver_le hN hp_lo hp_hi
  let C : ℝ := C_rp + C_rn + 2 * C_zm
  refine ⟨C, by dsimp only [C]; positivity, fun {t} ht ↦ ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [C]; positivity) fun f ↦ ?_
    rw [ltSolverPos_def]
    have h1 : ‖radialZeroSolverPos N p t f‖ ≤ C_rp * ‖f‖ :=
      ((hrp ht).2 f).trans (mul_le_mul_of_nonneg_left (norm_radialMeanC0_le f) hCrp.le)
    have h2 : ‖(zeroMeanSolver N p t p (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p)‖ ≤
        (2 * C_zm) * ‖f‖ := by
      calc ‖zeroMeanSolver N p t p (zeroMeanPartC0 f)‖
          ≤ C_zm * ‖zeroMeanPartC0 f‖ :=
            ((zeroMeanSolver N p t p).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hzm ht (Or.inl rfl)) (norm_nonneg _))
        _ ≤ C_zm * (2 * ‖f‖) :=
            mul_le_mul_of_nonneg_left (norm_zeroMeanPartC0_le f) hCzm.le
        _ = (2 * C_zm) * ‖f‖ := by ring
    calc ‖radialZeroSolverPos N p t f +
            (zeroMeanSolver N p t p (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p)‖
        ≤ ‖radialZeroSolverPos N p t f‖ +
            ‖(zeroMeanSolver N p t p (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p)‖ :=
          norm_add_le _ _
      _ ≤ C_rp * ‖f‖ + (2 * C_zm) * ‖f‖ := add_le_add h1 h2
      _ ≤ C * ‖f‖ := by dsimp only [C]; nlinarith [norm_nonneg f]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [C]; positivity) fun f ↦ ?_
    rw [ltSolverNeg_def]
    have h1 : ‖radialZeroSolverNeg N p t f‖ ≤ C_rn * ‖f‖ :=
      ((hrn ht).2 f).trans (mul_le_mul_of_nonneg_left (norm_radialMeanC0_le f) hCrn.le)
    have h2 : ‖(zeroMeanSolver N p t (-p) (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p)‖ ≤
        (2 * C_zm) * ‖f‖ := by
      calc ‖zeroMeanSolver N p t (-p) (zeroMeanPartC0 f)‖
          ≤ C_zm * ‖zeroMeanPartC0 f‖ :=
            ((zeroMeanSolver N p t (-p)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hzm ht (Or.inr rfl)) (norm_nonneg _))
        _ ≤ C_zm * (2 * ‖f‖) :=
            mul_le_mul_of_nonneg_left (norm_zeroMeanPartC0_le f) hCzm.le
        _ = (2 * C_zm) * ‖f‖ := by ring
    calc ‖radialZeroSolverNeg N p t f +
            (zeroMeanSolver N p t (-p) (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p)‖
        ≤ ‖radialZeroSolverNeg N p t f‖ +
            ‖(zeroMeanSolver N p t (-p) (zeroMeanPartC0 f) : WeightedC1ZeroSpace N p)‖ :=
          norm_add_le _ _
      _ ≤ C_rn * ‖f‖ + (2 * C_zm) * ‖f‖ := add_le_add h1 h2
      _ ≤ C * ‖f‖ := by dsimp only [C]; nlinarith [norm_nonneg f]

/-- For `3 ≤ N` and `N / (N - 1) < p < 2`, there exists a positive constant `C > 0` such that for
all `0 ≤ t`, `κ = p` or `κ = -p`, and `f : WeightedC0Space N p`, there exists
`φ : WeightedC1ZeroSpace N p` solving `L_t^κ φ = f` on `B_1 \ {0}` (with `φ = 0` on `∂B_1`) and
satisfying `‖φ‖ ≤ C * ‖f‖`. -/
theorem exists_lt_solution {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {κ : ℝ}, (κ = p ∨ κ = -p) →
      ∀ f : WeightedC0Space N p,
        ∃ φ : WeightedC1ZeroSpace N p, solvesLt N p t κ φ f ∧ ‖φ‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_ltSolver_le hN hp_lo hp_hi
  refine ⟨C, hC, fun {t} ht {κ} hκ f ↦ ?_⟩
  rcases hκ with hpos | hneg
  · rw [hpos]
    exact ⟨ltSolverPos N p t f, solvesLt_ltSolverPos hN hp_lo hp_hi ht f,
      ((ltSolverPos N p t).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hnorm ht).1 (norm_nonneg f))⟩
  · rw [hneg]
    exact ⟨ltSolverNeg N p t f, solvesLt_ltSolverNeg hN hp_lo hp_hi ht f,
      ((ltSolverNeg N p t).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hnorm ht).2 (norm_nonneg f))⟩

/-! ### 4. Coupled Linearized System Solver `linearSystemSolver` and Proposition 2.1 -/

private noncomputable def linearSystemFst (N : ℕ) (p t : ℝ) :
    (WeightedC0Space N p × WeightedC0Space N p) →L[ℝ] WeightedC1ZeroSpace N p :=
  (2⁻¹ : ℝ) •
    ((ltSolverPos N p t).comp
      (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _) +
     (ltSolverNeg N p t).comp
      (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _))

private noncomputable def linearSystemSnd (N : ℕ) (p t : ℝ) :
    (WeightedC0Space N p × WeightedC0Space N p) →L[ℝ] WeightedC1ZeroSpace N p :=
  (2⁻¹ : ℝ) •
    ((ltSolverPos N p t).comp
      (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _) -
     (ltSolverNeg N p t).comp
      (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _))

/-- Bundled continuous linear right-inverse
`(WeightedC0Space N p × WeightedC0Space N p) →L[ℝ] CoupledC1Space N p` for the coupled linearized
system around `radialModel N p t`, defined by symmetric/antisymmetric decoupling
`φ = 2⁻¹ • (ltSolverPos (f + g) + ltSolverNeg (f - g))`,
`ψ = 2⁻¹ • (ltSolverPos (f + g) - ltSolverNeg (f - g))`. -/
noncomputable def linearSystemSolver (N : ℕ) (p t : ℝ) :
    (WeightedC0Space N p × WeightedC0Space N p) →L[ℝ] CoupledC1Space N p :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ
    (WeightedC1ZeroSpace N p) (WeightedC1ZeroSpace N p)).symm.toContinuousLinearMap.comp
      ((linearSystemFst N p t).prod (linearSystemSnd N p t))

/-- First component of `linearSystemSolver N p t (f, g)`. -/
@[simp, grind =]
theorem linearSystemSolver_fst (N : ℕ) (p t : ℝ) (f g : WeightedC0Space N p) :
    (linearSystemSolver N p t (f, g)).fst =
      (2⁻¹ : ℝ) • (ltSolverPos N p t (f + g) + ltSolverNeg N p t (f - g)) := by
  rfl

/-- Second component of `linearSystemSolver N p t (f, g)`. -/
@[simp, grind =]
theorem linearSystemSolver_snd (N : ℕ) (p t : ℝ) (f g : WeightedC0Space N p) :
    (linearSystemSolver N p t (f, g)).snd =
      (2⁻¹ : ℝ) • (ltSolverPos N p t (f + g) - ltSolverNeg N p t (f - g)) := by
  rfl

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, and `0 ≤ t`, the components `(φ, ψ)` of
`linearSystemSolver N p t (f, g)` solve `solvesLinearSystem N p t φ ψ f g`. -/
theorem solvesLinearSystem_linearSystemSolver {N : ℕ} {p t : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (f g : WeightedC0Space N p) :
    solvesLinearSystem N p t
      (linearSystemSolver N p t (f, g)).ofLp.1
      (linearSystemSolver N p t (f, g)).ofLp.2 f g := by
  let ζ₁ := ltSolverPos N p t (f + g)
  let ζ₂ := ltSolverNeg N p t (f - g)
  have h₁ : solvesLt N p t p ζ₁ ((f : Euc N → ℝ) + (g : Euc N → ℝ)) := by
    rw [← WeightedC0Space.coe_add]
    exact solvesLt_ltSolverPos hN hp_lo hp_hi ht (f + g)
  have h₂ : solvesLt N p t (-p) ζ₂ ((f : Euc N → ℝ) - (g : Euc N → ℝ)) := by
    rw [← WeightedC0Space.coe_sub]
    exact solvesLt_ltSolverNeg hN hp_lo hp_hi ht (f - g)
  have hlin := solvesLinearSystem_of_solvesLt hN hp_lo ht h₁ h₂
    ζ₁.continuousOn_puncturedClosedBall ζ₂.continuousOn_puncturedClosedBall
    (fun x hx ↦ ζ₁.apply_eq_zero_of_mem_sphere hx)
    (fun x hx ↦ ζ₂.apply_eq_zero_of_mem_sphere hx)
  have hcoe₁ : (((linearSystemSolver N p t (f, g)).ofLp.1 : WeightedC1ZeroSpace N p) :
      Euc N → ℝ) = (2⁻¹ : ℝ) • ((ζ₁ : Euc N → ℝ) + (ζ₂ : Euc N → ℝ)) := by
    rw [WithLp.ofLp_fst, linearSystemSolver_fst, WeightedC1ZeroSpace.coe_smul,
      WeightedC1ZeroSpace.coe_add]
  have hcoe₂ : (((linearSystemSolver N p t (f, g)).ofLp.2 : WeightedC1ZeroSpace N p) :
      Euc N → ℝ) = (2⁻¹ : ℝ) • ((ζ₁ : Euc N → ℝ) - (ζ₂ : Euc N → ℝ)) := by
    rw [WithLp.ofLp_snd, linearSystemSolver_snd, WeightedC1ZeroSpace.coe_smul,
      WeightedC1ZeroSpace.coe_sub]
  rwa [← hcoe₁, ← hcoe₂] at hlin

/-- Uniform (`t`-independent) `CoupledC1Space` bound on `linearSystemSolver N p t (f, g)` across
all `0 ≤ t`: `‖linearSystemSolver N p t (f, g)‖ ≤ C * ‖f‖ + C * ‖g‖`. -/
theorem exists_norm_linearSystemSolver_le {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ f g : WeightedC0Space N p,
      ‖linearSystemSolver N p t (f, g)‖ ≤ C * ‖f‖ + C * ‖g‖ := by
  obtain ⟨C₀, hC₀, hnorm⟩ := exists_norm_ltSolver_le hN hp_lo hp_hi
  refine ⟨2 * C₀, by positivity, fun {t} ht f g ↦ ?_⟩
  rw [norm_coupledC1Space, WithLp.ofLp_fst, WithLp.ofLp_snd, linearSystemSolver_fst,
    linearSystemSolver_snd]
  let ζ₁ := ltSolverPos N p t (f + g)
  let ζ₂ := ltSolverNeg N p t (f - g)
  have hφ : ‖(2⁻¹ : ℝ) • (ζ₁ + ζ₂)‖ ≤ (2⁻¹ : ℝ) * (‖ζ₁‖ + ‖ζ₂‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_add_le ζ₁ ζ₂) (by norm_num)
  have hψ : ‖(2⁻¹ : ℝ) • (ζ₁ - ζ₂)‖ ≤ (2⁻¹ : ℝ) * (‖ζ₁‖ + ‖ζ₂‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ζ₁ ζ₂) (by norm_num)
  have hζ₁ : ‖ζ₁‖ ≤ C₀ * (‖f‖ + ‖g‖) :=
    (((ltSolverPos N p t).le_opNorm (f + g)).trans
      (mul_le_mul_of_nonneg_right (hnorm ht).1 (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (norm_add_le f g) hC₀.le)
  have hζ₂ : ‖ζ₂‖ ≤ C₀ * (‖f‖ + ‖g‖) :=
    (((ltSolverNeg N p t).le_opNorm (f - g)).trans
      (mul_le_mul_of_nonneg_right (hnorm ht).2 (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le f g) hC₀.le)
  linarith

/-- For `3 ≤ N` and `N / (N - 1) < p < 2`, there exists a positive constant `C > 0` such that for
all `0 ≤ t` and all `f, g : WeightedC0Space N p`, there exist `φ, ψ : WeightedC1ZeroSpace N p`
solving the coupled linearized system `solvesLinearSystem N p t φ ψ f g` on `B_1 \ {0}` (with
`φ = ψ = 0` on `∂B_1`) and satisfying `‖φ‖ + ‖ψ‖ ≤ C * ‖f‖ + C * ‖g‖`. -/
theorem exists_linear_system_solution {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ f g : WeightedC0Space N p,
      ∃ φ ψ : WeightedC1ZeroSpace N p,
        solvesLinearSystem N p t φ ψ f g ∧ ‖φ‖ + ‖ψ‖ ≤ C * ‖f‖ + C * ‖g‖ := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_linearSystemSolver_le hN hp_lo hp_hi
  refine ⟨C, hC, fun {t} ht f g ↦ ?_⟩
  refine ⟨(linearSystemSolver N p t (f, g)).ofLp.1, (linearSystemSolver N p t (f, g)).ofLp.2,
    solvesLinearSystem_linearSystemSolver hN hp_lo hp_hi ht f g, ?_⟩
  rw [← norm_coupledC1Space]
  exact hnorm ht f g

end Papers.arxiv_2503_09818

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2508_12225.StateBound

import PaperLib.Optimization.Control.DiscreteLyapunov.Kreisselmeier

/-!
# Main Closed-Loop Stability and Set-Point Tracking Results (Theorem 1 and Remark 2)

This module formalizes Section V and its Appendix proof from Mohamad T. Shahab, *"Adaptive Control
with Set-Point Tracking and Linear-like Closed-loop Behavior"* (`arXiv:2508.12225v1`):

1. **Theorem 1(i) (`theorem_1_linear_like_bound`,
   lines 1179–1203)**: for every $\lambda \in (\underline{\lambda}, 1)$, there exists a uniform
   constant $\gamma > 0$ depending only on $(n, \mathcal{S}, \mathbf{A}^*, \lambda)$ such that for
   all $t_0 \in \mathbb{Z}$, $\theta \in \mathcal{S}$, $\boldsymbol{\phi}_0$ (any initial trajectory
   history), $\theta_0 \in \overline{\mathcal{S}}$, $\mu > 0$, $r \in \mathbb{R}$, and disturbance
   $w : \mathbb{Z} \to \mathbb{R}$,
   $$\|\phi(t)\| \le \gamma \lambda^{t - t_0} \|\phi(t_0)\| + \gamma(|r| + \sqrt{\mu}) +
   \gamma \sum_{j=t_0}^{t-1} \lambda^{t - 1 - j} |w(j)|, \quad t \ge t_0.$$
2. **Remark 2 (`remark_2_bounded_gain_with_bias`, lines 1237–1253)**: when $|w(t)| \le M_w$ for
   all $t \ge t_0$, summing the geometric series yields the bounded-gain-with-bias inequality
   $$\|\phi(t)\| \le \frac{\gamma}{1 - \lambda}\bigl(\lambda^{t - t_0} \|\phi(t_0)\| +
   M_w + |r| + \sqrt{\mu}\bigr), \quad t \ge t_0.$$
3. **Theorem 1(ii) (`theorem_1_asymptotic_tracking`, lines 1206–1208 & 2400–2562)**: when $w$ is
   constant for $t \ge t_0$, shifting to $t_1 = t_0 + 1$ with `effectiveDisturbance` makes
   $\overline{w}(t) = 0$ for all $t \ge t_1$, $\psi(t)$ is uniformly bounded, $e(t) \to 0$ and
   $\hat{\theta}(t+1) - \hat{\theta}(t) \to 0$, and the frozen-time Bézout difference identity
   (`\eqref{y_track2}`, augmented with the vanishing parameter-variation commutator) yields
   $\overline{y}(t) + \sum_{j=1}^{2n+1} a^*_j \overline{y}(t - j) \to 0$, so Schur stability of
   $\mathbf{A}^*(z^{-1})$ gives asymptotic set-point tracking $y(t) \to r$ as $t \to \infty$.

## Main declarations

- `Papers.arxiv_2508_12225.theorem_1_linear_like_bound`.
- `Papers.arxiv_2508_12225.remark_2_bounded_gain_with_bias`.
- `Papers.arxiv_2508_12225.frozen_time_bezout_output_identity`.
- `Papers.arxiv_2508_12225.theorem_1_asymptotic_tracking`.
- `Papers.arxiv_2508_12225.theorem_1_main`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Section V (`\label{theorem_main}`, Remark 2, lines 1161–1253):
    `theorem_1_linear_like_bound`, `remark_2_bounded_gain_with_bias`,
    `theorem_1_asymptotic_tracking`, `theorem_1_main`.
  - Appendix (`\label{y_track}`, lines 2353–2562):
    `theorem_1_linear_like_bound`, `frozen_time_bezout_output_identity`,
    `theorem_1_asymptotic_tracking`.

## Formalization Notes

None. (In lines 2463–2500, evaluating the certainty-equivalence control law
$\overline{u}(t - r) = K_{\hat{\theta}(t - r - 1)}^\top \psi(t - r - 1)$ at delayed times
introduces the time-varying parameter-variation commutator
$\sum_{r=1}^n b_r(\hat{\theta}(t-1)) (K_{\hat{\theta}(t-1-r)} - K_{\hat{\theta}(t-1)})^\top
\psi(t-1-r)$, which vanishes as $t \to \infty$ because $\hat{\theta}(t+1) - \hat{\theta}(t) \to 0$
and $\psi$ is bounded (`frozen_time_bezout_output_identity`, `theorem_1_asymptotic_tracking`);
likewise, causal pre-$t_0$ initial conditions $\phi(t_0)$ are handled independently of $w(t_0 - 1)$
via `effectiveDisturbance`.)
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2508_12225

/-! ### 1. Theorem 1(i): Linear-Like Exponential and Noise-Convolution Bound -/

section LinearLikeBound

private lemma sum_zpow_abs_diffDisturbance_le {lam : ℝ} (hlam_pos : 0 < lam) (w : ℤ → ℝ)
    {t₀ t : ℤ} (ht : t₀ < t) :
    ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w j| ≤
      lam⁻¹ * lam ^ (t - t₀) * |w (t₀ - 1)| +
        (1 + lam⁻¹) * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j| := by
  have hterm : ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w j| ≤
      (∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j|) +
        ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w (j - 1)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hexp : t - j - 1 = t - 1 - j := by omega
    rw [hexp, diffDisturbance_def, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (zpow_nonneg hlam_pos.le _)
  have hsplit : (∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w (j - 1)|) =
      lam ^ (t - 1 - t₀) * |w (t₀ - 1)| +
        ∑ j ∈ Finset.Ico (t₀ + 1) t, lam ^ (t - 1 - j) * |w (j - 1)| := by
    have hIco : Finset.Ico t₀ t = insert t₀ (Finset.Ico (t₀ + 1) t) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
  have hshift : (∑ j ∈ Finset.Ico (t₀ + 1) t, lam ^ (t - 1 - j) * |w (j - 1)|) =
      ∑ m ∈ Finset.Ico t₀ (t - 1), lam⁻¹ * (lam ^ (t - 1 - m) * |w m|) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      have hexp : t - 1 - j = (-1 : ℤ) + (t - 1 - (j - 1)) := by omega
      rw [hexp, zpow_add₀ hlam_pos.ne', zpow_neg_one, mul_assoc]
  have hsub_sum : (∑ m ∈ Finset.Ico t₀ (t - 1), lam⁻¹ * (lam ^ (t - 1 - m) * |w m|)) ≤
      lam⁻¹ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j| := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam_pos.le)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (by omega))
      (fun j _ _ ↦ mul_nonneg (zpow_nonneg hlam_pos.le _) (abs_nonneg _))
  have hhead_eq : lam ^ (t - 1 - t₀) * |w (t₀ - 1)| = lam⁻¹ * lam ^ (t - t₀) * |w (t₀ - 1)| := by
    have hexp : t - 1 - t₀ = (-1 : ℤ) + (t - t₀) := by omega
    rw [hexp, zpow_add₀ hlam_pos.ne', zpow_neg_one]
  linarith

/-- Uniform linear-like exponential and noise-convolution state bound:
under admissibility and nonzero static gain on `S`, and Schur stability of $\mathbf{A}^*(z^{-1})$,
for every $\lambda \in (\underline{\lambda}, 1)$ there exists $\gamma > 0$ depending only on
$(n, \mathcal{S}, \mathbf{A}^*, \lambda)$ such that for all closed-loop trajectories,
$$\|\phi(t)\| \le \gamma \lambda^{t - t_0} \|\phi(t_0)\| + \gamma(|r| + \sqrt{\mu}) +
\gamma \sum_{j=t_0}^{t-1} \lambda^{t - 1 - j} |w(j)|, \quad t \ge t_0.$$ -/
theorem theorem_1_linear_like_bound {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ}
    {lam : ℝ} (hlam_gt : underlineLambda n aStar < lam) (hlam_lt : lam < 1) :
    ∃ γ > 0, ∀ (t₀ : ℤ)
      (θ : EuclideanSpace ℝ (Fin (2 * n))) (hθ : θ ∈ S)
      (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))), θ₀ ∈ auxParamSet n S →
      ∀ (μ : ℝ), 0 < μ → ∀ (r : ℝ)
      (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))),
      IsClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₀ θ θ₀ y u w θHat →
      ∀ t ≥ t₀,
      ‖overallStateVec n y u t‖ ≤
        γ * lam ^ (t - t₀) * ‖overallStateVec n y u t₀‖ +
          γ * (|r| + Real.sqrt μ) +
          γ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j| := by
  have hlam_pos : 0 < lam := (underlineLambda_nonneg n aStar).trans_lt hlam_gt
  obtain ⟨γ_psi, hγ_psi_pos, hclaim1⟩ := claim_1_regressor_bound hS₁ hS₂ hlam_gt hlam_lt
  obtain ⟨C_φ, hCφ1, hrecon⟩ := exists_overallStateVec_bound_of_regressor hS₁ hS₂
  obtain ⟨C_io, hCio1, hio⟩ := exists_plant_io_bounds hS₁ hS₂
  let A_init : ℝ := γ_psi * (1 + lam⁻¹) * 2 +
    γ_psi * (1 + lam⁻¹) ^ 2 * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io
  let A_bias : ℝ := γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) +
    2 * γ_psi + 1
  let A_noise : ℝ := γ_psi * (1 + lam⁻¹) ^ 2 + 1
  let Γ : ℝ := max 1 (C_φ * max A_init (max A_bias A_noise))
  have hΓ1 : 1 ≤ Γ := le_max_left 1 _
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le hΓ1
  refine ⟨Γ, hΓ_pos, fun t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl t ht ↦ ?_⟩
  by_cases hteq : t = t₀
  · subst hteq
    simp only [sub_self, zpow_zero, mul_one, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (norm_nonneg _) hΓ1)
      (mul_nonneg hΓ_pos.le (by positivity))
  · have ht_gt : t₀ < t := lt_of_le_of_ne ht (Ne.symm hteq)
    have htm1_ge : t₀ ≤ t - 1 := by omega
    obtain ⟨hA, hB, _⟩ := hio θ hθ
    let w_eff := effectiveDisturbance n θ t₀ y u w
    have hcl_p := hcl.to_isPlantClosedLoopTrajectory
    have hcl_pu := (isPlantClosedLoopTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hcl_p
    let ψ := regressorVec n r y u
    have hstate := hrecon θ hθ r y u w_eff hcl_pu.1 t
    dsimp only [w_eff] at hstate
    rw [effectiveDisturbance_of_le n θ t₀ y u w htm1_ge] at hstate
    have hψt := hclaim1 t₀ θ hθ θ₀ hθ₀ μ hμ r y u w_eff θHat hcl_p t ht
    have hψtm1 := hclaim1 t₀ θ hθ θ₀ hθ₀ μ hμ r y u w_eff θHat hcl_p (t - 1) htm1_ge
    have hlam_tm1 : lam ^ (t - 1 - t₀) = lam⁻¹ * lam ^ (t - t₀) := by
      have hexp : t - 1 - t₀ = (-1 : ℤ) + (t - t₀) := by omega
      rw [hexp, zpow_add₀ hlam_pos.ne', zpow_neg_one]
    have hsum_tm1 :
        (∑ j ∈ Finset.Ico t₀ (t - 1), lam ^ (t - 1 - j - 1) * |diffDisturbance w_eff j|) ≤
        lam⁻¹ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j| := by
      have hterm :
          (∑ j ∈ Finset.Ico t₀ (t - 1), lam ^ (t - 1 - j - 1) * |diffDisturbance w_eff j|) =
          ∑ j ∈ Finset.Ico t₀ (t - 1), lam⁻¹ * (lam ^ (t - j - 1) * |diffDisturbance w_eff j|) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : t - 1 - j - 1 = (-1 : ℤ) + (t - j - 1) := by omega
        rw [hexp, zpow_add₀ hlam_pos.ne', zpow_neg_one, mul_assoc]
      rw [hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam_pos.le)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (by omega))
        (fun j _ _ ↦ mul_nonneg (zpow_nonneg hlam_pos.le _) (abs_nonneg _))
    have hψ_both : ‖ψ t‖ + ‖ψ (t - 1)‖ ≤
        γ_psi * (1 + lam⁻¹) * lam ^ (t - t₀) * ‖ψ t₀‖ +
          γ_psi * (1 + lam⁻¹) *
            ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j| +
          2 * γ_psi * Real.sqrt μ := by
      have h1 : γ_psi * lam ^ (t - 1 - t₀) * ‖ψ t₀‖ =
          γ_psi * lam⁻¹ * lam ^ (t - t₀) * ‖ψ t₀‖ := by rw [hlam_tm1]; ring
      have h2 :
          γ_psi * ∑ j ∈ Finset.Ico t₀ (t - 1), lam ^ (t - 1 - j - 1) * |diffDisturbance w_eff j| ≤
          γ_psi * lam⁻¹ *
            ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j| := by
        calc _ ≤ γ_psi * (lam⁻¹ *
                ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j|) :=
              mul_le_mul_of_nonneg_left hsum_tm1 hγ_psi_pos.le
          _ = γ_psi * lam⁻¹ *
                ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j| := by
              ring
      linarith
    have hw_diff := sum_zpow_abs_diffDisturbance_le hlam_pos w_eff ht_gt
    have hw_sum_eq : (∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w_eff j|) =
        ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j| := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [w_eff]
      rw [effectiveDisturbance_of_le n θ t₀ y u w (Finset.mem_Ico.mp hj).1]
    rw [hw_sum_eq] at hw_diff
    have hinit_ψ := norm_regressorVec_le_overallStateVec n r y u t₀
    have hprev_w := abs_disturbance_prev_le_overallStateVec hCio1 hA hB hcl_pu.1 t₀
    have hwtm1 : |w (t - 1)| ≤ ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j| := by
      have hmem : t - 1 ∈ Finset.Ico t₀ t := Finset.mem_Ico.mpr ⟨htm1_ge, by omega⟩
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ lam ^ (t - 1 - j) * |w j|)
        (fun j _ ↦ mul_nonneg (zpow_nonneg hlam_pos.le _) (abs_nonneg _)) hmem
      have hexp : t - 1 - (t - 1) = 0 := by omega
      rw [hexp, zpow_zero, one_mul] at hsingle
      exact hsingle
    let φ₀_norm := ‖overallStateVec n y u t₀‖
    let W_sum := ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j|
    have hφ₀_nonneg : 0 ≤ φ₀_norm := norm_nonneg _
    have hW_nonneg : 0 ≤ W_sum :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (zpow_nonneg hlam_pos.le _) (abs_nonneg _)
    have hlam_pow_nonneg : 0 ≤ lam ^ (t - t₀) := zpow_nonneg hlam_pos.le _
    have hinv_nonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
    have hcomb : ‖ψ t‖ + ‖ψ (t - 1)‖ + |r| + |w (t - 1)| ≤
        A_init * lam ^ (t - t₀) * φ₀_norm + A_bias * (|r| + Real.sqrt μ) + A_noise * W_sum := by
      have hsub1 : γ_psi * (1 + lam⁻¹) * lam ^ (t - t₀) * ‖ψ t₀‖ ≤
          γ_psi * (1 + lam⁻¹) * lam ^ (t - t₀) * (2 * φ₀_norm + ((n + 1 : ℕ) : ℝ) * |r|) :=
        mul_le_mul_of_nonneg_left hinit_ψ (by positivity)
      have hsub2 : γ_psi * (1 + lam⁻¹) *
          ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j| ≤
          γ_psi * (1 + lam⁻¹) *
            (lam⁻¹ * lam ^ (t - t₀) * (((2 * n + 1 : ℕ) : ℝ) * C_io * φ₀_norm) +
              (1 + lam⁻¹) * W_sum) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine hw_diff.trans (add_le_add ?_ le_rfl)
        exact mul_le_mul_of_nonneg_left hprev_w (by positivity)
      have hlam_le_one : lam ^ (t - t₀) ≤ 1 := by
        have heq : t - t₀ = ((t - t₀).toNat : ℤ) := by omega
        rw [heq, zpow_natCast]
        exact pow_le_one₀ hlam_pos.le hlam_lt.le
      have hr_pow : γ_psi * (1 + lam⁻¹) * lam ^ (t - t₀) * (((n + 1 : ℕ) : ℝ) * |r|) ≤
          γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * |r| := by
        calc _ = (γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * |r|) * lam ^ (t - t₀) := by ring
          _ ≤ (γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * |r|) * 1 :=
              mul_le_mul_of_nonneg_left hlam_le_one (by positivity)
          _ = γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * |r| := mul_one _
      dsimp only [A_init, A_bias, A_noise]
      calc ‖ψ t‖ + ‖ψ (t - 1)‖ + |r| + |w (t - 1)|
          ≤ (γ_psi * (1 + lam⁻¹) * lam ^ (t - t₀) * ‖ψ t₀‖ +
              γ_psi * (1 + lam⁻¹) *
                ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j| +
              2 * γ_psi * Real.sqrt μ) + |r| + W_sum := by
            linarith [hψ_both, hwtm1]
        _ ≤ (γ_psi * (1 + lam⁻¹) * lam ^ (t - t₀) * (2 * φ₀_norm + ((n + 1 : ℕ) : ℝ) * |r|) +
              γ_psi * (1 + lam⁻¹) *
                (lam⁻¹ * lam ^ (t - t₀) * (((2 * n + 1 : ℕ) : ℝ) * C_io * φ₀_norm) +
                  (1 + lam⁻¹) * W_sum) +
              2 * γ_psi * Real.sqrt μ) + |r| + W_sum := by
            linarith [hsub1, hsub2]
        _ = (γ_psi * (1 + lam⁻¹) * 2 +
              γ_psi * (1 + lam⁻¹) * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io) *
              lam ^ (t - t₀) * φ₀_norm +
            γ_psi * (1 + lam⁻¹) * lam ^ (t - t₀) * (((n + 1 : ℕ) : ℝ) * |r|) +
            (2 * γ_psi * Real.sqrt μ + |r|) +
            (γ_psi * (1 + lam⁻¹) ^ 2 + 1) * W_sum := by
            ring
        _ ≤ (γ_psi * (1 + lam⁻¹) * 2 +
              γ_psi * (1 + lam⁻¹) ^ 2 * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io) *
              lam ^ (t - t₀) * φ₀_norm +
            γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * |r| +
            (2 * γ_psi * Real.sqrt μ + |r|) +
            (γ_psi * (1 + lam⁻¹) ^ 2 + 1) * W_sum := by
            have hinv_le : γ_psi * (1 + lam⁻¹) * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io ≤
                γ_psi * (1 + lam⁻¹) ^ 2 * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io := by
              have hle : 1 + lam⁻¹ ≤ (1 + lam⁻¹) ^ 2 := by
                have : (1 : ℝ) ≤ 1 + lam⁻¹ := le_add_of_nonneg_right hinv_nonneg
                nlinarith
              gcongr
            have h1 : (γ_psi * (1 + lam⁻¹) * 2 +
                γ_psi * (1 + lam⁻¹) * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io) *
                lam ^ (t - t₀) * φ₀_norm ≤
                (γ_psi * (1 + lam⁻¹) * 2 +
                γ_psi * (1 + lam⁻¹) ^ 2 * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io) *
                lam ^ (t - t₀) * φ₀_norm := by
              gcongr
            linarith [h1, hr_pow]
        _ ≤ (γ_psi * (1 + lam⁻¹) * 2 +
              γ_psi * (1 + lam⁻¹) ^ 2 * lam⁻¹ * ((2 * n + 1 : ℕ) : ℝ) * C_io) *
              lam ^ (t - t₀) * φ₀_norm +
            (γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) + 2 * γ_psi + 1) *
              (|r| + Real.sqrt μ) +
            (γ_psi * (1 + lam⁻¹) ^ 2 + 1) * W_sum := by
            have hr_nn : 0 ≤ |r| := abs_nonneg r
            have hμ_nn : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
            have h1 : γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * |r| +
                (2 * γ_psi * Real.sqrt μ + |r|) ≤
                (γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) + 2 * γ_psi + 1) *
                  (|r| + Real.sqrt μ) := by
              have hle1 : γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * |r| ≤
                  γ_psi * (1 + lam⁻¹) * ((n + 1 : ℕ) : ℝ) * (|r| + Real.sqrt μ) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hμ_nn) (by positivity)
              have hle2 : 2 * γ_psi * Real.sqrt μ ≤ 2 * γ_psi * (|r| + Real.sqrt μ) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr_nn) (by positivity)
              have hle3 : |r| ≤ 1 * (|r| + Real.sqrt μ) := by linarith
              linarith
            linarith
    have hAinit_le : C_φ * A_init ≤ Γ :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (zero_le_one.trans hCφ1)).trans (le_max_right 1 _)
    have hAbias_le : C_φ * A_bias ≤ Γ :=
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
        (zero_le_one.trans hCφ1)).trans (le_max_right 1 _)
    have hAnoise_le : C_φ * A_noise ≤ Γ :=
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
        (zero_le_one.trans hCφ1)).trans (le_max_right 1 _)
    calc ‖overallStateVec n y u t‖
        ≤ C_φ * (‖ψ t‖ + ‖ψ (t - 1)‖ + |r| + |w (t - 1)|) := hstate
      _ ≤ C_φ * (A_init * lam ^ (t - t₀) * φ₀_norm +
            A_bias * (|r| + Real.sqrt μ) + A_noise * W_sum) :=
          mul_le_mul_of_nonneg_left hcomb (zero_le_one.trans hCφ1)
      _ = (C_φ * A_init) * lam ^ (t - t₀) * φ₀_norm +
            (C_φ * A_bias) * (|r| + Real.sqrt μ) + (C_φ * A_noise) * W_sum := by ring
      _ ≤ Γ * lam ^ (t - t₀) * φ₀_norm + Γ * (|r| + Real.sqrt μ) + Γ * W_sum := by
          gcongr

/-- Bounded-gain-with-bias inequality: for any uniform disturbance bound $|w(t)| \le M_w$
($t \ge t_0$), summing the geometric convolution series gives
$$\|\phi(t)\| \le \frac{\gamma}{1 - \lambda}\bigl(\lambda^{t - t_0} \|\phi(t_0)\| +
M_w + |r| + \sqrt{\mu}\bigr), \quad t \ge t_0.$$ -/
theorem remark_2_bounded_gain_with_bias {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ}
    {lam : ℝ} (hlam_gt : underlineLambda n aStar < lam) (hlam_lt : lam < 1) :
    ∃ γ > 0, ∀ (t₀ : ℤ)
      (θ : EuclideanSpace ℝ (Fin (2 * n))) (hθ : θ ∈ S)
      (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))), θ₀ ∈ auxParamSet n S →
      ∀ (μ : ℝ), 0 < μ → ∀ (r M_w : ℝ)
      (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))),
      IsClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₀ θ θ₀ y u w θHat →
      (∀ t ≥ t₀, |w t| ≤ M_w) →
      ∀ t ≥ t₀,
      ‖overallStateVec n y u t‖ ≤
        (γ / (1 - lam)) *
          (lam ^ (t - t₀) * ‖overallStateVec n y u t₀‖ + M_w + |r| + Real.sqrt μ) := by
  have hlam_pos : 0 < lam := (underlineLambda_nonneg n aStar).trans_lt hlam_gt
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  obtain ⟨γ, hγ_pos, hthm1⟩ := theorem_1_linear_like_bound hS₁ hS₂ hlam_gt hlam_lt
  refine ⟨γ, hγ_pos, fun t₀ θ hθ θ₀ hθ₀ μ hμ r M_w y u w θHat hcl hw t ht ↦ ?_⟩
  have hM_nonneg : 0 ≤ M_w := (abs_nonneg (w t₀)).trans (hw t₀ le_rfl)
  have hgeom : (∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j)) ≤ (1 - lam)⁻¹ := by
    let D : ℕ := (t - t₀).toNat
    have hsum_eq : (∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j)) = ∑ k ∈ Finset.range D, lam ^ k := by
      refine Finset.sum_bij (fun j _ ↦ (t - 1 - j).toNat) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        dsimp [D]
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨t - 1 - (k : ℤ), Finset.mem_Ico.mpr ⟨by dsimp [D] at hk; omega, by omega⟩,
          by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hnn : 0 ≤ t - 1 - j := by omega
        have hexp : t - 1 - j = ((t - 1 - j).toNat : ℤ) := by omega
        conv_lhs => rw [hexp, zpow_natCast]
    rw [hsum_eq]
    have htele : (1 - lam) * ∑ k ∈ Finset.range D, lam ^ k = 1 - lam ^ D := by
      induction D with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hle1 : (1 - lam) * ∑ k ∈ Finset.range D, lam ^ k ≤ 1 := by
      rw [htele]
      exact sub_le_self 1 (pow_nonneg hlam_pos.le D)
    rw [inv_eq_one_div, le_div_iff₀ h1m_pos, mul_comm]
    exact hle1
  have hconv : (∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j|) ≤ (1 - lam)⁻¹ * M_w := by
    calc ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j|
        ≤ ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * M_w := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (hw j (Finset.mem_Ico.mp hj).1)
            (zpow_nonneg hlam_pos.le _)
      _ = (∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j)) * M_w := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - lam)⁻¹ * M_w := mul_le_mul_of_nonneg_right hgeom hM_nonneg
  have h1le : 1 ≤ (1 - lam)⁻¹ := by
    rw [inv_eq_one_div, one_le_div h1m_pos]
    linarith
  have hγ_le : γ ≤ γ / (1 - lam) := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_right hγ_pos.le h1le
  have hbase := hthm1 t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl t ht
  calc ‖overallStateVec n y u t‖
      ≤ γ * lam ^ (t - t₀) * ‖overallStateVec n y u t₀‖ +
          γ * (|r| + Real.sqrt μ) +
          γ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j| := hbase
    _ ≤ (γ / (1 - lam)) * lam ^ (t - t₀) * ‖overallStateVec n y u t₀‖ +
          (γ / (1 - lam)) * (|r| + Real.sqrt μ) +
          γ * ((1 - lam)⁻¹ * M_w) := by
        gcongr
    _ = (γ / (1 - lam)) *
          (lam ^ (t - t₀) * ‖overallStateVec n y u t₀‖ + M_w + |r| + Real.sqrt μ) := by
        rw [div_eq_mul_inv]
        ring

end LinearLikeBound

/-! ### 2. Frozen-Time Bézout Output Identity and Theorem 1(ii) -/

section AsymptoticTracking

private noncomputable def evalShift (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ) (R : Polynomial ℝ) : ℝ :=
  ∑ d ∈ Finset.range (2 * n + 2), R.coeff d * yBar (s - ((2 * n + 1 - d : ℕ) : ℤ))

private lemma evalShift_add (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ) (R₁ R₂ : Polynomial ℝ) :
    evalShift n yBar s (R₁ + R₂) = evalShift n yBar s R₁ + evalShift n yBar s R₂ := by
  simp only [evalShift, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private lemma evalShift_sub (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ) (R₁ R₂ : Polynomial ℝ) :
    evalShift n yBar s (R₁ - R₂) = evalShift n yBar s R₁ - evalShift n yBar s R₂ := by
  simp only [evalShift, Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]

private lemma evalShift_sum {ι : Type*} (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ)
    (S_fin : Finset ι) (f : ι → Polynomial ℝ) :
    evalShift n yBar s (∑ i ∈ S_fin, f i) = ∑ i ∈ S_fin, evalShift n yBar s (f i) := by
  simp only [evalShift, Polynomial.finsetSum_coeff, Finset.sum_mul]
  exact Finset.sum_comm

private lemma evalShift_C_mul_X_pow (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ) (c : ℝ) (m : ℕ) :
    evalShift n yBar s (C c * X ^ m) =
      if m ≤ 2 * n + 1 then c * yBar (s - ((2 * n + 1 - m : ℕ) : ℤ)) else 0 := by
  simp only [evalShift, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ 2 * n + 1
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro d _ hne
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_lt : d < 2 * n + 2 := Finset.mem_range.mp hd
    have hne : d ≠ m := by omega
    simp [hne]

private lemma evalShift_charTargetPoly (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ)
    (aStar : Fin (2 * n + 1) → ℝ) :
    evalShift n yBar s (charTargetPoly n aStar) =
      yBar s + ∑ j : Fin (2 * n + 1), aStar j * yBar (s - 1 - (j.1 : ℤ)) := by
  rw [charTargetPoly_def, evalShift_add, evalShift_sum]
  have hlead : evalShift n yBar s (X ^ (2 * n + 1)) = yBar s := by
    have h1 : (X ^ (2 * n + 1) : Polynomial ℝ) = C 1 * X ^ (2 * n + 1) := by simp
    rw [h1, evalShift_C_mul_X_pow]
    simp
  rw [hlead]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalShift_C_mul_X_pow]
  have hj_le : j.1 ≤ 2 * n := Nat.lt_succ_iff.mp j.isLt
  have hle : 2 * n - j.1 ≤ 2 * n + 1 := by omega
  simp only [hle, ↓reduceIte]
  congr 1
  congr 1
  omega

private lemma evalShift_auxNumerPoly_mul_controllerPPoly (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    evalShift n yBar s (auxNumerPoly n θstar * controllerPPoly n aStar θstar) =
      ∑ r_idx : Fin n, auxB n θstar r_idx *
        ∑ j : Fin (n + 1), controllerPCoeff n aStar θstar j *
          yBar (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ)) := by
  rw [auxNumerPoly_def, controllerPPoly_def, Finset.sum_mul, evalShift_sum]
  refine Finset.sum_congr rfl fun r_idx _ ↦ ?_
  rw [Finset.mul_sum, evalShift_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpoly : C (auxB n θstar r_idx) * X ^ (n - 1 - r_idx.1) *
      (C (controllerPCoeff n aStar θstar j) * X ^ (n - j.1)) =
      C (auxB n θstar r_idx * controllerPCoeff n aStar θstar j) *
        X ^ ((n - 1 - r_idx.1) + (n - j.1)) := by
    rw [map_mul, pow_add]
    ring
  rw [hpoly, evalShift_C_mul_X_pow]
  have hr_le : r_idx.1 + 1 ≤ n := r_idx.isLt
  have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hle : (n - 1 - r_idx.1) + (n - j.1) ≤ 2 * n + 1 := by omega
  simp only [hle, ↓reduceIte, mul_assoc]
  congr 2
  congr 1
  omega

private lemma evalShift_auxDenomPoly_mul_controllerLPoly (n : ℕ) (yBar : ℤ → ℝ) (s : ℤ)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    evalShift n yBar s (auxDenomPoly n θstar * controllerLPoly n aStar θstar) =
      (yBar s - ∑ i : Fin (n + 1), auxA n θstar i * yBar (s - 1 - (i.1 : ℤ))) +
        ∑ j : Fin n, controllerLCoeff n aStar θstar j *
          (yBar (s - 1 - (j.1 : ℤ)) -
            ∑ i : Fin (n + 1), auxA n θstar i * yBar (s - 2 - (j.1 : ℤ) - (i.1 : ℤ))) := by
  rw [auxDenomPoly_def, controllerLPoly_def, mul_add, evalShift_add, sub_mul, evalShift_sub,
    Finset.sum_mul, evalShift_sum, Finset.mul_sum, evalShift_sum]
  have h00 : evalShift n yBar s (X ^ (n + 1) * X ^ n) = yBar s := by
    have hp : (X ^ (n + 1) * X ^ n : Polynomial ℝ) = C 1 * X ^ (2 * n + 1) := by
      rw [← pow_add, C_1, one_mul, show n + 1 + n = 2 * n + 1 by ring]
    rw [hp, evalShift_C_mul_X_pow]
    simp
  have h01 : (∑ i : Fin (n + 1),
      evalShift n yBar s (C (auxA n θstar i) * X ^ (n - i.1) * X ^ n)) =
      ∑ i : Fin (n + 1), auxA n θstar i * yBar (s - 1 - (i.1 : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp : C (auxA n θstar i) * X ^ (n - i.1) * X ^ n =
        C (auxA n θstar i) * X ^ ((n - i.1) + n) := by rw [pow_add]; ring
    rw [hp, evalShift_C_mul_X_pow]
    have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hle : (n - i.1) + n ≤ 2 * n + 1 := by omega
    simp only [hle, ↓reduceIte]
    congr 1
    congr 1
    omega
  have h1 : (∑ j : Fin n,
      evalShift n yBar s
        ((X ^ (n + 1) - ∑ i : Fin (n + 1), C (auxA n θstar i) * X ^ (n - i.1)) *
          (C (controllerLCoeff n aStar θstar j) * X ^ (n - 1 - j.1)))) =
      ∑ j : Fin n, controllerLCoeff n aStar θstar j *
        (yBar (s - 1 - (j.1 : ℤ)) -
          ∑ i : Fin (n + 1), auxA n θstar i * yBar (s - 2 - (j.1 : ℤ) - (i.1 : ℤ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_mul, evalShift_sub, Finset.sum_mul, evalShift_sum, mul_sub, Finset.mul_sum]
    have h1a : evalShift n yBar s
        (X ^ (n + 1) * (C (controllerLCoeff n aStar θstar j) * X ^ (n - 1 - j.1))) =
        controllerLCoeff n aStar θstar j * yBar (s - 1 - (j.1 : ℤ)) := by
      have hp : X ^ (n + 1) * (C (controllerLCoeff n aStar θstar j) * X ^ (n - 1 - j.1)) =
          C (controllerLCoeff n aStar θstar j) * X ^ ((n + 1) + (n - 1 - j.1)) := by
        rw [pow_add]; ring
      rw [hp, evalShift_C_mul_X_pow]
      have hj_le : j.1 + 1 ≤ n := j.isLt
      have hle : (n + 1) + (n - 1 - j.1) ≤ 2 * n + 1 := by omega
      simp only [hle, ↓reduceIte]
      congr 1
      congr 1
      omega
    have h1b : (∑ i : Fin (n + 1),
        evalShift n yBar s
          (C (auxA n θstar i) * X ^ (n - i.1) *
            (C (controllerLCoeff n aStar θstar j) * X ^ (n - 1 - j.1)))) =
        ∑ i : Fin (n + 1), controllerLCoeff n aStar θstar j *
          (auxA n θstar i * yBar (s - 2 - (j.1 : ℤ) - (i.1 : ℤ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : C (auxA n θstar i) * X ^ (n - i.1) *
          (C (controllerLCoeff n aStar θstar j) * X ^ (n - 1 - j.1)) =
          C (controllerLCoeff n aStar θstar j * auxA n θstar i) *
            X ^ ((n - i.1) + (n - 1 - j.1)) := by
        rw [map_mul, pow_add]; ring
      rw [hp, evalShift_C_mul_X_pow]
      have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.isLt
      have hj_le : j.1 + 1 ≤ n := j.isLt
      have hle : (n - i.1) + (n - 1 - j.1) ≤ 2 * n + 1 := by omega
      simp only [hle, ↓reduceIte, mul_assoc]
      congr 2
      congr 1
      omega
    rw [h1a, h1b]
  rw [h00, h01, h1]

private lemma yBar_sub_auxA_eq_predictionError_add_auxB (n : ℕ) (r : ℝ) (y u : ℤ → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (t : ℤ) :
    trackingError r y (t + 1) -
        (∑ i : Fin (n + 1), auxA n θstar i * trackingError r y (t - (i.1 : ℤ))) =
      predictionError (trackingError r y (t + 1)) (regressorVec n r y u t) θstar +
        ∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (t - (r_idx.1 : ℤ)) := by
  rw [predictionError_def, PiLp.inner_apply]
  have hsplit : (∑ k : Fin (2 * n + 1),
      inner ℝ (regressorVec n r y u t k) (θstar k)) =
      (∑ i : Fin (n + 1), auxA n θstar i * trackingError r y (t - (i.1 : ℤ))) +
      (∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (t - (r_idx.1 : ℤ))) := by
    let f : ℕ → ℝ := fun k ↦
      if hk : k < 2 * n + 1 then
        inner ℝ (regressorVec n r y u t ⟨k, hk⟩) (θstar ⟨k, hk⟩)
      else 0
    have h1 : (∑ k : Fin (2 * n + 1), inner ℝ (regressorVec n r y u t k) (θstar k)) =
        ∑ k ∈ Finset.range (2 * n + 1), f k := by
      have hf : (∑ k : Fin (2 * n + 1), inner ℝ (regressorVec n r y u t k) (θstar k)) =
          ∑ k : Fin (2 * n + 1), f k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f, k.isLt, ↓reduceDIte]
      rw [hf, Fin.sum_univ_eq_sum_range]
    have h2 : (∑ k ∈ Finset.range (n + 1), f k) =
        ∑ i : Fin (n + 1), auxA n θstar i * trackingError r y (t - (i.1 : ℤ)) := by
      rw [← Fin.sum_univ_eq_sum_range f (n + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < 2 * n + 1 := by omega
      simp only [f, hi, ↓reduceDIte, RCLike.inner_apply, conj_trivial]
      have hreg : (regressorVec n r y u t).ofLp ⟨i.1, hi⟩ =
          trackingError r y (t - (i.1 : ℤ)) :=
        regressorVec_apply_castAdd n r y u t i
      have haux : θstar.ofLp ⟨i.1, hi⟩ = auxA n θstar i := (auxA_def n θstar i).symm
      rw [hreg, haux, mul_comm]
    have h3 : (∑ k ∈ Finset.range n, f (n + 1 + k)) =
        ∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (t - (r_idx.1 : ℤ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (n + 1 + k)) n]
      refine Finset.sum_congr rfl fun r_idx _ ↦ ?_
      have hr : n + 1 + r_idx.1 < 2 * n + 1 := by omega
      simp only [f, hr, ↓reduceDIte, RCLike.inner_apply, conj_trivial]
      have hreg : (regressorVec n r y u t).ofLp ⟨n + 1 + r_idx.1, hr⟩ =
          diffInput u (t - (r_idx.1 : ℤ)) :=
        regressorVec_apply_natAdd n r y u t r_idx
      have haux : θstar.ofLp ⟨n + 1 + r_idx.1, hr⟩ = auxB n θstar r_idx :=
        (auxB_def n θstar r_idx).symm
      rw [hreg, haux, mul_comm]
    have hrange_eq : Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) :=
      congr_arg Finset.range (by ring)
    rw [h1, hrange_eq, Finset.sum_range_add, h2, h3]
  rw [hsplit]
  ring

private lemma diffInput_add_controlGainVec_inner (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (r : ℝ) (y u : ℤ → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (t : ℤ) :
    diffInput u (t + 1) +
        (∑ j : Fin n, controllerLCoeff n aStar θstar j * diffInput u (t - (j.1 : ℤ))) +
        (∑ j : Fin (n + 1),
          controllerPCoeff n aStar θstar j * trackingError r y (t - (j.1 : ℤ))) =
      diffInput u (t + 1) - inner ℝ (controlGainVec n aStar θstar) (regressorVec n r y u t) := by
  rw [PiLp.inner_apply]
  have hsplit : (∑ k : Fin (2 * n + 1),
      inner ℝ (controlGainVec n aStar θstar k) (regressorVec n r y u t k)) =
      -(∑ j : Fin (n + 1),
          controllerPCoeff n aStar θstar j * trackingError r y (t - (j.1 : ℤ))) -
      (∑ j : Fin n, controllerLCoeff n aStar θstar j * diffInput u (t - (j.1 : ℤ))) := by
    let f : ℕ → ℝ := fun k ↦
      if hk : k < 2 * n + 1 then
        inner ℝ (controlGainVec n aStar θstar ⟨k, hk⟩) (regressorVec n r y u t ⟨k, hk⟩)
      else 0
    have h1 : (∑ k : Fin (2 * n + 1),
        inner ℝ (controlGainVec n aStar θstar k) (regressorVec n r y u t k)) =
        ∑ k ∈ Finset.range (2 * n + 1), f k := by
      have hf : (∑ k : Fin (2 * n + 1),
          inner ℝ (controlGainVec n aStar θstar k) (regressorVec n r y u t k)) =
          ∑ k : Fin (2 * n + 1), f k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f, k.isLt, ↓reduceDIte]
      rw [hf, Fin.sum_univ_eq_sum_range]
    have h2 : (∑ k ∈ Finset.range (n + 1), f k) =
        -(∑ j : Fin (n + 1),
          controllerPCoeff n aStar θstar j * trackingError r y (t - (j.1 : ℤ))) := by
      rw [← Fin.sum_univ_eq_sum_range f (n + 1), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 < 2 * n + 1 := by omega
      simp only [f, hj, ↓reduceDIte, RCLike.inner_apply, conj_trivial]
      have hcg : (controlGainVec n aStar θstar).ofLp ⟨j.1, hj⟩ =
          -controllerPCoeff n aStar θstar j :=
        controlGainVec_apply_castAdd n aStar θstar j
      have hreg : (regressorVec n r y u t).ofLp ⟨j.1, hj⟩ =
          trackingError r y (t - (j.1 : ℤ)) :=
        regressorVec_apply_castAdd n r y u t j
      change (regressorVec n r y u t).ofLp ⟨j.1, hj⟩ *
          (controlGainVec n aStar θstar).ofLp ⟨j.1, hj⟩ = _
      rw [hcg, hreg]
      ring
    have h3 : (∑ k ∈ Finset.range n, f (n + 1 + k)) =
        -(∑ j : Fin n, controllerLCoeff n aStar θstar j * diffInput u (t - (j.1 : ℤ))) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (n + 1 + k)) n, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : n + 1 + j.1 < 2 * n + 1 := by omega
      simp only [f, hj, ↓reduceDIte, RCLike.inner_apply, conj_trivial]
      have hcg : (controlGainVec n aStar θstar).ofLp ⟨n + 1 + j.1, hj⟩ =
          -controllerLCoeff n aStar θstar j :=
        controlGainVec_apply_natAdd n aStar θstar j
      have hreg : (regressorVec n r y u t).ofLp ⟨n + 1 + j.1, hj⟩ =
          diffInput u (t - (j.1 : ℤ)) :=
        regressorVec_apply_natAdd n r y u t j
      change (regressorVec n r y u t).ofLp ⟨n + 1 + j.1, hj⟩ *
          (controlGainVec n aStar θstar).ofLp ⟨n + 1 + j.1, hj⟩ = _
      rw [hcg, hreg]
      ring
    have hrange_eq : Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) :=
      congr_arg Finset.range (by ring)
    rw [h1, hrange_eq, Finset.sum_range_add, h2, h3]
    ring
  rw [hsplit]
  ring

/-- Time-domain Bézout output identity:
for every closed-loop trajectory and every $s \ge t_0 + n + 1$, evaluating the Bézout polynomial
identity at $\theta^* = \hat{\theta}(s - 1)$ yields
$$e(s) + \sum_{j=1}^n l_j(s-1) e_{\hat{\theta}(s-1)}(s-j) +
\sum_{r=1}^n b_r(\hat{\theta}(s-1)) \bigl(K_{\hat{\theta}(s-1-r)} - K_{\hat{\theta}(s-1)}\bigr)^\top
\psi(s-1-r) = \overline{y}(s) + \sum_{j=1}^{2n+1} a^*_j \overline{y}(s - j),$$
where $e_{\hat{\theta}(s-1)}(s-j) = \overline{y}(s-j) - \psi(s-1-j)^\top \hat{\theta}(s-1)$. -/
theorem frozen_time_bezout_output_identity {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} (hθ : θ ∈ S)
    {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))} (hθ₀ : θ₀ ∈ auxParamSet n S)
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₀ θ θ₀ y u w θHat)
    {s : ℤ} (hs : t₀ + (n : ℤ) + 1 ≤ s) :
    let yBar := trackingError r y
    let ψ := regressorVec n r y u
    let θstar := θHat (s - 1)
    predictionError (yBar s) (ψ (s - 1)) θstar +
      (∑ j : Fin n, controllerLCoeff n aStar θstar j *
        predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar) +
      (∑ r_idx : Fin n, auxB n θstar r_idx *
        inner ℝ (controlGainVec n aStar (θHat (s - 2 - (r_idx.1 : ℤ))) -
          controlGainVec n aStar θstar) (ψ (s - 2 - (r_idx.1 : ℤ)))) =
      yBar s + ∑ j : Fin (2 * n + 1), aStar j * yBar (s - 1 - (j.1 : ℤ)) := by
  intro yBar ψ θstar
  have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain ⟨θ, hθ⟩ hS₂
  have hcl_u := (isClosedLoopTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hcl
  have hθstar : θstar ∈ auxParamSet n S := hcl.θHat_mem_auxParamSet hθ₀ (by omega)
  have hcop := isCoprime_auxPoly_of_mem_auxParamSet hn hS₁ hS₂ hθstar
  have hbez := congrArg (evalShift n yBar s) (bezout_controller_eq aStar hcop)
  rw [evalShift_add, evalShift_auxDenomPoly_mul_controllerLPoly,
    evalShift_auxNumerPoly_mul_controllerPPoly, evalShift_charTargetPoly] at hbez
  have hhead := yBar_sub_auxA_eq_predictionError_add_auxB n r y u θstar (s - 1)
  have hs0 : s - 1 + 1 = s := by omega
  rw [hs0] at hhead
  have htail : ∀ j : Fin n,
      yBar (s - 1 - (j.1 : ℤ)) -
        (∑ i : Fin (n + 1), auxA n θstar i * yBar (s - 2 - (j.1 : ℤ) - (i.1 : ℤ))) =
      predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar +
        ∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ)) := by
    intro j
    have h := yBar_sub_auxA_eq_predictionError_add_auxB n r y u θstar (s - 2 - (j.1 : ℤ))
    have hsj : s - 2 - (j.1 : ℤ) + 1 = s - 1 - (j.1 : ℤ) := by omega
    rw [hsj] at h
    exact h
  rw [hhead] at hbez
  simp_rw [htail] at hbez
  have hswap : (∑ j : Fin n, controllerLCoeff n aStar θstar j *
      ∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ))) =
      ∑ r_idx : Fin n, auxB n θstar r_idx *
        ∑ j : Fin n, controllerLCoeff n aStar θstar j *
          diffInput u (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r_idx _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ) = s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ) := by omega
    rw [hsub]
    ring
  have hcontrol_r : ∀ r_idx : Fin n,
      auxB n θstar r_idx *
        (diffInput u (s - 1 - (r_idx.1 : ℤ)) +
          (∑ j : Fin n, controllerLCoeff n aStar θstar j *
            diffInput u (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ))) +
          (∑ j : Fin (n + 1), controllerPCoeff n aStar θstar j *
            yBar (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ)))) =
      auxB n θstar r_idx *
        inner ℝ (controlGainVec n aStar (θHat (s - 2 - (r_idx.1 : ℤ))) -
          controlGainVec n aStar θstar) (ψ (s - 2 - (r_idx.1 : ℤ))) := by
    intro r_idx
    congr 1
    have h1 := diffInput_add_controlGainVec_inner n aStar r y u θstar (s - 2 - (r_idx.1 : ℤ))
    have hsr : s - 2 - (r_idx.1 : ℤ) + 1 = s - 1 - (r_idx.1 : ℤ) := by omega
    rw [hsr] at h1
    have hr_le : r_idx.1 + 1 ≤ n := r_idx.isLt
    have hctrl := hcl_u.2.2.2 (s - 1 - (r_idx.1 : ℤ)) (by omega)
    have hsr2 : s - 1 - (r_idx.1 : ℤ) - 1 = s - 2 - (r_idx.1 : ℤ) := by omega
    rw [hsr2] at hctrl
    rw [h1, hctrl, inner_sub_left]
  simp_rw [mul_add, Finset.sum_add_distrib] at hbez
  have hcomb_r : (∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 1 - (r_idx.1 : ℤ))) +
      ∑ j : Fin n, controllerLCoeff n aStar θstar j *
        (predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar +
          ∑ r_idx : Fin n, auxB n θstar r_idx *
            diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ))) +
      ∑ r_idx : Fin n, auxB n θstar r_idx *
        ∑ j : Fin (n + 1), controllerPCoeff n aStar θstar j *
          yBar (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ)) =
      (∑ j : Fin n, controllerLCoeff n aStar θstar j *
        predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar) +
      ∑ r_idx : Fin n, auxB n θstar r_idx *
        inner ℝ (controlGainVec n aStar (θHat (s - 2 - (r_idx.1 : ℤ))) -
          controlGainVec n aStar θstar) (ψ (s - 2 - (r_idx.1 : ℤ))) := by
    let R1 := ∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 1 - (r_idx.1 : ℤ))
    let L_err := ∑ j : Fin n, controllerLCoeff n aStar θstar j *
      predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar
    let L_B := ∑ j : Fin n, controllerLCoeff n aStar θstar j *
      ∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ))
    let R_P := ∑ r_idx : Fin n, auxB n θstar r_idx *
      ∑ j : Fin (n + 1), controllerPCoeff n aStar θstar j *
        yBar (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ))
    have hdistL : (∑ j : Fin n, controllerLCoeff n aStar θstar j *
        (predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar +
          ∑ r_idx : Fin n, auxB n θstar r_idx *
            diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ)))) = L_err + L_B := by
      simp only [L_err, L_B, mul_add, Finset.sum_add_distrib]
    change R1 + _ + R_P = L_err + _
    rw [hdistL]
    calc R1 + (L_err + L_B) + R_P
        = L_err + (R1 + L_B + R_P) := by abel
      _ = L_err + ((∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 1 - (r_idx.1 : ℤ))) +
            (∑ r_idx : Fin n, auxB n θstar r_idx *
              ∑ j : Fin n, controllerLCoeff n aStar θstar j *
                diffInput u (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ))) + R_P) := by
          dsimp only [R1, L_B]; rw [hswap]
      _ = L_err + ∑ r_idx : Fin n, auxB n θstar r_idx *
            inner ℝ (controlGainVec n aStar (θHat (s - 2 - (r_idx.1 : ℤ))) -
              controlGainVec n aStar θstar) (ψ (s - 2 - (r_idx.1 : ℤ))) := by
          congr 1
          dsimp only [R_P]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r_idx _ ↦ ?_
          rw [← mul_add, ← mul_add]
          exact hcontrol_r r_idx
  have hlhs_eq : predictionError (yBar s) (ψ (s - 1)) θstar +
      (∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 1 - (r_idx.1 : ℤ))) +
      ((∑ j : Fin n, controllerLCoeff n aStar θstar j *
          predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar) +
        (∑ j : Fin n, controllerLCoeff n aStar θstar j *
          ∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ)))) +
      ∑ r_idx : Fin n, auxB n θstar r_idx *
        ∑ j : Fin (n + 1), controllerPCoeff n aStar θstar j *
          yBar (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ)) =
      predictionError (yBar s) (ψ (s - 1)) θstar +
        (∑ j : Fin n, controllerLCoeff n aStar θstar j *
          predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar) +
        (∑ r_idx : Fin n, auxB n θstar r_idx *
          inner ℝ (controlGainVec n aStar (θHat (s - 2 - (r_idx.1 : ℤ))) -
            controlGainVec n aStar θstar) (ψ (s - 2 - (r_idx.1 : ℤ)))) := by
    have hdistL : (∑ j : Fin n, controllerLCoeff n aStar θstar j *
        (predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar +
          ∑ r_idx : Fin n, auxB n θstar r_idx *
            diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ)))) =
        (∑ j : Fin n, controllerLCoeff n aStar θstar j *
          predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar) +
        (∑ j : Fin n, controllerLCoeff n aStar θstar j *
          ∑ r_idx : Fin n, auxB n θstar r_idx *
            diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    calc _ = predictionError (yBar s) (ψ (s - 1)) θstar +
          ((∑ r_idx : Fin n, auxB n θstar r_idx * diffInput u (s - 1 - (r_idx.1 : ℤ))) +
            ∑ j : Fin n, controllerLCoeff n aStar θstar j *
              (predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar +
                ∑ r_idx : Fin n, auxB n θstar r_idx *
                  diffInput u (s - 2 - (j.1 : ℤ) - (r_idx.1 : ℤ))) +
            ∑ r_idx : Fin n, auxB n θstar r_idx *
              ∑ j : Fin (n + 1), controllerPCoeff n aStar θstar j *
                yBar (s - 2 - (r_idx.1 : ℤ) - (j.1 : ℤ))) := by
          rw [hdistL]; abel
      _ = predictionError (yBar s) (ψ (s - 1)) θstar +
          ((∑ j : Fin n, controllerLCoeff n aStar θstar j *
              predictionError (yBar (s - 1 - (j.1 : ℤ))) (ψ (s - 2 - (j.1 : ℤ))) θstar) +
            ∑ r_idx : Fin n, auxB n θstar r_idx *
              inner ℝ (controlGainVec n aStar (θHat (s - 2 - (r_idx.1 : ℤ))) -
                controlGainVec n aStar θstar) (ψ (s - 2 - (r_idx.1 : ℤ)))) := by
          rw [hcomb_r]
      _ = _ := by abel
  rw [← hlhs_eq]
  exact hbez

/-- Asymptotic set-point tracking: under admissibility and nonzero static gain on `S`, and Schur
stability of $\mathbf{A}^*(z^{-1})$, whenever the disturbance $w$ is constant for $t \ge t_0$,
the plant output converges asymptotically to the set-point: $y(t_0 + k) \to r$ as $k \to \infty$. -/
theorem theorem_1_asymptotic_tracking {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ} (hSchur : IsSchurTargetPoly n aStar)
    {μ r : ℝ} (hμ : 0 < μ) {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} (hθ : θ ∈ S)
    {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))} (hθ₀ : θ₀ ∈ auxParamSet n S)
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₀ θ θ₀ y u w θHat)
    (hw_const : ∃ w₀ : ℝ, ∀ t ≥ t₀, w t = w₀) :
    Tendsto (fun k : ℕ ↦ y (t₀ + (k : ℤ))) atTop (𝓝 r) := by
  have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain ⟨θ, hθ⟩ hS₂
  obtain ⟨w₀, hw₀⟩ := hw_const
  let lam : ℝ := (underlineLambda n aStar + 1) / 2
  have hlam_gt : underlineLambda n aStar < lam := by
    have hlt := underlineLambda_lt_one hSchur
    dsimp [lam]; linarith
  have hlam_lt : lam < 1 := by
    have hlt := underlineLambda_lt_one hSchur
    dsimp [lam]; linarith
  have hlam_pos : 0 < lam := (underlineLambda_nonneg n aStar).trans_lt hlam_gt
  obtain ⟨γ, hγ_pos, hclaim1⟩ := claim_1_regressor_bound hS₁ hS₂ hlam_gt hlam_lt
  obtain ⟨K_bar, hK_pos, hK⟩ := exists_lipschitz_controlGainVec_on_auxParamSet hS₁ hS₂ aStar
  obtain ⟨s_bar, hs_pos, hs⟩ := exists_auxParamDiam hS₁.2.1
  let t₁ : ℤ := t₀ + 1
  let w_eff := effectiveDisturbance n θ t₀ y u w
  have hcl_p := hcl.to_isPlantClosedLoopTrajectory
  have hcl_pu := (isPlantClosedLoopTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hcl_p
  have hcl1_p : IsPlantClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₁ θ (θHat t₁)
      y u w_eff θHat :=
    (isPlantClosedLoopTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hcl_pu.1, rfl, fun t ht ↦ hcl_pu.2.2.1 t (by omega), fun t ht ↦ hcl_pu.2.2.2 t (by omega)⟩
  have hcl1_c : IsClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₁ θ (θHat t₁)
      y u w_eff θHat := hcl1_p.to_isClosedLoopTrajectory
  have hcl1_cu := (isClosedLoopTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hcl1_c
  have hθ₁ : θHat t₁ ∈ auxParamSet n S := hcl.θHat_mem_auxParamSet hθ₀ (by omega)
  have hw_eff_const : ∀ t ≥ t₁ - 1, w_eff t = w₀ := by
    intro t ht
    have ht0 : t₀ ≤ t := by omega
    dsimp [w_eff]
    rw [effectiveDisturbance_of_le n θ t₀ y u w ht0]
    exact hw₀ t ht0
  let ψ := regressorVec n r y u
  let yBar := trackingError r y
  let e := fun t : ℤ ↦ predictionError (yBar t) (ψ (t - 1)) (θHat (t - 1))
  let B_ψ : ℝ := γ * (‖ψ t₁‖ + Real.sqrt μ) + 1
  have hBψ_pos : 0 < B_ψ := by positivity
  have hψ_bdd : ∀ t ≥ t₁, ‖ψ t‖ ≤ B_ψ := by
    intro t ht
    have hc := hclaim1 t₁ θ hθ (θHat t₁) hθ₁ μ hμ r y u w_eff θHat hcl1_p t ht
    have hsum_zero : ∑ j ∈ Finset.Ico t₁ t, lam ^ (t - j - 1) * |diffDisturbance w_eff j| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lo := (Finset.mem_Ico.mp hj).1
      rw [diffDisturbance_def, hw_eff_const j (by omega), hw_eff_const (j - 1) (by omega),
        sub_self, abs_zero, mul_zero]
    have hlam_le : lam ^ (t - t₁) ≤ 1 := by
      have heq : t - t₁ = ((t - t₁).toNat : ℤ) := by omega
      rw [heq, zpow_natCast]
      exact pow_le_one₀ hlam_pos.le hlam_lt.le
    rw [hsum_zero, mul_zero, add_zero] at hc
    have h1 : γ * lam ^ (t - t₁) * ‖ψ t₁‖ ≤ γ * 1 * ‖ψ t₁‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le hγ_pos.le) (norm_nonneg _)
    dsimp [B_ψ]
    linarith
  have he_sq_summable : Summable (fun k : ℕ ↦ e (t₁ + (k : ℤ) + 1) ^ 2) := by
    refine summable_of_sum_range_le (c := (2 * s_bar ^ 2) * (μ + B_ψ ^ 2))
      (fun _ ↦ sq_nonneg _) (fun K ↦ ?_)
    have hNeS : S.Nonempty := ⟨θ, hθ⟩
    have hlyap := estimator_lyapunov_bound (hNeS.image _)
      (isCompact_auxParamSet hS₁.2.1) (convex_auxParamSet hS₁.1)
      (⟨θ, hθ, rfl⟩ : liftParam n θ ∈ auxParamSet n S) hμ t₁
      yBar (diffDisturbance w_eff) ψ θHat
      (fun j _ ↦ auxOutput_eq_inner_regressor hn hcl_pu.1 r j)
      (fun j hj ↦ hcl1_cu.2.2.1 j hj)
      (t := t₁ + (K : ℤ)) (τ := t₁) le_rfl (by omega)
    have hdiff_le : ‖paramError (θHat t₁) (liftParam n θ)‖ ^ 2 ≤ s_bar ^ 2 := by
      have hn_le := hs (θHat t₁) hθ₁ (liftParam n θ) ⟨θ, hθ, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) hn_le 2
    have hsum_term : (∑ j ∈ Finset.Ico t₁ (t₁ + (K : ℤ)),
        (-(1 / 2 : ℝ) * (predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / (μ + ‖ψ j‖ ^ 2)) +
          2 * diffDisturbance w_eff j ^ 2 / (μ + ‖ψ j‖ ^ 2))) ≤
        -(1 / 2 : ℝ) * ∑ k ∈ Finset.range K, e (t₁ + (k : ℤ) + 1) ^ 2 / (μ + B_ψ ^ 2) := by
      have hIco : Finset.Ico t₁ (t₁ + (K : ℤ)) =
          (Finset.range K).image (fun k : ℕ ↦ t₁ + (k : ℤ)) := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨(z - t₁).toNat, by omega, by omega⟩, ?_⟩
        rintro ⟨k, hk, rfl⟩
        omega
      rw [hIco, Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_ge : t₁ ≤ t₁ + (k : ℤ) := by omega
      have hw_zero : diffDisturbance w_eff (t₁ + (k : ℤ)) = 0 := by
        rw [diffDisturbance_def, hw_eff_const _ (by omega), hw_eff_const _ (by omega), sub_self]
      rw [hw_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        add_zero]
      have hdenom_le : μ + ‖ψ (t₁ + (k : ℤ))‖ ^ 2 ≤ μ + B_ψ ^ 2 :=
        add_le_add (le_refl μ) (pow_le_pow_left₀ (norm_nonneg _) (hψ_bdd _ hk_ge) 2)
      have hdenom_pos : 0 < μ + ‖ψ (t₁ + (k : ℤ))‖ ^ 2 := by positivity
      have hdiv : e (t₁ + (k : ℤ) + 1) ^ 2 / (μ + B_ψ ^ 2) ≤
          predictionError (yBar (t₁ + (k : ℤ) + 1)) (ψ (t₁ + (k : ℤ))) (θHat (t₁ + (k : ℤ))) ^ 2 /
            (μ + ‖ψ (t₁ + (k : ℤ))‖ ^ 2) := by
        have heq : e (t₁ + (k : ℤ) + 1) =
            predictionError (yBar (t₁ + (k : ℤ) + 1)) (ψ (t₁ + (k : ℤ))) (θHat (t₁ + (k : ℤ))) := by
          dsimp [e]
          have hsub : t₁ + (k : ℤ) + 1 - 1 = t₁ + (k : ℤ) := by omega
          rw [hsub]
        rw [heq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hdenom_le
      linarith
    have h0 : (0 : ℝ) ≤ ‖paramError (θHat (t₁ + (K : ℤ))) (liftParam n θ)‖ ^ 2 := sq_nonneg _
    rw [← Finset.sum_div] at hsum_term
    have hbound_div : (∑ k ∈ Finset.range K, e (t₁ + (k : ℤ) + 1) ^ 2) / (μ + B_ψ ^ 2) ≤
        2 * s_bar ^ 2 := by linarith
    exact (div_le_iff₀ (by positivity)).mp hbound_div
  have he_tendsto : Tendsto (fun k : ℕ ↦ e (t₁ + (k : ℤ) + 1)) atTop (𝓝 0) := by
    have hsq0 := he_sq_summable.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero] at hsq0 ⊢
    have habs : (fun k : ℕ ↦ ‖e (t₁ + (k : ℤ) + 1)‖) =
        fun k : ℕ ↦ Real.sqrt ‖e (t₁ + (k : ℤ) + 1) ^ 2‖ := by
      ext k
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (e (t₁ + (k : ℤ) + 1))),
        Real.sqrt_sq_eq_abs]
    have hlim_sqrt : Tendsto (fun k : ℕ ↦ Real.sqrt ‖e (t₁ + (k : ℤ) + 1) ^ 2‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hsq0.sqrt
    rw [habs]
    exact hlim_sqrt
  have hθ_step_tendsto :
      Tendsto (fun k : ℕ ↦ ‖θHat (t₁ + (k : ℤ) + 1) - θHat (t₁ + (k : ℤ))‖) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (he_tendsto.abs.const_mul (B_ψ / μ)))
    rw [Real.norm_of_nonneg (norm_nonneg _), hcl1_cu.2.2.1 (t₁ + (k : ℤ)) (by omega)]
    have hNeS : S.Nonempty := ⟨θ, hθ⟩
    have hstep := estimator_step_norm_le (hNeS.image _)
      (isCompact_auxParamSet hS₁.2.1) (convex_auxParamSet hS₁.1) hμ
      (yBar (t₁ + (k : ℤ) + 1)) (ψ (t₁ + (k : ℤ)))
      (θHat (t₁ + (k : ℤ))) (hcl1_c.θHat_mem_auxParamSet hθ₁ (by omega))
    have he_eq :
        predictionError (yBar (t₁ + (k : ℤ) + 1)) (ψ (t₁ + (k : ℤ))) (θHat (t₁ + (k : ℤ))) =
        e (t₁ + (k : ℤ) + 1) := by
      dsimp [e]
      have hsub : t₁ + (k : ℤ) + 1 - 1 = t₁ + (k : ℤ) := by omega
      rw [hsub]
    rw [he_eq] at hstep
    have hdenom : μ ≤ μ + ‖ψ (t₁ + (k : ℤ))‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc ‖estimatorStep _ _ _ _ μ (yBar (t₁ + (k : ℤ) + 1)) (ψ (t₁ + (k : ℤ)))
            (θHat (t₁ + (k : ℤ))) - θHat (t₁ + (k : ℤ))‖
        ≤ ‖ψ (t₁ + (k : ℤ))‖ * |e (t₁ + (k : ℤ) + 1)| /
            (μ + ‖ψ (t₁ + (k : ℤ))‖ ^ 2) := hstep
      _ ≤ ‖ψ (t₁ + (k : ℤ))‖ * |e (t₁ + (k : ℤ) + 1)| / μ :=
          div_le_div_of_nonneg_left (by positivity) hμ hdenom
      _ ≤ B_ψ * |e (t₁ + (k : ℤ) + 1)| / μ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hψ_bdd _ (by omega)) (abs_nonneg _)) hμ.le
      _ = (B_ψ / μ) * |e (t₁ + (k : ℤ) + 1)| := by ring
  have hθ_multi_step : ∀ m ≤ n,
      Tendsto (fun k : ℕ ↦
        ‖θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1) -
          θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - (m : ℤ))‖) atTop (𝓝 0) := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_sum : Tendsto (fun k : ℕ ↦
          ‖θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1) -
            θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - (m : ℤ))‖ +
          ‖θHat (t₁ + ((k + (n - 1 - m) : ℕ) : ℤ) + 1) -
            θHat (t₁ + ((k + (n - 1 - m) : ℕ) : ℤ))‖) atTop (𝓝 0) := by
        simpa using (ih (by omega)).add (hθ_step_tendsto.comp (tendsto_add_atTop_nat (n - 1 - m)))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_sum
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      let a := θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1)
      let b := θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - (m : ℤ))
      let c := θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - ((m + 1 : ℕ) : ℤ))
      have htri : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
      have hmn : 1 + m ≤ n := by omega
      have hnm : ((n - 1 - m : ℕ) : ℤ) = (n : ℤ) - 1 - (m : ℤ) := by omega
      have heq_idx : t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - (m : ℤ) =
          t₁ + ((k + (n - 1 - m) : ℕ) : ℤ) + 1 := by
        push_cast; rw [hnm]; ring
      have heq_idx2 : t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - ((m + 1 : ℕ) : ℤ) =
          t₁ + ((k + (n - 1 - m) : ℕ) : ℤ) := by
        push_cast; rw [hnm]; ring
      have hbc : ‖b - c‖ =
          ‖θHat (t₁ + ((k + (n - 1 - m) : ℕ) : ℤ) + 1) -
            θHat (t₁ + ((k + (n - 1 - m) : ℕ) : ℤ))‖ := by
        change ‖θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - (m : ℤ)) -
            θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - ((m + 1 : ℕ) : ℤ))‖ = _
        rw [heq_idx, heq_idx2]
      rw [hbc] at htri
      exact htri
  let B_K : ℝ := ‖controlGainVec n aStar (θHat t₁)‖ + K_bar * s_bar
  let B_θ : ℝ := ‖θHat t₁‖ + s_bar
  have hBK_bdd : ∀ t ≥ t₁, ‖controlGainVec n aStar (θHat t)‖ ≤ B_K := by
    intro t ht
    have hlip := hK (θHat t) (hcl1_c.θHat_mem_auxParamSet hθ₁ ht) (θHat t₁) hθ₁
    have hdiff := hs (θHat t) (hcl1_c.θHat_mem_auxParamSet hθ₁ ht) (θHat t₁) hθ₁
    have htri : ‖controlGainVec n aStar (θHat t)‖ ≤
        ‖controlGainVec n aStar (θHat t₁)‖ +
          ‖controlGainVec n aStar (θHat t) - controlGainVec n aStar (θHat t₁)‖ := by
      simpa [add_sub_cancel] using norm_add_le (controlGainVec n aStar (θHat t₁))
        (controlGainVec n aStar (θHat t) - controlGainVec n aStar (θHat t₁))
    dsimp [B_K]
    nlinarith
  have hBθ_bdd : ∀ t ≥ t₁, ‖θHat t‖ ≤ B_θ := by
    intro t ht
    have hdiff := hs (θHat t) (hcl1_c.θHat_mem_auxParamSet hθ₁ ht) (θHat t₁) hθ₁
    have htri : ‖θHat t‖ ≤ ‖θHat t₁‖ + ‖θHat t - θHat t₁‖ := by
      simpa [add_sub_cancel] using norm_add_le (θHat t₁) (θHat t - θHat t₁)
    dsimp [B_θ]
    linarith
  let s : ℕ → ℤ := fun k ↦ t₁ + ((k + (n + 1) : ℕ) : ℤ)
  have hterm1 : Tendsto (fun k : ℕ ↦
      predictionError (yBar (s k)) (ψ (s k - 1)) (θHat (s k - 1))) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ predictionError (yBar (s k)) (ψ (s k - 1)) (θHat (s k - 1))) =
        fun k : ℕ ↦ e (t₁ + ((k + n : ℕ) : ℤ) + 1) := by
      ext k
      dsimp only [e, s]
      have h1 : t₁ + ((k + (n + 1) : ℕ) : ℤ) = t₁ + ((k + n : ℕ) : ℤ) + 1 := by omega
      rw [h1]
    rw [heq]
    exact he_tendsto.comp (tendsto_add_atTop_nat n)
  have hterm2 : Tendsto (fun k : ℕ ↦
      ∑ j : Fin n, controllerLCoeff n aStar (θHat (s k - 1)) j *
        predictionError (yBar (s k - 1 - (j.1 : ℤ))) (ψ (s k - 2 - (j.1 : ℤ))) (θHat (s k - 1)))
      atTop (𝓝 0) := by
    have hsum_zero : (0 : ℝ) = ∑ _j : Fin n, (0 : ℝ) := by simp
    rw [hsum_zero]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_j : Tendsto (fun k : ℕ ↦
        B_K * (|e (t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1)| +
          B_ψ * ‖θHat (s k - 1) - θHat (s k - 1 - ((j.1 + 1 : ℕ) : ℤ))‖)) atTop (𝓝 0) := by
      have h1 := (he_tendsto.comp (tendsto_add_atTop_nat (n - 1 - j.1))).abs
      have h2 := (hθ_multi_step (j.1 + 1) (by omega)).const_mul B_ψ
      change Tendsto (fun k : ℕ ↦
          B_K * (|e (t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1)| +
            B_ψ * ‖θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1) -
              θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - ((j.1 + 1 : ℕ) : ℤ))‖)) atTop (𝓝 0)
      simpa using (h1.add h2).const_mul B_K
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_j
    rw [Real.norm_eq_abs, abs_mul]
    have hl_le : |controllerLCoeff n aStar (θHat (s k - 1)) j| ≤ B_K := by
      have hc := controlGainVec_apply_natAdd n aStar (θHat (s k - 1)) j
      have habs : |controllerLCoeff n aStar (θHat (s k - 1)) j| =
          ‖controlGainVec n aStar (θHat (s k - 1)) ⟨(n + 1) + j.1, by omega⟩‖ := by
        rw [hc, Real.norm_eq_abs, abs_neg]
      rw [habs]
      exact (PiLp.norm_apply_le _ _).trans (hBK_bdd (s k - 1) (by dsimp [s]; omega))
    have hpred_split :
        predictionError (yBar (s k - 1 - (j.1 : ℤ))) (ψ (s k - 2 - (j.1 : ℤ))) (θHat (s k - 1)) =
        e (t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1) +
          inner ℝ (ψ (s k - 2 - (j.1 : ℤ)))
            (θHat (s k - 2 - (j.1 : ℤ)) - θHat (s k - 1)) := by
      change yBar (s k - 1 - (j.1 : ℤ)) - ⟪ψ (s k - 2 - (j.1 : ℤ)), θHat (s k - 1)⟫ =
        (yBar (t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1) -
          ⟪ψ (t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1 - 1),
            θHat (t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1 - 1)⟫) +
          ⟪ψ (s k - 2 - (j.1 : ℤ)), θHat (s k - 2 - (j.1 : ℤ)) - θHat (s k - 1)⟫
      dsimp only [s]
      have hj_lt : j.1 + 1 ≤ n := j.isLt
      have hj_le1 : 1 + j.1 ≤ n := by omega
      have hnj : ((n - 1 - j.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (j.1 : ℤ) := by omega
      have hi1 : t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1 =
          t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - (j.1 : ℤ) := by
        push_cast; rw [hnj]; ring
      have hi2 : t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1 - 1 =
          t₁ + ((k + (n + 1) : ℕ) : ℤ) - 2 - (j.1 : ℤ) := by
        push_cast; rw [hnj]; ring
      rw [hi2, hi1, inner_sub_right]
      ring
    have hpred_le :
        |predictionError (yBar (s k - 1 - (j.1 : ℤ))) (ψ (s k - 2 - (j.1 : ℤ))) (θHat (s k - 1))| ≤
        |e (t₁ + ((k + (n - 1 - j.1) : ℕ) : ℤ) + 1)| +
          B_ψ * ‖θHat (s k - 1) - θHat (s k - 1 - ((j.1 + 1 : ℕ) : ℤ))‖ := by
      rw [hpred_split]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      have hsub_th : s k - 2 - (j.1 : ℤ) = s k - 1 - ((j.1 + 1 : ℕ) : ℤ) := by omega
      rw [hsub_th]
      have hcs := abs_real_inner_le_norm (ψ (s k - 1 - ((j.1 + 1 : ℕ) : ℤ)))
        (θHat (s k - 1 - ((j.1 + 1 : ℕ) : ℤ)) - θHat (s k - 1))
      rw [norm_sub_rev] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right
        (hψ_bdd _ (by dsimp [s]; have := j.isLt; omega)) (norm_nonneg _))
    exact mul_le_mul hl_le hpred_le (abs_nonneg _) (by positivity)
  have hterm3 : Tendsto (fun k : ℕ ↦
      ∑ r_idx : Fin n, auxB n (θHat (s k - 1)) r_idx *
        inner ℝ (controlGainVec n aStar (θHat (s k - 2 - (r_idx.1 : ℤ))) -
          controlGainVec n aStar (θHat (s k - 1))) (ψ (s k - 2 - (r_idx.1 : ℤ))))
      atTop (𝓝 0) := by
    have hsum_zero : (0 : ℝ) = ∑ _r_idx : Fin n, (0 : ℝ) := by simp
    rw [hsum_zero]
    refine tendsto_finsetSum Finset.univ fun r_idx _ ↦ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_r : Tendsto (fun k : ℕ ↦
        B_θ * (K_bar * B_ψ * ‖θHat (s k - 1) - θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))‖))
        atTop (𝓝 0) := by
      change Tendsto (fun k : ℕ ↦
          B_θ * (K_bar * B_ψ * ‖θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1) -
            θHat (t₁ + ((k + (n + 1) : ℕ) : ℤ) - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))‖)) atTop (𝓝 0)
      simpa using ((hθ_multi_step (r_idx.1 + 1) (by omega)).const_mul (K_bar * B_ψ)).const_mul B_θ
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_r
    rw [Real.norm_eq_abs, abs_mul]
    have hr_lt : r_idx.1 + 1 ≤ n := r_idx.isLt
    have hb_le : |auxB n (θHat (s k - 1)) r_idx| ≤ B_θ := by
      rw [auxB_def, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans (hBθ_bdd (s k - 1) (by dsimp [s]; omega))
    have hinn_le :
        |inner ℝ (controlGainVec n aStar (θHat (s k - 2 - (r_idx.1 : ℤ))) -
          controlGainVec n aStar (θHat (s k - 1))) (ψ (s k - 2 - (r_idx.1 : ℤ)))| ≤
        K_bar * B_ψ * ‖θHat (s k - 1) - θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))‖ := by
      have hsub_th : s k - 2 - (r_idx.1 : ℤ) = s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ) := by omega
      rw [hsub_th]
      have hcs := abs_real_inner_le_norm
        (controlGainVec n aStar (θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))) -
          controlGainVec n aStar (θHat (s k - 1)))
        (ψ (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ)))
      have hlip := hK (θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ)))
        (hcl1_c.θHat_mem_auxParamSet hθ₁ (by dsimp [s]; omega))
        (θHat (s k - 1)) (hcl1_c.θHat_mem_auxParamSet hθ₁ (by dsimp [s]; omega))
      rw [norm_sub_rev (θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))) (θHat (s k - 1))] at hlip
      have hψ_le := hψ_bdd (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ)) (by dsimp [s]; omega)
      calc _ ≤ ‖controlGainVec n aStar (θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))) -
              controlGainVec n aStar (θHat (s k - 1))‖ *
            ‖ψ (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))‖ := hcs
        _ ≤ (K_bar * ‖θHat (s k - 1) - θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))‖) * B_ψ :=
            mul_le_mul hlip hψ_le (norm_nonneg _) (by positivity)
        _ = K_bar * B_ψ * ‖θHat (s k - 1) - θHat (s k - 1 - ((r_idx.1 + 1 : ℕ) : ℤ))‖ := by ring
    exact mul_le_mul hb_le hinn_le (abs_nonneg _) (by positivity)
  have hbez_tendsto : Tendsto (fun k : ℕ ↦
      yBar (s k) + ∑ j : Fin (2 * n + 1), aStar j * yBar (s k - 1 - (j.1 : ℤ))) atTop (𝓝 0) := by
    have hsum := (hterm1.add hterm2).add hterm3
    rw [zero_add, zero_add] at hsum
    refine hsum.congr fun k ↦ ?_
    exact frozen_time_bezout_output_identity hS₁ hS₂ hθ hθ₁ hcl1_c (by dsimp [s]; omega)
  have hpoly_tendsto : Tendsto (fun k : ℕ ↦
      ∑ i ∈ Finset.range ((charTargetPoly n aStar).natDegree + 1),
        (charTargetPoly n aStar).coeff i * yBar ((t₁ - (n : ℤ)) + (k : ℤ) + (i : ℤ)))
      atTop (𝓝 0) := by
    refine hbez_tendsto.congr fun k ↦ ?_
    rw [natDegree_charTargetPoly, Finset.sum_range_succ]
    have hlead : (charTargetPoly n aStar).coeff (2 * n + 1) *
        yBar ((t₁ - (n : ℤ)) + (k : ℤ) + ((2 * n + 1 : ℕ) : ℤ)) = yBar (s k) := by
      have hmon : (charTargetPoly n aStar).coeff (2 * n + 1) = 1 := by
        rw [← natDegree_charTargetPoly n aStar]
        exact (monic_charTargetPoly n aStar).leadingCoeff
      rw [hmon, one_mul]
      congr 1
      dsimp [s]
      omega
    rw [hlead, add_comm, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ (⟨2 * n - j.1, by omega⟩ : Fin (2 * n + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (by have := Fin.mk.inj hab; omega))
      (fun i _ ↦ ⟨⟨2 * n - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun j _ ↦ ?_)
    rw [coeff_charTargetPoly_sub]
    have hj_le : j.1 ≤ 2 * n := Nat.lt_succ_iff.mp j.isLt
    congr 2
    dsimp [s]
    omega
  have hyBar_tendsto := Dynamics.tendsto_zero_of_schur_recurrence_tendsto_zero
    (charTargetPoly n aStar) (charTargetPoly_ne_zero n aStar)
    ((isSchurTargetPoly_iff n aStar).mp hSchur)
    (t₁ - (n : ℤ)) yBar hpoly_tendsto
  have hyBar_shift : Tendsto (fun k : ℕ ↦ yBar (t₁ + (k : ℤ))) atTop (𝓝 0) := by
    have hcomp := hyBar_tendsto.comp (tendsto_add_atTop_nat n)
    refine hcomp.congr fun k ↦ ?_
    dsimp
    congr 1
    omega
  have hy_tendsto1 : Tendsto (fun k : ℕ ↦ y (t₁ + (k : ℤ))) atTop (𝓝 r) := by
    have hadd : Tendsto (fun k : ℕ ↦ yBar (t₁ + (k : ℤ)) + r) atTop (𝓝 (0 + r)) :=
      hyBar_shift.add_const r
    rw [zero_add] at hadd
    refine hadd.congr fun k ↦ ?_
    dsimp [yBar]
    rw [trackingError_def]
    ring
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hy_tendsto1.congr fun k ↦ ?_
  congr 1
  dsimp [t₁]
  omega

/-- Main closed-loop stability and set-point tracking theorem combining the uniform linear-like
exponential and noise-convolution bound with asymptotic set-point tracking under eventually
constant disturbances for `t ≥ t₀`. -/
theorem theorem_1_main {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ} (hSchur : IsSchurTargetPoly n aStar)
    {lam : ℝ} (hlam_gt : underlineLambda n aStar < lam) (hlam_lt : lam < 1) :
    ∃ γ > 0, ∀ (t₀ : ℤ)
      (θ : EuclideanSpace ℝ (Fin (2 * n))) (hθ : θ ∈ S)
      (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))), θ₀ ∈ auxParamSet n S →
      ∀ (μ : ℝ), 0 < μ → ∀ (r : ℝ)
      (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))),
      IsClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₀ θ θ₀ y u w θHat →
      (∀ t ≥ t₀,
        ‖overallStateVec n y u t‖ ≤
          γ * lam ^ (t - t₀) * ‖overallStateVec n y u t₀‖ +
            γ * (|r| + Real.sqrt μ) +
            γ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - 1 - j) * |w j|) ∧
      ((∃ w₀ : ℝ, ∀ t ≥ t₀, w t = w₀) →
        Tendsto (fun k : ℕ ↦ y (t₀ + (k : ℤ))) atTop (𝓝 r)) := by
  obtain ⟨γ, hγ_pos, hbound⟩ := theorem_1_linear_like_bound hS₁ hS₂ hlam_gt hlam_lt
  exact ⟨γ, hγ_pos, fun t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl ↦
    ⟨hbound t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl,
     theorem_1_asymptotic_tracking hS₁ hS₂ hSchur hμ hθ hθ₀ hcl⟩⟩

end AsymptoticTracking

end Papers.arxiv_2508_12225

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Optimal Control for Transformer
   Architectures: Enhancing Generalization, Robustness and Efficiency", arXiv:2505.13499 (v1),
   https://arxiv.org/abs/2505.13499v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13499.OptimalControlAndRegularity

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Well-Posedness, Optimal Trajectories, and HJB Characteristics

This module formalizes optimal-trajectory regularity, open-loop and feedback well-posedness,
and Hamilton–Jacobi–Bellman (HJB) non-intersecting characteristics for `arXiv:2505.13499v1`
under standard Lean axioms:

1. **Straight-line optimal trajectories and Pontryagin verification (`thm:regular_trjectory`)**:
   explicit affine formula for `optimalTrajectory`, constancy of `optimalVelocityField`,
   constant velocity and speed, Pontryagin costate verification, and Grönwall uniqueness.
2. **Well-posedness equivalence (`thm:well-posed`)**: uniqueness of open-loop optimal controls
   on $[0, T]$ for $\lambda > 0$, infinite family of optimal controls at $\lambda = 0$ (including
   `regressionLoss`), unboundedness below for $\lambda < 0$, `thm_well_posed_openLoop_iff`,
   full-support feedback uniqueness, and single-Dirac Lipschitz feedback non-uniqueness.
3. **Non-intersecting characteristics and value-gradient continuity (`prop:charact_HJB`)**:
   injectivity of $\nabla F_t$, terminal-state separation via Legendre–Fenchel duality,
   non-intersection of optimal trajectories on $[0, T]$, and continuity of $\nabla_X \Phi_y$.

## Main declarations

- `Papers.arxiv_2505_13499.optimalTrajectory`, `Papers.arxiv_2505_13499.optimalTrajectory_zero`,
  `Papers.arxiv_2505_13499.optimalTrajectory_terminal`,
  `Papers.arxiv_2505_13499.proxTerminal_optimalTrajectory`,
  `Papers.arxiv_2505_13499.optimalVelocityField_along_optimalTrajectory`,
  `Papers.arxiv_2505_13499.isHiddenTrajectory_optimalTrajectory`,
  `Papers.arxiv_2505_13499.optimalTrajectory_eq_terminal_add`,
  `Papers.arxiv_2505_13499.lipschitzWith_optimalVelocityField`,
  `Papers.arxiv_2505_13499.eqOn_optimalTrajectory_of_isHiddenTrajectory`,
  `Papers.arxiv_2505_13499.prop_regular_trajectory`
- `Papers.arxiv_2505_13499.optimalTrajectory_eqOn_of_isMinOn_controlSampleObjective`,
  `Papers.arxiv_2505_13499.existsUnique_openLoop_minimizer_pos`,
  `Papers.arxiv_2505_13499.infinite_optimal_controls_of_lam_zero`,
  `Papers.arxiv_2505_13499.infinite_optimal_controls_regressionLoss_of_lam_zero`,
  `Papers.arxiv_2505_13499.not_bddBelow_controlSampleObjective_of_neg`,
  `Papers.arxiv_2505_13499.thm_well_posed_openLoop_iff`,
  `Papers.arxiv_2505_13499.feedback_unique_of_fullSupport`,
  `Papers.arxiv_2505_13499.exists_counterexample_thm_well_posed_dirac_feedback`
- `Papers.arxiv_2505_13499.injective_gradient_proxPotential`,
  `Papers.arxiv_2505_13499.eq_of_trajectory_eq_terminal`,
  `Papers.arxiv_2505_13499.terminal_ne_of_initial_ne`,
  `Papers.arxiv_2505_13499.prop_charact_HJB`,
  `Papers.arxiv_2505_13499.continuous_gradient_valuePotential`

## Source correspondence

- `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`):
  Section 4, Appendix F.4,
  Appendix F.5 Proposition 1, and Appendix F.6
  Proposition 2.

## Formalization Notes

- Section 4 Theorem 1: uniqueness of $f(X, t)$ holds on $E \times [0, T]$
  under full-support initial distributions (`feedback_unique_of_fullSupport`), whereas for a
  single Dirac sample $\mu = \delta_{X_0}$ (`exists_counterexample_thm_well_posed_dirac_feedback`)
  infinitely many Lipschitz feedback fields attain the minimum cost. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_13499

open Filter Function InnerProductSpace MeasureTheory Metric Real Set
open scoped NNReal RealInnerProductSpace Topology

section NormedSpace

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isControlledCurve_bubble_perturbation {T : ℝ} {X₀ : E} {γ₀ u₀ : ℝ → E}
    (hcurve₀ : IsControlledCurve 0 T X₀ γ₀ u₀) (e₀ : E) (c : ℝ) :
    IsControlledCurve 0 T X₀
      (fun t ↦ γ₀ t + c • ((t * (T - t)) • e₀))
      (fun t ↦ u₀ t + c • ((T - 2 * t) • e₀)) := by
  obtain ⟨hγ₀, hu₀_cont, hγ₀_deriv⟩ := isControlledCurve_iff.mp hcurve₀
  refine isControlledCurve_iff.mpr ⟨by simp [hγ₀],
    hu₀_cont.add (continuous_const.smul ((continuous_const.sub
      (continuous_const.mul continuous_id)).smul continuous_const)).continuousOn, fun t ht ↦ ?_⟩
  have hpoly : HasDerivAt (fun s : ℝ ↦ s * (T - s)) (T - 2 * t) t := by
    refine ((hasDerivAt_id t).mul ((hasDerivAt_const t T).sub (hasDerivAt_id t))).congr_deriv ?_
    dsimp; ring
  exact (hγ₀_deriv t ht).add ((hpoly.smul_const e₀).const_smul c).hasDerivWithinAt

private lemma eq_of_smul_smul_eq {e₀ : E} (he₀ : e₀ ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {c₁ c₂ : ℝ} (h : c₁ • (a • e₀) = c₂ • (a • e₀)) : c₁ = c₂ := by
  have hsub : ((c₁ - c₂) * a) • e₀ = 0 := by
    rw [sub_mul, sub_smul, ← smul_smul, ← smul_smul, h, sub_self]
  exact (smul_eq_zero.mp hsub).elim (fun hc ↦ sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right ha))
    (fun hz ↦ absurd hz he₀)

/-- Infinite non-uniqueness at $\lambda = 0$: if any open-loop minimizer $(\gamma_0, u_0)$ exists
on $[0, T]$ with $T > 0$ on a nontrivial space $E$, perturbing by $c \cdot t(T - t) e_0$ yields an
uncountable family of pairwise non-equivalent optimal trajectories and controls. -/
theorem infinite_optimal_controls_of_lam_zero [Nontrivial E] {G : E → Y → ℝ} {T : ℝ} {y : Y}
    {X₀ : E} {γ₀ u₀ : ℝ → E} (hT : 0 < T) (hcurve₀ : IsControlledCurve 0 T X₀ γ₀ u₀)
    (hmin₀ : ∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
      controlSampleObjective G 0 0 T y γ₀ u₀ ≤ controlSampleObjective G 0 0 T y γ' u') :
    ∃ γ u : ℝ → ℝ → E,
      (∀ c : ℝ, IsControlledCurve 0 T X₀ (γ c) (u c) ∧
        ∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
          controlSampleObjective G 0 0 T y (γ c) (u c) ≤ controlSampleObjective G 0 0 T y γ' u') ∧
      ∀ c₁ c₂ : ℝ, c₁ ≠ c₂ →
        ¬ Set.EqOn (γ c₁) (γ c₂) (Set.Icc 0 T) ∧ ¬ Set.EqOn (u c₁) (u c₂) (Set.Icc 0 T) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let γ : ℝ → ℝ → E := fun c t ↦ γ₀ t + c • ((t * (T - t)) • e₀)
  let u : ℝ → ℝ → E := fun c t ↦ u₀ t + c • ((T - 2 * t) • e₀)
  refine ⟨γ, u, fun c ↦ ⟨isControlledCurve_bubble_perturbation hcurve₀ e₀ c, fun γ' u' h' ↦ ?_⟩,
    fun c₁ c₂ hne ↦ ⟨fun heq ↦ hne ?_, fun heq ↦ hne ?_⟩⟩
  · simpa [controlSampleObjective_apply, γ] using hmin₀ γ' u' h'
  · exact eq_of_smul_smul_eq he₀ (by nlinarith : (T / 2) * (T - T / 2) ≠ 0)
      (add_left_cancel (heq ⟨by linarith, by linarith⟩))
  · have h1 := add_left_cancel (heq ⟨le_rfl, hT.le⟩)
    simp only [mul_zero, sub_zero] at h1
    exact eq_of_smul_smul_eq he₀ hT.ne' h1

/-- Degeneracy for $\lambda < 0$: when $T > 0$ and $E$ is nontrivial, the open-loop sample
objective is unbounded below over admissible controlled curves. -/
theorem not_bddBelow_controlSampleObjective_of_neg [Nontrivial E] (G : E → Y → ℝ) {lam T : ℝ}
    (y : Y) (X₀ : E) (hlam : lam < 0) (hT : 0 < T) :
    ¬ BddBelow {val : ℝ | ∃ γ u : ℝ → E, IsControlledCurve 0 T X₀ γ u ∧
      val = controlSampleObjective G lam 0 T y γ u} := by
  rintro ⟨M, hM⟩
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  have hcurve₀ : IsControlledCurve 0 T X₀ (fun _ ↦ X₀) (fun _ ↦ 0) :=
    isControlledCurve_iff.mpr ⟨rfl, continuousOn_const, fun t _ ↦
      (hasDerivAt_const t X₀).hasDerivWithinAt⟩
  let I₀ : ℝ := ∫ s in (0 : ℝ)..T, (T - 2 * s) ^ 2
  have hI₀ : 0 < I₀ := intervalIntegral.integral_pos hT
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, hT.le⟩, by simp [pow_pos hT 2]⟩
  let α : ℝ := (-lam / 2) * ‖e₀‖ ^ 2 * I₀
  have hα : 0 < α := mul_pos (mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr he₀) 2)) hI₀
  let c : ℝ := Real.sqrt ((max (G X₀ y - M) 0 + 1) / α)
  let γ_c : ℝ → E := fun t ↦ X₀ + c • ((t * (T - t)) • e₀)
  let u_c : ℝ → E := fun t ↦ 0 + c • ((T - 2 * t) • e₀)
  have hle := hM ⟨γ_c, u_c, isControlledCurve_bubble_perturbation hcurve₀ e₀ c, rfl⟩
  have hint : ∫ s in (0 : ℝ)..T, ‖u_c s‖ ^ 2 = c ^ 2 * ‖e₀‖ ^ 2 * I₀ := by
    have hpt (s : ℝ) : ‖u_c s‖ ^ 2 = (c ^ 2 * ‖e₀‖ ^ 2) * (T - 2 * s) ^ 2 := by
      simp only [u_c, zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul]
  have hval : controlSampleObjective G lam 0 T y γ_c u_c = G X₀ y - α * c ^ 2 := by
    rw [controlSampleObjective_apply, show γ_c T = X₀ by simp [γ_c], hint]; dsimp [α]; ring
  have hαc : α * c ^ 2 = max (G X₀ y - M) 0 + 1 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hα.ne']
  linarith [le_max_left (G X₀ y - M) 0]

end NormedSpace

/-- Explicit instantiation of infinite non-uniqueness at $\lambda = 0$ for `regressionLoss ψ_o`
when $y = \boldsymbol{\psi}_o Z$ is realizable and the feature dimension `m` is nonempty. -/
theorem infinite_optimal_controls_regressionLoss_of_lam_zero {m c : Type*} [Fintype m]
    [DecidableEq m] [Fintype c] [Nonempty m] (ψ_o : Matrix c m ℝ) {T : ℝ}
    (X₀ Z : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ c) (hT : 0 < T)
    (hsol : outputLin ψ_o Z = y) :
    ∃ γ u : ℝ → ℝ → EuclideanSpace ℝ m,
      (∀ k : ℝ, IsControlledCurve 0 T X₀ (γ k) (u k) ∧
        ∀ γ' u' : ℝ → EuclideanSpace ℝ m, IsControlledCurve 0 T X₀ γ' u' →
          controlSampleObjective (regressionLoss ψ_o) 0 0 T y (γ k) (u k) ≤
            controlSampleObjective (regressionLoss ψ_o) 0 0 T y γ' u') ∧
      ∀ k₁ k₂ : ℝ, k₁ ≠ k₂ →
        ¬ Set.EqOn (γ k₁) (γ k₂) (Set.Icc 0 T) ∧ ¬ Set.EqOn (u k₁) (u k₂) (Set.Icc 0 T) := by
  have : Nontrivial (EuclideanSpace ℝ m) := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    exact ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by
      simpa using congr_fun (congr_arg WithLp.ofLp h) i₀⟩⟩
  let γ₀ : ℝ → EuclideanSpace ℝ m := fun t ↦ X₀ + (t / T) • (Z - X₀)
  let u₀ : ℝ → EuclideanSpace ℝ m := fun _ ↦ (1 / T) • (Z - X₀)
  have hcurve₀ : IsControlledCurve 0 T X₀ γ₀ u₀ :=
    isControlledCurve_iff.mpr ⟨by simp [γ₀], continuousOn_const, fun t _ ↦ by
      have hd : HasDerivAt γ₀ ((1 / T) • (Z - X₀)) t := by
        simpa [γ₀] using (((hasDerivAt_id t).div_const T).smul_const (Z - X₀)).const_add X₀
      exact hd.hasDerivWithinAt⟩
  refine infinite_optimal_controls_of_lam_zero hT hcurve₀ fun γ' u' _ ↦ ?_
  have hγT : γ₀ T = Z := by simp [γ₀, div_self hT.ne']
  have hZ0 : regressionLoss ψ_o Z y = 0 := by
    rw [regressionLoss_apply, hsol, sub_self, norm_zero]; ring
  simp only [controlSampleObjective_apply, zero_div, zero_mul, add_zero, hγT, hZ0]
  exact regressionLoss_nonneg ψ_o (γ' T) y

section InnerSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Optimal Trajectory & Pontryagin / ODE Regularity (`thm:regular_trjectory`) -/

/-- Straight-line optimal state trajectory
$X(t) = X_0 + t f^*(X_0, 0) = X_0 - \frac{t}{\lambda}\nabla G(\mathrm{proxTerminal}(X_0, 0), y)$. -/
def optimalTrajectory [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X₀ : E)
    (t : ℝ) : E :=
  X₀ + t • optimalVelocityField G lam T y X₀ 0

theorem optimalTrajectory_def [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X₀ : E)
    (t : ℝ) :
    optimalTrajectory G lam T y X₀ t = X₀ + t • optimalVelocityField G lam T y X₀ 0 := by
  rfl

@[simp]
theorem optimalTrajectory_apply [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X₀ : E)
    (t : ℝ) :
    optimalTrajectory G lam T y X₀ t =
      X₀ - (t / lam) • gradient (fun W ↦ G W y) (proxTerminal G lam T y 0 X₀) := by
  rw [optimalTrajectory_def, optimalVelocityField_apply, smul_smul,
    show t * -(1 / lam) = -(t / lam) by ring, neg_smul, ← sub_eq_add_neg]

theorem optimalTrajectory_zero [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X₀ : E) :
    optimalTrajectory G lam T y X₀ 0 = X₀ := by
  simp

/-- At terminal time $t = T$, `optimalTrajectory G lam T y X₀ T` reaches the proximal terminal
state `proxTerminal G lam T y 0 X₀`. -/
theorem optimalTrajectory_terminal [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    (X₀ : E) (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    optimalTrajectory G lam T y X₀ T = proxTerminal G lam T y 0 X₀ := by
  set Z := proxTerminal G lam T y 0 X₀
  have hZ : Z + (T / lam) • gradient (fun W ↦ G W y) Z = X₀ := by
    simpa [Z] using proxTerminal_add_grad X₀ hlam hT hG_conv hG_c1
  rw [optimalTrajectory_apply]
  change X₀ - (T / lam) • gradient (fun W ↦ G W y) Z = Z
  rw [← hZ, add_sub_cancel_right]

/-- Invariance of the proximal terminal target along `optimalTrajectory` for $0 \le t \le T$. -/
theorem proxTerminal_optimalTrajectory [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} {t : ℝ} (X₀ : E) (hlam : 0 < lam) (ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    proxTerminal G lam T y t (optimalTrajectory G lam T y X₀ t) =
      proxTerminal G lam T y 0 X₀ := by
  symm; refine (proxTerminal_unique hlam htT hG_conv hG_c1).mp ?_
  set Z := proxTerminal G lam T y 0 X₀
  set g := gradient (fun W ↦ G W y) Z
  have hZ : Z + (T / lam) • g = X₀ := by
    simpa [Z, g] using proxTerminal_add_grad X₀ hlam (ht₀.trans htT) hG_conv hG_c1
  rw [optimalTrajectory_apply]
  change Z + ((T - t) / lam) • g = X₀ - (t / lam) • g
  rw [← hZ, show (T - t) / lam = T / lam - t / lam by ring, sub_smul, add_sub_assoc]

/-- Constancy of the feedback velocity field $f^*(X(t), t) = f^*(X_0, 0)$ along
`optimalTrajectory` for $t \in [0, T]$. -/
theorem optimalVelocityField_along_optimalTrajectory [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} {t : ℝ} (X₀ : E) (hlam : 0 < lam) (ht : t ∈ Set.Icc 0 T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    optimalVelocityField G lam T y (optimalTrajectory G lam T y X₀ t) t =
      optimalVelocityField G lam T y X₀ 0 := by
  rw [optimalVelocityField_apply, optimalVelocityField_apply,
    proxTerminal_optimalTrajectory X₀ hlam ht.1 ht.2 hG_conv hG_c1]

private lemma hasDerivAt_optimalTrajectory_raw [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ)
    (y : Y) (X₀ : E) (t : ℝ) :
    HasDerivAt (optimalTrajectory G lam T y X₀) (optimalVelocityField G lam T y X₀ 0) t := by
  rw [funext (optimalTrajectory_def G lam T y X₀)]
  simpa using ((hasDerivAt_id t).smul_const (optimalVelocityField G lam T y X₀ 0)).const_add X₀

/-- `optimalTrajectory` solves the closed-loop ODE $\dot{X}(t) = f^*(X(t), t)$ on $[0, T]$. -/
theorem isHiddenTrajectory_optimalTrajectory [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    (lam T : ℝ) {y : Y} (X₀ : E) (hlam : 0 < lam)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    IsHiddenTrajectory (fun X t ↦ optimalVelocityField G lam T y X t) 0 T X₀
      (optimalTrajectory G lam T y X₀) := by
  refine isHiddenTrajectory_iff.mpr ⟨optimalTrajectory_zero G lam T y X₀,
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_optimalTrajectory_raw G lam T y X₀ s).continuousAt).continuousOn,
    fun t ht ↦ ?_⟩
  rw [optimalVelocityField_along_optimalTrajectory X₀ hlam ht hG_conv hG_c1]
  exact (hasDerivAt_optimalTrajectory_raw G lam T y X₀ t).hasDerivWithinAt

/-- Straight-line terminal representation
$X(t) = X(T) + \frac{T - t}{\lambda}\nabla G(X(T), y)$. -/
theorem optimalTrajectory_eq_terminal_add [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} (X₀ : E) (t : ℝ) (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    optimalTrajectory G lam T y X₀ t =
      optimalTrajectory G lam T y X₀ T +
        ((T - t) / lam) • gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T) := by
  have hterm := optimalTrajectory_terminal X₀ hlam hT hG_conv hG_c1
  set X_T := optimalTrajectory G lam T y X₀ T
  set g_T := gradient (fun W ↦ G W y) X_T
  have hZ : X_T + (T / lam) • g_T = X₀ := by
    have h := proxTerminal_add_grad X₀ hlam hT hG_conv hG_c1
    rwa [sub_zero, ← hterm] at h
  rw [optimalTrajectory_apply, ← hterm, ← hZ,
    show (T - t) / lam = T / lam - t / lam by ring, sub_smul, add_sub_assoc]

/-- Spatial Lipschitz continuity of `optimalVelocityField G lam T y · t` for $t \le T$ when
$\nabla G(\cdot, y)$ is $K$-Lipschitz. -/
theorem lipschitzWith_optimalVelocityField [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} {t : ℝ} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    {K : ℝ≥0} (hG_lip : LipschitzWith K (gradient (fun W ↦ G W y))) :
    LipschitzWith (Real.toNNReal (1 / lam) * K)
      (fun X ↦ optimalVelocityField G lam T y X t) := by
  refine LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, optimalVelocityField_apply, optimalVelocityField_apply,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hlam),
    NNReal.coe_mul, Real.coe_toNNReal _ (one_div_nonneg.mpr hlam.le), mul_assoc]
  have h1 : ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y t X₁) -
      gradient (fun W ↦ G W y) (proxTerminal G lam T y t X₂)‖ ≤
      (K : ℝ) * ‖proxTerminal G lam T y t X₁ - proxTerminal G lam T y t X₂‖ := by
    simpa [dist_eq_norm] using
      hG_lip.dist_le_mul (proxTerminal G lam T y t X₁) (proxTerminal G lam T y t X₂)
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
    (norm_proxTerminal_sub_le X₁ X₂ hlam ht hG_conv hG_c1) K.coe_nonneg))
    (one_div_nonneg.mpr hlam.le)

private lemma hasDerivWithinAt_Ici_of_Icc {γ : ℝ → E} {v : E} {a b t : ℝ}
    (ht : t ∈ Set.Ico a b) (hd : HasDerivWithinAt γ v (Set.Icc a b) t) :
    HasDerivWithinAt γ v (Set.Ici t) t :=
  hd.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2))
    fun _ ⟨hs1, hs2⟩ ↦ ⟨ht.1.trans hs1, hs2.le⟩)

/-- Grönwall uniqueness of solutions to the closed-loop ODE $\dot{\gamma}(t) = f^*(\gamma(t), t)$
on $[0, T]$ when $\nabla G(\cdot, y)$ is Lipschitz. -/
theorem eqOn_optimalTrajectory_of_isHiddenTrajectory [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} (X₀ : E) (hlam : 0 < lam)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    {K : ℝ≥0} (hG_lip : LipschitzWith K (gradient (fun W ↦ G W y)))
    {γ : ℝ → E} (hγ : IsHiddenTrajectory (fun X t ↦ optimalVelocityField G lam T y X t) 0 T X₀ γ) :
    Set.EqOn γ (optimalTrajectory G lam T y X₀) (Set.Icc 0 T) := by
  obtain ⟨hγ0, hγ_cont, hγ_deriv⟩ := isHiddenTrajectory_iff.mp hγ
  obtain ⟨hopt0, hopt_cont, hopt_deriv⟩ :=
    isHiddenTrajectory_iff.mp (isHiddenTrajectory_optimalTrajectory lam T X₀ hlam hG_conv hG_c1)
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ Set.univ)
    (v := fun t X ↦ optimalVelocityField G lam T y X t)
    (fun _ ht ↦ (lipschitzWith_optimalVelocityField hlam ht.2.le hG_conv hG_c1
      hG_lip).lipschitzOnWith)
    hγ_cont (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hγ_deriv t ⟨ht.1, ht.2.le⟩))
    (fun _ _ ↦ trivial)
    hopt_cont (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hopt_deriv t ⟨ht.1, ht.2.le⟩))
    (fun _ _ ↦ trivial) (hγ0.trans hopt0.symm)

/-- Appendix F.5 Proposition 1: when $\lambda > 0$, the optimal
trajectory has constant velocity and constant speed on $[0, T]$, satisfies the Pontryagin
state-costate system (`\label{eq:x_dt_zero}`–`\label{eq:nabla_p_Hamiltonian}`), follows the
straight-line formula, and is the unique closed-loop trajectory. -/
theorem prop_regular_trajectory [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    (X₀ : E) (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    {K : ℝ≥0} (hG_lip : LipschitzWith K (gradient (fun W ↦ G W y))) :
    let P : ℝ → E := fun t ↦
      gradient (fun W ↦ valuePotential G lam T y W t) (optimalTrajectory G lam T y X₀ t)
    (∀ t : ℝ,
      HasDerivAt (optimalTrajectory G lam T y X₀)
        (-(1 / lam) • gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T)) t ∧
      ‖deriv (optimalTrajectory G lam T y X₀) t‖ =
        (1 / lam) * ‖gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T)‖) ∧
    (∀ t ∈ Set.Icc 0 T,
      P t = gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T) ∧
      HasDerivWithinAt P 0 (Set.Icc 0 T) t ∧
      HasDerivWithinAt (optimalTrajectory G lam T y X₀)
        (-gradient (controlHamiltonian lam) (P t)) (Set.Icc 0 T) t) ∧
    (∀ t : ℝ,
      optimalTrajectory G lam T y X₀ t =
        optimalTrajectory G lam T y X₀ T +
          ((T - t) / lam) • gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T)) ∧
    (∀ γ : ℝ → E,
      IsHiddenTrajectory (fun X t ↦ optimalVelocityField G lam T y X t) 0 T X₀ γ →
      Set.EqOn γ (optimalTrajectory G lam T y X₀) (Set.Icc 0 T)) := by
  intro P
  have hP_eq : ∀ s ∈ Set.Icc 0 T,
      P s = gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T) := by
    intro s hs; dsimp [P]
    rw [gradient_valuePotential (optimalTrajectory G lam T y X₀ s) hlam hs.2 hG_conv hG_c1,
      proxTerminal_optimalTrajectory X₀ hlam hs.1 hs.2 hG_conv hG_c1,
      optimalTrajectory_terminal X₀ hlam hT hG_conv hG_c1]
  have hvel (t : ℝ) : HasDerivAt (optimalTrajectory G lam T y X₀)
      (-(1 / lam) • gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T)) t := by
    have hd := hasDerivAt_optimalTrajectory_raw G lam T y X₀ t
    rwa [optimalVelocityField_apply, ← optimalTrajectory_terminal X₀ hlam hT hG_conv hG_c1] at hd
  refine ⟨fun t ↦ ⟨hvel t, ?_⟩, fun t ht ↦ ?_,
    fun t ↦ optimalTrajectory_eq_terminal_add X₀ t hlam hT hG_conv hG_c1,
    fun γ hγ ↦ eqOn_optimalTrajectory_of_isHiddenTrajectory X₀ hlam hG_conv hG_c1 hG_lip hγ⟩
  · rw [(hvel t).deriv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hlam)]
  · have hPt := hP_eq t ht
    refine ⟨hPt, (hasDerivWithinAt_const t (Set.Icc 0 T) _).congr hP_eq hPt, ?_⟩
    have hd : HasDerivWithinAt (optimalTrajectory G lam T y X₀)
        (-(1 / lam) • gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T))
        (Set.Icc 0 T) t := (hvel t).hasDerivWithinAt
    rwa [show -gradient (controlHamiltonian lam) (P t) =
      -(1 / lam) • gradient (fun W ↦ G W y) (optimalTrajectory G lam T y X₀ T) by
      rw [gradient_controlHamiltonian hlam (P t), hPt, neg_smul]]

/-! ### 2. Well-Posedness Equivalence (`thm:well-posed`) -/

private lemma isControlledCurve_optimalTrajectory_aux [CompleteSpace E] (G : E → Y → ℝ)
    (lam T : ℝ) (y : Y) (X₀ : E) :
    IsControlledCurve 0 T X₀ (optimalTrajectory G lam T y X₀)
      (fun _ ↦ optimalVelocityField G lam T y X₀ 0) :=
  isControlledCurve_iff.mpr ⟨optimalTrajectory_zero G lam T y X₀, continuousOn_const,
    fun t _ ↦ (hasDerivAt_optimalTrajectory_raw G lam T y X₀ t).hasDerivWithinAt⟩

private lemma controlSampleObjective_optimalTrajectory_aux [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} (X₀ : E) (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    controlSampleObjective G lam 0 T y (optimalTrajectory G lam T y X₀)
      (fun _ ↦ optimalVelocityField G lam T y X₀ 0) = valuePotential G lam T y X₀ 0 := by
  have hv_sq : ‖optimalVelocityField G lam T y X₀ 0‖ ^ 2 =
      (1 / lam) ^ 2 * ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y 0 X₀)‖ ^ 2 := by
    rw [optimalVelocityField_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr hlam), mul_pow]
  rw [controlSampleObjective_apply, valuePotential_apply,
    optimalTrajectory_terminal X₀ hlam hT hG_conv hG_c1, intervalIntegral.integral_const,
    smul_eq_mul, hv_sq, sub_zero]
  field_simp [hlam.ne']

/-- Uniqueness of open-loop minimizers on $[0, T]$ when $\lambda > 0$ and $T > 0$: every
minimizing pair $(\gamma, u)$ agrees with `optimalTrajectory` and $f^*(X_0, 0)$ on $[0, T]$. -/
theorem optimalTrajectory_eqOn_of_isMinOn_controlSampleObjective [FiniteDimensional ℝ E]
    {G : E → Y → ℝ} {lam T : ℝ} {y : Y} {X₀ : E} {γ u : ℝ → E}
    (hlam : 0 < lam) (hT : 0 < T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hcurve : IsControlledCurve 0 T X₀ γ u)
    (hmin : ∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
      controlSampleObjective G lam 0 T y γ u ≤ controlSampleObjective G lam 0 T y γ' u') :
    Set.EqOn u (fun _ ↦ optimalVelocityField G lam T y X₀ 0) (Set.Icc 0 T) ∧
      Set.EqOn γ (optimalTrajectory G lam T y X₀) (Set.Icc 0 T) := by
  let v₀ := optimalVelocityField G lam T y X₀ 0
  have hub : controlSampleObjective G lam 0 T y γ u ≤ valuePotential G lam T y X₀ 0 :=
    (hmin _ _ (isControlledCurve_optimalTrajectory_aux G lam T y X₀)).trans_eq
      (controlSampleObjective_optimalTrajectory_aux X₀ hlam hT.le hG_conv hG_c1)
  have hlb := controlSampleObjective_ge_valuePotential_add_excess hlam hT.le hG_conv hG_c1 hcurve
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, ‖u s - v₀‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hint_zero : ∫ s in (0 : ℝ)..T, ‖u s - v₀‖ ^ 2 = 0 := by nlinarith
  obtain ⟨hγ0, hu_cont, hγ_deriv⟩ := isControlledCurve_iff.mp hcurve
  have hu_eq : Set.EqOn u (fun _ ↦ v₀) (Set.Icc 0 T) := by
    intro s hs; by_contra hne
    have hcont_sq : ContinuousOn (fun r : ℝ ↦ ‖u r - v₀‖ ^ 2) (Set.Icc 0 T) :=
      fun r hr ↦ ((hu_cont r hr).sub continuousWithinAt_const).norm.pow 2
    linarith [intervalIntegral.integral_pos hT hcont_sq (fun _ _ ↦ sq_nonneg _)
      ⟨s, hs, pow_pos (norm_sub_pos_iff.mpr hne) 2⟩]
  refine ⟨hu_eq, fun t ht ↦ eq_of_has_deriv_right_eq (f' := fun _ ↦ v₀) (fun s hs ↦ ?_)
    (fun s _ ↦ (hasDerivAt_optimalTrajectory_raw G lam T y X₀ s).hasDerivWithinAt)
    (fun s hs ↦ (hγ_deriv s hs).continuousWithinAt)
    (isHiddenTrajectory_iff.mp
      (isHiddenTrajectory_optimalTrajectory lam T X₀ hlam hG_conv hG_c1)).2.1
    (hγ0.trans (optimalTrajectory_zero G lam T y X₀).symm) t ht⟩
  have hd := hasDerivWithinAt_Ici_of_Icc hs (hγ_deriv s ⟨hs.1, hs.2.le⟩)
  rwa [hu_eq ⟨hs.1, hs.2.le⟩] at hd

private lemma valuePotential_le_controlSampleObjective [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} (X₀ : E) (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    {γ' u' : ℝ → E} (hcurve' : IsControlledCurve 0 T X₀ γ' u') :
    valuePotential G lam T y X₀ 0 ≤ controlSampleObjective G lam 0 T y γ' u' := by
  have hlb := controlSampleObjective_ge_valuePotential_add_excess hlam hT hG_conv hG_c1 hcurve'
  have hnonneg : 0 ≤ (lam / 2) *
      ∫ s in (0 : ℝ)..T, ‖u' s - optimalVelocityField G lam T y X₀ 0‖ ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  linarith

/-- Existence and `[0, T]`-uniqueness of open-loop optimal trajectories and controls for
$\lambda > 0$ and $T > 0$. -/
theorem existsUnique_openLoop_minimizer_pos [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} (X₀ : E) (hlam : 0 < lam) (hT : 0 < T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    ∃ γ u : ℝ → E,
      (IsControlledCurve 0 T X₀ γ u ∧
        ∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
          controlSampleObjective G lam 0 T y γ u ≤ controlSampleObjective G lam 0 T y γ' u') ∧
      ∀ γ₁ u₁ : ℝ → E,
        IsControlledCurve 0 T X₀ γ₁ u₁ →
        (∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
          controlSampleObjective G lam 0 T y γ₁ u₁ ≤ controlSampleObjective G lam 0 T y γ' u') →
        Set.EqOn γ₁ γ (Set.Icc 0 T) ∧ Set.EqOn u₁ u (Set.Icc 0 T) :=
  ⟨optimalTrajectory G lam T y X₀, fun _ ↦ optimalVelocityField G lam T y X₀ 0,
    ⟨isControlledCurve_optimalTrajectory_aux G lam T y X₀, fun _ _ hcurve' ↦
      (controlSampleObjective_optimalTrajectory_aux X₀ hlam hT.le hG_conv hG_c1).trans_le
        (valuePotential_le_controlSampleObjective X₀ hlam hT.le hG_conv hG_c1 hcurve')⟩,
    fun _ _ hcurve₁ hmin₁ ↦
      (optimalTrajectory_eqOn_of_isMinOn_controlSampleObjective hlam hT hG_conv hG_c1 hcurve₁
        hmin₁).symm⟩

/-- Section 4 Theorem 1: on a nontrivial finite-dimensional Euclidean
space with $T > 0$ and convex $C^1$ terminal loss $G(\cdot, y)$, the open-loop optimal control
problem admits a unique minimizer on $[0, T]$ if and only if $\lambda > 0$. -/
theorem thm_well_posed_openLoop_iff [FiniteDimensional ℝ E] [Nontrivial E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} (X₀ : E) (hT : 0 < T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    (∃ γ u : ℝ → E,
      (IsControlledCurve 0 T X₀ γ u ∧
        ∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
          controlSampleObjective G lam 0 T y γ u ≤ controlSampleObjective G lam 0 T y γ' u') ∧
      ∀ γ₁ u₁ : ℝ → E,
        IsControlledCurve 0 T X₀ γ₁ u₁ →
        (∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
          controlSampleObjective G lam 0 T y γ₁ u₁ ≤ controlSampleObjective G lam 0 T y γ' u') →
        Set.EqOn γ₁ γ (Set.Icc 0 T) ∧ Set.EqOn u₁ u (Set.Icc 0 T)) ↔
      0 < lam := by
  refine ⟨fun ⟨γ, u, ⟨hcurve, hmin⟩, huniq⟩ ↦ ?_,
    fun hlam ↦ existsUnique_openLoop_minimizer_pos X₀ hlam hT hG_conv hG_c1⟩
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · exact absurd ⟨controlSampleObjective G lam 0 T y γ u,
      by rintro _ ⟨γ', u', h', rfl⟩; exact hmin γ' u' h'⟩
      (not_bddBelow_controlSampleObjective_of_neg G y X₀ hneg hT)
  · obtain ⟨γ_fam, u_fam, hfam_min, hfam_ne⟩ :=
      infinite_optimal_controls_of_lam_zero hT hcurve hmin
    exact absurd (fun t ht ↦ ((huniq _ _ (hfam_min 0).1 (hfam_min 0).2).1 ht).trans
      ((huniq _ _ (hfam_min 1).1 (hfam_min 1).2).1 ht).symm) (hfam_ne 0 1 zero_ne_one).1
  · exact hpos

private lemma continuous_gradient_of_c1 [CompleteSpace E] {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (gradient u) :=
  (toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

private lemma continuous_proxTerminal_fixed_time [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} {t : ℝ} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    Continuous (proxTerminal G lam T y t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun W₁ W₂ ↦ by
    simpa [dist_eq_norm] using norm_proxTerminal_sub_le W₁ W₂ hlam ht hG_conv hG_c1).continuous

/-- Feedback uniqueness under a full-support initial-state distribution: if $\lambda > 0$, $T > 0$,
$\mu$ gives positive mass to every nonempty open set, and a jointly continuous feedback field $f$
produces optimal trajectories for $\mu$-a.e. $X_0$, then $f(X, t) = f^*(X, t)$ on
$E \times [0, T]$. -/
theorem feedback_unique_of_fullSupport [FiniteDimensional ℝ E] [MeasurableSpace E]
    {G : E → Y → ℝ} {lam T : ℝ} {y : Y} {μ : Measure E} {f : E → ℝ → E}
    (hlam : 0 < lam) (hT : 0 < T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hμ : ∀ U : Set E, IsOpen U → U.Nonempty → 0 < μ U)
    (hf : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.Icc 0 T))
    (hopt : ∀ᵐ X₀ ∂μ, ∃ γ : ℝ → E,
      IsHiddenTrajectory f 0 T X₀ γ ∧
      ∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
        controlSampleObjective G lam 0 T y γ (fun t ↦ f (γ t) t) ≤
          controlSampleObjective G lam 0 T y γ' u') :
    ∀ X : E, ∀ t ∈ Set.Icc 0 T, f X t = optimalVelocityField G lam T y X t := by
  intro X t ht; by_contra hne
  have hf_t_cont : Continuous (fun W : E ↦ f W t) :=
    hf.comp_continuous (continuous_id.prodMk continuous_const) (fun W ↦ ⟨Set.mem_univ W, ht⟩)
  have hfstar_t_cont : Continuous (fun W : E ↦ optimalVelocityField G lam T y W t) := by
    rw [funext fun W ↦ optimalVelocityField_apply G lam T y W t]
    exact continuous_const.smul ((continuous_gradient_of_c1 hG_c1).comp
      (continuous_proxTerminal_fixed_time hlam ht.2 hG_conv hG_c1))
  let Φ : E → E := fun X₀ ↦ optimalTrajectory G lam T y X₀ t
  have hΦ_cont : Continuous Φ := by
    dsimp [Φ]; rw [funext fun X₀ ↦ optimalTrajectory_apply G lam T y X₀ t]
    exact continuous_id.sub (continuous_const.smul ((continuous_gradient_of_c1 hG_c1).comp
      (continuous_proxTerminal_fixed_time hlam hT.le hG_conv hG_c1)))
  let U : Set E := Φ ⁻¹' {W : E | f W t ≠ optimalVelocityField G lam T y W t}
  set Z_X := proxTerminal G lam T y t X
  let X₀_wit : E := Z_X + (T / lam) • gradient (fun W ↦ G W y) Z_X
  have hZ₀_wit : proxTerminal G lam T y 0 X₀_wit = Z_X := by
    symm; refine (proxTerminal_unique hlam hT.le hG_conv hG_c1).mp ?_; rw [sub_zero]
  have hΦ_wit : Φ X₀_wit = X := by
    dsimp [Φ, X₀_wit]; rw [optimalTrajectory_apply, hZ₀_wit]
    have hX := proxTerminal_add_grad X hlam ht.2 hG_conv hG_c1
    set g := gradient (fun W ↦ G W y) Z_X
    rwa [show Z_X + (T / lam) • g - (t / lam) • g = Z_X + ((T - t) / lam) • g by
      rw [show (T - t) / lam = T / lam - t / lam by ring, sub_smul, add_sub_assoc]]
  have hμU_pos : 0 < μ U := hμ U ((isOpen_ne_fun hf_t_cont hfstar_t_cont).preimage hΦ_cont)
    ⟨X₀_wit, by simpa [U, hΦ_wit] using hne⟩
  let S : Set E := {X₀ : E | ∃ γ : ℝ → E, IsHiddenTrajectory f 0 T X₀ γ ∧
    ∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
      controlSampleObjective G lam 0 T y γ (fun s ↦ f (γ s) s) ≤
        controlSampleObjective G lam 0 T y γ' u'}
  obtain ⟨X₀, hX₀U, hX₀S⟩ := Set.not_subset.mp
    (fun hsub : U ⊆ Sᶜ ↦ (measure_mono hsub).not_gt ((ae_iff.mp hopt) ▸ hμU_pos))
  obtain ⟨γ, hγ_traj, hγ_min⟩ := show X₀ ∈ S by simpa using hX₀S
  obtain ⟨hγ0, hγ_cont, hγ_deriv⟩ := isHiddenTrajectory_iff.mp hγ_traj
  obtain ⟨hu_eq, hγ_eq⟩ := optimalTrajectory_eqOn_of_isMinOn_controlSampleObjective hlam hT
    hG_conv hG_c1 (isControlledCurve_iff.mpr
      ⟨hγ0, hf.comp (hγ_cont.prodMk continuousOn_id) (fun s hs ↦ ⟨Set.mem_univ _, hs⟩), hγ_deriv⟩)
    hγ_min
  have h1 : f (γ t) t = optimalVelocityField G lam T y X₀ 0 := hu_eq ht
  have h2 := hγ_eq ht
  exact hX₀U (by dsimp [Φ]; rw [← h2, h1,
    ← optimalVelocityField_along_optimalTrajectory X₀ hlam ht hG_conv hG_c1, h2])

/-- Single-sample Dirac feedback non-uniqueness: when
$\mu = \delta_{X_0}$ with $\lambda > 0$ and $T > 0$, infinitely many distinct jointly continuous,
globally $X$-Lipschitz feedback fields $f_c$ induce the optimal trajectory from $X_0$ and attain
the minimum $\mu$-expected cost `valuePotential`. -/
theorem exists_counterexample_thm_well_posed_dirac_feedback [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {G : E → Y → ℝ} {lam T : ℝ} {y : Y} (X₀ : E) (hlam : 0 < lam) (hT : 0 < T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    {K : ℝ≥0} (hG_lip : LipschitzWith K (gradient (fun W ↦ G W y))) :
    ∃ f : ℝ → E → ℝ → E,
      (∀ c : ℝ,
        Continuous (Function.uncurry (f c)) ∧
        (∃ L : ℝ≥0, ∀ t : ℝ, LipschitzWith L (fun X ↦ f c X t)) ∧
        IsHiddenTrajectory (f c) 0 T X₀ (optimalTrajectory G lam T y X₀) ∧
        (∀ᵐ x ∂(Measure.dirac X₀),
          IsHiddenTrajectory (f c) 0 T x (optimalTrajectory G lam T y x)) ∧
        (∀ γ' u' : ℝ → E, IsControlledCurve 0 T X₀ γ' u' →
          controlSampleObjective G lam 0 T y (optimalTrajectory G lam T y X₀)
            (fun t ↦ f c (optimalTrajectory G lam T y X₀ t) t) ≤
            controlSampleObjective G lam 0 T y γ' u') ∧
        (∫ x, controlSampleObjective G lam 0 T y (optimalTrajectory G lam T y x)
            (fun t ↦ f c (optimalTrajectory G lam T y x t) t) ∂(Measure.dirac X₀) =
          valuePotential G lam T y X₀ 0)) ∧
      (∀ c₁ c₂ : ℝ, c₁ ≠ c₂ →
        ∃ X : E, ∃ t ∈ Set.Icc 0 T, f c₁ X t ≠ f c₂ X t) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let γ₀ := optimalTrajectory G lam T y X₀
  let f : ℝ → E → ℝ → E := fun c X t ↦
    optimalVelocityField G lam T y X (min t T) + c • (‖X - γ₀ t‖ • e₀)
  have hγ₀_cont : Continuous γ₀ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_optimalTrajectory_raw G lam T y X₀ s).continuousAt
  refine ⟨f, fun c ↦ ?_, fun c₁ c₂ hne ↦ ⟨X₀ + e₀, 0, ⟨le_rfl, hT.le⟩, fun heq ↦ hne ?_⟩⟩
  · have hf_cont : Continuous (Function.uncurry (f c)) := by
      have hclamp : ContinuousOn (fun p : E × ℝ ↦ proxTerminal G lam T y (min p.2 T) p.1)
          Set.univ :=
        (continuousOn_proxTerminal_uncurry hlam hG_conv hG_c1).comp
          (continuous_fst.prodMk (continuous_snd.min continuous_const)).continuousOn
          (fun ⟨W, _⟩ _ ↦ ⟨Set.mem_univ W, min_le_right _ T⟩)
      have h1 : Continuous (fun p : E × ℝ ↦ optimalVelocityField G lam T y p.1 (min p.2 T)) := by
        rw [funext fun p : E × ℝ ↦ optimalVelocityField_apply G lam T y p.1 (min p.2 T)]
        exact continuous_const.smul ((continuous_gradient_of_c1 hG_c1).comp
          (continuousOn_univ.mp hclamp))
      exact h1.add (continuous_const.smul
        (((continuous_fst.sub (hγ₀_cont.comp continuous_snd)).norm).smul continuous_const))
    have hf_lip : ∃ L : ℝ≥0, ∀ t : ℝ, LipschitzWith L (fun X ↦ f c X t) := by
      refine ⟨Real.toNNReal (1 / lam) * K + Real.toNNReal (|c| * ‖e₀‖), fun t ↦
        (lipschitzWith_optimalVelocityField hlam (min_le_right t T) hG_conv hG_c1 hG_lip).add
          (LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ ?_)⟩
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs,
        Real.coe_toNNReal _ (mul_nonneg (abs_nonneg c) (norm_nonneg e₀)),
        show |c| * (|‖X₁ - γ₀ t‖ - ‖X₂ - γ₀ t‖| * ‖e₀‖) =
          (|c| * ‖e₀‖) * |‖X₁ - γ₀ t‖ - ‖X₂ - γ₀ t‖| by ring]
      exact mul_le_mul_of_nonneg_left
        (by simpa using abs_norm_sub_norm_le (X₁ - γ₀ t) (X₂ - γ₀ t))
        (mul_nonneg (abs_nonneg c) (norm_nonneg e₀))
    have htraj_c : IsHiddenTrajectory (f c) 0 T X₀ γ₀ := by
      obtain ⟨h0, hc, hd⟩ :=
        isHiddenTrajectory_iff.mp (isHiddenTrajectory_optimalTrajectory lam T X₀ hlam hG_conv hG_c1)
      refine isHiddenTrajectory_iff.mpr ⟨h0, hc, fun t ht ↦ ?_⟩
      rw [show f c (γ₀ t) t = optimalVelocityField G lam T y (γ₀ t) t by
        simp [f, min_eq_left ht.2]]
      exact hd t ht
    have hae_c : ∀ᵐ x ∂(Measure.dirac X₀),
        IsHiddenTrajectory (f c) 0 T x (optimalTrajectory G lam T y x) := by
      rw [ae_iff]
      have hcompl : (Measure.dirac X₀) ({X₀}ᶜ : Set E) = 0 := by
        rw [Measure.dirac_apply' X₀ (measurableSet_singleton X₀).compl]; simp
      refine le_zero_iff.mp ((measure_mono ?_).trans hcompl.le)
      exact fun x hx hmem ↦ hx ((Set.mem_singleton_iff.mp hmem).symm ▸ htraj_c)
    have hobj_eq : controlSampleObjective G lam 0 T y γ₀ (fun t ↦ f c (γ₀ t) t) =
        valuePotential G lam T y X₀ 0 := by
      have hint_eq : (∫ s in (0 : ℝ)..T, ‖f c (γ₀ s) s‖ ^ 2) =
          ∫ s in (0 : ℝ)..T, ‖optimalVelocityField G lam T y X₀ 0‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [show f c (γ₀ t) t = optimalVelocityField G lam T y (γ₀ t) t by
          simp [f, min_eq_left ht.2],
          optimalVelocityField_along_optimalTrajectory X₀ hlam ht hG_conv hG_c1]
      rw [controlSampleObjective_apply, hint_eq, ← controlSampleObjective_apply,
        controlSampleObjective_optimalTrajectory_aux X₀ hlam hT.le hG_conv hG_c1]
    exact ⟨hf_cont, hf_lip, htraj_c, hae_c, fun _ _ hcurve' ↦
      hobj_eq.trans_le (valuePotential_le_controlSampleObjective X₀ hlam hT.le hG_conv hG_c1
        hcurve'), (MeasureTheory.integral_dirac _ _).trans hobj_eq⟩
  · dsimp [f] at heq
    have h1 := add_left_cancel heq
    have hnorm : ‖X₀ + e₀ - γ₀ 0‖ = ‖e₀‖ := by
      dsimp [γ₀]; rw [optimalTrajectory_zero, add_sub_cancel_left]
    rw [hnorm] at h1
    exact eq_of_smul_smul_eq he₀ (norm_ne_zero_iff.mpr he₀) h1

/-! ### 3. Non-Intersecting Characteristics & Smoothness of Value Gradient (`prop:charact_HJB`) -/

/-- Injectivity of $\nabla F_t(X) = X + \frac{T - t}{\lambda}\nabla G(X, y)$ for $\lambda > 0$ and
$t \le T$. -/
theorem injective_gradient_proxPotential [CompleteSpace E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {t : ℝ} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    Function.Injective (gradient (proxPotential G lam T y t)) :=
  (strictConvexOn_proxPotential hlam ht hG_conv).injective_gradient fun W ↦
    (hasGradientAt_proxPotential lam T t W ((hG_c1.differentiable one_ne_zero) W)).differentiableAt

/-- Equality of terminal states from backward-in-time trajectory intersection. -/
theorem eq_of_trajectory_eq_terminal [CompleteSpace E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {t : ℝ} {X_T Xtilde_T : E} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (heq : X_T + ((T - t) / lam) • gradient (fun W ↦ G W y) X_T =
      Xtilde_T + ((T - t) / lam) • gradient (fun W ↦ G W y) Xtilde_T) :
    X_T = Xtilde_T := by
  have hG_diff : Differentiable ℝ (fun W ↦ G W y) := hG_c1.differentiable one_ne_zero
  refine injective_gradient_proxPotential hlam ht hG_conv hG_c1 ?_
  rwa [gradient_proxPotential lam T t X_T (hG_diff X_T),
    gradient_proxPotential lam T t Xtilde_T (hG_diff Xtilde_T)]

/-- Distinct initial states $X_0 \ne \tilde{X}_0$ map to distinct terminal states under
$X_T = (\nabla F_0)^{-1}(X_0)$. -/
theorem terminal_ne_of_initial_ne [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {X₀ Xtilde₀ : E} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hne : X₀ ≠ Xtilde₀) :
    proxTerminal G lam T y 0 X₀ ≠ proxTerminal G lam T y 0 Xtilde₀ := by
  obtain ⟨hc1, hstrict, hgrad⟩ :=
    proxTerminal_eq_gradient_legendreDualPotential hlam hT hG_conv hG_c1
  exact fun heq ↦ hne (hstrict.injective_gradient (hc1.differentiable one_ne_zero)
    (by rw [← hgrad X₀, ← hgrad Xtilde₀, heq]))

/-- Appendix F.6 Proposition 2: optimal trajectories starting from
distinct initial conditions $X_0 \ne \tilde{X}_0$ with the same target $y$ never intersect on
$[0, T]$. -/
theorem prop_charact_HJB [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {X₀ Xtilde₀ : E} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hne : X₀ ≠ Xtilde₀) :
    ∀ t ∈ Set.Icc 0 T,
      optimalTrajectory G lam T y X₀ t ≠ optimalTrajectory G lam T y Xtilde₀ t := by
  intro t ht heq
  rw [optimalTrajectory_eq_terminal_add X₀ t hlam hT hG_conv hG_c1,
    optimalTrajectory_eq_terminal_add Xtilde₀ t hlam hT hG_conv hG_c1] at heq
  have hterm := eq_of_trajectory_eq_terminal hlam ht.2 hG_conv hG_c1 heq
  rw [optimalTrajectory_terminal X₀ hlam hT hG_conv hG_c1,
    optimalTrajectory_terminal Xtilde₀ hlam hT hG_conv hG_c1] at hterm
  exact terminal_ne_of_initial_ne hlam hT hG_conv hG_c1 hne hterm

/-- Spatial continuity of $\nabla_X \Phi_y(X, t)$ on $E$ for every $t \le T$ when $\lambda > 0$
and $G(\cdot, y)$ is convex and $C^1$. -/
theorem continuous_gradient_valuePotential [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} {t : ℝ} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    Continuous (fun W ↦ gradient (fun U ↦ valuePotential G lam T y U t) W) := by
  rw [funext fun W ↦ gradient_valuePotential W hlam ht hG_conv hG_c1]
  exact (continuous_gradient_of_c1 hG_c1).comp
    (continuous_proxTerminal_fixed_time hlam ht hG_conv hG_c1)

end InnerSpace

end Papers.arxiv_2505_13499

end

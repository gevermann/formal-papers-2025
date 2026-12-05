module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzo Ferreira Tomaz Silva, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Multivariable Extremum Seeking
   Unit-Vector Control Design", arXiv:2504.07251 (v1), https://arxiv.org/abs/2504.07251. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07251.LMIControllerDesign
public import Papers.arxiv_2504_07251.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Averaging Stability, Reaching-Time Optimization, and Numerical LMI Witness

Formalization of the averaged convergence analysis (Section 3.2), reaching-time optimization
(Section 3.3), and numerical LMI synthesis (Section 4) of Silva–Coutinho–Oliveira–Krstić,
*Multivariable Extremum Seeking Unit-Vector Control Design* (`arXiv:2504.07251v1`), under
standard Lean axioms:

1. **Average convergence & static bounds**: finite-time convergence of the average estimation error
   `thetaTildeAv` via `thm_2_physical_time`, monotonic Lyapunov decay along the polytopic
   unit-vector flow, explicit exponential envelope bounds using Rayleigh quotients on $P = X^{-1}$
   and $H_\alpha$, and Euclidean norm bounds for `ditherS` and `quadMap`.
2. **Reaching-time optimization**: Schur-complement consequences of the domain-of-attraction LMI
   `domainLMI` and decay-rate maximization LMI `reachingLMI`, certifying
   $\mathcal{B}_{\varphi^{-1}} \subseteq \mathcal{V}$ and $T_r \le \rho$.
3. **Numerical witness**: explicit rational verification of `UVCLMICondition`, `domainLMI`,
   `reachingLMI`, and the reaching-time bound for the 2-dimensional polytopic Hessian benchmark.

## Main declarations

- **Spectral helper**: `lambdaMax`, `lambdaMax_def`, `lambdaMin_le_lambdaMax`, `lambdaMax_pos`.
- **Section 3.2**: `thm_1_avg_finite_time`, `thm_1_avg_exp_decay`, `norm_ditherS_le`,
  `abs_quadMap_sub_le`.
- **Section 3.3**: `domainLMI`, `reachingLMI`, `sublevelSetV`, `UVCOptFeasible`,
  `domainLMI_nonneg_imp`, `reachingLMI_nonneg_le`, `reachingLMI_nonneg_posDef`,
  `reachingLMI_nonneg_imp`, `thm_reaching_time_optimization`,
  `thm_reaching_time_optimization_of_norm_le`.
- **Section 4**: `numH0`, `numH`, `numX`, `numPhi`, `numMu`, `numK`, `numL`, `numM`, `numRho`,
  `numL_mul_numX_inv`, `numH0_posDef`, `numH_posDef`, `numH_polytopic_posDef`,
  `numUVC_LMICondition`, `num_domainLMI_nonneg`, `num_reachingLMI_nonneg`, `num_uvcOptFeasible`,
  `num_reaching_time_witness`.

## Source correspondence

`root.tex`:
- Section 3.2 (`\label{thm:1}` average dynamics and static bounds): `thm_1_avg_finite_time`,
  `thm_1_avg_exp_decay`, `norm_ditherS_le`, `abs_quadMap_sub_le`.
- Section 3.3 (`\label{eq:proof_1_condition2_UVC}`, `\label{eq:conjunto_omega}`,
  `\label{eq:maximize_Q}`, `\label{eq:reaching_time_bounded}`, `\label{eq:optmization_problem}`):
  `domainLMI`, `reachingLMI`, `sublevelSetV`, `UVCOptFeasible`, `domainLMI_nonneg_imp`,
  `reachingLMI_nonneg_imp`, `thm_reaching_time_optimization`.
- Section 4 (`\label{sec:results}`): `numH0`, `numH`, `numX`, `numPhi`, `numMu`, `numK`, `numL`,
  `numM`, `numRho`, `numL_mul_numX_inv`, `numH0_posDef`, `numH_posDef`, `numH_polytopic_posDef`,
  `numUVC_LMICondition`, `num_domainLMI_nonneg`, `num_reachingLMI_nonneg`, `num_uvcOptFeasible`,
  `num_reaching_time_witness`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2504_07251

/-! ### 1. Spectral Helpers and Monotone Lyapunov Decay -/

section SpectralAndDecay

/-- Largest eigenvalue $\lambda_{\max}(A)$ of a real symmetric matrix
`A : Matrix (Fin n) (Fin n) ℝ` for nonzero dimension `n`. -/
def lambdaMax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `lambdaMax`. -/
lemma lambdaMax_def {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    lambdaMax hA = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl

/-- Ordering between extremal eigenvalues: $\lambda_{\min}(A) \le \lambda_{\max}(A)$. -/
theorem lambdaMin_le_lambdaMax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : lambdaMin hA ≤ lambdaMax hA := by
  rw [lambdaMin_def, lambdaMax_def]
  exact hA.eigenvalues₀_antitone (Fin.zero_le _)

/-- Strict positivity $\lambda_{\max}(A) > 0$ for every positive-definite real matrix `A`. -/
theorem lambdaMax_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < lambdaMax hA.isHermitian :=
  (lambdaMin_pos hA).trans_le (lambdaMin_le_lambdaMax hA.isHermitian)

private lemma lambdaMin_mul_norm_le_norm_toEuclideanLin {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    lambdaMin hA.isHermitian * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hray : lambdaMin hA.isHermitian * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
      rw [lambdaMin_def]
      exact hA.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
    have hcs : ⟪v, A.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ :=
      real_inner_le_norm v (A.toEuclideanLin v)
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    nlinarith

private lemma toEuclideanLin_eq_zero_iff_of_posDef {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hle : lambdaMin hA.isHermitian * ‖v‖ ≤ 0 := by
    simpa [h] using lambdaMin_mul_norm_le_norm_toEuclideanLin hA v
  have hnorm_le : ‖v‖ ≤ 0 := nonpos_of_mul_nonpos_right hle (lambdaMin_pos hA)
  exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg v))

private lemma lyapV_zCoord_nonneg_of_posDef {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (g : EuclideanSpace ℝ (Fin n)) : 0 ≤ lyapV P (zCoord g) := by
  rw [lyapV_def]
  have hray := hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (zCoord g)
  rw [← lambdaMin_def hP.isHermitian] at hray
  exact le_trans (mul_nonneg (lambdaMin_pos hP).le (sq_nonneg _)) hray

private lemma lyapV_zCoord_antitone_of_ode {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g (((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lyapV X⁻¹ (zCoord (g b)) ≤ lyapV X⁻¹ (zCoord (g a)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  by_cases hgb : g b = 0
  · rw [hgb, zCoord_zero, lyapV_zero]
    exact lyapV_zCoord_nonneg_of_posDef (uvcP_posDef hLMI) (g a)
  have hnon_esc := (thm_2_physical_time hLMI hα_nonneg hα_sum hg_cont hg_ode).2.1
  have hne : ∀ x ∈ Ioo a b, g x ≠ 0 := fun x hx hgx ↦
    hgb (hnon_esc x (ha.trans hx.1.le) hgx b hx.2.le)
  set v : ℝ → ℝ := fun s ↦ lyapV X⁻¹ (zCoord (g s))
  have hv_cont : ContinuousOn v (Icc a b) :=
    ((continuous_lyapV X⁻¹).comp continuous_zCoord).comp_continuousOn
      (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
  have hv_deriv : ∀ x ∈ Ioo a b, HasDerivAt v (deriv v x) x := fun x hx ↦ by
    obtain ⟨d, hd, _⟩ := lyapV_zCoord_hasDerivAt_le hLMI hα_nonneg hα_sum zero_lt_one
      (hne x hx) (by simpa only [one_smul] using hg_ode x (ha.trans_lt hx.1) (hne x hx))
    rwa [hd.deriv]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) hab_lt hv_cont hv_deriv
  obtain ⟨d, hd, hd_le⟩ := lyapV_zCoord_hasDerivAt_le hLMI hα_nonneg hα_sum zero_lt_one
    (hne ξ hξ) (by simpa only [one_smul] using hg_ode ξ (ha.trans_lt hξ.1) (hne ξ hξ))
  rw [hd.deriv] at hslope
  have hQ_pos : 0 < lambdaMin (uvcQ_posDef hLMI).isHermitian :=
    lambdaMin_pos (uvcQ_posDef hLMI)
  have hdiv_nonpos : (v b - v a) / (b - a) ≤ 0 := by
    rw [← hslope]
    linarith
  have h1 := (div_le_iff₀ (sub_pos.mpr hab_lt)).mp hdiv_nonpos
  linarith

end SpectralAndDecay

/-! ### 2. Section 3.2: Average Finite-Time / Exponential Decay and Practical Convergence -/

section AveragingConvergence

private lemma gAv_solves_physical_time_ode {N n : ℕ}
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {X L : Matrix (Fin n) (Fin n) ℝ}
    {α : Fin N → ℝ} {thetaTildeAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (htheta_cont : ContinuousOn thetaTildeAv (Ici 0))
    (htheta_ode : ∀ t > 0, thetaTildeAv t ≠ 0 →
      HasDerivAt thetaTildeAv
        ((L * X⁻¹).toEuclideanLin
          (unitVectorPhi ((polytopicHessian H α).toEuclideanLin (thetaTildeAv t)))) t) :
    let Hα := polytopicHessian H α
    let gAv := fun t ↦ Hα.toEuclideanLin (thetaTildeAv t)
    ContinuousOn gAv (Ici 0) ∧
      ∀ t > 0, gAv t ≠ 0 →
        HasDerivAt gAv (((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖gAv t‖⁻¹ • gAv t)) t := by
  dsimp only
  set Hα := polytopicHessian H α
  set gAv : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Hα.toEuclideanLin (thetaTildeAv t)
  refine ⟨Hα.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn htheta_cont,
    fun t ht hgt ↦ ?_⟩
  have hne : thetaTildeAv t ≠ 0 := by
    intro h0
    apply hgt
    simp [h0]
  have hcomp :=
    Hα.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (htheta_ode t ht hne)
  refine hcomp.congr_deriv ?_
  have hmul : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := fun A B v ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  change Hα.toEuclideanLin ((L * X⁻¹).toEuclideanLin (unitVectorPhi (gAv t))) =
    ((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖gAv t‖⁻¹ • gAv t)
  rw [unitVectorPhi_apply, hmul, ← polytopicHessian_apply H α]

/-- **Average finite-time stability of estimation error**: under `UVCLMICondition`, any
polytopic weight $\alpha \in \Lambda$ with $H_\alpha > 0$, and any continuous trajectory
$\tilde{\theta}_{\mathrm{av}}$ solving $\dot{\tilde{\theta}}_{\mathrm{av}} = K \phi(H_\alpha
\tilde{\theta}_{\mathrm{av}})$ away from the origin, the transformed gradient trajectory
$g_{\mathrm{av}} = H_\alpha \tilde{\theta}_{\mathrm{av}}$ satisfies the physical-time UVC
dynamics, does not escape the origin, and satisfies $\tilde{\theta}_{\mathrm{av}}(t) = 0$ for all
$t \ge T_r$. -/
theorem thm_1_avg_finite_time {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα : α ∈ unitSimplex N)
    (hHα : (polytopicHessian H α).PosDef) {thetaTildeAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (htheta_cont : ContinuousOn thetaTildeAv (Ici 0))
    (htheta_ode : ∀ t > 0, thetaTildeAv t ≠ 0 →
      HasDerivAt thetaTildeAv
        ((L * X⁻¹).toEuclideanLin
          (unitVectorPhi ((polytopicHessian H α).toEuclideanLin (thetaTildeAv t)))) t) :
    let g0 : EuclideanSpace ℝ (Fin n) := (polytopicHessian H α).toEuclideanLin (thetaTildeAv 0)
    let T_r : ℝ :=
      (if g0 = 0 then 0 else lyapV X⁻¹ (zCoord g0)) /
        lambdaMin (uvcQ_posDef hLMI).isHermitian
    0 ≤ T_r ∧ (∀ t₀ ≥ 0, thetaTildeAv t₀ = 0 → ∀ t ≥ t₀, thetaTildeAv t = 0) ∧
      (∀ t ≥ T_r, thetaTildeAv t = 0) := by
  dsimp only
  rw [mem_unitSimplex_iff] at hα
  set Hα := polytopicHessian H α
  set gAv : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Hα.toEuclideanLin (thetaTildeAv t)
  obtain ⟨hg_cont, hg_ode⟩ := gAv_solves_physical_time_ode htheta_cont htheta_ode
  obtain ⟨hTr_nn, hnon_esc, hreach⟩ := thm_2_physical_time hLMI hα.1 hα.2 hg_cont hg_ode
  refine ⟨hTr_nn, fun t₀ ht₀ h0 t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hg0 : gAv t₀ = 0 := by simp [gAv, h0]
    exact (toEuclideanLin_eq_zero_iff_of_posDef hHα _).mp (hnon_esc t₀ ht₀ hg0 t ht)
  · exact (toEuclideanLin_eq_zero_iff_of_posDef hHα _).mp (hreach t ht)

/-- **Explicit exponential envelope for the average estimation error**: using monotonicity of
$V(z(H_\alpha \tilde{\theta}_{\mathrm{av}}(t)))$ on $[0, T_r]$ and two-sided Rayleigh bounds on
$P = X^{-1}$ and $H_\alpha$, for any decay rate $\eta > 0$ there is an explicit nonnegative
constant $\bar{\kappa}$ such that $\|\tilde{\theta}_{\mathrm{av}}(t)\| \le \bar{\kappa}
e^{-\eta t}$ for all $t \ge 0$. -/
theorem thm_1_avg_exp_decay {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα : α ∈ unitSimplex N)
    (hHα : (polytopicHessian H α).PosDef) {thetaTildeAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (htheta_cont : ContinuousOn thetaTildeAv (Ici 0))
    (htheta_ode : ∀ t > 0, thetaTildeAv t ≠ 0 →
      HasDerivAt thetaTildeAv
        ((L * X⁻¹).toEuclideanLin
          (unitVectorPhi ((polytopicHessian H α).toEuclideanLin (thetaTildeAv t)))) t)
    {η : ℝ} (hη : 0 < η) :
    let g0 : EuclideanSpace ℝ (Fin n) := (polytopicHessian H α).toEuclideanLin (thetaTildeAv 0)
    let T_r : ℝ :=
      (if g0 = 0 then 0 else lyapV X⁻¹ (zCoord g0)) /
        lambdaMin (uvcQ_posDef hLMI).isHermitian
    let kappaBar : ℝ :=
      (lambdaMax (uvcP_posDef hLMI).isHermitian / lambdaMin (uvcP_posDef hLMI).isHermitian) *
        (lambdaMax hHα.isHermitian / lambdaMin hHα.isHermitian) *
        ‖thetaTildeAv 0‖ * Real.exp (η * T_r)
    0 ≤ kappaBar ∧ ∀ t ≥ 0, ‖thetaTildeAv t‖ ≤ kappaBar * Real.exp (-η * t) := by
  dsimp only
  rw [mem_unitSimplex_iff] at hα
  set Hα := polytopicHessian H α
  set gAv : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Hα.toEuclideanLin (thetaTildeAv t)
  set P := X⁻¹
  have hP : P.PosDef := uvcP_posDef hLMI
  have hP_min : 0 < lambdaMin hP.isHermitian := lambdaMin_pos hP
  have hP_max : 0 < lambdaMax hP.isHermitian := lambdaMax_pos hP
  have hH_min : 0 < lambdaMin hHα.isHermitian := lambdaMin_pos hHα
  have hH_max : 0 < lambdaMax hHα.isHermitian := lambdaMax_pos hHα
  set T_r : ℝ :=
    (if gAv 0 = 0 then 0 else lyapV P (zCoord (gAv 0))) /
      lambdaMin (uvcQ_posDef hLMI).isHermitian
  set C0 : ℝ :=
    (lambdaMax hP.isHermitian / lambdaMin hP.isHermitian) *
      (lambdaMax hHα.isHermitian / lambdaMin hHα.isHermitian) * ‖thetaTildeAv 0‖
  set kappaBar : ℝ := C0 * Real.exp (η * T_r)
  have hC0_nn : 0 ≤ C0 :=
    mul_nonneg (mul_nonneg (div_nonneg hP_max.le hP_min.le) (div_nonneg hH_max.le hH_min.le))
      (norm_nonneg _)
  have hkappa_nn : 0 ≤ kappaBar := mul_nonneg hC0_nn (Real.exp_pos _).le
  refine ⟨hkappa_nn, fun t ht ↦ ?_⟩
  obtain ⟨hg_cont, hg_ode⟩ := gAv_solves_physical_time_ode htheta_cont htheta_ode
  obtain ⟨-, -, hreach⟩ := thm_2_physical_time hLMI hα.1 hα.2 hg_cont hg_ode
  by_cases ht_ge : T_r ≤ t
  · have hzero : thetaTildeAv t = 0 :=
      (toEuclideanLin_eq_zero_iff_of_posDef hHα _).mp (hreach t ht_ge)
    rw [hzero, norm_zero]
    exact mul_nonneg hkappa_nn (Real.exp_pos _).le
  have ht_lt : t < T_r := lt_of_not_ge ht_ge
  have hV_dec : lyapV P (zCoord (gAv t)) ≤ lyapV P (zCoord (gAv 0)) :=
    lyapV_zCoord_antitone_of_ode hLMI hα.1 hα.2 hg_cont hg_ode le_rfl ht
  have hP_lo : lambdaMin hP.isHermitian * ‖gAv t‖ ≤ lyapV P (zCoord (gAv t)) := by
    rw [← norm_zCoord_sq (gAv t), lyapV_def, lambdaMin_def]
    exact hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (zCoord (gAv t))
  have hP_hi : lyapV P (zCoord (gAv 0)) ≤ lambdaMax hP.isHermitian * ‖gAv 0‖ := by
    rw [← norm_zCoord_sq (gAv 0), lyapV_def, lambdaMax_def]
    exact hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (zCoord (gAv 0))
  have hH_lo : lambdaMin hHα.isHermitian * ‖thetaTildeAv t‖ ≤ ‖gAv t‖ :=
    lambdaMin_mul_norm_le_norm_toEuclideanLin hHα (thetaTildeAv t)
  have hH_hi : ‖gAv 0‖ ≤ lambdaMax hHα.isHermitian * ‖thetaTildeAv 0‖ := by
    simpa only [gAv, lambdaMax_def] using
      hHα.posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm (thetaTildeAv 0)
  have hg_le : ‖gAv t‖ ≤ (lambdaMax hP.isHermitian / lambdaMin hP.isHermitian) * ‖gAv 0‖ := by
    have h1 : lambdaMin hP.isHermitian * ‖gAv t‖ ≤ lambdaMax hP.isHermitian * ‖gAv 0‖ :=
      hP_lo.trans (hV_dec.trans hP_hi)
    rw [div_mul_eq_mul_div, le_div_iff₀' hP_min]
    exact h1
  have htheta_le : ‖thetaTildeAv t‖ ≤ C0 := by
    have h1 : lambdaMin hHα.isHermitian * ‖thetaTildeAv t‖ ≤
        (lambdaMax hP.isHermitian / lambdaMin hP.isHermitian) *
          (lambdaMax hHα.isHermitian * ‖thetaTildeAv 0‖) :=
      hH_lo.trans (hg_le.trans (mul_le_mul_of_nonneg_left hH_hi (div_nonneg hP_max.le hP_min.le)))
    have h2 : ‖thetaTildeAv t‖ ≤ C0 := by
      have hdiv := (le_div_iff₀' hH_min).mpr h1
      refine hdiv.trans_eq ?_
      simp only [C0]
      ring
    exact h2
  have hexp : 1 ≤ Real.exp (η * T_r) * Real.exp (-η * t) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_pos hη (sub_pos.mpr ht_lt)]
  calc ‖thetaTildeAv t‖ ≤ C0 := htheta_le
    _ = C0 * 1 := (mul_one C0).symm
    _ ≤ C0 * (Real.exp (η * T_r) * Real.exp (-η * t)) := mul_le_mul_of_nonneg_left hexp hC0_nn
    _ = kappaBar * Real.exp (-η * t) := by simp only [kappaBar, mul_assoc]

/-- Euclidean norm bound on the sinusoidal dither signal: $\|S(t)\| \le \sqrt{\sum_i a_i^2}$. -/
theorem norm_ditherS_le {n : ℕ} (a omegaVec : Fin n → ℝ) (t : ℝ) :
    ‖ditherS a omegaVec t‖ ≤ Real.sqrt (∑ i, a i ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ditherS_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)

/-- Quadratic growth bound around the optimizer:
$|Q(\theta) - Q^*| \le \frac{1}{2} \|H_\alpha\|_{\mathrm{op}} \|\theta - \theta^*\|^2$. -/
theorem abs_quadMap_sub_le {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (Hα : Matrix (Fin n) (Fin n) ℝ) (theta : EuclideanSpace ℝ (Fin n)) :
    |quadMap qStar thetaStar Hα theta - qStar| ≤
      (1 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ * ‖theta - thetaStar‖ ^ 2 := by
  rw [quadMap_apply, add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcs : |⟪theta - thetaStar, Hα.toEuclideanLin (theta - thetaStar)⟫_ℝ| ≤
      ‖theta - thetaStar‖ * ‖Hα.toEuclideanLin (theta - thetaStar)‖ :=
    abs_real_inner_le_norm (theta - thetaStar) (Hα.toEuclideanLin (theta - thetaStar))
  have hop : ‖Hα.toEuclideanLin (theta - thetaStar)‖ ≤
      ‖Hα.toEuclideanLin.toContinuousLinearMap‖ * ‖theta - thetaStar‖ :=
    Hα.toEuclideanLin.toContinuousLinearMap.le_opNorm (theta - thetaStar)
  have hmul : ‖theta - thetaStar‖ * ‖Hα.toEuclideanLin (theta - thetaStar)‖ ≤
      ‖Hα.toEuclideanLin.toContinuousLinearMap‖ * ‖theta - thetaStar‖ ^ 2 := by
    calc ‖theta - thetaStar‖ * ‖Hα.toEuclideanLin (theta - thetaStar)‖
        ≤ ‖theta - thetaStar‖ * (‖Hα.toEuclideanLin.toContinuousLinearMap‖ * ‖theta - thetaStar‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖Hα.toEuclideanLin.toContinuousLinearMap‖ * ‖theta - thetaStar‖ ^ 2 := by ring
  exact mul_le_mul_of_nonneg_left (hcs.trans hmul) (by norm_num) |>.trans_eq (by ring)

end AveragingConvergence

/-! ### 3. Section 3.3: Reaching-Time Minimization LMIs -/

section ReachingTimeOptimization

/-- Domain-of-attraction LMI matrix $\begin{bmatrix} \varphi I & I \\ I & X \end{bmatrix}$
certifying $X^{-1} \le \varphi I$. -/
def domainLMI {n : ℕ} (φ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (φ • 1) 1 1 X

/-- Definitional expansion of `domainLMI`. -/
lemma domainLMI_def {n : ℕ} (φ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    domainLMI φ X = Matrix.fromBlocks (φ • 1) 1 1 X := rfl

/-- Reaching-time LMI matrix $\begin{bmatrix} M & X \\ X & \rho I \end{bmatrix}$ certifying
$\rho^{-1} I \le X^{-1} M X^{-1}$. -/
def reachingLMI {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks M X X (ρ • 1)

/-- Definitional expansion of `reachingLMI`. -/
lemma reachingLMI_def {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    reachingLMI M X ρ = Matrix.fromBlocks M X X (ρ • 1) := rfl

/-- Lyapunov sublevel set $\mathcal{V} = \{g \in \mathbb{R}^n : V(z(g)) \le 1\}$. -/
def sublevelSetV {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {g | lyapV P (zCoord g) ≤ 1}

/-- Definitional expansion of `sublevelSetV`. -/
lemma sublevelSetV_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    sublevelSetV P = {g : EuclideanSpace ℝ (Fin n) | lyapV P (zCoord g) ≤ 1} := rfl

/-- Membership characterization for `sublevelSetV`. -/
@[simp, grind =]
lemma mem_sublevelSetV_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : g ∈ sublevelSetV P ↔ lyapV P (zCoord g) ≤ 1 := Iff.rfl

/-- Feasibility predicate for the reaching-time minimization semidefinite program:
`UVCLMICondition H μ X M L`, `0 ≤ domainLMI φ X`, `0 ≤ reachingLMI M X ρ`, `0 < φ`, and `0 < ρ`. -/
def UVCOptFeasible {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ) (μ φ ρ : ℝ)
    (X M L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  UVCLMICondition H μ X M L ∧ 0 ≤ domainLMI φ X ∧ 0 ≤ reachingLMI M X ρ ∧ 0 < φ ∧ 0 < ρ

/-- Characterization of `UVCOptFeasible`. -/
@[simp, grind =]
theorem uvcOptFeasible_iff {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ) (μ φ ρ : ℝ)
    (X M L : Matrix (Fin n) (Fin n) ℝ) :
    UVCOptFeasible H μ φ ρ X M L ↔
      UVCLMICondition H μ X M L ∧ 0 ≤ domainLMI φ X ∧ 0 ≤ reachingLMI M X ρ ∧ 0 < φ ∧ 0 < ρ :=
  Iff.rfl

private lemma smul_one_inv {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_right_inv (by simp [hc])

/-- Schur-complement consequences of `0 ≤ domainLMI φ X`: for `0 < φ` and `X.PosDef`,
$X^{-1} \le \varphi I$, $V(z(g)) \le \varphi \|g\|$, and $\{g : \|g\| \le \varphi^{-1}\} \subseteq
\mathcal{V}$. -/
theorem domainLMI_nonneg_imp {n : ℕ} {φ : ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hdom : 0 ≤ domainLMI φ X) (hφ : 0 < φ) (hX : X.PosDef) :
    X⁻¹ ≤ φ • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ g : EuclideanSpace ℝ (Fin n), lyapV X⁻¹ (zCoord g) ≤ φ * ‖g‖) ∧
      {g : EuclideanSpace ℝ (Fin n) | ‖g‖ ≤ φ⁻¹} ⊆ sublevelSetV X⁻¹ := by
  let _ : Invertible X := hX.isUnit.invertible
  have hpsd : (Matrix.fromBlocks (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1
      (1 : Matrix (Fin n) (Fin n) ℝ)ᴴ X).PosSemidef := by
    rw [Matrix.conjTranspose_one, ← domainLMI_def]
    exact Matrix.nonneg_iff_posSemidef.mp hdom
  have hschur : X⁻¹ ≤ φ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h := (hX.fromBlocks₂₂ (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1).mp hpsd
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact Matrix.le_iff.mpr h
  have hlyap : ∀ g : EuclideanSpace ℝ (Fin n), lyapV X⁻¹ (zCoord g) ≤ φ * ‖g‖ := by
    intro g
    set z := zCoord g
    have hdiff := (Matrix.le_iff.mp hschur).dotProduct_mulVec_nonneg z.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hdiff
    have hzz : z.ofLp ⬝ᵥ z.ofLp = ‖g‖ := by
      have hnorm : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
        simpa [EuclideanSpace.norm_sq_eq, dotProduct, pow_two] using
          (EuclideanSpace.norm_sq_eq z).symm
      rw [hnorm, norm_zCoord_sq]
    have hzP : z.ofLp ⬝ᵥ X⁻¹ *ᵥ z.ofLp = lyapV X⁻¹ z := by
      rw [lyapV_def, Matrix.inner_toEuclideanLin_eq_dotProduct]
    rw [hzz, hzP] at hdiff
    linarith
  refine ⟨hschur, hlyap, fun g hg ↦ ?_⟩
  rw [mem_sublevelSetV_iff]
  calc lyapV X⁻¹ (zCoord g) ≤ φ * ‖g‖ := hlyap g
    _ ≤ φ * φ⁻¹ := mul_le_mul_of_nonneg_left hg hφ.le
    _ = 1 := mul_inv_cancel₀ hφ.ne'

/-- Schur-complement Loewner lower bound from `0 ≤ reachingLMI M X ρ`: for `0 < ρ` and `X.PosDef`,
$\rho^{-1} I \le X^{-1} M X^{-1}$. -/
theorem reachingLMI_nonneg_le {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hreach : 0 ≤ reachingLMI M X ρ) (hρ : 0 < ρ) (hX : X.PosDef) :
    ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X⁻¹ * M * X⁻¹ := by
  have hρI : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hρ
  let _ : Invertible (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) := hρI.isUnit.invertible
  let _ : Invertible X := hX.isUnit.invertible
  have hXH : Xᴴ = X := hX.isHermitian.eq
  have hpsd : (Matrix.fromBlocks M X Xᴴ (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
    rw [hXH, ← reachingLMI_def]
    exact Matrix.nonneg_iff_posSemidef.mp hreach
  have hschur : (M - X * (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Xᴴ).PosSemidef :=
    (hρI.fromBlocks₂₂ M X).mp hpsd
  rw [smul_one_inv hρ.ne', hXH, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hschur
  have hcong := hschur.conjTranspose_mul_mul_same X⁻¹
  have hXinvH : X⁻¹ᴴ = X⁻¹ := hX.inv.isHermitian.eq
  have hXsq : X⁻¹ * (X * X) * X⁻¹ = 1 := by
    calc X⁻¹ * (X * X) * X⁻¹ = (X⁻¹ * X) * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  rw [hXinvH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hXsq] at hcong
  exact Matrix.le_iff.mpr hcong

/-- Positive definiteness of $Q = X^{-1} M X^{-1}$ deduced directly from `0 ≤ reachingLMI M X ρ`,
`0 < ρ`, and `X.PosDef`. -/
theorem reachingLMI_nonneg_posDef {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hreach : 0 ≤ reachingLMI M X ρ) (hρ : 0 < ρ) (hX : X.PosDef) :
    (X⁻¹ * M * X⁻¹).PosDef := by
  have hle := reachingLMI_nonneg_le hreach hρ hX
  have hpos : (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hρ)
  simpa only [add_sub_cancel] using hpos.add_posSemidef (Matrix.le_iff.mp hle)

/-- Eigenvalue lower bound from `0 ≤ reachingLMI M X ρ`: for `[NeZero n]`, `0 < ρ`, and
`X.PosDef`, $\rho^{-1} I \le X^{-1} M X^{-1}$ and $\rho^{-1} \le \lambda_{\min}(Q)$ for any
positivity witness `hQ : (X⁻¹ * M * X⁻¹).PosDef`. -/
theorem reachingLMI_nonneg_imp {n : ℕ} [NeZero n] {M X : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hreach : 0 ≤ reachingLMI M X ρ) (hρ : 0 < ρ) (hX : X.PosDef) :
    ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X⁻¹ * M * X⁻¹ ∧
      ∀ hQ : (X⁻¹ * M * X⁻¹).PosDef, ρ⁻¹ ≤ lambdaMin hQ.isHermitian := by
  have hle := reachingLMI_nonneg_le hreach hρ hX
  refine ⟨hle, fun hQ ↦ ?_⟩
  let k : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let u : EuclideanSpace ℝ (Fin n) := hQ.isHermitian.eigenvectorBasis (e k)
  have hu_norm : ‖u‖ = 1 := hQ.isHermitian.eigenvectorBasis.orthonormal.1 (e k)
  have heig : hQ.isHermitian.eigenvalues (e k) = lambdaMin hQ.isHermitian := by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, lambdaMin_def]
  have hquad : lambdaMin hQ.isHermitian = star u.ofLp ⬝ᵥ (X⁻¹ * M * X⁻¹) *ᵥ u.ofLp := by
    rw [← heig, hQ.isHermitian.eigenvalues_eq (e k), RCLike.re_to_real]
  have hdiff := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg u.ofLp
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, star_trivial] at hdiff
  have hu_sq : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow] at hnorm
    simpa [dotProduct, pow_two] using hnorm.symm
  rw [star_trivial] at hquad
  rw [hu_sq, mul_one, ← hquad] at hdiff
  linarith

/-- **Guaranteed reaching-time bound for the LMI optimization program**: combining
`UVCLMICondition`, `0 ≤ domainLMI φ X`, `0 ≤ reachingLMI M X ρ` with `0 < φ`, `0 < ρ`, and
initial condition `g 0 ∈ sublevelSetV X⁻¹` along the physical-time UVC ODE, the ball of radius
$\varphi^{-1}$ is contained in `sublevelSetV X⁻¹`, the reaching time satisfies $T_r \le \rho$,
and $g(t) = 0$ for all $t \ge \rho$. -/
theorem thm_reaching_time_optimization {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ φ ρ : ℝ}
    {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L)
    (hdom : 0 ≤ domainLMI φ X) (hreach : 0 ≤ reachingLMI M X ρ)
    (hφ : 0 < φ) (hρ : 0 < ρ)
    {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg0 : g 0 ∈ sublevelSetV X⁻¹)
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g (((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t) :
    let T_r : ℝ :=
      (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
        lambdaMin (uvcQ_posDef hLMI).isHermitian
    {v | ‖v‖ ≤ φ⁻¹} ⊆ sublevelSetV X⁻¹ ∧ 0 ≤ T_r ∧ T_r ≤ ρ ∧ ∀ t ≥ ρ, g t = 0 := by
  dsimp only
  have hball := (domainLMI_nonneg_imp hdom hφ hLMI.2.1).2.2
  have hlam_ge := (reachingLMI_nonneg_imp hreach hρ hLMI.2.1).2 (uvcQ_posDef hLMI)
  obtain ⟨hTr_nn, -, hfin⟩ := thm_2_physical_time hLMI hα_nonneg hα_sum hg_cont hg_ode
  have hV0_le : (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) ≤ 1 := by
    split_ifs with h0
    · norm_num
    · exact mem_sublevelSetV_iff X⁻¹ (g 0) |>.mp hg0
  have hTr_le :
      (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
          lambdaMin (uvcQ_posDef hLMI).isHermitian ≤ ρ := by
    have hlam_pos : 0 < lambdaMin (uvcQ_posDef hLMI).isHermitian :=
      lambdaMin_pos (uvcQ_posDef hLMI)
    have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ
    calc (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
            lambdaMin (uvcQ_posDef hLMI).isHermitian
        ≤ 1 / lambdaMin (uvcQ_posDef hLMI).isHermitian :=
          div_le_div_of_nonneg_right hV0_le hlam_pos.le
      _ ≤ 1 / ρ⁻¹ := one_div_le_one_div_of_le hinv_pos hlam_ge
      _ = ρ := by rw [div_inv_eq_mul, one_mul]
  exact ⟨hball, hTr_nn, hTr_le, fun t ht ↦ hfin t (hTr_le.trans ht)⟩

/-- Corollary of `thm_reaching_time_optimization` from an explicit initial norm bound
`‖g 0‖ ≤ φ⁻¹`. -/
theorem thm_reaching_time_optimization_of_norm_le {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ φ ρ : ℝ}
    {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L)
    (hdom : 0 ≤ domainLMI φ X) (hreach : 0 ≤ reachingLMI M X ρ)
    (hφ : 0 < φ) (hρ : 0 < ρ)
    {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg0_norm : ‖g 0‖ ≤ φ⁻¹)
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g (((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t) :
    let T_r : ℝ :=
      (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
        lambdaMin (uvcQ_posDef hLMI).isHermitian
    0 ≤ T_r ∧ T_r ≤ ρ ∧ ∀ t ≥ ρ, g t = 0 := by
  have hg0 : g 0 ∈ sublevelSetV X⁻¹ :=
    (domainLMI_nonneg_imp hdom hφ hLMI.2.1).2.2 hg0_norm
  obtain ⟨-, h1, h2, h3⟩ :=
    thm_reaching_time_optimization hLMI hdom hreach hφ hρ hα_nonneg hα_sum hg0 hg_cont hg_ode
  exact ⟨h1, h2, h3⟩

end ReachingTimeOptimization

/-! ### 4. Section 4: Numerical LMI Witness -/

section NumericalWitness

/-- Nominal $2 \times 2$ Hessian matrix
$H_0 = \begin{bmatrix} 100 & 30 \\ 30 & 20 \end{bmatrix}$. -/
def numH0 : Matrix (Fin 2) (Fin 2) ℝ := !![(100 : ℝ), 30; 30, 20]
lemma numH0_def : numH0 = !![(100 : ℝ), 30; 30, 20] := rfl

/-- Polytopic vertex Hessians $H_1 = 0.9 H_0$, $H_2 = 1.1 H_0$ for uncertainty
$\bar{\delta} = 0.1$. -/
def numH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(9 / 10 : ℝ) • numH0, (11 / 10 : ℝ) • numH0]
lemma numH_def : numH = ![(9 / 10 : ℝ) • numH0, (11 / 10 : ℝ) • numH0] := rfl

/-- Numerical Lyapunov inverse variable $X = \tfrac{5}{2} I_2$. -/
def numX : Matrix (Fin 2) (Fin 2) ℝ := (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
lemma numX_def : numX = (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Numerical domain parameter $\varphi = 0.4 = \tfrac{2}{5}$. -/
def numPhi : ℝ := (2 / 5 : ℝ)
lemma numPhi_def : numPhi = (2 / 5 : ℝ) := rfl

/-- Numerical LMI scalar parameter $\mu = 32.9034$. -/
def numMu : ℝ := (329034 / 10000 : ℝ)
lemma numMu_def : numMu = (329034 / 10000 : ℝ) := rfl

/-- Numerical UVC gain matrix $K$ synthesized for the 2-dimensional benchmark. -/
def numK : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(2393 / 10000 : ℝ), 3589 / 10000; 3589 / 10000, -(11965 / 10000)]
lemma numK_def :
    numK = !![-(2393 / 10000 : ℝ), 3589 / 10000; 3589 / 10000, -(11965 / 10000)] := rfl

/-- Numerical LMI gain surrogate $L = K X$. -/
def numL : Matrix (Fin 2) (Fin 2) ℝ := numK * numX
lemma numL_def : numL = numK * numX := rfl

/-- Numerical decay matrix variable $M = \tfrac{25}{2} I_2$. -/
def numM : Matrix (Fin 2) (Fin 2) ℝ := (25 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
lemma numM_def : numM = (25 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Numerical guaranteed reaching-time bound $\rho = \tfrac{1}{2}$. -/
def numRho : ℝ := (1 / 2 : ℝ)
lemma numRho_def : numRho = (1 / 2 : ℝ) := rfl

/-- Positive definiteness of the nominal Hessian `numH0`. -/
theorem numH0_posDef : numH0.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [numH0]
  · have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun j ↦ by fin_cases j <;> assumption)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, numH0,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (10 * x 0 + 3 * x 1), sq_nonneg (x 1)]

/-- Both vertices of the numerical polytope `numH` are positive definite. -/
theorem numH_posDef : ∀ i : Fin 2, (numH i).PosDef := by
  intro i
  fin_cases i
  · exact numH0_posDef.smul (by norm_num)
  · exact numH0_posDef.smul (by norm_num)

/-- Every convex combination in the Section 4 polytope `numH` is positive definite. -/
theorem numH_polytopic_posDef {α : Fin 2 → ℝ} (hα : α ∈ unitSimplex 2) :
    (polytopicHessian numH α).PosDef :=
  polytopicHessian_posDef numH numH_posDef hα

private lemma posDef_fin_two_of_symm_bounds {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : A 0 1 = A 1 0) (h00 : 1 ≤ A 0 0) (h11 : 1 ≤ A 1 1)
    (hb : |A 0 1| ≤ 1 / 2) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  · have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun j ↦ by fin_cases j <;> assumption)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [← h01]
    have hcs : -(A 0 1 * (x 0 * x 1)) ≤ |A 0 1| * |x 0 * x 1| := by
      rw [← abs_mul]; exact neg_le_abs _
    have habs_mul : 2 * |x 0 * x 1| ≤ x 0 ^ 2 + x 1 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
    have hcross : -(2 * A 0 1 * x 0 * x 1) ≤ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      calc -(2 * A 0 1 * x 0 * x 1) = 2 * -(A 0 1 * (x 0 * x 1)) := by ring
        _ ≤ 2 * (|A 0 1| * |x 0 * x 1|) := by linarith
        _ = |A 0 1| * (2 * |x 0 * x 1|) := by ring
        _ ≤ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) :=
            mul_le_mul hb habs_mul (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h00 (sq_nonneg (x 0)),
      mul_le_mul_of_nonneg_right h11 (sq_nonneg (x 1))]

private lemma numL_eq :
    numL = !![-(2393 / 4000 : ℝ), 3589 / 4000; 3589 / 4000, -(11965 / 4000)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numL, numK, numX, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma numH0_mul_numL_eq :
    numH0 * numL = !![-(13163 / 400 : ℝ), -(1 / 80); -(1 / 400), -(13163 / 400)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numH0, numL_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma numP0T_mul_numP0_eq :
    (numH0 * numL)ᵀ * (numH0 * numL) =
      !![(17326457 / 16000 : ℝ), 39489 / 80000; 39489 / 80000, 86632297 / 80000] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numH0_mul_numL_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma num_schur_posDef (c : ℝ) (hc : c = 9 / 10 ∨ c = 11 / 10) :
    let Hi := c • numH0
    (-(Hi * numL + numLᵀ * Hiᵀ + (numMu / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + numM +
      numLᵀ * Hiᵀ * ((1 / numMu) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (Hi * numL))).PosDef := by
  dsimp only
  have h1 : (c • numH0) * numL = c • (numH0 * numL) := Matrix.smul_mul c numH0 numL
  have h2 : numLᵀ * (c • numH0)ᵀ = c • (numH0 * numL)ᵀ := by
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.transpose_mul]
  have h3 :
      numLᵀ * (c • numH0)ᵀ * ((1 / numMu) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((c • numH0) * numL) =
        (c ^ 2 / numMu) • ((numH0 * numL)ᵀ * (numH0 * numL)) := by
    simp only [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
    ring
  rw [h3, h1, h2]
  set P0 : Matrix (Fin 2) (Fin 2) ℝ :=
    !![-(13163 / 400 : ℝ), -(1 / 80); -(1 / 400), -(13163 / 400)]
  set PtP : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(17326457 / 16000 : ℝ), 39489 / 80000; 39489 / 80000, 86632297 / 80000]
  rw [numP0T_mul_numP0_eq, numH0_mul_numL_eq]
  set S := -(c • P0 + c • P0ᵀ + (numMu / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + numM +
    (c ^ 2 / numMu) • PtP)
  refine posDef_fin_two_of_symm_bounds ?_ ?_ ?_ ?_
  · simp only [S, P0, PtP, numM, numMu, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Fin.isValue]
    norm_num
    ring
  · rcases hc with rfl | rfl <;>
      simp only [S, P0, PtP, numM, numMu, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        smul_eq_mul, Fin.isValue] <;> norm_num
  · rcases hc with rfl | rfl <;>
      simp only [S, P0, PtP, numM, numMu, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Fin.isValue] <;> norm_num
  · rcases hc with rfl | rfl <;>
      simp only [S, P0, PtP, numM, numMu, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Fin.isValue] <;> norm_num

/-- Feasibility of the repaired vertex LMI condition `UVCLMICondition` for the Section 4
numerical parameters. -/
theorem numUVC_LMICondition : UVCLMICondition numH numMu numX numM numL := by
  rw [uvcLMICondition_iff]
  have hμ_pos : 0 < numMu := by norm_num [numMu]
  refine ⟨hμ_pos, Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num),
    fun i ↦ ?_⟩
  have hμ : (numMu • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hμ_pos
  rw [uvcVertexLMI_def]
  have htr : numH i * numL = (numLᵀ * (numH i)ᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [htr, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hμ, ← htr, smul_one_inv hμ_pos.ne',
    ← one_div numMu]
  fin_cases i
  · dsimp only
    have hH0 : numH ⟨0, by decide⟩ = (9 / 10 : ℝ) • numH0 := rfl
    rw [hH0]
    exact num_schur_posDef (9 / 10) (Or.inl rfl)
  · dsimp only
    have hH1 : numH ⟨1, by decide⟩ = (11 / 10 : ℝ) • numH0 := rfl
    rw [hH1]
    exact num_schur_posDef (11 / 10) (Or.inr rfl)

/-- Domain-of-attraction LMI witness `0 ≤ domainLMI numPhi numX` for the Section 4 numerical
parameters. -/
theorem num_domainLMI_nonneg : 0 ≤ domainLMI numPhi numX := by
  rw [domainLMI_def, Matrix.nonneg_iff_posSemidef]
  have hX : numX.PosDef := Matrix.PosDef.one.smul (by norm_num)
  let _ : Invertible numX := hX.isUnit.invertible
  have hblk : Matrix.fromBlocks (numPhi • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 numX =
      Matrix.fromBlocks (numPhi • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ numX := by
    rw [Matrix.conjTranspose_one]
  rw [hblk, hX.fromBlocks₂₂, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, numX,
    smul_one_inv (by norm_num), numPhi]
  norm_num [Matrix.PosSemidef.zero]

/-- Reaching-time maximization LMI witness `0 ≤ reachingLMI numM numX numRho` for the Section 4
numerical parameters. -/
theorem num_reachingLMI_nonneg : 0 ≤ reachingLMI numM numX numRho := by
  rw [reachingLMI_def, Matrix.nonneg_iff_posSemidef]
  have hρ : 0 < numRho := by norm_num [numRho]
  have hρI : (numRho • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hρ
  let _ : Invertible (numRho • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := hρI.isUnit.invertible
  have hXsym : numXᴴ = numX := by
    simp [numX]
  have hblk : Matrix.fromBlocks numM numX numX (numRho • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.fromBlocks numM numX numXᴴ (numRho • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hXsym]
  rw [hblk, hρI.fromBlocks₂₂, hXsym, smul_one_inv hρ.ne', numM, numX, numRho]
  have hzero : (25 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        ((1 / 2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num [sub_self]
  rw [hzero]
  exact Matrix.PosSemidef.zero

/-- Complete feasibility certificate for the Section 4 reaching-time optimization problem. -/
theorem num_uvcOptFeasible :
    UVCOptFeasible numH numMu numPhi numRho numX numM numL :=
  ⟨numUVC_LMICondition, num_domainLMI_nonneg, num_reachingLMI_nonneg,
    by norm_num [numPhi], by norm_num [numRho]⟩

/-- Exact matrix identity $L X^{-1} = K$ for the Section 4 numerical parameters. -/
theorem numL_mul_numX_inv : numL * numX⁻¹ = numK := by
  have hX : numX.PosDef := Matrix.PosDef.one.smul (by norm_num)
  let _ : Invertible numX := hX.isUnit.invertible
  rw [numL_def, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- Section 4 reaching-time specialization: for any $\alpha$ in the 2-simplex and any continuous
physical-time UVC trajectory $g$ with $\|g(0)\| \le \varphi^{-1} = \tfrac{5}{2}$ solving
$\dot{g} = H(\alpha) K g / \|g\|$ away from the origin, the reaching time satisfies
$0 \le T_r \le \rho = \tfrac{1}{2}$ and $g(t) = 0$ for all $t \ge \tfrac{1}{2}$. -/
theorem num_reaching_time_witness {α : Fin 2 → ℝ} (hα : α ∈ unitSimplex 2)
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg0_norm : ‖g 0‖ ≤ numPhi⁻¹)
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g
        (((∑ i, α i • numH i) * numK).toEuclideanLin (‖g t‖⁻¹ • g t)) t) :
    let T_r : ℝ :=
      (if g 0 = 0 then 0 else lyapV numX⁻¹ (zCoord (g 0))) /
        lambdaMin (uvcQ_posDef numUVC_LMICondition).isHermitian
    0 ≤ T_r ∧ T_r ≤ numRho ∧ ∀ t ≥ numRho, g t = 0 := by
  rw [mem_unitSimplex_iff] at hα
  have hg_ode' : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g
        (((∑ i, α i • numH i) * (numL * numX⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t := by
    simpa only [numL_mul_numX_inv] using hg_ode
  exact thm_reaching_time_optimization_of_norm_le numUVC_LMICondition num_domainLMI_nonneg
    num_reachingLMI_nonneg (by norm_num [numPhi_def]) (by norm_num [numRho_def]) hα.1 hα.2
    hg0_norm hg_cont hg_ode'

end NumericalWitness

end Papers.arxiv_2504_07251
